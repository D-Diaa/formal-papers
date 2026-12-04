module

public import PaperLib.Analysis.Fourier.SphereFourier.Basic
public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Oscillatory Amplitude Decomposition and Hankel Asymptotics of Sphere Fourier Transforms

This module develops the large-frequency oscillatory amplitude decomposition and full Hankel
asymptotic expansion of `MeasureTheory.sphereMeasureFourier` on $\mathbb{R}^d \setminus \{0\}$ for
$d \ge 2$:

1. Positive and negative radial amplitudes `MeasureTheory.sphereFourierAmpPos` and
   `MeasureTheory.sphereFourierAmpNeg`, conjugate symmetry, $C^\infty$ smoothness on $(0, \infty)$,
   and the exact decomposition
   $\widehat{\sigma}_d(\xi) = e^{2\pi i \lVert \xi \rVert} a_d^+(\lVert \xi \rVert)
   + e^{-2\pi i \lVert \xi \rVert} a_d^-(\lVert \xi \rVert)$.
2. Asymptotic Hankel coefficients `MeasureTheory.sphereFourierAsympCoeffPos` and
   `MeasureTheory.sphereFourierAsympCoeffNeg`, truncated main sum
   `MeasureTheory.sphereFourierAsympMain`, remainder `MeasureTheory.sphereFourierRemainder`, and
   all-order radial derivative symbol and remainder bounds on $[1, \infty)$.
3. Multivariate Fréchet derivative bounds
   $\lVert D^k R_{d, M}(\xi) \rVert \le C \lVert \xi \rVert^{-((d - 1) / 2 + M + 1)}$ on
   $\{\lVert \xi \rVert \ge 1\}$ for every $k \in \mathbb{N}$ via Faà di Bruno composition with the
   Euclidean norm, together with exact termination $R_{3, M}(\xi) = 0$ on
   $\mathbb{R}^3 \setminus \{0\}$.

## Main declarations

* `MeasureTheory.sphereFourierAmpPos`, `MeasureTheory.sphereFourierAmpNeg`,
  `MeasureTheory.sphereMeasureFourier_eq_exp_mul_amp`,
  `MeasureTheory.contDiffOn_sphereFourierAmpPos`, `MeasureTheory.contDiffOn_sphereFourierAmpNeg`.
* `MeasureTheory.sphereFourierAsympCoeffPos`, `MeasureTheory.sphereFourierAsympCoeffNeg`,
  `MeasureTheory.sphereFourierAsympMain`, `MeasureTheory.sphereFourierRemainder`,
  `MeasureTheory.sphereMeasureFourier_eq_asympMain_add_remainder`.
* `MeasureTheory.exists_norm_iteratedDeriv_sphereFourierAmpPos_sub_sum_le`,
  `MeasureTheory.exists_norm_iteratedDeriv_sphereFourierAmpNeg_sub_sum_le`,
  `MeasureTheory.exists_norm_iteratedDeriv_sphereFourierAmpPos_le`,
  `MeasureTheory.exists_norm_iteratedDeriv_sphereFourierAmpNeg_le`.
* `MeasureTheory.contDiffOn_sphereFourierRemainder`,
  `MeasureTheory.exists_norm_iteratedFDeriv_sphereFourierRemainder_le`,
  `MeasureTheory.exists_norm_fderiv_sphereFourierRemainder_le`,
  `MeasureTheory.exists_norm_sphereFourierRemainder_le`,
  `MeasureTheory.sphereFourierRemainder_three_eq_zero`.
-/

public section

noncomputable section

open Filter Set Complex
open scoped Nat Topology Real ContDiff ComplexConjugate ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Oscillatory amplitude decomposition and asymptotic expansion -/

/-- Positive-frequency radial amplitude of `sphereMeasureFourier d`:
`a_d^+(r) = (Γ(d / 2) / (2 π^{d / 2})) * exp(-i (d - 1) π / 4) * r^{-(d - 1) / 2} *
A_{(d - 2) / 2}(2 π r)`. -/
def sphereFourierAmpPos (d : ℕ) (r : ℝ) : ℂ :=
  ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ)) *
    ((r ^ (-(((d : ℝ) - 1) / 2)) : ℝ) : ℂ) *
    Complex.hankelAmplitude (((d : ℝ) - 2) / 2) (2 * Real.pi * r)

/-- Unfolding formula for `MeasureTheory.sphereFourierAmpPos`. -/
theorem sphereFourierAmpPos_def (d : ℕ) (r : ℝ) :
    sphereFourierAmpPos d r =
      ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ)) *
        ((r ^ (-(((d : ℝ) - 1) / 2)) : ℝ) : ℂ) *
        Complex.hankelAmplitude (((d : ℝ) - 2) / 2) (2 * Real.pi * r) := by rfl

/-- Negative-frequency radial amplitude of `sphereMeasureFourier d`:
`a_d^-(r) = (Γ(d / 2) / (2 π^{d / 2})) * exp(i (d - 1) π / 4) * r^{-(d - 1) / 2} *
conj (A_{(d - 2) / 2}(2 π r))`. -/
def sphereFourierAmpNeg (d : ℕ) (r : ℝ) : ℂ :=
  ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ)) *
    ((r ^ (-(((d : ℝ) - 1) / 2)) : ℝ) : ℂ) *
    conj (Complex.hankelAmplitude (((d : ℝ) - 2) / 2) (2 * Real.pi * r))

/-- Unfolding formula for `MeasureTheory.sphereFourierAmpNeg`. -/
theorem sphereFourierAmpNeg_def (d : ℕ) (r : ℝ) :
    sphereFourierAmpNeg d r =
      ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ)) *
        ((r ^ (-(((d : ℝ) - 1) / 2)) : ℝ) : ℂ) *
        conj (Complex.hankelAmplitude (((d : ℝ) - 2) / 2) (2 * Real.pi * r)) := by rfl

/-- Conjugate symmetry `sphereFourierAmpNeg d r = conj (sphereFourierAmpPos d r)`. -/
@[simp, grind =]
theorem sphereFourierAmpNeg_eq_conj (d : ℕ) (r : ℝ) :
    sphereFourierAmpNeg d r = conj (sphereFourierAmpPos d r) := by
  rw [sphereFourierAmpNeg_def, sphereFourierAmpPos_def]
  simp only [map_mul, conj_ofReal, ← Complex.exp_conj, map_neg, conj_I, map_sub, map_div₀,
    map_one, conj_ofNat, neg_mul, neg_neg]

/-- **Exact oscillatory amplitude decomposition**: for `2 ≤ d` and `ξ ≠ 0`,
`sphereMeasureFourier d ξ = exp(2 π i ‖ξ‖) * sphereFourierAmpPos d ‖ξ‖ +
exp(-2 π i ‖ξ‖) * sphereFourierAmpNeg d ‖ξ‖`. -/
theorem sphereMeasureFourier_eq_exp_mul_amp {d : ℕ} (hd : 2 ≤ d)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    sphereMeasureFourier d ξ =
      Complex.exp (2 * Real.pi * Complex.I * ‖ξ‖) * sphereFourierAmpPos d ‖ξ‖ +
        Complex.exp (-2 * Real.pi * Complex.I * ‖ξ‖) * sphereFourierAmpNeg d ‖ξ‖ := by
  set r : ℝ := ‖ξ‖
  set ν : ℝ := ((d : ℝ) - 2) / 2
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr : 0 < r := norm_pos_iff.mpr hξ
  have h2pir : 0 < 2 * Real.pi * r := by positivity
  have hν : -1 / 2 < ν := by dsimp [ν]; linarith
  rw [sphereMeasureFourier_eq_besselJ hd hξ, ofReal_mul,
    Real.ofReal_besselJ_eq_hankelAmplitude_add_conj hν h2pir,
    sphereFourierAmpPos_def, sphereFourierAmpNeg_def]
  have hpref_real :
      Real.Gamma ((d : ℝ) / 2) * (Real.pi * r) ^ (-((d : ℝ) - 2) / 2) *
        (Real.sqrt (2 / (Real.pi * (2 * Real.pi * r))) / 2) =
      Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) *
        r ^ (-(((d : ℝ) - 1) / 2)) := by
    have hsq : Real.sqrt (2 / (Real.pi * (2 * Real.pi * r))) =
        Real.pi⁻¹ * r ^ (-(1 / 2 : ℝ)) := by
      rw [show 2 / (Real.pi * (2 * Real.pi * r)) = (Real.pi ^ 2)⁻¹ * r⁻¹ by
          field_simp [Real.pi_ne_zero, hr.ne'],
        Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq Real.pi_pos.le,
        Real.sqrt_inv, Real.rpow_neg hr.le, Real.sqrt_eq_rpow]
    have hpi_comb : Real.pi ^ (-((d : ℝ) - 2) / 2) * Real.pi⁻¹ =
        (Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg_one Real.pi, ← Real.rpow_add Real.pi_pos,
        show -((d : ℝ) - 2) / 2 + -1 = -((d : ℝ) / 2) by ring, Real.rpow_neg Real.pi_pos.le]
    have hr_comb : r ^ (-((d : ℝ) - 2) / 2) * r ^ (-(1 / 2 : ℝ)) =
        r ^ (-(((d : ℝ) - 1) / 2)) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    rw [Real.mul_rpow Real.pi_pos.le hr.le, hsq]
    calc Real.Gamma ((d : ℝ) / 2) * (Real.pi ^ (-((d : ℝ) - 2) / 2) * r ^ (-((d : ℝ) - 2) / 2)) *
          (Real.pi⁻¹ * r ^ (-(1 / 2 : ℝ)) / 2)
        = Real.Gamma ((d : ℝ) / 2) / 2 *
            (Real.pi ^ (-((d : ℝ) - 2) / 2) * Real.pi⁻¹) *
            (r ^ (-((d : ℝ) - 2) / 2) * r ^ (-(1 / 2 : ℝ))) := by ring
      _ = Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) *
            r ^ (-(((d : ℝ) - 1) / 2)) := by rw [hpi_comb, hr_comb]; ring
  have hpref : ((Real.Gamma ((d : ℝ) / 2) * (Real.pi * r) ^ (-((d : ℝ) - 2) / 2) : ℝ) : ℂ) *
      ((Real.sqrt (2 / (Real.pi * (2 * Real.pi * r))) / 2 : ℝ) : ℂ) =
      ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
        ((r ^ (-(((d : ℝ) - 1) / 2)) : ℝ) : ℂ) := by
    rw [← ofReal_mul, hpref_real, ofReal_mul]
  have hphase_pos : Complex.exp (Complex.I * (Real.hankelPhase ν (2 * Real.pi * r) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) *
        Complex.exp (-Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ)) := by
    rw [← Complex.exp_add, Real.hankelPhase_def]
    congr 1; dsimp [ν]; push_cast; ring
  have hphase_neg : Complex.exp (-Complex.I * (Real.hankelPhase ν (2 * Real.pi * r) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ)) *
        Complex.exp (Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ)) := by
    rw [← Complex.exp_add, Real.hankelPhase_def]
    congr 1; dsimp [ν]; push_cast; ring
  rw [← mul_assoc, hpref, hphase_pos, hphase_neg]
  dsimp [r, ν]
  ring

private lemma contDiffOn_ofReal_rpow_Ioi (p : ℝ) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ ((r ^ p : ℝ) : ℂ)) (Ioi 0) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_id.rpow_const_of_ne fun _ hr ↦ (mem_Ioi.mp hr).ne')

/-- `sphereFourierAmpPos d` is $C^\infty$-smooth on `(0, ∞)` for every `2 ≤ d`. -/
@[fun_prop]
theorem contDiffOn_sphereFourierAmpPos {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (sphereFourierAmpPos d) (Ioi 0) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hν : -1 / 2 < ((d : ℝ) - 2) / 2 := by linarith
  have hamp : ContDiffOn ℝ ∞
      (fun r : ℝ ↦ Complex.hankelAmplitude (((d : ℝ) - 2) / 2) (2 * Real.pi * r)) (Ioi 0) :=
    (Complex.contDiffOn_hankelAmplitude hν).comp (contDiff_const.mul contDiff_id).contDiffOn
      fun r hr ↦ mul_pos (by positivity) hr
  exact ((contDiffOn_const.mul (contDiffOn_ofReal_rpow_Ioi _)).mul hamp).congr fun r _ ↦ by
    rw [sphereFourierAmpPos_def]

/-- `sphereFourierAmpNeg d` is $C^\infty$-smooth on `(0, ∞)` for every `2 ≤ d`. -/
@[fun_prop]
theorem contDiffOn_sphereFourierAmpNeg {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (sphereFourierAmpNeg d) (Ioi 0) := by
  have hconj := Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_sphereFourierAmpPos hd)
  exact hconj.congr fun r _ ↦ sphereFourierAmpNeg_eq_conj d r

/-- $n$-th positive-frequency asymptotic Hankel coefficient of `sphereMeasureFourier d`. -/
def sphereFourierAsympCoeffPos (d n : ℕ) : ℂ :=
  ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ)) *
    Complex.I ^ n * ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℤ)) *
    (Real.hankelCoeff (((d : ℝ) - 2) / 2) n : ℂ)

/-- Unfolding formula for `MeasureTheory.sphereFourierAsympCoeffPos`. -/
theorem sphereFourierAsympCoeffPos_def (d n : ℕ) :
    sphereFourierAsympCoeffPos d n =
      ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ)) *
        Complex.I ^ n * ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℤ)) *
        (Real.hankelCoeff (((d : ℝ) - 2) / 2) n : ℂ) := by rfl

@[simp, grind =]
theorem sphereFourierAsympCoeffPos_zero (d : ℕ) :
    sphereFourierAsympCoeffPos d 0 =
      ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ)) := by
  simp [sphereFourierAsympCoeffPos_def]

/-- $n$-th negative-frequency asymptotic Hankel coefficient of `sphereMeasureFourier d`. -/
def sphereFourierAsympCoeffNeg (d n : ℕ) : ℂ :=
  ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ)) *
    (-Complex.I) ^ n * ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℤ)) *
    (Real.hankelCoeff (((d : ℝ) - 2) / 2) n : ℂ)

/-- Unfolding formula for `MeasureTheory.sphereFourierAsympCoeffNeg`. -/
theorem sphereFourierAsympCoeffNeg_def (d n : ℕ) :
    sphereFourierAsympCoeffNeg d n =
      ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ)) *
        (-Complex.I) ^ n * ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℤ)) *
        (Real.hankelCoeff (((d : ℝ) - 2) / 2) n : ℂ) := by rfl

/-- Conjugate symmetry `sphereFourierAsympCoeffNeg d n = conj (sphereFourierAsympCoeffPos d n)`. -/
@[simp, grind =]
theorem sphereFourierAsympCoeffNeg_eq_conj (d n : ℕ) :
    sphereFourierAsympCoeffNeg d n = conj (sphereFourierAsympCoeffPos d n) := by
  rw [sphereFourierAsympCoeffNeg_def, sphereFourierAsympCoeffPos_def]
  simp only [map_mul, conj_ofReal, ← Complex.exp_conj, map_neg, conj_I, map_sub, map_div₀,
    map_one, conj_ofNat, neg_mul, neg_neg, map_pow, map_zpow₀]

theorem sphereFourierAsympCoeffNeg_zero (d : ℕ) :
    sphereFourierAsympCoeffNeg d 0 =
      ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ)) := by
  rw [sphereFourierAsympCoeffNeg_def]
  simp

/-- Order-$M$ main large-argument Hankel asymptotic sum for `sphereMeasureFourier d`:
`∑_{n = 0}^M (c_{d, n}^+ exp(2 π i ‖ξ‖) + c_{d, n}^- exp(-2 π i ‖ξ‖)) *
‖ξ‖^{-((d - 1) / 2 + n)}`. -/
def sphereFourierAsympMain (d M : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ n ∈ Finset.range (M + 1),
    (sphereFourierAsympCoeffPos d n * Complex.exp (2 * Real.pi * Complex.I * ‖ξ‖) +
      sphereFourierAsympCoeffNeg d n * Complex.exp (-2 * Real.pi * Complex.I * ‖ξ‖)) *
    (‖ξ‖ : ℂ) ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ)) : ℂ)

/-- Unfolding formula for `MeasureTheory.sphereFourierAsympMain`. -/
theorem sphereFourierAsympMain_def (d M : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    sphereFourierAsympMain d M ξ =
      ∑ n ∈ Finset.range (M + 1),
        (sphereFourierAsympCoeffPos d n * Complex.exp (2 * Real.pi * Complex.I * ‖ξ‖) +
          sphereFourierAsympCoeffNeg d n * Complex.exp (-2 * Real.pi * Complex.I * ‖ξ‖)) *
        (‖ξ‖ : ℂ) ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ)) : ℂ) := by rfl

/-- Step recurrence for `sphereFourierAsympMain`. -/
theorem sphereFourierAsympMain_succ (d M : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    sphereFourierAsympMain d (M + 1) ξ =
      sphereFourierAsympMain d M ξ +
        (sphereFourierAsympCoeffPos d (M + 1) * Complex.exp (2 * Real.pi * Complex.I * ‖ξ‖) +
          sphereFourierAsympCoeffNeg d (M + 1) * Complex.exp (-2 * Real.pi * Complex.I * ‖ξ‖)) *
        (‖ξ‖ : ℂ) ^ (-(((d : ℝ) - 1) / 2 + ((M + 1 : ℕ) : ℝ)) : ℂ) := by
  rw [sphereFourierAsympMain_def, Finset.sum_range_succ, ← sphereFourierAsympMain_def]

@[simp, grind =]
theorem sphereFourierAsympMain_neg (d M : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    sphereFourierAsympMain d M (-ξ) = sphereFourierAsympMain d M ξ := by
  simp [sphereFourierAsympMain_def]

/-- Order-$M$ large-argument Hankel asymptotic remainder
`sphereMeasureFourier d ξ - sphereFourierAsympMain d M ξ`. -/
def sphereFourierRemainder (d M : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  sphereMeasureFourier d ξ - sphereFourierAsympMain d M ξ

/-- Unfolding formula for `MeasureTheory.sphereFourierRemainder`. -/
theorem sphereFourierRemainder_def (d M : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    sphereFourierRemainder d M ξ =
      sphereMeasureFourier d ξ - sphereFourierAsympMain d M ξ := by rfl

@[simp, grind =]
theorem sphereFourierRemainder_neg (d M : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    sphereFourierRemainder d M (-ξ) = sphereFourierRemainder d M ξ := by
  rw [sphereFourierRemainder_def, sphereFourierRemainder_def, sphereMeasureFourier_neg,
    sphereFourierAsympMain_neg]

/-- Exact asymptotic decomposition
`sphereMeasureFourier d ξ = sphereFourierAsympMain d M ξ + sphereFourierRemainder d M ξ`. -/
theorem sphereMeasureFourier_eq_asympMain_add_remainder (d M : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    sphereMeasureFourier d ξ = sphereFourierAsympMain d M ξ + sphereFourierRemainder d M ξ := by
  rw [sphereFourierRemainder_def]; ring

/-! ### Section 2: Radial derivative bounds for amplitudes and asymptotic remainders -/

private def descPowCoeff (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => descPowCoeff s m * (s - (m : ℝ))

private lemma iteratedDeriv_ofReal_rpow_eq (s : ℝ) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv m (fun t : ℝ ↦ ((t ^ s : ℝ) : ℂ)) r =
      ((descPowCoeff s m * r ^ (s - (m : ℝ)) : ℝ) : ℂ) := by
  induction m generalizing r with
  | zero => simp [descPowCoeff]
  | succ m ih =>
    have hev_m : iteratedDeriv m (fun t : ℝ ↦ ((t ^ s : ℝ) : ℂ)) =ᶠ[𝓝 r]
        fun t : ℝ ↦ ((descPowCoeff s m * t ^ (s - (m : ℝ)) : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht using ih ht
    rw [iteratedDeriv_succ, hev_m.deriv_eq]
    have hd_m : HasDerivAt (fun t : ℝ ↦ ((descPowCoeff s m * t ^ (s - (m : ℝ)) : ℝ) : ℂ))
        (((descPowCoeff s m * ((s - (m : ℝ)) * r ^ (s - (m : ℝ) - 1)) : ℝ) : ℂ)) r := by
      have hreal : HasDerivAt (fun t : ℝ ↦ descPowCoeff s m * t ^ (s - (m : ℝ)))
          (descPowCoeff s m * ((s - (m : ℝ)) * r ^ (s - (m : ℝ) - 1))) r :=
        (Real.hasDerivAt_rpow_const (p := s - (m : ℝ)) (Or.inl hr.ne')).const_mul
          (descPowCoeff s m)
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hreal
    rw [hd_m.deriv]
    congr 1
    rw [descPowCoeff, show s - ((m + 1 : ℕ) : ℝ) = s - (m : ℝ) - 1 by push_cast; ring]
    ring

private lemma iteratedDeriv_exp_I_mul_real (c : ℝ) (m : ℕ) (r : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ Complex.exp ((c : ℂ) * Complex.I * (t : ℂ))) r =
      ((c : ℂ) * Complex.I) ^ m * Complex.exp ((c : ℂ) * Complex.I * (r : ℂ)) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    have hfun : iteratedDeriv m (fun t : ℝ ↦ Complex.exp ((c : ℂ) * Complex.I * (t : ℂ))) =
        fun t : ℝ ↦ ((c : ℂ) * Complex.I) ^ m * Complex.exp ((c : ℂ) * Complex.I * (t : ℂ)) :=
      funext ih
    rw [iteratedDeriv_succ, hfun]
    have hd : HasDerivAt (fun t : ℝ ↦
        ((c : ℂ) * Complex.I) ^ m * Complex.exp ((c : ℂ) * Complex.I * (t : ℂ)))
        (((c : ℂ) * Complex.I) ^ m *
          (Complex.exp ((c : ℂ) * Complex.I * (r : ℂ)) * ((c : ℂ) * Complex.I))) r := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (c : ℂ) * Complex.I * (t : ℂ))
          ((c : ℂ) * Complex.I) r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul ((c : ℂ) * Complex.I)
      exact (hlin.cexp).const_mul _
    rw [hd.deriv, pow_succ]
    ring

private lemma deriv_conj_comp_real (f : ℝ → ℂ) (y : ℝ) :
    deriv (fun t : ℝ ↦ conj (f t)) y = conj (deriv f y) := by
  by_cases hf : DifferentiableAt ℝ f y
  · exact ((Complex.conjCLE.hasFDerivAt.comp y hf.hasFDerivAt).hasDerivAt).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ conj (f t)) y := fun hc ↦ hf <| by
      have h := (Complex.conjCLE.hasFDerivAt.comp y hc.hasFDerivAt).differentiableAt
      have hfun : (⇑Complex.conjCLE ∘ fun t : ℝ ↦ conj (f t)) = f := by ext t; simp
      rwa [hfun] at h
    rw [deriv_zero_of_not_differentiableAt hnc, deriv_zero_of_not_differentiableAt hf, map_zero]

private lemma iteratedDeriv_conj_comp_real {n : ℕ} (f : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ conj (f y)) x = conj (iteratedDeriv n f x) := by
  induction n generalizing f with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    have hderiv : (deriv fun y : ℝ ↦ conj (f y)) = fun y : ℝ ↦ conj (deriv f y) :=
      funext (deriv_conj_comp_real f)
    rw [iteratedDeriv_succ', hderiv, ih (deriv f), iteratedDeriv_succ']

private lemma sphereFourierAmpPos_sub_sum_eq (d M : ℕ) {r : ℝ} (hr : 0 < r) :
    sphereFourierAmpPos d r -
      ∑ n ∈ Finset.range (M + 1),
        sphereFourierAsympCoeffPos d n * ((r ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ) =
    (((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ))) *
      ((r ^ (-(((d : ℝ) - 1) / 2)) : ℝ) : ℂ) *
      (Complex.hankelAmplitude (((d : ℝ) - 2) / 2) (2 * Real.pi * r) -
        ∑ n ∈ Finset.range (M + 1),
          Complex.I ^ n * (Real.hankelCoeff (((d : ℝ) - 2) / 2) n : ℂ) *
            ((2 * Real.pi * r : ℝ) : ℂ) ^ (-(n : ℤ))) := by
  rw [sphereFourierAmpPos_def, mul_sub]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sphereFourierAsympCoeffPos_def]
  have hr_pow : ((r ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ) =
      ((r ^ (-(((d : ℝ) - 1) / 2)) : ℝ) : ℂ) * (r : ℂ) ^ (-(n : ℤ)) := by
    have hn_rpow : r ^ (-(n : ℝ)) = (r ^ n)⁻¹ := by rw [Real.rpow_neg hr.le, Real.rpow_natCast]
    rw [show -(((d : ℝ) - 1) / 2 + (n : ℝ)) = -(((d : ℝ) - 1) / 2) + -(n : ℝ) by ring,
      Real.rpow_add hr, hn_rpow, ofReal_mul, ofReal_inv, ofReal_pow, zpow_neg, zpow_natCast]
  have h2pir_zpow : ((2 * Real.pi * r : ℝ) : ℂ) ^ (-(n : ℤ)) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℤ)) * (r : ℂ) ^ (-(n : ℤ)) := by
    rw [ofReal_mul, mul_zpow]
  rw [hr_pow, h2pir_zpow]
  ring

private lemma contDiffOn_hankelSubSum {ν : ℝ} (hν : -1 / 2 < ν) (K : ℕ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ Complex.hankelAmplitude ν x -
      ∑ n ∈ Finset.range K,
        Complex.I ^ n * (Real.hankelCoeff ν n : ℂ) * (x : ℂ) ^ (-(n : ℤ))) (Ioi 0) := by
  refine (Complex.contDiffOn_hankelAmplitude hν).sub (ContDiffOn.sum fun n _ ↦ ?_)
  refine contDiffOn_const.mul ?_
  have hzpow : (fun x : ℝ ↦ (x : ℂ) ^ (-(n : ℤ))) =
      fun x : ℝ ↦ (((x ^ n)⁻¹ : ℝ) : ℂ) := by
    ext x; simp [zpow_neg, zpow_natCast]
  rw [hzpow]
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((contDiffOn_id.pow n).inv fun x hx ↦ pow_ne_zero n (mem_Ioi.mp hx).ne')

private lemma iteratedDeriv_comp_two_pi_mul {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (j : ℕ) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv j (fun t : ℝ ↦ f (2 * Real.pi * t)) r =
      (2 * Real.pi) ^ j • iteratedDeriv j f (2 * Real.pi * r) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h2pir : 0 < 2 * Real.pi * r := mul_pos h2pi hr
  have hmaps : MapsTo ((2 * Real.pi) * ·) (Ioi 0) (Ioi 0) :=
    fun t ht ↦ mul_pos h2pi ht
  have hw := iteratedDerivWithin_comp_const_smul hr isOpen_Ioi.uniqueDiffOn
    (hf.of_le (by simp)) (2 * Real.pi) hmaps (n := j)
  rwa [iteratedDerivWithin_of_isOpen isOpen_Ioi hr,
    iteratedDerivWithin_of_isOpen isOpen_Ioi h2pir] at hw

/-- **All-order radial derivative remainder bound for `sphereFourierAmpPos`**: for `2 ≤ d` and
`M, k : ℕ`, there exists `C > 0` such that for all `r ≥ 1`,
`‖iteratedDeriv k (a_d^+ - ∑_{n = 0}^M c_{d, n}^+ r^{-((d - 1) / 2 + n)}) r‖ ≤
C * r^{-((d - 1) / 2 + M + 1 + k)}`. -/
theorem exists_norm_iteratedDeriv_sphereFourierAmpPos_sub_sum_le {d : ℕ} (hd : 2 ≤ d)
    (M k : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
      ‖iteratedDeriv k (fun t : ℝ ↦ sphereFourierAmpPos d t -
          ∑ n ∈ Finset.range (M + 1),
            sphereFourierAsympCoeffPos d n *
              ((t ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)) r‖ ≤
        C * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1 + (k : ℝ))) := by
  set ν : ℝ := ((d : ℝ) - 2) / 2
  set α : ℝ := ((d : ℝ) - 1) / 2
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hν : -1 / 2 < ν := by dsimp [ν]; linarith
  let H : ℝ → ℂ := fun x ↦ Complex.hankelAmplitude ν x -
    ∑ n ∈ Finset.range (M + 1),
      Complex.I ^ n * (Real.hankelCoeff ν n : ℂ) * (x : ℂ) ^ (-(n : ℤ))
  let h₁ : ℝ → ℂ := fun t ↦ H (2 * Real.pi * t)
  let h₂ : ℝ → ℂ := fun t ↦ ((t ^ (-α) : ℝ) : ℂ)
  let pref : ℂ := ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (((d : ℝ) - 1) * Real.pi / 4 : ℂ))
  have hH_cd : ContDiffOn ℝ ∞ H (Ioi 0) := contDiffOn_hankelSubSum hν (M + 1)
  have hh₁_cd : ContDiffOn ℝ ∞ h₁ (Ioi 0) :=
    hH_cd.comp (contDiff_const.mul contDiff_id).contDiffOn fun t ht ↦ mul_pos (by positivity) ht
  have hh₂_cd : ContDiffOn ℝ ∞ h₂ (Ioi 0) := contDiffOn_ofReal_rpow_Ioi (-α)
  have hβ_ex : ∀ β : ℕ, ∃ B ≥ 0, ∀ r : ℝ, 1 ≤ r →
      ‖iteratedDeriv β h₁ r‖ ≤ B * r ^ (-(((M + 1 : ℕ) : ℝ) + (β : ℝ))) := fun β ↦ by
    obtain ⟨B₀, hB₀, hbd₀⟩ := Complex.exists_iteratedDeriv_hankelAmplitude_sub_sum_le hν (M + 1) β
    refine ⟨(2 * Real.pi) ^ β * B₀ * (2 * Real.pi) ^ (-(((M + 1 : ℕ) : ℝ) + (β : ℝ))),
      by positivity, fun r hr1 ↦ ?_⟩
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have h2pir_ge : 1 ≤ 2 * Real.pi * r := by nlinarith [Real.pi_gt_three]
    rw [show h₁ = fun t ↦ H (2 * Real.pi * t) from rfl,
      iteratedDeriv_comp_two_pi_mul hH_cd β hr0, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hb := hbd₀ (2 * Real.pi * r) h2pir_ge
    rw [Real.mul_rpow (by positivity) hr0.le] at hb
    calc (2 * Real.pi) ^ β * ‖iteratedDeriv β H (2 * Real.pi * r)‖
        ≤ (2 * Real.pi) ^ β *
            (B₀ * ((2 * Real.pi) ^ (-(((M + 1 : ℕ) : ℝ) + (β : ℝ))) *
              r ^ (-(((M + 1 : ℕ) : ℝ) + (β : ℝ))))) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (2 * Real.pi) ^ β * B₀ * (2 * Real.pi) ^ (-(((M + 1 : ℕ) : ℝ) + (β : ℝ))) *
            r ^ (-(((M + 1 : ℕ) : ℝ) + (β : ℝ))) := by ring
  choose B hB_nonneg hB_bd using hβ_ex
  set S : ℝ := ‖pref‖ * ∑ m ∈ Finset.range (k + 1),
    (k.choose m : ℝ) * |descPowCoeff (-α) m| * B (k - m)
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    refine mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun m _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (hB_nonneg (k - m))
  refine ⟨S + 1, by linarith, fun r hr1 ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hev : (fun t : ℝ ↦ sphereFourierAmpPos d t -
      ∑ n ∈ Finset.range (M + 1),
        sphereFourierAsympCoeffPos d n *
          ((t ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)) =ᶠ[𝓝 r]
      fun t : ℝ ↦ pref * (h₂ t * h₁ t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr0] with t ht
    rw [sphereFourierAmpPos_sub_sum_eq d M ht]
    dsimp [pref, h₂, h₁, H, α, ν]
    ring
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field]
  have hh₂_at : ContDiffAt ℝ k h₂ r :=
    (hh₂_cd.contDiffAt (isOpen_Ioi.mem_nhds hr0)).of_le (by simp)
  have hh₁_at : ContDiffAt ℝ k h₁ r :=
    (hh₁_cd.contDiffAt (isOpen_Ioi.mem_nhds hr0)).of_le (by simp)
  rw [iteratedDeriv_fun_mul hh₂_at hh₁_at, norm_mul]
  have hsum_le : ‖∑ m ∈ Finset.range (k + 1),
      (k.choose m : ℂ) * iteratedDeriv m h₂ r * iteratedDeriv (k - m) h₁ r‖ ≤
      (∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℝ) * |descPowCoeff (-α) m| * B (k - m)) *
      r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1 + (k : ℝ))) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [norm_mul, norm_mul, Complex.norm_natCast,
      show iteratedDeriv m h₂ r = ((descPowCoeff (-α) m * r ^ (-α - (m : ℝ)) : ℝ) : ℂ) from
        iteratedDeriv_ofReal_rpow_eq (-α) m hr0,
      Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
    have hb := hB_bd (k - m) r hr1
    have hexp_comb : r ^ (-α - (m : ℝ)) * r ^ (-(((M + 1 : ℕ) : ℝ) + ((k - m : ℕ) : ℝ))) =
        r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1 + (k : ℝ))) := by
      rw [← Real.rpow_add hr0]
      congr 1
      have hsub : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
      rw [hsub]; dsimp [α]; push_cast; ring
    calc (k.choose m : ℝ) * (|descPowCoeff (-α) m| * r ^ (-α - (m : ℝ))) *
          ‖iteratedDeriv (k - m) h₁ r‖
        ≤ (k.choose m : ℝ) * (|descPowCoeff (-α) m| * r ^ (-α - (m : ℝ))) *
            (B (k - m) * r ^ (-(((M + 1 : ℕ) : ℝ) + ((k - m : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (k.choose m : ℝ) * |descPowCoeff (-α) m| * B (k - m) *
            (r ^ (-α - (m : ℝ)) * r ^ (-(((M + 1 : ℕ) : ℝ) + ((k - m : ℕ) : ℝ)))) := by ring
      _ = (k.choose m : ℝ) * |descPowCoeff (-α) m| * B (k - m) *
            r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1 + (k : ℝ))) := by rw [hexp_comb]
  calc ‖pref‖ * ‖∑ m ∈ Finset.range (k + 1),
          (k.choose m : ℂ) * iteratedDeriv m h₂ r * iteratedDeriv (k - m) h₁ r‖
      ≤ ‖pref‖ * ((∑ m ∈ Finset.range (k + 1),
          (k.choose m : ℝ) * |descPowCoeff (-α) m| * B (k - m)) *
          r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1 + (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
    _ = S * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1 + (k : ℝ))) := by dsimp [S]; ring
    _ ≤ (S + 1) * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1 + (k : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr0.le _)

/-- **All-order radial derivative remainder bound for `sphereFourierAmpNeg`**: for `2 ≤ d` and
`M, k : ℕ`, there exists `C > 0` such that for all `r ≥ 1`,
`‖iteratedDeriv k (a_d^- - ∑_{n = 0}^M c_{d, n}^- r^{-((d - 1) / 2 + n)}) r‖ ≤
C * r^{-((d - 1) / 2 + M + 1 + k)}`. -/
theorem exists_norm_iteratedDeriv_sphereFourierAmpNeg_sub_sum_le {d : ℕ} (hd : 2 ≤ d)
    (M k : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
      ‖iteratedDeriv k (fun t : ℝ ↦ sphereFourierAmpNeg d t -
          ∑ n ∈ Finset.range (M + 1),
            sphereFourierAsympCoeffNeg d n *
              ((t ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)) r‖ ≤
        C * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1 + (k : ℝ))) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedDeriv_sphereFourierAmpPos_sub_sum_le hd M k
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have hfun : (fun t : ℝ ↦ sphereFourierAmpNeg d t -
      ∑ n ∈ Finset.range (M + 1),
        sphereFourierAsympCoeffNeg d n *
          ((t ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)) =
      fun t : ℝ ↦ conj (sphereFourierAmpPos d t -
        ∑ n ∈ Finset.range (M + 1),
          sphereFourierAsympCoeffPos d n *
            ((t ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)) := by
    ext t
    rw [map_sub, map_sum, sphereFourierAmpNeg_eq_conj]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [map_mul, sphereFourierAsympCoeffNeg_eq_conj, conj_ofReal]
  rw [hfun, iteratedDeriv_conj_comp_real, Complex.norm_conj]
  exact hbd r hr

/-- **Symbol derivative bound for `sphereFourierAmpPos`**: for `2 ≤ d` and `k : ℕ`, there exists
`C > 0` such that `‖iteratedDeriv k (sphereFourierAmpPos d) r‖ ≤ C * r^{-((d - 1) / 2 + k)}` for
all `r ≥ 1`. -/
theorem exists_norm_iteratedDeriv_sphereFourierAmpPos_le {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
      ‖iteratedDeriv k (sphereFourierAmpPos d) r‖ ≤
        C * r ^ (-(((d : ℝ) - 1) / 2 + (k : ℝ))) := by
  obtain ⟨C₁, hC₁, hrem⟩ := exists_norm_iteratedDeriv_sphereFourierAmpPos_sub_sum_le hd 0 k
  set α : ℝ := ((d : ℝ) - 1) / 2
  set C₀ : ℝ := ‖sphereFourierAsympCoeffPos d 0‖ * |descPowCoeff (-α) k|
  refine ⟨C₁ + C₀ + 1, by positivity, fun r hr1 ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  let rem0 : ℝ → ℂ := fun t ↦ sphereFourierAmpPos d t -
    ∑ n ∈ Finset.range 1,
      sphereFourierAsympCoeffPos d n * ((t ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)
  let lead0 : ℝ → ℂ := fun t ↦ sphereFourierAsympCoeffPos d 0 * ((t ^ (-α) : ℝ) : ℂ)
  have hsplit : sphereFourierAmpPos d = fun t ↦ rem0 t + lead0 t := by
    ext t
    simp [rem0, lead0, α]
  have hrem_cd : ContDiffAt ℝ k rem0 r := by
    refine (((contDiffOn_sphereFourierAmpPos hd).sub ?_).contDiffAt
      (isOpen_Ioi.mem_nhds hr0)).of_le (by simp)
    exact ContDiffOn.sum fun n _ ↦ contDiffOn_const.mul (contDiffOn_ofReal_rpow_Ioi _)
  have hlead_cd : ContDiffAt ℝ k lead0 r :=
    ((contDiffOn_const.mul (contDiffOn_ofReal_rpow_Ioi (-α))).contDiffAt
      (isOpen_Ioi.mem_nhds hr0)).of_le (by simp)
  rw [hsplit, iteratedDeriv_fun_add hrem_cd hlead_cd]
  have h1 : ‖iteratedDeriv k rem0 r‖ ≤ C₁ * r ^ (-(((d : ℝ) - 1) / 2 + (k : ℝ))) := by
    have hb := hrem r hr1
    rw [Nat.cast_zero, add_zero] at hb
    have hpow : r ^ (-(((d : ℝ) - 1) / 2 + 1 + (k : ℝ))) ≤
        r ^ (-(((d : ℝ) - 1) / 2 + (k : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    exact hb.trans (mul_le_mul_of_nonneg_left hpow hC₁.le)
  have h2 : ‖iteratedDeriv k lead0 r‖ = C₀ * r ^ (-(((d : ℝ) - 1) / 2 + (k : ℝ))) := by
    dsimp [lead0]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_rpow_eq (-α) k hr0,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hr0 _),
      show -α - (k : ℝ) = -(((d : ℝ) - 1) / 2 + (k : ℝ)) by dsimp [α]; ring]
    dsimp [C₀]; ring
  calc ‖iteratedDeriv k rem0 r + iteratedDeriv k lead0 r‖
      ≤ ‖iteratedDeriv k rem0 r‖ + ‖iteratedDeriv k lead0 r‖ := norm_add_le _ _
    _ ≤ C₁ * r ^ (-(((d : ℝ) - 1) / 2 + (k : ℝ))) +
          C₀ * r ^ (-(((d : ℝ) - 1) / 2 + (k : ℝ))) := by rw [h2]; linarith
    _ ≤ (C₁ + C₀ + 1) * r ^ (-(((d : ℝ) - 1) / 2 + (k : ℝ))) := by
        have hp : 0 ≤ r ^ (-(((d : ℝ) - 1) / 2 + (k : ℝ))) := Real.rpow_nonneg hr0.le _
        nlinarith

/-- **Symbol derivative bound for `sphereFourierAmpNeg`**: for `2 ≤ d` and `k : ℕ`, there exists
`C > 0` such that `‖iteratedDeriv k (sphereFourierAmpNeg d) r‖ ≤ C * r^{-((d - 1) / 2 + k)}` for
all `r ≥ 1`. -/
theorem exists_norm_iteratedDeriv_sphereFourierAmpNeg_le {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
      ‖iteratedDeriv k (sphereFourierAmpNeg d) r‖ ≤
        C * r ^ (-(((d : ℝ) - 1) / 2 + (k : ℝ))) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedDeriv_sphereFourierAmpPos_le hd k
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have hfun : sphereFourierAmpNeg d = fun t ↦ conj (sphereFourierAmpPos d t) :=
    funext (sphereFourierAmpNeg_eq_conj d)
  rw [hfun, iteratedDeriv_conj_comp_real, Complex.norm_conj]
  exact hbd r hr

/-! ### Section 3: Multivariate Fréchet derivative remainder bounds and exact `d = 3` termination -/

private def radialRemainderProfile (d M : ℕ) (r : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi : ℝ) * Complex.I * (r : ℂ)) *
      (sphereFourierAmpPos d r -
        ∑ n ∈ Finset.range (M + 1),
          sphereFourierAsympCoeffPos d n *
            ((r ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)) +
    Complex.exp ((-2 * Real.pi : ℝ) * Complex.I * (r : ℂ)) *
      (sphereFourierAmpNeg d r -
        ∑ n ∈ Finset.range (M + 1),
          sphereFourierAsympCoeffNeg d n *
            ((r ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ))

private lemma sphereFourierRemainder_eq_radialRemainderProfile {d : ℕ} (hd : 2 ≤ d) (M : ℕ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    sphereFourierRemainder d M ξ = radialRemainderProfile d M ‖ξ‖ := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [sphereFourierRemainder_def, sphereMeasureFourier_eq_exp_mul_amp hd hξ,
    sphereFourierAsympMain_def, radialRemainderProfile]
  have hsum : ∑ n ∈ Finset.range (M + 1),
      (sphereFourierAsympCoeffPos d n * Complex.exp (2 * Real.pi * Complex.I * ‖ξ‖) +
        sphereFourierAsympCoeffNeg d n * Complex.exp (-2 * Real.pi * Complex.I * ‖ξ‖)) *
      (‖ξ‖ : ℂ) ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ)) : ℂ) =
      Complex.exp ((2 * Real.pi : ℝ) * Complex.I * (‖ξ‖ : ℂ)) *
        (∑ n ∈ Finset.range (M + 1),
          sphereFourierAsympCoeffPos d n *
            ((‖ξ‖ ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)) +
      Complex.exp ((-2 * Real.pi : ℝ) * Complex.I * (‖ξ‖ : ℂ)) *
        (∑ n ∈ Finset.range (M + 1),
          sphereFourierAsympCoeffNeg d n *
            ((‖ξ‖ ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcpow : (‖ξ‖ : ℂ) ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ)) : ℂ) =
        ((‖ξ‖ ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ) := by
      rw [show (-(((d : ℝ) - 1) / 2 + (n : ℝ)) : ℂ) =
          ((-(((d : ℝ) - 1) / 2 + (n : ℝ)) : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow hr.le]
    rw [hcpow]; push_cast; ring
  rw [hsum]; push_cast; ring

private lemma contDiffOn_radialRemainderProfile {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ContDiffOn ℝ ∞ (radialRemainderProfile d M) (Ioi 0) := by
  have hexp_pos : ContDiffOn ℝ ∞
      (fun r : ℝ ↦ Complex.exp ((2 * Real.pi : ℝ) * Complex.I * (r : ℂ))) (Ioi 0) :=
    (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffOn
  have hexp_neg : ContDiffOn ℝ ∞
      (fun r : ℝ ↦ Complex.exp ((-2 * Real.pi : ℝ) * Complex.I * (r : ℂ))) (Ioi 0) :=
    (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffOn
  have hsum_pos : ContDiffOn ℝ ∞ (fun r : ℝ ↦ ∑ n ∈ Finset.range (M + 1),
      sphereFourierAsympCoeffPos d n *
        ((r ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)) (Ioi 0) :=
    ContDiffOn.sum fun n _ ↦ contDiffOn_const.mul (contDiffOn_ofReal_rpow_Ioi _)
  have hsum_neg : ContDiffOn ℝ ∞ (fun r : ℝ ↦ ∑ n ∈ Finset.range (M + 1),
      sphereFourierAsympCoeffNeg d n *
        ((r ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)) (Ioi 0) :=
    ContDiffOn.sum fun n _ ↦ contDiffOn_const.mul (contDiffOn_ofReal_rpow_Ioi _)
  exact (hexp_pos.mul ((contDiffOn_sphereFourierAmpPos hd).sub hsum_pos)).add
    (hexp_neg.mul ((contDiffOn_sphereFourierAmpNeg hd).sub hsum_neg))

/-- `sphereFourierRemainder d M` is $C^\infty$-smooth away from the origin for `2 ≤ d`. -/
@[fun_prop]
theorem contDiffOn_sphereFourierRemainder {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ContDiffOn ℝ ∞ (sphereFourierRemainder d M)
      {ξ : EuclideanSpace ℝ (Fin d) | ξ ≠ 0} := by
  have hnorm : ContDiffOn ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖)
      {ξ : EuclideanSpace ℝ (Fin d) | ξ ≠ 0} :=
    contDiffOn_id.norm ℝ fun ξ hξ ↦ hξ
  have hcomp : ContDiffOn ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ radialRemainderProfile d M ‖ξ‖)
      {ξ : EuclideanSpace ℝ (Fin d) | ξ ≠ 0} :=
    (contDiffOn_radialRemainderProfile hd M).comp hnorm fun ξ hξ ↦ norm_pos_iff.mpr hξ
  exact hcomp.congr fun ξ hξ ↦ sphereFourierRemainder_eq_radialRemainderProfile hd M hξ

private lemma exists_norm_iteratedDeriv_radialRemainderProfile_le {d : ℕ} (hd : 2 ≤ d)
    (M j : ℕ) :
    ∃ A > 0, ∀ r : ℝ, 1 ≤ r →
      ‖iteratedDeriv j (radialRemainderProfile d M) r‖ ≤
        A * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1)) := by
  let ρpos : ℝ → ℂ := fun t ↦ sphereFourierAmpPos d t -
    ∑ n ∈ Finset.range (M + 1),
      sphereFourierAsympCoeffPos d n * ((t ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)
  let ρneg : ℝ → ℂ := fun t ↦ sphereFourierAmpNeg d t -
    ∑ n ∈ Finset.range (M + 1),
      sphereFourierAsympCoeffNeg d n * ((t ^ (-(((d : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)
  let epos : ℝ → ℂ := fun t ↦ Complex.exp ((2 * Real.pi : ℝ) * Complex.I * (t : ℂ))
  let eneg : ℝ → ℂ := fun t ↦ Complex.exp ((-2 * Real.pi : ℝ) * Complex.I * (t : ℂ))
  have hρpos_ex : ∀ ℓ : ℕ, ∃ B > 0, ∀ r : ℝ, 1 ≤ r →
      ‖iteratedDeriv ℓ ρpos r‖ ≤ B * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1 + (ℓ : ℝ))) :=
    fun ℓ ↦ exists_norm_iteratedDeriv_sphereFourierAmpPos_sub_sum_le hd M ℓ
  have hρneg_ex : ∀ ℓ : ℕ, ∃ B > 0, ∀ r : ℝ, 1 ≤ r →
      ‖iteratedDeriv ℓ ρneg r‖ ≤ B * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1 + (ℓ : ℝ))) :=
    fun ℓ ↦ exists_norm_iteratedDeriv_sphereFourierAmpNeg_sub_sum_le hd M ℓ
  choose Bpos hBpos_pos hBpos using hρpos_ex
  choose Bneg hBneg_pos hBneg using hρneg_ex
  set A₀ : ℝ := ∑ m ∈ Finset.range (j + 1),
    (j.choose m : ℝ) * (2 * Real.pi) ^ m * (Bpos (j - m) + Bneg (j - m))
  have hA₀_pos : 0 < A₀ := by
    dsimp [A₀]
    refine Finset.sum_pos (fun m hm ↦ ?_) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero j))
    have hch : (0 : ℝ) < (j.choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
    have hb1 := hBpos_pos (j - m)
    have hb2 := hBneg_pos (j - m)
    positivity
  refine ⟨A₀, hA₀_pos, fun r hr1 ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hepos_cd : ContDiffAt ℝ j epos r :=
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffAt
  have heneg_cd : ContDiffAt ℝ j eneg r :=
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffAt
  have hρpos_cd : ContDiffAt ℝ j ρpos r := by
    refine (((contDiffOn_sphereFourierAmpPos hd).sub ?_).contDiffAt
      (isOpen_Ioi.mem_nhds hr0)).of_le (by simp)
    exact ContDiffOn.sum fun n _ ↦ contDiffOn_const.mul (contDiffOn_ofReal_rpow_Ioi _)
  have hρneg_cd : ContDiffAt ℝ j ρneg r := by
    refine (((contDiffOn_sphereFourierAmpNeg hd).sub ?_).contDiffAt
      (isOpen_Ioi.mem_nhds hr0)).of_le (by simp)
    exact ContDiffOn.sum fun n _ ↦ contDiffOn_const.mul (contDiffOn_ofReal_rpow_Ioi _)
  change ‖iteratedDeriv j (fun t ↦ epos t * ρpos t + eneg t * ρneg t) r‖ ≤ _
  rw [iteratedDeriv_fun_add (hepos_cd.mul hρpos_cd) (heneg_cd.mul hρneg_cd),
    iteratedDeriv_fun_mul hepos_cd hρpos_cd, iteratedDeriv_fun_mul heneg_cd hρneg_cd]
  rw [show A₀ * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1)) =
      ∑ m ∈ Finset.range (j + 1),
        (j.choose m : ℝ) * (2 * Real.pi) ^ m * (Bpos (j - m) + Bneg (j - m)) *
          r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1)) from Finset.sum_mul _ _ _]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hep_norm : ‖iteratedDeriv m epos r‖ = (2 * Real.pi) ^ m := by
    dsimp [epos]
    rw [iteratedDeriv_exp_I_mul_real (2 * Real.pi) m r, norm_mul, norm_pow,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      norm_I, mul_one, Complex.norm_exp]
    have hre : (((2 * Real.pi : ℝ) : ℂ) * Complex.I * (r : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
  have hen_norm : ‖iteratedDeriv m eneg r‖ = (2 * Real.pi) ^ m := by
    dsimp [eneg]
    rw [iteratedDeriv_exp_I_mul_real (-2 * Real.pi) m r, norm_mul, norm_pow,
      norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show |-2 * Real.pi| = 2 * Real.pi by rw [abs_of_neg (by linarith [Real.pi_pos])]; ring,
      norm_I, mul_one, Complex.norm_exp]
    have hre : (((-2 * Real.pi : ℝ) : ℂ) * Complex.I * (r : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
  have hpow_le : r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1 + ((j - m : ℕ) : ℝ))) ≤
      r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [(j - m).cast_nonneg (α := ℝ)])
  have hb1 : ‖iteratedDeriv (j - m) ρpos r‖ ≤
      Bpos (j - m) * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1)) :=
    (hBpos (j - m) r hr1).trans (mul_le_mul_of_nonneg_left hpow_le (hBpos_pos (j - m)).le)
  have hb2 : ‖iteratedDeriv (j - m) ρneg r‖ ≤
      Bneg (j - m) * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1)) :=
    (hBneg (j - m) r hr1).trans (mul_le_mul_of_nonneg_left hpow_le (hBneg_pos (j - m)).le)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hep_norm, hen_norm]
  calc (j.choose m : ℝ) * (2 * Real.pi) ^ m * ‖iteratedDeriv (j - m) ρpos r‖ +
        (j.choose m : ℝ) * (2 * Real.pi) ^ m * ‖iteratedDeriv (j - m) ρneg r‖
      ≤ (j.choose m : ℝ) * (2 * Real.pi) ^ m *
          (Bpos (j - m) * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1))) +
        (j.choose m : ℝ) * (2 * Real.pi) ^ m *
          (Bneg (j - m) * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 (by positivity))
          (mul_le_mul_of_nonneg_left hb2 (by positivity))
    _ = (j.choose m : ℝ) * (2 * Real.pi) ^ m * (Bpos (j - m) + Bneg (j - m)) *
          r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1)) := by ring

private lemma exists_norm_iteratedFDeriv_euclidean_norm_le (d i : ℕ) (hi : 1 ≤ i) :
    ∃ K ≥ 1, ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖iteratedFDeriv ℝ i (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) ξ‖ ≤ K := by
  have hU_open : IsOpen ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ) := isOpen_compl_singleton
  have hN_cd : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ) :=
    contDiffOn_id.norm ℝ fun y hy ↦ mem_compl_singleton_iff.mp hy
  have hcont_U : ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) y‖)
      ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ) := by
    have hc := (hN_cd.continuousOn_iteratedFDerivWithin (m := i) (by simp)
      hU_open.uniqueDiffOn).norm
    exact hc.congr fun y hy ↦ by
      dsimp only
      rw [iteratedFDerivWithin_of_isOpen i hU_open hy]
  have hsphere_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
      ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ) :=
    subset_compl_singleton_iff.mpr fun h0 ↦ by simp at h0
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).bddAbove_image
    (hcont_U.mono hsphere_sub)
  refine ⟨max 1 B, le_max_left 1 B, fun ξ hξ ↦ ?_⟩
  set r : ℝ := ‖ξ‖
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hξ
  let v : EuclideanSpace ℝ (Fin d) := r⁻¹ • ξ
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v, r]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  have hv_mem : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hv_norm
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
  have hrv : r • v = ξ := by
    dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  let u : ℝˣ := Units.mk0 r hr_pos.ne'
  let g : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft u
  let N : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y‖
  have hg_apply : ∀ y : EuclideanSpace ℝ (Fin d), g y = r • y := fun _ ↦ rfl
  have hcomp_eq : N ∘ g = r • N := by
    ext y
    change ‖r • y‖ = r * ‖y‖
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
  have hchain := g.iteratedFDerivWithin_comp_right N uniqueDiffOn_univ (mem_univ (g v)) i
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hchain
  have hlhs : iteratedFDeriv ℝ i (N ∘ g) v = r • iteratedFDeriv ℝ i N v := by
    rw [hcomp_eq]
    exact iteratedFDeriv_const_smul_apply (contDiffAt_norm (n := i) ℝ hv_ne)
  have hrhs :
      ((iteratedFDeriv ℝ i N (g v)).compContinuousLinearMap fun _ ↦
        (g : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) =
        r ^ i • iteratedFDeriv ℝ i N ξ := by
    ext m
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hg_apply v, hrv, smul_apply]
    simp_rw [show ∀ j,
        (g : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (m j) = r • m j
        from fun j ↦ rfl]
    rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
  rw [hlhs, hrhs] at hchain
  have hnorm_eq : r * ‖iteratedFDeriv ℝ i N v‖ = r ^ i * ‖iteratedFDeriv ℝ i N ξ‖ := by
    have h := congrArg norm hchain
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg hr_pos.le,
      Real.norm_of_nonneg (pow_nonneg hr_pos.le i)] at h
  have hr_le_pow : r ≤ r ^ i := by
    simpa using pow_le_pow_right₀ hξ hi
  have hmul_le : r * ‖iteratedFDeriv ℝ i N ξ‖ ≤ r * ‖iteratedFDeriv ℝ i N v‖ := by
    calc r * ‖iteratedFDeriv ℝ i N ξ‖
        ≤ r ^ i * ‖iteratedFDeriv ℝ i N ξ‖ :=
          mul_le_mul_of_nonneg_right hr_le_pow (norm_nonneg _)
      _ = r * ‖iteratedFDeriv ℝ i N v‖ := hnorm_eq.symm
  have hle_v : ‖iteratedFDeriv ℝ i N ξ‖ ≤ ‖iteratedFDeriv ℝ i N v‖ :=
    le_of_mul_le_mul_left hmul_le hr_pos
  exact hle_v.trans ((hB (mem_image_of_mem _ hv_mem)).trans (le_max_right 1 B))

/-- **All-order Fréchet derivative remainder bound**: for `2 ≤ d` and `M, k : ℕ`, there exists
`C > 0` such that for all `ξ : EuclideanSpace ℝ (Fin d)` with `1 ≤ ‖ξ‖`,
`‖iteratedFDeriv ℝ k (sphereFourierRemainder d M) ξ‖ ≤ C * ‖ξ‖^{-((d - 1) / 2 + M + 1)}`. -/
theorem exists_norm_iteratedFDeriv_sphereFourierRemainder_le {d : ℕ} (hd : 2 ≤ d) (M k : ℕ) :
    ∃ C > 0, ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖iteratedFDeriv ℝ k (sphereFourierRemainder d M) ξ‖ ≤
        C * ‖ξ‖ ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let s : Set E := {ξ : E | 0 < ‖ξ‖}
  have hs_open : IsOpen s := isOpen_lt continuous_const continuous_norm
  have hA_ex : ∀ j : ℕ, ∃ A > 0, ∀ r : ℝ, 1 ≤ r →
      ‖iteratedDeriv j (radialRemainderProfile d M) r‖ ≤
        A * r ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1)) :=
    fun j ↦ exists_norm_iteratedDeriv_radialRemainderProfile_le hd M j
  choose A hA_pos hA_bd using hA_ex
  set Am : ℝ := ∑ j ∈ Finset.range (k + 1), A j
  have hAm_pos : 0 < Am :=
    Finset.sum_pos (fun j _ ↦ hA_pos j) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
  have hK_ex : ∀ i : {i : ℕ // 1 ≤ i}, ∃ K ≥ 1, ∀ ξ : E, 1 ≤ ‖ξ‖ →
      ‖iteratedFDeriv ℝ i.1 (fun y : E ↦ ‖y‖) ξ‖ ≤ K :=
    fun i ↦ exists_norm_iteratedFDeriv_euclidean_norm_le d i.1 i.2
  choose K hK_ge1 hK_bd using hK_ex
  let fk : ℕ → ℝ := fun m ↦ if h : 1 ≤ m then K ⟨m, h⟩ else 0
  have hfk_nonneg : ∀ m : ℕ, 0 ≤ fk m := fun m ↦ by
    dsimp [fk]
    split_ifs with h
    · exact zero_le_one.trans (hK_ge1 ⟨m, h⟩)
    · exact le_rfl
  set Dm : ℝ := 1 + ∑ i ∈ Finset.Icc 1 k, fk i
  have hDm_nonneg_sum : 0 ≤ ∑ i ∈ Finset.Icc 1 k, fk i :=
    Finset.sum_nonneg fun i _ ↦ hfk_nonneg i
  have hDm_ge1 : 1 ≤ Dm := by dsimp [Dm]; linarith
  have hDm_pos : 0 < Dm := lt_of_lt_of_le zero_lt_one hDm_ge1
  set C : ℝ := (k ! : ℝ) * Am * Dm ^ k
  have hC_pos : 0 < C := by
    have hk_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    positivity
  refine ⟨C, hC_pos, fun ξ hξ1 ↦ ?_⟩
  have hr0 : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hξ1
  have hξ_mem : ξ ∈ s := hr0
  have hnorm_cd : ContDiffOn ℝ ∞ (fun y : E ↦ ‖y‖) s :=
    contDiffOn_id.norm ℝ fun y hy ↦ norm_pos_iff.mp hy
  have hmaps : MapsTo (fun y : E ↦ ‖y‖) s (Ioi 0) := fun _ hy ↦ hy
  have hev : sphereFourierRemainder d M =ᶠ[𝓝 ξ]
      (radialRemainderProfile d M) ∘ (fun y : E ↦ ‖y‖) := by
    filter_upwards [hs_open.mem_nhds hξ_mem] with y (hy : 0 < ‖y‖)
    exact sphereFourierRemainder_eq_radialRemainderProfile hd M (norm_pos_iff.mp hy)
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen k hs_open hξ_mem]
  have hcomp := norm_iteratedFDerivWithin_comp_le
    (contDiffOn_radialRemainderProfile hd M) hnorm_cd (by simp)
    isOpen_Ioi.uniqueDiffOn hs_open.uniqueDiffOn hmaps hξ_mem
    (C := Am * ‖ξ‖ ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1))) (D := Dm)
    (fun j hj ↦ by
      rw [iteratedFDerivWithin_of_isOpen j isOpen_Ioi hr0,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hAj_le : A j ≤ Am :=
        Finset.single_le_sum (fun m _ ↦ (hA_pos m).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      exact (hA_bd j ‖ξ‖ hξ1).trans
        (mul_le_mul_of_nonneg_right hAj_le (Real.rpow_nonneg hr0.le _)))
    (fun i hi1 hik ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hs_open hξ_mem]
      have hKi_le_Dm : K ⟨i, hi1⟩ ≤ Dm := by
        have hmem : i ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hi1, hik⟩
        have hterm : fk i = K ⟨i, hi1⟩ := by simp [fk, hi1]
        have hle_sum : fk i ≤ ∑ m ∈ Finset.Icc 1 k, fk m :=
          Finset.single_le_sum (fun m _ ↦ hfk_nonneg m) hmem
        dsimp [Dm]; linarith
      have hDm_pow : Dm ≤ Dm ^ i := by simpa using pow_le_pow_right₀ hDm_ge1 hi1
      exact (hK_bd ⟨i, hi1⟩ ξ hξ1).trans (hKi_le_Dm.trans hDm_pow))
  exact hcomp.trans_eq (by dsimp [C]; ring)

/-- **First Fréchet derivative remainder bound**: for `2 ≤ d` and `M : ℕ`, there exists `C > 0`
such that `‖fderiv ℝ (sphereFourierRemainder d M) ξ‖ ≤ C * ‖ξ‖^{-((d - 1) / 2 + M + 1)}` for all
`1 ≤ ‖ξ‖`. -/
theorem exists_norm_fderiv_sphereFourierRemainder_le {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ∃ C > 0, ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖fderiv ℝ (sphereFourierRemainder d M) ξ‖ ≤
        C * ‖ξ‖ ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_sphereFourierRemainder_le hd M 1
  exact ⟨C, hC, fun ξ hξ ↦ by simpa [norm_iteratedFDeriv_one] using hbd ξ hξ⟩

/-- **Pointwise large-argument remainder bound**: for `2 ≤ d` and `M : ℕ`, there exists `C > 0`
such that `‖sphereFourierRemainder d M ξ‖ ≤ C * ‖ξ‖^{-((d - 1) / 2 + M + 1)}` for all `1 ≤ ‖ξ‖`. -/
theorem exists_norm_sphereFourierRemainder_le {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ∃ C > 0, ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖sphereFourierRemainder d M ξ‖ ≤
        C * ‖ξ‖ ^ (-(((d : ℝ) - 1) / 2 + (M : ℝ) + 1)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_sphereFourierRemainder_le hd M 0
  exact ⟨C, hC, fun ξ hξ ↦ by simpa [norm_iteratedFDeriv_zero] using hbd ξ hξ⟩

/-- **Exact Hankel termination in `d = 3`**: for every truncation order `M : ℕ` and every nonzero
`ξ : EuclideanSpace ℝ (Fin 3)`, `sphereFourierRemainder 3 M ξ = 0` identically. -/
theorem sphereFourierRemainder_three_eq_zero (M : ℕ)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    sphereFourierRemainder 3 M ξ = 0 := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hpos_zero : sphereFourierAmpPos 3 ‖ξ‖ -
      ∑ n ∈ Finset.range (M + 1),
        sphereFourierAsympCoeffPos 3 n *
          ((‖ξ‖ ^ (-((((3 : ℕ) : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ) = 0 := by
    rw [sphereFourierAmpPos_sub_sum_eq 3 M hr,
      show (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 by norm_num,
      Complex.hankelAmplitude_one_half]
    have hsum1 : ∑ n ∈ Finset.range (M + 1),
        Complex.I ^ n * (Real.hankelCoeff (1 / 2) n : ℂ) *
          ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) ^ (-(n : ℤ)) = 1 := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, Real.hankelCoeff_one_half M, ofReal_zero,
          mul_zero, zero_mul, add_zero]
    rw [hsum1, sub_self, mul_zero]
  have hneg_zero : sphereFourierAmpNeg 3 ‖ξ‖ -
      ∑ n ∈ Finset.range (M + 1),
        sphereFourierAsympCoeffNeg 3 n *
          ((‖ξ‖ ^ (-((((3 : ℕ) : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ) = 0 := by
    have hconj : sphereFourierAmpNeg 3 ‖ξ‖ -
        ∑ n ∈ Finset.range (M + 1),
          sphereFourierAsympCoeffNeg 3 n *
            ((‖ξ‖ ^ (-((((3 : ℕ) : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ) =
        conj (sphereFourierAmpPos 3 ‖ξ‖ -
          ∑ n ∈ Finset.range (M + 1),
            sphereFourierAsympCoeffPos 3 n *
              ((‖ξ‖ ^ (-((((3 : ℕ) : ℝ) - 1) / 2 + (n : ℝ))) : ℝ) : ℂ)) := by
      rw [map_sub, map_sum, sphereFourierAmpNeg_eq_conj]
      congr 1
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [map_mul, sphereFourierAsympCoeffNeg_eq_conj, conj_ofReal]
    rw [hconj, hpos_zero, map_zero]
  rw [sphereFourierRemainder_eq_radialRemainderProfile (by decide) M hξ, radialRemainderProfile,
    hpos_zero, hneg_zero, mul_zero, mul_zero, add_zero]

end MeasureTheory

end
