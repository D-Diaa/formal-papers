module

public import PaperLib.Analysis.Asymptotics.Tauberian.InghamKernel
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Saddle-Point Integral Asymptotics for Ingham's Tauberian Theorem

This module defines the Ingham asymptotic model `inghamModel` and proves the Fejér-smoothed
saddle-point integral limit `tendsto_saddle_integral` from uniform Stolz-sector Laplace asymptotics
via dominated convergence and the Gaussian integral.

## Main declarations

- **Ingham model (`Asymptotics`)**: `inghamCoeff`, `inghamCoeff_def`, `inghamCoeff_pos`,
  `inghamModel`, `inghamModel_def`, `inghamModel_eq`, `inghamModel_pos`.
- **Saddle-point integral (`Asymptotics`)**: `tendsto_saddle_integral`.
-/

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-- Polynomial prefactor in Ingham's asymptotic model:
$c(\rho, \tau, \xi, N) = \frac{\rho \, \xi^{(2\tau + 1)/4}}{2\sqrt{\pi}\, N^{(2\tau + 3)/4}}$. -/
@[expose] public noncomputable def inghamCoeff (ρ τ ξ : ℝ) (N : ℕ) : ℝ :=
  ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi * (N : ℝ) ^ ((2 * τ + 3) / 4))

/-- Definitional unfolding of `inghamCoeff`. -/
public lemma inghamCoeff_def (ρ τ ξ : ℝ) (N : ℕ) :
    inghamCoeff ρ τ ξ N =
      ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi * (N : ℝ) ^ ((2 * τ + 3) / 4)) :=
  rfl

/-- Positivity of `inghamCoeff` for positive parameters and $N \ge 1$. -/
public lemma inghamCoeff_pos {ρ τ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) {N : ℕ} (hN : 1 ≤ N) :
    0 < inghamCoeff ρ τ ξ N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [inghamCoeff_def]
  positivity

/-- Ingham's Tauberian model function:
$M_{\mathrm{Ing}}(\rho, \tau, \xi, N) = c(\rho, \tau, \xi, N)\,\mathrm{e}^{2\sqrt{\xi N}}$. -/
@[expose] public noncomputable def inghamModel (ρ τ ξ : ℝ) (N : ℕ) : ℝ :=
  inghamCoeff ρ τ ξ N * Real.exp (2 * Real.sqrt (ξ * N))

/-- Definitional unfolding of `inghamModel`. -/
public lemma inghamModel_def (ρ τ ξ : ℝ) (N : ℕ) :
    inghamModel ρ τ ξ N = inghamCoeff ρ τ ξ N * Real.exp (2 * Real.sqrt (ξ * N)) :=
  rfl

/-- Expanded formula for `inghamModel`. -/
public lemma inghamModel_eq (ρ τ ξ : ℝ) (N : ℕ) :
    inghamModel ρ τ ξ N =
      ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi * (N : ℝ) ^ ((2 * τ + 3) / 4)) *
        Real.exp (2 * Real.sqrt (ξ * N)) :=
  rfl

/-- Positivity of `inghamModel` for positive parameters and $N \ge 1$. -/
public lemma inghamModel_pos {ρ τ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) {N : ℕ} (hN : 1 ≤ N) :
    0 < inghamModel ρ τ ξ N := by
  rw [inghamModel_def]
  exact mul_pos (inghamCoeff_pos hρ hξ hN) (Real.exp_pos _)

private lemma cpow_ofReal_mul {y : ℝ} (hy : 0 < y) {w : ℂ} (hw : w ≠ 0) (r : ℂ) :
    ((y : ℂ) * w) ^ r = (y : ℂ) ^ r * w ^ r := by
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hy' hw), Complex.log_ofReal_mul hy hw,
    add_mul, Complex.exp_add, Complex.cpow_def_of_ne_zero hy', Complex.cpow_def_of_ne_zero hw,
    Complex.ofReal_log hy.le]

private lemma laplace_fejer_tsum_eq_integral {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n)
    (hR_sum : ∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦ R n * Real.exp (-(n : ℝ) * y))
    {y H : ℝ} (hy : 0 < y) (hH : 0 < H) (a : ℝ) :
    ∑' n : ℕ, R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H) =
      (∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (-Complex.I * v * a / H) *
        (∑' n : ℕ, (R n : ℂ) * Complex.exp (-(n : ℂ) * (y - Complex.I * (v / H))))).re := by
  let F : ℕ → ℝ → ℂ := fun n v ↦
    ((1 - |v| : ℝ) : ℂ) * Complex.exp (-Complex.I * v * a / H) *
      ((R n : ℂ) * Complex.exp (-(n : ℂ) * (y - Complex.I * (v / H))))
  have hF_fac : ∀ n v, F n v = ((R n * Real.exp (-(n : ℝ) * y) : ℝ) : ℂ) *
      (((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * v * ((((n : ℝ) - a) / H : ℝ) : ℂ))) := by
    intro n v
    simp only [F]
    have hexp : ((Real.exp (-(n : ℝ) * y) : ℝ) : ℂ) = Complex.exp (-(n : ℂ) * y) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [Complex.ofReal_mul, hexp,
      show ((1 - |v| : ℝ) : ℂ) * Complex.exp (-Complex.I * v * a / H) *
          ((R n : ℂ) * Complex.exp (-(n : ℂ) * (y - Complex.I * (v / H)))) =
        (R n : ℂ) * (((1 - |v| : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * v * a / H) *
            Complex.exp (-(n : ℂ) * (y - Complex.I * (v / H))))) by ring,
      show (R n : ℂ) * Complex.exp (-(n : ℂ) * y) *
          (((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * v * ((((n : ℝ) - a) / H : ℝ) : ℂ))) =
        (R n : ℂ) * (((1 - |v| : ℝ) : ℂ) *
          (Complex.exp (-(n : ℂ) * y) *
            Complex.exp (Complex.I * v * ((((n : ℝ) - a) / H : ℝ) : ℂ)))) by ring]
    congr 2
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hH.ne']
    ring
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦ by
    refine ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).mul ?_).mul
      (continuous_const.mul (Complex.continuous_exp.comp ?_))
    · exact Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).div_const _)
    · exact continuous_const.mul (continuous_const.sub
        (continuous_const.mul (Complex.continuous_ofReal.div_const _)))
  have hF_norm : ∀ n : ℕ, ∀ v ∈ Ioc (-1 : ℝ) 1, ‖F n v‖ ≤ R n * Real.exp (-(n : ℝ) * y) := by
    intro n v hv
    have habs : |v| ≤ 1 := abs_le.mpr ⟨hv.1.le, hv.2⟩
    have h1 : ‖((1 - |v| : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr habs)]
      linarith [abs_nonneg v]
    have h2 : ‖Complex.exp (-Complex.I * v * a / H)‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-Complex.I * (v : ℂ) * (a : ℂ) / (H : ℂ)).re = 0 := by
        rw [show -Complex.I * (v : ℂ) * (a : ℂ) / (H : ℂ) =
          ((-(v * a / H) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp
      rw [hre, Real.exp_zero]
    have h3 : ‖(R n : ℂ) * Complex.exp (-(n : ℂ) * (y - Complex.I * (v / H)))‖ =
        R n * Real.exp (-(n : ℝ) * y) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR_nonneg n), Complex.norm_exp]
      congr 2
      rw [show -(n : ℂ) * ((y : ℂ) - Complex.I * ((v : ℂ) / (H : ℂ))) =
        ((-(n : ℝ) * y : ℝ) : ℂ) + (((n : ℝ) * v / H : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp
    calc ‖F n v‖
        = ‖((1 - |v| : ℝ) : ℂ)‖ * ‖Complex.exp (-Complex.I * v * a / H)‖ *
            ‖(R n : ℂ) * Complex.exp (-(n : ℂ) * (y - Complex.I * (v / H)))‖ := by
          simp only [F, norm_mul]
      _ ≤ 1 * 1 * (R n * Real.exp (-(n : ℝ) * y)) :=
          mul_le_mul (mul_le_mul h1 h2.le (norm_nonneg _) zero_le_one) h3.le (norm_nonneg _)
            (by norm_num)
      _ = R n * Real.exp (-(n : ℝ) * y) := by ring
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioc (-1 : ℝ) 1) volume := fun n ↦
    (hF_cont n).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hF_sum : Summable fun n : ℕ ↦ ∫ v in Ioc (-1 : ℝ) 1, ‖F n v‖ := by
    refine ((hR_sum y hy).mul_left 2).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc ∫ v in Ioc (-1 : ℝ) 1, ‖F n v‖
        ≤ ∫ _ in Ioc (-1 : ℝ) 1, (R n * Real.exp (-(n : ℝ) * y)) :=
          setIntegral_mono_on (hF_int n).norm (integrableOn_const (by simp))
            measurableSet_Ioc fun v hv ↦ hF_norm n v hv
      _ = 2 * (R n * Real.exp (-(n : ℝ) * y)) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          norm_num
  have h_tsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have h_lhs : ∑' n : ℕ, ∫ v in Ioc (-1 : ℝ) 1, F n v =
      ∑' n : ℕ, ((R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H) : ℝ) : ℂ) := by
    refine tsum_congr fun n ↦ ?_
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    simp_rw [hF_fac n]
    rw [intervalIntegral.integral_const_mul, ← fejerKernel_eq_intervalIntegral]
    push_cast; ring
  have h_rhs : ∫ v in Ioc (-1 : ℝ) 1, ∑' n : ℕ, F n v =
      ∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (-Complex.I * v * a / H) *
        (∑' n : ℕ, (R n : ℂ) * Complex.exp (-(n : ℂ) * (y - Complex.I * (v / H)))) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    simp only [F]
    exact tsum_mul_left
  have h_eq : ∑' n : ℕ, ((R n * Real.exp (-(n : ℝ) * y) *
        fejerKernel (((n : ℝ) - a) / H) : ℝ) : ℂ) =
      ∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (-Complex.I * v * a / H) *
        (∑' n : ℕ, (R n : ℂ) * Complex.exp (-(n : ℂ) * (y - Complex.I * (v / H)))) :=
    h_lhs.symm.trans (h_tsum.trans h_rhs)
  have hsum_real : Summable fun n : ℕ ↦
      R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H) := by
    refine (hR_sum y hy).of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (hR_nonneg n) (Real.exp_pos _).le) (fejerKernel_nonneg _))
      fun n ↦ mul_le_of_le_one_right (mul_nonneg (hR_nonneg n) (Real.exp_pos _).le)
        (fejerKernel_le_one _)
  have h_ofReal := congrArg Complex.re (Complex.ofRealCLM.map_tsum hsum_real ▸ h_eq)
  simpa using h_ofReal

private lemma saddle_phase_identity {ξ : ℝ} (hξ : 0 < ξ) {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    let y : ℝ := Real.sqrt (ξ / N)
    let S : ℝ := Real.sqrt (ξ * N)
    let z : ℂ := (y : ℂ) * (1 - Complex.I * u)
    (ξ : ℂ) / z + (N : ℂ) * y - Complex.I * (N : ℂ) * y * u =
      2 * (S : ℂ) - (S : ℂ) * (u : ℂ) ^ 2 / (1 - Complex.I * u) := by
  intro y S z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hw_ne : (1 : ℂ) - Complex.I * u ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith
  have hξ_div_y : ξ / y = S := by
    dsimp only [y, S]
    rw [Real.sqrt_div hξ.le, div_div_eq_mul_div, Real.sqrt_mul hξ.le]
    field_simp [(Real.sqrt_pos.mpr hξ).ne']
    rw [Real.sq_sqrt hξ.le]
  have hN_mul_y : (N : ℝ) * y = S := by
    dsimp only [y, S]
    rw [Real.sqrt_div hξ.le, mul_div_assoc', Real.sqrt_mul hξ.le]
    field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
    rw [Real.sq_sqrt hN_pos.le]
  have hz_eq : (ξ : ℂ) / z = (S : ℂ) / (1 - Complex.I * u) := by
    dsimp only [z]
    rw [div_mul_eq_div_div, ← Complex.ofReal_div, hξ_div_y]
  have hNy_eq : (N : ℂ) * (y : ℂ) = (S : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hN_mul_y]
  rw [hz_eq, show (N : ℂ) * (y : ℂ) = (S : ℂ) from hNy_eq,
    show Complex.I * (N : ℂ) * (y : ℂ) * (u : ℂ) = Complex.I * ((N : ℂ) * (y : ℂ)) * u by ring,
    hNy_eq]
  field_simp [hw_ne]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (S : ℂ) * (u : ℂ) ^ 2 * hI

private lemma saddle_prefactor_eq {ρ τ ξ δ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) (hδ : 0 < δ)
    {N : ℕ} (hN : 1 ≤ N) :
    let y : ℝ := Real.sqrt (ξ / N)
    let H : ℝ := δ / y
    let S : ℝ := Real.sqrt (ξ * N)
    let s : ℝ := δ / Real.sqrt S
    (s / H) * ρ * y ^ τ / inghamCoeff ρ τ ξ N = 2 * Real.sqrt Real.pi := by
  intro y H S s
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hy_pow : y = ξ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [y]
    rw [Real.sqrt_eq_rpow, Real.div_rpow hξ.le hN_pos.le,
      Real.rpow_neg hN_pos.le, div_eq_mul_inv]
  have hs_div_H : s / H = ξ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    dsimp only [s, H]
    rw [show (δ / Real.sqrt S) / (δ / y) = y / Real.sqrt S by field_simp [hδ.ne'],
      show Real.sqrt S = S ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow S,
      show S = (ξ * N) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
      ← Real.rpow_mul (mul_nonneg hξ.le hN_pos.le),
      Real.mul_rpow hξ.le hN_pos.le, hy_pow]
    norm_num
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hξ.le, ← Real.rpow_neg hN_pos.le]
    calc ξ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ ^ (-(1 / 4 : ℝ)) *
          (N : ℝ) ^ (-(1 / 4 : ℝ)))
        = (ξ ^ (1 / 2 : ℝ) * ξ ^ (-(1 / 4 : ℝ))) *
            ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
      _ = ξ ^ ((1 / 2 : ℝ) + -(1 / 4 : ℝ)) *
            (N : ℝ) ^ (-(1 / 2 : ℝ) + -(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hξ, ← Real.rpow_add hN_pos]
      _ = ξ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by norm_num
  have hy_cpow : y ^ τ = ξ ^ (τ / 2) * (N : ℝ) ^ (-(τ / 2)) := by
    rw [hy_pow, Real.mul_rpow (Real.rpow_nonneg hξ.le _) (Real.rpow_nonneg hN_pos.le _),
      ← Real.rpow_mul hξ.le, ← Real.rpow_mul hN_pos.le]
    ring_nf
  have hprod : (s / H) * ρ * y ^ τ =
      ρ * ξ ^ ((2 * τ + 1) / 4) * (N : ℝ) ^ (-((2 * τ + 3) / 4)) := by
    rw [hs_div_H, hy_cpow]
    calc (ξ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) * ρ *
          (ξ ^ (τ / 2) * (N : ℝ) ^ (-(τ / 2)))
        = ρ * (ξ ^ (1 / 4 : ℝ) * ξ ^ (τ / 2)) *
            ((N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) ^ (-(τ / 2))) := by ring
      _ = ρ * ξ ^ (1 / 4 + τ / 2) * (N : ℝ) ^ (-(3 / 4 : ℝ) + -(τ / 2)) := by
          rw [← Real.rpow_add hξ, ← Real.rpow_add hN_pos]
      _ = ρ * ξ ^ ((2 * τ + 1) / 4) * (N : ℝ) ^ (-((2 * τ + 3) / 4)) := by
          congr 2 <;> ring_nf
  rw [hprod, inghamCoeff, Real.rpow_neg hN_pos.le]
  have hc1 : ρ ≠ 0 := hρ.ne'
  have hc2 : ξ ^ ((2 * τ + 1) / 4) ≠ 0 := (Real.rpow_pos_of_pos hξ _).ne'
  have hc3 : (N : ℝ) ^ ((2 * τ + 3) / 4) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
  have hc4 : (2 * Real.sqrt Real.pi) ≠ 0 := by positivity
  field_simp [hc1, hc2, hc3, hc4]

private lemma saddle_integrand_continuous {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n)
    (hR_sum : ∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦ R n * Real.exp (-(n : ℝ) * y))
    {ρ τ ξ δ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) (c : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    let L : ℂ → ℂ := fun z ↦ ∑' n : ℕ, (R n : ℂ) * Complex.exp (-(n : ℂ) * z)
    let M : ℂ → ℂ := fun z ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)
    let y : ℝ := Real.sqrt (ξ / N)
    let S : ℝ := Real.sqrt (ξ * N)
    let s : ℝ := δ / Real.sqrt S
    let zf : ℝ → ℂ := fun v ↦ (y : ℂ) * (1 - Complex.I * ((v / δ : ℝ) : ℂ))
    let u : ℝ → ℝ := fun w ↦ w / Real.sqrt S
    Continuous fun w : ℝ ↦
      ((1 - |s * w| : ℝ) : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * ((s * w : ℝ) : ℂ)) *
        (L (zf (s * w)) / M (zf (s * w))) *
        ((1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ)) ^ (τ : ℂ) *
        Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ))) := by
  intro L M y S s zf u
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ (Nat.cast_pos.mpr hN))
  have hz_re : ∀ v : ℝ, (zf v).re = y := fun v ↦ by dsimp only [zf]; push_cast; simp
  have hM_ne : ∀ z : ℂ, 0 < z.re → M z ≠ 0 := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hz0))) (Complex.exp_ne_zero _)
  have hL_cont : Continuous fun v : ℝ ↦ L (zf v) := by
    refine continuous_tsum (fun n ↦ ?_) (hR_sum y hy_pos) fun n v ↦ ?_
    · refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
      exact continuous_const.mul (continuous_const.sub (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.div_const δ))))
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR_nonneg n), Complex.norm_exp]
      have hre : (-(n : ℂ) * zf v).re = -(n : ℝ) * y := by
        dsimp only [zf]; push_cast; simp
      rw [hre]
  have hM_cont : Continuous fun v : ℝ ↦ M (zf v) := by
    have hz_cont : Continuous fun v : ℝ ↦ zf v :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.div_const δ))))
    have hpow : Continuous fun v : ℝ ↦ (zf v) ^ (τ : ℂ) :=
      hz_cont.cpow continuous_const fun v ↦ Complex.mem_slitPlane_iff.mpr (Or.inl <| by
        rw [hz_re v]; exact hy_pos)
    have hexp : Continuous fun v : ℝ ↦ Complex.exp ((ξ : ℂ) / zf v) :=
      Complex.continuous_exp.comp (continuous_const.div hz_cont fun v ↦ by
        intro h; have := congrArg Complex.re h; rw [hz_re v, Complex.zero_re] at this
        exact hy_pos.ne' this)
    exact (continuous_const.mul hpow).mul hexp
  have hsw : Continuous fun w : ℝ ↦ s * w := continuous_const.mul continuous_id
  have huw : Continuous fun w : ℝ ↦ u w := continuous_id.div_const _
  have hw_cont : Continuous fun w : ℝ ↦ (1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ) :=
    continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp huw))
  have h_ratio_cont : Continuous fun w : ℝ ↦ L (zf (s * w)) / M (zf (s * w)) :=
    (hL_cont.comp hsw).div (hM_cont.comp hsw) fun w ↦
      hM_ne _ (by rw [hz_re _]; exact hy_pos)
  have h_pow_cont : Continuous fun w : ℝ ↦
      ((1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ)) ^ (τ : ℂ) :=
    hw_cont.cpow continuous_const fun w ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl <| by simp)
  have h_exp2_cont : Continuous fun w : ℝ ↦
      Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (((Complex.continuous_ofReal.pow 2).neg).div hw_cont fun w ↦ by
      intro h; have := congrArg Complex.re h; simp at this)
  refine ((((Complex.continuous_ofReal.comp (continuous_const.sub
      (continuous_abs.comp hsw))).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hsw)))).mul
    h_ratio_cont).mul h_pow_cont).mul h_exp2_cont

private lemma saddle_integrand_factor (L : ℂ → ℂ) {ρ τ ξ δ : ℝ}
    (hρ : 0 < ρ) (hξ : 0 < ξ) (hδ : 0 < δ) (c : ℝ) {N : ℕ} (hN : 1 ≤ N) (w : ℝ) :
    let M : ℂ → ℂ := fun z ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)
    let y : ℝ := Real.sqrt (ξ / N)
    let H : ℝ := δ / y
    let a : ℝ := (N : ℝ) + c * H
    let S : ℝ := Real.sqrt (ξ * N)
    let s : ℝ := δ / Real.sqrt S
    let zf : ℝ → ℂ := fun v ↦ (y : ℂ) * (1 - Complex.I * ((v / δ : ℝ) : ℂ))
    let u : ℝ := w / Real.sqrt S
    ((Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) : ℝ) : ℂ) * (s : ℂ) *
      (((1 - |s * w| : ℝ) : ℂ) * Complex.exp (-Complex.I * (s * w : ℝ) * a / H) *
        L (zf (s * w))) =
      (2 * Real.sqrt Real.pi : ℂ) *
        (((1 - |s * w| : ℝ) : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * ((s * w : ℝ) : ℂ)) *
          (L (zf (s * w)) / M (zf (s * w))) *
          ((1 : ℂ) - Complex.I * ((u : ℝ) : ℂ)) ^ (τ : ℂ) *
          Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u : ℝ) : ℂ)))) := by
  intro M y H a S s zf u
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ hN_pos)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hξ hN_pos)
  have hH_pos : 0 < H := div_pos hδ hy_pos
  have hu_eq : s * w / δ = u := by dsimp only [s, u]; field_simp [hδ.ne']
  have hS_sq : (S : ℂ) * ((u : ℝ) : ℂ) ^ 2 = (w : ℂ) ^ 2 := by
    dsimp only [u]; push_cast
    have hSn : ((Real.sqrt S : ℝ) : ℂ) ^ 2 = (S : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hS_pos.le]
    field_simp [(Real.sqrt_pos.mpr hS_pos).ne']
    rw [hSn, mul_comm]
  have hw_ne : (1 : ℂ) - Complex.I * ((u : ℝ) : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hM_val : M (zf (s * w)) ≠ 0 := by
    have hzre : (zf (s * w)).re = y := by dsimp only [zf]; push_cast; simp
    have hz0 : zf (s * w) ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hzre; exact hy_pos.ne' hzre.symm
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hz0))) (Complex.exp_ne_zero _)
  have hcpow : (zf (s * w)) ^ (τ : ℂ) =
      ((y ^ τ : ℝ) : ℂ) * ((1 : ℂ) - Complex.I * ((u : ℝ) : ℂ)) ^ (τ : ℂ) := by
    dsimp only [zf]
    rw [hu_eq, cpow_ofReal_mul hy_pos hw_ne, Complex.ofReal_cpow hy_pos.le]
  have hpre := saddle_prefactor_eq (τ := τ) hρ hξ hδ hN
  dsimp only [] at hpre
  have hphase := saddle_phase_identity hξ hN u
  dsimp only [] at hphase
  rw [show ((y : ℂ) * (1 - Complex.I * ((u : ℝ) : ℂ))) = zf (s * w) by
    dsimp only [zf]; rw [hu_eq]] at hphase
  have h_exp_prod : ((Real.exp ((N : ℝ) * y) : ℝ) : ℂ) /
        ((Real.exp (2 * Real.sqrt (ξ * N)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (s * w : ℝ) * a / H) *
        Complex.exp ((ξ : ℂ) / zf (s * w)) =
      Complex.exp (-Complex.I * (c : ℂ) * ((s * w : ℝ) : ℂ)) *
        Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u : ℝ) : ℂ))) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_sub, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have ha_split : -Complex.I * ((s * w : ℝ) : ℂ) * (a : ℂ) / (H : ℂ) =
        -Complex.I * (N : ℂ) * (y : ℂ) * ((u : ℝ) : ℂ) -
          Complex.I * (c : ℂ) * ((s * w : ℝ) : ℂ) := by
      dsimp only [a, H]; rw [← hu_eq]; push_cast
      field_simp [hH_pos.ne', hδ.ne', hy_pos.ne']; ring
    rw [ha_split]
    push_cast
    calc (N : ℂ) * (y : ℂ) - 2 * (S : ℂ) +
          (-Complex.I * (N : ℂ) * (y : ℂ) * ((u : ℝ) : ℂ) -
            Complex.I * (c : ℂ) * ((s : ℂ) * (w : ℂ))) +
          (ξ : ℂ) / zf (s * w)
        = ((ξ : ℂ) / zf (s * w) + (N : ℂ) * (y : ℂ) -
            Complex.I * (N : ℂ) * (y : ℂ) * ((u : ℝ) : ℂ)) -
          2 * (S : ℂ) - Complex.I * (c : ℂ) * ((s : ℂ) * (w : ℂ)) := by ring
      _ = (2 * (S : ℂ) - (S : ℂ) * ((u : ℝ) : ℂ) ^ 2 / (1 - Complex.I * ((u : ℝ) : ℂ))) -
          2 * (S : ℂ) - Complex.I * (c : ℂ) * ((s : ℂ) * (w : ℂ)) := by rw [hphase]
      _ = -Complex.I * (c : ℂ) * ((s : ℂ) * (w : ℂ)) +
          -(w : ℂ) ^ 2 / (1 - Complex.I * ((u : ℝ) : ℂ)) := by rw [hS_sq]; ring
  have h_coeff_c : ((Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) : ℝ) : ℂ) *
        (s : ℂ) * Complex.exp (-Complex.I * (s * w : ℝ) * a / H) * M (zf (s * w)) =
      (2 * Real.sqrt Real.pi : ℂ) * ((1 : ℂ) - Complex.I * ((u : ℝ) : ℂ)) ^ (τ : ℂ) *
        Complex.exp (-Complex.I * (c : ℂ) * ((s * w : ℝ) : ℂ)) *
        Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u : ℝ) : ℂ))) := by
    calc ((Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) : ℝ) : ℂ) *
          (s : ℂ) * Complex.exp (-Complex.I * (s * w : ℝ) * a / H) * M (zf (s * w))
        = (((s / H * ρ * y ^ τ / inghamCoeff ρ τ ξ N : ℝ) : ℂ)) *
            ((1 : ℂ) - Complex.I * ((u : ℝ) : ℂ)) ^ (τ : ℂ) *
            (((Real.exp ((N : ℝ) * y) : ℝ) : ℂ) /
              ((Real.exp (2 * Real.sqrt (ξ * N)) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (s * w : ℝ) * a / H) *
              Complex.exp ((ξ : ℂ) / zf (s * w))) := by
          simp only [M, inghamModel]; rw [hcpow]
          have h1 : (inghamCoeff ρ τ ξ N : ℂ) ≠ 0 := by
            rw [inghamCoeff]; exact Complex.ofReal_ne_zero.mpr (by positivity)
          have h2 : ((Real.exp (2 * Real.sqrt (ξ * N)) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
          have h3 : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH_pos.ne'
          push_cast; field_simp [h1, h2, h3]
      _ = (2 * Real.sqrt Real.pi : ℂ) * ((1 : ℂ) - Complex.I * ((u : ℝ) : ℂ)) ^ (τ : ℂ) *
            Complex.exp (-Complex.I * (c : ℂ) * ((s * w : ℝ) : ℂ)) *
            Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u : ℝ) : ℂ))) := by
          rw [hpre, h_exp_prod]; push_cast; ring
  have hL_split : L (zf (s * w)) = (L (zf (s * w)) / M (zf (s * w))) * M (zf (s * w)) :=
    (div_mul_cancel₀ _ hM_val).symm
  calc ((Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) : ℝ) : ℂ) * (s : ℂ) *
        (((1 - |s * w| : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (s * w : ℝ) * a / H) * L (zf (s * w)))
      = ((1 - |s * w| : ℝ) : ℂ) * (L (zf (s * w)) / M (zf (s * w))) *
          (((Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) : ℝ) : ℂ) *
            (s : ℂ) * Complex.exp (-Complex.I * (s * w : ℝ) * a / H) * M (zf (s * w))) := by
        conv_lhs => rw [hL_split]
        ring
    _ = (2 * Real.sqrt Real.pi : ℂ) *
          (((1 - |s * w| : ℝ) : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * ((s * w : ℝ) : ℂ)) *
            (L (zf (s * w)) / M (zf (s * w))) *
            ((1 : ℂ) - Complex.I * ((u : ℝ) : ℂ)) ^ (τ : ℂ) *
            Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u : ℝ) : ℂ)))) := by
        rw [h_coeff_c]; ring

private lemma saddle_integral_eq {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n)
    (hR_sum : ∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦ R n * Real.exp (-(n : ℝ) * y))
    {ρ τ ξ δ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) (hδ : 0 < δ) (c : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    let L : ℂ → ℂ := fun z ↦ ∑' n : ℕ, (R n : ℂ) * Complex.exp (-(n : ℂ) * z)
    let M : ℂ → ℂ := fun z ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)
    let y : ℝ := Real.sqrt (ξ / N)
    let H : ℝ := δ / y
    let a : ℝ := (N : ℝ) + c * H
    let S : ℝ := Real.sqrt (ξ * N)
    let s : ℝ := δ / Real.sqrt S
    let zf : ℝ → ℂ := fun v ↦ (y : ℂ) * (1 - Complex.I * ((v / δ : ℝ) : ℂ))
    let u : ℝ → ℝ := fun w ↦ w / Real.sqrt S
    let G : ℝ → ℂ := fun w ↦
      ((1 - |s * w| : ℝ) : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * ((s * w : ℝ) : ℂ)) *
        (L (zf (s * w)) / M (zf (s * w))) *
        ((1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ)) ^ (τ : ℂ) *
        Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ)))
    ((Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) *
      ∑' n : ℕ, R n * Real.exp (-(n : ℝ) * y) *
        fejerKernel (((n : ℝ) - a) / H) : ℝ) : ℂ).re =
      ((2 * Real.sqrt Real.pi : ℂ) * ∫ w : ℝ, (Ioc (-s⁻¹) s⁻¹).indicator G w).re := by
  intro L M y H a S s zf u G
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ (Nat.cast_pos.mpr hN))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hξ (Nat.cast_pos.mpr hN))
  have hs_pos : 0 < s := div_pos hδ (Real.sqrt_pos.mpr hS_pos)
  have hH_pos : 0 < H := div_pos hδ hy_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have h_fub := laplace_fejer_tsum_eq_integral hR_nonneg hR_sum hy_pos hH_pos a
  have h_zf_eq : ∀ v : ℝ, (y : ℂ) - Complex.I * ((v / H : ℝ) : ℂ) = zf v := fun v ↦ by
    dsimp only [zf, H]
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_div]
    field_simp [hδ.ne', hy_pos.ne']
  have h_subst : ∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) *
        Complex.exp (-Complex.I * v * a / H) * L (zf v) =
      (s : ℂ) * ∫ w in (-s⁻¹)..s⁻¹, ((1 - |s * w| : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (s * w : ℝ) * a / H) * L (zf (s * w)) := by
    have hc := intervalIntegral.integral_comp_mul_left
      (fun v : ℝ ↦ ((1 - |v| : ℝ) : ℂ) * Complex.exp (-Complex.I * v * a / H) * L (zf v))
      hs_ne (a := -s⁻¹) (b := s⁻¹)
    simp only [mul_neg, mul_inv_cancel₀ hs_ne, Complex.real_smul] at hc
    rw [hc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_ne, Complex.ofReal_one, one_mul]
  have h_ind : ∫ w in (-s⁻¹)..s⁻¹, ((1 - |s * w| : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (s * w : ℝ) * a / H) * L (zf (s * w)) =
      ∫ w : ℝ, (Ioc (-s⁻¹) s⁻¹).indicator (fun w ↦
        ((1 - |s * w| : ℝ) : ℂ) * Complex.exp (-Complex.I * (s * w : ℝ) * a / H) *
          L (zf (s * w))) w := by
    rw [intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hs_pos]),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
  have h_scale_int : ((Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) : ℝ) : ℂ) *
        ((s : ℂ) * ∫ w : ℝ, (Ioc (-s⁻¹) s⁻¹).indicator (fun w ↦
          ((1 - |s * w| : ℝ) : ℂ) * Complex.exp (-Complex.I * (s * w : ℝ) * a / H) *
            L (zf (s * w))) w) =
      (2 * Real.sqrt Real.pi : ℂ) * ∫ w : ℝ, (Ioc (-s⁻¹) s⁻¹).indicator G w := by
    rw [← mul_assoc, ← integral_const_mul, ← integral_const_mul]
    congr 1; ext w
    by_cases hw : w ∈ Ioc (-s⁻¹) s⁻¹
    · rw [indicator_of_mem hw, indicator_of_mem hw]
      exact saddle_integrand_factor L (τ := τ) hρ hξ hδ c hN w
    · simp [hw]
  rw [Complex.ofReal_re]
  calc Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) *
        ∑' n : ℕ, R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H)
      = Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) *
        (∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (-Complex.I * v * a / H) *
          L (zf v)).re := by
        rw [h_fub]
        congr 2
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        congr 1
        refine tsum_congr fun n ↦ ?_
        rw [← Complex.ofReal_div, h_zf_eq v]
    _ = (((Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) : ℝ) : ℂ) *
          ∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (-Complex.I * v * a / H) *
            L (zf v)).re := (Complex.re_ofReal_mul _ _).symm
    _ = ((2 * Real.sqrt Real.pi : ℂ) *
          ∫ w : ℝ, (Ioc (-s⁻¹) s⁻¹).indicator G w).re := by
        rw [h_subst, h_ind, h_scale_int]

private lemma saddle_integrand_bound (L M : ℂ → ℂ) {τ ξ δ r : ℝ}
    (hξ : 0 < ξ) (hδ : 0 < δ) (c : ℝ)
    (hr_ball : ∀ z : ℂ, z ∈ stolzSector (1 / δ) → dist z 0 < r → dist (L z / M z) 1 < 1)
    {N : ℕ} (hN : 1 ≤ N) (hN_r : Real.sqrt (ξ / N) * Real.sqrt (1 + δ⁻¹ ^ 2) < r) (w : ℝ) :
    let y : ℝ := Real.sqrt (ξ / N)
    let S : ℝ := Real.sqrt (ξ * N)
    let s : ℝ := δ / Real.sqrt S
    let zf : ℝ → ℂ := fun v ↦ (y : ℂ) * (1 - Complex.I * ((v / δ : ℝ) : ℂ))
    let u : ℝ → ℝ := fun w ↦ w / Real.sqrt S
    let G : ℝ → ℂ := fun w ↦
      ((1 - |s * w| : ℝ) : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * ((s * w : ℝ) : ℂ)) *
        (L (zf (s * w)) / M (zf (s * w))) *
        ((1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ)) ^ (τ : ℂ) *
        Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ)))
    ‖(Ioc (-s⁻¹) s⁻¹).indicator G w‖ ≤
      2 * (1 + δ⁻¹ ^ 2) ^ (|τ| / 2) * Real.exp (-(1 + δ⁻¹ ^ 2)⁻¹ * w ^ 2) := by
  intro y S s zf u G
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ (Nat.cast_pos.mpr hN))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hξ (Nat.cast_pos.mpr hN))
  have hs_pos : 0 < s := div_pos hδ (Real.sqrt_pos.mpr hS_pos)
  have hw_norm : ∀ x : ℝ, ‖(1 : ℂ) - Complex.I * (x : ℂ)‖ = Real.sqrt (1 + x ^ 2) := fun x ↦ by
    rw [Complex.norm_def]; congr 1; simp [Complex.normSq_apply]; ring
  have hz_stolz : ∀ v ∈ Icc (-1 : ℝ) 1, zf v ∈ stolzSector (1 / δ) := fun v hv ↦ by
    rw [mem_stolzSector_iff]
    have hre : (zf v).re = y := by dsimp only [zf]; push_cast; simp
    have him : (zf v).im = -(y * (v / δ)) := by dsimp only [zf]; push_cast; simp
    refine ⟨by rw [hre]; exact hy_pos, ?_⟩
    rw [hre, him, abs_neg, abs_mul, abs_of_pos hy_pos, abs_div, abs_of_pos hδ, one_div]
    calc y * (|v| / δ) ≤ y * (1 / δ) := by gcongr; exact abs_le.mpr hv
      _ = δ⁻¹ * y := by ring
  have h_norm_zf : ∀ v ∈ Icc (-1 : ℝ) 1, ‖zf v‖ ≤ y * Real.sqrt (1 + δ⁻¹ ^ 2) := fun v hv ↦ by
    dsimp only [zf]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy_pos.le, hw_norm]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hy_pos.le
    have habs : |v / δ| ≤ δ⁻¹ := by
      rw [abs_div, abs_of_pos hδ, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hδ.le) (abs_le.mpr hv)
    have hsq : (v / δ) ^ 2 ≤ δ⁻¹ ^ 2 := by
      rw [← sq_abs (v / δ), ← sq_abs δ⁻¹, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
      exact sq_le_sq' (by linarith [abs_nonneg (v / δ), inv_nonneg.mpr hδ.le]) habs
    linarith
  by_cases hw : w ∈ Ioc (-s⁻¹) s⁻¹
  · rw [indicator_of_mem hw]
    have hsw_abs : |s * w| ≤ 1 := by
      rw [abs_le]
      constructor
      · calc (-1 : ℝ) = s * -s⁻¹ := by field_simp [hs_pos.ne']
          _ ≤ s * w := mul_le_mul_of_nonneg_left hw.1.le hs_pos.le
      · calc s * w ≤ s * s⁻¹ := mul_le_mul_of_nonneg_left hw.2 hs_pos.le
          _ = 1 := mul_inv_cancel₀ hs_pos.ne'
    have hsw_mem : s * w ∈ Icc (-1 : ℝ) 1 := abs_le.mp hsw_abs
    have h1 : ‖((1 - |s * w| : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hsw_abs)]
      linarith [abs_nonneg (s * w)]
    have h2 : ‖Complex.exp (-Complex.I * (c : ℂ) * ((s * w : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, show -Complex.I * (c : ℂ) * ((s * w : ℝ) : ℂ) =
        ((-(c * (s * w)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp
    have h3 : ‖L (zf (s * w)) / M (zf (s * w))‖ ≤ 2 := by
      have hd := hr_ball _ (hz_stolz _ hsw_mem)
        (by rw [dist_zero_right]; exact (h_norm_zf _ hsw_mem).trans_lt hN_r)
      rw [dist_eq_norm] at hd
      have htri := norm_add_le (L (zf (s * w)) / M (zf (s * w)) - 1) 1
      rw [sub_add_cancel, norm_one] at htri
      linarith
    have hu_abs : (u w) ^ 2 ≤ δ⁻¹ ^ 2 := by
      have hu_eq : u w = s * w / δ := by dsimp only [s, u]; field_simp [hδ.ne']
      rw [hu_eq, ← sq_abs (s * w / δ), abs_div, abs_of_pos hδ, div_eq_mul_inv]
      exact sq_le_sq'
        (by linarith [inv_nonneg.mpr hδ.le, mul_nonneg (abs_nonneg (s * w)) (inv_nonneg.mpr hδ.le)])
        (by simpa using mul_le_mul_of_nonneg_right hsw_abs (inv_nonneg.mpr hδ.le))
    have h4 : ‖((1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ)) ^ (τ : ℂ)‖ ≤
        (1 + δ⁻¹ ^ 2) ^ (|τ| / 2) := by
      rw [Complex.norm_cpow_real, hw_norm, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      calc (1 + u w ^ 2) ^ (1 / 2 * τ)
          ≤ (1 + u w ^ 2) ^ (|τ| / 2) := Real.rpow_le_rpow_of_exponent_le
              (by linarith [sq_nonneg (u w)]) (by linarith [le_abs_self τ])
        _ ≤ (1 + δ⁻¹ ^ 2) ^ (|τ| / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h5 : ‖Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ)))‖ ≤
        Real.exp (-(1 + δ⁻¹ ^ 2)⁻¹ * w ^ 2) := by
      rw [Complex.norm_exp]
      have hre : (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ))).re =
          -w ^ 2 / (1 + u w ^ 2) := by
        have hd : ((1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ))⁻¹ =
            ((1 + Complex.I * ((u w : ℝ) : ℂ)) / ((1 + u w ^ 2 : ℝ) : ℂ)) := by
          have hne : (1 : ℂ) - Complex.I * ((u w : ℝ) : ℂ) ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp at this
          have hne2 : ((1 + u w ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
          field_simp [hne, hne2]
          rw [show (1 - Complex.I * ((u w : ℝ) : ℂ)) * (1 + Complex.I * ((u w : ℝ) : ℂ)) =
            1 - Complex.I ^ 2 * ((u w : ℝ) : ℂ) ^ 2 by ring, Complex.I_sq]
          push_cast; ring
        have hmul : -(w : ℂ) ^ 2 *
            ((1 + Complex.I * ((u w : ℝ) : ℂ)) / ((1 + u w ^ 2 : ℝ) : ℂ)) =
          ((-w ^ 2 / (1 + u w ^ 2) : ℝ) : ℂ) +
            ((-w ^ 2 * u w / (1 + u w ^ 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [div_eq_mul_inv, hd, hmul]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
      rw [hre]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_mul, neg_div, neg_le_neg_iff, div_eq_mul_inv, mul_comm (w ^ 2)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by linarith)) (sq_nonneg w)
    calc ‖G w‖
        ≤ 1 * 1 * 2 * (1 + δ⁻¹ ^ 2) ^ (|τ| / 2) * Real.exp (-(1 + δ⁻¹ ^ 2)⁻¹ * w ^ 2) := by
          dsimp only [G]; simp only [norm_mul]
          refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2.le (norm_nonneg _)
            zero_le_one) h3 (norm_nonneg _) (by norm_num)) h4 (norm_nonneg _) (by norm_num))
            h5 (norm_nonneg _) (by positivity)
      _ = 2 * (1 + δ⁻¹ ^ 2) ^ (|τ| / 2) * Real.exp (-(1 + δ⁻¹ ^ 2)⁻¹ * w ^ 2) := by ring
  · rw [indicator_of_notMem hw, norm_zero]
    exact mul_nonneg (by positivity) (Real.exp_pos _).le

private lemma saddle_integrand_tendsto (L M : ℂ → ℂ) {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ)
    (τ c : ℝ)
    (h_ratio_tendsto : Tendsto (fun z : ℂ ↦ L z / M z) (𝓝[stolzSector (1 / δ)] 0) (𝓝 1))
    (w : ℝ) :
    let y : ℕ → ℝ := fun N ↦ Real.sqrt (ξ / N)
    let S : ℕ → ℝ := fun N ↦ Real.sqrt (ξ * N)
    let s : ℕ → ℝ := fun N ↦ δ / Real.sqrt (S N)
    let zf : ℕ → ℝ → ℂ := fun N v ↦ (y N : ℂ) * (1 - Complex.I * ((v / δ : ℝ) : ℂ))
    let u : ℕ → ℝ → ℝ := fun N w ↦ w / Real.sqrt (S N)
    let G : ℕ → ℝ → ℂ := fun N w ↦
      ((1 - |s N * w| : ℝ) : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * ((s N * w : ℝ) : ℂ)) *
        (L (zf N (s N * w)) / M (zf N (s N * w))) *
        ((1 : ℂ) - Complex.I * ((u N w : ℝ) : ℂ)) ^ (τ : ℂ) *
        Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u N w : ℝ) : ℂ)))
    Tendsto (fun N ↦ (Ioc (-(s N)⁻¹) (s N)⁻¹).indicator (G N) w)
      atTop (𝓝 (Complex.exp (-(w : ℂ) ^ 2))) := by
  intro y S s zf u G
  have hy_pos : ∀ {N : ℕ}, 1 ≤ N → 0 < y N := fun {N} hN ↦
    Real.sqrt_pos.mpr (div_pos hξ (Nat.cast_pos.mpr hN))
  have hS_pos : ∀ {N : ℕ}, 1 ≤ N → 0 < S N := fun {N} hN ↦
    Real.sqrt_pos.mpr (mul_pos hξ (Nat.cast_pos.mpr hN))
  have hs_pos : ∀ {N : ℕ}, 1 ≤ N → 0 < s N := fun {N} hN ↦
    div_pos hδ (Real.sqrt_pos.mpr (hS_pos hN))
  have hy_tendsto : Tendsto y atTop (𝓝 0) := by
    have hdiv : Tendsto (fun N : ℕ ↦ ξ / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [y, Real.sqrt_zero] using hdiv.sqrt
  have hS_tendsto : Tendsto S atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.pos_mul_atTop hξ tendsto_natCast_atTop_atTop)
  have hs_tendsto : Tendsto s atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hS_tendsto)
  have h_inv_s_tendsto : Tendsto (fun N ↦ (s N)⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hs_tendsto, ?_⟩)
    exact eventually_atTop.mpr ⟨1, fun N hN ↦ hs_pos hN⟩
  have hz_stolz : ∀ {N : ℕ}, 1 ≤ N → ∀ v ∈ Icc (-1 : ℝ) 1,
      zf N v ∈ stolzSector (1 / δ) := fun {N} hN v hv ↦ by
    rw [mem_stolzSector_iff]
    have hre : (zf N v).re = y N := by dsimp only [zf]; push_cast; simp
    have him : (zf N v).im = -(y N * (v / δ)) := by dsimp only [zf]; push_cast; simp
    refine ⟨by rw [hre]; exact hy_pos hN, ?_⟩
    rw [hre, him, abs_neg, abs_mul, abs_of_pos (hy_pos hN), abs_div, abs_of_pos hδ, one_div]
    calc y N * (|v| / δ) ≤ y N * (1 / δ) := by gcongr; exact abs_le.mpr hv
      _ = δ⁻¹ * y N := by ring
  have h_sw_lim : Tendsto (fun N ↦ s N * w) atTop (𝓝 0) := by
    simpa using hs_tendsto.mul_const w
  have h_u_lim : Tendsto (fun N ↦ u N w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hS_tendsto)
  have h_z_lim : Tendsto (fun N ↦ zf N (s N * w)) atTop (𝓝[stolzSector (1 / δ)] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun N ↦ (y N : ℂ) * (1 - Complex.I * (((s N * w / δ : ℝ) : ℂ))))
          atTop (𝓝 ((0 : ℂ) * (1 - Complex.I * ((0 : ℝ) : ℂ)))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hy_tendsto).mul
          (tendsto_const_nhds.sub (tendsto_const_nhds.mul
            (Complex.continuous_ofReal.continuousAt.tendsto.comp
              (by simpa using h_sw_lim.div_const δ))))
      simpa [zf] using h0
    · filter_upwards [eventually_ge_atTop 1,
        h_inv_s_tendsto.eventually (eventually_ge_atTop (|w| + 1))] with N hN hwN
      refine hz_stolz hN _ (abs_le.mp ?_)
      rw [abs_mul, abs_of_pos (hs_pos hN)]
      have : |w| ≤ (s N)⁻¹ := by linarith
      exact (mul_le_mul_of_nonneg_left this (hs_pos hN).le).trans_eq
        (mul_inv_cancel₀ (hs_pos hN).ne')
  have h1 : Tendsto (fun N ↦ ((1 - |s N * w| : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N ↦ 1 - |s N * w|) atTop (𝓝 (1 - |(0 : ℝ)|)) :=
      tendsto_const_nhds.sub (continuous_abs.continuousAt.tendsto.comp h_sw_lim)
    rw [abs_zero, sub_zero] at h0
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).congr fun _ ↦ rfl
  have h2 : Tendsto (fun N ↦ Complex.exp (-Complex.I * (c : ℂ) * ((s N * w : ℝ) : ℂ)))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun N ↦ -Complex.I * (c : ℂ) * ((s N * w : ℝ) : ℂ)) atTop
        (𝓝 (-Complex.I * (c : ℂ) * ((0 : ℝ) : ℂ))) :=
      (tendsto_const_nhds (x := -Complex.I * (c : ℂ))).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp h_sw_lim)
    rw [Complex.ofReal_zero, mul_zero] at h0
    have h0' := Complex.continuous_exp.continuousAt.tendsto.comp h0
    rw [Complex.exp_zero] at h0'
    exact h0'.congr fun _ ↦ rfl
  have h3 : Tendsto (fun N ↦ L (zf N (s N * w)) / M (zf N (s N * w))) atTop (𝓝 1) :=
    h_ratio_tendsto.comp h_z_lim
  have hw1 : Tendsto (fun N ↦ (1 : ℂ) - Complex.I * ((u N w : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N ↦ (1 : ℂ) - Complex.I * ((u N w : ℝ) : ℂ)) atTop
        (𝓝 ((1 : ℂ) - Complex.I * ((0 : ℝ) : ℂ))) :=
      (tendsto_const_nhds (x := (1 : ℂ))).sub ((tendsto_const_nhds (x := Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp h_u_lim))
    simpa using h0
  have h4 : Tendsto (fun N ↦ ((1 : ℂ) - Complex.I * ((u N w : ℝ) : ℂ)) ^ (τ : ℂ))
      atTop (𝓝 1) := by
    have hcp := (ContinuousAt.cpow (continuousAt_id : ContinuousAt id (1 : ℂ))
      (continuousAt_const (y := (τ : ℂ)))
      (Or.inl (by simp : (0 : ℝ) < (1 : ℂ).re))).tendsto
    rw [id_eq, Complex.one_cpow] at hcp
    exact (hcp.comp hw1).congr fun _ ↦ rfl
  have h5 : Tendsto
      (fun N ↦ Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u N w : ℝ) : ℂ))))
      atTop (𝓝 (Complex.exp (-(w : ℂ) ^ 2))) := by
    have hdiv : Tendsto (fun N ↦ -(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u N w : ℝ) : ℂ)))
        atTop (𝓝 (-(w : ℂ) ^ 2 / 1)) :=
      tendsto_const_nhds.div hw1 one_ne_zero
    rw [div_one] at hdiv
    exact (Complex.continuous_exp.continuousAt.tendsto.comp hdiv).congr fun _ ↦ rfl
  have hG_lim : Tendsto (fun N ↦ G N w) atTop (𝓝 (Complex.exp (-(w : ℂ) ^ 2))) := by
    have hm := (((h1.mul h2).mul h3).mul h4).mul h5
    simpa [G] using hm
  refine hG_lim.congr' ?_
  filter_upwards [h_inv_s_tendsto.eventually (eventually_gt_atTop (|w|))] with N hwN
  have hw_mem : w ∈ Ioc (-(s N)⁻¹) (s N)⁻¹ := by
    have habs := abs_lt.mp hwN
    exact ⟨habs.1, habs.2.le⟩
  exact (indicator_of_mem hw_mem _).symm

/-- Saddle-point limit for the Fejér-smoothed Laplace series:
for any $c \in \mathbb{R}$ and $\delta > 0$,
$$\frac{\mathrm{e}^{N y_N}}{H_N M_{\mathrm{Ing}}(N)} \sum_{n=0}^{\infty} R(n)\,\mathrm{e}^{-n y_N}
K\Bigl(\frac{n - (N + c H_N)}{H_N}\Bigr) \longrightarrow 2\pi \qquad (N \to \infty),$$
where $y_N = \sqrt{\xi / N}$ and $H_N = \delta / y_N$. -/
public lemma tendsto_saddle_integral {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n)
    (hR_sum : ∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦ R n * Real.exp (-(n : ℝ) * y))
    {ρ τ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hT : ∀ Δ > 0,
      (fun z : ℂ ↦ ∑' n : ℕ, (R n : ℂ) * Complex.exp (-(n : ℂ) * z)) ~[𝓝[stolzSector Δ] 0]
        (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)))
    {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    Tendsto (fun N : ℕ ↦
      let y := Real.sqrt (ξ / N)
      let H := δ / y
      let a := (N : ℝ) + c * H
      (Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N)) *
        ∑' n : ℕ, R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H))
      atTop (𝓝 (2 * Real.pi)) := by
  let L : ℂ → ℂ := fun z ↦ ∑' n : ℕ, (R n : ℂ) * Complex.exp (-(n : ℂ) * z)
  let M : ℂ → ℂ := fun z ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)
  let y : ℕ → ℝ := fun N ↦ Real.sqrt (ξ / N)
  let H : ℕ → ℝ := fun N ↦ δ / y N
  let a : ℕ → ℝ := fun N ↦ (N : ℝ) + c * H N
  let S : ℕ → ℝ := fun N ↦ Real.sqrt (ξ * N)
  let s : ℕ → ℝ := fun N ↦ δ / Real.sqrt (S N)
  let zf : ℕ → ℝ → ℂ := fun N v ↦ (y N : ℂ) * (1 - Complex.I * ((v / δ : ℝ) : ℂ))
  let u : ℕ → ℝ → ℝ := fun N w ↦ w / Real.sqrt (S N)
  let G : ℕ → ℝ → ℂ := fun N w ↦
    ((1 - |s N * w| : ℝ) : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * ((s N * w : ℝ) : ℂ)) *
      (L (zf N (s N * w)) / M (zf N (s N * w))) *
      ((1 : ℂ) - Complex.I * ((u N w : ℝ) : ℂ)) ^ (τ : ℂ) *
      Complex.exp (-(w : ℂ) ^ 2 / ((1 : ℂ) - Complex.I * ((u N w : ℝ) : ℂ)))
  have hM_ne : ∀ z : ℂ, 0 < z.re → M z ≠ 0 := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hz0))) (Complex.exp_ne_zero _)
  have h_ratio_tendsto : Tendsto (fun z : ℂ ↦ L z / M z) (𝓝[stolzSector (1 / δ)] 0) (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp (hT (1 / δ) (one_div_pos.mpr hδ))
    exact eventually_mem_nhdsWithin.mono fun z hz ↦ hM_ne z ((mem_stolzSector_iff _ _).mp hz).1
  rcases (Metric.tendsto_nhdsWithin_nhds.mp h_ratio_tendsto) 1 zero_lt_one with ⟨r, hr, hr_ball⟩
  have hy_tendsto : Tendsto y atTop (𝓝 0) := by
    have hdiv : Tendsto (fun N : ℕ ↦ ξ / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [y, Real.sqrt_zero] using hdiv.sqrt
  have h_norm_bound_tendsto :
      Tendsto (fun N : ℕ ↦ y N * Real.sqrt (1 + δ⁻¹ ^ 2)) atTop (𝓝 0) := by
    have h0 := hy_tendsto.mul_const (Real.sqrt (1 + δ⁻¹ ^ 2))
    rwa [zero_mul] at h0
  rcases eventually_atTop.mp (h_norm_bound_tendsto.eventually (Iio_mem_nhds hr)) with ⟨N₁, hN₁⟩
  let N₀ : ℕ := max 1 N₁
  have h_eq_int : ∀ {N : ℕ}, 1 ≤ N →
      ((Real.exp ((N : ℝ) * y N) / (H N * inghamModel ρ τ ξ N) *
        ∑' n : ℕ, R n * Real.exp (-(n : ℝ) * y N) *
          fejerKernel (((n : ℝ) - a N) / H N) : ℝ) : ℂ).re =
      ((2 * Real.sqrt Real.pi : ℂ) *
        ∫ w : ℝ, (Ioc (-(s N)⁻¹) (s N)⁻¹).indicator (G N) w).re := fun {N} hN ↦
    saddle_integral_eq (τ := τ) hR_nonneg hR_sum hρ hξ hδ c hN
  let C : ℝ := 2 * (1 + δ⁻¹ ^ 2) ^ (|τ| / 2)
  let bound : ℝ → ℝ := fun w ↦ C * Real.exp (-(1 + δ⁻¹ ^ 2)⁻¹ * w ^ 2)
  have h_bound_int : Integrable bound :=
    (integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))).const_mul C
  have h_meas : ∀ᶠ N in atTop,
      AEStronglyMeasurable (fun w ↦ (Ioc (-(s N)⁻¹) (s N)⁻¹).indicator (G N) w) volume := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hG : Continuous (G N) :=
      saddle_integrand_continuous (τ := τ) hR_nonneg hR_sum hρ hξ c hN
    exact hG.aestronglyMeasurable.indicator measurableSet_Ioc
  have h_dom : ∀ᶠ N in atTop, ∀ᵐ w ∂volume,
      ‖(Ioc (-(s N)⁻¹) (s N)⁻¹).indicator (G N) w‖ ≤ bound w := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_left 1 N₁) hN
    have hN_r : y N * Real.sqrt (1 + δ⁻¹ ^ 2) < r := hN₁ N (le_trans (le_max_right 1 N₁) hN)
    exact ae_of_all _ fun w ↦
      saddle_integrand_bound L M (τ := τ) (r := r) hξ hδ c (fun {_} hz hzr ↦ hr_ball hz hzr)
        hN1 hN_r w
  have h_lim : ∀ᵐ w ∂volume, Tendsto
      (fun N ↦ (Ioc (-(s N)⁻¹) (s N)⁻¹).indicator (G N) w)
      atTop (𝓝 (Complex.exp (-(w : ℂ) ^ 2))) :=
    ae_of_all _ fun w ↦ saddle_integrand_tendsto L M hξ hδ τ c h_ratio_tendsto w
  have h_int_lim := tendsto_integral_filter_of_dominated_convergence bound h_meas h_dom
    h_bound_int h_lim
  have h_gauss : ∫ w : ℝ, Complex.exp (-(w : ℂ) ^ 2) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h_eq : (fun w : ℝ ↦ Complex.exp (-(w : ℂ) ^ 2)) =
        fun w : ℝ ↦ Complex.ofRealCLM (Real.exp (-(1 : ℝ) * w ^ 2)) := funext fun w ↦ by
      simp only [Complex.ofRealCLM_apply]; rw [Complex.ofReal_exp]; push_cast; ring_nf
    rw [h_eq, Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq one_pos),
      integral_gaussian 1, div_one]
    rfl
  rw [h_gauss] at h_int_lim
  have h_mul := Complex.continuous_re.continuousAt.tendsto.comp
    (h_int_lim.const_mul (2 * Real.sqrt Real.pi : ℂ))
  rw [show (2 : ℂ) * Real.sqrt Real.pi * Real.sqrt Real.pi =
      ((2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re, Real.mul_self_sqrt Real.pi_pos.le] at h_mul
  refine h_mul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (h_eq_int hN).symm

end Asymptotics
