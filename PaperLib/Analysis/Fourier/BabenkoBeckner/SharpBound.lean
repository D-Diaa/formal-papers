/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BabenkoBeckner.CentralLimit
public import PaperLib.Analysis.Fourier.HausdorffYoungLp

import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Moments.VanishingMoments
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Sharp One-Dimensional Hausdorff–Young Inequality and Gaussian Extremizer

This module completes Beckner's (1975) proof of the sharp one-dimensional Hausdorff–Young
inequality $\|\mathcal{F} f\|_{L^{p'}(\mathbb{R})} \le A_p \|f\|_{L^p(\mathbb{R})}$
($1 \le p \le 2$, $1/p + 1/p' = 1$) from the Gaussian Hermite dual bound
`MeasureTheory.rpow_integral_hermite_gaussianReal_le`:

1. **Self-dual Gaussian & Hermite–Gaussian Fourier transform**: `MeasureTheory.gaussianPi`
   $x \mapsto e^{-\pi x^2}$, `MeasureTheory.fourier_gaussianPi`, and the exact scaled
   Hermite–Gaussian identity `MeasureTheory.fourier_hermite_mul_gaussian`.
2. **Polynomial–Gaussian bound & $L^p(\mathbb{R})$ density**:
   `MeasureTheory.rpow_integral_norm_fourier_poly_mul_gaussian_le` on all products
   $Q(x) e^{-\pi x^2}$, and density of polynomial–Gaussian products in $L^p(\mathbb{R})$ via
   Hahn–Banach (`Lp.dualEquiv`) and Gaussian exponential moment determinacy
   (`TauCeti.ae_eq_zero_of_forall_moment_eq_zero`).
3. **Main Babenko–Beckner theorems & exact operator norm**:
   `MeasureTheory.norm_fourierTransformLp_real_le_babenkoBeckner`,
   `MeasureTheory.Integrable.rpow_integral_norm_fourier_le_babenkoBeckner`,
   `MeasureTheory.rpow_integral_norm_fourier_gaussianPi_eq`, and
   `MeasureTheory.opNorm_fourierTransformLp_real_eq_babenkoBeckner`.

## Main declarations

* `MeasureTheory.gaussianPi`, `MeasureTheory.fourier_gaussianPi`,
  `MeasureTheory.fourier_hermite_mul_gaussian`,
  `MeasureTheory.rpow_integral_norm_fourier_poly_mul_gaussian_le`.
* `MeasureTheory.norm_fourierTransformLp_real_le_babenkoBeckner`,
  `MeasureTheory.Integrable.rpow_integral_norm_fourier_le_babenkoBeckner`.
* `MeasureTheory.rpow_integral_norm_gaussianPi_eq`,
  `MeasureTheory.rpow_integral_norm_fourier_gaussianPi_eq`,
  `MeasureTheory.opNorm_fourierTransformLp_real_eq_babenkoBeckner`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators FourierTransform

namespace MeasureTheory

/-! ### 5. Exact Fourier Identification, $L^p(\mathbb{R})$ Density, and Main Theorems -/

section SharpHausdorffYoung

/-- The normalized self-dual Gaussian $x \mapsto e^{-\pi x^2}$ on $\mathbb{R}$. -/
def gaussianPi (x : ℝ) : ℂ := Complex.exp (-(Real.pi * x ^ 2 : ℝ))

/-- Definitional unfolding of `MeasureTheory.gaussianPi`. -/
lemma gaussianPi_def (x : ℝ) : gaussianPi x = Complex.exp (-(Real.pi * x ^ 2 : ℝ)) := rfl

lemma gaussianPi_eq_ofReal (x : ℝ) : gaussianPi x = (Real.exp (-Real.pi * x ^ 2) : ℂ) := by
  rw [gaussianPi_def, Complex.ofReal_exp]; congr 1; push_cast; ring

@[fun_prop] lemma continuous_gaussianPi : Continuous gaussianPi := by unfold gaussianPi; fun_prop

@[simp, grind =] lemma fourier_gaussianPi : 𝓕 gaussianPi = gaussianPi := by
  have hg := fourier_gaussian_pi (b := (1 : ℂ)) zero_lt_one
  simp only [Complex.one_cpow, one_div, one_mul, mul_one, div_one] at hg
  rwa [show (fun x : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) = gaussianPi from
    funext fun x ↦ by rw [gaussianPi_def]; congr 1; push_cast; ring] at hg

private lemma integrable_abs_pow_mul_exp_neg_mul_sq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : ℝ ↦ |u| ^ k * Real.exp (-b * u ^ 2)) volume := by
  have hexp := TauCeti.integrable_exp_mul_abs_gaussianWeight hb 1
  rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hexp
  have hprod : Integrable (fun u : ℝ ↦ Real.exp (1 * |u|) * Real.exp (-b * u ^ 2)) volume :=
    hexp.congr (ae_of_all _ fun u ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm, neg_mul])
  refine (hprod.const_mul (k.factorial : ℝ)).mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (pow_nonneg (abs_nonneg u) k) (Real.exp_pos _).le)]
  simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right
    ((div_le_iff₀' (Nat.cast_pos.mpr k.factorial_pos)).mp
      (Real.pow_div_factorial_le_exp |u| (abs_nonneg u) k)) (Real.exp_pos _).le

private lemma integrable_pow_mul_gaussianPi (m : ℕ) :
    Integrable (fun u : ℝ ↦ (u : ℂ) ^ m * gaussianPi u) volume := by
  refine ⟨by fun_prop, ?_⟩
  rw [← hasFiniteIntegral_norm_iff, show (fun u : ℝ ↦ ‖(u : ℂ) ^ m * gaussianPi u‖) =
      fun u ↦ |u| ^ m * Real.exp (-Real.pi * u ^ 2) from funext fun u ↦ by
    rw [gaussianPi_eq_ofReal, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]]
  exact (integrable_abs_pow_mul_exp_neg_mul_sq m Real.pi_pos).hasFiniteIntegral

private lemma integrable_eval_mul_gaussianPi (q : Polynomial ℂ) :
    Integrable (fun u : ℝ ↦ q.eval (u : ℂ) * gaussianPi u) volume := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (ae_of_all _ fun u ↦ by simp [Polynomial.eval_add, add_mul])
  | monomial n a =>
    exact ((integrable_pow_mul_gaussianPi n).const_mul a).congr (ae_of_all _ fun u ↦ by
      simp only [Polynomial.eval_monomial]; ring)

private lemma memLp_pow_mul_gaussianPi (m : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun u : ℝ ↦ (u : ℂ) ^ m * gaussianPi u) p volume := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr (by fun_prop)
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← memLp_norm_rpow_iff (q := p) (by fun_prop) hp0 hp, ENNReal.div_self hp0 hp,
    memLp_one_iff_integrable]
  have h0 := integrable_abs_pow_mul_exp_neg_mul_sq 0 (mul_pos hpr Real.pi_pos)
  have h1 := integrable_abs_pow_mul_exp_neg_mul_sq (m * Nat.ceil p.toReal) (mul_pos hpr Real.pi_pos)
  have hdom : Integrable (fun u : ℝ ↦ (1 + |u| ^ (m * Nat.ceil p.toReal)) *
      Real.exp (-(p.toReal * Real.pi) * u ^ 2)) volume :=
    (h0.add h1).congr (ae_of_all _ fun u ↦ by simp only [Pi.add_apply, pow_zero, one_mul]; ring)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), gaussianPi_eq_ofReal,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.mul_rpow (pow_nonneg (abs_nonneg u) m) (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.rpow_natCast |u| m, ← Real.rpow_mul (abs_nonneg u),
    show -Real.pi * u ^ 2 * p.toReal = -(p.toReal * Real.pi) * u ^ 2 by ring]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rcases le_or_gt |u| 1 with hu | hu
  · linarith [Real.rpow_le_one (abs_nonneg u) hu (by positivity : 0 ≤ (m : ℝ) * p.toReal),
      pow_nonneg (abs_nonneg u) (m * Nat.ceil p.toReal)]
  · have hle2 : |u| ^ ((m : ℝ) * p.toReal) ≤ |u| ^ (m * Nat.ceil p.toReal) := by
      rw [← Real.rpow_natCast |u| (m * Nat.ceil p.toReal)]
      exact Real.rpow_le_rpow_of_exponent_le hu.le (by
        push_cast; exact mul_le_mul_of_nonneg_left (Nat.le_ceil p.toReal) (Nat.cast_nonneg m))
    linarith

private lemma memLp_eval_mul_gaussianPi (q : Polynomial ℂ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun u : ℝ ↦ q.eval (u : ℂ) * gaussianPi u) p volume := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    exact (hp₁.add hp₂).ae_eq (ae_of_all _ fun u ↦ by simp [Polynomial.eval_add, add_mul])
  | monomial n a =>
    exact ((memLp_pow_mul_gaussianPi n hp).const_smul a).ae_eq (ae_of_all _ fun u ↦ by
      simp [Polynomial.eval_monomial]; ring)

private def hermiteℂ (m : ℕ) (α : ℝ) : Polynomial ℂ :=
  ((Polynomial.hermite m).map (Int.castRingHom ℂ)).comp (Polynomial.C (α : ℂ) * Polynomial.X)

private lemma eval_hermiteℂ (m : ℕ) (α u : ℝ) :
    (hermiteℂ m α).eval (u : ℂ) = (((TauCeti.hermiteℝ m).eval (α * u) : ℝ) : ℂ) := by
  dsimp only [hermiteℂ]
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    ← Complex.ofReal_mul, TauCeti.eval_hermiteℝ, Polynomial.eval_map,
    Polynomial.aeval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
  simp [Complex.ofReal_sum]

private lemma hermite_deriv_eval (k : ℕ) (x : ℝ) :
    Polynomial.aeval (R := ℤ) x (Polynomial.derivative (Polynomial.hermite k)) =
      x * (TauCeti.hermiteℝ k).eval x - (TauCeti.hermiteℝ (k + 1)).eval x := by
  have hsucc := congrArg (Polynomial.aeval (R := ℤ) x) (Polynomial.hermite_succ k)
  simp only [map_sub, map_mul, Polynomial.aeval_X] at hsucc
  rw [TauCeti.eval_hermiteℝ k x, TauCeti.eval_hermiteℝ (k + 1) x]; linarith

private lemma hasDerivAt_hermite_eval_mul_gaussianPi (m : ℕ) (c u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (((TauCeti.hermiteℝ m).eval (c * t) : ℝ) : ℂ) * gaussianPi t)
      (((c * (Polynomial.aeval (R := ℤ) (c * u) (Polynomial.derivative (Polynomial.hermite m))) -
          2 * Real.pi * u * (TauCeti.hermiteℝ m).eval (c * u) : ℝ) : ℂ) * gaussianPi u) u := by
  let q : Polynomial ℝ := (Polynomial.hermite m).map (Int.castRingHom ℝ)
  have hq_eval : ∀ t : ℝ, q.eval (c * t) = (TauCeti.hermiteℝ m).eval (c * t) := fun t ↦ by
    dsimp only [q]; rw [TauCeti.eval_hermiteℝ, Polynomial.eval_map, Polynomial.aeval_def]; rfl
  have hq_deriv : q.derivative.eval (c * u) =
      Polynomial.aeval (R := ℤ) (c * u) (Polynomial.derivative (Polynomial.hermite m)) := by
    dsimp only [q]; rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def]; rfl
  have hd_poly : HasDerivAt (fun t : ℝ ↦ (((TauCeti.hermiteℝ m).eval (c * t) : ℝ) : ℂ))
      ((c * Polynomial.aeval (R := ℤ) (c * u) (Polynomial.derivative (Polynomial.hermite m)) : ℝ) :
        ℂ) u :=
    ((((q.hasDerivAt (c * u)).comp u ((hasDerivAt_id' u).const_mul c)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (hq_eval t).symm)).congr_deriv
        (by rw [hq_deriv, mul_one, mul_comm])).ofReal_comp
  have h0 : HasDerivAt (fun t : ℝ ↦ -Real.pi * t ^ 2) (-2 * Real.pi * u) u := by
    convert ((hasDerivAt_pow 2 u).const_mul (-Real.pi)) using 1; ring
  have hd_gauss : HasDerivAt gaussianPi (((-2 * Real.pi * u : ℝ) : ℂ) * gaussianPi u) u :=
    (h0.exp.ofReal_comp.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ gaussianPi_eq_ofReal t)).congr_deriv
      (by rw [gaussianPi_eq_ofReal]; push_cast; ring)
  convert hd_poly.mul hd_gauss using 1; push_cast; ring

/-- Exact Fourier transform of scaled Hermite–Gaussian functions: for $1 < p$,
$p' = p / (p - 1)$, and $m \in \mathbb{N}$,
$\mathcal{F}\bigl(He_m(\sqrt{2\pi p}\, u)\, e^{-\pi u^2}\bigr)(\xi) =
(-i\sqrt{p - 1})^m\, He_m(\sqrt{2\pi p'}\, \xi)\, e^{-\pi \xi^2}$. -/
theorem fourier_hermite_mul_gaussian {p : ℝ} (hp1 : 1 < p) (m : ℕ) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ (((TauCeti.hermiteℝ m).eval (Real.sqrt (2 * Real.pi * p) * u) : ℝ) : ℂ) *
        gaussianPi u) ξ =
      (-Complex.I * (Real.sqrt (p - 1) : ℂ)) ^ m *
        (((TauCeti.hermiteℝ m).eval (Real.sqrt (2 * Real.pi * (p / (p - 1))) * ξ) : ℝ) : ℂ) *
        gaussianPi ξ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set α : ℝ := Real.sqrt (2 * Real.pi * p)
  set β : ℝ := Real.sqrt (2 * Real.pi * (p / (p - 1)))
  set γ : ℝ := Real.sqrt (p - 1)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = 2 * Real.pi * p := Real.sq_sqrt (by positivity)
  have hβ_sq : β ^ 2 = 2 * Real.pi * (p / (p - 1)) := Real.sq_sqrt (by positivity)
  have hγ_sq : γ ^ 2 = p - 1 := Real.sq_sqrt hp_sub.le
  have hγα : γ * β = α := by
    dsimp only [γ, β, α]; rw [← Real.sqrt_mul hp_sub.le]; congr 1; field_simp [hp_sub.ne']
  have hint_all : ∀ k : ℕ, Integrable (fun u : ℝ ↦
      (((TauCeti.hermiteℝ k).eval (α * u) : ℝ) : ℂ) * gaussianPi u) volume := fun k ↦ by
    simpa only [eval_hermiteℂ] using integrable_eval_mul_gaussianPi (hermiteℂ k α)
  have hid : ∀ k : ℕ, 𝓕 (fun u : ℝ ↦
      (((TauCeti.hermiteℝ k).eval (α * u) : ℝ) : ℂ) * gaussianPi u) =
      fun w : ℝ ↦ (-Complex.I * (γ : ℂ)) ^ k *
        (((TauCeti.hermiteℝ k).eval (β * w) : ℝ) : ℂ) * gaussianPi w := by
    intro k; induction k with
    | zero =>
      ext w
      simp only [pow_zero, one_mul, show ∀ x : ℝ, (TauCeti.hermiteℝ 0).eval x = 1 from fun x ↦ by
        simp [TauCeti.eval_hermiteℝ], Complex.ofReal_one, fourier_gaussianPi]
    | succ k ih =>
      let f : ℝ → ℂ := fun u ↦ (((TauCeti.hermiteℝ k).eval (α * u) : ℝ) : ℂ) * gaussianPi u
      let f' : ℝ → ℂ := fun u ↦
        (((α * Polynomial.aeval (R := ℤ) (α * u) (Polynomial.derivative (Polynomial.hermite k)) -
          2 * Real.pi * u * (TauCeti.hermiteℝ k).eval (α * u) : ℝ) : ℂ)) * gaussianPi u
      have hf_diff : Differentiable ℝ f := fun u ↦
        (hasDerivAt_hermite_eval_mul_gaussianPi k α u).differentiableAt
      have hf_deriv : deriv f = f' := funext fun u ↦
        (hasDerivAt_hermite_eval_mul_gaussianPi k α u).deriv
      have hf_x_int : Integrable (fun u : ℝ ↦ u • f u) volume := by
        rw [show (fun u : ℝ ↦ u • f u) = fun u ↦
            (Polynomial.X * hermiteℂ k α).eval (u : ℂ) * gaussianPi u from funext fun u ↦ by
          rw [Polynomial.eval_mul, Polynomial.eval_X, eval_hermiteℂ, Complex.real_smul]
          dsimp only [f]; ring]
        exact integrable_eval_mul_gaussianPi _
      have hf_lin_rel : ∀ u : ℝ,
          α * Polynomial.aeval (R := ℤ) (α * u) (Polynomial.derivative (Polynomial.hermite k)) -
            2 * Real.pi * u * (TauCeti.hermiteℝ k).eval (α * u) =
          2 * Real.pi * γ ^ 2 * u * (TauCeti.hermiteℝ k).eval (α * u) -
            α * (TauCeti.hermiteℝ (k + 1)).eval (α * u) := fun u ↦ by
        rw [hermite_deriv_eval k (α * u), hγ_sq]
        linear_combination (u * (TauCeti.hermiteℝ k).eval (α * u)) * hα_sq
      have hf'_int : Integrable (deriv f) volume := by
        rw [hf_deriv, show f' = fun u ↦ ((2 * Real.pi * γ ^ 2 : ℝ) : ℂ) * (u • f u) -
            (α : ℂ) * ((((TauCeti.hermiteℝ (k + 1)).eval (α * u) : ℝ) : ℂ) * gaussianPi u) from
          funext fun u ↦ by
            dsimp only [f', f]; rw [hf_lin_rel u, Complex.real_smul]; push_cast; ring]
        exact (hf_x_int.const_mul _).sub ((hint_all (k + 1)).const_mul _)
      have h_linear : (fun u : ℝ ↦ (((TauCeti.hermiteℝ (k + 1)).eval (α * u) : ℝ) : ℂ) *
            gaussianPi u) = (α : ℂ)⁻¹ • ((Complex.I * (γ : ℂ) ^ 2) •
            (fun u : ℝ ↦ (-2 * Real.pi * Complex.I * u) • f u) - deriv f) := funext fun u ↦ by
        rw [hf_deriv]; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        dsimp only [f', f]; rw [hf_lin_rel u]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hα_pos.ne']; rw [Complex.I_sq]; ring
      have hint1 : Integrable (fun u : ℝ ↦ (-2 * Real.pi * Complex.I * u) • f u) volume := by
        rw [show (fun u : ℝ ↦ (-2 * Real.pi * Complex.I * u) • f u) =
            (-2 * Real.pi * Complex.I) • fun u : ℝ ↦ u • f u from funext fun u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]; ring]
        exact hf_x_int.smul _
      ext w
      rw [h_linear, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
        congrFun ((hint1.smul _).fourier_sub hf'_int) w, Pi.sub_apply, Real.fourier_const_smul,
        Pi.smul_apply, smul_eq_mul, ← congrFun (Real.deriv_fourier (hint_all k) hf_x_int) w,
        congrFun (Real.fourier_deriv (hint_all k) hf_diff hf'_int) w, smul_eq_mul,
        show deriv (𝓕 f) w = (-Complex.I * (γ : ℂ)) ^ k *
          (((β * Polynomial.aeval (R := ℤ) (β * w) (Polynomial.derivative (Polynomial.hermite k)) -
            2 * Real.pi * w * (TauCeti.hermiteℝ k).eval (β * w) : ℝ) : ℂ) * gaussianPi w) from by
          rw [show 𝓕 f = (-Complex.I * (γ : ℂ)) ^ k • fun t : ℝ ↦
              (((TauCeti.hermiteℝ k).eval (β * t) : ℝ) : ℂ) * gaussianPi t from funext fun t ↦ by
            rw [congrFun ih t, Pi.smul_apply, smul_eq_mul, mul_assoc]]
          exact ((hasDerivAt_hermite_eval_mul_gaussianPi k β w).const_smul _).deriv,
        congrFun ih w]
      have hpoly_w : γ ^ 2 * β *
            Polynomial.aeval (R := ℤ) (β * w) (Polynomial.derivative (Polynomial.hermite k)) -
          2 * Real.pi * (γ ^ 2 + 1) * w * (TauCeti.hermiteℝ k).eval (β * w) =
          -(γ * α) * (TauCeti.hermiteℝ (k + 1)).eval (β * w) := by
        rw [hermite_deriv_eval k (β * w), ← hγα, show γ * (γ * β) = γ ^ 2 * β by ring, hγ_sq]
        have hp_rel : (p - 1) * β ^ 2 = 2 * Real.pi * p := by
          rw [hβ_sq]; field_simp [hp_sub.ne']
        linear_combination (w * (TauCeti.hermiteℝ k).eval (β * w)) * hp_rel
      have hpoly_wC := congrArg Complex.ofReal hpoly_w
      push_cast at hpoly_wC
      rw [show (Complex.I * (γ : ℂ) ^ 2 *
          ((-Complex.I * (γ : ℂ)) ^ k * ((↑(β * Polynomial.aeval (R := ℤ) (β * w)
                (Polynomial.derivative (Polynomial.hermite k)) -
              2 * Real.pi * w * (TauCeti.hermiteℝ k).eval (β * w))) * gaussianPi w)) -
          2 * ↑Real.pi * Complex.I * ↑w * ((-Complex.I * (γ : ℂ)) ^ k *
            ↑((TauCeti.hermiteℝ k).eval (β * w)) * gaussianPi w)) =
          (-Complex.I * (γ : ℂ)) ^ k * Complex.I * gaussianPi w *
            (↑γ ^ 2 * ↑β * ↑(Polynomial.aeval (R := ℤ) (β * w)
                (Polynomial.derivative (Polynomial.hermite k))) -
              2 * ↑Real.pi * (↑γ ^ 2 + 1) * ↑w * ↑((TauCeti.hermiteℝ k).eval (β * w))) by
        push_cast; ring, hpoly_wC, pow_succ]
      field_simp [Complex.ofReal_ne_zero.mpr hα_pos.ne']
  exact congrFun (hid m) ξ

private lemma exists_hermite_expansion (α : ℝ) (hα : α ≠ 0) (Q : Polynomial ℂ) :
    ∃ (M : ℕ) (c : ℕ → ℂ), ∀ u : ℝ,
      Q.eval (u : ℂ) =
        ∑ m ∈ Finset.range M, c m * (((TauCeti.hermiteℝ m).eval (α * u) : ℝ) : ℂ) := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  let S : Polynomial.Sequence ℂ := ⟨fun m ↦ hermiteℂ m α, fun m ↦ by
    dsimp only [hermiteℂ]
    rw [Polynomial.degree_comp (by rw [Polynomial.degree_C_mul_X hαC]; exact zero_lt_one),
      Polynomial.degree_map_eq_of_injective Int.cast_injective, Polynomial.degree_hermite,
      Polynomial.degree_C_mul_X hαC, mul_one]⟩
  let b := S.basis fun i ↦
    isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (S.ne_zero i))
  let f := b.repr Q
  refine ⟨f.support.sup id + 1, fun m ↦ f m, fun u ↦ ?_⟩
  have hQ_eq : Q = ∑ m ∈ Finset.range (f.support.sup id + 1), f m • hermiteℂ m α := by
    conv_lhs => rw [← b.linearCombination_repr Q, Finsupp.linearCombination_apply]
    rw [Finsupp.sum, Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))) (fun m _ hm ↦ by
        rw [Finsupp.notMem_support_iff.mp hm, zero_smul])]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [S.basis_eq_self _ m]
  have heval : ∀ s : Finset ℕ, (∑ m ∈ s, f m • hermiteℂ m α).eval (u : ℂ) =
      ∑ m ∈ s, f m * (((TauCeti.hermiteℝ m).eval (α * u) : ℝ) : ℂ) := fun s ↦ by
    classical
    refine Finset.induction_on s (by simp) fun m s hms ih ↦ ?_
    rw [Finset.sum_insert hms, Finset.sum_insert hms, Polynomial.eval_add, ih,
      Polynomial.eval_smul, smul_eq_mul, eval_hermiteℂ]
  rw [hQ_eq, heval]

private lemma integral_mul_gaussian_eq_gaussianReal {r c : ℝ} (hr : 0 < r)
    (hc : c ^ 2 = 2 * Real.pi * r) (F : ℝ → ℝ) :
    ∫ u : ℝ, F (c * u) * Real.exp (-r * Real.pi * u ^ 2) =
      r ^ (-(1 / 2 : ℝ)) * ∫ x : ℝ, F x ∂gaussianReal 0 1 := by
  have hcov := Measure.integral_comp_mul_left (fun x : ℝ ↦ F x * Real.exp (-x ^ 2 / 2)) c
  rw [show (fun u : ℝ ↦ F (c * u) * Real.exp (-(c * u) ^ 2 / 2)) =
      fun u ↦ F (c * u) * Real.exp (-r * Real.pi * u ^ 2) from funext fun u ↦ by
    rw [mul_pow, hc]; congr 2; ring] at hcov
  rw [hcov, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [show ∀ x : ℝ, gaussianPDFReal 0 1 x • F x =
      (Real.sqrt (2 * Real.pi))⁻¹ * (F x * Real.exp (-x ^ 2 / 2)) from fun x ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, smul_eq_mul, neg_div]
    ring, integral_const_mul]
  have habs : |c⁻¹| = r ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [abs_inv, ← Real.sqrt_sq_eq_abs, hc, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      mul_inv]; simp_rw [Real.sqrt_eq_rpow]; rw [← Real.rpow_neg hr.le]; ring
  rw [smul_eq_mul, habs]; ring

private lemma rpow_half_conj_eq {p : ℝ} (hp1 : 1 < p) :
    ((p / (p - 1)) ^ (-(1 / 2 : ℝ))) ^ (1 / (p / (p - 1))) =
      babenkoBecknerConst p * (p ^ (-(1 / 2 : ℝ))) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set p' : ℝ := p / (p - 1)
  have hp'0 : 0 < p' := div_pos hp0 (sub_pos.mpr hp1)
  rw [babenkoBecknerConst_def, ite_eq_left hp1, Real.sqrt_eq_rpow,
    Real.div_rpow (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg hp'0.le _),
    ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp'0.le, ← Real.rpow_mul hp'0.le,
    ← Real.rpow_mul hp0.le]
  have hp_eq : p ^ ((1 / p) * (1 / 2)) * p ^ (-(1 / 2) * (1 / p)) = 1 := by
    rw [← Real.rpow_add hp0]; convert Real.rpow_zero p using 2; ring
  calc (p') ^ (-(1 / 2 : ℝ) * (1 / p')) = 1 / (p') ^ ((1 / p') * (1 / 2)) := by
        conv_rhs => rw [one_div, ← Real.rpow_neg hp'0.le]
        congr 1; ring
    _ = (p ^ ((1 / p) * (1 / 2)) * p ^ (-(1 / 2) * (1 / p))) /
          (p') ^ ((1 / p') * (1 / 2)) := by rw [hp_eq]
    _ = p ^ ((1 / p) * (1 / 2)) / (p') ^ ((1 / p') * (1 / 2)) *
          p ^ (-(1 / 2) * (1 / p)) := by ring

/-- Sharp Babenko–Beckner inequality on polynomial–Gaussian test functions `Q(u) e^{-π u²}`
for `1 < p ≤ 2`. -/
theorem rpow_integral_norm_fourier_poly_mul_gaussian_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (Q : Polynomial ℂ) :
    (∫ ξ : ℝ, ‖𝓕 (fun u : ℝ ↦ Q.eval (u : ℂ) * gaussianPi u) ξ‖ ^ (p / (p - 1))) ^
        (1 / (p / (p - 1))) ≤
      babenkoBecknerConst p * (∫ u : ℝ, ‖Q.eval (u : ℂ) * gaussianPi u‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set p' : ℝ := p / (p - 1)
  have hp'0 : 0 < p' := div_pos hp0 (sub_pos.mpr hp1)
  set α : ℝ := Real.sqrt (2 * Real.pi * p)
  set β : ℝ := Real.sqrt (2 * Real.pi * p')
  set γ : ℝ := Real.sqrt (p - 1)
  obtain ⟨M, c, hc⟩ := exists_hermite_expansion α (Real.sqrt_pos.mpr (by positivity)).ne' Q
  have hf_eq : (fun u : ℝ ↦ Q.eval (u : ℂ) * gaussianPi u) = fun u ↦
      ∑ m ∈ Finset.range M, c m * ((((TauCeti.hermiteℝ m).eval (α * u) : ℝ) : ℂ) * gaussianPi u) :=
    funext fun u ↦ by rw [hc u, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hint_m : ∀ m : ℕ, Integrable (fun u : ℝ ↦
      c m * ((((TauCeti.hermiteℝ m).eval (α * u) : ℝ) : ℂ) * gaussianPi u)) volume := fun m ↦ by
    have hQm : (fun u : ℝ ↦ (Polynomial.C (c m) * hermiteℂ m α).eval (u : ℂ) * gaussianPi u) =
        fun u ↦ c m * ((((TauCeti.hermiteℝ m).eval (α * u) : ℝ) : ℂ) * gaussianPi u) :=
      funext fun u ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C, eval_hermiteℂ]; ring
    rw [← hQm]; exact integrable_eval_mul_gaussianPi _
  have hF_eq : ∀ ξ : ℝ, 𝓕 (fun u : ℝ ↦ Q.eval (u : ℂ) * gaussianPi u) ξ =
      ∑ m ∈ Finset.range M, c m * (-Complex.I * (γ : ℂ)) ^ m *
        (((TauCeti.hermiteℝ m).eval (β * ξ) : ℝ) : ℂ) * gaussianPi ξ := fun ξ ↦ by
    rw [hf_eq, Real.fourier_eq]; simp_rw [Circle.smul_def, smul_eq_mul, Finset.mul_sum]
    rw [integral_finsetSum _ fun m _ ↦
      (hint_m m).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun u ↦ by simp)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (fun u : ℝ ↦ (Real.fourierChar (-inner ℝ u ξ) : ℂ) *
        (c m * ((((TauCeti.hermiteℝ m).eval (α * u) : ℝ) : ℂ) * gaussianPi u))) =
      fun u ↦ c m • (Real.fourierChar (-inner ℝ u ξ) •
        ((((TauCeti.hermiteℝ m).eval (α * u) : ℝ) : ℂ) * gaussianPi u)) from funext fun u ↦ by
      rw [Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring,
      integral_smul, ← Real.fourier_eq, fourier_hermite_mul_gaussian hp1 m ξ, smul_eq_mul]
    ring
  have hrhs_cov : (∫ u : ℝ, ‖Q.eval (u : ℂ) * gaussianPi u‖ ^ p) = p ^ (-(1 / 2 : ℝ)) *
      ∫ x : ℝ, ‖∑ m ∈ Finset.range M, c m * (((TauCeti.hermiteℝ m).eval x : ℝ) : ℂ)‖ ^ p
        ∂gaussianReal 0 1 := by
    rw [← integral_mul_gaussian_eq_gaussianReal hp0 (Real.sq_sqrt (by positivity) : α ^ 2 = _) _]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only; rw [hc u, gaussianPi_eq_ofReal, norm_mul, Real.mul_rpow (norm_nonneg _)
      (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ← Real.exp_mul]; congr 2; ring
  have hlhs_cov : (∫ ξ : ℝ, ‖𝓕 (fun u : ℝ ↦ Q.eval (u : ℂ) * gaussianPi u) ξ‖ ^ p') =
      p' ^ (-(1 / 2 : ℝ)) *
        ∫ y : ℝ, ‖∑ m ∈ Finset.range M, c m * (Complex.I * (γ : ℂ)) ^ m *
            (((TauCeti.hermiteℝ m).eval y : ℝ) : ℂ)‖ ^ p' ∂gaussianReal 0 1 := by
    rw [← integral_mul_gaussian_eq_gaussianReal hp'0
      (by rw [neg_sq]; exact Real.sq_sqrt (by positivity) : (-β) ^ 2 = _) _]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hsum_eq : (∑ m ∈ Finset.range M, c m * (Complex.I * (γ : ℂ)) ^ m *
          (((TauCeti.hermiteℝ m).eval (-β * ξ) : ℝ) : ℂ)) =
        ∑ m ∈ Finset.range M, c m * (-Complex.I * (γ : ℂ)) ^ m *
          (((TauCeti.hermiteℝ m).eval (β * ξ) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [show -β * ξ = -(β * ξ) by ring, TauCeti.eval_hermiteℝ, Polynomial.hermite_aeval_neg,
          ← TauCeti.eval_hermiteℝ]
        push_cast; rw [mul_assoc (c m), mul_assoc (c m), ← mul_assoc _ ((-1 : ℂ) ^ m),
          mul_comm _ ((-1 : ℂ) ^ m), ← mul_pow]; ring_nf
    dsimp only; rw [hsum_eq, hF_eq ξ, ← Finset.sum_mul, gaussianPi_eq_ofReal, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring
  rw [hlhs_cov, hrhs_cov,
    Real.mul_rpow (Real.rpow_nonneg hp'0.le _) (integral_nonneg fun _ ↦ by positivity),
    Real.mul_rpow (Real.rpow_nonneg hp0.le _) (integral_nonneg fun _ ↦ by positivity)]
  calc (p' ^ (-(1 / 2 : ℝ))) ^ (1 / p') *
        (∫ y : ℝ, ‖∑ m ∈ Finset.range M, c m * (Complex.I * (γ : ℂ)) ^ m *
            (((TauCeti.hermiteℝ m).eval y : ℝ) : ℂ)‖ ^ p' ∂gaussianReal 0 1) ^ (1 / p')
      ≤ (p' ^ (-(1 / 2 : ℝ))) ^ (1 / p') *
        (∫ x : ℝ, ‖∑ m ∈ Finset.range M, c m * (((TauCeti.hermiteℝ m).eval x : ℝ) : ℂ)‖ ^ p
          ∂gaussianReal 0 1) ^ (1 / p) :=
        mul_le_mul_of_nonneg_left (rpow_integral_hermite_gaussianReal_le hp1 hp2 M c)
          (Real.rpow_nonneg (Real.rpow_nonneg hp'0.le _) _)
    _ = babenkoBecknerConst p * ((p ^ (-(1 / 2 : ℝ))) ^ (1 / p) *
          (∫ x : ℝ, ‖∑ m ∈ Finset.range M, c m * (((TauCeti.hermiteℝ m).eval x : ℝ) : ℂ)‖ ^ p
            ∂gaussianReal 0 1) ^ (1 / p)) := by rw [rpow_half_conj_eq hp1]; ring

private lemma ae_eq_zero_of_clm_moments_zero {G : ℝ → ℂ} (L : ℂ →L[ℝ] ℝ)
    (hL_real : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z)
    (hG_exp : Integrable (fun u : ℝ ↦ Real.exp (1 * |u|) * G u) volume)
    (hint_m : ∀ m : ℕ, Integrable (fun u : ℝ ↦ (u : ℂ) ^ m * G u) volume)
    (hmom : ∀ m : ℕ, ∫ u : ℝ, (u : ℂ) ^ m * G u ∂volume = 0) :
    (fun u : ℝ ↦ L (G u)) =ᵐ[volume] 0 :=
  TauCeti.ae_eq_zero_of_forall_moment_eq_zero _ ⟨1, one_pos,
    (L.integrable_comp hG_exp).congr (ae_of_all _ fun u ↦ hL_real _ _)⟩ fun m ↦ by
    have hcalc : ∫ u : ℝ, u ^ m * L (G u) ∂volume = L (∫ u : ℝ, (u : ℂ) ^ m * G u ∂volume) := by
      rw [← L.integral_comp_comm (hint_m m)]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by
        simpa only [Complex.ofReal_pow] using (hL_real (u ^ m) (G u)).symm)
    rw [hcalc, hmom m, map_zero]

private lemma dense_poly_mul_gaussian_lp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) :
    Dense ((Submodule.span ℂ (Set.range fun m : ℕ ↦
      (memLp_pow_mul_gaussianPi m hp_top).toLp (fun u : ℝ ↦ (u : ℂ) ^ m * gaussianPi u)) :
      Submodule ℂ (Lp ℂ p (volume : Measure ℝ))) : Set (Lp ℂ p (volume : Measure ℝ))) := by
  rw [Submodule.dense_iff_orthogonalBilin_topDualPairing_flip_eq_bot, Submodule.eq_bot_iff]
  intro Λ hΛ
  have : p.conjExponent.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp.out).symm
  let g : Lp ℂ p.conjExponent (volume : Measure ℝ) :=
    (Lp.dualEquiv ℂ volume p.conjExponent p hp1 hp_top).symm Λ
  let G : ℝ → ℂ := fun u ↦ g u * gaussianPi u
  have hmom : ∀ m : ℕ, ∫ u : ℝ, (u : ℂ) ^ m * G u ∂volume = 0 := fun m ↦ by
    have hm := Submodule.mem_orthogonalBilin.mp hΛ _ (Submodule.subset_span ⟨m, rfl⟩)
    simp only [LinearMap.flip_apply, topDualPairing_apply] at hm
    have heq := Lp.integral_dualEquiv_symm_mul (𝕜 := ℂ) (μ := volume)
      (p := p.conjExponent) (q := p) hp1 hp_top Λ
      ((memLp_pow_mul_gaussianPi m hp_top).toLp (fun u : ℝ ↦ (u : ℂ) ^ m * gaussianPi u))
    exact ((integral_congr_ae ((memLp_pow_mul_gaussianPi m hp_top).coeFn_toLp.mono fun u hu ↦ by
      dsimp only [G]; rw [hu]; ring)).symm.trans heq).trans hm
  have hG_exp : Integrable (fun u : ℝ ↦ Real.exp (1 * |u|) * G u) volume := by
    let w : ℝ → ℂ := fun u ↦ ((Real.exp (|u| - Real.pi * u ^ 2) : ℝ) : ℂ)
    have hw_mem : MemLp w p volume := by
      have hpr := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
      rw [← memLp_norm_rpow_iff (q := p) (by fun_prop) (zero_lt_one.trans hp1).ne' hp_top,
        ENNReal.div_self (zero_lt_one.trans hp1).ne' hp_top, memLp_one_iff_integrable]
      have hexp := TauCeti.integrable_exp_mul_abs_gaussianWeight (mul_pos hpr Real.pi_pos) p.toReal
      rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hexp
      exact hexp.congr (ae_of_all _ fun u ↦ by
        dsimp only [w]
        rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_add]
        congr 1; ring)
    exact (memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1 (Lp.memLp g) hw_mem)).congr
      (ae_of_all _ fun u ↦ by
        dsimp only [G, w]
        rw [ContinuousLinearMap.mul_apply', gaussianPi_eq_ofReal,
          show |u| - Real.pi * u ^ 2 = 1 * |u| + (-Real.pi * u ^ 2) by ring,
          Real.exp_add, Complex.ofReal_mul]; ring)
  have hint_m : ∀ m : ℕ, Integrable (fun u : ℝ ↦ (u : ℂ) ^ m * G u) volume := fun m ↦
    (memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
      (Lp.memLp g) (memLp_pow_mul_gaussianPi m hp_top))).congr (ae_of_all _ fun u ↦ by
        dsimp only [G]; rw [ContinuousLinearMap.mul_apply']; ring)
  have hre := ae_eq_zero_of_clm_moments_zero Complex.reCLM
    (fun r z ↦ by simp [Complex.reCLM_apply]) hG_exp hint_m hmom
  have him := ae_eq_zero_of_clm_moments_zero Complex.imCLM
    (fun r z ↦ by simp [Complex.imCLM_apply]) hG_exp hint_m hmom
  have hg_zero : g = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr (by
    filter_upwards [hre, him] with u hru hiu
    exact (mul_eq_zero.mp (Complex.ext hru hiu)).resolve_right (Complex.exp_ne_zero _))
  rw [← (Lp.dualEquiv ℂ volume p.conjExponent p hp1 hp_top).apply_symm_apply Λ]
  change Lp.dualEquiv ℂ volume p.conjExponent p hp1 hp_top g = 0; rw [hg_zero, map_zero]

private lemma conjExponent_data {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    p.conjExponent ≠ 0 ∧ p.conjExponent ≠ ∞ ∧
      p.conjExponent.toReal = p.toReal / (p.toReal - 1) := by
  have hpq : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.out
  have hp_real_gt1 : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  exact ⟨ENNReal.HolderConjugate.ne_zero p.conjExponent p,
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p).mpr hp1).ne,
    (Real.holderConjugate_iff_eq_conjExponent hp_real_gt1).mp (hpq.toReal hp_real_gt1)⟩

private lemma lp_norm_eq_rpow_integral {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    (u : Lp ℂ q (volume : Measure ℝ)) {g : ℝ → ℂ} (hgu : (u : ℝ → ℂ) =ᵐ[volume] g) :
    ‖u‖ = (∫ x : ℝ, ‖g x‖ ^ q.toReal) ^ (1 / q.toReal) := by
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpow := Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top u
  rw [integral_congr_ae (hgu.mono fun x hx ↦ by rw [hx])] at hpow
  have hrp := congrArg (fun x : ℝ ↦ x ^ (1 / q.toReal)) hpow
  rw [← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel hqr.ne', Real.rpow_one] at hrp
  exact hrp.symm

/-- **Beckner's Sharp One-Dimensional Hausdorff–Young Inequality on `L^p(ℝ)`**: for every
$1 \le p \le 2$ and $f \in L^p(\mathbb{R}, \mathbb{C})$,
$\|\mathcal{F} f\|_{L^{p'}(\mathbb{R})} \le A_p \|f\|_{L^p(\mathbb{R})}$. -/
theorem norm_fourierTransformLp_real_le_babenkoBeckner {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp₂ : p ≤ 2) (f : Lp ℂ p (volume : Measure ℝ)) :
    ‖fourierTransformLp ℝ p hp₂ f‖ ≤ babenkoBecknerConst p.toReal * ‖f‖ := by
  rcases hp.out.eq_or_lt with rfl | hp1
  · simp only [ENNReal.toReal_one, babenkoBecknerConst_one, one_mul]
    exact (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (norm_fourierTransformLp_le hp₂))
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_real_gt1 : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  have hp_real_le2 : p.toReal ≤ 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp₂
  obtain ⟨hq_pos, hq_top, hq_real⟩ := conjExponent_data hp1 hp_top
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  refine (dense_poly_mul_gaussian_lp hp1 hp_top).induction (fun v hv ↦ ?_)
    (isClosed_le (by fun_prop) (by fun_prop)) f
  have hex_Q : ∃ Q : Polynomial ℂ, v = (memLp_eval_mul_gaussianPi Q hp_top).toLp
      (fun u : ℝ ↦ Q.eval (u : ℂ) * gaussianPi u) := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      exact ⟨Polynomial.X ^ m, MemLp.toLp_congr _ _ (ae_of_all _ fun u ↦ by simp)⟩
    | zero =>
      exact ⟨0, Lp.ext (by
        filter_upwards [Lp.coeFn_zero ℂ p (volume : Measure ℝ),
          (memLp_eval_mul_gaussianPi 0 hp_top).coeFn_toLp] with u h1 h2; rw [h1, h2]; simp)⟩
    | add x y _ _ hx hy =>
      obtain ⟨Qx, rfl⟩ := hx; obtain ⟨Qy, rfl⟩ := hy
      exact ⟨Qx + Qy, (MemLp.toLp_add _ _).symm.trans
        (MemLp.toLp_congr _ _ (ae_of_all _ fun u ↦ by simp [Polynomial.eval_add, add_mul]))⟩
    | smul a x _ hx =>
      obtain ⟨Qx, rfl⟩ := hx
      exact ⟨Polynomial.C a * Qx, (MemLp.toLp_const_smul a _).symm.trans
        (MemLp.toLp_congr _ _ (ae_of_all _ fun u ↦ by
          simp [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]))⟩
  obtain ⟨Q, rfl⟩ := hex_Q
  have hgp := memLp_eval_mul_gaussianPi Q hp_top
  rw [lp_norm_eq_rpow_integral hq_pos hq_top _
      (fourierTransformLp_eq_fourier_ae hp₂ (integrable_eval_mul_gaussianPi Q) hgp),
    lp_norm_eq_rpow_integral (zero_lt_one.trans hp1).ne' hp_top _ hgp.coeFn_toLp, hq_real]
  exact rpow_integral_norm_fourier_poly_mul_gaussian_le hp_real_gt1 hp_real_le2 Q

/-- **Beckner's Sharp One-Dimensional Hausdorff–Young Inequality on `L¹(ℝ) ∩ L^p(ℝ)`**:
for $1 < p \le 2$ and $f \in L^1(\mathbb{R}) \cap L^p(\mathbb{R})$,
$\bigl(\int \|\mathcal{F} f(\xi)\|^{p'}\,d\xi\bigr)^{1/p'} \le
A_p \bigl(\int \|f(x)\|^p\,dx\bigr)^{1/p}$ where $p' = p / (p - 1)$. -/
theorem _root_.MeasureTheory.Integrable.rpow_integral_norm_fourier_le_babenkoBeckner
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {f : ℝ → ℂ} (hf₁ : Integrable f volume)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    (∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
      babenkoBecknerConst p * (∫ x : ℝ, ‖f x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set pe : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ pe) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  have hpe_gt1 : 1 < pe := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp1
  have hpe2 : pe ≤ 2 := ENNReal.ofReal_le_ofNat.mpr hp2
  obtain ⟨hq_pos, hq_top, hq_real⟩ := conjExponent_data hpe_gt1 ENNReal.ofReal_ne_top
  have : Fact (1 ≤ pe.conjExponent) := ⟨ENNReal.HolderConjugate.one_le pe.conjExponent pe⟩
  have hbound := norm_fourierTransformLp_real_le_babenkoBeckner hpe2 (hfp.toLp f)
  rwa [lp_norm_eq_rpow_integral hq_pos hq_top _ (fourierTransformLp_eq_fourier_ae hpe2 hf₁ hfp),
    lp_norm_eq_rpow_integral (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top _ hfp.coeFn_toLp, hq_real, ENNReal.toReal_ofReal hp0.le] at hbound

/-- Exact $L^r(\mathbb{R})$ norm of `gaussianPi` for $r > 0$:
$\bigl(\int \|e^{-\pi x^2}\|^r\,dx\bigr)^{1/r} = r^{-1/(2r)}$. -/
lemma rpow_integral_norm_gaussianPi_eq {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, ‖gaussianPi x‖ ^ r) ^ (1 / r) = r ^ (-(1 / (2 * r))) := by
  have hint : ∫ x : ℝ, ‖gaussianPi x‖ ^ r = r ^ (-(1 / 2 : ℝ)) := by
    rw [show (fun x : ℝ ↦ ‖gaussianPi x‖ ^ r) = fun x ↦ Real.exp (-(r * Real.pi) * x ^ 2) from
      funext fun x ↦ by
        rw [gaussianPi_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1; ring,
      integral_gaussian, show Real.pi / (r * Real.pi) = r⁻¹ by field_simp [Real.pi_ne_zero],
      Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le]
  rw [hint, ← Real.rpow_mul hr.le]; congr 1; ring

/-- **Exact Gaussian equality witness**: `gaussianPi x = Complex.exp (-(Real.pi * x ^ 2 : ℝ))`
saturates `Integrable.rpow_integral_norm_fourier_le_babenkoBeckner` with strictly positive norm
for every $1 < p$. -/
theorem rpow_integral_norm_fourier_gaussianPi_eq {p : ℝ} (hp1 : 1 < p) :
    (∫ ξ : ℝ, ‖𝓕 gaussianPi ξ‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) =
        babenkoBecknerConst p * (∫ x : ℝ, ‖gaussianPi x‖ ^ p) ^ (1 / p) ∧
      0 < (∫ x : ℝ, ‖gaussianPi x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set p' : ℝ := p / (p - 1)
  have hp'0 : 0 < p' := div_pos hp0 (sub_pos.mpr hp1)
  rw [fourier_gaussianPi, rpow_integral_norm_gaussianPi_eq hp'0,
    rpow_integral_norm_gaussianPi_eq hp0]
  refine ⟨?_, Real.rpow_pos_of_pos hp0 _⟩
  rw [show p' ^ (-(1 / (2 * p'))) = (p' ^ (-(1 / 2 : ℝ))) ^ (1 / p') by
      rw [← Real.rpow_mul hp'0.le]; congr 1; ring,
    show p ^ (-(1 / (2 * p))) = (p ^ (-(1 / 2 : ℝ))) ^ (1 / p) by
      rw [← Real.rpow_mul hp0.le]; congr 1; ring]
  exact rpow_half_conj_eq hp1

/-- Exact operator norm of `fourierTransformLp ℝ p hp₂` for every `1 ≤ p ≤ 2`:
`‖fourierTransformLp ℝ p hp₂‖ = babenkoBecknerConst p.toReal`. -/
theorem opNorm_fourierTransformLp_real_eq_babenkoBeckner {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp₂ : p ≤ 2) :
    ‖fourierTransformLp ℝ p hp₂‖ = babenkoBecknerConst p.toReal := by
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hp1_real : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp.out
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (babenkoBecknerConst_pos hp1_real).le
    (norm_fourierTransformLp_real_le_babenkoBeckner hp₂)) ?_
  have hg1 : Integrable gaussianPi volume := by
    simpa only [Polynomial.eval_one, one_mul] using integrable_eval_mul_gaussianPi 1
  have hgp : MemLp gaussianPi p volume := by
    simpa only [pow_zero, one_mul] using memLp_pow_mul_gaussianPi 0 hp_top
  let f := hgp.toLp gaussianPi
  have hbound := ContinuousLinearMap.le_opNorm (fourierTransformLp ℝ p hp₂) f
  rcases hp.out.eq_or_lt with rfl | hp1
  · simp only [ENNReal.toReal_one, babenkoBecknerConst_one]
    have hf1 : ‖f‖ = 1 := by
      rw [lp_norm_eq_rpow_integral one_ne_zero ENNReal.one_ne_top f hgp.coeFn_toLp,
        ENNReal.toReal_one, rpow_integral_norm_gaussianPi_eq zero_lt_one]; norm_num
    have hFf : ‖fourierTransformLp ℝ 1 hp₂ f‖ = 1 := by
      rw [Lp.norm_def, eLpNorm_congr_ae (fourierTransformLp_eq_fourier_ae hp₂ hg1 hgp),
        show (1 : ℝ≥0∞).conjExponent = ∞ from
          ENNReal.HolderConjugate.conjExponent_eq (h := .one_top),
        fourier_gaussianPi, eLpNorm_exponent_top continuous_gaussianPi.aestronglyMeasurable]
      have hle_top : eLpNormEssSup gaussianPi volume ≤ 1 :=
        (eLpNormEssSup_le_of_ae_bound (C := 1) (ae_of_all _ fun x ↦ by
          rw [gaussianPi_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          nlinarith [Real.pi_pos, sq_nonneg x])).trans_eq ENNReal.ofReal_one
      have hge_top : 1 ≤ eLpNormEssSup gaussianPi volume := by
        by_contra hlt; push Not at hlt
        let c := (eLpNormEssSup gaussianPi volume).toReal
        have hc_lt : c < 1 := by
          simpa only [c, ENNReal.toReal_one] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
        have hsub : {x : ℝ | c < ‖gaussianPi x‖} ⊆
            {x : ℝ | ¬ ‖gaussianPi x‖ₑ ≤ eLpNormEssSup gaussianPi volume} := fun x hx hle_e ↦ by
          have hle_r := ENNReal.toReal_mono (hlt.trans ENNReal.one_lt_top).ne hle_e
          rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle_r
          exact hx.not_ge hle_r
        exact ((isOpen_lt continuous_const continuous_gaussianPi.norm).measure_pos volume
          ⟨0, by simpa [gaussianPi_def] using hc_lt⟩).ne'
          (measure_mono_null hsub (ae_iff.mp (ae_le_eLpNormEssSup (f := gaussianPi) (μ := volume))))
      rw [le_antisymm hle_top hge_top, ENNReal.toReal_one]
    rwa [hf1, hFf, mul_one] at hbound
  · have hp_real_gt1 : 1 < p.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
    obtain ⟨hq_pos, hq_top, hq_real⟩ := conjExponent_data hp1 hp_top
    have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
    rw [lp_norm_eq_rpow_integral hq_pos hq_top _ (fourierTransformLp_eq_fourier_ae hp₂ hg1 hgp),
      lp_norm_eq_rpow_integral (zero_lt_one.trans hp1).ne' hp_top _ hgp.coeFn_toLp, hq_real]
      at hbound
    obtain ⟨heq, hpos⟩ := rpow_integral_norm_fourier_gaussianPi_eq hp_real_gt1
    rw [heq] at hbound
    exact le_of_mul_le_mul_right hbound hpos

end SharpHausdorffYoung

end MeasureTheory
