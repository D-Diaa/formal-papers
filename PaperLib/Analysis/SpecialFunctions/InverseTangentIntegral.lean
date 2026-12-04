module

public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import PaperLib.Analysis.SpecialFunctions.LogCosine
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverse Tangent Integral and Identification with Catalan's Constant

This module defines the inverse tangent integral
$\mathrm{Ti}_2(y) = \int_0^y \frac{\arctan x}{x}\,dx$, develops its elementary regularity,
monotonicity, and scaling theory, connects $\mathrm{Ti}_2$ to the imaginary part of the principal
complex dilogarithm along the imaginary axis, derives its power series on $[-1, 1]$, and bridges
$\mathrm{Ti}_2(1)$ to canonical `PaperLib.DirichletBeta.catalanConstant`
($\mathrm{Re}\,\beta(2)$) and its strict bound $< \pi^2 / 8$.

## Main declarations

* `Real.inverseTangentIntegral`, `Real.inverseTangentIntegral_def`,
  `Real.inverseTangentIntegral_zero`, `Real.inverseTangentIntegral_neg`: definition and
  elementary symmetries of $\mathrm{Ti}_2(y)$.
* `Real.tendsto_arctan_div_zero`, `Real.intervalIntegrable_arctan_div`: removable singularity
  at $0$ and global interval integrability of $x \mapsto \arctan(x) / x$.
* `Real.hasDerivAt_inverseTangentIntegral`, `Real.hasDerivAt_inverseTangentIntegral_of_ne_zero`,
  `Real.continuous_inverseTangentIntegral`, `Real.strictMono_inverseTangentIntegral`,
  `Real.inverseTangentIntegral_pos`: differentiability, continuity, strict monotonicity, and
  positivity of $\mathrm{Ti}_2$.
* `Real.integral_arctan_div_eq_inverseTangentIntegral`: scaling substitution
  $\int_0^A \frac{\arctan(x / \alpha)}{x}\,dx = \mathrm{Ti}_2(A / \alpha)$ for $\alpha \ne 0$.
* `Real.inverseTangentIntegral_eq_im_polylog_two`, `Real.hasSum_inverseTangentIntegral`:
  dilogarithm bridge $\mathrm{Ti}_2(y) = \mathrm{Im}\,\mathrm{Li}_2(iy)$ and closed-interval
  power series for $|y| \le 1$.
* `Real.inverseTangentIntegral_one`,
  `Real.inverseTangentIntegral_one_eq_dirichletBeta_two_re`,
  `Real.inverseTangentIntegral_one_lt_pi_sq_div_eight`: identification of $\mathrm{Ti}_2(1)$ with
  canonical `PaperLib.DirichletBeta.catalanConstant` and
  `(PaperLib.DirichletBeta.dirichletBeta 2).re`, and strict upper bound
  $\mathrm{Ti}_2(1) < \pi^2 / 8$.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Definitions and Basic Identities -/

/-- The inverse tangent integral
$\mathrm{Ti}_2(y) = \int_0^y \frac{\arctan x}{x}\,dx$. -/
noncomputable def inverseTangentIntegral (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, Real.arctan x / x

/-- Definitional unfolding of `Real.inverseTangentIntegral`. -/
theorem inverseTangentIntegral_def (y : ℝ) :
    inverseTangentIntegral y = ∫ x in (0 : ℝ)..y, Real.arctan x / x := by
  rfl

/-- Vanishing at the origin: $\mathrm{Ti}_2(0) = 0$. -/
@[simp, grind =]
theorem inverseTangentIntegral_zero : inverseTangentIntegral 0 = 0 := by
  simp [inverseTangentIntegral_def]

/-- Oddness of the inverse tangent integral: $\mathrm{Ti}_2(-y) = -\mathrm{Ti}_2(y)$. -/
theorem inverseTangentIntegral_neg (y : ℝ) :
    inverseTangentIntegral (-y) = -inverseTangentIntegral y := by
  rw [inverseTangentIntegral_def, inverseTangentIntegral_def]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := y)
    (fun x : ℝ ↦ Real.arctan x / x)
  rw [neg_zero, intervalIntegral.integral_symm 0 (-y)] at hcomp
  have heq : ∫ x in (0 : ℝ)..y, Real.arctan (-x) / (-x) =
      ∫ x in (0 : ℝ)..y, Real.arctan x / x :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [Real.arctan_neg, neg_div_neg_eq]
  rw [heq] at hcomp
  linarith

/-! ### Removable Singularity, Integrability, Derivative, and Regularity -/

/-- The integrand $\arctan(x) / x$ has a removable singularity with limit $1$ at $x = 0$. -/
theorem tendsto_arctan_div_zero :
    Tendsto (fun x : ℝ ↦ Real.arctan x / x) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt Real.arctan 1 0 := by
    simpa using Real.hasDerivAt_arctan 0
  refine (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).congr fun x ↦ ?_
  simp [Real.arctan_zero, div_eq_inv_mul]

private noncomputable def arctanDivExt (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.arctan x / x

private lemma continuous_arctanDivExt : Continuous arctanDivExt := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [continuousAt_iff_punctured_nhds]
    have hlim : Tendsto arctanDivExt (𝓝[≠] 0) (𝓝 1) := by
      refine tendsto_arctan_div_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [arctanDivExt, Set.mem_compl_singleton_iff.mp ht]
    simpa [arctanDivExt] using hlim
  · have hcont : ContinuousAt (fun t : ℝ ↦ Real.arctan t / t) x :=
      Real.continuous_arctan.continuousAt.div continuousAt_id hx
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    simp [arctanDivExt, ht]

private lemma ae_eq_arctanDivExt :
    (fun x : ℝ ↦ Real.arctan x / x) =ᵐ[volume] arctanDivExt := by
  have hne : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx
  simp [arctanDivExt, hx]

/-- For all $a, b \in \mathbb{R}$, $x \mapsto \arctan(x) / x$ is interval integrable on $[a, b]$. -/
theorem intervalIntegrable_arctan_div (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.arctan x / x) volume a b := by
  refine (continuous_arctanDivExt.intervalIntegrable a b).congr_ae ?_
  exact ae_restrict_of_ae (ae_eq_arctanDivExt.symm)

/-- The inverse tangent integral is everywhere differentiable on $\mathbb{R}$, with derivative
$1$ at $y = 0$ and $\arctan(y) / y$ for $y \ne 0$. -/
theorem hasDerivAt_inverseTangentIntegral (y : ℝ) :
    HasDerivAt inverseTangentIntegral (if y = 0 then 1 else Real.arctan y / y) y := by
  have hfun : inverseTangentIntegral = fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, arctanDivExt x := by
    funext t
    rw [inverseTangentIntegral_def]
    exact intervalIntegral.integral_congr_ae (ae_eq_arctanDivExt.mono fun _ hx _ ↦ hx)
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_arctanDivExt.intervalIntegrable 0 y)
    (continuous_arctanDivExt.stronglyMeasurableAtFilter _ _)
    continuous_arctanDivExt.continuousAt

/-- At any $y \ne 0$, $\mathrm{Ti}_2'(y) = \arctan(y) / y$. -/
theorem hasDerivAt_inverseTangentIntegral_of_ne_zero {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt inverseTangentIntegral (Real.arctan y / y) y := by
  simpa [hy] using hasDerivAt_inverseTangentIntegral y

/-- The inverse tangent integral is continuous on $\mathbb{R}$. -/
theorem continuous_inverseTangentIntegral : Continuous inverseTangentIntegral :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_inverseTangentIntegral y).continuousAt

/-- The inverse tangent integral is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_inverseTangentIntegral : StrictMono inverseTangentIntegral := by
  refine strictMono_of_deriv_pos fun y ↦ ?_
  rw [(hasDerivAt_inverseTangentIntegral y).deriv]
  split_ifs with hy
  · norm_num
  · rcases lt_or_gt_of_ne hy with hneg | hpos
    · have harc : Real.arctan y < 0 := by
        simpa [Real.arctan_zero] using Real.arctan_strictMono hneg
      exact div_pos_of_neg_of_neg harc hneg
    · have harc : 0 < Real.arctan y := by
        simpa [Real.arctan_zero] using Real.arctan_strictMono hpos
      exact div_pos harc hpos

/-- For every $y > 0$, $\mathrm{Ti}_2(y) > 0$. -/
theorem inverseTangentIntegral_pos {y : ℝ} (hy : 0 < y) :
    0 < inverseTangentIntegral y := by
  simpa only [inverseTangentIntegral_zero] using strictMono_inverseTangentIntegral hy

/-- Scaling substitution for the inverse tangent integral: for $\alpha \ne 0$ and any
$A \in \mathbb{R}$, $\int_0^A \frac{\arctan(x / \alpha)}{x}\,dx = \mathrm{Ti}_2(A / \alpha)$. -/
theorem integral_arctan_div_eq_inverseTangentIntegral {α : ℝ} (hα : α ≠ 0) (A : ℝ) :
    ∫ x in (0 : ℝ)..A, Real.arctan (x / α) / x = inverseTangentIntegral (A / α) := by
  rw [inverseTangentIntegral_def]
  have hsub := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := A)
    (fun u : ℝ ↦ Real.arctan u / u) hα
  rw [zero_div, smul_eq_mul] at hsub
  have heq : ∫ x in (0 : ℝ)..A, Real.arctan (x / α) / (x / α) =
      α * ∫ x in (0 : ℝ)..A, Real.arctan (x / α) / x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
  rw [heq] at hsub
  exact mul_left_cancel₀ hα hsub

/-! ### Dilogarithm Bridge and Power Series -/

private lemma arg_one_sub_mul_I (y : ℝ) :
    Complex.arg (1 - (y : ℂ) * Complex.I) = -Real.arctan y := by
  set w : ℂ := 1 - (y : ℂ) * Complex.I
  have hre : w.re = 1 := by simp [w]
  have him : w.im = -y := by simp [w]
  have hre_pos : 0 < w.re := by linarith
  have htan : Real.tan (Complex.arg w) = -y := by
    rw [Complex.tan_arg, him, hre, div_one]
  have habs : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
  rw [abs_lt] at habs
  have hret := Real.arctan_tan habs.1 habs.2
  rw [htan, Real.arctan_neg] at hret
  exact hret.symm

private lemma hasDerivAt_im_polylog_two_mul_I (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (TauCeti.Polylog.polylog 2 ((t : ℂ) * Complex.I)).im)
      (if y = 0 then 1 else Real.arctan y / y) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I y := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
  by_cases hy : y = 0
  · subst hy
    have hcomp : HasDerivAt (fun t : ℝ ↦ TauCeti.Polylog.polylog 2 ((t : ℂ) * Complex.I))
        Complex.I 0 := by
      have h0 : HasDerivAt (TauCeti.Polylog.polylog 2) 1 (((0 : ℝ) : ℂ) * Complex.I) := by
        simpa using TauCeti.Polylog.hasDerivAt_polylog_two_zero
      have h := (h0.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hlin
      simpa [Function.comp_def, smul_eq_mul] using h
    have him : HasDerivAt
        (fun t : ℝ ↦ (TauCeti.Polylog.polylog 2 ((t : ℂ) * Complex.I)).im) 1 0 := by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
    simpa using him
  · have hslit : 1 - (y : ℂ) * Complex.I ∈ Complex.slitPlane :=
      Or.inl (by simp)
    have hz0 : (y : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero
    have hpoly := TauCeti.Polylog.hasDerivAt_polylog_two hslit hz0
    have hcomp : HasDerivAt (fun t : ℝ ↦ TauCeti.Polylog.polylog 2 ((t : ℂ) * Complex.I))
        (-Complex.log (1 - (y : ℂ) * Complex.I) / (y : ℂ)) y := by
      have h := (hpoly.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hlin
      have h' : HasDerivAt (fun t : ℝ ↦ TauCeti.Polylog.polylog 2 ((t : ℂ) * Complex.I))
          (Complex.I * (-Complex.log (1 - (y : ℂ) * Complex.I) / ((y : ℂ) * Complex.I))) y := by
        simpa [Function.comp_def, smul_eq_mul] using h
      refine h'.congr_deriv ?_
      field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hy]
    have him : HasDerivAt (fun t : ℝ ↦ (TauCeti.Polylog.polylog 2 ((t : ℂ) * Complex.I)).im)
        ((-Complex.log (1 - (y : ℂ) * Complex.I) / (y : ℂ)).im) y := by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hcomp
    refine him.congr_deriv ?_
    simp only [hy, ↓reduceIte]
    rw [Complex.div_ofReal_im, Complex.neg_im, Complex.log_im, arg_one_sub_mul_I, neg_neg]

/-- Dilogarithm bridge: for every $y \in \mathbb{R}$,
$\mathrm{Ti}_2(y) = \mathrm{Im}\,\mathrm{Li}_2(iy)$. -/
theorem inverseTangentIntegral_eq_im_polylog_two (y : ℝ) :
    inverseTangentIntegral y = (TauCeti.Polylog.polylog 2 ((y : ℂ) * Complex.I)).im := by
  let g : ℝ → ℝ := fun t ↦
    inverseTangentIntegral t - (TauCeti.Polylog.polylog 2 ((t : ℂ) * Complex.I)).im
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hd := (hasDerivAt_inverseTangentIntegral t).sub (hasDerivAt_im_polylog_two_mul_I t)
    rw [sub_self] at hd
    exact hd
  have hconst : g y = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) y 0
  have hg0 : g 0 = 0 := by
    simp [g, TauCeti.Polylog.polylog_zero]
  dsimp only [g] at hconst
  linarith

/-- Closed-interval power series of the inverse tangent integral: for $|y| \le 1$,
$\mathrm{Ti}_2(y) = \sum_{n=0}^{\infty} \frac{(-1)^n y^{2n+1}}{(2n+1)^2}$. -/
theorem hasSum_inverseTangentIntegral {y : ℝ} (hy : |y| ≤ 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * y ^ (2 * n + 1) / ((2 * n + 1 : ℝ) ^ 2))
      (inverseTangentIntegral y) := by
  rw [inverseTangentIntegral_eq_im_polylog_two]
  have hnorm : ‖(y : ℂ) * Complex.I‖ ≤ 1 := by
    simpa [norm_mul, Complex.norm_real] using hy
  let a : ℕ → ℝ := fun n ↦
    (((y : ℂ) * Complex.I) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)).im
  have him : HasSum a (TauCeti.Polylog.polylog 2 ((y : ℂ) * Complex.I)).im :=
    Complex.imCLM.hasSum (TauCeti.Polylog.hasSum_polylog_two hnorm)
  have heven_eq : ∀ k : ℕ,
      a (2 * k) = (-1 : ℝ) ^ k * y ^ (2 * k + 1) / ((2 * k + 1 : ℝ) ^ 2) := by
    intro k
    dsimp only [a]
    have hpow : ((y : ℂ) * Complex.I) ^ (2 * k + 1) =
        ((((-1 : ℝ) ^ k * y ^ (2 * k + 1)) : ℝ) : ℂ) * Complex.I := by
      have hi : Complex.I ^ (2 * k + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
        rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; rfl
      rw [mul_pow, hi]
      push_cast
      ring
    have hcast :
        ((((-1 : ℝ) ^ k * y ^ (2 * k + 1)) : ℝ) : ℂ) * Complex.I /
          (((2 * k : ℕ) + 1 : ℂ) ^ 2) =
        ((((-1 : ℝ) ^ k * y ^ (2 * k + 1) / ((2 * k + 1 : ℝ) ^ 2)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hpow, hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hodd_zero : ∀ k : ℕ, a (2 * k + 1) = 0 := by
    intro k
    dsimp only [a]
    have hpow : ((y : ℂ) * Complex.I) ^ (2 * k + 1 + 1) =
        ((((-1 : ℝ) ^ (k + 1) * y ^ (2 * (k + 1))) : ℝ) : ℂ) := by
      have hi : Complex.I ^ (2 * (k + 1)) = (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
        rw [pow_mul, Complex.I_sq]; push_cast; rfl
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, mul_pow, hi]
      push_cast
      ring
    have hcast :
        ((((-1 : ℝ) ^ (k + 1) * y ^ (2 * (k + 1))) : ℝ) : ℂ) /
          (((2 * k + 1 : ℕ) + 1 : ℂ) ^ 2) =
        ((((-1 : ℝ) ^ (k + 1) * y ^ (2 * (k + 1)) /
          (((2 * k + 1 : ℕ) + 1 : ℝ) ^ 2)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hpow, hcast, Complex.ofReal_im]
  have hs_even : Summable (fun k : ℕ ↦ a (2 * k)) :=
    him.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hcomb : HasSum a ((∑' k : ℕ, a (2 * k)) + 0) :=
    hs_even.hasSum.even_add_odd (by simpa only [hodd_zero] using hasSum_zero)
  have heq : (TauCeti.Polylog.polylog 2 ((y : ℂ) * Complex.I)).im = ∑' k : ℕ, a (2 * k) := by
    simpa only [add_zero] using him.unique hcomb
  rw [heq]
  exact hs_even.hasSum.congr_fun fun k ↦ (heven_eq k).symm

/-! ### Identification with Catalan's Constant and Bounds -/

/-- Identification of $\mathrm{Ti}_2(1)$ with canonical Catalan's constant:
$\mathrm{Ti}_2(1) = G$. -/
theorem inverseTangentIntegral_one :
    inverseTangentIntegral 1 = PaperLib.DirichletBeta.catalanConstant := by
  rw [inverseTangentIntegral_eq_im_polylog_two, Complex.ofReal_one, one_mul,
    PaperLib.DirichletBeta.catalanConstant_eq_polylog_two_I_im]

/-- Identification of $\mathrm{Ti}_2(1)$ with the real Dirichlet beta value at $2$:
$\mathrm{Ti}_2(1) = \mathrm{Re}\,\beta(2)$. -/
theorem inverseTangentIntegral_one_eq_dirichletBeta_two_re :
    inverseTangentIntegral 1 = (PaperLib.DirichletBeta.dirichletBeta 2).re := by
  rw [inverseTangentIntegral_one, PaperLib.DirichletBeta.catalanConstant_def]

/-- Strict upper bound for $\mathrm{Ti}_2(1)$: $\mathrm{Ti}_2(1) < \pi^2 / 8$. -/
theorem inverseTangentIntegral_one_lt_pi_sq_div_eight :
    inverseTangentIntegral 1 < Real.pi ^ 2 / 8 := by
  have hti : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2))
      (inverseTangentIntegral 1) := by
    simpa using hasSum_inverseTangentIntegral (y := 1) (by norm_num)
  have hodd : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((2 * n + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 8) := by
    simpa only [one_div] using Real.hasSum_inv_odd_sq
  rw [← hti.tsum_eq, ← hodd.tsum_eq]
  refine hti.summable.tsum_lt_tsum (i := 1) (fun n ↦ ?_) ?_ hodd.summable
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    rcases Nat.even_or_odd n with hn | hn
    · rw [hn.neg_one_pow]
    · rw [hn.neg_one_pow]; norm_num
  · norm_num

end Real
