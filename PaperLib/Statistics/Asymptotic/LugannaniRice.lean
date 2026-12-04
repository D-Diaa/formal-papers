module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Barndorff–Nielsen's Modified Signed Likelihood Root and the Lugannani–Rice Formula

This module formalizes the analytical core of Barndorff–Nielsen's $r^*$ transformation and the
Lugannani–Rice saddlepoint tail approximation under standard Lean axioms:

1. **Modified signed likelihood root and Lugannani–Rice CDF**: `rStar` and `lugannaniRiceCDF`,
   reflection symmetries (`rStar_neg_neg`, `lugannaniRiceCDF_neg_neg`), and the exact density
   exponent identity (`rStar_sq_half_eq`).
2. **Jacobi derivative expansion**: `hasDerivAt_rStar_comp`, `hasDerivAt_rStar_jacobi`, and
   `rStar_jacobi_expansion`, establishing the general derivative of $s \mapsto r^*(s, q(s))$ and
   the $O(n^{-3/2})$ expansions of $r^*(r, q_n(r))$, $\frac{d}{dr} r^*(r, q_n(r))$,
   and the induced density factor $\exp(-r^2/2)\,(r/q_n(r))\,(dr^*/dr)^{-1}$.
3. **Asymptotic equivalence of $\Phi(r^*)$ and the Lugannani–Rice formula**:
   `tendsto_cdf_rStar_sub_lugannaniRice_isBigO_of_tendsto` and its fixed-$r$ specialization
   `tendsto_cdf_rStar_sub_lugannaniRice_isBigO`.
4. **Third-order normalizing-constant cancellation and sharpness**:
   `isBigO_mul_one_add_div_sub_one` and `renormalize_density_cancels_const`, together with exact
   Gaussian full-line and half-line moments (`integral_gaussianPDFReal_mul_linear_eq_zero`,
   `integral_Iic_gaussianPDFReal_mul_linear`) showing that constant $O(n^{-1})$ density
   perturbations cancel under renormalization whereas linear perturbations $k r$ ($k \neq 0$)
   leave a nonzero $O(n^{-1})$ tail integral.

## Main declarations

* `ProbabilityTheory.rStar`, `ProbabilityTheory.lugannaniRiceCDF`,
  `ProbabilityTheory.rStar_sq_half_eq`, `ProbabilityTheory.lugannaniRiceCDF_neg_neg`.
* `ProbabilityTheory.hasDerivAt_rStar_comp`, `ProbabilityTheory.hasDerivAt_rStar_jacobi`,
  `ProbabilityTheory.rStar_jacobi_expansion`.
* `ProbabilityTheory.tendsto_cdf_rStar_sub_lugannaniRice_isBigO_of_tendsto`,
  `ProbabilityTheory.tendsto_cdf_rStar_sub_lugannaniRice_isBigO`.
* `ProbabilityTheory.isBigO_mul_one_add_div_sub_one`,
  `ProbabilityTheory.renormalize_density_cancels_const`,
  `ProbabilityTheory.integral_gaussianPDFReal_mul_linear_eq_zero`,
  `ProbabilityTheory.integral_Iic_gaussianPDFReal_mul_linear`,
  `ProbabilityTheory.integral_Iic_gaussianPDFReal_mul_linear_ne_zero`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real Asymptotics
open scoped Topology NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Barndorff–Nielsen's `r*` and Lugannani–Rice Tail Approximation -/

/-- **Barndorff–Nielsen's modified signed likelihood root** $r^*(r, q) = r + \frac{1}{r}
\log(q / r)$, totalized to $0$ when $r = 0$. -/
def rStar (r q : ℝ) : ℝ := r + r⁻¹ * Real.log (q / r)

theorem rStar_def : rStar = fun r q ↦ r + r⁻¹ * Real.log (q / r) := by
  ext r q; unfold rStar; rfl

@[simp, grind =] theorem rStar_apply (r q : ℝ) :
    rStar r q = r + r⁻¹ * Real.log (q / r) := by unfold rStar; rfl

theorem rStar_zero_left (q : ℝ) : rStar 0 q = 0 := by simp [rStar_apply]

theorem rStar_self (r : ℝ) : rStar r r = r := by
  rcases eq_or_ne r 0 with rfl | hr <;> simp [rStar_apply, *]

theorem rStar_neg_neg (r q : ℝ) : rStar (-r) (-q) = -rStar r q := by
  simp only [rStar_apply, neg_div_neg_eq, inv_neg]; ring

theorem rStar_one_exp_one : rStar 1 (Real.exp 1) = 2 := by
  simp [rStar_apply]; norm_num

/-- Exact exponent transformation identity relating $\exp(-r^2/2)\,(r/q)$ to
$\exp(-(r^*)^2/2)$ when $r \neq 0$ and $0 < q / r$. -/
theorem rStar_sq_half_eq {r q : ℝ} (hr : r ≠ 0) (hq : 0 < q / r) :
    Real.exp (-(r ^ 2 / 2)) * (r / q) =
      Real.exp (-(rStar r q ^ 2 / 2) + (Real.log (q / r)) ^ 2 / (2 * r ^ 2)) := by
  have hexp : r / q = Real.exp (-Real.log (q / r)) := by
    rw [Real.exp_neg, Real.exp_log hq, inv_div]
  rw [hexp, ← Real.exp_add, rStar_apply]
  congr 1
  field_simp [hr]; ring

/-- The **Lugannani–Rice saddlepoint tail approximation**
$\Phi(r) + \phi(r)\left(\frac{1}{r} - \frac{1}{q}\right)$, where $\Phi$ and $\phi$ are the
standard normal CDF and density. -/
def lugannaniRiceCDF (r q : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) r + gaussianPDFReal 0 1 r * (r⁻¹ - q⁻¹)

theorem lugannaniRiceCDF_def :
    lugannaniRiceCDF = fun r q ↦
      cdf (gaussianReal 0 1) r + gaussianPDFReal 0 1 r * (r⁻¹ - q⁻¹) := by
  ext r q; unfold lugannaniRiceCDF; rfl

@[simp, grind =] theorem lugannaniRiceCDF_apply (r q : ℝ) :
    lugannaniRiceCDF r q = cdf (gaussianReal 0 1) r + gaussianPDFReal 0 1 r * (r⁻¹ - q⁻¹) := by
  unfold lugannaniRiceCDF; rfl

theorem lugannaniRiceCDF_self (r : ℝ) :
    lugannaniRiceCDF r r = cdf (gaussianReal 0 1) r := by simp [lugannaniRiceCDF_apply]

/-- Reflection symmetry of the Lugannani–Rice approximation under simultaneous sign reversal
$(r, q) \mapsto (-r, -q)$. -/
theorem lugannaniRiceCDF_neg_neg (r q : ℝ) :
    lugannaniRiceCDF (-r) (-q) = 1 - lugannaniRiceCDF r q := by
  rw [lugannaniRiceCDF_apply, lugannaniRiceCDF_apply,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    TauCeti.Probability.gaussianPDFReal_zero_neg]
  simp only [inv_neg]; ring

/-! ### 2. Jacobi Expansion and Asymptotic Equivalence -/

private lemma abs_le_of_mem_uIcc_zero {t u : ℝ} (ht : t ∈ uIcc 0 u) : |t| ≤ |u| := by
  rcases le_total 0 u with h0 | h0
  · rw [uIcc_of_le h0] at ht
    rw [abs_of_nonneg ht.1, abs_of_nonneg h0]; exact ht.2
  · rw [uIcc_of_ge h0] at ht
    rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]

private lemma abs_log_one_add_sub_sub_half_sq_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  let g' : ℝ → ℝ := fun t ↦ t ^ 2 / (1 + t)
  have hg_deriv : ∀ t ∈ uIcc 0 u, HasDerivWithinAt g (g' t) (uIcc 0 u) t := fun t ht ↦ by
    have htabs : |t| ≤ 1 / 2 := (abs_le_of_mem_uIcc_zero ht).trans hu
    have hpos : (0 : ℝ) < 1 + t := by linarith [(abs_le.mp htabs).1]
    have hd1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id' t).const_add (1 : ℝ)).log hpos.ne'
    have hd2 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - t) t := by
      convert (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2) using 1; norm_num
    exact (hd1.sub hd2).congr_deriv (by simp only [g']; field_simp [hpos.ne']; ring)
      |>.hasDerivWithinAt
  have hbound : ∀ t ∈ uIcc 0 u, ‖g' t‖ ≤ 2 * u ^ 2 := fun t ht ↦ by
    have htu := abs_le_of_mem_uIcc_zero ht
    have hpos : (1 : ℝ) / 2 ≤ 1 + t := by linarith [(abs_le.mp (htu.trans hu)).1]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t),
      abs_of_pos (by linarith : 0 < 1 + t)]
    calc t ^ 2 / (1 + t) ≤ t ^ 2 / (1 / 2) := by gcongr
      _ = 2 * t ^ 2 := by ring
      _ ≤ 2 * u ^ 2 := by rw [← sq_abs t, ← sq_abs u]; gcongr
  have hmv := (convex_uIcc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hbound
    left_mem_uIcc right_mem_uIcc
  have hg0 : g 0 = 0 := by simp [g]
  rw [Real.norm_eq_abs, hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hmv
  calc |g u| ≤ 2 * u ^ 2 * |u| := hmv
    _ = 2 * |u| ^ 3 := by rw [← sq_abs u]; ring

private lemma abs_inv_one_add_sub_one_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u)⁻¹ - (1 - u + u ^ 2)| ≤ 2 * |u| ^ 3 := by
  have hpos : (1 : ℝ) / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hne : 1 + u ≠ 0 := ne_of_gt (by linarith)
  have h1 : (1 + u)⁻¹ - (1 - u + u ^ 2) = -(u ^ 3) / (1 + u) := by field_simp [hne]; ring
  rw [h1, abs_div, abs_neg, abs_pow, abs_of_pos (by linarith : 0 < 1 + u)]
  calc |u| ^ 3 / (1 + u) ≤ |u| ^ 3 / (1 / 2) := by gcongr
    _ = 2 * |u| ^ 3 := by ring

private lemma gaussianPDFReal_zero_one_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have h1 : (√(2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi]))
  have h2 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
  nlinarith [Real.exp_pos (-(x ^ 2 / 2))]

private lemma abs_cdf_gaussianReal_taylor_le {r δ : ℝ} (hδ : |δ| ≤ 1) :
    |cdf (gaussianReal 0 1) (r + δ) - cdf (gaussianReal 0 1) r -
      gaussianPDFReal 0 1 r * δ + (r * gaussianPDFReal 0 1 r / 2) * δ ^ 2| ≤
      ((|r| + 1) ^ 2 + 1) * |δ| ^ 3 := by
  let Φ := cdf (gaussianReal 0 1)
  let φ := gaussianPDFReal 0 1
  let M : ℝ := (|r| + 1) ^ 2 + 1
  let g₂ : ℝ → ℝ := fun t ↦ -(r + t) * φ (r + t) + r * φ r
  let g₁ : ℝ → ℝ := fun t ↦ φ (r + t) - φ r + r * φ r * t
  let g₀ : ℝ → ℝ := fun t ↦ Φ (r + t) - Φ r - φ r * t + (r * φ r / 2) * t ^ 2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt (fun x ↦ φ (r + x)) (-(r + t) * φ (r + t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ r + x) 1 t := by simpa using (hasDerivAt_id' t).const_add r
    exact ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (r + t)).comp t h1).congr_deriv
      (by simp only [φ]; norm_num)
  have hg₂_deriv : ∀ t : ℝ, HasDerivAt g₂ (((r + t) ^ 2 - 1) * φ (r + t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(r + x)) (-1) t := ((hasDerivAt_id' t).const_add r).neg
    exact ((h1.mul (hφ_deriv t)).add_const (r * φ r)).congr_deriv (by ring)
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
    have hlin : HasDerivAt (fun x ↦ r * φ r * x) (r * φ r) t := by
      simpa using (hasDerivAt_id' t).const_mul (r * φ r)
    exact ((hφ_deriv t).sub_const (φ r)).add hlin
  have hg₀_deriv : ∀ t : ℝ, HasDerivAt g₀ (g₁ t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ r + x) 1 t := by simpa using (hasDerivAt_id' t).const_add r
    have hΦ : HasDerivAt (fun x ↦ Φ (r + x)) (φ (r + t)) t := by
      exact ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (r + t)).comp t
        h1).congr_deriv (by simp only [φ]; ring)
    have hlin : HasDerivAt (fun x ↦ φ r * x) (φ r) t := by
      simpa using (hasDerivAt_id' t).const_mul (φ r)
    have hsq : HasDerivAt (fun x ↦ (r * φ r / 2) * x ^ 2) ((r * φ r / 2) * (2 * t)) t := by
      convert (hasDerivAt_pow 2 t).const_mul (r * φ r / 2) using 1; norm_num
    convert ((hΦ.sub_const (Φ r)).sub hlin).add hsq using 1; simp only [g₁]; ring
  have hg₂_bound : ∀ t : ℝ, |t| ≤ 1 → |g₂ t| ≤ M * |t| := fun t ht ↦ by
    have hmv := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hg₂_deriv x).hasDerivWithinAt)
      (fun x hx ↦ by
        have hx1 : |x| ≤ 1 := (abs_le_of_mem_uIcc_zero hx).trans ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (r + x))]
        have hsq : |(r + x) ^ 2 - 1| ≤ M := by
          have : |r + x| ≤ |r| + 1 := (abs_add_le r x).trans (by linarith)
          calc |(r + x) ^ 2 - 1| ≤ |(r + x) ^ 2| + |(-1 : ℝ)| := abs_add_le _ _
            _ = |r + x| ^ 2 + 1 := by rw [abs_pow, abs_neg, abs_one]
            _ ≤ (|r| + 1) ^ 2 + 1 := by gcongr
        calc |(r + x) ^ 2 - 1| * φ (r + x) ≤ M * φ (r + x) :=
              mul_le_mul_of_nonneg_right hsq (gaussianPDFReal_nonneg _ _ _)
          _ ≤ M * 1 := mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le_one _) (by positivity)
          _ = M := mul_one _)
      left_mem_uIcc right_mem_uIcc
    have hg0 : g₂ 0 = 0 := by simp [g₂]
    rw [Real.norm_eq_abs, hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hmv
    exact hmv
  have hg₁_bound : ∀ t : ℝ, |t| ≤ 1 → |g₁ t| ≤ M * |t| ^ 2 := fun t ht ↦ by
    have hmv := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hg₁_deriv x).hasDerivWithinAt)
      (fun x hx ↦ by
        have hxt := abs_le_of_mem_uIcc_zero hx
        rw [Real.norm_eq_abs]
        calc |g₂ x| ≤ M * |x| := hg₂_bound x (hxt.trans ht)
          _ ≤ M * |t| := by gcongr)
      left_mem_uIcc right_mem_uIcc
    have hg0 : g₁ 0 = 0 := by simp [g₁]
    rw [Real.norm_eq_abs, hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hmv
    calc |g₁ t| ≤ M * |t| * |t| := hmv
      _ = M * |t| ^ 2 := by ring
  have hmv := (convex_uIcc (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hg₀_deriv x).hasDerivWithinAt)
    (fun x hx ↦ by
      have hxδ := abs_le_of_mem_uIcc_zero hx
      rw [Real.norm_eq_abs]
      calc |g₁ x| ≤ M * |x| ^ 2 := hg₁_bound x (hxδ.trans hδ)
        _ ≤ M * |δ| ^ 2 := by gcongr)
    left_mem_uIcc right_mem_uIcc
  have hg0 : g₀ 0 = 0 := by simp [g₀]
  rw [Real.norm_eq_abs, hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hmv
  calc |g₀ δ| ≤ M * |δ| ^ 2 * |δ| := hmv
    _ = M * |δ| ^ 3 := by ring

/-- **General derivative formula for Barndorff–Nielsen's $r^*$**: if $q : \mathbb{R} \to
\mathbb{R}$ has derivative $q'$ at $t \neq 0$ with $q(t)/t > 0$, then $s \mapsto r^*(s, q(s))$
has derivative $1 - \frac{\log(q(t)/t)}{t^2} + \frac{t q' - q(t)}{t^2 q(t)}$ at $t$. -/
theorem hasDerivAt_rStar_comp {q : ℝ → ℝ} {q' t : ℝ} (ht : t ≠ 0) (hq : 0 < q t / t)
    (hd : HasDerivAt q q' t) :
    HasDerivAt (fun s ↦ rStar s (q s))
      (1 - Real.log (q t / t) / t ^ 2 + (t * q' - q t) / (t ^ 2 * q t)) t := by
  have hqt : q t ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hq
    exact lt_irrefl 0 hq
  have hdiv : HasDerivAt (fun s ↦ q s / s) ((q' * t - q t) / t ^ 2) t := by
    simpa using hd.fun_div (hasDerivAt_id' t) ht
  have hlog : HasDerivAt (fun s ↦ Real.log (q s / s))
      (((q' * t - q t) / t ^ 2) / (q t / t)) t :=
    hdiv.log hq.ne'
  have hprod : HasDerivAt (fun s ↦ s + s⁻¹ * Real.log (q s / s))
      (1 + (-(t ^ 2)⁻¹ * Real.log (q t / t) +
        t⁻¹ * (((q' * t - q t) / t ^ 2) / (q t / t)))) t :=
    (hasDerivAt_id' t).add ((hasDerivAt_inv ht).mul hlog)
  refine hprod.congr_deriv ?_
  field_simp [ht, hqt]
  ring

/-- Exact derivative of Barndorff–Nielsen's $r^*$ along the quadratic Jacobian curve
$q(t) = t (1 + a_1 t s + a_2 t^2 s^2)$ at $t = r \neq 0$ whenever
$1 + a_1 r s + a_2 r^2 s^2 > 0$. -/
theorem hasDerivAt_rStar_jacobi (a₁ a₂ s r : ℝ) (hr : r ≠ 0)
    (hh : 0 < 1 + a₁ * r * s + a₂ * r ^ 2 * s ^ 2) :
    HasDerivAt (fun t ↦ rStar t (t * (1 + a₁ * t * s + a₂ * t ^ 2 * s ^ 2)))
      (1 - r⁻¹ ^ 2 * Real.log (1 + a₁ * r * s + a₂ * r ^ 2 * s ^ 2) +
        r⁻¹ * ((a₁ * s + 2 * a₂ * r * s ^ 2) / (1 + a₁ * r * s + a₂ * r ^ 2 * s ^ 2))) r := by
  let h : ℝ → ℝ := fun t ↦ 1 + a₁ * t * s + a₂ * t ^ 2 * s ^ 2
  have hh_deriv : HasDerivAt h (a₁ * s + 2 * a₂ * r * s ^ 2) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + a₁ * t * s) (a₁ * s) r := by
      convert (((hasDerivAt_id' r).const_mul a₁).mul_const s).const_add (1 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ a₂ * t ^ 2 * s ^ 2) (2 * a₂ * r * s ^ 2) r := by
      convert (((hasDerivAt_pow 2 r).const_mul a₂).mul_const (s ^ 2)) using 1; ring
    exact h1.add h2
  have hq_deriv : HasDerivAt (fun t ↦ t * h t)
      (h r + r * (a₁ * s + 2 * a₂ * r * s ^ 2)) r := by
    simpa using (hasDerivAt_id' r).fun_mul hh_deriv
  have hq_pos : 0 < (r * h r) / r := by rwa [mul_div_cancel_left₀ _ hr]
  have hcomp := hasDerivAt_rStar_comp hr hq_pos hq_deriv
  rw [mul_div_cancel_left₀ _ hr] at hcomp
  refine hcomp.congr_deriv ?_
  have hne : h r ≠ 0 := hh.ne'
  dsimp only [h] at hne ⊢
  field_simp [hr, hne]
  ring

private lemma isBigO_rpow_le (p q : ℝ) (hpq : p ≤ q) :
    (fun n : ℕ ↦ (n : ℝ) ^ p) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ q := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn0 _),
    abs_of_pos (Real.rpow_pos_of_pos hn0 _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hn1 hpq

private lemma tendsto_rpow_neg_natCast {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop

private lemma rpow_neg_half_sq_eventually (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  norm_num [Real.rpow_neg_one]

private lemma rpow_neg_half_cube_eventually (n : ℕ) (hn : 1 ≤ n) :
    |(n : ℝ) ^ (-(1 / 2 : ℝ))| ^ 3 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [abs_of_pos (Real.rpow_pos_of_pos hn0 _), ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  norm_num

private lemma isBigO_linear_quad_nhds_zero (a b : ℝ) :
    (fun s : ℝ ↦ a * s + b * s ^ 2) =O[𝓝 (0 : ℝ)] id := by
  rw [isBigO_iff]
  refine ⟨|a| + |b|, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq]
  have hsq : |s| ^ 2 ≤ |s| := by nlinarith [abs_nonneg s, hs.le]
  calc |a * s + b * s ^ 2| ≤ |a * s| + |b * s ^ 2| := abs_add_le _ _
    _ = |a| * |s| + |b| * |s| ^ 2 := by rw [abs_mul, abs_mul, abs_pow]
    _ ≤ |a| * |s| + |b| * |s| := by gcongr
    _ = (|a| + |b|) * |s| := by ring

private lemma isBigO_abs_cube_nhds_zero_id :
    (fun s : ℝ ↦ |s| ^ 3) =O[𝓝 (0 : ℝ)] id := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs, id_eq, one_mul]
  have hsq : |s| ^ 2 ≤ |s| := by nlinarith [abs_nonneg s, hs.le]
  calc |s| ^ 3 = |s| ^ 2 * |s| := by ring
    _ ≤ |s| * 1 := by gcongr
    _ = |s| := mul_one _

private lemma isBigO_abs_cube_nhds_zero_sq :
    (fun s : ℝ ↦ |s| ^ 3) =O[𝓝 (0 : ℝ)] fun s ↦ s ^ 2 := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs, abs_pow, one_mul]
  calc |s| ^ 3 = |s| ^ 2 * |s| := by ring
    _ ≤ |s| ^ 2 * 1 := by gcongr
    _ = |s| ^ 2 := mul_one _

private lemma isBigO_rpow_neg_three_halves_of_poly {g : ℝ → ℝ}
    (hg : g =O[𝓝 (0 : ℝ)] fun s ↦ |s| ^ 3) :
    (fun n : ℕ ↦ g ((n : ℝ) ^ (-(1 / 2 : ℝ)))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have ht := tendsto_rpow_neg_natCast (by norm_num : (0 : ℝ) < 1 / 2)
  refine (hg.comp_tendsto ht).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact rpow_neg_half_cube_eventually n hn

private lemma isBigO_inv_sq_rpow_neg_three_halves :
    (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  refine (isBigO_rpow_le (-2 : ℝ) (-(3 / 2 : ℝ)) (by norm_num)).congr' ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn0.le, Real.rpow_natCast,
    inv_pow]

/-- **Jacobi expansion of $r^*$, $dr^*/dr$, and the induced density factor**: for $q_n(t) =
t(1 + a_1 t n^{-1/2} + a_2 t^2 n^{-1})$ and fixed $r \neq 0$, as $n \to \infty$,
1. $r^*(r, q_n(r)) = r + a_1 n^{-1/2} + (a_2 - \frac{1}{2}a_1^2) r n^{-1} + O(n^{-3/2})$,
2. $\frac{d}{dt}\big|_{t=r} r^*(t, q_n(t)) = 1 + (a_2 - \frac{1}{2}a_1^2) n^{-1} + O(n^{-3/2})$,
3. $\exp(-r^2/2)\,\frac{r}{q_n(r)}\,\bigl(\frac{d r^*}{d r}\bigr)^{-1} =
   \exp(-(r^*)^2/2)\bigl(1 + (a_1^2 - a_2) n^{-1}\bigr) + O(n^{-3/2})$. -/
theorem rStar_jacobi_expansion {a₁ a₂ r : ℝ} (hr : r ≠ 0) :
    let q : ℕ → ℝ → ℝ := fun n t ↦
      t * (1 + a₁ * t * (n : ℝ) ^ (-(1 / 2 : ℝ)) + a₂ * t ^ 2 * (n : ℝ)⁻¹)
    ((fun n : ℕ ↦ rStar r (q n r) -
        (r + a₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) + (a₂ - a₁ ^ 2 / 2) * r * (n : ℝ)⁻¹)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    ((fun n : ℕ ↦ deriv (fun t ↦ rStar t (q n t)) r -
        (1 + (a₂ - a₁ ^ 2 / 2) * (n : ℝ)⁻¹)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    ((fun n : ℕ ↦ Real.exp (-(r ^ 2 / 2)) * (r / q n r) *
        (deriv (fun t ↦ rStar t (q n t)) r)⁻¹ -
        Real.exp (-(rStar r (q n r) ^ 2 / 2)) * (1 + (a₁ ^ 2 - a₂) * (n : ℝ)⁻¹)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  intro q
  let u : ℝ → ℝ := fun s ↦ a₁ * r * s + a₂ * r ^ 2 * s ^ 2
  let h : ℝ → ℝ := fun s ↦ 1 + u s
  have hu_tend : Tendsto u (𝓝 (0 : ℝ)) (𝓝 0) :=
    ((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_id.pow 2))).tendsto' 0 0 (by simp)
  have hu_O : u =O[𝓝 (0 : ℝ)] id := isBigO_linear_quad_nhds_zero (a₁ * r) (a₂ * r ^ 2)
  have hlog_err : (fun s : ℝ ↦ Real.log (h s) -
      (a₁ * r * s + (a₂ - a₁ ^ 2 / 2) * r ^ 2 * s ^ 2)) =O[𝓝 (0 : ℝ)] fun s ↦ |s| ^ 3 := by
    have hstep1 : (fun s : ℝ ↦ Real.log (1 + u s) - (u s - u s ^ 2 / 2)) =O[𝓝 (0 : ℝ)]
        fun s ↦ |s| ^ 3 := by
      have hhalf : ∀ᶠ s in 𝓝 (0 : ℝ), |u s| ≤ 1 / 2 := by
        simpa [Real.dist_eq] using
          hu_tend.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      have hb : (fun s ↦ Real.log (1 + u s) - (u s - u s ^ 2 / 2)) =O[𝓝 (0 : ℝ)]
          fun s ↦ |u s| ^ 3 := by
        rw [isBigO_iff]
        refine ⟨2, hhalf.mono fun s hs ↦ ?_⟩
        simpa [Real.norm_eq_abs, abs_pow] using abs_log_one_add_sub_sub_half_sq_le hs
      exact hb.trans (by simpa [Real.norm_eq_abs, abs_pow] using (hu_O.pow 3).norm_norm)
    have hpoly : (fun s : ℝ ↦ (u s - u s ^ 2 / 2) -
        (a₁ * r * s + (a₂ - a₁ ^ 2 / 2) * r ^ 2 * s ^ 2)) =O[𝓝 (0 : ℝ)] fun s ↦ |s| ^ 3 := by
      rw [isBigO_iff]
      refine ⟨|a₁ * a₂ * r ^ 3| + |a₂ ^ 2 * r ^ 4 / 2|, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      have heq : (u s - u s ^ 2 / 2) - (a₁ * r * s + (a₂ - a₁ ^ 2 / 2) * r ^ 2 * s ^ 2) =
          -(a₁ * a₂ * r ^ 3) * s ^ 3 - (a₂ ^ 2 * r ^ 4 / 2) * s ^ 4 := by
        simp only [u]; ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs, heq]
      have hs4 : |s| ^ 4 ≤ |s| ^ 3 := by
        calc |s| ^ 4 = |s| ^ 3 * |s| := by ring
          _ ≤ |s| ^ 3 * 1 := by gcongr
          _ = |s| ^ 3 := mul_one _
      calc |-(a₁ * a₂ * r ^ 3) * s ^ 3 - (a₂ ^ 2 * r ^ 4 / 2) * s ^ 4|
          ≤ |-(a₁ * a₂ * r ^ 3) * s ^ 3| + |(a₂ ^ 2 * r ^ 4 / 2) * s ^ 4| := abs_sub _ _
        _ = |a₁ * a₂ * r ^ 3| * |s| ^ 3 + |a₂ ^ 2 * r ^ 4 / 2| * |s| ^ 4 := by
            rw [abs_mul (-(a₁ * a₂ * r ^ 3)), abs_neg, abs_mul (a₂ ^ 2 * r ^ 4 / 2),
              abs_pow, abs_pow]
        _ ≤ |a₁ * a₂ * r ^ 3| * |s| ^ 3 + |a₂ ^ 2 * r ^ 4 / 2| * |s| ^ 3 := by gcongr
        _ = (|a₁ * a₂ * r ^ 3| + |a₂ ^ 2 * r ^ 4 / 2|) * |s| ^ 3 := by ring
    convert hstep1.add hpoly using 1; ext s; simp only [h, u]; ring
  have h1 : (fun n : ℕ ↦ rStar r (q n r) -
      (r + a₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) + (a₂ - a₁ ^ 2 / 2) * r * (n : ℝ)⁻¹)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hscaled : (fun s : ℝ ↦ r⁻¹ * Real.log (h s) -
        (a₁ * s + (a₂ - a₁ ^ 2 / 2) * r * s ^ 2)) =O[𝓝 (0 : ℝ)] fun s ↦ |s| ^ 3 := by
      refine (hlog_err.const_mul_left r⁻¹).congr' (Eventually.of_forall fun s ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      field_simp [hr]
    refine (isBigO_rpow_neg_three_halves_of_poly hscaled).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq := rpow_neg_half_sq_eventually n hn
    simp only [q, rStar_apply, mul_div_cancel_left₀ _ hr, h, u, hsq, ← add_assoc]; ring
  let dFun : ℝ → ℝ := fun s ↦
    1 - r⁻¹ ^ 2 * Real.log (h s) + r⁻¹ * ((a₁ * s + 2 * a₂ * r * s ^ 2) / h s)
  have hd_err : (fun s : ℝ ↦ dFun s - (1 + (a₂ - a₁ ^ 2 / 2) * s ^ 2)) =O[𝓝 (0 : ℝ)]
      fun s ↦ |s| ^ 3 := by
    have hinv_u : (fun s : ℝ ↦ (1 + u s)⁻¹ - (1 - u s + u s ^ 2)) =O[𝓝 (0 : ℝ)]
        fun s ↦ |s| ^ 3 := by
      have hhalf : ∀ᶠ s in 𝓝 (0 : ℝ), |u s| ≤ 1 / 2 := by
        simpa [Real.dist_eq] using
          hu_tend.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      have hb : (fun s ↦ (1 + u s)⁻¹ - (1 - u s + u s ^ 2)) =O[𝓝 (0 : ℝ)]
          fun s ↦ |u s| ^ 3 := by
        rw [isBigO_iff]
        refine ⟨2, hhalf.mono fun s hs ↦ ?_⟩
        simpa [Real.norm_eq_abs, abs_pow] using abs_inv_one_add_sub_one_sub_le hs
      exact hb.trans (by simpa [Real.norm_eq_abs, abs_pow] using (hu_O.pow 3).norm_norm)
    have hnum_O : (fun s : ℝ ↦ r⁻¹ * (a₁ * s + 2 * a₂ * r * s ^ 2)) =O[𝓝 (0 : ℝ)] id := by
      simpa [mul_add, ← mul_assoc] using
        isBigO_linear_quad_nhds_zero (r⁻¹ * a₁) (r⁻¹ * (2 * a₂ * r))
    have hpart1 : (fun s : ℝ ↦ -(r⁻¹ ^ 2) * (Real.log (h s) -
        (a₁ * r * s + (a₂ - a₁ ^ 2 / 2) * r ^ 2 * s ^ 2))) =O[𝓝 (0 : ℝ)] fun s ↦ |s| ^ 3 :=
      hlog_err.const_mul_left (-(r⁻¹ ^ 2))
    have hpart2 : (fun s : ℝ ↦ r⁻¹ * (a₁ * s + 2 * a₂ * r * s ^ 2) *
        ((1 + u s)⁻¹ - (1 - u s + u s ^ 2))) =O[𝓝 (0 : ℝ)] fun s ↦ |s| ^ 3 := by
      refine (hnum_O.mul hinv_u).trans ?_
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, id_eq, one_mul]
      exact mul_le_of_le_one_left (by positivity) hs.le
    have hpart3 : (fun s : ℝ ↦ r⁻¹ * (a₁ * s + 2 * a₂ * r * s ^ 2) * (1 - u s + u s ^ 2) -
        (r⁻¹ * a₁ * s + (2 * a₂ - a₁ ^ 2) * s ^ 2)) =O[𝓝 (0 : ℝ)] fun s ↦ |s| ^ 3 := by
      rw [isBigO_iff]
      let C : ℝ :=
        |-3 * a₁ * a₂ * r + a₁ ^ 3 * r| + |4 * a₁ ^ 2 * a₂ * r ^ 2 - 2 * a₂ ^ 2 * r ^ 2| +
        |5 * a₁ * a₂ ^ 2 * r ^ 3| + |2 * a₂ ^ 3 * r ^ 4|
      refine ⟨C, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      have heq : r⁻¹ * (a₁ * s + 2 * a₂ * r * s ^ 2) * (1 - u s + u s ^ 2) -
          (r⁻¹ * a₁ * s + (2 * a₂ - a₁ ^ 2) * s ^ 2) =
          s ^ 3 * (-3 * a₁ * a₂ * r + a₁ ^ 3 * r +
            (4 * a₁ ^ 2 * a₂ * r ^ 2 - 2 * a₂ ^ 2 * r ^ 2) * s +
            5 * a₁ * a₂ ^ 2 * r ^ 3 * s ^ 2 + 2 * a₂ ^ 3 * r ^ 4 * s ^ 3) := by
        simp only [u]; field_simp [hr]; ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs, heq, abs_mul, abs_pow]
      have h1s : |s| ≤ 1 := hs.le
      have h2s : |s| ^ 2 ≤ 1 := by nlinarith [abs_nonneg s]
      have h3s : |s| ^ 3 ≤ 1 := by
        calc |s| ^ 3 = |s| ^ 2 * |s| := by ring
          _ ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul 1
      have hpoly : |-3 * a₁ * a₂ * r + a₁ ^ 3 * r +
          (4 * a₁ ^ 2 * a₂ * r ^ 2 - 2 * a₂ ^ 2 * r ^ 2) * s +
          5 * a₁ * a₂ ^ 2 * r ^ 3 * s ^ 2 + 2 * a₂ ^ 3 * r ^ 4 * s ^ 3| ≤ C := by
        calc _ ≤ |-3 * a₁ * a₂ * r + a₁ ^ 3 * r +
                (4 * a₁ ^ 2 * a₂ * r ^ 2 - 2 * a₂ ^ 2 * r ^ 2) * s +
                5 * a₁ * a₂ ^ 2 * r ^ 3 * s ^ 2| + |2 * a₂ ^ 3 * r ^ 4 * s ^ 3| :=
              abs_add_le _ _
          _ ≤ |-3 * a₁ * a₂ * r + a₁ ^ 3 * r +
                (4 * a₁ ^ 2 * a₂ * r ^ 2 - 2 * a₂ ^ 2 * r ^ 2) * s| +
                |5 * a₁ * a₂ ^ 2 * r ^ 3 * s ^ 2| + |2 * a₂ ^ 3 * r ^ 4 * s ^ 3| := by
              gcongr; exact abs_add_le _ _
          _ ≤ |-3 * a₁ * a₂ * r + a₁ ^ 3 * r| +
                |(4 * a₁ ^ 2 * a₂ * r ^ 2 - 2 * a₂ ^ 2 * r ^ 2) * s| +
                |5 * a₁ * a₂ ^ 2 * r ^ 3 * s ^ 2| + |2 * a₂ ^ 3 * r ^ 4 * s ^ 3| := by
              gcongr; exact abs_add_le _ _
          _ = |-3 * a₁ * a₂ * r + a₁ ^ 3 * r| +
                |4 * a₁ ^ 2 * a₂ * r ^ 2 - 2 * a₂ ^ 2 * r ^ 2| * |s| +
                |5 * a₁ * a₂ ^ 2 * r ^ 3| * |s| ^ 2 + |2 * a₂ ^ 3 * r ^ 4| * |s| ^ 3 := by
              simp only [abs_mul, abs_pow]
          _ ≤ |-3 * a₁ * a₂ * r + a₁ ^ 3 * r| +
                |4 * a₁ ^ 2 * a₂ * r ^ 2 - 2 * a₂ ^ 2 * r ^ 2| * 1 +
                |5 * a₁ * a₂ ^ 2 * r ^ 3| * 1 + |2 * a₂ ^ 3 * r ^ 4| * 1 := by gcongr
          _ = C := by simp only [C]; ring
      calc |s| ^ 3 * |-3 * a₁ * a₂ * r + a₁ ^ 3 * r +
            (4 * a₁ ^ 2 * a₂ * r ^ 2 - 2 * a₂ ^ 2 * r ^ 2) * s +
            5 * a₁ * a₂ ^ 2 * r ^ 3 * s ^ 2 + 2 * a₂ ^ 3 * r ^ 4 * s ^ 3|
          ≤ |s| ^ 3 * C := by gcongr
        _ = C * |s| ^ 3 := by ring
    refine ((hpart1.add hpart2).add hpart3).congr' (Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    simp only [dFun, h, u]; field_simp [hr]; ring
  have h2 : (fun n : ℕ ↦ deriv (fun t ↦ rStar t (q n t)) r -
      (1 + (a₂ - a₁ ^ 2 / 2) * (n : ℝ)⁻¹)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hh_pos : ∀ᶠ n : ℕ in atTop, 0 < h ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by
      have ht := tendsto_rpow_neg_natCast (by norm_num : (0 : ℝ) < 1 / 2)
      have hlim : Tendsto (fun n : ℕ ↦ h ((n : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 1) := by
        have hc : Continuous h := by dsimp [h, u]; fun_prop
        have h0 : h 0 = 1 := by simp [h, u]
        have h1' : Tendsto (fun n : ℕ ↦ h ((n : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 (h 0)) :=
          (hc.tendsto 0).comp ht
        rwa [h0] at h1'
      exact hlim.eventually (Ioi_mem_nhds zero_lt_one)
    refine (isBigO_rpow_neg_three_halves_of_poly hd_err).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 1, hh_pos] with n hn hpos
    have hsq := rpow_neg_half_sq_eventually n hn
    have hpos' : 0 < 1 + a₁ * r * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        a₂ * r ^ 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      simpa [h, u, ← add_assoc] using hpos
    have hderiv := (hasDerivAt_rStar_jacobi a₁ a₂ ((n : ℝ) ^ (-(1 / 2 : ℝ))) r hr hpos').deriv
    have hq_eq : (fun t ↦ rStar t (q n t)) =
        fun t ↦ rStar t (t * (1 + a₁ * t * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          a₂ * t ^ 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) := by ext t; simp only [q, hsq]
    rw [hq_eq, hderiv]
    simp only [dFun, h, u, hsq, ← add_assoc]
  have h3 : (fun n : ℕ ↦ Real.exp (-(r ^ 2 / 2)) * (r / q n r) *
      (deriv (fun t ↦ rStar t (q n t)) r)⁻¹ -
      Real.exp (-(rStar r (q n r) ^ 2 / 2)) * (1 + (a₁ ^ 2 - a₂) * (n : ℝ)⁻¹)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hexp_rstar_O1 : (fun n : ℕ ↦ Real.exp (-(rStar r (q n r) ^ 2 / 2))) =O[atTop]
        fun _ : ℕ ↦ (1 : ℝ) := by
      rw [isBigO_iff]
      refine ⟨1, Eventually.of_forall fun n ↦ ?_⟩
      rw [Real.norm_eq_abs, abs_exp, Real.norm_eq_abs, abs_one, mul_one]
      exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (rStar r (q n r))])
    have hlog_div : (fun n : ℕ ↦ (Real.log (q n r / r)) ^ 2 / (2 * r ^ 2) -
        (a₁ ^ 2 / 2) * (n : ℝ)⁻¹) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hl1 : (fun s : ℝ ↦ Real.log (h s)) =O[𝓝 (0 : ℝ)] id := by
        have hm := isBigO_linear_quad_nhds_zero (a₁ * r) ((a₂ - a₁ ^ 2 / 2) * r ^ 2)
        simpa using (hlog_err.trans isBigO_abs_cube_nhds_zero_id).add hm
      have hl_sub : (fun s : ℝ ↦ Real.log (h s) - a₁ * r * s) =O[𝓝 (0 : ℝ)] fun s ↦ s ^ 2 := by
        have hr1 : (fun s : ℝ ↦ (a₂ - a₁ ^ 2 / 2) * r ^ 2 * s ^ 2) =O[𝓝 (0 : ℝ)] fun s ↦ s ^ 2 :=
          isBigO_const_mul_self _ _ _
        refine ((hlog_err.trans isBigO_abs_cube_nhds_zero_sq).add hr1).congr'
          (Eventually.of_forall fun s ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
      have hsq_diff : (fun s : ℝ ↦ (Real.log (h s)) ^ 2 - (a₁ * r * s) ^ 2) =O[𝓝 (0 : ℝ)]
          fun s ↦ |s| ^ 3 := by
        have hmul : (fun s : ℝ ↦ (Real.log (h s) - a₁ * r * s) * (Real.log (h s) + a₁ * r * s))
            =O[𝓝 (0 : ℝ)] fun s ↦ s ^ 2 * s := by
          simpa only [id_eq] using hl_sub.mul (hl1.add (isBigO_const_mul_self (a₁ * r) id (𝓝 0)))
        refine hmul.norm_right.congr' (Eventually.of_forall fun s ↦ by ring)
          (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        ring
      have hlog_s : (fun s : ℝ ↦ (Real.log (h s)) ^ 2 / (2 * r ^ 2) - (a₁ ^ 2 / 2) * s ^ 2)
          =O[𝓝 (0 : ℝ)] fun s ↦ |s| ^ 3 := by
        refine (hsq_diff.const_mul_left (2 * r ^ 2)⁻¹).congr' (Eventually.of_forall fun s ↦ ?_)
          (Eventually.of_forall fun _ ↦ rfl)
        field_simp [hr]
      refine (isBigO_rpow_neg_three_halves_of_poly hlog_s).congr' ?_
        (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsq := rpow_neg_half_sq_eventually n hn
      simp only [q, mul_div_cancel_left₀ _ hr, h, u, hsq, ← add_assoc]
    let w : ℕ → ℝ := fun n ↦ (Real.log (q n r / r)) ^ 2 / (2 * r ^ 2)
    have hw_O : w =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
      have h1_inv := hlog_div.trans (isBigO_rpow_le (-(3 / 2 : ℝ)) (-1 : ℝ) (by norm_num))
      have h1' : (fun n : ℕ ↦ w n - (a₁ ^ 2 / 2) * (n : ℝ)⁻¹) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
        refine h1_inv.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
        filter_upwards [eventually_ge_atTop 1] with n _
        exact Real.rpow_neg_one (n : ℝ)
      refine (h1'.add (isBigO_const_mul_self (a₁ ^ 2 / 2) (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop)).congr'
        (Eventually.of_forall fun n ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
    have hw_tend : Tendsto w atTop (𝓝 0) :=
      hw_O.trans_tendsto (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hexp_w : (fun n : ℕ ↦ Real.exp (w n) - (1 + (a₁ ^ 2 / 2) * (n : ℝ)⁻¹)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hle1 : ∀ᶠ n in atTop, |w n| ≤ 1 := by
        simpa [Real.dist_eq] using
          hw_tend.eventually (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)
      have hexp_sub : (fun n : ℕ ↦ Real.exp (w n) - 1 - w n) =O[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hb : (fun n : ℕ ↦ Real.exp (w n) - 1 - w n) =O[atTop] fun n : ℕ ↦ w n ^ 2 := by
          rw [isBigO_iff]
          refine ⟨1, hle1.mono fun n hn ↦ ?_⟩
          simpa [Real.norm_eq_abs, one_mul] using Real.abs_exp_sub_one_sub_id_le hn
        exact hb.trans ((hw_O.pow 2).trans isBigO_inv_sq_rpow_neg_three_halves)
      refine (hexp_sub.add hlog_div).congr' (Eventually.of_forall fun n ↦ by simp only [w]; ring)
        (Eventually.of_forall fun _ ↦ rfl)
    let d : ℕ → ℝ := fun n ↦ deriv (fun t ↦ rStar t (q n t)) r
    have hd_tend : Tendsto d atTop (𝓝 1) := by
      have ht1 : Tendsto (fun n : ℕ ↦ d n - (1 + (a₂ - a₁ ^ 2 / 2) * (n : ℝ)⁻¹)) atTop (𝓝 0) :=
        h2.trans_tendsto (tendsto_rpow_neg_natCast (by norm_num : (0 : ℝ) < 3 / 2))
      have ht2 : Tendsto (fun n : ℕ ↦ 1 + (a₂ - a₁ ^ 2 / 2) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (a₂ - a₁ ^ 2 / 2))
      simpa using ht1.add ht2
    have hd_inv : (fun n : ℕ ↦ (d n)⁻¹ - (1 - (a₂ - a₁ ^ 2 / 2) * (n : ℝ)⁻¹)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hdn_half : ∀ᶠ n in atTop, |d n - 1| ≤ 1 / 2 := by
        simpa [Real.dist_eq] using
          hd_tend.eventually (Metric.closedBall_mem_nhds (1 : ℝ) (by norm_num))
      have hdn1 : (fun n : ℕ ↦ d n - 1) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
        have h1_inv : (fun n : ℕ ↦ d n - (1 + (a₂ - a₁ ^ 2 / 2) * (n : ℝ)⁻¹)) =O[atTop]
            fun n : ℕ ↦ (n : ℝ)⁻¹ := by
          refine (h2.trans (isBigO_rpow_le (-(3 / 2 : ℝ)) (-1 : ℝ) (by norm_num))).congr'
            (Eventually.of_forall fun _ ↦ rfl) ?_
          filter_upwards [eventually_ge_atTop 1] with n _
          exact Real.rpow_neg_one (n : ℝ)
        refine (h1_inv.add (isBigO_const_mul_self (a₂ - a₁ ^ 2 / 2)
          (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop)).congr' (Eventually.of_forall fun n ↦ by ring)
          (Eventually.of_forall fun _ ↦ rfl)
      have hinv1 : (fun n : ℕ ↦ (d n)⁻¹ - (2 - d n)) =O[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hb : (fun n : ℕ ↦ (d n)⁻¹ - (2 - d n)) =O[atTop] fun n : ℕ ↦ (d n - 1) ^ 2 := by
          rw [isBigO_iff]
          refine ⟨2, hdn_half.mono fun n hn ↦ ?_⟩
          have hpos : (1 : ℝ) / 2 ≤ d n := by linarith [(abs_le.mp hn).1]
          have hd0 : d n ≠ 0 := ne_of_gt (by linarith)
          have heq : (d n)⁻¹ - (2 - d n) = (d n - 1) ^ 2 / d n := by field_simp [hd0]; ring
          rw [Real.norm_eq_abs, Real.norm_eq_abs, heq, abs_div,
            abs_of_pos (by linarith : 0 < d n), abs_of_nonneg (sq_nonneg (d n - 1))]
          calc (d n - 1) ^ 2 / d n ≤ (d n - 1) ^ 2 / (1 / 2) := by gcongr
            _ = 2 * (d n - 1) ^ 2 := by ring
        exact hb.trans ((hdn1.pow 2).trans isBigO_inv_sq_rpow_neg_three_halves)
      refine (hinv1.add h2.neg_left).congr' (Eventually.of_forall fun n ↦ by ring)
        (Eventually.of_forall fun _ ↦ rfl)
    have hprod_rel : (fun n : ℕ ↦ Real.exp (w n) * (d n)⁻¹ - (1 + (a₁ ^ 2 - a₂) * (n : ℝ)⁻¹))
        =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      let A : ℕ → ℝ := fun n ↦ 1 + (a₁ ^ 2 / 2) * (n : ℝ)⁻¹
      let B : ℕ → ℝ := fun n ↦ 1 - (a₂ - a₁ ^ 2 / 2) * (n : ℝ)⁻¹
      have hA1 : A =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (a₁ ^ 2 / 2)))
          |>.isBigO_one ℝ
      have hd_inv1 : (fun n : ℕ ↦ (d n)⁻¹) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
        (hd_tend.inv₀ one_ne_zero).isBigO_one ℝ
      have hsplit1 : (fun n : ℕ ↦ (Real.exp (w n) - A n) * (d n)⁻¹) =O[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by simpa using hexp_w.mul hd_inv1
      have hsplit2 : (fun n : ℕ ↦ A n * ((d n)⁻¹ - B n)) =O[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by simpa using hA1.mul hd_inv
      have hsplit3 : (fun n : ℕ ↦ A n * B n - (1 + (a₁ ^ 2 - a₂) * (n : ℝ)⁻¹)) =O[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have heq : (fun n : ℕ ↦ A n * B n - (1 + (a₁ ^ 2 - a₂) * (n : ℝ)⁻¹)) =
            fun n : ℕ ↦ (-(a₁ ^ 2 / 2 * (a₂ - a₁ ^ 2 / 2))) * ((n : ℝ)⁻¹) ^ 2 := by
          ext n; simp only [A, B]; ring
        rw [heq]
        exact (isBigO_const_mul_self _ _ _).trans isBigO_inv_sq_rpow_neg_three_halves
      exact ((hsplit1.add hsplit2).add hsplit3).congr'
        (Eventually.of_forall fun n ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
    have hq_pos : ∀ᶠ n : ℕ in atTop, 0 < q n r / r := by
      have t1 := tendsto_rpow_neg_natCast (by norm_num : (0 : ℝ) < 1 / 2)
      have t2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hlim : Tendsto (fun n : ℕ ↦ q n r / r) atTop (𝓝 1) := by
        have heq : ∀ n : ℕ, q n r / r =
            1 + a₁ * r * (n : ℝ) ^ (-(1 / 2 : ℝ)) + a₂ * r ^ 2 * (n : ℝ)⁻¹ := fun n ↦ by
          simp only [q, mul_div_cancel_left₀ _ hr]
        simp_rw [heq]
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (t1.const_mul (a₁ * r))).add
          (t2.const_mul (a₂ * r ^ 2)))
      exact hlim.eventually (Ioi_mem_nhds zero_lt_one)
    refine (hexp_rstar_O1.mul hprod_rel).congr' ?_ (Eventually.of_forall fun n ↦ by simp)
    filter_upwards [hq_pos] with n hqn
    rw [rStar_sq_half_eq hr hqn, Real.exp_add]
    simp only [w, d]; ring
  exact ⟨h1, h2, h3⟩

/-- **Asymptotic $O(n^{-3/2})$ equivalence of $\Phi(r^*)$ and the Lugannani–Rice formula** for
general sequences $(r_n, q_n)$ with $r_n \to r_0 \neq 0$ and $q_n - r_n = O(n^{-1/2})$. -/
theorem tendsto_cdf_rStar_sub_lugannaniRice_isBigO_of_tendsto {r q : ℕ → ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) (hr₀ : r₀ ≠ 0)
    (hq : (fun n ↦ q n - r n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    (fun n ↦ cdf (gaussianReal 0 1) (rStar (r n) (q n)) - lugannaniRiceCDF (r n) (q n))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℕ → ℝ := fun n ↦ q n / r n - 1
  have hr_ne : ∀ᶠ n in atTop, r n ≠ 0 := hr.eventually_ne hr₀
  have hr_inv_O : (fun n ↦ (r n)⁻¹) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    (hr.inv₀ hr₀).isBigO_one ℝ
  have hr_O : r =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := hr.isBigO_one ℝ
  have hε_O : ε =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine (hr_inv_O.mul hq).congr' ?_ (Eventually.of_forall fun n ↦ by simp)
    filter_upwards [hr_ne] with n hn
    simp only [ε]; field_simp [hn]
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    hε_O.trans_tendsto (tendsto_rpow_neg_natCast (by norm_num : (0 : ℝ) < 1 / 2))
  have hε3_O : (fun n ↦ |ε n| ^ 3) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    refine (hε_O.norm_left.pow 3).congr' (Eventually.of_forall fun n ↦ by simp) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hε_half : ∀ᶠ n in atTop, |ε n| ≤ 1 / 2 := by
    simpa [Real.dist_eq] using
      hε_tend.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num))
  let δ : ℕ → ℝ := fun n ↦ (r n)⁻¹ * Real.log (q n / r n)
  have hε_sq_O : (fun n ↦ ε n ^ 2) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
    refine (hε_O.pow 2).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hδ_O : δ =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hb : (fun n ↦ Real.log (1 + ε n) - (ε n - ε n ^ 2 / 2)) =O[atTop]
        fun n ↦ |ε n| ^ 3 := by
      rw [isBigO_iff]
      refine ⟨2, hε_half.mono fun n hn ↦ ?_⟩
      simpa [Real.norm_eq_abs, abs_pow] using abs_log_one_add_sub_sub_half_sq_le hn
    have hε3_half : (fun n ↦ |ε n| ^ 3) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      hε3_O.trans (isBigO_rpow_le (-(3 / 2 : ℝ)) (-(1 / 2 : ℝ)) (by norm_num))
    have hlog_O : (fun n ↦ Real.log (q n / r n)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h2 := hε_O.sub
        ((hε_sq_O.trans (isBigO_rpow_le (-1) (-(1 / 2)) (by norm_num))).const_mul_left (1 / 2))
      refine ((hb.trans hε3_half).add h2).congr' (Eventually.of_forall fun n ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      dsimp only
      have h1ε : 1 + ε n = q n / r n := by simp only [ε]; ring
      rw [h1ε]; ring
    simpa [δ, one_mul] using hr_inv_O.mul hlog_O
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    hδ_O.trans_tendsto (tendsto_rpow_neg_natCast (by norm_num : (0 : ℝ) < 1 / 2))
  have hδ3_O : (fun n ↦ |δ n| ^ 3) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    refine (hδ_O.norm_left.pow 3).congr' (Eventually.of_forall fun n ↦ by simp) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hΦ_err : (fun n ↦ cdf (gaussianReal 0 1) (rStar (r n) (q n)) -
      (cdf (gaussianReal 0 1) (r n) + gaussianPDFReal 0 1 (r n) * δ n -
        (r n * gaussianPDFReal 0 1 (r n) / 2) * δ n ^ 2)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hδ1 : ∀ᶠ n in atTop, |δ n| ≤ 1 := by
      simpa [Real.dist_eq] using
        hδ_tend.eventually (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)
    have hr_bd : ∀ᶠ n in atTop, |r n| ≤ |r₀| + 1 :=
      (hr.eventually (Metric.closedBall_mem_nhds r₀ zero_lt_one)).mono fun n hn ↦ by
        rw [Real.dist_eq] at hn
        linarith [abs_sub_abs_le_abs_sub (r n) r₀]
    have hb : (fun n ↦ cdf (gaussianReal 0 1) (rStar (r n) (q n)) -
        (cdf (gaussianReal 0 1) (r n) + gaussianPDFReal 0 1 (r n) * δ n -
          (r n * gaussianPDFReal 0 1 (r n) / 2) * δ n ^ 2)) =O[atTop]
        fun n : ℕ ↦ |δ n| ^ 3 := by
      rw [isBigO_iff]
      refine ⟨(|r₀| + 2) ^ 2 + 1, ?_⟩
      filter_upwards [hδ1, hr_bd] with n hδn hrn
      have ht := abs_cdf_gaussianReal_taylor_le (r := r n) hδn
      have hM : (|r n| + 1) ^ 2 + 1 ≤ (|r₀| + 2) ^ 2 + 1 := by
        have : |r n| + 1 ≤ |r₀| + 2 := by linarith
        gcongr
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs]
      have heq : cdf (gaussianReal 0 1) (rStar (r n) (q n)) -
          (cdf (gaussianReal 0 1) (r n) + gaussianPDFReal 0 1 (r n) * δ n -
            (r n * gaussianPDFReal 0 1 (r n) / 2) * δ n ^ 2) =
          cdf (gaussianReal 0 1) (r n + δ n) - cdf (gaussianReal 0 1) (r n) -
            gaussianPDFReal 0 1 (r n) * δ n + (r n * gaussianPDFReal 0 1 (r n) / 2) * δ n ^ 2 := by
        simp only [rStar_apply, δ]; ring
      rw [heq]
      exact ht.trans (by gcongr)
    exact hb.trans hδ3_O
  have hlog_sub : (fun n ↦ δ n - (r n)⁻¹ * (ε n - ε n ^ 2 / 2)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hb : (fun n ↦ Real.log (1 + ε n) - (ε n - ε n ^ 2 / 2)) =O[atTop]
        fun n ↦ |ε n| ^ 3 := by
      rw [isBigO_iff]
      refine ⟨2, hε_half.mono fun n hn ↦ ?_⟩
      simpa [Real.norm_eq_abs, abs_pow] using abs_log_one_add_sub_sub_half_sq_le hn
    refine (hr_inv_O.mul (hb.trans hε3_O)).congr' (Eventually.of_forall fun n ↦ ?_)
      (Eventually.of_forall fun n ↦ by simp)
    dsimp only
    have h1ε : 1 + ε n = q n / r n := by simp only [ε]; ring
    rw [h1ε]; simp only [δ]; ring
  have hδ2_sub : (fun n ↦ r n * δ n ^ 2 - (r n)⁻¹ * ε n ^ 2) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hlog1 : (fun n ↦ δ n - (r n)⁻¹ * ε n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
      have hb : (fun n ↦ Real.log (1 + ε n) - ε n) =O[atTop] fun n ↦ ε n ^ 2 := by
        have h1 : (fun n ↦ Real.log (1 + ε n) - (ε n - ε n ^ 2 / 2)) =O[atTop]
            fun n ↦ ε n ^ 2 := by
          rw [isBigO_iff]
          refine ⟨1, hε_half.mono fun n hn ↦ ?_⟩
          have := abs_log_one_add_sub_sub_half_sq_le hn
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul]
          calc |Real.log (1 + ε n) - (ε n - ε n ^ 2 / 2)| ≤ 2 * |ε n| ^ 3 := this
            _ = (2 * |ε n|) * |ε n| ^ 2 := by ring
            _ ≤ 1 * |ε n| ^ 2 := by gcongr; linarith
            _ = |ε n| ^ 2 := one_mul _
        refine (h1.add (isBigO_const_mul_self (-1 / 2 : ℝ) (fun n ↦ ε n ^ 2) atTop)).congr'
          (Eventually.of_forall fun n ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
      simpa [δ, ε, mul_sub, one_mul] using hr_inv_O.mul (hb.trans hε_sq_O)
    have h2 : (fun n ↦ δ n + (r n)⁻¹ * ε n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      hδ_O.add (by simpa using hr_inv_O.mul hε_O)
    refine (hr_O.mul (hlog1.mul h2)).congr' ?_ ?_
    · filter_upwards [hr_ne] with n hn
      simp only [δ, ε]; field_simp [hn]; ring
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [one_mul, ← Real.rpow_add hn0]; norm_num
  have hinv_q : (fun n ↦ ((r n)⁻¹ - (q n)⁻¹) - (r n)⁻¹ * (ε n - ε n ^ 2)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hb : (fun n ↦ (1 + ε n)⁻¹ - (1 - ε n + ε n ^ 2)) =O[atTop] fun n ↦ |ε n| ^ 3 := by
      rw [isBigO_iff]
      refine ⟨2, hε_half.mono fun n hn ↦ ?_⟩
      simpa [Real.norm_eq_abs, abs_pow] using abs_inv_one_add_sub_one_sub_le hn
    refine (hr_inv_O.mul (hb.trans hε3_O)).neg_left.congr' ?_ (Eventually.of_forall fun n ↦ by simp)
    filter_upwards [hr_ne] with n hn
    have h1ε : 1 + ε n = q n / r n := by simp only [ε]; ring
    rw [h1ε, inv_div]; field_simp [hn]; ring
  have hlin_comb : (fun n ↦ gaussianPDFReal 0 1 (r n) * (δ n - r n / 2 * δ n ^ 2 -
      ((r n)⁻¹ - (q n)⁻¹))) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hφ_O : (fun n ↦ gaussianPDFReal 0 1 (r n)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
      rw [isBigO_iff]
      refine ⟨1, Eventually.of_forall fun n ↦ ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), Real.norm_eq_abs,
        abs_one, mul_one]
      exact gaussianPDFReal_zero_one_le_one (r n)
    have hdiff : (fun n ↦ δ n - r n / 2 * δ n ^ 2 - ((r n)⁻¹ - (q n)⁻¹)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have heq : ∀ n, δ n - r n / 2 * δ n ^ 2 - ((r n)⁻¹ - (q n)⁻¹) =
          (δ n - (r n)⁻¹ * (ε n - ε n ^ 2 / 2)) -
          (1 / 2) * (r n * δ n ^ 2 - (r n)⁻¹ * ε n ^ 2) -
          (((r n)⁻¹ - (q n)⁻¹) - (r n)⁻¹ * (ε n - ε n ^ 2)) := fun n ↦ by ring
      simp_rw [heq]
      exact (hlog_sub.sub (hδ2_sub.const_mul_left (1 / 2))).sub hinv_q
    simpa only [one_mul] using hφ_O.mul hdiff
  refine (hΦ_err.add hlin_comb).congr' (Eventually.of_forall fun n ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  simp only [lugannaniRiceCDF_apply]; ring

/-- Fixed-$r$ specialization of `tendsto_cdf_rStar_sub_lugannaniRice_isBigO_of_tendsto` for
$q_n = r(1 + a_1 r n^{-1/2} + n^{-1} R_n)$ with $r \neq 0$ and $R_n = O(1)$. -/
theorem tendsto_cdf_rStar_sub_lugannaniRice_isBigO {r a₁ : ℝ} (hr : r ≠ 0) {R : ℕ → ℝ}
    (hR : R =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) :
    let q : ℕ → ℝ := fun n ↦
      r * (1 + a₁ * r * (n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ)⁻¹ * R n)
    (fun n ↦ cdf (gaussianReal 0 1) (rStar r (q n)) - lugannaniRiceCDF r (q n)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  intro q
  have hq : (fun n ↦ q n - r) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (fun n : ℕ ↦ a₁ * r ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) := isBigO_const_mul_self _ _ _
    have hinv : (fun n : ℕ ↦ (n : ℝ)⁻¹) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine (isBigO_rpow_le (-1 : ℝ) (-(1 / 2 : ℝ)) (by norm_num)).congr' ?_
        (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ge_atTop 1] with n _
      exact Real.rpow_neg_one (n : ℝ)
    have h2 : (fun n : ℕ ↦ r * ((n : ℝ)⁻¹ * R n)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      simpa only [mul_one] using (hinv.mul hR).const_mul_left r
    refine (h1.add h2).congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp only [q]; ring
  exact tendsto_cdf_rStar_sub_lugannaniRice_isBigO_of_tendsto tendsto_const_nhds hr hq

/-! ### 3. Third-Order Normalizing-Constant Cancellation and Sharpness -/

/-- **Normalizing-constant cancellation**: if $f_n(r) = c_n \sqrt{2\pi}\,\phi(r)
(1 + B/n + E_n(r))$ with $c_n\sqrt{2\pi} = 1 - B/n + O(n^{-3/2})$ and $E_n(r) = O(n^{-3/2})$,
then the $O(n^{-1})$ terms cancel and $f_n(r) - \phi(r) = O(n^{-3/2})$. -/
theorem renormalize_density_cancels_const {f : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {E : ℕ → ℝ → ℝ}
    {B r : ℝ} (h_eq : ∀ᶠ n in atTop,
      f n r = c n * √(2 * π) * gaussianPDFReal 0 1 r * (1 + B / (n : ℝ) + E n r))
    (h_c : (fun n : ℕ ↦ c n * √(2 * π) - (1 - B / (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)))
    (h_E : (fun n : ℕ ↦ E n r) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) :
    (fun n : ℕ ↦ f n r - gaussianPDFReal 0 1 r) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hB_tend : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul B
  have hE_tend : Tendsto (fun n : ℕ ↦ E n r) atTop (𝓝 0) :=
    h_E.trans_tendsto (tendsto_rpow_neg_natCast (by norm_num : (0 : ℝ) < 3 / 2))
  have hfac1 : (fun n : ℕ ↦ 1 - B / (n : ℝ)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hB_tend).isBigO_one ℝ
  have hfac2 : (fun n : ℕ ↦ 1 + B / (n : ℝ) + E n r) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).add hB_tend).add hE_tend).isBigO_one ℝ
  have hsq_inv : (fun n : ℕ ↦ -(B ^ 2 / (n : ℝ) ^ 2)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    refine (isBigO_inv_sq_rpow_neg_three_halves.const_mul_left (-(B ^ 2))).congr'
      (Eventually.of_forall fun n ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hrel : (fun n : ℕ ↦ c n * √(2 * π) * (1 + B / (n : ℝ) + E n r) - 1) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h1 : (fun n : ℕ ↦ (1 - B / (n : ℝ)) * E n r) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by simpa only [one_mul] using hfac1.mul h_E
    have h2 :
        (fun n : ℕ ↦ (c n * √(2 * π) - (1 - B / (n : ℝ))) * (1 + B / (n : ℝ) + E n r)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by simpa only [mul_one] using h_c.mul hfac2
    refine ((hsq_inv.add h1).add h2).congr' (Eventually.of_forall fun n ↦ by ring)
      (Eventually.of_forall fun _ ↦ rfl)
  refine (hrel.const_mul_left (gaussianPDFReal 0 1 r)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [h_eq] with n hfn
  rw [hfn]; ring

private lemma integrable_gaussianPDFReal_zero_one_mul_linear (k : ℝ) :
    Integrable (fun r : ℝ ↦ gaussianPDFReal 0 1 r * (k * r)) := by
  have h1 : Integrable (fun r : ℝ ↦ gaussianPDFReal 0 1 r * r) := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) (v := 1) one_ne_zero (g := fun r : ℝ ↦ r)).mp
        (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1)
  have heq : (fun r : ℝ ↦ gaussianPDFReal 0 1 r * (k * r)) =
      fun r : ℝ ↦ k * (gaussianPDFReal 0 1 r * r) := by ext r; ring
  rw [heq]; exact h1.const_mul k

/-- **Full-line vanishing of linear perturbations against $\phi$**:
$\int_{-\infty}^{\infty} \phi(r)\,(k r)\,dr = 0$, so adding a linear term $k r / n$ does not
alter the normalizing constant $c_n$. -/
theorem integral_gaussianPDFReal_mul_linear_eq_zero (k : ℝ) :
    ∫ r : ℝ, gaussianPDFReal 0 1 r * (k * r) = 0 := by
  have h_id : ∫ r : ℝ, gaussianPDFReal 0 1 r * r = 0 := by
    have h := (integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero
      (f := fun r : ℝ ↦ r)).symm
    simpa [smul_eq_mul] using h.trans (integral_id_gaussianReal (μ := 0) (v := 1))
  have heq : (fun r : ℝ ↦ gaussianPDFReal 0 1 r * (k * r)) =
      fun r : ℝ ↦ k * (gaussianPDFReal 0 1 r * r) := by ext r; ring
  rw [heq, integral_const_mul, h_id, mul_zero]

/-- **Half-line integral of linear perturbations against $\phi$**:
$\int_{-\infty}^{x} \phi(r)\,(k r)\,dr = -k\,\phi(x)$. -/
theorem integral_Iic_gaussianPDFReal_mul_linear (k x : ℝ) :
    ∫ r in Set.Iic x, gaussianPDFReal 0 1 r * (k * r) = -k * gaussianPDFReal 0 1 x := by
  have hderiv : ∀ t ∈ Set.Iic x, HasDerivAt (fun r : ℝ ↦ -k * gaussianPDFReal 0 1 r)
      (gaussianPDFReal 0 1 t * (k * t)) t := fun t _ ↦ by
    have hd : HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
      simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
    convert hd.const_mul (-k) using 1; ring
  have hlim : Tendsto (fun r : ℝ ↦ -k * gaussianPDFReal 0 1 r) atBot (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ ↦ r ^ 2 / 2) atBot atTop := by
      have habs : Tendsto (abs : ℝ → ℝ) atBot atTop := tendsto_abs_atBot_atTop
      have h2 : Tendsto (fun r : ℝ ↦ r ^ 2) atBot atTop := by
        simpa [Function.comp_def, sq_abs] using (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp habs
      exact Tendsto.atTop_div_const zero_lt_two h2
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-(r ^ 2 / 2))) atBot (𝓝 0) := by
      have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
      simp only [pow_zero, one_mul] at h0
      exact h0.comp hsq
    have hpdf : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
      have heq : gaussianPDFReal 0 1 = fun r : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-(r ^ 2 / 2)) := by
        ext r; exact TauCeti.Probability.gaussianPDFReal_zero_one r
      rw [heq]; simpa using hexp.const_mul (√(2 * π))⁻¹
    simpa using hpdf.const_mul (-k)
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    (integrable_gaussianPDFReal_zero_one_mul_linear k).integrableOn hlim
  simpa using hftc

/-- **Sharpness of constant $B$ in normalizing-constant cancellation**: for every $k \neq 0$ and
$x \in \mathbb{R}$, $\int_{-\infty}^{x} \phi(r)\,(k r)\,dr \neq 0$, demonstrating that $O(n^{-1})$
terms cancel in the tail integral only when the $O(n^{-1})$ density factor is constant in $r$. -/
theorem integral_Iic_gaussianPDFReal_mul_linear_ne_zero {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    ∫ r in Set.Iic x, gaussianPDFReal 0 1 r * (k * r) ≠ 0 := by
  rw [integral_Iic_gaussianPDFReal_mul_linear]
  exact mul_ne_zero (neg_ne_zero.mpr hk) (gaussianPDFReal_pos 0 (1 : ℝ≥0) x one_ne_zero).ne'

end ProbabilityTheory

end
