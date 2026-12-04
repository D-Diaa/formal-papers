module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Asymptotics.LaplaceMethod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Generalized Laplace Approximations and Stirling Gamma-Integral Asymptotics

This module establishes asymptotic limits and uniform lower bounds for Laplace-type integrals:
1. Classical interior Laplace approximation on a compact interval $[a, b]$ for a $C^2$ phase $g$
   attaining its strict global maximum at $x^* \in (a, b)$ with $g''(x^*) < 0$.
2. Uniform variable-mode $k_0$-th order generalized Laplace lower bound on a convex domain
   $I \subseteq \mathbb{R}$ when scaled lower-order derivatives vanish, the rescaled $k_0$-th
   derivative is uniformly bounded near $x^*_n$, and the rescaled domain measure stays bounded
   away from zero.
3. Exact Gamma-function evaluation of $\int_0^\infty \mathrm{e}^{-c x^p}\,\mathrm{d}x$ for
   $p, c > 0$.
4. Gaussian-scaling asymptotics for
   $\sqrt{n}\int_{\mathbb{R}} \mathrm{e}^{-x - n x^2}\,\mathrm{d}x$.
5. Stirling-type asymptotics for Gamma-Laplace integrals
   $\alpha_n^{-\alpha_n - 1/2}\beta_n^{\alpha_n + 1}\mathrm{e}^{\alpha_n}
   \int_0^\infty x^{\alpha_n}\mathrm{e}^{-\beta_n x}\,\mathrm{d}x$ as $\alpha_n \to +\infty$.

## Main declarations

- `Asymptotics.laplace_approximation_tendsto`: classical interior Laplace limit on $[a, b]$.
- `Asymptotics.generalized_laplace_lower_bound`: uniform $k_0$-th order lower bound for
  variable-mode Laplace integrals.
- `Asymptotics.integral_Ioi_exp_neg_mul_rpow`: Gamma evaluation of
  $\int_0^\infty \mathrm{e}^{-c x^p}\,\mathrm{d}x$.
- `Asymptotics.tendsto_sqrt_mul_integral_exp_sub_mul_sq`: asymptotic limit of
  $\sqrt{n}\int_{\mathbb{R}} \mathrm{e}^{-x - n x^2}\,\mathrm{d}x$.
- `Asymptotics.tendsto_gamma_stirling_integral`: Stirling limit for Gamma-Laplace integrals.
-/

public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Asymptotics

/-! ### 1. Classical Interior Laplace Approximation -/

/-- **Classical Laplace Approximation on a Compact Interval.**
Let $a < x^* < b$ and let $g : \mathbb{R} \to \mathbb{R}$ be $C^2$ on $[a, b]$ with strict global
maximum on $[a, b]$ at $x^*$ and $g''(x^*) < 0$. Then
$\left(\int_a^b \mathrm{e}^{n (g(x) - g(x^*))}\,\mathrm{d}x\right)
\sqrt{n (-g''(x^*))} \to \sqrt{2\pi}$ as $n \to \infty$. -/
theorem laplace_approximation_tendsto {a b x_star : ℝ} {g : ℝ → ℝ}
    (_hab : a < b) (hg : ContDiffOn ℝ 2 g (Set.Icc a b))
    (hx_star : x_star ∈ Set.Ioo a b)
    (hmax : ∀ x ∈ Set.Icc a b, x ≠ x_star → g x < g x_star)
    (hd2 : iteratedDeriv 2 g x_star < 0) :
    Tendsto
      (fun n : ℕ ↦
        (∫ x in a..b, Real.exp ((n : ℝ) * (g x - g x_star))) *
          Real.sqrt ((n : ℝ) * (-iteratedDeriv 2 g x_star)))
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  have ha : a < x_star := hx_star.1
  have hb : x_star < b := hx_star.2
  have hcurv_pos : 0 < -iteratedDeriv 2 g x_star := neg_pos.mpr hd2
  have hlocal_max : IsLocalMax g x_star := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [Ioo_mem_nhds ha hb] with x hx
    rcases eq_or_ne x x_star with rfl | hne
    · exact le_rfl
    · exact (hmax x (Ioo_subset_Icc_self hx) hne).le
  have hd1_neg : deriv (-g) x_star = 0 := by
    rw [deriv.neg, hlocal_max.deriv_eq_zero, neg_zero]
  have hd2_neg : iteratedDeriv 2 (-g) x_star = -iteratedDeriv 2 g x_star := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    have h1 : deriv (-g) = fun x ↦ -deriv g x := funext fun x ↦ deriv.neg
    have h2 : deriv (fun x ↦ -deriv g x) = fun x ↦ -deriv (deriv g) x :=
      funext fun x ↦ deriv.neg
    rw [h1, h2, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hlim_real := tendsto_laplace_interior_min_of_contDiffAt ha hb hg.continuousOn.neg
    (fun x hx hne ↦ neg_lt_neg (hmax x hx hne))
    (hg.contDiffAt (Icc_mem_nhds ha hb)).neg hd1_neg
    (hd2_neg ▸ hcurv_pos) (intervalIntegrable_const (c := (1 : ℝ))) continuousAt_const
  simp only [smul_eq_mul, mul_one, hd2_neg] at hlim_real
  have hlim_nat := (hlim_real.comp tendsto_natCast_atTop_atTop).mul_const
    (Real.sqrt (-iteratedDeriv 2 g x_star))
  have hlim_val :
      Real.sqrt (2 * Real.pi / -iteratedDeriv 2 g x_star) *
        Real.sqrt (-iteratedDeriv 2 g x_star) = Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul (div_nonneg (by positivity) hcurv_pos.le),
      div_mul_cancel₀ _ hcurv_pos.ne']
  rw [hlim_val] at hlim_nat
  refine hlim_nat.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, Pi.neg_apply]
  have hexp_int :
      Real.exp ((n : ℝ) * (-g x_star)) * ∫ x in a..b, Real.exp (-(n : ℝ) * (-g x)) =
        ∫ x in a..b, Real.exp ((n : ℝ) * (g x - g x_star)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * (-g x_star)) *
        (∫ x in a..b, Real.exp (-(n : ℝ) * (-g x))) * Real.sqrt (-iteratedDeriv 2 g x_star)
      = (Real.exp ((n : ℝ) * (-g x_star)) * ∫ x in a..b, Real.exp (-(n : ℝ) * (-g x))) *
          (Real.sqrt (n : ℝ) * Real.sqrt (-iteratedDeriv 2 g x_star)) := by ring
    _ = (∫ x in a..b, Real.exp ((n : ℝ) * (g x - g x_star))) *
          Real.sqrt ((n : ℝ) * (-iteratedDeriv 2 g x_star)) := by
        rw [hexp_int, ← Real.sqrt_mul (Nat.cast_nonneg n)]

/-! ### 2. Generalized Variable-Mode Laplace Lower Bound -/

private lemma iteratedDerivWithin_eqOn_of_subset {f : ℝ → ℝ} {s t : Set ℝ} {k : ℕ}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hst : s ⊆ t)
    (hf : ContDiffOn ℝ k f t) {i : ℕ} (hik : i ≤ k) :
    Set.EqOn (iteratedDerivWithin i f s) (iteratedDerivWithin i f t) s := by
  induction i with
  | zero =>
    intro x _
    simp [iteratedDerivWithin_zero]
  | succ i ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hih := ih (Nat.le_of_succ_le hik)
    have hlt : (i : WithTop ℕ∞) < (k : WithTop ℕ∞) := by
      exact_mod_cast Nat.lt_of_succ_le hik
    rw [derivWithin_congr hih (hih hx)]
    exact derivWithin_subset hst (hs x hx)
      (hf.differentiableOn_iteratedDerivWithin hlt ht x (hst hx))

private lemma rpow_scale_pow {d : ℝ} (hd : 0 < d) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (i : ℕ) :
    (d ^ (-(1 : ℝ) / (k₀ : ℝ))) ^ i = d ^ (-(i : ℝ) / (k₀ : ℝ)) := by
  have hk₀_ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
  congr 1
  field_simp [hk₀_ne]

private lemma rpow_scale_pow_self {d : ℝ} (hd : 0 < d) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    (d ^ (-(1 : ℝ) / (k₀ : ℝ))) ^ k₀ = d⁻¹ := by
  have hk₀_ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rpow_scale_pow hd hk₀ k₀, ← Real.rpow_neg_one]
  congr 1
  field_simp [hk₀_ne]

private lemma setIntegral_affine_scale {I : Set ℝ} (hI : MeasurableSet I)
    (x₀ s : ℝ) (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ x in I, f x) * s⁻¹ = ∫ y in {y : ℝ | x₀ + y * s ∈ I}, f (x₀ + y * s) := by
  let J : Set ℝ := {y : ℝ | x₀ + y * s ∈ I}
  have hJ : MeasurableSet J := hI.preimage (by fun_prop)
  rw [← integral_indicator hI, ← integral_indicator hJ,
    ← integral_add_left_eq_self (I.indicator f) x₀]
  have hcomp := Measure.integral_comp_mul_right (fun u ↦ I.indicator f (x₀ + u)) s
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hs), mul_comm] at hcomp
  rw [← hcomp]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : x₀ + y * s ∈ I <;> simp [J, hy]

private lemma taylor_diff_lower_bound {k₀ : ℕ} {I : Set ℝ} {g : ℝ → ℝ} {x₀ δ y : ℝ}
    (hI_conv : Convex ℝ I) (hI_uniq : UniqueDiffOn ℝ I)
    (hk₀ : 1 ≤ k₀) (hk₀_even : Even k₀) (hg : ContDiffOn ℝ k₀ g I)
    (hx₀ : x₀ ∈ I) (hdk₀ : iteratedDerivWithin k₀ g I x₀ < 0) (hδ : 0 < δ)
    (hy_ioo : y ∈ Set.Ioo (-δ) δ)
    (hyI : x₀ + y * (-iteratedDerivWithin k₀ g I x₀) ^ (-(1 : ℝ) / (k₀ : ℝ)) ∈ I)
    (hlow_bnd : ∀ i, 1 ≤ i → i < k₀ →
      |iteratedDerivWithin i g I x₀ *
        (-iteratedDerivWithin k₀ g I x₀) ^ (-(i : ℝ) / (k₀ : ℝ))| ≤ 1)
    (hcurv_bnd : ∀ z ∈ Set.Ioo (-δ) δ,
      x₀ + z * (-iteratedDerivWithin k₀ g I x₀) ^ (-(1 : ℝ) / (k₀ : ℝ)) ∈ I →
        iteratedDerivWithin k₀ g I
            (x₀ + z * (-iteratedDerivWithin k₀ g I x₀) ^ (-(1 : ℝ) / (k₀ : ℝ))) /
          iteratedDerivWithin k₀ g I x₀ ≤ 3 / 2) :
    -(Real.exp δ + (3 / 2) * δ ^ k₀ / (k₀.factorial : ℝ)) ≤
      g (x₀ + y * (-iteratedDerivWithin k₀ g I x₀) ^ (-(1 : ℝ) / (k₀ : ℝ))) - g x₀ := by
  set d : ℝ := -iteratedDerivWithin k₀ g I x₀
  have hd : 0 < d := neg_pos.mpr hdk₀
  set s : ℝ := d ^ (-(1 : ℝ) / (k₀ : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos hd _
  have hfact_pos : (0 : ℝ) < (k₀.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k₀)
  have hexp_pos : 0 < Real.exp δ := Real.exp_pos δ
  have hrem_const_nonneg : 0 ≤ (3 / 2) * δ ^ k₀ / (k₀.factorial : ℝ) := by positivity
  rcases eq_or_ne y 0 with rfl | hy0
  · simp only [zero_mul, add_zero, sub_self]
    linarith
  · set x : ℝ := x₀ + y * s
    have hx : x₀ ≠ x := by
      intro heq
      apply hy0
      have : y * s = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hs.ne'
    have huIcc_sub : uIcc x₀ x ⊆ I := by
      rcases le_total x₀ x with hle | hle
      · rw [uIcc_of_le hle]
        exact hI_conv.ordConnected.out hx₀ hyI
      · rw [uIcc_of_ge hle]
        exact hI_conv.ordConnected.out hyI hx₀
    let m : ℕ := k₀ - 1
    have hm : m + 1 = k₀ := Nat.sub_add_cancel hk₀
    have hg_uIcc : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) g (uIcc x₀ x) := by
      have hcast : (m : WithTop ℕ∞) + 1 = (k₀ : WithTop ℕ∞) := by exact_mod_cast hm
      rw [hcast]
      exact hg.mono huIcc_sub
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hg_uIcc
    rw [hm] at hrem
    have hx'_uIcc : x' ∈ uIcc x₀ x := Ioo_subset_Icc_self hx'
    have hx'I : x' ∈ I := huIcc_sub hx'_uIcc
    have hd_eq_x' : iteratedDeriv k₀ g x' = iteratedDerivWithin k₀ g I x' := by
      have h1 := (iteratedDerivWithin_of_isOpen (n := k₀) (f := g) isOpen_Ioo hx').symm
      have h2 := iteratedDerivWithin_eqOn_of_subset isOpen_Ioo.uniqueDiffOn
        hI_uniq (Ioo_subset_Icc_self.trans huIcc_sub) hg le_rfl hx'
      exact h1.trans h2
    let y' : ℝ := (x' - x₀) / s
    have hy'_eq : x₀ + y' * s = x' := by
      dsimp only [y']
      rw [div_mul_cancel₀ _ hs.ne', add_sub_cancel]
    have hy'_ioo : y' ∈ Set.Ioo (-δ) δ := by
      have hx'_mem : x' ∈ Ioo (min x₀ x) (max x₀ x) := hx'
      rw [mem_Ioo] at hx'_mem hy_ioo ⊢
      rcases lt_trichotomy x₀ x with hlt | heq | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hx'_mem
        have hy'_pos : 0 < y' := div_pos (sub_pos.mpr hx'_mem.1) hs
        have hy'_lt : y' < y := by
          rw [div_lt_iff₀ hs]
          linarith [hx'_mem.2]
        exact ⟨by linarith [hy_ioo.1], by linarith [hy_ioo.2]⟩
      · exact absurd heq hx
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hx'_mem
        have hy'_neg : y' < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hx'_mem.2) hs
        have hy_lt : y < y' := by
          rw [lt_div_iff₀ hs]
          linarith [hx'_mem.1]
        exact ⟨by linarith [hy_ioo.1], by linarith [hy_ioo.2]⟩
    have hq : iteratedDerivWithin k₀ g I x' / (-d) ≤ 3 / 2 := by
      have hcurv_y' := hcurv_bnd y' hy'_ioo (hy'_eq.symm ▸ hx'I)
      simpa [d, s, hy'_eq] using hcurv_y'
    have hy_pow_nonneg : 0 ≤ y ^ k₀ := hk₀_even.pow_nonneg y
    have hy_abs_le : |y| ≤ δ := (abs_lt.mpr hy_ioo).le
    have hy_pow_le : y ^ k₀ ≤ δ ^ k₀ := by
      rw [← hk₀_even.pow_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) hy_abs_le k₀
    have hrem_lb : -((3 / 2) * δ ^ k₀ / (k₀.factorial : ℝ)) ≤
        g x - taylorWithinEval g m (uIcc x₀ x) x₀ x := by
      rw [hrem, hd_eq_x']
      have hprod : iteratedDerivWithin k₀ g I x' * (x - x₀) ^ k₀ =
          (iteratedDerivWithin k₀ g I x' / (-d)) * (-y ^ k₀) := by
        have hx_sub : x - x₀ = y * s := by dsimp [x]; ring
        rw [hx_sub, mul_pow, rpow_scale_pow_self hd hk₀]
        field_simp [hd.ne']
      rw [hprod]
      have hmul : (3 / 2) * (-y ^ k₀) ≤ (iteratedDerivWithin k₀ g I x' / (-d)) * (-y ^ k₀) :=
        mul_le_mul_of_nonpos_right hq (by linarith)
      have hdiv : (3 / 2) * (-y ^ k₀) / (k₀.factorial : ℝ) ≤
          (iteratedDerivWithin k₀ g I x' / (-d)) * (-y ^ k₀) / (k₀.factorial : ℝ) :=
        div_le_div_of_nonneg_right hmul hfact_pos.le
      have hdelta : (3 / 2) * y ^ k₀ / (k₀.factorial : ℝ) ≤
          (3 / 2) * δ ^ k₀ / (k₀.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hy_pow_le (by norm_num : (0 : ℝ) ≤ 3 / 2)) hfact_pos.le
      have hneg_div : (3 / 2) * (-y ^ k₀) / (k₀.factorial : ℝ) =
          -((3 / 2) * y ^ k₀ / (k₀.factorial : ℝ)) := by ring
      linarith
    have huIcc_uniq : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_uIcc hx
    have htaylor_expand : taylorWithinEval g m (uIcc x₀ x) x₀ x =
        g x₀ + ∑ j ∈ Finset.range m,
          (((j + 1).factorial : ℝ)⁻¹ * y ^ (j + 1)) *
            (iteratedDerivWithin (j + 1) g I x₀ * d ^ (-((j + 1 : ℕ) : ℝ) / (k₀ : ℝ))) := by
      rw [taylor_within_apply, ← hm, Finset.sum_range_succ']
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
        smul_eq_mul, iteratedDerivWithin_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j + 1 < k₀ := by
        rw [Finset.mem_range] at hj
        omega
      have hx_sub : x - x₀ = y * s := by dsimp [x]; ring
      have hd_eq : iteratedDerivWithin (j + 1) g (uIcc x₀ x) x₀ =
          iteratedDerivWithin (j + 1) g I x₀ :=
        iteratedDerivWithin_eqOn_of_subset huIcc_uniq hI_uniq huIcc_sub hg hj_lt.le
          left_mem_uIcc
      rw [hd_eq, hx_sub, mul_pow, rpow_scale_pow hd hk₀ (j + 1), hm]
      ring
    have hpoly_lb : -Real.exp δ ≤ taylorWithinEval g m (uIcc x₀ x) x₀ x - g x₀ := by
      rw [htaylor_expand, add_sub_cancel_left]
      have hterm_lb : ∀ j ∈ Finset.range m,
          -(δ ^ (j + 1) / ((j + 1).factorial : ℝ)) ≤
            (((j + 1).factorial : ℝ)⁻¹ * y ^ (j + 1)) *
              (iteratedDerivWithin (j + 1) g I x₀ * d ^ (-((j + 1 : ℕ) : ℝ) / (k₀ : ℝ))) := by
        intro j hj
        have hj_lt : j + 1 < k₀ := by
          rw [Finset.mem_range] at hj
          omega
        have hcoef := hlow_bnd (j + 1) (by omega) hj_lt
        have habs_term :
            |(((j + 1).factorial : ℝ)⁻¹ * y ^ (j + 1)) *
              (iteratedDerivWithin (j + 1) g I x₀ * d ^ (-((j + 1 : ℕ) : ℝ) / (k₀ : ℝ)))| ≤
              δ ^ (j + 1) / ((j + 1).factorial : ℝ) := by
          rw [abs_mul, abs_mul, abs_inv, Nat.abs_cast, abs_pow]
          calc ((j + 1).factorial : ℝ)⁻¹ * |y| ^ (j + 1) *
                |iteratedDerivWithin (j + 1) g I x₀ * d ^ (-((j + 1 : ℕ) : ℝ) / (k₀ : ℝ))|
              ≤ ((j + 1).factorial : ℝ)⁻¹ * δ ^ (j + 1) * 1 := by
                gcongr
            _ = δ ^ (j + 1) / ((j + 1).factorial : ℝ) := by ring
        linarith [(abs_le.mp habs_term).1]
      have hsum_le : ∑ j ∈ Finset.range m, δ ^ (j + 1) / ((j + 1).factorial : ℝ) ≤ Real.exp δ := by
        have hsum_full := Real.sum_le_exp_of_nonneg hδ.le k₀
        rw [← hm, Finset.sum_range_succ'] at hsum_full
        have h0_nonneg : 0 ≤ δ ^ 0 / (Nat.factorial 0 : ℝ) := by positivity
        linarith
      have hneg_sum : -∑ j ∈ Finset.range m, δ ^ (j + 1) / ((j + 1).factorial : ℝ) ≤
          ∑ j ∈ Finset.range m,
            (((j + 1).factorial : ℝ)⁻¹ * y ^ (j + 1)) *
              (iteratedDerivWithin (j + 1) g I x₀ * d ^ (-((j + 1 : ℕ) : ℝ) / (k₀ : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum hterm_lb
      linarith
    linarith

/-- **Generalized Variable-Mode $k_0$-th Order Laplace Lower Bound.**
Let $I \subseteq \mathbb{R}$ be a measurable convex set with unique derivatives, and let $k_0 \ge 1$
be even. Suppose $g_n \in C^{k_0}(I)$ attains its global maximum on $I$ at $x^*_n \in I$ with
$g_n^{(k_0)}(x^*_n) < 0$, the scaled lower-order derivatives at $x^*_n$ vanish as $n \to \infty$,
the $k_0$-th derivative ratio is uniformly bounded by $3/2$ on a rescaled $\delta$-neighborhood,
and the rescaled domain measure in $(-\delta, \delta)$ stays bounded below by $m_0 > 0$. Then
there exist $C_1 > 0$ and $N \in \mathbb{N}$ such that for all $n \ge N$,
$C_1 \le \left(\int_I \mathrm{e}^{g_n(x) - g_n(x^*_n)}\,\mathrm{d}x\right)
(-g_n^{(k_0)}(x^*_n))^{1 / k_0}$. -/
theorem generalized_laplace_lower_bound {k₀ : ℕ} {I : Set ℝ} {g : ℕ → ℝ → ℝ}
    {x_star : ℕ → ℝ} {δ : ℝ}
    (hI_meas : MeasurableSet I) (hI_conv : Convex ℝ I) (hI_uniq : UniqueDiffOn ℝ I)
    (hk₀ : 1 ≤ k₀) (hk₀_even : Even k₀)
    (hg_smooth : ∀ n : ℕ, ContDiffOn ℝ k₀ (g n) I)
    (hint : ∀ n : ℕ, IntegrableOn (fun x ↦ Real.exp (g n x - g n (x_star n))) I)
    (hx_star : ∀ n : ℕ, x_star n ∈ I)
    (_hmax : ∀ n : ℕ, ∀ x ∈ I, g n x ≤ g n (x_star n))
    (hdk₀ : ∀ n : ℕ, iteratedDerivWithin k₀ (g n) I (x_star n) < 0)
    (hvanish : ∀ i, 1 ≤ i → i < k₀ →
      Tendsto
        (fun n ↦
          iteratedDerivWithin i (g n) I (x_star n) *
            (-iteratedDerivWithin k₀ (g n) I (x_star n)) ^ (-(i : ℝ) / (k₀ : ℝ)))
        atTop (𝓝 0))
    (hδ : 0 < δ)
    (hcurv : ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ y ∈ Set.Ioo (-δ) δ,
      x_star n + y * (-iteratedDerivWithin k₀ (g n) I (x_star n)) ^ (-(1 : ℝ) / (k₀ : ℝ)) ∈ I →
        iteratedDerivWithin k₀ (g n) I
            (x_star n +
              y * (-iteratedDerivWithin k₀ (g n) I (x_star n)) ^ (-(1 : ℝ) / (k₀ : ℝ))) /
          iteratedDerivWithin k₀ (g n) I (x_star n) ≤ 3 / 2)
    (hmeas : ∃ m₀ > 0, ∃ N₂ : ℕ, ∀ n ≥ N₂,
      ENNReal.ofReal m₀ ≤ volume ({y ∈ Set.Ioo (-δ) δ |
        x_star n +
          y * (-iteratedDerivWithin k₀ (g n) I (x_star n)) ^ (-(1 : ℝ) / (k₀ : ℝ)) ∈ I})) :
    ∃ C₁ > 0, ∃ N : ℕ, ∀ n ≥ N,
      C₁ ≤ (∫ x in I, Real.exp (g n x - g n (x_star n))) *
        (-iteratedDerivWithin k₀ (g n) I (x_star n)) ^ ((1 : ℝ) / (k₀ : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := hcurv
  obtain ⟨m₀, hm₀, N₂, hN₂⟩ := hmeas
  have hvanish_all : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i, 1 ≤ i → i < k₀ →
      |iteratedDerivWithin i (g n) I (x_star n) *
        (-iteratedDerivWithin k₀ (g n) I (x_star n)) ^ (-(i : ℝ) / (k₀ : ℝ))| ≤ 1 := by
    have hev : ∀ᶠ n in atTop, ∀ i ∈ Finset.Ico 1 k₀,
        |iteratedDerivWithin i (g n) I (x_star n) *
          (-iteratedDerivWithin k₀ (g n) I (x_star n)) ^ (-(i : ℝ) / (k₀ : ℝ))| ≤ 1 := by
      rw [eventually_all_finset]
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hlim := (hvanish i hi.1 hi.2).norm
      rw [norm_zero] at hlim
      exact (hlim.eventually (ge_mem_nhds zero_lt_one)).mono fun n hn ↦ by
        simpa [Real.norm_eq_abs] using hn
    rw [eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    exact ⟨N₀, fun n hn i hi1 hik₀ ↦ hN₀ n hn i (Finset.mem_Ico.mpr ⟨hi1, hik₀⟩)⟩
  obtain ⟨N₀, hN₀⟩ := hvanish_all
  let M : ℝ := Real.exp δ + (3 / 2) * δ ^ k₀ / (k₀.factorial : ℝ)
  refine ⟨m₀ * Real.exp (-M), mul_pos hm₀ (Real.exp_pos (-M)), max (max N₀ N₁) N₂, fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  set d : ℝ := -iteratedDerivWithin k₀ (g n) I (x_star n)
  have hd : 0 < d := neg_pos.mpr (hdk₀ n)
  set s : ℝ := d ^ (-(1 : ℝ) / (k₀ : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos hd _
  have hs_inv : s⁻¹ = d ^ ((1 : ℝ) / (k₀ : ℝ)) := by
    dsimp only [s]
    rw [← Real.rpow_neg hd.le]
    congr 1
    ring
  rw [← hs_inv, setIntegral_affine_scale hI_meas (x_star n) s hs]
  let J : Set ℝ := {y : ℝ | x_star n + y * s ∈ I}
  let S : Set ℝ := {y ∈ Set.Ioo (-δ) δ | x_star n + y * s ∈ I}
  have hJ_meas : MeasurableSet J := hI_meas.preimage (by fun_prop)
  have hS_eq : S = Set.Ioo (-δ) δ ∩ J := by
    ext y
    simp [S, J]
  have hS_meas : MeasurableSet S := hS_eq ▸ measurableSet_Ioo.inter hJ_meas
  have hSJ : S ⊆ J := fun _ hy ↦ hy.2
  have hS_sub_Ioo : S ⊆ Set.Ioo (-δ) δ := fun _ hy ↦ hy.1
  have hS_vol_lt_top : volume S < ⊤ := by
    refine lt_of_le_of_lt (measure_mono hS_sub_Ioo) ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hint_J : IntegrableOn (fun y ↦ Real.exp (g n (x_star n + y * s) - g n (x_star n))) J := by
    have hind : Integrable (I.indicator (fun x ↦ Real.exp (g n x - g n (x_star n)))) volume :=
      (integrable_indicator_iff hI_meas).mpr (hint n)
    have hshift := hind.comp_add_left (x_star n)
    have hcomp := hshift.comp_mul_right' hs.ne'
    rw [← integrable_indicator_iff hJ_meas]
    refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : x_star n + y * s ∈ I <;> simp [J, hy]
  have hpt : ∀ y ∈ S, Real.exp (-M) ≤ Real.exp (g n (x_star n + y * s) - g n (x_star n)) := by
    intro y hy
    exact Real.exp_le_exp.mpr
      (taylor_diff_lower_bound hI_conv hI_uniq hk₀ hk₀_even (hg_smooth n) (hx_star n)
        (hdk₀ n) hδ hy.1 hy.2 (hN₀ n hn0) (hN₁ n hn1))
  have hm₀_le : m₀ ≤ volume.real S := by
    have hvol := hN₂ n hn2
    change ENNReal.ofReal m₀ ≤ volume S at hvol
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hS_vol_lt_top.ne).mp hvol
  calc m₀ * Real.exp (-M)
      ≤ volume.real S * Real.exp (-M) := mul_le_mul_of_nonneg_right hm₀_le (Real.exp_pos (-M)).le
    _ = ∫ _ in S, Real.exp (-M) := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in S, Real.exp (g n (x_star n + y * s) - g n (x_star n)) :=
        setIntegral_mono_on (integrableOn_const (hs := hS_vol_lt_top.ne))
          (hint_J.mono_set hSJ) hS_meas hpt
    _ ≤ ∫ y in J, Real.exp (g n (x_star n + y * s) - g n (x_star n)) :=
        setIntegral_mono_set hint_J (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (Eventually.of_forall hSJ)

/-! ### 3. Exponential Power Gamma Integral and Gaussian / Stirling Limits -/

/-- **Gamma-Function Evaluation of Exponential Power Integrals.**
For $p > 0$ and $c > 0$,
$\int_0^\infty \mathrm{e}^{-c x^p}\,\mathrm{d}x = c^{-1/p} \Gamma(1/p + 1)$. -/
theorem integral_Ioi_exp_neg_mul_rpow {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ p) =
      c ^ (-(1 : ℝ) / p) * Real.Gamma (1 / p + 1) := by
  rw [integral_exp_neg_mul_rpow hp hc, neg_div]

/-- **Shifted Quadratic Gaussian Scaling Limit.**
As $n \to \infty$,
$\sqrt{n}\int_{\mathbb{R}} \mathrm{e}^{-x - n x^2}\,\mathrm{d}x \to \sqrt{\pi}$. -/
theorem tendsto_sqrt_mul_integral_exp_sub_mul_sq :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * ∫ x : ℝ, Real.exp (-x - (n : ℝ) * x ^ 2))
      atTop (𝓝 (Real.sqrt Real.pi)) := by
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (1 / (4 * (n : ℝ))) * Real.sqrt Real.pi)
      atTop (𝓝 (Real.sqrt Real.pi)) := by
    have hzero : Tendsto (fun n : ℕ ↦ 1 / (4 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    simpa using (Real.continuous_exp.tendsto 0 |>.comp hzero).mul_const (Real.sqrt Real.pi)
  refine hexp_lim.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : ∀ x : ℝ, Real.exp (-x - (n : ℝ) * x ^ 2) =
      Real.exp (1 / (4 * (n : ℝ))) * Real.exp (-(n : ℝ) * (x + 1 / (2 * (n : ℝ))) ^ 2) :=
    fun x ↦ by
      rw [← Real.exp_add]
      congr 1
      field_simp [hn_pos.ne']
      ring
  simp_rw [hsq, integral_const_mul]
  rw [integral_add_right_eq_self (fun u : ℝ ↦ Real.exp (-(n : ℝ) * u ^ 2)) (1 / (2 * (n : ℝ))),
    integral_gaussian (n : ℝ), Real.sqrt_div Real.pi_pos.le (n : ℝ)]
  field_simp [(Real.sqrt_pos.mpr hn_pos).ne']

private lemma stirling_nat_eq {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ (-(m : ℝ) - 1 / 2) * Real.exp (m : ℝ) * Real.Gamma ((m : ℝ) + 1) =
      Real.sqrt 2 * Stirling.stirlingSeq m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.Gamma_nat_eq_factorial, Stirling.stirlingSeq, Real.sqrt_mul zero_le_two,
    Real.sqrt_eq_rpow (m : ℝ), div_pow, ← Real.exp_nat_mul, mul_one]
  have hrpow_sub : (m : ℝ) ^ (-(m : ℝ) - 1 / 2) =
      ((m : ℝ) ^ (m : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hm_pos, ← Real.rpow_neg hm_pos.le]
    congr 1
    ring
  rw [hrpow_sub, Real.rpow_natCast]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hmpow : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m hm_pos.ne'
  have hmhalf : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  have hexp_ne : Real.exp (m : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hsqrt2, hmpow, hmhalf, hexp_ne]

private lemma tendsto_rpow_mul_exp_mul_Gamma_add_one :
    Tendsto (fun t : ℝ ↦ t ^ (-t - 1 / 2) * Real.exp t * Real.Gamma (t + 1))
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-t - 1 / 2) * Real.exp t * Real.Gamma (t + 1)
  have hf_nat : Tendsto (fun m : ℕ ↦ f (m : ℝ)) atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
    have hlim := Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2)
    rw [← Real.sqrt_mul zero_le_two] at hlim
    refine hlim.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun m hm ↦ ?_)
    exact (stirling_nat_eq hm).symm
  have hfloor : Tendsto (fun t : ℝ ↦ ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hf_floor : Tendsto (fun t : ℝ ↦ f (⌊t⌋₊ : ℝ)) atTop (𝓝 (Real.sqrt (2 * Real.pi))) :=
    hf_nat.comp hfloor
  have hlow_lim : Tendsto (fun t : ℝ ↦ Real.exp (-1 / (2 * (⌊t⌋₊ : ℝ))) * f (⌊t⌋₊ : ℝ))
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
    have hzero : Tendsto (fun t : ℝ ↦ -1 / (2 * (⌊t⌋₊ : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hfloor).const_mul_atTop (by norm_num))
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0 |>.comp hzero).mul hf_floor
  have hhigh_lim :
      Tendsto (fun t : ℝ ↦ (1 + 1 / t) * Real.exp (1 / (2 * t)) * f (⌊t⌋₊ : ℝ))
        atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + 1 / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (1 / (2 * t))) atTop (𝓝 1) := by
      have hzero : Tendsto (fun t : ℝ ↦ 1 / (2 * t)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      simpa [Function.comp_def] using Real.continuous_exp.tendsto 0 |>.comp hzero
    simpa using (h1.mul h2).mul hf_floor
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
    ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
    ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
  · set m : ℕ := ⌊t⌋₊
    have hm_ge : 1 ≤ m := Nat.le_floor (by exact_mod_cast ht : ((1 : ℕ) : ℝ) ≤ t)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hm_le : (m : ℝ) ≤ t := Nat.floor_le ht_pos.le
    have ht_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
    let θ : ℝ := t - (m : ℝ)
    have hθ_nonneg : 0 ≤ θ := sub_nonneg.mpr hm_le
    have hθ_lt : θ < 1 := by dsimp [θ]; linarith
    have hfm_nonneg : 0 ≤ f (m : ℝ) := by
      dsimp only [f]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.exp_pos _).le)
        (Real.Gamma_nonneg_of_nonneg (by positivity))
    rcases eq_or_lt_of_le hθ_nonneg with hθ0 | hθ_pos
    · have htm : t = (m : ℝ) := by dsimp [θ] at hθ0; linarith
      rw [htm]
      have hexp_le : Real.exp (-1 / (2 * (m : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      exact mul_le_of_le_one_left hfm_nonneg hexp_le
    · have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ_lt
      have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
        ht_pos (by positivity : 0 < t + 1) hθ_pos h1mθ (add_sub_cancel θ 1)
      have harg : θ * t + (1 - θ) * (t + 1) = (m : ℝ) + 1 := by dsimp [θ]; ring
      rw [harg, Real.Gamma_add_one ht_pos.ne', mul_comm t (Real.Gamma t),
        Real.mul_rpow (Real.Gamma_nonneg_of_nonneg ht_pos.le) ht_pos.le,
        ← mul_assoc, ← Real.rpow_add (Real.Gamma_pos_of_pos ht_pos),
        add_sub_cancel, Real.rpow_one] at hconv
      have hgamma_lb : Real.Gamma ((m : ℝ) + 1) * t ^ θ ≤ Real.Gamma (t + 1) := by
        have hmul := mul_le_mul_of_nonneg_right hconv (Real.rpow_pos_of_pos ht_pos θ).le
        rw [mul_assoc, ← Real.rpow_add ht_pos, sub_add_cancel 1 θ, Real.rpow_one] at hmul
        simpa [Real.Gamma_add_one ht_pos.ne', mul_comm] using hmul
      have hratio : t ^ (-t - 1 / 2) * Real.exp t * (Real.Gamma ((m : ℝ) + 1) * t ^ θ) =
          ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ * f (m : ℝ) := by
        dsimp only [f]
        have ht_eq : t = (m : ℝ) + θ := by dsimp [θ]; ring
        have hr1 : t ^ (-t - 1 / 2) * t ^ θ = t ^ (-((m : ℝ) + 1 / 2)) := by
          rw [← Real.rpow_add ht_pos]
          congr 1
          dsimp [θ]
          ring
        have hr2 : ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * (m : ℝ) ^ (-(m : ℝ) - 1 / 2) =
            t ^ (-((m : ℝ) + 1 / 2)) := by
          rw [Real.div_rpow hm_pos.le ht_pos.le,
            show -(m : ℝ) - 1 / 2 = -((m : ℝ) + 1 / 2) by ring,
            Real.rpow_neg hm_pos.le, Real.rpow_neg ht_pos.le]
          field_simp [(Real.rpow_pos_of_pos hm_pos _).ne', (Real.rpow_pos_of_pos ht_pos _).ne']
        have hexp_split : Real.exp t = Real.exp θ * Real.exp (m : ℝ) := by
          rw [ht_eq, ← Real.exp_add]
          congr 1
          ring
        calc t ^ (-t - 1 / 2) * Real.exp t * (Real.Gamma ((m : ℝ) + 1) * t ^ θ)
            = (t ^ (-t - 1 / 2) * t ^ θ) * Real.exp t * Real.Gamma ((m : ℝ) + 1) := by ring
          _ = (((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * (m : ℝ) ^ (-(m : ℝ) - 1 / 2)) *
                (Real.exp θ * Real.exp (m : ℝ)) * Real.Gamma ((m : ℝ) + 1) := by
              rw [hr1, hr2, hexp_split]
          _ = ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ *
                ((m : ℝ) ^ (-(m : ℝ) - 1 / 2) * Real.exp (m : ℝ) * Real.Gamma ((m : ℝ) + 1)) := by
              ring
      have hfactor_lb : Real.exp (-1 / (2 * (m : ℝ))) ≤
          ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ := by
        have hstep1 : t / (m : ℝ) ≤ Real.exp (θ / (m : ℝ)) := by
          have := Real.add_one_le_exp (θ / (m : ℝ))
          have hdiv : θ / (m : ℝ) + 1 = t / (m : ℝ) := by
            dsimp [θ]
            field_simp [hm_pos.ne']
            ring
          linarith
        have hstep2 : Real.exp (-θ / (m : ℝ)) ≤ (m : ℝ) / t := by
          rw [neg_div, Real.exp_neg, ← one_div, le_div_iff₀ ht_pos, one_div_mul_eq_div,
            div_le_iff₀ (Real.exp_pos _)]
          have hmul := mul_le_mul_of_nonneg_left hstep1 hm_pos.le
          rw [mul_div_cancel₀ _ hm_pos.ne', mul_comm] at hmul
          linarith
        calc Real.exp (-1 / (2 * (m : ℝ)))
            ≤ Real.exp (-θ / (2 * (m : ℝ))) := by
              rw [Real.exp_le_exp]
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = Real.exp ((-θ / (m : ℝ)) * ((m : ℝ) + 1 / 2)) * Real.exp θ := by
              rw [← Real.exp_add]
              congr 1
              field_simp [hm_pos.ne']
              ring
          _ = (Real.exp (-θ / (m : ℝ))) ^ ((m : ℝ) + 1 / 2) * Real.exp θ := by
              rw [← Real.exp_mul]
          _ ≤ ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (Real.exp_pos _).le hstep2 (by positivity))
                (Real.exp_pos θ).le
      calc Real.exp (-1 / (2 * (m : ℝ))) * f (m : ℝ)
          ≤ (((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ) * f (m : ℝ) :=
            mul_le_mul_of_nonneg_right hfactor_lb hfm_nonneg
        _ = t ^ (-t - 1 / 2) * Real.exp t * (Real.Gamma ((m : ℝ) + 1) * t ^ θ) := hratio.symm
        _ ≤ t ^ (-t - 1 / 2) * Real.exp t * Real.Gamma (t + 1) :=
            mul_le_mul_of_nonneg_left hgamma_lb
              (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos t).le)
  · set m : ℕ := ⌊t⌋₊
    have hm_ge : 1 ≤ m := Nat.le_floor (by exact_mod_cast ht : ((1 : ℕ) : ℝ) ≤ t)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hm_le : (m : ℝ) ≤ t := Nat.floor_le ht_pos.le
    have ht_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
    let θ : ℝ := t - (m : ℝ)
    have hθ_nonneg : 0 ≤ θ := sub_nonneg.mpr hm_le
    have hθ_lt : θ < 1 := by dsimp [θ]; linarith
    have hfm_nonneg : 0 ≤ f (m : ℝ) := by
      dsimp only [f]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.exp_pos _).le)
        (Real.Gamma_nonneg_of_nonneg (by positivity))
    rcases eq_or_lt_of_le hθ_nonneg with hθ0 | hθ_pos
    · have htm : t = (m : ℝ) := by dsimp [θ] at hθ0; linarith
      rw [htm]
      have h1_le : 1 ≤ (1 + 1 / (m : ℝ)) * Real.exp (1 / (2 * (m : ℝ))) := by
        have ha : 1 ≤ 1 + 1 / (m : ℝ) := le_add_of_nonneg_right (by positivity)
        have hb : 1 ≤ Real.exp (1 / (2 * (m : ℝ))) :=
          Real.one_le_exp (by positivity)
        nlinarith
      exact le_mul_of_one_le_left hfm_nonneg h1_le
    · have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ_lt
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
        hm1_pos hm2_pos h1mθ hθ_pos (sub_add_cancel 1 θ)
      have harg : (1 - θ) * ((m : ℝ) + 1) + θ * ((m : ℝ) + 2) = t + 1 := by dsimp [θ]; ring
      have hm2 : (m : ℝ) + 2 = ((m : ℝ) + 1) + 1 := by ring
      rw [harg, hm2, Real.Gamma_add_one hm1_pos.ne',
        Real.mul_rpow hm1_pos.le (Real.Gamma_nonneg_of_nonneg hm1_pos.le),
        ← mul_assoc, mul_right_comm (Real.Gamma ((m : ℝ) + 1) ^ (1 - θ)),
        ← Real.rpow_add (Real.Gamma_pos_of_pos hm1_pos),
        sub_add_cancel, Real.rpow_one, mul_comm (Real.Gamma ((m : ℝ) + 1))] at hconv
      have hratio : t ^ (-t - 1 / 2) * Real.exp t * (Real.Gamma ((m : ℝ) + 1) * t ^ θ) =
          ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ * f (m : ℝ) := by
        dsimp only [f]
        have ht_eq : t = (m : ℝ) + θ := by dsimp [θ]; ring
        have hr1 : t ^ (-t - 1 / 2) * t ^ θ = t ^ (-((m : ℝ) + 1 / 2)) := by
          rw [← Real.rpow_add ht_pos]
          congr 1
          dsimp [θ]
          ring
        have hr2 : ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * (m : ℝ) ^ (-(m : ℝ) - 1 / 2) =
            t ^ (-((m : ℝ) + 1 / 2)) := by
          rw [Real.div_rpow hm_pos.le ht_pos.le,
            show -(m : ℝ) - 1 / 2 = -((m : ℝ) + 1 / 2) by ring,
            Real.rpow_neg hm_pos.le, Real.rpow_neg ht_pos.le]
          field_simp [(Real.rpow_pos_of_pos hm_pos _).ne', (Real.rpow_pos_of_pos ht_pos _).ne']
        have hexp_split : Real.exp t = Real.exp θ * Real.exp (m : ℝ) := by
          rw [ht_eq, ← Real.exp_add]
          congr 1
          ring
        calc t ^ (-t - 1 / 2) * Real.exp t * (Real.Gamma ((m : ℝ) + 1) * t ^ θ)
            = (t ^ (-t - 1 / 2) * t ^ θ) * Real.exp t * Real.Gamma ((m : ℝ) + 1) := by ring
          _ = (((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * (m : ℝ) ^ (-(m : ℝ) - 1 / 2)) *
                (Real.exp θ * Real.exp (m : ℝ)) * Real.Gamma ((m : ℝ) + 1) := by
              rw [hr1, hr2, hexp_split]
          _ = ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ *
                ((m : ℝ) ^ (-(m : ℝ) - 1 / 2) * Real.exp (m : ℝ) * Real.Gamma ((m : ℝ) + 1)) := by
              ring
      have hfactor1 : ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ ≤ Real.exp (1 / (2 * t)) := by
        have hstep1 : (m : ℝ) / t ≤ Real.exp (-θ / t) := by
          have := Real.add_one_le_exp (-θ / t)
          have hdiv : -θ / t + 1 = (m : ℝ) / t := by
            dsimp [θ]
            field_simp [ht_pos.ne']
            ring
          linarith
        calc ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ
            ≤ (Real.exp (-θ / t)) ^ ((m : ℝ) + 1 / 2) * Real.exp θ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by positivity) hstep1 (by positivity))
                (Real.exp_pos θ).le
          _ = Real.exp ((-θ / t) * ((m : ℝ) + 1 / 2) + θ) := by
              rw [← Real.exp_mul, ← Real.exp_add]
          _ ≤ Real.exp (1 / (2 * t)) := by
              rw [Real.exp_le_exp]
              have hid : (-θ / t) * ((m : ℝ) + 1 / 2) + θ =
                  (2 * θ * (θ - 1 / 2)) / (2 * t) := by
                dsimp [θ]
                field_simp [ht_pos.ne']
                ring
              rw [hid]
              exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have hfactor2 : ((m : ℝ) + 1) ^ θ * t ^ (-θ) ≤ 1 + 1 / t := by
        rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) ht_pos.le]
        have hbase : 1 ≤ ((m : ℝ) + 1) / t := by
          rw [one_le_div ht_pos]
          linarith
        calc (((m : ℝ) + 1) / t) ^ θ
            ≤ (((m : ℝ) + 1) / t) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbase hθ_lt.le
          _ = ((m : ℝ) + 1) / t := Real.rpow_one _
          _ ≤ 1 + 1 / t := by
              rw [div_le_iff₀ ht_pos]
              have : (1 + 1 / t) * t = t + 1 := by field_simp [ht_pos.ne']
              linarith
      have hgamma_ub : t ^ (-t - 1 / 2) * Real.exp t * Real.Gamma (t + 1) ≤
          (((m : ℝ) + 1) ^ θ * t ^ (-θ)) *
            (((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ * f (m : ℝ)) := by
        calc t ^ (-t - 1 / 2) * Real.exp t * Real.Gamma (t + 1)
            ≤ t ^ (-t - 1 / 2) * Real.exp t *
                (((m : ℝ) + 1) ^ θ * Real.Gamma ((m : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hconv
                (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos t).le)
          _ = (((m : ℝ) + 1) ^ θ * t ^ (-θ)) *
                (t ^ (-t - 1 / 2) * Real.exp t * (Real.Gamma ((m : ℝ) + 1) * t ^ θ)) := by
              have htt : t ^ (-θ) * t ^ θ = 1 := by
                rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
              calc t ^ (-t - 1 / 2) * Real.exp t *
                    (((m : ℝ) + 1) ^ θ * Real.Gamma ((m : ℝ) + 1))
                  = ((m : ℝ) + 1) ^ θ * 1 *
                      (t ^ (-t - 1 / 2) * Real.exp t * Real.Gamma ((m : ℝ) + 1)) := by ring
                _ = ((m : ℝ) + 1) ^ θ * (t ^ (-θ) * t ^ θ) *
                      (t ^ (-t - 1 / 2) * Real.exp t * Real.Gamma ((m : ℝ) + 1)) := by
                    rw [htt]
                _ = (((m : ℝ) + 1) ^ θ * t ^ (-θ)) *
                      (t ^ (-t - 1 / 2) * Real.exp t * (Real.Gamma ((m : ℝ) + 1) * t ^ θ)) := by
                    ring
          _ = (((m : ℝ) + 1) ^ θ * t ^ (-θ)) *
                (((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ * f (m : ℝ)) := by
              rw [hratio]
      calc t ^ (-t - 1 / 2) * Real.exp t * Real.Gamma (t + 1)
          ≤ (((m : ℝ) + 1) ^ θ * t ^ (-θ)) *
              (((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ * f (m : ℝ)) := hgamma_ub
        _ ≤ (1 + 1 / t) * (Real.exp (1 / (2 * t)) * f (m : ℝ)) := by
            refine mul_le_mul hfactor2 (mul_le_mul_of_nonneg_right hfactor1 hfm_nonneg)
              (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos θ).le) hfm_nonneg)
              (by positivity)
        _ = (1 + 1 / t) * Real.exp (1 / (2 * t)) * f (m : ℝ) := by ring

/-- **Stirling Asymptotic Limit for Gamma-Laplace Integrals.**
For positive sequences $\alpha_n, \beta_n > 0$ with $\alpha_n \to +\infty$,
$\alpha_n^{-\alpha_n - 1/2}\beta_n^{\alpha_n + 1}\mathrm{e}^{\alpha_n}
\int_0^\infty x^{\alpha_n}\mathrm{e}^{-\beta_n x}\,\mathrm{d}x \to \sqrt{2\pi}$
as $n \to \infty$. -/
theorem tendsto_gamma_stirling_integral {α β : ℕ → ℝ}
    (hα_pos : ∀ n, 0 < α n) (hβ_pos : ∀ n, 0 < β n)
    (hα_top : Tendsto α atTop atTop) :
    Tendsto
      (fun n ↦
        (α n) ^ (-(α n) - 1 / 2) * (β n) ^ (α n + 1) * Real.exp (α n) *
          ∫ x in Set.Ioi (0 : ℝ), x ^ (α n) * Real.exp (-(β n) * x))
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  refine (tendsto_rpow_mul_exp_mul_Gamma_add_one.comp hα_top).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have ha : 0 < α n + 1 := by linarith [hα_pos n]
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi ha (hβ_pos n)
  rw [add_sub_cancel_right] at hint
  have hbeta_cancel : (β n) ^ (α n + 1) * (1 / β n) ^ (α n + 1) = 1 := by
    rw [← Real.mul_rpow (hβ_pos n).le (one_div_nonneg.mpr (hβ_pos n).le),
      mul_one_div_cancel (hβ_pos n).ne', Real.one_rpow]
  have hint' : ∫ x in Set.Ioi (0 : ℝ), x ^ (α n) * Real.exp (-(β n) * x) =
      (1 / β n) ^ (α n + 1) * Real.Gamma (α n + 1) := by
    simpa [neg_mul] using hint
  rw [hint']
  calc (α n) ^ (-(α n) - 1 / 2) * Real.exp (α n) * Real.Gamma (α n + 1)
      = (α n) ^ (-(α n) - 1 / 2) * ((β n) ^ (α n + 1) * (1 / β n) ^ (α n + 1)) *
          Real.exp (α n) * Real.Gamma (α n + 1) := by rw [hbeta_cancel, mul_one]
    _ = (α n) ^ (-(α n) - 1 / 2) * (β n) ^ (α n + 1) * Real.exp (α n) *
          ((1 / β n) ^ (α n + 1) * Real.Gamma (α n + 1)) := by ring

end Asymptotics
