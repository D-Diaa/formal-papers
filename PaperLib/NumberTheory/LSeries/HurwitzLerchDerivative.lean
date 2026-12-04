module

public import PaperLib.NumberTheory.LSeries.HurwitzLerchContinuation
public import PaperLib.NumberTheory.LSeries.ComplexHurwitz
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

import PaperLib.Analysis.SpecialFunctions.GammaRatio
import PaperLib.NumberTheory.LSeries.HurwitzZetaDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Derivatives of the Hurwitz Zeta and Hurwitz–Lerch Zeta Functions

This module develops the $s$-derivative theory of the complex Hurwitz zeta function
`HurwitzZeta.complexHurwitzZeta` and the Hurwitz–Lerch zeta function `Complex.hurwitzLerchPhi`:

1. **Lerch's derivative formula at $s = 0$ on the right half-plane**: Extending
   `HurwitzZeta.hasDerivAt_hurwitzZeta_zero_of_mem_Ioc` from $(0, 1]$ to all $u \in \mathbb{C}$
   with $\mathrm{Re}(u) > 0$ via second-order binomial-zeta differentiation at $s = 0$ and the
   identity theorem against `TauCeti.logGamma`, yielding
   $$\left.\frac{\partial}{\partial s}\zeta(s, u)\right|_{s=0}
     = \mathrm{logGamma}(u) - \frac{1}{2}\log(2\pi).$$
2. **Parametric and termwise $s$-derivatives of `Complex.hurwitzLerchPhi`**: Differentiating the
   integrated Laplace–Mellin representation (`Complex.hurwitzLerchPhi_eq_iteratedDeriv_integral`)
   for $\|z\| \le 1$, $z \ne 1$, $\mathrm{Re}(a) > 0$, together with termwise logarithmic Dirichlet
   series on $\|z\| < 1$ and on $\|z\| \le 1,\, \mathrm{Re}(s) > 1$.
3. **Fourth-root Hurwitz decomposition and $\Phi'(\pm i, 0, u)$**: Expressing
   $\Phi(\pm i, s, a)$ as a linear combination of four shifted Hurwitz zeta functions, evaluating
   $\partial_s \Phi(\pm i, 0, u)$ in terms of `TauCeti.logGamma` (and `Real.log` / `Complex.log`
   Gamma quotients), and recording special-value evaluations at $u = 1/2, 1, 2$.

## Main declarations

- `HurwitzZeta.hasDerivAt_complexHurwitzZeta_zero_eq_logGamma`,
  `HurwitzZeta.deriv_complexHurwitzZeta_zero_eq_logGamma`,
  `HurwitzZeta.hasDerivAt_complexHurwitzZeta_zero_of_pos`,
  `HurwitzZeta.deriv_complexHurwitzZeta_zero_of_pos`
- `Complex.hasSum_deriv_hurwitzLerchPhi_snd_of_norm_lt_one`,
  `Complex.hasDerivAt_hurwitzLerchPhi_snd_of_norm_lt_one`,
  `Complex.hasSum_deriv_hurwitzLerchPhi_snd_of_one_lt_re`,
  `Complex.hasSum_deriv_hurwitzLerchPhi_snd`,
  `Complex.hasDerivAt_hurwitzLerchPhi_snd`,
  `Complex.hasDerivAt_hurwitzLerchPhi_snd_of_re_pos`
- `Complex.hurwitzLerchPhi_I_eq`, `Complex.hurwitzLerchPhi_neg_I_eq`
- `Complex.hasDerivAt_hurwitzLerchPhi_I_zero`, `Complex.deriv_hurwitzLerchPhi_I_zero`,
  `Complex.hasDerivAt_hurwitzLerchPhi_neg_I_zero`, `Complex.deriv_hurwitzLerchPhi_neg_I_zero`,
  `Complex.deriv_hurwitzLerchPhi_I_zero_of_pos`,
  `Complex.deriv_hurwitzLerchPhi_neg_I_zero_of_pos`
- `Complex.exp_logGamma_sub_logGamma_sub_log_two`,
  `Complex.exp_logGamma_quarter_sub_logGamma_add_two_quarter`,
  `Complex.exp_logGamma_add_one_quarter_sub_logGamma_add_three_quarter`,
  `Complex.log_gamma_div_two_mul_gamma_eq_logGamma_sub`,
  `Complex.deriv_hurwitzLerchPhi_I_zero_eq_log`,
  `Complex.deriv_hurwitzLerchPhi_neg_I_zero_eq_log`
- `HurwitzZeta.deriv_complexHurwitzZeta_zero_one`,
  `HurwitzZeta.deriv_complexHurwitzZeta_zero_two`,
  `HurwitzZeta.deriv_complexHurwitzZeta_zero_one_half`,
  `Complex.deriv_hurwitzLerchPhi_I_zero_one`,
  `Complex.deriv_hurwitzLerchPhi_I_zero_two`,
  `Complex.deriv_hurwitzLerchPhi_neg_I_zero_two`
-/

public section

open Complex Real Set Filter MeasureTheory
open scoped Topology

namespace HurwitzZeta

section ComplexLerchFormula

private noncomputable def remTerm2 (w u : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + u) ^ (-w) - ((n : ℂ) ^ (-w) - w * u * (n : ℂ) ^ (-w - 1))

private lemma re_pos_ne_zero {u : ℂ} (hu : 0 < u.re) : u ≠ 0 :=
  fun h ↦ by rw [h, zero_re] at hu; exact lt_irrefl 0 hu

private lemma natCast_add_re_pos {u : ℂ} (hu : 0 < u.re) (n : ℕ) : 0 < ((n : ℂ) + u).re := by
  simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma complexHurwitzZeta_eq_remTerm2 {w u : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    complexHurwitzZeta w u =
      u ^ (-w) + (hurwitzBinomCoeff 0 w + hurwitzBinomCoeff 1 w * u) +
        ∑' n : ℕ+, remTerm2 w u n := by
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hM : 1 < w.re + ((2 : ℕ) : ℝ) := by
    push_cast; linarith [(abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hw)).1]
  rw [complexHurwitzZeta_eq_of_one_lt_re_add hM u]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    Ring.choose_zero_right, Ring.choose_one_right, Nat.cast_zero, Nat.cast_one, sub_zero, neg_mul]
  congr 1; refine tsum_congr fun n ↦ ?_; dsimp only [remTerm2]; ring

private lemma norm_one_add_cpow_sub_linear_le {w ζ : ℂ} (hw : ‖w‖ < 1 / 2)
    (hζ : ‖ζ‖ ≤ 1 / 2) :
    ‖(1 + ζ) ^ (-w) - 1 + w * ζ‖ ≤ 6 * Real.exp (Real.pi / 2) * ‖ζ‖ ^ 2 := by
  let ψ : ℝ → ℂ := fun t ↦ (1 + (t : ℂ) * ζ) ^ (-w - 1)
  have hre_pos : ∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ (1 + (t : ℂ) * ζ).re := fun t ht ↦ by
    have hnorm : ‖(t : ℂ) * ζ‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg ζ]
    simp only [add_re, one_re]
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1]
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, 1 + (t : ℂ) * ζ ∈ Complex.slitPlane := fun t ht ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hre_pos t ht]))
  have hbase : ∀ t : ℝ, HasDerivAt (fun z : ℂ ↦ 1 + z * ζ) ζ (t : ℂ) := fun t ↦ by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const ζ).const_add (1 : ℂ)
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt ψ ((-w - 1) * ζ * (1 + (t : ℂ) * ζ) ^ (-w - 2)) (Icc 0 1) t :=
    fun t ht ↦ ((((hbase t).cpow_const (c := -w - 1)
      (hslit t ht)).comp_ofReal).hasDerivWithinAt).congr_deriv
      (by rw [show -w - 1 - 1 = -w - 2 by ring]; ring)
  have hψ_bound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(-w - 1) * ζ * (1 + (t : ℂ) * ζ) ^ (-w - 2)‖ ≤ 12 * Real.exp (Real.pi / 2) * ‖ζ‖ := by
    intro t ht
    have hw_re : |w.re| ≤ 1 / 2 := (Complex.abs_re_le_norm w).trans hw.le
    have hw_im : |w.im| ≤ 1 / 2 := (Complex.abs_im_le_norm w).trans hw.le
    have h1 : ‖-w - 1‖ ≤ 3 / 2 :=
      (norm_sub_le (-w) 1).trans (by rw [norm_neg, norm_one]; linarith)
    have hexp : (Real.exp ((1 + (t : ℂ) * ζ).arg * (-w - 2).im))⁻¹ ≤
        Real.exp (Real.pi / 2) := by
      rw [← Real.exp_neg]; refine Real.exp_le_exp.mpr ?_
      have hmul : |(1 + (t : ℂ) * ζ).arg * -w.im| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_neg]
        exact (mul_le_mul (Complex.abs_arg_le_pi _) hw_im (abs_nonneg _)
          Real.pi_pos.le).trans_eq (by ring)
      simp only [sub_im, neg_im, im_ofNat, sub_zero]; linarith [(abs_le.mp hmul).1]
    have hrad : ‖1 + (t : ℂ) * ζ‖ ^ (-w - 2).re ≤ 8 := by
      simp only [sub_re, neg_re, re_ofNat]
      have hre_t := (hre_pos t (Ico_subset_Icc_self ht)).trans (Complex.re_le_norm _)
      exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hre_t
        (by linarith [(abs_le.mp hw_re).1])).trans
        ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (by linarith [(abs_le.mp hw_re).2] : (-3 : ℝ) ≤ -w.re - 2)).trans_eq (by norm_num))
    have hpow : ‖(1 + (t : ℂ) * ζ) ^ (-w - 2)‖ ≤ 8 * Real.exp (Real.pi / 2) :=
      (Complex.norm_cpow_le _ _).trans_eq (div_eq_mul_inv _ _) |>.trans
        (mul_le_mul hrad hexp (by positivity) (by positivity))
    rw [norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hpow (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hψ_sub : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖ψ t - 1‖ ≤ 12 * Real.exp (Real.pi / 2) * ‖ζ‖ := fun t ht ↦ by
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hψ_deriv hψ_bound t ht
    rw [show ψ 0 = 1 by simp [ψ], sub_zero] at hmv
    exact hmv.trans (mul_le_of_le_one_right (by positivity) ht.2)
  let g : ℝ → ℂ := fun t ↦ (1 + (t : ℂ) * ζ) ^ (-w) - 1 + (t : ℂ) * w * ζ
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((-w) * ζ * (ψ t - 1)) (Icc 0 1) t := fun t ht ↦ by
    have h1 := ((hbase t).cpow_const (c := -w) (hslit t ht)).comp_ofReal
    have h2 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * w * ζ) (w * ζ) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp.mul_const w).mul_const ζ)
    exact ((h1.sub_const 1).add h2).hasDerivWithinAt.congr_deriv (by dsimp only [ψ]; ring)
  have hg_bound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(-w) * ζ * (ψ t - 1)‖ ≤ 6 * Real.exp (Real.pi / 2) * ‖ζ‖ ^ 2 := fun t ht ↦ by
    rw [norm_mul, norm_mul, norm_neg]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hw.le (norm_nonneg _))
      (hψ_sub t (Ico_subset_Icc_self ht)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hg_mv := norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hg_bound
  rwa [show g 0 = 0 by simp [g], show g 1 =
    (1 + ζ) ^ (-w) - 1 + w * ζ by simp [g], sub_zero] at hg_mv

private lemma norm_remTerm2_le {w u : ℂ} (hw : ‖w‖ < 1 / 2) {n : ℕ} (hn : 0 < n)
    (hnu : 2 * ‖u‖ ≤ (n : ℝ)) :
    ‖remTerm2 w u n‖ ≤ (6 * Real.exp (Real.pi / 2) * ‖u‖ ^ 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsplit : remTerm2 w u n =
      (n : ℂ) ^ (-w) * ((1 + u / (n : ℂ)) ^ (-w) - 1 + w * (u / (n : ℂ))) := by
    have hadd : (n : ℂ) + u = ((n : ℝ) : ℂ) * (1 + u / (n : ℂ)) := by
      rw [Complex.ofReal_natCast, mul_add, mul_one, mul_div_cancel₀ _ hn_ne]
    dsimp only [remTerm2]
    rw [hadd, TauCeti.ofReal_mul_cpow hn_pos.le, Complex.ofReal_natCast,
      cpow_sub _ _ hn_ne, cpow_one]; ring
  have hζ : ‖u / (n : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn_pos]; linarith
  have hpow : ‖(n : ℂ) ^ (-w)‖ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (by linarith [(abs_le.mp ((Complex.abs_re_le_norm w).trans hw.le)).1])
  have hrem := norm_one_add_cpow_sub_linear_le hw hζ
  rw [norm_div, Complex.norm_natCast, div_pow] at hrem
  rw [hsplit, norm_mul]
  refine (mul_le_mul hpow hrem (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_two (n : ℝ), show (n : ℝ) ^ (1 / 2 : ℝ) * (6 * Real.exp (Real.pi / 2) *
      (‖u‖ ^ 2 / (n : ℝ) ^ (2 : ℝ))) =
    (6 * Real.exp (Real.pi / 2) * ‖u‖ ^ 2) * ((n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (2 : ℝ))⁻¹) by
    ring, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos,
    show (1 / 2 : ℝ) + -2 = -(3 / 2 : ℝ) by norm_num]

private lemma summable_nat_rpow_neg_three_halves :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  simpa only [one_div, Real.rpow_neg (Nat.cast_nonneg _)] using
    Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)

private lemma differentiable_remTerm2 {u : ℂ} (hu : 0 < u.re) (n : ℕ) (hn : 0 < n) :
    Differentiable ℂ (fun w : ℂ ↦ remTerm2 w u n) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact (differentiable_id.neg.const_cpow (Or.inl (re_pos_ne_zero (natCast_add_re_pos hu n)))).sub
    ((differentiable_id.neg.const_cpow (Or.inl hn_ne)).sub
      ((differentiable_id.mul_const u).mul
        ((differentiable_id.neg.sub_const 1).const_cpow (Or.inl hn_ne))))

private lemma hasDerivAt_remTerm2_zero {u : ℂ} (hu : 0 < u.re) (n : ℕ) (hn : 0 < n) :
    HasDerivAt (fun w : ℂ ↦ remTerm2 w u n)
      (-Complex.log ((n : ℂ) + u) + Complex.log (n : ℂ) + u / (n : ℂ)) 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : HasDerivAt (fun w : ℂ ↦ ((n : ℂ) + u) ^ (-w)) (-Complex.log ((n : ℂ) + u)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).neg.const_cpow
      (Or.inl (re_pos_ne_zero (natCast_add_re_pos hu n))))
  have h2 : HasDerivAt (fun w : ℂ ↦ (n : ℂ) ^ (-w)) (-Complex.log (n : ℂ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl hn_ne))
  have h3 : HasDerivAt (fun w : ℂ ↦ w * (u * (n : ℂ) ^ (-w - 1))) (u / (n : ℂ)) 0 := by
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ u * (n : ℂ) ^ (-w - 1)) 0 :=
      ((differentiable_id.neg.sub_const 1).const_cpow (Or.inl hn_ne)).const_mul u 0
    simpa [div_eq_mul_inv, Complex.cpow_neg_one] using (hasDerivAt_id (0 : ℂ)).fun_mul hd.hasDerivAt
  have hfun : (fun w : ℂ ↦ remTerm2 w u n) =
      fun w : ℂ ↦ ((n : ℂ) + u) ^ (-w) - ((n : ℂ) ^ (-w) - w * (u * (n : ℂ) ^ (-w - 1))) := by
    ext w; dsimp only [remTerm2]; ring
  rw [hfun]; exact (h1.sub (h2.sub h3)).congr_deriv (by ring)

private noncomputable def logRemTerm (u : ℂ) (n : ℕ) : ℂ :=
  -Complex.log ((n : ℂ) + u) + Complex.log (n : ℂ) + u / (n : ℂ)

private lemma norm_logRemTerm_le {u : ℂ} {n : ℕ} (hn : 0 < n) (hnu : 2 * ‖u‖ ≤ (n : ℝ)) :
    ‖logRemTerm u n‖ ≤ ‖u‖ ^ 2 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hζ : ‖u / (n : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn_pos]; linarith
  have h1ζ : 1 + u / (n : ℂ) ≠ 0 := fun h ↦ by
    have hnorm : ‖u / (n : ℂ)‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    linarith
  have hlog : Complex.log ((n : ℂ) + u) =
      Complex.log (n : ℂ) + Complex.log (1 + u / (n : ℂ)) := by
    have hmul : (n : ℂ) + u = ((n : ℝ) : ℂ) * (1 + u / (n : ℂ)) := by
      rw [Complex.ofReal_natCast, mul_add, mul_one, mul_div_cancel₀ _ hn_ne]
    rw [hmul, Complex.log_ofReal_mul hn_pos h1ζ, Complex.ofReal_log hn_pos.le,
      Complex.ofReal_natCast]
  have hrewrite : logRemTerm u n = -(Complex.log (1 + u / (n : ℂ)) - u / (n : ℂ)) := by
    dsimp only [logRemTerm]; rw [hlog]; ring
  have hbound := Complex.norm_log_sub_logTaylor_le 1 (lt_of_le_of_lt hζ (by norm_num))
  rw [show Complex.logTaylor (1 + 1) (u / (n : ℂ)) = u / (n : ℂ) by
    simp [Complex.logTaylor, Finset.sum_range_succ]] at hbound
  have hinv : (1 - ‖u / (n : ℂ)‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  rw [hrewrite, norm_neg]
  refine hbound.trans ?_
  rw [show (1 + 1 : ℕ) = 2 by rfl, show ((1 : ℕ) + 1 : ℝ) = 2 by norm_num]
  calc ‖u / (n : ℂ)‖ ^ 2 * (1 - ‖u / (n : ℂ)‖)⁻¹ / 2
      ≤ ‖u / (n : ℂ)‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖u‖ ^ 2 / (n : ℝ) ^ 2 := by rw [norm_div, Complex.norm_natCast, div_pow]; ring

private lemma summable_logRemTerm {u : ℂ} : Summable (fun n : ℕ ↦ logRemTerm u (n + 1)) := by
  set L : ℕ := Nat.ceil (2 * ‖u‖) + 1
  rw [← summable_nat_add_iff L]
  have hdom : Summable (fun m : ℕ ↦ ‖u‖ ^ 2 / ((m + L + 1 : ℕ) : ℝ) ^ 2) := by
    have hinv : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    refine (((summable_nat_add_iff (L + 1)).mpr hinv).mul_left (‖u‖ ^ 2)).congr fun m ↦ ?_
    rw [Real.rpow_two]; push_cast; ring
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom).of_norm
  refine norm_logRemTerm_le (Nat.succ_pos (m + L)) ?_
  have hL : 2 * ‖u‖ ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith [Nat.le_ceil (2 * ‖u‖)]
  exact hL.trans (by exact_mod_cast (by omega : L ≤ m + L + 1))

private lemma deriv_complexHurwitzZeta_zero_formula {u : ℂ} (hu : 0 < u.re) :
    deriv (fun w ↦ complexHurwitzZeta w u) 0 =
      -Complex.log u + deriv (hurwitzBinomCoeff 0) 0 + deriv (hurwitzBinomCoeff 1) 0 * u +
        ∑' n : ℕ+, logRemTerm u n := by
  let L : ℕ := Nat.ceil (2 * ‖u‖) + 1
  have h1 : HasDerivAt (fun w : ℂ ↦ u ^ (-w)) (-Complex.log u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl (re_pos_ne_zero hu)))
  have h2 : HasDerivAt (fun w : ℂ ↦ hurwitzBinomCoeff 0 w + hurwitzBinomCoeff 1 w * u)
      (deriv (hurwitzBinomCoeff 0) 0 + deriv (hurwitzBinomCoeff 1) 0 * u) 0 :=
    (differentiableAt_hurwitzBinomCoeff (Or.inr zero_ne_one)).hasDerivAt.add
      ((differentiableAt_hurwitzBinomCoeff (Or.inl one_ne_zero)).hasDerivAt.mul_const u)
  let b : ℕ → ℝ := fun m ↦
    (6 * Real.exp (Real.pi / 2) * ‖u‖ ^ 2) * ((m + L + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
  have hb : Summable b :=
    ((summable_nat_add_iff (L + 1)).mpr summable_nat_rpow_neg_three_halves).mul_left _
  have htail_diff : ∀ m : ℕ,
      DifferentiableOn ℂ (fun w ↦ remTerm2 w u (m + L + 1)) (Metric.ball 0 (1 / 2)) :=
    fun m ↦ (differentiable_remTerm2 hu (m + L + 1) (Nat.succ_pos _)).differentiableOn
  have htail_le : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball 0 (1 / 2) →
      ‖remTerm2 w u (m + L + 1)‖ ≤ b m := fun m w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    refine norm_remTerm2_le hw (Nat.succ_pos _) ?_
    have hL : 2 * ‖u‖ ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith [Nat.le_ceil (2 * ‖u‖)]
    exact hL.trans (by exact_mod_cast (by omega : L ≤ m + L + 1))
  have htail_sum := Complex.hasSum_deriv_of_summable_norm hb htail_diff Metric.isOpen_ball htail_le
    (Metric.mem_ball_self (by norm_num))
  have htail_deriv : HasDerivAt (fun w ↦ ∑' m : ℕ, remTerm2 w u (m + L + 1))
      (∑' m : ℕ, logRemTerm u (m + L + 1)) 0 := by
    have hdiff := (Complex.differentiableOn_tsum_of_summable_norm hb htail_diff
      Metric.isOpen_ball htail_le).differentiableAt (Metric.ball_mem_nhds 0 (by norm_num))
    have htsum_eq : deriv (fun w ↦ ∑' m : ℕ, remTerm2 w u (m + L + 1)) 0 =
        ∑' m : ℕ, logRemTerm u (m + L + 1) := by
      rw [← htail_sum.tsum_eq]
      exact tsum_congr fun m ↦ (hasDerivAt_remTerm2_zero hu (m + L + 1) (Nat.succ_pos _)).deriv
    exact htsum_eq ▸ hdiff.hasDerivAt
  have hfin_deriv : HasDerivAt (fun w ↦ ∑ k ∈ Finset.range L, remTerm2 w u (k + 1))
      (∑ k ∈ Finset.range L, logRemTerm u (k + 1)) 0 :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_remTerm2_zero hu (k + 1) (Nat.succ_pos k)
  have hsum_rem : HasDerivAt (fun w ↦ ∑' n : ℕ+, remTerm2 w u n)
      (∑' n : ℕ+, logRemTerm u n) 0 := by
    have hcongr : (fun w : ℂ ↦ (∑ k ∈ Finset.range L, remTerm2 w u (k + 1)) +
        ∑' m : ℕ, remTerm2 w u (m + L + 1)) =ᶠ[𝓝 0] fun w ↦ ∑' n : ℕ+, remTerm2 w u n := by
      refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
        fun w hw ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hM : 1 < w.re + ((2 : ℕ) : ℝ) := by
        push_cast; linarith [(abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hw)).1]
      have hsumm : Summable (fun k : ℕ ↦ remTerm2 w u (k + 1)) := by
        refine (summable_pnat_iff_summable_succ (f := fun k : ℕ ↦ remTerm2 w u k)).mp
          ((summable_complexHurwitzRem hM u).congr fun n ↦ ?_)
        simp only [remTerm2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          pow_one, mul_one, Ring.choose_zero_right, Ring.choose_one_right, Nat.cast_zero,
          Nat.cast_one, sub_zero, neg_mul]; ring
      rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ remTerm2 w u k),
        ← hsumm.sum_add_tsum_nat_add L]
    have hval : (∑ k ∈ Finset.range L, logRemTerm u (k + 1)) +
        ∑' m : ℕ, logRemTerm u (m + L + 1) = ∑' n : ℕ+, logRemTerm u n := by
      rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ logRemTerm u k),
        ← summable_logRemTerm.sum_add_tsum_nat_add L]
    exact hval ▸ (hfin_deriv.add htail_deriv).congr_of_eventuallyEq hcongr.symm
  have hcongr_zeta : (fun w ↦ u ^ (-w) + (hurwitzBinomCoeff 0 w + hurwitzBinomCoeff 1 w * u) +
      ∑' n : ℕ+, remTerm2 w u n) =ᶠ[𝓝 0] fun w ↦ complexHurwitzZeta w u :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
      fun _ hw ↦ (complexHurwitzZeta_eq_remTerm2 hw).symm
  exact (((((h1.add h2).add hsum_rem).congr_deriv (by ring)).congr_of_eventuallyEq
    hcongr_zeta.symm)).deriv

private lemma differentiableOn_logRemTerm {U : Set ℂ} (hU : ∀ u ∈ U, 0 < u.re) (n : ℕ) :
    DifferentiableOn ℂ (fun u ↦ logRemTerm u n) U := fun u hu ↦
  ((Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr
    (Or.inl (natCast_add_re_pos (hU u hu) n)))).comp u
    (differentiableAt_id.const_add (n : ℂ)) |>.neg.add_const (Complex.log (n : ℂ))).add
    (differentiableAt_id.div_const (n : ℂ)) |>.differentiableWithinAt

private lemma analyticOnNhd_deriv_complexHurwitzZeta_zero :
    AnalyticOnNhd ℂ (fun u : ℂ ↦ deriv (fun w ↦ complexHurwitzZeta w u) 0)
      {u : ℂ | 0 < u.re} := by
  refine DifferentiableOn.analyticOnNhd (fun u₀ hu₀ ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  change 0 < u₀.re at hu₀
  let R : ℝ := u₀.re / 2; let B : Set ℂ := Metric.ball u₀ R
  have hB_sub : ∀ u ∈ B, 0 < u.re := fun u hu ↦ by
    have hdist : ‖u - u₀‖ < R := by simpa [B, Metric.mem_ball, dist_eq_norm] using hu
    have hre := (Complex.abs_re_le_norm (u - u₀)).trans_lt hdist
    rw [sub_re] at hre; dsimp only [R] at hre; linarith [(abs_lt.mp hre).1]
  let M : ℝ := ‖u₀‖ + R
  have hB_norm : ∀ u ∈ B, ‖u‖ ≤ M := fun u hu ↦ by
    have hdist : ‖u - u₀‖ < R := by simpa [B, Metric.mem_ball, dist_eq_norm] using hu
    rw [show u = (u - u₀) + u₀ by ring]
    exact (norm_add_le _ _).trans (by dsimp only [M]; linarith)
  let L : ℕ := Nat.ceil (2 * M) + 1
  have heq : EqOn (fun u ↦ deriv (fun w ↦ complexHurwitzZeta w u) 0)
      (fun u ↦ -Complex.log u + deriv (hurwitzBinomCoeff 0) 0 + deriv (hurwitzBinomCoeff 1) 0 * u +
        (∑ k ∈ Finset.range L, logRemTerm u (k + 1)) +
        ∑' m : ℕ, logRemTerm u (m + L + 1)) B := fun u hu ↦ by
    dsimp only
    rw [deriv_complexHurwitzZeta_zero_formula (hB_sub u hu),
      tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ logRemTerm u k),
      ← summable_logRemTerm.sum_add_tsum_nat_add L]; ring
  have hd_head : DifferentiableOn ℂ (fun u : ℂ ↦ -Complex.log u + deriv (hurwitzBinomCoeff 0) 0 +
      deriv (hurwitzBinomCoeff 1) 0 * u + ∑ k ∈ Finset.range L, logRemTerm u (k + 1)) B :=
    ((((DifferentiableOn.neg fun u hu ↦ (Complex.differentiableAt_log
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hB_sub u hu)))).differentiableWithinAt).add_const
      _).fun_add (differentiable_id.const_mul _).differentiableOn).fun_add
      (DifferentiableOn.fun_sum fun k _ ↦ differentiableOn_logRemTerm hB_sub (k + 1)))
  let b : ℕ → ℝ := fun m ↦ M ^ 2 / ((m + L + 1 : ℕ) : ℝ) ^ 2
  have hb : Summable b := by
    have hinv : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    refine (((summable_nat_add_iff (L + 1)).mpr hinv).mul_left (M ^ 2)).congr fun m ↦ ?_
    dsimp only [b]; rw [Real.rpow_two]; push_cast; ring
  have hd_tail : DifferentiableOn ℂ (fun u ↦ ∑' m : ℕ, logRemTerm u (m + L + 1)) B := by
    refine Complex.differentiableOn_tsum_of_summable_norm hb
      (fun m ↦ differentiableOn_logRemTerm hB_sub (m + L + 1)) Metric.isOpen_ball fun m u hu ↦ ?_
    have hLM : 2 * M ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith [Nat.le_ceil (2 * M)]
    have hL : 2 * ‖u‖ ≤ ((m + L + 1 : ℕ) : ℝ) :=
      (by linarith [hB_norm u hu] : 2 * ‖u‖ ≤ 2 * M).trans
        (hLM.trans (by exact_mod_cast (by omega : L ≤ m + L + 1)))
    have hsq : ‖u‖ ^ 2 ≤ M ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg u, hB_norm u hu]) (hB_norm u hu)
    exact (norm_logRemTerm_le (Nat.succ_pos (m + L)) hL).trans
      (div_le_div_of_nonneg_right hsq (sq_nonneg _))
  exact ((hd_head.fun_add hd_tail).congr heq).differentiableAt
    (Metric.ball_mem_nhds u₀ (half_pos hu₀)) |>.differentiableWithinAt

/-- **Complex Lerch derivative formula at $s = 0$ (`HasDerivAt` form)**: for every
$u \in \mathbb{C}$ with $\mathrm{Re}(u) > 0$,
$\left.\frac{\partial}{\partial s}\zeta(s, u)\right|_{s=0} =
\mathrm{logGamma}(u) - \frac{1}{2}\log(2\pi)$. -/
theorem hasDerivAt_complexHurwitzZeta_zero_eq_logGamma {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt (fun w ↦ complexHurwitzZeta w u)
      (TauCeti.logGamma u - (1 / 2 : ℂ) * Complex.log (2 * Real.pi)) 0 := by
  have hU_conn : IsPreconnected {v : ℂ | 0 < v.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hg_an : AnalyticOnNhd ℂ
      (fun v : ℂ ↦ TauCeti.logGamma v - (1 / 2 : ℂ) * Complex.log (2 * Real.pi))
      {v : ℂ | 0 < v.re} :=
    (TauCeti.analyticOnNhd_logGamma.mono fun v hv ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl hv)).sub analyticOnNhd_const
  have hfreq : ∃ᶠ v in 𝓝[≠] (1 / 2 : ℂ),
      deriv (fun w ↦ complexHurwitzZeta w v) 0 =
        TauCeti.logGamma v - (1 / 2 : ℂ) * Complex.log (2 * Real.pi) := by
    have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (1 / 2 : ℝ)) (𝓝[≠] (1 / 2 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_nhdsWithin_of_tendsto_nhds
          (by simpa using continuous_ofReal.tendsto (1 / 2 : ℝ)),
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx ↦ ?_)⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
      exact fun h ↦ hx (Complex.ofReal_inj.mp (by simpa using h))
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[≠] (1 / 2 : ℝ) :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
    refine htend.frequently
      (Filter.Eventually.frequently (Filter.eventually_of_mem hmem fun x hx ↦ ?_))
    have hev : (fun w ↦ complexHurwitzZeta w (x : ℂ)) =ᶠ[𝓝 0]
        HurwitzZeta.hurwitzZeta (x : UnitAddCircle) :=
      Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds (by norm_num : (0 : ℂ) ≠ 1))
        fun _ hw ↦ complexHurwitzZeta_ofReal_eq_hurwitzZeta ⟨hx.1, hx.2.le⟩ hw
    have h2pi : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_log (by positivity)]
    rw [hev.deriv_eq, (hasDerivAt_hurwitzZeta_zero_of_mem_Ioc ⟨hx.1, hx.2.le⟩).deriv,
      TauCeti.logGamma_ofReal hx.1, h2pi]
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hderiv_eq :=
    analyticOnNhd_deriv_complexHurwitzZeta_zero.eqOn_of_preconnected_of_frequently_eq
      hg_an hU_conn (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) hfreq hu
  dsimp only at hderiv_eq; rw [← hderiv_eq]
  exact (differentiableAt_complexHurwitzZeta_of_re_pos hu (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt

/-- **Complex Lerch derivative formula at $s = 0$ (`deriv` form)**: for every $u \in \mathbb{C}$
with $\mathrm{Re}(u) > 0$,
$\left.\frac{\partial}{\partial s}\zeta(s, u)\right|_{s=0} =
\mathrm{logGamma}(u) - \frac{1}{2}\log(2\pi)$. -/
theorem deriv_complexHurwitzZeta_zero_eq_logGamma {u : ℂ} (hu : 0 < u.re) :
    deriv (fun w ↦ complexHurwitzZeta w u) 0 =
      TauCeti.logGamma u - (1 / 2 : ℂ) * Complex.log (2 * Real.pi) :=
  (hasDerivAt_complexHurwitzZeta_zero_eq_logGamma hu).deriv

/-- **Lerch's derivative formula at $s = 0$ on $(0, \infty)$ (`HasDerivAt` form)**: for every
real $x > 0$, `complexHurwitzZeta · (x : ℂ)` has derivative
`((Real.log (Real.Gamma x) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)` at $0$. -/
theorem hasDerivAt_complexHurwitzZeta_zero_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun w ↦ complexHurwitzZeta w (x : ℂ))
      (((Real.log (Real.Gamma x) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) 0 := by
  have h := hasDerivAt_complexHurwitzZeta_zero_eq_logGamma (u := (x : ℂ)) (by simpa using hx)
  rw [TauCeti.logGamma_ofReal hx, show Complex.log (2 * (Real.pi : ℂ)) =
      ((Real.log (2 * Real.pi) : ℝ) : ℂ) by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_log (by positivity)]] at h
  convert h using 1; simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]; ring

/-- **Lerch's derivative formula at $s = 0$ on $(0, \infty)$ (`deriv` form)**: for every
real $x > 0$, `deriv (fun w ↦ complexHurwitzZeta w (x : ℂ)) 0 =
((Real.log (Real.Gamma x) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)`. -/
theorem deriv_complexHurwitzZeta_zero_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (fun w ↦ complexHurwitzZeta w (x : ℂ)) 0 =
      ((Real.log (Real.Gamma x) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) :=
  (hasDerivAt_complexHurwitzZeta_zero_of_pos hx).deriv

end ComplexLerchFormula
end HurwitzZeta

namespace Complex
section HurwitzLerchPhiDerivative

private lemma hasDerivAt_hurwitzLerchTerm {z s a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (n : ℕ) :
    HasDerivAt (fun w : ℂ ↦ z ^ n / ((n : ℂ) + a) ^ w)
      (-Complex.log ((n : ℂ) + a) * z ^ n / ((n : ℂ) + a) ^ s) s := by
  have h1 := ((hasDerivAt_neg s).const_cpow (Or.inl (ha n))).congr_deriv
    (show ((n : ℂ) + a) ^ (-s) * Complex.log ((n : ℂ) + a) * -1 =
      -(((n : ℂ) + a) ^ (-s) * Complex.log ((n : ℂ) + a)) by ring)
  have hfun : (fun w : ℂ ↦ z ^ n / ((n : ℂ) + a) ^ w) =
      fun w : ℂ ↦ z ^ n * ((n : ℂ) + a) ^ (-w) := by
    ext w; rw [Complex.cpow_neg, div_eq_mul_inv]
  rw [hfun]
  exact (h1.const_mul (z ^ n)).congr_deriv (by rw [Complex.cpow_neg, div_eq_mul_inv]; ring)

private lemma norm_cpow_neg_le_of_re_mem {b w : ℂ} (hb : b ≠ 0) {σ₀ σ₁ B : ℝ}
    (hlo : σ₀ ≤ w.re) (hhi : w.re ≤ σ₁) (him : |w.im| ≤ B) :
    ‖b ^ (-w)‖ ≤ Real.exp (Real.pi * B) * (‖b‖ ^ (-σ₀) + ‖b‖ ^ (-σ₁)) := by
  have hpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rw [Complex.norm_cpow_of_ne_zero hb, neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg,
    mul_neg, neg_neg]
  have hexp : Real.exp (b.arg * w.im) ≤ Real.exp (Real.pi * B) := Real.exp_le_exp.mpr <|
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul (Complex.abs_arg_le_pi _) him (abs_nonneg _) Real.pi_pos.le))
  have hrad : ‖b‖ ^ (-w.re) ≤ ‖b‖ ^ (-σ₀) + ‖b‖ ^ (-σ₁) := by
    rcases le_or_gt 1 ‖b‖ with hge1 | hlt1
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith))
        (Real.rpow_nonneg hpos.le _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hpos.le _)
        (Real.rpow_le_rpow_of_exponent_ge hpos hlt1.le (by linarith))
  exact (mul_le_mul hrad hexp (Real.exp_pos _).le (by positivity)).trans_eq (mul_comm _ _)

private lemma hurwitzLerchPhi_norm_lt_one_deriv_aux {z : ℂ} (hz : ‖z‖ < 1)
    (s : ℂ) {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    HasSum (fun n : ℕ ↦ -Complex.log ((n : ℂ) + a) * z ^ n / ((n : ℂ) + a) ^ s)
      (deriv (fun w ↦ hurwitzLerchPhi z w a) s) ∧
    DifferentiableAt ℂ (fun w ↦ hurwitzLerchPhi z w a) s := by
  let F : ℕ → ℂ → ℂ := fun n w ↦ z ^ n / ((n : ℂ) + a) ^ w
  let u : ℕ → ℝ := fun n ↦
    Real.exp (Real.pi * (|s.im| + 1)) * (‖z‖ ^ n *
      (‖(n : ℂ) + a‖ ^ (-(s.re - 1)) + ‖(n : ℂ) + a‖ ^ (-(s.re + 1))))
  have hu : Summable u := by
    have hsum : ∀ σ : ℝ, Summable (fun n : ℕ ↦ ‖z‖ ^ n * ‖(n : ℂ) + a‖ ^ (-σ)) := fun σ ↦ by
      refine (summable_hurwitzLerchTerm_of_norm_lt_one hz (σ : ℂ) ha).norm.congr fun n ↦ ?_
      rw [norm_div, norm_pow, Complex.norm_cpow_of_ne_zero (ha n), ofReal_re, ofReal_im]
      simp [Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
    simpa [u, mul_add] using ((hsum (s.re - 1)).add (hsum (s.re + 1))).mul_left _
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball s 1) := fun n w _ ↦
    (hasDerivAt_hurwitzLerchTerm (s := w) (z := z) ha n).differentiableAt.differentiableWithinAt
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball s 1 → ‖F n w‖ ≤ u n := fun n w hw ↦ by
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have hre : |w.re - s.re| < 1 := by
      simpa [sub_re] using (Complex.abs_re_le_norm (w - s)).trans_lt hw
    have him : |w.im - s.im| < 1 := by
      simpa [sub_im] using (Complex.abs_im_le_norm (w - s)).trans_lt hw
    have hw_im : |w.im| ≤ |s.im| + 1 := by
      rw [show w.im = (w.im - s.im) + s.im by ring]; linarith [abs_add_le (w.im - s.im) s.im]
    have hle := norm_cpow_neg_le_of_re_mem (ha n) (σ₀ := s.re - 1) (σ₁ := s.re + 1)
      (B := |s.im| + 1) (by linarith [(abs_lt.mp hre).1]) (by linarith [(abs_lt.mp hre).2]) hw_im
    dsimp only [F, u]; rw [div_eq_mul_inv, ← Complex.cpow_neg, norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) _)).trans_eq (by ring)
  have hcongr : (fun w : ℂ ↦ ∑' n : ℕ, F n w) = fun w ↦ hurwitzLerchPhi z w a := by
    ext w; rw [hurwitzLerchPhi_eq_hurwitzLerchZeta_of_norm_lt_one hz w ha,
      hurwitzLerchZeta_of_forall_add_ne_zero z w ha]
  have hsum := Complex.hasSum_deriv_of_summable_norm hu hF_diff Metric.isOpen_ball hF_le
    (Metric.mem_ball_self zero_lt_one)
  have hdiff_sum := (Complex.differentiableOn_tsum_of_summable_norm hu hF_diff Metric.isOpen_ball
    hF_le).differentiableAt (Metric.ball_mem_nhds s zero_lt_one)
  rw [hcongr] at hsum hdiff_sum
  exact ⟨hsum.congr_fun fun n ↦ (hasDerivAt_hurwitzLerchTerm (z := z) (s := s) ha n).deriv.symm,
    hdiff_sum⟩

/-- **Termwise $s$-derivative (`HasSum`) of `Complex.hurwitzLerchPhi` on the open unit disk**:
for $\|z\| < 1$, $s \in \mathbb{C}$, and $\forall n \in \mathbb{N}, n + a \ne 0$,
$\sum_{n=0}^{\infty} \frac{-\log(n+a) z^n}{(n+a)^s} = \partial_s \Phi(z, s, a)$. -/
theorem hasSum_deriv_hurwitzLerchPhi_snd_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1)
    (s : ℂ) {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    HasSum (fun n : ℕ ↦ -Complex.log ((n : ℂ) + a) * z ^ n / ((n : ℂ) + a) ^ s)
      (deriv (fun w ↦ hurwitzLerchPhi z w a) s) :=
  (hurwitzLerchPhi_norm_lt_one_deriv_aux hz s ha).1

/-- **Termwise $s$-derivative (`HasDerivAt`) of `Complex.hurwitzLerchPhi` on $\|z\| < 1$**. -/
theorem hasDerivAt_hurwitzLerchPhi_snd_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1)
    (s : ℂ) {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    HasDerivAt (fun w ↦ hurwitzLerchPhi z w a)
      (∑' n : ℕ, -Complex.log ((n : ℂ) + a) * z ^ n / ((n : ℂ) + a) ^ s) s := by
  obtain ⟨hsum, hdiff⟩ := hurwitzLerchPhi_norm_lt_one_deriv_aux hz s ha
  rw [hsum.tsum_eq]; exact hdiff.hasDerivAt

/-- **Termwise $s$-derivative (`HasSum`) of `Complex.hurwitzLerchPhi` on $\|z\| \le 1$,
$\mathrm{Re}(s) > 1$**. -/
theorem hasSum_deriv_hurwitzLerchPhi_snd_of_one_lt_re {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    HasSum (fun n : ℕ ↦ -Complex.log ((n : ℂ) + a) * z ^ n / ((n : ℂ) + a) ^ s)
      (deriv (fun w ↦ hurwitzLerchPhi z w a) s) := by
  let σ₀ : ℝ := (1 + s.re) / 2; let σ₁ : ℝ := s.re + 1; let B : ℝ := |s.im| + 1
  let U : Set ℂ := {w : ℂ | σ₀ < w.re ∧ w.re < σ₁ ∧ |w.im| < B}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hsU : s ∈ U := ⟨by dsimp only [σ₀]; linarith, by dsimp only [σ₁]; linarith,
    by dsimp only [B]; linarith⟩
  have hσ₀ : 1 < σ₀ := by dsimp only [σ₀]; linarith
  let F : ℕ → ℂ → ℂ := fun n w ↦ z ^ n / ((n : ℂ) + a) ^ w
  let u : ℕ → ℝ := fun n ↦
    Real.exp (Real.pi * B) * (‖(n : ℂ) + a‖ ^ (-σ₀) + ‖(n : ℂ) + a‖ ^ (-σ₁))
  have hu : Summable u := by
    have hsum : ∀ {σ : ℝ}, 1 < σ → Summable (fun n : ℕ ↦ ‖(n : ℂ) + a‖ ^ (-σ)) := fun {σ} hσ ↦ by
      refine (summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re (z := (1 : ℂ)) (s := (σ : ℂ))
        (by simp) (by simpa using hσ) ha).norm.congr fun n ↦ ?_
      rw [norm_div, one_pow, norm_one, Complex.norm_cpow_of_ne_zero (ha n), ofReal_re, ofReal_im]
      simp [Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
    simpa [u] using ((hsum hσ₀).add (hsum (by dsimp only [σ₁]; linarith))).mul_left _
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := fun n w _ ↦
    (hasDerivAt_hurwitzLerchTerm (s := w) (z := z) ha n).differentiableAt.differentiableWithinAt
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ U → ‖F n w‖ ≤ u n := fun n w hw ↦ by
    have hle := norm_cpow_neg_le_of_re_mem (ha n) hw.1.le hw.2.1.le hw.2.2.le
    dsimp only [F, u]; rw [div_eq_mul_inv, ← Complex.cpow_neg, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans hle
  have hsum := Complex.hasSum_deriv_of_summable_norm hu hF_diff hU_open hF_le hsU
  have heq : deriv (fun w : ℂ ↦ ∑' n : ℕ, F n w) s =
      deriv (fun w ↦ hurwitzLerchPhi z w a) s :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hsU) fun w hw ↦ by
      rw [hurwitzLerchPhi_eq_hurwitzLerchZeta_of_one_lt_re hz (hσ₀.trans hw.1) a,
        hurwitzLerchZeta_of_forall_add_ne_zero z w ha])
  rw [heq] at hsum
  exact hsum.congr_fun fun n ↦ (hasDerivAt_hurwitzLerchTerm (z := z) (s := s) ha n).deriv.symm

/-- **Unified termwise $s$-derivative (`HasSum`) of `Complex.hurwitzLerchPhi`** whenever
$\|z\| < 1$ or $\|z\| \le 1,\, \mathrm{Re}(s) > 1$ (and $\forall n \in \mathbb{N}, n + a \ne 0$). -/
theorem hasSum_deriv_hurwitzLerchPhi_snd {z s a : ℂ}
    (hconv : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re)) (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    HasSum (fun n : ℕ ↦ -Complex.log ((n : ℂ) + a) * z ^ n / ((n : ℂ) + a) ^ s)
      (deriv (fun w ↦ hurwitzLerchPhi z w a) s) :=
  hconv.elim (fun hz ↦ hasSum_deriv_hurwitzLerchPhi_snd_of_norm_lt_one hz s ha)
    fun ⟨hz, hs⟩ ↦ hasSum_deriv_hurwitzLerchPhi_snd_of_one_lt_re hz hs ha

private noncomputable def hlKernel (z a : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-a * (t : ℂ)) / (1 - z * Complex.exp (-(t : ℂ)))

private noncomputable def hlTerm (z a c : ℂ) (k m : ℕ) (t : ℝ) : ℂ :=
  c * Complex.exp (-(a + (k : ℂ)) * (t : ℂ)) / (1 - z * Complex.exp (-(t : ℂ))) ^ (m + 1)

private lemma den_ne_zero_of_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) {t : ℝ} (ht : 0 ≤ t) :
    1 - z * Complex.exp (-(t : ℂ)) ≠ 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp [sub_ne_zero, Ne.symm hz1]
  · intro h
    have hnorm : ‖z * Complex.exp (-(t : ℂ))‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hz).trans_lt
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))
    rw [(sub_eq_zero.mp h).symm, norm_one] at hnorm; exact lt_irrefl 1 hnorm

private lemma exists_pos_le_norm_den {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 ≤ t → η ≤ ‖1 - z * Complex.exp (-(t : ℂ))‖ := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) (by fun_prop : Continuous
      (fun t : ℝ ↦ ‖1 - z * Complex.exp (-(t : ℂ))‖)).continuousOn
  have hη₀ : 0 < ‖1 - z * Complex.exp (-(t₀ : ℂ))‖ :=
    norm_pos_iff.mpr (den_ne_zero_of_nonneg hz hz1 ht₀.1)
  have hη₁ : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨min ‖1 - z * Complex.exp (-(t₀ : ℂ))‖ (1 - Real.exp (-1)), lt_min hη₀ hη₁, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · exact (min_le_left _ _).trans (hmin ⟨ht, ht1⟩)
  · push Not at ht1
    refine (min_le_right _ _).trans ?_
    have hze : ‖z * Complex.exp (-(t : ℂ))‖ ≤ Real.exp (-1) := by
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hz).trans (Real.exp_le_exp.mpr (by linarith))
    calc 1 - Real.exp (-1)
        ≤ ‖(1 : ℂ)‖ - ‖z * Complex.exp (-(t : ℂ))‖ := by rw [norm_one]; linarith
      _ ≤ ‖1 - z * Complex.exp (-(t : ℂ))‖ := norm_sub_norm_le _ _

private lemma hasDerivAt_hlTerm {z a c : ℂ} {k m : ℕ} {t : ℝ}
    (hden : 1 - z * Complex.exp (-(t : ℂ)) ≠ 0) :
    HasDerivAt (hlTerm z a c k m)
      (hlTerm z a (-c * (a + (k : ℂ))) k m t +
        hlTerm z a (-c * ((m + 1 : ℕ) : ℂ) * z) (k + 1) (m + 1) t) t := by
  have hofR : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have hexp1 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(a + (k : ℂ)) * (u : ℂ)))
      (-(a + (k : ℂ)) * Complex.exp (-(a + (k : ℂ)) * (t : ℂ))) t := by
    simpa [mul_comm] using (hofR.const_mul (-(a + (k : ℂ)))).cexp
  have hexp2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(u : ℂ))) (-Complex.exp (-(t : ℂ))) t := by
    simpa using hofR.neg.cexp
  have hden' : HasDerivAt (fun u : ℝ ↦ 1 - z * Complex.exp (-(u : ℂ)))
      (z * Complex.exp (-(t : ℂ))) t := by
    simpa using (hasDerivAt_const t (1 : ℂ)).fun_sub (hexp2.const_mul z)
  have hpow : HasDerivAt (fun u : ℝ ↦ (1 - z * Complex.exp (-(u : ℂ))) ^ (m + 1))
      (((m + 1 : ℕ) : ℂ) * (1 - z * Complex.exp (-(t : ℂ))) ^ m *
        (z * Complex.exp (-(t : ℂ)))) t := by simpa using hden'.fun_pow (m + 1)
  refine ((hexp1.const_mul c).div hpow (pow_ne_zero (m + 1) hden)).congr_deriv ?_
  have h1 : Complex.exp (-((a + (k : ℂ)) * (t : ℂ))) =
      Complex.exp (-(a + (k : ℂ)) * (t : ℂ)) := by congr 1; ring
  have h2 : Complex.exp (-((t : ℂ) * (a + ((k + 1 : ℕ) : ℂ)))) =
      Complex.exp (-(a + (k : ℂ)) * (t : ℂ)) * Complex.exp (-(t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  dsimp only [hlTerm] at *; rw [pow_succ _ m, pow_succ _ (m + 1)]
  field_simp [hden, pow_ne_zero m hden]; rw [h1, h2]; ring

private lemma exists_list_iteratedDeriv_hlKernel (z a : ℂ) (n : ℕ) :
    ∃ L : List (ℂ × ℕ × ℕ), ∀ t : ℝ, 1 - z * Complex.exp (-(t : ℂ)) ≠ 0 →
      iteratedDeriv n (hlKernel z a) t = (L.map fun p ↦ hlTerm z a p.1 p.2.1 p.2.2 t).sum := by
  induction n with
  | zero => exact ⟨[(1, 0, 0)], fun t _ ↦ by simp [iteratedDeriv_zero, hlKernel, hlTerm]⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    let step : ℂ × ℕ × ℕ → List (ℂ × ℕ × ℕ) := fun p ↦
      [(-p.1 * (a + (p.2.1 : ℂ)), p.2.1, p.2.2),
       (-p.1 * ((p.2.2 + 1 : ℕ) : ℂ) * z, p.2.1 + 1, p.2.2 + 1)]
    refine ⟨L.flatMap step, fun t ht ↦ ?_⟩
    have hU : IsOpen {u : ℝ | 1 - z * Complex.exp (-(u : ℂ)) ≠ 0} :=
      isOpen_ne.preimage (by fun_prop)
    have hev : iteratedDeriv n (hlKernel z a) =ᶠ[𝓝 t]
        fun u ↦ (L.map fun p ↦ hlTerm z a p.1 p.2.1 p.2.2 u).sum :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds ht) fun u hu ↦ hL u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hsum_deriv : HasDerivAt (fun u ↦ (L.map fun p ↦ hlTerm z a p.1 p.2.1 p.2.2 u).sum)
        ((L.map fun p ↦ hlTerm z a (-p.1 * (a + (p.2.1 : ℂ))) p.2.1 p.2.2 t +
          hlTerm z a (-p.1 * ((p.2.2 + 1 : ℕ) : ℂ) * z) (p.2.1 + 1) (p.2.2 + 1) t).sum) t := by
      clear hL hev
      induction L with
      | nil => exact hasDerivAt_const t (0 : ℂ)
      | cons p ps ihps => exact (hasDerivAt_hlTerm ht).add ihps
    rw [hsum_deriv.deriv]; clear hL hev hsum_deriv
    induction L with
    | nil => simp
    | cons p ps ihps =>
      dsimp only [step] at ihps ⊢
      rw [List.flatMap_cons, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [← ihps, add_assoc]

private lemma iteratedDeriv_hlKernel_properties {z a : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (n : ℕ) :
    (∀ t : ℝ, 0 ≤ t → ContinuousAt (iteratedDeriv n (hlKernel z a)) t) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv n (hlKernel z a) t‖ ≤ C * Real.exp (-a.re * t)) := by
  obtain ⟨L, hL⟩ := exists_list_iteratedDeriv_hlKernel z a n
  have hU : IsOpen {u : ℝ | 1 - z * Complex.exp (-(u : ℂ)) ≠ 0} := isOpen_ne.preimage (by fun_prop)
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have htU := den_ne_zero_of_nonneg hz hz1 ht
    have hdiff_sum : ContinuousAt (fun u ↦ (L.map fun p ↦ hlTerm z a p.1 p.2.1 p.2.2 u).sum) t := by
      clear hL; induction L with
      | nil => simp [continuousAt_const]
      | cons p ps ihps => exact (hasDerivAt_hlTerm htU).continuousAt.add ihps
    exact hdiff_sum.congr (Filter.eventuallyEq_of_mem (hU.mem_nhds htU) fun u hu ↦ (hL u hu).symm)
  · obtain ⟨η, hη, hη_le⟩ := exists_pos_le_norm_den hz hz1
    refine ⟨(L.map fun p ↦ ‖p.1‖ / η ^ (p.2.2 + 1)).sum,
      List.sum_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; positivity),
      fun t ht ↦ ?_⟩
    rw [hL t (den_ne_zero_of_nonneg hz hz1 ht)]; clear hL
    induction L with
    | nil => simp
    | cons p ps ihps =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ihps)
      dsimp only [hlTerm]; rw [norm_div, norm_mul, norm_pow, Complex.norm_exp]
      have hexp_le : Real.exp ((-(a + (p.2.1 : ℂ)) * (t : ℂ)).re) ≤ Real.exp (-a.re * t) :=
        Real.exp_le_exp.mpr (by
          simp only [neg_mul, neg_re, mul_re, add_re, natCast_re, ofReal_re, add_im, natCast_im,
            add_zero, ofReal_im, mul_zero, sub_zero]
          nlinarith [Nat.cast_nonneg (α := ℝ) p.2.1])
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
        (pow_pos hη _) (pow_le_pow_left₀ hη.le (hη_le t ht) (p.2.2 + 1))).trans_eq (by ring)

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * Real.exp (-α * t)) (Set.Ioi 0) := by
  have hbase := Real.GammaIntegral_convergent hσ
  have himage : (fun u : ℝ ↦ α * u) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext x; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ mul_pos hα hu,
      fun hx ↦ ⟨x / α, div_pos hx hα, mul_div_cancel₀ x hα.ne'⟩⟩
  rw [← himage] at hbase
  have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ by simpa using ((hasDerivAt_id u).const_mul α).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hα.ne' h)
    (g := fun x : ℝ ↦ Real.exp (-x) * x ^ (σ - 1))).mp hbase
  refine IntegrableOn.congr_fun (hpull.const_mul (α⁻¹ * α ^ (1 - σ))) (fun u hu ↦ ?_)
    measurableSet_Ioi
  rw [abs_of_pos hα, smul_eq_mul, Real.mul_rpow hα.le hu.le, ← neg_mul]
  have hcancel : α ^ (1 - σ) * α ^ (σ - 1) = 1 := by
    rw [← Real.rpow_add hα, show (1 - σ) + (σ - 1) = 0 by ring, Real.rpow_zero]
  have h1 : α⁻¹ * α ^ (1 - σ) * (α * (Real.exp (-α * u) * (α ^ (σ - 1) * u ^ (σ - 1)))) =
      (α⁻¹ * α) * (α ^ (1 - σ) * α ^ (σ - 1)) * (u ^ (σ - 1) * Real.exp (-α * u)) := by ring
  rw [h1, inv_mul_cancel₀ hα.ne', hcancel, one_mul, one_mul]

private lemma hasDerivAt_laplaceMellin_integral {z s a : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (ha : 0 < a.re) (N : ℕ) (hsN : 0 < (s + (N : ℂ)).re) :
    HasDerivAt
      (fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w + (N : ℂ) - 1) *
        iteratedDeriv N (hlKernel z a) t)
      (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (N : ℂ) - 1) * (Real.log t : ℂ) *
        iteratedDeriv N (hlKernel z a) t) s := by
  obtain ⟨hcont_h, C, _, hbound⟩ := iteratedDeriv_hlKernel_properties hz hz1 N
  let σ₁ : ℝ := (s + (N : ℂ)).re / 2
  let σ₂ : ℝ := (s + (N : ℂ)).re + 1
  have hσ₁ : 0 < σ₁ := half_pos hsN
  let V : Set ℂ := {w : ℂ | σ₁ < (w + (N : ℂ)).re ∧ (w + (N : ℂ)).re < σ₂}
  have hV_nhds : V ∈ 𝓝 s := IsOpen.mem_nhds
    ((isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_id.add continuous_const))).inter
      (isOpen_lt (Complex.continuous_re.comp (continuous_id.add continuous_const))
        continuous_const))
    ⟨half_lt_self hsN, by simp [σ₂]⟩
  have hF_meas : ∀ᶠ w in 𝓝 s, AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (w + (N : ℂ) - 1) * iteratedDeriv N (hlKernel z a) t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Eventually.of_forall fun w ↦ ContinuousOn.aestronglyMeasurable (fun t ht ↦
      ((Complex.continuousAt_ofReal_cpow_const t (w + (N : ℂ) - 1) (Or.inr (ne_of_gt ht))).mul
        (hcont_h t (le_of_lt ht))).continuousWithinAt) measurableSet_Ioi
  have hF_int : Integrable
      (fun t : ℝ ↦ (t : ℂ) ^ (s + (N : ℂ) - 1) * iteratedDeriv N (hlKernel z a) t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi hsN ha).const_mul C).mono'
      hF_meas.self_of_nhds ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
    exact (mul_le_mul_of_nonneg_left (hbound t ht.le) (Real.rpow_nonneg ht.le _)).trans_eq (by ring)
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    (t : ℂ) ^ (w + (N : ℂ) - 1) * (Real.log t : ℂ) * iteratedDeriv N (hlKernel z a) t
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ContinuousOn.aestronglyMeasurable (fun t ht ↦
      (((Complex.continuousAt_ofReal_cpow_const t (s + (N : ℂ) - 1) (Or.inr (ne_of_gt ht))).mul
        (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log (ne_of_gt ht)))).mul
        (hcont_h t (le_of_lt ht))).continuousWithinAt) measurableSet_Ioi
  let dom : ℝ → ℝ := fun t ↦ C * ((2 / σ₁) * t ^ ((σ₁ / 2) - 1) * Real.exp (-a.re * t) +
    t ^ ((σ₁ + 1) - 1) * Real.exp (-a.re * t) +
    (2 / σ₁) * t ^ ((σ₂ - σ₁ / 2) - 1) * Real.exp (-a.re * t) +
    t ^ ((σ₂ + 1) - 1) * Real.exp (-a.re * t))
  have hdom_int : Integrable dom (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hsN' : 0 < s.re + (N : ℝ) := by simpa using hsN
    simpa [dom, mul_assoc] using (((((integrableOn_rpow_mul_exp_neg_mul_Ioi (half_pos hσ₁)
        ha).const_mul (2 / σ₁)).add
      (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < σ₁ + 1) ha)).add
      ((integrableOn_rpow_mul_exp_neg_mul_Ioi
        (by dsimp only [σ₁, σ₂]; linarith [hsN'] : 0 < σ₂ - σ₁ / 2) ha).const_mul (2 / σ₁))).add
      (integrableOn_rpow_mul_exp_neg_mul_Ioi
        (by dsimp only [σ₂]; linarith [hsN'] : 0 < σ₂ + 1) ha)).const_mul C
  have h_bound : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ w ∈ V, ‖F' w t‖ ≤ dom t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht; intro w hw; dsimp only [F']
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
      Real.norm_eq_abs]
    have hpow_le : t ^ ((w + (N : ℂ) - 1).re) ≤ t ^ (σ₁ - 1) + t ^ (σ₂ - 1) := by
      rw [sub_re, one_re]; by_cases ht1 : t ≤ 1
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [hw.1]))
          (Real.rpow_nonneg ht.le _)
      · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht.le _)
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hw.2]))
    have hlog_le : |Real.log t| ≤ (2 / σ₁) * t ^ (-(σ₁ / 2)) + t := by
      by_cases ht1 : t ≤ 1
      · rw [abs_of_nonpos (Real.log_nonpos ht.le ht1), ← Real.log_inv]
        have h1 : (σ₁ / 2) * Real.log t⁻¹ ≤ t ^ (-(σ₁ / 2)) := by
          rw [← Real.log_rpow (inv_pos.mpr ht), Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
          exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht _)).trans
            (sub_le_self _ zero_le_one)
        rw [show Real.log t⁻¹ = (2 / σ₁) * ((σ₁ / 2) * Real.log t⁻¹) by field_simp [hσ₁.ne']]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h1 (by positivity)) ht.le
      · rw [abs_of_pos (Real.log_pos (by linarith))]
        exact le_add_of_nonneg_of_le (by positivity)
          ((Real.log_le_sub_one_of_pos ht).trans (sub_le_self _ zero_le_one))
    have hmul := mul_le_mul hpow_le hlog_le (abs_nonneg _) (by positivity)
    refine (mul_le_mul hmul (hbound t ht.le) (norm_nonneg _) (by positivity)).trans_eq ?_
    have hrp : ∀ a b : ℝ, t ^ a * t ^ b = t ^ (a + b) := fun a b ↦ (Real.rpow_add ht a b).symm
    dsimp only [dom]
    rw [show σ₁ / 2 - 1 = σ₁ - 1 + -(σ₁ / 2) by ring, show σ₁ + 1 - 1 = σ₁ - 1 + 1 by ring,
      show σ₂ - σ₁ / 2 - 1 = σ₂ - 1 + -(σ₁ / 2) by ring, show σ₂ + 1 - 1 = σ₂ - 1 + 1 by ring,
      ← hrp, ← hrp, ← hrp, ← hrp, Real.rpow_one]; ring
  have h_diff : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ w ∈ V,
      HasDerivAt (fun ζ : ℂ ↦ (t : ℂ) ^ (ζ + (N : ℂ) - 1) * iteratedDeriv N (hlKernel z a) t)
        (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
    have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ + (N : ℂ) - 1) 1 w := by
      simpa using ((differentiableAt_id.add_const (N : ℂ)).sub_const 1).hasDerivAt
    have hpow : HasDerivAt (fun ζ : ℂ ↦ (t : ℂ) ^ (ζ + (N : ℂ) - 1))
        ((t : ℂ) ^ (w + (N : ℂ) - 1) * (Real.log t : ℂ)) w := by
      simpa [(Complex.ofReal_log ht.le).symm] using
        h1.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
    exact hpow.mul_const (iteratedDeriv N (hlKernel z a) t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV_nhds hF_meas hF_int hF'_meas
    h_bound hdom_int h_diff).2

/-- **Parametric Laplace–Mellin $s$-derivative of `Complex.hurwitzLerchPhi` (`N`-fold IBP form)**:
for $\|z\| \le 1$, $z \ne 1$, $\mathrm{Re}(a) > 0$, and $\mathrm{Re}(s + N) > 0$, differentiating
the integrated representation yields the logarithmic Laplace–Mellin formula with digamma shift. -/
theorem hasDerivAt_hurwitzLerchPhi_snd {z s a : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (ha : 0 < a.re) {N : ℕ} (hN : 0 < (s + (N : ℂ)).re) :
    HasDerivAt (fun w ↦ hurwitzLerchPhi z w a)
      ((-1 : ℂ) ^ N * (Complex.Gamma (s + (N : ℂ)))⁻¹ *
          (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (N : ℂ) - 1) * (Real.log t : ℂ) *
            iteratedDeriv N (fun u : ℝ ↦ Complex.exp (-a * (u : ℂ)) /
              (1 - z * Complex.exp (-(u : ℂ)))) t) -
        Complex.digamma (s + (N : ℂ)) * hurwitzLerchPhi z s a) s := by
  have hnotneg : ∀ m : ℕ, s + (N : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp only [add_re, natCast_re, neg_re] at hre
    have hN' : 0 < s.re + (N : ℝ) := by simpa using hN
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG_ne : Complex.Gamma (s + (N : ℂ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hN
  have hG_deriv : HasDerivAt (fun w : ℂ ↦ Complex.Gamma (w + (N : ℂ)))
      (deriv Complex.Gamma (s + (N : ℂ))) s :=
    ((Complex.differentiableAt_Gamma _ hnotneg).hasDerivAt.comp s
      ((hasDerivAt_id s).add_const (N : ℂ))).congr_deriv (by simp)
  have hG_inv : HasDerivAt (fun w : ℂ ↦ (Complex.Gamma (w + (N : ℂ)))⁻¹)
      (-(Complex.Gamma (s + (N : ℂ)))⁻¹ * Complex.digamma (s + (N : ℂ))) s := by
    refine hG_deriv.inv hG_ne |>.congr_deriv ?_
    rw [Complex.digamma_def, logDeriv_apply]; field_simp [hG_ne]
  have hprod := (hG_inv.const_mul ((-1 : ℂ) ^ N)).mul
    (hasDerivAt_laplaceMellin_integral hz hz1 ha N hN)
  have hev : (fun w : ℂ ↦ (-1 : ℂ) ^ N * (Complex.Gamma (w + (N : ℂ)))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w + (N : ℂ) - 1) *
        iteratedDeriv N (hlKernel z a) t) =ᶠ[𝓝 s] fun w ↦ hurwitzLerchPhi z w a :=
    Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_id.add continuous_const))).mem_nhds hN)
      fun _ hw ↦ (hurwitzLerchPhi_eq_iteratedDeriv_integral hz hz1 ha hw).symm
  refine (hprod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [hurwitzLerchPhi_eq_iteratedDeriv_integral hz hz1 ha hN]
  have hker : hlKernel z a = fun u : ℝ ↦
      Complex.exp (-a * (u : ℂ)) / (1 - z * Complex.exp (-(u : ℂ))) := rfl
  rw [hker]
  ring

/-- **Parametric Laplace–Mellin $s$-derivative of `Complex.hurwitzLerchPhi` on
$\mathrm{Re}(s) > 0$**: for $\|z\| \le 1$, $z \ne 1$, $\mathrm{Re}(a) > 0$, and
$\mathrm{Re}(s) > 0$, differentiating
$\Phi(z, s, a) = \Gamma(s)^{-1} \int_0^\infty t^{s-1} \frac{e^{-at}}{1 - z e^{-t}}\,dt$. -/
theorem hasDerivAt_hurwitzLerchPhi_snd_of_re_pos {z s a : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (ha : 0 < a.re) (hs : 0 < s.re) :
    HasDerivAt (fun w ↦ hurwitzLerchPhi z w a)
      ((Complex.Gamma s)⁻¹ *
          (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (Real.log t : ℂ) *
            (Complex.exp (-a * (t : ℂ)) / (1 - z * Complex.exp (-(t : ℂ))))) -
        Complex.digamma s * hurwitzLerchPhi z s a) s := by
  simpa [iteratedDeriv_zero] using
    hasDerivAt_hurwitzLerchPhi_snd hz hz1 ha (N := 0) (by simpa using hs)

end HurwitzLerchPhiDerivative

section FourthRootAndLogGamma

private lemma add_nat_div_four_re_pos {u : ℂ} (hu : 0 < u.re) (r : ℕ) :
    0 < ((u + (r : ℂ)) / 4).re := by
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
  simp; linarith [Nat.cast_nonneg (α := ℝ) r]

private lemma hurwitzLerchPhi_pow_four_eq_aux {ε s u : ℂ} (hε_norm : ‖ε‖ ≤ 1) (hε_ne : ε ≠ 1)
    (hε4 : ε ^ 4 = 1) (hs : s ≠ 1) (hu : 0 < u.re) :
    hurwitzLerchPhi ε s u = (4 : ℂ) ^ (-s) *
      (HurwitzZeta.complexHurwitzZeta s (u / 4) +
        ε * HurwitzZeta.complexHurwitzZeta s ((u + 1) / 4) +
        ε ^ 2 * HurwitzZeta.complexHurwitzZeta s ((u + 2) / 4) +
        ε ^ 3 * HurwitzZeta.complexHurwitzZeta s ((u + 3) / 4)) := by
  let U : Set ℂ := {(1 : ℂ)}ᶜ
  have hU_conn : IsPreconnected U := (isConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 1).isPreconnected
  let f : ℕ → ℂ → ℂ := fun r w ↦ HurwitzZeta.complexHurwitzZeta w ((u + (r : ℂ)) / 4)
  have h_lhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ hurwitzLerchPhi ε w u) U :=
    ((differentiable_hurwitzLerchPhi_snd hε_norm hε_ne hu).differentiableOn.analyticOnNhd
      isOpen_univ).mono (Set.subset_univ _)
  have h_rhs_f : AnalyticOnNhd ℂ (fun w : ℂ ↦ (4 : ℂ) ^ (-w) *
      (f 0 w + ε * f 1 w + ε ^ 2 * f 2 w + ε ^ 3 * f 3 w)) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) isOpen_compl_singleton
    have hd : ∀ r : ℕ, DifferentiableAt ℂ (f r) w := fun r ↦
      HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos (add_nat_div_four_re_pos hu r) hw
    exact ((differentiableAt_id.neg.const_cpow (Or.inl (by norm_num : (4 : ℂ) ≠ 0))).mul
      ((((hd 0).add ((hd 1).const_mul ε)).add ((hd 2).const_mul (ε ^ 2))).add
        ((hd 3).const_mul (ε ^ 3)))).differentiableWithinAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), hurwitzLerchPhi ε w u = (4 : ℂ) ^ (-w) *
      (f 0 w + ε * f 1 w + ε ^ 2 * f 2 w + ε ^ 3 * f 3 w) := by
    refine Filter.Eventually.frequently (Filter.eventually_of_mem (nhdsWithin_le_nhds
      ((isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re))) fun w hw ↦ ?_)
    have hu_ne : ∀ n : ℕ, (n : ℂ) + u ≠ 0 := fun n h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hurwitzLerchPhi_eq_hurwitzLerchZeta_of_one_lt_re hε_norm hw u,
      hurwitzLerchZeta_of_forall_add_ne_zero _ _ hu_ne]
    have hsum_all := summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re hε_norm hw hu_ne
    have hr : ∀ r : ℕ, HasSum (fun m : ℕ ↦ ε ^ (4 * m + r) / (((4 * m + r : ℕ) : ℂ) + u) ^ w)
        (((4 : ℂ) ^ (-w) * ε ^ r) * f r w) := fun r ↦ by
      refine ((HurwitzZeta.hasSum_complexHurwitzZeta_of_one_lt_re hw
        ((u + (r : ℂ)) / 4)).mul_left ((4 : ℂ) ^ (-w) * ε ^ r)).congr_fun fun m ↦ ?_
      have hsplit : ((4 * m + r : ℕ) : ℂ) + u =
          ((4 : ℝ) : ℂ) * ((m : ℂ) + (u + (r : ℂ)) / 4) := by push_cast; ring
      rw [div_eq_mul_inv, ← Complex.cpow_neg, hsplit,
        TauCeti.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 4), Complex.ofReal_ofNat, pow_add,
        pow_mul, hε4, one_pow, one_mul]; ring
    have hpart : ∀ K : ℕ, ∑ n ∈ Finset.range (4 * K), ε ^ n / ((n : ℂ) + u) ^ w =
        ∑ m ∈ Finset.range K,
          (ε ^ (4 * m + 0) / (((4 * m + 0 : ℕ) : ℂ) + u) ^ w +
            ε ^ (4 * m + 1) / (((4 * m + 1 : ℕ) : ℂ) + u) ^ w +
            ε ^ (4 * m + 2) / (((4 * m + 2 : ℕ) : ℂ) + u) ^ w +
            ε ^ (4 * m + 3) / (((4 * m + 3 : ℕ) : ℂ) + u) ^ w) := fun K ↦ by
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [show 4 * (K + 1) = (((4 * K + 1) + 1) + 1) + 1 by omega]
        simp only [Finset.sum_range_succ, ihK, add_zero]; ring
    have ht1 := (hsum_all.hasSum.tendsto_sum_nat).comp
      (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 4 h)
        fun n ↦ ⟨n, by omega⟩)
    have ht2 := (((hr 0).add (hr 1)).add (hr 2)).add (hr 3) |>.tendsto_sum_nat
    simp_rw [← hpart] at ht2
    rw [tendsto_nhds_unique ht1 ht2]; simp only [pow_zero, pow_one]; ring
  simpa [f] using h_lhs.eqOn_of_preconnected_of_frequently_eq h_rhs_f hU_conn (by simp [U]) hfreq hs

/-- **Fourth-root Hurwitz zeta decomposition at $z = \mathrm{i}$**: for $s \ne 1$ and
$\mathrm{Re}(u) > 0$, $\Phi(\mathrm{i}, s, u) = 4^{-s}\bigl(\zeta(s, u/4) +
\mathrm{i}\,\zeta(s, (u+1)/4) - \zeta(s, (u+2)/4) - \mathrm{i}\,\zeta(s, (u+3)/4)\bigr)$. -/
theorem hurwitzLerchPhi_I_eq {s u : ℂ} (hs : s ≠ 1) (hu : 0 < u.re) :
    hurwitzLerchPhi I s u = (4 : ℂ) ^ (-s) *
      (HurwitzZeta.complexHurwitzZeta s (u / 4) +
        I * HurwitzZeta.complexHurwitzZeta s ((u + 1) / 4) -
        HurwitzZeta.complexHurwitzZeta s ((u + 2) / 4) -
        I * HurwitzZeta.complexHurwitzZeta s ((u + 3) / 4)) := by
  have h := hurwitzLerchPhi_pow_four_eq_aux (ε := I) (by simp)
    (fun heq ↦ by have := congrArg Complex.im heq; simp at this) (by simp [pow_succ]) hs hu
  rw [h, Complex.I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]; ring

/-- **Fourth-root Hurwitz zeta decomposition at $z = -\mathrm{i}$**: for $s \ne 1$ and
$\mathrm{Re}(u) > 0$, $\Phi(-\mathrm{i}, s, u) = 4^{-s}\bigl(\zeta(s, u/4) -
\mathrm{i}\,\zeta(s, (u+1)/4) - \zeta(s, (u+2)/4) + \mathrm{i}\,\zeta(s, (u+3)/4)\bigr)$. -/
theorem hurwitzLerchPhi_neg_I_eq {s u : ℂ} (hs : s ≠ 1) (hu : 0 < u.re) :
    hurwitzLerchPhi (-I) s u = (4 : ℂ) ^ (-s) *
      (HurwitzZeta.complexHurwitzZeta s (u / 4) -
        I * HurwitzZeta.complexHurwitzZeta s ((u + 1) / 4) -
        HurwitzZeta.complexHurwitzZeta s ((u + 2) / 4) +
        I * HurwitzZeta.complexHurwitzZeta s ((u + 3) / 4)) := by
  have h := hurwitzLerchPhi_pow_four_eq_aux (ε := -I) (by simp)
    (fun heq ↦ by have := congrArg Complex.im heq; simp at this)
    (by rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul]; simp [pow_succ]) hs hu
  rw [h, neg_sq, Complex.I_sq,
    show (-I : ℂ) ^ 3 = I by rw [pow_succ, neg_sq, Complex.I_sq]; ring]; ring

private lemma hasDerivAt_hurwitzLerchPhi_pm_I_zero_aux {ε u : ℂ} (hε_norm : ‖ε‖ ≤ 1)
    (hε_ne : ε ≠ 1) (hε4 : ε ^ 4 = 1) (hε2 : ε ^ 2 = -1) (hu : 0 < u.re) :
    HasDerivAt (fun w ↦ hurwitzLerchPhi ε w u)
      ((TauCeti.logGamma (u / 4) - TauCeti.logGamma ((u + 2) / 4) - Complex.log 2) +
        ε * (TauCeti.logGamma ((u + 1) / 4) - TauCeti.logGamma ((u + 3) / 4) - Complex.log 2))
      0 := by
  let f : ℕ → ℂ → ℂ := fun r w ↦ HurwitzZeta.complexHurwitzZeta w ((u + (r : ℂ)) / 4)
  let G : ℂ → ℂ := fun w ↦ f 0 w + ε * f 1 w - f 2 w - ε * f 3 w
  have hd : ∀ r : ℕ, HasDerivAt (f r)
      (TauCeti.logGamma ((u + (r : ℂ)) / 4) - (1 / 2 : ℂ) * Complex.log (2 * Real.pi)) 0 :=
    fun r ↦ HurwitzZeta.hasDerivAt_complexHurwitzZeta_zero_eq_logGamma
      (add_nat_div_four_re_pos hu r)
  have hG_deriv : HasDerivAt G
      (TauCeti.logGamma (u / 4) - TauCeti.logGamma ((u + 2) / 4) +
        ε * (TauCeti.logGamma ((u + 1) / 4) - TauCeti.logGamma ((u + 3) / 4))) 0 := by
    refine ((((hd 0).add ((hd 1).const_mul ε)).sub (hd 2)).sub
      ((hd 3).const_mul ε)).congr_deriv ?_
    simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  have h4_deriv : HasDerivAt (fun w : ℂ ↦ (4 : ℂ) ^ (-w)) (-Complex.log 4) 0 := by
    simpa using (hasDerivAt_neg (0 : ℂ)).const_cpow (Or.inl (by norm_num : (4 : ℂ) ≠ 0))
  have hlog4 : Complex.log (4 : ℂ) = 2 * Complex.log 2 := by
    rw [show (4 : ℂ) = ((2 ^ 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
      Real.log_pow, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]; simp
  have hG0 : G 0 = (1 + ε) / 2 := by
    dsimp only [G, f]; simp only [HurwitzZeta.complexHurwitzZeta_zero_left]; ring
  have hev : (fun w ↦ (4 : ℂ) ^ (-w) * G w) =ᶠ[𝓝 0] fun w ↦ hurwitzLerchPhi ε w u :=
    Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds (by norm_num : (0 : ℂ) ≠ 1))
      fun w hw ↦ by
        dsimp only [G, f]
        rw [hurwitzLerchPhi_pow_four_eq_aux hε_norm hε_ne hε4 hw hu, hε2,
          show ε ^ 3 = -ε by rw [pow_succ, hε2]; ring]
        simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  refine ((h4_deriv.mul hG_deriv).congr_deriv ?_).congr_of_eventuallyEq hev.symm
  simp only [neg_zero, cpow_zero, one_mul, hG0, hlog4]; ring

/-- **Derivative of $\Phi(\mathrm{i}, s, u)$ at $s = 0$ (`HasDerivAt` form)**. -/
theorem hasDerivAt_hurwitzLerchPhi_I_zero {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt (fun w ↦ hurwitzLerchPhi I w u)
      ((TauCeti.logGamma (u / 4) - TauCeti.logGamma ((u + 2) / 4) - Complex.log 2) +
        I * (TauCeti.logGamma ((u + 1) / 4) - TauCeti.logGamma ((u + 3) / 4) - Complex.log 2))
      0 :=
  hasDerivAt_hurwitzLerchPhi_pm_I_zero_aux (by simp)
    (fun heq ↦ by have := congrArg Complex.im heq; simp at this)
    (by simp [pow_succ]) Complex.I_sq hu

/-- **Derivative of $\Phi(\mathrm{i}, s, u)$ at $s = 0$ (`deriv` form)**. -/
theorem deriv_hurwitzLerchPhi_I_zero {u : ℂ} (hu : 0 < u.re) :
    deriv (fun w ↦ hurwitzLerchPhi I w u) 0 =
      (TauCeti.logGamma (u / 4) - TauCeti.logGamma ((u + 2) / 4) - Complex.log 2) +
        I * (TauCeti.logGamma ((u + 1) / 4) - TauCeti.logGamma ((u + 3) / 4) - Complex.log 2) :=
  (hasDerivAt_hurwitzLerchPhi_I_zero hu).deriv

/-- **Derivative of $\Phi(-\mathrm{i}, s, u)$ at $s = 0$ (`HasDerivAt` form)**. -/
theorem hasDerivAt_hurwitzLerchPhi_neg_I_zero {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt (fun w ↦ hurwitzLerchPhi (-I) w u)
      ((TauCeti.logGamma (u / 4) - TauCeti.logGamma ((u + 2) / 4) - Complex.log 2) -
        I * (TauCeti.logGamma ((u + 1) / 4) - TauCeti.logGamma ((u + 3) / 4) - Complex.log 2))
      0 := by
  have h := hasDerivAt_hurwitzLerchPhi_pm_I_zero_aux (ε := -I) (by simp)
    (fun heq ↦ by have := congrArg Complex.im heq; simp at this)
    (by rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul]; simp [pow_succ])
    (by rw [neg_sq, Complex.I_sq]) hu
  simpa [neg_mul, sub_eq_add_neg] using h

/-- **Derivative of $\Phi(-\mathrm{i}, s, u)$ at $s = 0$ (`deriv` form)**. -/
theorem deriv_hurwitzLerchPhi_neg_I_zero {u : ℂ} (hu : 0 < u.re) :
    deriv (fun w ↦ hurwitzLerchPhi (-I) w u) 0 =
      (TauCeti.logGamma (u / 4) - TauCeti.logGamma ((u + 2) / 4) - Complex.log 2) -
        I * (TauCeti.logGamma ((u + 1) / 4) - TauCeti.logGamma ((u + 3) / 4) - Complex.log 2) :=
  (hasDerivAt_hurwitzLerchPhi_neg_I_zero hu).deriv

private lemma logGamma_ofReal_sub_sub_log_two {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    TauCeti.logGamma (p : ℂ) - TauCeti.logGamma (q : ℂ) - Complex.log 2 =
      (Real.log (Real.Gamma p / (2 * Real.Gamma q)) : ℂ) := by
  rw [TauCeti.logGamma_ofReal hp, TauCeti.logGamma_ofReal hq, show Complex.log 2 = (Real.log 2 : ℂ)
      by simp, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Real.log_div (Real.Gamma_pos_of_pos hp).ne' (by positivity),
    Real.log_mul two_ne_zero (Real.Gamma_pos_of_pos hq).ne']
  congr 1; ring

private lemma logGamma_ofReal_quarter_pair {x : ℝ} (hx : 0 < x) :
    TauCeti.logGamma ((x : ℂ) / 4) - TauCeti.logGamma (((x : ℂ) + 2) / 4) - Complex.log 2 =
      (Real.log (Real.Gamma (x / 4) / (2 * Real.Gamma ((x + 2) / 4))) : ℂ) ∧
    TauCeti.logGamma (((x : ℂ) + 1) / 4) - TauCeti.logGamma (((x : ℂ) + 3) / 4) - Complex.log 2 =
      (Real.log (Real.Gamma ((x + 1) / 4) / (2 * Real.Gamma ((x + 3) / 4))) : ℂ) := by
  have h1 := logGamma_ofReal_sub_sub_log_two (p := x / 4) (q := (x + 2) / 4) (by positivity)
    (by positivity)
  have h2 := logGamma_ofReal_sub_sub_log_two (p := (x + 1) / 4) (q := (x + 3) / 4) (by positivity)
    (by positivity)
  push_cast at h1 h2; exact ⟨h1, h2⟩

/-- **Real specialization of $\partial_s \Phi(\mathrm{i}, 0, x)$ for $x > 0$**. -/
theorem deriv_hurwitzLerchPhi_I_zero_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (fun w ↦ hurwitzLerchPhi I w (x : ℂ)) 0 =
      (Real.log (Real.Gamma (x / 4) / (2 * Real.Gamma ((x + 2) / 4))) : ℂ) +
        I * (Real.log (Real.Gamma ((x + 1) / 4) / (2 * Real.Gamma ((x + 3) / 4))) : ℂ) := by
  obtain ⟨h1, h2⟩ := logGamma_ofReal_quarter_pair hx
  rw [deriv_hurwitzLerchPhi_I_zero (by simpa using hx), h1, h2]

/-- **Real specialization of $\partial_s \Phi(-\mathrm{i}, 0, x)$ for $x > 0$**. -/
theorem deriv_hurwitzLerchPhi_neg_I_zero_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (fun w ↦ hurwitzLerchPhi (-I) w (x : ℂ)) 0 =
      (Real.log (Real.Gamma (x / 4) / (2 * Real.Gamma ((x + 2) / 4))) : ℂ) -
        I * (Real.log (Real.Gamma ((x + 1) / 4) / (2 * Real.Gamma ((x + 3) / 4))) : ℂ) := by
  obtain ⟨h1, h2⟩ := logGamma_ofReal_quarter_pair hx
  rw [deriv_hurwitzLerchPhi_neg_I_zero (by simpa using hx), h1, h2]

/-- **Exponential identity for `TauCeti.logGamma` differences**: for $\mathrm{Re}(z) > 0$,
$\exp\bigl(\mathrm{logGamma}(z) - \mathrm{logGamma}(z + \tfrac{1}{2}) - \log 2\bigr) =
\frac{\Gamma(z)}{2\Gamma(z + \tfrac{1}{2})}$. -/
theorem exp_logGamma_sub_logGamma_sub_log_two {z : ℂ} (hz : 0 < z.re) :
    Complex.exp (TauCeti.logGamma z - TauCeti.logGamma (z + 1 / 2) - Complex.log 2) =
      Complex.Gamma z / (2 * Complex.Gamma (z + 1 / 2)) := by
  rw [sub_sub, Complex.exp_sub, Complex.exp_add,
    TauCeti.exp_logGamma (Complex.mem_slitPlane_iff.mpr (Or.inl hz)),
    TauCeti.exp_logGamma (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))),
    Complex.exp_log two_ne_zero, mul_comm _ (2 : ℂ)]

/-- **Exponential identity at quarter shifts $(u/4, (u+2)/4)$**. -/
theorem exp_logGamma_quarter_sub_logGamma_add_two_quarter {u : ℂ} (hu : 0 < u.re) :
    Complex.exp (TauCeti.logGamma (u / 4) - TauCeti.logGamma ((u + 2) / 4) - Complex.log 2) =
      Complex.Gamma (u / 4) / (2 * Complex.Gamma ((u + 2) / 4)) := by
  have h := exp_logGamma_sub_logGamma_sub_log_two (add_nat_div_four_re_pos hu 0)
  rw [Nat.cast_zero, add_zero, show u / 4 + 1 / 2 = (u + 2) / 4 by ring] at h; exact h

/-- **Exponential identity at quarter shifts $((u+1)/4, (u+3)/4)$**. -/
theorem exp_logGamma_add_one_quarter_sub_logGamma_add_three_quarter {u : ℂ} (hu : 0 < u.re) :
    Complex.exp (TauCeti.logGamma ((u + 1) / 4) -
        TauCeti.logGamma ((u + 3) / 4) - Complex.log 2) =
      Complex.Gamma ((u + 1) / 4) / (2 * Complex.Gamma ((u + 3) / 4)) := by
  have h := exp_logGamma_sub_logGamma_sub_log_two (add_nat_div_four_re_pos hu 1)
  rw [Nat.cast_one, show (u + 1) / 4 + 1 / 2 = (u + 3) / 4 by ring] at h; exact h

private lemma logGamma_add_one_eq_add_log {z : ℂ} (hz : 0 < z.re) :
    TauCeti.logGamma (z + 1) - TauCeti.logGamma z = Complex.log z := by
  have hf_an : AnalyticOnNhd ℂ (fun v ↦ TauCeti.logGamma (v + 1) - TauCeti.logGamma v)
      {v : ℂ | 0 < v.re} :=
    (TauCeti.analyticOnNhd_logGamma.comp (analyticOnNhd_id.add analyticOnNhd_const) fun v hv ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (by change 0 < v.re at hv; simp; linarith))).sub
      (TauCeti.analyticOnNhd_logGamma.mono fun _ hv ↦ Complex.mem_slitPlane_iff.mpr (Or.inl hv))
  have hg_an : AnalyticOnNhd ℂ Complex.log {v : ℂ | 0 < v.re} := DifferentiableOn.analyticOnNhd
    (fun _ hv ↦ (Complex.differentiableAt_log
      (Complex.mem_slitPlane_iff.mpr (Or.inl hv))).differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)
  have hfreq : ∃ᶠ v in 𝓝[≠] (1 : ℂ),
      TauCeti.logGamma (v + 1) - TauCeti.logGamma v = Complex.log v := by
    have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using continuous_ofReal.tendsto (1 : ℝ)), eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun _ hx h ↦ hx (Complex.ofReal_inj.mp (by simpa using h)))⟩
    refine htend.frequently (Filter.Eventually.frequently
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds one_pos)) fun x hx ↦ ?_))
    rw [mem_Ioi] at hx
    rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; rfl,
      TauCeti.logGamma_ofReal (by linarith), TauCeti.logGamma_ofReal hx,
      ← Complex.ofReal_log hx.le, ← Complex.ofReal_sub,
      Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
    congr 1; ring
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) hfreq hz

private lemma logGamma_sub_half_telescope {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    TauCeti.logGamma z - TauCeti.logGamma (z + 1 / 2) =
      (TauCeti.logGamma (z + (N : ℂ)) - TauCeti.logGamma (z + (N : ℂ) + 1 / 2)) +
        ∑ k ∈ Finset.range N,
          (Complex.log (z + (k : ℂ) + 1 / 2) - Complex.log (z + (k : ℂ))) := by
  induction N with
  | zero => simp
  | succ N ihN =>
    have hg1 := logGamma_add_one_eq_add_log (z := z + (N : ℂ))
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) N])
    have hg2 := logGamma_add_one_eq_add_log (z := z + (N : ℂ) + 1 / 2)
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) N])
    rw [Finset.sum_range_succ, ihN,
      show z + ((N + 1 : ℕ) : ℂ) = z + (N : ℂ) + 1 by push_cast; ring,
      show z + (N : ℂ) + 1 + 1 / 2 = z + (N : ℂ) + 1 / 2 + 1 by ring,
      eq_add_of_sub_eq hg1, eq_add_of_sub_eq hg2]; ring

private lemma arg_add_ofReal_nonneg {z : ℂ} (hz : 0 < z.re) {a : ℝ} (ha : 0 ≤ a) :
    (z + (a : ℂ)).arg = Real.arctan (z.im / (z.re + a)) := by
  have habs : |(z + (a : ℂ)).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp; linarith))
  rw [← Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2, Complex.tan_arg]; simp

private lemma abs_sum_arg_sub_le {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    |∑ k ∈ Finset.range N, ((z + (k : ℂ) + 1 / 2).arg - (z + (k : ℂ)).arg)| ≤ |z.arg| := by
  let s : ℝ := if 0 ≤ z.im then 1 else -1
  let g : ℝ → ℝ := fun t ↦ s * Real.arctan (z.im / (z.re + t))
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hg_anti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → g b ≤ g a := fun a b ha hab ↦ by
    dsimp only [g, s]; split_ifs with him
    · simpa using Real.arctan_mono (div_le_div_of_nonneg_left him (by linarith) (by linarith))
    · have h2 := Real.arctan_mono (div_le_div_of_nonneg_left (by linarith : 0 ≤ -z.im)
        (by linarith) (by linarith : z.re + a ≤ z.re + b))
      rw [neg_div, Real.arctan_neg, neg_div, Real.arctan_neg] at h2; linarith
  have hg_nonneg : ∀ a : ℝ, 0 ≤ a → 0 ≤ g a := fun a ha ↦ by
    dsimp only [g, s]; split_ifs with him
    · simpa [Real.arctan_zero] using Real.arctan_mono (div_nonneg him (by linarith : 0 ≤ z.re + a))
    · have h1 := Real.arctan_mono
        (div_nonpos_of_nonpos_of_nonneg (by linarith : z.im ≤ 0) (by linarith : 0 ≤ z.re + a))
      rw [Real.arctan_zero] at h1; linarith
  have hrewrite : s * ∑ k ∈ Finset.range N, ((z + (k : ℂ) + 1 / 2).arg - (z + (k : ℂ)).arg) =
      ∑ k ∈ Finset.range N, (g ((k : ℝ) + 1 / 2) - g (k : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := arg_add_ofReal_nonneg hz (by positivity : 0 ≤ (k : ℝ) + 1 / 2)
    have h2 := arg_add_ofReal_nonneg hz (Nat.cast_nonneg k)
    rw [show z + (((k : ℝ) + 1 / 2 : ℝ) : ℂ) = z + (k : ℂ) + 1 / 2 by push_cast; ring] at h1
    rw [show z + ((k : ℝ) : ℂ) = z + (k : ℂ) by push_cast; rfl] at h2
    dsimp only [g]; rw [h1, h2]; ring
  have hle0 : ∑ k ∈ Finset.range N, (g ((k : ℝ) + 1 / 2) - g (k : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ sub_nonpos.mpr (hg_anti (Nat.cast_nonneg k) (by linarith))
  have hge : g (N : ℝ) - g 0 ≤ ∑ k ∈ Finset.range N, (g ((k : ℝ) + 1 / 2) - g (k : ℝ)) := by
    have htele : ∑ k ∈ Finset.range N, (g ((k : ℝ) + 1) - g (k : ℝ)) = g N - g 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using Finset.sum_range_sub (fun k : ℕ ↦ g (k : ℝ)) N
    rw [← htele]; exact Finset.sum_le_sum fun k _ ↦ sub_le_sub_right
      (hg_anti (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)) _
  have hz0 : g 0 = s * z.arg := by
    simpa [g] using congrArg (s * ·) (arg_add_ofReal_nonneg hz le_rfl).symm
  calc |∑ k ∈ Finset.range N, ((z + (k : ℂ) + 1 / 2).arg - (z + (k : ℂ)).arg)|
      = |∑ k ∈ Finset.range N, (g ((k : ℝ) + 1 / 2) - g (k : ℝ))| := by
        rw [← hrewrite, abs_mul, hs_abs, one_mul]
    _ ≤ g 0 := by rw [abs_of_nonpos hle0]; linarith [hg_nonneg (N : ℝ) (Nat.cast_nonneg N)]
    _ ≤ |g 0| := le_abs_self _
    _ = |z.arg| := by rw [hz0, abs_mul, hs_abs, one_mul]

/-- **Principal-branch logarithm of the Gamma ratio**: for every $z \in \mathbb{C}$ with
$\mathrm{Re}(z) > 0$,
$\log\!\left(\frac{\Gamma(z)}{2\Gamma(z + \tfrac{1}{2})}\right) =
\mathrm{logGamma}(z) - \mathrm{logGamma}(z + \tfrac{1}{2}) - \log 2$. -/
theorem log_gamma_div_two_mul_gamma_eq_logGamma_sub {z : ℂ} (hz : 0 < z.re) :
    Complex.log (Complex.Gamma z / (2 * Complex.Gamma (z + 1 / 2))) =
      TauCeti.logGamma z - TauCeti.logGamma (z + 1 / 2) - Complex.log 2 := by
  obtain ⟨R, _, C, _, hst⟩ := Complex.exists_norm_logGamma_add_sub_logGamma_sub_le
    (by positivity : 0 < Real.pi / 4) (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi)
    (1 / 2 : ℂ)
  have hnorm_top : Tendsto (fun N : ℕ ↦ ‖z + (N : ℂ)‖) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ (le_add_of_nonneg_left hz.le).trans
      (by simpa using Complex.re_le_norm (z + (N : ℂ)))) tendsto_natCast_atTop_atTop
  have harg_top : Tendsto (fun N : ℕ ↦ |(z + (N : ℂ)).arg|) atTop (𝓝 0) := by
    have heq : ∀ N : ℕ, (z + (N : ℂ)).arg = Real.arctan (z.im / (z.re + (N : ℝ))) := fun N ↦ by
      simpa using arg_add_ofReal_nonneg hz (Nat.cast_nonneg N)
    simp_rw [heq]; rw [← abs_zero, ← Real.arctan_zero]
    exact Tendsto.abs (Real.continuous_arctan.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)))
  have hev : ∀ᶠ N : ℕ in atTop, R ≤ ‖z + (N : ℂ)‖ ∧ C / ‖z + (N : ℂ)‖ ^ 2 < Real.pi / 16 ∧
      1 / (8 * ‖z + (N : ℂ)‖) < Real.pi / 16 ∧ |(z + (N : ℂ)).arg| < Real.pi / 4 :=
    (hnorm_top.eventually_ge_atTop R).and
      (((tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          hnorm_top)).eventually (gt_mem_nhds (by positivity : 0 < Real.pi / 16))).and
        (((tendsto_const_nhds.div_atTop (hnorm_top.const_mul_atTop
            (by norm_num : (0 : ℝ) < 8))).eventually (gt_mem_nhds (by positivity))).and
          (harg_top.eventually (gt_mem_nhds (by positivity)))))
  obtain ⟨N, hR_le, hC_lt, h8_lt, harg_lt⟩ := hev.exists
  let s : ℂ := z + (N : ℂ)
  have hs_re : 0 < s.re := by dsimp only [s]; simp; linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨_, _, hst_le⟩ := hst s (by
    have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re); linarith [Real.pi_pos]) hR_le
  have htail_im : |(TauCeti.logGamma s - TauCeti.logGamma (s + 1 / 2)).im| < Real.pi / 4 := by
    let err : ℂ := TauCeti.logGamma (s + 1 / 2) - TauCeti.logGamma s -
      (1 / 2 : ℂ) * Complex.log s - (1 / 2 : ℂ) * ((1 / 2 : ℂ) - 1) / (2 * s)
    have hsplit : TauCeti.logGamma s - TauCeti.logGamma (s + 1 / 2) =
        -err - (1 / 2 : ℂ) * Complex.log s - (1 / 2 : ℂ) * ((1 / 2 : ℂ) - 1) / (2 * s) := by
      dsimp only [err]; ring
    have hq_im : |((1 / 2 : ℂ) * ((1 / 2 : ℂ) - 1) / (2 * s)).im| ≤ 1 / (8 * ‖s‖) := by
      refine (Complex.abs_im_le_norm _).trans_eq ?_
      rw [show (1 / 2 : ℂ) * ((1 / 2 : ℂ) - 1) = -(1 / 4 : ℂ) by ring, norm_div, norm_neg,
        norm_mul]; norm_num; ring
    have hlog_im : |((1 / 2 : ℂ) * Complex.log s).im| = (1 / 2 : ℝ) * |s.arg| := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im, ofReal_re,
        ofReal_im, zero_mul, add_zero, Complex.log_im, abs_mul, abs_of_pos (by positivity)]
    rw [hsplit, sub_im, sub_im, neg_im]
    calc |(-err.im - ((1 / 2 : ℂ) * Complex.log s).im) -
            ((1 / 2 : ℂ) * ((1 / 2 : ℂ) - 1) / (2 * s)).im|
        ≤ |-err.im| + |((1 / 2 : ℂ) * Complex.log s).im| +
            |((1 / 2 : ℂ) * ((1 / 2 : ℂ) - 1) / (2 * s)).im| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ C / ‖s‖ ^ 2 + (1 / 2 : ℝ) * |s.arg| + 1 / (8 * ‖s‖) := by
          rw [abs_neg, hlog_im]; gcongr; exact (Complex.abs_im_le_norm err).trans hst_le
      _ < Real.pi / 16 + (1 / 2 : ℝ) * (Real.pi / 4) + Real.pi / 16 := by gcongr
      _ = Real.pi / 4 := by ring
  have hsum_im : |(∑ k ∈ Finset.range N,
      (Complex.log (z + (k : ℂ) + 1 / 2) - Complex.log (z + (k : ℂ)))).im| < Real.pi / 2 := by
    rw [show (∑ k ∈ Finset.range N,
        (Complex.log (z + (k : ℂ) + 1 / 2) - Complex.log (z + (k : ℂ)))).im =
        ∑ k ∈ Finset.range N, ((z + (k : ℂ) + 1 / 2).arg - (z + (k : ℂ)).arg) by
      simp [Complex.log_im]]
    exact (abs_sum_arg_sub_le hz N).trans_lt (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hlog2_im : (Complex.log (2 : ℂ)).im = 0 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log zero_le_two, Complex.ofReal_im]
  have him_lt : |(TauCeti.logGamma z - TauCeti.logGamma (z + 1 / 2) - Complex.log 2).im| <
      Real.pi := by
    rw [logGamma_sub_half_telescope hz N, sub_im, hlog2_im, sub_zero, add_im]
    exact (abs_add_le _ _).trans_lt (by linarith [Real.pi_pos])
  rw [← exp_logGamma_sub_logGamma_sub_log_two hz,
    Complex.log_exp (abs_lt.mp him_lt).1 (abs_lt.mp him_lt).2.le]

private lemma log_gamma_quarter_pair {u : ℂ} (hu : 0 < u.re) :
    Complex.log (Complex.Gamma (u / 4) / (2 * Complex.Gamma ((u + 2) / 4))) =
      TauCeti.logGamma (u / 4) - TauCeti.logGamma ((u + 2) / 4) - Complex.log 2 ∧
    Complex.log (Complex.Gamma ((u + 1) / 4) / (2 * Complex.Gamma ((u + 3) / 4))) =
      TauCeti.logGamma ((u + 1) / 4) - TauCeti.logGamma ((u + 3) / 4) - Complex.log 2 := by
  have h1 := log_gamma_div_two_mul_gamma_eq_logGamma_sub (add_nat_div_four_re_pos hu 0)
  have h2 := log_gamma_div_two_mul_gamma_eq_logGamma_sub (add_nat_div_four_re_pos hu 1)
  simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h1 h2
  rw [show u / 4 + 1 / 2 = (u + 2) / 4 by ring] at h1
  rw [show (u + 1) / 4 + 1 / 2 = (u + 3) / 4 by ring] at h2; exact ⟨h1, h2⟩

/-- **Logarithmic Gamma-quotient evaluation of $\partial_s \Phi(\mathrm{i}, 0, u)$**. -/
theorem deriv_hurwitzLerchPhi_I_zero_eq_log {u : ℂ} (hu : 0 < u.re) :
    deriv (fun w ↦ hurwitzLerchPhi I w u) 0 =
      Complex.log (Complex.Gamma (u / 4) / (2 * Complex.Gamma ((u + 2) / 4))) +
        I * Complex.log (Complex.Gamma ((u + 1) / 4) / (2 * Complex.Gamma ((u + 3) / 4))) := by
  obtain ⟨h1, h2⟩ := log_gamma_quarter_pair hu; rw [deriv_hurwitzLerchPhi_I_zero hu, h1, h2]

/-- **Logarithmic Gamma-quotient evaluation of $\partial_s \Phi(-\mathrm{i}, 0, u)$**. -/
theorem deriv_hurwitzLerchPhi_neg_I_zero_eq_log {u : ℂ} (hu : 0 < u.re) :
    deriv (fun w ↦ hurwitzLerchPhi (-I) w u) 0 =
      Complex.log (Complex.Gamma (u / 4) / (2 * Complex.Gamma ((u + 2) / 4))) -
        I * Complex.log (Complex.Gamma ((u + 1) / 4) / (2 * Complex.Gamma ((u + 3) / 4))) := by
  obtain ⟨h1, h2⟩ := log_gamma_quarter_pair hu; rw [deriv_hurwitzLerchPhi_neg_I_zero hu, h1, h2]

end FourthRootAndLogGamma
end Complex

section ConcreteWitnesses
namespace HurwitzZeta

/-- **Witness evaluation of $\zeta'(0, 1) = -\frac{1}{2}\log(2\pi)$**. -/
theorem deriv_complexHurwitzZeta_zero_one :
    deriv (fun w ↦ complexHurwitzZeta w 1) 0 = ((-Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) := by
  simpa [Real.Gamma_one, neg_div] using deriv_complexHurwitzZeta_zero_of_pos zero_lt_one

/-- **Witness evaluation of $\zeta'(0, 2) = -\frac{1}{2}\log(2\pi)$**. -/
theorem deriv_complexHurwitzZeta_zero_two :
    deriv (fun w ↦ complexHurwitzZeta w 2) 0 = ((-Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) := by
  simpa [Real.Gamma_two, neg_div] using deriv_complexHurwitzZeta_zero_of_pos zero_lt_two

/-- **Witness evaluation of $\zeta'(0, \tfrac{1}{2}) = -\frac{1}{2}\log 2$**. -/
theorem deriv_complexHurwitzZeta_zero_one_half :
    deriv (fun w ↦ complexHurwitzZeta w (1 / 2)) 0 = ((-Real.log 2 / 2 : ℝ) : ℂ) := by
  have h := deriv_complexHurwitzZeta_zero_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by push_cast; rfl] at h
  rw [h, Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul two_ne_zero Real.pi_ne_zero]; congr 1; ring

end HurwitzZeta

namespace Complex

private lemma deriv_hurwitzLerchPhi_two_witness (ε : ℂ) (hε : ε = I ∨ ε = -I) :
    deriv (fun w ↦ hurwitzLerchPhi ε w 2) 0 =
      (Real.log (Real.sqrt Real.pi / 2) : ℂ) -
        ε * (Real.log (Real.Gamma (1 / 4) / (2 * Real.Gamma (3 / 4))) : ℂ) := by
  have h1 : Real.log (Real.Gamma ((2 : ℝ) / 4) / (2 * Real.Gamma ((2 + 2 : ℝ) / 4))) =
      Real.log (Real.sqrt Real.pi / 2) := by
    rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 + 2 : ℝ) / 4 = 1 by norm_num,
      Real.Gamma_one_half_eq, Real.Gamma_one, mul_one]
  have h2 : Real.log (Real.Gamma ((2 + 1 : ℝ) / 4) / (2 * Real.Gamma ((2 + 3 : ℝ) / 4))) =
      -Real.log (Real.Gamma (1 / 4) / (2 * Real.Gamma (3 / 4))) := by
    rw [show (2 + 3 : ℝ) / 4 = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (2 + 1 : ℝ) / 4 = 3 / 4 by norm_num,
      show Real.Gamma (3 / 4) / (2 * ((1 / 4 : ℝ) * Real.Gamma (1 / 4))) =
        (Real.Gamma (1 / 4) / (2 * Real.Gamma (3 / 4)))⁻¹ by field_simp; ring, Real.log_inv]
  rcases hε with rfl | rfl
  · have h := deriv_hurwitzLerchPhi_I_zero_of_pos zero_lt_two
    rw [Complex.ofReal_ofNat] at h; rw [h, h1, h2, Complex.ofReal_neg]; ring
  · have h := deriv_hurwitzLerchPhi_neg_I_zero_of_pos zero_lt_two
    rw [Complex.ofReal_ofNat] at h; rw [h, h1, h2, Complex.ofReal_neg]; ring

/-- **Witness evaluation of $\partial_s \Phi(\mathrm{i}, 0, 1)$**. -/
theorem deriv_hurwitzLerchPhi_I_zero_one :
    deriv (fun w ↦ hurwitzLerchPhi I w 1) 0 =
      (Real.log (Real.Gamma (1 / 4) / (2 * Real.Gamma (3 / 4))) : ℂ) +
        I * (Real.log (Real.sqrt Real.pi / 2) : ℂ) := by
  have h := deriv_hurwitzLerchPhi_I_zero_of_pos zero_lt_one
  rw [Complex.ofReal_one] at h
  rw [h, show (1 + 2 : ℝ) / 4 = 3 / 4 by norm_num, show (1 + 1 : ℝ) / 4 = 1 / 2 by norm_num,
    show (1 + 3 : ℝ) / 4 = 1 by norm_num, Real.Gamma_one_half_eq, Real.Gamma_one, mul_one]

/-- **Witness evaluation of $\partial_s \Phi(\mathrm{i}, 0, 2)$**. -/
theorem deriv_hurwitzLerchPhi_I_zero_two :
    deriv (fun w ↦ hurwitzLerchPhi I w 2) 0 =
      (Real.log (Real.sqrt Real.pi / 2) : ℂ) -
        I * (Real.log (Real.Gamma (1 / 4) / (2 * Real.Gamma (3 / 4))) : ℂ) :=
  deriv_hurwitzLerchPhi_two_witness I (Or.inl rfl)

/-- **Witness evaluation of $\partial_s \Phi(-\mathrm{i}, 0, 2)$**. -/
theorem deriv_hurwitzLerchPhi_neg_I_zero_two :
    deriv (fun w ↦ hurwitzLerchPhi (-I) w 2) 0 =
      (Real.log (Real.sqrt Real.pi / 2) : ℂ) +
        I * (Real.log (Real.Gamma (1 / 4) / (2 * Real.Gamma (3 / 4))) : ℂ) := by
  rw [deriv_hurwitzLerchPhi_two_witness (-I) (Or.inr rfl), neg_mul, sub_neg_eq_add]

end Complex
end ConcreteWitnesses
