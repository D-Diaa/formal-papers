module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
public import PaperLib.NumberTheory.JensenPolynomial.DifferentialOperator
public import PaperLib.NumberTheory.JensenPolynomial.XiMoments

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Low-Height Positivity of $\xi(s)$, Sector Differential Operators, and Hurwitz Closedness

This module establishes the low-height strip positivity of the Riemann $\xi$-function and the
sector-rooted polynomial differential operator machinery underlying unconditional hyperbolicity of
Jensen polynomials:

1. **Unconditional Low-Height Strip Positivity (`re_riemannXi_pos_of_strip_low_height`,
   `four_lt_abs_im_zetaZeroVal`)**:
   Using $\xi(2) = \pi / 6$, $\xi(1) = 1 / 2$, and the convexity bound
   $(\log x)^2 \le x + x^{-2} - 1 - x^{-1}$ ($x \ge 1$), we prove $\mathrm{Re}\,\xi(s) > 0$ for all
   $s \in \mathbb{C}$ with $0 \le \mathrm{Re}\,s \le 1$ and $|\mathrm{Im}\,s| \le 4$. Hence every
   nontrivial zero $\rho$ of $\zeta(s)$ satisfies $|\mathrm{Im}\,\rho| > 4$ unconditionally.
2. **Sector-Rooted Differential Operators (`Polynomial.polyDiffOp`,
   `Polynomial.isHyperbolic_polyDiffOp_of_sector_roots`)**:
   Combining Gauss--Lucas on the convex cone
   $C_\kappa = \{w \in \mathbb{C} \mid \mathrm{Re}\,w < 0 \wedge |\mathrm{Im}\,w| \le
   \kappa (-\mathrm{Re}\,w)\}$ with real linear and conjugate-quadratic factorization, the
   Hermite--Poulain operator (`IsHyperbolic.linDiffOp`), and Benz's theorem
   (`IsHyperbolic.quadDiffOp`), we prove that $P^{(n)}(d/dX) X^d$ is hyperbolic whenever all complex
   roots of $P \in \mathbb{R}[X]$ lie in $C_\kappa$ with $(1 + \kappa^2)^{-1} \ge 1 - 1/d$.
3. **Closedness of `IsHyperbolic` (`Polynomial.isHyperbolic_of_tendsto_coeff`)**:
   Via Hurwitz's theorem on the upper half-plane, coefficientwise limits of hyperbolic polynomials
   of bounded degree that remain nonzero are hyperbolic.

## Main declarations

* `riemannXi_two_eq_pi_div_six`, `integral_log_sq_mul_riemannXiKernel_le`,
  `re_riemannXi_pos_of_strip_low_height`, `four_lt_abs_im_zetaZeroVal`.
* `Polynomial.derivEnd`, `Polynomial.polyDiffOp`,
  `Polynomial.polyDiffOp_derivative_iterate_X_pow`,
  `Polynomial.isHyperbolic_polyDiffOp_of_sector_roots`,
  `Polynomial.derivative_iterate_ne_zero_of_le_natDegree`,
  `Polynomial.sector_roots_derivative_iterate`,
  `Polynomial.isHyperbolic_of_tendsto_coeff`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Polynomial ComplexConjugate

/-! ### 1. Exact Value $\xi(2) = \pi / 6$ and Low-Height Positivity of $\mathrm{Re}\,\xi(s)$ -/

/-- Exact value $\xi(2) = \pi / 6$, deduced from $\zeta(2) = \pi^2 / 6$. -/
theorem riemannXi_two_eq_pi_div_six : riemannXi 2 = (Real.pi : ℂ) / 6 := by
  have hsneg : ∀ n : ℕ, (2 : ℂ) / 2 ≠ -(n : ℂ) := by
    intro n h
    have hre := congrArg Complex.re h
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [riemannXi_eq_mul_Gamma_mul_riemannZeta two_ne_zero (by norm_num) hsneg, riemannZeta_two]
  have h1 : (1 : ℂ) + (2 : ℂ) / 2 = (1 : ℕ) + 1 := by norm_num
  have hG : Complex.Gamma (1 + (2 : ℂ) / 2) = 1 := by
    rw [h1, Complex.Gamma_nat_eq_factorial]
    norm_num
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpow : (Real.pi : ℂ) ^ (-(2 : ℂ) / 2) = (Real.pi : ℂ)⁻¹ := by
    rw [show -(2 : ℂ) / 2 = (-1 : ℤ) by norm_num, Complex.cpow_intCast, zpow_neg_one]
  rw [hG, hpow]
  field_simp [hpi_ne]
  ring

/-- Elementary convexity inequality $(\log x)^2 \le x + x^{-2} - 1 - x^{-1}$ for all $x \ge 1$. -/
private lemma log_sq_le_rpow_combo {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ x + x ^ (-2 : ℝ) - 1 - x ^ (-1 : ℝ) := by
  set u : ℝ := Real.log x
  have hu : 0 ≤ u := Real.log_nonneg hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let g : ℝ → ℝ := fun t ↦ Real.exp t + Real.exp (-2 * t) - 1 - Real.exp (-t) - t ^ 2
  let dg : ℝ → ℝ := fun t ↦ Real.exp t - 2 * Real.exp (-2 * t) + Real.exp (-t) - 2 * t
  let ddg : ℝ → ℝ := fun t ↦ Real.exp t + 4 * Real.exp (-2 * t) - Real.exp (-t) - 2
  have hderiv_g : ∀ t : ℝ, HasDerivAt g (dg t) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2 * 1)) t :=
      (Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2))
    have h3 : HasDerivAt (fun s ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    have hsum := (((h1.add h2).sub (hasDerivAt_const t (1 : ℝ))).sub h3).sub h4
    refine hsum.congr_deriv ?_
    dsimp [dg]
    ring
  have hderiv_dg : ∀ t : ℝ, HasDerivAt dg (ddg t) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s ↦ 2 * Real.exp (-2 * s)) (2 * (Real.exp (-2 * t) * (-2 * 1))) t :=
      ((Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2))).const_mul 2
    have h3 : HasDerivAt (fun s ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have h4 : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
    have hsum := ((h1.sub h2).add h3).sub h4
    refine hsum.congr_deriv ?_
    dsimp [ddg]
    ring
  have hddg_nn : ∀ t : ℝ, 0 ≤ ddg t := by
    intro t
    dsimp only [ddg]
    set y : ℝ := Real.exp (-t)
    have hy_pos : 0 < y := Real.exp_pos (-t)
    have hexp_t : Real.exp t = y⁻¹ := by
      dsimp only [y]; rw [Real.exp_neg, inv_inv]
    have hexp_2t : Real.exp (-2 * t) = y ^ 2 := by
      dsimp only [y]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp_t, hexp_2t]
    have hid : y⁻¹ + 4 * y ^ 2 - y - 2 = ((2 * y - 1) ^ 2 * (y + 3 / 4) + 1 / 4) / y := by
      field_simp [hy_pos.ne']
      ring
    rw [hid]
    exact div_nonneg (by positivity) hy_pos.le
  have hmono_dg : MonotoneOn dg (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv_dg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv_dg t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hderiv_dg t).deriv]
    exact hddg_nn t
  have hdg_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ dg t := by
    intro t ht
    have h0 : dg 0 = 0 := by simp [dg]; ring
    rw [← h0]
    exact hmono_dg (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hmono_g : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv_g t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv_g t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hderiv_g t).deriv]
    exact hdg_nn t (interior_subset ht)
  have hg_u : 0 ≤ g u := by
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hmono_g (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  dsimp only [g, u] at hg_u
  have he1 : Real.exp (Real.log x) = x := Real.exp_log hx0
  have he2 : Real.exp (-2 * Real.log x) = x ^ (-2 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; ring
  have he3 : Real.exp (-Real.log x) = x ^ (-1 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; ring
  rw [he1, he2, he3] at hg_u
  linarith

/-- Analytic upper bound $\int_1^\infty (\log x)^2 \Phi(x)\,dx \le \frac{\pi}{6} - \frac{1}{2}$. -/
theorem integral_log_sq_mul_riemannXiKernel_le :
    ∫ x in Ioi (1 : ℝ), (Real.log x) ^ 2 * riemannXiKernel x ≤ Real.pi / 6 - 1 / 2 := by
  have hsub_Ioi : Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun _ (hx : 1 < _) ↦ zero_lt_one.trans hx
  have hint_c : ∀ s : ℝ, IntegrableOn
      (fun x : ℝ ↦ ((x : ℂ) ^ ((s : ℂ) - 1) + (x : ℂ) ^ (-(s : ℂ))) * (riemannXiKernel x : ℂ))
      (Ioi (1 : ℝ)) := by
    intro s
    have h1 := (integrableOn_cpow_mul_riemannXiKernel (s : ℂ)).mono_set hsub_Ioi
    have h2 := (integrableOn_cpow_mul_riemannXiKernel (1 - (s : ℂ))).mono_set hsub_Ioi
    refine (h1.add h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    rw [show (1 : ℂ) - (s : ℂ) - 1 = -(s : ℂ) by ring, add_mul]
  have hpt_re : ∀ (s : ℝ) {x : ℝ}, 1 < x →
      (((x : ℂ) ^ ((s : ℂ) - 1) + (x : ℂ) ^ (-(s : ℂ))) * (riemannXiKernel x : ℂ)).re =
        (x ^ (s - 1) + x ^ (-s)) * riemannXiKernel x := by
    intro s x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have h1 : (x : ℂ) ^ ((s : ℂ) - 1) = ((x ^ (s - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx0.le]
    have h2 : (x : ℂ) ^ (-(s : ℂ)) = ((x ^ (-s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_cpow hx0.le]
    rw [h1, h2, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_s : ∀ s : ℝ,
      IntegrableOn (fun x : ℝ ↦ (x ^ (s - 1) + x ^ (-s)) * riemannXiKernel x) (Ioi (1 : ℝ)) := by
    intro s
    have hre : IntegrableOn
        (fun x : ℝ ↦
          (((x : ℂ) ^ ((s : ℂ) - 1) + (x : ℂ) ^ (-(s : ℂ))) * (riemannXiKernel x : ℂ)).re)
        (Ioi (1 : ℝ)) := Complex.reCLM.integrable_comp (hint_c s)
    exact hre.congr_fun (fun x (hx : 1 < x) ↦ hpt_re s hx) measurableSet_Ioi
  have hval_s : ∀ s : ℝ,
      (riemannXi (s : ℂ)).re =
        ∫ x in Ioi (1 : ℝ), (x ^ (s - 1) + x ^ (-s)) * riemannXiKernel x := by
    intro s
    have hC := congrArg Complex.re (riemannXi_eq_integral_Ioi_one (s : ℂ))
    have hre_comm : (∫ x in Ioi (1 : ℝ),
          ((x : ℂ) ^ ((s : ℂ) - 1) + (x : ℂ) ^ (-(s : ℂ))) * (riemannXiKernel x : ℂ)).re =
        ∫ x in Ioi (1 : ℝ),
          (((x : ℂ) ^ ((s : ℂ) - 1) + (x : ℂ) ^ (-(s : ℂ))) * (riemannXiKernel x : ℂ)).re :=
      (Complex.reCLM.integral_comp_comm (hint_c s)).symm
    rw [hC, hre_comm]
    exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ hpt_re s hx
  have hxi2 : (riemannXi ((2 : ℝ) : ℂ)).re = Real.pi / 6 := by
    have h := congrArg Complex.re riemannXi_two_eq_pi_div_six
    norm_num at h ⊢
    exact h
  have hxi1 : (riemannXi ((1 : ℝ) : ℂ)).re = 1 / 2 := by
    have h := congrArg Complex.re riemannXi_one
    norm_num at h ⊢
  have hdiff_int :
      ∫ x in Ioi (1 : ℝ), (x + x ^ (-2 : ℝ) - 1 - x ^ (-1 : ℝ)) * riemannXiKernel x =
        Real.pi / 6 - 1 / 2 := by
    have h2 := hval_s 2
    have h1 := hval_s 1
    have hsub := integral_sub (hint_s 2) (hint_s 1)
    have hcongr : ∫ x in Ioi (1 : ℝ),
          ((x ^ ((2 : ℝ) - 1) + x ^ (-2 : ℝ)) * riemannXiKernel x -
            (x ^ ((1 : ℝ) - 1) + x ^ (-1 : ℝ)) * riemannXiKernel x) =
        ∫ x in Ioi (1 : ℝ), (x + x ^ (-2 : ℝ) - 1 - x ^ (-1 : ℝ)) * riemannXiKernel x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      norm_num [Real.rpow_one, Real.rpow_zero]
      ring
    linarith
  have hlog_int : IntegrableOn
      (fun x : ℝ ↦ (Real.log x) ^ 2 * riemannXiKernel x) (Ioi (1 : ℝ)) := by
    have hhalf := integrableOn_log_pow_exp_mul_riemannXiKernel 2 (1 / 2)
    refine hhalf.congr_fun (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := zero_lt_one.trans hx
    dsimp only
    have hsqrt_eq : Real.exp ((1 / 2 : ℝ) * Real.log x) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]; congr 1; ring
    rw [hsqrt_eq, mul_assoc ((Real.log x) ^ 2), mul_inv_cancel₀ (Real.sqrt_pos.mpr hx0).ne',
      mul_one]
  have hmaj_int : IntegrableOn
      (fun x : ℝ ↦ (x + x ^ (-2 : ℝ) - 1 - x ^ (-1 : ℝ)) * riemannXiKernel x) (Ioi (1 : ℝ)) := by
    refine ((hint_s 2).sub (hint_s 1)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    norm_num [Real.rpow_one, Real.rpow_zero]
    ring
  rw [← hdiff_int]
  exact setIntegral_mono_on hlog_int hmaj_int measurableSet_Ioi fun x (hx : 1 < x) ↦
    mul_le_mul_of_nonneg_right (log_sq_le_rpow_combo hx.le) (riemannXiKernel_nonneg x)

private lemma riemannXi_strip_integrand_re_ge {s : ℂ}
    (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) :
    ∀ x : ℝ, 1 < x →
      (1 + x ^ (-1 : ℝ) - (s.im ^ 2 + 1 / 4) * (Real.log x) ^ 2) * riemannXiKernel x ≤
        (((x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)).re) * riemannXiKernel x := by
  set σ : ℝ := s.re - 1 / 2
  set t : ℝ := s.im
  have hσ : |σ| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith⟩
  have hs_eq : s = (1 / 2 : ℂ) + (σ : ℂ) + Complex.I * (t : ℂ) := by
    apply Complex.ext <;> simp [σ, t]
  intro x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hcpow_re : ∀ (a b : ℝ),
      ((x : ℂ) ^ ((a : ℂ) + Complex.I * (b : ℂ))).re =
        x ^ a * Real.cos (b * Real.log x) := by
    intro a b
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le]
    have hexp_arg : ((Real.log x : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))) =
        ((a * Real.log x : ℝ) : ℂ) + ((b * Real.log x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp_arg, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im]
    rw [Real.rpow_def_of_pos hx0, mul_comm a (Real.log x)]
  have hs1_split : s - 1 = ((-1 / 2 + σ : ℝ) : ℂ) + Complex.I * (t : ℂ) := by
    rw [hs_eq]; push_cast; ring
  have hsn_split : -s = ((-1 / 2 - σ : ℝ) : ℂ) + Complex.I * ((-t : ℝ) : ℂ) := by
    rw [hs_eq]; push_cast; ring
  have hre_sum : ((x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)).re =
      x ^ (-(1 / 2 : ℝ)) * (x ^ σ + x ^ (-σ)) * Real.cos (t * Real.log x) := by
    rw [Complex.add_re, hs1_split, hsn_split, hcpow_re, hcpow_re]
    have hcos_neg : Real.cos (-t * Real.log x) = Real.cos (t * Real.log x) := by
      rw [neg_mul, Real.cos_neg]
    have hr1 : x ^ (-1 / 2 + σ : ℝ) = x ^ (-(1 / 2 : ℝ)) * x ^ σ := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hr2 : x ^ (-1 / 2 - σ : ℝ) = x ^ (-(1 / 2 : ℝ)) * x ^ (-σ) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [hcos_neg, hr1, hr2]
    ring
  rw [hre_sum]
  refine mul_le_mul_of_nonneg_right ?_ (riemannXiKernel_nonneg x)
  have hcosh_ge : 2 ≤ x ^ σ + x ^ (-σ) := by
    have hpos_s : 0 < x ^ σ := Real.rpow_pos_of_pos hx0 σ
    have hdiv_nn : 0 ≤ (x ^ σ - 1) ^ 2 / x ^ σ := div_nonneg (sq_nonneg _) hpos_s.le
    have hid : (x ^ σ - 1) ^ 2 / x ^ σ = x ^ σ + x ^ (-σ) - 2 := by
      rw [Real.rpow_neg hx0.le σ]
      field_simp [hpos_s.ne']
      ring
    linarith
  have hcosh_le : x ^ σ + x ^ (-σ) ≤ x ^ (1 / 2 : ℝ) + x ^ (-(1 / 2 : ℝ)) := by
    have hσ_lo : -(1 / 2 : ℝ) ≤ σ := (abs_le.mp hσ).1
    have hσ_hi : σ ≤ 1 / 2 := (abs_le.mp hσ).2
    have ha : x ^ σ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le hσ_hi
    have hb : x ^ (-(1 / 2 : ℝ) - σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
    have hprod_nn : 0 ≤ (x ^ (1 / 2 : ℝ) - x ^ σ) * (1 - x ^ (-(1 / 2 : ℝ) - σ)) :=
      mul_nonneg (by linarith) (by linarith)
    have hp1 : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - σ) = x ^ (-σ) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hp2 : x ^ σ * x ^ (-(1 / 2 : ℝ) - σ) = x ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hexpand : (x ^ (1 / 2 : ℝ) - x ^ σ) * (1 - x ^ (-(1 / 2 : ℝ) - σ)) =
        x ^ (1 / 2 : ℝ) + x ^ (-(1 / 2 : ℝ)) - (x ^ σ + x ^ (-σ)) := by
      calc
        (x ^ (1 / 2 : ℝ) - x ^ σ) * (1 - x ^ (-(1 / 2 : ℝ) - σ))
          = x ^ (1 / 2 : ℝ) - x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - σ) - x ^ σ +
              x ^ σ * x ^ (-(1 / 2 : ℝ) - σ) := by ring
        _ = x ^ (1 / 2 : ℝ) + x ^ (-(1 / 2 : ℝ)) - (x ^ σ + x ^ (-σ)) := by
              rw [hp1, hp2]; ring
    linarith
  have hA_lo : 2 * x ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) * (x ^ σ + x ^ (-σ)) := by
    have hpos : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
    nlinarith
  have hA_hi : x ^ (-(1 / 2 : ℝ)) * (x ^ σ + x ^ (-σ)) ≤ 2 := by
    have hpos : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
    have hmul := mul_le_mul_of_nonneg_left hcosh_le hpos
    have hp1 : x ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hx0]; norm_num
    have hp2 : x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) = x ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hx_inv_le : x ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx.le (by norm_num)
    linarith [show x ^ (-(1 / 2 : ℝ)) * (x ^ (1 / 2 : ℝ) + x ^ (-(1 / 2 : ℝ))) =
      1 + x ^ (-1 : ℝ) by rw [mul_add, hp1, hp2]]
  have h1_sub_cos_nn : 0 ≤ 1 - Real.cos (t * Real.log x) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  have h1_sub_cos_le : 1 - Real.cos (t * Real.log x) ≤ t ^ 2 * (Real.log x) ^ 2 / 2 := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
    rw [mul_pow] at hc
    linarith
  have hsq_diff : 1 + x ^ (-1 : ℝ) - 2 * x ^ (-(1 / 2 : ℝ)) ≤ (Real.log x) ^ 2 / 4 := by
    have hid : 1 + x ^ (-1 : ℝ) - 2 * x ^ (-(1 / 2 : ℝ)) = (1 - x ^ (-(1 / 2 : ℝ))) ^ 2 := by
      have hp2 : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x ^ (-1 : ℝ) := by
        rw [sq, ← Real.rpow_add hx0]; congr 1; ring
      linear_combination -hp2
    have hlo : 0 ≤ 1 - x ^ (-(1 / 2 : ℝ)) :=
      sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hx.le (by norm_num))
    have hhi : 1 - x ^ (-(1 / 2 : ℝ)) ≤ Real.log x / 2 := by
      rw [Real.rpow_def_of_pos hx0]
      have he := Real.add_one_le_exp (Real.log x * -(1 / 2 : ℝ))
      linarith
    rw [hid]
    have hmul := mul_le_mul hhi hhi hlo (div_nonneg (Real.log_nonneg hx.le) zero_le_two)
    nlinarith
  have hprod_cos : x ^ (-(1 / 2 : ℝ)) * (x ^ σ + x ^ (-σ)) * (1 - Real.cos (t * Real.log x)) ≤
      t ^ 2 * (Real.log x) ^ 2 := by
    calc
      x ^ (-(1 / 2 : ℝ)) * (x ^ σ + x ^ (-σ)) * (1 - Real.cos (t * Real.log x))
        ≤ 2 * (t ^ 2 * (Real.log x) ^ 2 / 2) :=
          mul_le_mul hA_hi h1_sub_cos_le h1_sub_cos_nn zero_le_two
      _ = t ^ 2 * (Real.log x) ^ 2 := by ring
  linarith

/-- **Unconditional Low-Height Strip Positivity of $\mathrm{Re}\,\xi(s)$**:
For every $s \in \mathbb{C}$ with $0 \le \mathrm{Re}\,s \le 1$ and $|\mathrm{Im}\,s| \le 4$,
$$\mathrm{Re}\,\xi(s) > 0.$$ -/
theorem re_riemannXi_pos_of_strip_low_height {s : ℂ}
    (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) (ht : |s.im| ≤ 4) :
    0 < (riemannXi s).re := by
  set σ : ℝ := s.re - 1 / 2
  set t : ℝ := s.im
  have hσ : |σ| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith⟩
  have hs_eq : s = (1 / 2 : ℂ) + (σ : ℂ) + Complex.I * (t : ℂ) := by
    apply Complex.ext <;> simp [σ, t]
  have hsub_Ioi : Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun _ (hx : 1 < _) ↦ zero_lt_one.trans hx
  have hint_s : IntegrableOn
      (fun x : ℝ ↦ ((x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)) * (riemannXiKernel x : ℂ))
      (Ioi (1 : ℝ)) := by
    have h_a := (integrableOn_cpow_mul_riemannXiKernel s).mono_set hsub_Ioi
    have h_b := (integrableOn_cpow_mul_riemannXiKernel (1 - s)).mono_set hsub_Ioi
    refine (h_a.add h_b).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    rw [show 1 - s - 1 = -s by ring, add_mul]
  have hre_int : (riemannXi s).re =
      ∫ x in Ioi (1 : ℝ),
        (((x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)).re) * riemannXiKernel x := by
    have hcomm : (∫ x in Ioi (1 : ℝ),
          ((x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)) * (riemannXiKernel x : ℂ)).re =
        ∫ x in Ioi (1 : ℝ),
          (((x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)) * (riemannXiKernel x : ℂ)).re :=
      (Complex.reCLM.integral_comp_comm hint_s).symm
    rw [riemannXi_eq_integral_Ioi_one s, hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [Complex.mul_re]
  have hpt : ∀ x : ℝ, 1 < x →
      (1 + x ^ (-1 : ℝ) - (t ^ 2 + 1 / 4) * (Real.log x) ^ 2) * riemannXiKernel x ≤
        (((x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)).re) * riemannXiKernel x :=
    riemannXi_strip_integrand_re_ge h0 h1
  have hint_1c : IntegrableOn
      (fun x : ℝ ↦ ((x : ℂ) ^ ((1 : ℂ) - 1) + (x : ℂ) ^ (-(1 : ℂ))) * (riemannXiKernel x : ℂ))
      (Ioi (1 : ℝ)) := by
    have h_a := (integrableOn_cpow_mul_riemannXiKernel 1).mono_set hsub_Ioi
    have h_b := (integrableOn_cpow_mul_riemannXiKernel 0).mono_set hsub_Ioi
    refine (h_a.add h_b).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    rw [zero_sub, add_mul]
  have hpt_1c : ∀ {x : ℝ}, 1 < x →
      (((x : ℂ) ^ ((1 : ℂ) - 1) + (x : ℂ) ^ (-(1 : ℂ))) * (riemannXiKernel x : ℂ)).re =
        (1 + x ^ (-1 : ℝ)) * riemannXiKernel x := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hc1 : (x : ℂ) ^ (-1 : ℂ) = ((x ^ (-1 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.ofReal_cpow hx0.le]
    rw [sub_self, Complex.cpow_zero, hc1, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_one : IntegrableOn (fun x : ℝ ↦ (1 + x ^ (-1 : ℝ)) * riemannXiKernel x)
      (Ioi (1 : ℝ)) := by
    have hre : IntegrableOn
        (fun x : ℝ ↦
          (((x : ℂ) ^ ((1 : ℂ) - 1) + (x : ℂ) ^ (-(1 : ℂ))) * (riemannXiKernel x : ℂ)).re)
        (Ioi (1 : ℝ)) := Complex.reCLM.integrable_comp hint_1c
    exact hre.congr_fun (fun _ hx ↦ hpt_1c hx) measurableSet_Ioi
  have hval_one : ∫ x in Ioi (1 : ℝ), (1 + x ^ (-1 : ℝ)) * riemannXiKernel x = 1 / 2 := by
    have hre1 := congrArg Complex.re (riemannXi_eq_integral_Ioi_one 1)
    have hcomm : (∫ x in Ioi (1 : ℝ),
          ((x : ℂ) ^ ((1 : ℂ) - 1) + (x : ℂ) ^ (-(1 : ℂ))) * (riemannXiKernel x : ℂ)).re =
        ∫ x in Ioi (1 : ℝ),
          (((x : ℂ) ^ ((1 : ℂ) - 1) + (x : ℂ) ^ (-(1 : ℂ))) * (riemannXiKernel x : ℂ)).re :=
      (Complex.reCLM.integral_comp_comm hint_1c).symm
    have hhalf_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    rw [riemannXi_one, hhalf_re, hcomm] at hre1
    rw [hre1]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ (hpt_1c hx).symm
  have hint_log2 : IntegrableOn (fun x : ℝ ↦ (Real.log x) ^ 2 * riemannXiKernel x)
      (Ioi (1 : ℝ)) := by
    have hhalf := integrableOn_log_pow_exp_mul_riemannXiKernel 2 (1 / 2)
    refine hhalf.congr_fun (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := zero_lt_one.trans hx
    dsimp only
    have hsqrt_eq : Real.exp ((1 / 2 : ℝ) * Real.log x) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]; congr 1; ring
    rw [hsqrt_eq, mul_assoc ((Real.log x) ^ 2), mul_inv_cancel₀ (Real.sqrt_pos.mpr hx0).ne',
      mul_one]
  have hint_rhs : IntegrableOn
      (fun x : ℝ ↦ (((x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)).re) * riemannXiKernel x)
      (Ioi (1 : ℝ)) := by
    have hre : IntegrableOn
        (fun x : ℝ ↦ (((x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)) * (riemannXiKernel x : ℂ)).re)
        (Ioi (1 : ℝ)) := Complex.reCLM.integrable_comp hint_s
    exact hre.congr_fun (fun _ _ ↦ by simp [Complex.mul_re]) measurableSet_Ioi
  have hint_lhs : IntegrableOn
      (fun x : ℝ ↦ (1 + x ^ (-1 : ℝ) - (t ^ 2 + 1 / 4) * (Real.log x) ^ 2) * riemannXiKernel x)
      (Ioi (1 : ℝ)) :=
    (hint_one.sub (hint_log2.const_mul (t ^ 2 + 1 / 4))).congr_fun
      (fun x _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hint_mono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hpt
  have hlhs_eval : ∫ x in Ioi (1 : ℝ),
        (1 + x ^ (-1 : ℝ) - (t ^ 2 + 1 / 4) * (Real.log x) ^ 2) * riemannXiKernel x =
      1 / 2 - (t ^ 2 + 1 / 4) * ∫ x in Ioi (1 : ℝ), (Real.log x) ^ 2 * riemannXiKernel x := by
    have hcongr : ∫ x in Ioi (1 : ℝ),
          (1 + x ^ (-1 : ℝ) - (t ^ 2 + 1 / 4) * (Real.log x) ^ 2) * riemannXiKernel x =
        ∫ x in Ioi (1 : ℝ),
          ((1 + x ^ (-1 : ℝ)) * riemannXiKernel x -
            (t ^ 2 + 1 / 4) * ((Real.log x) ^ 2 * riemannXiKernel x)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    rw [hcongr, integral_sub hint_one (hint_log2.const_mul _), integral_const_mul, hval_one]
  have ht_sq : t ^ 2 ≤ 16 := by
    have h := sq_le_sq.mpr (show |t| ≤ |(4 : ℝ)| by simpa using ht)
    norm_num at h
    exact h
  have hlog_nn : 0 ≤ ∫ x in Ioi (1 : ℝ), (Real.log x) ^ 2 * riemannXiKernel x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      mul_nonneg (sq_nonneg _) (riemannXiKernel_nonneg x)
  have hlog_le := integral_log_sq_mul_riemannXiKernel_le
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hprod_lt : (t ^ 2 + 1 / 4) * ∫ x in Ioi (1 : ℝ), (Real.log x) ^ 2 * riemannXiKernel x <
      1 / 2 := by
    calc
      (t ^ 2 + 1 / 4) * ∫ x in Ioi (1 : ℝ), (Real.log x) ^ 2 * riemannXiKernel x
        ≤ (16 + 1 / 4) * (Real.pi / 6 - 1 / 2) :=
          mul_le_mul (by linarith) hlog_le hlog_nn (by norm_num)
      _ < (16 + 1 / 4) * (3.15 / 6 - 1 / 2) := by linarith
      _ < 1 / 2 := by norm_num
  rw [hre_int]
  linarith

/-- **Unconditional Zero-Height Lower Bound**: every nontrivial zero $\rho_i$ of $\zeta(s)$
satisfies $|\mathrm{Im}\,\rho_i| > 4$. -/
theorem four_lt_abs_im_zetaZeroVal (i : Complex.ZetaZeroIdx) :
    4 < |(Complex.zetaZeroVal i).im| := by
  by_contra hle
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hpos := re_riemannXi_pos_of_strip_low_height hstrip.1.le hstrip.2.1.le (not_lt.mp hle)
  have hzero : riemannXi (Complex.zetaZeroVal i) = 0 := by
    rw [riemannXi_def, Complex.zetaEntireCompletion_zetaZeroVal i, mul_zero]
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-! ### 2. Polynomial Differential Operators, Sector Cones, and Closedness of `IsHyperbolic` -/

namespace Polynomial

/-- The `ℝ`-linear endomorphism $D = \frac{d}{dX}$ on $\mathbb{R}[X]$. -/
noncomputable def derivEnd : Module.End ℝ ℝ[X] where
  toFun := Polynomial.derivative
  map_add' _ _ := derivative_add
  map_smul' _ _ := by simp

/-- Definitional unfolding of `Polynomial.derivEnd`. -/
theorem derivEnd_apply (P : ℝ[X]) : derivEnd P = Polynomial.derivative P := rfl

/-- **Polynomial Differential Operator** $P(D) Q = \sum_k ([X^k] P)\, Q^{(k)}$ on
$\mathbb{R}[X]$. -/
noncomputable def polyDiffOp (P Q : ℝ[X]) : ℝ[X] :=
  (aeval derivEnd P) Q

/-- Definitional unfolding of `Polynomial.polyDiffOp`. -/
theorem polyDiffOp_def (P Q : ℝ[X]) : polyDiffOp P Q = (aeval derivEnd P) Q := rfl

/-- Multiplicativity $(P_1 P_2)(D) Q = P_1(D)(P_2(D) Q)$ of `polyDiffOp`. -/
theorem polyDiffOp_mul (P₁ P₂ Q : ℝ[X]) :
    polyDiffOp (P₁ * P₂) Q = polyDiffOp P₁ (polyDiffOp P₂ Q) := by
  rw [polyDiffOp_def, map_mul]; rfl

/-- Action of a constant polynomial under `polyDiffOp`. -/
theorem polyDiffOp_C (a : ℝ) (Q : ℝ[X]) : polyDiffOp (C a) Q = C a * Q := by
  rw [polyDiffOp_def, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, smul_eq_C_mul]
  rfl

/-- Action of $X^k$ under `polyDiffOp` is $k$-fold differentiation. -/
theorem polyDiffOp_X_pow (k : ℕ) (Q : ℝ[X]) :
    polyDiffOp (X ^ k) Q = Polynomial.derivative^[k] Q := by
  induction k generalizing Q with
  | zero => simp [polyDiffOp_def]
  | succ k ih =>
    rw [pow_succ', polyDiffOp_mul, ih, polyDiffOp_def, aeval_X, derivEnd_apply,
      Function.iterate_succ_apply']

/-- `polyDiffOp` on $1 + r X$ equals the Hermite--Poulain operator `linDiffOp r`. -/
theorem polyDiffOp_lin (r : ℝ) (Q : ℝ[X]) :
    polyDiffOp (1 + C r * X) Q = linDiffOp r Q := by
  have h1 : polyDiffOp (1 + C r * X) Q = Q + polyDiffOp (C r * X) Q := by
    rw [polyDiffOp_def, map_add, map_one, LinearMap.add_apply]; rfl
  rw [h1, polyDiffOp_mul, polyDiffOp_C, show (X : ℝ[X]) = X ^ 1 by simp, polyDiffOp_X_pow,
    linDiffOp_def]
  rfl

/-- `polyDiffOp` on $1 + 2 r c X + r^2 X^2$ equals Benz's operator `quadDiffOp r c`. -/
theorem polyDiffOp_quad (r c : ℝ) (Q : ℝ[X]) :
    polyDiffOp (1 + C (2 * r * c) * X + C (r ^ 2) * X ^ 2) Q = quadDiffOp r c Q := by
  have hX1 : polyDiffOp X Q = Polynomial.derivative Q := by
    rw [polyDiffOp_def, aeval_X, derivEnd_apply]
  have hX2 : polyDiffOp (X ^ 2) Q = Polynomial.derivative (Polynomial.derivative Q) := by
    simpa [Function.iterate_succ_apply'] using polyDiffOp_X_pow 2 Q
  have hlin : polyDiffOp (1 + C (2 * r * c) * X + C (r ^ 2) * X ^ 2) Q =
      Q + polyDiffOp (C (2 * r * c) * X) Q + polyDiffOp (C (r ^ 2) * X ^ 2) Q := by
    rw [polyDiffOp_def, map_add, map_add, map_one, LinearMap.add_apply, LinearMap.add_apply]
    rfl
  rw [hlin, polyDiffOp_mul, polyDiffOp_C, hX1, polyDiffOp_mul, polyDiffOp_C, hX2, quadDiffOp_def]

/-- `polyDiffOp P` never increases `natDegree`. -/
theorem natDegree_polyDiffOp_le (P Q : ℝ[X]) : (polyDiffOp P Q).natDegree ≤ Q.natDegree := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [polyDiffOp_def, map_add, LinearMap.add_apply]
    exact (natDegree_add_le _ _).trans (max_le ih₁ ih₂)
  | monomial k a =>
    have hm : monomial k a = C a * X ^ k := C_mul_X_pow_eq_monomial.symm
    rw [hm, polyDiffOp_mul, polyDiffOp_C, polyDiffOp_X_pow]
    have hiter : ∀ m : ℕ, (Polynomial.derivative^[m] Q).natDegree ≤ Q.natDegree := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact ((natDegree_derivative_le _).trans (Nat.sub_le _ 1)).trans ihm
    exact (natDegree_C_mul_le a _).trans (hiter k)

/-- **Operator Representation of Reflected Jensen Polynomials**:
For any $P \in \mathbb{R}[X]$ and $c_k := k!\, [X^k] P$,
$$\left(P^{(n)}\!\left(\frac{d}{dX}\right)\right) X^d =
  X^d\, J_c^{d, n}\!\left(\frac{1}{X}\right) = \mathrm{reflect}\; d\; (J_c^{d, n}).$$ -/
theorem polyDiffOp_derivative_iterate_X_pow (P : ℝ[X]) (d n : ℕ) :
    polyDiffOp (Polynomial.derivative^[n] P) ((X : ℝ[X]) ^ d) =
      reflect d (jensenPoly (fun k ↦ (k.factorial : ℝ) * P.coeff k) d n) := by
  set Pn : ℝ[X] := Polynomial.derivative^[n] P
  have hPn_sum : Pn = ∑ j ∈ Finset.range (Pn.natDegree + 1), C (Pn.coeff j) * X ^ j := by
    simpa [C_mul_X_pow_eq_monomial] using Pn.as_sum_range_C_mul_X_pow
  have hmap_sum : polyDiffOp Pn ((X : ℝ[X]) ^ d) =
      ∑ j ∈ Finset.range (Pn.natDegree + 1),
        C (Pn.coeff j) * (Polynomial.derivative^[j] ((X : ℝ[X]) ^ d)) := by
    conv_lhs => rw [hPn_sum]
    rw [polyDiffOp_def, map_sum]
    have happly : ∀ (F : Finset ℕ) (g : ℕ → Module.End ℝ ℝ[X]),
        (∑ j ∈ F, g j) ((X : ℝ[X]) ^ d) = ∑ j ∈ F, g j ((X : ℝ[X]) ^ d) := by
      intro F g
      induction F using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [happly]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change polyDiffOp (C (Pn.coeff j) * X ^ j) ((X : ℝ[X]) ^ d) = _
    rw [polyDiffOp_mul, polyDiffOp_C, polyDiffOp_X_pow]
  rw [hmap_sum]
  ext m
  rw [finsetSum_coeff, coeff_reflect, coeff_jensenPoly]
  by_cases hmd : m ≤ d
  · rw [revAt_le hmd]
    have hsub_le : d - m ≤ d := Nat.sub_le d m
    simp only [hsub_le, ↓reduceIte]
    set j₀ : ℕ := d - m
    have hderiv_X : ∀ j : ℕ,
        (C (Pn.coeff j) * (Polynomial.derivative^[j] ((X : ℝ[X]) ^ d))).coeff m =
          if j = j₀ then
            Pn.coeff j₀ * ((j₀.factorial : ℝ) * (d.choose j₀ : ℝ))
          else 0 := by
      intro j
      rw [iterate_derivative_X_pow_eq_C_mul, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
      by_cases hjd : j ≤ d
      · have hiff : (m = d - j) ↔ (j = j₀) := by omega
        by_cases hjj : j = j₀
        · subst hjj
          have hm_eq : m = d - j₀ := by omega
          simp only [hm_eq, ↓reduceIte, mul_one]
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          push_cast; ring
        · have hm_ne : m ≠ d - j := fun h ↦ hjj (hiff.mp h)
          simp [hm_ne, hjj]
      · have hdesc0 : d.descFactorial j = 0 := Nat.descFactorial_of_lt (not_le.mp hjd)
        have hjj : j ≠ j₀ := by omega
        simp [hdesc0, hjj]
    simp only [hderiv_X]
    by_cases hj₀_deg : j₀ ≤ Pn.natDegree
    · rw [Finset.sum_eq_single j₀]
      · simp only [↓reduceIte, Pn, coeff_iterate_derivative, nsmul_eq_mul]
        have hdesc_n : ((j₀ + n).descFactorial n : ℝ) =
            ((n + j₀).factorial : ℝ) / (j₀.factorial : ℝ) := by
          rw [Nat.descFactorial_eq_div (Nat.le_add_left n j₀), Nat.add_sub_cancel, add_comm j₀ n]
          have hdvd : j₀.factorial ∣ (n + j₀).factorial :=
            Nat.factorial_dvd_factorial (Nat.le_add_left j₀ n)
          exact Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j₀))
        have hjf_ne : (j₀.factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j₀)
        rw [hdesc_n, add_comm j₀ n]
        field_simp [hjf_ne]
      · intro b _ hbj; simp [hbj]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀_deg)))
    · have hsum0 : (∑ x ∈ Finset.range (Pn.natDegree + 1),
          if x = j₀ then Pn.coeff j₀ * ((j₀.factorial : ℝ) * (d.choose j₀ : ℝ)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun _ ↦ ?_
        have := Finset.mem_range.mp hx
        omega
      rw [hsum0]
      have hPn0 : Pn.coeff j₀ = 0 := coeff_eq_zero_of_natDegree_lt (not_le.mp hj₀_deg)
      dsimp only [Pn] at hPn0
      rw [coeff_iterate_derivative, nsmul_eq_mul] at hPn0
      have hdesc_ne : ((j₀ + n).descFactorial n : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.le_add_left n j₀)).ne'
      have hP0 : P.coeff (n + j₀) = 0 := by
        rw [add_comm n j₀]
        exact (mul_eq_zero.mp hPn0).resolve_left hdesc_ne
      simp [j₀, hP0]
  · rw [revAt_eq_self_of_lt (not_le.mp hmd)]
    simp only [hmd, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [iterate_derivative_X_pow_eq_C_mul, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
    have hne : m ≠ d - j := by omega
    simp [hne]

private lemma exists_quad_factor_of_nonreal_sector_root
    {P : ℝ[X]} (hP0 : P ≠ 0) {κ : ℝ} {w : ℂ}
    (hw_root : (P.map (algebraMap ℝ ℂ)).IsRoot w)
    (hw_re : w.re < 0) (hw_im : |w.im| ≤ κ * (-w.re)) (him0 : w.im ≠ 0) :
    ∃ (P₁ : ℝ[X]) (r c : ℝ),
      P = (C (Complex.normSq w) * (1 + C (2 * r * c) * X + C (r ^ 2) * X ^ 2)) * P₁ ∧
      P₁ ≠ 0 ∧ P₁.natDegree < P.natDegree ∧
      0 < Complex.normSq w ∧ 1 / (1 + κ ^ 2) ≤ c ^ 2 := by
  let PC : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hconj_root : PC.IsRoot (conj w) := by
    rw [IsRoot.def]
    have h1 : eval (conj w) PC = conj (eval w PC) := by
      dsimp only [PC]
      rw [eval_map, eval_map, eval₂_eq_sum_range, eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Complex.coe_algebraMap]
    rw [h1, IsRoot.def.mp hw_root, map_zero]
  have hw_ne_conj : w ≠ conj w := fun h ↦ him0 (by
    have := congrArg Complex.im h
    simp at this
    linarith)
  let M : ℝ[X] := X ^ 2 - C (2 * w.re) * X + C (Complex.normSq w)
  have hM_monic : M.Monic := by
    dsimp only [M]
    have hdeg_rest : (-(C (2 * w.re) * X) + C (Complex.normSq w)).degree <
        ((X : ℝ[X]) ^ 2).degree := by
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_neg, degree_X_pow]
        exact (degree_C_mul_X_le _).trans_lt (by norm_num)
      · rw [degree_X_pow]
        exact degree_C_le.trans_lt (by norm_num)
    rw [sub_eq_add_neg, add_assoc]
    exact (monic_X_pow 2).add_of_left hdeg_rest
  have hMC_eq : M.map (algebraMap ℝ ℂ) = (X - C w) * (X - C (conj w)) := by
    dsimp only [M]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      map_X, map_C, Complex.coe_algebraMap]
    have hsum_w : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    have hprod_w : w * conj w = (Complex.normSq w : ℂ) := Complex.mul_conj w
    have hexp : ((X : ℂ[X]) - C w) * (X - C (conj w)) =
        X ^ 2 - C (w + conj w) * X + C (w * conj w) := by
      rw [map_add, map_mul]
      ring
    rw [hexp, hsum_w, hprod_w]
  have hMC_dvd : M.map (algebraMap ℝ ℂ) ∣ PC := by
    rw [hMC_eq]
    have hdvd1 : X - C w ∣ PC := dvd_iff_isRoot.mpr hw_root
    have hdvd2 : X - C (conj w) ∣ PC := dvd_iff_isRoot.mpr hconj_root
    have hcop : IsCoprime (X - C w) (X - C (conj w)) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hw_ne_conj))
    exact hcop.mul_dvd hdvd1 hdvd2
  have hM_dvd : M ∣ P := by
    rw [← modByMonic_eq_zero_iff_dvd hM_monic]
    have hmap0 : (P %ₘ M).map (algebraMap ℝ ℂ) = 0 := by
      rw [map_modByMonic (algebraMap ℝ ℂ) hM_monic]
      exact (modByMonic_eq_zero_iff_dvd (hM_monic.map _)).mpr hMC_dvd
    exact (Polynomial.map_eq_zero_iff (RingHom.injective (algebraMap ℝ ℂ))).mp hmap0
  obtain ⟨P₁, hP_fac⟩ := hM_dvd
  have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ hP0 (by rw [hP_fac, h0, mul_zero])
  have hM_deg : M.natDegree = 2 := by
    rw [← degree_eq_iff_natDegree_eq_of_pos two_pos]
    dsimp only [M]
    have hdeg_rest : (-(C (2 * w.re) * X) + C (Complex.normSq w)).degree <
        ((X : ℝ[X]) ^ 2).degree := by
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_neg, degree_X_pow]
        exact (degree_C_mul_X_le _).trans_lt (by norm_num)
      · rw [degree_X_pow]
        exact degree_C_le.trans_lt (by norm_num)
    rw [sub_eq_add_neg, add_assoc, degree_add_eq_left_of_degree_lt hdeg_rest, degree_X_pow]
  have hdeg_P₁ : P₁.natDegree < P.natDegree := by
    have h1 := natDegree_mul hM_monic.ne_zero hP₁_ne
    rw [← hP_fac, hM_deg] at h1
    omega
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
  have hns_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw_ne
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set r : ℝ := 1 / ‖w‖
  set c : ℝ := -w.re / ‖w‖
  have hns_eq : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have hM_quad : M = C (Complex.normSq w) * (1 + C (2 * r * c) * X + C (r ^ 2) * X ^ 2) := by
    dsimp only [M, r, c]
    ext k
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one]
    rcases k with _ | _ | _ | k
    · simp
    · norm_num
      rw [hns_eq]
      field_simp [hnorm_pos.ne']
    · norm_num
      rw [hns_eq]
      field_simp [hnorm_pos.ne']
    · simp
  have hc_sq : 1 / (1 + κ ^ 2) ≤ c ^ 2 := by
    dsimp only [c]
    rw [div_pow, ← hns_eq, Complex.normSq_apply]
    have hκ_nn : 0 ≤ κ := by
      have : 0 ≤ κ * (-w.re) := (abs_nonneg w.im).trans hw_im
      exact nonneg_of_mul_nonneg_left this (neg_pos.mpr hw_re)
    have him_sq : w.im ^ 2 ≤ κ ^ 2 * w.re ^ 2 := by
      have h1 := mul_self_le_mul_self (abs_nonneg w.im) hw_im
      nlinarith [sq_abs w.im]
    have hden_pos : 0 < w.re * w.re + w.im * w.im := by
      rw [← Complex.normSq_apply]; exact hns_pos
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  exact ⟨P₁, r, c, hP_fac.trans (by rw [hM_quad]), hP₁_ne, hdeg_P₁, hns_pos, hc_sq⟩

/-- **Sector-Cone Hyperbolicity Preservation Theorem**:
Let $P \in \mathbb{R}[X]$ be nonzero and $1 - \frac{1}{d} \le \frac{1}{1 + \kappa^2}$.
If every complex root $w \in \mathbb{C}$ of $P$ satisfies $\mathrm{Re}\,w < 0$ and
$|\mathrm{Im}\,w| \le \kappa (-\mathrm{Re}\,w)$, then `polyDiffOp P Q` is hyperbolic for every
hyperbolic $Q \in \mathbb{R}[X]$ with $\deg Q \le d$. -/
theorem isHyperbolic_polyDiffOp_of_sector_roots
    {P : ℝ[X]} (hP0 : P ≠ 0) {κ : ℝ} {d : ℕ}
    (hbenz : 1 - 1 / (d : ℝ) ≤ 1 / (1 + κ ^ 2))
    (hroots : ∀ w : ℂ, aeval w P = 0 → w.re < 0 ∧ |w.im| ≤ κ * (-w.re)) :
    ∀ {Q : ℝ[X]}, Q.IsHyperbolic → Q.natDegree ≤ d → (polyDiffOp P Q).IsHyperbolic := by
  generalize hm_eq : P.natDegree = m
  induction m using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    intro Q hQ hQ_deg
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hP_C : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hm_eq
      have ha0 : P.coeff 0 ≠ 0 := fun h0 ↦ hP0 (hP_C.trans (by simp [h0]))
      rw [hP_C, polyDiffOp_C]
      refine ⟨mul_ne_zero (C_ne_zero.mpr ha0) hQ.1, fun z hz ↦ ?_⟩
      rw [map_mul, aeval_C, Complex.coe_algebraMap, mul_eq_zero] at hz
      exact hQ.2 z (hz.resolve_left (Complex.ofReal_ne_zero.mpr ha0))
    · let PC : ℂ[X] := P.map (algebraMap ℝ ℂ)
      have hPC_deg : PC.degree ≠ 0 := by
        rw [degree_map, degree_eq_natDegree hP0, hm_eq]
        exact Nat.cast_ne_zero.mpr hm_pos.ne'
      obtain ⟨w, hw_root⟩ := IsAlgClosed.exists_root PC hPC_deg
      have hw_aeval : aeval w P = 0 := by rwa [aeval_def, ← eval_map]
      obtain ⟨hw_re, hw_im⟩ := hroots w hw_aeval
      by_cases him0 : w.im = 0
      · set u : ℝ := w.re
        have hw_eq : w = (u : ℂ) := Complex.ext rfl him0
        have hu_root : P.IsRoot u := by
          rw [IsRoot.def, ← Complex.ofReal_eq_zero]
          have hmap : ((eval u P : ℝ) : ℂ) = aeval (u : ℂ) P := by
            rw [eval_eq_sum_range, aeval_def, eval₂_eq_sum_range, Complex.ofReal_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by simp [Complex.coe_algebraMap]
          rw [hmap, ← hw_eq]
          exact hw_aeval
        obtain ⟨P₁, hP_fac⟩ := dvd_iff_isRoot.mpr hu_root
        have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ hP0 (by rw [hP_fac, h0, mul_zero])
        have hdeg_P₁ : P₁.natDegree < m := by
          have h1 := natDegree_mul (X_sub_C_ne_zero u) hP₁_ne
          rw [← hP_fac, hm_eq, natDegree_X_sub_C] at h1
          omega
        have hroots_P₁ : ∀ z : ℂ, aeval z P₁ = 0 → z.re < 0 ∧ |z.im| ≤ κ * (-z.re) := by
          intro z hz
          apply hroots z
          rw [hP_fac, map_mul, hz, mul_zero]
        have hQ₁_hyp : (polyDiffOp P₁ Q).IsHyperbolic :=
          ih P₁.natDegree hdeg_P₁ hP₁_ne hroots_P₁ rfl hQ hQ_deg
        have hu_ne : u ≠ 0 := hw_re.ne
        have hlin_fac : (X : ℝ[X]) - C u = C (-u) * (1 + C (-1 / u) * X) := by
          ext k
          simp only [coeff_sub, coeff_X, coeff_C, coeff_C_mul, coeff_add, coeff_one]
          rcases k with _ | _ | k
          · simp
          · simp [mul_div_cancel₀ (-1 : ℝ) hu_ne]
          · simp
        rw [hP_fac, hlin_fac, mul_assoc, polyDiffOp_mul, polyDiffOp_C, polyDiffOp_mul,
          polyDiffOp_lin]
        have hlin_hyp : (linDiffOp (-1 / u) (polyDiffOp P₁ Q)).IsHyperbolic :=
          hQ₁_hyp.linDiffOp (-1 / u)
        refine ⟨mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr hu_ne)) hlin_hyp.1, fun z hz ↦ ?_⟩
        rw [map_mul, aeval_C, Complex.coe_algebraMap, mul_eq_zero] at hz
        exact hlin_hyp.2 z (hz.resolve_left (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hu_ne)))
      · obtain ⟨P₁, r, c, hP_quad, hP₁_ne, hdeg_P₁_P, hns_pos, hc_sq⟩ :=
          exists_quad_factor_of_nonreal_sector_root hP0 hw_root hw_re hw_im him0
        have hdeg_P₁ : P₁.natDegree < m := hm_eq ▸ hdeg_P₁_P
        have hroots_P₁ : ∀ z : ℂ, aeval z P₁ = 0 → z.re < 0 ∧ |z.im| ≤ κ * (-z.re) := by
          intro z hz; apply hroots z; rw [hP_quad, map_mul, hz, mul_zero]
        have hQ₁_hyp : (polyDiffOp P₁ Q).IsHyperbolic :=
          ih P₁.natDegree hdeg_P₁ hP₁_ne hroots_P₁ rfl hQ hQ_deg
        have hQ₁_deg : (polyDiffOp P₁ Q).natDegree ≤ d :=
          (natDegree_polyDiffOp_le P₁ Q).trans hQ_deg
        rw [hP_quad, mul_assoc, polyDiffOp_mul, polyDiffOp_C, polyDiffOp_mul, polyDiffOp_quad]
        have hquad_hyp : (quadDiffOp r c (polyDiffOp P₁ Q)).IsHyperbolic :=
          hQ₁_hyp.quadDiffOp hQ₁_deg r (hbenz.trans hc_sq)
        refine ⟨mul_ne_zero (C_ne_zero.mpr hns_pos.ne') hquad_hyp.1, fun z hz ↦ ?_⟩
        rw [map_mul, aeval_C, Complex.coe_algebraMap, mul_eq_zero] at hz
        exact hquad_hyp.2 z (hz.resolve_left (Complex.ofReal_ne_zero.mpr hns_pos.ne'))

private lemma coeff_derivative_iterate_top_ne_zero {P : ℝ[X]} (hP0 : P ≠ 0) {n : ℕ}
    (hn : n ≤ P.natDegree) :
    (Polynomial.derivative^[n] P).coeff (P.natDegree - n) ≠ 0 := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hn, ← leadingCoeff, nsmul_eq_mul]
  have hdesc : (P.natDegree.descFactorial n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
  exact mul_ne_zero hdesc (leadingCoeff_ne_zero.mpr hP0)

/-- Differentiating a nonzero real polynomial $n \le \deg P$ times yields a nonzero polynomial. -/
theorem derivative_iterate_ne_zero_of_le_natDegree {P : ℝ[X]} (hP0 : P ≠ 0) {n : ℕ}
    (hn : n ≤ P.natDegree) :
    Polynomial.derivative^[n] P ≠ 0 := by
  intro h0
  exact coeff_derivative_iterate_top_ne_zero hP0 hn (by simp [h0])

private lemma sector_roots_derivative_iterate_aux {P : ℝ[X]} (hP0 : P ≠ 0) {κ : ℝ}
    (hroots : ∀ w : ℂ, aeval w P = 0 → w.re < 0 ∧ |w.im| ≤ κ * (-w.re))
    {n : ℕ} (hn : n ≤ P.natDegree) :
    ∀ w : ℂ, aeval w (Polynomial.derivative^[n] P) = 0 →
      w.re < 0 ∧ |w.im| ≤ κ * (-w.re) := by
  have hconv : Convex ℝ {w : ℂ | w.re < 0 ∧ |w.im| ≤ κ * (-w.re)} := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    have hre_lin : (a • w₁ + b • w₂).re = a * w₁.re + b * w₂.re := by simp
    have him_lin : (a • w₁ + b • w₂).im = a * w₁.im + b * w₂.im := by simp
    refine ⟨?_, ?_⟩
    · rw [hre_lin]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab; subst hab; simp [hw₂.1]
      · have h1 : a * w₁.re < 0 := mul_neg_of_pos_of_neg ha_pos hw₁.1
        have h2 : b * w₂.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hw₂.1.le
        linarith
    · rw [him_lin, hre_lin]
      calc
        |a * w₁.im + b * w₂.im|
          ≤ |a * w₁.im| + |b * w₂.im| := abs_add_le _ _
        _ = a * |w₁.im| + b * |w₂.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (κ * (-w₁.re)) + b * (κ * (-w₂.re)) :=
            add_le_add (mul_le_mul_of_nonneg_left hw₁.2 ha)
              (mul_le_mul_of_nonneg_left hw₂.2 hb)
        _ = κ * (-(a * w₁.re + b * w₂.re)) := by ring
  induction n with
  | zero => exact hroots
  | succ k ih =>
    have hk_le : k ≤ P.natDegree := Nat.le_of_succ_le hn
    have hPk_roots := ih hk_le
    have hPk_ne : Polynomial.derivative^[k] P ≠ 0 :=
      derivative_iterate_ne_zero_of_le_natDegree hP0 hk_le
    have hPk_deg_pos : 1 ≤ (Polynomial.derivative^[k] P).natDegree := by
      have hc_ne := coeff_derivative_iterate_top_ne_zero hP0 hk_le
      have hle := le_natDegree_of_ne_zero hc_ne
      omega
    have hderiv_ne : Polynomial.derivative (Polynomial.derivative^[k] P) ≠ 0 := by
      rw [← Function.iterate_succ_apply' Polynomial.derivative k P]
      exact derivative_iterate_ne_zero_of_le_natDegree hP0 hn
    rw [Function.iterate_succ_apply']
    intro w hw
    let PkC : ℂ[X] := (Polynomial.derivative^[k] P).map (algebraMap ℝ ℂ)
    have hPkC_deg : 0 < PkC.degree := by
      rw [degree_map, degree_eq_natDegree hPk_ne]
      exact Nat.cast_pos.mpr hPk_deg_pos
    have hPkC_deriv_ne : Polynomial.derivative PkC ≠ 0 := by
      dsimp only [PkC]
      rw [derivative_map]
      exact map_ne_zero hderiv_ne
    have hw_mem : w ∈ (Polynomial.derivative PkC).rootSet ℂ := by
      rw [mem_rootSet_of_ne hPkC_deriv_ne]
      simpa [PkC, derivative_map, aeval_def, eval_map] using hw
    have hw_hull := rootSet_derivative_subset_convexHull_rootSet hPkC_deg hw_mem
    have hsub : PkC.rootSet ℂ ⊆ {z : ℂ | z.re < 0 ∧ |z.im| ≤ κ * (-z.re)} := by
      intro z hz
      rw [mem_rootSet_of_ne (map_ne_zero hPk_ne)] at hz
      exact hPk_roots z (by simpa [PkC, aeval_def, eval_map] using hz)
    exact hconv.convexHull_subset_iff.mpr hsub hw_hull

/-- Gauss--Lucas preservation of the open-left sector cone
$C_\kappa = \{w \in \mathbb{C} \mid \mathrm{Re}\,w < 0 \wedge |\mathrm{Im}\,w| \le
\kappa (-\mathrm{Re}\,w)\}$ under $n$-fold differentiation ($n \le \deg P$). -/
theorem sector_roots_derivative_iterate {P : ℝ[X]} (hP0 : P ≠ 0) {κ : ℝ}
    (hroots : ∀ w : ℂ, aeval w P = 0 → w.re < 0 ∧ |w.im| ≤ κ * (-w.re))
    {n : ℕ} (hn : n ≤ P.natDegree) {w : ℂ}
    (hw : aeval w (Polynomial.derivative^[n] P) = 0) :
    w.re < 0 ∧ |w.im| ≤ κ * (-w.re) :=
  sector_roots_derivative_iterate_aux hP0 hroots hn w hw

/-- **Closedness of `IsHyperbolic` under Coefficientwise Convergence (via Hurwitz's Theorem)**:
If $P_m \in \mathbb{R}[X]$ ($m \in \mathbb{N}$) are hyperbolic of degree $\le d$ and converge
coefficientwise to a nonzero polynomial $L \in \mathbb{R}[X]$, then $L$ is hyperbolic. -/
theorem isHyperbolic_of_tendsto_coeff {P : ℕ → ℝ[X]} {L : ℝ[X]} {d : ℕ}
    (hL0 : L ≠ 0) (hL_deg : L.natDegree ≤ d)
    (hdeg : ∀ m, (P m).natDegree ≤ d)
    (hhyp : ∀ m, (P m).IsHyperbolic)
    (hcoeff : ∀ k ≤ d, Tendsto (fun m ↦ (P m).coeff k) atTop (𝓝 (L.coeff k))) :
    L.IsHyperbolic := by
  refine ⟨hL0, fun z₀ hz₀ ↦ ?_⟩
  by_contra hzim
  let z₁ : ℂ := if 0 < z₀.im then z₀ else conj z₀
  have hz₁_im : 0 < z₁.im := by
    dsimp only [z₁]
    split_ifs with hpos
    · exact hpos
    · simp only [Complex.conj_im]
      have hlt : z₀.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzim
      linarith
  have hz₁_root : aeval z₁ L = 0 := by
    dsimp only [z₁]
    split_ifs with _
    · exact hz₀
    · have hconj : aeval (conj z₀) L = conj (aeval z₀ L) := by
        rw [aeval_def, aeval_def, eval₂_eq_sum_range, eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Complex.coe_algebraMap]
      rw [hconj, hz₀, map_zero]
  let Ω : Set ℂ := {z : ℂ | 0 < z.im}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have hΩ_conn : IsPreconnected Ω := by
    refine Convex.isPreconnected ?_
    intro u hu v hv a b ha hb hab
    change 0 < (a • u + b • v).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; rw [zero_mul, zero_add, one_mul]; exact hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu) (mul_nonneg hb (le_of_lt hv))
  have hdiff : ∀ᶠ m : ℕ in atTop, DifferentiableOn ℂ (fun z : ℂ ↦ aeval z (P m)) Ω :=
    Eventually.of_forall fun m ↦ (Polynomial.differentiable_aeval (P m)).differentiableOn
  have hconv_lu : TendstoLocallyUniformlyOn (fun m (z : ℂ) ↦ aeval z (P m))
      (fun z : ℂ ↦ aeval z L) atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ_open]
    intro K _ hK
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    set B : ℝ := max M 1
    have hB1 : 1 ≤ B := le_max_right M 1
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hden : 0 < ((d + 1 : ℕ) : ℝ) * B ^ d := by positivity
    set η : ℝ := ε / (((d + 1 : ℕ) : ℝ) * B ^ d)
    have hη : 0 < η := div_pos hε hden
    have hall : ∀ᶠ m in atTop, ∀ k ∈ Finset.range (d + 1),
        |(P m).coeff k - L.coeff k| < η := by
      rw [eventually_all_finset]
      intro k hk
      have hlim := Metric.tendsto_nhds.mp (hcoeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        η hη
      exact hlim.mono fun m hm ↦ by simpa [Real.dist_eq] using hm
    filter_upwards [hall] with m hm z hzK
    have hzB : ‖z‖ ≤ B := by
      have h1 := Metric.mem_closedBall.mp (hM hzK)
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left M 1)
    rw [dist_eq_norm]
    have hexpP : aeval z (P m) = ∑ k ∈ Finset.range (d + 1), ((P m).coeff k : ℂ) * z ^ k := by
      rw [aeval_def, eval₂_eq_sum_range' (algebraMap ℝ ℂ) (Nat.lt_succ_of_le (hdeg m))]
      simp [Complex.coe_algebraMap]
    have hexpL : aeval z L = ∑ k ∈ Finset.range (d + 1), (L.coeff k : ℂ) * z ^ k := by
      rw [aeval_def, eval₂_eq_sum_range' (algebraMap ℝ ℂ) (Nat.lt_succ_of_le hL_deg)]
      simp [Complex.coe_algebraMap]
    rw [hexpL, hexpP, ← Finset.sum_sub_distrib]
    calc
      ‖∑ k ∈ Finset.range (d + 1), (((L.coeff k : ℂ) * z ^ k) - ((P m).coeff k : ℂ) * z ^ k)‖
        ≤ ∑ k ∈ Finset.range (d + 1),
            ‖((L.coeff k : ℂ) * z ^ k) - ((P m).coeff k : ℂ) * z ^ k‖ := norm_sum_le _ _
      _ < ∑ _ ∈ Finset.range (d + 1), η * B ^ d := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) ?_
            intro k hk
            have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_sub_comm, norm_pow]
            have hpow : ‖z‖ ^ k ≤ B ^ d :=
              (pow_le_pow_left₀ (norm_nonneg z) hzB k).trans (pow_le_pow_right₀ hB1 hkd)
            calc
              |(P m).coeff k - L.coeff k| * ‖z‖ ^ k
                ≤ |(P m).coeff k - L.coeff k| * B ^ d :=
                  mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
              _ < η * B ^ d := mul_lt_mul_of_pos_right (hm k hk) (by positivity)
      _ = ε := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp only [η]
            field_simp [hden.ne']
  have hne_P : ∃ᶠ m : ℕ in atTop, ∀ z ∈ Ω, aeval z (P m) ≠ 0 :=
    (Eventually.of_forall fun m z (hz : 0 < z.im) h0 ↦ hz.ne' ((hhyp m).2 z h0)).frequently
  rcases TauCeti.hurwitz hΩ_open hΩ_conn hdiff hconv_lu hne_P with h_no_zero | h_all_zero
  · exact h_no_zero z₁ hz₁_im hz₁_root
  · let LC : ℂ[X] := L.map (algebraMap ℝ ℂ)
    have hLC_ne : LC ≠ 0 := map_ne_zero hL0
    let pts : Finset ℂ := (Finset.range (d + 1)).image (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * Complex.I)
    have hpts_card : pts.card = d + 1 := by
      dsimp only [pts]
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
        have h1 := mul_right_cancel₀ Complex.I_ne_zero hab
        have h2 : a + 1 = b + 1 := by exact_mod_cast h1
        omega), Finset.card_range]
    have hsub_roots : pts.val ⊆ LC.roots := by
      rw [Multiset.subset_iff]
      intro w hw
      have hw' : w ∈ pts := hw
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw'
      rw [mem_roots hLC_ne, IsRoot.def, eval_map, ← aeval_def]
      refine h_all_zero _ ?_
      change 0 < (((k + 1 : ℕ) : ℂ) * Complex.I).im
      simp only [Complex.mul_im, Complex.natCast_re, Complex.I_im, mul_one, Complex.natCast_im,
        Complex.I_re, mul_zero, add_zero]
      positivity
    have hcard_le : pts.card ≤ LC.natDegree := by
      calc
        pts.card ≤ Multiset.card LC.roots :=
          Multiset.card_le_card ((Multiset.le_iff_subset pts.nodup).mpr hsub_roots)
        _ ≤ LC.natDegree := card_roots' LC
    have hLC_deg : LC.natDegree ≤ d := by rw [natDegree_map]; exact hL_deg
    omega

end Polynomial
