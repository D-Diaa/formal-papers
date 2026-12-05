module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Turán's Localized Quantitative Kronecker Theorem

This module formalizes Turán's localized quantitative inhomogeneous Kronecker approximation
theorem (Turán 1959; Weber 2008; Gonek–Montgomery 2016) under standard Lean axioms via
band-limited extremal Fourier kernels and Chebyshev peak trigonometric polynomials.

Given $K \ge 1$, real frequencies $a_1, \dots, a_K \in \mathbb{R}$, inhomogeneous shifts
$x_1, \dots, x_K \in \mathbb{R}$, tolerances $\varepsilon_1, \dots, \varepsilon_K \in (0, 1/2)$,
and Turán cutoffs $M_i = \lceil \varepsilon_i^{-1} \log(K / \varepsilon_i) \rceil_+$, suppose every
nonzero integer vector $m \in \mathbb{Z}^K \setminus \{0\}$ with $|m_i| \le M_i$ satisfies
$|\sum_{i=1}^K m_i a_i| \ge \delta > 0$. Then every closed interval $[A, B]$ of length
$B - A \ge 4 / \delta$ (and every open interval $(A, B)$ of length $B - A > 4 / \delta$) contains
$\alpha$ such that $|\alpha a_i - x_i - \mathrm{round}(\alpha a_i - x_i)| \le \varepsilon_i$ for
all $1 \le i \le K$.

## Main definitions

- `PaperLib.Real.turanCutoff`: Turán's localized frequency cutoff
  $M(K, \varepsilon) = \lceil \varepsilon^{-1} \log(K / \varepsilon) \rceil_+$.
- `PaperLib.Real.turanMajorantKernel`, `PaperLib.Real.turanMinorantKernel`: band-limited Fejér
  and Beurling–Selberg majorant and minorant kernels for $[-2, 2]$ supported in Fourier space
  on $[-1, 1]$.

## Main results

- `PaperLib.Real.turanCutoff_def`, `PaperLib.Real.turanCutoff_zero_left`,
  `PaperLib.Real.turanCutoff_zero_right`, `PaperLib.Real.turanCutoff_eq_zero_of_le`,
  `PaperLib.Real.le_cast_turanCutoff`, `PaperLib.Real.cast_turanCutoff_lt_add_one`,
  `PaperLib.Real.cast_turanCutoff_lt_add_one_of_lt_half`, `PaperLib.Real.turanCutoff_pos_of_lt`,
  `PaperLib.Real.turanCutoff_pos`, `PaperLib.Real.turanCutoff_mono_left`: ceiling, positivity,
  and monotonicity API for `PaperLib.Real.turanCutoff`.
- `PaperLib.Real.one_le_turanMajorantKernel_of_mem_Icc`,
  `PaperLib.Real.turanMinorantKernel_le_one`,
  `PaperLib.Real.turanMinorantKernel_nonpos_of_two_le_abs`,
  `PaperLib.Real.integrable_turanMajorantKernel`,
  `PaperLib.Real.integrable_turanMinorantKernel`, `PaperLib.Real.integral_turanMajorantKernel`,
  `PaperLib.Real.integral_turanMinorantKernel`,
  `PaperLib.Real.integral_turanMajorantKernel_mul_cexp_eq_zero`,
  `PaperLib.Real.integral_turanMinorantKernel_mul_cexp_eq_zero`: pointwise majorization and
  minorization on $[-2, 2]$, Lebesgue integrability, total integrals, and Fourier band-limiting.
- `PaperLib.Real.localizedKronecker_fin`, `PaperLib.Real.localizedKronecker_fin_Ioo`,
  `PaperLib.Real.localizedKronecker_Icc`, `PaperLib.Real.localizedKronecker_Icc_Ioo`: Turán's
  localized quantitative Kronecker theorem on closed and open intervals for `Fin K` and
  `Finset.Icc 1 K`.
- `PaperLib.Real.exists_mem_Icc_localizedKronecker_fin_two`,
  `PaperLib.Real.not_exists_localizedKronecker_of_resonant_fin_two`,
  `PaperLib.Real.not_exists_mem_Icc_localizedKronecker_short_interval`: active `Fin 2` non-vacuity
  witness and sharpness counterexamples for $\delta > 0$ and interval length.

## References

- P. Turán, *Nachtrag zu meiner Abhandlung "On some approximative Dirichlet polynomials in the
  theory of zeta-function of Riemann"*, Acta Math. Acad. Sci. Hungar. **10** (1959), 277–298,
  `doi:10.1007/bf02024493`.
- M. Weber, *On localization in Kronecker's diophantine theorem*, Unif. Distrib. Theory **4**
  (2008), no. 1, 97–116, `arXiv:0806.3990`.
- S. M. Gonek and H. L. Montgomery, *Kronecker's approximation theorem*, Indag. Math. **27**
  (2016), no. 2, 506–523, `doi:10.1016/j.indag.2016.02.002`.
- H. L. Montgomery, *Topics in Multiplicative Number Theory*, Springer, 1971,
  `ISBN 9783540056416`, `doi:10.1007/bfb0060851`.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511618314`.
- L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences*, John Wiley & Sons, 1974.
- W. M. Schmidt, *Diophantine Approximations and Diophantine Equations*, Springer, 1991,
  `ISBN 9783540473749`, `doi:10.1007/bfb0098246`.
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped FourierTransform RealInnerProductSpace Topology

namespace PaperLib.Real

/-! ### Turán frequency cutoff -/

/-- Turán's localized Kronecker frequency cutoff
$M(K, \varepsilon) = \lceil \varepsilon^{-1} \log(K / \varepsilon) \rceil_+$. -/
noncomputable def turanCutoff (K : ℕ) (ε : ℝ) : ℕ := ⌈ε⁻¹ * Real.log ((K : ℝ) / ε)⌉₊

/-- Definitional unfolding of `PaperLib.Real.turanCutoff`. -/
theorem turanCutoff_def (K : ℕ) (ε : ℝ) :
    turanCutoff K ε = ⌈ε⁻¹ * Real.log ((K : ℝ) / ε)⌉₊ := by rfl

@[simp, grind =]
theorem turanCutoff_zero_left (ε : ℝ) : turanCutoff 0 ε = 0 := by simp [turanCutoff]

@[simp, grind =]
theorem turanCutoff_zero_right (K : ℕ) : turanCutoff K 0 = 0 := by simp [turanCutoff]

/-- When $0 \le \varepsilon$ and $K \le \varepsilon$, the Turán cutoff vanishes. -/
theorem turanCutoff_eq_zero_of_le {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hKε : (K : ℝ) ≤ ε) :
    turanCutoff K ε = 0 := by
  rcases eq_or_ne K 0 with rfl | hK; · simp
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
  rw [turanCutoff_def, Nat.ceil_eq_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε)
    (Real.log_nonpos (div_nonneg hKpos.le hε) ((div_le_one (hKpos.trans_le hKε)).mpr hKε))

/-- Unconditional lower bound $\varepsilon^{-1} \log(K / \varepsilon) \le M(K, \varepsilon)$. -/
theorem le_cast_turanCutoff (K : ℕ) (ε : ℝ) :
    ε⁻¹ * Real.log ((K : ℝ) / ε) ≤ (turanCutoff K ε : ℝ) := Nat.le_ceil _

/-- Upper bound $M(K, \varepsilon) < \varepsilon^{-1} \log(K / \varepsilon) + 1$ for
$0 < \varepsilon \le K$. -/
theorem cast_turanCutoff_lt_add_one {K : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hεK : ε ≤ K) :
    (turanCutoff K ε : ℝ) < ε⁻¹ * Real.log ((K : ℝ) / ε) + 1 :=
  Nat.ceil_lt_add_one
    (mul_nonneg (inv_nonneg.mpr hε₀.le) (Real.log_nonneg ((one_le_div hε₀).mpr hεK)))

/-- Upper bound $M(K, \varepsilon) < \varepsilon^{-1} \log(K / \varepsilon) + 1$ in the
Diophantine tolerance range $1 \le K$ and $0 < \varepsilon < 1 / 2$. -/
theorem cast_turanCutoff_lt_add_one_of_lt_half {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) : (turanCutoff K ε : ℝ) < ε⁻¹ * Real.log ((K : ℝ) / ε) + 1 := by
  have hK' : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  exact cast_turanCutoff_lt_add_one hε₀ (by linarith)

/-- Strict positivity $0 < M(K, \varepsilon)$ whenever $0 < \varepsilon < K$. -/
theorem turanCutoff_pos_of_lt {K : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hεK : ε < K) :
    0 < turanCutoff K ε := by
  rw [turanCutoff_def, Nat.ceil_pos]
  exact mul_pos (inv_pos.mpr hε₀) (Real.log_pos ((one_lt_div hε₀).mpr hεK))

/-- Strict positivity $0 < M(K, \varepsilon)$ for $1 \le K$ and $0 < \varepsilon < 1 / 2$. -/
theorem turanCutoff_pos {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    0 < turanCutoff K ε := by
  have hK' : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  exact turanCutoff_pos_of_lt hε₀ (by linarith)

/-- Monotonicity of `PaperLib.Real.turanCutoff` in the dimension parameter $K$ for
$\varepsilon \ge 0$. -/
theorem turanCutoff_mono_left {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {ε : ℝ} (hε : 0 ≤ ε) :
    turanCutoff K₁ ε ≤ turanCutoff K₂ ε := by
  rcases eq_or_ne K₁ 0 with rfl | hK₁; · simp
  rcases hε.eq_or_lt with rfl | hεpos; · simp
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK₁)) hεpos)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) hε)) (inv_nonneg.mpr hε))

/-! ### Band-limited extremal kernels -/

private lemma sq_sin_div_le_one (x : ℝ) : (Real.sin x / x) ^ 2 ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [div_pow]; exact (div_le_one (sq_pos_of_ne_zero hx)).mpr Real.sin_sq_le_sq

private lemma pow_four_sin_div_le_one (x : ℝ) : (Real.sin x / x) ^ 4 ≤ 1 := by
  calc (Real.sin x / x) ^ 4 = ((Real.sin x / x) ^ 2) ^ 2 := by ring
    _ ≤ 1 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (sq_sin_div_le_one x) 2
    _ = 1 := one_pow 2

private lemma integral_cubic (a b c₀ c₁ c₂ c₃ : ℝ) :
    (∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)) =
      (c₀ * b + (c₁ / 2) * b ^ 2 + (c₂ / 3) * b ^ 3 + (c₃ / 4) * b ^ 4) -
      (c₀ * a + (c₁ / 2) * a ^ 2 + (c₂ / 3) * a ^ 3 + (c₃ / 4) * a ^ 4) := by
  let F (t : ℝ) : ℝ := c₀ * t + (c₁ / 2) * t ^ 2 + (c₂ / 3) * t ^ 3 + (c₃ / 4) * t ^ 4
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) a b)
  exact (((((hasDerivAt_id t).const_mul c₀).fun_add
    ((hasDerivAt_pow 2 t).const_mul (c₁ / 2))).fun_add
    ((hasDerivAt_pow 3 t).const_mul (c₂ / 3))).fun_add
    ((hasDerivAt_pow 4 t).const_mul (c₃ / 4))).congr_deriv (by ring)

private lemma integral_cubic_mul_cos {a b c₀ c₁ c₂ c₃ ω : ℝ} (hω : ω ≠ 0) :
    (∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) * Real.cos (ω * t)) =
      (((c₀ + c₁ * b + c₂ * b ^ 2 + c₃ * b ^ 3) / ω - (2 * c₂ + 6 * c₃ * b) / ω ^ 3) *
          Real.sin (ω * b) +
        ((c₁ + 2 * c₂ * b + 3 * c₃ * b ^ 2) / ω ^ 2 - 6 * c₃ / ω ^ 4) * Real.cos (ω * b)) -
      (((c₀ + c₁ * a + c₂ * a ^ 2 + c₃ * a ^ 3) / ω - (2 * c₂ + 6 * c₃ * a) / ω ^ 3) *
          Real.sin (ω * a) +
        ((c₁ + 2 * c₂ * a + 3 * c₃ * a ^ 2) / ω ^ 2 - 6 * c₃ / ω ^ 4) * Real.cos (ω * a)) := by
  let F (t : ℝ) : ℝ :=
    ((c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) / ω - (2 * c₂ + 6 * c₃ * t) / ω ^ 3) *
        Real.sin (ω * t) +
      ((c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2) / ω ^ 2 - 6 * c₃ / ω ^ 4) * Real.cos (ω * t)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hωt
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hωt
  have hp₁ : HasDerivAt
      (fun s : ℝ ↦ (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) / ω - (2 * c₂ + 6 * c₃ * s) / ω ^ 3)
      ((0 + c₁ * 1 + c₂ * (2 * t ^ 1) + c₃ * (3 * t ^ 2)) / ω - (0 + 6 * c₃ * 1) / ω ^ 3) t :=
    ((((((hasDerivAt_const t c₀).fun_add ((hasDerivAt_id t).const_mul c₁)).fun_add
      ((hasDerivAt_pow 2 t).const_mul c₂)).fun_add
      ((hasDerivAt_pow 3 t).const_mul c₃)).div_const ω).fun_sub
      (((hasDerivAt_const t (2 * c₂)).fun_add
        ((hasDerivAt_id t).const_mul (6 * c₃))).div_const (ω ^ 3)))
  have hp₂ : HasDerivAt
      (fun s : ℝ ↦ (c₁ + 2 * c₂ * s + 3 * c₃ * s ^ 2) / ω ^ 2 - 6 * c₃ / ω ^ 4)
      ((0 + 2 * c₂ * 1 + 3 * c₃ * (2 * t ^ 1)) / ω ^ 2 - 0) t :=
    (((((hasDerivAt_const t c₁).fun_add ((hasDerivAt_id t).const_mul (2 * c₂))).fun_add
      ((hasDerivAt_pow 2 t).const_mul (3 * c₃))).div_const (ω ^ 2)).fun_sub
      (hasDerivAt_const t (6 * c₃ / ω ^ 4)))
  exact ((hp₁.fun_mul hsin).fun_add (hp₂.fun_mul hcos)).congr_deriv (by field_simp [hω]; ring)

private lemma even_intervalIntegral_neg_one_one {f : ℝ → ℝ} (hf : Continuous f)
    (heven : ∀ t : ℝ, f (-t) = f t) :
    (∫ t in (-1 : ℝ)..1, f t) = 2 * ∫ t in (0 : ℝ)..1, f t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-1) 0) (hf.intervalIntegrable 0 1)]
  have hneg : (∫ t in (-1 : ℝ)..0, f t) = ∫ t in (0 : ℝ)..1, f t := by
    simpa [heven] using intervalIntegral.integral_comp_neg f (a := (-1 : ℝ)) (b := 0)
  linarith

private lemma integrable_ofReal_of_compactSupport_Icc {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) : Integrable (Complex.ofReal ∘ g) volume := by
  refine (hg.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦ ?_)).ofReal
  rw [Set.mem_Icc, not_and_or] at ht
  rcases ht with h | h
  · exact hsupp t (le_abs.mpr (.inr (by linarith)))
  · exact hsupp t (le_abs.mpr (.inl (by linarith)))

private lemma fourier_ofReal_eq_intervalIntegral_cos {g : ℝ → ℝ} (hcont : Continuous g)
    (heven : ∀ t : ℝ, g (-t) = g t) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) (u : ℝ) :
    𝓕 (Complex.ofReal ∘ g) u =
      Complex.ofReal (∫ t in (-1 : ℝ)..1, g t * Real.cos (2 * Real.pi * t * u)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hcompl : ∀ t ∉ Set.Ioc (-1 : ℝ) 1,
      Complex.exp (↑(-2 * Real.pi * t * u) * Complex.I) • (Complex.ofReal ∘ g) t = 0 := by
    intro t ht
    rw [Set.mem_Ioc, not_and_or] at ht
    have hg0 : g t = 0 := by
      rcases ht with h | h
      · exact hsupp t (le_abs.mpr (.inr (by linarith)))
      · exact hsupp t (le_abs.mpr (.inl (by linarith)))
    simp [hg0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let cTerm (t : ℝ) : ℂ := Complex.ofReal (g t * Real.cos (2 * Real.pi * t * u))
  let sTerm (t : ℝ) : ℂ := Complex.ofReal (g t * Real.sin (2 * Real.pi * t * u)) * Complex.I
  have hexp (t : ℝ) :
      Complex.exp (↑(-2 * Real.pi * t * u) * Complex.I) • (Complex.ofReal ∘ g) t =
        cTerm t - sTerm t := by
    have harg : -2 * Real.pi * t * u = -(2 * Real.pi * t * u) := by ring
    apply Complex.ext
    · simp only [cTerm, sTerm, Function.comp_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]
      rw [harg, Real.cos_neg]; ring
    · simp only [cTerm, sTerm, Function.comp_apply, smul_eq_mul, Complex.sub_im, Complex.mul_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_sub]
      rw [harg, Real.sin_neg]; ring
  simp_rw [hexp]
  have hc1 : Continuous cTerm := Complex.continuous_ofReal.comp (hcont.mul (by fun_prop))
  have hc2 : Continuous sTerm :=
    (Complex.continuous_ofReal.comp (hcont.mul (by fun_prop))).mul continuous_const
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-1) 1) (hc2.intervalIntegrable (-1) 1)]
  have hs_eq : (∫ t in (-1 : ℝ)..1, sTerm t) =
      Complex.ofReal (∫ t in (-1 : ℝ)..1, g t * Real.sin (2 * Real.pi * t * u)) * Complex.I := by
    simp only [sTerm, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  have hodd : (∫ t in (-1 : ℝ)..1, g t * Real.sin (2 * Real.pi * t * u)) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ g t * Real.sin (2 * Real.pi * t * u)) (a := (-1 : ℝ)) (b := 1)
    have h2 (t : ℝ) : g (-t) * Real.sin (2 * Real.pi * (-t) * u) =
        -(g t * Real.sin (2 * Real.pi * t * u)) := by
      rw [heven, show 2 * Real.pi * (-t) * u = -(2 * Real.pi * t * u) by ring, Real.sin_neg]; ring
    simp_rw [neg_neg, h2, intervalIntegral.integral_neg] at hcomp; linarith
  rw [intervalIntegral.integral_ofReal, hs_eq, hodd]; simp

private lemma continuous_of_fourier_weight {g ψ : ℝ → ℝ} (hg : Continuous g)
    (heven : ∀ t : ℝ, g (-t) = g t) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0)
    (hψ_eq : ∀ u : ℝ, ψ u = ∫ t in (-1 : ℝ)..1, g t * Real.cos (2 * Real.pi * t * u)) :
    Continuous ψ := by
  have hc := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (integrable_ofReal_of_compactSupport_Icc hg hsupp)
  have heq : ψ = fun u : ℝ ↦ (𝓕 (Complex.ofReal ∘ g) u).re := by
    ext u; rw [fourier_ofReal_eq_intervalIntegral_cos hg heven hsupp u, Complex.ofReal_re, hψ_eq u]
  exact heq ▸ Complex.continuous_re.comp hc

private lemma integrable_of_le_const_and_inv_sq {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (h1 : ∀ u, |f u| ≤ C) (h2 : ∀ u ≠ 0, |f u| ≤ C / u ^ 2) : Integrable f volume := by
  refine (integrable_inv_one_add_sq.const_mul (2 * C)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)]
  rcases le_or_gt |u| 1 with hu | hu
  · have hu2 : u ^ 2 ≤ 1 := by
      calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
        _ = 1 := one_pow 2
    nlinarith [h1 u, abs_nonneg (f u)]
  · have hu0 : u ≠ 0 := by rintro rfl; norm_num at hu
    have hu2 : 1 < u ^ 2 := by
      calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
        _ < |u| ^ 2 := pow_lt_pow_left₀ hu (by norm_num) two_ne_zero
        _ = u ^ 2 := sq_abs u
    have hmul := (le_div_iff₀ (by positivity : 0 < u ^ 2)).mp (h2 u hu0)
    nlinarith [abs_nonneg (f u)]

private lemma integral_kernel_mul_cexp_eq_weight {g ψ : ℝ → ℝ} (hg : Continuous g)
    (heven : ∀ t : ℝ, g (-t) = g t) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0)
    (hψ_int : Integrable ψ volume)
    (hψ_four : ∀ u : ℝ,
      Complex.ofReal (ψ u) =
        Complex.ofReal (∫ t in (-1 : ℝ)..1, g t * Real.cos (2 * Real.pi * t * u)))
    (ξ : ℝ) :
    (∫ u : ℝ, (ψ u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ξ * u)) = g ξ := by
  have hg_int := integrable_ofReal_of_compactSupport_Icc hg hsupp
  have hfour : 𝓕 (Complex.ofReal ∘ g) = fun u : ℝ ↦ (ψ u : ℂ) := by
    ext u; exact (fourier_ofReal_eq_intervalIntegral_cos hg heven hsupp u).trans (hψ_four u).symm
  have hξ := congr_fun ((Complex.continuous_ofReal.comp hg).fourierInv_fourier_eq hg_int
    (hfour ▸ hψ_int.ofReal)) ξ
  rw [hfour, Real.fourierInv_eq'] at hξ
  dsimp only [Function.comp_apply] at hξ
  rw [← hξ]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm _ (ψ u : ℂ), real_inner_eq_re_inner, RCLike.inner_apply,
    conj_trivial, RCLike.re_to_real]
  congr 2; push_cast; ring

private lemma integral_eq_of_mul_cexp_zero {ψ : ℝ → ℝ} {v : ℝ}
    (h0 : (∫ u : ℝ, (ψ u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ) * u)) =
      Complex.ofReal v) : (∫ u : ℝ, ψ u) = v := by
  have hc : (∫ u : ℝ, Complex.ofReal (ψ u)) = Complex.ofReal (∫ u : ℝ, ψ u) :=
    Complex.ofRealLI.integral_comp_comm ψ
  have hint : (∫ u : ℝ, (ψ u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ) * u)) =
      Complex.ofReal (∫ u : ℝ, ψ u) := (integral_congr_ae (ae_of_all _ fun _ ↦ by simp)).trans hc
  exact Complex.ofReal_injective (hint.symm.trans h0)

private noncomputable def majorantWeight (t : ℝ) : ℝ :=
  if |t| ≤ 1 / 4 then Real.pi ^ 2 * (1 - 4 * |t|) else 0

private lemma continuous_majorantWeight : Continuous majorantWeight :=
  Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const fun _ ht ↦ by
    rw [ht]; ring

private lemma majorantWeight_of_quarter_le_abs {t : ℝ} (ht : 1 / 4 ≤ |t|) :
    majorantWeight t = 0 := by
  dsimp [majorantWeight]; split_ifs with h <;> [(rw [le_antisymm h ht]; ring); rfl]

/-- Band-limited Fejér-type majorant kernel for $[-2, 2]$:
$\psi_+(0) = \pi^2 / 4$ and
$\psi_+(u) = \frac{\pi^2}{4} \bigl(\frac{\sin(\pi u / 4)}{\pi u / 4}\bigr)^2$ for $u \neq 0$. -/
noncomputable def turanMajorantKernel (u : ℝ) : ℝ :=
  if u = 0 then Real.pi ^ 2 / 4
  else (Real.pi ^ 2 / 4) * (Real.sin (Real.pi * u / 4) / (Real.pi * u / 4)) ^ 2

/-- Definitional unfolding of `PaperLib.Real.turanMajorantKernel`. -/
theorem turanMajorantKernel_def (u : ℝ) :
    turanMajorantKernel u =
      if u = 0 then Real.pi ^ 2 / 4
      else (Real.pi ^ 2 / 4) * (Real.sin (Real.pi * u / 4) / (Real.pi * u / 4)) ^ 2 := by rfl

@[simp, grind =]
theorem turanMajorantKernel_zero : turanMajorantKernel 0 = Real.pi ^ 2 / 4 := by
  simp [turanMajorantKernel]

@[simp, grind =]
theorem turanMajorantKernel_neg (u : ℝ) : turanMajorantKernel (-u) = turanMajorantKernel u := by
  rw [turanMajorantKernel_def, turanMajorantKernel_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (neg_eq_zero.mp h1) h2
  · exact absurd (neg_eq_zero.mpr h2) h1
  · rw [show Real.pi * (-u) / 4 = -(Real.pi * u / 4) by ring, Real.sin_neg, neg_div_neg_eq]

private lemma turanMajorantKernel_eq_integral (u : ℝ) :
    turanMajorantKernel u =
      ∫ t in (-1 : ℝ)..1, majorantWeight t * Real.cos (2 * Real.pi * t * u) := by
  have heven := even_intervalIntegral_neg_one_one
    (f := fun t ↦ majorantWeight t * Real.cos (2 * Real.pi * t * u))
    (continuous_majorantWeight.mul (by fun_prop)) (fun t ↦ by simp [majorantWeight, Real.cos_neg])
  have hc : Continuous fun t : ℝ ↦ majorantWeight t * Real.cos (2 * Real.pi * t * u) :=
    continuous_majorantWeight.mul (by fun_prop)
  have hsplit : (∫ t in (0 : ℝ)..1, majorantWeight t * Real.cos (2 * Real.pi * t * u)) =
      ∫ t in (0 : ℝ)..(1 / 4),
        (Real.pi ^ 2 + (-4 * Real.pi ^ 2) * t + 0 * t ^ 2 + 0 * t ^ 3) *
          Real.cos ((2 * Real.pi * u) * t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (1 / 4)) (hc.intervalIntegrable (1 / 4) 1)]
    have htail :
        (∫ t in (1 / 4 : ℝ)..1, majorantWeight t * Real.cos (2 * Real.pi * t * u)) = 0 := by
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ht
      rw [majorantWeight_of_quarter_le_abs (le_abs.mpr (.inl ht.1)), zero_mul]
    rw [htail, add_zero]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at ht
    dsimp [majorantWeight]; rw [abs_of_nonneg ht.1]
    split_ifs with hle <;> [(congr 1 <;> [ring; (congr 1; ring)]); exact absurd ht.2 hle]
  rw [heven, hsplit, turanMajorantKernel_def]
  split_ifs with hu
  · subst hu
    rw [intervalIntegral.integral_congr (g := fun t ↦
      Real.pi ^ 2 + (-4 * Real.pi ^ 2) * t + 0 * t ^ 2 + 0 * t ^ 3) (fun _ _ ↦ by simp),
      integral_cubic]; ring
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [integral_cubic_mul_cos (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hu),
      show (2 * Real.pi * u) * (0 : ℝ) = 0 by ring,
      show (2 * Real.pi * u) * (1 / 4 : ℝ) = 2 * (Real.pi * u / 4) by ring,
      Real.sin_zero, Real.cos_zero, Real.cos_two_mul', Real.cos_sq']
    field_simp [hpi, hu]; ring

/-- `PaperLib.Real.turanMajorantKernel` is nonnegative everywhere on $\mathbb{R}$. -/
theorem turanMajorantKernel_nonneg (u : ℝ) : 0 ≤ turanMajorantKernel u := by
  rw [turanMajorantKernel_def]; split_ifs <;> positivity

/-- On $[-2, 2]$, `PaperLib.Real.turanMajorantKernel` satisfies $\psi_+(u) \ge 1$. -/
theorem one_le_turanMajorantKernel_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (-2 : ℝ) 2) :
    1 ≤ turanMajorantKernel u := by
  rw [turanMajorantKernel_def]; split_ifs with hu0; · nlinarith [Real.pi_gt_three]
  have habs : |u| ≤ 2 := abs_le.mpr hu
  have hθ_pos : 0 < Real.pi * |u| / 4 := by have := abs_pos.mpr hu0; positivity
  have hdiv : 2 / Real.pi ≤ Real.sin (Real.pi * |u| / 4) / (Real.pi * |u| / 4) :=
    (le_div_iff₀ hθ_pos).mpr (Real.mul_le_sin hθ_pos.le (by nlinarith [Real.pi_pos]))
  have hsq_abs : (Real.sin (Real.pi * |u| / 4) / (Real.pi * |u| / 4)) ^ 2 =
      (Real.sin (Real.pi * u / 4) / (Real.pi * u / 4)) ^ 2 := by
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, show Real.pi * (-u) / 4 = -(Real.pi * u / 4) by ring,
        Real.sin_neg, neg_div_neg_eq]
  have hsq : (2 / Real.pi) ^ 2 ≤ (Real.sin (Real.pi * u / 4) / (Real.pi * u / 4)) ^ 2 := by
    rw [← hsq_abs]; exact pow_le_pow_left₀ (by positivity) hdiv 2
  calc (1 : ℝ) = (Real.pi ^ 2 / 4) * (2 / Real.pi) ^ 2 := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ (Real.pi ^ 2 / 4) * (Real.sin (Real.pi * u / 4) / (Real.pi * u / 4)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)

/-- `PaperLib.Real.turanMajorantKernel` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_turanMajorantKernel : Integrable turanMajorantKernel volume := by
  refine integrable_of_le_const_and_inv_sq
    (continuous_of_fourier_weight continuous_majorantWeight (fun t ↦ by simp [majorantWeight])
      (fun _ ht ↦ majorantWeight_of_quarter_le_abs (by linarith)) turanMajorantKernel_eq_integral)
    (C := 4) (fun u ↦ ?_) (fun u hu0 ↦ ?_)
  · rw [abs_of_nonneg (turanMajorantKernel_nonneg u)]
    have hle : turanMajorantKernel u ≤ Real.pi ^ 2 / 4 := by
      rw [turanMajorantKernel_def]
      split_ifs
      · exact le_rfl
      · exact mul_le_of_le_one_right (by positivity) (sq_sin_div_le_one _)
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  · rw [abs_of_nonneg (turanMajorantKernel_nonneg u), turanMajorantKernel_def]
    split_ifs with hz
    · exact absurd hz hu0
    · rw [show (Real.pi ^ 2 / 4) * (Real.sin (Real.pi * u / 4) / (Real.pi * u / 4)) ^ 2 =
          4 * Real.sin (Real.pi * u / 4) ^ 2 / u ^ 2 by field_simp [Real.pi_ne_zero, hu0]]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.sin_sq_le_one (Real.pi * u / 4)])
        (sq_nonneg u)

private lemma integral_turanMajorantKernel_mul_cexp (ξ : ℝ) :
    (∫ u : ℝ, (turanMajorantKernel u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ξ * u)) =
      majorantWeight ξ :=
  integral_kernel_mul_cexp_eq_weight continuous_majorantWeight (fun t ↦ by simp [majorantWeight])
    (fun _ ht ↦ majorantWeight_of_quarter_le_abs (by linarith)) integrable_turanMajorantKernel
    (fun u ↦ congrArg Complex.ofReal (turanMajorantKernel_eq_integral u)) ξ

/-- Total integral of `PaperLib.Real.turanMajorantKernel`:
$\int_{\mathbb{R}} \psi_+(u)\,du = \pi^2$. -/
theorem integral_turanMajorantKernel : (∫ u : ℝ, turanMajorantKernel u) = Real.pi ^ 2 :=
  integral_eq_of_mul_cexp_zero
    ((integral_turanMajorantKernel_mul_cexp 0).trans (by simp [majorantWeight]))

/-- Band-limitedness of `PaperLib.Real.turanMajorantKernel`: for $|\xi| \ge 1$,
$\int_{\mathbb{R}} \psi_+(u) e^{2\pi i \xi u}\,du = 0$. -/
theorem integral_turanMajorantKernel_mul_cexp_eq_zero {ξ : ℝ} (hξ : 1 ≤ |ξ|) :
    (∫ u : ℝ, (turanMajorantKernel u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ξ * u)) = 0 := by
  rw [integral_turanMajorantKernel_mul_cexp, majorantWeight_of_quarter_le_abs (by linarith),
    Complex.ofReal_zero]

private noncomputable def minorantWeight (t : ℝ) : ℝ :=
  if |t| ≤ 1 / 2 then
    (4 / 3 : ℝ) * (1 - 6 * |t| ^ 2 + 6 * |t| ^ 3) +
      (1 / (16 * Real.pi ^ 2)) * (4 / 3 : ℝ) * (-12 + 36 * |t|)
  else if |t| ≤ 1 then
    (4 / 3 : ℝ) * 2 * (1 - |t|) ^ 3 + (1 / (16 * Real.pi ^ 2)) * (4 / 3 : ℝ) * 12 * (1 - |t|)
  else 0

private lemma continuous_minorantWeight : Continuous minorantWeight := by
  have hinner : Continuous fun t : ℝ ↦
      if |t| ≤ 1 then
        (4 / 3 : ℝ) * 2 * (1 - |t|) ^ 3 + (1 / (16 * Real.pi ^ 2)) * (4 / 3 : ℝ) * 12 * (1 - |t|)
      else 0 :=
    Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const fun _ ht ↦ by
      rw [ht]; ring
  refine Continuous.if_le (by fun_prop) hinner continuous_abs continuous_const fun _ ht ↦ ?_
  rw [ht]; split_ifs with h <;> [ring; norm_num at h]

private lemma minorantWeight_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : minorantWeight t = 0 := by
  dsimp [minorantWeight]; split_ifs with h1 h2 <;> [linarith; (rw [le_antisymm h2 ht]; ring); rfl]

/-- Band-limited Beurling–Selberg minorant kernel for $[-2, 2]$:
$\psi_-(0) = 1$ and
$\psi_-(u) = \bigl(1 - (u / 2)^2\bigr)\bigl(\frac{\sin(\pi u / 2)}{\pi u / 2}\bigr)^4$
for $u \neq 0$. -/
noncomputable def turanMinorantKernel (u : ℝ) : ℝ :=
  if u = 0 then 1
  else (1 - (u / 2) ^ 2) * (Real.sin (Real.pi * u / 2) / (Real.pi * u / 2)) ^ 4

/-- Definitional unfolding of `PaperLib.Real.turanMinorantKernel`. -/
theorem turanMinorantKernel_def (u : ℝ) :
    turanMinorantKernel u =
      if u = 0 then 1
      else (1 - (u / 2) ^ 2) * (Real.sin (Real.pi * u / 2) / (Real.pi * u / 2)) ^ 4 := by rfl

@[simp, grind =]
theorem turanMinorantKernel_zero : turanMinorantKernel 0 = 1 := by simp [turanMinorantKernel]

@[simp, grind =]
theorem turanMinorantKernel_neg (u : ℝ) : turanMinorantKernel (-u) = turanMinorantKernel u := by
  rw [turanMinorantKernel_def, turanMinorantKernel_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (neg_eq_zero.mp h1) h2
  · exact absurd (neg_eq_zero.mpr h2) h1
  · rw [show (-u) / 2 = -(u / 2) by ring, neg_sq,
      show Real.pi * (-u) / 2 = -(Real.pi * u / 2) by ring, Real.sin_neg, neg_div_neg_eq]

private lemma turanMinorantKernel_eq_integral (u : ℝ) :
    turanMinorantKernel u =
      ∫ t in (-1 : ℝ)..1, minorantWeight t * Real.cos (2 * Real.pi * t * u) := by
  have heven := even_intervalIntegral_neg_one_one
    (f := fun t ↦ minorantWeight t * Real.cos (2 * Real.pi * t * u))
    (continuous_minorantWeight.mul (by fun_prop)) (fun t ↦ by simp [minorantWeight, Real.cos_neg])
  have hc : Continuous fun t : ℝ ↦ minorantWeight t * Real.cos (2 * Real.pi * t * u) :=
    continuous_minorantWeight.mul (by fun_prop)
  let p₁ (t : ℝ) : ℝ :=
    (4 / 3 - 1 / Real.pi ^ 2) + (3 / Real.pi ^ 2) * t + (-8 : ℝ) * t ^ 2 + 8 * t ^ 3
  let p₂ (t : ℝ) : ℝ :=
    (8 / 3 + 1 / Real.pi ^ 2) + (-8 - 1 / Real.pi ^ 2) * t + 8 * t ^ 2 + (-8 / 3 : ℝ) * t ^ 3
  have hsplit : (∫ t in (0 : ℝ)..1, minorantWeight t * Real.cos (2 * Real.pi * t * u)) =
      (∫ t in (0 : ℝ)..(1 / 2), p₁ t * Real.cos ((2 * Real.pi * u) * t)) +
      (∫ t in (1 / 2 : ℝ)..1, p₂ t * Real.cos ((2 * Real.pi * u) * t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) 1)]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      dsimp [minorantWeight, p₁]; rw [abs_of_nonneg ht.1]
      split_ifs with h1 h2
      · congr 1 <;> [(field_simp [Real.pi_ne_zero]; ring); (congr 1; ring)]
      · exact absurd ht.2 h1
      · exact absurd ht.2 h1
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      dsimp [minorantWeight, p₂]; rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)]
      split_ifs with h1 h2
      · rw [le_antisymm h1 ht.1]
        congr 1 <;> [(field_simp [Real.pi_ne_zero]; ring); (congr 1; ring)]
      · congr 1 <;> [(field_simp [Real.pi_ne_zero]; ring); (congr 1; ring)]
      · exact absurd ht.2 h2
  rw [heven, hsplit, turanMinorantKernel_def]
  split_ifs with hu
  · subst hu
    have hp₁ : (∫ t in (0 : ℝ)..(1 / 2), p₁ t * Real.cos ((2 * Real.pi * 0) * t)) =
        ∫ t in (0 : ℝ)..(1 / 2), p₁ t := intervalIntegral.integral_congr fun _ _ ↦ by simp
    have hp₂ : (∫ t in (1 / 2 : ℝ)..1, p₂ t * Real.cos ((2 * Real.pi * 0) * t)) =
        ∫ t in (1 / 2 : ℝ)..1, p₂ t := intervalIntegral.integral_congr fun _ _ ↦ by simp
    rw [hp₁, hp₂]; dsimp only [p₁, p₂]
    rw [integral_cubic, integral_cubic]; field_simp [Real.pi_ne_zero]; ring
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hω : 2 * Real.pi * u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) hu
    dsimp only [p₁, p₂]; rw [integral_cubic_mul_cos hω, integral_cubic_mul_cos hω]
    set θ : ℝ := Real.pi * u / 2
    rw [show (2 * Real.pi * u) * (0 : ℝ) = 0 by ring,
      show (2 * Real.pi * u) * (1 / 2 : ℝ) = 2 * θ by simp [θ]; ring,
      show (2 * Real.pi * u) * (1 : ℝ) = 2 * (2 * θ) by simp [θ]; ring,
      Real.sin_zero, Real.cos_zero, Real.sin_two_mul (2 * θ), Real.cos_two_mul' (2 * θ),
      Real.sin_two_mul θ, Real.cos_two_mul' θ]
    simp only [mul_pow, Real.cos_sq']
    have hθ : θ = Real.pi * u / 2 := rfl
    rw [hθ]; field_simp [hpi, hu]; ring

/-- Everywhere on $\mathbb{R}$, `PaperLib.Real.turanMinorantKernel` satisfies
$\psi_-(u) \le 1$. -/
theorem turanMinorantKernel_le_one (u : ℝ) : turanMinorantKernel u ≤ 1 := by
  rw [turanMinorantKernel_def]; split_ifs; · exact le_rfl
  nlinarith [sq_nonneg (u / 2), pow_four_sin_div_le_one (Real.pi * u / 2),
    pow_two_nonneg ((Real.sin (Real.pi * u / 2) / (Real.pi * u / 2)) ^ 2)]

/-- Outside $(-2, 2)$ ($|u| \ge 2$), `PaperLib.Real.turanMinorantKernel` is nonpositive:
$\psi_-(u) \le 0$. -/
theorem turanMinorantKernel_nonpos_of_two_le_abs {u : ℝ} (hu : 2 ≤ |u|) :
    turanMinorantKernel u ≤ 0 := by
  have hu0 : u ≠ 0 := by rintro rfl; norm_num at hu
  rw [turanMinorantKernel_def]; split_ifs with hz; · exact absurd hz hu0
  have hsq : 4 ≤ u ^ 2 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ |u| ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
      _ = u ^ 2 := sq_abs u
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma abs_turanMinorantKernel_le_of_two_lt {u : ℝ} (hu2 : 2 < |u|) :
    |turanMinorantKernel u| ≤ 1 / u ^ 2 := by
  have hu0 : u ≠ 0 := by rintro rfl; norm_num at hu2
  have hsq : 4 < u ^ 2 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ < |u| ^ 2 := pow_lt_pow_left₀ hu2 (by norm_num) two_ne_zero
      _ = u ^ 2 := sq_abs u
  rw [turanMinorantKernel_def]; split_ifs with hz; · exact absurd hz hu0
  rw [abs_mul]
  have h1 : |1 - (u / 2) ^ 2| ≤ u ^ 2 / 4 := by rw [abs_of_nonpos (by linarith)]; linarith
  have h2 : |(Real.sin (Real.pi * u / 2) / (Real.pi * u / 2)) ^ 4| ≤
      16 / (Real.pi ^ 4 * u ^ 4) := by
    rw [abs_of_nonneg (by positivity), div_pow,
      show (Real.pi * u / 2) ^ 4 = Real.pi ^ 4 * u ^ 4 / 16 by ring, div_div_eq_mul_div]
    have hsin4 : Real.sin (Real.pi * u / 2) ^ 4 ≤ 1 := by
      calc Real.sin (Real.pi * u / 2) ^ 4 = (Real.sin (Real.pi * u / 2) ^ 2) ^ 2 := by ring
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (Real.sin_sq_le_one _) 2
        _ = 1 := one_pow 2
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hpi4 : 4 ≤ Real.pi ^ 4 := by
    have hpi2 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith
  calc |1 - (u / 2) ^ 2| * |(Real.sin (Real.pi * u / 2) / (Real.pi * u / 2)) ^ 4|
      ≤ (u ^ 2 / 4) * (16 / (Real.pi ^ 4 * u ^ 4)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 4 / (Real.pi ^ 4 * u ^ 2) := by field_simp [Real.pi_ne_zero, hu0]; ring
    _ ≤ 1 / u ^ 2 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)

/-- `PaperLib.Real.turanMinorantKernel` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_turanMinorantKernel : Integrable turanMinorantKernel volume := by
  have habs_le_two {u : ℝ} (hu2 : |u| ≤ 2) : |turanMinorantKernel u| ≤ 1 := by
    have hu_sq : u ^ 2 ≤ 4 := by
      calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu2 2
        _ = 4 := by norm_num
    rw [turanMinorantKernel_def]; split_ifs; · norm_num
    rw [abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (Real.sin (Real.pi * u / 2) / (Real.pi * u / 2)) ^ 4)]
    have h1 : |1 - (u / 2) ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg (u / 2)]⟩
    nlinarith [abs_nonneg (1 - (u / 2) ^ 2), pow_four_sin_div_le_one (Real.pi * u / 2),
      pow_two_nonneg ((Real.sin (Real.pi * u / 2) / (Real.pi * u / 2)) ^ 2)]
  refine integrable_of_le_const_and_inv_sq
    (continuous_of_fourier_weight continuous_minorantWeight (fun t ↦ by simp [minorantWeight])
      (fun _ ht ↦ minorantWeight_of_one_le_abs ht) turanMinorantKernel_eq_integral)
    (C := 4) (fun u ↦ ?_) (fun u hu0 ↦ ?_)
  · rcases le_or_gt |u| 2 with hu2 | hu2
    · linarith [habs_le_two hu2]
    · have hsq : 4 < u ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ < |u| ^ 2 := pow_lt_pow_left₀ hu2 (by norm_num) two_ne_zero
          _ = u ^ 2 := sq_abs u
      have := (abs_turanMinorantKernel_le_of_two_lt hu2).trans
        ((div_le_one (by positivity : 0 < u ^ 2)).mpr (by linarith))
      linarith
  · rcases le_or_gt |u| 2 with hu2 | hu2
    · have hu_sq : u ^ 2 ≤ 4 := by
        calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
          _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu2 2
          _ = 4 := by norm_num
      exact (habs_le_two hu2).trans ((one_le_div (sq_pos_of_ne_zero hu0)).mpr hu_sq)
    · exact (abs_turanMinorantKernel_le_of_two_lt hu2).trans
        (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg u))

private lemma integral_turanMinorantKernel_mul_cexp (ξ : ℝ) :
    (∫ u : ℝ, (turanMinorantKernel u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ξ * u)) =
      minorantWeight ξ :=
  integral_kernel_mul_cexp_eq_weight continuous_minorantWeight (fun t ↦ by simp [minorantWeight])
    (fun _ ht ↦ minorantWeight_of_one_le_abs ht) integrable_turanMinorantKernel
    (fun u ↦ congrArg Complex.ofReal (turanMinorantKernel_eq_integral u)) ξ

/-- Total integral of `PaperLib.Real.turanMinorantKernel`:
$\int_{\mathbb{R}} \psi_-(u)\,du = 4 / 3 - 1 / \pi^2$. -/
theorem integral_turanMinorantKernel :
    (∫ u : ℝ, turanMinorantKernel u) = 4 / 3 - 1 / Real.pi ^ 2 := by
  refine integral_eq_of_mul_cexp_zero
    ((integral_turanMinorantKernel_mul_cexp 0).trans (congrArg Complex.ofReal ?_))
  dsimp [minorantWeight]; rw [abs_zero]
  split_ifs with h1 h2 <;> [(field_simp [Real.pi_ne_zero]; ring); norm_num at h1; norm_num at h1]

/-- Band-limitedness of `PaperLib.Real.turanMinorantKernel`: for $|\xi| \ge 1$,
$\int_{\mathbb{R}} \psi_-(u) e^{2\pi i \xi u}\,du = 0$. -/
theorem integral_turanMinorantKernel_mul_cexp_eq_zero {ξ : ℝ} (hξ : 1 ≤ |ξ|) :
    (∫ u : ℝ, (turanMinorantKernel u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ξ * u)) = 0 := by
  rw [integral_turanMinorantKernel_mul_cexp, minorantWeight_of_one_le_abs hξ, Complex.ofReal_zero]

/-! ### Chebyshev peak trigonometric polynomials -/

private lemma sinh_le_mul_cosh {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  let f (t : ℝ) : ℝ := t * Real.cosh t - Real.sinh t
  have hderiv (t : ℝ) : HasDerivAt f (t * Real.sinh t) t :=
    (((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
      (Real.hasDerivAt_sinh t)).congr_deriv (by simp only [id_eq]; ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht; rw [(hderiv t).deriv]
    exact mul_nonneg ht.le (Real.sinh_nonneg_iff.mpr ht.le)
  simpa [f] using hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy

private lemma cosh_four_mul_le_inv_cos_sq {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    Real.cosh (4 * ε) ≤ 1 / Real.cos (Real.pi * ε) ^ 2 := by
  let g (t : ℝ) : ℝ := 1 - Real.cos (3 * t) ^ 2 * Real.cosh (4 * t)
  have hg_deriv (t : ℝ) :
      HasDerivAt g (6 * Real.cos (3 * t) * Real.sin (3 * t) * Real.cosh (4 * t) -
        4 * Real.cos (3 * t) ^ 2 * Real.sinh (4 * t)) t := by
    have h3 : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
    have h4 : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
    exact ((hasDerivAt_const t (1 : ℝ)).fun_sub
      ((((Real.hasDerivAt_cos (3 * t)).comp t h3).pow 2).fun_mul
        ((Real.hasDerivAt_cosh (4 * t)).comp t h4))).congr_deriv
      (by simp only [Function.comp_apply, Pi.pow_apply]; ring)
  have hg_mono : MonotoneOn g (Set.Icc 0 ε) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ε) (by fun_prop)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at ht
    have ht0 : 0 < t := ht.1
    have ht_pi : 3 * t < Real.pi / 2 := by linarith [ht.2, Real.pi_gt_three]
    have hcos_pos : 0 < Real.cos (3 * t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_pi⟩
    have htan : 3 * t * Real.cos (3 * t) < Real.sin (3 * t) := by
      have hlt := Real.lt_tan (by positivity : 0 < 3 * t) ht_pi
      rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos] at hlt
    have hsinh : Real.sinh (4 * t) ≤ 4 * t * Real.cosh (4 * t) := sinh_le_mul_cosh (by positivity)
    have hcosh_pos : 0 < Real.cosh (4 * t) := Real.cosh_pos _
    have h1 : 18 * t * (Real.cos (3 * t) ^ 2 * Real.cosh (4 * t)) ≤
        6 * Real.cos (3 * t) * Real.sin (3 * t) * Real.cosh (4 * t) := by
      have hmul := mul_lt_mul_of_pos_right htan
        (mul_pos (by positivity : 0 < 6 * Real.cos (3 * t)) hcosh_pos)
      linarith
    have h2 : 4 * Real.cos (3 * t) ^ 2 * Real.sinh (4 * t) ≤
        16 * t * (Real.cos (3 * t) ^ 2 * Real.cosh (4 * t)) := by
      have hmul := mul_le_mul_of_nonneg_left hsinh (by positivity : 0 ≤ 4 * Real.cos (3 * t) ^ 2)
      linarith
    rw [(hg_deriv t).deriv]
    have hpos_prod : 0 < Real.cos (3 * t) ^ 2 * Real.cosh (4 * t) := by positivity
    nlinarith
  have hg0 : 0 ≤ 1 - Real.cos (3 * ε) ^ 2 * Real.cosh (4 * ε) := by
    simpa [g] using hg_mono ⟨le_rfl, hε₀.le⟩ ⟨hε₀.le, le_rfl⟩ hε₀.le
  have hcos_pi_pos : 0 < Real.cos (Real.pi * ε) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_le : Real.cos (Real.pi * ε) ≤ Real.cos (3 * ε) :=
    (Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_gt_three]⟩
      ⟨by positivity, by nlinarith [Real.pi_gt_three]⟩ (by nlinarith [Real.pi_gt_three])).le
  have hprod_pi : Real.cos (Real.pi * ε) ^ 2 * Real.cosh (4 * ε) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcos_pi_pos.le hcos_le 2)
      (Real.cosh_pos _).le).trans (by linarith)
  exact (le_div_iff₀ (sq_pos_of_pos hcos_pi_pos)).mpr (by linarith)

private lemma chebyshev_T_mono_Ici_one (M : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (Chebyshev.T ℝ M).eval x ≤ (Chebyshev.T ℝ M).eval y := by
  rw [← Real.cosh_arcosh hx, ← Real.cosh_arcosh (hx.trans hxy),
    Chebyshev.T_real_cosh, Chebyshev.T_real_cosh, Int.cast_natCast, Real.cosh_le_cosh]
  have ha : 0 ≤ Real.arcosh x := Real.arcosh_nonneg hx
  have hb : 0 ≤ Real.arcosh y := Real.arcosh_nonneg (hx.trans hxy)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr hxy) (Nat.cast_nonneg M)

private noncomputable def turanChebArg (ε y : ℝ) : ℝ :=
  (Real.cos (2 * Real.pi * y) + Real.sin (Real.pi * ε) ^ 2) / Real.cos (Real.pi * ε) ^ 2

private noncomputable def turanPeak (M : ℕ) (ε y : ℝ) : ℝ :=
  (1 + (Chebyshev.T ℝ M).eval (turanChebArg ε y)) / 2

private lemma neg_one_le_turanChebArg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (y : ℝ) :
    -1 ≤ turanChebArg ε y := by
  have hcos_pos : 0 < Real.cos (Real.pi * ε) ^ 2 :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  rw [turanChebArg, le_div_iff₀ hcos_pos]
  nlinarith [Real.neg_one_le_cos (2 * Real.pi * y), Real.cos_sq_add_sin_sq (Real.pi * ε)]

private lemma turanPeak_nonneg (M : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (y : ℝ) :
    0 ≤ turanPeak M ε y := by
  rw [turanPeak]
  rcases le_or_gt (turanChebArg ε y) 1 with hle | hgt
  · linarith [(Chebyshev.eval_T_real_mem_Icc M ⟨neg_one_le_turanChebArg hε₀ hε₁ y, hle⟩).1]
  · linarith [Chebyshev.one_le_eval_T_real M hgt.le]

private lemma sin_pi_mul_abs_sq (x : ℝ) :
    Real.sin (Real.pi * |x|) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, show Real.pi * (-x) = -(Real.pi * x) by ring, Real.sin_neg, neg_sq]

private lemma turanPeak_le_one_of_le_distInt (M : ℕ) {ε y : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hy : ε ≤ |y - round y|) : turanPeak M ε y ≤ 1 := by
  have hcos_pos : 0 < Real.cos (Real.pi * ε) ^ 2 :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  set n : ℤ := round y
  set d : ℝ := y - n
  have hd_half : |d| ≤ 1 / 2 := abs_sub_round y
  have hsin_le : Real.sin (Real.pi * ε) ≤ Real.sin (Real.pi * |d|) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsin_pos : 0 ≤ Real.sin (Real.pi * ε) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsin_sq_d : Real.sin (Real.pi * |d|) ^ 2 = Real.sin (Real.pi * y) ^ 2 := by
    have h2 : Real.sin (Real.pi * y) = (-1 : ℝ) ^ n * Real.sin (Real.pi * d) := by
      rw [show Real.pi * y = Real.pi * d + n * Real.pi by simp [d]; ring, Real.sin_add_int_mul_pi]
    have hsign : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← zpow_natCast ((-1 : ℝ) ^ n) 2, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    rw [sin_pi_mul_abs_sq d, h2, mul_pow, hsign, one_mul]
  have harg_le : turanChebArg ε y ≤ 1 := by
    rw [turanChebArg, div_le_one hcos_pos]
    have hcos2 : Real.cos (2 * Real.pi * y) = 1 - 2 * Real.sin (Real.pi * y) ^ 2 := by
      rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.cos_two_mul', Real.cos_sq']; ring
    have hsq_le : Real.sin (Real.pi * ε) ^ 2 ≤ Real.sin (Real.pi * y) ^ 2 := by
      rw [← hsin_sq_d]; exact pow_le_pow_left₀ hsin_pos hsin_le 2
    nlinarith [Real.cos_sq_add_sin_sq (Real.pi * ε)]
  rw [turanPeak]
  linarith [(Chebyshev.eval_T_real_mem_Icc M ⟨neg_one_le_turanChebArg hε₀ hε₁ y, harg_le⟩).2]

private lemma peak_lower_on_core {K : ℕ} (hK : 1 ≤ K) {ε y : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hy : |y| ≤ ε / 2) : ((K : ℝ) / ε) ^ 4 / 4 ≤ turanPeak (turanCutoff K ε) ε y := by
  have hcos_pos : 0 < Real.cos (Real.pi * ε) ^ 2 :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  have hsin_y : Real.sin (Real.pi * y) ^ 2 ≤ Real.sin (Real.pi * ε / 2) ^ 2 := by
    have hy1 : Real.sin (Real.pi * |y|) ≤ Real.sin (Real.pi * ε / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos, abs_nonneg y])
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hy0 : 0 ≤ Real.sin (Real.pi * |y|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, abs_nonneg y])
    rw [← sin_pi_mul_abs_sq y]; exact pow_le_pow_left₀ hy0 hy1 2
  have hcos_half : 1 / 2 ≤ Real.cos (Real.pi * ε / 2) ^ 2 := by
    have hc : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * ε / 2) :=
      (Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])).le
    rw [Real.cos_pi_div_four] at hc
    have hsq := pow_le_pow_left₀ (by positivity) hc 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
  have hsin_two : 2 * Real.sin (Real.pi * y) ^ 2 ≤ Real.sin (Real.pi * ε) ^ 2 := by
    have hdbl : Real.sin (Real.pi * ε) ^ 2 =
        4 * Real.sin (Real.pi * ε / 2) ^ 2 * Real.cos (Real.pi * ε / 2) ^ 2 := by
      conv_lhs => rw [show Real.pi * ε = 2 * (Real.pi * ε / 2) by ring, Real.sin_two_mul]
      ring
    nlinarith [sq_nonneg (Real.sin (Real.pi * ε / 2))]
  have harg_ge : 1 / Real.cos (Real.pi * ε) ^ 2 ≤ turanChebArg ε y := by
    rw [turanChebArg]; refine div_le_div_of_nonneg_right ?_ hcos_pos.le
    have hcos2 : Real.cos (2 * Real.pi * y) = 1 - 2 * Real.sin (Real.pi * y) ^ 2 := by
      rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.cos_two_mul', Real.cos_sq']; ring
    linarith
  let M : ℕ := turanCutoff K ε
  have hT_ge : Real.cosh ((M : ℝ) * (4 * ε)) ≤ (Chebyshev.T ℝ M).eval (turanChebArg ε y) := by
    have := chebyshev_T_mono_Ici_one M (Real.one_le_cosh (4 * ε))
      ((cosh_four_mul_le_inv_cos_sq hε₀ hε₁).trans harg_ge)
    rwa [Chebyshev.T_real_cosh, Int.cast_natCast] at this
  have hexp_le : ((K : ℝ) / ε) ^ 4 ≤ Real.exp ((M : ℝ) * (4 * ε)) := by
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hlog : 4 * Real.log ((K : ℝ) / ε) ≤ (M : ℝ) * (4 * ε) := by
      calc 4 * Real.log ((K : ℝ) / ε)
          = (ε⁻¹ * Real.log ((K : ℝ) / ε)) * (4 * ε) := by field_simp [hε₀.ne']
        _ ≤ (M : ℝ) * (4 * ε) :=
          mul_le_mul_of_nonneg_right (le_cast_turanCutoff K ε) (by positivity)
    calc ((K : ℝ) / ε) ^ 4 = Real.exp (Real.log (((K : ℝ) / ε) ^ 4)) :=
          (Real.exp_log (pow_pos (div_pos hKpos hε₀) 4)).symm
      _ = Real.exp (4 * Real.log ((K : ℝ) / ε)) := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ Real.exp ((M : ℝ) * (4 * ε)) := Real.exp_le_exp.mpr hlog
  rw [turanPeak]
  have hcosh_exp : Real.exp ((M : ℝ) * (4 * ε)) / 2 ≤ Real.cosh ((M : ℝ) * (4 * ε)) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-((M : ℝ) * (4 * ε)))]
  linarith

private noncomputable def turanPeakAvg (K : ℕ) (ε : ℝ) : ℝ :=
  ∫ y in (-1 / 2 : ℝ)..(1 / 2), turanPeak (turanCutoff K ε) ε y

private lemma turanPeakAvg_ge {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    (K : ℝ) ^ 4 / (4 * ε ^ 3) ≤ turanPeakAvg K ε := by
  let Q := turanPeak (turanCutoff K ε) ε
  have hcont : Continuous Q := by
    have hpoly : Continuous fun x : ℝ ↦ (Chebyshev.T ℝ (turanCutoff K ε)).eval x := by
      simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
    exact (continuous_const.add (hpoly.comp (by unfold turanChebArg; fun_prop))).div_const 2
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1 / 2) (-ε / 2))
    (hcont.intervalIntegrable (μ := volume) (-ε / 2) (1 / 2))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-ε / 2) (ε / 2))
    (hcont.intervalIntegrable (μ := volume) (ε / 2) (1 / 2))).symm
  have hnonneg1 : 0 ≤ ∫ y in (-1 / 2 : ℝ)..(-ε / 2), Q y :=
    intervalIntegral.integral_nonneg (by linarith) fun y _ ↦ turanPeak_nonneg _ hε₀ hε₁ y
  have hnonneg3 : 0 ≤ ∫ y in (ε / 2 : ℝ)..(1 / 2), Q y :=
    intervalIntegral.integral_nonneg (by linarith) fun y _ ↦ turanPeak_nonneg _ hε₀ hε₁ y
  have hmid : (K : ℝ) ^ 4 / (4 * ε ^ 3) ≤ ∫ y in (-ε / 2 : ℝ)..(ε / 2), Q y := by
    have hconst : (∫ _ in (-ε / 2 : ℝ)..(ε / 2), ((K : ℝ) / ε) ^ 4 / 4) ≤
        ∫ y in (-ε / 2 : ℝ)..(ε / 2), Q y :=
      intervalIntegral.integral_mono_on (μ := volume) (by linarith)
        (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable _ _) fun y hy ↦
        peak_lower_on_core hK hε₀ hε₁ (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
    calc (K : ℝ) ^ 4 / (4 * ε ^ 3) = (ε / 2 - -ε / 2) * (((K : ℝ) / ε) ^ 4 / 4) := by
          field_simp [hε₀.ne']; ring
      _ ≤ ∫ y in (-ε / 2 : ℝ)..(ε / 2), Q y := hconst
  dsimp [turanPeakAvg]; change _ ≤ ∫ y in (-1 / 2 : ℝ)..(1 / 2), Q y
  rw [hsplit1, hsplit2]; linarith

private lemma turanPeakAvg_pos {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    0 < turanPeakAvg K ε := by
  have : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  exact (by positivity : 0 < (K : ℝ) ^ 4 / (4 * ε ^ 3)).trans_le (turanPeakAvg_ge hK hε₀ hε₁)

private lemma inv_turanPeakAvg_lt {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    (turanPeakAvg K ε)⁻¹ < 1 / (2 * (K : ℝ) ^ 4) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hinv : (turanPeakAvg K ε)⁻¹ ≤ 4 * ε ^ 3 / (K : ℝ) ^ 4 := by
    simpa [one_div, inv_div] using one_div_le_one_div_of_le
      (by positivity : 0 < (K : ℝ) ^ 4 / (4 * ε ^ 3)) (turanPeakAvg_ge hK hε₀ hε₁)
  have hε3 : 4 * ε ^ 3 < 1 / 2 := by
    linarith [pow_lt_pow_left₀ hε₁ hε₀.le (by norm_num : 3 ≠ 0)]
  exact hinv.trans_lt ((div_lt_div_iff_of_pos_right (pow_pos hKpos 4)).mpr hε3 |>.trans_eq
    (by field_simp [hKpos.ne']))

private noncomputable def stdChar (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

private lemma stdChar_zero : stdChar 0 = 1 := by simp [stdChar]

private lemma stdChar_ne_zero (t : ℝ) : stdChar t ≠ 0 := Complex.exp_ne_zero _

private lemma stdChar_add (s t : ℝ) : stdChar (s + t) = stdChar s * stdChar t := by
  rw [stdChar, stdChar, stdChar, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma stdChar_zpow (y : ℝ) (k : ℤ) : stdChar y ^ k = stdChar ((k : ℝ) * y) := by
  rw [stdChar, stdChar, ← Complex.exp_int_mul]; congr 1; push_cast; ring

private lemma norm_stdChar (t : ℝ) : ‖stdChar t‖ = 1 := by
  rw [stdChar, show 2 * (Real.pi : ℂ) * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma intervalIntegral_stdChar_int (k : ℤ) :
    (∫ y in (-1 / 2 : ℝ)..(1 / 2), stdChar ((k : ℝ) * y)) = if k = 0 then 1 else 0 := by
  split_ifs with hk; · subst hk; simp [stdChar_zero]; norm_num
  set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hk]
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c)
      (stdChar ((k : ℝ) * y)) y := by
    have hcy : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
    exact ((hcy.cexp).div_const c).congr_deriv
      (by simp only [stdChar, c]; field_simp [hc]; congr 1; push_cast; ring)
  have hint : Continuous fun y : ℝ ↦ stdChar ((k : ℝ) * y) := by unfold stdChar; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y) (hint.intervalIntegrable _ _)]
  have hper : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) := by
    rw [show c * ((1 / 2 : ℝ) : ℂ) =
        c * ((-1 / 2 : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
          simp only [c]; norm_num; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper, sub_self]

private lemma exists_trigPoly_eval_cos {M : ℕ} (P : ℝ[X]) (hdeg : P.natDegree ≤ M) (α₀ α₁ : ℝ) :
    ∃ c : ℤ → ℂ, ∀ y : ℝ,
      Complex.ofReal (P.eval (α₀ + α₁ * Real.cos (2 * Real.pi * y))) =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M, c k * stdChar ((k : ℝ) * y) := by
  let q : ℂ[X] :=
    Polynomial.C (Complex.ofReal (α₁ / 2)) * Polynomial.X ^ 2 +
      Polynomial.C (Complex.ofReal α₀) * Polynomial.X + Polynomial.C (Complex.ofReal (α₁ / 2))
  have hq_deg : q.natDegree ≤ 2 := by dsimp [q]; compute_degree!
  let S : ℂ[X] := ∑ n ∈ Finset.range (M + 1),
    Polynomial.C (Complex.ofReal (P.coeff n)) * Polynomial.X ^ (M - n) * q ^ n
  have hS_deg : S.natDegree ≤ 2 * M := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hn
    exact Polynomial.natDegree_mul_le.trans ((add_le_add
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _))
      (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left n hq_deg))).trans (by omega))
  refine ⟨fun k ↦ S.coeff (k + M).toNat, fun y ↦ ?_⟩
  have hcos_char : Complex.ofReal (Real.cos (2 * Real.pi * y)) =
      (stdChar y + (stdChar y)⁻¹) / 2 := by
    have h1 : stdChar y = Complex.exp (Complex.ofReal (2 * Real.pi * y) * Complex.I) := by
      simp only [stdChar]; congr 1; push_cast; ring
    have h2 : (stdChar y)⁻¹ = Complex.exp (Complex.ofReal (-(2 * Real.pi * y)) * Complex.I) := by
      rw [h1, ← Complex.exp_neg]; congr 1; push_cast; ring
    rw [h2, h1]; apply Complex.ext
    · simp only [Complex.ofReal_re, Complex.add_re, Complex.div_ofNat_re,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
    · simp only [Complex.ofReal_im, Complex.add_im, Complex.div_ofNat_im,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
  have hne := stdChar_ne_zero y
  have hq_eval : q.eval (stdChar y) =
      stdChar y * Complex.ofReal (α₀ + α₁ * Real.cos (2 * Real.pi * y)) := by
    dsimp [q]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat, hcos_char]
    field_simp [hne]; ring
  have hS_eval : S.eval (stdChar y) =
      stdChar y ^ M * Complex.ofReal (P.eval (α₀ + α₁ * Real.cos (2 * Real.pi * y))) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Complex.ofReal_sum, Finset.mul_sum]
    dsimp [S]; rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hn
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      hq_eval, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    have hpow : stdChar y ^ (M - n) * stdChar y ^ n = stdChar y ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    calc Complex.ofReal (P.coeff n) * stdChar y ^ (M - n) *
          (stdChar y ^ n * Complex.ofReal (α₀ + α₁ * Real.cos (2 * Real.pi * y)) ^ n)
        = (stdChar y ^ (M - n) * stdChar y ^ n) * (Complex.ofReal (P.coeff n) *
            Complex.ofReal (α₀ + α₁ * Real.cos (2 * Real.pi * y)) ^ n) := by ring
      _ = stdChar y ^ M * (Complex.ofReal (P.coeff n) *
            Complex.ofReal (α₀ + α₁ * Real.cos (2 * Real.pi * y)) ^ n) := by rw [hpow]
  have hlhs : Complex.ofReal (P.eval (α₀ + α₁ * Real.cos (2 * Real.pi * y))) =
      stdChar y ^ (-(M : ℤ)) * S.eval (stdChar y) := by
    rw [hS_eval, ← zpow_natCast (stdChar y) M, ← mul_assoc, ← zpow_add₀ hne,
      neg_add_cancel, zpow_zero, one_mul]
  rw [hlhs, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hS_deg), Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ (j : ℤ) - M)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hj; omega,
      by rw [Finset.mem_range] at hj; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨(k + M).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩) fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; dsimp only
  have hj_nat : ((j : ℤ) - M + M).toNat = j := by omega
  rw [hj_nat, ← zpow_natCast (stdChar y) j, mul_left_comm, ← zpow_add₀ hne,
    show -(M : ℤ) + (j : ℤ) = (j : ℤ) - M by ring, stdChar_zpow]

private noncomputable def turanNormPeak (K : ℕ) (ε y : ℝ) : ℝ :=
  turanPeak (turanCutoff K ε) ε y / turanPeakAvg K ε

private lemma exists_trigPoly_turanNormPeak {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ b : ℤ → ℂ, b 0 = 1 ∧ ∀ y : ℝ,
      Complex.ofReal (turanNormPeak K ε y) =
        ∑ k ∈ Finset.Icc (-(turanCutoff K ε : ℤ)) (turanCutoff K ε),
          b k * stdChar ((k : ℝ) * y) := by
  let M : ℕ := turanCutoff K ε
  have hc₀_pos := turanPeakAvg_pos hK hε₀ hε₁
  let R : ℝ[X] := Polynomial.C ((2 * turanPeakAvg K ε)⁻¹) * (1 + Chebyshev.T ℝ M)
  have hR_deg : R.natDegree ≤ M := (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_add_le _ _).trans (by simp [Chebyshev.natDegree_T]))
  obtain ⟨b, hb⟩ := exists_trigPoly_eval_cos R hR_deg
    (Real.sin (Real.pi * ε) ^ 2 / Real.cos (Real.pi * ε) ^ 2) (1 / Real.cos (Real.pi * ε) ^ 2)
  have hR_eq (y : ℝ) : turanNormPeak K ε y =
      R.eval (Real.sin (Real.pi * ε) ^ 2 / Real.cos (Real.pi * ε) ^ 2 +
        (1 / Real.cos (Real.pi * ε) ^ 2) * Real.cos (2 * Real.pi * y)) := by
    dsimp [turanNormPeak, turanPeak, turanChebArg, R, M]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C]
    rw [show Real.sin (Real.pi * ε) ^ 2 / Real.cos (Real.pi * ε) ^ 2 +
        1 / Real.cos (Real.pi * ε) ^ 2 * Real.cos (2 * Real.pi * y) =
        (Real.cos (2 * Real.pi * y) + Real.sin (Real.pi * ε) ^ 2) / Real.cos (Real.pi * ε) ^ 2 by
      ring]
    field_simp [hc₀_pos.ne']
  have hb_eq (y : ℝ) : Complex.ofReal (turanNormPeak K ε y) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, b k * stdChar ((k : ℝ) * y) := by rw [hR_eq y, hb y]
  refine ⟨b, ?_, hb_eq⟩
  have hint_lhs : (∫ y in (-1 / 2 : ℝ)..(1 / 2), Complex.ofReal (turanNormPeak K ε y)) = 1 := by
    rw [intervalIntegral.integral_ofReal]
    have hreal : (∫ y in (-1 / 2 : ℝ)..(1 / 2), turanNormPeak K ε y) = 1 := by
      dsimp [turanNormPeak]; rw [intervalIntegral.integral_div]; exact div_self hc₀_pos.ne'
    rw [hreal, Complex.ofReal_one]
  have hint_rhs : (∫ y in (-1 / 2 : ℝ)..(1 / 2),
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, b k * stdChar ((k : ℝ) * y)) = b 0 := by
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, intervalIntegral_stdChar_int]
      have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) M := by simp
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro hnot; exact absurd h0_mem hnot
    · intro k _; refine Continuous.intervalIntegrable ?_ _ _; unfold stdChar; fun_prop
  have heq := intervalIntegral.integral_congr (μ := volume) (a := (-1 / 2 : ℝ)) (b := 1 / 2)
    fun y _ ↦ hb_eq y
  rw [hint_lhs, hint_rhs] at heq; exact heq.symm

/-! ### Main localized quantitative Kronecker theorems -/

private lemma localizedKronecker_fin_one (a x ε : Fin 1 → ℝ)
    (hε : ∀ i : Fin 1, 0 < ε i ∧ ε i < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ m : Fin 1 → ℤ, m ≠ 0 → (∀ i : Fin 1, |m i| ≤ (turanCutoff 1 (ε i) : ℤ)) →
      δ ≤ |∑ i : Fin 1, (m i : ℝ) * a i|)
    {A B : ℝ} (hAB : 4 / δ ≤ B - A) :
    ∃ α ∈ Set.Icc A B, ∀ i : Fin 1, |α * a i - x i - round (α * a i - x i)| ≤ ε i := by
  have hm_ne : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num at this
  have hM_pos : 1 ≤ turanCutoff 1 (ε 0) := turanCutoff_pos le_rfl (hε 0).1 (hε 0).2
  have hδ_le : δ ≤ |a 0| := by
    simpa using hgap (fun _ ↦ 1) hm_ne fun i ↦ by
      fin_cases i; dsimp only; simp only [abs_one]; exact_mod_cast hM_pos
  have ha_pos : 0 < |a 0| := hδ.trans_le hδ_le
  have hlen : 4 ≤ (B - A) * |a 0| := by
    have h4 : 4 ≤ (B - A) * δ := (div_le_iff₀ hδ).mp hAB
    nlinarith [sub_nonneg.mpr (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hδ] : A ≤ B)]
  rcases lt_trichotomy 0 (a 0) with ha | ha | ha
  · rw [abs_of_pos ha] at hlen
    let n : ℤ := ⌈A * a 0 - x 0⌉
    have hn_lo : A * a 0 - x 0 ≤ n := Int.le_ceil _
    have hn_hi : (n : ℝ) ≤ B * a 0 - x 0 := by linarith [Int.ceil_lt_add_one (A * a 0 - x 0)]
    refine ⟨((n : ℝ) + x 0) / a 0, ⟨(le_div_iff₀ ha).mpr (by linarith),
      (div_le_iff₀ ha).mpr (by linarith)⟩, fun i ↦ ?_⟩
    fin_cases i; rw [Fin.zero_eta]
    rw [show ((n : ℝ) + x 0) / a 0 * a 0 - x 0 = (n : ℝ) by field_simp [ha.ne']; ring,
      round_intCast, sub_self, abs_zero]
    exact (hε 0).1.le
  · exact absurd (by simp [← ha]) ha_pos.ne'
  · rw [abs_of_neg ha] at hlen
    let n : ℤ := ⌈B * a 0 - x 0⌉
    have hn_lo : B * a 0 - x 0 ≤ n := Int.le_ceil _
    have hn_hi : (n : ℝ) ≤ A * a 0 - x 0 := by linarith [Int.ceil_lt_add_one (B * a 0 - x 0)]
    have hneg_pos : 0 < -a 0 := neg_pos.mpr ha
    refine ⟨((n : ℝ) + x 0) / a 0, ⟨?_, ?_⟩, fun i ↦ ?_⟩
    · have hdiv := (le_div_iff₀ hneg_pos).mpr (show A * (-a 0) ≤ -((n : ℝ) + x 0) by linarith)
      rwa [neg_div_neg_eq] at hdiv
    · have hdiv := (div_le_iff₀ hneg_pos).mpr (show -((n : ℝ) + x 0) ≤ B * (-a 0) by linarith)
      rwa [neg_div_neg_eq] at hdiv
    · fin_cases i; rw [Fin.zero_eta]
      rw [show ((n : ℝ) + x 0) / a 0 * a 0 - x 0 = (n : ℝ) by field_simp [ha.ne]; ring,
        round_intCast, sub_self, abs_zero]
      exact (hε 0).1.le

private lemma prod_le_sum_erase {K : ℕ} {P η : Fin K → ℝ}
    (hP : ∀ r, 0 ≤ P r) (hη : ∀ r, 0 ≤ η r) {r₁ : Fin K} (hr₁ : P r₁ ≤ η r₁) :
    (∏ r : Fin K, P r) ≤ ∑ r₀ : Fin K, η r₀ * ∏ r ∈ Finset.univ.erase r₀, P r :=
  calc (∏ r : Fin K, P r) = P r₁ * ∏ r ∈ Finset.univ.erase r₁, P r :=
        (Finset.mul_prod_erase Finset.univ P (Finset.mem_univ r₁)).symm
    _ ≤ η r₁ * ∏ r ∈ Finset.univ.erase r₁, P r :=
        mul_le_mul_of_nonneg_right hr₁ (Finset.prod_nonneg fun r _ ↦ hP r)
    _ ≤ ∑ r₀ : Fin K, η r₀ * ∏ r ∈ Finset.univ.erase r₀, P r :=
        Finset.single_le_sum (fun r₀ _ ↦ mul_nonneg (hη r₀) (Finset.prod_nonneg fun r _ ↦ hP r))
          (Finset.mem_univ r₁)

private lemma integral_kernel_mul_prod_turanNormPeak
    {K : ℕ} (hK : 1 ≤ K) (a x ε : Fin K → ℝ)
    (hε : ∀ i : Fin K, 0 < ε i ∧ ε i < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ m : Fin K → ℤ, m ≠ 0 → (∀ i : Fin K, |m i| ≤ (turanCutoff K (ε i) : ℤ)) →
      δ ≤ |∑ i : Fin K, (m i : ℝ) * a i|)
    (α₀ : ℝ) {ψ : ℝ → ℝ} {g₀ : ℝ} (hψ : Integrable ψ volume) (h0_val : (∫ u : ℝ, ψ u) = g₀)
    (hsupp : ∀ ξ : ℝ, 1 ≤ |ξ| →
      (∫ u : ℝ, (ψ u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ξ * u)) = 0)
    (s : Finset (Fin K)) :
    Integrable (fun u : ℝ ↦ ψ u * ∏ r ∈ s, turanNormPeak K (ε r) ((α₀ + u / δ) * a r - x r))
        volume ∧
      (∫ u : ℝ, ψ u * ∏ r ∈ s, turanNormPeak K (ε r) ((α₀ + u / δ) * a r - x r)) = g₀ := by
  classical
  choose b hb0 hb using fun r : Fin K ↦ exists_trigPoly_turanNormPeak hK (hε r).1 (hε r).2
  let tSet (r : Fin K) : Finset ℤ :=
    if r ∈ s then Finset.Icc (-(turanCutoff K (ε r) : ℤ)) (turanCutoff K (ε r)) else {0}
  let box : Finset (Fin K → ℤ) := Fintype.piFinset tSet
  let coeff (m : Fin K → ℤ) : ℂ :=
    ∏ r : Fin K, b r (m r) * stdChar ((m r : ℝ) * (α₀ * a r - x r))
  let freq (m : Fin K → ℤ) : ℝ := (∑ r : Fin K, (m r : ℝ) * a r) / δ
  have hexpand (u : ℝ) :
      Complex.ofReal (ψ u * ∏ r ∈ s, turanNormPeak K (ε r) ((α₀ + u / δ) * a r - x r)) =
        ∑ m ∈ box, coeff m *
          ((ψ u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * freq m * u)) := by
    have hprod_s :
        Complex.ofReal (∏ r ∈ s, turanNormPeak K (ε r) ((α₀ + u / δ) * a r - x r)) =
        ∏ r : Fin K, ∑ k ∈ tSet r, b r k * stdChar ((k : ℝ) * ((α₀ + u / δ) * a r - x r)) := by
      rw [Complex.ofReal_prod, ← Finset.prod_subset (Finset.subset_univ s)]
      · exact Finset.prod_congr rfl fun r hr ↦ by simp only [tSet, hr, ↓reduceIte, hb r]
      · intro r _ hrs; simp [tSet, hrs, hb0 r, stdChar_zero]
    rw [Complex.ofReal_mul, hprod_s, Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfactor (r : Fin K) :
        b r (m r) * stdChar ((m r : ℝ) * ((α₀ + u / δ) * a r - x r)) =
          (b r (m r) * stdChar ((m r : ℝ) * (α₀ * a r - x r))) *
            stdChar (((m r : ℝ) * a r / δ) * u) := by
      rw [mul_assoc, ← stdChar_add]; congr 2; ring
    have hsplit_char : (∏ r : Fin K,
          b r (m r) * stdChar ((m r : ℝ) * ((α₀ + u / δ) * a r - x r))) =
        coeff m * Complex.exp (2 * Real.pi * Complex.I * freq m * u) := by
      rw [Finset.prod_congr rfl (fun r _ ↦ hfactor r), Finset.prod_mul_distrib]; congr 1
      simp only [stdChar, ← Complex.exp_sum]; congr 1; dsimp [freq]
      rw [Finset.sum_div]; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit_char]; ring
  have hterm_int : ∀ m ∈ box, Integrable (fun u : ℝ ↦
      coeff m * ((ψ u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * freq m * u))) volume := by
    intro m _
    refine Integrable.const_mul (hψ.norm.mono'
      (hψ.ofReal.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (ae_of_all _ fun u ↦ ?_)) (coeff m)
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * freq m * u)‖ = 1 := by
      simpa [stdChar, mul_assoc] using norm_stdChar (freq m * u)
    rw [norm_mul, Complex.norm_real, hexp1, mul_one]
  have hsum_int : Integrable (fun u : ℝ ↦
      Complex.ofReal (ψ u * ∏ r ∈ s, turanNormPeak K (ε r) ((α₀ + u / δ) * a r - x r))) volume :=
    (integrable_finsetSum box hterm_int).congr (ae_of_all _ fun u ↦ (hexpand u).symm)
  refine ⟨by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hsum_int.re, ?_⟩
  apply Complex.ofReal_injective
  have hc_prod : (∫ u : ℝ,
      Complex.ofReal (ψ u * ∏ r ∈ s, turanNormPeak K (ε r) ((α₀ + u / δ) * a r - x r))) =
      Complex.ofReal (∫ u : ℝ,
        ψ u * ∏ r ∈ s, turanNormPeak K (ε r) ((α₀ + u / δ) * a r - x r)) :=
    Complex.ofRealLI.integral_comp_comm _
  rw [← hc_prod, integral_congr_ae (ae_of_all _ hexpand), integral_finsetSum box hterm_int]
  have h0_mem : (0 : Fin K → ℤ) ∈ box := by
    rw [Fintype.mem_piFinset]; intro r; dsimp [tSet]; split_ifs <;> simp
  rw [Finset.sum_eq_single (0 : Fin K → ℤ)]
  · have hc0 : coeff 0 = 1 := Finset.prod_eq_one fun r _ ↦ by simp [hb0 r, stdChar_zero]
    rw [integral_const_mul, hc0, one_mul, show freq 0 = 0 by simp [freq]]
    have hc_ψ : (∫ u : ℝ, Complex.ofReal (ψ u)) = Complex.ofReal (∫ u : ℝ, ψ u) :=
      Complex.ofRealLI.integral_comp_comm ψ
    rw [(integral_congr_ae (ae_of_all _ fun _ ↦ by simp)).trans hc_ψ, h0_val]
  · intro m hm hm0
    rw [integral_const_mul]; rw [Fintype.mem_piFinset] at hm
    have hm_bound (r : Fin K) : |m r| ≤ (turanCutoff K (ε r) : ℤ) := by
      have hmr := hm r; dsimp [tSet] at hmr
      split_ifs at hmr <;> [exact abs_le.mpr (Finset.mem_Icc.mp hmr);
        simp [Finset.mem_singleton.mp hmr]]
    rw [hsupp (freq m) (by rw [abs_div, abs_of_pos hδ, one_le_div hδ]; exact hgap m hm0 hm_bound),
      mul_zero]
  · intro hnot; exact absurd h0_mem hnot

/-- **Turán's Localized Quantitative Kronecker Theorem (`Fin K` closed-interval form).**
Given $K \ge 1$, real frequencies $a_i$, shifts $x_i$, tolerances $\varepsilon_i \in (0, 1/2)$,
and a positive lower bound $\delta > 0$ on $|\sum_i m_i a_i|$ over all nonzero integer vectors
$m \in \mathbb{Z}^K \setminus \{0\}$ with $|m_i| \le M(K, \varepsilon_i)$, every closed interval
$[A, B]$ of length $B - A \ge 4 / \delta$ contains a multiplier $\alpha \in [A, B]$ satisfying
$|\alpha a_i - x_i - \mathrm{round}(\alpha a_i - x_i)| \le \varepsilon_i$ for all $i$. -/
theorem localizedKronecker_fin {K : ℕ} (hK : 0 < K) (a x ε : Fin K → ℝ)
    (hε : ∀ i : Fin K, 0 < ε i ∧ ε i < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ m : Fin K → ℤ, m ≠ 0 →
      (∀ i : Fin K, |m i| ≤ (turanCutoff K (ε i) : ℤ)) →
      δ ≤ |∑ i : Fin K, (m i : ℝ) * a i|)
    {A B : ℝ} (hAB : 4 / δ ≤ B - A) :
    ∃ α ∈ Set.Icc A B, ∀ i : Fin K, |α * a i - x i - round (α * a i - x i)| ≤ ε i := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK) with hK1 | hK2
  · subst hK1; exact localizedKronecker_fin_one a x ε hε hδ hgap hAB
  · by_contra! hbad; classical
    let α₀ : ℝ := (A + B) / 2
    let α (u : ℝ) : ℝ := α₀ + u / δ
    let η (r : Fin K) : ℝ := (turanPeakAvg K (ε r))⁻¹
    have hK1 : 1 ≤ K := hK2.le
    have hη_pos (r : Fin K) : 0 < η r := inv_pos.mpr (turanPeakAvg_pos hK1 (hε r).1 (hε r).2)
    have hP_nonneg (r : Fin K) (y : ℝ) : 0 ≤ turanNormPeak K (ε r) y :=
      div_nonneg (turanPeak_nonneg _ (hε r).1 (hε r).2 y)
        (turanPeakAvg_pos hK1 (hε r).1 (hε r).2).le
    have hP_le_η (r : Fin K) {y : ℝ} (hy : ε r ≤ |y - round y|) :
        turanNormPeak K (ε r) y ≤ η r := by
      dsimp [turanNormPeak, η]; rw [← one_div]
      exact div_le_div_of_nonneg_right (turanPeak_le_one_of_le_distInt _ (hε r).1 (hε r).2 hy)
        (turanPeakAvg_pos hK1 (hε r).1 (hε r).2).le
    obtain ⟨hlhs_int, hlhs_eq⟩ := integral_kernel_mul_prod_turanNormPeak hK1 a x ε hε hδ hgap α₀
      integrable_turanMinorantKernel integral_turanMinorantKernel
      (fun _ hξ ↦ integral_turanMinorantKernel_mul_cexp_eq_zero hξ) Finset.univ
    have hrhs (r₀ : Fin K) := integral_kernel_mul_prod_turanNormPeak hK1 a x ε hε hδ hgap α₀
      integrable_turanMajorantKernel integral_turanMajorantKernel
      (fun _ hξ ↦ integral_turanMajorantKernel_mul_cexp_eq_zero hξ) (Finset.univ.erase r₀)
    have hpt (u : ℝ) :
        turanMinorantKernel u * ∏ r : Fin K, turanNormPeak K (ε r) (α u * a r - x r) ≤
          ∑ r₀ : Fin K, η r₀ * (turanMajorantKernel u *
            ∏ r ∈ Finset.univ.erase r₀, turanNormPeak K (ε r) (α u * a r - x r)) := by
      let P (r : Fin K) : ℝ := turanNormPeak K (ε r) (α u * a r - x r)
      have hP (r : Fin K) : 0 ≤ P r := hP_nonneg r _
      have hprod_nonneg : 0 ≤ ∏ r : Fin K, P r := Finset.prod_nonneg fun r _ ↦ hP r
      have hrhs_nonneg : 0 ≤ ∑ r₀ : Fin K, η r₀ *
          (turanMajorantKernel u * ∏ r ∈ Finset.univ.erase r₀, P r) :=
        Finset.sum_nonneg fun r₀ _ ↦ mul_nonneg (hη_pos r₀).le
          (mul_nonneg (turanMajorantKernel_nonneg u) (Finset.prod_nonneg fun r _ ↦ hP r))
      change turanMinorantKernel u * ∏ r : Fin K, P r ≤
        ∑ r₀ : Fin K, η r₀ * (turanMajorantKernel u * ∏ r ∈ Finset.univ.erase r₀, P r)
      rcases le_or_gt |u| 2 with hu2 | hu2
      · have hu_Icc : u ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp hu2
        have hα_mem : α u ∈ Set.Icc A B := by
          have hu_div : |u / δ| ≤ (B - A) / 2 := by
            rw [abs_div, abs_of_pos hδ]
            exact (div_le_div_of_nonneg_right hu2 hδ.le).trans
              (by rw [show 2 / δ = (4 / δ) / 2 by ring]; linarith)
          have hbounds := abs_le.mp hu_div; dsimp [α, α₀]; constructor <;> linarith
        obtain ⟨r₁, hr₁⟩ := hbad (α u) hα_mem
        have hsum_nonneg : 0 ≤ ∑ r₀ : Fin K, η r₀ * ∏ r ∈ Finset.univ.erase r₀, P r :=
          Finset.sum_nonneg fun r₀ _ ↦ mul_nonneg (hη_pos r₀).le (Finset.prod_nonneg fun r _ ↦ hP r)
        calc turanMinorantKernel u * ∏ r : Fin K, P r
            ≤ ∏ r : Fin K, P r :=
              mul_le_of_le_one_left hprod_nonneg (turanMinorantKernel_le_one u)
          _ ≤ ∑ r₀ : Fin K, η r₀ * ∏ r ∈ Finset.univ.erase r₀, P r :=
              prod_le_sum_erase hP (fun r ↦ (hη_pos r).le) (hP_le_η r₁ hr₁.le)
          _ ≤ turanMajorantKernel u * ∑ r₀ : Fin K, η r₀ * ∏ r ∈ Finset.univ.erase r₀, P r :=
              le_mul_of_one_le_left hsum_nonneg (one_le_turanMajorantKernel_of_mem_Icc hu_Icc)
          _ = ∑ r₀ : Fin K, η r₀ * (turanMajorantKernel u * ∏ r ∈ Finset.univ.erase r₀, P r) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact (mul_nonpos_of_nonpos_of_nonneg
          (turanMinorantKernel_nonpos_of_two_le_abs hu2.le) hprod_nonneg).trans hrhs_nonneg
    have hint_le := integral_mono hlhs_int
      (integrable_finsetSum Finset.univ fun r₀ _ ↦ (hrhs r₀).1.const_mul (η r₀)) hpt
    have hrhs_eval : (∫ u : ℝ, ∑ r₀ : Fin K, η r₀ * (turanMajorantKernel u *
          ∏ r ∈ Finset.univ.erase r₀, turanNormPeak K (ε r) (α u * a r - x r))) =
        (∑ r₀ : Fin K, η r₀) * Real.pi ^ 2 := by
      rw [integral_finsetSum Finset.univ (fun r₀ _ ↦ (hrhs r₀).1.const_mul (η r₀)), Finset.sum_mul]
      exact Finset.sum_congr rfl fun r₀ _ ↦ by rw [integral_const_mul, (hrhs r₀).2]
    rw [hlhs_eq, hrhs_eval] at hint_le
    have hsum_η : ∑ r₀ : Fin K, η r₀ ≤ 1 / 16 := by
      have hsum_lt : ∑ r₀ : Fin K, η r₀ ≤ ∑ _r₀ : Fin K, (1 / (2 * (K : ℝ) ^ 4)) :=
        Finset.sum_le_sum fun r₀ _ ↦ (inv_turanPeakAvg_lt hK1 (hε r₀).1 (hε r₀).2).le
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
      have hK_ge2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK2
      have hK_pos : (0 : ℝ) < K := by positivity
      have hK3 : (8 : ℝ) ≤ (K : ℝ) ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (K : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hK_ge2 3
      rw [show (K : ℝ) * (1 / (2 * (K : ℝ) ^ 4)) = 1 / (2 * (K : ℝ) ^ 3) by
        field_simp [hK_pos.ne']] at hsum_lt
      exact hsum_lt.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
    have hpi_lo : 11 / 9 ≤ 4 / 3 - 1 / Real.pi ^ 2 := by
      have h9 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      linarith [(div_le_div_iff₀ (by positivity : 0 < Real.pi ^ 2) (by norm_num)).mpr
        (by linarith : (1 : ℝ) * 9 ≤ 1 * Real.pi ^ 2)]
    have hpi_hi : (∑ r₀ : Fin K, η r₀) * Real.pi ^ 2 < 1 := by
      have h16 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
      nlinarith [sq_pos_of_pos Real.pi_pos]
    linarith

/-- **Turán's Localized Quantitative Kronecker Theorem (`Fin K` open-interval form).**
Under the strict interval-length condition $4 / \delta < B - A$, there exists a multiplier $\alpha$
in the open interval $(A, B)$ satisfying
$|\alpha a_i - x_i - \mathrm{round}(\alpha a_i - x_i)| \le \varepsilon_i$ for all $i$. -/
theorem localizedKronecker_fin_Ioo {K : ℕ} (hK : 0 < K) (a x ε : Fin K → ℝ)
    (hε : ∀ i : Fin K, 0 < ε i ∧ ε i < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ m : Fin K → ℤ, m ≠ 0 →
      (∀ i : Fin K, |m i| ≤ (turanCutoff K (ε i) : ℤ)) →
      δ ≤ |∑ i : Fin K, (m i : ℝ) * a i|)
    {A B : ℝ} (hAB : 4 / δ < B - A) :
    ∃ α ∈ Set.Ioo A B, ∀ i : Fin K, |α * a i - x i - round (α * a i - x i)| ≤ ε i := by
  let η : ℝ := (B - A - 4 / δ) / 3
  obtain ⟨α, hα, happrox⟩ := localizedKronecker_fin hK a x ε hε hδ hgap
    (A := A + η) (B := B - η) (by dsimp [η]; linarith)
  exact ⟨α, ⟨by dsimp [η] at hα; linarith [hα.1], by dsimp [η] at hα; linarith [hα.2]⟩, happrox⟩

/-- **Turán's Localized Quantitative Kronecker Theorem (`Finset.Icc 1 K` closed-interval form).**
Convenience wrapper indexed over $n \in \{1, \dots, K\}$. -/
theorem localizedKronecker_Icc {K : ℕ} (hK : 0 < K) (a x ε : ℕ → ℝ)
    (hε : ∀ n ∈ Finset.Icc 1 K, 0 < ε n ∧ ε n < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ m : ℕ → ℤ, (∃ n ∈ Finset.Icc 1 K, m n ≠ 0) →
      (∀ n ∈ Finset.Icc 1 K, |m n| ≤ (turanCutoff K (ε n) : ℤ)) →
      δ ≤ |∑ n ∈ Finset.Icc 1 K, (m n : ℝ) * a n|)
    {A B : ℝ} (hAB : 4 / δ ≤ B - A) :
    ∃ α ∈ Set.Icc A B, ∀ n ∈ Finset.Icc 1 K,
      |α * a n - x n - round (α * a n - x n)| ≤ ε n := by
  have hmem (i : Fin K) : (i : ℕ) + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨α, hα, happrox⟩ := localizedKronecker_fin hK
    (fun i ↦ a ((i : ℕ) + 1)) (fun i ↦ x ((i : ℕ) + 1)) (fun i ↦ ε ((i : ℕ) + 1))
    (fun i ↦ hε _ (hmem i)) hδ
    (fun m hm0 hm_le ↦ by
      let m' : ℕ → ℤ := fun n ↦ if h : 1 ≤ n ∧ n ≤ K then m ⟨n - 1, by omega⟩ else 0
      have hex : ∃ n ∈ Finset.Icc 1 K, m' n ≠ 0 := by
        obtain ⟨i, hi⟩ : ∃ i : Fin K, m i ≠ 0 := by by_contra! hall; exact hm0 (funext hall)
        have hcond : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ K := ⟨by omega, by omega⟩
        exact ⟨(i : ℕ) + 1, hmem i, by simpa [m', hcond] using hi⟩
      have hle' : ∀ n ∈ Finset.Icc 1 K, |m' n| ≤ (turanCutoff K (ε n) : ℤ) := fun n hn ↦ by
        have hcond := Finset.mem_Icc.mp hn
        have hsub : n - 1 + 1 = n := by omega
        have hval := hm_le ⟨n - 1, by omega⟩; dsimp only at hval; simpa [m', hcond, hsub] using hval
      have hsum : (∑ n ∈ Finset.Icc 1 K, (m' n : ℝ) * a n) =
          ∑ i : Fin K, (m i : ℝ) * a ((i : ℕ) + 1) := by
        refine Finset.sum_bij (fun n hn ↦ ⟨n - 1, by have := Finset.mem_Icc.mp hn; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ (fun i _ ↦ ⟨(i : ℕ) + 1, hmem i, by ext; simp⟩) ?_
        · intro n₁ hn₁ n₂ hn₂ heq
          have h1 := Finset.mem_Icc.mp hn₁; have h2 := Finset.mem_Icc.mp hn₂
          have := congrArg Fin.val heq; dsimp at this; omega
        · intro n hn
          have hcond := Finset.mem_Icc.mp hn
          have hsub : n - 1 + 1 = n := by omega
          simp [m', hcond, hsub]
      rw [← hsum]; exact hgap m' hex hle') hAB
  refine ⟨α, hα, fun n hn ↦ ?_⟩
  have hcond := Finset.mem_Icc.mp hn
  have hsub : n - 1 + 1 = n := by omega
  have hi := happrox ⟨n - 1, by omega⟩; dsimp only at hi; simpa [hsub] using hi

/-- **Turán's Localized Quantitative Kronecker Theorem (`Finset.Icc 1 K` open-interval form).** -/
theorem localizedKronecker_Icc_Ioo {K : ℕ} (hK : 0 < K) (a x ε : ℕ → ℝ)
    (hε : ∀ n ∈ Finset.Icc 1 K, 0 < ε n ∧ ε n < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ m : ℕ → ℤ, (∃ n ∈ Finset.Icc 1 K, m n ≠ 0) →
      (∀ n ∈ Finset.Icc 1 K, |m n| ≤ (turanCutoff K (ε n) : ℤ)) →
      δ ≤ |∑ n ∈ Finset.Icc 1 K, (m n : ℝ) * a n|)
    {A B : ℝ} (hAB : 4 / δ < B - A) :
    ∃ α ∈ Set.Ioo A B, ∀ n ∈ Finset.Icc 1 K,
      |α * a n - x n - round (α * a n - x n)| ≤ ε n := by
  let η : ℝ := (B - A - 4 / δ) / 3
  obtain ⟨α, hα, happrox⟩ := localizedKronecker_Icc hK a x ε hε hδ hgap
    (A := A + η) (B := B - η) (by dsimp [η]; linarith)
  exact ⟨α, ⟨by dsimp [η] at hα; linarith [hα.1], by dsimp [η] at hα; linarith [hα.2]⟩, happrox⟩

/-! ### Non-vacuity and sharpness witnesses -/

/-- Active two-dimensional (`Fin 2`) positive witness for
`PaperLib.Real.localizedKronecker_fin`: at frequencies $a = (1, 30)$, inhomogeneous shifts
$x = (1/3, 2/5)$, and tolerances $\varepsilon = (1/4, 1/4)$, the linear-form gap condition holds
with $\delta = 1$ and produces a simultaneous multiplier $\alpha \in [0, 4]$. -/
theorem exists_mem_Icc_localizedKronecker_fin_two :
    ∃ α ∈ Set.Icc (0 : ℝ) 4, ∀ i : Fin 2,
      |α * (![1, 30] i : ℝ) - ![1 / 3, 2 / 5] i -
        round (α * (![1, 30] i : ℝ) - ![1 / 3, 2 / 5] i)| ≤ (1 / 4 : ℝ) := by
  have hcut : turanCutoff 2 (1 / 4 : ℝ) ≤ 28 := by
    rw [turanCutoff_def, Nat.ceil_le]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ) / (1 / 4 : ℝ))]
  refine localizedKronecker_fin (by norm_num) ![1, 30] ![1 / 3, 2 / 5] (fun _ ↦ 1 / 4)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) (δ := 1) zero_lt_one ?_ (by norm_num)
  intro m hm0 hm_le
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hm0_le : |m 0| ≤ 28 := (hm_le 0).trans (Nat.cast_le.mpr hcut)
  rcases eq_or_ne (m 1) 0 with hm1 | hm1
  · have hm0_ne : m 0 ≠ 0 := fun h0 ↦ hm0 (by ext i; fin_cases i <;> simp [h0, hm1])
    simp only [hm1, Int.cast_zero, zero_mul, add_zero, mul_one, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm0_ne
  · have htri : (30 : ℝ) * |(m 1 : ℝ)| - |(m 0 : ℝ)| ≤ |(m 0 : ℝ) * 1 + (m 1 : ℝ) * 30| := by
      have h := abs_sub_abs_le_abs_sub ((m 1 : ℝ) * 30) (-(m 0 : ℝ))
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 30), sub_neg_eq_add, add_comm] at h
      simpa [mul_comm] using h
    have hm1_real : (1 : ℝ) ≤ |(m 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hm1
    have hm0_real : |(m 0 : ℝ)| ≤ 28 := by exact_mod_cast hm0_le
    linarith

/-- Sharpness of the non-resonance hypothesis $\delta > 0$ in
`PaperLib.Real.localizedKronecker_fin`: at $K = 2$, $a = (1, 1)$, $x = (0, 1/2)$, and
$\varepsilon = (1/5, 1/5)$, the nonzero bounded integer vector $m = (1, -1)$ satisfies
$|m_i| \le M(2, 1/5)$ and $\sum_i m_i a_i = 0$, and no real multiplier $\alpha \in \mathbb{R}$
satisfies both Diophantine inequalities simultaneously. -/
theorem not_exists_localizedKronecker_of_resonant_fin_two :
    (∃ m : Fin 2 → ℤ, m ≠ 0 ∧
        (∀ i : Fin 2, |m i| ≤ (turanCutoff 2 (1 / 5 : ℝ) : ℤ)) ∧
        ∑ i : Fin 2, (m i : ℝ) * (![1, 1] i : ℝ) = 0) ∧
      ¬ ∃ α : ℝ, ∀ i : Fin 2,
        |α * (![1, 1] i : ℝ) - ![0, 1 / 2] i -
          round (α * (![1, 1] i : ℝ) - ![0, 1 / 2] i)| ≤ (1 / 5 : ℝ) := by
  refine ⟨⟨![1, -1], fun h ↦ by have := congr_fun h 0; norm_num at this, fun i ↦ ?_,
    by rw [Fin.sum_univ_two]; norm_num⟩, ?_⟩
  · have hpos : (1 : ℤ) ≤ turanCutoff 2 (1 / 5 : ℝ) := by
      exact_mod_cast turanCutoff_pos (by norm_num) (by norm_num) (by norm_num)
    fin_cases i <;> simpa using hpos
  · rintro ⟨α, hα⟩
    have h0 := hα 0; have h1 := hα 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
      sub_zero] at h0 h1
    set n₀ : ℤ := round α; set n₁ : ℤ := round (α - 1 / 2)
    have hdiff : |(n₀ - n₁ : ℝ) - 1 / 2| ≤ 2 / 5 := by
      have htri := abs_sub (α - 1 / 2 - n₁) (α - n₀)
      rw [show (α - 1 / 2 - n₁) - (α - n₀) = (n₀ - n₁ : ℝ) - 1 / 2 by ring] at htri; linarith
    have hodd_ge : (1 : ℝ) ≤ |((2 * (n₀ - n₁) - 1 : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (by omega : (2 * (n₀ - n₁) - 1 : ℤ) ≠ 0)
    have hodd_le : |((2 * (n₀ - n₁) - 1 : ℤ) : ℝ)| ≤ 4 / 5 := by
      rw [show ((2 * (n₀ - n₁) - 1 : ℤ) : ℝ) = 2 * ((n₀ - n₁ : ℝ) - 1 / 2) by push_cast; ring,
        abs_mul, abs_of_pos two_pos]; linarith
    linarith

/-- Sharpness of the quantitative interval-length lower bound in
`PaperLib.Real.localizedKronecker_fin`: at $K = 2$, $a = (1, 30)$, $x = (1/2, 0)$, and
$\varepsilon = (1/4, 1/4)$ (where the linear-form gap holds with $\delta = 1 > 0$), the short
interval $[0, 1/5]$ of length $1/5 < 4 / \delta$ contains no valid multiplier $\alpha$. -/
theorem not_exists_mem_Icc_localizedKronecker_short_interval :
    ¬ ∃ α ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ i : Fin 2,
      |α * (![1, 30] i : ℝ) - ![1 / 2, 0] i -
        round (α * (![1, 30] i : ℝ) - ![1 / 2, 0] i)| ≤ (1 / 4 : ℝ) := by
  rintro ⟨α, hα, happrox⟩
  have h0 := happrox 0; simp only [Matrix.cons_val_zero, mul_one] at h0
  set n : ℤ := round (α - 1 / 2)
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
    linarith [(by linarith [hα.1] : (1 / 2 : ℝ) ≤ α - 1 / 2 - n).trans (le_abs_self _)]
  · rw [hn, Int.cast_zero, sub_zero] at h0
    linarith [(by linarith [hα.2] : (3 / 10 : ℝ) ≤ -(α - 1 / 2)).trans (neg_le_abs _)]
  · have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [(by linarith [hα.2] : (1 : ℝ) ≤ -(α - 1 / 2 - n)).trans (neg_le_abs _)]

end PaperLib.Real
