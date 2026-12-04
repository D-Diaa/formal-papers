module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Complex Laplace Moments and Bilateral Exponential-Trigonometric Integrals

This module evaluates half-line complex polynomial-exponential Laplace moments, half-line real
cosine and sine Laplace transforms, full-line bilateral weight and parity-classified
exponential-trigonometric integrals, and the explicit low-order closed forms appearing in
weighted empirical characteristic function statistics.

## Main declarations

* `PaperLib.Real.integrableOn_pow_mul_cexp_neg_mul_Ioi`,
  `PaperLib.Real.integral_pow_mul_cexp_neg_mul_Ioi`:
  integrability and evaluation $\int_0^\infty t^m \mathrm{e}^{-a t}\,dt = m! / a^{m+1}$ for
  $\mathrm{Re}(a) > 0$ and $m \in \mathbb{N}$.
* `PaperLib.Real.integrableOn_pow_mul_cos_mul_exp_neg_Ioi`,
  `PaperLib.Real.integrableOn_pow_mul_sin_mul_exp_neg_Ioi`,
  `PaperLib.Real.integral_pow_mul_cos_mul_exp_neg_Ioi`,
  `PaperLib.Real.integral_pow_mul_sin_mul_exp_neg_Ioi`:
  half-line cosine and sine Laplace transforms for $\lambda > 0$, $z \in \mathbb{R}$, and
  $m \in \mathbb{N}$.
* `PaperLib.Real.integrable_abs_pow_mul_exp_neg_abs`,
  `PaperLib.Real.integral_abs_pow_mul_exp_neg_abs`:
  full-line bilateral weight integrability and evaluation
  $\int_{-\infty}^\infty |t|^m \mathrm{e}^{-\lambda |t|}\,dt = 2 m! / \lambda^{m+1}$.
* `PaperLib.Real.integrable_pow_mul_cos_mul_exp_neg_abs`,
  `PaperLib.Real.integrable_pow_mul_sin_mul_exp_neg_abs`,
  `PaperLib.Real.integral_pow_mul_cos_mul_exp_neg_abs_even`,
  `PaperLib.Real.integral_pow_mul_cos_mul_exp_neg_abs_odd`,
  `PaperLib.Real.integral_pow_mul_sin_mul_exp_neg_abs_even`,
  `PaperLib.Real.integral_pow_mul_sin_mul_exp_neg_abs_odd`:
  full-line integrability and parity-split closed forms for $t^m \cos(tz) \mathrm{e}^{-\lambda |t|}$
  and $t^m \sin(tz) \mathrm{e}^{-\lambda |t|}$.
* `PaperLib.Real.integral_cos_mul_exp_neg_abs`,
  `PaperLib.Real.integral_sq_mul_cos_mul_exp_neg_abs`,
  `PaperLib.Real.integral_mul_sin_mul_exp_neg_abs`,
  `PaperLib.Real.integral_pow_four_mul_cos_mul_exp_neg_abs`,
  `PaperLib.Real.integral_pow_three_mul_sin_mul_exp_neg_abs`:
  explicit rational closed forms for $m = 0, 1, 2, 3, 4$.

## References

* N. Henze and S. G. Meintanis, *Recent and classical tests for exponentiality: a partial review
  with comparisons*, Metrika **61** (2005), 29–45, DOI: 10.1007/s001840400322.
* A. Feuerverger and R. A. Mureika, *The Empirical Characteristic Function and Its Applications*,
  The Annals of Statistics **5** (1977), 88–97, DOI: 10.1214/aos/1176343742.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, 1999,
  DOI: 10.1002/9780470316962.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer, Cham, 2021, DOI: 10.1007/978-3-030-61871-1.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Real

open _root_.Real

/-! ### Half-line complex Laplace moments -/

private lemma norm_pow_mul_cexp_neg_mul {t : ℝ} (ht : 0 ≤ t) (a : ℂ) (m : ℕ) :
    ‖(t : ℂ) ^ m * Complex.exp (-a * t)‖ = t ^ m * exp (-(a.re * t)) := by
  rw [norm_mul, norm_pow, Complex.norm_real, _root_.Real.norm_of_nonneg ht, Complex.norm_exp]
  simp [neg_mul]

/-- For $\mathrm{Re}(a) > 0$ and $m \in \mathbb{N}$, the complex monomial-exponential integrand
$t \mapsto t^m \mathrm{e}^{-a t}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_pow_mul_cexp_neg_mul_Ioi {a : ℂ} (ha : 0 < a.re) (m : ℕ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ m * Complex.exp (-a * t)) (Set.Ioi 0) := by
  have hreal := TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi m ha
  refine hreal.mono'
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ m * Complex.exp (-a * t)).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_pow_mul_cexp_neg_mul (le_of_lt ht) a m]

private lemma tendsto_pow_mul_cexp_neg_mul_atTop {a : ℂ} (ha : 0 < a.re) (m : ℕ) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ m * Complex.exp (-a * t)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hreal : Tendsto (fun t : ℝ ↦ t ^ m * exp (-(a.re * t))) atTop (𝓝 0) := by
    have hbase := (tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (tendsto_id.const_mul_atTop ha)
    have hdiv := hbase.div_const (a.re ^ m)
    rw [zero_div] at hdiv
    refine hdiv.congr' (eventually_atTop.mpr ⟨0, fun t _ ↦ ?_⟩)
    simp only [Function.comp_apply, id_eq, mul_pow]
    rw [mul_div_right_comm, mul_div_cancel_left₀ _ (pow_ne_zero m ha.ne')]
  refine hreal.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
  exact (norm_pow_mul_cexp_neg_mul ht a m).symm

/-- For $\mathrm{Re}(a) > 0$ and $m \in \mathbb{N}$,
$\int_0^\infty t^m \mathrm{e}^{-a t}\,dt = m! / a^{m+1}$. -/
theorem integral_pow_mul_cexp_neg_mul_Ioi {a : ℂ} (ha : 0 < a.re) (m : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ m * Complex.exp (-a * t) =
      (Nat.factorial m : ℂ) / a ^ (m + 1) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  induction m with
  | zero =>
    have h0 := integral_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0
    simpa [one_div] using h0
  | succ m ih =>
    let u : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (m + 1)
    let u' : ℝ → ℂ := fun t ↦ ((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m
    let v : ℝ → ℂ := fun t ↦ -Complex.exp (-a * t) / a
    let v' : ℝ → ℂ := fun t ↦ Complex.exp (-a * t)
    have hu : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' t) t := fun t _ ↦ by
      simpa [u, u'] using (hasDerivAt_pow (m + 1) (t : ℂ)).comp_ofReal
    have hv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun x : ℂ ↦ -a * x) (-a) (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul (-a)
      convert (hlin.cexp.neg.div_const a).comp_ofReal using 1
      dsimp [v']
      rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ ha0]
    have huv' : IntegrableOn (u * v') (Set.Ioi 0) :=
      integrableOn_pow_mul_cexp_neg_mul_Ioi ha (m + 1)
    have hu'v : IntegrableOn (u' * v) (Set.Ioi 0) := by
      have hbase := (integrableOn_pow_mul_cexp_neg_mul_Ioi ha m).const_mul
        (-(((m + 1 : ℕ) : ℂ) / a))
      exact IntegrableOn.congr_fun hbase (fun t _ ↦ by dsimp [u', v]; ring) measurableSet_Ioi
    have h0 : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (u * v) := by
        dsimp [u, v]
        fun_prop
      have hval : (u * v) 0 = 0 := by
        simp [u, v]
      exact hval ▸ hcont.continuousWithinAt
    have htop : Tendsto (u * v) atTop (𝓝 0) := by
      have hlim := ((tendsto_pow_mul_cexp_neg_mul_atTop ha (m + 1)).div_const a).neg
      rw [zero_div, neg_zero] at hlim
      refine hlim.congr fun t ↦ ?_
      dsimp [u, v]
      ring
    have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h0 htop
    have hlhs : ∫ t in Set.Ioi (0 : ℝ), u t * v' t =
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (m + 1) * Complex.exp (-a * t) := rfl
    have hrhs : ∫ t in Set.Ioi (0 : ℝ), u' t * v t =
        -(((m + 1 : ℕ) : ℂ) / a) *
          ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ m * Complex.exp (-a * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp [u', v]
      ring
    rw [hlhs, sub_self, zero_sub, hrhs, ih] at hibp
    rw [hibp, Nat.factorial_succ]
    push_cast
    field_simp [ha0]
    ring

/-! ### Half-line real cosine and sine Laplace transforms -/

private lemma pow_mul_cexp_neg_sub_I_mul_eq (lam z t : ℝ) (m : ℕ) :
    (t : ℂ) ^ m * Complex.exp (-((lam : ℂ) - Complex.I * z) * t) =
      ((t ^ m * cos (t * z) * exp (-lam * t) : ℝ) : ℂ) +
        ((t ^ m * sin (t * z) * exp (-lam * t) : ℝ) : ℂ) * Complex.I := by
  have hexp : -((lam : ℂ) - Complex.I * z) * t =
      ((-lam * t : ℝ) : ℂ) + ((t * z : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_pow]
  push_cast
  ring

private lemma re_pow_mul_cexp_neg_sub_I_mul (lam z t : ℝ) (m : ℕ) :
    ((t : ℂ) ^ m * Complex.exp (-((lam : ℂ) - Complex.I * z) * t)).re =
      t ^ m * cos (t * z) * exp (-lam * t) := by
  rw [pow_mul_cexp_neg_sub_I_mul_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

private lemma im_pow_mul_cexp_neg_sub_I_mul (lam z t : ℝ) (m : ℕ) :
    ((t : ℂ) ^ m * Complex.exp (-((lam : ℂ) - Complex.I * z) * t)).im =
      t ^ m * sin (t * z) * exp (-lam * t) := by
  rw [pow_mul_cexp_neg_sub_I_mul_eq]
  simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_one, mul_zero, add_zero, zero_add]

private lemma cfactorial_div_sub_mul_I_pow {lam : ℝ} (hlam : 0 < lam) (z : ℝ) (m : ℕ) :
    (Nat.factorial m : ℂ) / ((lam : ℂ) - Complex.I * z) ^ (m + 1) =
      ((Nat.factorial m : ℂ) * ((lam : ℂ) + Complex.I * z) ^ (m + 1)) /
        (((lam ^ 2 + z ^ 2) ^ (m + 1) : ℝ) : ℂ) := by
  have hden_pos : 0 < (lam ^ 2 + z ^ 2) ^ (m + 1) := by positivity
  have hden_ne : (((lam ^ 2 + z ^ 2) ^ (m + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hsub_ne : ((lam : ℂ) - Complex.I * z) ^ (m + 1) ≠ 0 := by
    refine pow_ne_zero _ fun h ↦ ?_
    have hre := congrArg Complex.re h
    simp [hlam.ne'] at hre
  have hprod : ((lam : ℂ) - Complex.I * z) * ((lam : ℂ) + Complex.I * z) =
      ((lam ^ 2 + z ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(z : ℂ) ^ 2) * Complex.I_sq
  have hpow : ((lam : ℂ) - Complex.I * z) ^ (m + 1) * ((lam : ℂ) + Complex.I * z) ^ (m + 1) =
      (((lam ^ 2 + z ^ 2) ^ (m + 1) : ℝ) : ℂ) := by
    rw [← mul_pow, hprod, Complex.ofReal_pow]
  rw [div_eq_div_iff hsub_ne hden_ne, mul_assoc,
    mul_comm (((lam : ℂ) + Complex.I * z) ^ (m + 1)), hpow]

/-- For $\lambda > 0$, $z \in \mathbb{R}$, and $m \in \mathbb{N}$, the half-line cosine Laplace
integrand $t \mapsto t^m \cos(tz) \mathrm{e}^{-\lambda t}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_pow_mul_cos_mul_exp_neg_Ioi {lam : ℝ} (hlam : 0 < lam) (z : ℝ) (m : ℕ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ m * cos (t * z) * exp (-lam * t))
      (Set.Ioi 0) := by
  have ha : 0 < ((lam : ℂ) - Complex.I * z).re := by simpa using hlam
  have hcexp := (integrableOn_pow_mul_cexp_neg_mul_Ioi ha m).re
  refine hcexp.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [RCLike.re_to_complex, re_pow_mul_cexp_neg_sub_I_mul]

/-- For $\lambda > 0$, $z \in \mathbb{R}$, and $m \in \mathbb{N}$, the half-line sine Laplace
integrand $t \mapsto t^m \sin(tz) \mathrm{e}^{-\lambda t}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_pow_mul_sin_mul_exp_neg_Ioi {lam : ℝ} (hlam : 0 < lam) (z : ℝ) (m : ℕ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ m * sin (t * z) * exp (-lam * t))
      (Set.Ioi 0) := by
  have ha : 0 < ((lam : ℂ) - Complex.I * z).re := by simpa using hlam
  have hcexp := (integrableOn_pow_mul_cexp_neg_mul_Ioi ha m).im
  refine hcexp.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [RCLike.im_to_complex, im_pow_mul_cexp_neg_sub_I_mul]

/-- For $\lambda > 0$, $z \in \mathbb{R}$, and $m \in \mathbb{N}$,
$\int_0^\infty t^m \cos(tz) \mathrm{e}^{-\lambda t}\,dt =
\mathrm{Re}\bigl(m! (\lambda + i z)^{m+1}\bigr) / (\lambda^2 + z^2)^{m+1}$. -/
theorem integral_pow_mul_cos_mul_exp_neg_Ioi {lam : ℝ} (hlam : 0 < lam) (z : ℝ) (m : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ m * cos (t * z) * exp (-lam * t) =
      ((Nat.factorial m : ℂ) * ((lam : ℂ) + Complex.I * z) ^ (m + 1)).re /
        (lam ^ 2 + z ^ 2) ^ (m + 1) := by
  have ha : 0 < ((lam : ℂ) - Complex.I * z).re := by simpa using hlam
  have hcexp := integrableOn_pow_mul_cexp_neg_mul_Ioi ha m
  have hre := integral_re hcexp
  simp only [RCLike.re_to_complex] at hre
  have heq : ∫ t in Set.Ioi (0 : ℝ), t ^ m * cos (t * z) * exp (-lam * t) =
      (∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ m * Complex.exp (-((lam : ℂ) - Complex.I * z) * t)).re := by
    rw [← hre]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    exact (re_pow_mul_cexp_neg_sub_I_mul lam z t m).symm
  rw [heq, integral_pow_mul_cexp_neg_mul_Ioi ha m, cfactorial_div_sub_mul_I_pow hlam z m,
    Complex.div_ofReal_re]

/-- For $\lambda > 0$, $z \in \mathbb{R}$, and $m \in \mathbb{N}$,
$\int_0^\infty t^m \sin(tz) \mathrm{e}^{-\lambda t}\,dt =
\mathrm{Im}\bigl(m! (\lambda + i z)^{m+1}\bigr) / (\lambda^2 + z^2)^{m+1}$. -/
theorem integral_pow_mul_sin_mul_exp_neg_Ioi {lam : ℝ} (hlam : 0 < lam) (z : ℝ) (m : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ m * sin (t * z) * exp (-lam * t) =
      ((Nat.factorial m : ℂ) * ((lam : ℂ) + Complex.I * z) ^ (m + 1)).im /
        (lam ^ 2 + z ^ 2) ^ (m + 1) := by
  have ha : 0 < ((lam : ℂ) - Complex.I * z).re := by simpa using hlam
  have hcexp := integrableOn_pow_mul_cexp_neg_mul_Ioi ha m
  have him := integral_im hcexp
  simp only [RCLike.im_to_complex] at him
  have heq : ∫ t in Set.Ioi (0 : ℝ), t ^ m * sin (t * z) * exp (-lam * t) =
      (∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ m * Complex.exp (-((lam : ℂ) - Complex.I * z) * t)).im := by
    rw [← him]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    exact (im_pow_mul_cexp_neg_sub_I_mul lam z t m).symm
  rw [heq, integral_pow_mul_cexp_neg_mul_Ioi ha m, cfactorial_div_sub_mul_I_pow hlam z m,
    Complex.div_ofReal_im]

/-! ### Full-line bilateral weight and trigonometric integrals -/

/-- For $\lambda > 0$ and $m \in \mathbb{N}$, $t \mapsto |t|^m \mathrm{e}^{-\lambda |t|}$ is
integrable on $\mathbb{R}$. -/
theorem integrable_abs_pow_mul_exp_neg_abs {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    MeasureTheory.Integrable (fun t : ℝ ↦ |t| ^ m * exp (-lam * |t|)) := by
  have hIoi := TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi m hlam
  simpa only [neg_mul] using TauCeti.MeasureTheory.integrable_comp_abs hIoi

/-- For $\lambda > 0$ and $m \in \mathbb{N}$,
$\int_{-\infty}^\infty |t|^m \mathrm{e}^{-\lambda |t|}\,dt = 2 m! / \lambda^{m+1}$. -/
theorem integral_abs_pow_mul_exp_neg_abs {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∫ t : ℝ, |t| ^ m * exp (-lam * |t|) = 2 * (Nat.factorial m : ℝ) / lam ^ (m + 1) := by
  rw [integral_comp_abs (f := fun t : ℝ ↦ t ^ m * exp (-lam * t))]
  have hrate : ∫ t in Set.Ioi (0 : ℝ), t ^ m * exp (-lam * t) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ m * exp (-(lam * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]
  rw [hrate, TauCeti.integral_pow_mul_exp_neg_mul_Ioi m hlam]
  ring

private lemma integrable_pow_mul_bounded_mul_exp_neg_abs {lam : ℝ} (hlam : 0 < lam) (m : ℕ)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_le : ∀ t : ℝ, |g t| ≤ 1) :
    MeasureTheory.Integrable (fun t : ℝ ↦ t ^ m * g t * exp (-lam * |t|)) := by
  refine (integrable_abs_pow_mul_exp_neg_abs hlam m).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ m * g t * exp (-lam * |t|)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [_root_.Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (exp_pos _)]
  calc |t| ^ m * |g t| * exp (-lam * |t|)
      ≤ |t| ^ m * 1 * exp (-lam * |t|) := by
        gcongr
        exact hg_le t
    _ = |t| ^ m * exp (-lam * |t|) := by ring

/-- For $\lambda > 0$, $z \in \mathbb{R}$, and $m \in \mathbb{N}$,
$t \mapsto t^m \cos(tz) \mathrm{e}^{-\lambda |t|}$ is integrable on $\mathbb{R}$. -/
theorem integrable_pow_mul_cos_mul_exp_neg_abs {lam : ℝ} (hlam : 0 < lam) (z : ℝ) (m : ℕ) :
    MeasureTheory.Integrable (fun t : ℝ ↦ t ^ m * cos (t * z) * exp (-lam * |t|)) :=
  integrable_pow_mul_bounded_mul_exp_neg_abs hlam m (by fun_prop) fun t ↦
    _root_.Real.abs_cos_le_one (t * z)

/-- For $\lambda > 0$, $z \in \mathbb{R}$, and $m \in \mathbb{N}$,
$t \mapsto t^m \sin(tz) \mathrm{e}^{-\lambda |t|}$ is integrable on $\mathbb{R}$. -/
theorem integrable_pow_mul_sin_mul_exp_neg_abs {lam : ℝ} (hlam : 0 < lam) (z : ℝ) (m : ℕ) :
    MeasureTheory.Integrable (fun t : ℝ ↦ t ^ m * sin (t * z) * exp (-lam * |t|)) :=
  integrable_pow_mul_bounded_mul_exp_neg_abs hlam m (by fun_prop) fun t ↦
    _root_.Real.abs_sin_le_one (t * z)

private lemma integral_eq_zero_of_odd_of_integrable {f : ℝ → ℝ}
    (hf : MeasureTheory.Integrable f) (hodd : ∀ t : ℝ, f (-t) = -f t) :
    ∫ t : ℝ, f t = 0 := by
  have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hf
  rw [Set.compl_Iic] at hsplit
  have hneg : ∫ t in Set.Iic (0 : ℝ), f t = -(∫ t in Set.Ioi (0 : ℝ), f t) := by
    have hcomp := integral_comp_neg_Iic (0 : ℝ) f
    simp only [neg_zero] at hcomp
    simp_rw [hodd, integral_neg] at hcomp
    linarith
  linarith

/-- For $\lambda > 0$, $z \in \mathbb{R}$, and even $m \in \mathbb{N}$,
$\int_{-\infty}^\infty t^m \cos(tz) \mathrm{e}^{-\lambda |t|}\,dt =
2 \mathrm{Re}\bigl(m! (\lambda + i z)^{m+1}\bigr) / (\lambda^2 + z^2)^{m+1}$. -/
theorem integral_pow_mul_cos_mul_exp_neg_abs_even {lam : ℝ} (hlam : 0 < lam) (z : ℝ) {m : ℕ}
    (hm : Even m) :
    ∫ t : ℝ, t ^ m * cos (t * z) * exp (-lam * |t|) =
      2 * ((Nat.factorial m : ℂ) * ((lam : ℂ) + Complex.I * z) ^ (m + 1)).re /
        (lam ^ 2 + z ^ 2) ^ (m + 1) := by
  have heven : ∀ t : ℝ,
      |t| ^ m * cos (|t| * z) * exp (-lam * |t|) =
        t ^ m * cos (t * z) * exp (-lam * |t|) := fun t ↦ by
    rw [hm.pow_abs]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, neg_mul, cos_neg]
  simp_rw [← heven]
  rw [integral_comp_abs (f := fun t : ℝ ↦ t ^ m * cos (t * z) * exp (-lam * t)),
    integral_pow_mul_cos_mul_exp_neg_Ioi hlam z m, mul_div_assoc]

/-- For $\lambda > 0$, $z \in \mathbb{R}$, and odd $m \in \mathbb{N}$,
$\int_{-\infty}^\infty t^m \cos(tz) \mathrm{e}^{-\lambda |t|}\,dt = 0$. -/
theorem integral_pow_mul_cos_mul_exp_neg_abs_odd {lam : ℝ} (hlam : 0 < lam) (z : ℝ) {m : ℕ}
    (hm : Odd m) :
    ∫ t : ℝ, t ^ m * cos (t * z) * exp (-lam * |t|) = 0 :=
  integral_eq_zero_of_odd_of_integrable (integrable_pow_mul_cos_mul_exp_neg_abs hlam z m)
    fun t ↦ by
      rw [hm.neg_pow, neg_mul t z, cos_neg, abs_neg]
      ring

/-- For $\lambda > 0$, $z \in \mathbb{R}$, and even $m \in \mathbb{N}$,
$\int_{-\infty}^\infty t^m \sin(tz) \mathrm{e}^{-\lambda |t|}\,dt = 0$. -/
theorem integral_pow_mul_sin_mul_exp_neg_abs_even {lam : ℝ} (hlam : 0 < lam) (z : ℝ) {m : ℕ}
    (hm : Even m) :
    ∫ t : ℝ, t ^ m * sin (t * z) * exp (-lam * |t|) = 0 :=
  integral_eq_zero_of_odd_of_integrable (integrable_pow_mul_sin_mul_exp_neg_abs hlam z m)
    fun t ↦ by
      rw [hm.neg_pow, neg_mul t z, sin_neg, abs_neg]
      ring

/-- For $\lambda > 0$, $z \in \mathbb{R}$, and odd $m \in \mathbb{N}$,
$\int_{-\infty}^\infty t^m \sin(tz) \mathrm{e}^{-\lambda |t|}\,dt =
2 \mathrm{Im}\bigl(m! (\lambda + i z)^{m+1}\bigr) / (\lambda^2 + z^2)^{m+1}$. -/
theorem integral_pow_mul_sin_mul_exp_neg_abs_odd {lam : ℝ} (hlam : 0 < lam) (z : ℝ) {m : ℕ}
    (hm : Odd m) :
    ∫ t : ℝ, t ^ m * sin (t * z) * exp (-lam * |t|) =
      2 * ((Nat.factorial m : ℂ) * ((lam : ℂ) + Complex.I * z) ^ (m + 1)).im /
        (lam ^ 2 + z ^ 2) ^ (m + 1) := by
  have heven : ∀ t : ℝ,
      |t| ^ m * sin (|t| * z) * exp (-lam * |t|) =
        t ^ m * sin (t * z) * exp (-lam * |t|) := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, hm.neg_pow, neg_mul t z, sin_neg]
      ring
  simp_rw [← heven]
  rw [integral_comp_abs (f := fun t : ℝ ↦ t ^ m * sin (t * z) * exp (-lam * t)),
    integral_pow_mul_sin_mul_exp_neg_Ioi hlam z m, mul_div_assoc]

/-! ### Explicit low-order closed forms -/

/-- For $\lambda > 0$ and $z \in \mathbb{R}$,
$\int_{-\infty}^\infty \cos(tz) \mathrm{e}^{-\lambda |t|}\,dt = 2 \lambda / (z^2 + \lambda^2)$. -/
theorem integral_cos_mul_exp_neg_abs {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    ∫ t : ℝ, cos (t * z) * exp (-lam * |t|) = 2 * lam / (z ^ 2 + lam ^ 2) := by
  have h := integral_pow_mul_cos_mul_exp_neg_abs_even hlam z (by decide : Even 0)
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, Complex.ofReal_im, mul_zero, sub_self, add_zero] at h
  simpa [add_comm] using h

/-- For $\lambda > 0$ and $z \in \mathbb{R}$,
$\int_{-\infty}^\infty t^2 \cos(tz) \mathrm{e}^{-\lambda |t|}\,dt =
4 \lambda (\lambda^2 - 3 z^2) / (z^2 + \lambda^2)^3$. -/
theorem integral_sq_mul_cos_mul_exp_neg_abs {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    ∫ t : ℝ, t ^ 2 * cos (t * z) * exp (-lam * |t|) =
      4 * lam * (lam ^ 2 - 3 * z ^ 2) / (z ^ 2 + lam ^ 2) ^ 3 := by
  have h := integral_pow_mul_cos_mul_exp_neg_abs_even hlam z (by decide : Even 2)
  rw [h]
  norm_num [pow_succ]
  ring

/-- For $\lambda > 0$ and $z \in \mathbb{R}$,
$\int_{-\infty}^\infty t \sin(tz) \mathrm{e}^{-\lambda |t|}\,dt =
4 z \lambda / (z^2 + \lambda^2)^2$. -/
theorem integral_mul_sin_mul_exp_neg_abs {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    ∫ t : ℝ, t * sin (t * z) * exp (-lam * |t|) =
      4 * z * lam / (z ^ 2 + lam ^ 2) ^ 2 := by
  have h := integral_pow_mul_sin_mul_exp_neg_abs_odd hlam z (by decide : Odd 1)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
  rw [h]
  norm_num [pow_succ]
  ring

/-- For $\lambda > 0$ and $z \in \mathbb{R}$,
$\int_{-\infty}^\infty t^4 \cos(tz) \mathrm{e}^{-\lambda |t|}\,dt =
48 \lambda (5 z^4 - 10 z^2 \lambda^2 + \lambda^4) / (z^2 + \lambda^2)^5$. -/
theorem integral_pow_four_mul_cos_mul_exp_neg_abs {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    ∫ t : ℝ, t ^ 4 * cos (t * z) * exp (-lam * |t|) =
      48 * lam * (5 * z ^ 4 - 10 * z ^ 2 * lam ^ 2 + lam ^ 4) / (z ^ 2 + lam ^ 2) ^ 5 := by
  have h := integral_pow_mul_cos_mul_exp_neg_abs_even hlam z (by decide : Even 4)
  rw [h]
  norm_num [pow_succ, Nat.factorial_succ]
  ring

/-- For $\lambda > 0$ and $z \in \mathbb{R}$,
$\int_{-\infty}^\infty t^3 \sin(tz) \mathrm{e}^{-\lambda |t|}\,dt =
48 z \lambda (\lambda^2 - z^2) / (z^2 + \lambda^2)^4$. -/
theorem integral_pow_three_mul_sin_mul_exp_neg_abs {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    ∫ t : ℝ, t ^ 3 * sin (t * z) * exp (-lam * |t|) =
      48 * z * lam * (lam ^ 2 - z ^ 2) / (z ^ 2 + lam ^ 2) ^ 4 := by
  have h := integral_pow_mul_sin_mul_exp_neg_abs_odd hlam z (by decide : Odd 3)
  rw [h]
  norm_num [pow_succ, Nat.factorial_succ]
  ring

/-! ### Concrete numerical witnesses -/

private theorem integral_laplaceTrig_witness_one :
    (∫ t : ℝ, cos t * exp (-|t|)) = 1 ∧
      (∫ t : ℝ, t * sin t * exp (-|t|)) = 1 ∧
      (∫ t : ℝ, t ^ 2 * cos t * exp (-|t|)) = -1 ∧
      (∫ t : ℝ, t ^ 3 * sin t * exp (-|t|)) = 0 ∧
      (∫ t : ℝ, t ^ 4 * cos t * exp (-|t|)) = -6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using (integral_cos_mul_exp_neg_abs one_pos 1).trans (by norm_num)
  · simpa using (integral_mul_sin_mul_exp_neg_abs one_pos 1).trans (by norm_num)
  · simpa using (integral_sq_mul_cos_mul_exp_neg_abs one_pos 1).trans (by norm_num)
  · simpa using (integral_pow_three_mul_sin_mul_exp_neg_abs one_pos 1).trans (by norm_num)
  · simpa using (integral_pow_four_mul_cos_mul_exp_neg_abs one_pos 1).trans (by norm_num)

private theorem integral_laplaceTrig_witness_two_one :
    (∫ t : ℝ, cos t * exp (-2 * |t|)) = 4 / 5 ∧
      (∫ t : ℝ, t * sin t * exp (-2 * |t|)) = 8 / 25 ∧
      (∫ t : ℝ, t ^ 2 * cos t * exp (-2 * |t|)) = 8 / 125 ∧
      (∫ t : ℝ, t ^ 3 * sin t * exp (-2 * |t|)) = 288 / 625 ∧
      (∫ t : ℝ, t ^ 4 * cos t * exp (-2 * |t|)) = -(1824 / 3125) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using (integral_cos_mul_exp_neg_abs two_pos 1).trans (by norm_num)
  · simpa using (integral_mul_sin_mul_exp_neg_abs two_pos 1).trans (by norm_num)
  · simpa using (integral_sq_mul_cos_mul_exp_neg_abs two_pos 1).trans (by norm_num)
  · simpa using (integral_pow_three_mul_sin_mul_exp_neg_abs two_pos 1).trans (by norm_num)
  · simpa using (integral_pow_four_mul_cos_mul_exp_neg_abs two_pos 1).trans (by norm_num)

end PaperLib.Real
