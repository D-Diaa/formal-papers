module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSineIntegral

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real Hyperbolic Cosine Integral and Exponential-Integral Bridges

This module develops the real hyperbolic cosine integral `Real.coshIntegral` ($\mathrm{Chi}$) on
$\mathbb{R}$ on top of the entire exponential-integral series `Real.expIntegralSeries` ($S$), the
Cauchy principal-value exponential integral `Real.cauchyExpIntegral` ($\mathrm{Ei}$), and the
canonical hyperbolic sine integral `Real.hyperbolicSineIntegral` ($\mathrm{Shi}$):

- Definition `Real.coshIntegral` via the even part of $\mathrm{Ei}(x)$ (with totalized value $0$
  for $\mathrm{Chi}(0)$), together with even parity and the even power-series expansion on
  $\mathbb{R} \setminus \{0\}$.
- Exact series representation `Real.hyperbolicSineIntegral_eq_expIntegralSeries_sub` linking
  `Real.hyperbolicSineIntegral` to $(S(x) - S(-x)) / 2$ and exact bridges linking $\mathrm{Shi}$,
  $\mathrm{Chi}$, $\mathrm{Ei}$, and $E_1$:
  $\mathrm{Shi}(x) + \mathrm{Chi}(x) = \mathrm{Ei}(x)$,
  $\mathrm{Chi}(x) - \mathrm{Shi}(x) = \mathrm{Ei}(-x)$, and
  $\mathrm{Shi}(x) - \mathrm{Chi}(x) = E_1(x)$ for all $x > 0$.
- Real differentiation, continuity on $(0, \infty)$, and the integral representation
  $\mathrm{Chi}(x) = \gamma + \log x + \int_0^x \frac{\cosh t - 1}{t}\,dt$ ($x > 0$).

## Main declarations

- `Real.coshIntegral`, `Real.coshIntegral_def`, `Real.coshIntegral_zero`,
  `Real.coshIntegral_of_ne_zero`, `Real.coshIntegral_neg`,
  `Real.coshIntegral_eq_cauchyExpIntegral_add`, `Real.coshIntegral_eq_add_tsum`:
  real hyperbolic cosine integral $\mathrm{Chi}$, parity, and power-series expansion.
- `Real.hyperbolicSineIntegral_eq_expIntegralSeries_sub`,
  `Real.hyperbolicSineIntegral_add_coshIntegral`, `Real.coshIntegral_sub_hyperbolicSineIntegral`,
  `Real.hyperbolicSineIntegral_sub_coshIntegral_of_pos`,
  `Real.coshIntegral_sub_hyperbolicSineIntegral_of_pos`:
  bridges between `Real.hyperbolicSineIntegral`, `Real.coshIntegral`, `Real.cauchyExpIntegral`, and
  `Real.expIntegralE1`.
- `Real.hasDerivAt_coshIntegral`, `Real.continuousOn_coshIntegral_Ioi`,
  `Real.coshIntegral_eq_add_integral`, `Real.eulerMascheroniConstant_lt_coshIntegral_one`:
  derivative, continuity, integral representation, and non-vacuity witness for $\mathrm{Chi}$.
-/

public section

namespace Real

open Filter MeasureTheory Set
open scoped Topology

/-! ### Definition and parity of `Real.coshIntegral` -/

/-- The real hyperbolic cosine integral
$\mathrm{Chi}(x) = \gamma + \log|x| + \int_0^x \frac{\cosh t - 1}{t}\,dt$ for $x \ne 0$,
totalized to $0$ at $x = 0$. -/
@[expose] noncomputable def coshIntegral (x : ℝ) : ℝ :=
  if x = 0 then 0 else
    eulerMascheroniConstant + Real.log |x| + (expIntegralSeries x + expIntegralSeries (-x)) / 2

/-- Function-level unfolding equation for `Real.coshIntegral`. -/
theorem coshIntegral_def :
    coshIntegral = fun x : ℝ ↦
      if x = 0 then 0 else
        eulerMascheroniConstant + Real.log |x| +
          (expIntegralSeries x + expIntegralSeries (-x)) / 2 :=
  rfl

/-- Totalized value of `Real.coshIntegral` at the singularity $x = 0$. -/
@[simp, grind =]
theorem coshIntegral_zero : coshIntegral 0 = 0 := by
  simp [coshIntegral_def]

/-- Series evaluation of `Real.coshIntegral` for every nonzero real argument $x \ne 0$. -/
theorem coshIntegral_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    coshIntegral x =
      eulerMascheroniConstant + Real.log |x| +
        (expIntegralSeries x + expIntegralSeries (-x)) / 2 :=
  ite_eq_right hx

/-- Even parity of `Real.coshIntegral`: $\mathrm{Chi}(-x) = \mathrm{Chi}(x)$ for all
$x \in \mathbb{R}$. -/
@[simp]
theorem coshIntegral_neg (x : ℝ) : coshIntegral (-x) = coshIntegral x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [coshIntegral_of_ne_zero (neg_ne_zero.mpr hx), coshIntegral_of_ne_zero hx, abs_neg, neg_neg]
    ring

/-! ### Series expansions and bridges with $\mathrm{Shi}$, $\mathrm{Ei}$, and $E_1$ -/

/-- Expression of `Real.coshIntegral` as the even part of `Real.cauchyExpIntegral`:
$\mathrm{Chi}(x) = \frac{1}{2}(\mathrm{Ei}(x) + \mathrm{Ei}(-x))$ for all $x \in \mathbb{R}$. -/
theorem coshIntegral_eq_cauchyExpIntegral_add (x : ℝ) :
    coshIntegral x = (cauchyExpIntegral x + cauchyExpIntegral (-x)) / 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [coshIntegral_of_ne_zero hx, cauchyExpIntegral_of_ne_zero hx,
      cauchyExpIntegral_of_ne_zero (neg_ne_zero.mpr hx), abs_neg]
    ring

private noncomputable def expSeriesTerm (x : ℝ) (n : ℕ) : ℝ :=
  x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))

private lemma expSeriesTerm_neg_even (x : ℝ) (n : ℕ) :
    expSeriesTerm (-x) (2 * n) = -expSeriesTerm x (2 * n) := by
  simp only [expSeriesTerm]
  have hpow : (-x) ^ (2 * n + 1) = -(x ^ (2 * n + 1)) := by
    rw [pow_add, pow_one, neg_pow, pow_mul, neg_one_sq, one_pow, one_mul]
    ring
  rw [hpow, neg_div]

private lemma expSeriesTerm_neg_odd (x : ℝ) (n : ℕ) :
    expSeriesTerm (-x) (2 * n + 1) = expSeriesTerm x (2 * n + 1) := by
  simp only [expSeriesTerm]
  have hpow : (-x) ^ (2 * n + 1 + 1) = x ^ (2 * n + 1 + 1) := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, neg_pow, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow]

private lemma tsum_even_add_odd_real {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n : ℕ, f (2 * n)) + (∑' n : ℕ, f (2 * n + 1)) = ∑' n : ℕ, f n := by
  have heven : Summable (fun n : ℕ ↦ f (2 * n)) :=
    hf.comp_injective (fun a b h ↦ by omega)
  have hodd : Summable (fun n : ℕ ↦ f (2 * n + 1)) :=
    hf.comp_injective (fun a b h ↦ by omega)
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun n ↦ 2 * n) (fun n ↦ 2 * n + 1)
      invFun := fun n ↦ if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := by
        rintro (n | n)
        · simp
        · simp; omega
      right_inv := by
        intro n
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega }
  rw [← Equiv.tsum_eq e f]
  exact (Summable.tsum_sum (f := f ∘ e) heven hodd).symm

/-- Series identity linking the canonical hyperbolic sine integral `Real.hyperbolicSineIntegral`
to `Real.expIntegralSeries`: $\mathrm{Shi}(x) = \frac{1}{2}(S(x) - S(-x))$ for all
$x \in \mathbb{R}$. -/
theorem hyperbolicSineIntegral_eq_expIntegralSeries_sub (x : ℝ) :
    hyperbolicSineIntegral x = (expIntegralSeries x - expIntegralSeries (-x)) / 2 := by
  have hsx : Summable (expSeriesTerm x) := summable_expIntegralSeries_term x
  have hsnx : Summable (expSeriesTerm (-x)) := summable_expIntegralSeries_term (-x)
  rw [← (hasSum_hyperbolicSineIntegral x).tsum_eq, expIntegralSeries_apply, expIntegralSeries_apply]
  change (∑' n : ℕ, expSeriesTerm x (2 * n)) =
    (∑' n : ℕ, expSeriesTerm x n - ∑' n : ℕ, expSeriesTerm (-x) n) / 2
  rw [← tsum_even_add_odd_real hsx, ← tsum_even_add_odd_real hsnx]
  simp_rw [expSeriesTerm_neg_even, expSeriesTerm_neg_odd, tsum_neg]
  ring

/-- Power-series expansion of `Real.coshIntegral` for $x \ne 0$:
$\mathrm{Chi}(x) = \gamma + \log|x| + \sum_{n=0}^{\infty} \frac{x^{2(n+1)}}{2(n+1)(2(n+1))!}$. -/
theorem coshIntegral_eq_add_tsum {x : ℝ} (hx : x ≠ 0) :
    coshIntegral x = eulerMascheroniConstant + Real.log |x| + ∑' n : ℕ,
      x ^ (2 * (n + 1)) / (((2 * (n + 1) : ℕ) : ℝ) * ((2 * (n + 1)).factorial : ℝ)) := by
  have hsx : Summable (expSeriesTerm x) := summable_expIntegralSeries_term x
  have hsnx : Summable (expSeriesTerm (-x)) := summable_expIntegralSeries_term (-x)
  rw [coshIntegral_of_ne_zero hx, expIntegralSeries_apply, expIntegralSeries_apply]
  have hsum : (∑' n : ℕ, expSeriesTerm x n + ∑' n : ℕ, expSeriesTerm (-x) n) / 2 =
      ∑' n : ℕ, expSeriesTerm x (2 * n + 1) := by
    rw [← tsum_even_add_odd_real hsx, ← tsum_even_add_odd_real hsnx]
    simp_rw [expSeriesTerm_neg_even, expSeriesTerm_neg_odd, tsum_neg]
    ring
  change eulerMascheroniConstant + Real.log |x| +
      (∑' n : ℕ, expSeriesTerm x n + ∑' n : ℕ, expSeriesTerm (-x) n) / 2 =
    eulerMascheroniConstant + Real.log |x| + ∑' n : ℕ,
      x ^ (2 * (n + 1)) / (((2 * (n + 1) : ℕ) : ℝ) * ((2 * (n + 1)).factorial : ℝ))
  rw [hsum]
  congr 1

/-- Fundamental addition identity $\mathrm{Shi}(x) + \mathrm{Chi}(x) = \mathrm{Ei}(x)$ for all
$x \in \mathbb{R}$. -/
theorem hyperbolicSineIntegral_add_coshIntegral (x : ℝ) :
    hyperbolicSineIntegral x + coshIntegral x = cauchyExpIntegral x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [hyperbolicSineIntegral_eq_expIntegralSeries_sub, coshIntegral_of_ne_zero hx,
      cauchyExpIntegral_of_ne_zero hx]
    ring

/-- Reflection identity $\mathrm{Chi}(x) - \mathrm{Shi}(x) = \mathrm{Ei}(-x)$ for all
$x \in \mathbb{R}$. -/
theorem coshIntegral_sub_hyperbolicSineIntegral (x : ℝ) :
    coshIntegral x - hyperbolicSineIntegral x = cauchyExpIntegral (-x) := by
  have h := hyperbolicSineIntegral_add_coshIntegral (-x)
  rw [hyperbolicSineIntegral_neg, coshIntegral_neg] at h
  linarith

/-- Exponential-integral bridge $\mathrm{Shi}(x) - \mathrm{Chi}(x) = E_1(x)$ for every $x > 0$. -/
theorem hyperbolicSineIntegral_sub_coshIntegral_of_pos {x : ℝ} (hx : 0 < x) :
    hyperbolicSineIntegral x - coshIntegral x = expIntegralE1 x := by
  have h := coshIntegral_sub_hyperbolicSineIntegral x
  rw [cauchyExpIntegral_neg_eq_neg_expIntegralE1 hx] at h
  linarith

/-- Exponential-integral bridge $\mathrm{Chi}(x) - \mathrm{Shi}(x) = -E_1(x)$ for every $x > 0$. -/
theorem coshIntegral_sub_hyperbolicSineIntegral_of_pos {x : ℝ} (hx : 0 < x) :
    coshIntegral x - hyperbolicSineIntegral x = -expIntegralE1 x := by
  linarith [hyperbolicSineIntegral_sub_coshIntegral_of_pos hx]

/-! ### Derivative, continuity, and integral representation of `Real.coshIntegral` -/

/-- Derivative of `Real.coshIntegral` at every nonzero real point $x \ne 0$:
$\mathrm{Chi}'(x) = \cosh(x) / x$. -/
theorem hasDerivAt_coshIntegral {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt coshIntegral (Real.cosh x / x) x := by
  have hd1 := hasDerivAt_cauchyExpIntegral hx
  have hd2 := (hasDerivAt_cauchyExpIntegral (neg_ne_zero.mpr hx)).comp x (hasDerivAt_neg x)
  have hd := (hd1.add hd2).div_const 2
  have hev : coshIntegral =ᶠ[𝓝 x]
      fun y ↦ (cauchyExpIntegral + cauchyExpIntegral ∘ Neg.neg) y / 2 :=
    Eventually.of_forall coshIntegral_eq_cauchyExpIntegral_add
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Real.cosh_eq]
  field_simp [hx]

/-- Continuity of `Real.coshIntegral` on $(0, \infty)$. -/
theorem continuousOn_coshIntegral_Ioi : ContinuousOn coshIntegral (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_coshIntegral (ne_of_gt hx)).continuousAt.continuousWithinAt

private lemma continuous_cosh_sub_one_div :
    Continuous (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else (Real.cosh t - 1) / t) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hd : HasDerivAt Real.cosh 0 0 := by
      have h := ((Real.hasDerivAt_exp 0).add ((hasDerivAt_neg 0).exp)).div_const 2
      refine (h.congr_of_eventuallyEq (Eventually.of_forall Real.cosh_eq)).congr_deriv
        (by norm_num)
    have hlim : Tendsto (fun t : ℝ ↦ (Real.cosh t - 1) / t) (𝓝[≠] 0) (𝓝 0) := by
      have hsl := hasDerivAt_iff_tendsto_slope.mp hd
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp [slope_def_field]
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hlim ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rcases eq_or_ne y 0 with rfl | hy0
    · simpa using hε
    · simpa [hy0] using hball hy0 hy
  · have hev : (fun t : ℝ ↦ (Real.cosh t - 1) / t) =ᶠ[𝓝 x]
        fun t : ℝ ↦ if t = 0 then (0 : ℝ) else (Real.cosh t - 1) / t := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t (ht : t ≠ 0)
      simp [ht]
    exact ContinuousAt.congr
      (((Real.continuous_cosh.continuousAt).sub continuousAt_const).div continuousAt_id hx) hev

/-- Integral representation of `Real.coshIntegral` for every $x > 0$:
$\mathrm{Chi}(x) = \gamma + \log x + \int_0^x \frac{\cosh t - 1}{t}\,dt$. -/
theorem coshIntegral_eq_add_integral {x : ℝ} (hx : 0 < x) :
    coshIntegral x = eulerMascheroniConstant + Real.log x +
      ∫ t in (0 : ℝ)..x, if t = 0 then 0 else (Real.cosh t - 1) / t := by
  let f : ℝ → ℝ := fun t ↦ if t = 0 then 0 else (Real.cosh t - 1) / t
  have hint : IntervalIntegrable f volume 0 x := continuous_cosh_sub_one_div.intervalIntegrable 0 x
  have hIcc : IntegrableOn f (uIcc 0 x) volume := by
    rw [uIcc_of_le hx.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp hint).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hIcc
  have hlim1 : Tendsto (fun δ : ℝ ↦ ∫ t in δ..x, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..x, f t)) := by
    have hsub : Ioo 0 x ⊆ uIcc 0 x := by rw [uIcc_of_le hx.le]; exact Ioo_subset_Icc_self
    exact ((hcont 0 left_mem_uIcc).mono_left (nhdsWithin_mono 0 hsub)).mono_left
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hx))
  have hlim2 : Tendsto (fun δ : ℝ ↦ ∫ t in δ..x, f t) (𝓝[>] 0)
      (𝓝 (coshIntegral x - eulerMascheroniConstant - Real.log x)) := by
    have hser0 : Tendsto (fun δ : ℝ ↦ (expIntegralSeries δ + expIntegralSeries (-δ)) / 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ ↦ (expIntegralSeries δ + expIntegralSeries (-δ)) / 2) :=
        ((differentiable_expIntegralSeries.continuous.add
          (differentiable_expIntegralSeries.continuous.comp continuous_neg)).div_const 2)
      have h0 : Tendsto (fun δ : ℝ ↦ (expIntegralSeries δ + expIntegralSeries (-δ)) / 2)
          (𝓝 0) (𝓝 0) := by
        simpa [expIntegralSeries_zero] using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have hsub :=
      (tendsto_const_nhds (x := coshIntegral x - eulerMascheroniConstant - Real.log x)).sub hser0
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with δ hδ
    have hderiv : ∀ t ∈ uIcc δ x,
        HasDerivAt (fun u : ℝ ↦ coshIntegral u - eulerMascheroniConstant - Real.log u) (f t) t := by
      intro t ht
      rw [uIcc_of_le hδ.2.le] at ht
      have ht0 : 0 < t := hδ.1.trans_le ht.1
      have hd1 : HasDerivAt (fun u : ℝ ↦ coshIntegral u - eulerMascheroniConstant)
          (Real.cosh t / t) t :=
        (hasDerivAt_coshIntegral ht0.ne').sub_const eulerMascheroniConstant
      have hd := hd1.sub (hasDerivAt_log ht0.ne')
      refine hd.congr_deriv ?_
      simp only [f, ht0.ne', ↓reduceIte]
      ring
    have hint_δx : IntervalIntegrable f volume δ x :=
      hint.mono_set (by
        rw [uIcc_of_le hδ.2.le, uIcc_of_le hx.le]
        exact Icc_subset_Icc_left hδ.1.le)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_δx
    have hval_x : coshIntegral x - eulerMascheroniConstant - Real.log x =
        (expIntegralSeries x + expIntegralSeries (-x)) / 2 := by
      rw [coshIntegral_of_ne_zero hx.ne', abs_of_pos hx]
      ring
    have hval_δ : coshIntegral δ - eulerMascheroniConstant - Real.log δ =
        (expIntegralSeries δ + expIntegralSeries (-δ)) / 2 := by
      rw [coshIntegral_of_ne_zero hδ.1.ne', abs_of_pos hδ.1]
      ring
    linarith
  have heq := tendsto_nhds_unique hlim1 hlim2
  linarith

/-- Non-vacuity witness: $\gamma < \mathrm{Chi}(1)$. -/
theorem eulerMascheroniConstant_lt_coshIntegral_one :
    eulerMascheroniConstant < coshIntegral 1 := by
  rw [coshIntegral_eq_add_tsum one_ne_zero, abs_one, Real.log_one, add_zero]
  have hs : Summable fun n : ℕ ↦ expSeriesTerm 1 (2 * n + 1) :=
    (summable_expIntegralSeries_term 1).comp_injective (fun a b h ↦ by omega)
  have hpos : 0 < ∑' n : ℕ, expSeriesTerm 1 (2 * n + 1) := by
    refine hs.tsum_pos (fun n ↦ by unfold expSeriesTerm; positivity) 0 ?_
    norm_num [expSeriesTerm, Nat.factorial]
  have heq : (∑' n : ℕ, (1 : ℝ) ^ (2 * (n + 1)) /
      (((2 * (n + 1) : ℕ) : ℝ) * ((2 * (n + 1)).factorial : ℝ))) =
      ∑' n : ℕ, expSeriesTerm 1 (2 * n + 1) := by
    refine tsum_congr fun n ↦ ?_
    simp [expSeriesTerm, show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
  linarith

end Real
