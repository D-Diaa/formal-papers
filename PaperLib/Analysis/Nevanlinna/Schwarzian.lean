module

public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

/-!
# Meromorphic and Value-Distribution Theory of the Schwarzian Derivative

This module extends `TauCeti.schwarzian` (`S(f) = f''' / f' - (3 / 2) (f'' / f')²`) to the
meromorphic, Nevanlinna value-distribution, and elliptic-function settings.

## Main declarations

* `MeromorphicAt.schwarzian`, `MeromorphicOn.schwarzian`, `Meromorphic.schwarzian`:
  meromorphy of `TauCeti.schwarzian f`.
* `ValueDistribution.schwarzian_congr_codiscrete`: congruence of `TauCeti.schwarzian` under
  codiscrete equality on `ℂ`.
* `ValueDistribution.analyticAt_schwarzian_of_deriv_ne_zero`,
  `ValueDistribution.meromorphicOrderAt_schwarzian_of_deriv_order`,
  `ValueDistribution.meromorphicOrderAt_schwarzian_of_analyticAt_critical`,
  `ValueDistribution.meromorphicOrderAt_schwarzian_of_simple_pole`,
  `ValueDistribution.meromorphicOrderAt_schwarzian_of_multiple_pole`,
  `ValueDistribution.meromorphicOrderAt_schwarzian_dichotomy`,
  `ValueDistribution.meromorphicOrderAt_schwarzian_ge_neg_two`:
  local pole-order analysis and dichotomy (at every point where `f` is meromorphic, either
  `ord (S(f)) ≥ 0` or `ord (S(f)) = -2`).
* `ValueDistribution.divisor_negPart_schwarzian_le`,
  `ValueDistribution.logCounting_schwarzian_top_le`:
  global pole divisor and Nevanlinna counting-function bounds
  `N(r, S(f)) ≤ 2 N(r, 1 / f') + N(r, f)` for `r ≥ 1`.
* `ValueDistribution.schwarzian_exp_mul`, `ValueDistribution.schwarzian_inv_exp_sub_one`,
  `ValueDistribution.schwarzian_exp_mul_sub_id`, `ValueDistribution.schwarzian_sin_mul`,
  `ValueDistribution.schwarzian_inv_sin_mul_add`:
  explicit Schwarzian formulas for elementary exponential and trigonometric functions.
* `ValueDistribution.schwarzian_of_weierstrass_ode`,
  `ValueDistribution.schwarzian_of_weierstrass_ode_factored`:
  explicit rational formulas for the Schwarzian derivative of solutions to the Weierstrass
  differential equation `(f')² = 4 f³ - g₂ f - g₃`.
* `PeriodPair.weierstrassP_half_period_vieta`, `PeriodPair.weierstrassP_half_period_shift`,
  `PeriodPair.schwarzian_weierstrassP`:
  half-period Vieta relations, half-period shift identity, and Schwarzian derivative for
  Mathlib's Weierstrass elliptic function `PeriodPair.weierstrassP` (whose global meromorphy is
  re-exported from `PeriodPair.meromorphic_weierstrassP`).
-/

public section

open Filter Set Topology

/-! ### Meromorphy of the Schwarzian derivative -/

private lemma schwarzian_eq_deriv_expr (f : ℂ → ℂ) :
    TauCeti.schwarzian f = fun x ↦
      (2 * deriv (deriv (deriv f)) x * deriv f x - 3 * deriv (deriv f) x ^ 2) /
        (2 * deriv f x ^ 2) := by
  ext x
  rw [TauCeti.schwarzian_def, show iteratedDeriv 3 f x = deriv (deriv (deriv f)) x by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one],
    show iteratedDeriv 2 f x = deriv (deriv f) x by rw [iteratedDeriv_succ, iteratedDeriv_one]]

/-- If `f : ℂ → ℂ` is meromorphic at `z`, then its Schwarzian derivative is meromorphic at `z`. -/
@[fun_prop]
theorem MeromorphicAt.schwarzian {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) :
    MeromorphicAt (TauCeti.schwarzian f) z := by
  rw [schwarzian_eq_deriv_expr]
  fun_prop

/-- If `f : ℂ → ℂ` is meromorphic on `U`, then its Schwarzian derivative is meromorphic on `U`. -/
@[fun_prop]
theorem MeromorphicOn.schwarzian {f : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn f U) :
    MeromorphicOn (TauCeti.schwarzian f) U :=
  fun z hz ↦ (hf z hz).schwarzian

/-- If `f : ℂ → ℂ` is meromorphic on `ℂ`, then its Schwarzian derivative is meromorphic on `ℂ`. -/
@[fun_prop]
theorem Meromorphic.schwarzian {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (TauCeti.schwarzian f) :=
  fun z ↦ (hf z).schwarzian

namespace ValueDistribution

/-! ### Codiscrete congruence and local pole-order analysis -/

private lemma schwarzian_congr_nhdsNE {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝[≠] z] g) :
    TauCeti.schwarzian f =ᶠ[𝓝[≠] z] TauCeti.schwarzian g := by
  have h1 : deriv f =ᶠ[𝓝[≠] z] deriv g := h.nhdsNE_deriv
  have h2 : deriv (deriv f) =ᶠ[𝓝[≠] z] deriv (deriv g) := h1.nhdsNE_deriv
  have h3 : deriv (deriv (deriv f)) =ᶠ[𝓝[≠] z] deriv (deriv (deriv g)) := h2.nhdsNE_deriv
  filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
  simp only [schwarzian_eq_deriv_expr, hw1, hw2, hw3]

/-- If two functions agree away from a discrete subset of `ℂ`, then their Schwarzian derivatives
also agree away from a discrete subset of `ℂ`. -/
theorem schwarzian_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g) :
    TauCeti.schwarzian f =ᶠ[codiscrete ℂ] TauCeti.schwarzian g := by
  rw [Filter.EventuallyEq, Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at hfg ⊢
  exact fun z ↦ schwarzian_congr_nhdsNE (hfg z)

/-- If `f` is analytic at `z` with `deriv f z ≠ 0`, then `TauCeti.schwarzian f` is analytic at
`z`. -/
theorem analyticAt_schwarzian_of_deriv_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hdz : deriv f z ≠ 0) :
    AnalyticAt ℂ (TauCeti.schwarzian f) z := by
  rw [schwarzian_eq_deriv_expr]
  have hden : 2 * deriv f z ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hdz)
  fun_prop (disch := exact hden)

private lemma schwarzian_eventuallyEq_deriv_logDeriv_sub {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) :
    TauCeti.schwarzian f =ᶠ[𝓝[≠] z]
      fun w ↦ deriv (logDeriv (deriv f)) w - logDeriv (deriv f) w ^ 2 / 2 := by
  rcases hf.deriv.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · have hL : logDeriv (deriv f) =ᶠ[𝓝[≠] z] 0 := by
      filter_upwards [hzero] with w hw
      simp [logDeriv_apply, hw]
    have hdL : deriv (logDeriv (deriv f)) =ᶠ[𝓝[≠] z] 0 := by
      filter_upwards [hL.nhdsNE_deriv] with w hw
      simpa using hw
    filter_upwards [hzero, hL, hdL] with w hw hwL hwdL
    simp [TauCeti.schwarzian_of_deriv_eq_zero hw, hwL, hwdL]
  · filter_upwards [hf.eventually_analyticAt, hne] with w hwa hwne
    exact TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hwa hwne

private lemma schwarzian_fun_inv_eventuallyEq {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) :
    TauCeti.schwarzian (fun w ↦ (f w)⁻¹) =ᶠ[𝓝[≠] z] TauCeti.schwarzian f := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with hf0 | hf0
  · refine schwarzian_congr_nhdsNE ?_
    filter_upwards [hf0] with w hw
    simp [hw]
  · filter_upwards [hf.eventually_analyticAt, hf0] with w hfw hfw0
    exact TauCeti.schwarzian_fun_inv hfw hfw0

private lemma meromorphicOrderAt_deriv_nonneg {g : ℂ → ℂ} {z : ℂ}
    (hg : MeromorphicAt g z) (h : 0 ≤ meromorphicOrderAt g z) :
    0 ≤ meromorphicOrderAt (deriv g) z := by
  obtain ⟨G, hGa, hGeq⟩ := hg.meromorphicOrderAt_nonneg_iff.mp h
  rw [meromorphicOrderAt_congr hGeq.nhdsNE_deriv]
  exact hGa.deriv.meromorphicOrderAt_nonneg

private lemma meromorphicOrderAt_sub_eq_of_trailingCoeff_sub_ne_zero {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (hf₁ : MeromorphicAt f₁ z) (hf₂ : MeromorphicAt f₂ z)
    (hord : meromorphicOrderAt f₁ z = meromorphicOrderAt f₂ z)
    (htr : meromorphicTrailingCoeffAt f₁ z - meromorphicTrailingCoeffAt f₂ z ≠ 0) :
    meromorphicOrderAt (f₁ - f₂) z = meromorphicOrderAt f₁ z := by
  have htop : meromorphicOrderAt f₁ z ≠ ⊤ := by
    intro htop
    rw [MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top htop,
      MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top (hord ▸ htop), sub_self] at htr
    exact htr rfl
  lift meromorphicOrderAt f₁ z to ℤ using htop with n hn
  obtain ⟨g₁, hg₁a, hg₁0, hg₁eq⟩ := (meromorphicOrderAt_eq_int_iff hf₁).mp hn.symm
  obtain ⟨g₂, hg₂a, hg₂0, hg₂eq⟩ := (meromorphicOrderAt_eq_int_iff hf₂).mp hord.symm
  rw [hg₁a.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg₁0 hg₁eq,
    hg₂a.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg₂0 hg₂eq] at htr
  rw [meromorphicOrderAt_eq_int_iff (hf₁.sub hf₂)]
  refine ⟨g₁ - g₂, hg₁a.sub hg₂a, htr, ?_⟩
  filter_upwards [hg₁eq, hg₂eq] with w hw1 hw2
  simp [Pi.sub_apply, hw1, hw2, mul_sub]

/-- If `g` is meromorphic at `z` with nonzero integer order `k`, then the trailing Laurent
coefficient of `deriv g` at `z` is `k * meromorphicTrailingCoeffAt g z`. -/
theorem meromorphicTrailingCoeffAt_deriv {g : ℂ → ℂ} {z : ℂ} {k : ℤ}
    (hg : MeromorphicAt g z) (hk : k ≠ 0) (hord : meromorphicOrderAt g z = k) :
    meromorphicTrailingCoeffAt (deriv g) z = (k : ℂ) * meromorphicTrailingCoeffAt g z := by
  obtain ⟨G, hGa, hG0, (hGeq : g =ᶠ[𝓝[≠] z] fun w ↦ (w - z) ^ k • G w)⟩ :=
    (meromorphicOrderAt_eq_int_iff hg).mp hord
  rw [hGa.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hG0 hGeq]
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hHa : AnalyticAt ℂ (fun w ↦ (k : ℂ) * G w + (w - z) * deriv G w) z := by fun_prop
  have hH0 : (fun w ↦ (k : ℂ) * G w + (w - z) * deriv G w) z ≠ 0 := by simp [hk', hG0]
  have hdeq : deriv g =ᶠ[𝓝[≠] z]
      fun w ↦ (w - z) ^ (k - 1) • ((k : ℂ) * G w + (w - z) * deriv G w) := by
    filter_upwards [hGa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin, hGeq.nhdsNE_deriv] with w hGw hmem hw
    have hwz : w - z ≠ 0 := sub_ne_zero.mpr hmem
    have hpow_diff : DifferentiableAt ℂ (fun u ↦ (u - z) ^ k) w := by
      have : (fun u ↦ (u - z) ^ k) = (· ^ k) ∘ (· - z) := rfl
      rw [this]
      exact (differentiableAt_zpow.mpr (Or.inl hwz)).comp w (differentiableAt_id.sub_const z)
    calc
      deriv g w = deriv (fun u ↦ (u - z) ^ k • G u) w := hw
      _ = (w - z) ^ k • deriv G w + deriv (fun u ↦ (u - z) ^ k) w • G w :=
        deriv_fun_smul hpow_diff hGw.differentiableAt
      _ = (w - z) ^ k * deriv G w + (k * (w - z) ^ (k - 1)) * G w := by
        have hcomp : deriv (fun u ↦ (u - z) ^ k) w = k * (w - z) ^ (k - 1) := by
          rw [deriv_comp_sub_const (f := (· ^ k)) z w, deriv_zpow]
        rw [hcomp, smul_eq_mul, smul_eq_mul]
      _ = (w - z) ^ (k - 1) • ((k : ℂ) * G w + (w - z) * deriv G w) := by
        have hpow : (w - z) ^ k = (w - z) ^ (k - 1) * (w - z) := by
          rw [← zpow_add_one₀ hwz, sub_add_cancel]
        simp only [smul_eq_mul, hpow]
        ring
  simpa using hHa.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hH0 hdeq

private lemma meromorphicTrailingCoeffAt_logDeriv {g : ℂ → ℂ} {z : ℂ} {k : ℤ}
    (hg : MeromorphicAt g z) (hk : k ≠ 0) (hord : meromorphicOrderAt g z = k) :
    meromorphicTrailingCoeffAt (logDeriv g) z = (k : ℂ) := by
  have htr : meromorphicTrailingCoeffAt g z ≠ 0 :=
    hg.meromorphicTrailingCoeffAt_ne_zero (by rw [hord]; exact WithTop.coe_ne_top)
  rw [logDeriv, div_eq_mul_inv, hg.deriv.meromorphicTrailingCoeffAt_mul hg.inv,
    meromorphicTrailingCoeffAt_deriv hg hk hord, meromorphicTrailingCoeffAt_inv,
    mul_inv_cancel_right₀ htr]

private lemma meromorphicOrderAt_schwarzian_of_deriv_order_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hderiv : meromorphicOrderAt (deriv f) z = 0) :
    0 ≤ meromorphicOrderAt (TauCeti.schwarzian f) z := by
  rw [meromorphicOrderAt_congr (schwarzian_eventuallyEq_deriv_logDeriv_sub hf)]
  set L := logDeriv (deriv f)
  have hL : MeromorphicAt L z := hf.deriv.logDeriv
  have hL0 : 0 ≤ meromorphicOrderAt L z := meromorphicOrderAt_logDeriv_nonneg hf.deriv hderiv
  have hdL0 : 0 ≤ meromorphicOrderAt (deriv L) z := meromorphicOrderAt_deriv_nonneg hL hL0
  have hL2 : MeromorphicAt (fun w ↦ -(L w ^ 2 / 2)) z := by fun_prop
  have hL20 : 0 ≤ meromorphicOrderAt (fun w ↦ -(L w ^ 2 / 2)) z := by
    rw [← meromorphicOrderAt_fun_neg]
    have hsmul : (fun w ↦ L w ^ 2 / 2) = ((1 / 2 : ℂ) • (L * L)) := by
      ext w
      simp [sq, div_eq_inv_mul]
    rw [hsmul, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num),
      meromorphicOrderAt_mul hL hL]
    exact add_nonneg hL0 hL0
  have hsub : (fun w ↦ deriv L w - L w ^ 2 / 2) = deriv L + fun w ↦ -(L w ^ 2 / 2) := by
    ext w
    simp [sub_eq_add_neg]
  rw [hsub]
  exact le_trans (le_min hdL0 hL20) (meromorphicOrderAt_add hL.deriv hL2)

/-- If `f` is meromorphic at `z` and `deriv f` has integer meromorphic order `k ∉ {0, -2}` at
`z`, then `TauCeti.schwarzian f` has a double pole (`meromorphicOrderAt = -2`) at `z`. -/
theorem meromorphicOrderAt_schwarzian_of_deriv_order {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) {k : ℤ} (hk0 : k ≠ 0) (hk2 : k ≠ -2)
    (hord : meromorphicOrderAt (deriv f) z = k) :
    meromorphicOrderAt (TauCeti.schwarzian f) z = (-2 : ℤ) := by
  rw [meromorphicOrderAt_congr (schwarzian_eventuallyEq_deriv_logDeriv_sub hf)]
  set L := logDeriv (deriv f)
  have hdf : MeromorphicAt (deriv f) z := hf.deriv
  have hL : MeromorphicAt L z := hdf.logDeriv
  have h1 : meromorphicOrderAt (deriv f) z ≠ 0 := by
    rw [hord]
    exact WithTop.coe_ne_zero.mpr hk0
  have h2 : meromorphicOrderAt (deriv f) z ≠ ⊤ := by
    rw [hord]
    exact WithTop.coe_ne_top
  have hordL : meromorphicOrderAt L z = (-1 : ℤ) :=
    meromorphicOrderAt_logDeriv_eq_neg_one h1 h2
  have horddL : meromorphicOrderAt (deriv L) z = (-2 : ℤ) := by
    simpa using meromorphicOrderAt_deriv_eq_sub_one (n := -1) (by norm_num) hordL
  have hordL2 : meromorphicOrderAt ((1 / 2 : ℂ) • L ^ 2) z = (-2 : ℤ) := by
    rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num),
      meromorphicOrderAt_pow hL, hordL]
    rfl
  have htrdL : meromorphicTrailingCoeffAt (deriv L) z = -(k : ℂ) := by
    rw [meromorphicTrailingCoeffAt_deriv hL (by norm_num) hordL,
      meromorphicTrailingCoeffAt_logDeriv hdf hk0 hord]
    ring
  have htrL2 : meromorphicTrailingCoeffAt ((1 / 2 : ℂ) • L ^ 2) z = (1 / 2 : ℂ) * (k : ℂ) ^ 2 := by
    have hsmul : ((1 / 2 : ℂ) • L ^ 2) = (fun _ : ℂ ↦ (1 / 2 : ℂ)) • L ^ 2 := rfl
    rw [hsmul, MeromorphicAt.meromorphicTrailingCoeffAt_smul (by fun_prop) (hL.pow 2),
      meromorphicTrailingCoeffAt_const, hL.meromorphicTrailingCoeffAt_pow,
      meromorphicTrailingCoeffAt_logDeriv hdf hk0 hord, smul_eq_mul]
  have htrne : meromorphicTrailingCoeffAt (deriv L) z -
      meromorphicTrailingCoeffAt ((1 / 2 : ℂ) • L ^ 2) z ≠ 0 := by
    rw [htrdL, htrL2]
    have heq : -(k : ℂ) - 1 / 2 * (k : ℂ) ^ 2 = -(k : ℂ) * ((k : ℂ) + 2) / 2 := by ring
    rw [heq]
    have hk0' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hk2' : (k : ℂ) + 2 ≠ 0 := by
      have : ((k + 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      simpa using this
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk0') hk2') two_ne_zero
  have hfun : (fun w ↦ deriv L w - L w ^ 2 / 2) = deriv L - (1 / 2 : ℂ) • L ^ 2 := by
    ext w
    simp [div_eq_inv_mul]
  rw [hfun, meromorphicOrderAt_sub_eq_of_trailingCoeff_sub_ne_zero hL.deriv
    ((hL.pow 2).const_smul (1 / 2 : ℂ)) (horddL.trans hordL2.symm) htrne, horddL]

/-- Trailing Laurent coefficient of `TauCeti.schwarzian f` at a point where `deriv f` has
integer order `k ∉ {0, -2}`: the `(w - z)⁻²` coefficient is `-k (k + 2) / 2`. -/
theorem meromorphicTrailingCoeffAt_schwarzian_of_deriv_order {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) {k : ℤ} (hk0 : k ≠ 0) (hk2 : k ≠ -2)
    (hord : meromorphicOrderAt (deriv f) z = k) :
    meromorphicTrailingCoeffAt (TauCeti.schwarzian f) z = -((k : ℂ) * ((k : ℂ) + 2) / 2) := by
  rw [meromorphicTrailingCoeffAt_congr_nhdsNE (schwarzian_eventuallyEq_deriv_logDeriv_sub hf)]
  set L := logDeriv (deriv f)
  have hdf : MeromorphicAt (deriv f) z := hf.deriv
  have hL : MeromorphicAt L z := hdf.logDeriv
  have h1 : meromorphicOrderAt (deriv f) z ≠ 0 := by rw [hord]; exact WithTop.coe_ne_zero.mpr hk0
  have h2 : meromorphicOrderAt (deriv f) z ≠ ⊤ := by rw [hord]; exact WithTop.coe_ne_top
  have hordL : meromorphicOrderAt L z = (-1 : ℤ) :=
    meromorphicOrderAt_logDeriv_eq_neg_one h1 h2
  have horddL : meromorphicOrderAt (deriv L) z = (-2 : ℤ) := by
    simpa using meromorphicOrderAt_deriv_eq_sub_one (n := -1) (by norm_num) hordL
  have hordL2 : meromorphicOrderAt ((1 / 2 : ℂ) • L ^ 2) z = (-2 : ℤ) := by
    rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num),
      meromorphicOrderAt_pow hL, hordL]; rfl
  have htrdL : meromorphicTrailingCoeffAt (deriv L) z = -(k : ℂ) := by
    rw [meromorphicTrailingCoeffAt_deriv hL (by norm_num) hordL,
      meromorphicTrailingCoeffAt_logDeriv hdf hk0 hord]; ring
  have htrL2 : meromorphicTrailingCoeffAt ((1 / 2 : ℂ) • L ^ 2) z = (1 / 2 : ℂ) * (k : ℂ) ^ 2 := by
    have hsmul : ((1 / 2 : ℂ) • L ^ 2) = (fun _ : ℂ ↦ (1 / 2 : ℂ)) • L ^ 2 := rfl
    rw [hsmul, MeromorphicAt.meromorphicTrailingCoeffAt_smul (by fun_prop) (hL.pow 2),
      meromorphicTrailingCoeffAt_const, hL.meromorphicTrailingCoeffAt_pow,
      meromorphicTrailingCoeffAt_logDeriv hdf hk0 hord, smul_eq_mul]
  have htrne : meromorphicTrailingCoeffAt (deriv L) z -
      meromorphicTrailingCoeffAt ((1 / 2 : ℂ) • L ^ 2) z ≠ 0 := by
    rw [htrdL, htrL2]
    have heq : -(k : ℂ) - 1 / 2 * (k : ℂ) ^ 2 = -(k : ℂ) * ((k : ℂ) + 2) / 2 := by ring
    rw [heq]
    have hk0' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hk2' : (k : ℂ) + 2 ≠ 0 := by
      have : ((k + 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      simpa using this
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk0') hk2') two_ne_zero
  have hfun : (fun w ↦ deriv L w - L w ^ 2 / 2) = deriv L - (1 / 2 : ℂ) • L ^ 2 := by
    ext w; simp [div_eq_inv_mul]
  rw [hfun]
  have hsub := hL.deriv.meromorphicTrailingCoeffAt_sub_eq_sub ((hL.pow 2).const_smul (1 / 2 : ℂ))
    (horddL.trans hordL2.symm) htrne
  rw [hsub, htrdL, htrL2]; ring

/-- At an analytic critical point of `f` of finite multiplicity `m ≥ 2` (so `f` is not locally
constant near `z`), `TauCeti.schwarzian f` has a double pole (`meromorphicOrderAt = -2`). -/
theorem meromorphicOrderAt_schwarzian_of_analyticAt_critical {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hm : 2 ≤ analyticOrderNatAt (fun w ↦ f w - f z) z) :
    meromorphicOrderAt (TauCeti.schwarzian f) z = (-2 : ℤ) := by
  set m := analyticOrderNatAt (fun w ↦ f w - f z) z
  have hm0 : m ≠ 0 := by omega
  have ha : AnalyticAt ℂ (fun w ↦ f w - f z) z := hf.sub analyticAt_const
  have ha_ne_top : analyticOrderAt (fun w ↦ f w - f z) z ≠ ⊤ := by
    intro htop
    have : m = 0 := by simp [m, analyticOrderNatAt, htop]
    exact hm0 this
  have hord_sub : meromorphicOrderAt (fun w ↦ f w - f z) z = (m : ℤ) := by
    rw [ha.meromorphicOrderAt_eq]
    have hcoe : analyticOrderAt (fun w ↦ f w - f z) z = (m : ℕ) :=
      (ENat.natCast_toNat ha_ne_top).symm
    rw [hcoe]
    simp
  have hderiv_sub : deriv (fun w ↦ f w - f z) = deriv f := by
    ext w
    exact deriv_sub_const (f z)
  have hord_deriv : meromorphicOrderAt (deriv f) z = ((m : ℤ) - 1 : ℤ) := by
    rw [← hderiv_sub]
    exact meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hord_sub
  exact meromorphicOrderAt_schwarzian_of_deriv_order hf.meromorphicAt (by omega) (by omega)
    hord_deriv

/-- At a simple pole of a meromorphic function `f`, `TauCeti.schwarzian f` is regular
(`0 ≤ meromorphicOrderAt (TauCeti.schwarzian f) z`). -/
theorem meromorphicOrderAt_schwarzian_of_simple_pole {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hord : meromorphicOrderAt f z = (-1 : ℤ)) :
    0 ≤ meromorphicOrderAt (TauCeti.schwarzian f) z := by
  rw [← meromorphicOrderAt_congr (schwarzian_fun_inv_eventuallyEq hf)]
  refine meromorphicOrderAt_schwarzian_of_deriv_order_zero hf.inv ?_
  have hinv : meromorphicOrderAt (fun w ↦ (f w)⁻¹) z = (1 : ℤ) := by
    change meromorphicOrderAt f⁻¹ z = (1 : ℤ)
    rw [meromorphicOrderAt_inv, hord]
    rfl
  simpa using meromorphicOrderAt_deriv_eq_sub_one (n := 1) (by norm_num) hinv

/-- At a multiple pole of `f` of order `m ≥ 2`, `TauCeti.schwarzian f` has a double pole
(`meromorphicOrderAt = -2`). -/
theorem meromorphicOrderAt_schwarzian_of_multiple_pole {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) {m : ℕ} (hm : 2 ≤ m)
    (hord : meromorphicOrderAt f z = (-(m : ℤ) : ℤ)) :
    meromorphicOrderAt (TauCeti.schwarzian f) z = (-2 : ℤ) := by
  have hm0 : ((-(m : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hderiv : meromorphicOrderAt (deriv f) z = (-(m : ℤ) - 1 : ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one hm0 hord
  exact meromorphicOrderAt_schwarzian_of_deriv_order hf (by omega) (by omega) hderiv

/-- At a multiple pole of `f` of order `m ≥ 2`, the trailing Laurent coefficient of
`TauCeti.schwarzian f` (the `(w - z)⁻²` coefficient) is `-((m : ℂ) ^ 2 - 1) / 2`. -/
theorem meromorphicTrailingCoeffAt_schwarzian_of_multiple_pole {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) {m : ℕ} (hm : 2 ≤ m)
    (hord : meromorphicOrderAt f z = (-(m : ℤ) : ℤ)) :
    meromorphicTrailingCoeffAt (TauCeti.schwarzian f) z = -(((m : ℂ) ^ 2 - 1) / 2) := by
  have hm0 : ((-(m : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hderiv : meromorphicOrderAt (deriv f) z = (-(m : ℤ) - 1 : ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one hm0 hord
  rw [meromorphicTrailingCoeffAt_schwarzian_of_deriv_order hf (by omega) (by omega) hderiv]
  push_cast; ring

/-- Local dichotomy for the Schwarzian derivative: at any point where `f` is meromorphic, either
`TauCeti.schwarzian f` is regular (`0 ≤ ord`) or it has a double pole (`ord = -2`). -/
theorem meromorphicOrderAt_schwarzian_dichotomy {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) :
    0 ≤ meromorphicOrderAt (TauCeti.schwarzian f) z ∨
      meromorphicOrderAt (TauCeti.schwarzian f) z = (-2 : ℤ) := by
  rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnonneg
  · cases hord : meromorphicOrderAt f z with
    | top => simp [hord] at hneg
    | coe n =>
      have hn : n < 0 := WithTop.coe_lt_coe.mp (hord ▸ hneg)
      rcases eq_or_ne n (-1) with rfl | hn1
      · exact Or.inl (meromorphicOrderAt_schwarzian_of_simple_pole hf hord)
      · refine Or.inr (meromorphicOrderAt_schwarzian_of_multiple_pole hf
          (m := (-n).toNat) (by omega) ?_)
        rw [hord]
        congr 1
        omega
  · have hderiv_nonneg : 0 ≤ meromorphicOrderAt (deriv f) z :=
      meromorphicOrderAt_deriv_nonneg hf hnonneg
    cases hord' : meromorphicOrderAt (deriv f) z with
    | top =>
      left
      have hzero : TauCeti.schwarzian f =ᶠ[𝓝[≠] z] 0 := by
        filter_upwards [meromorphicOrderAt_eq_top_iff.mp hord'] with w hw
        exact TauCeti.schwarzian_of_deriv_eq_zero hw
      rw [meromorphicOrderAt_congr hzero, meromorphicOrderAt_eq_top_iff.mpr (by simp)]
      exact le_top
    | coe k =>
      have hk : 0 ≤ k := WithTop.coe_le_coe.mp (hord' ▸ hderiv_nonneg)
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Or.inl (meromorphicOrderAt_schwarzian_of_deriv_order_zero hf hord')
      · exact Or.inr (meromorphicOrderAt_schwarzian_of_deriv_order hf hk0 (by omega) hord')

/-- At any point where `f` is meromorphic, `TauCeti.schwarzian f` has meromorphic order at least
`-2`. -/
theorem meromorphicOrderAt_schwarzian_ge_neg_two {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) :
    (-2 : ℤ) ≤ meromorphicOrderAt (TauCeti.schwarzian f) z := by
  rcases meromorphicOrderAt_schwarzian_dichotomy hf with h | h
  · exact le_trans (by decide) h
  · rw [h]

/-! ### Global pole-divisor and Nevanlinna counting-function bounds -/

/-- Global pole-divisor bound for the Schwarzian derivative: for any meromorphic `f : ℂ → ℂ`,
every pole of `TauCeti.schwarzian f` has order `2` and occurs either at a zero of `deriv f`
or at a multiple pole of `f`, yielding
`(divisor (S(f)))⁻ ≤ 2 • (divisor (f'))⁺ + (divisor f)⁻`. -/
theorem divisor_negPart_schwarzian_le {f : ℂ → ℂ} (hf : Meromorphic f) :
    (MeromorphicOn.divisor (TauCeti.schwarzian f) Set.univ)⁻ ≤
      2 • (MeromorphicOn.divisor (deriv f) Set.univ)⁺ +
        (MeromorphicOn.divisor f Set.univ)⁻ := by
  intro z
  change (MeromorphicOn.divisor (TauCeti.schwarzian f) Set.univ)⁻ z ≤
    (2 • (MeromorphicOn.divisor (deriv f) Set.univ)⁺ +
      (MeromorphicOn.divisor f Set.univ)⁻) z
  have hS : MeromorphicOn (TauCeti.schwarzian f) Set.univ := hf.schwarzian.meromorphicOn
  have hdf : MeromorphicOn (deriv f) Set.univ := hf.deriv.meromorphicOn
  have hfm : MeromorphicOn f Set.univ := hf.meromorphicOn
  have hpos_df : 0 ≤ (MeromorphicOn.divisor (deriv f) Set.univ)⁺ z :=
    posPart_nonneg (MeromorphicOn.divisor (deriv f) Set.univ) z
  have hneg_f : 0 ≤ (MeromorphicOn.divisor f Set.univ)⁻ z :=
    negPart_nonneg (MeromorphicOn.divisor f Set.univ) z
  rcases meromorphicOrderAt_schwarzian_dichotomy (hf z) with hreg | hpole
  · have hSz_nonneg : 0 ≤ MeromorphicOn.divisor (TauCeti.schwarzian f) Set.univ z := by
      rw [hS.divisor_apply (Set.mem_univ z)]
      cases hord : meromorphicOrderAt (TauCeti.schwarzian f) z with
      | top => simp
      | coe n =>
        simp only [WithTop.untop₀_coe]
        exact WithTop.coe_le_coe.mp (hord ▸ hreg)
    have hSz_neg : (MeromorphicOn.divisor (TauCeti.schwarzian f) Set.univ)⁻ z = 0 :=
      negPart_eq_zero.mpr hSz_nonneg
    rw [hSz_neg]
    simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_nsmul,
      Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.ofNat_apply, Nat.cast_ofNat]
    omega
  · have hSz : MeromorphicOn.divisor (TauCeti.schwarzian f) Set.univ z = -2 := by
      rw [hS.divisor_apply (Set.mem_univ z), hpole]
      rfl
    have hSz_neg : (MeromorphicOn.divisor (TauCeti.schwarzian f) Set.univ)⁻ z = 2 := by
      change max (-(MeromorphicOn.divisor (TauCeti.schwarzian f) Set.univ z)) 0 = 2
      rw [hSz]
      norm_num
    rw [hSz_neg]
    simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_nsmul,
      Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.ofNat_apply, Nat.cast_ofNat]
    rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnonneg
    · cases hord : meromorphicOrderAt f z with
      | top => simp [hord] at hneg
      | coe n =>
        have hn : n < 0 := WithTop.coe_lt_coe.mp (hord ▸ hneg)
        have hn1 : n ≠ -1 := by
          rintro rfl
          have h0 := meromorphicOrderAt_schwarzian_of_simple_pole (hf z) hord
          rw [hpole] at h0
          exact absurd h0 (by decide)
        have hfz : MeromorphicOn.divisor f Set.univ z = n := by
          rw [hfm.divisor_apply (Set.mem_univ z), hord]
          rfl
        have hfz_neg : 2 ≤ (MeromorphicOn.divisor f Set.univ)⁻ z := by
          change 2 ≤ max (-(MeromorphicOn.divisor f Set.univ z)) 0
          rw [hfz]
          omega
        omega
    · have hdf_nonneg : 0 ≤ meromorphicOrderAt (deriv f) z :=
        meromorphicOrderAt_deriv_nonneg (hf z) hnonneg
      cases hord' : meromorphicOrderAt (deriv f) z with
      | top =>
        have hzero : TauCeti.schwarzian f =ᶠ[𝓝[≠] z] 0 := by
          filter_upwards [meromorphicOrderAt_eq_top_iff.mp hord'] with w hw
          exact TauCeti.schwarzian_of_deriv_eq_zero hw
        have htop : meromorphicOrderAt (TauCeti.schwarzian f) z = ⊤ :=
          (meromorphicOrderAt_congr hzero).trans (meromorphicOrderAt_eq_top_iff.mpr (by simp))
        rw [htop] at hpole
        exact absurd hpole (by decide)
      | coe k =>
        have hk : 0 ≤ k := WithTop.coe_le_coe.mp (hord' ▸ hdf_nonneg)
        have hk0 : k ≠ 0 := by
          rintro rfl
          have h0 := meromorphicOrderAt_schwarzian_of_deriv_order_zero (hf z) hord'
          rw [hpole] at h0
          exact absurd h0 (by decide)
        have hdfz : MeromorphicOn.divisor (deriv f) Set.univ z = k := by
          rw [hdf.divisor_apply (Set.mem_univ z), hord']
          rfl
        have hdfz_pos : 1 ≤ (MeromorphicOn.divisor (deriv f) Set.univ)⁺ z := by
          change 1 ≤ max (MeromorphicOn.divisor (deriv f) Set.univ z) 0
          rw [hdfz]
          omega
        omega

/-- Nevanlinna counting-function bound for the Schwarzian derivative: for any meromorphic
`f : ℂ → ℂ` and `1 ≤ r`,
`logCounting (TauCeti.schwarzian f) ⊤ r ≤ 2 * logCounting (deriv f) 0 r + logCounting f ⊤ r`. -/
theorem logCounting_schwarzian_top_le {f : ℂ → ℂ} (hf : Meromorphic f) {r : ℝ} (hr : 1 ≤ r) :
    ValueDistribution.logCounting (TauCeti.schwarzian f) ⊤ r ≤
      2 * ValueDistribution.logCounting (deriv f) 0 r +
        ValueDistribution.logCounting f ⊤ r := by
  have hle := Function.locallyFinsuppWithin.logCounting_le (divisor_negPart_schwarzian_le hf) hr
  rw [map_add, map_nsmul] at hle
  simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.ofNat_apply, Nat.cast_ofNat] at hle
  simpa only [logCounting_top, logCounting_zero] using hle

/-! ### Explicit Schwarzian formulas for elementary functions -/

/-- The Schwarzian derivative of `w ↦ exp (c * w)` for `c ≠ 0` is `-c ^ 2 / 2`. -/
theorem schwarzian_exp_mul {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    TauCeti.schwarzian (fun w ↦ Complex.exp (c * w)) z = -c ^ 2 / 2 := by
  have h1 : deriv (fun w ↦ Complex.exp (c * w)) = fun w ↦ c * Complex.exp (c * w) := by
    ext w
    rw [deriv_comp_mul_left, Complex.deriv_exp, smul_eq_mul]
  have h2 : deriv (deriv (fun w ↦ Complex.exp (c * w))) =
      fun w ↦ c ^ 2 * Complex.exp (c * w) := by
    rw [h1]
    ext w
    rw [deriv_const_mul_field, deriv_comp_mul_left, Complex.deriv_exp, smul_eq_mul]
    ring
  have h3 : deriv (deriv (deriv (fun w ↦ Complex.exp (c * w)))) =
      fun w ↦ c ^ 3 * Complex.exp (c * w) := by
    rw [h2]
    ext w
    rw [deriv_const_mul_field, deriv_comp_mul_left, Complex.deriv_exp, smul_eq_mul]
    ring
  rw [schwarzian_eq_deriv_expr, h3, h2, h1]
  have he : Complex.exp (c * z) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hc, he]
  ring

/-- Away from zeros of `exp z - 1`, the Schwarzian derivative of `w ↦ (exp w - 1)⁻¹` is `-1 / 2`.
-/
theorem schwarzian_inv_exp_sub_one (z : ℂ) (hz : Complex.exp z ≠ 1) :
    TauCeti.schwarzian (fun w ↦ (Complex.exp w - 1)⁻¹) z = -1 / 2 := by
  have han : AnalyticAt ℂ (fun w ↦ Complex.exp w - 1) z := by fun_prop
  rw [TauCeti.schwarzian_fun_inv han (sub_ne_zero.mpr hz)]
  have haff : (fun w ↦ Complex.exp w - 1) = fun w ↦ 1 * Complex.exp (1 * w) + (-1) := by
    ext w
    simp [sub_eq_add_neg]
  rw [haff, TauCeti.schwarzian_const_mul_add one_ne_zero (-1),
    schwarzian_exp_mul one_ne_zero z]
  ring

/-- Explicit formula for the Schwarzian derivative of `w ↦ exp (c * w) - w` at any noncritical
point `z` (`c * exp (c * z) - 1 ≠ 0`). -/
theorem schwarzian_exp_mul_sub_id {c : ℂ} (z : ℂ) (hz : c * Complex.exp (c * z) - 1 ≠ 0) :
    TauCeti.schwarzian (fun w ↦ Complex.exp (c * w) - w) z =
      -c ^ 3 * Complex.exp (c * z) * (c * Complex.exp (c * z) + 2) /
        (2 * (c * Complex.exp (c * z) - 1) ^ 2) := by
  have h1 : deriv (fun w ↦ Complex.exp (c * w) - w) =
      fun w ↦ c * Complex.exp (c * w) - 1 := by
    ext w
    have h := ((Complex.hasDerivAt_exp (c * w)).comp w
      ((hasDerivAt_id w).const_mul c)).sub (hasDerivAt_id w)
    rw [show (fun u ↦ Complex.exp (c * u) - u) = (Complex.exp ∘ (c * ·)) - id from rfl]
    simpa [mul_comm] using h.deriv
  have h2 : deriv (deriv (fun w ↦ Complex.exp (c * w) - w)) =
      fun w ↦ c ^ 2 * Complex.exp (c * w) := by
    rw [h1]
    ext w
    rw [deriv_sub_const, deriv_const_mul_field, deriv_comp_mul_left, Complex.deriv_exp,
      smul_eq_mul]
    ring
  have h3 : deriv (deriv (deriv (fun w ↦ Complex.exp (c * w) - w))) =
      fun w ↦ c ^ 3 * Complex.exp (c * w) := by
    rw [h2]
    ext w
    rw [deriv_const_mul_field, deriv_comp_mul_left, Complex.deriv_exp, smul_eq_mul]
    ring
  rw [schwarzian_eq_deriv_expr, h3, h2, h1]
  field_simp [hz]
  ring

/-- Explicit formula for the Schwarzian derivative of `w ↦ sin (c * w)` for `c ≠ 0` and
`cos (c * z) ≠ 0`. -/
theorem schwarzian_sin_mul {c : ℂ} (hc : c ≠ 0) (z : ℂ) (hz : Complex.cos (c * z) ≠ 0) :
    TauCeti.schwarzian (fun w ↦ Complex.sin (c * w)) z =
      (c ^ 2 / 2) * (1 - 3 / Complex.cos (c * z) ^ 2) := by
  have h1 : deriv (fun w ↦ Complex.sin (c * w)) = fun w ↦ c * Complex.cos (c * w) := by
    ext w
    rw [deriv_comp_mul_left, Complex.deriv_sin, smul_eq_mul]
  have h2 : deriv (deriv (fun w ↦ Complex.sin (c * w))) =
      fun w ↦ (-c ^ 2) * Complex.sin (c * w) := by
    rw [h1]
    ext w
    rw [deriv_const_mul_field, deriv_comp_mul_left, Complex.deriv_cos, smul_eq_mul]
    ring
  have h3 : deriv (deriv (deriv (fun w ↦ Complex.sin (c * w)))) =
      fun w ↦ -(c ^ 3 * Complex.cos (c * w)) := by
    rw [h2]
    ext w
    rw [deriv_const_mul_field, deriv_comp_mul_left, Complex.deriv_sin, smul_eq_mul]
    ring
  rw [schwarzian_eq_deriv_expr, h3, h2, h1]
  have hsc : Complex.sin (c * z) ^ 2 = 1 - Complex.cos (c * z) ^ 2 := by
    linear_combination Complex.sin_sq_add_cos_sq (c * z)
  dsimp only
  field_simp [hc, hz]
  rw [hsc]
  ring

/-- Explicit formula for the Schwarzian derivative of `w ↦ (sin (c * w) + d)⁻¹` for `c ≠ 0`,
`sin (c * z) + d ≠ 0`, and `cos (c * z) ≠ 0`. -/
theorem schwarzian_inv_sin_mul_add {c d : ℂ} (hc : c ≠ 0) (z : ℂ)
    (h1 : Complex.sin (c * z) + d ≠ 0) (h2 : Complex.cos (c * z) ≠ 0) :
    TauCeti.schwarzian (fun w ↦ (Complex.sin (c * w) + d)⁻¹) z =
      (c ^ 2 / 2) * (1 - 3 / Complex.cos (c * z) ^ 2) := by
  have han : AnalyticAt ℂ (fun w ↦ Complex.sin (c * w) + d) z := by fun_prop
  rw [TauCeti.schwarzian_fun_inv han h1]
  have haff : (fun w ↦ Complex.sin (c * w) + d) = fun w ↦ 1 * Complex.sin (c * w) + d := by
    ext w
    simp
  rw [haff, TauCeti.schwarzian_const_mul_add one_ne_zero d, schwarzian_sin_mul hc z h2]

/-! ### Schwarzian derivative of solutions to the Weierstrass ODE -/

/-- If `f` is analytic at `z` with `deriv f z ≠ 0` and satisfies the Weierstrass differential
equation `(f')² = 4 f³ - g₂ f - g₃` on a neighborhood of `z`, then its Schwarzian derivative at
`z` is the rational expression
`(-6 f(z)⁴ - 3 g₂ f(z)² - 12 g₃ f(z) - (3 / 8) g₂²) / (4 f(z)³ - g₂ f(z) - g₃)`. -/
theorem schwarzian_of_weierstrass_ode {f : ℂ → ℂ} {g₂ g₃ z : ℂ}
    (hf : AnalyticAt ℂ f z) (hdz : deriv f z ≠ 0)
    (hode : ∀ᶠ w in 𝓝 z, deriv f w ^ 2 = 4 * f w ^ 3 - g₂ * f w - g₃) :
    TauCeti.schwarzian f z =
      (-6 * f z ^ 4 - 3 * g₂ * f z ^ 2 - 12 * g₃ * f z - 3 / 8 * g₂ ^ 2) /
        (4 * f z ^ 3 - g₂ * f z - g₃) := by
  have hode_eq : (fun w ↦ deriv f w ^ 2) =ᶠ[𝓝 z] fun w ↦ 4 * f w ^ 3 - g₂ * f w - g₃ := hode
  have hd2_ev : deriv (deriv f) =ᶠ[𝓝 z] fun w ↦ 6 * f w ^ 2 - g₂ / 2 := by
    filter_upwards [hode_eq.deriv, hf.eventually_analyticAt,
      hf.deriv.continuousAt.eventually_ne hdz] with w hw hfw hfw'
    have hlhs : deriv (fun u ↦ deriv f u ^ 2) w = 2 * deriv f w * deriv (deriv f) w := by
      have h := hfw.deriv.differentiableAt.hasDerivAt.pow 2
      simpa [Pi.pow_def] using h.deriv
    have hrhs : deriv (fun u ↦ 4 * f u ^ 3 - g₂ * f u - g₃) w =
        (12 * f w ^ 2 - g₂) * deriv f w := by
      have hdf := hfw.differentiableAt.hasDerivAt
      have h := (((hdf.pow 3).const_mul 4).sub (hdf.const_mul g₂)).sub_const g₃
      linear_combination h.deriv
    rw [hlhs, hrhs] at hw
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hfw')
    linear_combination hw
  have hd2 : deriv (deriv f) z = 6 * f z ^ 2 - g₂ / 2 := hd2_ev.eq_of_nhds
  have hd3 : deriv (deriv (deriv f)) z = 12 * f z * deriv f z := by
    rw [hd2_ev.deriv.eq_of_nhds]
    have h := ((hf.differentiableAt.hasDerivAt.pow 2).const_mul 6).sub_const (g₂ / 2)
    linear_combination h.deriv
  have h1 : deriv f z ^ 2 = 4 * f z ^ 3 - g₂ * f z - g₃ := hode.self_of_nhds
  have hcub : 4 * f z ^ 3 - g₂ * f z - g₃ ≠ 0 := h1 ▸ pow_ne_zero 2 hdz
  rw [TauCeti.schwarzian_eq_div_sub_sq, show iteratedDeriv 3 f z = deriv (deriv (deriv f)) z by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one],
    show iteratedDeriv 2 f z = deriv (deriv f) z by rw [iteratedDeriv_succ, iteratedDeriv_one],
    hd3, hd2, mul_div_cancel_right₀ _ hdz, div_pow, h1, eq_div_iff hcub]
  have hcancel : (6 * f z ^ 2 - g₂ / 2) ^ 2 / (4 * f z ^ 3 - g₂ * f z - g₃) *
      (4 * f z ^ 3 - g₂ * f z - g₃) = (6 * f z ^ 2 - g₂ / 2) ^ 2 :=
    div_mul_cancel₀ _ hcub
  linear_combination -3 / 2 * hcancel

/-- Factored form of `ValueDistribution.schwarzian_of_weierstrass_ode` when the Weierstrass cubic
factors at `f z` as `4 f(z)³ - g₂ f(z) - g₃ = 4 (f(z) - e₁) (f(z) - e₂) (f(z) - e₃)`. -/
theorem schwarzian_of_weierstrass_ode_factored {f : ℂ → ℂ} {g₂ g₃ e₁ e₂ e₃ z : ℂ}
    (hf : AnalyticAt ℂ f z) (hdz : deriv f z ≠ 0)
    (hode : ∀ᶠ w in 𝓝 z, deriv f w ^ 2 = 4 * f w ^ 3 - g₂ * f w - g₃)
    (hfac : 4 * f z ^ 3 - g₂ * f z - g₃ = 4 * (f z - e₁) * (f z - e₂) * (f z - e₃)) :
    TauCeti.schwarzian f z =
      -(3 / 32) * (16 * f z ^ 4 + 8 * g₂ * f z ^ 2 + 32 * g₃ * f z + g₂ ^ 2) /
        ((f z - e₁) * (f z - e₂) * (f z - e₃)) := by
  have hden : (f z - e₁) * (f z - e₂) * (f z - e₃) ≠ 0 := by
    intro h0
    have : deriv f z ^ 2 = 0 := by
      rw [hode.self_of_nhds, hfac]
      linear_combination 4 * h0
    exact pow_ne_zero 2 hdz this
  rw [schwarzian_of_weierstrass_ode hf hdz hode, hfac]
  field_simp [hden]
  ring

end ValueDistribution

/-! ### Half-period Vieta relations, shift identity, and Schwarzian of `PeriodPair.weierstrassP` -/

namespace PeriodPair

private lemma half_add_notMem_lattice (L : PeriodPair) : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := by
  have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by simp)
  have heq : (L.ω₁ + L.ω₂) / 2 = ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ := by
    push_cast
    ring
  rw [heq]
  exact h

private lemma derivWeierstrassP_half_period (L : PeriodPair) (l : L.lattice) :
    L.derivWeierstrassP ((l : ℂ) / 2) = 0 := by
  have h : L.derivWeierstrassP (-(l : ℂ) / 2 + (l : ℂ)) = L.derivWeierstrassP (-(l : ℂ) / 2) :=
    L.derivWeierstrassP_add_coe (-(l : ℂ) / 2) l
  have h1 : -(l : ℂ) / 2 + (l : ℂ) = (l : ℂ) / 2 := by ring
  have h2 : -(l : ℂ) / 2 = -((l : ℂ) / 2) := by ring
  rw [h1, h2, L.derivWeierstrassP_neg] at h
  exact CharZero.eq_neg_self_iff.mp h

private lemma weierstrassP_ne_of_half_period_sub_notMem (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (hdu : L.derivWeierstrassP u = 0) (hdv : L.derivWeierstrassP v = 0)
    (hsub : u - v ∉ L.lattice) :
    L.weierstrassP u ≠ L.weierstrassP v := by
  intro heq
  have hpt : L.weierstrassPoint u = L.weierstrassPoint v := by
    rw [L.weierstrassPoint_of_notMem hu, L.weierstrassPoint_of_notMem hv]
    simp [heq, hdu, hdv]
  have hq : (QuotientAddGroup.mk u : ℂ ⧸ L.lattice.toAddSubgroup) = QuotientAddGroup.mk v := by
    apply L.weierstrassPointEquiv.injective
    simpa only [weierstrassPointEquiv_mk] using hpt
  rw [QuotientAddGroup.eq] at hq
  have hmem : u - v ∈ L.lattice := by
    have : -(u - v) ∈ L.lattice := by
      simpa [sub_eq_add_neg, add_comm] using hq
    simpa using neg_mem this
  exact hsub hmem

/-- **Half-period Vieta relations and cubic factorization** for `PeriodPair.weierstrassP`:
the half-period values `e₁ = ℘(ω₁ / 2)`, `e₂ = ℘(ω₂ / 2)`, `e₃ = ℘((ω₁ + ω₂) / 2)` are pairwise
distinct roots of `4 w³ - g₂ w - g₃`, satisfy `e₁ + e₂ + e₃ = 0`,
`e₁ e₂ + e₂ e₃ + e₃ e₁ = -g₂ / 4`, `e₁ e₂ e₃ = g₃ / 4`, and factor the Weierstrass cubic as
`4 w³ - g₂ w - g₃ = 4 (w - e₁)(w - e₂)(w - e₃)`. -/
theorem weierstrassP_half_period_vieta (L : PeriodPair) :
    let e₁ := L.weierstrassP (L.ω₁ / 2)
    let e₂ := L.weierstrassP (L.ω₂ / 2)
    let e₃ := L.weierstrassP ((L.ω₁ + L.ω₂) / 2)
    e₁ + e₂ + e₃ = 0 ∧
    e₁ * e₂ + e₂ * e₃ + e₃ * e₁ = -L.g₂ / 4 ∧
    e₁ * e₂ * e₃ = L.g₃ / 4 ∧
    e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₃ ∧
    ∀ w : ℂ, 4 * w ^ 3 - L.g₂ * w - L.g₃ = 4 * (w - e₁) * (w - e₂) * (w - e₃) := by
  intro e₁ e₂ e₃
  have hω₁ := L.ω₁_div_two_notMem_lattice
  have hω₂ := L.ω₂_div_two_notMem_lattice
  have hω₃ := L.half_add_notMem_lattice
  have hd₁ : L.derivWeierstrassP (L.ω₁ / 2) = 0 :=
    L.derivWeierstrassP_half_period ⟨L.ω₁, L.ω₁_mem_lattice⟩
  have hd₂ : L.derivWeierstrassP (L.ω₂ / 2) = 0 :=
    L.derivWeierstrassP_half_period ⟨L.ω₂, L.ω₂_mem_lattice⟩
  have hd₃ : L.derivWeierstrassP ((L.ω₁ + L.ω₂) / 2) = 0 :=
    L.derivWeierstrassP_half_period ⟨L.ω₁ + L.ω₂, add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice⟩
  have hr₁ : 4 * e₁ ^ 3 - L.g₂ * e₁ - L.g₃ = 0 := by
    have hsq := L.derivWeierstrassP_sq (L.ω₁ / 2) hω₁
    rw [hd₁] at hsq
    linear_combination -hsq
  have hr₂ : 4 * e₂ ^ 3 - L.g₂ * e₂ - L.g₃ = 0 := by
    have hsq := L.derivWeierstrassP_sq (L.ω₂ / 2) hω₂
    rw [hd₂] at hsq
    linear_combination -hsq
  have hr₃ : 4 * e₃ ^ 3 - L.g₂ * e₃ - L.g₃ = 0 := by
    have hsq := L.derivWeierstrassP_sq ((L.ω₁ + L.ω₂) / 2) hω₃
    rw [hd₃] at hsq
    linear_combination -hsq
  have hsub12 : L.ω₁ / 2 - L.ω₂ / 2 ∉ L.lattice := by
    have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -(1 / 2))).not.mpr (by simp)
    simpa [sub_eq_add_neg, div_eq_inv_mul] using h
  have hsub23 : L.ω₂ / 2 - (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := by
    have h : L.ω₂ / 2 - (L.ω₁ + L.ω₂) / 2 = -(L.ω₁ / 2) := by ring
    rw [h]
    exact fun hm ↦ hω₁ (by simpa using neg_mem hm)
  have hsub13 : L.ω₁ / 2 - (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := by
    have h : L.ω₁ / 2 - (L.ω₁ + L.ω₂) / 2 = -(L.ω₂ / 2) := by ring
    rw [h]
    exact fun hm ↦ hω₂ (by simpa using neg_mem hm)
  have h12 : e₁ ≠ e₂ := L.weierstrassP_ne_of_half_period_sub_notMem hω₁ hω₂ hd₁ hd₂ hsub12
  have h23 : e₂ ≠ e₃ := L.weierstrassP_ne_of_half_period_sub_notMem hω₂ hω₃ hd₂ hd₃ hsub23
  have h13 : e₁ ≠ e₃ := L.weierstrassP_ne_of_half_period_sub_notMem hω₁ hω₃ hd₁ hd₃ hsub13
  have hq12 : 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - L.g₂ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h12)
    linear_combination hr₁ - hr₂
  have hq23 : 4 * (e₂ ^ 2 + e₂ * e₃ + e₃ ^ 2) - L.g₂ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h23)
    linear_combination hr₂ - hr₃
  have hsum : e₁ + e₂ + e₃ = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (sub_ne_zero.mpr h13))
    linear_combination hq12 - hq23
  have hpair : e₁ * e₂ + e₂ * e₃ + e₃ * e₁ = -L.g₂ / 4 := by
    linear_combination (-hq12 + 4 * (e₁ + e₂) * hsum) / 4
  have hprod : e₁ * e₂ * e₃ = L.g₃ / 4 := by
    linear_combination (hr₁ + 4 * e₁ * hpair - 4 * e₁ ^ 2 * hsum) / 4
  refine ⟨hsum, hpair, hprod, h12, h23, h13, fun w ↦ ?_⟩
  linear_combination 4 * w ^ 2 * hsum - 4 * w * hpair + 4 * hprod

/-- **Half-period shift identity** for `PeriodPair.weierstrassP`: for `z ∉ L.lattice` with
`z + ω₁ / 2 ∉ L.lattice`,
`(℘(z + ω₁ / 2) - e₁) * (℘(z) - e₁) = (e₁ - e₂) * (e₁ - e₃)`. -/
theorem weierstrassP_half_period_shift (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) (hz1 : z + L.ω₁ / 2 ∉ L.lattice) :
    (L.weierstrassP (z + L.ω₁ / 2) - L.weierstrassP (L.ω₁ / 2)) *
      (L.weierstrassP z - L.weierstrassP (L.ω₁ / 2)) =
    (L.weierstrassP (L.ω₁ / 2) - L.weierstrassP (L.ω₂ / 2)) *
      (L.weierstrassP (L.ω₁ / 2) - L.weierstrassP ((L.ω₁ + L.ω₂) / 2)) := by
  obtain ⟨hsum, -, -, -, -, -, hfac⟩ := L.weierstrassP_half_period_vieta
  set e₁ := L.weierstrassP (L.ω₁ / 2)
  set e₂ := L.weierstrassP (L.ω₂ / 2)
  set e₃ := L.weierstrassP ((L.ω₁ + L.ω₂) / 2)
  have hω₁ := L.ω₁_div_two_notMem_lattice
  have hd₁ : L.derivWeierstrassP (L.ω₁ / 2) = 0 :=
    L.derivWeierstrassP_half_period ⟨L.ω₁, L.ω₁_mem_lattice⟩
  have hne : L.weierstrassP z ≠ e₁ := by
    intro heq
    have hdz : L.derivWeierstrassP z = 0 := by
      have hsq : L.derivWeierstrassP z ^ 2 = 0 := by
        rw [L.derivWeierstrassP_sq z hz, hfac, heq]
        ring
      exact sq_eq_zero_iff.mp hsq
    have hsub : z - L.ω₁ / 2 ∉ L.lattice := by
      intro hm
      have : z + L.ω₁ / 2 = (z - L.ω₁ / 2) + L.ω₁ := by ring
      rw [this] at hz1
      exact hz1 (add_mem hm L.ω₁_mem_lattice)
    exact L.weierstrassP_ne_of_half_period_sub_notMem hz hω₁ hdz hd₁ hsub heq
  have hadd : L.weierstrassP (z + L.ω₁ / 2) =
      (L.derivWeierstrassP z / (L.weierstrassP z - e₁)) ^ 2 / 4 - L.weierstrassP z - e₁ := by
    have h := L.weierstrassP_add hz hω₁ hne
    simpa only [hd₁, sub_zero] using h
  have hsq : L.derivWeierstrassP z ^ 2 =
      4 * (L.weierstrassP z - e₁) * (L.weierstrassP z - e₂) * (L.weierstrassP z - e₃) := by
    rw [L.derivWeierstrassP_sq z hz, hfac]
  have hsub_ne : L.weierstrassP z - e₁ ≠ 0 := sub_ne_zero.mpr hne
  change (L.weierstrassP (z + L.ω₁ / 2) - e₁) * (L.weierstrassP z - e₁) =
    (e₁ - e₂) * (e₁ - e₃)
  rw [hadd, div_pow, hsq]
  field_simp [hsub_ne]
  linear_combination (e₁ - L.weierstrassP z) * hsum

/-- Explicit formula for the Schwarzian derivative of `PeriodPair.weierstrassP` at any
non-lattice, non-critical point `z`. -/
theorem schwarzian_weierstrassP (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) (hdz : L.derivWeierstrassP z ≠ 0) :
    TauCeti.schwarzian L.weierstrassP z =
      (-6 * L.weierstrassP z ^ 4 - 3 * L.g₂ * L.weierstrassP z ^ 2 -
          12 * L.g₃ * L.weierstrassP z - 3 / 8 * L.g₂ ^ 2) /
        (4 * L.weierstrassP z ^ 3 - L.g₂ * L.weierstrassP z - L.g₃) := by
  have han : AnalyticAt ℂ L.weierstrassP z := L.analyticOnNhd_weierstrassP z hz
  have hode : ∀ᶠ w in 𝓝 z,
      deriv L.weierstrassP w ^ 2 = 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃ := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    rw [L.deriv_weierstrassP]
    exact L.derivWeierstrassP_sq w hw
  have hdz' : deriv L.weierstrassP z ≠ 0 := by simpa [L.deriv_weierstrassP] using hdz
  exact ValueDistribution.schwarzian_of_weierstrass_ode han hdz' hode

end PeriodPair
