module

public import PaperLib.Analysis.Asymptotics.ErdelyiOscillatory.EndpointBounds
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Iterated Integration by Parts for Oscillatory Integrals with Endpoint Singularities

This module develops Erdélyi's iterated integration by parts reduction for oscillatory integrals on
compact intervals `[a, b]` whose amplitude `φ` vanishes to order `K` at both endpoints (`φ^(j)(a) =
φ^(j)(b) = 0` for `0 ≤ j ≤ K`) and whose `(K + 1)`-th derivative admits an inverse-square-root
endpoint decomposition `(x - a)^(-1/2) g₁(x) + (b - x)^(-1/2) g₂(x)` with `W^{1,1}` weights
`g₁, g₂`, or pointwise `O((x - a)^(-3/2) + (b - x)^(-3/2))` second-derivative control.

## Main declarations

* `Asymptotics.integral_Icc_iteratedDeriv_mul_cexp_eq`,
  `Asymptotics.norm_integral_Icc_iteratedDeriv_mul_cexp_eq`: exact `(K + 1)`-fold integration by
  parts identity for `∫ x in a..b, φ(x) * exp (I * q * x)`.
* `Asymptotics.norm_integral_Icc_rpow_neg_half_mul_weight_le`,
  `Asymptotics.norm_integral_Icc_sub_rpow_neg_half_mul_weight_le`: `5 / √q * (‖g‖_∞ + ‖g'‖_{L¹})`
  weighted inverse-square-root oscillatory bounds.
* `Asymptotics.norm_integral_Icc_mul_cexp_le_of_iteratedDeriv`,
  `Asymptotics.abs_integral_Icc_mul_sin_le_of_iteratedDeriv`,
  `Asymptotics.abs_integral_Icc_mul_cos_le_of_iteratedDeriv`: `10 * M * q^(-(K + 3/2))` decay
  bounds for complex exponential, sine, and cosine integrals.
* `Asymptotics.abs_integral_partition_mul_sin_le`: `10 * N * M * q^(-(K + 3/2))` bound over
  arbitrary finite partitions `D₀ < D₁ < ... < D_N`.
* `Asymptotics.norm_integral_Icc_mul_cexp_le_of_iteratedDeriv_deriv2`: `16 * M * q^(-(K + 3/2))`
  bound under pointwise `(K + 1)`-th and `(K + 2)`-th derivative estimates.
* `Asymptotics.exists_iteratedDeriv_oscillatory_witness`,
  `Asymptotics.not_norm_integral_Icc_mul_cexp_le_of_iteratedDeriv_only`: positive witness and
  sharpness counterexample demonstrating the necessity of derivative/weight control on `φ^(K+1)`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Set
open scoped ContDiff Topology

namespace Asymptotics

private lemma ae_Ioc_of_Ioo {a b : ℝ} {P : ℝ → Prop}
    (hP : ∀ x ∈ Ioo a b, P x) : ∀ᵐ x ∂volume, x ∈ Ioc a b → P x := by
  have hne : ∀ᵐ x ∂volume, x ≠ b := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hxb hx
  exact hP x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

private lemma ae_uIoc_of_Ioo {a b : ℝ} (hab : a ≤ b) {P : ℝ → Prop}
    (hP : ∀ x ∈ Ioo a b, P x) : ∀ᵐ x ∂volume, x ∈ uIoc a b → P x := by
  rw [Set.uIoc_of_le hab]
  exact ae_Ioc_of_Ioo hP

private lemma ae_eq_restrict_uIoc_of_Ioo {α : Type*} {a b : ℝ} (hab : a ≤ b) {f g : ℝ → α}
    (hfg : ∀ x ∈ Ioo a b, f x = g x) : f =ᵐ[volume.restrict (uIoc a b)] g :=
  (ae_restrict_iff' measurableSet_uIoc).mpr (ae_uIoc_of_Ioo hab hfg)

/-- Single-step integration by parts for `∫ x in a..b, g(x) * exp (I * q * x)` when `g` vanishes
at both endpoints `a ≤ b`. -/
lemma integral_Icc_mul_cexp_eq_of_endpoint_zero
    {a b q : ℝ} (hab : a ≤ b) (hq : 0 < q) {g g' : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hga : g a = 0) (hgb : g b = 0)
    (hg'_int : IntervalIntegrable g' volume a b) :
    (∫ x in a..b, g x * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
      -(1 / (Complex.I * (q : ℂ))) *
        ∫ x in a..b, g' x * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
  have hv_cont : ContinuousOn
      (fun t : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ)))
      (uIcc a b) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ))).continuousOn
  have hv'_int : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (Set.uIcc_of_le hab ▸ hg_cont) hv_cont
    (fun x hx ↦ hg_deriv x (by rwa [min_eq_left hab, max_eq_right hab] at hx))
    (fun x _ ↦ hasDerivAt_cexp_div_I_mul q x hq.ne')
    hg'_int hv'_int
  rw [hga, hgb, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hmul :
      (fun x : ℝ ↦
        g' x * (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) / (Complex.I * (q : ℂ)))) =
      fun x : ℝ ↦
        (1 / (Complex.I * (q : ℂ))) *
          (g' x * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) :=
    funext fun x ↦ by ring
  rw [hibp, hmul, intervalIntegral.integral_const_mul]
  ring

/-- **(K + 1)-fold integration by parts identity**: if `φ` and its derivatives up to order `K`
are continuous on `[a, b]`, differentiable on `(a, b)`, and vanish at both `a` and `b`, and
`iteratedDeriv (K + 1) φ` is interval integrable on `[a, b]`, then
`∫ x in a..b, φ(x) * exp (I * q * x) =`
`  (-(1 / (I * q)))^(K + 1) * ∫ x in a..b, φ^(K+1)(x) * exp (I * q * x)`. -/
theorem integral_Icc_iteratedDeriv_mul_cexp_eq
    (K : ℕ) {a b q : ℝ} (hab : a ≤ b) (hq : 0 < q) {φ : ℝ → ℝ}
    (hcont : ∀ j ≤ K, ContinuousOn (iteratedDeriv j φ) (Icc a b))
    (hderiv : ∀ j ≤ K, ∀ x ∈ Ioo a b,
      HasDerivAt (iteratedDeriv j φ) (iteratedDeriv (j + 1) φ x) x)
    (ha : ∀ j ≤ K, iteratedDeriv j φ a = 0)
    (hb : ∀ j ≤ K, iteratedDeriv j φ b = 0)
    (hint : IntervalIntegrable (iteratedDeriv (K + 1) φ) volume a b) :
    (∫ x in a..b, (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
      (-(1 / (Complex.I * (q : ℂ)))) ^ (K + 1) *
        ∫ x in a..b,
          ((iteratedDeriv (K + 1) φ x : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
  have hind : ∀ n : ℕ, n ≤ K + 1 →
      (∫ x in a..b, (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        (-(1 / (Complex.I * (q : ℂ)))) ^ n *
          ∫ x in a..b,
            ((iteratedDeriv n φ x : ℝ) : ℂ) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ n ih =>
      intro hn
      have hnK : n ≤ K := Nat.lt_succ_iff.mp hn
      rw [ih (Nat.le_succ_of_le hnK)]
      have hint_succ : IntervalIntegrable (iteratedDeriv (n + 1) φ) volume a b := by
        rcases eq_or_lt_of_le hnK with rfl | hlt
        · exact hint
        · exact (hcont (n + 1) hlt).intervalIntegrable_of_Icc hab
      have hstep := integral_Icc_mul_cexp_eq_of_endpoint_zero hab hq
        (g := fun x ↦ ((iteratedDeriv n φ x : ℝ) : ℂ))
        (g' := fun x ↦ ((iteratedDeriv (n + 1) φ x : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp_continuousOn (hcont n hnK))
        (fun x hx ↦ (hderiv n hnK x hx).ofReal_comp)
        (by simp [ha n hnK]) (by simp [hb n hnK])
        (intervalIntegrable_ofReal hint_succ)
      rw [hstep, pow_succ]
      ring
  exact hind (K + 1) le_rfl

/-- Norm identity corresponding to `Asymptotics.integral_Icc_iteratedDeriv_mul_cexp_eq`. -/
theorem norm_integral_Icc_iteratedDeriv_mul_cexp_eq
    (K : ℕ) {a b q : ℝ} (hab : a ≤ b) (hq : 0 < q) {φ : ℝ → ℝ}
    (hcont : ∀ j ≤ K, ContinuousOn (iteratedDeriv j φ) (Icc a b))
    (hderiv : ∀ j ≤ K, ∀ x ∈ Ioo a b,
      HasDerivAt (iteratedDeriv j φ) (iteratedDeriv (j + 1) φ x) x)
    (ha : ∀ j ≤ K, iteratedDeriv j φ a = 0)
    (hb : ∀ j ≤ K, iteratedDeriv j φ b = 0)
    (hint : IntervalIntegrable (iteratedDeriv (K + 1) φ) volume a b) :
    ‖∫ x in a..b, (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ =
      q ^ (-((K : ℝ) + 1)) *
        ‖∫ x in a..b,
          ((iteratedDeriv (K + 1) φ x : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ := by
  rw [integral_Icc_iteratedDeriv_mul_cexp_eq K hab hq hcont hderiv ha hb hint, norm_mul, norm_pow,
    norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hq.le, one_div, ← Real.rpow_natCast q⁻¹ (K + 1), ← Real.rpow_neg_one q,
    ← Real.rpow_mul hq.le]
  push_cast
  ring_nf

/-- Weighted left-endpoint inverse-square-root oscillatory integral bound: for `a < b`, `0 < q`,
and `g` continuous on `[a, b]` with derivative `g'` on `(a, b)`,
`‖∫ x in a..b, (x - a)^(-1/2) * g(x) * exp (I * q * x)‖ ≤`
`  (5 / √q) * (|g b| + ∫ x in a..b, |g' x|)`. -/
theorem norm_integral_Icc_rpow_neg_half_mul_weight_le
    {a b q : ℝ} (hab : a < b) (hq : 0 < q) {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' volume a b) :
    ‖∫ x in a..b,
        (((x - a) ^ (-(1 / 2 : ℝ)) * g x : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
      (5 / √q) * (|g b| + ∫ x in a..b, |g' x|) := by
  let f₁ : ℝ → ℂ := fun t ↦
    (((t - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (t : ℂ))
  let H₁ : ℝ → ℂ := fun x ↦ ∫ t in a..x, f₁ t
  have hf₁ : IntervalIntegrable f₁ volume a b :=
    intervalIntegrable_sub_rpow_mul_cexp le_rfl hab.le (by norm_num)
  have hH₁_cont : ContinuousOn H₁ (uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval' hf₁ left_mem_uIcc
  have hf₁_contOn : ContinuousOn f₁ (Ioo a b) := by
    have hpow : ContinuousOn (fun t : ℝ ↦ (t - a) ^ (-(1 / 2 : ℝ))) (Ioo a b) :=
      (continuousOn_id.sub continuousOn_const).rpow_const
        fun x hx ↦ Or.inl (sub_pos.mpr hx.1).ne'
    exact (Complex.continuous_ofReal.comp_continuousOn hpow).mul
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (Complex.I * (q : ℂ) * (t : ℂ))).continuousOn
  have hH₁_deriv : ∀ x ∈ Ioo a b, HasDerivAt H₁ (f₁ x) x := by
    intro x hx
    have hf₁_ax : IntervalIntegrable f₁ volume a x :=
      hf₁.mono_set (Set.uIcc_of_le hx.1.le ▸ Set.uIcc_of_le hab.le ▸ Icc_subset_Icc_right hx.2.le)
    have hf₁_cont : ContinuousAt f₁ x := hf₁_contOn.continuousAt (isOpen_Ioo.mem_nhds hx)
    exact intervalIntegral.integral_hasDerivAt_right hf₁_ax
      (hf₁_contOn.stronglyMeasurableAtFilter isOpen_Ioo x hx) hf₁_cont
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hH₁_cont (Set.uIcc_of_le hab.le ▸ Complex.continuous_ofReal.comp_continuousOn hg_cont)
    (fun x hx ↦ hH₁_deriv x (by rwa [min_eq_left hab.le, max_eq_right hab.le] at hx))
    (fun x hx ↦ (hg_deriv x (by rwa [min_eq_left hab.le, max_eq_right hab.le] at hx)).ofReal_comp)
    hf₁ (intervalIntegrable_ofReal hg'_int)
  have hcongr :
      (∫ x in a..b,
          (((x - a) ^ (-(1 / 2 : ℝ)) * g x : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        ∫ x in a..b, f₁ x * (g x : ℂ) :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp [f₁]; push_cast; ring
  have hH₁a : H₁ a = 0 := by dsimp [H₁]; simp
  have hH₁_bound : ∀ x : ℝ, a < x → ‖H₁ x‖ ≤ 5 / √q := fun x hax ↦
    norm_integral_Icc_rpow_neg_half_mul_cexp_le hax hq
  have hibp' :
      (∫ x in a..b, f₁ x * (g x : ℂ)) =
        H₁ b * (g b : ℂ) - ∫ x in a..b, H₁ x * (g' x : ℂ) := by
    linear_combination hibp - (g a : ℂ) * hH₁a
  rw [hcongr, hibp']
  have h1 : ‖H₁ b * (g b : ℂ)‖ ≤ (5 / √q) * |g b| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hH₁_bound b hab) (abs_nonneg _)
  have h2 : ‖∫ x in a..b, H₁ x * (g' x : ℂ)‖ ≤ (5 / √q) * ∫ x in a..b, |g' x| := by
    have hpt : ∀ x ∈ Ioc a b, ‖H₁ x * (g' x : ℂ)‖ ≤ (5 / √q) * |g' x| := fun x hx ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hH₁_bound x hx.1) (abs_nonneg _)
    calc
      ‖_‖ ≤ ∫ x in a..b, (5 / √q) * |g' x| :=
        intervalIntegral.norm_integral_le_of_norm_le hab.le (Eventually.of_forall hpt)
          (hg'_int.norm.const_mul (5 / √q))
      _ = (5 / √q) * ∫ x in a..b, |g' x| := intervalIntegral.integral_const_mul _ _
  calc
    ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ (5 / √q) * |g b| + (5 / √q) * ∫ x in a..b, |g' x| := add_le_add h1 h2
    _ = (5 / √q) * (|g b| + ∫ x in a..b, |g' x|) := by ring

/-- Weighted right-endpoint inverse-square-root oscillatory integral bound: for `a < b`, `0 < q`,
and `g` continuous on `[a, b]` with derivative `g'` on `(a, b)`,
`‖∫ x in a..b, (b - x)^(-1/2) * g(x) * exp (I * q * x)‖ ≤`
`  (5 / √q) * (|g a| + ∫ x in a..b, |g' x|)`. -/
theorem norm_integral_Icc_sub_rpow_neg_half_mul_weight_le
    {a b q : ℝ} (hab : a < b) (hq : 0 < q) {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' volume a b) :
    ‖∫ x in a..b,
        (((b - x) ^ (-(1 / 2 : ℝ)) * g x : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
      (5 / √q) * (|g a| + ∫ x in a..b, |g' x|) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hrev := norm_integral_Icc_rev_mul_cexp_eq
    (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ)) * g (b - y)) a b hab.le q
  have hcongr :
      (∫ x in a..b,
          (((b - x) ^ (-(1 / 2 : ℝ)) * g x : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        ∫ x in a..b,
          (((fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ)) * g (b - y)) (b - x) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) :=
    intervalIntegral.integral_congr fun x _ ↦ by simp
  have hcongr0 :
      (∫ y in (0 : ℝ)..(b - a),
          (((y ^ (-(1 / 2 : ℝ)) * g (b - y) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))) =
        ∫ y in (0 : ℝ)..(b - a),
          ((((y - 0) ^ (-(1 / 2 : ℝ)) * g (b - y) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)) :=
    intervalIntegral.integral_congr fun y _ ↦ by simp
  rw [hcongr, hrev, hcongr0]
  have hcont_rev : ContinuousOn (fun y : ℝ ↦ g (b - y)) (Icc 0 (b - a)) :=
    hg_cont.comp (continuousOn_const.sub continuousOn_id)
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hderiv_rev : ∀ y ∈ Ioo 0 (b - a), HasDerivAt (fun t : ℝ ↦ g (b - t)) (-g' (b - y)) y := by
    intro y hy
    have h1 : HasDerivAt (fun t : ℝ ↦ b - t) (-1) y := (hasDerivAt_id y).const_sub b
    exact ((hg_deriv (b - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).comp y h1).congr_deriv
      (by ring)
  have hint_rev : IntervalIntegrable (fun y : ℝ ↦ -g' (b - y)) volume 0 (b - a) := by
    have h1 : IntervalIntegrable (fun y : ℝ ↦ g' (b - y)) volume 0 (b - a) := by
      simpa only [sub_self] using (hg'_int.comp_sub_left b).symm
    exact h1.neg
  have hbound := norm_integral_Icc_rpow_neg_half_mul_weight_le hba hq hcont_rev hderiv_rev hint_rev
  have habs_int : ∫ y in (0 : ℝ)..(b - a), |-g' (b - y)| = ∫ x in a..b, |g' x| := by
    simp_rw [abs_neg]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ |g' x|) b (a := 0) (b := b - a)
    simp only [sub_sub_cancel, sub_zero] at hsub
    exact hsub
  rwa [sub_sub_cancel, habs_int] at hbound

private lemma intervalIntegrable_sub_rpow_neg_half (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (b - x) ^ (-(1 / 2 : ℝ))) volume a b := by
  have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume (b - b) (b - a) := by
    simpa [sub_self] using
      intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a) (by norm_num)
  simpa only [sub_sub_cancel, sub_zero] using (h0.comp_sub_left b).symm

private lemma intervalIntegrable_left_weight {a b q : ℝ} (hab : a ≤ b) {g₁ : ℝ → ℝ}
    (hg₁_cont : ContinuousOn g₁ (Icc a b)) :
    IntervalIntegrable
      (fun x : ℝ ↦
        (((x - a) ^ (-(1 / 2 : ℝ)) * g₁ x : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) volume a b := by
  have hr := intervalIntegrable_sub_rpow_mul_cexp (a := a) (c := a) (d := b)
    (α := -(1 / 2 : ℝ)) (q := q) le_rfl hab (by norm_num)
  have hcongr :
      (fun x : ℝ ↦
        (((x - a) ^ (-(1 / 2 : ℝ)) * g₁ x : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦
        (g₁ x : ℂ) *
          ((((x - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) :=
    funext fun x ↦ by push_cast; ring
  rw [hcongr]
  exact hr.continuousOn_mul (Set.uIcc_of_le hab ▸
    Complex.continuous_ofReal.comp_continuousOn hg₁_cont)

private lemma intervalIntegrable_right_weight {a b q : ℝ} (hab : a ≤ b) {g₂ : ℝ → ℝ}
    (hg₂_cont : ContinuousOn g₂ (Icc a b)) :
    IntervalIntegrable
      (fun x : ℝ ↦
        (((b - x) ^ (-(1 / 2 : ℝ)) * g₂ x : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) volume a b := by
  have hr : IntervalIntegrable (fun x : ℝ ↦ (((b - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      volume a b :=
    intervalIntegrable_ofReal (intervalIntegrable_sub_rpow_neg_half a b)
  have hcont2 : ContinuousOn
      (fun x : ℝ ↦ (g₂ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) (uIcc a b) :=
    (Set.uIcc_of_le hab ▸ Complex.continuous_ofReal.comp_continuousOn hg₂_cont).mul
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).continuousOn
  have hcongr :
      (fun x : ℝ ↦
        (((b - x) ^ (-(1 / 2 : ℝ)) * g₂ x : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦
        (((b - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((g₂ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) :=
    funext fun x ↦ by push_cast; ring
  rw [hcongr]
  exact hr.mul_continuousOn hcont2

/-- **Erdélyi iterated integration by parts decay bound**: if `φ` vanishes with its derivatives up
to order `K` at both `a` and `b` (`a < b`), and `iteratedDeriv (K + 1) φ` decomposes on `(a, b)` as
`(x - a)^(-1/2) * g₁ x + (b - x)^(-1/2) * g₂ x` with `W^{1,1}` weights `g₁, g₂` bounded by `M`,
then for all `0 < q`:
`‖∫ x in a..b, φ(x) * exp (I * q * x)‖ ≤ 10 * M * q^(-(K + 3/2))`. -/
theorem norm_integral_Icc_mul_cexp_le_of_iteratedDeriv
    (K : ℕ) {a b : ℝ} (hab : a < b) {M : ℝ} {φ g₁ g₂ g₁' g₂' : ℝ → ℝ}
    (hcont : ∀ j ≤ K, ContinuousOn (iteratedDeriv j φ) (Icc a b))
    (hderiv : ∀ j ≤ K, ∀ x ∈ Ioo a b,
      HasDerivAt (iteratedDeriv j φ) (iteratedDeriv (j + 1) φ x) x)
    (ha : ∀ j ≤ K, iteratedDeriv j φ a = 0)
    (hb : ∀ j ≤ K, iteratedDeriv j φ b = 0)
    (hdecomp : ∀ x ∈ Ioo a b,
      iteratedDeriv (K + 1) φ x =
        (x - a) ^ (-(1 / 2 : ℝ)) * g₁ x + (b - x) ^ (-(1 / 2 : ℝ)) * g₂ x)
    (hg₁_cont : ContinuousOn g₁ (Icc a b))
    (hg₂_cont : ContinuousOn g₂ (Icc a b))
    (hg₁_deriv : ∀ x ∈ Ioo a b, HasDerivAt g₁ (g₁' x) x)
    (hg₂_deriv : ∀ x ∈ Ioo a b, HasDerivAt g₂ (g₂' x) x)
    (hg₁_int : IntervalIntegrable g₁' volume a b)
    (hg₂_int : IntervalIntegrable g₂' volume a b)
    (hM₁ : |g₁ b| + ∫ x in a..b, |g₁' x| ≤ M)
    (hM₂ : |g₂ a| + ∫ x in a..b, |g₂' x| ≤ M)
    {q : ℝ} (hq : 0 < q) :
    ‖∫ x in a..b, (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
      10 * M * q ^ (-((K : ℝ) + 3 / 2)) := by
  have h1_int := intervalIntegrable_left_weight hab.le hg₁_cont (q := q)
  have h2_int := intervalIntegrable_right_weight hab.le hg₂_cont (q := q)
  have hφK1_int : IntervalIntegrable (iteratedDeriv (K + 1) φ) volume a b := by
    have h0a : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 (b - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ (-(1 / 2 : ℝ)) * g₁ x) volume a b := by
      have hsub : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ (-(1 / 2 : ℝ))) volume a b := by
        simpa [sub_self] using h0a.comp_sub_right a
      have hcongr : (fun x : ℝ ↦ (x - a) ^ (-(1 / 2 : ℝ)) * g₁ x) =
          fun x : ℝ ↦ g₁ x * (x - a) ^ (-(1 / 2 : ℝ)) := funext fun x ↦ mul_comm _ _
      rw [hcongr]
      exact hsub.continuousOn_mul (Set.uIcc_of_le hab.le ▸ hg₁_cont)
    have h2 : IntervalIntegrable (fun x : ℝ ↦ (b - x) ^ (-(1 / 2 : ℝ)) * g₂ x) volume a b := by
      have hcongr : (fun x : ℝ ↦ (b - x) ^ (-(1 / 2 : ℝ)) * g₂ x) =
          fun x : ℝ ↦ g₂ x * (b - x) ^ (-(1 / 2 : ℝ)) := funext fun x ↦ mul_comm _ _
      rw [hcongr]
      exact (intervalIntegrable_sub_rpow_neg_half a b).continuousOn_mul
        (Set.uIcc_of_le hab.le ▸ hg₂_cont)
    exact (h1.add h2).congr_ae (ae_eq_restrict_uIoc_of_Ioo hab.le fun x hx ↦ (hdecomp x hx).symm)
  have hibp := norm_integral_Icc_iteratedDeriv_mul_cexp_eq K hab.le hq hcont hderiv ha hb hφK1_int
  have hsplit_int :
      (∫ x in a..b,
          ((iteratedDeriv (K + 1) φ x : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        (∫ x in a..b,
            (((x - a) ^ (-(1 / 2 : ℝ)) * g₁ x : ℝ) : ℂ) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) +
          ∫ x in a..b,
            (((b - x) ^ (-(1 / 2 : ℝ)) * g₂ x : ℝ) : ℂ) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
    rw [← intervalIntegral.integral_add h1_int h2_int]
    refine intervalIntegral.integral_congr_ae (ae_uIoc_of_Ioo hab.le fun x hx ↦ ?_)
    rw [hdecomp x hx]
    push_cast
    ring
  have hb1 :=
    (norm_integral_Icc_rpow_neg_half_mul_weight_le hab hq hg₁_cont hg₁_deriv hg₁_int).trans
      (mul_le_mul_of_nonneg_left hM₁ (by positivity))
  have hb2 :=
    (norm_integral_Icc_sub_rpow_neg_half_mul_weight_le hab hq hg₂_cont hg₂_deriv hg₂_int).trans
      (mul_le_mul_of_nonneg_left hM₂ (by positivity))
  have hK1_le :
      ‖∫ x in a..b,
          ((iteratedDeriv (K + 1) φ x : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
        10 * M * q ^ (-(1 / 2 : ℝ)) := by
    rw [hsplit_int]
    calc
      ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (5 / √q) * M + (5 / √q) * M := add_le_add hb1 hb2
      _ = 10 * M * q ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow]
        ring
  rw [hibp]
  calc
    q ^ (-((K : ℝ) + 1)) *
        ‖∫ x in a..b,
          ((iteratedDeriv (K + 1) φ x : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖
        ≤ q ^ (-((K : ℝ) + 1)) * (10 * M * q ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hK1_le (Real.rpow_nonneg hq.le _)
    _ = 10 * M * (q ^ (-((K : ℝ) + 1)) * q ^ (-(1 / 2 : ℝ))) := by ring
    _ = 10 * M * q ^ (-((K : ℝ) + 3 / 2)) := by
      rw [← Real.rpow_add hq]
      ring_nf

/-- **Erdélyi iterated integration by parts sine corollary**: under the hypotheses of
`Asymptotics.norm_integral_Icc_mul_cexp_le_of_iteratedDeriv`,
`|∫ x in a..b, φ(x) * Real.sin (q * x)| ≤ 10 * M * q^(-(K + 3/2))`. -/
theorem abs_integral_Icc_mul_sin_le_of_iteratedDeriv
    (K : ℕ) {a b : ℝ} (hab : a < b) {M : ℝ} {φ g₁ g₂ g₁' g₂' : ℝ → ℝ}
    (hcont : ∀ j ≤ K, ContinuousOn (iteratedDeriv j φ) (Icc a b))
    (hderiv : ∀ j ≤ K, ∀ x ∈ Ioo a b,
      HasDerivAt (iteratedDeriv j φ) (iteratedDeriv (j + 1) φ x) x)
    (ha : ∀ j ≤ K, iteratedDeriv j φ a = 0)
    (hb : ∀ j ≤ K, iteratedDeriv j φ b = 0)
    (hdecomp : ∀ x ∈ Ioo a b,
      iteratedDeriv (K + 1) φ x =
        (x - a) ^ (-(1 / 2 : ℝ)) * g₁ x + (b - x) ^ (-(1 / 2 : ℝ)) * g₂ x)
    (hg₁_cont : ContinuousOn g₁ (Icc a b))
    (hg₂_cont : ContinuousOn g₂ (Icc a b))
    (hg₁_deriv : ∀ x ∈ Ioo a b, HasDerivAt g₁ (g₁' x) x)
    (hg₂_deriv : ∀ x ∈ Ioo a b, HasDerivAt g₂ (g₂' x) x)
    (hg₁_int : IntervalIntegrable g₁' volume a b)
    (hg₂_int : IntervalIntegrable g₂' volume a b)
    (hM₁ : |g₁ b| + ∫ x in a..b, |g₁' x| ≤ M)
    (hM₂ : |g₂ a| + ∫ x in a..b, |g₂' x| ≤ M)
    {q : ℝ} (hq : 0 < q) :
    |∫ x in a..b, φ x * Real.sin (q * x)| ≤ 10 * M * q ^ (-((K : ℝ) + 3 / 2)) := by
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) volume a b := by
    have hc : ContinuousOn
        (fun x : ℝ ↦ (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) (Icc a b) :=
      (Complex.continuous_ofReal.comp_continuousOn (hcont 0 (Nat.zero_le K))).mul
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).continuousOn
    exact hc.intervalIntegrable_of_Icc hab.le
  have him :
      (∫ x in a..b, φ x * Real.sin (q * x)) =
        (∫ x in a..b, (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).im := by
    have hpt : ∀ x : ℝ,
        φ x * Real.sin (q * x) =
          ((φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).im := fun x ↦ by
      rw [show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    simp_rw [hpt]
    exact Complex.imCLM.intervalIntegral_comp_comm hint
  rw [him]
  exact (Complex.abs_im_le_norm _).trans
    (norm_integral_Icc_mul_cexp_le_of_iteratedDeriv K hab hcont hderiv ha hb hdecomp
      hg₁_cont hg₂_cont hg₁_deriv hg₂_deriv hg₁_int hg₂_int hM₁ hM₂ hq)

/-- **Erdélyi iterated integration by parts cosine corollary**: under the hypotheses of
`Asymptotics.norm_integral_Icc_mul_cexp_le_of_iteratedDeriv`,
`|∫ x in a..b, φ(x) * Real.cos (q * x)| ≤ 10 * M * q^(-(K + 3/2))`. -/
theorem abs_integral_Icc_mul_cos_le_of_iteratedDeriv
    (K : ℕ) {a b : ℝ} (hab : a < b) {M : ℝ} {φ g₁ g₂ g₁' g₂' : ℝ → ℝ}
    (hcont : ∀ j ≤ K, ContinuousOn (iteratedDeriv j φ) (Icc a b))
    (hderiv : ∀ j ≤ K, ∀ x ∈ Ioo a b,
      HasDerivAt (iteratedDeriv j φ) (iteratedDeriv (j + 1) φ x) x)
    (ha : ∀ j ≤ K, iteratedDeriv j φ a = 0)
    (hb : ∀ j ≤ K, iteratedDeriv j φ b = 0)
    (hdecomp : ∀ x ∈ Ioo a b,
      iteratedDeriv (K + 1) φ x =
        (x - a) ^ (-(1 / 2 : ℝ)) * g₁ x + (b - x) ^ (-(1 / 2 : ℝ)) * g₂ x)
    (hg₁_cont : ContinuousOn g₁ (Icc a b))
    (hg₂_cont : ContinuousOn g₂ (Icc a b))
    (hg₁_deriv : ∀ x ∈ Ioo a b, HasDerivAt g₁ (g₁' x) x)
    (hg₂_deriv : ∀ x ∈ Ioo a b, HasDerivAt g₂ (g₂' x) x)
    (hg₁_int : IntervalIntegrable g₁' volume a b)
    (hg₂_int : IntervalIntegrable g₂' volume a b)
    (hM₁ : |g₁ b| + ∫ x in a..b, |g₁' x| ≤ M)
    (hM₂ : |g₂ a| + ∫ x in a..b, |g₂' x| ≤ M)
    {q : ℝ} (hq : 0 < q) :
    |∫ x in a..b, φ x * Real.cos (q * x)| ≤ 10 * M * q ^ (-((K : ℝ) + 3 / 2)) := by
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) volume a b := by
    have hc : ContinuousOn
        (fun x : ℝ ↦ (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) (Icc a b) :=
      (Complex.continuous_ofReal.comp_continuousOn (hcont 0 (Nat.zero_le K))).mul
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).continuousOn
    exact hc.intervalIntegrable_of_Icc hab.le
  have hre :
      (∫ x in a..b, φ x * Real.cos (q * x)) =
        (∫ x in a..b, (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).re := by
    have hpt : ∀ x : ℝ,
        φ x * Real.cos (q * x) =
          ((φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).re := fun x ↦ by
      rw [show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    simp_rw [hpt]
    exact Complex.reCLM.intervalIntegral_comp_comm hint
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans
    (norm_integral_Icc_mul_cexp_le_of_iteratedDeriv K hab hcont hderiv ha hb hdecomp
      hg₁_cont hg₂_cont hg₁_deriv hg₂_deriv hg₁_int hg₂_int hM₁ hM₂ hq)

/-- **Partition corollary for oscillatory sine integrals**: if `D : Fin (N + 1) → ℝ` is strictly
increasing and on each subinterval `[D k.castSucc, D k.succ]` the amplitude `φ` satisfies the
hypotheses of `Asymptotics.abs_integral_Icc_mul_sin_le_of_iteratedDeriv` with constant `M`, then
`|∫ x in D 0..D ⟨N, Nat.lt_succ_self N⟩, φ(x) * Real.sin (q * x)| ≤`
`  10 * (N : ℝ) * M * q^(-(K + 3/2))`. -/
theorem abs_integral_partition_mul_sin_le
    (N : ℕ) (D : Fin (N + 1) → ℝ) (hD : StrictMono D) (K : ℕ) (M : ℝ)
    (φ : ℝ → ℝ) (g₁ g₂ g₁' g₂' : Fin N → ℝ → ℝ)
    (hcont : ∀ k : Fin N, ∀ j ≤ K,
      ContinuousOn (iteratedDeriv j φ) (Icc (D k.castSucc) (D k.succ)))
    (hderiv : ∀ k : Fin N, ∀ j ≤ K, ∀ x ∈ Ioo (D k.castSucc) (D k.succ),
      HasDerivAt (iteratedDeriv j φ) (iteratedDeriv (j + 1) φ x) x)
    (ha : ∀ k : Fin N, ∀ j ≤ K, iteratedDeriv j φ (D k.castSucc) = 0)
    (hb : ∀ k : Fin N, ∀ j ≤ K, iteratedDeriv j φ (D k.succ) = 0)
    (hdecomp : ∀ k : Fin N, ∀ x ∈ Ioo (D k.castSucc) (D k.succ),
      iteratedDeriv (K + 1) φ x =
        (x - D k.castSucc) ^ (-(1 / 2 : ℝ)) * g₁ k x +
          (D k.succ - x) ^ (-(1 / 2 : ℝ)) * g₂ k x)
    (hg₁_cont : ∀ k : Fin N, ContinuousOn (g₁ k) (Icc (D k.castSucc) (D k.succ)))
    (hg₂_cont : ∀ k : Fin N, ContinuousOn (g₂ k) (Icc (D k.castSucc) (D k.succ)))
    (hg₁_deriv : ∀ k : Fin N, ∀ x ∈ Ioo (D k.castSucc) (D k.succ),
      HasDerivAt (g₁ k) (g₁' k x) x)
    (hg₂_deriv : ∀ k : Fin N, ∀ x ∈ Ioo (D k.castSucc) (D k.succ),
      HasDerivAt (g₂ k) (g₂' k x) x)
    (hg₁_int : ∀ k : Fin N, IntervalIntegrable (g₁' k) volume (D k.castSucc) (D k.succ))
    (hg₂_int : ∀ k : Fin N, IntervalIntegrable (g₂' k) volume (D k.castSucc) (D k.succ))
    (hM₁ : ∀ k : Fin N, |g₁ k (D k.succ)| + ∫ x in D k.castSucc..D k.succ, |g₁' k x| ≤ M)
    (hM₂ : ∀ k : Fin N, |g₂ k (D k.castSucc)| + ∫ x in D k.castSucc..D k.succ, |g₂' k x| ≤ M)
    {q : ℝ} (hq : 0 < q) :
    |∫ x in D 0..D ⟨N, Nat.lt_succ_self N⟩, φ x * Real.sin (q * x)| ≤
      10 * (N : ℝ) * M * q ^ (-((K : ℝ) + 3 / 2)) := by
  revert D hD φ g₁ g₂ g₁' g₂' hcont hderiv ha hb hdecomp hg₁_cont hg₂_cont hg₁_deriv hg₂_deriv
    hg₁_int hg₂_int hM₁ hM₂
  induction N with
  | zero =>
    intro D hD φ g₁ g₂ g₁' g₂' hcont hderiv ha hb hdecomp hg₁_cont hg₂_cont hg₁_deriv hg₂_deriv
      hg₁_int hg₂_int hM₁ hM₂
    simp
  | succ N ih =>
    intro D hD φ g₁ g₂ g₁' g₂' hcont hderiv ha hb hdecomp hg₁_cont hg₂_cont hg₁_deriv hg₂_deriv
      hg₁_int hg₂_int hM₁ hM₂
    let D' : Fin (N + 1) → ℝ := fun i ↦ D i.castSucc
    have hD' : StrictMono D' := fun _ _ hij ↦ hD hij
    have hcont_all : ∀ m : ℕ, (hm : m ≤ N + 1) →
        ContinuousOn φ (Icc (D 0) (D ⟨m, Nat.lt_succ_of_le hm⟩)) := by
      intro m
      induction m with
      | zero =>
        intro _
        change ContinuousOn φ (Icc (D 0) (D 0))
        rw [Set.Icc_self]
        exact continuousOn_singleton φ (D 0)
      | succ m ihm =>
        intro hm
        have hm' : m ≤ N + 1 := Nat.le_of_succ_le hm
        have h1 := ihm hm'
        let k : Fin (N + 1) := ⟨m, hm⟩
        have h2 : ContinuousOn φ (Icc (D k.castSucc) (D k.succ)) := by
          simpa using hcont k 0 (Nat.zero_le K)
        have hle1 : D 0 ≤ D k.castSucc := hD.monotone (Fin.zero_le _)
        have hle2 : D k.castSucc ≤ D k.succ := (hD (Fin.castSucc_lt_succ (i := k))).le
        have hunion :
            Icc (D 0) (D ⟨m + 1, Nat.lt_succ_of_le hm⟩) =
              Icc (D 0) (D ⟨m, Nat.lt_succ_of_le hm'⟩) ∪ Icc (D k.castSucc) (D k.succ) := by
          change Icc (D 0) (D k.succ) = Icc (D 0) (D k.castSucc) ∪ Icc (D k.castSucc) (D k.succ)
          exact (Icc_union_Icc_eq_Icc hle1 hle2).symm
        rw [hunion]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    let kLast : Fin (N + 1) := Fin.last N
    have hint_left : IntervalIntegrable (fun x : ℝ ↦ φ x * Real.sin (q * x))
        volume (D' 0) (D' ⟨N, Nat.lt_succ_self N⟩) := by
      have hc : ContinuousOn (fun x : ℝ ↦ φ x * Real.sin (q * x))
          (Icc (D 0) (D ⟨N, Nat.lt_succ_of_le (Nat.le_succ N)⟩)) :=
        (hcont_all N (Nat.le_succ N)).mul
          (by fun_prop : Continuous fun x : ℝ ↦ Real.sin (q * x)).continuousOn
      exact hc.intervalIntegrable_of_Icc (hD.monotone (Fin.zero_le _))
    have hint_right : IntervalIntegrable (fun x : ℝ ↦ φ x * Real.sin (q * x))
        volume (D kLast.castSucc) (D kLast.succ) := by
      have hφ_k : ContinuousOn φ (Icc (D kLast.castSucc) (D kLast.succ)) := by
        simpa using hcont kLast 0 (Nat.zero_le K)
      have hc : ContinuousOn (fun x : ℝ ↦ φ x * Real.sin (q * x))
          (Icc (D kLast.castSucc) (D kLast.succ)) :=
        hφ_k.mul (by fun_prop : Continuous fun x : ℝ ↦ Real.sin (q * x)).continuousOn
      exact hc.intervalIntegrable_of_Icc (hD (Fin.castSucc_lt_succ (i := kLast))).le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
    have hleft_le := ih D' hD' φ
      (fun k ↦ g₁ k.castSucc) (fun k ↦ g₂ k.castSucc)
      (fun k ↦ g₁' k.castSucc) (fun k ↦ g₂' k.castSucc)
      (fun k ↦ hcont k.castSucc) (fun k ↦ hderiv k.castSucc)
      (fun k ↦ ha k.castSucc) (fun k ↦ hb k.castSucc)
      (fun k ↦ hdecomp k.castSucc)
      (fun k ↦ hg₁_cont k.castSucc) (fun k ↦ hg₂_cont k.castSucc)
      (fun k ↦ hg₁_deriv k.castSucc) (fun k ↦ hg₂_deriv k.castSucc)
      (fun k ↦ hg₁_int k.castSucc) (fun k ↦ hg₂_int k.castSucc)
      (fun k ↦ hM₁ k.castSucc) (fun k ↦ hM₂ k.castSucc)
    have hright_le := abs_integral_Icc_mul_sin_le_of_iteratedDeriv K
      (hD (Fin.castSucc_lt_succ (i := kLast)))
      (hcont kLast) (hderiv kLast) (ha kLast) (hb kLast) (hdecomp kLast)
      (hg₁_cont kLast) (hg₂_cont kLast) (hg₁_deriv kLast) (hg₂_deriv kLast)
      (hg₁_int kLast) (hg₂_int kLast) (hM₁ kLast) (hM₂ kLast) hq
    have hsplit' :
        (∫ x in D 0..D ⟨N + 1, Nat.lt_succ_self (N + 1)⟩, φ x * Real.sin (q * x)) =
          (∫ x in D' 0..D' ⟨N, Nat.lt_succ_self N⟩, φ x * Real.sin (q * x)) +
            ∫ x in D kLast.castSucc..D kLast.succ, φ x * Real.sin (q * x) :=
      hsplit.symm
    rw [hsplit']
    calc
      |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ 10 * (N : ℝ) * M * q ^ (-((K : ℝ) + 3 / 2)) +
            10 * M * q ^ (-((K : ℝ) + 3 / 2)) := add_le_add hleft_le hright_le
      _ = 10 * ((N + 1 : ℕ) : ℝ) * M * q ^ (-((K : ℝ) + 3 / 2)) := by
        push_cast
        ring

private lemma norm_integral_sub_rpow_neg_three_halves_le {a d e : ℝ}
    (ha : a < d) (hd : d ≤ e) :
    ∫ x in d..e, (x - a) ^ (-(3 / 2 : ℝ)) ≤ 2 * (d - a) ^ (-(1 / 2 : ℝ)) := by
  have hda : 0 < d - a := sub_pos.mpr ha
  have hea : 0 < e - a := lt_of_lt_of_le hda (sub_le_sub_right hd a)
  have h0 : ∫ t in (d - a)..(e - a), t ^ (-(3 / 2 : ℝ)) =
      2 * (d - a) ^ (-(1 / 2 : ℝ)) - 2 * (e - a) ^ (-(1 / 2 : ℝ)) := by
    have h := integral_rpow (a := d - a) (b := e - a) (r := -(3 / 2 : ℝ))
      (Or.inr ⟨by norm_num, fun hmem ↦ by
        rw [Set.uIcc_of_le (sub_le_sub_right hd a)] at hmem
        linarith [hmem.1]⟩)
    rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num] at h
    rw [h]
    ring
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) a (a := d) (b := e)
  rw [hcomp, h0]
  linarith [Real.rpow_nonneg hea.le (-(1 / 2 : ℝ))]

/-- **Second-derivative variant of Erdélyi iterated integration by parts**: if `φ` vanishes with
its derivatives up to order `K` at both `a` and `b` (`a < b`), `iteratedDeriv (K + 1) φ` is
differentiable on `(a, b)` with
`‖iteratedDeriv (K + 1) φ x‖ ≤ M * ((x - a)^(-1/2) + (b - x)^(-1/2))` and
`‖iteratedDeriv (K + 2) φ x‖ ≤ M * ((x - a)^(-3/2) + (b - x)^(-3/2))` for `x ∈ (a, b)` (`0 ≤ M`),
then for all `0 < q`: `‖∫ x in a..b, φ(x) * exp (I * q * x)‖ ≤ 16 * M * q^(-(K + 3/2))`. -/
theorem norm_integral_Icc_mul_cexp_le_of_iteratedDeriv_deriv2
    (K : ℕ) {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M) {φ : ℝ → ℝ}
    (hcont : ∀ j ≤ K, ContinuousOn (iteratedDeriv j φ) (Icc a b))
    (hderiv : ∀ j ≤ K, ∀ x ∈ Ioo a b,
      HasDerivAt (iteratedDeriv j φ) (iteratedDeriv (j + 1) φ x) x)
    (ha : ∀ j ≤ K, iteratedDeriv j φ a = 0)
    (hb : ∀ j ≤ K, iteratedDeriv j φ b = 0)
    (hderiv_K1 : ∀ x ∈ Ioo a b,
      HasDerivAt (iteratedDeriv (K + 1) φ) (iteratedDeriv (K + 2) φ x) x)
    (hbound1 : ∀ x ∈ Ioo a b,
      ‖iteratedDeriv (K + 1) φ x‖ ≤
        M * ((x - a) ^ (-(1 / 2 : ℝ)) + (b - x) ^ (-(1 / 2 : ℝ))))
    (hbound2 : ∀ x ∈ Ioo a b,
      ‖iteratedDeriv (K + 2) φ x‖ ≤
        M * ((x - a) ^ (-(3 / 2 : ℝ)) + (b - x) ^ (-(3 / 2 : ℝ))))
    {q : ℝ} (hq : 0 < q) :
    ‖∫ x in a..b, (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
      16 * M * q ^ (-((K : ℝ) + 3 / 2)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h0a : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_left_rpow : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ (-(1 / 2 : ℝ))) volume a b := by
    simpa [sub_self] using h0a.comp_sub_right a
  have hint_right_rpow : IntervalIntegrable (fun x : ℝ ↦ (b - x) ^ (-(1 / 2 : ℝ))) volume a b :=
    intervalIntegrable_sub_rpow_neg_half a b
  have hdom_int : IntervalIntegrable
      (fun x : ℝ ↦ M * ((x - a) ^ (-(1 / 2 : ℝ)) + (b - x) ^ (-(1 / 2 : ℝ)))) volume a b :=
    (hint_left_rpow.add hint_right_rpow).const_mul M
  have hcont_K1_Ioo : ContinuousOn (iteratedDeriv (K + 1) φ) (Ioo a b) := fun x hx ↦
    (hderiv_K1 x hx).continuousAt.continuousWithinAt
  have hmeas_K1 : AEStronglyMeasurable (iteratedDeriv (K + 1) φ) (volume.restrict (Ioc a b)) := by
    have hmeas_Ioo : AEStronglyMeasurable (iteratedDeriv (K + 1) φ) (volume.restrict (Ioo a b)) :=
      hcont_K1_Ioo.aestronglyMeasurable measurableSet_Ioo
    have hrestrict : volume.restrict (Ioc a b) = volume.restrict (Ioo a b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rwa [hrestrict]
  have hφK1_int : IntervalIntegrable (iteratedDeriv (K + 1) φ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hdom_int.1.mono' hmeas_K1
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_Ioc_of_Ioo hbound1))
  have hibp_main := norm_integral_Icc_iteratedDeriv_mul_cexp_eq K hab.le hq hcont hderiv ha hb
    hφK1_int
  let F : ℝ → ℂ := fun x ↦
    ((iteratedDeriv (K + 1) φ x : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))
  have hF_int : IntervalIntegrable F volume a b :=
    (intervalIntegrable_ofReal hφK1_int).mul_continuousOn
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).continuousOn
  let δ : ℝ := min (1 / q) ((b - a) / 2)
  have hδ_pos : 0 < δ := lt_min (one_div_pos.mpr hq) (by linarith)
  have hδ_le_q : δ ≤ 1 / q := min_le_left _ _
  have hδ_le_half : δ ≤ (b - a) / 2 := min_le_right _ _
  have had : a ≤ a + δ := by linarith
  have hdb : a + δ ≤ b - δ := by linarith
  have hbb : b - δ ≤ b := by linarith
  have hF_ad : IntervalIntegrable F volume a (a + δ) :=
    hF_int.mono_set (Set.uIcc_of_le had ▸ Set.uIcc_of_le hab.le ▸
      Icc_subset_Icc le_rfl (by linarith))
  have hF_db : IntervalIntegrable F volume (a + δ) (b - δ) :=
    hF_int.mono_set (Set.uIcc_of_le hdb ▸ Set.uIcc_of_le hab.le ▸
      Icc_subset_Icc (by linarith) (by linarith))
  have hF_bb : IntervalIntegrable F volume (b - δ) b :=
    hF_int.mono_set (Set.uIcc_of_le hbb ▸ Set.uIcc_of_le hab.le ▸
      Icc_subset_Icc (by linarith) le_rfl)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hF_ad (hF_db.trans hF_bb)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hF_db hF_bb
  have hF_norm_le : ∀ x : ℝ, x ∈ Ioo a b →
      ‖F x‖ ≤ M * ((x - a) ^ (-(1 / 2 : ℝ)) + (b - x) ^ (-(1 / 2 : ℝ))) := by
    intro x hx
    dsimp [F]
    rw [norm_mul, Complex.norm_real,
      show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hbound1 x hx
  have h_left_cap : ‖∫ x in a..(a + δ), F x‖ ≤ 4 * M * q ^ (-(1 / 2 : ℝ)) := by
    have hpt : ∀ x ∈ Ioo a (a + δ), ‖F x‖ ≤ 2 * M * (x - a) ^ (-(1 / 2 : ℝ)) := by
      intro x hx
      have hx_Ioo : x ∈ Ioo a b := ⟨hx.1, by linarith [hx.2]⟩
      have hxa : 0 < x - a := sub_pos.mpr hx.1
      have hbx : x - a ≤ b - x := by linarith [hx.2]
      have hrpow : (b - x) ^ (-(1 / 2 : ℝ)) ≤ (x - a) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hxa hbx (by norm_num)
      calc
        ‖F x‖ ≤ M * ((x - a) ^ (-(1 / 2 : ℝ)) + (b - x) ^ (-(1 / 2 : ℝ))) := hF_norm_le x hx_Ioo
        _ ≤ M * ((x - a) ^ (-(1 / 2 : ℝ)) + (x - a) ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = 2 * M * (x - a) ^ (-(1 / 2 : ℝ)) := by ring
    have hint_cap : IntervalIntegrable (fun x : ℝ ↦ 2 * M * (x - a) ^ (-(1 / 2 : ℝ)))
        volume a (a + δ) := by
      have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 δ :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      rw [add_comm a δ]
      simpa only [zero_add] using (h0.comp_sub_right a).const_mul (2 * M)
    have heval : ∫ x in a..(a + δ), 2 * M * (x - a) ^ (-(1 / 2 : ℝ)) =
        4 * M * δ ^ (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const_mul]
      have h0 : ∫ t in (0 : ℝ)..δ, t ^ (-(1 / 2 : ℝ)) = 2 * δ ^ (1 / 2 : ℝ) := by
        have h := integral_rpow (a := 0) (b := δ) (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
        rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero] at h
        rw [h]
        ring
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) a (a := a) (b := a + δ)
      simp only [sub_self, add_sub_cancel_left] at hcomp
      rw [hcomp, h0]
      ring
    have hδ_pow : δ ^ (1 / 2 : ℝ) ≤ q ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hq.le, ← Real.inv_rpow hq.le, ← one_div]
      exact Real.rpow_le_rpow hδ_pos.le hδ_le_q (by norm_num)
    calc
      ‖∫ x in a..(a + δ), F x‖
          ≤ ∫ x in a..(a + δ), 2 * M * (x - a) ^ (-(1 / 2 : ℝ)) :=
        intervalIntegral.norm_integral_le_of_norm_le had (ae_Ioc_of_Ioo hpt) hint_cap
      _ = 4 * M * δ ^ (1 / 2 : ℝ) := heval
      _ ≤ 4 * M * q ^ (-(1 / 2 : ℝ)) := by gcongr
  have h_right_cap : ‖∫ x in (b - δ)..b, F x‖ ≤ 4 * M * q ^ (-(1 / 2 : ℝ)) := by
    have hpt : ∀ x ∈ Ioo (b - δ) b, ‖F x‖ ≤ 2 * M * (b - x) ^ (-(1 / 2 : ℝ)) := by
      intro x hx
      have hx_Ioo : x ∈ Ioo a b := ⟨by linarith [hx.1], hx.2⟩
      have hbx : 0 < b - x := sub_pos.mpr hx.2
      have hxa : b - x ≤ x - a := by linarith [hx.1]
      have hrpow : (x - a) ^ (-(1 / 2 : ℝ)) ≤ (b - x) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hbx hxa (by norm_num)
      calc
        ‖F x‖ ≤ M * ((x - a) ^ (-(1 / 2 : ℝ)) + (b - x) ^ (-(1 / 2 : ℝ))) := hF_norm_le x hx_Ioo
        _ ≤ M * ((b - x) ^ (-(1 / 2 : ℝ)) + (b - x) ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = 2 * M * (b - x) ^ (-(1 / 2 : ℝ)) := by ring
    have hint_cap : IntervalIntegrable (fun x : ℝ ↦ 2 * M * (b - x) ^ (-(1 / 2 : ℝ)))
        volume (b - δ) b :=
      (intervalIntegrable_sub_rpow_neg_half (b - δ) b).const_mul (2 * M)
    have heval : ∫ x in (b - δ)..b, 2 * M * (b - x) ^ (-(1 / 2 : ℝ)) =
        4 * M * δ ^ (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const_mul]
      have h0 : ∫ t in (0 : ℝ)..δ, t ^ (-(1 / 2 : ℝ)) = 2 * δ ^ (1 / 2 : ℝ) := by
        have h := integral_rpow (a := 0) (b := δ) (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
        rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero] at h
        rw [h]
        ring
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) b (a := b - δ) (b := b)
      simp only [sub_self, sub_sub_cancel] at hcomp
      rw [hcomp, h0]
      ring
    have hδ_pow : δ ^ (1 / 2 : ℝ) ≤ q ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hq.le, ← Real.inv_rpow hq.le, ← one_div]
      exact Real.rpow_le_rpow hδ_pos.le hδ_le_q (by norm_num)
    calc
      ‖∫ x in (b - δ)..b, F x‖
          ≤ ∫ x in (b - δ)..b, 2 * M * (b - x) ^ (-(1 / 2 : ℝ)) :=
        intervalIntegral.norm_integral_le_of_norm_le hbb (ae_Ioc_of_Ioo hpt) hint_cap
      _ = 4 * M * δ ^ (1 / 2 : ℝ) := heval
      _ ≤ 4 * M * q ^ (-(1 / 2 : ℝ)) := by gcongr
  have h_mid : ‖∫ x in (a + δ)..(b - δ), F x‖ ≤ 8 * M * q ^ (-(1 / 2 : ℝ)) := by
    rcases le_or_gt ((b - a) / 2) (1 / q) with hq_small | hq_large
    · have hδ_eq : δ = (b - a) / 2 := min_eq_right hq_small
      have heq_end : a + δ = b - δ := by linarith
      rw [heq_end, intervalIntegral.integral_same, norm_zero]
      positivity
    · have hδ_eq : δ = 1 / q := min_eq_left hq_large.le
      have hIcc_sub : Icc (a + δ) (b - δ) ⊆ Ioo a b := fun x hx ↦
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hu_cont : ContinuousOn (fun x : ℝ ↦ ((iteratedDeriv (K + 1) φ x : ℝ) : ℂ))
          (uIcc (a + δ) (b - δ)) :=
        Set.uIcc_of_le hdb ▸ Complex.continuous_ofReal.comp_continuousOn
          (hcont_K1_Ioo.mono hIcc_sub)
      have hv_cont : ContinuousOn
          (fun t : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ)))
          (uIcc (a + δ) (b - δ)) :=
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ))).continuousOn
      have hdom2_cont : ContinuousOn
          (fun x : ℝ ↦ (M * q⁻¹) * ((x - a) ^ (-(3 / 2 : ℝ)) + (b - x) ^ (-(3 / 2 : ℝ))))
          (Icc (a + δ) (b - δ)) := by
        refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
        · exact (continuousOn_id.sub continuousOn_const).rpow_const
            fun x hx ↦ Or.inl (by dsimp; linarith [hx.1])
        · exact (continuousOn_const.sub continuousOn_id).rpow_const
            fun x hx ↦ Or.inl (by dsimp; linarith [hx.2])
      have hu'_int : IntervalIntegrable
          (fun x : ℝ ↦ ((iteratedDeriv (K + 2) φ x : ℝ) : ℂ)) volume (a + δ) (b - δ) := by
        have hdom2 : IntervalIntegrable
            (fun x : ℝ ↦ M * ((x - a) ^ (-(3 / 2 : ℝ)) + (b - x) ^ (-(3 / 2 : ℝ))))
            volume (a + δ) (b - δ) := by
          have hc : ContinuousOn
              (fun x : ℝ ↦ M * ((x - a) ^ (-(3 / 2 : ℝ)) + (b - x) ^ (-(3 / 2 : ℝ))))
              (Icc (a + δ) (b - δ)) := by
            refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
            · exact (continuousOn_id.sub continuousOn_const).rpow_const
                fun x hx ↦ Or.inl (by dsimp; linarith [hx.1])
            · exact (continuousOn_const.sub continuousOn_id).rpow_const
                fun x hx ↦ Or.inl (by dsimp; linarith [hx.2])
          exact hc.intervalIntegrable_of_Icc hdb
        have hmeas2 : AEStronglyMeasurable (iteratedDeriv (K + 2) φ)
            (volume.restrict (Ioc (a + δ) (b - δ))) := by
          have hderiv_eq : EqOn (iteratedDeriv (K + 2) φ) (deriv (iteratedDeriv (K + 1) φ))
              (Ioo a b) := fun x hx ↦ by
            rw [iteratedDeriv_succ, (hderiv_K1 x hx).deriv]
          have hmeas_deriv : AEStronglyMeasurable (deriv (iteratedDeriv (K + 1) φ)) volume :=
            aestronglyMeasurable_deriv _ _
          refine hmeas_deriv.restrict.congr ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
          exact (hderiv_eq (hIcc_sub ⟨hx.1.le, hx.2⟩)).symm
        have hK2_real : IntervalIntegrable (iteratedDeriv (K + 2) φ) volume (a + δ) (b - δ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hdb]
          refine hdom2.1.mono' hmeas2 ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
          exact hbound2 x (hIcc_sub ⟨hx.1.le, hx.2⟩)
        exact intervalIntegrable_ofReal hK2_real
      have hv'_int : IntervalIntegrable
          (fun x : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) volume (a + δ) (b - δ) :=
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).intervalIntegrable (a + δ) (b - δ)
      have hibp_mid := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hu_cont hv_cont
        (fun x hx ↦ (hderiv_K1 x (hIcc_sub ⟨by linarith [min_eq_left hdb ▸ hx.1],
          by linarith [max_eq_right hdb ▸ hx.2]⟩)).ofReal_comp)
        (fun x _ ↦ hasDerivAt_cexp_div_I_mul q x hq.ne')
        hu'_int hv'_int
      have hδ_pow_neg : δ ^ (-(1 / 2 : ℝ)) = q ^ (1 / 2 : ℝ) := by
        rw [hδ_eq, one_div, ← Real.rpow_neg_one q, ← Real.rpow_mul hq.le]
        ring_nf
      have hpt_bdry : ∀ x ∈ Icc (a + δ) (b - δ),
          ‖((iteratedDeriv (K + 1) φ x : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) / (Complex.I * (q : ℂ)))‖ ≤
            2 * M * q ^ (-(1 / 2 : ℝ)) := by
        intro x hx
        have hxa : δ ≤ x - a := by linarith [hx.1]
        have hbx : δ ≤ b - x := by linarith [hx.2]
        have hr1 : (x - a) ^ (-(1 / 2 : ℝ)) ≤ q ^ (1 / 2 : ℝ) := by
          rw [← hδ_pow_neg]
          exact Real.rpow_le_rpow_of_nonpos hδ_pos hxa (by norm_num)
        have hr2 : (b - x) ^ (-(1 / 2 : ℝ)) ≤ q ^ (1 / 2 : ℝ) := by
          rw [← hδ_pow_neg]
          exact Real.rpow_le_rpow_of_nonpos hδ_pos hbx (by norm_num)
        rw [norm_mul, Complex.norm_real, norm_cexp_div_I_mul q x hq]
        calc
          ‖iteratedDeriv (K + 1) φ x‖ * q⁻¹
              ≤ M * ((x - a) ^ (-(1 / 2 : ℝ)) + (b - x) ^ (-(1 / 2 : ℝ))) * q⁻¹ :=
            mul_le_mul_of_nonneg_right (hbound1 x (hIcc_sub hx)) (inv_nonneg.mpr hq.le)
          _ ≤ M * (q ^ (1 / 2 : ℝ) + q ^ (1 / 2 : ℝ)) * q⁻¹ := by gcongr
          _ = 2 * M * (q ^ (1 / 2 : ℝ) * q⁻¹) := by ring
          _ = 2 * M * q ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_neg_one q, ← Real.rpow_add hq]
            ring_nf
      have h_tail_mid :
          ‖∫ x in (a + δ)..(b - δ),
              ((iteratedDeriv (K + 2) φ x : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) / (Complex.I * (q : ℂ)))‖ ≤
            4 * M * q ^ (-(1 / 2 : ℝ)) := by
        have hpt2 : ∀ x ∈ Ioc (a + δ) (b - δ),
            ‖((iteratedDeriv (K + 2) φ x : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) / (Complex.I * (q : ℂ)))‖ ≤
              (M * q⁻¹) * ((x - a) ^ (-(3 / 2 : ℝ)) + (b - x) ^ (-(3 / 2 : ℝ))) := by
          intro x hx
          rw [norm_mul, Complex.norm_real, norm_cexp_div_I_mul q x hq]
          calc
            ‖iteratedDeriv (K + 2) φ x‖ * q⁻¹
                ≤ M * ((x - a) ^ (-(3 / 2 : ℝ)) + (b - x) ^ (-(3 / 2 : ℝ))) * q⁻¹ :=
              mul_le_mul_of_nonneg_right (hbound2 x (hIcc_sub ⟨hx.1.le, hx.2⟩))
                (inv_nonneg.mpr hq.le)
            _ = (M * q⁻¹) * ((x - a) ^ (-(3 / 2 : ℝ)) + (b - x) ^ (-(3 / 2 : ℝ))) := by ring
        have h_int_x : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ (-(3 / 2 : ℝ)))
            volume (a + δ) (b - δ) := by
          have hc : ContinuousOn (fun x : ℝ ↦ (x - a) ^ (-(3 / 2 : ℝ))) (Icc (a + δ) (b - δ)) :=
            (continuousOn_id.sub continuousOn_const).rpow_const
              fun x hx ↦ Or.inl (by dsimp; linarith [hx.1])
          exact hc.intervalIntegrable_of_Icc hdb
        have h_int_bx : IntervalIntegrable (fun x : ℝ ↦ (b - x) ^ (-(3 / 2 : ℝ)))
            volume (a + δ) (b - δ) := by
          have hc : ContinuousOn (fun x : ℝ ↦ (b - x) ^ (-(3 / 2 : ℝ))) (Icc (a + δ) (b - δ)) :=
            (continuousOn_const.sub continuousOn_id).rpow_const
              fun x hx ↦ Or.inl (by dsimp; linarith [hx.2])
          exact hc.intervalIntegrable_of_Icc hdb
        have hle_x : ∫ x in (a + δ)..(b - δ), (x - a) ^ (-(3 / 2 : ℝ)) ≤
            2 * q ^ (1 / 2 : ℝ) := by
          calc
            ∫ x in (a + δ)..(b - δ), (x - a) ^ (-(3 / 2 : ℝ))
                ≤ 2 * ((a + δ) - a) ^ (-(1 / 2 : ℝ)) :=
              norm_integral_sub_rpow_neg_three_halves_le (by linarith) hdb
            _ = 2 * q ^ (1 / 2 : ℝ) := by rw [add_sub_cancel_left, hδ_pow_neg]
        have hle_bx : ∫ x in (a + δ)..(b - δ), (b - x) ^ (-(3 / 2 : ℝ)) ≤
            2 * q ^ (1 / 2 : ℝ) := by
          have hsub := intervalIntegral.integral_comp_sub_left
            (fun y : ℝ ↦ y ^ (-(3 / 2 : ℝ))) b (a := a + δ) (b := b - δ)
          simp only [sub_sub_cancel] at hsub
          have h0 : ∫ y in δ..(b - (a + δ)), y ^ (-(3 / 2 : ℝ)) ≤ 2 * δ ^ (-(1 / 2 : ℝ)) := by
            simpa using norm_integral_sub_rpow_neg_three_halves_le (a := 0) hδ_pos (by linarith)
          rw [hsub]
          exact h0.trans (by rw [hδ_pow_neg])
        calc
          ‖_‖ ≤ ∫ x in (a + δ)..(b - δ),
                (M * q⁻¹) * ((x - a) ^ (-(3 / 2 : ℝ)) + (b - x) ^ (-(3 / 2 : ℝ))) :=
            intervalIntegral.norm_integral_le_of_norm_le hdb (Eventually.of_forall hpt2)
              (hdom2_cont.intervalIntegrable_of_Icc hdb)
          _ = (M * q⁻¹) *
                ((∫ x in (a + δ)..(b - δ), (x - a) ^ (-(3 / 2 : ℝ))) +
                  ∫ x in (a + δ)..(b - δ), (b - x) ^ (-(3 / 2 : ℝ))) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h_int_x h_int_bx]
          _ ≤ (M * q⁻¹) * (2 * q ^ (1 / 2 : ℝ) + 2 * q ^ (1 / 2 : ℝ)) := by
            gcongr
          _ = 4 * M * (q ^ (1 / 2 : ℝ) * q⁻¹) := by ring
          _ = 4 * M * q ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_neg_one q, ← Real.rpow_add hq]
            ring_nf
      rw [hibp_mid]
      have hb1 := hpt_bdry (b - δ) ⟨hdb, le_rfl⟩
      have hb2 := hpt_bdry (a + δ) ⟨le_rfl, hdb⟩
      calc
        ‖_ - _ - _‖ ≤ ‖_ - _‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ (2 * M * q ^ (-(1 / 2 : ℝ)) + 2 * M * q ^ (-(1 / 2 : ℝ))) +
              4 * M * q ^ (-(1 / 2 : ℝ)) := add_le_add (add_le_add hb1 hb2) h_tail_mid
        _ = 8 * M * q ^ (-(1 / 2 : ℝ)) := by ring
  have hK1_total : ‖∫ x in a..b, F x‖ ≤ 16 * M * q ^ (-(1 / 2 : ℝ)) := by
    rw [← hsplit1, ← hsplit2]
    calc
      ‖_ + (_ + _)‖ ≤ ‖_‖ + ‖_ + _‖ := norm_add_le _ _
      _ ≤ ‖_‖ + (‖_‖ + ‖_‖) := by gcongr; exact norm_add_le _ _
      _ ≤ 4 * M * q ^ (-(1 / 2 : ℝ)) +
            (8 * M * q ^ (-(1 / 2 : ℝ)) + 4 * M * q ^ (-(1 / 2 : ℝ))) :=
        add_le_add h_left_cap (add_le_add h_mid h_right_cap)
      _ = 16 * M * q ^ (-(1 / 2 : ℝ)) := by ring
  rw [hibp_main]
  calc
    q ^ (-((K : ℝ) + 1)) * ‖∫ x in a..b, F x‖
        ≤ q ^ (-((K : ℝ) + 1)) * (16 * M * q ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hK1_total (Real.rpow_nonneg hq.le _)
    _ = 16 * M * (q ^ (-((K : ℝ) + 1)) * q ^ (-(1 / 2 : ℝ))) := by ring
    _ = 16 * M * q ^ (-((K : ℝ) + 3 / 2)) := by
      rw [← Real.rpow_add hq]
      ring_nf

/-- **Positive witness for Part 2**: `φ(x) = x * (1 - x)^(1/2)` on `[0, 1]` vanishes at both
endpoints (`K = 0`) and satisfies `‖∫ x in 0..1, φ(x) * exp (I * q * x)‖ ≤ 25 * q^(-3/2)` for
all `0 < q`. -/
theorem exists_iteratedDeriv_oscillatory_witness :
    ∃ (φ : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧
      φ 0 = 0 ∧ φ 1 = 0 ∧
      ∀ q : ℝ, 0 < q →
        ‖∫ x in (0 : ℝ)..1, (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
          10 * M * q ^ (-(3 / 2 : ℝ)) := by
  let φ : ℝ → ℝ := fun x ↦ x * (1 - x) ^ (1 / 2 : ℝ)
  refine ⟨φ, 5 / 2, by norm_num, by simp [φ], by simp [φ], fun q hq ↦ ?_⟩
  have hcont : ∀ j ≤ 0, ContinuousOn (iteratedDeriv j φ) (Icc (0 : ℝ) 1) := by
    intro j hj
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    rw [iteratedDeriv_zero]
    exact continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      fun x hx ↦ Or.inr (by linarith [hx.2]))
  have hderiv : ∀ j ≤ 0, ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (iteratedDeriv j φ) (iteratedDeriv (j + 1) φ x) x := by
    intro j hj x hx
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    rw [iteratedDeriv_zero, iteratedDeriv_one]
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * (1 - x) ^ ((1 / 2 : ℝ) - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl h1x.ne')).comp x hinner
    have hprod : HasDerivAt φ
        (1 * (1 - x) ^ (1 / 2 : ℝ) +
          x * ((1 / 2 : ℝ) * (1 - x) ^ ((1 / 2 : ℝ) - 1) * (-1))) x :=
      (hasDerivAt_id x).mul hrpow
    have hval :
        1 * (1 - x) ^ (1 / 2 : ℝ) + x * ((1 / 2 : ℝ) * (1 - x) ^ ((1 / 2 : ℝ) - 1) * (-1)) =
          (1 - x) ^ (-(1 / 2 : ℝ)) * (1 - 3 / 2 * x) := by
      have hpow : (1 - x) ^ (1 / 2 : ℝ) = (1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x) := by
        rw [← Real.rpow_add_one h1x.ne']
        ring_nf
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, hpow]
      ring
    rw [hval] at hprod
    rwa [hprod.deriv]
  have hdecomp : ∀ x ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv (0 + 1) φ x =
        (x - 0) ^ (-(1 / 2 : ℝ)) * (0 : ℝ) +
          (1 - x) ^ (-(1 / 2 : ℝ)) * (1 - 3 / 2 * x) := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * (1 - x) ^ ((1 / 2 : ℝ) - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl h1x.ne')).comp x hinner
    have hprod : HasDerivAt φ
        (1 * (1 - x) ^ (1 / 2 : ℝ) +
          x * ((1 / 2 : ℝ) * (1 - x) ^ ((1 / 2 : ℝ) - 1) * (-1))) x :=
      (hasDerivAt_id x).mul hrpow
    rw [zero_add, iteratedDeriv_one, hprod.deriv]
    have hpow : (1 - x) ^ (1 / 2 : ℝ) = (1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x) := by
      rw [← Real.rpow_add_one h1x.ne']
      ring_nf
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, hpow]
    ring
  have hg₂_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 1 - 3 / 2 * t) (-(3 / 2 : ℝ)) x := fun x _ ↦
    (((hasDerivAt_id x).const_mul (3 / 2 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hM₁ : |(0 : ℝ)| + ∫ _ in (0 : ℝ)..1, |(0 : ℝ)| ≤ 5 / 2 := by norm_num
  have hM₂ : |(1 - 3 / 2 * (0 : ℝ))| + ∫ _ in (0 : ℝ)..1, |-(3 / 2 : ℝ)| ≤ 5 / 2 := by
    norm_num
  simpa using norm_integral_Icc_mul_cexp_le_of_iteratedDeriv 0 zero_lt_one
    hcont hderiv (fun j hj ↦ by obtain rfl := Nat.le_zero.mp hj; simp [φ])
    (fun j hj ↦ by obtain rfl := Nat.le_zero.mp hj; simp [φ])
    hdecomp continuousOn_const (by fun_prop : Continuous fun t : ℝ ↦ 1 - 3 / 2 * t).continuousOn
    (fun x _ ↦ hasDerivAt_const x (0 : ℝ)) hg₂_deriv intervalIntegrable_const
    intervalIntegrable_const hM₁ hM₂ hq

/-- **Sharpness witness for Part 2**: without derivative/weight control on `φ'`, endpoint
vanishing `φ(0) = φ(1) = 0` and a pointwise bound `‖φ'(x)‖ ≤ x^(-1/2) + (1 - x)^(-1/2)` on
`(0, 1)` do not imply `O(q^(-3/2))` decay (demonstrated by `φ(x) = sin (q * x) / q` at
`q = 2π(n + 1)`). -/
theorem not_norm_integral_Icc_mul_cexp_le_of_iteratedDeriv_only :
    ¬ ∃ C : ℝ, ∀ (φ : ℝ → ℝ) (q : ℝ), 0 < q →
      ContDiff ℝ ⊤ φ → φ 0 = 0 → φ 1 = 0 →
      (∀ x ∈ Ioo (0 : ℝ) 1,
        ‖iteratedDeriv 1 φ x‖ ≤ (x - 0) ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ))) →
      ‖∫ x in (0 : ℝ)..1, (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
        C * q ^ (-(3 / 2 : ℝ)) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * max C 0) ^ 2)
  let q : ℝ := 2 * Real.pi * ((n : ℝ) + 1)
  have hq : 0 < q := by positivity
  let φ : ℝ → ℝ := fun x ↦ Real.sin (q * x) / q
  have hsmooth : ContDiff ℝ ⊤ φ := by fun_prop
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 0 := by
    dsimp [φ]
    rw [mul_one, show q = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by dsimp [q]; push_cast; ring,
      show ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by
        push_cast; ring,
      Real.sin_nat_mul_pi, zero_div]
  have hderiv1 : ∀ x ∈ Ioo (0 : ℝ) 1,
      ‖iteratedDeriv 1 φ x‖ ≤ (x - 0) ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hd : HasDerivAt φ (Real.cos (q * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (q * t)) (Real.cos (q * x) * q) x :=
        (Real.hasDerivAt_sin (q * x)).comp x (by simpa using (hasDerivAt_id x).const_mul q)
      refine (h1.div_const q).congr_deriv ?_
      field_simp [hq.ne']
    rw [iteratedDeriv_one, hd.deriv, Real.norm_eq_abs]
    have hcos : |Real.cos (q * x)| ≤ 1 := Real.abs_cos_le_one _
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hle1 : (1 - x) ≤ 1 := by linarith [hx.1]
    have hrpow1 : (1 : ℝ) ≤ (1 - x) ^ (-(1 / 2 : ℝ)) := by
      simpa using Real.rpow_le_rpow_of_nonpos h1x hle1 (by norm_num)
    have hrpow0 : 0 ≤ (x - 0) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_pos.mpr hx.1).le _
    linarith
  have hbound := hC φ q hq hsmooth hφ0 hφ1 hderiv1
  have hint_val :
      (∫ x in (0 : ℝ)..1, (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        -(1 / (2 * Complex.I * (q : ℂ))) := by
    have hpt : ∀ x : ℝ,
        (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) =
          (1 / (2 * Complex.I * (q : ℂ))) *
            (Complex.exp (2 * Complex.I * (q : ℂ) * (x : ℂ)) - 1) := by
      intro x
      have hsin :
          ((Real.sin (q * x) : ℝ) : ℂ) =
            (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) -
              Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) / (2 * Complex.I) := by
        rw [show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          show -Complex.I * (q : ℂ) * (x : ℂ) = ((-(q * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
          Complex.ofReal_neg]
        field_simp [Complex.I_ne_zero]
        ring
      dsimp [φ]
      rw [Complex.ofReal_div, hsin]
      have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
      have hexp :
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) =
            Complex.exp (2 * Complex.I * (q : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      have hexp0 :
          Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ)) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) = 1 := by
        rw [← Complex.exp_add,
          show -Complex.I * (q : ℂ) * (x : ℂ) + Complex.I * (q : ℂ) * (x : ℂ) = 0 by ring,
          Complex.exp_zero]
      rw [show (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) -
              Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) / (2 * Complex.I) / (q : ℂ) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) =
            (1 / (2 * Complex.I * (q : ℂ))) *
              (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
                  Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) -
                Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ)) *
                  Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) by
          field_simp [hq_ne, Complex.I_ne_zero],
        hexp, hexp0]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul]
    have h2q_ne : 2 * q ≠ 0 := by positivity
    have hint0 :
        (∫ x in (0 : ℝ)..1, Complex.exp (2 * Complex.I * (q : ℂ) * (x : ℂ))) = 0 := by
      have hv : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt
            (fun t : ℝ ↦
              Complex.exp (Complex.I * ((2 * q : ℝ) : ℂ) * (t : ℂ)) /
                (Complex.I * ((2 * q : ℝ) : ℂ)))
            (Complex.exp (2 * Complex.I * (q : ℂ) * (x : ℂ))) x := fun x _ ↦
        (hasDerivAt_cexp_div_I_mul (2 * q) x h2q_ne).congr_deriv (by push_cast; ring_nf)
      have hint_e : IntervalIntegrable
          (fun x : ℝ ↦ Complex.exp (2 * Complex.I * (q : ℂ) * (x : ℂ))) volume 0 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (2 * Complex.I * (q : ℂ) * (x : ℂ))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hv hint_e]
      have hexp1 : Complex.exp (Complex.I * ((2 * q : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
        rw [Complex.ofReal_one, mul_one,
          show Complex.I * ((2 * q : ℝ) : ℂ) = ↑(2 * (n + 1)) * (2 * Real.pi * Complex.I) by
            dsimp [q]; push_cast; ring]
        exact Complex.exp_nat_mul_two_pi_mul_I (2 * (n + 1))
      rw [hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
    have hint_sub :
        (∫ x in (0 : ℝ)..1, (Complex.exp (2 * Complex.I * (q : ℂ) * (x : ℂ)) - (1 : ℂ))) = -1 := by
      have hint2q : IntervalIntegrable
          (fun x : ℝ ↦ Complex.exp (2 * Complex.I * (q : ℂ) * (x : ℂ))) volume 0 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (2 * Complex.I * (q : ℂ) * (x : ℂ))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub hint2q intervalIntegrable_const, hint0]
      simp
    rw [hint_sub]
    ring
  rw [hint_val] at hbound
  have hnorm_lhs : ‖-(1 / (2 * Complex.I * (q : ℂ)))‖ = 1 / (2 * q) := by
    rw [norm_neg, norm_div, norm_one, norm_mul, norm_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hq.le]
  rw [hnorm_lhs] at hbound
  have hC_pos : 0 ≤ max C 0 := le_max_right _ _
  have hbound' : 1 / (2 * q) ≤ max C 0 * q ^ (-(3 / 2 : ℝ)) :=
    hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq.le _))
  have hsqrt_le : √q ≤ 2 * max C 0 := by
    have hmul : (1 / (2 * q)) * (2 * q ^ (3 / 2 : ℝ)) ≤
        (max C 0 * q ^ (-(3 / 2 : ℝ))) * (2 * q ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hbound' (by positivity)
    have hl : (1 / (2 * q)) * (2 * q ^ (3 / 2 : ℝ)) = √q := by
      rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      field_simp [hq.ne']
    have hr : (max C 0 * q ^ (-(3 / 2 : ℝ))) * (2 * q ^ (3 / 2 : ℝ)) = 2 * max C 0 := by
      calc
        (max C 0 * q ^ (-(3 / 2 : ℝ))) * (2 * q ^ (3 / 2 : ℝ))
            = 2 * max C 0 * (q ^ (-(3 / 2 : ℝ)) * q ^ (3 / 2 : ℝ)) := by ring
        _ = 2 * max C 0 := by rw [← Real.rpow_add hq, neg_add_cancel, Real.rpow_zero, mul_one]
    linarith
  have hq_le : q ≤ (2 * max C 0) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt hq.le] at hsq
  have hn_lt : (n : ℝ) < q := by
    dsimp [q]
    have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith
  linarith

end Asymptotics

