module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Dalang's Iterated Gronwall Lemma and Weakly Singular Volterra–Gronwall Inequalities

This module develops reusable real-analytic Gronwall-type estimates for iterated integral
inequalities and weakly singular Volterra inequalities with inverse-square-root kernel
$(t - s)^{-1/2}$ on compact intervals $[0, T]$:

* **Dalang's iterated Gronwall lemma**: factorial decay
  $\varphi_n(t) \le M (C t)^n / n!$ (and its $1$-indexed variant), the stationary zero
  consequence for self-bounding nonnegative functions, and summability of every positive real
  power $\sum_{n = 0}^\infty \varphi_n(t)^\theta < \infty$.
* **Inverse-square-root kernel integrability and monotone shift**: interval integrability of
  $(t - s)^{-1/2}$ and of $g(s) / \sqrt{t - s}$ for bounded or monotone nonnegative $g$, together
  with the monotone convolution inequality
  $\int_0^r g(s) (r - s)^{-1/2}\,ds \le \int_0^t g(s) (t - s)^{-1/2}\,ds$ for $0 \le r \le t \le T$.
* **Hölder upgrade from singular to regular Volterra kernels**: for every $q > 2$ with conjugate
  exponent $p = q / (q - 1) \in (1, 2)$ (and concretely for $q = 3$),
  $(\int_0^t g(s) (t - s)^{-1/2}\,ds)^q \le C_q(T) \int_0^t g(s)^q\,ds$.
* **Singular $(t - s)^{-1/2}$ Volterra–Gronwall inequalities**: uniqueness of nonnegative
  solutions, uniform a priori bounds for singular Picard moment recurrences, and summability of
  every positive power of singular Picard differences.

## Main declarations

* `MeasureTheory.dalang_iterated_gronwall`, `MeasureTheory.dalang_iterated_gronwall_one`,
  `MeasureTheory.eq_zero_of_self_iterated_integral_le`,
  `MeasureTheory.summable_rpow_factorial_bound`,
  `MeasureTheory.summable_rpow_of_dalang_iterated_gronwall`.
* `MeasureTheory.integrableOn_rpow_neg_half`, `MeasureTheory.intervalIntegrable_inv_sqrt_sub`,
  `MeasureTheory.intervalIntegrable_div_sqrt_sub_of_bounded`,
  `MeasureTheory.integral_inv_sqrt_mul_le_of_monotone`.
* `MeasureTheory.singular_inv_sqrt_holder_upgrade`,
  `MeasureTheory.singular_inv_sqrt_holder_upgrade_cube`.
* `MeasureTheory.eq_zero_of_le_mul_integral_div_sqrt`,
  `MeasureTheory.eq_zero_of_le_mul_integral_div_sqrt_of_monotone`,
  `MeasureTheory.exists_uniform_bound_of_singular_picard_ineq`,
  `MeasureTheory.summable_rpow_of_singular_picard_diff`,
  `MeasureTheory.summable_sqrt_of_singular_picard_diff`.
-/

@[expose] public section

open Set Filter intervalIntegral
open scoped Nat Topology

namespace MeasureTheory

/-! ### 1. Dalang's Iterated Gronwall Lemma and Power Summability -/

section DalangIteratedGronwall

/-- **Dalang's iterated Gronwall lemma** (0-indexed form). If interval-integrable functions
`ϕ : ℕ → ℝ → ℝ` on `[0, T]` satisfy `ϕ 0 t ≤ M` and the integral recurrence
`ϕ (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, ϕ n s` for all `t ∈ [0, T]` with `0 ≤ C`, then
`ϕ n t ≤ M * (C * t) ^ n / n!` for all `n : ℕ` and `t ∈ [0, T]`. -/
theorem dalang_iterated_gronwall {T C M : ℝ} (hC : 0 ≤ C)
    {ϕ : ℕ → ℝ → ℝ}
    (h_int : ∀ n, IntervalIntegrable (ϕ n) volume 0 T)
    (h_base : ∀ t ∈ Icc 0 T, ϕ 0 t ≤ M)
    (h_step : ∀ n, ∀ t ∈ Icc 0 T, ϕ (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, ϕ n s) :
    ∀ n, ∀ t ∈ Icc 0 T, ϕ n t ≤ M * (C * t) ^ n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa using h_base t ht
  | succ n ih =>
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have h_int_sub : IntervalIntegrable (ϕ n) volume 0 t :=
      (h_int n).mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1 ht.2))
    have h_rhs_int :
        IntervalIntegrable (fun s : ℝ ↦ M * (C * s) ^ n / (n.factorial : ℝ)) volume 0 t := by
      have hcont : Continuous (fun s : ℝ ↦ M * (C * s) ^ n / (n.factorial : ℝ)) := by fun_prop
      exact hcont.intervalIntegrable 0 t
    have h_mono :
        ∫ s in (0 : ℝ)..t, ϕ n s ≤
          ∫ s in (0 : ℝ)..t, M * (C * s) ^ n / (n.factorial : ℝ) :=
      intervalIntegral.integral_mono_on ht0 h_int_sub h_rhs_int
        fun s hs ↦ ih s ⟨hs.1, hs.2.trans ht.2⟩
    have h_eval :
        ∫ s in (0 : ℝ)..t, M * (C * s) ^ n / (n.factorial : ℝ) =
          M * C ^ n / (n.factorial : ℝ) * (t ^ (n + 1) / (n + 1 : ℝ)) := by
      have hrewrite :
          (fun s : ℝ ↦ M * (C * s) ^ n / (n.factorial : ℝ)) =
            fun s : ℝ ↦ (M * C ^ n / (n.factorial : ℝ)) * s ^ n := by
        ext s
        rw [mul_pow]
        ring
      rw [hrewrite, intervalIntegral.integral_const_mul, integral_pow]
      simp
    calc
      ϕ (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, ϕ n s := h_step n t ht
      _ ≤ C * ∫ s in (0 : ℝ)..t, M * (C * s) ^ n / (n.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left h_mono hC
      _ = C * (M * C ^ n / (n.factorial : ℝ) * (t ^ (n + 1) / (n + 1 : ℝ))) := by
        rw [h_eval]
      _ = M * (C * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ,
          pow_succ]
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hfac, hn1]

/-- **Dalang's iterated Gronwall lemma** (1-indexed form). If interval-integrable functions
`ϕ : ℕ → ℝ → ℝ` on `[0, T]` satisfy `ϕ 1 t ≤ M` and
`ϕ (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, ϕ n s` for all `n ≥ 1` and `t ∈ [0, T]` with `0 ≤ C`, then
`ϕ n t ≤ M * (C * t) ^ (n - 1) / (n - 1)!` for all `n ≥ 1` and `t ∈ [0, T]`. -/
theorem dalang_iterated_gronwall_one {T C M : ℝ} (hC : 0 ≤ C)
    {ϕ : ℕ → ℝ → ℝ}
    (h_int : ∀ n ≥ 1, IntervalIntegrable (ϕ n) volume 0 T)
    (h_base : ∀ t ∈ Icc 0 T, ϕ 1 t ≤ M)
    (h_step : ∀ n ≥ 1, ∀ t ∈ Icc 0 T, ϕ (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, ϕ n s) :
    ∀ n ≥ 1, ∀ t ∈ Icc 0 T, ϕ n t ≤ M * (C * t) ^ (n - 1) / ((n - 1).factorial : ℝ) := by
  have hshift := dalang_iterated_gronwall hC (ϕ := fun k ↦ ϕ (k + 1))
    (fun k ↦ h_int (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
    h_base
    (fun k t ht ↦ h_step (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t ht)
  intro n hn t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_sub_cancel] using hshift k t ht

/-- Stationary consequence of Dalang's iterated Gronwall lemma: a nonnegative bounded
interval-integrable function `f` on `[0, T]` satisfying `f t ≤ C * ∫ s in (0 : ℝ)..t, f s`
for all `t ∈ [0, T]` with `0 ≤ C` vanishes identically on `[0, T]`. -/
theorem eq_zero_of_self_iterated_integral_le {T C M : ℝ} (hC : 0 ≤ C)
    {f : ℝ → ℝ}
    (h_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (h_int : IntervalIntegrable f volume 0 T)
    (h_bdd : ∀ t ∈ Icc 0 T, f t ≤ M)
    (h_self : ∀ t ∈ Icc 0 T, f t ≤ C * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc 0 T, f t = 0 := by
  intro t ht
  have hbound : ∀ n : ℕ, f t ≤ M * (C * t) ^ n / (n.factorial : ℝ) :=
    fun n ↦ dalang_iterated_gronwall hC (ϕ := fun _ ↦ f) (fun _ ↦ h_int) h_bdd
      (fun _ ↦ h_self) n t ht
  have htend :
      Tendsto (fun n : ℕ ↦ M * (C * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial (C * t)).tendsto_atTop_zero.const_mul M
    simpa [mul_div_assoc] using h0
  have hle : f t ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hbound)
  exact le_antisymm hle (h_nonneg t ht)

/-- For every `θ > 0` and nonnegative `M, C, t`, the sequence `(M * (C * t) ^ n / n!) ^ θ` is
summable over `ℕ`. -/
theorem summable_rpow_factorial_bound {θ M C t : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦ (M * (C * t) ^ n / (n.factorial : ℝ)) ^ θ) := by
  by_cases hM0 : M = 0
  · subst hM0
    have hzero : (fun n : ℕ ↦ ((0 : ℝ) * (C * t) ^ n / (n.factorial : ℝ)) ^ θ) = 0 := by
      ext n
      simp [Real.zero_rpow hθ.ne']
    rw [hzero]
    exact summable_zero
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  by_cases hCt0 : C * t = 0
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      have hn0 : n ≠ 0 := by simpa using hn
      have hpow : (C * t) ^ n = 0 := by rw [hCt0, zero_pow hn0]
      simp [hpow, Real.zero_rpow hθ.ne']
  have hCtpos : 0 < C * t := lt_of_le_of_ne (mul_nonneg hC ht) (Ne.symm hCt0)
  let a : ℕ → ℝ := fun n ↦ (M * (C * t) ^ n / (n.factorial : ℝ)) ^ θ
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by
    dsimp [a]
    positivity
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
    (Eventually.of_forall fun n ↦ (ha_pos n).ne') ?_
  have hratio :
      (fun n : ℕ ↦ ‖a (n + 1)‖ / ‖a n‖) =
        fun n : ℕ ↦ (C * t) ^ θ * (((n : ℝ) + 1)⁻¹) ^ θ := by
    ext n
    rw [Real.norm_of_nonneg (ha_pos (n + 1)).le, Real.norm_of_nonneg (ha_pos n).le]
    dsimp [a]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [← Real.div_rpow (by positivity) (by positivity)]
    have hquot :
        M * (C * t) ^ (n + 1) / ((n + 1).factorial : ℝ) /
            (M * (C * t) ^ n / (n.factorial : ℝ)) =
          (C * t) * ((n : ℝ) + 1)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hMpos.ne', hCtpos.ne', hfac, hn1]
    rw [hquot, Real.mul_rpow hCtpos.le (by positivity)]
  rw [hratio]
  have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpow : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ θ) atTop (𝓝 ((0 : ℝ) ^ θ)) :=
    (Real.continuous_rpow_const hθ.le).continuousAt.tendsto.comp hinv
  rw [Real.zero_rpow hθ.ne'] at hpow
  simpa using hpow.const_mul ((C * t) ^ θ)

/-- Summability of positive real powers under Dalang's iterated Gronwall hypotheses: for every
`θ > 0` and every `t ∈ [0, T]`, `∑ n, (ϕ n t) ^ θ` converges. -/
theorem summable_rpow_of_dalang_iterated_gronwall {T C M θ : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hθ : 0 < θ) {ϕ : ℕ → ℝ → ℝ}
    (h_nonneg : ∀ n, ∀ t ∈ Icc 0 T, 0 ≤ ϕ n t)
    (h_int : ∀ n, IntervalIntegrable (ϕ n) volume 0 T)
    (h_base : ∀ t ∈ Icc 0 T, ϕ 0 t ≤ M)
    (h_step : ∀ n, ∀ t ∈ Icc 0 T, ϕ (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, ϕ n s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable (fun n : ℕ ↦ (ϕ n t) ^ θ) := by
  have hbound := dalang_iterated_gronwall hC h_int h_base h_step
  refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (h_nonneg n t ht) θ)
    (fun n ↦ Real.rpow_le_rpow (h_nonneg n t ht) (hbound n t ht) hθ.le)
    (summable_rpow_factorial_bound hθ hM hC ht.1)

end DalangIteratedGronwall

/-! ### 2. Inverse-Square-Root Kernel Integrability and Monotone Convolution Shift -/

section SingularKernelBasics

private lemma inv_sqrt_eq_rpow {u : ℝ} (hu : 0 ≤ u) :
    (Real.sqrt u)⁻¹ = u ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu]

/-- The power function `u ↦ u ^ (-1 / 2)` is integrable on `Ioc 0 t` for every `t ≥ 0`. -/
theorem integrableOn_rpow_neg_half {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Ioc 0 t) volume := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
    (r := -(1 / 2 : ℝ)) (by norm_num)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp h

/-- For every `t ≥ 0`, the inverse-square-root kernel `s ↦ (Real.sqrt (t - s))⁻¹` is
interval-integrable on `[0, t]`. -/
theorem intervalIntegrable_inv_sqrt_sub {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt (t - s))⁻¹) volume 0 t := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
    have := h0.comp_sub_left t
    simpa [sub_zero, sub_self] using this.symm
  refine h1.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun s hs ↦ ?_
  rw [uIoc_of_le ht] at hs
  exact (inv_sqrt_eq_rpow (sub_nonneg.mpr hs.2)).symm

/-- If `g : ℝ → ℝ` is `AEStronglyMeasurable` on `Ioc 0 t` and bounded in norm by `B` on `Ioc 0 t`,
then `s ↦ g s / Real.sqrt (t - s)` is interval-integrable on `[0, t]`. -/
theorem intervalIntegrable_div_sqrt_sub_of_bounded {t B : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Ioc 0 t)))
    (hbdd : ∀ s ∈ Ioc 0 t, ‖g s‖ ≤ B) :
    IntervalIntegrable (fun s : ℝ ↦ g s / Real.sqrt (t - s)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hker : IntegrableOn (fun s : ℝ ↦ (Real.sqrt (t - s))⁻¹) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (intervalIntegrable_inv_sqrt_sub ht)
  have hdom : IntegrableOn (fun s : ℝ ↦ B * (Real.sqrt (t - s))⁻¹) (Ioc 0 t) volume :=
    hker.const_mul B
  have hker_meas : AEStronglyMeasurable (fun s : ℝ ↦ (Real.sqrt (t - s))⁻¹)
      (volume.restrict (Ioc 0 t)) :=
    hker.aestronglyMeasurable
  have hdiv_meas : AEStronglyMeasurable (fun s : ℝ ↦ g s / Real.sqrt (t - s))
      (volume.restrict (Ioc 0 t)) := by
    have hmul : AEStronglyMeasurable (fun s : ℝ ↦ g s * (Real.sqrt (t - s))⁻¹)
        (volume.restrict (Ioc 0 t)) := hmeas.mul hker_meas
    simpa only [div_eq_mul_inv] using hmul
  refine hdom.mono' hdiv_meas ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun s hs ↦ ?_
  rw [norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hbdd s hs) (inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma intervalIntegrable_div_sqrt_sub_of_monotoneOn {T t : ℝ} {g : ℝ → ℝ}
    (h_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ g s)
    (h_mono : MonotoneOn g (Icc 0 T)) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun s : ℝ ↦ g s / Real.sqrt (t - s)) volume 0 t := by
  have hmeas : AEStronglyMeasurable g (volume.restrict (Ioc 0 t)) := by
    have hint : IntervalIntegrable g volume 0 t :=
      (h_mono.mono (by rw [uIcc_of_le ht0]; exact Icc_subset_Icc_right htT)).intervalIntegrable
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp hint).aestronglyMeasurable
  refine intervalIntegrable_div_sqrt_sub_of_bounded (B := g T) ht0 hmeas fun s hs ↦ ?_
  have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans htT⟩
  rw [Real.norm_of_nonneg (h_nonneg s hsIcc)]
  exact h_mono hsIcc ⟨ht0.trans htT, le_rfl⟩ hsIcc.2

/-- **Monotone singular convolution shift**: if `g : ℝ → ℝ` is nonnegative and monotone on
`[0, T]`, then for all `0 ≤ r ≤ t ≤ T`,
`∫ s in (0 : ℝ)..r, g s / Real.sqrt (r - s) ≤ ∫ s in (0 : ℝ)..t, g s / Real.sqrt (t - s)`. -/
theorem integral_inv_sqrt_mul_le_of_monotone {T r t : ℝ} {g : ℝ → ℝ}
    (h_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ g s)
    (h_mono : MonotoneOn g (Icc 0 T))
    (hr0 : 0 ≤ r) (hrt : r ≤ t) (htT : t ≤ T) :
    ∫ s in (0 : ℝ)..r, g s / Real.sqrt (r - s) ≤
      ∫ s in (0 : ℝ)..t, g s / Real.sqrt (t - s) := by
  have ht0 : 0 ≤ t := hr0.trans hrt
  have h_sub_r :
      ∫ s in (0 : ℝ)..r, g s / Real.sqrt (r - s) =
        ∫ u in (0 : ℝ)..r, g (r - u) / Real.sqrt u := by
    have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ g (r - u) / Real.sqrt u) r
      (a := 0) (b := r)
    simpa [sub_self, sub_zero, sub_sub_cancel] using h
  have h_sub_t :
      ∫ s in (0 : ℝ)..t, g s / Real.sqrt (t - s) =
        ∫ u in (0 : ℝ)..t, g (t - u) / Real.sqrt u := by
    have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ g (t - u) / Real.sqrt u) t
      (a := 0) (b := t)
    simpa [sub_self, sub_zero, sub_sub_cancel] using h
  rw [h_sub_r, h_sub_t]
  have hint_r_orig :=
    intervalIntegrable_div_sqrt_sub_of_monotoneOn h_nonneg h_mono hr0 (hrt.trans htT)
  have hint_t_orig := intervalIntegrable_div_sqrt_sub_of_monotoneOn h_nonneg h_mono ht0 htT
  have hint_r : IntervalIntegrable (fun u : ℝ ↦ g (r - u) / Real.sqrt u) volume 0 r := by
    have := hint_r_orig.comp_sub_left r
    simpa [sub_self, sub_zero, sub_sub_cancel] using this.symm
  have hint_t : IntervalIntegrable (fun u : ℝ ↦ g (t - u) / Real.sqrt u) volume 0 t := by
    have := hint_t_orig.comp_sub_left t
    simpa [sub_self, sub_zero, sub_sub_cancel] using this.symm
  have hint_t_0r : IntervalIntegrable (fun u : ℝ ↦ g (t - u) / Real.sqrt u) volume 0 r :=
    hint_t.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hr0 hrt))
  have hint_t_rt : IntervalIntegrable (fun u : ℝ ↦ g (t - u) / Real.sqrt u) volume r t :=
    hint_t.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hr0 hrt))
  have h_step1 :
      ∫ u in (0 : ℝ)..r, g (r - u) / Real.sqrt u ≤
        ∫ u in (0 : ℝ)..r, g (t - u) / Real.sqrt u := by
    refine intervalIntegral.integral_mono_on hr0 hint_r hint_t_0r fun u hu ↦ ?_
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg u)
    refine h_mono ⟨sub_nonneg.mpr hu.2, (sub_le_self r hu.1).trans (hrt.trans htT)⟩
      ⟨sub_nonneg.mpr (hu.2.trans hrt), (sub_le_self t hu.1).trans htT⟩ ?_
    linarith
  have h_tail : 0 ≤ ∫ u in r..t, g (t - u) / Real.sqrt u := by
    refine intervalIntegral.integral_nonneg hrt fun u hu ↦ ?_
    refine div_nonneg ?_ (Real.sqrt_nonneg u)
    exact h_nonneg (t - u) ⟨sub_nonneg.mpr hu.2, (sub_le_self t (hr0.trans hu.1)).trans htT⟩
  calc
    ∫ u in (0 : ℝ)..r, g (r - u) / Real.sqrt u
      ≤ ∫ u in (0 : ℝ)..r, g (t - u) / Real.sqrt u := h_step1
    _ ≤ (∫ u in (0 : ℝ)..r, g (t - u) / Real.sqrt u) +
          ∫ u in r..t, g (t - u) / Real.sqrt u := le_add_of_nonneg_right h_tail
    _ = ∫ u in (0 : ℝ)..t, g (t - u) / Real.sqrt u :=
      intervalIntegral.integral_add_adjacent_intervals hint_t_0r hint_t_rt

end SingularKernelBasics

/-! ### 3. Hölder Upgrade from Singular $(t - s)^{-1/2}$ to Regular Volterra Kernel -/

section SingularHolderUpgrade

private lemma holderConjugate_of_two_lt {q : ℝ} (hq : 2 < q) :
    (q / (q - 1)).HolderConjugate q := by
  have hq1 : 1 < q := by linarith
  have hsymm := Real.HolderConjugate.conjExponent hq1
  have hconj : Real.conjExponent q = q / (q - 1) := rfl
  rw [hconj] at hsymm
  exact hsymm.symm

/-- **Hölder upgrade for the $(t - s)^{-1/2}$ kernel** (general exponent `q > 2`).
Let `q > 2` with conjugate exponent `p = q / (q - 1) ∈ (1, 2)`. If `g : ℝ → ℝ` is nonnegative
and `AEStronglyMeasurable` on `Ioc 0 t` with `s ↦ (g s) ^ q` interval-integrable on `[0, t]`
and `0 ≤ t ≤ T`, then
`(∫ s in (0 : ℝ)..t, g s / Real.sqrt (t - s)) ^ q ≤
  (T ^ (1 - p / 2) / (1 - p / 2)) ^ (q / p) * ∫ s in (0 : ℝ)..t, (g s) ^ q`. -/
theorem singular_inv_sqrt_holder_upgrade {T t q : ℝ} (hq : 2 < q) (ht0 : 0 ≤ t) (htT : t ≤ T)
    {g : ℝ → ℝ}
    (h_nonneg : ∀ s ∈ Ioc 0 t, 0 ≤ g s)
    (h_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 t)))
    (h_int_q : IntervalIntegrable (fun s : ℝ ↦ (g s) ^ q) volume 0 t) :
    (∫ s in (0 : ℝ)..t, g s / Real.sqrt (t - s)) ^ q ≤
      (T ^ (1 - q / (q - 1) / 2) / (1 - q / (q - 1) / 2)) ^ (q / (q / (q - 1))) *
        ∫ s in (0 : ℝ)..t, (g s) ^ q := by
  set p : ℝ := q / (q - 1)
  have hpq : p.HolderConjugate q := holderConjugate_of_two_lt hq
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hp_lt_two : p < 2 := by
    dsimp [p]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hexp_pos : 0 < 1 - p / 2 := by linarith
  have hneg_gt : -1 < -(p / 2) := by linarith
  set μ : Measure ℝ := volume.restrict (Ioc 0 t)
  -- Convert the interval integral on `0..t` to the set integral on `Ioc 0 t`.
  have h_lhs_eq :
      ∫ s in (0 : ℝ)..t, g s / Real.sqrt (t - s) =
        ∫ s, (Real.sqrt (t - s))⁻¹ * g s ∂μ := by
    rw [intervalIntegral.integral_of_le ht0]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm]
  have h_rhs_eq : ∫ s in (0 : ℝ)..t, (g s) ^ q = ∫ s, (g s) ^ q ∂μ :=
    intervalIntegral.integral_of_le ht0
  -- Establish `MemLp` for the kernel `k s = (Real.sqrt (t - s))⁻¹` in `L^p(μ)`.
  let k : ℝ → ℝ := fun s ↦ (Real.sqrt (t - s))⁻¹
  have hk_nonneg : 0 ≤ᵐ[μ] k :=
    Eventually.of_forall fun s ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hg_nonneg_ae : 0 ≤ᵐ[μ] g := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall h_nonneg
  have hk_int_p : Integrable (fun s : ℝ ↦ ‖k s‖ ^ p) μ := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(p / 2))) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' hneg_gt
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(p / 2))) volume 0 t := by
      have := h0.comp_sub_left t
      simpa [sub_zero, sub_self] using this.symm
    have h2 : Integrable (fun s : ℝ ↦ (t - s) ^ (-(p / 2))) μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp h1
    refine h2.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    dsimp [k]
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_sqrt_eq_rpow hts,
      ← Real.rpow_mul hts]
    ring_nf
  have hk_meas : AEStronglyMeasurable k μ := by
    have hker := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
      (intervalIntegrable_inv_sqrt_sub ht0)
    exact hker.aestronglyMeasurable
  have hk_memLp : MemLp k (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hk_meas (by simp [hp_pos]) (by simp),
      ENNReal.toReal_ofReal hp_pos.le]
    exact hk_int_p
  have hg_int_q : Integrable (fun s : ℝ ↦ ‖g s‖ ^ q) μ := by
    have h1 : Integrable (fun s : ℝ ↦ (g s) ^ q) μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp h_int_q
    refine h1.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs ↦ by rw [Real.norm_of_nonneg (h_nonneg s hs)]
  have hg_memLp : MemLp g (ENNReal.ofReal q) μ := by
    rw [← integrable_norm_rpow_iff h_meas (by simp [hq_pos]) (by simp),
      ENNReal.toReal_ofReal hq_pos.le]
    exact hg_int_q
  -- Apply Hölder's inequality on `μ`.
  have h_holder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hk_nonneg hg_nonneg_ae hk_memLp hg_memLp
  -- Evaluate `∫ k^p dμ = t ^ (1 - p / 2) / (1 - p / 2) ≤ T ^ (1 - p / 2) / (1 - p / 2)`.
  have hk_eval : ∫ s, k s ^ p ∂μ = t ^ (1 - p / 2) / (1 - p / 2) := by
    have hcongr : ∫ s, k s ^ p ∂μ = ∫ s in (0 : ℝ)..t, (t - s) ^ (-(p / 2)) := by
      rw [intervalIntegral.integral_of_le ht0]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      dsimp [k]
      rw [inv_sqrt_eq_rpow hts, ← Real.rpow_mul hts]
      ring_nf
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(p / 2))) t
      (a := 0) (b := t)
    have hsub' :
        ∫ s in (0 : ℝ)..t, (t - s) ^ (-(p / 2)) = ∫ u in (0 : ℝ)..t, u ^ (-(p / 2)) := by
      simpa [sub_zero, sub_self] using hsub
    rw [hsub', integral_rpow (Or.inl hneg_gt)]
    have hexp_eq : -(p / 2) + 1 = 1 - p / 2 := by ring
    rw [hexp_eq, Real.zero_rpow hexp_pos.ne', sub_zero]
  have hk_le_T : ∫ s, k s ^ p ∂μ ≤ T ^ (1 - p / 2) / (1 - p / 2) := by
    rw [hk_eval]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow ht0 htT hexp_pos.le) hexp_pos.le
  -- Raise Hölder's inequality to the power `q`.
  have h_int_nonneg : 0 ≤ ∫ s, k s * g s ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hk_nonneg, hg_nonneg_ae] with s hks hgs
    exact mul_nonneg hks hgs
  have hg_int_nonneg : 0 ≤ ∫ s, (g s) ^ q ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hg_nonneg_ae] with s hgs
    exact Real.rpow_nonneg hgs q
  have hk_int_nonneg : 0 ≤ ∫ s, k s ^ p ∂μ := by
    rw [hk_eval]
    exact div_nonneg (Real.rpow_nonneg ht0 _) hexp_pos.le
  rw [h_lhs_eq, h_rhs_eq]
  have h1 := Real.rpow_le_rpow h_int_nonneg h_holder hq_pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg hk_int_nonneg _) (Real.rpow_nonneg hg_int_nonneg _),
    ← Real.rpow_mul hk_int_nonneg, ← Real.rpow_mul hg_int_nonneg,
    one_div_mul_cancel hq_pos.ne', Real.rpow_one, one_div_mul_eq_div] at h1
  refine h1.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hg_int_nonneg
  exact Real.rpow_le_rpow hk_int_nonneg hk_le_T (div_nonneg hq_pos.le hp_pos.le)

/-- Concrete `q = 3` specialization of `singular_inv_sqrt_holder_upgrade`, with conjugate exponent
`p = 3 / 2` and explicit constant `16 * Real.sqrt T`. -/
theorem singular_inv_sqrt_holder_upgrade_cube {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {g : ℝ → ℝ}
    (h_nonneg : ∀ s ∈ Ioc 0 t, 0 ≤ g s)
    (h_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 t)))
    (h_int_cube : IntervalIntegrable (fun s : ℝ ↦ (g s) ^ (3 : ℕ)) volume 0 t) :
    (∫ s in (0 : ℝ)..t, g s / Real.sqrt (t - s)) ^ (3 : ℕ) ≤
      (16 * Real.sqrt T) * ∫ s in (0 : ℝ)..t, (g s) ^ (3 : ℕ) := by
  have hT0 : 0 ≤ T := ht0.trans htT
  have h_int_rpow : IntervalIntegrable (fun s : ℝ ↦ (g s) ^ (3 : ℝ)) volume 0 t := by
    simpa [Real.rpow_natCast] using h_int_cube
  have hgen := singular_inv_sqrt_holder_upgrade (q := 3) (by norm_num) ht0 htT h_nonneg h_meas
    h_int_rpow
  have h_const :
      (T ^ (1 - (3 : ℝ) / ((3 : ℝ) - 1) / 2) / (1 - (3 : ℝ) / ((3 : ℝ) - 1) / 2)) ^
          ((3 : ℝ) / ((3 : ℝ) / ((3 : ℝ) - 1))) = 16 * Real.sqrt T := by
    have h1 : (1 - (3 : ℝ) / ((3 : ℝ) - 1) / 2) = 1 / 4 := by norm_num
    have h2 : (3 : ℝ) / ((3 : ℝ) / ((3 : ℝ) - 1)) = 2 := by norm_num
    rw [h1, h2, Real.rpow_two, div_pow, ← Real.rpow_natCast (T ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hT0]
    norm_num [Real.sqrt_eq_rpow]
    ring
  rw [h_const] at hgen
  simpa [Real.rpow_natCast] using hgen

end SingularHolderUpgrade

/-! ### 4. Singular $(t - s)^{-1/2}$ Volterra–Gronwall Inequalities -/

section SingularVolterraGronwall

private lemma mem_Icc_of_mem_Ioc {T t s : ℝ} (htT : t ≤ T) (hs : s ∈ Ioc 0 t) :
    s ∈ Icc 0 T :=
  ⟨hs.1.le, hs.2.trans htT⟩

private lemma intervalIntegrable_pow_three_of_bounded {T M : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (h_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (h_int : IntervalIntegrable f volume 0 T)
    (h_bdd : ∀ t ∈ Icc 0 T, f t ≤ M) :
    IntervalIntegrable (fun s : ℝ ↦ (f s) ^ (3 : ℕ)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at h_int ⊢
  refine (integrableOn_const (C := M ^ (3 : ℕ)) (by simp)).mono'
    (h_int.aestronglyMeasurable.pow 3) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun s hs ↦ by
    have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    rw [Real.norm_of_nonneg (pow_nonneg (h_nonneg s hsIcc) 3)]
    exact pow_le_pow_left₀ (h_nonneg s hsIcc) (h_bdd s hsIcc) 3

/-- Shared Hölder-cube upgrade step: if `0 ≤ a ≤ C * ∫_0^r g(s) / √(r - s) ds`, then
`a ^ 3 ≤ (C ^ 3 * (16 * √T)) * ∫_0^r g(s) ^ 3 ds`. -/
private lemma cube_le_of_le_mul_integral_div_sqrt {T r C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hr0 : 0 ≤ r) (hrT : r ≤ T) {g : ℝ → ℝ}
    (hg_nonneg : ∀ s ∈ Ioc 0 r, 0 ≤ g s)
    (hg_int : IntervalIntegrable g volume 0 r)
    (hg_cube_int : IntervalIntegrable (fun s : ℝ ↦ (g s) ^ (3 : ℕ)) volume 0 r)
    (hle : a ≤ C * ∫ s in (0 : ℝ)..r, g s / Real.sqrt (r - s)) :
    a ^ (3 : ℕ) ≤ (C ^ (3 : ℕ) * (16 * Real.sqrt T)) * ∫ s in (0 : ℝ)..r, (g s) ^ (3 : ℕ) := by
  have hmeas : AEStronglyMeasurable g (volume.restrict (Ioc 0 r)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr0).mp hg_int).aestronglyMeasurable
  have h_holder := singular_inv_sqrt_holder_upgrade_cube hr0 hrT hg_nonneg hmeas hg_cube_int
  have h_pow :
      a ^ (3 : ℕ) ≤ C ^ (3 : ℕ) * (∫ s in (0 : ℝ)..r, g s / Real.sqrt (r - s)) ^ (3 : ℕ) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ha hle 3
  calc
    a ^ (3 : ℕ)
      ≤ C ^ (3 : ℕ) * (∫ s in (0 : ℝ)..r, g s / Real.sqrt (r - s)) ^ (3 : ℕ) := h_pow
    _ ≤ C ^ (3 : ℕ) * ((16 * Real.sqrt T) * ∫ s in (0 : ℝ)..r, (g s) ^ (3 : ℕ)) :=
      mul_le_mul_of_nonneg_left h_holder (pow_nonneg hC 3)
    _ = (C ^ (3 : ℕ) * (16 * Real.sqrt T)) * ∫ s in (0 : ℝ)..r, (g s) ^ (3 : ℕ) := by ring

/-- **Uniqueness for singular $(t - s)^{-1/2}$ Volterra–Gronwall inequalities**: if a nonnegative,
bounded, interval-integrable function `f : ℝ → ℝ` on `[0, T]` satisfies
`f t ≤ C * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)` for all `t ∈ [0, T]` with `0 ≤ C`, then
`f t = 0` for all `t ∈ [0, T]`. -/
theorem eq_zero_of_le_mul_integral_div_sqrt {T C M : ℝ} (hC : 0 ≤ C)
    {f : ℝ → ℝ}
    (h_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (h_int : IntervalIntegrable f volume 0 T)
    (h_bdd : ∀ t ∈ Icc 0 T, f t ≤ M)
    (h_ineq : ∀ t ∈ Icc 0 T, f t ≤ C * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)) :
    ∀ t ∈ Icc 0 T, f t = 0 := by
  intro t ht
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have h_cube_int := intervalIntegrable_pow_three_of_bounded hT0 h_nonneg h_int h_bdd
  have h_cube_self :
      ∀ r ∈ Icc 0 T, (f r) ^ (3 : ℕ) ≤
        (C ^ (3 : ℕ) * (16 * Real.sqrt T)) * ∫ s in (0 : ℝ)..r, (f s) ^ (3 : ℕ) := fun r hr ↦
    cube_le_of_le_mul_integral_div_sqrt hC (h_nonneg r hr) hr.1 hr.2
      (fun s hs ↦ h_nonneg s (mem_Icc_of_mem_Ioc hr.2 hs))
      (h_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hr.1 hr.2)))
      (h_cube_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hr.1 hr.2)))
      (h_ineq r hr)
  have h_cube_zero := eq_zero_of_self_iterated_integral_le
    (C := C ^ (3 : ℕ) * (16 * Real.sqrt T)) (M := M ^ (3 : ℕ)) (by positivity)
    (fun r hr ↦ pow_nonneg (h_nonneg r hr) 3) h_cube_int
    (fun r hr ↦ pow_le_pow_left₀ (h_nonneg r hr) (h_bdd r hr) 3) h_cube_self t ht
  exact (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp h_cube_zero

/-- Monotone specialization of `eq_zero_of_le_mul_integral_div_sqrt`: a nonnegative monotone
function `f : ℝ → ℝ` on `[0, T]` satisfying
`f t ≤ C * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)` for all `t ∈ [0, T]` with `0 ≤ C` vanishes
identically on `[0, T]`, without separate integrability or boundedness hypotheses. -/
theorem eq_zero_of_le_mul_integral_div_sqrt_of_monotone {T C : ℝ} (hC : 0 ≤ C)
    {f : ℝ → ℝ}
    (h_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (h_mono : MonotoneOn f (Icc 0 T))
    (h_ineq : ∀ t ∈ Icc 0 T, f t ≤ C * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)) :
    ∀ t ∈ Icc 0 T, f t = 0 := by
  intro t ht
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have h_int : IntervalIntegrable f volume 0 T :=
    (h_mono.mono (by rw [uIcc_of_le hT0])).intervalIntegrable
  exact eq_zero_of_le_mul_integral_div_sqrt hC h_nonneg h_int
    (fun s hs ↦ h_mono hs ⟨hT0, le_rfl⟩ hs.2) h_ineq t ht

private lemma integral_mul_pow_div_factorial (β r : ℝ) (k : ℕ) :
    ∫ s in (0 : ℝ)..r, (β * s) ^ k / (k.factorial : ℝ) =
      β ^ k * r ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hrew : (fun s : ℝ ↦ (β * s) ^ k / (k.factorial : ℝ)) =
      fun s : ℝ ↦ (β ^ k / (k.factorial : ℝ)) * s ^ k := by
    ext s; rw [mul_pow]; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero k), sub_zero]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hk1]

/-- Classical integral Gronwall bound for nonnegative interval-integrable functions on `[0, T]`:
if `0 ≤ f t ≤ α + β * ∫ s in (0 : ℝ)..t, f s` for all `t ∈ [0, T]` with `0 ≤ β`, then
`f t ≤ α * Real.exp (β * t)` for all `t ∈ [0, T]`. -/
private lemma le_mul_exp_of_le_add_mul_integral {T α β : ℝ} (hβ : 0 ≤ β)
    {f : ℝ → ℝ}
    (h_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (h_int : IntervalIntegrable f volume 0 T)
    (h_ineq : ∀ t ∈ Icc 0 T, f t ≤ α + β * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc 0 T, f t ≤ α * Real.exp (β * t) := by
  intro t ht
  have h_F_le : ∀ r ∈ Icc 0 T, ∫ s in (0 : ℝ)..r, f s ≤ ∫ s in (0 : ℝ)..T, f s := fun r hr ↦ by
    have h0r := h_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hr.1 hr.2))
    have hrT := h_int.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hr.1 hr.2))
    rw [← intervalIntegral.integral_add_adjacent_intervals h0r hrT]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg hr.2 fun s hs ↦ h_nonneg s ⟨hr.1.trans hs.1, hs.2⟩)
  set M : ℝ := α + β * ∫ s in (0 : ℝ)..T, f s
  have h_bdd : ∀ r ∈ Icc 0 T, f r ≤ M := fun r hr ↦
    (h_ineq r hr).trans (add_le_add_right (mul_le_mul_of_nonneg_left (h_F_le r hr) hβ) α)
  have h_iter : ∀ n : ℕ, ∀ r ∈ Icc 0 T,
      f r ≤ α * (∑ k ∈ Finset.range n, (β * r) ^ k / (k.factorial : ℝ)) +
        M * (β * r) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero => intro r hr; simpa using h_bdd r hr
    | succ n ih =>
      intro r hr
      let rhs : ℝ → ℝ := fun s ↦
        α * (∑ k ∈ Finset.range n, (β * s) ^ k / (k.factorial : ℝ)) +
          M * (β * s) ^ n / (n.factorial : ℝ)
      have h_mono : ∫ s in (0 : ℝ)..r, f s ≤ ∫ s in (0 : ℝ)..r, rhs s :=
        intervalIntegral.integral_mono_on hr.1
          (h_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hr.1 hr.2)))
          ((by dsimp [rhs]; fun_prop : Continuous rhs).intervalIntegrable 0 r)
          fun s hs ↦ ih s ⟨hs.1, hs.2.trans hr.2⟩
      have h_int_rhs :
          β * ∫ s in (0 : ℝ)..r, rhs s =
            α * (∑ k ∈ Finset.range n, (β * r) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
              M * (β * r) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        dsimp [rhs]
        rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous _).intervalIntegrable 0 r)
            ((by fun_prop : Continuous _).intervalIntegrable 0 r),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun k _ ↦
            (by fun_prop : Continuous _).intervalIntegrable 0 r]
        have h2_eval :
            ∫ s in (0 : ℝ)..r, M * (β * s) ^ n / (n.factorial : ℝ) =
              M * (β ^ n * r ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
          have hrew : (fun s : ℝ ↦ M * (β * s) ^ n / (n.factorial : ℝ)) =
              fun s : ℝ ↦ M * ((β * s) ^ n / (n.factorial : ℝ)) := by ext s; ring
          rw [hrew, intervalIntegral.integral_const_mul, integral_mul_pow_div_factorial]
        rw [h2_eval]
        simp_rw [integral_mul_pow_div_factorial]
        rw [mul_add, ← mul_assoc, mul_comm β α, mul_assoc α β, Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow, pow_succ]; ring
        · rw [mul_pow, pow_succ]; ring
      have h_sum_shift :
          α + α * ∑ k ∈ Finset.range n, (β * r) ^ (k + 1) / ((k + 1).factorial : ℝ) =
            α * ∑ k ∈ Finset.range (n + 1), (β * r) ^ k / (k.factorial : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; ring
      calc
        f r ≤ α + β * ∫ s in (0 : ℝ)..r, f s := h_ineq r hr
        _ ≤ α + β * ∫ s in (0 : ℝ)..r, rhs s :=
          add_le_add_right (mul_le_mul_of_nonneg_left h_mono hβ) α
        _ = α * (∑ k ∈ Finset.range (n + 1), (β * r) ^ k / (k.factorial : ℝ)) +
              M * (β * r) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [h_int_rhs, ← add_assoc, h_sum_shift]
  have h_exp :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (β * t) ^ k / (k.factorial : ℝ))
        atTop (𝓝 (Real.exp (β * t))) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (Real.summable_pow_div_factorial (β * t)).hasSum.tendsto_sum_nat
  have h_rem : Tendsto (fun n : ℕ ↦ M * (β * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      (Real.summable_pow_div_factorial (β * t)).tendsto_atTop_zero.const_mul M
  have h_lim := (h_exp.const_mul α).add h_rem
  rw [add_zero] at h_lim
  exact ge_of_tendsto h_lim (Eventually.of_forall fun n ↦ h_iter n t ht)

private lemma add_cube_le_four_mul_add_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (3 : ℕ) ≤ 4 * (a ^ (3 : ℕ) + b ^ (3 : ℕ)) := by
  have hsq : 0 ≤ (a - b) ^ 2 * (a + b) := mul_nonneg (sq_nonneg _) (add_nonneg ha hb)
  nlinarith

private lemma monotoneOn_pow_three {T : ℝ} {f : ℝ → ℝ}
    (h_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t) (h_mono : MonotoneOn f (Icc 0 T)) :
    MonotoneOn (fun s ↦ (f s) ^ (3 : ℕ)) (Icc 0 T) := fun s₁ hs₁ _ hs₂ h12 ↦
  pow_le_pow_left₀ (h_nonneg s₁ hs₁) (h_mono hs₁ hs₂ h12) 3

private lemma intervalIntegrable_of_monotoneOn_sub {T t : ℝ} {f : ℝ → ℝ}
    (h_mono : MonotoneOn f (Icc 0 T)) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable f volume 0 t :=
  (h_mono.mono (by rw [uIcc_of_le ht0]; exact Icc_subset_Icc_right htT)).intervalIntegrable

/-- **Uniform Picard moment bound for singular $(t - s)^{-1/2}$ Volterra recurrences**.
If `K : ℕ → ℝ → ℝ` satisfies `K 0 t = 0`, `0 ≤ K n t`, `MonotoneOn (K n) (Icc 0 T)`, and
`K (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, (A + K n s) / Real.sqrt (t - s)` for all `n : ℕ` and
`t ∈ [0, T]` (with `0 ≤ C`, `0 ≤ A`, `0 ≤ T`), then there exists `B ≥ 0` such that
`K n t ≤ B` for all `n : ℕ` and all `t ∈ [0, T]`. -/
theorem exists_uniform_bound_of_singular_picard_ineq {T C A : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hA : 0 ≤ A)
    {K : ℕ → ℝ → ℝ}
    (h_zero : ∀ t ∈ Icc 0 T, K 0 t = 0)
    (h_nonneg : ∀ n, ∀ t ∈ Icc 0 T, 0 ≤ K n t)
    (h_mono : ∀ n, MonotoneOn (K n) (Icc 0 T))
    (h_step : ∀ n, ∀ t ∈ Icc 0 T,
      K (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, (A + K n s) / Real.sqrt (t - s)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ t ∈ Icc 0 T, K n t ≤ B := by
  set D : ℝ := 4 * (C ^ (3 : ℕ) * (16 * Real.sqrt T))
  have hD : 0 ≤ D := by positivity
  have h_cube_step : ∀ n, ∀ t ∈ Icc 0 T,
      (K (n + 1) t) ^ (3 : ℕ) ≤ D * ∫ s in (0 : ℝ)..t, (A ^ (3 : ℕ) + (K n s) ^ (3 : ℕ)) := by
    intro n t ht
    have hg_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ A + K n s := fun s hs ↦ add_nonneg hA (h_nonneg n s hs)
    have hg_mono : MonotoneOn (fun s ↦ A + K n s) (Icc 0 T) :=
      fun _ hs₁ _ hs₂ h12 ↦ add_le_add_right (h_mono n hs₁ hs₂ h12) A
    have hg_cube_int := intervalIntegrable_of_monotoneOn_sub
      (monotoneOn_pow_three hg_nonneg hg_mono) ht.1 ht.2
    have hKn_cube_int := intervalIntegrable_of_monotoneOn_sub
      (monotoneOn_pow_three (h_nonneg n) (h_mono n)) ht.1 ht.2
    have h_holder := cube_le_of_le_mul_integral_div_sqrt hC (h_nonneg (n + 1) t ht) ht.1 ht.2
      (fun s hs ↦ hg_nonneg s (mem_Icc_of_mem_Ioc ht.2 hs))
      (intervalIntegrable_of_monotoneOn_sub hg_mono ht.1 ht.2) hg_cube_int (h_step n t ht)
    have h_int_le :
        ∫ s in (0 : ℝ)..t, (A + K n s) ^ (3 : ℕ) ≤
          4 * ∫ s in (0 : ℝ)..t, (A ^ (3 : ℕ) + (K n s) ^ (3 : ℕ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht.1 hg_cube_int
        ((intervalIntegrable_const.add hKn_cube_int).const_mul 4) fun s hs ↦
        add_cube_le_four_mul_add_cube hA (h_nonneg n s ⟨hs.1, hs.2.trans ht.2⟩)
    calc
      (K (n + 1) t) ^ (3 : ℕ)
        ≤ (C ^ (3 : ℕ) * (16 * Real.sqrt T)) * ∫ s in (0 : ℝ)..t, (A + K n s) ^ (3 : ℕ) :=
        h_holder
      _ ≤ (C ^ (3 : ℕ) * (16 * Real.sqrt T)) *
            (4 * ∫ s in (0 : ℝ)..t, (A ^ (3 : ℕ) + (K n s) ^ (3 : ℕ))) :=
        mul_le_mul_of_nonneg_left h_int_le (by positivity)
      _ = D * ∫ s in (0 : ℝ)..t, (A ^ (3 : ℕ) + (K n s) ^ (3 : ℕ)) := by dsimp [D]; ring
  set α : ℝ := D * A ^ (3 : ℕ) * T
  have hα : 0 ≤ α := by positivity
  have h_unif_cube : ∀ N : ℕ, ∀ t ∈ Icc 0 T, (K N t) ^ (3 : ℕ) ≤ α * Real.exp (D * T) := by
    intro N t ht
    let Mbar : ℝ → ℝ := fun r ↦
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun n ↦ (K n r) ^ (3 : ℕ))
    have hMbar_nonneg : ∀ r ∈ Icc 0 T, 0 ≤ Mbar r := fun r hr ↦
      (pow_nonneg (h_nonneg 0 r hr) 3).trans
        (Finset.le_sup' (f := fun n ↦ (K n r) ^ (3 : ℕ)) (Finset.mem_range.mpr (Nat.succ_pos N)))
    have hMbar_mono : MonotoneOn Mbar (Icc 0 T) := fun _ hr₁ _ hr₂ h12 ↦
      Finset.sup'_le _ _ fun n hn ↦
        (monotoneOn_pow_three (h_nonneg n) (h_mono n) hr₁ hr₂ h12).trans
          (Finset.le_sup' (f := fun k ↦ (K k _) ^ (3 : ℕ)) hn)
    have hMbar_int := intervalIntegrable_of_monotoneOn_sub hMbar_mono hT le_rfl
    have hMbar_ineq : ∀ r ∈ Icc 0 T, Mbar r ≤ α + D * ∫ s in (0 : ℝ)..r, Mbar s := by
      intro r hr
      refine Finset.sup'_le _ _ fun n hn ↦ ?_
      cases n with
      | zero =>
        rw [h_zero r hr, zero_pow (by norm_num)]
        exact add_nonneg hα (mul_nonneg hD (intervalIntegral.integral_nonneg hr.1 fun s hs ↦
          hMbar_nonneg s ⟨hs.1, hs.2.trans hr.2⟩))
      | succ m =>
        have hm_mem : m ∈ Finset.range (N + 1) :=
          Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp hn))
        have hKm_int := intervalIntegrable_of_monotoneOn_sub
          (monotoneOn_pow_three (h_nonneg m) (h_mono m)) hr.1 hr.2
        have h_int_split :
            ∫ s in (0 : ℝ)..r, (A ^ (3 : ℕ) + (K m s) ^ (3 : ℕ)) =
              A ^ (3 : ℕ) * r + ∫ s in (0 : ℝ)..r, (K m s) ^ (3 : ℕ) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hKm_int,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
        have h_int_le : ∫ s in (0 : ℝ)..r, (K m s) ^ (3 : ℕ) ≤ ∫ s in (0 : ℝ)..r, Mbar s :=
          intervalIntegral.integral_mono_on hr.1 hKm_int
            (hMbar_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hr.1 hr.2)))
            fun s _ ↦ Finset.le_sup' (f := fun k ↦ (K k s) ^ (3 : ℕ)) hm_mem
        calc
          (K (m + 1) r) ^ (3 : ℕ)
            ≤ D * ∫ s in (0 : ℝ)..r, (A ^ (3 : ℕ) + (K m s) ^ (3 : ℕ)) := h_cube_step m r hr
          _ = D * (A ^ (3 : ℕ) * r) + D * ∫ s in (0 : ℝ)..r, (K m s) ^ (3 : ℕ) := by
            rw [h_int_split, mul_add]
          _ ≤ α + D * ∫ s in (0 : ℝ)..r, Mbar s := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left h_int_le hD)
            have hstep : D * (A ^ (3 : ℕ) * r) ≤ D * (A ^ (3 : ℕ) * T) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr.2 (pow_nonneg hA 3)) hD
            linarith [show α = D * (A ^ (3 : ℕ) * T) by dsimp [α]; ring]
    calc
      (K N t) ^ (3 : ℕ) ≤ Mbar t :=
        Finset.le_sup' (f := fun k ↦ (K k t) ^ (3 : ℕ)) (Finset.mem_range.mpr (Nat.lt_succ_self N))
      _ ≤ α * Real.exp (D * t) :=
        le_mul_exp_of_le_add_mul_integral hD hMbar_nonneg hMbar_int hMbar_ineq t ht
      _ ≤ α * Real.exp (D * T) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hD)) hα
  refine ⟨(α * Real.exp (D * T)) ^ (1 / 3 : ℝ), Real.rpow_nonneg (by positivity) _, ?_⟩
  intro n t ht
  have h1 := Real.rpow_le_rpow (pow_nonneg (h_nonneg n t ht) 3) (h_unif_cube n t ht)
    (by positivity : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast (K n t) 3, ← Real.rpow_mul (h_nonneg n t ht)] at h1
  simpa using h1

/-- **Power summability for singular $(t - s)^{-1/2}$ Picard differences**: if `D : ℕ → ℝ → ℝ`
is nonnegative, monotone on `[0, T]` for each `n`, and satisfies
`D (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, D n s / Real.sqrt (t - s)` for all `n : ℕ` and
`t ∈ [0, T]` (with `0 ≤ C` and `0 ≤ T`), then `∑ n, (D n t) ^ θ` converges for every `θ > 0`
and every `t ∈ [0, T]`. -/
theorem summable_rpow_of_singular_picard_diff {T C θ : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hθ : 0 < θ)
    {D : ℕ → ℝ → ℝ}
    (h_nonneg : ∀ n, ∀ t ∈ Icc 0 T, 0 ≤ D n t)
    (h_mono : ∀ n, MonotoneOn (D n) (Icc 0 T))
    (h_step : ∀ n, ∀ t ∈ Icc 0 T,
      D (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, D n s / Real.sqrt (t - s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable (fun n : ℕ ↦ (D n t) ^ θ) := by
  let ϕ : ℕ → ℝ → ℝ := fun n s ↦ (D n s) ^ (3 : ℕ)
  have hϕ_nonneg : ∀ n, ∀ s ∈ Icc 0 T, 0 ≤ ϕ n s := fun n s hs ↦ pow_nonneg (h_nonneg n s hs) 3
  have hϕ_mono : ∀ n, MonotoneOn (ϕ n) (Icc 0 T) := fun n ↦
    monotoneOn_pow_three (h_nonneg n) (h_mono n)
  have hϕ_int : ∀ n, IntervalIntegrable (ϕ n) volume 0 T := fun n ↦
    intervalIntegrable_of_monotoneOn_sub (hϕ_mono n) hT le_rfl
  have hϕ_step : ∀ n, ∀ r ∈ Icc 0 T,
      ϕ (n + 1) r ≤ (C ^ (3 : ℕ) * (16 * Real.sqrt T)) * ∫ s in (0 : ℝ)..r, ϕ n s := fun n r hr ↦
    cube_le_of_le_mul_integral_div_sqrt hC (h_nonneg (n + 1) r hr) hr.1 hr.2
      (fun s hs ↦ h_nonneg n s (mem_Icc_of_mem_Ioc hr.2 hs))
      (intervalIntegrable_of_monotoneOn_sub (h_mono n) hr.1 hr.2)
      ((hϕ_int n).mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hr.1 hr.2)))
      (h_step n r hr)
  have hsum := summable_rpow_of_dalang_iterated_gronwall
    (C := C ^ (3 : ℕ) * (16 * Real.sqrt T)) (M := ϕ 0 T) (θ := θ / 3)
    (by positivity) (hϕ_nonneg 0 T ⟨hT, le_rfl⟩) (by positivity)
    hϕ_nonneg hϕ_int (fun s hs ↦ hϕ_mono 0 hs ⟨hT, le_rfl⟩ hs.2) hϕ_step ht
  refine hsum.congr fun n ↦ ?_
  dsimp [ϕ]
  rw [← Real.rpow_natCast (D n t) 3, ← Real.rpow_mul (h_nonneg n t ht)]
  congr 1; ring

/-- **Square-root summability for singular $(t - s)^{-1/2}$ Picard differences**: under the
hypotheses of `summable_rpow_of_singular_picard_diff`, the series
`∑ n, Real.sqrt (D n T)` converges. -/
theorem summable_sqrt_of_singular_picard_diff {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {D : ℕ → ℝ → ℝ}
    (h_nonneg : ∀ n, ∀ t ∈ Icc 0 T, 0 ≤ D n t)
    (h_mono : ∀ n, MonotoneOn (D n) (Icc 0 T))
    (h_step : ∀ n, ∀ t ∈ Icc 0 T,
      D (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, D n s / Real.sqrt (t - s)) :
    Summable (fun n : ℕ ↦ Real.sqrt (D n T)) := by
  have hsum := summable_rpow_of_singular_picard_diff hT hC (θ := 1 / 2) (by norm_num)
    h_nonneg h_mono h_step ⟨hT, le_rfl⟩
  simpa [Real.sqrt_eq_rpow] using hsum

end SingularVolterraGronwall

end MeasureTheory
