module

public import PaperLib.Probability.ConvexOrder.HigherOrder

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv

/-!
# Expected-Utility Characterizations and Risk Aversion for Higher-Degree Convex Orders

Expected-utility characterizations of `IsWeakNConvexOrder` and `IsNConvexOrder` on `Measure ℝ` via
`(n - 2)`-times continuously differentiable functions whose `(n - 2)`-th derivative is convex (and
monotone for `IsWeakNConvexOrder`), smooth derivative sign criteria, and `n`-th degree risk
aversion (`HasNthDegreeRiskAversion`).

## Main declarations

* `ProbabilityTheory.isWeakNConvexOrder_iff_integral_le_of_contDiff`: `IsWeakNConvexOrder n μ ν`
  holds iff `∫ u ∂μ ≤ ∫ u ∂ν` for every `u ∈ C^{n-2}(ℝ)` with `iteratedDeriv (n - 2) u` monotone
  and convex on `ℝ` (and `μ`-, `ν`-integrable).
* `ProbabilityTheory.isNConvexOrder_iff_integral_le_of_contDiff`: `IsNConvexOrder n μ ν` holds iff
  `∫ u ∂μ ≤ ∫ u ∂ν` for every `u ∈ C^{n-2}(ℝ)` with `iteratedDeriv (n - 2) u` convex on `ℝ` (and
  `μ`-, `ν`-integrable).
* `ProbabilityTheory.HasNthDegreeRiskAversion`,
  `ProbabilityTheory.IsWeakNConvexOrder.integral_le_of_iteratedDeriv_nonneg`,
  `ProbabilityTheory.IsNConvexOrder.integral_le_of_iteratedDeriv_nonneg`,
  `ProbabilityTheory.IsWeakNConvexOrder.integral_le_of_riskAversion`,
  `ProbabilityTheory.IsNConvexOrder.integral_le_of_riskAversion`: `n`-th degree risk aversion
  `(-1) ^ (n + 1) * iteratedDeriv n u x ≥ 0` and smooth expected-utility sufficiency theorems, plus
  nontrivial witnesses `exists_hasNthDegreeRiskAversion` and `exists_not_hasNthDegreeRiskAversion`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Iterated antiderivatives and Taylor polynomial decomposition -/

section AntiderivativeHelpers

private noncomputable def iteratedIntegralZero : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | m + 1, f => fun y ↦ ∫ t in (0 : ℝ)..y, iteratedIntegralZero m f t

private lemma hasDerivAt_iteratedIntegralZero_succ {m : ℕ} {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (iteratedIntegralZero m f) ∧
      ∀ y : ℝ, HasDerivAt (iteratedIntegralZero (m + 1) f) (iteratedIntegralZero m f y) y := by
  induction m with
  | zero =>
    exact ⟨hf, fun y ↦ intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 y)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt⟩
  | succ k ih =>
    have hcont : Continuous (iteratedIntegralZero (k + 1) f) :=
      continuous_iff_continuousAt.mpr fun y ↦ (ih.2 y).continuousAt
    exact ⟨hcont, fun y ↦ intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 y) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt⟩

private lemma abs_le_of_mem_uIcc_zero {t y : ℝ} (ht : t ∈ Set.uIcc 0 y) : |t| ≤ |y| := by
  rcases le_total 0 y with hy | hy
  · rw [Set.uIcc_of_le hy] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg hy]; exact ht.2
  · rw [Set.uIcc_of_ge hy] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos hy]; linarith [ht.1]

private lemma contDiff_callPayoff_pow_succ (x : ℝ) (m : ℕ) :
    ContDiff ℝ m (fun y : ℝ ↦ (callPayoff x y) ^ (m + 1)) ∧
      iteratedDeriv m (fun y : ℝ ↦ (callPayoff x y) ^ (m + 1)) =
        fun y ↦ ((m + 1).factorial : ℝ) * callPayoff x y := by
  induction m with
  | zero =>
    exact ⟨contDiff_zero.mpr (((lipschitzWith_one_callPayoff_right x).continuous).pow 1),
      by ext y; simp⟩
  | succ k ih =>
    have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ (callPayoff x t) ^ (k + 2))
        (((k + 2 : ℕ) : ℝ) * (callPayoff x y) ^ (k + 1)) y := by
      intro y
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · have hev : (fun t : ℝ ↦ (callPayoff x t) ^ (k + 2)) =ᶠ[𝓝 y] fun _ ↦ 0 := by
          filter_upwards [Iio_mem_nhds hlt] with t (ht : t < x)
          rw [callPayoff_of_le ht.le, zero_pow (by positivity)]
        rw [callPayoff_of_le hlt.le, zero_pow (by positivity), mul_zero]
        exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
      · rw [callPayoff_self, zero_pow (by positivity), mul_zero, hasDerivAt_iff_tendsto_slope]
        refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ⟨ε ^ (1 / ((k + 1 : ℕ) : ℝ)),
          Real.rpow_pos_of_pos hε _, fun t _ ht ↦ ?_⟩
        rw [Real.dist_eq] at ht ⊢
        rw [sub_zero, slope_def_field, callPayoff_self, zero_pow (by positivity), sub_zero]
        rcases le_or_gt t y with hty | hyt
        · rw [callPayoff_of_le hty, zero_pow (by positivity), zero_div, abs_zero]; exact hε
        · have hpos : 0 < t - y := sub_pos.mpr hyt
          rw [callPayoff_of_ge hyt.le, pow_succ, mul_div_cancel_right₀ _ hpos.ne',
            abs_of_nonneg (pow_nonneg hpos.le _)]
          rw [abs_of_pos hpos] at ht
          have hp := Real.rpow_lt_rpow hpos.le ht (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
          rwa [Real.rpow_natCast, ← Real.rpow_mul hε.le,
            one_div_mul_cancel (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hp
      · have hev : (fun t : ℝ ↦ (callPayoff x t) ^ (k + 2)) =ᶠ[𝓝 y] fun t ↦ (t - x) ^ (k + 2) := by
          filter_upwards [Ioi_mem_nhds hgt] with t (ht : x < t)
          rw [callPayoff_of_ge ht.le]
        rw [callPayoff_of_ge hgt.le]
        exact (((hasDerivAt_id y).sub_const x).pow (k + 2)).congr_of_eventuallyEq hev
          |>.congr_deriv (by simp)
    have hderiv_eq : deriv (fun t : ℝ ↦ (callPayoff x t) ^ (k + 2)) =
        fun y ↦ ((k + 2 : ℕ) : ℝ) * (callPayoff x y) ^ (k + 1) := funext fun y ↦ (hd y).deriv
    refine ⟨contDiff_succ_iff_deriv.mpr ⟨fun y ↦ (hd y).differentiableAt, by simp,
      hderiv_eq ▸ contDiff_const.mul ih.1⟩, ?_⟩
    rw [iteratedDeriv_succ', hderiv_eq]; ext y
    rw [iteratedDeriv_const_mul_field, ih.2, show k + 1 + 1 = (k + 1).succ from rfl,
      Nat.factorial_succ (k + 1), Nat.cast_mul]; ring

private lemma norm_iteratedIntegralZero_le_of_lipschitz {f : ℝ → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K f) :
    ∀ (m : ℕ) (y : ℝ),
      ‖iteratedIntegralZero m f y‖ ≤ ‖f 0‖ * |y| ^ m + (K : ℝ) * |y| ^ (m + 1)
  | 0, y => by
    simp only [iteratedIntegralZero, pow_zero, mul_one, zero_add, pow_one]
    have hd : ‖f y - f 0‖ ≤ (K : ℝ) * |y| := by
      simpa [Real.dist_eq, Real.norm_eq_abs] using hlip.dist_le_mul y 0
    calc ‖f y‖ = ‖f 0 + (f y - f 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖f 0‖ + ‖f y - f 0‖ := norm_add_le _ _
      _ ≤ ‖f 0‖ + (K : ℝ) * |y| := add_le_add_right hd _
  | m + 1, y => by
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
      (C := ‖f 0‖ * |y| ^ m + (K : ℝ) * |y| ^ (m + 1)) fun t ht ↦ by
        have hty := abs_le_of_mem_uIcc_zero (Set.uIoc_subset_uIcc ht)
        exact (norm_iteratedIntegralZero_le_of_lipschitz hlip m t).trans
          (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hty m)
            (norm_nonneg _)) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg t) hty (m + 1)) (NNReal.coe_nonneg K)))
    rw [sub_zero] at hint
    change ‖∫ t in (0 : ℝ)..y, iteratedIntegralZero m f t‖ ≤ _
    exact hint.trans_eq (by rw [pow_succ, pow_succ]; ring)

private lemma eq_taylor_zero_add_iteratedIntegralZero :
    ∀ (m : ℕ) {u : ℝ → ℝ}, ContDiff ℝ m u → ∀ y : ℝ,
      u y = (∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹ * iteratedDeriv j u 0) * y ^ j) +
        iteratedIntegralZero m (iteratedDeriv m u) y
  | 0, _, _, _ => by simp [iteratedIntegralZero]
  | m + 1, u, hu, y => by
    rw [Nat.cast_add, Nat.cast_one] at hu
    have hu' : ContDiff ℝ m (deriv u) := (contDiff_succ_iff_deriv.mp hu).2.2
    have hdiff : Differentiable ℝ u := (contDiff_succ_iff_deriv.mp hu).1
    have hftc : u y - u 0 = ∫ t in (0 : ℝ)..y, deriv u t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hdiff t).hasDerivAt)
        (hu'.continuous.intervalIntegrable 0 y)).symm
    have hih := eq_taylor_zero_add_iteratedIntegralZero m hu'
    have hpoly_int : ∫ t in (0 : ℝ)..y,
        (∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹ * iteratedDeriv j (deriv u) 0) * t ^ j) =
        ∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹ * iteratedDeriv j (deriv u) 0) *
          (y ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
          HasDerivAt (fun s : ℝ ↦ ∑ j ∈ Finset.range m,
              ((j.factorial : ℝ)⁻¹ * iteratedDeriv j (deriv u) 0) *
                (s ^ (j + 1) / ((j + 1 : ℕ) : ℝ)))
            (∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹ * iteratedDeriv j (deriv u) 0) * t ^ j)
            t := fun t _ ↦ HasDerivAt.fun_sum fun j _ ↦ by
        refine (((hasDerivAt_pow (j + 1) t).div_const ((j + 1 : ℕ) : ℝ)).const_mul _).congr_deriv ?_
        have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp [hj]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 y)]
      simp
    have hrem_cont : Continuous (iteratedIntegralZero m (iteratedDeriv m (deriv u))) :=
      (hasDerivAt_iteratedIntegralZero_succ (m := m) (hu'.continuous_iteratedDeriv' m)).1
    have hsum_ii : IntervalIntegrable (fun t : ℝ ↦ ∑ j ∈ Finset.range m,
        ((j.factorial : ℝ)⁻¹ * iteratedDeriv j (deriv u) 0) * t ^ j) volume 0 y :=
      Continuous.intervalIntegrable (by fun_prop) 0 y
    calc u y = u 0 + ∫ t in (0 : ℝ)..y, deriv u t := by linarith
      _ = u 0 + ∫ t in (0 : ℝ)..y,
            ((∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹ * iteratedDeriv j (deriv u) 0) * t ^ j) +
              iteratedIntegralZero m (iteratedDeriv m (deriv u)) t) := by simp_rw [← hih]
      _ = (u 0 + ∫ t in (0 : ℝ)..y, ∑ j ∈ Finset.range m,
              ((j.factorial : ℝ)⁻¹ * iteratedDeriv j (deriv u) 0) * t ^ j) +
            ∫ t in (0 : ℝ)..y, iteratedIntegralZero m (iteratedDeriv m (deriv u)) t := by
          rw [intervalIntegral.integral_add hsum_ii (hrem_cont.intervalIntegrable 0 y), ← add_assoc]
      _ = (∑ j ∈ Finset.range (m + 1), ((j.factorial : ℝ)⁻¹ * iteratedDeriv j u 0) * y ^ j) +
            iteratedIntegralZero (m + 1) (iteratedDeriv (m + 1) u) y := by
          congr 1
          · rw [hpoly_int, Finset.sum_range_succ']
            simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero,
              pow_zero, mul_one, add_comm (u 0)]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv, div_eq_mul_inv]
            ring
          · rw [iteratedDeriv_succ']; rfl

private lemma iteratedIntegralZero_mono_sign :
    ∀ (m : ℕ) {f g : ℝ → ℝ}, Continuous f → Continuous g → (∀ t : ℝ, f t ≤ g t) →
      ∀ y : ℝ, (0 ≤ y → iteratedIntegralZero m f y ≤ iteratedIntegralZero m g y) ∧
        (y ≤ 0 → (-1 : ℝ) ^ m * iteratedIntegralZero m f y ≤
          (-1 : ℝ) ^ m * iteratedIntegralZero m g y)
  | 0, _, _, _, _, hfg, y => by
    simp only [iteratedIntegralZero, pow_zero, one_mul]; exact ⟨fun _ ↦ hfg y, fun _ ↦ hfg y⟩
  | m + 1, f, g, hf, hg, hfg, y => by
    have hih := iteratedIntegralZero_mono_sign m hf hg hfg
    have hcf := (hasDerivAt_iteratedIntegralZero_succ (m := m) hf).1
    have hcg := (hasDerivAt_iteratedIntegralZero_succ (m := m) hg).1
    refine ⟨fun hy ↦ intervalIntegral.integral_mono_on hy (hcf.intervalIntegrable 0 y)
      (hcg.intervalIntegrable 0 y) fun t ht ↦ (hih t).1 ht.1, fun hy ↦ ?_⟩
    change (-1 : ℝ) ^ (m + 1) * ∫ t in (0 : ℝ)..y, iteratedIntegralZero m f t ≤
      (-1 : ℝ) ^ (m + 1) * ∫ t in (0 : ℝ)..y, iteratedIntegralZero m g t
    rw [intervalIntegral.integral_symm y 0, intervalIntegral.integral_symm y 0,
      mul_neg, mul_neg, show (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) by rw [pow_succ]; ring,
      neg_mul, neg_mul, neg_neg, neg_neg,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hy ((hcf.const_mul _).intervalIntegrable y 0)
      ((hcg.const_mul _).intervalIntegrable y 0) fun t ht ↦ (hih t).2 ht.2

private lemma norm_iteratedIntegralZero_le_of_sandwich {f h g : ℝ → ℝ}
    (hf : Continuous f) (hh : Continuous h) (hg : Continuous g)
    (hfh : ∀ s, f s ≤ h s) (hhg : ∀ s, h s ≤ g s) (m : ℕ) (y : ℝ) :
    ‖iteratedIntegralZero m h y‖ ≤
      ‖iteratedIntegralZero m f y‖ + ‖iteratedIntegralZero m g y‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  rcases le_total 0 y with hy | hy
  · have h1 := (iteratedIntegralZero_mono_sign m hf hh hfh y).1 hy
    have h2 := (iteratedIntegralZero_mono_sign m hh hg hhg y).1 hy
    exact ⟨by linarith [neg_abs_le (iteratedIntegralZero m f y),
        abs_nonneg (iteratedIntegralZero m g y)],
      by linarith [le_abs_self (iteratedIntegralZero m g y),
        abs_nonneg (iteratedIntegralZero m f y)]⟩
  · have h1 := (iteratedIntegralZero_mono_sign m hf hh hfh y).2 hy
    have h2 := (iteratedIntegralZero_mono_sign m hh hg hhg y).2 hy
    have habs_le : |(-1 : ℝ) ^ m * iteratedIntegralZero m h y| ≤
        |(-1 : ℝ) ^ m * iteratedIntegralZero m f y| +
          |(-1 : ℝ) ^ m * iteratedIntegralZero m g y| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le ((-1 : ℝ) ^ m * iteratedIntegralZero m f y),
          abs_nonneg ((-1 : ℝ) ^ m * iteratedIntegralZero m g y)],
        by linarith [le_abs_self ((-1 : ℝ) ^ m * iteratedIntegralZero m g y),
          abs_nonneg ((-1 : ℝ) ^ m * iteratedIntegralZero m f y)]⟩
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habs_le
    exact abs_le.mp habs_le

private lemma iteratedIntegralZero_tendsto_of_monotone_tendsto {f : ℝ → ℝ} (hf : Continuous f)
    {g : ℕ → ℝ → ℝ} (hg_cont : ∀ N, Continuous (g N)) (hg_mono : ∀ x, Monotone (fun N ↦ g N x))
    (hg_lim : ∀ x, Tendsto (fun N ↦ g N x) atTop (𝓝 (f x))) (m : ℕ) (y : ℝ) :
    Tendsto (fun N ↦ iteratedIntegralZero m (g N) y) atTop
      (𝓝 (iteratedIntegralZero m f y)) := by
  have h0N : ∀ N s, g 0 s ≤ g N s := fun N s ↦ hg_mono s (Nat.zero_le N)
  have hNf : ∀ N s, g N s ≤ f s := fun N s ↦
    ge_of_tendsto (hg_lim s) (eventually_atTop.mpr ⟨N, fun _ hNM ↦ hg_mono s hNM⟩)
  induction m generalizing y with
  | zero => exact hg_lim y
  | succ k ih =>
    have hcg : ∀ N, Continuous (iteratedIntegralZero k (g N)) :=
      fun N ↦ (hasDerivAt_iteratedIntegralZero_succ (m := k) (hg_cont N)).1
    have hcf : Continuous (iteratedIntegralZero k f) :=
      (hasDerivAt_iteratedIntegralZero_succ (m := k) hf).1
    obtain ⟨B, hB⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := y)).bddAbove_image
      ((hcg 0).norm.add hcf.norm).continuousOn
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
      (Eventually.of_forall fun N ↦ (hcg N).aestronglyMeasurable) ?_
      intervalIntegrable_const (ae_of_all _ fun t _ ↦ ih t)
    refine Eventually.of_forall fun N ↦ ae_of_all _ fun t (ht : t ∈ Set.uIoc 0 y) ↦ ?_
    exact (norm_iteratedIntegralZero_le_of_sandwich (hg_cont 0) (hg_cont N) hf
      (h0N N) (hNf N) k t).trans (hB ⟨t, Set.uIoc_subset_uIcc ht, rfl⟩)

private lemma integrable_iteratedIntegralZero_of_lipschitz {μ : Measure ℝ} [IsFiniteMeasure μ]
    {m : ℕ} (hμ : Integrable (fun y : ℝ ↦ |y| ^ (m + 1)) μ) {K : ℝ≥0} {f : ℝ → ℝ}
    (hlip : LipschitzWith K f) : Integrable (iteratedIntegralZero m f) μ :=
  (((integrable_abs_pow_of_le (Nat.le_succ m) hμ).const_mul _).add (hμ.const_mul _)).mono'
    ((hasDerivAt_iteratedIntegralZero_succ (m := m) hlip.continuous).1).aestronglyMeasurable
    (ae_of_all _ (norm_iteratedIntegralZero_le_of_lipschitz hlip m))

private lemma iteratedIntegralZero_linear_add {m : ℕ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∀ y : ℝ, iteratedIntegralZero m (fun t ↦ f t + g t) y =
      iteratedIntegralZero m f y + iteratedIntegralZero m g y := by
  induction m with
  | zero => intro _; rfl
  | succ k ih =>
    intro y
    change ∫ t in (0 : ℝ)..y, iteratedIntegralZero k (fun s ↦ f s + g s) t = _
    simp_rw [ih]
    exact intervalIntegral.integral_add
      (((hasDerivAt_iteratedIntegralZero_succ (m := k) hf).1).intervalIntegrable 0 y)
      (((hasDerivAt_iteratedIntegralZero_succ (m := k) hg).1).intervalIntegrable 0 y)

private lemma iteratedIntegralZero_const_mul {m : ℕ} (c : ℝ) {f : ℝ → ℝ} :
    ∀ y : ℝ, iteratedIntegralZero m (fun t ↦ c * f t) y = c * iteratedIntegralZero m f y := by
  induction m with
  | zero => intro _; rfl
  | succ k ih =>
    intro y
    change ∫ t in (0 : ℝ)..y, iteratedIntegralZero k (fun s ↦ c * f s) t = _
    simp_rw [ih]; exact intervalIntegral.integral_const_mul c _

private lemma iteratedIntegralZero_finset_sum {ι : Type*} (s : Finset ι) {m : ℕ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∀ y : ℝ, iteratedIntegralZero m (fun t ↦ ∑ i ∈ s, f i t) y =
      ∑ i ∈ s, iteratedIntegralZero m (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y
    induction m generalizing y with
    | zero => simp [iteratedIntegralZero]
    | succ k ih_m =>
      change ∫ t in (0 : ℝ)..y, iteratedIntegralZero k (fun _ ↦ ∑ i ∈ (∅ : Finset ι), f i _) t = 0
      simp_rw [ih_m]; simp
  | insert a s ha ih =>
    intro y
    simp_rw [Finset.sum_insert ha]
    rw [iteratedIntegralZero_linear_add (hf a (Finset.mem_insert_self a s))
      (continuous_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) y,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) y]

private lemma iteratedIntegralZero_affine :
    ∀ (m : ℕ) (a s y : ℝ), iteratedIntegralZero m (fun t ↦ a + s * t) y =
      a * y ^ m / (m.factorial : ℝ) + s * (y ^ (m + 1) / ((m + 1).factorial : ℝ))
  | 0, a, s, y => by simp [iteratedIntegralZero]
  | m + 1, a, s, y => by
    change ∫ t in (0 : ℝ)..y, iteratedIntegralZero m (fun u ↦ a + s * u) t = _
    simp_rw [iteratedIntegralZero_affine m a s]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun u : ℝ ↦ a * u ^ (m + 1) / ((m + 1).factorial : ℝ) +
            s * (u ^ (m + 2) / ((m + 2).factorial : ℝ)))
          (a * t ^ m / (m.factorial : ℝ) + s * (t ^ (m + 1) / ((m + 1).factorial : ℝ))) t := by
      intro t _
      have hd1 : HasDerivAt (fun u : ℝ ↦ a * u ^ (m + 1) / ((m + 1).factorial : ℝ))
          (a * t ^ m / (m.factorial : ℝ)) t := by
        refine (((hasDerivAt_pow (m + 1) t).const_mul a).div_const
          ((m + 1).factorial : ℝ)).congr_deriv ?_
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp [hm1]
      have hd2 : HasDerivAt (fun u : ℝ ↦ s * (u ^ (m + 2) / ((m + 2).factorial : ℝ)))
          (s * (t ^ (m + 1) / ((m + 1).factorial : ℝ))) t := by
        refine (((hasDerivAt_pow (m + 2) t).div_const
          ((m + 2).factorial : ℝ)).const_mul s).congr_deriv ?_
        have hm2 : ((m : ℝ) + 1 + 1) ≠ 0 := by positivity
        rw [show m + 2 = (m + 1) + 1 from rfl, Nat.factorial_succ (m + 1), Nat.cast_mul]
        push_cast; field_simp [hm2]
      exact hd1.add hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 y)]
    simp [zero_pow (by positivity : m + 1 ≠ 0), zero_pow (by positivity : m + 2 ≠ 0)]

end AntiderivativeHelpers

/-! ### Expected-utility characterizations and higher-degree risk aversion -/

section UtilityCharacterization

private lemma integral_iteratedIntegralZero_callPayoff_le {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) (x : ℝ) :
    ∫ y, iteratedIntegralZero (n - 2) (callPayoff x) y ∂μ ≤
      ∫ y, iteratedIntegralZero (n - 2) (callPayoff x) y ∂ν := by
  have := h.isProbabilityMeasure_left
  have := h.isProbabilityMeasure_right
  have hn := h.two_le
  set m := n - 2
  have hm_eq : m + 1 = n - 1 := by omega
  let W : ℝ → ℝ := fun y ↦ ((m + 1).factorial : ℝ)⁻¹ * (callPayoff x y) ^ (m + 1)
  have hW_cd : ContDiff ℝ m W := contDiff_const.mul (contDiff_callPayoff_pow_succ x m).1
  have hW_der : iteratedDeriv m W = callPayoff x := by
    dsimp only [W]; ext y
    rw [iteratedDeriv_const_mul_field, (contDiff_callPayoff_pow_succ x m).2]
    have hne : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne]
  set P : ℝ → ℝ := fun y ↦ ∑ j ∈ Finset.range m,
    ((j.factorial : ℝ)⁻¹ * iteratedDeriv j W 0) * y ^ j
  have hW_eq : W = fun y ↦ P y + iteratedIntegralZero m (callPayoff x) y := funext fun y ↦ by
    simpa only [hW_der] using eq_taylor_zero_add_iteratedIntegralZero m hW_cd y
  have hint_poly : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
      Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ξ → Integrable P ξ := fun ξ _ hξ ↦
    integrable_finsetSum _ fun j hj ↦
      (integrable_pow_of_integrable_abs_pow (by have := Finset.mem_range.mp hj; omega)
        hξ).const_mul _
  have hint_rem : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
      Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ξ →
      Integrable (iteratedIntegralZero m (callPayoff x)) ξ := fun ξ _ hξ ↦
    integrable_iteratedIntegralZero_of_lipschitz (hm_eq ▸ hξ) (lipschitzWith_one_callPayoff_right x)
  have hpoly_eq : ∫ y, P y ∂μ = ∫ y, P y ∂ν := by
    dsimp only [P]
    rw [integral_finsetSum _ fun j hj ↦ (integrable_pow_of_integrable_abs_pow
          (by have := Finset.mem_range.mp hj; omega) h.integrable_abs_pow_left).const_mul _,
      integral_finsetSum _ fun j hj ↦ (integrable_pow_of_integrable_abs_pow
          (by have := Finset.mem_range.mp hj; omega) h.integrable_abs_pow_right).const_mul _]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rw [h.integral_pow_eq (Nat.pos_of_ne_zero hj0) (by have := Finset.mem_range.mp hj; omega)]
  have hW_le : ∫ y, W y ∂μ ≤ ∫ y, W y ∂ν := by
    dsimp only [W]
    rw [integral_const_mul, integral_const_mul, hm_eq,
      ← integratedSurvival_eq_integral_callPayoff_pow hn h.integrable_abs_pow_left x,
      ← integratedSurvival_eq_integral_callPayoff_pow hn h.integrable_abs_pow_right x]
    exact h.integratedSurvival_le x
  have hsplit_μ : ∫ y, W y ∂μ =
      (∫ y, P y ∂μ) + ∫ y, iteratedIntegralZero m (callPayoff x) y ∂μ := by
    conv_lhs => rw [hW_eq]
    exact integral_add (hint_poly μ h.integrable_abs_pow_left)
      (hint_rem μ h.integrable_abs_pow_left)
  have hsplit_ν : ∫ y, W y ∂ν =
      (∫ y, P y ∂ν) + ∫ y, iteratedIntegralZero m (callPayoff x) y ∂ν := by
    conv_lhs => rw [hW_eq]
    exact integral_add (hint_poly ν h.integrable_abs_pow_right)
      (hint_rem ν h.integrable_abs_pow_right)
  linarith

private lemma weakNConvexOrder_setup_data {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) :
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ 2 ≤ n ∧ (n - 2) + 1 = n - 1 :=
  ⟨h.isProbabilityMeasure_left, h.isProbabilityMeasure_right, h.two_le,
    by have := h.two_le; omega⟩

private lemma integral_iteratedIntegralZero_affine_le_or_eq {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) (a s : ℝ)
    (hs : 0 ≤ s ∨ ∫ y, y ^ (n - 1) ∂μ = ∫ y, y ^ (n - 1) ∂ν) :
    ∫ y, iteratedIntegralZero (n - 2) (fun t ↦ a + s * t) y ∂μ ≤
      ∫ y, iteratedIntegralZero (n - 2) (fun t ↦ a + s * t) y ∂ν := by
  obtain ⟨_, _, hn, hm1⟩ := weakNConvexOrder_setup_data h
  set m := n - 2
  simp_rw [iteratedIntegralZero_affine m a s]
  have hint_c : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
      Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ξ →
      Integrable (fun y : ℝ ↦ a * y ^ m / (m.factorial : ℝ)) ξ := fun ξ _ hξ ↦
    ((integrable_pow_of_integrable_abs_pow (by omega) hξ).const_mul a).div_const _
  have hint_s : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
      Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ξ →
      Integrable (fun y : ℝ ↦ s * (y ^ (m + 1) / ((m + 1).factorial : ℝ))) ξ := fun ξ _ hξ ↦
    ((integrable_pow_of_integrable_abs_pow (by omega) hξ).div_const _).const_mul s
  rw [integral_add (hint_c μ h.integrable_abs_pow_left) (hint_s μ h.integrable_abs_pow_left),
    integral_add (hint_c ν h.integrable_abs_pow_right) (hint_s ν h.integrable_abs_pow_right)]
  have heq_a : ∫ y, a * y ^ m / (m.factorial : ℝ) ∂μ =
      ∫ y, a * y ^ m / (m.factorial : ℝ) ∂ν := by
    rw [integral_div, integral_div, integral_const_mul, integral_const_mul]
    rcases eq_or_ne m 0 with hm0 | hm0
    · simp [hm0]
    · rw [h.integral_pow_eq (Nat.pos_of_ne_zero hm0) le_rfl]
  rw [heq_a]
  refine add_le_add_right ?_ _
  rw [integral_const_mul, integral_const_mul, integral_div, integral_div, hm1]
  rcases hs with hs0 | hm_eq
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h.integral_pow_pred_le (by positivity)) hs0
  · rw [hm_eq]

private lemma integral_iteratedIntegralZero_le_of_lipschitz {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) {K : ℝ≥0} {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith K f)
    (hmode : Monotone f ∨ ∫ y, y ^ (n - 1) ∂μ = ∫ y, y ^ (n - 1) ∂ν) :
    ∫ y, iteratedIntegralZero (n - 2) f y ∂μ ≤
      ∫ y, iteratedIntegralZero (n - 2) f y ∂ν := by
  obtain ⟨_, _, hn, hm1⟩ := weakNConvexOrder_setup_data h
  set m := n - 2
  let hfn : ℕ → ℝ → ℝ := fun N ↦
    callHingeApprox f (-(N + 1 : ℝ)) (1 / (N + 1 : ℝ)) (2 * (N + 1) ^ 2)
  have hδ : ∀ N : ℕ, (0 : ℝ) < 1 / (N + 1 : ℝ) := fun _ ↦ by positivity
  have hfn_lip : ∀ N : ℕ, LipschitzWith K (hfn N) := fun N ↦
    lipschitzWith_callHingeApprox hf_conv hlip (hδ N) (2 * (N + 1) ^ 2)
  have hnode_hi : ∀ N : ℕ, (N : ℝ) + 1 ≤
      secantNode (-((N : ℝ) + 1)) (1 / ((N : ℝ) + 1)) (2 * (N + 1) ^ 2 + 1) := by
    intro N
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hmid : (N : ℝ) + 1 =
        secantNode (-((N : ℝ) + 1)) (1 / ((N : ℝ) + 1)) (2 * (N + 1) ^ 2) := by
      rw [secantNode_apply]; push_cast; field_simp [hpos.ne']; ring
    exact hmid.trans_le (by simp only [secantNode_apply]; push_cast; linarith [hδ N])
  have hfn_le_integral : ∀ N : ℕ,
      ∫ y, iteratedIntegralZero m (hfn N) y ∂μ ≤
        ∫ y, iteratedIntegralZero m (hfn N) y ∂ν := by
    intro N
    set x₀ : ℝ := -(N + 1 : ℝ)
    set δ : ℝ := 1 / (N + 1 : ℝ)
    set M : ℕ := 2 * (N + 1) ^ 2
    have hs_cond : 0 ≤ secantSlope f x₀ δ 0 ∨ ∫ y, y ^ (n - 1) ∂μ = ∫ y, y ^ (n - 1) ∂ν :=
      hmode.imp_left fun hf_mono ↦ by
        rw [secantSlope_apply]
        exact div_nonneg (sub_nonneg.mpr
          (hf_mono (by simp only [secantNode_apply]; push_cast; linarith [hδ N]))) (hδ N).le
    have hslope_nn : ∀ k : ℕ, 0 ≤ secantSlope f x₀ δ (k + 1) - secantSlope f x₀ δ k := by
      intro k
      have hx0 : secantNode x₀ δ k < secantNode x₀ δ (k + 1) := by
        simp only [secantNode_apply]; push_cast; linarith [hδ N]
      have hx1 : secantNode x₀ δ (k + 1) < secantNode x₀ δ (k + 2) := by
        simp only [secantNode_apply]; push_cast; linarith [hδ N]
      have hsec := hf_conv.secant_mono (a := secantNode x₀ δ (k + 1)) (x := secantNode x₀ δ k)
        (y := secantNode x₀ δ (k + 2)) trivial trivial trivial hx0.ne hx1.ne' (hx0.le.trans hx1.le)
      rw [show secantNode x₀ δ k - secantNode x₀ δ (k + 1) = -δ by
          simp only [secantNode_apply]; push_cast; ring,
        show secantNode x₀ δ (k + 2) - secantNode x₀ δ (k + 1) = δ by
          simp only [secantNode_apply]; push_cast; ring, div_neg, ← neg_div, neg_sub] at hsec
      rw [secantSlope_apply, secantSlope_apply]; exact sub_nonneg.mpr hsec
    set a₀ : ℝ := f (secantNode x₀ δ 0) - secantSlope f x₀ δ 0 * secantNode x₀ δ 0
    set s₀ : ℝ := secantSlope f x₀ δ 0
    have hexp : ∀ y : ℝ, iteratedIntegralZero m (hfn N) y =
        iteratedIntegralZero m (fun t ↦ a₀ + s₀ * t) y +
          ∑ k ∈ Finset.range M, (secantSlope f x₀ δ (k + 1) - secantSlope f x₀ δ k) *
            iteratedIntegralZero m (callPayoff (secantNode x₀ δ (k + 1))) y := by
      intro y
      have hfn_eq : hfn N = fun t ↦ (a₀ + s₀ * t) +
          ∑ k ∈ Finset.range M, (secantSlope f x₀ δ (k + 1) - secantSlope f x₀ δ k) *
            callPayoff (secantNode x₀ δ (k + 1)) t := by
        ext t; change callHingeApprox f x₀ δ M t = _
        rw [callHingeApprox_apply, secantLine_apply]; dsimp only [a₀, s₀]; ring
      rw [hfn_eq, iteratedIntegralZero_linear_add (f := fun t ↦ a₀ + s₀ * t) (by fun_prop)
        (continuous_finsetSum _ fun k _ ↦
          ((lipschitzWith_one_callPayoff_right _).continuous).const_mul _) y,
        iteratedIntegralZero_finset_sum _ (fun k _ ↦
          ((lipschitzWith_one_callPayoff_right _).continuous).const_mul _) y]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ iteratedIntegralZero_const_mul _ y)
    simp_rw [hexp]
    have hlip_aff : LipschitzWith ‖s₀‖₊ (fun t : ℝ ↦ a₀ + s₀ * t) :=
      LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
        simp only [Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
        rw [show (a₀ + s₀ * t₁) - (a₀ + s₀ * t₂) = s₀ * (t₁ - t₂) by ring, abs_mul]
    have hμm : Integrable (fun y : ℝ ↦ |y| ^ (m + 1)) μ := hm1 ▸ h.integrable_abs_pow_left
    have hνm : Integrable (fun y : ℝ ↦ |y| ^ (m + 1)) ν := hm1 ▸ h.integrable_abs_pow_right
    have hint_s : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
        Integrable (fun y : ℝ ↦ |y| ^ (m + 1)) ξ →
        Integrable (fun y : ℝ ↦ ∑ k ∈ Finset.range M,
          (secantSlope f x₀ δ (k + 1) - secantSlope f x₀ δ k) *
            iteratedIntegralZero m (callPayoff (secantNode x₀ δ (k + 1))) y) ξ := fun ξ _ hξ ↦
      integrable_finsetSum _ fun _ _ ↦
        (integrable_iteratedIntegralZero_of_lipschitz hξ
          (lipschitzWith_one_callPayoff_right _)).const_mul _
    rw [integral_add (integrable_iteratedIntegralZero_of_lipschitz hμm hlip_aff) (hint_s μ hμm),
      integral_add (integrable_iteratedIntegralZero_of_lipschitz hνm hlip_aff) (hint_s ν hνm)]
    refine add_le_add (integral_iteratedIntegralZero_affine_le_or_eq h a₀ s₀ hs_cond) ?_
    rw [integral_finsetSum _ fun _ _ ↦ (integrable_iteratedIntegralZero_of_lipschitz hμm
          (lipschitzWith_one_callPayoff_right _)).const_mul _,
      integral_finsetSum _ fun _ _ ↦ (integrable_iteratedIntegralZero_of_lipschitz hνm
          (lipschitzWith_one_callPayoff_right _)).const_mul _]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_iteratedIntegralZero_callPayoff_le h _)
      (hslope_nn k)
  have hfn0_bdd : ∀ N : ℕ, ‖hfn N 0‖ ≤ ‖f 0‖ + 2 * (K : ℝ) := by
    intro N
    have herr := abs_callHingeApprox_sub_le hf_conv hlip (hδ N) (y := 0) (by linarith)
      ((by positivity : (0 : ℝ) ≤ (N : ℝ) + 1).trans (hnode_hi N))
    have hd1 : (1 : ℝ) / (N + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : |hfn N 0 - f 0| ≤ 2 * (K : ℝ) := herr.trans (by nlinarith [NNReal.coe_nonneg K])
    linarith [abs_sub_abs_le_abs_sub (hfn N 0) (f 0)]
  have hpt_lim : ∀ y : ℝ,
      Tendsto (fun N ↦ iteratedIntegralZero m (hfn N) y) atTop
        (𝓝 (iteratedIntegralZero m f y)) := by
    intro y
    have hunif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Set.uIcc 0 y, |hfn N t - f t| ≤ ε := by
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max |y| (2 * (K : ℝ) / ε))
      refine ⟨N₀, fun N hN t ht ↦ ?_⟩
      have hN_le : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN
      have ht_abs : |t| < (N : ℝ) + 1 :=
        (abs_le_of_mem_uIcc_zero ht).trans_lt
          ((le_max_left |y| _).trans_lt (hN₀.trans_le (by linarith)))
      have herr := abs_callHingeApprox_sub_le hf_conv hlip (hδ N)
        (by linarith [(abs_lt.mp ht_abs).1]) ((abs_lt.mp ht_abs).2.le.trans (hnode_hi N))
      have hkε : 2 * (K : ℝ) / ε < (N : ℝ) + 1 :=
        (le_max_right |y| _).trans_lt (hN₀.trans_le (by linarith))
      rw [div_lt_iff₀ hε] at hkε
      exact herr.trans (by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith)
    have herr_m : ∀ (k : ℕ) {g₁ g₂ : ℝ → ℝ}, Continuous g₁ → Continuous g₂ →
        ∀ {C : ℝ}, 0 ≤ C → (∀ t ∈ Set.uIcc 0 y, |g₁ t - g₂ t| ≤ C) →
        ∀ t ∈ Set.uIcc 0 y,
          |iteratedIntegralZero k g₁ t - iteratedIntegralZero k g₂ t| ≤ C * |y| ^ k := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _ _ hC t ht; simpa [iteratedIntegralZero] using hC t ht
      | succ d ih =>
        intro g₁ g₂ hg₁ hg₂ C hC0 hC t ht
        have hcg₁ := (hasDerivAt_iteratedIntegralZero_succ (m := d) hg₁).1
        have hcg₂ := (hasDerivAt_iteratedIntegralZero_succ (m := d) hg₂).1
        have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 y := Set.uIcc_subset_uIcc_left ht
        rw [show iteratedIntegralZero (d + 1) g₁ t - iteratedIntegralZero (d + 1) g₂ t =
            ∫ s in (0 : ℝ)..t, (iteratedIntegralZero d g₁ s - iteratedIntegralZero d g₂ s) from
          (intervalIntegral.integral_sub (hcg₁.intervalIntegrable 0 t)
            (hcg₂.intervalIntegrable 0 t)).symm, ← Real.norm_eq_abs]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
          (C := C * |y| ^ d) fun s hs ↦ by
            rw [Real.norm_eq_abs]
            exact ih hg₁ hg₂ hC0 hC s (hsub (Set.uIoc_subset_uIcc hs))
        rw [sub_zero] at hb
        exact hb.trans ((mul_le_mul_of_nonneg_left (abs_le_of_mem_uIcc_zero ht) (mul_nonneg hC0
          (pow_nonneg (abs_nonneg y) d))).trans_eq (by rw [pow_succ, mul_assoc]))
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / (|y| ^ m + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨N₀, hN₀⟩ := hunif η hη
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq]
    refine (herr_m m (hfn_lip N).continuous hlip.continuous hη.le (hN₀ N hN) y
      Set.right_mem_uIcc).trans_lt ?_
    dsimp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
  have hdom_bound : ∀ N y, ‖iteratedIntegralZero m (hfn N) y‖ ≤
      (‖f 0‖ + 2 * (K : ℝ)) * |y| ^ m + (K : ℝ) * |y| ^ (m + 1) := fun N y ↦
    (norm_iteratedIntegralZero_le_of_lipschitz (hfn_lip N) m y).trans
      (add_le_add (mul_le_mul_of_nonneg_right (hfn0_bdd N) (pow_nonneg (abs_nonneg y) m)) le_rfl)
  have h_tend : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
      Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ξ →
      Tendsto (fun N ↦ ∫ y, iteratedIntegralZero m (hfn N) y ∂ξ) atTop
        (𝓝 (∫ y, iteratedIntegralZero m f y ∂ξ)) := fun ξ _ hξ ↦
    tendsto_integral_of_dominated_convergence _
      (fun N ↦ ((hasDerivAt_iteratedIntegralZero_succ (m := m)
        (hfn_lip N).continuous).1).aestronglyMeasurable)
      (((integrable_abs_pow_of_le (by omega) hξ).const_mul _).add
        ((hm1 ▸ hξ : Integrable (fun y : ℝ ↦ |y| ^ (m + 1)) ξ).const_mul _))
      (fun N ↦ ae_of_all _ (hdom_bound N)) (ae_of_all _ hpt_lim)
  exact le_of_tendsto_of_tendsto (h_tend μ h.integrable_abs_pow_left)
    (h_tend ν h.integrable_abs_pow_right) (Eventually.of_forall hfn_le_integral)

private lemma integral_iteratedIntegralZero_le_of_convexOn {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hmode : Monotone f ∨ ∫ y, y ^ (n - 1) ∂μ = ∫ y, y ^ (n - 1) ∂ν)
    (hfμ : Integrable (iteratedIntegralZero (n - 2) f) μ)
    (hfν : Integrable (iteratedIntegralZero (n - 2) f) ν) :
    ∫ y, iteratedIntegralZero (n - 2) f y ∂μ ≤
      ∫ y, iteratedIntegralZero (n - 2) f y ∂ν := by
  obtain ⟨_, _, hn, hm1⟩ := weakNConvexOrder_setup_data h
  set m := n - 2
  have hfc : Continuous f := continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)
  obtain ⟨L, U, hle, hsup⟩ := hf_conv.real_univ_sSup_of_nat_affine_eq hfc.lowerSemicontinuous
  let g : ℕ → ℝ → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ U i + L i x)
  have hg_conv (N : ℕ) : ConvexOn ℝ Set.univ (g N) := convexOn_finset_sup'_affine _ _ U L
  have hg_lip (N : ℕ) : LipschitzWith
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦ ‖L i‖₊) (g N) :=
    lipschitzWith_finset_sup'_affine _ _ U L
  have hg_mono_x (N : ℕ) (hf_mono : Monotone f) : Monotone (g N) := by
    intro x y hxy
    refine (Finset.sup'_le_iff _ _).mpr fun i hi ↦ ?_
    have hL_eq : ∀ t : ℝ, L i t = t * L i 1 := fun t ↦ by simpa using (L i).map_smul t (1 : ℝ)
    have hL_nn : 0 ≤ L i 1 := by
      by_contra hlt; push Not at hlt
      let t : ℝ := min 0 ((f 0 - U i + 1) / L i 1)
      have hle_t : L i t + U i ≤ f t := hle i t
      linarith [hle_t, hf_mono (min_le_left 0 ((f 0 - U i + 1) / L i 1)), hL_eq t,
        (le_div_iff_of_neg hlt).mp (min_le_right 0 ((f 0 - U i + 1) / L i 1))]
    have haff : U i + L i x ≤ U i + L i y := by
      rw [hL_eq x, hL_eq y]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hxy hL_nn) (U i)
    exact haff.trans (Finset.le_sup' (fun j ↦ U j + L j y) hi)
  have hg_le (N : ℕ) (x : ℝ) : g N x ≤ f x :=
    (Finset.sup'_le_iff _ _).mpr fun i _ ↦ by have hix : L i x + U i ≤ f x := hle i x; linarith
  have hg_mono_N (x : ℝ) : Monotone (fun N ↦ g N x) := fun _ _ hMN ↦
    Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hMN 1))
      Finset.nonempty_range_add_one
  have hg_tend (x : ℝ) : Tendsto (fun N ↦ g N x) atTop (𝓝 (f x)) :=
    tendsto_atTop_isLUB (hg_mono_N x)
      ⟨by rintro _ ⟨N, rfl⟩; exact hg_le N x, fun _ hc ↦ by
        rw [← (by simpa only [iSup_apply, Pi.add_apply, Function.const_apply, add_comm (U _)]
          using congrFun hsup x : (⨆ i, U i + L i x) = f x)]
        exact ciSup_le fun i ↦ (Finset.le_sup' (fun j ↦ U j + L j x)
          (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (hc (Set.mem_range_self i))⟩
  have h_tend {ξ : Measure ℝ} [IsProbabilityMeasure ξ]
      (hξ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ξ)
      (hfξ : Integrable (iteratedIntegralZero m f) ξ) :
      Tendsto (fun N ↦ ∫ y, iteratedIntegralZero m (g N) y ∂ξ) atTop
        (𝓝 (∫ y, iteratedIntegralZero m f y ∂ξ)) := by
    have hg0_int : Integrable (iteratedIntegralZero m (g 0)) ξ :=
      integrable_iteratedIntegralZero_of_lipschitz (hm1 ▸ hξ) (hg_lip 0)
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ ‖iteratedIntegralZero m (g 0) y‖ + ‖iteratedIntegralZero m f y‖)
      (fun N ↦ ((hasDerivAt_iteratedIntegralZero_succ (m := m)
        (hg_lip N).continuous).1).aestronglyMeasurable)
      (hg0_int.norm.add hfξ.norm) (fun N ↦ ae_of_all _ fun y ↦
        norm_iteratedIntegralZero_le_of_sandwich (hg_lip 0).continuous (hg_lip N).continuous
          hfc (fun s ↦ hg_mono_N s (Nat.zero_le N)) (hg_le N) m y)
      (ae_of_all _ fun y ↦ iteratedIntegralZero_tendsto_of_monotone_tendsto hfc
        (fun k ↦ (hg_lip k).continuous) hg_mono_N hg_tend m y)
  exact le_of_tendsto_of_tendsto (h_tend h.integrable_abs_pow_left hfμ)
    (h_tend h.integrable_abs_pow_right hfν) (Eventually.of_forall fun N ↦
      integral_iteratedIntegralZero_le_of_lipschitz h (hg_conv N) (hg_lip N)
        (hmode.imp_left (hg_mono_x N)))

private lemma IsWeakNConvexOrder.integral_le_of_contDiff_aux {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) {u : ℝ → ℝ} (hu : ContDiff ℝ (n - 2) u)
    (hconv : ConvexOn ℝ Set.univ (iteratedDeriv (n - 2) u))
    (hmode : Monotone (iteratedDeriv (n - 2) u) ∨
      ∫ y, y ^ (n - 1) ∂μ = ∫ y, y ^ (n - 1) ∂ν)
    (huμ : Integrable u μ) (huν : Integrable u ν) :
    ∫ x, u x ∂μ ≤ ∫ y, u y ∂ν := by
  have := h.isProbabilityMeasure_left
  have := h.isProbabilityMeasure_right
  have hn := h.two_le
  set m := n - 2
  set P : ℝ → ℝ := fun y ↦
    ∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹ * iteratedDeriv j u 0) * y ^ j
  have hu_eq : ∀ y : ℝ, u y = P y + iteratedIntegralZero m (iteratedDeriv m u) y :=
    eq_taylor_zero_add_iteratedIntegralZero m hu
  have hint_P : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
      Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ξ → Integrable P ξ := fun ξ _ hξ ↦
    integrable_finsetSum _ fun j hj ↦
      (integrable_pow_of_integrable_abs_pow (by have := Finset.mem_range.mp hj; omega)
        hξ).const_mul _
  have hint_rem : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
      Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ξ → Integrable u ξ →
      Integrable (iteratedIntegralZero m (iteratedDeriv m u)) ξ := fun ξ _ hξ huξ ↦ by
    have hdiff : (fun y ↦ u y - P y) = iteratedIntegralZero m (iteratedDeriv m u) :=
      funext fun y ↦ by linarith [hu_eq y]
    rw [← hdiff]; exact huξ.sub (hint_P ξ hξ)
  have hP_eq : ∫ y, P y ∂μ = ∫ y, P y ∂ν := by
    dsimp only [P]
    rw [integral_finsetSum _ fun j hj ↦ (integrable_pow_of_integrable_abs_pow
          (by have := Finset.mem_range.mp hj; omega) h.integrable_abs_pow_left).const_mul _,
      integral_finsetSum _ fun j hj ↦ (integrable_pow_of_integrable_abs_pow
          (by have := Finset.mem_range.mp hj; omega) h.integrable_abs_pow_right).const_mul _]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rw [h.integral_pow_eq (Nat.pos_of_ne_zero hj0) (by have := Finset.mem_range.mp hj; omega)]
  have hsplit : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
      Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ξ → Integrable u ξ →
      ∫ y, u y ∂ξ = (∫ y, P y ∂ξ) + ∫ y, iteratedIntegralZero m (iteratedDeriv m u) y ∂ξ :=
    fun ξ _ hξ huξ ↦ by
      conv_lhs => rw [funext hu_eq]
      exact integral_add (hint_P ξ hξ) (hint_rem ξ hξ huξ)
  rw [hsplit μ h.integrable_abs_pow_left huμ, hsplit ν h.integrable_abs_pow_right huν, hP_eq]
  exact add_le_add_right (integral_iteratedIntegralZero_le_of_convexOn h hconv hmode
    (hint_rem μ h.integrable_abs_pow_left huμ) (hint_rem ν h.integrable_abs_pow_right huν)) _

private lemma iteratedDeriv_pow_eq_zero_of_lt {m k : ℕ} (hk : k < m) :
    iteratedDeriv m (fun y : ℝ ↦ y ^ k) = 0 := by
  induction m generalizing k with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ d ih =>
    ext y; rcases k with _ | k'
    · simp [iteratedDeriv_succ']
    · rw [iteratedDeriv_succ', show deriv (fun z : ℝ ↦ z ^ (k' + 1)) =
        fun z : ℝ ↦ ((k' + 1 : ℕ) : ℝ) * z ^ k' from funext fun z ↦ (hasDerivAt_pow _ z).deriv,
        iteratedDeriv_const_mul_field, ih (Nat.lt_of_succ_lt_succ hk)]
      simp

private lemma iteratedDeriv_pow_self (m : ℕ) :
    iteratedDeriv m (fun y : ℝ ↦ y ^ m) = fun _ ↦ (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ d ih =>
    ext y
    rw [iteratedDeriv_succ', show deriv (fun z : ℝ ↦ z ^ (d + 1)) =
        fun z : ℝ ↦ ((d + 1 : ℕ) : ℝ) * z ^ d from funext fun z ↦ (hasDerivAt_pow _ z).deriv,
      iteratedDeriv_const_mul_field, ih, Nat.factorial_succ, Nat.cast_mul]

private lemma iteratedDeriv_pow_succ_self (m : ℕ) :
    iteratedDeriv m (fun y : ℝ ↦ y ^ (m + 1)) = fun y ↦ ((m + 1).factorial : ℝ) * y := by
  induction m with
  | zero => simp
  | succ d ih =>
    ext y
    rw [iteratedDeriv_succ', show deriv (fun z : ℝ ↦ z ^ (d + 2)) =
        fun z : ℝ ↦ ((d + 2 : ℕ) : ℝ) * z ^ (d + 1) from funext fun z ↦ (hasDerivAt_pow _ z).deriv,
      iteratedDeriv_const_mul_field, ih, Nat.factorial_succ (d + 1), Nat.cast_mul]
    ring

/-- Expected-utility characterization of `ProbabilityTheory.IsWeakNConvexOrder`: under `2 ≤ n`,
probability measures `μ, ν` with finite `(n - 1)`-th absolute moment satisfy
`IsWeakNConvexOrder n μ ν` iff `∫ u ∂μ ≤ ∫ u ∂ν` for every `u ∈ C^{n-2}(ℝ)` whose `(n - 2)`-th
derivative is monotone and convex on `ℝ` (and `μ`- and `ν`-integrable). -/
theorem isWeakNConvexOrder_iff_integral_le_of_contDiff {n : ℕ} (hn : 2 ≤ n) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ)
    (hν : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν) :
    IsWeakNConvexOrder n μ ν ↔
      ∀ u : ℝ → ℝ, ContDiff ℝ (n - 2) u → Monotone (iteratedDeriv (n - 2) u) →
        ConvexOn ℝ Set.univ (iteratedDeriv (n - 2) u) →
        Integrable u μ → Integrable u ν → ∫ x, u x ∂μ ≤ ∫ y, u y ∂ν := by
  constructor
  · intro h u hu hmono hconv huμ huν
    exact h.integral_le_of_contDiff_aux hu hconv (Or.inl hmono) huμ huν
  · intro hutil
    refine isWeakNConvexOrder_iff.mpr ⟨hn, inferInstance, inferInstance, hμ, hν,
      fun k hk ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      have hcd_pos : ContDiff ℝ (n - 2) (fun y : ℝ ↦ y ^ k) := (contDiff_id.pow k).of_le le_top
      obtain ⟨c, hc⟩ : ∃ c : ℝ, iteratedDeriv (n - 2) (fun y : ℝ ↦ y ^ k) = fun _ ↦ c := by
        rcases eq_or_lt_of_le hk2 with rfl | hlt
        · exact ⟨((n - 2).factorial : ℝ), iteratedDeriv_pow_self (n - 2)⟩
        · exact ⟨0, iteratedDeriv_pow_eq_zero_of_lt hlt⟩
      have hc_neg : iteratedDeriv (n - 2) (fun y : ℝ ↦ -(y ^ k)) = fun _ ↦ -c := by
        ext y; rw [iteratedDeriv_fun_neg, hc]
      have hint_μ : Integrable (fun y : ℝ ↦ y ^ k) μ :=
        integrable_pow_of_integrable_abs_pow (by omega) hμ
      have hint_ν : Integrable (fun y : ℝ ↦ y ^ k) ν :=
        integrable_pow_of_integrable_abs_pow (by omega) hν
      have hle1 := hutil _ hcd_pos (by rw [hc]; exact monotone_const)
        (by rw [hc]; exact convexOn_const c convex_univ) hint_μ hint_ν
      have hle2 := hutil _ hcd_pos.neg (by rw [hc_neg]; exact monotone_const)
        (by rw [hc_neg]; exact convexOn_const (-c) convex_univ) hint_μ.neg hint_ν.neg
      rw [integral_neg, integral_neg, neg_le_neg_iff] at hle2
      exact le_antisymm hle1 hle2
    · set m := n - 2
      have hm_eq : m + 1 = n - 1 := by omega
      let W : ℝ → ℝ := fun y ↦ ((n - 1).factorial : ℝ)⁻¹ * (callPayoff x y) ^ (n - 1)
      have hW_cd : ContDiff ℝ m W := by
        dsimp only [W]; rw [← hm_eq]; exact contDiff_const.mul (contDiff_callPayoff_pow_succ x m).1
      have hW_der : iteratedDeriv m W = callPayoff x := by
        dsimp only [W]; ext y
        rw [← hm_eq, iteratedDeriv_const_mul_field, (contDiff_callPayoff_pow_succ x m).2]
        have hne : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hne]
      have hW_mono : Monotone (iteratedDeriv m W) := by
        rw [hW_der]; exact fun _ _ hy ↦ by
          rw [callPayoff_apply, callPayoff_apply]; exact max_le_max (sub_le_sub_right hy x) le_rfl
      have hle := hutil W hW_cd hW_mono (by rw [hW_der]; exact convexOn_callPayoff_right x)
        ((integrable_callPayoff_pow_of_integrable_abs_pow le_rfl hμ x).const_mul _)
        ((integrable_callPayoff_pow_of_integrable_abs_pow le_rfl hν x).const_mul _)
      dsimp only [W] at hle
      rwa [integral_const_mul, integral_const_mul,
        ← integratedSurvival_eq_integral_callPayoff_pow hn hμ x,
        ← integratedSurvival_eq_integral_callPayoff_pow hn hν x] at hle

/-- Expected-utility characterization of `ProbabilityTheory.IsNConvexOrder`: under `2 ≤ n`,
probability measures `μ, ν` with finite `(n - 1)`-th absolute moment satisfy `IsNConvexOrder n μ ν`
iff `∫ u ∂μ ≤ ∫ u ∂ν` for every `u ∈ C^{n-2}(ℝ)` whose `(n - 2)`-th derivative is convex on `ℝ`
(and `μ`- and `ν`-integrable). -/
theorem isNConvexOrder_iff_integral_le_of_contDiff {n : ℕ} (hn : 2 ≤ n) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ)
    (hν : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν) :
    IsNConvexOrder n μ ν ↔
      ∀ u : ℝ → ℝ, ContDiff ℝ (n - 2) u → ConvexOn ℝ Set.univ (iteratedDeriv (n - 2) u) →
        Integrable u μ → Integrable u ν → ∫ x, u x ∂μ ≤ ∫ y, u y ∂ν := by
  constructor
  · intro h u hu hconv huμ huν
    exact h.isWeakNConvexOrder.integral_le_of_contDiff_aux hu hconv
      (Or.inr h.integral_pow_pred_eq) huμ huν
  · intro hutil
    refine isNConvexOrder_iff.mpr ⟨(isWeakNConvexOrder_iff_integral_le_of_contDiff hn hμ hν).mpr
        fun u hu _ hconv huμ huν ↦ hutil u hu hconv huμ huν, ?_⟩
    have hm1 : n - 2 + 1 = n - 1 := by omega
    have hcd_pos : ContDiff ℝ (n - 2) (fun y : ℝ ↦ y ^ (n - 1)) :=
      (contDiff_id.pow (n - 1)).of_le le_top
    have hder_pos : iteratedDeriv (n - 2) (fun y : ℝ ↦ y ^ (n - 1)) =
        fun y ↦ ((n - 1).factorial : ℝ) * y := by
      rw [← hm1]; exact iteratedDeriv_pow_succ_self (n - 2)
    have hder_neg : iteratedDeriv (n - 2) (fun y : ℝ ↦ -(y ^ (n - 1))) =
        fun y ↦ -(((n - 1).factorial : ℝ) * y) := by
      ext y; rw [iteratedDeriv_fun_neg, hder_pos]
    have hconv_pos : ConvexOn ℝ Set.univ (iteratedDeriv (n - 2) (fun y : ℝ ↦ y ^ (n - 1))) := by
      rw [hder_pos]
      exact (LinearMap.mul ℝ ℝ ((n - 1).factorial : ℝ)).convexOn convex_univ |>.congr
        fun _ _ ↦ by simp [mul_comm]
    have hconv_neg :
        ConvexOn ℝ Set.univ (iteratedDeriv (n - 2) (fun y : ℝ ↦ -(y ^ (n - 1)))) := by
      rw [hder_neg]
      exact (LinearMap.mul ℝ ℝ (-((n - 1).factorial : ℝ))).convexOn convex_univ |>.congr
        fun _ _ ↦ by simp [mul_comm]
    have hint_μ : Integrable (fun y : ℝ ↦ y ^ (n - 1)) μ :=
      integrable_pow_of_integrable_abs_pow le_rfl hμ
    have hint_ν : Integrable (fun y : ℝ ↦ y ^ (n - 1)) ν :=
      integrable_pow_of_integrable_abs_pow le_rfl hν
    have hle1 := hutil _ hcd_pos hconv_pos hint_μ hint_ν
    have hle2 := hutil _ hcd_pos.neg hconv_neg hint_μ.neg hint_ν.neg
    rw [integral_neg, integral_neg, neg_le_neg_iff] at hle2
    exact le_antisymm hle1 hle2

/-- A utility function `u : ℝ → ℝ` has **`n`-th degree risk aversion** if
`0 ≤ (-1) ^ (n + 1) * iteratedDeriv n u x` for every `x : ℝ`. -/
def HasNthDegreeRiskAversion (n : ℕ) (u : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ (-1 : ℝ) ^ (n + 1) * iteratedDeriv n u x

/-- Definitional unfolding of `ProbabilityTheory.HasNthDegreeRiskAversion`. -/
lemma hasNthDegreeRiskAversion_def (n : ℕ) (u : ℝ → ℝ) :
    HasNthDegreeRiskAversion n u = ∀ x : ℝ, 0 ≤ (-1 : ℝ) ^ (n + 1) * iteratedDeriv n u x := by
  rfl

/-- Logical unfolding of `ProbabilityTheory.HasNthDegreeRiskAversion`. -/
@[simp, grind =]
lemma hasNthDegreeRiskAversion_iff {n : ℕ} {u : ℝ → ℝ} :
    HasNthDegreeRiskAversion n u ↔ ∀ x : ℝ, 0 ≤ (-1 : ℝ) ^ (n + 1) * iteratedDeriv n u x :=
  .rfl

private lemma iteratedDeriv_comp_iteratedDeriv :
    ∀ (k m : ℕ) (f : ℝ → ℝ), iteratedDeriv k (iteratedDeriv m f) = iteratedDeriv (k + m) f
  | 0, _, _ => by simp
  | k + 1, m, f => by
    rw [iteratedDeriv_succ, iteratedDeriv_comp_iteratedDeriv k m f,
      show k + 1 + m = (k + m) + 1 by omega, iteratedDeriv_succ]

private lemma contDiff_two_iteratedDeriv {m : ℕ} {u : ℝ → ℝ} (hu : ContDiff ℝ (m + 2 : ℕ) u) :
    ContDiff ℝ (2 : ℕ) (iteratedDeriv m u) := by
  rw [contDiff_nat_iff_iteratedDeriv] at hu ⊢
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [iteratedDeriv_comp_iteratedDeriv]; exact hu.1 (k + m) (by omega)
  · rw [iteratedDeriv_comp_iteratedDeriv]; exact hu.2 (k + m) (by omega)

private lemma convexOn_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ) f)
    (h2 : ∀ x : ℝ, 0 ≤ iteratedDeriv 2 f x) : ConvexOn ℝ Set.univ f := by
  have hd1 : Differentiable ℝ f := (hf.of_le (by norm_num)).differentiable one_ne_zero
  have hd2 : Differentiable ℝ (deriv f) := by
    have hf' : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) f := hf
    rw [Nat.cast_add, Nat.cast_one] at hf'
    exact ((contDiff_succ_iff_deriv.mp hf').2.2).differentiable one_ne_zero
  exact convexOn_of_deriv2_nonneg' convex_univ
    (fun _ _ ↦ hd1.differentiableAt.differentiableWithinAt)
    (fun _ _ ↦ hd2.differentiableAt.differentiableWithinAt)
    fun x _ ↦ by simpa [iteratedDeriv_succ'] using h2 x

private lemma monotone_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ) f)
    (h1 : ∀ x : ℝ, 0 ≤ iteratedDeriv 1 f x) : Monotone f :=
  monotone_of_deriv_nonneg ((hf.of_le (by norm_num)).differentiable one_ne_zero)
    fun x ↦ by simpa [iteratedDeriv_one] using h1 x

/-- Smooth sufficient condition for `IsWeakNConvexOrder`: if `u ∈ C^n(ℝ)` has
`0 ≤ iteratedDeriv (n - 1) u` and `0 ≤ iteratedDeriv n u`, then `∫ u ∂μ ≤ ∫ u ∂ν`. -/
theorem IsWeakNConvexOrder.integral_le_of_iteratedDeriv_nonneg {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) {u : ℝ → ℝ} (hu : ContDiff ℝ n u)
    (h1 : ∀ x : ℝ, 0 ≤ iteratedDeriv (n - 1) u x) (h2 : ∀ x : ℝ, 0 ≤ iteratedDeriv n u x)
    (huμ : Integrable u μ) (huν : Integrable u ν) :
    ∫ x, u x ∂μ ≤ ∫ y, u y ∂ν := by
  have := h.isProbabilityMeasure_left
  have := h.isProbabilityMeasure_right
  have hn := h.two_le
  have hmn : n - 2 + 2 = n := by omega
  have hu2 : ContDiff ℝ (2 : ℕ) (iteratedDeriv (n - 2) u) :=
    contDiff_two_iteratedDeriv (hmn.symm ▸ hu)
  have h1' : ∀ x : ℝ, 0 ≤ iteratedDeriv 1 (iteratedDeriv (n - 2) u) x := fun x ↦ by
    rw [iteratedDeriv_comp_iteratedDeriv]; simpa [show 1 + (n - 2) = n - 1 by omega] using h1 x
  have h2' : ∀ x : ℝ, 0 ≤ iteratedDeriv 2 (iteratedDeriv (n - 2) u) x := fun x ↦ by
    rw [iteratedDeriv_comp_iteratedDeriv]; simpa [show 2 + (n - 2) = n by omega] using h2 x
  have hu_sub : ContDiff ℝ (n - 2 : ℕ) u :=
    hu.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.sub_le n 2)))
  exact ((isWeakNConvexOrder_iff_integral_le_of_contDiff hn h.integrable_abs_pow_left
    h.integrable_abs_pow_right).mp h) u hu_sub
    (monotone_of_contDiff_two hu2 h1') (convexOn_of_contDiff_two hu2 h2') huμ huν

/-- Smooth sufficient condition for `IsNConvexOrder`: if `u ∈ C^n(ℝ)` has `0 ≤ iteratedDeriv n u`,
then `∫ u ∂μ ≤ ∫ u ∂ν`. -/
theorem IsNConvexOrder.integral_le_of_iteratedDeriv_nonneg {n : ℕ} {μ ν : Measure ℝ}
    (h : IsNConvexOrder n μ ν) {u : ℝ → ℝ} (hu : ContDiff ℝ n u)
    (h2 : ∀ x : ℝ, 0 ≤ iteratedDeriv n u x) (huμ : Integrable u μ) (huν : Integrable u ν) :
    ∫ x, u x ∂μ ≤ ∫ y, u y ∂ν := by
  have := h.isProbabilityMeasure_left
  have := h.isProbabilityMeasure_right
  have hn := h.two_le
  have hmn : n - 2 + 2 = n := by omega
  have hu2 : ContDiff ℝ (2 : ℕ) (iteratedDeriv (n - 2) u) :=
    contDiff_two_iteratedDeriv (hmn.symm ▸ hu)
  have h2' : ∀ x : ℝ, 0 ≤ iteratedDeriv 2 (iteratedDeriv (n - 2) u) x := fun x ↦ by
    rw [iteratedDeriv_comp_iteratedDeriv]; simpa [show 2 + (n - 2) = n by omega] using h2 x
  have hu_sub : ContDiff ℝ (n - 2 : ℕ) u :=
    hu.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.sub_le n 2)))
  exact ((isNConvexOrder_iff_integral_le_of_contDiff hn h.integrable_abs_pow_left
    h.integrable_abs_pow_right).mp h) u hu_sub (convexOn_of_contDiff_two hu2 h2') huμ huν

/-- Expected-utility risk-aversion preference for `IsWeakNConvexOrder`: if losses `μ` and `ν`
satisfy `IsWeakNConvexOrder n μ ν` and `u ∈ C^n(ℝ)` has `(n - 1)`-th and `n`-th degree risk
aversion (`0 ≤ (-1) ^ (k + 1) * iteratedDeriv k u x` for `k ∈ {n - 1, n}`), then for every initial
wealth `w : ℝ`, `∫ y, u (w - y) ∂ν ≤ ∫ y, u (w - y) ∂μ`. -/
theorem IsWeakNConvexOrder.integral_le_of_riskAversion {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) {u : ℝ → ℝ} (hu : ContDiff ℝ n u)
    (h1 : HasNthDegreeRiskAversion (n - 1) u) (h2 : HasNthDegreeRiskAversion n u) (w : ℝ)
    (huμ : Integrable (fun y : ℝ ↦ u (w - y)) μ) (huν : Integrable (fun y : ℝ ↦ u (w - y)) ν) :
    ∫ y, u (w - y) ∂ν ≤ ∫ y, u (w - y) ∂μ := by
  let g : ℝ → ℝ := fun y ↦ -(u (w - y))
  have hg_cd : ContDiff ℝ n g := (hu.comp (contDiff_const.sub contDiff_id)).neg
  have hg_der : ∀ k : ℕ, ∀ y : ℝ,
      iteratedDeriv k g y = (-1 : ℝ) ^ (k + 1) * iteratedDeriv k u (w - y) := fun k y ↦ by
    dsimp only [g]
    rw [iteratedDeriv_fun_neg, iteratedDeriv_comp_const_sub]
    dsimp only; rw [smul_eq_mul, pow_succ']; ring
  have hle := h.integral_le_of_iteratedDeriv_nonneg hg_cd
    (fun y ↦ by rw [hg_der]; exact h1 (w - y)) (fun y ↦ by rw [hg_der]; exact h2 (w - y))
    huμ.neg huν.neg
  dsimp only [g] at hle
  rwa [integral_neg, integral_neg, neg_le_neg_iff] at hle

/-- Expected-utility risk-aversion preference for `IsNConvexOrder`: if losses `μ` and `ν` satisfy
`IsNConvexOrder n μ ν` and `u ∈ C^n(ℝ)` has `n`-th degree risk aversion
(`0 ≤ (-1) ^ (n + 1) * iteratedDeriv n u x`), then for every initial wealth `w : ℝ`,
`∫ y, u (w - y) ∂ν ≤ ∫ y, u (w - y) ∂μ`. -/
theorem IsNConvexOrder.integral_le_of_riskAversion {n : ℕ} {μ ν : Measure ℝ}
    (h : IsNConvexOrder n μ ν) {u : ℝ → ℝ} (hu : ContDiff ℝ n u)
    (h2 : HasNthDegreeRiskAversion n u) (w : ℝ)
    (huμ : Integrable (fun y : ℝ ↦ u (w - y)) μ) (huν : Integrable (fun y : ℝ ↦ u (w - y)) ν) :
    ∫ y, u (w - y) ∂ν ≤ ∫ y, u (w - y) ∂μ := by
  let g : ℝ → ℝ := fun y ↦ -(u (w - y))
  have hg_cd : ContDiff ℝ n g := (hu.comp (contDiff_const.sub contDiff_id)).neg
  have hg_der : ∀ y : ℝ,
      iteratedDeriv n g y = (-1 : ℝ) ^ (n + 1) * iteratedDeriv n u (w - y) := fun y ↦ by
    dsimp only [g]
    rw [iteratedDeriv_fun_neg, iteratedDeriv_comp_const_sub]
    dsimp only; rw [smul_eq_mul, pow_succ']; ring
  have hle := h.integral_le_of_iteratedDeriv_nonneg hg_cd
    (fun y ↦ by rw [hg_der]; exact h2 (w - y)) huμ.neg huν.neg
  dsimp only [g] at hle
  rwa [integral_neg, integral_neg, neg_le_neg_iff] at hle

/-- Non-vacuity witness for `HasNthDegreeRiskAversion`: for every `1 ≤ n`, the non-constant smooth
monomial `u(x) = (-1) ^ (n + 1) * x ^ n` satisfies `HasNthDegreeRiskAversion n u`. -/
theorem exists_hasNthDegreeRiskAversion (n : ℕ) (hn : 1 ≤ n) :
    ∃ u : ℝ → ℝ, ContDiff ℝ n u ∧ (∃ x y : ℝ, u x ≠ u y) ∧ HasNthDegreeRiskAversion n u := by
  refine ⟨fun x ↦ (-1 : ℝ) ^ (n + 1) * x ^ n, contDiff_const.mul (contDiff_id.pow n),
    ⟨0, 1, ?_⟩, fun x ↦ ?_⟩
  · dsimp only
    rw [zero_pow (by omega), mul_zero, one_pow, mul_one]
    exact Ne.symm (pow_ne_zero _ (by norm_num))
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_self n]
    have hsq : (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ)) =
        ((-1 : ℝ) ^ (n + 1)) ^ 2 * (n.factorial : ℝ) := by ring
    rw [hsq]
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Non-tautology witness for `HasNthDegreeRiskAversion`: for every `n : ℕ`, the smooth monomial
`u(x) = (-1) ^ n * x ^ n` violates `HasNthDegreeRiskAversion n u`. -/
theorem exists_not_hasNthDegreeRiskAversion (n : ℕ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ n u ∧ ¬ HasNthDegreeRiskAversion n u := by
  refine ⟨fun x ↦ (-1 : ℝ) ^ n * x ^ n, contDiff_const.mul (contDiff_id.pow n), fun h ↦ ?_⟩
  have h0 := h 0
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_self n] at h0
  have hneg : (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ n * (n.factorial : ℝ)) = -(n.factorial : ℝ) := by
    rw [pow_succ']
    have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination -(n.factorial : ℝ) * h1
  rw [hneg] at h0
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  linarith

end UtilityCharacterization

end ProbabilityTheory
