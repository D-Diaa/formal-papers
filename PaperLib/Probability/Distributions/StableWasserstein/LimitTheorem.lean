module

public import PaperLib.Probability.Distributions.StableWasserstein.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.PDF

/-!
# Stable Limit Theorems at Finite Critical Wasserstein Distance

This module proves small-frequency characteristic-function expansions and generalized central limit
theorems for probability laws `μ` on `ℝ` lying at finite `α`-Wasserstein distance from a symmetric
`α`-stable law `TauCeti.Probability.stableMeasure α 0 s m`:

1. **Trigonometric remainders and truncated stable layer-cake bounds**:
   global modulus bounds `‖exp (x * I) - 1‖ ≤ min 2 |x|`,
   `‖exp (x * I) - 1 - x * I‖ ≤ x ^ 2`, and `‖exp (x * I) - 1 - x * I‖ ≤ 3 * |x| ^ α`
   (`α ∈ (1, 2)`), together with the super-critical moment bound
   `∫ y, min 2 |u * y| ^ q ∂(stableMeasure α 0 s 0) ≤ C * |u| ^ α` for every `q > α`.
2. **Small-frequency characteristic-function expansion (`1 < α < 2`)**:
   if `wassersteinEDist (ENNReal.ofReal α) μ (stableMeasure α 0 s m) < ⊤` with `0 < s`, then
   centering `μ₀ = μ.map (fun x ↦ x - ∫ y, y ∂μ)` satisfies
   `(charFun μ₀ u - charFun (stableMeasure α 0 s 0) u) / |u| ^ α → 0` along `𝓝[≠] 0`, proved via
   the monotone quantile coupling `(X*, Y*)`, dominated convergence on
   `exp (i u Y₀) * (exp (i u Δ₀) - 1 - i u Δ₀)`, and truncation plus `(L^q, L^α)` Hölder duality
   (`q = α / (α - 1) > α`) on `(exp (i u Y₀) - 1) * (i u Δ₀)`.
3. **Stable limit theorem, Pólya uniform CDF convergence, and Gaussian `α = 2` counterpart**:
   convergence in distribution of `((n : ℝ) ^ (1 / α))⁻¹ * (S_n - n * μ_X)` to
   `stableMeasure α 0 s 0` (preserving the exact scale `s`), uniform `sSup` CDF convergence on `ℝ`,
   and the `α = 2` boundary theorem where `wassersteinEDist 2 μ (stableMeasure 2 0 s m) < ⊤`
   yields `(√(n : ℝ))⁻¹ * (S_n - n * μ_X) → gaussianReal 0 ⟨Var[id; μ], ...⟩`.
4. **Non-vacuity witness (`perturbedStableMeasure`)**:
   the nonlinearly perturbed law `(stableMeasure α 0 s m).map (fun y ↦ y + Real.sin y + 2)` lies at
   Wasserstein distance at most `3` from `stableMeasure α 0 s m` for every exponent, is strictly
   distinct from `stableMeasure α 0 s m` with infinite `α`-th moment for `1 < α < 2` and `0 < s`,
   and satisfies all hypotheses of both limit theorems.

## Main declarations

* `PaperLib.ProbabilityTheory.norm_exp_mul_I_sub_one_le_min`,
  `PaperLib.ProbabilityTheory.norm_exp_mul_I_sub_one_sub_le_sq`,
  `PaperLib.ProbabilityTheory.norm_exp_mul_I_sub_one_sub_le_three_mul_rpow`,
  `PaperLib.ProbabilityTheory.exists_integral_min_two_abs_mul_rpow_le_stableMeasure`: trigonometric
  and truncated stable layer-cake estimates.
* `PaperLib.ProbabilityTheory.tendsto_charFun_sub_stable_div_rpow_zero`,
  `PaperLib.ProbabilityTheory.isLittleO_charFun_sub_stable_rpow`: small-frequency
  characteristic-function comparison at critical `W_α` distance.
* `PaperLib.ProbabilityTheory` stable limit theorems:
  - `tendsto_probabilityMeasure_inv_rpow_sum_sub_of_wassersteinEDist_lt_top`,
  - `tendstoInDistribution_inv_rpow_sum_sub_of_wassersteinEDist_lt_top`,
  - `tendsto_sSup_abs_cdf_inv_rpow_sum_sub_of_wassersteinEDist_lt_top`,
  - `tendstoInDistribution_inv_sqrt_sum_sub_of_wassersteinEDist_two_lt_top`:
  generalized `α`-stable central limit theorem, Pólya uniform CDF convergence, and `α = 2`
  Gaussian boundary limit theorem.
* `PaperLib.ProbabilityTheory.perturbedStableMeasure`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_perturbedStableMeasure_le`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_perturbedStableMeasure_lt_top`,
  `PaperLib.ProbabilityTheory.not_integrable_abs_rpow_perturbedStableMeasure`,
  `PaperLib.ProbabilityTheory.perturbedStableMeasure_ne_stableMeasure`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_inv_rpow_sum_sub_perturbedStableMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_sSup_abs_cdf_inv_rpow_sum_sub_perturbedStableMeasure`:
  nonlinearly perturbed stable law and canonical i.i.d. instantiations.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Trigonometric Remainders and Truncated Stable Layer-Cake Bound -/

private lemma one_sub_cos_eq_two_mul_sin_half_sq (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h1 : Real.cos x = Real.cos (2 * (x / 2)) := by ring_nf
  rw [h1, Real.cos_two_mul', Real.cos_sq']
  ring

private lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  rw [one_sub_cos_eq_two_mul_sin_half_sq]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

private lemma one_sub_cos_le_abs (x : ℝ) : 1 - Real.cos x ≤ |x| := by
  rw [one_sub_cos_eq_two_mul_sin_half_sq, ← sq_abs (Real.sin (x / 2)), sq]
  have h1 : |Real.sin (x / 2)| ≤ 1 := Real.abs_sin_le_one (x / 2)
  have h2 : |Real.sin (x / 2)| ≤ |x| / 2 := by
    simpa only [abs_div, Nat.abs_ofNat] using (Real.abs_sin_le_abs (x := x / 2))
  linarith [mul_le_mul h1 h2 (abs_nonneg _) zero_le_one]

private lemma abs_sin_sub_le_sq_div_two (x : ℝ) : |Real.sin x - x| ≤ x ^ 2 / 2 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |Real.sin y - y| ≤ y ^ 2 / 2 := fun y hy ↦ by
    have hcont1 : Continuous (fun t : ℝ ↦ 1 - Real.cos t) := by fun_prop
    have hcont2 : Continuous (fun t : ℝ ↦ t) := continuous_id
    have hprim1 : ∫ t in (0 : ℝ)..y, (1 - Real.cos t) = y - Real.sin y := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) y,
          HasDerivAt (fun s : ℝ ↦ s - Real.sin s) (1 - Real.cos t) t :=
        fun t _ ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont1.intervalIntegrable _ _)]
      simp
    have hprim2 : ∫ t in (0 : ℝ)..y, t = y ^ 2 / 2 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) y, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦ by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont2.intervalIntegrable _ _)]
      simp
    have h0 : 0 ≤ y - Real.sin y := by
      rw [← hprim1]
      exact intervalIntegral.integral_nonneg hy fun t _ ↦ by linarith [Real.cos_le_one t]
    have hle : y - Real.sin y ≤ y ^ 2 / 2 := by
      rw [← hprim1, ← hprim2]
      exact intervalIntegral.integral_mono_on hy (hcont1.intervalIntegrable _ _)
        (hcont2.intervalIntegrable _ _) fun t ht ↦ by
          simpa only [abs_of_nonneg ht.1] using one_sub_cos_le_abs t
    rw [abs_sub_comm, abs_of_nonneg h0]
    exact hle
  rcases le_or_gt 0 x with hx | hx
  · exact hnonneg x hx
  · have hneg := hnonneg (-x) (neg_nonneg.mpr hx.le)
    have heq : Real.sin (-x) - (-x) = -(Real.sin x - x) := by rw [Real.sin_neg]; ring
    rwa [heq, abs_neg, even_two.neg_pow] at hneg

/-- Global modulus bound on `exp (x * I) - 1`: for all `x : ℝ`,
`‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ min 2 |x|`. -/
theorem norm_exp_mul_I_sub_one_le_min (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ min 2 |x| := by
  refine le_min ?_ ?_
  · calc ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖
        ≤ ‖Complex.exp ((x : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  · have hexp : Complex.exp ((x : ℂ) * Complex.I) - 1 =
        ((Real.cos x - 1 : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_ofReal_mul_I]
      push_cast; ring
    have hsq : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |x| ^ 2 := by
      rw [hexp, Complex.sq_norm, Complex.normSq_add_mul_I]
      calc (Real.cos x - 1) ^ 2 + Real.sin x ^ 2
          = Real.cos x ^ 2 + Real.sin x ^ 2 - 2 * Real.cos x + 1 := by ring
        _ = 2 * (1 - Real.cos x) := by rw [Real.cos_sq_add_sin_sq]; ring
        _ ≤ 2 * (x ^ 2 / 2) := by linarith [one_sub_cos_le_sq_div_two x]
        _ = |x| ^ 2 := by rw [sq_abs]; ring
    nlinarith [norm_nonneg (Complex.exp ((x : ℂ) * Complex.I) - 1), abs_nonneg x]

/-- Global quadratic remainder bound: for all `x : ℝ`,
`‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ x ^ 2`. -/
theorem norm_exp_mul_I_sub_one_sub_le_sq (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ x ^ 2 := by
  have hexp : Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I =
      ((Real.cos x - 1 : ℝ) : ℂ) + ((Real.sin x - x : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]
    push_cast; ring
  rw [hexp]
  calc ‖((Real.cos x - 1 : ℝ) : ℂ) + ((Real.sin x - x : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((Real.cos x - 1 : ℝ) : ℂ)‖ + ‖((Real.sin x - x : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |Real.cos x - 1| + |Real.sin x - x| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (1 - Real.cos x) + |Real.sin x - x| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one x])]
    _ ≤ x ^ 2 / 2 + x ^ 2 / 2 :=
        add_le_add (one_sub_cos_le_sq_div_two x) (abs_sin_sub_le_sq_div_two x)
    _ = x ^ 2 := by ring

/-- Fractional power remainder bound: for `α ∈ (1, 2)` and `x : ℝ`,
`‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ 3 * |x| ^ α`. -/
theorem norm_exp_mul_I_sub_one_sub_le_three_mul_rpow {α : ℝ} (hα : α ∈ Ioo 1 2) (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ 3 * |x| ^ α := by
  rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hx_pos
  · rw [abs_eq_zero.mp hx0.symm]
    simp [Real.zero_rpow (by linarith [hα.1] : α ≠ 0)]
  · rcases le_or_gt |x| 1 with hx1 | hx1
    · have hrpow : |x| ^ (2 : ℝ) ≤ |x| ^ α :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hα.2.le
      rw [Real.rpow_two, sq_abs] at hrpow
      linarith [norm_exp_mul_I_sub_one_sub_le_sq x, Real.rpow_nonneg (abs_nonneg x) α]
    · have h1 : ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ 3 * |x| := by
        calc ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖
            ≤ ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ + ‖(x : ℂ) * Complex.I‖ := norm_sub_le _ _
          _ ≤ 2 + |x| := add_le_add
              ((norm_exp_mul_I_sub_one_le_min x).trans (min_le_left 2 |x|))
              (by simp [Complex.norm_real])
          _ ≤ 3 * |x| := by linarith
      have hrpow : |x| ^ (1 : ℝ) ≤ |x| ^ α :=
        Real.rpow_le_rpow_of_exponent_le hx1.le hα.1.le
      rw [Real.rpow_one] at hrpow
      linarith

private lemma exists_two_sided_tail_bound_stableMeasure {α : ℝ} {s : ℝ≥0}
    (hα : α ∈ Ioo 1 2) :
    ∃ K > 0, ∀ t > 0,
      (TauCeti.Probability.stableMeasure α 0 s 0).real {y : ℝ | t < |y|} ≤ K * t ^ (-α) := by
  let ν₀ := TauCeti.Probability.stableMeasure α 0 s 0
  have hα0 : α ∈ Ioo 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  have hβ0 : |(0 : ℝ)| ≤ 1 := by simp
  have _ : IsProbabilityMeasure ν₀ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0.1, hα0.2.le⟩ hβ0 s 0
  have hR := TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Ioi (s := s) (m := 0) hα0 hβ0
  have hL := TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Iio_neg
    (s := s) (m := 0) hα0 hβ0
  let L := TauCeti.Probability.stableTailConstant α * (s : ℝ) ^ α * (1 + 0) +
    TauCeti.Probability.stableTailConstant α * (s : ℝ) ^ α * (1 - 0)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((hR.add hL).eventually (gt_mem_nhds (lt_add_one L)))
  let T : ℝ := max 1 T₀
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left 1 T₀)
  let K : ℝ := max (|L| + 1) (T ^ α) + 1
  refine ⟨K, by positivity, fun t ht ↦ ?_⟩
  have hmul_le : t ^ α * ν₀.real {y : ℝ | t < |y|} ≤ K := by
    rcases le_or_gt T t with htT | htT
    · have hsub : {y : ℝ | t < |y|} ⊆ Ioi t ∪ Iio (-t) := fun y (hy : t < |y|) ↦ by
        rcases lt_abs.mp hy with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (show y < -t by linarith)
      have hm : ν₀.real {y : ℝ | t < |y|} ≤ ν₀.real (Ioi t) + ν₀.real (Iio (-t)) :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      have hlt := hT₀ t ((le_max_right 1 T₀).trans htT)
      have h1 : t ^ α * ν₀.real {y : ℝ | t < |y|} ≤
          t ^ α * ν₀.real (Ioi t) + t ^ α * ν₀.real (Iio (-t)) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg ht.le α)
      linarith [le_abs_self L, le_max_left (|L| + 1) (T ^ α)]
    · have hprob : ν₀.real {y : ℝ | t < |y|} ≤ 1 := by
        rw [← probReal_univ (μ := ν₀)]
        exact measureReal_mono (subset_univ _)
      calc t ^ α * ν₀.real {y : ℝ | t < |y|}
          ≤ t ^ α * 1 := mul_le_mul_of_nonneg_left hprob (Real.rpow_nonneg ht.le α)
        _ ≤ T ^ α := by linarith [Real.rpow_le_rpow ht.le htT.le hα0.1.le]
        _ ≤ K := by linarith [le_max_right (|L| + 1) (T ^ α)]
  calc ν₀.real {y : ℝ | t < |y|}
      = (t ^ α * ν₀.real {y : ℝ | t < |y|}) * t ^ (-α) := by
        rw [mul_comm (t ^ α), mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero,
          mul_one]
    _ ≤ K * t ^ (-α) := mul_le_mul_of_nonneg_right hmul_le (Real.rpow_nonneg ht.le (-α))

/-- **Truncated stable layer-cake moment bound**: for `α ∈ (1, 2)`, `s : ℝ≥0`, and any `q > α`,
there exists `C > 0` such that for every `u : ℝ`,
`∫ y, min 2 |u * y| ^ q ∂(stableMeasure α 0 s 0) ≤ C * |u| ^ α`. -/
theorem exists_integral_min_two_abs_mul_rpow_le_stableMeasure {α q : ℝ} (hα : α ∈ Ioo 1 2)
    (hq : α < q) (s : ℝ≥0) :
    ∃ C > 0, ∀ u : ℝ,
      ∫ y, min 2 |u * y| ^ q ∂(TauCeti.Probability.stableMeasure α 0 s 0) ≤ C * |u| ^ α := by
  let ν₀ := TauCeti.Probability.stableMeasure α 0 s 0
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hq1 : 1 < q := hα.1.trans hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqα_pos : 0 < q - α := sub_pos.mpr hq
  have _ : IsProbabilityMeasure ν₀ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0, hα.2.le⟩ (by simp) s 0
  obtain ⟨K, hK_pos, hTail⟩ := exists_two_sided_tail_bound_stableMeasure (s := s) hα
  let C : ℝ := q * K * (2 : ℝ) ^ (q - α) / (q - α)
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Real.zero_rpow hq0.ne', Real.zero_rpow hα0.ne']
  · have hu_pos : 0 < |u| := abs_pos.mpr hu
    let g : ℝ → ℝ := fun y ↦ min 2 |u * y|
    have hg_cont : Continuous g := by fun_prop
    have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ le_min zero_le_two (abs_nonneg _)
    have hg_le : ∀ y, g y ≤ 2 := fun _ ↦ min_le_left 2 _
    have hd_cont : Continuous (fun t : ℝ ↦ q * t ^ (q - 1)) :=
      continuous_const.mul (Real.continuous_rpow_const (by linarith))
    have hlc := lintegral_comp_eq_lintegral_meas_lt_mul ν₀ (ae_of_all _ hg_nn)
      hg_cont.measurable.aemeasurable (g := fun t : ℝ ↦ q * t ^ (q - 1))
      (fun t _ ↦ hd_cont.intervalIntegrable _ _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t); positivity)
    have hprim : ∀ y, ∫ t in (0 : ℝ)..(g y), q * t ^ (q - 1) = g y ^ q := fun y ↦ by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) (g y),
          HasDerivAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) t :=
        fun t _ ↦ Real.hasDerivAt_rpow_const (Or.inr hq1.le)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hd_cont.intervalIntegrable _ _),
        Real.zero_rpow hq0.ne', sub_zero]
    simp_rw [hprim] at hlc
    have hgq_int : Integrable (fun y ↦ g y ^ q) ν₀ :=
      Integrable.of_bound (hg_cont.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable
        ((2 : ℝ) ^ q) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hg_nn y) q)]
          exact Real.rpow_le_rpow (hg_nn y) (hg_le y) hq0.le)
    have hval : ∫ t in Ioo (0 : ℝ) 2, q * K * |u| ^ α * t ^ (q - 1 - α) = C * |u| ^ α := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_two,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < q - 1 - α)),
        Real.zero_rpow (by linarith : q - 1 - α + 1 ≠ 0), sub_zero,
        show q - 1 - α + 1 = q - α by ring]
      dsimp only [C]; ring
    have hdisj : Disjoint (Ioo (0 : ℝ) 2) (Ici 2) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
    have hfin : ENNReal.ofReal (∫ y, g y ^ q ∂ν₀) ≤ ENNReal.ofReal (C * |u| ^ α) := by
      rw [ofReal_integral_eq_lintegral_ofReal hgq_int
          (ae_of_all _ fun y ↦ Real.rpow_nonneg (hg_nn y) q), hlc, ← hval,
        ofReal_integral_eq_lintegral_ofReal
          (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_two).2
            (by linarith : (-1 : ℝ) < q - 1 - α)).const_mul (q * K * |u| ^ α))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              exact mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)),
        ← Ioo_union_Ici_eq_Ioi zero_lt_two, lintegral_union measurableSet_Ici hdisj]
      have hzero_tail : ∫⁻ t in Ici (2 : ℝ),
          ν₀ {y | t < g y} * ENNReal.ofReal (q * t ^ (q - 1)) = 0 := by
        refine (lintegral_eq_zero_iff' (((Antitone.measurable fun _ _ hab ↦
          measure_mono fun _ hy ↦ lt_of_le_of_lt hab hy).mul
          (ENNReal.continuous_ofReal.measurable.comp hd_cont.measurable)).aemeasurable)).mpr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 2 ≤ t)
        have hempty : {y | t < g y} = ∅ := by
          ext y; exact ⟨fun hy ↦ not_le_of_gt hy ((hg_le y).trans ht), False.elim⟩
        simp [hempty]
      rw [hzero_tail, add_zero]
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
      have hset_sub : {y : ℝ | t < g y} ⊆ {y : ℝ | t / |u| < |y|} := fun y hy ↦ by
        have hy0 : t < min 2 |u * y| := hy
        have hy' : t < |u| * |y| := by simpa only [abs_mul] using (lt_min_iff.mp hy0).2
        exact (div_lt_iff₀' hu_pos).mpr hy'
      have htdiv : 0 < t / |u| := div_pos ht.1 hu_pos
      have hmeas_le : ν₀ {y : ℝ | t < g y} ≤ ENNReal.ofReal (K * (t / |u|) ^ (-α)) := by
        calc ν₀ {y : ℝ | t < g y}
            ≤ ν₀ {y : ℝ | t / |u| < |y|} := measure_mono hset_sub
          _ = ENNReal.ofReal (ν₀.real {y : ℝ | t / |u| < |y|}) := by
              rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν₀ _)]
          _ ≤ ENNReal.ofReal (K * (t / |u|) ^ (-α)) :=
              ENNReal.ofReal_le_ofReal (hTail (t / |u|) htdiv)
      calc ν₀ {y : ℝ | t < g y} * ENNReal.ofReal (q * t ^ (q - 1))
          ≤ ENNReal.ofReal (K * (t / |u|) ^ (-α)) * ENNReal.ofReal (q * t ^ (q - 1)) := by gcongr
        _ = ENNReal.ofReal (q * K * |u| ^ α * t ^ (q - 1 - α)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hK_pos.le (Real.rpow_nonneg htdiv.le _))]
            congr 1
            have hdiv_pow : (t / |u|) ^ (-α) = t ^ (-α) * |u| ^ α := by
              rw [Real.div_rpow ht.1.le hu_pos.le, div_eq_mul_inv, ← Real.rpow_neg hu_pos.le,
                neg_neg]
            have ht_pow : t ^ (-α) * t ^ (q - 1) = t ^ (q - 1 - α) := by
              rw [← Real.rpow_add ht.1]; congr 1; ring
            rw [hdiv_pow]
            calc K * (t ^ (-α) * |u| ^ α) * (q * t ^ (q - 1))
                = q * K * |u| ^ α * (t ^ (-α) * t ^ (q - 1)) := by ring
              _ = q * K * |u| ^ α * t ^ (q - 1 - α) := by rw [ht_pow]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin

/-! ### 2. Small-Frequency Characteristic-Function Expansion -/

/-- Dominated-convergence vanishing of the quadratic-remainder term
`|u| ^ (-α) * ∫ z, exp (i u Y₀ z) * (exp (i u Δ₀ z) - 1 - i u Δ₀ z) ∂γ` as `u → 0` (`u ≠ 0`). -/
private lemma tendsto_charFun_quad_remainder_zero {Ω : Type*} [MeasurableSpace Ω]
    {γ : Measure Ω} {Y₀ Δ₀ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioo 1 2)
    (hY₀ : Measurable Y₀) (hΔ₀ : Measurable Δ₀)
    (hIntΔ : Integrable (fun z ↦ |Δ₀ z| ^ α) γ) :
    Tendsto (fun u : ℝ ↦
      (∫ z, Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((u * Δ₀ z : ℝ) : ℂ) * Complex.I) - 1 -
          ((u * Δ₀ z : ℝ) : ℂ) * Complex.I) ∂γ) / ((|u| ^ α : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 0) := by
  let F : ℝ → Ω → ℂ := fun u z ↦
    (Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (((u * Δ₀ z : ℝ) : ℂ) * Complex.I) - 1 -
        ((u * Δ₀ z : ℝ) : ℂ) * Complex.I)) / ((|u| ^ α : ℝ) : ℂ)
  have hF_meas : ∀ u : ℝ, AEStronglyMeasurable (F u) γ := fun u ↦ by dsimp only [F]; fun_prop
  have hF_bound : ∀ᶠ u : ℝ in 𝓝[≠] 0, ∀ᵐ z ∂γ, ‖F u z‖ ≤ 3 * |Δ₀ z| ^ α := by
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    exact ae_of_all _ fun z ↦ by
      have hu_pos : 0 < |u| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr hu) α
      dsimp only [F]
      rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hu_pos.le, div_le_iff₀ hu_pos]
      calc ‖Complex.exp (((u * Δ₀ z : ℝ) : ℂ) * Complex.I) - 1 -
            ((u * Δ₀ z : ℝ) : ℂ) * Complex.I‖
          ≤ 3 * |u * Δ₀ z| ^ α := norm_exp_mul_I_sub_one_sub_le_three_mul_rpow hα (u * Δ₀ z)
        _ = 3 * |Δ₀ z| ^ α * |u| ^ α := by
            rw [abs_mul, Real.mul_rpow (abs_nonneg u) (abs_nonneg (Δ₀ z))]; ring
  have hpow_lim_aux : ∀ z, Tendsto (fun u : ℝ ↦ Δ₀ z ^ 2 * |u| ^ (2 - α)) (𝓝[≠] 0) (𝓝 0) :=
    fun z ↦ by
      have h2α : 0 < 2 - α := sub_pos.mpr hα.2
      have h0 : Tendsto (fun u : ℝ ↦ |u| ^ (2 - α)) (𝓝 0) (𝓝 0) := by
        simpa only [Function.comp_def, abs_zero, Real.zero_rpow h2α.ne'] using
          ((Real.continuous_rpow_const h2α.le).comp continuous_abs).tendsto (0 : ℝ)
      simpa only [mul_zero] using (h0.mono_left nhdsWithin_le_nhds).const_mul (Δ₀ z ^ 2)
  have hF_lim : ∀ᵐ z ∂γ, Tendsto (fun u : ℝ ↦ F u z) (𝓝[≠] 0) (𝓝 0) := by
    refine ae_of_all _ fun z ↦ tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (hpow_lim_aux z)
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    have hu_pos : 0 < |u| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr hu) α
    dsimp only [F]
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hu_pos.le, div_le_iff₀ hu_pos]
    calc ‖Complex.exp (((u * Δ₀ z : ℝ) : ℂ) * Complex.I) - 1 -
          ((u * Δ₀ z : ℝ) : ℂ) * Complex.I‖
        ≤ (u * Δ₀ z) ^ 2 := norm_exp_mul_I_sub_one_sub_le_sq (u * Δ₀ z)
      _ = Δ₀ z ^ 2 * |u| ^ (2 : ℝ) := by rw [mul_pow, ← sq_abs u, Real.rpow_two]; ring
      _ = Δ₀ z ^ 2 * |u| ^ (2 - α) * |u| ^ α := by
          rw [mul_assoc, ← Real.rpow_add (abs_pos.mpr hu), sub_add_cancel]
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun z ↦ 3 * |Δ₀ z| ^ α)
    (Eventually.of_forall hF_meas) hF_bound (hIntΔ.const_mul 3) hF_lim
  simp only [integral_zero] at hdct
  exact hdct.congr fun u ↦ integral_div ((|u| ^ α : ℝ) : ℂ) _

private lemma integrable_exp_sub_one_mul_I {Ω : Type*} [MeasurableSpace Ω] {γ : Measure Ω}
    {Y₀ Δ₀ : Ω → ℝ} (hY₀ : Measurable Y₀) (hΔ₀ : Measurable Δ₀) (hΔ_int1 : Integrable Δ₀ γ)
    (u : ℝ) :
    Integrable (fun z ↦
      (Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1) *
        (((u * Δ₀ z : ℝ) : ℂ) * Complex.I)) γ := by
  refine (hΔ_int1.norm.const_mul (2 * |u|)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, Real.norm_eq_abs]
  have h2 : ‖Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 :=
    (norm_exp_mul_I_sub_one_le_min _).trans (min_le_left 2 _)
  calc ‖Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1‖ * (|u| * |Δ₀ z|)
      ≤ 2 * (|u| * |Δ₀ z|) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * |u| * |Δ₀ z| := by ring

/-- Uniform `(L^q, L^α)` Hölder + layer-cake bound on the outer tail `{M < |Δ₀|}` of the cross
term `(exp (i u Y₀) - 1) * (i u Δ₀)`. -/
private lemma norm_setIntegral_cross_term_gt_div_le {Ω : Type*} [MeasurableSpace Ω]
    {γ : Measure Ω} [IsProbabilityMeasure γ] {Y₀ Δ₀ : Ω → ℝ} {α C₀ M u : ℝ} {s : ℝ≥0}
    (hα : α ∈ Ioo 1 2) (hC₀_pos : 0 < C₀) (hu : u ≠ 0) (hY₀ : Measurable Y₀)
    (hLawY₀ : HasLaw Y₀ (TauCeti.Probability.stableMeasure α 0 s 0) γ)
    (hΔ₀ : Measurable Δ₀) (hIntΔ : Integrable (fun z ↦ |Δ₀ z| ^ α) γ) (hΔ_int1 : Integrable Δ₀ γ)
    (hLayer : ∫ y, min 2 |u * y| ^ (α / (α - 1)) ∂(TauCeti.Probability.stableMeasure α 0 s 0) ≤
      C₀ * |u| ^ α) :
    ‖∫ z in {z | M < |Δ₀ z|},
        (Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1) *
          (((u * Δ₀ z : ℝ) : ℂ) * Complex.I) ∂γ‖ / |u| ^ α ≤
      C₀ ^ (1 / (α / (α - 1))) * (∫ z in {z | M < |Δ₀ z|}, |Δ₀ z| ^ α ∂γ) ^ (1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  let q : ℝ := α / (α - 1)
  have hq_pos : 0 < q := div_pos hα0 hα1
  have hqα_conj : q.HolderConjugate α :=
    ⟨by dsimp only [q]; field_simp [hα0.ne', hα1.ne']; ring, hq_pos, hα0⟩
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have huα_pos : 0 < |u| ^ α := Real.rpow_pos_of_pos hu_pos α
  have hΔ₀_abs : Measurable fun z ↦ |Δ₀ z| := continuous_abs.measurable.comp hΔ₀
  let g_u : Ω → ℂ := fun z ↦
    (Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1) * (((u * Δ₀ z : ℝ) : ℂ) * Complex.I)
  have hg_int : Integrable g_u γ := integrable_exp_sub_one_mul_I hY₀ hΔ₀ hΔ_int1 u
  let f₁ : Ω → ℝ := fun z ↦ min 2 |u * Y₀ z|
  let f₂ : Ω → ℝ := ({z | M < |Δ₀ z|}).indicator fun z ↦ |Δ₀ z|
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal q) γ :=
    MemLp.of_bound (by dsimp only [f₁]; fun_prop) 2 (ae_of_all _ fun z ↦ by
      dsimp only [f₁]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two (abs_nonneg _))]
      exact min_le_left 2 _)
  have hf₂_meas : AEStronglyMeasurable f₂ γ :=
    hΔ₀_abs.aestronglyMeasurable.indicator (measurableSet_lt measurable_const hΔ₀_abs)
  have hf₂_rpow_eq : (fun z ↦ ‖f₂ z‖ ^ α) =
      ({z | M < |Δ₀ z|}).indicator (fun z ↦ |Δ₀ z| ^ α) := by
    ext z
    by_cases hz : M < |Δ₀ z| <;> simp [f₂, hz, Real.zero_rpow hα0.ne']
  have hf₂_mem : MemLp f₂ (ENNReal.ofReal α) γ := by
    rw [← integrable_norm_rpow_iff hf₂_meas (ENNReal.ofReal_pos.mpr hα0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα0.le, hf₂_rpow_eq]
    exact hIntΔ.indicator (measurableSet_lt measurable_const hΔ₀_abs)
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hqα_conj hf₁_mem hf₂_mem
  have hf₁_int_le : ∫ z, ‖f₁ z‖ ^ q ∂γ ≤ C₀ * |u| ^ α := by
    have h1 : ∀ z, ‖f₁ z‖ ^ q = min 2 |u * Y₀ z| ^ q := fun z ↦ by
      dsimp only [f₁]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two (abs_nonneg _))]
    simp_rw [h1]
    change ∫ z, ((fun y : ℝ ↦ min 2 |u * y| ^ q) ∘ Y₀) z ∂γ ≤ C₀ * |u| ^ α
    rw [hLawY₀.integral_comp (f := fun y ↦ min 2 |u * y| ^ q) (by fun_prop)]
    exact hLayer
  have hf₂_int_eq : ∫ z, ‖f₂ z‖ ^ α ∂γ = ∫ z in {z | M < |Δ₀ z|}, |Δ₀ z| ^ α ∂γ := by
    rw [hf₂_rpow_eq, integral_indicator (measurableSet_lt measurable_const hΔ₀_abs)]
  have hprod_int : Integrable (fun z ↦ |u| * (‖f₁ z‖ * ‖f₂ z‖)) γ := by
    refine (hΔ_int1.norm.const_mul (2 * |u|)).mono'
      ((hf₁_mem.aestronglyMeasurable.norm.mul hf₂_meas.norm).const_mul |u|)
      (ae_of_all _ fun z ↦ ?_)
    have hf₁_le : ‖f₁ z‖ ≤ 2 := by
      dsimp only [f₁]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two (abs_nonneg _))]
      exact min_le_left 2 _
    have hf₂_le : ‖f₂ z‖ ≤ |Δ₀ z| := by
      by_cases hz : M < |Δ₀ z|
      · have hz' : z ∈ {z | M < |Δ₀ z|} := hz; simp [f₂, Set.indicator_of_mem hz']
      · have hz' : z ∉ {z | M < |Δ₀ z|} := hz; simp [f₂, Set.indicator_of_notMem hz']
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
    calc |u| * (‖f₁ z‖ * ‖f₂ z‖)
        ≤ |u| * (2 * |Δ₀ z|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hf₁_le hf₂_le (norm_nonneg _) zero_le_two) hu_pos.le
      _ = 2 * |u| * |Δ₀ z| := by ring
  have hset_le : ‖∫ z in {z | M < |Δ₀ z|}, g_u z ∂γ‖ ≤ |u| * ∫ z, ‖f₁ z‖ * ‖f₂ z‖ ∂γ := by
    calc ‖∫ z in {z | M < |Δ₀ z|}, g_u z ∂γ‖
        ≤ ∫ z in {z | M < |Δ₀ z|}, ‖g_u z‖ ∂γ := norm_integral_le_integral_norm _
      _ = ∫ z, ({z | M < |Δ₀ z|}).indicator (fun z ↦ ‖g_u z‖) z ∂γ :=
          (integral_indicator (measurableSet_lt measurable_const hΔ₀_abs)).symm
      _ ≤ ∫ z, |u| * (‖f₁ z‖ * ‖f₂ z‖) ∂γ := by
          refine integral_mono_ae
            (hg_int.norm.indicator (measurableSet_lt measurable_const hΔ₀_abs))
            hprod_int (ae_of_all _ fun z ↦ ?_)
          by_cases hz : M < |Δ₀ z|
          · have hz' : z ∈ {z | M < |Δ₀ z|} := hz
            simp only [Set.indicator_of_mem hz', g_u, f₁, f₂]
            rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_mul, Real.norm_of_nonneg (le_min zero_le_two (abs_nonneg _)),
              Real.norm_of_nonneg (abs_nonneg _)]
            calc ‖Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1‖ * (|u| * |Δ₀ z|)
                ≤ min 2 |u * Y₀ z| * (|u| * |Δ₀ z|) :=
                  mul_le_mul_of_nonneg_right (norm_exp_mul_I_sub_one_le_min _) (by positivity)
              _ = |u| * (min 2 |u * Y₀ z| * |Δ₀ z|) := by ring
          · have hz' : z ∉ {z | M < |Δ₀ z|} := hz
            simp [Set.indicator_of_notMem hz', f₂]
      _ = |u| * ∫ z, ‖f₁ z‖ * ‖f₂ z‖ ∂γ := integral_const_mul _ _
  have hpow_u : |u| * (C₀ * |u| ^ α) ^ (1 / q) = C₀ ^ (1 / q) * |u| ^ α := by
    rw [Real.mul_rpow hC₀_pos.le huα_pos.le, ← Real.rpow_mul hu_pos.le,
      mul_left_comm |u| (C₀ ^ (1 / q))]
    have hexp : (1 : ℝ) + α * (1 / q) = α := by
      dsimp only [q]; field_simp [hα0.ne', hα1.ne']; ring
    congr 1
    rw [show |u| * |u| ^ (α * (1 / q)) = |u| ^ (1 : ℝ) * |u| ^ (α * (1 / q)) by
      rw [Real.rpow_one], ← Real.rpow_add hu_pos, hexp]
  have htot : ‖∫ z in {z | M < |Δ₀ z|}, g_u z ∂γ‖ ≤
      C₀ ^ (1 / q) * |u| ^ α * (∫ z in {z | M < |Δ₀ z|}, |Δ₀ z| ^ α ∂γ) ^ (1 / α) := by
    calc ‖∫ z in {z | M < |Δ₀ z|}, g_u z ∂γ‖
        ≤ |u| * ((∫ z, ‖f₁ z‖ ^ q ∂γ) ^ (1 / q) * (∫ z, ‖f₂ z‖ ^ α ∂γ) ^ (1 / α)) :=
          hset_le.trans (mul_le_mul_of_nonneg_left hholder hu_pos.le)
      _ ≤ |u| * ((C₀ * |u| ^ α) ^ (1 / q) *
            (∫ z in {z | M < |Δ₀ z|}, |Δ₀ z| ^ α ∂γ) ^ (1 / α)) := by
          rw [hf₂_int_eq]; gcongr
      _ = (|u| * (C₀ * |u| ^ α) ^ (1 / q)) *
            (∫ z in {z | M < |Δ₀ z|}, |Δ₀ z| ^ α ∂γ) ^ (1 / α) := by ring
      _ = C₀ ^ (1 / q) * |u| ^ α *
            (∫ z in {z | M < |Δ₀ z|}, |Δ₀ z| ^ α ∂γ) ^ (1 / α) := by rw [hpow_u]
  refine (div_le_div_of_nonneg_right htot huα_pos.le).trans_eq ?_
  dsimp only [q]
  rw [mul_right_comm _ (|u| ^ α), mul_div_cancel_right₀ _ huα_pos.ne']

/-- Truncation + `(L^q, L^α)` Hölder + layer-cake vanishing of the cross term
`|u| ^ (-α) * ∫ z, (exp (i u Y₀ z) - 1) * (i u Δ₀ z) ∂γ` as `u → 0` (`u ≠ 0`). -/
private lemma tendsto_charFun_cross_term_zero {Ω : Type*} [MeasurableSpace Ω]
    {γ : Measure Ω} [IsProbabilityMeasure γ] {Y₀ Δ₀ : Ω → ℝ} {α : ℝ} {s : ℝ≥0}
    (hα : α ∈ Ioo 1 2) (hY₀ : Measurable Y₀)
    (hLawY₀ : HasLaw Y₀ (TauCeti.Probability.stableMeasure α 0 s 0) γ)
    (hΔ₀ : Measurable Δ₀) (hIntΔ : Integrable (fun z ↦ |Δ₀ z| ^ α) γ) :
    Tendsto (fun u : ℝ ↦
      (∫ z, (Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1) *
        (((u * Δ₀ z : ℝ) : ℂ) * Complex.I) ∂γ) / ((|u| ^ α : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have h2α : 0 < 2 - α := sub_pos.mpr hα.2
  let q : ℝ := α / (α - 1)
  have hq_gt_α : α < q := by
    have hdiff : q - α = α * (2 - α) / (α - 1) := by dsimp only [q]; field_simp [hα1.ne']; ring
    have hpos : 0 < q - α := by rw [hdiff]; positivity
    linarith
  obtain ⟨C₀, hC₀_pos, hLayer⟩ :=
    exists_integral_min_two_abs_mul_rpow_le_stableMeasure hα hq_gt_α s
  have hIntY₀ : Integrable (fun z ↦ |Y₀ z|) γ := by
    have hid : Integrable (fun y : ℝ ↦ |y|) (TauCeti.Probability.stableMeasure α 0 s 0) :=
      ((TauCeti.Probability.integrable_id_stableMeasure_iff ⟨hα0, hα.2.le⟩ (by simp) s 0).mpr
        (Or.inr hα.1)).norm
    exact (integrable_map_measure continuous_abs.aestronglyMeasurable hLawY₀.aemeasurable).mp
      (by simpa only [hLawY₀.map_eq] using hid)
  have hΔ₀_abs : Measurable fun z ↦ |Δ₀ z| := continuous_abs.measurable.comp hΔ₀
  have htail_tendsto : Tendsto
      (fun M : ℝ ↦ ∫ z in {z | M < |Δ₀ z|}, |Δ₀ z| ^ α ∂γ) atTop (𝓝 0) := by
    have hdct := tendsto_integral_filter_of_dominated_convergence (μ := γ)
      (F := fun M z ↦ ({z | M < |Δ₀ z|}).indicator (fun z ↦ |Δ₀ z| ^ α) z)
      (f := fun _ ↦ (0 : ℝ)) (bound := fun z ↦ |Δ₀ z| ^ α)
      (Eventually.of_forall fun M ↦
        (by fun_prop : AEStronglyMeasurable (fun z ↦ |Δ₀ z| ^ α) γ).indicator
          (measurableSet_lt measurable_const hΔ₀_abs))
      (Eventually.of_forall fun M ↦ ae_of_all _ fun z ↦ by
        by_cases hz : M < |Δ₀ z|
        · have hz' : z ∈ {z | M < |Δ₀ z|} := hz
          rw [Set.indicator_of_mem hz', Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
        · have hz' : z ∉ {z | M < |Δ₀ z|} := hz
          rw [Set.indicator_of_notMem hz', norm_zero]
          exact Real.rpow_nonneg (abs_nonneg _) α)
      hIntΔ
      (ae_of_all _ fun z ↦ tendsto_nhds_of_eventually_eq (by
        filter_upwards [eventually_ge_atTop |Δ₀ z|] with M hM
        have hz' : z ∉ {z | M < |Δ₀ z|} := not_lt.mpr hM
        exact Set.indicator_of_notMem hz' _))
    simp only [integral_zero] at hdct
    exact hdct.congr fun M ↦ integral_indicator (measurableSet_lt measurable_const hΔ₀_abs)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpow_lim : Tendsto
      (fun M : ℝ ↦ C₀ ^ (1 / q) * (∫ z in {z | M < |Δ₀ z|}, |Δ₀ z| ^ α ∂γ) ^ (1 / α))
      atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ C₀ ^ (1 / q) * x ^ (1 / α)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity)))
    simpa only [Function.comp_def, Real.zero_rpow (one_div_ne_zero hα0.ne'), mul_zero] using
      hcont.tendsto.comp htail_tendsto
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hpow_lim.eventually (gt_mem_nhds (half_pos hε)))
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left 1 M₀)
  have htail_small :
      C₀ ^ (1 / q) * (∫ z in {z | M < |Δ₀ z|}, |Δ₀ z| ^ α ∂γ) ^ (1 / α) < ε / 2 :=
    hM₀ M (le_max_right 1 M₀)
  let S_le : Set Ω := {z | |Δ₀ z| ≤ M}
  have hS_le : MeasurableSet S_le := measurableSet_le hΔ₀_abs measurable_const
  have hS_compl : S_leᶜ = {z | M < |Δ₀ z|} := by ext z; simp [S_le]
  have htrunc_lim : Tendsto
      (fun u : ℝ ↦ M * (∫ z, |Y₀ z| ∂γ) * |u| ^ (2 - α)) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ |u| ^ (2 - α)) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero, Real.zero_rpow h2α.ne'] using
        ((Real.continuous_rpow_const h2α.le).comp continuous_abs).tendsto (0 : ℝ)
    simpa only [mul_zero] using
      (h0.mono_left nhdsWithin_le_nhds).const_mul (M * ∫ z, |Y₀ z| ∂γ)
  filter_upwards [self_mem_nhdsWithin,
    htrunc_lim.eventually (gt_mem_nhds (half_pos hε))] with u (hu : u ≠ 0) htrunc_u
  rw [dist_zero_right]
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have huα_pos : 0 < |u| ^ α := Real.rpow_pos_of_pos hu_pos α
  have hΔ_int1 : Integrable Δ₀ γ := by
    have hmem : MemLp Δ₀ (ENNReal.ofReal α) γ := by
      rw [← integrable_norm_rpow_iff hΔ₀.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα0.le]
      simpa only [Real.norm_eq_abs] using hIntΔ
    exact memLp_one_iff_integrable.mp
      (hmem.mono_exponent (ENNReal.one_le_ofReal.mpr hα.1.le))
  let g_u : Ω → ℂ := fun z ↦
    (Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1) * (((u * Δ₀ z : ℝ) : ℂ) * Complex.I)
  have hg_int : Integrable g_u γ := integrable_exp_sub_one_mul_I hY₀ hΔ₀ hΔ_int1 u
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg huα_pos.le,
    ← integral_add_compl hS_le hg_int, hS_compl]
  have hpart_le : (‖∫ z in S_le, g_u z ∂γ‖) / |u| ^ α < ε / 2 := by
    have hbd1 : ‖∫ z in S_le, g_u z ∂γ‖ ≤ M * |u| ^ 2 * ∫ z, |Y₀ z| ∂γ := by
      calc ‖∫ z in S_le, g_u z ∂γ‖
          ≤ ∫ z in S_le, ‖g_u z‖ ∂γ := norm_integral_le_integral_norm _
        _ ≤ ∫ z in S_le, M * |u| ^ 2 * |Y₀ z| ∂γ := by
            refine setIntegral_mono_on hg_int.norm.integrableOn
              (hIntY₀.const_mul (M * |u| ^ 2)).integrableOn hS_le fun z hz ↦ ?_
            dsimp only [g_u]
            rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_mul]
            have h1 : ‖Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |u| * |Y₀ z| := by
              simpa only [abs_mul] using
                (norm_exp_mul_I_sub_one_le_min (u * Y₀ z)).trans (min_le_right 2 _)
            calc ‖Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1‖ * (|u| * |Δ₀ z|)
                ≤ (|u| * |Y₀ z|) * (|u| * M) :=
                  mul_le_mul h1 (mul_le_mul_of_nonneg_left hz hu_pos.le) (by positivity)
                    (by positivity)
              _ = M * |u| ^ 2 * |Y₀ z| := by ring
        _ ≤ ∫ z, M * |u| ^ 2 * |Y₀ z| ∂γ :=
            setIntegral_le_integral (hIntY₀.const_mul (M * |u| ^ 2))
              (Eventually.of_forall fun z ↦ by positivity)
        _ = M * |u| ^ 2 * ∫ z, |Y₀ z| ∂γ := integral_const_mul _ _
    have hdiv_eq : (M * |u| ^ 2 * ∫ z, |Y₀ z| ∂γ) / |u| ^ α =
        M * (∫ z, |Y₀ z| ∂γ) * |u| ^ (2 - α) := by
      rw [← Real.rpow_two |u|, mul_right_comm M (|u| ^ (2 : ℝ)), mul_div_assoc,
        ← Real.rpow_sub hu_pos]
    exact ((div_le_div_of_nonneg_right hbd1 huα_pos.le).trans_eq hdiv_eq).trans_lt htrunc_u
  have hpart_gt : (‖∫ z in {z | M < |Δ₀ z|}, g_u z ∂γ‖) / |u| ^ α < ε / 2 :=
    (norm_setIntegral_cross_term_gt_div_le hα hC₀_pos hu hY₀ hLawY₀ hΔ₀ hIntΔ hΔ_int1
      (hLayer u)).trans_lt htail_small
  calc ‖(∫ z in S_le, g_u z ∂γ) + ∫ z in {z | M < |Δ₀ z|}, g_u z ∂γ‖ / |u| ^ α
      ≤ (‖∫ z in S_le, g_u z ∂γ‖ + ‖∫ z in {z | M < |Δ₀ z|}, g_u z ∂γ‖) / |u| ^ α :=
        div_le_div_of_nonneg_right (norm_add_le _ _) huα_pos.le
    _ = ‖∫ z in S_le, g_u z ∂γ‖ / |u| ^ α +
          ‖∫ z in {z | M < |Δ₀ z|}, g_u z ∂γ‖ / |u| ^ α := add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hpart_le hpart_gt
    _ = ε := add_halves ε

/-- **Small-frequency characteristic-function expansion at critical `W_α` distance**:
for `1 < α < 2`, `0 < s`, and `m : ℝ`, if `μ` is a Borel probability measure on `ℝ` with
`wassersteinEDist (ENNReal.ofReal α) μ (stableMeasure α 0 s m) < ⊤`, then for the centered law
`μ₀ = μ.map (fun x ↦ x - ∫ y, y ∂μ)`,
`(charFun μ₀ u - charFun (stableMeasure α 0 s 0) u) / |u| ^ α → 0` as `u → 0` (`u ≠ 0`). -/
theorem tendsto_charFun_sub_stable_div_rpow_zero {α : ℝ} {s : ℝ≥0} {m : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hα : α ∈ Ioo 1 2) (hs : 0 < s)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α 0 s m) < ⊤) :
    Tendsto (fun u : ℝ ↦
      (charFun (μ.map (fun x ↦ x - ∫ y, y ∂μ)) u -
        charFun (TauCeti.Probability.stableMeasure α 0 s 0) u) / ((|u| ^ α : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 0) := by
  let _ := hs
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  let ν := TauCeti.Probability.stableMeasure α 0 s m
  let ν₀ := TauCeti.Probability.stableMeasure α 0 s 0
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0, hα.2.le⟩ (by simp) s m
  have _ : IsProbabilityMeasure ν₀ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0, hα.2.le⟩ (by simp) s 0
  let μ_X : ℝ := ∫ y, y ∂μ
  let μ₀ := μ.map (fun x ↦ x - μ_X)
  have _ : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let γ := μ.quantileCoupling ν
  have hγ : TauCeti.IsCoupling γ μ ν := μ.isCoupling_quantileCoupling ν
  let X₀ : ℝ × ℝ → ℝ := fun z ↦ z.1 - μ_X
  let Y₀ : ℝ × ℝ → ℝ := fun z ↦ z.2 - m
  let Δ₀ : ℝ × ℝ → ℝ := fun z ↦ X₀ z - Y₀ z
  have hX₀_meas : Measurable X₀ := by dsimp only [X₀]; fun_prop
  have hY₀_meas : Measurable Y₀ := by dsimp only [Y₀]; fun_prop
  have hΔ₀_meas : Measurable Δ₀ := hX₀_meas.sub hY₀_meas
  have hLawX₀ : HasLaw X₀ μ₀ γ := by
    refine ⟨hX₀_meas.aemeasurable, ?_⟩
    change γ.map ((fun x : ℝ ↦ x - μ_X) ∘ Prod.fst) = μ₀
    rw [← Measure.map_map (by fun_prop) measurable_fst, ← Measure.fst, hγ.fst_eq]
  have hν_center : ν.map (fun y ↦ y - m) = ν₀ := by
    simpa only [← sub_eq_neg_add, Real.sign_one, one_mul, nnNorm_one, sub_self, zero_mul]
      using TauCeti.Probability.stableMeasure_map_affine (α := α) (β := 0) (s := s) (m := m)
        (a := -m) (b := 1) (Or.inl one_ne_zero)
  have hLawY₀ : HasLaw Y₀ ν₀ γ := by
    refine ⟨hY₀_meas.aemeasurable, ?_⟩
    change γ.map ((fun y : ℝ ↦ y - m) ∘ Prod.snd) = ν₀
    rw [← Measure.map_map (by fun_prop) measurable_snd, ← Measure.snd, hγ.snd_eq, hν_center]
  have hmem_sub : MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) (ENNReal.ofReal α) γ :=
    memLp_sub_quantileCoupling_of_wassersteinEDist_lt_top hα.1.le hW
  have hmem_Δ₀ : MemLp Δ₀ (ENNReal.ofReal α) γ := by
    refine (hmem_sub.sub (memLp_const (μ_X - m))).congr_norm hΔ₀_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    dsimp only [Δ₀, X₀, Y₀, Pi.sub_apply]
    exact congrArg norm (by ring)
  have hIntΔ : Integrable (fun z ↦ |Δ₀ z| ^ α) γ := by
    have h1 := hmem_Δ₀.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hα0.le] at h1
    simpa only [Real.norm_eq_abs] using h1
  have hInt_μ : Integrable (fun x : ℝ ↦ x) μ :=
    integrable_id_of_wassersteinEDist_stableMeasure_lt_top ⟨hα.1, hα.2.le⟩ (by simp) hW
  have hInt_ν : Integrable (fun y : ℝ ↦ y) ν :=
    (TauCeti.Probability.integrable_id_stableMeasure_iff ⟨hα0, hα.2.le⟩ (by simp) s m).mpr
      (Or.inr hα.1)
  have hmean_X₀ : ∫ z, X₀ z ∂γ = 0 := by
    have h1 : ∫ z, X₀ z ∂γ = ∫ x, (x - μ_X) ∂μ := by
      rw [← hγ.fst_eq, Measure.fst, integral_map measurable_fst.aemeasurable (by fun_prop)]
    rw [h1, integral_sub hInt_μ (integrable_const μ_X), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hmean_Y₀ : ∫ z, Y₀ z ∂γ = 0 := by
    have h1 : ∫ z, Y₀ z ∂γ = ∫ y, (y - m) ∂ν := by
      rw [← hγ.snd_eq, Measure.snd, integral_map measurable_snd.aemeasurable (by fun_prop)]
    have hν_mean : ∫ y, y ∂ν = m := by
      rw [TauCeti.Probability.integral_id_stableMeasure ⟨hα.1, hα.2.le⟩ (by simp) s m,
        TauCeti.Probability.stableS1Location_of_ne_one hα.1.ne']; ring
    rw [h1, integral_sub hInt_ν (integrable_const m), integral_const, probReal_univ,
      smul_eq_mul, one_mul, hν_mean, sub_self]
  have hΔ₀_int1 : Integrable Δ₀ γ :=
    memLp_one_iff_integrable.mp (hmem_Δ₀.mono_exponent (ENNReal.one_le_ofReal.mpr hα.1.le))
  have hX₀_int1 : Integrable X₀ γ := by
    have hfst : Integrable Prod.fst γ :=
      (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp
        (by rwa [← Measure.fst, hγ.fst_eq])
    exact hfst.sub (integrable_const μ_X)
  have hY₀_int1 : Integrable Y₀ γ := by
    have hsnd : Integrable Prod.snd γ :=
      (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp
        (by rwa [← Measure.snd, hγ.snd_eq])
    exact hsnd.sub (integrable_const m)
  have hmean_Δ₀ : ∫ z, Δ₀ z ∂γ = 0 := by
    dsimp only [Δ₀]
    rw [integral_sub hX₀_int1 hY₀_int1, hmean_X₀, hmean_Y₀, sub_zero]
  have hsum := (tendsto_charFun_quad_remainder_zero hα hY₀_meas hΔ₀_meas hIntΔ).add
    (tendsto_charFun_cross_term_zero hα hY₀_meas hLawY₀ hΔ₀_meas hIntΔ)
  rw [add_zero] at hsum
  refine hsum.congr fun u ↦ ?_
  rw [← add_div]
  congr 1
  have hcf_μ₀ : charFun μ₀ u = ∫ z, Complex.exp (((u * X₀ z : ℝ) : ℂ) * Complex.I) ∂γ := by
    rw [← hLawX₀.map_eq, charFun_apply_real, integral_map hLawX₀.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by push_cast; rfl)
  have hcf_ν₀ : charFun ν₀ u = ∫ z, Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) ∂γ := by
    rw [← hLawY₀.map_eq, charFun_apply_real, integral_map hLawY₀.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by push_cast; rfl)
  have hexp_X : Integrable (fun z ↦ Complex.exp (((u * X₀ z : ℝ) : ℂ) * Complex.I)) γ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hexp_Y : Integrable (fun z ↦ Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I)) γ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hlin_Δ : Integrable (fun z ↦ ((u * Δ₀ z : ℝ) : ℂ) * Complex.I) γ :=
    (hΔ₀_int1.const_mul u).norm.mono' (by fun_prop) (ae_of_all _ fun z ↦ by
      simp [Complex.norm_real])
  have hlin_zero : ∫ z, ((u * Δ₀ z : ℝ) : ℂ) * Complex.I ∂γ = 0 := by
    have h1 : (fun z ↦ ((u * Δ₀ z : ℝ) : ℂ) * Complex.I) =
        fun z ↦ ((u : ℂ) * Complex.I) * (Δ₀ z : ℂ) := by ext z; push_cast; ring
    rw [h1, integral_const_mul, integral_complex_ofReal, hmean_Δ₀, Complex.ofReal_zero, mul_zero]
  have hterm2_int : Integrable (fun z ↦
      (Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1) *
        (((u * Δ₀ z : ℝ) : ℂ) * Complex.I)) γ :=
    integrable_exp_sub_one_mul_I hY₀_meas hΔ₀_meas hΔ₀_int1 u
  have hpt : ∀ z,
      Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((u * Δ₀ z : ℝ) : ℂ) * Complex.I) - 1 -
            ((u * Δ₀ z : ℝ) : ℂ) * Complex.I) +
        (Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1) *
          (((u * Δ₀ z : ℝ) : ℂ) * Complex.I) =
      (Complex.exp (((u * X₀ z : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I)) -
        ((u * Δ₀ z : ℝ) : ℂ) * Complex.I := fun z ↦ by
    have hXY : u * X₀ z = u * Y₀ z + u * Δ₀ z := by dsimp only [Δ₀]; ring
    rw [hXY, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
  have hexp_XY : Integrable (fun z ↦
      Complex.exp (((u * X₀ z : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I)) γ := hexp_X.sub hexp_Y
  have hterm1_int : Integrable (fun z ↦
      Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((u * Δ₀ z : ℝ) : ℂ) * Complex.I) - 1 -
          ((u * Δ₀ z : ℝ) : ℂ) * Complex.I)) γ := by
    have heq : (fun z ↦
        Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((u * Δ₀ z : ℝ) : ℂ) * Complex.I) - 1 -
            ((u * Δ₀ z : ℝ) : ℂ) * Complex.I)) =
        fun z ↦ ((Complex.exp (((u * X₀ z : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I)) -
          ((u * Δ₀ z : ℝ) : ℂ) * Complex.I) -
          (Complex.exp (((u * Y₀ z : ℝ) : ℂ) * Complex.I) - 1) *
            (((u * Δ₀ z : ℝ) : ℂ) * Complex.I) := by
      ext z; linear_combination hpt z
    rw [heq]
    exact (hexp_XY.sub hlin_Δ).sub hterm2_int
  rw [← integral_add hterm1_int hterm2_int, integral_congr_ae (ae_of_all _ hpt),
    integral_sub hexp_XY hlin_Δ, hlin_zero, sub_zero,
    integral_sub hexp_X hexp_Y, hcf_μ₀, hcf_ν₀]

/-- `IsLittleO` form of `tendsto_charFun_sub_stable_div_rpow_zero` at `𝓝 0`:
`charFun μ₀ u - charFun (stableMeasure α 0 s 0) u = o(|u| ^ α)` as `u → 0`. -/
theorem isLittleO_charFun_sub_stable_rpow {α : ℝ} {s : ℝ≥0} {m : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hα : α ∈ Ioo 1 2) (hs : 0 < s)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α 0 s m) < ⊤) :
    (fun u : ℝ ↦ charFun (μ.map (fun x ↦ x - ∫ y, y ∂μ)) u -
      charFun (TauCeti.Probability.stableMeasure α 0 s 0) u) =o[𝓝 0]
      (fun u : ℝ ↦ |u| ^ α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α 0 s 0) :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0, hα.2.le⟩ (by simp) s 0
  have _ : IsProbabilityMeasure (μ.map (fun x ↦ x - ∫ y, y ∂μ)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have ht := (tendsto_charFun_sub_stable_div_rpow_zero hα hs hW).norm
  rw [norm_zero] at ht
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [eventually_nhdsWithin_iff.mp (ht.eventually (gt_mem_nhds hc))] with u hu
  by_cases hu0 : u = 0
  · subst hu0
    simp [Real.zero_rpow hα0.ne']
  · have huα_pos : 0 < |u| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr hu0) α
    have hlt := hu hu0
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg huα_pos.le, div_lt_iff₀ huα_pos] at hlt
    rw [Real.norm_of_nonneg huα_pos.le]
    exact hlt.le

/-! ### 3. Stable Limit Theorem, Uniform CDF Convergence, and `α = 2` Counterpart -/

private lemma norm_pow_sub_pow_le_of_norm_le_one {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (n : ℕ) : ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : z ^ (n + 1) - w ^ (n + 1) = z * (z ^ n - w ^ n) + (z - w) * w ^ n := by ring
    rw [hsplit, Nat.cast_add, Nat.cast_one]
    calc ‖z * (z ^ n - w ^ n) + (z - w) * w ^ n‖
        ≤ ‖z‖ * ‖z ^ n - w ^ n‖ + ‖z - w‖ * ‖w‖ ^ n := by
          simpa only [norm_mul, norm_pow] using norm_add_le (z * (z ^ n - w ^ n)) ((z - w) * w ^ n)
      _ ≤ 1 * ((n : ℝ) * ‖z - w‖) + ‖z - w‖ * 1 :=
          add_le_add (mul_le_mul hz ih (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hw) (norm_nonneg _))
      _ = ((n : ℝ) + 1) * ‖z - w‖ := by ring

private lemma tendsto_charFun_inv_rpow_sum_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α : ℝ} {s : ℝ≥0} {m : ℝ} (hα : α ∈ Ioo 1 2) (hs : 0 < s)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α 0 s m) < ⊤)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map (fun ω ↦
        ((n : ℝ) ^ (1 / α))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ y, y ∂μ))) t)
      atTop (𝓝 (charFun (TauCeti.Probability.stableMeasure α 0 s 0) t)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  let μ_X : ℝ := ∫ y, y ∂μ
  let μ₀ := μ.map (fun x ↦ x - μ_X)
  let ν₀ := TauCeti.Probability.stableMeasure α 0 s 0
  have _ : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have _ : IsProbabilityMeasure ν₀ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0, hα.2.le⟩ (by simp) s 0
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X k ω - μ_X
  have hIndepY : iIndepFun Y P := hIndep.comp (fun _ x ↦ x - μ_X) (fun _ ↦ by fun_prop)
  have hLawY : ∀ k, HasLaw (Y k) μ₀ P := fun k ↦
    ⟨(hLaw k).aemeasurable.sub_const μ_X, by
      change P.map ((fun x : ℝ ↦ x - μ_X) ∘ X k) = μ₀
      rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hLaw k).aemeasurable,
        (hLaw k).map_eq]⟩
  have hcf_eq : ∀ n : ℕ, charFun (P.map (fun ω ↦
      ((n : ℝ) ^ (1 / α))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ_X))) t =
      charFun μ₀ (((n : ℝ) ^ (1 / α))⁻¹ * t) ^ n := fun n ↦ by
    have hsum_eq : (fun ω ↦
        ((n : ℝ) ^ (1 / α))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ_X)) =
        fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, Y k ω := by
      ext ω; simp [Y, Finset.sum_sub_distrib]
    rw [hsum_eq]
    have hmap_comp : P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, Y k ω) =
        (P.map (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω)).map
          (fun x ↦ 0 + ((n : ℝ) ^ (1 / α))⁻¹ * x) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLawY k).aemeasurable)]
      congr 1; ext ω; simp
    rw [hmap_comp, TauCeti.Probability.charFun_map_affine]
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    rw [show (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) = fun ω ↦ ∑ k : Fin n, Y k.val ω from
        funext fun ω ↦ (Fin.sum_univ_eq_sum_range (fun k ↦ Y k ω) n).symm,
      congr_fun ((hIndepY.precomp Fin.val_injective).charFun_map_fun_sum_eq_prod
        (fun k : Fin n ↦ (hLawY k.val).aemeasurable)) (((n : ℝ) ^ (1 / α))⁻¹ * t)]
    simp only [Finset.prod_apply, (hLawY _).map_eq, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  change Tendsto (fun n : ℕ ↦ charFun (P.map (fun ω ↦
      ((n : ℝ) ^ (1 / α))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ_X))) t)
    atTop (𝓝 (charFun ν₀ t))
  simp_rw [hcf_eq]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have hν₀_cf : ∀ u : ℝ, charFun ν₀ u = Complex.exp ((-|(s : ℝ) * u| ^ α : ℝ) : ℂ) := fun u ↦ by
      rw [TauCeti.Probability.charFun_stableMeasure ⟨hα0, hα.2.le⟩ (by simp)]
      simp only [zero_mul, Complex.ofReal_zero, zero_add]
      congr 1
      exact Complex.ext (by simp [hα0.ne'])
        (by rw [TauCeti.Probability.stableCharacteristicExponent_im_eq_mul]; simp)
    have hν₀_pow : ∀ n : ℕ, 1 ≤ n →
        charFun ν₀ (((n : ℝ) ^ (1 / α))⁻¹ * t) ^ n = charFun ν₀ t := fun n hn ↦ by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hrp : 0 < ((n : ℝ) ^ (1 / α))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hn0 _)
      rw [hν₀_cf, hν₀_cf, ← Complex.exp_nat_mul]
      congr 1
      have hscale : (n : ℝ) * |(s : ℝ) * (((n : ℝ) ^ (1 / α))⁻¹ * t)| ^ α =
          |(s : ℝ) * t| ^ α := by
        rw [show (s : ℝ) * (((n : ℝ) ^ (1 / α))⁻¹ * t) =
            ((n : ℝ) ^ (1 / α))⁻¹ * ((s : ℝ) * t) by ring,
          abs_mul, abs_of_pos hrp, Real.mul_rpow hrp.le (abs_nonneg _),
          Real.inv_rpow (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le,
          one_div_mul_cancel hα0.ne', Real.rpow_one, ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_neg, hscale]
    have hu_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / α))⁻¹ * t) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop
          (by positivity : (0 : ℝ) < 1 / α)).comp tendsto_natCast_atTop_atTop)).mul_const t) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact mul_ne_zero (inv_ne_zero (Real.rpow_pos_of_pos
        (Nat.cast_pos.mpr (by omega)) _).ne') ht
    have hexp_lim :=
      ((tendsto_charFun_sub_stable_div_rpow_zero hα hs hW).comp hu_zero).norm.const_mul (|t| ^ α)
    rw [norm_zero, mul_zero] at hexp_lim
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_lim)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hrp : 0 < ((n : ℝ) ^ (1 / α))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hn0 _)
    let u_n : ℝ := ((n : ℝ) ^ (1 / α))⁻¹ * t
    have hu_n_rpow : |u_n| ^ α = |t| ^ α / (n : ℝ) := by
      dsimp only [u_n]
      rw [abs_mul, abs_of_pos hrp, Real.mul_rpow hrp.le (abs_nonneg t),
        Real.inv_rpow (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le,
        one_div_mul_cancel hα0.ne', Real.rpow_one, div_eq_inv_mul]
    rw [← hν₀_pow n hn]
    calc ‖charFun μ₀ u_n ^ n - charFun ν₀ u_n ^ n‖
        ≤ (n : ℝ) * ‖charFun μ₀ u_n - charFun ν₀ u_n‖ :=
          norm_pow_sub_pow_le_of_norm_le_one (norm_charFun_le_one _) (norm_charFun_le_one _) n
      _ = |t| ^ α * ‖(charFun μ₀ u_n - charFun ν₀ u_n) / ((|u_n| ^ α : ℝ) : ℂ)‖ := by
          have htα_pos : 0 < |t| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr ht) α
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α),
            hu_n_rpow]
          field_simp [hn0.ne', htα_pos.ne']

/-- **Generalized `α`-stable central limit theorem (`ProbabilityMeasure` form)**:
for `1 < α < 2`, `0 < s`, and `m : ℝ`, if `μ` is a probability measure with
`wassersteinEDist (ENNReal.ofReal α) μ (stableMeasure α 0 s m) < ⊤`, then for i.i.d. random
variables `(X k)` with law `μ`, the laws of
`((n : ℝ) ^ (1 / α))⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * ∫ y, y ∂μ)` converge weakly in
`ProbabilityMeasure ℝ` to `stableMeasure α 0 s 0`. -/
theorem tendsto_probabilityMeasure_inv_rpow_sum_sub_of_wassersteinEDist_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {α : ℝ} {s : ℝ≥0} {m : ℝ}
    (hα : α ∈ Ioo 1 2) (hs : 0 < s)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α 0 s m) < ⊤)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦
          ((n : ℝ) ^ (1 / α))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ y, y ∂μ)),
        (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul
          ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable).sub_const _))).mpr
          inferInstance⟩)
      atTop
      (𝓝 ⟨TauCeti.Probability.stableMeasure α 0 s 0,
        TauCeti.Probability.isProbabilityMeasure_stableMeasure
          ⟨zero_lt_one.trans hα.1, hα.2.le⟩ (by simp) s 0⟩) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦
    tendsto_charFun_inv_rpow_sum_sub hα hs hW hIndep hLaw t

/-- **Generalized `α`-stable central limit theorem (`TendstoInDistribution` form)**:
for `1 < α < 2`, `0 < s`, and `m : ℝ`, if `μ` is a probability measure with
`wassersteinEDist (ENNReal.ofReal α) μ (stableMeasure α 0 s m) < ⊤`, then for i.i.d. random
variables `(X k)` with law `μ` and `HasLaw Z (stableMeasure α 0 s 0) P'`,
`((n : ℝ) ^ (1 / α))⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * ∫ y, y ∂μ) → Z` in distribution. -/
theorem tendstoInDistribution_inv_rpow_sum_sub_of_wassersteinEDist_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {α : ℝ} {s : ℝ≥0} {m : ℝ} (hα : α ∈ Ioo 1 2) (hs : 0 < s)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α 0 s m) < ⊤)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hZ : HasLaw Z (TauCeti.Probability.stableMeasure α 0 s 0) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        ((n : ℝ) ^ (1 / α))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ y, y ∂μ))
      atTop Z (fun _ ↦ P) P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ aemeasurable_const.mul
      ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable).sub_const _))
    hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]
  exact tendsto_charFun_inv_rpow_sum_sub hα hs hW hIndep hLaw t

/-- **Pólya uniform CDF convergence under finite critical `W_α` distance**:
under the hypotheses of `tendsto_probabilityMeasure_inv_rpow_sum_sub_of_wassersteinEDist_lt_top`,
the Kolmogorov–Smirnov CDF distance to `stableMeasure α 0 s 0` converges to `0` as `n → ∞`. -/
theorem tendsto_sSup_abs_cdf_inv_rpow_sum_sub_of_wassersteinEDist_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {α : ℝ} {s : ℝ≥0} {m : ℝ}
    (hα : α ∈ Ioo 1 2) (hs : 0 < s)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α 0 s m) < ⊤)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦
        |cdf (P.map (fun ω ↦
            ((n : ℝ) ^ (1 / α))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ y, y ∂μ))) x -
          cdf (TauCeti.Probability.stableMeasure α 0 s 0) x|))
      atTop (𝓝 0) := by
  let ν₀ := TauCeti.Probability.stableMeasure α 0 s 0
  have _ : IsProbabilityMeasure ν₀ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure
      ⟨zero_lt_one.trans hα.1, hα.2.le⟩ (by simp) s 0
  have _ : NullSingletonClass (ν₀.map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]
    exact ⟨TauCeti.Probability.stableMeasure_singleton hs⟩
  have hT_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ y, y ∂μ)) P :=
    fun n ↦ aemeasurable_const.mul
      ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable).sub_const _)
  have hdist := tendstoInDistribution_inv_rpow_sum_sub_of_wassersteinEDist_lt_top hα hs hW
    hIndep hLaw (Z := (id : ℝ → ℝ)) (P' := ν₀) ⟨aemeasurable_id, Measure.map_id⟩
  have hcdf := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_sub hT_meas aemeasurable_id).mp hdist
  rwa [Measure.map_id] at hcdf

/-- **Gaussian boundary counterpart (`α = 2`)**:
for `s : ℝ≥0` and `m : ℝ`, if `μ` is a probability measure on `ℝ` with
`wassersteinEDist 2 μ (stableMeasure 2 0 s m) < ⊤`, then for i.i.d. random variables `(X k)` with
law `μ` and `HasLaw Z (gaussianReal 0 ⟨Var[id; μ], variance_nonneg id μ⟩) P'`,
`(√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * ∫ y, y ∂μ) → Z` in distribution. -/
theorem tendstoInDistribution_inv_sqrt_sum_sub_of_wassersteinEDist_two_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {s : ℝ≥0} {m : ℝ}
    (hW : TauCeti.wassersteinEDist 2 μ (TauCeti.Probability.stableMeasure 2 0 s m) < ⊤)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hZ : HasLaw Z (gaussianReal 0 ⟨Var[id; μ], variance_nonneg id μ⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ y, y ∂μ))
      atTop Z (fun _ ↦ P) P' := by
  have hmem_μ : MemLp id 2 μ :=
    memLp_two_id_of_wassersteinEDist_stableMeasure_two_lt_top (by simp) hW
  have hX0_mem : MemLp (X 0) 2 P := by
    rw [← (hLaw 0).map_eq] at hmem_μ
    exact hmem_μ.comp_of_map (hLaw 0).aemeasurable
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(hLaw i).aemeasurable, (hLaw 0).aemeasurable, (hLaw i).map_eq.trans (hLaw 0).map_eq.symm⟩
  have hmean_eq : P[X 0] = ∫ y, y ∂μ := (hLaw 0).integral_eq
  have hvar_eq : Var[X 0; P] = Var[id; μ] := by
    rw [← (hLaw 0).map_eq, variance_map aemeasurable_id (hLaw 0).aemeasurable]; rfl
  have hvar_nnreal : Var[X 0; P].toNNReal = ⟨Var[id; μ], variance_nonneg id μ⟩ := by
    ext
    exact (Real.coe_toNNReal _ (variance_nonneg _ _)).trans hvar_eq
  have hZ' : HasLaw Z (gaussianReal 0 Var[X 0; P].toNNReal) P' := by rwa [hvar_nnreal]
  simpa only [hmean_eq] using
    tendstoInDistribution_inv_sqrt_mul_sum_sub hZ' hX0_mem hIndep hident

/-! ### 4. Non-Vacuity Witness: Nonlinearly Perturbed Symmetric Stable Law -/

/-- Nonlinearly perturbed symmetric `α`-stable law obtained by pushing
`stableMeasure α 0 s m` forward along `y ↦ y + Real.sin y + 2`. -/
def perturbedStableMeasure (α : ℝ) (s : ℝ≥0) (m : ℝ) : Measure ℝ :=
  (TauCeti.Probability.stableMeasure α 0 s m).map (fun y ↦ y + Real.sin y + 2)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.perturbedStableMeasure`. -/
theorem perturbedStableMeasure_def (α : ℝ) (s : ℝ≥0) (m : ℝ) :
    perturbedStableMeasure α s m =
      (TauCeti.Probability.stableMeasure α 0 s m).map (fun y ↦ y + Real.sin y + 2) := (rfl)

/-- For `0 < α ≤ 2`, `perturbedStableMeasure α s m` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_perturbedStableMeasure {α : ℝ} (hα : α ∈ Ioc 0 2)
    (s : ℝ≥0) (m : ℝ) : IsProbabilityMeasure (perturbedStableMeasure α s m) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α 0 s m) :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by simp) s m
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- For every exponent `p : ℝ≥0∞` and all `α, s, m`, the `p`-Wasserstein distance between
`perturbedStableMeasure α s m` and `stableMeasure α 0 s m` is at most `3`. -/
theorem wassersteinEDist_perturbedStableMeasure_le (p : ℝ≥0∞) (α : ℝ) (s : ℝ≥0) (m : ℝ) :
    TauCeti.wassersteinEDist p (perturbedStableMeasure α s m)
      (TauCeti.Probability.stableMeasure α 0 s m) ≤ 3 := by
  by_cases hv : α ∈ Ioc 0 2
  · have _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α 0 s m) :=
      TauCeti.Probability.isProbabilityMeasure_stableMeasure hv (by simp) s m
    rw [TauCeti.wassersteinEDist_comm measurable_edist, perturbedStableMeasure_def]
    refine (TauCeti.wassersteinEDist_map_le measurable_edist (by fun_prop) p).trans ?_
    have hbd : ∀ y : ℝ, edist y (y + Real.sin y + 2) ≤ (3 : ℝ≥0∞) := fun y ↦ by
      rw [edist_dist, Real.dist_eq, show y - (y + Real.sin y + 2) = -(Real.sin y + 2) by ring,
        abs_neg]
      have h3 : |Real.sin y + 2| ≤ 3 := by
        calc |Real.sin y + 2| ≤ |Real.sin y| + |2| := abs_add_le _ _
          _ ≤ 1 + 2 := add_le_add (Real.abs_sin_le_one y) (by norm_num)
          _ = 3 := by norm_num
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h3
    calc eLpNorm (fun y : ℝ ↦ edist y (y + Real.sin y + 2)) p
          (TauCeti.Probability.stableMeasure α 0 s m)
        ≤ eLpNorm (fun _ : ℝ ↦ (3 : ℝ≥0∞)) p
            (TauCeti.Probability.stableMeasure α 0 s m) :=
          eLpNorm_mono_eNorm
            (measurable_edist.comp (measurable_id.prodMk (by fun_prop))).aestronglyMeasurable
            fun y ↦ by simpa only [eNorm_eq_self] using hbd y
      _ ≤ 3 := by
          rcases eq_or_ne p 0 with rfl | hp0
          · rw [eLpNorm_exponent_zero (by fun_prop)]; exact bot_le
          · rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _), measure_univ,
              ENNReal.one_rpow, eNorm_eq_self, mul_one]
  · have hnot : ¬ (α ∈ Ioc 0 2 ∧ |(0 : ℝ)| ≤ 1) := fun h ↦ hv h.1
    rw [perturbedStableMeasure_def, TauCeti.Probability.stableMeasure_of_not_valid hnot,
      Measure.map_zero, TauCeti.wassersteinEDist_self]
    exact bot_le

/-- For every exponent `p : ℝ≥0∞` and all `α, s, m`,
`wassersteinEDist p (perturbedStableMeasure α s m) (stableMeasure α 0 s m) < ⊤`. -/
theorem wassersteinEDist_perturbedStableMeasure_lt_top (p : ℝ≥0∞) (α : ℝ) (s : ℝ≥0) (m : ℝ) :
    TauCeti.wassersteinEDist p (perturbedStableMeasure α s m)
      (TauCeti.Probability.stableMeasure α 0 s m) < ⊤ :=
  (wassersteinEDist_perturbedStableMeasure_le p α s m).trans_lt (by norm_num)

/-- For `1 < α < 2` and `0 < s`, `perturbedStableMeasure α s m` has infinite `α`-th absolute
moment (`¬ Integrable (fun x ↦ |x| ^ α) (perturbedStableMeasure α s m)`). -/
theorem not_integrable_abs_rpow_perturbedStableMeasure {α : ℝ} {s : ℝ≥0}
    (hα : α ∈ Ioo 1 2) (hs : 0 < s) (m : ℝ) :
    ¬ Integrable (fun x : ℝ ↦ |x| ^ α) (perturbedStableMeasure α s m) := by
  intro hint
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have htrans := (integrable_abs_rpow_iff_of_wassersteinEDist_lt_top hα0
    (wassersteinEDist_perturbedStableMeasure_lt_top (ENNReal.ofReal α) α s m)).mp hint
  rw [TauCeti.Probability.integrable_abs_rpow_stableMeasure_iff ⟨hα0, hα.2.le⟩ (by simp) hα0]
    at htrans
  rcases htrans with rfl | htwo | hlt
  · exact hs.ne' rfl
  · exact hα.2.ne htwo
  · exact lt_irrefl α hlt

/-- For `1 < α ≤ 2`, `perturbedStableMeasure α s m` has strictly larger mean than
`stableMeasure α 0 s m`, hence `perturbedStableMeasure α s m ≠ stableMeasure α 0 s m`. -/
theorem perturbedStableMeasure_ne_stableMeasure {α : ℝ} (hα : α ∈ Ioc 1 2)
    (s : ℝ≥0) (m : ℝ) :
    perturbedStableMeasure α s m ≠ TauCeti.Probability.stableMeasure α 0 s m := by
  intro heq
  let ν := TauCeti.Probability.stableMeasure α 0 s m
  have hα0 : α ∈ Ioc 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα0 (by simp) s m
  have hInt_ν : Integrable (fun y : ℝ ↦ y) ν :=
    (TauCeti.Probability.integrable_id_stableMeasure_iff hα0 (by simp) s m).mpr (Or.inr hα.1)
  have hsin_int : Integrable (fun y : ℝ ↦ Real.sin y + 2) ν :=
    Integrable.of_bound (by fun_prop) 3 (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]
      calc |Real.sin y + 2| ≤ |Real.sin y| + |2| := abs_add_le _ _
        _ ≤ 1 + 2 := add_le_add (Real.abs_sin_le_one y) (by norm_num)
        _ = 3 := by norm_num)
  have hmean_pert : ∫ x, x ∂(perturbedStableMeasure α s m) =
      ∫ y, y ∂ν + ∫ y, (Real.sin y + 2) ∂ν := by
    rw [perturbedStableMeasure_def]
    change ∫ x, id x ∂(ν.map (fun y ↦ y + Real.sin y + 2)) = _
    rw [integral_map (by fun_prop) aestronglyMeasurable_id]
    simp only [id_eq]
    have hsplit : (fun y : ℝ ↦ y + Real.sin y + 2) = fun y ↦ y + (Real.sin y + 2) := by
      ext y; ring
    rw [hsplit, integral_add hInt_ν hsin_int]
  have hge_one : 1 ≤ ∫ y, (Real.sin y + 2) ∂ν := by
    have h1 : ∫ _ : ℝ, (1 : ℝ) ∂ν ≤ ∫ y, (Real.sin y + 2) ∂ν :=
      integral_mono (integrable_const 1) hsin_int fun y ↦ by linarith [Real.neg_one_le_sin y]
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h1
  rw [heq] at hmean_pert
  linarith

/-- Non-vacuity specialization of
`tendstoInDistribution_inv_rpow_sum_sub_of_wassersteinEDist_lt_top` to
`perturbedStableMeasure α s m` (`1 < α < 2`, `0 < s`). -/
theorem tendstoInDistribution_inv_rpow_sum_sub_perturbedStableMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {α : ℝ} {s : ℝ≥0} {m : ℝ}
    (hα : α ∈ Ioo 1 2) (hs : 0 < s)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) (perturbedStableMeasure α s m) P)
    (hZ : HasLaw Z (TauCeti.Probability.stableMeasure α 0 s 0) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        ((n : ℝ) ^ (1 / α))⁻¹ *
          (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ y, y ∂perturbedStableMeasure α s m))
      atTop Z (fun _ ↦ P) P' := by
  have _ := isProbabilityMeasure_perturbedStableMeasure ⟨zero_lt_one.trans hα.1, hα.2.le⟩ s m
  exact tendstoInDistribution_inv_rpow_sum_sub_of_wassersteinEDist_lt_top hα hs
    (wassersteinEDist_perturbedStableMeasure_lt_top (ENNReal.ofReal α) α s m) hIndep hLaw hZ

/-- Non-vacuity specialization of
`tendsto_sSup_abs_cdf_inv_rpow_sum_sub_of_wassersteinEDist_lt_top` to
`perturbedStableMeasure α s m` (`1 < α < 2`, `0 < s`). -/
theorem tendsto_sSup_abs_cdf_inv_rpow_sum_sub_perturbedStableMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {α : ℝ} {s : ℝ≥0} {m : ℝ}
    (hα : α ∈ Ioo 1 2) (hs : 0 < s)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) (perturbedStableMeasure α s m) P) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦
        |cdf (P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ *
            (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ y, y ∂perturbedStableMeasure α s m))) x -
          cdf (TauCeti.Probability.stableMeasure α 0 s 0) x|))
      atTop (𝓝 0) := by
  have _ := isProbabilityMeasure_perturbedStableMeasure ⟨zero_lt_one.trans hα.1, hα.2.le⟩ s m
  exact tendsto_sSup_abs_cdf_inv_rpow_sum_sub_of_wassersteinEDist_lt_top hα hs
    (wassersteinEDist_perturbedStableMeasure_lt_top (ENNReal.ofReal α) α s m) hIndep hLaw

/-- Non-vacuity specialization of
`tendstoInDistribution_inv_sqrt_sum_sub_of_wassersteinEDist_two_lt_top` to
`perturbedStableMeasure 2 s m`. -/
theorem tendstoInDistribution_inv_sqrt_sum_sub_perturbedStableMeasure_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {s : ℝ≥0} {m : ℝ}
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) (perturbedStableMeasure 2 s m) P)
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨Var[id; perturbedStableMeasure 2 s m],
        variance_nonneg id (perturbedStableMeasure 2 s m)⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (√(n : ℝ))⁻¹ *
          (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ y, y ∂perturbedStableMeasure 2 s m))
      atTop Z (fun _ ↦ P) P' := by
  have _ := isProbabilityMeasure_perturbedStableMeasure ⟨two_pos, le_rfl⟩ s m
  exact tendstoInDistribution_inv_sqrt_sum_sub_of_wassersteinEDist_two_lt_top
    (wassersteinEDist_perturbedStableMeasure_lt_top 2 2 s m) hIndep hLaw hZ

/-- **Joint intended-domain non-vacuity witness** on `(ℕ → ℝ, Measure.infinitePi ...)`:
for every `α ∈ (1, 2)`, `0 < s`, and `m : ℝ`, there exist a probability space `(ℕ → ℝ, P)` and an
i.i.d. sequence `X : ℕ → (ℕ → ℝ) → ℝ` with law `perturbedStableMeasure α s m` simultaneously
realizing all hypotheses and conclusions of the `W_α` stable limit theorem while
`perturbedStableMeasure α s m` is non-stable and has infinite `α`-th moment. -/
private theorem exists_perturbedStableMeasure_limit_witness {α : ℝ} {s : ℝ≥0}
    (hα : α ∈ Ioo 1 2) (hs : 0 < s) (m : ℝ) :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (X : ℕ → (ℕ → ℝ) → ℝ),
      iIndepFun X P ∧
      (∀ k, HasLaw (X k) (perturbedStableMeasure α s m) P) ∧
      TauCeti.wassersteinEDist (ENNReal.ofReal α) (perturbedStableMeasure α s m)
        (TauCeti.Probability.stableMeasure α 0 s m) < ⊤ ∧
      perturbedStableMeasure α s m ≠ TauCeti.Probability.stableMeasure α 0 s m ∧
      ¬ Integrable (fun x : ℝ ↦ |x| ^ α) (perturbedStableMeasure α s m) ∧
      Tendsto (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦
          |cdf (P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ *
              (∑ k ∈ Finset.range n, X k ω -
                (n : ℝ) * ∫ y, y ∂perturbedStableMeasure α s m))) x -
            cdf (TauCeti.Probability.stableMeasure α 0 s 0) x|))
        atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure (perturbedStableMeasure α s m) :=
    isProbabilityMeasure_perturbedStableMeasure ⟨zero_lt_one.trans hα.1, hα.2.le⟩ s m
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ perturbedStableMeasure α s m)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hIndep : iIndepFun X P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hLaw : ∀ k, HasLaw (X k) (perturbedStableMeasure α s m) P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ perturbedStableMeasure α s m) k).map_eq⟩
  exact ⟨P, inferInstance, X, hIndep, hLaw,
    wassersteinEDist_perturbedStableMeasure_lt_top (ENNReal.ofReal α) α s m,
    perturbedStableMeasure_ne_stableMeasure ⟨hα.1, hα.2.le⟩ s m,
    not_integrable_abs_rpow_perturbedStableMeasure hα hs m,
    tendsto_sSup_abs_cdf_inv_rpow_sum_sub_perturbedStableMeasure hα hs hIndep hLaw⟩

end PaperLib.ProbabilityTheory
