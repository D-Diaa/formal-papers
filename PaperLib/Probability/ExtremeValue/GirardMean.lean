module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Girard's Asymptotic Expansion of the Log-Log Harmonic Mean

Exact finite-sample bounds and asymptotic expansions for the shifted and unshifted log-log harmonic
means `girardLogLogMean` and `girardLogLogMean₀` introduced in Girard (2004) and Gardes–Girard
(2006) for semi-parametric estimation of the Weibull tail coefficient.

## Main declarations

* `ProbabilityTheory.girardLogLogMean`, `ProbabilityTheory.girardLogLogMean_def`,
  `ProbabilityTheory.girardLogLogMean_apply`, `ProbabilityTheory.girardLogLogMean₀`,
  `ProbabilityTheory.girardLogLogMean₀_def`, `ProbabilityTheory.girardLogLogMean₀_apply`,
  `ProbabilityTheory.girardLogLogMean₀_one`: shifted and unshifted log-log harmonic means.
* `ProbabilityTheory.girardLogLogMean_eq_avg_log_one_add`,
  `ProbabilityTheory.girardLogLogMean₀_eq_avg_log_one_add`,
  `ProbabilityTheory.girardLogLogMean_pos`, `ProbabilityTheory.girardLogLogMean₀_pos`:
  exact `log (1 + ·)` representations and strict positivity.
* `ProbabilityTheory.sub_half_sq_le_log_one_add`,
  `ProbabilityTheory.log_one_add_le_sub_half_sq_add_third_cube`: second- and third-order Taylor
  bounds for `Real.log (1 + x)` on `[0, ∞)`.
* `ProbabilityTheory.sub_log_le_sum_log_div`, `ProbabilityTheory.sum_log_div_le`,
  `ProbabilityTheory.two_mul_sub_sq_log_sub_le_sum_log_div_sq`,
  `ProbabilityTheory.sum_log_div_sq_le`, `ProbabilityTheory.sum_log_div_cube_le_six_mul`,
  `ProbabilityTheory.sum_log_div_cube_le`, `ProbabilityTheory.sub_one_sub_log_le_sum_log_div₀`,
  `ProbabilityTheory.sum_log_div₀_le`,
  `ProbabilityTheory.two_mul_sub_two_sub_sq_log_sub_le_sum_log_div₀_sq`,
  `ProbabilityTheory.sum_log_div₀_sq_le`, `ProbabilityTheory.sum_log_div₀_cube_le_six_mul`,
  `ProbabilityTheory.sum_log_div₀_cube_le`: integral comparison bounds (`m = 1, 2, 3`).
* `ProbabilityTheory.abs_log_mul_girardLogLogMean_sub_le`,
  `ProbabilityTheory.abs_log_mul_girardLogLogMean₀_sub_le`,
  `ProbabilityTheory.abs_inv_log_mul_girardLogLogMean_sub_le`: explicit finite-sample error bounds.
* `ProbabilityTheory.tendsto_log_mul_girardLogLogMean`,
  `ProbabilityTheory.tendsto_log_mul_girardLogLogMean₀`,
  `ProbabilityTheory.tendsto_girardLogLogMean₀_div_asymptotic`,
  `ProbabilityTheory.exists_decomp_inv_log_mul_girardLogLogMean`,
  `ProbabilityTheory.tendsto_sqrt_mul_inv_log_mul_girardLogLogMean_sub`: asymptotic limits and
  two-term remainder decomposition for intermediate sequences.
-/

public section

open Filter Finset MeasureTheory Real Set Topology

namespace ProbabilityTheory

/-! ### 1. Definitions, Exact Identities, and Positivity -/

section Definitions

/-- Girard's shifted finite-sample log-log harmonic mean
`k⁻¹ * ∑_{i=1}^k log (log ((n + 1) / i)) - log (log ((n + 1) / (k + 1)))`. -/
noncomputable def girardLogLogMean (n k : ℕ) : ℝ :=
  (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, Real.log (Real.log (((n : ℝ) + 1) / (i : ℝ)))) -
    Real.log (Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1)))

/-- Function-level unfolding of `ProbabilityTheory.girardLogLogMean`. -/
theorem girardLogLogMean_def (n : ℕ) :
    girardLogLogMean n = fun k : ℕ ↦
      (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, Real.log (Real.log (((n : ℝ) + 1) / (i : ℝ)))) -
        Real.log (Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1))) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.girardLogLogMean`. -/
@[simp, grind =]
theorem girardLogLogMean_apply (n k : ℕ) :
    girardLogLogMean n k =
      (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, Real.log (Real.log (((n : ℝ) + 1) / (i : ℝ)))) -
        Real.log (Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1))) := by rfl

/-- Girard's unshifted finite-sample log-log harmonic mean
`k⁻¹ * ∑_{i=1}^k log (log (n / i)) - log (log (n / k))`. -/
noncomputable def girardLogLogMean₀ (n k : ℕ) : ℝ :=
  (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, Real.log (Real.log ((n : ℝ) / (i : ℝ)))) -
    Real.log (Real.log ((n : ℝ) / (k : ℝ)))

/-- Function-level unfolding of `ProbabilityTheory.girardLogLogMean₀`. -/
theorem girardLogLogMean₀_def (n : ℕ) :
    girardLogLogMean₀ n = fun k : ℕ ↦
      (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, Real.log (Real.log ((n : ℝ) / (i : ℝ)))) -
        Real.log (Real.log ((n : ℝ) / (k : ℝ))) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.girardLogLogMean₀`. -/
@[simp, grind =]
theorem girardLogLogMean₀_apply (n k : ℕ) :
    girardLogLogMean₀ n k =
      (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, Real.log (Real.log ((n : ℝ) / (i : ℝ)))) -
        Real.log (Real.log ((n : ℝ) / (k : ℝ))) := by rfl

/-- At `k = 1`, the unshifted log-log harmonic mean `girardLogLogMean₀ n 1` vanishes identically. -/
@[grind =]
theorem girardLogLogMean₀_one (n : ℕ) : girardLogLogMean₀ n 1 = 0 := by simp

private lemma avg_log_log_div_sub {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hkb : (k : ℝ) ≤ b)
    (hba : b < a) :
    (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, Real.log (Real.log (a / (i : ℝ)))) -
        Real.log (Real.log (a / b)) =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
        Real.log (1 + Real.log (b / (i : ℝ)) / Real.log (a / b)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb_pos : 0 < b := by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have ha_pos : 0 < a := hb_pos.trans hba
  have hL_pos : 0 < Real.log (a / b) := Real.log_pos ((one_lt_div hb_pos).mpr hba)
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      Real.log (Real.log (a / (i : ℝ))) = Real.log (Real.log (a / b)) +
        Real.log (1 + Real.log (b / (i : ℝ)) / Real.log (a / b)) := fun i hi ↦ by
    simp only [Finset.mem_Icc] at hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi.1
    have hbi_nn : 0 ≤ Real.log (b / (i : ℝ)) := Real.log_nonneg ((one_le_div hi_pos).mpr
      ((show (i : ℝ) ≤ (k : ℝ) by exact_mod_cast hi.2).trans hkb))
    have hfac_pos : 0 < 1 + Real.log (b / (i : ℝ)) / Real.log (a / b) := by
      linarith [div_nonneg hbi_nn hL_pos.le]
    have hsplit : a / (i : ℝ) = (a / b) * (b / (i : ℝ)) := by field_simp [hb_pos.ne', hi_pos.ne']
    have harg : Real.log (a / (i : ℝ)) =
        Real.log (a / b) * (1 + Real.log (b / (i : ℝ)) / Real.log (a / b)) := by
      rw [hsplit, Real.log_mul (div_pos ha_pos hb_pos).ne' (div_pos hb_pos hi_pos).ne']
      field_simp [hL_pos.ne']
    rw [harg, Real.log_mul hL_pos.ne' hfac_pos.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show k + 1 - 1 = k by omega, nsmul_eq_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hk_pos.ne', one_mul, add_sub_cancel_left]

/-- For `1 ≤ k < n`, `girardLogLogMean n k` equals the average of
`log (1 + log ((k + 1) / i) / log ((n + 1) / (k + 1)))` over `1 ≤ i ≤ k`. -/
theorem girardLogLogMean_eq_avg_log_one_add {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    girardLogLogMean n k =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
        Real.log (1 + Real.log (((k : ℝ) + 1) / (i : ℝ)) /
          Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1))) :=
  avg_log_log_div_sub hk (by linarith) (by exact_mod_cast Nat.succ_lt_succ hkn)

/-- For `1 ≤ k < n`, `girardLogLogMean₀ n k` equals the average of
`log (1 + log (k / i) / log (n / k))` over `1 ≤ i ≤ k`. -/
theorem girardLogLogMean₀_eq_avg_log_one_add {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    girardLogLogMean₀ n k =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
        Real.log (1 + Real.log ((k : ℝ) / (i : ℝ)) / Real.log ((n : ℝ) / (k : ℝ))) :=
  avg_log_log_div_sub hk le_rfl (by exact_mod_cast hkn)

/-- Strict positivity of `girardLogLogMean n k` for `1 ≤ k < n`. -/
theorem girardLogLogMean_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    0 < girardLogLogMean n k := by
  rw [girardLogLogMean_eq_avg_log_one_add hk hkn]
  have hL_pos : 0 < Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr (by exact_mod_cast Nat.succ_lt_succ hkn))
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hk)) (Finset.sum_pos (fun i hi ↦ ?_)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩)
  simp only [Finset.mem_Icc] at hi
  exact Real.log_pos (lt_add_of_pos_right 1 (div_pos
    (Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hi.1)).mpr
      (by exact_mod_cast Nat.lt_succ_of_le hi.2))) hL_pos))

/-- Strict positivity of `girardLogLogMean₀ n k` for `2 ≤ k < n`. -/
theorem girardLogLogMean₀_pos {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    0 < girardLogLogMean₀ n k := by
  rw [girardLogLogMean₀_eq_avg_log_one_add (by omega) hkn]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < Real.log ((n : ℝ) / (k : ℝ)) :=
    Real.log_pos ((one_lt_div hk_pos).mpr (by exact_mod_cast hkn))
  refine mul_pos (inv_pos.mpr hk_pos) (Finset.sum_pos' (fun i hi ↦ ?_)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩)
  · simp only [Finset.mem_Icc] at hi
    exact Real.log_nonneg (le_add_of_nonneg_right (div_nonneg
      (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hi.1)).mpr (by exact_mod_cast hi.2)))
      hL_pos.le))
  · exact Real.log_pos (lt_add_of_pos_right 1 (div_pos (by
      simpa using Real.log_pos (by exact_mod_cast hk : (1 : ℝ) < (k : ℝ))) hL_pos))

end Definitions

/-! ### 2. Elementary Taylor Bounds for `log (1 + x)` -/

section TaylorBounds

/-- Second-order Taylor lower bound `x - x ^ 2 / 2 ≤ log (1 + x)` for `0 ≤ x`. -/
theorem sub_half_sq_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hf_deriv : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have ht_pos : 0 < 1 + t := by linarith [ht.1]
    refine ((((hasDerivAt_id t).const_add 1).log ht_pos.ne').sub
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [ht_pos.ne']; ring
  have h0x := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
    (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf_deriv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ div_nonneg (sq_nonneg t) (by linarith [(interior_subset ht).1]))
    ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [f, add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero] at h0x
  linarith

/-- Third-order Taylor upper bound `log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3` for `0 ≤ x`. -/
theorem log_one_add_le_sub_half_sq_add_third_cube {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
  have hg_deriv : ∀ t ∈ Set.Icc 0 x, HasDerivAt g (t ^ 3 / (1 + t)) t := fun t ht ↦ by
    have ht_pos : 0 < 1 + t := by linarith [ht.1]
    refine (((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 3 t).div_const 3))).sub
      (((hasDerivAt_id t).const_add 1).log ht_pos.ne')).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [ht_pos.ne']; ring
  have h0x := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ div_nonneg (pow_nonneg (interior_subset ht).1 3)
      (by linarith [(interior_subset ht).1]))
    ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.log_one] at h0x
  linarith

end TaylorBounds

/-! ### 3. Finite-Sample Integral Comparison Bounds -/

section IntegralComparison

private lemma Ico_succ_right_eq_Icc (a b : ℕ) : Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext x; simp

private noncomputable def logDivAntideriv (m : ℕ) (a x : ℝ) : ℝ :=
  x * ∑ j ∈ Finset.range (m + 1),
    ((m.factorial : ℝ) / (j.factorial : ℝ)) * Real.log (a / x) ^ j

private lemma hasDerivAt_logDivAntideriv (m : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (logDivAntideriv m a) (Real.log (a / x) ^ m) x := by
  let u : ℝ → ℝ := fun t ↦ Real.log (a / t)
  have hu : HasDerivAt u (-x⁻¹) x := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ a / t) (-(a * x⁻¹ ^ 2)) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_inv hx.ne').const_mul a)
    refine (hdiv.log (div_pos ha hx).ne').congr_deriv ?_
    field_simp [ha.ne', hx.ne']
  let P : ℝ → ℝ := fun y ↦ ∑ j ∈ Finset.range (m + 1),
    ((m.factorial : ℝ) / (j.factorial : ℝ)) * y ^ j
  have hP : ∀ y : ℝ,
      HasDerivAt P (∑ j ∈ Finset.range m, ((m.factorial : ℝ) / (j.factorial : ℝ)) * y ^ j) y :=
    fun y ↦ by
      have hterm : ∀ j ∈ Finset.range (m + 1),
          HasDerivAt (fun z : ℝ ↦ ((m.factorial : ℝ) / (j.factorial : ℝ)) * z ^ j)
            (if j = 0 then 0 else
              ((m.factorial : ℝ) / ((j - 1).factorial : ℝ)) * y ^ (j - 1)) y := fun j _ ↦ by
        cases j with
        | zero => simpa using hasDerivAt_const y ((m.factorial : ℝ) / ((0 : ℕ).factorial : ℝ))
        | succ j =>
          have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ j
          refine ((hasDerivAt_pow (j + 1) y).const_mul
            ((m.factorial : ℝ) / ((j + 1).factorial : ℝ))).congr_deriv ?_
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [hfac]
          have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          push_cast; field_simp [(by positivity : ((j : ℝ) + 1) ≠ 0), hfj]
      convert HasDerivAt.fun_sum hterm using 1
      rw [Finset.sum_range_succ']; simp
  refine ((hasDerivAt_id x).mul ((hP (u x)).comp x hu)).congr_deriv ?_
  simp only [Function.comp_apply, id_eq]
  have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hP_split : P (u x) =
      (∑ j ∈ Finset.range m, ((m.factorial : ℝ) / (j.factorial : ℝ)) * u x ^ j) + u x ^ m := by
    dsimp only [P]; rw [Finset.sum_range_succ, div_self hm_fac, one_mul]
  rw [hP_split]; field_simp [hx.ne']; ring

private lemma antitoneOn_log_div_pow (m : ℕ) {a : ℝ} (ha : 0 < a) :
    AntitoneOn (fun x : ℝ ↦ Real.log (a / x) ^ m) (Set.Ioc 0 a) := fun _ hx _ hy hxy ↦
  pow_le_pow_left₀ (Real.log_nonneg ((one_le_div hy.1).mpr hy.2))
    (Real.log_le_log (div_pos ha hy.1) (div_le_div_of_nonneg_left ha.le hx.1 hxy)) m

private lemma intervalIntegrable_log_div_pow (m : ℕ) {a u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hva : v ≤ a) : IntervalIntegrable (fun x : ℝ ↦ Real.log (a / x) ^ m) volume u v := by
  have ha : 0 < a := lt_of_lt_of_le (hu.trans_le huv) hva
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le huv]
  have hid : ContinuousOn (fun t : ℝ ↦ t) (Set.Icc u v) := continuousOn_id
  exact ((continuousOn_const.div hid fun _ hx ↦ (hu.trans_le hx.1).ne').log
    fun _ hx ↦ (div_pos ha (hu.trans_le hx.1)).ne').pow m

private lemma integral_log_div_pow_eq (m : ℕ) {a b : ℝ} (hb1 : 1 ≤ b) (hba : b ≤ a) :
    ∫ x in (1 : ℝ)..b, Real.log (a / x) ^ m = logDivAntideriv m a b - logDivAntideriv m a 1 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx ↦ hasDerivAt_logDivAntideriv m (lt_of_lt_of_le (by linarith) hba)
      (by rw [Set.uIcc_of_le hb1] at hx; linarith [hx.1]))
    (intervalIntegrable_log_div_pow m zero_lt_one hb1 hba)

private lemma integral_log_div_pow_le_sum_Ico (m : ℕ) {a : ℝ} {b : ℕ}
    (hb1 : 1 ≤ b) (hba : (b : ℝ) ≤ a) :
    logDivAntideriv m a b - logDivAntideriv m a 1 ≤
      ∑ i ∈ Finset.Ico 1 b, Real.log (a / (i : ℝ)) ^ m := by
  have hb_real : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hanti : AntitoneOn (fun x : ℝ ↦ Real.log (a / x) ^ m) (Set.Icc ((1 : ℕ) : ℝ) (b : ℝ)) :=
    (antitoneOn_log_div_pow m (lt_of_lt_of_le (by linarith) hba)).mono fun _ hx ↦
      ⟨by rw [Nat.cast_one] at hx; linarith [hx.1], hx.2.trans hba⟩
  rw [← integral_log_div_pow_eq m hb_real hba]
  simpa only [Nat.cast_one] using hanti.integral_le_sum_Ico hb1

private lemma sum_Icc_log_div_pow_le_integral (m : ℕ) {a : ℝ} {b : ℕ}
    (hb1 : 1 ≤ b) (hba : (b : ℝ) ≤ a) :
    ∑ i ∈ Finset.Icc 1 b, Real.log (a / (i : ℝ)) ^ m ≤
      Real.log a ^ m + (logDivAntideriv m a b - logDivAntideriv m a 1) := by
  have hb_real : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hanti : AntitoneOn (fun x : ℝ ↦ Real.log (a / x) ^ m) (Set.Icc ((1 : ℕ) : ℝ) (b : ℝ)) :=
    (antitoneOn_log_div_pow m (lt_of_lt_of_le (by linarith) hba)).mono fun _ hx ↦
      ⟨by rw [Nat.cast_one] at hx; linarith [hx.1], hx.2.trans hba⟩
  have hsplit : ∑ i ∈ Finset.Icc 1 b, Real.log (a / (i : ℝ)) ^ m =
      Real.log a ^ m + ∑ i ∈ Finset.Ico 1 b, Real.log (a / ((i + 1 : ℕ) : ℝ)) ^ m := by
    rw [← Ico_succ_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_one, div_one]; congr 1
    rw [Finset.sum_Ico_add' (fun i : ℕ ↦ Real.log (a / (i : ℝ)) ^ m) 1 b 1]
  rw [hsplit, ← integral_log_div_pow_eq m hb_real hba]
  gcongr
  simpa only [Nat.cast_one] using hanti.sum_le_integral_Ico hb1

private lemma logDivAntideriv_one (a x : ℝ) :
    logDivAntideriv 1 a x = x * (Real.log (a / x) + 1) := by
  dsimp only [logDivAntideriv]; congr 1; norm_num [Finset.sum_range_succ, Nat.factorial]; ring

private lemma logDivAntideriv_two (a x : ℝ) :
    logDivAntideriv 2 a x = x * (Real.log (a / x) ^ 2 + 2 * Real.log (a / x) + 2) := by
  dsimp only [logDivAntideriv]; congr 1; norm_num [Finset.sum_range_succ, Nat.factorial]; ring

private lemma logDivAntideriv_three (a x : ℝ) :
    logDivAntideriv 3 a x =
      x * (Real.log (a / x) ^ 3 + 3 * Real.log (a / x) ^ 2 + 6 * Real.log (a / x) + 6) := by
  dsimp only [logDivAntideriv]; congr 1; norm_num [Finset.sum_range_succ, Nat.factorial]; ring

private lemma log_succ_div_self_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) hk_pos)
  linarith [show ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) by field_simp [hk_pos.ne']; ring]

/-- Lower integral-comparison bound for `∑_{i=1}^k log ((k + 1) / i)`. -/
theorem sub_log_le_sum_log_div {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) - Real.log ((k : ℝ) + 1) ≤
      ∑ i ∈ Finset.Icc 1 k, Real.log (((k : ℝ) + 1) / (i : ℝ)) := by
  have h := integral_log_div_pow_le_sum_Ico 1 (a := (k : ℝ) + 1) (b := k + 1) (by omega)
    (by push_cast; rfl)
  simp only [pow_one, Ico_succ_right_eq_Icc, logDivAntideriv_one, Nat.cast_add, Nat.cast_one,
    div_self (by positivity : (k : ℝ) + 1 ≠ 0), Real.log_one, zero_add, mul_one, one_mul,
    div_one] at h
  linarith

/-- Upper integral-comparison bound for `∑_{i=1}^k log ((k + 1) / i)`. -/
theorem sum_log_div_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, Real.log (((k : ℝ) + 1) / (i : ℝ)) ≤ (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h := sum_Icc_log_div_pow_le_integral 1 (a := (k : ℝ) + 1) (b := k) hk (by linarith)
  simp only [pow_one, logDivAntideriv_one, one_mul, div_one] at h
  have hkmul : (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (log_succ_div_self_le hk) hk_pos.le).trans_eq
      (by field_simp [hk_pos.ne'])
  linarith

/-- Lower integral-comparison bound for `∑_{i=1}^k (log ((k + 1) / i)) ^ 2`. -/
theorem two_mul_sub_sq_log_sub_le_sum_log_div_sq {k : ℕ} (hk : 1 ≤ k) :
    2 * (k : ℝ) - Real.log ((k : ℝ) + 1) ^ 2 - 2 * Real.log ((k : ℝ) + 1) ≤
      ∑ i ∈ Finset.Icc 1 k, Real.log (((k : ℝ) + 1) / (i : ℝ)) ^ 2 := by
  have h := integral_log_div_pow_le_sum_Ico 2 (a := (k : ℝ) + 1) (b := k + 1) (by omega)
    (by push_cast; rfl)
  simp only [Ico_succ_right_eq_Icc, logDivAntideriv_two, Nat.cast_add, Nat.cast_one,
    div_self (by positivity : (k : ℝ) + 1 ≠ 0), Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add, one_mul, div_one] at h
  linarith

private lemma two_thirds_le_log_add_one {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) / 3 ≤ Real.log ((k : ℝ) + 1) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc (2 : ℝ) / 3 = 2 * (1 : ℝ) / ((1 : ℝ) + 2) := by norm_num
    _ ≤ Real.log (1 + 1) := Real.le_log_one_add_of_nonneg zero_le_one
    _ = Real.log 2 := by norm_num
    _ ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log zero_lt_two (by linarith)

/-- Upper integral-comparison bound for `∑_{i=1}^k (log ((k + 1) / i)) ^ 2`. -/
theorem sum_log_div_sq_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, Real.log (((k : ℝ) + 1) / (i : ℝ)) ^ 2 ≤ 2 * (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h := sum_Icc_log_div_pow_le_integral 2 (a := (k : ℝ) + 1) (b := k) hk (by linarith)
  simp only [logDivAntideriv_two, one_mul, div_one] at h
  have hlog := log_succ_div_self_le hk
  have hlog_nn : 0 ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) :=
    Real.log_nonneg ((one_le_div hk_pos).mpr (by linarith))
  have hrem : (k : ℝ) * (Real.log (((k : ℝ) + 1) / (k : ℝ)) ^ 2 +
      2 * Real.log (((k : ℝ) + 1) / (k : ℝ))) ≤ 2 + 1 / (k : ℝ) :=
    calc (k : ℝ) * (Real.log (((k : ℝ) + 1) / (k : ℝ)) ^ 2 +
          2 * Real.log (((k : ℝ) + 1) / (k : ℝ)))
        ≤ (k : ℝ) * ((1 / (k : ℝ)) ^ 2 + 2 * (1 / (k : ℝ))) := by gcongr
      _ = 2 + 1 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
  linarith [two_thirds_le_log_add_one hk, div_le_one_of_le₀ hk1 hk_pos.le]

/-- Sharp upper integral-comparison bound for `∑_{i=1}^k (log ((k + 1) / i)) ^ 3`. -/
theorem sum_log_div_cube_le_six_mul {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, Real.log (((k : ℝ) + 1) / (i : ℝ)) ^ 3 ≤ 6 * (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 := sum_Icc_log_div_pow_le_integral 3 (a := (k : ℝ) + 1) (b := k) hk (by linarith)
  have hint_pos : 0 ≤ ∫ x in (k : ℝ)..(k : ℝ) + 1, Real.log (((k : ℝ) + 1) / x) ^ 3 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ hx ↦
      pow_nonneg (Real.log_nonneg ((one_le_div (by linarith [hx.1])).mpr hx.2)) 3
  have hle_full : logDivAntideriv 3 ((k : ℝ) + 1) k ≤
      logDivAntideriv 3 ((k : ℝ) + 1) ((k : ℝ) + 1) := by
    have h_int1 := integral_log_div_pow_eq 3 (a := (k : ℝ) + 1) (b := (k : ℝ)) hk1 (by linarith)
    have h_int2 := integral_log_div_pow_eq 3 (a := (k : ℝ) + 1) (b := (k : ℝ) + 1)
      (by linarith) le_rfl
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_div_pow 3 (a := (k : ℝ) + 1) zero_lt_one hk1 (by linarith))
      (intervalIntegrable_log_div_pow 3 (a := (k : ℝ) + 1) hk_pos (by linarith) le_rfl)
    linarith
  simp only [logDivAntideriv_three, div_self ha.ne', Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add, one_mul, div_one] at h1 hle_full
  nlinarith [Real.log_nonneg (by linarith : 1 ≤ (k : ℝ) + 1)]

/-- Upper integral-comparison bound for `∑_{i=1}^k (log ((k + 1) / i)) ^ 3` with boundary term. -/
theorem sum_log_div_cube_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, Real.log (((k : ℝ) + 1) / (i : ℝ)) ^ 3 ≤
      6 * (k : ℝ) + Real.log ((k : ℝ) + 1) ^ 3 :=
  (sum_log_div_cube_le_six_mul hk).trans (le_add_of_nonneg_right
    (pow_nonneg (Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])) 3))

private lemma sum_Icc_log_div₀_pow_eq_sum_Ico {k m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (i : ℝ)) ^ m =
      ∑ i ∈ Finset.Ico 1 k, Real.log ((k : ℝ) / (i : ℝ)) ^ m := by
  cases k with
  | zero => simp
  | succ k =>
    rw [← Ico_succ_right_eq_Icc, Finset.sum_Ico_succ_top (by omega)]
    simp [zero_pow (by omega : m ≠ 0)]

/-- Lower integral-comparison bound for `∑_{i=1}^k log (k / i)`. -/
theorem sub_one_sub_log_le_sum_log_div₀ {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) - 1 - Real.log (k : ℝ) ≤ ∑ i ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (i : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := integral_log_div_pow_le_sum_Ico 1 (a := (k : ℝ)) (b := k) hk le_rfl
  rw [show ∑ i ∈ Finset.Ico 1 k, Real.log ((k : ℝ) / (i : ℝ)) ^ 1 =
      ∑ i ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (i : ℝ)) by
    simpa [pow_one] using (sum_Icc_log_div₀_pow_eq_sum_Ico (k := k) (m := 1) le_rfl).symm] at h
  simp only [logDivAntideriv_one, div_self hk_ne, Real.log_one, zero_add, mul_one, one_mul,
    div_one] at h
  linarith

/-- Upper integral-comparison bound for `∑_{i=1}^k log (k / i)`. -/
theorem sum_log_div₀_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (i : ℝ)) ≤ (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := sum_Icc_log_div_pow_le_integral 1 (a := (k : ℝ)) (b := k) hk le_rfl
  simp only [pow_one, logDivAntideriv_one, div_self hk_ne, Real.log_one, zero_add, mul_one,
    one_mul, div_one] at h
  linarith

/-- Lower integral-comparison bound for `∑_{i=1}^k (log (k / i)) ^ 2`. -/
theorem two_mul_sub_two_sub_sq_log_sub_le_sum_log_div₀_sq {k : ℕ} (hk : 1 ≤ k) :
    2 * (k : ℝ) - 2 - Real.log (k : ℝ) ^ 2 - 2 * Real.log (k : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (i : ℝ)) ^ 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := integral_log_div_pow_le_sum_Ico 2 (a := (k : ℝ)) (b := k) hk le_rfl
  rw [← sum_Icc_log_div₀_pow_eq_sum_Ico (k := k) (m := 2) (by omega)] at h
  simp only [logDivAntideriv_two, div_self hk_ne, Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add, one_mul, div_one] at h
  linarith

/-- Upper integral-comparison bound for `∑_{i=1}^k (log (k / i)) ^ 2`. -/
theorem sum_log_div₀_sq_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (i : ℝ)) ^ 2 ≤ 2 * (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := sum_Icc_log_div_pow_le_integral 2 (a := (k : ℝ)) (b := k) hk le_rfl
  simp only [logDivAntideriv_two, div_self hk_ne, Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add, one_mul, div_one] at h
  linarith [Real.log_natCast_nonneg k]

/-- Sharp upper integral-comparison bound for `∑_{i=1}^k (log (k / i)) ^ 3`. -/
theorem sum_log_div₀_cube_le_six_mul {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (i : ℝ)) ^ 3 ≤ 6 * (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := sum_Icc_log_div_pow_le_integral 3 (a := (k : ℝ)) (b := k) hk le_rfl
  simp only [logDivAntideriv_three, div_self hk_ne, Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add, one_mul, div_one] at h
  nlinarith [Real.log_natCast_nonneg k]

/-- Upper integral-comparison bound for `∑_{i=1}^k (log (k / i)) ^ 3` with boundary term. -/
theorem sum_log_div₀_cube_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (i : ℝ)) ^ 3 ≤
      6 * (k : ℝ) + Real.log (k : ℝ) ^ 3 :=
  (sum_log_div₀_cube_le_six_mul hk).trans
    (le_add_of_nonneg_right (pow_nonneg (Real.log_natCast_nonneg k) 3))

end IntegralComparison

/-! ### 4. Quantitative Finite-Sample Error Bounds -/

section QuantitativeBounds

private lemma mul_avg_log_one_add_bounds {k : ℕ} (hk : 1 ≤ k) {L : ℝ} (hL : 0 < L)
    {a : ℕ → ℝ} (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) :
    let v : ℝ := L * ((k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, Real.log (1 + a i / L))
    let S : ℕ → ℝ := fun m ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, a i ^ m
    S 1 - S 2 / (2 * L) ≤ v ∧ v ≤ S 1 - S 2 / (2 * L) + S 3 / (3 * L ^ 2) ∧ v ≤ S 1 := by
  intro v S
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hv_eq : v = (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, L * Real.log (1 + a i / L) := by
    dsimp only [v]; rw [← mul_assoc, mul_comm L (k : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
  have hlo : ∀ i ∈ Finset.Icc 1 k, a i - a i ^ 2 / (2 * L) ≤ L * Real.log (1 + a i / L) :=
    fun i hi ↦ by
      have h := mul_le_mul_of_nonneg_left
        (sub_half_sq_le_log_one_add (div_nonneg (ha i hi) hL.le)) hL.le
      convert h using 1; field_simp [hL.ne']
  have hhi : ∀ i ∈ Finset.Icc 1 k,
      L * Real.log (1 + a i / L) ≤ a i - a i ^ 2 / (2 * L) + a i ^ 3 / (3 * L ^ 2) :=
    fun i hi ↦ by
      have h := mul_le_mul_of_nonneg_left
        (log_one_add_le_sub_half_sq_add_third_cube (div_nonneg (ha i hi) hL.le)) hL.le
      convert h using 1; field_simp [hL.ne']
  have hlin : ∀ i ∈ Finset.Icc 1 k, L * Real.log (1 + a i / L) ≤ a i := fun i hi ↦ by
    have h1 := Real.log_le_sub_one_of_pos (by linarith [div_nonneg (ha i hi) hL.le] :
      0 < 1 + a i / L)
    have h2 : Real.log (1 + a i / L) ≤ a i / L := by linarith
    exact (mul_le_mul_of_nonneg_left h2 hL.le).trans_eq (mul_div_cancel₀ _ hL.ne')
  refine ⟨?_, ?_, ?_⟩
  · rw [hv_eq]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlo)
      (inv_nonneg.mpr hk_pos.le))
    simp only [S, pow_one, Finset.sum_sub_distrib, ← Finset.sum_div, mul_sub]; ring
  · rw [hv_eq]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hhi)
      (inv_nonneg.mpr hk_pos.le)).trans (le_of_eq ?_)
    simp only [S, pow_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      mul_add, mul_sub]; ring
  · rw [hv_eq]
    simpa only [S, pow_one] using
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlin) (inv_nonneg.mpr hk_pos.le)

private lemma girardLogLogMean_moment_bounds {k : ℕ} (hk : 1 ≤ k) :
    let S₁ : ℝ := (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, Real.log (((k : ℝ) + 1) / (i : ℝ)) ^ 1
    let S₂ : ℝ := (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, Real.log (((k : ℝ) + 1) / (i : ℝ)) ^ 2
    let S₃ : ℝ := (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, Real.log (((k : ℝ) + 1) / (i : ℝ)) ^ 3
    1 - Real.log ((k : ℝ) + 1) / (k : ℝ) ≤ S₁ ∧ S₁ ≤ 1 ∧
      2 - (Real.log ((k : ℝ) + 1) ^ 2 + 2 * Real.log ((k : ℝ) + 1)) / (k : ℝ) ≤ S₂ ∧
      S₂ ≤ 2 ∧ 0 ≤ S₃ ∧ S₃ ≤ 6 := by
  intro S₁ S₂ S₃
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (sub_log_le_sum_log_div hk) (inv_nonneg.mpr hk_pos.le)
    rw [mul_sub, inv_mul_cancel₀ hk_pos.ne', inv_mul_eq_div] at h; simpa only [S₁, pow_one] using h
  · have h := mul_le_mul_of_nonneg_left (sum_log_div_le hk) (inv_nonneg.mpr hk_pos.le)
    rw [inv_mul_cancel₀ hk_pos.ne'] at h; simpa only [S₁, pow_one] using h
  · have h := mul_le_mul_of_nonneg_left (two_mul_sub_sq_log_sub_le_sum_log_div_sq hk)
      (inv_nonneg.mpr hk_pos.le)
    dsimp only [S₂]; convert h using 1; field_simp [hk_pos.ne']; ring
  · have h := mul_le_mul_of_nonneg_left (sum_log_div_sq_le hk) (inv_nonneg.mpr hk_pos.le)
    dsimp only [S₂]; convert h using 1; field_simp [hk_pos.ne']
  · refine mul_nonneg (inv_nonneg.mpr hk_pos.le) (Finset.sum_nonneg fun i hi ↦ ?_)
    simp only [Finset.mem_Icc] at hi
    exact pow_nonneg (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hi.1)).mpr
      (by exact_mod_cast Nat.le_succ_of_le hi.2))) 3
  · have h := mul_le_mul_of_nonneg_left (sum_log_div_cube_le_six_mul hk)
      (inv_nonneg.mpr hk_pos.le)
    dsimp only [S₃]; convert h using 1; field_simp [hk_pos.ne']

private lemma girardLogLogMean₀_moment_bounds {k : ℕ} (hk : 1 ≤ k) :
    let S₁ : ℝ := (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (i : ℝ)) ^ 1
    let S₂ : ℝ := (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (i : ℝ)) ^ 2
    let S₃ : ℝ := (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (i : ℝ)) ^ 3
    1 - (Real.log (k : ℝ) + 1) / (k : ℝ) ≤ S₁ ∧ S₁ ≤ 1 ∧
      2 - (Real.log (k : ℝ) ^ 2 + 2 * Real.log (k : ℝ) + 2) / (k : ℝ) ≤ S₂ ∧
      S₂ ≤ 2 ∧ 0 ≤ S₃ ∧ S₃ ≤ 6 := by
  intro S₁ S₂ S₃
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (sub_one_sub_log_le_sum_log_div₀ hk)
      (inv_nonneg.mpr hk_pos.le)
    dsimp only [S₁]; convert h using 1
    · field_simp [hk_pos.ne']; ring
    · simp only [pow_one]
  · have h := mul_le_mul_of_nonneg_left (sum_log_div₀_le hk) (inv_nonneg.mpr hk_pos.le)
    rw [inv_mul_cancel₀ hk_pos.ne'] at h; simpa only [S₁, pow_one] using h
  · have h := mul_le_mul_of_nonneg_left
      (two_mul_sub_two_sub_sq_log_sub_le_sum_log_div₀_sq hk) (inv_nonneg.mpr hk_pos.le)
    dsimp only [S₂]; convert h using 1; field_simp [hk_pos.ne']; ring
  · have h := mul_le_mul_of_nonneg_left (sum_log_div₀_sq_le hk) (inv_nonneg.mpr hk_pos.le)
    dsimp only [S₂]; convert h using 1; field_simp [hk_pos.ne']
  · refine mul_nonneg (inv_nonneg.mpr hk_pos.le) (Finset.sum_nonneg fun i hi ↦ ?_)
    simp only [Finset.mem_Icc] at hi
    exact pow_nonneg (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hi.1)).mpr
      (by exact_mod_cast hi.2))) 3
  · have h := mul_le_mul_of_nonneg_left (sum_log_div₀_cube_le_six_mul hk)
      (inv_nonneg.mpr hk_pos.le)
    dsimp only [S₃]; convert h using 1; field_simp [hk_pos.ne']

private lemma abs_sub_one_sub_inv_le_of_bounds {v L S₁ S₂ S₃ : ℝ} (hL : 0 < L)
    (hS1 : S₁ ≤ 1) (hS2 : S₂ ≤ 2) (hS3 : 0 ≤ S₃)
    (hlo : S₁ - S₂ / (2 * L) ≤ v) (hhi : v ≤ S₁ - S₂ / (2 * L) + S₃ / (3 * L ^ 2)) :
    |v - (1 - 1 / L)| ≤ (1 - S₁) + (2 - S₂) / (2 * L) + S₃ / (3 * L ^ 2) := by
  have h2_nn : 0 ≤ (2 - S₂) / (2 * L) := div_nonneg (by linarith) (by positivity)
  have h3_nn : 0 ≤ S₃ / (3 * L ^ 2) := by positivity
  have hEq : (S₁ - 1) + (2 - S₂) / (2 * L) = S₁ - S₂ / (2 * L) - (1 - 1 / L) := by
    field_simp [hL.ne']; ring
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith only [hS1, hlo, hhi, h2_nn, h3_nn, hEq]

private lemma log_add_one_cube_div_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + 1) ^ 3 / (k : ℝ) ≤ 3 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hexp_cb : Real.exp 1 ^ 3 * (Real.log ((k : ℝ) + 1) / 3) ^ 3 ≤ (k : ℝ) + 1 := by
    have h1 := pow_le_pow_left₀ (by positivity)
      (Real.exp_one_mul_le_exp (x := Real.log ((k : ℝ) + 1) / 3)) 3
    rwa [mul_pow, ← Real.exp_nat_mul (Real.log ((k : ℝ) + 1) / 3) 3,
      show (3 : ℕ) * (Real.log ((k : ℝ) + 1) / 3) = Real.log ((k : ℝ) + 1) by push_cast; ring,
      Real.exp_log (by positivity)] at h1
  have hexp1 : (27 : ℝ) / 10 ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have h27 : ((27 : ℝ) / 10) ^ 3 * (Real.log ((k : ℝ) + 1) / 3) ^ 3 ≤ (k : ℝ) + 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hexp1 3)
      (by positivity)).trans hexp_cb
  rw [div_le_iff₀ hk_pos]; linarith

private lemma log_add_one_sq_div_le {k : ℕ} (hk : 1 ≤ k) {L₀ L : ℝ}
    (hL₀_pos : 0 < L₀) (hL_half : L₀ / 2 ≤ L) :
    Real.log ((k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) * L) ≤
      3 * (1 / L₀ ^ 2) + Real.log ((k : ℝ) + 1) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hL_pos : 0 < L := lt_of_lt_of_le (half_pos hL₀_pos) hL_half
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
  by_cases hcmp : Real.log ((k : ℝ) + 1) ≤ L₀
  · have h1 : Real.log ((k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) * L) ≤
        Real.log ((k : ℝ) + 1) / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      calc Real.log ((k : ℝ) + 1) ^ 2 * (k : ℝ)
          ≤ (L₀ * Real.log ((k : ℝ) + 1)) * (k : ℝ) := by rw [sq]; gcongr
        _ ≤ (2 * L * Real.log ((k : ℝ) + 1)) * (k : ℝ) := by gcongr; linarith
        _ = Real.log ((k : ℝ) + 1) * (2 * (k : ℝ) * L) := by ring
    exact h1.trans (le_add_of_nonneg_left (by positivity))
  · push Not at hcmp
    have h2 : Real.log ((k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) * L) ≤ 3 * (1 / L₀ ^ 2) := by
      have hcube := (div_le_iff₀ hk_pos).mp (log_add_one_cube_div_le hk)
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hL₀_pos)]
      calc Real.log ((k : ℝ) + 1) ^ 2 * L₀ ^ 2
          ≤ Real.log ((k : ℝ) + 1) ^ 2 * (Real.log ((k : ℝ) + 1) * L₀) := by rw [sq L₀]; gcongr
        _ = Real.log ((k : ℝ) + 1) ^ 3 * L₀ := by ring
        _ ≤ (3 * (k : ℝ)) * L₀ := by gcongr
        _ ≤ 3 * (2 * (k : ℝ) * L) := by nlinarith
    exact h2.trans (le_add_of_nonneg_right (by positivity))

private lemma log_div_le_mul_exp_bound {k n : ℕ} (hk : 1 ≤ k)
    (hn : Real.exp 2 ≤ (n : ℝ) / (k : ℝ)) :
    k < n ∧ 2 ≤ Real.log ((n : ℝ) / (k : ℝ)) ∧
      0 < Real.log ((n : ℝ) / (k : ℝ)) - Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1)) ∧
      Real.log ((n : ℝ) / (k : ℝ)) - Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1)) ≤ 1 / (k : ℝ) ∧
      1 < Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1)) ∧
      Real.log ((n : ℝ) / (k : ℝ)) / 2 ≤ Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hsq : (2 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
  have hkn : k < n := by
    exact_mod_cast (one_lt_div hk_pos).mp (by linarith : (1 : ℝ) < (n : ℝ) / (k : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL₀_ge : 2 ≤ Real.log ((n : ℝ) / (k : ℝ)) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr hn
  have hdiff_eq :
      Real.log ((n : ℝ) / (k : ℝ)) - Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1)) =
        Real.log (1 + 1 / (k : ℝ)) - Real.log (1 + 1 / (n : ℝ)) := by
    have h1 : (n : ℝ) / (k : ℝ) * (1 + 1 / (n : ℝ)) =
        (((n : ℝ) + 1) / ((k : ℝ) + 1)) * (1 + 1 / (k : ℝ)) := by
      field_simp [hk_pos.ne', hn_pos.ne']
    have hlog := congrArg Real.log h1
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlog
    linarith
  have hlog_n_pos : 0 < Real.log (1 + 1 / (n : ℝ)) :=
    Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hlog_nk_lt : Real.log (1 + 1 / (n : ℝ)) < Real.log (1 + 1 / (k : ℝ)) := by
    refine Real.log_lt_log (by positivity) ?_; gcongr
  have hlog_k_le : Real.log (1 + 1 / (k : ℝ)) ≤ 1 / (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (k : ℝ))]
  have hlog_k_le_one : Real.log (1 + 1 / (k : ℝ)) ≤ 1 := by
    refine (Real.log_le_iff_le_exp (by positivity)).mpr ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact (by linarith [div_le_one_of_le₀ hk1 hk_pos.le] : 1 + 1 / (k : ℝ) ≤ 2).trans
      (by linarith [Real.add_one_le_exp (1 : ℝ)])
  exact ⟨hkn, hL₀_ge, by linarith, by linarith, by linarith, by linarith⟩

/-- Quantitative finite-sample error bound for `Real.log (n / k) * girardLogLogMean n k -
(1 - 1 / Real.log (n / k))` when `1 ≤ k` and `exp 2 ≤ n / k`. -/
theorem abs_log_mul_girardLogLogMean_sub_le {n k : ℕ} (hk : 1 ≤ k)
    (hn : Real.exp 2 ≤ (n : ℝ) / (k : ℝ)) :
    |Real.log ((n : ℝ) / (k : ℝ)) * girardLogLogMean n k -
        (1 - 1 / Real.log ((n : ℝ) / (k : ℝ)))| ≤
      16 * (1 / Real.log ((n : ℝ) / (k : ℝ)) ^ 2 + Real.log ((k : ℝ) + 1) / (k : ℝ)) := by
  obtain ⟨hkn, _, hdiff_pos, hdiff_le, hL_gt1, hL_half⟩ := log_div_le_mul_exp_bound hk hn
  set L₀ : ℝ := Real.log ((n : ℝ) / (k : ℝ))
  set L : ℝ := Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1))
  set g : ℝ := girardLogLogMean n k
  set invL2 : ℝ := 1 / L₀ ^ 2
  set logk : ℝ := Real.log ((k : ℝ) + 1) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hL_pos : 0 < L := by linarith
  have hL₀_pos : 0 < L₀ := by linarith
  have hgir_pos : 0 < g := girardLogLogMean_pos hk hkn
  let a : ℕ → ℝ := fun i ↦ Real.log (((k : ℝ) + 1) / (i : ℝ))
  have ha_nn : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i := fun i hi ↦ by
    simp only [Finset.mem_Icc] at hi
    exact Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hi.1)).mpr
      (by exact_mod_cast Nat.le_succ_of_le hi.2))
  obtain ⟨hLg_lo, hLg_hi, hLg_lin⟩ := mul_avg_log_one_add_bounds hk hL_pos ha_nn
  rw [← girardLogLogMean_eq_avg_log_one_add hk hkn] at hLg_lo hLg_hi hLg_lin
  obtain ⟨hS1_lo, hS1_hi, hS2_lo, hS2_hi, hS3_nn, hS3_hi⟩ := girardLogLogMean_moment_bounds hk
  set S₁ : ℝ := (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, a i ^ 1
  set S₂ : ℝ := (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, a i ^ 2
  set S₃ : ℝ := (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, a i ^ 3
  have hLg_abs := abs_sub_one_sub_inv_le_of_bounds hL_pos hS1_hi hS2_hi hS3_nn hLg_lo hLg_hi
  have hg_le_one : g ≤ 1 :=
    (show g = (L * g) / L by field_simp [hL_pos.ne']).trans_le
      ((div_le_div_of_nonneg_right (hLg_lin.trans hS1_hi) hL_pos.le).trans
        (div_le_one_of_le₀ hL_gt1.le hL_pos.le))
  have htri : |L₀ * g - (1 - 1 / L₀)| ≤
      |L * g - (1 - 1 / L)| + (L₀ - L) * g + (1 / L - 1 / L₀) := by
    rw [show L₀ * g - (1 - 1 / L₀) = (L * g - (1 - 1 / L)) + (L₀ - L) * g + (1 / L₀ - 1 / L)
      by ring]
    have hdiff_g : |(L₀ - L) * g| = (L₀ - L) * g :=
      abs_of_nonneg (mul_nonneg hdiff_pos.le hgir_pos.le)
    have hinv_diff : |1 / L₀ - 1 / L| = 1 / L - 1 / L₀ := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hL_pos (by linarith)))
    linarith only [abs_add_le ((L * g - (1 - 1 / L)) + (L₀ - L) * g) (1 / L₀ - 1 / L),
      abs_add_le (L * g - (1 - 1 / L)) ((L₀ - L) * g), hdiff_g, hinv_diff]
  have hlog_nn : 0 ≤ logk :=
    div_nonneg (Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]))
      hk_pos.le
  have hS2_err : (2 - S₂) / (2 * L) ≤ 3 * invL2 + 2 * logk := by
    have h2sub : 2 - S₂ ≤ (Real.log ((k : ℝ) + 1) ^ 2 + 2 * Real.log ((k : ℝ) + 1)) / (k : ℝ) := by
      linarith only [hS2_lo]
    have hlin : 2 * Real.log ((k : ℝ) + 1) / (2 * (k : ℝ) * L) ≤ logk := by
      rw [show 2 * Real.log ((k : ℝ) + 1) / (2 * (k : ℝ) * L) = logk / L by dsimp [logk]; ring]
      exact div_le_self hlog_nn hL_gt1.le
    calc (2 - S₂) / (2 * L)
        ≤ ((Real.log ((k : ℝ) + 1) ^ 2 + 2 * Real.log ((k : ℝ) + 1)) / (k : ℝ)) / (2 * L) :=
          div_le_div_of_nonneg_right h2sub (by positivity)
      _ = Real.log ((k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) * L) +
            2 * Real.log ((k : ℝ) + 1) / (2 * (k : ℝ) * L) := by ring
      _ ≤ (3 * invL2 + logk) + logk := add_le_add (log_add_one_sq_div_le hk hL₀_pos hL_half) hlin
      _ = 3 * invL2 + 2 * logk := by ring
  have hS3_err : S₃ / (3 * L ^ 2) ≤ 8 * invL2 := by
    have h1 := div_le_div_of_nonneg_right hS3_hi (by positivity : 0 ≤ 3 * L ^ 2)
    have h3 : 2 / L ^ 2 ≤ 2 / (L₀ / 2) ^ 2 := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_left₀ (by positivity) hL_half 2)
    linarith only [h1, h3, show 6 / (3 * L ^ 2) = 2 / L ^ 2 by ring,
      show 2 / (L₀ / 2) ^ 2 = 8 * invL2 by dsimp [invL2]; ring]
  have hinv_k : 1 / (k : ℝ) ≤ 3 / 2 * logk := by
    simpa [logk, mul_div_assoc] using div_le_div_of_nonneg_right
      (by linarith [two_thirds_le_log_add_one hk] : (1 : ℝ) ≤ 3 / 2 * Real.log ((k : ℝ) + 1))
      hk_pos.le
  have hdiff_g_err : (L₀ - L) * g ≤ 3 / 2 * logk :=
    (mul_le_mul hdiff_le hg_le_one hgir_pos.le (by positivity)).trans ((mul_one _).le.trans hinv_k)
  have hinv_err : 1 / L - 1 / L₀ ≤ 3 / 4 * logk := by
    have h1 : 1 / L - 1 / L₀ = (L₀ - L) / (L * L₀) := by field_simp [hL_pos.ne', hL₀_pos.ne']
    have h2 : (L₀ - L) / (L * L₀) ≤ (1 / (k : ℝ)) / 2 :=
      div_le_div₀ (by positivity) hdiff_le (by positivity) (by nlinarith)
    linarith only [h1, h2, hinv_k]
  have hinvL_nn : 0 ≤ invL2 := by dsimp [invL2]; positivity
  linarith only [htri, hLg_abs, hS1_lo, hS2_err, hS3_err, hdiff_g_err, hinv_err, hlog_nn, hinvL_nn]

/-- Quantitative finite-sample error bound for `Real.log (n / k) * girardLogLogMean₀ n k -
(1 - 1 / Real.log (n / k))` when `1 ≤ k` and `exp 2 ≤ n / k`. -/
theorem abs_log_mul_girardLogLogMean₀_sub_le {n k : ℕ} (hk : 1 ≤ k)
    (hn : Real.exp 2 ≤ (n : ℝ) / (k : ℝ)) :
    |Real.log ((n : ℝ) / (k : ℝ)) * girardLogLogMean₀ n k -
        (1 - 1 / Real.log ((n : ℝ) / (k : ℝ)))| ≤
      16 * (1 / Real.log ((n : ℝ) / (k : ℝ)) ^ 2 + Real.log ((k : ℝ) + 1) / (k : ℝ)) := by
  obtain ⟨hkn, hL₀_ge, _, _, _, _⟩ := log_div_le_mul_exp_bound hk hn
  set L₀ : ℝ := Real.log ((n : ℝ) / (k : ℝ))
  set invL2 : ℝ := 1 / L₀ ^ 2
  set logk : ℝ := Real.log ((k : ℝ) + 1) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hL₀_pos : 0 < L₀ := by linarith
  let a : ℕ → ℝ := fun i ↦ Real.log ((k : ℝ) / (i : ℝ))
  have ha_nn : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i := fun i hi ↦ by
    simp only [Finset.mem_Icc] at hi
    exact Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hi.1)).mpr (by exact_mod_cast hi.2))
  obtain ⟨hLg_lo, hLg_hi, _⟩ := mul_avg_log_one_add_bounds hk hL₀_pos ha_nn
  rw [← girardLogLogMean₀_eq_avg_log_one_add hk hkn] at hLg_lo hLg_hi
  obtain ⟨hS1_lo, hS1_hi, hS2_lo, hS2_hi, hS3_nn, hS3_hi⟩ := girardLogLogMean₀_moment_bounds hk
  set S₁ : ℝ := (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, a i ^ 1
  set S₂ : ℝ := (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, a i ^ 2
  set S₃ : ℝ := (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, a i ^ 3
  have hLg_abs := abs_sub_one_sub_inv_le_of_bounds hL₀_pos hS1_hi hS2_hi hS3_nn hLg_lo hLg_hi
  have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hk_pos (by linarith)
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  have h1_le : (1 : ℝ) ≤ 3 / 2 * Real.log ((k : ℝ) + 1) := by
    linarith [two_thirds_le_log_add_one hk]
  have hS1_err : 1 - S₁ ≤ 5 / 2 * logk := by
    have h2 : (Real.log (k : ℝ) + 1) / (k : ℝ) ≤ 5 / 2 * logk := by
      simpa [logk, mul_div_assoc] using div_le_div_of_nonneg_right
        (by linarith only [hlog_le, h1_le] : Real.log (k : ℝ) + 1 ≤ 5 / 2 * Real.log ((k : ℝ) + 1))
        hk_pos.le
    linarith only [hS1_lo, h2]
  have hlog1_nn : 0 ≤ logk :=
    div_nonneg (Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]))
      hk_pos.le
  have hS2_err : (2 - S₂) / (2 * L₀) ≤ 3 * invL2 + 9 / 4 * logk := by
    have hsq_le : Real.log (k : ℝ) ^ 2 ≤ Real.log ((k : ℝ) + 1) ^ 2 := by gcongr
    have hnum : Real.log (k : ℝ) ^ 2 + 2 * Real.log (k : ℝ) + 2 ≤
        Real.log ((k : ℝ) + 1) ^ 2 + 5 * Real.log ((k : ℝ) + 1) := by
      linarith only [hsq_le, hlog_le, h1_le]
    have h2sub : 2 - S₂ ≤ (Real.log ((k : ℝ) + 1) ^ 2 + 5 * Real.log ((k : ℝ) + 1)) / (k : ℝ) := by
      linarith only [hS2_lo, div_le_div_of_nonneg_right hnum hk_pos.le]
    have hdiv : (2 - S₂) / (2 * L₀) ≤
        Real.log ((k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) * L₀) + 5 / 2 * logk / L₀ :=
      (div_le_div_of_nonneg_right h2sub (by positivity)).trans_eq (by dsimp [logk]; ring)
    have hlin : 5 / 2 * logk / L₀ ≤ 5 / 4 * logk :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hL₀_ge).trans_eq (by ring)
    linarith only [hdiv, log_add_one_sq_div_le hk hL₀_pos (by linarith : L₀ / 2 ≤ L₀), hlin]
  have hS3_err : S₃ / (3 * L₀ ^ 2) ≤ 2 * invL2 := by
    linarith only [div_le_div_of_nonneg_right hS3_hi (by positivity : 0 ≤ 3 * L₀ ^ 2),
      show 6 / (3 * L₀ ^ 2) = 2 * invL2 by dsimp [invL2]; ring]
  have hinvL_nn : 0 ≤ invL2 := by dsimp [invL2]; positivity
  linarith only [hLg_abs, hS1_err, hS2_err, hS3_err, hlog1_nn, hinvL_nn]

private lemma log_add_one_div_le_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    Real.log ((k : ℝ) + 1) / (k : ℝ) ≤ 9 / 20 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog5 : Real.log 5 < 9 / 5 := by
    refine (Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_
    have h := Real.sum_le_exp_of_nonneg (x := (9 / 5 : ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hsplit : Real.log ((k : ℝ) + 1) = Real.log 5 + Real.log (((k : ℝ) + 1) / 5) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have hlog_le : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) / 5 + 1 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < ((k : ℝ) + 1) / 5)]
  have hdiv : Real.log ((k : ℝ) + 1) / (k : ℝ) ≤ 1 / 5 + 1 / (k : ℝ) := by
    rw [div_le_iff₀ hk_pos]; exact hlog_le.trans_eq (by field_simp [hk_pos.ne'])
  linarith [div_le_div_of_nonneg_left one_pos.le (by norm_num) hk4]

/-- Quantitative finite-sample error bound for the reciprocal
`(Real.log (n / k) * girardLogLogMean n k)⁻¹ - (1 + 1 / Real.log (n / k))` when `4 ≤ k` and
`exp 4 ≤ n / k`. -/
theorem abs_inv_log_mul_girardLogLogMean_sub_le {n k : ℕ} (hk : 4 ≤ k)
    (hn : Real.exp 4 ≤ (n : ℝ) / (k : ℝ)) :
    |(Real.log ((n : ℝ) / (k : ℝ)) * girardLogLogMean n k)⁻¹ -
        (1 + 1 / Real.log ((n : ℝ) / (k : ℝ)))| ≤
      84 * (1 / Real.log ((n : ℝ) / (k : ℝ)) ^ 2 + Real.log ((k : ℝ) + 1) / (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hn2 : Real.exp 2 ≤ (n : ℝ) / (k : ℝ) := (Real.exp_le_exp.mpr (by norm_num)).trans hn
  obtain ⟨hkn, _, _, hdiff_le, _, _⟩ := log_div_le_mul_exp_bound hk1 hn2
  set L₀ : ℝ := Real.log ((n : ℝ) / (k : ℝ))
  set L : ℝ := Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1))
  set y : ℝ := L₀ * girardLogLogMean n k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hL₀_ge4 : 4 ≤ L₀ :=
    (Real.le_log_iff_exp_le (div_pos (Nat.cast_pos.mpr (by omega)) hk_pos)).mpr hn
  have hL_ge : 15 / 4 ≤ L := by
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [hdiff_le.trans (div_le_div_of_nonneg_left one_pos.le (by norm_num) hk4)]
  have hL_pos : 0 < L := by linarith
  have hgir_pos : 0 < girardLogLogMean n k := girardLogLogMean_pos hk1 hkn
  have hy_ge : 1 / 4 ≤ y := by
    have hy_ge_Lg : L * girardLogLogMean n k ≤ y := by dsimp only [y]; gcongr; linarith
    let a : ℕ → ℝ := fun i ↦ Real.log (((k : ℝ) + 1) / (i : ℝ))
    have ha_nn : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i := fun i hi ↦ by
      simp only [Finset.mem_Icc] at hi
      exact Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hi.1)).mpr
        (by exact_mod_cast Nat.le_succ_of_le hi.2))
    obtain ⟨hLg_lo, _, _⟩ := mul_avg_log_one_add_bounds hk1 hL_pos ha_nn
    rw [← girardLogLogMean_eq_avg_log_one_add hk1 hkn] at hLg_lo
    obtain ⟨hS1_lo, _, _, hS2_hi, _, _⟩ := girardLogLogMean_moment_bounds hk1
    have hS2_div : ((k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, a i ^ 2) / (2 * L) ≤ 4 / 15 := by
      calc ((k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, a i ^ 2) / (2 * L)
          ≤ 2 / (2 * (15 / 4)) := div_le_div₀ (by positivity) hS2_hi (by positivity) (by linarith)
        _ = 4 / 15 := by norm_num
    linarith only [hy_ge_Lg, hLg_lo, hS1_lo, hS2_div, log_add_one_div_le_of_four_le hk]
  have hy_pos : 0 < y := by linarith
  have hinv_y : y⁻¹ ≤ 4 := by rw [inv_eq_one_div, div_le_iff₀ hy_pos]; linarith
  have hid : y⁻¹ - (1 + 1 / L₀) =
      y⁻¹ * (1 / L₀ ^ 2 - (y - (1 - 1 / L₀)) * (1 + 1 / L₀)) := by
    field_simp [hy_pos.ne', (by linarith : L₀ ≠ 0)]; ring
  have hnum_abs : |1 / L₀ ^ 2 - (y - (1 - 1 / L₀)) * (1 + 1 / L₀)| ≤
      1 / L₀ ^ 2 + 5 / 4 * |y - (1 - 1 / L₀)| := by
    have h1 := abs_sub (1 / L₀ ^ 2) ((y - (1 - 1 / L₀)) * (1 + 1 / L₀))
    have h1p_le : 1 + 1 / L₀ ≤ 5 / 4 := by
      linarith [div_le_div_of_nonneg_left one_pos.le (by norm_num) hL₀_ge4]
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / L₀ ^ 2), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 + 1 / L₀)] at h1
    exact h1.trans (by nlinarith [abs_nonneg (y - (1 - 1 / L₀))])
  have hmain := abs_log_mul_girardLogLogMean_sub_le hk1 hn2
  rw [hid, abs_mul, abs_of_pos (inv_pos.mpr hy_pos)]
  set invL2 : ℝ := 1 / L₀ ^ 2
  set logk : ℝ := Real.log ((k : ℝ) + 1) / (k : ℝ)
  have hlog_nn : 0 ≤ logk :=
    div_nonneg (Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]))
      hk_pos.le
  have hinvL_nn : 0 ≤ invL2 := by dsimp [invL2]; positivity
  calc y⁻¹ * |invL2 - (y - (1 - 1 / L₀)) * (1 + 1 / L₀)|
      ≤ 4 * (invL2 + 5 / 4 * |y - (1 - 1 / L₀)|) :=
        mul_le_mul hinv_y hnum_abs (abs_nonneg _) (by norm_num)
    _ = 4 * invL2 + 5 * |y - (1 - 1 / L₀)| := by ring
    _ ≤ 4 * invL2 + 5 * (16 * (invL2 + logk)) := by gcongr
    _ ≤ 84 * (invL2 + logk) := by linarith only [hlog_nn, hinvL_nn]

end QuantitativeBounds

/-! ### 5. Asymptotic Expansions for Intermediate Sequences -/

section Asymptotics

private lemma tendsto_log_div_atTop {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ Real.log ((n m : ℝ) / (k m : ℝ))) atTop atTop := by
  have hwithin : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hkn_zero
      (hkn.mono fun _ hm ↦ div_pos (Nat.cast_pos.mpr hm.1) (Nat.cast_pos.mpr (hm.1.trans hm.2)))
  exact Real.tendsto_log_atTop.comp
    ((tendsto_inv_nhdsGT_zero.comp hwithin).congr fun _ ↦ by simp [inv_div])

private lemma tendsto_add_one_div_atTop_one {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) :
    Tendsto (fun m ↦ ((k m : ℝ) + 1) / (k m : ℝ)) atTop (𝓝 1) := by
  have hk_real : Tendsto (fun m ↦ (k m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk_top
  have hinv : Tendsto (fun m ↦ 1 + 1 / (k m : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hk_real)
  refine hinv.congr' ?_
  filter_upwards [hk_top.eventually_ge_atTop 1] with m hm
  field_simp [(Nat.cast_pos.mpr hm : (0 : ℝ) < (k m : ℝ)).ne']

private lemma tendsto_log_add_one_div_atTop_zero {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) :
    Tendsto (fun m ↦ Real.log ((k m : ℝ) + 1) / (k m : ℝ)) atTop (𝓝 0) := by
  have hk1_real : Tendsto (fun m ↦ (k m : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk_top).atTop_add tendsto_const_nhds
  have hlog_div : Tendsto (fun m ↦ Real.log ((k m : ℝ) + 1) / ((k m : ℝ) + 1)) atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hk1_real).congr fun _ ↦ by simp
  refine (by simpa using hlog_div.mul (tendsto_add_one_div_atTop_one hk_top) :
    Tendsto (fun m ↦ (Real.log ((k m : ℝ) + 1) / ((k m : ℝ) + 1)) *
      (((k m : ℝ) + 1) / (k m : ℝ))) atTop (𝓝 0)).congr' ?_
  filter_upwards [hk_top.eventually_ge_atTop 1] with m hm
  field_simp [(Nat.cast_pos.mpr hm : (0 : ℝ) < (k m : ℝ)).ne', (by positivity : (k m : ℝ) + 1 ≠ 0)]

private lemma tendsto_log_add_one_div_sqrt_zero {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) :
    Tendsto (fun m ↦ Real.log ((k m : ℝ) + 1) / Real.sqrt (k m : ℝ)) atTop (𝓝 0) := by
  have hk1_real : Tendsto (fun m ↦ (k m : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk_top).atTop_add tendsto_const_nhds
  have hsqrt_top : Tendsto (fun m ↦ Real.sqrt ((k m : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ (eventually_atTop.mp
      (hk1_real.eventually_ge_atTop (max B 0 ^ 2))).imp fun _ hm a hma ↦
        (le_max_left B 0).trans ((Real.sqrt_sq (le_max_right B 0)).symm.trans_le
          (Real.sqrt_le_sqrt (hm a hma)))
  have hlog_div :
      Tendsto (fun m ↦ Real.log (Real.sqrt ((k m : ℝ) + 1)) / Real.sqrt ((k m : ℝ) + 1))
        atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hsqrt_top).congr
      fun _ ↦ by simp
  have hratio : Tendsto (fun m ↦ Real.sqrt ((k m : ℝ) + 1) / Real.sqrt (k m : ℝ)) atTop (𝓝 1) :=
    (by simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp (tendsto_add_one_div_atTop_one hk_top) :
      Tendsto (fun m ↦ Real.sqrt (((k m : ℝ) + 1) / (k m : ℝ))) atTop (𝓝 1)).congr
      fun _ ↦ Real.sqrt_div (by positivity) _
  refine (by simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hlog_div).mul hratio :
    Tendsto (fun m ↦ 2 * (Real.log (Real.sqrt ((k m : ℝ) + 1)) /
      Real.sqrt ((k m : ℝ) + 1)) * (Real.sqrt ((k m : ℝ) + 1) / Real.sqrt (k m : ℝ)))
      atTop (𝓝 0)).congr' ?_
  filter_upwards [hk_top.eventually_ge_atTop 1] with m hm
  rw [Real.log_sqrt (by positivity)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (k m : ℝ) + 1)).ne',
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne']

private lemma tendsto_log_mul_of_abs_sub_le {n k : ℕ → ℕ} {g : ℕ → ℕ → ℝ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0))
    (hbound : ∀ {n k : ℕ}, 1 ≤ k → Real.exp 2 ≤ (n : ℝ) / (k : ℝ) →
      |Real.log ((n : ℝ) / (k : ℝ)) * g n k - (1 - 1 / Real.log ((n : ℝ) / (k : ℝ)))| ≤
        16 * (1 / Real.log ((n : ℝ) / (k : ℝ)) ^ 2 + Real.log ((k : ℝ) + 1) / (k : ℝ))) :
    Tendsto (fun m ↦ Real.log ((n m : ℝ) / (k m : ℝ)) * g (n m) (k m)) atTop (𝓝 1) := by
  have hL_top := tendsto_log_div_atTop hkn hkn_zero
  have hmain_lim : Tendsto (fun m ↦ 1 - 1 / Real.log ((n m : ℝ) / (k m : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hL_top)
  have herr_lim : Tendsto (fun m ↦
      Real.log ((n m : ℝ) / (k m : ℝ)) * g (n m) (k m) -
        (1 - 1 / Real.log ((n m : ℝ) / (k m : ℝ)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun m ↦ 16 * (1 / Real.log ((n m : ℝ) / (k m : ℝ)) ^ 2 +
        Real.log ((k m : ℝ) + 1) / (k m : ℝ))) ?_ ?_
    · filter_upwards [hkn, hL_top.eventually_ge_atTop 2] with m hm hLm
      have hexp2 : Real.exp 2 ≤ (n m : ℝ) / (k m : ℝ) :=
        (Real.le_log_iff_exp_le (div_pos (Nat.cast_pos.mpr (hm.1.trans hm.2))
          (Nat.cast_pos.mpr hm.1))).mp hLm
      simpa only [Real.norm_eq_abs] using hbound hm.1 hexp2
    · have hL2 : Tendsto (fun m ↦ 1 / Real.log ((n m : ℝ) / (k m : ℝ)) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hL_top)
      simpa using (hL2.add (tendsto_log_add_one_div_atTop_zero hk_top)).const_mul 16
  simpa using herr_lim.add hmain_lim

/-- First-order asymptotic `Real.log (n m / k m) * girardLogLogMean (n m) (k m) → 1` along any
intermediate sequence `k m → ∞` with `k m / n m → 0`. -/
theorem tendsto_log_mul_girardLogLogMean {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ Real.log ((n m : ℝ) / (k m : ℝ)) * girardLogLogMean (n m) (k m))
      atTop (𝓝 1) :=
  tendsto_log_mul_of_abs_sub_le hkn hk_top hkn_zero abs_log_mul_girardLogLogMean_sub_le

/-- First-order asymptotic `Real.log (n m / k m) * girardLogLogMean₀ (n m) (k m) → 1` along any
intermediate sequence `k m → ∞` with `k m / n m → 0`. -/
theorem tendsto_log_mul_girardLogLogMean₀ {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ Real.log ((n m : ℝ) / (k m : ℝ)) * girardLogLogMean₀ (n m) (k m))
      atTop (𝓝 1) :=
  tendsto_log_mul_of_abs_sub_le hkn hk_top hkn_zero abs_log_mul_girardLogLogMean₀_sub_le

/-- Girard's (2004) exact asymptotic equivalence
`girardLogLogMean₀ (n m) (k m) / ((1 / log (n m / k m)) * (1 - 1 / log (n m / k m))) → 1`
for any intermediate sequence `k m → ∞` with `k m / n m → 0`. -/
theorem tendsto_girardLogLogMean₀_div_asymptotic {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m ↦
      girardLogLogMean₀ (n m) (k m) /
        ((1 / Real.log ((n m : ℝ) / (k m : ℝ))) * (1 - 1 / Real.log ((n m : ℝ) / (k m : ℝ)))))
      atTop (𝓝 1) := by
  have hL_top := tendsto_log_div_atTop hkn hkn_zero
  have hnum := tendsto_log_mul_girardLogLogMean₀ hkn hk_top hkn_zero
  have hden : Tendsto (fun m ↦ 1 - 1 / Real.log ((n m : ℝ) / (k m : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hL_top)
  have hdiv : Tendsto ((fun m ↦ Real.log ((n m : ℝ) / (k m : ℝ)) * girardLogLogMean₀ (n m) (k m)) /
      (fun m ↦ 1 - 1 / Real.log ((n m : ℝ) / (k m : ℝ)))) atTop (𝓝 1) := by
    simpa only [div_one] using hnum.div hden one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [hL_top.eventually_ge_atTop 2] with m hLm
  have hL_ne : Real.log ((n m : ℝ) / (k m : ℝ)) ≠ 0 := by linarith
  have hden_ne : 1 - 1 / Real.log ((n m : ℝ) / (k m : ℝ)) ≠ 0 := by
    linarith [div_le_div_of_nonneg_left one_pos.le (by norm_num) hLm]
  simp only [Pi.div_apply]; field_simp [hL_ne, hden_ne]

private lemma abs_mul_weight_le {e C x y : ℝ} (hx : 0 ≤ x) (hxy : 0 < x + y)
    (he : |e| ≤ C * (x + y)) : |e * (x / (x + y))| ≤ C * x := by
  rw [abs_mul, abs_of_nonneg (div_nonneg hx hxy.le)]
  exact (mul_le_mul_of_nonneg_right he (div_nonneg hx hxy.le)).trans_eq
    (by field_simp [hxy.ne'])

/-- Two-term remainder decomposition of `(log (n m / k m) * girardLogLogMean (n m) (k m))⁻¹`
around `1 + 1 / log (n m / k m)` separating the `(log (n m / k m))⁻¹` and `√(k m)` scales. -/
theorem exists_decomp_inv_log_mul_girardLogLogMean {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    ∃ r₁ r₂ : ℕ → ℝ,
      (∀ᶠ m in atTop,
        (Real.log ((n m : ℝ) / (k m : ℝ)) * girardLogLogMean (n m) (k m))⁻¹ =
          1 + 1 / Real.log ((n m : ℝ) / (k m : ℝ)) + r₁ m + r₂ m) ∧
      Tendsto (fun m ↦ Real.log ((n m : ℝ) / (k m : ℝ)) * r₁ m) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ Real.sqrt (k m : ℝ) * r₂ m) atTop (𝓝 0) := by
  have hL_top := tendsto_log_div_atTop hkn hkn_zero
  let L₀ : ℕ → ℝ := fun m ↦ Real.log ((n m : ℝ) / (k m : ℝ))
  let a : ℕ → ℝ := fun m ↦ 1 / L₀ m ^ 2
  let b : ℕ → ℝ := fun m ↦ Real.log ((k m : ℝ) + 1) / (k m : ℝ)
  let err : ℕ → ℝ := fun m ↦ (L₀ m * girardLogLogMean (n m) (k m))⁻¹ - (1 + 1 / L₀ m)
  let r₁ : ℕ → ℝ := fun m ↦ err m * (a m / (a m + b m))
  let r₂ : ℕ → ℝ := fun m ↦ err m * (b m / (a m + b m))
  have hweights : ∀ᶠ m in atTop, 0 < a m ∧ 0 ≤ b m ∧ |err m| ≤ 84 * (a m + b m) := by
    filter_upwards [hkn, hk_top.eventually_ge_atTop 4, hL_top.eventually_ge_atTop 4] with
      m hm hk4 hLm
    have hk1 : (1 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast (by omega : 1 ≤ k m)
    have hexp4 : Real.exp 4 ≤ (n m : ℝ) / (k m : ℝ) :=
      (Real.le_log_iff_exp_le (div_pos (Nat.cast_pos.mpr (hm.1.trans hm.2))
        (Nat.cast_pos.mpr hm.1))).mp hLm
    exact ⟨by dsimp [a]; positivity,
      div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _),
      abs_inv_log_mul_girardLogLogMean_sub_le hk4 hexp4⟩
  refine ⟨r₁, r₂, ?_, ?_, ?_⟩
  · filter_upwards [hweights] with m ⟨ha_pos, hb_nn, _⟩
    have hr : r₁ m + r₂ m = err m := by
      dsimp only [r₁, r₂]
      rw [← mul_add, ← add_div, div_self (add_pos_of_pos_of_nonneg ha_pos hb_nn).ne', mul_one]
    dsimp only [err] at hr; linarith
  · refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_const_nhds (x := (84 : ℝ))).div_atTop hL_top)
    filter_upwards [hweights, hL_top.eventually_ge_atTop 4] with m ⟨ha_pos, hb_nn, herr_le⟩ hLm
    have hL_pos : 0 < L₀ m := by dsimp [L₀]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hL_pos]
    exact (mul_le_mul_of_nonneg_left
      (abs_mul_weight_le ha_pos.le (add_pos_of_pos_of_nonneg ha_pos hb_nn) herr_le)
      hL_pos.le).trans_eq (by dsimp [a, L₀]; field_simp [hL_pos.ne'])
  · refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_log_add_one_div_sqrt_zero hk_top).const_mul 84)
    filter_upwards [hweights, hk_top.eventually_ge_atTop 4] with m ⟨ha_pos, hb_nn, herr_le⟩ hk4
    have hab_pos : 0 < b m + a m := add_pos_of_nonneg_of_pos hb_nn ha_pos
    have hr2 : |r₂ m| ≤ 84 * b m := by
      simpa only [r₂, add_comm (b m) (a m)] using
        abs_mul_weight_le hb_nn hab_pos (by simpa only [add_comm] using herr_le)
    have hm_pos : (0 : ℝ) < (k m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hr2 (Real.sqrt_nonneg _)).trans_eq (by
      dsimp [b]
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne', hm_pos.ne']
      rw [Real.sq_sqrt hm_pos.le])

/-- Root-`k` negligible reciprocal error when `√(k m) / (log (n m / k m)) ^ 2 → 0`. -/
theorem tendsto_sqrt_mul_inv_log_mul_girardLogLogMean_sub {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0))
    (hsqrt : Tendsto (fun m ↦ Real.sqrt (k m : ℝ) / Real.log ((n m : ℝ) / (k m : ℝ)) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun m ↦ Real.sqrt (k m : ℝ) *
      ((Real.log ((n m : ℝ) / (k m : ℝ)) * girardLogLogMean (n m) (k m))⁻¹ -
        (1 + 1 / Real.log ((n m : ℝ) / (k m : ℝ))))) atTop (𝓝 0) := by
  have hL_top := tendsto_log_div_atTop hkn hkn_zero
  refine squeeze_zero_norm' ?_
    (by simpa using (hsqrt.add (tendsto_log_add_one_div_sqrt_zero hk_top)).const_mul 84)
  filter_upwards [hkn, hk_top.eventually_ge_atTop 4, hL_top.eventually_ge_atTop 4] with
    m hm hk4 hLm
  have hexp4 : Real.exp 4 ≤ (n m : ℝ) / (k m : ℝ) :=
    (Real.le_log_iff_exp_le (div_pos (Nat.cast_pos.mpr (hm.1.trans hm.2))
      (Nat.cast_pos.mpr hm.1))).mp hLm
  have hm_pos : (0 : ℝ) < (k m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (abs_inv_log_mul_girardLogLogMean_sub_le hk4 hexp4)
    (Real.sqrt_nonneg _)).trans_eq (by
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne', hm_pos.ne',
        (by linarith : Real.log ((n m : ℝ) / (k m : ℝ)) ≠ 0)]
      rw [Real.sq_sqrt hm_pos.le])

end Asymptotics

end ProbabilityTheory
