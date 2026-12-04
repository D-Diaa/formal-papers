module

public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Catalan's Constant: L-Function, Integral Representations, and Analytic Helpers

This module develops foundational bounds, `L`-function and integral representations, and
asymptotic helpers for Catalan's constant `PaperLib.DirichletBeta.catalanConstant`
(`PaperLib.NumberTheory.LSeries.DirichletBeta` module) together with the primitive odd Dirichlet
character modulo `4` (`PaperLib.DirichletBeta.dirichletBetaChar`) and the Rivoal–Zudilin kernel
(`PaperLib.Real.rivoalZudilinKernel`):

1. **Alternating-series convergence and sharp rational bounds**:
   summability and `HasSum` for `(-1 : ℝ) ^ k / (2 * k + 1 : ℝ) ^ 2` to
   `PaperLib.DirichletBeta.catalanConstant`, and the enclosures
   `(8 : ℝ) / 9 < PaperLib.DirichletBeta.catalanConstant < 1`.
2. **Dirichlet `L`-function identification**:
   `(PaperLib.DirichletBeta.catalanConstant : ℂ) = DirichletCharacter.LFunction
   PaperLib.DirichletBeta.dirichletBetaChar 2`.
3. **Integral representations and Rivoal–Zudilin kernel**:
   `∫ t in 0..1, Real.arctan t / t = PaperLib.DirichletBeta.catalanConstant`,
   `∫ θ in 0..(Real.pi / 2), θ / Real.sin θ = 2 * PaperLib.DirichletBeta.catalanConstant`,
   properties of `PaperLib.Real.rivoalZudilinKernel` (`x * y * (1 - x) * (1 - y) / (1 - x * y)`)
   on `[0, 1] × [0, 1]` (nonnegativity, bound `≤ 1 / 4`, and continuity on `[0, 1]²`),
   integrability and evaluation
   `∫ p in Icc 0 1 ×ˢ Icc 0 1, (√(p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹ = 8 * G`,
   and the Rivoal–Zudilin zero-index series
   `∑' k, 4 * (4 ^ k * k! ^ 2) / ((2k + 1) * (2k + 1)!) = 8 * G`.
4. **Prime-number-theorem and Stirling helpers**:
   `PaperLib.Real.tendsto_log_lcmUpto_div_atTop` (`log (Nat.lcmUpto n) / n → 1`, via
   `TauCeti.primeIdealTheorem ℚ` and `Chebyshev.psi_eq_log_lcmUpto`) and
   `PaperLib.Real.abs_log_Gamma_sub_binet_le` (Binet's Stirling bound with constant `2 / x`, via
   `TauCeti.abs_log_norm_Gamma_sub_stirling_le` at `δ = Real.pi / 2`).

## Main declarations

* `PaperLib.DirichletBeta.summable_catalanConstant_series`,
  `PaperLib.DirichletBeta.hasSum_catalanConstant`,
  `PaperLib.DirichletBeta.eight_div_nine_lt_catalanConstant`,
  `PaperLib.DirichletBeta.catalanConstant_lt_one`
* `PaperLib.DirichletBeta.catalanConstant_eq_LFunction_two`
* `PaperLib.DirichletBeta.integral_arctan_div_id_eq_catalanConstant`,
  `PaperLib.DirichletBeta.integral_theta_div_sin_eq_two_mul_catalanConstant`
* `PaperLib.Real.rivoalZudilinKernel`, `PaperLib.Real.rivoalZudilinKernel_def`,
  `PaperLib.Real.rivoalZudilinKernel_zero_left`, `PaperLib.Real.rivoalZudilinKernel_zero_right`,
  `PaperLib.Real.rivoalZudilinKernel_one_left`, `PaperLib.Real.rivoalZudilinKernel_one_right`,
  `PaperLib.Real.rivoalZudilinKernel_nonneg`, `PaperLib.Real.rivoalZudilinKernel_le_one_fourth`,
  `PaperLib.Real.continuousOn_rivoalZudilinKernel`
* `PaperLib.Real.integrableOn_double_catalan_kernel`,
  `PaperLib.DirichletBeta.integral_double_catalan_kernel_eq_eight_mul_catalanConstant`,
  `PaperLib.DirichletBeta.series_rivoalZudilin_zero_eq_eight_mul_catalanConstant`
* `PaperLib.Real.tendsto_log_lcmUpto_div_atTop`, `PaperLib.Real.abs_log_Gamma_sub_binet_le`

## References

* T. Rivoal and W. Zudilin, *Diophantine properties of numbers related to Catalan's constant*,
  Math. Ann. 326 (2003), 705–721, `doi:10.1007/s00208-003-0420-2`.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, Section 12.33.
* T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  `doi:10.1007/978-3-662-28579-4`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval NNReal Real

namespace PaperLib

section Series

private lemma summable_inv_two_mul_add_one_sq :
    Summable (fun k : ℕ ↦ ((2 * k + 1 : ℝ) ^ 2)⁻¹) := by
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by
    dsimp only at hab; omega
  refine (h.comp_injective hinj).congr fun k ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

private lemma antitone_inv_two_mul_add_one_sq :
    Antitone (fun k : ℕ ↦ ((2 * k + 1 : ℝ) ^ 2)⁻¹) :=
  fun a b _ ↦ inv_anti₀ (sq_pos_of_pos (by positivity)) (by gcongr)

/-- The alternating series defining `PaperLib.DirichletBeta.catalanConstant` is summable. -/
theorem DirichletBeta.summable_catalanConstant_series :
    Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) ^ 2)) := by
  simpa only [div_eq_mul_inv] using summable_inv_two_mul_add_one_sq.alternating

/-- The alternating series has sum `PaperLib.DirichletBeta.catalanConstant`. -/
theorem DirichletBeta.hasSum_catalanConstant :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) ^ 2))
      PaperLib.DirichletBeta.catalanConstant := by
  rw [PaperLib.DirichletBeta.catalanConstant_eq_tsum]
  exact DirichletBeta.summable_catalanConstant_series.hasSum

private lemma tendsto_alternating_catalanConstant :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * ((2 * k + 1 : ℝ) ^ 2)⁻¹)
      atTop (𝓝 PaperLib.DirichletBeta.catalanConstant) := by
  simpa only [← div_eq_mul_inv, ← PaperLib.DirichletBeta.catalanConstant_eq_tsum] using
    summable_inv_two_mul_add_one_sq.tendsto_alternating_series_tsum

/-- Lower bound `8 / 9 < PaperLib.DirichletBeta.catalanConstant` from the 4-term alternating
partial sum. -/
theorem DirichletBeta.eight_div_nine_lt_catalanConstant :
    (8 : ℝ) / 9 < PaperLib.DirichletBeta.catalanConstant := by
  have hle := antitone_inv_two_mul_add_one_sq.alternating_series_le_tendsto
    tendsto_alternating_catalanConstant 2
  exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ]) hle

/-- Upper bound `PaperLib.DirichletBeta.catalanConstant < 1` from the 3-term alternating partial
sum. -/
theorem DirichletBeta.catalanConstant_lt_one :
    PaperLib.DirichletBeta.catalanConstant < 1 := by
  have hle := antitone_inv_two_mul_add_one_sq.tendsto_le_alternating_series
    tendsto_alternating_catalanConstant 1
  exact lt_of_le_of_lt hle (by norm_num [Finset.sum_range_succ])

end Series

section DirichletChar

/-- Catalan's constant equals the Dirichlet `L`-value `L(2, χ₄)`. -/
theorem DirichletBeta.catalanConstant_eq_LFunction_two :
    (PaperLib.DirichletBeta.catalanConstant : ℂ) =
      DirichletCharacter.LFunction PaperLib.DirichletBeta.dirichletBetaChar 2 := by
  rw [← PaperLib.DirichletBeta.dirichletBeta_two, PaperLib.DirichletBeta.dirichletBeta_def]

end DirichletChar

section Integrals

namespace Real

private lemma partial_sum_alternating_mem_Icc {a : ℕ → ℝ} (h_nn : ∀ k, 0 ≤ a k)
    (h_anti : Antitone a) (N : ℕ) :
    (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k) ∈ Set.Icc 0 (a 0) := by
  have heven_nn : ∀ m : ℕ, 0 ≤ ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
      have hdiff : 0 ≤ a (2 * m) - a (2 * m + 1) := sub_nonneg.mpr (h_anti (by omega))
      simp only [pow_add, pow_one, mul_neg, mul_one, Even.neg_one_pow (even_two_mul m), one_mul]
      linarith
  have hodd_le : ∀ m : ℕ, ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * a k ≤ a 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hdiff : 0 ≤ a (2 * m + 1) - a (2 * m + 2) := sub_nonneg.mpr (h_anti (by omega))
      simp only [pow_add, pow_one, pow_two, mul_neg, mul_one, neg_mul,
        Even.neg_one_pow (even_two_mul m), one_mul]
      linarith
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · refine ⟨heven_nn m, ?_⟩
    rcases m with _ | m
    · simpa using h_nn 0
    · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ,
        Odd.neg_one_pow (odd_two_mul_add_one m)]
      linarith [hodd_le m, h_nn (2 * m + 1)]
  · refine ⟨?_, hodd_le m⟩
    rw [Finset.sum_range_succ, Even.neg_one_pow (even_two_mul m)]
    linarith [heven_nn m, h_nn (2 * m)]

private lemma arctan_div_partial_sum_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) / (2 * k + 1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  let a : ℕ → ℝ := fun k ↦ t ^ (2 * k) / (2 * k + 1 : ℝ)
  have h_nn : ∀ k, 0 ≤ a k := fun k ↦ by dsimp [a]; positivity
  have h_anti : Antitone a := fun i j hij ↦
    div_le_div₀ (by positivity) (pow_le_pow_of_le_one ht0 ht1 (by omega))
      (by positivity) (by gcongr)
  have hmem := partial_sum_alternating_mem_Icc h_nn h_anti N
  have hsum_eq : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) / (2 * k + 1 : ℝ) =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp [a]; ring
  rw [hsum_eq]
  exact ⟨hmem.1, hmem.2.trans_eq (by dsimp [a]; norm_num)⟩

private lemma hasSum_arctan_div_id {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * t ^ (2 * k) / (2 * k + 1 : ℝ))
      (Real.arctan t / t) := by
  have hnorm : ‖t‖ < 1 := by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2
  refine ((Real.hasSum_arctan hnorm).mul_right t⁻¹).congr_fun fun k ↦ ?_
  rw [pow_succ, div_eq_mul_inv]
  have ht0 : t ≠ 0 := ht.1.ne'
  push_cast; field_simp [ht0]

private lemma intervalIntegrable_arctan_div_id :
    IntervalIntegrable (fun t : ℝ ↦ Real.arctan t / t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine ⟨(Real.continuous_arctan.measurable.div measurable_id).aestronglyMeasurable, ?_⟩
  refine HasFiniteIntegral.of_bounded (C := 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htend := (hasSum_arctan_div_id ht).tendsto_sum_nat
  have h0 := ge_of_tendsto htend (Eventually.of_forall fun N ↦
    (arctan_div_partial_sum_mem_Icc ht.1.le ht.2.le N).1)
  rw [Real.norm_of_nonneg h0]
  exact le_of_tendsto htend (Eventually.of_forall fun N ↦
    (arctan_div_partial_sum_mem_Icc ht.1.le ht.2.le N).2)

end Real

/-- Integral representation
`∫ t in 0..1, Real.arctan t / t = PaperLib.DirichletBeta.catalanConstant`. -/
theorem DirichletBeta.integral_arctan_div_id_eq_catalanConstant :
    ∫ t in (0 : ℝ)..1, Real.arctan t / t = PaperLib.DirichletBeta.catalanConstant := by
  let F : ℕ → ℝ → ℝ := fun N t ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) / (2 * k + 1 : ℝ)
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) (volume.restrict (Ι (0 : ℝ) 1)) := fun N ↦
    Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop)
  have h_bound : ∀ N, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖F N t‖ ≤ (1 : ℝ) := fun N ↦
    Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have hmem := Real.arctan_div_partial_sum_mem_Icc ht.1.le ht.2 N
      rw [Real.norm_of_nonneg hmem.1]; exact hmem.2
  have h_lim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      Tendsto (fun N ↦ F N t) atTop (𝓝 (Real.arctan t / t)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    exact (Real.hasSum_arctan_div_id ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩).tendsto_sum_nat
  have htend_int := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ (1 : ℝ)) (Eventually.of_forall hF_meas) (Eventually.of_forall h_bound)
    intervalIntegrable_const h_lim
  have hF_eval : ∀ N : ℕ, ∫ t in (0 : ℝ)..1, F N t =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) ^ 2) := fun N ↦ by
    dsimp [F]
    rw [intervalIntegral.integral_finsetSum
      (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (fun t : ℝ ↦ (-1 : ℝ) ^ k * t ^ (2 * k) / (2 * k + 1 : ℝ)) =
        fun t : ℝ ↦ ((-1 : ℝ) ^ k / (2 * k + 1 : ℝ)) * t ^ (2 * k) := by ext t; ring
    rw [hmul, intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow, zero_pow (by omega : 2 * k + 1 ≠ 0), sub_zero, Nat.cast_mul, Nat.cast_ofNat]
    have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h2k]
  have htend_sum : Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..1, F N t) atTop
      (𝓝 PaperLib.DirichletBeta.catalanConstant) := by
    simp_rw [hF_eval]; exact DirichletBeta.hasSum_catalanConstant.tendsto_sum_nat
  exact tendsto_nhds_unique htend_int htend_sum

namespace Real

private lemma two_mul_arctan_div_sin_mul_deriv (t : ℝ) :
    (2 * Real.arctan t / Real.sin (2 * Real.arctan t)) * (2 / (1 + t ^ 2)) =
      2 * (Real.arctan t / t) := by
  have hsin : Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hpos : (0 : ℝ) < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hpos.ne']
    rw [Real.sq_sqrt (by positivity)]
  rw [hsin]
  by_cases ht0 : t = 0
  · simp [ht0]
  · have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [ht0, hden]

private lemma hasDerivAt_two_mul_arctan (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * Real.arctan x) (2 / (1 + t ^ 2)) t := by
  convert (Real.hasDerivAt_arctan t).const_mul 2 using 1; ring

private lemma intervalIntegrable_theta_div_sin :
    IntervalIntegrable (fun θ : ℝ ↦ θ / Real.sin θ) volume 0 (Real.pi / 2) := by
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := fun t ↦ 2 * Real.arctan t) (f' := fun t ↦ 2 / (1 + t ^ 2))
    (g := fun θ : ℝ ↦ θ / Real.sin θ) (by fun_prop)
    (fun t _ ↦ hasDerivAt_two_mul_arctan t) (fun t _ ↦ by positivity)
  have hf0 : 2 * Real.arctan 0 = 0 := by simp
  have hf1 : 2 * Real.arctan 1 = Real.pi / 2 := by simp [Real.arctan_one]; ring
  rw [hf0, hf1] at hiff
  refine hiff.mp ?_
  have hfn : (fun t : ℝ ↦ ((fun θ ↦ θ / Real.sin θ) ∘ fun t ↦ 2 * Real.arctan t) t *
      (2 / (1 + t ^ 2))) = fun t : ℝ ↦ 2 * (Real.arctan t / t) :=
    funext two_mul_arctan_div_sin_mul_deriv
  rw [hfn]
  exact intervalIntegrable_arctan_div_id.const_mul 2

end Real

/-- Integral representation
`∫ θ in 0..(π / 2), θ / sin θ = 2 * PaperLib.DirichletBeta.catalanConstant`. -/
theorem DirichletBeta.integral_theta_div_sin_eq_two_mul_catalanConstant :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), θ / Real.sin θ =
      2 * PaperLib.DirichletBeta.catalanConstant := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := fun t ↦ 2 * Real.arctan t) (f' := fun t ↦ 2 / (1 + t ^ 2))
    (g := fun θ : ℝ ↦ θ / Real.sin θ) (by fun_prop)
    (fun t _ ↦ Real.hasDerivAt_two_mul_arctan t) (fun t _ ↦ by positivity)
  have hf0 : 2 * Real.arctan 0 = 0 := by simp
  have hf1 : 2 * Real.arctan 1 = Real.pi / 2 := by simp [Real.arctan_one]; ring
  have hfn : (fun t : ℝ ↦ ((fun θ ↦ θ / Real.sin θ) ∘ fun t ↦ 2 * Real.arctan t) t *
      (2 / (1 + t ^ 2))) = fun t : ℝ ↦ 2 * (Real.arctan t / t) :=
    funext Real.two_mul_arctan_div_sin_mul_deriv
  rw [hf0, hf1, hfn, intervalIntegral.integral_const_mul,
    DirichletBeta.integral_arctan_div_id_eq_catalanConstant] at hsub
  exact hsub.symm

namespace Real

/-- The Rivoal–Zudilin kernel $\psi(x, y) = \frac{x y (1 - x)(1 - y)}{1 - x y}$. -/
noncomputable def rivoalZudilinKernel (x y : ℝ) : ℝ :=
  x * y * (1 - x) * (1 - y) / (1 - x * y)

/-- Definitional unfolding of `PaperLib.Real.rivoalZudilinKernel`. -/
theorem rivoalZudilinKernel_def (x y : ℝ) :
    rivoalZudilinKernel x y = x * y * (1 - x) * (1 - y) / (1 - x * y) := by
  rfl

/-- `PaperLib.Real.rivoalZudilinKernel` vanishes when `x = 0`. -/
@[simp, grind =]
theorem rivoalZudilinKernel_zero_left (y : ℝ) : rivoalZudilinKernel 0 y = 0 := by
  simp [rivoalZudilinKernel_def]

/-- `PaperLib.Real.rivoalZudilinKernel` vanishes when `y = 0`. -/
@[simp, grind =]
theorem rivoalZudilinKernel_zero_right (x : ℝ) : rivoalZudilinKernel x 0 = 0 := by
  simp [rivoalZudilinKernel_def]

/-- `PaperLib.Real.rivoalZudilinKernel` vanishes when `x = 1`. -/
@[simp, grind =]
theorem rivoalZudilinKernel_one_left (y : ℝ) : rivoalZudilinKernel 1 y = 0 := by
  simp [rivoalZudilinKernel_def]

/-- `PaperLib.Real.rivoalZudilinKernel` vanishes when `y = 1`. -/
@[simp, grind =]
theorem rivoalZudilinKernel_one_right (x : ℝ) : rivoalZudilinKernel x 1 = 0 := by
  simp [rivoalZudilinKernel_def]

/-- `PaperLib.Real.rivoalZudilinKernel` is nonnegative on `[0, 1] × [0, 1]`. -/
theorem rivoalZudilinKernel_nonneg {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ rivoalZudilinKernel x y := by
  rw [rivoalZudilinKernel_def]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hx.1 hy.1) (sub_nonneg.mpr hx.2)) (sub_nonneg.mpr hy.2))
    (sub_nonneg.mpr (by nlinarith [hx.1, hx.2, hy.1, hy.2]))

/-- On `[0, 1] × [0, 1]`, `PaperLib.Real.rivoalZudilinKernel x y ≤ 1 / 4`. -/
theorem rivoalZudilinKernel_le_one_fourth {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : rivoalZudilinKernel x y ≤ 1 / 4 := by
  rw [rivoalZudilinKernel_def]
  by_cases hden : 1 - x * y = 0
  · rw [hden, div_zero]; norm_num
  · have hden_pos : 0 < 1 - x * y :=
      lt_of_le_of_ne (sub_nonneg.mpr (by nlinarith [hx.1, hx.2, hy.1, hy.2])) (Ne.symm hden)
    rw [div_le_iff₀ hden_pos]
    have hx4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hy1 : y * (1 - y) ≤ 1 - x * y := by
      have : 1 - y ≤ 1 - x * y := by nlinarith [hx.1, hx.2, hy.1]
      nlinarith [hy.1, hy.2]
    have hprod := mul_le_mul hx4 hy1 (mul_nonneg hy.1 (sub_nonneg.mpr hy.2)) (by norm_num)
    linarith

/-- `PaperLib.Real.rivoalZudilinKernel` is continuous on `[0, 1] × [0, 1]`. -/
theorem continuousOn_rivoalZudilinKernel :
    ContinuousOn (fun p : ℝ × ℝ ↦ rivoalZudilinKernel p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro p hp
  by_cases hp1 : p = (1, 1)
  · rw [hp1, ContinuousWithinAt, rivoalZudilinKernel_one_left]
    have hlim_ub : Tendsto (fun q : ℝ × ℝ ↦ 1 - q.1)
        (𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1] (1, 1)) (𝓝 0) := by
      have h : Continuous (fun q : ℝ × ℝ ↦ 1 - q.1) := by fun_prop
      simpa using (h.tendsto (1, 1)).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact rivoalZudilinKernel_nonneg hq.1 hq.2
    · filter_upwards [self_mem_nhdsWithin] with q hq
      change rivoalZudilinKernel q.1 q.2 ≤ 1 - q.1
      by_cases hden : 1 - q.1 * q.2 = 0
      · rw [rivoalZudilinKernel_def, hden, div_zero]; linarith [hq.1.2]
      · have hden_pos : 0 < 1 - q.1 * q.2 :=
          lt_of_le_of_ne (sub_nonneg.mpr (by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]))
            (Ne.symm hden)
        rw [rivoalZudilinKernel_def, div_le_iff₀ hden_pos]
        have h1 : 1 - q.2 ≤ 1 - q.1 * q.2 := by nlinarith [hq.1.1, hq.1.2, hq.2.1]
        have h2 : q.1 * q.2 ≤ 1 := by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
        have h3 : q.1 * q.2 * (1 - q.1) ≤ 1 - q.1 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hq.1.2)
        have h4 := mul_le_mul h3 h1 (sub_nonneg.mpr hq.2.2) (sub_nonneg.mpr hq.1.2)
        linarith
  · have hden_ne : 1 - p.1 * p.2 ≠ 0 := fun h0 ↦
      hp1 (by ext <;> nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2])
    refine ContinuousAt.continuousWithinAt ?_
    have hcont : ContinuousAt (fun q : ℝ × ℝ ↦
        q.1 * q.2 * (1 - q.1) * (1 - q.2) / (1 - q.1 * q.2)) p := by
      fun_prop (disch := exact hden_ne)
    simpa only [rivoalZudilinKernel_def] using hcont

private lemma hasDerivAt_inner_catalan_antideriv {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y < 1) :
    HasDerivAt (fun z : ℝ ↦ -(2 / (x * Real.sqrt (1 - x))) *
      Real.arctan (Real.sqrt (x / (1 - x)) * Real.sqrt (1 - z)))
      ((Real.sqrt (x * (1 - y)) * (1 - x * y))⁻¹) y := by
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1y : 0 < 1 - y := sub_pos.mpr hy
  have h1xy : 0 < 1 - x * y := by nlinarith [hx0, hx.2, hy]
  have hd1 : HasDerivAt (fun z : ℝ ↦ Real.sqrt (1 - z)) (-1 / (2 * Real.sqrt (1 - y))) y := by
    simpa [neg_div] using ((hasDerivAt_id y).const_sub (1 : ℝ)).sqrt h1y.ne'
  have hd3 := ((hd1.const_mul (Real.sqrt (x / (1 - x)))).arctan).const_mul
    (-(2 / (x * Real.sqrt (1 - x))))
  refine hd3.congr_deriv ?_
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
  have hs1x : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
  have hs1y : Real.sqrt (1 - y) ≠ 0 := (Real.sqrt_pos.mpr h1y).ne'
  have hsq_x : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hsq_1x : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt h1x.le
  rw [Real.sqrt_mul hx0.le, Real.sqrt_div hx0.le]
  have hden1 : (1 : ℝ) + (Real.sqrt x / Real.sqrt (1 - x) * Real.sqrt (1 - y)) ^ 2 =
      (1 - x * y) / (1 - x) := by
    rw [mul_pow, div_pow, hsq_x, hsq_1x, Real.sq_sqrt h1y.le]
    field_simp [h1x.ne']; ring
  rw [hden1]
  field_simp [hx0.ne', h1x.ne', h1xy.ne', hsx, hs1x, hs1y]
  rw [hsq_x, hsq_1x]; ring

private lemma setLIntegral_inner_double_catalan_kernel {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ y in Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal ((Real.sqrt (x * (1 - y)) * (1 - x * y))⁻¹) =
      ENNReal.ofReal (2 / (x * Real.sqrt (1 - x)) * Real.arctan (Real.sqrt (x / (1 - x)))) := by
  let f : ℝ → ℝ := fun y ↦ (Real.sqrt (x * (1 - y)) * (1 - x * y))⁻¹
  let F : ℝ → ℝ := fun y ↦ -(2 / (x * Real.sqrt (1 - x))) *
    Real.arctan (Real.sqrt (x / (1 - x)) * Real.sqrt (1 - y))
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_mem : ∀ n : ℕ, r n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp [r]
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa [r, one_div] using tendsto_const_nhds.sub h0
  have hcov : AECover (volume.restrict (Set.Ioo (0 : ℝ) 1)) atTop (fun n ↦ Set.Icc 0 (r n)) :=
    aecover_Ioo_of_Icc tendsto_const_nhds hr_lim
  have hm_f : Measurable fun y ↦ ENNReal.ofReal (f y) := by fun_prop
  have htend_l := hcov.lintegral_tendsto_of_nat hm_f.aemeasurable
  have h_sub : ∀ n : ℕ, ∫⁻ y in Set.Icc (0 : ℝ) (r n), ENNReal.ofReal (f y)
      ∂volume.restrict (Set.Ioo (0 : ℝ) 1) = ENNReal.ofReal (F (r n) - F 0) := fun n ↦ by
    have hrn := hr_mem n
    have hres : (volume.restrict (Set.Ioo (0 : ℝ) 1)).restrict (Set.Icc 0 (r n)) =
        volume.restrict (Set.Ioc 0 (r n)) := by
      rw [Measure.restrict_restrict measurableSet_Icc]
      have hset : Set.Icc (0 : ℝ) (r n) ∩ Set.Ioo 0 1 = Set.Ioc 0 (r n) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩, fun h ↦ ⟨⟨h.1.le, h.2⟩, ⟨h.1, h.2.trans_lt hrn.2⟩⟩⟩
      rw [hset]
    rw [hres]
    have hcont : ContinuousOn f (Set.Icc (0 : ℝ) (r n)) := fun y hy ↦ by
      refine ContinuousAt.continuousWithinAt ?_
      have hsq_pos : 0 < x * (1 - y) := mul_pos hx.1 (by linarith [hy.2, hrn.2])
      have hden_pos : 0 < 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2, hrn.2]
      have hm_ne := mul_ne_zero (Real.sqrt_pos.mpr hsq_pos).ne' hden_pos.ne'
      dsimp [f]; fun_prop (disch := exact hm_ne)
    have hint : IntegrableOn f (Set.Ioc (0 : ℝ) (r n)) volume :=
      (hcont.intervalIntegrable_of_Icc hrn.1.le).1
    have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (r n))] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _)
        (by nlinarith [hx.1, hx.2, hy.1, hy.2, hrn.2]))
    rw [← ofReal_integral_eq_lintegral_ofReal hint hf_nn,
      ← intervalIntegral.integral_of_le hrn.1.le]
    exact congrArg ENNReal.ofReal (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ by
        rw [uIcc_of_le hrn.1.le] at hy
        exact hasDerivAt_inner_catalan_antideriv hx (hy.2.trans_lt hrn.2))
      (hcont.intervalIntegrable_of_Icc hrn.1.le))
  simp_rw [h_sub] at htend_l
  have htend_val : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (F (r n) - F 0)) atTop
      (𝓝 (ENNReal.ofReal (2 / (x * Real.sqrt (1 - x)) *
        Real.arctan (Real.sqrt (x / (1 - x)))))) := by
    refine ENNReal.tendsto_ofReal ?_
    have hF_cont : ContinuousAt F 1 := by dsimp [F]; fun_prop
    have hF1 : F 1 = 0 := by simp [F]
    have hF0 : -F 0 = 2 / (x * Real.sqrt (1 - x)) * Real.arctan (Real.sqrt (x / (1 - x))) := by
      simp [F]
    rw [← hF0, ← zero_sub (F 0), ← hF1]
    exact (hF_cont.tendsto.comp hr_lim).sub tendsto_const_nhds
  rw [← setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
  exact tendsto_nhds_unique htend_l htend_val

private lemma integral_outer_catalan_subinterval {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a < b) :
    ∫ x in a..b, 2 / (x * Real.sqrt (1 - x)) * Real.arctan (Real.sqrt (x / (1 - x))) =
      4 * ∫ θ in Real.arcsin (Real.sqrt a)..Real.arcsin (Real.sqrt b), θ / Real.sin θ := by
  let h : ℝ → ℝ := fun x ↦ 2 / (x * Real.sqrt (1 - x)) * Real.arctan (Real.sqrt (x / (1 - x)))
  have hcont : ContinuousOn h (Set.Icc a b) := fun x hx ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    have hx0 : 0 < x := ha.1.trans_le hx.1
    have h1x : 0 < 1 - x := sub_pos.mpr (hx.2.trans_lt hb.2)
    have hm_ne := mul_ne_zero hx0.ne' (Real.sqrt_pos.mpr h1x).ne'
    dsimp [h]; fun_prop (disch := first | exact hm_ne | exact h1x.ne')
  let α : ℝ := Real.arcsin (Real.sqrt a)
  let β : ℝ := Real.arcsin (Real.sqrt b)
  have hα_pos : 0 < α := by
    rw [show α = Real.arcsin (Real.sqrt a) from rfl, ← Real.arcsin_zero]
    exact Real.arcsin_lt_arcsin (by norm_num) (Real.sqrt_pos.mpr ha.1)
      (Real.sqrt_le_one.mpr ha.2.le)
  have hβ_lt : β < Real.pi / 2 := by
    rw [show β = Real.arcsin (Real.sqrt b) from rfl, ← Real.arcsin_one]
    have hsq_lt : Real.sqrt b < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num; exact hb.2)
    exact Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg b]) hsq_lt le_rfl
  have hαβ_le : α ≤ β := Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hab.le)
  let φ : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2
  let φ' : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ * Real.cos θ
  have hφ_deriv : ∀ θ ∈ [[α, β]], HasDerivAt φ (φ' θ) θ := fun θ _ ↦ by
    convert (Real.hasDerivAt_sin θ).pow 2 using 1; dsimp [φ']; ring
  have hfa : φ α = a := by
    dsimp [φ, α]
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) (Real.sqrt_le_one.mpr ha.2.le),
      Real.sq_sqrt ha.1.le]
  have hfb : φ β = b := by
    dsimp [φ, β]
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg b]) (Real.sqrt_le_one.mpr hb.2.le),
      Real.sq_sqrt hb.1.le]
  have h_img : φ '' [[α, β]] ⊆ Set.Icc a b := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [uIcc_of_le hαβ_le] at hθ
    have hs_lo : Real.sin α ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (hθ.2.trans hβ_lt.le) hθ.1
    have hs_hi : Real.sin θ ≤ Real.sin β :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hα_pos, hθ.1])
        hβ_lt.le hθ.2
    have hsa : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le (by linarith [hαβ_le, hβ_lt])
    dsimp [φ]
    exact ⟨hfa ▸ pow_le_pow_left₀ hsa hs_lo 2, hfb ▸ pow_le_pow_left₀ (hsa.trans hs_lo) hs_hi 2⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' (g := h) hφ_deriv
    (by dsimp [φ']; fun_prop) (hcont.mono h_img)
  rw [hfa, hfb] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le hαβ_le] at hθ
  have hθ0 : 0 < θ := lt_of_lt_of_le hα_pos hθ.1
  have hθπ : θ < Real.pi / 2 := lt_of_le_of_lt hθ.2 hβ_lt
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθπ⟩
  have h1sin : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hsq_sin : Real.sqrt (Real.sin θ ^ 2 / Real.cos θ ^ 2) = Real.sin θ / Real.cos θ := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsin_pos.le, Real.sqrt_sq hcos_pos.le]
  have harc : Real.arctan (Real.sin θ / Real.cos θ) = θ := by
    rw [← Real.tan_eq_sin_div_cos, Real.arctan_tan (by linarith) hθπ]
  dsimp [h, φ, φ', Function.comp_def]
  rw [h1sin, Real.sqrt_sq hcos_pos.le, hsq_sin, harc]
  field_simp [hsin_pos.ne', hcos_pos.ne']; ring

private lemma tendsto_outer_catalan_subinterval {a b : ℕ → ℝ} (ha_lim : Tendsto a atTop (𝓝 0))
    (hb_lim : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      4 * ∫ θ in Real.arcsin (Real.sqrt (a n))..Real.arcsin (Real.sqrt (b n)), θ / Real.sin θ)
      atTop (𝓝 (8 * PaperLib.DirichletBeta.catalanConstant)) := by
  let α : ℕ → ℝ := fun n ↦ Real.arcsin (Real.sqrt (a n))
  let β : ℕ → ℝ := fun n ↦ Real.arcsin (Real.sqrt (b n))
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have h0 : Real.arcsin (Real.sqrt 0) = 0 := by simp
    rw [← h0]
    exact (Real.continuous_arcsin.comp Real.continuous_sqrt).continuousAt.tendsto.comp ha_lim
  have hβ_lim : Tendsto β atTop (𝓝 (Real.pi / 2)) := by
    have h1 : Real.arcsin (Real.sqrt 1) = Real.pi / 2 := by simp
    rw [← h1]
    exact (Real.continuous_arcsin.comp Real.continuous_sqrt).continuousAt.tendsto.comp hb_lim
  have hint_all := intervalIntegrable_theta_div_sin
  have hprim_cont : ContinuousOn (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..u, θ / Real.sin θ)
      (Set.Icc 0 (Real.pi / 2)) := by
    rw [← uIcc_of_le Real.pi_div_two_pos.le]
    exact intervalIntegral.continuousOn_primitive_interval' hint_all left_mem_uIcc
  have hprim_split : ∀ n : ℕ, ∫ θ in α n..β n, θ / Real.sin θ =
      (∫ θ in (0 : ℝ)..β n, θ / Real.sin θ) - ∫ θ in (0 : ℝ)..α n, θ / Real.sin θ := fun n ↦ by
    have hα_mem : α n ∈ [[(0 : ℝ), Real.pi / 2]] := by
      rw [uIcc_of_le Real.pi_div_two_pos.le]
      exact ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _), Real.arcsin_le_pi_div_two _⟩
    have hβ_mem : β n ∈ [[(0 : ℝ), Real.pi / 2]] := by
      rw [uIcc_of_le Real.pi_div_two_pos.le]
      exact ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _), Real.arcsin_le_pi_div_two _⟩
    have hi1 := hint_all.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc hα_mem)
    have hi2 := hint_all.mono_set (Set.uIcc_subset_uIcc hα_mem hβ_mem)
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hlim_sub : Tendsto (fun n : ℕ ↦ (∫ θ in (0 : ℝ)..β n, θ / Real.sin θ) -
      ∫ θ in (0 : ℝ)..α n, θ / Real.sin θ)
      atTop (𝓝 (2 * PaperLib.DirichletBeta.catalanConstant - 0)) := by
    refine Tendsto.sub ?_ ?_
    · rw [← DirichletBeta.integral_theta_div_sin_eq_two_mul_catalanConstant]
      refine (hprim_cont (Real.pi / 2) ⟨Real.pi_div_two_pos.le, le_rfl⟩).tendsto.comp ?_
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hβ_lim, Eventually.of_forall fun n ↦ ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _),
        Real.arcsin_le_pi_div_two _⟩⟩
    · have hzero : (∫ θ in (0 : ℝ)..(0 : ℝ), θ / Real.sin θ) = 0 := intervalIntegral.integral_same
      have hlim0 := (hprim_cont 0 ⟨le_rfl, Real.pi_div_two_pos.le⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hα_lim, Eventually.of_forall fun n ↦
          ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _), Real.arcsin_le_pi_div_two _⟩⟩)
      rw [hzero] at hlim0
      exact hlim0
  have h4 := hlim_sub.const_mul 4
  rw [sub_zero, show (4 : ℝ) * (2 * PaperLib.DirichletBeta.catalanConstant) =
    8 * PaperLib.DirichletBeta.catalanConstant by ring] at h4
  exact h4.congr fun n ↦ by rw [hprim_split n]

private lemma setLIntegral_outer_catalan :
    ∫⁻ x in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 / (x * Real.sqrt (1 - x)) * Real.arctan (Real.sqrt (x / (1 - x)))) =
      ENNReal.ofReal (8 * PaperLib.DirichletBeta.catalanConstant) := by
  let h : ℝ → ℝ := fun x ↦ 2 / (x * Real.sqrt (1 - x)) * Real.arctan (Real.sqrt (x / (1 - x)))
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
  have hab_mem : ∀ n : ℕ, a n ∈ Set.Ioo (0 : ℝ) 1 ∧ b n ∈ Set.Ioo (0 : ℝ) 1 ∧ a n < b n := by
    intro n
    dsimp [a, b]
    have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    exact ⟨⟨hp, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
  have hb_lim : Tendsto b atTop (𝓝 1) := by
    have hs : Tendsto (fun n : ℕ ↦ 1 - a n) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub ha_lim
    rw [sub_zero] at hs
    exact hs
  have hcov : AECover (volume.restrict (Set.Ioo (0 : ℝ) 1)) atTop (fun n ↦ Set.Icc (a n) (b n)) :=
    aecover_Ioo_of_Icc ha_lim hb_lim
  have hm_h : Measurable fun x ↦ ENNReal.ofReal (h x) := by fun_prop
  have htend_l := hcov.lintegral_tendsto_of_nat hm_h.aemeasurable
  have h_eval : ∀ n : ℕ, ∫⁻ x in Set.Icc (a n) (b n), ENNReal.ofReal (h x)
      ∂volume.restrict (Set.Ioo (0 : ℝ) 1) =
      ENNReal.ofReal (4 * ∫ θ in Real.arcsin (Real.sqrt (a n))..Real.arcsin (Real.sqrt (b n)),
        θ / Real.sin θ) := fun n ↦ by
    have hm := hab_mem n
    have hres : (volume.restrict (Set.Ioo (0 : ℝ) 1)).restrict (Set.Icc (a n) (b n)) =
        volume.restrict (Set.Ioc (a n) (b n)) := by
      rw [Measure.restrict_restrict measurableSet_Icc]
      have hset : Set.Icc (a n) (b n) ∩ Set.Ioo 0 1 = Set.Icc (a n) (b n) :=
        Set.inter_eq_left.mpr fun x hx ↦ ⟨hm.1.1.trans_le hx.1, hx.2.trans_lt hm.2.1.2⟩
      rw [hset]
      exact (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
    rw [hres]
    have hcont : ContinuousOn h (Set.Icc (a n) (b n)) := fun x hx ↦ by
      refine ContinuousAt.continuousWithinAt ?_
      have hx0 : 0 < x := hm.1.1.trans_le hx.1
      have h1x : 0 < 1 - x := sub_pos.mpr (hx.2.trans_lt hm.2.1.2)
      have hm_ne := mul_ne_zero hx0.ne' (Real.sqrt_pos.mpr h1x).ne'
      dsimp [h]; fun_prop (disch := first | exact hm_ne | exact h1x.ne')
    have hint : IntegrableOn h (Set.Ioc (a n) (b n)) volume :=
      (hcont.intervalIntegrable_of_Icc hm.2.2.le).1
    have hh_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (a n) (b n))] h := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      dsimp [h]
      exact mul_nonneg (div_nonneg zero_le_two (mul_nonneg (hm.1.1.trans hx.1).le
        (Real.sqrt_nonneg _))) (Real.arctan_nonneg.mpr (Real.sqrt_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint hh_nn,
      ← intervalIntegral.integral_of_le hm.2.2.le]
    exact congrArg ENNReal.ofReal (integral_outer_catalan_subinterval hm.1 hm.2.1 hm.2.2)
  simp_rw [h_eval] at htend_l
  exact tendsto_nhds_unique htend_l
    (ENNReal.tendsto_ofReal (tendsto_outer_catalan_subinterval ha_lim hb_lim))

private lemma setLIntegral_double_catalan_kernel_eq :
    ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal ((Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹) =
      ENNReal.ofReal (8 * PaperLib.DirichletBeta.catalanConstant) := by
  have hm : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹) := by fun_prop
  rw [Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod _ hm.aemeasurable,
    ← setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)),
    setLIntegral_congr_fun measurableSet_Ioo
      (fun _ hx ↦ setLIntegral_inner_double_catalan_kernel hx),
    setLIntegral_outer_catalan]

private lemma ae_nonneg_double_catalan_kernel :
    0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)]
      (fun p : ℝ × ℝ ↦ (Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹) := by
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  exact inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _)
    (sub_nonneg.mpr (by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2])))

/-- Integrability of `(√(x(1 - y)) (1 - x y))⁻¹` on `[0, 1] × [0, 1]`. -/
theorem integrableOn_double_catalan_kernel :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ ↦ (Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hm : Measurable fun p : ℝ × ℝ ↦ (Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹ := by
    fun_prop
  refine ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal ae_nonneg_double_catalan_kernel).mpr ?_⟩
  rw [setLIntegral_double_catalan_kernel_eq]
  exact ENNReal.ofReal_lt_top

end Real

/-- Double integral representation
`∫ p in Icc 0 1 ×ˢ Icc 0 1, (√(p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹ =
8 * PaperLib.DirichletBeta.catalanConstant`. -/
theorem DirichletBeta.integral_double_catalan_kernel_eq_eight_mul_catalanConstant :
    ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      (Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹ =
      8 * PaperLib.DirichletBeta.catalanConstant := by
  rw [integral_eq_lintegral_of_nonneg_ae Real.ae_nonneg_double_catalan_kernel
      Real.integrableOn_double_catalan_kernel.1,
    Real.setLIntegral_double_catalan_kernel_eq,
    ENNReal.toReal_ofReal (by linarith [PaperLib.DirichletBeta.catalanConstant_pos])]

namespace Real

private lemma prod_add_half_eq_factorial_div (k : ℕ) :
    ∏ j ∈ Finset.range (k + 1), ((j : ℝ) + 1 / 2) =
      ((2 * k + 1).factorial : ℝ) / (2 * (4 : ℝ) ^ k * (k.factorial : ℝ)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
        (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * ((2 * k + 1).factorial : ℝ) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hkfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, hkfac, pow_succ']
    have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h40 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hk0, h40, hk1]; ring

private lemma beta_integrand_re_eq {k : ℕ} {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    ((y : ℂ) ^ (((k : ℂ) + 1) - 1) * (1 - (y : ℂ)) ^ ((1 / 2 : ℂ) - 1)).re =
      y ^ k / Real.sqrt (1 - y) := by
  have hy1 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have hc1 : (y : ℂ) ^ (((k : ℂ) + 1) - 1) = ((y ^ k : ℝ) : ℂ) := by
    rw [add_sub_cancel_right, Complex.cpow_natCast, Complex.ofReal_pow]
  have hc2 : (1 - (y : ℂ)) ^ ((1 / 2 : ℂ) - 1) = (((Real.sqrt (1 - y))⁻¹ : ℝ) : ℂ) := by
    rw [show ((1 / 2 : ℂ) - 1) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hy1]
    congr 1
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hy1, Real.sqrt_eq_rpow]
  rw [hc1, hc2, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]

private lemma integral_pow_div_sqrt_one_sub (k : ℕ) :
    ∫ y in (0 : ℝ)..1, y ^ k / Real.sqrt (1 - y) =
      2 * (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 / ((2 * k + 1).factorial : ℝ) := by
  have hb := Complex.betaIntegral_symm ((k : ℂ) + 1) (1 / 2 : ℂ)
  rw [Complex.betaIntegral_eval_nat_add_one_right (u := (1 / 2 : ℂ)) (by norm_num) k] at hb
  have hre : (Complex.betaIntegral ((k : ℂ) + 1) (1 / 2 : ℂ)).re =
      ∫ y in (0 : ℝ)..1, y ^ k / Real.sqrt (1 - y) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    have hkre : (0 : ℝ) < ((k : ℂ) + 1).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
    have hint := (Complex.betaIntegral_convergent hkre (v := (1 / 2 : ℂ)) (by norm_num)).1
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [RCLike.re_eq_complex_re]; exact beta_integrand_re_eq hy
  rw [← hre, ← hb]
  have hprod_c : (∏ j ∈ Finset.range (k + 1), ((1 / 2 : ℂ) + j)) =
      ((∏ j ∈ Finset.range (k + 1), ((j : ℝ) + 1 / 2) : ℝ) : ℂ) := by
    push_cast; exact Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hprod_c, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re,
    prod_add_half_eq_factorial_div]
  have hfac0 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfac0]

private lemma ae_eq_Ioo_prod_Icc :
    (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)]
    exact measure_empty
  · have hsub : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) \
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ⊆
        ({0, 1} ×ˢ Set.Icc (0 : ℝ) 1) ∪ (Set.Icc (0 : ℝ) 1 ×ˢ {0, 1}) := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
      by_cases hx01 : x ∈ ({0, 1} : Set ℝ)
      · exact Or.inl ⟨hx01, hy⟩
      · refine Or.inr ⟨hx, ?_⟩
        by_contra hy01
        exact hnot ⟨⟨lt_of_le_of_ne hx.1 (fun h ↦ hx01 (Or.inl h.symm)),
          lt_of_le_of_ne hx.2 (fun h ↦ hx01 (Or.inr h))⟩,
          ⟨lt_of_le_of_ne hy.1 (fun h ↦ hy01 (Or.inl h.symm)),
          lt_of_le_of_ne hy.2 (fun h ↦ hy01 (Or.inr h))⟩⟩
    have h01 : volume ({0, 1} : Set ℝ) = 0 :=
      (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff, Measure.volume_eq_prod ℝ ℝ]
    simp [Measure.prod_prod, h01]

private lemma setLIntegral_Ioo_pow_div_sqrt (k : ℕ) :
    ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ k / Real.sqrt x) =
      ENNReal.ofReal (2 / (2 * k + 1 : ℝ)) := by
  have hr : (-1 : ℝ) < (k : ℝ) - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hint_x := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hr
  have hcongr_x : Set.EqOn (fun x : ℝ ↦ x ^ k / Real.sqrt x)
      (fun x : ℝ ↦ x ^ ((k : ℝ) - 1 / 2)) (Set.Ioo 0 1) := fun x hx ↦ by
    dsimp only; rw [Real.sqrt_eq_rpow, Real.rpow_sub hx.1, Real.rpow_natCast]
  have hint_x' := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_x).congr_fun
    hcongr_x.symm measurableSet_Ioo
  have hnn_x : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun x : ℝ ↦ x ^ k / Real.sqrt x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact div_nonneg (pow_nonneg hx.1.le k) (Real.sqrt_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_x' hnn_x,
    setIntegral_congr_fun measurableSet_Ioo hcongr_x,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hr)]
  have h1k : (k : ℝ) - 1 / 2 + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.one_rpow, Real.zero_rpow h1k, sub_zero,
    show (k : ℝ) - 1 / 2 + 1 = (2 * (k : ℝ) + 1) / 2 by ring, div_div_eq_mul_div, one_mul]

private lemma setLIntegral_Ioo_pow_div_sqrt_one_sub (k : ℕ) :
    ∫⁻ y in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (y ^ k / Real.sqrt (1 - y)) =
      ENNReal.ofReal (2 * (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 / ((2 * k + 1).factorial : ℝ)) := by
  have hkre : (0 : ℝ) < ((k : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  have hint_c := (Complex.betaIntegral_convergent hkre (v := (1 / 2 : ℂ)) (by norm_num)).1
  have hint_re : IntegrableOn
      (fun y : ℝ ↦ ((y : ℂ) ^ (((k : ℂ) + 1) - 1) * (1 - (y : ℂ)) ^ ((1 / 2 : ℂ) - 1)).re)
      (Set.Ioc 0 1) volume := Complex.reCLM.integrable_comp hint_c
  have hcongr_y : Set.EqOn
      (fun y : ℝ ↦ ((y : ℂ) ^ (((k : ℂ) + 1) - 1) * (1 - (y : ℂ)) ^ ((1 / 2 : ℂ) - 1)).re)
      (fun y : ℝ ↦ y ^ k / Real.sqrt (1 - y)) (Set.Ioo 0 1) :=
    fun _ hy ↦ beta_integrand_re_eq (Ioo_subset_Ioc_self hy)
  have hint_y := (hint_re.mono_set Ioo_subset_Ioc_self).congr_fun hcongr_y measurableSet_Ioo
  have hnn_y : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      (fun y : ℝ ↦ y ^ k / Real.sqrt (1 - y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact div_nonneg (pow_nonneg hy.1.le k) (Real.sqrt_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_y hnn_y,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow_div_sqrt_one_sub]

end Real

/-- The Rivoal–Zudilin series at `n = 0` equals
`8 * PaperLib.DirichletBeta.catalanConstant`. -/
theorem DirichletBeta.series_rivoalZudilin_zero_eq_eight_mul_catalanConstant :
    (∑' k : ℕ, 4 * ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) /
      ((2 * k + 1 : ℝ) * ((2 * k + 1).factorial : ℝ))) =
      8 * PaperLib.DirichletBeta.catalanConstant := by
  let a : ℕ → ℝ := fun k ↦
    4 * ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) /
      ((2 * k + 1 : ℝ) * ((2 * k + 1).factorial : ℝ))
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by dsimp [a]; positivity
  have htsum_eq : ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal ((Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹) =
      ∑' k : ℕ, ENNReal.ofReal (a k) := by
    rw [← setLIntegral_congr Real.ae_eq_Ioo_prod_Icc]
    let term : ℕ → ℝ × ℝ → ℝ≥0∞ := fun k p ↦
      ENNReal.ofReal (p.1 ^ k / Real.sqrt p.1) * ENNReal.ofReal (p.2 ^ k / Real.sqrt (1 - p.2))
    have hpoint : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹) =
          ∑' k : ℕ, term k p := fun p hp ↦ by
      have hxy : p.1 * p.2 < 1 := by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      have hxy_nn : 0 ≤ p.1 * p.2 := mul_nonneg hp.1.1.le hp.2.1.le
      have hsum_r : HasSum (fun k : ℕ ↦ (Real.sqrt (p.1 * (1 - p.2)))⁻¹ * (p.1 * p.2) ^ k)
          ((Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹) := by
        simpa [mul_inv_rev, mul_comm] using
          (hasSum_geometric_of_lt_one hxy_nn hxy).mul_left (Real.sqrt (p.1 * (1 - p.2)))⁻¹
      rw [← hsum_r.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (pow_nonneg hxy_nn k))
        hsum_r.summable]
      refine tsum_congr fun k ↦ ?_
      dsimp [term]
      rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hp.1.1.le k) (Real.sqrt_nonneg _)),
        Real.sqrt_mul hp.1.1.le]
      congr 1; ring
    rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hpoint,
      Measure.volume_eq_prod ℝ ℝ,
      lintegral_tsum fun k ↦ (by fun_prop : Measurable (term k)).aemeasurable]
    refine tsum_congr fun k ↦ ?_
    rw [setLIntegral_prod _ (by fun_prop : Measurable (term k)).aemeasurable]
    have hsplit : ∀ x : ℝ, (∫⁻ y in Set.Ioo (0 : ℝ) 1, term k (x, y)) =
        ENNReal.ofReal (x ^ k / Real.sqrt x) *
          ∫⁻ y in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (y ^ k / Real.sqrt (1 - y)) := fun x ↦ by
      dsimp [term]
      exact lintegral_const_mul _ (by fun_prop : Measurable fun y : ℝ ↦
        ENNReal.ofReal (y ^ k / Real.sqrt (1 - y)))
    simp_rw [hsplit]
    rw [lintegral_mul_const _ (by fun_prop : Measurable fun x : ℝ ↦
        ENNReal.ofReal (x ^ k / Real.sqrt x)),
      Real.setLIntegral_Ioo_pow_div_sqrt, Real.setLIntegral_Ioo_pow_div_sqrt_one_sub,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [a]
    have h2k : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hfac : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [h2k, hfac]; ring
  rw [Real.setLIntegral_double_catalan_kernel_eq] at htsum_eq
  let b : ℕ → ℝ≥0 := fun k ↦ ⟨a k, ha_nn k⟩
  have hb_ne_top : (∑' k : ℕ, (b k : ℝ≥0∞)) ≠ ⊤ := by
    have hb_eq : (fun k : ℕ ↦ (b k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (a k) :=
      funext fun k ↦ (ENNReal.ofReal_eq_coe_nnreal (ha_nn k)).symm
    rw [hb_eq, ← htsum_eq]
    exact ENNReal.ofReal_ne_top
  have ha_sum : Summable a :=
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hb_ne_top)
  have h_ofReal : ENNReal.ofReal (∑' k : ℕ, a k) =
      ENNReal.ofReal (8 * PaperLib.DirichletBeta.catalanConstant) := by
    rw [ENNReal.ofReal_tsum_of_nonneg ha_nn ha_sum, ← htsum_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg ha_nn)
    (by linarith [PaperLib.DirichletBeta.catalanConstant_pos])).mp h_ofReal

end Integrals

namespace Real

section Helpers

/-- Prime number theorem for the least common multiple of `{1, ..., n}`:
`log (Nat.lcmUpto n) / n → 1`. -/
theorem tendsto_log_lcmUpto_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Nat.lcmUpto n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hpnt := (TauCeti.primeIdealTheorem ℚ).1
  have hdiv : Tendsto (fun x : ℝ ↦ TauCeti.primePsi ℚ Set.univ x / x) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne')).mp hpnt
  have hnat : Tendsto (fun n : ℕ ↦ TauCeti.primePsi ℚ Set.univ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    hdiv.comp tendsto_natCast_atTop_atTop
  refine hnat.congr fun n ↦ ?_
  congr 1
  have hcoeff : ∀ m : ℕ, TauCeti.primeVonMangoldtCoeff ℚ Set.univ m =
      ArithmeticFunction.vonMangoldt m := fun m ↦ by
    by_cases hm : IsPrimePow m
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hm
      obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
      rw [← hv, TauCeti.primeVonMangoldtCoeff_rat_natGenerator_pow Set.univ v hk]
      simp [hv, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    · rw [TauCeti.primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hm,
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm]
  rw [TauCeti.primePsi_natCast_eq_sum_range, ← Chebyshev.psi_eq_log_lcmUpto n,
    Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← Nat.range_succ_eq_Icc_zero]
  exact Finset.sum_congr rfl fun m _ ↦ hcoeff m

/-- Binet's form of Stirling's bound for `log (Real.Gamma x)` with explicit error `2 / x`. -/
theorem abs_log_Gamma_sub_binet_le {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.Gamma x) -
      (x * Real.log x - x - 1 / 2 * Real.log x + 1 / 2 * Real.log (2 * Real.pi))| ≤ 2 / x := by
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (x : ℂ)) (δ := Real.pi / 2)
    Real.pi_div_two_pos (by linarith [Real.pi_pos])
    (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; linarith [Real.pi_pos])
    (Complex.ofReal_ne_zero.mpr hx.ne')
  have hΓ : ‖Complex.Gamma (x : ℂ)‖ = Real.Gamma x := by
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hx).le]
  have hxnorm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  rw [hΓ, hxnorm, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  convert hst using 2; ring

end Helpers

end Real

end PaperLib
