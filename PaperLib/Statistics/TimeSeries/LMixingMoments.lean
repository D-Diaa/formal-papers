module

public import PaperLib.Statistics.TimeSeries.LMixing
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gerencsér's $L^{2m}$ Moment Inequality and Uniform $L$-Mixing Empirical Suprema

This module develops Gerencsér's all-order $L^{2m}$ ($m \ge 1$) weighted partial-sum moment
inequality for zero-mean $L$-mixing processes, its interpolation to arbitrary $L^q$ ($q \ge 1$)
and $O_M(N^{-1/2})$ empirical-average rates, and the unconditional uniform empirical supremum
theorem combining uniform $L$-mixing of a process and its difference quotients with dyadic
chaining.

## Main declarations

- `ProbabilityTheory.eLpNorm_weightedSum_even_le_of_isLMixing`: Gerencsér's $L^{2m}$ ($m \ge 1$)
  moment inequality for weighted partial sums of zero-mean $L$-mixing processes.
- `ProbabilityTheory.eLpNorm_avg_le_of_isLMixing_of_bound`: all-order $L^q$ ($q \ge 1$) empirical
  average bound `‖N⁻¹ ∑ X_n‖_{L^q} ≤ C_q / √N` with explicit dependence on `(q, M_{2m}, Γ_{2m})`.
- `ProbabilityTheory.isOMBounded_avg_of_isLMixing`: zero-mean $L$-mixing implies
  `N⁻¹ ∑ X_n = O_M(N^{-1/2})`.
- `ProbabilityTheory.eLpNorm_avg_le_of_isUniformlyLMixingOn`: uniform-in-parameter all-order
  $L^q$ ($q \ge 1$) bound `C_q / √N` for zero-mean uniformly $L$-mixing processes.
- `ProbabilityTheory.isOMBounded_sup_of_isUniformlyLMixingOn`: full uniform $L$-mixing empirical
  supremum theorem on compact subsets of `EuclideanSpace ℝ (Fin p)` with sample-path continuity.
- `ProbabilityTheory.isOMBounded_avg_ar1Rademacher`,
  `ProbabilityTheory.isUniformlyLMixingOn_rademacherLinear_witness`: concrete nontrivial witnesses
  on `fairCoinProduct` and `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### Section 1: Elementary algebraic power-difference bounds -/

section AlgebraicBounds

private lemma abs_pow_mul_pow_le (x y : ℝ) (i k : ℕ) (hik : i ≤ k) :
    |x| ^ i * |y| ^ (k - i) ≤ |x| ^ k + |y| ^ k := by
  have hx : 0 ≤ |x| := abs_nonneg x
  have hy : 0 ≤ |y| := abs_nonneg y
  have hm : |x| ^ i * |y| ^ (k - i) ≤ (max |x| |y|) ^ k := by
    calc |x| ^ i * |y| ^ (k - i)
        ≤ (max |x| |y|) ^ i * (max |x| |y|) ^ (k - i) :=
          mul_le_mul (pow_le_pow_left₀ hx (le_max_left _ _) _)
            (pow_le_pow_left₀ hy (le_max_right _ _) _) (pow_nonneg hy _) (by positivity)
      _ = (max |x| |y|) ^ (i + (k - i)) := (pow_add _ _ _).symm
      _ = (max |x| |y|) ^ k := by rw [Nat.add_sub_of_le hik]
  refine hm.trans ?_
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h]; linarith [pow_nonneg hx k]
  · rw [max_eq_left h]; linarith [pow_nonneg hy k]

private lemma abs_sub_pow_le (x y : ℝ) (n : ℕ) :
    |x ^ (n + 1) - y ^ (n + 1)| ≤ ((n + 1 : ℕ) : ℝ) * |x - y| * (|x| ^ n + |y| ^ n) := by
  rw [show x ^ (n + 1) - y ^ (n + 1) = (x - y) * ∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i) by
      simpa [mul_comm] using (geom_sum₂_mul x y (n + 1)).symm,
    abs_mul]
  have hsum : |∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)| ≤
      ((n + 1 : ℕ) : ℝ) * (|x| ^ n + |y| ^ n) := by
    calc |∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)|
        ≤ ∑ i ∈ Finset.range (n + 1), |x ^ i * y ^ (n - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (n + 1), (|x| ^ n + |y| ^ n) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [abs_mul, abs_pow, abs_pow]
          exact abs_pow_mul_pow_le x y i n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = ((n + 1 : ℕ) : ℝ) * (|x| ^ n + |y| ^ n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc |x - y| * |∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)|
      ≤ |x - y| * (((n + 1 : ℕ) : ℝ) * (|x| ^ n + |y| ^ n)) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = ((n + 1 : ℕ) : ℝ) * |x - y| * (|x| ^ n + |y| ^ n) := by ring

private lemma abs_add_pow_sub_linear_le (a b : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    |(a + b) ^ (2 * m) - a ^ (2 * m) - (2 * m : ℝ) * a ^ (2 * m - 1) * b| ≤
      (m * (2 * m - 1) : ℝ) * b ^ 2 * (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2)) := by
  have hlin : (a + b) ^ (2 * m) - a ^ (2 * m) - (2 * m : ℝ) * a ^ (2 * m - 1) * b =
      b * ∑ j ∈ Finset.range (2 * m), a ^ (2 * m - 1 - j) * ((a + b) ^ j - a ^ j) := by
    have h1 : (a + b) ^ (2 * m) - a ^ (2 * m) =
        b * ∑ j ∈ Finset.range (2 * m), (a + b) ^ j * a ^ (2 * m - 1 - j) := by
      have hg := geom_sum₂_mul (a + b) a (2 * m)
      rw [add_sub_cancel_left] at hg
      rw [← hg, mul_comm]
    have h2 : (2 * m : ℝ) * a ^ (2 * m - 1) * b =
        b * ∑ j ∈ Finset.range (2 * m), a ^ (2 * m - 1 - j) * a ^ j := by
      have hconst : ∀ j ∈ Finset.range (2 * m), a ^ (2 * m - 1 - j) * a ^ j = a ^ (2 * m - 1) := by
        intro j hj
        rw [← pow_add, Nat.sub_add_cancel (by have := Finset.mem_range.mp hj; omega)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin, abs_mul]
  have hsum : |∑ j ∈ Finset.range (2 * m), a ^ (2 * m - 1 - j) * ((a + b) ^ j - a ^ j)| ≤
      (m * (2 * m - 1) : ℝ) * |b| * (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2)) := by
    have hterm : ∀ j ∈ Finset.range (2 * m),
        |a ^ (2 * m - 1 - j) * ((a + b) ^ j - a ^ j)| ≤
          (j : ℝ) * |b| * (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2)) := by
      intro j hj
      have hjlt : j < 2 * m := Finset.mem_range.mp hj
      rcases j with _ | j
      · simp
      · have hg := geom_sum₂_mul (a + b) a (j + 1)
        rw [add_sub_cancel_left] at hg
        simp only [Nat.add_sub_cancel] at hg
        have hfac : a ^ (2 * m - 1 - (j + 1)) * ((a + b) ^ (j + 1) - a ^ (j + 1)) =
            b * ∑ i ∈ Finset.range (j + 1), (a + b) ^ i * a ^ (2 * m - 2 - i) := by
          rw [← hg, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hilt : i < j + 1 := Finset.mem_range.mp hi
          have hexp : (2 * m - 1 - (j + 1)) + (j - i) = 2 * m - 2 - i := by omega
          calc a ^ (2 * m - 1 - (j + 1)) * ((a + b) ^ i * a ^ (j - i) * b)
              = b * ((a + b) ^ i * (a ^ (2 * m - 1 - (j + 1)) * a ^ (j - i))) := by ring
            _ = b * ((a + b) ^ i * a ^ (2 * m - 2 - i)) := by rw [← pow_add, hexp]
        rw [hfac, abs_mul]
        have hinner : |∑ i ∈ Finset.range (j + 1), (a + b) ^ i * a ^ (2 * m - 2 - i)| ≤
            ((j + 1 : ℕ) : ℝ) * (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2)) := by
          calc |∑ i ∈ Finset.range (j + 1), (a + b) ^ i * a ^ (2 * m - 2 - i)|
              ≤ ∑ i ∈ Finset.range (j + 1), |(a + b) ^ i * a ^ (2 * m - 2 - i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ Finset.range (j + 1), (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2)) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                rw [abs_mul, abs_pow, abs_pow, add_comm (|a| ^ (2 * m - 2))]
                exact abs_pow_mul_pow_le (a + b) a i (2 * m - 2)
                  (by have := Finset.mem_range.mp hi; omega)
            _ = ((j + 1 : ℕ) : ℝ) * (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc |b| * |∑ i ∈ Finset.range (j + 1), (a + b) ^ i * a ^ (2 * m - 2 - i)|
            ≤ |b| * (((j + 1 : ℕ) : ℝ) * (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2))) :=
              mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
          _ = ((j + 1 : ℕ) : ℝ) * |b| * (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2)) := by ring
    have htri : ∑ j ∈ Finset.range (2 * m), (j : ℝ) = (m * (2 * m - 1) : ℝ) := by
      have hnat : ∑ j ∈ Finset.range (2 * m), j = m * (2 * m - 1) := by
        have h := Finset.sum_range_id_mul_two (2 * m)
        have : (2 * m) * (2 * m - 1) = (m * (2 * m - 1)) * 2 := by ring
        omega
      have hcast : (∑ j ∈ Finset.range (2 * m), (j : ℝ)) = ((m * (2 * m - 1) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hnat]
      rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    calc |∑ j ∈ Finset.range (2 * m), a ^ (2 * m - 1 - j) * ((a + b) ^ j - a ^ j)|
        ≤ ∑ j ∈ Finset.range (2 * m), |a ^ (2 * m - 1 - j) * ((a + b) ^ j - a ^ j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (2 * m),
            (j : ℝ) * |b| * (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2)) :=
          Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range (2 * m), (j : ℝ)) *
            (|b| * (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2))) := by
          simp_rw [mul_assoc, ← Finset.sum_mul]
      _ = (m * (2 * m - 1) : ℝ) * |b| * (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2)) := by
          rw [htri]; ring
  calc |b| * |∑ j ∈ Finset.range (2 * m), a ^ (2 * m - 1 - j) * ((a + b) ^ j - a ^ j)|
      ≤ |b| * ((m * (2 * m - 1) : ℝ) * |b| * (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2))) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = (m * (2 * m - 1) : ℝ) * b ^ 2 * (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2)) := by
        rw [show |b| * ((m * (2 * m - 1) : ℝ) * |b| *
            (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2))) =
            (m * (2 * m - 1) : ℝ) * (|b| * |b|) *
            (|a| ^ (2 * m - 2) + |a + b| ^ (2 * m - 2)) by ring,
          ← sq, sq_abs]

end AlgebraicBounds

/-! ### Section 2: Three-factor Hölder estimate and $L^{2m}$ moment inequality -/

section EvenMomentInequality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ 𝒢 : ℤ → MeasurableSpace Ω}

private lemma lintegral_enorm_mul_mul_pow_le {u v w : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ) :
    ∫⁻ ω, ‖u ω‖ₑ * ‖v ω‖ₑ * ‖w ω‖ₑ ^ (2 * m - 2) ∂μ ≤
      eLpNorm u (2 * m : ℕ) μ * eLpNorm v (2 * m : ℕ) μ *
        eLpNorm w (2 * m : ℕ) μ ^ (2 * m - 2) := by
  have h2m_ne : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 2 * m ≠ 0 by omega)
  have h2m_nt : ((2 * m : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (2 * m)
  have hLp : ∀ {g : Ω → ℝ}, AEStronglyMeasurable g μ →
      eLpNorm g (2 * m : ℕ) μ = (∫⁻ ω, ‖g ω‖ₑ ^ (2 * m : ℝ) ∂μ) ^ (1 / (2 * m : ℝ)) := by
    intro g hg
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2m_ne h2m_nt hg]
    simp [ENNReal.toReal_natCast]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.sub_self, pow_zero, mul_one]
    have hconj : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hu.eNorm hv.eNorm
    rw [hLp hu, hLp hv]
    simpa only [Pi.mul_apply, one_div, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one] using h1
  · have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
    have hpos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr hm_gt1
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hconj1 : Real.HolderConjugate (m : ℝ) ((m : ℝ) / ((m : ℝ) - 1)) :=
      Real.holderConjugate_iff.mpr ⟨hm_gt1, by field_simp [hm0, hpos.ne']; ring⟩
    have hconj2 : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj1
      (hu.eNorm.mul hv.eNorm) (hw.eNorm.pow_const (2 * m - 2))
    have h2 : (∫⁻ ω, (‖u ω‖ₑ * ‖v ω‖ₑ) ^ (m : ℝ) ∂μ) ^ (1 / (m : ℝ)) ≤
        eLpNorm u (2 * m : ℕ) μ * eLpNorm v (2 * m : ℕ) μ := by
      have hmul_eq : (fun ω ↦ (‖u ω‖ₑ * ‖v ω‖ₑ) ^ (m : ℝ)) =
          fun ω ↦ ‖u ω‖ₑ ^ (m : ℝ) * ‖v ω‖ₑ ^ (m : ℝ) := by
        ext ω; exact ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg m)
      rw [hmul_eq]
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj2
        (hu.eNorm.pow_const (m : ℝ)) (hv.eNorm.pow_const (m : ℝ))
      have hrpow_u : (fun ω ↦ (‖u ω‖ₑ ^ (m : ℝ)) ^ (2 : ℝ)) =
          fun ω ↦ ‖u ω‖ₑ ^ (2 * m : ℝ) := by
        ext ω; rw [← ENNReal.rpow_mul, mul_comm]
      have hrpow_v : (fun ω ↦ (‖v ω‖ₑ ^ (m : ℝ)) ^ (2 : ℝ)) =
          fun ω ↦ ‖v ω‖ₑ ^ (2 * m : ℝ) := by
        ext ω; rw [← ENNReal.rpow_mul, mul_comm]
      rw [hrpow_u, hrpow_v] at hcs
      calc (∫⁻ ω, ‖u ω‖ₑ ^ (m : ℝ) * ‖v ω‖ₑ ^ (m : ℝ) ∂μ) ^ (1 / (m : ℝ))
          ≤ ((∫⁻ ω, ‖u ω‖ₑ ^ (2 * m : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
              (∫⁻ ω, ‖v ω‖ₑ ^ (2 * m : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (1 / (m : ℝ)) :=
            ENNReal.rpow_le_rpow hcs (by positivity)
        _ = (∫⁻ ω, ‖u ω‖ₑ ^ (2 * m : ℝ) ∂μ) ^ ((1 / 2 : ℝ) * (1 / (m : ℝ))) *
              (∫⁻ ω, ‖v ω‖ₑ ^ (2 * m : ℝ) ∂μ) ^ ((1 / 2 : ℝ) * (1 / (m : ℝ))) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul]
        _ = eLpNorm u (2 * m : ℕ) μ * eLpNorm v (2 * m : ℕ) μ := by
            rw [hLp hu, hLp hv, show (1 / 2 : ℝ) * (1 / (m : ℝ)) = 1 / (2 * m : ℝ) by ring]
    have h3 : (∫⁻ ω, (‖w ω‖ₑ ^ (2 * m - 2)) ^ ((m : ℝ) / ((m : ℝ) - 1)) ∂μ) ^
        (1 / ((m : ℝ) / ((m : ℝ) - 1))) = eLpNorm w (2 * m : ℕ) μ ^ (2 * m - 2) := by
      have hexp1 : ((2 * m - 2 : ℕ) : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) = (2 * m : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hpos.ne']
      have hexp2 : 1 / ((m : ℝ) / ((m : ℝ) - 1)) = (1 / (2 * m : ℝ)) * ((2 * m - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hpos.ne', hm0]
      have hrpow_w : (fun ω ↦ (‖w ω‖ₑ ^ (2 * m - 2)) ^ ((m : ℝ) / ((m : ℝ) - 1))) =
          fun ω ↦ ‖w ω‖ₑ ^ (2 * m : ℝ) := by
        ext ω; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hexp1]
      rw [hrpow_w, hexp2, ENNReal.rpow_mul, ENNReal.rpow_natCast, hLp hw]
    exact h1.trans (by rw [h3]; simpa only [Pi.mul_apply] using
      mul_le_mul_of_nonneg_right h2 zero_le)

private lemma integral_abs_mul_mul_pow_le {u v w : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hu : MemLp u (2 * m : ℕ) μ) (hv : MemLp v (2 * m : ℕ) μ) (hw : MemLp w (2 * m : ℕ) μ) :
    Integrable (fun ω ↦ |u ω| * |v ω| * |w ω| ^ (2 * m - 2)) μ ∧
      ∫ ω, |u ω| * |v ω| * |w ω| ^ (2 * m - 2) ∂μ ≤
        (eLpNorm u (2 * m : ℕ) μ).toReal * (eLpNorm v (2 * m : ℕ) μ).toReal *
          (eLpNorm w (2 * m : ℕ) μ).toReal ^ (2 * m - 2) := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ |u ω| * |v ω| * |w ω| ^ (2 * m - 2)) μ :=
    ((hu.aestronglyMeasurable.norm.mul hv.aestronglyMeasurable.norm).mul
      (hw.aestronglyMeasurable.norm.pow (2 * m - 2)))
  have hlin : ∫⁻ ω, ‖|u ω| * |v ω| * |w ω| ^ (2 * m - 2)‖ₑ ∂μ ≤
      eLpNorm u (2 * m : ℕ) μ * eLpNorm v (2 * m : ℕ) μ *
        eLpNorm w (2 * m : ℕ) μ ^ (2 * m - 2) := by
    have heq : (fun ω ↦ ‖|u ω| * |v ω| * |w ω| ^ (2 * m - 2)‖ₑ) =
        fun ω ↦ ‖u ω‖ₑ * ‖v ω‖ₑ * ‖w ω‖ₑ ^ (2 * m - 2) := by
      ext ω
      simp [Real.eNorm_eq_ofReal_abs, abs_abs]
    rw [heq]
    exact lintegral_enorm_mul_mul_pow_le hm hu.aestronglyMeasurable hv.aestronglyMeasurable
      hw.aestronglyMeasurable
  have hrhs_ne : eLpNorm u (2 * m : ℕ) μ * eLpNorm v (2 * m : ℕ) μ *
      eLpNorm w (2 * m : ℕ) μ ^ (2 * m - 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hu.eLpNorm_ne_top hv.eLpNorm_ne_top)
      (ENNReal.pow_ne_top hw.eLpNorm_ne_top)
  have hint : Integrable (fun ω ↦ |u ω| * |v ω| * |w ω| ^ (2 * m - 2)) μ :=
    ⟨hmeas, hlin.trans_lt hrhs_ne.lt_top⟩
  refine ⟨hint, ?_⟩
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ |u ω| * |v ω| * |w ω| ^ (2 * m - 2) :=
    Eventually.of_forall fun ω ↦ by positivity
  rw [show ∫ ω, |u ω| * |v ω| * |w ω| ^ (2 * m - 2) ∂μ =
      (∫⁻ ω, ‖|u ω| * |v ω| * |w ω| ^ (2 * m - 2)‖ₑ ∂μ).toReal by
    rw [← integral_norm_eq_lintegral_eNorm hmeas]
    exact integral_congr_ae (hnn.mono fun ω hω ↦ (Real.norm_of_nonneg hω).symm)]
  exact (ENNReal.toReal_mono hrhs_ne hlin).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow])

private lemma eLpNorm_le_lMixingCoeff_zero_of_zero_mean [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} (hX : IsLMixing μ ℱ 𝒢 X) (hzero : ∀ k, ∫ ω, X k ω ∂μ = 0)
    (q : ℝ≥0) (n : ℤ) :
    eLpNorm (X n) q μ ≤ lMixingCoeff μ 𝒢 X q 0 := by
  have hce : μ[X n | 𝒢 n] =ᵐ[μ] 0 := by
    have hFn : ℱ n ≤ ‹MeasurableSpace Ω› := hX.1.1 n
    have hGn : 𝒢 n ≤ ‹MeasurableSpace Ω› := hX.1.2.1 n
    have hXn_sm : StronglyMeasurable[ℱ n] (X n) := hX.2.1 n
    have h1 := condExp_indep_eq hFn hGn hXn_sm (hX.1.2.2.2.2 n)
    exact h1.trans (Eventually.of_forall fun _ ↦ by simp [hzero n])
  have hsub : (fun ω ↦ X n ω - (μ[X n | 𝒢 (n - (0 : ℕ))]) ω) =ᵐ[μ] X n := by
    simp only [Nat.cast_zero, sub_zero]
    filter_upwards [hce] with ω hω
    simp [hω]
  rw [← eLpNorm_congr_ae hsub]
  exact eLpNorm_sub_condExp_le_lMixingCoeff μ 𝒢 X q 0 n

private lemma integrable_weightedSum_pow {X : ℤ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmemX : ∀ k : ℤ, MemLp (X k) (2 * m : ℕ) μ) (f : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ (∑ n ∈ Finset.range k, f n * X n ω) ^ (2 * m)) μ := by
  have hmemS : MemLp (fun ω ↦ ∑ n ∈ Finset.range k, f n * X n ω) (2 * m : ℕ) μ :=
    memLp_finsetSum _ fun n _ ↦ (hmemX n).const_mul (f n)
  have h := (integral_abs_mul_mul_pow_le hm hmemS hmemS hmemS).1
  refine h.mono' (hmemS.aestronglyMeasurable.pow (2 * m)) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have : |∑ n ∈ Finset.range k, f n * X n ω| ^ (2 * m) =
      |∑ n ∈ Finset.range k, f n * X n ω| * |∑ n ∈ Finset.range k, f n * X n ω| *
        |∑ n ∈ Finset.range k, f n * X n ω| ^ (2 * m - 2) := by
    rw [← pow_two, ← pow_add, Nat.add_sub_of_le (by omega)]
  exact this.le

private lemma integrable_weightedSum_cross {X : ℤ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmemX : ∀ k : ℤ, MemLp (X k) (2 * m : ℕ) μ) (f : ℕ → ℝ) (k : ℕ) (n : ℤ) :
    Integrable (fun ω ↦ (∑ i ∈ Finset.range k, f i * X i ω) ^ (2 * m - 1) * X n ω) μ := by
  have hmemS : MemLp (fun ω ↦ ∑ i ∈ Finset.range k, f i * X i ω) (2 * m : ℕ) μ :=
    memLp_finsetSum _ fun i _ ↦ (hmemX i).const_mul (f i)
  have h := (integral_abs_mul_mul_pow_le hm hmemS (hmemX n) hmemS).1
  refine h.mono' ((hmemS.aestronglyMeasurable.pow _).mul (hmemX n).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have : |∑ i ∈ Finset.range k, f i * X i ω| ^ (2 * m - 1) * |X n ω| =
      |∑ i ∈ Finset.range k, f i * X i ω| * |X n ω| *
        |∑ i ∈ Finset.range k, f i * X i ω| ^ (2 * m - 2) := by
    have hexp : 2 * m - 1 = 1 + (2 * m - 2) := by omega
    rw [hexp, pow_add, pow_one]; ring
  exact this.le

private lemma weightedSum_cross_term_le [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hX : IsLMixing μ ℱ 𝒢 X) (hzero : ∀ k : ℤ, ∫ ω, X k ω ∂μ = 0)
    {m : ℕ} (hm : 1 ≤ m) {M : ℝ≥0}
    (hM : ∀ k : ℤ, eLpNorm (X k) (2 * m : ℕ) μ ≤ M)
    (f : ℕ → ℝ) {N : ℕ} {K : ℝ}
    (hS_le_K : ∀ k ≤ N,
      (eLpNorm (fun ω ↦ ∑ i ∈ Finset.range k, f i * X i ω) (2 * m : ℕ) μ).toReal ≤ K)
    {j n : ℕ} (hjn : j < n) (hnN : n < N) :
    let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, f i * X i ω
    |∫ ω, (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * X n ω ∂μ| ≤
      2 * (2 * m - 1 : ℝ) * |f j| * (M : ℝ) *
        (lMixingCoeff μ 𝒢 X (2 * m : ℕ) (n - j)).toReal * K ^ (2 * m - 2) := by
  intro S
  have hq1 : (1 : ℝ≥0) ≤ (2 * m : ℕ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hΓ_ne : (∑' τ : ℕ, lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ) ≠ ⊤ := (hX.2.2.2 (2 * m : ℕ) hq1).ne
  have hmemX : ∀ k : ℤ, MemLp (X k) (2 * m : ℕ) μ := fun k ↦
    (hM k).trans_lt ENNReal.coe_lt_top
  have hmemS : ∀ k : ℕ, MemLp (S k) (2 * m : ℕ) μ := fun k ↦
    memLp_finsetSum _ fun i _ ↦ (hmemX i).const_mul (f i)
  have hX_le_M : (eLpNorm (X j) (2 * m : ℕ) μ).toReal ≤ (M : ℝ) :=
    (ENNReal.toReal_mono ENNReal.coe_ne_top (hM j)).trans_eq (ENNReal.coe_toReal M)
  let g : Ω → ℝ := μ[X n | 𝒢 j]
  have hmem_g : MemLp g (2 * m : ℕ) μ := (hmemX n).condExp (by exact_mod_cast hq1)
  have hSm_F : StronglyMeasurable[ℱ j]
      (fun ω ↦ S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) := by
    have hS_F : ∀ k ≤ j + 1, StronglyMeasurable[ℱ j] (S k) := fun k hk ↦
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        stronglyMeasurable_const.mul ((hX.2.1 i).mono
          (hX.1.2.2.1 (by have := Finset.mem_range.mp hi; omega)))
    exact ((hS_F (j + 1) le_rfl).pow _).sub ((hS_F j (by omega)).pow _)
  have hind : IndepFun (fun ω ↦ S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) g μ :=
    indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (hX.1.2.2.2.2 j)
        stronglyMeasurable_condExp.measurable.comap_le)
      hSm_F.measurable.comap_le
  have hmem_diff : MemLp (fun ω ↦ X n ω - g ω) (2 * m : ℕ) μ := (hmemX n).sub hmem_g
  have hint_g : Integrable (fun ω ↦
      (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * g ω) μ := by
    have h1 := (integral_abs_mul_mul_pow_le hm (hmemS (j + 1)) hmem_g (hmemS (j + 1))).1
    have h2 := (integral_abs_mul_mul_pow_le hm (hmemS j) hmem_g (hmemS j)).1
    refine (h1.add h2).mono' ((hSm_F.mono (hX.1.1 j)).aestronglyMeasurable.mul
      hmem_g.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    have htri : |(S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * g ω| ≤
        |S (j + 1) ω| ^ (2 * m - 1) * |g ω| + |S j ω| ^ (2 * m - 1) * |g ω| := by
      rw [abs_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simpa [abs_pow] using abs_sub (S (j + 1) ω ^ (2 * m - 1)) (S j ω ^ (2 * m - 1))
    refine (Real.norm_eq_abs _ ▸ htri).trans_eq ?_
    have hexp : 2 * m - 1 = 1 + (2 * m - 2) := by omega
    simp only [Pi.add_apply, hexp, pow_add, pow_one]; ring
  have hint_sub : Integrable (fun ω ↦
      (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * (X n ω - g ω)) μ := by
    have h1 := (integrable_weightedSum_cross hm hmemX f (j + 1) n).sub
      (integrable_weightedSum_cross hm hmemX f j n)
    have hsub_eq : (fun ω ↦ (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * (X n ω - g ω)) =
        fun ω ↦ (S (j + 1) ω ^ (2 * m - 1) * X n ω - S j ω ^ (2 * m - 1) * X n ω) -
          (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * g ω := by ext ω; ring
    rw [hsub_eq]; exact h1.sub hint_g
  have hint_g_zero : ∫ ω, (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * g ω ∂μ = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral (hSm_F.mono (hX.1.1 j)).aestronglyMeasurable
      hmem_g.aestronglyMeasurable, integral_condExp (hX.1.2.1 j), hzero n, mul_zero]
  rw [show (∫ ω, (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * X n ω ∂μ) =
      ∫ ω, (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * (X n ω - g ω) ∂μ by
    rw [show (fun ω ↦ (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * X n ω) =
        fun ω ↦ (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * (X n ω - g ω) +
          (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * g ω by ext ω; ring,
      integral_add hint_sub hint_g, hint_g_zero, add_zero]]
  have hH1 := integral_abs_mul_mul_pow_le hm (hmemX j) hmem_diff (hmemS (j + 1))
  have hH2 := integral_abs_mul_mul_pow_le hm (hmemX j) hmem_diff (hmemS j)
  have hpt : ∀ ω, |(S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * (X n ω - g ω)| ≤
      ((2 * m - 1 : ℝ) * |f j|) *
        (|X j ω| * |X n ω - g ω| * |S (j + 1) ω| ^ (2 * m - 2) +
         |X j ω| * |X n ω - g ω| * |S j ω| ^ (2 * m - 2)) := by
    intro ω
    rw [abs_mul]
    have hdiff_pow := abs_sub_pow_le (S (j + 1) ω) (S j ω) (2 * m - 2)
    have hsucc : 2 * m - 2 + 1 = 2 * m - 1 := by omega
    rw [hsucc, show S (j + 1) ω - S j ω = f j * X j ω by
      simp [S, Finset.sum_range_succ], abs_mul] at hdiff_pow
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = (2 * m - 1 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast] at hdiff_pow
    calc |S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)| * |X n ω - g ω|
        ≤ ((2 * m - 1 : ℝ) * (|f j| * |X j ω|) *
            (|S (j + 1) ω| ^ (2 * m - 2) + |S j ω| ^ (2 * m - 2))) * |X n ω - g ω| :=
          mul_le_mul_of_nonneg_right hdiff_pow (abs_nonneg _)
      _ = ((2 * m - 1 : ℝ) * |f j|) *
          (|X j ω| * |X n ω - g ω| * |S (j + 1) ω| ^ (2 * m - 2) +
           |X j ω| * |X n ω - g ω| * |S j ω| ^ (2 * m - 2)) := by ring
  have hgam : (eLpNorm (fun ω ↦ X n ω - g ω) (2 * m : ℕ) μ).toReal ≤
      (lMixingCoeff μ 𝒢 X (2 * m : ℕ) (n - j)).toReal := by
    have h1 := eLpNorm_sub_condExp_le_lMixingCoeff μ 𝒢 X (2 * m : ℕ) (n - j) n
    rw [show (n : ℤ) - ((n - j : ℕ) : ℤ) = (j : ℤ) by omega] at h1
    have hle_top :=
      (le_tsum (fun t ↦ lMixingCoeff μ 𝒢 X (2 * m : ℕ) t) (n - j)).trans_lt hΓ_ne.lt_top
    exact ENNReal.toReal_mono hle_top.ne (by exact_mod_cast h1)
  have h2m1_nn : (0 : ℝ) ≤ 2 * m - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  calc |∫ ω, (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * (X n ω - g ω) ∂μ|
      ≤ ∫ ω, |(S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * (X n ω - g ω)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, ((2 * m - 1 : ℝ) * |f j|) *
          (|X j ω| * |X n ω - g ω| * |S (j + 1) ω| ^ (2 * m - 2) +
           |X j ω| * |X n ω - g ω| * |S j ω| ^ (2 * m - 2)) ∂μ :=
        integral_mono hint_sub.abs ((hH1.1.add hH2.1).const_mul _) hpt
    _ = ((2 * m - 1 : ℝ) * |f j|) *
          ((∫ ω, |X j ω| * |X n ω - g ω| * |S (j + 1) ω| ^ (2 * m - 2) ∂μ) +
           (∫ ω, |X j ω| * |X n ω - g ω| * |S j ω| ^ (2 * m - 2) ∂μ)) := by
        rw [integral_const_mul, integral_add hH1.1 hH2.1]
    _ ≤ ((2 * m - 1 : ℝ) * |f j|) *
          ((M : ℝ) * (lMixingCoeff μ 𝒢 X (2 * m : ℕ) (n - j)).toReal * K ^ (2 * m - 2) +
           (M : ℝ) * (lMixingCoeff μ 𝒢 X (2 * m : ℕ) (n - j)).toReal * K ^ (2 * m - 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg h2m1_nn (abs_nonneg _))
        · exact hH1.2.trans (mul_le_mul (mul_le_mul hX_le_M hgam ENNReal.toReal_nonneg
              M.coe_nonneg)
            (pow_le_pow_left₀ ENNReal.toReal_nonneg (hS_le_K (j + 1) (by omega)) _)
            (pow_nonneg ENNReal.toReal_nonneg _)
            (mul_nonneg M.coe_nonneg ENNReal.toReal_nonneg))
        · exact hH2.2.trans (mul_le_mul (mul_le_mul hX_le_M hgam ENNReal.toReal_nonneg
              M.coe_nonneg)
            (pow_le_pow_left₀ ENNReal.toReal_nonneg (hS_le_K j (by omega)) _)
            (pow_nonneg ENNReal.toReal_nonneg _)
            (mul_nonneg M.coe_nonneg ENNReal.toReal_nonneg))
    _ = 2 * (2 * m - 1 : ℝ) * |f j| * (M : ℝ) *
          (lMixingCoeff μ 𝒢 X (2 * m : ℕ) (n - j)).toReal * K ^ (2 * m - 2) := by ring

private lemma weightedSum_quad_sum_le [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hX : IsLMixing μ ℱ 𝒢 X) (hzero : ∀ k : ℤ, ∫ ω, X k ω ∂μ = 0)
    {m : ℕ} (hm : 1 ≤ m) {M : ℝ≥0}
    (hM : ∀ k : ℤ, eLpNorm (X k) (2 * m : ℕ) μ ≤ M)
    (f : ℕ → ℝ) {N k : ℕ} (hkN : k ≤ N) {K : ℝ} (hK_nn : 0 ≤ K)
    (hS_le_K : ∀ j ≤ N,
      (eLpNorm (fun ω ↦ ∑ i ∈ Finset.range j, f i * X i ω) (2 * m : ℕ) μ).toReal ≤ K) :
    let S : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.range j, f i * X i ω
    ∑ n ∈ Finset.range k, ∫ ω, (S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m) -
        (2 * m : ℝ) * S n ω ^ (2 * m - 1) * (f n * X n ω)) ∂μ ≤
      2 * (m * (2 * m - 1) : ℝ) * (∑ n ∈ Finset.range N, f n ^ 2) * (M : ℝ) *
        (lMixingCoeff μ 𝒢 X (2 * m : ℕ) 0).toReal * K ^ (2 * m - 2) := by
  intro S
  have hq1 : (1 : ℝ≥0) ≤ (2 * m : ℕ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hΓ_ne : (∑' τ : ℕ, lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ) ≠ ⊤ := (hX.2.2.2 (2 * m : ℕ) hq1).ne
  have hmemX : ∀ j : ℤ, MemLp (X j) (2 * m : ℕ) μ := fun j ↦
    (hM j).trans_lt ENNReal.coe_lt_top
  have hmemS : ∀ j : ℕ, MemLp (S j) (2 * m : ℕ) μ := fun j ↦
    memLp_finsetSum _ fun i _ ↦ (hmemX i).const_mul (f i)
  have hX_le_M : ∀ j : ℤ, (eLpNorm (X j) (2 * m : ℕ) μ).toReal ≤ (M : ℝ) := fun j ↦
    (ENNReal.toReal_mono ENNReal.coe_ne_top (hM j)).trans_eq (ENNReal.coe_toReal M)
  have hX_le_γ0 : ∀ j : ℤ,
      (eLpNorm (X j) (2 * m : ℕ) μ).toReal ≤ (lMixingCoeff μ 𝒢 X (2 * m : ℕ) 0).toReal :=
    fun j ↦ ENNReal.toReal_mono
      ((le_tsum (fun t ↦ lMixingCoeff μ 𝒢 X (2 * m : ℕ) t) 0).trans_lt hΓ_ne.lt_top).ne
      (by exact_mod_cast eLpNorm_le_lMixingCoeff_zero_of_zero_mean hX hzero (2 * m : ℕ) j)
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2m1_nn : (0 : ℝ) ≤ m * (2 * m - 1) := by nlinarith
  have hterm_le : ∀ n ∈ Finset.range k,
      ∫ ω, (S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m) -
          (2 * m : ℝ) * S n ω ^ (2 * m - 1) * (f n * X n ω)) ∂μ ≤
        2 * (m * (2 * m - 1) : ℝ) * f n ^ 2 * (M : ℝ) *
          (lMixingCoeff μ 𝒢 X (2 * m : ℕ) 0).toReal * K ^ (2 * m - 2) := by
    intro n hn
    have hnk : n < k := Finset.mem_range.mp hn
    have hH1 := integral_abs_mul_mul_pow_le hm (hmemX n) (hmemX n) (hmemS n)
    have hH2 := integral_abs_mul_mul_pow_le hm (hmemX n) (hmemX n) (hmemS (n + 1))
    have hint_lin :
        Integrable (fun ω ↦ (2 * m : ℝ) * S n ω ^ (2 * m - 1) * (f n * X n ω)) μ := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (integrable_weightedSum_cross hm hmemX f n n).const_mul ((2 * m : ℝ) * f n)
    have hint_rem : Integrable (fun ω ↦ S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m) -
        (2 * m : ℝ) * S n ω ^ (2 * m - 1) * (f n * X n ω)) μ :=
      ((integrable_weightedSum_pow hm hmemX f (n + 1)).sub
        (integrable_weightedSum_pow hm hmemX f n)).sub hint_lin
    have hpt : ∀ ω, S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m) -
          (2 * m : ℝ) * S n ω ^ (2 * m - 1) * (f n * X n ω) ≤
        ((m * (2 * m - 1) : ℝ) * f n ^ 2) *
          (|X n ω| * |X n ω| * |S n ω| ^ (2 * m - 2) +
           |X n ω| * |X n ω| * |S (n + 1) ω| ^ (2 * m - 2)) := by
      intro ω
      have hSn1 : S (n + 1) ω = S n ω + f n * X n ω := by simp [S, Finset.sum_range_succ]
      have hab := (le_abs_self _).trans (abs_add_pow_sub_linear_le (S n ω) (f n * X n ω) hm)
      rw [← hSn1] at hab
      refine hab.trans_eq ?_
      rw [mul_pow, show X n ω ^ 2 = |X n ω| * |X n ω| by rw [← sq, sq_abs]]; ring
    calc ∫ ω, (S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m) -
            (2 * m : ℝ) * S n ω ^ (2 * m - 1) * (f n * X n ω)) ∂μ
        ≤ ∫ ω, ((m * (2 * m - 1) : ℝ) * f n ^ 2) *
            (|X n ω| * |X n ω| * |S n ω| ^ (2 * m - 2) +
             |X n ω| * |X n ω| * |S (n + 1) ω| ^ (2 * m - 2)) ∂μ :=
          integral_mono hint_rem ((hH1.1.add hH2.1).const_mul _) hpt
      _ = ((m * (2 * m - 1) : ℝ) * f n ^ 2) *
            ((∫ ω, |X n ω| * |X n ω| * |S n ω| ^ (2 * m - 2) ∂μ) +
             (∫ ω, |X n ω| * |X n ω| * |S (n + 1) ω| ^ (2 * m - 2) ∂μ)) := by
          rw [integral_const_mul, integral_add hH1.1 hH2.1]
      _ ≤ ((m * (2 * m - 1) : ℝ) * f n ^ 2) *
            ((M : ℝ) * (lMixingCoeff μ 𝒢 X (2 * m : ℕ) 0).toReal * K ^ (2 * m - 2) +
             (M : ℝ) * (lMixingCoeff μ 𝒢 X (2 * m : ℕ) 0).toReal * K ^ (2 * m - 2)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
            (mul_nonneg hm2m1_nn (sq_nonneg _))
          · exact hH1.2.trans (mul_le_mul (mul_le_mul (hX_le_M n) (hX_le_γ0 n)
                ENNReal.toReal_nonneg M.coe_nonneg)
              (pow_le_pow_left₀ ENNReal.toReal_nonneg (hS_le_K n (by omega)) _)
              (pow_nonneg ENNReal.toReal_nonneg _)
              (mul_nonneg M.coe_nonneg ENNReal.toReal_nonneg))
          · exact hH2.2.trans (mul_le_mul (mul_le_mul (hX_le_M n) (hX_le_γ0 n)
                ENNReal.toReal_nonneg M.coe_nonneg)
              (pow_le_pow_left₀ ENNReal.toReal_nonneg (hS_le_K (n + 1) (by omega)) _)
              (pow_nonneg ENNReal.toReal_nonneg _)
              (mul_nonneg M.coe_nonneg ENNReal.toReal_nonneg))
      _ = 2 * (m * (2 * m - 1) : ℝ) * f n ^ 2 * (M : ℝ) *
            (lMixingCoeff μ 𝒢 X (2 * m : ℕ) 0).toReal * K ^ (2 * m - 2) := by ring
  calc ∑ n ∈ Finset.range k, ∫ ω, (S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m) -
          (2 * m : ℝ) * S n ω ^ (2 * m - 1) * (f n * X n ω)) ∂μ
      ≤ ∑ n ∈ Finset.range k,
          2 * (m * (2 * m - 1) : ℝ) * f n ^ 2 * (M : ℝ) *
            (lMixingCoeff μ 𝒢 X (2 * m : ℕ) 0).toReal * K ^ (2 * m - 2) :=
        Finset.sum_le_sum hterm_le
    _ ≤ ∑ n ∈ Finset.range N,
          2 * (m * (2 * m - 1) : ℝ) * f n ^ 2 * (M : ℝ) *
            (lMixingCoeff μ 𝒢 X (2 * m : ℕ) 0).toReal * K ^ (2 * m - 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
          fun _ _ _ ↦ by positivity
    _ = 2 * (m * (2 * m - 1) : ℝ) * (∑ n ∈ Finset.range N, f n ^ 2) * (M : ℝ) *
          (lMixingCoeff μ 𝒢 X (2 * m : ℕ) 0).toReal * K ^ (2 * m - 2) := by
        simp only [Finset.mul_sum, Finset.sum_mul]

private lemma sum_weighted_lag_le {γ : ℕ → ℝ} (hγ_summ : Summable γ) (hγ_nn : ∀ τ, 0 ≤ γ τ)
    (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ j ∈ Finset.range n, (f n ^ 2 + f j ^ 2) * γ (n - j)) ≤
      2 * (∑ n ∈ Finset.range N, f n ^ 2) * ((∑' τ : ℕ, γ τ) - γ 0) := by
  let F2 : ℝ := ∑ n ∈ Finset.range N, f n ^ 2
  let Γpos : ℝ := ∑' τ : ℕ, γ (τ + 1)
  have hΓpos_eq : Γpos = (∑' τ : ℕ, γ τ) - γ 0 := by linarith [hγ_summ.tsum_eq_zero_add]
  have hsum_tail : ∀ s : Finset ℕ, (∀ x ∈ s, 1 ≤ x) → ∑ x ∈ s, γ x ≤ Γpos := fun s hs ↦ by
    have himg : ∑ x ∈ s, γ x = ∑ y ∈ s.image (· - 1), γ (y + 1) := by
      symm
      refine Finset.sum_bij (fun y _ ↦ y + 1) (fun y hy ↦ ?_) (fun a _ b _ hab ↦ by omega)
        (fun x hx ↦ ⟨x - 1, Finset.mem_image_of_mem _ hx, Nat.sub_add_cancel (hs x hx)⟩)
        (fun _ _ ↦ rfl)
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rwa [Nat.sub_add_cancel (hs x hx)]
    rw [himg]
    exact ((summable_nat_add_iff 1).mpr hγ_summ).sum_le_tsum _ fun _ _ ↦ hγ_nn _
  have hsum1 : ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range n, f n ^ 2 * γ (n - j) ≤ F2 * Γpos := by
    calc ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range n, f n ^ 2 * γ (n - j)
        = ∑ n ∈ Finset.range N, f n ^ 2 * ∑ j ∈ Finset.range n, γ (n - j) :=
          Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum ..).symm
      _ ≤ ∑ n ∈ Finset.range N, f n ^ 2 * Γpos := by
          refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hinj : Set.InjOn (fun j ↦ n - j) (Finset.range n) := fun a ha b hb hab ↦ by
            have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb
            dsimp only at hab; omega
          rw [← Finset.sum_image (f := γ) hinj]
          refine hsum_tail _ fun x hx ↦ ?_
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          have := Finset.mem_range.mp hj; omega
      _ = F2 * Γpos := (Finset.sum_mul ..).symm
  have hsum2 : ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range n, f j ^ 2 * γ (n - j) ≤ F2 * Γpos := by
    have hswap : ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range n, f j ^ 2 * γ (n - j) =
        ∑ j ∈ Finset.range N, f j ^ 2 * ∑ n ∈ Finset.Ioo j N, γ (n - j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp ⊢
        exact ⟨lt_trans hp.2 hp.1, hp.2, hp.1⟩
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hq ⊢
        exact ⟨hq.2.2, hq.2.1⟩
      · intro _ _; rfl
      · intro _ _; rfl
      · intro _ _; rfl
    rw [hswap]
    calc ∑ j ∈ Finset.range N, f j ^ 2 * ∑ n ∈ Finset.Ioo j N, γ (n - j)
        ≤ ∑ j ∈ Finset.range N, f j ^ 2 * Γpos := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hinj : Set.InjOn (fun n ↦ n - j) (Finset.Ioo j N) := fun a ha b hb hab ↦ by
            have := (Finset.mem_Ioo.mp ha).1; have := (Finset.mem_Ioo.mp hb).1
            dsimp only at hab; omega
          rw [← Finset.sum_image (f := γ) hinj]
          refine hsum_tail _ fun x hx ↦ ?_
          rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
          have := (Finset.mem_Ioo.mp hn).1; omega
      _ = F2 * Γpos := (Finset.sum_mul ..).symm
  calc ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range n, (f n ^ 2 + f j ^ 2) * γ (n - j)
      = (∑ n ∈ Finset.range N, ∑ j ∈ Finset.range n, f n ^ 2 * γ (n - j)) +
        (∑ n ∈ Finset.range N, ∑ j ∈ Finset.range n, f j ^ 2 * γ (n - j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ add_mul ..
    _ ≤ F2 * Γpos + F2 * Γpos := add_le_add hsum1 hsum2
    _ = 2 * F2 * ((∑' τ : ℕ, γ τ) - γ 0) := by rw [hΓpos_eq]; ring

private lemma weightedSum_lin_sum_le [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hX : IsLMixing μ ℱ 𝒢 X) (hzero : ∀ k : ℤ, ∫ ω, X k ω ∂μ = 0)
    {m : ℕ} (hm : 1 ≤ m) {M : ℝ≥0}
    (hM : ∀ k : ℤ, eLpNorm (X k) (2 * m : ℕ) μ ≤ M)
    (f : ℕ → ℝ) {N k : ℕ} (hkN : k ≤ N) {K : ℝ} (hK_nn : 0 ≤ K)
    (hS_le_K : ∀ j ≤ N,
      (eLpNorm (fun ω ↦ ∑ i ∈ Finset.range j, f i * X i ω) (2 * m : ℕ) μ).toReal ≤ K) :
    let S : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.range j, f i * X i ω
    let γ : ℕ → ℝ := fun τ ↦ (lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ).toReal
    ∑ n ∈ Finset.range k, (2 * m : ℝ) * f n * (∫ ω, S n ω ^ (2 * m - 1) * X n ω ∂μ) ≤
      4 * (m * (2 * m - 1) : ℝ) * (∑ n ∈ Finset.range N, f n ^ 2) * (M : ℝ) *
        ((∑' τ : ℕ, γ τ) - γ 0) * K ^ (2 * m - 2) := by
  intro S γ
  have hq1 : (1 : ℝ≥0) ≤ (2 * m : ℕ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hΓ_ne : (∑' τ : ℕ, lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ) ≠ ⊤ := (hX.2.2.2 (2 * m : ℕ) hq1).ne
  have hmemX : ∀ j : ℤ, MemLp (X j) (2 * m : ℕ) μ := fun j ↦
    (hM j).trans_lt ENNReal.coe_lt_top
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2m1_nn : (0 : ℝ) ≤ m * (2 * m - 1) := by nlinarith
  have hterm_lin : ∀ n ∈ Finset.range k,
      (2 * m : ℝ) * f n * (∫ ω, S n ω ^ (2 * m - 1) * X n ω ∂μ) ≤
        ∑ j ∈ Finset.range n,
          2 * (m * (2 * m - 1) : ℝ) * (f n ^ 2 + f j ^ 2) *
            (M : ℝ) * γ (n - j) * K ^ (2 * m - 2) := by
    intro n hn
    have hnN : n < N := lt_of_lt_of_le (Finset.mem_range.mp hn) hkN
    have htele_n : ∫ ω, S n ω ^ (2 * m - 1) * X n ω ∂μ =
        ∑ j ∈ Finset.range n,
          ∫ ω, (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * X n ω ∂μ := by
      rw [← integral_finsetSum _ fun j _ ↦ by
        have h1 := integrable_weightedSum_cross hm hmemX f (j + 1) n
        have h2 := integrable_weightedSum_cross hm hmemX f j n
        have heq : (fun ω ↦ (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * X n ω) =
            fun ω ↦ S (j + 1) ω ^ (2 * m - 1) * X n ω - S j ω ^ (2 * m - 1) * X n ω := by
          ext ω; ring
        rw [heq]; exact h1.sub h2]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      have hs : ∑ j ∈ Finset.range n,
          (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * X n ω =
          S n ω ^ (2 * m - 1) * X n ω := by
        rw [← Finset.sum_mul, Finset.sum_range_sub (fun j ↦ S j ω ^ (2 * m - 1)) n]
        simp [S, zero_pow (show 2 * m - 1 ≠ 0 by omega)]
      exact hs.symm
    rw [htele_n]
    calc (2 * m : ℝ) * f n * (∑ j ∈ Finset.range n,
            ∫ ω, (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * X n ω ∂μ)
        ≤ |(2 * m : ℝ) * f n * (∑ j ∈ Finset.range n,
            ∫ ω, (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * X n ω ∂μ)| :=
          le_abs_self _
      _ = (2 * m : ℝ) * |f n| * |∑ j ∈ Finset.range n,
            ∫ ω, (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * X n ω ∂μ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (2 * m : ℝ) * |f n| * ∑ j ∈ Finset.range n,
            |∫ ω, (S (j + 1) ω ^ (2 * m - 1) - S j ω ^ (2 * m - 1)) * X n ω ∂μ| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (2 * m : ℝ) * |f n| * ∑ j ∈ Finset.range n,
            2 * (2 * m - 1 : ℝ) * |f j| * (M : ℝ) * γ (n - j) * K ^ (2 * m - 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
            weightedSum_cross_term_le hX hzero hm hM f hS_le_K
              (Finset.mem_range.mp hj) hnN) (by positivity)
      _ = ∑ j ∈ Finset.range n,
            2 * (m * (2 * m - 1) : ℝ) * (2 * |f n| * |f j|) *
              (M : ℝ) * γ (n - j) * K ^ (2 * m - 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.range n,
            2 * (m * (2 * m - 1) : ℝ) * (f n ^ 2 + f j ^ 2) *
              (M : ℝ) * γ (n - j) * K ^ (2 * m - 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hab : 2 * |f n| * |f j| ≤ f n ^ 2 + f j ^ 2 := by
            have := sq_nonneg (|f n| - |f j|)
            nlinarith [sq_abs (f n), sq_abs (f j)]
          have hrest_nn : 0 ≤ (M : ℝ) * γ (n - j) * K ^ (2 * m - 2) := by
            exact mul_nonneg (mul_nonneg M.coe_nonneg ENNReal.toReal_nonneg) (pow_nonneg hK_nn _)
          have h1 := mul_le_mul_of_nonneg_left hab
            (by positivity : (0 : ℝ) ≤ 2 * (m * (2 * m - 1) : ℝ))
          have h2 := mul_le_mul_of_nonneg_right h1 hrest_nn
          linarith
  have hlag := sum_weighted_lag_le (ENNReal.summable_toReal hΓ_ne)
    (fun _ ↦ ENNReal.toReal_nonneg) f N
  calc ∑ n ∈ Finset.range k, (2 * m : ℝ) * f n * (∫ ω, S n ω ^ (2 * m - 1) * X n ω ∂μ)
      ≤ ∑ n ∈ Finset.range k, ∑ j ∈ Finset.range n,
          2 * (m * (2 * m - 1) : ℝ) * (f n ^ 2 + f j ^ 2) *
            (M : ℝ) * γ (n - j) * K ^ (2 * m - 2) :=
        Finset.sum_le_sum hterm_lin
    _ ≤ ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range n,
          2 * (m * (2 * m - 1) : ℝ) * (f n ^ 2 + f j ^ 2) *
            (M : ℝ) * γ (n - j) * K ^ (2 * m - 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
              M.coe_nonneg) ENNReal.toReal_nonneg) (pow_nonneg hK_nn _)
    _ = (2 * (m * (2 * m - 1) : ℝ) * (M : ℝ) * K ^ (2 * m - 2)) *
          (∑ n ∈ Finset.range N, ∑ j ∈ Finset.range n, (f n ^ 2 + f j ^ 2) * γ (n - j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (2 * (m * (2 * m - 1) : ℝ) * (M : ℝ) * K ^ (2 * m - 2)) *
          (2 * (∑ n ∈ Finset.range N, f n ^ 2) * ((∑' τ : ℕ, γ τ) - γ 0)) :=
        mul_le_mul_of_nonneg_left hlag (by positivity)
    _ = 4 * (m * (2 * m - 1) : ℝ) * (∑ n ∈ Finset.range N, f n ^ 2) * (M : ℝ) *
          ((∑' τ : ℕ, γ τ) - γ 0) * K ^ (2 * m - 2) := by ring

/-- **Gerencsér's $L^{2m}$ moment inequality for zero-mean $L$-mixing processes**: for any integer
$m \ge 1$, deterministic weights $f : \mathbb{N} \to \mathbb{R}$, and uniform $L^{2m}$ bound
`∀ k, eLpNorm (X k) (2 * m) μ ≤ M`,
$$\left\|\sum_{n=0}^{N-1} f_n X_n\right\|_{L^{2m}(\mu)}
  \le 2\sqrt{m(2m-1)} \left(\sum_{n=0}^{N-1} f_n^2\right)^{1/2}
      M^{1/2} \Gamma_{2m}(X)^{1/2}.$$ -/
theorem eLpNorm_weightedSum_even_le_of_isLMixing [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hX : IsLMixing μ ℱ 𝒢 X) (hzero : ∀ k : ℤ, ∫ ω, X k ω ∂μ = 0)
    {m : ℕ} (hm : 1 ≤ m) {M : ℝ≥0}
    (hM : ∀ k : ℤ, eLpNorm (X k) (2 * m : ℕ) μ ≤ M)
    (f : ℕ → ℝ) (N : ℕ) :
    eLpNorm (fun ω ↦ ∑ n ∈ Finset.range N, f n * X n ω) (2 * m : ℕ) μ ≤
      ENNReal.ofReal (2 * Real.sqrt ((m * (2 * m - 1) : ℝ) *
        (∑ n ∈ Finset.range N, f n ^ 2) * (M : ℝ) *
        (∑' τ : ℕ, lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ).toReal)) := by
  have hq1 : (1 : ℝ≥0) ≤ (2 * m : ℕ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hΓ_ne : (∑' τ : ℕ, lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ) ≠ ⊤ := (hX.2.2.2 (2 * m : ℕ) hq1).ne
  have hmemX : ∀ k : ℤ, MemLp (X k) (2 * m : ℕ) μ := fun k ↦
    (hM k).trans_lt ENNReal.coe_lt_top
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ n ∈ Finset.range k, f n * X n ω
  have hmemS : ∀ k : ℕ, MemLp (S k) (2 * m : ℕ) μ := fun k ↦
    memLp_finsetSum _ fun n _ ↦ (hmemX n).const_mul (f n)
  let K : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun k ↦ (eLpNorm (S k) (2 * m : ℕ) μ).toReal)
  have hK_nn : 0 ≤ K := le_trans ENNReal.toReal_nonneg
    (Finset.le_sup' (f := fun k ↦ (eLpNorm (S k) (2 * m : ℕ) μ).toReal)
      (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
  have hS_le_K : ∀ k ≤ N, (eLpNorm (S k) (2 * m : ℕ) μ).toReal ≤ K := fun k hk ↦
    Finset.le_sup' (f := fun k ↦ (eLpNorm (S k) (2 * m : ℕ) μ).toReal)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  let F2 : ℝ := ∑ n ∈ Finset.range N, f n ^ 2
  have hF2_nn : 0 ≤ F2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let γ : ℕ → ℝ := fun τ ↦ (lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ).toReal
  have hγ_sum : ∑' τ : ℕ, γ τ = (∑' τ : ℕ, lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ).toReal :=
    (ENNReal.tsum_toReal_eq fun τ ↦
      ((le_tsum (fun t ↦ lMixingCoeff μ 𝒢 X (2 * m : ℕ) t) τ).trans_lt hΓ_ne.lt_top).ne).symm
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2m1_nn : (0 : ℝ) ≤ m * (2 * m - 1) := by nlinarith
  have hmain : ∀ k ≤ N,
      ∫ ω, S k ω ^ (2 * m) ∂μ ≤
        4 * (m * (2 * m - 1) : ℝ) * F2 * (M : ℝ) * (∑' τ : ℕ, γ τ) * K ^ (2 * m - 2) := by
    intro k hkN
    have htele : ∫ ω, S k ω ^ (2 * m) ∂μ =
        ∑ n ∈ Finset.range k, ∫ ω, (S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m)) ∂μ := by
      have hsum_int : ∫ ω, (∑ n ∈ Finset.range k, (S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m))) ∂μ =
          ∑ n ∈ Finset.range k, ∫ ω, (S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m)) ∂μ :=
        integral_finsetSum (Finset.range k) fun n _ ↦
          (integrable_weightedSum_pow hm hmemX f (n + 1)).sub
            (integrable_weightedSum_pow hm hmemX f n)
      rw [← hsum_int]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      have hs : ∑ n ∈ Finset.range k, (S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m)) =
          S k ω ^ (2 * m) := by
        rw [Finset.sum_range_sub (fun n ↦ S n ω ^ (2 * m)) k]
        simp [S, zero_pow (show 2 * m ≠ 0 by omega)]
      exact hs.symm
    have hsplit : ∀ n ∈ Finset.range k,
        ∫ ω, (S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m)) ∂μ =
          (2 * m : ℝ) * f n * (∫ ω, S n ω ^ (2 * m - 1) * X n ω ∂μ) +
          ∫ ω, (S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m) -
            (2 * m : ℝ) * S n ω ^ (2 * m - 1) * (f n * X n ω)) ∂μ := by
      intro n _
      have hint_lin :
          Integrable (fun ω ↦ (2 * m : ℝ) * S n ω ^ (2 * m - 1) * (f n * X n ω)) μ := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (integrable_weightedSum_cross hm hmemX f n n).const_mul ((2 * m : ℝ) * f n)
      have hint_rem : Integrable (fun ω ↦ S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m) -
          (2 * m : ℝ) * S n ω ^ (2 * m - 1) * (f n * X n ω)) μ :=
        ((integrable_weightedSum_pow hm hmemX f (n + 1)).sub
          (integrable_weightedSum_pow hm hmemX f n)).sub hint_lin
      rw [show (fun ω ↦ S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m)) =
          fun ω ↦ ((2 * m : ℝ) * f n) * (S n ω ^ (2 * m - 1) * X n ω) +
            (S (n + 1) ω ^ (2 * m) - S n ω ^ (2 * m) -
              (2 * m : ℝ) * S n ω ^ (2 * m - 1) * (f n * X n ω)) by ext ω; ring,
        integral_add ((integrable_weightedSum_cross hm hmemX f n n).const_mul _) hint_rem,
        integral_const_mul]
    rw [htele, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hquad := weightedSum_quad_sum_le hX hzero hm hM f hkN hK_nn hS_le_K
    have hlin := weightedSum_lin_sum_le hX hzero hm hM f hkN hK_nn hS_le_K
    have hγ0_nn : 0 ≤ 2 * (m * (2 * m - 1) : ℝ) * F2 * (M : ℝ) * γ 0 * K ^ (2 * m - 2) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hF2_nn)
        M.coe_nonneg) ENNReal.toReal_nonneg) (pow_nonneg hK_nn _)
    linarith [add_le_add hlin hquad]
  obtain ⟨k₀, hk₀, hK_eq⟩ := Finset.exists_mem_eq_sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun k ↦ (eLpNorm (S k) (2 * m : ℕ) μ).toReal)
  have hk₀N : k₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀)
  have hLp_pow : (eLpNorm (S k₀) (2 * m : ℕ) μ).toReal ^ (2 * m) =
      ∫ ω, S k₀ ω ^ (2 * m) ∂μ := by
    have h2m_ne : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 2 * m ≠ 0 by omega)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2m_ne (ENNReal.natCast_ne_top _)
      (hmemS k₀).aestronglyMeasurable]
    simp only [ENNReal.toReal_natCast]
    have hlint : ∫⁻ ω, ‖S k₀ ω‖ₑ ^ ((2 * m : ℕ) : ℝ) ∂μ =
        ENNReal.ofReal (∫ ω, S k₀ ω ^ (2 * m) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_weightedSum_pow hm hmemX f k₀)
        (Eventually.of_forall fun ω ↦ Even.pow_nonneg (even_two_mul m) _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _), Even.pow_abs (even_two_mul m)]
    have hint_nn : 0 ≤ ∫ ω, S k₀ ω ^ (2 * m) ∂μ :=
      integral_nonneg fun ω ↦ Even.pow_nonneg (even_two_mul m) _
    rw [hlint, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have hne : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show (1 / ((2 * m : ℕ) : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 by field_simp [hne],
      ENNReal.rpow_one, ENNReal.toReal_ofReal hint_nn]
  have hK_pow : K ^ (2 * m) ≤
      4 * (m * (2 * m - 1) : ℝ) * F2 * (M : ℝ) * (∑' τ : ℕ, γ τ) * K ^ (2 * m - 2) :=
    calc K ^ (2 * m)
        = (eLpNorm (S k₀) (2 * m : ℕ) μ).toReal ^ (2 * m) := congrArg (· ^ (2 * m)) hK_eq
      _ = ∫ ω, S k₀ ω ^ (2 * m) ∂μ := hLp_pow
      _ ≤ 4 * (m * (2 * m - 1) : ℝ) * F2 * (M : ℝ) * (∑' τ : ℕ, γ τ) * K ^ (2 * m - 2) :=
          hmain k₀ hk₀N
  have hK_le : K ≤ 2 * Real.sqrt ((m * (2 * m - 1) : ℝ) * F2 * (M : ℝ) *
      (∑' τ : ℕ, lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ).toReal) := by
    rw [← hγ_sum]
    rcases eq_or_lt_of_le hK_nn with hK0 | hKpos
    · rw [← hK0]; positivity
    · have hK2 : K ^ 2 ≤ 4 * (m * (2 * m - 1) : ℝ) * F2 * (M : ℝ) * (∑' τ : ℕ, γ τ) := by
        have hmul : K ^ 2 * K ^ (2 * m - 2) ≤
            (4 * (m * (2 * m - 1) : ℝ) * F2 * (M : ℝ) * (∑' τ : ℕ, γ τ)) * K ^ (2 * m - 2) := by
          rwa [← pow_add, Nat.add_sub_of_le (by omega)]
        exact le_of_mul_le_mul_right hmul (pow_pos hKpos _)
      refine (Real.le_sqrt_of_sq_le hK2).trans_eq ?_
      rw [show 4 * (m * (2 * m - 1) : ℝ) * F2 * (M : ℝ) * (∑' τ : ℕ, γ τ) =
          (2 : ℝ) ^ 2 * ((m * (2 * m - 1) : ℝ) * F2 * (M : ℝ) * (∑' τ : ℕ, γ τ)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  change eLpNorm (S N) (2 * m : ℕ) μ ≤ _
  rw [← ENNReal.ofReal_toReal (hmemS N).eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal ((hS_le_K N le_rfl).trans hK_le)

/-- All-order $L^q$ ($q \ge 0$, typically $q \ge 1$) empirical-average bound for a zero-mean
$L$-mixing process with explicit constant depending only on `m`, an $L^{2m}$ bound `M`, and the
$L^{2m}$ mixing sum `Γ_{2m}`, whenever `q ≤ 2 * m` and `1 ≤ m`. -/
theorem eLpNorm_avg_le_of_isLMixing_of_bound [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hX : IsLMixing μ ℱ 𝒢 X) (hzero : ∀ k : ℤ, ∫ ω, X k ω ∂μ = 0)
    {q : ℝ≥0} {m : ℕ} (hm : 1 ≤ m) (hqm : (q : ℝ) ≤ 2 * m)
    {M : ℝ≥0} (hM : ∀ k : ℤ, eLpNorm (X k) (2 * m : ℕ) μ ≤ M)
    {N : ℕ} (hN : 1 ≤ N) :
    eLpNorm (fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X n ω) q μ ≤
      ENNReal.ofReal (2 * Real.sqrt ((m * (2 * m - 1) : ℝ) * (M : ℝ) *
        (∑' τ : ℕ, lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ).toReal) / Real.sqrt N) := by
  have hq_le : (q : ℝ≥0∞) ≤ ((2 * m : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show (q : ℝ) ≤ ((2 * m : ℕ) : ℝ) by exact_mod_cast hqm)
  have h1 := eLpNorm_le_eLpNorm_of_exponent_le hq_le
    (f := fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X n ω) (μ := μ)
  have h2 := eLpNorm_weightedSum_even_le_of_isLMixing hX hzero hm hM (fun _ ↦ (N : ℝ)⁻¹) N
  have hfun : (fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X n ω) =
      fun ω ↦ ∑ n ∈ Finset.range N, (N : ℝ)⁻¹ * X n ω := by
    ext ω; exact Finset.mul_sum _ _ _
  rw [← hfun] at h2
  refine (h1.trans h2).trans_eq ?_
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : ∑ _n ∈ Finset.range N, ((N : ℝ)⁻¹) ^ 2 = (N : ℝ)⁻¹ := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hNp.ne']
  rw [hsum]
  congr 1
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2m1 : (0 : ℝ) ≤ m * (2 * m - 1) := by nlinarith
  have hnn : 0 ≤ (m * (2 * m - 1) : ℝ) * (M : ℝ) *
      (∑' τ : ℕ, lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ).toReal := by positivity
  rw [show (m * (2 * m - 1) : ℝ) * (N : ℝ)⁻¹ * (M : ℝ) *
      (∑' τ : ℕ, lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ).toReal =
      ((m * (2 * m - 1) : ℝ) * (M : ℝ) *
        (∑' τ : ℕ, lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ).toReal) * (N : ℝ)⁻¹ by ring,
    Real.sqrt_mul hnn, Real.sqrt_inv, mul_div_assoc, div_eq_mul_inv]

/-- Any zero-mean $L$-mixing process has empirical averages of order $O_M(N^{-1/2})$. -/
theorem isOMBounded_avg_of_isLMixing [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hX : IsLMixing μ ℱ 𝒢 X) (hzero : ∀ k : ℤ, ∫ ω, X k ω ∂μ = 0) :
    IsOMBounded μ (fun N ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X n ω)
      (fun N ↦ (Real.sqrt N)⁻¹) := by
  intro q _
  let m : ℕ := max 1 ⌈(q : ℝ) / 2⌉₊
  have hm : 1 ≤ m := le_max_left 1 _
  have hqm : (q : ℝ) ≤ 2 * m := by
    have hceil : (q : ℝ) / 2 ≤ (⌈(q : ℝ) / 2⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈(q : ℝ) / 2⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith
  have h2m_ge : (1 : ℝ≥0) ≤ (2 * m : ℕ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  obtain ⟨M, hM⟩ := hX.2.2.1 (2 * m : ℕ) h2m_ge
  let C : ℝ := 2 * Real.sqrt ((m * (2 * m - 1) : ℝ) * (M : ℝ) *
    (∑' τ : ℕ, lMixingCoeff μ 𝒢 X (2 * m : ℕ) τ).toReal)
  refine ⟨C.toNNReal, fun N hN ↦ ?_⟩
  have hbound := eLpNorm_avg_le_of_isLMixing_of_bound hX hzero hm hqm hM hN
  refine hbound.trans_eq ?_
  have hCnn : 0 ≤ C := by positivity
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hCnn, ← ENNReal.ofReal_mul hCnn,
    div_eq_mul_inv, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg N))]

/-- Uniform-in-parameter all-order $L^q$ ($q \ge 1$) empirical-average bound for a zero-mean
uniformly $L$-mixing process on `D ⊆ Θ`. -/
theorem eLpNorm_avg_le_of_isUniformlyLMixingOn [IsProbabilityMeasure μ] {Θ : Type*}
    {X : Θ → ℤ → Ω → ℝ} {D : Set Θ}
    (hX : IsUniformlyLMixingOn μ ℱ 𝒢 X D)
    (hzero : ∀ θ ∈ D, ∀ k : ℤ, ∫ ω, X θ k ω ∂μ = 0) :
    ∀ q : ℝ≥0, 1 ≤ q → ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N → ∀ θ ∈ D,
      eLpNorm (fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X θ n ω) q μ ≤
        C * ENNReal.ofReal |(Real.sqrt N)⁻¹| := by
  intro q _
  let m : ℕ := max 1 ⌈(q : ℝ) / 2⌉₊
  have hm : 1 ≤ m := le_max_left 1 _
  have hqm : (q : ℝ) ≤ 2 * m := by
    have hceil : (q : ℝ) / 2 ≤ (⌈(q : ℝ) / 2⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈(q : ℝ) / 2⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith
  have h2m_ge : (1 : ℝ≥0) ≤ (2 * m : ℕ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  obtain ⟨M, hM⟩ := hX.2.2.1 (2 * m : ℕ) h2m_ge
  let Γ_unif : ℝ≥0∞ := ∑' τ : ℕ, ⨆ θ ∈ D, lMixingCoeff μ 𝒢 (X θ) (2 * m : ℕ) τ
  have hΓ_ne : Γ_unif ≠ ⊤ := (hX.2.2.2 (2 * m : ℕ) h2m_ge).ne
  let C : ℝ := 2 * Real.sqrt ((m * (2 * m - 1) : ℝ) * (M : ℝ) * Γ_unif.toReal)
  refine ⟨C.toNNReal, fun N hN θ hθ ↦ ?_⟩
  have hbound := eLpNorm_avg_le_of_isLMixing_of_bound (hX.eval hθ) (hzero θ hθ) hm hqm
    (fun k ↦ hM θ hθ k) hN
  have hΓ_le : (∑' τ : ℕ, lMixingCoeff μ 𝒢 (X θ) (2 * m : ℕ) τ).toReal ≤ Γ_unif.toReal :=
    ENNReal.toReal_mono hΓ_ne (tsum_le_tsum fun τ ↦
      le_iSup₂ (f := fun θ (_ : θ ∈ D) ↦ lMixingCoeff μ 𝒢 (X θ) (2 * m : ℕ) τ) θ hθ)
  have hCnn : 0 ≤ C := by positivity
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2m1_nn : (0 : ℝ) ≤ m * (2 * m - 1) := by nlinarith
  refine hbound.trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hCnn, ← ENNReal.ofReal_mul hCnn,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg N)), ← div_eq_mul_inv]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg N))
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left hΓ_le (mul_nonneg hm2m1_nn M.coe_nonneg)

/-- **Uniform $L$-mixing empirical supremum theorem**: if a real-valued process `X` on a compact
subset `D ⊆ EuclideanSpace ℝ (Fin p)` with base point `θ₀ ∈ D` is sample-path continuous on `D`,
has zero mean for all `θ ∈ D`, and both `X` on `D` and its difference quotient `diffQuotProcess X`
on `D ×ˢ D` are uniformly $L$-mixing, then
$$\sup_{\theta \in D} \left|\frac{1}{N} \sum_{n=0}^{N-1} X_n(\theta)\right| = O_M(N^{-1/2}).$$ -/
theorem isOMBounded_sup_of_isUniformlyLMixingOn [IsProbabilityMeasure μ] {p : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D)
    {θ₀ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ D)
    {X : EuclideanSpace ℝ (Fin p) → ℤ → Ω → ℝ}
    (hcont : ∀ n : ℕ, ∀ ω, ContinuousOn (fun θ ↦ X θ n ω) D)
    (hzero : ∀ θ ∈ D, ∀ k : ℤ, ∫ ω, X θ k ω ∂μ = 0)
    (hX : IsUniformlyLMixingOn μ ℱ 𝒢 X D)
    (hdiff : IsUniformlyLMixingOn μ ℱ 𝒢 (fun p ↦ diffQuotProcess X p.1 p.2) (D ×ˢ D)) :
    IsOMBounded μ
      (fun N ω ↦ ⨆ θ ∈ D, |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X θ n ω|)
      (fun N ↦ (Real.sqrt N)⁻¹) := by
  have hpt : IsOMBounded μ (fun N ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X θ₀ n ω)
      (fun N ↦ (Real.sqrt N)⁻¹) :=
    isOMBounded_avg_of_isLMixing (hX.eval hθ₀) (hzero θ₀ hθ₀)
  have hdiff_zero : ∀ p ∈ D ×ˢ D, ∀ k : ℤ, ∫ ω, diffQuotProcess X p.1 p.2 k ω ∂μ = 0 := by
    rintro ⟨θ₁, θ₂⟩ ⟨hθ₁, hθ₂⟩ k
    have hint1 : Integrable (X θ₁ k) μ := by
      obtain ⟨C₁, hC₁⟩ := hX.2.2.1 1 le_rfl
      exact memLp_one_iff_integrable.mp ((hC₁ θ₁ hθ₁ k).trans_lt ENNReal.coe_lt_top)
    have hint2 : Integrable (X θ₂ k) μ := by
      obtain ⟨C₁, hC₁⟩ := hX.2.2.1 1 le_rfl
      exact memLp_one_iff_integrable.mp ((hC₁ θ₂ hθ₂ k).trans_lt ENNReal.coe_lt_top)
    simp only [diffQuotProcess_apply, div_eq_mul_inv]
    rw [integral_mul_const, integral_sub hint1 hint2, hzero θ₁ hθ₁ k, hzero θ₂ hθ₂ k, sub_self,
      zero_mul]
  have hdiff_avg := eLpNorm_avg_le_of_isUniformlyLMixingOn hdiff hdiff_zero
  refine isOMBounded_sup_of_dyadic_chaining hD hθ₀
    (S := fun N θ ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X θ n ω)
    (c := fun N ↦ (Real.sqrt N)⁻¹) ?_ hpt ?_
  · intro N _ ω
    refine ContinuousOn.const_mul ?_ (N : ℝ)⁻¹
    exact Finset.induction_on (Finset.range N) (by simpa using continuousOn_const)
      fun a s ha ih ↦ by simpa [Finset.sum_insert ha] using (hcont a ω).fun_add ih
  · intro q hq
    obtain ⟨C, hC⟩ := hdiff_avg q hq
    refine ⟨C, fun N hN θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
    by_cases h : θ₁ = θ₂
    · subst h
      have h0 : (fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X θ₁ n ω -
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X θ₁ n ω) = 0 := funext fun _ ↦ sub_self _
      rw [h0, eLpNorm_zero]; exact bot_le
    · have hd : 0 < dist θ₁ θ₂ := dist_pos.mpr h
      have hfun : (fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X θ₁ n ω -
            (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X θ₂ n ω) =
          (dist θ₁ θ₂) •
            fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, diffQuotProcess X θ₁ θ₂ n ω := by
        ext ω
        simp only [Pi.smul_apply, smul_eq_mul, diffQuotProcess_apply, ← mul_sub,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        field_simp [hd.ne']
      rw [hfun, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hd.le, mul_comm]
      exact mul_le_mul_left (hC N hN (θ₁, θ₂) ⟨hθ₁, hθ₂⟩) _

end EvenMomentInequality

/-! ### Section 3: Concrete all-order $O_M$ and uniform $L$-mixing witnesses -/

section Witnesses

private lemma integral_rademacherSeq_zero (n : ℤ) :
    ∫ ω, rademacherSeq n ω ∂fairCoinProduct = 0 := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have : IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    isProbabilityMeasure_fairCoinBool
  have : ∀ b : Bool, IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
  change ∫ ω, f (ω n) ∂fairCoinProduct = 0
  rw [← integral_map (measurable_pi_apply n).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable, fairCoinProduct_def,
    Measure.infinitePi_map_eval,
    integral_add_measure (.of_finite) (.of_finite), integral_smul_measure, integral_smul_measure]
  simp [f]

/-- The causal AR(1) Rademacher process has $O_M(N^{-1/2})$ empirical averages for all $q \ge 1$. -/
theorem isOMBounded_avg_ar1Rademacher :
    IsOMBounded fairCoinProduct
      (fun N ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        causalLinearProcess (fun k ↦ (1 / 2 : ℝ) ^ k) rademacherSeq n ω)
      (fun N ↦ (Real.sqrt N)⁻¹) := by
  have := isProbabilityMeasure_fairCoinProduct
  refine isOMBounded_avg_of_isLMixing isLMixing_ar1Rademacher fun n ↦ ?_
  have hmeas : ∀ k : ℤ, Measurable (rademacherSeq k) := fun k ↦
    (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp (measurable_pi_apply k)
  have hsum : ∑' j : ℕ,
      ∫⁻ ω, ‖((1 / 2 : ℝ) ^ j) * rademacherSeq (n - (j : ℤ)) ω‖ₑ ∂fairCoinProduct ≠ ⊤ := by
    refine ((tsum_le_tsum (g := fun j : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ j)) fun j ↦
      (lintegral_mono fun ω ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) j),
          show |rademacherSeq (n - (j : ℤ)) ω| = 1 by
            simp only [rademacherSeq_apply]; split_ifs <;> norm_num, mul_one]).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])).trans_lt ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  simp_rw [causalLinearProcess_apply]
  rw [integral_tsum (f := fun (j : ℕ) ω ↦ ((1 / 2 : ℝ) ^ j) * rademacherSeq (n - (j : ℤ)) ω)
    (fun j ↦ (measurable_const.mul (hmeas (n - (j : ℤ)))).aestronglyMeasurable) hsum]
  simp_rw [integral_const_mul, integral_rademacherSeq_zero, mul_zero, tsum_zero]

/-- Active two-dimensional witness for `isOMBounded_sup_of_isUniformlyLMixingOn`: on
`closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` over `fairCoinProduct`, the linear Rademacher family
`X θ n ω = θ 0 * rademacherSeq n ω` and its difference quotient are both uniformly $L$-mixing with
zero mean and continuous sample paths, yielding the exact $O_M(N^{-1/2})$ uniform supremum bound. -/
theorem isUniformlyLMixingOn_rademacherLinear_witness :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let X : EuclideanSpace ℝ (Fin 2) → ℤ → (ℤ → Bool) → ℝ :=
      fun θ n ω ↦ θ 0 * rademacherSeq n ω
    IsUniformlyLMixingOn fairCoinProduct (pastSigma rademacherSeq)
        (fun n ↦ futureSigma rademacherSeq (n + 1)) X D ∧
      IsUniformlyLMixingOn fairCoinProduct (pastSigma rademacherSeq)
        (fun n ↦ futureSigma rademacherSeq (n + 1))
        (fun p ↦ diffQuotProcess X p.1 p.2) (D ×ˢ D) ∧
      IsOMBounded fairCoinProduct
        (fun N ω ↦ ⨆ θ ∈ D, |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X θ n ω|)
        (fun N ↦ (Real.sqrt N)⁻¹) := by
  intro D X
  have := isProbabilityMeasure_fairCoinProduct
  have hpf := isLMixing_rademacherSeq.1
  have hrad_past : ∀ n, StronglyMeasurable[pastSigma rademacherSeq n] (rademacherSeq n) :=
    isLMixing_rademacherSeq.2.1
  have hrad_fut :
      ∀ n, StronglyMeasurable[futureSigma rademacherSeq (n - 1 + 1)] (rademacherSeq n) :=
    fun n ↦ by rw [show n - 1 + 1 = n by omega]
               exact (measurable_futureSigma_self rademacherSeq n).stronglyMeasurable
  have hrad_meas : ∀ n, Measurable (rademacherSeq n) := fun n ↦
    (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp (measurable_pi_apply n)
  have hrad_abs : ∀ n ω, |rademacherSeq n ω| = 1 := fun n ω ↦ by
    simp only [rademacherSeq_apply]; split_ifs <;> norm_num
  have hscale_unif : ∀ {α : Type} (c : α → ℝ) (S : Set α) (B : ℝ≥0),
      (∀ a ∈ S, |c a| ≤ B) →
      IsUniformlyLMixingOn fairCoinProduct (pastSigma rademacherSeq)
        (fun n ↦ futureSigma rademacherSeq (n + 1))
        (fun a n ω ↦ c a * rademacherSeq n ω) S := by
    intro α c S B hcB
    have hBound : ∀ a ∈ S, ∀ (n : ℤ) (q : ℝ≥0), 1 ≤ q →
        eLpNorm (fun ω ↦ c a * rademacherSeq n ω) q fairCoinProduct ≤ B := by
      intro a ha n q hq
      have hq_ne : (q : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (show (0 : ℝ) < q by linarith [show (1 : ℝ) ≤ q by exact_mod_cast hq]).ne'
      have h1 : eLpNorm (fun ω ↦ c a * rademacherSeq n ω) q fairCoinProduct ≤
          eLpNorm (fun _ : ℤ → Bool ↦ (B : ℝ)) q fairCoinProduct :=
        eLpNorm_mono_real ((hrad_meas n).const_mul _).aestronglyMeasurable fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, hrad_abs, mul_one]
          exact hcB a ha
      exact h1.trans ((eLpNorm_const' (c := (B : ℝ)) hq_ne ENNReal.coe_ne_top).trans_le (by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg B.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, measure_univ, ENNReal.one_rpow, mul_one]))
    have hmb : IsMBoundedOn fairCoinProduct (fun a n ω ↦ c a * rademacherSeq n ω) S :=
      fun q hq ↦ ⟨B, fun a ha n ↦ hBound a ha n q hq⟩
    refine ⟨hpf, fun a _ n ↦ stronglyMeasurable_const.mul (hrad_past n), hmb, fun q hq ↦ ?_⟩
    rw [tsum_eq_single 0 fun τ hτ ↦ by
      rw [ENNReal.iSup_eq_zero]; intro a; rw [ENNReal.iSup_eq_zero]; intro ha
      rw [lMixingCoeff_def, ENNReal.iSup_eq_zero]; intro n
      have hsm_fut : StronglyMeasurable[futureSigma rademacherSeq (n - (τ : ℤ) + 1)]
          (fun ω ↦ c a * rademacherSeq n ω) :=
        stronglyMeasurable_const.mul ((hrad_fut n).mono
          (hpf.2.2.2.1 (show n - (τ : ℤ) ≤ n - 1 by omega)))
      have hint : Integrable (fun ω ↦ c a * rademacherSeq n ω) fairCoinProduct :=
        Integrable.const_mul (Integrable.of_bound (hrad_meas n).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, hrad_abs])) _
      rw [condExp_of_stronglyMeasurable (hpf.2.1 _) hsm_fut hint]; simp]
    refine (iSup₂_le fun a ha ↦ iSup_le fun n ↦ ?_).trans_lt (by finiteness : 2 * (B : ℝ≥0∞) < ⊤)
    have hq' : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hq
    have htri : eLpNorm (fun ω ↦ c a * rademacherSeq n ω -
        (fairCoinProduct[fun ω ↦ c a * rademacherSeq n ω |
          futureSigma rademacherSeq (n - (0 : ℕ) + 1)]) ω) q fairCoinProduct ≤
        2 * eLpNorm (fun ω ↦ c a * rademacherSeq n ω) q fairCoinProduct := by
      rw [show (fun ω ↦ c a * rademacherSeq n ω -
          (fairCoinProduct[fun ω ↦ c a * rademacherSeq n ω |
            futureSigma rademacherSeq (n - (0 : ℕ) + 1)]) ω) =
          (fun ω ↦ c a * rademacherSeq n ω) +
          -(fairCoinProduct[fun ω ↦ c a * rademacherSeq n ω |
            futureSigma rademacherSeq (n - (0 : ℕ) + 1)]) by
        ext ω; simp [sub_eq_add_neg], two_mul]
      exact ((eLpNorm_add_le hq').trans_eq (by rw [eLpNorm_neg])).trans
        (add_le_add le_rfl (eLpNorm_condExp_le_eLpNorm _ hq'))
    exact htri.trans (mul_le_mul_right (hBound a ha n q hq) 2)
  have hX : IsUniformlyLMixingOn fairCoinProduct (pastSigma rademacherSeq)
      (fun n ↦ futureSigma rademacherSeq (n + 1)) X D :=
    hscale_unif (α := EuclideanSpace ℝ (Fin 2)) (fun θ ↦ θ 0) D 1 fun θ hθ ↦ by
      have hnorm : ‖θ‖ ≤ 1 := by
        simpa only [D, Metric.mem_closedBall, dist_zero_right] using hθ
      simpa only [Real.norm_eq_abs, NNReal.coe_one] using (PiLp.norm_apply_le θ 0).trans hnorm
  have hdiff_eq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      diffQuotProcess X p.1 p.2) =
      fun p n ω ↦ ((p.1 0 - p.2 0) / dist p.1 p.2) * rademacherSeq n ω := by
    ext p n ω; simp only [diffQuotProcess_apply, X]; ring
  have hdiff : IsUniformlyLMixingOn fairCoinProduct (pastSigma rademacherSeq)
      (fun n ↦ futureSigma rademacherSeq (n + 1))
      (fun p ↦ diffQuotProcess X p.1 p.2) (D ×ˢ D) := by
    rw [hdiff_eq]
    refine hscale_unif (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (p.1 0 - p.2 0) / dist p.1 p.2) (D ×ˢ D) 1 fun p _ ↦ ?_
    by_cases h : p.1 = p.2
    · simp [h]
    · have hd : 0 < dist p.1 p.2 := dist_pos.mpr h
      rw [abs_div, abs_of_pos hd, NNReal.coe_one, div_le_one hd]
      have hcomp := PiLp.norm_apply_le (p.1 - p.2) 0
      rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hcomp
      exact hcomp
  refine ⟨hX, hdiff, isOMBounded_sup_of_isUniformlyLMixingOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (Metric.mem_closedBall_self zero_le_one)
    (fun n ω ↦ ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).mul continuous_const).continuousOn)
    (fun θ _ k ↦ by
      dsimp only [X]
      rw [integral_const_mul, integral_rademacherSeq_zero, mul_zero]) hX hdiff⟩

end Witnesses

end ProbabilityTheory
