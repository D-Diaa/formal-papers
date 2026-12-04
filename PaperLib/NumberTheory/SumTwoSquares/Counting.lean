module

public import PaperLib.NumberTheory.SumTwoSquares.EulerProduct
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Counting Functions and Truncated Perron Bound for Sums of Two Squares

Defines the counting functions `SumTwoSquares.sumTwoSquaresCount` and
`SumTwoSquares.sumTwoSquaresCountNonneg` for integers representable as a sum of two squares,
develops their basic API, and establishes an explicit truncated Perron formula error bound
of order $O(x / (\log x)^{3/2})$.

## Main declarations

- `SumTwoSquares.sumTwoSquaresCount`, `SumTwoSquares.sumTwoSquaresCountNonneg`: counting
  functions for positive and nonnegative sums of two squares up to $x$, with basic monotonicity
  and compatibility APIs.
- `SumTwoSquares.sum_sumTwoSquaresInd_Icc`: identity expressing the partial sum of
  `sumTwoSquaresInd` over `Finset.Icc 1 ⌊x⌋₊` as `(sumTwoSquaresCount x : ℂ)`.
- `SumTwoSquares.norm_sumTwoSquaresInd_perron_sub_count_le`: explicit truncated Perron integral
  approximation for `sumTwoSquaresCount x` at $\sigma_0 = 1 + 1 / \log x$, $T = (\log x)^6$.
-/

public section

open Complex Real Filter Set MeasureTheory Metric Asymptotics
open scoped Interval Topology

namespace SumTwoSquares

/-! ### Counting functions for sums of two squares -/

/-- The number of positive integers `n ≤ x` representable as a sum of two squares. -/
noncomputable def sumTwoSquaresCount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 0 < n ∧ n ∈ sumTwoSquaresSet)).card

/-- Explicit formula for `sumTwoSquaresCount`. -/
theorem sumTwoSquaresCount_def (x : ℝ) :
    sumTwoSquaresCount x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 0 < n ∧ n ∈ sumTwoSquaresSet)).card := by
  rfl

/-- The number of nonnegative integers `n ≤ x` representable as a sum of two squares. -/
noncomputable def sumTwoSquaresCountNonneg (x : ℝ) : ℕ :=
  ((Finset.Icc 0 ⌊x⌋₊).filter (· ∈ sumTwoSquaresSet)).card

/-- Explicit formula for `sumTwoSquaresCountNonneg`. -/
theorem sumTwoSquaresCountNonneg_def (x : ℝ) :
    sumTwoSquaresCountNonneg x =
      ((Finset.Icc 0 ⌊x⌋₊).filter (· ∈ sumTwoSquaresSet)).card := by
  rfl

@[simp]
theorem sumTwoSquaresCount_zero : sumTwoSquaresCount 0 = 0 := by
  simp [sumTwoSquaresCount_def]

@[simp]
theorem sumTwoSquaresCountNonneg_zero : sumTwoSquaresCountNonneg 0 = 1 := by
  rw [sumTwoSquaresCountNonneg_def, Nat.floor_zero, Finset.Icc_self, Finset.filter_singleton]
  have h0 : 0 ∈ sumTwoSquaresSet := mem_sumTwoSquaresSet.mpr ⟨0, 0, by norm_num⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, Finset.card_singleton]

/-- For `x < 1`, there are no positive integers `≤ x`, so `sumTwoSquaresCount x = 0`. -/
theorem sumTwoSquaresCount_of_lt_one {x : ℝ} (hx : x < 1) : sumTwoSquaresCount x = 0 := by
  rw [sumTwoSquaresCount_def, Nat.floor_eq_zero.mpr hx]
  simp

/-- Monotonicity of `sumTwoSquaresCount`. -/
theorem sumTwoSquaresCount_mono {x y : ℝ} (hxy : x ≤ y) :
    sumTwoSquaresCount x ≤ sumTwoSquaresCount y := by
  rw [sumTwoSquaresCount_def, sumTwoSquaresCount_def]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))

/-- For every `x : ℝ`, `sumTwoSquaresCount x + 1 = sumTwoSquaresCountNonneg x` (since
`0 = 0 ^ 2 + 0 ^ 2`). -/
theorem sumTwoSquaresCount_add_one_eq_nonneg (x : ℝ) :
    sumTwoSquaresCount x + 1 = sumTwoSquaresCountNonneg x := by
  rw [sumTwoSquaresCount_def, sumTwoSquaresCountNonneg_def]
  have h0 : 0 ∈ sumTwoSquaresSet := mem_sumTwoSquaresSet.mpr ⟨0, 0, by norm_num⟩
  have hIcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 0 < n ∧ n ∈ sumTwoSquaresSet) =
      (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ sumTwoSquaresSet) :=
    Finset.filter_congr fun n hn ↦ and_iff_right (Finset.mem_Icc.mp hn).1
  have hnot : 0 ∉ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ sumTwoSquaresSet) := by simp
  rw [hIcc, Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
    Finset.card_insert_of_notMem hnot, hsub]

/-- Monotonicity of `sumTwoSquaresCountNonneg`. -/
theorem sumTwoSquaresCountNonneg_mono {x y : ℝ} (hxy : x ≤ y) :
    sumTwoSquaresCountNonneg x ≤ sumTwoSquaresCountNonneg y := by
  rw [← sumTwoSquaresCount_add_one_eq_nonneg x, ← sumTwoSquaresCount_add_one_eq_nonneg y]
  exact Nat.add_le_add_right (sumTwoSquaresCount_mono hxy) 1

/-- Compatibility with filtering `posSumTwoSquaresSet` under any `DecidablePred`. -/
theorem sumTwoSquaresCount_eq_filter_pos (x : ℝ)
    [DecidablePred (· ∈ posSumTwoSquaresSet)] :
    sumTwoSquaresCount x = ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ posSumTwoSquaresSet)).card := by
  rw [sumTwoSquaresCount_def]
  congr 1
  exact Finset.filter_congr fun _ _ ↦ mem_posSumTwoSquaresSet_iff_mem.symm

/-- The partial sum of `sumTwoSquaresInd` over `Finset.Icc 1 ⌊x⌋₊` equals
`(sumTwoSquaresCount x : ℂ)`. -/
theorem sum_sumTwoSquaresInd_Icc (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sumTwoSquaresInd n = (sumTwoSquaresCount x : ℂ) := by
  rw [sumTwoSquaresCount_def]
  simp_rw [sumTwoSquaresInd_def]
  rw [Finset.sum_boole]

/-! ### Truncated Perron formula bound -/

private lemma abs_log_div_ge_log_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 2 * b ≤ a ∨ 2 * a ≤ b) : Real.log 2 ≤ |Real.log (a / b)| := by
  rw [Real.log_div ha.ne' hb.ne']
  rcases h with h1 | h2
  · have hlog := Real.log_le_log (by norm_num) ((le_div_iff₀ hb).mpr h1)
    rw [Real.log_div ha.ne' hb.ne'] at hlog; exact hlog.trans (le_abs_self _)
  · have hlog := Real.log_le_log (by norm_num) ((le_div_iff₀ ha).mpr h2)
    rw [Real.log_div hb.ne' ha.ne'] at hlog
    exact (hlog.trans_eq (by ring : Real.log b - Real.log a = -(Real.log a - Real.log b))).trans
      (neg_le_abs _)

private lemma perron_error_tsum_le {N : ℕ} {σ₀ T : ℝ}
    (hN : 10 ≤ N) (hσ₀ : 1 < σ₀) (hσ₀2 : σ₀ ≤ 2) (hT : 0 < T) :
    let y : ℝ := (N : ℝ) + 1 / 2
    ∑' n : ℕ, ‖sumTwoSquaresInd n‖ * ((y / n) ^ σ₀ / (π * T * |Real.log (y / n)|)) ≤
      y ^ σ₀ / (π * T * Real.log 2) * (1 + (σ₀ - 1)⁻¹) +
        24 * y / (π * T) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
  intro y
  have hy_pos : 0 < y := by positivity
  let err : ℕ → ℝ := fun n ↦
    ‖sumTwoSquaresInd n‖ * ((y / n) ^ σ₀ / (π * T * |Real.log (y / n)|))
  let tailTerm : ℕ → ℝ := fun n ↦ (y ^ σ₀ / (π * T * Real.log 2)) * (1 / (n : ℝ) ^ σ₀)
  let nearTerm : ℕ → ℝ := fun n ↦
    if n ∈ Finset.Icc (N / 2 + 1) (2 * N + 1) then
      (y / n) ^ σ₀ / (π * T * |Real.log (y / n)|)
    else 0
  have hsum_zeta : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ σ₀) := by
    simpa only [one_div] using Real.summable_nat_rpow_inv.mpr hσ₀
  have hsum_tail : Summable tailTerm := hsum_zeta.mul_left _
  have hsum_near : Summable nearTerm :=
    summable_of_ne_finset_zero (s := Finset.Icc (N / 2 + 1) (2 * N + 1)) fun n hn ↦ by
      dsimp only [nearTerm]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
  have h_le : ∀ n : ℕ, err n ≤ tailTerm n + nearTerm n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [err, tailTerm, nearTerm, Real.zero_rpow (by linarith : σ₀ ≠ 0)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have herr_le1 : err n ≤ (y / n) ^ σ₀ / (π * T * |Real.log (y / n)|) :=
      mul_le_of_le_one_left (by positivity) (norm_sumTwoSquaresInd_le_one n)
    by_cases hmem : n ∈ Finset.Icc (N / 2 + 1) (2 * N + 1)
    · have hnear_eq : nearTerm n = (y / n) ^ σ₀ / (π * T * |Real.log (y / n)|) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hmem h
      linarith [show 0 ≤ tailTerm n by positivity]
    · rw [show nearTerm n = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hmem, add_zero]
      have h_far : 2 * (n : ℝ) ≤ y ∨ 2 * y ≤ (n : ℝ) := by
        simp only [Finset.mem_Icc, not_and, not_le] at hmem
        by_cases h1 : n < N / 2 + 1
        · left
          have : (2 * n : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * n ≤ N)
          dsimp only [y]; linarith
        · right
          have h2n := hmem (not_lt.mp h1)
          have : (2 * N + 2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * N + 2 ≤ n)
          dsimp only [y]; linarith
      have hlog_bd := abs_log_div_ge_log_two hy_pos hn_pos h_far
      have hdiv_rpow : (y / n) ^ σ₀ = y ^ σ₀ * (1 / (n : ℝ) ^ σ₀) := by
        rw [Real.div_rpow hy_pos.le hn_pos.le, div_eq_mul_one_div]
      refine herr_le1.trans ?_; rw [hdiv_rpow]; dsimp only [tailTerm]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h_inv : (π * T * |Real.log (y / n)|)⁻¹ ≤ (π * T * Real.log 2)⁻¹ :=
        inv_anti₀ (by positivity) (by gcongr)
      rw [div_eq_mul_inv, div_eq_mul_inv (y ^ σ₀)]
      exact (mul_le_mul_of_nonneg_left h_inv (by positivity)).trans_eq (by ring)
  have hsum_err : Summable err :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [err]; positivity) h_le
      (hsum_tail.add hsum_near)
  have h_tsum_le : ∑' n : ℕ, err n ≤ (∑' n : ℕ, tailTerm n) + ∑' n : ℕ, nearTerm n :=
    (hsum_err.tsum_le_tsum h_le (hsum_tail.add hsum_near)).trans_eq (hsum_tail.tsum_add hsum_near)
  have htail_tsum : ∑' n : ℕ, tailTerm n ≤ y ^ σ₀ / (π * T * Real.log 2) * (1 + (σ₀ - 1)⁻¹) := by
    have hσc : 1 < (σ₀ : ℂ).re := by simpa using hσ₀
    have hz_tsum : ∑' n : ℕ, 1 / (n : ℝ) ^ σ₀ = (riemannZeta (σ₀ : ℂ)).re := by
      have hz_eq : riemannZeta (σ₀ : ℂ) = ((∑' n : ℕ, 1 / (n : ℝ) ^ σ₀ : ℝ) : ℂ) := by
        rw [zeta_eq_tsum_one_div_nat_cpow hσc, Complex.ofReal_tsum]
        refine tsum_congr fun n ↦ ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp [show σ₀ ≠ 0 by linarith]
        · rw [Complex.ofReal_div, Complex.ofReal_one, ← Complex.ofReal_natCast,
            Complex.ofReal_cpow (Nat.cast_nonneg n)]
      rw [hz_eq, Complex.ofReal_re]
    have hz_bd : (riemannZeta (σ₀ : ℂ)).re ≤ 1 + (σ₀ - 1)⁻¹ :=
      (Complex.re_le_norm _).trans
        (by simpa using RiemannZeta.norm_riemannZeta_le_one_add_inv hσc)
    rw [show ∑' n : ℕ, tailTerm n = (y ^ σ₀ / (π * T * Real.log 2)) * ∑' n : ℕ, 1 / (n : ℝ) ^ σ₀
        from tsum_mul_left, hz_tsum]
    exact mul_le_mul_of_nonneg_left hz_bd (by positivity)
  have hnear_tsum : ∑' n : ℕ, nearTerm n ≤
      24 * y / (π * T) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
    rw [tsum_eq_sum (s := Finset.Icc (N / 2 + 1) (2 * N + 1)) fun n hn ↦ by
      dsimp only [nearTerm]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hsplit : Finset.Icc (N / 2 + 1) (2 * N + 1) =
        Finset.Icc (N / 2 + 1) N ∪ Finset.Icc (N + 1) (2 * N + 1) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (N / 2 + 1) N) (Finset.Icc (N + 1) (2 * N + 1)) := by
      rw [Finset.disjoint_iff_ne]; intro a ha b hb; simp only [Finset.mem_Icc] at ha hb; omega
    have hsum_eq : ∑ n ∈ Finset.Icc (N / 2 + 1) (2 * N + 1), nearTerm n =
        (∑ n ∈ Finset.Icc (N / 2 + 1) N, (y / n) ^ σ₀ / (π * T * |Real.log (y / n)|)) +
        ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (y / n) ^ σ₀ / (π * T * |Real.log (y / n)|) := by
      rw [hsplit, Finset.sum_union hdisj]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n hn ↦ ?_)
        (Finset.sum_congr rfl fun n hn ↦ ?_) <;>
      · simp only [Finset.mem_Icc] at hn; dsimp only [nearTerm]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h
    have h_harm_inj (S : Finset ℕ) (f : ℕ → ℕ)
        (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
        (hmem : ∀ a ∈ S, f a ∈ Finset.Icc 1 (N + 1)) :
        (∑ n ∈ S, ((f n : ℕ) : ℝ)⁻¹) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
      have hharm : (∑ i ∈ Finset.Icc 1 (N + 1), (i : ℝ)⁻¹) ≤
          1 + Real.log ((N + 1 : ℕ) : ℝ) := by
        have h1 := harmonic_le_one_add_log (N + 1)
        rw [harmonic_eq_sum_Icc] at h1; simpa [Nat.cast_add, Nat.cast_one] using h1
      refine (Finset.sum_le_sum_of_injOn f (fun a ha b hb hab ↦ hinj a ha b hb hab)
        (fun _ hz ↦ ?_) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)).trans hharm
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨n, hn, rfl⟩
      exact Finset.mem_coe.mpr (hmem n hn)
    have hsum_lo :
        ∑ n ∈ Finset.Icc (N / 2 + 1) N, (y / n) ^ σ₀ / (π * T * |Real.log (y / n)|) ≤
          8 * y / (π * T) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
      have hterm : ∀ n ∈ Finset.Icc (N / 2 + 1) N,
          (y / n) ^ σ₀ / (π * T * |Real.log (y / n)|) ≤
            (8 * y / (π * T)) * ((N + 1 - n : ℕ) : ℝ)⁻¹ := by
        intro n hn; simp only [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have h2n : y < 2 * (n : ℝ) := by
          have : (N + 1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * n)
          dsimp only [y]; linarith
        have hrpow_le : (y / n) ^ σ₀ ≤ 4 :=
          (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hn_pos).mpr h2n.le)
            (by linarith)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₀2).trans_eq
              (by norm_num))
        have hlog_lb : ((N + 1 - n : ℕ) : ℝ) / (2 * y) ≤ |Real.log (y / n)| := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hy_pos)
          rw [Real.log_div hn_pos.ne' hy_pos.ne'] at h1
          have h2 : (y - n) / y ≤ Real.log (y / n) := by
            rw [Real.log_div hy_pos.ne' hn_pos.ne', show (y - n) / y = 1 - n / y by field_simp]
            linarith
          have hdiff : ((N + 1 - n : ℕ) : ℝ) / 2 ≤ y - n := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
            have : (n : ℝ) ≤ N := by exact_mod_cast hn.2
            dsimp only [y]; linarith
          rw [div_mul_eq_div_div]
          exact ((div_le_div_of_nonneg_right hdiff hy_pos.le).trans h2).trans (le_abs_self _)
        have hk_pos : (0 : ℝ) < ((N + 1 - n : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < N + 1 - n)
        have hden : π * T * (((N + 1 - n : ℕ) : ℝ) / (2 * y)) ≤ π * T * |Real.log (y / n)| :=
          mul_le_mul_of_nonneg_left hlog_lb (by positivity)
        exact (div_le_div₀ (by norm_num) hrpow_le (by positivity) hden).trans_eq
          (by field_simp; ring)
      refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h_harm_inj _ (fun n ↦ N + 1 - n)
        (fun a ha b hb hab ↦ by
          simp only [Finset.mem_Icc] at ha hb; omega)
        (fun a ha ↦ by simp only [Finset.mem_Icc] at ha ⊢; omega)) (by positivity)
    have hsum_hi :
        ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (y / n) ^ σ₀ / (π * T * |Real.log (y / n)|) ≤
          16 * y / (π * T) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
      have hterm : ∀ n ∈ Finset.Icc (N + 1) (2 * N + 1),
          (y / n) ^ σ₀ / (π * T * |Real.log (y / n)|) ≤
            (16 * y / (π * T)) * ((n - N : ℕ) : ℝ)⁻¹ := by
        intro n hn; simp only [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hn_le : (n : ℝ) ≤ 2 * y := by
          have : (n : ℝ) ≤ 2 * N + 1 := by exact_mod_cast hn.2
          dsimp only [y]; linarith
        have hy_lt_n : y < n := by
          have : (N + 1 : ℝ) ≤ n := by exact_mod_cast hn.1
          dsimp only [y]; linarith
        have hrpow_le : (y / n) ^ σ₀ ≤ 4 :=
          ((Real.rpow_le_rpow (by positivity) (div_le_one_of_le₀ hy_lt_n.le hn_pos.le)
            (by linarith)).trans_eq (Real.one_rpow σ₀)).trans (by norm_num)
        have hlog_lb : ((n - N : ℕ) : ℝ) / (4 * y) ≤ |Real.log (y / n)| := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hn_pos)
          have h2 : (n - y) / n ≤ -Real.log (y / n) := by
            rw [show (n - y) / n = 1 - y / n by field_simp]; linarith
          have hdiff : ((n - N : ℕ) : ℝ) / 2 ≤ n - y := by
            rw [Nat.cast_sub (by omega)]
            have hN1 : (N + 1 : ℝ) ≤ n := by exact_mod_cast hn.1
            dsimp only [y]; linarith
          have hdiv_le : ((n - N : ℕ) : ℝ) / (4 * y) ≤ (n - y) / n :=
            (le_of_eq (by rw [div_div]; ring_nf)).trans
              ((div_le_div_of_nonneg_right hdiff (by positivity)).trans
                (div_le_div_of_nonneg_left (by linarith) hn_pos hn_le))
          exact (hdiv_le.trans h2).trans (neg_le_abs _)
        have hk_pos : (0 : ℝ) < ((n - N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - N)
        have hden : π * T * (((n - N : ℕ) : ℝ) / (4 * y)) ≤ π * T * |Real.log (y / n)| :=
          mul_le_mul_of_nonneg_left hlog_lb (by positivity)
        exact (div_le_div₀ (by norm_num) hrpow_le (by positivity) hden).trans_eq
          (by field_simp; ring)
      refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h_harm_inj _ (fun n ↦ n - N)
        (fun a ha b hb hab ↦ by
          simp only [Finset.mem_Icc] at ha hb; omega)
        (fun a ha ↦ by simp only [Finset.mem_Icc] at ha ⊢; omega)) (by positivity)
    rw [hsum_eq]; exact (add_le_add hsum_lo hsum_hi).trans_eq (by ring)
  linarith [h_tsum_le, htail_tsum, hnear_tsum]

/-- Explicit truncated Perron formula error bound for `sumTwoSquaresCount x`: for `x ≥ exp 10`,
with `y = ⌊x⌋₊ + 1 / 2`, `σ₀ = 1 + 1 / log x`, and `T = (log x) ^ 6`, the truncated Perron
integral approximates `(sumTwoSquaresCount x : ℂ)` within an explicit `O(x / (log x) ^ (3 / 2))`
error. -/
theorem norm_sumTwoSquaresInd_perron_sub_count_le {x : ℝ} (hx_exp10 : Real.exp 10 ≤ x) :
    let L : ℝ := Real.log x
    let N : ℕ := ⌊x⌋₊
    let y : ℝ := (N : ℝ) + 1 / 2
    let σ₀ : ℝ := 1 + 1 / L
    let T : ℝ := L ^ 6
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in (-T)..T, LSeries sumTwoSquaresInd ((σ₀ : ℂ) + (t : ℂ) * I) *
          TauCeti.perronIntegrand y σ₀ t) -
        (sumTwoSquaresCount x : ℂ)‖ ≤
      ((4 * Real.exp 1) / (Real.pi * Real.log 2) * 2 + 48 * 2 / Real.pi) *
        (x / L ^ (3 / 2 : ℝ)) := by
  intro L N y σ₀ T
  have hx_pos : 0 < x := (Real.exp_pos 10).trans_le hx_exp10
  have hL_ge10 : 10 ≤ L := by
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hx_exp10
  have hL_pos : 0 < L := by linarith
  have hy_x_diff : |y - x| ≤ 1 := abs_le.mpr
    ⟨by dsimp only [y, N]; linarith [Nat.lt_floor_add_one x],
      by dsimp only [y, N]; linarith [Nat.floor_le hx_pos.le]⟩
  have hy_hi : y ≤ 2 * x := by
    linarith [Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0), hx_exp10, (abs_le.mp hy_x_diff).2]
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hy_σ₀_le : y ^ σ₀ ≤ 4 * Real.exp 1 * x := by
    have h2_rpow : (2 : ℝ) ^ (1 / L) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (div_le_one_of_le₀ (by linarith) hL_pos.le)).trans_eq (Real.rpow_one 2)
    have hx_rpow : x ^ (1 / L) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hx_pos, show L = Real.log x from rfl,
        mul_one_div_cancel hL_pos.ne']
    have h2x_le : y ^ (1 / L) ≤ 2 * Real.exp 1 := by
      refine (Real.rpow_le_rpow hy_pos.le hy_hi (by positivity)).trans ?_
      rw [Real.mul_rpow (by norm_num) hx_pos.le, hx_rpow]; gcongr
    dsimp only [σ₀]; rw [Real.rpow_add hy_pos, Real.rpow_one]
    exact (mul_le_mul hy_hi h2x_le (by positivity) (by positivity)).trans_eq (by ring)
  have hx_gt10 : (10 : ℝ) < x := by
    linarith [Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0), hx_exp10]
  have hN_ge10 : 10 ≤ N := (Nat.le_floor_iff hx_pos.le).mpr (by exact_mod_cast hx_gt10.le)
  have h1σ₀ : 1 < σ₀ := by dsimp only [σ₀]; linarith [one_div_pos.mpr hL_pos]
  have hσ₀_le2 : σ₀ ≤ 2 := by
    have : 1 / L ≤ 1 := div_le_one_of_le₀ (by linarith) hL_pos.le
    dsimp only [σ₀]; linarith
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hceil_y : ⌈y⌉₊ = N + 1 := by
    rw [Nat.ceil_eq_iff (by omega : N + 1 ≠ 0)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    dsimp only [y]; constructor <;> linarith
  have hoff_y : ∀ n : ℕ, sumTwoSquaresInd n ≠ 0 → y ≠ (n : ℝ) := fun n _ heq ↦ by
    have h2n : 2 * N + 1 = 2 * n := by
      exact_mod_cast (by dsimp only [y] at heq; linarith : 2 * (N : ℝ) + 1 = 2 * (n : ℝ))
    omega
  have h_perron_raw := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le hy_pos
    (by linarith : 0 < σ₀) hT_pos hoff_y (LSeriesSummable_sumTwoSquaresInd (by simpa using h1σ₀))
  have hIco_eq : Finset.Ico 1 ⌈y⌉₊ = Finset.Icc 1 N := by
    rw [hceil_y]; ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco_eq, sum_sumTwoSquaresInd_Icc x] at h_perron_raw
  refine h_perron_raw.trans ((perron_error_tsum_le hN_ge10 h1σ₀ hσ₀_le2 hT_pos).trans ?_)
  have hσ₀_inv : (σ₀ - 1)⁻¹ = L := by dsimp only [σ₀]; simp
  have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * x := by
    rw [Nat.cast_add, Nat.cast_one]; dsimp only [N]; linarith [Nat.floor_le hx_pos.le]
  have hlogN1 : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have h1 := Real.log_le_log (by positivity) hN1_le
    rw [Real.log_mul two_ne_zero hx_pos.ne'] at h1; linarith [Real.log_two_lt_d9]
  have hT_rpow : L ^ (3 / 2 : ℝ) * L ≤ T := by
    have h1 : L ^ (3 / 2 : ℝ) * L = L ^ (5 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one L]; rw [← Real.rpow_add hL_pos]; norm_num
    rw [h1, show T = L ^ (6 : ℝ) from (Real.rpow_natCast L 6).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L) (by norm_num)
  have hxLT : x * L / T ≤ x / L ^ (3 / 2 : ℝ) := by
    rw [div_le_div_iff₀ hT_pos (by positivity)]
    calc x * L * L ^ (3 / 2 : ℝ) = x * (L ^ (3 / 2 : ℝ) * L) := by ring
      _ ≤ x * T := by gcongr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : y ^ σ₀ / (Real.pi * T * Real.log 2) * (1 + (σ₀ - 1)⁻¹) ≤
      (4 * Real.exp 1) / (Real.pi * Real.log 2) * 2 * (x / L ^ (3 / 2 : ℝ)) := by
    rw [hσ₀_inv]
    have h1L : 1 + L ≤ 2 * L := by linarith
    exact (show y ^ σ₀ / (Real.pi * T * Real.log 2) * (1 + L) ≤
        (4 * Real.exp 1 * x) / (Real.pi * T * Real.log 2) * (2 * L) by gcongr).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hxLT (by positivity)))
  have h2 : 24 * y / (Real.pi * T) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ≤
      48 * 2 / Real.pi * (x / L ^ (3 / 2 : ℝ)) :=
    (show 24 * y / (Real.pi * T) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ≤
        24 * (2 * x) / (Real.pi * T) * (2 * L) by gcongr).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hxLT (by positivity)))
  linarith

end SumTwoSquares
