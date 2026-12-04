module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.Analytic.PrimeSquareSum.Bilinear
import PaperLib.NumberTheory.Analytic.VaughanIdentity

/-!
# Hua's Quadratic Prime Exponential Sum Estimate in Arithmetic Progressions

This module formalizes the prime-power quadratic exponential sum
$S_2(N; \alpha, \beta) = \sum_{1 \le n \le N} \Lambda(n)\,e(n^2 \alpha + n \beta)$ together with
Hua's linear-shifted quadratic estimate and arithmetic-progression quadratic estimates (for both
the von Mangoldt function and primes) via Vaughan's identity, 1-step Weyl differencing, additive
character orthogonality modulo $W$, and discrete Abel partial summation.

## Main declarations

- `CircleMethod.primeSquareExpSum`: prime-power quadratic exponential sum
  $\sum_{1 \le n \le N} \Lambda(n)\,e(n^2 \alpha + n \beta)$.
- `CircleMethod.primeSquareExpSum_of_lt_one`, `CircleMethod.primeSquareExpSum_zero_freq`,
  `CircleMethod.primeSquareExpSum_two_quarter_zero_ne_zero`: boundary vanishing, zero-frequency
  reduction, and an explicit non-vanishing evaluation.
- `CircleMethod.exists_primeSquareExpSum_bound`: Hua's quadratic prime-power exponential sum bound
  uniform in arbitrary real linear shifts $\beta \in \mathbb{R}$.
- `CircleMethod.exists_vonMangoldt_primeSquareExpSum_ap_bound`: von Mangoldt quadratic exponential
  sum bound restricted to an arbitrary residue class $n \equiv h \pmod W$.
- `CircleMethod.exists_primeSquareExpSum_ap_bound`: Hua's quadratic prime exponential sum bound in
  arithmetic progressions ($p$ prime, $p \equiv h \pmod W$).
-/

public section

namespace CircleMethod

/-! ### Quadratic prime exponential sums -/

/-- Prime-power quadratic exponential sum
$\sum_{1 \le n \le N} \Lambda(n)\,e(n^2 \alpha + n \beta)$. -/
noncomputable def primeSquareExpSum (N α β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) ^ 2 * α + (n : ℝ) * β)

/-- Definitional equality for `CircleMethod.primeSquareExpSum`. -/
theorem primeSquareExpSum_def (N α β : ℝ) :
    primeSquareExpSum N α β =
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) ^ 2 * α + (n : ℝ) * β) := by
  rfl

/-- When $N < 1$, `CircleMethod.primeSquareExpSum N α β` vanishes. -/
@[simp, grind =]
theorem primeSquareExpSum_of_lt_one {N : ℝ} (hN : N < 1) (α β : ℝ) :
    primeSquareExpSum N α β = 0 := by
  rw [primeSquareExpSum_def, Nat.floor_eq_zero.mpr hN]
  simp

/-- At $\alpha = 0$ and $\beta = 0$, `CircleMethod.primeSquareExpSum N 0 0` reduces to the
summatory von Mangoldt function. -/
@[simp, grind =]
theorem primeSquareExpSum_zero_freq (N : ℝ) :
    primeSquareExpSum N 0 0 =
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) := by
  simp [primeSquareExpSum_def]

/-- At $(N, \alpha, \beta) = (2, 1/4, 0)$, the quadratic prime exponential sum evaluates to
$\log 2 \ne 0$. -/
theorem primeSquareExpSum_two_quarter_zero_ne_zero :
    primeSquareExpSum 2 (1 / 4) 0 ≠ 0 := by
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [primeSquareExpSum_def, hfl, hIcc, Finset.sum_pair (by decide)]
  simp only [ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero, zero_mul, zero_add,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, ne_eq, mul_eq_zero,
    Complex.ofReal_eq_zero, stdExp_ne_zero, or_false]
  exact (Real.log_pos one_lt_two).ne'

/-! ### Vaughan assembly and Hua's linear-shifted quadratic estimate -/

private lemma pow_div_le_exp {u : ℝ} (hu : 0 ≤ u) {m : ℕ} (hm : 1 ≤ m) :
    (u / m) ^ m ≤ Real.exp u := by
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  calc (u / m) ^ m ≤ (Real.exp (u / m)) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (u / m)]) m
    _ = Real.exp (m * (u / m)) := (Real.exp_nat_mul (u / m) m).symm
    _ = Real.exp u := by congr 1; field_simp

private lemma log_pow_le_rpow_half {N : ℝ} {m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hlog : (2 * (m : ℝ)) ^ m ≤ Real.log N) :
    (Real.log N) ^ (m - 1) ≤ N ^ (1 / 2 : ℝ) := by
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg hN
  have hstep := pow_div_le_exp (u := (1 / 2 : ℝ) * Real.log N) (by positivity) hm
  have hrpow : Real.exp ((1 / 2 : ℝ) * Real.log N) = N ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hN_pos, mul_comm]
  rw [hrpow, show (1 / 2 : ℝ) * Real.log N / m = Real.log N / (2 * m) by ring, div_pow] at hstep
  have h2m_pos : 0 < (2 * (m : ℝ)) ^ m := by positivity
  have hmul : (Real.log N) ^ m ≤ (2 * (m : ℝ)) ^ m * N ^ (1 / 2 : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ h2m_pos).mp hstep
  have hm_eq : (Real.log N) ^ m = Real.log N * (Real.log N) ^ (m - 1) := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hm, pow_succ']
    rfl
  rw [hm_eq] at hmul
  have hlog_pos : 0 < Real.log N := lt_of_lt_of_le h2m_pos hlog
  nlinarith [show 0 ≤ N ^ (1 / 2 : ℝ) by positivity]

private lemma norm_vaughan_typeI_quad_le {N : ℝ} {K m q : ℕ} {a : ℤ} (β : ℝ)
    (hK : 4 ≤ K) (hm : 1 ≤ m) (hlog4 : 4 ≤ Real.log N)
    (hN_pow : (Real.log N) ^ (8 * K + 2 * m + 8) ≤ N)
    (hq_lo : (Real.log N) ^ (8 * K + 2 * m + 8) ≤ (q : ℝ))
    (hq_hi : (q : ℝ) * (Real.log N) ^ (8 * K + 2 * m + 8) ≤ N ^ 2)
    (hcop : IsCoprime a (q : ℤ)) :
    let U : ℝ := (Real.log N) ^ K
    let f : ℕ → ℂ := fun n ↦ stdExp ((n : ℝ) ^ 2 * ((a : ℝ) / q) + (n : ℝ) * β)
    ‖ArithmeticFunction.vaughanSumZero U N f‖ +
      ‖ArithmeticFunction.vaughanSumTypeIOne U U N f‖ +
      ‖ArithmeticFunction.vaughanSumTypeITwo U N f‖ ≤
      900 * N / (Real.log N) ^ m := by
  intro U f
  set L : ℝ := Real.log N
  have hL_pos : 0 < L := by linarith
  have hN1 : 1 ≤ N := (one_le_pow₀ (by linarith)).trans hN_pow
  have hN2 : 2 ≤ N := by
    have : (4 : ℝ) ≤ L ^ (8 * K + 2 * m + 8) :=
      (by simp [hlog4] : (4 : ℝ) ≤ L ^ 1).trans (pow_le_pow_right₀ (by linarith) (by omega))
    linarith
  have hq : 1 ≤ q := Nat.one_le_cast.mp ((one_le_pow₀ (by linarith)).trans hq_lo)
  have hqN2 : (q : ℝ) ≤ N ^ 2 := by
    have : (1 : ℝ) ≤ L ^ (8 * K + 2 * m + 8) := one_le_pow₀ (by linarith)
    nlinarith [show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q]
  have hU1 : 1 ≤ U := one_le_pow₀ (by linarith)
  have hU2_ge1 : 1 ≤ U * U := by nlinarith
  have hU2_le_N : U * U ≤ N := by
    dsimp [U]
    calc L ^ K * L ^ K = L ^ (2 * K) := by rw [← pow_add, two_mul]
      _ ≤ L ^ (8 * K + 2 * m + 8) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ N := hN_pow
  have h0 : ‖ArithmeticFunction.vaughanSumZero U N f‖ ≤ N / L ^ m := by
    rw [ArithmeticFunction.vaughanSumZero_eq_sum_mul]
    have hfl_le : (⌊min N U⌋₊ : ℝ) ≤ U :=
      (Nat.floor_le (by positivity)).trans (min_le_right N U)
    calc ‖∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * f n‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, ArithmeticFunction.vonMangoldt n := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
          dsimp [f]
          rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, L := Finset.sum_le_sum fun n hn ↦
          ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
            (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)
            ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans
              ((Nat.floor_le (by positivity)).trans (min_le_left N U))))
      _ = (⌊min N U⌋₊ : ℝ) * L := by simp
      _ ≤ U * L := mul_le_mul_of_nonneg_right hfl_le hL_pos.le
      _ ≤ N / L ^ m := by
          rw [le_div_iff₀ (by positivity)]; dsimp [U]
          calc L ^ K * L * L ^ m = L ^ (K + 1 + m) := by ring
            _ ≤ L ^ (8 * K + 2 * m + 8) := pow_le_pow_right₀ (by linarith) (by omega)
            _ ≤ N := hN_pow
  have herr_d : ∀ {d : ℕ}, 1 ≤ d → (d : ℝ) ≤ U * U →
      Real.sqrt (huaTypeIError N d q) ≤ 3 / L ^ (m + 3) := by
    intro d hd hdU
    have hdL : (d : ℝ) ≤ L ^ (2 * K) := by
      calc (d : ℝ) ≤ U * U := hdU
        _ = L ^ (2 * K) := by dsimp [U]; rw [← pow_add, two_mul]
    have hd4 : (d : ℝ) ^ 4 ≤ L ^ (8 * K) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg d) hdL 4).trans_eq (by rw [← pow_mul]; ring_nf)
    have hd3 : (d : ℝ) ^ 3 ≤ L ^ (6 * K) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg d) hdL 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have h12L : 1 + 2 * L ≤ 3 * L := by linarith
    have ht1 : (d : ℝ) ^ 4 / q ≤ 1 / L ^ (2 * m + 6) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hq) (by positivity)]
      calc (d : ℝ) ^ 4 * L ^ (2 * m + 6) ≤ L ^ (8 * K) * L ^ (2 * m + 6) := by gcongr
        _ = L ^ (8 * K + 2 * m + 6) := by rw [← pow_add]; ring_nf
        _ ≤ L ^ (8 * K + 2 * m + 8) := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ 1 * (q : ℝ) := by linarith
    have ht2 : (d : ℝ) ^ 3 * (1 + 2 * L) / N ≤ 3 / L ^ (2 * m + 6) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (d : ℝ) ^ 3 * (1 + 2 * L) * L ^ (2 * m + 6)
          ≤ L ^ (6 * K) * (3 * L) * L ^ (2 * m + 6) := by gcongr
        _ = 3 * L ^ (6 * K + 2 * m + 7) := by ring
        _ ≤ 3 * L ^ (8 * K + 2 * m + 8) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by norm_num)
        _ ≤ 3 * N := by linarith
    have ht3 : (d : ℝ) ^ 4 * (q : ℝ) * (1 + 2 * L) / N ^ 2 ≤ 3 / L ^ (2 * m + 6) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (d : ℝ) ^ 4 * (q : ℝ) * (1 + 2 * L) * L ^ (2 * m + 6)
          ≤ L ^ (8 * K) * (q : ℝ) * (3 * L) * L ^ (2 * m + 6) := by gcongr
        _ = 3 * ((q : ℝ) * L ^ (8 * K + 2 * m + 7)) := by ring
        _ ≤ 3 * ((q : ℝ) * L ^ (8 * K + 2 * m + 8)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
                (Nat.cast_nonneg q)) (by norm_num)
        _ ≤ 3 * N ^ 2 := by linarith
    have hsum_err : huaTypeIError N d q ≤ (3 / L ^ (m + 3)) ^ 2 := by
      rw [show (3 / L ^ (m + 3)) ^ 2 = 9 / L ^ (2 * m + 6) by rw [div_pow, ← pow_mul]; ring_nf]
      have hsum7 : huaTypeIError N d q ≤ 7 / L ^ (2 * m + 6) := by
        rw [huaTypeIError_def]
        have hadd : (1 : ℝ) / L ^ (2 * m + 6) + 3 / L ^ (2 * m + 6) + 3 / L ^ (2 * m + 6) =
            7 / L ^ (2 * m + 6) := by ring
        linarith
      exact hsum7.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_err⟩
  have hhar_U2 : ∑ d ∈ Finset.Icc 1 ⌊U * U⌋₊, (d : ℝ)⁻¹ ≤ 2 * L := by
    refine (sum_Icc_inv_le_one_add_log hU2_ge1).trans ?_
    have hlog_le : Real.log (U * U) ≤ L := Real.log_le_log (by positivity) hU2_le_N
    dsimp [L] at hlog_le ⊢; linarith
  have hI1 : ‖ArithmeticFunction.vaughanSumTypeIOne U U N f‖ ≤ 48 * N / L ^ m := by
    rw [ArithmeticFunction.vaughanSumTypeIOne_eq_sum_mul]
    have hterm : ∀ d ∈ Finset.Icc 1 ⌊U * U⌋₊,
        ‖(ArithmeticFunction.vaughanWeightA U U d : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k)‖ ≤
          (24 * N / L ^ (m + 1)) * (d : ℝ)⁻¹ := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hdU2 : (d : ℝ) ≤ U * U := (Nat.cast_le.mpr hd.2).trans (Nat.floor_le (by positivity))
      have hw : |ArithmeticFunction.vaughanWeightA U U d| ≤ L :=
        (ArithmeticFunction.abs_vaughanWeightA_le_log U U hd.1).trans
          (Real.log_le_log (Nat.cast_pos.mpr hd.1) (hdU2.trans hU2_le_N))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hprog := norm_quad_progression_le_of_rat N hN2 hd.1 hq hqN2 hcop β
      have herr := herr_d hd.1 hdU2
      have hprod := mul_le_mul hw (hprog.trans (mul_le_mul_of_nonneg_left herr (by positivity)))
        (norm_nonneg _) hL_pos.le
      refine hprod.trans ?_
      have heq : L * (8 * (N / d) * (3 / L ^ (m + 3))) = (24 * N / L ^ (m + 2)) * (d : ℝ)⁻¹ := by
        have hL0 : L ≠ 0 := hL_pos.ne'
        have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd.1).ne'
        field_simp; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by linarith) (by omega))
    calc ‖∑ d ∈ Finset.Icc 1 ⌊U * U⌋₊, _‖
        ≤ ∑ d ∈ Finset.Icc 1 ⌊U * U⌋₊, (24 * N / L ^ (m + 1)) * (d : ℝ)⁻¹ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (24 * N / L ^ (m + 1)) * ∑ d ∈ Finset.Icc 1 ⌊U * U⌋₊, (d : ℝ)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (24 * N / L ^ (m + 1)) * (2 * L) :=
          mul_le_mul_of_nonneg_left hhar_U2 (by positivity)
      _ = 48 * N / L ^ m := by have hL0 : L ≠ 0 := hL_pos.ne'; field_simp; ring
  have hI2 : ‖ArithmeticFunction.vaughanSumTypeITwo U N f‖ ≤ 48 * N / L ^ m := by
    rw [ArithmeticFunction.vaughanSumTypeITwo_eq_sum_mul]
    have hsub : Finset.Icc 1 ⌊U⌋₊ ⊆ Finset.Icc 1 ⌊U * U⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono (le_mul_of_one_le_right (by positivity) hU1))
    have hterm : ∀ d ∈ Finset.Icc 1 ⌊U⌋₊,
        ‖(ArithmeticFunction.moebius d : ℂ) *
            ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, (Real.log k : ℂ) * f (d * k)‖ ≤
          (24 * N / L ^ (m + 1)) * (d : ℝ)⁻¹ := by
      intro d hd
      have hd' := hsub hd
      rw [Finset.mem_Icc] at hd'
      have hdU2 : (d : ℝ) ≤ U * U := (Nat.cast_le.mpr hd'.2).trans (Nat.floor_le (by positivity))
      have hmoeb : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      rw [norm_mul]
      have hprog := norm_quad_log_progression_le_of_rat N hN2 hd'.1 hq hqN2 hcop β
      have herr := herr_d hd'.1 hdU2
      have hprod := mul_le_mul hmoeb (hprog.trans (mul_le_mul_of_nonneg_left herr (by positivity)))
        (norm_nonneg _) zero_le_one
      refine hprod.trans ?_
      have heq : 1 * (8 * L * (N / d) * (3 / L ^ (m + 3))) =
          (24 * N / L ^ (m + 2)) * (d : ℝ)⁻¹ := by
        have hL0 : L ≠ 0 := hL_pos.ne'
        have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd'.1).ne'
        field_simp; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by linarith) (by omega))
    have hhar_U : ∑ d ∈ Finset.Icc 1 ⌊U⌋₊, (d : ℝ)⁻¹ ≤ 2 * L :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans hhar_U2
    calc ‖∑ d ∈ Finset.Icc 1 ⌊U⌋₊, _‖
        ≤ ∑ d ∈ Finset.Icc 1 ⌊U⌋₊, (24 * N / L ^ (m + 1)) * (d : ℝ)⁻¹ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (24 * N / L ^ (m + 1)) * ∑ d ∈ Finset.Icc 1 ⌊U⌋₊, (d : ℝ)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (24 * N / L ^ (m + 1)) * (2 * L) :=
          mul_le_mul_of_nonneg_left hhar_U (by positivity)
      _ = 48 * N / L ^ m := by have hL0 : L ≠ 0 := hL_pos.ne'; field_simp; ring
  have hsum_le : ‖ArithmeticFunction.vaughanSumZero U N f‖ +
      ‖ArithmeticFunction.vaughanSumTypeIOne U U N f‖ +
      ‖ArithmeticFunction.vaughanSumTypeITwo U N f‖ ≤ 97 * (N / L ^ m) := by
    have h1 : 48 * N / L ^ m = 48 * (N / L ^ m) := by ring
    linarith
  have hN_nn : 0 ≤ N / L ^ m := by positivity
  calc _ ≤ 97 * (N / L ^ m) := hsum_le
    _ ≤ 900 * (N / L ^ m) := by linarith
    _ = 900 * N / L ^ m := by ring

private lemma norm_dyadic_block_typeII_quad_le {N M β : ℝ} {K m q : ℕ} {a : ℤ}
    (hK : 8 * m + 60 ≤ K) (hm : 1 ≤ m) (hlog4 : 4 ≤ Real.log N)
    (hN_pow : (Real.log N) ^ (8 * K + 2 * m + 8) ≤ N)
    (hq_lo : (Real.log N) ^ (8 * K + 2 * m + 8) ≤ (q : ℝ))
    (hq_hi : (q : ℝ) * (Real.log N) ^ (8 * K + 2 * m + 8) ≤ N ^ 2)
    (hcop : IsCoprime a (q : ℤ))
    (hM_lo : (Real.log N) ^ K ≤ M) (hM_hi : M < N / (Real.log N) ^ K) :
    let U : ℝ := (Real.log N) ^ K
    ‖∑ m₁ ∈ Finset.Ioc ⌊M⌋₊ ⌊min (2 * M) (N / U)⌋₊,
        (ArithmeticFunction.vaughanWeightB U m₁ : ℂ) *
          ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m₁⌋₊,
            (ArithmeticFunction.vonMangoldt r : ℂ) *
              stdExp (((m₁ * r : ℕ) : ℝ) ^ 2 * ((a : ℝ) / q) + ((m₁ * r : ℕ) : ℝ) * β)‖ ≤
      30000 * N / (Real.log N) ^ (m + 1) := by
  intro U
  set L : ℝ := Real.log N
  set M' : ℝ := min (2 * M) (N / U)
  set I_m := Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊
  have hL_pos : 0 < L := by linarith
  have hU1 : 1 ≤ U := one_le_pow₀ (by linarith)
  have hU4 : 4 ≤ U := (by simp [hlog4] : (4 : ℝ) ≤ L ^ 1).trans
    (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ K))
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) ((one_le_pow₀ (by linarith)).trans hN_pow)
  have hN2 : 2 ≤ N := by
    have : 4 ≤ N := ((by simp [hlog4] : (4 : ℝ) ≤ L ^ 1).trans
      (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ 8 * K + 2 * m + 8))).trans hN_pow
    linarith
  have hq : 1 ≤ q := Nat.one_le_cast.mp ((one_le_pow₀ (by linarith)).trans hq_lo)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hM1 : 1 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hMN : M ≤ N := hM_hi.le.trans (div_le_self hN_pos.le hU1)
  have hNM_gtU : U < N / M := (lt_div_iff₀ hM_pos).mpr
    (by linarith [(lt_div_iff₀ (zero_lt_one.trans_le hU1)).mp hM_hi])
  set K₀ : ℕ := ⌊N / M⌋₊
  set M_nat : ℕ := ⌊2 * M⌋₊
  have hK₀_pos : 1 ≤ K₀ := Nat.floor_pos.mpr (by linarith)
  have hMnat_pos : 1 ≤ M_nat := Nat.floor_pos.mpr (by linarith)
  have hK₀_le : (K₀ : ℝ) ≤ N / M := Nat.floor_le (by positivity)
  have hK₀_ge : (N / M) / 2 ≤ (K₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (N / M)
    have h1 : (1 : ℝ) ≤ K₀ := Nat.one_le_cast.mpr hK₀_pos
    linarith
  have hN_le_2K₀M : N ≤ 2 * (K₀ : ℝ) * M := by
    calc N = (N / M) * M := by field_simp
      _ ≤ (2 * (K₀ : ℝ)) * M := mul_le_mul_of_nonneg_right (by linarith) hM_pos.le
      _ = 2 * (K₀ : ℝ) * M := by ring
  have hMnat_le : (M_nat : ℝ) ≤ 2 * M := Nat.floor_le (by positivity)
  set B : ℝ := ‖∑ m₁ ∈ I_m, (ArithmeticFunction.vaughanWeightB U m₁ : ℂ) *
    ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m₁⌋₊, (ArithmeticFunction.vonMangoldt r : ℂ) *
      stdExp (((m₁ * r : ℕ) : ℝ) ^ 2 * ((a : ℝ) / q) + ((m₁ * r : ℕ) : ℝ) * β)‖
  have hB_cs : B ^ 2 ≤ (∑ m₁ ∈ I_m, (ArithmeticFunction.vaughanWeightB U m₁) ^ 2) *
      ∑ m₁ ∈ I_m, ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m₁⌋₊, (ArithmeticFunction.vonMangoldt r : ℂ) *
        stdExp (((m₁ * r : ℕ) : ℝ) ^ 2 * ((a : ℝ) / q) + ((m₁ * r : ℕ) : ℝ) * β)‖ ^ 2 := by
    have htri : B ≤ ∑ m₁ ∈ I_m, |ArithmeticFunction.vaughanWeightB U m₁| *
        ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m₁⌋₊, (ArithmeticFunction.vonMangoldt r : ℂ) *
          stdExp (((m₁ * r : ℕ) : ℝ) ^ 2 * ((a : ℝ) / q) + ((m₁ * r : ℕ) : ℝ) * β)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₁ _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq I_m
      (fun m₁ ↦ |ArithmeticFunction.vaughanWeightB U m₁|) _
  have hfac1 : ∑ m₁ ∈ I_m, (ArithmeticFunction.vaughanWeightB U m₁) ^ 2 ≤ 128 * M * L ^ 3 := by
    refine (sum_Ioc_vaughanWeightB_sq_le hN2 hM1 hMN (min_le_left _ _)).trans ?_
    calc 16 * M * (1 + L) ^ 3 ≤ 16 * M * (2 * L) ^ 3 := by gcongr; linarith
      _ = 128 * M * L ^ 3 := by ring
  have hvon_sq : ∑ r ∈ Finset.Icc 1 K₀, (ArithmeticFunction.vonMangoldt r) ^ 2 ≤
      4 * (N / M) * L ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (N / M) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (N / M) ≤ 2 * L :=
      (Real.log_le_log (by positivity) (div_le_self hN_pos.le hM1)).trans (by linarith)
    refine (ArithmeticFunction.sum_Icc_vonMangoldt_sq_le (by linarith : 1 ≤ N / M)).trans ?_
    calc (N / M) * (Real.log (N / M)) ^ 2 ≤ (N / M) * (2 * L) ^ 2 := by gcongr
      _ = 4 * (N / M) * L ^ 2 := by ring
  have hpair_tot := dyadic_pair_cap_bound hN_pos hlog4 hq_pos hM_lo hK₀_pos hMnat_pos hK₀_le
    hN_le_2K₀M (by linarith [(div_le_div_of_nonneg_right hNM_gtU.le zero_le_two).trans hK₀_ge])
    hMnat_le hq_lo hq_hi rfl hq hcop
  have hM'_le : M' ≤ 2 * M := min_le_left (2 * M) (N / U)
  have hinner := sum_Ioc_norm_sq_inner_quad_le (M' := M') (β := β) (q := q) (a := a)
    hU1 hM1 hM'_le hN_pos.le hMnat_le
  have hfac2 :
      ∑ m₁ ∈ I_m, ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m₁⌋₊,
          (ArithmeticFunction.vonMangoldt r : ℂ) *
            stdExp (((m₁ * r : ℕ) : ℝ) ^ 2 * ((a : ℝ) / q) + ((m₁ * r : ℕ) : ℝ) * β)‖ ^ 2 ≤
        (4 * (N / M) * L ^ 2) *
          Real.sqrt (200000000000 * ((K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / L ^ (K / 2))) :=
    hinner.trans (mul_le_mul hvon_sq (Real.sqrt_le_sqrt hpair_tot) (Real.sqrt_nonneg _)
      (by positivity))
  have hsqrt_simp :
      Real.sqrt (200000000000 * ((K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / L ^ (K / 2))) ≤
        1000000 * (K₀ : ℝ) * M * L ^ 4 / L ^ (K / 4) := by
    have hLK4 : (L ^ (K / 4)) ^ 2 ≤ L ^ (K / 2) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 200000000000 * ((K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / L ^ (K / 2))
        = 200000000000 * (K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / L ^ (K / 2) := by ring
      _ ≤ 200000000000 * (K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / (L ^ (K / 4)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hLK4
      _ ≤ (1000000 ^ 2) * (K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / (L ^ (K / 4)) ^ 2 := by
          gcongr; norm_num
      _ = (1000000 * (K₀ : ℝ) * M * L ^ 4 / L ^ (K / 4)) ^ 2 := by ring
  have hK₀M_N : (K₀ : ℝ) * M ≤ N :=
    (mul_le_mul_of_nonneg_right hK₀_le hM_pos.le).trans_eq (div_mul_cancel₀ N hM_pos.ne')
  have hB_sq : B ^ 2 ≤ (30000 * N / L ^ (m + 1)) ^ 2 := by
    have hprod : B ^ 2 ≤ (128 * M * L ^ 3) *
        ((4 * (N / M) * L ^ 2) * (1000000 * (K₀ : ℝ) * M * L ^ 4 / L ^ (K / 4))) :=
      hB_cs.trans (mul_le_mul hfac1 (hfac2.trans (mul_le_mul_of_nonneg_left hsqrt_simp
        (by positivity))) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    have hsimp : (128 * M * L ^ 3) *
          ((4 * (N / M) * L ^ 2) * (1000000 * (K₀ : ℝ) * M * L ^ 4 / L ^ (K / 4))) =
        512000000 * N * ((K₀ : ℝ) * M) * L ^ 9 / L ^ (K / 4) := by
      have hM_ne : M ≠ 0 := hM_pos.ne'; field_simp; ring
    rw [hsimp] at hprod
    have hL_pow : L ^ (2 * (m + 1) + 9) ≤ L ^ (K / 4) :=
      pow_le_pow_right₀ (by linarith) (by omega : 2 * (m + 1) + 9 ≤ K / 4)
    have h1 : 512000000 * N * ((K₀ : ℝ) * M) * L ^ 9 / L ^ (K / 4) ≤
        512000000 * N ^ 2 * L ^ 9 / L ^ (2 * (m + 1) + 9) := by
      calc _ ≤ 512000000 * N * N * L ^ 9 / L ^ (K / 4) := by gcongr
        _ ≤ 512000000 * N ^ 2 * L ^ 9 / L ^ (2 * (m + 1) + 9) := by
            rw [mul_assoc 512000000 N N, ← sq N]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hL_pow
    have h2 : 512000000 * N ^ 2 * L ^ 9 / L ^ (2 * (m + 1) + 9) =
        512000000 * N ^ 2 / L ^ (2 * (m + 1)) := by
      have hL_ne : L ≠ 0 := hL_pos.ne'; rw [pow_add]; field_simp
    have h3 : 512000000 * N ^ 2 / L ^ (2 * (m + 1)) ≤ (30000 * N / L ^ (m + 1)) ^ 2 := by
      rw [show (30000 * N / L ^ (m + 1)) ^ 2 = 900000000 * N ^ 2 / L ^ (2 * (m + 1)) by
        rw [div_pow, mul_pow, ← pow_mul]; ring_nf]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg N]) (by positivity)
    exact hprod.trans (h1.trans (h2.trans_le h3))
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hB_sq

private lemma sum_Ioc_eq_sum_range_Ioc {E : Type*} [AddCommMonoid E]
    (a : ℕ → ℕ) (J : ℕ) (hmono : ∀ j < J, a j ≤ a (j + 1)) (g : ℕ → E) :
    ∑ m ∈ Finset.Ioc (a 0) (a J), g m =
      ∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ioc (a j) (a (j + 1)), g m := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h0J : a 0 ≤ a J := by
      clear ih
      induction J with
      | zero => exact le_rfl
      | succ k ihk => exact (ihk fun j hj ↦ hmono j (by omega)).trans (hmono k (by omega))
    rw [Finset.sum_range_succ, ← ih (fun j hj ↦ hmono j (by omega)),
      ← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc h0J (hmono J (by omega))]

private lemma norm_vaughanSumTypeII_quad_le {N β : ℝ} {K m q : ℕ} {a : ℤ}
    (hK : 8 * m + 60 ≤ K) (hm : 1 ≤ m) (hlog4 : 4 ≤ Real.log N)
    (hN_pow : (Real.log N) ^ (8 * K + 2 * m + 8) ≤ N)
    (hq_lo : (Real.log N) ^ (8 * K + 2 * m + 8) ≤ (q : ℝ))
    (hq_hi : (q : ℝ) * (Real.log N) ^ (8 * K + 2 * m + 8) ≤ N ^ 2)
    (hcop : IsCoprime a (q : ℤ)) :
    let U : ℝ := (Real.log N) ^ K
    let f : ℕ → ℂ := fun n ↦ stdExp ((n : ℝ) ^ 2 * ((a : ℝ) / q) + (n : ℝ) * β)
    ‖ArithmeticFunction.vaughanSumTypeII U U N f‖ ≤ 90000 * N / (Real.log N) ^ m := by
  intro U f
  set L : ℝ := Real.log N
  have hL_pos : 0 < L := by linarith
  have hU1 : 1 ≤ U := one_le_pow₀ (by linarith)
  have hN1 : 1 ≤ N := (one_le_pow₀ (by linarith)).trans hN_pow
  have hU2_lt_N : U * U < N := by
    have hU2L : U * U * L ≤ N := by
      calc U * U * L = L ^ (2 * K + 1) := by dsimp [U]; rw [← pow_add, two_mul, pow_succ]
        _ ≤ L ^ (8 * K + 2 * m + 8) := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ N := hN_pow
    nlinarith [show 0 < U * U by positivity]
  have hU_lt_NU : U < N / U := (lt_div_iff₀ (by positivity)).mpr hU2_lt_N
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two_and_lt_one.1
  have hlog2_pos : 0 < Real.log 2 := by linarith
  set J : ℕ := ⌊L / Real.log 2⌋₊ + 1
  set bnd : ℕ → ℕ := fun j ↦ ⌊min ((2 : ℝ) ^ j * U) (N / U)⌋₊
  have hmono : ∀ j < J, bnd j ≤ bnd (j + 1) := fun j _ ↦
    Nat.floor_mono (min_le_min_right _
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity)))
  have hbnd0 : bnd 0 = ⌊U⌋₊ := by simp only [bnd, pow_zero, one_mul, min_eq_left hU_lt_NU.le]
  have hbndJ : bnd J = ⌊N / U⌋₊ := by
    have hlog_lt : L < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      have hmul := mul_lt_mul_of_pos_right
        (by dsimp [J]; push_cast; exact Nat.lt_floor_add_one _ : L / Real.log 2 < J) hlog2_pos
      rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
    have hN_lt_2J : N < (2 : ℝ) ^ J := by
      rw [← Real.exp_log (zero_lt_one.trans_le hN1)]
      exact (Real.lt_log_iff_exp_lt (by positivity)).mp hlog_lt
    simp only [bnd, min_eq_right ((div_le_self (by positivity) hU1).trans
      (hN_lt_2J.le.trans (le_mul_of_one_le_right (by positivity) hU1)))]
  have hJ_le : (J : ℝ) ≤ 3 * L := by
    have hfl := Nat.floor_le (div_nonneg hL_pos.le hlog2_pos.le)
    have hdiv : L / Real.log 2 ≤ 2 * L := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith [hlog2_gt, hL_pos]
    dsimp [J]; push_cast; linarith
  set F : ℕ → ℂ := fun m₁ ↦ (ArithmeticFunction.vaughanWeightB U m₁ : ℂ) *
    ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m₁⌋₊, (ArithmeticFunction.vonMangoldt r : ℂ) * f (m₁ * r)
  have hsplit := sum_Ioc_eq_sum_range_Ioc bnd J hmono F
  rw [hbnd0, hbndJ] at hsplit
  rw [ArithmeticFunction.vaughanSumTypeII_eq_sum_mul]
  change ‖∑ m₁ ∈ Finset.Ioc ⌊U⌋₊ ⌊N / U⌋₊, F m₁‖ ≤ _
  rw [hsplit]
  have hblock : ∀ j ∈ Finset.range J,
      ‖∑ m₁ ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m₁‖ ≤ 30000 * N / L ^ (m + 1) := by
    intro j _
    set M : ℝ := (2 : ℝ) ^ j * U
    by_cases hM_lt : M < N / U
    · rw [show bnd j = ⌊M⌋₊ by simp only [bnd, M, min_eq_left hM_lt.le],
        show bnd (j + 1) = ⌊min (2 * M) (N / U)⌋₊ by simp only [bnd, M, pow_succ', mul_assoc]]
      exact norm_dyadic_block_typeII_quad_le hK hm hlog4 hN_pow hq_lo hq_hi hcop
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)) hM_lt
    · push Not at hM_lt
      have heq : bnd j = bnd (j + 1) := by
        simp only [bnd, M] at hM_lt ⊢
        rw [min_eq_right hM_lt, min_eq_right (hM_lt.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity)))]
      rw [heq, Finset.Ioc_self, Finset.sum_empty, norm_zero]
      positivity
  calc ‖∑ j ∈ Finset.range J, ∑ m₁ ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m₁‖
      ≤ ∑ j ∈ Finset.range J, ‖∑ m₁ ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m₁‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range J, (30000 * N / L ^ (m + 1)) := Finset.sum_le_sum hblock
    _ = (J : ℝ) * (30000 * N / L ^ (m + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (3 * L) * (30000 * N / L ^ (m + 1)) := mul_le_mul_of_nonneg_right hJ_le (by positivity)
    _ = 90000 * N / L ^ m := by
        have hL_ne : L ≠ 0 := hL_pos.ne'; rw [pow_succ]; field_simp; ring

/-- **Hua's Linear-Shifted Quadratic Prime-Power Exponential Sum Estimate**:
for every $E > 0$, there exist $\sigma > 0$, $C > 0$, and $N_0 \ge 3$ such that for all
$N \ge N_0$, all coprime $a \in \mathbb{Z}$ and $q \ge 1$ with
$(\log N)^\sigma \le q \le N^2 (\log N)^{-\sigma}$, and every linear shift $\beta \in \mathbb{R}$,
$\bigl|\sum_{1 \le n \le N} \Lambda(n)\,e(n^2 a / q + n \beta)\bigr| \le C N (\log N)^{-E}$. -/
theorem exists_primeSquareExpSum_bound (E : ℝ) (hE : 0 < E) :
    ∃ (σ C N₀ : ℝ), 0 < σ ∧ 0 < C ∧ 3 ≤ N₀ ∧
      ∀ {N : ℝ} {q : ℕ} {a : ℤ} (β : ℝ),
        N₀ ≤ N → IsCoprime a (q : ℤ) →
        (Real.log N) ^ σ ≤ (q : ℝ) → (q : ℝ) ≤ N ^ 2 * (Real.log N) ^ (-σ) →
        ‖primeSquareExpSum N ((a : ℝ) / q) β‖ ≤ C * N / (Real.log N) ^ E := by
  set m : ℕ := Nat.ceil E + 1
  set K : ℕ := 8 * m + 60
  set M : ℕ := 8 * K + 2 * m + 8
  set M' : ℕ := 2 * M + 2
  set σ : ℝ := (M : ℝ)
  set N₀ : ℝ := Real.exp (max 4 ((2 * (M' : ℝ)) ^ M'))
  have hm_pos : 1 ≤ m := by
    have : 1 ≤ Nat.ceil E := Nat.ceil_pos.mpr hE
    dsimp [m]; omega
  have hσ_pos : 0 < σ := by dsimp [σ, M]; positivity
  have hN₀_ge3 : 3 ≤ N₀ :=
    (by linarith [Real.add_one_le_exp (4 : ℝ)] : (3 : ℝ) ≤ Real.exp 4).trans
      (Real.exp_le_exp.mpr (le_max_left _ _))
  refine ⟨σ, 90900, N₀, hσ_pos, by norm_num, hN₀_ge3, ?_⟩
  intro N q a β hN hcop hq_lo hq_hi
  have hN1 : 1 ≤ N := by linarith
  have hlog_ge : max 4 ((2 * (M' : ℝ)) ^ M') ≤ Real.log N :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hN
  have hlog4 : 4 ≤ Real.log N := (le_max_left _ _).trans hlog_ge
  have hrpow_half := log_pow_le_rpow_half hN1 (by dsimp [M']; omega)
    ((le_max_right _ _).trans hlog_ge)
  have hN_pow : (Real.log N) ^ M ≤ N :=
    (pow_le_pow_right₀ (by linarith) (by dsimp [M']; omega)).trans
      (hrpow_half.trans (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 2 : ℝ) ≤ 1)))
  have hq_lo' : (Real.log N) ^ M ≤ (q : ℝ) := by rwa [← Real.rpow_natCast]
  have hq_hi' : (q : ℝ) * (Real.log N) ^ M ≤ N ^ 2 := by
    have hpos_rpow : 0 < (Real.log N) ^ σ := Real.rpow_pos_of_pos (by linarith) σ
    rw [Real.rpow_neg (by linarith)] at hq_hi
    have hmul := (le_div_iff₀' hpos_rpow).mp (by simpa [div_eq_mul_inv] using hq_hi)
    rw [mul_comm, Real.rpow_natCast] at hmul; exact hmul
  set U : ℝ := (Real.log N) ^ K
  have hU1 : 1 ≤ U := one_le_pow₀ (by linarith)
  set f : ℕ → ℂ := fun n ↦ stdExp ((n : ℝ) ^ 2 * ((a : ℝ) / q) + (n : ℝ) * β)
  have htypeI := norm_vaughan_typeI_quad_le β (by dsimp [K]; omega) hm_pos hlog4
    hN_pow hq_lo' hq_hi' hcop
  have htypeII := norm_vaughanSumTypeII_quad_le (β := β) le_rfl hm_pos hlog4
    hN_pow hq_lo' hq_hi' hcop
  rw [primeSquareExpSum_def]
  have hv := ArithmeticFunction.sum_Icc_vonMangoldt_mul_eq_vaughan hU1 hU1 hN1 f
  change ‖∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * f n‖ ≤ _
  rw [hv]
  set z₀ : ℂ := ArithmeticFunction.vaughanSumZero U N f
  set z₁ : ℂ := ArithmeticFunction.vaughanSumTypeIOne U U N f
  set z₂ : ℂ := ArithmeticFunction.vaughanSumTypeITwo U N f
  set z₃ : ℂ := ArithmeticFunction.vaughanSumTypeII U U N f
  have htri : ‖z₀ - z₁ + z₂ + z₃‖ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖ + ‖z₃‖ := by
    linarith [norm_add_le (z₀ - z₁ + z₂) z₃, norm_add_le (z₀ - z₁) z₂, norm_sub_le z₀ z₁]
  have hlogE : (Real.log N) ^ E ≤ (Real.log N) ^ m := by
    have hEm : E ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.le_ceil E]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hEm).trans_eq (Real.rpow_natCast _ m)
  have hdiv : 90900 * N / (Real.log N) ^ m ≤ 90900 * N / (Real.log N) ^ E :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) E) hlogE
  have h900 : 900 * N / (Real.log N) ^ m + 90000 * N / (Real.log N) ^ m =
      90900 * N / (Real.log N) ^ m := by ring
  exact htri.trans (by linarith [htypeI, htypeII, h900, hdiv])

/-! ### Additive character detection modulo `W` and arithmetic progression bounds -/

private lemma sum_range_stdExp_sub_div_eq (W n h : ℕ) (hW : 1 ≤ W) :
    ∑ r ∈ Finset.range W, stdExp ((r : ℝ) * ((n : ℝ) - (h : ℝ)) / W) =
      if n % W = h % W then (W : ℂ) else 0 := by
  have hW_posR : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hW_neR : (W : ℝ) ≠ 0 := hW_posR.ne'
  by_cases hmod : n % W = h % W
  · rw [ite_eq_left hmod]
    have hmodZ : (n : ℤ) % (W : ℤ) = (h : ℤ) % (W : ℤ) := by exact_mod_cast hmod
    obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodZ)
    have hsubR : (n : ℝ) - (h : ℝ) = (W : ℝ) * (z : ℝ) := by exact_mod_cast hz
    have h1 : ∀ r ∈ Finset.range W, stdExp ((r : ℝ) * ((n : ℝ) - (h : ℝ)) / W) = 1 := fun r _ ↦ by
      rw [hsubR, show (r : ℝ) * ((W : ℝ) * (z : ℝ)) / W = (((r : ℤ) * z : ℤ) : ℝ) by
        push_cast; field_simp]
      exact stdExp_intCast _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hmod]
    set θ : ℝ := ((n : ℝ) - (h : ℝ)) / W
    set u : ℂ := stdExp θ
    have hu_pow : ∀ r : ℕ, stdExp ((r : ℝ) * ((n : ℝ) - (h : ℝ)) / W) = u ^ r := fun r ↦ by
      rw [show (r : ℝ) * ((n : ℝ) - (h : ℝ)) / W = (r : ℝ) * θ by dsimp [θ]; ring]
      exact stdExp_nat_mul r θ
    have hu_ne1 : u ≠ 1 := by
      intro hu1
      apply hmod
      have hdist0 : Real.distInt θ = 0 := by
        have hle := four_mul_distInt_le_norm_stdExp_sub_one θ
        have hnorm0 : ‖u - 1‖ = 0 := by rw [hu1, sub_self, norm_zero]
        linarith [Real.distInt_nonneg θ]
      obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp hdist0
      have hmulR : (n : ℝ) - (h : ℝ) = (m : ℝ) * (W : ℝ) := by
        dsimp [θ] at hm
        exact (div_eq_iff hW_neR).mp hm
      have hmulZ : (n : ℤ) - (h : ℤ) = m * (W : ℤ) := by exact_mod_cast hmulR
      have hdvdZ : (W : ℤ) ∣ (n : ℤ) - (h : ℤ) := ⟨m, by linarith⟩
      have hmodZ : (n : ℤ) % (W : ℤ) = (h : ℤ) % (W : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvdZ)
      exact_mod_cast hmodZ
    have huW : u ^ W = 1 := by
      dsimp [u]
      rw [← stdExp_nat_mul W θ, show (W : ℝ) * θ = (((n : ℤ) - (h : ℤ) : ℤ) : ℝ) by
        dsimp [θ]; push_cast; field_simp]
      exact stdExp_intCast _
    simp_rw [hu_pow]
    rw [geom_sum_eq hu_ne1, huW, sub_self, zero_div]

private lemma exists_vonMangoldt_ap_unweighted_bound (E : ℝ) (hE : 0 < E) :
    ∃ (σ C X₀ : ℝ), 0 < σ ∧ 0 < C ∧ 3 ≤ X₀ ∧
      ∀ {X : ℝ} {W q : ℕ} {a : ℤ} (h : ℕ),
        X₀ ≤ X → 1 ≤ W → IsCoprime a (q : ℤ) →
        (Real.log X) ^ σ ≤ (q : ℝ) → (q : ℝ) ≤ X ^ 2 * (Real.log X) ^ (-σ) →
        ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ n % W = h % W),
            (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q)‖ ≤
          C * X / (Real.log X) ^ E := by
  obtain ⟨σ, C, X₀, hσ, hC, hX₀, hbound⟩ := exists_primeSquareExpSum_bound E hE
  refine ⟨σ, C, X₀, hσ, hC, hX₀, ?_⟩
  intro X W q a h hX hW hcop hq_lo hq_hi
  have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hW_neC : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hW)
  set S_ap : ℂ := ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ n % W = h % W),
    (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q)
  have hW_mul : (W : ℂ) * S_ap =
      ∑ r ∈ Finset.range W,
        stdExp (-(r : ℝ) * (h : ℝ) / W) *
          primeSquareExpSum X ((a : ℝ) / q) ((r : ℝ) / W) := by
    dsimp [S_ap]
    rw [Finset.sum_filter, Finset.mul_sum]
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (W : ℂ) * (if n % W = h % W then
            (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q) else 0) =
          ∑ r ∈ Finset.range W,
            stdExp (-(r : ℝ) * (h : ℝ) / W) *
              ((ArithmeticFunction.vonMangoldt n : ℂ) *
                stdExp ((n : ℝ) ^ 2 * ((a : ℝ) / q) + (n : ℝ) * ((r : ℝ) / W))) := by
      intro n _
      have horth := sum_range_stdExp_sub_div_eq W n h hW
      have hlhs : (W : ℂ) * (if n % W = h % W then
            (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q) else 0) =
          (if n % W = h % W then (W : ℂ) else 0) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q)) := by
        split_ifs <;> ring
      rw [hlhs, ← horth, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hexp : stdExp ((r : ℝ) * ((n : ℝ) - (h : ℝ)) / W) * stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q) =
          stdExp (-(r : ℝ) * (h : ℝ) / W) *
            stdExp ((n : ℝ) ^ 2 * ((a : ℝ) / q) + (n : ℝ) * ((r : ℝ) / W)) := by
        rw [← stdExp_add, ← stdExp_add]; congr 1; ring
      calc stdExp ((r : ℝ) * ((n : ℝ) - (h : ℝ)) / W) *
              ((ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q))
          = (ArithmeticFunction.vonMangoldt n : ℂ) *
              (stdExp ((r : ℝ) * ((n : ℝ) - (h : ℝ)) / W) *
                stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q)) := by
            ring
        _ = stdExp (-(r : ℝ) * (h : ℝ) / W) *
              ((ArithmeticFunction.vonMangoldt n : ℂ) *
                stdExp ((n : ℝ) ^ 2 * ((a : ℝ) / q) + (n : ℝ) * ((r : ℝ) / W))) := by
            rw [hexp]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum, ← primeSquareExpSum_def]
  have hnorm_W : (W : ℝ) * ‖S_ap‖ ≤ (W : ℝ) * (C * X / (Real.log X) ^ E) := by
    calc (W : ℝ) * ‖S_ap‖ = ‖(W : ℂ) * S_ap‖ := by rw [norm_mul, Complex.norm_natCast]
      _ ≤ ∑ r ∈ Finset.range W,
            ‖stdExp (-(r : ℝ) * (h : ℝ) / W) *
              primeSquareExpSum X ((a : ℝ) / q) ((r : ℝ) / W)‖ := by
          rw [hW_mul]; exact norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range W, (C * X / (Real.log X) ^ E) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, norm_stdExp, one_mul]
          exact hbound ((r : ℝ) / W) hX hcop hq_lo hq_hi
      _ = (W : ℝ) * (C * X / (Real.log X) ^ E) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hnorm_W hW_pos

/-- **Hua's von Mangoldt Quadratic Exponential Sum Estimate in Arithmetic Progressions**:
for every $A > 0$ and $B > 0$, there exist $\sigma > 0$, $C > 0$, and $X_0 \ge 3$ such that
for all $X \ge X_0$, $1 \le W \le (\log X)^B$, $h \in \mathbb{N}$, and coprime $a \in \mathbb{Z}$,
$q \in \mathbb{N}$ with $(\log X)^\sigma \le q \le X^2 (\log X)^{-\sigma}$,
$\bigl|\sum_{1 \le n \le X,\, n \equiv h \pmod W} \Lambda(n)\,e(a n^2 / q)\bigr|
\le C X / (W (\log X)^A)$. -/
theorem exists_vonMangoldt_primeSquareExpSum_ap_bound (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ (σ C X₀ : ℝ), 0 < σ ∧ 0 < C ∧ 3 ≤ X₀ ∧
      ∀ {X : ℝ} {W q : ℕ} {a : ℤ} (h : ℕ),
        X₀ ≤ X → 1 ≤ W → (W : ℝ) ≤ (Real.log X) ^ B → IsCoprime a (q : ℤ) →
        (Real.log X) ^ σ ≤ (q : ℝ) → (q : ℝ) ≤ X ^ 2 * (Real.log X) ^ (-σ) →
        ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ n % W = h % W),
            (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q)‖ ≤
          C * X / ((W : ℝ) * (Real.log X) ^ A) := by
  obtain ⟨σ, C, X₀, hσ, hC, hX₀, hbound⟩ :=
    exists_vonMangoldt_ap_unweighted_bound (A + B) (add_pos hA hB)
  refine ⟨σ, C, X₀, hσ, hC, hX₀, ?_⟩
  intro X W q a h hX hW hWB hcop hq_lo hq_hi
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hAB : (W : ℝ) * (Real.log X) ^ A ≤ (Real.log X) ^ (A + B) := by
    rw [Real.rpow_add hlog_pos, mul_comm ((Real.log X) ^ A)]
    exact mul_le_mul_of_nonneg_right hWB (Real.rpow_nonneg hlog_pos.le A)
  exact (hbound h hX hW hcop hq_lo hq_hi).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hAB)

/-! ### Higher prime powers, discrete Abel summation, and Hua's prime estimate -/

private lemma sum_vonMangoldt_not_prime_le {X : ℝ} (hX : 3 ≤ X) :
    ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ ¬Nat.Prime n), ArithmeticFunction.vonMangoldt n ≤
      4 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two_and_lt_one.1
  set S_np := (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ ¬Nat.Prime n ∧ IsPrimePow n)
  have hsupp : ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ ¬Nat.Prime n),
        ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S_np, ArithmeticFunction.vonMangoldt n := by
    refine (Finset.sum_subset (fun n hn ↦ ?_) (fun n hn hnot ↦ ?_)).symm
    · simp only [S_np, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · simp only [S_np, Finset.mem_filter] at hn hnot
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun hpp ↦ hnot ⟨hn.1, hn.2, hpp⟩
  rw [hsupp]
  set P_max : ℕ := ⌊X ^ (1 / 2 : ℝ)⌋₊
  set K_max : ℕ := 2 * ⌊Real.log X⌋₊ + 2
  set Grid := Finset.Icc 2 P_max ×ˢ Finset.Icc 2 K_max
  have hsurj : S_np ⊆ Grid.image (fun pk : ℕ × ℕ ↦ pk.1 ^ pk.2) := by
    intro n hn
    simp only [S_np, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨_, hnX⟩, hnotp, hpp⟩ := hn
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := hpp
    have hp_prime : Nat.Prime p := hp.nat_prime
    have hk2 : 2 ≤ k := by
      by_contra! hk1
      have hk_eq : k = 1 := by omega
      subst hk_eq; simp [hp_prime] at hnotp
    have hnR : ((p ^ k : ℕ) : ℝ) ≤ X := (Nat.cast_le.mpr hnX).trans (Nat.floor_le hX_pos.le)
    have hp2_le : (p : ℝ) ^ 2 ≤ X := by
      have hp_ge1 : 1 ≤ p := hp_prime.one_lt.le
      have hpk : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp_ge1 hk2
      exact (by exact_mod_cast hpk : (p : ℝ) ^ 2 ≤ ((p ^ k : ℕ) : ℝ)).trans hnR
    have hp_le_half : (p : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
      have hsq : X = (X ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      rw [hsq] at hp2_le
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hp2_le
    have hp_grid : p ∈ Finset.Icc 2 P_max :=
      Finset.mem_Icc.mpr ⟨hp_prime.two_le, Nat.le_floor hp_le_half⟩
    have h2k_le : (2 : ℝ) ^ k ≤ X := by
      have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_prime.two_le k
      exact (by exact_mod_cast h2p : (2 : ℝ) ^ k ≤ ((p ^ k : ℕ) : ℝ)).trans hnR
    have hk_log : (k : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity) h2k_le
      rwa [Real.log_pow] at this
    have hk_le : k ≤ K_max := by
      have hkR : (k : ℝ) < 2 * Real.log X := by nlinarith [hlog2_gt, hlogX_pos]
      have hfl : Real.log X < (⌊Real.log X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_lt : (k : ℝ) < (K_max : ℝ) := by dsimp [K_max]; push_cast; linarith
      exact_mod_cast hk_lt.le
    exact Finset.mem_image.mpr ⟨(p, k),
      Finset.mem_product.mpr ⟨hp_grid, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
  have hcard_S : (S_np.card : ℝ) ≤ 4 * X ^ (1 / 2 : ℝ) * Real.log X := by
    have hc1 : S_np.card ≤ P_max * K_max := by
      calc S_np.card ≤ (Grid.image (fun pk : ℕ × ℕ ↦ pk.1 ^ pk.2)).card :=
            Finset.card_le_card hsurj
        _ ≤ Grid.card := Finset.card_image_le
        _ = (P_max + 1 - 2) * (K_max + 1 - 2) := by
            simp only [Grid, Finset.card_product, Nat.card_Icc]
        _ ≤ P_max * K_max := Nat.mul_le_mul (by omega) (by omega)
    have hP_le : (P_max : ℝ) ≤ X ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
    have hlog1 : (1 : ℝ) ≤ Real.log X := by
      have hexp1 : Real.exp 1 ≤ 3 := by
        have hlt6 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
        have hinv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          calc (1 / 3 : ℝ) ≤ (5 / 6 : ℝ) ^ 6 := by norm_num
            _ ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 6 := pow_le_pow_left₀ (by norm_num) hlt6 6
            _ = Real.exp (6 * (-(1 / 6 : ℝ))) := (Real.exp_nat_mul _ 6).symm
            _ = Real.exp (-1) := by norm_num
        rw [Real.exp_neg] at hinv
        have hpos : 0 < Real.exp 1 := Real.exp_pos 1
        have hm := mul_le_mul_of_nonneg_right hinv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hpos.le)
        have hcan : (Real.exp 1)⁻¹ * (3 * Real.exp 1) = 3 := by field_simp [hpos.ne']
        linarith
      exact (Real.le_log_iff_exp_le hX_pos).mpr (hexp1.trans hX)
    have hK_le : (K_max : ℝ) ≤ 4 * Real.log X := by
      have hfl : (⌊Real.log X⌋₊ : ℝ) ≤ Real.log X := Nat.floor_le hlogX_pos.le
      dsimp [K_max]; push_cast; linarith
    calc (S_np.card : ℝ) ≤ (P_max : ℝ) * (K_max : ℝ) := by exact_mod_cast hc1
      _ ≤ X ^ (1 / 2 : ℝ) * (4 * Real.log X) :=
          mul_le_mul hP_le hK_le (Nat.cast_nonneg _) (by positivity)
      _ = 4 * X ^ (1 / 2 : ℝ) * Real.log X := by ring
  calc ∑ n ∈ S_np, ArithmeticFunction.vonMangoldt n
      ≤ ∑ _n ∈ S_np, Real.log X := Finset.sum_le_sum fun n hn ↦ by
        simp only [S_np, Finset.mem_filter, Finset.mem_Icc] at hn
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
          (Nat.cast_pos.mpr hn.1.1) ((Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le hX_pos.le)))
    _ = (S_np.card : ℝ) * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * X ^ (1 / 2 : ℝ) * Real.log X) * Real.log X :=
        mul_le_mul_of_nonneg_right hcard_S hlogX_pos.le
    _ = 4 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by ring

private lemma exists_log_prime_ap_unweighted_bound (E : ℝ) (hE : 0 < E) :
    ∃ (σ C X₀ : ℝ), 0 < σ ∧ 0 < C ∧ 3 ≤ X₀ ∧
      ∀ {X : ℝ} {W q : ℕ} {a : ℤ} (h : ℕ),
        X₀ ≤ X → 1 ≤ W → IsCoprime a (q : ℤ) →
        (Real.log X) ^ σ ≤ (q : ℝ) → (q : ℝ) ≤ X ^ 2 * (Real.log X) ^ (-σ) →
        ‖∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ Nat.Prime p ∧ p % W = h % W),
            (Real.log p : ℂ) * stdExp ((a : ℝ) * (p : ℝ) ^ 2 / q)‖ ≤
          C * X / (Real.log X) ^ E := by
  obtain ⟨σ, C₁, X₁, hσ, hC₁, hX₁, hvon⟩ := exists_vonMangoldt_ap_unweighted_bound E hE
  set m : ℕ := Nat.ceil E + 4
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  set X₀ : ℝ := max X₁ (Real.exp ((2 * (m : ℝ)) ^ m))
  have hX₀_ge3 : 3 ≤ X₀ := hX₁.trans (le_max_left _ _)
  refine ⟨σ, C₁ + 4, X₀, hσ, by linarith, hX₀_ge3, ?_⟩
  intro X W q a h hX hW hcop hq_lo hq_hi
  have hX_ge_X₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX_ge3 : 3 ≤ X := hX₁.trans hX_ge_X₁
  have hX1 : 1 ≤ X := by linarith
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog_m : (2 * (m : ℝ)) ^ m ≤ Real.log X :=
    (Real.le_log_iff_exp_le (by linarith)).mpr ((le_max_right _ _).trans hX)
  have hrpow := log_pow_le_rpow_half hX1 hm1 hlog_m
  set S_all := (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ n % W = h % W)
  set S_pr := (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ Nat.Prime p ∧ p % W = h % W)
  set S_np := (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ ¬Nat.Prime n ∧ n % W = h % W)
  have hpart : S_all = S_pr ∪ S_np := by
    ext n; simp only [S_all, S_pr, S_np, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S_pr S_np := Finset.disjoint_left.mpr fun n h1 h2 ↦
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hpr_eq : ∑ p ∈ S_pr, (Real.log p : ℂ) * stdExp ((a : ℝ) * (p : ℝ) ^ 2 / q) =
      ∑ p ∈ S_pr, (ArithmeticFunction.vonMangoldt p : ℂ) * stdExp ((a : ℝ) * (p : ℝ) ^ 2 / q) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1]
  have hdiff_eq : ∑ p ∈ S_pr, (Real.log p : ℂ) * stdExp ((a : ℝ) * (p : ℝ) ^ 2 / q) =
      (∑ n ∈ S_all,
        (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q)) -
      (∑ n ∈ S_np,
        (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q)) := by
    rw [hpr_eq, hpart, Finset.sum_union hdisj]; ring
  have hnp_norm : ‖∑ n ∈ S_np,
      (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q)‖ ≤
      4 * X / (Real.log X) ^ E := by
    have hsub : S_np ⊆ (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ ¬Nat.Prime n) := fun n hn ↦ by
      simp only [S_np, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    have h1 : ‖∑ n ∈ S_np,
        (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((a : ℝ) * (n : ℝ) ^ 2 / q)‖ ≤
        4 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg).trans
            (sum_vonMangoldt_not_prime_le hX_ge3))
      rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    refine h1.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos E)]
    have h2m_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1; linarith
    have hlog1 : 1 ≤ Real.log X := (one_le_pow₀ h2m_ge1).trans hlog_m
    have hlog_pow : (Real.log X) ^ 2 * (Real.log X) ^ E ≤ (Real.log X) ^ (m - 1) := by
      have hEm : 2 + E ≤ ((m - 1 : ℕ) : ℝ) := by
        have hm_sub : m - 1 = Nat.ceil E + 3 := rfl
        rw [hm_sub]; push_cast; linarith [Nat.le_ceil E]
      calc (Real.log X) ^ 2 * (Real.log X) ^ E
          = (Real.log X) ^ ((2 : ℝ) + E) := by
            rw [Real.rpow_add hlog_pos, show (Real.log X) ^ (2 : ℝ) = (Real.log X) ^ 2 by norm_cast]
        _ ≤ (Real.log X) ^ ((m - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog1 hEm
        _ = (Real.log X) ^ (m - 1) := Real.rpow_natCast _ _
    have hX_sq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc 4 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ E
        = 4 * X ^ (1 / 2 : ℝ) * ((Real.log X) ^ 2 * (Real.log X) ^ E) := by ring
      _ ≤ 4 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ (m - 1) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ ≤ 4 * X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = 4 * X := by rw [mul_assoc, hX_sq]
  rw [hdiff_eq]
  have hmain := hvon h hX_ge_X₁ hW hcop hq_lo hq_hi
  calc ‖_ - _‖ ≤ ‖∑ n ∈ S_all, _‖ + ‖∑ n ∈ S_np, _‖ := norm_sub_le _ _
    _ ≤ C₁ * X / (Real.log X) ^ E + 4 * X / (Real.log X) ^ E := add_le_add hmain hnp_norm
    _ = (C₁ + 4) * X / (Real.log X) ^ E := by ring

private lemma inv_log_telescoping (a d : ℕ) :
    (1 / Real.log a : ℝ) = 1 / Real.log ((a + d : ℕ) : ℝ) +
      ∑ j ∈ Finset.Ico a (a + d), (1 / Real.log j - 1 / Real.log ((j + 1 : ℕ) : ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right a d)]
    linarith

private lemma abel_inv_log_sum_eq (M₀ M : ℕ) (g : ℕ → ℂ) :
    ∑ k ∈ Finset.Ioc M₀ M, ((1 / Real.log k : ℝ) : ℂ) * g k =
      ((1 / Real.log M : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc M₀ M, g k) +
        ∑ j ∈ Finset.Ico (M₀ + 1) M,
          ((1 / Real.log j - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ k ∈ Finset.Ioc M₀ j, g k := by
  have htele : ∀ k ∈ Finset.Ioc M₀ M,
      (1 / Real.log k : ℝ) = 1 / Real.log M +
        ∑ j ∈ Finset.Ico k M, (1 / Real.log j - 1 / Real.log ((j + 1 : ℕ) : ℝ)) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ioc.mp hk).2
    exact inv_log_telescoping k d
  have hterm : ∀ k ∈ Finset.Ioc M₀ M,
      ((1 / Real.log k : ℝ) : ℂ) * g k =
        ((1 / Real.log M : ℝ) : ℂ) * g k +
          ∑ j ∈ Finset.Ico (M₀ + 1) M,
            if k ≤ j then ((1 / Real.log j - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * g k
            else 0 := by
    intro k hk
    have hk_mem := Finset.mem_Ioc.mp hk
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Ico (M₀ + 1) M).filter (k ≤ ·) = Finset.Ico k M := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt, ← Finset.sum_mul, ← Complex.ofReal_sum, ← add_mul, ← Complex.ofReal_add,
      ← htele k hk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_mem := Finset.mem_Ico.mp hj
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Ioc M₀ M).filter (· ≤ j) = Finset.Ioc M₀ j := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
  rw [hfilt, Finset.mul_sum]

private lemma exists_prime_ap_unweighted_bound (E : ℝ) (hE : 0 < E) :
    ∃ (σ C X₀ : ℝ), 0 < σ ∧ 0 < C ∧ 3 ≤ X₀ ∧
      ∀ {X : ℝ} {W q : ℕ} {a : ℤ} (h : ℕ),
        X₀ ≤ X → 1 ≤ W → IsCoprime a (q : ℤ) →
        (Real.log X) ^ σ ≤ (q : ℝ) → (q : ℝ) ≤ X ^ 2 * (Real.log X) ^ (-σ) →
        ‖∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ Nat.Prime p ∧ p % W = h % W),
            stdExp ((a : ℝ) * (p : ℝ) ^ 2 / q)‖ ≤
          C * X / (Real.log X) ^ E := by
  obtain ⟨σ₁, C₁, X₁, hσ₁, hC₁, hX₁, hlogp⟩ := exists_log_prime_ap_unweighted_bound E hE
  set m : ℕ := Nat.ceil E + 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  set σ : ℝ := σ₁ + 2 * (m : ℝ)
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  set X₀ : ℝ := max (X₁ ^ 2) (Real.exp ((2 * (m : ℝ)) ^ m))
  have hX₀_ge3 : 3 ≤ X₀ := (by nlinarith : 3 ≤ X₁ ^ 2).trans (le_max_left _ _)
  set C : ℝ := 1 + 8 * C₁ * 2 ^ E
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨σ, C, X₀, hσ_pos, hC_pos, hX₀_ge3, ?_⟩
  intro X W q a h hX hW hcop hq_lo hq_hi
  have hX_ge_X12 : X₁ ^ 2 ≤ X := (le_max_left _ _).trans hX
  have hX_ge3 : 3 ≤ X := hX₀_ge3.trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_ge : (2 * (m : ℝ)) ^ m ≤ Real.log X :=
    (Real.le_log_iff_exp_le hX_pos).mpr ((le_max_right _ _).trans hX)
  have hlogX_ge4 : 4 ≤ Real.log X := by
    have hm2 : 2 ≤ m := by dsimp [m]; omega
    have hm2R : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
    have h4 : (4 : ℝ) ≤ (2 * (m : ℝ)) ^ m := by
      calc (4 : ℝ) ≤ 2 * (m : ℝ) := by linarith
        _ = (2 * (m : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (2 * (m : ℝ)) ^ m := pow_le_pow_right₀ (by linarith) hm1
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hrpow := log_pow_le_rpow_half hX1 hm1 hlogX_ge
  set t₀ : ℝ := X / (Real.log X) ^ (m - 1)
  have ht₀_ge_sqrt : X ^ (1 / 2 : ℝ) ≤ t₀ := by
    dsimp [t₀]
    rw [le_div_iff₀ (by positivity)]
    calc X ^ (1 / 2 : ℝ) * (Real.log X) ^ (m - 1)
        ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = X := by rw [← Real.rpow_add hX_pos]; norm_num
  have hX₁_le_sqrt : X₁ ≤ X ^ (1 / 2 : ℝ) := by
    have hsq : X₁ ^ 2 ≤ (X ^ (1 / 2 : ℝ)) ^ 2 := by
      rwa [← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hX_pos.le,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have ht₀_ge_X₁ : X₁ ≤ t₀ := hX₁_le_sqrt.trans ht₀_ge_sqrt
  have ht₀_le_X : t₀ ≤ X := div_le_self hX_pos.le (one_le_pow₀ (by linarith))
  have ht_bound : ∀ {t : ℝ}, t₀ ≤ t → t ≤ X →
      ‖∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p ↦ Nat.Prime p ∧ p % W = h % W),
          (Real.log p : ℂ) * stdExp ((a : ℝ) * (p : ℝ) ^ 2 / q)‖ ≤
        C₁ * 2 ^ E * X / (Real.log X) ^ E := by
    intro t ht_lo ht_hi
    have ht_ge_X₁ : X₁ ≤ t := ht₀_ge_X₁.trans ht_lo
    have ht_pos : 0 < t := by linarith
    have hlog_t_ge : (1 / 2 : ℝ) * Real.log X ≤ Real.log t := by
      have h1 : Real.log (X ^ (1 / 2 : ℝ)) ≤ Real.log t :=
        Real.log_le_log (by positivity) (ht₀_ge_sqrt.trans ht_lo)
      rwa [Real.log_rpow hX_pos] at h1
    have hlog_t_pos : 0 < Real.log t := by linarith
    have hlog_t_le : Real.log t ≤ Real.log X := Real.log_le_log ht_pos ht_hi
    have hqt_lo : (Real.log t) ^ σ₁ ≤ (q : ℝ) := by
      have h1 : (Real.log t) ^ σ₁ ≤ (Real.log X) ^ σ₁ :=
        Real.rpow_le_rpow hlog_t_pos.le hlog_t_le hσ₁.le
      have h2 : (Real.log X) ^ σ₁ ≤ (Real.log X) ^ σ :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by dsimp [σ]; linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
      exact (h1.trans h2).trans hq_lo
    have hqt_hi : (q : ℝ) ≤ t ^ 2 * (Real.log t) ^ (-σ₁) := by
      have hpos1 : 0 < (Real.log t) ^ σ₁ := Real.rpow_pos_of_pos hlog_t_pos σ₁
      have hposX : 0 < (Real.log X) ^ σ := Real.rpow_pos_of_pos hlogX_pos σ
      rw [Real.rpow_neg hlog_t_pos.le, ← div_eq_mul_inv, le_div_iff₀ hpos1]
      rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv] at hq_hi
      have hqX := (le_div_iff₀ hposX).mp hq_hi
      have ht2_ge : X ^ 2 / (Real.log X) ^ (2 * (m - 1)) ≤ t ^ 2 := by
        have ht02 : t₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht_lo 2
        dsimp [t₀] at ht02
        rwa [div_pow, ← pow_mul, mul_comm _ 2] at ht02
      have hσ_decomp : (Real.log X) ^ (2 * (m - 1)) * (Real.log t) ^ σ₁ ≤ (Real.log X) ^ σ := by
        calc (Real.log X) ^ (2 * (m - 1)) * (Real.log t) ^ σ₁
            ≤ (Real.log X) ^ (2 * m) * (Real.log X) ^ σ₁ :=
              mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega))
                (Real.rpow_le_rpow hlog_t_pos.le hlog_t_le hσ₁.le) (by positivity) (by positivity)
          _ = (Real.log X) ^ σ := by
              dsimp [σ]
              rw [Real.rpow_add hlogX_pos, mul_comm ((Real.log X) ^ σ₁)]
              congr 1; exact_mod_cast (Real.rpow_natCast (Real.log X) (2 * m)).symm
      have hmul1 : (q : ℝ) * ((Real.log X) ^ (2 * (m - 1)) * (Real.log t) ^ σ₁) ≤ X ^ 2 :=
        (mul_le_mul_of_nonneg_left hσ_decomp (Nat.cast_nonneg q)).trans hqX
      have hdiv_le : (q : ℝ) * (Real.log t) ^ σ₁ ≤ X ^ 2 / (Real.log X) ^ (2 * (m - 1)) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      exact hdiv_le.trans ht2_ge
    have hmain := hlogp h ht_ge_X₁ hW hcop hqt_lo hqt_hi
    have hlogE_ge : (Real.log X) ^ E / 2 ^ E ≤ (Real.log t) ^ E := by
      have hdiv2 : Real.log X / 2 ≤ Real.log t := by linarith
      calc (Real.log X) ^ E / 2 ^ E
          = (Real.log X / 2) ^ E := (Real.div_rpow hlogX_pos.le zero_le_two E).symm
        _ ≤ (Real.log t) ^ E := Real.rpow_le_rpow (by positivity) hdiv2 hE.le
    calc ‖_‖ ≤ C₁ * t / (Real.log t) ^ E := hmain
      _ ≤ C₁ * X / ((Real.log X) ^ E / 2 ^ E) :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity) hlogE_ge
      _ = C₁ * 2 ^ E * X / (Real.log X) ^ E := by
          have hposE : (Real.log X) ^ E ≠ 0 := (Real.rpow_pos_of_pos hlogX_pos E).ne'
          have h2E : (2 : ℝ) ^ E ≠ 0 := (Real.rpow_pos_of_pos two_pos E).ne'
          field_simp
  set M₀ : ℕ := ⌊t₀⌋₊
  set M : ℕ := ⌊X⌋₊
  have hM₀_ge3 : 3 ≤ M₀ := Nat.le_floor (hX₁.trans ht₀_ge_X₁)
  have hM₀_le_M : M₀ ≤ M := Nat.floor_mono ht₀_le_X
  set g0 : ℕ → ℂ := fun p ↦
    if Nat.Prime p ∧ p % W = h % W then stdExp ((a : ℝ) * (p : ℝ) ^ 2 / q) else 0
  set gL : ℕ → ℂ := fun p ↦
    if Nat.Prime p ∧ p % W = h % W then (Real.log p : ℂ) * stdExp ((a : ℝ) * (p : ℝ) ^ 2 / q) else 0
  have hfilt_eq : ∑ p ∈ (Finset.Icc 1 M).filter (fun p ↦ Nat.Prime p ∧ p % W = h % W),
      stdExp ((a : ℝ) * (p : ℝ) ^ 2 / q) = ∑ p ∈ Finset.Icc 1 M, g0 p := Finset.sum_filter _ _
  rw [hfilt_eq]
  have hIcc_split : Finset.Icc 1 M = Finset.Icc 1 M₀ ∪ Finset.Ioc M₀ M := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hIcc_disj : Disjoint (Finset.Icc 1 M₀) (Finset.Ioc M₀ M) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hIcc_split, Finset.sum_union hIcc_disj]
  have hshort : ‖∑ p ∈ Finset.Icc 1 M₀, g0 p‖ ≤ X / (Real.log X) ^ E := by
    have h1 : ‖∑ p ∈ Finset.Icc 1 M₀, g0 p‖ ≤ (M₀ : ℝ) := by
      have hcard : ((Finset.Icc 1 M₀).card : ℝ) = M₀ := by
        rw [Nat.card_Icc, show M₀ + 1 - 1 = M₀ by omega]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard])
      dsimp [g0]; split_ifs with hp
      · exact (norm_stdExp _).le
      · simp
    have hM₀_t₀ : (M₀ : ℝ) ≤ t₀ := Nat.floor_le (by positivity)
    have ht₀_le : t₀ ≤ X / (Real.log X) ^ E := by
      dsimp [t₀]
      refine div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hlogX_pos E) ?_
      have hEm : E ≤ ((m - 1 : ℕ) : ℝ) := by
        have hm_sub : m - 1 = Nat.ceil E + 1 := rfl
        rw [hm_sub]; push_cast; linarith [Nat.le_ceil E]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hEm).trans_eq (Real.rpow_natCast _ _)
    exact h1.trans (hM₀_t₀.trans ht₀_le)
  have hg0_eq : ∀ k ∈ Finset.Ioc M₀ M, g0 k = ((1 / Real.log k : ℝ) : ℂ) * gL k := by
    intro k hk
    have hk_ge2 : 2 ≤ k := by rw [Finset.mem_Ioc] at hk; omega
    have hlog_neR : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hk_ge2 : (1 : ℝ) < k)).ne'
    dsimp [g0, gL]; split_ifs with hp
    · rw [← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel hlog_neR,
        Complex.ofReal_one, one_mul]
    · simp
  set B_tail : ℝ := 2 * C₁ * 2 ^ E * X / (Real.log X) ^ E
  have hB_tail_nn : 0 ≤ B_tail := by dsimp [B_tail]; positivity
  have hpartial_gL : ∀ j : ℕ, M₀ < j → j ≤ M →
      ‖∑ k ∈ Finset.Ioc M₀ j, gL k‖ ≤ B_tail := by
    intro j hj1 hj2
    have hsplit_j : ∑ k ∈ Finset.Ioc M₀ j, gL k =
        (∑ k ∈ Finset.Icc 1 j, gL k) - (∑ k ∈ Finset.Icc 1 M₀, gL k) := by
      have hu : Finset.Icc 1 j = Finset.Icc 1 M₀ ∪ Finset.Ioc M₀ j := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hd : Disjoint (Finset.Icc 1 M₀) (Finset.Ioc M₀ j) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hu, Finset.sum_union hd]; ring
    have hj_real : t₀ ≤ (j : ℝ) ∧ (j : ℝ) ≤ X := by
      refine ⟨(Nat.lt_floor_add_one t₀).le.trans (by exact_mod_cast hj1), ?_⟩
      exact (Nat.cast_le.mpr hj2).trans (Nat.floor_le hX_pos.le)
    have h1 : ‖∑ k ∈ Finset.Icc 1 j, gL k‖ ≤ C₁ * 2 ^ E * X / (Real.log X) ^ E := by
      have hfl : ⌊(j : ℝ)⌋₊ = j := Nat.floor_natCast j
      rw [← Finset.sum_filter]
      simpa only [hfl] using ht_bound hj_real.1 hj_real.2
    have h2 : ‖∑ k ∈ Finset.Icc 1 M₀, gL k‖ ≤ C₁ * 2 ^ E * X / (Real.log X) ^ E := by
      rw [← Finset.sum_filter]
      exact ht_bound le_rfl ht₀_le_X
    rw [hsplit_j]
    calc ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
      _ ≤ C₁ * 2 ^ E * X / (Real.log X) ^ E + C₁ * 2 ^ E * X / (Real.log X) ^ E := add_le_add h1 h2
      _ = B_tail := by dsimp [B_tail]; ring
  have hlong : ‖∑ p ∈ Finset.Ioc M₀ M, g0 p‖ ≤
      8 * C₁ * 2 ^ E * X / (Real.log X) ^ E := by
    by_cases hlt : M₀ < M
    · rw [Finset.sum_congr rfl hg0_eq, abel_inv_log_sum_eq M₀ M gL]
      have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
      have hterm1 : ‖((1 / Real.log M : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc M₀ M, gL k‖ ≤
          (1 / Real.log M) * B_tail := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (hpartial_gL M hlt le_rfl) (by positivity)
      have hterm2 : ‖∑ j ∈ Finset.Ico (M₀ + 1) M,
            ((1 / Real.log j - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ k ∈ Finset.Ioc M₀ j, gL k‖ ≤
          (∑ j ∈ Finset.Ico (M₀ + 1) M, (1 / Real.log j - 1 / Real.log ((j + 1 : ℕ) : ℝ))) *
            B_tail := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        rw [Finset.mem_Ico] at hj
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlj : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
        have hlj1 : Real.log (j : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
          Real.log_le_log hj_pos (by exact_mod_cast Nat.le_succ j)
        have hdiff_nn : 0 ≤ 1 / Real.log j - 1 / Real.log ((j + 1 : ℕ) : ℝ) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le hlj hlj1)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_left (hpartial_gL j (by omega) hj.2.le) hdiff_nn
      have htele_val : 1 / Real.log M +
          ∑ j ∈ Finset.Ico (M₀ + 1) M, (1 / Real.log j - 1 / Real.log ((j + 1 : ℕ) : ℝ)) =
          1 / Real.log ((M₀ + 1 : ℕ) : ℝ) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show M₀ + 1 ≤ M by omega)
        rw [hd]
        exact (inv_log_telescoping (M₀ + 1) d).symm
      have hinv_le4 : 1 / Real.log ((M₀ + 1 : ℕ) : ℝ) ≤ 4 := by
        have hlog_ge : (1 / 2 : ℝ) * Real.log X ≤ Real.log ((M₀ + 1 : ℕ) : ℝ) := by
          have ht0_lt : X ^ (1 / 2 : ℝ) ≤ ((M₀ + 1 : ℕ) : ℝ) :=
            ht₀_ge_sqrt.trans (by exact_mod_cast (Nat.lt_floor_add_one t₀).le)
          have h1 := Real.log_le_log (by positivity) ht0_lt
          rwa [Real.log_rpow hX_pos] at h1
        have hlog_ge2 : (2 : ℝ) ≤ Real.log ((M₀ + 1 : ℕ) : ℝ) := by linarith
        exact (one_div_le_one_div_of_le two_pos hlog_ge2).trans (by norm_num)
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (1 / Real.log M) * B_tail +
              (∑ j ∈ Finset.Ico (M₀ + 1) M, (1 / Real.log j - 1 / Real.log ((j + 1 : ℕ) : ℝ))) *
                B_tail := add_le_add hterm1 hterm2
        _ = (1 / Real.log ((M₀ + 1 : ℕ) : ℝ)) * B_tail := by rw [← add_mul, htele_val]
        _ ≤ 4 * B_tail := mul_le_mul_of_nonneg_right hinv_le4 hB_tail_nn
        _ = 8 * C₁ * 2 ^ E * X / (Real.log X) ^ E := by dsimp [B_tail]; ring
    · have heq : M₀ = M := by omega
      rw [heq, Finset.Ioc_self, Finset.sum_empty, norm_zero]
      positivity
  calc ‖(∑ p ∈ Finset.Icc 1 M₀, g0 p) + (∑ p ∈ Finset.Ioc M₀ M, g0 p)‖
      ≤ ‖∑ p ∈ Finset.Icc 1 M₀, g0 p‖ + ‖∑ p ∈ Finset.Ioc M₀ M, g0 p‖ := norm_add_le _ _
    _ ≤ X / (Real.log X) ^ E + 8 * C₁ * 2 ^ E * X / (Real.log X) ^ E := add_le_add hshort hlong
    _ = C * X / (Real.log X) ^ E := by dsimp [C]; ring

/-- **Hua's Quadratic Prime Exponential Sum Estimate in Arithmetic Progressions**:
for every $A > 0$ and $B > 0$, there exist $\sigma > 0$, $C > 0$, and $X_0 \ge 3$ such that
for all $X \ge X_0$, $1 \le W \le (\log X)^B$, $h \in \mathbb{N}$, and coprime $a \in \mathbb{Z}$,
$q \in \mathbb{N}$ with $(\log X)^\sigma \le q \le X^2 (\log X)^{-\sigma}$,
$\bigl|\sum_{p \le X,\, p\text{ prime},\, p \equiv h \pmod W} e(a p^2 / q)\bigr|
\le C X / (W (\log X)^A)$. -/
theorem exists_primeSquareExpSum_ap_bound (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ (σ C X₀ : ℝ), 0 < σ ∧ 0 < C ∧ 3 ≤ X₀ ∧
      ∀ {X : ℝ} {W q : ℕ} {a : ℤ} (h : ℕ),
        X₀ ≤ X → 1 ≤ W → (W : ℝ) ≤ (Real.log X) ^ B → IsCoprime a (q : ℤ) →
        (Real.log X) ^ σ ≤ (q : ℝ) → (q : ℝ) ≤ X ^ 2 * (Real.log X) ^ (-σ) →
        ‖∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ Nat.Prime p ∧ p % W = h % W),
            stdExp ((a : ℝ) * (p : ℝ) ^ 2 / q)‖ ≤
          C * X / ((W : ℝ) * (Real.log X) ^ A) := by
  obtain ⟨σ, C, X₀, hσ, hC, hX₀, hbound⟩ :=
    exists_prime_ap_unweighted_bound (A + B) (add_pos hA hB)
  refine ⟨σ, C, X₀, hσ, hC, hX₀, ?_⟩
  intro X W q a h hX hW hWB hcop hq_lo hq_hi
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hAB : (W : ℝ) * (Real.log X) ^ A ≤ (Real.log X) ^ (A + B) := by
    rw [Real.rpow_add hlog_pos, mul_comm ((Real.log X) ^ A)]
    exact mul_le_mul_of_nonneg_right hWB (Real.rpow_nonneg hlog_pos.le A)
  exact (hbound h hX hW hcop hq_lo hq_hi).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hAB)

end CircleMethod
