module

public import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.Asymptotics

import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.BaseSubsetSum
import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.Excess
import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.SwapStep

/-!
# Odd Zumkeller Minimal Abundant Consecutive Prime Products: Existence

Pure-proof under standard Lean axioms that for all sufficiently large starting prime indices $k$,
the minimal abundant
consecutive prime product $A_k = \prod_{j=k}^{f(k)} p_j$ is an odd Zumkeller number.

The proof combines:
1. the pigeonhole base subset-sum interval construction on primes in $[2 p_k, 2 X]$
   (`Nat.exists_base_prime_subsetSum`),
2. multiplicative scaling by five primes in $[p_k, 2 p_k - 1]$ to build an initial divisor set
   $D_1 \subseteq \mathcal{D}(A_k) \setminus \{A_k\}$ covering $[L_1, U_1]$ with width
   $W_1 = U_1 - L_1 > 8 (2 \lceil p_k^{3/2} \rceil)^3$ and $L_1 \le p_k^{10}$,
3. the analytic shifted-prime divisor excess lower bound
   $\exp(p_k / 10) \le E(A_k) = (\sigma_1(A_k) - 2 A_k) / 2$
   (`Nat.exists_exp_le_excess_consecPrimeProd_zumkellerEndIndex`), placing $E(A_k) \ge L_1$, and
4. iterative interval extension over the remaining proper divisors
   $B_1 = (\mathcal{D}(A_k) \setminus \{A_k\}) \setminus D_1$ via prime-swap families from
   $Q_k = \mathcal{P} \cap [\lceil p_k^{3/2} \rceil + 1, 2 \lceil p_k^{3/2} \rceil]$.

## Main declarations

- `Nat.exists_isZumkeller_consecPrimeProd_zumkellerEndIndex`:
  for all sufficiently large $k$, the minimal abundant consecutive prime product
  $A_k = \prod_{j=k}^{f(k)} p_j$ is a Zumkeller number.
-/

@[expose] public section

namespace Nat

open Finset
open scoped ArithmeticFunction.sigma

/-! ### Main Existence Theorem for Minimal Abundant Products $A_k$ -/

section MinimalExistenceMain

private theorem strictMono_nth_prime : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Interval and endpoint bounds at `Z_q = ⌊P * √P⌋₊` for `P ≥ exp(exp(80))`. -/
private theorem minimal_Zq_scale {P Pf X : ℕ}
    (hP_ee : Real.exp (Real.exp 80) ≤ (P : ℝ))
    (hPf_lo : Real.exp (-132) * (P : ℝ) ^ 2 ≤ (Pf : ℝ))
    (hPf_hi : (Pf : ℝ) ≤ Real.exp 133 * (P : ℝ) ^ 2)
    (hX_hi : (X : ℝ) ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 4) :
    let Z_q : ℕ := ⌊(P : ℝ) * √(P : ℝ)⌋₊
    16 ≤ Z_q ∧ P ≤ Z_q ∧ 2 * X < Z_q + 1 ∧ 2 * Z_q ≤ Pf ∧ Pf ≤ Z_q ^ 2 ∧
      (10 ^ 8 : ℝ) ≤ (P : ℝ) ∧ Real.exp 1000 ≤ (P : ℝ) ∧
      1000 * Real.log (P : ℝ) ≤ √(P : ℝ) ∧ (10 ^ 4 : ℝ) ≤ √(P : ℝ) ∧
      (P : ℝ) ^ 3 / 4 ≤ (Z_q : ℝ) ^ 2 := by
  intro Z_q
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  obtain ⟨_, hlogP_106, _, _⟩ := exp_ee80_bounds hP_ee
  have hP_exp1000 : Real.exp 1000 ≤ (P : ℝ) := by
    rw [← Real.exp_log hP_pos]; exact Real.exp_le_exp.mpr (by linarith only [hlogP_106])
  have hP_108 : (10 ^ 8 : ℝ) ≤ (P : ℝ) := by
    have h := Real.pow_div_factorial_le_exp 1000 (by norm_num) 6
    norm_num [Nat.factorial] at h; linarith only [h, hP_exp1000]
  have hsqrtP_ge : (10 ^ 4 : ℝ) ≤ √(P : ℝ) := by
    rw [show (10 ^ 4 : ℝ) = √((10 ^ 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith only [hP_108])
  have hZq_ge_half : (P : ℝ) * √(P : ℝ) / 2 ≤ (Z_q : ℝ) := by
    have h1 := (Nat.sub_one_lt_floor ((P : ℝ) * √(P : ℝ))).le
    have h2 : (2 : ℝ) ≤ (P : ℝ) * √(P : ℝ) := by nlinarith only [hP_108, hsqrtP_ge]
    linarith only [h1, h2]
  have hZq_ge_P : (P : ℝ) ≤ (Z_q : ℝ) := by nlinarith only [hZq_ge_half, hsqrtP_ge, hP_pos]
  have hlogP_le_eighth : 1000 * Real.log (P : ℝ) ≤ √(P : ℝ) := by
    have h2 := Real.pow_div_factorial_le_exp (Real.log (P : ℝ) / 2)
      (by linarith only [hlogP_106]) 2
    norm_num [Nat.factorial] at h2
    have heq : Real.exp (Real.log (P : ℝ) / 2) = √(P : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hP_pos]; congr 1; ring
    rw [heq] at h2
    have hb : Real.log (P : ℝ) * 8000 ≤ (Real.log (P : ℝ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith only [hlogP_106]) (by linarith only [hlogP_106])
    linarith only [h2, hb]
  have h2X_lt_Zq : 2 * X < Z_q + 1 := by
    have h1 : (2 : ℝ) * (X : ℝ) ≤ 2 * (P : ℝ) * (Real.log (P : ℝ)) ^ 4 := by linarith only [hX_hi]
    have hlog4_lt_sqrt : 8 * (Real.log (P : ℝ)) ^ 4 ≤ √(P : ℝ) := by
      have h5 := Real.pow_div_factorial_le_exp (Real.log (P : ℝ) / 2)
        (by linarith only [hlogP_106]) 5
      norm_num [Nat.factorial] at h5
      have heq : Real.exp (Real.log (P : ℝ) / 2) = √(P : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hP_pos]; congr 1; ring
      rw [heq] at h5
      have h6 : (10 ^ 6 : ℝ) * (Real.log (P : ℝ)) ^ 4 ≤ (Real.log (P : ℝ)) ^ 5 := by
        calc (10 ^ 6 : ℝ) * (Real.log (P : ℝ)) ^ 4 ≤ Real.log (P : ℝ) * (Real.log (P : ℝ)) ^ 4 :=
              mul_le_mul_of_nonneg_right hlogP_106 (by positivity)
          _ = (Real.log (P : ℝ)) ^ 5 := by ring
      have h5' : (Real.log (P : ℝ)) ^ 5 / 3840 ≤ √(P : ℝ) := by
        linarith only [h5,
          show (Real.log (P : ℝ) / 2) ^ 5 / 120 = (Real.log (P : ℝ)) ^ 5 / 3840 by ring]
      have h8 : (30720 : ℝ) * (Real.log (P : ℝ)) ^ 4 ≤ (Real.log (P : ℝ)) ^ 5 :=
        (mul_le_mul_of_nonneg_right (by norm_num : (30720 : ℝ) ≤ 10 ^ 6) (by positivity)).trans h6
      linarith only [h5', h8]
    exact_mod_cast (by nlinarith only [h1, hlog4_lt_sqrt, hZq_ge_half, hP_pos] :
      (2 * X : ℝ) < (Z_q : ℝ) + 1)
  have h2Zq_le_Pf : 2 * Z_q ≤ Pf := by
    have h1 : 2 * (Z_q : ℝ) ≤ 2 * (P : ℝ) * √(P : ℝ) := by
      linarith only [Nat.floor_le (by positivity : 0 ≤ (P : ℝ) * √(P : ℝ))]
    have hsqrt_le : √(P : ℝ) * Real.exp 133 ≤ (P : ℝ) := by
      have he133 : Real.exp 133 ≤ √(P : ℝ) := by
        rw [Real.le_sqrt (Real.exp_pos _).le hP_pos.le, sq, ← Real.exp_add]
        exact (Real.exp_le_exp.mpr (by norm_num : (133 : ℝ) + 133 ≤ 1000)).trans hP_exp1000
      calc √(P : ℝ) * Real.exp 133 ≤ √(P : ℝ) * √(P : ℝ) :=
            mul_le_mul_of_nonneg_left he133 (Real.sqrt_nonneg _)
        _ = (P : ℝ) := Real.mul_self_sqrt hP_pos.le
    have h2 : 2 * √(P : ℝ) ≤ Real.exp (-132) * (P : ℝ) :=
      calc 2 * √(P : ℝ) ≤ Real.exp 1 * √(P : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (1 : ℝ)])
              (Real.sqrt_nonneg _)
        _ = Real.exp (-132) * (√(P : ℝ) * Real.exp 133) := by
            rw [show Real.exp 1 = Real.exp (-132) * Real.exp 133 by
              rw [← Real.exp_add]; norm_num]; ring
        _ ≤ Real.exp (-132) * (P : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos _).le
    have h3 : 2 * (P : ℝ) * √(P : ℝ) ≤ Real.exp (-132) * (P : ℝ) ^ 2 := by
      calc 2 * (P : ℝ) * √(P : ℝ) = (P : ℝ) * (2 * √(P : ℝ)) := by ring
        _ ≤ (P : ℝ) * (Real.exp (-132) * (P : ℝ)) := mul_le_mul_of_nonneg_left h2 hP_pos.le
        _ = Real.exp (-132) * (P : ℝ) ^ 2 := by ring
    exact_mod_cast (h1.trans (h3.trans hPf_lo))
  have hsq_Zq : (P : ℝ) ^ 3 / 4 ≤ (Z_q : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hZq_ge_half 2
    have hmul : √(P : ℝ) * √(P : ℝ) = (P : ℝ) := Real.mul_self_sqrt hP_pos.le
    have h2 : ((P : ℝ) * √(P : ℝ) / 2) ^ 2 = (P : ℝ) ^ 3 / 4 := by
      calc ((P : ℝ) * √(P : ℝ) / 2) ^ 2 = (P : ℝ) ^ 2 * (√(P : ℝ) * √(P : ℝ)) / 4 := by ring
        _ = (P : ℝ) ^ 3 / 4 := by rw [hmul]; ring
    linarith only [h1, h2]
  have hPf_le_sq : Pf ≤ Z_q ^ 2 := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        Nat.cast_one, div_one, zero_add] at h
      norm_num at h; linarith only [h]
    have hcoeff : 4 * Real.exp 133 ≤ (P : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right he2 (Real.exp_pos 133).le
      rw [← Real.exp_add] at h1
      exact h1.trans ((Real.exp_le_exp.mpr (by norm_num)).trans hP_exp1000)
    have h3 : Real.exp 133 * (P : ℝ) ^ 2 ≤ (P : ℝ) ^ 3 / 4 := by
      have hp := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (P : ℝ))
      linarith only [hp, show (P : ℝ) * (P : ℝ) ^ 2 = (P : ℝ) ^ 3 by ring]
    exact_mod_cast (hPf_hi.trans (h3.trans hsq_Zq))
  exact ⟨by exact_mod_cast (by linarith only [hZq_ge_P, hP_108] : (16 : ℝ) ≤ Z_q),
    by exact_mod_cast hZq_ge_P, h2X_lt_Zq, h2Zq_le_Pf, hPf_le_sq, hP_108, hP_exp1000,
    hlogP_le_eighth, hsqrtP_ge, hsq_Zq⟩

/-- Cardinality and interval-width bounds for `Q_k = primesInIcc (Z_q + 1) (2 * Z_q)`. -/
private theorem minimal_Zq_card_bounds {P Pf W₀ : ℕ} {Z₁ : ℝ}
    (hZ₁ : ∀ Z : ℕ, Z₁ ≤ (Z : ℝ) →
      (Z : ℝ) / (4 * Real.log (Z : ℝ)) ≤ (primesInIcc Z (2 * Z)).card)
    (hP_ge_Z₁ : Z₁ ≤ (P : ℝ)) (hP_ee : Real.exp (Real.exp 80) ≤ (P : ℝ))
    (hPf_hi : (Pf : ℝ) ≤ Real.exp 133 * (P : ℝ) ^ 2)
    (hW₀_ge : Real.exp 133 * (P : ℝ) ^ 2 ≤ (W₀ : ℝ))
    (hP_le_Zq : P ≤ ⌊(P : ℝ) * √(P : ℝ)⌋₊)
    (hP_108 : (10 ^ 8 : ℝ) ≤ (P : ℝ)) (hP_exp1000 : Real.exp 1000 ≤ (P : ℝ))
    (hlogP_le_eighth : 1000 * Real.log (P : ℝ) ≤ √(P : ℝ))
    (hsq_Zq : (P : ℝ) ^ 3 / 4 ≤ (⌊(P : ℝ) * √(P : ℝ)⌋₊ : ℝ) ^ 2) :
    let Z_q : ℕ := ⌊(P : ℝ) * √(P : ℝ)⌋₊
    let Q_k : Finset ℕ := primesInIcc (Z_q + 1) (2 * Z_q)
    2 * Pf ≤ Q_k.card * Z_q ∧ 64 * Z_q ^ 2 ≤ Q_k.card * Q_k.card * P ∧
      128 * Z_q ^ 3 ≤ Q_k.card * Q_k.card * Z_q ^ 2 ∧ 15 ≤ Q_k.card ∧
      4 * (2 * Z_q) ^ 3 ≤ P ^ 5 * W₀ := by
  intro Z_q Q_k
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  obtain ⟨_, hlogP_106, _, _⟩ := exp_ee80_bounds hP_ee
  have hZq_le : (Z_q : ℝ) ≤ (P : ℝ) * √(P : ℝ) := Nat.floor_le (by positivity)
  have hZq_ge_P : (P : ℝ) ≤ (Z_q : ℝ) := by exact_mod_cast hP_le_Zq
  have hsqrt_le : √(P : ℝ) ≤ (P : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hP_pos.le, by nlinarith only [hP_108]⟩
  have hQ_card_lo : (Z_q : ℝ) / (8 * Real.log (P : ℝ)) ≤ (Q_k.card : ℝ) := by
    have hdy := hZ₁ Z_q (hP_ge_Z₁.trans hZq_ge_P)
    have hsub : primesInIcc Z_q (2 * Z_q) ⊆ insert Z_q Q_k := fun q hq ↦ by
      rcases mem_primesInIcc.mp hq with ⟨h1, h2, hpr⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_primesInIcc.mpr ⟨by omega, h2, hpr⟩)
    have hcard_le : ((primesInIcc Z_q (2 * Z_q)).card : ℝ) ≤ (Q_k.card : ℝ) + 1 := by
      exact_mod_cast (card_le_card hsub).trans (card_insert_le _ _)
    have hlogZq_pos : 0 < Real.log (Z_q : ℝ) := Real.log_pos (by linarith only [hZq_ge_P, hP_108])
    have hlogZq_32 : Real.log (Z_q : ℝ) ≤ (3 / 2 : ℝ) * Real.log (P : ℝ) := by
      have h1 := Real.log_le_log (by linarith only [hZq_ge_P, hP_pos]) hZq_le
      rw [Real.log_mul hP_pos.ne' (Real.sqrt_pos.mpr hP_pos).ne', Real.log_sqrt hP_pos.le] at h1
      linarith only [h1]
    have h3 := div_le_div_of_nonneg_left (Nat.cast_nonneg Z_q) (by positivity)
      (by linarith only [hlogZq_32] : 4 * Real.log (Z_q : ℝ) ≤ 6 * Real.log (P : ℝ))
    have h4 : 24 * Real.log (P : ℝ) ≤ (Z_q : ℝ) := by
      linarith only [hlogP_le_eighth, hlogP_106, hsqrt_le, hZq_ge_P]
    have h5 : (Z_q : ℝ) / (8 * Real.log (P : ℝ)) + 1 ≤ (Z_q : ℝ) / (6 * Real.log (P : ℝ)) := by
      have hlogP_ne : Real.log (P : ℝ) ≠ 0 := by linarith only [hlogP_106]
      have hrw : (Z_q : ℝ) / (6 * Real.log (P : ℝ)) - (Z_q : ℝ) / (8 * Real.log (P : ℝ)) =
          (Z_q : ℝ) / (24 * Real.log (P : ℝ)) := by field_simp [hlogP_ne]; ring
      linarith only [hrw, (one_le_div (by positivity)).mpr h4]
    linarith only [hdy, hcard_le, h3, h5]
  have hQ_card_1 : 2 * Pf ≤ Q_k.card * Z_q := by
    have h64 : (64 : ℝ) ≤ Real.exp 5 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        Nat.cast_one, div_one, zero_add] at h
      norm_num at h; linarith only [h]
    have he133 : 64 * Real.exp 133 ≤ √(P : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right h64 (Real.exp_pos 133).le
      rw [← Real.exp_add] at h1
      have h2' : Real.exp (5 + 133 : ℝ) ≤ √(P : ℝ) := by
        rw [Real.le_sqrt (Real.exp_pos _).le hP_pos.le, sq, ← Real.exp_add]
        exact (Real.exp_le_exp.mpr (by norm_num)).trans hP_exp1000
      exact h1.trans h2'
    have h2 : 64 * Real.exp 133 * Real.log (P : ℝ) ≤ (P : ℝ) :=
      (mul_le_mul he133 (by linarith only [hlogP_le_eighth, hlogP_106])
        (by linarith only [hlogP_106]) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hP_pos.le)
    have h1 : 2 * Real.exp 133 * (P : ℝ) ^ 2 ≤
        ((Z_q : ℝ) / (8 * Real.log (P : ℝ))) * (Z_q : ℝ) := by
      rw [show ((Z_q : ℝ) / (8 * Real.log (P : ℝ))) * (Z_q : ℝ) =
          (Z_q : ℝ) ^ 2 / (8 * Real.log (P : ℝ)) by ring, le_div_iff₀ (by positivity),
        show (2 * Real.exp 133 * (P : ℝ) ^ 2) * (8 * Real.log (P : ℝ)) =
          ((64 * Real.exp 133 * Real.log (P : ℝ)) * (P : ℝ) ^ 2) / 4 by ring]
      have h3 := (mul_le_mul_of_nonneg_right h2 (sq_nonneg (P : ℝ))).trans_eq (by ring :
        (P : ℝ) * (P : ℝ) ^ 2 = (P : ℝ) ^ 3)
      linarith only [h3, hsq_Zq]
    have hPf2 : 2 * (Pf : ℝ) ≤ 2 * Real.exp 133 * (P : ℝ) ^ 2 := by linarith only [hPf_hi]
    exact_mod_cast hPf2.trans (h1.trans (mul_le_mul_of_nonneg_right hQ_card_lo (by positivity)))
  have hlog_sq_106 : 10 ^ 6 * (Real.log (P : ℝ)) ^ 2 ≤ (P : ℝ) := by
    have hsq := pow_le_pow_left₀ (by positivity) hlogP_le_eighth 2
    rw [Real.sq_sqrt hP_pos.le] at hsq; linarith only [hsq]
  have hQ_card_sq : (Z_q : ℝ) ^ 2 / (64 * (Real.log (P : ℝ)) ^ 2) ≤
      (Q_k.card : ℝ) * (Q_k.card : ℝ) := by
    have hdiv := pow_le_pow_left₀ (by positivity) hQ_card_lo 2
    linarith only [hdiv,
      show ((Z_q : ℝ) / (8 * Real.log (P : ℝ))) ^ 2 =
        (Z_q : ℝ) ^ 2 / (64 * (Real.log (P : ℝ)) ^ 2) by ring,
      show (Q_k.card : ℝ) ^ 2 = (Q_k.card : ℝ) * (Q_k.card : ℝ) by ring]
  have hQ_card_2 : 64 * Z_q ^ 2 ≤ Q_k.card * Q_k.card * P := by
    have h5 := (div_le_iff₀ (by positivity)).mp hQ_card_sq
    have h2_64 : 64 * (64 * (Real.log (P : ℝ)) ^ 2) ≤ (P : ℝ) := by
      linarith only [hlog_sq_106, sq_nonneg (Real.log (P : ℝ))]
    have h4 : (64 : ℝ) * (Z_q : ℝ) ^ 2 ≤ (Q_k.card : ℝ) * (Q_k.card : ℝ) * (P : ℝ) :=
      (mul_le_mul_of_nonneg_left h5 (by norm_num)).trans <|
        (by ring : 64 * ((Q_k.card : ℝ) * (Q_k.card : ℝ) * (64 * (Real.log (P : ℝ)) ^ 2)) =
            (Q_k.card : ℝ) * (Q_k.card : ℝ) * (64 * (64 * (Real.log (P : ℝ)) ^ 2))) ▸
          mul_le_mul_of_nonneg_left h2_64 (by positivity)
    exact_mod_cast h4
  have hQ_card_3 : 128 * Z_q ^ 3 ≤ Q_k.card * Q_k.card * Z_q ^ 2 := by
    have h3 : 128 * (64 * (Real.log (P : ℝ)) ^ 2) ≤ (Z_q : ℝ) := by
      linarith only [hlog_sq_106, hZq_ge_P, sq_nonneg (Real.log (P : ℝ))]
    have h4 : (128 * (Z_q : ℝ)) * (64 * (Real.log (P : ℝ)) ^ 2) ≤ (Z_q : ℝ) ^ 2 := by
      calc (128 * (Z_q : ℝ)) * (64 * (Real.log (P : ℝ)) ^ 2)
          = (Z_q : ℝ) * (128 * (64 * (Real.log (P : ℝ)) ^ 2)) := by ring
        _ ≤ (Z_q : ℝ) * (Z_q : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (Z_q : ℝ) ^ 2 := by ring
    have h1 := ((le_div_iff₀ (by positivity)).mpr h4).trans hQ_card_sq
    exact_mod_cast (by
      calc (128 : ℝ) * (Z_q : ℝ) ^ 3 = ((128 : ℝ) * (Z_q : ℝ)) * (Z_q : ℝ) ^ 2 := by ring
        _ ≤ ((Q_k.card : ℝ) * (Q_k.card : ℝ)) * (Z_q : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _) :
      (128 : ℝ) * (Z_q : ℝ) ^ 3 ≤ (Q_k.card : ℝ) * (Q_k.card : ℝ) * (Z_q : ℝ) ^ 2)
  have hQ_card_ge : 15 ≤ Q_k.card := by
    have h1 : (15 : ℝ) * (8 * Real.log (P : ℝ)) ≤ (Z_q : ℝ) := by
      linarith only [hlogP_le_eighth, hlogP_106, hsqrt_le, hZq_ge_P]
    exact_mod_cast (((le_div_iff₀ (by positivity)).mpr h1).trans hQ_card_lo)
  have hW_gt : 4 * (2 * Z_q) ^ 3 ≤ P ^ 5 * W₀ := by
    have h1 : (Z_q : ℝ) ^ 2 ≤ (P : ℝ) ^ 3 :=
      (pow_le_pow_left₀ (by positivity) hZq_le 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hP_pos.le]; ring)
    have h2 : (Z_q : ℝ) ≤ (P : ℝ) ^ 2 :=
      hZq_le.trans ((mul_le_mul_of_nonneg_left hsqrt_le hP_pos.le).trans_eq (by ring))
    have hZq3_le : (2 * (Z_q : ℝ)) ^ 3 ≤ 8 * (P : ℝ) ^ 5 :=
      (by ring : (2 * (Z_q : ℝ)) ^ 3 = 8 * ((Z_q : ℝ) ^ 2 * (Z_q : ℝ))).symm ▸
        (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
          (by norm_num)).trans_eq (by ring)
    have he133 : (32 : ℝ) ≤ Real.exp 133 := by linarith only [Real.add_one_le_exp (133 : ℝ)]
    have hpow : (P : ℝ) ^ 5 ≤ (P : ℝ) ^ 7 := by
      have hp1 : (1 : ℝ) ≤ (P : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hP_108])
      nlinarith [pow_nonneg hP_pos.le 5]
    have h32 : 4 * (2 * (Z_q : ℝ)) ^ 3 ≤ (P : ℝ) ^ 5 * (W₀ : ℝ) :=
      (mul_le_mul_of_nonneg_left hZq3_le (by norm_num)).trans <|
        (by ring : 4 * (8 * (P : ℝ) ^ 5) = 32 * (P : ℝ) ^ 5) ▸
          (mul_le_mul he133 hpow (by positivity) (Real.exp_pos _).le).trans <|
            (by ring : Real.exp 133 * (P : ℝ) ^ 7 = (P : ℝ) ^ 5 * (Real.exp 133 * (P : ℝ) ^ 2)) ▸
              mul_le_mul_of_nonneg_left hW₀_ge (by positivity)
    exact_mod_cast h32
  exact ⟨hQ_card_1, hQ_card_2, hQ_card_3, hQ_card_ge, hW_gt⟩

/-- Initial divisor subset `D₁` scaled from `T₀` by 5 primes in `[P, 2P - 1]`. -/
private theorem minimal_D1_construction {P L₀ U₀ X : ℕ} {Z₁ : ℝ} {T₀ : Finset ℕ}
    (hZ₁ : ∀ Z : ℕ, Z₁ ≤ (Z : ℝ) →
      (Z : ℝ) / (4 * Real.log (Z : ℝ)) ≤ (primesInIcc Z (2 * Z)).card)
    (hP_ge_Z₁ : Z₁ ≤ (P : ℝ)) (hP_ee : Real.exp (Real.exp 80) ≤ (P : ℝ))
    (hX_def : X = ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊)
    (hT₀_mem : ∀ p ∈ T₀, p.Prime ∧ 2 * P ≤ p ∧ p ≤ 2 * X)
    (hT₀_card_hi : (T₀.card : ℝ) ≤ 2 * Real.exp 70 * (P : ℝ) * √(Real.log (P : ℝ)))
    (hL₀U₀ : L₀ ≤ U₀) (hU₀L₀_ge : Real.exp 133 * (P : ℝ) ^ 2 ≤ ((U₀ - L₀ : ℕ) : ℝ))
    (hcov₀ : ∀ m ∈ Icc L₀ U₀, SubsetSum T₀ m) :
    ∃ (S₁ D₁ : Finset ℕ), S₁ ⊆ primesInIcc P (2 * P - 1) ∧ S₁.card = 5 ∧
      (∀ d ∈ D₁, ∃ a ∈ T₀, ∃ t : ℕ, t ∣ ∏ q ∈ S₁, q ∧ d = a * t) ∧
      (∀ m ∈ Icc (σ 1 (∏ q ∈ S₁, q) * L₀) (σ 1 (∏ q ∈ S₁, q) * U₀), SubsetSum D₁ m) ∧
      P ^ 5 ≤ σ 1 (∏ q ∈ S₁, q) ∧ σ 1 (∏ q ∈ S₁, q) ≤ (2 * P) ^ 5 ∧
      ((∑ d ∈ D₁, d : ℕ) : ℝ) ≤ (P : ℝ) ^ 12 := by
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  obtain ⟨_, hlogP_106, _, hlogP_pow4⟩ := exp_ee80_bounds hP_ee
  have hP_exp1000 : Real.exp 1000 ≤ (P : ℝ) := by
    rw [← Real.exp_log hP_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have hP_108 : (10 ^ 8 : ℝ) ≤ (P : ℝ) := by
    have := Real.pow_div_factorial_le_exp 1000 (by norm_num) 6
    norm_num [Nat.factorial] at this; linarith
  have hS1_avail : 5 ≤ (primesInIcc P (2 * P - 1)).card := by
    have hdy := hZ₁ P hP_ge_Z₁
    have hsub : primesInIcc P (2 * P) ⊆ insert (2 * P) (primesInIcc P (2 * P - 1)) := fun p hp ↦ by
      rcases mem_primesInIcc.mp hp with ⟨h1, h2, hpr⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_primesInIcc.mpr ⟨h1, by omega, hpr⟩)
    have hcard_le : (primesInIcc P (2 * P)).card ≤ (primesInIcc P (2 * P - 1)).card + 1 :=
      (card_le_card hsub).trans (card_insert_le _ _)
    have hlogP_le : 4 * Real.log (P : ℝ) ≤ (P : ℝ) / 10 := by
      have h1 : Real.log (P : ℝ) ≤ (Real.log (P : ℝ)) ^ 4 := by
        have : (1 : ℝ) ≤ (Real.log (P : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
        nlinarith [show (Real.log (P : ℝ)) ^ 4 = Real.log (P : ℝ) * (Real.log (P : ℝ)) ^ 3 by ring]
      have h2 : Real.exp (-134) ≤ 1 / 100 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 134) (by norm_num)]
        linarith [Real.add_one_le_exp (134 : ℝ)]
      have h3 : Real.log (P : ℝ) ≤ (P : ℝ) / 100 :=
        (h1.trans hlogP_pow4).trans ((mul_le_mul_of_nonneg_right h2 hP_pos.le).trans_eq (by ring))
      linarith
    have h6 : (6 : ℝ) ≤ (P : ℝ) / (4 * Real.log (P : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hcardN : 6 ≤ (primesInIcc P (2 * P)).card := by exact_mod_cast (h6.trans hdy)
    omega
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hS1_avail
  set Q₁ : ℕ := ∏ q ∈ S₁, q
  have hS₁_prime : ∀ q ∈ S₁, q.Prime := fun q hq ↦ (mem_primesInIcc.mp (hS₁_sub hq)).2.2
  have hS₁_bounds : ∀ q ∈ S₁, P ≤ q ∧ q ≤ 2 * P - 1 := fun q hq ↦
    ⟨(mem_primesInIcc.mp (hS₁_sub hq)).1, (mem_primesInIcc.mp (hS₁_sub hq)).2.1⟩
  have hS₁_le_W : ∀ q ∈ S₁, q ≤ U₀ - L₀ + 1 := fun q hq ↦ by
    have h1 : (q : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast (by have := (hS₁_bounds q hq).2; omega)
    have h2 : 2 * (P : ℝ) ≤ Real.exp 133 * (P : ℝ) ^ 2 := by
      have he133 : (2 : ℝ) ≤ Real.exp 133 := by linarith [Real.add_one_le_exp (133 : ℝ)]
      nlinarith
    have h3 : q ≤ U₀ - L₀ := by exact_mod_cast (h1.trans (h2.trans hU₀L₀_ge))
    omega
  have hS₁_ndvd : ∀ a ∈ T₀, ∀ q ∈ S₁, ¬ q ∣ a := fun a ha q hq hdvd ↦ by
    have heq := (Nat.prime_dvd_prime_iff_eq (hS₁_prime q hq) (hT₀_mem a ha).1).mp hdvd
    have hq_hi := (hS₁_bounds q hq).2; have ha_lo := (hT₀_mem a ha).2.1
    have hP1 : 1 ≤ P := by exact_mod_cast (by linarith : (1 : ℝ) ≤ P)
    omega
  obtain ⟨D₁, hD₁_mem, hD₁_cov⟩ := exists_subsetSum_mul_primeProd_Icc hcov₀ hL₀U₀
    hS₁_prime hS₁_le_W hS₁_ndvd
  have hσQ₁_eq : σ 1 Q₁ = ∏ q ∈ S₁, (q + 1) := sigma_one_prod_primes hS₁_prime
  have hσQ₁_lo : P ^ 5 ≤ σ 1 Q₁ := by
    rw [hσQ₁_eq]
    calc P ^ 5 = ∏ _q ∈ S₁, P := by rw [prod_const, hS₁_card]
      _ ≤ ∏ q ∈ S₁, (q + 1) := Finset.prod_le_prod fun q hq ↦ by have := (hS₁_bounds q hq).1; omega
  have hσQ₁_hi : σ 1 Q₁ ≤ (2 * P) ^ 5 := by
    rw [hσQ₁_eq]
    have hP1 : 1 ≤ P := by exact_mod_cast (by linarith : (1 : ℝ) ≤ P)
    calc ∏ q ∈ S₁, (q + 1) ≤ ∏ _q ∈ S₁, (2 * P) :=
          Finset.prod_le_prod fun q hq ↦ by have := (hS₁_bounds q hq).2; omega
      _ = (2 * P) ^ 5 := by rw [prod_const, hS₁_card]
  have hsum_D₁_le : ∑ d ∈ D₁, d ≤ (2 * P) ^ 5 * (T₀.card * (2 * X)) := by
    have hsub : D₁ ⊆ (T₀ ×ˢ Q₁.divisors).image (fun p : ℕ × ℕ ↦ p.1 * p.2) := fun d hd ↦ by
      rcases hD₁_mem d hd with ⟨a, ha, t, ht, rfl⟩
      have hQ₁_pos : 0 < Q₁ := prod_pos fun q hq ↦ (hS₁_prime q hq).pos
      exact mem_image.mpr ⟨(a, t), mem_product.mpr ⟨ha, mem_divisors.mpr ⟨ht, hQ₁_pos.ne'⟩⟩, rfl⟩
    calc ∑ d ∈ D₁, d
        ≤ ∑ d ∈ (T₀ ×ˢ Q₁.divisors).image (fun p : ℕ × ℕ ↦ p.1 * p.2), d :=
          sum_le_sum_of_subset hsub
      _ ≤ ∑ p ∈ T₀ ×ˢ Q₁.divisors, p.1 * p.2 :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
      _ = (∑ a ∈ T₀, a) * σ 1 Q₁ := by
          rw [sum_product, ← sum_mul_sum, ArithmeticFunction.sigma_one_apply]
      _ ≤ (T₀.card * (2 * X)) * (2 * P) ^ 5 := Nat.mul_le_mul
          (by calc ∑ a ∈ T₀, a ≤ ∑ _a ∈ T₀, (2 * X) := sum_le_sum fun a ha ↦ (hT₀_mem a ha).2.2
                _ = T₀.card * (2 * X) := by rw [sum_const, smul_eq_mul]) hσQ₁_hi
      _ = (2 * P) ^ 5 * (T₀.card * (2 * X)) := mul_comm _ _
  have hsum_D₁_lt_P12 : ((∑ d ∈ D₁, d : ℕ) : ℝ) ≤ (P : ℝ) ^ 12 := by
    have hX_hi : (X : ℝ) ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 4 := by
      subst hX_def; exact Nat.floor_le (by positivity)
    have hT0R : (T₀.card : ℝ) ≤ (P : ℝ) ^ 2 := by
      have hsqrt_le : √(Real.log (P : ℝ)) ≤ Real.log (P : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hlog_le : Real.log (P : ℝ) ≤ Real.exp (-134) * (P : ℝ) := by
        have : Real.log (P : ℝ) ≤ (Real.log (P : ℝ)) ^ 4 := by
          have : (1 : ℝ) ≤ (Real.log (P : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
          nlinarith
            [show (Real.log (P : ℝ)) ^ 4 = Real.log (P : ℝ) * (Real.log (P : ℝ)) ^ 3 by ring]
        exact this.trans hlogP_pow4
      have he1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hcoeff : 2 * Real.exp 70 * Real.exp (-134) ≤ 1 := by
        rw [mul_assoc, ← Real.exp_add]
        have : Real.exp (70 + -134 : ℝ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
        linarith
      exact hT₀_card_hi.trans <| by
        calc 2 * Real.exp 70 * (P : ℝ) * √(Real.log (P : ℝ))
            ≤ 2 * Real.exp 70 * (P : ℝ) * (Real.exp (-134) * (P : ℝ)) :=
              mul_le_mul_of_nonneg_left (hsqrt_le.trans hlog_le) (by positivity)
          _ = (2 * Real.exp 70 * Real.exp (-134)) * (P : ℝ) ^ 2 := by ring
          _ ≤ (P : ℝ) ^ 2 :=
              (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (one_mul _)
    have hXR : (2 * X : ℝ) ≤ (P : ℝ) ^ 2 := by
      have he1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : 2 * Real.exp (-134) ≤ 1 := by
        have : Real.exp (-134 : ℝ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
        linarith
      calc (2 * X : ℝ) ≤ 2 * ((P : ℝ) * (Real.log (P : ℝ)) ^ 4) := by linarith
        _ ≤ 2 * ((P : ℝ) * (Real.exp (-134) * (P : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogP_pow4 hP_pos.le) (by norm_num)
        _ = (2 * Real.exp (-134)) * (P : ℝ) ^ 2 := by ring
        _ ≤ (P : ℝ) ^ 2 := (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (one_mul _)
    have hcast : ((∑ d ∈ D₁, d : ℕ) : ℝ) ≤ (2 * (P : ℝ)) ^ 5 * ((T₀.card : ℝ) * (2 * (X : ℝ))) := by
      exact_mod_cast hsum_D₁_le
    have hP3 : (32 : ℝ) ≤ (P : ℝ) ^ 3 := by
      have h1 : (10 ^ 8 : ℝ) ^ 3 ≤ (P : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hP_108 3
      linarith only [h1]
    calc ((∑ d ∈ D₁, d : ℕ) : ℝ) ≤ (2 * (P : ℝ)) ^ 5 * ((P : ℝ) ^ 2 * (P : ℝ) ^ 2) :=
          hcast.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul hT0R hXR (by positivity) (by positivity)) (by positivity))
      _ = 32 * (P : ℝ) ^ 9 := by ring
      _ ≤ (P : ℝ) ^ 3 * (P : ℝ) ^ 9 := mul_le_mul_of_nonneg_right hP3 (by positivity)
      _ = (P : ℝ) ^ 12 := by ring
  exact ⟨S₁, D₁, hS₁_sub, hS₁_card, hD₁_mem, hD₁_cov, hσQ₁_lo, hσQ₁_hi, hsum_D₁_lt_P12⟩

private theorem minimal_L1_le_E {k L₀ L₁ Q₁ E : ℕ}
    (hP_ee : Real.exp (Real.exp 80) ≤ (Nat.nth Nat.Prime k : ℝ))
    (hL₁_def : L₁ = σ 1 Q₁ * L₀)
    (hL₀_hi : L₀ ≤ 28 * Nat.nth Nat.Prime k *
      ⌊(Nat.nth Nat.Prime k : ℝ) * (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 4⌋₊)
    (hσQ₁_hi : σ 1 Q₁ ≤ (2 * Nat.nth Nat.Prime k) ^ 5)
    (hP_108 : (10 ^ 8 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ))
    (hlogP_le_eighth : 1000 * Real.log (Nat.nth Nat.Prime k : ℝ) ≤ √(Nat.nth Nat.Prime k : ℝ))
    (hsqrtP_ge : (10 ^ 4 : ℝ) ≤ √(Nat.nth Nat.Prime k : ℝ))
    (hexcess_k : Real.exp ((Nat.nth Nat.Prime k : ℝ) / 10) ≤ (E : ℝ)) :
    L₁ ≤ E := by
  set P := Nat.nth Nat.Prime k
  set X : ℕ := ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  obtain ⟨_, hlogP_106, _, hlogP_pow4⟩ := exp_ee80_bounds hP_ee
  have hX_hi : (X : ℝ) ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 4 := Nat.floor_le (by positivity)
  have hP10 : (P : ℝ) ^ 10 ≤ Real.exp ((P : ℝ) / 10) := by
    have hlog : Real.log ((P : ℝ) ^ 10) ≤ (P : ℝ) / 10 := by
      rw [Real.log_pow]; push_cast
      have h3 := mul_le_mul_of_nonneg_right (by linarith only [hsqrtP_ge] : (10 : ℝ) ≤ √(P : ℝ))
        (Real.sqrt_nonneg (P : ℝ))
      rw [Real.mul_self_sqrt hP_pos.le] at h3
      linarith only [hlogP_le_eighth, hlogP_106, h3]
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (pow_pos hP_pos 10)] at hexp
  have hL₁_P10 : (L₁ : ℝ) ≤ (P : ℝ) ^ 10 := by
    have hL₀P3 : (L₀ : ℝ) ≤ (P : ℝ) ^ 4 := by
      have he134 : Real.exp (-134) ≤ 1 / 28 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 134) (by norm_num)]
        linarith only [Real.add_one_le_exp (134 : ℝ)]
      have h1 : 28 * (Real.log (P : ℝ)) ^ 4 ≤ (P : ℝ) :=
        (mul_le_mul_of_nonneg_left hlogP_pow4 (by norm_num)).trans <|
          by calc 28 * (Real.exp (-134) * (P : ℝ)) = (28 * Real.exp (-134)) * (P : ℝ) := by ring
            _ ≤ 1 * (P : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [he134]) hP_pos.le
            _ = (P : ℝ) := one_mul _
      have h2 : (P : ℝ) ≤ (P : ℝ) ^ 2 :=
        (by ring : (P : ℝ) = (P : ℝ) * 1) ▸
          (mul_le_mul_of_nonneg_left (by linarith only [hP_108] : (1 : ℝ) ≤ P) hP_pos.le).trans_eq
            (by ring)
      calc (L₀ : ℝ) ≤ 28 * (P : ℝ) * ((P : ℝ) * (Real.log (P : ℝ)) ^ 4) :=
            (by exact_mod_cast hL₀_hi : (L₀ : ℝ) ≤ 28 * (P : ℝ) * (X : ℝ)).trans
              (mul_le_mul_of_nonneg_left hX_hi (by positivity))
        _ = (P : ℝ) ^ 2 * (28 * (Real.log (P : ℝ)) ^ 4) := by ring
        _ ≤ (P : ℝ) ^ 2 * (P : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)
        _ = (P : ℝ) ^ 4 := by ring
    rw [show (L₁ : ℝ) = (σ 1 Q₁ : ℝ) * (L₀ : ℝ) by push_cast [hL₁_def]; rfl]
    calc (σ 1 Q₁ : ℝ) * (L₀ : ℝ) ≤ (2 * (P : ℝ)) ^ 5 * (P : ℝ) ^ 4 :=
          mul_le_mul (by exact_mod_cast hσQ₁_hi) hL₀P3 (by positivity) (by positivity)
      _ = 32 * (P : ℝ) ^ 9 := by ring
      _ ≤ (P : ℝ) ^ 10 :=
          (mul_le_mul_of_nonneg_right (by linarith only [hP_108] : (32 : ℝ) ≤ P)
            (by positivity)).trans_eq (by ring)
  exact (by exact_mod_cast hL₁_P10 : L₁ ≤ P ^ 10).trans (by exact_mod_cast (hP10.trans hexcess_k))

private theorem minimal_E_le_U {k E U₁ : ℕ} {D₁ B₁ Q_k : Finset ℕ}
    (hk1 : 1 ≤ k) (hB₁_def : B₁ = (consecPrimeProd k (zumkellerEndIndex k)).divisors.erase
      (consecPrimeProd k (zumkellerEndIndex k)) \ D₁)
    (hD₁_sub : D₁ ⊆ (consecPrimeProd k (zumkellerEndIndex k)).divisors.erase
      (consecPrimeProd k (zumkellerEndIndex k)))
    (hQ_mem_A : ∀ q ∈ Q_k, q ∈ (consecPrimeProd k (zumkellerEndIndex k)).primeFactors)
    (hQ_lo : ∀ q ∈ Q_k, Nat.nth Nat.Prime k ≤ q)
    (hQ_pr : ∀ q ∈ Q_k, q.Prime)
    (hQ_card_ge : 15 ≤ Q_k.card)
    (hsum_D₁_lt_P12 : ((∑ d ∈ D₁, d : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) ^ 12)
    (h2E_eq : 2 * E = σ 1 (consecPrimeProd k (zumkellerEndIndex k)) -
      2 * consecPrimeProd k (zumkellerEndIndex k)) :
    E ≤ U₁ + ∑ e ∈ B₁, e := by
  set P := Nat.nth Nat.Prime k
  set f := zumkellerEndIndex k
  set Pf := Nat.nth Nat.Prime f
  set A_k := consecPrimeProd k f
  have hkf : k ≤ f := le_zumkellerEndIndex k
  have hA_pos : 0 < A_k := consecPrimeProd_pos k f
  have hσA_le_3A : σ 1 A_k ≤ 3 * A_k := by
    have hk_lt_f : k < f := by
      by_contra hle
      have hfk : zumkellerEndIndex k = k := le_antisymm (not_lt.mp hle) hkf
      have hAb := two_mul_le_sigma_one_consecPrimeProd_zumkellerEndIndex k
      rw [hfk, sigma_one_consecPrimeProd, consecPrimeProd_def, Icc_self,
        prod_singleton, prod_singleton] at hAb
      have hP2 : 2 ≤ P := (Nat.prime_nth_prime k).two_le
      dsimp only [P] at hP2; omega
    set B_prev := consecPrimeProd k (f - 1)
    have hsucc : f - 1 + 1 = f := by omega
    have hA_eq : A_k = B_prev * Pf := by
      simpa [A_k, Pf, hsucc] using consecPrimeProd_succ_top (k := k) (m := f - 1) (by omega)
    have hσ_eq : σ 1 A_k = σ 1 B_prev * (Pf + 1) := by
      simpa [A_k, B_prev, Pf, hsucc] using
        sigma_one_consecPrimeProd_succ_top (k := k) (m := f - 1) (by omega)
    have hlt := sigma_one_consecPrimeProd_lt_of_lt_zumkellerEndIndex (k := k) (m := f - 1)
      (by omega) (by omega)
    rw [hσ_eq, hA_eq]
    calc σ 1 B_prev * (Pf + 1) ≤ (2 * B_prev) * (Pf + 1) := Nat.mul_le_mul_right _ hlt.le
      _ = 2 * B_prev * Pf + 2 * B_prev := by ring
      _ ≤ 2 * B_prev * Pf + B_prev * Pf := Nat.add_le_add_left
          (by simpa [mul_comm] using Nat.mul_le_mul_left B_prev (Nat.prime_nth_prime f).two_le) _
      _ = 3 * (B_prev * Pf) := by ring
  have hA_ge_P15 : P ^ 15 ≤ A_k := by
    have hQ_dvd_A : ∏ q ∈ Q_k, q ∣ A_k := Finset.prod_primes_dvd A_k
      (fun q hq ↦ (hQ_pr q hq).prime)
      fun q hq ↦ Nat.dvd_of_mem_primeFactors (hQ_mem_A q hq)
    calc P ^ 15 ≤ P ^ Q_k.card := Nat.pow_le_pow_right (Nat.prime_nth_prime k).pos hQ_card_ge
      _ = ∏ _q ∈ Q_k, P := (prod_const _).symm
      _ ≤ ∏ q ∈ Q_k, q := Finset.prod_le_prod fun q hq ↦ hQ_lo q hq
      _ ≤ A_k := Nat.le_of_dvd hA_pos hQ_dvd_A
  have hsum_D₁_le_P12 : ∑ d ∈ D₁, d ≤ P ^ 12 := by exact_mod_cast hsum_D₁_lt_P12
  have h2P12_le_A : 2 * P ^ 12 ≤ A_k :=
    calc 2 * P ^ 12 ≤ P * P ^ 12 := Nat.mul_le_mul_right _ (Nat.prime_nth_prime k).two_le
      _ ≤ P ^ 3 * P ^ 12 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) P)
      _ = P ^ 15 := by ring
      _ ≤ A_k := hA_ge_P15
  have hsum_div : ∑ d ∈ A_k.divisors.erase A_k, d = σ 1 A_k - A_k := by
    have h := Finset.add_sum_erase A_k.divisors id (mem_divisors_self A_k hA_pos.ne')
    have hσ := ArithmeticFunction.sigma_one_apply A_k
    change A_k + ∑ d ∈ A_k.divisors.erase A_k, d = ∑ d ∈ A_k.divisors, d at h
    omega
  have hsplit : ∑ d ∈ D₁, d + ∑ e ∈ B₁, e = ∑ d ∈ A_k.divisors.erase A_k, d := by
    rw [hB₁_def, ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hD₁_sub]
  have hAb : 2 * A_k ≤ σ 1 A_k := two_mul_le_sigma_one_consecPrimeProd_zumkellerEndIndex k
  have hhalf : 2 * E = σ 1 A_k - 2 * A_k := h2E_eq
  omega

/-- For all sufficiently large `k`, the minimal abundant consecutive prime product
`A_k = consecPrimeProd k (zumkellerEndIndex k)` is a Zumkeller number. -/
theorem exists_isZumkeller_consecPrimeProd_zumkellerEndIndex :
    ∃ k₁ : ℕ, 2 ≤ k₁ ∧ ∀ k : ℕ, k₁ < k →
      (consecPrimeProd k (zumkellerEndIndex k)).IsZumkeller := by
  classical
  obtain ⟨Z₁, _, hZ₁⟩ := exists_dyadic_prime_count_lower
  obtain ⟨P₀, hP₀_ee, hbase⟩ := exists_base_prime_subsetSum hZ₁
  obtain ⟨k₀, _, hexcess⟩ := exists_exp_le_excess_consecPrimeProd_zumkellerEndIndex
  set k₁ : ℕ := max 2 (max k₀ (max (Nat.ceil P₀ + 1) (Nat.ceil Z₁ + 1)))
  refine ⟨k₁, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hkk₀ : k₀ ≤ k := by omega
  set f := zumkellerEndIndex k
  set P := Nat.nth Nat.Prime k
  set Pf := Nat.nth Nat.Prime f
  set A_k := consecPrimeProd k f
  set E := (σ 1 A_k - 2 * A_k) / 2
  have hP_ge_P₀ : P₀ ≤ (P : ℝ) := by
    have hk_ge : Nat.ceil P₀ ≤ k := by dsimp only [k₁] at hk; omega
    exact (Nat.le_ceil P₀).trans (Nat.cast_le.mpr (hk_ge.trans (strictMono_nth_prime.id_le k)))
  have hP_ge_Z₁ : Z₁ ≤ (P : ℝ) := by
    have hk_ge : Nat.ceil Z₁ ≤ k := by dsimp only [k₁] at hk; omega
    exact (Nat.le_ceil Z₁).trans (Nat.cast_le.mpr (hk_ge.trans (strictMono_nth_prime.id_le k)))
  have hP_ee : Real.exp (Real.exp 80) ≤ (P : ℝ) := hP₀_ee.trans hP_ge_P₀
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  obtain ⟨_, hlogP_106, hP_exp100, hlogP_pow4⟩ := exp_ee80_bounds hP_ee
  obtain ⟨hPf_lo, hPf1_hi, _⟩ := exists_nth_prime_zumkellerEndIndex_bounds hP_exp100
  have hPf_hi : (Pf : ℝ) ≤ Real.exp 133 * (P : ℝ) ^ 2 :=
    (Nat.cast_le.mpr (strictMono_nth_prime.monotone (Nat.le_succ f))).trans hPf1_hi
  obtain ⟨T₀, L₀, U₀, hT₀_mem, _, hT₀_card_hi, hL₀U₀, hL₀_hi, hU₀L₀_ge, hcov₀⟩ :=
    hbase P hP_ge_P₀
  set X : ℕ := ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊
  have hX_hi : (X : ℝ) ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 4 := Nat.floor_le (by positivity)
  have h2X_le_Pf : 2 * X ≤ Pf := by
    have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have heq : Real.exp (-132) = Real.exp 2 * Real.exp (-134) := by rw [← Real.exp_add]; norm_num
    have h1 : (2 : ℝ) * (X : ℝ) ≤ Real.exp (-132) * (P : ℝ) ^ 2 :=
      calc (2 : ℝ) * (X : ℝ) ≤ 2 * ((P : ℝ) * (Real.log (P : ℝ)) ^ 4) := by linarith
        _ ≤ 2 * ((P : ℝ) * (Real.exp (-134) * (P : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogP_pow4 hP_pos.le) (by norm_num)
        _ ≤ Real.exp 2 * ((P : ℝ) * (Real.exp (-134) * (P : ℝ))) :=
            mul_le_mul_of_nonneg_right he2 (by positivity)
        _ = Real.exp (-132) * (P : ℝ) ^ 2 := by rw [heq]; ring
    exact_mod_cast (h1.trans hPf_lo)
  obtain ⟨S₁, D₁, hS₁_sub, _, hD₁_mem, hD₁_cov, hσQ₁_lo, hσQ₁_hi, hsum_D₁_lt_P12⟩ :=
    minimal_D1_construction hZ₁ hP_ge_Z₁ hP_ee rfl hT₀_mem hT₀_card_hi hL₀U₀ hU₀L₀_ge hcov₀
  set Q₁ : ℕ := ∏ q ∈ S₁, q
  set L₁ : ℕ := σ 1 Q₁ * L₀
  set U₁ : ℕ := σ 1 Q₁ * U₀
  have hS₁_prime : ∀ q ∈ S₁, q.Prime := fun q hq ↦ (mem_primesInIcc.mp (hS₁_sub hq)).2.2
  have hS₁_bounds : ∀ q ∈ S₁, P ≤ q ∧ q ≤ 2 * P - 1 := fun q hq ↦
    ⟨(mem_primesInIcc.mp (hS₁_sub hq)).1, (mem_primesInIcc.mp (hS₁_sub hq)).2.1⟩
  have hA_pf_iff : ∀ r : ℕ, r ∈ A_k.primeFactors ↔ r ∈ primesInIcc P Pf := fun r ↦ by
    rw [primeFactors_consecPrimeProd, mem_image, mem_primesInIcc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨strictMono_nth_prime.monotone (mem_Icc.mp hj).1,
        strictMono_nth_prime.monotone (mem_Icc.mp hj).2, Nat.prime_nth_prime j⟩
    · rintro ⟨h1, h2, hpr⟩
      refine ⟨Nat.count Nat.Prime r, mem_Icc.mpr ⟨?_, ?_⟩, Nat.nth_count hpr⟩
      · by_contra hlt; push Not at hlt
        have : r < P := (Nat.nth_count hpr).symm ▸ strictMono_nth_prime hlt; omega
      · by_contra hgt; push Not at hgt
        have : Pf < r := (Nat.nth_count hpr).symm ▸ strictMono_nth_prime hgt; omega
  have hA_pos : 0 < A_k := consecPrimeProd_pos k f
  have hA_sq : Squarefree A_k := squarefree_consecPrimeProd k f
  have hD₁_pf : ∀ d ∈ D₁, ∀ q ∈ d.primeFactors, q ≤ 2 * X := fun d hd q hq ↦ by
    rcases hD₁_mem d hd with ⟨a, ha, t, ht, rfl⟩
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    rcases hq_pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hqa | hqt
    · rw [(Nat.prime_dvd_prime_iff_eq hq_pr (hT₀_mem a ha).1).mp hqa]; exact (hT₀_mem a ha).2.2
    · rcases (Prime.dvd_finsetProd_iff hq_pr.prime _).mp (hqt.trans ht) with ⟨r, hrS₁, hqr⟩
      have hr_eq := (Nat.prime_dvd_prime_iff_eq hq_pr (hS₁_prime r hrS₁)).mp hqr
      have hP_le_X : P ≤ X := Nat.le_floor <| by
        have : (1 : ℝ) ≤ (Real.log (P : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
        nlinarith
      have := (hS₁_bounds r hrS₁).2; omega
  set Z_q : ℕ := ⌊(P : ℝ) * √(P : ℝ)⌋₊
  set Q_k : Finset ℕ := primesInIcc (Z_q + 1) (2 * Z_q)
  obtain ⟨hZq_ge_16, hP_le_Zq, h2X_lt_Zq, h2Zq_le_Pf, hPf_le_sq, hP_108, hP_exp1000,
      hlogP_le_eighth, hsqrtP_ge, hsq_Zq⟩ := minimal_Zq_scale hP_ee hPf_lo hPf_hi hX_hi
  obtain ⟨hQ_card_1, hQ_card_2, hQ_card_3, hQ_card_ge, hW_gt_base⟩ :=
    minimal_Zq_card_bounds hZ₁ hP_ge_Z₁ hP_ee hPf_hi hU₀L₀_ge hP_le_Zq hP_108 hP_exp1000
      hlogP_le_eighth hsq_Zq
  have hQ_mem_A : ∀ q ∈ Q_k, q ∈ A_k.primeFactors := fun q hq ↦ by
    rcases mem_primesInIcc.mp hq with ⟨_, h2, hpr⟩
    exact (hA_pf_iff q).mpr (mem_primesInIcc.mpr ⟨by omega, h2.trans h2Zq_le_Pf, hpr⟩)
  have hW₁_gt : 4 * (2 * Z_q) ^ 3 ≤ U₁ - L₁ := by
    have hmul : σ 1 Q₁ * U₀ - σ 1 Q₁ * L₀ = σ 1 Q₁ * (U₀ - L₀) := (Nat.mul_sub _ _ _).symm
    calc 4 * (2 * Z_q) ^ 3 ≤ P ^ 5 * (U₀ - L₀) := hW_gt_base
      _ ≤ σ 1 Q₁ * (U₀ - L₀) := Nat.mul_le_mul_right _ hσQ₁_lo
      _ = U₁ - L₁ := hmul.symm
  have hS₁_sub_A : S₁ ⊆ A_k.primeFactors := fun q hq ↦ (hA_pf_iff q).mpr (mem_primesInIcc.mpr
    ⟨(hS₁_bounds q hq).1, (hS₁_bounds q hq).2.trans (by
      have hP_le_X : P ≤ X := Nat.le_floor <| by
        calc (P : ℝ) = (P : ℝ) * 1 := (mul_one _).symm
          _ ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 4 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [hlogP_106])) hP_pos.le
      omega), hS₁_prime q hq⟩)
  have hT₀_sub_A : T₀ ⊆ A_k.primeFactors := fun a ha ↦ (hA_pf_iff a).mpr (mem_primesInIcc.mpr
    ⟨(le_mul_of_one_le_left (Nat.zero_le P) (by decide : 1 ≤ 2)).trans (hT₀_mem a ha).2.1,
      (hT₀_mem a ha).2.2.trans h2X_le_Pf, (hT₀_mem a ha).1⟩)
  have hT₀_prod_dvd_A : ∀ a ∈ T₀, a * Q₁ ∣ A_k := fun a ha ↦ by
    have hcop : Nat.Coprime a Q₁ := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes (hT₀_mem a ha).1 (hS₁_prime q hq)).mpr fun h ↦ by
        have hP1 : 1 ≤ P := (Nat.prime_nth_prime k).one_le
        have := (hT₀_mem a ha).2.1; have := (hS₁_bounds q hq).2; omega
    have hQ₁_dvd_A : Q₁ ∣ A_k := Finset.prod_primes_dvd A_k (fun q hq ↦ (hS₁_prime q hq).prime)
      fun q hq ↦ Nat.dvd_of_mem_primeFactors (hS₁_sub_A (Finset.mem_coe.mp hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors (hT₀_sub_A ha)) hQ₁_dvd_A
  have hD₁_sub : D₁ ⊆ A_k.divisors.erase A_k := fun d hd ↦ by
    rcases hD₁_mem d hd with ⟨a, ha, t, ht, rfl⟩
    rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) hQ_card_ge) with ⟨q₀, hq₀⟩
    have hq₀_ndvd : ¬ q₀ ∣ a * t := fun hdvd ↦ by
      have hd_pos : 0 < a * t := Nat.mul_pos (hT₀_mem a ha).1.pos
        (Nat.pos_of_dvd_of_pos ht (prod_pos fun q hq ↦ (hS₁_prime q hq).pos))
      have h1 := hD₁_pf (a * t) hd q₀
        (Nat.mem_primeFactors.mpr ⟨(mem_primesInIcc.mp hq₀).2.2, hdvd, hd_pos.ne'⟩)
      have h2 := (mem_primesInIcc.mp hq₀).1; omega
    exact mem_erase.mpr
      ⟨fun heq ↦ hq₀_ndvd (heq ▸ Nat.dvd_of_mem_primeFactors (hQ_mem_A q₀ hq₀)),
      mem_divisors.mpr ⟨(Nat.mul_dvd_mul_left a ht).trans (hT₀_prod_dvd_A a ha), hA_pos.ne'⟩⟩
  set B₁ : Finset ℕ := (A_k.divisors.erase A_k) \ D₁
  have hcov_all := subsetSum_union_Icc_of_le_sum hD₁_cov (Nat.mul_le_mul_left _ hL₀U₀)
    disjoint_sdiff_self_right (minimal_abundant_B_step hA_sq hA_pos rfl
      (fun q hq ↦ (mem_primesInIcc.mp ((hA_pf_iff q).mp hq)).1)
      (fun q hq ↦ (mem_primesInIcc.mp ((hA_pf_iff q).mp hq)).2.1)
      hD₁_pf rfl hQ_mem_A h2X_lt_Zq hZq_ge_16 hPf_le_sq hQ_card_1 hQ_card_2 hQ_card_3
      (le_trans (by decide) hQ_card_ge) hW₁_gt)
  obtain ⟨_, h2E_eq⟩ := excess_pos_consecPrimeProd_zumkellerEndIndex hk1
  have hL₁_le_E : L₁ ≤ E := minimal_L1_le_E hP_ee rfl hL₀_hi hσQ₁_hi hP_108
    hlogP_le_eighth hsqrtP_ge (hexcess k hkk₀)
  have hE_le_U : E ≤ U₁ + ∑ e ∈ B₁, e := minimal_E_le_U hk1 rfl hD₁_sub hQ_mem_A
    (fun q hq ↦ hP_le_Zq.trans (by have := (mem_primesInIcc.mp hq).1; omega))
    (fun q hq ↦ (mem_primesInIcc.mp hq).2.2) hQ_card_ge hsum_D₁_lt_P12 h2E_eq
  rcases subsetSum_mono (union_subset hD₁_sub sdiff_subset)
    (hcov_all E (mem_Icc.mpr ⟨hL₁_le_E, hE_le_U⟩)) with ⟨S_E, hS_E_sub, hS_E_sum⟩
  rw [isZumkeller_iff_sigma_one]
  refine ⟨hA_pos, insert A_k S_E, insert_subset_iff.mpr
    ⟨mem_divisors_self A_k hA_pos.ne', hS_E_sub.trans (erase_subset _ _)⟩, ?_⟩
  rw [sum_insert (fun h ↦ (mem_erase.mp (hS_E_sub h)).1 rfl), hS_E_sum]
  have hAb : 2 * A_k ≤ σ 1 A_k := two_mul_le_sigma_one_consecPrimeProd_zumkellerEndIndex k
  have hhalf : 2 * E = σ 1 A_k - 2 * A_k := h2E_eq
  omega

end MinimalExistenceMain

end Nat
