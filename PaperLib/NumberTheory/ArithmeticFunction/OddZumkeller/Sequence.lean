module

public import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.Asymptotics

import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.BaseSubsetSum
import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.Existence

/-!
# Odd Zumkeller Consecutive Prime Products: Log Asymptotics and Iterated Sequence

Quadratic logarithmic asymptotics $\log A_k \asymp p_k^2$ and $\log C_k \asymp p_k^2$, together
with the iterated construction of a pairwise-coprime sequence $(z_t)_{t \ge 0}$ of odd squarefree
Zumkeller numbers satisfying $\varphi(z_t) / z_t > 3 / (2 \pi^2)$, strict superquadratic growth
$z_{t+1} > z_t^2$, and doubly-exponential upper bound $z_t \le \exp(\exp(D \cdot 2^{t+1}))$.

## Main declarations

- `Nat.exists_log_consecPrimeProd_zumkellerEndIndex_bounds`,
  `Nat.exists_log_oddZumkellerProd_bounds`:
  asymptotic bounds $\log A_k \asymp p_k^2$ and $\log C_k \asymp p_k^2$ for all sufficiently large
  $k$.
- `Nat.exists_seq_odd_isZumkeller_coprime_totient_and_bound`:
  there exist $z : \mathbb{N} \to \mathbb{N}$ and $D > 0$ such that every $z_t$ is an odd Zumkeller
  number, the $z_t$ are pairwise coprime, $\varphi(z_t) / z_t > 3 / (2 \pi^2)$,
  $(z_t)^2 < z_{t+1}$, and $z_t \le \exp(\exp(D \cdot 2^{t+1}))$.
-/

@[expose] public section

namespace Nat

open Finset

/-! ### Quadratic Logarithmic Growth $\log A_k \asymp \log C_k \asymp p_k^2$ -/

section LogConsecPrimeProdBounds

private theorem strictMono_nth_prime : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem log_four_le_two : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem log_consecPrimeProd_eq_sum {k m : ℕ} :
    Real.log (consecPrimeProd k m : ℝ) =
      ∑ p ∈ (Icc k m).image (Nat.nth Nat.Prime), Real.log (p : ℝ) := by
  rw [consecPrimeProd_def, Nat.cast_prod,
    Real.log_prod fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.prime_nth_prime j).ne_zero,
    sum_image fun _ _ _ _ h ↦ strictMono_nth_prime.injective h]

private theorem log_consecPrimeProd_le_log4_mul (k m : ℕ) :
    Real.log (consecPrimeProd k m : ℝ) ≤ Real.log 4 * (Nat.nth Nat.Prime m : ℝ) := by
  set N := Nat.nth Nat.Prime m
  have hsub : (Icc k m).image (Nat.nth Nat.Prime) ⊆ primesLE N := fun p hp ↦ by
    rcases mem_image.mp hp with ⟨j, hj, rfl⟩
    exact mem_primesLE.mpr
      ⟨strictMono_nth_prime.monotone (mem_Icc.mp hj).2, Nat.prime_nth_prime j⟩
  calc Real.log (consecPrimeProd k m : ℝ)
      = ∑ p ∈ (Icc k m).image (Nat.nth Nat.Prime), Real.log (p : ℝ) := log_consecPrimeProd_eq_sum
    _ ≤ ∑ p ∈ primesLE N, Real.log (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ Real.log_natCast_nonneg p
    _ = Chebyshev.theta (N : ℝ) := (Chebyshev.theta_eq_sum_primesLE_log N).symm
    _ ≤ Real.log 4 * (N : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)

private theorem half_nth_prime_le_log_consecPrimeProd {Z₀ : ℝ}
    (hθ : ∀ x : ℝ, Z₀ ≤ x → |Chebyshev.theta x - x| ≤ x / 10) {k m : ℕ}
    (hkm : zumkellerEndIndex k ≤ m)
    (hPk_exp : Real.exp 150 ≤ (Nat.nth Nat.Prime k : ℝ))
    (hPk_Z0 : Z₀ + 1 ≤ (Nat.nth Nat.Prime k : ℝ)) :
    (1 / 2 : ℝ) * (Nat.nth Nat.Prime (zumkellerEndIndex k) : ℝ) ≤
      Real.log (consecPrimeProd k m : ℝ) := by
  set f := zumkellerEndIndex k
  set Pk := Nat.nth Nat.Prime k
  set Pf := Nat.nth Nat.Prime f
  have hkf : k ≤ f := le_zumkellerEndIndex k
  have hPk_exp100 : Real.exp 100 ≤ (Pk : ℝ) :=
    (Real.exp_le_exp.mpr (by norm_num)).trans hPk_exp
  have hPf_lo := (exists_nth_prime_zumkellerEndIndex_bounds hPk_exp100).1
  have hsub : primesInIcc Pk Pf ⊆ (Icc k m).image (Nat.nth Nat.Prime) := fun p hp ↦ by
    rcases mem_primesInIcc.mp hp with ⟨h1, h2, hpr⟩
    rw [mem_image]
    refine ⟨Nat.count Nat.Prime p, mem_Icc.mpr ⟨?_, ?_⟩, Nat.nth_count hpr⟩
    · by_contra hlt; push Not at hlt
      have : p < Pk := (Nat.nth_count hpr).symm ▸ strictMono_nth_prime hlt; omega
    · by_contra hgt; push Not at hgt
      have : Pf < p := (Nat.nth_count hpr).symm ▸ strictMono_nth_prime (hkm.trans_lt hgt); omega
  have hsplit : ∑ p ∈ primesInIcc Pk Pf, Real.log (p : ℝ) =
      Chebyshev.theta (Pf : ℝ) - Chebyshev.theta ((Pk - 1 : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    have hPk_le : Pk ≤ Pf := strictMono_nth_prime.monotone hkf
    have hsub2 : primesLE (Pk - 1) ⊆ primesLE Pf := fun p hp ↦ by
      rw [mem_primesLE] at hp ⊢; exact ⟨by omega, hp.2⟩
    have hsdiff : primesLE Pf \ primesLE (Pk - 1) = primesInIcc Pk Pf := by
      ext p; simp only [mem_sdiff, mem_primesLE, mem_primesInIcc]
      have hPk_pos : 1 ≤ Pk := (Nat.prime_nth_prime k).one_le
      exact ⟨fun ⟨⟨h1, hp⟩, hnot⟩ ↦ ⟨by by_contra hlt; exact hnot ⟨by omega, hp⟩, h1, hp⟩,
        fun ⟨h1, h2, hp⟩ ↦ ⟨⟨h2, hp⟩, fun ⟨h3, _⟩ ↦ by omega⟩⟩
    rw [← hsdiff, sum_sdiff_eq_sub hsub2]
  have hPk_1 : 1 ≤ Pk := (Nat.prime_nth_prime k).one_le
  have hcast_sub : ((Pk - 1 : ℕ) : ℝ) = (Pk : ℝ) - 1 := by
    rw [Nat.cast_sub hPk_1, Nat.cast_one]
  have hθ1 := (abs_le.mp (hθ (Pf : ℝ) (by
    have hle : (Pk : ℝ) ≤ (Pf : ℝ) := Nat.cast_le.mpr (strictMono_nth_prime.monotone hkf)
    linarith))).1
  have hθ2 := (abs_le.mp (hθ ((Pk - 1 : ℕ) : ℝ) (by linarith))).2
  have hPk_small : (Pk : ℝ) ≤ (Pf : ℝ) / 4 := by
    have he18 : (4 : ℝ) ≤ Real.exp 18 := by linarith [Real.add_one_le_exp (18 : ℝ)]
    have heq : Real.exp (-132) * Real.exp 150 = Real.exp 18 := by rw [← Real.exp_add]; norm_num
    have h2 : 4 ≤ Real.exp (-132) * (Pk : ℝ) := by
      calc (4 : ℝ) ≤ Real.exp 18 := he18
        _ = Real.exp (-132) * Real.exp 150 := heq.symm
        _ ≤ Real.exp (-132) * (Pk : ℝ) :=
            mul_le_mul_of_nonneg_left hPk_exp (Real.exp_pos _).le
    have h1 : 4 * (Pk : ℝ) ≤ Real.exp (-132) * (Pk : ℝ) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ Pk from Nat.cast_nonneg _]
    linarith
  calc (1 / 2 : ℝ) * (Pf : ℝ)
      ≤ Chebyshev.theta (Pf : ℝ) - Chebyshev.theta ((Pk - 1 : ℕ) : ℝ) := by linarith
    _ = ∑ p ∈ primesInIcc Pk Pf, Real.log (p : ℝ) := hsplit.symm
    _ ≤ ∑ p ∈ (Icc k m).image (Nat.nth Nat.Prime), Real.log (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ Real.log_natCast_nonneg p
    _ = Real.log (consecPrimeProd k m : ℝ) := log_consecPrimeProd_eq_sum.symm

private theorem log_consecPrimeProd_bounds_of_ge {Z₀ : ℝ}
    (hθ : ∀ x : ℝ, Z₀ ≤ x → |Chebyshev.theta x - x| ≤ x / 10) {k m : ℕ}
    (hkm : zumkellerEndIndex k ≤ m) (hm : m ≤ zumkellerEndIndex k + 1)
    (hk : max (Nat.ceil (Real.exp 150)) (Nat.ceil Z₀ + 2) ≤ k) :
    (1 / 2) * Real.exp (-132) * (Nat.nth Nat.Prime k : ℝ) ^ 2 ≤
      Real.log (consecPrimeProd k m : ℝ) ∧
    Real.log (consecPrimeProd k m : ℝ) ≤
      2 * Real.exp 133 * (Nat.nth Nat.Prime k : ℝ) ^ 2 := by
  have hPk_exp : Real.exp 150 ≤ (Nat.nth Nat.Prime k : ℝ) := by
    have h1 : Nat.ceil (Real.exp 150) ≤ k := (le_max_left _ _).trans hk
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans (strictMono_nth_prime.id_le k)))
  have hPk_Z0 : Z₀ + 1 ≤ (Nat.nth Nat.Prime k : ℝ) := by
    have h1 : Nat.ceil Z₀ + 1 ≤ k := by have := (le_max_right _ _).trans hk; omega
    have h2 : Z₀ + 1 ≤ ((Nat.ceil Z₀ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil Z₀]
    exact h2.trans (Nat.cast_le.mpr (h1.trans (strictMono_nth_prime.id_le k)))
  have hPk_exp100 : Real.exp 100 ≤ (Nat.nth Nat.Prime k : ℝ) :=
    (Real.exp_le_exp.mpr (by norm_num)).trans hPk_exp
  obtain ⟨hPf_lo, hPf1_hi, _⟩ := exists_nth_prime_zumkellerEndIndex_bounds hPk_exp100
  have hlo := half_nth_prime_le_log_consecPrimeProd hθ hkm hPk_exp hPk_Z0
  have hhi := log_consecPrimeProd_le_log4_mul k m
  have hPm_le_Pf1 : (Nat.nth Nat.Prime m : ℝ) ≤
      (Nat.nth Nat.Prime (zumkellerEndIndex k + 1) : ℝ) :=
    Nat.cast_le.mpr (strictMono_nth_prime.monotone hm)
  have hlog4 := log_four_le_two
  refine ⟨by linarith, ?_⟩
  have hPm_nn : (0 : ℝ) ≤ Nat.nth Nat.Prime m := Nat.cast_nonneg _
  nlinarith

private theorem half_exp_neg_132_lt_two_mul_exp_133 :
    (1 / 2 : ℝ) * Real.exp (-132) < 2 * Real.exp 133 := by
  have h1 : Real.exp (-132) ≤ 1 := by
    rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (132 : ℝ)])
  have h2 : (1 : ℝ) < Real.exp 133 := by linarith [Real.add_one_le_exp (133 : ℝ)]
  linarith

/-- Asymptotic quadratic growth `log A_k ≍ p_k ^ 2`: there exist `c₁, c₂ > 0` and `k₀` such that
for all `k ≥ k₀`, `c₁ * p_k ^ 2 ≤ log A_k ≤ c₂ * p_k ^ 2`. -/
theorem exists_log_consecPrimeProd_zumkellerEndIndex_bounds :
    ∃ (c₁ c₂ : ℝ) (k₀ : ℕ), 0 < c₁ ∧ c₁ < c₂ ∧ ∀ k : ℕ, k₀ ≤ k →
      c₁ * (Nat.nth Nat.Prime k : ℝ) ^ 2 ≤
        Real.log (consecPrimeProd k (zumkellerEndIndex k) : ℝ) ∧
      Real.log (consecPrimeProd k (zumkellerEndIndex k) : ℝ) ≤
        c₂ * (Nat.nth Nat.Prime k : ℝ) ^ 2 := by
  obtain ⟨Z₀, _, hθ⟩ := exists_theta_sub_self_le
  exact ⟨(1 / 2) * Real.exp (-132), 2 * Real.exp 133,
    max (Nat.ceil (Real.exp 150)) (Nat.ceil Z₀ + 2), by positivity,
    half_exp_neg_132_lt_two_mul_exp_133,
    fun k hk ↦ log_consecPrimeProd_bounds_of_ge hθ le_rfl (Nat.le_succ _) hk⟩

/-- Asymptotic quadratic growth `log C_k ≍ p_k ^ 2`: there exist `c₁, c₂ > 0` and `k₀` such that
for all `k ≥ k₀`, `c₁ * p_k ^ 2 ≤ log (oddZumkellerProd k) ≤ c₂ * p_k ^ 2`. -/
theorem exists_log_oddZumkellerProd_bounds :
    ∃ (c₁ c₂ : ℝ) (k₀ : ℕ), 0 < c₁ ∧ c₁ < c₂ ∧ ∀ k : ℕ, k₀ ≤ k →
      c₁ * (Nat.nth Nat.Prime k : ℝ) ^ 2 ≤ Real.log (oddZumkellerProd k : ℝ) ∧
      Real.log (oddZumkellerProd k : ℝ) ≤ c₂ * (Nat.nth Nat.Prime k : ℝ) ^ 2 := by
  obtain ⟨Z₀, _, hθ⟩ := exists_theta_sub_self_le
  refine ⟨(1 / 2) * Real.exp (-132), 2 * Real.exp 133,
    max (Nat.ceil (Real.exp 150)) (Nat.ceil Z₀ + 2), by positivity,
    half_exp_neg_132_lt_two_mul_exp_133, fun k hk ↦ ?_⟩
  rw [oddZumkellerProd_def]
  exact log_consecPrimeProd_bounds_of_ge hθ (Nat.le_succ _) le_rfl hk

end LogConsecPrimeProdBounds

/-! ### Iterated Pairwise-Coprime Odd Zumkeller Sequence -/

section OddZumkellerSequence

private theorem sq_lt_oddZumkellerProd_next {Z₀ : ℝ}
    (hθ : ∀ x : ℝ, Z₀ ≤ x → |Chebyshev.theta x - x| ≤ x / 10) {k : ℕ}
    (hPk_exp : Real.exp 150 ≤ (Nat.nth Nat.Prime (zumkellerEndIndex k + 2) : ℝ))
    (hPk_Z0 : Z₀ + 1 ≤ (Nat.nth Nat.Prime (zumkellerEndIndex k + 2) : ℝ)) :
    (oddZumkellerProd k) ^ 2 < oddZumkellerProd (zumkellerEndIndex k + 2) := by
  set z₀ := oddZumkellerProd k
  set z₁ := oddZumkellerProd (zumkellerEndIndex k + 2)
  set Pf1 := Nat.nth Nat.Prime (zumkellerEndIndex k + 1)
  set Ps1 := Nat.nth Nat.Prime (zumkellerEndIndex k + 2)
  set Pf_next := Nat.nth Nat.Prime (zumkellerEndIndex (zumkellerEndIndex k + 2))
  have hz₀_pos : (0 : ℝ) < z₀ := Nat.cast_pos.mpr (oddZumkellerProd_pos k)
  have hz₁_pos : (0 : ℝ) < z₁ := Nat.cast_pos.mpr (oddZumkellerProd_pos _)
  have hPf1_lt_Ps1 : Pf1 < Ps1 := strictMono_nth_prime (by omega)
  have hPs1_exp100 : Real.exp 100 ≤ (Ps1 : ℝ) :=
    (Real.exp_le_exp.mpr (by norm_num)).trans hPk_exp
  have hPf_next_lo := (exists_nth_prime_zumkellerEndIndex_bounds hPs1_exp100).1
  have hlog_z₁_ge : (1 / 2 : ℝ) * (Pf_next : ℝ) ≤ Real.log (z₁ : ℝ) := by
    rw [show z₁ = consecPrimeProd (zumkellerEndIndex k + 2)
      (zumkellerEndIndex (zumkellerEndIndex k + 2) + 1) from oddZumkellerProd_def _]
    exact half_nth_prime_le_log_consecPrimeProd hθ (Nat.le_succ _) hPk_exp hPk_Z0
  have hlog_z₀_le : Real.log (z₀ : ℝ) ≤ Real.log 4 * (Pf1 : ℝ) := by
    rw [show z₀ = consecPrimeProd k (zumkellerEndIndex k + 1) from oddZumkellerProd_def k]
    exact log_consecPrimeProd_le_log4_mul k (zumkellerEndIndex k + 1)
  have hlog4 := log_four_le_two
  have hlog_lt : 2 * Real.log (z₀ : ℝ) < Real.log (z₁ : ℝ) := by
    have he18 : (9 : ℝ) ≤ Real.exp 18 := by linarith [Real.add_one_le_exp (18 : ℝ)]
    have heq : Real.exp (-132) * Real.exp 150 = Real.exp 18 := by rw [← Real.exp_add]; norm_num
    have h2 : 9 ≤ Real.exp (-132) * (Ps1 : ℝ) := by
      calc (9 : ℝ) ≤ Real.exp 18 := he18
        _ = Real.exp (-132) * Real.exp 150 := heq.symm
        _ ≤ Real.exp (-132) * (Ps1 : ℝ) :=
            mul_le_mul_of_nonneg_left hPk_exp (Real.exp_pos _).le
    have hPs1_pos : (0 : ℝ) < Ps1 := Nat.cast_pos.mpr (Nat.prime_nth_prime _).pos
    have h1 : 4 * (Pf1 : ℝ) < (1 / 2 : ℝ) * (Pf_next : ℝ) := by
      have hle : (Pf1 : ℝ) < (Ps1 : ℝ) := Nat.cast_lt.mpr hPf1_lt_Ps1
      nlinarith
    have hPf1_nn : (0 : ℝ) ≤ Pf1 := Nat.cast_nonneg _
    nlinarith
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rw [show 2 * Real.log (z₀ : ℝ) = Real.log ((z₀ : ℝ) ^ 2) by
      rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (pow_pos hz₀_pos 2), Real.exp_log hz₁_pos] at hexp
  exact_mod_cast hexp

private theorem oddZumkellerProd_doubly_exp_bound {s₀ : ℕ}
    (s : ℕ → ℕ) (hs_zero : s 0 = s₀)
    (hs_succ : ∀ t, s (t + 1) = zumkellerEndIndex (s t) + 2)
    (hp_exp100 : ∀ t, Real.exp 100 ≤ (Nat.nth Nat.Prime (s t) : ℝ)) (t : ℕ) :
    (oddZumkellerProd (s t) : ℝ) ≤
      Real.exp (Real.exp ((Real.log (Nat.nth Nat.Prime s₀ : ℝ) + 270) * (2 : ℝ) ^ (t + 1))) := by
  set D : ℝ := Real.log (Nat.nth Nat.Prime s₀ : ℝ) + 270
  have hrec : ∀ n : ℕ,
      Real.log (Nat.nth Nat.Prime (s n) : ℝ) + 134 ≤
        (Real.log (Nat.nth Nat.Prime s₀ : ℝ) + 134) * (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp [hs_zero]
    | succ m ih =>
      have hlog_f1 := (exists_nth_prime_zumkellerEndIndex_bounds (hp_exp100 m)).2.2
      have hstep : Nat.nth Nat.Prime (s (m + 1)) ≤
          2 * Nat.nth Nat.Prime (zumkellerEndIndex (s m) + 1) := by
        rw [hs_succ]; exact nth_prime_succ_le_two_mul _
      have hlog_step : Real.log (Nat.nth Nat.Prime (s (m + 1)) : ℝ) ≤
          2 * Real.log (Nat.nth Nat.Prime (s m) : ℝ) + 134 := by
        have hpos1 : (0 : ℝ) < Nat.nth Nat.Prime (s (m + 1)) :=
          Nat.cast_pos.mpr (Nat.prime_nth_prime _).pos
        have hpos2 : (0 : ℝ) < Nat.nth Nat.Prime (zumkellerEndIndex (s m) + 1) :=
          Nat.cast_pos.mpr (Nat.prime_nth_prime _).pos
        calc Real.log (Nat.nth Nat.Prime (s (m + 1)) : ℝ)
            ≤ Real.log (2 * (Nat.nth Nat.Prime (zumkellerEndIndex (s m) + 1) : ℝ)) :=
                Real.log_le_log hpos1 (by exact_mod_cast hstep)
          _ = Real.log 2 + Real.log (Nat.nth Nat.Prime (zumkellerEndIndex (s m) + 1) : ℝ) :=
                Real.log_mul (by norm_num) hpos2.ne'
          _ ≤ 2 * Real.log (Nat.nth Nat.Prime (s m) : ℝ) + 134 := by
                linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [pow_succ]; linarith
  have hPf1_hi := (exists_nth_prime_zumkellerEndIndex_bounds (hp_exp100 t)).2.1
  have hzt_pos : (0 : ℝ) < oddZumkellerProd (s t) := Nat.cast_pos.mpr (oddZumkellerProd_pos (s t))
  have hpt_pos : (0 : ℝ) < Nat.nth Nat.Prime (s t) := Nat.cast_pos.mpr (Nat.prime_nth_prime _).pos
  have hlog4 := log_four_le_two
  have hlog_zt : Real.log (oddZumkellerProd (s t) : ℝ) ≤ Real.exp (D * (2 : ℝ) ^ (t + 1)) := by
    have h1 : Real.log (oddZumkellerProd (s t) : ℝ) ≤
        2 * Real.exp 133 * (Nat.nth Nat.Prime (s t) : ℝ) ^ 2 := by
      have hle : Real.log (oddZumkellerProd (s t) : ℝ) ≤
          Real.log 4 * (Nat.nth Nat.Prime (zumkellerEndIndex (s t) + 1) : ℝ) := by
        rw [oddZumkellerProd_def]
        exact log_consecPrimeProd_le_log4_mul (s t) (zumkellerEndIndex (s t) + 1)
      have hnn : (0 : ℝ) ≤ Nat.nth Nat.Prime (zumkellerEndIndex (s t) + 1) := Nat.cast_nonneg _
      nlinarith only [hle, hlog4, hPf1_hi, hnn]
    have h2 : 2 * Real.exp 133 * (Nat.nth Nat.Prime (s t) : ℝ) ^ 2 ≤
        Real.exp (2 * Real.log (Nat.nth Nat.Prime (s t) : ℝ) + 134) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have heq : Real.exp (2 * Real.log (Nat.nth Nat.Prime (s t) : ℝ) + 134) =
          Real.exp 1 * Real.exp 133 * (Nat.nth Nat.Prime (s t) : ℝ) ^ 2 := by
        rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hpt_pos,
          show (134 : ℝ) = 1 + 133 by norm_num, Real.exp_add]; ring
      rw [heq]; nlinarith [Real.exp_pos 133, sq_nonneg (Nat.nth Nat.Prime (s t) : ℝ)]
    have h3 : 2 * Real.log (Nat.nth Nat.Prime (s t) : ℝ) + 134 ≤ D * (2 : ℝ) ^ (t + 1) := by
      have hr := hrec t
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      rw [pow_succ]; dsimp only [D]; nlinarith
    exact h1.trans (h2.trans (Real.exp_le_exp.mpr h3))
  rw [← Real.exp_log hzt_pos]
  exact Real.exp_le_exp.mpr hlog_zt

/-- There exists a pairwise-coprime sequence of odd Zumkeller numbers `z t` with Euler totient
ratio strictly exceeding `3 / (2 * π^2)`, strict superquadratic growth `(z t) ^ 2 < z (t + 1)`,
and doubly-exponential upper bound `z t ≤ exp (exp (D * 2 ^ (t + 1)))`. -/
theorem exists_seq_odd_isZumkeller_coprime_totient_and_bound :
    ∃ (z : ℕ → ℕ) (D : ℝ), 0 < D ∧
      (∀ t : ℕ, Odd (z t)) ∧
      (∀ t : ℕ, (z t).IsZumkeller) ∧
      Pairwise (fun i j ↦ Nat.Coprime (z i) (z j)) ∧
      (∀ t : ℕ, 3 / (2 * Real.pi ^ 2) < ((z t).totient : ℝ) / (z t : ℝ)) ∧
      (∀ t : ℕ, (z t) ^ 2 < z (t + 1)) ∧
      (∀ t : ℕ, (z t : ℝ) ≤ Real.exp (Real.exp (D * (2 : ℝ) ^ (t + 1)))) := by
  obtain ⟨k₁, _, hk₁_zum⟩ := exists_isZumkeller_oddZumkellerProd
  obtain ⟨Z₀, _, hθ⟩ := exists_theta_sub_self_le
  set s₀ : ℕ := max (k₁ + 1) (max (Nat.ceil (Real.exp 150)) (Nat.ceil Z₀ + 2))
  let s : ℕ → ℕ := Nat.rec s₀ fun _ prev ↦ zumkellerEndIndex prev + 2
  let z : ℕ → ℕ := fun t ↦ oddZumkellerProd (s t)
  have hs_succ : ∀ t, s (t + 1) = zumkellerEndIndex (s t) + 2 := fun _ ↦ rfl
  have hs_strictMono : StrictMono s := strictMono_nat_of_lt_succ fun t ↦ by
    rw [hs_succ]; have := le_zumkellerEndIndex (s t); omega
  have hs_ge_s₀ : ∀ t, s₀ ≤ s t := fun t ↦ hs_strictMono.monotone (Nat.zero_le t)
  have hs_gt_k₁ : ∀ t, k₁ < s t := fun t ↦ by have := hs_ge_s₀ t; omega
  have hp_ge_exp150 : ∀ t, Real.exp 150 ≤ (Nat.nth Nat.Prime (s t) : ℝ) := fun t ↦ by
    have h1 : Nat.ceil (Real.exp 150) ≤ s t := by have := hs_ge_s₀ t; omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans (strictMono_nth_prime.id_le (s t))))
  have hp_ge_Z0 : ∀ t, Z₀ + 1 ≤ (Nat.nth Nat.Prime (s t) : ℝ) := fun t ↦ by
    have h1 : Nat.ceil Z₀ + 1 ≤ s t := by have := hs_ge_s₀ t; omega
    have h2 : Z₀ + 1 ≤ ((Nat.ceil Z₀ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil Z₀]
    exact h2.trans (Nat.cast_le.mpr (h1.trans (strictMono_nth_prime.id_le (s t))))
  set D : ℝ := Real.log (Nat.nth Nat.Prime s₀ : ℝ) + 270
  have hD_pos : 0 < D := by
    have : (0 : ℝ) ≤ Real.log (Nat.nth Nat.Prime s₀ : ℝ) := Real.log_natCast_nonneg _
    linarith
  refine ⟨z, D, hD_pos, fun t ↦ oddZumkellerProd_odd (by have := hs_gt_k₁ t; omega),
    fun t ↦ hk₁_zum (s t) (hs_gt_k₁ t), ?_,
    fun t ↦ three_div_two_pi_sq_lt_totient_div_oddZumkellerProd (by have := hs_gt_k₁ t; omega),
    fun t ↦ sq_lt_oddZumkellerProd_next hθ (hp_ge_exp150 (t + 1)) (hp_ge_Z0 (t + 1)),
    oddZumkellerProd_doubly_exp_bound s rfl hs_succ fun t ↦
      (Real.exp_le_exp.mpr (by norm_num)).trans (hp_ge_exp150 t)⟩
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have hle : zumkellerEndIndex (s i) + 1 < s j := by
    have hmono : s (i + 1) ≤ s j := hs_strictMono.monotone (by omega : i + 1 ≤ j)
    rw [hs_succ] at hmono; omega
  dsimp only [z]
  rw [oddZumkellerProd_def, oddZumkellerProd_def, consecPrimeProd_def, consecPrimeProd_def]
  refine Nat.Coprime.prod_left fun a ha ↦ Nat.Coprime.prod_right fun b hb ↦ ?_
  rw [mem_Icc] at ha hb
  exact (Nat.coprime_primes (Nat.prime_nth_prime a) (Nat.prime_nth_prime b)).mpr
    fun h ↦ by have := strictMono_nth_prime.injective h; omega

end OddZumkellerSequence

end Nat
