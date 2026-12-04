module

public import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.Asymptotics

import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.BaseSubsetSum
import PaperLib.NumberTheory.EulerProduct.MeisselMertens

/-!
# Odd Zumkeller Consecutive Prime Products: Existence

Construction (under standard Lean axioms) showing that for all sufficiently large starting prime
indices $k$, the odd
squarefree consecutive prime product $C_k = p_k p_{k+1} \cdots p_{f(k)+1}$ is a Zumkeller number.

## Main declarations

- `Nat.exists_isZumkeller_oddZumkellerProd`:
  for all sufficiently large $k$, $C_k = \mathrm{oddZumkellerProd}(k)$ is an odd Zumkeller number.
-/

@[expose] public section

namespace Nat

open Finset
open scoped ArithmeticFunction.sigma

/-! ### Divisor Excess and Elementary Symmetric Helpers -/

section OddZumkellerHelpers

private theorem strictMono_nth_prime : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem sum_powersetCard_three_identities (S : Finset ℕ) (f : ℕ → ℝ) :
    2 * (∑ T ∈ S.powersetCard 2, ∏ x ∈ T, f x) = (∑ x ∈ S, f x) ^ 2 - ∑ x ∈ S, (f x) ^ 2 ∧
      6 * (∑ T ∈ S.powersetCard 3, ∏ x ∈ T, f x) = (∑ x ∈ S, f x) ^ 3 -
        3 * (∑ x ∈ S, f x) * (∑ x ∈ S, (f x) ^ 2) + 2 * ∑ x ∈ S, (f x) ^ 3 := by
  classical
  have hstep : ∀ (a : ℕ) (s : Finset ℕ) (ha : a ∉ s) (m : ℕ),
      ∑ T ∈ (insert a s).powersetCard (m + 1), ∏ x ∈ T, f x =
        f a * (∑ T ∈ s.powersetCard m, ∏ x ∈ T, f x) +
          ∑ T ∈ s.powersetCard (m + 1), ∏ x ∈ T, f x := fun a s ha m ↦ by
    rw [powersetCard_succ_insert ha, sum_union]
    · rw [add_comm, sum_image]
      · rw [mul_sum]
        refine congrArg (· + _) (sum_congr rfl fun T hT ↦
          prod_insert fun h ↦ ha ((mem_powersetCard.mp hT).1 h))
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha₁ : a ∉ T₁ := fun h ↦ ha ((mem_powersetCard.mp hT₁).1 h)
        have ha₂ : a ∉ T₂ := fun h ↦ ha ((mem_powersetCard.mp hT₂).1 h)
        simpa [erase_insert ha₁, erase_insert ha₂] using congrArg (fun u ↦ u.erase a) heq
    · rw [disjoint_left]; intro T hT₁ hT₂
      rcases mem_image.mp hT₂ with ⟨U, _, rfl⟩
      exact ha ((mem_powersetCard.mp hT₁).1 (mem_insert_self a U))
  induction S using Finset.induction_on with
  | empty =>
    have hempty : ∀ m, 0 < m → powersetCard m (∅ : Finset ℕ) = ∅ := fun m hm ↦
      eq_empty_of_forall_notMem fun T hT ↦ by
        have := (mem_powersetCard.mp hT).2
        simp [subset_empty.mp (mem_powersetCard.mp hT).1] at this; omega
    simp [hempty 2 (by omega), hempty 3 (by omega)]
  | @insert a s ha ih =>
    have h1 : ∑ T ∈ s.powersetCard 1, ∏ x ∈ T, f x = ∑ x ∈ s, f x := by
      rw [powersetCard_one, sum_map]; exact sum_congr rfl fun x _ ↦ prod_singleton f x
    rw [hstep a s ha 1, hstep a s ha 2, h1, sum_insert ha, sum_insert ha, sum_insert ha]
    exact ⟨by linear_combination ih.1, by linear_combination 3 * f a * ih.1 + ih.2⟩

private theorem sum_inv_primes_le_of_prod_le {S : Finset ℕ} {P X : ℕ}
    (hP2 : 2 ≤ P) (hPX : P ≤ X) (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, P ≤ p) :
    ∑ p ∈ S, (1 / (p : ℝ)) ≤
      (Real.log (Real.log (X : ℝ)) - Real.log (Real.log (P : ℝ))) + 31 / Real.log (P : ℝ) +
        Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / ((X : ℝ) * Real.log (X : ℝ)) := by
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hP2R : (2 : ℝ) ≤ P := by exact_mod_cast hP2
  have hX2R : (2 : ℝ) ≤ X := by exact_mod_cast (hP2.trans hPX)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hsplit : ∑ p ∈ S, (1 / (p : ℝ)) =
      ∑ p ∈ S.filter (· ≤ X), (1 / (p : ℝ)) + ∑ p ∈ S.filter (X < ·), (1 / (p : ℝ)) := by
    rw [← sum_union (disjoint_left.mpr fun p h1 h2 ↦ by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
    congr 1; ext p; simp only [mem_union, mem_filter]
    exact ⟨fun hp ↦ (le_or_gt p X).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
      fun h ↦ by rcases h with ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp⟩
  have h1 : ∑ p ∈ S.filter (· ≤ X), (1 / (p : ℝ)) ≤
      (Real.log (Real.log (X : ℝ)) - Real.log (Real.log (P : ℝ))) + 31 / Real.log (P : ℝ) := by
    have hsub : S.filter (· ≤ X) ⊆ insert P (primesLE X \ primesLE P) := fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpS, hpX⟩
      have hpP := hS_ge p hpS
      by_cases hpeq : p = P
      · subst hpeq; exact mem_insert_self p _
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨hpX, hS_prime p hpS⟩,
          fun h ↦ by have := (mem_primesLE.mp h).1; omega⟩)
    have hsub_le : primesLE P ⊆ primesLE X := fun p hp ↦ by
      rw [mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hPX, hp.2⟩
    have hnotmem : P ∉ primesLE X \ primesLE P := fun h ↦
      (mem_sdiff.mp h).2 (mem_primesLE.mpr ⟨le_rfl, (mem_primesLE.mp (mem_sdiff.mp h).1).2⟩)
    have hle1 : ∑ p ∈ S.filter (· ≤ X), (1 / (p : ℝ)) ≤ 1 / (P : ℝ) +
        (EulerProduct.mertensSecondSum (X : ℝ) - EulerProduct.mertensSecondSum (P : ℝ)) := by
      calc ∑ p ∈ S.filter (· ≤ X), (1 / (p : ℝ))
          ≤ ∑ p ∈ insert P (primesLE X \ primesLE P), (1 / (p : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = 1 / (P : ℝ) + (EulerProduct.mertensSecondSum (X : ℝ) -
              EulerProduct.mertensSecondSum (P : ℝ)) := by
            rw [sum_insert hnotmem, sum_sdiff_eq_sub hsub_le, EulerProduct.mertensSecondSum_eq,
              EulerProduct.mertensSecondSum_eq, Nat.floor_natCast, Nat.floor_natCast]
    have hMM_X := (abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hX2R)).2
    have hMM_P := (abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hP2R)).1
    have h15 : 15 / Real.log (X : ℝ) ≤ 15 / Real.log (P : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hlogP_pos
        (Real.log_le_log hP_pos (Nat.cast_le.mpr hPX))
    have hinvP : 1 / (P : ℝ) ≤ 1 / Real.log (P : ℝ) :=
      one_div_le_one_div_of_le hlogP_pos (by linarith [Real.log_le_sub_one_of_pos hP_pos])
    linarith [show 31 / Real.log (P : ℝ) =
      15 / Real.log (P : ℝ) + 15 / Real.log (P : ℝ) + 1 / Real.log (P : ℝ) by ring]
  have h2 : ∑ p ∈ S.filter (X < ·), (1 / (p : ℝ)) ≤
      Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / ((X : ℝ) * Real.log (X : ℝ)) := by
    rw [Nat.cast_prod,
      Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (hS_prime p hp).ne_zero, sum_div]
    calc ∑ p ∈ S.filter (X < ·), (1 / (p : ℝ))
        ≤ ∑ p ∈ S.filter (X < ·), Real.log (p : ℝ) / ((X : ℝ) * Real.log (X : ℝ)) :=
          sum_le_sum fun p hp ↦ by
            have hpX : (X : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (mem_filter.mp hp).2.le
            rw [div_le_div_iff₀ (by linarith) (mul_pos hX_pos hlogX_pos)]
            nlinarith [Real.log_le_log hX_pos hpX]
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) / ((X : ℝ) * Real.log (X : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ S) fun p _ _ ↦
            div_nonneg (Real.log_natCast_nonneg p) (mul_pos hX_pos hlogX_pos).le
  linarith

private theorem sum_inv_sdiff_le_quarter {S : Finset ℕ} {P : ℕ}
    (hP_ee : Real.exp (Real.exp 80) ≤ (P : ℝ))
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, P ≤ p)
    (hlog_prod : Real.log ((∏ p ∈ S, p : ℕ) : ℝ) ≤
      16 * Real.exp 70 * (P : ℝ) * (Real.log (P : ℝ)) ^ (3 / 2 : ℝ)) :
    ∑ p ∈ S, (1 / (p : ℝ)) ≤ 1 / 4 := by
  obtain ⟨hlogP_ee, hlogP_106, hP_100, _⟩ := exp_ee80_bounds hP_ee
  have hP_ge_100 : (100 : ℝ) ≤ (P : ℝ) := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hP_pos : (0 : ℝ) < P := by linarith
  have hlogP_pos : 0 < Real.log (P : ℝ) := by linarith
  have hP2 : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  set Xc : ℕ := ⌈(P : ℝ) * (Real.log (P : ℝ)) ^ 2⌉₊
  have hXc_lo : (P : ℝ) * (Real.log (P : ℝ)) ^ 2 ≤ (Xc : ℝ) := Nat.le_ceil _
  have hXc_hi : (Xc : ℝ) ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hlogP_sq : (1 : ℝ) ≤ (Real.log (P : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
  have hPXc : P ≤ Xc := by
    exact_mod_cast (by nlinarith only [hP_pos, hlogP_sq, hXc_lo] : (P : ℝ) ≤ Xc)
  have hXc_pos : (0 : ℝ) < Xc := lt_of_lt_of_le hP_pos (Nat.cast_le.mpr hPXc)
  have hlogXc_ge : Real.log (P : ℝ) ≤ Real.log (Xc : ℝ) :=
    Real.log_le_log hP_pos (Nat.cast_le.mpr hPXc)
  have hlogXc_pos : 0 < Real.log (Xc : ℝ) := lt_of_lt_of_le hlogP_pos hlogXc_ge
  have hlogXc_hi : Real.log (Xc : ℝ) ≤ Real.log (P : ℝ) * (1 + 1 / 20) := by
    have hXc_le2 : (Xc : ℝ) ≤ 2 * (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by
      nlinarith only [hXc_hi, hP_ge_100, hlogP_sq]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hloglog : Real.log (Real.log (P : ℝ)) ≤ Real.log (P : ℝ) / 50 := by
      have h1 := Real.log_le_rpow_div hlogP_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
      have h2 : (100 : ℝ) ≤ (Real.log (P : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow,
          show (100 : ℝ) = Real.sqrt (100 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have h3 : (Real.log (P : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (P : ℝ)) ^ (1 / 2 : ℝ) =
          Real.log (P : ℝ) := by rw [← Real.rpow_add hlogP_pos]; norm_num
      nlinarith only [h1, h2, h3, hlogP_pos]
    calc Real.log (Xc : ℝ) ≤ Real.log (2 * (P : ℝ) * (Real.log (P : ℝ)) ^ 2) :=
          Real.log_le_log hXc_pos hXc_le2
      _ = Real.log 2 + Real.log (P : ℝ) + 2 * Real.log (Real.log (P : ℝ)) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) hP_pos.ne', Real.log_pow]; push_cast; ring
      _ ≤ Real.log (P : ℝ) * (1 + 1 / 20) := by linarith
  have hterm1 : Real.log (Real.log (Xc : ℝ)) - Real.log (Real.log (P : ℝ)) ≤ 1 / 20 := by
    rw [← Real.log_div hlogXc_pos.ne' hlogP_pos.ne']
    have hdiv : Real.log (Xc : ℝ) / Real.log (P : ℝ) ≤ 1 + 1 / 20 :=
      (div_le_iff₀ hlogP_pos).mpr (by linarith)
    exact (Real.log_le_log (_root_.div_pos hlogXc_pos hlogP_pos) hdiv).trans
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 20)])
  have hterm2 : 31 / Real.log (P : ℝ) ≤ 1 / 20 := by rw [div_le_iff₀ hlogP_pos]; linarith
  have hterm3 : Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / ((Xc : ℝ) * Real.log (Xc : ℝ)) ≤ 1 / 20 := by
    have hden_ge : (P : ℝ) * (Real.log (P : ℝ)) ^ 3 ≤ (Xc : ℝ) * Real.log (Xc : ℝ) := by
      have := mul_le_mul hXc_lo hlogXc_ge hlogP_pos.le (by positivity)
      linarith [show (P : ℝ) * (Real.log (P : ℝ)) ^ 3 =
        ((P : ℝ) * (Real.log (P : ℝ)) ^ 2) * Real.log (P : ℝ) by ring]
    have hpow_eq : (Real.log (P : ℝ)) ^ (3 / 2 : ℝ) * (Real.log (P : ℝ)) ^ (3 / 2 : ℝ) =
        (Real.log (P : ℝ)) ^ 3 := by
      rw [← Real.rpow_add hlogP_pos, show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    have he10 : (1000 : ℝ) ≤ Real.exp 10 := by
      have := Real.pow_div_factorial_le_exp 10 (by norm_num) 6
      norm_num [Nat.factorial] at this; linarith
    have hpow_ge : 320 * Real.exp 70 ≤ (Real.log (P : ℝ)) ^ (3 / 2 : ℝ) := by
      have h1 : Real.exp 80 ≤ (Real.log (P : ℝ)) ^ (3 / 2 : ℝ) :=
        hlogP_ee.trans ((Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
      have h2 : Real.exp 70 * Real.exp 10 = Real.exp 80 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, h2, he10, Real.exp_pos 70]
    rw [div_le_iff₀ (mul_pos hXc_pos hlogXc_pos)]
    have h1 : 16 * Real.exp 70 * (P : ℝ) ≤
        1 / 20 * ((P : ℝ) * (Real.log (P : ℝ)) ^ (3 / 2 : ℝ)) := by nlinarith only [hpow_ge, hP_pos]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlogP_pos.le (3 / 2 : ℝ))
    linarith [show 1 / 20 * ((P : ℝ) * (Real.log (P : ℝ)) ^ (3 / 2 : ℝ)) *
      (Real.log (P : ℝ)) ^ (3 / 2 : ℝ) = 1 / 20 * ((P : ℝ) * (Real.log (P : ℝ)) ^ 3) by
        rw [← hpow_eq]; ring]
  linarith [sum_inv_primes_le_of_prod_le hP2 hPXc hS_prime hS_ge]

end OddZumkellerHelpers

/-! ### Odd Zumkeller Property for `oddZumkellerProd` -/

section OddZumkellerMain

private theorem oddZumkellerProd_log_M0_and_sigma_Q {k : ℕ} {T₀ : Finset ℕ} {Q : ℕ}
    (hP_ee : Real.exp (Real.exp 80) ≤ (Nat.nth Nat.Prime k : ℝ))
    (hT₀_mem : ∀ p ∈ T₀, p.Prime ∧ 2 * Nat.nth Nat.Prime k ≤ p ∧
      p ≤ 2 * ⌊(Nat.nth Nat.Prime k : ℝ) * (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 4⌋₊)
    (hT₀_card_hi : (T₀.card : ℝ) ≤ 2 * Real.exp 70 * (Nat.nth Nat.Prime k : ℝ) *
      Real.sqrt (Real.log (Nat.nth Nat.Prime k : ℝ)))
    (hC_eq : oddZumkellerProd k = (∏ p ∈ T₀, p) * Q)
    (hM₀Q_cop : Nat.Coprime (∏ p ∈ T₀, p) Q) :
    Real.log ((∏ p ∈ T₀, p : ℕ) : ℝ) ≤ 6 * Real.exp 70 * (Nat.nth Nat.Prime k : ℝ) *
        (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ (3 / 2 : ℝ) ∧ 3 * Q ≤ 2 * σ 1 Q := by
  set P := Nat.nth Nat.Prime k
  set X : ℕ := ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊
  set M₀ : ℕ := ∏ p ∈ T₀, p
  obtain ⟨_, hlogP_106, hP_100, hlog_pow4_le⟩ := exp_ee80_bounds hP_ee
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hlogP_pos : 0 < Real.log (P : ℝ) := by linarith
  have hX_hi : (X : ℝ) ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 4 := Nat.floor_le (by positivity)
  have hM₀_pos : 0 < M₀ := prod_pos fun p hp ↦ (hT₀_mem p hp).1.pos
  have hlogM₀ : Real.log (M₀ : ℝ) ≤
      6 * Real.exp 70 * (P : ℝ) * (Real.log (P : ℝ)) ^ (3 / 2 : ℝ) := by
    have hlog2X : Real.log ((2 * X : ℕ) : ℝ) ≤ 3 * Real.log (P : ℝ) := by
      have h1 : ((2 * X : ℕ) : ℝ) ≤ (P : ℝ) ^ 3 := by
        have he : Real.exp (-134) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 134) (by norm_num)]
          linarith [Real.add_one_le_exp (134 : ℝ)]
        have h2 : (2 : ℝ) * (X : ℝ) ≤ (P : ℝ) ^ 2 := by
          nlinarith only [hX_hi, hlog_pow4_le, he, hP_pos]
        push_cast; nlinarith only [h2, hP1]
      have hX_pos : (0 : ℝ) < X := by
        have : (1 : ℝ) ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 4 := by
          nlinarith only [hP1, one_le_pow₀ (show (1 : ℝ) ≤ Real.log (P : ℝ) by linarith) (n := 4)]
        exact_mod_cast Nat.floor_pos.mpr this
      calc Real.log ((2 * X : ℕ) : ℝ) ≤ Real.log ((P : ℝ) ^ 3) :=
            Real.log_le_log (by push_cast; linarith) h1
        _ = 3 * Real.log (P : ℝ) := by rw [Real.log_pow]; push_cast; ring
    have hpow : (Real.log (P : ℝ)) ^ (1 / 2 : ℝ) * Real.log (P : ℝ) =
        (Real.log (P : ℝ)) ^ (3 / 2 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log (P : ℝ))]
      rw [← Real.rpow_add hlogP_pos]; norm_num
    rw [Nat.cast_prod,
      Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (hT₀_mem p hp).1.ne_zero]
    calc ∑ p ∈ T₀, Real.log (p : ℝ)
        ≤ ∑ _p ∈ T₀, (3 * Real.log (P : ℝ)) := sum_le_sum fun p hp ↦
            (Real.log_le_log (Nat.cast_pos.mpr (hT₀_mem p hp).1.pos)
              (Nat.cast_le.mpr (hT₀_mem p hp).2.2)).trans hlog2X
      _ = (T₀.card : ℝ) * (3 * Real.log (P : ℝ)) := by simp
      _ ≤ (2 * Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ))) * (3 * Real.log (P : ℝ)) :=
          mul_le_mul_of_nonneg_right hT₀_card_hi (by positivity)
      _ = 6 * Real.exp 70 * (P : ℝ) * (Real.log (P : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← hpow]; ring
  have hsumT₀ : ∑ p ∈ T₀, (1 / (p : ℝ)) ≤ 1 / 4 := by
    have hnn : 0 ≤ Real.exp 70 * (P : ℝ) * (Real.log (P : ℝ)) ^ (3 / 2 : ℝ) := by positivity
    exact sum_inv_sdiff_le_quarter hP_ee (fun p hp ↦ (hT₀_mem p hp).1)
      (fun p hp ↦ by have := (hT₀_mem p hp).2.1; omega) (by linarith)
  have hσQ_ge : 3 * Q ≤ 2 * σ 1 Q := by
    have hσM₀_ratio : (σ 1 M₀ : ℝ) / (M₀ : ℝ) ≤ 4 / 3 := by
      have hratio : (σ 1 M₀ : ℝ) / (M₀ : ℝ) = ∏ p ∈ T₀, (1 + 1 / (p : ℝ)) := by
        rw [div_eq_iff (Nat.cast_ne_zero.mpr hM₀_pos.ne'),
          sigma_one_prod_primes fun p hp ↦ (hT₀_mem p hp).1]
        dsimp only [M₀]; push_cast; rw [← prod_mul_distrib]
        exact prod_congr rfl fun p hp ↦ by
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hT₀_mem p hp).1.ne_zero
          field_simp [hp_ne]
      rw [hratio]
      have hpos : ∀ p ∈ T₀, 0 < 1 + 1 / (p : ℝ) := fun p hp ↦ by
        have : (0 : ℝ) < p := Nat.cast_pos.mpr (hT₀_mem p hp).1.pos; positivity
      have hlog : Real.log (∏ p ∈ T₀, (1 + 1 / (p : ℝ))) ≤ 1 / 4 := by
        rw [Real.log_prod fun p hp ↦ (hpos p hp).ne']
        exact (sum_le_sum fun p hp ↦ by linarith [Real.log_le_sub_one_of_pos (hpos p hp)]).trans
          hsumT₀
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (prod_pos hpos)] at hexp
      have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
        have h1 : 3 / 4 ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
          rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
        have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) h1
        rw [inv_inv] at h2; norm_num at h2; exact h2
      linarith
    have h2C : (2 : ℝ) * (M₀ : ℝ) * (Q : ℝ) ≤ (σ 1 M₀ : ℝ) * (σ 1 Q : ℝ) := by
      have h := two_mul_le_sigma_one_oddZumkellerProd k
      rw [hC_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hM₀Q_cop,
        ← mul_assoc] at h
      exact_mod_cast h
    have hσM₀_le : (σ 1 M₀ : ℝ) ≤ 4 / 3 * (M₀ : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr hM₀_pos)).mp hσM₀_ratio
    exact_mod_cast (show (3 : ℝ) * (Q : ℝ) ≤ 2 * (σ 1 Q : ℝ) by
      nlinarith only [h2C, hσM₀_le, show (0 : ℝ) ≤ σ 1 Q from Nat.cast_nonneg _,
        show (0 : ℝ) < M₀ from Nat.cast_pos.mpr hM₀_pos])
  exact ⟨hlogM₀, hσQ_ge⟩

private theorem sum_powersetCard_three_inv_ge {F : Finset ℕ} {P : ℕ}
    (hP100 : 100 ≤ P) (hF_prime : ∀ q ∈ F, q.Prime) (hF_ge : ∀ q ∈ F, P ≤ q)
    (hS₁_ge : (44 / 100 : ℝ) ≤ ∑ q ∈ F, (1 / (q : ℝ))) :
    (1 / 100 : ℝ) ≤ ∑ T ∈ F.powersetCard 3, ∏ q ∈ T, (1 / (q : ℝ)) := by
  set S₁ : ℝ := ∑ q ∈ F, (1 / (q : ℝ))
  have hP100R : (100 : ℝ) ≤ P := by exact_mod_cast hP100
  have hid := (sum_powersetCard_three_identities F fun q ↦ 1 / (q : ℝ)).2
  have hS₂_le : ∑ q ∈ F, (1 / (q : ℝ)) ^ 2 ≤ S₁ / (P : ℝ) := by
    rw [sum_div]
    refine sum_le_sum fun q hq ↦ ?_
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (hF_prime q hq).pos
    rw [sq, div_div, one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos hq_pos (by linarith))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hF_ge q hq)) hq_pos.le)
  have hS₃_nonneg : 0 ≤ ∑ q ∈ F, (1 / (q : ℝ)) ^ 3 := sum_nonneg fun _ _ ↦ by positivity
  have hS₂_small : 3 * S₁ * (∑ q ∈ F, (1 / (q : ℝ)) ^ 2) ≤ 3 / 100 * S₁ ^ 2 := by
    have h1 : S₁ / (P : ℝ) ≤ S₁ / 100 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hP100R
    nlinarith only [h1, hS₁_ge, hS₂_le]
  have hcube : (6 / 100 : ℝ) ≤ S₁ ^ 3 - 3 / 100 * S₁ ^ 2 := by
    have := mul_le_mul (show (19 / 100 : ℝ) ≤ S₁ ^ 2 by nlinarith only [hS₁_ge])
      (show (41 / 100 : ℝ) ≤ S₁ - 3 / 100 by linarith) (by norm_num) (sq_nonneg _)
    linarith [show S₁ ^ 2 * (S₁ - 3 / 100) = S₁ ^ 3 - 3 / 100 * S₁ ^ 2 by ring]
  linarith

private theorem triple_swap_sum_ge_mul {M₀ Q u r P : ℕ}
    (hM₀_pos : 0 < M₀) (hQ_pos : 0 < Q) (hu_dvd : u ∣ Q) (hu_lt_Q : u < Q)
    (hu_sqf : Squarefree u) (hu_pf_ge : ∀ q ∈ u.primeFactors, P ≤ q)
    (hrQ : r ∈ Q.primeFactors) (hru : r ∉ u.primeFactors) (hr_ge_P : P ≤ r) (hr_lt_P3 : r < P ^ 3)
    (hP100 : 100 ≤ P) (hsum_pow3 : (1 / 100 : ℝ) ≤
      ∑ T ∈ u.primeFactors.powersetCard 3, ∏ q ∈ T, (1 / (q : ℝ))) :
    M₀ * u ≤ ∑ e ∈ ((Q.divisors.erase Q).image (M₀ * ·)).filter (· < M₀ * u), e := by
  classical
  let B_final : Finset ℕ := (Q.divisors.erase Q).image (M₀ * ·)
  have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu_dvd hQ_pos
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hrQ
  let g : Finset ℕ → ℕ := fun T ↦ M₀ * (r * (u / ∏ q ∈ T, q))
  have hT_dvd : ∀ T ∈ u.primeFactors.powersetCard 3, (∏ q ∈ T, q) ∣ u := fun T hT ↦ by
    rw [← Nat.prod_primeFactors_of_squarefree hu_sqf]
    exact prod_dvd_prod_of_subset T u.primeFactors id (mem_powersetCard.mp hT).1
  have hT_gt_r : ∀ T ∈ u.primeFactors.powersetCard 3, r < ∏ q ∈ T, q := fun T hT ↦ by
    rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    have hge : P ^ 3 ≤ ∏ q ∈ T, q := by
      calc P ^ 3 = ∏ _q ∈ T, P := by rw [prod_const, hTcard]
        _ ≤ ∏ q ∈ T, q := Finset.prod_le_prod fun q hq ↦ hu_pf_ge q (hTsub hq)
    omega
  have hg_mem : ∀ T ∈ u.primeFactors.powersetCard 3, g T ∈ B_final.filter (· < M₀ * u) := by
    intro T hT
    have hdvdT := hT_dvd T hT
    have hprodT_pos : 0 < ∏ q ∈ T, q :=
      prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hT).1 hq)).pos
    have hv_lt_u : r * (u / ∏ q ∈ T, q) < u := by
      have hpos_div : 0 < u / ∏ q ∈ T, q := Nat.div_pos (Nat.le_of_dvd hu_pos hdvdT) hprodT_pos
      calc r * (u / ∏ q ∈ T, q) = (u / ∏ q ∈ T, q) * r := mul_comm _ _
        _ < (u / ∏ q ∈ T, q) * (∏ q ∈ T, q) := Nat.mul_lt_mul_of_pos_left (hT_gt_r T hT) hpos_div
        _ = u := Nat.div_mul_cancel hdvdT
    have hr_cop_u : Nat.Coprime r u := hr_pr.coprime_iff_not_dvd.mpr fun hdvd ↦
      hru (Nat.mem_primeFactors.mpr ⟨hr_pr, hdvd, hu_pos.ne'⟩)
    have hv_dvd_Q : r * (u / ∏ q ∈ T, q) ∣ Q :=
      (hr_cop_u.coprime_dvd_right (Nat.div_dvd_of_dvd hdvdT)).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hrQ) ((Nat.div_dvd_of_dvd hdvdT).trans hu_dvd)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨r * (u / ∏ q ∈ T, q), mem_erase.mpr
      ⟨ne_of_lt (hv_lt_u.trans hu_lt_Q), mem_divisors.mpr ⟨hv_dvd_Q, hQ_pos.ne'⟩⟩, rfl⟩,
      Nat.mul_lt_mul_of_pos_left hv_lt_u hM₀_pos⟩
  have hg_inj : Set.InjOn g ((u.primeFactors.powersetCard 3 : Finset (Finset ℕ)) : Set _) := by
    intro T₁ hT₁ T₂ hT₂ heq
    rw [mem_coe] at hT₁ hT₂
    have h1 : u / ∏ q ∈ T₁, q = u / ∏ q ∈ T₂, q :=
      Nat.eq_of_mul_eq_mul_left hr_pr.pos (Nat.eq_of_mul_eq_mul_left hM₀_pos heq)
    have h2 : ∏ q ∈ T₁, q = ∏ q ∈ T₂, q := by
      have hpos_div : 0 < u / ∏ q ∈ T₁, q := Nat.div_pos (Nat.le_of_dvd hu_pos (hT_dvd T₁ hT₁))
        (prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hT₁).1 hq)).pos)
      have hd₁ := Nat.div_mul_cancel (hT_dvd T₁ hT₁); rw [h1] at hd₁
      exact Nat.eq_of_mul_eq_mul_left (h1 ▸ hpos_div)
        (hd₁.trans (Nat.div_mul_cancel (hT_dvd T₂ hT₂)).symm)
    have hpf₁ := Nat.primeFactors_prod fun q hq ↦
      Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hT₁).1 hq)
    have hpf₂ := Nat.primeFactors_prod fun q hq ↦
      Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hT₂).1 hq)
    rw [← hpf₁, ← hpf₂, h2]
  have hsum_img : ∑ T ∈ u.primeFactors.powersetCard 3, g T ≤
      ∑ e ∈ B_final.filter (· < M₀ * u), e := by
    calc ∑ T ∈ u.primeFactors.powersetCard 3, g T
        = ∑ e ∈ (u.primeFactors.powersetCard 3).image g, e := (sum_image (f := id) hg_inj).symm
      _ ≤ ∑ e ∈ B_final.filter (· < M₀ * u), e := sum_le_sum_of_subset fun x hx ↦ by
          rcases mem_image.mp hx with ⟨T, hT, rfl⟩; exact hg_mem T hT
  have hsum_ge_real :
      ((M₀ * u : ℕ) : ℝ) ≤ ((∑ T ∈ u.primeFactors.powersetCard 3, g T : ℕ) : ℝ) := by
    have hcast_g : ((∑ T ∈ u.primeFactors.powersetCard 3, g T : ℕ) : ℝ) =
        (M₀ : ℝ) * (r : ℝ) * (u : ℝ) *
          ∑ T ∈ u.primeFactors.powersetCard 3, ∏ q ∈ T, (1 / (q : ℝ)) := by
      rw [Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun T hT ↦ ?_
      have hprodT_pos : (0 : ℝ) < ((∏ q ∈ T, q : ℕ) : ℝ) := Nat.cast_pos.mpr
        (prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hT).1 hq)).pos)
      simp only [g, Nat.cast_mul, Nat.cast_div (hT_dvd T hT) hprodT_pos.ne']
      rw [prod_div_distrib, prod_const_one, Nat.cast_prod]; ring
    rw [hcast_g, Nat.cast_mul]
    have hr100 : (100 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hP100.trans hr_ge_P)
    have hmul1 := mul_le_mul_of_nonneg_left hsum_pow3 (by positivity : 0 ≤ (M₀ : ℝ) * r * u)
    have hmul2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (r : ℝ) * (1 / 100) by linarith)
      (by positivity : 0 ≤ (M₀ : ℝ) * u)
    linarith
  exact (Nat.cast_le.mp hsum_ge_real).trans hsum_img

private theorem oddZumkellerProd_B_final_step {k M₀ Q L₀ U₀ : ℕ}
    (hP_ee : Real.exp (Real.exp 80) ≤ (Nat.nth Nat.Prime k : ℝ))
    (hC_eq : oddZumkellerProd k = M₀ * Q) (hM₀_pos : 0 < M₀) (hQ_pos : 0 < Q)
    (hPf1_hi : (Nat.nth Nat.Prime (zumkellerEndIndex k + 1) : ℝ) ≤
      Real.exp 133 * (Nat.nth Nat.Prime k : ℝ) ^ 2)
    (hU₀L₀_ge : Real.exp 133 * (Nat.nth Nat.Prime k : ℝ) ^ 2 ≤ ((U₀ - L₀ : ℕ) : ℝ))
    (hlogM₀ : Real.log (M₀ : ℝ) ≤ 6 * Real.exp 70 * (Nat.nth Nat.Prime k : ℝ) *
      (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ (3 / 2 : ℝ))
    (hσQ_ge : 3 * Q ≤ 2 * σ 1 Q) :
    let B_final : Finset ℕ := (Q.divisors.erase Q).image (M₀ * ·)
    ∀ b ∈ B_final, b ≤ (σ 1 Q * U₀ - σ 1 Q * L₀) + (∑ e ∈ B_final.filter (· < b), e) + 1 := by
  classical
  set f := zumkellerEndIndex k
  set P := Nat.nth Nat.Prime k
  obtain ⟨_, _, hP_100, _⟩ := exp_ee80_bounds hP_ee
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  have hP100 : 100 ≤ P := by
    exact_mod_cast (by linarith [Real.add_one_le_exp (100 : ℝ)] : (100 : ℝ) ≤ P)
  have hC_sqf : Squarefree (oddZumkellerProd k) := squarefree_oddZumkellerProd k
  have hQ_sqf : Squarefree Q := hC_sqf.squarefree_of_dvd ⟨M₀, by rw [mul_comm, hC_eq]⟩
  intro B_final b hb
  rcases mem_image.mp hb with ⟨u, hu, rfl⟩
  set W : ℕ := σ 1 Q * U₀ - σ 1 Q * L₀
  by_cases hleW : M₀ * u ≤ W
  · omega
  · push Not at hleW
    have hQ_le_W : Q ≤ W := by
      have hUL1 : 1 ≤ U₀ - L₀ := by
        have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
        exact_mod_cast (show (1 : ℝ) ≤ ((U₀ - L₀ : ℕ) : ℝ) by
          nlinarith [Real.add_one_le_exp (133 : ℝ)])
      have hmul : σ 1 Q * 1 ≤ σ 1 Q * (U₀ - L₀) := Nat.mul_le_mul_left _ hUL1
      rw [Nat.mul_sub] at hmul; omega
    rcases mem_erase.mp hu with ⟨hu_ne, hu_div⟩
    have hu_dvd : u ∣ Q := dvd_of_mem_divisors hu_div
    have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu_dvd hQ_pos
    have hu_lt_Q : u < Q := lt_of_le_of_ne (Nat.le_of_dvd hQ_pos hu_dvd) hu_ne
    have hu_sqf : Squarefree u := hQ_sqf.squarefree_of_dvd hu_dvd
    have hu_pf_sub : u.primeFactors ⊆ (oddZumkellerProd k).primeFactors :=
      Nat.primeFactors_mono (hu_dvd.trans ⟨M₀, by rw [mul_comm, hC_eq]⟩)
        (oddZumkellerProd_pos k).ne'
    set S_miss : Finset ℕ := (oddZumkellerProd k).primeFactors \ u.primeFactors
    have hmiss_lt : (∏ p ∈ S_miss, p : ℕ) < M₀ ^ 2 := by
      have h1 := Nat.prod_primeFactors_sdiff_of_squarefree hC_sqf hu_pf_sub
      rw [Nat.prod_primeFactors_of_squarefree hu_sqf] at h1
      rw [h1, hC_eq, Nat.mul_div_assoc M₀ hu_dvd, sq]
      exact Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul hu_pos).mpr (hQ_le_W.trans_lt hleW))
        hM₀_pos
    have hlog_miss : Real.log ((∏ p ∈ S_miss, p : ℕ) : ℝ) ≤
        16 * Real.exp 70 * (P : ℝ) * (Real.log (P : ℝ)) ^ (3 / 2 : ℝ) := by
      have hpos_m : (0 : ℝ) < (∏ p ∈ S_miss, p : ℕ) :=
        Nat.cast_pos.mpr (prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (sdiff_subset hp)).pos)
      calc Real.log ((∏ p ∈ S_miss, p : ℕ) : ℝ)
          ≤ Real.log ((M₀ : ℝ) ^ 2) := Real.log_le_log hpos_m (by exact_mod_cast hmiss_lt.le)
        _ = 2 * Real.log (M₀ : ℝ) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ 16 * Real.exp 70 * (P : ℝ) * (Real.log (P : ℝ)) ^ (3 / 2 : ℝ) := by
            have : 0 ≤ Real.exp 70 * (P : ℝ) * (Real.log (P : ℝ)) ^ (3 / 2 : ℝ) := by positivity
            linarith
    have hC_pf_bounds : ∀ p ∈ (oddZumkellerProd k).primeFactors,
        P ≤ p ∧ p ≤ Nat.nth Nat.Prime (f + 1) := fun p hp ↦ by
      rw [oddZumkellerProd_def, primeFactors_consecPrimeProd, mem_image] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact ⟨strictMono_nth_prime.monotone (mem_Icc.mp hj).1,
        strictMono_nth_prime.monotone (mem_Icc.mp hj).2⟩
    have hsum_miss : ∑ p ∈ S_miss, (1 / (p : ℝ)) ≤ 1 / 4 := sum_inv_sdiff_le_quarter hP_ee
      (fun p hp ↦ Nat.prime_of_mem_primeFactors (sdiff_subset hp))
      (fun p hp ↦ (hC_pf_bounds p (sdiff_subset hp)).1) hlog_miss
    have hS₁_ge : (44 / 100 : ℝ) ≤ ∑ q ∈ u.primeFactors, (1 / (q : ℝ)) := by
      have hpart : ∑ p ∈ (oddZumkellerProd k).primeFactors, (1 / (p : ℝ)) =
          (∑ q ∈ u.primeFactors, (1 / (q : ℝ))) + ∑ p ∈ S_miss, (1 / (p : ℝ)) := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hu_pf_sub]
      linarith [sum_inv_primeFactors_oddZumkellerProd_ge_log_two k, Real.log_two_gt_d9]
    have hu_pf_ge : ∀ q ∈ u.primeFactors, P ≤ q := fun q hq ↦ (hC_pf_bounds q (hu_pf_sub hq)).1
    have hsum_pow3 := sum_powersetCard_three_inv_ge hP100
      (fun q hq ↦ Nat.prime_of_mem_primeFactors hq) hu_pf_ge hS₁_ge
    obtain ⟨r, hrQ, hru⟩ : ∃ r ∈ Q.primeFactors, r ∉ u.primeFactors := by
      by_contra hall; push Not at hall
      have hQ_le_u : Q ≤ u := by
        rw [← Nat.prod_primeFactors_of_squarefree hQ_sqf,
          ← Nat.prod_primeFactors_of_squarefree hu_sqf]
        exact Finset.prod_le_prod_of_subset_of_one_le hall fun q hq _ ↦
          (Nat.prime_of_mem_primeFactors hq).one_le
      omega
    have hrC : r ∈ (oddZumkellerProd k).primeFactors :=
      Nat.primeFactors_mono ⟨M₀, by rw [mul_comm, hC_eq]⟩ (oddZumkellerProd_pos k).ne' hrQ
    have hr_lt_P3 : r < P ^ 3 := by
      have he80 : (133 : ℝ) < Real.exp 80 := by
        have := Real.pow_div_factorial_le_exp 80 (by norm_num) 4
        norm_num [Nat.factorial] at this; linarith
      have hPf1_lt : (Nat.nth Nat.Prime (f + 1) : ℝ) < (P : ℝ) ^ 3 := by
        have hP_gt : Real.exp 133 < (P : ℝ) := (Real.exp_lt_exp.mpr he80).trans_le hP_ee
        calc (Nat.nth Nat.Prime (f + 1) : ℝ) ≤ Real.exp 133 * (P : ℝ) ^ 2 := hPf1_hi
          _ < (P : ℝ) * (P : ℝ) ^ 2 := mul_lt_mul_of_pos_right hP_gt (sq_pos_of_pos hP_pos)
          _ = (P : ℝ) ^ 3 := by ring
      exact_mod_cast lt_of_le_of_lt (Nat.cast_le.mpr (hC_pf_bounds r hrC).2) hPf1_lt
    have hsum_ge : M₀ * u ≤ ∑ e ∈ B_final.filter (· < M₀ * u), e :=
      triple_swap_sum_ge_mul hM₀_pos hQ_pos hu_dvd hu_lt_Q hu_sqf hu_pf_ge
        hrQ hru (hC_pf_bounds r hrC).1 hr_lt_P3 hP100 hsum_pow3
    omega

private theorem oddZumkellerProd_excess_bounds_interval {k Q L₀ U₀ : ℕ} {T₀ : Finset ℕ}
    (hk2 : 2 ≤ k) (hP_ee : Real.exp (Real.exp 80) ≤ (Nat.nth Nat.Prime k : ℝ))
    (hPf1_hi : (Nat.nth Nat.Prime (zumkellerEndIndex k + 1) : ℝ) ≤
      Real.exp 133 * (Nat.nth Nat.Prime k : ℝ) ^ 2)
    (hT₀_mem : ∀ p ∈ T₀, p.Prime ∧ 2 * Nat.nth Nat.Prime k ≤ p ∧
      p ≤ 2 * ⌊(Nat.nth Nat.Prime k : ℝ) * (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 4⌋₊)
    (hT₀_card_lo : 10 ≤ T₀.card)
    (hL₀_hi : L₀ ≤ 28 * Nat.nth Nat.Prime k *
      ⌊(Nat.nth Nat.Prime k : ℝ) * (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 4⌋₊)
    (hC_eq : oddZumkellerProd k = (∏ p ∈ T₀, p) * Q)
    (hM₀Q_cop : Nat.Coprime (∏ p ∈ T₀, p) Q) (hQ_pos : 0 < Q) (hσQ_ge : 3 * Q ≤ 2 * σ 1 Q) :
    let E := (σ 1 (oddZumkellerProd k) - 2 * oddZumkellerProd k) / 2
    let B_final := (Q.divisors.erase Q).image ((∏ p ∈ T₀, p) * ·)
    σ 1 Q * L₀ ≤ E ∧ E ≤ σ 1 Q * U₀ + ∑ e ∈ B_final, e := by
  set f := zumkellerEndIndex k
  set P := Nat.nth Nat.Prime k
  set A_k := consecPrimeProd k f
  set M₀ := ∏ p ∈ T₀, p
  set X : ℕ := ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊
  set E := (σ 1 (oddZumkellerProd k) - 2 * oddZumkellerProd k) / 2
  set B_final := (Q.divisors.erase Q).image (M₀ * ·)
  have hkf : k ≤ f := le_zumkellerEndIndex k
  obtain ⟨_, _, hP_100, hlog_pow4_le⟩ := exp_ee80_bounds hP_ee
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  have hM₀_pos : 0 < M₀ := prod_pos fun p hp ↦ (hT₀_mem p hp).1.pos
  have hX_hi : (X : ℝ) ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 4 := Nat.floor_le (by positivity)
  obtain ⟨hE_lo, hE_hi, h2E⟩ := excess_bounds_oddZumkellerProd (by omega : 1 ≤ k)
  have hC_eq' : oddZumkellerProd k = A_k * Nat.nth Nat.Prime (f + 1) :=
    consecPrimeProd_succ_top (by omega)
  have hL_bound : σ 1 Q * L₀ ≤ A_k := by
    have hE_hi' : E ≤ 4 * A_k := hE_hi
    have hσC_le : σ 1 (oddZumkellerProd k) ≤ 4 * oddZumkellerProd k := by
      have hpf1_ge : 5 ≤ Nat.nth Nat.Prime (f + 1) := nth_prime_ge_five (by omega)
      have h2 : 8 * A_k ≤ 2 * oddZumkellerProd k := by rw [hC_eq']; nlinarith
      have h3 := two_mul_le_sigma_one_oddZumkellerProd k
      omega
    have hσQ_le : σ 1 Q ≤ 4 * Q := by
      have hσM₀_ge : M₀ ≤ σ 1 M₀ := by
        rw [ArithmeticFunction.sigma_one_apply]
        exact single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (mem_divisors_self M₀ hM₀_pos.ne')
      rw [hC_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hM₀Q_cop] at hσC_le
      exact Nat.le_of_mul_le_mul_left (by nlinarith : M₀ * σ 1 Q ≤ M₀ * (4 * Q)) hM₀_pos
    have h4pL_le_M₀ : 4 * Nat.nth Nat.Prime (f + 1) * L₀ ≤ M₀ := by
      have hM₀_ge : P ^ 10 ≤ M₀ := by
        rcases Finset.exists_subset_card_eq hT₀_card_lo with ⟨T₁, hT₁_sub, hT₁_card⟩
        calc P ^ 10 = ∏ _p ∈ T₁, P := by rw [prod_const, hT₁_card]
          _ ≤ ∏ p ∈ T₁, p := Finset.prod_le_prod fun p hp ↦ by
              have := (hT₀_mem p (hT₁_sub hp)).2.1; omega
          _ ≤ M₀ := Finset.prod_le_prod_of_subset_of_one_le hT₁_sub fun p hp _ ↦
              (hT₀_mem p hp).1.one_le
      have hreal : (4 * Nat.nth Nat.Prime (f + 1) * L₀ : ℝ) ≤ (P : ℝ) ^ 10 := by
        have hL₀_real : (L₀ : ℝ) ≤ 28 * (P : ℝ) ^ 2 * (Real.log (P : ℝ)) ^ 4 := by
          have : (L₀ : ℝ) ≤ 28 * (P : ℝ) * (X : ℝ) := by exact_mod_cast hL₀_hi
          nlinarith only [this, hX_hi, hP_pos]
        have h112 : 112 * Real.exp 133 * Real.exp (-134) ≤ (P : ℝ) ^ 5 := by
          have he : Real.exp 133 * Real.exp (-134) = Real.exp (-1) := by
            rw [← Real.exp_add]; norm_num
          have he1 : Real.exp (-1) ≤ 1 := by
            rw [Real.exp_neg]
            exact inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (1 : ℝ)])
          have hP112 : (112 : ℝ) ≤ (P : ℝ) := by
            have := Real.pow_div_factorial_le_exp 100 (by norm_num) 2
            norm_num [Nat.factorial] at this; linarith
          calc 112 * Real.exp 133 * Real.exp (-134)
              = 112 * (Real.exp 133 * Real.exp (-134)) := by ring
            _ ≤ (P : ℝ) * 1 := by rw [he]; nlinarith only [he1, hP112]
            _ ≤ (P : ℝ) * (P : ℝ) ^ 4 :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hP_pos.le
            _ = (P : ℝ) ^ 5 := by ring
        calc (4 * Nat.nth Nat.Prime (f + 1) * L₀ : ℝ)
            ≤ 4 * (Real.exp 133 * (P : ℝ) ^ 2) * (28 * (P : ℝ) ^ 2 * (Real.log (P : ℝ)) ^ 4) :=
                mul_le_mul (by linarith) hL₀_real (Nat.cast_nonneg _) (by positivity)
          _ ≤ 4 * (Real.exp 133 * (P : ℝ) ^ 2) *
                (28 * (P : ℝ) ^ 2 * (Real.exp (-134) * (P : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_pow4_le (by positivity))
                  (by positivity)
          _ = (112 * Real.exp 133 * Real.exp (-134)) * (P : ℝ) ^ 5 := by ring
          _ ≤ (P : ℝ) ^ 5 * (P : ℝ) ^ 5 := mul_le_mul_of_nonneg_right h112 (by positivity)
          _ = (P : ℝ) ^ 10 := by ring
      exact (by exact_mod_cast hreal : 4 * Nat.nth Nat.Prime (f + 1) * L₀ ≤ P ^ 10).trans hM₀_ge
    have hmul : M₀ * (σ 1 Q * L₀) ≤ M₀ * A_k := by
      calc M₀ * (σ 1 Q * L₀) ≤ M₀ * (4 * Q * L₀) :=
            Nat.mul_le_mul_left M₀ (Nat.mul_le_mul_right L₀ hσQ_le)
        _ = 4 * (M₀ * Q) * L₀ := by ring
        _ = 4 * (A_k * Nat.nth Nat.Prime (f + 1)) * L₀ := by rw [← hC_eq, hC_eq']
        _ = A_k * (4 * Nat.nth Nat.Prime (f + 1) * L₀) := by ring
        _ ≤ A_k * M₀ := Nat.mul_le_mul_left A_k h4pL_le_M₀
        _ = M₀ * A_k := mul_comm _ _
    exact Nat.le_of_mul_le_mul_left hmul hM₀_pos
  have hU_bound : E ≤ σ 1 Q * U₀ + ∑ e ∈ B_final, e := by
    have hsum_B : ∑ e ∈ B_final, e = M₀ * (σ 1 Q - Q) := by
      rw [sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hM₀_pos h), ← mul_sum]
      congr 1
      have hadd := add_sum_erase Q.divisors id (mem_divisors_self Q hQ_pos.ne')
      have hsig : ∑ d ∈ Q.divisors, id d = σ 1 Q := by
        simpa using (ArithmeticFunction.sigma_one_apply Q).symm
      rw [hsig] at hadd; dsimp only [id] at hadd; omega
    have hpf1_ge : 8 ≤ Nat.nth Nat.Prime (f + 1) :=
      (by exact_mod_cast (by linarith [Real.add_one_le_exp (100 : ℝ)] : (8 : ℝ) ≤ P) : 8 ≤ P).trans
        (strictMono_nth_prime.monotone (by omega))
    have h8A : 8 * A_k ≤ M₀ * Q := by rw [← hC_eq, hC_eq']; nlinarith
    have hmul : M₀ * Q ≤ 2 * (M₀ * (σ 1 Q - Q)) := by
      have := Nat.mul_le_mul_left M₀ (show Q ≤ 2 * (σ 1 Q - Q) by omega)
      linarith [show M₀ * (2 * (σ 1 Q - Q)) = 2 * (M₀ * (σ 1 Q - Q)) by ring]
    have hE_hi' : E ≤ 4 * A_k := hE_hi
    omega
  exact ⟨hL_bound.trans hE_lo, hU_bound⟩

/-- For all sufficiently large `k`, the odd consecutive prime product `C_k = oddZumkellerProd k`
is a Zumkeller number. -/
theorem exists_isZumkeller_oddZumkellerProd :
    ∃ k₁ : ℕ, 2 ≤ k₁ ∧ ∀ k : ℕ, k₁ < k → (oddZumkellerProd k).IsZumkeller := by
  classical
  obtain ⟨Z₁, _, hZ₁⟩ := exists_dyadic_prime_count_lower
  obtain ⟨P₀, hP₀_ee, hbase⟩ := exists_base_prime_subsetSum hZ₁
  set k₁ : ℕ := max 2 (Nat.ceil P₀ + 1)
  refine ⟨k₁, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := by omega
  set f := zumkellerEndIndex k
  set P := Nat.nth Nat.Prime k
  set E := (σ 1 (oddZumkellerProd k) - 2 * oddZumkellerProd k) / 2
  have hkf : k ≤ f := le_zumkellerEndIndex k
  have hP_ge_P₀ : P₀ ≤ (P : ℝ) := (Nat.le_ceil P₀).trans
    (Nat.cast_le.mpr (by have hkp : k ≤ P := strictMono_nth_prime.id_le k; omega))
  have hP_ee : Real.exp (Real.exp 80) ≤ (P : ℝ) := hP₀_ee.trans hP_ge_P₀
  obtain ⟨_, _, hP_exp100, hlog_pow4_le⟩ := exp_ee80_bounds hP_ee
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  obtain ⟨hPf_lo, hPf1_hi, _⟩ := exists_nth_prime_zumkellerEndIndex_bounds hP_exp100
  obtain ⟨_, _, h2E⟩ := excess_bounds_oddZumkellerProd (by omega : 1 ≤ k)
  obtain ⟨T₀, L₀, U₀, hT₀_mem, hT₀_card_lo, hT₀_card_hi, hL₀U₀, hL₀_hi, hU₀L₀_ge, hcov₀⟩ :=
    hbase P hP_ge_P₀
  set X : ℕ := ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊
  have hX_hi : (X : ℝ) ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 4 := Nat.floor_le (by positivity)
  have h2X_le_Pf : 2 * X ≤ Nat.nth Nat.Prime f := by
    have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have heq : Real.exp (-132) = Real.exp 2 * Real.exp (-134) := by rw [← Real.exp_add]; norm_num
    have h1 : (2 : ℝ) * (X : ℝ) ≤ Real.exp (-132) * (P : ℝ) ^ 2 := by
      calc (2 : ℝ) * (X : ℝ) ≤ 2 * ((P : ℝ) * (Real.log (P : ℝ)) ^ 4) := by linarith
        _ ≤ 2 * ((P : ℝ) * (Real.exp (-134) * (P : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_pow4_le hP_pos.le)
              (by norm_num)
        _ ≤ Real.exp 2 * ((P : ℝ) * (Real.exp (-134) * (P : ℝ))) :=
            mul_le_mul_of_nonneg_right he2 (by positivity)
        _ = Real.exp (-132) * (P : ℝ) ^ 2 := by rw [heq]; ring
    exact_mod_cast (h1.trans hPf_lo)
  have hT₀_sub : T₀ ⊆ (oddZumkellerProd k).primeFactors := fun p hp ↦ by
    rcases hT₀_mem p hp with ⟨hpr, h1, h2⟩
    rw [oddZumkellerProd_def, primeFactors_consecPrimeProd, mem_image]
    refine ⟨Nat.count Nat.Prime p, mem_Icc.mpr ⟨?_, ?_⟩, Nat.nth_count hpr⟩
    · by_contra hlt; push Not at hlt
      have : p ≤ P := (Nat.nth_count hpr).symm ▸ strictMono_nth_prime.monotone (by omega)
      have := hpr.pos; omega
    · by_contra hgt; push Not at hgt
      have : Nat.nth Nat.Prime f < p := (Nat.nth_count hpr).symm ▸ strictMono_nth_prime (by omega)
      omega
  set M₀ : ℕ := ∏ p ∈ T₀, p
  set S_Q : Finset ℕ := (oddZumkellerProd k).primeFactors \ T₀
  set Q : ℕ := ∏ q ∈ S_Q, q
  have hC_eq : oddZumkellerProd k = M₀ * Q := by
    have h1 := Nat.prod_primeFactors_of_squarefree (squarefree_oddZumkellerProd k)
    rw [← union_sdiff_of_subset hT₀_sub, prod_union disjoint_sdiff_self_right] at h1
    exact h1.symm
  have hM₀_pos : 0 < M₀ := prod_pos fun p hp ↦ (hT₀_mem p hp).1.pos
  have hQ_pos : 0 < Q := prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (sdiff_subset hq)).pos
  have hM₀Q_cop : Nat.Coprime M₀ Q := Nat.Coprime.prod_left fun p hp ↦
    Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes (hT₀_mem p hp).1
      (Nat.prime_of_mem_primeFactors (sdiff_subset hq))).mpr fun h ↦ (mem_sdiff.mp hq).2 (h ▸ hp)
  have hS_Q_le : ∀ q ∈ S_Q, q ≤ U₀ - L₀ + 1 := fun q hq ↦ by
    have hqC : q ∈ (oddZumkellerProd k).primeFactors := sdiff_subset hq
    rw [oddZumkellerProd_def, primeFactors_consecPrimeProd, mem_image] at hqC
    rcases hqC with ⟨j, hj, rfl⟩
    have hle2 : Nat.nth Nat.Prime j ≤ U₀ - L₀ := by
      exact_mod_cast ((Nat.cast_le.mpr (strictMono_nth_prime.monotone (mem_Icc.mp hj).2)).trans
        (hPf1_hi.trans hU₀L₀_ge))
    omega
  have hS_Q_ndvd : ∀ a ∈ T₀, ∀ q ∈ S_Q, ¬ (q ∣ a) := fun a ha q hq hdvd ↦
    (mem_sdiff.mp hq).2 ((Nat.prime_dvd_prime_iff_eq
      (Nat.prime_of_mem_primeFactors (sdiff_subset hq)) (hT₀_mem a ha).1).mp hdvd ▸ ha)
  obtain ⟨D_Q, hD_Q_mem, hD_Q_cov⟩ := exists_subsetSum_mul_primeProd_Icc hcov₀ hL₀U₀
    (fun q hq ↦ Nat.prime_of_mem_primeFactors (sdiff_subset hq)) hS_Q_le hS_Q_ndvd
  obtain ⟨hlogM₀, hσQ_ge⟩ :=
    oddZumkellerProd_log_M0_and_sigma_Q hP_ee hT₀_mem hT₀_card_hi hC_eq hM₀Q_cop
  have hM₀_gt : ∀ a ∈ T₀, a < M₀ := fun a ha ↦ by
    have hprod : M₀ = a * ∏ p ∈ T₀.erase a, p := (mul_prod_erase T₀ id ha).symm
    rcases Finset.card_pos.mp (by rw [card_erase_of_mem ha]; omega) with ⟨b, hb⟩
    have hge2 : 2 ≤ ∏ p ∈ T₀.erase a, p := by
      calc 2 ≤ b := (hT₀_mem b (mem_of_mem_erase hb)).1.two_le
        _ ≤ b * ∏ p ∈ (T₀.erase a).erase b, p := Nat.le_mul_of_pos_right b
            (prod_pos fun p hp ↦ (hT₀_mem p (mem_of_mem_erase (mem_of_mem_erase hp))).1.pos)
        _ = ∏ p ∈ T₀.erase a, p := mul_prod_erase _ id hb
    have ha_pos : 0 < a := (hT₀_mem a ha).1.pos
    rw [hprod]; nlinarith
  have hD_Q_sub : D_Q ⊆ (oddZumkellerProd k).divisors.erase (oddZumkellerProd k) := fun d hd ↦ by
    rcases hD_Q_mem d hd with ⟨a, ha, t, ht, rfl⟩
    exact mem_erase.mpr ⟨ne_of_lt (hC_eq ▸ Nat.mul_lt_mul_of_lt_of_le' (hM₀_gt a ha)
      (Nat.le_of_dvd hQ_pos ht) (Nat.pos_of_dvd_of_pos ht hQ_pos)), mem_divisors.mpr
        ⟨hC_eq ▸ mul_dvd_mul (dvd_prod_of_mem id ha) ht, (oddZumkellerProd_pos k).ne'⟩⟩
  let B_final : Finset ℕ := (Q.divisors.erase Q).image (M₀ * ·)
  have hB_sub : B_final ⊆ (oddZumkellerProd k).divisors.erase (oddZumkellerProd k) := fun e he ↦ by
    rcases mem_image.mp he with ⟨u, hu, rfl⟩
    rcases mem_erase.mp hu with ⟨hne, huQ⟩
    have hu_dvd : u ∣ Q := dvd_of_mem_divisors huQ
    exact mem_erase.mpr ⟨ne_of_lt (hC_eq ▸ Nat.mul_lt_mul_of_pos_left
      (lt_of_le_of_ne (Nat.le_of_dvd hQ_pos hu_dvd) hne) hM₀_pos),
      mem_divisors.mpr ⟨hC_eq ▸ mul_dvd_mul_left M₀ hu_dvd, (oddZumkellerProd_pos k).ne'⟩⟩
  have hdisj_final : Disjoint D_Q B_final := disjoint_left.mpr fun e he1 he2 ↦ by
    rcases hD_Q_mem e he1 with ⟨a, ha, t, ht, rfl⟩
    rcases mem_image.mp he2 with ⟨u, _, hMu⟩
    have := Nat.le_of_dvd (hT₀_mem a ha).1.pos
      ((hM₀Q_cop.coprime_dvd_right ht).dvd_of_dvd_mul_right ⟨u, hMu.symm⟩)
    have := hM₀_gt a ha; omega
  have hcov_final := subsetSum_union_Icc_of_le_sum hD_Q_cov (Nat.mul_le_mul_left _ hL₀U₀)
    hdisj_final (oddZumkellerProd_B_final_step hP_ee hC_eq hM₀_pos hQ_pos hPf1_hi hU₀L₀_ge
      hlogM₀ hσQ_ge)
  obtain ⟨hL_bound, hU_bound⟩ := oddZumkellerProd_excess_bounds_interval hk2 hP_ee hPf1_hi hT₀_mem
    hT₀_card_lo hL₀_hi hC_eq hM₀Q_cop hQ_pos hσQ_ge
  rcases subsetSum_mono (union_subset hD_Q_sub hB_sub)
    (hcov_final E (mem_Icc.mpr ⟨hL_bound, hU_bound⟩)) with ⟨S_E, hS_E_sub, hS_E_sum⟩
  rw [isZumkeller_iff_sigma_one]
  refine ⟨oddZumkellerProd_pos k, insert (oddZumkellerProd k) S_E,
    insert_subset_iff.mpr ⟨mem_divisors_self _ (oddZumkellerProd_pos k).ne',
      hS_E_sub.trans (erase_subset _ _)⟩, ?_⟩
  rw [sum_insert (fun h ↦ (mem_erase.mp (hS_E_sub h)).1 rfl), hS_E_sum]
  have hAbC := two_mul_le_sigma_one_oddZumkellerProd k; omega

end OddZumkellerMain

end Nat
