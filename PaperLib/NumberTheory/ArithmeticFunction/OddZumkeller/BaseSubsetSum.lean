module

public import PaperLib.NumberTheory.Analytic.ChebyshevDyadic
public import PaperLib.NumberTheory.ArithmeticFunction.Zumkeller
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import Mathlib.Combinatorics.Pigeonhole

/-!
# Odd Zumkeller Consecutive Prime Products: Chebyshev Error and Base Subset Sums

Chebyshev $\theta$-function error bounds, dyadic prime-counting lower bounds, and the pigeonhole
arithmetic-progression base subset-sum interval construction on prime divisors in $[2 P, 2 X]$.

## Main declarations

- `Nat.exists_theta_sub_self_le`:
  for all sufficiently large $x$, $|\theta(x) - x| \le x / 10$.
- `Nat.exists_dyadic_prime_count_lower`:
  dyadic prime counting lower bound $|\mathcal{P} \cap [Z, 2 Z]| \ge Z / (4 \log Z)$.
- `Nat.exists_base_prime_subsetSum`:
  base subset-sum interval construction on prime divisors in $[2 P, 2 \lfloor P (\log P)^4 \rfloor]$
  covering an interval of width at least $e^{133} P^2$.
-/

@[expose] public section

namespace Nat

open Finset

/-! ### Chebyshev $\theta$-Bounds and $\log A_k \asymp \log C_k \asymp p_k^2$ -/

section ChebyshevAndLogBounds

private theorem strictMono_nth_prime : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- For all sufficiently large `x`, Chebyshev's `θ(x)` stays within `x / 10` of `x`. -/
theorem exists_theta_sub_self_le :
    ∃ Z₀ : ℝ, 10 ≤ Z₀ ∧ ∀ x : ℝ, Z₀ ≤ x → |Chebyshev.theta x - x| ≤ x / 10 := by
  obtain ⟨C, _, hPNT⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error 1
  set Z₀ : ℝ := max 10 (max (Real.exp (20 * C + 1)) (Real.exp 24))
  refine ⟨Z₀, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx10 : 10 ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := by linarith
  have hlog_ge1 : 20 * C + 1 ≤ Real.log x := by
    have : Real.exp (20 * C + 1) ≤ x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) this
  have hlog_ge24 : 24 ≤ Real.log x := by
    have : Real.exp 24 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) this
  have hlog_pos : 0 < Real.log x := by linarith
  have h1 : |Chebyshev.psi x - x| ≤ x / 20 := by
    have hP : |Chebyshev.psi x - x| ≤ C * x / Real.log x := by
      simpa [Real.rpow_one] using hPNT x hx3
    calc |Chebyshev.psi x - x|
        ≤ C * x / Real.log x := hP
      _ = x * (C / Real.log x) := by ring
      _ ≤ x * (1 / 20) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [div_le_div_iff₀ hlog_pos (by norm_num : (0 : ℝ) < 20)]
          nlinarith
      _ = x / 20 := by ring
  have h2 : |Chebyshev.psi x - Chebyshev.theta x| ≤ x / 20 := by
    have hsqrt_le : 2 * Real.sqrt x * Real.log x ≤ x / 20 := by
      have hlog_le_4 : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div (by linarith : 0 ≤ x) (by norm_num : (0 : ℝ) < 1 / 4)
        linarith
      have hx14_ge : (160 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        have h1 : Real.exp 6 ≤ x ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_def_of_pos (by linarith)]; exact Real.exp_le_exp.mpr (by linarith)
        have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 6
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
          pow_one, Nat.cast_one, div_one, zero_add] at h2
        norm_num at h2; linarith
      have hpow : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Real.sqrt x := by
        rw [← Real.rpow_add (by linarith), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
          Real.sqrt_eq_rpow]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
      have hstep1 : 2 * Real.sqrt x * Real.log x ≤ 8 * Real.sqrt x * x ^ (1 / 4 : ℝ) := by
        nlinarith [Real.sqrt_nonneg x]
      have hstep2 : 160 * x ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by nlinarith
      nlinarith [Real.sqrt_nonneg x]
    exact (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)).trans hsqrt_le
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
    have : Chebyshev.theta x - x = (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) :=
      by ring
    rw [this]; exact abs_sub _ _
  linarith

end ChebyshevAndLogBounds

open scoped ArithmeticFunction.sigma

/-! ### Prime-Product Divisor-Sum and Subset-Sum Multiplication Helpers -/

section PrimeProdHelpers

/-- Divisor sum `σ 1` of a product of distinct primes `S` equals `∏ p ∈ S, (p + 1)`. -/
theorem sigma_one_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    σ 1 (∏ p ∈ S, p) = ∏ p ∈ S, (p + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime : p.Prime := hS p (mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hprime (hS q (mem_insert_of_mem hq))).mpr fun h ↦ hp (h ▸ hq)
    rw [prod_insert hp, prod_insert hp,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_one_apply, hprime.divisors, sum_pair hprime.ne_one.symm,
      add_comm, ih fun q hq ↦ hS q (mem_insert_of_mem hq)]

/-- Multiplicatively lifting an interval subset-sum cover `[L, U]` across a finset `S` of primes
coprime to `A` scales `[L, U]` by `σ 1 (∏ q ∈ S, q)` using multiples `a * t` with
`t ∣ ∏ q ∈ S, q`. -/
theorem exists_subsetSum_mul_primeProd_Icc {A S : Finset ℕ} {L U : ℕ}
    (hcov : ∀ m ∈ Icc L U, SubsetSum A m) (hLU : L ≤ U) (hS_prime : ∀ q ∈ S, q.Prime)
    (hS_le : ∀ q ∈ S, q ≤ U - L + 1) (hS_ndvd : ∀ a ∈ A, ∀ q ∈ S, ¬ (q ∣ a)) :
    ∃ D : Finset ℕ, (∀ d ∈ D, ∃ a ∈ A, ∃ t, t ∣ ∏ q ∈ S, q ∧ d = a * t) ∧
      (∀ m ∈ Icc (σ 1 (∏ q ∈ S, q) * L) (σ 1 (∏ q ∈ S, q) * U), SubsetSum D m) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨A, fun d hd ↦ ⟨d, hd, 1, dvd_refl 1, (mul_one d).symm⟩, by simpa using hcov⟩
  | @insert q S hq ih =>
    obtain ⟨D', hD'_mem, hD'_cov⟩ := ih (fun r hr ↦ hS_prime r (mem_insert_of_mem hr))
      (fun r hr ↦ hS_le r (mem_insert_of_mem hr))
      (fun a ha r hr ↦ hS_ndvd a ha r (mem_insert_of_mem hr))
    set Q' := ∏ r ∈ S, r
    have hq_prime : q.Prime := hS_prime q (mem_insert_self q S)
    have hcop : Nat.Coprime q Q' := Nat.Coprime.prod_right fun r hr ↦
      (Nat.coprime_primes hq_prime (hS_prime r (mem_insert_of_mem hr))).mpr fun h ↦ hq (h ▸ hr)
    have hσ_eq : σ 1 (q * Q') = (q + 1) * σ 1 Q' := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        ArithmeticFunction.sigma_one_apply, hq_prime.divisors, sum_pair hq_prime.ne_one.symm,
        add_comm]
    have hdisj : Disjoint D' (D'.image (q * ·)) := disjoint_left.mpr fun d hd₁ hd₂ ↦ by
      rcases mem_image.mp hd₂ with ⟨y, _, rfl⟩
      rcases hD'_mem (q * y) hd₁ with ⟨a, ha, t, ht, heq⟩
      rcases hq_prime.dvd_mul.mp ⟨y, heq.symm⟩ with hqa | hqt
      · exact hS_ndvd a ha q (mem_insert_self q S) hqa
      · exact (hq_prime.coprime_iff_not_dvd.mp hcop) (hqt.trans ht)
    have hσQ'_ge1 : 1 ≤ σ 1 Q' := by
      have hQ'_pos : 0 < Q' := prod_pos fun r hr ↦ (hS_prime r (mem_insert_of_mem hr)).pos
      rw [ArithmeticFunction.sigma_one_apply]
      exact hQ'_pos.trans_le
        (single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (mem_divisors_self Q' hQ'_pos.ne'))
    have hW_ge : q ≤ σ 1 Q' * U - σ 1 Q' * L + 1 := by
      have h1 := hS_le q (mem_insert_self q S)
      have h2 : U - L ≤ σ 1 Q' * (U - L) := Nat.le_mul_of_pos_left _ hσQ'_ge1
      rw [Nat.mul_sub] at h2; omega
    refine ⟨D' ∪ D'.image (q * ·), fun d hd ↦ ?_, by
      rw [prod_insert hq, hσ_eq, mul_assoc, mul_assoc]
      exact subsetSum_mul_union_Icc hD'_cov (Nat.mul_le_mul_left _ hLU)
        hq_prime.one_le hW_ge hdisj⟩
    rw [prod_insert hq]
    rcases mem_union.mp hd with hd' | hd_img
    · rcases hD'_mem d hd' with ⟨a, ha, t, ht, rfl⟩
      exact ⟨a, ha, t, ht.trans (dvd_mul_left Q' q), rfl⟩
    · rcases mem_image.mp hd_img with ⟨y, hy, rfl⟩
      rcases hD'_mem y hy with ⟨a, ha, t, ht, rfl⟩
      exact ⟨a, ha, q * t, mul_dvd_mul_left q ht, by ring⟩

end PrimeProdHelpers

/-! ### Prime Counting, Pigeonhole AP, and Base Subset-Sum Construction -/

section BasePrimeSubsetSum

/-- For all sufficiently large `Z`, the dyadic interval `[Z, 2 Z]` contains at least
`Z / (4 * log Z)` primes. -/
theorem exists_dyadic_prime_count_lower :
    ∃ Z₁ : ℝ, 100 ≤ Z₁ ∧ ∀ Z : ℕ, Z₁ ≤ (Z : ℝ) →
      (Z : ℝ) / (4 * Real.log (Z : ℝ)) ≤ ((primesInIcc Z (2 * Z)).card : ℝ) := by
  obtain ⟨Z₀, _, hθ⟩ := exists_theta_sub_self_le
  refine ⟨max 100 (Z₀ + 2), le_max_left _ _, fun Z hZ ↦ ?_⟩
  have hZ100 : (100 : ℝ) ≤ Z := (le_max_left _ _).trans hZ
  have hZ_nat1 : 1 ≤ Z := by exact_mod_cast (by linarith : (1 : ℝ) ≤ Z)
  have hZ_Z0 : Z₀ ≤ (Z : ℝ) - 1 := by linarith [(le_max_right _ _).trans hZ]
  have hcast1 : ((2 * Z : ℕ) : ℝ) = 2 * (Z : ℝ) := by push_cast; ring
  have hcast2 : ((Z - 1 : ℕ) : ℝ) = (Z : ℝ) - 1 := by rw [Nat.cast_sub hZ_nat1]; push_cast; ring
  have hθ_hi := (abs_le.mp (hθ ((2 * Z : ℕ) : ℝ) (by linarith))).1
  have hθ_lo := (abs_le.mp (hθ ((Z - 1 : ℕ) : ℝ) (by linarith))).2
  have hsplit : ∑ p ∈ primesInIcc Z (2 * Z), Real.log (p : ℝ) =
      Chebyshev.theta ((2 * Z : ℕ) : ℝ) - Chebyshev.theta ((Z - 1 : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    have hsub : primesLE (Z - 1) ⊆ primesLE (2 * Z) := fun p hp ↦ by
      rw [mem_primesLE] at hp ⊢; exact ⟨by omega, hp.2⟩
    have hsdiff : primesLE (2 * Z) \ primesLE (Z - 1) = primesInIcc Z (2 * Z) := by
      ext p; simp only [mem_sdiff, mem_primesLE, mem_primesInIcc]
      exact ⟨fun ⟨⟨h1, hp⟩, hnot⟩ ↦ ⟨by by_contra hlt; exact hnot ⟨by omega, hp⟩, h1, hp⟩,
        fun ⟨h1, h2, hp⟩ ↦ ⟨⟨h2, hp⟩, fun ⟨h3, _⟩ ↦ by omega⟩⟩
    rw [← hsdiff, sum_sdiff_eq_sub hsub]
  have hsum_ge : (Z : ℝ) / 2 ≤ ∑ p ∈ primesInIcc Z (2 * Z), Real.log (p : ℝ) := by
    rw [hsplit]; linarith
  have hsum_le : ∑ p ∈ primesInIcc Z (2 * Z), Real.log (p : ℝ) ≤
      ((primesInIcc Z (2 * Z)).card : ℝ) * (2 * Real.log (Z : ℝ)) := by
    calc ∑ p ∈ primesInIcc Z (2 * Z), Real.log (p : ℝ)
        ≤ ∑ _p ∈ primesInIcc Z (2 * Z), (2 * Real.log (Z : ℝ)) :=
          sum_le_sum fun p hp ↦ log_le_two_mul_log_of_mem_primesInIcc
            (by exact_mod_cast (by linarith : (2 : ℝ) ≤ Z)) le_rfl hp
      _ = ((primesInIcc Z (2 * Z)).card : ℝ) * (2 * Real.log (Z : ℝ)) := by simp
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by linarith)
  rw [div_le_iff₀ (by positivity : 0 < 4 * Real.log (Z : ℝ))]
  linarith

private theorem subsetSum_primes_interval_extension {A : Finset ℕ} {L U N₁ N₂ : ℕ}
    (hcov : ∀ m ∈ Icc L U, SubsetSum A m) (hLU : L ≤ U)
    (hN₁ : 2 ≤ N₁) (hdisj : Disjoint A (primesInIcc N₁ N₂))
    (hW : 2 * N₁ ≤ U - L + 1)
    (hZ : ∀ Z : ℕ, N₁ ≤ Z → Z ≤ N₂ → (Z : ℝ) / (4 * Real.log (Z : ℝ)) ≤
      ((primesInIcc Z (2 * Z)).card : ℝ))
    (hN₁_large : ∀ Z : ℕ, N₁ ≤ Z → 16 * Real.log (Z : ℝ) ≤ (Z : ℝ)) :
    ∀ m ∈ Icc L (U + ∑ p ∈ primesInIcc N₁ N₂, p),
      SubsetSum (A ∪ primesInIcc N₁ N₂) m := by
  refine subsetSum_union_Icc_of_le_sum hcov hLU hdisj fun p hp ↦ ?_
  rcases mem_primesInIcc.mp hp with ⟨hp1, hp2, _⟩
  by_cases hsmall : p ≤ 2 * N₁
  · omega
  · push Not at hsmall
    set Z : ℕ := p / 2
    have hZ_ge : N₁ ≤ Z := by omega
    have hZ_le : Z ≤ N₂ := by omega
    have hsub : primesInIcc Z (p - 1) ⊆ (primesInIcc N₁ N₂).filter (· < p) := fun q hq ↦ by
      rcases mem_primesInIcc.mp hq with ⟨hq1, hq2, hqp⟩
      exact mem_filter.mpr ⟨mem_primesInIcc.mpr ⟨by omega, by omega, hqp⟩, by omega⟩
    have hcard_ge : (primesInIcc Z (2 * Z)).card - 1 ≤ (primesInIcc Z (p - 1)).card := by
      have hsub2 : primesInIcc Z (2 * Z) ⊆ insert p (primesInIcc Z (p - 1)) := fun q hq ↦ by
        rcases mem_primesInIcc.mp hq with ⟨hq1, hq2, hqp⟩
        by_cases hqp_eq : q = p
        · subst hqp_eq; exact mem_insert_self q _
        · exact mem_insert_of_mem (mem_primesInIcc.mpr ⟨hq1, by omega, hqp⟩)
      have h1 := card_le_card hsub2
      have h2 := card_insert_le p (primesInIcc Z (p - 1))
      omega
    have hsum_ge : Z * (primesInIcc Z (p - 1)).card ≤
        ∑ e ∈ (primesInIcc N₁ N₂).filter (· < p), e := by
      calc Z * (primesInIcc Z (p - 1)).card
          = ∑ _e ∈ primesInIcc Z (p - 1), Z := by simp [mul_comm]
        _ ≤ ∑ e ∈ primesInIcc Z (p - 1), e :=
            sum_le_sum fun e he ↦ (mem_primesInIcc.mp he).1
        _ ≤ ∑ e ∈ (primesInIcc N₁ N₂).filter (· < p), e := sum_le_sum_of_subset hsub
    have hlogZ_pos : 0 < Real.log (Z : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
    have hcard_real : (4 : ℝ) ≤ ((primesInIcc Z (2 * Z)).card : ℝ) := by
      have h1 := hZ Z hZ_ge hZ_le
      have h2 := hN₁_large Z hZ_ge
      have h3 : (4 : ℝ) ≤ (Z : ℝ) / (4 * Real.log (Z : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hcard_nat : 4 ≤ (primesInIcc Z (2 * Z)).card := by exact_mod_cast hcard_real
    have hcard_p1 : 3 ≤ (primesInIcc Z (p - 1)).card := by omega
    have hp_le_3Z : p ≤ 3 * Z := by omega
    have h3Z_le : 3 * Z ≤ Z * (primesInIcc Z (p - 1)).card := by nlinarith
    omega

private theorem exists_pigeonhole_prime_pairs {X K D : ℕ}
    (hD_pos : 1 ≤ D)
    (hcard_big : 2 * (2 * D * K + X / D + 4) ≤ (primesInIcc X (2 * X)).card) :
    ∃ (d : ℕ) (S : Finset ℕ), 1 ≤ d ∧ d ≤ D ∧
      (∀ i ∈ S, X ≤ Nat.nth Nat.Prime (2 * i) ∧ Nat.nth Nat.Prime (2 * i + 1) ≤ 2 * X) ∧
      (∀ i ∈ S, Nat.nth Nat.Prime (2 * i + 1) - Nat.nth Nat.Prime (2 * i) = d) ∧
      S.card = K := by
  classical
  let s₀ := Nat.count Nat.Prime X
  let t₀ := Nat.count Nat.Prime (2 * X + 1)
  have himg : (Ico s₀ t₀).image (Nat.nth Nat.Prime) = primesInIcc X (2 * X) := by
    ext p; simp only [mem_image, mem_Ico, mem_primesInIcc]
    constructor
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      have hp := Nat.prime_nth_prime j
      have h1 : X ≤ Nat.nth Nat.Prime j := by
        by_contra hlt; push Not at hlt
        have hsucc : Nat.nth Nat.Prime j + 1 ≤ X := by omega
        have hlt_s : j < s₀ := by
          have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime j + 1) = j + 1 := by
            rw [Nat.count_succ, ite_eq_left hp,
              Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
          have hle := Nat.count_monotone Nat.Prime hsucc
          change Nat.count Nat.Prime (Nat.nth Nat.Prime j + 1) ≤ s₀ at hle
          omega
        omega
      have h2 : Nat.nth Nat.Prime j ≤ 2 * X := by
        by_contra hgt; push Not at hgt
        have hle : t₀ ≤ j := by
          have h1 := Nat.count_monotone Nat.Prime (show 2 * X + 1 ≤ Nat.nth Nat.Prime j by omega)
          rwa [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at h1
        omega
      exact ⟨h1, h2, hp⟩
    · rintro ⟨h1, h2, hp⟩
      refine ⟨Nat.count Nat.Prime p, ⟨Nat.count_monotone Nat.Prime h1, ?_⟩, Nat.nth_count hp⟩
      exact (Nat.count_lt_count_succ_iff.mpr hp).trans_le
        (Nat.count_monotone Nat.Prime (show p + 1 ≤ 2 * X + 1 by omega))
  have hcount_eq : t₀ - s₀ = (primesInIcc X (2 * X)).card := by
    rw [← himg, Finset.card_image_of_injective (Ico s₀ t₀) strictMono_nth_prime.injective,
      Nat.card_Ico]
  let a := (s₀ + 1) / 2
  let b := t₀ / 2
  let J := Ico a b
  have hJ_mem :
      ∀ i ∈ J, X ≤ Nat.nth Nat.Prime (2 * i) ∧ Nat.nth Nat.Prime (2 * i + 1) ≤ 2 * X := by
    intro i hi
    have hi_bounds := mem_Ico.mp hi
    have h2i_ge : s₀ ≤ 2 * i := by omega
    have h2i1_lt : 2 * i + 1 < t₀ := by omega
    have hm1 : Nat.nth Nat.Prime (2 * i) ∈ primesInIcc X (2 * X) := by
      rw [← himg]; exact mem_image.mpr ⟨2 * i, mem_Ico.mpr ⟨h2i_ge, by omega⟩, rfl⟩
    have hm2 : Nat.nth Nat.Prime (2 * i + 1) ∈ primesInIcc X (2 * X) := by
      rw [← himg]; exact mem_image.mpr ⟨2 * i + 1, mem_Ico.mpr ⟨by omega, h2i1_lt⟩, rfl⟩
    exact ⟨(mem_primesInIcc.mp hm1).1, (mem_primesInIcc.mp hm2).2.1⟩
  let gap : ℕ → ℕ := fun i ↦ Nat.nth Nat.Prime (2 * i + 1) - Nat.nth Nat.Prime (2 * i)
  have hgap_pos : ∀ i ∈ J, 1 ≤ gap i := fun i _ ↦ by
    have : Nat.nth Nat.Prime (2 * i) < Nat.nth Nat.Prime (2 * i + 1) :=
      strictMono_nth_prime (by omega)
    dsimp only [gap]; omega
  have hsum_gaps : ∑ i ∈ J, gap i ≤ X := by
    rcases J.eq_empty_or_nonempty with hJ_eq | hJ_ne
    · rw [hJ_eq, sum_empty]; omega
    · have hab : a < b := by
        rcases hJ_ne with ⟨i, hi⟩; rw [mem_Ico] at hi; omega
      have htel : ∀ n : ℕ, a ≤ n → n ≤ b →
          ∑ i ∈ Ico a n, gap i ≤ Nat.nth Nat.Prime (2 * n) - Nat.nth Nat.Prime (2 * a) := by
        intro n han hnb
        induction n, han using Nat.le_induction with
        | base => simp
        | succ m ham ih =>
          rw [Finset.sum_Ico_succ_top ham]
          have hih := ih (by omega)
          have h1 : Nat.nth Nat.Prime (2 * a) ≤ Nat.nth Nat.Prime (2 * m) :=
            strictMono_nth_prime.monotone (by omega)
          have h2 : Nat.nth Nat.Prime (2 * m) < Nat.nth Nat.Prime (2 * m + 1) :=
            strictMono_nth_prime (by omega)
          have h3 : Nat.nth Nat.Prime (2 * m + 1) < Nat.nth Nat.Prime (2 * (m + 1)) :=
            strictMono_nth_prime (by omega)
          dsimp only [gap] at hih ⊢; omega
      have hlast : b - 1 ∈ J := mem_Ico.mpr ⟨by omega, by omega⟩
      have hsplit : Ico a b = insert (b - 1) (Ico a (b - 1)) := by
        ext i; simp only [mem_Ico, mem_insert]; omega
      have hnotmem : b - 1 ∉ Ico a (b - 1) := by simp
      rw [show J = Ico a b from rfl, hsplit, sum_insert hnotmem]
      have h1 := htel (b - 1) (by omega) (by omega)
      have hlow := (hJ_mem a (mem_Ico.mpr ⟨le_rfl, hab⟩)).1
      have hhi := (hJ_mem (b - 1) hlast).2
      have hmono : Nat.nth Nat.Prime (2 * a) ≤ Nat.nth Nat.Prime (2 * (b - 1)) :=
        strictMono_nth_prime.monotone (by omega)
      have hlt : Nat.nth Nat.Prime (2 * (b - 1)) < Nat.nth Nat.Prime (2 * (b - 1) + 1) :=
        strictMono_nth_prime (by omega)
      dsimp only [gap] at h1 ⊢; omega
  let J_good := J.filter (fun i ↦ gap i ≤ D)
  let J_bad := J.filter (fun i ↦ D < gap i)
  have hbad_card : J_bad.card ≤ X / D := by
    have h1 : J_bad.card * D ≤ ∑ i ∈ J_bad, gap i := by
      calc J_bad.card * D = ∑ _i ∈ J_bad, D := by simp
        _ ≤ ∑ i ∈ J_bad, gap i := sum_le_sum fun i hi ↦ by
            have := (mem_filter.mp hi).2; omega
    have h2 : ∑ i ∈ J_bad, gap i ≤ ∑ i ∈ J, gap i :=
      sum_le_sum_of_subset (filter_subset _ J)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (h1.trans (h2.trans hsum_gaps))
  have hJ_card : J.card = b - a := Nat.card_Ico a b
  have hgood_card : D * K ≤ J_good.card := by
    have hpart : J_good.card + J_bad.card = J.card := by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun i hi1 hi2 ↦ by
        have := (mem_filter.mp hi1).2; have := (mem_filter.mp hi2).2; omega)]
      congr 1; ext i; simp only [J_good, J_bad, mem_union, mem_filter]
      exact ⟨fun h ↦ by rcases h with ⟨hJ, _⟩ | ⟨hJ, _⟩ <;> exact hJ,
        fun hJ ↦ (le_or_gt (gap i) D).imp (fun h ↦ ⟨hJ, h⟩) (fun h ↦ ⟨hJ, h⟩)⟩
    have hassoc : 2 * D * K = 2 * (D * K) := by ring
    omega
  have hpig := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := J_good) (t := Icc 1 D) (f := gap) (n := K)
    (fun i hi ↦ mem_Icc.mpr ⟨hgap_pos i (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩)
    ⟨1, mem_Icc.mpr ⟨le_rfl, hD_pos⟩⟩
    (by simp [Nat.card_Icc, hgood_card])
  rcases hpig with ⟨d, hd, hfiber⟩
  rcases Finset.exists_subset_card_eq hfiber with ⟨S, hS_sub, hS_card⟩
  refine ⟨d, S, (mem_Icc.mp hd).1, (mem_Icc.mp hd).2,
    fun i hi ↦ hJ_mem i (mem_filter.mp (mem_filter.mp (hS_sub hi)).1).1,
    fun i hi ↦ (mem_filter.mp (hS_sub hi)).2, hS_card⟩

private theorem subsetSum_ap_of_prime_pairs {d : ℕ} {S : Finset ℕ}
    (hgap : ∀ i ∈ S, Nat.nth Nat.Prime (2 * i + 1) - Nat.nth Nat.Prime (2 * i) = d) :
    let A := S.image (fun i ↦ Nat.nth Nat.Prime (2 * i)) ∪
      S.image (fun i ↦ Nat.nth Nat.Prime (2 * i + 1))
    let S₀ := ∑ i ∈ S, Nat.nth Nat.Prime (2 * i)
    ∀ t ≤ S.card, SubsetSum A (S₀ + t * d) := by
  intro A S₀ t ht
  rcases Finset.exists_subset_card_eq ht with ⟨T, hT_sub, hT_card⟩
  let S₁ := (S \ T).image (fun i ↦ Nat.nth Nat.Prime (2 * i))
  let S₂ := T.image (fun i ↦ Nat.nth Nat.Prime (2 * i + 1))
  have hinj0 : Function.Injective (fun i ↦ Nat.nth Nat.Prime (2 * i)) :=
    fun i j h ↦ by have := strictMono_nth_prime.injective h; omega
  have hinj1 : Function.Injective (fun i ↦ Nat.nth Nat.Prime (2 * i + 1)) :=
    fun i j h ↦ by have := strictMono_nth_prime.injective h; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_left]; intro x hx1 hx2
    rcases mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases mem_image.mp hx2 with ⟨j, _, h⟩
    have := strictMono_nth_prime.injective h; omega
  refine ⟨S₁ ∪ S₂, union_subset_union (image_subset_image sdiff_subset)
    (image_subset_image hT_sub), ?_⟩
  rw [sum_union hdisj, sum_image (fun _ _ _ _ h ↦ hinj0 h), sum_image (fun _ _ _ _ h ↦ hinj1 h)]
  have hsum2 : ∑ i ∈ T, Nat.nth Nat.Prime (2 * i + 1) =
      (∑ i ∈ T, Nat.nth Nat.Prime (2 * i)) + t * d := by
    have hcongr : ∑ i ∈ T, Nat.nth Nat.Prime (2 * i + 1) =
        ∑ i ∈ T, (Nat.nth Nat.Prime (2 * i) + d) :=
      sum_congr rfl fun i hi ↦ by
        have hlt : Nat.nth Nat.Prime (2 * i) < Nat.nth Nat.Prime (2 * i + 1) :=
          strictMono_nth_prime (by omega)
        have := hgap i (hT_sub hi); omega
    rw [hcongr, sum_add_distrib, sum_const, smul_eq_mul, hT_card]
  have hsplit : ∑ i ∈ S \ T, Nat.nth Nat.Prime (2 * i) + ∑ i ∈ T, Nat.nth Nat.Prime (2 * i) =
      S₀ := sum_sdiff hT_sub
  rw [hsum2]; omega

/-- Analytic logarithm and fourth-power bounds for `P : ℕ` satisfying `exp (exp 80) ≤ P`. -/
theorem exp_ee80_bounds {P : ℕ} (hP : Real.exp (Real.exp 80) ≤ (P : ℝ)) :
    Real.exp 80 ≤ Real.log (P : ℝ) ∧
      (10 ^ 6 : ℝ) ≤ Real.log (P : ℝ) ∧
      Real.exp 100 ≤ (P : ℝ) ∧
      (Real.log (P : ℝ)) ^ 4 ≤ Real.exp (-134) * (P : ℝ) := by
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP
  have hlog_ee : Real.exp 80 ≤ Real.log (P : ℝ) := by
    rw [← Real.log_exp (Real.exp 80)]; exact Real.log_le_log (Real.exp_pos _) hP
  have he80_106 : (10 ^ 6 : ℝ) ≤ Real.exp 80 := by
    have := Real.pow_div_factorial_le_exp 80 (by norm_num) 4
    norm_num [Nat.factorial] at this; linarith
  have hlog_106 : (10 ^ 6 : ℝ) ≤ Real.log (P : ℝ) := he80_106.trans hlog_ee
  have hlog_pos : 0 < Real.log (P : ℝ) := by linarith
  have hP_100 : Real.exp 100 ≤ (P : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans hP
  have hlog_pow4 : (Real.log (P : ℝ)) ^ 4 ≤ Real.exp (-134) * (P : ℝ) := by
    have h1 := Real.log_le_rpow_div hlog_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : (1000 : ℝ) ≤ (Real.log (P : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow,
        show (1000 : ℝ) = Real.sqrt (1000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h3 : (Real.log (P : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (P : ℝ)) ^ (1 / 2 : ℝ) =
        Real.log (P : ℝ) := by rw [← Real.rpow_add hlog_pos]; norm_num
    have hll : Real.log (Real.log (P : ℝ)) ≤ Real.log (P : ℝ) / 500 := by
      nlinarith only [h1, h2, h3, hlog_pos]
    have hle : Real.log ((Real.log (P : ℝ)) ^ 4) ≤ Real.log (P : ℝ) - 134 := by
      rw [Real.log_pow]; push_cast; linarith
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_log (pow_pos hlog_pos 4), Real.exp_sub, Real.exp_log hP_pos] at hexp
    rwa [Real.exp_neg, inv_mul_eq_div]
  exact ⟨hlog_ee, hlog_106, hP_100, hlog_pow4⟩

private theorem base_prime_param_bounds {Z₁ : ℝ} {P : ℕ}
    (hZ₁ : ∀ Z : ℕ, Z₁ ≤ (Z : ℝ) →
      (Z : ℝ) / (4 * Real.log (Z : ℝ)) ≤ ((primesInIcc Z (2 * Z)).card : ℝ))
    (hP_ee : Real.exp (Real.exp 80) ≤ (P : ℝ))
    (hP_Z₁ : Z₁ ≤ (P : ℝ)) :
    let X : ℕ := ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊
    let D : ℕ := ⌈20 * Real.log (X : ℝ)⌉₊
    let Y : ℕ := ⌈Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ))⌉₊
    1 ≤ D ∧ D < 2 * P ∧ 4 * P < X ∧ Y < X ∧
      2 * (2 * D * (13 * P) + X / D + 4) ≤ (primesInIcc X (2 * X)).card ∧
      D ≤ (primesInIcc (2 * P) (4 * P)).card := by
  obtain ⟨hlogP_ee, hlogP_106, _, hlog4_exp⟩ := exp_ee80_bounds hP_ee
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  have hP_1000 : (1000 : ℝ) ≤ P := by
    have h1 := Real.pow_div_factorial_le_exp 100 (by norm_num) 2
    norm_num [Nat.factorial] at h1
    have hP_100 := (exp_ee80_bounds hP_ee).2.2.1
    linarith
  have hlogP_pos : 0 < Real.log (P : ℝ) := by linarith
  have hlog_pow4 : (Real.log (P : ℝ)) ^ 4 ≤ (P : ℝ) := by
    have : Real.exp (-134) ≤ 1 := by
      rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (134 : ℝ)])
    nlinarith only [hlog4_exp, this, hP_pos]
  have hsqrt_le : Real.sqrt (Real.log (P : ℝ)) ≤ Real.log (P : ℝ) := by
    calc Real.sqrt (Real.log (P : ℝ)) ≤ Real.sqrt ((Real.log (P : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hlogP_106])
      _ = Real.log (P : ℝ) := Real.sqrt_sq hlogP_pos.le
  set X : ℕ := ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊
  set D : ℕ := ⌈20 * Real.log (X : ℝ)⌉₊
  set K : ℕ := 13 * P
  set Y : ℕ := ⌈Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ))⌉₊
  have hX_lo : (P : ℝ) * (Real.log (P : ℝ)) ^ 4 - 1 ≤ (X : ℝ) := (Nat.sub_one_lt_floor _).le
  have hX_hi : (X : ℝ) ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 4 := Nat.floor_le (by positivity)
  have hlog4_big : (10 ^ 6 : ℝ) ^ 4 ≤ (Real.log (P : ℝ)) ^ 4 := by gcongr
  have hX_half : (P : ℝ) * (Real.log (P : ℝ)) ^ 4 / 2 ≤ (X : ℝ) := by
    nlinarith only [hX_lo, hlog4_big, hP_1000]
  have hX_ge_P : (P : ℝ) ≤ (X : ℝ) := by nlinarith only [hX_half, hlog4_big, hP_1000]
  have hX_pos : (0 : ℝ) < X := by linarith
  have hlogX_le : Real.log (X : ℝ) ≤ 2 * Real.log (P : ℝ) := by
    calc Real.log (X : ℝ) ≤ Real.log ((P : ℝ) ^ 2) :=
          Real.log_le_log hX_pos (by nlinarith only [hX_hi, hlog_pow4, hP_pos])
      _ = 2 * Real.log (P : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hlogX_ge : (10 ^ 6 : ℝ) ≤ Real.log (X : ℝ) :=
    hlogP_106.trans (Real.log_le_log hP_pos hX_ge_P)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hD_pos : 1 ≤ D := Nat.ceil_pos.mpr (by linarith)
  have hD_lo : 20 * Real.log (X : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
  have hD_le2 : (D : ℝ) ≤ 41 * Real.log (P : ℝ) := by
    have : (D : ℝ) ≤ 20 * Real.log (X : ℝ) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    linarith
  have hlog_sq_le : (Real.log (P : ℝ)) ^ 2 * 10 ^ 12 ≤ (Real.log (P : ℝ)) ^ 4 := by
    have h2 : (10 ^ 6 : ℝ) ^ 2 ≤ (Real.log (P : ℝ)) ^ 2 := by gcongr
    have h4 : (Real.log (P : ℝ)) ^ 4 = (Real.log (P : ℝ)) ^ 2 * (Real.log (P : ℝ)) ^ 2 := by ring
    nlinarith only [h2, h4, sq_nonneg (Real.log (P : ℝ))]
  have hlog_sq_le_P : (Real.log (P : ℝ)) ^ 2 * 10 ^ 12 ≤ (P : ℝ) := hlog_sq_le.trans hlog_pow4
  have hD_lt_2P : D < 2 * P := by
    have hlog_le_sq : Real.log (P : ℝ) ≤ (Real.log (P : ℝ)) ^ 2 := by nlinarith only [hlogP_106]
    exact_mod_cast (show (D : ℝ) < 2 * (P : ℝ) by linarith)
  have h4P_lt_X : 4 * P < X := by
    exact_mod_cast
      (show (4 : ℝ) * (P : ℝ) < (X : ℝ) by nlinarith only [hX_half, hlog4_big, hP_1000])
  have hY_lt_X : Y < X := by
    have hY_hi : (Y : ℝ) ≤ Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hexp70_le : Real.exp 70 ≤ Real.log (P : ℝ) :=
      (Real.exp_le_exp.mpr (by norm_num)).trans hlogP_ee
    have h1 : Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ)) ≤
        (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by
      have ha : Real.exp 70 * (P : ℝ) ≤ Real.log (P : ℝ) * (P : ℝ) :=
        mul_le_mul_of_nonneg_right hexp70_le hP_pos.le
      calc Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ))
          ≤ Real.log (P : ℝ) * (P : ℝ) * Real.log (P : ℝ) :=
            mul_le_mul ha hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by ring
    have h2 : (P : ℝ) * (Real.log (P : ℝ)) ^ 2 * 10 ^ 12 ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 4 := by
      nlinarith only [hlog_sq_le, hP_pos]
    exact_mod_cast
      (show (Y : ℝ) < (X : ℝ) by nlinarith only [hY_hi, h1, h2, hX_half, hP_1000, hlog4_big])
  have hcard_big : 2 * (2 * D * K + X / D + 4) ≤ (primesInIcc X (2 * X)).card := by
    have hcard_X := hZ₁ X (hP_Z₁.trans hX_ge_P)
    have hXD : ((X / D : ℕ) : ℝ) ≤ (X : ℝ) / (20 * Real.log (X : ℝ)) :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_left hX_pos.le (by positivity) hD_lo)
    have hDK_le : 4 * (D : ℝ) * (K : ℝ) + 8 ≤ (X : ℝ) / (10 * Real.log (X : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hK_eq : (K : ℝ) = 13 * (P : ℝ) := by push_cast [K]; ring
      have hDK : 4 * (D : ℝ) * (K : ℝ) ≤ 2132 * (P : ℝ) * Real.log (P : ℝ) := by
        rw [hK_eq]; nlinarith only [hD_le2, hP_pos]
      have h1 : (4 * (D : ℝ) * (K : ℝ) + 8) * (10 * Real.log (X : ℝ)) ≤
          42640 * (P : ℝ) * (Real.log (P : ℝ)) ^ 2 + 160 * Real.log (P : ℝ) := by
        have hpos1 : 0 ≤ 4 * (D : ℝ) * (K : ℝ) + 8 := by positivity
        have hstep1 : (4 * (D : ℝ) * (K : ℝ) + 8) * (10 * Real.log (X : ℝ)) ≤
            (4 * (D : ℝ) * (K : ℝ) + 8) * (20 * Real.log (P : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos1
        have hstep2 : (4 * (D : ℝ) * (K : ℝ) + 8) * (20 * Real.log (P : ℝ)) ≤
            (2132 * (P : ℝ) * Real.log (P : ℝ) + 8) * (20 * Real.log (P : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith [show (2132 * (P : ℝ) * Real.log (P : ℝ) + 8) * (20 * Real.log (P : ℝ)) =
            42640 * (P : ℝ) * (Real.log (P : ℝ)) ^ 2 + 160 * Real.log (P : ℝ) by ring]
      have h2 : 42640 * (P : ℝ) * (Real.log (P : ℝ)) ^ 2 + 160 * Real.log (P : ℝ) ≤
          (P : ℝ) * (Real.log (P : ℝ)) ^ 4 / 2 := by
        have h3 : (P : ℝ) * (Real.log (P : ℝ)) ^ 2 * 10 ^ 12 ≤
            (P : ℝ) * (Real.log (P : ℝ)) ^ 4 := by
          nlinarith only [hlog_sq_le, hP_pos]
        have h4 : Real.log (P : ℝ) ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by
          nlinarith only [hP_1000, hlogP_106]
        linarith
      linarith
    have hsum_div : (X : ℝ) / (10 * Real.log (X : ℝ)) + 2 * ((X : ℝ) / (20 * Real.log (X : ℝ))) ≤
        (X : ℝ) / (4 * Real.log (X : ℝ)) := by
      have h5 : (X : ℝ) / (10 * Real.log (X : ℝ)) + 2 * ((X : ℝ) / (20 * Real.log (X : ℝ))) =
          (X : ℝ) / (5 * Real.log (X : ℝ)) := by ring
      rw [h5]
      exact div_le_div_of_nonneg_left hX_pos.le (by positivity) (by linarith)
    have hcast : ((2 * (2 * D * K + X / D + 4) : ℕ) : ℝ) =
        4 * (D : ℝ) * (K : ℝ) + 8 + 2 * ((X / D : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast (show ((2 * (2 * D * K + X / D + 4) : ℕ) : ℝ) ≤
      ((primesInIcc X (2 * X)).card : ℝ) by linarith)
  have hD_le_card : D ≤ (primesInIcc (2 * P) (4 * P)).card := by
    have h2P_pos : (0 : ℝ) < ((2 * P : ℕ) : ℝ) := by push_cast; linarith
    have hZ := hZ₁ (2 * P) (by push_cast; linarith)
    rw [show 2 * (2 * P) = 4 * P by ring] at hZ
    have hlog2P : Real.log ((2 * P : ℕ) : ℝ) ≤ 2 * Real.log (P : ℝ) := by
      calc Real.log ((2 * P : ℕ) : ℝ) ≤ Real.log ((P : ℝ) ^ 2) :=
            Real.log_le_log h2P_pos (by push_cast; nlinarith only [hP_1000])
        _ = 2 * Real.log (P : ℝ) := by rw [Real.log_pow]; push_cast; ring
    have hlog2P_pos : 0 < Real.log ((2 * P : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
    have h2P_div : (D : ℝ) ≤ ((2 * P : ℕ) : ℝ) / (4 * Real.log ((2 * P : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2Pc : ((2 * P : ℕ) : ℝ) = 2 * (P : ℝ) := by push_cast; ring
      have h1 : (D : ℝ) * (4 * Real.log ((2 * P : ℕ) : ℝ)) ≤ 328 * (Real.log (P : ℝ)) ^ 2 := by
        calc (D : ℝ) * (4 * Real.log ((2 * P : ℕ) : ℝ))
            ≤ (41 * Real.log (P : ℝ)) * (4 * (2 * Real.log (P : ℝ))) :=
              mul_le_mul hD_le2 (by linarith) (by positivity) (by positivity)
          _ = 328 * (Real.log (P : ℝ)) ^ 2 := by ring
      linarith [h2Pc, h1, hlog_sq_le_P, sq_nonneg (Real.log (P : ℝ))]
    exact_mod_cast (h2P_div.trans hZ)
  exact ⟨hD_pos, hD_lt_2P, h4P_lt_X, hY_lt_X, hcard_big, hD_le_card⟩

private theorem base_prime_tail_sum_ge {Z₁ : ℝ} {P : ℕ}
    (hZ₁ : ∀ Z : ℕ, Z₁ ≤ (Z : ℝ) →
      (Z : ℝ) / (4 * Real.log (Z : ℝ)) ≤ ((primesInIcc Z (2 * Z)).card : ℝ))
    (hP_ee : Real.exp (Real.exp 80) ≤ (P : ℝ))
    (hP_Z₁ : Z₁ ≤ (P : ℝ))
    (hY_lt_X : ⌈Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ))⌉₊ <
      ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊) :
    Real.exp 133 * (P : ℝ) ^ 2 ≤
      ((∑ p ∈ primesInIcc (4 * P + 1)
        ⌈Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ))⌉₊, p : ℕ) : ℝ) := by
  obtain ⟨_, hlogP_106, hP_100, hlog4_exp⟩ := exp_ee80_bounds hP_ee
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  have hP_1000 : (1000 : ℝ) ≤ P := by
    have h1 := Real.pow_div_factorial_le_exp 100 (by norm_num) 2
    norm_num [Nat.factorial] at h1; linarith
  have hlogP_pos : 0 < Real.log (P : ℝ) := by linarith
  have hlog_pow4 : (Real.log (P : ℝ)) ^ 4 ≤ (P : ℝ) := by
    have : Real.exp (-134) ≤ 1 := by
      rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (134 : ℝ)])
    nlinarith only [hlog4_exp, this, hP_pos]
  have hsqrt_ge : (1000 : ℝ) ≤ Real.sqrt (Real.log (P : ℝ)) := by
    rw [show (1000 : ℝ) = Real.sqrt (1000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set X : ℕ := ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊
  set Y : ℕ := ⌈Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ))⌉₊
  set B_ext : Finset ℕ := primesInIcc (4 * P + 1) Y
  set Zy : ℕ := Y / 2
  have hX_hi : (X : ℝ) ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ 4 := Nat.floor_le (by positivity)
  have hY_lo : Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ)) ≤ (Y : ℝ) := Nat.le_ceil _
  have hexp70 : (70 : ℝ) ≤ Real.exp 70 := by linarith [Real.add_one_le_exp (70 : ℝ)]
  have hprod_ge : 70000 * (P : ℝ) ≤ Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ)) := by
    have h1 : 70 * (P : ℝ) ≤ Real.exp 70 * (P : ℝ) := mul_le_mul_of_nonneg_right hexp70 hP_pos.le
    calc 70000 * (P : ℝ) = (70 * (P : ℝ)) * 1000 := by ring
      _ ≤ (Real.exp 70 * (P : ℝ)) * Real.sqrt (Real.log (P : ℝ)) :=
          mul_le_mul h1 hsqrt_ge (by norm_num) (by positivity)
  have hZy_lo : Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ)) / 3 ≤ (Zy : ℝ) := by
    have hY_ge2 : (Y : ℝ) - 1 ≤ 2 * (Zy : ℝ) := by
      have : Y ≤ 2 * Zy + 1 := by omega
      have hcast : (Y : ℝ) ≤ 2 * (Zy : ℝ) + 1 := by exact_mod_cast this
      linarith
    linarith
  have hZy_ge_4P : 4 * P + 1 ≤ Zy := by
    have : (4 : ℝ) * (P : ℝ) + 1 ≤ (Zy : ℝ) := by linarith
    exact_mod_cast this
  have hZy_sub : primesInIcc Zy (2 * Zy) ⊆ B_ext := fun p hp ↦ by
    rcases mem_primesInIcc.mp hp with ⟨h1, h2, hpr⟩
    exact mem_primesInIcc.mpr ⟨by omega, by omega, hpr⟩
  have hsumB_ge : Zy * (primesInIcc Zy (2 * Zy)).card ≤ ∑ p ∈ B_ext, p := by
    calc Zy * (primesInIcc Zy (2 * Zy)).card
        = ∑ _p ∈ primesInIcc Zy (2 * Zy), Zy := by simp [mul_comm]
      _ ≤ ∑ p ∈ primesInIcc Zy (2 * Zy), p := sum_le_sum fun p hp ↦ (mem_primesInIcc.mp hp).1
      _ ≤ ∑ p ∈ B_ext, p := sum_le_sum_of_subset hZy_sub
  have hZy_ge_P : (P : ℝ) ≤ (Zy : ℝ) := by linarith
  have hZy_pos : (0 : ℝ) < Zy := by linarith
  have hlogZy_le : Real.log (Zy : ℝ) ≤ 2 * Real.log (P : ℝ) := by
    have h1 : (Zy : ℝ) ≤ (P : ℝ) ^ 2 := by
      have : (Zy : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr ((Nat.div_le_self Y 2).trans hY_lt_X.le)
      nlinarith only [this, hX_hi, hlog_pow4, hP_pos]
    calc Real.log (Zy : ℝ) ≤ Real.log ((P : ℝ) ^ 2) := Real.log_le_log hZy_pos h1
      _ = 2 * Real.log (P : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hlogZy_pos : 0 < Real.log (Zy : ℝ) := Real.log_pos (by linarith)
  have hcard_Zy := hZ₁ Zy (hP_Z₁.trans hZy_ge_P)
  have h1 : (Zy : ℝ) ^ 2 / (8 * Real.log (P : ℝ)) ≤ ((∑ p ∈ B_ext, p : ℕ) : ℝ) := by
    have hcast : (Zy : ℝ) * ((primesInIcc Zy (2 * Zy)).card : ℝ) ≤
        ((∑ p ∈ B_ext, p : ℕ) : ℝ) := by exact_mod_cast hsumB_ge
    calc (Zy : ℝ) ^ 2 / (8 * Real.log (P : ℝ))
        ≤ (Zy : ℝ) ^ 2 / (4 * Real.log (Zy : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ = (Zy : ℝ) * ((Zy : ℝ) / (4 * Real.log (Zy : ℝ))) := by ring
      _ ≤ (Zy : ℝ) * ((primesInIcc Zy (2 * Zy)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_Zy hZy_pos.le
      _ ≤ ((∑ p ∈ B_ext, p : ℕ) : ℝ) := hcast
  have h2 : Real.exp 140 * (P : ℝ) ^ 2 * Real.log (P : ℝ) / 9 ≤ (Zy : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hZy_lo 2
    rwa [div_pow, mul_pow, mul_pow, Real.sq_sqrt hlogP_pos.le, ← Real.exp_nat_mul,
      show (2 : ℕ) * (70 : ℝ) = 140 by norm_num, show (3 : ℝ) ^ 2 = 9 by norm_num] at this
  have he7 : (72 : ℝ) ≤ Real.exp 7 := by
    have := Real.pow_div_factorial_le_exp 7 (by norm_num) 4
    norm_num [Nat.factorial] at this; linarith
  have h3 : Real.exp 133 * (P : ℝ) ^ 2 ≤ (Zy : ℝ) ^ 2 / (8 * Real.log (P : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h4 : 72 * Real.exp 133 ≤ Real.exp 140 := by
      rw [show (140 : ℝ) = 133 + 7 by norm_num, Real.exp_add]
      have := mul_le_mul_of_nonneg_left he7 (Real.exp_pos 133).le
      linarith
    have h5 : 72 * Real.exp 133 * ((P : ℝ) ^ 2 * Real.log (P : ℝ)) ≤
        Real.exp 140 * ((P : ℝ) ^ 2 * Real.log (P : ℝ)) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    linarith
  linarith

/-- Base prime subset-sum interval construction: for sufficiently large `P`, there exists a small
set `T₀` of primes in `[2 P, 2 ⌊P (log P)^4⌋]` whose subset sums cover an interval `[L₀, U₀]`
of width at least `exp 133 * P ^ 2`. -/
theorem exists_base_prime_subsetSum {Z₁ : ℝ}
    (hZ₁ : ∀ Z : ℕ, Z₁ ≤ (Z : ℝ) →
      (Z : ℝ) / (4 * Real.log (Z : ℝ)) ≤ ((primesInIcc Z (2 * Z)).card : ℝ)) :
    ∃ P₀ : ℝ, Real.exp (Real.exp 80) ≤ P₀ ∧ ∀ P : ℕ, P₀ ≤ (P : ℝ) →
      ∃ (T₀ : Finset ℕ) (L₀ U₀ : ℕ),
        (∀ p ∈ T₀, p.Prime ∧ 2 * P ≤ p ∧ p ≤ 2 * ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊) ∧
        10 ≤ T₀.card ∧
        ((T₀.card : ℝ) ≤ 2 * Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ))) ∧
        L₀ ≤ U₀ ∧
        L₀ ≤ 28 * P * ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊ ∧
        Real.exp 133 * (P : ℝ) ^ 2 ≤ ((U₀ - L₀ : ℕ) : ℝ) ∧
        (∀ m ∈ Icc L₀ U₀, SubsetSum T₀ m) := by
  set P₀ : ℝ := max (Real.exp (Real.exp 80)) (max Z₁ 1000)
  refine ⟨P₀, le_max_left _ _, fun P hP ↦ ?_⟩
  have hP_ee : Real.exp (Real.exp 80) ≤ (P : ℝ) := (le_max_left _ _).trans hP
  have hP_Z₁ : Z₁ ≤ (P : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hP
  have hP_1000 : (1000 : ℝ) ≤ (P : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hP
  have hP_nat : 1000 ≤ P := by exact_mod_cast hP_1000
  have hP_pos : (0 : ℝ) < P := by linarith
  obtain ⟨_, hlogP_106, _, _⟩ := exp_ee80_bounds hP_ee
  have hsqrt_ge : (1000 : ℝ) ≤ Real.sqrt (Real.log (P : ℝ)) := by
    rw [show (1000 : ℝ) = Real.sqrt (1000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set X : ℕ := ⌊(P : ℝ) * (Real.log (P : ℝ)) ^ 4⌋₊
  set D : ℕ := ⌈20 * Real.log (X : ℝ)⌉₊
  set K : ℕ := 13 * P
  set Y : ℕ := ⌈Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ))⌉₊
  obtain ⟨hD_pos, hD_lt_2P, h4P_lt_X, hY_lt_X, hcard_big, hD_le_card⟩ :=
    base_prime_param_bounds hZ₁ hP_ee hP_Z₁
  obtain ⟨d, S, hd1, hdD, hS_bounds, hS_gap, hS_card⟩ :=
    exists_pigeonhole_prime_pairs hD_pos hcard_big
  let A : Finset ℕ := S.image (fun i ↦ Nat.nth Nat.Prime (2 * i)) ∪
    S.image (fun i ↦ Nat.nth Nat.Prime (2 * i + 1))
  let S₀ : ℕ := ∑ i ∈ S, Nat.nth Nat.Prime (2 * i)
  have hAP : ∀ t ≤ K, SubsetSum A (S₀ + t * d) := by
    dsimp only [K]; rw [← hS_card]; exact subsetSum_ap_of_prime_pairs hS_gap
  have hA_sub : ∀ p ∈ A, p.Prime ∧ X ≤ p ∧ p ≤ 2 * X := fun p hp ↦ by
    rcases mem_union.mp hp with hp | hp <;> rcases mem_image.mp hp with ⟨i, hi, rfl⟩
    · exact ⟨Nat.prime_nth_prime _, (hS_bounds i hi).1,
        (strictMono_nth_prime (by omega : 2 * i < 2 * i + 1)).le.trans (hS_bounds i hi).2⟩
    · exact ⟨Nat.prime_nth_prime _,
        (hS_bounds i hi).1.trans (strictMono_nth_prime (by omega : 2 * i < 2 * i + 1)).le,
        (hS_bounds i hi).2⟩
  obtain ⟨R, hR_sub, hR_card⟩ :=
    Finset.exists_subset_card_eq (show d - 1 ≤ (primesInIcc (2 * P) (4 * P)).card by omega)
  have hAR_disj : Disjoint A R := disjoint_left.mpr fun p hpA hpR ↦ by
    have := (hA_sub p hpA).2.1; have := (mem_primesInIcc.mp (hR_sub hpR)).2.1; omega
  have hR_cop : ∀ r ∈ R, Nat.Coprime r d := fun r hr ↦ by
    rcases mem_primesInIcc.mp (hR_sub hr) with ⟨hr1, _, hrp⟩
    exact hrp.coprime_iff_not_dvd.mpr fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega
  let L₁ : ℕ := S₀ + ∑ x ∈ R, x
  let U₁ : ℕ := S₀ + K * d
  have hcov₁ : ∀ m ∈ Icc L₁ U₁, SubsetSum (A ∪ R) m :=
    subsetSum_Icc_of_ap_and_residues hAR_disj hd1 hAP
      fun c _ ↦ exists_subsetSum_modEq_of_coprime hd1 (by omega) hR_cop c
  have hsumR_le : ∑ x ∈ R, x ≤ 4 * P * d := by
    calc ∑ x ∈ R, x ≤ ∑ _x ∈ R, (4 * P) :=
          sum_le_sum fun r hr ↦ (mem_primesInIcc.mp (hR_sub hr)).2.1
      _ = (d - 1) * (4 * P) := by rw [sum_const, smul_eq_mul, hR_card]
      _ ≤ d * (4 * P) := Nat.mul_le_mul_right _ (Nat.sub_le d 1)
      _ = 4 * P * d := by ring
  have hL₁_le_U₁ : L₁ ≤ U₁ := by
    have : 4 * P * d ≤ K * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hW₁ : 2 * (4 * P + 1) ≤ U₁ - L₁ + 1 := by
    have h1 : 9 * P * d ≤ K * d - 4 * P * d := by
      have : K * d = 9 * P * d + 4 * P * d := by dsimp only [K]; ring
      omega
    have h2 : 9 * P ≤ 9 * P * d := Nat.le_mul_of_pos_right _ (by omega)
    omega
  let B_ext : Finset ℕ := primesInIcc (4 * P + 1) Y
  have hdisj_B : Disjoint (A ∪ R) B_ext := disjoint_left.mpr fun p hp1 hp2 ↦ by
    rcases mem_primesInIcc.mp hp2 with ⟨hb1, hb2, _⟩
    rcases mem_union.mp hp1 with hpA | hpR
    · have := (hA_sub p hpA).2.1; omega
    · have := (mem_primesInIcc.mp (hR_sub hpR)).2.1; omega
  have hcov₀ := subsetSum_primes_interval_extension hcov₁ hL₁_le_U₁ (by omega) hdisj_B hW₁
    (fun Z hZ _ ↦ hZ₁ Z (hP_Z₁.trans (by exact_mod_cast (by omega : P ≤ Z))))
    (fun Z hZ ↦ by
      have hZ4000 : (4000 : ℝ) ≤ Z := by exact_mod_cast (by omega : 4000 ≤ Z)
      have h1 := Real.log_le_rpow_div (by linarith : 0 ≤ (Z : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)
      have h2 : (32 : ℝ) ≤ (Z : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow,
          show (32 : ℝ) = Real.sqrt (32 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have h3 : (Z : ℝ) ^ (1 / 2 : ℝ) * (Z : ℝ) ^ (1 / 2 : ℝ) = (Z : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      nlinarith only [h1, h2, h3, hZ4000])
  refine ⟨(A ∪ R) ∪ B_ext, L₁, U₁ + ∑ p ∈ B_ext, p, ?_, ?_, ?_, by omega, ?_, ?_, hcov₀⟩
  · intro p hp
    rcases mem_union.mp hp with hpAR | hpB
    · rcases mem_union.mp hpAR with hpA | hpR
      · rcases hA_sub p hpA with ⟨hpr, h1, h2⟩; exact ⟨hpr, by omega, h2⟩
      · rcases mem_primesInIcc.mp (hR_sub hpR) with ⟨h1, h2, hpr⟩; exact ⟨hpr, h1, by omega⟩
    · rcases mem_primesInIcc.mp hpB with ⟨h1, h2, hpr⟩; exact ⟨hpr, by omega, by omega⟩
  · have hsub : S.image (fun i ↦ Nat.nth Nat.Prime (2 * i)) ⊆ (A ∪ R) ∪ B_ext :=
      (subset_union_left.trans subset_union_left).trans subset_union_left
    have hcard_img : (S.image (fun i ↦ Nat.nth Nat.Prime (2 * i))).card = 13 * P := by
      rw [Finset.card_image_of_injective S fun i j h ↦ by
        have := strictMono_nth_prime.injective h; omega, hS_card]
    have := card_le_card hsub; omega
  · have hA_card : A.card ≤ 26 * P := by
      have h1 : (S.image (fun i ↦ Nat.nth Nat.Prime (2 * i))).card ≤ S.card := Finset.card_image_le
      have h2 : (S.image (fun i ↦ Nat.nth Nat.Prime (2 * i + 1))).card ≤ S.card :=
        Finset.card_image_le
      have h3 := card_union_le (S.image (fun i ↦ Nat.nth Nat.Prime (2 * i)))
        (S.image (fun i ↦ Nat.nth Nat.Prime (2 * i + 1)))
      change A.card ≤ _ at h3
      omega
    have hB_card : B_ext.card ≤ Y := by
      calc B_ext.card ≤ (Icc (4 * P + 1) Y).card :=
            card_le_card fun p hp ↦
              mem_Icc.mpr ⟨(mem_primesInIcc.mp hp).1, (mem_primesInIcc.mp hp).2.1⟩
        _ ≤ Y := by rw [Nat.card_Icc]; omega
    have hR_card' : R.card ≤ 2 * P := by
      have : d < 2 * P := hdD.trans_lt hD_lt_2P
      omega
    have htot : ((A ∪ R) ∪ B_ext).card ≤ 28 * P + Y := by
      have h1 := card_union_le (A ∪ R) B_ext
      have h2 := card_union_le A R
      omega
    have hY_hi : (Y : ℝ) ≤ Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hexp70 : (70 : ℝ) ≤ Real.exp 70 := by linarith [Real.add_one_le_exp (70 : ℝ)]
    have h28 : 28 * (P : ℝ) + 1 ≤ Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ)) := by
      have h1 : 70 * (P : ℝ) ≤ Real.exp 70 * (P : ℝ) := mul_le_mul_of_nonneg_right hexp70 hP_pos.le
      have h2 : 70000 * (P : ℝ) ≤ Real.exp 70 * (P : ℝ) * Real.sqrt (Real.log (P : ℝ)) := by
        calc 70000 * (P : ℝ) = (70 * (P : ℝ)) * 1000 := by ring
          _ ≤ (Real.exp 70 * (P : ℝ)) * Real.sqrt (Real.log (P : ℝ)) :=
              mul_le_mul h1 hsqrt_ge (by norm_num) (by positivity)
      linarith
    have htotR : (((A ∪ R) ∪ B_ext).card : ℝ) ≤ 28 * (P : ℝ) + (Y : ℝ) := by exact_mod_cast htot
    linarith
  · have hS₀_le : S₀ ≤ 26 * P * X := by
      calc S₀ ≤ ∑ _i ∈ S, (2 * X) := sum_le_sum fun i hi ↦
            (strictMono_nth_prime (by omega : 2 * i < 2 * i + 1)).le.trans (hS_bounds i hi).2
        _ = 26 * P * X := by rw [sum_const, smul_eq_mul, hS_card]; ring
    have h4Pd : 4 * P * d ≤ 2 * P * X := by
      have : 2 * d ≤ X := by omega
      calc 4 * P * d = P * (2 * (2 * d)) := by ring
        _ ≤ P * (2 * X) := Nat.mul_le_mul_left P (by omega)
        _ = 2 * P * X := by ring
    calc L₁ = S₀ + ∑ x ∈ R, x := rfl
      _ ≤ 26 * P * X + 2 * P * X := Nat.add_le_add hS₀_le (hsumR_le.trans h4Pd)
      _ = 28 * P * X := by ring
  · exact (base_prime_tail_sum_ge hZ₁ hP_ee hP_Z₁ hY_lt_X).trans
      (Nat.cast_le.mpr (by omega : ∑ p ∈ B_ext, p ≤ U₁ + ∑ p ∈ B_ext, p - L₁))

end BasePrimeSubsetSum

end Nat
