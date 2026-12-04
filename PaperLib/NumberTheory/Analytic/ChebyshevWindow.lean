module

public import PaperLib.NumberTheory.Analytic.ChebyshevDyadic

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime Growth in Dyadic Half-Windows Without the Prime Number Theorem

This module proves unconditional, (under standard Lean axioms) lower bounds on the prime count
`(Nat.primesInIcc (n / 2 + 1) n).card` in the dyadic half-window `(n / 2, n]` using Erdős's
central-binomial factorization method, without invoking the Prime Number Theorem:

- **Unbounded prime growth**: `(Nat.primesInIcc (n / 2 + 1) n).card → ∞` as `n → ∞`
  (`Nat.exists_card_primesInIcc_half_ge`, `Nat.tendsto_card_primesInIcc_half_atTop`), deduced from
  factoring `Nat.centralBinom m` into primes `≤ 2 * m / 3` and primes in `(m, 2 * m]` and applying
  an elementary fourth-root logarithmic bound.
- **Sharp four-prime threshold**: for every `n ≥ 29`, the half-window `[n / 2 + 1, n]` contains at
  least `4` primes (`Nat.four_le_card_primesInIcc_half_of_ge_twentynine`), proved by the
  central-binomial concavity inequality for `n ≥ 4096` and a 12-step explicit four-prime ladder for
  `30 ≤ n < 4096`.
- **Sharp boundary witnesses**: concrete prime intervals demonstrating optimality at `n = 28`
  (`Nat.primesInIcc_fifteen_twentyeight`, `Nat.card_primesInIcc_fifteen_twentyeight`) and
  achievement at `n = 29` (`Nat.primesInIcc_fifteen_twentynine`,
  `Nat.card_primesInIcc_fifteen_twentynine`), together with the smaller window `[9, 17]`
  (`Nat.primesInIcc_nine_seventeen`, `Nat.card_primesInIcc_nine_seventeen`).

## Main declarations

- `Nat.exists_card_primesInIcc_half_ge`: for every `k : ℕ`, all sufficiently large `n` have at least
  `k` primes in `[n / 2 + 1, n]`.
- `Nat.tendsto_card_primesInIcc_half_atTop`: the prime count `(Nat.primesInIcc (n / 2 + 1) n).card`
  tends to `Filter.atTop` as `n → ∞`.
- `Nat.four_le_card_primesInIcc_half_of_ge_twentynine`: for every `n ≥ 29`, there are at least `4`
  primes in `[n / 2 + 1, n]`.
- `Nat.primesInIcc_fifteen_twentyeight`, `Nat.card_primesInIcc_fifteen_twentyeight`,
  `Nat.primesInIcc_fifteen_twentynine`, `Nat.card_primesInIcc_fifteen_twentynine`,
  `Nat.primesInIcc_nine_seventeen`, `Nat.card_primesInIcc_nine_seventeen`: sharp boundary
  witnesses.
-/

@[expose] public section

namespace Nat

/-! ### Erdős Central-Binomial Factorization Bound -/

/-- Erdős's central-binomial upper bound parameterized by the number of primes in `[m + 1, 2 * m]`:
for `m ≥ 3`, `m.centralBinom` is bounded by the contributions of primes `≤ 2 * m / 3` and primes in
`[m + 1, 2 * m]`. -/
private lemma centralBinom_le_pow_card_primesInIcc {m : ℕ} (hm : 3 ≤ m) :
    m.centralBinom ≤
      (2 * m) ^ (primesInIcc (m + 1) (2 * m)).card * (2 * m) ^ Nat.sqrt (2 * m) *
        4 ^ (2 * m / 3) := by
  let f : ℕ → ℕ := fun p ↦ p ^ m.centralBinom.factorization p
  let P_lo : Finset ℕ := (Finset.range (2 * m / 3 + 1)).filter Nat.Prime
  let P_hi : Finset ℕ := primesInIcc (m + 1) (2 * m)
  have hcb_eq : m.centralBinom = (∏ p ∈ P_lo, f p) * ∏ p ∈ P_hi, f p := by
    have hdisj : Disjoint P_lo P_hi := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter, Finset.mem_range] at hp1
      rw [mem_primesInIcc] at hp2
      omega
    rw [← Finset.prod_union hdisj]
    refine (m.prod_pow_factorization_centralBinom).symm.trans ?_
    symm
    apply Finset.prod_subset
    · intro p hp
      rw [Finset.mem_range]
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · rw [Finset.mem_filter, Finset.mem_range] at hp1; omega
      · rw [mem_primesInIcc] at hp2; omega
    · intro p hp hnot
      rw [Finset.mem_range] at hp
      by_cases hpr : p.Prime
      · have hgt : 2 * m / 3 < p := by
          by_contra hle
          exact hnot (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩))
        have hle_m : p ≤ m := by
          by_contra hgt_m
          exact hnot (Finset.mem_union_right _
            (mem_primesInIcc.mpr ⟨by omega, by omega, hpr⟩))
        have h23 : 2 * m < 3 * p := by omega
        dsimp only [f]
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hle_m h23,
          pow_zero]
      · dsimp only [f]
        rw [Nat.factorization_eq_zero_of_not_prime m.centralBinom hpr, pow_zero]
  have hprod_hi : ∏ p ∈ P_hi, f p ≤ (2 * m) ^ P_hi.card := by
    refine (Finset.prod_le_prod fun p _ ↦
      Nat.pow_factorization_choose_le (by omega : 0 < 2 * m)).trans ?_
    rw [Finset.prod_const]
  have hprod_lo : ∏ p ∈ P_lo, f p ≤ (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not P_lo (· ≤ Nat.sqrt (2 * m))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod fun p _ ↦
        Nat.pow_factorization_choose_le (by omega : 0 < 2 * m)).trans ?_
      rw [Finset.prod_const]
      have hIcc : (Finset.Icc 1 (Nat.sqrt (2 * m))).card = Nat.sqrt (2 * m) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine Nat.pow_le_pow_right (by omega)
        ((Finset.card_le_card fun x hx ↦ ?_).trans hIcc.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * m / 3))
      refine (Finset.prod_le_prod fun p hp ↦ (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        refine (Nat.pow_le_pow_right (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans
          (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      · refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
        exact fun p hp _ ↦ (Finset.mem_filter.mp hp).2.one_lt.le
  rw [hcb_eq]
  calc
    (∏ p ∈ P_lo, f p) * (∏ p ∈ P_hi, f p)
        ≤ ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3)) * (2 * m) ^ P_hi.card :=
          Nat.mul_le_mul hprod_lo hprod_hi
    _ = (2 * m) ^ P_hi.card * (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) := by ring

/-- Coupled lower and upper bound on `m * m.centralBinom` for `m ≥ 4`. -/
private lemma four_pow_lt_mul_bound_primesInIcc {m : ℕ} (hm : 4 ≤ m) :
    4 ^ m <
      m * (2 * m) ^ (primesInIcc (m + 1) (2 * m)).card * (2 * m) ^ Nat.sqrt (2 * m) *
        4 ^ (2 * m / 3) := by
  have hlow : 4 ^ m < m * m.centralBinom :=
    Nat.four_pow_lt_mul_centralBinom m hm
  have hup := Nat.mul_le_mul_left m (centralBinom_le_pow_card_primesInIcc (m := m) (by omega))
  calc
    4 ^ m < m * m.centralBinom := hlow
    _ ≤ m * ((2 * m) ^ (primesInIcc (m + 1) (2 * m)).card * (2 * m) ^ Nat.sqrt (2 * m) *
          4 ^ (2 * m / 3)) := hup
    _ = m * (2 * m) ^ (primesInIcc (m + 1) (2 * m)).card * (2 * m) ^ Nat.sqrt (2 * m) *
          4 ^ (2 * m / 3) := by ring

/-! ### Unbounded Growth of Primes in Dyadic Half-Windows -/

/-- For every `k : ℕ`, all sufficiently large natural numbers `n` satisfy
`k ≤ (Nat.primesInIcc (n / 2 + 1) n).card`, proved unconditionally without the Prime Number
Theorem via Erdős's central-binomial factorization bound. -/
theorem exists_card_primesInIcc_half_ge (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, k ≤ (primesInIcc (n / 2 + 1) n).card := by
  let C : ℕ := 25 + 24 * (k + 1)
  refine ⟨2 * C ^ 4, fun n hn ↦ ?_⟩
  set m : ℕ := n / 2 with hm_def
  have hm_ge : C ^ 4 ≤ m := by omega
  have hC_ge : 49 ≤ C := by dsimp only [C]; omega
  have hm4 : 4 ≤ m := by
    have h49 : 4 ≤ C ^ 4 := by
      calc 4 ≤ C := by omega
        _ = C ^ 1 := (pow_one C).symm
        _ ≤ C ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    exact h49.trans hm_ge
  have hsub : primesInIcc (m + 1) (2 * m) ⊆ primesInIcc (n / 2 + 1) n :=
    primesInIcc_subset_primesInIcc (by omega) (by omega)
  by_contra hlt
  have hcard : (primesInIcc (m + 1) (2 * m)).card ≤ k :=
    (Finset.card_le_card hsub).trans (Nat.le_of_lt (not_le.mp hlt))
  have hnat : 4 ^ m < m * (2 * m) ^ k * (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) := by
    refine (four_pow_lt_mul_bound_primesInIcc hm4).trans_le ?_
    gcongr
  have hreal : ((4 : ℝ) ^ m) <
      (m : ℝ) * (2 * (m : ℝ)) ^ k * (2 * (m : ℝ)) ^ Nat.sqrt (2 * m) *
        (4 : ℝ) ^ (2 * m / 3) := by
    exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h4m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hlog_lt := Real.log_lt_log h4m_pos hreal
  rw [Real.log_pow,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul hm_pos.ne' (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_lt
  have hdiv : ((2 * m / 3 : ℕ) : ℝ) ≤ 2 * (m : ℝ) / 3 := by
    have h3 : 3 * (2 * m / 3) ≤ 2 * m := Nat.mul_div_le (2 * m) 3
    have h3r : (3 : ℝ) * ((2 * m / 3 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h3
    linarith
  have hlog4_ge : (1 : ℝ) ≤ Real.log 4 := by
    have hinv : Real.log ((2 : ℝ)⁻¹) ≤ (2 : ℝ)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_inv] at hinv
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have hsqrt_le : (Nat.sqrt (2 * m) : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := by
    exact_mod_cast Real.nat_sqrt_le_real_sqrt
  let u : ℝ := Real.sqrt (Real.sqrt (2 * (m : ℝ)))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h2m_pos)
  have hu2 : u ^ 2 = Real.sqrt (2 * (m : ℝ)) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = 2 * (m : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (2 * (m : ℝ))) ^ 2 := by rw [hu2]
      _ = 2 * (m : ℝ) := Real.sq_sqrt h2m_pos.le
  have hlog2m : Real.log (2 * (m : ℝ)) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlogm : Real.log (m : ℝ) ≤ 4 * u :=
    (Real.log_le_log hm_pos (by linarith)).trans hlog2m
  have hlog2m_nonneg : 0 ≤ Real.log (2 * (m : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hstep1 : (m : ℝ) / 3 <
      Real.log (m : ℝ) + (k : ℝ) * Real.log (2 * (m : ℝ)) +
        u ^ 2 * Real.log (2 * (m : ℝ)) := by
    have hmul1 : ((2 * m / 3 : ℕ) : ℝ) * Real.log 4 ≤ (2 * (m : ℝ) / 3) * Real.log 4 :=
      mul_le_mul_of_nonneg_right hdiv (by linarith)
    have hmul2 : (Nat.sqrt (2 * m) : ℝ) * Real.log (2 * (m : ℝ)) ≤
        u ^ 2 * Real.log (2 * (m : ℝ)) := by
      rw [hu2]
      exact mul_le_mul_of_nonneg_right hsqrt_le hlog2m_nonneg
    have hmul3 : (m : ℝ) / 3 ≤ (m : ℝ) / 3 * Real.log 4 := by nlinarith
    linarith
  have hstep2 : u ^ 4 < 24 * ((k : ℝ) + 1) * u + 24 * u ^ 3 := by
    have h1 : (k : ℝ) * Real.log (2 * (m : ℝ)) ≤ (k : ℝ) * (4 * u) :=
      mul_le_mul_of_nonneg_left hlog2m (Nat.cast_nonneg k)
    have h2 : u ^ 2 * Real.log (2 * (m : ℝ)) ≤ u ^ 2 * (4 * u) :=
      mul_le_mul_of_nonneg_left hlog2m (sq_nonneg u)
    linarith
  have hC_le_u : (C : ℝ) ≤ u := by
    by_contra hlt_u
    have hu_lt : u < (C : ℝ) := not_le.mp hlt_u
    have hpow_lt : u ^ 4 < (C : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hu_lt hu_pos.le (by decide)
    have hC4_le : (C : ℝ) ^ 4 ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  have hC_eq : (C : ℝ) = 25 + 24 * ((k : ℝ) + 1) := by
    dsimp only [C]
    push_cast
    ring
  have hu25 : 25 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hu_k : 24 * ((k : ℝ) + 1) ≤ u := by linarith
  have hu_k_sq : 24 * ((k : ℝ) + 1) ≤ u ^ 2 := by nlinarith
  have hcontra : 24 * ((k : ℝ) + 1) * u + 24 * u ^ 3 ≤ u ^ 4 := by
    have h1 : 24 * ((k : ℝ) + 1) * u ≤ u ^ 2 * u :=
      mul_le_mul_of_nonneg_right hu_k_sq hu_pos.le
    have h2 : 25 * u ^ 3 ≤ u * u ^ 3 :=
      mul_le_mul_of_nonneg_right hu25 (by positivity)
    linarith
  linarith

/-- The number of primes in the dyadic half-window `[n / 2 + 1, n]` tends to infinity as `n → ∞`,
proved unconditionally under standard Lean axioms without the Prime Number Theorem. -/
theorem tendsto_card_primesInIcc_half_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (primesInIcc (n / 2 + 1) n).card)
      Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr exists_card_primesInIcc_half_ge

/-! ### Sharp Four-Prime Threshold in `[n / 2 + 1, n]` -/

/-- Concavity inequality for bounding the central-binomial product when at most `3` primes lie in
`(x, 2 * x]` for `x ≥ 2048`. -/
private lemma real_four_primes_inequality {x : ℝ} (x_large : (2048 : ℝ) ≤ x) :
    x * (2 * x) ^ (3 : ℝ) * (2 * x) ^ Real.sqrt (2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x ↦
    Real.log x + 3 * Real.log (2 * x) + Real.sqrt (2 * x) * Real.log (2 * x) -
      Real.log 4 / 3 * x
  have hf' : ∀ x : ℝ, 0 < x →
      0 < x * (2 * x) ^ (3 : ℝ) * (2 * x) ^ Real.sqrt (2 * x) / 4 ^ (x / 3) := fun x h ↦
    _root_.div_pos (mul_pos (mul_pos h (Real.rpow_pos_of_pos (mul_pos two_pos h) _))
      (Real.rpow_pos_of_pos (mul_pos two_pos h) _))
      (Real.rpow_pos_of_pos four_pos _)
  have hf : ∀ x : ℝ, 0 < x →
      f x = Real.log (x * (2 * x) ^ (3 : ℝ) * (2 * x) ^ Real.sqrt (2 * x) / 4 ^ (x / 3)) := by
    intro x h5
    have h6 := mul_pos (zero_lt_two' ℝ) h5
    have h7 := Real.rpow_pos_of_pos h6 (3 : ℝ)
    have h8 := Real.rpow_pos_of_pos h6 (Real.sqrt (2 * x))
    rw [Real.log_div (mul_pos (mul_pos h5 h7) h8).ne' (Real.rpow_pos_of_pos four_pos _).ne',
      Real.log_mul (mul_pos h5 h7).ne' h8.ne', Real.log_mul h5.ne' h7.ne',
      Real.log_rpow h6, Real.log_rpow h6, Real.log_rpow zero_lt_four,
      ← mul_div_right_comm, ← mul_div, mul_comm x]
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  rw [← div_le_one (Real.rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div,
    ← Real.rpow_sub four_pos, ← mul_div 2 x, mul_div_left_comm, ← mul_one_sub,
    (by norm_num1 : (1 : ℝ) - 2 / 3 = 1 / 3),
    mul_one_div, ← Real.log_nonpos_iff (hf' x h5).le, ← hf x h5]
  have hconc : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) f := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · apply ConcaveOn.add
        · exact strictConcaveOn_log_Ioi.concaveOn.subset
            (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)
        · have hlog2 : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ ↦ Real.log (2 * x)) := by
            have hcomp := strictConcaveOn_log_Ioi.concaveOn.comp_linearMap
              ((2 : ℝ) • LinearMap.id)
            exact hcomp.subset (fun t ht ↦ by
              simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
                LinearMap.id_coe, id_eq, smul_eq_mul] at ht ⊢
              linarith) (convex_Ioi 0.5)
          exact hlog2.smul (by norm_num1 : (0 : ℝ) ≤ 3)
      · convert! (strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
          ((2 : ℝ) • LinearMap.id)) using 1
        ext t
        simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul]
        rw [← mul_lt_mul_iff_right₀ two_pos]
        norm_num1
        rfl
    · apply ConvexOn.smul
      · exact div_nonneg (Real.log_nonneg (by norm_num1)) (by norm_num1)
      · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  suffices ∃ x1 x2 : ℝ, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (hconc.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 2048, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · have hsq : Real.sqrt (2 * 18 : ℝ) = 6 :=
      (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), Real.log_nonneg_iff (by positivity), hsq, one_le_div (by norm_num1)]
    norm_num1
  · have hsq : Real.sqrt (2 * 2048 : ℝ) = 64 :=
      (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), Real.log_nonpos_iff (hf' _ (by norm_num1)).le, hsq,
      div_le_one (by positivity)]
    have h4096 : (2 * 2048 : ℝ) = 2 ^ (12 : ℝ) := by norm_num1
    have h2048 : (2048 : ℝ) = 2 ^ (11 : ℝ) := by norm_num1
    have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num1
    rw [h4096, h2048, h4, ← Real.rpow_mul (by norm_num1), ← Real.rpow_mul (by norm_num1),
      ← Real.rpow_mul (by norm_num1), ← Real.rpow_add (by norm_num1),
      ← Real.rpow_add (by norm_num1)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num1)
    norm_num1

private lemma nat_four_primes_inequality {m : ℕ} (m_large : 2048 ≤ m) :
    m * (2 * m) ^ 3 * (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) ≤ 4 ^ m := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine _root_.trans ?_ (real_four_primes_inequality (mod_cast m_large))
  gcongr
  · have : 0 < 2 * m := by omega
    exact mod_cast this
  · exact mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num1
  · exact Nat.cast_div_le.trans (by norm_cast)

private lemma four_le_card_primesInIcc_of_primes {a b p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (ha : a ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄) (hb : p₄ ≤ b) :
    4 ≤ (primesInIcc a b).card := by
  have hsub : ({p₁, p₂, p₃, p₄} : Finset ℕ) ⊆ primesInIcc a b := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact mem_primesInIcc.mpr ⟨by omega, by omega, by assumption⟩
  have hcard : ({p₁, p₂, p₃, p₄} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

/-- For every `m ≥ 15`, the closed interval `[m + 1, 2 * m]` contains at least `4` primes. -/
private lemma four_le_card_primesInIcc_succ_two_mul {m : ℕ} (hm : 15 ≤ m) :
    4 ≤ (primesInIcc (m + 1) (2 * m)).card := by
  by_cases h2048 : 2048 ≤ m
  · by_contra hlt
    have hcard : (primesInIcc (m + 1) (2 * m)).card ≤ 3 := by omega
    have h1 := four_pow_lt_mul_bound_primesInIcc (by omega : 4 ≤ m)
    have h2 :
        m * (2 * m) ^ (primesInIcc (m + 1) (2 * m)).card * (2 * m) ^ Nat.sqrt (2 * m) *
            4 ^ (2 * m / 3) ≤
          m * (2 * m) ^ 3 * (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) := by
      gcongr
    have h3 := nat_four_primes_inequality h2048
    omega
  · by_cases h1 : 1041 ≤ m
    · exact four_le_card_primesInIcc_of_primes (p₁ := 2053) (p₂ := 2063) (p₃ := 2069) (p₄ := 2081)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by omega) (by decide) (by decide) (by decide) (by omega)
    · by_cases h2 : 532 ≤ m
      · exact four_le_card_primesInIcc_of_primes (p₁ := 1049) (p₂ := 1051) (p₃ := 1061) (p₄ := 1063)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by omega) (by decide) (by decide) (by decide) (by omega)
      · by_cases h3 : 282 ≤ m
        · exact four_le_card_primesInIcc_of_primes (p₁ := 541) (p₂ := 547) (p₃ := 557) (p₄ := 563)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by omega) (by decide) (by decide) (by decide) (by omega)
        · by_cases h4 : 156 ≤ m
          · exact four_le_card_primesInIcc_of_primes (p₁ := 283) (p₂ := 293) (p₃ := 307) (p₄ := 311)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by omega) (by decide) (by decide) (by decide) (by omega)
          · by_cases h5 : 87 ≤ m
            · exact four_le_card_primesInIcc_of_primes
                (p₁ := 157) (p₂ := 163) (p₃ := 167) (p₄ := 173)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by omega) (by decide) (by decide) (by decide) (by omega)
            · by_cases h6 : 52 ≤ m
              · exact four_le_card_primesInIcc_of_primes
                  (p₁ := 89) (p₂ := 97) (p₃ := 101) (p₄ := 103)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by omega) (by decide) (by decide) (by decide) (by omega)
              · by_cases h7 : 34 ≤ m
                · exact four_le_card_primesInIcc_of_primes
                    (p₁ := 53) (p₂ := 59) (p₃ := 61) (p₄ := 67)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by omega) (by decide) (by decide) (by decide) (by omega)
                · by_cases h8 : 24 ≤ m
                  · exact four_le_card_primesInIcc_of_primes
                      (p₁ := 37) (p₂ := 41) (p₃ := 43) (p₄ := 47)
                      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by omega) (by decide) (by decide) (by decide) (by omega)
                  · by_cases h9 : 21 ≤ m
                    · exact four_le_card_primesInIcc_of_primes
                        (p₁ := 29) (p₂ := 31) (p₃ := 37) (p₄ := 41)
                        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                        (by omega) (by decide) (by decide) (by decide) (by omega)
                    · by_cases h10 : 19 ≤ m
                      · exact four_le_card_primesInIcc_of_primes
                          (p₁ := 23) (p₂ := 29) (p₃ := 31) (p₄ := 37)
                          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                          (by omega) (by decide) (by decide) (by decide) (by omega)
                      · by_cases h11 : 16 ≤ m
                        · exact four_le_card_primesInIcc_of_primes
                            (p₁ := 19) (p₂ := 23) (p₃ := 29) (p₄ := 31)
                            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                            (by omega) (by decide) (by decide) (by decide) (by omega)
                        · exact four_le_card_primesInIcc_of_primes
                            (p₁ := 17) (p₂ := 19) (p₃ := 23) (p₄ := 29)
                            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                            (by omega) (by decide) (by decide) (by decide) (by omega)

/-- Sharp boundary witness: the primes in `[15, 28]` are `{17, 19, 23}`. -/
theorem primesInIcc_fifteen_twentyeight : primesInIcc 15 28 = {17, 19, 23} := by
  decide

/-- Sharp boundary cardinality: `[15, 28]` contains exactly `3` primes, showing that the threshold
`29 ≤ n` in `Nat.four_le_card_primesInIcc_half_of_ge_twentynine` is sharp. -/
theorem card_primesInIcc_fifteen_twentyeight : (primesInIcc 15 28).card = 3 := by
  rw [primesInIcc_fifteen_twentyeight]
  decide

/-- Sharp boundary witness: the primes in `[15, 29]` are `{17, 19, 23, 29}`. -/
theorem primesInIcc_fifteen_twentynine : primesInIcc 15 29 = {17, 19, 23, 29} := by
  decide

/-- Sharp boundary cardinality: `[15, 29]` contains exactly `4` primes. -/
theorem card_primesInIcc_fifteen_twentynine : (primesInIcc 15 29).card = 4 := by
  rw [primesInIcc_fifteen_twentynine]
  decide

/-- Concrete prime half-window witness: the primes in `[9, 17]` are `{11, 13, 17}`. -/
theorem primesInIcc_nine_seventeen : primesInIcc 9 17 = {11, 13, 17} := by
  decide

/-- Concrete prime half-window cardinality: `[9, 17]` contains exactly `3` primes. -/
theorem card_primesInIcc_nine_seventeen : (primesInIcc 9 17).card = 3 := by
  rw [primesInIcc_nine_seventeen]
  decide

/-- For every `n ≥ 29`, the dyadic half-window `[n / 2 + 1, n]` contains at least `4` primes.
The threshold `29` is sharp since `[28 / 2 + 1, 28] = [15, 28]` contains only `{17, 19, 23}`. -/
theorem four_le_card_primesInIcc_half_of_ge_twentynine {n : ℕ} (hn : 29 ≤ n) :
    4 ≤ (primesInIcc (n / 2 + 1) n).card := by
  by_cases h29 : n = 29
  · subst h29
    simpa only [show 29 / 2 + 1 = 15 from rfl, card_primesInIcc_fifteen_twentynine] using le_rfl
  · have hm : 15 ≤ n / 2 := by omega
    have hsub : primesInIcc (n / 2 + 1) (2 * (n / 2)) ⊆ primesInIcc (n / 2 + 1) n :=
      primesInIcc_subset_primesInIcc le_rfl (by omega)
    exact (four_le_card_primesInIcc_succ_two_mul hm).trans (Finset.card_le_card hsub)

end Nat
