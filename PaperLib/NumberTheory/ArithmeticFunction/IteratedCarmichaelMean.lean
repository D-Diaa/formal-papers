module

public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh

import PaperLib.NumberTheory.ArithmeticFunction.CarmichaelNormalOrder
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import PaperLib.NumberTheory.Sieve.TwoStepPrime
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Mean and Variance of the Two-Step Prime-Chain Model

Strongly additive two-step prime-chain model $\widetilde{H}_{Q, P_{\mathrm{mid}}, N}(n) =
\sum_{r \le N,\, r \mid n} u_{Q, P_{\mathrm{mid}}}(r)$: elementary prime-reciprocal and
divisor-totient helpers, the general Turán--Kubilius second-moment bounds for the logarithmic and
prime weights over arbitrary finite prime sets $Q$ and $P_{\mathrm{mid}}$, and the unconditional
specialization and mean asymptotic at the iterated-logarithmic cutoffs $(\log \log N)^2$,
$\exp((\log \log N)^2)$, and $N^{1 / \log \log N}$ via the two-step Selberg sieve,
Brun--Titchmarsh, prime-modulus Bombieri--Vinogradov, and Siegel--Walfisz progression reciprocals.
All declarations are proved under standard Lean axioms.

## Main declarations

- `PaperLib.ArithmeticFunction.sum_inv_primesCongrOne_prime_pow_le`,
  `PaperLib.ArithmeticFunction.sum_prime_gt_log_div_sq_le`,
  `PaperLib.ArithmeticFunction.sum_primesLE_log_div_sq_le`,
  `PaperLib.ArithmeticFunction.sum_primesLE_log_div_totient_le`.
- `PaperLib.ArithmeticFunction.primesIoc`,
  `PaperLib.ArithmeticFunction.twoStepPrimeChainLogWeight`,
  `PaperLib.ArithmeticFunction.twoStepPrimeChainPrimeWeight`,
  `PaperLib.ArithmeticFunction.twoStepPrimeChainSum`,
  `PaperLib.ArithmeticFunction.twoStepPrimeChainMean`.
- `PaperLib.ArithmeticFunction.twoStepPrimeChainMean_eq_sum`,
  `PaperLib.ArithmeticFunction.sum_primesLE_twoStepPrimeChainLogWeight_sq_div_le`,
  `PaperLib.ArithmeticFunction.sum_primesLE_twoStepPrimeChainPrimeWeight_sq_div_le`.
- `PaperLib.ArithmeticFunction.sum_primesLE_twoStepPrimeChainPrimeWeight_logLogSq_sq_div_le`,
  `PaperLib.ArithmeticFunction.exists_abs_twoStepPrimeChainMean_sub_le`.

## References

- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  Grad. Stud. Math. **163**, Amer. Math. Soc., 2015, `doi:10.1090/gsm/163`.
- J. Friedlander and H. Iwaniec, *Opera de Cribro*, Colloq. Publ. **57**, Amer. Math. Soc., 2010,
  `doi:10.1090/coll/057`.
- G. Martin and C. Pomerance, *The iterated Carmichael $\lambda$-function and the number of cycles
  of the power generator*, *Acta Arith.* **118** (2005), no. 4, 305–335,
  `doi:10.4064/aa118-4-1`.
-/

public section
open Finset
namespace PaperLib.ArithmeticFunction
open _root_.ArithmeticFunction

/-! ### Part 1: Elementary analytic, prime-reciprocal, and totient-square helpers -/
private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_two_le_one]
private lemma half_prime_pow_le_totient {q α : ℕ} (hq : q.Prime) (hα : 1 ≤ α) :
    ((q ^ α : ℕ) : ℝ) / 2 ≤ ((q ^ α).totient : ℝ) := by
  rw [Nat.totient_prime_pow hq hα]; have hq2 := hq.two_le
  have hnat : q ^ α ≤ 2 * (q ^ (α - 1) * (q - 1)) := by
    rw [show q ^ α = q ^ (α - 1) * q by rw [← pow_succ, Nat.sub_add_cancel hα]]
    exact (Nat.mul_le_mul_left _ (by omega : q ≤ 2 * (q - 1))).trans_eq (by ring)
  have hc : ((q ^ α : ℕ) : ℝ) ≤ ((2 * (q ^ (α - 1) * (q - 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_ofNat] at hc; linarith
private lemma div_totient_le_two_mul_div {q : ℕ} {a : ℝ} (hq : q.Prime) (ha : 0 ≤ a) :
    a / (q.totient : ℝ) ≤ 2 * a / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have htot : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
    simpa [pow_one] using half_prime_pow_le_totient hq le_rfl
  exact (div_le_div_of_nonneg_left ha (half_pos hq0) htot).trans_eq (by field_simp [hq0.ne'])
/-- Brun--Titchmarsh reciprocal upper bound for primes `p ≤ N` congruent to `1` modulo a prime
power `q ^ α` (`α ≥ 1`), for `N > exp (exp 1)`. -/
theorem sum_inv_primesCongrOne_prime_pow_le {N q α : ℕ} (hq : q.Prime) (hα : 1 ≤ α)
    (hN : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ), (1 / (p : ℝ)) ≤
      218 * Real.log (Real.log (N : ℝ)) / ((q ^ α : ℕ) : ℝ) := by
  have hy := Real.one_lt_log_log_of_exp_exp_lt hN
  have hpow : (0 : ℝ) < ((q ^ α : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos α)
  calc _ ≤ 109 * (Real.log (Real.log (N : ℝ)) / (((q ^ α : ℕ) : ℝ) / 2)) :=
        (Nat.sum_inv_primesCongrOne_le (Nat.one_le_pow α q hq.pos) hN).trans
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) (half_pos hpow)
            (half_prime_pow_le_totient hq hα)) (by norm_num))
    _ = 218 * Real.log (Real.log (N : ℝ)) / ((q ^ α : ℕ) : ℝ) := by field_simp [hpow.ne']; ring
private lemma sum_inv_primesCongrOne_prime_le {N q : ℕ} (hq : q.Prime)
    (hN : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ p ∈ Nat.primesCongrOne q (N : ℝ), (1 / (p : ℝ)) ≤
      218 * Real.log (Real.log (N : ℝ)) / (q : ℝ) := by
  simpa [pow_one] using sum_inv_primesCongrOne_prime_pow_le hq le_rfl hN
/-- Tail upper bound `∑_{⌊z⌋₊ < q ≤ N} (log q) / q ^ 2 ≤ 8 / z` over primes for `0 < z`. -/
theorem sum_prime_gt_log_div_sq_le (N : ℕ) {z : ℝ} (hz : 0 < z) :
    ∑ q ∈ (Nat.primesLE N).filter (⌊z⌋₊ < ·), Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤ 8 / z := by
  let S := (Nat.primesLE N).filter (⌊z⌋₊ < ·)
  have heq : ∑ q ∈ S, Real.log (q : ℝ) / (q : ℝ) ^ 2 =
      ∑ q ∈ S, if q.Prime ∧ z < (q : ℝ) then Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0 :=
    sum_congr rfl fun q hq ↦ by
      rcases mem_filter.mp hq with ⟨hqP, hgt⟩
      have hzq : z < (q : ℝ) :=
        (Nat.lt_floor_add_one z).trans_le (by exact_mod_cast Nat.succ_le_of_lt hgt)
      simp [(Nat.mem_primesLE.mp hqP).2, hzq]
  calc _ ≤ 4 * Real.log 4 / z := (heq ▸ (summable_prime_gt_log_div_sq z).sum_le_tsum S
          fun _ _ ↦ by split_ifs <;> positivity).trans (tsum_prime_gt_log_div_sq_le hz)
    _ ≤ 8 / z := div_le_div_of_nonneg_right (by linarith [log_four_le_two]) hz.le
/-- Uniform upper bound `∑_{q ≤ M} (log q) / q ^ 2 ≤ 8` over primes `q ≤ M`. -/
theorem sum_primesLE_log_div_sq_le (M : ℕ) :
    ∑ q ∈ Nat.primesLE M, Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤ 8 := by
  have hsub : Nat.primesLE M = (Nat.primesLE M).filter (⌊(1 : ℝ)⌋₊ < ·) := by
    ext q; simp only [mem_filter, Nat.mem_primesLE, Nat.floor_one]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h2.one_lt⟩, fun ⟨h, _⟩ ↦ h⟩
  rw [hsub]; simpa using sum_prime_gt_log_div_sq_le M one_pos
/-- Mertens-type upper bound `∑_{q ≤ ⌊x⌋₊} (log q) / φ(q) ≤ 2 * (log x + 7)` for `1 ≤ x`. -/
theorem sum_primesLE_log_div_totient_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ q ∈ Nat.primesLE ⌊x⌋₊, Real.log (q : ℝ) / (q.totient : ℝ) ≤ 2 * (Real.log x + 7) := by
  have hm := (abs_le.mp (abs_sum_primesLE_log_div_sub_log_le_of_one_le hx)).2
  calc _ ≤ 2 * ∑ q ∈ Nat.primesLE ⌊x⌋₊, Real.log (q : ℝ) / (q : ℝ) := by
        rw [mul_sum]; refine sum_le_sum fun q hq ↦ ?_
        exact (div_totient_le_two_mul_div (Nat.mem_primesLE.mp hq).2
          (Real.log_natCast_nonneg q)).trans_eq (by ring)
    _ ≤ 2 * (Real.log x + 7) := mul_le_mul_of_nonneg_left (by linarith) zero_le_two
private lemma inv_totient_sub_inv_le {p : ℕ} (hp : p.Prime) :
    0 ≤ 1 / (p.totient : ℝ) - 1 / (p : ℝ) ∧
      1 / (p.totient : ℝ) - 1 / (p : ℝ) ≤ 2 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one,
    show 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) by
      field_simp [hpp.ne', (by linarith : (p : ℝ) - 1 ≠ 0)]; ring]
  exact ⟨div_nonneg zero_le_one (mul_nonneg hpp.le (by linarith)), by
    rw [div_le_div_iff₀ (mul_pos hpp (by linarith)) (pow_pos hpp 2)]; nlinarith⟩
private lemma sum_Icc_div_totient_sq_div_mul_log_le {N : ℕ}
    (hN : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ k ∈ Icc 2 N, ((k : ℝ) / (k.totient : ℝ)) ^ 2 / ((k : ℝ) * Real.log (k : ℝ)) ≤
      24 * Real.exp 12 * Real.log (Real.log (N : ℝ)) := by
  classical
  have hy1 := Real.one_lt_log_log_of_exp_exp_lt hN
  have hN3 : 3 ≤ N := by exact_mod_cast (lt_of_le_of_lt (by
    linarith [Real.add_one_le_exp (1 : ℝ), Real.add_one_le_exp (Real.exp 1)] :
    (3 : ℝ) ≤ Real.exp (Real.exp 1)) hN).le
  have hmlog : ∑ m ∈ Icc 2 N, (1 / ((m : ℝ) * Real.log (m : ℝ))) ≤
      Real.log (Real.log (N : ℝ)) + 2 := by
    have h2 : (1 : ℝ) / (((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ)) ≤ 1 := by
      push_cast; exact (div_le_one (by linarith [Real.half_le_log_two])).mpr
        (by linarith [Real.half_le_log_two])
    have hstep : ∀ i ∈ range (N - 2), 1 / (((3 + i : ℕ) : ℝ) * Real.log ((3 + i : ℕ) : ℝ)) ≤
        Real.log (Real.log ((i + 3 : ℕ) : ℝ)) - Real.log (Real.log ((i + 2 : ℕ) : ℝ)) :=
      fun i _ ↦ by
        rw [show 3 + i = i + 3 by omega]
        set a : ℝ := ((i + 2 : ℕ) : ℝ); set b : ℝ := ((i + 3 : ℕ) : ℝ)
        have ha2 : (2 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast (by omega : 2 ≤ i + 2)
        have hb : b = a + 1 := by dsimp [a, b]; push_cast; ring
        have hlb : 0 < Real.log b := Real.log_pos (by linarith)
        have hla : 0 < Real.log a := Real.log_pos (by linarith)
        have h1 : 1 / b ≤ Real.log b - Real.log a := by
          have := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith) (by linarith) : 0 < b / a)
          rwa [inv_div, Real.log_div (by linarith) (by linarith),
            show 1 - a / b = 1 / b by rw [hb]; field_simp [(by linarith : a + 1 ≠ 0)]; ring] at this
        have h2' : 1 / (b * Real.log b) ≤ 1 - Real.log a / Real.log b := by
          have := div_le_div_of_nonneg_right h1 hlb.le
          rwa [div_div, sub_div, div_self hlb.ne'] at this
        have h3 := Real.one_sub_inv_le_log_of_pos (div_pos hlb hla)
        rw [inv_div, Real.log_div hlb.ne' hla.ne'] at h3; linarith
    have hsum3 : ∑ m ∈ Icc 3 N, (1 / ((m : ℝ) * Real.log (m : ℝ))) ≤
        Real.log (Real.log (N : ℝ)) + 1 := by
      have htel := Finset.sum_range_sub (fun i ↦ Real.log (Real.log ((i + 2 : ℕ) : ℝ))) (N - 2)
      simp only [zero_add, Nat.sub_add_cancel (by omega : 2 ≤ N)] at htel
      have hll2 : -1 ≤ Real.log (Real.log 2) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) <| by
          rw [Real.exp_neg]
          exact ((inv_anti₀ zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
            (by norm_num)).trans Real.half_le_log_two
      rw [← Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        show Order.succ N - 3 = N - 2 by rw [Order.succ_eq_add_one]; omega]
      linarith [(sum_le_sum hstep).trans_eq (by simpa only [Nat.cast_ofNat] using htel)]
    rw [show Icc 2 N = insert 2 (Icc 3 N) by ext m; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp)]; linarith
  let P := Nat.primesLE N
  have hpt : ∀ k ∈ Icc 2 N, ((k : ℝ) / (k.totient : ℝ)) ^ 2 ≤
      ∑ S ∈ P.powerset, if (∏ p ∈ S, p) ∣ k then ∏ p ∈ S, (6 / (p : ℝ)) else 0 := fun k hk ↦ by
    rcases mem_Icc.mp hk with ⟨hk2, hkN⟩
    rw [Nat.div_totient_eq_prod_primeFactors (by omega), ← prod_pow]
    have hle : ∏ p ∈ k.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤
        ∏ p ∈ k.primeFactors, (1 + 6 / (p : ℝ)) := by
      gcongr with p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hpp : (0 : ℝ) < p := by linarith
      rw [div_pow, show 1 + 6 / (p : ℝ) = ((p : ℝ) + 6) / (p : ℝ) by field_simp [hpp.ne'],
        div_le_div_iff₀ (pow_pos (by linarith) 2) hpp]; nlinarith [sq_nonneg ((p : ℝ) - 2)]
    have hpf_sub : k.primeFactors ⊆ P := fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hkN,
        Nat.prime_of_mem_primeFactors hp⟩
    refine (hle.trans_eq (Finset.prod_one_add _)).trans ((sum_le_sum fun S hS ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hpf_sub) fun _ _ _ ↦ by
        split_ifs <;> positivity))
    simp [show (∏ p ∈ S, p) ∣ k by simpa using
      (prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hS)).trans (Nat.prod_primeFactors_dvd k)]
  have hd_sum : ∀ d : ℕ, 1 ≤ d →
      ∑ k ∈ (Icc 2 N).filter (d ∣ ·), (1 / ((k : ℝ) * Real.log (k : ℝ))) ≤
        (5 * Real.log (Real.log (N : ℝ))) / (d : ℝ) := fun d hd ↦ by
    have hdp : (0 : ℝ) < d := by exact_mod_cast hd
    have hsub : (Icc 2 N).filter (d ∣ ·) ⊆ (Icc 1 N).image (d * ·) := fun k hk ↦ by
      rcases mem_filter.mp hk with ⟨hkI, ⟨m, rfl⟩⟩; rcases mem_Icc.mp hkI with ⟨h2, hN⟩
      exact mem_image.mpr
        ⟨m, mem_Icc.mpr ⟨by nlinarith, (Nat.le_mul_of_pos_left m hd).trans hN⟩, rfl⟩
    have h1 : 1 / (((d * 1 : ℕ) : ℝ) * Real.log ((d * 1 : ℕ) : ℝ)) ≤ 2 / (d : ℝ) := by
      rw [mul_one]; by_cases hd1 : d = 1
      · simp [hd1]
      · have hlogd : 1 / 2 ≤ Real.log (d : ℝ) := Real.half_le_log_two.trans
          (Real.log_le_log two_pos (by exact_mod_cast (by omega : 2 ≤ d)))
        rw [div_le_div_iff₀ (by positivity) hdp]; nlinarith
    have hge2 : ∀ m ∈ Icc 2 N, 1 / (((d * m : ℕ) : ℝ) * Real.log ((d * m : ℕ) : ℝ)) ≤
        (1 / (d : ℝ)) * (1 / ((m : ℝ) * Real.log (m : ℝ))) := fun m hm ↦ by
      have hm2 : 2 ≤ m := (mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      rw [one_div_mul_one_div, Nat.cast_mul, mul_assoc]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos
          (le_mul_of_one_le_left hm_pos.le (by exact_mod_cast hd))) hm_pos.le) hdp.le)
    calc _ ≤ (1 / (d : ℝ)) * (2 + ∑ m ∈ Icc 2 N, (1 / ((m : ℝ) * Real.log (m : ℝ)))) := by
          rw [mul_add, mul_sum, show (1 / (d : ℝ)) * 2 = 2 / (d : ℝ) by ring]
          refine ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
            (sum_image fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h)).trans ?_
          rw [show Icc 1 N = insert 1 (Icc 2 N) by ext m; simp only [mem_Icc, mem_insert]; omega,
            sum_insert (by simp)]
          exact _root_.add_le_add h1 (sum_le_sum hge2)
      _ ≤ (1 / (d : ℝ)) * (5 * Real.log (Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hprod_exp : ∑ S ∈ P.powerset, ∏ p ∈ S, (6 / (p : ℝ) ^ 2) ≤ Real.exp 12 := by
    rw [← prod_one_add]
    have hpe : ∏ p ∈ P, (1 + 6 / (p : ℝ) ^ 2) ≤ ∏ p ∈ P, Real.exp (6 / (p : ℝ) ^ 2) := by
      gcongr with p _; linarith [Real.add_one_le_exp (6 / (p : ℝ) ^ 2)]
    refine (hpe.trans_eq (Real.exp_sum P _).symm).trans (Real.exp_le_exp.mpr ?_)
    have hsub_Icc : P ⊆ Icc 1 N := fun p hp ↦
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩
    simp_rw [div_eq_mul_one_div (6 : ℝ), ← mul_sum]
    linarith [(sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity).trans
      (Nat.sum_inv_sq_Icc_le_two N)]
  calc _ ≤ ∑ k ∈ Icc 2 N, ∑ S ∈ P.powerset, (if (∏ p ∈ S, p) ∣ k then ∏ p ∈ S, (6 / (p : ℝ)) else 0)
          * (1 / ((k : ℝ) * Real.log (k : ℝ))) := sum_le_sum fun k hk ↦ by
        rw [← sum_mul, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right (hpt k hk) (by positivity)
    _ = ∑ S ∈ P.powerset, (∏ p ∈ S, (6 / (p : ℝ))) *
          ∑ k ∈ (Icc 2 N).filter ((∏ p ∈ S, p) ∣ ·), (1 / ((k : ℝ) * Real.log (k : ℝ))) := by
        rw [sum_comm]; refine sum_congr rfl fun S _ ↦ ?_
        simp_rw [ite_mul, zero_mul]; rw [← sum_filter, mul_sum]
    _ ≤ (5 * Real.log (Real.log (N : ℝ))) * ∑ S ∈ P.powerset, ∏ p ∈ S, (6 / (p : ℝ) ^ 2) := by
        refine (sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (hd_sum _
          (Finset.prod_pos fun p hp ↦ (Nat.mem_primesLE.mp (mem_powerset.mp hS hp)).2.pos))
          (prod_nonneg fun _ _ ↦ by positivity)).trans_eq ?_
        rw [mul_sum]; refine sum_congr rfl fun S _ ↦ ?_
        rw [Nat.cast_prod, mul_div_assoc', mul_comm _ (5 * _), mul_div_assoc]; congr 1
        rw [← prod_div_distrib]; exact prod_congr rfl fun _ _ ↦ by ring
    _ ≤ 24 * Real.exp 12 * Real.log (Real.log (N : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hprod_exp
          (show 0 ≤ 5 * Real.log (Real.log (N : ℝ)) by positivity), Real.exp_pos 12]
private lemma primesLE_filter_dvd_sub_one_eq (N d : ℕ) :
    (Nat.primesLE N).filter (fun p ↦ d ∣ p - 1) = Nat.primesCongrOne d (N : ℝ) := by
  ext p; rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesCongrOne_iff_le_floor, Nat.floor_natCast]
  exact ⟨fun ⟨⟨hle, hpr⟩, hd⟩ ↦ ⟨hpr, hle,
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hd⟩).modEq⟩,
    fun ⟨hpr, hle, hm⟩ ↦ ⟨⟨hle, hpr⟩, (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
      (Nat.isPrimeCongrOne_iff.mpr ⟨hpr, hm⟩)).2⟩⟩
private lemma sum_primesLE_sum_dvd_sub_one_sq_div_le {N : ℕ}
    (hN : Real.exp (Real.exp 1) < (N : ℝ)) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (w : ℕ → ℝ) (hw : ∀ q ∈ S, 0 ≤ w q) :
    ∑ p ∈ Nat.primesLE N, (∑ q ∈ S, if q ∣ p - 1 then w q else 0) ^ 2 / (p : ℝ) ≤
      436 * Real.log (Real.log (N : ℝ)) * (∑ q ∈ S, w q / (q : ℝ)) ^ 2 +
      218 * Real.log (Real.log (N : ℝ)) * ∑ q ∈ S, (w q) ^ 2 / (q : ℝ) := by
  set y := Real.log (Real.log (N : ℝ)); have hy1 := Real.one_lt_log_log_of_exp_exp_lt hN
  have hexp : ∑ p ∈ Nat.primesLE N, (∑ q ∈ S, if q ∣ p - 1 then w q else 0) ^ 2 / (p : ℝ) =
      ∑ q₁ ∈ S, ∑ q₂ ∈ S, w q₁ * w q₂ *
        ∑ p ∈ Nat.primesCongrOne (Nat.lcm q₁ q₂) (N : ℝ), (1 / (p : ℝ)) := by
    simp_rw [sq, sum_mul_sum, sum_div]; rw [sum_comm]
    refine sum_congr rfl fun q₁ _ ↦ ?_; rw [sum_comm]; refine sum_congr rfl fun q₂ _ ↦ ?_
    rw [mul_sum, ← primesLE_filter_dvd_sub_one_eq, sum_filter]; refine sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : q₁ ∣ p - 1 <;> by_cases h2 : q₂ ∣ p - 1 <;>
      simp [h1, h2, Nat.lcm_dvd_iff, one_div]; ring
  have hpt : ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      w q₁ * w q₂ * ∑ p ∈ Nat.primesCongrOne (Nat.lcm q₁ q₂) (N : ℝ), (1 / (p : ℝ)) ≤
      436 * y * (w q₁ / (q₁ : ℝ)) * (w q₂ / (q₂ : ℝ)) +
        if q₁ = q₂ then 218 * y * ((w q₁) ^ 2 / (q₁ : ℝ)) else 0 := fun q₁ hq₁ q₂ hq₂ ↦ by
    have hp₁ := hS q₁ hq₁; have hp₂ := hS q₂ hq₂; have hw₁ := hw q₁ hq₁; have hw₂ := hw q₂ hq₂
    by_cases heq : q₁ = q₂
    · subst heq; simp only [↓reduceIte, Nat.lcm_self]
      have hle := sum_inv_primesCongrOne_prime_le hp₁ hN
      have hnn : 0 ≤ 436 * y * (w q₁ / (q₁ : ℝ)) * (w q₁ / (q₁ : ℝ)) := by positivity
      linarith [mul_le_mul_of_nonneg_left hle (mul_nonneg hw₁ hw₁),
        show w q₁ * w q₁ * (218 * y / (q₁ : ℝ)) = 218 * y * ((w q₁) ^ 2 / (q₁ : ℝ)) by ring]
    · simp only [heq, ↓reduceIte, add_zero]
      have hcop := (Nat.coprime_primes hp₁ hp₂).mpr heq
      have hbt := Nat.sum_inv_primesCongrOne_le
        (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hp₁.ne_zero hp₂.ne_zero)) hN
      rw [hcop.lcm_eq_mul, Nat.totient_mul hcop, Nat.cast_mul] at hbt
      have hq₁_pos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr hp₁.pos
      have hq₂_pos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr hp₂.pos
      have htot_mul : ((q₁ : ℝ) * (q₂ : ℝ)) / 4 ≤ (q₁.totient : ℝ) * (q₂.totient : ℝ) := by
        have ht1 := half_prime_pow_le_totient hp₁ le_rfl
        have ht2 := half_prime_pow_le_totient hp₂ le_rfl
        simp only [pow_one] at ht1 ht2
        linarith [mul_le_mul ht1 ht2 (by positivity) (by positivity)]
      have hle : ∑ p ∈ Nat.primesCongrOne (q₁ * q₂) (N : ℝ), (1 / (p : ℝ)) ≤
          436 * y / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        hbt.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith)
          (by positivity) htot_mul) (by norm_num)).trans_eq
          (by field_simp [hq₁_pos.ne', hq₂_pos.ne']; ring))
      rw [hcop.lcm_eq_mul]
      exact (mul_le_mul_of_nonneg_left hle (mul_nonneg hw₁ hw₂)).trans_eq (by ring)
  rw [hexp]; refine (sum_le_sum fun q₁ hq₁ ↦ sum_le_sum fun q₂ hq₂ ↦ hpt q₁ hq₁ q₂ hq₂).trans_eq ?_
  simp_rw [sum_add_distrib, sum_ite_eq, sq, sum_mul_sum, mul_sum]; congr 1
  · exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  · exact sum_congr rfl fun q hq ↦ by simp [hq, mul_assoc]
/-! ### Part 2: Parameterized two-step prime-chain model and Turán--Kubilius variance bounds -/
/-- The finite set of primes `p` in the half-open interval `(a, b]`. -/
@[expose] noncomputable def primesIoc (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ ↦ a < (p : ℝ))
/-- Membership characterization for `primesIoc a b`. -/
theorem mem_primesIoc_iff {a b : ℝ} {p : ℕ} :
    p ∈ primesIoc a b ↔ p.Prime ∧ a < (p : ℝ) ∧ p ≤ ⌊b⌋₊ := by
  simp only [primesIoc, mem_filter, Nat.mem_primesLE]; tauto
/-- Every element of `primesIoc a b` is prime. -/
theorem mem_primesIoc_prime {a b : ℝ} {p : ℕ} (hp : p ∈ primesIoc a b) : p.Prime :=
  (mem_primesIoc_iff.mp hp).1
/-- If `b ≤ N`, then `primesIoc a b ⊆ Nat.primesLE N`. -/
theorem primesIoc_subset_primesLE {a b : ℝ} {N : ℕ} (hb : b ≤ (N : ℝ)) :
    primesIoc a b ⊆ Nat.primesLE N := fun _ hp ↦
  Nat.mem_primesLE.mpr
    ⟨(mem_primesIoc_iff.mp hp).2.2.trans (Nat.floor_le_of_le hb), mem_primesIoc_prime hp⟩
/-- If `b ≤ a`, then `primesIoc a b` is empty. -/
@[simp] theorem primesIoc_of_le {a b : ℝ} (hab : b ≤ a) : primesIoc a b = ∅ := by
  ext p; simp only [mem_primesIoc_iff, notMem_empty, iff_false, not_and]
  intro hp hlt hle
  have hb0 : 0 ≤ b := by
    by_contra hb; rw [Nat.floor_of_nonpos (not_le.mp hb).le] at hle
    exact absurd (hp.two_le.trans hle) (by decide)
  exact absurd (hlt.trans_le ((by exact_mod_cast hle : (p : ℝ) ≤ ⌊b⌋₊).trans
    ((Nat.floor_le hb0).trans hab))) (lt_irrefl _)
/-- The inner logarithmic weight `∑_{q ∈ Q, q ∣ p - 1} log q` attached to a prime set `Q`. -/
@[expose] noncomputable def twoStepPrimeChainLogWeight (Q : Finset ℕ) (p : ℕ) : ℝ :=
  ∑ q ∈ Q, if q ∣ p - 1 then Real.log (q : ℝ) else 0
/-- The outer prime weight `∑_{p ∈ P_mid, p ∣ r - 1} w_Q(p)` attached to `(Q, P_mid)`. -/
@[expose] noncomputable def twoStepPrimeChainPrimeWeight (Q P_mid : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ p ∈ P_mid, if p ∣ r - 1 then twoStepPrimeChainLogWeight Q p else 0
/-- The strongly additive two-step prime-chain sum `∑_{r ≤ N, r ∣ n} u_{Q, P_mid}(r)`. -/
@[expose] noncomputable def twoStepPrimeChainSum (Q P_mid : Finset ℕ) (N n : ℕ) : ℝ :=
  ∑ r ∈ Nat.primesLE N with r ∣ n, twoStepPrimeChainPrimeWeight Q P_mid r
/-- The Turán--Kubilius mean `∑_{r ≤ N} u_{Q, P_mid}(r) / r` of `twoStepPrimeChainSum`. -/
@[expose] noncomputable def twoStepPrimeChainMean (Q P_mid : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ r ∈ Nat.primesLE N, twoStepPrimeChainPrimeWeight Q P_mid r / (r : ℝ)
/-- Empty prime-set specialization of `twoStepPrimeChainLogWeight`. -/
@[simp] theorem twoStepPrimeChainLogWeight_empty (p : ℕ) :
    twoStepPrimeChainLogWeight ∅ p = 0 := by simp [twoStepPrimeChainLogWeight]
/-- Left empty-set specialization of `twoStepPrimeChainPrimeWeight`. -/
@[simp] theorem twoStepPrimeChainPrimeWeight_empty_left (P_mid : Finset ℕ) (r : ℕ) :
    twoStepPrimeChainPrimeWeight ∅ P_mid r = 0 := by simp [twoStepPrimeChainPrimeWeight]
/-- Right empty-set specialization of `twoStepPrimeChainPrimeWeight`. -/
@[simp] theorem twoStepPrimeChainPrimeWeight_empty_right (Q : Finset ℕ) (r : ℕ) :
    twoStepPrimeChainPrimeWeight Q ∅ r = 0 := by simp [twoStepPrimeChainPrimeWeight]
/-- Right empty-set specialization of `twoStepPrimeChainSum`. -/
@[simp] theorem twoStepPrimeChainSum_empty_right (Q : Finset ℕ) (N n : ℕ) :
    twoStepPrimeChainSum Q ∅ N n = 0 := by simp [twoStepPrimeChainSum]
/-- Right empty-set specialization of `twoStepPrimeChainMean`. -/
@[simp] theorem twoStepPrimeChainMean_empty_right (Q : Finset ℕ) (N : ℕ) :
    twoStepPrimeChainMean Q ∅ N = 0 := by simp [twoStepPrimeChainMean]
/-- Nonnegativity of `twoStepPrimeChainLogWeight Q p`. -/
theorem twoStepPrimeChainLogWeight_nonneg (Q : Finset ℕ) (p : ℕ) :
    0 ≤ twoStepPrimeChainLogWeight Q p :=
  sum_nonneg fun q _ ↦ by split_ifs <;> [exact Real.log_natCast_nonneg q; exact le_rfl]
/-- Pointwise upper bound `twoStepPrimeChainLogWeight Q p ≤ ∑ q ∈ Q, log q`. -/
theorem twoStepPrimeChainLogWeight_le_sum_log (Q : Finset ℕ) (p : ℕ) :
    twoStepPrimeChainLogWeight Q p ≤ ∑ q ∈ Q, Real.log (q : ℝ) :=
  sum_le_sum fun q _ ↦ by split_ifs <;> [exact le_rfl; exact Real.log_natCast_nonneg q]
/-- Swapping summation expresses `∑ p ∈ S, twoStepPrimeChainLogWeight Q p * f p` as
`∑ q ∈ Q, log q * ∑ p ∈ S with q ∣ p - 1, f p`. -/
theorem sum_twoStepPrimeChainLogWeight_mul_eq (Q S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ S, twoStepPrimeChainLogWeight Q p * f p =
      ∑ q ∈ Q, Real.log (q : ℝ) * ∑ p ∈ S with q ∣ p - 1, f p := by
  simp_rw [twoStepPrimeChainLogWeight, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun q _ ↦ ?_; rw [mul_sum, sum_filter]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
/-- Nonnegativity of `twoStepPrimeChainPrimeWeight Q P_mid r`. -/
theorem twoStepPrimeChainPrimeWeight_nonneg (Q P_mid : Finset ℕ) (r : ℕ) :
    0 ≤ twoStepPrimeChainPrimeWeight Q P_mid r :=
  sum_nonneg fun p _ ↦ by split_ifs <;> [exact twoStepPrimeChainLogWeight_nonneg Q p; exact le_rfl]
/-- Nonnegativity of `twoStepPrimeChainSum Q P_mid N n`. -/
theorem twoStepPrimeChainSum_nonneg (Q P_mid : Finset ℕ) (N n : ℕ) :
    0 ≤ twoStepPrimeChainSum Q P_mid N n :=
  sum_nonneg fun r _ ↦ twoStepPrimeChainPrimeWeight_nonneg Q P_mid r
/-- For `1 ≤ n ≤ N`, `twoStepPrimeChainSum Q P_mid N n` equals
`∑ p ∈ P_mid, #{r ∈ n.primeFactors | p ∣ r - 1} * twoStepPrimeChainLogWeight Q p`. -/
theorem twoStepPrimeChainSum_eq_sum_primeFactors (Q P_mid : Finset ℕ) {N n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    twoStepPrimeChainSum Q P_mid N n =
      ∑ p ∈ P_mid, ((n.primeFactors.filter (fun r ↦ p ∣ r - 1)).card : ℝ) *
        twoStepPrimeChainLogWeight Q p := by
  have hpf : (Nat.primesLE N).filter (· ∣ n) = n.primeFactors := by
    ext r; simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨_, hr⟩, hd⟩ ↦ ⟨hr, hd, by omega⟩,
      fun ⟨hr, hd, _⟩ ↦ ⟨⟨(Nat.le_of_dvd hn1 hd).trans hnN, hr⟩, hd⟩⟩
  simp_rw [twoStepPrimeChainSum, hpf, twoStepPrimeChainPrimeWeight]; rw [sum_comm]
  exact sum_congr rfl fun p _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]
/-- Swapping summation expresses `twoStepPrimeChainMean Q P_mid N` as a weighted sum of prime
reciprocal progressions `∑_{r ≤ N, r ≡ 1 (mod p)} 1 / r`. -/
theorem twoStepPrimeChainMean_eq_sum (Q P_mid : Finset ℕ) (N : ℕ) :
    twoStepPrimeChainMean Q P_mid N =
      ∑ p ∈ P_mid, twoStepPrimeChainLogWeight Q p *
        ∑ r ∈ Nat.primesCongrOne p (N : ℝ), (1 / (r : ℝ)) := by
  simp_rw [twoStepPrimeChainMean, twoStepPrimeChainPrimeWeight, sum_div]; rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_; rw [mul_sum, ← primesLE_filter_dvd_sub_one_eq, sum_filter]
  exact sum_congr rfl fun r _ ↦ by split_ifs <;> ring
/-- Turán--Kubilius variance inequality for `twoStepPrimeChainSum`:
`∑ n ∈ Icc 1 N, (H(n) - μ(N))^2 ≤ 51 * N * ∑_{r ≤ N} u(r)^2 / r`. -/
theorem sum_Icc_twoStepPrimeChainSum_sub_mean_sq_le (Q P_mid : Finset ℕ) (N : ℕ) :
    ∑ n ∈ Icc 1 N,
        (twoStepPrimeChainSum Q P_mid N n - twoStepPrimeChainMean Q P_mid N) ^ 2 ≤
      51 * (N : ℝ) *
        ∑ r ∈ Nat.primesLE N, (twoStepPrimeChainPrimeWeight Q P_mid r) ^ 2 / (r : ℝ) :=
  sum_sq_primeSum_sub_le N (Nat.primesLE N)
    (fun _ hp ↦ let h := Nat.mem_primesLE.mp hp; ⟨h.2, h.1⟩)
    (twoStepPrimeChainPrimeWeight Q P_mid)
/-- General second-moment upper bound for `twoStepPrimeChainLogWeight Q` over primes `p ≤ N`. -/
theorem sum_primesLE_twoStepPrimeChainLogWeight_sq_div_le {N : ℕ}
    (hN : Real.exp (Real.exp 1) < (N : ℝ)) {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) :
    ∑ p ∈ Nat.primesLE N, (twoStepPrimeChainLogWeight Q p) ^ 2 / (p : ℝ) ≤
      436 * Real.log (Real.log (N : ℝ)) * (∑ q ∈ Q, Real.log (q : ℝ) / (q : ℝ)) ^ 2 +
      218 * Real.log (Real.log (N : ℝ)) * ∑ q ∈ Q, (Real.log (q : ℝ)) ^ 2 / (q : ℝ) :=
  sum_primesLE_sum_dvd_sub_one_sq_div_le hN Q hQ (fun q ↦ Real.log (q : ℝ))
    fun q _ ↦ Real.log_natCast_nonneg q
/-- General Turán--Kubilius second-moment upper bound for `twoStepPrimeChainPrimeWeight Q P_mid`
over primes `r ≤ N`. -/
theorem sum_primesLE_twoStepPrimeChainPrimeWeight_sq_div_le {N : ℕ}
    (hN : Real.exp (Real.exp 1) < (N : ℝ)) {Q P_mid : Finset ℕ}
    (hP : ∀ p ∈ P_mid, p.Prime) :
    ∑ r ∈ Nat.primesLE N, (twoStepPrimeChainPrimeWeight Q P_mid r) ^ 2 / (r : ℝ) ≤
      436 * Real.log (Real.log (N : ℝ)) *
        (∑ p ∈ P_mid, twoStepPrimeChainLogWeight Q p / (p : ℝ)) ^ 2 +
      218 * Real.log (Real.log (N : ℝ)) *
        ∑ p ∈ P_mid, (twoStepPrimeChainLogWeight Q p) ^ 2 / (p : ℝ) :=
  sum_primesLE_sum_dvd_sub_one_sq_div_le hN P_mid hP (twoStepPrimeChainLogWeight Q)
    fun p _ ↦ twoStepPrimeChainLogWeight_nonneg Q p

/-! ### Part 3: Iterated-logarithmic specialization, variance, and mean asymptotic -/
private noncomputable def mpQ (N : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊(Real.log (Real.log (N : ℝ))) ^ 2⌋₊
private noncomputable def mpPlo (N : ℕ) : ℝ := Real.exp ((Real.log (Real.log (N : ℝ))) ^ 2)
private noncomputable def mpPhi (N : ℕ) : ℝ := (N : ℝ) ^ (1 / Real.log (Real.log (N : ℝ)))
private noncomputable def mpPmid (N : ℕ) : Finset ℕ := primesIoc (mpPlo N) (mpPhi N)
local notation "mpW" => fun N p ↦ twoStepPrimeChainLogWeight (mpQ N) p
local notation "mpU" => fun N r ↦ twoStepPrimeChainPrimeWeight (mpQ N) (mpPmid N) r
local notation "mpMu" => fun N ↦ twoStepPrimeChainMean (mpQ N) (mpPmid N) N
private lemma mpPmid_le_mpPhi {N p : ℕ} (hp : p ∈ mpPmid N) (h : 0 ≤ mpPhi N) : (p : ℝ) ≤ mpPhi N :=
  (by exact_mod_cast (mem_primesIoc_iff.mp hp).2.2 : (p : ℝ) ≤ ⌊mpPhi N⌋₊).trans (Nat.floor_le h)
private lemma mpPlo_lt_mpPmid {N p : ℕ} (hp : p ∈ mpPmid N) : mpPlo N < (p : ℝ) :=
  (mem_primesIoc_iff.mp hp).2.1
private lemma log_sq_le_two_mul {t : ℝ} (ht : 1 ≤ t) : (Real.log t) ^ 2 ≤ 2 * t := by
  have h2 := Real.pow_div_factorial_le_exp (Real.log t) (Real.log_nonneg ht) 2
  rw [show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat, Real.exp_log (by linarith)] at h2
  linarith
private lemma mpW_le_two_mul_sq (N p : ℕ) : mpW N p ≤ 2 * (Real.log (Real.log (N : ℝ))) ^ 2 :=
  (twoStepPrimeChainLogWeight_le_sum_log _ p).trans (Nat.sum_primesLE_log_le_two_mul (sq_nonneg _))
private lemma mp_params {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    let y := Real.log (Real.log (N : ℝ))
    200 < y ∧ Real.exp (Real.exp 1) < (N : ℝ) ∧ 1 < Real.log y ∧
      Real.log y < y / 10 ∧ Real.exp (Real.exp 1) < mpPlo N ∧
      mpPlo N < mpPhi N ∧ mpPhi N < (N : ℝ) ∧ (mpPhi N) ^ 3 < (N : ℝ) ∧
      y ^ 4 < mpPlo N ∧ (Real.log (N : ℝ)) ^ 9 / mpPlo N ≤ 1 ∧
      (Real.log (N : ℝ)) ^ 9 / (mpPlo N) ^ (3 / 20 : ℝ) ≤ 1 ∧
      Real.log (Real.log (mpPlo N)) = 2 * Real.log y ∧
      Real.log (Real.log (mpPhi N)) = y - Real.log y := by
  intro y
  have hlogN_gt : Real.exp 200 < Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hN
  have hy200 : 200 < y := by simpa [y, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlogN_gt
  have hNee : Real.exp (Real.exp 1) < (N : ℝ) :=
    lt_trans (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by norm_num))) hN
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_trans (Real.exp_pos _) hlogN_gt
  have hlogy1 : 1 < Real.log y := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (lt_trans (by linarith [Real.exp_one_lt_d9]) hy200)
  have hlogy_small : Real.log y < y / 10 := by
    have h2 := Real.pow_div_factorial_le_exp (y / 10) (by positivity) 2
    rw [show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat] at h2
    simpa [Real.log_exp] using Real.log_lt_log (by linarith) (by nlinarith : y < Real.exp (y / 10))
  have hexpy : Real.exp y = Real.log (N : ℝ) := Real.exp_log hlogN_pos
  have hy4_le_logN : y ^ 4 ≤ Real.log (N : ℝ) := by
    have h5 := Real.pow_div_factorial_le_exp y (by positivity) 5
    rw [show (5 : ℕ).factorial = 120 by decide, Nat.cast_ofNat, hexpy] at h5
    exact ((le_div_iff₀ (by norm_num)).mpr
      (by nlinarith [pow_nonneg (by linarith : 0 ≤ y) 4])).trans h5
  have hPlo_gt_ee : Real.exp (Real.exp 1) < mpPlo N :=
    Real.exp_lt_exp.mpr (by nlinarith [Real.exp_one_lt_d9])
  have hlog_Phi : Real.log (mpPhi N) = Real.log (N : ℝ) / y := by
    rw [mpPhi, Real.log_rpow hNR_pos]; ring
  have hPlo_lt_Phi : mpPlo N < mpPhi N :=
    (Real.log_lt_log_iff (Real.exp_pos _) (Real.rpow_pos_of_pos hNR_pos _)).mp <| by
      rw [Real.log_exp, ← mpPhi, hlog_Phi, lt_div_iff₀ (by linarith)]; nlinarith
  have hPhi_pow3 : (mpPhi N) ^ 3 < (N : ℝ) :=
    (Real.log_lt_log_iff (pow_pos (Real.rpow_pos_of_pos hNR_pos _) 3) hNR_pos).mp <| by
      rw [Real.log_pow, Nat.cast_ofNat, ← mpPhi, hlog_Phi, mul_div_assoc',
        div_lt_iff₀ (by linarith)]; nlinarith
  have hPhi_lt_N : mpPhi N < (N : ℝ) := lt_of_le_of_lt (le_self_pow₀ (lt_trans (lt_trans
    (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hPlo_gt_ee) hPlo_lt_Phi).le (by decide)) hPhi_pow3
  have hy4_lt_Plo : y ^ 4 < mpPlo N := by
    have h3 := Real.pow_div_factorial_le_exp (y ^ 2) (sq_nonneg y) 3
    rw [show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] at h3
    have : (y ^ 2) ^ 3 = y ^ 2 * y ^ 4 := by ring
    change y ^ 4 < Real.exp (y ^ 2)
    nlinarith [show (6 : ℝ) < y ^ 2 by nlinarith, show (0 : ℝ) < y ^ 4 by positivity]
  have hlog9 : (Real.log (N : ℝ)) ^ 9 / mpPlo N ≤ 1 := by
    rw [← hexpy, ← Real.exp_nat_mul, mpPlo, ← Real.exp_sub, Nat.cast_ofNat]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hPlo3_neg : (Real.log (N : ℝ)) ^ 9 / (mpPlo N) ^ (3 / 20 : ℝ) ≤ 1 := by
    rw [← hexpy, ← Real.exp_nat_mul, mpPlo, ← Real.exp_mul, ← Real.exp_sub, Nat.cast_ofNat]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  exact ⟨hy200, hNee, hlogy1, hlogy_small, hPlo_gt_ee, hPlo_lt_Phi, hPhi_lt_N, hPhi_pow3,
    hy4_lt_Plo, hlog9, hPlo3_neg,
    by rw [mpPlo, Real.log_exp, Real.log_pow, Nat.cast_ofNat],
    by rw [hlog_Phi, Real.log_div hlogN_pos.ne' (by linarith)]⟩
private lemma four_lt_mpPlo {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ)) : 4 < mpPlo N := by
  rcases mp_params hN with ⟨hy, _, _, _, _, _, _, _, hy4, _, _, _, _⟩
  have h2 : (4 : ℝ) < (Real.log (Real.log (N : ℝ))) ^ 2 := by nlinarith
  linarith [show (4 : ℝ) < (Real.log (Real.log (N : ℝ))) ^ 4 by nlinarith]
private lemma sum_mpPmid_mpW_div_le {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    ∑ p ∈ mpPmid N, mpW N p / (p : ℝ) ≤
      1962 * Real.log (Real.log (N : ℝ)) * Real.log (Real.log (Real.log (N : ℝ))) := by
  set y := Real.log (Real.log (N : ℝ))
  rcases mp_params hN with ⟨hy200, hNee, hlogy1, _, _, _, hPhi_lt_N, _, _, _, _, _, _⟩
  have hrew : ∑ p ∈ Nat.primesLE N, mpW N p / (p : ℝ) =
      ∑ q ∈ mpQ N, Real.log (q : ℝ) * ∑ p ∈ Nat.primesCongrOne q (N : ℝ), (1 / (p : ℝ)) := by
    rw [show ∑ p ∈ Nat.primesLE N, mpW N p / (p : ℝ) = ∑ p ∈ Nat.primesLE N, mpW N p * (1 / (p : ℝ))
      from sum_congr rfl fun _ _ ↦ div_eq_mul_one_div _ _, sum_twoStepPrimeChainLogWeight_mul_eq]
    exact sum_congr rfl fun q _ ↦ by rw [primesLE_filter_dvd_sub_one_eq]
  calc _ ≤ ∑ p ∈ Nat.primesLE N, mpW N p / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (primesIoc_subset_primesLE hPhi_lt_N.le)
          fun p _ _ ↦ div_nonneg (twoStepPrimeChainLogWeight_nonneg _ p) (Nat.cast_nonneg p)
    _ ≤ ∑ q ∈ mpQ N, Real.log (q : ℝ) * (109 * (y / (q.totient : ℝ))) :=
        hrew ▸ sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
          (Nat.sum_inv_primesCongrOne_le (Nat.mem_primesLE.mp hq).2.one_le hNee)
          (Real.log_natCast_nonneg q)
    _ = 109 * y * ∑ q ∈ mpQ N, Real.log (q : ℝ) / (q.totient : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 109 * y * (2 * (Real.log (y ^ 2) + 7)) :=
        mul_le_mul_of_nonneg_left (sum_primesLE_log_div_totient_le (by nlinarith)) (by positivity)
    _ ≤ 1962 * y * Real.log y := by rw [Real.log_pow, Nat.cast_ofNat]; nlinarith
private lemma sum_mpQ_log_div_le {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    ∑ q ∈ mpQ N, Real.log (q : ℝ) / (q : ℝ) ≤ 9 * Real.log (Real.log (Real.log (N : ℝ))) := by
  rcases mp_params hN with ⟨hy200, _, hlogy1, _, _, _, _, _, _, _, _, _, _⟩
  have hm := (abs_le.mp (abs_sum_primesLE_log_div_sub_log_le_of_one_le
    (by nlinarith : 1 ≤ (Real.log (Real.log (N : ℝ))) ^ 2))).2
  rw [Real.log_pow, Nat.cast_ofNat] at hm; rw [mpQ]; linarith
private lemma sum_primesLE_mpW_sq_div_le {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    ∑ p ∈ Nat.primesLE N, (mpW N p) ^ 2 / (p : ℝ) ≤
      38000 * Real.log (Real.log (N : ℝ)) * (Real.log (Real.log (Real.log (N : ℝ)))) ^ 2 := by
  set y := Real.log (Real.log (N : ℝ))
  rcases mp_params hN with ⟨hy200, hNee, hlogy1, _, _, _, _, _, _, _, _, _, _⟩
  have hmert2 : ∑ q ∈ mpQ N, (Real.log (q : ℝ)) ^ 2 / (q : ℝ) ≤ 12 * (Real.log y) ^ 2 := by
    have h := sum_primesLE_log_sq_div_le_three_mul_sq
      (by nlinarith [Real.exp_one_lt_d9] : Real.exp 1 < y ^ 2)
    rw [Real.log_pow, Nat.cast_ofNat] at h; rw [mpQ]; nlinarith
  have hsq : (∑ q ∈ mpQ N, Real.log (q : ℝ) / (q : ℝ)) ^ 2 ≤ (9 * Real.log y) ^ 2 :=
    pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ div_nonneg (Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)) (sum_mpQ_log_div_le hN) 2
  calc _ ≤ 436 * y * (9 * Real.log y) ^ 2 + 218 * y * (12 * (Real.log y) ^ 2) :=
        (sum_primesLE_twoStepPrimeChainLogWeight_sq_div_le hNee
          fun q hq ↦ (Nat.mem_primesLE.mp hq).2).trans
          (_root_.add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity))
            (mul_le_mul_of_nonneg_left hmert2 (by positivity)))
    _ ≤ 38000 * y * (Real.log y) ^ 2 := by nlinarith [sq_nonneg (Real.log y)]
/-- Turán--Kubilius second-moment specialization for the iterated-logarithmic cutoffs
`Q = primesLE ⌊(log log N)^2⌋₊` and `P_mid = primesIoc (exp ((log log N)^2)) (N^(1 / log log N))`:
for `N > exp (exp 200)`,
`∑_{r ≤ N} u_{Q, P_mid}(r)^2 / r ≤ 1.7e9 * (log log N)^3 * (log log log N)^2`. -/
theorem sum_primesLE_twoStepPrimeChainPrimeWeight_logLogSq_sq_div_le {N : ℕ}
    (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    let Q := Nat.primesLE ⌊(Real.log (Real.log (N : ℝ))) ^ 2⌋₊
    let P_mid := primesIoc (Real.exp ((Real.log (Real.log (N : ℝ))) ^ 2))
      ((N : ℝ) ^ (1 / Real.log (Real.log (N : ℝ))))
    ∑ r ∈ Nat.primesLE N, (twoStepPrimeChainPrimeWeight Q P_mid r) ^ 2 / (r : ℝ) ≤
      1700000000 * (Real.log (Real.log (N : ℝ))) ^ 3 *
        (Real.log (Real.log (Real.log (N : ℝ)))) ^ 2 := by
  intro Q P_mid; change ∑ r ∈ Nat.primesLE N, (mpU N r) ^ 2 / (r : ℝ) ≤ _
  set y := Real.log (Real.log (N : ℝ))
  rcases mp_params hN with ⟨hy200, hNee, hlogy1, _, _, _, hPhi_lt_N, _, _, _, _, _, _⟩
  have hdiag : ∑ p ∈ mpPmid N, (mpW N p) ^ 2 / (p : ℝ) ≤ 38000 * y * (Real.log y) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (primesIoc_subset_primesLE hPhi_lt_N.le)
      fun _ _ _ ↦ by positivity).trans (sum_primesLE_mpW_sq_div_le hN)
  have hoff : (∑ p ∈ mpPmid N, mpW N p / (p : ℝ)) ^ 2 ≤ (1962 * y * Real.log y) ^ 2 :=
    pow_le_pow_left₀ (sum_nonneg fun p _ ↦ div_nonneg (twoStepPrimeChainLogWeight_nonneg _ p)
      (Nat.cast_nonneg p)) (sum_mpPmid_mpW_div_le hN) 2
  have h1 : y ^ 2 ≤ y ^ 3 := by nlinarith
  calc _ ≤ 436 * y * (1962 * y * Real.log y) ^ 2 + 218 * y * (38000 * y * (Real.log y) ^ 2) :=
        (sum_primesLE_twoStepPrimeChainPrimeWeight_sq_div_le hNee
          fun _ hp ↦ mem_primesIoc_prime hp).trans
          (_root_.add_le_add (mul_le_mul_of_nonneg_left hoff (by positivity))
            (mul_le_mul_of_nonneg_left hdiag (by positivity)))
    _ ≤ 1700000000 * y ^ 3 * (Real.log y) ^ 2 := by nlinarith [sq_nonneg (Real.log y)]
private lemma sum_mpPmid_mpW_short_le {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    ∑ p ∈ mpPmid N, mpW N p *
        ∑ r ∈ Nat.primesCongrOne p ((p : ℝ) ^ (3 / 2 : ℝ)), (1 / (r : ℝ)) ≤
      21000000 * Real.exp 6 * (Real.log (Real.log (N : ℝ))) ^ 2 := by
  classical
  set y := Real.log (Real.log (N : ℝ))
  rcases mp_params hN with ⟨hy200, hNee, hlogy1, _, hPlo_ee, hPlo_Phi, hPhi_lt_N, hPhi3, hy4_Plo,
    _, _, _, _⟩
  let g : ℕ → ℝ := fun p ↦ ∑ r ∈ Nat.primesCongrOne p ((p : ℝ) ^ (3 / 2 : ℝ)), (1 / (r : ℝ))
  have hPhi_nn : 0 ≤ mpPhi N := (lt_trans (Real.exp_pos _) hPlo_ee |>.trans hPlo_Phi).le
  have hsub_N := primesIoc_subset_primesLE (a := mpPlo N) hPhi_lt_N.le
  have hp_g_le : ∀ p ∈ mpPmid N, (p : ℝ) * g p ≤ 218 * y := fun p hp ↦ by
    have hp_pr := mem_primesIoc_prime hp
    have hpow_le : (p : ℝ) ^ (3 / 2 : ℝ) ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_pr.one_le)
        (by norm_num : (3 / 2 : ℝ) ≤ ((3 : ℕ) : ℝ))).trans <| by
          rw [Real.rpow_natCast]
          exact (pow_le_pow_left₀ (by positivity) (mpPmid_le_mpPhi hp hPhi_nn) 3).trans hPhi3.le
    have hbt : g p ≤ 218 * y / (p : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg (Nat.primesCongrOne_mono hpow_le) fun _ _ _ ↦ by
        positivity).trans (sum_inv_primesCongrOne_prime_le hp_pr hNee)
    have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
    exact (mul_le_mul_of_nonneg_left hbt hpp.le).trans_eq (mul_div_cancel₀ _ hpp.ne')
  have hsum_g : ∑ p ∈ mpPmid N, g p ≤ (2 : ℝ) ^ 20 * 24 * Real.exp 12 * y := by
    have hpt : ∀ p ∈ mpPmid N, g p ≤ ∑ k ∈ Icc 2 N,
        if k ^ 2 < p ∧ Nat.IsTwoStepPrime k 1 p then 1 / ((k : ℝ) * (p : ℝ)) else 0 := fun p hp ↦ by
      have hp_pr := mem_primesIoc_prime hp
      have hp_gt3 : 3 < p := by
        exact_mod_cast lt_trans (by linarith [four_lt_mpPlo hN] : (3 : ℝ) < mpPlo N)
          (mpPlo_lt_mpPmid hp)
      let S := Nat.primesCongrOne p ((p : ℝ) ^ (3 / 2 : ℝ))
      have hinj : Set.InjOn (fun r : ℕ ↦ (r - 1) / p) (S : Set ℕ) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
        have h1 := (Nat.mem_primesCongrOne_iff_isPrimeCongrOne.mp hr₁).1
        have h2 := (Nat.mem_primesCongrOne_iff_isPrimeCongrOne.mp hr₂).1
        have he1 := Nat.div_mul_cancel (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp h1).2
        have he2 := Nat.div_mul_cancel (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp h2).2
        have := h1.prime.one_le; have := h2.prime.one_le; dsimp only at heq; rw [heq] at he1; omega
      have himg_sub : S.image (fun r ↦ (r - 1) / p) ⊆
          (Icc 2 N).filter (fun k ↦ k ^ 2 < p ∧ Nat.IsTwoStepPrime k 1 p) := by
        intro k hk; rcases mem_image.mp hk with ⟨r, hr, rfl⟩
        have hr_info := Nat.mem_primesCongrOne_iff_isPrimeCongrOne.mp hr
        have hr_pr := hr_info.1.prime; have hr_gt := hr_info.1.lt
        have hmul := Nat.div_mul_cancel
          (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp hr_info.1).2
        have hreq : r = (r - 1) / p * p + 1 := by have := hr_pr.one_le; omega
        have hk0 : (r - 1) / p ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
        have hk1 : (r - 1) / p ≠ 1 := fun h1 ↦ by
          rw [h1, one_mul] at hreq; rcases hp_pr.odd_of_ne_two (by omega) with ⟨m, hm⟩
          rcases hr_pr.eq_one_or_self_of_dvd 2 ⟨m + 1, by omega⟩ with h | h <;> omega
        have hk2 : 2 ≤ (r - 1) / p := by generalize (r - 1) / p = m at hk0 hk1 ⊢; omega
        have hk_sq : ((r - 1) / p) ^ 2 < p := by
          have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
          have h1 : (((r - 1) / p : ℕ) : ℝ) * (p : ℝ) < (p : ℝ) ^ (3 / 2 : ℝ) :=
            lt_of_lt_of_le (by exact_mod_cast (by omega : (r - 1) / p * p < r)) hr_info.2
          have h2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
          rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul hpp.le,
            Nat.cast_ofNat, show (3 / 2 : ℝ) * 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            at h2
          exact_mod_cast (show (((r - 1) / p : ℕ) : ℝ) ^ 2 < (p : ℝ) by nlinarith [pow_pos hpp 2])
        have htwo : Nat.IsTwoStepPrime ((r - 1) / p) 1 p := by
          rw [Nat.isTwoStepPrime_iff]; refine ⟨hp_pr, by positivity, ?_⟩
          rw [show (((r - 1) / p : ℕ) : ℤ) * (p : ℤ) + 1 = (r : ℤ) by exact_mod_cast hreq.symm,
            Int.natAbs_natCast]; exact hr_pr
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hk2, (Nat.le_self_pow two_ne_zero _).trans
          (hk_sq.le.trans (Nat.mem_primesLE.mp (hsub_N hp)).1)⟩, hk_sq, htwo⟩
      calc g p ≤ ∑ r ∈ S, 1 / ((((r - 1) / p : ℕ) : ℝ) * (p : ℝ)) := sum_le_sum fun r hr ↦ by
            have hr_info := Nat.mem_primesCongrOne_iff_isPrimeCongrOne.mp hr
            have hmul := Nat.div_mul_cancel
              (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp hr_info.1).2
            have := hr_info.1.lt
            exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < (r - 1) / p * p))
              (by exact_mod_cast (by omega : (r - 1) / p * p ≤ r))
        _ = ∑ k ∈ S.image (fun r ↦ (r - 1) / p), 1 / ((k : ℝ) * (p : ℝ)) :=
            (sum_image (f := fun k : ℕ ↦ 1 / ((k : ℝ) * (p : ℝ))) fun _ ha _ hb h ↦
              hinj ha hb h).symm
        _ ≤ _ := by
          rw [← sum_filter]
          exact sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
    calc ∑ p ∈ mpPmid N, g p
        ≤ ∑ k ∈ Icc 2 N, (1 / (k : ℝ)) *
            ∑ p ∈ (Ioc ⌊(k : ℝ) ^ 2⌋₊ ⌊mpPhi N⌋₊).filter (Nat.IsTwoStepPrime k 1),
              (1 / (p : ℝ)) := by
          refine (sum_le_sum hpt).trans ?_; rw [sum_comm]; refine sum_le_sum fun k _ ↦ ?_
          rw [mul_sum, ← sum_filter]
          have hsub_k : (mpPmid N).filter (fun p ↦ k ^ 2 < p ∧ Nat.IsTwoStepPrime k 1 p) ⊆
              (Ioc ⌊(k : ℝ) ^ 2⌋₊ ⌊mpPhi N⌋₊).filter (Nat.IsTwoStepPrime k 1) := fun p hp ↦ by
            rcases mem_filter.mp hp with ⟨hp_mid, _, htwo⟩
            have hfl : ⌊(k : ℝ) ^ 2⌋₊ = k ^ 2 := by
              rw [show (k : ℝ) ^ 2 = ((k ^ 2 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
            exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, (mem_primesIoc_iff.mp hp_mid).2.2⟩, htwo⟩
          exact (sum_congr rfl fun _ _ ↦ by ring).trans_le
            (sum_le_sum_of_subset_of_nonneg hsub_k fun _ _ _ ↦ by positivity)
      _ ≤ ∑ k ∈ Icc 2 N, (2 : ℝ) ^ 20 *
            (((k : ℝ) / (k.totient : ℝ)) ^ 2 / ((k : ℝ) * Real.log (k : ℝ))) :=
          sum_le_sum fun k hk ↦ by
            have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
            have hT3 : (3 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 3 ≤ k ^ 2)
            have hts := Nat.sum_Ioc_twoStepPrime_inv_le (by omega : 1 ≤ k)
              (by norm_num : (1 : ℤ) ≠ 0) hT3 (mpPhi N)
            simp only [Int.natAbs_one, mul_one] at hts
            have htot_le : k.totient ≤ (2 * k).totient := Nat.le_of_dvd
              (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd (dvd_mul_left k 2))
            have htot_pos : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
            have hsq : (((2 * k : ℕ) : ℝ) / ((2 * k).totient : ℝ)) ^ 2 ≤
                4 * ((k : ℝ) / (k.totient : ℝ)) ^ 2 := by
              have h1 : ((2 * k : ℕ) : ℝ) / ((2 * k).totient : ℝ) ≤
                  2 * ((k : ℝ) / (k.totient : ℝ)) := by
                rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
                exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hk_pos.le htot_pos
                  (by exact_mod_cast htot_le)) zero_le_two
              exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)
            have hlogk_pos : 0 < Real.log (k : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < k))
            calc _ ≤ (1 / (k : ℝ)) * ((2 : ℝ) ^ 19 * (4 * ((k : ℝ) / (k.totient : ℝ)) ^ 2) /
                    (2 * Real.log (k : ℝ))) :=
                  mul_le_mul_of_nonneg_left (hts.trans (by
                    rw [Real.log_pow, Nat.cast_ofNat]; gcongr)) (by positivity)
              _ = _ := by field_simp [hk_pos.ne', hlogk_pos.ne']; ring
      _ = (2 : ℝ) ^ 20 * ∑ k ∈ Icc 2 N,
            ((k : ℝ) / (k.totient : ℝ)) ^ 2 / ((k : ℝ) * Real.log (k : ℝ)) := (mul_sum ..).symm
      _ ≤ (2 : ℝ) ^ 20 * 24 * Real.exp 12 * y := by
          linarith [mul_le_mul_of_nonneg_left (sum_Icc_div_totient_sq_div_mul_log_le hNee)
            (show (0 : ℝ) ≤ (2 : ℝ) ^ 20 by positivity)]
  have hcs : (∑ p ∈ mpPmid N, mpW N p * g p) ^ 2 ≤
      (∑ p ∈ mpPmid N, (mpW N p) ^ 2 / (p : ℝ)) * (∑ p ∈ mpPmid N, (p : ℝ) * (g p) ^ 2) := by
    rw [show ∑ p ∈ mpPmid N, mpW N p * g p =
        ∑ p ∈ mpPmid N, (mpW N p / Real.sqrt (p : ℝ)) * (Real.sqrt (p : ℝ) * g p) from
      sum_congr rfl fun p hp ↦ by
        have hs := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (mem_primesIoc_prime hp).pos)).ne'
        field_simp [hs]]
    refine (sum_mul_sq_le_sq_mul_sq (mpPmid N) _ _).trans_eq ?_
    congr 1 <;> exact sum_congr rfl fun p _ ↦ by
      simp only [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hleft : ∑ p ∈ mpPmid N, (mpW N p) ^ 2 / (p : ℝ) ≤ 76000 * y ^ 2 := by
    have h1 := (sum_le_sum_of_subset_of_nonneg hsub_N fun _ _ _ ↦ by positivity).trans
      (sum_primesLE_mpW_sq_div_le hN)
    dsimp only [mpPmid]; nlinarith [mul_le_mul_of_nonneg_left
      (log_sq_le_two_mul (by linarith : 1 ≤ y)) (show 0 ≤ 38000 * y by positivity)]
  have hright : ∑ p ∈ mpPmid N, (p : ℝ) * (g p) ^ 2 ≤
      218 * (2 : ℝ) ^ 20 * 24 * Real.exp 12 * y ^ 2 :=
    ((sum_le_sum fun p hp ↦ by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hp_g_le p hp)
        (sum_nonneg fun _ _ ↦ by positivity)).trans_eq (mul_sum ..).symm).trans
      (by linarith [mul_le_mul_of_nonneg_left hsum_g (by positivity : 0 ≤ 218 * y)])
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc (∑ p ∈ mpPmid N, mpW N p * g p) ^ 2
      ≤ (76000 * y ^ 2) * (218 * (2 : ℝ) ^ 20 * 24 * Real.exp 12 * y ^ 2) :=
        hcs.trans (mul_le_mul hleft hright (sum_nonneg fun _ _ ↦ by positivity) (by positivity))
    _ = 76000 * 218 * (2 : ℝ) ^ 20 * 24 * ((Real.exp 6) ^ 2 * y ^ 4) := by
        rw [show Real.exp 12 = (Real.exp 6) ^ 2 by rw [sq, ← Real.exp_add]; norm_num]; ring
    _ ≤ (21000000 : ℝ) ^ 2 * ((Real.exp 6) ^ 2 * y ^ 4) := by gcongr; norm_num
    _ = (21000000 * Real.exp 6 * y ^ 2) ^ 2 := by ring
private lemma sum_mpPmid_mpW_mid_short_le {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    ∑ p ∈ mpPmid N, mpW N p *
        ∑ r ∈ (Nat.primesCongrOne p ((p : ℝ) ^ 4)).filter
          (fun r : ℕ ↦ (p : ℝ) ^ (3 / 2 : ℝ) < (r : ℝ)), (1 / (r : ℝ)) ≤
      71000 * (Real.log (Real.log (N : ℝ))) ^ 2 := by
  set y := Real.log (Real.log (N : ℝ))
  rcases mp_params hN with ⟨hy200, _, _, hlogy_small, _, _, _, _, hy4_Plo, _, _, _, _⟩
  have hpt : ∀ p ∈ mpPmid N,
      ∑ r ∈ (Nat.primesCongrOne p ((p : ℝ) ^ 4)).filter
        (fun r : ℕ ↦ (p : ℝ) ^ (3 / 2 : ℝ) < (r : ℝ)), (1 / (r : ℝ)) ≤ 360 / (p : ℝ) :=
      fun p hp ↦ by
    have hp_pr := mem_primesIoc_prime hp; have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
    have hp4 : (4 : ℝ) < (p : ℝ) := lt_trans (four_lt_mpPlo hN) (mpPlo_lt_mpPmid hp)
    have hp32 : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hpp, Real.rpow_one]
    have hu_ge : 2 * (p : ℝ) ≤ (p : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hp32]; refine mul_le_mul_of_nonneg_right ?_ hpp.le
      rw [← Real.sqrt_eq_rpow]; exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have huz : (p : ℝ) ^ (3 / 2 : ℝ) ≤ (p : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hbt := Nat.sum_inv_primesCongrOne_filter_gt_le_div hp_pr.one_le hu_ge huz
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hdiff : Real.log (Real.log ((p : ℝ) ^ 4 / (p : ℝ))) -
        Real.log (Real.log ((p : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ))) = Real.log 6 := by
      rw [show (p : ℝ) ^ 4 / (p : ℝ) = (p : ℝ) ^ 3 by field_simp [hpp.ne'],
        show (p : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) by
          rw [hp32, mul_div_cancel_right₀ _ hpp.ne'],
        Real.log_pow, Nat.cast_ofNat, Real.log_rpow hpp,
        ← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [hlogp_pos.ne']; ring
    have hlog6 : Real.log 6 ≤ 3 :=
      (Real.log_le_log (by norm_num) (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ 3)).trans
        (by rw [Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_le_one])
    calc _ ≤ 36 * (2 + Real.log 6) / (p.totient : ℝ) := by simpa [add_sub_assoc, hdiff] using hbt
      _ ≤ 180 / (p.totient : ℝ) := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ 360 / (p : ℝ) := (div_totient_le_two_mul_div hp_pr (by norm_num)).trans_eq (by ring)
  calc _ ≤ 360 * ∑ p ∈ mpPmid N, mpW N p / (p : ℝ) := by
        rw [mul_sum]; exact sum_le_sum fun p hp ↦ (mul_le_mul_of_nonneg_left (hpt p hp)
          (twoStepPrimeChainLogWeight_nonneg _ p)).trans_eq (by ring)
    _ ≤ 360 * (1962 * y * Real.log y) :=
        mul_le_mul_of_nonneg_left (sum_mpPmid_mpW_div_le hN) (by norm_num)
    _ ≤ 71000 * y ^ 2 := by nlinarith
private lemma sum_filter_Ioc_telescope (S : Finset ℕ) {t : ℕ → ℝ} (ht : Monotone t) (f : ℕ → ℝ)
    {a b : ℕ} (hab : a ≤ b) :
    ∑ p ∈ S.filter (fun p : ℕ ↦ t a < (p : ℝ) ∧ (p : ℝ) ≤ t b), f p =
      ∑ j ∈ Ico a b, ∑ p ∈ S.filter (fun p : ℕ ↦ t j < (p : ℝ) ∧ (p : ℝ) ≤ t (j + 1)), f p := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Ico_self, sum_empty, filter_eq_empty_iff.mpr fun p _ h ↦ not_lt.mpr h.2 h.1, sum_empty]
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm, ← ih]
    have hdisj : Disjoint (S.filter (fun p : ℕ ↦ t a < (p : ℝ) ∧ (p : ℝ) ≤ t m))
        (S.filter (fun p : ℕ ↦ t m < (p : ℝ) ∧ (p : ℝ) ≤ t (m + 1))) := by
      rw [disjoint_left]; intro p h1 h2; linarith [(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.1]
    rw [← sum_union hdisj]; refine sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [mem_filter, mem_union]; have ham := ht hm; have hm1 := ht (Nat.le_succ m)
    exact ⟨fun ⟨hp, h1, h2⟩ ↦ (le_or_gt (p : ℝ) (t m)).elim
        (fun h ↦ Or.inl ⟨hp, h1, h⟩) (fun h ↦ Or.inr ⟨hp, h, h2⟩),
      fun h ↦ h.elim (fun ⟨hp, h1, h2⟩ ↦ ⟨hp, h1, h2.trans hm1⟩)
        (fun ⟨hp, h1, h2⟩ ↦ ⟨hp, lt_of_le_of_lt ham h1, h2⟩)⟩
private lemma exp_inv_le_of_two_le {y : ℝ} (hy : 2 ≤ y) :
    Real.exp (1 / y) ≤ 1 + 2 / y ∧ Real.exp (1 / y) ≤ 2 := by
  have h1 : 1 - 1 / y ≤ (Real.exp (1 / y))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / y))]
  have h1y : 1 / y ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hy
  have h2 : Real.exp (1 / y) ≤ 2 := by
    simpa [inv_inv, one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / y))⁻¹)
  have h3 : Real.exp (1 / y) - 1 = Real.exp (1 / y) * (1 - (Real.exp (1 / y))⁻¹) := by
    field_simp [(Real.exp_pos _).ne']
  have h4 := mul_le_mul h2 (by linarith : 1 - (Real.exp (1 / y))⁻¹ ≤ 1 / y)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity)))) zero_le_two
  exact ⟨by linarith [show 2 * (1 / y) = 2 / y by ring], h2⟩
private noncomputable def mpGrid (N j : ℕ) : ℝ :=
  min ((mpPlo N) ^ 3 * Real.exp ((j : ℝ) / Real.log (Real.log (N : ℝ)))) (N : ℝ)
private noncomputable def mpJ0 (N p : ℕ) : ℕ :=
  ⌈3 * Real.log (Real.log (N : ℝ)) * (Real.log (p : ℝ) - (Real.log (Real.log (N : ℝ))) ^ 2)⌉₊
private lemma mpGrid_mpJ0_bounds {N p : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ))
    (hp : p ∈ mpPmid N) :
    let y := Real.log (Real.log (N : ℝ))
    (p : ℝ) ^ 3 ≤ mpGrid N (mpJ0 N p) ∧ mpGrid N (mpJ0 N p) ≤ 2 * (p : ℝ) ^ 3 ∧
      mpGrid N (mpJ0 N p) ≤ (N : ℝ) ∧ mpJ0 N p ≤ ⌈y * Real.log (N : ℝ)⌉₊ ∧
      mpGrid N ⌈y * Real.log (N : ℝ)⌉₊ = (N : ℝ) := by
  intro y; rcases mp_params hN with ⟨hy200, hNee, _, _, hPlo_ee, hPlo_Phi, _, hPhi3, _, _, _, _, _⟩
  have hPhi_nn : 0 ≤ mpPhi N := (lt_trans (Real.exp_pos _) hPlo_ee |>.trans hPlo_Phi).le
  have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr (mem_primesIoc_prime hp).pos
  have hp3_lt : (p : ℝ) ^ 3 < (N : ℝ) :=
    (pow_le_pow_left₀ hpp.le (mpPmid_le_mpPhi hp hPhi_nn) 3).trans_lt hPhi3
  have hlogp_gt : y ^ 2 < Real.log (p : ℝ) := by
    simpa [mpPlo, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (mpPlo_lt_mpPmid hp)
  have hPlo3 : (mpPlo N) ^ 3 = Real.exp (3 * y ^ 2) := by
    rw [mpPlo, ← Real.exp_nat_mul]; push_cast; rfl
  have hp3_exp : (p : ℝ) ^ 3 = Real.exp (3 * Real.log (p : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpp, Nat.cast_ofNat]; ring_nf
  have hj_ge : 3 * y * (Real.log (p : ℝ) - y ^ 2) ≤ (mpJ0 N p : ℝ) := Nat.le_ceil _
  have hj_lt : (mpJ0 N p : ℝ) < 3 * y * (Real.log (p : ℝ) - y ^ 2) + 1 :=
    Nat.ceil_lt_add_one (by nlinarith)
  have hlo : (p : ℝ) ^ 3 ≤ mpGrid N (mpJ0 N p) := le_min (by
    rw [hPlo3, ← Real.exp_add, hp3_exp]
    exact Real.exp_le_exp.mpr <| by
      linarith [(le_div_iff₀ (by linarith : 0 < y)).mpr
        (by linarith : 3 * (Real.log (p : ℝ) - y ^ 2) * y ≤ (mpJ0 N p : ℝ))]) hp3_lt.le
  have hhi : mpGrid N (mpJ0 N p) ≤ 2 * (p : ℝ) ^ 3 := (min_le_left _ _).trans <| by
    rw [hPlo3, ← Real.exp_add]
    have hle : 3 * y ^ 2 + (mpJ0 N p : ℝ) / y ≤ 1 / y + 3 * Real.log (p : ℝ) := by
      linarith [(div_le_iff₀ (by linarith : 0 < y)).mpr (by
        field_simp [(by linarith : y ≠ 0)]; linarith :
          (mpJ0 N p : ℝ) ≤ (3 * (Real.log (p : ℝ) - y ^ 2) + 1 / y) * y)]
    exact ((Real.exp_le_exp.mpr hle).trans_eq (by rw [Real.exp_add, hp3_exp])).trans
      (mul_le_mul_of_nonneg_right (exp_inv_le_of_two_le (by linarith)).2 (by positivity))
  have hj_le : mpJ0 N p ≤ ⌈y * Real.log (N : ℝ)⌉₊ := Nat.ceil_mono <| by
    have h3log : 3 * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hp3_lt.le
    nlinarith [sq_nonneg y]
  have htop : mpGrid N ⌈y * Real.log (N : ℝ)⌉₊ = (N : ℝ) := min_eq_right <| by
    have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
    have hlogN_le : Real.log (N : ℝ) ≤ (⌈y * Real.log (N : ℝ)⌉₊ : ℝ) / y :=
      (le_div_iff₀ (by linarith)).mpr (by linarith [Nat.le_ceil (y * Real.log (N : ℝ))])
    calc (N : ℝ) = 1 * Real.exp (Real.log (N : ℝ)) := by rw [one_mul, Real.exp_log hNR_pos]
      _ ≤ (mpPlo N) ^ 3 * Real.exp ((⌈y * Real.log (N : ℝ)⌉₊ : ℝ) / y) :=
          mul_le_mul (one_le_pow₀ (Real.one_le_exp (sq_nonneg y))) (Real.exp_le_exp.mpr hlogN_le)
            (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le 3)
  exact ⟨hlo, hhi, min_le_right _ _, hj_le, htop⟩
private lemma mp_bv_shell_one {N P₀ : ℕ} {Pl v x : ℝ} (hPl3 : 3 ≤ Pl) (hP₀ : 1 ≤ P₀)
    (hP₀_half : Pl / 2 ≤ (P₀ : ℝ)) (hv_ge : Pl ^ 3 ≤ v) (hx_lo : v ≤ x) (hx_hi : x ≤ 2 * v)
    (hx_N : x ≤ (N : ℝ)) :
    (1 / v) * ∑ p ∈ (Ioc P₀ ⌊v ^ (1 / 3 : ℝ)⌋₊).filter Nat.Prime, Nat.maxPrimeCountingModError x p ≤
      (2 : ℝ) ^ 24 * (Real.log (N : ℝ)) ^ 7 * (1 / Pl + 1 / Pl ^ (3 / 20 : ℝ)) := by
  have hv_ge3 : (3 : ℝ) ≤ v :=
    ((by norm_num : (3 : ℝ) ≤ 3 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hPl3 3)).trans hv_ge
  have hv_pos : 0 < v := by linarith
  have hx_pos : 0 < x := by linarith
  have hbv := Nat.sum_prime_Ioc_maxPrimeCountingModError_le (x := x) (by linarith) hP₀
    ⌊v ^ (1 / 3 : ℝ)⌋₊
  have hQ_le : (⌊v ^ (1 / 3 : ℝ)⌋₊ : ℝ) * Real.sqrt x ≤ x ^ (19 / 20 : ℝ) := calc
    _ ≤ x ^ (1 / 3 : ℝ) * x ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow hv_pos.le
          hx_lo (by norm_num))) le_rfl (by positivity) (by positivity)
    _ = x ^ (5 / 6 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    _ ≤ x ^ (19 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hx_1920 : x ^ (19 / 20 : ℝ) / v ≤ 2 / Pl ^ (3 / 20 : ℝ) := by
    have h1 : x ^ (19 / 20 : ℝ) ≤ 2 * v ^ (19 / 20 : ℝ) :=
      (Real.rpow_le_rpow hx_pos.le hx_hi (by norm_num)).trans <| by
        rw [Real.mul_rpow (by norm_num) hv_pos.le]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by norm_num : (19 / 20 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)) (by positivity)
    have h2 : Pl ^ (3 / 20 : ℝ) ≤ v ^ (1 / 20 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hv_ge (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Nat.cast_ofNat,
        show (3 : ℝ) * (1 / 20) = 3 / 20 by norm_num] at this
    calc _ ≤ (2 * v ^ (19 / 20 : ℝ)) / v := div_le_div_of_nonneg_right h1 hv_pos.le
      _ = 2 / v ^ (1 / 20 : ℝ) := by
          rw [div_eq_div_iff hv_pos.ne' (by positivity), mul_assoc, ← Real.rpow_add hv_pos,
            show (19 / 20 : ℝ) + 1 / 20 = 1 by norm_num, Real.rpow_one]
      _ ≤ 2 / Pl ^ (3 / 20 : ℝ) := div_le_div_of_nonneg_left zero_le_two (by positivity) h2
  have hterm1 : x / (P₀ : ℝ) / v ≤ 4 / Pl :=
    (div_le_div_of_nonneg_right (div_le_div₀ (by positivity) hx_hi (by positivity) hP₀_half)
      hv_pos.le).trans_eq (by field_simp [hv_pos.ne', (by linarith : Pl ≠ 0)]; ring)
  have hlogx : (Real.log x) ^ 7 ≤ (Real.log (N : ℝ)) ^ 7 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log hx_pos hx_N) 7
  have hsum3 : (x / (P₀ : ℝ) + x ^ (19 / 20 : ℝ) + (⌊v ^ (1 / 3 : ℝ)⌋₊ : ℝ) * Real.sqrt x) / v ≤
      4 * (1 / Pl + 1 / Pl ^ (3 / 20 : ℝ)) := by
    rw [add_div, add_div]; linarith [div_le_div_of_nonneg_right hQ_le hv_pos.le,
      show 4 * (1 / Pl + 1 / Pl ^ (3 / 20 : ℝ)) = 4 / Pl + 2 / Pl ^ (3 / 20 : ℝ) +
        2 / Pl ^ (3 / 20 : ℝ) by ring]
  calc _ ≤ (2 : ℝ) ^ 22 * ((x / (P₀ : ℝ) + x ^ (19 / 20 : ℝ) +
          (⌊v ^ (1 / 3 : ℝ)⌋₊ : ℝ) * Real.sqrt x) / v) * (Real.log x) ^ 7 := by
        rw [one_div_mul_eq_div]; exact (div_le_div_of_nonneg_right hbv hv_pos.le).trans_eq (by ring)
    _ ≤ (2 : ℝ) ^ 22 * (4 * (1 / Pl + 1 / Pl ^ (3 / 20 : ℝ))) * (Real.log (N : ℝ)) ^ 7 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum3 (by positivity)) hlogx
          (pow_nonneg (Real.log_nonneg (by linarith)) 7) (by positivity)
    _ = (2 : ℝ) ^ 24 * (Real.log (N : ℝ)) ^ 7 * (1 / Pl + 1 / Pl ^ (3 / 20 : ℝ)) := by ring
private lemma mp_bv_main_err_le {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    let y := Real.log (Real.log (N : ℝ))
    ∑ p ∈ mpPmid N, mpW N p *
      |(∑ r ∈ (Nat.primesLE N).filter (fun r : ℕ ↦ mpGrid N (mpJ0 N p) < (r : ℝ)), (1 / (r : ℝ))) /
        (p.totient : ℝ) - (y - Real.log (Real.log (p : ℝ))) / (p.totient : ℝ)| ≤ 20000 * y ^ 2 := by
  intro y; rcases mp_params hN with ⟨hy200, hNee, _, hlogy_small, _, _, _, _, _, _, _, _, _⟩
  have hPlo_ge3 : (3 : ℝ) ≤ mpPlo N := by linarith [four_lt_mpPlo hN]
  have hpt : ∀ p ∈ mpPmid N,
      |(∑ r ∈ (Nat.primesLE N).filter (fun r : ℕ ↦ mpGrid N (mpJ0 N p) < (r : ℝ)), (1 / (r : ℝ))) -
        (y - Real.log (Real.log (p : ℝ)))| ≤ 48 := fun p hp ↦ by
    rcases mpGrid_mpJ0_bounds hN hp with ⟨hlo, hhi, hleN, _, _⟩
    have hp_gt3 : (3 : ℝ) < (p : ℝ) := lt_of_le_of_lt hPlo_ge3 (mpPlo_lt_mpPmid hp)
    set u := mpGrid N (mpJ0 N p)
    have hu_ge2 : (2 : ℝ) ≤ u :=
      ((by norm_num : (2 : ℝ) ≤ 3 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hp_gt3.le 3)).trans hlo
    have hsub : Nat.primesLE ⌊u⌋₊ ⊆ Nat.primesLE N := fun r hr ↦
      Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hr).1.trans (Nat.floor_le_of_le hleN),
      (Nat.mem_primesLE.mp hr).2⟩
    rw [show (Nat.primesLE N).filter (fun r : ℕ ↦ u < (r : ℝ)) =
        Nat.primesLE N \ Nat.primesLE ⌊u⌋₊ by
      ext r; simp only [mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
      exact ⟨fun ⟨h, hgt⟩ ↦ ⟨h, fun h' ↦ not_lt.mpr ((Nat.le_floor_iff (by linarith)).mp h'.1) hgt⟩,
        fun ⟨h, hnot⟩ ↦ ⟨h, by_contra fun hle ↦ hnot ⟨Nat.le_floor (not_lt.mp hle), h.2⟩⟩⟩,
      sum_sdiff_eq_sub hsub]
    have hm1 := Nat.abs_sum_primesLE_one_div_sub_log_log_le (Q := (N : ℝ)) (by linarith)
    have hm2 := Nat.abs_sum_primesLE_one_div_sub_log_log_le (Q := u) hu_ge2
    rw [Nat.floor_natCast] at hm1
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hll_lo : Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log u) := Real.log_le_log hlogp_pos
      (Real.log_le_log (by linarith) (le_trans (le_self_pow₀ (by linarith) (by decide)) hlo))
    have hll_hi : Real.log (Real.log u) ≤ Real.log (Real.log (p : ℝ)) + 2 :=
      (Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith)
        (hhi.trans (by nlinarith [pow_pos (by linarith : (0 : ℝ) < p) 3] :
          2 * (p : ℝ) ^ 3 ≤ (p : ℝ) ^ 4)))).trans <| by
          rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hlogp_pos.ne']
          linarith [log_four_le_two]
    rw [abs_le] at hm1 hm2 ⊢; exact ⟨by linarith, by linarith⟩
  calc _ ≤ 96 * ∑ p ∈ mpPmid N, mpW N p / (p : ℝ) := by
        rw [mul_sum]; refine sum_le_sum fun p hp ↦ ?_
        have hp_pr := mem_primesIoc_prime hp
        have htot_pos : (0 : ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp_pr.pos
        rw [← sub_div, abs_div, abs_of_pos htot_pos]
        exact (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (hpt p hp) htot_pos.le).trans
          (show 48 / (p.totient : ℝ) ≤ 96 / (p : ℝ) from
            (div_totient_le_two_mul_div hp_pr (by norm_num)).trans_eq (by ring)))
          (twoStepPrimeChainLogWeight_nonneg _ p)).trans_eq (by ring)
    _ ≤ 96 * (1962 * y * Real.log y) :=
        mul_le_mul_of_nonneg_left (sum_mpPmid_mpW_div_le hN) (by norm_num)
    _ ≤ 20000 * y ^ 2 := by nlinarith
private lemma exists_abs_sum_mpPmid_mpW_long_sub_le :
    ∃ C > 0, ∀ N : ℕ, Real.exp (Real.exp 200) < (N : ℝ) →
      let y := Real.log (Real.log (N : ℝ))
      |∑ p ∈ mpPmid N, mpW N p *
          ((∑ r ∈ (Nat.primesCongrOne p (N : ℝ)).filter
              (fun r : ℕ ↦ mpGrid N (mpJ0 N p) < (r : ℝ)), (1 / (r : ℝ))) -
            (y - Real.log (Real.log (p : ℝ))) / (p.totient : ℝ))| ≤ C * y ^ 2 := by
  refine ⟨110000 + (2 : ℝ) ^ 28, by positivity, fun N hN ↦ ?_⟩; intro y
  rcases mp_params hN with ⟨_, hNee, _, hlogy_small, hPlo_ee, hPlo_Phi, _, hPhi3, _, _, _, _, _⟩
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  have hPlo_ge3 : (3 : ℝ) ≤ mpPlo N := by linarith [four_lt_mpPlo hN]
  have hPlo3_lt_N : (mpPlo N) ^ 3 < (N : ℝ) :=
    (pow_lt_pow_left₀ hPlo_Phi (by linarith) (by decide)).trans hPhi3
  let M : ℕ := ⌈y * Real.log (N : ℝ)⌉₊
  have hM_le : (M : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 2 := by
    have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hNee; rw [Real.log_exp] at this
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hy_le : y ≤ Real.log (N : ℝ) := by
      have := Real.add_one_le_exp y; rw [Real.exp_log (by linarith)] at this; linarith
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ y * Real.log (N : ℝ) by positivity)]
  let sh : Finset ℕ → ℕ → Finset ℕ := fun S j ↦
    S.filter (fun r : ℕ ↦ mpGrid N j < (r : ℝ) ∧ (r : ℝ) ≤ mpGrid N (j + 1))
  let Err : ℕ → ℕ → ℝ := fun j p ↦
    Nat.maxPrimeCountingModError (mpGrid N (j + 1)) p + Nat.maxPrimeCountingModError (mpGrid N j) p
  have hv_mono : Monotone (mpGrid N) := fun i j hij ↦
    min_le_min (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by linarith))) (by positivity)) le_rfl
  have hv_ge : ∀ j, (mpPlo N) ^ 3 ≤ mpGrid N j := fun j ↦
    le_min (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))) hPlo3_lt_N.le
  have hexp_step := exp_inv_le_of_two_le (by linarith : 2 ≤ y)
  have hv_step : ∀ j, mpGrid N (j + 1) ≤ Real.exp (1 / y) * mpGrid N j := fun j ↦ by
    dsimp only [mpGrid]; rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    refine min_le_min ?_ (le_mul_of_one_le_left hNR_pos.le (Real.one_le_exp (by positivity)))
    exact le_of_eq (by dsimp only [y]; rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]; ring)
  let tail : Finset ℕ → ℕ → ℝ := fun S p ↦
    ∑ r ∈ S.filter (fun r : ℕ ↦ mpGrid N (mpJ0 N p) < (r : ℝ)), (1 / (r : ℝ))
  have hmain_err := mp_bv_main_err_le hN
  have hshell_diff : ∀ p ∈ mpPmid N,
      |tail (Nat.primesCongrOne p (N : ℝ)) p - tail (Nat.primesLE N) p / (p.totient : ℝ)| ≤
      450 / (p : ℝ) + ∑ j ∈ Ico (mpJ0 N p) M, Err j p / mpGrid N j := fun p hp ↦ by
    rcases mpGrid_mpJ0_bounds hN hp with ⟨_, _, _, hj_le, htop⟩
    have hp_pr := mem_primesIoc_prime hp; have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
    have htot_pos : (0 : ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp_pr.pos
    let Sm := Nat.primesCongrOne p (N : ℝ); let Sa := Nat.primesLE N
    have hSm_eq : tail Sm p = ∑ j ∈ Ico (mpJ0 N p) M, ∑ r ∈ sh Sm j, (1 / (r : ℝ)) := by
      dsimp only [tail]; rw [← sum_filter_Ioc_telescope Sm hv_mono _ hj_le]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext r; simp only [mem_filter, Sm, Nat.mem_primesCongrOne_iff, htop]; tauto
    have hSa_eq : tail Sa p = ∑ j ∈ Ico (mpJ0 N p) M, ∑ r ∈ sh Sa j, (1 / (r : ℝ)) := by
      dsimp only [tail]; rw [← sum_filter_Ioc_telescope Sa hv_mono _ hj_le]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext r; simp only [mem_filter, Sa, Nat.mem_primesLE, htop]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, h3, by exact_mod_cast h1⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    have happrox : ∀ (S : Finset ℕ) (B : ℝ), ∑ r ∈ S, (1 / (r : ℝ)) ≤ B →
        |∑ j ∈ Ico (mpJ0 N p) M, ∑ r ∈ sh S j, (1 / (r : ℝ)) -
          ∑ j ∈ Ico (mpJ0 N p) M, ((sh S j).card : ℝ) / mpGrid N j| ≤ (2 / y) * B :=
      fun S B hSB ↦ by
        simp_rw [show ∀ j, ((sh S j).card : ℝ) / mpGrid N j = ∑ _ ∈ sh S j, (1 / mpGrid N j) from
          fun j ↦ by rw [sum_const, nsmul_eq_mul, mul_one_div]]
        rw [← sum_sub_distrib]; refine (abs_sum_le_sum_abs _ _).trans ?_
        have hpt : ∀ j ∈ Ico (mpJ0 N p) M,
            |∑ r ∈ sh S j, (1 / (r : ℝ)) - ∑ _ ∈ sh S j, (1 / mpGrid N j)| ≤
            ∑ r ∈ sh S j, ((2 / y) * (1 / (r : ℝ))) := fun j _ ↦ by
          rw [← sum_sub_distrib]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr ↦ ?_)
          rcases (mem_filter.mp hr).2 with ⟨hgt, _⟩
          have hvj : 0 < mpGrid N j := lt_of_lt_of_le (by positivity) (hv_ge j)
          have hrp : (0 : ℝ) < r := lt_trans hvj hgt
          rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le hvj hgt.le)), neg_sub,
            show 1 / mpGrid N j - 1 / (r : ℝ) = ((r : ℝ) - mpGrid N j) / ((r : ℝ) * mpGrid N j) by
              field_simp [hvj.ne', hrp.ne']]
          have hnum : (r : ℝ) - mpGrid N j ≤ (2 / y) * mpGrid N j := by
            have := hv_step j; nlinarith [hexp_step.1]
          exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
            (by field_simp [hvj.ne', hrp.ne'])
        calc _ ≤ ∑ j ∈ Ico (mpJ0 N p) M, ∑ r ∈ sh S j, ((2 / y) * (1 / (r : ℝ))) := sum_le_sum hpt
          _ = (2 / y) * ∑ r ∈ S.filter (fun r : ℕ ↦
                mpGrid N (mpJ0 N p) < (r : ℝ) ∧ (r : ℝ) ≤ mpGrid N M), (1 / (r : ℝ)) := by
              rw [← sum_filter_Ioc_telescope S hv_mono (fun r ↦ (2 / y) * (1 / (r : ℝ))) hj_le,
                ← mul_sum]
          _ ≤ (2 / y) * B := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
              (filter_subset _ _) fun _ _ _ ↦ by positivity).trans hSB) (by positivity)
    set Am := ∑ j ∈ Ico (mpJ0 N p) M, ∑ r ∈ sh Sm j, (1 / (r : ℝ))
    set Bm := ∑ j ∈ Ico (mpJ0 N p) M, ((sh Sm j).card : ℝ) / mpGrid N j
    set Aa := ∑ j ∈ Ico (mpJ0 N p) M, ∑ r ∈ sh Sa j, (1 / (r : ℝ))
    set Ba := ∑ j ∈ Ico (mpJ0 N p) M, ((sh Sa j).card : ℝ) / mpGrid N j
    have hAm : |Am - Bm| ≤ 436 / (p : ℝ) := (happrox Sm _
      (sum_inv_primesCongrOne_prime_le hp_pr hNee)).trans_eq
      (by field_simp [(by linarith : y ≠ 0), hpp.ne']; ring)
    have hAa_div : |Aa / (p.totient : ℝ) - Ba / (p.totient : ℝ)| ≤ 14 / (p : ℝ) := by
      have hSa_bd : ∑ r ∈ Sa, (1 / (r : ℝ)) ≤ y + 23 := by
        have hm := (abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le (Q := (N : ℝ))
          (by linarith))).2
        rw [Nat.floor_natCast] at hm; linarith
      have hnum : (2 / y) * (y + 23) ≤ 7 := by
        rw [show (2 / y) * (y + 23) = 2 + 46 / y by field_simp [(by linarith : y ≠ 0)]; ring]
        linarith [(div_le_iff₀ (by linarith : 0 < y)).mpr (by linarith : 46 ≤ 5 * y)]
      rw [← sub_div, abs_div, abs_of_pos htot_pos]
      exact (div_le_div_of_nonneg_right ((happrox Sa _ hSa_bd).trans hnum) htot_pos.le).trans
        ((div_totient_le_two_mul_div hp_pr (by norm_num)).trans_eq (by ring))
    have hbv_j : |Bm - Ba / (p.totient : ℝ)| ≤ ∑ j ∈ Ico (mpJ0 N p) M, Err j p / mpGrid N j := by
      dsimp only [Bm, Ba]; rw [sum_div, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
      have hvj : 0 < mpGrid N j := lt_of_lt_of_le (by positivity) (hv_ge j)
      have hv1_le : mpGrid N (j + 1) ≤ (N : ℝ) := min_le_right _ _
      have hv0_le : mpGrid N j ≤ mpGrid N (j + 1) := hv_mono (Nat.le_succ j)
      have hcm : ((sh Sm j).card : ℝ) = (Nat.primeCountingMod (mpGrid N (j + 1)) p 1 : ℝ) -
          (Nat.primeCountingMod (mpGrid N j) p 1 : ℝ) := by
        rw [Nat.primeCountingMod_one_right, Nat.primeCountingMod_one_right]
        have hsub := Nat.primesCongrOne_mono (n := p) hv0_le
        rw [show sh Sm j = Nat.primesCongrOne p (mpGrid N (j + 1)) \
            Nat.primesCongrOne p (mpGrid N j) by
          ext r; simp only [sh, mem_filter, Finset.mem_sdiff, Sm, Nat.mem_primesCongrOne_iff]
          exact ⟨fun ⟨⟨h1, _, h3⟩, h4, h5⟩ ↦ ⟨⟨h1, h5, h3⟩, fun h ↦ not_lt.mpr h.2.1 h4⟩,
            fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨⟨h1, h2.trans hv1_le, h3⟩,
              by_contra fun hle ↦ h4 ⟨h1, not_lt.mp hle, h3⟩, h2⟩⟩,
          card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
      have hca : ((sh Sa j).card : ℝ) = (Nat.primeCounting ⌊mpGrid N (j + 1)⌋₊ : ℝ) -
          (Nat.primeCounting ⌊mpGrid N j⌋₊ : ℝ) := by
        rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
        have hsub : Nat.primesLE ⌊mpGrid N j⌋₊ ⊆ Nat.primesLE ⌊mpGrid N (j + 1)⌋₊ := fun r hr ↦
          Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hr).1.trans (Nat.floor_mono hv0_le),
            (Nat.mem_primesLE.mp hr).2⟩
        rw [show sh Sa j = Nat.primesLE ⌊mpGrid N (j + 1)⌋₊ \ Nat.primesLE ⌊mpGrid N j⌋₊ by
          ext r; simp only [sh, mem_filter, Finset.mem_sdiff, Sa, Nat.mem_primesLE]
          exact ⟨fun ⟨⟨_, hpr⟩, hgt, hle⟩ ↦ ⟨⟨Nat.le_floor hle, hpr⟩,
              fun h ↦ not_lt.mpr ((Nat.le_floor_iff hvj.le).mp h.1) hgt⟩,
            fun ⟨⟨hle, hpr⟩, hnot⟩ ↦ ⟨⟨hle.trans (Nat.floor_le_of_le hv1_le), hpr⟩,
              by_contra fun h ↦ hnot ⟨Nat.le_floor (not_lt.mp h), hpr⟩,
              (Nat.le_floor_iff (by linarith)).mp hle⟩⟩,
          card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
      rw [hcm, hca, div_div, mul_comm (mpGrid N j), ← div_div, ← sub_div, abs_div, abs_of_pos hvj,
        sub_div, sub_sub_sub_comm]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (_root_.add_le_add
        (Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError _ hp_pr.one_le isCoprime_one_left)
        (Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError _ hp_pr.one_le
          isCoprime_one_left))) hvj.le
    rw [hSm_eq, hSa_eq]
    linarith [abs_sub_le Am Bm (Aa / (p.totient : ℝ)),
      abs_sub_le Bm (Ba / (p.totient : ℝ)) (Aa / (p.totient : ℝ)),
      abs_sub_comm (Ba / (p.totient : ℝ)) (Aa / (p.totient : ℝ)),
      show 436 / (p : ℝ) + 14 / (p : ℝ) = 450 / (p : ℝ) by ring]
  let P₀ : ℕ := ⌊mpPlo N⌋₊; have hP₀_pos : 1 ≤ P₀ := Nat.le_floor (by norm_cast; linarith)
  have hP₀_ge_half : mpPlo N / 2 ≤ (P₀ : ℝ) := by linarith [Nat.lt_floor_add_one (mpPlo N)]
  have hbv_tot : ∑ p ∈ mpPmid N, mpW N p * ∑ j ∈ Ico (mpJ0 N p) M, Err j p / mpGrid N j ≤
      (2 : ℝ) ^ 28 * y ^ 2 := by
    have hErr_nn : ∀ j p, 0 ≤ Err j p := fun j p ↦ _root_.add_nonneg
      (Nat.maxPrimeCountingModError_nonneg _ _) (Nat.maxPrimeCountingModError_nonneg _ _)
    have hswap : ∑ p ∈ mpPmid N, mpW N p * ∑ j ∈ Ico (mpJ0 N p) M, Err j p / mpGrid N j ≤
        (2 * y ^ 2) * ∑ j ∈ range M, (1 / mpGrid N j) *
          ∑ p ∈ (Ioc P₀ ⌊(mpGrid N j) ^ (1 / 3 : ℝ)⌋₊).filter Nat.Prime, Err j p := calc
      _ ≤ (2 * y ^ 2) * ∑ p ∈ mpPmid N, ∑ j ∈ range M,
            if mpJ0 N p ≤ j then Err j p / mpGrid N j else 0 := by
          rw [mul_sum]; refine sum_le_sum fun p _ ↦ ?_
          rw [← sum_filter, show (range M).filter (mpJ0 N p ≤ ·) = Ico (mpJ0 N p) M by
            ext j; simp only [mem_filter, mem_range, mem_Ico]; omega]
          exact mul_le_mul_of_nonneg_right (mpW_le_two_mul_sq N p) (sum_nonneg fun j _ ↦
            div_nonneg (hErr_nn j p) (lt_of_lt_of_le (by positivity) (hv_ge j)).le)
      _ = (2 * y ^ 2) * ∑ j ∈ range M, (1 / mpGrid N j) *
            ∑ p ∈ (mpPmid N).filter (fun p ↦ mpJ0 N p ≤ j), Err j p := by
          congr 1; rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
          rw [mul_sum, ← sum_filter]; exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
              rcases mem_filter.mp hp with ⟨hp_mid, hj_ge⟩
              have hp3_le := (mpGrid_mpJ0_bounds hN hp_mid).1.trans (hv_mono hj_ge)
              have hvj_nn : 0 ≤ mpGrid N j := le_trans (by positivity) (hv_ge j)
              have hp_le : p ≤ ⌊(mpGrid N j) ^ (1 / 3 : ℝ)⌋₊ := Nat.le_floor <|
                le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) <| by
                  rw [← Real.rpow_natCast ((mpGrid N j) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hvj_nn,
                    Nat.cast_ofNat, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
                  exact hp3_le
              exact mem_filter.mpr ⟨mem_Ioc.mpr
                ⟨(Nat.floor_lt (by linarith)).mpr (mpPlo_lt_mpPmid hp_mid), hp_le⟩,
                mem_primesIoc_prime hp_mid⟩)
            fun _ _ _ ↦ hErr_nn j _) (by
              have := lt_of_lt_of_le (by positivity) (hv_ge j); positivity)) (by positivity)
    calc _ ≤ (2 * y ^ 2) * ∑ j ∈ range M, 2 * ((2 : ℝ) ^ 24 * (Real.log (N : ℝ)) ^ 7 *
              (1 / mpPlo N + 1 / (mpPlo N) ^ (3 / 20 : ℝ))) := by
          refine hswap.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (by positivity))
          dsimp only [Err]; rw [sum_add_distrib, mul_add]
          have h1 := mp_bv_shell_one hPlo_ge3 hP₀_pos hP₀_ge_half (hv_ge j)
            (hv_mono (Nat.le_succ j)) ((hv_step j).trans (mul_le_mul_of_nonneg_right hexp_step.2
              (le_trans (by positivity) (hv_ge j)))) (min_le_right _ _)
          have h0 := mp_bv_shell_one hPlo_ge3 hP₀_pos hP₀_ge_half (hv_ge j) le_rfl
            (by linarith [le_trans (by positivity) (hv_ge j)]) (min_le_right _ _)
          linarith
      _ = (2 : ℝ) ^ 26 * y ^ 2 * ((M : ℝ) * (Real.log (N : ℝ)) ^ 7 *
            (1 / mpPlo N + 1 / (mpPlo N) ^ (3 / 20 : ℝ))) := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ (2 : ℝ) ^ 26 * y ^ 2 * (2 * (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 7 *
            (1 / mpPlo N + 1 / (mpPlo N) ^ (3 / 20 : ℝ))) := by gcongr
      _ = (2 : ℝ) ^ 27 * y ^ 2 * ((Real.log (N : ℝ)) ^ 9 / mpPlo N +
            (Real.log (N : ℝ)) ^ 9 / (mpPlo N) ^ (3 / 20 : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ 28 * y ^ 2 := by
          have hadd : (Real.log (N : ℝ)) ^ 9 / mpPlo N +
              (Real.log (N : ℝ)) ^ 9 / (mpPlo N) ^ (3 / 20 : ℝ) ≤ 2 := by linarith
          exact (mul_le_mul_of_nonneg_left hadd (by positivity)).trans_eq (by ring)
  have hdisc_tot : ∑ p ∈ mpPmid N, mpW N p * (450 / (p : ℝ)) ≤ 90000 * y ^ 2 := by
    have h1 : ∑ p ∈ mpPmid N, mpW N p * (450 / (p : ℝ)) =
        450 * ∑ p ∈ mpPmid N, mpW N p / (p : ℝ) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    nlinarith [sum_mpPmid_mpW_div_le hN, show y * Real.log y ≤ y ^ 2 / 10 by nlinarith,
      sq_nonneg y]
  change |∑ p ∈ mpPmid N, mpW N p * (tail (Nat.primesCongrOne p (N : ℝ)) p -
    (y - Real.log (Real.log (p : ℝ))) / (p.totient : ℝ))| ≤ (110000 + (2 : ℝ) ^ 28) * y ^ 2
  calc _ ≤ ∑ p ∈ mpPmid N, |mpW N p * (tail (Nat.primesCongrOne p (N : ℝ)) p -
          (y - Real.log (Real.log (p : ℝ))) / (p.totient : ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ mpPmid N, (mpW N p * |tail (Nat.primesLE N) p / (p.totient : ℝ) -
          (y - Real.log (Real.log (p : ℝ))) / (p.totient : ℝ)| + mpW N p * (450 / (p : ℝ)) +
          mpW N p * ∑ j ∈ Ico (mpJ0 N p) M, Err j p / mpGrid N j) := sum_le_sum fun p hp ↦ by
        rw [abs_mul, abs_of_nonneg (twoStepPrimeChainLogWeight_nonneg _ p)]
        exact (mul_le_mul_of_nonneg_left (by
          linarith [abs_sub_le (tail (Nat.primesCongrOne p (N : ℝ)) p)
            (tail (Nat.primesLE N) p / (p.totient : ℝ))
            ((y - Real.log (Real.log (p : ℝ))) / (p.totient : ℝ)), hshell_diff p hp] :
          |tail (Nat.primesCongrOne p (N : ℝ)) p -
            (y - Real.log (Real.log (p : ℝ))) / (p.totient : ℝ)| ≤
            |tail (Nat.primesLE N) p / (p.totient : ℝ) -
              (y - Real.log (Real.log (p : ℝ))) / (p.totient : ℝ)| +
            450 / (p : ℝ) + ∑ j ∈ Ico (mpJ0 N p) M, Err j p / mpGrid N j)
          (twoStepPrimeChainLogWeight_nonneg _ p)).trans_eq (by ring)
    _ ≤ (110000 + (2 : ℝ) ^ 28) * y ^ 2 := by
        dsimp only at hmain_err; dsimp only [tail, y] at *; simp_rw [sum_add_distrib]; linarith
private lemma abs_sum_primesCongrOne_mpPmid_sub_le {N q : ℕ} {C_sw : ℝ}
    (hN : Real.exp (Real.exp 200) < (N : ℝ)) (hq : q ∈ mpQ N) (hC_sw : 0 < C_sw)
    (hSW : ∀ d : ℕ, 1 ≤ d → ∀ u x : ℝ, 3 ≤ u → u ≤ x → (d : ℝ) ≤ (Real.log u) ^ (1 : ℝ) →
      |∑ p ∈ (Nat.primesCongrOne d x).filter (fun p : ℕ ↦ u < (p : ℝ)), (1 / (p : ℝ)) -
          (Real.log (Real.log x) - Real.log (Real.log u)) / (d.totient : ℝ)| ≤
        C_sw / ((d.totient : ℝ) * (Real.log u) ^ (1 : ℝ))) :
    let y := Real.log (Real.log (N : ℝ))
    |∑ p ∈ (Nat.primesCongrOne q (mpPhi N)).filter (fun p : ℕ ↦ mpPlo N < (p : ℝ)),
        (y - Real.log (Real.log (p : ℝ))) / (p : ℝ) - (y ^ 2 / 2) / (q.totient : ℝ)| ≤
      218 * y / (q : ℝ) + (2 * C_sw + 5 * y * Real.log y) / (q.totient : ℝ) := by
  intro y
  rcases mp_params hN with ⟨hy200, hNee, hlogy1, _, hPlo_ee, hPlo_Phi, hPhi_lt_N, _,
    hy4_Plo, _, _, _, hll_Phi⟩
  have hPlo_ge3 : (3 : ℝ) ≤ mpPlo N := by linarith [four_lt_mpPlo hN]
  have hq_pr := (Nat.mem_primesLE.mp hq).2
  have hq_tot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq_pr.pos
  have hq_le : (q : ℝ) ≤ y ^ 2 := (by exact_mod_cast (Nat.mem_primesLE.mp hq).1 :
    (q : ℝ) ≤ ⌊y ^ 2⌋₊).trans (Nat.floor_le (sq_nonneg y))
  let a : ℝ := 2 * Real.log y; let b : ℝ := y - Real.log y; let m : ℕ := ⌈y⌉₊
  have hm_ge : y ≤ (m : ℝ) := Nat.le_ceil y; have hm_pos : (0 : ℝ) < m := by linarith
  have hm_lt : (m : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  let h : ℝ := (b - a) / (m : ℝ); have hba_pos : 0 < b - a := by dsimp [a, b]; linarith
  have hh_pos : 0 < h := div_pos hba_pos hm_pos
  have hh_le1 : h ≤ 1 := (div_le_one hm_pos).mpr (by dsimp [a, b]; linarith)
  have hmh : (m : ℝ) * h = b - a := mul_div_cancel₀ _ hm_pos.ne'
  let t : ℕ → ℝ := fun j ↦ Real.exp (Real.exp (a + (j : ℝ) * h))
  have ht_mono : Monotone t := fun _ _ hij ↦ Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by gcongr))
  have ht0 : t 0 = mpPlo N := by
    dsimp [t, a]; rw [mpPlo, Nat.cast_zero, zero_mul, add_zero,
      show 2 * Real.log y = Real.log (y ^ 2) by rw [Real.log_pow, Nat.cast_ofNat],
      Real.exp_log (by positivity)]
  have htm : t m = mpPhi N := by
    dsimp [t]; rw [hmh, show a + (b - a) = Real.log (Real.log (mpPhi N)) by dsimp [b]; linarith,
      Real.exp_log (Real.log_pos (by linarith)), Real.exp_log (by linarith)]
  have hll_t : ∀ j, Real.log (Real.log (t j)) = a + (j : ℝ) * h := fun j ↦ by
    dsimp [t]; rw [Real.log_exp, Real.log_exp]
  let S := Nat.primesCongrOne q (mpPhi N)
  let B : ℕ → Finset ℕ := fun j ↦
    (Nat.primesCongrOne q (t (j + 1))).filter (fun p : ℕ ↦ t j < (p : ℝ))
  have htele : ∀ f : ℕ → ℝ, ∑ p ∈ S.filter (fun p : ℕ ↦ mpPlo N < (p : ℝ)), f p =
      ∑ j ∈ range m, ∑ p ∈ B j, f p := fun f ↦ by
    rw [show S.filter (fun p : ℕ ↦ mpPlo N < (p : ℝ)) =
        S.filter (fun p : ℕ ↦ t 0 < (p : ℝ) ∧ (p : ℝ) ≤ t m) by
      ext p; simp only [mem_filter, S, Nat.mem_primesCongrOne_iff, ht0, htm]; tauto,
      sum_filter_Ioc_telescope S ht_mono f (Nat.zero_le m), Nat.Ico_zero_eq_range]
    refine sum_congr rfl fun j hj ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [mem_filter, S, B, Nat.mem_primesCongrOne_iff]
    have hle_Phi : t (j + 1) ≤ mpPhi N := htm ▸ ht_mono (Nat.succ_le_of_lt (mem_range.mp hj))
    exact ⟨fun ⟨⟨h1, _, h3⟩, h4, h5⟩ ↦ ⟨⟨h1, h5, h3⟩, h4⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨⟨h1, h2.trans hle_Phi, h3⟩, h4, h2⟩⟩
  rw [htele]; set S₁ := ∑ j ∈ range m, ∑ p ∈ B j, (y - Real.log (Real.log (p : ℝ))) / (p : ℝ)
  set S₂ := ∑ j ∈ range m, (y - a - (j : ℝ) * h) * ∑ p ∈ B j, (1 / (p : ℝ))
  set S₃ := ∑ j ∈ range m, (y - a - (j : ℝ) * h) * h
  have hdisc : |S₁ - S₂| ≤ 218 * y / (q : ℝ) := by
    dsimp only [S₁, S₂]; rw [← sum_sub_distrib]; refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ j ∈ range m, |∑ p ∈ B j, (y - Real.log (Real.log (p : ℝ))) / (p : ℝ) -
        (y - a - (j : ℝ) * h) * ∑ p ∈ B j, (1 / (p : ℝ))| ≤ ∑ p ∈ B j, (1 / (p : ℝ)) :=
      fun j _ ↦ by
        rw [mul_sum, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
        have ht3 : (3 : ℝ) ≤ t j := hPlo_ge3.trans (ht0 ▸ ht_mono (Nat.zero_le j))
        have hgt := (mem_filter.mp hp).2
        have hle := (Nat.mem_primesCongrOne_iff.mp (mem_filter.mp hp).1).2.1
        have hll_lo : a + (j : ℝ) * h < Real.log (Real.log (p : ℝ)) :=
          hll_t j ▸ Real.log_lt_log (Real.log_pos (by linarith)) (Real.log_lt_log (by linarith) hgt)
        have hll_hi : Real.log (Real.log (p : ℝ)) ≤ a + ((j + 1 : ℕ) : ℝ) * h :=
          hll_t (j + 1) ▸ Real.log_le_log (Real.log_pos (by linarith))
            (Real.log_le_log (by linarith) hle)
        rw [show (y - Real.log (Real.log (p : ℝ))) / (p : ℝ) -
            (y - a - (j : ℝ) * h) * (1 / (p : ℝ)) =
          ((a + (j : ℝ) * h) - Real.log (Real.log (p : ℝ))) * (1 / (p : ℝ)) by ring,
          abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity)]
        have habs : |(a + (j : ℝ) * h) - Real.log (Real.log (p : ℝ))| ≤ 1 := by
          rw [abs_le]; push_cast at hll_hi; exact ⟨by linarith, by linarith⟩
        simpa using mul_le_mul_of_nonneg_right habs (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity)
    exact (((sum_le_sum h1).trans_eq (htele _).symm).trans (sum_le_sum_of_subset_of_nonneg
      ((filter_subset _ _).trans (Nat.primesCongrOne_mono hPhi_lt_N.le))
      fun _ _ _ ↦ by positivity)).trans (sum_inv_primesCongrOne_prime_le hq_pr hNee)
  have hsw_sum : |S₂ - S₃ / (q.totient : ℝ)| ≤ 2 * C_sw / (q.totient : ℝ) := by
    dsimp only [S₂, S₃]; rw [sum_div, ← sum_sub_distrib]; refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ j ∈ range m, |(y - a - (j : ℝ) * h) * ∑ p ∈ B j, (1 / (p : ℝ)) -
        (y - a - (j : ℝ) * h) * h / (q.totient : ℝ)| ≤ C_sw / ((q.totient : ℝ) * y) := fun j hj ↦ by
      have hcoef_nn : 0 ≤ y - a - (j : ℝ) * h := by
        have := (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le : (j : ℝ) ≤ m)
          hh_pos.le).trans_eq hmh; dsimp [a, b] at this ⊢; linarith
      have hcoef_le : y - a - (j : ℝ) * h ≤ y := by dsimp [a]; nlinarith [hh_pos]
      have ht_ge : mpPlo N ≤ t j := ht0 ▸ ht_mono (Nat.zero_le j)
      have hlog_ge : y ^ 2 ≤ Real.log (t j) := by
        simpa [mpPlo, Real.log_exp] using Real.log_le_log (Real.exp_pos _) ht_ge
      have hsw_j := hSW q hq_pr.one_le (t j) (t (j + 1)) (hPlo_ge3.trans ht_ge)
        (ht_mono (Nat.le_succ j)) (by rw [Real.rpow_one]; exact hq_le.trans hlog_ge)
      rw [show Real.log (Real.log (t (j + 1))) - Real.log (Real.log (t j)) = h by
        rw [hll_t, hll_t]; push_cast; ring, Real.rpow_one] at hsw_j
      rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg hcoef_nn]
      exact (mul_le_mul hcoef_le (hsw_j.trans (div_le_div_of_nonneg_left hC_sw.le (by positivity)
        (mul_le_mul_of_nonneg_left hlog_ge hq_tot_pos.le))) (abs_nonneg _) (by linarith)).trans_eq
        (by field_simp [(by linarith : y ≠ 0), hq_tot_pos.ne'])
    exact (((sum_le_sum h1).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) ≤ 2 * y) (by positivity))).trans_eq
      (by field_simp [(by linarith : y ≠ 0), hq_tot_pos.ne'])
  have hap : |S₃ - y ^ 2 / 2| ≤ 5 * y * Real.log y := by
    have hsum_j : ∑ j ∈ range m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      have hc : ((∑ j ∈ range m, j : ℕ) : ℝ) = ((m * (m - 1) / 2 : ℕ) : ℝ) :=
        by exact_mod_cast Finset.sum_range_id m
      rw [Nat.cast_sum, Nat.cast_div (Nat.even_mul_pred_self m).two_dvd (by norm_num), Nat.cast_mul,
        Nat.cast_sub (by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)), Nat.cast_one, Nat.cast_ofNat]
        at hc; exact hc
    have heval : S₃ = (y - a) * (b - a) - (b - a) ^ 2 / 2 + (b - a) * h / 2 := by
      dsimp only [S₃]; simp_rw [show ∀ j : ℕ, (y - a - (j : ℝ) * h) * h =
        (y - a) * h - h ^ 2 * (j : ℝ) from fun _ ↦ by ring]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, hsum_j,
        show (m : ℝ) * ((y - a) * h) - h ^ 2 * ((m : ℝ) * ((m : ℝ) - 1) / 2) =
        (y - a) * ((m : ℝ) * h) - ((m : ℝ) * h) ^ 2 / 2 + ((m : ℝ) * h) * h / 2 by ring, hmh]
    rw [heval, show (y - a) * (b - a) - (b - a) ^ 2 / 2 + (b - a) * h / 2 - y ^ 2 / 2 =
        -2 * y * Real.log y + (3 / 2) * (Real.log y) ^ 2 + (b - a) * h / 2 by dsimp [a, b]; ring,
      abs_le]
    have hbh1 : (b - a) * h ≤ y :=
      (mul_le_of_le_one_right hba_pos.le hh_le1).trans (by dsimp [a, b]; linarith)
    have hls := log_sq_le_two_mul (by linarith : 1 ≤ y)
    have hyl : y ≤ y * Real.log y := le_mul_of_one_le_right (by linarith) hlogy1.le
    have hbh0 := mul_nonneg hba_pos.le hh_pos.le
    exact ⟨by linarith [sq_nonneg (Real.log y)], by linarith⟩
  have hap_q : |S₃ / (q.totient : ℝ) - (y ^ 2 / 2) / (q.totient : ℝ)| ≤
      5 * y * Real.log y / (q.totient : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hq_tot_pos]
    exact div_le_div_of_nonneg_right hap hq_tot_pos.le
  linarith [abs_sub_le S₁ S₂ ((y ^ 2 / 2) / (q.totient : ℝ)),
    abs_sub_le S₂ (S₃ / (q.totient : ℝ)) ((y ^ 2 / 2) / (q.totient : ℝ)),
    show (2 * C_sw + 5 * y * Real.log y) / (q.totient : ℝ) =
      2 * C_sw / (q.totient : ℝ) + 5 * y * Real.log y / (q.totient : ℝ) by ring]
private lemma exists_abs_sum_mpPmid_mpW_main_sub_le :
    ∃ C > 0, ∀ N : ℕ, Real.exp (Real.exp 200) < (N : ℝ) →
      let y := Real.log (Real.log (N : ℝ))
      |∑ p ∈ mpPmid N, mpW N p * ((y - Real.log (Real.log (p : ℝ))) / (p.totient : ℝ)) -
          y ^ 2 * Real.log y| ≤ C * y ^ 2 := by
  obtain ⟨C_sw, hC_sw, hSW⟩ := Nat.exists_abs_sum_inv_primesCongrOne_filter_gt_sub_le 1 1 one_pos
  refine ⟨450 + 36 * C_sw, by positivity, fun N hN ↦ ?_⟩; intro y
  rcases mp_params hN with ⟨_, _, hlogy1, _, hPlo_ee, hPlo_Phi, hPhi_lt_N, _, hy4_Plo, _, _, _, _⟩
  have hPhi_nn : 0 ≤ mpPhi N := (lt_trans (Real.exp_pos _) hPlo_ee |>.trans hPlo_Phi).le
  set T₁ := ∑ p ∈ mpPmid N, mpW N p * ((y - Real.log (Real.log (p : ℝ))) / (p.totient : ℝ))
  set T₂ := ∑ p ∈ mpPmid N, mpW N p * ((y - Real.log (Real.log (p : ℝ))) / (p : ℝ))
  set T₃ := (y ^ 2 / 2) * ∑ q ∈ mpQ N, Real.log (q : ℝ) / (q.totient : ℝ)
  set T₄ := (y ^ 2 / 2) * ∑ q ∈ mpQ N, Real.log (q : ℝ) / (q : ℝ)
  have htot_diff : |T₁ - T₂| ≤ 32 * y ^ 2 := by
    dsimp only [T₁, T₂]; rw [← sum_sub_distrib]; refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ p ∈ mpPmid N,
        |mpW N p * ((y - Real.log (Real.log (p : ℝ))) / (p.totient : ℝ)) -
          mpW N p * ((y - Real.log (Real.log (p : ℝ))) / (p : ℝ))| ≤
        4 * y ^ 3 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := fun p hp ↦ by
      have hp_pr := mem_primesIoc_prime hp; have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
      have hlogp_ge1 : 1 ≤ Real.log (p : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) (lt_trans hPlo_ee (mpPlo_lt_mpPmid hp))
        rw [Real.log_exp] at this; linarith [Real.add_one_le_exp (1 : ℝ)]
      have hll_le : Real.log (Real.log (p : ℝ)) ≤ y := Real.log_le_log (by linarith)
        (Real.log_le_log hpp ((mpPmid_le_mpPhi hp hPhi_nn).trans hPhi_lt_N.le))
      have hll_nn : 0 ≤ Real.log (Real.log (p : ℝ)) := Real.log_nonneg hlogp_ge1
      rcases inv_totient_sub_inv_le hp_pr with ⟨hinv_nn, hinv⟩
      rw [show mpW N p * ((y - Real.log (Real.log (p : ℝ))) / (p.totient : ℝ)) -
          mpW N p * ((y - Real.log (Real.log (p : ℝ))) / (p : ℝ)) =
        mpW N p * (y - Real.log (Real.log (p : ℝ))) * (1 / (p.totient : ℝ) - 1 / (p : ℝ)) by ring,
        abs_of_nonneg (mul_nonneg (mul_nonneg (twoStepPrimeChainLogWeight_nonneg _ p)
          (by linarith)) hinv_nn)]
      calc _ ≤ (2 * y ^ 2) * y * (2 / (p : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul (mpW_le_two_mul_sq N p) (by linarith) (by linarith)
              (by positivity)) hinv hinv_nn (by positivity)
        _ ≤ 4 * y ^ 3 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
            rw [show (2 * y ^ 2) * y * (2 / (p : ℝ) ^ 2) = 4 * y ^ 3 * (1 / (p : ℝ) ^ 2) by ring]
            gcongr
    have hsub_gt : mpPmid N ⊆ (Nat.primesLE N).filter (⌊y ^ 4⌋₊ < ·) := fun p hp ↦
      mem_filter.mpr ⟨primesIoc_subset_primesLE hPhi_lt_N.le hp,
        (Nat.floor_lt (by positivity)).mpr (lt_trans hy4_Plo (mpPlo_lt_mpPmid hp))⟩
    calc _ ≤ 4 * y ^ 3 * ∑ p ∈ (Nat.primesLE N).filter (⌊y ^ 4⌋₊ < ·),
            Real.log (p : ℝ) / (p : ℝ) ^ 2 := (sum_le_sum hpt).trans <| by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub_gt
            fun _ _ _ ↦ div_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)) (by positivity)
      _ ≤ 4 * y ^ 3 * (8 / y ^ 4) :=
          mul_le_mul_of_nonneg_left (sum_prime_gt_log_div_sq_le N (by positivity)) (by positivity)
      _ ≤ 32 * y ^ 2 := by
          rw [show 4 * y ^ 3 * (8 / y ^ 4) = 32 / y by field_simp [(by linarith : y ≠ 0)]; ring,
            div_le_iff₀ (by linarith)]; nlinarith
  have hswap : T₂ = ∑ q ∈ mpQ N, Real.log (q : ℝ) *
      ∑ p ∈ (Nat.primesCongrOne q (mpPhi N)).filter (fun p : ℕ ↦ mpPlo N < (p : ℝ)),
        (y - Real.log (Real.log (p : ℝ))) / (p : ℝ) := by
    dsimp [T₂]; rw [sum_twoStepPrimeChainLogWeight_mul_eq]
    refine sum_congr rfl fun q _ ↦ ?_; congr 1; refine sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [mpPmid, mem_primesIoc_iff, mem_filter, Nat.mem_primesCongrOne_iff_le_floor]
    exact ⟨fun ⟨⟨hp, hgt, hle⟩, hd⟩ ↦ ⟨⟨hp, hle,
        (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hp, hd⟩).modEq⟩, hgt⟩,
      fun ⟨⟨hp, hle, hm⟩, hgt⟩ ↦ ⟨⟨hp, hgt, hle⟩,
        (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
          (Nat.isPrimeCongrOne_iff.mpr ⟨hp, hm⟩)).2⟩⟩
  have hq_tot : ∑ q ∈ mpQ N, Real.log (q : ℝ) / (q.totient : ℝ) ≤ 18 * Real.log y := by
    have h1 := sum_primesLE_log_div_totient_le (by nlinarith : 1 ≤ y ^ 2)
    rw [Real.log_pow, Nat.cast_ofNat] at h1; rw [mpQ]; linarith
  have hq_sum_err : |T₂ - T₃| ≤ (400 + 36 * C_sw) * y ^ 2 := by
    rw [hswap]; dsimp only [T₃]; rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ q ∈ mpQ N, Real.log (q : ℝ) *
            (218 * y / (q : ℝ) + (2 * C_sw + 5 * y * Real.log y) / (q.totient : ℝ)) :=
          sum_le_sum fun q hq ↦ by
            rw [show (y ^ 2 / 2) * (Real.log (q : ℝ) / (q.totient : ℝ)) =
                Real.log (q : ℝ) * ((y ^ 2 / 2) / (q.totient : ℝ)) by ring,
              ← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg q)]
            exact mul_le_mul_of_nonneg_left
              (abs_sum_primesCongrOne_mpPmid_sub_le hN hq hC_sw hSW) (Real.log_natCast_nonneg q)
      _ = 218 * y * (∑ q ∈ mpQ N, Real.log (q : ℝ) / (q : ℝ)) +
          (2 * C_sw + 5 * y * Real.log y) * (∑ q ∈ mpQ N, Real.log (q : ℝ) / (q.totient : ℝ)) := by
          simp_rw [mul_add, sum_add_distrib, mul_sum]
          congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 218 * y * (9 * Real.log y) + (2 * C_sw + 5 * y * Real.log y) * (18 * Real.log y) :=
          _root_.add_le_add (mul_le_mul_of_nonneg_left (sum_mpQ_log_div_le hN) (by positivity))
            (mul_le_mul_of_nonneg_left hq_tot (by positivity))
      _ ≤ (400 + 36 * C_sw) * y ^ 2 := by
          nlinarith [log_sq_le_two_mul (by linarith : 1 ≤ y), sq_nonneg y,
            mul_le_mul_of_nonneg_left (by nlinarith : Real.log y ≤ y ^ 2)
              (show 0 ≤ 36 * C_sw by positivity)]
  have hq_tot_to_q : |T₃ - T₄| ≤ 8 * y ^ 2 := by
    dsimp only [T₃, T₄]; rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    have hsub : |∑ q ∈ mpQ N, (Real.log (q : ℝ) / (q.totient : ℝ) - Real.log (q : ℝ) / (q : ℝ))| ≤
        16 := (abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum fun q hq ↦ by
        rcases inv_totient_sub_inv_le (Nat.mem_primesLE.mp hq).2 with ⟨hnn, hle⟩
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hle (Real.log_natCast_nonneg q))
        rw [show Real.log (q : ℝ) / (q.totient : ℝ) - Real.log (q : ℝ) / (q : ℝ) =
            Real.log (q : ℝ) * (1 / (q.totient : ℝ) - 1 / (q : ℝ)) by ring,
          abs_of_nonneg (mul_nonneg (Real.log_natCast_nonneg q) hnn)]).trans <| by
          rw [show ∑ q ∈ mpQ N, Real.log (q : ℝ) * (2 / (q : ℝ) ^ 2) =
            2 * ∑ q ∈ mpQ N, Real.log (q : ℝ) / (q : ℝ) ^ 2 by
              rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
          have := sum_primesLE_log_div_sq_le ⌊y ^ 2⌋₊; rw [mpQ]; linarith
    linarith [mul_le_mul_of_nonneg_left hsub (show 0 ≤ y ^ 2 / 2 by positivity)]
  have hmert_main : |T₄ - y ^ 2 * Real.log y| ≤ 4 * y ^ 2 := by
    have hm := abs_sum_primesLE_log_div_sub_log_le_of_one_le (by nlinarith : 1 ≤ y ^ 2)
    rw [Real.log_pow, Nat.cast_ofNat] at hm
    rw [show T₄ - y ^ 2 * Real.log y =
      (y ^ 2 / 2) * ((∑ p ∈ Nat.primesLE ⌊y ^ 2⌋₊, Real.log (p : ℝ) / (p : ℝ)) - 2 * Real.log y) by
        dsimp only [T₄, mpQ]; ring, abs_mul, abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ y ^ 2 / 2 by positivity), sq_nonneg y]
  nlinarith [abs_sub_le T₁ T₂ (y ^ 2 * Real.log y), abs_sub_le T₂ T₃ (y ^ 2 * Real.log y),
    abs_sub_le T₃ T₄ (y ^ 2 * Real.log y), sq_nonneg y]
/-- Unconditional asymptotic evaluation of `twoStepPrimeChainMean` at the iterated-logarithmic
cutoffs `Q = primesLE ⌊(log log N)^2⌋₊` and
`P_mid = primesIoc (exp ((log log N)^2)) (N^(1 / log log N))`: there exists `C > 0` such that
`|μ_{Q, P_mid}(N) - (log log N)^2 * log log log N| ≤ C * (log log N)^2` for
`N > exp (exp 200)`. -/
theorem exists_abs_twoStepPrimeChainMean_sub_le :
    ∃ C > 0, ∀ N : ℕ, Real.exp (Real.exp 200) < (N : ℝ) →
      let Q := Nat.primesLE ⌊(Real.log (Real.log (N : ℝ))) ^ 2⌋₊
      let P_mid := primesIoc (Real.exp ((Real.log (Real.log (N : ℝ))) ^ 2))
        ((N : ℝ) ^ (1 / Real.log (Real.log (N : ℝ))))
      |twoStepPrimeChainMean Q P_mid N -
          (Real.log (Real.log (N : ℝ))) ^ 2 * Real.log (Real.log (Real.log (N : ℝ)))| ≤
        C * (Real.log (Real.log (N : ℝ))) ^ 2 := by
  obtain ⟨C_long, hC_long, hlong⟩ := exists_abs_sum_mpPmid_mpW_long_sub_le
  obtain ⟨C_main, hC_main, hmain⟩ := exists_abs_sum_mpPmid_mpW_main_sub_le
  refine ⟨21000000 * Real.exp 6 + 71000 + C_long + C_main, by positivity, fun N hN ↦ ?_⟩
  intro Q P_mid; set y := Real.log (Real.log (N : ℝ)); change |mpMu N - y ^ 2 * Real.log y| ≤ _
  have hflt : ∀ {p : ℕ} {u v : ℝ}, u ≤ v →
      (Nat.primesCongrOne p v).filter (fun r : ℕ ↦ (r : ℝ) ≤ u) = Nat.primesCongrOne p u := by
    intro p u v huv; ext r; simp only [mem_filter, Nat.mem_primesCongrOne_iff]
    exact ⟨fun ⟨⟨h1, _, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2.trans huv, h3⟩, h2⟩⟩
  set S₁ := ∑ p ∈ mpPmid N, mpW N p *
    ∑ r ∈ Nat.primesCongrOne p ((p : ℝ) ^ (3 / 2 : ℝ)), (1 / (r : ℝ))
  set S₂ := ∑ p ∈ mpPmid N, mpW N p *
    ∑ r ∈ (Nat.primesCongrOne p (mpGrid N (mpJ0 N p))).filter
      (fun r : ℕ ↦ (p : ℝ) ^ (3 / 2 : ℝ) < (r : ℝ)), (1 / (r : ℝ))
  set S₃ := ∑ p ∈ mpPmid N, mpW N p *
    ∑ r ∈ (Nat.primesCongrOne p (N : ℝ)).filter
      (fun r : ℕ ↦ mpGrid N (mpJ0 N p) < (r : ℝ)), (1 / (r : ℝ))
  have hsplit : mpMu N = S₁ + S₂ + S₃ := by
    dsimp only; rw [twoStepPrimeChainMean_eq_sum]; dsimp only [S₁, S₂, S₃]
    simp_rw [← sum_add_distrib, ← mul_add]; refine sum_congr rfl fun p hp ↦ ?_; congr 1
    rcases mpGrid_mpJ0_bounds hN hp with ⟨hlo, _, hleN, _, _⟩
    have hle1 : (p : ℝ) ^ (3 / 2 : ℝ) ≤ mpGrid N (mpJ0 N p) :=
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (mem_primesIoc_prime hp).one_le)
        (by norm_num : (3 / 2 : ℝ) ≤ ((3 : ℕ) : ℝ))).trans_eq (Real.rpow_natCast _ 3)).trans hlo
    have hdec1 := (sum_filter_add_sum_filter_not (Nat.primesCongrOne p (N : ℝ))
      (fun r : ℕ ↦ (r : ℝ) ≤ mpGrid N (mpJ0 N p)) (fun r ↦ 1 / (r : ℝ))).symm
    have hdec2 := (sum_filter_add_sum_filter_not (Nat.primesCongrOne p (mpGrid N (mpJ0 N p)))
      (fun r : ℕ ↦ (r : ℝ) ≤ (p : ℝ) ^ (3 / 2 : ℝ)) (fun r ↦ 1 / (r : ℝ))).symm
    simp only [not_le, hflt hleN, hflt hle1] at hdec1 hdec2; linarith
  have h1 : S₁ ≤ 21000000 * Real.exp 6 * y ^ 2 := sum_mpPmid_mpW_short_le hN
  have h2 : S₂ ≤ 71000 * y ^ 2 := (sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Nat.primesCongrOne_mono <|
      (mpGrid_mpJ0_bounds hN hp).2.1.trans <| by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIoc_prime hp).two_le
        nlinarith [pow_pos (by linarith : (0 : ℝ) < p) 3])) fun _ _ _ ↦ by positivity)
    (twoStepPrimeChainLogWeight_nonneg _ p)).trans (sum_mpPmid_mpW_mid_short_le hN)
  have h3 := hlong N hN; have h4 := hmain N hN
  dsimp only at h3 h4; simp_rw [mul_sub, sum_sub_distrib] at h3
  have hnn : 0 ≤ S₁ ∧ 0 ≤ S₂ := by
    constructor <;> exact sum_nonneg fun _ _ ↦
      mul_nonneg (twoStepPrimeChainLogWeight_nonneg _ _) (sum_nonneg fun _ _ ↦ by positivity)
  rw [hsplit]; rw [abs_le] at h3 h4 ⊢; exact ⟨by linarith, by linarith⟩

end PaperLib.ArithmeticFunction
