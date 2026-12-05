module

public import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
public import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder

import PaperLib.NumberTheory.ArithmeticFunction.CarmichaelNormalOrder
import PaperLib.NumberTheory.ArithmeticFunction.IteratedCarmichaelMean
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Iterated Carmichael and Mixed Totient--Carmichael Normal Orders

Unconditional proof of the Martin--Pomerance (2005) normal-order theorem for the iterated
Carmichael function $\lambda(\lambda(n))$ and the Banks--Luca--Saidak--Stănică (2005)
normal orders for the mixed compositions $\varphi \circ \lambda$ and $\lambda \circ \varphi$:
$L^1$ discrepancy between $\log(\varphi(\lambda(n)) / \lambda(\lambda(n)))$ and the two-step
prime-chain model `twoStepPrimeChainSum N n`, Turán--Kubilius + Markov synthesis, and algebraic
deductions via Erdős's normal order and the BLSS divisibility sandwich.

## Main declarations

- `ArithmeticFunction.hasNormalOrder_log_totient_carmichael_div_carmichael_carmichael`
- `ArithmeticFunction.hasNormalOrder_log_div_carmichael_carmichael` (Martin--Pomerance 2005)
- `ArithmeticFunction.isLittleOAlmostAll_log_carmichael_totient_div_carmichael_carmichael`
- `ArithmeticFunction.hasNormalOrder_log_div_carmichael_totient`
- `ArithmeticFunction.hasNormalOrder_log_totient_carmichael_div_carmichael_totient`
-/

public section

open Filter Finset
open scoped Asymptotics Topology

namespace ArithmeticFunction

open PaperLib.ArithmeticFunction

local notation "mpY" => fun N : ℕ ↦ Real.log (Real.log (N : ℝ))
private noncomputable def mpQ (N : ℕ) : Finset ℕ := Nat.primesLE ⌊mpY N ^ 2⌋₊

private noncomputable def mpPlo (N : ℕ) : ℝ := Real.exp (mpY N ^ 2)

private noncomputable def mpPhi (N : ℕ) : ℝ := (N : ℝ) ^ (1 / mpY N)

private noncomputable def mpPmid (N : ℕ) : Finset ℕ := primesIoc (mpPlo N) (mpPhi N)
local notation "mpW" => fun N p ↦ twoStepPrimeChainLogWeight (mpQ N) p
local notation "mpU" => fun N r ↦ twoStepPrimeChainPrimeWeight (mpQ N) (mpPmid N) r
local notation "mpH" => fun N n ↦ twoStepPrimeChainSum (mpQ N) (mpPmid N) N n
local notation "mpMu" => fun N ↦ twoStepPrimeChainMean (mpQ N) (mpPmid N) N

/-! ### Part 1: Parameter, prime-set, and valuation helpers -/

private noncomputable def mpGoodSet (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n ↦ ∀ p ∈ Nat.primesLE N, ⌊mpY N ^ 2⌋₊ < p → ¬ p ^ 2 ∣ n)

private lemma mp_params {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    200 < mpY N ∧ Real.exp (Real.exp 1) < (N : ℝ) ∧ 1 < Real.log (mpY N) ∧
      (Real.log (mpY N)) ^ 2 ≤ 2 * mpY N ∧ Real.exp (Real.exp 1) < mpPlo N ∧
      mpPlo N < mpPhi N ∧ mpPhi N < (N : ℝ) ∧ mpY N ^ 4 < mpPlo N ∧
      Real.log (Real.log (mpPlo N)) = 2 * Real.log (mpY N) ∧
      Real.log (Real.log (mpPhi N)) = mpY N - Real.log (mpY N) ∧ ⌊mpY N ^ 2⌋₊ ≤ N := by
  have hlogN_gt : Real.exp 200 < Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hN
  have hy200 : 200 < mpY N := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlogN_gt
  have hNee : Real.exp (Real.exp 1) < (N : ℝ) :=
    lt_trans (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by norm_num))) hN
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_trans (Real.exp_pos _) hlogN_gt
  have hlogy1 : 1 < Real.log (mpY N) := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (lt_trans (by linarith [Real.exp_one_lt_d9]) hy200)
  have hlog_sq : (Real.log (mpY N)) ^ 2 ≤ 2 * mpY N := by
    have h2 := Real.pow_div_factorial_le_exp (Real.log (mpY N)) (by linarith) 2
    rw [show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat, Real.exp_log (by linarith)] at h2
    linarith
  have hy4_le_logN : mpY N ^ 4 ≤ Real.log (N : ℝ) := by
    have h5 := Real.pow_div_factorial_le_exp (mpY N) (by positivity) 5
    rw [show (5 : ℕ).factorial = 120 by decide, Nat.cast_ofNat, Real.exp_log hlogN_pos] at h5
    exact ((le_div_iff₀ (by norm_num)).mpr
      (by nlinarith [pow_nonneg (by linarith : 0 ≤ mpY N) 4])).trans h5
  have hlog_Phi : Real.log (mpPhi N) = Real.log (N : ℝ) / mpY N := by
    rw [mpPhi, Real.log_rpow hNR_pos]; ring
  have hPlo_lt_Phi : mpPlo N < mpPhi N := by
    rw [mpPlo, mpPhi]
    refine (Real.log_lt_log_iff (Real.exp_pos _) (Real.rpow_pos_of_pos hNR_pos _)).mp ?_
    rw [Real.log_exp, ← mpPhi, hlog_Phi, lt_div_iff₀ (by linarith)]
    nlinarith
  have hPhi_lt_N : mpPhi N < (N : ℝ) := by
    rw [mpPhi]
    refine (Real.log_lt_log_iff (Real.rpow_pos_of_pos hNR_pos _) hNR_pos).mp ?_
    rw [← mpPhi, hlog_Phi, div_lt_iff₀ (by linarith)]; nlinarith
  have hy4_lt_Plo : mpY N ^ 4 < mpPlo N := by
    have h3 := Real.pow_div_factorial_le_exp (mpY N ^ 2) (sq_nonneg _) 3
    rw [show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] at h3
    rw [mpPlo]
    nlinarith [show 6 < mpY N ^ 2 by nlinarith, show 0 < mpY N ^ 4 by positivity,
      show (mpY N ^ 2) ^ 3 = mpY N ^ 2 * mpY N ^ 4 by ring]
  exact ⟨hy200, hNee, hlogy1, hlog_sq,
    by rw [mpPlo]
       exact Real.exp_lt_exp.mpr (by nlinarith [Real.exp_one_lt_d9]),
    hPlo_lt_Phi, hPhi_lt_N, hy4_lt_Plo,
    by rw [mpPlo, Real.log_exp, Real.log_pow, Nat.cast_ofNat],
    by rw [hlog_Phi, Real.log_div hlogN_pos.ne' (by linarith)],
    Nat.floor_le_of_le (by nlinarith [show (1 : ℝ) ≤ mpY N ^ 2 by nlinarith])⟩

private lemma card_dvd_Icc_le {N d : ℕ} (hd : 1 ≤ d) :
    (((Icc 1 N).filter (d ∣ ·)).card : ℝ) ≤ (N : ℝ) / d := by
  simpa [Nat.floor_natCast] using Nat.card_filter_dvd_Icc_le hd (Nat.cast_nonneg N)

private lemma sum_sum_mul_comm {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ)
    (g : κ → ℝ) : ∑ a ∈ s, ∑ b ∈ t, f a b * g b = ∑ b ∈ t, g b * ∑ a ∈ s, f a b := by
  rw [sum_comm]; exact sum_congr rfl fun b _ ↦ by
    rw [mul_sum]; exact sum_congr rfl fun a _ ↦ mul_comm _ _

private lemma mem_primesCongrOne_of_dvd_sub_one {N d r : ℕ} (hr : r.Prime) (hle : r ≤ N)
    (hd : d ∣ r - 1) : r ∈ Nat.primesCongrOne d (N : ℝ) :=
  Nat.mem_primesCongrOne_iff.mpr
    ⟨hr, by exact_mod_cast hle, (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hr, hd⟩).modEq⟩

private lemma primesLE_floor_filter_dvd_sub_one_eq {x : ℝ} (d : ℕ) :
    (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ d ∣ p - 1) = Nat.primesCongrOne d x := by
  ext p; rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesCongrOne_iff_le_floor]
  exact ⟨fun ⟨⟨hle, hpr⟩, hd⟩ ↦ ⟨hpr, hle,
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hd⟩).modEq⟩,
    fun ⟨hpr, hle, hm⟩ ↦ ⟨⟨hle, hpr⟩, (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
      (Nat.isPrimeCongrOne_iff.mpr ⟨hpr, hm⟩)).2⟩⟩

private lemma primeFactors_eq_primesLE_filter_dvd {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    m.primeFactors = (Nat.primesLE N).filter (· ∣ m) := by
  ext p; simp only [Nat.mem_primeFactors, mem_filter, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, hd, _⟩ ↦ ⟨⟨(Nat.le_of_dvd hm1 hd).trans hmN, hp⟩, hd⟩,
    fun ⟨⟨_, hp⟩, hd⟩ ↦ ⟨hp, hd, by omega⟩⟩

private lemma factorization_le_log_two_succ {m N q : ℕ} (hm : m ≠ 0) (hmN : m ≤ N) (hq : q.Prime) :
    m.factorization q ≤ Nat.log 2 N + 1 :=
  (Nat.le_log_of_pow_le Nat.one_lt_two <| (Nat.pow_le_pow_left hq.two_le _).trans
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd m q)).trans hmN)).trans (Nat.le_succ _)

private lemma factorization_sub_one_eq_sum_Icc_dvd {m q K : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hK : m.factorization q ≤ K) :
    ((m.factorization q - 1 : ℕ) : ℝ) = ∑ α ∈ Icc 2 K, if q ^ α ∣ m then (1 : ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hfilt : (Icc 2 K).filter (fun α ↦ q ^ α ∣ m) = Icc 2 (m.factorization q) := by
    ext α; simp only [mem_filter, mem_Icc, hq.pow_dvd_iff_le_factorization hm]
    exact ⟨fun ⟨⟨h2, _⟩, l⟩ ↦ ⟨h2, l⟩, fun ⟨h2, l⟩ ↦ ⟨⟨h2, l.trans hK⟩, l⟩⟩
  rw [hfilt, Nat.card_Icc, show m.factorization q + 1 - 2 = m.factorization q - 1 by omega]

private lemma sum_Icc_one_div_pow_le {q : ℕ} (hq : q.Prime) (a K : ℕ) :
    ∑ α ∈ Icc a K, (1 / (q : ℝ)) ^ α ≤ 2 / (q : ℝ) ^ a := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hne : (1 / (q : ℝ)) ≠ 1 := by rw [one_div, inv_ne_one]; linarith
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]; simp_rw [pow_add, ← mul_sum, geom_sum_eq hne]
  have hgeom : ((1 / (q : ℝ)) ^ (Order.succ K - a) - 1) / (1 / (q : ℝ) - 1) ≤ 2 := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact (div_le_div₀ zero_le_one
      (by linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / q by positivity) (Order.succ K - a)])
      (by norm_num) (by linarith [one_div_le_one_div_of_le zero_lt_two hq2] :
        (1 / 2 : ℝ) ≤ 1 - 1 / q)).trans_eq (by norm_num)
  exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by rw [one_div_pow]; ring)

private lemma sum_prime_gt_inv_sq_le (N : ℕ) {z : ℝ} (hz : 0 < z) :
    ∑ p ∈ (Nat.primesLE N).filter (⌊z⌋₊ < ·), (1 / (p : ℝ) ^ 2) ≤ 16 / z := by
  refine le_trans (b := 2 * ∑ p ∈ (Nat.primesLE N).filter (⌊z⌋₊ < ·),
      Real.log (p : ℝ) / (p : ℝ) ^ 2) ?_
    ((mul_le_mul_of_nonneg_left (sum_prime_gt_log_div_sq_le N hz) zero_le_two).trans_eq (by ring))
  rw [mul_sum]; refine sum_le_sum fun p hp ↦ ?_
  have hlogp : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := Real.half_le_log_two.trans
    (Real.log_le_log two_pos
      (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le))
  exact (div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * Real.log (p : ℝ))
    (sq_nonneg _)).trans_eq (by ring)

private lemma sum_Icc_card_primeFactors_congrOne_sub_one_le {N p : ℕ} (hp : p.Prime)
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ n ∈ Icc 1 N, (((n.primeFactors.filter (fun r ↦ p ∣ r - 1)).card - 1 : ℕ) : ℝ) ≤
      47524 * (N : ℝ) * mpY N ^ 2 / (p : ℝ) ^ 2 := by
  let Pp := Nat.primesCongrOne p (N : ℝ)
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  have hn_pair : ∀ n ∈ Icc 1 N,
      (((n.primeFactors.filter (fun r ↦ p ∣ r - 1)).card - 1 : ℕ) : ℝ) ≤
        ∑ r₁ ∈ Pp, ∑ r₂ ∈ Pp.filter (r₁ < ·), if r₁ * r₂ ∣ n then (1 : ℝ) else 0 := fun n hn ↦ by
    rcases mem_Icc.mp hn with ⟨hn1, hnN⟩; set sn := n.primeFactors.filter (fun r ↦ p ∣ r - 1)
    have hsn_sub : sn ⊆ Pp := fun r hr ↦ let ⟨hpf, hd⟩ := mem_filter.mp hr
      mem_primesCongrOne_of_dvd_sub_one (Nat.prime_of_mem_primeFactors hpf)
        ((Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hpf)).trans hnN) hd
    refine (Nat.card_sub_one_le_sum_ordered_pairs sn).trans <|
      (sum_le_sum fun r₁ hr₁ ↦ (sum_le_sum (f := fun _ ↦ (1 : ℝ)) fun r₂ hr₂ ↦ by
        rcases mem_filter.mp hr₂ with ⟨hr₂s, hlt⟩
        have h1 := (mem_filter.mp hr₁).1; have h2 := (mem_filter.mp hr₂s).1
        simp [((Nat.coprime_primes (Nat.prime_of_mem_primeFactors h1)
          (Nat.prime_of_mem_primeFactors h2)).mpr hlt.ne).mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors h1) (Nat.dvd_of_mem_primeFactors h2)]).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsn_sub)
          fun _ _ _ ↦ by split_ifs <;> positivity)).trans
      (sum_le_sum_of_subset_of_nonneg hsn_sub
        fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  calc _ ≤ ∑ r₁ ∈ Pp, ∑ r₂ ∈ Pp.filter (r₁ < ·),
          ∑ n ∈ Icc 1 N, (if r₁ * r₂ ∣ n then (1 : ℝ) else 0) :=
        (sum_le_sum hn_pair).trans_eq (by rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm)
    _ ≤ (N : ℝ) * (∑ r ∈ Pp, 1 / (r : ℝ)) ^ 2 := by
        rw [sq, sum_mul_sum, mul_sum]; refine sum_le_sum fun r₁ hr₁ ↦ ?_; rw [mul_sum]
        refine (sum_le_sum fun r₂ hr₂ ↦ ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact (card_dvd_Icc_le (Nat.mul_pos (Nat.mem_primesCongrOne_iff.mp hr₁).1.pos
          (Nat.mem_primesCongrOne_iff.mp (mem_filter.mp hr₂).1).1.pos)).trans_eq
          (by push_cast; ring)
    _ ≤ 47524 * (N : ℝ) * mpY N ^ 2 / (p : ℝ) ^ 2 := (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity)
          (by simpa [Pp, pow_one] using sum_inv_primesCongrOne_prime_pow_le hp le_rfl hNee) 2)
        hNR_pos.le).trans_eq (by ring)

/-! ### Part 2: $L^1$ discrepancy bounds for $\log(\varphi(\lambda(n)) / \lambda(\lambda(n)))$ -/

private lemma sum_Icc_carmichael_factorization_sub_one_le {N q : ℕ} (hqp : q.Prime)
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ n ∈ Icc 1 N, (((carmichael n).factorization q - 1 : ℕ) : ℝ) ≤
      440 * (N : ℝ) * mpY N / (q : ℝ) ^ 2 := by
  let K : ℕ := Nat.log 2 N + 1; have hy1 := Real.one_lt_log_log_of_exp_exp_lt hNee
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  have hrew : ∑ n ∈ Icc 1 N, (((carmichael n).factorization q - 1 : ℕ) : ℝ) =
      ∑ α ∈ Icc 2 K, (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) := by
    calc ∑ n ∈ Icc 1 N, (((carmichael n).factorization q - 1 : ℕ) : ℝ)
        = ∑ n ∈ Icc 1 N, ∑ α ∈ Icc 2 K, if q ^ α ∣ carmichael n then (1 : ℝ) else 0 :=
          sum_congr rfl fun n hn ↦ by
            rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
            have hc0 : carmichael n ≠ 0 := carmichael_ne_zero (by omega)
            exact factorization_sub_one_eq_sum_Icc_dvd hc0 hqp (factorization_le_log_two_succ hc0
              ((carmichael_le_totient n).trans ((Nat.totient_le n).trans hnN)) hqp)
      _ = ∑ α ∈ Icc 2 K, (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) := by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hrew]
  refine le_trans (b := (220 * mpY N * (N : ℝ)) * ∑ α ∈ Icc 2 K, (1 / (q : ℝ)) ^ α) ?_
    ((mul_le_mul_of_nonneg_left (sum_Icc_one_div_pow_le hqp 2 K) (by positivity)).trans_eq
      (by ring))
  rw [mul_sum]; refine sum_le_sum fun α hα ↦ (card_filter_pow_dvd_carmichael_le hqp
    (by have := (mem_Icc.mp hα).1; omega) hNee).trans_eq (by rw [Nat.cast_pow, one_div_pow])

private lemma sum_Icc_carmichael_sub_one_factorization_sub_one_le {N q : ℕ} (hqp : q.Prime)
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ n ∈ Icc 1 N,
        ∑ p ∈ (carmichael n).primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ) ≤
      95920 * (N : ℝ) * mpY N ^ 2 / (q : ℝ) ^ 2 := by
  let K : ℕ := Nat.log 2 N + 1; have hy1 := Real.one_lt_log_log_of_exp_exp_lt hNee
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  have hrew : ∑ n ∈ Icc 1 N,
        ∑ p ∈ (carmichael n).primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ) =
      ∑ α ∈ Icc 2 K, ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ),
        (((Icc 1 N).filter (fun n ↦ p ∣ carmichael n)).card : ℝ) := by
    calc ∑ n ∈ Icc 1 N,
          ∑ p ∈ (carmichael n).primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ)
        = ∑ n ∈ Icc 1 N, ∑ p ∈ Nat.primesLE N, ∑ α ∈ Icc 2 K,
            if q ^ α ∣ p - 1 ∧ p ∣ carmichael n then (1 : ℝ) else 0 :=
          sum_congr rfl fun n hn ↦ by
            rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
            rw [primeFactors_eq_primesLE_filter_dvd (carmichael_pos (by omega))
              ((carmichael_le_totient n).trans ((Nat.totient_le n).trans hnN)), sum_filter]
            refine sum_congr rfl fun p hp ↦ ?_; rcases Nat.mem_primesLE.mp hp with ⟨hpN, hpr⟩
            by_cases hpd : p ∣ carmichael n
            · have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hpr.one_lt
              simp only [hpd, ↓reduceIte, and_true]
              exact factorization_sub_one_eq_sum_Icc_dvd hp1 hqp
                (factorization_le_log_two_succ hp1 ((Nat.sub_le p 1).trans hpN) hqp)
            · simp [hpd]
      _ = ∑ α ∈ Icc 2 K, ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ),
            (((Icc 1 N).filter (fun n ↦ p ∣ carmichael n)).card : ℝ) := by
          rw [sum_comm]; simp_rw [sum_comm (s := Icc 1 N)]; rw [sum_comm]
          refine sum_congr rfl fun α _ ↦ ?_
          rw [← primesLE_floor_filter_dvd_sub_one_eq (x := (N : ℝ)), Nat.floor_natCast, sum_filter]
          refine sum_congr rfl fun p _ ↦ ?_
          by_cases hqa : q ^ α ∣ p - 1
          · simp only [hqa, true_and, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          · simp [hqa]
  rw [hrew]
  refine le_trans (b := (220 * mpY N * (N : ℝ) * (218 * mpY N)) *
      ∑ α ∈ Icc 2 K, (1 / (q : ℝ)) ^ α) ?_
    ((mul_le_mul_of_nonneg_left (sum_Icc_one_div_pow_le hqp 2 K) (by positivity)).trans_eq
      (by ring))
  rw [mul_sum]; refine sum_le_sum fun α hα ↦ ?_
  have hα1 : 1 ≤ α := by have := (mem_Icc.mp hα).1; omega
  refine le_trans (b := (220 * mpY N * (N : ℝ)) *
      ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ), (1 / (p : ℝ))) ?_
    ((mul_le_mul_of_nonneg_left (sum_inv_primesCongrOne_prime_pow_le hqp hα1 hNee)
      (by positivity)).trans_eq (by rw [Nat.cast_pow, one_div_pow]; ring))
  rw [mul_sum]; exact sum_le_sum fun p hp ↦ by
    simpa [pow_one] using card_filter_pow_dvd_carmichael_le
      (Nat.mem_primesCongrOne_iff.mp hp).1 le_rfl hNee

private lemma sum_good_card_carmichael_congrOne_sub_one_le {N q : ℕ}
    (hN : Real.exp (Real.exp 200) < (N : ℝ)) (hqp : q.Prime) (hq_gt : ⌊mpY N ^ 2⌋₊ < q) :
    ∑ n ∈ mpGoodSet N,
        ((((carmichael n).primeFactors.filter (fun p ↦ q ∣ p - 1)).card - 1 : ℕ) : ℝ) ≤
      2280000000 * (N : ℝ) * mpY N ^ 4 / (q : ℝ) ^ 2 := by
  let Pq := Nat.primesCongrOne q (N : ℝ)
  rcases mp_params hN with ⟨hy200, hNee, _, _, _, _, _, _, _, _, _⟩
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  let pv : ℕ → ℕ → ℕ → ℝ := fun p₁ p₂ n ↦
    (∑ r ∈ Nat.primesCongrOne (p₁ * p₂) (N : ℝ), if r ∣ n then (1 : ℝ) else 0) +
      ∑ r₁ ∈ Nat.primesCongrOne p₁ (N : ℝ),
        ∑ r₂ ∈ Nat.primesCongrOne p₂ (N : ℝ), if r₁ * r₂ ∣ n then (1 : ℝ) else 0
  have hpv_nn : ∀ p₁ p₂ n, 0 ≤ pv p₁ p₂ n := fun _ _ _ ↦
    add_nonneg (sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hpair : ∀ n ∈ mpGoodSet N,
      ((((carmichael n).primeFactors.filter (fun p ↦ q ∣ p - 1)).card - 1 : ℕ) : ℝ) ≤
        ∑ p₁ ∈ Pq, ∑ p₂ ∈ Pq.filter (p₁ < ·), pv p₁ p₂ n := fun n hn ↦ by
    rcases mem_filter.mp hn with ⟨hnI, hgood⟩; rcases mem_Icc.mp hnI with ⟨hn1, hnN⟩
    have hn0 : n ≠ 0 := by omega
    have hc1 : 1 ≤ carmichael n := carmichael_pos hn0
    have hcN : carmichael n ≤ N := (carmichael_le_totient n).trans ((Nat.totient_le n).trans hnN)
    set sn := (carmichael n).primeFactors.filter (fun p ↦ q ∣ p - 1)
    have hsn_sub : sn ⊆ Pq := fun p hp ↦ let ⟨hpf, hd⟩ := mem_filter.mp hp
      mem_primesCongrOne_of_dvd_sub_one (Nat.prime_of_mem_primeFactors hpf)
        ((Nat.le_of_dvd hc1 (Nat.dvd_of_mem_primeFactors hpf)).trans hcN) hd
    have h_ex : ∀ p ∈ sn, ∃ r ∈ n.primeFactors, p ∣ r - 1 := fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpf, hqp1⟩
      have hpr := Nat.prime_of_mem_primeFactors hpf; have hpd := Nat.dvd_of_mem_primeFactors hpf
      exact ((prime_dvd_carmichael_iff hn0 hpr).mp hpd).resolve_left
        (hgood p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hc1 hpd).trans hcN, hpr⟩)
          (lt_trans hq_gt (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hqp1⟩).lt))
    refine (Nat.card_sub_one_le_sum_ordered_pairs sn).trans <|
      (sum_le_sum fun p₁ hp₁ ↦ (sum_le_sum (f := fun _ ↦ (1 : ℝ)) fun p₂ hp₂ ↦ ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsn_sub)
          fun _ _ _ ↦ hpv_nn _ _ _)).trans
      (sum_le_sum_of_subset_of_nonneg hsn_sub fun _ _ _ ↦ sum_nonneg fun _ _ ↦ hpv_nn _ _ _)
    rcases mem_filter.mp hp₂ with ⟨hp₂s, hlt⟩
    obtain ⟨r₁, hr₁, hp₁r₁⟩ := h_ex p₁ hp₁; obtain ⟨r₂, hr₂, hp₂r₂⟩ := h_ex p₂ hp₂s
    have hr₁_m : ∀ {d}, d ∣ r₁ - 1 → r₁ ∈ Nat.primesCongrOne d (N : ℝ) := fun hd ↦
      mem_primesCongrOne_of_dvd_sub_one (Nat.prime_of_mem_primeFactors hr₁)
        ((Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hr₁)).trans hnN) hd
    dsimp only [pv]
    by_cases hrr : r₁ = r₂
    · subst hrr
      refine le_add_of_le_of_nonneg ?_
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
      simpa [Nat.dvd_of_mem_primeFactors hr₁] using single_le_sum
        (f := fun r ↦ if r ∣ n then (1 : ℝ) else 0) (fun _ _ ↦ by split_ifs <;> positivity)
        (hr₁_m (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.mp hp₁).1)
          (Nat.prime_of_mem_primeFactors (mem_filter.mp hp₂s).1)).mpr hlt.ne).mul_dvd_of_dvd_of_dvd
            hp₁r₁ hp₂r₂))
    · have hmul_d : r₁ * r₂ ∣ n := ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr₁)
        (Nat.prime_of_mem_primeFactors hr₂)).mpr hrr).mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors hr₁) (Nat.dvd_of_mem_primeFactors hr₂)
      refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) ?_
      have hinner : (1 : ℝ) ≤ ∑ r₂' ∈ Nat.primesCongrOne p₂ (N : ℝ),
          if r₁ * r₂' ∣ n then (1 : ℝ) else 0 := by
        simpa [hmul_d] using single_le_sum (f := fun r₂' ↦ if r₁ * r₂' ∣ n then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> positivity)
          (mem_primesCongrOne_of_dvd_sub_one (Nat.prime_of_mem_primeFactors hr₂)
            ((Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hr₂)).trans hnN) hp₂r₂)
      exact hinner.trans (single_le_sum (f := fun r₁' ↦ ∑ r₂' ∈ Nat.primesCongrOne p₂ (N : ℝ),
          if r₁' * r₂' ∣ n then (1 : ℝ) else 0)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (hr₁_m hp₁r₁))
  have hdvd_le : ∀ {d : ℕ}, 1 ≤ d →
      (∑ n ∈ mpGoodSet N, if d ∣ n then (1 : ℝ) else 0) ≤ (N : ℝ) / (d : ℝ) := fun hd ↦ by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ ↦ by split_ifs <;> positivity).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; exact card_dvd_Icc_le hd
  have hht : ∀ {p : ℕ}, p.Prime → (p : ℝ) / 2 ≤ (p.totient : ℝ) := fun {p} hp ↦ by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le]
  have hterm : ∀ p₁ ∈ Pq, ∀ p₂ ∈ Pq.filter (p₁ < ·), ∑ n ∈ mpGoodSet N, pv p₁ p₂ n ≤
      (436 * mpY N + 47524 * mpY N ^ 2) * (N : ℝ) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) :=
    fun p₁ hp₁ p₂ hp₂ ↦ by
      rcases mem_filter.mp hp₂ with ⟨hp₂q, hlt⟩
      have hp₁_pr := (Nat.mem_primesCongrOne_iff.mp hp₁).1
      have hp₂_pr := (Nat.mem_primesCongrOne_iff.mp hp₂q).1
      dsimp only [pv]; rw [sum_add_distrib]
      have hA : ∑ n ∈ mpGoodSet N, ∑ r ∈ Nat.primesCongrOne (p₁ * p₂) (N : ℝ),
            (if r ∣ n then (1 : ℝ) else 0) ≤ 436 * mpY N * (N : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) := by
        rw [sum_comm]
        have htmul : ((p₁ : ℝ) * (p₂ : ℝ)) / 4 ≤ ((p₁ * p₂).totient : ℝ) := by
          rw [Nat.totient_mul ((Nat.coprime_primes hp₁_pr hp₂_pr).mpr hlt.ne), Nat.cast_mul]
          linarith [mul_le_mul (hht hp₁_pr) (hht hp₂_pr) (by positivity) (by positivity)]
        have hp₁_pos : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp₁_pr.pos
        have hp₂_pos : (0 : ℝ) < p₂ := Nat.cast_pos.mpr hp₂_pr.pos
        refine le_trans (b := (N : ℝ) *
            ∑ r ∈ Nat.primesCongrOne (p₁ * p₂) (N : ℝ), (1 / (r : ℝ))) ?_
          ((mul_le_mul_of_nonneg_left ((Nat.sum_inv_primesCongrOne_le (Nat.mul_pos hp₁_pr.pos
            hp₂_pr.pos) hNee).trans (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) htmul) (by norm_num)))
            hNR_pos.le).trans_eq (by field_simp [hp₁_pos.ne', hp₂_pos.ne']; ring))
        rw [mul_sum]; exact sum_le_sum fun r hr ↦
          (hdvd_le (Nat.mem_primesCongrOne_iff.mp hr).1.one_le).trans_eq (by ring)
      have hB : ∑ n ∈ mpGoodSet N, ∑ r₁ ∈ Nat.primesCongrOne p₁ (N : ℝ),
            ∑ r₂ ∈ Nat.primesCongrOne p₂ (N : ℝ), (if r₁ * r₂ ∣ n then (1 : ℝ) else 0) ≤
          47524 * mpY N ^ 2 * (N : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) := by
        rw [sum_comm]; simp_rw [sum_comm (s := mpGoodSet N)]
        refine le_trans (b := (N : ℝ) * ((∑ r₁ ∈ Nat.primesCongrOne p₁ (N : ℝ), (1 / (r₁ : ℝ))) *
            (∑ r₂ ∈ Nat.primesCongrOne p₂ (N : ℝ), (1 / (r₂ : ℝ))))) ?_
          ((mul_le_mul_of_nonneg_left (mul_le_mul
            (by simpa [pow_one] using sum_inv_primesCongrOne_prime_pow_le hp₁_pr le_rfl hNee)
            (by simpa [pow_one] using sum_inv_primesCongrOne_prime_pow_le hp₂_pr le_rfl hNee)
            (sum_nonneg fun _ _ ↦ by positivity) (by positivity)) hNR_pos.le).trans_eq (by ring))
        rw [sum_mul_sum, mul_sum]; refine sum_le_sum fun r₁ hr₁ ↦ ?_; rw [mul_sum]
        exact sum_le_sum fun r₂ hr₂ ↦ (hdvd_le (Nat.mul_pos (Nat.mem_primesCongrOne_iff.mp
          hr₁).1.pos (Nat.mem_primesCongrOne_iff.mp hr₂).1.pos)).trans_eq (by push_cast; ring)
      linarith [show (436 * mpY N + 47524 * mpY N ^ 2) * (N : ℝ) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) =
        436 * mpY N * (N : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) +
        47524 * mpY N ^ 2 * (N : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) by ring]
  calc _ ≤ ∑ p₁ ∈ Pq, ∑ p₂ ∈ Pq.filter (p₁ < ·), ∑ n ∈ mpGoodSet N, pv p₁ p₂ n :=
        (sum_le_sum hpair).trans_eq (by rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm)
    _ ≤ ((436 * mpY N + 47524 * mpY N ^ 2) * (N : ℝ)) * (∑ p ∈ Pq, (1 / (p : ℝ))) ^ 2 := by
        rw [sq (∑ p ∈ Pq, (1 / (p : ℝ))), sum_mul_sum, mul_sum]
        refine sum_le_sum fun p₁ hp₁ ↦ ?_; rw [mul_sum]
        exact (sum_le_sum fun p₂ hp₂ ↦ (hterm p₁ hp₁ p₂ hp₂).trans_eq (by ring)).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)
    _ ≤ ((436 * mpY N + 47524 * mpY N ^ 2) * (N : ℝ)) * (218 * mpY N / (q : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity)
          (by simpa [Pq, pow_one] using sum_inv_primesCongrOne_prime_pow_le hqp le_rfl hNee) 2)
          (by positivity)
    _ ≤ 2280000000 * (N : ℝ) * mpY N ^ 4 / (q : ℝ) ^ 2 := by
        rw [show ((436 * mpY N + 47524 * mpY N ^ 2) * (N : ℝ)) * (218 * mpY N / (q : ℝ)) ^ 2 =
          (20720464 * (N : ℝ) * mpY N ^ 3 + 2258530576 * (N : ℝ) * mpY N ^ 4) / (q : ℝ) ^ 2 by ring]
        exact div_le_div_of_nonneg_right
          (by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ mpY N) (by decide : 3 ≤ 4),
            pow_nonneg (by linarith : 0 ≤ mpY N) 4]) (sq_nonneg _)

private lemma sum_good_large_primes_totient_carmichael_le {N : ℕ}
    (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    ∑ n ∈ mpGoodSet N, ∑ q ∈ (Nat.primesLE N).filter (⌊mpY N ^ 2⌋₊ < ·),
        (((carmichael n).totient.factorization q -
          (carmichael (carmichael n)).factorization q : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      18300000000 * (N : ℝ) * mpY N ^ 2 := by
  let Q_gt := (Nat.primesLE N).filter (⌊mpY N ^ 2⌋₊ < ·)
  rcases mp_params hN with ⟨hy200, hNee, _, _, _, _, _, _, _, _, _⟩
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  have hG_sub : mpGoodSet N ⊆ Icc 1 N := filter_subset _ _
  have hq_avg : ∀ q ∈ Q_gt, ∑ n ∈ mpGoodSet N, (((carmichael n).totient.factorization q -
        (carmichael (carmichael n)).factorization q : ℕ) : ℝ) ≤
      2287500000 * (N : ℝ) * mpY N ^ 4 / (q : ℝ) ^ 2 := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqP, hq_gt⟩
    have hqp : q.Prime := (Nat.mem_primesLE.mp hqP).2
    have hq_ne2 : q ≠ 2 := by
      have : 2 ≤ ⌊mpY N ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith); omega
    have hy14 : mpY N ≤ mpY N ^ 4 := by
      simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ mpY N) (by decide : 1 ≤ 4)
    have hy24 : mpY N ^ 2 ≤ mpY N ^ 4 :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ mpY N) (by decide)
    have hpt : ∀ n ∈ mpGoodSet N, (((carmichael n).totient.factorization q -
          (carmichael (carmichael n)).factorization q : ℕ) : ℝ) ≤
        (((carmichael n).factorization q - 1 : ℕ) : ℝ) +
          (∑ p ∈ (carmichael n).primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ)) +
          ((((carmichael n).primeFactors.filter (fun p ↦ q ∣ p - 1)).card - 1 : ℕ) : ℝ) :=
      fun n hn ↦ by
        have hle := factorization_totient_sub_carmichael_le
          (carmichael_ne_zero (Nat.pos_iff_ne_zero.mp (mem_Icc.mp (hG_sub hn)).1)) hqp
        simp only [hq_ne2, ↓reduceIte, zero_add] at hle; exact_mod_cast hle
    have hs := sum_le_sum hpt; simp only [sum_add_distrib] at hs
    have ht1 : _ ≤ 440 * (N : ℝ) * mpY N ^ 4 / (q : ℝ) ^ 2 :=
      ((sum_le_sum_of_subset_of_nonneg hG_sub fun _ _ _ ↦ Nat.cast_nonneg _).trans
        (sum_Icc_carmichael_factorization_sub_one_le hqp hNee)).trans
        (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _))
    have ht2 : _ ≤ 95920 * (N : ℝ) * mpY N ^ 4 / (q : ℝ) ^ 2 :=
      ((sum_le_sum_of_subset_of_nonneg hG_sub fun _ _ _ ↦
          sum_nonneg fun _ _ ↦ Nat.cast_nonneg _).trans
        (sum_Icc_carmichael_sub_one_factorization_sub_one_le hqp hNee)).trans
        (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _))
    have ht3 := sum_good_card_carmichael_congrOne_sub_one_le hN hqp hq_gt
    refine le_trans (b := (440 + 95920 + 2280000000) * (N : ℝ) * mpY N ^ 4 / (q : ℝ) ^ 2) ?_
      (div_le_div_of_nonneg_right (by nlinarith [pow_nonneg (by linarith : 0 ≤ mpY N) 4])
        (sq_nonneg _))
    linarith [show (440 + 95920 + 2280000000) * (N : ℝ) * mpY N ^ 4 / (q : ℝ) ^ 2 =
      440 * (N : ℝ) * mpY N ^ 4 / (q : ℝ) ^ 2 + 95920 * (N : ℝ) * mpY N ^ 4 / (q : ℝ) ^ 2 +
      2280000000 * (N : ℝ) * mpY N ^ 4 / (q : ℝ) ^ 2 by ring]
  rw [sum_sum_mul_comm]
  refine le_trans (b := (2287500000 * (N : ℝ) * mpY N ^ 4) *
      ∑ q ∈ Q_gt, Real.log (q : ℝ) / (q : ℝ) ^ 2) ?_
    ((mul_le_mul_of_nonneg_left (sum_prime_gt_log_div_sq_le N (sq_pos_of_pos (by linarith)))
      (by positivity)).trans_eq (by field_simp [(by linarith : mpY N ≠ 0)]; ring))
  rw [mul_sum]; exact sum_le_sum fun q hq ↦
    (mul_le_mul_of_nonneg_left (hq_avg q hq) (Real.log_natCast_nonneg q)).trans_eq (by ring)

private lemma sum_Icc_primes_dvd_carmichael_mpW_bound {N : ℕ}
    (hN : Real.exp (Real.exp 200) < (N : ℝ)) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {C : ℝ} (hC : 0 ≤ C)
    (hbt : ∀ q ∈ mpQ N, ∑ p ∈ S with q ∣ p - 1, (1 / (p : ℝ)) ≤
      C * Real.log (mpY N) / (q.totient : ℝ)) :
    ∑ n ∈ Icc 1 N, ∑ p ∈ S with p ∣ carmichael n, mpW N p ≤
      7920 * C * (N : ℝ) * mpY N ^ 2 := by
  rcases mp_params hN with ⟨hy200, hNee, hlogy1, hlog_sq, _, _, _, _, _, _, _⟩
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  have hswap : ∑ n ∈ Icc 1 N, ∑ p ∈ S with p ∣ carmichael n, mpW N p =
      ∑ p ∈ S, mpW N p * (((Icc 1 N).filter (fun n ↦ p ∣ carmichael n)).card : ℝ) := by
    simp_rw [sum_filter (s := S)]; rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hrew : ∑ p ∈ S, mpW N p / (p : ℝ) =
      ∑ q ∈ mpQ N, Real.log (q : ℝ) * ∑ p ∈ S with q ∣ p - 1, (1 / (p : ℝ)) := by
    rw [show ∑ p ∈ S, mpW N p / (p : ℝ) = ∑ p ∈ S, mpW N p * (1 / (p : ℝ)) from
      sum_congr rfl fun _ _ ↦ div_eq_mul_one_div _ _]
    exact sum_twoStepPrimeChainLogWeight_mul_eq (mpQ N) S _
  have hsum_q : ∑ q ∈ mpQ N, Real.log (q : ℝ) / (q.totient : ℝ) ≤ 18 * Real.log (mpY N) := by
    rw [mpQ]
    have h := sum_primesLE_log_div_totient_le (by nlinarith : (1 : ℝ) ≤ mpY N ^ 2)
    rw [Real.log_pow, Nat.cast_ofNat] at h; linarith
  calc _ ≤ (220 * mpY N * (N : ℝ)) * ∑ p ∈ S, mpW N p / (p : ℝ) := by
        rw [hswap, mul_sum]; refine sum_le_sum fun p hp ↦ ?_
        have hc := card_filter_pow_dvd_carmichael_le (hS p hp) le_rfl hNee; rw [pow_one] at hc
        exact (mul_le_mul_of_nonneg_left hc
          (twoStepPrimeChainLogWeight_nonneg _ p)).trans_eq (by ring)
    _ ≤ (220 * mpY N * (N : ℝ)) * (C * Real.log (mpY N) * (18 * Real.log (mpY N))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity); rw [hrew]
        refine le_trans (b := (C * Real.log (mpY N)) *
            ∑ q ∈ mpQ N, Real.log (q : ℝ) / (q.totient : ℝ)) ?_
          (mul_le_mul_of_nonneg_left hsum_q (by positivity))
        rw [mul_sum]; exact sum_le_sum fun q hq ↦ (mul_le_mul_of_nonneg_left (hbt q hq)
          (Real.log_natCast_nonneg q)).trans_eq (by ring)
    _ ≤ 7920 * C * (N : ℝ) * mpY N ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left
          (by nlinarith : mpY N * (Real.log (mpY N)) ^ 2 ≤ 2 * mpY N ^ 2)
          (by positivity : 0 ≤ 3960 * C * (N : ℝ))
        linarith [show 220 * mpY N * (N : ℝ) * (C * Real.log (mpY N) * (18 * Real.log (mpY N))) =
          3960 * C * (N : ℝ) * (mpY N * (Real.log (mpY N)) ^ 2) by ring]

private lemma sum_Icc_overlap_error_le {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    ∑ n ∈ Icc 1 N, ∑ p ∈ mpPmid N,
        (((n.primeFactors.filter (fun r ↦ p ∣ r - 1)).card - 1 : ℕ) : ℝ) * mpW N p ≤
      1520768 * (N : ℝ) * mpY N ^ 2 := by
  rcases mp_params hN with ⟨hy200, hNee, _, _, hPlo_ee, _, hPhi_lt_N, hy4_Plo, _, _, _⟩
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  have hPlo_pos : 0 < mpPlo N := lt_trans (Real.exp_pos _) hPlo_ee
  have hW_le : ∀ p : ℕ, mpW N p ≤ 2 * mpY N ^ 2 := fun p ↦
    (twoStepPrimeChainLogWeight_le_sum_log (mpQ N) p).trans
      (Nat.sum_primesLE_log_le_two_mul (sq_nonneg _))
  have hinv_sq : ∑ p ∈ mpPmid N, (1 / (p : ℝ) ^ 2) ≤ 16 / mpPlo N :=
    (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
      exact mem_filter.mpr ⟨primesIoc_subset_primesLE (a := mpPlo N) hPhi_lt_N.le hp,
        (Nat.floor_lt hPlo_pos.le).mpr (mem_primesIoc_iff.mp hp).2.1⟩)
      fun _ _ _ ↦ by positivity).trans (sum_prime_gt_inv_sq_le N hPlo_pos)
  rw [sum_sum_mul_comm]
  refine le_trans (b := 1520768 * (N : ℝ) * (mpY N ^ 4 / mpPlo N)) ?_ (by
    have hratio : mpY N ^ 4 / mpPlo N ≤ 1 := (div_le_one hPlo_pos).mpr hy4_Plo.le
    nlinarith [show (1 : ℝ) ≤ mpY N ^ 2 by nlinarith])
  refine le_trans (b := (2 * mpY N ^ 2 * (47524 * (N : ℝ) * mpY N ^ 2)) *
      ∑ p ∈ mpPmid N, (1 / (p : ℝ) ^ 2)) ?_
    ((mul_le_mul_of_nonneg_left hinv_sq (by positivity)).trans_eq (by ring))
  rw [mul_sum]; exact sum_le_sum fun p hp ↦
    (mul_le_mul (hW_le p) (sum_Icc_card_primeFactors_congrOne_sub_one_le
      (mem_primesIoc_prime hp) hNee) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (by positivity)).trans_eq (by ring)

private lemma sum_primesLE_split_mpPmid {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ))
    (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE N, f p =
      (∑ p ∈ Nat.primesLE ⌊mpPlo N⌋₊, f p) + (∑ p ∈ mpPmid N, f p) +
        ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ mpPhi N < (p : ℝ)), f p := by
  rcases mp_params hN with ⟨_, _, _, _, hPlo_ee, hPlo_Phi, hPhi_lt_N, _, _, _, _⟩
  have hPlo_nn : 0 ≤ mpPlo N := (lt_trans (Real.exp_pos _) hPlo_ee).le
  have hfilt : ∀ {M : ℕ} {x : ℝ}, 0 ≤ x → ⌊x⌋₊ ≤ M →
      (Nat.primesLE M).filter (fun p : ℕ ↦ (p : ℝ) ≤ x) = Nat.primesLE ⌊x⌋₊ := fun hx hM ↦ by
    ext p; simp only [mem_filter, Nat.mem_primesLE, ← Nat.le_floor_iff hx]
    exact ⟨fun ⟨⟨_, r⟩, l⟩ ↦ ⟨l, r⟩, fun ⟨l, r⟩ ↦ ⟨⟨l.trans hM, r⟩, l⟩⟩
  rw [← sum_filter_add_sum_filter_not (Nat.primesLE N) (fun p : ℕ ↦ (p : ℝ) ≤ mpPhi N),
    hfilt (hPlo_nn.trans hPlo_Phi.le) (Nat.floor_le_of_le hPhi_lt_N.le),
    show (Nat.primesLE N).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ mpPhi N) =
      (Nat.primesLE N).filter (fun p : ℕ ↦ mpPhi N < (p : ℝ)) by ext p; simp [not_le],
    ← sum_filter_add_sum_filter_not (Nat.primesLE ⌊mpPhi N⌋₊) (fun p : ℕ ↦ (p : ℝ) ≤ mpPlo N),
    hfilt hPlo_nn (Nat.floor_mono hPlo_Phi.le),
    show (Nat.primesLE ⌊mpPhi N⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ mpPlo N) = mpPmid N by
      ext p; simp only [mpPmid, mem_primesIoc_iff, mem_filter, Nat.mem_primesLE, not_le]; tauto]

private lemma sum_good_abs_discrepancy_le {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    ∑ n ∈ mpGoodSet N,
        |Real.log (((carmichael n).totient : ℝ) / (carmichael (carmichael n) : ℝ)) - mpH N n| ≤
      18305350000 * (N : ℝ) * mpY N ^ 2 := by
  rcases mp_params hN with
    ⟨hy200, hNee, hlogy1, _, hPlo_ee, hPlo_Phi, hPhi_lt_N, hy4_Plo, hll_Plo, hll_Phi, hy2_le_N⟩
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  have hsub_le : ∀ {g : ℕ → ℝ}, (∀ n, 0 ≤ g n) →
      ∑ n ∈ mpGoodSet N, g n ≤ ∑ n ∈ Icc 1 N, g n := fun hg ↦
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ ↦ hg n
  let Q_gt := (Nat.primesLE N).filter (⌊mpY N ^ 2⌋₊ < ·)
  let P_hi := (Nat.primesLE N).filter (fun p : ℕ ↦ mpPhi N < (p : ℝ))
  let R : ℕ → ℝ := fun n ↦
    ∑ q ∈ mpQ N, (((carmichael n).factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ)
  let L : ℕ → ℝ := fun n ↦
    ∑ q ∈ mpQ N, ((carmichael (carmichael n)).factorization q : ℝ) * Real.log (q : ℝ)
  let H₂ : ℕ → ℝ := fun n ↦ ∑ q ∈ mpQ N,
    (∑ p ∈ (carmichael n).primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ)) * Real.log (q : ℝ)
  let F_gt : ℕ → ℝ := fun n ↦ ∑ q ∈ Q_gt, (((carmichael n).totient.factorization q -
    (carmichael (carmichael n)).factorization q : ℕ) : ℝ) * Real.log (q : ℝ)
  let D_lo : ℕ → ℝ := fun n ↦ ∑ p ∈ Nat.primesLE ⌊mpPlo N⌋₊ with p ∣ carmichael n, mpW N p
  let D_hi : ℕ → ℝ := fun n ↦ ∑ p ∈ P_hi with p ∣ carmichael n, mpW N p
  let D_ov : ℕ → ℝ := fun n ↦ ∑ p ∈ mpPmid N,
    (((n.primeFactors.filter (fun r ↦ p ∣ r - 1)).card - 1 : ℕ) : ℝ) * mpW N p
  have hlog_nn : ∀ {s : Finset ℕ} (f : ℕ → ℕ), 0 ≤ ∑ q ∈ s, (f q : ℝ) * Real.log (q : ℝ) :=
    fun _ ↦ sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have hH₂_nn : ∀ n, 0 ≤ H₂ n := fun _ ↦ sum_nonneg fun q _ ↦
    mul_nonneg (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have hW_nn : ∀ {S : Finset ℕ}, 0 ≤ ∑ p ∈ S, mpW N p :=
    sum_nonneg fun p _ ↦ twoStepPrimeChainLogWeight_nonneg _ p
  have hov_nn : ∀ n, 0 ≤ D_ov n := fun _ ↦
    sum_nonneg fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (twoStepPrimeChainLogWeight_nonneg _ p)
  have hpt : ∀ n ∈ mpGoodSet N,
      |Real.log (((carmichael n).totient : ℝ) / (carmichael (carmichael n) : ℝ)) - mpH N n| ≤
        R n + L n + H₂ n + F_gt n + D_lo n + D_hi n + D_ov n := fun n hn ↦ by
    rcases mem_filter.mp hn with ⟨hnI, hgood⟩; rcases mem_Icc.mp hnI with ⟨hn1, hnN⟩
    have hn0 : n ≠ 0 := by omega
    set m : ℕ := carmichael n; have hm1 : 1 ≤ m := carmichael_pos hn0
    have hm0 : m ≠ 0 := by omega
    have hmN : m ≤ N := (carmichael_le_totient n).trans ((Nat.totient_le n).trans hnN)
    have hφm0 : m.totient ≠ 0 := (Nat.totient_pos.mpr hm1).ne'
    have htot_eq : Real.log ((m.totient : ℝ) / (carmichael m : ℝ)) =
        (∑ q ∈ mpQ N, ((m.totient.factorization q - (carmichael m).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ)) + F_gt n := by
      rw [log_totient_div_carmichael_eq_sum_primeFactors hm0,
        sum_subset (fun q hq ↦ Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hφm0) (Nat.dvd_of_mem_primeFactors hq)).trans
            ((Nat.totient_le m).trans hmN), Nat.prime_of_mem_primeFactors hq⟩) fun q _ hnot ↦ by
          rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization m.totient ▸ hnot),
            Nat.zero_sub, Nat.cast_zero, zero_mul],
        ← sum_filter_add_sum_filter_not (Nat.primesLE N) (· ≤ ⌊mpY N ^ 2⌋₊)]
      congr 1
      · congr 1; rw [mpQ]; ext q
        simp only [mem_filter, Nat.mem_primesLE]
        exact ⟨fun ⟨⟨_, p⟩, l⟩ ↦ ⟨l, p⟩, fun ⟨l, p⟩ ↦ ⟨⟨l.trans hy2_le_N, p⟩, l⟩⟩
      · congr 1; ext q; simp only [Q_gt, mem_filter, not_le]
    let W₁ : ℝ := ∑ p ∈ Nat.primesLE N with p ∣ m, mpW N p
    have hsmall_eq : (∑ q ∈ mpQ N,
        ((m.totient.factorization q - (carmichael m).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ)) = R n + H₂ n + W₁ - L n := by
      refine (sum_congr (g := fun q ↦ ((m.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ) +
          (∑ p ∈ m.primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ)) * Real.log (q : ℝ) +
          (∑ p ∈ m.primeFactors, if q ∣ p - 1 then Real.log (q : ℝ) else 0) -
          ((carmichael m).factorization q : ℝ) * Real.log (q : ℝ)) rfl fun q hq ↦ ?_).trans ?_
      · have hqp := (Nat.mem_primesLE.mp (by dsimp [mpQ] at hq; exact hq)).2
        have hle := (Nat.factorization_le_iff_dvd (carmichael_ne_zero hm0) hφm0).mpr
          (carmichael_dvd_totient m) q
        have hsplit : ∑ p ∈ m.primeFactors, ((p - 1).factorization q : ℝ) * Real.log (q : ℝ) =
            (∑ p ∈ m.primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ)) * Real.log (q : ℝ) +
              ∑ p ∈ m.primeFactors, if q ∣ p - 1 then Real.log (q : ℝ) else 0 := by
          rw [sum_mul, ← sum_add_distrib]; refine sum_congr rfl fun p hp ↦ ?_
          have hiff : q ∣ p - 1 ↔ 1 ≤ (p - 1).factorization q := by
            simpa [pow_one] using hqp.pow_dvd_iff_le_factorization
              (Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt) (k := 1)
          by_cases hqd : q ∣ p - 1
          · simp only [hqd, ↓reduceIte]; rw [Nat.cast_sub (hiff.mp hqd), Nat.cast_one]; ring
          · have h0 : (p - 1).factorization q = 0 := by have := mt hiff.mpr hqd; omega
            simp [hqd, h0]
        rw [Nat.cast_sub hle, Nat.factorization_totient hm0 q, Nat.cast_add, Nat.cast_sum,
          sub_mul, add_mul, sum_mul, hsplit]; ring
      · rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib]; congr 1; congr 1
        change ∑ q ∈ mpQ N, ∑ p ∈ m.primeFactors, (if q ∣ p - 1 then Real.log (q : ℝ) else 0) =
          ∑ p ∈ (Nat.primesLE N).filter (· ∣ m), mpW N p
        rw [← primeFactors_eq_primesLE_filter_dvd hm1 hmN]
        have h := (sum_twoStepPrimeChainLogWeight_mul_eq (mpQ N) m.primeFactors fun _ ↦ 1).symm
        simp only [mul_sum, sum_filter, mul_ite, mul_one, mul_zero] at h; exact h
    have hW₁_eq : W₁ = mpH N n - D_ov n + D_lo n + D_hi n := by
      have hmid_eq : (∑ p ∈ mpPmid N, if p ∣ m then mpW N p else 0) = mpH N n - D_ov n := by
        dsimp only [D_ov]
        rw [twoStepPrimeChainSum_eq_sum_primeFactors (mpQ N) (mpPmid N) hn1 hnN,
          ← sum_sub_distrib]
        refine sum_congr rfl fun p hp ↦ ?_
        have hp_gt_Plo : mpPlo N < (p : ℝ) := (mem_primesIoc_iff.mp hp).2.1
        have hnsq : ¬ p ^ 2 ∣ n :=
          hgood p (primesIoc_subset_primesLE (a := mpPlo N) hPhi_lt_N.le hp) (by
            have : (1 : ℝ) ≤ mpY N ^ 2 := by nlinarith
            exact_mod_cast (Nat.floor_le (sq_nonneg _)).trans_lt
              (by nlinarith : mpY N ^ 2 < (p : ℝ)))
        set c : ℕ := (n.primeFactors.filter (fun r ↦ p ∣ r - 1)).card
        have hpm_iff : p ∣ m ↔ 1 ≤ c := by
          rw [prime_dvd_carmichael_iff hn0 (mem_primesIoc_prime hp),
            or_iff_right hnsq, show (∃ r ∈ n.primeFactors, p ∣ r - 1) ↔
              (n.primeFactors.filter (fun r ↦ p ∣ r - 1)).Nonempty by simp [Finset.Nonempty],
            ← Finset.card_pos]; omega
        by_cases hpm : p ∣ m
        · simp only [hpm, ↓reduceIte]; rw [Nat.cast_sub (hpm_iff.mp hpm), Nat.cast_one]; ring
        · have hc0 : c = 0 := by have := mt hpm_iff.mpr hpm; omega
          simp [hpm, hc0]
      rw [show W₁ = ∑ p ∈ Nat.primesLE N, if p ∣ m then mpW N p else 0 from sum_filter _ _,
        show D_lo n = ∑ p ∈ Nat.primesLE ⌊mpPlo N⌋₊, if p ∣ m then mpW N p else 0 from
          sum_filter _ _,
        show D_hi n = ∑ p ∈ P_hi, if p ∣ m then mpW N p else 0 from sum_filter _ _,
        sum_primesLE_split_mpPmid hN (fun p ↦ if p ∣ m then mpW N p else 0), hmid_eq]; ring
    have hnn1 : 0 ≤ R n + H₂ n + F_gt n + D_lo n + D_hi n := by
      linarith [hlog_nn (s := mpQ N) (fun q ↦ (carmichael n).factorization q - 1), hH₂_nn n,
        hlog_nn (s := Q_gt) (fun q ↦ (carmichael n).totient.factorization q -
          (carmichael (carmichael n)).factorization q),
        hW_nn (S := (Nat.primesLE ⌊mpPlo N⌋₊).filter (· ∣ carmichael n)),
        hW_nn (S := P_hi.filter (· ∣ carmichael n))]
    have hnn2 : 0 ≤ L n + D_ov n := add_nonneg
      (hlog_nn (s := mpQ N) (fun q ↦ (carmichael (carmichael n)).factorization q)) (hov_nn n)
    rw [show Real.log ((m.totient : ℝ) / (carmichael m : ℝ)) - mpH N n =
      (R n + H₂ n + F_gt n + D_lo n + D_hi n) + (-(L n + D_ov n)) by
      rw [htot_eq, hsmall_eq, hW₁_eq]; ring]
    have htri := abs_add_le (R n + H₂ n + F_gt n + D_lo n + D_hi n) (-(L n + D_ov n))
    rw [abs_neg, abs_of_nonneg hnn1, abs_of_nonneg hnn2] at htri; linarith
  have hR : ∑ n ∈ mpGoodSet N, R n ≤ 886 * (N : ℝ) * mpY N ^ 2 :=
    ((hsub_le fun _ ↦ hlog_nn _).trans <| sum_le_sum fun n _ ↦ by
      rw [mpQ]
      exact sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le _ 1) (Real.log_natCast_nonneg q)).trans <|
      (Nat.sum_Icc_valuation_small_primes_le (N := N) (z := mpY N ^ 2) (C_tail := 220 * mpY N)
        (by nlinarith) (by positivity) carmichael
        (fun n hn ↦ carmichael_ne_zero (Nat.pos_iff_ne_zero.mp (mem_Icc.mp hn).1))
        (fun n hn ↦ (carmichael_le_totient n).trans ((Nat.totient_le n).trans (mem_Icc.mp hn).2))
        (fun q hqp α hα _ ↦ card_filter_pow_dvd_carmichael_le hqp hα hNee)).trans (by
          rw [show (6 + 4 * (220 * mpY N) / mpY N ^ 2) * (N : ℝ) * mpY N ^ 2 =
            6 * (N : ℝ) * mpY N ^ 2 + 880 * (N : ℝ) * mpY N by
            field_simp [(by linarith : mpY N ≠ 0)]; ring]
          nlinarith [show mpY N ≤ mpY N ^ 2 by nlinarith])
  have hL : ∑ n ∈ mpGoodSet N, L n ≤ 190550 * (N : ℝ) * mpY N ^ 2 := by
    have h2 := Nat.sum_Icc_valuation_small_primes_le (N := N) (z := mpY N ^ 2)
      (C_tail := 47636 * mpY N ^ 2) (by nlinarith) (by positivity)
      (fun n ↦ carmichael (carmichael n))
      (fun n hn ↦ carmichael_ne_zero (carmichael_ne_zero
        (Nat.pos_iff_ne_zero.mp (mem_Icc.mp hn).1)))
      (fun n hn ↦ (carmichael_le_totient _).trans ((Nat.totient_le _).trans
        ((carmichael_le_totient n).trans ((Nat.totient_le n).trans (mem_Icc.mp hn).2))))
      (fun q hqp α _ _ ↦ (by simpa [Nat.floor_natCast] using
        Nat.card_filter_pow_dvd_carmichael_carmichael_le (α := α) hqp hNee :
        (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael (carmichael n))).card : ℝ) ≤
          47636 * ((N : ℝ) * mpY N ^ 2 / ((q ^ α : ℕ) : ℝ))).trans_eq (by ring))
    refine (hsub_le fun _ ↦ hlog_nn _).trans ?_
    dsimp only [L]
    rw [mpQ]
    exact h2.trans_eq (by field_simp [(by linarith : mpY N ≠ 0)]; ring)
  have hH₂ : ∑ n ∈ mpGoodSet N, H₂ n ≤ 767360 * (N : ℝ) * mpY N ^ 2 := by
    refine (hsub_le hH₂_nn).trans ?_; dsimp only [H₂]; rw [sum_sum_mul_comm]
    refine le_trans (b := (95920 * (N : ℝ) * mpY N ^ 2) *
        ∑ q ∈ mpQ N, Real.log (q : ℝ) / (q : ℝ) ^ 2) ?_
      ((mul_le_mul_of_nonneg_left
        (show ∑ q ∈ mpQ N, Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤ 8 from by
          rw [mpQ]; exact sum_primesLE_log_div_sq_le ⌊mpY N ^ 2⌋₊)
        (by positivity)).trans_eq (by ring))
    rw [mul_sum]; exact sum_le_sum fun q hq ↦ (mul_le_mul_of_nonneg_left
      (sum_Icc_carmichael_sub_one_factorization_sub_one_le
        (Nat.mem_primesLE.mp (by dsimp [mpQ] at hq; exact hq)).2 hNee)
      (Real.log_natCast_nonneg q)).trans_eq (by ring)
  have hlo : ∑ n ∈ mpGoodSet N, D_lo n ≤ 1726560 * (N : ℝ) * mpY N ^ 2 :=
    (hsub_le fun _ ↦ hW_nn).trans <| (sum_Icc_primes_dvd_carmichael_mpW_bound hN _
      (fun _ hp ↦ (Nat.mem_primesLE.mp hp).2) (by norm_num : (0 : ℝ) ≤ 218) fun q hq ↦ by
        rw [primesLE_floor_filter_dvd_sub_one_eq]
        have hbt := Nat.sum_inv_primesCongrOne_le
          (Nat.mem_primesLE.mp (by dsimp [mpQ] at hq; exact hq)).2.one_le hPlo_ee
        rw [hll_Plo] at hbt; exact hbt.trans_eq (by ring)).trans_eq (by ring)
  have hhi : ∑ n ∈ mpGoodSet N, D_hi n ≤ 1140480 * (N : ℝ) * mpY N ^ 2 :=
    (hsub_le fun _ ↦ hW_nn).trans <| (sum_Icc_primes_dvd_carmichael_mpW_bound hN P_hi
      (fun _ hp ↦ (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2) (by norm_num : (0 : ℝ) ≤ 144)
      fun q hq ↦ by
        have hq_mem := Nat.mem_primesLE.mp (by dsimp [mpQ] at hq; exact hq)
        have hq_le : (q : ℝ) ≤ mpY N ^ 2 :=
          (by exact_mod_cast hq_mem.1 : (q : ℝ) ≤ ⌊mpY N ^ 2⌋₊).trans (Nat.floor_le (sq_nonneg _))
        rw [show P_hi.filter (fun p ↦ q ∣ p - 1) =
            (Nat.primesCongrOne q (N : ℝ)).filter (fun p : ℕ ↦ mpPhi N < (p : ℝ)) by
          rw [← primesLE_floor_filter_dvd_sub_one_eq (x := (N : ℝ)), Nat.floor_natCast]
          ext p; simp only [P_hi, mem_filter]; tauto]
        have hbt := Nat.sum_inv_primesCongrOne_filter_gt_le hq_mem.2.one_le
          (by linarith [Real.add_one_le_exp (1 : ℝ), Real.add_one_le_exp (Real.exp 1)])
          (((pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le 2).trans_eq (by ring)).trans
            (hy4_Plo.trans hPlo_Phi).le) hPhi_lt_N.le
        rw [hll_Phi] at hbt
        exact hbt.trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))).trans_eq
          (by ring)
  have hF := sum_good_large_primes_totient_carmichael_le hN
  have hov := (hsub_le hov_nn).trans (sum_Icc_overlap_error_le hN)
  have hs := sum_le_sum hpt; simp only [sum_add_distrib] at hs; nlinarith [sq_nonneg (mpY N)]

private lemma card_compl_mpGoodSet_le {N : ℕ} (hN : Real.exp (Real.exp 200) < (N : ℝ)) :
    (((Icc 1 N).filter (· ∉ mpGoodSet N)).card : ℝ) ≤ 16 * (N : ℝ) / mpY N ^ 2 := by
  rcases mp_params hN with ⟨hy200, hNee, _, _, _, _, _, _, _, _, _⟩
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  have hsub : (Icc 1 N).filter (· ∉ mpGoodSet N) ⊆
      ((Nat.primesLE N).filter (⌊mpY N ^ 2⌋₊ < ·)).biUnion (fun p ↦ (Icc 1 N).filter (p ^ 2 ∣ ·)) :=
    fun n hn ↦ by
      rcases mem_filter.mp hn with ⟨hnI, hnotG⟩
      have hex : ∃ p ∈ Nat.primesLE N, ⌊mpY N ^ 2⌋₊ < p ∧ p ^ 2 ∣ n := by
        by_contra hall; push Not at hall; exact hnotG (mem_filter.mpr ⟨hnI, hall⟩)
      rcases hex with ⟨p, hpN, hpgt, hp2⟩
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpN, hpgt⟩, mem_filter.mpr ⟨hnI, hp2⟩⟩
  refine le_trans (b := (N : ℝ) * ∑ p ∈ (Nat.primesLE N).filter (⌊mpY N ^ 2⌋₊ < ·),
      (1 / (p : ℝ) ^ 2)) ?_
    ((mul_le_mul_of_nonneg_left (sum_prime_gt_inv_sq_le N (sq_pos_of_pos (by linarith)))
      hNR_pos.le).trans_eq (by ring))
  refine (by exact_mod_cast (card_le_card hsub).trans card_biUnion_le :
    (((Icc 1 N).filter (· ∉ mpGoodSet N)).card : ℝ) ≤
      ∑ p ∈ (Nat.primesLE N).filter (⌊mpY N ^ 2⌋₊ < ·),
        (((Icc 1 N).filter (p ^ 2 ∣ ·)).card : ℝ)).trans ?_
  rw [mul_sum]; exact sum_le_sum fun p hp ↦ (card_dvd_Icc_le (Nat.one_le_pow 2 p
    (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos)).trans_eq (by rw [Nat.cast_pow]; ring)

/-! ### Part 3: Martin--Pomerance (2005) and Banks--Luca--Saidak--Stănică (2005) normal orders -/

/-- **Martin--Pomerance (2005) / Banks--Luca--Saidak--Stănică (2005)**:
$\log(\varphi(\lambda(n)) / \lambda(\lambda(n)))$ has Hardy--Ramanujan normal order
$(\log \log n)^2 (\log \log \log n)$. -/
theorem hasNormalOrder_log_totient_carmichael_div_carmichael_carmichael :
    Nat.HasNormalOrder
      (fun n ↦ Real.log (((carmichael n).totient : ℝ) / (carmichael (carmichael n) : ℝ)))
      (fun n ↦ (Real.log (Real.log (n : ℝ))) ^ 2 * Real.log (Real.log (Real.log (n : ℝ)))) := by
  classical
  obtain ⟨C_μ, hC_μ, hμ_bd⟩ := exists_abs_twoStepPrimeChainMean_sub_le
  refine Nat.hasNormalOrder_log_log_sq_mul_log_log_log_of_tendsto fun ε hε ↦ ?_
  let K₁ : ℝ := 9 * (51 * 1700000000) / ε ^ 2; let K₂ : ℝ := 3 * 18305350000 / ε
  have ht2 : Tendsto mpY atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have ht3 : Tendsto (fun N : ℕ ↦ Real.log (mpY N)) atTop atTop := Real.tendsto_log_atTop.comp ht2
  have hy0 : Tendsto (fun N : ℕ ↦ 1 / mpY N) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((show Tendsto (fun N : ℕ ↦ 16 / mpY N ^ 2) atTop (𝓝 0) by
      simpa only [mul_zero] using ((hy0.mul hy0).const_mul 16).congr fun N ↦ by ring).add
      (hy0.const_mul K₁)).add ((show Tendsto (fun N : ℕ ↦ 1 / Real.log (mpY N)) atTop (𝓝 0) by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht3).const_mul K₂))
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  let B₀ : ℝ := Real.exp (Real.exp 200)
  filter_upwards [eventually_gt_atTop ⌈B₀⌉₊, ht3.eventually_gt_atTop (3 * C_μ / ε)] with N hNB hNl3
  have hN : B₀ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil B₀) (by exact_mod_cast hNB)
  rcases mp_params hN with ⟨hy200, hNee, hlogy1, _, _, _, _, _, _, _, _⟩
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  let f : ℕ → ℝ := fun n ↦
    Real.log (((carmichael n).totient : ℝ) / (carmichael (carmichael n) : ℝ))
  let t : ℝ := (ε / 3) * (mpY N ^ 2 * Real.log (mpY N))
  have ht_pos : 0 < t :=
    mul_pos (by positivity) (mul_pos (sq_pos_of_pos (by linarith)) (by linarith))
  have hμ_small : |mpMu N - mpY N ^ 2 * Real.log (mpY N)| ≤ t :=
    (hμ_bd N hN).trans (by dsimp only [t]; nlinarith [(div_lt_iff₀ hε).mp hNl3, sq_nonneg (mpY N)])
  have hH_sq : ∑ n ∈ Icc 1 N, (mpH N n - mpMu N) ^ 2 ≤
      (51 * 1700000000) * (N : ℝ) * mpY N ^ 3 * (Real.log (mpY N)) ^ 2 :=
    (sum_Icc_twoStepPrimeChainSum_sub_mean_sq_le (mpQ N) (mpPmid N) N).trans
      ((mul_le_mul_of_nonneg_left
        (sum_primesLE_twoStepPrimeChainPrimeWeight_logLogSq_sq_div_le hN)
        (by positivity)).trans_eq (by ring))
  have hbad_sub : (Icc 1 N).filter
        (fun n ↦ ε * (mpY N ^ 2 * Real.log (mpY N)) < |f n - mpY N ^ 2 * Real.log (mpY N)|) ⊆
      (Icc 1 N).filter (· ∉ mpGoodSet N) ∪ (Icc 1 N).filter (fun n ↦ t < |mpH N n - mpMu N|) ∪
        (mpGoodSet N).filter (fun n ↦ t < |f n - mpH N n|) := by
    intro n hn; rcases mem_filter.mp hn with ⟨hnI, hgt⟩
    by_cases hnG : n ∈ mpGoodSet N
    · by_contra hnot; rw [mem_union, mem_union, not_or, not_or] at hnot
      have h1 : |mpH N n - mpMu N| ≤ t := not_lt.mp fun h ↦ hnot.1.2 (mem_filter.mpr ⟨hnI, h⟩)
      have h2 : |f n - mpH N n| ≤ t := not_lt.mp fun h ↦ hnot.2 (mem_filter.mpr ⟨hnG, h⟩)
      dsimp only [t] at h1 h2 hμ_small
      linarith [abs_sub_le (f n) (mpH N n) (mpY N ^ 2 * Real.log (mpY N)),
        abs_sub_le (mpH N n) (mpMu N) (mpY N ^ 2 * Real.log (mpY N))]
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnI, hnG⟩))
  have hu : (((Icc 1 N).filter
        (fun n ↦ ε * (mpY N ^ 2 * Real.log (mpY N)) < |f n - mpY N ^ 2 * Real.log (mpY N)|)).card :
        ℝ) ≤ (((Icc 1 N).filter (· ∉ mpGoodSet N)).card : ℝ) +
      (((Icc 1 N).filter (fun n ↦ t < |mpH N n - mpMu N|)).card : ℝ) +
      (((mpGoodSet N).filter (fun n ↦ t < |f n - mpH N n|)).card : ℝ) := by
    exact_mod_cast (card_le_card hbad_sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  exact (div_le_div_of_nonneg_right (hu.trans (_root_.add_le_add (_root_.add_le_add
    (card_compl_mpGoodSet_le hN) (Finset.card_filter_lt_abs_le_of_sum_sq_le ht_pos hH_sq))
    (Finset.card_filter_lt_le_of_sum_le (fun _ _ ↦ abs_nonneg _) ht_pos
      (sum_good_abs_discrepancy_le hN)))) hNR_pos.le).trans_eq (by
    dsimp only [t, K₁, K₂]
    field_simp [hNR_pos.ne', hε.ne', (by linarith : mpY N ≠ 0),
      (by linarith : Real.log (mpY N) ≠ 0)]; ring)

/-- **Martin--Pomerance (2005)**: $\log(n / \lambda(\lambda(n)))$ has Hardy--Ramanujan normal
order $(\log \log n)^2 (\log \log \log n)$. -/
theorem hasNormalOrder_log_div_carmichael_carmichael :
    Nat.HasNormalOrder (fun n ↦ Real.log ((n : ℝ) / (carmichael (carmichael n) : ℝ)))
      (fun n ↦ (Real.log (Real.log (n : ℝ))) ^ 2 * Real.log (Real.log (Real.log (n : ℝ)))) := by
  refine (hasNormalOrder_log_totient_carmichael_div_carmichael_carmichael.add_isLittleO
    (Nat.isLittleOAlmostAll_iff_isLittleO.mpr <|
      hasNormalOrder_log_div_totient_carmichael.isBigO.trans_isLittleO
        (Nat.isLittleO_log_log_mul_log_log_log_atTop.mono
          Nat.densityOneFilter_le_atTop))).congr_eventually ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono Nat.densityOneFilter_le_atTop] with n hn
  rw [Real.log_div (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (carmichael_pos hn.ne')).ne')
      (Nat.cast_ne_zero.mpr (carmichael_ne_zero (carmichael_ne_zero hn.ne'))),
    Real.log_div (Nat.cast_ne_zero.mpr hn.ne')
      (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (carmichael_pos hn.ne')).ne'),
    Real.log_div (Nat.cast_ne_zero.mpr hn.ne')
      (Nat.cast_ne_zero.mpr (carmichael_ne_zero (carmichael_ne_zero hn.ne')))]; ring

/-- **Banks--Luca--Saidak--Stănică (2005)**: $\log(\lambda(\varphi(n)) / \lambda(\lambda(n))) =
o\bigl((\log \log n)^2 (\log \log \log n)\bigr)$ for almost all $n$. -/
theorem isLittleOAlmostAll_log_carmichael_totient_div_carmichael_carmichael :
    Nat.IsLittleOAlmostAll
      (fun n ↦ Real.log ((carmichael n.totient : ℝ) / (carmichael (carmichael n) : ℝ)))
      (fun n ↦ (Real.log (Real.log (n : ℝ))) ^ 2 * Real.log (Real.log (Real.log (n : ℝ)))) :=
  Nat.isLittleOAlmostAll_iff_isLittleO.mpr <|
    ((Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
        have h1 := log_carmichael_totient_div_carmichael_carmichael_nonneg n
        have h2 := log_carmichael_totient_div_carmichael_carmichael_le_log_totient_div_carmichael n
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg (h1.trans h2),
          one_mul]; exact h2)).trans hasNormalOrder_log_totient_div_carmichael.isBigO
    ).trans_isLittleO (Nat.isLittleO_log_log_mul_log_log_log_atTop.mono
      Nat.densityOneFilter_le_atTop)

/-- **Banks--Luca--Saidak--Stănică (2005)**: $\log(n / \lambda(\varphi(n)))$ has Hardy--Ramanujan
normal order $(\log \log n)^2 (\log \log \log n)$. -/
theorem hasNormalOrder_log_div_carmichael_totient :
    Nat.HasNormalOrder (fun n ↦ Real.log ((n : ℝ) / (carmichael n.totient : ℝ)))
      (fun n ↦ (Real.log (Real.log (n : ℝ))) ^ 2 * Real.log (Real.log (Real.log (n : ℝ)))) := by
  refine (hasNormalOrder_log_div_carmichael_carmichael.add_isLittleO
    (Nat.isLittleOAlmostAll_iff_isLittleO.mpr (Nat.isLittleOAlmostAll_iff_isLittleO.mp
      isLittleOAlmostAll_log_carmichael_totient_div_carmichael_carmichael).neg_left)
    ).congr_eventually ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono Nat.densityOneFilter_le_atTop] with n hn
  rw [Real.log_div (Nat.cast_ne_zero.mpr hn.ne')
      (Nat.cast_ne_zero.mpr (carmichael_ne_zero (carmichael_ne_zero hn.ne'))),
    Real.log_div (Nat.cast_ne_zero.mpr (carmichael_ne_zero (Nat.totient_pos.mpr hn).ne'))
      (Nat.cast_ne_zero.mpr (carmichael_ne_zero (carmichael_ne_zero hn.ne'))),
    Real.log_div (Nat.cast_ne_zero.mpr hn.ne')
      (Nat.cast_ne_zero.mpr (carmichael_ne_zero (Nat.totient_pos.mpr hn).ne'))]; ring

/-- **Banks--Luca--Saidak--Stănică (2005)**: $\log(\varphi(\lambda(n)) / \lambda(\varphi(n)))$
has Hardy--Ramanujan normal order $(\log \log n)^2 (\log \log \log n)$. -/
theorem hasNormalOrder_log_totient_carmichael_div_carmichael_totient :
    Nat.HasNormalOrder
      (fun n ↦ Real.log (((carmichael n).totient : ℝ) / (carmichael n.totient : ℝ)))
      (fun n ↦ (Real.log (Real.log (n : ℝ))) ^ 2 * Real.log (Real.log (Real.log (n : ℝ)))) :=
  Nat.hasNormalOrder_log_div_of_isLittleO
    (((eventually_gt_atTop 0).filter_mono Nat.densityOneFilter_le_atTop).mono fun _ hn ↦
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (carmichael_pos hn.ne')).ne')
    (((eventually_gt_atTop 0).filter_mono Nat.densityOneFilter_le_atTop).mono fun _ hn ↦
      Nat.cast_ne_zero.mpr (carmichael_ne_zero (Nat.totient_pos.mpr hn).ne'))
    hasNormalOrder_log_div_totient_carmichael hasNormalOrder_log_div_carmichael_totient
    (Nat.isLittleO_log_log_mul_log_log_log_atTop.mono Nat.densityOneFilter_le_atTop)

end ArithmeticFunction
