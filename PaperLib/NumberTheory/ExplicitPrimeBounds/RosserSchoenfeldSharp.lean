module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserSchoenfeldBounds
import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev

/-!
# Sharp Explicit Rosser–Schoenfeld Prime-Counting Bounds

This module establishes sharp unconditional explicit upper and lower bounds for the prime-counting
function $\pi(x)$ due to Rosser and Schoenfeld (1962), proved strictly under standard Lean axioms:

1. **Strict prime-counting lower bounds**:
   $\frac{n}{\log n} < \pi(n)$ for all natural numbers $n \ge 11$, and
   $\frac{x}{\log x} < \pi(\lfloor x \rfloor_+)$ for all real numbers $x \ge 17$, proved by
   combining `Nat.div_log_mul_le_primeCounting` and `Nat.div_log_mul_le_primeCounting_floor` for
   $x \ge 59$ with certified dyadic logarithmic lower bounds on $[11, 58]$ and $[17, 58]$.
2. **Sharp $5 / 4$ prime-counting upper bound away from $113$**:
   $\pi(n) \le \frac{5}{4} \frac{n}{\log n}$ for every $n \ge 2$ with $n \ne 113$, proved via
   explicit Abel summation using `Chebyshev.theta_le_log_three_mul` and the smoothed explicit
   formula bound `Complex.psi_div_x_sub_one_le` for $n \ge 25000$, and certified finite verification
   for $2 \le n < 25000$ ($n \ne 113$).
3. **Optimal Rosser–Schoenfeld constant $\frac{30 \log 113}{113}$**:
   $\pi(n) < \frac{30 \log 113}{113} \frac{n}{\log n}$ for $n \ge 2$, $n \ne 113$;
   $\pi(n) \le \frac{30 \log 113}{113} \frac{n}{\log n}$ for all $n \ge 2$ (sharp at $n = 113$,
   where $\pi(113) = 30$); and
   $\pi(\lfloor x \rfloor_+) \le \frac{30 \log 113}{113} \frac{x}{\log x}$ for all real $x > 1$.

## Main declarations

- `Nat.div_log_lt_primeCounting_of_eleven_le`
- `Nat.div_log_lt_primeCounting_floor`
- `Nat.primeCounting_le_five_fourths_mul_div_log_of_ne_113`
- `Nat.primeCounting_lt_rosserConstant_mul_div_log`
- `Nat.primeCounting_le_rosserConstant_mul_div_log`
- `Nat.primeCounting_floor_le_rosserConstant_mul_div_log`
-/

public section

open Finset MeasureTheory Set

namespace ExplicitPrimeBounds

/-! ### 1. Logarithm Bounds, Binary Tree Checker, and Prime-Counting Indicator -/

private lemma log_le_d6 {y a : ℕ} (hy : 0 < y := by decide)
    (hcert : (y : ℤ) * (Complex.expNegSplit (a * 1000) + 25) ≤ Complex.fpS := by decide) :
    Real.log (y : ℝ) ≤ (a : ℝ) / 1000000 := by
  have h := Complex.log_le_of_expNegSplit (y := (y : ℝ)) (by exact_mod_cast hy)
    (n := a * 1000) (by
      rw [mul_div_assoc', div_le_one (by norm_num [Complex.fpS_def])]; exact_mod_cast hcert)
  have heq : ((a * 1000 : ℕ) : ℝ) / (Complex.fpS : ℝ) = (a : ℝ) / 1000000 := by
    push_cast; rw [Complex.fpS_def]; push_cast; ring
  linarith

private lemma le_log_d6 {y a : ℕ} (hy : 0 < y := by decide)
    (hcert : (Complex.fpS : ℤ) ≤ (y : ℤ) * (Complex.expNegSplit (a * 1000) - 25) := by decide) :
    (a : ℝ) / 1000000 ≤ Real.log (y : ℝ) := by
  have h := Complex.le_log_of_expNegSplit (y := (y : ℝ)) (by exact_mod_cast hy)
    (n := a * 1000) (by
      rw [mul_div_assoc', one_le_div (by norm_num [Complex.fpS_def])]; exact_mod_cast hcert)
  have heq : ((a * 1000 : ℕ) : ℝ) / (Complex.fpS : ℝ) = (a : ℝ) / 1000000 := by
    push_cast; rw [Complex.fpS_def]; push_cast; ring
  linarith

private lemma exp_nat_gt_pow {k : ℕ} : (2718281828 / 1000000000 : ℝ) ^ k ≤ Real.exp k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k

private lemma exp_nat_le_pow {k : ℕ} : Real.exp k ≤ (2718281829 / 1000000000 : ℝ) ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) k

private lemma log_le_div_exp_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h; linarith

private lemma exp_one_le_div_log {x : ℝ} (hx : 1 < x) : Real.exp 1 ≤ x / Real.log x := by
  rw [le_div_iff₀ (Real.log_pos hx)]
  have h := mul_le_mul_of_nonneg_right (log_le_div_exp_one (by linarith)) (Real.exp_pos 1).le
  rwa [div_mul_cancel₀ _ (Real.exp_pos 1).ne', mul_comm] at h

private lemma div_log_lt_div_log {a b : ℝ} (ha : 3 ≤ a) (hab : a < b) :
    a / Real.log a < b / Real.log b := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hloga_gt1 : 1 < Real.log a :=
    (Real.lt_log_iff_exp_lt ha_pos).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogb_pos : 0 < Real.log b :=
    lt_trans zero_lt_one (hloga_gt1.trans_le (Real.log_le_log ha_pos hab.le))
  rw [div_lt_div_iff₀ (by linarith) hlogb_pos]
  have hsub := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub ha_pos.le
  rw [show a * (b / a - 1) = b - a by field_simp [ha_pos.ne']] at hmul
  nlinarith

private lemma divCeil_ge (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 := Nat.div_add_mod (a + b - 1) b; have h2 := Nat.mod_lt (a + b - 1) hb
  exact_mod_cast (show a ≤ (a + b - 1) / b * b by rw [mul_comm] at h1; omega)

private def logUb100k (n : ℕ) : ℕ :=
  let k := Nat.log 2 n; let pw := 2 ^ k; let d := n - pw; let s := n + pw
  k * 69315 + (200000 * d + s - 1) / s + (100000 * d ^ 3 + s ^ 3 - 1) / s ^ 3

private def logLb100k (n : ℕ) : ℕ :=
  let k := Nat.log 2 n; let pw := 2 ^ k; let d := n - pw; let s := n + pw
  k * 69314 + (200000 * d) / s

private lemma log_dyadic_decomp {n : ℕ} (hn : 1 ≤ n) :
    let k := Nat.log 2 n; let pw := 2 ^ k
    let t : ℝ := ((n - pw : ℕ) : ℝ) / ((n + pw : ℕ) : ℝ)
    0 ≤ t ∧ t ≤ 1 / 3 ∧ Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
  set k := Nat.log 2 n; set pw := 2 ^ k; set d := n - pw; set s := n + pw
  have hpw_le : pw ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 * pw := by
    simpa [pw, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hpw_pos : 0 < pw := by positivity
  have hs_pos : 0 < s := by omega
  have hpwR_pos : (0 : ℝ) < pw := by exact_mod_cast hpw_pos
  have hsR_pos : (0 : ℝ) < s := by exact_mod_cast hs_pos
  have hd_cast : (d : ℝ) = (n : ℝ) - pw := Nat.cast_sub hpw_le
  have hs_cast : (s : ℝ) = (n : ℝ) + pw := Nat.cast_add n pw
  set t : ℝ := (d : ℝ) / s
  have ht0 : 0 ≤ t := by positivity
  have ht_le : t ≤ 1 / 3 := by
    simp only [t, hd_cast, hs_cast]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : (n : ℝ) < 2 * pw := by exact_mod_cast hlt
    linarith
  have hrat : (n : ℝ) / pw = (1 + t) / (1 - t) := by
    simp only [t, hd_cast, hs_cast]; field_simp [hpwR_pos.ne', hsR_pos.ne']; ring
  have hlog_split : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ k * ((n : ℝ) / pw) := by
      rw [show (2 : ℝ) ^ k = (pw : ℝ) by exact_mod_cast rfl, mul_div_cancel₀ _ hpwR_pos.ne']
    have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hn_eq, Real.log_mul (by positivity) (div_pos hn_posR hpwR_pos).ne', Real.log_pow, hrat]
  exact ⟨ht0, ht_le, hlog_split⟩

private lemma log_le_logUb100k {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (logUb100k n : ℝ) / 100000 := by
  set k := Nat.log 2 n; set pw := 2 ^ k; set d := n - pw; set s := n + pw
  have ⟨ht0, ht_le, hlog_split⟩ := log_dyadic_decomp hn
  set t : ℝ := (d : ℝ) / s
  have hpw_pos : 0 < pw := by positivity
  have hs_pos : 0 < s := by omega
  have hatanh : Real.log ((1 + t) / (1 - t)) ≤ 2 * t + t ^ 3 := by
    have hhi := Real.log_div_le_sum_range_add ht0 (by linarith : t < 1) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hhi; norm_num at hhi
    have ht2 : t ^ 2 ≤ 1 / 9 := by nlinarith
    have hrem : t ^ 5 / (1 - t ^ 2) ≤ (1 / 8 : ℝ) * t ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [show t ^ 5 = t ^ 3 * t ^ 2 by ring, pow_nonneg ht0 3]
    linarith [pow_nonneg ht0 3]
  have hc1 : 2 * t ≤ (((200000 * d + s - 1) / s : ℕ) : ℝ) / 100000 := by
    rw [show 2 * t = ((200000 * d : ℕ) : ℝ) / s / 100000 by simp only [t]; push_cast; ring]
    exact div_le_div_of_nonneg_right (divCeil_ge (200000 * d) hs_pos) (by norm_num)
  have hc3 : t ^ 3 ≤ (((100000 * d ^ 3 + s ^ 3 - 1) / s ^ 3 : ℕ) : ℝ) / 100000 := by
    rw [show t ^ 3 = ((100000 * d ^ 3 : ℕ) : ℝ) / ((s ^ 3 : ℕ) : ℝ) / 100000 by
      simp only [t]; push_cast; ring]
    exact div_le_div_of_nonneg_right (divCeil_ge _ (pow_pos hs_pos 3)) (by norm_num)
  have hk2 : (k : ℝ) * Real.log 2 ≤ ((k * 69315 : ℕ) : ℝ) / 100000 := by
    push_cast; nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) k]
  have hrhs : (logUb100k n : ℝ) / 100000 = ((k * 69315 : ℕ) : ℝ) / 100000 +
      (((200000 * d + s - 1) / s : ℕ) : ℝ) / 100000 +
      (((100000 * d ^ 3 + s ^ 3 - 1) / s ^ 3 : ℕ) : ℝ) / 100000 := by
    simp only [logUb100k, k, pw, d, s, Nat.cast_add]; ring
  linarith

private lemma logLb100k_le_log {n : ℕ} (hn : 1 ≤ n) :
    (logLb100k n : ℝ) / 100000 ≤ Real.log (n : ℝ) := by
  set k := Nat.log 2 n; set pw := 2 ^ k; set d := n - pw; set s := n + pw
  have ⟨ht0, ht_le, hlog_split⟩ := log_dyadic_decomp hn
  set t : ℝ := (d : ℝ) / s
  have hpw_pos : 0 < pw := by positivity
  have hs_pos : 0 < s := by omega
  have hatanh : 2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
    have hlo := Real.sum_range_le_log_div ht0 (by linarith : t < 1) 1
    simp only [Finset.sum_range_one] at hlo; norm_num at hlo; linarith
  have hc1 : (((200000 * d) / s : ℕ) : ℝ) / 100000 ≤ 2 * t := by
    rw [show 2 * t = ((200000 * d : ℕ) : ℝ) / s / 100000 by simp only [t]; push_cast; ring]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [le_div_iff₀ (by exact_mod_cast hs_pos)]
    exact_mod_cast Nat.div_mul_le_self (200000 * d) s
  have hk2 : ((k * 69314 : ℕ) : ℝ) / 100000 ≤ (k : ℝ) * Real.log 2 := by
    push_cast; nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) k]
  have hlhs : (logLb100k n : ℝ) / 100000 = ((k * 69314 : ℕ) : ℝ) / 100000 +
      (((200000 * d) / s : ℕ) : ℝ) / 100000 := by
    simp only [logLb100k, k, pw, d, s, Nat.cast_add]; ring
  linarith

private lemma checkAcc_concat {f : ℕ → ℕ} {ok : ℕ → ℕ → Bool} {s1 s2 lo acc mid endAcc : ℕ}
    (h1 : mid = acc + ∑ j ∈ Finset.range s1, f (lo + j) ∧
      ∀ k < s1, ok (lo + k) (acc + ∑ j ∈ Finset.range (k + 1), f (lo + j)) = true)
    (h2 : endAcc = mid + ∑ j ∈ Finset.range s2, f (lo + s1 + j) ∧
      ∀ k < s2, ok (lo + s1 + k) (mid + ∑ j ∈ Finset.range (k + 1), f (lo + s1 + j)) = true) :
    endAcc = acc + ∑ j ∈ Finset.range (s1 + s2), f (lo + j) ∧
    ∀ k < s1 + s2, ok (lo + k) (acc + ∑ j ∈ Finset.range (k + 1), f (lo + j)) = true := by
  have hsplit : ∀ b : ℕ, ∑ j ∈ Finset.range (s1 + b), f (lo + j) =
      (∑ j ∈ Finset.range s1, f (lo + j)) + ∑ j ∈ Finset.range b, f (lo + s1 + j) := fun b ↦ by
    rw [Finset.sum_range_add]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
  refine ⟨by rw [hsplit, ← add_assoc, ← h1.1]; exact h2.1, fun k hk ↦ ?_⟩
  by_cases hks : k < s1
  · exact h1.2 k hks
  · have hm := h2.2 (k - s1) (by omega)
    have hs := hsplit (k - s1 + 1); rw [show s1 + (k - s1 + 1) = k + 1 by omega] at hs
    rwa [show lo + s1 + (k - s1) = lo + k by omega,
      show mid + ∑ j ∈ Finset.range (k - s1 + 1), f (lo + s1 + j) =
        acc + ∑ j ∈ Finset.range (k + 1), f (lo + j) by omega] at hm

private def chkBin (f : ℕ → ℕ) (ok : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, s, _, acc => if s == 0 then some acc else none
  | _ + 1, 0, _, acc => some acc
  | _ + 1, 1, n, acc => let acc' := acc + f n; if ok n acc' then some acc' else none
  | fuel + 1, s, n, acc =>
    let half := s / 2
    match chkBin f ok fuel half n acc with
    | none => none
    | some mid => chkBin f ok fuel (s - half) (n + half) mid

private lemma chkBin_sound {f : ℕ → ℕ} {ok : ℕ → ℕ → Bool} :
    ∀ (fuel s lo acc endAcc : ℕ), chkBin f ok fuel s lo acc = some endAcc →
      endAcc = acc + ∑ j ∈ Finset.range s, f (lo + j) ∧
      ∀ k < s, ok (lo + k) (acc + ∑ j ∈ Finset.range (k + 1), f (lo + j)) = true
  | 0, s, _, acc, endAcc, h => by
      simp only [chkBin] at h; split_ifs at h with hs
      · have hs0 : s = 0 := by simpa using hs
        subst hs0; simp only [Option.some.injEq] at h
        exact ⟨by simp [h], fun _ hk ↦ by omega⟩
  | _ + 1, 0, _, acc, endAcc, h => by
      simp only [chkBin, Option.some.injEq] at h; exact ⟨by simp [h], fun _ hk ↦ by omega⟩
  | _ + 1, 1, lo, acc, endAcc, h => by
      simp only [chkBin] at h; split_ifs at h with hok
      · simp only [Option.some.injEq] at h
        refine ⟨by simp [← h], fun k hk ↦ ?_⟩; rcases Nat.lt_one_iff.mp hk with rfl; simpa using hok
  | fuel + 1, s + 2, lo, acc, endAcc, h => by
      simp only [chkBin] at h; set half := (s + 2) / 2
      cases h1 : chkBin f ok fuel half lo acc with
      | none => simp [h1] at h
      | some mid =>
        rw [h1] at h
        have hc := checkAcc_concat (chkBin_sound fuel half lo acc mid h1)
          (chkBin_sound fuel (s + 2 - half) (lo + half) mid endAcc h)
        rwa [show half + (s + 2 - half) = s + 2 by omega] at hc

private def primes11to157 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private def primorial11to157 : ℕ :=
  168453176160559499241122700418817829581226526894714178202047

private lemma primorial11to157_eq : primorial11to157 = primes11to157.prod := by decide

private def isPrimeCand (n : ℕ) : Bool :=
  if n ≤ 157 then
    decide (2 ≤ n) && (n == 2 || n % 2 != 0) && (n == 3 || n % 3 != 0) &&
    (n == 5 || n % 5 != 0) && (n == 7 || n % 7 != 0) && (n == 11 || n % 11 != 0)
  else
    n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && Nat.gcd n primorial11to157 == 1

private lemma isPrimeCand_of_prime {p : ℕ} (hp : p.Prime) : isPrimeCand p = true := by
  have hne : ∀ d : ℕ, 1 < d → p = d ∨ p % d ≠ 0 := fun d hd ↦ by
    by_cases hpd : p = d
    · exact Or.inl hpd
    · exact Or.inr fun h ↦ by
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  unfold isPrimeCand; split_ifs with h157
  · have h2 : p = 2 ∨ p % 2 = 1 := by rcases hne 2 (by decide) with h | h <;> omega
    simp [hp.two_le, h2, hne 3 (by decide), hne 5 (by decide), hne 7 (by decide),
      hne 11 (by decide)]
  · have hmod : ∀ d : ℕ, 1 < d → d ≤ 157 → p % d ≠ 0 := fun d hd1 hd2 h0 ↦ by
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have h2 : p % 2 = 1 := by have := hmod 2 (by decide) (by decide); omega
    have hcop : Nat.Coprime p primorial11to157 := by
      rw [primorial11to157_eq]
      have hlist : ∀ l : List ℕ, (∀ q ∈ l, 0 < q ∧ q ≤ 157) → Nat.Coprime p l.prod := fun l ↦ by
        induction l with
        | nil => intro _; exact Nat.coprime_one_right p
        | cons q qs ih =>
          intro hq; rw [List.prod_cons]; have hq1 := hq q (by simp)
          exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq1.1 (by omega))).mul_right
            (ih fun r hr ↦ hq r (by simp [hr]))
      exact hlist primes11to157 (by decide)
    simp [h2, hmod 3 (by decide) (by decide), hmod 5 (by decide) (by decide),
      hmod 7 (by decide) (by decide), hcop.gcd_eq_one]

private lemma prime_of_isPrimeCand {n : ℕ} (hn : n ≤ 157) (hc : isPrimeCand n = true) :
    n.Prime := by
  unfold isPrimeCand at hc; rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h] at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hn2, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩
  by_contra hnot
  set q := n.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ n := Nat.minFac_dvd n
  have hq_lt_n : q < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq ↦ by
    rw [← heq] at hnot; exact hnot hq_prime
  have hq_sq : q * q ≤ n := by
    have hdiv := Nat.minFac_le_div (by omega : 0 < n) hnot
    calc q * q ≤ q * (n / q) := Nat.mul_le_mul_left q hdiv
      _ ≤ n := Nat.mul_div_le n q
  have hq_lt_13 : q < 13 := by by_contra hge; nlinarith
  have hq_small : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 :=
    (by decide : ∀ m < 13, m.Prime → m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 11) q hq_lt_13 hq_prime
  have hmod : n % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
  rcases hq_small with hq2 | hq3 | hq5 | hq7 | hq11
  · rw [hq2] at hq_lt_n hmod; omega
  · rw [hq3] at hq_lt_n hmod; omega
  · rw [hq5] at hq_lt_n hmod; omega
  · rw [hq7] at hq_lt_n hmod; omega
  · rw [hq11] at hq_lt_n hmod; omega

private def piBit (n : ℕ) : ℕ := if isPrimeCand n then 1 else 0

private def piCnt (n : ℕ) : ℕ := ∑ m ∈ Finset.range (n + 1), piBit m

private lemma primeCounting_le_piCnt (n : ℕ) : n.primeCounting ≤ piCnt n := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, piCnt,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_le_sum fun m _ ↦ ?_; simp only [piBit]; split_ifs with hp hc
  · exact le_rfl
  · exact absurd (isPrimeCand_of_prime hp) (by simp [hc])
  · exact Nat.zero_le 1
  · exact le_rfl

private lemma piCnt_eq_primeCounting {n : ℕ} (hn : n ≤ 157) : piCnt n = n.primeCounting := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, piCnt,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ 157 := by simp only [Finset.mem_range] at hm; omega
  simp only [piBit]; split_ifs with hc hp
  · rfl
  · exact absurd (prime_of_isPrimeCand hm_le hc) hp
  · rename_i hp'; exact absurd (isPrimeCand_of_prime hp') (by simp [hc])
  · rfl

private lemma piCnt_two : piCnt 2 = 1 := by decide

private lemma piCnt_add (a b : ℕ) :
    piCnt (a + b) = piCnt a + ∑ j ∈ Finset.range b, piBit (a + 1 + j) := by
  simp only [piCnt, show a + b + 1 = (a + 1) + b by omega, Finset.sum_range_add]

/-! ### 2. Strict Lower Bounds $\frac{n}{\log n} < \pi(n)$ ($n \ge 11$) and Floor ($x \ge 17$) -/

private def piLbOk (n acc : ℕ) : Bool :=
  (n < 11 || decide (n * 100000 < acc * logLb100k n)) &&
  (n < 17 || decide ((n + 1) * 100000 < acc * logLb100k (n + 1)))

private lemma chkPiLb : chkBin piBit piLbOk 7 56 3 1 = some 16 := by decide

private lemma div_log_lt_primeCounting_small {n : ℕ} (hn11 : 11 ≤ n) (hn59 : n < 59) :
    (n : ℝ) / Real.log n < (n.primeCounting : ℝ) := by
  have hok := (chkBin_sound _ _ _ _ _ chkPiLb).2 (n - 3) (by omega)
  simp only [piLbOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    show 3 + (n - 3) = n by omega, show n - 3 + 1 = n - 2 by omega] at hok
  have hs := piCnt_add 2 (n - 2)
  rw [piCnt_two, show 2 + (n - 2) = n by omega] at hs
  have hcert : n * 100000 < piCnt n * logLb100k n := by
    have hleft := hok.1
    rw [← hs] at hleft
    rcases hleft with h | h
    · omega
    · exact h
  rw [piCnt_eq_primeCounting (by omega)] at hcert
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_lb := logLb100k_le_log (by omega : 1 ≤ n)
  have hcertR : (n : ℝ) * 100000 < (n.primeCounting : ℝ) * (logLb100k n : ℝ) := by
    exact_mod_cast hcert
  have h1 : (n : ℝ) < (n.primeCounting : ℝ) * ((logLb100k n : ℝ) / 100000) := by linarith
  have h2 : (n.primeCounting : ℝ) * ((logLb100k n : ℝ) / 100000) ≤
      (n.primeCounting : ℝ) * Real.log n :=
    mul_le_mul_of_nonneg_left hlog_lb (Nat.cast_nonneg _)
  exact (div_lt_iff₀ hlog_pos).mpr (lt_of_lt_of_le h1 h2)

private lemma div_log_lt_primeCounting_floor_small {x : ℝ} (hx17 : 17 ≤ x) (hx59 : x < 59) :
    x / Real.log x < ((Nat.floor x).primeCounting : ℝ) := by
  set n := Nat.floor x
  have hn17 : 17 ≤ n := Nat.le_floor hx17
  have hn59 : n < 59 := by
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ x)).trans_lt hx59
  have hx_lt : x < ((n + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
  have hmono : x / Real.log x < ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) :=
    div_log_lt_div_log (by linarith) hx_lt
  have hok := (chkBin_sound _ _ _ _ _ chkPiLb).2 (n - 3) (by omega)
  simp only [piLbOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    show 3 + (n - 3) = n by omega, show n - 3 + 1 = n - 2 by omega] at hok
  have hs := piCnt_add 2 (n - 2)
  rw [piCnt_two, show 2 + (n - 2) = n by omega] at hs
  have hcert : (n + 1) * 100000 < piCnt n * logLb100k (n + 1) := by
    have hright := hok.2
    rw [← hs] at hright
    rcases hright with h | h
    · omega
    · exact h
  rw [piCnt_eq_primeCounting (by omega)] at hcert
  have hlog_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  have hlog_lb := logLb100k_le_log (by omega : 1 ≤ n + 1)
  have hcertR : ((n + 1 : ℕ) : ℝ) * 100000 <
      (n.primeCounting : ℝ) * (logLb100k (n + 1) : ℝ) := by
    exact_mod_cast hcert
  have h1 : ((n + 1 : ℕ) : ℝ) < (n.primeCounting : ℝ) * ((logLb100k (n + 1) : ℝ) / 100000) := by
    linarith
  have h2 : (n.primeCounting : ℝ) * ((logLb100k (n + 1) : ℝ) / 100000) ≤
      (n.primeCounting : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_lb (Nat.cast_nonneg _)
  exact hmono.trans ((div_lt_iff₀ hlog_pos).mpr (lt_of_lt_of_le h1 h2))

/-! ### 3. Sharp $5 / 4$ Upper Bound Away from $113$: Large Regime ($x \ge 25000$) -/

private lemma psi_le_106_mul {x : ℝ} (hx : Real.exp 10 ≤ x) :
    Chebyshev.psi x ≤ (106 / 100 : ℝ) * x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 10) hx
  have hL10 : 10 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hmain := Complex.psi_div_x_sub_one_le hx (η := (1 / 50 : ℝ)) (T1 := (1000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hmain
  have he5 : (148 : ℝ) ≤ Real.exp 5 := by
    have h := exp_nat_gt_pow (k := 5); norm_num at h; linarith
  have he7 : (1000 : ℝ) ≤ Real.exp 7 := by
    have h := exp_nat_gt_pow (k := 7); norm_num at h; linarith
  have he10 : (22000 : ℝ) ≤ Real.exp 10 := by
    have h := exp_nat_gt_pow (k := 10); norm_num at h; linarith
  have hlog1000 : Real.log (1000 : ℝ) ≤ 7 := (Real.log_le_iff_le_exp (by norm_num)).mpr he7
  have hlog100 : Real.log (100 : ℝ) ≤ 5 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have hexp5 : Real.exp (-Real.log x / 2) ≤ 1 / 148 := by
    calc Real.exp (-Real.log x / 2) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ ≤ (148 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he5
      _ = 1 / 148 := (one_div _).symm
  have hexp10 : Real.exp (-Real.log x) ≤ 1 / 22000 := by
    calc Real.exp (-Real.log x) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 10)⁻¹ := Real.exp_neg 10
      _ ≤ (22000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he10
      _ = 1 / 22000 := (one_div _).symm
  have hexp20 : Real.exp (-2 * Real.log x) ≤ (1 / 22000) ^ 2 := by
    rw [show Real.exp (-2 * Real.log x) = (Real.exp (-Real.log x)) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp10 2
  have hexp_st : Real.exp (-Real.log x / ((97 / 10 : ℝ) * Real.log 1000)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hT1 : 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) *
      (Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) ≤ 7 / (9 * (1000 : ℝ) ^ 3) := by
    have hle100 : (1000 : ℝ) / (2 * Real.pi * Real.exp 1) ≤ 100 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]
    have harg : Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3 ≤ 7 := by
      linarith [Real.log_le_log (by positivity) hle100]
    have hinv : 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) ≤ 1 / (9 * (1000 : ℝ) ^ 3) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [Real.pi_gt_three])
    calc _ ≤ 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) * 7 :=
          mul_le_mul_of_nonneg_left harg (by positivity)
      _ ≤ 1 / (9 * (1000 : ℝ) ^ 3) * 7 := mul_le_mul_of_nonneg_right hinv (by norm_num)
      _ = 7 / (9 * (1000 : ℝ) ^ 3) := by ring
  have hT2 : (20 * Real.log (1000 : ℝ) + 92) / (1000 : ℝ) ^ 4 ≤ 232 / (1000 : ℝ) ^ 4 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have htail : 30 * (Real.log (2 / (1 / 50 : ℝ)) + 2) ^ 2 * Real.exp (-2 * Real.log x) ≤
      30 * 49 * (1 / 22000) ^ 2 := by
    have hsq : (Real.log (2 / (1 / 50 : ℝ)) + 2) ^ 2 ≤ 49 := by
      rw [show (2 / (1 / 50 : ℝ)) = 100 by norm_num]
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 100)]
    linarith [mul_le_mul hsq hexp20 (Real.exp_pos _).le (by norm_num)]
  have hbc :
      ((235 / 10 ^ 11 : ℝ) * Real.exp (-Real.log x / ((97 / 10) * Real.log 1000)) +
        ((1 / (3 * Real.pi * (1000 : ℝ) ^ 3)) *
          (Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
          (20 * Real.log 1000 + 92) / (1000 : ℝ) ^ 4)) *
        ((2 + 2 * (1 / 50 : ℝ)) / (1 / 50 : ℝ)) ^ 3 ≤
      ((235 / 10 ^ 11 : ℝ) + (7 / (9 * (1000 : ℝ) ^ 3) + 232 / (1000 : ℝ) ^ 4)) * 102 ^ 3 := by
    rw [show ((2 + 2 * (1 / 50 : ℝ)) / (1 / 50 : ℝ)) ^ 3 = 102 ^ 3 by norm_num]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hexp_st (by positivity : (0 : ℝ) ≤ 235 / 10 ^ 11)]
  exact (div_le_iff₀ hx0).mp (by linarith)

private lemma integral_one_div_log_sq_le_of_le {a b c : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hc : 0 < c) (hca : c ≤ Real.log a) :
    ∫ t in a..b, 1 / Real.log t ^ 2 ≤ (b - a) / c ^ 2 := by
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  calc ∫ t in a..b, 1 / Real.log t ^ 2
      ≤ ∫ _ in a..b, 1 / Real.log a ^ 2 :=
        intervalIntegral.integral_mono_on hab
          (Chebyshev.intervalIntegrable_one_div_log_sq ha (lt_of_lt_of_le ha hab))
          intervalIntegrable_const fun t ht ↦
          div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hlog_pos)
            (pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (by linarith) ht.1) 2)
    _ = (b - a) / Real.log a ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div]
    _ ≤ (b - a) / c ^ 2 :=
        div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hca 2)

private lemma integral_one_div_log_sq_le_F {a b : ℝ} (ha : 8200 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / Real.log t ^ 2 ≤
      (b / Real.log b ^ 2 + 3 * b / Real.log b ^ 3) -
      (a / Real.log a ^ 2 + 3 * a / Real.log a ^ 3) := by
  let F : ℝ → ℝ := fun t ↦ t / Real.log t ^ 2 + 3 * t / Real.log t ^ 3
  let g : ℝ → ℝ := fun t ↦ 1 / Real.log t ^ 2 + (Real.log t - 9) / Real.log t ^ 4
  have hlog8200 : (9 : ℝ) ≤ Real.log 8200 := by
    have h := exp_nat_le_pow (k := 9); norm_num at h
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith)
  have hlog_ge : ∀ t : ℝ, a ≤ t → 9 ≤ Real.log t := fun t ht ↦
    hlog8200.trans (Real.log_le_log (by norm_num) (by linarith))
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (g t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (lt_of_lt_of_le (by norm_num) (hlog_ge t ht.1)).ne'
    have hdlog := Real.hasDerivAt_log ht_pos.ne'
    refine (((hasDerivAt_id t).div (hdlog.pow 2) (pow_ne_zero 2 hlog_ne)).add
      (((hasDerivAt_id t).const_mul 3).div (hdlog.pow 3) (pow_ne_zero 3 hlog_ne))).congr_deriv ?_
    simp only [g, id_eq, Pi.pow_apply]; field_simp [ht_pos.ne', hlog_ne]; ring
  have hg_cont : ContinuousOn g (Set.uIcc a b) := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (lt_of_lt_of_le (by norm_num) (hlog_ge t ht.1)).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable]
  refine intervalIntegral.integral_mono_on hab
    (Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith))
    hg_cont.intervalIntegrable fun t ht ↦ ?_
  have hnn : 0 ≤ (Real.log t - 9) / Real.log t ^ 4 :=
    div_nonneg (by linarith [hlog_ge t ht.1]) (by positivity)
  simp only [g]; linarith

private lemma primeCounting_floor_le_five_fourths_large {x : ℝ} (hx : 25000 ≤ x) :
    ((Nat.floor x).primeCounting : ℝ) ≤ (5 / 4 : ℝ) * x / Real.log x := by
  have hx_pos : 0 < x := by linarith
  have habel := Chebyshev.primeCounting_eq_theta_div_log_add_integral (by linarith : 2 ≤ x)
  have hint_all : ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ x →
      IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * Real.log t ^ 2)) volume a b :=
    fun a b ha hab hbx ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hbx)))
  have hsplit1 : ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..8200, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in (8200 : ℝ)..25000, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in (25000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_all 2 25000 le_rfl (by norm_num) hx) (hint_all 25000 x (by norm_num) hx le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_all 2 8200 le_rfl (by norm_num) (by linarith))
        (hint_all 8200 25000 (by norm_num) (by norm_num) hx)]
  have hI_bd : ∀ (a b C : ℝ), 2 ≤ a → a ≤ b → b ≤ x →
      (∀ t ∈ Set.Icc a b, Chebyshev.theta t ≤ C * t) →
      ∫ t in a..b, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        C * ∫ t in a..b, 1 / Real.log t ^ 2 := fun a b C ha hab hbx hth ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hint_all a b ha hab hbx)
      ((Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith)).const_mul C)
      fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    calc Chebyshev.theta t / (t * Real.log t ^ 2)
        ≤ (C * t) / (t * Real.log t ^ 2) := div_le_div_of_nonneg_right (hth t ht) (by positivity)
      _ = C * (1 / Real.log t ^ 2) := by field_simp [ht_pos.ne']
  have he10_le : Real.exp 10 ≤ 25000 := by
    have h := exp_nat_le_pow (k := 10); norm_num at h; linarith
  have hI1 := hI_bd 2 8200 (Real.log 3) le_rfl (by norm_num) (by linarith)
    fun t ht ↦ Chebyshev.theta_le_log_three_mul (by linarith [ht.1])
  have hI2 := hI_bd 8200 25000 (Real.log 3) (by norm_num) (by norm_num) hx
    fun t ht ↦ Chebyshev.theta_le_log_three_mul (by linarith [ht.1])
  have hI3 := hI_bd 25000 x (106 / 100) (by norm_num) hx le_rfl
    fun t ht ↦ (Chebyshev.theta_le_psi t).trans (psi_le_106_mul (he10_le.trans ht.1))
  have hJ1 : ∫ t in (2 : ℝ)..8200, 1 / Real.log t ^ 2 ≤ 230 := by
    have hi := fun (a b : ℝ) (ha : 1 < a) (hb : 1 < b) ↦
      Chebyshev.intervalIntegrable_one_div_log_sq ha hb
    have hs1 : ∫ t in (2 : ℝ)..8200, 1 / Real.log t ^ 2 =
        (∫ t in (2 : ℝ)..20, 1 / Real.log t ^ 2) + (∫ t in (20 : ℝ)..200, 1 / Real.log t ^ 2) +
        (∫ t in (200 : ℝ)..2000, 1 / Real.log t ^ 2) +
        (∫ t in (2000 : ℝ)..8200, 1 / Real.log t ^ 2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 2 2000 (by norm_num) (by norm_num))
          (hi 2000 8200 (by norm_num) (by norm_num)),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 2 200 (by norm_num) (by norm_num))
          (hi 200 2000 (by norm_num) (by norm_num)),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 2 20 (by norm_num) (by norm_num))
          (hi 20 200 (by norm_num) (by norm_num))]
    have d1 := integral_one_div_log_sq_le_of_le (a := 2) (b := 20) (c := 693 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.log_two_gt_d9])
    have d2 := integral_one_div_log_sq_le_of_le (a := 20) (b := 200) (c := 299 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [le_log_d6 (y := 20) (a := 2990000)])
    have d3 := integral_one_div_log_sq_le_of_le (a := 200) (b := 2000) (c := 529 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [le_log_d6 (y := 200) (a := 5290000)])
    have d4 := integral_one_div_log_sq_le_of_le (a := 2000) (b := 8200) (c := 760 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [le_log_d6 (y := 2000) (a := 7600000)])
    linarith
  have hJ2 := integral_one_div_log_sq_le_F (a := 8200) (b := 25000) le_rfl (by norm_num)
  have hJ3 := integral_one_div_log_sq_le_F (a := 25000) (b := x) (by norm_num) hx
  have hl8200_le : Real.log (8200 : ℝ) ≤ 902 / 100 := by
    linarith [log_le_d6 (y := 8200) (a := 9020000)]
  have hl25000_ge : (1012 / 100 : ℝ) ≤ Real.log 25000 := by
    linarith [le_log_d6 (y := 25000) (a := 10120000)]
  have hl25000_le : Real.log (25000 : ℝ) ≤ 1013 / 100 := by
    linarith [log_le_d6 (y := 25000) (a := 10130000)]
  have hF_mono : ∀ (t u v : ℝ), 0 ≤ t → 0 < u → u ≤ v →
      t / v ^ 2 + 3 * t / v ^ 3 ≤ t / u ^ 2 + 3 * t / u ^ 3 := fun t u v ht hu huv ↦
    add_le_add (div_le_div_of_nonneg_left ht (pow_pos hu 2) (pow_le_pow_left₀ hu.le huv 2))
      (div_le_div_of_nonneg_left (by linarith) (pow_pos hu 3) (pow_le_pow_left₀ hu.le huv 3))
  have hF8200_ge : (134 : ℝ) ≤ 8200 / Real.log 8200 ^ 2 + 3 * 8200 / Real.log 8200 ^ 3 := by
    linarith [hF_mono 8200 (Real.log 8200) (902 / 100) (by norm_num)
      (Real.log_pos (by norm_num)) hl8200_le]
  have hF25000_le : (25000 : ℝ) / Real.log 25000 ^ 2 + 3 * 25000 / Real.log 25000 ^ 3 ≤ 317 := by
    linarith [hF_mono 25000 (1012 / 100) (Real.log 25000) (by norm_num) (by norm_num) hl25000_ge]
  have hF25000_ge : (315 : ℝ) ≤ 25000 / Real.log 25000 ^ 2 + 3 * 25000 / Real.log 25000 ^ 3 := by
    linarith [hF_mono 25000 (Real.log 25000) (1013 / 100) (by norm_num) (by linarith) hl25000_le]
  have hlogx_ge : (1012 / 100 : ℝ) ≤ Real.log x :=
    hl25000_ge.trans (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hconst_ub :
      Real.log 3 * (230 + (25000 / Real.log 25000 ^ 2 + 3 * 25000 / Real.log 25000 ^ 3) -
          (8200 / Real.log 8200 ^ 2 + 3 * 8200 / Real.log 8200 ^ 3)) -
        (106 / 100 : ℝ) * (25000 / Real.log 25000 ^ 2 + 3 * 25000 / Real.log 25000 ^ 3) ≤
      121 := by nlinarith [Real.log_three_lt_d9, Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hth_x : Chebyshev.theta x / Real.log x ≤ (106 / 100 : ℝ) * x / Real.log x :=
    div_le_div_of_nonneg_right
      ((Chebyshev.theta_le_psi x).trans (psi_le_106_mul (he10_le.trans hx))) hlogx_pos.le
  have hpi_le : ((Nat.floor x).primeCounting : ℝ) ≤
      (106 / 100 : ℝ) * (x / Real.log x + x / Real.log x ^ 2 + 3 * x / Real.log x ^ 3) + 121 := by
    have h3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hm1 := mul_le_mul_of_nonneg_left hJ1 h3_nn
    have hm2 := mul_le_mul_of_nonneg_left hJ2 h3_nn
    have hm3 := mul_le_mul_of_nonneg_left hJ3 (by norm_num : (0 : ℝ) ≤ 106 / 100)
    have hlin : (106 / 100 : ℝ) * x / Real.log x +
        (106 / 100 : ℝ) * (x / Real.log x ^ 2 + 3 * x / Real.log x ^ 3) =
        (106 / 100 : ℝ) * (x / Real.log x + x / Real.log x ^ 2 + 3 * x / Real.log x ^ 3) := by ring
    linarith
  have hlogx_div : Real.log x / x ≤ (1013 / 100 : ℝ) / 25000 := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hx_pos (by norm_num : (0 : ℝ) < 25000))
    rw [Real.log_div hx_pos.ne' (by norm_num)] at hsub
    rw [div_le_div_iff₀ hx_pos (by norm_num)]; nlinarith
  have hinv1 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hlogx_ge
  have hinv2 := div_le_div_of_nonneg_left (a := (3 : ℝ)) (by norm_num) (by norm_num)
    (pow_le_pow_left₀ (by norm_num) hlogx_ge 2)
  have hfactor :
      (106 / 100 : ℝ) * (x / Real.log x + x / Real.log x ^ 2 + 3 * x / Real.log x ^ 3) + 121 =
      (x / Real.log x) * ((106 / 100 : ℝ) * (1 + 1 / Real.log x + 3 / Real.log x ^ 2) +
        121 * (Real.log x / x)) := by field_simp [hx_pos.ne', hlogx_pos.ne']
  have hfinal := mul_le_mul_of_nonneg_left
    (show (106 / 100 : ℝ) * (1 + 1 / Real.log x + 3 / Real.log x ^ 2) +
        121 * (Real.log x / x) ≤ 5 / 4 by linarith)
    (div_nonneg hx_pos.le hlogx_pos.le)
  linarith [show (x / Real.log x) * (5 / 4 : ℝ) = (5 / 4 : ℝ) * x / Real.log x by ring]

/-! ### 4. Sharp $5 / 4$ Upper Bound Away from $113$: Finite Verification ($2 \le n < 25000$) -/

private def offsets30 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

private def blk30 (k : ℕ) : ℕ :=
  let b := 30 * k
  piBit (b + 1) + piBit (b + 7) + piBit (b + 11) + piBit (b + 13) +
  piBit (b + 17) + piBit (b + 19) + piBit (b + 23) + piBit (b + 29)

private lemma sum_block30_le {k : ℕ} (hk : 6 ≤ k) :
    ∑ j ∈ Finset.range 30, piBit (30 * k + j) ≤ blk30 k := by
  have hzero : ∀ j ∈ Finset.range 30, j ∉ offsets30 → piBit (30 * k + j) = 0 := by
    intro j hj hnot
    have hdiv : j % 2 = 0 ∨ j % 3 = 0 ∨ j % 5 = 0 :=
      (by decide : ∀ r < 30, r ∉ offsets30 → r % 2 = 0 ∨ r % 3 = 0 ∨ r % 5 = 0)
        j (Finset.mem_range.mp hj) hnot
    have hf : isPrimeCand (30 * k + j) = false := by
      unfold isPrimeCand; rw [ite_eq_right_iff.mpr (by omega)]
      rcases hdiv with h2 | h3 | h5
      · simp [show (30 * k + j) % 2 = 0 by omega]
      · simp [show (30 * k + j) % 3 = 0 by omega]
      · simp [show (30 * k + j) % 5 = 0 by omega]
    simp [piBit, hf]
  rw [← Finset.sum_subset (by decide : offsets30 ⊆ Finset.range 30) hzero]
  have hsum : ∑ j ∈ offsets30, piBit (30 * k + j) = blk30 k := by
    simp only [offsets30, blk30]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; omega
  omega

private def piPt125Ok (n acc : ℕ) : Bool := n == 113 || decide (acc * logUb100k n ≤ 125000 * n)

private def piBlk125Ok (k acc : ℕ) : Bool :=
  decide (acc * logUb100k (30 * k) ≤ 125000 * (30 * k))

private lemma piPt0 : chkBin piBit piPt125Ok 9 199 3 1 = some 46 := by decide

private lemma piPt1 : chkBin piBit piPt125Ok 9 199 202 46 = some 78 := by decide

private lemma piPt2 : chkBin piBit piPt125Ok 9 199 401 78 = some 109 := by decide

private lemma chkPi113 : chkBin piBit (fun _ _ ↦ true) 8 111 3 1 = some 30 := by decide

private lemma piBlk0 : chkBin blk30 piBlk125Ok 9 204 20 109 = some 867 := by decide

private lemma piBlk1 : chkBin blk30 piBlk125Ok 9 204 224 867 = some 1530 := by decide

private lemma piBlk2 : chkBin blk30 piBlk125Ok 9 204 428 1530 = some 2156 := by decide

private lemma piBlk3 : chkBin blk30 piBlk125Ok 9 202 632 2156 = some 2763 := by decide

private lemma primeCounting_113_eq : (113 : ℕ).primeCounting = 30 := by
  have h1 := (chkBin_sound _ _ _ _ _ chkPi113).1
  have h2 := piCnt_add 2 111
  rw [piCnt_two] at h2; norm_num at h1 h2
  have h3 : piCnt 113 = 30 := by omega
  rwa [piCnt_eq_primeCounting (by decide)] at h3

private lemma primeCounting_le_five_fourths_of_cert {n a : ℕ} (ha3 : 3 ≤ a)
    (hcert : piCnt n * logUb100k a ≤ 125000 * a) :
    (n.primeCounting : ℝ) ≤ (5 / 4 : ℝ) * a / Real.log a := by
  have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  rw [le_div_iff₀ hlog_pos]
  have hpi : (n.primeCounting : ℝ) ≤ piCnt n := by exact_mod_cast primeCounting_le_piCnt n
  have h1 := mul_le_mul hpi (log_le_logUb100k (by omega : 1 ≤ a)) hlog_pos.le (Nat.cast_nonneg _)
  have hcertR : (piCnt n : ℝ) * (logUb100k a : ℝ) ≤ 125000 * (a : ℝ) := by exact_mod_cast hcert
  linarith

private lemma primeCounting_le_five_fourths_mid {n : ℕ} (hn3 : 3 ≤ n) (hn25 : n < 25000)
    (hn113 : n ≠ 113) :
    (n.primeCounting : ℝ) ≤ (5 / 4 : ℝ) * n / Real.log n := by
  have hp01 := checkAcc_concat (chkBin_sound _ _ _ _ _ piPt0) (chkBin_sound _ _ _ _ _ piPt1)
  have hp02 := checkAcc_concat hp01 (chkBin_sound _ _ _ _ _ piPt2)
  have hpi599 : piCnt 599 = 109 := by
    have hs := piCnt_add 2 597; have hsum := hp02.1
    rw [piCnt_two] at hs; norm_num at hs hsum; omega
  by_cases h600 : n < 600
  · refine primeCounting_le_five_fourths_of_cert hn3 ?_
    have hok := hp02.2 (n - 3) (by omega)
    simp only [piPt125Ok, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      show 3 + (n - 3) = n by omega, show n - 3 + 1 = n - 2 by omega] at hok
    have hs := piCnt_add 2 (n - 2); rw [piCnt_two, show 2 + (n - 2) = n by omega] at hs
    rw [hs]; exact hok.resolve_left hn113
  · set k := n / 30; have hk20 : 20 ≤ k := by omega
    have hpi_mono : (n.primeCounting : ℝ) ≤ ((30 * k + 29).primeCounting : ℝ) := by
      exact_mod_cast Nat.monotone_primeCounting (by omega : n ≤ 30 * k + 29)
    have hdiv_mono : (5 / 4 : ℝ) * ((30 * k : ℕ) : ℝ) / Real.log ((30 * k : ℕ) : ℝ) ≤
        (5 / 4 : ℝ) * n / Real.log n := by
      rcases eq_or_lt_of_le (Nat.mul_div_le n 30) with heq | hlt
      · simp only [k]; rw [heq]
      · rw [mul_div_assoc (5 / 4 : ℝ), mul_div_assoc (5 / 4 : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (div_log_lt_div_log (by exact_mod_cast (by omega : 3 ≤ 30 * k))
            (by exact_mod_cast hlt)).le (by norm_num)
    refine hpi_mono.trans (le_trans ?_ hdiv_mono)
    refine primeCounting_le_five_fourths_of_cert (by omega) ?_
    have hblock_le : ∀ d : ℕ,
        piCnt (30 * (20 + d) + 29) ≤ 109 + ∑ j ∈ Finset.range (d + 1), blk30 (20 + j) := by
      intro d; induction d with
      | zero =>
        have hs := piCnt_add 599 30; rw [hpi599, show 599 + 30 = 30 * 20 + 29 by norm_num] at hs
        have hb := sum_block30_le (k := 20) (by omega)
        have hsh : ∑ j ∈ Finset.range 30, piBit (599 + 1 + j) =
            ∑ j ∈ Finset.range 30, piBit (30 * 20 + j) := Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [zero_add, Finset.sum_range_one, add_zero]; omega
      | succ r ih =>
        have hs := piCnt_add (30 * (20 + r) + 29) 30
        rw [show 30 * (20 + r) + 29 + 30 = 30 * (20 + (r + 1)) + 29 by omega] at hs
        have hb := sum_block30_le (k := 20 + (r + 1)) (by omega)
        have hsh : ∑ j ∈ Finset.range 30, piBit (30 * (20 + r) + 29 + 1 + j) =
            ∑ j ∈ Finset.range 30, piBit (30 * (20 + (r + 1)) + j) :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [Finset.sum_range_succ]; omega
    have hb01 := checkAcc_concat (chkBin_sound _ _ _ _ _ piBlk0) (chkBin_sound _ _ _ _ _ piBlk1)
    have hb02 := checkAcc_concat hb01 (chkBin_sound _ _ _ _ _ piBlk2)
    have hb03 := checkAcc_concat hb02 (chkBin_sound _ _ _ _ _ piBlk3)
    have hok := hb03.2 (k - 20) (by omega)
    simp only [piBlk125Ok, decide_eq_true_eq, show 20 + (k - 20) = k by omega] at hok
    have hbk := hblock_le (k - 20); rw [show 20 + (k - 20) = k by omega] at hbk
    exact (Nat.mul_le_mul_right _ hbk).trans hok

private lemma five_fourths_lt_rosserConstant : (5 / 4 : ℝ) < 30 * Real.log 113 / 113 := by
  have hlog113 : (4720000 : ℝ) / 1000000 ≤ Real.log 113 := le_log_d6 (y := 113) (a := 4720000)
  norm_num at hlog113
  linarith

end ExplicitPrimeBounds

namespace Nat

/-! ### 5. Public Sharp Rosser–Schoenfeld Prime-Counting Bounds -/

/-- **Sharp Rosser–Schoenfeld prime-counting lower bound**: for every natural number $n \ge 11$,
$\frac{n}{\log n} < \pi(n)$. -/
theorem div_log_lt_primeCounting_of_eleven_le {n : ℕ} (hn : 11 ≤ n) :
    (n : ℝ) / Real.log n < (n.primeCounting : ℝ) := by
  by_cases h59 : 59 ≤ n
  · have hRS := Nat.div_log_mul_le_primeCounting h59
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hdiv_pos : 0 < (n : ℝ) / Real.log n := _root_.div_pos (by linarith) hlog_pos
    have hfac : (1 : ℝ) < 1 + 1 / (2 * Real.log n) := by
      linarith [_root_.div_pos zero_lt_one (by linarith : 0 < 2 * Real.log (n : ℝ))]
    have hlt : (n : ℝ) / Real.log n < (n : ℝ) / Real.log n * (1 + 1 / (2 * Real.log n)) := by
      simpa using mul_lt_mul_of_pos_left hfac hdiv_pos
    exact lt_of_lt_of_le hlt hRS
  · exact ExplicitPrimeBounds.div_log_lt_primeCounting_small hn (by omega)

/-- **Sharp Rosser–Schoenfeld real-argument prime-counting lower bound**: for every real number
$x \ge 17$, $\frac{x}{\log x} < \pi(\lfloor x \rfloor_+)$. -/
theorem div_log_lt_primeCounting_floor {x : ℝ} (hx : 17 ≤ x) :
    x / Real.log x < ((Nat.floor x).primeCounting : ℝ) := by
  by_cases h59 : 59 ≤ x
  · have hRS := Nat.div_log_mul_le_primeCounting_floor h59
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hdiv_pos : 0 < x / Real.log x := _root_.div_pos (by linarith) hlog_pos
    have hfac : (1 : ℝ) < 1 + 1 / (2 * Real.log x) := by
      linarith [_root_.div_pos zero_lt_one (by linarith : 0 < 2 * Real.log x)]
    have hlt : x / Real.log x < x / Real.log x * (1 + 1 / (2 * Real.log x)) := by
      simpa using mul_lt_mul_of_pos_left hfac hdiv_pos
    exact lt_of_lt_of_le hlt hRS
  · exact ExplicitPrimeBounds.div_log_lt_primeCounting_floor_small hx (not_le.mp h59)

/-- **Sharp Rosser–Schoenfeld $5 / 4$ prime-counting upper bound away from $113$**: for every
natural number $n \ge 2$ with $n \ne 113$, $\pi(n) \le \frac{5}{4} \frac{n}{\log n}$. -/
theorem primeCounting_le_five_fourths_mul_div_log_of_ne_113 {n : ℕ} (hn : 2 ≤ n) (hn113 : n ≠ 113) :
    (n.primeCounting : ℝ) ≤ (5 / 4 : ℝ) * n / Real.log n := by
  by_cases hn2 : n = 2
  · subst hn2
    rw [show (2 : ℕ).primeCounting = 1 by decide, Nat.cast_one, Nat.cast_ofNat]
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    linarith [Real.log_two_lt_d9]
  · by_cases h25 : n < 25000
    · exact ExplicitPrimeBounds.primeCounting_le_five_fourths_mid (by omega) h25 hn113
    · simpa only [Nat.floor_natCast] using
        ExplicitPrimeBounds.primeCounting_floor_le_five_fourths_large (x := (n : ℝ))
          (by exact_mod_cast (by omega : 25000 ≤ n))

/-- **Strict Rosser–Schoenfeld prime-counting upper bound away from $113$**: for every natural
number $n \ge 2$ with $n \ne 113$,
$\pi(n) < \frac{30 \log 113}{113} \frac{n}{\log n}$. -/
theorem primeCounting_lt_rosserConstant_mul_div_log {n : ℕ} (hn : 2 ≤ n) (hn113 : n ≠ 113) :
    (n.primeCounting : ℝ) < (30 * Real.log 113 / 113) * n / Real.log n := by
  have hle := primeCounting_le_five_fourths_mul_div_log_of_ne_113 hn hn113
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hdiv_pos : 0 < (n : ℝ) / Real.log n := _root_.div_pos hn_pos hlog_pos
  have hmul := mul_lt_mul_of_pos_right ExplicitPrimeBounds.five_fourths_lt_rosserConstant hdiv_pos
  rw [mul_div_assoc', mul_div_assoc'] at hmul
  exact lt_of_le_of_lt hle hmul

/-- **Sharp integer Rosser–Schoenfeld prime-counting upper bound**: for every natural number
$n \ge 2$, $\pi(n) \le \frac{30 \log 113}{113} \frac{n}{\log n}$, with equality at $n = 113$. -/
theorem primeCounting_le_rosserConstant_mul_div_log {n : ℕ} (hn : 2 ≤ n) :
    (n.primeCounting : ℝ) ≤ (30 * Real.log 113 / 113) * n / Real.log n := by
  by_cases hn113 : n = 113
  · subst hn113
    rw [ExplicitPrimeBounds.primeCounting_113_eq, Nat.cast_ofNat]
    have hlog : Real.log (113 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num : (113 : ℝ) ≠ 0), mul_div_cancel_right₀ _ hlog]
  · exact (primeCounting_lt_rosserConstant_mul_div_log hn hn113).le

/-- **Sharp real-argument Rosser–Schoenfeld prime-counting upper bound**: for every real number
$x > 1$, $\pi(\lfloor x \rfloor_+) \le \frac{30 \log 113}{113} \frac{x}{\log x}$. -/
theorem primeCounting_floor_le_rosserConstant_mul_div_log {x : ℝ} (hx : 1 < x) :
    ((Nat.floor x).primeCounting : ℝ) ≤ (30 * Real.log 113 / 113) * x / Real.log x := by
  set C : ℝ := 30 * Real.log 113 / 113
  have hC : (5 / 4 : ℝ) ≤ C := ExplicitPrimeBounds.five_fourths_lt_rosserConstant.le
  have hC_nn : 0 ≤ C := by linarith
  by_cases hx3 : x < 3
  · have hfl : Nat.floor x ≤ 2 := by
      have hlt : Nat.floor x < 3 := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hx3)
      omega
    have hpi : (Nat.floor x).primeCounting ≤ 1 :=
      (Nat.monotone_primeCounting hfl).trans (by decide : (2 : ℕ).primeCounting ≤ 1)
    have h1 : ((Nat.floor x).primeCounting : ℝ) ≤ 1 := by exact_mod_cast hpi
    have hdiv := ExplicitPrimeBounds.exp_one_le_div_log hx
    have hmul : C * Real.exp 1 ≤ C * x / Real.log x := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv hC_nn
    have h1e : (1 : ℝ) ≤ C * Real.exp 1 := by nlinarith [Real.exp_one_gt_d9]
    linarith
  · push Not at hx3
    set n := Nat.floor x
    have hn3 : 3 ≤ n := Nat.le_floor hx3
    have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hle := primeCounting_le_rosserConstant_mul_div_log (by omega : 2 ≤ n)
    have hdiv_mono : C * (n : ℝ) / Real.log n ≤ C * x / Real.log x := by
      rcases eq_or_lt_of_le hn_le_x with heq | hlt
      · rw [heq]
      · rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (ExplicitPrimeBounds.div_log_lt_div_log (by exact_mod_cast hn3) hlt).le hC_nn
    exact hle.trans hdiv_mono

end Nat
