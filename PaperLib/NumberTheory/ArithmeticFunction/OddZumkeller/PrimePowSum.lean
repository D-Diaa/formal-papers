module

public import PaperLib.NumberTheory.Analytic.ChebyshevDyadic
public import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.Asymptotics
public import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError

/-!
# Shifted-Prime Reciprocal, Brun–Titchmarsh, and Composite von Mangoldt Bounds

Analytic prime-power, Mertens reciprocal-log, Brun–Titchmarsh, and composite von Mangoldt sum
estimates for primes $p \in [p_k, p_{f(k)}]$ with shifted divisibility $d \mid p + 1$, supporting
the shifted-prime divisor excess lower bound in
`PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.Excess`.

## Main declarations

- `Nat.sum_primesLE_log_div_pred_le`, `Nat.sum_primes_Ioc_log_div_pred_le`:
  explicit Mertens first-theorem upper bounds for $\sum_{q \le Q} \frac{\log q}{q - 1}$ and
  dyadic/windowed intervals $(Q_1, Q_2]$.
- `Nat.card_primesInIcc_dvd_succ_le_primeCountingMod`,
  `Nat.card_primesInIcc_dvd_succ_le_div`, `Nat.log_mul_card_le_bt`:
  counting and Brun–Titchmarsh upper bounds for primes $p \in [P, P_f]$ satisfying $d \mid p + 1$.
- `Nat.sum_log_succ_eq_sum_vonMangoldt`, `Nat.sum_vonMangoldt_not_prime_le`:
  von Mangoldt expansion of $\sum_{p \in [P, P_f]} \log(p + 1)$ and quantitative bound
  $\le P_f / 20$ on the contribution of composite prime powers $d = q^a$ ($a \ge 2$).
-/

@[expose] public section

namespace Nat

open Finset ArithmeticFunction

section ShiftedPrimeCompositeBounds

private theorem minFac_prime_pow {q a : ℕ} (hq : q.Prime) (ha : 0 < a) :
    (q ^ a).minFac = q := by
  have hne1 : q ^ a ≠ 1 := ne_of_gt (one_lt_pow₀ hq.one_lt (by omega))
  have hmin_pr : (q ^ a).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (q ^ a).minFac ∣ q := hmin_pr.dvd_of_dvd_pow (Nat.minFac_dvd (q ^ a))
  exact ((Nat.dvd_prime hq).mp hdvd).resolve_left hmin_pr.ne_one

private theorem inv_mul_sqrt_le_two_div_sqrt_sub {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) * √(m : ℝ)) ≤ 2 / √((m : ℝ) - 1) - 2 / √(m : ℝ) := by
  have hy2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set y : ℝ := (m : ℝ)
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hsq0 : 0 < √y := Real.sqrt_pos.mpr hy0
  have hsq1 : 0 < √(y - 1) := Real.sqrt_pos.mpr hy1
  have hkey : (2 * y + 1) * √(y - 1) ≤ 2 * y * √y := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hy1.le, Real.sq_sqrt hy0.le]; nlinarith
  have hrw : (2 / √(y - 1) - 2 / √y) - 1 / (y * √y) =
      (2 * y * √y - (2 * y + 1) * √(y - 1)) / (y * √y * √(y - 1)) := by
    field_simp; ring
  have hnn : 0 ≤ (2 * y * √y - (2 * y + 1) * √(y - 1)) / (y * √y * √(y - 1)) :=
    div_nonneg (by linarith) (by positivity)
  linarith

private theorem sum_Icc_log_div_sq_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ n ∈ Icc a b, Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤ 4 / √((a : ℝ) - 1) := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  by_cases hab : a ≤ b
  · have hterm : ∀ n ∈ Icc a b,
        Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤ 4 / √((n : ℝ) - 1) - 4 / √(n : ℝ) := fun n hn ↦ by
      have hn2 : 2 ≤ n := ha.trans (mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hlog_le : Real.log (n : ℝ) ≤ 2 * √(n : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos hsq_pos
        rw [Real.log_sqrt hn_pos.le] at h1; linarith
      calc Real.log (n : ℝ) / (n : ℝ) ^ 2
          ≤ (2 * √(n : ℝ)) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hlog_le (sq_nonneg _)
        _ = 2 * (1 / ((n : ℝ) * √(n : ℝ))) := by
            have hmul : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            field_simp [hn_pos.ne', hsq_pos.ne']; nlinarith
        _ ≤ 2 * (2 / √((n : ℝ) - 1) - 2 / √(n : ℝ)) :=
            mul_le_mul_of_nonneg_left (inv_mul_sqrt_le_two_div_sqrt_sub hn2) (by norm_num)
        _ = 4 / √((n : ℝ) - 1) - 4 / √(n : ℝ) := by ring
    have htele : ∀ m : ℕ, a ≤ m →
        ∑ n ∈ Icc a m, (4 / √((n : ℝ) - 1) - 4 / √(n : ℝ)) =
          4 / √((a : ℝ) - 1) - 4 / √(m : ℝ) := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast; rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring]; ring
    calc ∑ n ∈ Icc a b, Real.log (n : ℝ) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Icc a b, (4 / √((n : ℝ) - 1) - 4 / √(n : ℝ)) := sum_le_sum hterm
      _ = 4 / √((a : ℝ) - 1) - 4 / √(b : ℝ) := htele b hab
      _ ≤ 4 / √((a : ℝ) - 1) := by linarith [show 0 ≤ 4 / √(b : ℝ) by positivity]
  · rw [Icc_eq_empty hab, sum_empty]; positivity

private theorem sum_inv_pow_Icc_two_le {q : ℕ} (hq : 2 ≤ q) (K : ℕ) :
    ∑ a ∈ Icc 2 K, (1 / ((q : ℝ) ^ a)) ≤ 2 / (q : ℝ) ^ 2 := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  by_cases hK : 2 ≤ K
  · have hsum : ∑ a ∈ Icc 2 K, (1 / (q : ℝ) ^ a) =
        (1 / (q : ℝ) ^ 2) * ∑ j ∈ range (K - 1), ((1 / (q : ℝ)) ^ j) := by
      rw [mul_sum]
      refine Finset.sum_bij (fun a _ ↦ a - 2) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
        (fun j hj ↦ ?_) (fun a ha ↦ ?_)
      · rw [mem_Icc] at ha; rw [mem_range]; omega
      · rw [mem_Icc] at ha₁ ha₂; omega
      · rw [mem_range] at hj; exact ⟨j + 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [mem_Icc] at ha
        rw [one_div_pow, one_div_mul_one_div, ← pow_add, show 2 + (a - 2) = a by omega]
    have hgeom : ∑ j ∈ range (K - 1), (1 / (q : ℝ)) ^ j ≤ 2 := by
      have hne : (1 / (q : ℝ)) ≠ 1 := fun h ↦ by
        have := (div_eq_one_iff_eq hq_pos.ne').mp h; linarith
      have hhalf : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hqR
      rw [geom_sum_eq hne, div_le_iff_of_neg (by linarith)]
      have hnn : 0 ≤ (1 / (q : ℝ)) ^ (K - 1) := by positivity
      linarith
    rw [hsum]
    calc (1 / (q : ℝ) ^ 2) * ∑ j ∈ range (K - 1), (1 / (q : ℝ)) ^ j
        ≤ (1 / (q : ℝ) ^ 2) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 / (q : ℝ) ^ 2 := by ring
  · rw [Icc_eq_empty hK, sum_empty]; positivity

private theorem sum_prime_pow_log_div_le {S : Finset ℕ} {lo hi L : ℕ} (hlo : 2 ≤ lo)
    (hS : ∀ d ∈ S, ∃ q a : ℕ, q.Prime ∧ lo ≤ q ∧ q ≤ hi ∧ 2 ≤ a ∧ a ≤ L ∧ d = q ^ a) :
    ∑ d ∈ S, Real.log (d.minFac : ℝ) / (d : ℝ) ≤ 8 / √((lo : ℝ) - 1) := by
  let pairs : Finset (ℕ × ℕ) := (primesInIcc lo hi) ×ˢ (Icc 2 L)
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 ^ p.2) (pairs : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    rcases mem_product.mp (mem_coe.mp hp₁) with ⟨hq₁, ha₁⟩
    rcases mem_product.mp (mem_coe.mp hp₂) with ⟨hq₂, ha₂⟩
    have hpr₁ : p₁.1.Prime := (mem_primesInIcc.mp hq₁).2.2
    have hpr₂ : p₂.1.Prime := (mem_primesInIcc.mp hq₂).2.2
    have ha₁' : 2 ≤ p₁.2 := (mem_Icc.mp ha₁).1
    have ha₂' : 2 ≤ p₂.2 := (mem_Icc.mp ha₂).1
    have hqeq : p₁.1 = p₂.1 := by
      have h1 := minFac_prime_pow hpr₁ (by omega : 0 < p₁.2)
      have h2 := minFac_prime_pow hpr₂ (by omega : 0 < p₂.2)
      rw [← h1, ← h2, heq]
    have haeq : p₁.2 = p₂.2 := by rw [hqeq] at heq; exact Nat.pow_right_injective hpr₂.two_le heq
    exact Prod.ext hqeq haeq
  have hsub : S ⊆ pairs.image (fun p : ℕ × ℕ ↦ p.1 ^ p.2) := fun d hd ↦ by
    obtain ⟨q, a, hq, hq1, hq2, ha1, ha2, rfl⟩ := hS d hd
    exact mem_image.mpr ⟨(q, a), mem_product.mpr ⟨mem_primesInIcc.mpr ⟨hq1, hq2, hq⟩,
      mem_Icc.mpr ⟨ha1, ha2⟩⟩, rfl⟩
  calc ∑ d ∈ S, Real.log (d.minFac : ℝ) / (d : ℝ)
      ≤ ∑ d ∈ pairs.image (fun p : ℕ × ℕ ↦ p.1 ^ p.2), Real.log (d.minFac : ℝ) / (d : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ by
          have := Real.log_natCast_nonneg d.minFac; positivity
    _ = ∑ p ∈ pairs, Real.log ((p.1 ^ p.2).minFac : ℝ) / ((p.1 ^ p.2 : ℕ) : ℝ) :=
        sum_image hinj
    _ = ∑ q ∈ primesInIcc lo hi, ∑ a ∈ Icc 2 L, Real.log (q : ℝ) / (q : ℝ) ^ a := by
        rw [sum_product]
        refine sum_congr rfl fun q hq ↦ sum_congr rfl fun a ha ↦ ?_
        have hqpr : q.Prime := (mem_primesInIcc.mp hq).2.2
        have ha2 : 2 ≤ a := (mem_Icc.mp ha).1
        rw [minFac_prime_pow hqpr (by omega), Nat.cast_pow]
    _ ≤ ∑ q ∈ primesInIcc lo hi, 2 * (Real.log (q : ℝ) / (q : ℝ) ^ 2) := by
        refine sum_le_sum fun q hq ↦ ?_
        have hqpr : q.Prime := (mem_primesInIcc.mp hq).2.2
        have h1 := sum_inv_pow_Icc_two_le hqpr.two_le L
        have h2 : ∑ a ∈ Icc 2 L, Real.log (q : ℝ) / (q : ℝ) ^ a =
            Real.log (q : ℝ) * ∑ a ∈ Icc 2 L, (1 / (q : ℝ) ^ a) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
        rw [h2]
        calc Real.log (q : ℝ) * ∑ a ∈ Icc 2 L, (1 / (q : ℝ) ^ a)
            ≤ Real.log (q : ℝ) * (2 / (q : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (Real.log_natCast_nonneg q)
          _ = 2 * (Real.log (q : ℝ) / (q : ℝ) ^ 2) := by ring
    _ ≤ ∑ n ∈ Icc lo hi, 2 * (Real.log (n : ℝ) / (n : ℝ) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg (fun q hq ↦ mem_Icc.mpr
          ⟨(mem_primesInIcc.mp hq).1, (mem_primesInIcc.mp hq).2.1⟩) fun n _ _ ↦ by
            have := Real.log_natCast_nonneg n; positivity
    _ = 2 * ∑ n ∈ Icc lo hi, Real.log (n : ℝ) / (n : ℝ) ^ 2 := (mul_sum ..).symm
    _ ≤ 2 * (4 / √((lo : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_log_div_sq_le lo hi hlo) (by norm_num)
    _ = 8 / √((lo : ℝ) - 1) := by ring

/-- Explicit Mertens first-theorem upper bound on $\sum_{q \le Q} \frac{\log q}{q - 1}$ for
`Q ≥ 2`. -/
theorem sum_primesLE_log_div_pred_le {Q : ℝ} (hQ : 2 ≤ Q) :
    ∑ q ∈ primesLE ⌊Q⌋₊, Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ Real.log Q + 15 := by
  have hm := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hQ)).2
  have hdiff : (∑ q ∈ primesLE ⌊Q⌋₊, Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ)) -
      ∑ q ∈ primesLE ⌊Q⌋₊, Real.log (q : ℝ) / (q : ℝ) ≤ 8 := by
    rw [← sum_sub_distrib]
    have hterm : ∀ q ∈ primesLE ⌊Q⌋₊,
        Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ) - Real.log (q : ℝ) / (q : ℝ) ≤
          2 * (Real.log (q : ℝ) / (q : ℝ) ^ 2) := fun q hq ↦ by
      have hpr : q.Prime := (mem_primesLE.mp hq).2
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hpr.two_le
      have hq_pos : (0 : ℝ) < q := by linarith
      rw [Nat.cast_sub hpr.one_le, Nat.cast_one]
      have hrew : Real.log (q : ℝ) / ((q : ℝ) - 1) - Real.log (q : ℝ) / (q : ℝ) =
          Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
        field_simp [hq_pos.ne', (show (q : ℝ) - 1 ≠ 0 by linarith)]; ring
      rw [hrew, mul_div_assoc', div_le_div_iff₀ (by nlinarith) (sq_pos_of_pos hq_pos)]
      have hsq : (q : ℝ) ^ 2 ≤ 2 * ((q : ℝ) * ((q : ℝ) - 1)) := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hsq (Real.log_natCast_nonneg q)]
    have hsub : primesLE ⌊Q⌋₊ ⊆ Icc 2 ⌊Q⌋₊ := fun q hq ↦
      mem_Icc.mpr ⟨(mem_primesLE.mp hq).2.two_le, (mem_primesLE.mp hq).1⟩
    have hsum := sum_Icc_log_div_sq_le 2 ⌊Q⌋₊ le_rfl
    push_cast at hsum; norm_num at hsum
    calc ∑ q ∈ primesLE ⌊Q⌋₊,
            (Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ) - Real.log (q : ℝ) / (q : ℝ))
        ≤ ∑ q ∈ primesLE ⌊Q⌋₊, 2 * (Real.log (q : ℝ) / (q : ℝ) ^ 2) := sum_le_sum hterm
      _ ≤ ∑ n ∈ Icc 2 ⌊Q⌋₊, 2 * (Real.log (n : ℝ) / (n : ℝ) ^ 2) :=
          sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ by
            have := Real.log_natCast_nonneg n; positivity
      _ = 2 * ∑ n ∈ Icc 2 ⌊Q⌋₊, Real.log (n : ℝ) / (n : ℝ) ^ 2 := (mul_sum ..).symm
      _ ≤ 8 := by linarith
  linarith

/-- Windowed Mertens first-theorem upper bound on $\sum_{Q_1 < q \le Q_2} \frac{\log q}{q - 1}$ for
`2 ≤ Q₁ ≤ Q₂`. -/
theorem sum_primes_Ioc_log_div_pred_le {Q₁ Q₂ : ℝ} (hQ₁ : 2 ≤ Q₁) (hQ₁₂ : Q₁ ≤ Q₂) :
    ∑ q ∈ (primesLE ⌊Q₂⌋₊).filter (fun q : ℕ ↦ Q₁ < (q : ℝ)),
        Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ) ≤
      Real.log Q₂ - Real.log Q₁ + 22 := by
  have hm₁ := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hQ₁)).1
  have hm₂ := sum_primesLE_log_div_pred_le (hQ₁.trans hQ₁₂)
  have hpart : (primesLE ⌊Q₂⌋₊).filter (fun q : ℕ ↦ ¬ Q₁ < (q : ℝ)) = primesLE ⌊Q₁⌋₊ := by
    ext q; simp only [mem_filter, mem_primesLE, not_lt]
    refine ⟨fun ⟨⟨_, hpr⟩, hle⟩ ↦ ⟨Nat.le_floor hle, hpr⟩, fun ⟨hq, hpr⟩ ↦ ?_⟩
    have hqR : (q : ℝ) ≤ Q₁ := (Nat.cast_le.mpr hq).trans (Nat.floor_le (by linarith))
    exact ⟨⟨Nat.le_floor (hqR.trans hQ₁₂), hpr⟩, hqR⟩
  have hsplit := (sum_filter_add_sum_filter_not (primesLE ⌊Q₂⌋₊)
    (fun q : ℕ ↦ Q₁ < (q : ℝ)) (fun q ↦ Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ))).symm
  rw [hpart] at hsplit
  have hlow : ∑ q ∈ primesLE ⌊Q₁⌋₊, Real.log (q : ℝ) / (q : ℝ) ≤
      ∑ q ∈ primesLE ⌊Q₁⌋₊, Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ) := by
    refine sum_le_sum fun q hq ↦ ?_
    have hpr : q.Prime := (mem_primesLE.mp hq).2
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
      have := hpr.two_le; exact_mod_cast (by omega : 0 < q - 1)
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg q) hq1_pos
      (by exact_mod_cast Nat.sub_le q 1)
  linarith

/-- The count of primes `p ∈ [P, Pf]` satisfying `d ∣ p + 1` is at most
`Nat.primeCountingMod Pf d (-1)`. -/
theorem card_primesInIcc_dvd_succ_le_primeCountingMod {P Pf d : ℕ} :
    ((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card ≤
      Nat.primeCountingMod (Pf : ℝ) d (-1) := by
  rw [Nat.primeCountingMod_def, Nat.floor_natCast]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases mem_filter.mp hp with ⟨hpI, hdvd⟩
  rcases mem_primesInIcc.mp hpI with ⟨_, hpPf, hpr⟩
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, hpPf⟩, hpr, ?_⟩
  rw [Int.modEq_iff_dvd]
  have hdvdZ : (d : ℤ) ∣ (p : ℤ) + 1 := by exact_mod_cast hdvd
  have hsub : (-1 : ℤ) - (p : ℤ) = -((p : ℤ) + 1) := by ring
  rw [hsub]; exact hdvdZ.neg_right

/-- Elementary quotient bound: the count of primes `p ∈ [P, Pf]` satisfying `d ∣ p + 1` (`1 ≤ d`)
is at most `(Pf + 1) / d`. -/
theorem card_primesInIcc_dvd_succ_le_div {P Pf d : ℕ} (hd : 1 ≤ d) :
    ((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card ≤ (Pf + 1) / d := by
  let S := (primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)
  have hinj : Set.InjOn (fun p ↦ (p + 1) / d) (S : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have hd₁ : d ∣ p₁ + 1 := (mem_filter.mp (mem_coe.mp hp₁)).2
    have hd₂ : d ∣ p₂ + 1 := (mem_filter.mp (mem_coe.mp hp₂)).2
    have : p₁ + 1 = p₂ + 1 := by rw [← Nat.div_mul_cancel hd₁, ← Nat.div_mul_cancel hd₂, heq]
    omega
  have hmaps : ∀ p ∈ S, (p + 1) / d ∈ Icc 1 ((Pf + 1) / d) := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hpI, hdvd⟩
    rcases mem_primesInIcc.mp hpI with ⟨_, hpPf, _⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd,
      Nat.div_le_div_right (by omega)⟩
  calc S.card ≤ (Icc 1 ((Pf + 1) / d)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (Pf + 1) / d := by simp [Nat.card_Icc]

/-- Brun–Titchmarsh weighted upper bound for a prime `q < Pf` satisfying
`log Pf / 4 ≤ log (Pf / q)`:
`log q * #{p ∈ [P, Pf] : p prime, q ∣ p + 1} ≤ 36 * (Pf / log Pf) * (log q / (q - 1))`. -/
theorem log_mul_card_le_bt {P Pf q : ℕ} (hq : q.Prime) (hq_lt : (q : ℝ) < (Pf : ℝ))
    (hlog_div : Real.log (Pf : ℝ) / 4 ≤ Real.log ((Pf : ℝ) / (q : ℝ)))
    (hlogx_pos : 0 < Real.log (Pf : ℝ)) :
    Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
      36 * ((Pf : ℝ) / Real.log (Pf : ℝ)) * (Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
  have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    have := hq.two_le; exact_mod_cast (by omega : 0 < q - 1)
  have hx_nn : (0 : ℝ) ≤ (Pf : ℝ) := Nat.cast_nonneg Pf
  have hbt := Nat.primeCountingMod_le_nine_mul_div hq.one_le (-1) hq_lt
  rw [Nat.totient_prime hq] at hbt
  have hcnt : (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
      36 * ((Pf : ℝ) / Real.log (Pf : ℝ)) * (1 / ((q - 1 : ℕ) : ℝ)) := by
    calc (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ)
        ≤ (Nat.primeCountingMod (Pf : ℝ) q (-1) : ℝ) := by
          exact_mod_cast card_primesInIcc_dvd_succ_le_primeCountingMod (P := P) (Pf := Pf)
      _ ≤ 9 * ((Pf : ℝ) / (((q - 1 : ℕ) : ℝ) * Real.log ((Pf : ℝ) / (q : ℝ)))) := hbt
      _ ≤ 9 * ((Pf : ℝ) / (((q - 1 : ℕ) : ℝ) * (Real.log (Pf : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx_nn (by positivity)
            (mul_le_mul_of_nonneg_left hlog_div hq1_pos.le)) (by norm_num)
      _ = 36 * ((Pf : ℝ) / Real.log (Pf : ℝ)) * (1 / ((q - 1 : ℕ) : ℝ)) := by ring
  calc Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ)
      ≤ Real.log (q : ℝ) *
          (36 * ((Pf : ℝ) / Real.log (Pf : ℝ)) * (1 / ((q - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hcnt (Real.log_natCast_nonneg q)
    _ = 36 * ((Pf : ℝ) / Real.log (Pf : ℝ)) * (Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ)) := by ring

/-- Exact von Mangoldt double-counting identity for $\sum_{p \in [P, P_f]} \log(p + 1)$. -/
theorem sum_log_succ_eq_sum_vonMangoldt (P Pf : ℕ) :
    ∑ p ∈ primesInIcc P Pf, Real.log ((p + 1 : ℕ) : ℝ) =
      ∑ d ∈ Icc 2 (Pf + 1),
        Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ) := by
  have hinner : ∀ p ∈ primesInIcc P Pf,
      Real.log ((p + 1 : ℕ) : ℝ) =
        ∑ d ∈ Icc 2 (Pf + 1), if d ∣ p + 1 then Λ d else 0 := fun p hp ↦ by
    rw [← vonMangoldt_sum, ← sum_filter]
    refine (sum_subset (fun d hd ↦ ?_) (fun d hd hnot ↦ ?_)).symm
    · rcases mem_filter.mp hd with ⟨_, hdvd⟩
      exact mem_divisors.mpr ⟨hdvd, by omega⟩
    · have hdvd : d ∣ p + 1 := dvd_of_mem_divisors hd
      have hpPf : p ≤ Pf := (mem_primesInIcc.mp hp).2.1
      have hd_le : d ≤ Pf + 1 := (Nat.le_of_dvd (by omega) hdvd).trans (by omega)
      have hd_pos : 0 < d := pos_of_mem_divisors hd
      have hd_eq1 : d = 1 := by
        by_contra hne
        exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hd_le⟩, hdvd⟩)
      subst hd_eq1; simp
  rw [sum_congr rfl hinner, sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

private theorem vonMangoldt_not_prime_pow_fac {d : ℕ} (hnp : ¬ d.Prime) (hne : Λ d ≠ 0) :
    ∃ q a : ℕ, q.Prime ∧ 2 ≤ a ∧ d = q ^ a ∧ Λ d = Real.log (q : ℝ) := by
  have hpp : IsPrimePow d := by by_contra hnot; exact hne (vonMangoldt_eq_zero_iff.mpr hnot)
  rw [isPrimePow_nat_iff] at hpp
  rcases hpp with ⟨q, a, hq, ha, rfl⟩
  have ha2 : 2 ≤ a := by
    rcases eq_or_lt_of_le (show 1 ≤ a by omega) with rfl | hgt
    · rw [pow_one] at hnp; exact absurd hq hnp
    · omega
  exact ⟨q, a, hq, ha2, rfl, by rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hq]⟩

private theorem sum_vonMangoldt_not_prime_lo_le {P Pf : ℕ}
    (hPf : Real.exp 100000 ≤ (Pf : ℝ)) :
    ∑ d ∈ ((Icc 2 (Pf + 1)).filter (fun d ↦ ¬ d.Prime)).filter (· ≤ ⌊√(Pf : ℝ)⌋₊),
        Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ) ≤
      (Pf : ℝ) / 40 := by
  classical
  set x : ℝ := (Pf : ℝ)
  set M : ℕ := ⌊√x⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hPf
  have hlogx_ge : (100000 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 100000]; exact Real.log_le_log (Real.exp_pos 100000) hPf
  have hlogx_pos : 0 < Real.log x := by linarith
  have hM_le : (M : ℝ) ≤ √x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsqrt_gt1 : 1 < √x := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.add_one_le_exp (100000 : ℝ)]
  let S₀ := ((Icc 2 (Pf + 1)).filter (fun d ↦ ¬ d.Prime)).filter (· ≤ M)
  let P_lo := S₀.filter (fun d ↦ ∃ q a, q.Prime ∧ 2 ≤ a ∧ d = q ^ a)
  have hfilt_eq : ∑ d ∈ S₀, Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ) =
      ∑ d ∈ P_lo, Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ) := by
    refine (sum_subset (filter_subset _ _) fun d hd hnot ↦ ?_).symm
    by_cases hne : Λ d = 0
    · simp [hne]
    · obtain ⟨q, a, hq, ha2, rfl, _⟩ :=
        vonMangoldt_not_prime_pow_fac (mem_filter.mp (mem_filter.mp hd).1).2 hne
      exact absurd (mem_filter.mpr ⟨hd, q, a, hq, ha2, rfl⟩) hnot
  have hpt : ∀ d ∈ P_lo,
      Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ) ≤
        (36 * x / Real.log x) * (Real.log (d.minFac : ℝ) / (d : ℝ)) := fun d hd ↦ by
    rcases mem_filter.mp hd with ⟨hdM, q, a, hq, ha2, rfl⟩
    have hdM' : q ^ a ≤ M := (mem_filter.mp hdM).2
    rw [minFac_prime_pow hq (by omega), vonMangoldt_apply_pow (by omega),
      vonMangoldt_apply_prime hq]
    have hqa_le_sqrt : ((q ^ a : ℕ) : ℝ) ≤ √x := (Nat.cast_le.mpr hdM').trans hM_le
    have hqa_lt_x : ((q ^ a : ℕ) : ℝ) < x := by nlinarith [Real.mul_self_sqrt hx_pos.le]
    have hqa_pos : (0 : ℝ) < ((q ^ a : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos a)
    have hdiv_ge : √x ≤ x / ((q ^ a : ℕ) : ℝ) := by
      rw [le_div_iff₀ hqa_pos]; nlinarith [Real.mul_self_sqrt hx_pos.le]
    have hlog_div : Real.log x / 2 ≤ Real.log (x / ((q ^ a : ℕ) : ℝ)) := by
      rw [← Real.log_sqrt hx_pos.le]; exact Real.log_le_log (by positivity) hdiv_ge
    have htot_ge : ((q ^ a : ℕ) : ℝ) / 2 ≤ ((q ^ a).totient : ℝ) := by
      rw [Nat.totient_prime_pow hq (by omega : 0 < a)]
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      have hqa_eq : ((q ^ a : ℕ) : ℝ) = (q : ℝ) ^ (a - 1) * (q : ℝ) := by
        push_cast; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hsub : ((q ^ (a - 1) * (q - 1) : ℕ) : ℝ) = (q : ℝ) ^ (a - 1) * ((q : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq.one_le, Nat.cast_one]
      rw [hqa_eq, hsub]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ q by linarith) (a - 1)]
    have hbt := Nat.primeCountingMod_le_nine_mul_div (Nat.one_le_pow a q hq.pos) (-1) hqa_lt_x
    have hcnt : (((primesInIcc P Pf).filter (fun p ↦ q ^ a ∣ p + 1)).card : ℝ) ≤
        36 * x / (((q ^ a : ℕ) : ℝ) * Real.log x) := by
      calc (((primesInIcc P Pf).filter (fun p ↦ q ^ a ∣ p + 1)).card : ℝ)
          ≤ (Nat.primeCountingMod x (q ^ a) (-1) : ℝ) := by
            exact_mod_cast card_primesInIcc_dvd_succ_le_primeCountingMod (P := P) (Pf := Pf)
        _ ≤ 9 * (x / (((q ^ a).totient : ℝ) * Real.log (x / ((q ^ a : ℕ) : ℝ)))) := hbt
        _ ≤ 9 * (x / ((((q ^ a : ℕ) : ℝ) / 2) * (Real.log x / 2))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx_pos.le (by positivity)
              (mul_le_mul htot_ge hlog_div (by positivity) (Nat.cast_nonneg _))) (by norm_num)
        _ = 36 * x / (((q ^ a : ℕ) : ℝ) * Real.log x) := by ring
    calc Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ^ a ∣ p + 1)).card : ℝ)
        ≤ Real.log (q : ℝ) * (36 * x / (((q ^ a : ℕ) : ℝ) * Real.log x)) :=
          mul_le_mul_of_nonneg_left hcnt (Real.log_natCast_nonneg q)
      _ = (36 * x / Real.log x) * (Real.log (q : ℝ) / ((q ^ a : ℕ) : ℝ)) := by ring
  have hsum_pp : ∑ d ∈ P_lo, Real.log (d.minFac : ℝ) / (d : ℝ) ≤ 8 := by
    have h := sum_prime_pow_log_div_le (S := P_lo) (lo := 2) (hi := M) (L := Nat.log 2 M + 1)
      le_rfl fun d hd ↦ by
        rcases mem_filter.mp hd with ⟨hdM, q, a, hq, ha2, rfl⟩
        have hqaM : q ^ a ≤ M := (mem_filter.mp hdM).2
        have haM : a ≤ Nat.log 2 M + 1 := by
          have h2a : 2 ^ a ≤ M := (Nat.pow_le_pow_left hq.two_le a).trans hqaM
          have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self one_lt_two M
          by_contra hgt; push Not at hgt
          have := Nat.pow_le_pow_right Nat.two_pos hgt; omega
        exact ⟨q, a, hq, hq.two_le, (Nat.le_self_pow (by omega) q).trans hqaM, ha2, haM, rfl⟩
    push_cast at h; norm_num at h; exact h
  rw [hfilt_eq]
  calc ∑ d ∈ P_lo, Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ)
      ≤ ∑ d ∈ P_lo, (36 * x / Real.log x) * (Real.log (d.minFac : ℝ) / (d : ℝ)) := sum_le_sum hpt
    _ = (36 * x / Real.log x) * ∑ d ∈ P_lo, Real.log (d.minFac : ℝ) / (d : ℝ) := (mul_sum ..).symm
    _ ≤ (36 * x / Real.log x) * 8 := mul_le_mul_of_nonneg_left hsum_pp (by positivity)
    _ = 288 * x / Real.log x := by ring
    _ ≤ x / 40 := by rw [div_le_div_iff₀ hlogx_pos (by norm_num)]; nlinarith

private theorem sum_primePow_hi_small_minFac_le {Pf : ℕ}
    (hPf : Real.exp 100000 ≤ (Pf : ℝ)) {P_hi : Finset ℕ}
    (hP_hi : ∀ d ∈ P_hi,
      ⌊√(Pf : ℝ)⌋₊ < d ∧ d ≤ Pf + 1 ∧ ∃ q a : ℕ, q.Prime ∧ 2 ≤ a ∧ d = q ^ a) :
    ∑ d ∈ P_hi.filter (fun d ↦ d.minFac ≤ ⌊√(√(Pf : ℝ))⌋₊),
        Real.log (d.minFac : ℝ) / (d : ℝ) ≤
      1 / 200 := by
  set x : ℝ := (Pf : ℝ)
  set M : ℕ := ⌊√x⌋₊
  set N₀ : ℕ := ⌊√(√x)⌋₊
  set L : ℕ := Nat.log 2 (Pf + 1) + 1
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hPf
  have hx_ge2 : 2 ≤ x := by linarith [Real.add_one_le_exp (100000 : ℝ)]
  have hlogx_ge : (100000 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 100000]; exact Real.log_le_log (Real.exp_pos 100000) hPf
  have hlogx_pos : 0 < Real.log x := by linarith
  have h400 : Real.exp 400 ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hPf
  have h200 : Real.exp 200 ≤ √x := by
    rw [Real.le_sqrt (Real.exp_pos _).le hx_pos.le, sq, ← Real.exp_add]
    exact (by norm_num : (200 : ℝ) + 200 = 400) ▸ h400
  have hN₀_le : (N₀ : ℝ) ≤ √(√x) := Nat.floor_le (Real.sqrt_nonneg _)
  have hM_half : √x / 2 ≤ (M : ℝ) := by
    have h1 : √x - 1 ≤ (M : ℝ) := (Nat.sub_one_lt_floor _).le
    have h2 : (2 : ℝ) ≤ √x := by
      rw [Real.le_sqrt (by norm_num) hx_pos.le]; norm_num
      linarith [Real.add_one_le_exp (100000 : ℝ)]
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_half
  have haL_of : ∀ {q a : ℕ}, q.Prime → q ^ a ≤ Pf + 1 → a ≤ L := fun {q a} hq hqa ↦ by
    have h2a : 2 ^ a ≤ Pf + 1 := (Nat.pow_le_pow_left hq.two_le a).trans hqa
    have hlt : Pf + 1 < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two (Pf + 1)
    by_contra hgt; push Not at hgt
    have := Nat.pow_le_pow_right Nat.two_pos hgt; omega
  let pairsA : Finset (ℕ × ℕ) := (Icc 2 N₀) ×ˢ (Icc 2 L)
  have hsubA : P_hi.filter (fun d ↦ d.minFac ≤ N₀) ⊆
      pairsA.image (fun p : ℕ × ℕ ↦ p.1 ^ p.2) := fun d hd ↦ by
    rcases mem_filter.mp hd with ⟨hdHi, hminN⟩
    rcases hP_hi d hdHi with ⟨_, hqa_le, q, a, hq, ha2, rfl⟩
    rw [minFac_prime_pow hq (by omega)] at hminN
    exact mem_image.mpr ⟨(q, a), mem_product.mpr ⟨mem_Icc.mpr ⟨hq.two_le, hminN⟩,
      mem_Icc.mpr ⟨ha2, haL_of hq hqa_le⟩⟩, rfl⟩
  have hcardA : ((P_hi.filter (fun d ↦ d.minFac ≤ N₀)).card : ℝ) ≤ (N₀ : ℝ) * (L : ℝ) := by
    have h1 : (P_hi.filter (fun d ↦ d.minFac ≤ N₀)).card ≤ pairsA.card :=
      (card_le_card hsubA).trans Finset.card_image_le
    have h2 : pairsA.card ≤ N₀ * L := by
      rw [card_product, Nat.card_Icc, Nat.card_Icc]; exact Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast (h1.trans h2)
  have htermA : ∀ d ∈ P_hi.filter (fun d ↦ d.minFac ≤ N₀),
      Real.log (d.minFac : ℝ) / (d : ℝ) ≤ Real.log x / (M : ℝ) := fun d hd ↦ by
    rcases mem_filter.mp hd with ⟨hdHi, _⟩
    rcases hP_hi d hdHi with ⟨hM_lt, hqa_le, q, a, hq, ha2, rfl⟩
    rw [minFac_prime_pow hq (by omega)]
    have hq_le_Pf : q ≤ Pf := by
      have h2 : q * 2 ≤ q ^ a :=
        (Nat.mul_le_mul_left q hq.two_le).trans ((sq q).symm ▸ Nat.pow_le_pow_right hq.pos ha2)
      omega
    exact div_le_div₀ hlogx_pos.le
      (Real.log_le_log (Nat.cast_pos.mpr hq.pos) (Nat.cast_le.mpr hq_le_Pf))
      hM_pos (by exact_mod_cast hM_lt.le)
  have hL_le : (L : ℝ) ≤ 4 * Real.log x := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (Pf + 1)) ≤ ((Pf + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : Pf + 1 ≠ 0)
    have hlog_pow := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog_pow
    have hlog2x : Real.log ((Pf + 1 : ℕ) : ℝ) ≤ Real.log x + 1 := by
      calc Real.log ((Pf + 1 : ℕ) : ℝ) ≤ Real.log (2 * x) :=
            Real.log_le_log (by positivity)
              (by push_cast; linarith [Real.add_one_le_exp (100000 : ℝ)])
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
        _ ≤ Real.log x + 1 := by linarith [Real.log_two_le_one]
    have hlog_nat : (Nat.log 2 (Pf + 1) : ℝ) ≤ 2 * (Real.log x + 1) := by
      nlinarith [Real.half_le_log_two]
    dsimp only [L]; push_cast; linarith
  have hlogx_le_fourth : (Real.log x) ^ 2 ≤ √(√x) / 10000 := by
    have h3 := Real.pow_div_factorial_le_exp (Real.log x / 4) (by positivity) 4
    norm_num [Nat.factorial] at h3
    have heq4 : Real.exp (Real.log x / 4) = √(√x) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le,
        Real.rpow_def_of_pos hx_pos]
      congr 1; ring
    rw [heq4] at h3
    have h4 : (Real.log x) ^ 4 / 6144 ≤ √(√x) := by linarith
    have h2 : (100000 : ℝ) ^ 2 * (Real.log x) ^ 2 ≤ (Real.log x) ^ 4 := by
      have : (100000 : ℝ) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log x)]
    linarith
  have hpos4 : 0 < √(√x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
  have hmul_eq : (√(√x) * (4 * Real.log x)) * (Real.log x / (√x / 2)) =
      8 * (Real.log x) ^ 2 / √(√x) := by
    have hsq : √(√x) * √(√x) = √x := Real.mul_self_sqrt (Real.sqrt_nonneg x)
    have hsqrt_ne : √x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    field_simp [hpos4.ne', hsqrt_ne]; nlinarith [hsq]
  have hsum_A : ∑ d ∈ P_hi.filter (fun d ↦ d.minFac ≤ N₀), Real.log (d.minFac : ℝ) / (d : ℝ) ≤
      ((P_hi.filter (fun d ↦ d.minFac ≤ N₀)).card : ℝ) * (Real.log x / (M : ℝ)) := by
    calc ∑ d ∈ P_hi.filter (fun d ↦ d.minFac ≤ N₀), Real.log (d.minFac : ℝ) / (d : ℝ)
        ≤ ∑ _d ∈ P_hi.filter (fun d ↦ d.minFac ≤ N₀), (Real.log x / (M : ℝ)) :=
          sum_le_sum htermA
      _ = _ := by simp
  calc ∑ d ∈ P_hi.filter (fun d ↦ d.minFac ≤ N₀), Real.log (d.minFac : ℝ) / (d : ℝ)
      ≤ ((P_hi.filter (fun d ↦ d.minFac ≤ N₀)).card : ℝ) * (Real.log x / (M : ℝ)) := hsum_A
    _ ≤ ((N₀ : ℝ) * (L : ℝ)) * (Real.log x / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hcardA (by positivity)
    _ ≤ (√(√x) * (4 * Real.log x)) * (Real.log x / (√x / 2)) :=
        mul_le_mul (mul_le_mul hN₀_le hL_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
          (div_le_div_of_nonneg_left hlogx_pos.le (by positivity) hM_half)
          (by positivity) (by positivity)
    _ = 8 * (Real.log x) ^ 2 / √(√x) := hmul_eq
    _ ≤ 1 / 200 := by rw [div_le_iff₀ hpos4]; linarith

private theorem sum_vonMangoldt_not_prime_hi_le {P Pf : ℕ}
    (hPf : Real.exp 100000 ≤ (Pf : ℝ)) :
    ∑ d ∈ ((Icc 2 (Pf + 1)).filter (fun d ↦ ¬ d.Prime)).filter (⌊√(Pf : ℝ)⌋₊ < ·),
        Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ) ≤
      (Pf : ℝ) / 40 := by
  classical
  set x : ℝ := (Pf : ℝ)
  set M : ℕ := ⌊√x⌋₊
  set N₀ : ℕ := ⌊√(√x)⌋₊
  set L : ℕ := Nat.log 2 (Pf + 1) + 1
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hPf
  have h400 : Real.exp 400 ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hPf
  have h200 : Real.exp 200 ≤ √x := by
    rw [Real.le_sqrt (Real.exp_pos _).le hx_pos.le, sq, ← Real.exp_add]
    exact (by norm_num : (200 : ℝ) + 200 = 400) ▸ h400
  have h100 : Real.exp 100 ≤ √(√x) := by
    rw [Real.le_sqrt (Real.exp_pos _).le (Real.sqrt_nonneg _), sq, ← Real.exp_add]
    exact (by norm_num : (100 : ℝ) + 100 = 200) ▸ h200
  have he100 : (10 ^ 9 : ℝ) ≤ Real.exp 100 := by
    have := Real.pow_div_factorial_le_exp 100 (by norm_num) 6
    norm_num [Nat.factorial] at this; linarith
  have hN₀_ge : √(√x) - 1 ≤ (N₀ : ℝ) := (Nat.sub_one_lt_floor _).le
  have hN₀_big : (10 ^ 8 : ℝ) ≤ (N₀ : ℝ) := by linarith
  have hN₀_ge2 : 2 ≤ N₀ := by exact_mod_cast (by linarith : (2 : ℝ) ≤ N₀)
  let S₁ := ((Icc 2 (Pf + 1)).filter (fun d ↦ ¬ d.Prime)).filter (M < ·)
  let P_hi := S₁.filter (fun d ↦ ∃ q a, q.Prime ∧ 2 ≤ a ∧ d = q ^ a)
  have hfilt_eq : ∑ d ∈ S₁, Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ) =
      ∑ d ∈ P_hi, Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ) := by
    refine (sum_subset (filter_subset _ _) fun d hd hnot ↦ ?_).symm
    by_cases hne : Λ d = 0
    · simp [hne]
    · obtain ⟨q, a, hq, ha2, rfl, _⟩ :=
        vonMangoldt_not_prime_pow_fac (mem_filter.mp (mem_filter.mp hd).1).2 hne
      exact absurd (mem_filter.mpr ⟨hd, q, a, hq, ha2, rfl⟩) hnot
  have hpt : ∀ d ∈ P_hi,
      Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ) ≤
        (2 * x) * (Real.log (d.minFac : ℝ) / (d : ℝ)) := fun d hd ↦ by
    rcases mem_filter.mp hd with ⟨_, q, a, hq, ha2, rfl⟩
    rw [minFac_prime_pow hq (by omega), vonMangoldt_apply_pow (by omega),
      vonMangoldt_apply_prime hq]
    have hcnt : (((primesInIcc P Pf).filter (fun p ↦ q ^ a ∣ p + 1)).card : ℝ) ≤
        2 * x / ((q ^ a : ℕ) : ℝ) := by
      have h1 : (((primesInIcc P Pf).filter (fun p ↦ q ^ a ∣ p + 1)).card : ℝ) ≤
          (((Pf + 1) / q ^ a : ℕ) : ℝ) := by
        exact_mod_cast card_primesInIcc_dvd_succ_le_div (P := P) (Pf := Pf)
          (Nat.one_le_pow a q hq.pos)
      have h2 : (((Pf + 1) / q ^ a : ℕ) : ℝ) ≤ ((Pf + 1 : ℕ) : ℝ) / ((q ^ a : ℕ) : ℝ) :=
        Nat.cast_div_le
      have h3 : ((Pf + 1 : ℕ) : ℝ) ≤ 2 * x := by
        push_cast; linarith [Real.add_one_le_exp (100000 : ℝ)]
      exact h1.trans (h2.trans (div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)))
    calc Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ^ a ∣ p + 1)).card : ℝ)
        ≤ Real.log (q : ℝ) * (2 * x / ((q ^ a : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcnt (Real.log_natCast_nonneg q)
      _ = (2 * x) * (Real.log (q : ℝ) / ((q ^ a : ℕ) : ℝ)) := by ring
  have hsplit : ∑ d ∈ P_hi, Real.log (d.minFac : ℝ) / (d : ℝ) =
      (∑ d ∈ P_hi.filter (fun d ↦ d.minFac ≤ N₀), Real.log (d.minFac : ℝ) / (d : ℝ)) +
      (∑ d ∈ P_hi.filter (fun d ↦ N₀ < d.minFac), Real.log (d.minFac : ℝ) / (d : ℝ)) := by
    rw [← sum_union (disjoint_left.mpr fun d h1 h2 ↦ by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
    congr 1; ext d; simp only [mem_union, mem_filter]
    exact ⟨fun hd ↦ (le_or_gt d.minFac N₀).imp (fun h ↦ ⟨hd, h⟩) (fun h ↦ ⟨hd, h⟩),
      fun h ↦ by rcases h with ⟨hd, _⟩ | ⟨hd, _⟩ <;> exact hd⟩
  have haL_of : ∀ {q a : ℕ}, q.Prime → q ^ a ≤ Pf + 1 → a ≤ L := fun {q a} hq hqa ↦ by
    have h2a : 2 ^ a ≤ Pf + 1 := (Nat.pow_le_pow_left hq.two_le a).trans hqa
    have hlt : Pf + 1 < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two (Pf + 1)
    by_contra hgt; push Not at hgt
    have := Nat.pow_le_pow_right Nat.two_pos hgt; omega
  have h2a : ∑ d ∈ P_hi.filter (fun d ↦ d.minFac ≤ N₀), Real.log (d.minFac : ℝ) / (d : ℝ) ≤
      1 / 200 :=
    sum_primePow_hi_small_minFac_le (P_hi := P_hi) hPf fun d hd ↦ by
      rcases mem_filter.mp hd with ⟨hdM, q, a, hq, ha2, rfl⟩
      exact ⟨(mem_filter.mp hdM).2, (mem_Icc.mp (mem_filter.mp (mem_filter.mp hdM).1).1).2,
        q, a, hq, ha2, rfl⟩
  have h2b : ∑ d ∈ P_hi.filter (fun d ↦ N₀ < d.minFac),
      Real.log (d.minFac : ℝ) / (d : ℝ) ≤ 1 / 200 := by
    have h := sum_prime_pow_log_div_le (S := P_hi.filter (fun d ↦ N₀ < d.minFac))
      (lo := N₀ + 1) (hi := Pf + 1) (L := L) (by omega) fun d hd ↦ by
        rcases mem_filter.mp hd with ⟨hdHi, hminN⟩
        rcases mem_filter.mp hdHi with ⟨hdM, q, a, hq, ha2, rfl⟩
        rw [minFac_prime_pow hq (by omega)] at hminN
        have hqa_le : q ^ a ≤ Pf + 1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hdM).1).1).2
        exact ⟨q, a, hq, by omega, (Nat.le_self_pow (by omega) q).trans hqa_le, ha2,
          haL_of hq hqa_le, rfl⟩
    have hsqrt_N₀ : (10000 : ℝ) ≤ √(N₀ : ℝ) := by
      rw [show (10000 : ℝ) = √(10000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hrew : ((N₀ + 1 : ℕ) : ℝ) - 1 = (N₀ : ℝ) := by push_cast; ring
    rw [hrew] at h
    exact h.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  rw [hfilt_eq]
  calc ∑ d ∈ P_hi, Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ)
      ≤ ∑ d ∈ P_hi, (2 * x) * (Real.log (d.minFac : ℝ) / (d : ℝ)) := sum_le_sum hpt
    _ = (2 * x) * ∑ d ∈ P_hi, Real.log (d.minFac : ℝ) / (d : ℝ) := (mul_sum ..).symm
    _ ≤ (2 * x) * (1 / 200 + 1 / 200) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ x / 40 := by linarith

/-- Composite von Mangoldt upper bound: for `Pf ≥ exp 100000`, the contribution of composite
divisors `d ∈ [2, Pf + 1]` (`¬ d.Prime`) to $\sum_{p \in [P, P_f]} \log(p + 1)$ is at most
`Pf / 20`. -/
theorem sum_vonMangoldt_not_prime_le {P Pf : ℕ}
    (hPf : Real.exp 100000 ≤ (Pf : ℝ)) :
    ∑ d ∈ (Icc 2 (Pf + 1)).filter (fun d ↦ ¬ d.Prime),
        Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ) ≤
      (Pf : ℝ) / 20 := by
  set M : ℕ := ⌊√(Pf : ℝ)⌋₊
  let S_np := (Icc 2 (Pf + 1)).filter (fun d ↦ ¬ d.Prime)
  have hsplit : ∑ d ∈ S_np, Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ) =
      (∑ d ∈ S_np.filter (· ≤ M),
          Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ)) +
      (∑ d ∈ S_np.filter (M < ·),
          Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ)) := by
    rw [← sum_union (disjoint_left.mpr fun d h1 h2 ↦ by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
    congr 1; ext d; simp only [mem_union, mem_filter]
    exact ⟨fun hd ↦ (le_or_gt d M).imp (fun h ↦ ⟨hd, h⟩) (fun h ↦ ⟨hd, h⟩),
      fun h ↦ by rcases h with ⟨hd, _⟩ | ⟨hd, _⟩ <;> exact hd⟩
  linarith [sum_vonMangoldt_not_prime_lo_le (P := P) hPf,
    sum_vonMangoldt_not_prime_hi_le (P := P) hPf]

end ShiftedPrimeCompositeBounds

end Nat
