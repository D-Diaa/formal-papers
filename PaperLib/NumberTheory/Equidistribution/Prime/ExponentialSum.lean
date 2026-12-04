module

public import PaperLib.NumberTheory.Analytic.PrimeExpSum
public import PaperLib.NumberTheory.Equidistribution.Basic
public import PaperLib.NumberTheory.Equidistribution.CeilingDisplacement
public import PaperLib.NumberTheory.Equidistribution.Discrepancy
public import PaperLib.NumberTheory.Equidistribution.MetricSpectrum
public import PaperLib.NumberTheory.Equidistribution.Polynomial
public import PaperLib.NumberTheory.Equidistribution.WeylCriterion

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Major-Arc Ramanujan Sums and Cancellation of Irrational Prime Exponential Sums

This module proves the arithmetic and circle-method exponential-sum estimates underlying
I. M. Vinogradov's prime equidistribution theorem:

- Elementary quadratic lower bound $q \le 2\,\varphi(q)^2$ on Euler's totient function and the
  divergence $\varphi(q) \to \infty$ as $q \to \infty$.
- Closed-form Möbius evaluation $\sum_{0 \le r < q,\, \gcd(r, q) = 1} e(r a / q) = \mu(q)$ for
  coprime Ramanujan sums ($\gcd(a, q) = 1$) and the resulting unit-modulus bound.
- Siegel–Walfisz major-arc bound for the linear prime exponential sum
  $S(N; a / q + \delta) = \sum_{n \le N} \Lambda(n)\,e(n(a / q + \delta))$ via discrete Abel
  summation over coprime residue progressions.
- Unconditional cancellation $N^{-1} S(N; \theta) \to 0$ as $N \to \infty$ for every irrational
  $\theta \in \mathbb{R}$, combining the Siegel–Walfisz major-arc bound with R. C. Vaughan's
  minor-arc estimate `CircleMethod.norm_primeExpSum_le_of_mem_minorArcs`.

## Main declarations

- `PaperLib.Nat.le_two_mul_totient_sq`, `PaperLib.Nat.tendsto_totient_atTop`: quadratic lower bound
  $q \le 2\,\varphi(q)^2$ and divergence $\varphi(q) \to \infty$.
- `PaperLib.CircleMethod.sum_coprime_stdExp_eq_moebius`,
  `PaperLib.CircleMethod.norm_sum_coprime_stdExp_le_one`:
  Ramanujan's sum identity $\sum_{\gcd(r, q) = 1} e(r a / q) = \mu(q)$ and norm bound $\le 1$.
- `PaperLib.CircleMethod.exists_primeExpSum_majorArc_bound`: Siegel–Walfisz major-arc bound for
  `CircleMethod.primeExpSum` near reduced fractions $a / q$ with $q \le (\log N)^A$.
- `PaperLib.CircleMethod.tendsto_primeExpSum_div_of_irrational`: cancellation
  $N^{-1} \sum_{n \le N} \Lambda(n)\,e(n\theta) \to 0$ for irrational $\theta \in \mathbb{R}$.
-/

public section

open Finset Filter
open scoped Topology

/-! ### Section 1: Totient Growth and Coprime Ramanujan Sums -/

namespace PaperLib.Nat

private lemma odd_le_totient_sq : ∀ m : ℕ, Odd m → m ≤ m.totient ^ 2 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hodd; rcases eq_or_lt_of_le (Nat.succ_le_of_lt hodd.pos) with rfl | hm1
    · simp
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1.ne'
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp3 : 3 ≤ p := by
        have hp2 : p ≠ 2 := fun h2 ↦ by
          rw [h2] at hp_dvd; obtain ⟨t, ht⟩ := hodd; omega
        have := hp.two_le; omega
      let k := m.factorization p
      have hk_pos : 1 ≤ k := hp.factorization_pos_of_dvd hodd.pos.ne' hp_dvd
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      let m' := m / p ^ k
      have hm_eq : p ^ k * m' = m := Nat.mul_div_cancel' hpk_dvd
      have hcop : Nat.Coprime (p ^ k) m' :=
        (Nat.coprime_ordCompl hp hodd.pos.ne').pow_left k
      have hm'_pos : 0 < m' := by
        by_contra h0; simp only [not_lt, le_zero_iff] at h0
        rw [h0, mul_zero] at hm_eq; exact hodd.pos.ne' hm_eq.symm
      have hm'_lt : m' < m := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ (by omega) (by omega)
        calc m' = 1 * m' := (one_mul m').symm
          _ < p ^ k * m' := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm'_pos
          _ = m := hm_eq
      have hm'_odd : Odd m' := by
        rcases Nat.even_or_odd m' with hev | hod
        · exfalso; obtain ⟨u, hu⟩ := hev
          have h2m : 2 ∣ m := by rw [← hm_eq, hu]; exact ⟨p ^ k * u, by ring⟩
          obtain ⟨t, ht⟩ := hodd; omega
        · exact hod
      have hpk_tot : p ^ k ≤ (p ^ k).totient ^ 2 := by
        rw [Nat.totient_prime_pow hp hk_pos]
        have hp_sq : p ≤ (p - 1) ^ 2 := by
          have : p - 1 + 1 = p := Nat.sub_add_cancel (by omega); nlinarith
        have hpow_le : p ^ k ≤ p ^ (2 * k - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        calc p ^ k ≤ p ^ (2 * k - 1) := hpow_le
          _ = p ^ (2 * (k - 1)) * p := by
              rw [← pow_succ]; congr 1; omega
          _ ≤ p ^ (2 * (k - 1)) * (p - 1) ^ 2 := Nat.mul_le_mul_left _ hp_sq
          _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm 2]
      have hm'_ih : m' ≤ m'.totient ^ 2 := ih m' hm'_lt hm'_odd
      rw [← hm_eq, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul hpk_tot hm'_ih

/-- Every natural number $q$ satisfies the elementary quadratic lower bound $q \le 2\,\varphi(q)^2$
on Euler's totient function `Nat.totient`. -/
theorem le_two_mul_totient_sq (q : ℕ) : q ≤ 2 * q.totient ^ 2 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · let e := q.factorization 2
    let m := q / 2 ^ e
    have h2_dvd : 2 ^ e ∣ q := Nat.ordProj_dvd q 2
    have hq_eq : 2 ^ e * m = q := Nat.mul_div_cancel' h2_dvd
    have hcop : Nat.Coprime (2 ^ e) m := (Nat.coprime_ordCompl Nat.prime_two hq0).pow_left e
    have hm_odd : Odd m := Nat.odd_iff.mpr <| by
      by_contra hmod
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      rcases eq_or_ne e 0 with he0 | he0
      · have h2q : 2 ∣ q := by rw [← hq_eq, he0, pow_zero, one_mul]; exact h2m
        exact (Nat.prime_two.factorization_pos_of_dvd hq0 h2q).ne' he0
      · exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨2, Nat.prime_two, dvd_pow_self 2 he0, h2m⟩) hcop
    have h2_tot : 2 ^ e ≤ 2 * (2 ^ e).totient ^ 2 := by
      rcases eq_or_ne e 0 with he0 | he0
      · simp [he0]
      · rw [Nat.totient_prime_pow Nat.prime_two (Nat.pos_of_ne_zero he0)]
        have hsub : 2 - 1 = 1 := rfl
        rw [hsub, mul_one, ← pow_mul,
          show 2 * 2 ^ ((e - 1) * 2) = 2 ^ ((e - 1) * 2 + 1) from by rw [pow_succ, mul_comm]]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm_tot : m ≤ m.totient ^ 2 := odd_le_totient_sq m hm_odd
    calc q = 2 ^ e * m := hq_eq.symm
      _ ≤ (2 * (2 ^ e).totient ^ 2) * m.totient ^ 2 := Nat.mul_le_mul h2_tot hm_tot
      _ = 2 * ((2 ^ e).totient * m.totient) ^ 2 := by ring
      _ = 2 * (2 ^ e * m).totient ^ 2 := by rw [Nat.totient_mul hcop]
      _ = 2 * q.totient ^ 2 := by rw [hq_eq]

/-- Euler's totient function $\varphi(q)$ tends to $+\infty$ as $q \to \infty$. -/
theorem tendsto_totient_atTop : Tendsto Nat.totient atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b; refine ⟨2 * b ^ 2 + 1, fun q hq ↦ ?_⟩
  nlinarith [le_two_mul_totient_sq q]

end PaperLib.Nat

namespace PaperLib.CircleMethod

open _root_.CircleMethod

private lemma sum_divisors_moebius_eq_ite (m : ℕ) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) = if m = 1 then 1 else 0 := by
  have hid : ∑ d ∈ m.divisors, ArithmeticFunction.moebius d = if m = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f m)
      ArithmeticFunction.moebius_mul_coe_zeta
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have hcast := congrArg (Int.cast (R := ℂ)) hid
  simpa only [Int.cast_sum, apply_ite (Int.cast (R := ℂ)), Int.cast_one, Int.cast_zero] using hcast

private lemma sum_range_stdExp_div_eq_zero {m a : ℕ} (hm : 2 ≤ m) (hcop : Nat.Coprime a m) :
    ∑ k ∈ range m, stdExp ((k : ℝ) * (a : ℝ) / m) = 0 := by
  set z : ℂ := stdExp ((a : ℝ) / m)
  have hpow : ∀ k : ℕ, stdExp ((k : ℝ) * (a : ℝ) / m) = z ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← ih, ← stdExp_add]; congr 1; push_cast; ring
  simp_rw [hpow]
  have hzm : z ^ m = 1 := by
    rw [← hpow m, mul_div_cancel_left₀ _ (by positivity : (m : ℝ) ≠ 0),
      show (a : ℝ) = ((a : ℤ) : ℝ) by simp, stdExp_intCast]
  have hzne : z ≠ 1 := by
    intro hz1; rw [stdExp_eq_one_iff] at hz1; obtain ⟨t, ht⟩ := hz1
    have hmul : (a : ℤ) = t * (m : ℤ) := by
      have hR : (a : ℝ) = (t : ℝ) * (m : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        exact (div_eq_iff hm0).mp ht
      exact_mod_cast hR
    have hdvd : m ∣ a := by
      have ht_nn : 0 ≤ t := by
        by_contra ht_neg
        have hm_pos : (0 : ℤ) < m := by omega
        have ha_nn : (0 : ℤ) ≤ a := Nat.cast_nonneg a
        nlinarith
      refine ⟨t.toNat, ?_⟩
      have : (a : ℤ) = (m : ℤ) * (t.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg ht_nn]; linarith
      exact_mod_cast this
    have hm1 : m = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd dvd_rfl; omega
  have hgeom := mul_neg_geom_sum z m
  have h0 : (1 - z) * ∑ k ∈ range m, z ^ k = 0 := by rw [hgeom, hzm, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hzne.symm)

/-- **Ramanujan's Sum at Coprime Numerators**: for $q \ge 1$ and $\gcd(a, q) = 1$, the reduced
exponential sum $\sum_{0 \le r < q,\, \gcd(r, q) = 1} e(r a / q)$ equals the Möbius value
$\mu(q)$. -/
theorem sum_coprime_stdExp_eq_moebius {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    ∑ r ∈ (range q).filter (Nat.Coprime · q), stdExp ((r : ℝ) * (a : ℝ) / q) =
      (ArithmeticFunction.moebius q : ℂ) := by
  have hrewrite : ∑ r ∈ (range q).filter (Nat.Coprime · q), stdExp ((r : ℝ) * (a : ℝ) / q) =
      ∑ r ∈ range q, (∑ d ∈ (Nat.gcd r q).divisors, (ArithmeticFunction.moebius d : ℂ)) *
        stdExp ((r : ℝ) * (a : ℝ) / q) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sum_divisors_moebius_eq_ite (Nat.gcd r q)]
    by_cases hc : r.Coprime q <;> simp [hc]
  rw [hrewrite]
  have hdiv_eq : ∀ r : ℕ, (Nat.gcd r q).divisors = q.divisors.filter (· ∣ r) := fun r ↦ by
    ext d; simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    have hq0 : q ≠ 0 := by omega
    have hgcd0 : r.gcd q ≠ 0 := (Nat.gcd_pos_of_pos_right r hq).ne'; tauto
  simp_rw [hdiv_eq, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ d ∈ q.divisors,
      (∑ r ∈ range q, if d ∣ r then (ArithmeticFunction.moebius d : ℂ) *
        stdExp ((r : ℝ) * (a : ℝ) / q) else 0) =
      if d = q then (ArithmeticFunction.moebius q : ℂ) else 0 := by
    intro d hd; rw [Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hq
    let m := q / d
    have hdm : d * m = q := Nat.mul_div_cancel' hd.1
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hbij : (range q).filter (d ∣ ·) = (range m).image (d * ·) := by
      ext r; simp only [mem_filter, mem_range, mem_image]; constructor
      · rintro ⟨hrq, k, rfl⟩; refine ⟨k, ?_, rfl⟩
        rw [← hdm] at hrq; exact lt_of_mul_lt_mul_left hrq hd_pos.le
      · rintro ⟨k, hkm, rfl⟩
        exact ⟨by rw [← hdm]; exact Nat.mul_lt_mul_of_pos_left hkm hd_pos, dvd_mul_right d k⟩
    rw [hbij, Finset.sum_image (fun x _ y _ hxy ↦ Nat.eq_of_mul_eq_mul_left hd_pos hxy)]
    have hcancel : ∀ k : ℕ, stdExp (((d * k : ℕ) : ℝ) * (a : ℝ) / q) =
        stdExp ((k : ℝ) * (a : ℝ) / m) := fun k ↦ by
      congr 1; rw [← hdm]; push_cast; field_simp [show (d : ℝ) ≠ 0 by positivity]
    simp_rw [hcancel]
    by_cases hdq : d = q
    · subst hdq; simp [show m = 1 from Nat.div_self hq]
    · have hm2 : 2 ≤ m := by
        rcases m with _ | _ | m'
        · rw [mul_zero] at hdm; omega
        · simp only [zero_add, mul_one] at hdm; exact False.elim (hdq hdm)
        · omega
      have hm_dvd : m ∣ q := ⟨d, by rw [mul_comm, hdm]⟩
      have hcop_m : Nat.Coprime a m := hcop.coprime_dvd_right hm_dvd
      simp only [hdq, ↓reduceIte, sum_range_stdExp_div_eq_zero hm2 hcop_m, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' q.divisors q]
  simp [Nat.mem_divisors, show q ≠ 0 by omega]

/-- The coprime Ramanujan sum $\sum_{0 \le r < q,\, \gcd(r, q) = 1} e(r a / q)$ has norm at most
$1$ whenever $q \ge 1$ and $\gcd(a, q) = 1$. -/
theorem norm_sum_coprime_stdExp_le_one {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    ‖∑ r ∈ (range q).filter (Nat.Coprime · q), stdExp ((r : ℝ) * (a : ℝ) / q)‖ ≤ 1 := by
  rw [sum_coprime_stdExp_eq_moebius hq hcop, Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-! ### Section 2: Major-Arc and Irrational Prime Exponential Sums -/

private lemma exists_nat_log_rpow_le {E η : ℝ} (hE : 0 < E) (hη : 0 < η) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → (1 + Real.log (N : ℝ)) ^ E ≤ (N : ℝ) ^ η := by
  have hev := (Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop E hη))
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-E))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (Nat.ceil (max X₀ (Real.exp 1))) 2, le_max_right _ _, fun N hN ↦ ?_⟩
  have hN_geX : X₀ ≤ (N : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN))
  have hN_geE : Real.exp 1 ≤ (N : ℝ) :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN))
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) hN_geE
  have hbd := hX₀ (N : ℝ) hN_geX
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) E),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) η)] at hbd
  calc (1 + Real.log (N : ℝ)) ^ E
      ≤ (2 * Real.log (N : ℝ)) ^ E := Real.rpow_le_rpow (by linarith) (by linarith) hE.le
    _ = (2 : ℝ) ^ E * (Real.log (N : ℝ)) ^ E := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ (2 : ℝ) ^ E * ((2 : ℝ) ^ (-E) * (N : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = ((2 : ℝ) ^ E * (2 : ℝ) ^ (-E)) * (N : ℝ) ^ η := by ring
    _ = (N : ℝ) ^ η := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma sum_Icc_vonMangoldt_not_coprime_le {Y q : ℕ} (hY : 1 ≤ Y) (hq : 1 ≤ q) :
    ∑ n ∈ (Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q), ArithmeticFunction.vonMangoldt n ≤
      2 * (q : ℝ) * (1 + Real.log (Y : ℝ)) ^ 2 := by
  have hsub : ∀ n ∈ (Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n ≠ 0 →
      ∃ p ∈ (range (q + 1)).filter Nat.Prime, p ∣ q ∧
        ∃ k ∈ Icc 1 (Nat.log 2 Y), n = p ^ k := fun n hn hne ↦ by
    rw [mem_filter, mem_Icc] at hn; rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hne
    obtain ⟨p, k, hp, hk, rfl⟩ := hne
    have hp_dvd : p ∣ q :=
      not_not.mp (hp.nat_prime.coprime_iff_not_dvd.not.mp fun hcop ↦ hn.2 (hcop.pow_left k))
    have hp_le : p ≤ q := Nat.le_of_dvd hq hp_dvd
    have hk_le : k ≤ Nat.log 2 Y :=
      Nat.le_log_of_pow_le (by norm_num)
        ((Nat.pow_le_pow_left hp.nat_prime.two_le k).trans hn.1.2)
    exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp.nat_prime⟩, hp_dvd,
      k, mem_Icc.mpr ⟨hk, hk_le⟩, rfl⟩
  have hcard_le : #((Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q ∧
        ArithmeticFunction.vonMangoldt n ≠ 0)) ≤ q * Nat.log 2 Y := by
    let S_pair : Finset (ℕ × ℕ) :=
      ((range (q + 1)).filter (fun p ↦ p.Prime ∧ p ∣ q)) ×ˢ Icc 1 (Nat.log 2 Y)
    have himg : (Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q ∧
        ArithmeticFunction.vonMangoldt n ≠ 0) ⊆ S_pair.image (fun pk ↦ pk.1 ^ pk.2) := by
      intro n hn; rw [mem_filter] at hn
      obtain ⟨p, hp, hpdvd, k, hk, rfl⟩ := hsub n (mem_filter.mpr ⟨hn.1, hn.2.1⟩) hn.2.2
      rw [mem_filter] at hp
      exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
        ⟨mem_filter.mpr ⟨hp.1, hp.2, hpdvd⟩, hk⟩, rfl⟩
    have hprime_le : #((range (q + 1)).filter (fun p ↦ p.Prime ∧ p ∣ q)) ≤ q := by
      have hsubq : (range (q + 1)).filter (fun p ↦ p.Prime ∧ p ∣ q) ⊆ Icc 1 q := fun p hp ↦ by
        rw [mem_filter, mem_range] at hp; rw [mem_Icc]; exact ⟨hp.2.1.one_le, by omega⟩
      exact (Finset.card_le_card hsubq).trans (by simp)
    calc _ ≤ #(S_pair.image (fun pk ↦ pk.1 ^ pk.2)) := Finset.card_le_card himg
      _ ≤ #S_pair := Finset.card_image_le
      _ = #((range (q + 1)).filter (fun p ↦ p.Prime ∧ p ∣ q)) * #(Icc 1 (Nat.log 2 Y)) :=
          Finset.card_product _ _
      _ ≤ q * Nat.log 2 Y := by
          have hc : #(Icc 1 (Nat.log 2 Y)) = Nat.log 2 Y := by simp
          rw [hc]; exact Nat.mul_le_mul_right _ hprime_le
  have hlog2_le : (Nat.log 2 Y : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
    have h2pow : (2 : ℝ) ^ Nat.log 2 Y ≤ (Y : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : Y ≠ 0)
    have hlog := Real.log_le_log (by positivity) h2pow; rw [Real.log_pow] at hlog
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 Y)]
  have hsum_eq : ∑ n ∈ (Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ (Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q ∧
        ArithmeticFunction.vonMangoldt n ≠ 0), ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (fun n hn ↦ by rw [mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩)
      fun n hn hnot ↦ by rw [mem_filter] at hn hnot; by_contra hne; exact hnot ⟨hn.1, hn.2, hne⟩
  rw [hsum_eq]; have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_natCast_nonneg Y
  calc _ ≤ ∑ _n ∈ (Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q ∧
            ArithmeticFunction.vonMangoldt n ≠ 0), Real.log (Y : ℝ) :=
          Finset.sum_le_sum fun n hn ↦ by
            rw [mem_filter, mem_Icc] at hn
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (Nat.cast_pos.mpr hn.1.1) (Nat.cast_le.mpr hn.1.2))
    _ = (#((Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q ∧
            ArithmeticFunction.vonMangoldt n ≠ 0)) : ℝ) * Real.log (Y : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((q : ℝ) * (Nat.log 2 Y : ℝ)) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlogY_nn
    _ ≤ ((q : ℝ) * (2 * Real.log (Y : ℝ))) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg q))
            hlogY_nn
    _ ≤ 2 * (q : ℝ) * (1 + Real.log (Y : ℝ)) ^ 2 := by
          have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q; nlinarith

private lemma abel_sum_Icc_le {N : ℕ} (hN : 1 ≤ N) (ψ b : ℕ → ℂ) {M : ℝ}
    (hψ : ∀ n ∈ Icc 1 N, ‖ψ n‖ ≤ 1)
    (hb : ∀ Y ∈ Icc 1 N, ‖∑ k ∈ Icc 1 Y, b k‖ ≤ M) :
    ‖∑ n ∈ Icc 1 N, b n * ψ n‖ ≤
      M * (1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ n - ψ (n + 1)‖) := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hb 1 (mem_Icc.mpr ⟨le_rfl, hN⟩))
  let B : ℕ → ℂ := fun Y ↦ ∑ k ∈ Icc 1 Y, b k
  have hident : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Icc 1 m, b n * ψ n =
        B m * ψ m + ∑ n ∈ Icc 1 (m - 1), B n * (ψ n - ψ (n + 1)) := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h1 | hm_gt
      · have hm0 : m = 0 := by omega
        subst hm0; simp [B]
      · have hm1 : 1 ≤ m := by omega
        have hIcc_succ : ∀ f : ℕ → ℂ, ∑ n ∈ Icc 1 (m + 1), f n =
            (∑ n ∈ Icc 1 m, f n) + f (m + 1) := fun f ↦ by
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hb_last : b (m + 1) = B (m + 1) - B m := by
          dsimp [B]; rw [hIcc_succ]; ring
        have hsum_m : ∑ n ∈ Icc 1 m, B n * (ψ n - ψ (n + 1)) =
            (∑ n ∈ Icc 1 (m - 1), B n * (ψ n - ψ (n + 1))) + B m * (ψ m - ψ (m + 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1]
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m - 1 + 1), Nat.sub_add_cancel hm1]
        rw [hIcc_succ, ih hm1, Nat.add_sub_cancel, hsum_m, hb_last]; ring
  rw [hident N hN]
  have htermN : ‖B N * ψ N‖ ≤ M := by
    rw [norm_mul]
    calc ‖B N‖ * ‖ψ N‖ ≤ M * 1 :=
          mul_le_mul (hb N (mem_Icc.mpr ⟨hN, le_rfl⟩)) (hψ N (mem_Icc.mpr ⟨hN, le_rfl⟩))
            (norm_nonneg _) hM_nn
      _ = M := mul_one M
  have hrest : ‖∑ n ∈ Icc 1 (N - 1), B n * (ψ n - ψ (n + 1))‖ ≤
      M * ∑ n ∈ Icc 1 (N - 1), ‖ψ n - ψ (n + 1)‖ := by
    calc _ ≤ ∑ n ∈ Icc 1 (N - 1), ‖B n * (ψ n - ψ (n + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 (N - 1), M * ‖ψ n - ψ (n + 1)‖ := Finset.sum_le_sum fun n hn ↦ by
          rw [mem_Icc] at hn; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hb n (mem_Icc.mpr ⟨hn.1, by omega⟩)) (norm_nonneg _)
      _ = M * ∑ n ∈ Icc 1 (N - 1), ‖ψ n - ψ (n + 1)‖ := (Finset.mul_sum _ _ _).symm
  calc _ ≤ ‖B N * ψ N‖ + ‖∑ n ∈ Icc 1 (N - 1), B n * (ψ n - ψ (n + 1))‖ := norm_add_le _ _
    _ ≤ M + M * ∑ n ∈ Icc 1 (N - 1), ‖ψ n - ψ (n + 1)‖ := add_le_add htermN hrest
    _ = M * (1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ n - ψ (n + 1)‖) := by ring

/-- **Siegel–Walfisz Major-Arc Bound for `primeExpSum`**: for every $A > 0$ and $B > 0$, there
exists $C > 0$ such that for all integers $N \ge 3$, $1 \le q \le (\log N)^A$, $a \in \mathbb{N}$
with $\gcd(a, q) = 1$, and $\delta \in \mathbb{R}$,
$\|S(N; a / q + \delta)\| \le C\,(1 + N|\delta|)\,N\,(\log N)^{-B} + N / \varphi(q)$. -/
theorem exists_primeExpSum_majorArc_bound (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C > 0, ∀ (N q a : ℕ) (δ : ℝ),
      3 ≤ N → 1 ≤ q → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ A → Nat.Coprime a q →
      ‖primeExpSum (N : ℝ) ((a : ℝ) / q + δ)‖ ≤
        C * (1 + (N : ℝ) * |δ|) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-B) +
          (N : ℝ) / q.totient := by
  set A' : ℝ := 2 * A + B + 3; have hA'_pos : 0 < A' := by positivity
  obtain ⟨C_sw, hCsw_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_prime_ap A' hA'_pos
  obtain ⟨N₁, _, hdom⟩ := exists_nat_log_rpow_le (E := A + B + 4) (η := 1 / 2)
    (by positivity) (by norm_num)
  set N₀ : ℕ := max N₁ 55; have hN0_ge55 : 55 ≤ N₀ := le_max_right _ _
  set C_main : ℝ := (2 * Real.pi + 1) * (C_sw * (2 : ℝ) ^ A' + 10)
  set C_big : ℝ := max C_main ((Real.log (N₀ : ℝ) + 1) * (Real.log (N₀ : ℝ)) ^ B)
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_big, hCbig_pos, fun N q a δ hN hq hq_le hcop ↦ ?_⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set L : ℝ := Real.log (N : ℝ)
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  let g : ℕ → ℂ := fun n ↦ stdExp ((n : ℝ) * (a : ℝ) / q)
  let ψ : ℕ → ℂ := fun n ↦ stdExp ((n : ℝ) * δ)
  let S : ℂ := ((q.totient : ℂ)⁻¹) * ∑ r ∈ (range q).filter (Nat.Coprime · q), g r
  have hS_norm : ‖S‖ ≤ (q.totient : ℝ)⁻¹ := by
    dsimp [S, g]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (q.totient : ℝ)⁻¹ * ‖∑ r ∈ (range q).filter (Nat.Coprime · q),
            stdExp ((r : ℝ) * (a : ℝ) / q)‖
        ≤ (q.totient : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (norm_sum_coprime_stdExp_le_one hq hcop) (by positivity)
      _ = (q.totient : ℝ)⁻¹ := mul_one _
  have hS_le1 : ‖S‖ ≤ 1 :=
    hS_norm.trans (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)))
  have hexp_eq : primeExpSum (N : ℝ) ((a : ℝ) / q + δ) =
      (∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℂ) * g n - S) * ψ n) +
        S * ∑ n ∈ Icc 1 N, ψ n := by
    rw [primeExpSum_def, Nat.floor_natCast, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [g, ψ]
    have hphase : (n : ℝ) * ((a : ℝ) / q + δ) = (n : ℝ) * (a : ℝ) / q + (n : ℝ) * δ := by ring
    rw [hphase, stdExp_add]; ring
  have hmain_term : ‖S * ∑ n ∈ Icc 1 N, ψ n‖ ≤ (N : ℝ) / q.totient := by
    rw [norm_mul]
    have hψ_sum : ‖∑ n ∈ Icc 1 N, ψ n‖ ≤ (N : ℝ) := by
      calc _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by dsimp [ψ]; rw [norm_stdExp])
        _ = (N : ℝ) := by simp
    calc ‖S‖ * ‖∑ n ∈ Icc 1 N, ψ n‖
        ≤ (q.totient : ℝ)⁻¹ * (N : ℝ) :=
          mul_le_mul hS_norm hψ_sum (norm_nonneg _) (by positivity)
      _ = (N : ℝ) / q.totient := by ring
  by_cases hN_small : N < N₀
  · have htriv : ‖primeExpSum (N : ℝ) ((a : ℝ) / q + δ)‖ ≤ (N : ℝ) * L := by
      rw [primeExpSum_def, Nat.floor_natCast]
      calc _ ≤ ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
              rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real,
                Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])
        _ ≤ ∑ _n ∈ Icc 1 N, L := Finset.sum_le_sum fun n hn ↦ by
            rw [mem_Icc] at hn
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (Nat.cast_pos.mpr hn.1) (Nat.cast_le.mpr hn.2))
        _ = (N : ℝ) * L := by simp
    have hL_le : L ≤ Real.log (N₀ : ℝ) :=
      Real.log_le_log hNp (by exact_mod_cast hN_small.le)
    have hpow_le : L ^ (B + 1) ≤ C_big := by
      calc L ^ (B + 1) = L * L ^ B := by rw [Real.rpow_add hlogN_pos, Real.rpow_one, mul_comm]
        _ ≤ (Real.log (N₀ : ℝ) + 1) * (Real.log (N₀ : ℝ)) ^ B :=
          mul_le_mul (by linarith) (Real.rpow_le_rpow hlogN_pos.le hL_le hB.le)
            (by positivity) (by linarith)
        _ ≤ C_big := le_max_right _ _
    have h1_le_V : (1 : ℝ) ≤ 1 + (N : ℝ) * |δ| := by linarith [mul_nonneg hNp.le (abs_nonneg δ)]
    calc ‖primeExpSum (N : ℝ) ((a : ℝ) / q + δ)‖
        ≤ (N : ℝ) * L := htriv
      _ = (N : ℝ) * (L ^ (B + 1) * L ^ (-B)) := by
          rw [← Real.rpow_add hlogN_pos, show B + 1 + -B = 1 by ring, Real.rpow_one]
      _ = L ^ (B + 1) * 1 * (N : ℝ) * L ^ (-B) := by ring
      _ ≤ C_big * (1 + (N : ℝ) * |δ|) * (N : ℝ) * L ^ (-B) := by
          have hmul1 : L ^ (B + 1) * 1 ≤ C_big * (1 + (N : ℝ) * |δ|) :=
            mul_le_mul hpow_le h1_le_V zero_le_one hCbig_pos.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmul1 hNp.le) (by positivity)
      _ ≤ C_big * (1 + (N : ℝ) * |δ|) * (N : ℝ) * L ^ (-B) + (N : ℝ) / q.totient :=
          le_add_of_nonneg_right (by positivity)
  · push Not at hN_small
    have hlog_ge4 : 4 ≤ L := by
      have he1 : Real.exp 1 ≤ (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have he4 : Real.exp 4 ≤ (55 : ℝ) := by
        have h1 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : (Real.exp 1) ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
        rw [h1]; norm_num at h2 ⊢; linarith
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ L := Real.log_le_log (Real.exp_pos 4)
            (he4.trans (by exact_mod_cast hN0_ge55.trans hN_small))
    have hlog1 : 1 ≤ L := by linarith
    have hL_dom : L ^ (A + B + 4) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      (Real.rpow_le_rpow hlogN_pos.le (by linarith) (by positivity)).trans
        (hdom N ((le_max_left _ _).trans hN_small))
    have hg_per : ∀ k : ℕ, g k = g (k % q) := fun k ↦ by
      dsimp [g]
      let d_div : ℕ := k / q
      let r_mod : ℕ := k % q
      have hk_R : (k : ℝ) = (q : ℝ) * (d_div : ℝ) + (r_mod : ℝ) := by
        exact_mod_cast (Nat.div_add_mod k q).symm
      have hphase : (k : ℝ) * (a : ℝ) / q =
          (r_mod : ℝ) * (a : ℝ) / q + ((d_div * a : ℕ) : ℤ) := by
        have hqR : (q : ℝ) ≠ 0 := by positivity
        rw [hk_R]; push_cast; field_simp [hqR]; ring
      rw [hphase, stdExp_add_intCast]
    have hpart : ∀ Y ∈ Icc 1 N,
        ‖∑ k ∈ Icc 1 Y, ((ArithmeticFunction.vonMangoldt k : ℂ) * g k - S)‖ ≤
          (C_sw * (2 : ℝ) ^ A' + 10) * (N : ℝ) * L ^ (-B) := by
      intro Y hY; rw [mem_Icc] at hY; rcases hY with ⟨hY1, hYN⟩
      by_cases hY_small : (Y : ℝ) ≤ (N : ℝ) * L ^ (-(B + 1))
      · have htrivY : ‖∑ k ∈ Icc 1 Y, ((ArithmeticFunction.vonMangoldt k : ℂ) * g k - S)‖ ≤
            (Y : ℝ) * L + (Y : ℝ) := by
          rw [Finset.sum_sub_distrib]
          have h1 : ‖∑ k ∈ Icc 1 Y, (ArithmeticFunction.vonMangoldt k : ℂ) * g k‖ ≤
              (Y : ℝ) * L := by
            calc _ ≤ ∑ _k ∈ Icc 1 Y, L :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ by
                    rw [mem_Icc] at hk
                    rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real,
                      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                    exact ArithmeticFunction.vonMangoldt_le_log.trans
                      (Real.log_le_log (Nat.cast_pos.mpr hk.1) (Nat.cast_le.mpr (hk.2.trans hYN))))
              _ = (Y : ℝ) * L := by simp
          have h2 : ‖∑ _k ∈ Icc 1 Y, S‖ ≤ (Y : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, show Y + 1 - 1 = Y by omega, nsmul_eq_mul,
              norm_mul, Complex.norm_natCast]
            exact mul_le_of_le_one_right (Nat.cast_nonneg Y) hS_le1
          exact (norm_sub_le _ _).trans (add_le_add h1 h2)
        calc _ ≤ (Y : ℝ) * L + (Y : ℝ) := htrivY
          _ ≤ (Y : ℝ) * (2 * L) := by nlinarith [Nat.cast_nonneg (α := ℝ) Y]
          _ ≤ ((N : ℝ) * L ^ (-(B + 1))) * (2 * L) :=
              mul_le_mul_of_nonneg_right hY_small (by positivity)
          _ = 2 * (N : ℝ) * (L ^ (-(B + 1)) * L ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 2 * (N : ℝ) * L ^ (-B) := by rw [← Real.rpow_add hlogN_pos]; congr 2; ring
          _ ≤ (C_sw * (2 : ℝ) ^ A' + 10) * (N : ℝ) * L ^ (-B) := by
              have : (2 : ℝ) ≤ C_sw * (2 : ℝ) ^ A' + 10 := by
                linarith [show 0 < C_sw * (2 : ℝ) ^ A' by positivity]
              gcongr
      · push Not at hY_small
        have hYp : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
        have hY_ge_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (Y : ℝ) := by
          have hL_le : L ^ (B + 1) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)).trans hL_dom
          have h1 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) * L ^ (-(B + 1)) := by
            rw [Real.rpow_neg hlogN_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            calc (N : ℝ) ^ (1 / 2 : ℝ) * L ^ (B + 1)
                ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_left hL_le (by positivity)
              _ = (N : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
          exact h1.trans hY_small.le
        have hlogY_ge : L / 2 ≤ Real.log (Y : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hY_ge_sqrt
          rw [Real.log_rpow hNp] at h1; linarith
        have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
        have hY_ge3 : 3 ≤ Y := by
          have h55 : (55 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0_ge55.trans hN_small
          have hsqrt_ge3 : (3 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
            have hsq : (3 : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNp.le]; norm_num; linarith
            exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hsq
          exact_mod_cast hsqrt_ge3.trans hY_ge_sqrt
        have hsplit_cop : ∑ k ∈ Icc 1 Y, ((ArithmeticFunction.vonMangoldt k : ℂ) * g k - S) =
            (∑ r ∈ (range q).filter (Nat.Coprime · q),
              g r * (((∑ k ∈ (Icc 1 Y).filter (fun k ↦ k % q = r % q),
                ArithmeticFunction.vonMangoldt k : ℝ) - (Y : ℝ) / q.totient : ℝ) : ℂ)) +
            ∑ k ∈ (Icc 1 Y).filter (fun k ↦ ¬ Nat.Coprime k q),
              (ArithmeticFunction.vonMangoldt k : ℂ) * g k := by
          have hS_sum : ∑ _k ∈ Icc 1 Y, S =
              ∑ r ∈ (range q).filter (Nat.Coprime · q),
                g r * (((Y : ℝ) / q.totient : ℝ) : ℂ) := by
            rw [Finset.sum_const, Nat.card_Icc, show Y + 1 - 1 = Y by omega, nsmul_eq_mul]
            dsimp [S]; rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
          have hcop_part : ∑ k ∈ (Icc 1 Y).filter (Nat.Coprime · q),
              (ArithmeticFunction.vonMangoldt k : ℂ) * g k =
              ∑ r ∈ (range q).filter (Nat.Coprime · q),
                g r * ((∑ k ∈ (Icc 1 Y).filter (fun k ↦ k % q = r % q),
                  ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) := by
            have hfib : (Icc 1 Y).filter (Nat.Coprime · q) =
                ((range q).filter (Nat.Coprime · q)).biUnion
                  (fun r ↦ (Icc 1 Y).filter (fun k ↦ k % q = r % q)) := by
              ext k; simp only [mem_filter, mem_biUnion, mem_range]
              constructor
              · rintro ⟨hk, hkc⟩
                refine ⟨k % q, ⟨Nat.mod_lt k hq, ?_⟩, hk, by rw [Nat.mod_mod]⟩
                rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hkc
              · rintro ⟨r, ⟨hr, hrc⟩, hk, hmod⟩
                refine ⟨hk, ?_⟩; rw [Nat.mod_eq_of_lt hr] at hmod
                rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod]; exact hrc
            rw [hfib, Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun r hr ↦ ?_
              rw [mem_filter, mem_range] at hr; rw [Complex.ofReal_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [mem_filter] at hk; rw [hg_per k, hk.2, Nat.mod_eq_of_lt hr.1, mul_comm]
            · intro r₁ hr₁ r₂ hr₂ hne
              change Disjoint _ _; rw [Finset.disjoint_left]; intro k hk₁ hk₂
              rw [mem_filter] at hk₁ hk₂; rw [Finset.mem_coe, mem_filter, mem_range] at hr₁ hr₂
              rw [Nat.mod_eq_of_lt hr₁.1] at hk₁; rw [Nat.mod_eq_of_lt hr₂.1] at hk₂
              exact hne (by omega)
          have htot_split :=
            (Finset.sum_filter_add_sum_filter_not (Icc 1 Y) (Nat.Coprime · q)
              (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ) * g k)).symm
          rw [Finset.sum_sub_distrib, htot_split, hcop_part, hS_sum]
          have hsub_sum : (∑ r ∈ (range q).filter (Nat.Coprime · q),
                g r * ((∑ k ∈ (Icc 1 Y).filter (fun k ↦ k % q = r % q),
                  ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) -
              (∑ r ∈ (range q).filter (Nat.Coprime · q),
                g r * (((Y : ℝ) / q.totient : ℝ) : ℂ)) =
              ∑ r ∈ (range q).filter (Nat.Coprime · q),
                g r * (((∑ k ∈ (Icc 1 Y).filter (fun k ↦ k % q = r % q),
                  ArithmeticFunction.vonMangoldt k : ℝ) - (Y : ℝ) / q.totient : ℝ) : ℂ) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
          rw [← hsub_sum]; ring
        rw [hsplit_cop]
        have hq_le_Y : (q : ℝ) ≤ (Real.log (Y : ℝ)) ^ A' := by
          have h2A : L ^ A ≤ (Real.log (Y : ℝ)) ^ (2 * A) := by
            calc L ^ A = (2 * (L / 2)) ^ A := by ring_nf
              _ ≤ ((L / 2) ^ 2) ^ A :=
                  Real.rpow_le_rpow (by linarith) (by nlinarith) hA.le
              _ = (L / 2) ^ (2 * A) := by
                  rw [← Real.rpow_natCast (L / 2) 2, ← Real.rpow_mul (by linarith)]; norm_num
              _ ≤ (Real.log (Y : ℝ)) ^ (2 * A) :=
                  Real.rpow_le_rpow (by linarith) hlogY_ge (by positivity)
          exact (hq_le.trans h2A).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [A']; linarith))
        have hsw_bd : ‖∑ r ∈ (range q).filter (Nat.Coprime · q),
              g r * (((∑ k ∈ (Icc 1 Y).filter (fun k ↦ k % q = r % q),
                ArithmeticFunction.vonMangoldt k : ℝ) - (Y : ℝ) / q.totient : ℝ) : ℂ)‖ ≤
            C_sw * (2 : ℝ) ^ A' * (N : ℝ) * L ^ (-B) := by
          have hcard_le_q : (#((range q).filter (Nat.Coprime · q)) : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast (Finset.card_filter_le (range q) (Nat.Coprime · q)).trans_eq
              (Finset.card_range q)
          have hlogY_pow : (L / 2) ^ A' ≤ (Real.log (Y : ℝ)) ^ A' :=
            Real.rpow_le_rpow (by linarith) hlogY_ge hA'_pos.le
          calc _ ≤ ∑ _r ∈ (range q).filter (Nat.Coprime · q),
                    (C_sw * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A') :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ by
                    rw [mem_filter, mem_range] at hr
                    rw [norm_mul, show ‖g r‖ = 1 from norm_stdExp _, one_mul,
                      Complex.norm_real, Real.norm_eq_abs]
                    exact hSW Y q r hY_ge3 hq hq_le_Y hr.2)
            _ = (#((range q).filter (Nat.Coprime · q)) : ℝ) *
                  (C_sw * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A') := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (q : ℝ) * (C_sw * (N : ℝ) / (L / 2) ^ A') := by
                  have hYN_R : (Y : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hYN
                  have hdiv : C_sw * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A' ≤
                      C_sw * (N : ℝ) / (L / 2) ^ A' :=
                    div_le_div₀ (by positivity) (by gcongr) (by positivity) hlogY_pow
                  exact mul_le_mul hcard_le_q hdiv (by positivity) (Nat.cast_nonneg q)
            _ ≤ L ^ A * (C_sw * (N : ℝ) / (L / 2) ^ A') :=
                  mul_le_mul_of_nonneg_right hq_le (by positivity)
            _ = C_sw * (2 : ℝ) ^ A' * (N : ℝ) * (L ^ A * L ^ (-A')) := by
                  rw [div_eq_mul_inv (L : ℝ) 2, Real.mul_rpow hlogN_pos.le (by norm_num),
                    Real.inv_rpow (by norm_num), Real.rpow_neg hlogN_pos.le]
                  field_simp [show (2 : ℝ) ^ A' ≠ 0 by positivity,
                    show L ^ A' ≠ 0 by positivity]
            _ = C_sw * (2 : ℝ) ^ A' * (N : ℝ) * L ^ (A - A') := by
                  rw [← Real.rpow_add hlogN_pos, sub_eq_add_neg]
            _ ≤ C_sw * (2 : ℝ) ^ A' * (N : ℝ) * L ^ (-B) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hlog1 (by dsimp [A']; linarith))
                    (by positivity)
        have hncop_bd : ‖∑ k ∈ (Icc 1 Y).filter (fun k ↦ ¬ Nat.Coprime k q),
              (ArithmeticFunction.vonMangoldt k : ℂ) * g k‖ ≤ 8 * (N : ℝ) * L ^ (-B) := by
          have h1 : ‖∑ k ∈ (Icc 1 Y).filter (fun k ↦ ¬ Nat.Coprime k q),
                (ArithmeticFunction.vonMangoldt k : ℂ) * g k‖ ≤
              2 * (q : ℝ) * (1 + Real.log (Y : ℝ)) ^ 2 := by
            calc _ ≤ ∑ k ∈ (Icc 1 Y).filter (fun k ↦ ¬ Nat.Coprime k q),
                      ArithmeticFunction.vonMangoldt k :=
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
                      rw [norm_mul, show ‖g k‖ = 1 from norm_stdExp _, mul_one,
                        Complex.norm_real,
                        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])
              _ ≤ 2 * (q : ℝ) * (1 + Real.log (Y : ℝ)) ^ 2 :=
                    sum_Icc_vonMangoldt_not_coprime_le hY1 hq
          have hlogY_le : 1 + Real.log (Y : ℝ) ≤ 2 * L := by
            have := Real.log_le_log hYp (Nat.cast_le.mpr hYN); linarith
          have h2 : 2 * (q : ℝ) * (1 + Real.log (Y : ℝ)) ^ 2 ≤ 8 * L ^ (A + 2) := by
            calc 2 * (q : ℝ) * (1 + Real.log (Y : ℝ)) ^ 2
                ≤ 2 * L ^ A * (2 * L) ^ 2 := mul_le_mul (by linarith)
                    (pow_le_pow_left₀ (by positivity) hlogY_le 2) (by positivity) (by positivity)
              _ = 8 * (L ^ A * L ^ (2 : ℝ)) := by
                    rw [mul_pow, ← Real.rpow_natCast]; norm_num; ring
              _ = 8 * L ^ (A + 2) := by rw [← Real.rpow_add hlogN_pos]
          have h3 : L ^ (A + 2) ≤ (N : ℝ) * L ^ (-B) := by
            rw [Real.rpow_neg hlogN_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
              ← Real.rpow_add hlogN_pos]
            exact ((Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)).trans hL_dom).trans
              ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
                (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
          calc _ ≤ 8 * L ^ (A + 2) := h1.trans h2
            _ ≤ 8 * ((N : ℝ) * L ^ (-B)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
            _ = 8 * (N : ℝ) * L ^ (-B) := by ring
        calc _ ≤ C_sw * (2 : ℝ) ^ A' * (N : ℝ) * L ^ (-B) + 8 * (N : ℝ) * L ^ (-B) :=
              (norm_add_le _ _).trans (add_le_add hsw_bd hncop_bd)
          _ ≤ (C_sw * (2 : ℝ) ^ A' + 10) * (N : ℝ) * L ^ (-B) := by
              have : 0 ≤ (N : ℝ) * L ^ (-B) := by positivity
              linarith
    have hvar : 1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ n - ψ (n + 1)‖ ≤
        (2 * Real.pi + 1) * (1 + (N : ℝ) * |δ|) := by
      have hstep : ∀ n : ℕ, ‖ψ n - ψ (n + 1)‖ ≤ 2 * Real.pi * |δ| := fun n ↦ by
        dsimp [ψ]
        refine (norm_stdExp_sub_stdExp_le_two_pi_mul_distInt _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hdiff : (n : ℝ) * δ - ((n + 1 : ℕ) : ℝ) * δ = -δ := by push_cast; ring
        rw [hdiff, Real.distInt_neg]
        simpa using Real.distInt_le_abs_sub_int δ 0
      have hsum_le : ∑ n ∈ Icc 1 (N - 1), ‖ψ n - ψ (n + 1)‖ ≤
          2 * Real.pi * ((N : ℝ) * |δ|) := by
        calc _ ≤ ∑ _n ∈ Icc 1 (N - 1), (2 * Real.pi * |δ|) :=
              Finset.sum_le_sum fun n _ ↦ hstep n
          _ = ((N - 1 : ℕ) : ℝ) * (2 * Real.pi * |δ|) := by
              rw [Finset.sum_const, Nat.card_Icc, show N - 1 + 1 - 1 = N - 1 by omega,
                nsmul_eq_mul]
          _ ≤ (N : ℝ) * (2 * Real.pi * |δ|) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1)) (by positivity)
          _ = 2 * Real.pi * ((N : ℝ) * |δ|) := by ring
      nlinarith [Real.pi_pos, mul_nonneg hNp.le (abs_nonneg δ)]
    have habel := abel_sum_Icc_le (by omega : 1 ≤ N) ψ
      (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ) * g k - S)
      (fun n _ ↦ by dsimp [ψ]; rw [norm_stdExp]) hpart
    have hfirst : ‖∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℂ) * g n - S) * ψ n‖ ≤
        C_big * (1 + (N : ℝ) * |δ|) * (N : ℝ) * L ^ (-B) := by
      calc _ ≤ ((C_sw * (2 : ℝ) ^ A' + 10) * (N : ℝ) * L ^ (-B)) *
                ((2 * Real.pi + 1) * (1 + (N : ℝ) * |δ|)) :=
              habel.trans (mul_le_mul_of_nonneg_left hvar (by positivity))
        _ = C_main * (1 + (N : ℝ) * |δ|) * (N : ℝ) * L ^ (-B) := by dsimp [C_main]; ring
        _ ≤ C_big * (1 + (N : ℝ) * |δ|) * (N : ℝ) * L ^ (-B) := by
              gcongr; exact le_max_left _ _
    rw [hexp_eq]
    exact (norm_add_le _ _).trans (add_le_add hfirst hmain_term)

/-- **Cancellation of Irrational Prime Exponential Sums**: for every irrational real number
$\theta$, $\lim_{N \to \infty} N^{-1} \sum_{n = 1}^{N} \Lambda(n)\,e(n\theta) = 0$. -/
theorem tendsto_primeExpSum_div_of_irrational {θ : ℝ} (hθ : Irrational θ) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * primeExpSum (N : ℝ) θ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  let β₀ : ℝ := Int.fract θ
  have hβ₀_mem : β₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩
  have hβ₀_irr : Irrational β₀ := by
    rintro ⟨r, hr⟩
    exact hθ ⟨r + ⌊θ⌋, by push_cast; linarith [Int.fract_add_floor θ, hr]⟩
  have hper : ∀ N : ℕ, primeExpSum (N : ℝ) θ = primeExpSum (N : ℝ) β₀ := fun N ↦ by
    have h1 : θ = β₀ + (⌊θ⌋ : ℝ) := by dsimp [β₀]; linarith [Int.fract_add_floor θ]
    rw [h1]
    simpa only [mul_one] using (primeExpSum_periodic (N : ℝ)).int_mul ⌊θ⌋ β₀
  obtain ⟨C_maj, hCmaj_pos, hMaj⟩ := exists_primeExpSum_majorArc_bound 10 12
    (by norm_num) (by norm_num)
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
    (PaperLib.Nat.tendsto_totient_atTop.eventually (eventually_gt_atTop (Nat.ceil (2 / ε) + 1)))
  let Q₁ : ℕ := max Q₀ 1; let S_rat : Finset (ℕ × ℕ) := (Icc 1 Q₁) ×ˢ (Icc 1 Q₁)
  have hS_ne : S_rat.Nonempty := ⟨(1, 1), by simp [S_rat, Q₁]⟩
  have hdist_pos : ∀ pq ∈ S_rat, 0 < Real.distInt (β₀ - (pq.2 : ℝ) / pq.1) := by
    intro pq hpq; rw [mem_product, mem_Icc, mem_Icc] at hpq; by_contra hle0
    have heq0 : Real.distInt (β₀ - (pq.2 : ℝ) / pq.1) = 0 :=
      le_antisymm (not_lt.mp hle0) (Real.distInt_nonneg _)
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (β₀ - (pq.2 : ℝ) / pq.1)
    rw [hm, abs_eq_zero, sub_eq_zero] at heq0
    have hrat : β₀ = (((pq.2 : ℚ) / (pq.1 : ℚ) + (m : ℚ) : ℚ) : ℝ) := by
      push_cast; linarith
    exact hβ₀_irr ⟨_, hrat.symm⟩
  let η : ℝ := S_rat.inf' hS_ne (fun pq ↦ Real.distInt (β₀ - (pq.2 : ℝ) / pq.1))
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hS_ne).mpr hdist_pos
  obtain ⟨N_log, _, hdom_log⟩ := exists_nat_log_rpow_le (E := 30) (η := 1 / 5)
    (by norm_num) (by norm_num)
  have hlog_tendsto : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_L : ∀ᶠ N : ℕ in atTop,
      max 4 (max (4 * C_maj / ε + 2) ((600 / ε) ^ 2 + 2)) ≤ Real.log (N : ℝ) :=
    hlog_tendsto.eventually (eventually_ge_atTop _)
  have hev_eta : ∀ᶠ N : ℕ in atTop,
      (1 + Real.log (N : ℝ)) ^ (10 : ℝ) / (N : ℝ) < η := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(4 / 5 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop N_log, h0.eventually (gt_mem_nhds hη_pos), hev_L]
      with N hN1 hN2 hL
    have hNp : (0 : ℝ) < N := by
      rcases eq_or_ne N 0 with rfl | hN0
      · simp only [Nat.cast_zero, Real.log_zero] at hL
        linarith [le_trans (le_max_left 4 _) hL]
      · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := le_trans (by norm_num) (le_trans (le_max_left 4 _) hL)
    have h10_le : (1 + Real.log (N : ℝ)) ^ (10 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (10 : ℝ) ≤ 30)).trans
        (hdom_log N hN1)
    calc (1 + Real.log (N : ℝ)) ^ (10 : ℝ) / (N : ℝ)
        ≤ (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (-1 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_right h10_le (by positivity)
      _ = (N : ℝ) ^ (-(4 / 5 : ℝ)) := by rw [← Real.rpow_add hNp]; norm_num
      _ < η := hN2
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hev_L.and (hev_eta.and (eventually_ge_atTop (max N_log 55))))
  refine ⟨N₁, fun N hN ↦ ?_⟩
  rcases hN₁ N hN with ⟨hL_max, hη_bd, hN_ge⟩
  have hN55 : 55 ≤ N := (le_max_right _ _).trans hN_ge
  have hN_log_ge : N_log ≤ N := (le_max_left _ _).trans hN_ge
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (N : ℝ); have hL4 : 4 ≤ L := (le_max_left _ _).trans hL_max
  have hL_pos : 0 < L := by linarith
  have hL_cmaj : 4 * C_maj / ε + 2 ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hL_max)
  have hL_min : (600 / ε) ^ 2 + 2 ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL_max)
  have hdomN : (1 + L) ^ (30 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := hdom_log N hN_log_ge
  let Q : ℕ := ⌊L ^ (10 : ℝ)⌋₊; let K : ℝ := (N : ℝ) / L ^ (10 : ℝ)
  have hL10_ge2 : 2 ≤ L ^ (10 : ℝ) := by
    have : (4 : ℝ) ^ (1 : ℝ) ≤ L ^ (10 : ℝ) :=
      (Real.rpow_le_rpow (by norm_num) hL4 zero_le_one).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    rw [Real.rpow_one] at this; linarith
  have hQ1 : 1 ≤ Q := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ L ^ (10 : ℝ)))
  have hQ_le : (Q : ℝ) ≤ L ^ (10 : ℝ) := Nat.floor_le (by positivity)
  have hQ_ge_half : L ^ (10 : ℝ) / 2 ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (L ^ (10 : ℝ))
    linarith
  have h2Q_lt_K : 2 * (Q : ℝ) < K := by
    have hL20 : 2 * L ^ (20 : ℝ) < (N : ℝ) := by
      have h1 : L ^ (20 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
        (Real.rpow_le_rpow hL_pos.le (by linarith : L ≤ 1 + L) (by norm_num)).trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (20 : ℝ) ≤ 30)).trans
            hdomN)
      have h2 : 2 * (N : ℝ) ^ (1 / 5 : ℝ) < (N : ℝ) := by
        have hN45 : (4 : ℝ) < (N : ℝ) ^ (4 / 5 : ℝ) := by
          have hN55_R : (55 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN55
          have hpow5 : (4 : ℝ) ^ (5 : ℝ) < ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℝ) := by
            rw [← Real.rpow_mul hNp.le]
            norm_num
            calc (1024 : ℝ) < (55 : ℝ) ^ 4 := by norm_num
              _ ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hN55_R 4
          by_contra hle4; push Not at hle4
          exact not_le_of_gt hpow5 (Real.rpow_le_rpow (by positivity) hle4 (by norm_num))
        calc 2 * (N : ℝ) ^ (1 / 5 : ℝ)
            < (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) :=
              mul_lt_mul_of_pos_right (by linarith : (2 : ℝ) < (N : ℝ) ^ (4 / 5 : ℝ))
                (by positivity)
          _ = (N : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
      linarith
    dsimp [K]
    rw [lt_div_iff₀ (by positivity)]
    calc 2 * (Q : ℝ) * L ^ (10 : ℝ)
        ≤ 2 * L ^ (10 : ℝ) * L ^ (10 : ℝ) := by gcongr
      _ = 2 * L ^ (20 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hL_pos]; norm_num
      _ < (N : ℝ) := hL20
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _), hper N, norm_mul, norm_inv,
    Complex.norm_natCast]
  have hpart_arc : β₀ ∈ majorArcUnion Q K ∪ minorArcs Q K := by
    rw [majorArcUnion_union_minorArcs]; exact hβ₀_mem
  rcases hpart_arc with hmaj | hmin
  · obtain ⟨q, hq_mem, a, ha_mem, hcop, harc⟩ := mem_majorArcUnion_iff.mp hmaj
    rw [mem_Icc] at hq_mem ha_mem; rw [mem_majorArc_iff] at harc
    have hq1 : 1 ≤ q := hq_mem.1
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hqL : (q : ℝ) ≤ L ^ (10 : ℝ) := (Nat.cast_le.mpr hq_mem.2).trans hQ_le
    have hdist_le : Real.distInt (β₀ - (a : ℝ) / q) ≤ L ^ (10 : ℝ) / (N : ℝ) := by
      have h1 : 1 / ((q : ℝ) * K) = L ^ (10 : ℝ) / ((q : ℝ) * (N : ℝ)) := by
        dsimp [K]; field_simp [hq_pos.ne', hNp.ne']
      have harc_dist := harc.2
      rw [h1] at harc_dist
      refine harc_dist.trans (div_le_div_of_nonneg_left (by positivity) hNp ?_)
      exact le_mul_of_one_le_left hNp.le (Nat.one_le_cast.mpr hq1)
    have hdist_lt_eta : Real.distInt (β₀ - (a : ℝ) / q) < η := by
      refine hdist_le.trans_lt (lt_of_le_of_lt ?_ hη_bd)
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hL_pos.le (by linarith) (by norm_num)) hNp.le
    have hq_gt_Q0 : Q₀ < q := by
      have hq_gt_Q1 : Q₁ < q := by
        by_contra hq_le_Q1; push Not at hq_le_Q1
        have hpq_mem : (q, a) ∈ S_rat := by
          rw [mem_product, mem_Icc, mem_Icc]
          exact ⟨⟨hq1, hq_le_Q1⟩, ⟨ha_mem.1, ha_mem.2.trans hq_le_Q1⟩⟩
        have hge_eta : η ≤ Real.distInt (β₀ - (a : ℝ) / q) := Finset.inf'_le _ hpq_mem
        linarith
      exact lt_of_le_of_lt (le_max_left _ _) hq_gt_Q1
    have htot_gt : 2 / ε < (q.totient : ℝ) := by
      have hgt := hQ₀ q hq_gt_Q0.le
      calc 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
        _ < (q.totient : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.le_succ _) hgt)
    have hinv_tot_lt : (q.totient : ℝ)⁻¹ < ε / 2 := by
      rw [inv_lt_iff_one_lt_mul₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1))]
      have hmul := mul_lt_mul_of_pos_right htot_gt (half_pos hε)
      have hcan : 2 / ε * (ε / 2) = 1 := by field_simp [hε.ne']
      linarith
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (β₀ - (a : ℝ) / q)
    let δ : ℝ := β₀ - (a : ℝ) / q - (m : ℝ)
    have hδ_abs : |δ| = Real.distInt (β₀ - (a : ℝ) / q) := by dsimp [δ]; exact hm.symm
    have hNδ_le : (N : ℝ) * |δ| ≤ L ^ (10 : ℝ) := by
      rw [hδ_abs]
      have := mul_le_mul_of_nonneg_left hdist_le hNp.le
      rwa [mul_div_cancel₀ _ hNp.ne'] at this
    have hsum_eq : primeExpSum (N : ℝ) β₀ = primeExpSum (N : ℝ) ((a : ℝ) / q + δ) := by
      have hβ_eq : β₀ = ((a : ℝ) / q + δ) + (m : ℝ) := by dsimp [δ]; ring
      rw [hβ_eq]
      simpa only [mul_one] using (primeExpSum_periodic (N : ℝ)).int_mul m ((a : ℝ) / q + δ)
    rw [hsum_eq]
    have hbd := hMaj N q a δ (by omega) hq1 hqL hcop
    have herr_lt : C_maj * (1 + (N : ℝ) * |δ|) * L ^ (-12 : ℝ) < ε / 2 := by
      have h1L : 1 + (N : ℝ) * |δ| ≤ 2 * L ^ (10 : ℝ) := by linarith
      have hprod : (1 + (N : ℝ) * |δ|) * L ^ (-12 : ℝ) ≤ 2 / L := by
        calc (1 + (N : ℝ) * |δ|) * L ^ (-12 : ℝ)
            ≤ 2 * (L ^ (10 : ℝ) * L ^ (-12 : ℝ)) := by
              have := mul_le_mul_of_nonneg_right h1L (by positivity : (0 : ℝ) ≤ L ^ (-12 : ℝ))
              linarith
          _ = 2 * L ^ (-2 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
          _ ≤ 2 * L ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)
          _ = 2 / L := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      calc C_maj * (1 + (N : ℝ) * |δ|) * L ^ (-12 : ℝ)
          ≤ C_maj * (2 / L) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod hCmaj_pos.le
        _ < ε / 2 := by
            rw [mul_div_assoc', div_lt_iff₀ hL_pos]
            have hmul := mul_lt_mul_of_pos_right
              (lt_of_lt_of_le (by linarith : 4 * C_maj / ε < 4 * C_maj / ε + 2) hL_cmaj)
              (half_pos hε)
            have hcan : 4 * C_maj / ε * (ε / 2) = 2 * C_maj := by field_simp [hε.ne']; ring
            linarith
    calc (N : ℝ)⁻¹ * ‖primeExpSum (N : ℝ) ((a : ℝ) / q + δ)‖
        ≤ (N : ℝ)⁻¹ *
            (C_maj * (1 + (N : ℝ) * |δ|) * (N : ℝ) * L ^ (-12 : ℝ) + (N : ℝ) / q.totient) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = C_maj * (1 + (N : ℝ) * |δ|) * L ^ (-12 : ℝ) + (q.totient : ℝ)⁻¹ := by
          field_simp [hNp.ne']
      _ < ε / 2 + ε / 2 := add_lt_add herr_lt hinv_tot_lt
      _ = ε := add_halves ε
  · have hbd := norm_primeExpSum_le_of_mem_minorArcs (N := (N : ℝ))
      (by exact_mod_cast (by omega : 2 ≤ N)) hQ1 h2Q_lt_K hmin
    have hQ_rpow : (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * L ^ (-5 : ℝ) := by
      have h1 : (L ^ (10 : ℝ) / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) * L ^ (-5 : ℝ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
          ← Real.rpow_mul hL_pos.le, ← Real.rpow_neg_one 2, ← Real.rpow_mul (by norm_num)]
        norm_num; ring
      have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1)
      calc (Q : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (L ^ (10 : ℝ) / 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hQ_ge_half (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * L ^ (-5 : ℝ) := h1
        _ ≤ 2 * L ^ (-5 : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
    have hK_rpow : K ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * L ^ (-5 : ℝ) := by
      dsimp [K]
      rw [div_eq_mul_inv, Real.mul_rpow hNp.le (by positivity),
        ← Real.rpow_neg hL_pos.le, ← Real.rpow_mul hL_pos.le]
      norm_num
    have hN45_le : (N : ℝ) ^ (4 / 5 : ℝ) ≤ (N : ℝ) * L ^ (-5 : ℝ) := by
      have hL5 : L ^ (5 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
        (Real.rpow_le_rpow hL_pos.le (by linarith : L ≤ 1 + L) (by norm_num)).trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (5 : ℝ) ≤ 30)).trans
            hdomN)
      rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc (N : ℝ) ^ (4 / 5 : ℝ) * L ^ (5 : ℝ)
          ≤ (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left hL5 (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
    have h1L4 : (1 + L) ^ 4 ≤ 4 * L ^ (4 : ℝ) := by
      have hle : 1 + L ≤ (5 / 4 : ℝ) * L := by linarith
      have hpow : ((5 / 4 : ℝ) * L) ^ 4 ≤ 4 * L ^ 4 := by
        rw [mul_pow]; gcongr; norm_num
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (pow_le_pow_left₀ (by linarith) hle 4).trans hpow
    have hmain_sum : (N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
        (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) ≤ 4 * (N : ℝ) * L ^ (-5 : ℝ) := by
      have h3 : (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) = (N : ℝ) * L ^ (-5 : ℝ) := by
        rw [hK_rpow, ← mul_assoc, ← Real.rpow_add hNp,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      have h1 : (N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (N : ℝ) * L ^ (-5 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hQ_rpow hNp.le; linarith
      linarith
    have htot_min : (N : ℝ)⁻¹ * ‖primeExpSum (N : ℝ) β₀‖ ≤ 1200 * L ^ (-1 : ℝ) := by
      calc (N : ℝ)⁻¹ * ‖primeExpSum (N : ℝ) β₀‖
          ≤ (N : ℝ)⁻¹ * (75 * (1 + L) ^ 4 * (4 * (N : ℝ) * L ^ (-5 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (hbd.trans (mul_le_mul_of_nonneg_left hmain_sum (by positivity))) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * (75 * (4 * L ^ (4 : ℝ)) * (4 * (N : ℝ) * L ^ (-5 : ℝ))) := by gcongr
        _ = 1200 * (L ^ (4 : ℝ) * L ^ (-5 : ℝ)) := by field_simp [hNp.ne']; ring
        _ = 1200 * L ^ (-1 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
    have hL_gt : 1200 / ε < L := by
      set u : ℝ := 600 / ε
      have h2u : 1200 / ε = 2 * u := by dsimp [u]; ring
      have hsq : 2 * u < u ^ 2 + 2 := by nlinarith [sq_nonneg (u - 1)]
      linarith
    calc (N : ℝ)⁻¹ * ‖primeExpSum (N : ℝ) β₀‖
        ≤ 1200 / L := by rwa [Real.rpow_neg_one, ← div_eq_mul_inv] at htot_min
      _ < ε := by
          rw [div_lt_iff₀ hL_pos]
          have hmul := mul_lt_mul_of_pos_right hL_gt hε
          rw [div_mul_cancel₀ _ hε.ne'] at hmul; linarith

end PaperLib.CircleMethod

end
