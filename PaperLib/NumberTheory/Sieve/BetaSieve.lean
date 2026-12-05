module

public import PaperLib.NumberTheory.Sieve.Defs
public import PaperLib.NumberTheory.Sieve.DualDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit Rosser--Iwaniec Beta-Sieve Weights, Buchstab Identity, and Prime-Factor Recursion

This module constructs the explicit Rosser--Iwaniec upper and lower beta-sieve divisor families and
weights $\lambda_d^\pm$, proves their truncation bounds $d < D$ and pointwise Möbius sandwich
inequalities, and establishes the exact Buchstab boundary error identity, finite Euler-product
telescoping identity, multinomial divisor bound, and two-step geometric prime-factor recursion:

- **Beta-sieve divisors, weights, and stopped pairs**: `Nat.IsBetaSieveDivisor`,
  `Nat.betaSieveWeight`, and `Nat.IsBetaSieveStoppedPair`, with decidability instances, boundary
  evaluations, unit-magnitude bound $|\lambda_d^\pm| \le 1$, and active-locus witnesses on
  squarefree composite integers ($d = 6$ and $d = 30$).
- **Least-prime peeling, level-$D$ truncation, and sandwich bounds**: inductive factorization
  `Nat.exists_mul_minFac_of_squarefree_ne_one` and `Nat.isBetaSieveDivisor_mul_prime_iff`,
  level-$D$ vanishing bounds `Nat.betaSieveWeight_true_eq_zero_of_le` and
  `Nat.betaSieveWeight_false_eq_zero_of_le`, paired divisor-sum cancellation
  `Nat.sum_divisors_mul_prime_betaSieveWeight`, upper Möbius admissibility
  `Nat.isUpperMoebius_betaSieveWeight_true`, and pointwise $\gcd(n, P)$ sandwich inequalities.
- **Buchstab boundary identity, Euler telescoping, multinomial bound, and geometric recursion**:
  `Nat.sum_divisors_betaSieveWeight_mul_sub_prod`,
  `Nat.prod_mul_sum_divisors_betaSieveWeight_sub_one`, `Finset.sum_mul_prod_lt_eq_one_sub_prod`,
  `Nat.sum_divisors_card_primeFactors_le_pow_div_factorial`,
  `Nat.le_rpow_mul_rpow_of_isBetaSieveDivisor_active_parity`, and
  `Nat.log_le_of_isBetaSieveDivisor_active_parity`.

## Main declarations

- `Nat.IsBetaSieveDivisor`, `Nat.betaSieveWeight`, `Nat.IsBetaSieveStoppedPair`
- `Nat.isBetaSieveDivisor_mul_prime_iff`, `Nat.lt_of_isBetaSieveDivisor_true`,
  `Nat.lt_of_isBetaSieveDivisor_false`, `Nat.betaSieveWeight_true_eq_zero_of_le`,
  `Nat.betaSieveWeight_false_eq_zero_of_le`
- `Nat.sum_divisors_mul_prime_betaSieveWeight`, `Nat.isUpperMoebius_betaSieveWeight_true`,
  `Nat.le_sum_divisors_gcd_betaSieveWeight_true`, `Nat.sum_divisors_gcd_betaSieveWeight_false_le`
- `Nat.sum_divisors_betaSieveWeight_mul_sub_prod`,
  `Nat.prod_mul_sum_divisors_betaSieveWeight_sub_one`, `Finset.sum_mul_prod_lt_eq_one_sub_prod`,
  `Nat.sum_divisors_card_primeFactors_le_pow_div_factorial`,
  `Nat.le_rpow_mul_rpow_of_isBetaSieveDivisor_active_parity`,
  `Nat.log_le_of_isBetaSieveDivisor_active_parity`
-/

@[expose] public section

namespace Nat

open scoped ArithmeticFunction.Moebius

/-! ### Beta-Sieve Divisors, Upper/Lower Weights, and Stopped Pairs -/

/-- Rosser--Iwaniec beta-sieve admissibility predicate on a natural number $d$: $d$ is squarefree,
and for every prime factor $p$ of $d$ whose index from largest to smallest prime factor of $d$ has
active parity (an even number of strictly larger prime factors when `upper = true`, and an odd
number when `upper = false`), $(\prod_{q \mid d,\, q > p} q) \cdot p^{\beta + 1} < D$. -/
def IsBetaSieveDivisor (upper : Bool) (D β : ℝ) (d : ℕ) : Prop :=
  Squarefree d ∧ ∀ p ∈ d.primeFactors,
    (if upper then Even (d.primeFactors.filter (p < ·)).card
     else Odd (d.primeFactors.filter (p < ·)).card) →
      (∏ q ∈ d.primeFactors with p < q, (q : ℝ)) * (p : ℝ) ^ (β + 1) < D

/-- Definitional characterization of `Nat.IsBetaSieveDivisor`. -/
@[simp, grind =]
lemma isBetaSieveDivisor_iff {upper : Bool} {D β : ℝ} {d : ℕ} :
    IsBetaSieveDivisor upper D β d ↔ Squarefree d ∧ ∀ p ∈ d.primeFactors,
      (if upper then Even (d.primeFactors.filter (p < ·)).card
       else Odd (d.primeFactors.filter (p < ·)).card) →
        (∏ q ∈ d.primeFactors with p < q, (q : ℝ)) * (p : ℝ) ^ (β + 1) < D := Iff.rfl

/-- Classical decidability instance for `Nat.IsBetaSieveDivisor`. -/
noncomputable instance instDecidableIsBetaSieveDivisor (upper : Bool) (D β : ℝ) (d : ℕ) :
    Decidable (IsBetaSieveDivisor upper D β d) :=
  Classical.dec _

/-- The unit divisor $1$ is always a beta-sieve divisor. -/
lemma isBetaSieveDivisor_one (upper : Bool) (D β : ℝ) : IsBetaSieveDivisor upper D β 1 :=
  ⟨squarefree_one, by simp⟩

/-- Zero is never a beta-sieve divisor. -/
lemma not_isBetaSieveDivisor_zero (upper : Bool) (D β : ℝ) : ¬ IsBetaSieveDivisor upper D β 0 :=
  fun h ↦ not_squarefree_zero h.1

/-- Satisfiability witness for `Nat.IsBetaSieveDivisor`. -/
lemma exists_isBetaSieveDivisor (upper : Bool) (D β : ℝ) :
    ∃ d : ℕ, IsBetaSieveDivisor upper D β d := ⟨1, isBetaSieveDivisor_one upper D β⟩

/-- Non-tautology witness for `Nat.IsBetaSieveDivisor`. -/
lemma exists_not_isBetaSieveDivisor (upper : Bool) (D β : ℝ) :
    ∃ d : ℕ, ¬ IsBetaSieveDivisor upper D β d := ⟨0, not_isBetaSieveDivisor_zero upper D β⟩

/-- Peeling the smallest prime factor $p$ from `Nat.IsBetaSieveDivisor upper D β (a * p)` when $a$
is squarefree and every prime factor of $a$ exceeds $p$. -/
theorem isBetaSieveDivisor_mul_prime_iff {upper : Bool} {D β : ℝ} {a p : ℕ} (ha : Squarefree a)
    (hp : p.Prime) (hgt : ∀ q ∈ a.primeFactors, p < q) :
    IsBetaSieveDivisor upper D β (a * p) ↔
      IsBetaSieveDivisor upper D β a ∧
        ((if upper then Even a.primeFactors.card else Odd a.primeFactors.card) →
          (a : ℝ) * (p : ℝ) ^ (β + 1) < D) := by
  have hp_not_mem : p ∉ a.primeFactors := fun hm ↦ lt_irrefl p (hgt p hm)
  have hndvd : ¬ p ∣ a := fun hd ↦ hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp, hd, ha.ne_zero⟩)
  have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hap_sq : Squarefree (a * p) := Nat.squarefree_mul_iff.mpr ⟨hcop, ha, hp.squarefree⟩
  have hpf : (a * p).primeFactors = insert p a.primeFactors := by
    rw [hcop.primeFactors_mul, hp.primeFactors, Finset.union_comm, Finset.singleton_union]
  have hflt_p : (insert p a.primeFactors).filter (p < ·) = a.primeFactors := by
    ext q; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hq, hlt⟩ ↦ hq.resolve_left (ne_of_gt hlt), fun hq ↦ ⟨Or.inr hq, hgt q hq⟩⟩
  have hflt_q : ∀ r ∈ a.primeFactors,
      (insert p a.primeFactors).filter (r < ·) = a.primeFactors.filter (r < ·) := fun r hr ↦ by
    have hpr : p < r := hgt r hr
    ext q; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hq, hlt⟩ ↦ ⟨hq.resolve_left (by omega), hlt⟩, fun ⟨hq, hlt⟩ ↦ ⟨Or.inr hq, hlt⟩⟩
  have hprod_a : (∏ q ∈ a.primeFactors, (q : ℝ)) = (a : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha]
  simp only [isBetaSieveDivisor_iff, hap_sq, ha, true_and, hpf, Finset.forall_mem_insert]
  rw [hflt_p, hprod_a]
  exact ⟨fun ⟨hp_c, ha_c⟩ ↦ ⟨fun r hr ↦ by rw [← hflt_q r hr]; exact ha_c r hr, hp_c⟩,
    fun ⟨ha_c, hp_c⟩ ↦ ⟨hp_c, fun r hr ↦ by rw [hflt_q r hr]; exact ha_c r hr⟩⟩

/-- Active-locus upper beta-sieve witness ($d = 6 > 1$): $6 \in \mathcal{D}^+(10, 1)$, where the
active cutoff at prime factor $3$ holds via $1 \cdot 3^2 = 9 < 10$. -/
lemma isBetaSieveDivisor_true_six : IsBetaSieveDivisor true 10 1 6 := by
  have h3 : IsBetaSieveDivisor true 10 1 3 := by
    rw [show (3 : ℕ) = 1 * 3 by rfl,
      isBetaSieveDivisor_mul_prime_iff squarefree_one Nat.prime_three (by simp)]
    exact ⟨isBetaSieveDivisor_one _ _ _, fun _ ↦ by norm_num⟩
  rw [show (6 : ℕ) = 3 * 2 by rfl,
    isBetaSieveDivisor_mul_prime_iff Nat.prime_three.squarefree Nat.prime_two
      (by simp [Nat.prime_three.primeFactors])]
  exact ⟨h3, fun h ↦ by simp [Nat.prime_three.primeFactors] at h⟩

/-- Active-locus lower beta-sieve witness ($d = 30 > 1$): $30 \in \mathcal{D}^-(50, 1)$, where the
active cutoff at prime factor $3$ holds via $5 \cdot 3^2 = 45 < 50$. -/
lemma isBetaSieveDivisor_false_thirty : IsBetaSieveDivisor false 50 1 30 := by
  have hp5 : Nat.Prime 5 := by decide
  have h5 : IsBetaSieveDivisor false 50 1 5 := by
    rw [show (5 : ℕ) = 1 * 5 by rfl,
      isBetaSieveDivisor_mul_prime_iff squarefree_one hp5 (by simp)]
    exact ⟨isBetaSieveDivisor_one _ _ _, fun h ↦ by simp at h⟩
  have hcop53 : Nat.Coprime 5 3 := by decide
  have h15_sq : Squarefree 15 :=
    Nat.squarefree_mul_iff.mpr ⟨hcop53, hp5.squarefree, Nat.prime_three.squarefree⟩
  have h15_pf : (15 : ℕ).primeFactors = {5, 3} := by
    rw [show (15 : ℕ) = 5 * 3 by rfl, hcop53.primeFactors_mul, hp5.primeFactors,
      Nat.prime_three.primeFactors]; rfl
  have h15 : IsBetaSieveDivisor false 50 1 15 := by
    rw [show (15 : ℕ) = 5 * 3 by rfl,
      isBetaSieveDivisor_mul_prime_iff hp5.squarefree Nat.prime_three (by simp [hp5.primeFactors])]
    exact ⟨h5, fun _ ↦ by norm_num⟩
  rw [show (30 : ℕ) = 15 * 2 by rfl,
    isBetaSieveDivisor_mul_prime_iff h15_sq Nat.prime_two (by simp [h15_pf])]
  exact ⟨h15, fun h ↦ absurd (h15_pf ▸ h) (by decide)⟩

/-- Every squarefree natural number $d \ne 1$ factors as $d = a p$ where $p = d.\mathrm{minFac}$ is
prime, $a$ is squarefree, every prime factor of $a$ exceeds $p$, and
$\omega(d) = \omega(a) + 1$. -/
lemma exists_mul_minFac_of_squarefree_ne_one {d : ℕ} (hd : Squarefree d) (hd1 : d ≠ 1) :
    ∃ a p : ℕ, d = a * p ∧ p = d.minFac ∧ p.Prime ∧ Squarefree a ∧
      (∀ q ∈ a.primeFactors, p < q) ∧ d.primeFactors.card = a.primeFactors.card + 1 := by
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd1
  rcases Nat.minFac_dvd d with ⟨a, hd_eq⟩
  rw [mul_comm] at hd_eq
  change d = a * p at hd_eq
  have hap_sq : Nat.Coprime a p ∧ Squarefree a ∧ Squarefree p :=
    Nat.squarefree_mul_iff.mp (hd_eq ▸ hd)
  have hgt : ∀ q ∈ a.primeFactors, p < q := fun q hq ↦ by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ d := hd_eq.symm ▸ (Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_right a p)
    have hle : p ≤ q := Nat.minFac_le_of_dvd hqp.two_le hqd
    have hne : p ≠ q := fun heq ↦ Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, heq ▸ Nat.dvd_of_mem_primeFactors hq, dvd_rfl⟩ hap_sq.1
    omega
  have hcard : d.primeFactors.card = a.primeFactors.card + 1 := by
    rw [hd_eq, hap_sq.1.primeFactors_mul,
      Finset.card_union_of_disjoint hap_sq.1.disjoint_primeFactors, hp.primeFactors,
      Finset.card_singleton]
  exact ⟨a, p, hd_eq, rfl, hp, hap_sq.2.1, hgt, hcard⟩

private lemma lt_of_isBetaSieveDivisor_aux {upper : Bool} {D β : ℝ} {d : ℕ} (hD : 1 < D)
    (hβ : 1 ≤ β) (hd : IsBetaSieveDivisor upper D β d) (hnp : upper = false → ¬ d.Prime) :
    (d : ℝ) < D := by
  by_cases hd1 : d = 1
  · subst hd1; simpa using hD
  · obtain ⟨a, p, rfl, -, hp, ha_sq, hgt, -⟩ :=
      exists_mul_minFac_of_squarefree_ne_one hd.1 hd1
    obtain ⟨ha_div, hp_cond⟩ := (isBetaSieveDivisor_mul_prime_iff ha_sq hp hgt).mp hd
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha_sq.ne_zero
    by_cases hpar : if upper then Even a.primeFactors.card else Odd a.primeFactors.card
    · have hpow : (p : ℝ) < (p : ℝ) ^ (β + 1) := by
        conv_lhs => rw [← Real.rpow_one (p : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
      calc ((a * p : ℕ) : ℝ) = (a : ℝ) * (p : ℝ) := by push_cast; ring
        _ < (a : ℝ) * (p : ℝ) ^ (β + 1) := mul_lt_mul_of_pos_left hpow ha_pos
        _ < D := hp_cond hpar
    · have ha1 : a ≠ 1 := by
        rintro rfl
        cases upper
        · exact hnp rfl (by simpa using hp)
        · simp at hpar
      obtain ⟨a', q, rfl, -, hq, ha'_sq, hgt', hcard'⟩ :=
        exists_mul_minFac_of_squarefree_ne_one ha_sq ha1
      obtain ⟨_, hq_cond⟩ := (isBetaSieveDivisor_mul_prime_iff ha'_sq hq hgt').mp ha_div
      have hpar' : if upper then Even a'.primeFactors.card else Odd a'.primeFactors.card := by
        cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpar ⊢
        · rcases Nat.not_odd_iff_even.mp hpar with ⟨m, hm⟩
          rw [hcard'] at hm; exact ⟨m - 1, by omega⟩
        · rcases Nat.not_even_iff_odd.mp hpar with ⟨m, hm⟩
          rw [hcard'] at hm; exact ⟨m, by omega⟩
      have hpq : (p : ℝ) < (q : ℝ) := by
        exact_mod_cast hgt q (Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q a', ha_sq.ne_zero⟩)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.pos
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
      have ha'_pos : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha'_sq.ne_zero
      have hmul_lt : (q : ℝ) * (p : ℝ) < (q : ℝ) ^ (β + 1) := by
        calc (q : ℝ) * (p : ℝ) < (q : ℝ) * (q : ℝ) := mul_lt_mul_of_pos_left hpq hq_pos
          _ = (q : ℝ) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; ring
          _ ≤ (q : ℝ) ^ (β + 1) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num; linarith)
      calc ((a' * q * p : ℕ) : ℝ) = (a' : ℝ) * ((q : ℝ) * (p : ℝ)) := by push_cast; ring
        _ < (a' : ℝ) * (q : ℝ) ^ (β + 1) := mul_lt_mul_of_pos_left hmul_lt ha'_pos
        _ < D := hq_cond hpar'

/-- Every upper beta-sieve divisor $d$ satisfies $d < D$ whenever $1 < D$ and $1 \le \beta$. -/
theorem lt_of_isBetaSieveDivisor_true {D β : ℝ} {d : ℕ} (hD : 1 < D) (hβ : 1 ≤ β)
    (hd : IsBetaSieveDivisor true D β d) : (d : ℝ) < D :=
  lt_of_isBetaSieveDivisor_aux hD hβ hd (by simp)

/-- Every lower beta-sieve divisor $d$ that is not prime satisfies $d < D$ whenever $1 < D$ and
$1 \le \beta$. -/
theorem lt_of_isBetaSieveDivisor_false_of_not_prime {D β : ℝ} {d : ℕ} (hD : 1 < D) (hβ : 1 ≤ β)
    (hd : IsBetaSieveDivisor false D β d) (hd_prime : ¬ d.Prime) : (d : ℝ) < D :=
  lt_of_isBetaSieveDivisor_aux hD hβ hd fun _ ↦ hd_prime

/-- Every lower beta-sieve divisor $d$ whose prime factors are strictly less than $D$ satisfies
$d < D$ whenever $1 < D$ and $1 \le \beta$. -/
theorem lt_of_isBetaSieveDivisor_false {D β : ℝ} {d : ℕ} (hD : 1 < D) (hβ : 1 ≤ β)
    (hd : IsBetaSieveDivisor false D β d) (hpD : ∀ p ∈ d.primeFactors, (p : ℝ) < D) :
    (d : ℝ) < D := by
  by_cases hdp : d.Prime
  · exact hpD d (Nat.mem_primeFactors.mpr ⟨hdp, dvd_rfl, hdp.ne_zero⟩)
  · exact lt_of_isBetaSieveDivisor_false_of_not_prime hD hβ hd hdp

/-- Rosser--Iwaniec beta-sieve weight $\lambda^\pm(P, D, \beta; d)$ restricted to divisors of $P$,
with level $D$ and parameter $\beta$: equals $(\mu(d) : \mathbb{R})$ when $d \mid P$ and
`Nat.IsBetaSieveDivisor upper D β d`, and $0$ otherwise. -/
noncomputable def betaSieveWeight (upper : Bool) (P : ℕ) (D β : ℝ) (d : ℕ) : ℝ :=
  if d ∣ P ∧ IsBetaSieveDivisor upper D β d then (μ d : ℝ) else 0

/-- Definitional formula for `Nat.betaSieveWeight`. -/
lemma betaSieveWeight_def (upper : Bool) (P : ℕ) (D β : ℝ) (d : ℕ) :
    betaSieveWeight upper P D β d =
      if d ∣ P ∧ IsBetaSieveDivisor upper D β d then (μ d : ℝ) else 0 := rfl

/-- At $d = 0$, `Nat.betaSieveWeight` vanishes. -/
@[simp, grind =]
lemma betaSieveWeight_zero (upper : Bool) (P : ℕ) (D β : ℝ) :
    betaSieveWeight upper P D β 0 = 0 := by simp [betaSieveWeight_def]

/-- At $d = 1$, `Nat.betaSieveWeight` evaluates to $1$. -/
@[simp, grind =]
lemma betaSieveWeight_one (upper : Bool) (P : ℕ) (D β : ℝ) :
    betaSieveWeight upper P D β 1 = 1 := by simp [betaSieveWeight_def]

/-- `Nat.betaSieveWeight` vanishes whenever $d \nmid P$. -/
lemma betaSieveWeight_of_not_dvd {upper : Bool} {P d : ℕ} {D β : ℝ} (hd : ¬ d ∣ P) :
    betaSieveWeight upper P D β d = 0 := by simp [betaSieveWeight_def, hd]

/-- `Nat.betaSieveWeight` vanishes on non-squarefree arguments $d$. -/
lemma betaSieveWeight_of_not_squarefree {upper : Bool} {P d : ℕ} {D β : ℝ} (hd : ¬ Squarefree d) :
    betaSieveWeight upper P D β d = 0 := by
  rw [betaSieveWeight_def]; split_ifs with h
  · exact False.elim (hd h.2.1)
  · rfl

private lemma abs_cast_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  by_cases hd : Squarefree d
  · rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd, Int.cast_one]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd, Int.cast_zero, abs_zero]
    exact zero_le_one

/-- Every beta-sieve weight has absolute value at most $1$: $|\lambda_d^\pm| \le 1$. -/
theorem abs_betaSieveWeight_le_one (upper : Bool) (P : ℕ) (D β : ℝ) (d : ℕ) :
    |betaSieveWeight upper P D β d| ≤ 1 := by
  rw [betaSieveWeight_def]; split_ifs
  · exact abs_cast_moebius_le_one d
  · simp

/-- Upper beta-sieve weights vanish for $d \ge D$ whenever $1 < D$ and $1 \le \beta$. -/
theorem betaSieveWeight_true_eq_zero_of_le {P d : ℕ} {D β : ℝ} (hD : 1 < D) (hβ : 1 ≤ β)
    (hd : D ≤ (d : ℝ)) : betaSieveWeight true P D β d = 0 := by
  rw [betaSieveWeight_def]; split_ifs with h
  · exact False.elim (not_lt_of_ge hd (lt_of_isBetaSieveDivisor_true hD hβ h.2))
  · rfl

/-- Lower beta-sieve weights vanish for $d \ge D$ whenever $P \ne 0$, $1 < D$, $1 \le \beta$, and
all prime factors of $P$ are strictly less than $D$. -/
theorem betaSieveWeight_false_eq_zero_of_le {P d : ℕ} {D β : ℝ} (hP : P ≠ 0) (hD : 1 < D)
    (hβ : 1 ≤ β) (hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < D) (hd : D ≤ (d : ℝ)) :
    betaSieveWeight false P D β d = 0 := by
  rw [betaSieveWeight_def]; split_ifs with h
  · exact False.elim (not_lt_of_ge hd (lt_of_isBetaSieveDivisor_false hD hβ h.2 fun p hp ↦
      hpD p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans h.1, hP⟩)))
  · rfl

/-- Level-$D$ support truncation for `Nat.betaSieveWeight true`: when $1 < D$ and $1 \le \beta$,
summing $\lambda_d^+ f(d)$ over $P.\mathrm{divisors}$ restricts to divisors $d < D$. -/
theorem sum_divisors_betaSieveWeight_true_eq_filter_lt {P : ℕ} {D β : ℝ} (hD : 1 < D) (hβ : 1 ≤ β)
    (f : ℕ → ℝ) :
    ∑ d ∈ P.divisors, betaSieveWeight true P D β d * f d =
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), betaSieveWeight true P D β d * f d := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_
  have hge : D ≤ (d : ℝ) := le_of_not_gt fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hd, hlt⟩)
  rw [betaSieveWeight_true_eq_zero_of_le hD hβ hge, zero_mul]

/-- Level-$D$ support truncation for `Nat.betaSieveWeight false`: when $P \ne 0$, $1 < D$,
$1 \le \beta$, and all prime factors of $P$ are $< D$, summing $\lambda_d^- f(d)$ over
$P.\mathrm{divisors}$ restricts to divisors $d < D$. -/
theorem sum_divisors_betaSieveWeight_false_eq_filter_lt {P : ℕ} {D β : ℝ} (hP : P ≠ 0)
    (hD : 1 < D) (hβ : 1 ≤ β) (hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < D) (f : ℕ → ℝ) :
    ∑ d ∈ P.divisors, betaSieveWeight false P D β d * f d =
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), betaSieveWeight false P D β d * f d := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_
  have hge : D ≤ (d : ℝ) := le_of_not_gt fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hd, hlt⟩)
  rw [betaSieveWeight_false_eq_zero_of_le hP hD hβ hpD hge, zero_mul]

/-- Because `Nat.betaSieveWeight` is supported on divisors of $P$, summing over divisors of
$n \ge 1$ agrees with summing over divisors of $\gcd(n, P)$. -/
theorem sum_divisors_betaSieveWeight_eq_gcd (upper : Bool) {P n : ℕ} (hP : P ≠ 0) (hn : n ≠ 0)
    (D β : ℝ) :
    ∑ d ∈ n.divisors, betaSieveWeight upper P D β d =
      ∑ d ∈ (Nat.gcd n P).divisors, betaSieveWeight upper P D β d := by
  have hgcd0 : Nat.gcd n P ≠ 0 := Nat.gcd_ne_zero_right hP
  have hsub : (Nat.gcd n P).divisors ⊆ n.divisors := fun d hd ↦
    Nat.mem_divisors.mpr ⟨(Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)).1, hn⟩
  rw [← Finset.sum_subset hsub]
  intro d hdn hdnot
  exact betaSieveWeight_of_not_dvd fun hdP ↦
    hdnot (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hdn) hdP, hgcd0⟩)

/-- Stopped boundary pair predicate $(a, p) \in \mathcal{S}^\pm(D, \beta)$ in the Buchstab
boundary of the beta-sieve: $a$ is an admissible beta-sieve divisor, $p$ is prime, $\omega(a)$ has
active parity (`Even` for `true`, `Odd` for `false`), and $a \cdot p^{\beta + 1} \ge D$. -/
def IsBetaSieveStoppedPair (upper : Bool) (D β : ℝ) (a p : ℕ) : Prop :=
  IsBetaSieveDivisor upper D β a ∧ p.Prime ∧
    (if upper then Even a.primeFactors.card else Odd a.primeFactors.card) ∧
    D ≤ (a : ℝ) * (p : ℝ) ^ (β + 1)

/-- Definitional characterization of `Nat.IsBetaSieveStoppedPair`. -/
@[simp, grind =]
lemma isBetaSieveStoppedPair_iff {upper : Bool} {D β : ℝ} {a p : ℕ} :
    IsBetaSieveStoppedPair upper D β a p ↔ IsBetaSieveDivisor upper D β a ∧ p.Prime ∧
      (if upper then Even a.primeFactors.card else Odd a.primeFactors.card) ∧
      D ≤ (a : ℝ) * (p : ℝ) ^ (β + 1) := Iff.rfl

/-- Classical decidability instance for `Nat.IsBetaSieveStoppedPair`. -/
noncomputable instance instDecidableIsBetaSieveStoppedPair (upper : Bool) (D β : ℝ) (a p : ℕ) :
    Decidable (IsBetaSieveStoppedPair upper D β a p) :=
  Classical.dec _

/-- Boundary stopped-pair witness at $a = 1$: $(1, 2) \in \mathcal{S}^+(2, 1)$. -/
lemma isBetaSieveStoppedPair_true_one_two : IsBetaSieveStoppedPair true 2 1 1 2 :=
  ⟨isBetaSieveDivisor_one true 2 1, Nat.prime_two, by simp, by norm_num⟩

/-- Active-locus upper stopped-pair witness ($a > 1$): $(6, 2) \in \mathcal{S}^+(10, 1)$. -/
lemma isBetaSieveStoppedPair_true_six_two : IsBetaSieveStoppedPair true 10 1 6 2 := by
  have hcop : Nat.Coprime 2 3 := by decide
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, hcop.primeFactors_mul, Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]; rfl
  exact ⟨isBetaSieveDivisor_true_six, Nat.prime_two, by simp [hpf], by norm_num⟩

/-- Active-locus lower stopped-pair witness ($a > 1$): $(30, 2) \in \mathcal{S}^-(50, 1)$. -/
lemma isBetaSieveStoppedPair_false_thirty_two : IsBetaSieveStoppedPair false 50 1 30 2 := by
  have hp5 : Nat.Prime 5 := by decide
  have hcop53 : Nat.Coprime 5 3 := by decide
  have hcop152 : Nat.Coprime 15 2 := by decide
  have hpf : (30 : ℕ).primeFactors = {5, 3, 2} := by
    rw [show (30 : ℕ) = 5 * 3 * 2 by rfl, hcop152.primeFactors_mul, hcop53.primeFactors_mul,
      hp5.primeFactors, Nat.prime_three.primeFactors, Nat.prime_two.primeFactors]; rfl
  refine ⟨isBetaSieveDivisor_false_thirty, Nat.prime_two, ?_, by norm_num⟩
  rw [hpf]; decide

/-- Satisfiability witness for `Nat.IsBetaSieveStoppedPair`. -/
lemma exists_isBetaSieveStoppedPair (upper : Bool) :
    ∃ (D β : ℝ) (a p : ℕ), IsBetaSieveStoppedPair upper D β a p := by
  cases upper
  · exact ⟨50, 1, 30, 2, isBetaSieveStoppedPair_false_thirty_two⟩
  · exact ⟨10, 1, 6, 2, isBetaSieveStoppedPair_true_six_two⟩

/-- Zero never forms a beta-sieve stopped pair. -/
lemma not_isBetaSieveStoppedPair_zero (upper : Bool) (D β : ℝ) (p : ℕ) :
    ¬ IsBetaSieveStoppedPair upper D β 0 p := fun h ↦ not_isBetaSieveDivisor_zero upper D β h.1

/-- Non-tautology witness for `Nat.IsBetaSieveStoppedPair`. -/
lemma exists_not_isBetaSieveStoppedPair (upper : Bool) (D β : ℝ) :
    ∃ a p : ℕ, ¬ IsBetaSieveStoppedPair upper D β a p :=
  ⟨0, 2, not_isBetaSieveStoppedPair_zero upper D β 2⟩

/-! ### Paired Divisor-Sum Identity and Möbius Sandwich Inequalities -/

private lemma cast_moebius_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (μ d : ℝ) = (-1 : ℝ) ^ d.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hd,
    ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hd.ne_zero).mpr hd,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  norm_cast

private lemma sum_divisors_mul_prime_eq {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hndvd : ¬ p ∣ m)
    (f : ℕ → ℝ) :
    ∑ d ∈ (m * p).divisors, f d = ∑ a ∈ m.divisors, (f a + f (a * p)) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hmp0 : m * p ≠ 0 := mul_ne_zero hm0 hp0
  have hdiv_union : (m * p).divisors = m.divisors ∪ m.divisors.image (· * p) := by
    ext d; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨hd, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hpd : p ∣ d
      · rcases hpd with ⟨a, rfl⟩
        rw [mul_comm] at hd ⊢
        exact Or.inr ⟨a, ⟨(Nat.mul_dvd_mul_iff_right hp.pos).mp hd, hm0⟩, rfl⟩
      · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right hd, hm0⟩
    · rcases h with ⟨hd, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩
      · exact ⟨hd.trans (dvd_mul_right m p), hmp0⟩
      · exact ⟨mul_dvd_mul_right ha p, hmp0⟩
  have hdisj : Disjoint m.divisors (m.divisors.image (· * p)) := by
    refine Finset.disjoint_left.mpr fun d hd himg ↦ ?_
    rcases Finset.mem_image.mp himg with ⟨a, _, rfl⟩
    exact hndvd ((dvd_mul_left p a).trans (Nat.dvd_of_mem_divisors hd))
  have hinj : Set.InjOn (· * p) (m.divisors : Set ℕ) := fun _ _ _ _ h ↦ mul_right_cancel₀ hp0 h
  rw [hdiv_union, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]

private lemma betaSieve_pair_mul_add_eq {upper : Bool} {D β : ℝ} {a p : ℕ} {g : ℕ → ℝ}
    (ha_sq : Squarefree a) (hp : p.Prime) (hgt : ∀ q ∈ a.primeFactors, p < q)
    (hgap : g (a * p) = g a * g p) :
    (if IsBetaSieveDivisor upper D β a then (μ a : ℝ) else 0) * g a +
      (if IsBetaSieveDivisor upper D β (a * p) then (μ (a * p) : ℝ) else 0) * g (a * p) =
    (1 - g p) * ((if IsBetaSieveDivisor upper D β a then (μ a : ℝ) else 0) * g a) +
      (if IsBetaSieveStoppedPair upper D β a p then
        (if upper then (1 : ℝ) else -1) * g p * g a else 0) := by
  have hp_not_mem : p ∉ a.primeFactors := fun hm ↦ lt_irrefl p (hgt p hm)
  have hndvd : ¬ p ∣ a := fun hd ↦ hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp, hd, ha_sq.ne_zero⟩)
  have hcop_ap : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hap_sq : Squarefree (a * p) := Nat.squarefree_mul_iff.mpr ⟨hcop_ap, ha_sq, hp.squarefree⟩
  have hmu_ap : (μ (a * p) : ℝ) = -(μ a : ℝ) := by
    rw [cast_moebius_of_squarefree hap_sq, cast_moebius_of_squarefree ha_sq,
      hcop_ap.primeFactors_mul, Finset.card_union_of_disjoint hcop_ap.disjoint_primeFactors,
      hp.primeFactors, Finset.card_singleton, pow_succ, mul_neg_one]
  have hiff := isBetaSieveDivisor_mul_prime_iff (upper := upper) (D := D) (β := β) ha_sq hp hgt
  rw [hgap]
  by_cases ha_div : IsBetaSieveDivisor upper D β a
  · by_cases hpar : (if upper then Even a.primeFactors.card else Odd a.primeFactors.card)
    · by_cases hlt : (a : ℝ) * (p : ℝ) ^ (β + 1) < D
      · have hap_div : IsBetaSieveDivisor upper D β (a * p) := hiff.mpr ⟨ha_div, fun _ ↦ hlt⟩
        have hnot_stop : ¬ IsBetaSieveStoppedPair upper D β a p :=
          fun hs ↦ not_lt_of_ge hs.2.2.2 hlt
        simp only [ha_div, hap_div, hnot_stop, ↓reduceIte, hmu_ap]; ring
      · have hap_ndiv : ¬ IsBetaSieveDivisor upper D β (a * p) :=
          fun h ↦ hlt ((hiff.mp h).2 hpar)
        have hstop : IsBetaSieveStoppedPair upper D β a p :=
          ⟨ha_div, hp, hpar, le_of_not_gt hlt⟩
        have hmu_eq : (μ a : ℝ) = if upper then (1 : ℝ) else -1 := by
          rw [cast_moebius_of_squarefree ha_sq]
          cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpar ⊢ <;>
            exact hpar.neg_one_pow
        simp only [ha_div, hap_ndiv, hstop, ↓reduceIte, hmu_eq]; ring
    · have hap_div : IsBetaSieveDivisor upper D β (a * p) :=
        hiff.mpr ⟨ha_div, fun hp' ↦ False.elim (hpar hp')⟩
      have hnot_stop : ¬ IsBetaSieveStoppedPair upper D β a p := fun hs ↦ hpar hs.2.2.1
      simp only [ha_div, hap_div, hnot_stop, ↓reduceIte, hmu_ap]; ring
  · have hap_ndiv : ¬ IsBetaSieveDivisor upper D β (a * p) := fun h ↦ ha_div (hiff.mp h).1
    have hnot_stop : ¬ IsBetaSieveStoppedPair upper D β a p := fun hs ↦ ha_div hs.1
    simp only [ha_div, hap_ndiv, hnot_stop, ↓reduceIte]; ring

/-- Exact involution identity for the divisor sum of `Nat.betaSieveWeight` on $m p \mid P$, where
$p$ is a prime strictly smaller than every prime factor of $m$: pairing $a \mid m$ with $a p$
cancels all pairs except stopped boundary divisors `Nat.IsBetaSieveStoppedPair`. -/
theorem sum_divisors_mul_prime_betaSieveWeight {upper : Bool} {P m p : ℕ} {D β : ℝ}
    (hm_sq : Squarefree m) (hp : p.Prime) (hgt : ∀ q ∈ m.primeFactors, p < q) (hmP : m * p ∣ P) :
    ∑ d ∈ (m * p).divisors, betaSieveWeight upper P D β d =
      ∑ a ∈ m.divisors with IsBetaSieveStoppedPair upper D β a p,
        (if upper then (1 : ℝ) else -1) := by
  have hp_not_mem : p ∉ m.primeFactors := fun hm ↦ lt_irrefl p (hgt p hm)
  have hndvd : ¬ p ∣ m := fun hd ↦ hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp, hd, hm_sq.ne_zero⟩)
  rw [sum_divisors_mul_prime_eq hm_sq.ne_zero hp hndvd, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha_mem ↦ ?_
  have ham : a ∣ m := Nat.dvd_of_mem_divisors ha_mem
  have ha_sq : Squarefree a := hm_sq.squarefree_of_dvd ham
  have haP : a ∣ P := ham.trans ((dvd_mul_right m p).trans hmP)
  have hapP : a * p ∣ P := (mul_dvd_mul_right ham p).trans hmP
  have hgt_a : ∀ q ∈ a.primeFactors, p < q := fun q hq ↦
    hgt q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans ham, hm_sq.ne_zero⟩)
  have hw_a : betaSieveWeight upper P D β a =
      if IsBetaSieveDivisor upper D β a then (μ a : ℝ) else 0 := by
    simp only [betaSieveWeight_def, haP, true_and]
  have hw_ap : betaSieveWeight upper P D β (a * p) =
      if IsBetaSieveDivisor upper D β (a * p) then (μ (a * p) : ℝ) else 0 := by
    simp only [betaSieveWeight_def, hapP, true_and]
  have hpair := betaSieve_pair_mul_add_eq (upper := upper) (D := D) (β := β)
    (g := fun _ ↦ (1 : ℝ)) ha_sq hp hgt_a (by ring)
  simp only [mul_one, sub_self, zero_mul, zero_add] at hpair
  rw [hw_a, hw_ap, hpair]

/-- For every divisor $b \mid P$ with $b \ge 2$ ($P$ squarefree), the upper beta-sieve divisor sum
satisfies $0 \le \sum_{d \mid b} \lambda_d^+$. -/
theorem sum_divisors_betaSieveWeight_true_nonneg {P b : ℕ} {D β : ℝ} (hP : Squarefree P)
    (hbP : b ∣ P) (hb2 : 2 ≤ b) :
    0 ≤ ∑ d ∈ b.divisors, betaSieveWeight true P D β d := by
  obtain ⟨m, p, rfl, -, hp, hm_sq, hgt, -⟩ :=
    exists_mul_minFac_of_squarefree_ne_one (hP.squarefree_of_dvd hbP) (by omega)
  rw [sum_divisors_mul_prime_betaSieveWeight hm_sq hp hgt hbP]
  exact Finset.sum_nonneg fun _ _ ↦ by norm_num

/-- For every divisor $b \mid P$ with $b \ge 2$ ($P$ squarefree), the lower beta-sieve divisor sum
satisfies $\sum_{d \mid b} \lambda_d^- \le 0$. -/
theorem sum_divisors_betaSieveWeight_false_nonpos {P b : ℕ} {D β : ℝ} (hP : Squarefree P)
    (hbP : b ∣ P) (hb2 : 2 ≤ b) :
    ∑ d ∈ b.divisors, betaSieveWeight false P D β d ≤ 0 := by
  obtain ⟨m, p, rfl, -, hp, hm_sq, hgt, -⟩ :=
    exists_mul_minFac_of_squarefree_ne_one (hP.squarefree_of_dvd hbP) (by omega)
  rw [sum_divisors_mul_prime_betaSieveWeight hm_sq hp hgt hbP]
  exact Finset.sum_nonpos fun _ _ ↦ by norm_num

/-- Pointwise coprimality minorant on $\gcd(n, P)$ for any $n \in \mathbb{N}$ ($P$ squarefree):
$\sum_{d \mid \gcd(n, P)} \lambda_d^- \le \mathbf{1}_{\gcd(n, P) = 1}$. -/
theorem sum_divisors_gcd_betaSieveWeight_false_le {P : ℕ} (hP : Squarefree P) (D β : ℝ)
    (n : ℕ) :
    ∑ d ∈ (Nat.gcd n P).divisors, betaSieveWeight false P D β d ≤
      if Nat.Coprime n P then 1 else 0 := by
  have hgP : Nat.gcd n P ∣ P := Nat.gcd_dvd_right n P
  have hg0 : Nat.gcd n P ≠ 0 := Nat.gcd_ne_zero_right hP.ne_zero
  split_ifs with hcop
  · rw [show Nat.gcd n P = 1 from hcop]; simp
  · exact sum_divisors_betaSieveWeight_false_nonpos hP hgP (by omega)

/-- Pointwise coprimality majorant on $\gcd(n, P)$ for any $n \in \mathbb{N}$ ($P$ squarefree):
$\mathbf{1}_{\gcd(n, P) = 1} \le \sum_{d \mid \gcd(n, P)} \lambda_d^+$. -/
theorem le_sum_divisors_gcd_betaSieveWeight_true {P : ℕ} (hP : Squarefree P) (D β : ℝ)
    (n : ℕ) :
    (if Nat.Coprime n P then (1 : ℝ) else 0) ≤
      ∑ d ∈ (Nat.gcd n P).divisors, betaSieveWeight true P D β d := by
  have hgP : Nat.gcd n P ∣ P := Nat.gcd_dvd_right n P
  have hg0 : Nat.gcd n P ≠ 0 := Nat.gcd_ne_zero_right hP.ne_zero
  split_ifs with hcop
  · rw [show Nat.gcd n P = 1 from hcop]; simp
  · exact sum_divisors_betaSieveWeight_true_nonneg hP hgP (by omega)

/-- Pointwise coprimality minorant over all divisors of $n \ge 1$ ($P$ squarefree):
$\sum_{d \mid n} \lambda_d^- \le \mathbf{1}_{\gcd(n, P) = 1}$. -/
theorem sum_divisors_betaSieveWeight_false_le {P : ℕ} (hP : Squarefree P) (D β : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, betaSieveWeight false P D β d ≤ if Nat.Coprime n P then 1 else 0 := by
  rw [sum_divisors_betaSieveWeight_eq_gcd false hP.ne_zero (by omega) D β]
  exact sum_divisors_gcd_betaSieveWeight_false_le hP D β n

/-- Pointwise coprimality majorant over all divisors of $n \ge 1$ ($P$ squarefree):
$\mathbf{1}_{\gcd(n, P) = 1} \le \sum_{d \mid n} \lambda_d^+$. -/
theorem le_sum_divisors_betaSieveWeight_true {P : ℕ} (hP : Squarefree P) (D β : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    (if Nat.Coprime n P then (1 : ℝ) else 0) ≤
      ∑ d ∈ n.divisors, betaSieveWeight true P D β d := by
  rw [sum_divisors_betaSieveWeight_eq_gcd true hP.ne_zero (by omega) D β]
  exact le_sum_divisors_gcd_betaSieveWeight_true hP D β n

/-- For any squarefree modulus $P$ and arbitrary $D, \beta \in \mathbb{R}$, the upper beta-sieve
weight `Nat.betaSieveWeight true P D β` is an upper combinatorial sieve weight
(`BoundingSieve.IsUpperMoebius`). -/
theorem isUpperMoebius_betaSieveWeight_true {P : ℕ} (hP : Squarefree P) (D β : ℝ) :
    BoundingSieve.IsUpperMoebius (betaSieveWeight true P D β) := by
  refine BoundingSieve.IsUpperMoebius.of_one_le_of_sum_divisors_nonneg (by simp) fun n hn ↦ ?_
  refine le_trans ?_ (le_sum_divisors_betaSieveWeight_true hP D β hn.le)
  split_ifs <;> norm_num

/-! ### Buchstab Boundary Error Identity, Multinomial Bound, and Geometric Recursion -/

/-- Exact Buchstab boundary error identity for the Rosser--Iwaniec beta-sieve on local densities:
for any squarefree $P$ and multiplicative $g$ on divisors of $P$,
$\sum_{d \mid P} \lambda_d^\pm g(d) - \prod_{q \mid P} (1 - g(q))$ equals
$(\pm 1) \sum_{p \mid P} g(p) (\prod_{q \mid P,\, q < p} (1 - g(q)))
\sum_{a \mid P_{> p},\, (a, p) \in \mathcal{S}^\pm(D, \beta)} g(a)$. -/
theorem sum_divisors_betaSieveWeight_mul_sub_prod {upper : Bool} {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g) :
    (∑ d ∈ P.divisors, betaSieveWeight upper P D β d * g d) -
      (∏ q ∈ P.primeFactors, (1 - g q)) =
      (if upper then (1 : ℝ) else -1) *
        ∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
            IsBetaSieveStoppedPair upper D β a p, g a := by
  have hlhs_eq : (∑ d ∈ P.divisors, betaSieveWeight upper P D β d * g d) =
      ∑ d ∈ P.divisors, (if IsBetaSieveDivisor upper D β d then (μ d : ℝ) else 0) * g d :=
    Finset.sum_congr rfl fun d hd ↦ by
      simp only [betaSieveWeight_def, Nat.dvd_of_mem_divisors hd, true_and]
  rw [hlhs_eq]
  suffices ∀ (n : ℕ) (Q : ℕ), Q.primeFactors.card = n → Squarefree Q →
      IsMultiplicativeOnDivisors Q g →
      (∑ d ∈ Q.divisors, (if IsBetaSieveDivisor upper D β d then (μ d : ℝ) else 0) * g d) -
        (∏ q ∈ Q.primeFactors, (1 - g q)) =
        (if upper then (1 : ℝ) else -1) *
          ∑ p ∈ Q.primeFactors, g p * (∏ q ∈ Q.primeFactors with q < p, (1 - g q)) *
            ∑ a ∈ (∏ q ∈ Q.primeFactors with p < q, q).divisors with
              IsBetaSieveStoppedPair upper D β a p, g a from
    this P.primeFactors.card P rfl hP hg
  intro n
  induction n with
  | zero =>
    intro Q h0 hQ hgQ
    have hQ1 : Q = 1 := by
      rw [← Nat.prod_primeFactors_of_squarefree hQ, Finset.card_eq_zero.mp h0, Finset.prod_empty]
    subst hQ1; simp [hgQ.1]
  | succ n ih =>
    intro Q hcard hQ hgQ
    have hQne1 : Q ≠ 1 := by rintro rfl; simp at hcard
    obtain ⟨m, p₀, rfl, -, hp₀, hm_sq, hgt, hcard_eq⟩ :=
      exists_mul_minFac_of_squarefree_ne_one hQ hQne1
    have hcard_m : m.primeFactors.card = n := by omega
    have hgm : IsMultiplicativeOnDivisors m g := hgQ.mono_dvd (dvd_mul_right m p₀)
    have hp₀_not_mem : p₀ ∉ m.primeFactors := fun hm ↦ lt_irrefl p₀ (hgt p₀ hm)
    have hndvd : ¬ p₀ ∣ m := fun hd ↦
      hp₀_not_mem (Nat.mem_primeFactors.mpr ⟨hp₀, hd, hm_sq.ne_zero⟩)
    have hcop : Nat.Coprime m p₀ := (hp₀.coprime_iff_not_dvd.mpr hndvd).symm
    have hpf_mp : (m * p₀).primeFactors = insert p₀ m.primeFactors := by
      rw [hcop.primeFactors_mul, hp₀.primeFactors, Finset.union_comm, Finset.singleton_union]
    have hpair_step : ∀ a ∈ m.divisors,
        (if IsBetaSieveDivisor upper D β a then (μ a : ℝ) else 0) * g a +
          (if IsBetaSieveDivisor upper D β (a * p₀) then (μ (a * p₀) : ℝ) else 0) * g (a * p₀) =
        (1 - g p₀) * ((if IsBetaSieveDivisor upper D β a then (μ a : ℝ) else 0) * g a) +
          (if IsBetaSieveStoppedPair upper D β a p₀ then
            (if upper then (1 : ℝ) else -1) * g p₀ * g a else 0) := fun a ha_mem ↦ by
      have ham := Nat.dvd_of_mem_divisors ha_mem
      exact betaSieve_pair_mul_add_eq (hm_sq.squarefree_of_dvd ham) hp₀
        (fun q hq ↦ hgt q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          (Nat.dvd_of_mem_primeFactors hq).trans ham, hm_sq.ne_zero⟩))
        (hgQ.2 (ham.trans (dvd_mul_right m p₀)) (dvd_mul_left p₀ m) (hcop.coprime_dvd_left ham))
    have hlhs_split :
        (∑ d ∈ (m * p₀).divisors,
          (if IsBetaSieveDivisor upper D β d then (μ d : ℝ) else 0) * g d) -
          (∏ q ∈ (m * p₀).primeFactors, (1 - g q)) =
        (1 - g p₀) * ((∑ a ∈ m.divisors,
          (if IsBetaSieveDivisor upper D β a then (μ a : ℝ) else 0) * g a) -
            ∏ q ∈ m.primeFactors, (1 - g q)) +
          (if upper then (1 : ℝ) else -1) * (g p₀ *
            ∑ a ∈ m.divisors with IsBetaSieveStoppedPair upper D β a p₀, g a) := by
      rw [sum_divisors_mul_prime_eq hm_sq.ne_zero hp₀ hndvd,
        Finset.sum_congr rfl hpair_step, Finset.sum_add_distrib, ← Finset.mul_sum,
        hpf_mp, Finset.prod_insert hp₀_not_mem, Finset.sum_filter]
      have hpull : (∑ a ∈ m.divisors, if IsBetaSieveStoppedPair upper D β a p₀ then
          (if upper then (1 : ℝ) else -1) * g p₀ * g a else 0) =
          (if upper then (1 : ℝ) else -1) * (g p₀ *
            ∑ a ∈ m.divisors, if IsBetaSieveStoppedPair upper D β a p₀ then g a else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [hpull]; ring
    rw [hlhs_split, ih m hcard_m hm_sq hgm, hpf_mp, Finset.sum_insert hp₀_not_mem]
    have hflt_lt_p₀ : (insert p₀ m.primeFactors).filter (· < p₀) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false]
      rintro ⟨rfl | hqm, hlt⟩
      · exact lt_irrefl q hlt
      · exact lt_asymm hlt (hgt q hqm)
    have hflt_gt_p₀ : (insert p₀ m.primeFactors).filter (p₀ < ·) = m.primeFactors := by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hq, hlt⟩ ↦ hq.resolve_left (ne_of_gt hlt), fun hq ↦ ⟨Or.inr hq, hgt q hq⟩⟩
    have hm_prod : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hm_sq
    have hrest : ∀ p ∈ m.primeFactors,
        (1 - g p₀) * (g p * (∏ q ∈ m.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (∏ q ∈ m.primeFactors with p < q, q).divisors with
            IsBetaSieveStoppedPair upper D β a p, g a) =
        g p * (∏ q ∈ insert p₀ m.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (∏ q ∈ insert p₀ m.primeFactors with p < q, q).divisors with
            IsBetaSieveStoppedPair upper D β a p, g a := fun p hp ↦ by
      have hp₀p : p₀ < p := hgt p hp
      have hlt_ins : (insert p₀ m.primeFactors).filter (· < p) =
          insert p₀ (m.primeFactors.filter (· < p)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hq, hlt⟩ ↦ hq.elim Or.inl (fun h ↦ Or.inr ⟨h, hlt⟩),
          fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ hp₀p⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
      have hgt_ins : (insert p₀ m.primeFactors).filter (p < ·) =
          m.primeFactors.filter (p < ·) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hq, hlt⟩ ↦ ⟨hq.resolve_left (by omega), hlt⟩,
          fun ⟨hq, hlt⟩ ↦ ⟨Or.inr hq, hlt⟩⟩
      have hp₀_nmem : p₀ ∉ m.primeFactors.filter (· < p) :=
        fun h ↦ hp₀_not_mem (Finset.mem_filter.mp h).1
      rw [hlt_ins, Finset.prod_insert hp₀_nmem, hgt_ins]; ring
    rw [hflt_lt_p₀, Finset.prod_empty, mul_one, hflt_gt_p₀, hm_prod]
    have hmul_sum : (1 - g p₀) * ((if upper then (1 : ℝ) else -1) *
        ∑ p ∈ m.primeFactors, g p * (∏ q ∈ m.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (∏ q ∈ m.primeFactors with p < q, q).divisors with
            IsBetaSieveStoppedPair upper D β a p, g a) =
        (if upper then (1 : ℝ) else -1) *
          ∑ p ∈ m.primeFactors, g p * (∏ q ∈ insert p₀ m.primeFactors with q < p, (1 - g q)) *
            ∑ a ∈ (∏ q ∈ insert p₀ m.primeFactors with p < q, q).divisors with
              IsBetaSieveStoppedPair upper D β a p, g a := by
      rw [← mul_assoc, mul_comm (1 - g p₀), mul_assoc, Finset.mul_sum,
        Finset.sum_congr rfl hrest]
    rw [hmul_sum]; ring

/-- Dual-density Buchstab boundary error identity for the Rosser--Iwaniec beta-sieve when
$g(p) \ne 1$ for all $p \in P.\mathrm{primeFactors}$. -/
theorem prod_mul_sum_divisors_betaSieveWeight_sub_one {upper : Bool} {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g)
    (hg1 : ∀ p ∈ P.primeFactors, g p ≠ 1) :
    (∏ q ∈ P.primeFactors, (1 - g q)) *
      ((∑ b ∈ P.divisors,
        (∑ d ∈ b.divisors, betaSieveWeight upper P D β d) * sieveDualDensity g b) - 1) =
      (if upper then (1 : ℝ) else -1) *
        ∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
            IsBetaSieveStoppedPair upper D β a p, g a := by
  rw [mul_sub, mul_one,
    ← sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP (betaSieveWeight upper P D β) hg hg1,
    sum_divisors_betaSieveWeight_mul_sub_prod hP D β hg]

/-- Multinomial upper bound for squarefree divisors with $m$ prime factors:
$\sum_{a \mid Q,\, \omega(a) = m} g(a) \le (\sum_{q \mid Q} g(q))^m / m!$. -/
theorem sum_divisors_card_primeFactors_le_pow_div_factorial {Q : ℕ} (hQ : Squarefree Q)
    {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors Q g) (hg_nn : ∀ q ∈ Q.primeFactors, 0 ≤ g q)
    (m : ℕ) :
    (∑ a ∈ Q.divisors with a.primeFactors.card = m, g a) ≤
      (∑ q ∈ Q.primeFactors, g q) ^ m / (m.factorial : ℝ) := by
  have hbinom_step : ∀ (x y : ℝ) (k : ℕ), 0 ≤ x → 0 ≤ y →
      x ^ (k + 1) + (k + 1 : ℝ) * y * x ^ k ≤ (x + y) ^ (k + 1) := by
    intro x y k hx hy
    induction k with
    | zero => simp
    | succ k ih =>
      have hsq : 0 ≤ ((k : ℝ) + 1) * y ^ 2 * x ^ k := by positivity
      have hmul := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
      push_cast at ih hmul ⊢
      calc x ^ (k + 1 + 1) + ((k : ℝ) + 1 + 1) * y * x ^ (k + 1)
          = (x ^ (k + 1) + ((k : ℝ) + 1) * y * x ^ k) * (x + y) -
              ((k : ℝ) + 1) * y ^ 2 * x ^ k := by ring
        _ ≤ (x + y) ^ (k + 1) * (x + y) - 0 := sub_le_sub hmul hsq
        _ = (x + y) ^ (k + 1 + 1) := by ring
  have hpowset : ∀ (S : Finset ℕ), (∀ q ∈ S, 0 ≤ g q) → ∀ k : ℕ,
      (∑ A ∈ S.powersetCard k, ∏ q ∈ A, g q) ≤ (∑ q ∈ S, g q) ^ k / (k.factorial : ℝ) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro _ k; cases k
      · simp
      · rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp
    | cons q s hqs ih =>
      intro hnn k
      have hq_nn := hnn q (Finset.mem_cons_self q s)
      have hs_nn : ∀ r ∈ s, 0 ≤ g r := fun r hr ↦ hnn r (Finset.mem_cons_of_mem hr)
      cases k with
      | zero => simp
      | succ k =>
        rw [Finset.cons_eq_insert, Finset.powersetCard_succ_insert hqs]
        have hdisj : Disjoint (s.powersetCard (k + 1))
            ((s.powersetCard k).image (insert q)) := by
          refine Finset.disjoint_left.mpr fun A hA1 hA2 ↦ ?_
          rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
          exact hqs ((Finset.mem_powersetCard.mp hA1).1 (Finset.mem_insert_self q B))
        have hinj : Set.InjOn (insert q) (s.powersetCard k : Set (Finset ℕ)) :=
          fun B₁ hB₁ B₂ hB₂ heq ↦ by
            have h1 : q ∉ B₁ := fun h ↦ hqs ((Finset.mem_powersetCard.mp hB₁).1 h)
            have h2 : q ∉ B₂ := fun h ↦ hqs ((Finset.mem_powersetCard.mp hB₂).1 h)
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
              congrArg (fun T : Finset ℕ ↦ T.erase q) heq
        rw [Finset.sum_union hdisj, Finset.sum_image hinj]
        have hprod_ins : ∀ B ∈ s.powersetCard k,
            (∏ r ∈ insert q B, g r) = g q * ∏ r ∈ B, g r := fun B hB ↦
          Finset.prod_insert fun h ↦ hqs ((Finset.mem_powersetCard.mp hB).1 h)
        rw [Finset.sum_congr rfl hprod_ins, ← Finset.mul_sum, Finset.sum_insert hqs]
        have ih1 := ih hs_nn (k + 1)
        have ih0 := mul_le_mul_of_nonneg_left (ih hs_nn k) hq_nn
        have hcomb : (∑ r ∈ s, g r) ^ (k + 1) / ((k + 1).factorial : ℝ) +
            g q * ((∑ r ∈ s, g r) ^ k / (k.factorial : ℝ)) ≤
            (g q + ∑ r ∈ s, g r) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
          have heq : (∑ r ∈ s, g r) ^ (k + 1) / (((k : ℝ) + 1) * (k.factorial : ℝ)) +
              g q * ((∑ r ∈ s, g r) ^ k / (k.factorial : ℝ)) =
              ((∑ r ∈ s, g r) ^ (k + 1) + ((k : ℝ) + 1) * g q * (∑ r ∈ s, g r) ^ k) /
                (((k : ℝ) + 1) * (k.factorial : ℝ)) := by field_simp
          rw [heq, add_comm (g q)]
          exact div_le_div_of_nonneg_right
            (hbinom_step _ _ k (Finset.sum_nonneg hs_nn) hq_nn) (by positivity)
        exact le_trans (by linarith) hcomb
  have hbij : (∑ a ∈ Q.divisors with a.primeFactors.card = m, g a) =
      ∑ A ∈ Q.primeFactors.powersetCard m, ∏ q ∈ A, g q := by
    refine Finset.sum_bij (fun a _ ↦ a.primeFactors) ?_ ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haQ, hcard⟩
      refine Finset.mem_powersetCard.mpr ⟨fun q hq ↦ ?_, hcard⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        (Nat.dvd_of_mem_primeFactors hq).trans (Nat.dvd_of_mem_divisors haQ), hQ.ne_zero⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have hsq1 := hQ.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha₁).1)
      have hsq2 := hQ.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha₂).1)
      rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2,
        heq]
    · intro A hA
      rcases Finset.mem_powersetCard.mp hA with ⟨hAQ, hcard⟩
      have hAdvd : (∏ q ∈ A, q) ∣ Q := by
        conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hQ]
        exact Finset.prod_dvd_prod_of_subset A Q.primeFactors id hAQ
      have hApf : (∏ q ∈ A, q).primeFactors = A :=
        Nat.primeFactors_prod fun q hq ↦ Nat.prime_of_mem_primeFactors (hAQ hq)
      exact ⟨∏ q ∈ A, q, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hAdvd, hQ.ne_zero⟩, by rw [hApf, hcard]⟩, hApf⟩
    · intro a ha
      exact hg.eq_prod_primeFactors hQ (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1)
  rw [hbij]
  exact hpowset Q.primeFactors hg_nn m

/-- Two-step geometric multiplicative bound on $a$ for any beta-sieve divisor $a$ whose number of
prime factors $m$ has active parity and satisfies $2 j \le m$: for $D > 0$, $z > 0$, and
$\beta > 1$, $a \le D^{1 - \gamma^j} z^{\gamma^j (m - 2 j)}$ where
$\gamma = (\beta - 1) / (\beta + 1)$. -/
theorem le_rpow_mul_rpow_of_isBetaSieveDivisor_active_parity {upper : Bool} {D β z : ℝ}
    (hD : 0 < D) (hz : 0 < z) (hβ : 1 < β) :
    ∀ (j : ℕ) {a : ℕ}, IsBetaSieveDivisor upper D β a →
      (if upper then Even a.primeFactors.card else Odd a.primeFactors.card) →
      2 * j ≤ a.primeFactors.card →
      (∀ q ∈ a.primeFactors, (q : ℝ) < z) →
      (a : ℝ) ≤ D ^ (1 - ((β - 1) / (β + 1)) ^ j) *
        z ^ (((β - 1) / (β + 1)) ^ j * ((a.primeFactors.card - 2 * j : ℕ) : ℝ)) := by
  intro j
  induction j with
  | zero =>
    intro a ha _ _ hqz
    simp only [pow_zero, sub_self, Real.rpow_zero, one_mul, mul_zero, tsub_zero,
      Real.rpow_natCast]
    have ha_prod : (a : ℝ) = ∏ q ∈ a.primeFactors, (q : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha.1]
    rw [ha_prod, ← Finset.prod_const]
    gcongr with q hq
    exact (hqz q hq).le
  | succ j ih =>
    intro a ha hpar h2j hqz
    have hm2 : 2 ≤ a.primeFactors.card := by omega
    have ha1 : a ≠ 1 := by rintro rfl; simp at hm2
    obtain ⟨a₁, q₁, rfl, -, hq₁, ha₁_sq, hgt₁, hcard₁⟩ :=
      exists_mul_minFac_of_squarefree_ne_one ha.1 ha1
    obtain ⟨ha₁_div, -⟩ := (isBetaSieveDivisor_mul_prime_iff ha₁_sq hq₁ hgt₁).mp ha
    have ha₁_1 : a₁ ≠ 1 := by
      rintro rfl; rw [Nat.primeFactors_one, Finset.card_empty] at hcard₁; omega
    obtain ⟨a₂, q₂, rfl, -, hq₂, ha₂_sq, hgt₂, hcard₂⟩ :=
      exists_mul_minFac_of_squarefree_ne_one ha₁_sq ha₁_1
    obtain ⟨ha₂_div, hq₂_cond⟩ := (isBetaSieveDivisor_mul_prime_iff ha₂_sq hq₂ hgt₂).mp ha₁_div
    have hpar₂ : (if upper then Even a₂.primeFactors.card else Odd a₂.primeFactors.card) := by
      rw [hcard₁, hcard₂] at hpar
      cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpar ⊢ <;>
        rcases hpar with ⟨k, hk⟩ <;> exact ⟨k - 1, by omega⟩
    have h2j' : 2 * j ≤ a₂.primeFactors.card := by omega
    have hqz₂ : ∀ r ∈ a₂.primeFactors, (r : ℝ) < z := fun r hr ↦
      hqz r (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
        ((Nat.dvd_of_mem_primeFactors hr).trans (dvd_mul_right a₂ q₂)).trans
          (dvd_mul_right (a₂ * q₂) q₁), ha.1.ne_zero⟩)
    have ih₂ := ih ha₂_div hpar₂ h2j' hqz₂
    have hbound₂ : (a₂ : ℝ) * (q₂ : ℝ) ^ (β + 1) < D := hq₂_cond hpar₂
    have ha₂_pos : (0 : ℝ) < (a₂ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha₂_sq.ne_zero
    have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂.pos
    have hq₁₂ : (q₁ : ℝ) < (q₂ : ℝ) := by
      exact_mod_cast hgt₁ q₂ (Nat.mem_primeFactors.mpr ⟨hq₂, dvd_mul_left q₂ a₂, ha₁_sq.ne_zero⟩)
    have hsub_eq : ((a₂ * q₂ * q₁).primeFactors.card - 2 * (j + 1) : ℕ) =
        a₂.primeFactors.card - 2 * j := by omega
    rw [hsub_eq]
    set θ := (β - 1) / (β + 1)
    have hθ_nn : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have h1_sub_θ : 1 - θ = 2 / (β + 1) := by simp only [θ]; field_simp; ring
    have h1_nn : 0 ≤ 1 - θ := by rw [h1_sub_θ]; positivity
    have ha_le : ((a₂ * q₂ * q₁ : ℕ) : ℝ) ≤ (a₂ : ℝ) * (q₂ : ℝ) ^ (2 : ℝ) := by
      have h2eq : (q₂ : ℝ) ^ (2 : ℝ) = (q₂ : ℝ) * (q₂ : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      push_cast; rw [h2eq]
      linarith [mul_le_mul_of_nonneg_left hq₁₂.le (mul_pos ha₂_pos hq₂_pos).le]
    have hcomb_id : (a₂ : ℝ) * (q₂ : ℝ) ^ (2 : ℝ) =
        ((a₂ : ℝ) * (q₂ : ℝ) ^ (β + 1)) ^ (1 - θ) * (a₂ : ℝ) ^ θ := by
      rw [Real.mul_rpow ha₂_pos.le (Real.rpow_nonneg hq₂_pos.le _), ← Real.rpow_mul hq₂_pos.le,
        show (β + 1) * (1 - θ) = 2 by rw [h1_sub_θ]; field_simp,
        show (a₂ : ℝ) ^ (1 - θ) * (q₂ : ℝ) ^ (2 : ℝ) * (a₂ : ℝ) ^ θ =
          ((a₂ : ℝ) ^ (1 - θ) * (a₂ : ℝ) ^ θ) * (q₂ : ℝ) ^ (2 : ℝ) by ring,
        ← Real.rpow_add ha₂_pos, sub_add_cancel, Real.rpow_one]
    have hf1 : ((a₂ : ℝ) * (q₂ : ℝ) ^ (β + 1)) ^ (1 - θ) ≤ D ^ (1 - θ) :=
      Real.rpow_le_rpow (mul_pos ha₂_pos (Real.rpow_pos_of_pos hq₂_pos _)).le hbound₂.le h1_nn
    set m₂ := ((a₂.primeFactors.card - 2 * j : ℕ) : ℝ)
    have hf2 : (a₂ : ℝ) ^ θ ≤ D ^ ((1 - θ ^ j) * θ) * z ^ (θ ^ (j + 1) * m₂) := by
      calc (a₂ : ℝ) ^ θ ≤ (D ^ (1 - θ ^ j) * z ^ (θ ^ j * m₂)) ^ θ :=
            Real.rpow_le_rpow ha₂_pos.le ih₂ hθ_nn
        _ = (D ^ (1 - θ ^ j)) ^ θ * (z ^ (θ ^ j * m₂)) ^ θ :=
            Real.mul_rpow (Real.rpow_nonneg hD.le _) (Real.rpow_nonneg hz.le _)
        _ = D ^ ((1 - θ ^ j) * θ) * z ^ (θ ^ (j + 1) * m₂) := by
            rw [← Real.rpow_mul hD.le, ← Real.rpow_mul hz.le,
              show θ ^ j * m₂ * θ = θ ^ (j + 1) * m₂ by ring]
    calc ((a₂ * q₂ * q₁ : ℕ) : ℝ)
        ≤ ((a₂ : ℝ) * (q₂ : ℝ) ^ (β + 1)) ^ (1 - θ) * (a₂ : ℝ) ^ θ := hcomb_id ▸ ha_le
      _ ≤ D ^ (1 - θ) * (D ^ ((1 - θ ^ j) * θ) * z ^ (θ ^ (j + 1) * m₂)) :=
          mul_le_mul hf1 hf2 (Real.rpow_nonneg ha₂_pos.le _) (Real.rpow_nonneg hD.le _)
      _ = (D ^ (1 - θ) * D ^ ((1 - θ ^ j) * θ)) * z ^ (θ ^ (j + 1) * m₂) := by ring
      _ = D ^ (1 - θ ^ (j + 1)) * z ^ (θ ^ (j + 1) * m₂) := by
          rw [← Real.rpow_add hD, show 1 - θ + (1 - θ ^ j) * θ = 1 - θ ^ (j + 1) by ring]

/-- Two-step geometric upper bound on $\log a$ for any beta-sieve divisor $a$ whose number of prime
factors $m$ has active parity and satisfies $2 j \le m$, under $D > 0$, $z > 0$, and $\beta > 1$. -/
theorem log_le_of_isBetaSieveDivisor_active_parity {upper : Bool} {D β z : ℝ}
    (hD : 0 < D) (hz : 0 < z) (hβ : 1 < β) :
    ∀ (j : ℕ) {a : ℕ}, IsBetaSieveDivisor upper D β a →
      (if upper then Even a.primeFactors.card else Odd a.primeFactors.card) →
      2 * j ≤ a.primeFactors.card →
      (∀ q ∈ a.primeFactors, (q : ℝ) < z) →
      Real.log (a : ℝ) ≤ (1 - ((β - 1) / (β + 1)) ^ j) * Real.log D +
        ((β - 1) / (β + 1)) ^ j * ((a.primeFactors.card - 2 * j : ℕ) : ℝ) * Real.log z := by
  intro j a ha hpar h2j hqz
  have hmult := le_rpow_mul_rpow_of_isBetaSieveDivisor_active_parity hD hz hβ j ha hpar h2j hqz
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha.1.ne_zero
  have hlog := Real.log_le_log ha_pos hmult
  rwa [Real.log_mul (Real.rpow_pos_of_pos hD _).ne' (Real.rpow_pos_of_pos hz _).ne',
    Real.log_rpow hD, Real.log_rpow hz] at hlog

end Nat

namespace Finset

/-- Exact finite Euler-product telescoping identity over any commutative ring $R$: for any finite
set $S \subseteq \mathbb{N}$ and $f : \mathbb{N} \to R$,
$\sum_{p \in S} f(p) \prod_{q \in S,\, q < p} (1 - f(q)) = 1 - \prod_{q \in S} (1 - f(q))$. -/
theorem sum_mul_prod_lt_eq_one_sub_prod {R : Type*} [CommRing R] (S : Finset ℕ) (f : ℕ → R) :
    (∑ p ∈ S, f p * ∏ q ∈ S with q < p, (1 - f q)) = 1 - ∏ q ∈ S, (1 - f q) := by
  suffices ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n →
      (∑ p ∈ S, f p * ∏ q ∈ S with q < p, (1 - f q)) = 1 - ∏ q ∈ S, (1 - f q) from
    this S.card S rfl
  intro n
  induction n with
  | zero => intro S h0; rw [Finset.card_eq_zero.mp h0]; simp
  | succ n ih =>
    intro S hcard
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let p₀ := S.max' hne
    have hp₀ : p₀ ∈ S := Finset.max'_mem S hne
    let S' := S.erase p₀
    have hcard' : S'.card = n := by rw [Finset.card_erase_of_mem hp₀, hcard]; omega
    rw [← Finset.sum_erase_add _ _ hp₀, ← Finset.mul_prod_erase _ _ hp₀]
    have hflt_p₀ : S.filter (· < p₀) = S' := by
      ext q; simp only [Finset.mem_filter, Finset.mem_erase, S']
      exact ⟨fun ⟨hq, hlt⟩ ↦ ⟨ne_of_lt hlt, hq⟩,
        fun ⟨hne', hq⟩ ↦ ⟨hq, lt_of_le_of_ne (Finset.le_max' S q hq) hne'⟩⟩
    have hcongr : ∀ p ∈ S', S.filter (· < p) = S'.filter (· < p) := fun p hp' ↦ by
      have hpp₀ : p < p₀ := lt_of_le_of_ne (Finset.le_max' S p (Finset.mem_erase.mp hp').2)
        (Finset.mem_erase.mp hp').1
      ext q; simp only [Finset.mem_filter, Finset.mem_erase, S']
      exact ⟨fun ⟨hq, hqp⟩ ↦ ⟨⟨ne_of_lt (hqp.trans hpp₀), hq⟩, hqp⟩,
        fun ⟨⟨_, hq⟩, hqp⟩ ↦ ⟨hq, hqp⟩⟩
    have hsum' : (∑ p ∈ S', f p * ∏ q ∈ S with q < p, (1 - f q)) =
        ∑ p ∈ S', f p * ∏ q ∈ S' with q < p, (1 - f q) :=
      Finset.sum_congr rfl fun p hp' ↦ by rw [hcongr p hp']
    rw [hsum', ih S' hcard', hflt_p₀]; ring

end Finset
