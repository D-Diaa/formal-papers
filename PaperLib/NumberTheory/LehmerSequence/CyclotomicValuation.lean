module

public import PaperLib.NumberTheory.LehmerSequence.Cyclotomic
public import PaperLib.NumberTheory.LehmerSequence.RankOfAppearance

/-!
# Cyclotomic Lehmer Numbers: Coprimality and Exact $p$-adic and Dyadic Valuation Profiles

This module completes the arithmetic divisibility and valuation theory of the integer cyclotomic
Lehmer numbers $\phi_k$ associated to a Lehmer pair $(\zeta, \eta, c_1, c_2)$, building on
`PaperLib.NumberTheory.LehmerSequence.Cyclotomic` and
`PaperLib.NumberTheory.LehmerSequence.RankOfAppearance`:

1. **Coprimality with $c_2$**: for every $n \in \mathbb{N}$, $\gcd(|\phi_n|, |c_2|) = 1$, so
   $\nu_p(\phi_n) = 0$ for every prime $p$ dividing $c_2$.
2. **Intrinsic concentration at $\varrho(p)$**: any prime $p$ dividing $\phi_k$ satisfies
   $\gcd(p, |c_2|) = 1$ and $\varrho(p) \mid k$, so $\nu_p(\phi_k) = 0$ whenever
   $\varrho(p) \nmid k$, and $\nu_p(\phi_{\varrho(p)}) = \kappa(p)$ whenever $\gcd(p, |c_2|) = 1$.
3. **Odd-prime valuation profile**: for any odd prime $p$ coprime to $|c_2|$ and every $t \ge 1$,
   $\nu_p(\phi_{\varrho(p) t})$ equals $\kappa(p)$ when $t = 1$, $1$ when $t = p^e$ ($e \ge 1$),
   and $0$ otherwise.
4. **Dyadic rank classification and $2$-adic valuation profiles**: when $\gcd(2, |c_2|) = 1$,
   either $2 \mid c_1$, $\varrho(2) = 4$, and $\varrho(4) \in \{4, 8\}$, or $2 \nmid c_1$,
   $\varrho(2) = 3$, and $\varrho(4) \in \{3, 6\}$; in particular $\varrho(4) \in
   \{\varrho(2), 2 \varrho(2)\}$, with explicit $2$-adic valuation formulas for
   $\nu_2(\phi_{\varrho(2) t})$ in both regimes.

## Main declarations

* `IsLehmerPair.coprime_lehmerCyclotomicInt_c2`,
  `IsLehmerPair.padicValInt_lehmerCyclotomicInt_eq_zero_of_dvd_c2`: coprimality
  $\gcd(|\phi_n|, |c_2|) = 1$ and vanishing $\nu_p(\phi_n) = 0$ for primes $p \mid c_2$.
* `IsLehmerPair.coprime_and_lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt`,
  `IsLehmerPair.lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt`,
  `IsLehmerPair.padicValInt_lehmerCyclotomicInt_eq_zero_of_not_lehmerRank_dvd`,
  `IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank`: rank divisibility for prime divisors
  of $\phi_k$ and intrinsic concentration $\nu_p(\phi_{\varrho(p)}) = \kappa(p)$.
* `IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank_mul`: exact $p$-adic valuation profile
  of $\phi_{\varrho(p) t}$ at odd primes $p$ coprime to $|c_2|$.
* `IsLehmerPair.lehmerRank_two_and_four_of_two_dvd_c1`,
  `IsLehmerPair.lehmerRank_two_and_four_of_not_two_dvd_c1`,
  `IsLehmerPair.lehmerRank_two_and_four_cases`,
  `IsLehmerPair.lehmerRank_two_eq_three_or_four`,
  `IsLehmerPair.lehmerRank_four_eq_or_eq_two_mul`,
  `IsLehmerPair.lehmerRank_two_le_four`,
  `IsLehmerPair.lehmerRank_four_le_eight`,
  `IsLehmerPair.two_le_padicValInt_two_lehmerSeqInt_lehmerRank_four`: classification and bounds for
  the dyadic ranks $\varrho(2)$ and $\varrho(4)$ when $\gcd(2, |c_2|) = 1$.
* `IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq`,
  `IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq_two_mul`: exact
  $2$-adic valuation profiles of $\phi_{\varrho(2) t}$ in the regimes $\varrho(4) = \varrho(2)$ and
  $\varrho(4) = 2 \varrho(2)$.
-/

@[expose] public section

section LehmerCyclotomicCoprimalityAndConcentration

open Finset

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and every $n \in \mathbb{N}$, the integer
cyclotomic Lehmer number $\phi_n$ is coprime in absolute value to $c_2$:
$\gcd(|\phi_n|, |c_2|) = 1$. -/
theorem coprime_lehmerCyclotomicInt_c2 [IsLehmerPair ζ η c₁ c₂] (n : ℕ) :
    Nat.Coprime (lehmerCyclotomicInt c₁ c₂ n).natAbs c₂.natAbs := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [lehmerCyclotomicInt_zero, Int.natAbs_one]
    exact Nat.coprime_one_left _
  · exact (coprime_lehmerSeqInt_c2 ζ η hn).coprime_dvd_left
      (Int.natAbs_dvd_natAbs.mpr (lehmerCyclotomicInt_dvd_lehmerSeqInt ζ η hn))

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$, every prime $p$ dividing $c_2$, and every
$n \in \mathbb{N}$, the $p$-adic valuation $\nu_p(\phi_n)$ vanishes. -/
theorem padicValInt_lehmerCyclotomicInt_eq_zero_of_dvd_c2 [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) (hpc2 : (p : ℤ) ∣ c₂) (n : ℕ) :
    padicValInt p (lehmerCyclotomicInt c₁ c₂ n) = 0 := by
  refine padicValInt.eq_zero_of_not_dvd fun hdvd ↦ ?_
  have hp_phi : p ∣ (lehmerCyclotomicInt c₁ c₂ n).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)
  have hp_c2 : p ∣ c₂.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpc2)
  have hcop : Nat.Coprime (lehmerCyclotomicInt c₁ c₂ n).natAbs c₂.natAbs :=
    coprime_lehmerCyclotomicInt_c2 ζ η n
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_phi hp_c2)

variable (ζ η) in
/-- If a prime $p$ divides $\phi_k$ for a Lehmer pair $(\zeta, \eta, c_1, c_2)$, then
$\gcd(p, |c_2|) = 1$ and the rank of appearance $\varrho(p)$ divides $k$. -/
theorem coprime_and_lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt [IsLehmerPair ζ η c₁ c₂]
    {p k : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ k) :
    Nat.Coprime p c₂.natAbs ∧ lehmerRank c₁ c₂ p ∣ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [lehmerCyclotomicInt_zero] at hdvd
    exact absurd (Int.natCast_dvd_natCast.mp hdvd) hp.not_dvd_one
  · exact (dvd_lehmerSeqInt_iff ζ η hp.one_lt.le hk).mp
      (dvd_trans hdvd (lehmerCyclotomicInt_dvd_lehmerSeqInt ζ η hk))

variable (ζ η) in
/-- If a prime $p$ divides $\phi_k$ for a Lehmer pair $(\zeta, \eta, c_1, c_2)$, then
$\varrho(p) \mid k$. -/
theorem lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt [IsLehmerPair ζ η c₁ c₂]
    {p k : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ k) :
    lehmerRank c₁ c₂ p ∣ k :=
  (coprime_and_lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt ζ η hp hdvd).2

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$, prime $p$, and index $k \in \mathbb{N}$ not
divisible by $\varrho(p)$, the $p$-adic valuation $\nu_p(\phi_k)$ vanishes. -/
theorem padicValInt_lehmerCyclotomicInt_eq_zero_of_not_lehmerRank_dvd [IsLehmerPair ζ η c₁ c₂]
    {p k : ℕ} (hp : p.Prime) (hndvd : ¬ lehmerRank c₁ c₂ p ∣ k) :
    padicValInt p (lehmerCyclotomicInt c₁ c₂ k) = 0 :=
  padicValInt.eq_zero_of_not_dvd fun hdvd ↦
    hndvd (lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt ζ η hp hdvd)

variable (ζ η) in
/-- Intrinsic concentration of the entry valuation at $\varrho(p)$: for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and any prime $p$ with $\gcd(p, |c_2|) = 1$,
$\nu_p(\phi_{\varrho(p)}) = \kappa(p)$. -/
theorem padicValInt_lehmerCyclotomicInt_lehmerRank [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) (hpc2 : Nat.Coprime p c₂.natAbs) :
    padicValInt p (lehmerCyclotomicInt c₁ c₂ (lehmerRank c₁ c₂ p)) =
      lehmerEntryVal c₁ c₂ p := by
  have hr_pos : 1 ≤ lehmerRank c₁ c₂ p := lehmerRank_pos c₁ hp.one_lt.le hpc2
  rw [lehmerEntryVal_def, ← sum_divisors_padicValInt_lehmerCyclotomicInt ζ η hp hr_pos]
  symm
  refine Finset.sum_eq_single (lehmerRank c₁ c₂ p) (fun d hd hne ↦ ?_)
    (fun hmem ↦ absurd (Nat.mem_divisors_self _ (by omega)) hmem)
  refine padicValInt_lehmerCyclotomicInt_eq_zero_of_not_lehmerRank_dvd ζ η hp fun hrd ↦ hne ?_
  exact Nat.dvd_antisymm (Nat.dvd_of_mem_divisors hd) hrd

end IsLehmerPair

end LehmerCyclotomicCoprimalityAndConcentration

section LehmerCyclotomicOddPrimeValuations

open Finset
open scoped ArithmeticFunction.Moebius

private lemma sum_divisors_moebius_div_eq_ite {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ t.divisors, μ (t / s) = if t = 1 then 1 else 0 := by
  by_cases ht1 : t = 1
  · subst ht1; simp
  · rw [sum_divisors_moebius_div (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h ht1]

private lemma sum_divisors_moebius_mul_multiplicity {p : ℕ} (hp : p.Prime) (t : ℕ) :
    ∑ s ∈ t.divisors, μ (t / s) * (multiplicity p s : ℤ) =
      by classical exact if ∃ e : ℕ, 1 ≤ e ∧ t = p ^ e then 1 else 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let g : ArithmeticFunction ℤ :=
    ⟨fun n ↦ if ∃ e : ℕ, 1 ≤ e ∧ n = p ^ e then 1 else 0, by
      simp only [ite_eq_right_iff]
      rintro ⟨e, _, h0⟩
      exact absurd h0.symm (pow_ne_zero e hp.ne_zero)⟩
  let v : ArithmeticFunction ℤ := ⟨fun n ↦ (multiplicity p n : ℤ), by simp⟩
  have hgv : g * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = v := by
    ext s
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp [v]
    · rw [ArithmeticFunction.coe_mul_zeta_apply]
      dsimp [g, v]
      have hbij : ∑ d ∈ s.divisors, (if ∃ e : ℕ, 1 ≤ e ∧ d = p ^ e then (1 : ℤ) else 0) =
          ∑ _e ∈ Icc 1 (multiplicity p s), (1 : ℤ) := by
        rw [← sum_filter]
        refine Finset.sum_bij (fun d _ ↦ multiplicity p d) ?_ ?_ ?_ ?_
        · intro d hd
          rw [mem_filter, Nat.mem_divisors] at hd
          obtain ⟨⟨hd_dvd, hs_ne⟩, e, he1, rfl⟩ := hd
          rw [mem_Icc, Nat.multiplicity_prime_pow]
          exact ⟨he1, (multiplicity_dvd_iff_le hs_ne).mp hd_dvd⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          obtain ⟨_, e₁, _, rfl⟩ := mem_filter.mp hd₁
          obtain ⟨_, e₂, _, rfl⟩ := mem_filter.mp hd₂
          rw [Nat.multiplicity_prime_pow, Nat.multiplicity_prime_pow] at heq
          rw [heq]
        · intro e he
          rw [mem_Icc] at he
          refine ⟨p ^ e, ?_, Nat.multiplicity_prime_pow e⟩
          rw [mem_filter, Nat.mem_divisors]
          exact ⟨⟨(multiplicity_dvd_iff_le (by omega)).mpr he.2, by omega⟩, e, he.1, rfl⟩
        · intro d _; rfl
      rw [hbij, sum_const, Nat.card_Icc, show multiplicity p s + 1 - 1 = multiplicity p s by omega,
        nsmul_eq_mul, mul_one]
  have hvm : v * ArithmeticFunction.moebius = g := by
    rw [← hgv, mul_assoc, ArithmeticFunction.coe_zeta_mul_moebius, mul_one]
  have happ := congrArg (fun f : ArithmeticFunction ℤ ↦ f t) hvm
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y ↦ v x * μ y)] at happ
  dsimp [v, g] at happ
  rw [← happ]
  exact sum_congr rfl fun s _ ↦ mul_comm _ _

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
private lemma padicValInt_lehmerCyclotomicInt_lehmerRank_mul_eq_sum [IsLehmerPair ζ η c₁ c₂]
    {p t : ℕ} (hp : p.Prime) (hpc2 : Nat.Coprime p c₂.natAbs) (ht : 1 ≤ t) :
    (padicValInt p (lehmerCyclotomicInt c₁ c₂ (lehmerRank c₁ c₂ p * t)) : ℤ) =
      ∑ s ∈ t.divisors,
        μ (t / s) * (padicValInt p (lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ p * s)) : ℤ) := by
  set r := lehmerRank c₁ c₂ p
  have hr_pos : 1 ≤ r := lehmerRank_pos c₁ hp.one_lt.le hpc2
  rw [padicValInt_lehmerCyclotomicInt_eq_sum ζ η hp (r * t),
    ← sum_filter_add_sum_filter_not (r * t).divisors (fun d ↦ r ∣ d)]
  have hzero : ∑ d ∈ (r * t).divisors.filter (fun d ↦ ¬ r ∣ d),
      μ ((r * t) / d) * (padicValInt p (lehmerSeqInt c₁ c₂ d) : ℤ) = 0 := by
    refine sum_eq_zero fun d hd ↦ ?_
    rw [mem_filter] at hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd.1
    have hndvd_u : ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ d := fun hp_u ↦
      hd.2 ((dvd_lehmerSeqInt_iff ζ η hp.one_lt.le hd_pos).mp hp_u).2
    rw [padicValInt.eq_zero_of_not_dvd hndvd_u, Nat.cast_zero, mul_zero]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun s _ ↦ r * s) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Nat.mem_divisors] at hs
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.mul_dvd_mul_left r hs.1, Nat.mul_ne_zero (by omega) hs.2⟩, dvd_mul_right r s⟩
  · intro s₁ _ s₂ _ heq
    exact Nat.mul_left_cancel hr_pos heq
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hd_dvd, _⟩, s, rfl⟩ := hd
    refine ⟨s, ?_, rfl⟩
    rw [Nat.mem_divisors]
    exact ⟨(Nat.mul_dvd_mul_iff_left hr_pos).mp hd_dvd, by omega⟩
  · intro s _
    rw [Nat.mul_div_mul_left t s hr_pos]

private lemma padicValInt_lehmerSeqInt_mul_of_step
    {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hstep : ∀ {m : ℕ}, 1 ≤ m → d ∣ m →
      padicValInt p (lehmerSeqInt c₁ c₂ (p * m)) =
        padicValInt p (lehmerSeqInt c₁ c₂ m) + 1)
    (hcop_inv : ∀ {m q : ℕ}, 1 ≤ m → 1 ≤ q → Nat.Coprime q p → d ∣ m →
      padicValInt p (lehmerSeqInt c₁ c₂ (q * m)) =
        padicValInt p (lehmerSeqInt c₁ c₂ m))
    {s : ℕ} (hs : 1 ≤ s) :
    padicValInt p (lehmerSeqInt c₁ c₂ (d * s)) =
      padicValInt p (lehmerSeqInt c₁ c₂ d) + multiplicity p s := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow : ∀ k : ℕ,
      padicValInt p (lehmerSeqInt c₁ c₂ (p ^ k * d)) =
        padicValInt p (lehmerSeqInt c₁ c₂ d) + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpk_pos : 1 ≤ p ^ k * d := Nat.mul_pos (Nat.pow_pos hp.pos) hd
      have hidx : p ^ (k + 1) * d = p * (p ^ k * d) := by ring
      rw [hidx, hstep hpk_pos (dvd_mul_left d (p ^ k)), ih, add_assoc]
  obtain ⟨a, q, hp_ndvd_q, hs_eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.ne_of_gt hs) p hp.ne_one
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · rw [mul_zero] at hs_eq; omega
    · exact hqp
  have hq_cop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hp_ndvd_q).symm
  have hmult : multiplicity p s = a := by
    rw [hs_eq, Nat.multiplicity_mul (pow_ne_zero a hp.ne_zero) (by omega),
      Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hp_ndvd_q, add_zero]
  have hrew : d * s = q * (p ^ a * d) := by rw [hs_eq]; ring
  have hpad_pos : 1 ≤ p ^ a * d := Nat.mul_pos (Nat.pow_pos hp.pos) hd
  rw [hrew, hcop_inv hpad_pos hq_pos hq_cop (dvd_mul_left d (p ^ a)), hpow a, hmult]

variable (ζ η) in
private lemma padicValInt_lehmerCyclotomicInt_lehmerRank_mul_of_linear [IsLehmerPair ζ η c₁ c₂]
    {p t : ℕ} (hp : p.Prime) (hpc2 : Nat.Coprime p c₂.natAbs) (ht : 1 ≤ t)
    (hval : ∀ {s : ℕ}, 1 ≤ s →
      padicValInt p (lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ p * s)) =
        lehmerEntryVal c₁ c₂ p + multiplicity p s) :
    padicValInt p (lehmerCyclotomicInt c₁ c₂ (lehmerRank c₁ c₂ p * t)) =
      if t = 1 then lehmerEntryVal c₁ c₂ p
      else by classical exact if ∃ e : ℕ, 1 ≤ e ∧ t = p ^ e then 1 else 0 := by
  classical
  apply Nat.cast_injective (R := ℤ)
  rw [padicValInt_lehmerCyclotomicInt_lehmerRank_mul_eq_sum ζ η hp hpc2 ht]
  have hcongr : ∑ s ∈ t.divisors,
      μ (t / s) * (padicValInt p (lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ p * s)) : ℤ) =
      (lehmerEntryVal c₁ c₂ p : ℤ) * (∑ s ∈ t.divisors, μ (t / s)) +
        ∑ s ∈ t.divisors, μ (t / s) * (multiplicity p s : ℤ) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [hval (Nat.pos_of_mem_divisors hs), Nat.cast_add]
    ring
  rw [hcongr, sum_divisors_moebius_div_eq_ite ht, sum_divisors_moebius_mul_multiplicity hp t]
  by_cases ht1 : t = 1
  · subst ht1
    have hnotpow : ¬ ∃ e : ℕ, 1 ≤ e ∧ 1 = p ^ e := by
      rintro ⟨e, he1, heq⟩
      exact absurd heq (ne_of_lt (Nat.one_lt_pow (by omega) hp.one_lt))
    simp [hnotpow]
  · simp only [ht1, ↓reduceIte, mul_zero, zero_add]
    by_cases hpow : ∃ e : ℕ, 1 ≤ e ∧ t = p ^ e <;> simp [hpow]

variable (ζ η) in
/-- Exact $p$-adic valuation profile of the cyclotomic Lehmer numbers at multiples of $\varrho(p)$
for an odd prime $p$ coprime to $|c_2|$ and $t \ge 1$:
$\nu_p(\phi_{\varrho(p) t}) = \kappa(p)$ if $t = 1$, $1$ if $t = p^e$ ($e \ge 1$), and $0$
otherwise. -/
theorem padicValInt_lehmerCyclotomicInt_lehmerRank_mul [IsLehmerPair ζ η c₁ c₂]
    {p t : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hpc2 : Nat.Coprime p c₂.natAbs) (ht : 1 ≤ t) :
    padicValInt p (lehmerCyclotomicInt c₁ c₂ (lehmerRank c₁ c₂ p * t)) =
      if t = 1 then lehmerEntryVal c₁ c₂ p
      else by classical exact if ∃ e : ℕ, 1 ≤ e ∧ t = p ^ e then 1 else 0 := by
  have hr_pos : 1 ≤ lehmerRank c₁ c₂ p := lehmerRank_pos c₁ hp.one_lt.le hpc2
  have hp_dvd_ur : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ p) :=
    dvd_lehmerSeqInt_lehmerRank c₁ hp.one_lt.le hpc2
  refine padicValInt_lehmerCyclotomicInt_lehmerRank_mul_of_linear ζ η hp hpc2 ht fun {s} hs ↦ ?_
  rw [lehmerEntryVal_def]
  exact padicValInt_lehmerSeqInt_mul_of_step hp hr_pos
    (fun hm hrd ↦ padicValInt_lehmerSeqInt_prime_mul ζ η hp hp_odd hm
      (dvd_trans hp_dvd_ur (lehmerSeqInt_dvd_of_dvd ζ η hrd)))
    (fun hm hq hcop hrd ↦ padicValInt_lehmerSeqInt_mul_of_coprime ζ η hp hp_odd hm hq hcop
      (dvd_trans hp_dvd_ur (lehmerSeqInt_dvd_of_dvd ζ η hrd)))
    hs

end IsLehmerPair

end LehmerCyclotomicOddPrimeValuations

section LehmerCyclotomicDyadicValuations

open Finset
open scoped ArithmeticFunction.Moebius

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
private lemma lehmerSeqInt_six_eq [IsLehmerPair ζ η c₁ c₂] :
    lehmerSeqInt c₁ c₂ 6 = (c₁ - c₂) * (c₁ - 3 * c₂) := by
  have hv3 : lehmerCompanionInt c₁ c₂ 3 = c₁ - 3 * c₂ := by
    have h := lehmerCompanionInt_add_two_of_odd c₁ c₂ (n := 1) odd_one
    rw [lehmerCompanionInt_two, lehmerCompanionInt_one] at h
    linarith
  have h6 : lehmerSeqInt c₁ c₂ (2 * 3) = lehmerSeqInt c₁ c₂ 3 * lehmerCompanionInt c₁ c₂ 3 :=
    lehmerSeqInt_two_mul ζ η 3
  rw [show 2 * 3 = 6 by decide, lehmerSeqInt_three, hv3] at h6
  exact h6

variable (ζ η) in
private lemma lehmerSeqInt_eight_eq [IsLehmerPair ζ η c₁ c₂] :
    lehmerSeqInt c₁ c₂ 8 = (c₁ - 2 * c₂) * ((c₁ - 2 * c₂) ^ 2 - 2 * c₂ ^ 2) := by
  have hv4 : lehmerCompanionInt c₁ c₂ 4 = (c₁ - 2 * c₂) ^ 2 - 2 * c₂ ^ 2 := by
    have h := lehmerCompanionInt_add_four ζ η (c₁ := c₁) (c₂ := c₂) 0
    rw [zero_add, lehmerCompanionInt_two, lehmerCompanionInt_zero] at h
    linarith
  have h8 : lehmerSeqInt c₁ c₂ (2 * 4) = lehmerSeqInt c₁ c₂ 4 * lehmerCompanionInt c₁ c₂ 4 :=
    lehmerSeqInt_two_mul ζ η 4
  rw [show 2 * 4 = 8 by decide, lehmerSeqInt_four, hv4] at h8
  exact h8

variable (ζ η) in
/-- Dyadic ranks of appearance when $\gcd(2, |c_2|) = 1$ and $2 \mid c_1$: we have
$\varrho(2) = 4$ and $\varrho(4) \in \{4, 8\}$. -/
theorem lehmerRank_two_and_four_of_two_dvd_c1 [IsLehmerPair ζ η c₁ c₂]
    (h2c2 : Nat.Coprime 2 c₂.natAbs) (h2c1 : (2 : ℤ) ∣ c₁) :
    lehmerRank c₁ c₂ 2 = 4 ∧ (lehmerRank c₁ c₂ 4 = 4 ∨ lehmerRank c₁ c₂ 4 = 8) := by
  obtain ⟨a, hc1⟩ := h2c1
  obtain ⟨b, hc2⟩ := Int.natAbs_odd.mp h2c2.odd_of_left
  have h4c2 : Nat.Coprime 4 c₂.natAbs := h2c2.pow_left 2
  have hr2_ge3 : 3 ≤ lehmerRank c₁ c₂ 2 := three_le_lehmerRank_of_prime c₁ Nat.prime_two h2c2
  have hr2_ne3 : lehmerRank c₁ c₂ 2 ≠ 3 := by
    intro hr3
    have hdvd : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ 2) :=
      dvd_lehmerSeqInt_lehmerRank c₁ (by decide) h2c2
    rw [hr3, lehmerSeqInt_three, hc1, hc2] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    omega
  have h2_u4 : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ 4 := by
    rw [lehmerSeqInt_four, hc1, hc2]
    exact ⟨a - 2 * b - 1, by ring⟩
  have hr2_le4 : lehmerRank c₁ c₂ 2 ≤ 4 :=
    lehmerRank_le_of_dvd (by decide) h2c2 (by decide) h2_u4
  have hr2_eq : lehmerRank c₁ c₂ 2 = 4 := by omega
  have hr4_pos : 1 ≤ lehmerRank c₁ c₂ 4 := lehmerRank_pos c₁ (by decide) h4c2
  have h2_ur4 : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ 4) :=
    dvd_trans ⟨2, rfl⟩ (dvd_lehmerSeqInt_lehmerRank c₁ (by decide) h4c2)
  have h4_dvd_r4 : 4 ∣ lehmerRank c₁ c₂ 4 := by
    have hdiv := ((dvd_lehmerSeqInt_iff ζ η (by decide) hr4_pos).mp h2_ur4).2
    rwa [hr2_eq] at hdiv
  have h4_u8 : (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ 8 := by
    rw [lehmerSeqInt_eight_eq ζ η, hc1, hc2]
    exact ⟨(a - 2 * b - 1) * (2 * (a - 2 * b - 1) ^ 2 - (2 * b + 1) ^ 2), by ring⟩
  have hr4_dvd_8 : lehmerRank c₁ c₂ 4 ∣ 8 :=
    ((dvd_lehmerSeqInt_iff ζ η (by decide) (by decide)).mp h4_u8).2
  have hr4_le8 : lehmerRank c₁ c₂ 4 ≤ 8 := Nat.le_of_dvd (by decide) hr4_dvd_8
  obtain ⟨q, hq⟩ := h4_dvd_r4
  refine ⟨hr2_eq, ?_⟩
  omega

variable (ζ η) in
/-- Dyadic ranks of appearance when $\gcd(2, |c_2|) = 1$ and $2 \nmid c_1$: we have
$\varrho(2) = 3$ and $\varrho(4) \in \{3, 6\}$. -/
theorem lehmerRank_two_and_four_of_not_two_dvd_c1 [IsLehmerPair ζ η c₁ c₂]
    (h2c2 : Nat.Coprime 2 c₂.natAbs) (h2c1 : ¬ (2 : ℤ) ∣ c₁) :
    lehmerRank c₁ c₂ 2 = 3 ∧ (lehmerRank c₁ c₂ 4 = 3 ∨ lehmerRank c₁ c₂ 4 = 6) := by
  obtain ⟨a, hc1⟩ := Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2c1)
  obtain ⟨b, hc2⟩ := Int.natAbs_odd.mp h2c2.odd_of_left
  have h4c2 : Nat.Coprime 4 c₂.natAbs := h2c2.pow_left 2
  have hr2_ge3 : 3 ≤ lehmerRank c₁ c₂ 2 := three_le_lehmerRank_of_prime c₁ Nat.prime_two h2c2
  have h2_u3 : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ 3 := by
    rw [lehmerSeqInt_three, hc1, hc2]
    exact ⟨a - b, by ring⟩
  have hr2_le3 : lehmerRank c₁ c₂ 2 ≤ 3 :=
    lehmerRank_le_of_dvd (by decide) h2c2 (by decide) h2_u3
  have hr2_eq : lehmerRank c₁ c₂ 2 = 3 := by omega
  have hr4_pos : 1 ≤ lehmerRank c₁ c₂ 4 := lehmerRank_pos c₁ (by decide) h4c2
  have h2_ur4 : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ 4) :=
    dvd_trans ⟨2, rfl⟩ (dvd_lehmerSeqInt_lehmerRank c₁ (by decide) h4c2)
  have h3_dvd_r4 : 3 ∣ lehmerRank c₁ c₂ 4 := by
    rw [← hr2_eq]
    exact ((dvd_lehmerSeqInt_iff ζ η (by decide) hr4_pos).mp h2_ur4).2
  have h4_u6 : (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ 6 := by
    rw [lehmerSeqInt_six_eq ζ η, hc1, hc2]
    exact ⟨(a - b) * (a - 3 * b - 1), by ring⟩
  have hr4_dvd_6 : lehmerRank c₁ c₂ 4 ∣ 6 :=
    ((dvd_lehmerSeqInt_iff ζ η (by decide) (by decide)).mp h4_u6).2
  have hr4_le6 : lehmerRank c₁ c₂ 4 ≤ 6 := Nat.le_of_dvd (by decide) hr4_dvd_6
  obtain ⟨q, hq⟩ := h3_dvd_r4
  refine ⟨hr2_eq, ?_⟩
  omega

variable (ζ η) in
/-- Complete parity-split classification of $\varrho(2)$ and $\varrho(4)$ for a Lehmer pair
$(\zeta, \eta, c_1, c_2)$ with $\gcd(2, |c_2|) = 1$. -/
theorem lehmerRank_two_and_four_cases [IsLehmerPair ζ η c₁ c₂]
    (h2c2 : Nat.Coprime 2 c₂.natAbs) :
    ((2 : ℤ) ∣ c₁ ∧ lehmerRank c₁ c₂ 2 = 4 ∧
        (lehmerRank c₁ c₂ 4 = 4 ∨ lehmerRank c₁ c₂ 4 = 8)) ∨
      (¬ (2 : ℤ) ∣ c₁ ∧ lehmerRank c₁ c₂ 2 = 3 ∧
        (lehmerRank c₁ c₂ 4 = 3 ∨ lehmerRank c₁ c₂ 4 = 6)) := by
  by_cases h2c1 : (2 : ℤ) ∣ c₁
  · obtain ⟨hr2, hr4⟩ := lehmerRank_two_and_four_of_two_dvd_c1 ζ η h2c2 h2c1
    exact Or.inl ⟨h2c1, hr2, hr4⟩
  · obtain ⟨hr2, hr4⟩ := lehmerRank_two_and_four_of_not_two_dvd_c1 ζ η h2c2 h2c1
    exact Or.inr ⟨h2c1, hr2, hr4⟩

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ with $\gcd(2, |c_2|) = 1$, the rank of
appearance $\varrho(2)$ equals $3$ or $4$. -/
theorem lehmerRank_two_eq_three_or_four [IsLehmerPair ζ η c₁ c₂]
    (h2c2 : Nat.Coprime 2 c₂.natAbs) :
    lehmerRank c₁ c₂ 2 = 3 ∨ lehmerRank c₁ c₂ 2 = 4 := by
  rcases lehmerRank_two_and_four_cases (c₁ := c₁) ζ η h2c2 with ⟨_, hr2, _⟩ | ⟨_, hr2, _⟩
  · exact Or.inr hr2
  · exact Or.inl hr2

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ with $\gcd(2, |c_2|) = 1$, either
$\varrho(4) = \varrho(2)$ or $\varrho(4) = 2 \varrho(2)$. -/
theorem lehmerRank_four_eq_or_eq_two_mul [IsLehmerPair ζ η c₁ c₂]
    (h2c2 : Nat.Coprime 2 c₂.natAbs) :
    lehmerRank c₁ c₂ 4 = lehmerRank c₁ c₂ 2 ∨
      lehmerRank c₁ c₂ 4 = 2 * lehmerRank c₁ c₂ 2 := by
  rcases lehmerRank_two_and_four_cases (c₁ := c₁) ζ η h2c2 with
      ⟨_, hr2, hr4 | hr4⟩ | ⟨_, hr2, hr4 | hr4⟩ <;>
    omega

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ with $\gcd(2, |c_2|) = 1$,
$\varrho(2) \le 4$. -/
theorem lehmerRank_two_le_four [IsLehmerPair ζ η c₁ c₂]
    (h2c2 : Nat.Coprime 2 c₂.natAbs) :
    lehmerRank c₁ c₂ 2 ≤ 4 := by
  rcases lehmerRank_two_eq_three_or_four (c₁ := c₁) ζ η h2c2 with hr2 | hr2 <;> omega

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ with $\gcd(2, |c_2|) = 1$,
$\varrho(4) \le 8$. -/
theorem lehmerRank_four_le_eight [IsLehmerPair ζ η c₁ c₂]
    (h2c2 : Nat.Coprime 2 c₂.natAbs) :
    lehmerRank c₁ c₂ 4 ≤ 8 := by
  rcases lehmerRank_two_and_four_cases (c₁ := c₁) ζ η h2c2 with
      ⟨_, _, hr4 | hr4⟩ | ⟨_, _, hr4 | hr4⟩ <;>
    omega

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ with $\gcd(2, |c_2|) = 1$,
$\nu_2(\widetilde{u}_{\varrho(4)}) \ge 2$. -/
theorem two_le_padicValInt_two_lehmerSeqInt_lehmerRank_four [IsLehmerPair ζ η c₁ c₂]
    (h2c2 : Nat.Coprime 2 c₂.natAbs) :
    2 ≤ padicValInt 2 (lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4c2 : Nat.Coprime 4 c₂.natAbs := h2c2.pow_left 2
  have hr4_pos : 1 ≤ lehmerRank c₁ c₂ 4 := lehmerRank_pos c₁ (by decide) h4c2
  have hu_ne : lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ 4) ≠ 0 := lehmerSeqInt_ne_zero ζ η hr4_pos
  have hdvd4 : (2 : ℤ) ^ 2 ∣ lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ 4) := by
    simpa using dvd_lehmerSeqInt_lehmerRank c₁ (by decide : 1 ≤ 4) h4c2
  exact ((padicValInt_dvd_iff 2 _).mp hdvd4).resolve_left hu_ne

variable (ζ η) in
/-- Exact $2$-adic valuation profile of $\phi_{\varrho(2) t}$ when $\gcd(2, |c_2|) = 1$ and
$\varrho(4) = \varrho(2)$: for every $t \ge 1$, $\nu_2(\phi_{\varrho(2) t})$ equals $\kappa(2)$ if
$t = 1$, $1$ if $t = 2^e$ ($e \ge 1$), and $0$ otherwise. -/
theorem padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq [IsLehmerPair ζ η c₁ c₂]
    (h2c2 : Nat.Coprime 2 c₂.natAbs) (hr : lehmerRank c₁ c₂ 4 = lehmerRank c₁ c₂ 2)
    {t : ℕ} (ht : 1 ≤ t) :
    padicValInt 2 (lehmerCyclotomicInt c₁ c₂ (lehmerRank c₁ c₂ 2 * t)) =
      if t = 1 then lehmerEntryVal c₁ c₂ 2
      else by classical exact if ∃ e : ℕ, 1 ≤ e ∧ t = 2 ^ e then 1 else 0 := by
  have hr2_pos : 1 ≤ lehmerRank c₁ c₂ 2 := lehmerRank_pos c₁ (by decide) h2c2
  have h4_ur2 : (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ 2) := by
    rw [← hr]
    exact dvd_lehmerSeqInt_lehmerRank c₁ (by decide) (h2c2.pow_left 2)
  refine padicValInt_lehmerCyclotomicInt_lehmerRank_mul_of_linear ζ η Nat.prime_two h2c2 ht
    fun {s} hs ↦ ?_
  rw [lehmerEntryVal_def]
  exact padicValInt_lehmerSeqInt_mul_of_step Nat.prime_two hr2_pos
    (fun hm hrd ↦ padicValInt_two_lehmerSeqInt_two_mul ζ η hm
      (dvd_trans h4_ur2 (lehmerSeqInt_dvd_of_dvd ζ η hrd)))
    (fun hm _ hcop hrd ↦ padicValInt_two_lehmerSeqInt_mul_of_odd ζ η hm
      (Nat.coprime_two_right.mp hcop)
      (dvd_trans (dvd_trans ⟨2, rfl⟩ h4_ur2) (lehmerSeqInt_dvd_of_dvd ζ η hrd)))
    hs

variable (ζ η) in
/-- Exact $2$-adic valuation profile of $\phi_{\varrho(2) t}$ when $\gcd(2, |c_2|) = 1$ and
$\varrho(4) = 2 \varrho(2)$: for every $t \ge 1$, $\nu_2(\phi_{\varrho(2) t})$ equals $1$ if
$t = 1$, $\nu_2(\widetilde{u}_{\varrho(4)}) - 1$ if $t = 2$, $1$ if $t = 2^e$ ($e \ge 2$), and $0$
otherwise. -/
theorem padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq_two_mul
    [IsLehmerPair ζ η c₁ c₂] (h2c2 : Nat.Coprime 2 c₂.natAbs)
    (hr : lehmerRank c₁ c₂ 4 = 2 * lehmerRank c₁ c₂ 2) {t : ℕ} (ht : 1 ≤ t) :
    padicValInt 2 (lehmerCyclotomicInt c₁ c₂ (lehmerRank c₁ c₂ 2 * t)) =
      if t = 1 then 1
      else if t = 2 then padicValInt 2 (lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ 4)) - 1
      else by classical exact if ∃ e : ℕ, 2 ≤ e ∧ t = 2 ^ e then 1 else 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set r₂ := lehmerRank c₁ c₂ 2
  set r₄ := lehmerRank c₁ c₂ 4
  set κ₄ := padicValInt 2 (lehmerSeqInt c₁ c₂ r₄)
  have hr₂_ge3 : 3 ≤ r₂ := three_le_lehmerRank_of_prime c₁ Nat.prime_two h2c2
  have h4c2 : Nat.Coprime 4 c₂.natAbs := h2c2.pow_left 2
  have hr₄_pos : 1 ≤ r₄ := lehmerRank_pos c₁ (by decide) h4c2
  have hκ₄_ge2 : 2 ≤ κ₄ := two_le_padicValInt_two_lehmerSeqInt_lehmerRank_four ζ η h2c2
  have h2_ur₂ : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ r₂ :=
    dvd_lehmerSeqInt_lehmerRank c₁ (by decide) h2c2
  have h4_ur₄ : (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ r₄ :=
    dvd_lehmerSeqInt_lehmerRank c₁ (by decide) h4c2
  have hval_r₂ : padicValInt 2 (lehmerSeqInt c₁ c₂ r₂) = 1 := by
    have hur₂_ne : lehmerSeqInt c₁ c₂ r₂ ≠ 0 := lehmerSeqInt_ne_zero ζ η (by omega)
    have hge1 : 1 ≤ padicValInt 2 (lehmerSeqInt c₁ c₂ r₂) :=
      ((padicValInt_dvd_iff 1 _).mp (by simpa using h2_ur₂)).resolve_left hur₂_ne
    have hlt2 : ¬ 2 ≤ padicValInt 2 (lehmerSeqInt c₁ c₂ r₂) := by
      intro hge2
      have h4_ur₂ : (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ r₂ := by
        simpa using (padicValInt_dvd_iff 2 (lehmerSeqInt c₁ c₂ r₂)).mpr (Or.inr hge2)
      have hr₄_le : r₄ ≤ r₂ := lehmerRank_le_of_dvd (by decide) h4c2 (by omega) h4_ur₂
      omega
    omega
  have hval_mul : ∀ {s : ℕ}, 1 ≤ s →
      (padicValInt 2 (lehmerSeqInt c₁ c₂ (r₂ * s)) : ℤ) =
        1 + (if Even s then (κ₄ : ℤ) - 2 else 0) + (multiplicity 2 s : ℤ) := by
    intro s hs
    by_cases hs_ev : Even s
    · simp only [hs_ev, ↓reduceIte]
      obtain ⟨m, rfl⟩ := hs_ev
      have hm_pos : 1 ≤ m := by omega
      have hidx : r₂ * (m + m) = r₄ * m := by rw [hr]; ring
      have hr₄m : padicValInt 2 (lehmerSeqInt c₁ c₂ (r₄ * m)) = κ₄ + multiplicity 2 m :=
        padicValInt_lehmerSeqInt_mul_of_step Nat.prime_two hr₄_pos
          (fun hk hrd ↦ padicValInt_two_lehmerSeqInt_two_mul ζ η hk
            (dvd_trans h4_ur₄ (lehmerSeqInt_dvd_of_dvd ζ η hrd)))
          (fun hk _ hcop hrd ↦ padicValInt_two_lehmerSeqInt_mul_of_odd ζ η hk
            (Nat.coprime_two_right.mp hcop)
            (dvd_trans (dvd_trans ⟨2, rfl⟩ h4_ur₄) (lehmerSeqInt_dvd_of_dvd ζ η hrd)))
          hm_pos
      have hmult_mm : multiplicity 2 (m + m) = multiplicity 2 m + 1 := by
        rw [← two_mul m, Nat.multiplicity_mul (by decide) (by omega),
          Nat.Prime.multiplicity_self, add_comm]
      rw [hidx, hr₄m, hmult_mm]
      push_cast
      ring
    · have hs_odd : Odd s := Nat.not_even_iff_odd.mp hs_ev
      have hodd_val : padicValInt 2 (lehmerSeqInt c₁ c₂ (r₂ * s)) = 1 := by
        rw [Nat.mul_comm, padicValInt_two_lehmerSeqInt_mul_of_odd ζ η (by omega) hs_odd h2_ur₂,
          hval_r₂]
      have hmult0 : multiplicity 2 s = 0 :=
        multiplicity_eq_zero_of_not_dvd fun h2s ↦ hs_ev (even_iff_two_dvd.mpr h2s)
      simp [hs_ev, hodd_val, hmult0]
  apply Nat.cast_injective (R := ℤ)
  rw [padicValInt_lehmerCyclotomicInt_lehmerRank_mul_eq_sum ζ η Nat.prime_two h2c2 ht]
  have hcongr : ∑ s ∈ t.divisors, μ (t / s) * (padicValInt 2 (lehmerSeqInt c₁ c₂ (r₂ * s)) : ℤ) =
      (∑ s ∈ t.divisors, μ (t / s)) +
        ((κ₄ : ℤ) - 2) * (∑ s ∈ t.divisors.filter Even, μ (t / s)) +
        ∑ s ∈ t.divisors, μ (t / s) * (multiplicity 2 s : ℤ) := by
    have hev_sum : ((κ₄ : ℤ) - 2) * (∑ s ∈ t.divisors.filter Even, μ (t / s)) =
        ∑ s ∈ t.divisors, μ (t / s) * (if Even s then (κ₄ : ℤ) - 2 else 0) := by
      rw [← sum_filter_add_sum_filter_not t.divisors Even]
      have hnot : ∑ s ∈ t.divisors.filter (fun s ↦ ¬ Even s),
          μ (t / s) * (if Even s then (κ₄ : ℤ) - 2 else 0) = 0 := by
        refine sum_eq_zero fun s hs ↦ ?_
        rw [mem_filter] at hs
        simp [hs.2]
      have hyes : ∑ s ∈ t.divisors.filter Even,
          μ (t / s) * (if Even s then (κ₄ : ℤ) - 2 else 0) =
          ((κ₄ : ℤ) - 2) * (∑ s ∈ t.divisors.filter Even, μ (t / s)) := by
        rw [mul_sum]
        refine sum_congr rfl fun s hs ↦ ?_
        rw [mem_filter] at hs
        simp [hs.2, mul_comm]
      rw [hnot, add_zero, hyes]
    rw [hev_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [hval_mul (Nat.pos_of_mem_divisors hs)]
    ring
  rw [hcongr, sum_divisors_moebius_div_eq_ite ht, sum_filter_even_moebius_div_eq ht,
    sum_divisors_moebius_mul_multiplicity Nat.prime_two t]
  by_cases ht1 : t = 1
  · subst ht1
    have hnotpow : ¬ ∃ e : ℕ, 1 ≤ e ∧ 1 = 2 ^ e := by
      rintro ⟨e, he1, heq⟩
      exact absurd heq (ne_of_lt (Nat.one_lt_pow (by omega) (by decide)))
    simp [hnotpow]
  · by_cases ht2 : t = 2
    · subst ht2
      have hpow2 : ∃ e : ℕ, 1 ≤ e ∧ 2 = 2 ^ e := ⟨1, le_rfl, rfl⟩
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hpow2, mul_one, zero_add]
      omega
    · have hpow_iff : (∃ e : ℕ, 1 ≤ e ∧ t = 2 ^ e) ↔ (∃ e : ℕ, 2 ≤ e ∧ t = 2 ^ e) := by
        constructor
        · rintro ⟨e, he1, rfl⟩
          refine ⟨e, ?_, rfl⟩
          by_contra! hlt
          have he_eq : e = 1 := by omega
          subst he_eq
          exact ht2 rfl
        · rintro ⟨e, he2, rfl⟩
          exact ⟨e, by omega, rfl⟩
      simp only [ht1, ht2, ↓reduceIte, mul_zero, add_zero, zero_add, hpow_iff]
      by_cases hpow : ∃ e : ℕ, 2 ≤ e ∧ t = 2 ^ e <;> simp [hpow]

-- Non-vacuity witness 1: for the Fibonacci Lehmer pair `((1 + √5) / 2, (1 - √5) / 2, 1, -1)` at
-- the odd prime `p = 3` and every `t ≥ 1`, `padicValInt_lehmerCyclotomicInt_lehmerRank_mul` gives
-- the exact `3`-adic valuation profile of `lehmerCyclotomicInt 1 (-1) (lehmerRank 1 (-1) 3 * t)`.
example {t : ℕ} (ht : 1 ≤ t) :
    padicValInt 3 (lehmerCyclotomicInt 1 (-1) (lehmerRank 1 (-1) 3 * t)) =
      if t = 1 then lehmerEntryVal 1 (-1) 3
      else by classical exact if ∃ e : ℕ, 1 ≤ e ∧ t = 3 ^ e then 1 else 0 :=
  padicValInt_lehmerCyclotomicInt_lehmerRank_mul fibLehmerZeta fibLehmerEta
    (by decide) (by decide) (by decide) ht

-- Non-vacuity witness 2: for the Fibonacci Lehmer pair `(1, -1)`, `lehmerRank 1 (-1) 2 = 3` and
-- `lehmerRank 1 (-1) 4 = 6 = 2 * lehmerRank 1 (-1) 2`, actively realizing the `2 * ϱ(2)` dyadic
-- valuation profile `padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq_two_mul`.
example {t : ℕ} (ht : 1 ≤ t) :
    lehmerRank 1 (-1) 2 = 3 ∧ lehmerRank 1 (-1) 4 = 6 ∧
      padicValInt 2 (lehmerCyclotomicInt 1 (-1) (lehmerRank 1 (-1) 2 * t)) =
        if t = 1 then 1
        else if t = 2 then padicValInt 2 (lehmerSeqInt 1 (-1) (lehmerRank 1 (-1) 4)) - 1
        else by classical exact if ∃ e : ℕ, 2 ≤ e ∧ t = 2 ^ e then 1 else 0 := by
  obtain ⟨hr2, hr4_cases⟩ :=
    lehmerRank_two_and_four_of_not_two_dvd_c1 (c₁ := 1) (c₂ := -1)
      fibLehmerZeta fibLehmerEta (by decide) (by decide)
  have hr4 : lehmerRank 1 (-1) 4 = 6 := by
    refine hr4_cases.resolve_left fun hr4_3 ↦ ?_
    have hdvd : (4 : ℤ) ∣ lehmerSeqInt 1 (-1) (lehmerRank 1 (-1) 4) :=
      dvd_lehmerSeqInt_lehmerRank 1 (by decide) (by decide)
    rw [hr4_3, lehmerSeqInt_three] at hdvd
    exact absurd hdvd (by decide)
  refine ⟨hr2, hr4, ?_⟩
  exact padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq_two_mul
    fibLehmerZeta fibLehmerEta (by decide) (by omega) ht

-- Non-vacuity witness 3: the squared Fibonacci roots `(fibLehmerZeta ^ 2, fibLehmerEta ^ 2)` with
-- parameters `(9, 1)` form a Lehmer pair with `lehmerRank 9 1 2 = 3` and `lehmerRank 9 1 4 = 3`,
-- actively realizing the `ϱ(4) = ϱ(2)` dyadic valuation profile
-- `padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq`.
example {t : ℕ} (ht : 1 ≤ t) :
    lehmerRank 9 1 2 = 3 ∧ lehmerRank 9 1 4 = 3 ∧
      padicValInt 2 (lehmerCyclotomicInt 9 1 (lehmerRank 9 1 2 * t)) =
        if t = 1 then lehmerEntryVal 9 1 2
        else by classical exact if ∃ e : ℕ, 1 ≤ e ∧ t = 2 ^ e then 1 else 0 := by
  have hFib : IsLehmerPair fibLehmerZeta fibLehmerEta 1 (-1) := inferInstance
  have : IsLehmerPair (fibLehmerZeta ^ 2) (fibLehmerEta ^ 2) 9 1 := by
    refine ⟨?_, ?_, by decide, by decide, by decide, ?_, fun {m} hm hpow ↦ ?_⟩
    · have hsum : fibLehmerZeta ^ 2 + fibLehmerEta ^ 2 =
          (fibLehmerZeta + fibLehmerEta) ^ 2 - 2 * (fibLehmerZeta * fibLehmerEta) := by ring
      rw [hsum, hFib.add_sq_eq, hFib.mul_eq]
      norm_num
    · rw [← mul_pow, hFib.mul_eq]
      norm_num
    · rw [norm_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hFib.norm_eta_le_norm_zeta 2
    · rw [← div_pow, ← pow_mul] at hpow
      exact hFib.div_pow_ne_one (m := 2 * m) (by omega) hpow
  have hr2 : lehmerRank 9 1 2 = 3 :=
    (lehmerRank_two_and_four_of_not_two_dvd_c1 (c₁ := 9) (c₂ := 1)
      (fibLehmerZeta ^ 2) (fibLehmerEta ^ 2) (by decide) (by decide)).1
  have hr4 : lehmerRank 9 1 4 = 3 := by
    have hle : lehmerRank 9 1 4 ≤ 3 :=
      lehmerRank_le_of_dvd (by decide) (by decide) (by decide) (by rw [lehmerSeqInt_three]; decide)
    have hge : 1 ≤ lehmerRank 9 1 4 := lehmerRank_pos 9 (by decide) (by decide)
    have hdvd : 3 ∣ lehmerRank 9 1 4 := by
      rw [← hr2]
      exact ((dvd_lehmerSeqInt_iff (fibLehmerZeta ^ 2) (fibLehmerEta ^ 2) (by decide) hge).mp
        (dvd_trans ⟨2, rfl⟩ (dvd_lehmerSeqInt_lehmerRank 9 (by decide) (by decide)))).2
    exact Nat.le_antisymm hle (Nat.le_of_dvd hge hdvd)
  refine ⟨hr2, hr4, ?_⟩
  exact padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq
    (fibLehmerZeta ^ 2) (fibLehmerEta ^ 2) (by decide) (by omega) ht

end IsLehmerPair

end LehmerCyclotomicDyadicValuations
