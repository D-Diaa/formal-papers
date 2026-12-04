module

public import PaperLib.NumberTheory.LehmerSequence.Defs

import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Coprimality, Multiple Recurrences, and Strong Divisibility for Lehmer Sequences

This module establishes the arithmetic divisibility and gcd structure of integer Lehmer sequences
$(\widetilde{u}_k)_{k \ge 0}$ and companion Lehmer sequences $(\widetilde{v}_k)_{k \ge 0}$ built on
`PaperLib.NumberTheory.LehmerSequence.Defs`:

1. **Coprimality with $c_2$ and common prime divisors**: whenever $\gcd(|c_1|, |c_2|) = 1$, every
   positive-index term satisfies $\gcd(|\widetilde{u}_k|, |c_2|) = 1$ and
   $\gcd(|\widetilde{v}_k|, |c_2|) = 1$; for any Lehmer pair, the only prime that can divide both
   $\widetilde{u}_k$ and $\widetilde{v}_k$ ($k \ge 1$) is $p = 2$, which is attained by the
   Fibonacci Lehmer pair at $k = 3$.
2. **Multiple recurrences and index divisibility**: for every $d \ge 0$, the multiple subsequence
   $w_r = \widetilde{u}_{d r}$ satisfies
   $w_{r + 2} = \beta_d(r) \widetilde{v}_d w_{r + 1} - c_2^d w_r$, whence $d \mid k$ implies
   $\widetilde{u}_d \mid \widetilde{u}_k$ in $\mathbb{Z}$.
3. **Odd-multiple binomial expansions**: for every odd multiplier $2s + 1$, parity-split binomial
   sums express $2^{2s} \widetilde{u}_{d(2s + 1)}$ in terms of powers of $\widetilde{v}_d$,
   $\widetilde{u}_d$, $c_1$, and $\Delta = c_1 - 4 c_2$.
4. **Strong divisibility**: for all $k, h \ge 0$,
   $\gcd(\widetilde{u}_k, \widetilde{u}_h) = |\widetilde{u}_{\gcd(k, h)}|$, so coprime indices
   yield coprime Lehmer terms.

## Main declarations

* `coprime_lehmerSeqInt_of_coprime`, `coprime_lehmerCompanionInt_of_coprime`: coprimality
  $\gcd(|\widetilde{u}_k|, |c_2|) = 1$ and $\gcd(|\widetilde{v}_k|, |c_2|) = 1$ for $k \ge 1$ under
  $\gcd(|c_1|, |c_2|) = 1$.
* `IsLehmerPair.coprime_lehmerSeqInt_c2`, `IsLehmerPair.coprime_lehmerCompanionInt_c2`,
  `IsLehmerPair.prime_eq_two_of_dvd_lehmerSeqInt_of_dvd_lehmerCompanionInt`: Lehmer-pair
  coprimality with $c_2$ and the $p = 2$ restriction on common prime divisors of $\widetilde{u}_k$
  and $\widetilde{v}_k$, witnessed by `two_dvd_lehmerSeqInt_and_companion_fib_three`.
* `IsLehmerPair.lehmerSeqInt_mul_add_two`, `IsLehmerPair.lehmerSeqInt_dvd_of_dvd`: second-order
  multiple recurrence for $\widetilde{u}_{d r}$ and divisibility $\widetilde{u}_d \mid
  \widetilde{u}_k$ whenever $d \mid k$.
* `IsLehmerPair.two_pow_mul_lehmerSeqInt_mul_odd_of_even`,
  `IsLehmerPair.two_pow_mul_lehmerSeqInt_mul_odd_of_odd`: odd-multiple binomial expansions for
  $2^{2s} \widetilde{u}_{d(2s + 1)}$.
* `IsLehmerPair.gcd_lehmerSeqInt`, `IsLehmerPair.coprime_lehmerSeqInt_of_coprime_index`: strong
  divisibility $\gcd(\widetilde{u}_k, \widetilde{u}_h) = |\widetilde{u}_{\gcd(k, h)}|$ and
  coprimality at coprime indices.
-/

@[expose] public section

section LehmerCoprimality

private lemma dvd_sub_pow_lehmerSeqInt_of_dvd_c2 (c₁ : ℤ) {c₂ p : ℤ} (hp : p ∣ c₂) :
    ∀ m : ℕ, p ∣ lehmerSeqInt c₁ c₂ (2 * m + 1) - c₁ ^ m ∧
      p ∣ lehmerSeqInt c₁ c₂ (2 * m + 2) - c₁ ^ m
  | 0 => by simp
  | m + 1 => by
    have ih2 := (dvd_sub_pow_lehmerSeqInt_of_dvd_c2 c₁ hp m).2
    have hodd : lehmerSeqInt c₁ c₂ (2 * (m + 1) + 1) - c₁ ^ (m + 1) =
        c₁ * (lehmerSeqInt c₁ c₂ (2 * m + 2) - c₁ ^ m) -
          c₂ * lehmerSeqInt c₁ c₂ (2 * m + 1) := by
      have hrec := lehmerSeqInt_add_two_of_odd c₁ c₂ (n := 2 * m + 1) ⟨m, rfl⟩
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, hrec, pow_succ']; ring
    have heven : lehmerSeqInt c₁ c₂ (2 * (m + 1) + 2) - c₁ ^ (m + 1) =
        (lehmerSeqInt c₁ c₂ (2 * (m + 1) + 1) - c₁ ^ (m + 1)) -
          c₂ * lehmerSeqInt c₁ c₂ (2 * m + 2) := by
      have hrec := lehmerSeqInt_add_two_of_even c₁ c₂ (n := 2 * m + 2) ⟨m + 1, by omega⟩
      rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 2 by omega, hrec,
        show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by omega]; ring
    have hd1 : p ∣ lehmerSeqInt c₁ c₂ (2 * (m + 1) + 1) - c₁ ^ (m + 1) :=
      hodd ▸ dvd_sub (dvd_mul_of_dvd_right ih2 c₁) (dvd_mul_of_dvd_left hp _)
    exact ⟨hd1, heven ▸ dvd_sub hd1 (dvd_mul_of_dvd_left hp _)⟩

private lemma dvd_sub_pow_lehmerCompanionInt_of_dvd_c2 (c₁ : ℤ) {c₂ p : ℤ} (hp : p ∣ c₂) :
    ∀ m : ℕ, p ∣ lehmerCompanionInt c₁ c₂ (2 * m + 2) - c₁ ^ (m + 1) ∧
      p ∣ lehmerCompanionInt c₁ c₂ (2 * m + 3) - c₁ ^ (m + 1)
  | 0 => by
    have h2 : lehmerCompanionInt c₁ c₂ 2 - c₁ ^ 1 = -2 * c₂ := by
      rw [lehmerCompanionInt_two, pow_one]; ring
    have h3 : lehmerCompanionInt c₁ c₂ 3 - c₁ ^ 1 = -3 * c₂ := by
      have hrec := lehmerCompanionInt_add_two_of_odd c₁ c₂ (n := 1) odd_one
      rw [lehmerCompanionInt_two, lehmerCompanionInt_one] at hrec
      rw [hrec, pow_one]; ring
    exact ⟨h2 ▸ dvd_mul_of_dvd_right hp (-2), h3 ▸ dvd_mul_of_dvd_right hp (-3)⟩
  | m + 1 => by
    have ih2 := (dvd_sub_pow_lehmerCompanionInt_of_dvd_c2 c₁ hp m).2
    have heven : lehmerCompanionInt c₁ c₂ (2 * (m + 1) + 2) - c₁ ^ (m + 2) =
        c₁ * (lehmerCompanionInt c₁ c₂ (2 * m + 3) - c₁ ^ (m + 1)) -
          c₂ * lehmerCompanionInt c₁ c₂ (2 * m + 2) := by
      have hrec := lehmerCompanionInt_add_two_of_even c₁ c₂ (n := 2 * m + 2) ⟨m + 1, by omega⟩
      rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 2 by omega, hrec, pow_succ' c₁ (m + 1)]; ring
    have hodd : lehmerCompanionInt c₁ c₂ (2 * (m + 1) + 3) - c₁ ^ (m + 2) =
        (lehmerCompanionInt c₁ c₂ (2 * (m + 1) + 2) - c₁ ^ (m + 2)) -
          c₂ * lehmerCompanionInt c₁ c₂ (2 * m + 3) := by
      have hrec := lehmerCompanionInt_add_two_of_odd c₁ c₂ (n := 2 * m + 3) ⟨m + 1, by omega⟩
      rw [show 2 * (m + 1) + 3 = 2 * m + 3 + 2 by omega, hrec,
        show 2 * (m + 1) + 2 = 2 * m + 3 + 1 by omega]; ring
    have hd1 : p ∣ lehmerCompanionInt c₁ c₂ (2 * (m + 1) + 2) - c₁ ^ (m + 2) :=
      heven ▸ dvd_sub (dvd_mul_of_dvd_right ih2 c₁) (dvd_mul_of_dvd_left hp _)
    exact ⟨hd1, hodd ▸ dvd_sub hd1 (dvd_mul_of_dvd_left hp _)⟩

private lemma coprime_natAbs_of_dvd_sub_pow {c₁ c₂ x : ℤ}
    (hcop : Nat.Coprime c₁.natAbs c₂.natAbs)
    (hsub : ∀ p : ℕ, (p : ℤ) ∣ c₂ → ∃ m : ℕ, (p : ℤ) ∣ x - c₁ ^ m) :
    Nat.Coprime x.natAbs c₂.natAbs := by
  refine Nat.coprime_of_dvd fun p hp hpx hpc2 ↦ ?_
  have hp_int_x : (p : ℤ) ∣ x := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpx)
  have hp_int_c2 : (p : ℤ) ∣ c₂ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpc2)
  obtain ⟨m, hm⟩ := hsub p hp_int_c2
  have hdvd_pow : (p : ℤ) ∣ c₁ ^ m := by
    have h := dvd_sub hp_int_x hm
    rwa [sub_sub_cancel] at h
  have hdvd_c1_nat : p ∣ c₁.natAbs := by
    refine hp.dvd_of_dvd_pow (n := m) ?_
    rw [← Int.natAbs_pow]
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd_pow)
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_c1_nat hpc2)

/-- Whenever $\gcd(|c_1|, |c_2|) = 1$, every positive-index term $\widetilde{u}_k$ ($k \ge 1$) of
`lehmerSeqInt` satisfies $\gcd(|\widetilde{u}_k|, |c_2|) = 1$. -/
theorem coprime_lehmerSeqInt_of_coprime {c₁ c₂ : ℤ}
    (hcop : Nat.Coprime c₁.natAbs c₂.natAbs) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Coprime (lehmerSeqInt c₁ c₂ k).natAbs c₂.natAbs := by
  refine coprime_natAbs_of_dvd_sub_pow hcop fun p hp_int_c2 ↦ ?_
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨m, rfl⟩
  · have hr_pos : 1 ≤ r := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr_pos
    have hk_eq : k = 2 * m + 2 := by omega
    exact ⟨m, hk_eq ▸ (dvd_sub_pow_lehmerSeqInt_of_dvd_c2 c₁ hp_int_c2 m).2⟩
  · exact ⟨m, (dvd_sub_pow_lehmerSeqInt_of_dvd_c2 c₁ hp_int_c2 m).1⟩

/-- Whenever $\gcd(|c_1|, |c_2|) = 1$, every positive-index term $\widetilde{v}_k$ ($k \ge 1$) of
`lehmerCompanionInt` satisfies $\gcd(|\widetilde{v}_k|, |c_2|) = 1$. -/
theorem coprime_lehmerCompanionInt_of_coprime {c₁ c₂ : ℤ}
    (hcop : Nat.Coprime c₁.natAbs c₂.natAbs) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Coprime (lehmerCompanionInt c₁ c₂ k).natAbs c₂.natAbs := by
  by_cases hk1 : k = 1
  · subst hk1; simp
  · refine coprime_natAbs_of_dvd_sub_pow hcop fun p hp_int_c2 ↦ ?_
    rcases Nat.even_or_odd (k - 2) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk_eq : k = 2 * m + 2 := by omega
      exact ⟨m + 1, hk_eq ▸ (dvd_sub_pow_lehmerCompanionInt_of_dvd_c2 c₁ hp_int_c2 m).1⟩
    · have hk_eq : k = 2 * m + 3 := by omega
      exact ⟨m + 1, hk_eq ▸ (dvd_sub_pow_lehmerCompanionInt_of_dvd_c2 c₁ hp_int_c2 m).2⟩

/-- Active witness for `IsLehmerPair.prime_eq_two_of_dvd_lehmerSeqInt_of_dvd_lehmerCompanionInt`:
for the Fibonacci Lehmer pair $(c_1, c_2) = (1, -1)$ at $k = 3$, the prime $p = 2$ divides both
$\widetilde{u}_3 = 2$ and $\widetilde{v}_3 = 4$. -/
theorem two_dvd_lehmerSeqInt_and_companion_fib_three :
    IsLehmerPair fibLehmerZeta fibLehmerEta 1 (-1) ∧ Nat.Prime 2 ∧
      (2 : ℤ) ∣ lehmerSeqInt 1 (-1) 3 ∧ (2 : ℤ) ∣ lehmerCompanionInt 1 (-1) 3 := by
  refine ⟨inferInstance, Nat.prime_two, ?_, ?_⟩
  · rw [lehmerSeqInt_three]; decide
  · rw [lehmerCompanionInt_add_two_of_odd 1 (-1) odd_one, lehmerCompanionInt_two,
      lehmerCompanionInt_one]
    decide

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and every $k \ge 1$,
$\gcd(|\widetilde{u}_k|, |c_2|) = 1$. -/
theorem coprime_lehmerSeqInt_c2 [hP : IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : 1 ≤ k) :
    Nat.Coprime (lehmerSeqInt c₁ c₂ k).natAbs c₂.natAbs :=
  coprime_lehmerSeqInt_of_coprime hP.coprime_c1_c2 hk

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and every $k \ge 1$,
$\gcd(|\widetilde{v}_k|, |c_2|) = 1$. -/
theorem coprime_lehmerCompanionInt_c2 [hP : IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : 1 ≤ k) :
    Nat.Coprime (lehmerCompanionInt c₁ c₂ k).natAbs c₂.natAbs :=
  coprime_lehmerCompanionInt_of_coprime hP.coprime_c1_c2 hk

variable (ζ η) in
/-- Any prime $p$ dividing both $\widetilde{u}_k$ and $\widetilde{v}_k$ for $k \ge 1$ in a Lehmer
pair $(\zeta, \eta, c_1, c_2)$ equals $2$. -/
theorem prime_eq_two_of_dvd_lehmerSeqInt_of_dvd_lehmerCompanionInt
    [IsLehmerPair ζ η c₁ c₂] {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hpu : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k)
    (hpv : (p : ℤ) ∣ lehmerCompanionInt c₁ c₂ k) :
    p = 2 := by
  have hdvd_4c2 : (p : ℤ) ∣ 4 * c₂ ^ k := by
    rcases Nat.even_or_odd k with he | ho
    · rw [← lehmerCompanionInt_sq_sub_of_even ζ η (c₁ := c₁) he]
      exact dvd_sub (dvd_pow hpv two_ne_zero)
        (dvd_mul_of_dvd_right (dvd_pow hpu two_ne_zero) _)
    · rw [← lehmerCompanionInt_sq_sub_of_odd ζ η (c₁ := c₁) ho]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hpv two_ne_zero) _)
        (dvd_mul_of_dvd_right (dvd_pow hpu two_ne_zero) _)
  have hdvd_nat : p ∣ 4 * c₂.natAbs ^ k := by
    have h1 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd_4c2)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  rcases hp.dvd_mul.mp hdvd_nat with hp4 | hpc2_pow
  · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4)
    exact (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one
  · exfalso
    have hpc2 : p ∣ c₂.natAbs := hp.dvd_of_dvd_pow hpc2_pow
    have hpu_nat : p ∣ (lehmerSeqInt c₁ c₂ k).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpu)
    have hcop : Nat.Coprime (lehmerSeqInt c₁ c₂ k).natAbs c₂.natAbs :=
      coprime_lehmerSeqInt_c2 ζ η hk
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu_nat hpc2)

end IsLehmerPair

end LehmerCoprimality

section LehmerMultipleRecurrence

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- Multiple recurrence for the subsequence $w_r = \widetilde{u}_{d r}$ of a Lehmer pair
$(\zeta, \eta, c_1, c_2)$:
$\widetilde{u}_{d(r + 2)} = \beta_d(r) \widetilde{v}_d \widetilde{u}_{d(r + 1)} -
c_2^d \widetilde{u}_{d r}$, where $\beta_d(r) = c_1$ if $d$ and $r$ are both odd, and $1$
otherwise. -/
theorem lehmerSeqInt_mul_add_two [hP : IsLehmerPair ζ η c₁ c₂] (d r : ℕ) :
    lehmerSeqInt c₁ c₂ (d * (r + 2)) =
      (if Odd d ∧ Odd r then c₁ else 1) * lehmerCompanionInt c₁ c₂ d *
          lehmerSeqInt c₁ c₂ (d * (r + 1)) -
        c₂ ^ d * lehmerSeqInt c₁ c₂ (d * r) := by
  apply Int.cast_injective (α := ℂ)
  have hsub : ζ - η ≠ 0 := sub_ne_zero.mpr (zeta_ne_eta c₁ c₂)
  have hadd : ζ + η ≠ 0 := zeta_add_eta_ne_zero c₁ c₂
  have hsq : ζ ^ 2 - η ^ 2 ≠ 0 := sub_ne_zero.mpr (zeta_sq_ne_eta_sq c₁ c₂)
  have hexp1 (z : ℂ) : z ^ (d * (r + 2)) = z ^ (d * r) * (z ^ d) ^ 2 := by
    rw [show d * (r + 2) = d * r + 2 * d by ring, pow_add, pow_mul' z 2 d]
  have hexp2 (z : ℂ) : z ^ (d * (r + 1)) = z ^ (d * r) * z ^ d := by
    rw [show d * (r + 1) = d * r + d by ring, pow_add]
  rcases Nat.even_or_odd d with hd | hd
  · have hcond : ¬ (Odd d ∧ Odd r) := fun h1 ↦ Nat.not_odd_iff_even.mpr hd h1.1
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond]
    push_cast
    rw [cast_lehmerSeqInt ζ η c₁ c₂ (d * (r + 2)), cast_lehmerSeqInt ζ η c₁ c₂ (d * (r + 1)),
      cast_lehmerSeqInt ζ η c₁ c₂ (d * r), cast_lehmerCompanionInt_of_even ζ η c₁ c₂ hd,
      lehmerSeqComplex_of_even _ _ (hd.mul_right (r + 2)),
      lehmerSeqComplex_of_even _ _ (hd.mul_right (r + 1)),
      lehmerSeqComplex_of_even _ _ (hd.mul_right r), hP.c2_eq,
      hexp1 ζ, hexp2 ζ, hexp1 η, hexp2 η, mul_pow]
    generalize ζ ^ (d * r) = ZR, η ^ (d * r) = ER, ζ ^ d = ZD, η ^ d = ED
    field_simp [hsq]; ring
  · rcases Nat.even_or_odd r with hr | hr
    · have hcond : ¬ (Odd d ∧ Odd r) := fun h1 ↦ Nat.not_odd_iff_even.mpr hr h1.2
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond]
      push_cast
      rw [cast_lehmerSeqInt ζ η c₁ c₂ (d * (r + 2)), cast_lehmerSeqInt ζ η c₁ c₂ (d * (r + 1)),
        cast_lehmerSeqInt ζ η c₁ c₂ (d * r), cast_lehmerCompanionInt_of_odd ζ η c₁ c₂ hd,
        lehmerSeqComplex_of_even _ _ (Even.mul_left (hr.add (by decide)) d),
        lehmerSeqComplex_of_odd _ _ (hd.mul hr.add_one),
        lehmerSeqComplex_of_even _ _ (Even.mul_left hr d), hP.c2_eq,
        hexp1 ζ, hexp2 ζ, hexp1 η, hexp2 η, mul_pow]
      generalize ζ ^ (d * r) = ZR, η ^ (d * r) = ER, ζ ^ d = ZD, η ^ d = ED
      field_simp [hsub, hadd, hsq]; ring
    · have hcond : Odd d ∧ Odd r := ⟨hd, hr⟩
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc]
      push_cast
      rw [cast_lehmerSeqInt ζ η c₁ c₂ (d * (r + 2)), cast_lehmerSeqInt ζ η c₁ c₂ (d * (r + 1)),
        cast_lehmerSeqInt ζ η c₁ c₂ (d * r), cast_lehmerCompanionInt_of_odd ζ η c₁ c₂ hd,
        lehmerSeqComplex_of_odd _ _ (hd.mul (hr.add_even (by decide))),
        lehmerSeqComplex_of_even _ _ (Even.mul_left (hr.add_odd odd_one) d),
        lehmerSeqComplex_of_odd _ _ (hd.mul hr), hP.c1_eq, hP.c2_eq,
        hexp1 ζ, hexp2 ζ, hexp1 η, hexp2 η, mul_pow]
      generalize ζ ^ (d * r) = ZR, η ^ (d * r) = ER, ζ ^ d = ZD, η ^ d = ED
      field_simp [hsub, hadd, hsq]; ring

variable (ζ η) in
/-- Divisibility property of the integer Lehmer sequence of a Lehmer pair $(\zeta, \eta, c_1, c_2)$:
if $d \mid k$, then $\widetilde{u}_d \mid \widetilde{u}_k$ in $\mathbb{Z}$. -/
theorem lehmerSeqInt_dvd_of_dvd [IsLehmerPair ζ η c₁ c₂] {d k : ℕ} (hdk : d ∣ k) :
    lehmerSeqInt c₁ c₂ d ∣ lehmerSeqInt c₁ c₂ k := by
  obtain ⟨r, rfl⟩ := hdk
  suffices h : ∀ n : ℕ,
      lehmerSeqInt c₁ c₂ d ∣ lehmerSeqInt c₁ c₂ (d * n) ∧
        lehmerSeqInt c₁ c₂ d ∣ lehmerSeqInt c₁ c₂ (d * (n + 1)) from
    (h r).1
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [lehmerSeqInt_mul_add_two ζ η d n]
    exact dvd_sub (dvd_mul_of_dvd_right ih.2 _) (dvd_mul_of_dvd_right ih.1 _)

end IsLehmerPair

end LehmerMultipleRecurrence

section LehmerOddMultipleBinomial

private lemma sub_pow_two_mul_add_one {R : Type*} [CommRing R] (A B : R) (s : ℕ) :
    (A + B) ^ (2 * s + 1) - (A - B) ^ (2 * s + 1) =
      2 * ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j + 1) : R) * A ^ (2 * (s - j)) * B ^ (2 * j + 1) := by
  have heq : A - B = A + -B := sub_eq_add_neg A B
  rw [heq, add_comm A B, add_comm A (-B), add_pow B A (2 * s + 1), add_pow (-B) A (2 * s + 1),
    ← Finset.sum_sub_distrib, show 2 * s + 1 + 1 = 2 * (s + 1) by omega,
    Finset.sum_range_mul_eq_sum_sum _ 2 (s + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < s + 1 := Finset.mem_range.mp hj
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  rw [(even_two_mul j).neg_pow B, ((even_two_mul j).add_one).neg_pow B,
    show 2 * s + 1 - (2 * j + 1) = 2 * (s - j) by omega]
  ring

private lemma two_pow_odd_mul_sub_pow {z w A S U L : ℂ} {d s : ℕ} (hS : S ≠ 0)
    (hA : A = z ^ d + w ^ d) (hSU : S * U = z ^ d - w ^ d)
    (hL : L = (z ^ (d * (2 * s + 1)) - w ^ (d * (2 * s + 1))) / S) :
    (2 : ℂ) ^ (2 * s) * L =
      ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j + 1) : ℂ) * A ^ (2 * (s - j)) *
          (S ^ 2) ^ j * U ^ (2 * j + 1) := by
  have h2z : 2 * z ^ d = A + S * U := by rw [hA, hSU]; ring
  have h2w : 2 * w ^ d = A - S * U := by rw [hA, hSU]; ring
  have hbin := sub_pow_two_mul_add_one A (S * U) s
  rw [← h2z, ← h2w, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hbin
  have hmul :
      (2 : ℂ) * S * ((2 : ℂ) ^ (2 * s) * L) =
        (2 : ℂ) ^ (2 * s + 1) * (z ^ (d * (2 * s + 1)) - w ^ (d * (2 * s + 1))) := by
    rw [hL, pow_succ' 2 (2 * s), mul_assoc (2 : ℂ) S, ← mul_assoc S, mul_comm S, mul_assoc,
      mul_div_cancel₀ _ hS, ← mul_assoc]
  have hrhs :
      (2 : ℂ) ^ (2 * s + 1) * (z ^ (d * (2 * s + 1)) - w ^ (d * (2 * s + 1))) =
        (2 : ℂ) * S * ∑ j ∈ Finset.range (s + 1),
          ((2 * s + 1).choose (2 * j + 1) : ℂ) * A ^ (2 * (s - j)) *
            (S ^ 2) ^ j * U ^ (2 * j + 1) := by
    calc
      (2 : ℂ) ^ (2 * s + 1) * (z ^ (d * (2 * s + 1)) - w ^ (d * (2 * s + 1)))
        = (2 : ℂ) ^ (2 * s + 1) * z ^ (d * (2 * s + 1)) -
            (2 : ℂ) ^ (2 * s + 1) * w ^ (d * (2 * s + 1)) := by ring
      _ = 2 * ∑ j ∈ Finset.range (s + 1),
            ((2 * s + 1).choose (2 * j + 1) : ℂ) * A ^ (2 * (s - j)) *
              (S * U) ^ (2 * j + 1) := hbin
      _ = (2 : ℂ) * S * ∑ j ∈ Finset.range (s + 1),
            ((2 * s + 1).choose (2 * j + 1) : ℂ) * A ^ (2 * (s - j)) *
              (S ^ 2) ^ j * U ^ (2 * j + 1) := by
          rw [mul_assoc]
          refine congrArg ((2 : ℂ) * ·) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, pow_succ', pow_mul S 2 j]; ring
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hS) (hmul.trans hrhs)

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- Odd-multiple binomial expansion for `lehmerSeqInt` at an even base index $d$ for a Lehmer pair
$(\zeta, \eta, c_1, c_2)$:
$2^{2s} \widetilde{u}_{d(2s + 1)} = \sum_{j = 0}^s \binom{2s + 1}{2j + 1}
\widetilde{v}_d^{2(s - j)} (c_1 (c_1 - 4 c_2))^j \widetilde{u}_d^{2j + 1}$. -/
theorem two_pow_mul_lehmerSeqInt_mul_odd_of_even [hP : IsLehmerPair ζ η c₁ c₂]
    {d : ℕ} (hd : Even d) (s : ℕ) :
    (2 : ℤ) ^ (2 * s) * lehmerSeqInt c₁ c₂ (d * (2 * s + 1)) =
      ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j + 1) : ℤ) *
          lehmerCompanionInt c₁ c₂ d ^ (2 * (s - j)) *
          (c₁ * (c₁ - 4 * c₂)) ^ j *
          lehmerSeqInt c₁ c₂ d ^ (2 * j + 1) := by
  apply Int.cast_injective (α := ℂ); push_cast
  have hsq : ζ ^ 2 - η ^ 2 ≠ 0 := sub_ne_zero.mpr (zeta_sq_ne_eta_sq c₁ c₂)
  have hS_sq : (ζ ^ 2 - η ^ 2) ^ 2 = (c₁ : ℂ) * ((c₁ : ℂ) - 4 * (c₂ : ℂ)) := by
    rw [hP.c1_eq, hP.c2_eq]; ring
  have hSU : (ζ ^ 2 - η ^ 2) * (lehmerSeqInt c₁ c₂ d : ℂ) = ζ ^ d - η ^ d := by
    rw [cast_lehmerSeqInt ζ η c₁ c₂ d, lehmerSeqComplex_of_even _ _ hd]
    exact mul_div_cancel₀ _ hsq
  have hL : (lehmerSeqInt c₁ c₂ (d * (2 * s + 1)) : ℂ) =
      (ζ ^ (d * (2 * s + 1)) - η ^ (d * (2 * s + 1))) / (ζ ^ 2 - η ^ 2) := by
    rw [cast_lehmerSeqInt ζ η c₁ c₂ (d * (2 * s + 1)),
      lehmerSeqComplex_of_even _ _ (hd.mul_right (2 * s + 1))]
  rw [two_pow_odd_mul_sub_pow hsq (cast_lehmerCompanionInt_of_even ζ η c₁ c₂ hd) hSU hL]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hS_sq]

variable (ζ η) in
/-- Odd-multiple binomial expansion for `lehmerSeqInt` at an odd base index $d$ for a Lehmer pair
$(\zeta, \eta, c_1, c_2)$:
$2^{2s} \widetilde{u}_{d(2s + 1)} = \sum_{j = 0}^s \binom{2s + 1}{2j + 1}
c_1^{s - j} \widetilde{v}_d^{2(s - j)} (c_1 - 4 c_2)^j \widetilde{u}_d^{2j + 1}$. -/
theorem two_pow_mul_lehmerSeqInt_mul_odd_of_odd [hP : IsLehmerPair ζ η c₁ c₂]
    {d : ℕ} (hd : Odd d) (s : ℕ) :
    (2 : ℤ) ^ (2 * s) * lehmerSeqInt c₁ c₂ (d * (2 * s + 1)) =
      ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j + 1) : ℤ) *
          c₁ ^ (s - j) * lehmerCompanionInt c₁ c₂ d ^ (2 * (s - j)) *
          (c₁ - 4 * c₂) ^ j *
          lehmerSeqInt c₁ c₂ d ^ (2 * j + 1) := by
  apply Int.cast_injective (α := ℂ); push_cast
  have hsub : ζ - η ≠ 0 := sub_ne_zero.mpr (zeta_ne_eta c₁ c₂)
  have hadd : ζ + η ≠ 0 := zeta_add_eta_ne_zero c₁ c₂
  have hδ_sq : (ζ - η) ^ 2 = (c₁ : ℂ) - 4 * (c₂ : ℂ) := by
    rw [hP.c1_eq, hP.c2_eq]; ring
  have hA : (ζ + η) * (lehmerCompanionInt c₁ c₂ d : ℂ) = ζ ^ d + η ^ d := by
    rw [cast_lehmerCompanionInt_of_odd ζ η c₁ c₂ hd]
    exact mul_div_cancel₀ _ hadd
  have hSU : (ζ - η) * (lehmerSeqInt c₁ c₂ d : ℂ) = ζ ^ d - η ^ d := by
    rw [cast_lehmerSeqInt ζ η c₁ c₂ d, lehmerSeqComplex_of_odd _ _ hd]
    exact mul_div_cancel₀ _ hsub
  have hL : (lehmerSeqInt c₁ c₂ (d * (2 * s + 1)) : ℂ) =
      (ζ ^ (d * (2 * s + 1)) - η ^ (d * (2 * s + 1))) / (ζ - η) := by
    rw [cast_lehmerSeqInt ζ η c₁ c₂ (d * (2 * s + 1)),
      lehmerSeqComplex_of_odd _ _ (hd.mul ⟨s, rfl⟩)]
  rw [two_pow_odd_mul_sub_pow hsub hA hSU hL]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, pow_mul (ζ + η) 2 (s - j), hP.add_sq_eq, hδ_sq]; ring

end IsLehmerPair

end LehmerOddMultipleBinomial

section LehmerStrongDivisibility

private lemma int_gcd_eq_of_linear {u v q c r : ℤ} (heq : u = q * v + c * r)
    (hcop : Nat.Coprime v.natAbs c.natAbs) :
    Int.gcd u v = Int.gcd r v := by
  refine Nat.dvd_antisymm ?_ ?_
  · have h1 : (Int.gcd u v : ℤ) ∣ u - q * v :=
      dvd_sub (Int.gcd_dvd_left u v) (dvd_mul_of_dvd_right (Int.gcd_dvd_right u v) q)
    have h2 : (Int.gcd u v : ℤ) ∣ c * r := by
      have hsub : u - q * v = c * r := by linarith
      rwa [hsub] at h1
    have h2_nat : Int.gcd u v ∣ c.natAbs * r.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h2)
    have hg_dvd_v : Int.gcd u v ∣ v.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Int.gcd_dvd_right u v))
    have hg_cop_c : Nat.Coprime (Int.gcd u v) c.natAbs := hcop.coprime_dvd_left hg_dvd_v
    rw [Int.gcd_def]
    exact Nat.dvd_gcd (hg_cop_c.dvd_of_dvd_mul_left h2_nat) hg_dvd_v
  · have h1 : (Int.gcd r v : ℤ) ∣ q * v + c * r :=
      dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_right r v) q)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left r v) c)
    rw [← heq] at h1
    have h1_nat : Int.gcd r v ∣ u.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h1)
    have h2_nat : Int.gcd r v ∣ v.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Int.gcd_dvd_right r v))
    rw [Int.gcd_def]
    exact Nat.dvd_gcd h1_nat h2_nat

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- Strong divisibility for the integer Lehmer sequence of a Lehmer pair $(\zeta, \eta, c_1, c_2)$:
$\gcd(\widetilde{u}_k, \widetilde{u}_h) = |\widetilde{u}_{\gcd(k, h)}|$ for all $k, h \ge 0$. -/
theorem gcd_lehmerSeqInt [IsLehmerPair ζ η c₁ c₂] (k h : ℕ) :
    Int.gcd (lehmerSeqInt c₁ c₂ k) (lehmerSeqInt c₁ c₂ h) =
      (lehmerSeqInt c₁ c₂ (Nat.gcd k h)).natAbs := by
  suffices hmain : ∀ s : ℕ, ∀ a b : ℕ, a + b = s →
      Int.gcd (lehmerSeqInt c₁ c₂ a) (lehmerSeqInt c₁ c₂ b) =
        (lehmerSeqInt c₁ c₂ (Nat.gcd a b)).natAbs from
    hmain (k + h) k h rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hab
    have step : ∀ x y : ℕ, x + y = s → y < x →
        Int.gcd (lehmerSeqInt c₁ c₂ x) (lehmerSeqInt c₁ c₂ y) =
          (lehmerSeqInt c₁ c₂ (Nat.gcd x y)).natAbs := by
      intro x y hxy hlt
      by_cases hy0 : y = 0
      · subst hy0; simp [Int.gcd_def]
      · have hy_pos : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hy0
        by_cases h2y : 2 * y ≤ x
        · set r : ℕ := x - 2 * y
          have hx_eq : x = 2 * y + r := by omega
          have hlin : lehmerSeqInt c₁ c₂ x =
              ((if Even y ∧ Odd r then c₁ else 1) * lehmerCompanionInt c₁ c₂ (y + r)) *
                lehmerSeqInt c₁ c₂ y +
              c₂ ^ y * lehmerSeqInt c₁ c₂ r := by
            rw [hx_eq, lehmerSeqInt_two_mul_add ζ η y r]
          have hcop : Nat.Coprime (lehmerSeqInt c₁ c₂ y).natAbs (c₂ ^ y).natAbs := by
            rw [Int.natAbs_pow]
            exact (coprime_lehmerSeqInt_c2 ζ η hy_pos).pow_right y
          have hgcd_idx : Nat.gcd x y = Nat.gcd r y := by
            rw [hx_eq, show 2 * y + r = y * 2 + r by omega, Nat.gcd_mul_left_add_left]
          rw [int_gcd_eq_of_linear hlin hcop, ih (r + y) (by omega) r y rfl, hgcd_idx]
        · set r : ℕ := 2 * y - x
          have hr_le : r ≤ y := by omega
          have hx_eq : x = 2 * y - r := by omega
          have hlin : lehmerSeqInt c₁ c₂ x =
              ((if Even y ∧ Odd r then c₁ else 1) * lehmerCompanionInt c₁ c₂ (y - r)) *
                lehmerSeqInt c₁ c₂ y +
              (-(c₂ ^ (y - r))) * lehmerSeqInt c₁ c₂ r := by
            rw [hx_eq, lehmerSeqInt_two_mul_sub ζ η hr_le]; ring
          have hcop :
              Nat.Coprime (lehmerSeqInt c₁ c₂ y).natAbs (-(c₂ ^ (y - r))).natAbs := by
            rw [Int.natAbs_neg, Int.natAbs_pow]
            exact (coprime_lehmerSeqInt_c2 ζ η hy_pos).pow_right (y - r)
          have hgcd_idx : Nat.gcd x y = Nat.gcd r y := by
            rw [hx_eq]
            refine Nat.dvd_antisymm ?_ ?_
            · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
              have h1 : Nat.gcd (2 * y - r) y ∣ 2 * y :=
                dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
              have hsub := Nat.dvd_sub h1 (Nat.gcd_dvd_left (2 * y - r) y)
              rwa [show 2 * y - (2 * y - r) = r by omega] at hsub
            · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
              have h1 : Nat.gcd r y ∣ 2 * y :=
                dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
              exact Nat.dvd_sub h1 (Nat.gcd_dvd_left _ _)
          rw [int_gcd_eq_of_linear hlin hcop, ih (r + y) (by omega) r y rfl, hgcd_idx]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · rw [Int.gcd_comm, Nat.gcd_comm]
      exact step b a (by omega) hlt
    · simp
    · exact step a b hab hgt

variable (ζ η) in
/-- Whenever $\gcd(k, h) = 1$, the integer Lehmer terms $\widetilde{u}_k$ and $\widetilde{u}_h$ of
a Lehmer pair $(\zeta, \eta, c_1, c_2)$ are coprime in absolute value. -/
theorem coprime_lehmerSeqInt_of_coprime_index [IsLehmerPair ζ η c₁ c₂] {k h : ℕ}
    (hkh : Nat.Coprime k h) :
    Nat.Coprime (lehmerSeqInt c₁ c₂ k).natAbs (lehmerSeqInt c₁ c₂ h).natAbs := by
  rw [Nat.Coprime, ← Int.gcd_def, gcd_lehmerSeqInt ζ η k h, hkh.gcd_eq_one,
    lehmerSeqInt_one, Int.natAbs_one]

end IsLehmerPair

end LehmerStrongDivisibility
