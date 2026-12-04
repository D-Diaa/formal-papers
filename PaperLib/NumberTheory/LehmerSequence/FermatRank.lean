module

public import PaperLib.NumberTheory.LehmerSequence.RankOfAppearance

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Fermat Classification of the Rank of Appearance at Odd Primes

This module establishes the Fermat rank law and prime-divisor upper bound for the rank of
appearance $\varrho(p)$ of an integer Lehmer sequence $(\widetilde{u}_k)_{k \ge 0}$ associated to a
Lehmer pair $(\zeta, \eta, c_1, c_2)$ at odd primes $p$ coprime to $|c_2|$:

1. **Odd-index companion binomial expansion and Cassini-type identity**: for every $s \ge 0$,
   $2^{2s} \widetilde{v}_{2s + 1} = \sum_{j = 0}^s \binom{2s + 1}{2j} c_1^{s - j}
   (c_1 - 4 c_2)^j$, and for every odd index $k$,
   $4 c_2 \widetilde{u}_{k + 1} \widetilde{u}_{k - 1} = \widetilde{u}_k^2 - \widetilde{v}_k^2$.
2. **Prime-index congruences**: for every odd prime $p \ne 2$, reducing the odd-index binomial
   expansions modulo $p$ via Fermat's little theorem gives
   $\widetilde{u}_p \equiv (c_1 - 4 c_2)^{(p - 1) / 2} \pmod{p}$ and
   $\widetilde{v}_p \equiv c_1^{(p - 1) / 2} \pmod{p}$.
3. **Fermat classification and prime-divisor bound**: for every odd prime $p \ne 2$ with
   $\gcd(p, |c_2|) = 1$, distinguishing divisibility of $c_1 - 4 c_2$ and $c_1$ by $p$ shows that
   $\varrho(p) = p$, $\varrho(p) = 2 p$, $\varrho(p) \mid p - 1$, or $\varrho(p) \mid p + 1$;
   consequently every prime divisor $q$ of $\varrho(p)$ satisfies $q \le p$.

## Main declarations

* `IsLehmerPair.two_pow_mul_lehmerCompanionInt_odd`,
  `IsLehmerPair.four_mul_c2_mul_lehmerSeqInt_succ_mul_pred_of_odd`: odd-index binomial expansion
  for `lehmerCompanionInt` and odd-index Cassini-type identity relating $\widetilde{u}_{k + 1}
  \widetilde{u}_{k - 1}$ to $\widetilde{u}_k^2 - \widetilde{v}_k^2$.
* `IsLehmerPair.dvd_lehmerSeqInt_prime_sub_disc_pow`,
  `IsLehmerPair.dvd_lehmerCompanionInt_prime_sub_c1_pow`: prime-index congruences modulo any odd
  prime $p \ne 2$ for $\widetilde{u}_p$ and $\widetilde{v}_p$.
* `IsLehmerPair.lehmerRank_eq_self_of_dvd_disc`,
  `IsLehmerPair.lehmerRank_eq_two_mul_of_not_dvd_disc_of_dvd_c1`,
  `IsLehmerPair.lehmerRank_dvd_sub_one_or_add_one`: explicit branch evaluations of `lehmerRank`
  at odd primes coprime to $|c_2|$.
* `IsLehmerPair.lehmerRank_odd_prime_cases`, `IsLehmerPair.prime_le_of_dvd_lehmerRank`: four-way
  Fermat classification of $\varrho(p)$ and the upper bound $q \le p$ on prime divisors of
  $\varrho(p)$.
-/

@[expose] public section

section LehmerCompanionOddBinomialAndCassini

private lemma add_pow_two_mul_add_one {R : Type*} [CommRing R] (A B : R) (s : ℕ) :
    (A + B) ^ (2 * s + 1) + (A - B) ^ (2 * s + 1) =
      2 * ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j) : R) * A ^ (2 * (s - j) + 1) * B ^ (2 * j) := by
  have heq : A - B = A + -B := sub_eq_add_neg A B
  rw [heq, add_comm A B, add_comm A (-B), add_pow B A (2 * s + 1), add_pow (-B) A (2 * s + 1),
    ← Finset.sum_add_distrib, show 2 * s + 1 + 1 = 2 * (s + 1) by omega,
    Finset.sum_range_mul_eq_sum_sum _ 2 (s + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < s + 1 := Finset.mem_range.mp hj
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  rw [(even_two_mul j).neg_pow B, ((even_two_mul j).add_one).neg_pow B,
    show 2 * s + 1 - 2 * j = 2 * (s - j) + 1 by omega]
  ring

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- Odd-index binomial expansion for `lehmerCompanionInt` of a Lehmer pair
$(\zeta, \eta, c_1, c_2)$:
$2^{2s} \widetilde{v}_{2s + 1} = \sum_{j = 0}^s \binom{2s + 1}{2j} c_1^{s - j}
(c_1 - 4 c_2)^j$. -/
theorem two_pow_mul_lehmerCompanionInt_odd [hP : IsLehmerPair ζ η c₁ c₂] (s : ℕ) :
    (2 : ℤ) ^ (2 * s) * lehmerCompanionInt c₁ c₂ (2 * s + 1) =
      ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j) : ℤ) * c₁ ^ (s - j) * (c₁ - 4 * c₂) ^ j := by
  apply Int.cast_injective (α := ℂ)
  push_cast
  have hadd : ζ + η ≠ 0 := zeta_add_eta_ne_zero c₁ c₂
  have hδ_sq : (ζ - η) ^ 2 = (c₁ : ℂ) - 4 * (c₂ : ℂ) := by
    rw [hP.c1_eq, hP.c2_eq]; ring
  have h2z : 2 * ζ = (ζ + η) + (ζ - η) := by ring
  have h2e : 2 * η = (ζ + η) - (ζ - η) := by ring
  have hbin := add_pow_two_mul_add_one (ζ + η) (ζ - η) s
  rw [← h2z, ← h2e, mul_pow, mul_pow] at hbin
  have hlhs :
      (2 : ℂ) * (ζ + η) * ((2 : ℂ) ^ (2 * s) * (lehmerCompanionInt c₁ c₂ (2 * s + 1) : ℂ)) =
        (2 : ℂ) ^ (2 * s + 1) * ζ ^ (2 * s + 1) +
          (2 : ℂ) ^ (2 * s + 1) * η ^ (2 * s + 1) := by
    rw [cast_lehmerCompanionInt_of_odd ζ η c₁ c₂ ⟨s, rfl⟩, pow_succ' 2 (2 * s),
      mul_assoc (2 : ℂ) (ζ + η), ← mul_assoc (ζ + η), mul_comm (ζ + η), mul_assoc,
      mul_div_cancel₀ _ hadd]
    ring
  have hrhs :
      (2 : ℂ) ^ (2 * s + 1) * ζ ^ (2 * s + 1) +
          (2 : ℂ) ^ (2 * s + 1) * η ^ (2 * s + 1) =
        (2 : ℂ) * (ζ + η) * ∑ j ∈ Finset.range (s + 1),
          ((2 * s + 1).choose (2 * j) : ℂ) * (c₁ : ℂ) ^ (s - j) *
            ((c₁ : ℂ) - 4 * (c₂ : ℂ)) ^ j := by
    rw [hbin, mul_assoc]
    refine congrArg ((2 : ℂ) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, pow_mul (ζ + η) 2 (s - j), pow_mul (ζ - η) 2 j, hP.add_sq_eq, hδ_sq]
    ring
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hadd) (hlhs.trans hrhs)

variable (ζ η) in
/-- Odd-index Cassini-type identity for a Lehmer pair $(\zeta, \eta, c_1, c_2)$: for every odd
index $k$ (so $k \ge 1$), $4 c_2 \widetilde{u}_{k + 1} \widetilde{u}_{k - 1} =
\widetilde{u}_k^2 - \widetilde{v}_k^2$. -/
theorem four_mul_c2_mul_lehmerSeqInt_succ_mul_pred_of_odd [hP : IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : Odd k) :
    4 * c₂ * lehmerSeqInt c₁ c₂ (k + 1) * lehmerSeqInt c₁ c₂ (k - 1) =
      lehmerSeqInt c₁ c₂ k ^ 2 - lehmerCompanionInt c₁ c₂ k ^ 2 := by
  obtain ⟨m, rfl⟩ := hk
  apply Int.cast_injective (α := ℂ)
  push_cast
  have hsub : ζ - η ≠ 0 := sub_ne_zero.mpr (zeta_ne_eta c₁ c₂)
  have hadd : ζ + η ≠ 0 := zeta_add_eta_ne_zero c₁ c₂
  have hsq : ζ ^ 2 - η ^ 2 ≠ 0 := sub_ne_zero.mpr (zeta_sq_ne_eta_sq c₁ c₂)
  have hk_add : 2 * m + 1 + 1 = 2 * m + 2 := by omega
  rw [hk_add, cast_lehmerSeqInt ζ η c₁ c₂ (2 * m + 2),
    cast_lehmerSeqInt ζ η c₁ c₂ (2 * m), cast_lehmerSeqInt ζ η c₁ c₂ (2 * m + 1),
    cast_lehmerCompanionInt_of_odd ζ η c₁ c₂ ⟨m, rfl⟩,
    lehmerSeqComplex_of_even _ _ ⟨m + 1, by omega⟩,
    lehmerSeqComplex_of_even _ _ (even_two_mul m),
    lehmerSeqComplex_of_odd _ _ ⟨m, rfl⟩, ← hP.mul_eq,
    pow_add ζ (2 * m) 2, pow_add η (2 * m) 2,
    pow_succ ζ (2 * m), pow_succ η (2 * m)]
  generalize ζ ^ (2 * m) = ZM, η ^ (2 * m) = EM
  field_simp [hsub, hadd, hsq]
  ring

end IsLehmerPair

end LehmerCompanionOddBinomialAndCassini

section LehmerPrimeCongruences

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- Prime-index congruence for `lehmerSeqInt` of a Lehmer pair $(\zeta, \eta, c_1, c_2)$ at any
odd prime $p$: $(p : \mathbb{Z}) \mid \widetilde{u}_p - (c_1 - 4 c_2)^{(p - 1) / 2}$. -/
theorem dvd_lehmerSeqInt_prime_sub_disc_pow [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) :
    (p : ℤ) ∣ lehmerSeqInt c₁ c₂ p - (c₁ - 4 * c₂) ^ ((p - 1) / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  set s : ℕ := (p - 1) / 2
  have hp_eq : 2 * s + 1 = p := by obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp_odd; omega
  have hbin := two_pow_mul_lehmerSeqInt_mul_odd_of_odd ζ η
    (c₁ := c₁) (c₂ := c₂) (d := 1) odd_one s
  rw [one_mul, hp_eq, lehmerCompanionInt_one, lehmerSeqInt_one] at hbin
  simp only [one_pow, mul_one] at hbin
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp ?_
  have hcast := congrArg (Int.cast (R := ZMod p)) hbin
  push_cast at hcast ⊢
  have h2pow : (2 : ZMod p) ^ (2 * s) = 1 := by
    rw [show 2 * s = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one
      (Ring.two_ne_zero (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n]))
  rw [h2pow, one_mul, Finset.sum_range_succ] at hcast
  rw [hcast]
  have hinit : ∑ x ∈ Finset.range s,
      (p.choose (2 * x + 1) : ZMod p) * (c₁ : ZMod p) ^ (s - x) *
        ((c₁ : ZMod p) - 4 * (c₂ : ZMod p)) ^ x = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hlt : j < s := Finset.mem_range.mp hj
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (by omega) (by omega))]
    ring
  rw [hinit, zero_add, hp_eq, Nat.choose_self, Nat.sub_self]
  ring

variable (ζ η) in
/-- Prime-index congruence for `lehmerCompanionInt` of a Lehmer pair $(\zeta, \eta, c_1, c_2)$ at
any odd prime $p$: $(p : \mathbb{Z}) \mid \widetilde{v}_p - c_1^{(p - 1) / 2}$. -/
theorem dvd_lehmerCompanionInt_prime_sub_c1_pow [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) :
    (p : ℤ) ∣ lehmerCompanionInt c₁ c₂ p - c₁ ^ ((p - 1) / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  set s : ℕ := (p - 1) / 2
  have hp_eq : 2 * s + 1 = p := by obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp_odd; omega
  have hbin := two_pow_mul_lehmerCompanionInt_odd ζ η (c₁ := c₁) (c₂ := c₂) s
  rw [hp_eq] at hbin
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp ?_
  have hcast := congrArg (Int.cast (R := ZMod p)) hbin
  push_cast at hcast ⊢
  have h2pow : (2 : ZMod p) ^ (2 * s) = 1 := by
    rw [show 2 * s = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one
      (Ring.two_ne_zero (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n]))
  rw [h2pow, one_mul, Finset.sum_range_succ'] at hcast
  rw [hcast]
  have htail : ∑ k ∈ Finset.range s,
      (p.choose (2 * (k + 1)) : ZMod p) * (c₁ : ZMod p) ^ (s - (k + 1)) *
        ((c₁ : ZMod p) - 4 * (c₂ : ZMod p)) ^ (k + 1) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hlt : j < s := Finset.mem_range.mp hj
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (by omega) (by omega))]
    ring
  rw [htail, zero_add, mul_zero, Nat.choose_zero_right, Nat.sub_zero]
  ring

end IsLehmerPair

end LehmerPrimeCongruences

section LehmerFermatRank

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- For a Lehmer pair $(\zeta, \eta, c_1, c_2)$ and any odd prime $p$ coprime to $|c_2|$ that
divides the discriminant $c_1 - 4 c_2$, the rank of appearance satisfies $\varrho(p) = p$. -/
theorem lehmerRank_eq_self_of_dvd_disc [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hpc2 : Nat.Coprime p c₂.natAbs)
    (hdisc : (p : ℤ) ∣ c₁ - 4 * c₂) :
    lehmerRank c₁ c₂ p = p := by
  have hp_two : 2 ≤ p := hp.two_le
  have hs_ne : (p - 1) / 2 ≠ 0 := by omega
  have hdvd_up : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ p := by
    have h := dvd_add
      (dvd_lehmerSeqInt_prime_sub_disc_pow ζ η (c₁ := c₁) (c₂ := c₂) hp hp_odd)
      (dvd_pow hdisc hs_ne)
    rwa [sub_add_cancel] at h
  have hr_dvd : lehmerRank c₁ c₂ p ∣ p :=
    ((dvd_lehmerSeqInt_iff ζ η hp.one_lt.le hp.one_lt.le).mp hdvd_up).2
  have hr3 : 3 ≤ lehmerRank c₁ c₂ p := three_le_lehmerRank_of_prime c₁ hp hpc2
  exact (Nat.dvd_prime hp).mp hr_dvd |>.resolve_left (by omega)

variable (ζ η) in
/-- For a Lehmer pair $(\zeta, \eta, c_1, c_2)$ and any odd prime $p$ coprime to $|c_2|$ with
$(p : \mathbb{Z}) \nmid c_1 - 4 c_2$ and $(p : \mathbb{Z}) \mid c_1$, the rank of appearance
satisfies $\varrho(p) = 2 p$. -/
theorem lehmerRank_eq_two_mul_of_not_dvd_disc_of_dvd_c1 [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hpc2 : Nat.Coprime p c₂.natAbs)
    (hndisc : ¬ (p : ℤ) ∣ c₁ - 4 * c₂) (hc1 : (p : ℤ) ∣ c₁) :
    lehmerRank c₁ c₂ p = 2 * p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_two : 2 ≤ p := hp.two_le
  have hs_ne : (p - 1) / 2 ≠ 0 := by omega
  have hdvd_vp : (p : ℤ) ∣ lehmerCompanionInt c₁ c₂ p := by
    have h := dvd_add
      (dvd_lehmerCompanionInt_prime_sub_c1_pow ζ η (c₁ := c₁) (c₂ := c₂) hp hp_odd)
      (dvd_pow hc1 hs_ne)
    rwa [sub_add_cancel] at h
  have hdvd_u2p : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ (2 * p) := by
    rw [lehmerSeqInt_two_mul ζ η p]
    exact dvd_mul_of_dvd_right hdvd_vp _
  have hr_dvd_2p : lehmerRank c₁ c₂ p ∣ 2 * p :=
    ((dvd_lehmerSeqInt_iff ζ η hp.one_lt.le (by omega)).mp hdvd_u2p).2
  have hnot_dvd_up : ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ p := by
    intro hdup
    have hdvd_pow : (p : ℤ) ∣ (c₁ - 4 * c₂) ^ ((p - 1) / 2) := by
      have h := dvd_sub hdup
        (dvd_lehmerSeqInt_prime_sub_disc_pow ζ η (c₁ := c₁) (c₂ := c₂) hp hp_odd)
      rwa [sub_sub_cancel] at h
    have hz0 : (((c₁ - 4 * c₂) ^ ((p - 1) / 2) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_pow
    rw [Int.cast_pow, pow_eq_zero_iff hs_ne] at hz0
    exact hndisc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz0)
  have hr_ndvd_p : ¬ lehmerRank c₁ c₂ p ∣ p := fun hrd ↦
    hnot_dvd_up ((dvd_lehmerSeqInt_iff ζ η hp.one_lt.le hp.one_lt.le).mpr ⟨hpc2, hrd⟩)
  have hr3 : 3 ≤ lehmerRank c₁ c₂ p := three_le_lehmerRank_of_prime c₁ hp hpc2
  by_cases h2r : 2 ∣ lehmerRank c₁ c₂ p
  · obtain ⟨m, hm⟩ := h2r
    have hmp : m ∣ p := (Nat.mul_dvd_mul_iff_left zero_lt_two).mp (hm ▸ hr_dvd_2p)
    rcases (Nat.dvd_prime hp).mp hmp with rfl | rfl
    · omega
    · exact hm
  · exact absurd
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h2r).symm.dvd_of_dvd_mul_left hr_dvd_2p)
      hr_ndvd_p

variable (ζ η) in
/-- For a Lehmer pair $(\zeta, \eta, c_1, c_2)$ and any odd prime $p$ coprime to $|c_2|$ that
divides neither $c_1 - 4 c_2$ nor $c_1$, the rank of appearance $\varrho(p)$ divides $p - 1$ or
$p + 1$. -/
theorem lehmerRank_dvd_sub_one_or_add_one [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hpc2 : Nat.Coprime p c₂.natAbs)
    (hndisc : ¬ (p : ℤ) ∣ c₁ - 4 * c₂) (hnc1 : ¬ (p : ℤ) ∣ c₁) :
    lehmerRank c₁ c₂ p ∣ p - 1 ∨ lehmerRank c₁ c₂ p ∣ p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set s : ℕ := (p - 1) / 2
  have hp_eq : 2 * s + 1 = p := by obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp_odd; omega
  have hs2 : 2 * s = p - 1 := by omega
  have hp_two : 2 ≤ p := hp.two_le
  have hdisc_ne : ((c₁ - 4 * c₂ : ℤ) : ZMod p) ≠ 0 := fun h0 ↦
    hndisc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hc1_ne : (c₁ : ZMod p) ≠ 0 := fun h0 ↦
    hnc1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hc2_ne : (c₂ : ZMod p) ≠ 0 := by
    intro h0
    have hpc2_int : (p : ℤ) ∣ c₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
    have hpc2_nat : p ∣ c₂.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpc2_int)
    exact hp.not_dvd_one (hpc2.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpc2_nat)
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = (2 : ZMod p) ^ 2 by ring]
    exact pow_ne_zero 2 (Ring.two_ne_zero (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n]))
  have hu_mod : (lehmerSeqInt c₁ c₂ p : ZMod p) = ((c₁ - 4 * c₂ : ℤ) : ZMod p) ^ s := by
    simpa only [Int.cast_pow] using
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr
        (dvd_lehmerSeqInt_prime_sub_disc_pow ζ η (c₁ := c₁) (c₂ := c₂) hp hp_odd)).symm
  have hv_mod : (lehmerCompanionInt c₁ c₂ p : ZMod p) = (c₁ : ZMod p) ^ s := by
    simpa only [Int.cast_pow] using
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr
        (dvd_lehmerCompanionInt_prime_sub_c1_pow ζ η (c₁ := c₁) (c₂ := c₂) hp hp_odd)).symm
  have hu_sq : (lehmerSeqInt c₁ c₂ p : ZMod p) ^ 2 = 1 := by
    rw [hu_mod, ← pow_mul, mul_comm s 2, hs2]
    exact ZMod.pow_card_sub_one_eq_one hdisc_ne
  have hv_sq : (lehmerCompanionInt c₁ c₂ p : ZMod p) ^ 2 = 1 := by
    rw [hv_mod, ← pow_mul, mul_comm s 2, hs2]
    exact ZMod.pow_card_sub_one_eq_one hc1_ne
  have hcass := congrArg (Int.cast (R := ZMod p))
    (four_mul_c2_mul_lehmerSeqInt_succ_mul_pred_of_odd ζ η (c₁ := c₁) (c₂ := c₂) ⟨s, hp_eq.symm⟩)
  push_cast at hcass
  rw [hu_sq, hv_sq, sub_self] at hcass
  have hprod0 :
      (lehmerSeqInt c₁ c₂ (p + 1) : ZMod p) * (lehmerSeqInt c₁ c₂ (p - 1) : ZMod p) = 0 := by
    have h4c2_ne : (4 : ZMod p) * (c₂ : ZMod p) ≠ 0 := mul_ne_zero h4_ne hc2_ne
    exact (mul_eq_zero.mp (by rwa [mul_assoc] at hcass)).resolve_left h4c2_ne
  rcases mul_eq_zero.mp hprod0 with hsucc0 | hpred0
  · have hdvd : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ (p + 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsucc0
    exact Or.inr (((dvd_lehmerSeqInt_iff ζ η hp.one_lt.le (by omega)).mp hdvd).2)
  · have hdvd : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ (p - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hpred0
    exact Or.inl (((dvd_lehmerSeqInt_iff ζ η hp.one_lt.le (by omega)).mp hdvd).2)

variable (ζ η) in
/-- Fermat classification of the rank of appearance at odd primes for a Lehmer pair
$(\zeta, \eta, c_1, c_2)$: for every odd prime $p$ coprime to $|c_2|$, one of the four conditions
$\varrho(p) = p$, $\varrho(p) = 2 p$, $\varrho(p) \mid p - 1$, or $\varrho(p) \mid p + 1$ holds. -/
theorem lehmerRank_odd_prime_cases [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hpc2 : Nat.Coprime p c₂.natAbs) :
    lehmerRank c₁ c₂ p = p ∨ lehmerRank c₁ c₂ p = 2 * p ∨
      lehmerRank c₁ c₂ p ∣ p - 1 ∨ lehmerRank c₁ c₂ p ∣ p + 1 := by
  by_cases hdisc : (p : ℤ) ∣ c₁ - 4 * c₂
  · exact Or.inl (lehmerRank_eq_self_of_dvd_disc ζ η hp hp_odd hpc2 hdisc)
  · by_cases hc1 : (p : ℤ) ∣ c₁
    · exact Or.inr (Or.inl
        (lehmerRank_eq_two_mul_of_not_dvd_disc_of_dvd_c1 ζ η hp hp_odd hpc2 hdisc hc1))
    · exact Or.inr (Or.inr
        (lehmerRank_dvd_sub_one_or_add_one ζ η hp hp_odd hpc2 hdisc hc1))

variable (ζ η) in
/-- For a Lehmer pair $(\zeta, \eta, c_1, c_2)$ and any odd prime $p$ coprime to $|c_2|$, every
prime divisor $q$ of $\varrho(p)$ satisfies $q \le p$. -/
theorem prime_le_of_dvd_lehmerRank [IsLehmerPair ζ η c₁ c₂]
    {p q : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hpc2 : Nat.Coprime p c₂.natAbs)
    (hq : q.Prime) (hdvd : q ∣ lehmerRank c₁ c₂ p) :
    q ≤ p := by
  have hp_two : 2 ≤ p := hp.two_le
  rcases lehmerRank_odd_prime_cases ζ η (c₁ := c₁) hp hp_odd hpc2 with hr | hr | hr | hr
  · exact Nat.le_of_dvd hp.pos (hr ▸ hdvd)
  · rcases hq.dvd_mul.mp (hr ▸ hdvd) with hq2 | hqp
    · have hle2 : q ≤ 2 := Nat.le_of_dvd zero_lt_two hq2
      omega
    · exact Nat.le_of_dvd hp.pos hqp
  · have hle : q ≤ p - 1 := Nat.le_of_dvd (by omega) (dvd_trans hdvd hr)
    omega
  · have hqp1 : q ∣ p + 1 := dvd_trans hdvd hr
    have hle : q ≤ p + 1 := Nat.le_of_dvd (by omega) hqp1
    have hne : q ≠ p + 1 := by
      intro hq_eq
      have ⟨m, hm⟩ := hp.odd_of_ne_two hp_odd
      have h2q : 2 ∣ q := ⟨m + 1, by omega⟩
      have hq2 : 2 = q := ((Nat.dvd_prime hq).mp h2q).resolve_left (by decide)
      omega
    omega

-- Non-vacuity witness at `p = 5`: for the Fibonacci Lehmer pair `(1, -1)`, `5 ∣ 1 - 4 * (-1)`
-- gives `lehmerRank 1 (-1) 5 = 5`.
example : lehmerRank 1 (-1) 5 = 5 :=
  lehmerRank_eq_self_of_dvd_disc fibLehmerZeta fibLehmerEta
    (by decide) (by decide) (by decide) (by decide)

-- Non-vacuity witness at `p = 3`: for the Fibonacci Lehmer pair `(1, -1)`,
-- `lehmerRank 1 (-1) 3 ∣ 2 ∨ lehmerRank 1 (-1) 3 ∣ 4`.
example : lehmerRank 1 (-1) 3 ∣ 2 ∨ lehmerRank 1 (-1) 3 ∣ 4 :=
  lehmerRank_dvd_sub_one_or_add_one fibLehmerZeta fibLehmerEta
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- Non-vacuity witness at `p = 7`: for the Fibonacci Lehmer pair `(1, -1)`,
-- `lehmerRank 1 (-1) 7 ∣ 6 ∨ lehmerRank 1 (-1) 7 ∣ 8`, and every prime divisor `q` of
-- `lehmerRank 1 (-1) 7` satisfies `q ≤ 7`.
example : lehmerRank 1 (-1) 7 ∣ 6 ∨ lehmerRank 1 (-1) 7 ∣ 8 :=
  lehmerRank_dvd_sub_one_or_add_one fibLehmerZeta fibLehmerEta
    (by decide) (by decide) (by decide) (by decide) (by decide)

example {q : ℕ} (hq : q.Prime) (hdvd : q ∣ lehmerRank 1 (-1) 7) : q ≤ 7 :=
  prime_le_of_dvd_lehmerRank fibLehmerZeta fibLehmerEta
    (by decide) (by decide) (by decide) hq hdvd

-- Non-vacuity witness for the `2 * p` branch: for `(c₁, c₂) = (3, -1)` and `p = 3`,
-- `3 ∤ 3 - 4 * (-1)` and `3 ∣ 3`, giving `lehmerRank 3 (-1) 3 = 6`.
example : lehmerRank 3 (-1) 3 = 6 := by
  let ζ : ℂ := (((Real.sqrt 3 + Real.sqrt 7) / 2 : ℝ) : ℂ)
  let η : ℂ := (((Real.sqrt 3 - Real.sqrt 7) / 2 : ℝ) : ℂ)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lt_s7 : Real.sqrt 3 < Real.sqrt 7 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hzeta_norm : ‖ζ‖ = (Real.sqrt 7 + Real.sqrt 3) / 2 := by
    dsimp [ζ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    ring
  have heta_norm : ‖η‖ = (Real.sqrt 7 - Real.sqrt 3) / 2 := by
    dsimp [η]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hLP : IsLehmerPair ζ η 3 (-1) := by
    refine ⟨?_, ?_, by decide, by decide, by decide, by linarith, fun {m} hm hpow ↦ ?_⟩
    · dsimp [ζ, η]
      exact_mod_cast (by nlinarith [hs3_sq] :
        ((Real.sqrt 3 + Real.sqrt 7) / 2 + (Real.sqrt 3 - Real.sqrt 7) / 2) ^ 2 = (3 : ℝ))
    · dsimp [ζ, η]
      exact_mod_cast (by nlinarith [hs3_sq, hs7_sq] :
        (Real.sqrt 3 + Real.sqrt 7) / 2 * ((Real.sqrt 3 - Real.sqrt 7) / 2) = (-1 : ℝ))
    · have hnorm_div : 1 < ‖ζ / η‖ := by
        rw [norm_div, hzeta_norm, heta_norm, one_lt_div (by linarith)]
        linarith
      have hnorm_pow : 1 < ‖(ζ / η) ^ m‖ := by
        rw [norm_pow]
        exact one_lt_pow₀ hnorm_div (by omega)
      rw [hpow, norm_one] at hnorm_pow
      exact lt_irrefl 1 hnorm_pow
  exact @lehmerRank_eq_two_mul_of_not_dvd_disc_of_dvd_c1 ζ η 3 (-1) hLP 3
    (by decide) (by decide) (by decide) (by decide) (by decide)

end IsLehmerPair

end LehmerFermatRank
