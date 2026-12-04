module

public import PaperLib.Combinatorics.Enumerative.BellPeriodicity
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Wilson

/-!
# Generalized Sun--Zagier Congruence for $r$-Bell Numbers in $\mathbb{Z}_p$

This module establishes the prime-minus-one $r$-Bell congruence and the generalized Sun--Zagier
congruence in the $p$-adic integers $\mathbb{Z}_p$:

- `Int.rBell_prime_sub_one_modEq`: the Serafin--Mező--Ramírez congruence
  $B_{p - 1, \ell} \equiv 1 + (-1)^{\ell - 1} D_{\ell - 1} \pmod{p}$ for every prime $p$ and
  $\ell \ge 1$.
- `PadicInt.isUnit_neg_natCast`: unit criterion $-m \in \mathbb{Z}_p^\times$ whenever
  $p \nmid m$.
- `Int.sum_rBell_div_neg_pow_mem_span_p_padicInt`: the generalized Sun--Zagier congruence
  $\sum_{i=1}^{p^a - 1} \frac{B_{n + i, r}}{(-m)^i} -
  a \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r (-1)^{k + m + r - 1}
  D_{k + m + r - 1} \in (p) \subseteq \mathbb{Z}_p$ for all $a, n, r \in \mathbb{N}$ and
  $m \ge 1$ with $p \nmid m$.
- `Nat.sum_bell_div_neg_pow_mem_span_p_padicInt`: the classical Sun--Zagier congruence
  $\sum_{k=1}^{p - 1} \frac{B_k}{(-m)^k} - (-1)^{m - 1} D_{m - 1} \in (p) \subseteq \mathbb{Z}_p$
  obtained at $a = 1, n = 0, r = 0$.
- `Bell.exists_sunZagier_witness`: concrete non-vacuity and proper-ideal witness at $p = 3$,
  $m = 2$.
-/

public section

open Finset Polynomial

section SunZagier

private lemma numDerangements_int_eq_sum (m : ℕ) :
    (numDerangements m : ℤ) =
      ∑ t ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ t * ((m.choose t * (m - t).factorial : ℕ) : ℤ) := by
  have hq : (numDerangements m : ℚ) =
      ∑ t ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ t * ((m.choose t * (m - t).factorial : ℕ) : ℚ) := by
    rw [Nat.numDerangements_eq_factorial_mul_altSum_rat m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have htf : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have hchq : (m.choose t : ℚ) * (t.factorial : ℚ) * ((m - t).factorial : ℚ) =
        (m.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial htm
    rw [Nat.cast_mul, ← hchq]
    field_simp
  exact_mod_cast hq

private lemma factorial_mul_rBell_eq_sum_numDerangements (n r : ℕ) :
    ((n.factorial * Nat.rBell r n : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℤ) * ((j + r : ℕ) : ℤ) ^ n * (numDerangements (n - j) : ℤ) := by
  have h1 :
      ((n.factorial * Nat.rBell r n : ℕ) : ℤ) =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k * (n - k).factorial : ℕ) : ℤ) *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * ((j + r : ℕ) : ℤ) ^ n := by
    rw [Nat.rBell_def, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchz : (n.choose k : ℤ) * (k.factorial : ℤ) * ((n - k).factorial : ℤ) =
        (n.factorial : ℤ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hfac : (n.factorial : ℤ) * (Nat.rStirlingSecond r (n + r) (k + r) : ℤ) =
        ((n.choose k * (n - k).factorial : ℕ) : ℤ) *
          ((k.factorial * Nat.rStirlingSecond r (n + r) (k + r) : ℕ) : ℤ) := by
      push_cast; rw [← hchz]; ring
    rw [Nat.cast_mul, hfac, Nat.factorial_mul_rStirlingSecond_eq_alternating_sum]
  have h2 :
      ∑ k ∈ Finset.range (n + 1),
          ((n.choose k * (n - k).factorial : ℕ) : ℤ) *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * ((j + r : ℕ) : ℤ) ^ n =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if j ≤ k then
            ((n.choose k * (n - k).factorial : ℕ) : ℤ) *
              ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * ((j + r : ℕ) : ℤ) ^ n)
          else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hflt : Finset.range (k + 1) = (Finset.range (n + 1)).filter (· ≤ k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.mul_sum, hflt, Finset.sum_filter]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hflt_j : (Finset.range (n + 1)).filter (j ≤ ·) = Finset.Ico j (n + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← Finset.sum_filter, hflt_j, Finset.sum_Ico_eq_sum_range,
    show n + 1 - j = n - j + 1 by omega, numDerangements_int_eq_sum (n - j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htnj : t ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [Nat.add_sub_cancel_left]
  have hcmz : (n.choose (j + t) : ℤ) * ((j + t).choose j : ℤ) =
      (n.choose j : ℤ) * ((n - j).choose t : ℤ) := by
    have hcm := Nat.choose_mul (Nat.le_add_right j t) (n := n)
    rw [Nat.add_sub_cancel_left] at hcm
    exact_mod_cast hcm
  rw [show n - (j + t) = n - j - t by omega]
  push_cast
  have hre :
      (n.choose (j + t) : ℤ) * ((n - j - t).factorial : ℤ) *
          ((-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * ((j : ℤ) + (r : ℤ)) ^ n) =
        ((n.choose (j + t) : ℤ) * ((j + t).choose j : ℤ)) *
          ((n - j - t).factorial : ℤ) * (-1 : ℤ) ^ t * ((j : ℤ) + (r : ℤ)) ^ n := by ring
  rw [hre, hcmz]
  ring

private lemma neg_one_pow_prime_zmod (p : ℕ) [Fact p.Prime] :
    (-1 : ZMod p) ^ p = -1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
  · simp
  · exact (Nat.odd_iff.mpr hodd).neg_one_pow

private lemma numDerangements_add_prime_zmod {p : ℕ} [Fact p.Prime] (s : ℕ) :
    ((numDerangements (s + p) : ℕ) : ZMod p) = -((numDerangements s : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hstep : ∀ k : ℕ,
      ((numDerangements (k + 1) : ℕ) : ZMod p) =
        ((k + 1 : ℕ) : ZMod p) * ((numDerangements k : ℕ) : ZMod p) +
          (-1 : ZMod p) ^ (k + 1) := by
    intro k
    have h := congrArg (Int.cast (R := ZMod p)) (numDerangements_succ k)
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_one,
      Int.cast_pow, Int.cast_neg] at h
    rw [h, pow_succ]; push_cast; ring
  have hdiff : ∀ k : ℕ,
      ((numDerangements (k + p) : ℕ) : ZMod p) + ((numDerangements k : ℕ) : ZMod p) =
        ((k : ZMod p) * (((numDerangements (k - 1 + p) : ℕ) : ZMod p) +
          ((numDerangements (k - 1) : ℕ) : ZMod p))) ∨ k = 0 := by
    intro k
    cases k with
    | zero => exact Or.inr rfl
    | succ k =>
      refine Or.inl ?_
      rw [Nat.add_sub_cancel, show k + 1 + p = (k + p) + 1 by omega, hstep (k + p), hstep k]
      have hcast : ((k + p + 1 : ℕ) : ZMod p) = ((k + 1 : ℕ) : ZMod p) := by simp [Nat.cast_add]
      have hpow : (-1 : ZMod p) ^ (k + p + 1) + (-1 : ZMod p) ^ (k + 1) = 0 := by
        rw [show k + p + 1 = (k + 1) + p by omega, pow_add, neg_one_pow_prime_zmod]; ring
      rw [hcast, show ((k + 1 : ℕ) : ZMod p) * (numDerangements (k + p) : ZMod p) +
          (-1 : ZMod p) ^ (k + p + 1) +
          (((k + 1 : ℕ) : ZMod p) * (numDerangements k : ZMod p) + (-1 : ZMod p) ^ (k + 1)) =
          ((k + 1 : ℕ) : ZMod p) *
            ((numDerangements (k + p) : ZMod p) + (numDerangements k : ZMod p)) +
          ((-1 : ZMod p) ^ (k + p + 1) + (-1 : ZMod p) ^ (k + 1)) by ring, hpow, add_zero]
  have hbase : ((numDerangements p : ℕ) : ZMod p) = -1 := by
    have hp_cast := congrArg (Int.cast (R := ZMod p)) (numDerangements_int_eq_sum p)
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one] at hp_cast
    have hmid : ∑ k ∈ Finset.range (p - 1),
        (-1 : ZMod p) ^ (k + 1) *
          ((p.choose (k + 1) * (p - (k + 1)).factorial : ℕ) : ZMod p) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk2 : k + 1 < p := by have := Finset.mem_range.mp hk; omega
      have hdvd : p ∣ p.choose (k + 1) := Nat.Prime.dvd_choose_self hp (Nat.succ_ne_zero k) hk2
      rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul, mul_zero]
    have hpfac : (p.factorial : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial hp.pos le_rfl)
    have hrange_eq : Finset.range p = Finset.range (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.pos]
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.factorial_zero, mul_one,
      Nat.cast_one, mul_one, hrange_eq, Finset.sum_range_succ', hmid, zero_add, pow_zero, one_mul,
      Nat.choose_zero_right, one_mul, Nat.sub_zero, hpfac, zero_add] at hp_cast
    exact hp_cast.trans (neg_one_pow_prime_zmod p)
  induction s with
  | zero => simpa [numDerangements_zero] using hbase
  | succ s ih =>
    have h := (hdiff (s + 1)).resolve_right (Nat.succ_ne_zero s)
    rw [Nat.add_sub_cancel, show ((numDerangements (s + p) : ℕ) : ZMod p) +
      ((numDerangements s : ℕ) : ZMod p) = 0 by rw [ih, neg_add_cancel], mul_zero] at h
    exact eq_neg_of_add_eq_zero_left h

private lemma choose_prime_sub_one_zmod {p : ℕ} [Fact p.Prime] {j : ℕ} (hj : j ≤ p - 1) :
    (((p - 1).choose j : ℕ) : ZMod p) = (-1 : ZMod p) ^ j := by
  have hp : p.Prime := Fact.out
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ p - 1 := by omega
    have hch := (Nat.choose_succ_right_eq (p - 1) j).symm
    have hcast : (((p - 1).choose j : ℕ) : ZMod p) * ((p - 1 - j : ℕ) : ZMod p) =
        (((p - 1).choose (j + 1) : ℕ) : ZMod p) * ((j + 1 : ℕ) : ZMod p) := by
      have hc := congrArg (Nat.cast (R := ZMod p)) hch
      simpa [Nat.cast_mul] using hc
    rw [ih hj'] at hcast
    have hsub : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      have hsum : (p - 1 - j) + (j + 1) = p := by omega
      have hz : (((p - 1 - j) + (j + 1) : ℕ) : ZMod p) = 0 := by
        rw [hsum, ZMod.natCast_self]
      rw [Nat.cast_add] at hz
      exact eq_neg_of_add_eq_zero_left hz
    rw [hsub] at hcast
    have hne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd (Nat.succ_pos j) hdvd
      omega
    have heq : (((p - 1).choose (j + 1) : ℕ) : ZMod p) * ((j + 1 : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (j + 1) * ((j + 1 : ℕ) : ZMod p) := by
      rw [← hcast, pow_succ]
      ring
    exact mul_right_cancel₀ hne heq

/-- Prime-minus-one $r$-Bell congruence (Serafin / Mez\H{o}--Ram\'{\i}rez): for any prime $p$ and
$\ell \ge 1$,
$B_{p - 1, \ell} \equiv 1 + (-1)^{\ell - 1} D_{\ell - 1} \pmod{p}$. -/
theorem Int.rBell_prime_sub_one_modEq {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) :
    Int.rBell (p - 1) (ℓ : ℤ) ≡
      1 + (-1 : ℤ) ^ (ℓ - 1) * (numDerangements (ℓ - 1) : ℤ) [ZMOD (p : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.rBell_ofNat, Int.cast_natCast]
  have hmain := congrArg (Int.cast (R := ZMod p))
    (factorial_mul_rBell_eq_sum_numDerangements (p - 1) ℓ)
  simp only [Int.cast_natCast, Nat.cast_mul, ZMod.wilsons_lemma, neg_one_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_pow, Nat.cast_add, Int.cast_add] at hmain
  have hrange : Finset.range (p - 1 + 1) = Finset.range p := by rw [Nat.sub_add_cancel hp.pos]
  rw [hrange] at hmain
  have hsum_full :
      ∑ j ∈ Finset.range p,
          (((p - 1).choose j : ℕ) : ZMod p) * (numDerangements (p - 1 - j) : ZMod p) = -1 := by
    have hnat : ∑ j ∈ Finset.range (p - 1 + 1),
        (p - 1).choose j * numDerangements (p - 1 - j) = (p - 1).factorial :=
      Nat.sum_choose_mul_numDerangements_sub (p - 1)
    have hcast := congrArg (Nat.cast (R := ZMod p)) hnat
    rw [hrange, Nat.cast_sum, ZMod.wilsons_lemma] at hcast
    simpa [Nat.cast_mul] using hcast
  let j₀ : ℕ := (p - ℓ % p) % p
  have hj₀_lt : j₀ < p := Nat.mod_lt _ hp.pos
  have hj₀_dvd : p ∣ j₀ + ℓ := by
    dsimp only [j₀]
    have h1 : (p - ℓ % p) % p + ℓ % p ≡ (p - ℓ % p) + ℓ % p [MOD p] :=
      Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
    have h2 : (p - ℓ % p) + ℓ % p = p := Nat.sub_add_cancel (Nat.mod_lt ℓ hp.pos).le
    rw [h2] at h1
    have h3 : (p - ℓ % p) % p + ℓ ≡ p [MOD p] :=
      (Nat.ModEq.add_left _ (Nat.mod_modEq ℓ p).symm).trans h1
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq, Nat.mod_self] using h3)
  have hterm : ∀ j ∈ Finset.range p,
      (((p - 1).choose j : ℕ) : ZMod p) * ((j : ZMod p) + (ℓ : ZMod p)) ^ (p - 1) *
          (numDerangements (p - 1 - j) : ZMod p) =
        (((p - 1).choose j : ℕ) : ZMod p) * (numDerangements (p - 1 - j) : ZMod p) -
          if j = j₀ then
            (((p - 1).choose j₀ : ℕ) : ZMod p) * (numDerangements (p - 1 - j₀) : ZMod p)
          else 0 := by
    intro j hj
    have hjlt : j < p := Finset.mem_range.mp hj
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      have hz : ((j₀ : ZMod p) + (ℓ : ZMod p)) = 0 := by
        rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
        exact hj₀_dvd
      rw [hz, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), mul_zero, zero_mul,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sub_self]
    · have hne : ((j : ZMod p) + (ℓ : ZMod p)) ≠ 0 := by
        intro hz
        rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at hz
        have hmod : j % p = j₀ % p := by
          have h2 : (j : ZMod p) + (ℓ : ZMod p) = (j₀ : ZMod p) + (ℓ : ZMod p) := by
            rw [← Nat.cast_add, ← Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hz,
              (ZMod.natCast_eq_zero_iff _ _).mpr hj₀_dvd]
          have h3 : (j : ZMod p) = (j₀ : ZMod p) := add_right_cancel h2
          have hval := congrArg ZMod.val h3
          simpa [ZMod.val_natCast] using hval
        rw [Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hj₀_lt] at hmod
        exact hjj₀ hmod
      rw [ZMod.pow_card_sub_one_eq_one hne, mul_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjj₀), sub_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hsum_full, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr hj₀_lt) h)] at hmain
  have hneg : ((Nat.rBell ℓ (p - 1) : ℕ) : ZMod p) =
      1 + (((p - 1).choose j₀ : ℕ) : ZMod p) * (numDerangements (p - 1 - j₀) : ZMod p) := by
    have := congrArg Neg.neg hmain
    simpa [sub_eq_add_neg, add_comm] using this
  rw [hneg, choose_prime_sub_one_zmod (by omega : j₀ ≤ p - 1)]
  have hder_shift :
      (-1 : ZMod p) ^ j₀ * (numDerangements (p - 1 - j₀) : ZMod p) =
        (-1 : ZMod p) ^ (ℓ - 1) * (numDerangements (ℓ - 1) : ZMod p) := by
    obtain ⟨q, hq⟩ := hj₀_dvd
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hshift : ∀ t : ℕ, ∀ s : ℕ,
        ((numDerangements (s + t * p) : ℕ) : ZMod p) =
          (-1 : ZMod p) ^ t * ((numDerangements s : ℕ) : ZMod p) := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        intro s
        rw [show s + (t + 1) * p = (s + t * p) + p by ring, numDerangements_add_prime_zmod,
          iht s, pow_succ]
        ring
    have hrel : ℓ - 1 = (p - 1 - j₀) + (q - 1) * p := by
      have hmul : (q - 1) * p + p = p * q := by
        rw [← add_one_mul, Nat.sub_add_cancel hq_pos, Nat.mul_comm]
      omega
    rw [hrel, hshift (q - 1) (p - 1 - j₀)]
    have hsign : (-1 : ZMod p) ^ ((p - 1 - j₀) + (q - 1) * p) * (-1 : ZMod p) ^ (q - 1) =
        (-1 : ZMod p) ^ j₀ := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · simp
      · obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hodd
        have h1 : (p - 1 - j₀) + (q - 1) * p + (q - 1) + j₀ =
            (p - 1) + (q - 1) * (p + 1) := by
          have : (q - 1) * p + (q - 1) = (q - 1) * (p + 1) := by ring
          omega
        have heven : (p - 1 - j₀) + (q - 1) * p + (q - 1) + j₀ =
            2 * (k + (q - 1) * (k + 1)) := by
          rw [h1, show p - 1 = 2 * k by omega, show p + 1 = 2 * (k + 1) by omega]; ring
        have hprod : (-1 : ZMod p) ^ ((p - 1 - j₀) + (q - 1) * p) * (-1 : ZMod p) ^ (q - 1) *
            (-1 : ZMod p) ^ j₀ = 1 := by
          rw [← pow_add, ← pow_add, heven, pow_mul]; norm_num
        have hj₀_sq : (-1 : ZMod p) ^ j₀ * (-1 : ZMod p) ^ j₀ = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ZMod p) ^ ((p - 1 - j₀) + (q - 1) * p) * (-1 : ZMod p) ^ (q - 1)
              = ((-1 : ZMod p) ^ ((p - 1 - j₀) + (q - 1) * p) * (-1 : ZMod p) ^ (q - 1) *
                  (-1 : ZMod p) ^ j₀) * (-1 : ZMod p) ^ j₀ := by rw [mul_assoc, hj₀_sq, mul_one]
          _ = (-1 : ZMod p) ^ j₀ := by rw [hprod, one_mul]
    rw [← mul_assoc, hsign]
  push_cast
  rw [hder_shift]

private lemma sum_rBell_div_neg_pow_zmod_base {p m n r : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hpm : ¬ p ∣ m) :
    ∑ i ∈ Finset.Icc 1 (p - 1), ((Int.rBell (n + i) (r : ℤ) : ZMod p) / (-(m : ZMod p)) ^ i) =
      ∑ k ∈ Finset.range (n + 1),
        ((Nat.rStirlingSecond r (n + r) (k + r) : ℕ) : ZMod p) *
          (-1 : ZMod p) ^ (k + m + r - 1) *
          ((numDerangements (k + m + r - 1) : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hm0 : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpm
  have hnegm0 : (-(m : ZMod p)) ≠ 0 := neg_ne_zero.mpr hm0
  have hn0 : ∀ s : ℕ,
      ∑ i ∈ Finset.Icc 1 (p - 1), ((Int.rBell i (s : ℤ) : ZMod p) / (-(m : ZMod p)) ^ i) =
        (-1 : ZMod p) ^ (m + s - 1) * ((numDerangements (m + s - 1) : ℕ) : ZMod p) := by
    intro s
    have hshift := congrArg (Int.cast (R := ZMod p))
      (Int.sum_choose_mul_rBell (p - 1) (s : ℤ) (m : ℤ))
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow] at hshift
    have hsplit : Finset.range (p - 1 + 1) = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      have := hp.pos
      omega
    have h0_notMem : (0 : ℕ) ∉ Finset.Icc 1 (p - 1) := by simp
    rw [hsplit, Finset.sum_insert h0_notMem, Nat.choose_zero_right, Int.rBell_zero_left,
      Nat.sub_zero, Nat.cast_one, Int.cast_one, one_mul, one_mul,
      ZMod.pow_card_sub_one_eq_one hm0] at hshift
    have hcong := Int.rBell_prime_sub_one_modEq hp (by omega : 1 ≤ m + s)
    rw [← ZMod.intCast_eq_intCast_iff] at hcong
    rw [show ((s : ℤ) + (m : ℤ) : ℤ) = ((m + s : ℕ) : ℤ) by push_cast; ring] at hshift
    rw [hcong] at hshift
    push_cast at hshift
    have hinner :
        ∑ i ∈ Finset.Icc 1 (p - 1),
            (((p - 1).choose i : ℕ) : ZMod p) * (Int.rBell i (s : ℤ) : ZMod p) *
              (m : ZMod p) ^ (p - 1 - i) =
          ∑ i ∈ Finset.Icc 1 (p - 1),
            (Int.rBell i (s : ℤ) : ZMod p) / (-(m : ZMod p)) ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hip : i ≤ p - 1 := (Finset.mem_Icc.mp hi).2
      rw [choose_prime_sub_one_zmod hip]
      have hmpow : (m : ZMod p) ^ (p - 1 - i) * (m : ZMod p) ^ i = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hip, ZMod.pow_card_sub_one_eq_one hm0]
      have hnegpow : (-1 : ZMod p) ^ i * (-(m : ZMod p)) ^ i = (m : ZMod p) ^ i := by
        rw [← mul_pow]
        ring
      rw [eq_div_iff (pow_ne_zero i hnegm0)]
      calc
        (-1 : ZMod p) ^ i * (Int.rBell i (s : ℤ) : ZMod p) * (m : ZMod p) ^ (p - 1 - i) *
            (-(m : ZMod p)) ^ i
            = (Int.rBell i (s : ℤ) : ZMod p) *
                ((m : ZMod p) ^ (p - 1 - i) *
                  ((-1 : ZMod p) ^ i * (-(m : ZMod p)) ^ i)) := by ring
        _ = (Int.rBell i (s : ℤ) : ZMod p) := by rw [hnegpow, hmpow, mul_one]
    rw [hinner] at hshift
    exact add_left_cancel hshift
  calc
    ∑ i ∈ Finset.Icc 1 (p - 1), ((Int.rBell (n + i) (r : ℤ) : ZMod p) / (-(m : ZMod p)) ^ i)
        = ∑ i ∈ Finset.Icc 1 (p - 1),
            (∑ k ∈ Finset.range (n + 1),
              ((Nat.rStirlingSecond r (n + r) (k + r) : ℕ) : ZMod p) *
                (Int.rBell i ((k + r : ℕ) : ℤ) : ZMod p)) / (-(m : ZMod p)) ^ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hcar := congrArg (Int.cast (R := ZMod p)) (Int.rBell_add_left_eq_sum i n r)
      rw [Nat.add_comm i n] at hcar
      simpa using hcar
    _ = ∑ k ∈ Finset.range (n + 1),
          ((Nat.rStirlingSecond r (n + r) (k + r) : ℕ) : ZMod p) *
            ∑ i ∈ Finset.Icc 1 (p - 1),
              ((Int.rBell i ((k + r : ℕ) : ℤ) : ZMod p) / (-(m : ZMod p)) ^ i) := by
      simp_rw [Finset.sum_div, mul_div_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ k ∈ Finset.range (n + 1),
          ((Nat.rStirlingSecond r (n + r) (k + r) : ℕ) : ZMod p) *
            (-1 : ZMod p) ^ (k + m + r - 1) *
            ((numDerangements (k + m + r - 1) : ℕ) : ZMod p) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hn0 (k + r), show m + (k + r) - 1 = k + m + r - 1 by omega, mul_assoc]

private lemma X_pow_prime_pow_sub_dvd_zmod (p : ℕ) [Fact p.Prime] (a : ℕ) :
    ((X : (ZMod p)[X]) ^ p - X - 1) ∣
      ((X : (ZMod p)[X]) ^ (p ^ a) - X - (a : (ZMod p)[X])) := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨q, hq⟩ := ih
    have hstep :
        (X : (ZMod p)[X]) ^ (p ^ (a + 1)) - X - ((a + 1 : ℕ) : (ZMod p)[X]) =
          ((X : (ZMod p)[X]) ^ (p ^ a) - X - (a : (ZMod p)[X])) ^ p +
            ((X : (ZMod p)[X]) ^ p - X - 1) := by
      have ha_pow : ((a : (ZMod p)[X]) ^ p) = (a : (ZMod p)[X]) := by
        rw [← map_natCast (C (R := ZMod p)), ← map_pow, ZMod.pow_card]
      rw [pow_succ, pow_mul, sub_pow_char, sub_pow_char, ha_pow, Nat.cast_succ]
      ring
    rw [hstep, hq, mul_pow]
    have hp : p.Prime := Fact.out
    have hpow_dvd :
        ((X : (ZMod p)[X]) ^ p - X - 1) ∣ ((X : (ZMod p)[X]) ^ p - X - 1) ^ p :=
      dvd_pow_self _ hp.ne_zero
    exact dvd_add (dvd_mul_of_dvd_left hpow_dvd _) (dvd_refl _)

private lemma sum_rBell_div_neg_pow_zmod {p a m n r : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hpm : ¬ p ∣ m) :
    ∑ i ∈ Finset.Icc 1 (p ^ a - 1),
        ((Int.rBell (n + i) (r : ℤ) : ZMod p) / (-(m : ZMod p)) ^ i) =
      (a : ZMod p) * ∑ k ∈ Finset.range (n + 1),
        ((Nat.rStirlingSecond r (n + r) (k + r) : ℕ) : ZMod p) *
          (-1 : ZMod p) ^ (k + m + r - 1) *
          ((numDerangements (k + m + r - 1) : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  let u : ZMod p := (-(m : ZMod p))⁻¹
  have hu0 : u ≠ 0 := inv_ne_zero (neg_ne_zero.mpr (by
    intro h; exact hpm ((ZMod.natCast_eq_zero_iff m p).mp h)))
  have hupow : ∀ b : ℕ, u ^ (p ^ b) = u := by
    intro b
    induction b with
    | zero => simp
    | succ b ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  let P_a : (ZMod p)[X] := ∑ i ∈ Finset.Icc 1 (p ^ a - 1), C (u ^ i) * (X : (ZMod p)[X]) ^ i
  let P_1 : (ZMod p)[X] := ∑ i ∈ Finset.Icc 1 (p - 1), C (u ^ i) * (X : (ZMod p)[X]) ^ i
  let F : (ZMod p)[X] := (X : (ZMod p)[X]) ^ p - X - 1
  have hgeom : ∀ N : ℕ, 1 ≤ N →
      (1 - C u * (X : (ZMod p)[X])) *
          (∑ i ∈ Finset.Icc 1 (N - 1), C (u ^ i) * (X : (ZMod p)[X]) ^ i) =
        C u * X - C (u ^ N) * (X : (ZMod p)[X]) ^ N := by
    intro N hN
    rw [show Finset.Icc 1 (N - 1) = Finset.Ico 1 N from by ext k; simp; omega,
      Finset.sum_Ico_eq_sum_range]
    have hsum : ∑ i ∈ Finset.range (N - 1), C (u ^ (1 + i)) * (X : (ZMod p)[X]) ^ (1 + i) =
        (C u * X) * ∑ i ∈ Finset.range (N - 1), (C u * (X : (ZMod p)[X])) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_pow, ← mul_pow, pow_add, pow_one]
    rw [hsum, mul_left_comm (1 - C u * X), mul_comm (1 - C u * X), geom_sum_mul_neg, mul_sub,
      mul_one, ← pow_succ', Nat.sub_add_cancel hN, mul_pow, ← map_pow]
  have hF_dvd_mul : F ∣ (1 - C u * X) * (P_a - C (a : ZMod p) * P_1) := by
    rw [mul_sub, ← mul_assoc, mul_comm (1 - C u * X) (C (a : ZMod p)), mul_assoc,
      hgeom (p ^ a) (Nat.one_le_pow a p hp.pos), hgeom p hp.pos, hupow a, ZMod.pow_card]
    have hdiff :
        C u * X - C u * (X : (ZMod p)[X]) ^ (p ^ a) -
            C (a : ZMod p) * (C u * X - C u * (X : (ZMod p)[X]) ^ p) =
          -C u * ((X : (ZMod p)[X]) ^ (p ^ a) - X - (a : (ZMod p)[X])) +
            C (a : ZMod p) * C u * F := by
      simp only [F, Polynomial.C_eq_natCast]
      ring
    rw [hdiff]
    exact dvd_add (dvd_mul_of_dvd_right (X_pow_prime_pow_sub_dvd_zmod p a) _)
      (dvd_mul_left F _)
  have hcop : IsCoprime F (1 - C u * X) := by
    have hlin : (1 - C u * X : (ZMod p)[X]) = C (-u) * (X - C u⁻¹) := by
      have : C (-u) * C u⁻¹ = (-1 : (ZMod p)[X]) := by
        rw [← map_mul, neg_mul, mul_inv_cancel₀ hu0, map_neg, map_one]
      calc
        1 - C u * X = C (-u) * X - (-1 : (ZMod p)[X]) := by rw [map_neg]; ring
        _ = C (-u) * X - C (-u) * C u⁻¹ := by rw [this]
        _ = C (-u) * (X - C u⁻¹) := by ring
    rw [hlin]
    have hunit : IsUnit (C (-u) : (ZMod p)[X]) :=
      (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hu0)).map C
    have hroot : F.eval u⁻¹ ≠ 0 := by
      simp only [F, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, ZMod.pow_card, sub_self, zero_sub, neg_ne_zero]
      exact one_ne_zero
    have hlin_cop : IsCoprime (X - C u⁻¹) F :=
      (Polynomial.irreducible_X_sub_C u⁻¹).coprime_iff_not_dvd.mpr fun hdvd ↦
        hroot ((Polynomial.dvd_iff_isRoot.mp hdvd))
    have hunit_cop : IsCoprime (C (-u) : (ZMod p)[X]) F := by
      obtain ⟨w, hw⟩ := hunit
      refine ⟨(w⁻¹ : (ZMod p)[X]ˣ), 0, ?_⟩
      rw [← hw, Units.inv_mul, zero_mul, add_zero]
    exact (hunit_cop.mul_left hlin_cop).symm
  have hF_dvd : F ∣ (P_a - C (a : ZMod p) * P_1) := hcop.dvd_of_dvd_mul_left hF_dvd_mul
  obtain ⟨Q, hQ⟩ := hF_dvd
  let shiftEval : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
    { toFun := fun g ↦ ∑ i ∈ g.support, g.coeff i * (Int.rBell (n + i) (r : ℤ) : ZMod p)
      map_add' := fun g₁ g₂ ↦ by
        have hsub : ∀ g : (ZMod p)[X], g.support ⊆ g₁.support ∪ g₂.support →
            ∑ i ∈ g.support, g.coeff i * (Int.rBell (n + i) (r : ℤ) : ZMod p) =
              ∑ i ∈ g₁.support ∪ g₂.support,
                g.coeff i * (Int.rBell (n + i) (r : ℤ) : ZMod p) := fun g hs ↦
          Finset.sum_subset hs fun i _ hi ↦ by simp [Polynomial.notMem_support_iff.1 hi]
        rw [hsub g₁ Finset.subset_union_left, hsub g₂ Finset.subset_union_right,
          hsub (g₁ + g₂) Polynomial.support_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.coeff_add, add_mul]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_subset (Polynomial.support_smul c g) fun i _ hi ↦ by
          rw [Polynomial.notMem_support_iff.1 hi, zero_mul]]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc] }
  have hshift_X_pow : ∀ k : ℕ, shiftEval ((X : (ZMod p)[X]) ^ k) =
      (Int.rBell (n + k) (r : ℤ) : ZMod p) := by
    intro k
    change ∑ i ∈ ((X : (ZMod p)[X]) ^ k).support, _ = _
    rw [Polynomial.support_X_pow]
    simp
  have hshift_F : ∀ g : (ZMod p)[X], shiftEval (g * F) = 0 := by
    intro g
    rw [g.as_sum_range_C_mul_X_pow, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    have hXk : shiftEval ((X : (ZMod p)[X]) ^ k * F) = 0 := by
      have hexp : (X : (ZMod p)[X]) ^ k * F =
          (X : (ZMod p)[X]) ^ (k + p) - (X : (ZMod p)[X]) ^ (k + 1) -
            (X : (ZMod p)[X]) ^ k := by
        simp only [F, pow_add, pow_one]
        ring
      rw [hexp, map_sub, map_sub, hshift_X_pow, hshift_X_pow, hshift_X_pow]
      have ht := Int.rBell_add_prime_pow_modEq hp 1 (n + k) (r : ℤ)
      rw [← ZMod.intCast_eq_intCast_iff, pow_one, Nat.cast_one, one_mul] at ht
      push_cast at ht
      rw [show n + (k + p) = n + k + p by omega, show n + (k + 1) = n + k + 1 by omega, ht]
      ring
    rw [hXk, mul_zero]
  have hdiff0 : shiftEval P_a = (a : ZMod p) * shiftEval P_1 := by
    have h0 : shiftEval (P_a - C (a : ZMod p) * P_1) = 0 := by
      rw [hQ, mul_comm F Q, hshift_F Q]
    rw [map_sub, ← smul_eq_C_mul, map_smul, smul_eq_mul] at h0
    exact sub_eq_zero.mp h0
  have heval_sum : ∀ N : ℕ,
      shiftEval (∑ i ∈ Finset.Icc 1 (N - 1), C (u ^ i) * (X : (ZMod p)[X]) ^ i) =
        ∑ i ∈ Finset.Icc 1 (N - 1),
          ((Int.rBell (n + i) (r : ℤ) : ZMod p) / (-(m : ZMod p)) ^ i) := by
    intro N
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, hshift_X_pow, smul_eq_mul, inv_pow, div_eq_mul_inv, mul_comm]
  rw [← heval_sum (p ^ a), hdiff0, heval_sum p, sum_rBell_div_neg_pow_zmod_base hm hpm]

/-- If $p \nmid m$, then $-m$ is a unit in the $p$-adic integers $\mathbb{Z}_p$. -/
theorem PadicInt.isUnit_neg_natCast {p m : ℕ} [Fact p.Prime] (hpm : ¬ p ∣ m) :
    IsUnit (-(m : ℤ_[p])) := by
  have hp : p.Prime := Fact.out
  rw [PadicInt.isUnit_iff, norm_neg, PadicInt.norm_natCast_eq_one_iff]
  exact hp.coprime_iff_not_dvd.mpr hpm

/-- Generalized Sun--Zagier congruence in $\mathbb{Z}_p$: for any prime $p$ and natural numbers
$a, n, r \in \mathbb{N}$ and $m \ge 1$ with $p \nmid m$, writing $-m \in \mathbb{Z}_p^\times$,
$\sum_{i=1}^{p^a - 1} \frac{B_{n + i, r}}{(-m)^i} -
a \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r (-1)^{k + m + r - 1}
D_{k + m + r - 1} \in (p) \subseteq \mathbb{Z}_p$. -/
theorem Int.sum_rBell_div_neg_pow_mem_span_p_padicInt {p : ℕ} [Fact p.Prime]
    (a : ℕ) {m : ℕ} (hm : 1 ≤ m) (hpm : ¬ p ∣ m) (n r : ℕ) :
    let u : ℤ_[p]ˣ := (PadicInt.isUnit_neg_natCast (p := p) hpm).unit
    (∑ i ∈ Finset.Icc 1 (p ^ a - 1),
        (Int.rBell (n + i) (r : ℤ) : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ i) -
      (a : ℤ_[p]) * ∑ k ∈ Finset.range (n + 1),
        ((Nat.rStirlingSecond r (n + r) (k + r) : ℕ) : ℤ_[p]) *
          (-1 : ℤ_[p]) ^ (k + m + r - 1) * ((numDerangements (k + m + r - 1) : ℕ) : ℤ_[p]) ∈
      Ideal.span {(p : ℤ_[p])} := by
  intro u
  rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  have hu_val : (u : ℤ_[p]) = -(m : ℤ_[p]) := rfl
  have hu_zmod : PadicInt.toZMod ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = (-(m : ZMod p))⁻¹ := by
    have hmul : PadicInt.toZMod (u : ℤ_[p]) *
        PadicInt.toZMod ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hval : PadicInt.toZMod (u : ℤ_[p]) = -(m : ZMod p) := by
      rw [hu_val, map_neg, map_natCast]
    rw [hval] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  simp only [map_sub, map_sum, map_mul, map_pow, map_intCast, map_natCast, map_neg, map_one,
    hu_zmod, ← div_eq_mul_inv, inv_pow]
  have h := sum_rBell_div_neg_pow_zmod (p := p) (a := a) (m := m) (n := n) (r := r) hm hpm
  exact sub_eq_zero.mpr (by simpa [div_eq_mul_inv, inv_pow] using h)

/-- Classical Sun--Zagier congruence in $\mathbb{Z}_p$ ($a = 1, n = 0, r = 0$): for any prime $p$
and $m \ge 1$ with $p \nmid m$,
$\sum_{k=1}^{p - 1} \frac{B_k}{(-m)^k} - (-1)^{m - 1} D_{m - 1} \in (p) \subseteq \mathbb{Z}_p$. -/
theorem Nat.sum_bell_div_neg_pow_mem_span_p_padicInt {p : ℕ} [Fact p.Prime]
    {m : ℕ} (hm : 1 ≤ m) (hpm : ¬ p ∣ m) :
    let u : ℤ_[p]ˣ := (PadicInt.isUnit_neg_natCast (p := p) hpm).unit
    (∑ k ∈ Finset.Icc 1 (p - 1), (k.bell : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ k) -
      (-1 : ℤ_[p]) ^ (m - 1) * ((numDerangements (m - 1) : ℕ) : ℤ_[p]) ∈
      Ideal.span {(p : ℤ_[p])} := by
  have h := Int.sum_rBell_div_neg_pow_mem_span_p_padicInt (p := p) 1 hm hpm 0 0
  simpa [pow_one, Int.rBell_zero_right] using h

end SunZagier

/-! ### Non-vacuity witness -/

/-- Concrete non-vacuity and proper-ideal witness for the generalized Sun--Zagier congruences at
$p = 3$ and $m = 2$: verifies `Nat.Prime 3`, $B_{2, 1} \equiv 1 + D_0 \pmod{3}$, unit and
non-zero verification for $-2 \in \mathbb{Z}_3^\times$, $(2 : \mathbb{Z}_3) \notin (3)$,
$(3 : \mathbb{Z}_3) \in (3)$ with $(3 : \mathbb{Z}_3) \ne 0$, the explicit classical
Sun--Zagier evaluation `Nat.sum_bell_div_neg_pow_mem_span_p_padicInt` at $p = 3, m = 2$, and the
non-zero shifted discrepancy at $a = 1, n = 1, r = 0$. -/
theorem Bell.exists_sunZagier_witness :
    let u : ℤ_[3]ˣ := (PadicInt.isUnit_neg_natCast (p := 3) (by decide : ¬ 3 ∣ 2)).unit
    Nat.Prime 3 ∧
      Int.rBell 2 1 ≡ 1 + (numDerangements 0 : ℤ) [ZMOD 3] ∧
      IsUnit (-(2 : ℤ_[3])) ∧
      (u : ℤ_[3]) ≠ 0 ∧
      (2 : ℤ_[3]) ∉ Ideal.span {(3 : ℤ_[3])} ∧
      (3 : ℤ_[3]) ∈ Ideal.span {(3 : ℤ_[3])} ∧
      (3 : ℤ_[3]) ≠ 0 ∧
      ((∑ k ∈ Finset.Icc 1 (3 - 1),
          (k.bell : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) ^ k) -
        (-1 : ℤ_[3]) ^ (2 - 1) * ((numDerangements (2 - 1) : ℕ) : ℤ_[3]) ∈
          Ideal.span {(3 : ℤ_[3])}) ∧
      ((1 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) +
        (2 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) ^ 2 ∈ Ideal.span {(3 : ℤ_[3])}) ∧
      ((2 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) +
        (5 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) ^ 2 - 1 ∈ Ideal.span {(3 : ℤ_[3])} ∧
        (2 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) +
          (5 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) ^ 2 - 1 ≠ 0) := by
  intro u
  have hp3 : Nat.Prime 3 := by decide
  have hnotdvd : ¬ 3 ∣ 2 := by decide
  have hunit : IsUnit (-(2 : ℤ_[3])) := PadicInt.isUnit_neg_natCast (p := 3) hnotdvd
  have h2notMem : (2 : ℤ_[3]) ∉ Ideal.span {(3 : ℤ_[3])} := by
    rw [show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) from rfl, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_ofNat]
    decide
  have h3Mem : (3 : ℤ_[3]) ∈ Ideal.span {(3 : ℤ_[3])} :=
    Ideal.subset_span (Set.mem_singleton (3 : ℤ_[3]))
  have h3ne0 : (3 : ℤ_[3]) ≠ 0 := by norm_num
  have hclas :
      (∑ k ∈ Finset.Icc 1 (3 - 1),
          (k.bell : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) ^ k) -
        (-1 : ℤ_[3]) ^ (2 - 1) * ((numDerangements (2 - 1) : ℕ) : ℤ_[3]) ∈
          Ideal.span {(3 : ℤ_[3])} :=
    Nat.sum_bell_div_neg_pow_mem_span_p_padicInt (p := 3) (by decide : 1 ≤ 2) hnotdvd
  have hexpl :
      (1 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) +
        (2 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) ^ 2 ∈ Ideal.span {(3 : ℤ_[3])} := by
    have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
    have hb1 : Nat.bell 1 = 1 := by rw [Nat.bell_eq_sum_stirlingSecond]; decide
    have hb2 : Nat.bell 2 = 2 := by rw [Nat.bell_eq_sum_stirlingSecond]; decide
    have hd1 : numDerangements 1 = 0 := by decide
    simpa [hIcc, hb1, hb2, hd1] using hclas
  have hgen :
      (2 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) +
        (5 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) ^ 2 - 1 ∈ Ideal.span {(3 : ℤ_[3])} := by
    have h := Int.sum_rBell_div_neg_pow_mem_span_p_padicInt
      (p := 3) 1 (by decide : 1 ≤ 2) hnotdvd 1 0
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    have hb2 : Nat.bell 2 = 2 := by rw [Nat.bell_eq_sum_stirlingSecond]; decide
    have hb3 : Nat.bell 3 = 5 := by rw [Nat.bell_eq_sum_stirlingSecond]; decide
    have hs1 : Nat.stirlingSecond 1 1 = 1 := Nat.stirlingSecond_self 1
    have hd2 : numDerangements 2 = 1 := by decide
    simpa [hIcc, hb2, hb3, hs1, hd2, Finset.sum_range_succ] using h
  have hgen_ne :
      (2 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) +
        (5 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) ^ 2 - 1 ≠ 0 := by
    intro h0
    have hmul := congrArg (· * (u : ℤ_[3]) ^ 2) h0
    have hu_val : (u : ℤ_[3]) = -(2 : ℤ_[3]) := rfl
    have hu_inv : ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * (u : ℤ_[3]) = 1 := Units.inv_mul u
    have hcalc :
        ((2 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) +
            (5 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) ^ 2 - 1) * (u : ℤ_[3]) ^ 2 = -(3 : ℤ_[3]) := by
      calc
        _ = 2 * (((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * (u : ℤ_[3])) * (u : ℤ_[3]) +
              5 * (((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * (u : ℤ_[3])) ^ 2 - (u : ℤ_[3]) ^ 2 := by ring
        _ = -(3 : ℤ_[3]) := by rw [hu_inv, hu_val]; ring
    rw [hcalc, zero_mul] at hmul
    exact h3ne0 (neg_eq_zero.mp hmul)
  refine ⟨hp3, ?_, hunit, Units.ne_zero u, h2notMem, h3Mem, h3ne0, hclas, hexpl, hgen, hgen_ne⟩
  simpa using Int.rBell_prime_sub_one_modEq hp3 (le_refl 1)

end
