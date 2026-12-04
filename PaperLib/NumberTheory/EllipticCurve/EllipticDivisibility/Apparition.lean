/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EllipticCurve.EllipticDivisibilitySequence.Divisibility
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Data.Nat.Prime.Int

/-!
# Zero Loci, Rank of Apparition, and Coprimality in Normalized Elliptic Divisibility Sequences

This file develops Ward's zero-locus subgroup characterization, degenerate parameter vanishing,
rational-prime divisibility via `rankOfApparition`, and the coprime-index and adjacent-term
coprimality criteria in terms of `IsCoprime b c ∧ IsCoprime c d` for the canonical normalized
elliptic divisibility sequence `normEDS b c d`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.EllipticDivisibility.two_le_of_pos_of_normEDS_eq_zero`,
  `PaperLib.EllipticDivisibility.normEDS_sub_one_ne_zero_of_min_zero`,
  `PaperLib.EllipticDivisibility.normEDS_add_one_ne_zero_of_eq_zero`: lower bound on positive
  zeros and neighbor nonvanishing for `normEDS b c d`.
* `PaperLib.EllipticDivisibility.normEDS_add_mul_eq_zero_iff_of_eq_zero`,
  `PaperLib.EllipticDivisibility.normEDS_eq_zero_iff_dvd_of_min_zero`: periodicity of vanishing
  and exact divisibility characterization by a minimal positive zero.
* `PaperLib.EllipticDivisibility.normEDS_zero_zero_of_two_le_natAbs`,
  `PaperLib.EllipticDivisibility.normEDS_zero_zero_right_of_three_le_natAbs`: degenerate vanishing
  when `b = c = 0` or `c = d = 0`.
* `PaperLib.EllipticDivisibility.normEDS_nondegenerate_iff`,
  `PaperLib.EllipticDivisibility.normEDS_sub_eq_zero_iff`,
  `PaperLib.EllipticDivisibility.normEDS_sub_mem_prime_iff`: iff characterizations of subtraction
  closure of the zero locus over integral domains and prime ideals, and equivalence with
  `c ≠ 0 ∨ d * b ≠ 0`.
* `PaperLib.EllipticDivisibility.int_prime_dvd_normEDS_iff_rankOfApparition_dvd`: prime
  divisibility of `normEDS b c d n` over `ℤ` characterized by `rankOfApparition` modulo `(p)`.
* `PaperLib.EllipticDivisibility.isCoprime_normEDS_of_isCoprime_pair`,
  `PaperLib.EllipticDivisibility.forall_isCoprime_normEDS_iff`,
  `PaperLib.EllipticDivisibility.forall_isCoprime_normEDS_add_one_iff`: coprime-index and
  adjacent-term coprimality criteria in terms of `IsCoprime b c ∧ IsCoprime c d` over any
  commutative ring.

## References

* [M. Ward, *Memoir on elliptic divisibility sequences*][ward1948] (1948), American Journal of
  Mathematics 70(1), 31--74, doi:10.2307/2371930.
* [K. E. Stange, *Elliptic nets and elliptic curves*][stange2011] (2011), Algebra & Number Theory
  5(2), 197--229, doi:10.2140/ant.2011.5.197.

## Tags

elliptic divisibility sequence, rank of apparition, zero locus, coprimality
-/

public section

namespace PaperLib.EllipticDivisibility

open PaperLib.EllipticDivisibilitySequence

section MinZeroNontrivial

variable {R : Type*} [CommRing R] [Nontrivial R] {b c d : R}

/-- Over any nontrivial commutative ring, any positive zero `r` of `normEDS b c d` satisfies
`2 ≤ r`. -/
theorem two_le_of_pos_of_normEDS_eq_zero {r : ℤ} (hr_pos : 0 < r) (hr0 : normEDS b c d r = 0) :
    2 ≤ r := by
  by_contra hr2
  have hr1 : r = 1 := by omega
  rw [hr1, normEDS_one] at hr0
  exact one_ne_zero hr0

/-- Over any nontrivial commutative ring, if `r` is the minimal positive zero of `normEDS b c d`,
then the preceding term `normEDS b c d (r - 1)` is nonzero. -/
theorem normEDS_sub_one_ne_zero_of_min_zero {r : ℤ} (hr_pos : 0 < r)
    (hr0 : normEDS b c d r = 0) (hr_min : ∀ k : ℤ, 0 < k → k < r → normEDS b c d k ≠ 0) :
    normEDS b c d (r - 1) ≠ 0 := by
  have hr2 : 2 ≤ r := two_le_of_pos_of_normEDS_eq_zero hr_pos hr0
  exact hr_min (r - 1) (by omega) (by omega)

end MinZeroNontrivial

section ZeroPeriodicityDomain

variable {D : Type*} [CommRing D] [IsDomain D] {b c d : D}

/-- Over an integral domain with `c ≠ 0 ∨ d * b ≠ 0`, at any zero `r` of `normEDS b c d`, the
succeeding term `normEDS b c d (r + 1)` is nonzero. -/
theorem normEDS_add_one_ne_zero_of_eq_zero (hnd : c ≠ 0 ∨ d * b ≠ 0) {r : ℤ}
    (hr0 : normEDS b c d r = 0) :
    normEDS b c d (r + 1) ≠ 0 :=
  (normEDS_ne_zero_or_succ_ne_zero_iff.mpr hnd r).resolve_left (not_not.mpr hr0)

/-- Over an integral domain with `c ≠ 0 ∨ d * b ≠ 0`, vanishing of `normEDS b c d` is periodic
modulo any zero `r` of `normEDS b c d`. -/
theorem normEDS_add_mul_eq_zero_iff_of_eq_zero (hnd : c ≠ 0 ∨ d * b ≠ 0) {r : ℤ}
    (hr0 : normEDS b c d r = 0) (k q : ℤ) :
    normEDS b c d (k + q * r) = 0 ↔ normEDS b c d k = 0 := by
  rw [← mem_normEDSZeroAddSubgroup_iff hnd, ← mem_normEDSZeroAddSubgroup_iff hnd]
  have hqr : q * r ∈ normEDSZeroAddSubgroup hnd := by
    simpa only [zsmul_eq_mul, Int.cast_id] using
      (normEDSZeroAddSubgroup hnd).zsmul_mem ((mem_normEDSZeroAddSubgroup_iff hnd).mpr hr0) q
  refine ⟨fun hkqr ↦ ?_, fun hk ↦ (normEDSZeroAddSubgroup hnd).add_mem hk hqr⟩
  simpa only [add_sub_cancel_right] using (normEDSZeroAddSubgroup hnd).sub_mem hkqr hqr

/-- Over an integral domain with `c ≠ 0 ∨ d * b ≠ 0`, if `r` is the minimal positive zero of
`normEDS b c d`, then `normEDS b c d n = 0` if and only if `r ∣ n`. -/
theorem normEDS_eq_zero_iff_dvd_of_min_zero (hnd : c ≠ 0 ∨ d * b ≠ 0)
    {r : ℤ} (hr_pos : 0 < r) (hr0 : normEDS b c d r = 0)
    (hr_min : ∀ k : ℤ, 0 < k → k < r → normEDS b c d k ≠ 0) (n : ℤ) :
    normEDS b c d n = 0 ↔ r ∣ n := by
  constructor
  · intro hn
    have hdecomp : n % r + (n / r) * r = n := by
      linarith [Int.mul_ediv_add_emod n r, mul_comm r (n / r)]
    have hmod0 : normEDS b c d (n % r) = 0 := by
      refine (normEDS_add_mul_eq_zero_iff_of_eq_zero hnd hr0 (n % r) (n / r)).mp ?_
      rwa [hdecomp]
    have hmod_nonneg : 0 ≤ n % r := Int.emod_nonneg n hr_pos.ne'
    have hmod_lt : n % r < r := by
      simpa [abs_of_pos hr_pos] using Int.emod_lt_abs n hr_pos.ne'
    have hmod_eq : n % r = 0 := by
      by_contra hne
      exact hr_min (n % r) (by omega) hmod_lt hmod0
    exact ⟨n / r, by linarith [Int.mul_ediv_add_emod n r]⟩
  · rintro ⟨q, rfl⟩
    have hrew : 0 + q * r = r * q := by ring
    rw [← hrew]
    exact (normEDS_add_mul_eq_zero_iff_of_eq_zero hnd hr0 0 q).mpr (normEDS_zero b c d)

end ZeroPeriodicityDomain

section DegenerateZeroLocus

variable {R : Type*} [CommRing R]

private lemma normEDS_eq_zero_of_ge {b c d : R} {k₀ : ℕ} (hk₀ : 2 ≤ k₀)
    (hbase : ∀ k : ℕ, k₀ ≤ k → k < 2 * k₀ → normEDS b c d k = 0) :
    ∀ k : ℕ, k₀ ≤ k → normEDS b c d k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hlt : k < 2 * k₀
    · exact hbase k hk hlt
    · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hm0 : normEDS b c d m = 0 := ih m (by omega) (by omega)
        have hdvd := normEDS_dvd_normEDS_two_mul b c d m
        rw [hm0, zero_dvd_iff] at hdvd
        exact_mod_cast hdvd
      · have hm0 : normEDS b c d m = 0 := ih m (by omega) (by omega)
        have hm1 : normEDS b c d (m + 1 : ℕ) = 0 := ih (m + 1) (by omega) (by omega)
        have hodd := normEDS_odd b c d m
        push_cast at hm1 ⊢
        rw [hodd, hm0, hm1]
        ring

private lemma normEDS_eq_zero_of_le_natAbs {b c d : R} {k₀ : ℕ}
    (hnat : ∀ k : ℕ, k₀ ≤ k → normEDS b c d k = 0) {n : ℤ} (hn : k₀ ≤ n.natAbs) :
    normEDS b c d n = 0 := by
  rcases Int.natAbs_eq n with h | h
  · rw [h]
    exact hnat n.natAbs hn
  · rw [h, normEDS_neg, hnat n.natAbs hn, neg_zero]

/-- Over any commutative ring, when `b = 0` and `c = 0`, `normEDS 0 0 d n = 0` for every integer
`n` with `2 ≤ n.natAbs`. -/
theorem normEDS_zero_zero_of_two_le_natAbs (d : R) {n : ℤ} (hn : 2 ≤ n.natAbs) :
    normEDS 0 0 d n = 0 := by
  refine normEDS_eq_zero_of_le_natAbs (normEDS_eq_zero_of_ge (by omega) fun k hk_lo hk_hi ↦ ?_) hn
  rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> simp

/-- Over any commutative ring, when `c = 0` and `d = 0`, `normEDS b 0 0 n = 0` for every integer
`n` with `3 ≤ n.natAbs`. -/
theorem normEDS_zero_zero_right_of_three_le_natAbs (b : R) {n : ℤ} (hn : 3 ≤ n.natAbs) :
    normEDS b 0 0 n = 0 := by
  refine normEDS_eq_zero_of_le_natAbs (normEDS_eq_zero_of_ge (by omega) fun k hk_lo hk_hi ↦ ?_) hn
  rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl
  · simp
  · simp
  · simpa using normEDS_odd b 0 0 2

end DegenerateZeroLocus

section ZeroSubgroupDomain

variable {D : Type*} [CommRing D] [IsDomain D] {b c d : D}

/-- Over an integral domain, the nondegeneracy condition `(b ≠ 0 ∨ c ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0)`
for `normEDS b c d` is equivalent to `c ≠ 0 ∨ d * b ≠ 0` (the hypothesis of
`normEDSZeroAddSubgroup`). -/
theorem normEDS_nondegenerate_iff :
    ((b ≠ 0 ∨ c ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0)) ↔ (c ≠ 0 ∨ d * b ≠ 0) := by
  by_cases hc : c = 0
  · simp [hc, and_comm]
  · simp [hc]

/-- Over an integral domain, the zero locus of `normEDS b c d` is closed under subtraction if and
only if `(b ≠ 0 ∨ c ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0)`. -/
theorem normEDS_sub_eq_zero_iff :
    (∀ m n : ℤ, normEDS b c d m = 0 → normEDS b c d n = 0 → normEDS b c d (m - n) = 0) ↔
      (b ≠ 0 ∨ c ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0) := by
  refine ⟨fun hsub ↦ ⟨?_, ?_⟩, fun h m n hm hn ↦ ?_⟩
  · by_contra hbc
    push Not at hbc
    rcases hbc with ⟨rfl, rfl⟩
    have h1 : normEDS (0 : D) 0 d (3 - 2) = 0 := hsub 3 2 (by simp) (by simp)
    simp at h1
  · by_contra hcd
    push Not at hcd
    rcases hcd with ⟨rfl, rfl⟩
    have h1 : normEDS b 0 0 (4 - 3) = 0 := hsub 4 3 (by simp) (by simp)
    simp at h1
  · have hnd : c ≠ 0 ∨ d * b ≠ 0 := normEDS_nondegenerate_iff.mp h
    exact (mem_normEDSZeroAddSubgroup_iff hnd).mp
      ((normEDSZeroAddSubgroup hnd).sub_mem
        ((mem_normEDSZeroAddSubgroup_iff hnd).mpr hm)
        ((mem_normEDSZeroAddSubgroup_iff hnd).mpr hn))

end ZeroSubgroupDomain

private lemma prime_nondegenerate_mul {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    {b c d : R} (hbc : b ∉ P ∨ c ∉ P) (hcd : c ∉ P ∨ d ∉ P) :
    c ∉ P ∨ d * b ∉ P := by
  by_cases hc : c ∈ P
  · exact Or.inr fun hdb ↦ (Ideal.IsPrime.mem_or_mem inferInstance hdb).elim
      (fun hd ↦ hcd.resolve_left (not_not.mpr hc) hd)
      (fun hb ↦ hbc.resolve_right (not_not.mpr hc) hb)
  · exact Or.inl hc

section PrimeApparition

/-- Modulo a prime ideal `P`, the set of indices `n : ℤ` with `normEDS b c d n ∈ P` is closed under
subtraction if and only if `(b ∉ P ∨ c ∉ P) ∧ (c ∉ P ∨ d ∉ P)`. -/
theorem normEDS_sub_mem_prime_iff {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    {b c d : R} :
    (∀ m n : ℤ, normEDS b c d m ∈ P → normEDS b c d n ∈ P → normEDS b c d (m - n) ∈ P) ↔
      (b ∉ P ∨ c ∉ P) ∧ (c ∉ P ∨ d ∉ P) := by
  let q := Ideal.Quotient.mk P
  have hmem : ∀ x : R, x ∈ P ↔ q x = 0 := fun x ↦ (Ideal.Quotient.eq_zero_iff_mem (I := P)).symm
  have hW : ∀ k : ℤ, normEDS b c d k ∈ P ↔ normEDS (q b) (q c) (q d) k = 0 := by
    intro k
    rw [hmem, map_normEDS]
  simp_rw [hW, hmem]
  exact normEDS_sub_eq_zero_iff (D := R ⧸ P) (b := q b) (c := q c) (d := q d)

/-- Over `ℤ`, for a prime `p : ℕ` not simultaneously dividing `(b, c)` or `(c, d)`, `(p : ℤ)`
divides `normEDS b c d n` if and only if the rank of apparition modulo `(p)` divides `n`. -/
theorem int_prime_dvd_normEDS_iff_rankOfApparition_dvd {b c d : ℤ} {p : ℕ} (hp : p.Prime)
    (hbc : ¬ ((p : ℤ) ∣ b ∧ (p : ℤ) ∣ c)) (hcd : ¬ ((p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)) (n : ℤ) :
    (p : ℤ) ∣ normEDS b c d n ↔
      (rankOfApparition (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) ∘ normEDS b c d) : ℤ) ∣ n := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp_int
  have hbcP : b ∉ P ∨ c ∉ P := by
    simp only [P, Ideal.mem_span_singleton]
    exact not_and_or.mp hbc
  have hcdP : c ∉ P ∨ d ∉ P := by
    simp only [P, Ideal.mem_span_singleton]
    exact not_and_or.mp hcd
  rw [← Ideal.mem_span_singleton]
  exact normEDS_mem_prime_iff_rankOfApparition_dvd P (prime_nondegenerate_mul P hbcP hcdP) n

end PrimeApparition

section CoprimeCharacterization

variable {R : Type*} [CommRing R] {b c d : R}

/-- Over any commutative ring, if `IsCoprime b c` and `IsCoprime c d`, then coprime integer
indices `m` and `n` produce coprime sequence values `normEDS b c d m` and `normEDS b c d n`. -/
theorem isCoprime_normEDS_of_isCoprime_pair (hbc : IsCoprime b c) (hcd : IsCoprime c d)
    {m n : ℤ} (hmn : IsCoprime m n) :
    IsCoprime (normEDS b c d m) (normEDS b c d n) :=
  isCoprime_normEDS_of_isCoprime (hcd.mul_right hbc.symm) hmn

/-- Over any commutative ring, `normEDS b c d` sends every pair of coprime indices to coprime ring
elements if and only if `IsCoprime b c` and `IsCoprime c d`. -/
theorem forall_isCoprime_normEDS_iff :
    (∀ m n : ℤ, IsCoprime m n → IsCoprime (normEDS b c d m) (normEDS b c d n)) ↔
      IsCoprime b c ∧ IsCoprime c d := by
  constructor
  · intro h
    have h23 : IsCoprime b c := by
      simpa using h 2 3 ⟨-1, 1, by norm_num⟩
    have h34 : IsCoprime c (d * b) := by
      simpa using h 3 4 ⟨-1, 1, by norm_num⟩
    exact ⟨h23, h34.of_mul_right_left⟩
  · rintro ⟨hbc, hcd⟩ m n hmn
    exact isCoprime_normEDS_of_isCoprime_pair hbc hcd hmn

/-- Over any commutative ring, adjacent terms `normEDS b c d n` and `normEDS b c d (n + 1)` are
coprime for all `n : ℤ` if and only if `IsCoprime b c` and `IsCoprime c d`. -/
theorem forall_isCoprime_normEDS_add_one_iff :
    (∀ n : ℤ, IsCoprime (normEDS b c d n) (normEDS b c d (n + 1))) ↔
      IsCoprime b c ∧ IsCoprime c d := by
  rw [isCoprime_normEDS_succ_iff, IsCoprime.mul_right_iff, isCoprime_comm (x := b), and_comm]

-- Internal non-vacuity and sharpness checks on `ℤ`
example (n : ℤ) :
    IsCoprime (normEDS (1 : ℤ) 2 (-1) n) (normEDS (1 : ℤ) 2 (-1) (n + 1)) :=
  forall_isCoprime_normEDS_add_one_iff.mpr ⟨isCoprime_one_left, ⟨1, 1, by norm_num⟩⟩ n

example : ¬ ∀ n : ℤ, IsCoprime (normEDS (2 : ℤ) 2 1 n) (normEDS (2 : ℤ) 2 1 (n + 1)) := by
  intro h
  rcases h 2 with ⟨u, v, huv⟩
  rw [normEDS_two, show (2 : ℤ) + 1 = 3 by rfl, normEDS_three] at huv
  omega

end CoprimeCharacterization

end PaperLib.EllipticDivisibility
