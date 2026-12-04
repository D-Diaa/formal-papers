/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Tactic

public section

namespace PaperLib.NumberTheory.Sieve.Harman.HarmanSieveCore

open Finset

/-!
# Harman's Sieve, Buchstab Identity, and Asymptotic Sieve Minorant Decomposition

This module formalizes the core combinatorial and analytic framework of Harman's prime-detecting
sieve under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sifted integers and weighted sifting functions** `sift A z = S(A, z)` for finite weighted
   sets `A`, together with dilation `A.dilate d` and prime detection in intervals `[z, z^2)`.
2. **Buchstab's identity** (one-step, two-step, and selective Harman decomposition) and
   **positivity / non-negativity of discarded Buchstab sub-sums**.
3. **Legendre's sieve identity**, **Type I and Type II bilinear sums**, and **Harman's
   fundamental theorem** comparing `S(A, z)` with `λ S(B, z)` via asymptotic sieve minorant
   decompositions, together with short-interval prime detection.

## Main definitions

- `PaperLib.NumberTheory.Sieve.Harman.HarmanSieveCore.IsSifted`: predicate `IsSifted z n` that
  `n > 0` has no prime divisor `< z`.
- `PaperLib.NumberTheory.Sieve.Harman.HarmanSieveCore.WeightedSet`: finite weighted set of natural
  numbers (`support` and `weight`), with `WeightedSet.ofFinset` and `WeightedSet.dilate`.
- `PaperLib.NumberTheory.Sieve.Harman.HarmanSieveCore.sift`: sifting function `S(A, z)`.
- `PaperLib.NumberTheory.Sieve.Harman.HarmanSieveCore.divSum`, `typeISum`, `typeIISum`,
  `HasTypeIBound`, `HasTypeIIBound`: congruence sums and Type I / Type II comparison predicates.

## Main results

- `legendre_sieve_identity`: exact Möbius divisor expansion of `S(A, z)`.
- `harman_fundamental_theorem` and `harman_fundamental_theorem_typeI_typeII`: Harman's two-step
  selective sieve minorant theorem.
- `harman_short_interval_prime_detection`: prime-detection lower bound on `(a, b]` when
  `z ≤ a + 1` and `b < z^2`.

## References

* G. Harman, *On the Distribution of αp Modulo One*, J. London Math. Soc. (2) **27** (1983), 9–18.
* G. Harman, *Prime-Detecting Sieves*, LMS Monographs **33**, Princeton Univ. Press, 2007.
* J. Friedlander and H. Iwaniec, *Opera de Cribro*, AMS Colloq. Publ. **57**, 2010.

## Tags

sieve theory, Harman sieve, Buchstab identity, Legendre identity, Type I, Type II
-/

/-! ## Section 1: Sifted Numbers, Primorials, and Weighted Sifting Functions -/

/-- A positive integer `n` is `z`-sifted if `0 < n` and it has no prime divisor strictly less
than `z`. -/
def IsSifted (z n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ Nat.primesBelow z, ¬ p ∣ n

instance (z n : ℕ) : Decidable (IsSifted z n) :=
  inferInstanceAs (Decidable (0 < n ∧ ∀ p ∈ Nat.primesBelow z, ¬ p ∣ n))

/-- The primorial `P(z) = ∏_{p < z, p prime} p`. -/
def primorial (z : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesBelow z, p

/-- The set of primes `p` satisfying `w ≤ p < z`. -/
def primesIn (w z : ℕ) : Finset ℕ :=
  (Nat.primesBelow z).filter (w ≤ ·)

/-- Indicator function of `z`-sifted integers as a real-valued sequence. -/
def siftIndicator (z n : ℕ) : ℝ :=
  if IsSifted z n then 1 else 0

/-- A finite weighted set of natural numbers for sieving, specified by a finite support and a
real-valued weight function. -/
@[ext]
structure WeightedSet where
  /-- The finite support of natural numbers in the weighted set. -/
  support : Finset ℕ
  /-- The real-valued weight assigned to each natural number. -/
  weight : ℕ → ℝ

/-- A weighted set is nonnegative if its weights are nonnegative on its support. -/
def WeightedSet.IsNonneg (A : WeightedSet) : Prop :=
  ∀ n ∈ A.support, 0 ≤ A.weight n

/-- A weighted set is positively supported if every element of its support is positive. -/
def WeightedSet.IsPosSupported (A : WeightedSet) : Prop :=
  ∀ n ∈ A.support, 0 < n

/-- The unweighted (indicator weight `1`) `WeightedSet` associated with a `Finset ℕ`. -/
@[expose] def WeightedSet.ofFinset (S : Finset ℕ) : WeightedSet where
  support := S
  weight := fun _ => 1

/-- The dilated weighted set `A_d = { m : d * m ∈ A }` with inherited weight `m ↦ w(d * m)`. -/
@[expose] def WeightedSet.dilate (A : WeightedSet) (d : ℕ) : WeightedSet where
  support := (A.support.filter (fun n => d ∣ n)).image (fun n => n / d)
  weight := fun m => A.weight (d * m)

/-- The sifting function `S(A, z) = ∑_{n ∈ A, (n, P(z)) = 1} w(n)`. -/
def sift (A : WeightedSet) (z : ℕ) : ℝ :=
  ∑ n ∈ A.support.filter (IsSifted z), A.weight n

/-- Product characterization of the primorial `P(z)`. -/
lemma primorial_eq_prod (z : ℕ) :
    primorial z = ∏ p ∈ Nat.primesBelow z, p := by
  unfold primorial
  rfl

/-- Pointwise evaluation of `siftIndicator`. -/
lemma siftIndicator_apply (z n : ℕ) :
    siftIndicator z n = if IsSifted z n then 1 else 0 := by
  unfold siftIndicator
  rfl

/-- Characterization of `WeightedSet.IsNonneg`. -/
lemma WeightedSet.isNonneg_iff (A : WeightedSet) :
    A.IsNonneg ↔ ∀ n ∈ A.support, 0 ≤ A.weight n := by
  unfold WeightedSet.IsNonneg
  rfl

/-- Characterization of `WeightedSet.IsPosSupported`. -/
lemma WeightedSet.isPosSupported_iff (A : WeightedSet) :
    A.IsPosSupported ↔ ∀ n ∈ A.support, 0 < n := by
  unfold WeightedSet.IsPosSupported
  rfl

/-- Sum characterization of the sifting function `sift A z`. -/
lemma sift_eq_sum (A : WeightedSet) (z : ℕ) :
    sift A z = ∑ n ∈ A.support.filter (IsSifted z), A.weight n := by
  unfold sift
  rfl

lemma isSifted_iff (z n : ℕ) :
    IsSifted z n ↔ 0 < n ∧ ∀ p : ℕ, p.Prime → p < z → ¬ p ∣ n := by
  simp only [IsSifted, Nat.mem_primesBelow, and_imp]
  tauto

lemma isSifted_iff_minFac (z n : ℕ) :
    IsSifted z n ↔ 0 < n ∧ (n = 1 ∨ z ≤ n.minFac) := by
  rw [isSifted_iff]
  refine ⟨fun ⟨hpos, h⟩ => ⟨hpos, ?_⟩, fun ⟨hpos, h⟩ => ⟨hpos, ?_⟩⟩
  · by_cases hn : n = 1
    · exact Or.inl hn
    · right
      by_contra hlt
      exact h n.minFac (Nat.minFac_prime hn) (by omega) (Nat.minFac_dvd n)
  · intro p hp hpz hpd
    rcases h with rfl | hle
    · exact hp.not_dvd_one hpd
    · have := Nat.minFac_le_of_dvd hp.two_le hpd
      omega

@[simp] lemma isSifted_one (z : ℕ) : IsSifted z 1 := by
  rw [isSifted_iff_minFac]
  exact ⟨Nat.one_pos, Or.inl rfl⟩

@[simp] lemma not_isSifted_zero (z : ℕ) : ¬ IsSifted z 0 := by
  simp [IsSifted]

lemma isSifted_of_le_two {z n : ℕ} (hz : z ≤ 2) : IsSifted z n ↔ 0 < n := by
  rw [isSifted_iff]
  refine ⟨fun h => h.1, fun hn => ⟨hn, fun p hp hpz => ?_⟩⟩
  have := hp.two_le
  omega

lemma isSifted_antitone {w z n : ℕ} (hwz : w ≤ z) (h : IsSifted z n) : IsSifted w n := by
  rw [isSifted_iff] at h ⊢
  exact ⟨h.1, fun p hp hpw => h.2 p hp (lt_of_lt_of_le hpw hwz)⟩

lemma isSifted_prime_self {p : ℕ} (hp : p.Prime) : IsSifted p p := by
  rw [isSifted_iff_minFac]
  exact ⟨hp.pos, Or.inr (le_of_eq hp.minFac_eq.symm)⟩

lemma minFac_mul_eq_of_isSifted {p m : ℕ} (hp : p.Prime) (hm : IsSifted p m) :
    (p * m).minFac = p := by
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m)) ?_
  have hne : p * m ≠ 1 := by
    have hm1 : 1 ≤ m := hm.1
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hq : (p * m).minFac.Prime := Nat.minFac_prime hne
  rcases hq.dvd_mul.mp (Nat.minFac_dvd (p * m)) with hqp | hqm
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
  · by_contra hlt
    exact ((isSifted_iff p m).mp hm).2 _ hq (not_le.mp hlt) hqm

lemma isSifted_div_minFac {n : ℕ} (hn0 : 0 < n) (_hn1 : n ≠ 1) :
    IsSifted n.minFac (n / n.minFac) := by
  rw [isSifted_iff]
  refine ⟨Nat.div_pos (Nat.minFac_le hn0) (Nat.minFac_pos n), fun p hp hplt hpd => ?_⟩
  have hpn : p ∣ n := dvd_trans hpd (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
  have hle : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpn
  omega

lemma isSifted_prime_detection {z n : ℕ} (hn1 : 1 < n) (hzn : z ≤ n) (hnz : n < z * z) :
    IsSifted z n ↔ n.Prime := by
  rw [isSifted_iff_minFac]
  constructor
  · rintro ⟨hn0, rfl | hzmin⟩
    · omega
    · by_contra hnp
      have hsq := Nat.minFac_sq_le_self hn0 hnp
      rw [sq] at hsq
      have hzz : z * z ≤ n.minFac * n.minFac := Nat.mul_le_mul hzmin hzmin
      omega
  · intro hp
    exact ⟨hp.pos, Or.inr (hp.minFac_eq.symm ▸ hzn)⟩

lemma primorial_pos (z : ℕ) : 0 < primorial z := by
  unfold primorial
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primesBelow hp).pos)

lemma isSifted_iff_coprime_primorial {z n : ℕ} (hn : 0 < n) :
    IsSifted z n ↔ Nat.Coprime n (primorial z) := by
  unfold IsSifted primorial
  constructor
  · rintro ⟨_, h⟩
    refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
    exact ((Nat.prime_of_mem_primesBelow hp).coprime_iff_not_dvd.mpr (h p hp)).symm
  · intro hcop
    refine ⟨hn, fun p hp hpn => ?_⟩
    have hpp : p ∣ ∏ q ∈ Nat.primesBelow z, q := Finset.dvd_prod_of_mem _ hp
    exact (Nat.prime_of_mem_primesBelow hp).not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn hpp)

lemma mem_primesIn {w z p : ℕ} : p ∈ primesIn w z ↔ p.Prime ∧ w ≤ p ∧ p < z := by
  simp only [primesIn, Finset.mem_filter, Nat.mem_primesBelow]
  tauto

lemma primesIn_eq_empty_of_le {w z : ℕ} (hzw : z ≤ w) : primesIn w z = ∅ := by
  ext p
  simp only [mem_primesIn, Finset.notMem_empty, iff_false, not_and]
  intro _ hwp hpz
  omega

lemma abs_siftIndicator_le_one (z n : ℕ) : |siftIndicator z n| ≤ 1 := by
  unfold siftIndicator
  split_ifs <;> norm_num

lemma mem_dilate_support_iff (A : WeightedSet) {d m : ℕ} (hd : 0 < d) :
    m ∈ (A.dilate d).support ↔ d * m ∈ A.support := by
  simp only [WeightedSet.dilate, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨n, ⟨hn, hdvd⟩, rfl⟩
    rwa [Nat.mul_div_cancel' hdvd]
  · intro h
    exact ⟨d * m, ⟨h, dvd_mul_right d m⟩, Nat.mul_div_cancel_left m hd⟩

lemma dilate_one (A : WeightedSet) : A.dilate 1 = A := by
  cases A with
  | mk support weight =>
    simp only [WeightedSet.dilate]
    congr 1
    · ext m
      simp
    · funext m
      simp

lemma dilate_dilate (A : WeightedSet) {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    (A.dilate d).dilate e = A.dilate (d * e) := by
  have hde : 0 < d * e := Nat.mul_pos hd he
  have hsupp : ((A.dilate d).dilate e).support = (A.dilate (d * e)).support := by
    ext m
    rw [mem_dilate_support_iff _ he, mem_dilate_support_iff _ hd,
      mem_dilate_support_iff _ hde, mul_assoc]
  have hwt : ((A.dilate d).dilate e).weight = (A.dilate (d * e)).weight := by
    funext m
    simp only [WeightedSet.dilate, mul_assoc]
  cases h1 : (A.dilate d).dilate e
  cases h2 : A.dilate (d * e)
  simp only [h1, h2] at hsupp hwt
  rw [hsupp, hwt]

lemma isNonneg_dilate {A : WeightedSet} (hA : A.IsNonneg) {d : ℕ} (hd : 0 < d) :
    (A.dilate d).IsNonneg := by
  intro m hm
  rw [mem_dilate_support_iff A hd] at hm
  exact hA (d * m) hm

lemma isPosSupported_dilate {A : WeightedSet} (hA : A.IsPosSupported) {d : ℕ} (hd : 0 < d) :
    (A.dilate d).IsPosSupported := by
  intro m hm
  rw [mem_dilate_support_iff A hd] at hm
  have hdm := hA (d * m) hm
  exact Nat.pos_of_mul_pos_left hdm

@[simp] lemma WeightedSet.ofFinset_support (S : Finset ℕ) :
    (WeightedSet.ofFinset S).support = S := rfl

@[simp] lemma WeightedSet.ofFinset_weight (S : Finset ℕ) (n : ℕ) :
    (WeightedSet.ofFinset S).weight n = 1 := rfl

@[simp] lemma WeightedSet.dilate_support (A : WeightedSet) (d : ℕ) :
    (A.dilate d).support = (A.support.filter (fun n => d ∣ n)).image (fun n => n / d) := rfl

@[simp] lemma WeightedSet.dilate_weight (A : WeightedSet) (d m : ℕ) :
    (A.dilate d).weight m = A.weight (d * m) := rfl

lemma isNonneg_ofFinset (S : Finset ℕ) : (WeightedSet.ofFinset S).IsNonneg := by
  intro _ _
  norm_num [WeightedSet.ofFinset]

lemma isPosSupported_ofFinset_iff (S : Finset ℕ) :
    (WeightedSet.ofFinset S).IsPosSupported ↔ ∀ n ∈ S, 0 < n :=
  Iff.rfl

lemma isPosSupported_ofFinset {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) :
    (WeightedSet.ofFinset S).IsPosSupported :=
  hS

lemma sift_nonneg {A : WeightedSet} (hA : A.IsNonneg) (z : ℕ) : 0 ≤ sift A z := by
  unfold sift
  exact Finset.sum_nonneg (fun n hn => hA n (Finset.mem_filter.mp hn).1)

lemma sift_antitone {A : WeightedSet} (hA : A.IsNonneg) {w z : ℕ} (hwz : w ≤ z) :
    sift A z ≤ sift A w := by
  unfold sift
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => hA n (Finset.mem_filter.mp hn).1)
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, isSifted_antitone hwz hn.2⟩

lemma sift_of_le_two (A : WeightedSet) {z : ℕ} (hz : z ≤ 2) :
    sift A z = ∑ n ∈ A.support.filter (0 < ·), A.weight n := by
  unfold sift
  congr 1
  ext n
  simp [isSifted_of_le_two hz]

lemma sift_ofFinset_eq_card (S : Finset ℕ) (z : ℕ) :
    sift (WeightedSet.ofFinset S) z = ((S.filter (IsSifted z)).card : ℝ) := by
  simp [sift, WeightedSet.ofFinset]

lemma sift_ofFinset_prime_detection (S : Finset ℕ) (z : ℕ)
    (hS : ∀ n ∈ S, 1 < n ∧ z ≤ n ∧ n < z * z) :
    sift (WeightedSet.ofFinset S) z = ((S.filter Nat.Prime).card : ℝ) := by
  rw [sift_ofFinset_eq_card]
  congr 2
  ext n
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hn, hs⟩
    have h := hS n hn
    exact ⟨hn, (isSifted_prime_detection h.1 h.2.1 h.2.2).mp hs⟩
  · rintro ⟨hn, hp⟩
    have h := hS n hn
    exact ⟨hn, (isSifted_prime_detection h.1 h.2.1 h.2.2).mpr hp⟩

/-! ## Section 2: Buchstab's Identity and Positivity of Discarded Sub-Sums -/

lemma sift_sub_sift_eq_sum_filter (A : WeightedSet) {w z : ℕ} (hwz : w ≤ z) :
    sift A w - sift A z =
      ∑ n ∈ A.support.filter (fun n => IsSifted w n ∧ ¬ IsSifted z n), A.weight n := by
  unfold sift
  have hpart := Finset.sum_filter_add_sum_filter_not (A.support.filter (IsSifted w))
    (IsSifted z) A.weight
  have h1 : (A.support.filter (IsSifted w)).filter (IsSifted z) =
      A.support.filter (IsSifted z) := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hn, _⟩, hz⟩ => ⟨hn, hz⟩, fun ⟨hn, hz⟩ => ⟨⟨hn, isSifted_antitone hwz hz⟩, hz⟩⟩
  have h2 : (A.support.filter (IsSifted w)).filter (fun n => ¬ IsSifted z n) =
      A.support.filter (fun n => IsSifted w n ∧ ¬ IsSifted z n) := by
    rw [Finset.filter_filter]
  rw [h1, h2] at hpart
  linarith

lemma mem_filter_isSifted_and_not_iff (A : WeightedSet) {w z n : ℕ} (_hwz : w ≤ z) :
    n ∈ A.support.filter (fun n => IsSifted w n ∧ ¬ IsSifted z n) ↔
      n ∈ A.support ∧ 0 < n ∧ n ≠ 1 ∧ n.minFac ∈ primesIn w z := by
  simp only [Finset.mem_filter, isSifted_iff_minFac, mem_primesIn]
  constructor
  · rintro ⟨hnA, ⟨hn0, hw⟩, hnot⟩
    have hn1 : n ≠ 1 := fun h => hnot ⟨hn0, Or.inl h⟩
    have hmin_lt : n.minFac < z := by
      by_contra hle
      exact hnot ⟨hn0, Or.inr (Nat.le_of_not_lt hle)⟩
    exact ⟨hnA, hn0, hn1, Nat.minFac_prime hn1, hw.resolve_left hn1, hmin_lt⟩
  · rintro ⟨hnA, hn0, hn1, _, hw, hz⟩
    refine ⟨hnA, ⟨hn0, Or.inr hw⟩, ?_⟩
    rintro ⟨_, rfl | hle⟩
    · exact hn1 rfl
    · omega

lemma sum_minFac_fiber_eq_sift_dilate (A : WeightedSet) {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ A.support.filter (fun n => 0 < n ∧ n ≠ 1 ∧ n.minFac = p), A.weight n =
      sift (A.dilate p) p := by
  symm
  unfold sift
  refine Finset.sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    rcases hm with ⟨hm_supp, hm_sift⟩
    rw [mem_dilate_support_iff A hp.pos] at hm_supp
    have hm_pos : 0 < m := hm_sift.1
    have hp2 : 2 ≤ p := hp.two_le
    refine ⟨hm_supp, Nat.mul_pos hp.pos hm_pos, ?_, minFac_mul_eq_of_isSifted hp hm_sift⟩
    nlinarith
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro n hn
    simp only [Finset.mem_filter] at hn
    rcases hn with ⟨hn_supp, hn0, hn1, hn_min⟩
    have hpn : p ∣ n := hn_min ▸ Nat.minFac_dvd n
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
    refine ⟨n / p, ?_, hmul⟩
    simp only [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [mem_dilate_support_iff A hp.pos, hmul]
      exact hn_supp
    · have hs := isSifted_div_minFac hn0 hn1
      rwa [hn_min] at hs
  · intro m _
    rfl

/-- **Buchstab's Identity**: for `w ≤ z`,
`S(A, z) = S(A, w) - ∑_{w ≤ p < z} S(A_p, p)`. -/
theorem buchstab_identity (A : WeightedSet) {w z : ℕ} (hwz : w ≤ z) :
    sift A z = sift A w - ∑ p ∈ primesIn w z, sift (A.dilate p) p := by
  have hsub : sift A w - sift A z = ∑ p ∈ primesIn w z, sift (A.dilate p) p := by
    rw [sift_sub_sift_eq_sum_filter A hwz]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) (t := primesIn w z)]
    · refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [← sum_minFac_fiber_eq_sift_dilate A (mem_primesIn.mp hp).1]
      congr 1
      ext n
      rw [Finset.mem_filter, mem_filter_isSifted_and_not_iff A hwz, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hnA, hn0, hn1, _⟩, hnp⟩
        exact ⟨hnA, hn0, hn1, hnp⟩
      · rintro ⟨hnA, hn0, hn1, hnp⟩
        exact ⟨⟨hnA, hn0, hn1, hnp ▸ hp⟩, hnp⟩
    · intro n hn
      exact ((mem_filter_isSifted_and_not_iff A hwz).mp hn).2.2.2
  linarith

/-- **Two-Step Buchstab Identity**: iterating Buchstab's identity once more down to `w₂ ≤ w₁ ≤ z`,
`S(A, z) = S(A, w₁) - ∑_{w₁ ≤ p < z} S(A_p, w₂) + ∑_{w₁ ≤ p < z} ∑_{w₂ ≤ q < p} S(A_{pq}, q)`. -/
theorem buchstab_identity_two_step (A : WeightedSet) {w₁ w₂ z : ℕ}
    (hw₂₁ : w₂ ≤ w₁) (hw₁z : w₁ ≤ z) :
    sift A z = sift A w₁
      - ∑ p ∈ primesIn w₁ z, sift (A.dilate p) w₂
      + ∑ p ∈ primesIn w₁ z, ∑ q ∈ primesIn w₂ p, sift (A.dilate (p * q)) q := by
  rw [buchstab_identity A hw₁z]
  have hsum : ∑ p ∈ primesIn w₁ z, sift (A.dilate p) p =
      ∑ p ∈ primesIn w₁ z, sift (A.dilate p) w₂ -
      ∑ p ∈ primesIn w₁ z, ∑ q ∈ primesIn w₂ p, sift (A.dilate (p * q)) q := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have ⟨hp_prime, hwp, _⟩ := mem_primesIn.mp hp
    rw [buchstab_identity (A.dilate p) (le_trans hw₂₁ hwp)]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [dilate_dilate A hp_prime.pos (mem_primesIn.mp hq).1.pos]
  rw [hsum]
  ring

/-- **Selective (Harman) Buchstab Decomposition**: splitting `primesIn w₁ z` into a region `G₁`
kept at stage 1 and its complement `primesIn w₁ z \ G₁` decomposed further down to `w₂`. -/
theorem buchstab_selective_decomposition (A : WeightedSet) {w₁ w₂ z : ℕ}
    (hw₂₁ : w₂ ≤ w₁) (hw₁z : w₁ ≤ z) (G₁ : Finset ℕ) (hG₁ : G₁ ⊆ primesIn w₁ z) :
    sift A z = sift A w₁
      - ∑ p ∈ G₁, sift (A.dilate p) p
      - ∑ p ∈ primesIn w₁ z \ G₁, sift (A.dilate p) w₂
      + ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p, sift (A.dilate (p * q)) q := by
  rw [buchstab_identity A hw₁z, ← Finset.sum_sdiff hG₁]
  have h_sdiff : ∑ p ∈ primesIn w₁ z \ G₁, sift (A.dilate p) p =
      ∑ p ∈ primesIn w₁ z \ G₁, sift (A.dilate p) w₂ -
        ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p, sift (A.dilate (p * q)) q := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p ∈ primesIn w₁ z := (Finset.mem_sdiff.mp hp).1
    rcases mem_primesIn.mp hp' with ⟨hp_prime, hw₁p, _⟩
    rw [buchstab_identity (A.dilate p) (le_trans hw₂₁ hw₁p)]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_prime : q.Prime := (mem_primesIn.mp hq).1
    rw [dilate_dilate A hp_prime.pos hq_prime.pos]
  rw [h_sdiff]
  ring

/-- Non-negativity of a single-stage Buchstab sub-sum for nonnegative weights. -/
lemma buchstab_subsum_nonneg (A : WeightedSet) (hA : A.IsNonneg) (R : Finset ℕ)
    (hR : ∀ p ∈ R, 0 < p) :
    0 ≤ ∑ p ∈ R, sift (A.dilate p) p := by
  exact Finset.sum_nonneg (fun p hp => sift_nonneg (isNonneg_dilate hA (hR p hp)) p)

/-- Non-negativity of a double-stage Buchstab sub-sum for nonnegative weights. -/
lemma buchstab_double_subsum_nonneg (A : WeightedSet) (hA : A.IsNonneg) (S : Finset ℕ)
    (R : ℕ → Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hR : ∀ p ∈ S, ∀ q ∈ R p, 0 < q) :
    0 ≤ ∑ p ∈ S, ∑ q ∈ R p, sift (A.dilate (p * q)) q := by
  refine Finset.sum_nonneg (fun p hp => Finset.sum_nonneg (fun q hq => ?_))
  exact sift_nonneg (isNonneg_dilate hA (Nat.mul_pos (hS p hp) (hR p hp q hq))) q

/-- **Positivity-based Upper Bound**: discarding any nonnegative subset of primes in Buchstab's
identity yields an upper bound on `S(A, z)`. -/
theorem buchstab_upper_bound_discard (A : WeightedSet) (hA : A.IsNonneg) {w z : ℕ}
    (hwz : w ≤ z) (R : Finset ℕ) (hR : R ⊆ primesIn w z) :
    sift A z ≤ sift A w - ∑ p ∈ R, sift (A.dilate p) p := by
  rw [buchstab_identity A hwz, ← Finset.sum_sdiff hR]
  have hnonneg : 0 ≤ ∑ p ∈ primesIn w z \ R, sift (A.dilate p) p :=
    buchstab_subsum_nonneg A hA (primesIn w z \ R) (fun p hp =>
      (mem_primesIn.mp (Finset.mem_sdiff.mp hp).1).1.pos)
  linarith

/-- **Selective Buchstab Minorant**: discarding the nonnegative double sub-sum over
`q ∈ primesIn w₂ p \ G₂ p` in the selective Buchstab decomposition yields a lower bound on
`S(A, z)`. -/
theorem buchstab_selective_minorant (A : WeightedSet) (hA : A.IsNonneg) {w₁ w₂ z : ℕ}
    (hw₂₁ : w₂ ≤ w₁) (hw₁z : w₁ ≤ z) (G₁ : Finset ℕ) (hG₁ : G₁ ⊆ primesIn w₁ z)
    (G₂ : ℕ → Finset ℕ) (hG₂ : ∀ p, G₂ p ⊆ primesIn w₂ p) :
    sift A w₁
      - ∑ p ∈ G₁, sift (A.dilate p) p
      - ∑ p ∈ primesIn w₁ z \ G₁, sift (A.dilate p) w₂
      + ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (A.dilate (p * q)) q
      ≤ sift A z := by
  rw [buchstab_selective_decomposition A hw₂₁ hw₁z G₁ hG₁]
  suffices h :
      ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (A.dilate (p * q)) q ≤
      ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p, sift (A.dilate (p * q)) q by
    linarith
  refine Finset.sum_le_sum fun p hp => ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (hG₂ p) fun q hq _ => ?_
  have hp_pos : 0 < p := (mem_primesIn.mp (Finset.mem_sdiff.mp hp).1).1.pos
  have hq_pos : 0 < q := (mem_primesIn.mp hq).1.pos
  exact sift_nonneg (isNonneg_dilate hA (Nat.mul_pos hp_pos hq_pos)) q

/-! ## Section 3: Legendre's Identity, Type I and Type II Bilinear Sums -/

/-- The congruence sum `|A_d| = ∑_{n ∈ A, d ∣ n} w(n)`. -/
def divSum (A : WeightedSet) (d : ℕ) : ℝ :=
  ∑ n ∈ A.support.filter (d ∣ ·), A.weight n

/-- A Type I (linear) bilinear sum `∑_{d ∈ D} a_d ∑_{n ∈ A, d ∣ n} w(n)`. -/
def typeISum (A : WeightedSet) (a : ℕ → ℝ) (D : Finset ℕ) : ℝ :=
  ∑ d ∈ D, a d * divSum A d

/-- A Type II (general bilinear) sum `∑_{d ∈ D} a_d ∑_{m ∈ A_d} b_m w(d * m)`. -/
def typeIISum (A : WeightedSet) (a b : ℕ → ℝ) (D : Finset ℕ) : ℝ :=
  ∑ d ∈ D, a d * ∑ m ∈ (A.dilate d).support, b m * (A.dilate d).weight m

/-- Type I asymptotic estimate up to level `M` comparing `A` with `λ B` within error `E₁`. -/
def HasTypeIBound (A B : WeightedSet) (lam : ℝ) (M : ℕ) (E₁ : ℝ) : Prop :=
  ∀ a : ℕ → ℝ, (∀ d ∈ Finset.Icc 1 M, |a d| ≤ 1) →
    |typeISum A a (Finset.Icc 1 M) - lam * typeISum B a (Finset.Icc 1 M)| ≤ E₁

/-- Type II asymptotic estimate on a divisor set `D` comparing `A` with `λ B` within error `E₂`. -/
def HasTypeIIBound (A B : WeightedSet) (lam : ℝ) (D : Finset ℕ) (E₂ : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, (∀ d ∈ D, |a d| ≤ 1) → (∀ m : ℕ, |b m| ≤ 1) →
    |typeIISum A a b D - lam * typeIISum B a b D| ≤ E₂

lemma divSum_eq_sum_dilate (A : WeightedSet) {d : ℕ} (_hd : 0 < d) :
    divSum A d = ∑ m ∈ (A.dilate d).support, (A.dilate d).weight m := by
  unfold divSum WeightedSet.dilate
  dsimp only
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    have hdn : d ∣ n := (Finset.mem_filter.mp hn).2
    rw [Nat.mul_div_cancel' hdn]
  · intro n₁ hn₁ n₂ hn₂ h
    dsimp only at h
    simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, h]

/-- Congruence sum characterization `divSum A d`. -/
lemma divSum_eq_sum (A : WeightedSet) (d : ℕ) :
    divSum A d = ∑ n ∈ A.support.filter (d ∣ ·), A.weight n := by
  unfold divSum
  rfl

/-- Congruence count for an unweighted finite set `WeightedSet.ofFinset S`. -/
lemma divSum_ofFinset (S : Finset ℕ) (d : ℕ) :
    divSum (WeightedSet.ofFinset S) d = ((S.filter (d ∣ ·)).card : ℝ) := by
  simp [divSum, WeightedSet.ofFinset]

/-- Definitional expansion of `typeISum` as a weighted sum of `divSum`. -/
lemma typeISum_eq_sum (A : WeightedSet) (a : ℕ → ℝ) (D : Finset ℕ) :
    typeISum A a D = ∑ d ∈ D, a d * divSum A d := by
  unfold typeISum
  rfl

/-- Definitional expansion of `typeIISum` as a bilinear dilated sum. -/
lemma typeIISum_eq_sum (A : WeightedSet) (a b : ℕ → ℝ) (D : Finset ℕ) :
    typeIISum A a b D =
      ∑ d ∈ D, a d * ∑ m ∈ (A.dilate d).support, b m * (A.dilate d).weight m := by
  unfold typeIISum
  rfl

/-- Characterization of `HasTypeIBound A B lam M E₁`. -/
lemma hasTypeIBound_iff (A B : WeightedSet) (lam : ℝ) (M : ℕ) (E₁ : ℝ) :
    HasTypeIBound A B lam M E₁ ↔
      ∀ a : ℕ → ℝ, (∀ d ∈ Finset.Icc 1 M, |a d| ≤ 1) →
        |typeISum A a (Finset.Icc 1 M) - lam * typeISum B a (Finset.Icc 1 M)| ≤ E₁ := by
  unfold HasTypeIBound
  rfl

/-- Characterization of `HasTypeIIBound A B lam D E₂`. -/
lemma hasTypeIIBound_iff (A B : WeightedSet) (lam : ℝ) (D : Finset ℕ) (E₂ : ℝ) :
    HasTypeIIBound A B lam D E₂ ↔
      ∀ a b : ℕ → ℝ, (∀ d ∈ D, |a d| ≤ 1) → (∀ m : ℕ, |b m| ≤ 1) →
        |typeIISum A a b D - lam * typeIISum B a b D| ≤ E₂ := by
  unfold HasTypeIIBound
  rfl

/-- Uniform pointwise `divSum` discrepancy `|divSum A d - λ divSum B d| ≤ C` for `1 ≤ d ≤ M`
yields `HasTypeIBound A B λ M (C * M)`. -/
lemma hasTypeIBound_of_divSum_bound (A B : WeightedSet) (lam C : ℝ) (M : ℕ)
    (hdiv : ∀ d ∈ Finset.Icc 1 M, |divSum A d - lam * divSum B d| ≤ C) :
    HasTypeIBound A B lam M (C * (M : ℝ)) := by
  intro a ha
  unfold typeISum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ d ∈ Finset.Icc 1 M, (a d * divSum A d - lam * (a d * divSum B d))|
      ≤ ∑ d ∈ Finset.Icc 1 M, |a d * divSum A d - lam * (a d * divSum B d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 M, C := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hfac :
            a d * divSum A d - lam * (a d * divSum B d) =
              a d * (divSum A d - lam * divSum B d) := by ring
        rw [hfac, abs_mul]
        calc
          |a d| * |divSum A d - lam * divSum B d|
            ≤ 1 * C := mul_le_mul (ha d hd) (hdiv d hd) (abs_nonneg _) zero_le_one
          _ = C := one_mul C
    _ = C * (M : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

lemma sum_moebius_divisors_gcd_eq_siftIndicator {z n : ℕ} (hn : 0 < n) :
    ∑ d ∈ (Nat.gcd n (primorial z)).divisors, (ArithmeticFunction.moebius d : ℝ) =
      siftIndicator z n := by
  have hpos : 0 < Nat.gcd n (primorial z) := Nat.gcd_pos_of_pos_left (primorial z) hn
  have h1 := congr_arg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n (primorial z)))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
  have h2 : ∑ x ∈ (Nat.gcd n (primorial z)).divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ d ∈ (Nat.gcd n (primorial z)).divisors, ArithmeticFunction.moebius d := by
    rw [← Nat.sum_divisorsAntidiagonal (f := fun a _ => ArithmeticFunction.moebius a)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : x.2 ≠ 0 := by
      intro h0
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have := hx.1
      rw [h0, mul_zero] at this
      omega
    simp [ArithmeticFunction.zeta_apply, hx2]
  rw [h2] at h1
  have hR : (∑ d ∈ (Nat.gcd n (primorial z)).divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if Nat.gcd n (primorial z) = 1 then 1 else 0 := by
    rw [← Int.cast_sum, h1]
    split_ifs <;> simp
  rw [hR, siftIndicator]
  by_cases h : IsSifted z n
  · have hc : Nat.gcd n (primorial z) = 1 := (isSifted_iff_coprime_primorial hn).mp h
    simp [h, hc]
  · have hc : Nat.gcd n (primorial z) ≠ 1 :=
      fun h1 => h ((isSifted_iff_coprime_primorial hn).mpr h1)
    simp [h, hc]

/-- **Legendre's Sieve Identity**: for any positively supported weighted set `A`,
`S(A, z) = ∑_{d ∣ P(z)} μ(d) |A_d|`. -/
theorem legendre_sieve_identity (A : WeightedSet) (hA : A.IsPosSupported) (z : ℕ) :
    sift A z = typeISum A (fun d => (ArithmeticFunction.moebius d : ℝ)) (primorial z).divisors := by
  unfold sift typeISum divSum
  have hpz : primorial z ≠ 0 := (primorial_pos z).ne'
  calc
    ∑ n ∈ A.support.filter (IsSifted z), A.weight n
        = ∑ n ∈ A.support, siftIndicator z n * A.weight n := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          unfold siftIndicator
          split_ifs <;> simp
    _ = ∑ n ∈ A.support,
          (∑ d ∈ (Nat.gcd n (primorial z)).divisors, (ArithmeticFunction.moebius d : ℝ)) *
            A.weight n := by
          refine Finset.sum_congr rfl (fun n hn => ?_)
          rw [sum_moebius_divisors_gcd_eq_siftIndicator (hA n hn)]
    _ = ∑ n ∈ A.support,
          ∑ d ∈ (primorial z).divisors,
            if d ∣ n then (ArithmeticFunction.moebius d : ℝ) * A.weight n else 0 := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          have hdiv : (Nat.gcd n (primorial z)).divisors =
              (primorial z).divisors.filter (· ∣ n) := by
            ext d
            simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff,
              Nat.gcd_ne_zero_right hpz, hpz, ne_eq, not_false_eq_true, and_true]
            tauto
          rw [hdiv, Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          split_ifs <;> simp
    _ = ∑ d ∈ (primorial z).divisors,
          ∑ n ∈ A.support,
            if d ∣ n then (ArithmeticFunction.moebius d : ℝ) * A.weight n else 0 :=
          Finset.sum_comm
    _ = ∑ d ∈ (primorial z).divisors,
          (ArithmeticFunction.moebius d : ℝ) * ∑ n ∈ A.support.filter (d ∣ ·), A.weight n := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [← Finset.sum_filter, Finset.mul_sum]

lemma sum_sift_dilate_eq_typeIISum (A : WeightedSet) (D : Finset ℕ) (w : ℕ) :
    ∑ d ∈ D, sift (A.dilate d) w = typeIISum A (fun _ => 1) (siftIndicator w) D := by
  simp only [typeIISum, sift, siftIndicator, ite_mul, one_mul, zero_mul, Finset.sum_filter]

/-- **Type I Comparison for Sifted Counts**: a Type I bound up to `M ≥ P(w)` yields an
asymptotic comparison `|S(A, w) - λ S(B, w)| ≤ E₁`. -/
theorem hasTypeIBound_sift_comparison (A B : WeightedSet) (hA : A.IsPosSupported)
    (hB : B.IsPosSupported) {lam E₁ : ℝ} {M w : ℕ}
    (hI : HasTypeIBound A B lam M E₁) (hw : primorial w ≤ M) :
    |sift A w - lam * sift B w| ≤ E₁ := by
  have hsub : (primorial w).divisors ⊆ Finset.Icc 1 M := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos hd.1 (primorial_pos w),
      le_trans (Nat.le_of_dvd (primorial_pos w) hd.1) hw⟩
  let a : ℕ → ℝ := fun d => if d ∣ primorial w then (ArithmeticFunction.moebius d : ℝ) else 0
  have hrew : ∀ X : WeightedSet, X.IsPosSupported →
      sift X w = typeISum X a (Finset.Icc 1 M) := by
    intro X hX
    rw [legendre_sieve_identity X hX w]
    unfold typeISum
    calc
      ∑ d ∈ (primorial w).divisors, (ArithmeticFunction.moebius d : ℝ) * divSum X d
          = ∑ d ∈ (primorial w).divisors, a d * divSum X d := by
            refine Finset.sum_congr rfl (fun d hd => ?_)
            simp [a, (Nat.mem_divisors.mp hd).1]
      _ = ∑ d ∈ Finset.Icc 1 M, a d * divSum X d := by
            refine Finset.sum_subset hsub (fun d _ hd => ?_)
            have hndvd : ¬ d ∣ primorial w := by
              intro hdvd
              exact hd (Nat.mem_divisors.mpr ⟨hdvd, (primorial_pos w).ne'⟩)
            simp [a, hndvd]
  rw [hrew A hA, hrew B hB]
  refine hI a (fun d _ => ?_)
  dsimp only [a]
  split_ifs
  · by_cases h : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
      simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
      simp
  · simp

/-- **Type II Comparison for Dilated Sifted Sums**: a Type II bound on `D` yields an asymptotic
comparison `|∑_{d ∈ D} S(A_d, w) - λ ∑_{d ∈ D} S(B_d, w)| ≤ E₂`. -/
theorem hasTypeIIBound_sift_comparison (A B : WeightedSet) {lam E₂ : ℝ} {D : Finset ℕ} {w : ℕ}
    (hII : HasTypeIIBound A B lam D E₂) :
    |(∑ d ∈ D, sift (A.dilate d) w) - lam * (∑ d ∈ D, sift (B.dilate d) w)| ≤ E₂ := by
  rw [sum_sift_dilate_eq_typeIISum, sum_sift_dilate_eq_typeIISum]
  exact hII (fun _ => 1) (siftIndicator w) (fun _ _ => by norm_num) (abs_siftIndicator_le_one w)

/-! ## Section 4: Harman's Fundamental Theorem and Asymptotic Sieve Minorant Decomposition -/

/-- **Abstract Harman Minorant Comparison**: if `S(A, z)` and `S(B, z)` share a signed linear
decomposition into evaluated terms `T_i` plus a remainder `R` with `R(A) ≥ 0`, and each
evaluated term satisfies `|T_i(A) - λ T_i(B)| ≤ E_i`, then
`S(A, z) ≥ λ (S(B, z) - R(B)) - ∑ |c_i| E_i`. -/
theorem harman_abstract_minorant_bound {ι : Type*} (I : Finset ι)
    (A B : WeightedSet) (z : ℕ) (lam : ℝ)
    (c : ι → ℝ) (T : ι → WeightedSet → ℝ) (R : WeightedSet → ℝ) (E : ι → ℝ)
    (hA_eq : sift A z = (∑ i ∈ I, c i * T i A) + R A)
    (hB_eq : sift B z = (∑ i ∈ I, c i * T i B) + R B)
    (hRA : 0 ≤ R A)
    (hT : ∀ i ∈ I, |T i A - lam * T i B| ≤ E i) :
    lam * (sift B z - R B) - ∑ i ∈ I, |c i| * E i ≤ sift A z := by
  rw [hA_eq, hB_eq, add_sub_cancel_right, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum : ∑ i ∈ I, (lam * (c i * T i B) - |c i| * E i) ≤ ∑ i ∈ I, c i * T i A := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have h1 : |c i * (T i A - lam * T i B)| ≤ |c i| * E i := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hT i hi) (abs_nonneg _)
    have h2 : -(|c i| * E i) ≤ c i * T i A - lam * (c i * T i B) := by
      calc -(|c i| * E i) ≤ c i * (T i A - lam * T i B) := (abs_le.mp h1).1
      _ = c i * T i A - lam * (c i * T i B) := by ring
    linarith
  linarith

/-- **Abstract Harman Majorant Comparison**: dual upper bound when the nonnegative remainder is
subtracted: `S(A, z) ≤ λ (S(B, z) + R(B)) + ∑ |c_i| E_i`. -/
theorem harman_abstract_majorant_bound {ι : Type*} (I : Finset ι)
    (A B : WeightedSet) (z : ℕ) (lam : ℝ)
    (c : ι → ℝ) (T : ι → WeightedSet → ℝ) (R : WeightedSet → ℝ) (E : ι → ℝ)
    (hA_eq : sift A z = (∑ i ∈ I, c i * T i A) - R A)
    (hB_eq : sift B z = (∑ i ∈ I, c i * T i B) - R B)
    (hRA : 0 ≤ R A)
    (hT : ∀ i ∈ I, |T i A - lam * T i B| ≤ E i) :
    sift A z ≤ lam * (sift B z + R B) + ∑ i ∈ I, |c i| * E i := by
  rw [hA_eq, hB_eq, sub_add_cancel]
  have hsum : ∑ i ∈ I, c i * (T i A - lam * T i B) ≤ ∑ i ∈ I, |c i| * E i := by
    refine Finset.sum_le_sum fun i hi => ?_
    calc
      c i * (T i A - lam * T i B) ≤ |c i * (T i A - lam * T i B)| := le_abs_self _
      _ = |c i| * |T i A - lam * T i B| := abs_mul _ _
      _ ≤ |c i| * E i := mul_le_mul_of_nonneg_left (hT i hi) (abs_nonneg _)
  have hlin :
      (∑ i ∈ I, c i * T i A) - lam * (∑ i ∈ I, c i * T i B) =
        ∑ i ∈ I, c i * (T i A - lam * T i B) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

/-- **Harman's Fundamental Sieve Theorem (Selective Two-Step Buchstab Form)**:
comparing `S(A, z)` with `λ S(B, z)` by decomposing `S(A, z)` and `S(B, z)` identically via
the two-step selective Buchstab decomposition, discarding the nonnegative double sub-sum on
`A`, and transferring the asymptotically evaluated terms from `A` to `λ B`. -/
theorem harman_fundamental_theorem (A B : WeightedSet) (hA : A.IsNonneg)
    {lam E₀ E₁ E₂ E₃ : ℝ} {w₁ w₂ z : ℕ} (hw₂₁ : w₂ ≤ w₁) (hw₁z : w₁ ≤ z)
    (G₁ : Finset ℕ) (hG₁ : G₁ ⊆ primesIn w₁ z)
    (G₂ : ℕ → Finset ℕ) (hG₂ : ∀ p, G₂ p ⊆ primesIn w₂ p)
    (hE₀ : |sift A w₁ - lam * sift B w₁| ≤ E₀)
    (hE₁ : |(∑ p ∈ G₁, sift (A.dilate p) p) - lam * (∑ p ∈ G₁, sift (B.dilate p) p)| ≤ E₁)
    (hE₂ : |(∑ p ∈ primesIn w₁ z \ G₁, sift (A.dilate p) w₂) -
      lam * (∑ p ∈ primesIn w₁ z \ G₁, sift (B.dilate p) w₂)| ≤ E₂)
    (hE₃ : |(∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (A.dilate (p * q)) q) -
      lam * (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (B.dilate (p * q)) q)| ≤ E₃) :
    lam * (sift B z -
      ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ G₂ p, sift (B.dilate (p * q)) q)
      - (E₀ + E₁ + E₂ + E₃) ≤ sift A z := by
  have hA_min := buchstab_selective_minorant A hA hw₂₁ hw₁z G₁ hG₁ G₂ hG₂
  have hB_eq := buchstab_selective_decomposition B hw₂₁ hw₁z G₁ hG₁
  have hB_split :
      ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p, sift (B.dilate (p * q)) q =
        (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ G₂ p, sift (B.dilate (p * q)) q) +
        (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (B.dilate (p * q)) q) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => (Finset.sum_sdiff (hG₂ p)).symm)
  have hB_lam :
      lam * (sift B z -
        ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ G₂ p, sift (B.dilate (p * q)) q) =
      lam * sift B w₁
        - lam * (∑ p ∈ G₁, sift (B.dilate p) p)
        - lam * (∑ p ∈ primesIn w₁ z \ G₁, sift (B.dilate p) w₂)
        + lam * (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (B.dilate (p * q)) q) := by
    rw [hB_eq, hB_split]
    ring
  rw [hB_lam]
  rw [abs_le] at hE₀ hE₁ hE₂ hE₃
  linarith

/-- **Harman's Fundamental Sieve Theorem via Type I and Type II Bounds**:
instantiates `harman_fundamental_theorem` when the initial sifted count is controlled by a
Type I bound up to `M ≥ P(w₁)` and the first-stage complementary sum is controlled by a
Type II bound on `primesIn w₁ z \ G₁`. -/
theorem harman_fundamental_theorem_typeI_typeII (A B : WeightedSet)
    (hA : A.IsNonneg) (hA_pos : A.IsPosSupported) (hB_pos : B.IsPosSupported)
    {lam E₀ E₁ E₂ E₃ : ℝ} {M w₁ w₂ z : ℕ}
    (hw₂₁ : w₂ ≤ w₁) (hw₁z : w₁ ≤ z) (hM : primorial w₁ ≤ M)
    (G₁ : Finset ℕ) (hG₁ : G₁ ⊆ primesIn w₁ z)
    (G₂ : ℕ → Finset ℕ) (hG₂ : ∀ p, G₂ p ⊆ primesIn w₂ p)
    (hI : HasTypeIBound A B lam M E₀)
    (hE₁ : |(∑ p ∈ G₁, sift (A.dilate p) p) - lam * (∑ p ∈ G₁, sift (B.dilate p) p)| ≤ E₁)
    (hII : HasTypeIIBound A B lam (primesIn w₁ z \ G₁) E₂)
    (hE₃ : |(∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (A.dilate (p * q)) q) -
      lam * (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (B.dilate (p * q)) q)| ≤ E₃) :
    lam * (sift B z -
      ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ G₂ p, sift (B.dilate (p * q)) q)
      - (E₀ + E₁ + E₂ + E₃) ≤ sift A z := by
  exact harman_fundamental_theorem A B hA hw₂₁ hw₁z G₁ hG₁ G₂ hG₂
    (hasTypeIBound_sift_comparison A B hA_pos hB_pos hI hM) hE₁
    (hasTypeIIBound_sift_comparison A B hII) hE₃

/-- **Harman's Short-Interval Prime Detection**: if the Harman minorant bound for the interval
`(a, b]` (with `1 ≤ a`, `z ≤ a + 1`, and `b < z^2`) is strictly positive, then `(a, b]` contains
at least as many primes as the minorant bound, and in particular contains a prime. -/
theorem harman_short_interval_prime_detection (a b z : ℕ)
    (ha : 1 ≤ a) (hz : z ≤ a + 1) (hb : b < z * z)
    {B : WeightedSet} {lam R_B E : ℝ}
    (hbound : lam * (sift B z - R_B) - E ≤ sift (WeightedSet.ofFinset (Finset.Ioc a b)) z)
    (hpos : 0 < lam * (sift B z - R_B) - E) :
    lam * (sift B z - R_B) - E ≤ (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) ∧
      ∃ p ∈ Finset.Ioc a b, p.Prime := by
  have hsift : sift (WeightedSet.ofFinset (Finset.Ioc a b)) z =
      (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) := by
    refine sift_ofFinset_prime_detection (Finset.Ioc a b) z (fun n hn => ?_)
    rw [Finset.mem_Ioc] at hn
    omega
  rw [hsift] at hbound
  refine ⟨hbound, ?_⟩
  have hcard_pos : 0 < ((Finset.Ioc a b).filter Nat.Prime).card := by
    exact_mod_cast lt_of_lt_of_le hpos hbound
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter] at hp
  exact ⟨p, hp.1, hp.2⟩

end PaperLib.NumberTheory.Sieve.Harman.HarmanSieveCore
