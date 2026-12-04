/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Matrix.Permanent.Line
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Prime Chinese Remainder Theorem Reconstruction and Finite-Field Lagrange Interpolation

This module develops explicit polynomial-time arithmetic over small primes and finite fields
`ZMod p`, proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Small-prime product lower bound** (`crtM`, `isPrimeBool`, `crtPrimes`, `crtPrimesPrefix`,
   `crtPrimes_prod_gt`, `crtPrimesPrefix_prod_gt`): using the central binomial factorization bound
   (`Nat.four_pow_lt_mul_centralBinom`, `Nat.prod_pow_factorization_choose`), for every `L ≥ 1024`
   and `B ≤ L`, the primes in `(L, 2 * crtM L B]` have product exceeding `2 ^ B`; taking the first
   `B` such primes (`crtPrimesPrefix L B`) preserves the `2 ^ B` product lower bound while bounding
   the prime count by `B` independently of `L`.
2. **Modular inverse and Chinese Remainder Theorem reconstruction** (`invMod`, `mul_invMod_mod`,
   `cast_invMod`, `crtReconstruct`, `crtReconstruct_eq`) together with polynomial-time certificates.
3. **Concrete polynomial-time Lagrange interpolation over `ZMod p` and Lipton's line decoder**
   (`tableMatrixMod`, `lagrangeBasisNat`, `lagrangeEvalNat`, `cast_lagrangeEvalNat_eq_eval`,
   `liptonDecodeNat`, `liptonDecodeNat_eq_permanent`).

## Main definitions

* `PaperLib.Computability.Complexity.crtM`, `PaperLib.Computability.Complexity.crtPrimes`,
  `PaperLib.Computability.Complexity.crtPrimesPrefix`: small-prime range parameters and generators.
* `PaperLib.Computability.Complexity.invMod`,
  `PaperLib.Computability.Complexity.crtReconstruct`: modular inversion and CRT recovery.
* `PaperLib.Computability.Complexity.tableMatrixMod`,
  `PaperLib.Computability.Complexity.lagrangeBasisNat`,
  `PaperLib.Computability.Complexity.lagrangeEvalNat`,
  `PaperLib.Computability.Complexity.liptonDecodeNat`: finite-field matrix reduction, Lagrange
  interpolation, and Lipton line decoder.

## Main results

* `PaperLib.Computability.Complexity.crtPrimes_prod_gt`,
  `PaperLib.Computability.Complexity.crtPrimesPrefix_prod_gt`: prime-product lower bounds.
* `PaperLib.Computability.Complexity.crtReconstruct_eq`: exact CRT recovery for distinct primes.
* `PaperLib.Computability.Complexity.cast_lagrangeEvalNat_eq_eval`,
  `PaperLib.Computability.Complexity.liptonDecodeNat_eq_permanent`: algebraic exactness of concrete
  Lagrange interpolation and Lipton's permanent line decoder.

## References

* R. J. Lipton, *New Directions in Testing* (1991), in Distributed Computing and Cryptography,
  DIMACS Series in Discrete Mathematics and Theoretical Computer Science, Vol. 2, American
  Mathematical Society, 191–202, ISBN 978-0-8218-6590-3.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra* (3rd ed., 2013), Cambridge
  University Press, Chapter 5, ISBN 978-1-107-03903-2.

## Tags

Chinese Remainder Theorem, prime products, Lagrange interpolation, Lipton random self-reduction,
polynomial time
-/

public section

namespace PaperLib.Computability.Complexity

open Cslib Cslib.Complexity Finset Matrix Polynomial
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBool encList encNat encPair encUnary)

/-! ### 1. Small-prime product bound and Chinese Remainder Theorem reconstruction -/

/-- Upper half-bound parameter `crtM L B := 4 * (L + 1) * (L.size + 2) + B` so that the primes in
`(L, 2 * crtM L B]` have product strictly exceeding `2 ^ B` whenever `1024 ≤ L` and `B ≤ L`. -/
def crtM (L B : ℕ) : ℕ :=
  4 * (L + 1) * (L.size + 2) + B

private lemma sixteen_mul_add_le_two_pow_pred {s : ℕ} (hs : 11 ≤ s) :
    16 * (s + 2) + 2 ≤ 2 ^ (s - 1) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 16 * (k + 1 + 2) + 2 ≤ 2 * (16 * (k + 2) + 2) := by omega
    calc
      16 * (k + 1 + 2) + 2 ≤ 2 * (16 * (k + 2) + 2) := h1
      _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 - 1) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.pow_succ]; ring

theorem two_mul_crtM_le_sq {L B : ℕ} (hL : 1024 ≤ L) (hB : B ≤ L) :
    2 * crtM L B ≤ L ^ 2 := by
  have hL_size_ge : 11 ≤ L.size := by
    have hnot : ¬ L < 2 ^ 10 := by omega
    have hns : ¬ L.size ≤ 10 := fun h ↦ hnot (Nat.size_le.mp h)
    omega
  have hpow_le : 2 ^ (L.size - 1) ≤ L := by
    by_contra hlt
    push Not at hlt
    have hsz : L.size ≤ L.size - 1 := Nat.size_le.mpr hlt
    omega
  have h16 : 16 * (L.size + 2) + 2 ≤ L :=
    (sixteen_mul_add_le_two_pow_pred hL_size_ge).trans hpow_le
  dsimp only [crtM]
  calc
    2 * (4 * (L + 1) * (L.size + 2) + B)
      = 8 * (L + 1) * (L.size + 2) + 2 * B := by ring
    _ ≤ 8 * (2 * L) * (L.size + 2) + 2 * L := by
        have h1 : L + 1 ≤ 2 * L := by omega
        have h2 : 8 * (L + 1) * (L.size + 2) ≤ 8 * (2 * L) * (L.size + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h1)
        omega
    _ = L * (16 * (L.size + 2) + 2) := by ring
    _ ≤ L * L := Nat.mul_le_mul_left L h16
    _ = L ^ 2 := by ring

/-- Trial-division primality test (polynomial time in unary `p`). -/
def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun d ↦ decide (d < 2) || decide (p % d ≠ 0)

theorem isPrimeBool_eq_true_iff (p : ℕ) : isPrimeBool p = true ↔ p.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨hp2, hall⟩
    rw [Nat.prime_def_lt']
    refine ⟨hp2, fun m hm2 hmp hdvd ↦ ?_⟩
    rcases hall m hmp with hlt | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, fun d hd ↦ ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · refine Or.inr fun hmod ↦ ?_
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

/-- List of all primes `p` with `L < p ≤ 2 * crtM L B`. -/
def crtPrimes (L B : ℕ) : List ℕ :=
  (List.range (2 * crtM L B + 1)).filter fun p ↦ decide (L < p) && isPrimeBool p

theorem mem_crtPrimes_iff {L B p : ℕ} :
    p ∈ crtPrimes L B ↔ L < p ∧ p ≤ 2 * crtM L B ∧ p.Prime := by
  simp only [crtPrimes, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    isPrimeBool_eq_true_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h3⟩

theorem nodup_crtPrimes (L B : ℕ) : (crtPrimes L B).Nodup :=
  List.nodup_range.filter _

private lemma list_prod_eq_toFinset_prod {l : List ℕ} (hl : l.Nodup) :
    l.prod = ∏ p ∈ l.toFinset, p := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.prod_cons, List.toFinset_cons, Finset.prod_insert (by simpa using hl.1), ih hl.2]

/-- **Small-prime product bound**: for `1024 ≤ L` and `B ≤ L`, the product of primes in
`(L, 2 * crtM L B]` strictly exceeds `2 ^ B`. -/
theorem crtPrimes_prod_gt {L B : ℕ} (hL : 1024 ≤ L) (hB : B ≤ L) :
    2 ^ B < (crtPrimes L B).prod := by
  set m := crtM L B
  have hmul : 4 * (L + 1) ≤ 4 * (L + 1) * (L.size + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hm4 : 4 ≤ m := by dsimp only [m, crtM]; omega
  have h2m_le : 2 * m ≤ L ^ 2 := two_mul_crtM_le_sq hL hB
  have h2m_pos : 0 < 2 * m := by omega
  have hcb_eq : Nat.centralBinom m =
      ∏ p ∈ range (2 * m + 1), p ^ ((2 * m).choose m).factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact (Nat.prod_pow_factorization_choose (2 * m) m (by omega)).symm
  have hL_le_2m : L ≤ 2 * m := by dsimp only [m, crtM]; omega
  have hsplit : range (2 * m + 1) = range (L + 1) ∪ Ioc L (2 * m) := by
    ext x; simp only [mem_range, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (range (L + 1)) (Ioc L (2 * m)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_range, mem_Ioc] at hx1 hx2; omega
  have hsmall :
      ∏ p ∈ range (L + 1), p ^ ((2 * m).choose m).factorization p ≤ (2 * m) ^ (L + 1) := by
    calc
      ∏ p ∈ range (L + 1), p ^ ((2 * m).choose m).factorization p
        ≤ ∏ _p ∈ range (L + 1), (2 * m) :=
          Finset.prod_le_prod fun p _ ↦ Nat.pow_factorization_choose_le h2m_pos
      _ = (2 * m) ^ (L + 1) := by simp
  have hlarge :
      ∏ p ∈ Ioc L (2 * m), p ^ ((2 * m).choose m).factorization p ≤ (crtPrimes L B).prod := by
    have hprod_fin :
        (crtPrimes L B).prod = ∏ p ∈ (Ioc L (2 * m)).filter Nat.Prime, p := by
      rw [list_prod_eq_toFinset_prod (nodup_crtPrimes L B)]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [List.mem_toFinset, mem_crtPrimes_iff, mem_filter, mem_Ioc]
      tauto
    rw [hprod_fin, ← Finset.prod_filter_mul_prod_filter_not (Ioc L (2 * m)) Nat.Prime]
    have hnonprime :
        ∏ p ∈ (Ioc L (2 * m)).filter (fun p ↦ ¬ p.Prime),
            p ^ ((2 * m).choose m).factorization p = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      rw [mem_filter] at hp
      rw [Nat.factorization_eq_zero_of_not_prime _ hp.2, pow_zero]
    rw [hnonprime, mul_one]
    refine Finset.prod_le_prod fun p hp ↦ ?_
    rw [mem_filter, mem_Ioc] at hp
    have hsq : 2 * m < p ^ 2 := lt_of_le_of_lt h2m_le (Nat.pow_lt_pow_left hp.1.1 (by norm_num))
    have hle1 : ((2 * m).choose m).factorization p ≤ 1 := Nat.factorization_choose_le_one hsq
    have hp1 : 1 ≤ p := hp.2.one_le
    calc
      p ^ ((2 * m).choose m).factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hp1 hle1
      _ = p := pow_one p
  have hfour : 4 ^ m < m * Nat.centralBinom m := Nat.four_pow_lt_mul_centralBinom m hm4
  have hcb_ub : m * Nat.centralBinom m ≤ (2 * m) ^ (L + 2) * (crtPrimes L B).prod := by
    rw [hcb_eq, hsplit, Finset.prod_union hdisj]
    calc
      m * ((∏ p ∈ range (L + 1), p ^ ((2 * m).choose m).factorization p) *
            (∏ p ∈ Ioc L (2 * m), p ^ ((2 * m).choose m).factorization p))
        ≤ (2 * m) * ((2 * m) ^ (L + 1) * (crtPrimes L B).prod) := by
          refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul hsmall hlarge)
      _ = (2 * m) ^ (L + 2) * (crtPrimes L B).prod := by
          rw [show L + 2 = (L + 1) + 1 by omega, pow_succ']; ring
  have h4m_gt : (2 * m) ^ (L + 2) * 2 ^ B < 4 ^ m := by
    have h2m_lt : 2 * m < 2 ^ (2 * L.size) := by
      have hL_lt : L < 2 ^ L.size := Nat.lt_size_self L
      calc
        2 * m ≤ L ^ 2 := h2m_le
        _ < (2 ^ L.size) ^ 2 := Nat.pow_lt_pow_left hL_lt (by norm_num)
        _ = 2 ^ (2 * L.size) := by rw [mul_comm 2, Nat.pow_mul]
    have hexp_le : (2 * L.size) * (L + 2) + B ≤ 2 * m := by
      dsimp only [m, crtM]
      have h1 : L + 2 ≤ 2 * (L + 1) := by omega
      have h2 : 2 * L.size * (L + 2) ≤ 2 * L.size * (2 * (L + 1)) :=
        Nat.mul_le_mul_left _ h1
      have h3 : 2 * L.size * (2 * (L + 1)) ≤ 2 * (4 * (L + 1) * (L.size + 2)) := by nlinarith
      omega
    calc
      (2 * m) ^ (L + 2) * 2 ^ B
        < (2 ^ (2 * L.size)) ^ (L + 2) * 2 ^ B :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h2m_lt (by omega)) (by positivity)
      _ = 2 ^ (2 * L.size * (L + 2) + B) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) hexp_le
      _ = (2 ^ 2) ^ m := Nat.pow_mul 2 2 m
      _ = 4 ^ m := by norm_num
  have hlt : (2 * m) ^ (L + 2) * 2 ^ B < (2 * m) ^ (L + 2) * (crtPrimes L B).prod :=
    lt_of_lt_of_le (h4m_gt.trans hfour) hcb_ub
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Prefix of at most `B` primes from `crtPrimes L B`: still has product strictly exceeding `2 ^ B`
whenever `1024 ≤ L` and `1 ≤ B ≤ L`, while keeping the prime count `≤ B` independently of `L`. -/
def crtPrimesPrefix (L B : ℕ) : List ℕ :=
  (crtPrimes L B).take B

theorem length_crtPrimesPrefix_le (L B : ℕ) : (crtPrimesPrefix L B).length ≤ B :=
  List.length_take_le B (crtPrimes L B)

theorem nodup_crtPrimesPrefix (L B : ℕ) : (crtPrimesPrefix L B).Nodup :=
  (nodup_crtPrimes L B).take

theorem mem_crtPrimes_of_mem_crtPrimesPrefix {L B p : ℕ} (hp : p ∈ crtPrimesPrefix L B) :
    p ∈ crtPrimes L B :=
  List.mem_of_mem_take hp

theorem crtPrimesPrefix_prod_gt {L B : ℕ} (hL : 1024 ≤ L) (hB1 : 1 ≤ B) (hB : B ≤ L) :
    2 ^ B < (crtPrimesPrefix L B).prod := by
  by_cases hlen : (crtPrimes L B).length ≤ B
  · rw [crtPrimesPrefix, List.take_of_length_le hlen]
    exact crtPrimes_prod_gt hL hB
  · have hlen_eq : (crtPrimesPrefix L B).length = B := by
      simp [crtPrimesPrefix]; omega
    have hgt : ∀ p ∈ crtPrimesPrefix L B, 3 ≤ p := fun p hp ↦ by
      have hmem := mem_crtPrimes_iff.mp (mem_crtPrimes_of_mem_crtPrimesPrefix hp)
      omega
    have hpow_le : ∀ l : List ℕ, (∀ p ∈ l, 3 ≤ p) → 3 ^ l.length ≤ l.prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro ha
        rw [List.length_cons, pow_succ', List.prod_cons]
        exact Nat.mul_le_mul (ha a (List.mem_cons_self ..))
          (ih fun p hp ↦ ha p (List.mem_cons_of_mem _ hp))
    have h23 : 2 ^ B < 3 ^ B := Nat.pow_lt_pow_left (by norm_num) (by omega)
    calc
      2 ^ B < 3 ^ B := h23
      _ = 3 ^ (crtPrimesPrefix L B).length := by rw [hlen_eq]
      _ ≤ (crtPrimesPrefix L B).prod := hpow_le _ hgt

/-- Modular inverse of `a` modulo `p` by linear search over `0 .. p - 1` (polynomial time for
unary `p`). -/
def invMod (p a : ℕ) : ℕ :=
  ((List.range p).find? fun x ↦ decide ((a * x) % p = 1)).getD 0

theorem invMod_lt {p a : ℕ} (hp : 0 < p) : invMod p a < p := by
  unfold invMod
  cases hf : (List.range p).find? fun x ↦ decide ((a * x) % p = 1) with
  | none => simpa
  | some x =>
    have hmem := List.mem_of_find?_eq_some hf
    simpa using List.mem_range.mp hmem

theorem mul_invMod_mod {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    (a * invMod p a) % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  let x₀ : ℕ := ((a : ZMod p)⁻¹).val
  have hx₀_lt : x₀ < p := ZMod.val_lt _
  have hx₀_mul : (a * x₀) % p = 1 := by
    have h1 : ((a * x₀ : ℕ) : ZMod p) = 1 := by
      push_cast; simp [x₀, mul_inv_cancel₀ ha0]
    have h2 : ((a * x₀) % p : ℕ) = (1 : ZMod p).val := by
      rw [← ZMod.val_natCast, h1]
    rw [h2, ZMod.val_one]
  unfold invMod
  cases hf : (List.range p).find? fun x ↦ decide ((a * x) % p = 1) with
  | none =>
    have hnone := List.find?_eq_none.mp hf x₀ (List.mem_range.mpr hx₀_lt)
    simp [hx₀_mul] at hnone
  | some x =>
    have hsat := List.find?_some hf
    simpa using hsat

theorem cast_invMod {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    (invMod p a : ZMod p) = (a : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h1 : (a : ZMod p) * (invMod p a : ZMod p) = 1 := by
    have hmod := mul_invMod_mod hp ha
    have hcast : (((a * invMod p a) % p : ℕ) : ZMod p) = (1 : ℕ) := by rw [hmod]
    simpa [ZMod.natCast_mod] using hcast
  calc
    (invMod p a : ZMod p)
      = (a : ZMod p)⁻¹ * ((a : ZMod p) * (invMod p a : ZMod p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
    _ = (a : ZMod p)⁻¹ := by rw [h1, mul_one]

/-- Explicit Chinese Remainder Theorem reconstruction from moduli `ps` and residues `rs`. -/
def crtReconstruct (ps rs : List ℕ) : ℕ :=
  let M := ps.prod
  ((ps.zip rs).foldl (fun acc pr ↦
    let p := pr.1
    let r := pr.2
    let Mi := M / p
    acc + (r % p) * Mi * invMod p (Mi % p)) 0) % M

private lemma crt_foldl_eq_sum (M : ℕ) (l : List (ℕ × ℕ)) (init : ℕ) :
    l.foldl (fun acc pr ↦ acc + (pr.2 % pr.1) * (M / pr.1) * invMod pr.1 ((M / pr.1) % pr.1))
        init =
      init + (l.map fun pr ↦ (pr.2 % pr.1) * (M / pr.1) * invMod pr.1 ((M / pr.1) % pr.1)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) {l : List ℕ} (h : p ∣ l.prod) :
    ∃ q ∈ l, p ∣ q := by
  induction l with
  | nil => exact absurd h (by simp [hp.ne_one])
  | cons a as ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | has
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · obtain ⟨q, hq, hd⟩ := ih has
      exact ⟨q, List.mem_cons_of_mem _ hq, hd⟩

/-- **Exact CRT recovery**: for any list of distinct primes `ps` and any `X < ps.prod`,
`crtReconstruct ps (ps.map (X % ·)) = X`. -/
theorem crtReconstruct_eq {ps : List ℕ} (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    {X : ℕ} (hX : X < ps.prod) :
    crtReconstruct ps (ps.map (X % ·)) = X := by
  set M := ps.prod
  have hM_pos : 0 < M := List.prod_pos fun p hp ↦ (hprime p hp).pos
  set S := ((ps.zip (ps.map (X % ·))).foldl (fun acc pr ↦
    acc + (pr.2 % pr.1) * (M / pr.1) * invMod pr.1 ((M / pr.1) % pr.1)) 0)
  have hzip_map : ∀ (M' : ℕ) (l : List ℕ),
      (l.zip (l.map (X % ·))).map (fun pr ↦
        (pr.2 % pr.1) * (M' / pr.1) * invMod pr.1 ((M' / pr.1) % pr.1)) =
      l.map fun p ↦ (X % p) * (M' / p) * invMod p ((M' / p) % p) := by
    intro M' l; induction l with
    | nil => rfl
    | cons p l ih => simp [List.zip_cons_cons, ih]
  have hS_eq : S = (ps.map fun p ↦ (X % p) * (M / p) * invMod p ((M / p) % p)).sum := by
    dsimp only [S]
    rw [crt_foldl_eq_sum, Nat.zero_add, hzip_map]
  have hmod_each : ∀ p ∈ ps, S % p = X % p := by
    intro p hp
    have hp_prime : p.Prime := hprime p hp
    have : Fact p.Prime := ⟨hp_prime⟩
    suffices hcast : (S : ZMod p) = (X : ZMod p) by
      rw [← ZMod.val_natCast (n := p), ← ZMod.val_natCast (n := p), hcast]
    rw [hS_eq, Nat.cast_list_sum, List.map_map]
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp
    have hnot1 : p ∉ l₁ := by
      rw [List.nodup_append] at hnodup
      exact fun h ↦ hnodup.2.2 p h p (List.mem_cons_self ..) rfl
    have hnot2 : p ∉ l₂ := by
      rw [List.nodup_append, List.nodup_cons] at hnodup
      exact hnodup.2.1.1
    have hzero_other : ∀ q ∈ l₁ ++ l₂,
        (((X % q) * (M / q) * invMod q ((M / q) % q) : ℕ) : ZMod p) = 0 := by
      intro q hq
      have hqp : q ≠ p := by
        intro h; subst h
        rcases List.mem_append.mp hq with h1 | h2
        · exact hnot1 h1
        · exact hnot2 h2
      have hq_mem : q ∈ l₁ ++ p :: l₂ := by
        rcases List.mem_append.mp hq with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      have hqdvd : q ∣ M := List.dvd_prod hq_mem
      have hp_dvd_Mq : p ∣ M / q := by
        have hmul : q * (M / q) = M := Nat.mul_div_cancel' hqdvd
        have hpM : p ∣ q * (M / q) := by rw [hmul]; exact List.dvd_prod hp
        rcases hp_prime.dvd_mul.mp hpM with hpq | hdiv
        · exact False.elim (hqp ((hprime q hq_mem).eq_one_or_self_of_dvd p hpq |>.resolve_left
            hp_prime.ne_one).symm)
        · exact hdiv
      push_cast
      rw [(ZMod.natCast_eq_zero_iff (M / q) p).mpr hp_dvd_Mq, mul_zero, zero_mul]
    have hM_div_p : M / p = (l₁ ++ l₂).prod := by
      dsimp only [M]
      rw [List.prod_append, List.prod_cons, List.prod_append,
        show l₁.prod * (p * l₂.prod) = p * (l₁.prod * l₂.prod) by ring,
        Nat.mul_div_cancel_left _ hp_prime.pos]
    have hp_ndvd : ¬ p ∣ M / p := by
      rw [hM_div_p]
      intro hdvd
      obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_list_prod hp_prime hdvd
      have hq_in : q ∈ l₁ ++ p :: l₂ := by
        rcases List.mem_append.mp hq_mem with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      have heq : q = p :=
        ((hprime q hq_in).eq_one_or_self_of_dvd p hpq).resolve_left hp_prime.ne_one |>.symm
      subst heq
      rcases List.mem_append.mp hq_mem with h1 | h2
      · exact hnot1 h1
      · exact hnot2 h2
    have hterm_p : (((X % p) * (M / p) * invMod p ((M / p) % p) : ℕ) : ZMod p) = (X : ZMod p) := by
      have hp_ndvd_mod : ¬ p ∣ (M / p) % p := by
        rwa [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod, ← Nat.dvd_iff_mod_eq_zero]
      have hinv := mul_invMod_mod hp_prime hp_ndvd_mod
      have h1 : (((M / p) * invMod p ((M / p) % p) : ℕ) : ZMod p) = 1 := by
        have hmod_eq : ((M / p) * invMod p ((M / p) % p)) % p = 1 := by
          calc
            ((M / p) * invMod p ((M / p) % p)) % p
              = (((M / p) % p) * (invMod p ((M / p) % p) % p)) % p := Nat.mul_mod _ _ _
            _ = ((((M / p) % p) % p) * (invMod p ((M / p) % p) % p)) % p := by rw [Nat.mod_mod]
            _ = (((M / p) % p) * invMod p ((M / p) % p)) % p := (Nat.mul_mod _ _ _).symm
            _ = 1 := hinv
        have hc : ((((M / p) * invMod p ((M / p) % p)) % p : ℕ) : ZMod p) = (1 : ℕ) := by
          rw [hmod_eq]
        simpa [ZMod.natCast_mod] using hc
      push_cast
      rw [ZMod.natCast_mod, mul_assoc]
      have h1' : ((M / p : ℕ) : ZMod p) * (invMod p ((M / p) % p) : ZMod p) = 1 := by
        simpa using h1
      rw [h1', mul_one]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Function.comp_def]
    have hs1 : (l₁.map fun q ↦ (((X % q) * (M / q) * invMod q ((M / q) % q) : ℕ) : ZMod p)).sum =
        0 := List.sum_eq_zero fun x hx ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact hzero_other q (List.mem_append_left _ hq)
    have hs2 : (l₂.map fun q ↦ (((X % q) * (M / q) * invMod q ((M / q) % q) : ℕ) : ZMod p)).sum =
        0 := List.sum_eq_zero fun x hx ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact hzero_other q (List.mem_append_right _ hq)
    rw [hs1, hs2, zero_add, add_zero, hterm_p]
  -- Conclude `S % M = X` in `ℕ` using `d := if X ≤ S % M then S % M - X else X - S % M`.
  let d : ℕ := if X ≤ S % M then S % M - X else X - S % M
  have hdiff_dvd : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → l.Nodup →
      (∀ p ∈ l, p ∣ d) → l.prod ∣ d := by
    intro l; induction l with
    | nil => intro _ _ _; simp
    | cons p l ih =>
      intro hpr hnd hd
      rw [List.nodup_cons] at hnd
      have hp_pr : p.Prime := hpr p (List.mem_cons_self ..)
      have hl_pr : ∀ q ∈ l, q.Prime := fun q hq ↦ hpr q (List.mem_cons_of_mem _ hq)
      have hl_dvd := ih hl_pr hnd.2 fun q hq ↦ hd q (List.mem_cons_of_mem _ hq)
      have hp_dvd := hd p (List.mem_cons_self ..)
      have hcop : Nat.Coprime p l.prod := by
        rw [hp_pr.coprime_iff_not_dvd]
        intro hpdvd
        obtain ⟨q, hq, hpq⟩ := prime_dvd_list_prod hp_pr hpdvd
        have heq : q = p := ((hl_pr q hq).eq_one_or_self_of_dvd p hpq).resolve_left hp_pr.ne_one
          |>.symm
        exact hnd.1 (heq ▸ hq)
      rw [List.prod_cons]
      exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hl_dvd
  have hMdvd : M ∣ d := by
    refine hdiff_dvd ps hprime hnodup fun p hp ↦ ?_
    have hpdvdM : p ∣ M := List.dvd_prod hp
    have hmod_eq : (S % M) % p = X % p := by
      rw [Nat.mod_mod_of_dvd S hpdvdM, hmod_each p hp]
    dsimp only [d]
    split_ifs with hle
    · exact (Nat.modEq_iff_dvd' hle).mp hmod_eq.symm
    · exact (Nat.modEq_iff_dvd' (Nat.le_of_not_ge hle)).mp hmod_eq
  have hSM_lt : S % M < M := Nat.mod_lt S hM_pos
  have hd_lt : d < M := by dsimp only [d]; split_ifs <;> omega
  have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hMdvd hd_lt
  change S % M = X
  dsimp only [d] at hd0
  split_ifs at hd0 <;> omega

/-! ### 2. Polynomial-time certificates for primes, `invMod`, and `crtReconstruct` -/

theorem computableInPolyTime_crtM {γ : Type} {enc : γ ↪ List Bool} {L B : γ → ℕ}
    (hL : ComputableInPolyTime L enc encUnary) (hB : ComputableInPolyTime B enc encUnary) :
    ComputableInPolyTime (fun c ↦ crtM (L c) (B c)) enc encUnary := by
  have hsz : ComputableInPolyTime (fun c ↦ (L c).size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hL)
  unfold crtM; fun_prop

theorem computableInPolyTime_isPrimeBool :
    ComputableInPolyTime isPrimeBool encUnary encBool := by
  have hdiv : ComputableInPolyTime (fun q : ℕ × ℕ ↦ decide (q.2 < 2) || decide (q.1 % q.2 ≠ 0))
      (encPair encUnary encUnary) encBool := by
    have hmod : ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.1 % q.2)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.binary_mod.comp
        ((ComputableInPolyTime.unary_to_binary.comp (.fst encUnary encUnary)).prod
          (ComputableInPolyTime.unary_to_binary.comp (.snd encUnary encUnary)))
    have hne : ComputableInPolyTime (fun q : ℕ × ℕ ↦ decide (q.1 % q.2 ≠ 0))
        (encPair encUnary encUnary) encBool := by
      have hpos := ComputableInPolyTime.binary_pos.comp hmod
      convert hpos using 1; funext q
      simp only [Function.comp_apply]
      exact decide_eq_decide.mpr (by omega)
    fun_prop
  unfold isPrimeBool
  have hall : ComputableInPolyTime
      (fun p : ℕ ↦ (List.range p).all fun d ↦ decide (d < 2) || decide (p % d ≠ 0))
      encUnary encBool :=
    ComputableInPolyTime.allWithInput ComputableInPolyTime.range hdiv
  have h2 : ComputableInPolyTime (fun p : ℕ ↦ decide (2 ≤ p)) encUnary encBool := by fun_prop
  fun_prop

theorem computableInPolyTime_crtPrimes {γ : Type} {enc : γ ↪ List Bool} {L B : γ → ℕ}
    (hL : ComputableInPolyTime L enc encUnary) (hB : ComputableInPolyTime B enc encUnary) :
    ComputableInPolyTime (fun c ↦ crtPrimes (L c) (B c)) enc (encList encUnary) := by
  have hM := computableInPolyTime_crtM hL hB
  have hpred : ComputableInPolyTime (fun q : γ × ℕ ↦ decide (L q.1 < q.2) && isPrimeBool q.2)
      (encPair enc encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun q : γ × ℕ ↦ decide (L q.1 < q.2))
        (encPair enc encUnary) encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun q : γ × ℕ ↦ isPrimeBool q.2)
        (encPair enc encUnary) encBool :=
      computableInPolyTime_isPrimeBool.comp (.snd enc encUnary)
    fun_prop
  unfold crtPrimes
  exact ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.range.comp (by fun_prop)) hpred

theorem computableInPolyTime_crtPrimesPrefix {γ : Type} {enc : γ ↪ List Bool} {L B : γ → ℕ}
    (hL : ComputableInPolyTime L enc encUnary) (hB : ComputableInPolyTime B enc encUnary) :
    ComputableInPolyTime (fun c ↦ crtPrimesPrefix (L c) (B c)) enc (encList encUnary) := by
  have hps := computableInPolyTime_crtPrimes hL hB
  unfold crtPrimesPrefix
  exact ComputableInPolyTime.listTakeWithInput hps hB

theorem computableInPolyTime_invMod :
    ComputableInPolyTime (fun q : ℕ × ℕ ↦ invMod q.1 q.2) (encPair encUnary encNat) encNat := by
  have hpred : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ decide ((r.1.2 * r.2) % r.1.1 = 1))
      (encPair (encPair encUnary encNat) encUnary) encBool := by
    have hp : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ r.1.1)
        (encPair (encPair encUnary encNat) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.fst (encPair encUnary encNat) encUnary).fst')
    have ha : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ r.1.2)
        (encPair (encPair encUnary encNat) encUnary) encNat :=
      (ComputableInPolyTime.fst (encPair encUnary encNat) encUnary).snd'
    have hx : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ r.2)
        (encPair (encPair encUnary encNat) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (.snd (encPair encUnary encNat) encUnary)
    have hmod := ComputableInPolyTime.binary_mod.comp
      ((ComputableInPolyTime.binary_mul.comp (ha.prod hx)).prod hp)
    have hle1 := ComputableInPolyTime.binary_le.comp (hmod.prod (ComputableInPolyTime.const 1))
    have hge1 := ComputableInPolyTime.binary_le.comp ((ComputableInPolyTime.const 1).prod hmod)
    convert ComputableInPolyTime.bool_and' hle1 hge1 using 1
    funext r
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hfilt : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ (List.range q.1).filter fun x ↦ decide ((q.2 * x) % q.1 = 1))
      (encPair encUnary encNat) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp (.fst encUnary encNat)) hpred
  have hhead : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ ((List.range q.1).filter fun x ↦ decide ((q.2 * x) % q.1 = 1)).headD 0)
      (encPair encUnary encNat) encUnary :=
    (ComputableInPolyTime.headD 0).comp hfilt
  have hbin := ComputableInPolyTime.unary_to_binary.comp hhead
  convert hbin using 1
  funext ⟨p, a⟩
  simp only [invMod, Function.comp_apply]
  generalize List.range p = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, List.filter_cons]
    by_cases h : (a * x) % p = 1
    · simp only [h, decide_true, ↓reduceIte, Option.getD_some, List.headD_cons]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

theorem computableInPolyTime_listProd_unary :
    ComputableInPolyTime List.prod (encList encUnary) encNat := by
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encList encUnary) (encA := encUnary) (encL := encList encUnary) (encB := encNat)
    (par := id) (list := id) (step := fun _ acc x ↦ acc * x)
    .id' .id' (.const 1)
    (ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.fst (encPair (encList encUnary) encNat) encUnary).snd'.prod
        (ComputableInPolyTime.unary_to_binary.comp
          (.snd (encPair (encList encUnary) encNat) encUnary))))
    (growth := fun ps ↦ (encList encUnary ps).length + 1)
    (.add .self (.const 1))
    (fun ps s a ha ↦ by
      have hlen := Turing.MultiTapeTM.length_le_encList_of_mem encUnary ha
      simp only [id_eq, Turing.MultiTapeTM.encUnary_apply, List.length_replicate,
        Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len] at hlen ⊢
      have hmul := Nat.size_mul_le s a
      have ha_sz : a.size ≤ a := Nat.size_le_self a
      omega)
  convert hfold using 1
  funext ps
  have hgen : ∀ (l : List ℕ) (acc : ℕ), l.foldl (· * ·) acc = acc * l.prod := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.prod_cons, ih]; ring
  simpa using (hgen ps 1).symm

theorem computableInPolyTime_crtReconstruct :
    ComputableInPolyTime (fun q : List ℕ × List ℕ ↦ crtReconstruct q.1 q.2)
      (encPair (encList encUnary) (encList encNat)) encNat := by
  have hM : ComputableInPolyTime (fun q : List ℕ × List ℕ ↦ q.1.prod)
      (encPair (encList encUnary) (encList encNat)) encNat :=
    computableInPolyTime_listProd_unary.comp (.fst (encList encUnary) (encList encNat))
  have hzip : ComputableInPolyTime (fun q : List ℕ × List ℕ ↦ q.1.zip q.2)
      (encPair (encList encUnary) (encList encNat)) (encList (encPair encUnary encNat)) := by
    fun_prop
  have hterm : ComputableInPolyTime
      (fun r : (List ℕ × List ℕ) × (ℕ × ℕ) ↦
        let M := r.1.1.prod
        let p := r.2.1
        let rem := r.2.2
        let Mi := M / p
        (rem % p) * Mi * invMod p (Mi % p))
      (encPair (encPair (encList encUnary) (encList encNat)) (encPair encUnary encNat)) encNat := by
    let encR := encPair (encPair (encList encUnary) (encList encNat)) (encPair encUnary encNat)
    have hM' : ComputableInPolyTime (fun r : (List ℕ × List ℕ) × (ℕ × ℕ) ↦ r.1.1.prod)
        encR encNat :=
      hM.comp (.fst (encPair (encList encUnary) (encList encNat)) (encPair encUnary encNat))
    have hp_un : ComputableInPolyTime (fun r : (List ℕ × List ℕ) × (ℕ × ℕ) ↦ r.2.1)
        encR encUnary :=
      (ComputableInPolyTime.snd (encPair (encList encUnary) (encList encNat))
        (encPair encUnary encNat)).fst'
    have hp_bin := ComputableInPolyTime.unary_to_binary.comp hp_un
    have hr_bin : ComputableInPolyTime (fun r : (List ℕ × List ℕ) × (ℕ × ℕ) ↦ r.2.2)
        encR encNat :=
      (ComputableInPolyTime.snd (encPair (encList encUnary) (encList encNat))
        (encPair encUnary encNat)).snd'
    have hMi := ComputableInPolyTime.binary_div.comp (hM'.prod hp_bin)
    have hrem := ComputableInPolyTime.binary_mod.comp (hr_bin.prod hp_bin)
    have hMi_mod := ComputableInPolyTime.binary_mod.comp (hMi.prod hp_bin)
    have hinv := computableInPolyTime_invMod.comp (hp_un.prod hMi_mod)
    exact ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.binary_mul.comp (hrem.prod hMi)).prod hinv)
  have hlist : ComputableInPolyTime
      (fun q : List ℕ × List ℕ ↦
        (q.1.zip q.2).map fun pr ↦
          (pr.2 % pr.1) * (q.1.prod / pr.1) * invMod pr.1 ((q.1.prod / pr.1) % pr.1))
      (encPair (encList encUnary) (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.mapWithInput hzip hterm
  have hsum := ComputableInPolyTime.binary_sum.comp hlist
  have hres := ComputableInPolyTime.binary_mod.comp (hsum.prod hM)
  convert hres using 1
  funext ⟨ps, rs⟩
  simp only [crtReconstruct, Function.comp_apply, crt_foldl_eq_sum, Nat.zero_add]

/-! ### 3. Concrete Lagrange interpolation over `ZMod p` and Lipton line decoding -/

/-- Concrete matrix over `ZMod p` read from a `List (List ℕ)` table of size `k × k`. -/
def tableMatrixMod (p k : ℕ) (A : List (List ℕ)) : Matrix (Fin k) (Fin k) (ZMod p) :=
  Matrix.of fun i j ↦ (((A.getD i.val []).getD j.val 0 : ℕ) : ZMod p)

@[simp]
theorem tableMatrixMod_apply (p k : ℕ) (A : List (List ℕ)) (i j : Fin k) :
    tableMatrixMod p k A i j = (((A.getD i.val []).getD j.val 0 : ℕ) : ZMod p) := by rfl

/-- Concrete `i`-th Lagrange basis value at `t` modulo `p` for nodes `xs`. -/
def lagrangeBasisNat (p : ℕ) (xs : List ℕ) (i t : ℕ) : ℕ :=
  let xi := xs.getD i 0
  let num := (xs.zipIdx.foldl (fun acc q ↦
    if q.2 = i then acc else (acc * ((t % p + p - q.1 % p) % p)) % p) 1) % p
  let den := (xs.zipIdx.foldl (fun acc q ↦
    if q.2 = i then acc else (acc * ((xi % p + p - q.1 % p) % p)) % p) 1) % p
  (num * invMod p den) % p

/-- Concrete Lagrange interpolation at `t` modulo `p` from nodes `xs` and values `ys`. -/
def lagrangeEvalNat (p : ℕ) (xs ys : List ℕ) (t : ℕ) : ℕ :=
  ((List.range xs.length).foldl (fun acc i ↦
    (acc + (ys.getD i 0 % p) * lagrangeBasisNat p xs i t) % p) 0) % p

theorem lagrangeEvalNat_lt {p : ℕ} (hp : 0 < p) (xs ys : List ℕ) (t : ℕ) :
    lagrangeEvalNat p xs ys t < p :=
  Nat.mod_lt _ hp

private lemma foldl_lagrange_prod_cast {p i : ℕ} (hp : 0 < p) (a : ℕ) (l : List (ℕ × ℕ))
    (init : ℕ) :
    ((l.foldl (fun acc q ↦
        if q.2 = i then acc else (acc * ((a % p + p - q.1 % p) % p)) % p) init : ℕ) : ZMod p) =
      (init : ZMod p) *
        (l.map fun q ↦ if q.2 = i then (1 : ZMod p) else (a : ZMod p) - q.1).prod := by
  induction l generalizing init with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    split_ifs with hqi
    · rw [ih, one_mul]
    · rw [ih, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod]
      have hle : q.1 % p ≤ a % p + p := by
        have := Nat.mod_lt q.1 hp; omega
      have hsub_cast : (((a % p + p - q.1 % p : ℕ) : ZMod p)) = (a : ZMod p) - (q.1 : ZMod p) := by
        rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
          ZMod.natCast_self, add_zero]
      rw [hsub_cast, mul_assoc]

/-- **Algebraic exactness of `lagrangeEvalNat`**: if `p` is prime, the nodes `xs` are distinct in
`ZMod p`, and `P : (ZMod p)[X]` has `P.natDegree < xs.length` with `ys[i] = P(xs[i])`, then
`(lagrangeEvalNat p xs ys t : ZMod p) = P.eval t`. -/
theorem cast_lagrangeEvalNat_eq_eval {p : ℕ} (hp : p.Prime) {xs ys : List ℕ}
    (hinj : ∀ i j : Fin xs.length, (xs[i.val] : ZMod p) = (xs[j.val] : ZMod p) → i = j)
    {P : (ZMod p)[X]} (hdeg : P.natDegree < xs.length)
    (hy : ∀ i : Fin xs.length, (ys.getD i.val 0 : ZMod p) = P.eval (xs[i.val] : ZMod p))
    (t : ℕ) :
    (lagrangeEvalNat p xs ys t : ZMod p) = P.eval (t : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let v : Fin xs.length → ZMod p := fun i ↦ (xs[i.val] : ZMod p)
  have hvinj : Function.Injective v := fun i j h ↦ hinj i j h
  have hbasis (i : Fin xs.length) :
      (lagrangeBasisNat p xs i.val t : ZMod p) =
        (Lagrange.basis univ v i).eval (t : ZMod p) := by
    unfold lagrangeBasisNat
    set num := (xs.zipIdx.foldl (fun acc q ↦
      if q.2 = i.val then acc else (acc * ((t % p + p - q.1 % p) % p)) % p) 1) % p
    set den := (xs.zipIdx.foldl (fun acc q ↦
      if q.2 = i.val then acc
      else (acc * (((xs.getD i.val 0) % p + p - q.1 % p) % p)) % p) 1) % p
    have hxi : xs.getD i.val 0 = xs[i.val] := by simp [List.getD_eq_getElem?_getD, i.2]
    have hlist_prod (a : ℕ) :
        (xs.zipIdx.map fun q ↦ if q.2 = i.val then (1 : ZMod p) else (a : ZMod p) - q.1).prod =
          ∏ j ∈ univ.erase i, ((a : ZMod p) - v j) := by
      have hof : xs.zipIdx = List.ofFn fun j : Fin xs.length ↦ (xs[j.val], j.val) := by
        apply List.ext_getElem (by simp)
        intro j hj _; simp [List.getElem_zipIdx]
      rw [hof, List.map_ofFn, List.prod_ofFn]
      have hite :
          (∏ j : Fin xs.length, if j.val = i.val then (1 : ZMod p) else (a : ZMod p) - v j) =
            ∏ j ∈ univ.erase i, ((a : ZMod p) - v j) := by
        rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
        simp only [↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j.val ≠ i.val := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
        simp [hne, v]
      simpa [Function.comp_def, v] using hite
    have hnum_cast : (num : ZMod p) = ∏ j ∈ univ.erase i, ((t : ZMod p) - v j) := by
      dsimp only [num]
      rw [ZMod.natCast_mod, foldl_lagrange_prod_cast hp.pos, Nat.cast_one, one_mul, hlist_prod]
    have hden_cast : (den : ZMod p) = ∏ j ∈ univ.erase i, (v i - v j) := by
      dsimp only [den]
      rw [hxi, ZMod.natCast_mod, foldl_lagrange_prod_cast hp.pos, Nat.cast_one, one_mul, hlist_prod]
    have hden_ne : (den : ZMod p) ≠ 0 := by
      rw [hden_cast]
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr ?_
      exact fun h ↦ (mem_erase.mp hj).1 (hvinj h).symm
    have hp_ndvd : ¬ p ∣ den := by rwa [← ZMod.natCast_eq_zero_iff]
    rw [ZMod.natCast_mod, Nat.cast_mul, cast_invMod hp hp_ndvd, hnum_cast, hden_cast]
    rw [Lagrange.basis, eval_prod]
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X,
      Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm]
  have hfold_sum : ∀ m ≤ xs.length,
      (((List.range m).foldl (fun acc i ↦
          (acc + (ys.getD i 0 % p) * lagrangeBasisNat p xs i t) % p) 0 : ℕ) : ZMod p) =
        ∑ i : Fin m, (ys.getD i.val 0 : ZMod p) * (lagrangeBasisNat p xs i.val t : ZMod p) := by
    intro m _; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ZMod.natCast_mod,
        Nat.cast_add, ih (by omega), Nat.cast_mul, ZMod.natCast_mod, Fin.sum_univ_castSucc]
      rfl
  unfold lagrangeEvalNat
  rw [ZMod.natCast_mod, hfold_sum xs.length le_rfl]
  have hsum_eq :
      ∑ i : Fin xs.length, (ys.getD i.val 0 : ZMod p) * (lagrangeBasisNat p xs i.val t : ZMod p) =
        ∑ i : Fin xs.length, P.eval (v i) * (Lagrange.basis univ v i).eval (t : ZMod p) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hy i, hbasis i]
  rw [hsum_eq]
  have hdeg_lt : P.degree < #(univ : Finset (Fin xs.length)) := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
  have hPeq := Lagrange.eq_interpolate (s := univ) hvinj.injOn hdeg_lt
  have hev := congrArg (eval (t : ZMod p)) hPeq
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at hev
  exact hev.symm

/-- Concrete Lipton line interpolation decoder at `0` modulo `p` from values at `1, ..., N + 1`. -/
def liptonDecodeNat (p N : ℕ) (ys : List ℕ) : ℕ :=
  lagrangeEvalNat p ((List.range (N + 1)).map (· + 1)) ys 0

theorem liptonDecodeNat_lt {p N : ℕ} (hp : 0 < p) (ys : List ℕ) :
    liptonDecodeNat p N ys < p :=
  lagrangeEvalNat_lt hp _ _ _

/-- **Exactness of concrete Lipton decoding**: for `p.Prime` with `N + 1 < p`, if `ys` holds
`(A + (i + 1) • R).permanent` for `i < N + 1`, then `(liptonDecodeNat p N ys : ZMod p) =
A.permanent`. -/
theorem liptonDecodeNat_eq_permanent {p N : ℕ} (hp : p.Prime) (hNp : N + 1 < p)
    (A R : Matrix (Fin N) (Fin N) (ZMod p)) (ys : List ℕ)
    (hys : ∀ i : Fin (N + 1),
      (ys.getD i.val 0 : ZMod p) = (A + ((i.val + 1 : ℕ) : ZMod p) • R).permanent) :
    (liptonDecodeNat p N ys : ZMod p) = A.permanent := by
  have : Fact p.Prime := ⟨hp⟩
  let xs := (List.range (N + 1)).map (· + 1)
  have hxs_len : xs.length = N + 1 := by simp [xs]
  have hinj : ∀ i j : Fin xs.length, (xs[i.val] : ZMod p) = (xs[j.val] : ZMod p) → i = j := by
    intro i j hij
    have hi : i.val < N + 1 := hxs_len ▸ i.2
    have hj : j.val < N + 1 := hxs_len ▸ j.2
    have h1 : xs[i.val] = i.val + 1 := by simp [xs]
    have h2 : xs[j.val] = j.val + 1 := by simp [xs]
    rw [h1, h2] at hij
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  have hdeg : (Matrix.permanentLinePoly A R).natDegree < xs.length := by
    rw [hxs_len]
    exact Nat.lt_succ_of_le (by simpa using Matrix.natDegree_permanentLinePoly_le A R)
  have hy' : ∀ i : Fin xs.length,
      (ys.getD i.val 0 : ZMod p) = (Matrix.permanentLinePoly A R).eval (xs[i.val] : ZMod p) := by
    intro i
    have hi : i.val < N + 1 := hxs_len ▸ i.2
    have h1 : xs[i.val] = i.val + 1 := by simp [xs]
    rw [h1, Matrix.eval_permanentLinePoly]
    exact hys ⟨i.val, hi⟩
  have hres := cast_lagrangeEvalNat_eq_eval hp hinj hdeg hy' 0
  simpa [liptonDecodeNat, xs, Matrix.eval_zero_permanentLinePoly] using hres

theorem computableInPolyTime_lagrangeBasisNat {γ : Type} {enc : γ ↪ List Bool}
    {p i t : γ → ℕ} {xs : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hi : ComputableInPolyTime i enc encUnary)
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun c ↦ lagrangeBasisNat (p c) (xs c) (i c) (t c)) enc encNat := by
  have hprod_step (a : γ → ℕ) (ha : ComputableInPolyTime a enc encNat) :
      ComputableInPolyTime
        (fun c ↦ ((xs c).zipIdx.foldl (fun acc q ↦
          if q.2 = i c then acc else (acc * ((a c % p c + p c - q.1 % p c) % p c)) % p c) 1) %
            p c)
        enc encNat := by
    have hzip : ComputableInPolyTime (fun c ↦ (xs c).zipIdx) enc
        (encList (encPair encNat encUnary)) := by fun_prop
    have hstep : ComputableInPolyTime
        (fun r : (γ × ℕ) × (ℕ × ℕ) ↦
          if r.2.2 = i r.1.1 then r.1.2
          else (r.1.2 * ((a r.1.1 % p r.1.1 + p r.1.1 - r.2.1 % p r.1.1) % p r.1.1)) % p r.1.1)
        (encPair (encPair enc encNat) (encPair encNat encUnary)) encNat := by
      let encR := encPair (encPair enc encNat) (encPair encNat encUnary)
      have hc : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) ↦ r.1.1) encR enc :=
        (ComputableInPolyTime.fst (encPair enc encNat) (encPair encNat encUnary)).fst'
      have hacc : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) ↦ r.1.2) encR encNat :=
        (ComputableInPolyTime.fst (encPair enc encNat) (encPair encNat encUnary)).snd'
      have hq1 : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) ↦ r.2.1) encR encNat :=
        (ComputableInPolyTime.snd (encPair enc encNat) (encPair encNat encUnary)).fst'
      have hp_b := ComputableInPolyTime.unary_to_binary.comp (hp.comp hc)
      have ha_b := ha.comp hc
      have hcond : ComputableInPolyTime
          (fun r : (γ × ℕ) × (ℕ × ℕ) ↦ decide (r.2.2 = i r.1.1)) encR encBool := by fun_prop
      have hfactor := ComputableInPolyTime.binary_mod.comp
        ((ComputableInPolyTime.binary_sub'
          (ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_mod.comp (ha_b.prod hp_b)) hp_b)
          (ComputableInPolyTime.binary_mod.comp (hq1.prod hp_b))).prod hp_b)
      have hmul := ComputableInPolyTime.binary_mod.comp
        ((ComputableInPolyTime.binary_mul.comp (hacc.prod hfactor)).prod hp_b)
      convert hcond.ite' hacc hmul using 1
      funext r
      simp only [Function.comp_apply, decide_eq_true_eq]
    have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
      (encP := enc) (encA := encPair encNat encUnary)
      (encL := encList (encPair encNat encUnary)) (encB := encNat)
      (par := id) (list := fun c ↦ (xs c).zipIdx) (init := fun _ ↦ 1)
      (step := fun c acc q ↦
        if q.2 = i c then acc else (acc * ((a c % p c + p c - q.1 % p c) % p c)) % p c)
      .id' hzip (.const 1) hstep
      (growth := fun c ↦ p c + (encNat (a c)).length + 1)
      ((hp.polyBounded.add ha.polyBounded_length).add (.const 1))
      (fun c s q _ ↦ by
        simp only [id_eq, Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
        split_ifs
        · omega
        · by_cases hp0 : p c = 0
          · simp only [hp0, Nat.mod_zero, add_zero]
            have hmul := Nat.size_mul_le s (a c - q.1)
            have hsub := Nat.size_le_size (Nat.sub_le (a c) q.1)
            omega
          · have hlt : (s * ((a c % p c + p c - q.1 % p c) % p c)) % p c < p c :=
              Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)
            have hsz := Nat.size_le_self ((s * ((a c % p c + p c - q.1 % p c) % p c)) % p c)
            omega)
    exact ComputableInPolyTime.binary_mod.comp
      (hfold.prod (ComputableInPolyTime.unary_to_binary.comp hp))
  have hnum := hprod_step t ht
  have hxi : ComputableInPolyTime (fun c ↦ (xs c).getD (i c) 0) enc encNat := by fun_prop
  have hden := hprod_step (fun c ↦ (xs c).getD (i c) 0) hxi
  have hinv := computableInPolyTime_invMod.comp (hp.prod hden)
  have hp_b := ComputableInPolyTime.unary_to_binary.comp hp
  unfold lagrangeBasisNat
  exact ComputableInPolyTime.binary_mod.comp
    ((ComputableInPolyTime.binary_mul.comp (hnum.prod hinv)).prod hp_b)

theorem computableInPolyTime_lagrangeEvalNat {γ : Type} {enc : γ ↪ List Bool}
    {p t : γ → ℕ} {xs ys : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hys : ComputableInPolyTime ys enc (encList encNat))
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun c ↦ lagrangeEvalNat (p c) (xs c) (ys c) (t c)) enc encNat := by
  have hbasis := computableInPolyTime_lagrangeBasisNat
    (enc := encPair enc encUnary)
    (hp.comp (.fst enc encUnary)) (hxs.comp (.fst enc encUnary))
    (.snd enc encUnary) (ht.comp (.fst enc encUnary))
  have hterm : ComputableInPolyTime
      (fun r : γ × ℕ ↦
        ((ys r.1).getD r.2 0 % p r.1) * lagrangeBasisNat (p r.1) (xs r.1) r.2 (t r.1))
      (encPair enc encUnary) encNat := by
    have hp_b : ComputableInPolyTime (fun r : γ × ℕ ↦ p r.1) (encPair enc encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hp.comp (.fst enc encUnary))
    have hy_i : ComputableInPolyTime (fun r : γ × ℕ ↦ (ys r.1).getD r.2 0)
        (encPair enc encUnary) encNat := by fun_prop
    exact ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.binary_mod.comp (hy_i.prod hp_b)).prod hbasis)
  have hlist : ComputableInPolyTime
      (fun c ↦ (List.range (xs c).length).map fun i ↦
        ((ys c).getD i 0 % p c) * lagrangeBasisNat (p c) (xs c) i (t c))
      enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) hterm
  have hsum := ComputableInPolyTime.binary_sum.comp hlist
  have hres := ComputableInPolyTime.binary_mod.comp
    (hsum.prod (ComputableInPolyTime.unary_to_binary.comp hp))
  convert hres using 1
  funext c
  simp only [lagrangeEvalNat, Function.comp_apply]
  have hfold_mod : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      (l.foldl (fun acc i ↦ (acc + f i) % p c) init) % p c =
        (init + (l.map f).sum) % p c := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  rw [hfold_mod, Nat.zero_add]

theorem computableInPolyTime_liptonDecodeNat {γ : Type} {enc : γ ↪ List Bool}
    {p N : γ → ℕ} {ys : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary)
    (hys : ComputableInPolyTime ys enc (encList encNat)) :
    ComputableInPolyTime (fun c ↦ liptonDecodeNat (p c) (N c) (ys c)) enc encNat := by
  have hnodes : ComputableInPolyTime
      (fun c ↦ (List.range (N c + 1)).map (· + 1)) enc (encList encNat) := by
    have hstep : ComputableInPolyTime (fun q : γ × ℕ ↦ q.2 + 1) (encPair enc encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (by fun_prop)) hstep
  exact computableInPolyTime_lagrangeEvalNat hp hnodes hys (.const 0)

-- Non-vacuity check: `isPrimeBool 7 = true`, `invMod 7 3 = 5`, and CRT recovery on `[3, 5]`.
example :
    isPrimeBool 7 = true ∧ invMod 7 3 = 5 ∧ crtReconstruct [3, 5] [2, 1] = 11 :=
  ⟨by decide, by decide, by decide⟩

end PaperLib.Computability.Complexity
