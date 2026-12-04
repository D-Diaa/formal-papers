module

public import PaperLib.NumberTheory.CongruentPrimes.Basic

import PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift
import PaperLib.NumberTheory.CongruentPrimes.ProgressionClusters
import Mathlib.Data.Nat.Count

/-!
# Shiu's Theorem on Strings of Congruent Consecutive Primes

This module proves D. K. L. Shiu's theorem on arbitrarily long strings of consecutive primes in
coprime arithmetic progressions (Shiu 2000, *J. London Math. Soc.* (2) 61, 359–373, Theorem 1)
under standard Lean axioms via the Maynard–Tao prime-cluster method in arithmetic progressions
(`Nat.maynard_tao_admissible_prime_clusters_modEq`) combined with the intermediate-composite
Chinese Remainder Theorem sieve of Banks, Freiberg, and Turnage-Butterbaugh (*Acta Arith.* 167
(2015), 261–266), together with corollaries for threshold existence, $1$-indexed consecutive
blocks (`Nat.HasConsecutivePrimesModEq` and `Nat.HasConsecutivePrimesModOne`), and base-power
moduli $b^n$.

## Main declarations

- `Nat.frequently_nth_prime_add_modEq`: for every $q \ge 1$, every $a$ coprime to $q$, and every
  string length $k \in \mathbb{N}$, infinitely many $n \in \mathbb{N}$ satisfy
  `∀ j < k, Nat.nth Nat.Prime (n + j) ≡ a [MOD q]`.
- `Nat.exists_gt_nth_prime_add_modEq`: threshold existence of a $0$-indexed starting position
  $n \ge N$.
- `Nat.frequently_hasConsecutivePrimesModEq`, `Nat.exists_hasConsecutivePrimesModEq`: $1$-indexed
  congruent consecutive-prime blocks.
- `Nat.frequently_hasConsecutivePrimesModOne`, `Nat.exists_hasConsecutivePrimesModOne`:
  specialization to residue $a = 1$.
- `Nat.exists_hasConsecutivePrimesModOne_pow`, `Nat.exists_hasConsecutivePrimesModOne_two_pow`:
  base-power ($b^n$) and dyadic ($2^n$) consecutive-prime blocks.
-/

public section

namespace Nat

/-! ### 1. Shiu's Theorem on Strings of Congruent Consecutive Primes -/

/-- **Shiu's theorem on strings of congruent primes** (D. K. L. Shiu, *Strings of congruent
primes*, J. London Math. Soc. (2) 61 (2000), no. 2, 359–373, Theorem 1; proved via W. D. Banks,
T. Freiberg, and C. L. Turnage-Butterbaugh, *Consecutive primes in tuples*, Acta Arith. 167
(2015), no. 3, 261–266): for every modulus $q \ge 1$, every residue $a$ coprime to $q$, and every
string length $k \in \mathbb{N}$, there exist infinitely many starting indices $n \in \mathbb{N}$
such that all $k$ consecutive primes `Nat.nth Nat.Prime (n + j)` ($0 \le j < k$) satisfy
$p_{n+j+1} \equiv a \pmod{q}$. -/
theorem frequently_nth_prime_add_modEq {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) (k : ℕ) :
    ∃ᶠ n in Filter.atTop, ∀ j < k, Nat.nth Nat.Prime (n + j) ≡ a [MOD q] := by
  by_cases hk0 : k = 0
  · subst hk0
    exact Filter.Frequently.of_forall fun _ j hj ↦ absurd hj (Nat.not_lt_zero j)
  by_cases hk1 : k = 1
  · subst hk1
    refine (frequently_nth_prime_modEq hq hcop).mono fun n hn j hj ↦ ?_
    obtain rfl : j = 0 := by omega
    simpa only [add_zero] using hn
  have hk2 : 2 ≤ k := by omega
  obtain ⟨K, hkK, hMT⟩ := maynard_tao_admissible_prime_clusters_modEq k
  have hK2 : 2 ≤ K := le_trans hk2 hkK
  obtain ⟨H, hHcard, hadm, h0H, hdvdH⟩ := exists_admissible_mul_finset_zero_mem hq hK2
  have hH2 : 2 ≤ H.card := hHcard ▸ hK2
  obtain ⟨W₀, b₀, P_max, hW₀, hqW₀, hb₀a, hb₀cop, hcomp⟩ :=
    exists_bftb_composite_sieve_modulus hq hcop h0H hH2 hdvdH
  have hnth_inj : Function.Injective (Nat.nth Nat.Prime) :=
    (nth_strictMono infinite_setOfPred_prime).injective
  have hcount_nth : ∀ m : ℕ, Nat.count Nat.Prime (Nat.nth Nat.Prime m) = m := fun m ↦
    hnth_inj (nth_count (nth_mem_of_infinite infinite_setOfPred_prime m))
  rw [Filter.frequently_atTop]
  intro N₀
  let M_thr := max (Nat.nth Nat.Prime N₀ + 1) P_max
  obtain ⟨x, hxM, hxb₀, hprime_card⟩ := hMT H hHcard hadm hW₀ hb₀cop M_thr
  have hx_gt_N₀ : Nat.nth Nat.Prime N₀ < x :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hxM)
  have hx_ge_P : P_max ≤ x := (le_max_right _ _).trans hxM
  let h_max := H.max' ⟨0, h0H⟩
  let P_x := (Finset.Icc x (x + h_max)).filter Nat.Prime
  have himg_sub : (H.filter (fun h ↦ (x + h).Prime)).image (x + ·) ⊆ P_x := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hhH, hxh_pr⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right x h, Nat.add_le_add_left (H.le_max' h hhH) x⟩,
        hxh_pr⟩
  have hk_Px : k ≤ P_x.card := by
    calc k ≤ (H.filter (fun h ↦ (x + h).Prime)).card := hprime_card
      _ = ((H.filter (fun h ↦ (x + h).Prime)).image (x + ·)).card :=
          (Finset.card_image_of_injective _ (fun _ _ heq ↦ Nat.add_left_cancel heq)).symm
      _ ≤ P_x.card := Finset.card_le_card himg_sub
  have hy_mod : ∀ y ∈ P_x, y ≡ a [MOD q] := by
    intro y hy
    obtain ⟨hy_Icc, hy_pr⟩ := Finset.mem_filter.mp hy
    have hyx_H : y - x ∈ H := hcomp hx_ge_P hxb₀ hy_Icc hy_pr
    have hyx_mod : y - x ≡ 0 [MOD q] := by
      rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd (hdvdH (y - x) hyx_H), Nat.zero_mod]
    calc y = x + (y - x) := (Nat.add_sub_of_le (Finset.mem_Icc.mp hy_Icc).1).symm
      _ ≡ a + 0 [MOD q] := ((hxb₀.of_dvd hqW₀).trans hb₀a).add hyx_mod
      _ = a := Nat.add_zero a
  let n₀ := Nat.count Nat.Prime x
  have hN₀_le : N₀ ≤ n₀ := by
    dsimp only [n₀]
    rw [← hcount_nth N₀, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hx_gt_N₀.le))
  refine ⟨n₀, hN₀_le, fun j hj ↦ hy_mod _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_,
    nth_mem_of_infinite infinite_setOfPred_prime (n₀ + j)⟩)⟩
  set q_j := Nat.nth Nat.Prime (n₀ + j)
  have hq_j_pr : q_j.Prime := nth_mem_of_infinite infinite_setOfPred_prime (n₀ + j)
  have hcnt_qj : Nat.count Nat.Prime q_j = n₀ + j := hcount_nth (n₀ + j)
  refine ⟨?_, ?_⟩
  · by_contra! hlt_x
    have hsub : insert q_j ((Finset.range q_j).filter Nat.Prime) ⊆
        (Finset.range x).filter Nat.Prime := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu_r
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_x, hq_j_pr⟩
      · obtain ⟨hu_lt, hu_pr⟩ := Finset.mem_filter.mp hu_r
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hu_lt).trans hlt_x), hu_pr⟩
    have hnotMem : q_j ∉ (Finset.range q_j).filter Nat.Prime := fun hm ↦
      (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).false
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotMem, ← Nat.count_eq_card_filter_range,
      ← Nat.count_eq_card_filter_range, hcnt_qj] at hcard_le
    change n₀ + j + 1 ≤ n₀ at hcard_le
    omega
  · by_contra! hgt_max
    have hdisj : Disjoint ((Finset.range x).filter Nat.Prime) P_x :=
      Finset.disjoint_left.mpr fun u hu_r hu_P ↦ by
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hu_r).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu_P).1).1
        omega
    have hsub : (Finset.range x).filter Nat.Prime ∪ P_x ⊆
        (Finset.range q_j).filter Nat.Prime := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu_r | hu_P
      · obtain ⟨hu_lt, hu_pr⟩ := Finset.mem_filter.mp hu_r
        have hlt_qj : u < q_j := lt_trans (Finset.mem_range.mp hu_lt)
          (lt_of_le_of_lt (Nat.le_add_right x h_max) hgt_max)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_qj, hu_pr⟩
      · obtain ⟨hu_Icc, hu_pr⟩ := Finset.mem_filter.mp hu_P
        have hlt_qj : u < q_j := lt_of_le_of_lt (Finset.mem_Icc.mp hu_Icc).2 hgt_max
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_qj, hu_pr⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, ← Nat.count_eq_card_filter_range,
      ← Nat.count_eq_card_filter_range, hcnt_qj] at hcard_le
    change n₀ + P_x.card ≤ n₀ + j at hcard_le
    omega

/-! ### 2. Threshold, $1$-Indexed, and Base-Power Corollaries -/

/-- For every modulus $q \ge 1$, every residue $a$ coprime to $q$, every string length $k \in
\mathbb{N}$, and every threshold $N \in \mathbb{N}$, there exists $n \ge N$ such that
`∀ j < k, Nat.nth Nat.Prime (n + j) ≡ a [MOD q]`. -/
theorem exists_gt_nth_prime_add_modEq {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q)
    (k N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ j < k, Nat.nth Nat.Prime (n + j) ≡ a [MOD q] :=
  (frequently_nth_prime_add_modEq hq hcop k).forall_exists_of_atTop N

/-- Infinitely many starting indices $m \in \mathbb{N}$ witness `Nat.HasConsecutivePrimesModEq`
whenever $q \ge 1$ and $\gcd(a, q) = 1$. -/
theorem frequently_hasConsecutivePrimesModEq {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q)
    (k : ℕ) :
    ∃ᶠ m in Filter.atTop, HasConsecutivePrimesModEq q a k m :=
  (frequently_nth_prime_add_modEq hq hcop k).mono fun m hm ↦
    (hasConsecutivePrimesModEq_iff_nth q a k m).mpr hm

/-- For every modulus $q \ge 1$, every residue $a$ coprime to $q$, and every length
$k \in \mathbb{N}$, there exists $m \in \mathbb{N}$ witnessing `Nat.HasConsecutivePrimesModEq`. -/
theorem exists_hasConsecutivePrimesModEq {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) (k : ℕ) :
    ∃ m : ℕ, HasConsecutivePrimesModEq q a k m :=
  let ⟨m, _, hm⟩ := exists_gt_nth_prime_add_modEq hq hcop k 0
  ⟨m, (hasConsecutivePrimesModEq_iff_nth q a k m).mpr hm⟩

/-- Infinitely many starting indices $m \in \mathbb{N}$ witness
`Nat.HasConsecutivePrimesModOne q k m` whenever $q \ge 1$. -/
theorem frequently_hasConsecutivePrimesModOne {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    ∃ᶠ m in Filter.atTop, HasConsecutivePrimesModOne q k m :=
  frequently_hasConsecutivePrimesModEq hq (Nat.coprime_one_left q) k

/-- For every modulus $q \ge 1$ and every length $k \in \mathbb{N}$, there exists
$m \in \mathbb{N}$ witnessing `Nat.HasConsecutivePrimesModOne q k m`. -/
theorem exists_hasConsecutivePrimesModOne {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    ∃ m : ℕ, HasConsecutivePrimesModOne q k m :=
  exists_hasConsecutivePrimesModEq hq (Nat.coprime_one_left q) k

/-- Base-power specialization of Shiu's theorem: for every base $b \ge 1$ and every
$n \in \mathbb{N}$, there exists $m \in \mathbb{N}$ witnessing $n$ consecutive primes congruent to
$1$ modulo $b^n$. -/
theorem exists_hasConsecutivePrimesModOne_pow {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    ∃ m : ℕ, HasConsecutivePrimesModOne (b ^ n) n m :=
  exists_hasConsecutivePrimesModOne (Nat.one_le_pow n b hb) n

/-- Dyadic specialization of Shiu's theorem: for every $n \in \mathbb{N}$, there exists
$m \in \mathbb{N}$ witnessing $n$ consecutive primes congruent to $1$ modulo $2^n$. -/
theorem exists_hasConsecutivePrimesModOne_two_pow (n : ℕ) :
    ∃ m : ℕ, HasConsecutivePrimesModOne (2 ^ n) n m :=
  exists_hasConsecutivePrimesModOne_pow (Nat.le_succ 1) n

end Nat
