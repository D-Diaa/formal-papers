module

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Order.Lattice.Nat
public import PaperLib.Data.Nat.Popcount

/-!
# Binary Sum-of-Digits Differences and 2-Adic Valuation Identities

This module develops the forward and backward first differences `PaperLib.Nat.binaryDigitDiffSucc`
and `PaperLib.Nat.binaryDigitDiffPred` of the binary sum-of-digits (Hamming-weight) function
`Nat.popcount` from `PaperLib.Data.Nat.Popcount`, the carry / 2-adic valuation identity relating
$s(n + 1) - s(n)$ to $v_2(n + 1)$, the congruence characterization of level sets
$\{n : \Delta s(n) = k\}$, and the exact first-occurrence (`sInf`) and periodic-copy identities
below $2^{1 - k}$.

## Main declarations

* `PaperLib.Nat.binaryDigitDiffSucc`, `PaperLib.Nat.binaryDigitDiffSucc_def`: the 0-indexed
  forward difference `((n + 1).popcount : ℤ) - n.popcount`, with base evaluations
  `PaperLib.Nat.binaryDigitDiffSucc_zero` and `PaperLib.Nat.binaryDigitDiffSucc_one`, parity
  recurrences `PaperLib.Nat.binaryDigitDiffSucc_even` and `PaperLib.Nat.binaryDigitDiffSucc_odd`,
  and upper bound `PaperLib.Nat.binaryDigitDiffSucc_le_one`.
* `PaperLib.Nat.popcount_succ_add_padicValNat`,
  `PaperLib.Nat.binaryDigitDiffSucc_eq_one_sub_padicValNat`: the carry identity
  `(n + 1).popcount + padicValNat 2 (n + 1) = n.popcount + 1` and
  `binaryDigitDiffSucc n = 1 - padicValNat 2 (n + 1)`.
* `PaperLib.Nat.binaryDigitDiffSucc_eq_iff`, `PaperLib.Nat.binaryDigitDiffSucc_eq_iff'`,
  `PaperLib.Nat.binaryDigitDiffSucc_ne_of_one_lt`: modular congruence characterization of
  `binaryDigitDiffSucc n = k` for $k \le 1$, and impossibility for $1 < k$.
* `PaperLib.Nat.lt_binaryDigitDiffSucc_of_lt`, `PaperLib.Nat.sInf_binaryDigitDiffSucc_eq`,
  `PaperLib.Nat.binaryDigitDiffSucc_two_pow_add`, `PaperLib.Nat.binaryDigitDiffPred`,
  `PaperLib.Nat.binaryDigitDiffPred_def`, `PaperLib.Nat.sInf_binaryDigitDiffPred_eq`,
  `PaperLib.Nat.binaryDigitDiffPred_two_pow_add`: exact first-occurrence hitting times and dyadic
  periodic-copy identities in both 0-indexed and 1-indexed conventions.

## References

* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  `doi:10.1017/cbo9780511546563`.
* J. Bésineau, *Indépendance statistique d'ensembles liés à la fonction "somme des chiffres"*,
  Acta Arith. (1972), `doi:10.4064/aa-20-4-401-416`.
* H. Delange, *Sur la fonction sommatoire de la fonction somme des chiffres*, Enseign. Math. 21
  (1975), 31–47, `doi:10.5169/seals-47328`.
* C. Mauduit and J. Rivat, *Sur un problème de Gelfond : la somme des chiffres des nombres
  premiers*, Ann. of Math. (2010), `doi:10.4007/annals.2010.171.1591`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, American Mathematical
  Society, 2015, `doi:10.1090/gsm/163`.

All results are proved under standard Lean axioms.
-/

public section

open Nat

namespace PaperLib.Nat

/-! ### 1. Successive Differences -/

/-- The 0-indexed successive difference `((n + 1).popcount : ℤ) - n.popcount` of the binary
sum-of-digits function `Nat.popcount`. -/
def binaryDigitDiffSucc (n : ℕ) : ℤ :=
  ((n + 1).popcount : ℤ) - n.popcount

/-- Definitional equality for `PaperLib.Nat.binaryDigitDiffSucc`. -/
lemma binaryDigitDiffSucc_def (n : ℕ) :
    binaryDigitDiffSucc n = ((n + 1).popcount : ℤ) - n.popcount := by
  rw [binaryDigitDiffSucc]

/-- Base evaluation of `PaperLib.Nat.binaryDigitDiffSucc` at $0$: $s(1) - s(0) = 1$. -/
@[simp, grind =]
theorem binaryDigitDiffSucc_zero : binaryDigitDiffSucc 0 = 1 := by
  rw [binaryDigitDiffSucc_def, Nat.zero_add, Nat.popcount_one, Nat.popcount_zero]
  norm_num

/-- Base evaluation of `PaperLib.Nat.binaryDigitDiffSucc` at $1$: $s(2) - s(1) = 0$. -/
@[simp, grind =]
theorem binaryDigitDiffSucc_one : binaryDigitDiffSucc 1 = 0 := by
  rw [binaryDigitDiffSucc_def, show (1 + 1 : ℕ) = 2 * 1 by rfl, Nat.popcount_two_mul,
    Nat.popcount_one]
  norm_num

/-- Even-index evaluation: $s(2n + 1) - s(2n) = 1$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem binaryDigitDiffSucc_even (n : ℕ) : binaryDigitDiffSucc (2 * n) = 1 := by
  rw [binaryDigitDiffSucc_def, Nat.popcount_two_mul_add_one, Nat.popcount_two_mul]
  omega

/-- Odd-index recurrence: $s(2n + 2) - s(2n + 1) = (s(n + 1) - s(n)) - 1$ for all
$n \in \mathbb{N}$. -/
@[simp, grind =]
theorem binaryDigitDiffSucc_odd (n : ℕ) :
    binaryDigitDiffSucc (2 * n + 1) = binaryDigitDiffSucc n - 1 := by
  rw [binaryDigitDiffSucc_def, binaryDigitDiffSucc_def,
    show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
    Nat.popcount_two_mul, Nat.popcount_two_mul_add_one]
  omega

/-- Upper bound: $s(n + 1) - s(n) \le 1$ for all $n \in \mathbb{N}$. -/
theorem binaryDigitDiffSucc_le_one (n : ℕ) : binaryDigitDiffSucc n ≤ 1 := by
  have h := Nat.popcount_add_le n 1
  rw [Nat.popcount_one] at h
  rw [binaryDigitDiffSucc_def]
  omega

/-- Every integer strictly greater than $1$ is omitted from the range of
`PaperLib.Nat.binaryDigitDiffSucc`. -/
theorem binaryDigitDiffSucc_ne_of_one_lt {n : ℕ} {k : ℤ} (hk : 1 < k) :
    binaryDigitDiffSucc n ≠ k := by
  have h := binaryDigitDiffSucc_le_one n
  omega

/-! ### 2. Carry / 2-Adic Valuation Identity and Modular Congruence -/

/-- **Carry identity**: `(n + 1).popcount + padicValNat 2 (n + 1) = n.popcount + 1` for all
$n \in \mathbb{N}$. -/
theorem popcount_succ_add_padicValNat (n : ℕ) :
    (n + 1).popcount + padicValNat 2 (n + 1) = n.popcount + 1 := by
  have h := Nat.popcount_add_add_multiplicity_two_choose n 1
  rw [Nat.choose_succ_self_right, Nat.popcount_one, ← padicValNat_def] at h
  exact h

/-- Signed carry formula: $s(n + 1) - s(n) = 1 - v_2(n + 1)$ for all $n \in \mathbb{N}$. -/
theorem binaryDigitDiffSucc_eq_one_sub_padicValNat (n : ℕ) :
    binaryDigitDiffSucc n = 1 - (padicValNat 2 (n + 1) : ℤ) := by
  have h := popcount_succ_add_padicValNat n
  rw [binaryDigitDiffSucc_def]
  omega

private lemma padicValNat_two_eq_iff {m v : ℕ} (hm : m ≠ 0) :
    padicValNat 2 m = v ↔ m % 2 ^ (v + 1) = 2 ^ v := by
  rw [padicValNat_def,
    show multiplicity 2 m = v ↔ v ≤ multiplicity 2 m ∧ ¬ v + 1 ≤ multiplicity 2 m by omega,
    ← Nat.pow_dvd_iff_le_multiplicity (by decide : (2 : ℕ) ≠ 1) hm,
    ← Nat.pow_dvd_iff_le_multiplicity (by decide : (2 : ℕ) ≠ 1) hm]
  constructor
  · rintro ⟨⟨t, rfl⟩, hndvd⟩
    rw [pow_succ, Nat.mul_mod_mul_left]
    have ht : t % 2 = 1 := by
      by_contra hne
      have h0 : t % 2 = 0 := by omega
      apply hndvd
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left (2 ^ v) (Nat.dvd_of_mod_eq_zero h0)
    rw [ht, mul_one]
  · intro hmod
    have hpos : 0 < 2 ^ v := by positivity
    have hdiv := Nat.div_add_mod m (2 ^ (v + 1))
    rw [hmod] at hdiv
    set q := m / 2 ^ (v + 1)
    constructor
    · refine ⟨2 * q + 1, ?_⟩
      rw [← hdiv, pow_succ]
      ring
    · intro hdvd
      rw [Nat.dvd_iff_mod_eq_zero.mp hdvd] at hmod
      omega

private lemma succ_mod_two_pow_eq_iff (n v : ℕ) :
    (n + 1) % 2 ^ (v + 1) = 2 ^ v ↔ n % 2 ^ (v + 1) = 2 ^ v - 1 := by
  have hpos : 0 < 2 ^ v := by positivity
  have hpow : 2 ^ (v + 1) = 2 * 2 ^ v := Nat.pow_succ'
  rw [hpow]
  set M := 2 * 2 ^ v
  set r := n % M
  set q := n / M
  have hr : r < M := Nat.mod_lt n (by omega)
  have hnq : n = M * q + r := (Nat.div_add_mod n M).symm
  rcases lt_or_eq_of_le (by omega : r + 1 ≤ M) with hlt | heq
  · have hmod : (n + 1) % M = r + 1 := by
      rw [hnq, add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    omega
  · have hmod : (n + 1) % M = 0 := by
      rw [hnq, add_assoc, heq, show M * q + M = M * (q + 1) by ring, Nat.mul_mod_right]
    rw [hmod]
    omega

/-- Congruence characterization of `binaryDigitDiffSucc n = k` for $k \le 1$:
$s(n + 1) - s(n) = k \iff (n + 1) \bmod 2^{2 - k} = 2^{1 - k}$. -/
theorem binaryDigitDiffSucc_eq_iff {n : ℕ} {k : ℤ} (hk : k ≤ 1) :
    binaryDigitDiffSucc n = k ↔ (n + 1) % 2 ^ (2 - k).toNat = 2 ^ (1 - k).toNat := by
  rw [binaryDigitDiffSucc_eq_one_sub_padicValNat]
  have h1 : ((1 - k).toNat : ℤ) = 1 - k := Int.toNat_of_nonneg (sub_nonneg.mpr hk)
  have h2 : ((2 - k).toNat : ℤ) = 2 - k := Int.toNat_of_nonneg (by omega)
  have h21 : (2 - k).toNat = (1 - k).toNat + 1 := by omega
  have hval : 1 - (padicValNat 2 (n + 1) : ℤ) = k ↔ padicValNat 2 (n + 1) = (1 - k).toNat := by
    omega
  rw [h21, hval]
  exact padicValNat_two_eq_iff (Nat.succ_ne_zero n)

/-- Congruence characterization of `binaryDigitDiffSucc n = k` for $k \le 1$ in terms of $n$:
$s(n + 1) - s(n) = k \iff n \bmod 2^{2 - k} = 2^{1 - k} - 1$. -/
theorem binaryDigitDiffSucc_eq_iff' {n : ℕ} {k : ℤ} (hk : k ≤ 1) :
    binaryDigitDiffSucc n = k ↔ n % 2 ^ (2 - k).toNat = 2 ^ (1 - k).toNat - 1 := by
  have h1 : ((1 - k).toNat : ℤ) = 1 - k := Int.toNat_of_nonneg (sub_nonneg.mpr hk)
  have h2 : ((2 - k).toNat : ℤ) = 2 - k := Int.toNat_of_nonneg (by omega)
  have h21 : (2 - k).toNat = (1 - k).toNat + 1 := by omega
  rw [binaryDigitDiffSucc_eq_iff hk, h21]
  exact succ_mod_two_pow_eq_iff n (1 - k).toNat

/-! ### 3. First Occurrence (`sInf`) and Periodic Copies -/

/-- Strict lower bound before the first hitting time: for $k \le 1$ and $i < 2^{1 - k} - 1$,
$k < s(i + 1) - s(i)$. -/
theorem lt_binaryDigitDiffSucc_of_lt {k : ℤ} (hk : k ≤ 1) {i : ℕ}
    (hi : i < 2 ^ (1 - k).toNat - 1) : k < binaryDigitDiffSucc i := by
  have hi1 : i + 1 < 2 ^ (1 - k).toNat := by
    have hpos : 1 ≤ 2 ^ (1 - k).toNat := Nat.one_le_two_pow
    omega
  have hdvd : 2 ^ padicValNat 2 (i + 1) ∣ i + 1 := by
    rw [padicValNat_def]
    exact pow_multiplicity_dvd 2 (i + 1)
  have hle : 2 ^ padicValNat 2 (i + 1) ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hdvd
  have hpow : 2 ^ padicValNat 2 (i + 1) < 2 ^ (1 - k).toNat := lt_of_le_of_lt hle hi1
  have hlt : padicValNat 2 (i + 1) < (1 - k).toNat :=
    (Nat.pow_lt_pow_iff_right one_lt_two).mp hpow
  have h1' : (padicValNat 2 (i + 1) : ℤ) < ((1 - k).toNat : ℤ) := Int.ofNat_lt.mpr hlt
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hk)] at h1'
  rw [binaryDigitDiffSucc_eq_one_sub_padicValNat]
  exact lt_sub_iff_add_lt.mpr (add_comm k _ ▸ lt_sub_iff_add_lt.mp h1')

/-- First hitting time of $k \le 1$ for `PaperLib.Nat.binaryDigitDiffSucc`:
$\inf \{n \in \mathbb{N} \mid s(n + 1) - s(n) = k\} = 2^{1 - k} - 1$. -/
theorem sInf_binaryDigitDiffSucc_eq {k : ℤ} (hk : k ≤ 1) :
    sInf {n : ℕ | binaryDigitDiffSucc n = k} = 2 ^ (1 - k).toNat - 1 := by
  have h1 : ((1 - k).toNat : ℤ) = 1 - k := Int.toNat_of_nonneg (sub_nonneg.mpr hk)
  have h2 : ((2 - k).toNat : ℤ) = 2 - k := Int.toNat_of_nonneg (by omega)
  have h21 : (2 - k).toNat = (1 - k).toNat + 1 := by omega
  have hpow_pos : 1 ≤ 2 ^ (1 - k).toNat := Nat.one_le_two_pow
  have hpow_lt : 2 ^ (1 - k).toNat < 2 ^ (2 - k).toNat := by
    rw [h21, pow_succ']
    omega
  have hmem : 2 ^ (1 - k).toNat - 1 ∈ {n : ℕ | binaryDigitDiffSucc n = k} := by
    change binaryDigitDiffSucc (2 ^ (1 - k).toNat - 1) = k
    rw [binaryDigitDiffSucc_eq_iff hk, Nat.sub_add_cancel hpow_pos, Nat.mod_eq_of_lt hpow_lt]
  have hle : sInf {n : ℕ | binaryDigitDiffSucc n = k} ≤ 2 ^ (1 - k).toNat - 1 :=
    Nat.sInf_le hmem
  have hsInf : binaryDigitDiffSucc (sInf {n : ℕ | binaryDigitDiffSucc n = k}) = k :=
    Nat.sInf_mem ⟨2 ^ (1 - k).toNat - 1, hmem⟩
  have hmod := (binaryDigitDiffSucc_eq_iff hk).mp hsInf
  have hmod_le := Nat.mod_le (sInf {n : ℕ | binaryDigitDiffSucc n = k} + 1) (2 ^ (2 - k).toNat)
  rw [hmod] at hmod_le
  omega

/-- Periodic-copy identity for `PaperLib.Nat.binaryDigitDiffSucc`: for $k \le 1$ and
$i < 2^{1 - k} - 1$, $\Delta s(2^{1 - k} + i) = \Delta s(i)$. -/
theorem binaryDigitDiffSucc_two_pow_add {k : ℤ} (hk : k ≤ 1) {i : ℕ}
    (hi : i < 2 ^ (1 - k).toNat - 1) :
    binaryDigitDiffSucc (2 ^ (1 - k).toNat + i) = binaryDigitDiffSucc i := by
  set d := binaryDigitDiffSucc i
  have hd_le : d ≤ 1 := binaryDigitDiffSucc_le_one i
  have hk_lt : k < d := lt_binaryDigitDiffSucc_of_lt hk hi
  have h1d : (2 - d).toNat ≤ (1 - k).toNat := Int.toNat_le_toNat (by omega)
  have hdvd : 2 ^ (2 - d).toNat ∣ 2 ^ (1 - k).toNat := Nat.pow_dvd_pow 2 h1d
  have hi_mod : (i + 1) % 2 ^ (2 - d).toNat = 2 ^ (1 - d).toNat :=
    (binaryDigitDiffSucc_eq_iff hd_le).mp rfl
  refine (binaryDigitDiffSucc_eq_iff hd_le).mpr ?_
  rw [show 2 ^ (1 - k).toNat + i + 1 = (i + 1) + 2 ^ (1 - k).toNat by omega,
    Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, add_zero, Nat.mod_mod, hi_mod]

/-- The 1-indexed backward difference `(n.popcount : ℤ) - (n - 1).popcount` of the binary
sum-of-digits function `Nat.popcount` (equal to $0$ at $n = 0$ by truncated natural
subtraction). -/
def binaryDigitDiffPred (n : ℕ) : ℤ :=
  (n.popcount : ℤ) - (n - 1).popcount

/-- Definitional equality for `PaperLib.Nat.binaryDigitDiffPred`. -/
lemma binaryDigitDiffPred_def (n : ℕ) :
    binaryDigitDiffPred n = (n.popcount : ℤ) - (n - 1).popcount := by
  rw [binaryDigitDiffPred]

/-- Base evaluation of `PaperLib.Nat.binaryDigitDiffPred` at $0$: $s(0) - s(0) = 0$. -/
@[simp, grind =]
theorem binaryDigitDiffPred_zero : binaryDigitDiffPred 0 = 0 := by
  simp [binaryDigitDiffPred_def]

/-- Base evaluation of `PaperLib.Nat.binaryDigitDiffPred` at $1$: $s(1) - s(0) = 1$. -/
theorem binaryDigitDiffPred_one : binaryDigitDiffPred 1 = 1 := by
  simp [binaryDigitDiffPred_def, Nat.popcount_one, Nat.popcount_zero]

/-- Successor identity relating `PaperLib.Nat.binaryDigitDiffPred` and
`PaperLib.Nat.binaryDigitDiffSucc`: `binaryDigitDiffPred (n + 1) = binaryDigitDiffSucc n`. -/
@[simp, grind =]
theorem binaryDigitDiffPred_succ (n : ℕ) :
    binaryDigitDiffPred (n + 1) = binaryDigitDiffSucc n := by
  simp [binaryDigitDiffPred_def, binaryDigitDiffSucc_def]

/-- For $n \ge 1$, the 1-indexed difference `binaryDigitDiffPred n` agrees with
`binaryDigitDiffSucc (n - 1)`. -/
theorem binaryDigitDiffPred_eq_binaryDigitDiffSucc {n : ℕ} (hn : 1 ≤ n) :
    binaryDigitDiffPred n = binaryDigitDiffSucc (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp

/-- Upper bound: $s(n) - s(n - 1) \le 1$ for all $n \in \mathbb{N}$. -/
theorem binaryDigitDiffPred_le_one (n : ℕ) : binaryDigitDiffPred n ≤ 1 := by
  rcases n with _ | m
  · simp
  · rw [binaryDigitDiffPred_succ]
    exact binaryDigitDiffSucc_le_one m

/-- Congruence characterization of `binaryDigitDiffPred n = k` for $k \le 1$ and $n \ge 1$:
$s(n) - s(n - 1) = k \iff n \bmod 2^{2 - k} = 2^{1 - k}$. -/
theorem binaryDigitDiffPred_eq_iff {n : ℕ} {k : ℤ} (hk : k ≤ 1) (hn : 1 ≤ n) :
    binaryDigitDiffPred n = k ↔ n % 2 ^ (2 - k).toNat = 2 ^ (1 - k).toNat := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [binaryDigitDiffPred_succ]
  exact binaryDigitDiffSucc_eq_iff hk

/-- First positive hitting time of $k \le 1$ for `PaperLib.Nat.binaryDigitDiffPred`:
$\inf \{n \in \mathbb{N} \mid 1 \le n \land s(n) - s(n - 1) = k\} = 2^{1 - k}$. -/
theorem sInf_binaryDigitDiffPred_eq {k : ℤ} (hk : k ≤ 1) :
    sInf {n : ℕ | 1 ≤ n ∧ binaryDigitDiffPred n = k} = 2 ^ (1 - k).toNat := by
  have h1 : ((1 - k).toNat : ℤ) = 1 - k := Int.toNat_of_nonneg (sub_nonneg.mpr hk)
  have h2 : ((2 - k).toNat : ℤ) = 2 - k := Int.toNat_of_nonneg (by omega)
  have h21 : (2 - k).toNat = (1 - k).toNat + 1 := by omega
  have hpow_pos : 1 ≤ 2 ^ (1 - k).toNat := Nat.one_le_two_pow
  have hpow_lt : 2 ^ (1 - k).toNat < 2 ^ (2 - k).toNat := by
    rw [h21, pow_succ']
    omega
  have hmem : 2 ^ (1 - k).toNat ∈ {n : ℕ | 1 ≤ n ∧ binaryDigitDiffPred n = k} := by
    refine ⟨hpow_pos, ?_⟩
    rw [binaryDigitDiffPred_eq_iff hk hpow_pos, Nat.mod_eq_of_lt hpow_lt]
  have hle : sInf {n : ℕ | 1 ≤ n ∧ binaryDigitDiffPred n = k} ≤ 2 ^ (1 - k).toNat :=
    Nat.sInf_le hmem
  obtain ⟨hs1, hsp⟩ := Nat.sInf_mem ⟨2 ^ (1 - k).toNat, hmem⟩
  have hmod := (binaryDigitDiffPred_eq_iff hk hs1).mp hsp
  have hmod_le :=
    Nat.mod_le (sInf {n : ℕ | 1 ≤ n ∧ binaryDigitDiffPred n = k}) (2 ^ (2 - k).toNat)
  rw [hmod] at hmod_le
  exact le_antisymm hle hmod_le

/-- Periodic-copy identity for `PaperLib.Nat.binaryDigitDiffPred`: for $k \le 1$ and
$1 \le i < 2^{1 - k}$, $s(2^{1 - k} + i) - s(2^{1 - k} + i - 1) = s(i) - s(i - 1)$. -/
theorem binaryDigitDiffPred_two_pow_add {k : ℤ} (hk : k ≤ 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i < 2 ^ (1 - k).toNat) :
    binaryDigitDiffPred (2 ^ (1 - k).toNat + i) = binaryDigitDiffPred i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hj : j < 2 ^ (1 - k).toNat - 1 := by omega
  have hadd : 2 ^ (1 - k).toNat + (j + 1) = (2 ^ (1 - k).toNat + j) + 1 := by omega
  rw [hadd, binaryDigitDiffPred_succ, binaryDigitDiffPred_succ]
  exact binaryDigitDiffSucc_two_pow_add hk hj

end PaperLib.Nat
