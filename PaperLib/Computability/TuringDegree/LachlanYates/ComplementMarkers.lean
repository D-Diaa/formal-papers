module

public import PaperLib.Computability.Simple.MaximalSet
public import PaperLib.Computability.TuringDegree.CEDegree
public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.Computability.SingleOracle.Primrec

import Mathlib.Data.Nat.Bitwise
import TauCeti.Computability.Join
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RecursiveIn

/-!
# Complement Markers, Interval Dumping, and Prefix-Dominant $r$-States

This module develops the binary finite-set complement-marker calculus, interval dumping laws,
stage oracle bitmasks `aMask A`, parity-join answer functions `joinAnswers`, and prefix-dominant
`r`-states `rState` underlying Lachlan's relativized Maximal Minimal-Pair Theorem (1966, Theorem 2).

## Main declarations

- `TuringDegree.LachlanYates.allBelow`, `TuringDegree.LachlanYates.maxBelow`,
  `TuringDegree.LachlanYates.firstTrue`: bounded primitive-recursive search and aggregation
  combinators on `ℕ` with primitive recursion certificates.
- `TuringDegree.LachlanYates.nextOut`, `TuringDegree.LachlanYates.marker`,
  `TuringDegree.LachlanYates.dumpRange`: complement-marker enumeration and interval dumping on
  binary bitmasks, with strict monotonicity, exact complement range characterization, and dumping
  shift laws.
- `TuringDegree.LachlanYates.aMask`, `TuringDegree.LachlanYates.aAnswers`,
  `TuringDegree.LachlanYates.joinAnswers`, `TuringDegree.LachlanYates.wMem`,
  `TuringDegree.LachlanYates.rState`: stage oracle bitmasks, parity-join oracle answers, and
  prefix-dominant `r`-states with stage monotonicity, lexicographic prefix transfer, and
  `Primrec`/`ComputableIn` certificates.
-/

@[expose] public section

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single

namespace TuringDegree.LachlanYates

/-! ### Bounded primitive-recursive combinators on naturals -/

/-- Bounded universal boolean test `∀ z < n, p z = true`. -/
def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allBelow n p && p n

/-- Logical characterization of `allBelow`. -/
theorem allBelow_eq_true_iff {n : ℕ} {p : ℕ → Bool} :
    allBelow n p = true ↔ ∀ z < n, p z = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hlt, hn⟩ z hz
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz with h | rfl
      · exact hlt z h
      · exact hn
    · intro h
      exact ⟨fun z hz ↦ h z (Nat.lt_succ_of_lt hz), h n (Nat.lt_succ_self n)⟩

/-- Bounded maximum `max_{z < n} f z` (with `0` for `n = 0`). -/
def maxBelow : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => max (maxBelow n f) (f n)

/-- Every value `f z` with `z < n` is bounded by `maxBelow n f`. -/
theorem le_maxBelow {n z : ℕ} {f : ℕ → ℕ} (hz : z < n) : f z ≤ maxBelow n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only [maxBelow]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hz with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- Upper bound criterion for `maxBelow n f`. -/
theorem maxBelow_le {n B : ℕ} {f : ℕ → ℕ} (h : ∀ z < n, f z ≤ B) : maxBelow n f ≤ B := by
  induction n with
  | zero => simp [maxBelow]
  | succ n ih =>
    dsimp only [maxBelow]
    exact max_le (ih fun z hz ↦ h z (Nat.lt_succ_of_lt hz)) (h n (Nat.lt_succ_self n))

/-- Least `q < n` satisfying `p q = true`, or `n` if none exists. -/
def firstTrue : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, p =>
    let r := firstTrue n p
    if r < n then r else if p n then n else n + 1

/-- `firstTrue n p` never exceeds `n`. -/
theorem firstTrue_le (n : ℕ) (p : ℕ → Bool) : firstTrue n p ≤ n := by
  induction n with
  | zero => simp [firstTrue]
  | succ n ih =>
    dsimp only [firstTrue]
    split_ifs with h1 h2
    · omega
    · omega
    · exact le_rfl

/-- `firstTrue n p = n` holds iff `p q = false` for every `q < n`. -/
theorem firstTrue_eq_self_iff {n : ℕ} {p : ℕ → Bool} :
    firstTrue n p = n ↔ ∀ q < n, p q = false := by
  induction n with
  | zero => simp [firstTrue]
  | succ n ih =>
    dsimp only [firstTrue]
    have hle := firstTrue_le n p
    split_ifs with h1 h2
    · constructor
      · intro heq
        omega
      · intro hall
        have heq : firstTrue n p = n := ih.mpr fun q hq ↦ hall q (Nat.lt_succ_of_lt hq)
        omega
    · constructor
      · intro heq
        omega
      · intro hall
        have hpn := hall n (Nat.lt_succ_self n)
        rw [hpn] at h2
        cases h2
    · have heqn : firstTrue n p = n := by omega
      simp only [true_iff]
      intro q hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
      · exact ih.mp heqn q hlt
      · exact Bool.eq_false_iff.mpr h2

/-- `firstTrue n p < n` holds iff some `q < n` satisfies `p q = true`. -/
theorem firstTrue_lt_iff {n : ℕ} {p : ℕ → Bool} :
    firstTrue n p < n ↔ ∃ q < n, p q = true := by
  have hle := firstTrue_le n p
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hall : ∀ q < n, p q = false := fun q hq ↦ Bool.eq_false_iff.mpr (hno q hq)
    have heq := firstTrue_eq_self_iff.mpr hall
    omega
  · rintro ⟨q, hq, hpq⟩
    by_contra hge
    have heq : firstTrue n p = n := by omega
    have hfalse := firstTrue_eq_self_iff.mp heq q hq
    rw [hpq] at hfalse
    cases hfalse

/-- When `firstTrue n p < n`, `p` holds at `firstTrue n p`. -/
theorem firstTrue_spec {n : ℕ} {p : ℕ → Bool} (h : firstTrue n p < n) :
    p (firstTrue n p) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only [firstTrue] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact ih h1
    · exact h2
    · omega

/-- Minimality of `firstTrue n p`: every `q < firstTrue n p` has `p q = false`. -/
theorem firstTrue_min {n q : ℕ} {p : ℕ → Bool} (hq : q < firstTrue n p) :
    p q = false := by
  induction n with
  | zero =>
    rw [firstTrue] at hq
    omega
  | succ n ih =>
    dsimp only [firstTrue] at hq
    have hle := firstTrue_le n p
    split_ifs at hq with h1 h2
    · exact ih hq
    · have heqn : firstTrue n p = n := by omega
      exact firstTrue_eq_self_iff.mp heqn q (by omega)
    · have heqn : firstTrue n p = n := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
      · exact firstTrue_eq_self_iff.mp heqn q hlt
      · exact Bool.eq_false_iff.mpr h2

/-- If `q < n` and `p q = true`, then `firstTrue n p ≤ q`. -/
theorem firstTrue_le_of_true {n q : ℕ} {p : ℕ → Bool} (_hq : q < n) (hp : p q = true) :
    firstTrue n p ≤ q := by
  by_contra hgt
  have hfalse := firstTrue_min (Nat.lt_of_not_ge hgt)
  rw [hp] at hfalse
  cases hfalse

/-! ### Complement markers and interval dumping on bitmasks -/

/-- Auxiliary bounded scan from `start` for `f` steps to find a zero bit of `bits`. -/
def nextOutAux (bits start : ℕ) : ℕ → ℕ
  | 0 => start
  | f + 1 => if bits.testBit start then nextOutAux bits (start + 1) f else start

/-- Least `z ≥ start` with `bits.testBit z = false`. -/
def nextOut (bits start : ℕ) : ℕ :=
  nextOutAux bits start (bits + 1)

theorem le_nextOutAux (bits start f : ℕ) : start ≤ nextOutAux bits start f := by
  induction f generalizing start with
  | zero => exact le_rfl
  | succ f ih =>
    dsimp only [nextOutAux]
    split_ifs
    · exact (Nat.le_succ start).trans (ih (start + 1))
    · exact le_rfl

theorem testBit_nextOutAux {bits start f : ℕ}
    (hex : ∃ z, start ≤ z ∧ z < start + f ∧ bits.testBit z = false) :
    bits.testBit (nextOutAux bits start f) = false := by
  induction f generalizing start with
  | zero =>
    rcases hex with ⟨z, h1, h2, _⟩
    omega
  | succ f ih =>
    dsimp only [nextOutAux]
    by_cases hb : bits.testBit start = true
    · rw [ite_eq_left hb]
      rcases hex with ⟨z, h1, h2, hz⟩
      have hne : z ≠ start := by
        intro heq
        rw [heq, hb] at hz
        cases hz
      exact ih ⟨z, by omega, by omega, hz⟩
    · rw [ite_eq_right hb]
      exact Bool.eq_false_iff.mpr hb

theorem testBit_of_lt_nextOutAux {bits start f z : ℕ}
    (hlo : start ≤ z) (hhi : z < nextOutAux bits start f) :
    bits.testBit z = true := by
  induction f generalizing start with
  | zero =>
    rw [nextOutAux] at hhi
    omega
  | succ f ih =>
    dsimp only [nextOutAux] at hhi
    by_cases hb : bits.testBit start = true
    · rw [ite_eq_left hb] at hhi
      by_cases heq : z = start
      · rwa [heq]
      · exact ih (by omega) hhi
    · rw [ite_eq_right hb] at hhi
      omega

/-- `nextOut bits start` is at least `start`. -/
theorem le_nextOut (bits start : ℕ) : start ≤ nextOut bits start :=
  le_nextOutAux bits start (bits + 1)

/-- `nextOut bits start` always lands outside the finite set coded by `bits`. -/
theorem testBit_nextOut (bits start : ℕ) : bits.testBit (nextOut bits start) = false := by
  apply testBit_nextOutAux
  refine ⟨start + bits, Nat.le_add_right _ _, by omega, ?_⟩
  apply Nat.testBit_eq_false_of_lt
  exact lt_of_lt_of_le bits.lt_two_pow_self
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left bits start))

/-- Every integer in `[start, nextOut bits start)` has bit `true` in `bits`. -/
theorem testBit_of_lt_nextOut {bits start z : ℕ}
    (hlo : start ≤ z) (hhi : z < nextOut bits start) :
    bits.testBit z = true :=
  testBit_of_lt_nextOutAux hlo hhi

/-- Exact order characterization of `nextOut bits start`. -/
theorem nextOut_eq_iff {bits start m : ℕ} :
    nextOut bits start = m ↔
      start ≤ m ∧ bits.testBit m = false ∧ ∀ z, start ≤ z → z < m → bits.testBit z = true := by
  constructor
  · rintro rfl
    exact ⟨le_nextOut bits start, testBit_nextOut bits start, fun _ ↦ testBit_of_lt_nextOut⟩
  · rintro ⟨hlo, hbit, hall⟩
    rcases lt_trichotomy (nextOut bits start) m with hlt | rfl | hgt
    · have ht := hall (nextOut bits start) (le_nextOut bits start) hlt
      rw [testBit_nextOut] at ht
      cases ht
    · rfl
    · have ht := testBit_of_lt_nextOut hlo hgt
      rw [hbit] at ht
      cases ht

/-- `k`-th complement marker `m_k` of the finite set coded by `bits`. -/
def marker (bits : ℕ) : ℕ → ℕ
  | 0 => nextOut bits 0
  | k + 1 => nextOut bits (marker bits k + 1)

/-- Every complement marker lies outside the set coded by `bits`. -/
theorem testBit_marker (bits k : ℕ) : bits.testBit (marker bits k) = false := by
  cases k with
  | zero => exact testBit_nextOut bits 0
  | succ k => exact testBit_nextOut bits (marker bits k + 1)

/-- `k ↦ marker bits k` is strictly increasing. -/
theorem strictMono_marker (bits : ℕ) : StrictMono (marker bits) :=
  strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_nextOut bits (marker bits k + 1))

/-- `k ≤ marker bits k` for every `k`. -/
theorem le_marker (bits k : ℕ) : k ≤ marker bits k :=
  (strictMono_marker bits).id_le k

private theorem exists_marker_eq_of_lt {bits z : ℕ} (hz : bits.testBit z = false) :
    ∀ k, z < marker bits k → ∃ i < k, marker bits i = z := by
  intro k hlt
  induction k with
  | zero =>
    have ht := testBit_of_lt_nextOut (Nat.zero_le z) hlt
    rw [hz] at ht
    cases ht
  | succ k ih =>
    rcases lt_trichotomy z (marker bits k) with h1 | rfl | h2
    · obtain ⟨i, hi, rfl⟩ := ih h1
      exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · have ht := testBit_of_lt_nextOut (Nat.succ_le_of_lt h2) hlt
      rw [hz] at ht
      cases ht

/-- `Set.range (marker bits)` is exact complement `{z | bits.testBit z = false}`. -/
theorem exists_marker_eq_iff {bits z : ℕ} :
    (∃ k, marker bits k = z) ↔ bits.testBit z = false := by
  constructor
  · rintro ⟨k, rfl⟩
    exact testBit_marker bits k
  · intro hz
    have hlt : z < marker bits (z + 1) := lt_of_lt_of_le (Nat.lt_succ_self z) (le_marker bits _)
    obtain ⟨i, _, hi⟩ := exists_marker_eq_of_lt hz (z + 1) hlt
    exact ⟨i, hi⟩

/-- Two bitmasks agreeing up to `marker bits₁ K` have identical markers `0..K`. -/
theorem marker_eq_of_testBit_eq_le {bits₁ bits₂ K : ℕ}
    (h : ∀ z ≤ marker bits₁ K, bits₁.testBit z = bits₂.testBit z) :
    ∀ i ≤ K, marker bits₂ i = marker bits₁ i := by
  intro i hi
  induction i with
  | zero =>
    have hm0 : marker bits₁ 0 ≤ marker bits₁ K := (strictMono_marker bits₁).monotone hi
    rw [marker, marker]
    apply nextOut_eq_iff.mpr
    refine ⟨Nat.zero_le _, ?_, fun z h0 hz ↦ ?_⟩
    · rw [← marker, ← h _ hm0]
      exact testBit_marker bits₁ 0
    · rw [← h z (hz.le.trans hm0)]
      exact testBit_of_lt_nextOut h0 hz
  | succ i ih =>
    have hi' : i ≤ K := Nat.le_of_succ_le hi
    have hms : marker bits₁ (i + 1) ≤ marker bits₁ K := (strictMono_marker bits₁).monotone hi
    rw [marker, ih hi']
    apply nextOut_eq_iff.mpr
    refine ⟨le_nextOut bits₁ (marker bits₁ i + 1), ?_, fun z hlo hz ↦ ?_⟩
    · rw [← h _ hms]
      exact testBit_marker bits₁ (i + 1)
    · rw [← h z (hz.le.trans hms)]
      exact testBit_of_lt_nextOut hlo hz

/-- Set `n` consecutive bits starting at `lo` in `bits`. -/
def dumpCount (bits lo : ℕ) : ℕ → ℕ
  | 0 => bits
  | n + 1 => dumpCount bits lo n ||| 2 ^ (lo + n)

/-- Set all bits in `[lo, hi)` to `true` in `bits`. -/
def dumpRange (bits lo hi : ℕ) : ℕ :=
  dumpCount bits lo (hi - lo)

theorem testBit_dumpCount (bits lo n z : ℕ) :
    (dumpCount bits lo n).testBit z = (bits.testBit z || decide (lo ≤ z ∧ z < lo + n)) := by
  induction n with
  | zero => simp [dumpCount]
  | succ n ih =>
    rw [dumpCount, Nat.testBit_lor, ih, Nat.testBit_two_pow]
    by_cases h1 : z = lo + n
    · subst h1
      simp
    · have h2 : decide (lo + n = z) = false := decide_eq_false (Ne.symm h1)
      rw [h2, Bool.or_false]
      congr 1
      apply decide_eq_decide.mpr
      omega

/-- Bitwise characterization of `dumpRange bits lo hi`. -/
theorem testBit_dumpRange (bits lo hi z : ℕ) :
    (dumpRange bits lo hi).testBit z = (bits.testBit z || decide (lo ≤ z ∧ z < hi)) := by
  rw [dumpRange, testBit_dumpCount]
  congr 1
  apply decide_eq_decide.mpr
  omega

/-- Dumping `[marker bits k, marker bits j)` (`k < j`) preserves all markers `< k`. -/
theorem marker_dumpRange_of_lt {bits k j i : ℕ} (_hkj : k < j) (hik : i < k) :
    marker (dumpRange bits (marker bits k) (marker bits j)) i = marker bits i := by
  rcases k with _ | k'
  · omega
  · have hle : i ≤ k' := Nat.lt_succ_iff.mp hik
    refine marker_eq_of_testBit_eq_le (K := k') (fun z hz ↦ ?_) i hle
    have hlt : z < marker bits (k' + 1) :=
      lt_of_le_of_lt hz (strictMono_marker bits (Nat.lt_succ_self k'))
    rw [testBit_dumpRange]
    have hfalse : decide (marker bits (k' + 1) ≤ z ∧ z < marker bits j) = false :=
      decide_eq_false (by omega)
    rw [hfalse, Bool.or_false]

/-- Dumping `[marker bits k, marker bits j)` (`k < j`) shifts markers `k + d` to `j + d`. -/
theorem marker_dumpRange_add {bits k j : ℕ} (hkj : k < j) (d : ℕ) :
    marker (dumpRange bits (marker bits k) (marker bits j)) (k + d) = marker bits (j + d) := by
  let bits' := dumpRange bits (marker bits k) (marker bits j)
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have hmk_lt_mj : marker bits k < marker bits j := strictMono_marker bits hkj
    have hbit_mj : bits'.testBit (marker bits j) = false := by
      rw [testBit_dumpRange, testBit_marker, Bool.false_or]
      exact decide_eq_false (by omega)
    cases k with
    | zero =>
      rw [marker]
      apply nextOut_eq_iff.mpr
      refine ⟨Nat.zero_le _, hbit_mj, fun z _ hz ↦ ?_⟩
      rw [testBit_dumpRange]
      by_cases hlt : z < marker bits 0
      · rw [testBit_of_lt_nextOut (Nat.zero_le z) hlt, Bool.true_or]
      · have hdec : decide (marker bits 0 ≤ z ∧ z < marker bits j) = true :=
          decide_eq_true ⟨Nat.not_lt.mp hlt, hz⟩
        rw [hdec, Bool.or_true]
    | succ k' =>
      have hprev : marker bits' k' = marker bits k' :=
        marker_dumpRange_of_lt hkj (Nat.lt_succ_self k')
      rw [marker, hprev]
      apply nextOut_eq_iff.mpr
      have hlo_mj : marker bits k' + 1 ≤ marker bits j :=
        (le_nextOut bits (marker bits k' + 1)).trans hmk_lt_mj.le
      refine ⟨hlo_mj, hbit_mj, fun z hlo hz ↦ ?_⟩
      rw [testBit_dumpRange]
      by_cases hlt : z < marker bits (k' + 1)
      · rw [testBit_of_lt_nextOut hlo hlt, Bool.true_or]
      · have hdec : decide (marker bits (k' + 1) ≤ z ∧ z < marker bits j) = true :=
          decide_eq_true ⟨Nat.not_lt.mp hlt, hz⟩
        rw [hdec, Bool.or_true]
  | succ d ih =>
    rw [← Nat.add_assoc, marker, ih, ← Nat.add_assoc, marker]
    apply nextOut_eq_iff.mpr
    have hm_ge : marker bits j < nextOut bits (marker bits (j + d) + 1) := by
      rw [← marker]
      exact strictMono_marker bits (by omega)
    refine ⟨le_nextOut bits (marker bits (j + d) + 1), ?_, fun z hlo hz ↦ ?_⟩
    · rw [testBit_dumpRange, testBit_nextOut, Bool.false_or]
      exact decide_eq_false (by omega)
    · rw [testBit_dumpRange]
      have hlo_j : marker bits j < z :=
        lt_of_le_of_lt ((strictMono_marker bits).monotone (Nat.le_add_right j d))
          (Nat.lt_of_succ_le hlo)
      have hdec : decide (marker bits k ≤ z ∧ z < marker bits j) = false :=
        decide_eq_false (by omega)
      rw [hdec, Bool.or_false]
      exact testBit_of_lt_nextOut hlo hz

/-! ### Stage oracle bitmasks, parity-join answers, and prefix-dominant `r`-states -/

/-- Binary bitmask encoding `A ∩ [0, s)` at stage `s`. -/
noncomputable def aMask (A : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => if A.indicator 1 s = 1 then aMask A s ||| 2 ^ s else aMask A s

theorem aMask_lt_two_pow (A : Set ℕ) (s : ℕ) : aMask A s < 2 ^ s := by
  induction s with
  | zero => simp [aMask]
  | succ s ih =>
    dsimp only [aMask]
    have hpow : 2 ^ s < 2 ^ (s + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self s)
    split_ifs
    · exact Nat.or_lt_two_pow (ih.trans hpow) hpow
    · exact ih.trans hpow

/-- Bit `z` of `aMask A s` equals `decide (z < s) && decide (A.indicator 1 z = 1)`. -/
theorem testBit_aMask (A : Set ℕ) (s z : ℕ) :
    (aMask A s).testBit z = (decide (z < s) && decide (A.indicator 1 z = 1)) := by
  induction s with
  | zero => simp [aMask]
  | succ s ih =>
    dsimp only [aMask]
    by_cases hzs : z = s
    · subst hzs
      have hfalse : (aMask A z).testBit z = false :=
        Nat.testBit_eq_false_of_lt (aMask_lt_two_pow A z)
      split_ifs with h1
      · simp [hfalse, h1]
      · simp [hfalse, h1]
    · have hpow_false : (2 ^ s).testBit z = false := by
        rw [Nat.testBit_two_pow]
        exact decide_eq_false (Ne.symm hzs)
      have hlt_iff : decide (z < s) = decide (z < s + 1) :=
        decide_eq_decide.mpr (by omega)
      split_ifs
      · rw [Nat.testBit_lor, hpow_false, Bool.or_false, ih, hlt_iff]
      · rw [ih, hlt_iff]

/-- Below `s`, `aMask A s` reproduces `A.indicator 1`. -/
theorem indicator_eq_of_lt_aMask {A : Set ℕ} {s z : ℕ} (hz : z < s) :
    (if (aMask A s).testBit z then 1 else 0) = A.indicator 1 z := by
  rw [testBit_aMask, decide_eq_true hz, Bool.true_and]
  by_cases hmem : z ∈ A
  · simp [hmem]
  · simp [hmem]

/-- Oracle answer function reading bit `z` from `aBits`. -/
def aAnswers (aBits z : ℕ) : Option ℕ :=
  some (if aBits.testBit z then 1 else 0)

/-- At fuel `s`, bounded evaluation against `aAnswers (aMask A s)` coincides with
`Code.setAnswers A`. -/
theorem evaln_aAnswers_aMask_eq (A : Set ℕ) (s : ℕ) (c : Code) (x : ℕ) :
    Code.evaln (aAnswers (aMask A s)) s c x = Code.evaln (Code.setAnswers A) s c x := by
  apply Option.ext
  intro d
  constructor
  · intro hd
    refine Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_
    have hlt : z < s := (Set.mem_Iio.mp hz).trans_le (Code.evaln_use_le hd)
    simp [aAnswers, Code.setAnswers_apply, indicator_eq_of_lt_aMask hlt]
  · intro hd
    refine Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_
    have hlt : z < s := (Set.mem_Iio.mp hz).trans_le (Code.evaln_use_le hd)
    simp [aAnswers, Code.setAnswers_apply, indicator_eq_of_lt_aMask hlt]

/-- Oracle answers for the parity join `S ⊕ A` from bitmasks `bits` and `aBits`. -/
def joinAnswers (bits aBits z : ℕ) : Option ℕ :=
  some (if z % 2 = 0 then (if bits.testBit (z / 2) then 1 else 0)
    else (if aBits.testBit (z / 2) then 1 else 0))

/-- Definitional unfolding of `joinAnswers`. -/
@[simp] theorem joinAnswers_apply (bits aBits z : ℕ) :
    joinAnswers bits aBits z =
      some (if z % 2 = 0 then (if bits.testBit (z / 2) then 1 else 0)
        else (if aBits.testBit (z / 2) then 1 else 0)) := rfl

/-- Agreement of `joinAnswers` along `Set.Iio u` when `u ≤ s₁ ≤ s₂` and `bits₁, bits₂` agree
below `u`. -/
theorem eqOn_joinAnswers_aMask {A : Set ℕ} {bits₁ bits₂ s₁ s₂ u : ℕ}
    (hu : u ≤ s₁) (hs : s₁ ≤ s₂)
    (hbits : ∀ q < u, bits₁.testBit q = bits₂.testBit q) :
    Set.EqOn (joinAnswers bits₁ (aMask A s₁)) (joinAnswers bits₂ (aMask A s₂)) (Set.Iio u) := by
  intro z hz
  have hzu : z < u := Set.mem_Iio.mp hz
  have hdiv_u : z / 2 < u := lt_of_le_of_lt (Nat.div_le_self z 2) hzu
  have hdiv_s1 : z / 2 < s₁ := hdiv_u.trans_le hu
  have hdiv_s2 : z / 2 < s₂ := hdiv_s1.trans_le hs
  dsimp only [joinAnswers]
  congr 1
  by_cases heven : z % 2 = 0
  · rw [ite_eq_left heven, ite_eq_left heven, hbits (z / 2) hdiv_u]
  · rw [ite_eq_right heven, ite_eq_right heven, indicator_eq_of_lt_aMask hdiv_s1,
      indicator_eq_of_lt_aMask hdiv_s2]

/-- Soundness of a `joinAnswers` computation when `bits` agrees with `S` below `d.use ≤ s`. -/
theorem evaln_joinAnswers_sound {A S : Set ℕ} {bits s x : ℕ} {c : Code} {d : Code.Halt}
    (hd : Code.evaln (joinAnswers bits (aMask A s)) s c x = some d)
    (hS : ∀ q < d.use, (bits.testBit q = true ↔ q ∈ S)) :
    d.output ∈ Code.eval (S.join A).oracle c x := by
  refine Code.evaln_sound hd fun z hz y hy ↦ ?_
  have huse : d.use ≤ s := Code.evaln_use_le hd
  have hdiv_u : z / 2 < d.use := lt_of_le_of_lt (Nat.div_le_self z 2) hz
  have hdiv_s : z / 2 < s := hdiv_u.trans_le huse
  rw [joinAnswers, Option.some.injEq] at hy
  rw [Set.oracle_apply, Part.mem_some_iff, ← hy]
  rcases Nat.mod_two_eq_zero_or_one z with hm0 | hm1
  · rw [ite_eq_left hm0]
    by_cases hmem : z / 2 ∈ S
    · have htb : bits.testBit (z / 2) = true := (hS (z / 2) hdiv_u).mpr hmem
      have hj : z ∈ S.join A := Set.mem_join.mpr (Or.inl ⟨hm0, hmem⟩)
      simp [htb, hj]
    · have hnottb : ¬ bits.testBit (z / 2) = true := mt (hS (z / 2) hdiv_u).mp hmem
      have hj : z ∉ S.join A := by
        rw [Set.mem_join]
        rintro (⟨_, hin⟩ | ⟨hm1, _⟩)
        · exact hmem hin
        · omega
      simp [hnottb, hj]
  · have hne0 : z % 2 ≠ 0 := by omega
    rw [ite_eq_right hne0, indicator_eq_of_lt_aMask hdiv_s]
    by_cases hmem : z / 2 ∈ A
    · have hj : z ∈ S.join A := Set.mem_join.mpr (Or.inr ⟨hm1, hmem⟩)
      simp [hmem, hj]
    · have hj : z ∉ S.join A := by
        rw [Set.mem_join]
        rintro (⟨hm0, _⟩ | ⟨_, hin⟩)
        · omega
        · exact hmem hin
      simp [hmem, hj]

/-- Stage `s` membership test in `W_i^A` using `aAnswers aBits`. -/
def wMem (aBits s i x : ℕ) : Bool :=
  (Code.evaln (aAnswers aBits) s (ofNat Code i) x).isSome

theorem wMem_aMask_mono {A : Set ℕ} {s₁ s₂ i x : ℕ} (hs : s₁ ≤ s₂)
    (h : wMem (aMask A s₁) s₁ i x = true) :
    wMem (aMask A s₂) s₂ i x = true := by
  rw [wMem, evaln_aAnswers_aMask_eq] at h ⊢
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨d, Code.evaln_mono hs hd⟩

/-- `x` eventually enters `wMem (aMask A s) s i x` iff `Code.eval A.oracle (ofNat Code i) x`
converges. -/
theorem exists_wMem_aMask_iff {A : Set ℕ} {i x : ℕ} :
    (∃ s, wMem (aMask A s) s i x = true) ↔
      (Code.eval A.oracle (ofNat Code i) x).Dom := by
  rw [Part.dom_iff_mem]
  have hcor := fun y ↦ Code.mem_eval_iff_exists_evaln (O := A.oracle)
    (σ := Code.setAnswers A) (n := x) (c := ofNat Code i) (y := y)
    (fun z y' ↦ by simp [Code.setAnswers_apply, Set.oracle_apply, eq_comm])
  constructor
  · rintro ⟨s, hs⟩
    rw [wMem, evaln_aAnswers_aMask_eq] at hs
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨d.output, (hcor d.output).mpr ⟨s, d, hd, rfl⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨s, d, hd, _⟩ := (hcor y).mp hy
    refine ⟨s, ?_⟩
    rw [wMem, evaln_aAnswers_aMask_eq]
    exact Option.isSome_iff_exists.mpr ⟨d, hd⟩

/-- Prefix-dominant `r`-state weighting `wMem` at `0, …, r - 1` in decreasing powers of `2`. -/
def rState (aBits : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r + 1, s, x => 2 * rState aBits r s x + (if wMem aBits s r x then 1 else 0)

/-- `rState aBits r s x` is strictly bounded by `2 ^ r`. -/
theorem rState_lt_two_pow (aBits r s x : ℕ) : rState aBits r s x < 2 ^ r := by
  induction r with
  | zero => simp [rState]
  | succ r ih =>
    dsimp only [rState]
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    split_ifs
    · omega
    · omega

/-- Along `aMask A`, `s ↦ rState (aMask A s) r s x` is monotone in `s`. -/
theorem rState_aMask_mono {A : Set ℕ} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (r x : ℕ) :
    rState (aMask A s₁) r s₁ x ≤ rState (aMask A s₂) r s₂ x := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    dsimp only [rState]
    by_cases h1 : wMem (aMask A s₁) s₁ r x = true
    · have h2 : wMem (aMask A s₂) s₂ r x = true := wMem_aMask_mono hs h1
      rw [ite_eq_left h1, ite_eq_left h2]
      omega
    · rw [ite_eq_right h1]
      split_ifs
      · omega
      · omega

/-- Upward prefix dominance: if `r₁ ≤ r₂`, a strict `r₁`-state increase forces a strict
`r₂`-state increase. -/
theorem rState_lt_of_le {aBits r₁ r₂ s x y : ℕ} (hr : r₁ ≤ r₂)
    (hlt : rState aBits r₁ s x < rState aBits r₁ s y) :
    rState aBits r₂ s x < rState aBits r₂ s y := by
  induction r₂, hr using Nat.le_induction with
  | base => exact hlt
  | succ r _ ih =>
    dsimp only [rState]
    split_ifs
    · omega
    · omega
    · omega
    · omega

/-- Downward prefix compatibility: if `r₁ ≤ r₂`, a strict `r₂`-state increase preserves weak
`r₁`-state inequality. -/
theorem rState_le_of_lt_of_le {aBits r₁ r₂ s x y : ℕ} (hr : r₁ ≤ r₂)
    (hlt : rState aBits r₂ s x < rState aBits r₂ s y) :
    rState aBits r₁ s x ≤ rState aBits r₁ s y := by
  by_contra hgt
  have hlt' : rState aBits r₂ s y < rState aBits r₂ s x :=
    rState_lt_of_le hr (Nat.lt_of_not_ge hgt)
  omega

/-- Parity of `rState aBits (e + 1) s x` recovers `wMem aBits s e x`. -/
theorem rState_succ_mod_two (aBits e s x : ℕ) :
    rState aBits (e + 1) s x % 2 = if wMem aBits s e x then 1 else 0 := by
  dsimp only [rState]
  split_ifs
  · omega
  · omega

/-! ### Primitive recursiveness of marker and `r`-state operations -/

section Effectivity

open Primrec

/-- `allBelow` is primitive recursive uniformly in a parameter. -/
theorem primrec_allBelow {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) :
    Primrec fun a ↦ allBelow (n a) (p a) := by
  have hstep : Primrec₂ fun (a : α) (q : ℕ × Bool) ↦ q.2 && p a q.1 :=
    (dom_bool₂ (· && ·)).comp (snd.comp snd) (hp.comp fst (fst.comp snd)) |>.to₂
  exact (nat_rec' hn (const true) hstep).of_eq fun a ↦ by
    induction n a with
    | zero => rfl
    | succ k ih => simp [allBelow, ih]

/-- `maxBelow` is primitive recursive uniformly in a parameter. -/
theorem primrec_maxBelow {α : Type*} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ}
    (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a ↦ maxBelow (n a) (f a) := by
  have hstep : Primrec₂ fun (a : α) (q : ℕ × ℕ) ↦ max q.2 (f a q.1) :=
    (nat_max.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂
  exact (nat_rec' hn (const 0) hstep).of_eq fun a ↦ by
    induction n a with
    | zero => rfl
    | succ k ih => simp [maxBelow, ih]

/-- `firstTrue` is primitive recursive uniformly in a parameter. -/
theorem primrec_firstTrue {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) :
    Primrec fun a ↦ firstTrue (n a) (p a) := by
  have hstep : Primrec₂ fun (a : α) (q : ℕ × ℕ) ↦
      if q.2 < q.1 then q.2 else if p a q.1 then q.1 else q.1 + 1 := by
    have hr : Primrec fun x : α × (ℕ × ℕ) ↦ x.2.2 := snd.comp snd
    have hk : Primrec fun x : α × (ℕ × ℕ) ↦ x.2.1 := fst.comp snd
    have hlt := Primrec.nat_lt.comp hr hk
    have hpk := Primrec.eq.comp (hp.comp fst hk) (const true)
    exact (Primrec.ite hlt hr (Primrec.ite hpk hk (succ.comp hk))).to₂
  exact (nat_rec' hn (const 0) hstep).of_eq fun a ↦ by
    induction n a with
    | zero => rfl
    | succ k ih => simp [firstTrue, ih]

private theorem nextOutAux_eq_foldr (bits start f : ℕ) :
    nextOutAux bits start f =
      (List.range f).foldr
        (fun d acc ↦ if bits.testBit (start + d) then acc else start + d)
        (start + f) := by
  induction f generalizing start with
  | zero => simp [nextOutAux]
  | succ f ih =>
    rw [List.range_succ_eq_map, List.foldr_cons]
    have hz0 : start + 0 = start := Nat.add_zero start
    rw [hz0]
    dsimp only [nextOutAux]
    by_cases hb : bits.testBit start = true
    · rw [ite_eq_left hb, ite_eq_left hb, ih (start + 1)]
      have hbase : start + 1 + f = start + (f + 1) := by omega
      rw [hbase, List.foldr_map]
      have hfn : (fun (x : ℕ) (acc : ℕ) ↦
          if bits.testBit (start + 1 + x) then acc else start + 1 + x) =
          (fun (x : ℕ) (acc : ℕ) ↦
          if bits.testBit (start + x.succ) then acc else start + x.succ) := by
        funext x acc
        have heq : start + 1 + x = start + x.succ := by omega
        rw [heq]
      rw [hfn]
    · rw [ite_eq_right hb, ite_eq_right hb]

/-- `nextOut` is jointly primitive recursive. -/
theorem primrec₂_nextOut : Primrec₂ nextOut := by
  have hstep : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) ↦
      if p.1.testBit (p.2 + q.1) then q.2 else p.2 + q.1 := by
    let Q := (ℕ × ℕ) × (ℕ × ℕ)
    have hp1 : Primrec fun x : Q ↦ x.1.1 := fst.comp fst
    have hp2 : Primrec fun x : Q ↦ x.1.2 := snd.comp fst
    have hq1 : Primrec fun x : Q ↦ x.2.1 := fst.comp snd
    have hq2 : Primrec fun x : Q ↦ x.2.2 := snd.comp snd
    have hsd := nat_add.comp hp2 hq1
    have hcond := Primrec.eq.comp (nat_testBit.comp hp1 hsd) (const true)
    exact (Primrec.ite hcond hq2 hsd).to₂
  have hfold : Primrec fun p : ℕ × ℕ ↦
      (List.range (p.1 + 1)).foldr
        (fun d acc ↦ if p.1.testBit (p.2 + d) then acc else p.2 + d)
        (p.2 + (p.1 + 1)) :=
    list_foldr (list_range.comp (succ.comp fst)) (nat_add.comp snd (succ.comp fst)) hstep
  exact hfold.to₂.of_eq fun bits start ↦ (nextOutAux_eq_foldr bits start (bits + 1)).symm

/-- `marker` is jointly primitive recursive. -/
theorem primrec₂_marker : Primrec₂ marker := by
  have hstep : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) ↦ nextOut p.1 (q.2 + 1) :=
    (primrec₂_nextOut.comp (fst.comp fst) (succ.comp (snd.comp snd))).to₂
  exact (nat_rec' snd (primrec₂_nextOut.comp fst (const 0)) hstep).to₂.of_eq fun bits k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => simp [marker, ih]

/-- `dumpRange` is primitive recursive. -/
theorem primrec_dumpRange :
    Primrec fun p : ℕ × ℕ × ℕ ↦ dumpRange p.1 p.2.1 p.2.2 := by
  have hcnt : Primrec fun p : ℕ × ℕ × ℕ ↦ dumpCount p.1 p.2.1 p.2.2 := by
    have hstep : Primrec₂ fun (p : ℕ × ℕ × ℕ) (q : ℕ × ℕ) ↦
        q.2 ||| 2 ^ (p.2.1 + q.1) :=
      (nat_lor.comp (snd.comp snd)
        (nat_pow.comp (const 2) (nat_add.comp (fst.comp (snd.comp fst)) (fst.comp snd)))).to₂
    exact (nat_rec' (snd.comp snd) fst hstep).of_eq fun p ↦ by
      induction p.2.2 with
      | zero => rfl
      | succ n ih => simp [dumpCount, ih]
  exact (hcnt.comp (fst.pair ((fst.comp snd).pair
    (nat_sub.comp (snd.comp snd) (fst.comp snd))))).of_eq fun _ ↦ rfl

/-- `aAnswers` is jointly primitive recursive. -/
theorem primrec₂_aAnswers : Primrec₂ aAnswers :=
  (option_some.comp (Primrec.ite
    (Primrec.eq.comp nat_testBit (const true)) (const 1) (const 0))).to₂

/-- `joinAnswers` is jointly primitive recursive in `(bits, aBits)` and address `z`. -/
theorem primrec_joinAnswers :
    Primrec₂ fun (p : ℕ × ℕ) (z : ℕ) ↦ joinAnswers p.1 p.2 z := by
  let Q := (ℕ × ℕ) × ℕ
  have hm : Primrec fun x : Q ↦ x.1.1 := fst.comp fst
  have ha : Primrec fun x : Q ↦ x.1.2 := snd.comp fst
  have hz : Primrec fun x : Q ↦ x.2 := snd
  have heven := Primrec.eq.comp (nat_mod.comp hz (const 2)) (const 0)
  have hdiv := nat_div.comp hz (const 2)
  have hb1 := Primrec.ite
    (Primrec.eq.comp (nat_testBit.comp hm hdiv) (const true)) (const 1) (const 0)
  have hb2 := Primrec.ite
    (Primrec.eq.comp (nat_testBit.comp ha hdiv) (const true)) (const 1) (const 0)
  exact (option_some.comp (Primrec.ite heven hb1 hb2)).to₂.of_eq fun _ _ ↦ rfl

/-- `wMem` is primitive recursive. -/
theorem primrec_wMem :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ wMem p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hev := (Code.primrec_evaln primrec₂_aAnswers).comp
    (fst.pair ((fst.comp snd).pair
      (((Primrec.ofNat Code).comp (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp snd)))))
  exact (option_casesOn hev (const false) (const true).to₂).of_eq fun p ↦ by
    dsimp only [wMem]
    cases Code.evaln (aAnswers p.1) p.2.1 (ofNat Code p.2.2.1) p.2.2.2
    · rfl
    · rfl

/-- `rState` is primitive recursive. -/
theorem primrec_rState :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ rState p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hstep : Primrec₂ fun (p : ℕ × ℕ × ℕ × ℕ) (q : ℕ × ℕ) ↦
      2 * q.2 + (if wMem p.1 p.2.2.1 q.1 p.2.2.2 then 1 else 0) := by
    let Q := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)
    have ha : Primrec fun x : Q ↦ x.1.1 := fst.comp fst
    have hs : Primrec fun x : Q ↦ x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
    have hx : Primrec fun x : Q ↦ x.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
    have hq1 : Primrec fun x : Q ↦ x.2.1 := fst.comp snd
    have hq2 : Primrec fun x : Q ↦ x.2.2 := snd.comp snd
    have hw := primrec_wMem.comp (ha.pair (hs.pair (hq1.pair hx)))
    have hbit := Primrec.ite (Primrec.eq.comp hw (const true)) (const 1) (const 0)
    exact (nat_add.comp (nat_mul.comp (const 2) hq2) hbit).to₂
  exact (nat_rec' (fst.comp snd) (const 0) hstep).of_eq fun p ↦ by
    induction p.2.1 with
    | zero => rfl
    | succ r ih => simp [rState, ih]

/-- `aMask A` is computable in `{A.oracle}`. -/
theorem computableIn_aMask (A : Set ℕ) : ComputableIn {A.oracle} (aMask A) := by
  have hind : ComputableIn {A.oracle} (A.indicator (1 : ℕ → ℕ)) := A.computableIn_indicator
  have hstep : ComputableIn₂ {A.oracle} fun (_ : ℕ) (q : ℕ × ℕ) ↦
      if A.indicator 1 q.1 = 1 then q.2 ||| 2 ^ q.1 else q.2 := by
    have hq1 : ComputableIn {A.oracle} (fun x : ℕ × (ℕ × ℕ) ↦ x.2.1) :=
      ComputableIn.fst.comp ComputableIn.snd
    have hq2 : ComputableIn {A.oracle} (fun x : ℕ × (ℕ × ℕ) ↦ x.2.2) :=
      ComputableIn.snd.comp ComputableIn.snd
    have hi := hind.comp hq1
    have hlor : ComputableIn {A.oracle} (fun x : ℕ × (ℕ × ℕ) ↦ x.2.2 ||| 2 ^ x.2.1) :=
      (nat_lor.comp (snd.comp snd) (nat_pow.comp (const 2) (fst.comp snd))).computableIn
    have hsel : Primrec fun p : ℕ × ℕ × ℕ ↦ if p.1 = 1 then p.2.1 else p.2.2 :=
      Primrec.ite (Primrec.eq.comp fst (const 1)) (fst.comp snd) (snd.comp snd)
    exact RecursiveIn.of_eq (hsel.computableIn.comp (hi.pair (hlor.pair hq2))) fun _ ↦ rfl
  refine RecursiveIn.of_eq
    (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const 0) hstep) fun s ↦ ?_
  congr 1
  dsimp only [id_eq]
  induction s with
  | zero => rfl
  | succ s ih => rw [aMask, ← ih]

end Effectivity

end TuringDegree.LachlanYates
