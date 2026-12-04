module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Keith Sequences, Sliding-Window Identities, and Keith Numbers

This module develops the foundational theory of base-$B$ Keith sequences and Keith numbers
(repfigit numbers) built on Mathlib's `Nat.digits`, `Nat.ofDigits`, and `Finset` big operators:

- **Most-significant-first base-$B$ digits (`PaperLib.Nat.keithDigits`)**: reversal of
  `Nat.digits B N` with length, non-emptiness, nonzero leading digit, digit-bound, and positional
  reconstruction identities.
- **Seeded order-$d$ Keith recurrences (`PaperLib.Nat.seedKeithSeq`)**: $1$-indexed sliding-window
  recurrences seeded by an arbitrary finite digit list `seed : List ℕ`, with positivity laws
  under positive head or all-positive seed entries, prefix locality, the sliding-window difference
  identity $K_{n+1}(\mathbf{s}) + K_{n-d}(\mathbf{s}) = 2 K_n(\mathbf{s})$ in $\mathbb{N}$ and
  $\mathbb{Z}$, and closed boundary formulas for $K_{d+j}(\mathbf{s})$, $K_{2d}(\mathbf{s})$,
  and $K_{2d+2}(\mathbf{s})$ in terms of the reversed digit tuple and digit sum.
- **Base-$B$ Keith sequences (`PaperLib.Nat.keithSeq`)**: specialization to
  `PaperLib.Nat.keithDigits B N` with positivity, sliding-window, and boundary evaluation
  identities.
- **Keith numbers and first returns (`PaperLib.Nat.IsKeithNumber`, `PaperLib.Nat.keithReturn`)**:
  multi-digit base-$B$ Keith numbers ($B > 1$, $\lvert \mathrm{digits}_B(N) \rvert \ge 2$),
  single-digit exclusion ($N < B \implies \neg \mathrm{IsKeithNumber}\ B\ N$), minimal return
  characterization, and verified decimal witnesses (`14`, `19`, `197`, and non-witness `10`).

## Main declarations

- `PaperLib.Nat.keithDigits`, `PaperLib.Nat.keithDigits_def`, `PaperLib.Nat.keithDigits_zero`,
  `PaperLib.Nat.length_keithDigits`, `PaperLib.Nat.keithDigits_ne_nil`,
  `PaperLib.Nat.keithDigits_head_ne_zero`, `PaperLib.Nat.lt_base_of_mem_keithDigits`,
  `PaperLib.Nat.ofDigits_reverse_keithDigits`, `PaperLib.Nat.keithDigits_of_digits`.
- `PaperLib.Nat.seedKeithSeq`, `PaperLib.Nat.seedKeithSeq_def`, `PaperLib.Nat.seedKeithSeq_zero`,
  `PaperLib.Nat.seedKeithSeq_of_le`, `PaperLib.Nat.seedKeithSeq_succ_of_le`,
  `PaperLib.Nat.seedKeithSeq_add_one_eq_sum_Icc`, `PaperLib.Nat.seedKeithSeq_congr`,
  `PaperLib.Nat.seedKeithSeq_pos_of_head_pos`, `PaperLib.Nat.seedKeithSeq_pos`,
  `PaperLib.Nat.seedKeithSeq_sliding_window`, `PaperLib.Nat.seedKeithSeq_sliding_window_int`,
  `PaperLib.Nat.seedKeithSeq_add_j_int`, `PaperLib.Nat.seedKeithSeq_two_mul_int`,
  `PaperLib.Nat.seedKeithSeq_two_mul_add_two_int`.
- `PaperLib.Nat.keithSeq`, `PaperLib.Nat.keithSeq_def`, `PaperLib.Nat.keithSeq_zero`,
  `PaperLib.Nat.keithSeq_pos`, `PaperLib.Nat.keithSeq_sliding_window`,
  `PaperLib.Nat.keithSeq_eq_seedKeithSeq_of_digits`, `PaperLib.Nat.keithSeq_two_mul_int`,
  `PaperLib.Nat.keithSeq_two_mul_add_two_int`.
- `PaperLib.Nat.IsKeithNumber`, `PaperLib.Nat.isKeithNumber_def`,
  `PaperLib.Nat.isKeithNumber_iff`, `PaperLib.Nat.IsKeithNumber.one_lt_base`,
  `PaperLib.Nat.IsKeithNumber.two_le_digits_length`, `PaperLib.Nat.IsKeithNumber.base_le`,
  `PaperLib.Nat.IsKeithNumber.pos`, `PaperLib.Nat.IsKeithNumber.exists_return`,
  `PaperLib.Nat.not_isKeithNumber_of_lt_base`.
- `PaperLib.Nat.keithReturn`, `PaperLib.Nat.keithReturn_def`,
  `PaperLib.Nat.IsKeithNumber.digits_length_lt_keithReturn`,
  `PaperLib.Nat.IsKeithNumber.keithSeq_keithReturn`,
  `PaperLib.Nat.IsKeithNumber.keithSeq_ne_of_lt_keithReturn`,
  `PaperLib.Nat.IsKeithNumber.keithReturn_eq_iff`, `PaperLib.Nat.keithReturn_eq_of_first_return`.
- `PaperLib.Nat.isKeithNumber_ten_fourteen`, `PaperLib.Nat.keithReturn_ten_fourteen`,
  `PaperLib.Nat.isKeithNumber_ten_nineteen`, `PaperLib.Nat.keithReturn_ten_nineteen`,
  `PaperLib.Nat.isKeithNumber_ten_197`, `PaperLib.Nat.keithReturn_ten_197`,
  `PaperLib.Nat.not_isKeithNumber_ten_ten`.
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Most-Significant-First Base-B Digits -/

/-- The most-significant-first base-`B` digit list of `N`, defined as
`(Nat.digits B N).reverse`. -/
@[expose]
def keithDigits (B N : ℕ) : List ℕ :=
  (Nat.digits B N).reverse

/-- Definitional equality for `PaperLib.Nat.keithDigits`. -/
theorem keithDigits_def (B N : ℕ) : keithDigits B N = (Nat.digits B N).reverse :=
  rfl

/-- The most-significant-first digit list of `0` in any base is empty. -/
@[simp, grind =]
theorem keithDigits_zero (B : ℕ) : keithDigits B 0 = [] := by
  simp [keithDigits]

/-- The length of `keithDigits B N` equals `(Nat.digits B N).length`. -/
@[simp]
theorem length_keithDigits (B N : ℕ) :
    (keithDigits B N).length = (Nat.digits B N).length := by
  simp [keithDigits]

/-- For nonzero `N`, `keithDigits B N` is nonempty. -/
theorem keithDigits_ne_nil {B N : ℕ} (hN : N ≠ 0) : keithDigits B N ≠ [] := by
  simpa [keithDigits, List.reverse_ne_nil_iff, Nat.digits_ne_nil_iff_ne_zero] using hN

/-- For nonzero `N`, the leading (most significant) digit `(keithDigits B N).head!` is
nonzero. -/
theorem keithDigits_head_ne_zero {B N : ℕ} (hN : N ≠ 0) : (keithDigits B N).head! ≠ 0 := by
  have hdig : Nat.digits B N ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hN
  have hrev : (Nat.digits B N).reverse ≠ [] := List.reverse_ne_nil_iff.mpr hdig
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hrev
  have hhead : (keithDigits B N).head! = x := by
    rw [keithDigits, hxs, List.head!_cons]
  have hhead' : (Nat.digits B N).reverse.head hrev = x := by
    simp [hxs]
  rw [hhead, ← hhead', List.head_reverse hrev]
  exact Nat.getLast_digit_ne_zero B hN

/-- Every entry of `keithDigits B N` is strictly less than `B` when `1 < B`. -/
theorem lt_base_of_mem_keithDigits {B N d : ℕ} (hB : 1 < B) (hd : d ∈ keithDigits B N) :
    d < B :=
  Nat.digits_lt_base hB (List.mem_reverse.mp hd)

/-- Reversing `keithDigits B N` and evaluating via `Nat.ofDigits B` recovers `N`. -/
theorem ofDigits_reverse_keithDigits (B N : ℕ) :
    Nat.ofDigits B (keithDigits B N).reverse = N := by
  simp [keithDigits, Nat.ofDigits_digits]

private theorem ofDigits_ofFn (B : ℕ) :
    ∀ {d : ℕ} (a : Fin d → ℕ), Nat.ofDigits B (List.ofFn a) = ∑ k : Fin d, a k * B ^ (k : ℕ)
  | 0, _ => by simp
  | d + 1, a => by
    rw [List.ofFn_succ, Nat.ofDigits_cons, ofDigits_ofFn B (fun k => a k.succ),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- If `N = ∑ k : Fin d, a k * B ^ (k : ℕ)` with `1 < B`, `1 ≤ d`, `a k < B` for all `k`, and
nonzero top digit `a ⟨d - 1, _⟩ ≠ 0`, then `keithDigits B N` equals `(List.ofFn a).reverse`. -/
theorem keithDigits_of_digits {B d N : ℕ} (hB : 1 < B) (hd : 1 ≤ d) (a : Fin d → ℕ)
    (ha : ∀ k, a k < B) (hlast : a ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ ≠ 0)
    (hN : N = ∑ k : Fin d, a k * B ^ (k : ℕ)) :
    keithDigits B N = (List.ofFn a).reverse := by
  have hof : Nat.ofDigits B (List.ofFn a) = N := by
    rw [hN, ofDigits_ofFn]
  have hdig : Nat.digits B N = List.ofFn a := by
    rw [← hof]
    refine Nat.digits_ofDigits B hB (List.ofFn a) ?_ ?_
    · intro l hl
      rcases List.mem_ofFn.mp hl with ⟨k, rfl⟩
      exact ha k
    · intro _
      rw [List.getLast_eq_getElem, List.getElem_ofFn]
      simpa [List.length_ofFn] using hlast
  rw [keithDigits, hdig]

/-! ### Seeded Order-d Keith Sequences -/

/-- The `1`-indexed order-`d` Keith recurrence seeded by a finite digit list `seed : List ℕ`
of length `d = seed.length`: `seedKeithSeq seed 0 = 0`, `seedKeithSeq seed i = seed[i - 1]!` for
`1 ≤ i ≤ d`, and `seedKeithSeq seed (n + 1) = ∑ k ∈ Finset.range d, seedKeithSeq seed (n - k)`
for `n ≥ d`. -/
@[expose]
def seedKeithSeq (seed : List ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if n < seed.length then seed[n]!
    else ∑ k ∈ Finset.range seed.length, seedKeithSeq seed (n - k)

/-- Equational characterization of `PaperLib.Nat.seedKeithSeq` at an arbitrary index `n`. -/
theorem seedKeithSeq_def (seed : List ℕ) (n : ℕ) :
    seedKeithSeq seed n =
      match n with
      | 0 => 0
      | m + 1 =>
        if m < seed.length then seed[m]!
        else ∑ k ∈ Finset.range seed.length, seedKeithSeq seed (m - k) := by
  cases n with
  | zero => rw [seedKeithSeq]
  | succ m => rw [seedKeithSeq]

/-- At index `0`, `seedKeithSeq seed 0 = 0`. -/
@[simp]
theorem seedKeithSeq_zero (seed : List ℕ) : seedKeithSeq seed 0 = 0 := by
  rw [seedKeithSeq]

/-- For `1 ≤ n ≤ seed.length`, `seedKeithSeq seed n` equals the `(n - 1)`-th entry of `seed`. -/
theorem seedKeithSeq_of_le (seed : List ℕ) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ seed.length) :
    seedKeithSeq seed n = seed[n - 1]! := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : m < seed.length := by omega
    rw [seedKeithSeq_def]
    simp [hm]

/-- For `seed.length ≤ n`, `seedKeithSeq seed (n + 1)` equals the sum of the previous
`seed.length` terms `seedKeithSeq seed (n - k)` for `k ∈ Finset.range seed.length`. -/
theorem seedKeithSeq_succ_of_le (seed : List ℕ) {n : ℕ} (hn : seed.length ≤ n) :
    seedKeithSeq seed (n + 1) =
      ∑ k ∈ Finset.range seed.length, seedKeithSeq seed (n - k) := by
  have hnot : ¬ n < seed.length := Nat.not_lt.mpr hn
  rw [seedKeithSeq_def]
  simp [hnot]

/-- Interval-sum form of the recurrence step: for `seed.length ≤ n`,
`seedKeithSeq seed (n + 1) = ∑ j ∈ Finset.Icc (n + 1 - seed.length) n, seedKeithSeq seed j`. -/
theorem seedKeithSeq_add_one_eq_sum_Icc (seed : List ℕ) {n : ℕ} (hn : seed.length ≤ n) :
    seedKeithSeq seed (n + 1) =
      ∑ j ∈ Finset.Icc (n + 1 - seed.length) n, seedKeithSeq seed j := by
  rw [seedKeithSeq_succ_of_le seed hn]
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

/-- Prefix locality: two seed lists of equal length agreeing on all entries produce identical
Keith sequences at every index `n`. -/
theorem seedKeithSeq_congr {seed₁ seed₂ : List ℕ} (hlen : seed₁.length = seed₂.length)
    (hval : ∀ i < seed₁.length, seed₁[i]! = seed₂[i]!) :
    ∀ n, seedKeithSeq seed₁ n = seedKeithSeq seed₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [seedKeithSeq_def, seedKeithSeq_def, ← hlen]
      dsimp only
      split_ifs with hm
      · exact hval m hm
      · exact Finset.sum_congr rfl fun k _ => ih (m - k) (by omega)

/-- If `seed` is nonempty and its leading entry `seed.head!` is positive, then
`seedKeithSeq seed n > 0` at `n = 1` and for all `n > seed.length`. -/
theorem seedKeithSeq_pos_of_head_pos {seed : List ℕ} (hd : 0 < seed.length)
    (hhead : 0 < seed.head!) :
    ∀ n, n = 1 ∨ seed.length < n → 0 < seedKeithSeq seed n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro (rfl | hn)
    · rw [seedKeithSeq_of_le seed le_rfl hd]
      cases seed with
      | nil => simp at hd
      | cons x xs => simpa using hhead
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hm_le : seed.length ≤ m := by omega
      rw [seedKeithSeq_succ_of_le seed hm_le]
      rcases eq_or_lt_of_le hm_le with hmeq | hmlt
      · have hk_mem : seed.length - 1 ∈ Finset.range seed.length :=
          Finset.mem_range.mpr (Nat.sub_lt hd Nat.zero_lt_one)
        have h1 : m - (seed.length - 1) = 1 := by omega
        have hpos : 0 < seedKeithSeq seed (m - (seed.length - 1)) := by
          rw [h1]
          exact ih 1 (by omega) (Or.inl rfl)
        rw [← Finset.add_sum_erase _ _ hk_mem]
        omega
      · have hk_mem : 0 ∈ Finset.range seed.length := Finset.mem_range.mpr hd
        have hpos : 0 < seedKeithSeq seed (m - 0) :=
          ih (m - 0) (by omega) (Or.inr (by omega))
        rw [← Finset.add_sum_erase _ _ hk_mem]
        omega

/-- If `seed` is nonempty and every entry of `seed` is positive, then `seedKeithSeq seed n > 0`
for all `1 ≤ n`. -/
theorem seedKeithSeq_pos {seed : List ℕ} (hd : 0 < seed.length)
    (hseed : ∀ x ∈ seed, 0 < x) :
    ∀ n, 1 ≤ n → 0 < seedKeithSeq seed n := by
  intro n hn
  rcases le_or_gt n seed.length with hnle | hnlt
  · rw [seedKeithSeq_of_le seed hn hnle]
    have hidx : n - 1 < seed.length := by omega
    rw [getElem!_pos seed (n - 1) hidx]
    exact hseed _ (List.getElem_mem hidx)
  · have hhead : 0 < seed.head! := by
      cases seed with
      | nil => simp at hd
      | cons x xs =>
        simp only [List.head!_cons]
        exact hseed x List.mem_cons_self
    exact seedKeithSeq_pos_of_head_pos hd hhead n (Or.inr hnlt)

/-- Sliding-window difference identity in `ℕ`: for `1 ≤ seed.length` and `seed.length + 1 ≤ n`,
`seedKeithSeq seed (n + 1) + seedKeithSeq seed (n - seed.length) = 2 * seedKeithSeq seed n`. -/
theorem seedKeithSeq_sliding_window (seed : List ℕ) (hd : 1 ≤ seed.length) {n : ℕ}
    (hn : seed.length + 1 ≤ n) :
    seedKeithSeq seed (n + 1) + seedKeithSeq seed (n - seed.length) =
      2 * seedKeithSeq seed n := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : seed.length ≠ 0)
  have hle1 : seed.length ≤ n := by omega
  have hle2 : seed.length ≤ n - 1 := by omega
  have hn_eq : n = (n - 1) + 1 := by omega
  have hstep_n : seedKeithSeq seed n =
      ∑ j ∈ Finset.range (m + 1), seedKeithSeq seed (n - 1 - j) := by
    conv_lhs => rw [hn_eq]
    rw [seedKeithSeq_succ_of_le seed hle2, hm]
  have hstep_succ : seedKeithSeq seed (n + 1) =
      (∑ j ∈ Finset.range m, seedKeithSeq seed (n - 1 - j)) + seedKeithSeq seed n := by
    rw [seedKeithSeq_succ_of_le seed hle1, hm,
      Finset.sum_range_succ' (fun k => seedKeithSeq seed (n - k)) m]
    simp only [Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    omega
  have hlast_eq : seedKeithSeq seed (n - seed.length) = seedKeithSeq seed (n - 1 - m) := by
    congr 1
    omega
  have hcomb : (∑ j ∈ Finset.range m, seedKeithSeq seed (n - 1 - j)) +
      seedKeithSeq seed (n - seed.length) = seedKeithSeq seed n := by
    rw [hlast_eq, ← Finset.sum_range_succ (fun j => seedKeithSeq seed (n - 1 - j)) m, ← hstep_n]
  omega

/-- Sliding-window difference identity in `ℤ`: for `1 ≤ seed.length` and `seed.length + 1 ≤ n`,
`(seedKeithSeq seed (n + 1) : ℤ) =
  2 * (seedKeithSeq seed n : ℤ) - (seedKeithSeq seed (n - seed.length) : ℤ)`. -/
theorem seedKeithSeq_sliding_window_int (seed : List ℕ) (hd : 1 ≤ seed.length) {n : ℕ}
    (hn : seed.length + 1 ≤ n) :
    (seedKeithSeq seed (n + 1) : ℤ) =
      2 * (seedKeithSeq seed n : ℤ) - (seedKeithSeq seed (n - seed.length) : ℤ) := by
  have hnat : (seedKeithSeq seed (n + 1) : ℤ) + (seedKeithSeq seed (n - seed.length) : ℤ) =
      2 * (seedKeithSeq seed n : ℤ) := by
    exact_mod_cast seedKeithSeq_sliding_window seed hd hn
  omega

private theorem seedKeithSeq_ofFn_reverse_lt {d : ℕ} (a : Fin d → ℕ) {i : ℕ} (hi : i < d) :
    seedKeithSeq (List.ofFn a).reverse (i + 1) = a ⟨d - 1 - i, by omega⟩ := by
  have hlen : (List.ofFn a).reverse.length = d := by simp
  rw [seedKeithSeq_of_le _ (n := i + 1) (by omega) (by omega)]
  simp only [Nat.add_sub_cancel]
  have hi' : i < (List.ofFn a).reverse.length := by omega
  rw [getElem!_pos _ i hi', List.getElem_reverse hi']
  simp only [List.length_ofFn]
  rw [List.getElem_ofFn]

private theorem seedKeithSeq_ofFn_reverse_add_one {d : ℕ} (a : Fin d → ℕ) :
    seedKeithSeq (List.ofFn a).reverse (d + 1) = ∑ k : Fin d, a k := by
  cases d with
  | zero =>
    have hlen : (List.ofFn a).reverse.length = 0 := by simp
    rw [seedKeithSeq_succ_of_le _ (by omega), hlen]
    simp
  | succ m =>
    have hlen : (List.ofFn a).reverse.length = m + 1 := by simp
    rw [seedKeithSeq_succ_of_le _ (by omega), hlen]
    refine Finset.sum_bij (fun k hk => ⟨k, Finset.mem_range.mp hk⟩) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro k₁ _ k₂ _ heq
      exact congrArg Fin.val heq
    · intro k _
      exact ⟨(k : ℕ), Finset.mem_range.mpr k.2, Fin.ext rfl⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      have hlt : m - k < m + 1 := by omega
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub, seedKeithSeq_ofFn_reverse_lt a hlt]
      congr 1
      ext
      dsimp
      omega

/-- Closed formula in `ℤ` for `seedKeithSeq ((List.ofFn a).reverse) (d + j)` for `2 ≤ d` and
`1 ≤ j ≤ d + 1`. -/
theorem seedKeithSeq_add_j_int {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ d + 1) :
    (seedKeithSeq (List.ofFn a).reverse (d + j) : ℤ) =
      2 ^ (j - 1) * (∑ k : Fin d, (a k : ℤ)) -
        ∑ i ∈ Finset.range (j - 1),
          (2 ^ (j - 2 - i) : ℤ) * (a ⟨d - 1 - i, by omega⟩ : ℤ) := by
  set seed := (List.ofFn a).reverse
  set A : ℤ := ∑ k : Fin d, (a k : ℤ)
  have hlen : seed.length = d := by simp [seed]
  induction j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.sub_self, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero]
      dsimp only [seed, A]
      exact_mod_cast seedKeithSeq_ofFn_reverse_add_one a
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hk2 : k + 1 ≤ d + 1 := by omega
      have ih' := ih hk1 hk2
      have hsw := seedKeithSeq_sliding_window_int seed (by omega)
        (by rw [hlen]; omega : seed.length + 1 ≤ d + (k + 1))
      have hadd : d + (k + 1 + 1) = d + (k + 1) + 1 := by omega
      have hsub : d + (k + 1) - seed.length = k + 1 := by omega
      have hk_lt : k < d := by omega
      have hterm : (seedKeithSeq seed (k + 1) : ℤ) =
          (2 ^ (k - k) : ℤ) * (a ⟨d - 1 - k, by omega⟩ : ℤ) := by
        rw [Nat.sub_self, pow_zero, one_mul]
        dsimp only [seed]
        exact_mod_cast seedKeithSeq_ofFn_reverse_lt a hk_lt
      rw [hadd, hsw, hsub, ih', hterm]
      have hsum_mul : 2 * ∑ i ∈ Finset.range k,
          (2 ^ (k - 1 - i) : ℤ) * (a ⟨d - 1 - i, by omega⟩ : ℤ) =
          ∑ i ∈ Finset.range k,
            (2 ^ (k - i) : ℤ) * (a ⟨d - 1 - i, by omega⟩ : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hexp : k - i = (k - 1 - i) + 1 := by omega
        rw [hexp, pow_add]
        ring
      have hsum_succ : (∑ i ∈ Finset.range k,
            (2 ^ (k - i) : ℤ) * (a ⟨d - 1 - i, by omega⟩ : ℤ)) +
          (2 ^ (k - k) : ℤ) * (a ⟨d - 1 - k, by omega⟩ : ℤ) =
          ∑ i ∈ Finset.range (k + 1),
            (2 ^ (k - i) : ℤ) * (a ⟨d - 1 - i, by omega⟩ : ℤ) :=
        (Finset.sum_range_succ
          (fun i => (2 ^ (k - i) : ℤ) * (a ⟨d - 1 - i, by omega⟩ : ℤ)) k).symm
      have hpow : (2 : ℤ) * 2 ^ k = 2 ^ (k + 1) := by rw [pow_add]; ring
      have hexp1 : ∀ x, k + 1 - 2 - x = k - 1 - x := fun x => by omega
      have hexp2 : ∀ x, k + 1 + 1 - 2 - x = k - x := fun x => by omega
      simp only [Nat.add_sub_cancel]
      simp_rw [hexp1, hexp2]
      rw [mul_sub, ← mul_assoc, hpow, hsum_mul, sub_sub, hsum_succ]

/-- Closed formula in `ℤ` for `seedKeithSeq ((List.ofFn a).reverse) (2 * d)` for `2 ≤ d`. -/
theorem seedKeithSeq_two_mul_int {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℕ) :
    (seedKeithSeq (List.ofFn a).reverse (2 * d) : ℤ) =
      2 ^ (d - 1) * (∑ k : Fin d, (a k : ℤ)) -
        ∑ k ∈ Finset.Ico 1 d,
          if hk : k < d then (2 ^ (k - 1) : ℤ) * (a ⟨k, hk⟩ : ℤ) else 0 := by
  have h2d : 2 * d = d + d := by ring
  rw [h2d, seedKeithSeq_add_j_int hd a (by omega) (by omega)]
  congr 1
  refine Finset.sum_bij (fun i _ => d - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂
    omega
  · intro k hk
    rw [Finset.mem_Ico] at hk
    refine ⟨d - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    split_ifs with hk
    · have hexp : d - 1 - i - 1 = d - 2 - i := by omega
      rw [hexp]
    · omega

private theorem seedKeithSeq_two_mul_add_one_int {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℕ) :
    (seedKeithSeq (List.ofFn a).reverse (2 * d + 1) : ℤ) =
      2 ^ d * (∑ k : Fin d, (a k : ℤ)) -
        ∑ k : Fin d, (2 ^ (k : ℕ) : ℤ) * (a k : ℤ) := by
  have h2d1 : 2 * d + 1 = d + (d + 1) := by ring
  rw [h2d1, seedKeithSeq_add_j_int hd a (by omega) le_rfl]
  simp only [Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_bij (fun i _ => ⟨d - 1 - i, by omega⟩) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  · intro k _
    refine ⟨d - 1 - (k : ℕ), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
  · intro i _
    rfl

/-- Closed formula in `ℤ` for `seedKeithSeq ((List.ofFn a).reverse) (2 * d + 2)` for `2 ≤ d`. -/
theorem seedKeithSeq_two_mul_add_two_int {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℕ) :
    (seedKeithSeq (List.ofFn a).reverse (2 * d + 2) : ℤ) =
      (2 ^ (d + 1) - 1) * (∑ k : Fin d, (a k : ℤ)) -
        ∑ k : Fin d, (2 ^ ((k : ℕ) + 1) : ℤ) * (a k : ℤ) := by
  set seed := (List.ofFn a).reverse
  set A : ℤ := ∑ k : Fin d, (a k : ℤ)
  have hlen : seed.length = d := by simp [seed]
  have hsw := seedKeithSeq_sliding_window_int seed (by omega)
    (by rw [hlen]; omega : seed.length + 1 ≤ 2 * d + 1)
  have hadd : 2 * d + 2 = 2 * d + 1 + 1 := by omega
  have hsub : 2 * d + 1 - seed.length = d + 1 := by omega
  have hd1 : (seedKeithSeq seed (d + 1) : ℤ) = A := by
    dsimp only [seed, A]
    exact_mod_cast seedKeithSeq_ofFn_reverse_add_one a
  have h2d1 : (seedKeithSeq seed (2 * d + 1) : ℤ) =
      2 ^ d * A - ∑ k : Fin d, (2 ^ (k : ℕ) : ℤ) * (a k : ℤ) :=
    seedKeithSeq_two_mul_add_one_int hd a
  rw [hadd, hsw, hsub, hd1, h2d1]
  have hmul_sum : 2 * ∑ k : Fin d, (2 ^ (k : ℕ) : ℤ) * (a k : ℤ) =
      ∑ k : Fin d, (2 ^ ((k : ℕ) + 1) : ℤ) * (a k : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]
    ring
  have hpow : (2 : ℤ) * 2 ^ d = 2 ^ (d + 1) := by rw [pow_add]; ring
  rw [mul_sub, ← mul_assoc, hpow, hmul_sum, sub_mul, one_mul]
  ring

/-! ### Base-B Keith Sequences -/

/-- The `1`-indexed base-`B` Keith sequence of `N`, defined by seeding `seedKeithSeq` with the
most-significant-first base-`B` digit list `keithDigits B N`. -/
@[expose]
def keithSeq (B N n : ℕ) : ℕ :=
  seedKeithSeq (keithDigits B N) n

/-- Definitional equality for `PaperLib.Nat.keithSeq`. -/
theorem keithSeq_def (B N n : ℕ) : keithSeq B N n = seedKeithSeq (keithDigits B N) n :=
  rfl

/-- At index `0`, `keithSeq B N 0 = 0`. -/
@[simp]
theorem keithSeq_zero (B N : ℕ) : keithSeq B N 0 = 0 := by
  simp [keithSeq]

/-- For any positive integer `N`, `keithSeq B N n > 0` at `n = 1` and for all
`n > (Nat.digits B N).length`. -/
theorem keithSeq_pos {B N : ℕ} (hN : 0 < N) :
    ∀ n, n = 1 ∨ (Nat.digits B N).length < n → 0 < keithSeq B N n := by
  intro n
  rw [keithSeq_def, ← length_keithDigits]
  exact seedKeithSeq_pos_of_head_pos
    (List.length_pos_of_ne_nil (keithDigits_ne_nil hN.ne'))
    (Nat.pos_of_ne_zero (keithDigits_head_ne_zero hN.ne')) n

/-- Sliding-window difference identity for `keithSeq B N`: for `0 < N` and
`(Nat.digits B N).length + 1 ≤ n`,
`keithSeq B N (n + 1) + keithSeq B N (n - (Nat.digits B N).length) = 2 * keithSeq B N n`. -/
theorem keithSeq_sliding_window {B N : ℕ} (hN : 0 < N) {n : ℕ}
    (hn : (Nat.digits B N).length + 1 ≤ n) :
    keithSeq B N (n + 1) + keithSeq B N (n - (Nat.digits B N).length) =
      2 * keithSeq B N n := by
  have hd : 1 ≤ (keithDigits B N).length := by
    rw [length_keithDigits]
    exact List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hN.ne')
  simpa [keithSeq_def, length_keithDigits] using
    seedKeithSeq_sliding_window (keithDigits B N) hd (by simpa using hn)

/-- If `N = ∑ k : Fin d, a k * B ^ (k : ℕ)` with `1 < B`, `1 ≤ d`, `a k < B`, and
`a ⟨d - 1, _⟩ ≠ 0`, then `keithSeq B N n = seedKeithSeq (List.ofFn a).reverse n` for all `n`. -/
theorem keithSeq_eq_seedKeithSeq_of_digits {B d N : ℕ} (hB : 1 < B) (hd : 1 ≤ d)
    (a : Fin d → ℕ) (ha : ∀ k, a k < B)
    (hlast : a ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ ≠ 0)
    (hN : N = ∑ k : Fin d, a k * B ^ (k : ℕ)) (n : ℕ) :
    keithSeq B N n = seedKeithSeq (List.ofFn a).reverse n := by
  rw [keithSeq_def, keithDigits_of_digits hB hd a ha hlast hN]

/-- Closed boundary formula in `ℤ` for `keithSeq B N (2 * d)` when `N` has `d ≥ 2` base-`B`
digits `a : Fin d → ℕ`. -/
theorem keithSeq_two_mul_int {B d N : ℕ} (hB : 1 < B) (hd : 2 ≤ d) (a : Fin d → ℕ)
    (ha : ∀ k, a k < B) (hlast : a ⟨d - 1, by omega⟩ ≠ 0)
    (hN : N = ∑ k : Fin d, a k * B ^ (k : ℕ)) :
    (keithSeq B N (2 * d) : ℤ) =
      2 ^ (d - 1) * (∑ k : Fin d, (a k : ℤ)) -
        ∑ k ∈ Finset.Ico 1 d,
          if hk : k < d then (2 ^ (k - 1) : ℤ) * (a ⟨k, hk⟩ : ℤ) else 0 := by
  rw [keithSeq_eq_seedKeithSeq_of_digits hB (by omega) a ha hlast hN]
  exact seedKeithSeq_two_mul_int hd a

/-- Closed boundary formula in `ℤ` for `keithSeq B N (2 * d + 2)` when `N` has `d ≥ 2` base-`B`
digits `a : Fin d → ℕ`. -/
theorem keithSeq_two_mul_add_two_int {B d N : ℕ} (hB : 1 < B) (hd : 2 ≤ d) (a : Fin d → ℕ)
    (ha : ∀ k, a k < B) (hlast : a ⟨d - 1, by omega⟩ ≠ 0)
    (hN : N = ∑ k : Fin d, a k * B ^ (k : ℕ)) :
    (keithSeq B N (2 * d + 2) : ℤ) =
      (2 ^ (d + 1) - 1) * (∑ k : Fin d, (a k : ℤ)) -
        ∑ k : Fin d, (2 ^ ((k : ℕ) + 1) : ℤ) * (a k : ℤ) := by
  rw [keithSeq_eq_seedKeithSeq_of_digits hB (by omega) a ha hlast hN]
  exact seedKeithSeq_two_mul_add_two_int hd a

/-! ### Keith Numbers and First Returns -/

/-- A natural number `N` is a *base-`B` Keith number* (or repfigit number) if `1 < B`, `N` has at
least two base-`B` digits (`2 ≤ (Nat.digits B N).length`), and `N` appears in its own base-`B`
Keith sequence at some index `m > (Nat.digits B N).length`. -/
@[expose]
def IsKeithNumber (B N : ℕ) : Prop :=
  1 < B ∧ 2 ≤ (Nat.digits B N).length ∧ ∃ m > (Nat.digits B N).length, keithSeq B N m = N

/-- Definitional equality for `PaperLib.Nat.IsKeithNumber`. -/
theorem isKeithNumber_def (B N : ℕ) :
    IsKeithNumber B N =
      (1 < B ∧ 2 ≤ (Nat.digits B N).length ∧
        ∃ m > (Nat.digits B N).length, keithSeq B N m = N) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsKeithNumber`. -/
@[grind =]
theorem isKeithNumber_iff {B N : ℕ} :
    IsKeithNumber B N ↔
      1 < B ∧ 2 ≤ (Nat.digits B N).length ∧
        ∃ m > (Nat.digits B N).length, keithSeq B N m = N :=
  Iff.rfl

/-- The base `B` of a Keith number satisfies `1 < B`. -/
theorem IsKeithNumber.one_lt_base {B N : ℕ} (h : IsKeithNumber B N) : 1 < B :=
  h.1

/-- A base-`B` Keith number has at least two base-`B` digits. -/
theorem IsKeithNumber.two_le_digits_length {B N : ℕ} (h : IsKeithNumber B N) :
    2 ≤ (Nat.digits B N).length :=
  h.2.1

/-- Every base-`B` Keith number satisfies `B ≤ N`. -/
theorem IsKeithNumber.base_le {B N : ℕ} (h : IsKeithNumber B N) : B ≤ N := by
  have h1 : 1 < (Nat.digits B N).length := lt_of_lt_of_le Nat.one_lt_two h.two_le_digits_length
  simpa using (Nat.lt_digits_length_iff h.one_lt_base N).mp h1

/-- Every base-`B` Keith number is strictly positive. -/
theorem IsKeithNumber.pos {B N : ℕ} (h : IsKeithNumber B N) : 0 < N :=
  lt_of_lt_of_le (Nat.zero_lt_of_lt h.one_lt_base) h.base_le

/-- A base-`B` Keith number admits a return index `m > (Nat.digits B N).length` with
`keithSeq B N m = N`. -/
theorem IsKeithNumber.exists_return {B N : ℕ} (h : IsKeithNumber B N) :
    ∃ m > (Nat.digits B N).length, keithSeq B N m = N :=
  h.2.2

/-- Single-digit exclusion: if `N < B`, then `N` is not a base-`B` Keith number. -/
theorem not_isKeithNumber_of_lt_base {B N : ℕ} (hNB : N < B) : ¬ IsKeithNumber B N :=
  fun h => absurd h.base_le (not_le_of_gt hNB)

/-- The *first return index* `keithReturn B N` is the least index `m > (Nat.digits B N).length`
such that `keithSeq B N m = N`, and `0` if no such index exists. -/
@[expose]
noncomputable def keithReturn (B N : ℕ) : ℕ := by
  classical
  exact if h : ∃ m > (Nat.digits B N).length, keithSeq B N m = N then Nat.find h else 0

/-- Definitional unfolding of `PaperLib.Nat.keithReturn`. -/
theorem keithReturn_def (B N : ℕ) :
    keithReturn B N = by
      classical
      exact if h : ∃ m > (Nat.digits B N).length, keithSeq B N m = N then Nat.find h else 0 :=
  rfl

/-- For a base-`B` Keith number `N`, `keithReturn B N` exceeds `(Nat.digits B N).length`. -/
theorem IsKeithNumber.digits_length_lt_keithReturn {B N : ℕ} (h : IsKeithNumber B N) :
    (Nat.digits B N).length < keithReturn B N := by
  classical
  have hex : ∃ m > (Nat.digits B N).length, keithSeq B N m = N := h.exists_return
  simp only [keithReturn_def, hex, ↓reduceDIte]
  exact (Nat.find_spec hex).1

/-- For a base-`B` Keith number `N`, `keithSeq B N (keithReturn B N) = N`. -/
theorem IsKeithNumber.keithSeq_keithReturn {B N : ℕ} (h : IsKeithNumber B N) :
    keithSeq B N (keithReturn B N) = N := by
  classical
  have hex : ∃ m > (Nat.digits B N).length, keithSeq B N m = N := h.exists_return
  simp only [keithReturn_def, hex, ↓reduceDIte]
  exact (Nat.find_spec hex).2

/-- Minimality of `keithReturn B N`: no index strictly between `(Nat.digits B N).length` and
`keithReturn B N` attains the value `N`. -/
theorem IsKeithNumber.keithSeq_ne_of_lt_keithReturn {B N k : ℕ} (h : IsKeithNumber B N)
    (hk1 : (Nat.digits B N).length < k) (hk2 : k < keithReturn B N) :
    keithSeq B N k ≠ N := by
  classical
  have hex : ∃ m > (Nat.digits B N).length, keithSeq B N m = N := h.exists_return
  simp only [keithReturn_def, hex, ↓reduceDIte] at hk2
  intro hkeq
  exact Nat.find_min hex hk2 ⟨hk1, hkeq⟩

/-- Exact characterization of `keithReturn B N = m` for a base-`B` Keith number `N`. -/
theorem IsKeithNumber.keithReturn_eq_iff {B N m : ℕ} (h : IsKeithNumber B N) :
    keithReturn B N = m ↔
      (Nat.digits B N).length < m ∧ keithSeq B N m = N ∧
        ∀ k, (Nat.digits B N).length < k → k < m → keithSeq B N k ≠ N := by
  classical
  have hex : ∃ n > (Nat.digits B N).length, keithSeq B N n = N := h.exists_return
  simp only [keithReturn_def, hex, ↓reduceDIte, Nat.find_eq_iff]
  constructor
  · rintro ⟨⟨hm1, hm2⟩, hmin⟩
    exact ⟨hm1, hm2, fun k hk1 hk2 hkeq => hmin k hk2 ⟨hk1, hkeq⟩⟩
  · rintro ⟨hm1, hm2, hmin⟩
    exact ⟨⟨hm1, hm2⟩, fun k hk ⟨hk1, hkeq⟩ => hmin k hk1 hk hkeq⟩

/-- Verification criterion for a base-`B` Keith number and its first return index `m`. -/
theorem keithReturn_eq_of_first_return {B N m : ℕ} (hB : 1 < B)
    (hd : 2 ≤ (Nat.digits B N).length) (hm : (Nat.digits B N).length < m)
    (hseq : keithSeq B N m = N)
    (hmin : ∀ k, (Nat.digits B N).length < k → k < m → keithSeq B N k ≠ N) :
    IsKeithNumber B N ∧ keithReturn B N = m := by
  have hk : IsKeithNumber B N := ⟨hB, hd, m, hm, hseq⟩
  exact ⟨hk, hk.keithReturn_eq_iff.mpr ⟨hm, hseq, hmin⟩⟩

/-! ### Classical Decimal Witnesses -/

private theorem getElem!_eq_getD_zero : ∀ (l : List ℕ) (n : ℕ), l[n]! = l.getD n 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => getElem!_eq_getD_zero xs n

private theorem sum_take_eq_sum_range :
    ∀ (L : List ℕ) (d : ℕ), d ≤ L.length →
      (L.take d).sum = ∑ k ∈ Finset.range d, L.getD k 0
  | [], d, hd => by
    simp only [List.length_nil, Nat.le_zero] at hd
    subst hd
    simp
  | x :: xs, 0, _ => by simp
  | x :: xs, m + 1, hm => by
    simp only [List.take_succ_cons, List.sum_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ]
    rw [sum_take_eq_sum_range xs m (by simpa using hm), add_comm]

private def seedKeithRevPrefix (seed : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    if n < seed.length then seed.getD n 0 :: seedKeithRevPrefix seed n
    else ((seedKeithRevPrefix seed n).take seed.length).sum :: seedKeithRevPrefix seed n

private theorem seedKeithRevPrefix_length (seed : List ℕ) :
    ∀ n, (seedKeithRevPrefix seed n).length = n
  | 0 => rfl
  | n + 1 => by
    rw [seedKeithRevPrefix]
    split_ifs <;> simp [seedKeithRevPrefix_length seed n]

private theorem seedKeithRevPrefix_getD (seed : List ℕ) :
    ∀ n i, i < n → (seedKeithRevPrefix seed n).getD i 0 = seedKeithSeq seed (n - i)
  | 0, i, hi => by omega
  | n + 1, i, hi => by
    rw [seedKeithRevPrefix]
    split_ifs with hn
    · cases i with
      | zero =>
        simp only [Nat.sub_zero, List.getD_cons_zero, ← getElem!_eq_getD_zero]
        exact (seedKeithSeq_of_le seed (n := n + 1) (by omega) (by omega)).symm
      | succ j =>
        simp only [List.getD_cons_succ]
        have hj : j < n := by omega
        rw [seedKeithRevPrefix_getD seed n j hj]
        congr 1
        omega
    · have hle : seed.length ≤ n := Nat.not_lt.mp hn
      cases i with
      | zero =>
        simp only [Nat.sub_zero, List.getD_cons_zero]
        have hlen : seed.length ≤ (seedKeithRevPrefix seed n).length := by
          rw [seedKeithRevPrefix_length]
          exact hle
        rw [sum_take_eq_sum_range _ _ hlen, seedKeithSeq_succ_of_le seed hle]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        exact seedKeithRevPrefix_getD seed n k (by omega)
      | succ j =>
        simp only [List.getD_cons_succ]
        have hj : j < n := by omega
        rw [seedKeithRevPrefix_getD seed n j hj]
        congr 1
        omega

private theorem seedKeithSeq_eq_headD_revPrefix (seed : List ℕ) (n : ℕ) :
    seedKeithSeq seed n = (seedKeithRevPrefix seed n).headD 0 := by
  cases n with
  | zero => simp [seedKeithRevPrefix]
  | succ m =>
    have h0 : (seedKeithRevPrefix seed (m + 1)).headD 0 =
        (seedKeithRevPrefix seed (m + 1)).getD 0 0 := by
      cases seedKeithRevPrefix seed (m + 1) <;> rfl
    rw [h0, seedKeithRevPrefix_getD seed (m + 1) 0 (by omega), Nat.sub_zero]

private theorem keithDigits_eq_of_ofDigits (B N : ℕ) (L : List ℕ) (hB : 1 < B)
    (hof : Nat.ofDigits B L.reverse = N) (hlt : ∀ d ∈ L, d < B)
    (hlast : ∀ h : L.reverse ≠ [], L.reverse.getLast h ≠ 0) :
    keithDigits B N = L := by
  rw [keithDigits, ← hof,
    Nat.digits_ofDigits B hB L.reverse (fun d hd => hlt d (List.mem_reverse.mp hd)) hlast,
    List.reverse_reverse]

private theorem keith_witness_of_eval {B N m : ℕ} (seed : List ℕ)
    (hseed : keithDigits B N = seed) (hB : 1 < B)
    (hd : 2 ≤ seed.length) (hm : seed.length < m)
    (hseq : (seedKeithRevPrefix seed m).headD 0 = N)
    (hmin : ∀ k, seed.length < k → k < m → (seedKeithRevPrefix seed k).headD 0 ≠ N) :
    IsKeithNumber B N ∧ keithReturn B N = m := by
  have hlen : (Nat.digits B N).length = seed.length := by
    rw [← length_keithDigits, hseed]
  have hd' : 2 ≤ (Nat.digits B N).length := hlen ▸ hd
  have hm' : (Nat.digits B N).length < m := hlen ▸ hm
  have hseq' : keithSeq B N m = N := by
    rwa [← seedKeithSeq_eq_headD_revPrefix, ← hseed, ← keithSeq_def] at hseq
  have hmin' : ∀ k, (Nat.digits B N).length < k → k < m → keithSeq B N k ≠ N := by
    intro k hk1 hk2
    have hk1' : seed.length < k := hlen ▸ hk1
    have hne := hmin k hk1' hk2
    rwa [← seedKeithSeq_eq_headD_revPrefix, ← hseed, ← keithSeq_def] at hne
  exact keithReturn_eq_of_first_return hB hd' hm' hseq' hmin'

private theorem keith_ten_fourteen_pair : IsKeithNumber 10 14 ∧ keithReturn 10 14 = 5 := by
  have hdig : keithDigits 10 14 = [1, 4] :=
    keithDigits_eq_of_ofDigits 10 14 [1, 4] (by decide) (by decide) (by decide) (by decide)
  refine keith_witness_of_eval [1, 4] hdig (by decide) (by decide) (by decide)
    (by simp [seedKeithRevPrefix]) ?_
  intro k hk1 hk2
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hk1
  interval_cases k <;> simp [seedKeithRevPrefix]

/-- `14` is a base-`10` Keith number. -/
theorem isKeithNumber_ten_fourteen : IsKeithNumber 10 14 :=
  keith_ten_fourteen_pair.1

/-- The first return index of `14` in base `10` is `5`. -/
theorem keithReturn_ten_fourteen : keithReturn 10 14 = 5 :=
  keith_ten_fourteen_pair.2

private theorem keith_ten_nineteen_pair : IsKeithNumber 10 19 ∧ keithReturn 10 19 = 4 := by
  have hdig : keithDigits 10 19 = [1, 9] :=
    keithDigits_eq_of_ofDigits 10 19 [1, 9] (by decide) (by decide) (by decide) (by decide)
  refine keith_witness_of_eval [1, 9] hdig (by decide) (by decide) (by decide)
    (by simp [seedKeithRevPrefix]) ?_
  intro k hk1 hk2
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hk1
  interval_cases k
  simp [seedKeithRevPrefix]

/-- `19` is a base-`10` Keith number. -/
theorem isKeithNumber_ten_nineteen : IsKeithNumber 10 19 :=
  keith_ten_nineteen_pair.1

/-- The first return index of `19` in base `10` is `4`. -/
theorem keithReturn_ten_nineteen : keithReturn 10 19 = 4 :=
  keith_ten_nineteen_pair.2

private theorem keith_ten_197_pair : IsKeithNumber 10 197 ∧ keithReturn 10 197 = 8 := by
  have hdig : keithDigits 10 197 = [1, 9, 7] :=
    keithDigits_eq_of_ofDigits 10 197 [1, 9, 7] (by decide) (by decide) (by decide) (by decide)
  refine keith_witness_of_eval [1, 9, 7] hdig (by decide) (by decide) (by decide)
    (by simp [seedKeithRevPrefix]) ?_
  intro k hk1 hk2
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hk1
  interval_cases k <;> simp [seedKeithRevPrefix]

/-- `197` is a base-`10` Keith number. -/
theorem isKeithNumber_ten_197 : IsKeithNumber 10 197 :=
  keith_ten_197_pair.1

/-- The first return index of `197` in base `10` is `8`. -/
theorem keithReturn_ten_197 : keithReturn 10 197 = 8 :=
  keith_ten_197_pair.2

private theorem keithDigits_ten_ten : keithDigits 10 10 = [1, 0] :=
  keithDigits_eq_of_ofDigits 10 10 [1, 0] (by decide) (by decide) (by decide) (by decide)

private theorem keithSeq_ten_ten_ge_thirteen : ∀ k, 13 ≤ keithSeq 10 10 (9 + k)
  | 0 => by
    rw [keithSeq_def, keithDigits_ten_ten, seedKeithSeq_eq_headD_revPrefix]
    simp [seedKeithRevPrefix]
  | k + 1 => by
    have ih := keithSeq_ten_ten_ge_thirteen k
    rw [keithSeq_def, keithDigits_ten_ten] at ih ⊢
    have hstep : seedKeithSeq [1, 0] (9 + (k + 1)) =
        seedKeithSeq [1, 0] (9 + k) + seedKeithSeq [1, 0] (9 + k - 1) := by
      rw [show 9 + (k + 1) = (9 + k) + 1 by omega,
        seedKeithSeq_succ_of_le [1, 0] (by simp; omega)]
      simp [Finset.sum_range_succ, add_comm]
    omega

/-- `10` is not a base-`10` Keith number. -/
theorem not_isKeithNumber_ten_ten : ¬ IsKeithNumber 10 10 := by
  rintro ⟨_, _, m, hm, hseq⟩
  have hdig : (Nat.digits 10 10).length = 2 := by
    rw [← length_keithDigits, keithDigits_ten_ten]
    decide
  rw [hdig] at hm
  by_cases hm9 : m < 9
  · rw [keithSeq_def, keithDigits_ten_ten, seedKeithSeq_eq_headD_revPrefix] at hseq
    interval_cases m <;> simp [seedKeithRevPrefix] at hseq
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hm9)
    have hge := keithSeq_ten_ten_ge_thirteen k
    omega

end PaperLib.Nat
