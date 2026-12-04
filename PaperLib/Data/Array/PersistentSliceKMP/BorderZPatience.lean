module

public import PaperLib.Combinatorics.Words.Period
import PaperLib.Order.Monotone.ErdosSzekeres
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Push

/-!
# KMP Prefix Borders, Gusfield Z-Arrays, and Patience Sorting on Arrays

This module formalizes functional correctness and sharp amortized comparison bounds for three
canonical linear-order and discrete-alphabet array algorithms: Knuth–Morris–Pratt (KMP) prefix
borders and linear-time pattern matching, Gusfield's `Z`-array and minimal period
characterization, and Schensted patience sorting for longest strictly increasing subsequences and
the Erdős–Szekeres theorem.

## Main declarations

- **Knuth–Morris–Pratt (KMP) Maximal Proper Borders & Linear-Time Matching**:
  `PaperLib.Array.IsPrefixSuffixMatch`, `PaperLib.Array.IsBorder`,
  `PaperLib.Array.maxBorderLen`, `PaperLib.Array.kmpPrefixFunction`,
  `PaperLib.Array.kmpPrefixComparisons`, `PaperLib.Array.kmpPrefixFunction_borderMaximal`,
  `PaperLib.Array.kmpMatchPositions`, `PaperLib.Array.kmpSearchComparisons`,
  `PaperLib.Array.kmpMatchPositions_sound_complete`, and
  `PaperLib.Array.kmpComparisonCount_le_two_mul`.
- **Gusfield's `Z`-Array & Minimal Period Characterization**:
  `PaperLib.Array.arrayLcp`, `PaperLib.Array.zFunctionArray`,
  `PaperLib.Array.zFunctionComparisons`, `PaperLib.Array.zFunctionArray_eq_lcp`,
  `PaperLib.Array.zFunctionComparisons_le`, `PaperLib.Array.IsArrayPeriod`,
  `PaperLib.Array.minimalArrayPeriod`, `PaperLib.Array.zMinimalPeriod`,
  `PaperLib.Array.minimalPeriod_eq_of_zFunction`, and
  `PaperLib.Array.minimalArrayPeriod_eq_listMinimalPeriod`.
- **Schensted Patience Sorting, Longest Strictly Increasing Subsequence & Erdős–Szekeres**:
  `PaperLib.Array.IsStrictlyIncreasingSubseq`, `PaperLib.Array.IsWeaklyDecreasingSubseq`,
  `PaperLib.Array.longestIncreasingLen`, `PaperLib.Array.patiencePiles`,
  `PaperLib.Array.patienceIncreasingSubseq`,
  `PaperLib.Array.patienceSorting_eq_longestIncreasingLen`, and
  `PaperLib.Array.erdosSzekeres_monotoneSubseq`.

## Source correspondence

Standard textbook formulations of the Knuth–Morris–Pratt border automaton and amortized `2n`
comparison analysis (Knuth–Morris–Pratt 1977), Gusfield's linear-time `Z`-box algorithm and
minimal period characterization (Gusfield 1997), and Schensted patience sorting with its
pigeonhole proof of the Erdős–Szekeres monotone subsequence theorem (Schensted 1961;
Erdős–Szekeres 1935).
-/

public section

namespace PaperLib.Array
private theorem array_get_eq {α : Type*} {a : Array α} {i j : ℕ} (h : i = j)
    (hi : i < a.size) (hj : j < a.size) : a[i]'hi = a[j]'hj := by subst h; rfl

/-! ## Section 1: Knuth–Morris–Pratt Proper Borders, Prefix Table & Matching -/
section KMP
variable {α : Type*}
/-- `IsPrefixSuffixMatch pat text i q` holds when `q ≤ pat.size`, `q ≤ i ≤ text.size`, and
`pat[0..q) = text[i - q .. i)`. -/
@[expose] def IsPrefixSuffixMatch (pat text : Array α) (i q : ℕ) : Prop :=
  q ≤ pat.size ∧ q ≤ i ∧ i ≤ text.size ∧
    ∀ (j : ℕ), j < q → ∀ (h1 : j < pat.size) (h2 : i - q + j < text.size),
      pat[j] = text[i - q + j]
/-- Definitional unfolding lemma for `IsPrefixSuffixMatch`. -/
theorem isPrefixSuffixMatch_def (pat text : Array α) (i q : ℕ) :
    IsPrefixSuffixMatch pat text i q = (q ≤ pat.size ∧ q ≤ i ∧ i ≤ text.size ∧
      ∀ (j : ℕ), j < q → ∀ (h1 : j < pat.size) (h2 : i - q + j < text.size),
        pat[j] = text[i - q + j]) := rfl
private theorem isPrefixSuffixMatch_zero (pat text : Array α) {i : ℕ} (hi : i ≤ text.size) :
    IsPrefixSuffixMatch pat text i 0 :=
  ⟨Nat.zero_le _, Nat.zero_le _, hi, fun j hj _ _ ↦ (Nat.not_lt_zero j hj).elim⟩
private theorem isPrefixSuffixMatch_getElem {pat text : Array α} {i q : ℕ}
    (h : IsPrefixSuffixMatch pat text i q) {j : ℕ} (hj : j < q) :
    pat[j]'(by have := h.1; omega) =
      text[i - q + j]'(by have := h.2.1; have := h.2.2.1; omega) :=
  h.2.2.2 j hj (by have := h.1; omega) (by have := h.2.1; have := h.2.2.1; omega)
private theorem isPrefixSuffixMatch_succ_iff {pat text : Array α} {i d : ℕ} (hi : i < text.size) :
    IsPrefixSuffixMatch pat text (i + 1) d ↔ d = 0 ∨ ∃ q, d = q + 1 ∧ q < pat.size ∧
        IsPrefixSuffixMatch pat text i q ∧ ∃ (hq : q < pat.size), pat[q] = text[i] := by
  constructor
  · intro h; cases d with
    | zero => exact Or.inl rfl
    | succ q =>
      have := h.1; have := h.2.1
      exact Or.inr ⟨q, rfl, by omega, ⟨by omega, by omega, by omega, fun j hj _ _ ↦
        (isPrefixSuffixMatch_getElem h (by omega)).trans
          (array_get_eq (by omega) (by omega) (by omega))⟩,
        by omega, (isPrefixSuffixMatch_getElem h (by omega)).trans
          (array_get_eq (by omega) (by omega) hi)⟩
  · rintro (rfl | ⟨q, rfl, _, hq, _, heq⟩)
    · exact isPrefixSuffixMatch_zero pat text (by omega)
    · have := hq.2.1; refine ⟨by omega, by omega, by omega, fun j hj _ _ ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
      · exact (isPrefixSuffixMatch_getElem hq hjlt).trans
          (array_get_eq (by omega) (by omega) (by omega))
      · exact heq.trans (array_get_eq (by omega) hi (by omega))
/-- `IsBorder pat k b` holds when `k ≤ pat.size`, `b < k`, and `pat[0..b) = pat[k - b .. k)`. -/
@[expose] def IsBorder (pat : Array α) (k b : ℕ) : Prop := k ≤ pat.size ∧ b < k ∧
  ∀ (j : ℕ), j < b → ∀ (h1 : j < pat.size) (h2 : k - b + j < pat.size),
    pat[j] = pat[k - b + j]
/-- Definitional unfolding lemma for `IsBorder`. -/
theorem isBorder_def (pat : Array α) (k b : ℕ) : IsBorder pat k b = (k ≤ pat.size ∧ b < k ∧
    ∀ (j : ℕ), j < b → ∀ (h1 : j < pat.size) (h2 : k - b + j < pat.size),
      pat[j] = pat[k - b + j]) := rfl
/-- Characterization of `IsBorder pat k b`. -/
theorem isBorder_iff {pat : Array α} {k b : ℕ} : IsBorder pat k b ↔ k ≤ pat.size ∧ b < k ∧
    ∀ (j : ℕ), j < b → ∀ (h1 : j < pat.size) (h2 : k - b + j < pat.size),
      pat[j] = pat[k - b + j] := Iff.rfl
/-- A proper border of `pat[0..k)` requires `k ≤ pat.size`. -/
theorem IsBorder.le_size {pat : Array α} {k b : ℕ} (h : IsBorder pat k b) : k ≤ pat.size := h.1
/-- A proper border of `pat[0..k)` satisfies `b < k`. -/
theorem IsBorder.lt {pat : Array α} {k b : ℕ} (h : IsBorder pat k b) : b < k := h.2.1
/-- Element equality along a proper border `IsBorder pat k b`. -/
theorem IsBorder.getElem_eq {pat : Array α} {k b : ℕ} (h : IsBorder pat k b) {j : ℕ}
    (hj : j < b) : pat[j]'(by have := h.1; have := h.2.1; omega) =
      pat[k - b + j]'(by have := h.1; have := h.2.1; omega) :=
  h.2.2 j hj (by have := h.1; have := h.2.1; omega) (by have := h.1; have := h.2.1; omega)
private theorem isBorder_iff_match {pat : Array α} {k b : ℕ} :
    IsBorder pat k b ↔ b < k ∧ IsPrefixSuffixMatch pat pat k b :=
  ⟨fun h ↦ ⟨h.2.1, Nat.le_trans (Nat.le_of_lt h.2.1) h.1, Nat.le_of_lt h.2.1, h.1, h.2.2⟩,
   fun ⟨hlt, _, _, hk, heq⟩ ↦ ⟨hk, hlt, heq⟩⟩
/-- The empty prefix `pat[0..0)` has no proper border. -/
@[simp] theorem isBorder_zero_left (pat : Array α) (b : ℕ) : ¬ IsBorder pat 0 b :=
  fun h ↦ by have := h.lt; omega
/-- Zero is a proper border of any nonempty prefix `pat[0..k)` with `k ≤ pat.size`. -/
@[simp] theorem isBorder_zero_right {pat : Array α} {k : ℕ} (hk0 : 0 < k) (hk : k ≤ pat.size) :
    IsBorder pat k 0 := ⟨hk, hk0, fun j hj _ _ ↦ (Nat.not_lt_zero j hj).elim⟩
private theorem isPrefixSuffixMatch_trans_border {pat text : Array α} {i q b : ℕ}
    (hq : IsPrefixSuffixMatch pat text i q) (hb : IsBorder pat q b) :
    IsPrefixSuffixMatch pat text i b := by
  have := hq.1; have := hq.2.1; have := hb.lt
  exact ⟨by omega, by omega, hq.2.2.1, fun j hj _ _ ↦ (hb.getElem_eq hj).trans
    ((isPrefixSuffixMatch_getElem hq (j := q - b + j) (by omega)).trans
      (array_get_eq (by omega) (by omega) (by omega)))⟩
private theorem isBorder_of_isPrefixSuffixMatch_lt {pat text : Array α} {i q₁ q₂ : ℕ}
    (h₁ : IsPrefixSuffixMatch pat text i q₁) (h₂ : IsPrefixSuffixMatch pat text i q₂)
    (hlt : q₂ < q₁) : IsBorder pat q₁ q₂ := by
  have := h₁.2.1; have := h₁.2.2.1
  exact ⟨h₁.1, hlt, fun j hj _ _ ↦ (isPrefixSuffixMatch_getElem h₂ hj).trans
    ((isPrefixSuffixMatch_getElem h₁ (j := q₁ - q₂ + j) (by omega)).trans
      (array_get_eq (by omega) (by omega) (by omega))).symm⟩
/-- Transitivity of proper borders: a proper border of a proper border is a proper border. -/
theorem IsBorder.trans {pat : Array α} {k b₁ b₂ : ℕ}
    (h₁ : IsBorder pat k b₁) (h₂ : IsBorder pat b₁ b₂) : IsBorder pat k b₂ :=
  isBorder_iff_match.mpr ⟨Nat.lt_trans h₂.lt h₁.lt,
    isPrefixSuffixMatch_trans_border (isBorder_iff_match.mp h₁).2 h₂⟩
/-- Any strictly smaller proper border `b₂ < b₁` of `pat[0..k)` is a border of `pat[0..b₁)`. -/
theorem isBorder_of_lt {pat : Array α} {k b₁ b₂ : ℕ}
    (h₁ : IsBorder pat k b₁) (h₂ : IsBorder pat k b₂) (hlt : b₂ < b₁) : IsBorder pat b₁ b₂ :=
  isBorder_of_isPrefixSuffixMatch_lt (isBorder_iff_match.mp h₁).2 (isBorder_iff_match.mp h₂).2 hlt
/-- Inductive characterization of positive proper borders of `pat[0..i + 1)`. -/
theorem isBorder_succ_succ_iff {pat : Array α} {i b : ℕ} (hi : i < pat.size) :
    IsBorder pat (i + 1) (b + 1) ↔ IsBorder pat i b ∧ ∃ (hb : b < pat.size), pat[b] = pat[i] := by
  rw [isBorder_iff_match, isPrefixSuffixMatch_succ_iff hi]; constructor
  · rintro ⟨_, h0 | ⟨q, hq_eq, _, hm, hq_lt, heq⟩⟩; · omega
    · obtain rfl : b = q := (by omega); exact ⟨isBorder_iff_match.mpr ⟨by omega, hm⟩, hq_lt, heq⟩
  · rintro ⟨hb, hlt, heq⟩
    exact ⟨Nat.succ_lt_succ hb.lt, Or.inr ⟨b, rfl, hlt, (isBorder_iff_match.mp hb).2, hlt, heq⟩⟩
/-- Complete characterization of proper borders of `pat[0..i + 1)`. -/
theorem isBorder_succ_iff {pat : Array α} {i d : ℕ} (hi : i < pat.size) : IsBorder pat (i + 1) d ↔
    d = 0 ∨ ∃ b, d = b + 1 ∧ IsBorder pat i b ∧ ∃ (hb : b < pat.size), pat[b] = pat[i] := by
  cases d with
  | zero => simp [isBorder_zero_right (by omega : 0 < i + 1) (by omega : i + 1 ≤ pat.size)]
  | succ b => rw [isBorder_succ_succ_iff hi]; simp
/-- Maximal proper border length of `pat[0..k)` (`0` when `k = 0` or `k > pat.size`). -/
@[expose] noncomputable def maxBorderLen (pat : Array α) (k : ℕ) : ℕ :=
  sSup {b : ℕ | IsBorder pat k b}
/-- Definitional unfolding lemma for `maxBorderLen`. -/
theorem maxBorderLen_def (pat : Array α) (k : ℕ) :
    maxBorderLen pat k = sSup {b : ℕ | IsBorder pat k b} := rfl
/-- The maximal proper border length of the empty prefix is `0`. -/
@[simp] theorem maxBorderLen_zero (pat : Array α) : maxBorderLen pat 0 = 0 := by simp [maxBorderLen]
private theorem bddAbove_isBorder (pat : Array α) (k : ℕ) :
    BddAbove {b : ℕ | IsBorder pat k b} := ⟨k, fun _ hb ↦ Nat.le_of_lt hb.lt⟩
/-- For `0 < k ≤ pat.size`, `maxBorderLen pat k` is a proper border of `pat[0..k)`. -/
theorem isBorder_maxBorderLen {pat : Array α} {k : ℕ} (hk0 : 0 < k) (hk : k ≤ pat.size) :
    IsBorder pat k (maxBorderLen pat k) :=
  Nat.sSup_mem ⟨0, isBorder_zero_right hk0 hk⟩ (bddAbove_isBorder pat k)
/-- Every proper border length of `pat[0..k)` is at most `maxBorderLen pat k`. -/
theorem le_maxBorderLen {pat : Array α} {k b : ℕ} (hb : IsBorder pat k b) :
    b ≤ maxBorderLen pat k := le_csSup (bddAbove_isBorder pat k) hb
/-- For `0 < k`, `maxBorderLen pat k < k`. -/
theorem maxBorderLen_lt {pat : Array α} {k : ℕ} (hk0 : 0 < k) : maxBorderLen pat k < k := by
  by_cases hk : k ≤ pat.size
  · exact (isBorder_maxBorderLen hk0 hk).lt
  · have hemp : {b : ℕ | IsBorder pat k b} = ∅ := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hb ↦ hk hb.le_size
    rw [maxBorderLen, hemp, csSup_empty]; exact hk0
/-- Characterization of `maxBorderLen pat k = b` for `0 < k ≤ pat.size`. -/
theorem maxBorderLen_eq_iff {pat : Array α} {k b : ℕ} (hk0 : 0 < k) (hk : k ≤ pat.size) :
    maxBorderLen pat k = b ↔ IsBorder pat k b ∧ ∀ c, IsBorder pat k c → c ≤ b :=
  ⟨by rintro rfl; exact ⟨isBorder_maxBorderLen hk0 hk, fun _ hc ↦ le_maxBorderLen hc⟩,
   fun ⟨hb, hmax⟩ ↦ le_antisymm (hmax _ (isBorder_maxBorderLen hk0 hk)) (le_maxBorderLen hb)⟩
private def kmpFallbackAux [DecidableEq α] (pat : Array α) (pi : Array ℕ) (x : α)
    (k : ℕ) (hk : k ≤ pat.size) (hpi : k ≤ pi.size) : ℕ → ℕ → ℕ × ℕ
  | 0, b => if _hb : b < k then if pat[b]'(by omega) = x then (b + 1, 1) else (0, 1) else (0, 1)
  | fuel + 1, b =>
    if _hb : b < k then if pat[b]'(by omega) = x then (b + 1, 1)
      else if _hb0 : 0 < b then
        let p := kmpFallbackAux pat pi x k hk hpi fuel (pi[b - 1]'(by omega)); (p.1, p.2 + 1)
      else (0, 1)
    else (0, 1)
private theorem kmpFallbackAux_bound [DecidableEq α] (pat : Array α) (pi : Array ℕ) (x : α)
    (k : ℕ) (hk : k ≤ pat.size) (hpi : k ≤ pi.size)
    (hpi_lt : ∀ (j : ℕ) (_hj : j < k), pi[j]'(by omega) ≤ j) (fuel b : ℕ) :
    (kmpFallbackAux pat pi x k hk hpi fuel b).1 ≤ k ∧
      (kmpFallbackAux pat pi x k hk hpi fuel b).1 +
        (kmpFallbackAux pat pi x k hk hpi fuel b).2 ≤ b + 2 := by
  induction fuel generalizing b with
  | zero => rw [kmpFallbackAux]; split_ifs <;> omega
  | succ fuel ih =>
    rw [kmpFallbackAux]; by_cases hb : b < k <;> simp only [hb, ↓reduceDIte]
    · by_cases heq : pat[b]'(by omega) = x <;> simp only [heq, ↓reduceIte]
      · omega
      · by_cases hb0 : 0 < b <;> simp only [hb0, ↓reduceDIte]
        · have ih' := ih (pi[b - 1]'(by omega)); have hlt := hpi_lt (b - 1) (by omega); omega
        · omega
    · omega
private theorem kmpFallbackAux_spec [DecidableEq α] (pat text : Array α) (pi : Array ℕ)
    (i : ℕ) (x : α) (k : ℕ) (hk : k ≤ pat.size) (hpi : k ≤ pi.size)
    (hpi_ok : ∀ (j : ℕ) (_hj : j < k), pi[j]'(by omega) = maxBorderLen pat (j + 1))
    (fuel b : ℕ) (hbf : b ≤ fuel) (hb : b < k) (hm : IsPrefixSuffixMatch pat text i b)
    (hmax : ∀ q < k, IsPrefixSuffixMatch pat text i q → (∃ hq : q < pat.size, pat[q] = x) →
      q ≤ b) : let r := (kmpFallbackAux pat pi x k hk hpi fuel b).1
    (r = 0 ∨ ∃ q < k, r = q + 1 ∧ IsPrefixSuffixMatch pat text i q ∧ ∃ hq : q < pat.size,
      pat[q] = x) ∧ (∀ q < k, IsPrefixSuffixMatch pat text i q →
        (∃ hq : q < pat.size, pat[q] = x) → q + 1 ≤ r) := by
  induction fuel generalizing b with
  | zero =>
    obtain rfl : b = 0 := (by omega); rw [kmpFallbackAux]; simp only [hb, ↓reduceDIte]
    by_cases heq : pat[0]'(by omega) = x <;> simp only [heq, ↓reduceIte]
    · exact ⟨Or.inr ⟨0, hb, rfl, hm, by omega, heq⟩,
        fun q h1 h2 h3 ↦ by have := hmax q h1 h2 h3; omega⟩
    · exact ⟨Or.inl trivial, fun q h1 h2 h3 ↦ by
        obtain rfl : q = 0 := (by have := hmax q h1 h2 h3; omega); exact absurd h3.2 heq⟩
  | succ fuel ih =>
    rw [kmpFallbackAux]; simp only [hb, ↓reduceDIte]
    by_cases heq : pat[b]'(by omega) = x <;> simp only [heq, ↓reduceIte]
    · exact ⟨Or.inr ⟨b, hb, rfl, hm, by omega, heq⟩,
        fun q h1 h2 h3 ↦ by have := hmax q h1 h2 h3; omega⟩
    · by_cases hb0 : 0 < b <;> simp only [hb0, ↓reduceDIte]
      · have hpi_eq : pi[b - 1]'(by omega) = maxBorderLen pat b := by
          simpa [Nat.sub_add_cancel hb0] using hpi_ok (b - 1) (by omega)
        have hlt_b : pi[b - 1]'(by omega) < b := by rw [hpi_eq]; exact maxBorderLen_lt hb0
        exact ih (pi[b - 1]'(by omega)) (by omega) (by omega) (by
          rw [hpi_eq]
          exact isPrefixSuffixMatch_trans_border hm (isBorder_maxBorderLen hb0 (by omega)))
          fun q h1 h2 h3 ↦ by
            rcases Nat.lt_or_eq_of_le (hmax q h1 h2 h3) with hqlt | rfl
            · rw [hpi_eq]; exact le_maxBorderLen (isBorder_of_isPrefixSuffixMatch_lt hm h2 hqlt)
            · exact absurd h3.2 heq
      · obtain rfl : b = 0 := (by omega)
        exact ⟨Or.inl trivial, fun q h1 h2 h3 ↦ by
          obtain rfl : q = 0 := (by have := hmax q h1 h2 h3; omega); exact absurd h3.2 heq⟩
private def kmpPrefixTable [DecidableEq α] (pat : Array α) : ℕ → Array ℕ × ℕ
  | 0 => (#[], 0)
  | 1 => if 0 < pat.size then (#[0], 0) else (#[], 0)
  | n + 2 =>
    if _hlt : n + 1 < pat.size then let (pi, cmp) := kmpPrefixTable pat (n + 1)
      if _hsz : pi.size = n + 1 then
        let (s, c) := kmpFallbackAux pat pi pat[n + 1] (n + 1) (by omega) (by omega)
          (pi[n]'(by omega)) (pi[n]'(by omega)); (pi.push s, cmp + c)
      else (#[], 0)
    else (#[], 0)
/-- Computable KMP prefix (failure) table `π` for `pat : Array α`. -/
def kmpPrefixFunction [DecidableEq α] (pat : Array α) : Array ℕ := (kmpPrefixTable pat pat.size).1
/-- Exact number of character comparisons performed while constructing `kmpPrefixFunction pat`. -/
def kmpPrefixComparisons [DecidableEq α] (pat : Array α) : ℕ := (kmpPrefixTable pat pat.size).2
private theorem kmpPrefixTable_spec [DecidableEq α] (pat : Array α) (n : ℕ) (hn : n ≤ pat.size) :
    ∃ (hsz : (kmpPrefixTable pat n).1.size = n), (∀ (j : ℕ) (hj : j < n),
      (kmpPrefixTable pat n).1[j]'(by omega) = maxBorderLen pat (j + 1)) ∧ (n = 0 ∨
        ∃ (hlast : n - 1 < (kmpPrefixTable pat n).1.size),
          (kmpPrefixTable pat n).2 + (kmpPrefixTable pat n).1[n - 1]'hlast ≤ 2 * (n - 1)) := by
  induction n with
  | zero => exact ⟨rfl, fun _ hj ↦ False.elim (by omega), Or.inl rfl⟩
  | succ n ih =>
    cases n with
    | zero =>
      have hpos : 0 < pat.size := hn; have h1 : kmpPrefixTable pat 1 = (#[0], 0) := by
        rw [kmpPrefixTable]; simp [hpos]
      refine ⟨by simp [h1], fun j hj ↦ ?_, Or.inr ⟨by simp [h1], by simp [h1]⟩⟩
      obtain rfl : j = 0 := (by omega); simp only [h1]; change 0 = maxBorderLen pat 1; symm
      exact (maxBorderLen_eq_iff (by omega) hn).mpr
        ⟨isBorder_zero_right (by omega) hn, fun _ hc ↦ by have := hc.lt; omega⟩
    | succ m =>
      obtain ⟨ih_sz, ih_ok, ih_cmp⟩ := ih (by omega); rcases ih_cmp with h0 | ⟨_, hcmp_bd⟩; · omega
      · have hlt : m + 1 < pat.size := hn; rcases hprev : kmpPrefixTable pat (m + 1) with ⟨pi, cmp⟩
        have hpi_sz : pi.size = m + 1 := by simpa [hprev] using ih_sz
        have hpi_ok : ∀ (j : ℕ) (_hj : j < m + 1), pi[j]'(by omega) = maxBorderLen pat (j + 1) :=
          fun j hj ↦ by simpa [hprev] using ih_ok j hj
        have hcmp_bd' : cmp + pi[m]'(by omega) ≤ 2 * m := by
          simpa [hprev, Nat.add_sub_cancel] using hcmp_bd
        have hb_eq : pi[m]'(by omega) = maxBorderLen pat (m + 1) := hpi_ok m (by omega)
        have hb_border : IsBorder pat (m + 1) (pi[m]'(by omega)) := by
          rw [hb_eq]; exact isBorder_maxBorderLen (by omega) (by omega)
        have hstep := kmpFallbackAux_spec pat pat pi (m + 1) pat[m + 1] (m + 1) (by omega)
          (by omega) hpi_ok (pi[m]'(by omega)) (pi[m]'(by omega)) le_rfl hb_border.lt
          (isBorder_iff_match.mp hb_border).2 (fun q hqk hqm _ ↦ by
            rw [hb_eq]; exact le_maxBorderLen (isBorder_iff_match.mpr ⟨hqk, hqm⟩))
        have hbd := (kmpFallbackAux_bound pat pi pat[m + 1] (m + 1) (by omega) (by omega)
          (fun j hj ↦ by rw [hpi_ok j hj]; exact Nat.lt_succ_iff.mp (maxBorderLen_lt (by omega)))
          (pi[m]'(by omega)) (pi[m]'(by omega))).2
        rcases hstep_eq : kmpFallbackAux pat pi pat[m + 1] (m + 1) (by omega) (by omega)
            (pi[m]'(by omega)) (pi[m]'(by omega)) with ⟨s, c⟩
        have htbl : kmpPrefixTable pat (m + 2) = (pi.push s, cmp + c) := by
          rw [kmpPrefixTable]; simp only [hlt, hprev, hpi_sz, ↓reduceDIte, hstep_eq]
        rw [hstep_eq] at hstep hbd; dsimp only at hstep hbd
        have hs_eq : s = maxBorderLen pat (m + 2) := by
          symm; rw [maxBorderLen_eq_iff (by omega) (by omega)]; refine ⟨?_, fun d hd ↦ ?_⟩
          · rcases hstep.1 with rfl | ⟨q, hq, rfl, hqm, _, heq⟩
            · exact isBorder_zero_right (by omega) (by omega)
            · exact (isBorder_succ_succ_iff hlt).mpr ⟨isBorder_iff_match.mpr ⟨hq, hqm⟩, by omega,
                heq⟩
          · rcases (isBorder_succ_iff hlt).mp hd with rfl | ⟨q, rfl, hqb, _, heq⟩
            · exact Nat.zero_le _
            · exact hstep.2 q hqb.lt (isBorder_iff_match.mp hqb).2 ⟨by omega, heq⟩
        have hsz2 : (kmpPrefixTable pat (m + 2)).1.size = m + 2 := by simp [htbl, hpi_sz]
        refine ⟨hsz2, fun j hj ↦ ?_, Or.inr ⟨by rw [hsz2]; omega, ?_⟩⟩
        · simp only [htbl]; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
          · simp only [Array.getElem_push_lt (by omega : j < pi.size)]; exact hpi_ok j hjlt
          · rw [Array.getElem_push]; simp only [hpi_sz, lt_self_iff_false, ↓reduceDIte]; exact hs_eq
        · have hlast : (pi.push s)[m + 1]'(by simp [hpi_sz]) = s := by
            rw [Array.getElem_push]; simp only [hpi_sz, lt_self_iff_false, ↓reduceDIte]
          simp only [htbl, Nat.add_sub_cancel]; rw [hlast]; omega
/-- Length of `kmpPrefixFunction pat`. -/
@[simp] theorem kmpPrefixFunction_size [DecidableEq α] (pat : Array α) :
    (kmpPrefixFunction pat).size = pat.size := (kmpPrefixTable_spec pat pat.size le_rfl).1
/-- **KMP Prefix Function Correctness**: `(kmpPrefixFunction pat)[i] = maxBorderLen pat (i + 1)`. -/
theorem kmpPrefixFunction_borderMaximal [DecidableEq α] (pat : Array α) :
    (kmpPrefixFunction pat).size = pat.size ∧ ∀ (i : ℕ) (hi : i < pat.size),
      (kmpPrefixFunction pat)[i]'(by rw [kmpPrefixFunction_size]; exact hi) =
        maxBorderLen pat (i + 1) :=
  ⟨kmpPrefixFunction_size pat, (kmpPrefixTable_spec pat pat.size le_rfl).2.1⟩
/-- Preprocessing `pat` with `kmpPrefixFunction` performs at most `2 * pat.size` comparisons. -/
theorem kmpPrefixComparisons_le [DecidableEq α] (pat : Array α) :
    kmpPrefixComparisons pat ≤ 2 * pat.size := by
  rcases (kmpPrefixTable_spec pat pat.size le_rfl).2.2 with h0 | ⟨_, hbd⟩
  · unfold kmpPrefixComparisons; rw [h0]; exact Nat.zero_le _
  · unfold kmpPrefixComparisons; omega
private def kmpSearchTable [DecidableEq α] (pat text : Array α) (pi : Array ℕ)
    (_hpat : 0 < pat.size) (hpi : pi.size = pat.size) : ℕ → ℕ × Array ℕ × ℕ
  | 0 => (0, #[], 0)
  | n + 1 =>
    if _hn : n < text.size then let (st, acc, cmp) := kmpSearchTable pat text pi _hpat hpi n
      if _hs : st < pat.size then
        let (s, c) := kmpFallbackAux pat pi text[n] pat.size le_rfl (by omega) st st
        if s = pat.size then (pi[pat.size - 1]'(by omega), acc.push (n + 1 - pat.size), cmp + c)
        else (s, acc, cmp + c)
      else (0, acc, cmp)
    else (0, #[], 0)
/-- Computable KMP pattern search returning all starting indices `pos` in `text`. -/
def kmpMatchPositions [DecidableEq α] (pat text : Array α) : Array ℕ := if h : 0 < pat.size then
    (kmpSearchTable pat text (kmpPrefixFunction pat) h (kmpPrefixFunction_size pat) text.size).2.1
  else Array.range (text.size + 1)
/-- Exact number of character comparisons performed during the KMP scan of `text`. -/
def kmpSearchComparisons [DecidableEq α] (pat text : Array α) : ℕ := if h : 0 < pat.size then
    (kmpSearchTable pat text (kmpPrefixFunction pat) h (kmpPrefixFunction_size pat) text.size).2.2
  else 0
private theorem kmpSearchTable_spec [DecidableEq α] (pat text : Array α) (pi : Array ℕ)
    (hpat : 0 < pat.size) (hpi : pi.size = pat.size)
    (hpi_ok : ∀ (j : ℕ) (_hj : j < pat.size), pi[j]'(by omega) = maxBorderLen pat (j + 1))
    (n : ℕ) (hn : n ≤ text.size) : let res := kmpSearchTable pat text pi hpat hpi n
    res.1 < pat.size ∧ IsPrefixSuffixMatch pat text n res.1 ∧
      (∀ q < pat.size, IsPrefixSuffixMatch pat text n q → q ≤ res.1) ∧
      (∀ pos : ℕ, pos ∈ res.2.1.toList ↔ pos + pat.size ≤ n ∧
        ∀ (j : ℕ) (hj : j < pat.size) (_hpos : pos + j < text.size), pat[j] = text[pos + j]) ∧
      res.1 + res.2.2 ≤ 2 * n := by
  induction n with
  | zero =>
    rw [kmpSearchTable]; dsimp only
    exact ⟨hpat, isPrefixSuffixMatch_zero pat text (Nat.zero_le _),
      fun q _ hq ↦ by have := hq.2.1; omega,
      fun _ ↦ by simp only [List.not_mem_nil, false_iff, not_and]; intro h; omega, by omega⟩
  | succ n ih =>
    obtain ⟨ih_hs, ih_match, ih_max, ih_acc, ih_cmp⟩ := ih (by omega)
    rcases hprev : kmpSearchTable pat text pi hpat hpi n with ⟨st, acc, cmp⟩
    rw [hprev] at ih_hs ih_match ih_max ih_acc ih_cmp
    dsimp only at ih_hs ih_match ih_max ih_acc ih_cmp
    have hlt : n < text.size := hn; rw [kmpSearchTable]; simp only [hlt, ↓reduceDIte, hprev, ih_hs]
    have hstep := kmpFallbackAux_spec pat text pi n text[n] pat.size le_rfl (by omega) hpi_ok st st
      le_rfl ih_hs ih_match (fun q hq hqm _ ↦ ih_max q hq hqm)
    have hbd := kmpFallbackAux_bound pat pi text[n] pat.size le_rfl (by omega)
      (fun j hj ↦ by rw [hpi_ok j hj]; exact Nat.lt_succ_iff.mp (maxBorderLen_lt (by omega))) st st
    rcases hs_eq : kmpFallbackAux pat pi text[n] pat.size le_rfl (by omega) st st with ⟨s, c⟩
    rw [hs_eq] at hstep hbd; dsimp only at hstep hbd ⊢
    have hs_match : IsPrefixSuffixMatch pat text (n + 1) s := by
      rcases hstep.1 with rfl | ⟨q, hq, rfl, hqm, _, heq⟩
      · exact isPrefixSuffixMatch_zero pat text (by omega)
      · exact (isPrefixSuffixMatch_succ_iff hlt).mpr (Or.inr ⟨q, rfl, hq, hqm, hq, heq⟩)
    have hs_max : ∀ d ≤ pat.size, IsPrefixSuffixMatch pat text (n + 1) d → d ≤ s := by
      intro d _ hd; rcases (isPrefixSuffixMatch_succ_iff hlt).mp hd with rfl | ⟨q, rfl, hq, hqm,
        hqe⟩
      · exact Nat.zero_le _
      · exact hstep.2 q hq hqm hqe
    by_cases hfull : s = pat.size <;> simp only [hfull, ↓reduceIte]
    · have hst_eq : pi[pat.size - 1]'(by omega) = maxBorderLen pat pat.size := by
        simpa [Nat.sub_add_cancel hpat] using hpi_ok (pat.size - 1) (by omega)
      have hfull_m : IsPrefixSuffixMatch pat text (n + 1) pat.size := by
        simpa [hfull] using hs_match
      refine ⟨by rw [hst_eq]; exact maxBorderLen_lt hpat,
        by rw [hst_eq]
           exact isPrefixSuffixMatch_trans_border hfull_m (isBorder_maxBorderLen hpat le_rfl),
        fun q hq hqm ↦ by
          rw [hst_eq]; exact le_maxBorderLen (isBorder_of_isPrefixSuffixMatch_lt hfull_m hqm hq),
        fun pos ↦ ?_, by have := @maxBorderLen_lt α pat pat.size hpat; omega⟩
      simp only [Array.toList_push, List.mem_append, List.mem_singleton, ih_acc pos]
      refine ⟨?_, fun ⟨hle, hm⟩ ↦ ?_⟩
      · rintro (⟨hle, hm⟩ | rfl)
        · exact ⟨by omega, hm⟩
        · exact ⟨by have := hfull_m.2.1; omega, fun j hj _ ↦ isPrefixSuffixMatch_getElem hfull_m hj⟩
      · exact (Nat.lt_or_eq_of_le hle).elim (fun _ ↦ Or.inl ⟨by omega, hm⟩)
          (fun _ ↦ Or.inr (by omega))
    · refine ⟨by omega, hs_match, fun q hq hqm ↦ hs_max q (by omega) hqm, fun pos ↦ ?_, by omega⟩
      rw [ih_acc pos]; refine ⟨fun ⟨_hle, hm⟩ ↦ ⟨by omega, hm⟩, fun ⟨hle, hm⟩ ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hle with _ | _; · exact ⟨by omega, hm⟩
      · exact absurd (hs_max pat.size le_rfl ⟨le_rfl, by omega, by omega, fun j hj _ _ ↦ by
          simp only [show n + 1 - pat.size + j = pos + j by omega]; exact hm j hj (by omega)⟩)
          (by omega)
/-- **KMP Search Soundness and Completeness**: `pos ∈ (kmpMatchPositions pat text).toList` iff
`pos + pat.size ≤ text.size` and `pat[j] = text[pos + j]` for every `j < pat.size`. -/
theorem kmpMatchPositions_sound_complete [DecidableEq α] (pat text : Array α) (pos : ℕ) :
    pos ∈ (kmpMatchPositions pat text).toList ↔ pos + pat.size ≤ text.size ∧
      ∀ (j : ℕ) (hj : j < pat.size) (hpos : pos + j < text.size), pat[j] = text[pos + j] := by
  unfold kmpMatchPositions; by_cases h : 0 < pat.size <;> simp only [h, ↓reduceDIte]
  · exact (kmpSearchTable_spec pat text (kmpPrefixFunction pat) h
      (kmpPrefixFunction_size pat) (kmpPrefixFunction_borderMaximal pat).2 text.size le_rfl).2.2.2.1
      pos
  · have _hp0 : pat.size = 0 := (by omega)
    simp only [Array.toList_range, List.mem_range, Nat.lt_succ_iff]
    exact ⟨fun _hle ↦ ⟨by omega, fun j hj _ ↦ False.elim (by omega)⟩, fun ⟨_hle, _⟩ ↦ by omega⟩
/-- Scanning `text` with `kmpMatchPositions` performs at most `2 * text.size` comparisons. -/
theorem kmpSearchComparisons_le [DecidableEq α] (pat text : Array α) :
    kmpSearchComparisons pat text ≤ 2 * text.size := by
  unfold kmpSearchComparisons; by_cases h : 0 < pat.size <;> simp only [h, ↓reduceDIte]
  · have hbd := (kmpSearchTable_spec pat text (kmpPrefixFunction pat) h
      (kmpPrefixFunction_size pat) (kmpPrefixFunction_borderMaximal pat).2 text.size le_rfl).2.2.2.2
    omega
  · exact Nat.zero_le _
/-- **Sharp Amortized KMP Comparison Bound**: prefix preprocessing performs at most `2 * pat.size`
comparisons and text scanning performs at most `2 * text.size` comparisons. -/
theorem kmpComparisonCount_le_two_mul [DecidableEq α] (pat text : Array α) :
    kmpPrefixComparisons pat ≤ 2 * pat.size ∧ kmpSearchComparisons pat text ≤ 2 * text.size :=
  ⟨kmpPrefixComparisons_le pat, kmpSearchComparisons_le pat text⟩

end KMP

/-! ## Section 2: Gusfield's `Z`-Array Longest Common Prefix & Minimal Period -/
section ZFunction
variable {α : Type*}
private def lcpCountAux [DecidableEq α] (a : Array α) (i j : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, k => (k, 0)
  | fuel + 1, k => if _h : i + k < a.size ∧ j + k < a.size then if a[i + k] = a[j + k] then
      let p := lcpCountAux a i j fuel (k + 1); (p.1, p.2 + 1) else (k, 1) else (k, 0)
/-- Length of the longest common prefix of suffixes `a[i..]` and `a[j..]` (`0` out of bounds). -/
def arrayLcp [DecidableEq α] (a : Array α) (i j : ℕ) : ℕ := (lcpCountAux a i j a.size 0).1
private theorem lcpCountAux_bound [DecidableEq α] (a : Array α) (i j fuel k : ℕ)
    (hik : i + k ≤ a.size) (hjk : j + k ≤ a.size) :
    k ≤ (lcpCountAux a i j fuel k).1 ∧ i + (lcpCountAux a i j fuel k).1 ≤ a.size ∧
      j + (lcpCountAux a i j fuel k).1 ≤ a.size ∧
      k + (lcpCountAux a i j fuel k).2 ≤ (lcpCountAux a i j fuel k).1 + 1 := by
  induction fuel generalizing k with
  | zero => rw [lcpCountAux]; exact ⟨le_rfl, hik, hjk, by omega⟩
  | succ fuel ih =>
    rw [lcpCountAux]; split_ifs
    · have ih' := ih (k + 1) (by omega) (by omega)
      rcases hrec : lcpCountAux a i j fuel (k + 1) with ⟨res, c⟩
      rw [hrec] at ih'; dsimp only at ih' ⊢; omega
    · exact ⟨le_rfl, hik, hjk, by omega⟩
    · exact ⟨le_rfl, hik, hjk, by omega⟩
private theorem le_lcpCountAux_iff [DecidableEq α] (a : Array α) (i j fuel k m : ℕ)
    (hfuel : a.size ≤ i + k + fuel ∨ a.size ≤ j + k + fuel) (hkm : k ≤ m)
    (hik : i + k ≤ a.size) (hjk : j + k ≤ a.size) (hpre : ∀ (t : ℕ) (_ht : t < k)
      (_h1 : i + t < a.size) (_h2 : j + t < a.size), a[i + t] = a[j + t]) :
    m ≤ (lcpCountAux a i j fuel k).1 ↔ i + m ≤ a.size ∧ j + m ≤ a.size ∧ ∀ (t : ℕ) (_ht : t < m)
      (_h1 : i + t < a.size) (_h2 : j + t < a.size), a[i + t] = a[j + t] := by
  induction fuel generalizing k with
  | zero => rw [lcpCountAux]; exact ⟨fun _ ↦ by obtain rfl : k = m := (by omega); exact ⟨hik, hjk,
      hpre⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
  | succ fuel ih =>
    rw [lcpCountAux]; split_ifs with hlt heq
    · rcases Nat.eq_or_lt_of_le hkm with rfl | _
      · exact ⟨fun _ ↦ ⟨hik, hjk, hpre⟩,
          fun _ ↦ (lcpCountAux_bound a i j (fuel + 1) k hik hjk).1.trans
            (by rw [lcpCountAux]; simp [hlt, heq])⟩
      · exact ih (k + 1) (by omega) (by omega) (by omega) (by omega) fun t ht h1 h2 ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with htlt | rfl; exacts [hpre t htlt h1 h2, heq]
    · exact ⟨fun _ ↦ by obtain rfl : k = m := (by omega); exact ⟨hik, hjk, hpre⟩,
        fun ⟨_, _, hall⟩ ↦ by by_contra; exact heq (hall k (by omega) hlt.1 hlt.2)⟩
    · exact ⟨fun _ ↦ by obtain rfl : k = m := (by omega); exact ⟨hik, hjk, hpre⟩,
        fun ⟨_, _, _⟩ ↦ by omega⟩
/-- Characterization of `m ≤ arrayLcp a i j`. -/
theorem le_arrayLcp_iff [DecidableEq α] {a : Array α} {i j m : ℕ} :
    m ≤ arrayLcp a i j ↔ m = 0 ∨ (i + m ≤ a.size ∧ j + m ≤ a.size ∧
      ∀ (t : ℕ), t < m → ∀ (h1 : i + t < a.size) (h2 : j + t < a.size),
        a[i + t] = a[j + t]) := by
  unfold arrayLcp; cases m with
  | zero => simp
  | succ m' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
    by_cases hij : i ≤ a.size ∧ j ≤ a.size
    · exact le_lcpCountAux_iff a i j a.size 0 (m' + 1) (Or.inl (by omega)) (Nat.zero_le _)
        hij.1 hij.2 (fun t ht _ _ ↦ (Nat.not_lt_zero t ht).elim)
    · have hle : (lcpCountAux a i j a.size 0).1 = 0 := by cases a.size with
        | zero => simp [lcpCountAux]
        | succ _ => rw [lcpCountAux]; split_ifs <;> omega
      exact ⟨fun _ ↦ by omega, fun ⟨_, _, _⟩ ↦ by omega⟩
/-- Characterization of `m ≤ arrayLcp a i j` when `i ≤ a.size` and `j ≤ a.size`. -/
theorem le_arrayLcp_iff_of_le [DecidableEq α] {a : Array α} {i j m : ℕ}
    (hi : i ≤ a.size) (hj : j ≤ a.size) : m ≤ arrayLcp a i j ↔ i + m ≤ a.size ∧ j + m ≤ a.size ∧
      ∀ (t : ℕ), t < m → ∀ (h1 : i + t < a.size) (h2 : j + t < a.size),
        a[i + t] = a[j + t] := by
  rw [le_arrayLcp_iff]
  exact ⟨by rintro (rfl | h); exacts [⟨hi, hj, fun t ht _ _ ↦ (Nat.not_lt_zero t ht).elim⟩, h],
    Or.inr⟩
/-- Upper bound `arrayLcp a i j ≤ a.size - i`. -/
theorem arrayLcp_le_left [DecidableEq α] (a : Array α) (i j : ℕ) : arrayLcp a i j ≤ a.size - i := by
  rcases le_arrayLcp_iff.mp (le_refl (arrayLcp a i j)) with h0 | ⟨h1, _, _⟩ <;> omega
/-- Upper bound `arrayLcp a i j ≤ a.size - j`. -/
theorem arrayLcp_le_right [DecidableEq α] (a : Array α) (i j : ℕ) :
    arrayLcp a i j ≤ a.size - j := by
  rcases le_arrayLcp_iff.mp (le_refl (arrayLcp a i j)) with h0 | ⟨_, h2, _⟩ <;> omega
/-- Elements at matching offsets `t < arrayLcp a i j` agree. -/
theorem getElem_add_arrayLcp_eq [DecidableEq α] {a : Array α} {i j t : ℕ}
    (ht : t < arrayLcp a i j) : a[i + t]'(by have := arrayLcp_le_left a i j; omega) =
      a[j + t]'(by have := arrayLcp_le_right a i j; omega) := by
  rcases le_arrayLcp_iff.mp (le_refl (arrayLcp a i j)) with h0 | ⟨_, _, hall⟩
  · omega
  · exact hall t ht _ _
/-- Elements immediately past the longest common prefix differ when both indices are in bounds. -/
theorem getElem_add_arrayLcp_ne [DecidableEq α] {a : Array α} {i j : ℕ}
    (hi : i + arrayLcp a i j < a.size) (hj : j + arrayLcp a i j < a.size) :
    a[i + arrayLcp a i j] ≠ a[j + arrayLcp a i j] := by
  intro heq; have hle : arrayLcp a i j + 1 ≤ arrayLcp a i j := by
    rw [le_arrayLcp_iff]; refine Or.inr ⟨by omega, by omega, fun t ht _ _ ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with htlt | rfl; exacts [getElem_add_arrayLcp_eq htlt,
      heq]
  omega
/-- The longest common prefix of a suffix `a[i..]` with itself has length `a.size - i`. -/
@[simp] theorem arrayLcp_self [DecidableEq α] (a : Array α) {i : ℕ} (hi : i ≤ a.size) :
    arrayLcp a i i = a.size - i := le_antisymm (arrayLcp_le_left a i i)
    ((le_arrayLcp_iff_of_le hi hi).mpr ⟨by omega, by omega, fun _ _ _ _ ↦ rfl⟩)
private theorem eq_arrayLcp_of_ge [DecidableEq α] {a : Array α} {i L : ℕ} (hge : L ≤ arrayLcp a 0 i)
    (hstop : i + L = a.size ∨ ∃ (h1 : L < a.size) (h2 : i + L < a.size), a[L] ≠ a[i + L]) :
    arrayLcp a 0 i = L := by
  by_contra hne; rcases le_arrayLcp_iff.mp (by omega : L + 1 ≤ arrayLcp a 0 i) with h0 | ⟨_, _,
    hall⟩
  · omega
  · rcases hstop with heq | ⟨h1, h2', hne_el⟩; · omega
    · exact hne_el (by simpa using hall L (by omega) (by simpa using h1) h2')
private theorem zExtend_step [DecidableEq α] (a : Array α) (i startLen : ℕ)
    (hstart : i + startLen ≤ a.size) (hpre : ∀ (t : ℕ) (_ht : t < startLen) (_h1 : t < a.size)
      (_h2 : i + t < a.size), a[t] = a[i + t]) :
    let ext := lcpCountAux a 0 i (a.size - i) startLen
    ext.1 = arrayLcp a 0 i ∧ startLen ≤ ext.1 ∧ ext.1 ≤ a.size ∧
      i + ext.1 ≤ a.size ∧ startLen + ext.2 ≤ ext.1 + 1 := by
  have hbd := lcpCountAux_bound a 0 i (a.size - i) startLen (by omega) hstart
  have heq : (lcpCountAux a 0 i (a.size - i) startLen).1 = arrayLcp a 0 i := by
    apply le_antisymm
    · rw [le_arrayLcp_iff_of_le (Nat.zero_le _) (by omega)]
      exact (le_lcpCountAux_iff a 0 i (a.size - i) startLen _ (Or.inr (by omega)) hbd.1 (by omega)
        hstart (fun t ht h1 h2 ↦ by simpa using hpre t ht (by simpa using h1) h2)).mp le_rfl
    · refine (le_lcpCountAux_iff a 0 i (a.size - i) startLen _ (Or.inr (by omega)) ?_ (by omega)
        hstart (fun t ht h1 h2 ↦ by simpa using hpre t ht (by simpa using h1) h2)).mpr ?_
      · exact (le_arrayLcp_iff_of_le (Nat.zero_le _) (by omega)).mpr ⟨by omega, hstart,
          fun t ht h1 h2 ↦ by simpa using hpre t ht (by simpa using h1) h2⟩
      · have := arrayLcp_le_left a 0 i; have := arrayLcp_le_right a 0 i
        exact ⟨by omega, by omega, fun t ht _ _ ↦ getElem_add_arrayLcp_eq ht⟩
  exact ⟨heq, hbd.1, by omega, hbd.2.2.1, hbd.2.2.2⟩
private structure ZState where (z : Array ℕ) (l r cmp : ℕ)
private def zStep [DecidableEq α] (a : Array α) (i : ℕ) (z : Array ℕ) (l r cmp : ℕ) : ZState :=
  if _hir : i < r then if _hil : i - l < z.size then let zk := z[i - l]
      if zk < r - i then ⟨z.push zk, l, r, cmp⟩
      else let (len, c) := lcpCountAux a 0 i (a.size - i) (r - i)
           ⟨z.push len, i, i + len, cmp + c⟩
    else ⟨#[], 0, 0, 0⟩
  else let (len, c) := lcpCountAux a 0 i (a.size - i) 0
       if 0 < len then ⟨z.push len, i, i + len, cmp + c⟩ else ⟨z.push 0, l, r, cmp + c⟩
private def zTable [DecidableEq α] (a : Array α) : ℕ → ZState
  | 0 => ⟨#[], 0, 0, 0⟩
  | 1 => if 0 < a.size then ⟨#[0], 0, 0, 0⟩ else ⟨#[], 0, 0, 0⟩
  | n + 2 => if _hn : n + 1 < a.size then let ⟨z, l, r, cmp⟩ := zTable a (n + 1)
      if _hz : z.size = n + 1 then zStep a (n + 1) z l r cmp else ⟨#[], 0, 0, 0⟩
    else ⟨#[], 0, 0, 0⟩
/-- Computable Gusfield `Z`-array of `a : Array α`. -/
def zFunctionArray [DecidableEq α] (a : Array α) : Array ℕ := (zTable a a.size).z
/-- Exact number of character comparisons performed while computing `zFunctionArray a`. -/
def zFunctionComparisons [DecidableEq α] (a : Array α) : ℕ := (zTable a a.size).cmp
private structure ZInv [DecidableEq α] (a : Array α) (n : ℕ) (st : ZState) : Prop where
  sz : st.z.size = n
  lr : st.l ≤ st.r
  ra : st.r ≤ a.size
  r0 : st.r = 0 ∨ st.l < st.r
  z0 : ∀ (hz0 : 0 < st.z.size), st.z[0]'hz0 = 0
  ok : ∀ (j : ℕ) (_hj0 : 0 < j) (hjn : j < n), st.z[j]'(by omega) = arrayLcp a 0 j
  box : st.l < st.r → 0 < st.l ∧ st.l < n ∧ st.r - st.l ≤ arrayLcp a 0 st.l
  cmp_le : n = 0 ∨ st.cmp ≤ st.r + (n - 1)
private theorem zInv_push [DecidableEq α] (a : Array α) (m : ℕ) (st : ZState)
    (v l' r' cmp' : ℕ) (hinv : ZInv a (m + 1) st) (hv : v = arrayLcp a 0 (m + 1))
    (hlr' : l' ≤ r') (hr' : r' ≤ a.size) (hr0' : r' = 0 ∨ l' < r')
    (hbox' : l' < r' → 0 < l' ∧ l' < m + 2 ∧ r' - l' ≤ arrayLcp a 0 l')
    (hcmp' : cmp' ≤ r' + (m + 1)) : ZInv a (m + 2) ⟨st.z.push v, l', r', cmp'⟩ := by
  have hsz := hinv.sz
  refine ⟨by simp [hsz], hlr', hr', hr0', fun _ ↦ ?_, fun j hj0 hj2 ↦ ?_, hbox',
    Or.inr (show cmp' ≤ r' + (m + 2 - 1) by omega)⟩
  · rw [Array.getElem_push]; simp only [hsz, Nat.zero_lt_succ,
      ↓reduceDIte]; exact hinv.z0 (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hjlt | rfl
    · simp only [Array.getElem_push_lt (by omega : j < st.z.size)]; exact hinv.ok j hj0 hjlt
    · rw [Array.getElem_push]; simp only [hsz, lt_self_iff_false, ↓reduceDIte]; exact hv
private theorem zStep_inv [DecidableEq α] (a : Array α) (m : ℕ) (hlt : m + 1 < a.size)
    (st : ZState) (hinv : ZInv a (m + 1) st) :
    ZInv a (m + 2) (zStep a (m + 1) st.z st.l st.r st.cmp) := by
  have hsz := hinv.sz; have hcmp := hinv.cmp_le; have hlr := hinv.lr; have hr := hinv.ra
  have hr0 := hinv.r0; have hbox := hinv.box; rcases hcmp with h0 | hcmp_bd; · omega
  by_cases hir : m + 1 < st.r
  · have hl_lt_r : st.l < st.r := (by omega); obtain ⟨hl0, _, hbox_lcp⟩ := hbox hl_lt_r
    have hil : m + 1 - st.l < st.z.size := by rw [hsz]; omega
    have hzk_eq : st.z[m + 1 - st.l] = arrayLcp a 0 (m + 1 - st.l) :=
      hinv.ok (m + 1 - st.l) (by omega) (by omega)
    have := arrayLcp_le_right a 0 (m + 1 - st.l); have := arrayLcp_le_left a 0 (m + 1 - st.l)
    have := arrayLcp_le_right a 0 st.l; have := arrayLcp_le_left a 0 st.l
    have hbox_eq : ∀ (u : ℕ) (_hu1 : u < st.r - (m + 1)) (_hu2 : u < arrayLcp a 0 (m + 1 - st.l)),
        a[u]'(by omega) = a[m + 1 + u]'(by omega) := fun u _ hu2 ↦
      (array_get_eq (Nat.zero_add u).symm (by omega) (by omega)).trans
        ((getElem_add_arrayLcp_eq (a := a) (i := 0) (j := m + 1 - st.l) (t := u) hu2).trans
          ((array_get_eq (Nat.zero_add _).symm (by omega) (by omega)).trans
            ((getElem_add_arrayLcp_eq (a := a) (i := 0) (j := st.l)
              (t := m + 1 - st.l + u) (by omega)).trans (array_get_eq (by omega) (by omega)
                (by omega)))))
    rw [zStep]; simp only [hir, hil, ↓reduceDIte]
    by_cases hzk : st.z[m + 1 - st.l] < st.r - (m + 1) <;> simp only [hzk, ↓reduceIte]
    · have _hzk_lt : arrayLcp a 0 (m + 1 - st.l) < st.r - (m + 1) := by rw [← hzk_eq]; exact hzk
      have hzi_eq : st.z[m + 1 - st.l] = arrayLcp a 0 (m + 1) := by
        rw [hzk_eq]
        refine (eq_arrayLcp_of_ge ((le_arrayLcp_iff_of_le (Nat.zero_le _) (by omega)).mpr
          ⟨by omega, by omega,
            fun u hu _ _ ↦ by simpa [Nat.zero_add] using hbox_eq u (by omega) hu⟩)
          (Or.inr ⟨by omega, by omega, fun heq_i ↦ getElem_add_arrayLcp_ne (a := a) (i := 0)
            (j := m + 1 - st.l) (by omega) (by omega)
            ((array_get_eq (Nat.zero_add _) (by omega) (by omega)).trans (heq_i.trans
              ((array_get_eq (by omega) (by omega) (by omega)).trans
                ((getElem_add_arrayLcp_eq (a := a) (i := 0) (j := st.l)
                  (t := m + 1 - st.l + arrayLcp a 0 (m + 1 - st.l)) (by omega)).symm.trans
                    (array_get_eq (Nat.zero_add _) (by omega) (by omega))))))⟩)).symm
      exact zInv_push a m st _ st.l st.r st.cmp hinv hzi_eq hlr hr (Or.inr hl_lt_r)
        (fun _ ↦ ⟨hl0, by omega, hbox_lcp⟩) (by omega)
    · have _hzk_ge : st.r - (m + 1) ≤ arrayLcp a 0 (m + 1 - st.l) := by rw [← hzk_eq]; omega
      have hstep := zExtend_step a (m + 1) (st.r - (m + 1)) (by omega)
        (fun u hu _ _ ↦ hbox_eq u hu (by omega))
      rcases hext : lcpCountAux a 0 (m + 1) (a.size - (m + 1)) (st.r - (m + 1)) with ⟨len, c⟩
      rw [hext] at hstep; dsimp only at hstep ⊢
      exact zInv_push a m st len (m + 1) (m + 1 + len) (st.cmp + c) hinv hstep.1 (by omega)
        hstep.2.2.2.1 (Or.inr (by omega)) (fun _ ↦ ⟨by omega, by omega, by rw [← hstep.1]; omega⟩)
        (by omega)
  · have hstep := zExtend_step a (m + 1) 0 (by omega) (fun t ht _ _ ↦ (Nat.not_lt_zero t ht).elim)
    rw [zStep]; simp only [hir, ↓reduceDIte]
    rcases hext : lcpCountAux a 0 (m + 1) (a.size - (m + 1)) 0 with ⟨len, c⟩
    rw [hext] at hstep; dsimp only at hstep ⊢
    by_cases hpos : 0 < len <;> simp only [hpos, ↓reduceIte]
    · exact zInv_push a m st len (m + 1) (m + 1 + len) (st.cmp + c) hinv hstep.1 (by omega)
        hstep.2.2.2.1 (Or.inr (by omega)) (fun _ ↦ ⟨by omega, by omega, by rw [← hstep.1]; omega⟩)
        (by omega)
    · exact zInv_push a m st 0 st.l st.r (st.cmp + c) hinv (by omega) hlr hr hr0
        (fun hlr' ↦ by obtain ⟨h1, _, h3⟩ := hbox hlr'; exact ⟨h1, by omega, h3⟩) (by omega)
private theorem zTable_spec [DecidableEq α] (a : Array α) (n : ℕ) (hn : n ≤ a.size) :
    ZInv a n (zTable a n) := by
  induction n with
  | zero => rw [zTable]; exact ⟨rfl, le_rfl, Nat.zero_le _, Or.inl rfl,
      fun h ↦ absurd h (by decide), fun _ _ hj ↦ by omega, fun h ↦ absurd h (by decide), Or.inl rfl⟩
  | succ n ih =>
    cases n with
    | zero =>
      have hpos : 0 < a.size := hn
      have h1 : zTable a 1 = ⟨#[0], 0, 0, 0⟩ := by rw [zTable]; simp only [hpos, ↓reduceIte]
      rw [h1]; exact ⟨rfl, le_rfl, Nat.zero_le _, Or.inl rfl, fun _ ↦ rfl,
        fun _ _ hj ↦ by omega, fun h ↦ absurd h (by decide), Or.inr (by decide)⟩
    | succ m =>
      have ih' := ih (by omega); rcases hprev : zTable a (m + 1) with ⟨z, l, r, cmp⟩
      rw [hprev] at ih'; have hlt : m + 1 < a.size := hn; rw [zTable]
      simp only [hlt, hprev, ↓reduceDIte]
      have hsz : z.size = m + 1 := ih'.sz; simp only [hsz, ↓reduceDIte]
      exact zStep_inv a m hlt ⟨z, l, r, cmp⟩ ih'
/-- Length of `zFunctionArray a`. -/
@[simp] theorem zFunctionArray_size [DecidableEq α] (a : Array α) :
    (zFunctionArray a).size = a.size := (zTable_spec a a.size le_rfl).sz
/-- For nonempty `a : Array α`, `(zFunctionArray a)[0] = 0`. -/
@[simp] theorem zFunctionArray_zero [DecidableEq α] (a : Array α) (ha : 0 < a.size) :
    (zFunctionArray a)[0]'(by rw [zFunctionArray_size]; exact ha) = 0 :=
  (zTable_spec a a.size le_rfl).z0 _
/-- **Gusfield `Z`-Array Correctness**: for `1 ≤ i < a.size`,
`(zFunctionArray a)[i] = arrayLcp a 0 i`. -/
theorem zFunctionArray_eq_lcp [DecidableEq α] (a : Array α) : (zFunctionArray a).size = a.size ∧
    ∀ (i : ℕ), 0 < i → ∀ (hi : i < a.size),
      (zFunctionArray a)[i]'(by rw [zFunctionArray_size]; exact hi) = arrayLcp a 0 i :=
  ⟨zFunctionArray_size a, (zTable_spec a a.size le_rfl).ok⟩
/-- Computing `zFunctionArray a` performs at most `2 * a.size` character comparisons. -/
theorem zFunctionComparisons_le [DecidableEq α] (a : Array α) : zFunctionComparisons a ≤
    2 * a.size := by
  have h := zTable_spec a a.size le_rfl; rcases h.cmp_le with h0 | hbd
  · unfold zFunctionComparisons; rw [h0]; exact Nat.zero_le _
  · have := h.ra; unfold zFunctionComparisons; omega
/-- `IsArrayPeriod a p` holds when `0 < p ≤ a.size` and `a[i] = a[i + p]` for `i + p < a.size`. -/
@[expose] def IsArrayPeriod (a : Array α) (p : ℕ) : Prop :=
  0 < p ∧ p ≤ a.size ∧ ∀ (i : ℕ) (hi : i + p < a.size), a[i]'(by omega) = a[i + p]
/-- Definitional unfolding lemma for `IsArrayPeriod`. -/
theorem isArrayPeriod_def (a : Array α) (p : ℕ) : IsArrayPeriod a p =
    (0 < p ∧ p ≤ a.size ∧ ∀ (i : ℕ) (hi : i + p < a.size), a[i]'(by omega) = a[i + p]) := rfl
/-- Characterization of `IsArrayPeriod a p`. -/
theorem isArrayPeriod_iff {a : Array α} {p : ℕ} : IsArrayPeriod a p ↔
    0 < p ∧ p ≤ a.size ∧ ∀ (i : ℕ) (hi : i + p < a.size), a[i]'(by omega) = a[i + p] := Iff.rfl
/-- Any bounded period of an array is positive. -/
theorem IsArrayPeriod.pos {a : Array α} {p : ℕ} (h : IsArrayPeriod a p) : 0 < p := h.1
/-- Any bounded period of an array is at most `a.size`. -/
theorem IsArrayPeriod.le_size {a : Array α} {p : ℕ} (h : IsArrayPeriod a p) : p ≤ a.size := h.2.1
/-- Element equality `a[i] = a[i + p]` along a bounded period `p`. -/
theorem IsArrayPeriod.getElem_eq {a : Array α} {p : ℕ} (h : IsArrayPeriod a p)
    {i : ℕ} (hi : i + p < a.size) : a[i]'(by have := h.1; omega) = a[i + p] := h.2.2 i hi
/-- Bridge between array periodicity `IsArrayPeriod a p` and `List.HasBoundedPeriod a.toList p`. -/
theorem isArrayPeriod_iff_listHasBoundedPeriod (a : Array α) (p : ℕ) :
    IsArrayPeriod a p ↔ List.HasBoundedPeriod a.toList p := by
  rw [isArrayPeriod_iff, List.hasBoundedPeriod_iff_getElem]
  simp only [Array.length_toList, Nat.succ_le_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa only [Array.getElem_toList] using h i hi
  · simpa only [Array.getElem_toList] using h i hi
/-- Smallest positive bounded period of `a : Array α` (`0` when `a.size = 0`). -/
@[expose] noncomputable def minimalArrayPeriod (a : Array α) : ℕ := sInf {p : ℕ | IsArrayPeriod a p}
/-- Definitional unfolding lemma for `minimalArrayPeriod`. -/
theorem minimalArrayPeriod_def (a : Array α) :
    minimalArrayPeriod a = sInf {p : ℕ | IsArrayPeriod a p} := rfl
/-- Equality between `minimalArrayPeriod a` and `List.minimalPeriod a.toList`. -/
theorem minimalArrayPeriod_eq_listMinimalPeriod (a : Array α) :
    minimalArrayPeriod a = List.minimalPeriod a.toList := by
  rw [minimalArrayPeriod_def, List.minimalPeriod_def]; congr 1; ext p
  exact isArrayPeriod_iff_listHasBoundedPeriod a p
/-- For nonempty `a : Array α`, `minimalArrayPeriod a` is itself a valid period of `a`. -/
theorem isArrayPeriod_minimalArrayPeriod {a : Array α} (ha : 0 < a.size) :
    IsArrayPeriod a (minimalArrayPeriod a) := by
  rw [isArrayPeriod_iff_listHasBoundedPeriod, minimalArrayPeriod_eq_listMinimalPeriod]
  exact List.hasBoundedPeriod_minimalPeriod ⟨a.size,
    List.hasBoundedPeriod_length (by simpa using ha)⟩
/-- Every valid period `p` of `a` satisfies `minimalArrayPeriod a ≤ p`. -/
theorem minimalArrayPeriod_le {a : Array α} {p : ℕ} (hp : IsArrayPeriod a p) :
    minimalArrayPeriod a ≤ p := by
  rw [minimalArrayPeriod_eq_listMinimalPeriod]
  exact List.minimalPeriod_le ((isArrayPeriod_iff_listHasBoundedPeriod a p).mp hp)
/-- Characterization of proper periods `0 < p < a.size` in terms of `zFunctionArray a`. -/
theorem isArrayPeriod_iff_zFunction_lt [DecidableEq α] {a : Array α} {p : ℕ}
    (hp0 : 0 < p) (hp : p < a.size) : IsArrayPeriod a p ↔
      p + (zFunctionArray a)[p]'(by rw [zFunctionArray_size]; exact hp) = a.size := by
  rw [isArrayPeriod_iff, (zFunctionArray_eq_lcp a).2 p hp0 hp]
  have hle := arrayLcp_le_right a 0 p; constructor
  · rintro ⟨_, _, hall⟩
    have hge : a.size - p ≤ arrayLcp a 0 p :=
      (le_arrayLcp_iff_of_le (Nat.zero_le _) (by omega)).mpr
        ⟨by omega, by omega, fun t _ht _ _ ↦ by simpa [Nat.add_comm] using hall t (by omega)⟩
    omega
  · intro heq; refine ⟨hp0, by omega, fun i hi ↦ ?_⟩
    simpa [Nat.add_comm] using getElem_add_arrayLcp_eq (by omega : i < arrayLcp a 0 p)
/-- **Z-Function Periodicity Characterization**: for `0 < p ≤ a.size`, `p` is a period of `a`
iff `p = a.size` or `p < a.size` with `p + (zFunctionArray a)[p] = a.size`. -/
theorem isArrayPeriod_iff_zFunction [DecidableEq α] {a : Array α} {p : ℕ}
    (hp0 : 0 < p) (hp : p ≤ a.size) : IsArrayPeriod a p ↔ p = a.size ∨ ∃ (hlt : p < a.size),
      p + (zFunctionArray a)[p]'(by rw [zFunctionArray_size]; exact hlt) = a.size := by
  rcases Nat.eq_or_lt_of_le hp with rfl | hlt
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hp0, le_rfl, fun _ hi ↦ False.elim (by omega)⟩⟩
  · rw [isArrayPeriod_iff_zFunction_lt hp0 hlt]
    exact ⟨fun h ↦ Or.inr ⟨hlt, h⟩, fun h ↦ h.elim (fun heq ↦ by omega) (fun ⟨_, h'⟩ ↦ h')⟩
private def zMinPeriodAux (z : Array ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel + 1, p => if _hlt : p < n then if _hz : p < z.size then
      if p + z[p] = n then p else zMinPeriodAux z n fuel (p + 1) else n else n
/-- Computable minimal positive period of `a : Array α` via Gusfield's `Z`-array. -/
def zMinimalPeriod [DecidableEq α] (a : Array α) : ℕ :=
  if a.size = 0 then 0 else zMinPeriodAux (zFunctionArray a) a.size a.size 1
private theorem zMinPeriodAux_spec [DecidableEq α] (a : Array α) (z : Array ℕ)
    (fuel p : ℕ) (hfuel : a.size ≤ p + fuel) (hp0 : 0 < p) (hp : p ≤ a.size)
    (hz : z.size = a.size) (hz_eq : z = zFunctionArray a) :
    IsArrayPeriod a (zMinPeriodAux z a.size fuel p) ∧
      ∀ q, p ≤ q → IsArrayPeriod a q → zMinPeriodAux z a.size fuel p ≤ q := by
  induction fuel generalizing p with
  | zero =>
    obtain rfl : p = a.size := (by omega); rw [zMinPeriodAux]
    exact ⟨⟨hp0, le_rfl, fun _ hi ↦ False.elim (by omega)⟩, fun _ hle _ ↦ hle⟩
  | succ fuel ih =>
    rw [zMinPeriodAux]; by_cases hlt : p < a.size
    · have hpz : p < z.size := (by omega); simp only [hlt, hpz, ↓reduceDIte]
      by_cases hper : p + z[p] = a.size <;> simp only [hper, ↓reduceIte]
      · exact ⟨by rw [isArrayPeriod_iff_zFunction_lt hp0 hlt]; simpa [hz_eq] using hper,
          fun _ hle _ ↦ hle⟩
      · have ih' := ih (p + 1) (by omega) (by omega) hlt
        refine ⟨ih'.1, fun q hle hq ↦ ?_⟩; rcases Nat.eq_or_lt_of_le hle with rfl | hlt_q
        · exfalso; rw [isArrayPeriod_iff_zFunction_lt hp0 hlt] at hq
          exact hper (by simpa [hz_eq] using hq)
        · exact ih'.2 q hlt_q hq
    · simp only [hlt, ↓reduceDIte]; obtain rfl : p = a.size := (by omega)
      exact ⟨⟨hp0, le_rfl, fun _ hi ↦ False.elim (by omega)⟩, fun _ hle _ ↦ hle⟩
/-- **Minimal Period via Gusfield's `Z`-Array**: `minimalArrayPeriod a = zMinimalPeriod a`. -/
theorem minimalPeriod_eq_of_zFunction [DecidableEq α] (a : Array α) :
    minimalArrayPeriod a = zMinimalPeriod a := by
  unfold zMinimalPeriod; by_cases ha0 : a.size = 0 <;> simp only [ha0, ↓reduceIte]
  · rw [minimalArrayPeriod_def]
    have hemp : {p : ℕ | IsArrayPeriod a p} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hp; have := hp.pos; have := hp.le_size; omega
    rw [hemp, Nat.sInf_empty]
  · have ha_pos : 0 < a.size := by omega
    have hspec := zMinPeriodAux_spec a (zFunctionArray a) a.size 1 (by omega) (by omega) ha_pos
      (zFunctionArray_size a) rfl
    exact le_antisymm (minimalArrayPeriod_le hspec.1)
      (hspec.2 _ (isArrayPeriod_minimalArrayPeriod ha_pos).pos
        (isArrayPeriod_minimalArrayPeriod ha_pos))
/-- Equality between `List.minimalPeriod a.toList` and `zMinimalPeriod a`. -/
theorem listMinimalPeriod_eq_zMinimalPeriod [DecidableEq α] (a : Array α) :
    List.minimalPeriod a.toList = zMinimalPeriod a :=
  (minimalArrayPeriod_eq_listMinimalPeriod a).symm.trans (minimalPeriod_eq_of_zFunction a)

end ZFunction

/-! ## Section 3: Schensted Patience Sorting, Longest Increasing Subsequence & Erdős–Szekeres -/

section PatienceLIS
variable {α : Type*}
/-- `IsStrictlyIncreasingSubseq a idx` holds when `idx : Array ℕ` lists strictly increasing
valid indices of `a` along which `a` is strictly increasing. -/
@[expose] def IsStrictlyIncreasingSubseq [LT α] (a : Array α) (idx : Array ℕ) : Prop :=
  (∀ (k : ℕ) (hk : k < idx.size), idx[k] < a.size) ∧
  (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size), k₁ < k₂ → idx[k₁] < idx[k₂]) ∧
  (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size)
    (ha₁ : idx[k₁] < a.size) (ha₂ : idx[k₂] < a.size), k₁ < k₂ → a[idx[k₁]] < a[idx[k₂]])
/-- Definitional unfolding lemma for `IsStrictlyIncreasingSubseq`. -/
theorem isStrictlyIncreasingSubseq_def [LT α] (a : Array α) (idx : Array ℕ) :
    IsStrictlyIncreasingSubseq a idx = ((∀ (k : ℕ) (hk : k < idx.size), idx[k] < a.size) ∧
      (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size), k₁ < k₂ → idx[k₁] < idx[k₂]) ∧
      (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size)
        (ha₁ : idx[k₁] < a.size) (ha₂ : idx[k₂] < a.size),
        k₁ < k₂ → a[idx[k₁]] < a[idx[k₂]])) := rfl
/-- Characterization of `IsStrictlyIncreasingSubseq a idx`. -/
theorem isStrictlyIncreasingSubseq_iff [LT α] {a : Array α} {idx : Array ℕ} :
    IsStrictlyIncreasingSubseq a idx ↔ (∀ (k : ℕ) (hk : k < idx.size), idx[k] < a.size) ∧
      (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size), k₁ < k₂ → idx[k₁] < idx[k₂]) ∧
      (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size)
        (ha₁ : idx[k₁] < a.size) (ha₂ : idx[k₂] < a.size),
        k₁ < k₂ → a[idx[k₁]] < a[idx[k₂]]) := Iff.rfl
/-- Elements along a strictly increasing subsequence satisfy `a[idx[k₁]] < a[idx[k₂]]`. -/
theorem IsStrictlyIncreasingSubseq.getElem_lt [LT α] {a : Array α} {idx : Array ℕ}
    (h : IsStrictlyIncreasingSubseq a idx) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size) (hlt : k₁ < k₂) :
    a[idx[k₁]]'(h.1 k₁ hk₁) < a[idx[k₂]]'(h.1 k₂ hk₂) :=
  h.2.2 k₁ k₂ hk₁ hk₂ (h.1 k₁ hk₁) (h.1 k₂ hk₂) hlt
private theorem strictMono_idx_le_size {a_sz : ℕ} {idx : Array ℕ}
    (h1 : ∀ (k : ℕ) (_hk : k < idx.size), idx[k] < a_sz)
    (h2 : ∀ (k₁ k₂ : ℕ) (_hk₁ : k₁ < idx.size) (_hk₂ : k₂ < idx.size),
      k₁ < k₂ → idx[k₁] < idx[k₂]) : idx.size ≤ a_sz := by
  let f : Fin idx.size → Fin a_sz := fun k ↦ ⟨idx[k.1], h1 k.1 k.2⟩
  have hinj : Function.Injective f := fun k₁ k₂ heq ↦ by
    have : idx[k₁.1] = idx[k₂.1] := Fin.mk.inj heq
    rcases lt_trichotomy k₁.1 k₂.1 with h | h | h
    · have := h2 k₁.1 k₂.1 k₁.2 k₂.2 h; omega
    · exact Fin.ext h
    · have := h2 k₂.1 k₁.1 k₂.2 k₁.2 h; omega
  simpa using Fintype.card_le_of_injective f hinj
/-- A strictly increasing subsequence has size at most `a.size`. -/
theorem IsStrictlyIncreasingSubseq.le_size [LT α] {a : Array α} {idx : Array ℕ}
    (h : IsStrictlyIncreasingSubseq a idx) : idx.size ≤ a.size := strictMono_idx_le_size h.1 h.2.1
/-- `IsWeaklyDecreasingSubseq a idx` holds when `idx : Array ℕ` lists strictly increasing
valid indices of `a` along which `a` is weakly decreasing (`a[idx[k₂]] ≤ a[idx[k₁]]`). -/
@[expose] def IsWeaklyDecreasingSubseq [LE α] (a : Array α) (idx : Array ℕ) : Prop :=
  (∀ (k : ℕ) (hk : k < idx.size), idx[k] < a.size) ∧
  (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size), k₁ < k₂ → idx[k₁] < idx[k₂]) ∧
  (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size)
    (ha₁ : idx[k₁] < a.size) (ha₂ : idx[k₂] < a.size), k₁ < k₂ → a[idx[k₂]] ≤ a[idx[k₁]])
/-- Definitional unfolding lemma for `IsWeaklyDecreasingSubseq`. -/
theorem isWeaklyDecreasingSubseq_def [LE α] (a : Array α) (idx : Array ℕ) :
    IsWeaklyDecreasingSubseq a idx = ((∀ (k : ℕ) (hk : k < idx.size), idx[k] < a.size) ∧
      (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size), k₁ < k₂ → idx[k₁] < idx[k₂]) ∧
      (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size)
        (ha₁ : idx[k₁] < a.size) (ha₂ : idx[k₂] < a.size),
        k₁ < k₂ → a[idx[k₂]] ≤ a[idx[k₁]])) := rfl
/-- Characterization of `IsWeaklyDecreasingSubseq a idx`. -/
theorem isWeaklyDecreasingSubseq_iff [LE α] {a : Array α} {idx : Array ℕ} :
    IsWeaklyDecreasingSubseq a idx ↔ (∀ (k : ℕ) (hk : k < idx.size), idx[k] < a.size) ∧
      (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size), k₁ < k₂ → idx[k₁] < idx[k₂]) ∧
      (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size)
        (ha₁ : idx[k₁] < a.size) (ha₂ : idx[k₂] < a.size),
        k₁ < k₂ → a[idx[k₂]] ≤ a[idx[k₁]]) := Iff.rfl
/-- Elements along a weakly decreasing subsequence satisfy `a[idx[k₂]] ≤ a[idx[k₁]]`. -/
theorem IsWeaklyDecreasingSubseq.getElem_le [LE α] {a : Array α} {idx : Array ℕ}
    (h : IsWeaklyDecreasingSubseq a idx) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < idx.size) (hk₂ : k₂ < idx.size) (hlt : k₁ < k₂) :
    a[idx[k₂]]'(h.1 k₂ hk₂) ≤ a[idx[k₁]]'(h.1 k₁ hk₁) :=
  h.2.2 k₁ k₂ hk₁ hk₂ (h.1 k₁ hk₁) (h.1 k₂ hk₂) hlt
/-- A weakly decreasing subsequence has size at most `a.size`. -/
theorem IsWeaklyDecreasingSubseq.le_size [LE α] {a : Array α} {idx : Array ℕ}
    (h : IsWeaklyDecreasingSubseq a idx) : idx.size ≤ a.size := strictMono_idx_le_size h.1 h.2.1
/-- Length of the longest strictly increasing subsequence of `a : Array α`. -/
@[expose] noncomputable def longestIncreasingLen [LinearOrder α] (a : Array α) : ℕ :=
  sSup {n : ℕ | ∃ idx : Array ℕ, idx.size = n ∧ IsStrictlyIncreasingSubseq a idx}
/-- Definitional unfolding lemma for `longestIncreasingLen`. -/
theorem longestIncreasingLen_def [LinearOrder α] (a : Array α) : longestIncreasingLen a =
    sSup {n : ℕ | ∃ idx : Array ℕ, idx.size = n ∧ IsStrictlyIncreasingSubseq a idx} := rfl
private theorem isStrictlyIncreasingSubseq_empty [LT α] (a : Array α) :
    IsStrictlyIncreasingSubseq a #[] := ⟨fun _ hk ↦ False.elim (by simp at hk),
  fun _ _ hk₁ _ _ ↦ False.elim (by simp at hk₁), fun _ _ hk₁ _ _ _ _ ↦ False.elim (by simp at hk₁)⟩
private theorem bddAbove_lis [LinearOrder α] (a : Array α) :
    BddAbove {n : ℕ | ∃ idx : Array ℕ, idx.size = n ∧ IsStrictlyIncreasingSubseq a idx} :=
  ⟨a.size, by rintro n ⟨idx, rfl, hidx⟩; exact hidx.le_size⟩
/-- `longestIncreasingLen a` is at most `a.size`. -/
theorem longestIncreasingLen_le_size [LinearOrder α] (a : Array α) : longestIncreasingLen a ≤
    a.size :=
  csSup_le ⟨0, #[], rfl, isStrictlyIncreasingSubseq_empty a⟩
    (by rintro n ⟨idx, rfl, hidx⟩; exact hidx.le_size)
/-- Every array `a` admits a strictly increasing subsequence of length `longestIncreasingLen a`. -/
theorem exists_isStrictlyIncreasingSubseq_longestIncreasingLen [LinearOrder α] (a : Array α) :
    ∃ idx : Array ℕ, idx.size = longestIncreasingLen a ∧ IsStrictlyIncreasingSubseq a idx := by
  have hne : {n : ℕ | ∃ idx : Array ℕ, idx.size = n ∧ IsStrictlyIncreasingSubseq a idx}.Nonempty :=
    ⟨0, #[], rfl, isStrictlyIncreasingSubseq_empty a⟩
  exact Nat.sSup_mem hne (bddAbove_lis a)
/-- Every strictly increasing subsequence of `a` has size at most `longestIncreasingLen a`. -/
theorem le_longestIncreasingLen [LinearOrder α] {a : Array α} {idx : Array ℕ}
    (h : IsStrictlyIncreasingSubseq a idx) : idx.size ≤ longestIncreasingLen a :=
  le_csSup  (bddAbove_lis a) ⟨idx, rfl, h⟩
/-- Characterization of `longestIncreasingLen a = n`. -/
theorem longestIncreasingLen_eq_iff [LinearOrder α] {a : Array α} {n : ℕ} :
    longestIncreasingLen a = n ↔
      (∃ idx : Array ℕ, idx.size = n ∧ IsStrictlyIncreasingSubseq a idx) ∧
      (∀ idx : Array ℕ, IsStrictlyIncreasingSubseq a idx → idx.size ≤ n) := by
  constructor
  · rintro rfl; exact ⟨exists_isStrictlyIncreasingSubseq_longestIncreasingLen a,
      fun _ h ↦ le_longestIncreasingLen h⟩
  · rintro ⟨⟨idx, rfl, hidx⟩, hmax⟩; exact le_antisymm
      (csSup_le ⟨0, #[], rfl, isStrictlyIncreasingSubseq_empty a⟩
        (by rintro m ⟨idx', rfl, hidx'⟩; exact hmax idx' hidx')) (le_longestIncreasingLen hidx)
private def patienceLowerBoundAux [LinearOrder α] (tops : Array α) (x : α) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi => if _h : lo < hi then let mid := (lo + hi) / 2
      if _hmid : mid < tops.size then if x ≤ tops[mid] then patienceLowerBoundAux tops x fuel lo mid
        else patienceLowerBoundAux tops x fuel (mid + 1) hi else lo else lo
private theorem patienceLowerBoundAux_spec [LinearOrder α] (tops : Array α) (x : α)
    (fuel lo hi : ℕ) (hfuel : hi - lo ≤ fuel) (hlo : lo ≤ hi) (hhi : hi ≤ tops.size)
    (hmono : ∀ (u v : ℕ) (_hu : u < tops.size) (_hv : v < tops.size), u < v → tops[u] < tops[v]) :
    ∃ (_hj_lo : lo ≤ patienceLowerBoundAux tops x fuel lo hi)
      (_hj_hi : patienceLowerBoundAux tops x fuel lo hi ≤ hi),
      (∀ (u : ℕ) (_hlu : lo ≤ u) (_huj : u < patienceLowerBoundAux tops x fuel lo hi),
        tops[u]'(by omega) < x) ∧ (∀ (_hjh : patienceLowerBoundAux tops x fuel lo hi < hi),
        x ≤ tops[patienceLowerBoundAux tops x fuel lo hi]'(by omega)) := by
  induction fuel generalizing lo hi with
  | zero =>
    obtain rfl : lo = hi := (by omega)
    have h0 : patienceLowerBoundAux tops x 0 lo lo = lo := rfl; simp only [h0]
    exact ⟨le_rfl, le_rfl, fun _ _ h ↦ False.elim (by omega), fun h ↦ False.elim (by omega)⟩
  | succ fuel ih =>
    by_cases hlt : lo < hi
    · set mid := (lo + hi) / 2; have hmid : mid < tops.size := (by omega)
      have hstep : patienceLowerBoundAux tops x (fuel + 1) lo hi =
          if x ≤ tops[mid] then patienceLowerBoundAux tops x fuel lo mid
          else patienceLowerBoundAux tops x fuel (mid + 1) hi := by
        rw [patienceLowerBoundAux]; simp only [hlt, ↓reduceDIte]
        have hmid' : (lo + hi) / 2 < tops.size := hmid
        dsimp only [mid]; simp only [hmid', ↓reduceDIte]
      by_cases hle : x ≤ tops[mid]
      · have hstep' := hstep.trans (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hle))
        obtain ⟨_, ih2, ih3, ih4⟩ := ih lo mid (by omega) (by omega) (by omega)
        refine ⟨by omega, by omega, fun u hlu huj ↦ ih3 u hlu (by omega), fun hjh ↦ ?_⟩
        exact (Nat.lt_or_eq_of_le ih2).elim (fun h ↦ by simpa [hstep'] using ih4 h)
          (fun h ↦ by simpa [hstep'.trans h] using hle)
      · have hmid_lt : tops[mid] < x := lt_of_not_ge hle
        have hstep' := hstep.trans (ite_eq_right_iff.mpr fun hy ↦ False.elim (hle hy))
        obtain ⟨_, ih2, ih3, ih4⟩ := ih (mid + 1) hi (by omega) (by omega) hhi
        refine ⟨by omega, by omega, fun u hlu huj ↦ ?_,
          fun hjh ↦ by simpa [hstep'] using ih4 (by omega)⟩
        rcases lt_trichotomy u mid with hum | rfl | _
        · exact lt_trans (hmono u mid (by omega) hmid hum) hmid_lt
        · exact hmid_lt
        · exact ih3 u (by omega) (by omega)
    · obtain rfl : lo = hi := (by omega)
      have hstep : patienceLowerBoundAux tops x (fuel + 1) lo lo = lo := by
        rw [patienceLowerBoundAux]; simp only [lt_self_iff_false, ↓reduceDIte]
      simp only [hstep]
      exact ⟨le_rfl, le_rfl, fun _ _ h ↦ False.elim (by omega), fun h ↦ False.elim (by omega)⟩
private def setOrPush {β : Type*} (arr : Array β) (j : ℕ) (v : β) : Array β :=
  if h : j < arr.size then arr.set j v h else arr.push v
private theorem setOrPush_size {β : Type*} {arr : Array β} {j : ℕ} {v : β} (hj : j ≤ arr.size) :
    (setOrPush arr j v).size = max arr.size (j + 1) := by unfold setOrPush; split_ifs <;> simp <;>
    omega
private theorem getElem_setOrPush_self {β : Type*} {arr : Array β} {j : ℕ} {v : β}
    (hj : j ≤ arr.size) : (setOrPush arr j v)[j]'(by rw [setOrPush_size hj]; omega) = v := by
  unfold setOrPush; split_ifs with h
  · rw [Array.getElem_set]; simp
  · obtain rfl : j = arr.size := (by omega); rw [Array.getElem_push]; simp
private theorem getElem_setOrPush_ne {β : Type*} {arr : Array β} {j u : ℕ} {v : β}
    (hj : j ≤ arr.size) (hu : u < arr.size) (hne : u ≠ j) :
    (setOrPush arr j v)[u]'(by rw [setOrPush_size hj]; omega) = arr[u] := by
  unfold setOrPush; split_ifs with h
  · rw [Array.getElem_set]; simp [hne.symm]
  · simp [Array.getElem_push_lt hu]
private structure PatienceState (α : Type*) where
  (tops : Array α) (topIdx : Array ℕ) (prevIdx : Array (Option ℕ)) (pileOf : Array ℕ)
private def patienceStepWith (x : α) (i j : ℕ) : PatienceState α → PatienceState α
  | ⟨tops, topIdx, prevIdx, pileOf⟩ =>
    let prev : Option ℕ := if _hj0 : 0 < j then
      if _hjle : j - 1 < topIdx.size then some topIdx[j - 1] else none else none
    ⟨setOrPush tops j x, setOrPush topIdx j i, prevIdx.push prev, pileOf.push (min j tops.size)⟩
private def patienceRun [LinearOrder α] (a : Array α) : ℕ → PatienceState α
  | 0 => ⟨#[], #[], #[], #[]⟩
  | n + 1 => if _hn : n < a.size then let st := patienceRun a n
      patienceStepWith a[n] n (patienceLowerBoundAux st.tops a[n] st.tops.size 0 st.tops.size) st
    else patienceRun a n
private def chainNode (prevIdx : Array (Option ℕ)) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | d + 1, cur => match prevIdx[cur]? with | some (some prev) => chainNode prevIdx d prev | _ => cur
private def patienceIncFromState (st : PatienceState α) : Array ℕ := let p := st.tops.size
  if _hp : 0 < p then if _hti : p - 1 < st.topIdx.size then
      Array.ofFn (fun m : Fin p ↦ chainNode st.prevIdx (p - 1 - m.1) st.topIdx[p - 1])
    else #[] else #[]
/-- Computable patience-sorting pile-top array for `a : Array α`. -/
def patiencePiles [LinearOrder α] (a : Array α) : Array α := (patienceRun a a.size).tops
/-- Computable strictly increasing subsequence of `a` of length `(patiencePiles a).size`. -/
def patienceIncreasingSubseq [LinearOrder α] (a : Array α) : Array ℕ :=
  patienceIncFromState (patienceRun a a.size)
private structure PatienceInv [LinearOrder α] (a : Array α) (i : ℕ) (st : PatienceState α) :
    Prop where
  hi_le : i ≤ a.size
  htop_sz : st.topIdx.size = st.tops.size
  hprev_sz : st.prevIdx.size = i
  hpile_sz : st.pileOf.size = i
  htops_mono : ∀ (u v : ℕ) (_hu : u < st.tops.size) (_hv : v < st.tops.size), u < v →
    st.tops[u] < st.tops[v]
  htop_link : ∀ (j : ℕ) (_hj : j < st.tops.size),
    ∃ (hidx : st.topIdx[j]'(by omega) < a.size) (_ : st.topIdx[j]'(by omega) < i),
      st.tops[j] = a[st.topIdx[j]'(by omega)] ∧ st.pileOf[st.topIdx[j]'(by omega)]'(by omega) = j
  hpile_bound : ∀ (u : ℕ) (_hu : u < i),
    ∃ (_ : st.pileOf[u]'(by omega) < st.tops.size) (_ : u < a.size),
      st.tops[st.pileOf[u]'(by omega)] ≤ a[u]
  hchain : ∀ (u : ℕ) (_hu : u < i) (j : ℕ), st.pileOf[u]'(by omega) = j + 1 →
    ∃ (p : ℕ) (_ : p < u) (_ : p < a.size) (_ : u < a.size),
      st.prevIdx[u]'(by omega) = some p ∧ st.pileOf[p]'(by omega) = j ∧ a[p] < a[u]
  hpile_dec : ∀ (u v : ℕ) (_hu : u < i) (_hv : v < i) (_hua : u < a.size) (_hva : v < a.size),
    u < v → st.pileOf[v]'(by omega) ≤ st.pileOf[u]'(by omega) → a[v] ≤ a[u]
private theorem patienceInv_step [LinearOrder α] {a : Array α} {i j : ℕ}
    (st : PatienceState α) (hi : i < a.size) (inv : PatienceInv a i st) (hj_le : j ≤ st.tops.size)
    (hj_lt : ∀ (u : ℕ) (_hu : u < st.tops.size), u < j → st.tops[u] < a[i])
    (hj_ge : ∀ (hjh : j < st.tops.size), a[i] ≤ st.tops[j]) :
    PatienceInv a (i + 1) (patienceStepWith a[i] i j st) := by
  have htop := inv.htop_sz; have hprev := inv.hprev_sz; have hpile := inv.hpile_sz
  have hj_ti : j ≤ st.topIdx.size := (by omega)
  have hsz_t : (setOrPush st.tops j a[i]).size = max st.tops.size (j + 1) := setOrPush_size hj_le
  have hsz_i : (setOrPush st.topIdx j i).size = max st.tops.size (j + 1) := by
    rw [setOrPush_size hj_ti, htop]
  simp only [patienceStepWith, Nat.min_eq_left hj_le]
  refine ⟨hi, by rw [hsz_t, hsz_i], by simp [hprev], by simp [hpile], ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv huv; rw [hsz_t] at hu hv; by_cases huj : u = j <;> by_cases hvj : v = j
    · omega
    · subst huj; rw [getElem_setOrPush_self hj_le, getElem_setOrPush_ne hj_le (by omega) hvj]
      exact lt_of_le_of_lt (hj_ge (by omega)) (inv.htops_mono _ v (by omega) (by omega) huv)
    · subst hvj; rw [getElem_setOrPush_ne hj_le (by omega) huj, getElem_setOrPush_self hj_le]
      exact hj_lt u (by omega) (by omega)
    · rw [getElem_setOrPush_ne hj_le (by omega) huj, getElem_setOrPush_ne hj_le (by omega) hvj]
      exact inv.htops_mono u v (by omega) (by omega) huv
  · intro m hm; rw [hsz_t] at hm; by_cases hjm : m = j
    · subst hjm
      have hid : (setOrPush st.topIdx m i)[m]'(by rw [hsz_i]; omega) = i :=
        getElem_setOrPush_self hj_ti
      exact ⟨by simp [hid, hi], by simp [hid], by simp only [hid, getElem_setOrPush_self hj_le],
        by simp only [hid]; rw [Array.getElem_push]; simp [hpile]⟩
    · have hm_lt : m < st.tops.size := (by omega)
      obtain ⟨hidx, hidx_i, htop_eq, hpile_eq⟩ := inv.htop_link m hm_lt
      have hid : (setOrPush st.topIdx j i)[m]'(by rw [hsz_i]; omega) = st.topIdx[m] :=
        getElem_setOrPush_ne hj_ti (by omega) hjm
      exact ⟨by simp only [hid, hidx], by simp only [hid]; omega,
        by simp only [hid, getElem_setOrPush_ne hj_le hm_lt hjm, htop_eq],
        by simp only [hid]; rw [Array.getElem_push]; simp [hpile, hidx_i, hpile_eq]⟩
  · intro u hu; by_cases hui : u < i
    · obtain ⟨hp_u, hua, hle_u⟩ := inv.hpile_bound u hui
      have hpu' : (st.pileOf.push j)[u]'(by simp [hpile]; omega) = st.pileOf[u]'(by omega) := by
        rw [Array.getElem_push]; simp [hpile, hui]
      refine ⟨by simp only [hpu', hsz_t]; omega, hua, ?_⟩; simp only [hpu']
      by_cases hju : st.pileOf[u]'(by omega) = j
      · simp only [hju, getElem_setOrPush_self hj_le]
        exact le_trans (hj_ge (by omega)) (by simpa [hju] using hle_u)
      · rw [getElem_setOrPush_ne hj_le hp_u hju]; exact hle_u
    · obtain rfl : i = u := (by omega)
      have hpi' : (st.pileOf.push j)[i]'(by simp [hpile]) = j := by
        rw [Array.getElem_push]; simp [hpile]
      exact ⟨by simp [hpi', hsz_t], hi, by simp only [hpi', getElem_setOrPush_self hj_le, le_rfl]⟩
  · intro u hu m hpu; rw [Array.getElem_push] at hpu; by_cases hui : u < i
    · simp only [hpile, hui, ↓reduceDIte] at hpu
      obtain ⟨p, hp, hpa, hua, hprev_u, hpile_p, hlt_pu⟩ := inv.hchain u hui m hpu
      exact ⟨p, by omega, hpa, hua, by rw [Array.getElem_push]; simp [hprev, hui, hprev_u],
        by rw [Array.getElem_push]; simp [hpile, show p < i by omega, hpile_p], hlt_pu⟩
    · obtain rfl : i = u := (by omega); simp only [hpile, lt_self_iff_false, ↓reduceDIte] at hpu
      have hj0 : 0 < j := (by omega); have hj1 : j - 1 < st.tops.size := (by omega)
      obtain ⟨hidx, hidx_i, htop_eq, hpile_eq⟩ := inv.htop_link (j - 1) hj1
      exact ⟨st.topIdx[j - 1], hidx_i, hidx, hi,
        by rw [Array.getElem_push]; simp [hprev, hj0, show j - 1 < st.topIdx.size by omega],
        by rw [Array.getElem_push]; simp [hpile, hidx_i, hpile_eq]; omega,
        by rw [← htop_eq]; exact hj_lt (j - 1) hj1 (by omega)⟩
  · intro u v hu hv hua hva huv hpuv; rw [Array.getElem_push, Array.getElem_push] at hpuv
    by_cases hvi : v < i
    · simp only [hpile, show u < i by omega, hvi, ↓reduceDIte] at hpuv
      exact inv.hpile_dec u v (by omega) hvi hua hva huv hpuv
    · obtain rfl : i = v := (by omega); have hui : u < i := (by omega)
      simp only [hpile, hui, lt_self_iff_false, ↓reduceDIte] at hpuv
      obtain ⟨hp_u, _, hle_u⟩ := inv.hpile_bound u hui
      exact (Nat.eq_or_lt_of_le hpuv).elim
        (fun h ↦ le_trans (hj_ge (by omega)) (by simpa [h] using hle_u))
        fun h ↦ le_trans (hj_ge (by omega))
          (le_trans (le_of_lt (inv.htops_mono j _ (by omega) hp_u h)) hle_u)
private theorem patienceRun_inv [LinearOrder α] (a : Array α) (n : ℕ) (hn : n ≤ a.size) :
    PatienceInv a n (patienceRun a n) := by
  induction n with
  | zero => rw [patienceRun]; exact ⟨Nat.zero_le _, rfl, rfl, rfl,
      fun _ _ hu ↦ False.elim (Nat.not_lt_zero _ hu), fun _ hj ↦ False.elim (Nat.not_lt_zero _ hj),
      fun _ hu ↦ False.elim (Nat.not_lt_zero _ hu), fun _ hu ↦ False.elim (Nat.not_lt_zero _ hu),
      fun _ _ hu ↦ False.elim (Nat.not_lt_zero _ hu)⟩
  | succ n ih =>
    have hlt : n < a.size := hn; have inv := ih (by omega)
    rw [patienceRun]; simp only [hlt, ↓reduceDIte]; set st := patienceRun a n
    obtain ⟨_, hlb_hi, hlb_lt, hlb_ge⟩ := patienceLowerBoundAux_spec st.tops a[n] st.tops.size 0
      st.tops.size (by omega) (Nat.zero_le _) le_rfl inv.htops_mono
    exact patienceInv_step st hlt inv hlb_hi (fun u _ huj ↦ hlb_lt u (Nat.zero_le _) huj) hlb_ge
private theorem chainNode_spec [LinearOrder α] (a : Array α) (st : PatienceState α)
    (inv : PatienceInv a a.size st) (k cur : ℕ)
    (hcur : cur < a.size) (hpile : st.pileOf[cur]'(by rw [inv.hpile_sz]; exact hcur) = k) :
    (∀ (d : ℕ) (_hd : d ≤ k), ∃ (hnd : chainNode st.prevIdx d cur < a.size),
        st.pileOf[chainNode st.prevIdx d cur]'(by rw [inv.hpile_sz]; exact hnd) = k - d) ∧
    (∀ (d : ℕ) (_hd : d < k), let u := chainNode st.prevIdx (d + 1) cur
      let v := chainNode st.prevIdx d cur
      u < v ∧ ∃ (hu : u < a.size) (hv : v < a.size), a[u] < a[v]) := by
  have _hpile_sz := inv.hpile_sz; have hprev_sz := inv.hprev_sz; induction k generalizing cur with
  | zero => refine ⟨fun d hd ↦ ?_, fun _ hd ↦ False.elim (by omega)⟩
            obtain rfl : d = 0 := (by omega); exact ⟨hcur, hpile⟩
  | succ k' ih =>
    obtain ⟨prev, hprev_lt, hprev_a, _, hprev_eq, hpile_prev, halt_prev⟩ :=
      inv.hchain cur (by omega) k' hpile
    have hprev_get : st.prevIdx[cur]? = some (some prev) := by
      rw [Array.getElem?_eq_getElem (by omega), hprev_eq]
    obtain ⟨ih1, ih2⟩ := ih prev hprev_a hpile_prev; refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
    · cases d with
      | zero => exact ⟨hcur, hpile⟩
      | succ d' => simp only [chainNode, hprev_get]; obtain ⟨hnd, hp_nd⟩ := ih1 d' (by omega)
                   exact ⟨hnd, by rw [hp_nd]; omega⟩
    · cases d with
      | zero => simp only [chainNode, hprev_get]; exact ⟨hprev_lt, hprev_a, hcur, halt_prev⟩
      | succ d' => simp only [chainNode, hprev_get]; exact ih2 d' (by omega)
private theorem chainNode_mono [LinearOrder α] (a : Array α) (st : PatienceState α)
    (inv : PatienceInv a a.size st) (k cur : ℕ)
    (hcur : cur < a.size) (hpile : st.pileOf[cur]'(by rw [inv.hpile_sz]; exact hcur) = k) :
    ∀ d₁ d₂, d₁ < d₂ → d₂ ≤ k → let u := chainNode st.prevIdx d₂ cur
      let v := chainNode st.prevIdx d₁ cur
      u < v ∧ ∃ (hu : u < a.size) (hv : v < a.size), a[u] < a[v] := by
  have hadj := (chainNode_spec a st inv k cur hcur hpile).2
  intro d₁ d₂ h12 h2k; induction hdiff : d₂ - d₁ generalizing d₁ d₂ with
  | zero => omega
  | succ _ ih =>
    rcases Nat.eq_or_lt_of_le (by omega : d₁ + 1 ≤ d₂) with rfl | hlt
    · exact hadj d₁ (by omega)
    · obtain ⟨hu1, ha1, ha2, halt1⟩ := hadj d₁ (by omega)
      obtain ⟨hu2, ha3, _, halt2⟩ := ih (d₁ + 1) d₂ hlt h2k (by omega)
      exact ⟨Nat.lt_trans hu2 hu1, ha3, ha2, lt_trans halt2 halt1⟩
private theorem patienceIncFromState_spec [LinearOrder α] (a : Array α) (st : PatienceState α)
    (inv : PatienceInv a a.size st) : (patienceIncFromState st).size = st.tops.size ∧
      IsStrictlyIncreasingSubseq a (patienceIncFromState st) := by
  have htop := inv.htop_sz; unfold patienceIncFromState
  by_cases hp : 0 < st.tops.size <;> simp only [hp, ↓reduceDIte]
  · have hti : st.tops.size - 1 < st.topIdx.size := (by omega); simp only [hti, ↓reduceDIte]
    obtain ⟨hidx, _, _, hpile_eq⟩ := inv.htop_link (st.tops.size - 1) (by omega)
    have hnd := (chainNode_spec a st inv _ _ hidx hpile_eq).1
    have hmono := chainNode_mono a st inv _ _ hidx hpile_eq
    refine ⟨by simp, fun m hm ↦ ?_, fun k₁ k₂ hk₁ hk₂ hlt ↦ ?_, fun k₁ k₂ hk₁ hk₂ _ _ hlt ↦ ?_⟩
    · simp only [Array.size_ofFn] at hm; simp only [Array.getElem_ofFn]; exact (hnd _ (by omega)).1
    · simp only [Array.size_ofFn] at hk₁ hk₂; simp only [Array.getElem_ofFn]
      exact (hmono (st.tops.size - 1 - k₂) (st.tops.size - 1 - k₁) (by omega) (by omega)).1
    · simp only [Array.size_ofFn] at hk₁ hk₂; simp only [Array.getElem_ofFn]
      exact (hmono (st.tops.size - 1 - k₂) (st.tops.size - 1 - k₁) (by omega) (by omega)).2.2.2
  · exact ⟨by simp; omega, isStrictlyIncreasingSubseq_empty a⟩
/-- The pile-top array `patiencePiles a` is strictly increasing. -/
theorem patiencePiles_strictMono [LinearOrder α] (a : Array α) :
    ∀ (u v : ℕ) (hu : u < (patiencePiles a).size) (hv : v < (patiencePiles a).size),
      u < v → (patiencePiles a)[u] < (patiencePiles a)[v] :=
  (patienceRun_inv a a.size le_rfl).htops_mono
/-- Length of `patienceIncreasingSubseq a` equals `(patiencePiles a).size`. -/
@[simp] theorem patienceIncreasingSubseq_size [LinearOrder α] (a : Array α) :
    (patienceIncreasingSubseq a).size = (patiencePiles a).size :=
  (patienceIncFromState_spec a (patienceRun a a.size) (patienceRun_inv a a.size le_rfl)).1
/-- `patienceIncreasingSubseq a` is a valid strictly increasing subsequence of `a`. -/
theorem patienceIncreasingSubseq_isStrictlyIncreasing [LinearOrder α] (a : Array α) :
    IsStrictlyIncreasingSubseq a (patienceIncreasingSubseq a) :=
  (patienceIncFromState_spec a (patienceRun a a.size) (patienceRun_inv a a.size le_rfl)).2
/-- **Schensted Patience Sorting Theorem**: `(patiencePiles a).size = longestIncreasingLen a`. -/
theorem patienceSorting_eq_longestIncreasingLen [LinearOrder α] (a : Array α) :
    (patiencePiles a).size = longestIncreasingLen a := by
  symm; rw [longestIncreasingLen_eq_iff]
  refine ⟨⟨patienceIncreasingSubseq a, patienceIncreasingSubseq_size a,
    patienceIncreasingSubseq_isStrictlyIncreasing a⟩, fun idx hidx ↦ ?_⟩
  have inv := patienceRun_inv a a.size le_rfl; set st := patienceRun a a.size
  have hpile := inv.hpile_sz
  let f : Fin idx.size → Fin st.tops.size := fun k ↦
    ⟨st.pileOf[idx[k.1]]'(by rw [hpile]; exact hidx.1 k.1 k.2),
      (inv.hpile_bound idx[k.1] (hidx.1 k.1 k.2)).1⟩
  have hmono : StrictMono f := fun k₁ k₂ hlt ↦ by
    change st.pileOf[idx[k₁.1]]'(by rw [hpile]; exact hidx.1 k₁.1 k₁.2) <
      st.pileOf[idx[k₂.1]]'(by rw [hpile]; exact hidx.1 k₂.1 k₂.2)
    by_contra hle; exact absurd (hidx.getElem_lt k₁.2 k₂.2 hlt) (not_lt_of_ge (inv.hpile_dec
      idx[k₁.1] idx[k₂.1] (hidx.1 k₁.1 k₁.2) (hidx.1 k₂.1 k₂.2) (hidx.1 k₁.1 k₁.2)
      (hidx.1 k₂.1 k₂.2) (hidx.2.1 k₁.1 k₂.1 k₁.2 k₂.2 hlt) (Nat.le_of_not_lt hle)))
  simpa [patiencePiles, st] using Fintype.card_le_of_injective f hmono.injective
/-- **Erdős–Szekeres Monotone Subsequence Theorem via Patience Sorting**: any array `a : Array α`
of length at least `r * s + 1` contains either a strictly increasing subsequence of length
`r + 1` or a weakly decreasing subsequence of length `s + 1`. -/
theorem erdosSzekeres_monotoneSubseq [LinearOrder α] (r s : ℕ) {a : Array α}
    (ha : r * s + 1 ≤ a.size) :
    (∃ idx : Array ℕ, idx.size = r + 1 ∧ IsStrictlyIncreasingSubseq a idx) ∨
    (∃ idx : Array ℕ, idx.size = s + 1 ∧ IsWeaklyDecreasingSubseq a idx) := by
  have inv := patienceRun_inv a a.size le_rfl; set st := patienceRun a a.size
  have hpile := inv.hpile_sz
  by_cases hr : r + 1 ≤ st.tops.size
  · refine Or.inl ⟨Array.ofFn (fun k : Fin (r + 1) ↦ (patienceIncreasingSubseq a)[k.1]'(by
      rw [patienceIncreasingSubseq_size, patiencePiles]; exact Nat.lt_of_lt_of_le k.2 hr)), by simp,
        ?_⟩
    have hsub := patienceIncreasingSubseq_isStrictlyIncreasing a
    exact ⟨fun k _ ↦ by simp only [Array.getElem_ofFn]; exact hsub.1 k _,
      fun k₁ k₂ _ _ hlt ↦ by simp only [Array.getElem_ofFn]; exact hsub.2.1 k₁ k₂ _ _ hlt,
      fun k₁ k₂ _ _ _ _ hlt ↦ by simp only [Array.getElem_ofFn]; exact hsub.getElem_lt _ _ hlt⟩
  · right; have hcard_lt : Fintype.card (Fin st.tops.size) * s < Fintype.card (Fin a.size) := by
      simp only [Fintype.card_fin]
      have hmul : st.tops.size * s ≤ r * s := Nat.mul_le_mul_right s (by omega); omega
    let f : Fin a.size → Fin st.tops.size := fun u ↦
      ⟨st.pileOf[u.1]'(by rw [hpile]; exact u.2), (inv.hpile_bound u.1 u.2).1⟩
    obtain ⟨j, _⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := f) hcard_lt
    set S : Finset (Fin a.size) := Finset.univ.filter (fun u ↦ f u = j)
    let g : Fin S.card ↪o Fin a.size := S.orderEmbOfFin rfl
    refine ⟨Array.ofFn (fun k : Fin (s + 1) ↦ (g ⟨k.1, by omega⟩).1), by simp,
      fun k hk ↦ ?_, fun k₁ k₂ hk₁ hk₂ hlt ↦ ?_, fun k₁ k₂ hk₁ hk₂ _ _ hlt ↦ ?_⟩
    · simp only [Array.size_ofFn] at hk; simp only [Array.getElem_ofFn]; exact (g ⟨k, by omega⟩).2
    · simp only [Array.size_ofFn] at hk₁ hk₂; simp only [Array.getElem_ofFn]
      exact g.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hlt)
    · simp only [Array.size_ofFn] at hk₁ hk₂; simp only [Array.getElem_ofFn]
      have hm1 := (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨k₁, by omega⟩)).2
      have hm2 := (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨k₂, by omega⟩)).2
      exact inv.hpile_dec _ _ (g _).2 (g _).2 (g _).2 (g _).2
        (g.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hlt))
        (Nat.le_of_eq ((Fin.mk.inj hm2).trans (Fin.mk.inj hm1).symm))
/-- Equivalence between `IsStrictlyIncreasingSubseq a idx` of size `k` and `Fin k ↪o Fin a.size`. -/
theorem isStrictlyIncreasingSubseq_iff_orderEmbedding [Preorder α] (a : Array α) (k : ℕ) :
    (∃ idx : Array ℕ, idx.size = k ∧ IsStrictlyIncreasingSubseq a idx) ↔
      ∃ g : Fin k ↪o Fin a.size, StrictMono (fun i ↦ a[(g i).1]) := by
  constructor
  · rintro ⟨idx, rfl, hidx⟩
    exact ⟨OrderEmbedding.ofStrictMono (fun i ↦ ⟨idx[i.1], hidx.1 i.1 i.2⟩)
      (fun i₁ i₂ hlt ↦ hidx.2.1 i₁.1 i₂.1 i₁.2 i₂.2 hlt),
        fun i₁ i₂ hlt ↦ hidx.getElem_lt i₁.2 i₂.2 hlt⟩
  · rintro ⟨g, hg⟩; refine ⟨Array.ofFn (fun i : Fin k ↦ (g i).1), by simp,
      fun i hi ↦ by simp only [Array.size_ofFn] at hi; simp [(g ⟨i, hi⟩).2],
      fun i₁ i₂ hi₁ hi₂ hlt ↦ by simp only [Array.size_ofFn] at hi₁ hi₂
                                 simp [g.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hlt)],
      fun i₁ i₂ hi₁ hi₂ _ _ hlt ↦ by simp only [Array.size_ofFn] at hi₁ hi₂
                                     simpa using hg (Fin.mk_lt_mk.mpr hlt)⟩
/-- Equivalence between `IsWeaklyDecreasingSubseq a idx` of size `k` and `Fin k ↪o Fin a.size`. -/
theorem isWeaklyDecreasingSubseq_iff_orderEmbedding [Preorder α] (a : Array α) (k : ℕ) :
    (∃ idx : Array ℕ, idx.size = k ∧ IsWeaklyDecreasingSubseq a idx) ↔
      ∃ g : Fin k ↪o Fin a.size, Antitone (fun i ↦ a[(g i).1]) := by
  constructor
  · rintro ⟨idx, rfl, hidx⟩
    refine ⟨OrderEmbedding.ofStrictMono (fun i ↦ ⟨idx[i.1], hidx.1 i.1 i.2⟩)
      (fun i₁ i₂ hlt ↦ hidx.2.1 i₁.1 i₂.1 i₁.2 i₂.2 hlt), fun i₁ i₂ hle ↦ ?_⟩
    exact hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun hlt ↦ hidx.getElem_le i₁.2 i₂.2 hlt)
  · rintro ⟨g, hg⟩; refine ⟨Array.ofFn (fun i : Fin k ↦ (g i).1), by simp,
      fun i hi ↦ by simp only [Array.size_ofFn] at hi; simp [(g ⟨i, hi⟩).2],
      fun i₁ i₂ hi₁ hi₂ hlt ↦ by simp only [Array.size_ofFn] at hi₁ hi₂
                                 simp [g.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hlt)],
      fun i₁ i₂ hi₁ hi₂ _ _ hlt ↦ by simp only [Array.size_ofFn] at hi₁ hi₂
                                     simpa using hg (le_of_lt (Fin.mk_lt_mk.mpr hlt))⟩
/-- Order-embedding Erdős–Szekeres theorem deduced from `erdosSzekeres_monotoneSubseq`. -/
theorem erdosSzekeres_orderEmbedding_of_patience [LinearOrder α] (r s : ℕ) {a : Array α}
    (ha : r * s + 1 ≤ a.size) :
    (∃ g : Fin (r + 1) ↪o Fin a.size, StrictMono (fun i ↦ a[(g i).1])) ∨
    (∃ h : Fin (s + 1) ↪o Fin a.size, Antitone (fun i ↦ a[(h i).1])) := by
  rw [← isStrictlyIncreasingSubseq_iff_orderEmbedding a (r + 1),
    ← isWeaklyDecreasingSubseq_iff_orderEmbedding a (s + 1)]
  exact erdosSzekeres_monotoneSubseq r s ha
/-- Cross-check: `erdosSzekeres_monotoneSubseq` implies the canonical `PaperLib` order-embedding
Erdős–Szekeres theorem for `Fin a.size → α`. -/
theorem erdosSzekeres_orderEmbedding_crossCheck [LinearOrder α] (r s : ℕ) {a : Array α}
    (ha : r * s + 1 ≤ a.size) :
    (∃ g : Fin (r + 1) ↪o Fin a.size, StrictMono ((fun k : Fin a.size ↦ a[k.1]) ∘ g)) ∨
    (∃ h : Fin (s + 1) ↪o Fin a.size, Antitone ((fun k : Fin a.size ↦ a[k.1]) ∘ h)) :=
  exists_strictMono_or_antitone_of_le (by simpa using ha) (fun k : Fin a.size ↦ a[k.1])

end PatienceLIS

/-! ## Section 4: Concrete Witnesses on `Array ℕ` and `Array Char` -/

section Witnesses
private theorem decide_weaklyDec {a idx : Array ℕ}
    (h1 : ∀ k : Fin idx.size, idx[k.1] < a.size)
    (h2 : ∀ k₁ k₂ : Fin idx.size, k₁ < k₂ → idx[k₁.1] < idx[k₂.1])
    (h3 : ∀ k₁ k₂ : Fin idx.size, k₁ < k₂ → a[idx[k₂.1]]'(h1 k₂) ≤ a[idx[k₁.1]]'(h1 k₁)) :
    IsWeaklyDecreasingSubseq a idx :=
  ⟨fun k hk ↦ h1 ⟨k, hk⟩, fun k₁ k₂ hk₁ hk₂ h ↦ h2 ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h,
   fun k₁ k₂ hk₁ hk₂ _ _ h ↦ h3 ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h⟩
/-- Concrete KMP prefix-table and maximal proper border witness on `Array Char`. -/
theorem kmpWitness_prefixFunction :
    let pat : Array Char := #['a', 'b', 'a', 'b', 'a', 'c', 'a']
    kmpPrefixFunction pat = #[0, 0, 1, 2, 3, 0, 1] ∧ IsBorder pat 5 3 ∧ maxBorderLen pat 5 = 3 := by
  intro pat; have hpi : kmpPrefixFunction pat = #[0, 0, 1, 2, 3, 0, 1] := by
    unfold kmpPrefixFunction; decide
  have hmax : maxBorderLen pat 5 = 3 := by
    have h := (kmpPrefixFunction_borderMaximal pat).2 4 (by decide)
    have hidx : ∀ arr : Array ℕ, arr = #[0, 0, 1, 2, 3, 0, 1] →
        ∀ hlt : 4 < arr.size, arr[4]'hlt = 3 := by rintro arr rfl _; rfl
    exact h.symm.trans (hidx _ hpi _)
  refine ⟨hpi, ?_, hmax⟩; rw [← hmax]; exact isBorder_maxBorderLen (by decide) (by decide)
/-- Concrete KMP pattern-matching witness on `Array Char` verifying all match positions. -/
theorem kmpWitness_matchPositions :
    let pat : Array Char := #['a', 'b', 'a']
    let text : Array Char := #['a', 'b', 'a', 'b', 'a', 'c', 'a', 'b', 'a']
    kmpMatchPositions pat text = #[0, 2, 6] ∧ 0 ∈ (kmpMatchPositions pat text).toList ∧
      2 ∈ (kmpMatchPositions pat text).toList ∧ 6 ∈ (kmpMatchPositions pat text).toList ∧
      1 ∉ (kmpMatchPositions pat text).toList := by
  unfold kmpMatchPositions kmpPrefixFunction; decide
/-- Concrete KMP comparison-count witness on `Array ℕ` verifying the `≤ 2 * n` bound. -/
theorem kmpWitness_comparisons :
    let pat : Array ℕ := #[1, 2, 1, 2, 1]
    let text : Array ℕ := #[1, 2, 1, 3, 1, 2, 1, 2, 1, 2, 1]
    kmpPrefixComparisons pat ≤ 2 * pat.size ∧ kmpSearchComparisons pat text ≤ 2 * text.size :=
  kmpComparisonCount_le_two_mul #[1, 2, 1, 2, 1] #[1, 2, 1, 3, 1, 2, 1, 2, 1, 2, 1]
/-- Concrete Gusfield `Z`-array and minimal period witness on `Array ℕ`. -/
theorem zWitness_array_and_period :
    let w : Array ℕ := #[1, 2, 1, 2, 1, 2]
    zFunctionArray w = #[0, 0, 4, 0, 2, 0] ∧ IsArrayPeriod w 2 ∧ ¬ IsArrayPeriod w 3 ∧
      zMinimalPeriod w = 2 ∧ minimalArrayPeriod w = 2 ∧ List.minimalPeriod w.toList = 2 := by
  intro w; have hz : zFunctionArray w = #[0, 0, 4, 0, 2, 0] := by unfold zFunctionArray; decide
  have hzmin : zMinimalPeriod w = 2 := by unfold zMinimalPeriod zFunctionArray; decide
  have hp2 : IsArrayPeriod w 2 := by
    rw [isArrayPeriod_iff_zFunction_lt (by decide) (by decide)]
    have h2 : ∀ arr : Array ℕ, arr = #[0, 0, 4, 0, 2, 0] →
        ∀ hlt : 2 < arr.size, arr[2]'hlt = 4 := by rintro arr rfl _; rfl
    rw [h2 _ hz _]; decide
  have hnp3 : ¬ IsArrayPeriod w 3 := by
    rw [isArrayPeriod_iff_zFunction_lt (by decide) (by decide)]
    have h3 : ∀ arr : Array ℕ, arr = #[0, 0, 4, 0, 2, 0] →
        ∀ hlt : 3 < arr.size, arr[3]'hlt = 0 := by rintro arr rfl _; rfl
    rw [h3 _ hz _]; decide
  exact ⟨hz, hp2, hnp3, hzmin, (minimalPeriod_eq_of_zFunction w).trans hzmin,
    (listMinimalPeriod_eq_zMinimalPeriod w).trans hzmin⟩
/-- Concrete Gusfield `Z`-array comparison-count witness on `Array ℕ`. -/
theorem zWitness_comparisons :
    let w : Array ℕ := #[1, 2, 1, 3, 1, 2, 1]
    zFunctionArray w = #[0, 0, 1, 0, 3, 0, 1] ∧
      zFunctionComparisons w ≤ 2 * w.size ∧ minimalArrayPeriod w = 4 := by
  intro w; have hz : zFunctionArray w = #[0, 0, 1, 0, 3, 0, 1] := by unfold zFunctionArray; decide
  have hmin : minimalArrayPeriod w = 4 := by
    rw [minimalPeriod_eq_of_zFunction]; unfold zMinimalPeriod zFunctionArray; decide
  exact ⟨hz, zFunctionComparisons_le w, hmin⟩
/-- Concrete patience-sorting longest strictly increasing subsequence witness on `Array ℕ`. -/
theorem patienceWitness_lis :
    let seq : Array ℕ := #[8, 3, 9, 4, 10, 5]
    patiencePiles seq = #[3, 4, 5] ∧ patienceIncreasingSubseq seq = #[1, 3, 5] ∧
      IsStrictlyIncreasingSubseq seq #[1, 3, 5] ∧ longestIncreasingLen seq = 3 := by
  intro seq; have hp : patiencePiles seq = #[3, 4, 5] := by unfold patiencePiles; decide
  have hsub_eq : patienceIncreasingSubseq seq = #[1, 3, 5] := by
    unfold patienceIncreasingSubseq patienceIncFromState; decide
  have hsub : IsStrictlyIncreasingSubseq seq #[1, 3, 5] := by
    rw [← hsub_eq]; exact patienceIncreasingSubseq_isStrictlyIncreasing seq
  exact ⟨hp, hsub_eq, hsub, by rw [← patienceSorting_eq_longestIncreasingLen, hp]; decide⟩
/-- Concrete Erdős–Szekeres monotone subsequence witnesses on `Array ℕ`. -/
theorem erdosSzekeresWitness :
    let seq1 : Array ℕ := #[4, 3, 2, 1, 8, 7, 6, 5, 9]
    let seq2 : Array ℕ := #[6, 5, 4, 3, 2]
    (patienceIncreasingSubseq seq1).size = 3 ∧
      IsStrictlyIncreasingSubseq seq1 (patienceIncreasingSubseq seq1) ∧
      #[0, 1, 2].size = 3 ∧ IsWeaklyDecreasingSubseq seq2 #[0, 1, 2] :=
  ⟨by unfold patienceIncreasingSubseq patienceIncFromState; decide,
   patienceIncreasingSubseq_isStrictlyIncreasing #[4, 3, 2, 1, 8, 7, 6, 5, 9],
   by decide, decide_weaklyDec (by decide) (by decide) (by decide)⟩

end Witnesses

end PaperLib.Array
