module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Palindrome

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Infinite Words, Letter Densities, and the Altman–Gaujal–Hordijk Conjecture

Reusable theory (under standard Lean axioms) of slice letter counts, `C`-balanced right-infinite
words (`ℕ → α`) over arbitrary alphabets, asymptotic letter densities and uniform discrepancy
bounds, dyadic `(k, 2)`-power densities and palindromic Zimin periodic words, the
Altman–Gaujal–Hordijk conjecture (Altman, Gaujal, and Hordijk, *J. ACM* 47 (2000), 752–775), its
unconditional `k = 1` base case, and failure of its `k = 2` analogue via `(0, 0, 0, 1)^ω`.

## Main declarations

* `InfiniteWord.letterSliceCount`, `InfiniteWord.IsBalanced`, `InfiniteWord.IsBalanced.mono`,
  `InfiniteWord.IsBalanced.shift`, `InfiniteWord.IsBalanced.letterSliceCount_le_of_le`,
  `InfiniteWord.IsBalanced.one_le_letterSliceCount_of_two_le`.
* `InfiniteWord.HasLetterDensity`, `InfiniteWord.letterDensity`,
  `InfiniteWord.HasLetterDensity.unique`, `InfiniteWord.hasLetterDensity_shift_iff`,
  `InfiniteWord.sum_hasLetterDensity_eq_one`, `InfiniteWord.hasLetterDensity_of_periodic`,
  `InfiniteWord.hasLetterDensity_of_eventually_periodic`,
  `InfiniteWord.IsBalanced.hasLetterDensity`,
  `InfiniteWord.IsBalanced.abs_letterSliceCount_sub_mul_letterDensity_le`,
  `InfiniteWord.IsBalanced.exists_pos_forall_one_le_letterSliceCount`.
* `InfiniteWord.twoPowerDensity`, `InfiniteWord.strictAnti_twoPowerDensity`,
  `InfiniteWord.sum_twoPowerDensity`, `InfiniteWord.ziminBlock`, `InfiniteWord.ziminPeriod`,
  `InfiniteWord.palindrome_ziminPeriod`, `InfiniteWord.ziminWord`,
  `InfiniteWord.isBalanced_ziminWord`, `InfiniteWord.hasLetterDensity_ziminWord`,
  `InfiniteWord.AltmanGaujalHordijkConjectureAt`, `InfiniteWord.AltmanGaujalHordijkConjecture`,
  `InfiniteWord.altmanGaujalHordijkConjectureAt_one`.
* `InfiniteWord.counterexampleWordTwo`, `InfiniteWord.counterexampleDensityTwo`,
  `InfiniteWord.isBalanced_counterexampleWordTwo`,
  `InfiniteWord.hasLetterDensity_counterexampleWordTwo`,
  `InfiniteWord.exists_no_gt_between_counterexampleWordTwo`,
  `InfiniteWord.counterexampleDensityTwo_ne_twoPowerDensity`,
  `InfiniteWord.not_altmanGaujalHordijkConjectureAt_two`.
-/

@[expose] public section

open Filter

namespace InfiniteWord

/-! ### 1. Slice Letter Counts and `C`-Balancedness -/

section SliceCountAndBalance

variable {α : Type*}

/-- Number of occurrences of `a` in the contiguous window `[i, i + n)` of `w : ℕ → α`. -/
noncomputable def letterSliceCount (w : ℕ → α) (a : α) (i n : ℕ) : ℕ :=
  {j : ℕ | j < n ∧ w (i + j) = a}.ncard

theorem letterSliceCount_def (w : ℕ → α) (a : α) (i n : ℕ) :
    letterSliceCount w a i n = {j : ℕ | j < n ∧ w (i + j) = a}.ncard := rfl

/-- Finset filter representation of `letterSliceCount` when `w (i + ·) = a` is decidable. -/
theorem letterSliceCount_eq_card_filter (w : ℕ → α) (a : α) (i n : ℕ)
    [DecidablePred fun j ↦ w (i + j) = a] :
    letterSliceCount w a i n = ((Finset.range n).filter fun j ↦ w (i + j) = a).card := by
  rw [letterSliceCount, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]

@[simp, grind =] theorem letterSliceCount_zero (w : ℕ → α) (a : α) (i : ℕ) :
    letterSliceCount w a i 0 = 0 := by
  classical
  simp only [letterSliceCount_eq_card_filter, Finset.range_zero, Finset.filter_empty,
    Finset.card_empty]

@[simp, grind =] theorem letterSliceCount_succ (w : ℕ → α) (a : α) (i n : ℕ)
    [Decidable (w (i + n) = a)] :
    letterSliceCount w a i (n + 1) =
      letterSliceCount w a i n + if w (i + n) = a then 1 else 0 := by
  classical
  simp only [letterSliceCount_eq_card_filter, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, Finset.mem_range]; omega)]
  · rw [Nat.add_zero]

/-- Letter count on a slice of length `1`. -/
theorem letterSliceCount_one (w : ℕ → α) (a : α) (i : ℕ) [Decidable (w i = a)] :
    letterSliceCount w a i 1 = if w i = a then 1 else 0 := by
  classical
  rw [letterSliceCount_succ, letterSliceCount_zero, Nat.zero_add]
  by_cases h : w i = a <;> simp [h]

/-- Additivity of `letterSliceCount` across concatenated contiguous slices. -/
theorem letterSliceCount_add (w : ℕ → α) (a : α) (i m n : ℕ) :
    letterSliceCount w a i (m + n) =
      letterSliceCount w a i m + letterSliceCount w a (i + m) n := by
  classical
  induction n with
  | zero => simp only [Nat.add_zero, letterSliceCount_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, letterSliceCount_succ, ih, letterSliceCount_succ]
    have h1 : i + (m + n) = i + m + n := by omega
    rw [Nat.add_assoc]
    congr 2
    by_cases h : w (i + m + n) = a <;> simp [h1, h]

/-- The count of any letter in a slice of length `n` is at most `n`. -/
theorem letterSliceCount_le (w : ℕ → α) (a : α) (i n : ℕ) : letterSliceCount w a i n ≤ n := by
  classical
  rw [letterSliceCount_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-- Monotonicity of `letterSliceCount` in the window length `n`. -/
theorem letterSliceCount_mono (w : ℕ → α) (a : α) (i : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    letterSliceCount w a i n₁ ≤ letterSliceCount w a i n₂ := by
  rw [show n₂ = n₁ + (n₂ - n₁) by omega, letterSliceCount_add]
  exact Nat.le_add_right _ _

/-- Over a finite alphabet `α`, summing `letterSliceCount` over all letters yields `n`. -/
theorem sum_letterSliceCount_univ [Fintype α] (w : ℕ → α) (i n : ℕ) :
    ∑ a : α, letterSliceCount w a i n = n := by
  classical
  induction n with
  | zero => simp only [letterSliceCount_zero, Finset.sum_const_zero]
  | succ n ih =>
    simp only [letterSliceCount_succ, Finset.sum_add_distrib, ih]
    have h1 : ∑ a : α, (if w (i + n) = a then 1 else 0) = 1 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h1]

/-- Shift compatibility of `letterSliceCount`. -/
theorem letterSliceCount_shift (w : ℕ → α) (s : ℕ) (a : α) (i n : ℕ) :
    letterSliceCount (fun k ↦ w (k + s)) a i n = letterSliceCount w a (i + s) n := by
  classical
  induction n with
  | zero => simp only [letterSliceCount_zero]
  | succ n ih =>
    rw [letterSliceCount_succ, letterSliceCount_succ, ih]
    congr 1
    by_cases h : w (i + s + n) = a <;>
      simp [show i + n + s = i + s + n by omega, h]

/-- `letterSliceCount` agrees with `List.count` on `infSlice` whenever `α` has decidable equality.
-/
theorem letterSliceCount_eq_count_infSlice [DecidableEq α] (w : ℕ → α) (a : α) (i n : ℕ) :
    letterSliceCount w a i n = (infSlice w i n).count a := by
  induction n with
  | zero => simp only [letterSliceCount_zero, infSlice_zero, List.count_nil]
  | succ n ih =>
    rw [letterSliceCount_succ, ih, infSlice_add w i n 1, infSlice_one, List.count_append,
      List.count_singleton]
    congr 1
    by_cases h : w (i + n) = a <;> simp [h]

/-- If `w` vanishes on `a` throughout `[i, i + n)`, then `letterSliceCount w a i n = 0`. -/
theorem letterSliceCount_eq_zero_iff {w : ℕ → α} {a : α} {i n : ℕ} :
    letterSliceCount w a i n = 0 ↔ ∀ j < n, w (i + j) ≠ a := by
  classical
  simp only [letterSliceCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_range]

/-- Two distinct occurrences of `a` inside `[i, i + n)` force `2 ≤ letterSliceCount w a i n`. -/
theorem two_le_letterSliceCount_of_lt {w : ℕ → α} {a : α} {i n j₁ j₂ : ℕ}
    (hj₁ : j₁ < j₂) (hj₂ : j₂ < n) (h₁ : w (i + j₁) = a) (h₂ : w (i + j₂) = a) :
    2 ≤ letterSliceCount w a i n := by
  classical
  rw [letterSliceCount_eq_card_filter]
  have hsub : ({j₁, j₂} : Finset ℕ) ⊆ (Finset.range n).filter fun j ↦ w (i + j) = a := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hx with rfl | rfl
    · exact ⟨by omega, h₁⟩
    · exact ⟨hj₂, h₂⟩
  exact (Finset.card_pair hj₁.ne).symm.trans_le (Finset.card_le_card hsub)

/-- A right-infinite word `w : ℕ → α` is `C`-balanced if for every letter `a` and length `n`, any
two contiguous slices of length `n` differ in `a`-count by at most `C`. -/
def IsBalanced (w : ℕ → α) (C : ℕ) : Prop :=
  ∀ (a : α) (n i j : ℕ), letterSliceCount w a i n ≤ letterSliceCount w a j n + C

theorem isBalanced_def (w : ℕ → α) (C : ℕ) :
    IsBalanced w C =
      ∀ (a : α) (n i j : ℕ), letterSliceCount w a i n ≤ letterSliceCount w a j n + C := rfl

@[simp, grind =] theorem isBalanced_iff {w : ℕ → α} {C : ℕ} :
    IsBalanced w C ↔
      ∀ (a : α) (n i j : ℕ), letterSliceCount w a i n ≤ letterSliceCount w a j n + C := Iff.rfl

/-- Monotonicity of `IsBalanced` in the balance constant `C`. -/
theorem IsBalanced.mono {w : ℕ → α} {C₁ C₂ : ℕ} (hw : IsBalanced w C₁) (hC : C₁ ≤ C₂) :
    IsBalanced w C₂ := fun a n i j ↦ (hw a n i j).trans (Nat.add_le_add_left hC _)

/-- Shift invariance of `IsBalanced`. -/
theorem IsBalanced.shift {w : ℕ → α} {C : ℕ} (hw : IsBalanced w C) (s : ℕ) :
    IsBalanced (fun n ↦ w (n + s)) C := fun a n i j ↦ by
  simp only [letterSliceCount_shift]
  exact hw a n (i + s) (j + s)

/-- Window-length comparison for `C`-balanced words: if `n₁ ≤ n₂`, then any slice of length `n₁`
has `a`-count at most `C` more than any slice of length `n₂`. -/
theorem IsBalanced.letterSliceCount_le_of_le {w : ℕ → α} {C : ℕ} (hw : IsBalanced w C)
    (a : α) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (i j : ℕ) :
    letterSliceCount w a i n₁ ≤ letterSliceCount w a j n₂ + C :=
  (hw a n₁ i j).trans (Nat.add_le_add_right (letterSliceCount_mono w a j hn) C)

/-- If `w` is `1`-balanced, `n₁ ≤ n₂`, and `2 ≤ letterSliceCount w a i n₁`, then every slice of
length `n₂` contains at least one `a`. -/
theorem IsBalanced.one_le_letterSliceCount_of_two_le {w : ℕ → α} (hw : IsBalanced w 1)
    {a : α} {n₁ n₂ i : ℕ} (hn : n₁ ≤ n₂) (h2 : 2 ≤ letterSliceCount w a i n₁) (j : ℕ) :
    1 ≤ letterSliceCount w a j n₂ := by
  have hle := hw.letterSliceCount_le_of_le a hn i j
  omega

end SliceCountAndBalance

/-! ### 2. Asymptotic Letter Densities and Uniform Discrepancy -/

section LetterDensity

variable {α : Type*}

/-- Letter `a` has asymptotic density `r` in `w : ℕ → α` if
`(letterSliceCount w a 0 n : ℝ) / n → r` as `n → ∞`. -/
def HasLetterDensity (w : ℕ → α) (a : α) (r : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (letterSliceCount w a 0 n : ℝ) / (n : ℝ)) Filter.atTop (nhds r)

theorem hasLetterDensity_def (w : ℕ → α) (a : α) (r : ℝ) :
    HasLetterDensity w a r =
      Tendsto (fun n : ℕ ↦ (letterSliceCount w a 0 n : ℝ) / (n : ℝ)) Filter.atTop (nhds r) := rfl

@[simp, grind =] theorem hasLetterDensity_iff {w : ℕ → α} {a : α} {r : ℝ} :
    HasLetterDensity w a r ↔
      Tendsto (fun n : ℕ ↦ (letterSliceCount w a 0 n : ℝ) / (n : ℝ)) Filter.atTop (nhds r) :=
  Iff.rfl

/-- Uniqueness of asymptotic letter density. -/
theorem HasLetterDensity.unique {w : ℕ → α} {a : α} {r₁ r₂ : ℝ}
    (h₁ : HasLetterDensity w a r₁) (h₂ : HasLetterDensity w a r₂) : r₁ = r₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Every asymptotic letter density is nonnegative. -/
theorem HasLetterDensity.nonneg {w : ℕ → α} {a : α} {r : ℝ} (h : HasLetterDensity w a r) :
    0 ≤ r := ge_of_tendsto' h fun _ ↦ by positivity

/-- Every asymptotic letter density is at most `1`. -/
theorem HasLetterDensity.le_one {w : ℕ → α} {a : α} {r : ℝ} (h : HasLetterDensity w a r) :
    r ≤ 1 := by
  refine le_of_tendsto h ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  exact (div_le_one hn0).2 (Nat.cast_le.2 (letterSliceCount_le w a 0 n))

/-- Every asymptotic letter density lies in `[0, 1]`. -/
theorem HasLetterDensity.bounds {w : ℕ → α} {a : α} {r : ℝ} (h : HasLetterDensity w a r) :
    0 ≤ r ∧ r ≤ 1 := ⟨h.nonneg, h.le_one⟩

private lemma tendsto_abs_le_div_nat {g : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ n : ℕ, 1 ≤ n → |g n| ≤ B / (n : ℝ)) :
    Tendsto g Filter.atTop (nhds 0) := by
  have hdiv : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hdiv.eventually (Metric.ball_mem_nhds 0 hε), eventually_ge_atTop 1] with
    n hn hn1
  rw [Real.dist_eq, sub_zero] at hn ⊢
  have hpos : 0 ≤ B / (n : ℝ) := by positivity
  exact (hbound n hn1).trans_lt ((le_abs_self _).trans_lt hn)

/-- Shift invariance of `HasLetterDensity`. -/
theorem hasLetterDensity_shift_iff (w : ℕ → α) (s : ℕ) (a : α) (r : ℝ) :
    HasLetterDensity (fun n ↦ w (n + s)) a r ↔ HasLetterDensity w a r := by
  have hdiff : Tendsto (fun n : ℕ ↦
      (letterSliceCount (fun k ↦ w (k + s)) a 0 n : ℝ) / (n : ℝ) -
        (letterSliceCount w a 0 n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    refine tendsto_abs_le_div_nat (Nat.cast_nonneg s) fun n hn ↦ ?_
    rw [letterSliceCount_shift, Nat.zero_add, ← sub_div, abs_div,
      abs_of_pos (Nat.cast_pos.2 hn : (0 : ℝ) < n)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hsplit1 := letterSliceCount_add w a 0 s n
    have hsplit2 := letterSliceCount_add w a 0 n s
    rw [Nat.zero_add, Nat.add_comm s n] at hsplit1
    rw [Nat.zero_add] at hsplit2
    have hle1 := letterSliceCount_le w a 0 s
    have hle2 := letterSliceCount_le w a n s
    have heq : letterSliceCount w a 0 s + letterSliceCount w a s n =
        letterSliceCount w a 0 n + letterSliceCount w a n s := hsplit1.symm.trans hsplit2
    have hub1 : (letterSliceCount w a s n : ℝ) ≤ letterSliceCount w a 0 n + s := by
      exact_mod_cast (by omega : letterSliceCount w a s n ≤ letterSliceCount w a 0 n + s)
    have hub2 : (letterSliceCount w a 0 n : ℝ) ≤ letterSliceCount w a s n + s := by
      exact_mod_cast (by omega : letterSliceCount w a 0 n ≤ letterSliceCount w a s n + s)
    rw [abs_le]
    constructor <;> linarith
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [HasLetterDensity, sub_sub_cancel, sub_zero] using h.sub hdiff
  · simpa only [HasLetterDensity, add_sub_cancel, add_zero] using h.add hdiff

/-- Over a finite alphabet `α`, letter densities sum to `1`. -/
theorem sum_hasLetterDensity_eq_one [Fintype α] {w : ℕ → α} {r : α → ℝ}
    (h : ∀ a : α, HasLetterDensity w a (r a)) : ∑ a : α, r a = 1 := by
  have hsum_finset : ∀ s : Finset α,
      Tendsto (fun n : ℕ ↦ ∑ a ∈ s, (letterSliceCount w a 0 n : ℝ) / (n : ℝ))
        Filter.atTop (nhds (∑ a ∈ s, r a)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using (h a).add ih
  have hsum := hsum_finset Finset.univ
  have h1 : Tendsto (fun n : ℕ ↦ ∑ a : α, (letterSliceCount w a 0 n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only
    symm
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_letterSliceCount_univ,
      div_self (Nat.cast_ne_zero.2 (by omega))]
  exact tendsto_nhds_unique hsum h1

/-- Any letter of strictly positive density occurs at arbitrarily large indices. -/
theorem HasLetterDensity.exists_ge_eq_of_pos {w : ℕ → α} {a : α} {r : ℝ}
    (hd : HasLetterDensity w a r) (hr : 0 < r) (N : ℕ) : ∃ n ≥ N, w n = a := by
  by_contra! hne
  have h0 : HasLetterDensity (fun k ↦ w (k + N)) a 0 := by
    have hzero : ∀ n : ℕ, letterSliceCount (fun k ↦ w (k + N)) a 0 n = 0 := fun n ↦
      letterSliceCount_eq_zero_iff.2 fun j _ ↦ by
        simpa only [Nat.zero_add] using hne (j + N) (by omega)
    simpa only [HasLetterDensity, hzero, Nat.cast_zero, zero_div] using
      (tendsto_const_nhds (x := (0 : ℝ)))
  have hr0 := hd.unique ((hasLetterDensity_shift_iff w N a 0).1 h0)
  linarith

private lemma letterSliceCount_periodic_shift {w : ℕ → α} {p : ℕ} (hper : ∀ n, w (n + p) = w n)
    (a : α) (q n : ℕ) : letterSliceCount w a (q * p) n = letterSliceCount w a 0 n := by
  induction q with
  | zero => rw [Nat.zero_mul]
  | succ q ih =>
    rw [Nat.succ_mul, ← letterSliceCount_shift, show (fun k ↦ w (k + p)) = w from funext hper, ih]

private lemma letterSliceCount_mul_period {w : ℕ → α} {p : ℕ} (hper : ∀ n, w (n + p) = w n)
    (a : α) (q : ℕ) : letterSliceCount w a 0 (q * p) = q * letterSliceCount w a 0 p := by
  induction q with
  | zero => simp only [Nat.zero_mul, letterSliceCount_zero]
  | succ q ih =>
    rw [Nat.succ_mul, letterSliceCount_add, ih, Nat.zero_add,
      letterSliceCount_periodic_shift hper, Nat.succ_mul]

/-- Letter density formula for strictly `p`-periodic infinite words (`p > 0`). -/
theorem hasLetterDensity_of_periodic {w : ℕ → α} {p : ℕ} (hp : 0 < p)
    (hper : ∀ n, w (n + p) = w n) (a : α) :
    HasLetterDensity w a ((letterSliceCount w a 0 p : ℝ) / (p : ℝ)) := by
  set c : ℕ := letterSliceCount w a 0 p
  have hdiff : Tendsto (fun n : ℕ ↦
      (letterSliceCount w a 0 n : ℝ) / (n : ℝ) - (c : ℝ) / (p : ℝ)) Filter.atTop (nhds 0) := by
    refine tendsto_abs_le_div_nat (Nat.cast_nonneg p) fun n hn ↦ ?_
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hdiv : n = n / p * p + n % p := (Nat.div_add_mod' n p).symm
    have hcnt : letterSliceCount w a 0 n =
        n / p * c + letterSliceCount w a (n / p * p) (n % p) := by
      conv_lhs => rw [hdiv]
      rw [letterSliceCount_add, letterSliceCount_mul_period hper, Nat.zero_add]
    set rem := letterSliceCount w a (n / p * p) (n % p)
    have hrem_le : rem ≤ p := (letterSliceCount_le _ _ _ _).trans (Nat.mod_lt n hp).le
    have hmod_le : n % p ≤ p := (Nat.mod_lt n hp).le
    have hc_le : c ≤ p := letterSliceCount_le w a 0 p
    have hident : (letterSliceCount w a 0 n : ℝ) * p - (n : ℝ) * c =
        (rem : ℝ) * p - ((n % p : ℕ) : ℝ) * c := by
      have hn_cast : (n : ℝ) = (n / p : ℕ) * (p : ℝ) + (n % p : ℕ) := by exact_mod_cast hdiv
      have hc_cast : (letterSliceCount w a 0 n : ℝ) = (n / p : ℕ) * (c : ℝ) + rem := by
        exact_mod_cast hcnt
      rw [hn_cast, hc_cast]; ring
    have hnum_le : |(letterSliceCount w a 0 n : ℝ) * p - (n : ℝ) * c| ≤ (p : ℝ) * p := by
      rw [hident, abs_le]
      have h1 : (rem : ℝ) * p ≤ (p : ℝ) * p := by exact_mod_cast Nat.mul_le_mul_right p hrem_le
      have h2 : ((n % p : ℕ) : ℝ) * c ≤ (p : ℝ) * p := by
        exact_mod_cast Nat.mul_le_mul hmod_le hc_le
      have h3 : (0 : ℝ) ≤ (rem : ℝ) * p := by positivity
      have h4 : (0 : ℝ) ≤ ((n % p : ℕ) : ℝ) * c := by positivity
      constructor <;> linarith
    rw [div_sub_div _ _ hn0.ne' hp0.ne', abs_div, abs_of_pos (mul_pos hn0 hp0)]
    calc |(letterSliceCount w a 0 n : ℝ) * p - (n : ℝ) * c| / ((n : ℝ) * p)
        ≤ ((p : ℝ) * p) / ((n : ℝ) * p) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hn0 hp0).le
      _ = (p : ℝ) / (n : ℝ) := mul_div_mul_right _ _ hp0.ne'
  simpa only [HasLetterDensity, add_sub_cancel, add_zero] using
    (tendsto_const_nhds (x := (c : ℝ) / (p : ℝ))).add hdiff

/-- Letter density formula for eventually `p`-periodic infinite words (`p > 0`). -/
theorem hasLetterDensity_of_eventually_periodic {w : ℕ → α} {p N : ℕ} (hp : 0 < p)
    (hper : ∀ n ≥ N, w (n + p) = w n) (a : α) :
    HasLetterDensity w a ((letterSliceCount w a N p : ℝ) / (p : ℝ)) := by
  have hshift : HasLetterDensity (fun n ↦ w (n + N)) a
      ((letterSliceCount (fun n ↦ w (n + N)) a 0 p : ℝ) / (p : ℝ)) :=
    hasLetterDensity_of_periodic hp (fun n ↦ by
      simpa only [Nat.add_right_comm n p N] using hper (n + N) (Nat.le_add_left N n)) a
  rw [letterSliceCount_shift, Nat.zero_add] at hshift
  exact (hasLetterDensity_shift_iff w N a _).1 hshift

private lemma abs_letterSliceCount_mul_sub_le {w : ℕ → α} {C : ℕ} (hw : IsBalanced w C)
    (a : α) (i m n : ℕ) :
    |(letterSliceCount w a 0 (m * n) : ℝ) - (m : ℝ) * (letterSliceCount w a i n : ℝ)| ≤
      (m : ℝ) * (C : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, letterSliceCount_add, Nat.zero_add]
    have h1 : (letterSliceCount w a (m * n) n : ℝ) ≤ letterSliceCount w a i n + C := by
      exact_mod_cast hw a n (m * n) i
    have h2 : (letterSliceCount w a i n : ℝ) ≤ letterSliceCount w a (m * n) n + C := by
      exact_mod_cast hw a n i (m * n)
    push_cast
    rw [abs_le] at ih ⊢
    constructor <;> linarith

private lemma abs_div_letterSliceCount_mul_sub_le {w : ℕ → α} {C : ℕ} (hw : IsBalanced w C)
    (a : α) (i : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    |(letterSliceCount w a 0 (m * n) : ℝ) / ((m * n : ℕ) : ℝ) -
        (letterSliceCount w a i n : ℝ) / (n : ℝ)| ≤ (C : ℝ) / (n : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmn0 : (0 : ℝ) < m * n := mul_pos hm0 hn0
  have hraw := abs_letterSliceCount_mul_sub_le hw a i m n
  have hdiv := div_le_div_of_nonneg_right hraw hmn0.le
  have hlhs : |(letterSliceCount w a 0 (m * n) : ℝ) - (m : ℝ) * (letterSliceCount w a i n : ℝ)| /
      ((m : ℝ) * (n : ℝ)) =
      |(letterSliceCount w a 0 (m * n) : ℝ) / ((m * n : ℕ) : ℝ) -
        (letterSliceCount w a i n : ℝ) / (n : ℝ)| := by
    symm
    rw [Nat.cast_mul, ← mul_div_mul_left (letterSliceCount w a i n : ℝ) (n : ℝ) hm0.ne',
      ← sub_div, abs_div, abs_of_pos hmn0]
  have hrhs : (m : ℝ) * (C : ℝ) / ((m : ℝ) * (n : ℝ)) = (C : ℝ) / (n : ℝ) :=
    mul_div_mul_left _ _ hm0.ne'
  rwa [hlhs, hrhs] at hdiv

/-- Every `C`-balanced word admits an asymptotic letter density for every letter `a : α`. -/
theorem IsBalanced.exists_hasLetterDensity {w : ℕ → α} {C : ℕ} (hw : IsBalanced w C) (a : α) :
    ∃ r : ℝ, HasLetterDensity w a r := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (C : ℝ)) / ε)
  refine ⟨max N 1, fun m hm n hn ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_right N 1).trans hm
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hmN : (N : ℝ) ≤ m := Nat.cast_le.2 ((le_max_left N 1).trans hm)
  have hnN : (N : ℝ) ≤ n := Nat.cast_le.2 ((le_max_left N 1).trans hn)
  have hNpos : (0 : ℝ) < max (N : ℝ) 1 := by positivity
  have hboundN : (C : ℝ) / max (N : ℝ) 1 < ε / 2 := by
    rw [div_lt_iff₀ hNpos]
    have hgt : 2 * (C : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).1 hN
    have hle : (N : ℝ) * ε ≤ max (N : ℝ) 1 * ε :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
    linarith
  have hm_lt : (C : ℝ) / m < ε / 2 := by
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg C) hNpos ?_).trans_lt hboundN
    exact max_le hmN (Nat.one_le_cast.2 hm1)
  have hn_lt : (C : ℝ) / n < ε / 2 := by
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg C) hNpos ?_).trans_lt hboundN
    exact max_le hnN (Nat.one_le_cast.2 hn1)
  have hb1 := abs_div_letterSliceCount_mul_sub_le hw a 0 hm1 hn1
  have hb2 := abs_div_letterSliceCount_mul_sub_le hw a 0 hn1 hm1
  rw [Nat.mul_comm n m] at hb2
  rw [Real.dist_eq]
  have htri : |(letterSliceCount w a 0 m : ℝ) / m - (letterSliceCount w a 0 n : ℝ) / n| ≤
      |(letterSliceCount w a 0 (m * n) : ℝ) / ((m * n : ℕ) : ℝ) -
          (letterSliceCount w a 0 m : ℝ) / m| +
        |(letterSliceCount w a 0 (m * n) : ℝ) / ((m * n : ℕ) : ℝ) -
          (letterSliceCount w a 0 n : ℝ) / n| := by
    rw [abs_sub_comm _ ((letterSliceCount w a 0 m : ℝ) / m)]
    exact abs_sub_le _ _ _
  linarith

/-- The asymptotic density of letter `a` in `w : ℕ → α` (`0` if the limit does not exist). -/
noncomputable def letterDensity (w : ℕ → α) (a : α) : ℝ :=
  sSup {r : ℝ | HasLetterDensity w a r}

theorem letterDensity_def (w : ℕ → α) (a : α) :
    letterDensity w a = sSup {r : ℝ | HasLetterDensity w a r} := rfl

/-- If `HasLetterDensity w a r`, then `letterDensity w a = r`. -/
theorem HasLetterDensity.letterDensity_eq {w : ℕ → α} {a : α} {r : ℝ}
    (h : HasLetterDensity w a r) : letterDensity w a = r := by
  have hset : {r' : ℝ | HasLetterDensity w a r'} = {r} :=
    Set.ext fun r' ↦ ⟨fun h' ↦ h'.unique h, fun hr' ↦ hr'.symm ▸ h⟩
  rw [letterDensity, hset, csSup_singleton]

/-- Every `C`-balanced word satisfies `HasLetterDensity w a (letterDensity w a)`. -/
theorem IsBalanced.hasLetterDensity {w : ℕ → α} {C : ℕ} (hw : IsBalanced w C) (a : α) :
    HasLetterDensity w a (letterDensity w a) := by
  obtain ⟨r, hr⟩ := hw.exists_hasLetterDensity a
  rwa [hr.letterDensity_eq]

/-- Uniform discrepancy inequality for `C`-balanced words:
`|(letterSliceCount w a i n : ℝ) - n * letterDensity w a| ≤ C` for all `a`, `i`, and `n`. -/
theorem IsBalanced.abs_letterSliceCount_sub_mul_letterDensity_le {w : ℕ → α} {C : ℕ}
    (hw : IsBalanced w C) (a : α) (i n : ℕ) :
    |(letterSliceCount w a i n : ℝ) - (n : ℝ) * letterDensity w a| ≤ (C : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hmul_top : Tendsto (fun m : ℕ ↦ m * n) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun b ↦
        ⟨b, fun m hm ↦ hm.trans (Nat.le_mul_of_pos_right m hn)⟩
    have htend : Tendsto (fun m : ℕ ↦
        |(letterSliceCount w a 0 (m * n) : ℝ) / ((m * n : ℕ) : ℝ) -
          (letterSliceCount w a i n : ℝ) / (n : ℝ)|) Filter.atTop
        (nhds |letterDensity w a - (letterSliceCount w a i n : ℝ) / (n : ℝ)|) :=
      (((hw.hasLetterDensity a).comp hmul_top).sub tendsto_const_nhds).abs
    have hlim : |letterDensity w a - (letterSliceCount w a i n : ℝ) / (n : ℝ)| ≤
        (C : ℝ) / (n : ℝ) :=
      le_of_tendsto htend ((eventually_ge_atTop 1).mono fun m hm ↦
        abs_div_letterSliceCount_mul_sub_le hw a i hm hn)
    calc |(letterSliceCount w a i n : ℝ) - (n : ℝ) * letterDensity w a|
        = |letterDensity w a * (n : ℝ) - (letterSliceCount w a i n : ℝ)| := by
          rw [abs_sub_comm, mul_comm]
      _ = |(letterDensity w a - (letterSliceCount w a i n : ℝ) / (n : ℝ)) * (n : ℝ)| := by
          rw [sub_mul, div_mul_cancel₀ _ hn0.ne']
      _ = |letterDensity w a - (letterSliceCount w a i n : ℝ) / (n : ℝ)| * (n : ℝ) := by
          rw [abs_mul, abs_of_pos hn0]
      _ ≤ ((C : ℝ) / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hlim hn0.le
      _ = (C : ℝ) := div_mul_cancel₀ _ hn0.ne'

/-- If `w` is `C`-balanced and `a` has positive density `r > 0`, then `a` occurs in every slice of
some positive length `L`. -/
theorem IsBalanced.exists_pos_forall_one_le_letterSliceCount {w : ℕ → α} {C : ℕ}
    (hw : IsBalanced w C) {a : α} {r : ℝ} (hd : HasLetterDensity w a r) (hr : 0 < r) :
    ∃ L : ℕ, 0 < L ∧ ∀ i : ℕ, 1 ≤ letterSliceCount w a i L := by
  obtain ⟨L, hL⟩ := exists_nat_gt ((C : ℝ) / r)
  refine ⟨max L 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right L 1), fun i ↦ ?_⟩
  have hdisc := hw.abs_letterSliceCount_sub_mul_letterDensity_le a i (max L 1)
  rw [hd.letterDensity_eq, abs_le] at hdisc
  have hgt : (C : ℝ) < (max L 1 : ℕ) * r := by
    have h1 : (C : ℝ) < (L : ℝ) * r := (div_lt_iff₀ hr).1 hL
    have h2 : (L : ℝ) * r ≤ (max L 1 : ℕ) * r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left L 1) hr.le
    linarith
  have hpos : (0 : ℝ) < (letterSliceCount w a i (max L 1) : ℝ) := by linarith
  exact Nat.succ_le_of_lt (Nat.cast_pos.1 hpos)

end LetterDensity

/-! ### 3. Dyadic `(k, 2)`-Power Densities, Zimin Periodic Words, and the AGH Conjecture -/

section ZiminAndConjecture

/-- The `(k, 2)`-power density `2 ^ (k - 1 - i) / (2 ^ k - 1)` on `Fin k`. -/
noncomputable def twoPowerDensity (k : ℕ) (i : Fin k) : ℝ :=
  (2 : ℝ) ^ (k - 1 - (i : ℕ)) / ((2 : ℝ) ^ k - 1)

theorem twoPowerDensity_def (k : ℕ) (i : Fin k) :
    twoPowerDensity k i = (2 : ℝ) ^ (k - 1 - (i : ℕ)) / ((2 : ℝ) ^ k - 1) := rfl

@[simp, grind =] theorem twoPowerDensity_apply (k : ℕ) (i : Fin k) :
    twoPowerDensity k i = (2 : ℝ) ^ (k - 1 - (i : ℕ)) / ((2 : ℝ) ^ k - 1) := rfl

private lemma two_pow_sub_one_pos {k : ℕ} (hk : 0 < k) : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
  have hle : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  linarith [pow_one (2 : ℝ)]

/-- Every entry of `twoPowerDensity k` is strictly positive. -/
theorem twoPowerDensity_pos (k : ℕ) (i : Fin k) : 0 < twoPowerDensity k i :=
  div_pos (by positivity) (two_pow_sub_one_pos (Nat.zero_lt_of_lt i.isLt))

/-- `twoPowerDensity k` is strictly decreasing on `Fin k`. -/
theorem strictAnti_twoPowerDensity (k : ℕ) : StrictAnti (twoPowerDensity k) := fun i j hij ↦ by
  simp only [twoPowerDensity]
  have hk : 0 < k := Nat.zero_lt_of_lt j.isLt
  have hexp : k - 1 - (j : ℕ) < k - 1 - (i : ℕ) := by
    have := i.isLt; have := j.isLt; have : (i : ℕ) < (j : ℕ) := hij; omega
  exact div_lt_div_of_pos_right (pow_lt_pow_right₀ one_lt_two hexp) (two_pow_sub_one_pos hk)

/-- For `0 < k`, the entries of `twoPowerDensity k` sum to `1`. -/
theorem sum_twoPowerDensity {k : ℕ} (hk : 0 < k) : ∑ i : Fin k, twoPowerDensity k i = 1 := by
  simp only [twoPowerDensity, ← Finset.sum_div]
  have hrev : ∑ i : Fin k, (2 : ℝ) ^ (k - 1 - (i : ℕ)) = ∑ i : Fin k, (2 : ℝ) ^ (i : ℕ) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin k ↦ (2 : ℝ) ^ (i : ℕ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    rw [show k - (i + 1) = k - 1 - (i : ℕ) by omega]
  rw [hrev, Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (2 : ℝ) ^ m) k,
    geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  have hden : (2 : ℝ) ^ k - 1 ≠ 0 := (two_pow_sub_one_pos hk).ne'
  field_simp; norm_num

/-- Finite Zimin block `Z_{k, m}` of order `m ≤ k` over `Fin k`: `Z_{k, 0} = []` and
`Z_{k, m + 1} = Z_{k, m} ++ [m] ++ Z_{k, m}`. -/
def ziminBlock (k : ℕ) : ∀ m : ℕ, m ≤ k → List (Fin k)
  | 0, _ => []
  | m + 1, hm =>
      ziminBlock k m (Nat.le_of_succ_le hm) ++ [⟨m, hm⟩] ++ ziminBlock k m (Nat.le_of_succ_le hm)

@[simp, grind =] theorem ziminBlock_zero (k : ℕ) (h : 0 ≤ k) : ziminBlock k 0 h = [] := rfl

/-- Recursive unfolding of `ziminBlock` at `m + 1 ≤ k`. -/
theorem ziminBlock_succ (k m : ℕ) (hm : m + 1 ≤ k) :
    ziminBlock k (m + 1) hm =
      ziminBlock k m (Nat.le_of_succ_le hm) ++ [⟨m, hm⟩] ++
        ziminBlock k m (Nat.le_of_succ_le hm) := rfl

/-- `ziminBlock k m hm` has length `2 ^ m - 1`. -/
@[simp, grind =] theorem length_ziminBlock (k m : ℕ) (hm : m ≤ k) :
    (ziminBlock k m hm).length = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ziminBlock_succ, List.length_append, List.length_append, List.length_singleton,
      ih (Nat.le_of_succ_le hm), pow_succ]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

/-- Count of any letter `c : Fin k` in `ziminBlock k m hm`. -/
theorem count_ziminBlock (k m : ℕ) (hm : m ≤ k) (c : Fin k) :
    (ziminBlock k m hm).count c = if (c : ℕ) < m then 2 ^ (m - 1 - (c : ℕ)) else 0 := by
  induction m with
  | zero => simp only [ziminBlock_zero, List.count_nil, Nat.not_lt_zero, ↓reduceIte]
  | succ m ih =>
    rw [ziminBlock_succ, List.count_append, List.count_append, List.count_singleton,
      ih (Nat.le_of_succ_le hm)]
    by_cases hlt : (c : ℕ) < m
    · have hne : (⟨m, hm⟩ : Fin k) ≠ c := fun h ↦ by simp [Fin.ext_iff] at h; omega
      have hbeq : ((⟨m, hm⟩ : Fin k) == c) = false := beq_false_of_ne hne
      simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte, hbeq, Bool.false_eq_true, Nat.add_zero]
      rw [show m + 1 - 1 - (c : ℕ) = (m - 1 - (c : ℕ)) + 1 by omega, pow_succ]
      omega
    · by_cases heq : (c : ℕ) = m
      · have hceq : c = ⟨m, hm⟩ := Fin.ext heq; subst hceq; simp
      · have hgt : ¬ (c : ℕ) < m + 1 := by omega
        have hne : (⟨m, hm⟩ : Fin k) ≠ c := fun h ↦ heq (congrArg Fin.val h).symm
        have hbeq : ((⟨m, hm⟩ : Fin k) == c) = false := beq_false_of_ne hne
        simp [hlt, hgt, hbeq]

/-- Every letter appearing in `ziminBlock k m hm` is strictly less than `m`. -/
theorem val_lt_of_mem_ziminBlock {k m : ℕ} {hm : m ≤ k} {c : Fin k}
    (hc : c ∈ ziminBlock k m hm) : (c : ℕ) < m := by
  have hpos : 0 < (ziminBlock k m hm).count c := List.count_pos_iff.2 hc
  rw [count_ziminBlock] at hpos
  by_contra hnot
  simp only [hnot, ↓reduceIte] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- Every `ziminBlock k m hm` is a palindrome. -/
theorem palindrome_ziminBlock (k m : ℕ) (hm : m ≤ k) : List.Palindrome (ziminBlock k m hm) := by
  rw [List.Palindrome.iff_reverse_eq]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ziminBlock_succ, List.reverse_append, List.reverse_append, List.reverse_singleton,
      ih (Nat.le_of_succ_le hm), List.append_assoc]

/-- Position characterization of `ziminBlock` via the `2`-adic valuation of `r + 1`. -/
theorem getElem_ziminBlock_eq_iff (k m : ℕ) (hm : m ≤ k) (r : ℕ)
    (hr : r < (ziminBlock k m hm).length) (c : Fin k) :
    (ziminBlock k m hm)[r] = c ↔ ∃ s : ℕ, r + 1 = (2 * s + 1) * 2 ^ (c : ℕ) := by
  induction m generalizing r with
  | zero => simp at hr
  | succ m ih =>
    have hlen : (ziminBlock k m (Nat.le_of_succ_le hm)).length = 2 ^ m - 1 :=
      length_ziminBlock k m (Nat.le_of_succ_le hm)
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hr_bound : r < 2 ^ (m + 1) - 1 := by rwa [length_ziminBlock] at hr
    by_cases hr1 : r < 2 ^ m - 1
    · have hget : (ziminBlock k (m + 1) hm)[r] =
          (ziminBlock k m (Nat.le_of_succ_le hm))[r]'(by omega) := by
        simp only [ziminBlock_succ]
        rw [List.getElem_append_left (by rw [List.length_append, hlen]; omega),
          List.getElem_append_left (by omega)]
      rw [hget]
      exact ih (Nat.le_of_succ_le hm) r (by omega)
    · by_cases hr2 : r = 2 ^ m - 1
      · have hget : (ziminBlock k (m + 1) hm)[r] = ⟨m, hm⟩ := by
          simp only [ziminBlock_succ]
          have hlt1 :
              r < (ziminBlock k m (Nat.le_of_succ_le hm) ++ [(⟨m, hm⟩ : Fin k)]).length := by
            rw [List.length_append, hlen, List.length_singleton]; omega
          rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
          simp [hr2, hlen]
        rw [hget, Fin.ext_iff]
        dsimp only
        refine ⟨fun hmc ↦ ⟨0, by rw [← hmc, hr2]; omega⟩, fun ⟨s, hs⟩ ↦ ?_⟩
        have hr1_eq : 2 ^ m = (2 * s + 1) * 2 ^ (c : ℕ) := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : 2 ^ (m + 1) ≤ (2 * s + 1) * 2 ^ (c : ℕ) :=
            (Nat.pow_le_pow_right (by omega) hlt).trans (Nat.le_mul_of_pos_left _ (by omega))
          rw [pow_succ] at hle; omega
        · have hsplit : m = (m - (c : ℕ) - 1) + 1 + (c : ℕ) := by omega
          rw [hsplit, pow_add, pow_succ] at hr1_eq
          have hmul := Nat.mul_right_cancel (Nat.pos_of_ne_zero (pow_ne_zero (c : ℕ) (by omega)))
            hr1_eq
          omega
      · have hr_ge : 2 ^ m ≤ r := by omega
        set r' : ℕ := r - 2 ^ m
        have hr'_lt : r' < 2 ^ m - 1 := by rw [pow_succ] at hr_bound; omega
        have hget : (ziminBlock k (m + 1) hm)[r] =
            (ziminBlock k m (Nat.le_of_succ_le hm))[r']'(by omega) := by
          simp only [ziminBlock_succ]
          have hge1 :
              (ziminBlock k m (Nat.le_of_succ_le hm) ++ [(⟨m, hm⟩ : Fin k)]).length ≤ r := by
            rw [List.length_append, hlen, List.length_singleton]; omega
          rw [List.getElem_append_right hge1]
          congr 1
          rw [List.length_append, hlen, List.length_singleton]; omega
        rw [hget, ih (Nat.le_of_succ_le hm) r' (by omega)]
        refine ⟨fun ⟨s', hs'⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
        · have hc_lt : (c : ℕ) < m := by
            by_contra hge
            have : 2 ^ m ≤ (2 * s' + 1) * 2 ^ (c : ℕ) :=
              (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)).trans
                (Nat.le_mul_of_pos_left _ (by omega))
            omega
          have h2m : 2 ^ m = 2 * 2 ^ (m - 1 - (c : ℕ)) * 2 ^ (c : ℕ) := by
            rw [mul_comm 2, ← pow_succ, ← pow_add]; congr 1; omega
          refine ⟨2 ^ (m - 1 - (c : ℕ)) + s', ?_⟩
          have : r + 1 = 2 ^ m + (r' + 1) := by omega
          rw [this, hs', h2m]; ring
        · have hc_lt : (c : ℕ) < m := by
            by_contra hge
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
            · rw [← heq] at hs
              rcases Nat.eq_zero_or_pos s with rfl | hs_pos
              · omega
              · have : 3 * 2 ^ m ≤ (2 * s + 1) * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
                rw [pow_succ] at hr_bound; omega
            · have : 2 ^ (m + 1) ≤ (2 * s + 1) * 2 ^ (c : ℕ) :=
                (Nat.pow_le_pow_right (by omega) hgt).trans (Nat.le_mul_of_pos_left _ (by omega))
              omega
          have h2m : 2 ^ m = 2 * 2 ^ (m - 1 - (c : ℕ)) * 2 ^ (c : ℕ) := by
            rw [mul_comm 2, ← pow_succ, ← pow_add]; congr 1; omega
          have hs_ge : 2 ^ (m - 1 - (c : ℕ)) ≤ s := by
            have hgt : 2 * 2 ^ (m - 1 - (c : ℕ)) * 2 ^ (c : ℕ) < (2 * s + 1) * 2 ^ (c : ℕ) := by
              omega
            have hlt_mul := Nat.lt_of_mul_lt_mul_right hgt; omega
          refine ⟨s - 2 ^ (m - 1 - (c : ℕ)), ?_⟩
          have hsub : (2 * s + 1) * 2 ^ (c : ℕ) =
              2 ^ m + (2 * (s - 2 ^ (m - 1 - (c : ℕ))) + 1) * 2 ^ (c : ℕ) := by
            rw [h2m]
            have h2s : 2 * s + 1 =
                2 * 2 ^ (m - 1 - (c : ℕ)) + (2 * (s - 2 ^ (m - 1 - (c : ℕ))) + 1) := by omega
            rw [h2s, Nat.add_mul]
          omega

/-- For `1 ≤ m ≤ k`, `ziminBlock k m hm` begins with `0` and ends with `0`. -/
theorem getElem_ziminBlock_zero_left {k m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) :
    (ziminBlock k m hm)[0]'(by
      rw [length_ziminBlock]; have := Nat.one_lt_two_pow (by omega : m ≠ 0); omega) =
      ⟨0, by omega⟩ :=
  (getElem_ziminBlock_eq_iff k m hm 0 _ ⟨0, by omega⟩).2 ⟨0, rfl⟩

/-- For `1 ≤ m ≤ k`, the last entry of `ziminBlock k m hm` equals `0`. -/
theorem getElem_ziminBlock_last {k m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) :
    (ziminBlock k m hm)[2 ^ m - 2]'(by
      rw [length_ziminBlock]; have := Nat.one_lt_two_pow (by omega : m ≠ 0); omega) =
      ⟨0, by omega⟩ := by
  refine (getElem_ziminBlock_eq_iff k m hm (2 ^ m - 2) _ ⟨0, by omega⟩).2
    ⟨2 ^ (m - 1) - 1, ?_⟩
  dsimp only
  simp only [pow_zero, mul_one]
  have hm_pow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  omega

/-- Full Zimin period `Z_k = ziminBlock k k le_rfl` of length `2 ^ k - 1`. -/
def ziminPeriod (k : ℕ) : List (Fin k) := ziminBlock k k le_rfl

theorem ziminPeriod_def (k : ℕ) : ziminPeriod k = ziminBlock k k le_rfl := rfl

@[simp, grind =] theorem length_ziminPeriod (k : ℕ) : (ziminPeriod k).length = 2 ^ k - 1 :=
  length_ziminBlock k k le_rfl

/-- `ziminPeriod k` is a palindrome. -/
theorem palindrome_ziminPeriod (k : ℕ) : List.Palindrome (ziminPeriod k) :=
  palindrome_ziminBlock k k le_rfl

/-- Count of `i : Fin k` in `ziminPeriod k` is `2 ^ (k - 1 - i)`. -/
theorem count_ziminPeriod (k : ℕ) (i : Fin k) :
    (ziminPeriod k).count i = 2 ^ (k - 1 - (i : ℕ)) := by
  simp only [ziminPeriod, count_ziminBlock, i.isLt, ↓reduceIte]

private lemma getElem_ziminPeriod_eq_iff (k r : ℕ) (hr : r < (ziminPeriod k).length) (c : Fin k) :
    (ziminPeriod k)[r] = c ↔ ∃ s : ℕ, r + 1 = (2 * s + 1) * 2 ^ (c : ℕ) :=
  getElem_ziminBlock_eq_iff k k le_rfl r hr c

/-- Periodic Zimin infinite word `(ziminPeriod k)^ω` over `Fin k` (`k ≥ 1`). -/
def ziminWord (k : ℕ) [NeZero k] (n : ℕ) : Fin k :=
  (ziminPeriod k)[n % (2 ^ k - 1)]'(by
    rw [length_ziminPeriod]
    exact Nat.mod_lt n (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (NeZero.ne k))))

theorem ziminWord_def (k : ℕ) [NeZero k] (n : ℕ) :
    ziminWord k n = (ziminPeriod k)[n % (2 ^ k - 1)]'(by
      rw [length_ziminPeriod]
      exact Nat.mod_lt n (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (NeZero.ne k)))) := rfl

/-- `(2 ^ k - 1)`-periodicity of `ziminWord k`. -/
theorem ziminWord_add_period (k : ℕ) [NeZero k] (n : ℕ) :
    ziminWord k (n + (2 ^ k - 1)) = ziminWord k n := by
  simp only [ziminWord, Nat.add_mod_right]

/-- `ziminWord k` is strictly periodic. -/
theorem isPeriodicOneSided_ziminWord (k : ℕ) [NeZero k] : IsPeriodicOneSided (ziminWord k) :=
  ⟨2 ^ k - 1, Nat.sub_pos_of_lt (Nat.one_lt_two_pow (NeZero.ne k)), ziminWord_add_period k⟩

/-- The initial prefix of length `2 ^ k - 1` of `ziminWord k` is `ziminPeriod k`. -/
theorem infSlice_ziminWord_period (k : ℕ) [NeZero k] :
    infSlice (ziminWord k) 0 (2 ^ k - 1) = ziminPeriod k := by
  refine List.ext_getElem (by rw [length_infSlice, length_ziminPeriod]) fun j hj1 hj2 ↦ ?_
  rw [getElem_infSlice, Nat.zero_add, ziminWord]
  rw [length_infSlice] at hj1
  simp only [Nat.mod_eq_of_lt hj1]

/-- Every letter `i : Fin k` has density `twoPowerDensity k i` in `ziminWord k`. -/
theorem hasLetterDensity_ziminWord (k : ℕ) [NeZero k] (i : Fin k) :
    HasLetterDensity (ziminWord k) i (twoPowerDensity k i) := by
  have hp : 0 < 2 ^ k - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (NeZero.ne k))
  have hd := hasLetterDensity_of_periodic hp (ziminWord_add_period k) i
  rw [letterSliceCount_eq_count_infSlice, infSlice_ziminWord_period, count_ziminPeriod] at hd
  have hcast : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  simpa only [twoPowerDensity, Nat.cast_pow, Nat.cast_ofNat, hcast] using hd

private lemma ziminWord_eq_iff_step {k : ℕ} [NeZero k] (i : Fin k) (n : ℕ) :
    ziminWord k n = i ↔
      ∃ t : ℕ, ((2 * t + 1) * (2 ^ k - 1)) / 2 ^ (k - (i : ℕ)) = n := by
  rw [ziminWord_def, getElem_ziminPeriod_eq_iff]
  set P : ℕ := 2 ^ k - 1
  set d : ℕ := k - 1 - (i : ℕ)
  have hk_pos : 0 < k := NeZero.pos k
  have hP_pos : 0 < P := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (NeZero.ne k))
  have hd_succ : d + 1 = k - (i : ℕ) := by have := i.isLt; omega
  have hpow_split : 2 ^ (k - (i : ℕ)) * 2 ^ (i : ℕ) = P + 1 := by
    rw [← pow_add, show k - (i : ℕ) + (i : ℕ) = k by have := i.isLt; omega]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have hM_eq : 2 ^ (k - (i : ℕ)) = 2 * 2 ^ d := by rw [← hd_succ, pow_succ, mul_comm]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · have hmod_lt : n % P < P := Nat.mod_lt n hP_pos
    have hs_lt : s < 2 ^ d := by
      have h1 : (2 * s + 1) * 2 ^ (i : ℕ) < 2 * 2 ^ d * 2 ^ (i : ℕ) := by
        rw [← hM_eq, hpow_split]; omega
      have h2 := Nat.lt_of_mul_lt_mul_right h1; omega
    refine ⟨(n / P) * 2 ^ d + s, ?_⟩
    set q : ℕ := n / P
    have hn_eq : q * P + ((2 * s + 1) * 2 ^ (i : ℕ) - 1) = n := by
      have hdiv : q * P + n % P = n := Nat.div_add_mod' n P; omega
    have hident : (2 * (q * 2 ^ d + s) + 1) * P =
        n * 2 ^ (k - (i : ℕ)) + (2 ^ (k - (i : ℕ)) - (2 * s + 1)) := by
      have hM_gt : 2 * s + 1 < 2 ^ (k - (i : ℕ)) := by rw [hM_eq]; omega
      have hsub_P : P + 1 = 2 ^ (k - (i : ℕ)) * 2 ^ (i : ℕ) := hpow_split.symm
      have hr_pos : 1 ≤ (2 * s + 1) * 2 ^ (i : ℕ) := Nat.mul_pos (by omega) Nat.one_le_two_pow
      zify [hM_gt.le, hr_pos, (Nat.one_le_two_pow : 1 ≤ 2 ^ k)] at hn_eq hsub_P hM_eq ⊢
      calc (2 * (↑q * (2 : ℤ) ^ d + ↑s) + 1) * ↑P
          = ↑q * ↑P * (2 * (2 : ℤ) ^ d) + (2 * ↑s + 1) * (↑P + 1 - 1) := by ring
        _ = ↑q * ↑P * (2 : ℤ) ^ (k - (i : ℕ)) +
              (2 * ↑s + 1) * ((2 : ℤ) ^ (k - (i : ℕ)) * (2 : ℤ) ^ (i : ℕ) - 1) := by
            rw [← hM_eq, hsub_P]
        _ = (↑q * ↑P + ((2 * ↑s + 1) * (2 : ℤ) ^ (i : ℕ) - 1)) * (2 : ℤ) ^ (k - (i : ℕ)) +
              ((2 : ℤ) ^ (k - (i : ℕ)) - (2 * ↑s + 1)) := by ring
        _ = ↑n * (2 : ℤ) ^ (k - (i : ℕ)) + ((2 : ℤ) ^ (k - (i : ℕ)) - (2 * ↑s + 1)) := by
            rw [hn_eq]
    have hrem_lt : 2 ^ (k - (i : ℕ)) - (2 * s + 1) < 2 ^ (k - (i : ℕ)) := by rw [hM_eq]; omega
    rw [hident, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  · set q : ℕ := t / 2 ^ d
    set s : ℕ := t % 2 ^ d
    have hs_lt : s < 2 ^ d := Nat.mod_lt t (Nat.two_pow_pos d)
    have ht_eq : q * 2 ^ d + s = t := Nat.div_add_mod' t (2 ^ d)
    set r : ℕ := (2 * s + 1) * 2 ^ (i : ℕ) - 1
    have hr_lt : r < P := by
      have h12 : (2 * s + 1) * 2 ^ (i : ℕ) ≤ 2 * 2 ^ d * 2 ^ (i : ℕ) - 1 := by
        have h1 : (2 * s + 1) * 2 ^ (i : ℕ) ≤ (2 * 2 ^ d - 1) * 2 ^ (i : ℕ) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.sub_one_mul] at h1
        have : 1 ≤ 2 ^ (i : ℕ) := Nat.one_le_two_pow; omega
      rw [← hM_eq, hpow_split] at h12; omega
    have hident : (2 * t + 1) * P =
        (q * P + r) * 2 ^ (k - (i : ℕ)) + (2 ^ (k - (i : ℕ)) - (2 * s + 1)) := by
      rw [← ht_eq]
      have hM_gt : 2 * s + 1 < 2 ^ (k - (i : ℕ)) := by rw [hM_eq]; omega
      have hsub_P : P + 1 = 2 ^ (k - (i : ℕ)) * 2 ^ (i : ℕ) := hpow_split.symm
      have hr_pos : 1 ≤ (2 * s + 1) * 2 ^ (i : ℕ) := Nat.mul_pos (by omega) Nat.one_le_two_pow
      have hr_def : r = (2 * s + 1) * 2 ^ (i : ℕ) - 1 := rfl
      zify [hM_gt.le, hr_pos, (Nat.one_le_two_pow : 1 ≤ 2 ^ k)] at hr_def hsub_P hM_eq ⊢
      calc (2 * (↑q * (2 : ℤ) ^ d + ↑s) + 1) * ↑P
          = ↑q * ↑P * (2 * (2 : ℤ) ^ d) + (2 * ↑s + 1) * (↑P + 1 - 1) := by ring
        _ = ↑q * ↑P * (2 : ℤ) ^ (k - (i : ℕ)) +
              (2 * ↑s + 1) * ((2 : ℤ) ^ (k - (i : ℕ)) * (2 : ℤ) ^ (i : ℕ) - 1) := by
            rw [← hM_eq, hsub_P]
        _ = (↑q * ↑P + ↑r) * (2 : ℤ) ^ (k - (i : ℕ)) +
              ((2 : ℤ) ^ (k - (i : ℕ)) - (2 * ↑s + 1)) := by rw [hr_def]; ring
    have hrem_lt : 2 ^ (k - (i : ℕ)) - (2 * s + 1) < 2 ^ (k - (i : ℕ)) := by rw [hM_eq]; omega
    have hn_val : q * P + r = n := by
      rw [hident, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hrem_lt, Nat.zero_add] at ht
      exact ht
    refine ⟨s, ?_⟩
    have hn_mod : n % P = r := by
      rw [← hn_val, Nat.mul_comm q P, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hr_pos : 1 ≤ (2 * s + 1) * 2 ^ (i : ℕ) := Nat.mul_pos (by omega) Nat.one_le_two_pow
    omega

/-- `ziminWord k` is `1`-balanced for every `k ≥ 1`. -/
theorem isBalanced_ziminWord (k : ℕ) [NeZero k] : IsBalanced (ziminWord k) 1 := by
  intro i L a b
  by_cases hk1 : k = 1
  · subst hk1
    have hcount : ∀ c : ℕ, letterSliceCount (ziminWord 1) i c L = L := fun c ↦ by
      rw [letterSliceCount_eq_card_filter,
        Finset.filter_true_of_mem (fun _ _ ↦ Subsingleton.elim _ _), Finset.card_range]
    rw [hcount, hcount]; omega
  · have hk2 : 2 ≤ k := by have := NeZero.pos k; omega
    set P : ℕ := 2 ^ k - 1
    set M : ℕ := 2 ^ (k - (i : ℕ))
    have hP_pos : 0 < P := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
    have hM_pos : 0 < M := Nat.two_pow_pos _
    have hM_le_2P : M ≤ 2 * P := by
      have hM_le : M ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.sub_le k i)
      have h2k : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) hk2
      omega
    set f : ℕ → ℕ := fun t ↦ ((2 * t + 1) * P) / M
    have hf_strict : StrictMono f := fun t₁ t₂ ht ↦ by
      have hadd : (2 * t₁ + 1) * P + M ≤ (2 * t₂ + 1) * P := by
        have hmul : (2 * t₁ + 1) * P + 2 * P ≤ (2 * t₂ + 1) * P := by
          have : 2 * t₁ + 3 ≤ 2 * t₂ + 1 := by omega
          calc (2 * t₁ + 1) * P + 2 * P = (2 * t₁ + 3) * P := by ring
            _ ≤ (2 * t₂ + 1) * P := Nat.mul_le_mul_right P this
        omega
      calc f t₁ < f t₁ + 1 := Nat.lt_succ_self _
        _ = ((2 * t₁ + 1) * P + M) / M := (Nat.add_div_right _ hM_pos).symm
        _ ≤ f t₂ := Nat.div_le_div_right hadd
    have hlt_iff : ∀ t m : ℕ, f t < m ↔ t < (m * M + P - 1) / (2 * P) := fun t m ↦ by
      rw [Nat.div_lt_iff_lt_mul hM_pos, Nat.lt_div_iff_mul_lt (by omega : 0 < 2 * P)]
      have : 1 ≤ P := hP_pos
      have : (2 * t + 1) * P = t * (2 * P) + P := by ring
      omega
    have hslice_eq : ∀ c : ℕ, letterSliceCount (ziminWord k) i c L =
        (((c + L) * M + P - 1) / (2 * P)) - ((c * M + P - 1) / (2 * P)) := fun c ↦ by
      set lo : ℕ := (c * M + P - 1) / (2 * P)
      set hi : ℕ := ((c + L) * M + P - 1) / (2 * P)
      have hbij : ((Finset.range L).filter fun j ↦ ziminWord k (c + j) = i) =
          (Finset.Ico lo hi).image (fun t ↦ f t - c) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
        refine ⟨fun ⟨hj, hz⟩ ↦ ?_, fun ⟨t, ⟨hlo, hhi⟩, htj⟩ ↦ ?_⟩
        · obtain ⟨t, ht⟩ := (ziminWord_eq_iff_step i (c + j)).1 hz
          have hft : f t = c + j := ht
          refine ⟨t, ⟨?_, ?_⟩, by omega⟩
          · rw [← not_lt, ← hlt_iff]; omega
          · rw [← hlt_iff]; omega
        · have hc_le : c ≤ f t := by rw [← not_lt, hlt_iff]; omega
          have hft_lt : f t < c + L := (hlt_iff t (c + L)).2 hhi
          refine ⟨by omega, (ziminWord_eq_iff_step i (c + j)).2 ⟨t, ?_⟩⟩
          change f t = c + j; omega
      have hinj : Set.InjOn (fun t ↦ f t - c) (Finset.Ico lo hi : Set ℕ) := by
        intro t₁ ht₁ t₂ ht₂ heq
        dsimp only at heq
        simp only [Finset.coe_Ico, Set.mem_Ico] at ht₁ ht₂
        have hc1 : c ≤ f t₁ := by rw [← not_lt, hlt_iff]; omega
        have hc2 : c ≤ f t₂ := by rw [← not_lt, hlt_iff]; omega
        exact hf_strict.injective (by omega)
      rw [letterSliceCount_eq_card_filter, hbij, Finset.card_image_of_injOn hinj, Nat.card_Ico]
    rw [hslice_eq a, hslice_eq b]
    set A : ℕ := 2 * P
    set D : ℕ := L * M
    have hA_pos : 0 < A := by omega
    have hdiv_step : ∀ U : ℕ, D / A ≤ (U + D) / A - U / A ∧ (U + D) / A - U / A ≤ D / A + 1 := by
      intro U
      have hU := (Nat.div_add_mod' U A).symm
      have hD := (Nat.div_add_mod' D A).symm
      have hUm : U % A < A := Nat.mod_lt U hA_pos
      have hDm : D % A < A := Nat.mod_lt D hA_pos
      have hsum : (U + D) / A = U / A + D / A + (U % A + D % A) / A := by
        conv_lhs => rw [hU, hD]
        rw [show U / A * A + U % A + (D / A * A + D % A) =
            (U % A + D % A) + (U / A + D / A) * A by ring,
          Nat.add_mul_div_right _ _ hA_pos, Nat.add_comm]
      have hrem_le : (U % A + D % A) / A ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hA_pos]; omega
      rw [hsum]
      generalize U / A = qU, D / A = qD, (U % A + D % A) / A = rem at hrem_le ⊢
      omega
    have ha_eq : (a + L) * M + P - 1 = (a * M + P - 1) + D := by
      have : (a + L) * M = a * M + D := Nat.add_mul a L M; omega
    have hb_eq : (b + L) * M + P - 1 = (b * M + P - 1) + D := by
      have : (b + L) * M = b * M + D := Nat.add_mul b L M; omega
    rw [ha_eq, hb_eq]
    have ha_bd := hdiv_step (a * M + P - 1)
    have hb_bd := hdiv_step (b * M + P - 1)
    omega

/-- Open conjecture of Altman, Gaujal, and Hordijk (*J. ACM* 47 (2000), 752–775) at alphabet size
`k`: for strictly decreasing positive reals `r : Fin k → ℝ`, a `1`-balanced word over `Fin k` with
letter densities `r` exists if and only if `r = twoPowerDensity k`. -/
def AltmanGaujalHordijkConjectureAt (k : ℕ) : Prop :=
  ∀ (r : Fin k → ℝ), StrictAnti r → (∀ i, 0 < r i) →
    ((∃ w : ℕ → Fin k, IsBalanced w 1 ∧ ∀ i, HasLetterDensity w i (r i)) ↔
      r = twoPowerDensity k)

theorem altmanGaujalHordijkConjectureAt_def (k : ℕ) :
    AltmanGaujalHordijkConjectureAt k =
      ∀ (r : Fin k → ℝ), StrictAnti r → (∀ i, 0 < r i) →
        ((∃ w : ℕ → Fin k, IsBalanced w 1 ∧ ∀ i, HasLetterDensity w i (r i)) ↔
          r = twoPowerDensity k) := rfl

@[simp, grind =] theorem altmanGaujalHordijkConjectureAt_iff {k : ℕ} :
    AltmanGaujalHordijkConjectureAt k ↔
      ∀ (r : Fin k → ℝ), StrictAnti r → (∀ i, 0 < r i) →
        ((∃ w : ℕ → Fin k, IsBalanced w 1 ∧ ∀ i, HasLetterDensity w i (r i)) ↔
          r = twoPowerDensity k) := Iff.rfl

/-- Open conjecture of Altman, Gaujal, and Hordijk (*J. ACM* 47 (2000), 752–775):
`AltmanGaujalHordijkConjectureAt k` holds for every `k ≥ 3`. -/
def AltmanGaujalHordijkConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → AltmanGaujalHordijkConjectureAt k

theorem altmanGaujalHordijkConjecture_def :
    AltmanGaujalHordijkConjecture = ∀ k : ℕ, 3 ≤ k → AltmanGaujalHordijkConjectureAt k := rfl

@[simp, grind =] theorem altmanGaujalHordijkConjecture_iff :
    AltmanGaujalHordijkConjecture ↔ ∀ k : ℕ, 3 ≤ k → AltmanGaujalHordijkConjectureAt k := Iff.rfl

/-- For every `k ≥ 1`, `twoPowerDensity k` is realized by the `1`-balanced Zimin word
`ziminWord k`. -/
theorem exists_isBalanced_hasLetterDensity_twoPowerDensity (k : ℕ) [NeZero k] :
    ∃ w : ℕ → Fin k, IsBalanced w 1 ∧ ∀ i, HasLetterDensity w i (twoPowerDensity k i) :=
  ⟨ziminWord k, isBalanced_ziminWord k, hasLetterDensity_ziminWord k⟩

/-- At `k = 1`, `AltmanGaujalHordijkConjectureAt 1` holds unconditionally. -/
theorem altmanGaujalHordijkConjectureAt_one : AltmanGaujalHordijkConjectureAt 1 := by
  intro r _ _
  refine ⟨fun ⟨w, _, hdens⟩ ↦ funext fun i ↦ ?_, fun hr ↦ ?_⟩
  · fin_cases i
    have hsum := sum_hasLetterDensity_eq_one hdens
    rw [Fin.sum_univ_one] at hsum
    have htp := sum_twoPowerDensity Nat.zero_lt_one
    rw [Fin.sum_univ_one] at htp
    exact hsum.trans htp.symm
  · rw [hr]; exact exists_isBalanced_hasLetterDensity_twoPowerDensity 1

end ZiminAndConjecture

/-! ### 4. Failure of the `k = 2` Analogue: the `(0, 0, 0, 1)^ω` Counterexample -/

section CounterexampleTwo

/-- The `4`-periodic binary infinite word `(0, 0, 0, 1)^ω` over `Fin 2`, equal to `1` when
`n % 4 = 3` and `0` otherwise. -/
def counterexampleWordTwo (n : ℕ) : Fin 2 := if n % 4 = 3 then 1 else 0

theorem counterexampleWordTwo_def (n : ℕ) :
    counterexampleWordTwo n = if n % 4 = 3 then 1 else 0 := rfl

private lemma counterexampleWordTwo_add_four (n : ℕ) :
    counterexampleWordTwo (n + 4) = counterexampleWordTwo n := by
  simp only [counterexampleWordTwo, Nat.add_mod_right]

private lemma counterexampleWordTwo_eq_one_iff (n : ℕ) :
    counterexampleWordTwo n = 1 ↔ ∃ t : ℕ, 4 * t + 3 = n := by
  simp only [counterexampleWordTwo]
  split_ifs with h
  · exact ⟨fun _ ↦ ⟨n / 4, by omega⟩, fun _ ↦ rfl⟩
  · exact ⟨(fun h01 ↦ by nomatch h01), fun ⟨t, ht⟩ ↦ absurd (by omega : n % 4 = 3) h⟩

private lemma letterSliceCount_counterexampleWordTwo_one (c L : ℕ) :
    letterSliceCount counterexampleWordTwo 1 c L = (c + L) / 4 - c / 4 := by
  have hbij : ((Finset.range L).filter fun j ↦ counterexampleWordTwo (c + j) = 1) =
      (Finset.Ico (c / 4) ((c + L) / 4)).image (fun t ↦ 4 * t + 3 - c) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico,
      counterexampleWordTwo_eq_one_iff]
    refine ⟨fun ⟨hj, t, ht⟩ ↦ ⟨t, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨t, ⟨hlo, hhi⟩, htj⟩ ↦ ⟨by omega, t, by omega⟩⟩
  have hinj : Set.InjOn (fun t ↦ 4 * t + 3 - c) (Finset.Ico (c / 4) ((c + L) / 4) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    simp only [Finset.coe_Ico, Set.mem_Ico] at ht₁ ht₂
    omega
  rw [letterSliceCount_eq_card_filter, hbij, Finset.card_image_of_injOn hinj, Nat.card_Ico]

/-- The density vector `![3 / 4, 1 / 4]` of `counterexampleWordTwo` on `Fin 2`. -/
noncomputable def counterexampleDensityTwo : Fin 2 → ℝ := ![3 / 4, 1 / 4]

theorem counterexampleDensityTwo_def :
    counterexampleDensityTwo = (![3 / 4, 1 / 4] : Fin 2 → ℝ) := rfl

@[simp, grind =] theorem counterexampleDensityTwo_zero : counterexampleDensityTwo 0 = 3 / 4 := rfl

@[simp, grind =] theorem counterexampleDensityTwo_one : counterexampleDensityTwo 1 = 1 / 4 := rfl

/-- `counterexampleDensityTwo` is strictly decreasing on `Fin 2`. -/
theorem strictAnti_counterexampleDensityTwo : StrictAnti counterexampleDensityTwo := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  norm_num

/-- Every entry of `counterexampleDensityTwo` is strictly positive. -/
theorem counterexampleDensityTwo_pos (i : Fin 2) : 0 < counterexampleDensityTwo i := by
  fin_cases i <;> norm_num [counterexampleDensityTwo]

/-- `counterexampleWordTwo` is `1`-balanced. -/
theorem isBalanced_counterexampleWordTwo : IsBalanced counterexampleWordTwo 1 := by
  intro a n i j
  fin_cases a
  · have hsum_i := sum_letterSliceCount_univ counterexampleWordTwo i n
    have hsum_j := sum_letterSliceCount_univ counterexampleWordTwo j n
    rw [Fin.sum_univ_two, letterSliceCount_counterexampleWordTwo_one] at hsum_i hsum_j
    change letterSliceCount counterexampleWordTwo 0 i n ≤
      letterSliceCount counterexampleWordTwo 0 j n + 1
    omega
  · change letterSliceCount counterexampleWordTwo 1 i n ≤
      letterSliceCount counterexampleWordTwo 1 j n + 1
    rw [letterSliceCount_counterexampleWordTwo_one, letterSliceCount_counterexampleWordTwo_one]
    omega

/-- Every letter `i : Fin 2` has density `counterexampleDensityTwo i` in
`counterexampleWordTwo`. -/
theorem hasLetterDensity_counterexampleWordTwo (i : Fin 2) :
    HasLetterDensity counterexampleWordTwo i (counterexampleDensityTwo i) := by
  fin_cases i
  · change HasLetterDensity counterexampleWordTwo 0 (counterexampleDensityTwo 0)
    have hd := hasLetterDensity_of_periodic (by omega : 0 < 4) counterexampleWordTwo_add_four 0
    have h0 : letterSliceCount counterexampleWordTwo 0 0 4 = 3 := by
      have hsum := sum_letterSliceCount_univ counterexampleWordTwo 0 4
      rw [Fin.sum_univ_two, letterSliceCount_counterexampleWordTwo_one] at hsum; omega
    rw [h0] at hd
    simpa only [counterexampleDensityTwo_zero, Nat.cast_ofNat] using hd
  · change HasLetterDensity counterexampleWordTwo 1 (counterexampleDensityTwo 1)
    have hd := hasLetterDensity_of_periodic (by omega : 0 < 4) counterexampleWordTwo_add_four 1
    have h1 : letterSliceCount counterexampleWordTwo 1 0 4 = 1 := by
      rw [letterSliceCount_counterexampleWordTwo_one]
    rw [h1] at hd
    simpa only [counterexampleDensityTwo_one, Nat.cast_one, Nat.cast_ofNat] using hd

/-- For each `i : Fin 2`, `counterexampleWordTwo` has two occurrences `p < q` of `i` with all
strictly intervening letters `< i`. -/
theorem exists_no_gt_between_counterexampleWordTwo (i : Fin 2) :
    ∃ p q : ℕ, p < q ∧ counterexampleWordTwo p = i ∧ counterexampleWordTwo q = i ∧
      ∀ m : ℕ, p < m → m < q → counterexampleWordTwo m < i := by
  fin_cases i
  · exact ⟨0, 1, by omega, by decide, by decide, fun m hm0 hm1 ↦ by omega⟩
  · refine ⟨3, 7, by omega, by decide, by decide, fun m hm3 hm7 ↦ ?_⟩
    have hm_ne : m % 4 ≠ 3 := by omega
    change counterexampleWordTwo m < 1
    simp only [counterexampleWordTwo, hm_ne, ↓reduceIte]
    decide

/-- `counterexampleDensityTwo` differs from the dyadic `(2, 2)`-power density
`twoPowerDensity 2`. -/
theorem counterexampleDensityTwo_ne_twoPowerDensity :
    counterexampleDensityTwo ≠ twoPowerDensity 2 := by
  intro h
  have h0 := congrFun h 0
  simp only [counterexampleDensityTwo_zero, twoPowerDensity_apply, Fin.val_zero] at h0
  norm_num at h0

/-- The `k = 2` analogue `AltmanGaujalHordijkConjectureAt 2` of the Altman–Gaujal–Hordijk
conjecture is false, witnessed by `counterexampleWordTwo`. -/
theorem not_altmanGaujalHordijkConjectureAt_two : ¬ AltmanGaujalHordijkConjectureAt 2 := by
  intro h
  have hiff := h counterexampleDensityTwo strictAnti_counterexampleDensityTwo
    counterexampleDensityTwo_pos
  exact counterexampleDensityTwo_ne_twoPowerDensity
    (hiff.1 ⟨counterexampleWordTwo, isBalanced_counterexampleWordTwo,
      hasLetterDensity_counterexampleWordTwo⟩)

end CounterexampleTwo

end InfiniteWord
