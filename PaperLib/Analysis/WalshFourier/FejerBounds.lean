module

public import PaperLib.Analysis.WalshFourier.Fejer

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Block Decomposition and Upper Bounds for Walsh–Fejér Kernels

This module defines the maximal contiguous set-bit block decomposition (`BitBlock`, `bitBlocks`) of
natural numbers and proves the sharp upper bound $|n K_n| \le 4 \sum_{b} \bigl(2^{l_b} K_{2^{l_b}} +
2^{t_b} K_{2^{t_b}} + 2^{l_b} \sum_{k=l_b}^{t_b} D_{2^k}\bigr)$ (`lemma5`).

## Main declarations

* `MeasureTheory.WalshFourier.BitBlock`, `MeasureTheory.WalshFourier.bitBlocks`: decomposition of a
  positive integer $n$ into maximal contiguous set-bit intervals $[l_i, t_i]$.
* `MeasureTheory.WalshFourier.bitBlock_partition`,
  `MeasureTheory.WalshFourier.BitBlock.hi_le_leadingBit`: partition property and upper bit
  bound for maximal blocks.
* `MeasureTheory.WalshFourier.abs_mul_fejerKernel_le_four_mul`: upper bound on $|n K_n|$ with
  explicit constant $4$ (`lemma5`).
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory.WalshFourier

namespace MeasureTheory.WalshFourier

/-! ### 1. Maximal Contiguous Bit-Block Decomposition -/

/-- A maximal contiguous block `[lo, hi]` of set bits in the binary expansion of `n`:
all bits `k ∈ [lo, hi]` are `1`, while bit `lo - 1` (if `lo > 0`) and bit `hi + 1` are `0`. -/
@[ext]
structure BitBlock where
  /-- Lowest bit index `l_i` of the contiguous set-bit block. -/
  lo : ℕ
  /-- Highest bit index `t_i` of the contiguous set-bit block. -/
  hi : ℕ
  /-- Nonemptiness of the block (`l_i ≤ t_i`). -/
  lo_le_hi : lo ≤ hi
  deriving DecidableEq

/-- Check whether `b` is a maximal contiguous block of `1`-bits in `n`. -/
def IsBitBlockOf (n : ℕ) (b : BitBlock) : Prop :=
  (∀ k ∈ Finset.Icc b.lo b.hi, n.testBit k = true) ∧
    (0 < b.lo → n.testBit (b.lo - 1) = false) ∧
    n.testBit (b.hi + 1) = false

/-- Scan upward from `k` for at most `bound` steps to find the top index of a contiguous `1`-bit
block. -/
def findBlockTop (n k bound : ℕ) : ℕ :=
  match bound with
  | 0 => k
  | b + 1 => if n.testBit (k + 1) then findBlockTop n (k + 1) b else k

lemma le_findBlockTop (n k bound : ℕ) : k ≤ findBlockTop n k bound := by
  induction bound generalizing k with
  | zero => exact le_rfl
  | succ b ih =>
    unfold findBlockTop
    split_ifs
    · exact (Nat.le_succ k).trans (ih (k + 1))
    · exact le_rfl

private lemma findBlockTop_spec {n k bound : ℕ} (hk : n.testBit k = true)
    (hb : leadingBit n + 1 ≤ k + bound) :
    (∀ j ∈ Finset.Icc k (findBlockTop n k bound), n.testBit j = true) ∧
      n.testBit (findBlockTop n k bound + 1) = false := by
  induction bound generalizing k with
  | zero =>
    have hgt : leadingBit n < k := by omega
    have hfalse : n.testBit k = false := testBit_eq_false_of_leadingBit_lt hgt
    rw [hfalse] at hk
    exact Bool.false_ne_true hk |>.elim
  | succ b ih =>
    unfold findBlockTop
    by_cases hk1 : n.testBit (k + 1) = true
    · rw [ite_eq_left hk1]
      have hres := ih hk1 (by omega)
      refine ⟨fun j hj ↦ ?_, hres.2⟩
      rw [Finset.mem_Icc] at hj
      rcases eq_or_lt_of_le hj.1 with rfl | hlt
      · exact hk
      · exact hres.1 j (Finset.mem_Icc.2 ⟨hlt, hj.2⟩)
    · rw [ite_eq_right hk1]
      have hk1f : n.testBit (k + 1) = false := by
        cases h : n.testBit (k + 1)
        · rfl
        · exact False.elim (hk1 h)
      refine ⟨fun j hj ↦ ?_, hk1f⟩
      rw [Finset.mem_Icc] at hj
      rw [show j = k by omega]
      exact hk

private lemma findBlockTop_unique {n k bound t : ℕ} (hkt_le : k ≤ t)
    (hall : ∀ j ∈ Finset.Icc k t, n.testBit j = true) (ht1 : n.testBit (t + 1) = false)
    (hle : t ≤ k + bound) : findBlockTop n k bound = t := by
  induction bound generalizing k with
  | zero =>
    have hkt : k = t := by omega
    subst hkt
    rfl
  | succ b ih =>
    unfold findBlockTop
    by_cases hkt : k = t
    · subst hkt
      rw [ite_eq_right (by rw [ht1]; simp)]
    · have hk_lt : k < t := lt_of_le_of_ne hkt_le hkt
      have hk1 : n.testBit (k + 1) = true := hall (k + 1) (Finset.mem_Icc.2 ⟨by omega, hk_lt⟩)
      rw [ite_eq_left hk1]
      exact ih (by omega)
        (fun j hj ↦ hall j (Finset.mem_Icc.2 ⟨(Nat.le_succ k).trans (Finset.mem_Icc.1 hj).1,
          (Finset.mem_Icc.1 hj).2⟩)) (by omega)

/-- The finite list of all maximal contiguous `1`-bit blocks `[l_i, t_i]` of `n` (in increasing
order of `lo`). -/
def bitBlocks (n : ℕ) : List BitBlock :=
  let starts := (List.range (leadingBit n + 1)).filter
    (fun l ↦ n.testBit l && (decide (l = 0) || !n.testBit (l - 1)))
  starts.map fun l ↦
    ⟨l, findBlockTop n l (leadingBit n + 1), le_findBlockTop n l (leadingBit n + 1)⟩

@[simp]
theorem bitBlocks_zero : bitBlocks 0 = [] := by
  simp [bitBlocks]

theorem mem_bitBlocks_iff {n : ℕ} {b : BitBlock} :
    b ∈ bitBlocks n ↔ IsBitBlockOf n b := by
  unfold bitBlocks
  simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨l, ⟨hl_range, hl_bit, hl_prev⟩, rfl⟩
    have hspec := findBlockTop_spec hl_bit (by omega : leadingBit n + 1 ≤ l + (leadingBit n + 1))
    refine ⟨hspec.1, fun hlpos ↦ ?_, hspec.2⟩
    rcases hl_prev with rfl | hprev
    · exact False.elim ((Nat.lt_irrefl 0) hlpos)
    · exact hprev
  · rintro ⟨hall, hprev, hnext⟩
    have hl_mem : b.lo ∈ Finset.Icc b.lo b.hi := Finset.mem_Icc.2 ⟨le_rfl, b.lo_le_hi⟩
    have hl_bit : n.testBit b.lo = true := hall b.lo hl_mem
    have hl_le : b.lo < leadingBit n + 1 := by
      by_contra hge
      have hlt : leadingBit n < b.lo := by omega
      rw [testBit_eq_false_of_leadingBit_lt hlt] at hl_bit
      exact Bool.false_ne_true hl_bit
    have hhi_le : b.hi ≤ leadingBit n := by
      by_contra hge
      have hlt : leadingBit n < b.hi := by omega
      have hhi_bit := hall b.hi (Finset.mem_Icc.2 ⟨b.lo_le_hi, le_rfl⟩)
      rw [testBit_eq_false_of_leadingBit_lt hlt] at hhi_bit
      exact Bool.false_ne_true hhi_bit
    refine ⟨b.lo, ⟨hl_le, hl_bit, ?_⟩, ?_⟩
    · by_cases hl0 : b.lo = 0
      · exact Or.inl hl0
      · exact Or.inr (hprev (Nat.pos_of_ne_zero hl0))
    · have htop : findBlockTop n b.lo (leadingBit n + 1) = b.hi :=
        findBlockTop_unique b.lo_le_hi hall hnext (by omega)
      ext
      · rfl
      · exact htop

@[simp]
theorem bitBlocks_two_pow (k : ℕ) : bitBlocks (2 ^ k) = [⟨k, k, le_rfl⟩] := by
  have hsingle : ∀ b ∈ bitBlocks (2 ^ k), b = ⟨k, k, le_rfl⟩ := fun b hb ↦ by
    have hbis := mem_bitBlocks_iff.1 hb
    have hlo_eq : b.lo = k := by
      have hbit := hbis.1 b.lo (Finset.mem_Icc.2 ⟨le_rfl, b.lo_le_hi⟩)
      by_contra hne
      rw [Nat.testBit_two_pow_of_ne (Ne.symm hne)] at hbit
      exact Bool.false_ne_true hbit
    have hhi_eq : b.hi = k := by
      have hbit := hbis.1 b.hi (Finset.mem_Icc.2 ⟨b.lo_le_hi, le_rfl⟩)
      by_contra hne
      rw [Nat.testBit_two_pow_of_ne (Ne.symm hne)] at hbit
      exact Bool.false_ne_true hbit
    ext <;> simp [hlo_eq, hhi_eq]
  have hmem : (⟨k, k, le_rfl⟩ : BitBlock) ∈ bitBlocks (2 ^ k) := by
    rw [mem_bitBlocks_iff]
    refine ⟨fun j hj ↦ ?_, fun hkpos ↦ ?_, ?_⟩
    · rw [Finset.mem_Icc] at hj
      have hj_eq : j = k := le_antisymm hj.2 hj.1
      rw [hj_eq, Nat.testBit_two_pow_self]
    · have hkne : k ≠ k - 1 := by
        change 0 < k at hkpos
        omega
      exact Nat.testBit_two_pow_of_ne hkne
    · have hk1 : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
      exact Nat.testBit_two_pow_of_ne hk1
  rcases hlen : bitBlocks (2 ^ k) with _ | ⟨a, l⟩
  · rw [hlen] at hmem
    simp at hmem
  · have ha : a = ⟨k, k, le_rfl⟩ := hsingle a (by rw [hlen]; simp)
    subst ha
    have hl : l = [] := by
      rcases hl' : l with _ | ⟨b, l'⟩
      · rfl
      · exfalso
        have hnd : (bitBlocks (2 ^ k)).Nodup := by
          unfold bitBlocks
          refine List.Nodup.map (fun l₁ l₂ h ↦ congrArg BitBlock.lo h)
            (List.Nodup.filter _ List.nodup_range)
        rw [hlen, hl'] at hnd
        have hb : b = ⟨k, k, le_rfl⟩ := hsingle b (by rw [hlen, hl']; simp)
        subst hb
        simp at hnd
    rw [hl]

theorem nodup_bitBlocks (n : ℕ) : (bitBlocks n).Nodup := by
  unfold bitBlocks
  refine List.Nodup.map ?_ (List.Nodup.filter _ List.nodup_range)
  intro l₁ l₂ h
  exact congrArg BitBlock.lo h

theorem bitBlock_partition (n : ℕ) {k : ℕ} (hk : n.testBit k = true) :
    ∃! b ∈ bitBlocks n, k ∈ Finset.Icc b.lo b.hi := by
  have hex_lo : ∃ l ≤ k, n.testBit l = true ∧ (∀ j, l ≤ j → j ≤ k → n.testBit j = true) ∧
      (0 < l → n.testBit (l - 1) = false) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨0, le_rfl, hk, fun j h1 h2 ↦ by rw [show j = 0 by omega]; exact hk, fun h ↦ by omega⟩
      · by_cases hkpred : n.testBit (k - 1) = true
        · obtain ⟨l, hlk1, hl_bit, hall, hprev⟩ := ih (k - 1) (by omega) hkpred
          refine ⟨l, by omega, hl_bit, fun j h1 h2 ↦ ?_, hprev⟩
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact hk
          · exact hall j h1 (by omega)
        · have hkpred_f : n.testBit (k - 1) = false := by
            cases h : n.testBit (k - 1) <;> [rfl; exact False.elim (hkpred h)]
          refine ⟨k, le_rfl, hk, fun j h1 h2 ↦ ?_, fun _ ↦ hkpred_f⟩
          rw [show j = k by omega]
          exact hk
  obtain ⟨l, hlk, hl_bit, hall_lk, hprev⟩ := hex_lo
  set t := findBlockTop n l (leadingBit n + 1)
  have hl_lt : l ≤ leadingBit n := by
    by_contra hgt
    have := testBit_eq_false_of_leadingBit_lt (by omega : leadingBit n < l)
    rw [this] at hl_bit
    exact Bool.false_ne_true hl_bit
  have ht_spec := findBlockTop_spec hl_bit (by omega : leadingBit n + 1 ≤ l + (leadingBit n + 1))
  have hb_is : IsBitBlockOf n ⟨l, t, le_findBlockTop n l _⟩ := ⟨ht_spec.1, hprev, ht_spec.2⟩
  have hk_le_t : k ≤ t := by
    by_contra hgt
    have ht1_le_k : t + 1 ≤ k := by omega
    have ht1_true : n.testBit (t + 1) = true :=
      hall_lk (t + 1) ((le_findBlockTop n l _).trans (Nat.le_succ t)) ht1_le_k
    rw [ht_spec.2] at ht1_true
    exact Bool.false_ne_true ht1_true
  refine ⟨⟨l, t, le_findBlockTop n l _⟩,
    ⟨(mem_bitBlocks_iff).2 hb_is, Finset.mem_Icc.2 ⟨hlk, hk_le_t⟩⟩, ?_⟩
  intro b' ⟨hb'_mem, hk'_mem⟩
  have hb'_is := mem_bitBlocks_iff.1 hb'_mem
  rw [Finset.mem_Icc] at hk'_mem
  have hlo_eq : b'.lo = l := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hl_pos : 0 < l := by omega
      have hl1_mem : l - 1 ∈ Finset.Icc b'.lo b'.hi :=
        Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have ht1 := hb'_is.1 (l - 1) hl1_mem
      rw [hprev hl_pos] at ht1
      exact Bool.false_ne_true ht1
    · have hb_pos : 0 < b'.lo := by omega
      have hb1_mem : b'.lo - 1 ∈ Finset.Icc l k :=
        Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have ht1 := hall_lk (b'.lo - 1) (Finset.mem_Icc.1 hb1_mem).1 (Finset.mem_Icc.1 hb1_mem).2
      rw [hb'_is.2.1 hb_pos] at ht1
      exact Bool.false_ne_true ht1
  have hhi_eq : b'.hi = t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb1_mem : b'.hi + 1 ∈ Finset.Icc l t :=
        Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have ht1 := ht_spec.1 (b'.hi + 1) hb1_mem
      rw [hb'_is.2.2] at ht1
      exact Bool.false_ne_true ht1
    · have ht1_mem : t + 1 ∈ Finset.Icc b'.lo b'.hi :=
        Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have ht1 := hb'_is.1 (t + 1) ht1_mem
      rw [ht_spec.2] at ht1
      exact Bool.false_ne_true ht1
  ext <;> simp [hlo_eq, hhi_eq]

/-- Any maximal contiguous bit-block `b` of `n` satisfies `b.hi ≤ leadingBit n`. -/
theorem BitBlock.hi_le_leadingBit {n : ℕ} {b : BitBlock} (hb : b ∈ bitBlocks n) :
    b.hi ≤ leadingBit n := by
  have hbit := (mem_bitBlocks_iff.1 hb).1 b.hi (Finset.mem_Icc.2 ⟨b.lo_le_hi, le_rfl⟩)
  by_contra hgt
  rw [testBit_eq_false_of_leadingBit_lt (by omega)] at hbit
  exact Bool.false_ne_true hbit

/-! ### 2. Sharp Upper Bound on $|n K_n|$ (`lemma5`) -/

private lemma sum_Icc_two_pow (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (2 : ℝ) ^ k = (2 : ℝ) ^ (b + 1) - (2 : ℝ) ^ a := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp [pow_succ']
    ring
  | succ b hab ihb =>
    have hsplit : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : b + 1 ∉ Finset.Icc a b := by simp
    rw [hsplit, Finset.sum_insert hnot, ihb, pow_succ']
    ring

private lemma sum_Icc_four_pow_three_mul (a b : ℕ) (hab : a ≤ b) :
    3 * ∑ k ∈ Finset.Icc a b, (2 : ℝ) ^ (2 * k) =
      (2 : ℝ) ^ (2 * (b + 1)) - (2 : ℝ) ^ (2 * a) := by
  have hstep : ∀ c : ℕ, (4 : ℝ) * (2 : ℝ) ^ (2 * c) = (2 : ℝ) ^ (2 * (c + 1)) := fun c ↦ by
    rw [show 2 * (c + 1) = 2 * c + 2 by ring, pow_add]
    ring
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have h4 : (2 : ℝ) ^ (2 * (a + 1)) = 4 * (2 : ℝ) ^ (2 * a) := (hstep a).symm
    linarith
  | succ b hab ihb =>
    have hsplit : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : b + 1 ∉ Finset.Icc a b := by simp
    rw [hsplit, Finset.sum_insert hnot, mul_add, ihb]
    have h4 : (2 : ℝ) ^ (2 * (b + 1 + 1)) = 4 * (2 : ℝ) ^ (2 * (b + 1)) := (hstep (b + 1)).symm
    linarith

private lemma abs_prod_walsh (s : Finset ℕ) (x : DyadicGroup) :
    |∏ j ∈ s, walsh (2 ^ j) x| = 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun j _ ↦ abs_walsh (2 ^ j) x

/-- Per-block upper bound on Gát's block sum over `[l, t]`. -/
private theorem single_block_gat_bound {l t n_low : ℕ} (hlt : l ≤ t)
    (hn_low : if l = 0 then n_low = 0 else n_low < 2 ^ (l - 1)) (x : DyadicGroup) :
    |∑ k ∈ Finset.Icc l t,
      (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) *
        ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
          (((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * dirichletKernel (2 ^ k) x))| ≤
      4 * ((2 : ℝ) ^ l * fejerKernel (2 ^ l) x + (2 : ℝ) ^ t * fejerKernel (2 ^ t) x +
        (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x) := by
  have hnonneg_rhs : 0 ≤ (2 : ℝ) ^ l * fejerKernel (2 ^ l) x +
      (2 : ℝ) ^ t * fejerKernel (2 ^ t) x +
      (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg l x)
    · exact mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg t x)
    · exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ ↦ dirichletKernel_two_pow_nonneg k x)
  have hn_low_le : (n_low : ℝ) ≤ (2 : ℝ) ^ l / 2 := by
    by_cases hl0 : l = 0
    · subst hl0
      simp only [↓reduceIte] at hn_low
      rw [hn_low]
      norm_num
    · rw [ite_eq_right hl0] at hn_low
      have h1 : (n_low : ℝ) ≤ (2 : ℝ) ^ (l - 1) := by exact_mod_cast hn_low.le
      have h2 : (2 : ℝ) ^ (l - 1) = (2 : ℝ) ^ l / 2 := by
        rw [← pow_sub_one_mul hl0 (2 : ℝ)]
        ring
      linarith
  have hn_low_lt : (n_low : ℝ) ≤ (2 : ℝ) ^ l := by
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ l by positivity]
  by_cases h_two_low : ∃ a < l, ∃ b < l, a ≠ b ∧ x a ≠ 0 ∧ x b ≠ 0
  · obtain ⟨a, hal, b, hbl, hab, hxa, hxb⟩ := h_two_low
    have hzero_term : ∀ k ∈ Finset.Icc l t,
        (2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
          (((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) = 0 := fun k hk ↦ by
      have hlk : l ≤ k := (Finset.mem_Icc.1 hk).1
      have hnot0 : x ∉ originCylinder k := fun hx0 ↦ hxa (hx0 a (hal.trans_le hlk))
      have hnot1 : ∀ r < k, x ∉ cylinder k (basisVec r) := fun r _ hxr ↦ by
        by_cases har : a = r
        · subst har
          have := hxr b (hbl.trans_le hlk)
          rw [basisVec_ne hab.symm] at this
          exact hxb this
        · have := hxr a (hal.trans_le hlk)
          rw [basisVec_ne har] at this
          exact hxa this
      rw [fejerKernel_two_pow_of_notMem hnot0 hnot1, dirichletKernel_two_pow_of_notMem hnot0,
        mul_zero, mul_zero, add_zero]
    have hsum0 : (∑ k ∈ Finset.Icc l t,
        (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) *
          ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            (((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * dirichletKernel (2 ^ k) x))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [hzero_term k hk, mul_zero]
    rw [hsum0, abs_zero]
    linarith
  by_cases h_one_low : ∃ r < l, x r ≠ 0
  · obtain ⟨r, hrl, hxr⟩ := h_one_low
    have huniq_low : ∀ j < l, j ≠ r → x j = 0 := fun j hjl hjr ↦ by
      by_contra hj0
      exact h_two_low ⟨r, hrl, j, hjl, hjr.symm, hxr, hj0⟩
    have hxr1 : x r = 1 := (zmod2_eq_zero_or_one (x r)).resolve_left hxr
    have hD0 : ∀ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x = 0 := fun k hk ↦ by
      refine dirichletKernel_two_pow_of_notMem fun hx0 ↦ ?_
      exact hxr (hx0 r (hrl.trans_le (Finset.mem_Icc.1 hk).1))
    by_cases h_mid : ∃ m ∈ Finset.Ico l t, x m ≠ 0
    · let m := Nat.find h_mid
      have hm_spec := Nat.find_spec h_mid
      have hm_mem : m ∈ Finset.Ico l t := hm_spec.1
      have hlm : l ≤ m := (Finset.mem_Ico.1 hm_mem).1
      have hmt : m < t := (Finset.mem_Ico.1 hm_mem).2
      have hxm : x m ≠ 0 := hm_spec.2
      have hm_min : ∀ j, l ≤ j → j < m → x j = 0 := fun j hlj hjm ↦ by
        by_contra hj0
        exact Nat.find_min h_mid hjm ⟨Finset.mem_Ico.2 ⟨hlj, hjm.trans hmt⟩, hj0⟩
      have hxm1 : x m = 1 := (zmod2_eq_zero_or_one (x m)).resolve_left hxm
      have hgt_m : ∀ k ∈ Finset.Icc (m + 1) t,
          (2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            (((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) = 0 := fun k hk ↦ by
        have hmk : m + 1 ≤ k := (Finset.mem_Icc.1 hk).1
        have hnot0 : x ∉ originCylinder k := fun hx0 ↦ hxr (hx0 r (hrl.trans_le (by omega)))
        have hnot1 : ∀ s < k, x ∉ cylinder k (basisVec s) := fun s _ hxs ↦ by
          by_cases hsr : r = s
          · subst hsr
            have := hxs m (by omega)
            rw [basisVec_ne (show m ≠ r by omega)] at this
            exact hxm this
          · have := hxs r (hrl.trans_le (by omega))
            rw [basisVec_ne hsr] at this
            exact hxr this
        rw [fejerKernel_two_pow_of_notMem hnot0 hnot1, dirichletKernel_two_pow_of_notMem hnot0,
          mul_zero, mul_zero, add_zero]
      have hle_m : ∀ k ∈ Finset.Icc l m,
          (2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            (((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
            (2 : ℝ) ^ k * (2 : ℝ) ^ ((r : ℤ) - 1) := fun k hk ↦ by
        have hlk : l ≤ k := (Finset.mem_Icc.1 hk).1
        have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
        have hmem_r : x ∈ cylinder k (basisVec r) := fun j hj ↦ by
          by_cases hjr : j = r
          · subst hjr; simp [hxr1]
          · rw [basisVec_ne hjr]
            by_cases hjl : j < l
            · exact huniq_low j hjl hjr
            · exact hm_min j (by omega) (hj.trans_le hkm)
        rw [fejerKernel_two_pow_of_mem_cylinder_basisVec (hrl.trans_le hlk) hmem_r,
          hD0 k (Finset.mem_Icc.2 ⟨hlk, hkm.trans hmt.le⟩), mul_zero, add_zero]
      let P_top := ∏ j ∈ Finset.Icc (m + 1) t, walsh (2 ^ j) x
      have hP_abs : |P_top| = 1 := abs_prod_walsh _ x
      have hsign_eq : ∀ k ∈ Finset.Icc l m,
          ∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x =
            (if k = m then 1 else -1) * P_top := fun k hk ↦ by
        have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
        have hsplit_j : Finset.Icc (k + 1) t = Finset.Icc (k + 1) m ∪ Finset.Icc (m + 1) t := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj_j : Disjoint (Finset.Icc (k + 1) m) (Finset.Icc (m + 1) t) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_Icc] at hj1 hj2; omega
        rw [hsplit_j, Finset.prod_union hdisj_j]
        congr 1
        by_cases heq : k = m
        · subst heq
          simp
        · rw [ite_eq_right heq]
          have hmem_m : m ∈ Finset.Icc (k + 1) m := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
          rw [← Finset.mul_prod_erase _ _ hmem_m]
          have hrest1 : ∏ j ∈ (Finset.Icc (k + 1) m).erase m, walsh (2 ^ j) x = 1 := by
            refine Finset.prod_eq_one fun j hj ↦ ?_
            have hj_mem := Finset.mem_erase.1 hj
            have hk1j : k + 1 ≤ j := (Finset.mem_Icc.1 hj_mem.2).1
            have hjm : j < m := lt_of_le_of_ne (Finset.mem_Icc.1 hj_mem.2).2 hj_mem.1
            have hlj : l ≤ j := (Finset.mem_Icc.1 hk).1.trans (by omega)
            rw [walsh_two_pow, rademacher_apply_zero (hm_min j hlj hjm)]
          rw [hrest1, mul_one, walsh_two_pow, rademacher_apply_one hxm1]
      have hsplit_sum : Finset.Icc l t = Finset.Icc l m ∪ Finset.Icc (m + 1) t := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj_sum : Disjoint (Finset.Icc l m) (Finset.Icc (m + 1) t) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2; omega
      conv_lhs => rw [hsplit_sum, Finset.sum_union hdisj_sum]
      have hzero_tail : ∑ k ∈ Finset.Icc (m + 1) t,
          (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              (((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hgt_m k hk, mul_zero]
      conv_lhs => rw [hzero_tail, add_zero]
      have hcollapse :
          ∑ k ∈ Finset.Icc l m,
            (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) *
              ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
                (((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)) =
            P_top * (2 : ℝ) ^ l * (2 : ℝ) ^ ((r : ℤ) - 1) := by
        have hcongr : ∑ k ∈ Finset.Icc l m,
            (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) *
              ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
                (((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)) =
            ∑ k ∈ Finset.Icc l m,
              P_top * (2 : ℝ) ^ ((r : ℤ) - 1) * ((if k = m then 1 else -1) * (2 : ℝ) ^ k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hsign_eq k hk, hle_m k hk]
          ring
        rw [hcongr, ← Finset.mul_sum]
        have hmem_m : m ∈ Finset.Icc l m := Finset.mem_Icc.2 ⟨hlm, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hmem_m, ite_eq_left rfl, one_mul]
        have herase : (Finset.Icc l m).erase m = Finset.Icc l (m - 1) := by
          ext k; simp only [Finset.mem_erase, Finset.mem_Icc]
          constructor
          · rintro ⟨hkne, h1, h2⟩; exact ⟨h1, Nat.le_pred_of_lt (lt_of_le_of_ne h2 hkne)⟩
          · rintro ⟨h1, h2⟩
            have hm_pos : 1 ≤ m := by omega
            exact ⟨by omega, h1, h2.trans (Nat.sub_le m 1)⟩
        rw [herase]
        have hgeom : (2 : ℝ) ^ m +
            ∑ k ∈ Finset.Icc l (m - 1), (if k = m then (1 : ℝ) else -1) * (2 : ℝ) ^ k =
            (2 : ℝ) ^ l := by
          have hneg : ∑ k ∈ Finset.Icc l (m - 1), (if k = m then (1 : ℝ) else -1) * (2 : ℝ) ^ k =
              - ∑ k ∈ Finset.Icc l (m - 1), (2 : ℝ) ^ k := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkm : k < m := by
              have hle : k ≤ m - 1 := (Finset.mem_Icc.1 hk).2
              have hm_pos : 1 ≤ m :=
                Nat.one_le_of_lt (lt_of_le_of_ne (hlm.trans (by omega)) (fun h ↦ by
                  have := (Finset.mem_Icc.1 hk).1
                  omega))
              omega
            rw [ite_eq_right hkm.ne, neg_one_mul]
          rw [hneg]
          clear hneg
          by_cases hlm_eq : l = m
          · rw [← hlm_eq]
            have hmt_emp : Finset.Icc l (l - 1) = ∅ := by
              ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hmt_emp, Finset.sum_empty]
            ring
          · have hlm_lt : l ≤ m - 1 := by omega
            rw [sum_Icc_two_pow l (m - 1) hlm_lt, Nat.sub_add_cancel (by omega : 1 ≤ m)]
            ring
        rw [hgeom]
        ring
      conv_lhs => rw [hcollapse, abs_mul, abs_mul, hP_abs, one_mul]
      have hl_mem_r : x ∈ cylinder l (basisVec r) := fun j hj ↦ by
        by_cases hjr : j = r
        · subst hjr; simp [hxr1]
        · rw [basisVec_ne hjr]
          exact huniq_low j hj hjr
      have hfl : (2 : ℝ) ^ l * fejerKernel (2 ^ l) x = (2 : ℝ) ^ l * (2 : ℝ) ^ ((r : ℤ) - 1) := by
        rw [fejerKernel_two_pow_of_mem_cylinder_basisVec hrl hl_mem_r]
      conv_lhs => rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← hfl]
      have h1 : 0 ≤ (2 : ℝ) ^ l * fejerKernel (2 ^ l) x :=
        mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg l x)
      have h2 : 0 ≤ (2 : ℝ) ^ t * fejerKernel (2 ^ t) x :=
        mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg t x)
      have h3 : 0 ≤ (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ dirichletKernel_two_pow_nonneg k x)
      linarith
    · have hall_m : ∀ k ∈ Finset.Ico l t, x k = 0 := fun k hk ↦ by
        by_contra hk0
        exact h_mid ⟨k, hk, hk0⟩
      have hterm_le : ∀ k ∈ Finset.Icc l t,
          |(∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              (((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * dirichletKernel (2 ^ k) x))| ≤
            (2 : ℝ) ^ k * (2 : ℝ) ^ ((r : ℤ) - 1) := fun k hk ↦ by
        have hlk : l ≤ k := (Finset.mem_Icc.1 hk).1
        have hkt : k ≤ t := (Finset.mem_Icc.1 hk).2
        have hmem_r : x ∈ cylinder k (basisVec r) := fun j hj ↦ by
          by_cases hjr : j = r
          · subst hjr; simp [hxr1]
          · rw [basisVec_ne hjr]
            by_cases hjl : j < l
            · exact huniq_low j hjl hjr
            · exact hall_m j (Finset.mem_Ico.2 ⟨by omega, hj.trans_le hkt⟩)
        rw [abs_mul, abs_prod_walsh, one_mul,
          fejerKernel_two_pow_of_mem_cylinder_basisVec (hrl.trans_le hlk) hmem_r,
          hD0 k hk, mul_zero, add_zero, abs_of_nonneg (by positivity)]
      have hsum_le : |∑ k ∈ Finset.Icc l t,
          (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              (((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * dirichletKernel (2 ^ k) x))| ≤
          ∑ k ∈ Finset.Icc l t, (2 : ℝ) ^ k * (2 : ℝ) ^ ((r : ℤ) - 1) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
      have hgeom : ∑ k ∈ Finset.Icc l t, (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ t := by
        rw [sum_Icc_two_pow l t hlt, pow_succ']
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ l by positivity]
      have hmem_t : x ∈ cylinder t (basisVec r) := fun j hj ↦ by
        by_cases hjr : j = r
        · subst hjr; simp [hxr1]
        · rw [basisVec_ne hjr]
          by_cases hjl : j < l
          · exact huniq_low j hjl hjr
          · exact hall_m j (Finset.mem_Ico.2 ⟨by omega, hj⟩)
      have hft : (2 : ℝ) ^ t * fejerKernel (2 ^ t) x = (2 : ℝ) ^ t * (2 : ℝ) ^ ((r : ℤ) - 1) := by
        rw [fejerKernel_two_pow_of_mem_cylinder_basisVec (hrl.trans_le hlt) hmem_t]
      calc
        |∑ k ∈ Finset.Icc l t, _| ≤ ∑ k ∈ Finset.Icc l t, (2 : ℝ) ^ k * (2 : ℝ) ^ ((r : ℤ) - 1) :=
          hsum_le
        _ = (∑ k ∈ Finset.Icc l t, (2 : ℝ) ^ k) * (2 : ℝ) ^ ((r : ℤ) - 1) := by
          rw [← Finset.sum_mul]
        _ ≤ (2 * (2 : ℝ) ^ t) * (2 : ℝ) ^ ((r : ℤ) - 1) :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
        _ = 2 * ((2 : ℝ) ^ t * fejerKernel (2 ^ t) x) := by rw [hft]; ring
        _ ≤ 4 * ((2 : ℝ) ^ l * fejerKernel (2 ^ l) x + (2 : ℝ) ^ t * fejerKernel (2 ^ t) x +
              (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x) := by
          have h1 : 0 ≤ (2 : ℝ) ^ l * fejerKernel (2 ^ l) x :=
            mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg l x)
          have h2 : 0 ≤ (2 : ℝ) ^ t * fejerKernel (2 ^ t) x :=
            mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg t x)
          have h3 : 0 ≤ (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x :=
            mul_nonneg (by positivity)
              (Finset.sum_nonneg fun k _ ↦ dirichletKernel_two_pow_nonneg k x)
          linarith
  have hx_Il : x ∈ originCylinder l := fun j hjl ↦ by
    by_contra hj0
    exact h_one_low ⟨j, hjl, hj0⟩
  by_cases h_zero_mid : ∀ m ∈ Finset.Icc l t, x m = 0
  · have hx_It : x ∈ originCylinder t := fun j hjt ↦ by
      by_cases hjl : j < l
      · exact hx_Il j hjl
      · exact h_zero_mid j (Finset.mem_Icc.2 ⟨by omega, hjt.le⟩)
    have hx_Ik : ∀ k ∈ Finset.Icc l t, x ∈ originCylinder k := fun k hk ↦
      originCylinder_antitone (Finset.mem_Icc.1 hk).2 hx_It
    have hterm_le : ∀ k ∈ Finset.Icc l t,
        |(∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) *
          ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            (((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * dirichletKernel (2 ^ k) x))| ≤
          (3 : ℝ) / 2 * (2 : ℝ) ^ (2 * k) + (2 : ℝ) ^ k / 2 := fun k hk ↦ by
      rw [abs_mul, abs_prod_walsh, one_mul]
      have hfk : (2 : ℝ) ^ k * fejerKernel (2 ^ k) x = (2 : ℝ) ^ k * ((2 : ℝ) ^ k + 1) / 2 := by
        rw [fejerKernel_two_pow_of_mem_originCylinder (hx_Ik k hk)]
        ring
      have hdk : dirichletKernel (2 ^ k) x = (2 : ℝ) ^ k :=
        dirichletKernel_two_pow_of_mem (hx_Ik k hk)
      have hn_after_le : ((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        have hlk : l ≤ k := (Finset.mem_Icc.1 hk).1
        have h2lk : (2 ^ l : ℕ) ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hlk
        have hnat : ((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) = (2 : ℝ) ^ k - (2 : ℝ) ^ l + n_low := by
          rw [Nat.cast_add, Nat.cast_sub h2lk]
          push_cast; rfl
        rw [hnat]
        linarith
      rw [hfk, hdk, abs_of_nonneg (by positivity)]
      have hmul_le : ((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hn_after_le (by positivity)
      rw [show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [two_mul, pow_add]]
      linarith
    have hsum_le : |∑ k ∈ Finset.Icc l t, _| ≤
        ∑ k ∈ Finset.Icc l t, ((3 : ℝ) / 2 * (2 : ℝ) ^ (2 * k) + (2 : ℝ) ^ k / 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
    have hsum4 : ∑ k ∈ Finset.Icc l t, (2 : ℝ) ^ (2 * k) ≤ (4 : ℝ) / 3 * (2 : ℝ) ^ (2 * t) := by
      have hexact := sum_Icc_four_pow_three_mul l t hlt
      have hstep : (2 : ℝ) ^ (2 * (t + 1)) = 4 * (2 : ℝ) ^ (2 * t) := by
        rw [show 2 * (t + 1) = 2 * t + 2 by ring, pow_add]
        ring
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * l) by positivity]
    have hsum2 : ∑ k ∈ Finset.Icc l t, (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ t := by
      rw [sum_Icc_two_pow l t hlt, pow_succ']
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ l by positivity]
    have hft : (2 : ℝ) ^ t * fejerKernel (2 ^ t) x = ((2 : ℝ) ^ (2 * t) + (2 : ℝ) ^ t) / 2 := by
      rw [fejerKernel_two_pow_of_mem_originCylinder hx_It, two_mul, pow_add]
      ring
    have h32 : ∑ k ∈ Finset.Icc l t, ((3 : ℝ) / 2 * (2 : ℝ) ^ (2 * k) + (2 : ℝ) ^ k / 2) ≤
        2 * (2 : ℝ) ^ (2 * t) + (2 : ℝ) ^ t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      linarith
    calc
      |∑ k ∈ Finset.Icc l t, _| ≤ _ := hsum_le
      _ ≤ 2 * (2 : ℝ) ^ (2 * t) + (2 : ℝ) ^ t := h32
      _ ≤ 4 * ((2 : ℝ) ^ l * fejerKernel (2 ^ l) x + (2 : ℝ) ^ t * fejerKernel (2 ^ t) x +
            (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x) := by
        have h1 : 0 ≤ (2 : ℝ) ^ l * fejerKernel (2 ^ l) x :=
          mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg l x)
        have h3 : 0 ≤ (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x :=
          mul_nonneg (by positivity)
            (Finset.sum_nonneg fun k _ ↦ dirichletKernel_two_pow_nonneg k x)
        have h4 : 4 * ((2 : ℝ) ^ t * fejerKernel (2 ^ t) x) =
            2 * (2 : ℝ) ^ (2 * t) + 2 * (2 : ℝ) ^ t := by
          rw [hft]; ring
        have h2t_nn : (0 : ℝ) ≤ (2 : ℝ) ^ t := by positivity
        linarith
  · push Not at h_zero_mid
    let P_bit : ℕ → Prop := fun m ↦ l ≤ m ∧ m ≤ t ∧ x m ≠ 0
    have hex_bit : ∃ m, P_bit m := by
      obtain ⟨m, hm, hxm⟩ := h_zero_mid
      exact ⟨m, (Finset.mem_Icc.1 hm).1, (Finset.mem_Icc.1 hm).2, hxm⟩
    classical
    let m := Nat.find hex_bit
    have hm_spec := Nat.find_spec hex_bit
    have hlm : l ≤ m := hm_spec.1
    have hmt : m ≤ t := hm_spec.2.1
    have hxm : x m ≠ 0 := hm_spec.2.2
    have hm_min : ∀ j < m, x j = 0 := fun j hjm ↦ by
      by_cases hjl : j < l
      · exact hx_Il j hjl
      · by_contra hj0
        exact Nat.find_min hex_bit hjm ⟨by omega, hjm.le.trans hmt, hj0⟩
    have hxm1 : x m = 1 := (zmod2_eq_zero_or_one (x m)).resolve_left hxm
    have hx_Ik : ∀ k ∈ Finset.Icc l m, x ∈ originCylinder k := fun k hk ↦
      fun j hj ↦ hm_min j (hj.trans_le (Finset.mem_Icc.1 hk).2)
    let f_term : ℕ → ℝ := fun k ↦
      (2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
        (((2 ^ k - 2 ^ l + n_low : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)
    have hf_term_eq : ∀ k ∈ Finset.Icc l m,
        f_term k = (3 : ℝ) / 2 * (2 : ℝ) ^ (2 * k) +
          ((1 : ℝ) / 2 - (2 : ℝ) ^ l + (n_low : ℝ)) * (2 : ℝ) ^ k := fun k hk ↦ by
      simp only [f_term]
      have hlk : l ≤ k := (Finset.mem_Icc.1 hk).1
      have h2lk : 2 ^ l ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hlk
      rw [fejerKernel_two_pow_of_mem_originCylinder (hx_Ik k hk),
        dirichletKernel_two_pow_of_mem (hx_Ik k hk), Nat.cast_add, Nat.cast_sub h2lk]
      push_cast
      rw [two_mul, pow_add]
      ring
    have hle_m_exact :
        f_term m - ∑ k ∈ Finset.Ico l m, f_term k =
          (2 : ℝ) ^ (2 * m) +
            (2 : ℝ) ^ l * ((n_low : ℝ) + (1 - (2 : ℝ) ^ l) / 2) := by
      have hsum_congr : ∑ k ∈ Finset.Ico l m, f_term k =
          ∑ k ∈ Finset.Ico l m,
            ((3 : ℝ) / 2 * (2 : ℝ) ^ (2 * k) +
              ((1 : ℝ) / 2 - (2 : ℝ) ^ l + (n_low : ℝ)) * (2 : ℝ) ^ k) := by
        refine Finset.sum_congr rfl fun k hk ↦ hf_term_eq k ?_
        rw [Finset.mem_Ico] at hk
        exact Finset.mem_Icc.2 ⟨hk.1, hk.2.le⟩
      rw [hf_term_eq m (Finset.mem_Icc.2 ⟨hlm, le_rfl⟩), hsum_congr]
      by_cases hlm_eq : l = m
      · have hemp : Finset.Ico l m = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, sub_zero, ← hlm_eq, two_mul, pow_add]
        ring
      · have hm_pos : 1 ≤ m := by omega
        have hlm1 : l ≤ m - 1 := by omega
        have hico_eq : Finset.Ico l m = Finset.Icc l (m - 1) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hico_eq]
        have hsum4 : 3 * ∑ k ∈ Finset.Icc l (m - 1), (2 : ℝ) ^ (2 * k) =
            (2 : ℝ) ^ (2 * m) - (2 : ℝ) ^ (2 * l) := by
          simpa [Nat.sub_add_cancel hm_pos] using sum_Icc_four_pow_three_mul l (m - 1) hlm1
        have hsum2 : ∑ k ∈ Finset.Icc l (m - 1), (2 : ℝ) ^ k =
            (2 : ℝ) ^ m - (2 : ℝ) ^ l := by
          simpa [Nat.sub_add_cancel hm_pos] using sum_Icc_two_pow l (m - 1) hlm1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h32_eq : (3 : ℝ) / 2 * ∑ k ∈ Finset.Icc l (m - 1), (2 : ℝ) ^ (2 * k) =
            ((2 : ℝ) ^ (2 * m) - (2 : ℝ) ^ (2 * l)) / 2 := by
          linarith
        rw [h32_eq, hsum2, two_mul, pow_add]
        ring
    have hdeficit_bound :
        |(2 : ℝ) ^ l * ((n_low : ℝ) + (1 - (2 : ℝ) ^ l) / 2)| ≤
          (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x := by
      have hD_ge : (2 : ℝ) ^ l ≤ ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x := by
        have hl_mem : l ∈ Finset.Icc l t := Finset.mem_Icc.2 ⟨le_rfl, hlt⟩
        rw [← Finset.add_sum_erase _ _ hl_mem,
          dirichletKernel_two_pow_of_mem (hx_Ik l (Finset.mem_Icc.2 ⟨le_rfl, hlm⟩))]
        have htail_nn : 0 ≤ ∑ k ∈ (Finset.Icc l t).erase l, dirichletKernel (2 ^ k) x :=
          Finset.sum_nonneg fun k _ ↦ dirichletKernel_two_pow_nonneg k x
        linarith
      have hinner : |(n_low : ℝ) + (1 - (2 : ℝ) ^ l) / 2| ≤ (2 : ℝ) ^ l := by
        rw [abs_le]
        constructor
        · linarith [show (0 : ℝ) ≤ (n_low : ℝ) by positivity,
            show (1 : ℝ) ≤ (2 : ℝ) ^ l by exact_mod_cast Nat.one_le_two_pow]
        · linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ l by exact_mod_cast Nat.one_le_two_pow]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc
        (2 : ℝ) ^ l * |(n_low : ℝ) + (1 - (2 : ℝ) ^ l) / 2|
            ≤ (2 : ℝ) ^ l * (2 : ℝ) ^ l := mul_le_mul_of_nonneg_left hinner (by positivity)
        _ ≤ (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x :=
          mul_le_mul_of_nonneg_left hD_ge (by positivity)
    let P_top := ∏ j ∈ Finset.Icc (m + 1) t, walsh (2 ^ j) x
    have hP_top_abs : |P_top| = 1 := abs_prod_walsh _ x
    have hsign_le_m : ∀ k ∈ Finset.Icc l m,
        ∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x =
          (if k = m then 1 else -1) * P_top := fun k hk ↦ by
      have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
      have hsplit_j : Finset.Icc (k + 1) t = Finset.Icc (k + 1) m ∪ Finset.Icc (m + 1) t := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj_j : Disjoint (Finset.Icc (k + 1) m) (Finset.Icc (m + 1) t) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_Icc] at hj1 hj2; omega
      rw [hsplit_j, Finset.prod_union hdisj_j]
      congr 1
      by_cases heq : k = m
      · subst heq; simp
      · rw [ite_eq_right heq]
        have hmem_m : m ∈ Finset.Icc (k + 1) m := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
        rw [← Finset.mul_prod_erase _ _ hmem_m]
        have hrest1 : ∏ j ∈ (Finset.Icc (k + 1) m).erase m, walsh (2 ^ j) x = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hj_mem := Finset.mem_erase.1 hj
          have hjm : j < m := lt_of_le_of_ne (Finset.mem_Icc.1 hj_mem.2).2 hj_mem.1
          rw [walsh_two_pow, rademacher_apply_zero (hm_min j hjm)]
        rw [hrest1, mul_one, walsh_two_pow, rademacher_apply_one hxm1]
    have hsum_le_m_eq :
        ∑ k ∈ Finset.Icc l m, (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) * f_term k =
          P_top * (f_term m - ∑ k ∈ Finset.Ico l m, f_term k) := by
      have hcongr : ∑ k ∈ Finset.Icc l m, (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) * f_term k =
          P_top * ∑ k ∈ Finset.Icc l m, (if k = m then 1 else -1) * f_term k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hsign_le_m k hk]
        ring
      rw [hcongr]
      congr 1
      have hmem_m : m ∈ Finset.Icc l m := Finset.mem_Icc.2 ⟨hlm, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hmem_m, ite_eq_left rfl, one_mul]
      have herase : (Finset.Icc l m).erase m = Finset.Ico l m := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [herase, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := (Finset.mem_Ico.1 hk).2
      rw [ite_eq_right hkm.ne, neg_one_mul]
    have hsplit_sum : Finset.Icc l t = Finset.Icc l m ∪ Finset.Icc (m + 1) t := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_sum : Disjoint (Finset.Icc l m) (Finset.Icc (m + 1) t) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    change |∑ k ∈ Finset.Icc l t, (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) * f_term k| ≤ _
    conv_lhs => rw [hsplit_sum, Finset.sum_union hdisj_sum, hsum_le_m_eq, hle_m_exact]
    by_cases hmt_eq : m = t
    · have hemp : Finset.Icc (m + 1) t = ∅ := Finset.Icc_eq_empty (by omega)
      conv_lhs => rw [hemp, Finset.sum_empty, add_zero, abs_mul, hP_top_abs, one_mul]
      have hx_t : x ∈ originCylinder t := hmt_eq ▸ hx_Ik m (Finset.mem_Icc.2 ⟨hlm, le_rfl⟩)
      have h2m_le_rhs : (2 : ℝ) ^ (2 * t) ≤ 2 * ((2 : ℝ) ^ t * fejerKernel (2 ^ t) x) := by
        rw [fejerKernel_two_pow_of_mem_originCylinder hx_t, two_mul, pow_add]
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity]
      calc
        |(2 : ℝ) ^ (2 * m) + (2 : ℝ) ^ l * ((n_low : ℝ) + (1 - (2 : ℝ) ^ l) / 2)|
            ≤ |(2 : ℝ) ^ (2 * t)| + |(2 : ℝ) ^ l * ((n_low : ℝ) + (1 - (2 : ℝ) ^ l) / 2)| := by
          rw [hmt_eq]
          exact abs_add_le _ _
        _ ≤ 2 * ((2 : ℝ) ^ t * fejerKernel (2 ^ t) x) +
              (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x := by
          rw [abs_of_nonneg (by positivity)]
          exact add_le_add h2m_le_rhs hdeficit_bound
        _ ≤ 4 * ((2 : ℝ) ^ l * fejerKernel (2 ^ l) x + (2 : ℝ) ^ t * fejerKernel (2 ^ t) x +
              (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x) := by
          have h1 : 0 ≤ (2 : ℝ) ^ l * fejerKernel (2 ^ l) x :=
            mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg l x)
          have h2 : 0 ≤ (2 : ℝ) ^ t * fejerKernel (2 ^ t) x :=
            mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg t x)
          have h3 : 0 ≤ (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x :=
            mul_nonneg (by positivity)
              (Finset.sum_nonneg fun k _ ↦ dirichletKernel_two_pow_nonneg k x)
          linarith
    · have hmt_lt : m < t := lt_of_le_of_ne hmt hmt_eq
      by_cases hq_ex : ∃ q ∈ Finset.Icc (m + 1) t, x q ≠ 0
      · let q := Nat.find hq_ex
        have hq_spec := Nat.find_spec hq_ex
        have hq_mem : q ∈ Finset.Icc (m + 1) t := hq_spec.1
        have hmq : m + 1 ≤ q := (Finset.mem_Icc.1 hq_mem).1
        have hqt : q ≤ t := (Finset.mem_Icc.1 hq_mem).2
        have hxq : x q ≠ 0 := hq_spec.2
        have hxq1 : x q = 1 := (zmod2_eq_zero_or_one (x q)).resolve_left hxq
        have hq_min : ∀ j, m < j → j < q → x j = 0 := fun j hmj hjq ↦ by
          by_contra hj0
          exact Nat.find_min hq_ex hjq ⟨Finset.mem_Icc.2 ⟨by omega, hjq.le.trans hqt⟩, hj0⟩
        have hgt_q : ∀ k ∈ Finset.Icc (q + 1) t, f_term k = 0 := fun k hk ↦ by
          have hqk : q + 1 ≤ k := (Finset.mem_Icc.1 hk).1
          have hnot0 : x ∉ originCylinder k := fun hx0 ↦ hxm (hx0 m (by omega))
          have hnot1 : ∀ s < k, x ∉ cylinder k (basisVec s) := fun s _ hxs ↦ by
            by_cases hsm : m = s
            · subst hsm
              have := hxs q (by omega)
              rw [basisVec_ne (by omega)] at this
              exact hxq this
            · have := hxs m (by omega)
              rw [basisVec_ne hsm] at this
              exact hxm this
          simp only [f_term]
          rw [fejerKernel_two_pow_of_notMem hnot0 hnot1, dirichletKernel_two_pow_of_notMem hnot0,
            mul_zero, mul_zero, add_zero]
        have hmid_q : ∀ k ∈ Finset.Icc (m + 1) q,
            f_term k = (2 : ℝ) ^ (k + m - 1) := fun k hk ↦ by
          have hmk : m + 1 ≤ k := (Finset.mem_Icc.1 hk).1
          have hkq : k ≤ q := (Finset.mem_Icc.1 hk).2
          have hnot0 : x ∉ originCylinder k := fun hx0 ↦ hxm (hx0 m (by omega))
          have hmem_m : x ∈ cylinder k (basisVec m) := fun j hj ↦ by
            by_cases hjm : j = m
            · subst hjm; simp [hxm1]
            · rw [basisVec_ne hjm]
              by_cases hjm_lt : j < m
              · exact hm_min j hjm_lt
              · exact hq_min j (by omega) (hj.trans_le hkq)
          simp only [f_term]
          rw [fejerKernel_two_pow_of_mem_cylinder_basisVec (by omega) hmem_m,
            dirichletKernel_two_pow_of_notMem hnot0, mul_zero, add_zero]
          rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            show (k : ℤ) + ((m : ℤ) - 1) = ((k + m - 1 : ℕ) : ℤ) by omega, zpow_natCast]
        let P_q := ∏ j ∈ Finset.Icc (q + 1) t, walsh (2 ^ j) x
        have hP_q_abs : |P_q| = 1 := abs_prod_walsh _ x
        have hP_top_eq : P_top = -P_q := by
          have hsplit_q : Finset.Icc (m + 1) t = Finset.Icc (m + 1) q ∪ Finset.Icc (q + 1) t := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj_q : Disjoint (Finset.Icc (m + 1) q) (Finset.Icc (q + 1) t) := by
            rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_Icc] at hj1 hj2; omega
          dsimp only [P_top]
          rw [hsplit_q, Finset.prod_union hdisj_q]
          have hmem_q : q ∈ Finset.Icc (m + 1) q := Finset.mem_Icc.2 ⟨hmq, le_rfl⟩
          rw [← Finset.mul_prod_erase _ _ hmem_q]
          have hrest1 : ∏ j ∈ (Finset.Icc (m + 1) q).erase q, walsh (2 ^ j) x = 1 := by
            refine Finset.prod_eq_one fun j hj ↦ ?_
            have hj_mem := Finset.mem_erase.1 hj
            have hjq : j < q := lt_of_le_of_ne (Finset.mem_Icc.1 hj_mem.2).2 hj_mem.1
            have hmj : m < j := (Finset.mem_Icc.1 hj_mem.2).1
            rw [walsh_two_pow, rademacher_apply_zero (hq_min j hmj hjq)]
          rw [hrest1, mul_one, walsh_two_pow, rademacher_apply_one hxq1]
          ring
        have hsign_mid : ∀ k ∈ Finset.Icc (m + 1) q,
            ∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x =
              (if k = q then 1 else -1) * P_q := fun k hk ↦ by
          have hkq : k ≤ q := (Finset.mem_Icc.1 hk).2
          have hsplit_j : Finset.Icc (k + 1) t = Finset.Icc (k + 1) q ∪ Finset.Icc (q + 1) t := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj_j : Disjoint (Finset.Icc (k + 1) q) (Finset.Icc (q + 1) t) := by
            rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_Icc] at hj1 hj2; omega
          rw [hsplit_j, Finset.prod_union hdisj_j]
          congr 1
          by_cases heq : k = q
          · subst heq; simp
          · rw [ite_eq_right heq]
            have hmem_q : q ∈ Finset.Icc (k + 1) q := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
            rw [← Finset.mul_prod_erase _ _ hmem_q]
            have hrest1 : ∏ j ∈ (Finset.Icc (k + 1) q).erase q, walsh (2 ^ j) x = 1 := by
              refine Finset.prod_eq_one fun j hj ↦ ?_
              have hj_mem := Finset.mem_erase.1 hj
              have hjq : j < q := lt_of_le_of_ne (Finset.mem_Icc.1 hj_mem.2).2 hj_mem.1
              have hmj : m < j := lt_of_lt_of_le (Finset.mem_Icc.1 hk).1
                (Nat.le_of_lt_succ (by have := (Finset.mem_Icc.1 hj_mem.2).1; omega))
              rw [walsh_two_pow, rademacher_apply_zero (hq_min j hmj hjq)]
            rw [hrest1, mul_one, walsh_two_pow, rademacher_apply_one hxq1]
        have hsplit_mt : Finset.Icc (m + 1) t = Finset.Icc (m + 1) q ∪ Finset.Icc (q + 1) t := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj_mt : Disjoint (Finset.Icc (m + 1) q) (Finset.Icc (q + 1) t) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_Icc] at hk1 hk2; omega
        conv_lhs => rw [hsplit_mt, Finset.sum_union hdisj_mt]
        have hzero_tail_q : ∑ k ∈ Finset.Icc (q + 1) t,
            (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) * f_term k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [hgt_q k hk, mul_zero]
        have hsum_mid_eq :
            ∑ k ∈ Finset.Icc (m + 1) q,
              (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) * f_term k =
              P_q * (2 : ℝ) ^ (2 * m) := by
          have hcongr : ∑ k ∈ Finset.Icc (m + 1) q,
              (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) * f_term k =
              P_q * ∑ k ∈ Finset.Icc (m + 1) q,
                (if k = q then 1 else -1) * (2 : ℝ) ^ (k + m - 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [hsign_mid k hk, hmid_q k hk]
            ring
          rw [hcongr]
          congr 1
          have hmem_q : q ∈ Finset.Icc (m + 1) q := Finset.mem_Icc.2 ⟨hmq, le_rfl⟩
          rw [← Finset.add_sum_erase _ _ hmem_q, ite_eq_left rfl, one_mul]
          have herase : (Finset.Icc (m + 1) q).erase q = Finset.Icc (m + 1) (q - 1) := by
            ext k; simp only [Finset.mem_erase, Finset.mem_Icc]
            constructor
            · rintro ⟨hkne, h1, h2⟩; exact ⟨h1, Nat.le_pred_of_lt (lt_of_le_of_ne h2 hkne)⟩
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2.trans (Nat.sub_le q 1)⟩
          rw [herase]
          have hneg : ∑ k ∈ Finset.Icc (m + 1) (q - 1),
              (if k = q then (1 : ℝ) else -1) * (2 : ℝ) ^ (k + m - 1) =
              - ∑ k ∈ Finset.Icc (m + 1) (q - 1), (2 : ℝ) ^ (k + m - 1) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkq : k < q := by
              have h2 := (Finset.mem_Icc.1 hk).2
              have h1 := (Finset.mem_Icc.1 hk).1
              omega
            rw [ite_eq_right hkq.ne, neg_one_mul]
          rw [hneg]
          clear hneg
          by_cases hmq_eq : q = m + 1
          · rw [hmq_eq]
            have hemp : Finset.Icc (m + 1) (m + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hemp, Finset.sum_empty, neg_zero, add_zero, show m + 1 + m - 1 = 2 * m by omega]
          · have hmq1 : m + 1 ≤ q - 1 := by omega
            have hgeom_m : ∀ b : ℕ, m + 1 ≤ b →
                ∑ k ∈ Finset.Icc (m + 1) b, (2 : ℝ) ^ (k + m - 1) =
                  (2 : ℝ) ^ (b + m) - (2 : ℝ) ^ (2 * m) := by
              intro b hb
              induction b, hb using Nat.le_induction with
              | base =>
                simp only [Finset.Icc_self, Finset.sum_singleton]
                rw [show m + 1 + m - 1 = 2 * m by omega,
                  show m + 1 + m = 2 * m + 1 by omega, pow_succ']
                ring
              | succ b hb ihb =>
                have hspl : Finset.Icc (m + 1) (b + 1) = insert (b + 1) (Finset.Icc (m + 1) b) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : b + 1 ∉ Finset.Icc (m + 1) b := by simp
                rw [hspl, Finset.sum_insert hnot, ihb,
                  show b + 1 + m - 1 = b + m by omega,
                  show b + 1 + m = b + m + 1 by omega, pow_succ']
                ring
            rw [hgeom_m (q - 1) hmq1, show q - 1 + m = q + m - 1 by omega]
            ring
        conv_lhs => rw [hzero_tail_q, add_zero, hsum_mid_eq, hP_top_eq]
        have hcancel :
            -P_q * ((2 : ℝ) ^ (2 * m) + (2 : ℝ) ^ l * ((n_low : ℝ) + (1 - (2 : ℝ) ^ l) / 2)) +
              P_q * (2 : ℝ) ^ (2 * m) =
              -(P_q * ((2 : ℝ) ^ l * ((n_low : ℝ) + (1 - (2 : ℝ) ^ l) / 2))) := by ring
        conv_lhs => rw [hcancel, abs_neg, abs_mul, hP_q_abs, one_mul]
        have h1 : 0 ≤ (2 : ℝ) ^ l * fejerKernel (2 ^ l) x :=
          mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg l x)
        have h2 : 0 ≤ (2 : ℝ) ^ t * fejerKernel (2 ^ t) x :=
          mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg t x)
        have h3 : 0 ≤ (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x :=
          mul_nonneg (by positivity)
            (Finset.sum_nonneg fun k _ ↦ dirichletKernel_two_pow_nonneg k x)
        linarith [hdeficit_bound]
      · have hall_q : ∀ q ∈ Finset.Icc (m + 1) t, x q = 0 := fun q hq ↦ by
          by_contra hq0
          exact hq_ex ⟨q, hq, hq0⟩
        have hP_top_one : P_top = 1 := Finset.prod_eq_one fun j hj ↦ by
          rw [walsh_two_pow, rademacher_apply_zero (hall_q j hj)]
        have hmid_one : ∀ k ∈ Finset.Icc (m + 1) t,
            (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) * f_term k =
              (2 : ℝ) ^ (k + m - 1) := fun k hk ↦ by
          have hmk : m + 1 ≤ k := (Finset.mem_Icc.1 hk).1
          have hkt : k ≤ t := (Finset.mem_Icc.1 hk).2
          have hsign1 : ∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x = 1 :=
            Finset.prod_eq_one fun j hj ↦ by
              have hj_mem := Finset.mem_Icc.1 hj
              rw [walsh_two_pow,
                rademacher_apply_zero (hall_q j (Finset.mem_Icc.2 ⟨by omega, hj_mem.2⟩))]
          have hnot0 : x ∉ originCylinder k := fun hx0 ↦ hxm (hx0 m (by omega))
          have hmem_m : x ∈ cylinder k (basisVec m) := fun j hj ↦ by
            by_cases hjm : j = m
            · subst hjm; simp [hxm1]
            · rw [basisVec_ne hjm]
              by_cases hjm_lt : j < m
              · exact hm_min j hjm_lt
              · exact hall_q j (Finset.mem_Icc.2 ⟨by omega, hj.le.trans hkt⟩)
          rw [hsign1, one_mul]
          simp only [f_term]
          rw [fejerKernel_two_pow_of_mem_cylinder_basisVec (by omega) hmem_m,
            dirichletKernel_two_pow_of_notMem hnot0, mul_zero, add_zero]
          rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            show (k : ℤ) + ((m : ℤ) - 1) = ((k + m - 1 : ℕ) : ℤ) by omega, zpow_natCast]
        have hsum_mid : ∑ k ∈ Finset.Icc (m + 1) t,
            (∏ j ∈ Finset.Icc (k + 1) t, walsh (2 ^ j) x) * f_term k =
            (2 : ℝ) ^ (t + m) - (2 : ℝ) ^ (2 * m) := by
          rw [Finset.sum_congr rfl hmid_one]
          have hgeom_m : ∀ b : ℕ, m + 1 ≤ b →
              ∑ k ∈ Finset.Icc (m + 1) b, (2 : ℝ) ^ (k + m - 1) =
                (2 : ℝ) ^ (b + m) - (2 : ℝ) ^ (2 * m) := by
            intro b hb
            induction b, hb using Nat.le_induction with
            | base =>
              simp only [Finset.Icc_self, Finset.sum_singleton]
              rw [show m + 1 + m - 1 = 2 * m by omega,
                show m + 1 + m = 2 * m + 1 by omega, pow_succ']
              ring
            | succ b hb ihb =>
              have hspl : Finset.Icc (m + 1) (b + 1) = insert (b + 1) (Finset.Icc (m + 1) b) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : b + 1 ∉ Finset.Icc (m + 1) b := by simp
              rw [hspl, Finset.sum_insert hnot, ihb,
                show b + 1 + m - 1 = b + m by omega,
                show b + 1 + m = b + m + 1 by omega, pow_succ']
              ring
          exact hgeom_m t (by omega)
        have hmem_t : x ∈ cylinder t (basisVec m) := fun j hj ↦ by
          by_cases hjm : j = m
          · subst hjm; simp [hxm1]
          · rw [basisVec_ne hjm]
            by_cases hjm_lt : j < m
            · exact hm_min j hjm_lt
            · exact hall_q j (Finset.mem_Icc.2 ⟨by omega, hj.le⟩)
        have hft : (2 : ℝ) ^ t * fejerKernel (2 ^ t) x = (2 : ℝ) ^ (t + m - 1) := by
          rw [fejerKernel_two_pow_of_mem_cylinder_basisVec hmt_lt hmem_t]
          rw [← zpow_natCast (2 : ℝ) t, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            show (t : ℤ) + ((m : ℤ) - 1) = ((t + m - 1 : ℕ) : ℤ) by omega, zpow_natCast]
        have h2tm : (2 : ℝ) ^ (t + m) = 2 * ((2 : ℝ) ^ t * fejerKernel (2 ^ t) x) := by
          rw [hft]
          conv_lhs => rw [show t + m = (t + m - 1) + 1 by omega, pow_succ]
          ring
        conv_lhs => rw [hP_top_one, one_mul, hsum_mid]
        have hcancel :
            ((2 : ℝ) ^ (2 * m) + (2 : ℝ) ^ l * ((n_low : ℝ) + (1 - (2 : ℝ) ^ l) / 2)) +
              ((2 : ℝ) ^ (t + m) - (2 : ℝ) ^ (2 * m)) =
              (2 : ℝ) ^ (t + m) + (2 : ℝ) ^ l * ((n_low : ℝ) + (1 - (2 : ℝ) ^ l) / 2) := by ring
        conv_lhs => rw [hcancel]
        calc
          |(2 : ℝ) ^ (t + m) + (2 : ℝ) ^ l * ((n_low : ℝ) + (1 - (2 : ℝ) ^ l) / 2)|
              ≤ |(2 : ℝ) ^ (t + m)| + |(2 : ℝ) ^ l * ((n_low : ℝ) + (1 - (2 : ℝ) ^ l) / 2)| :=
            abs_add_le _ _
          _ ≤ 2 * ((2 : ℝ) ^ t * fejerKernel (2 ^ t) x) +
                (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x := by
            rw [abs_of_nonneg (by positivity), h2tm]
            exact add_le_add le_rfl hdeficit_bound
          _ ≤ 4 * ((2 : ℝ) ^ l * fejerKernel (2 ^ l) x + (2 : ℝ) ^ t * fejerKernel (2 ^ t) x +
                (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x) := by
            have h1 : 0 ≤ (2 : ℝ) ^ l * fejerKernel (2 ^ l) x :=
              mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg l x)
            have h2 : 0 ≤ (2 : ℝ) ^ t * fejerKernel (2 ^ t) x :=
              mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg t x)
            have h3 : 0 ≤ (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x :=
              mul_nonneg (by positivity)
                (Finset.sum_nonneg fun k _ ↦ dirichletKernel_two_pow_nonneg k x)
            linarith

private lemma mod_two_pow_succ (n j : ℕ) :
    n % 2 ^ (j + 1) = (if n.testBit j then 2 ^ j else 0) + n % 2 ^ j := by
  have hdiv_lt : (n % 2 ^ (j + 1)) / 2 ^ j < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_succ']
    exact Nat.mod_lt n (by positivity)
  have hbit : n.testBit j = decide ((n % 2 ^ (j + 1)) / 2 ^ j = 1) := by
    have h1 : n.testBit j = (n % 2 ^ (j + 1)).testBit j := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.lt_succ_self j), Bool.true_and]
    rw [h1, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hdiv_lt]
  have hrem : (n % 2 ^ (j + 1)) % 2 ^ j = n % 2 ^ j :=
    Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (Nat.le_succ j))
  have hdecomp := Nat.div_add_mod (n % 2 ^ (j + 1)) (2 ^ j)
  rw [hrem] at hdecomp
  have hcases : (n % 2 ^ (j + 1)) / 2 ^ j = 0 ∨ (n % 2 ^ (j + 1)) / 2 ^ j = 1 := by
    rcases Nat.eq_zero_or_pos ((n % 2 ^ (j + 1)) / 2 ^ j) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (by omega)
  rcases hcases with hq0 | hq1
  · rw [hbit, hq0]
    simp only [zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [hq0, mul_zero, zero_add] at hdecomp
    exact hdecomp.symm
  · rw [hbit, hq1]
    simp only [decide_true, ↓reduceIte]
    rw [hq1, mul_one] at hdecomp
    exact hdecomp.symm

private lemma mod_two_pow_eq_of_block {n lo hi k : ℕ}
    (hall : ∀ j ∈ Finset.Icc lo hi, n.testBit j = true) (hlk : lo ≤ k) (hkt : k ≤ hi) :
    n % 2 ^ k = 2 ^ k - 2 ^ lo + n % 2 ^ lo := by
  induction k, hlk using Nat.le_induction with
  | base => simp
  | succ j hj ihj =>
    have hjt : j ≤ hi := by omega
    have hj_bit : n.testBit j = true := hall j (Finset.mem_Icc.2 ⟨hj, hjt⟩)
    rw [mod_two_pow_succ n j, hj_bit, ite_eq_left rfl, ihj hjt, Nat.pow_succ]
    have h2lj : 2 ^ lo ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj
    omega

/-- Statement of `lemma5` with explicit constant `c = 4`:
$$|n K_n(x)| \le 4 \sum_{b \in \mathrm{bitBlocks}(n)}
  \Bigl(2^{b.\mathrm{lo}} K_{2^{b.\mathrm{lo}}}(x) + 2^{b.\mathrm{hi}} K_{2^{b.\mathrm{hi}}}(x)
    + 2^{b.\mathrm{lo}} \sum_{k=b.\mathrm{lo}}^{b.\mathrm{hi}} D_{2^k}(x)\Bigr).$$ -/
theorem abs_mul_fejerKernel_le_four_mul (n : ℕ) (x : DyadicGroup) :
    |(n : ℝ) * fejerKernel n x| ≤
      4 * ∑ b ∈ (bitBlocks n).toFinset,
        ((2 : ℝ) ^ b.lo * fejerKernel (2 ^ b.lo) x +
          (2 : ℝ) ^ b.hi * fejerKernel (2 ^ b.hi) x +
          (2 : ℝ) ^ b.lo * ∑ k ∈ Finset.Icc b.lo b.hi, dirichletKernel (2 ^ k) x) := by
  rw [mul_fejerKernel_eq_gat n x]
  let S_bit : Finset ℕ := (Finset.range (leadingBit n + 1)).filter (fun k ↦ n.testBit k)
  let term : ℕ → ℝ := fun k ↦
    gatSignAbove n k x *
      ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x + ((n % 2 ^ k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)
  have hgat_eq :
      ∑ k ∈ Finset.range (leadingBit n + 1), (if n.testBit k then term k else 0) =
        ∑ k ∈ S_bit, term k := by
    rw [← Finset.sum_filter]
  change |∑ k ∈ Finset.range (leadingBit n + 1), if n.testBit k then term k else 0| ≤ _
  rw [hgat_eq]
  have hfiber : S_bit = (bitBlocks n).toFinset.biUnion (fun b ↦ Finset.Icc b.lo b.hi) := by
    ext k
    simp only [S_bit, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨_, hk⟩
      obtain ⟨b, ⟨hb_mem, hk_mem⟩, _⟩ := bitBlock_partition n hk
      exact ⟨b, hb_mem, hk_mem⟩
    · rintro ⟨b, hb_mem, hk_mem⟩
      have hb_is := mem_bitBlocks_iff.1 hb_mem
      have hk_bit : n.testBit k = true := hb_is.1 k hk_mem
      have hk_range : k < leadingBit n + 1 := by
        by_contra hge
        rw [testBit_eq_false_of_leadingBit_lt (by omega)] at hk_bit
        exact Bool.false_ne_true hk_bit
      exact ⟨hk_range, hk_bit⟩
  have hdisj : Set.PairwiseDisjoint (↑(bitBlocks n).toFinset : Set BitBlock)
      (fun (b : BitBlock) ↦ Finset.Icc b.lo b.hi) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Function.onFun_apply, Finset.disjoint_left]
    intro k hk1 hk2
    have hb₁' : b₁ ∈ bitBlocks n := List.mem_toFinset.1 (Finset.mem_coe.1 hb₁)
    have hb₂' : b₂ ∈ bitBlocks n := List.mem_toFinset.1 (Finset.mem_coe.1 hb₂)
    have hk_bit := (mem_bitBlocks_iff.1 hb₁').1 k hk1
    obtain ⟨b, _, hb_uniq⟩ := bitBlock_partition n hk_bit
    exact hne ((hb_uniq b₁ ⟨hb₁', hk1⟩).trans (hb_uniq b₂ ⟨hb₂', hk2⟩).symm)
  rw [hfiber, Finset.sum_biUnion hdisj]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  have hb_mem : b ∈ bitBlocks n := List.mem_toFinset.1 hb
  have hb_is := mem_bitBlocks_iff.1 hb_mem
  have hn_low : if b.lo = 0 then n % 2 ^ b.lo = 0 else n % 2 ^ b.lo < 2 ^ (b.lo - 1) := by
    by_cases hl0 : b.lo = 0
    · rw [hl0]; simp [Nat.mod_one]
    · rw [ite_eq_right hl0]
      have hl_pos : 0 < b.lo := Nat.pos_of_ne_zero hl0
      have hprev := hb_is.2.1 hl_pos
      have hprev_mod : (n % 2 ^ b.lo).testBit (b.lo - 1) = false := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
        exact hprev
      by_contra hge
      have hge' : 2 ^ (b.lo - 1) ≤ n % 2 ^ b.lo := by omega
      have hlt' : n % 2 ^ b.lo < 2 ^ ((b.lo - 1) + 1) := by
        rw [Nat.sub_add_cancel hl_pos]
        exact Nat.mod_lt n (by positivity)
      have hlead : leadingBit (n % 2 ^ b.lo) = b.lo - 1 :=
        (leadingBit_eq_iff (lt_of_lt_of_le (by positivity) hge')).2 ⟨hge', hlt'⟩
      have htrue := testBit_leadingBit (lt_of_lt_of_le (by positivity) hge')
      rw [hlead, hprev_mod] at htrue
      exact Bool.false_ne_true htrue
  let P_out := ∏ j ∈ Finset.Icc (b.hi + 1) (leadingBit n),
    if n.testBit j then walsh (2 ^ j) x else 1
  have hP_out_abs : |P_out| = 1 := by
    dsimp only [P_out]
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun j _ ↦ by split_ifs <;> simp
  have hterm_b : ∀ k ∈ Finset.Icc b.lo b.hi,
      term k = P_out * ((∏ j ∈ Finset.Icc (k + 1) b.hi, walsh (2 ^ j) x) *
        ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
          (((2 ^ k - 2 ^ b.lo + n % 2 ^ b.lo : ℕ) : ℝ) * dirichletKernel (2 ^ k) x))) := by
    intro k hk
    have hlk : b.lo ≤ k := (Finset.mem_Icc.1 hk).1
    have hkt : k ≤ b.hi := (Finset.mem_Icc.1 hk).2
    have hhi_le : b.hi ≤ leadingBit n := BitBlock.hi_le_leadingBit hb_mem
    have hgat_eq : gatSignAbove n k x =
        P_out * ∏ j ∈ Finset.Icc (k + 1) b.hi, walsh (2 ^ j) x := by
      rw [gatSignAbove_def]
      have hsplit_j : Finset.Icc (k + 1) (leadingBit n) =
          Finset.Icc (k + 1) b.hi ∪ Finset.Icc (b.hi + 1) (leadingBit n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj_j : Disjoint (Finset.Icc (k + 1) b.hi) (Finset.Icc (b.hi + 1) (leadingBit n)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_Icc] at hj1 hj2; omega
      rw [hsplit_j, Finset.prod_union hdisj_j, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_mem := Finset.mem_Icc.1 hj
      rw [ite_eq_left (hb_is.1 j (Finset.mem_Icc.2 ⟨by omega, hj_mem.2⟩))]
    have hmod_eq : n % 2 ^ k = 2 ^ k - 2 ^ b.lo + n % 2 ^ b.lo :=
      mod_two_pow_eq_of_block hb_is.1 hlk hkt
    simp only [term, hgat_eq, hmod_eq]
    ring
  rw [Finset.sum_congr rfl hterm_b, ← Finset.mul_sum, abs_mul, hP_out_abs, one_mul]
  exact single_block_gat_bound b.lo_le_hi hn_low x

end MeasureTheory.WalshFourier
