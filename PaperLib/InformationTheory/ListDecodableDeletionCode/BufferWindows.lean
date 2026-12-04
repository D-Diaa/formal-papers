module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.Basic
public import PaperLib.InformationTheory.ListDecodableDeletionCode.GreedyPacking
public import PaperLib.InformationTheory.ListDecodableDeletionCode.RunDecomposition

import Mathlib.Data.Fintype.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Buffered Binary Concatenation and Decoding-Window Segmentation

This file develops the carrier and segmentation primitives for binary concatenated codes separated
by contiguous `false` (`0`) buffers:

* `TauCeti.zeroBufferedWord` and `TauCeti.zeroBufferedFinset`: interleaves `n` inner binary words
  `w i : Fin m → Bool` with `n - 1` contiguous buffers of `B` `false` bits, yielding a word of
  length `n * m + (n - 1) * B`, together with exact coordinate lookup on codewords and buffers,
  injectivity, and the rate identity (`TauCeti.blockCodeRate_zeroBufferedFinset`).
* `TauCeti.groupOnesIntoWindows`, `TauCeti.onesPositions`, `TauCeti.bufferWindowBounds`, and
  `TauCeti.bufferWindows`: segments any received word `y : List Bool` into maximal non-empty
  `true`-anchored windows separated by runs of at least `B_min` contiguous `false`s while trimming
  leading and trailing `false`s.
* `TauCeti.isChain_gap_bufferWindowBounds`, `TauCeti.false_between_bufferWindowBounds`, and
  `TauCeti.exact_window_mem_bufferWindowBounds`: establishes inter-window `false`-gap separation
  and exact window isolation for any contiguous block of `true`-positions bounded by `B_min`-gaps
  outside and free of `B_min`-gaps inside.
-/

@[expose] public section

open scoped List

namespace TauCeti

/-! ### Zero-Buffered Concatenated Words and Rate Identity -/

/-- Outer-block index bound `idx / (m + B) < n` for any coordinate `idx < n * m + (n - 1) * B`
falling in a codeword slot (`idx % (m + B) < m`). -/
theorem div_lt_of_buffered_idx {n m B idx : ℕ}
    (hidx : idx < n * m + (n - 1) * B) (hrem : idx % (m + B) < m) :
    idx / (m + B) < n := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hrem
  have hle_nb : (n - 1) * B ≤ n * B := Nat.mul_le_mul_right B (Nat.sub_le n 1)
  have hlt_mul : idx < n * (m + B) := by
    calc
      idx < n * m + (n - 1) * B := hidx
      _ ≤ n * m + n * B := Nat.add_le_add_left hle_nb (n * m)
      _ = n * (m + B) := (Nat.left_distrib n m B).symm
  exact Nat.div_lt_of_lt_mul (by linarith)

/-- Binary word of length `n * m + (n - 1) * B` formed by placing `B` `false` bits between each
adjacent pair of inner words `w i : Fin m → Bool` (`i : Fin n`). -/
def zeroBufferedWord {n m : ℕ} (B : ℕ) (w : Fin n → Fin m → Bool) :
    Fin (n * m + (n - 1) * B) → Bool :=
  fun idx ↦
    if h : idx.1 % (m + B) < m then
      w ⟨idx.1 / (m + B), div_lt_of_buffered_idx idx.2 h⟩ ⟨idx.1 % (m + B), h⟩
    else
      false

/-- Unfolding characterization of `zeroBufferedWord`. -/
theorem zeroBufferedWord_def {n m : ℕ} (B : ℕ) (w : Fin n → Fin m → Bool) :
    zeroBufferedWord B w = fun idx ↦
      if h : idx.1 % (m + B) < m then
        w ⟨idx.1 / (m + B), div_lt_of_buffered_idx idx.2 h⟩ ⟨idx.1 % (m + B), h⟩
      else
        false := rfl

/-- Coordinate bound `i * (m + B) + j < n * m + (n - 1) * B` for `i : Fin n` and `j : Fin m`. -/
theorem codeword_idx_lt {n m B : ℕ} (i : Fin n) (j : Fin m) :
    i.1 * (m + B) + j.1 < n * m + (n - 1) * B := by
  have hn1 : i.1 ≤ n - 1 := by omega
  have hmul : i.1 * (m + B) ≤ (n - 1) * (m + B) := Nat.mul_le_mul_right (m + B) hn1
  have hexp : (n - 1) * (m + B) + m = n * m + (n - 1) * B := by
    have hn_pos : 1 ≤ n := by omega
    calc
      (n - 1) * (m + B) + m = (n - 1) * m + m + (n - 1) * B := by ring
      _ = ((n - 1) + 1) * m + (n - 1) * B := by ring
      _ = n * m + (n - 1) * B := by rw [Nat.sub_add_cancel hn_pos]
  linarith [j.2]

/-- Coordinate bound `b * (m + B) + m + s < n * m + (n - 1) * B` inside buffer `b` (`b + 1 < n`,
`s < B`). -/
theorem buffer_idx_lt {n m B b s : ℕ} (hb : b + 1 < n) (hs : s < B) :
    b * (m + B) + m + s < n * m + (n - 1) * B := by
  have hb_le : b + 1 ≤ n - 1 := by omega
  have hmul : (b + 1) * (m + B) ≤ (n - 1) * (m + B) := Nat.mul_le_mul_right (m + B) hb_le
  have hexp : (n - 1) * (m + B) ≤ n * m + (n - 1) * B := by
    calc
      (n - 1) * (m + B) = (n - 1) * m + (n - 1) * B := Nat.left_distrib _ _ _
      _ ≤ n * m + (n - 1) * B := Nat.add_le_add_right (Nat.mul_le_mul_right m (Nat.sub_le n 1)) _
  have hlt1 : b * (m + B) + m + s < (b + 1) * (m + B) := by
    calc
      b * (m + B) + m + s < b * (m + B) + m + B := by omega
      _ = (b + 1) * (m + B) := by ring
  omega

/-- Coordinate lookup inside the `i`-th inner codeword of `zeroBufferedWord B w`. -/
theorem zeroBufferedWord_codeword {n m : ℕ} (B : ℕ) (w : Fin n → Fin m → Bool)
    (i : Fin n) (j : Fin m) :
    zeroBufferedWord B w ⟨i.1 * (m + B) + j.1, codeword_idx_lt i j⟩ = w i j := by
  have hmB_pos : 0 < m + B := by have := j.2; omega
  have hrem : (i.1 * (m + B) + j.1) % (m + B) = j.1 := by
    rw [Nat.mul_comm i.1 (m + B), Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := j.2; omega)]
  have hdiv : (i.1 * (m + B) + j.1) / (m + B) = i.1 := by
    rw [Nat.mul_comm i.1 (m + B), Nat.mul_add_div hmB_pos,
      Nat.div_eq_zero_iff.mpr (Or.inr (by have := j.2; omega)), add_zero]
  rw [zeroBufferedWord_def]
  dsimp only
  have hcond : (i.1 * (m + B) + j.1) % (m + B) < m := by rw [hrem]; exact j.2
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hrem

/-- Coordinate lookup inside the `b`-th inter-block buffer (`b + 1 < n`, `s < B`), which is
identically `false`. -/
theorem zeroBufferedWord_buffer {n m B b s : ℕ} (hb : b + 1 < n) (hs : s < B)
    (w : Fin n → Fin m → Bool) :
    zeroBufferedWord B w ⟨b * (m + B) + m + s, buffer_idx_lt hb hs⟩ = false := by
  have hrem : (b * (m + B) + m + s) % (m + B) = m + s := by
    have heq : b * (m + B) + m + s = (m + B) * b + (m + s) := by ring
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [zeroBufferedWord_def]
  dsimp only
  have hnot : ¬ ((b * (m + B) + m + s) % (m + B) < m) := by rw [hrem]; omega
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- The map `w ↦ zeroBufferedWord B w` is injective for every buffer length `B`. -/
theorem zeroBufferedWord_injective {n m : ℕ} (B : ℕ) :
    Function.Injective (zeroBufferedWord (n := n) (m := m) B) := by
  intro w₁ w₂ heq
  funext i j
  have h := congrFun heq ⟨i.1 * (m + B) + j.1, codeword_idx_lt i j⟩
  rwa [zeroBufferedWord_codeword, zeroBufferedWord_codeword] at h

/-- Zero-buffered concatenated binary code encoding `c ∈ Cout` via `(i, c i) ↦ Ein (i, c i)` with
`B`-bit `false` buffers between adjacent inner codewords. -/
def zeroBufferedFinset {β : Type*} {n m : ℕ} (B : ℕ)
    (Cout : Finset (Fin n → β)) (Ein : Fin n × β → Fin m → Bool) :
    Finset (Fin (n * m + (n - 1) * B) → Bool) :=
  Cout.image fun c ↦ zeroBufferedWord B fun i ↦ Ein (i, c i)

/-- Unfolding characterization of `zeroBufferedFinset`. -/
theorem zeroBufferedFinset_def {β : Type*} {n m : ℕ} (B : ℕ)
    (Cout : Finset (Fin n → β)) (Ein : Fin n × β → Fin m → Bool) :
    zeroBufferedFinset B Cout Ein =
      Cout.image fun c ↦ zeroBufferedWord B fun i ↦ Ein (i, c i) := rfl

/-- Cardinality of `zeroBufferedFinset B Cout Ein` when `Ein` is injective. -/
theorem card_zeroBufferedFinset_eq {β : Type*} {n m : ℕ} (B : ℕ)
    (Cout : Finset (Fin n → β)) {Ein : Fin n × β → Fin m → Bool}
    (hEin : Function.Injective Ein) :
    (zeroBufferedFinset B Cout Ein).card = Cout.card := by
  refine Finset.card_image_of_injective Cout fun c₁ c₂ heq ↦ ?_
  have hw := zeroBufferedWord_injective B heq
  funext i
  have hi := congrFun hw i
  exact (Prod.mk.inj (hEin hi)).2

/-- Exact block-code rate of `zeroBufferedFinset B Cout Ein`. -/
theorem blockCodeRate_zeroBufferedFinset {β : Type*} [Fintype β]
    (hβ : 2 ≤ Fintype.card β) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (B : ℕ)
    (Cout : Finset (Fin n → β)) {Ein : Fin n × β → Fin m → Bool}
    (hEin : Function.Injective Ein) :
    blockCodeRate (zeroBufferedFinset B Cout Ein) =
      blockCodeRate Cout *
        (Real.logb 2 (Fintype.card β : ℝ) / (m : ℝ)) *
        (((n * m : ℕ) : ℝ) / ((n * m + (n - 1) * B : ℕ) : ℝ)) := by
  rw [blockCodeRate_of_card_two Fintype.card_bool, card_zeroBufferedFinset_eq B Cout hEin,
    blockCodeRate_def]
  have hlogβ_pos : 0 < Real.logb 2 (Fintype.card β : ℝ) := by
    refine Real.logb_pos (by norm_num) ?_
    exact_mod_cast (lt_of_lt_of_le one_lt_two hβ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_pos : (0 : ℝ) < ((n * m + (n - 1) * B : ℕ) : ℝ) := by
    have : 1 ≤ n * m + (n - 1) * B := le_trans (Nat.mul_pos hn hm) (Nat.le_add_right _ _)
    exact_mod_cast this
  have hnm : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  rw [hnm]
  field_simp

/-! ### Grouping `true`-Positions into `B_min`-Separated Decoding Windows -/

/-- Groups a strictly increasing list of indices `ps : List ℕ` into `(start, stop)` intervals,
merging `p` with `(a, b)` whenever `a ≤ p + B_min` and starting a new interval `(p, p)` when
`p + B_min < a`. -/
def groupOnesIntoWindows (B_min : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | p :: ps =>
    match groupOnesIntoWindows B_min ps with
    | [] => [(p, p)]
    | (a, b) :: ws =>
      if a ≤ p + B_min then (p, b) :: ws
      else (p, p) :: (a, b) :: ws

/-- Empty-list characterization of `groupOnesIntoWindows`. -/
@[simp]
theorem groupOnesIntoWindows_nil (B_min : ℕ) : groupOnesIntoWindows B_min [] = [] := rfl

/-- Non-empty-list recursion step for `groupOnesIntoWindows`. -/
theorem groupOnesIntoWindows_cons (B_min p : ℕ) (ps : List ℕ) :
    groupOnesIntoWindows B_min (p :: ps) =
      match groupOnesIntoWindows B_min ps with
      | [] => [(p, p)]
      | (a, b) :: ws =>
        if a ≤ p + B_min then (p, b) :: ws
        else (p, p) :: (a, b) :: ws := rfl

/-- Sorted list of positions `t < y.length` where `y[t] = true`. -/
def onesPositions (y : List Bool) : List ℕ :=
  (List.range y.length).filter fun t ↦ y[t]? == some true

/-- Unfolding characterization of `onesPositions`. -/
theorem onesPositions_def (y : List Bool) :
    onesPositions y = (List.range y.length).filter fun t ↦ y[t]? == some true := rfl

/-- Membership characterization for `onesPositions y`. -/
theorem mem_onesPositions_iff {y : List Bool} {t : ℕ} :
    t ∈ onesPositions y ↔ ∃ ht : t < y.length, y[t]'ht = true := by
  simp only [onesPositions, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨ht, hget⟩
    rw [List.getElem?_eq_getElem ht, Option.some.injEq] at hget
    exact ⟨ht, hget⟩
  · rintro ⟨ht, hget⟩
    refine ⟨ht, ?_⟩
    rw [List.getElem?_eq_getElem ht, hget]

/-- `onesPositions y` is strictly increasing. -/
theorem pairwise_lt_onesPositions (y : List Bool) :
    List.Pairwise (· < ·) (onesPositions y) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- Window `(start, stop)` index bounds extracted from `y : List Bool` at buffer threshold
`B_min`. -/
def bufferWindowBounds (B_min : ℕ) (y : List Bool) : List (ℕ × ℕ) :=
  groupOnesIntoWindows B_min (onesPositions y)

/-- Unfolding characterization of `bufferWindowBounds`. -/
theorem bufferWindowBounds_def (B_min : ℕ) (y : List Bool) :
    bufferWindowBounds B_min y = groupOnesIntoWindows B_min (onesPositions y) := rfl

/-- Decoding windows extracted from `y : List Bool` by removing leading/trailing `false`s and
maximal interior runs of at least `B_min` contiguous `false`s. -/
def bufferWindows (B_min : ℕ) (y : List Bool) : List (List Bool) :=
  (bufferWindowBounds B_min y).map fun ab ↦ (y.drop ab.1).take (ab.2 - ab.1 + 1)

/-- Unfolding characterization of `bufferWindows`. -/
theorem bufferWindows_def (B_min : ℕ) (y : List Bool) :
    bufferWindows B_min y =
      (bufferWindowBounds B_min y).map fun ab ↦ (y.drop ab.1).take (ab.2 - ab.1 + 1) := rfl

/-- Length equality `(bufferWindows B_min y).length = (bufferWindowBounds B_min y).length`. -/
@[simp]
theorem length_bufferWindows (B_min : ℕ) (y : List Bool) :
    (bufferWindows B_min y).length = (bufferWindowBounds B_min y).length :=
  List.length_map _

/-- When `ps = p :: rest`, the head interval of `groupOnesIntoWindows B_min (p :: rest)` is
non-empty and starts at `p`. -/
theorem head_fst_groupOnesIntoWindows (B_min p : ℕ) (rest : List ℕ) :
    ∃ b ws, groupOnesIntoWindows B_min (p :: rest) = (p, b) :: ws := by
  rw [groupOnesIntoWindows_cons]
  cases groupOnesIntoWindows B_min rest with
  | nil => exact ⟨p, [], rfl⟩
  | cons ab ws =>
    rcases ab with ⟨a, b⟩
    dsimp only
    split_ifs
    · exact ⟨b, ws, rfl⟩
    · exact ⟨p, (a, b) :: ws, rfl⟩

/-- Every interval `(a, b) ∈ groupOnesIntoWindows B_min ps` of a strictly increasing list `ps`
satisfies `a ≤ b`, `a ∈ ps`, and `b ∈ ps`. -/
theorem mem_bounds_of_mem_groupOnesIntoWindows {B_min : ℕ} :
    ∀ {ps : List ℕ}, List.Pairwise (· < ·) ps →
      ∀ {ab : ℕ × ℕ}, ab ∈ groupOnesIntoWindows B_min ps →
        ab.1 ≤ ab.2 ∧ ab.1 ∈ ps ∧ ab.2 ∈ ps
  | [], _, ab, hmem => by simp at hmem
  | p :: ps, hpw, ab, hmem => by
    rcases List.pairwise_cons.mp hpw with ⟨hp_lt, hpw_ps⟩
    rw [groupOnesIntoWindows_cons] at hmem
    cases hrec : groupOnesIntoWindows B_min ps with
    | nil =>
      rw [hrec] at hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      exact ⟨le_rfl, List.mem_cons_self, List.mem_cons_self⟩
    | cons ab₀ ws =>
      rcases ab₀ with ⟨a, b⟩
      rw [hrec] at hmem
      dsimp only at hmem
      have hab₀ := mem_bounds_of_mem_groupOnesIntoWindows hpw_ps
        (by rw [hrec]; exact List.mem_cons_self : (a, b) ∈ _)
      split_ifs at hmem with hle
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hws
        · have hpa : p < a := hp_lt a hab₀.2.1
          exact ⟨(le_of_lt hpa).trans hab₀.1, List.mem_cons_self,
            List.mem_cons_of_mem p hab₀.2.2⟩
        · have hw := mem_bounds_of_mem_groupOnesIntoWindows hpw_ps
            (by rw [hrec]; exact List.mem_cons_of_mem _ hws)
          exact ⟨hw.1, List.mem_cons_of_mem p hw.2.1, List.mem_cons_of_mem p hw.2.2⟩
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | rfl | hws
        · exact ⟨le_rfl, List.mem_cons_self, List.mem_cons_self⟩
        · exact ⟨hab₀.1, List.mem_cons_of_mem p hab₀.2.1, List.mem_cons_of_mem p hab₀.2.2⟩
        · have hw := mem_bounds_of_mem_groupOnesIntoWindows hpw_ps
            (by rw [hrec]; exact List.mem_cons_of_mem _ hws)
          exact ⟨hw.1, List.mem_cons_of_mem p hw.2.1, List.mem_cons_of_mem p hw.2.2⟩

/-- Consecutive intervals in `groupOnesIntoWindows B_min ps` are separated by a gap strictly
larger than `B_min` (`u.2 + B_min < v.1`). -/
theorem isChain_gap_groupOnesIntoWindows {B_min : ℕ} :
    ∀ {ps : List ℕ}, List.Pairwise (· < ·) ps →
      List.IsChain (fun u v : ℕ × ℕ ↦ u.2 + B_min < v.1) (groupOnesIntoWindows B_min ps)
  | [], _ => .nil
  | p :: ps, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨_, hpw_ps⟩
    have ih := isChain_gap_groupOnesIntoWindows (B_min := B_min) hpw_ps
    rw [groupOnesIntoWindows_cons]
    cases hrec : groupOnesIntoWindows B_min ps with
    | nil => exact .singleton _
    | cons ab₀ ws =>
      rcases ab₀ with ⟨a, b⟩
      rw [hrec] at ih
      dsimp only
      split_ifs with hle
      · cases ws with
        | nil => exact .singleton _
        | cons w₂ ws' =>
          cases ih with
          | cons_cons hgap ih' => exact .cons_cons hgap ih'
      · exact .cons_cons (by omega) ih

/-- Every element `q ∈ ps` lies inside some interval of `groupOnesIntoWindows B_min ps`. -/
theorem exists_mem_groupOnesIntoWindows_of_mem {B_min : ℕ} :
    ∀ {ps : List ℕ}, List.Pairwise (· < ·) ps →
      ∀ {q : ℕ}, q ∈ ps →
        ∃ ab ∈ groupOnesIntoWindows B_min ps, ab.1 ≤ q ∧ q ≤ ab.2
  | [], _, _, hq => by simp at hq
  | p :: ps, hpw, q, hq => by
    rcases List.pairwise_cons.mp hpw with ⟨hp_lt, hpw_ps⟩
    rw [groupOnesIntoWindows_cons]
    cases hrec : groupOnesIntoWindows B_min ps with
    | nil =>
      have hps_nil : ps = [] := by
        cases ps with
        | nil => rfl
        | cons r rs =>
          rcases head_fst_groupOnesIntoWindows B_min r rs with ⟨b, ws, heq⟩
          rw [heq] at hrec; simp at hrec
      subst hps_nil
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨(q, q), List.mem_singleton.mpr rfl, le_rfl, le_rfl⟩
    | cons ab₀ ws =>
      rcases ab₀ with ⟨a, b⟩
      dsimp only
      rcases List.mem_cons.mp hq with rfl | hq_ps
      · split_ifs with hle
        · have hab₀ := mem_bounds_of_mem_groupOnesIntoWindows hpw_ps
            (by rw [hrec]; exact List.mem_cons_self : (a, b) ∈ _)
          have hpa : q < a := hp_lt a hab₀.2.1
          exact ⟨(q, b), List.mem_cons_self, le_rfl, (le_of_lt hpa).trans hab₀.1⟩
        · exact ⟨(q, q), List.mem_cons_self, le_rfl, le_rfl⟩
      · rcases exists_mem_groupOnesIntoWindows_of_mem hpw_ps hq_ps with ⟨ab, hab_mem, h1, h2⟩
        rw [hrec] at hab_mem
        split_ifs with hle
        · rcases List.mem_cons.mp hab_mem with rfl | hws
          · exact ⟨(p, b), List.mem_cons_self, (le_of_lt (hp_lt q hq_ps)), h2⟩
          · exact ⟨ab, List.mem_cons_of_mem _ hws, h1, h2⟩
        · exact ⟨ab, List.mem_cons_of_mem _ hab_mem, h1, h2⟩

private lemma chain_step_gap {B_min : ℕ} :
    ∀ {xs : List (ℕ × ℕ)},
      List.IsChain (fun u v : ℕ × ℕ ↦ u.2 + B_min < v.1) xs →
      ∀ k (hk : k + 1 < xs.length), xs[k].2 + B_min < xs[k + 1].1
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | _ :: _ :: _, .cons_cons hrel _, 0, _ => hrel
  | _ :: v :: xs, .cons_cons _ hc, k + 1, hk =>
    chain_step_gap hc k (Nat.lt_of_succ_lt_succ hk)

/-- Any two ordered intervals `ws[r₁]` and `ws[r₂]` (`r₁ < r₂`) in a `B_min`-gapped interval chain
satisfy `ws[r₁].2 + B_min < ws[r₂].1`. -/
theorem chain_window_lt_of_lt {B_min : ℕ} {ws : List (ℕ × ℕ)}
    (hbnd : ∀ ab ∈ ws, ab.1 ≤ ab.2)
    (hch : List.IsChain (fun u v : ℕ × ℕ ↦ u.2 + B_min < v.1) ws) :
    ∀ {r₁ r₂ : ℕ} (hr₁ : r₁ < ws.length) (hr₂ : r₂ < ws.length),
      r₁ < r₂ → ws[r₁].2 + B_min < ws[r₂].1 := by
  intro r₁ r₂ hr₁ hr₂ hlt
  obtain ⟨d, rfl⟩ : ∃ d, r₂ = r₁ + 1 + d := ⟨r₂ - (r₁ + 1), by omega⟩
  induction d with
  | zero =>
    simpa using chain_step_gap hch r₁ (by omega)
  | succ d ih =>
    have hr_mid : r₁ + 1 + d < ws.length := by omega
    have h1 := ih hr_mid (by omega)
    have h2 : ws[r₁ + 1 + d].1 ≤ ws[r₁ + 1 + d].2 := hbnd _ (List.getElem_mem hr_mid)
    have h3 := chain_step_gap hch (r₁ + 1 + d) (by omega)
    have heq : ws[r₁ + 1 + (d + 1)] = ws[r₁ + 1 + d + 1] := by rfl
    rw [heq]
    omega

/-- Between any two consecutive windows `ws[k]` and `ws[k + 1]` in `bufferWindowBounds B_min y`,
the gap satisfies `ws[k].2 + B_min < ws[k + 1].1` and every intervening bit `y[t]`
(`ws[k].2 < t < ws[k + 1].1`) is `false`. -/
theorem false_between_bufferWindowBounds (B_min : ℕ) (y : List Bool)
    {k : ℕ} (hk : k + 1 < (bufferWindowBounds B_min y).length) :
    let ws := bufferWindowBounds B_min y
    ws[k].2 + B_min < ws[k + 1].1 ∧
    ∀ t : ℕ, ws[k].2 < t → t < ws[k + 1].1 →
      ∃ ht : t < y.length, y[t]'ht = false := by
  intro ws
  have hpw := pairwise_lt_onesPositions y
  have hbnd : ∀ ab ∈ ws, ab.1 ≤ ab.2 :=
    fun ab hab ↦ (mem_bounds_of_mem_groupOnesIntoWindows hpw hab).1
  have hch := isChain_gap_groupOnesIntoWindows (B_min := B_min) hpw
  have hgap := chain_window_lt_of_lt hbnd hch (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k)
  refine ⟨hgap, fun t ht1 ht2 ↦ ?_⟩
  have hmem_k1 := (mem_bounds_of_mem_groupOnesIntoWindows hpw (List.getElem_mem hk)).2.1
  rcases mem_onesPositions_iff.mp hmem_k1 with ⟨hk1_lt, _⟩
  have ht_lt : t < y.length := lt_trans ht2 hk1_lt
  refine ⟨ht_lt, ?_⟩
  by_contra htrue
  have hy_true : y[t]'ht_lt = true := by
    cases hval : y[t]'ht_lt
    · exact absurd hval htrue
    · rfl
  have ht_ones : t ∈ onesPositions y := mem_onesPositions_iff.mpr ⟨ht_lt, hy_true⟩
  rcases exists_mem_groupOnesIntoWindows_of_mem (B_min := B_min) hpw ht_ones with
    ⟨ab, hab_mem, ha_t, hb_t⟩
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hab_mem
  change r < ws.length at hr
  by_cases hrk : r ≤ k
  · rcases eq_or_lt_of_le hrk with rfl | hlt
    · dsimp only [ws, bufferWindowBounds] at ht1 hb_t; omega
    · have hlt_w := chain_window_lt_of_lt hbnd hch hr (Nat.lt_of_succ_lt hk) hlt
      have hk_le := hbnd ws[k] (List.getElem_mem (Nat.lt_of_succ_lt hk))
      dsimp only [ws, bufferWindowBounds] at *; omega
  · have hkr : k + 1 ≤ r := by omega
    rcases eq_or_lt_of_le hkr with rfl | hlt
    · dsimp only [ws, bufferWindowBounds] at ht2 ha_t; omega
    · have hlt_w := chain_window_lt_of_lt hbnd hch hk hr hlt
      have hk1_le := hbnd ws[k + 1] (List.getElem_mem hk)
      dsimp only [ws, bufferWindowBounds] at *; omega

/-! ### Exact Isolation of Well-Separated Internally-Connected Intervals -/

/-- If every `q ∈ ps` with `q < s` satisfies `q + B_min < s`, then no interval
`(a, b) ∈ groupOnesIntoWindows B_min ps` straddles `s` (`a < s ≤ b`). -/
theorem not_straddle_of_gap_groupOnesIntoWindows {B_min s : ℕ} :
    ∀ {ps : List ℕ}, List.Pairwise (· < ·) ps →
      (∀ q ∈ ps, q < s → q + B_min < s) →
      ∀ {ab : ℕ × ℕ}, ab ∈ groupOnesIntoWindows B_min ps → ¬ (ab.1 < s ∧ s ≤ ab.2)
  | [], _, _, ab, hab => by simp at hab
  | p :: ps, hpw, hcut, ab, hab => by
    rcases List.pairwise_cons.mp hpw with ⟨_, hpw_ps⟩
    have hcut_ps : ∀ q ∈ ps, q < s → q + B_min < s :=
      fun q hq ↦ hcut q (List.mem_cons_of_mem p hq)
    rw [groupOnesIntoWindows_cons] at hab
    cases hrec : groupOnesIntoWindows B_min ps with
    | nil =>
      rw [hrec] at hab
      simp only [List.mem_singleton] at hab
      subst hab; dsimp only; omega
    | cons ab₀ ws =>
      rcases ab₀ with ⟨a, b⟩
      rw [hrec] at hab
      dsimp only at hab
      have ih₀ := not_straddle_of_gap_groupOnesIntoWindows hpw_ps hcut_ps
        (by rw [hrec]; exact List.mem_cons_self : (a, b) ∈ _)
      dsimp only at ih₀
      split_ifs at hab with hle
      · simp only [List.mem_cons] at hab
        rcases hab with rfl | hws
        · dsimp only
          rintro ⟨hps, hsb⟩
          have hp_gap : p + B_min < s := hcut p List.mem_cons_self hps
          exact ih₀ ⟨by omega, hsb⟩
        · exact not_straddle_of_gap_groupOnesIntoWindows hpw_ps hcut_ps
            (by rw [hrec]; exact List.mem_cons_of_mem _ hws)
      · simp only [List.mem_cons] at hab
        rcases hab with rfl | rfl | hws
        · dsimp only; omega
        · exact ih₀
        · exact not_straddle_of_gap_groupOnesIntoWindows hpw_ps hcut_ps
            (by rw [hrec]; exact List.mem_cons_of_mem _ hws)

/-- No element of `ps` lies strictly between consecutive intervals of `groupOnesIntoWindows`. -/
theorem not_mem_between_groupOnesIntoWindows {B_min : ℕ} {ps : List ℕ}
    (hpw : List.Pairwise (· < ·) ps) {k : ℕ}
    (hk : k + 1 < (groupOnesIntoWindows B_min ps).length) {q : ℕ} (hq : q ∈ ps) :
    ¬ ((groupOnesIntoWindows B_min ps)[k].2 < q ∧
      q < (groupOnesIntoWindows B_min ps)[k + 1].1) := by
  let ws := groupOnesIntoWindows B_min ps
  have hbnd : ∀ ab ∈ ws, ab.1 ≤ ab.2 :=
    fun ab hab ↦ (mem_bounds_of_mem_groupOnesIntoWindows hpw hab).1
  have hch := isChain_gap_groupOnesIntoWindows (B_min := B_min) hpw
  rcases exists_mem_groupOnesIntoWindows_of_mem (B_min := B_min) hpw hq with ⟨ab, hab_mem, h1, h2⟩
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hab_mem
  change r < ws.length at hr
  rintro ⟨hgt, hlt⟩
  by_cases hrk : r ≤ k
  · rcases eq_or_lt_of_le hrk with rfl | hr_lt
    · omega
    · have hgap := chain_window_lt_of_lt hbnd hch hr (Nat.lt_of_succ_lt hk) hr_lt
      have hle_k := hbnd ws[k] (List.getElem_mem (Nat.lt_of_succ_lt hk))
      dsimp only [ws] at *; omega
  · have hkr : k + 1 ≤ r := by omega
    rcases eq_or_lt_of_le hkr with rfl | hr_gt
    · omega
    · have hgap := chain_window_lt_of_lt hbnd hch hk hr hr_gt
      have hle_k1 := hbnd ws[k + 1] (List.getElem_mem hk)
      dsimp only [ws] at *; omega

/-- Any interval `[a₀, b₀]` bounded by `a₀, b₀ ∈ ps` (`a₀ ≤ b₀`) that is isolated by gaps
`> B_min` on both sides and contains no internal gap `> B_min` appears verbatim in
`groupOnesIntoWindows B_min ps`. -/
theorem exact_window_mem_groupOnesIntoWindows {B_min a₀ b₀ : ℕ} {ps : List ℕ}
    (hpw : List.Pairwise (· < ·) ps) (ha₀ : a₀ ∈ ps) (hb₀ : b₀ ∈ ps) (hab₀ : a₀ ≤ b₀)
    (hleft : ∀ q ∈ ps, q < a₀ → q + B_min < a₀)
    (hright : ∀ q ∈ ps, b₀ < q → b₀ + B_min < q)
    (hconn : ∀ t : ℕ, a₀ ≤ t → t + B_min ≤ b₀ → ∃ q ∈ ps, t < q ∧ q ≤ t + B_min) :
    (a₀, b₀) ∈ groupOnesIntoWindows B_min ps := by
  let ws := groupOnesIntoWindows B_min ps
  have hbnd : ∀ ab ∈ ws, ab.1 ≤ ab.2 :=
    fun ab hab ↦ (mem_bounds_of_mem_groupOnesIntoWindows hpw hab).1
  have hch := isChain_gap_groupOnesIntoWindows (B_min := B_min) hpw
  rcases exists_mem_groupOnesIntoWindows_of_mem (B_min := B_min) hpw ha₀ with
    ⟨ab₁, hab₁_mem, ha₁_le, ha₀_le_b₁⟩
  have ha₁_eq : ab₁.1 = a₀ := by
    by_contra hne
    have hlt : ab₁.1 < a₀ := lt_of_le_of_ne ha₁_le hne
    exact not_straddle_of_gap_groupOnesIntoWindows hpw hleft hab₁_mem ⟨hlt, ha₀_le_b₁⟩
  obtain ⟨r₁, hr₁, hab₁_get⟩ := List.getElem_of_mem hab₁_mem
  change r₁ < ws.length at hr₁
  have hr₁_fst : ws[r₁].1 = a₀ := by dsimp only [ws]; rw [hab₁_get]; exact ha₁_eq
  have hb₀_le_b₁ : b₀ ≤ ws[r₁].2 := by
    by_contra hnot_le
    have hlt_b₀ : ws[r₁].2 < b₀ := Nat.lt_of_not_ge hnot_le
    rcases exists_mem_groupOnesIntoWindows_of_mem (B_min := B_min) hpw hb₀ with
      ⟨ab₂, hab₂_mem, hb₂_le, hb₀_le_b₂⟩
    obtain ⟨r₂, hr₂, hab₂_get⟩ := List.getElem_of_mem hab₂_mem
    change r₂ < ws.length at hr₂
    have hr₁_lt_r₂ : r₁ < r₂ := by
      by_contra hge
      have hle_r : r₂ ≤ r₁ := Nat.not_lt.mp hge
      rcases eq_or_lt_of_le hle_r with rfl | hlt_r
      · dsimp only [ws] at hlt_b₀; rw [hab₂_get] at hlt_b₀; omega
      · have hgap := chain_window_lt_of_lt hbnd hch hr₂ hr₁ hlt_r
        have hle1 := hbnd ws[r₁] (List.getElem_mem hr₁)
        dsimp only [ws] at *; rw [hab₂_get] at hgap; omega
    have hr₁_succ : r₁ + 1 < ws.length := by omega
    have hnext_le_b₀ : ws[r₁ + 1].1 ≤ b₀ := by
      rcases eq_or_lt_of_le (show r₁ + 1 ≤ r₂ by omega) with rfl | hlt_r
      · dsimp only [ws]; rw [hab₂_get]; exact hb₂_le
      · have hgap := chain_window_lt_of_lt hbnd hch hr₁_succ hr₂ hlt_r
        have hle1 := hbnd ws[r₁ + 1] (List.getElem_mem hr₁_succ)
        dsimp only [ws] at *; rw [hab₂_get] at hgap; omega
    have hgap_step := chain_window_lt_of_lt hbnd hch hr₁ hr₁_succ (Nat.lt_succ_self r₁)
    have ht_lo : a₀ ≤ ws[r₁].2 := by rw [← hr₁_fst]; exact hbnd ws[r₁] (List.getElem_mem hr₁)
    have ht_hi : ws[r₁].2 + B_min ≤ b₀ := by omega
    rcases hconn ws[r₁].2 ht_lo ht_hi with ⟨q, hq_mem, hq1, hq2⟩
    exact not_mem_between_groupOnesIntoWindows hpw hr₁_succ hq_mem
      ⟨hq1, by dsimp only [ws] at *; omega⟩
  have hb₁_le_b₀ : ws[r₁].2 ≤ b₀ := by
    by_contra hnot_le
    have hgt_b₀ : b₀ < ws[r₁].2 := Nat.lt_of_not_ge hnot_le
    have hb₁_in_ps : ws[r₁].2 ∈ ps :=
      (mem_bounds_of_mem_groupOnesIntoWindows hpw (List.getElem_mem hr₁)).2.2
    have hgap_b₁ : b₀ + B_min < ws[r₁].2 := hright ws[r₁].2 hb₁_in_ps hgt_b₀
    let s := b₀ + B_min + 1
    have hcut_s : ∀ q ∈ ps, q < s → q + B_min < s := by
      intro q hq hqs
      by_cases hqb : b₀ < q
      · have := hright q hq hqb; omega
      · omega
    exact not_straddle_of_gap_groupOnesIntoWindows hpw hcut_s (List.getElem_mem hr₁)
      ⟨by rw [hr₁_fst]; omega, by omega⟩
  have heq_ab : ws[r₁] = (a₀, b₀) := Prod.ext hr₁_fst (le_antisymm hb₁_le_b₀ hb₀_le_b₁)
  rw [← heq_ab]
  exact List.getElem_mem hr₁

/-- Specialization of `exact_window_mem_groupOnesIntoWindows` to `bufferWindowBounds B_min y`. -/
theorem exact_window_mem_bufferWindowBounds {B_min a₀ b₀ : ℕ} {y : List Bool}
    (ha₀ : a₀ ∈ onesPositions y) (hb₀ : b₀ ∈ onesPositions y) (hab₀ : a₀ ≤ b₀)
    (hleft : ∀ q ∈ onesPositions y, q < a₀ → q + B_min < a₀)
    (hright : ∀ q ∈ onesPositions y, b₀ < q → b₀ + B_min < q)
    (hconn : ∀ t : ℕ, a₀ ≤ t → t + B_min ≤ b₀ →
      ∃ q ∈ onesPositions y, t < q ∧ q ≤ t + B_min) :
    (a₀, b₀) ∈ bufferWindowBounds B_min y :=
  exact_window_mem_groupOnesIntoWindows (pairwise_lt_onesPositions y) ha₀ hb₀ hab₀
    hleft hright hconn

end TauCeti
