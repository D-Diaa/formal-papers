module

public import TauCeti.Combinatorics.Young.LongestSubsequence
public import TauCeti.Combinatorics.Young.Schensted.Shape
public import TauCeti.Combinatorics.Young.VerticalStrip

/-!
# Schensted's Decreasing Subsequence Theorem and Growth Diagram Local Rules

This module proves Schensted's longest strictly decreasing subsequence theorem for words over an
arbitrary linear order and develops Fomin–Krattenthaler growth diagram local forward and backward
rules on Young diagrams.

## Main declarations

* `List.rowLen_tableauShape`, `List.rowLen_zero_tableauShape`, `List.colLen_zero_tableauShape`.
* `List.exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst'`,
  `List.exists_sortedGE_sublist_length_iff_le_length_robinsonSchensted_fst`.
* `YoungDiagram.growthCarry`, `YoungDiagram.growthForward`, `YoungDiagram.growthBackCarry`,
  `YoungDiagram.growthBackward`, `YoungDiagram.growthLocalEquiv`.
-/

public section

namespace List

section TableauShape

/-- The `i`-th row length of `List.tableauShape` equals the length of the `i`-th row. -/
theorem rowLen_tableauShape {α : Type*} [Preorder α] (rows : List (List α))
    (hrows : rows.IsTableauRows) (i : ℕ) :
    (tableauShape rows hrows).rowLen i = (rows.getD i []).length := by
  rw [← YoungDiagram.getD_rowLens, rowLens_tableauShape]
  induction rows generalizing i with
  | nil => simp
  | cons row rest ih => cases i with | zero => simp | succ i => simpa using ih hrows.tail i

/-- The first-row length of `List.tableauShape` equals the length of the head row. -/
theorem rowLen_zero_tableauShape {α : Type*} [Preorder α] (rows : List (List α))
    (hrows : rows.IsTableauRows) :
    (tableauShape rows hrows).rowLen 0 = (rows.headD []).length := by
  rw [rowLen_tableauShape]; cases rows <;> rfl

/-- The first-column height of `List.tableauShape` equals the number of rows. -/
theorem colLen_zero_tableauShape {α : Type*} [Preorder α] (rows : List (List α))
    (hrows : rows.IsTableauRows) :
    (tableauShape rows hrows).colLen 0 = rows.length := by
  have hcard := congrArg Multiset.card (YoungDiagram.coe_rowLens (tableauShape rows hrows))
  simpa [rowLens_tableauShape] using hcard.symm

end TableauShape

section SchenstedDecreasing

variable {α : Type*} [LinearOrder α]

private def rowZeroStep (w : List α) : List α × List α :=
  w.foldl (fun acc x ↦ ((TauCeti.rowBump x acc.1).1, acc.2 ++ (TauCeti.rowBump x acc.1).2.toList))
    ([], [])

private lemma rowZeroStep_nil : rowZeroStep ([] : List α) = ([], []) := rfl

private lemma rowZeroStep_append_singleton (w : List α) (x : α) :
    rowZeroStep (w ++ [x]) = ((TauCeti.rowBump x (rowZeroStep w).1).1,
      (rowZeroStep w).2 ++ (TauCeti.rowBump x (rowZeroStep w).1).2.toList) := by simp [rowZeroStep]

private lemma sortedLE_rowZeroStep_fst (w : List α) : (rowZeroStep w).1.SortedLE := by
  induction w using List.reverseRecOn with
  | nil => simp [rowZeroStep_nil, sortedLE_nil]
  | append_singleton w x ih =>
    rw [rowZeroStep_append_singleton]; exact TauCeti.sortedLE_rowBump x ih

private lemma length_rowZeroStep (w : List α) :
    (rowZeroStep w).1.length + (rowZeroStep w).2.length = w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [rowZeroStep_nil]
  | append_singleton w x ih =>
    rw [rowZeroStep_append_singleton]; simp only [length_append, length_singleton]
    have := TauCeti.length_rowBump x (rowZeroStep w).1; omega

private lemma rowZeroStep_fst_eq_nil_iff (w : List α) : (rowZeroStep w).1 = [] ↔ w = [] := by
  induction w using List.reverseRecOn with
  | nil => simp [rowZeroStep_nil]
  | append_singleton w x _ =>
    rw [rowZeroStep_append_singleton]
    simp only [append_eq_nil_iff, cons_ne_nil, and_false, iff_false]
    intro (hnil : (TauCeti.rowBump x (rowZeroStep w).1).1 = [])
    have hbump := TauCeti.length_rowBump x (rowZeroStep w).1
    have hopt : (TauCeti.rowBump x (rowZeroStep w).1).2.toList.length ≤ 1 := by
      cases (TauCeti.rowBump x (rowZeroStep w).1).2 <;> simp
    have hlen : (TauCeti.rowBump x (rowZeroStep w).1).1.length = 0 := by rw [hnil, length_nil]
    have hcontra : (rowZeroStep w).1.length = 0 ∧
        (TauCeti.rowBump x (rowZeroStep w).1).2.toList.length = 1 := by omega
    cases hb : (TauCeti.rowBump x (rowZeroStep w).1).2 with
    | none => simp [hb] at hcontra
    | some y =>
      have hlen_y := congrArg List.length
        ((TauCeti.rowBump_eq_some_iff x y (rowZeroStep w).1
          (TauCeti.rowBump x (rowZeroStep w).1).1).mp (Prod.ext rfl hb)).choose_spec.choose_spec.1
      rw [hcontra.1] at hlen_y
      simp at hlen_y

private lemma length_rowZeroStep_snd_lt {w : List α} (hw : w ≠ []) :
    (rowZeroStep w).2.length < w.length := by
  have hpos := length_pos_iff.mpr (mt (rowZeroStep_fst_eq_nil_iff w).mp hw)
  have hsum := length_rowZeroStep w; omega

private lemma robinsonSchensted_fst_eq_cons_rowZeroStep {w : List α} (hw : w ≠ []) :
    (TauCeti.robinsonSchensted w).1 =
      (rowZeroStep w).1 :: (TauCeti.robinsonSchensted (rowZeroStep w).2).1 := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w x ih =>
    rw [TauCeti.robinsonSchensted_append_singleton, rowZeroStep_append_singleton]
    by_cases hw0 : w = []
    · subst hw0; simp [rowZeroStep_nil, TauCeti.robinsonSchensted_nil, TauCeti.rowInsert_nil,
        TauCeti.rowBump_nil]
    · rw [ih hw0]; cases h : (TauCeti.rowBump x (rowZeroStep w).1).2 with
      | none => simp [TauCeti.rowInsert_cons_of_eq_none _ h]
      | some _ =>
        simp [TauCeti.rowInsert_cons_of_eq_some _ h, TauCeti.robinsonSchensted_append_singleton]

private lemma exists_lt_mem_rowZeroStep_fst (w : List α) :
    ∀ u ∈ (rowZeroStep w).2, ∃ z ∈ (rowZeroStep w).1, z < u := by
  induction w using List.reverseRecOn with
  | nil => simp [rowZeroStep_nil]
  | append_singleton w x ih =>
    rw [rowZeroStep_append_singleton]; dsimp only
    cases hb : (TauCeti.rowBump x (rowZeroStep w).1).2 with
    | none =>
      have hnone := (TauCeti.rowBump_snd_eq_none_iff x (rowZeroStep w).1).mp hb
      rw [TauCeti.rowBump_of_forall_le x _ hnone]
      intro u hu; simp only [Option.toList_none, append_nil] at hu
      obtain ⟨z, hz, hzu⟩ := ih u hu; exact ⟨z, mem_append_left _ hz, hzu⟩
    | some y =>
      obtain ⟨before, after, hrow, hres, _, hxy⟩ :=
        (TauCeti.rowBump_eq_some_iff x y _ _).mp (Prod.ext rfl hb)
      intro u hu; simp_rw [hres]
      rw [Option.toList_some, mem_append, mem_singleton] at hu
      rcases hu with hu | rfl
      · obtain ⟨z, hz, hzu⟩ := ih u hu
        rw [hrow, mem_append, mem_cons] at hz
        rcases hz with hz | rfl | hz
        · exact ⟨z, mem_append_left _ hz, hzu⟩
        · exact ⟨x, mem_append_right _ (mem_cons_self ..), hxy.trans hzu⟩
        · exact ⟨z, mem_append_right _ (mem_cons_of_mem x hz), hzu⟩
      · exact ⟨x, mem_append_right _ (mem_cons_self ..), hxy⟩

private def hasBoundedDecSublist (w : List α) (n : ℕ) (a : Option α) : Prop :=
  ∃ s, s <+ w ∧ s.SortedGT ∧ s.length = n ∧ ∀ y ∈ s, a.elim True (· < y)

private lemma hasBoundedDecSublist_zero (w : List α) (a : Option α) :
    hasBoundedDecSublist w 0 a := ⟨[], nil_sublist w, sortedGT_nil, rfl, by simp⟩

private lemma hasBoundedDecSublist_mono {w : List α} {n : ℕ} {a b : Option α}
    (hab : ∀ y, b.elim True (· < y) → a.elim True (· < y))
    (h : hasBoundedDecSublist w n b) : hasBoundedDecSublist w n a :=
  let ⟨s, hs, hsort, hlen, hbound⟩ := h
  ⟨s, hs, hsort, hlen, fun y hy ↦ hab y (hbound y hy)⟩

private lemma hasBoundedDecSublist_append_singleton_iff (w : List α) (x : α) (k : ℕ)
    (a : Option α) :
    hasBoundedDecSublist (w ++ [x]) (k + 1) a ↔
      hasBoundedDecSublist w (k + 1) a ∨
        (a.elim True (· < x) ∧ hasBoundedDecSublist w k (some x)) := by
  constructor
  · rintro ⟨s, hs, hsort, hlen, hbound⟩
    obtain ⟨s₀, u, rfl, hs₀, hu⟩ := sublist_append_iff.mp hs
    rcases sublist_singleton.mp hu with rfl | rfl
    · exact Or.inl ⟨s₀, hs₀, by simpa using hsort, by simpa using hlen, by simpa using hbound⟩
    · have hp := pairwise_append.mp hsort.pairwise
      exact Or.inr ⟨hbound x (mem_append_right _ (mem_singleton_self x)),
        s₀, hs₀, hp.1.sortedGT, by simpa using hlen,
        fun y hy ↦ hp.2.2 y hy x (mem_singleton_self x)⟩
  · rintro (⟨s, hs, hsort, hlen, hbound⟩ | ⟨hax, s₀, hs₀, hsort₀, hlen₀, hgt⟩)
    · exact ⟨s, sublist_append_of_sublist_left hs, hsort, hlen, hbound⟩
    · refine ⟨s₀ ++ [x], hs₀.append_right [x], ?_, by simp [hlen₀], fun y hy ↦ ?_⟩
      · refine (pairwise_append.mpr ⟨hsort₀.pairwise, pairwise_singleton _ _, ?_⟩).sortedGT
        exact fun y hy _ hz ↦ (mem_singleton.mp hz) ▸ hgt y hy
      · rcases mem_append.mp hy with hy | hy
        · cases a with | none => trivial | some c => exact hax.trans (hgt y hy)
        · exact (mem_singleton.mp hy) ▸ hax

private lemma hasBoundedDecSublist_iff_rowZeroStep (w : List α) :
    ∀ (k : ℕ) (a : Option α),
      hasBoundedDecSublist w (k + 1) a ↔
        hasBoundedDecSublist (rowZeroStep w).2 (k + 1) a ∨
          ∃ z ∈ (rowZeroStep w).1, a.elim True (· < z) ∧
            hasBoundedDecSublist (rowZeroStep w).2 k (some z) := by
  induction w using List.reverseRecOn with
  | nil => intro k a; simp [hasBoundedDecSublist, rowZeroStep_nil]
  | append_singleton w x ih =>
    intro k a
    have hsorted : (rowZeroStep w).1.SortedLE := sortedLE_rowZeroStep_fst w
    rw [hasBoundedDecSublist_append_singleton_iff, rowZeroStep_append_singleton]
    cases hb : (TauCeti.rowBump x (rowZeroStep w).1).2 with
    | none =>
      have hle := (TauCeti.rowBump_snd_eq_none_iff x (rowZeroStep w).1).mp hb
      rw [TauCeti.rowBump_of_forall_le x _ hle]; simp only [Option.toList_none, append_nil]
      rw [ih k a]
      have hx_iff : hasBoundedDecSublist w k (some x) ↔
          hasBoundedDecSublist (rowZeroStep w).2 k (some x) := by
        cases k with
        | zero => simp [hasBoundedDecSublist_zero]
        | succ m =>
          rw [ih m (some x)]
          simp only [Option.elim_some, or_iff_left_iff_imp, forall_exists_index, and_imp]
          exact fun z hz hxz _ ↦ False.elim ((not_lt_of_ge (hle z hz)) hxz)
      rw [hx_iff]
      simp only [mem_append, mem_singleton, or_and_right, exists_or, exists_eq_left, or_assoc]
    | some y =>
      obtain ⟨before, after, hrow, hres, hbefore, hxy⟩ :=
        (TauCeti.rowBump_eq_some_iff x y _ _).mp (Prod.ext rfl hb)
      have hafter : ∀ z ∈ after, y ≤ z := by
        rw [hrow] at hsorted
        exact fun z hz ↦ (pairwise_cons.mp (pairwise_append.mp hsorted.pairwise).2.1).1 z hz
      simp only [Option.toList_some, hres]
      rw [ih k a, hrow, hasBoundedDecSublist_append_singleton_iff]
      cases k with
      | zero =>
        simp only [hasBoundedDecSublist_zero, and_true, mem_append, mem_cons, or_and_right,
          exists_or, exists_eq_left]
        grind
      | succ m =>
        rw [ih m (some x), hrow]
        have hx_collapse :
            (hasBoundedDecSublist (rowZeroStep w).2 (m + 1) (some x) ∨
              ∃ z ∈ before ++ y :: after, (some x).elim True (· < z) ∧
                hasBoundedDecSublist (rowZeroStep w).2 m (some z)) ↔
              hasBoundedDecSublist (rowZeroStep w).2 (m + 1) (some x) ∨
                hasBoundedDecSublist (rowZeroStep w).2 m (some y) := by
          refine or_congr_right ⟨?_, fun hy ↦ ⟨y, mem_append_right _ (mem_cons_self ..), hxy, hy⟩⟩
          rintro ⟨z, hz, hxz, hzw⟩
          rcases mem_append.mp hz with hz | hz
          · exact False.elim ((not_lt_of_ge (hbefore z hz)) hxz)
          · rcases mem_cons.mp hz with rfl | hz
            · exact hzw
            · exact hasBoundedDecSublist_mono (a := some y) (b := some z)
                (fun _ hu ↦ (hafter z hz).trans_lt hu) hzw
        rw [hx_collapse]
        simp only [hasBoundedDecSublist_append_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ((hw' | ⟨z, hz, haz, hzw⟩) | ⟨hax, hxw | hyw⟩)
          · exact Or.inl (Or.inl hw')
          · rcases mem_append.mp hz with hz | hz
            · exact Or.inr ⟨z, mem_append_left _ hz, haz, Or.inl hzw⟩
            · rcases mem_cons.mp hz with rfl | hz
              · exact Or.inl (Or.inr ⟨haz, hzw⟩)
              · exact Or.inr ⟨z, mem_append_right _ (mem_cons_of_mem x hz), haz, Or.inl hzw⟩
          · exact Or.inr ⟨x, mem_append_right _ (mem_cons_self ..), hax, Or.inl hxw⟩
          · exact Or.inr ⟨x, mem_append_right _ (mem_cons_self ..), hax, Or.inr ⟨hxy, hyw⟩⟩
        · rintro ((hw' | ⟨hay, hyw⟩) | ⟨z, hz, haz, hzw⟩)
          · exact Or.inl (Or.inl hw')
          · exact Or.inl (Or.inr ⟨y, mem_append_right _ (mem_cons_self ..), hay, hyw⟩)
          · rcases mem_append.mp hz with hz | hz
            · rcases hzw with hzw | ⟨_, hyw⟩
              · exact Or.inl (Or.inr ⟨z, mem_append_left _ hz, haz, hzw⟩)
              · have hax : a.elim True (· < x) := by
                  cases a with
                  | none => trivial
                  | some _ => exact lt_of_lt_of_le haz (hbefore z hz)
                exact Or.inr ⟨hax, Or.inr hyw⟩
            · rcases mem_cons.mp hz with rfl | hz
              · exact hzw.elim (fun hxw ↦ Or.inr ⟨haz, Or.inl hxw⟩)
                  (fun ⟨_, hyw⟩ ↦ Or.inr ⟨haz, Or.inr hyw⟩)
              · exact hzw.elim (fun hzw ↦
                    Or.inl (Or.inr ⟨z, mem_append_right _ (mem_cons_of_mem y hz), haz, hzw⟩))
                  (fun ⟨hzy, _⟩ ↦ False.elim ((not_lt_of_ge (hafter z hz)) hzy))

private lemma exists_sortedGT_sublist_succ_iff_rowZeroStep (w : List α) (k : ℕ) :
    (∃ s, s <+ w ∧ s.SortedGT ∧ s.length = k + 1) ↔
      w ≠ [] ∧ ∃ s', s' <+ (rowZeroStep w).2 ∧ s'.SortedGT ∧ s'.length = k := by
  have hiff := hasBoundedDecSublist_iff_rowZeroStep w k none
  have hbase : ∀ (u : List α) (n : ℕ),
      hasBoundedDecSublist u n none ↔ ∃ s, s <+ u ∧ s.SortedGT ∧ s.length = n := by
    intro u n; simp [hasBoundedDecSublist]
  rw [← hbase w (k + 1), hiff]
  constructor
  · rintro (⟨s', hs', hsort', hlen', _⟩ | ⟨z, hz, _, hzw⟩)
    · have hs'ne : s' ≠ [] := fun hnil ↦ by simp [hnil] at hlen'
      obtain ⟨u, hu⟩ := exists_mem_of_ne_nil s' hs'ne
      obtain ⟨z, hz, _⟩ := exists_lt_mem_rowZeroStep_fst w u (hs'.subset hu)
      have hw : w ≠ [] := fun hwnil ↦ by simp [hwnil, rowZeroStep_nil] at hz
      refine ⟨hw, s'.tail, (tail_sublist s').trans hs', ?_, by simp [hlen']⟩
      cases s' with
      | nil => contradiction
      | cons _ _ => exact (pairwise_cons.mp hsort'.pairwise).2.sortedGT
    · have hw : w ≠ [] := fun hwnil ↦ by simp [hwnil, rowZeroStep_nil] at hz
      exact ⟨hw, (hbase _ k).mp (hasBoundedDecSublist_mono (a := none) (b := some z)
        (fun _ _ ↦ trivial) hzw)⟩
  · rintro ⟨hw, s', hs', hsort', hlen'⟩
    right
    cases s' with
    | nil =>
      subst hlen'
      obtain ⟨z, hz⟩ := exists_mem_of_ne_nil _ (mt (rowZeroStep_fst_eq_nil_iff w).mp hw)
      exact ⟨z, hz, trivial, hasBoundedDecSublist_zero _ (some z)⟩
    | cons b t =>
      let u := (b :: t).getLast (cons_ne_nil b t)
      obtain ⟨z, hz, hzu⟩ := exists_lt_mem_rowZeroStep_fst w u
        (hs'.subset (getLast_mem (cons_ne_nil b t)))
      refine ⟨z, hz, trivial, b :: t, hs', hsort', hlen', fun y hy ↦ ?_⟩
      have happ := dropLast_append_getLast (cons_ne_nil b t)
      have hle : (b :: t).SortedGE := hsort'.sortedGE
      rw [← happ] at hle hy
      rcases mem_append.mp hy with hy_drop | hy_last
      · exact hzu.trans_le ((pairwise_append.mp hle.pairwise).2.2 y hy_drop u
          (mem_singleton_self u))
      · exact (mem_singleton.mp hy_last) ▸ hzu

/-- Schensted's theorem for decreasing subsequences of words: there exists a strictly decreasing
subsequence of length `n` if and only if `n` is at most the number of rows (first-column height)
of the Robinson–Schensted insertion tableau. -/
theorem exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst'
    (w : List α) (n : ℕ) :
    (∃ s, s <+ w ∧ s.SortedGT ∧ s.length = n) ↔ n ≤ (TauCeti.robinsonSchensted w).1.length := by
  suffices hmain : ∀ m : ℕ, ∀ u : List α, u.length ≤ m → ∀ k : ℕ,
      (∃ s, s <+ u ∧ s.SortedGT ∧ s.length = k) ↔
        k ≤ (TauCeti.robinsonSchensted u).1.length from hmain w.length w le_rfl n
  intro m; induction m with
  | zero =>
    intro u hu k
    obtain rfl : u = [] := length_eq_zero_iff.mp (Nat.le_zero.mp hu)
    cases k <;> simp [sortedGT_nil, TauCeti.robinsonSchensted_nil]
  | succ m ih =>
    intro u hu k; cases k with
    | zero => exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ ⟨[], nil_sublist u, sortedGT_nil, rfl⟩⟩
    | succ k =>
      by_cases hu0 : u = []
      · subst hu0; simp [TauCeti.robinsonSchensted_nil]
      · rw [exists_sortedGT_sublist_succ_iff_rowZeroStep,
          robinsonSchensted_fst_eq_cons_rowZeroStep hu0]
        have := length_rowZeroStep_snd_lt hu0
        rw [ih (rowZeroStep u).2 (by omega) k]; simp [hu0]

/-- For words without repeated letters, there exists a weakly decreasing subsequence of length `n`
if and only if `n` is at most the number of rows of the Robinson–Schensted insertion tableau. -/
theorem exists_sortedGE_sublist_length_iff_le_length_robinsonSchensted_fst
    (w : List α) (hw : w.Nodup) (n : ℕ) :
    (∃ s, s <+ w ∧ s.SortedGE ∧ s.length = n) ↔ n ≤ (TauCeti.robinsonSchensted w).1.length := by
  rw [← exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst']
  exact ⟨fun ⟨s, hs, hsort, hlen⟩ ↦ ⟨s, hs, hsort.sortedGT_of_nodup (hw.sublist hs), hlen⟩,
    fun ⟨s, hs, hsort, hlen⟩ ↦ ⟨s, hs, hsort.sortedGE, hlen⟩⟩

end SchenstedDecreasing

end List

namespace YoungDiagram

section LocalForwardRule

/-- Forward row-carry sequence for Fomin–Krattenthaler growth diagrams. -/
def growthCarry (ρ μ υ : YoungDiagram) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i + 1 => min (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i) - ρ.rowLen i

/-- Base value of the forward carry sequence at row `0`. -/
@[simp]
theorem growthCarry_zero (ρ μ υ : YoungDiagram) (m : ℕ) : growthCarry ρ μ υ m 0 = m := by rfl

/-- Recursive step of the forward carry sequence at row `i + 1`. -/
@[simp]
theorem growthCarry_succ (ρ μ υ : YoungDiagram) (m i : ℕ) :
    growthCarry ρ μ υ m (i + 1) =
      min (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i) - ρ.rowLen i := by rfl

/-- Under `υ.IsVerticalStrip ρ` and `m ≤ 1`, every forward carry is at most `1`. -/
theorem growthCarry_le_one {ρ μ υ : YoungDiagram} {m : ℕ}
    (hυ : υ.IsVerticalStrip ρ) (hm : m ≤ 1) (i : ℕ) : growthCarry ρ μ υ m i ≤ 1 := by
  cases i with
  | zero => exact hm
  | succ i => have := hυ.rowLen_le_succ i; rw [growthCarry_succ]; omega

/-- Under `μ.InterlacedBy ρ` and `υ.IsVerticalStrip ρ`, `ρ.rowLen i` never exceeds
`min (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i)`. -/
theorem rowLen_le_min_growthCarry {ρ μ υ : YoungDiagram} (m : ℕ)
    (hμ : μ.InterlacedBy ρ) (hυ : υ.IsVerticalStrip ρ) (i : ℕ) :
    ρ.rowLen i ≤ min (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i) := by
  have := hμ.rowLen_le i; have := hυ.rowLen_le i; omega

/-- The forward carry vanishes at row `i + 1` whenever `υ.colLen 0 ≤ i`. -/
theorem growthCarry_eq_zero_of_colLen_le (ρ μ υ : YoungDiagram) (m : ℕ) {i : ℕ}
    (hi : υ.colLen 0 ≤ i) : growthCarry ρ μ υ m (i + 1) = 0 := by
  rw [growthCarry_succ, rowLen_eq_zero_of_colLen_le hi]; omega

/-- Under `μ.InterlacedBy ρ`, the forward row-length sequence is antitone. -/
theorem antitone_max_growthCarry {ρ μ : YoungDiagram} (υ : YoungDiagram) (m : ℕ)
    (hμ : μ.InterlacedBy ρ) :
    Antitone fun i ↦ max (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  have ⟨hsucc, hle⟩ := interlacedBy_iff.mp hμ i
  have hυanti : υ.rowLen (i + 1) ≤ υ.rowLen i := υ.rowLen_anti i (i + 1) (Nat.le_succ i)
  rw [growthCarry_succ]; omega

/-- Local forward growth transition sending `(ρ, μ, υ, m)` (with `μ.InterlacedBy ρ`) to the Young
diagram with row lengths `max (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i)`. -/
noncomputable def growthForward (ρ μ υ : YoungDiagram) (m : ℕ) : YoungDiagram := by
  classical
  exact if hμ : μ.InterlacedBy ρ then
    ofRowLensFin
      (fun i : Fin (max (μ.colLen 0) (υ.colLen 0) + 1) ↦
        max (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i))
      (fun i j hij ↦ antitone_max_growthCarry υ m hμ hij)
  else ⊥

/-- Row lengths of `YoungDiagram.growthForward` under `μ.InterlacedBy ρ`. -/
theorem rowLen_growthForward {ρ μ : YoungDiagram} (υ : YoungDiagram) (m : ℕ)
    (hμ : μ.InterlacedBy ρ) (i : ℕ) :
    (growthForward ρ μ υ m).rowLen i =
      max (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i) := by
  rw [growthForward]; split_ifs
  by_cases hi : i < max (μ.colLen 0) (υ.colLen 0) + 1
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · push Not at hi
    refine (rowLen_ofRowLensFin_eq_zero_of_le _ _ hi).trans ?_
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [growthCarry_eq_zero_of_colLen_le ρ μ υ m (by omega),
      rowLen_eq_zero_of_colLen_le (by omega), rowLen_eq_zero_of_colLen_le (by omega)]
    simp

/-- First-row length of `YoungDiagram.growthForward` under `μ.InterlacedBy ρ`. -/
theorem rowLen_zero_growthForward {ρ μ : YoungDiagram} (υ : YoungDiagram) (m : ℕ)
    (hμ : μ.InterlacedBy ρ) :
    (growthForward ρ μ υ m).rowLen 0 = max (μ.rowLen 0 + m) (υ.rowLen 0) := by
  rw [rowLen_growthForward υ m hμ 0, growthCarry_zero]

/-- Under `μ.InterlacedBy ρ` and `υ.IsVerticalStrip ρ`, `growthForward ρ μ υ m` is interlaced by
`υ`. -/
theorem interlacedBy_growthForward {ρ μ υ : YoungDiagram} (m : ℕ)
    (hμ : μ.InterlacedBy ρ) (hυ : υ.IsVerticalStrip ρ) :
    (growthForward ρ μ υ m).InterlacedBy υ := by
  rw [interlacedBy_iff]; intro i
  rw [rowLen_growthForward υ m hμ (i + 1), rowLen_growthForward υ m hμ i, growthCarry_succ]
  have := hμ.rowLen_succ_le i; have := hυ.rowLen_le i
  have : υ.rowLen (i + 1) ≤ υ.rowLen i := υ.rowLen_anti i (i + 1) (Nat.le_succ i); omega

/-- Under `μ.InterlacedBy ρ`, `υ.IsVerticalStrip ρ`, and `m ≤ 1`, `growthForward ρ μ υ m` is a
vertical strip over `μ`. -/
theorem isVerticalStrip_growthForward {ρ μ υ : YoungDiagram} {m : ℕ}
    (hμ : μ.InterlacedBy ρ) (hυ : υ.IsVerticalStrip ρ) (hm : m ≤ 1) :
    (growthForward ρ μ υ m).IsVerticalStrip μ := by
  rw [isVerticalStrip_iff]; intro i
  rw [rowLen_growthForward υ m hμ i]
  have := growthCarry_le_one (μ := μ) hυ hm i
  have := hμ.rowLen_le i; have := hυ.rowLen_le_succ i; omega

/-- Telescoping cell-count conservation
`(growthForward ρ μ υ m).card + ρ.card = μ.card + υ.card + m` under `μ.InterlacedBy ρ` and
`υ.IsVerticalStrip ρ`. -/
theorem card_growthForward {ρ μ υ : YoungDiagram} (m : ℕ)
    (hμ : μ.InterlacedBy ρ) (hυ : υ.IsVerticalStrip ρ) :
    (growthForward ρ μ υ m).card + ρ.card = μ.card + υ.card + m := by
  let N := max (μ.colLen 0) (υ.colLen 0) + 1
  have hcol_lam : (growthForward ρ μ υ m).colLen 0 ≤ N := by
    rw [growthForward]; split_ifs; exact colLen_zero_ofRowLensFin_le _ _
  have hcol_μ : μ.colLen 0 ≤ N := by omega
  have hcol_ρ : ρ.colLen 0 ≤ N := (colLen_le_of_le hμ.le 0).trans hcol_μ
  rw [card_eq_sum_range_rowLen _ hcol_lam, card_eq_sum_range_rowLen _ hcol_ρ,
    card_eq_sum_range_rowLen _ hcol_μ, card_eq_sum_range_rowLen _ (by omega : υ.colLen 0 ≤ N)]
  have htel : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, (growthForward ρ μ υ m).rowLen i) +
        (∑ i ∈ Finset.range k, ρ.rowLen i) + growthCarry ρ μ υ m k =
        (∑ i ∈ Finset.range k, μ.rowLen i) + (∑ i ∈ Finset.range k, υ.rowLen i) + m := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      rw [rowLen_growthForward υ m hμ k, growthCarry_succ]
      have := rowLen_le_min_growthCarry m hμ hυ k; omega
  have hN := htel N
  rw [growthCarry_eq_zero_of_colLen_le ρ μ υ m (le_max_right _ _), add_zero] at hN
  exact hN

end LocalForwardRule

section LocalBackwardRule

/-- Backward carry sequence for growth diagrams, defined descending from `lam.colLen 0` to `0`. -/
def growthBackCarry (μ υ lam : YoungDiagram) (i : ℕ) : ℕ :=
  if lam.colLen 0 ≤ i then 0
  else lam.rowLen i - max (μ.rowLen i) (υ.rowLen i - growthBackCarry μ υ lam (i + 1))
termination_by lam.colLen 0 - i

/-- The backward carry vanishes for all indices `i ≥ lam.colLen 0`. -/
theorem growthBackCarry_eq_zero_of_le (μ υ lam : YoungDiagram) {i : ℕ}
    (hi : lam.colLen 0 ≤ i) : growthBackCarry μ υ lam i = 0 := by
  rw [growthBackCarry]; split_ifs; rfl

/-- Uniform backward carry recurrence valid for all row indices `i : ℕ`. -/
theorem growthBackCarry_eq (μ υ lam : YoungDiagram) (i : ℕ) :
    growthBackCarry μ υ lam i =
      lam.rowLen i - max (μ.rowLen i) (υ.rowLen i - growthBackCarry μ υ lam (i + 1)) := by
  rw [growthBackCarry]; split_ifs with hi
  · rw [rowLen_eq_zero_of_colLen_le hi]; omega
  · rfl

/-- Under `lam.IsVerticalStrip μ`, every backward carry is at most `1`. -/
theorem growthBackCarry_le_one {μ lam : YoungDiagram} (υ : YoungDiagram)
    (hμ : lam.IsVerticalStrip μ) (i : ℕ) : growthBackCarry μ υ lam i ≤ 1 := by
  rw [growthBackCarry_eq]; have := hμ.rowLen_le_succ i; omega

/-- Under `lam.InterlacedBy υ`, the backward carry from row `i + 1` never exceeds `υ.rowLen i`. -/
theorem growthBackCarry_succ_le_rowLen (μ : YoungDiagram) {υ lam : YoungDiagram}
    (hυ : lam.InterlacedBy υ) (i : ℕ) : growthBackCarry μ υ lam (i + 1) ≤ υ.rowLen i := by
  rw [growthBackCarry_eq]; have := hυ.rowLen_succ_le i; omega

private lemma antitone_min_growthBackCarry {μ υ lam : YoungDiagram}
    (hμ : lam.IsVerticalStrip μ) (hυ : lam.InterlacedBy υ) :
    Antitone fun i ↦ min (μ.rowLen i) (υ.rowLen i - growthBackCarry μ υ lam (i + 1)) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rw [growthBackCarry_eq μ υ lam (i + 1)]
  have := hμ.rowLen_le (i + 1); have := hυ.rowLen_succ_le i
  have : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i); omega

/-- Local backward growth rule reconstructing `(ρ, m)` from `(μ, υ, lam)`. -/
noncomputable def growthBackward (μ υ lam : YoungDiagram) : YoungDiagram × ℕ := by
  classical
  exact (if h : lam.IsVerticalStrip μ ∧ lam.InterlacedBy υ then
      ofRowLensFin
        (fun i : Fin (μ.colLen 0) ↦
          min (μ.rowLen i) (υ.rowLen i - growthBackCarry μ υ lam (i + 1)))
        (fun i j hij ↦ antitone_min_growthBackCarry h.1 h.2 hij)
    else ⊥, growthBackCarry μ υ lam 0)

/-- The recovered cell entry of `YoungDiagram.growthBackward` is the row-`0` backward carry. -/
@[simp]
theorem snd_growthBackward (μ υ lam : YoungDiagram) :
    (growthBackward μ υ lam).2 = growthBackCarry μ υ lam 0 := by rfl

/-- Row lengths of `(growthBackward μ υ lam).1` under `lam.IsVerticalStrip μ` and
`lam.InterlacedBy υ`. -/
theorem rowLen_fst_growthBackward {μ υ lam : YoungDiagram}
    (hμ : lam.IsVerticalStrip μ) (hυ : lam.InterlacedBy υ) (i : ℕ) :
    (growthBackward μ υ lam).1.rowLen i =
      min (μ.rowLen i) (υ.rowLen i - growthBackCarry μ υ lam (i + 1)) := by
  have hcond : lam.IsVerticalStrip μ ∧ lam.InterlacedBy υ := ⟨hμ, hυ⟩
  rw [growthBackward]; dsimp only; split_ifs
  by_cases hi : i < μ.colLen 0
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · push Not at hi
    refine (rowLen_ofRowLensFin_eq_zero_of_le _ _ hi).trans ?_
    rw [rowLen_eq_zero_of_colLen_le hi]; omega

/-- Under `lam.IsVerticalStrip μ` and `lam.InterlacedBy υ`, `μ` is interlaced by
`(growthBackward μ υ lam).1`. -/
theorem interlacedBy_fst_growthBackward {μ υ lam : YoungDiagram}
    (hμ : lam.IsVerticalStrip μ) (hυ : lam.InterlacedBy υ) :
    μ.InterlacedBy (growthBackward μ υ lam).1 := by
  rw [interlacedBy_iff]; intro i
  rw [rowLen_fst_growthBackward hμ hυ i, growthBackCarry_eq μ υ lam (i + 1)]
  have := hμ.rowLen_le (i + 1); have := hυ.rowLen_succ_le i
  have : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i); omega

/-- Under `lam.IsVerticalStrip μ` and `lam.InterlacedBy υ`, `υ` is a vertical strip over
`(growthBackward μ υ lam).1`. -/
theorem isVerticalStrip_fst_growthBackward {μ υ lam : YoungDiagram}
    (hμ : lam.IsVerticalStrip μ) (hυ : lam.InterlacedBy υ) :
    υ.IsVerticalStrip (growthBackward μ υ lam).1 := by
  rw [isVerticalStrip_iff]; intro i
  rw [rowLen_fst_growthBackward hμ hυ i]
  have := growthBackCarry_le_one υ hμ (i + 1)
  have := hυ.rowLen_le i; have := hμ.rowLen_le_succ i; omega

/-- Under `lam.IsVerticalStrip μ`, `(growthBackward μ υ lam).2 ≤ 1`. -/
theorem snd_growthBackward_le_one {μ lam : YoungDiagram} (υ : YoungDiagram)
    (hμ : lam.IsVerticalStrip μ) : (growthBackward μ υ lam).2 ≤ 1 :=
  growthBackCarry_le_one υ hμ 0

/-- Left-inverse law: `growthBackward` recovers `(ρ, m)` from `growthForward ρ μ υ m`. -/
theorem growthBackward_growthForward {ρ μ υ : YoungDiagram} {m : ℕ}
    (hμ : μ.InterlacedBy ρ) (hυ : υ.IsVerticalStrip ρ) (hm : m ≤ 1) :
    growthBackward μ υ (growthForward ρ μ υ m) = (ρ, m) := by
  let lam := growthForward ρ μ υ m
  have hlam_vs := isVerticalStrip_growthForward hμ hυ hm
  have hlam_int := interlacedBy_growthForward m hμ hυ
  let N := max (lam.colLen 0) (υ.colLen 0) + 1
  have hcarry_eq : ∀ i : ℕ, growthBackCarry μ υ lam i = growthCarry ρ μ υ m i := by
    have hge : ∀ i : ℕ, N ≤ i → growthBackCarry μ υ lam i = growthCarry ρ μ υ m i := fun i hi ↦ by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [growthBackCarry_eq_zero_of_le μ υ lam (by omega),
        growthCarry_eq_zero_of_colLen_le ρ μ υ m (by omega)]
    have hdown : ∀ k i : ℕ, N - i ≤ k → growthBackCarry μ υ lam i = growthCarry ρ μ υ m i := by
      intro k; induction k with
      | zero => exact fun i hi ↦ hge i (by omega)
      | succ k ih =>
        intro i hi
        by_cases hNi : N ≤ i
        · exact hge i hNi
        · rw [growthBackCarry_eq, ih (i + 1) (by omega), rowLen_growthForward υ m hμ i,
            growthCarry_succ]
          have := hμ.rowLen_le i; have ⟨_, _⟩ := isVerticalStrip_iff.mp hυ i
          have := growthCarry_le_one (μ := μ) hυ hm i; omega
    exact fun i ↦ hdown (N - i) i le_rfl
  have hfst : (growthBackward μ υ lam).1 = ρ := by
    apply rowLen_injective; ext i
    rw [rowLen_fst_growthBackward hlam_vs hlam_int i, hcarry_eq (i + 1), growthCarry_succ]
    have := hμ.rowLen_le i; have ⟨_, _⟩ := isVerticalStrip_iff.mp hυ i
    have := growthCarry_le_one (μ := μ) hυ hm i; omega
  exact Prod.ext hfst (by rw [snd_growthBackward, hcarry_eq 0, growthCarry_zero])

/-- Right-inverse law: `growthForward` applied to `growthBackward μ υ lam` recovers `lam`. -/
theorem growthForward_growthBackward {μ υ lam : YoungDiagram}
    (hμ : lam.IsVerticalStrip μ) (hυ : lam.InterlacedBy υ) :
    growthForward (growthBackward μ υ lam).1 μ υ (growthBackward μ υ lam).2 = lam := by
  let ρ := (growthBackward μ υ lam).1
  let m := (growthBackward μ υ lam).2
  have hρ_int := interlacedBy_fst_growthBackward hμ hυ
  have hcarry_eq : ∀ i : ℕ, growthCarry ρ μ υ m i = growthBackCarry μ υ lam i := by
    intro i; induction i with
    | zero => rfl
    | succ i ih =>
      rw [growthCarry_succ, ih]
      change min (μ.rowLen i + growthBackCarry μ υ lam i) (υ.rowLen i) -
          (growthBackward μ υ lam).1.rowLen i = growthBackCarry μ υ lam (i + 1)
      rw [rowLen_fst_growthBackward hμ hυ i, growthBackCarry_eq μ υ lam i]
      have ⟨_, _⟩ := isVerticalStrip_iff.mp hμ i; have := hυ.rowLen_le i
      have := growthBackCarry_le_one υ hμ (i + 1)
      have := growthBackCarry_succ_le_rowLen μ hυ i; omega
  apply rowLen_injective; ext i
  rw [rowLen_growthForward υ m hρ_int i, hcarry_eq i, growthBackCarry_eq μ υ lam i]
  have ⟨_, _⟩ := isVerticalStrip_iff.mp hμ i; have := hυ.rowLen_le i
  have := growthBackCarry_le_one υ hμ (i + 1)
  have := growthBackCarry_succ_le_rowLen μ hυ i; omega

/-- Krattenthaler's local growth bijection between valid south-west data `(ρ, m)` and valid
north-east corners `lam` for fixed `(μ, υ)`. -/
noncomputable def growthLocalEquiv (μ υ : YoungDiagram) :
    {p : YoungDiagram × ℕ // μ.InterlacedBy p.1 ∧ υ.IsVerticalStrip p.1 ∧ p.2 ≤ 1} ≃
      {lam : YoungDiagram // lam.IsVerticalStrip μ ∧ lam.InterlacedBy υ} where
  toFun p := ⟨growthForward p.1.1 μ υ p.1.2,
    isVerticalStrip_growthForward p.2.1 p.2.2.1 p.2.2.2,
    interlacedBy_growthForward p.1.2 p.2.1 p.2.2.1⟩
  invFun lam := ⟨growthBackward μ υ lam.1,
    interlacedBy_fst_growthBackward lam.2.1 lam.2.2,
    isVerticalStrip_fst_growthBackward lam.2.1 lam.2.2,
    snd_growthBackward_le_one υ lam.2.1⟩
  left_inv p := Subtype.ext (growthBackward_growthForward p.2.1 p.2.2.1 p.2.2.2)
  right_inv lam := Subtype.ext (growthForward_growthBackward lam.2.1 lam.2.2)

/-- Underlying diagram of `YoungDiagram.growthLocalEquiv`. -/
@[simp]
theorem growthLocalEquiv_apply_coe (μ υ : YoungDiagram)
    (p : {p : YoungDiagram × ℕ // μ.InterlacedBy p.1 ∧ υ.IsVerticalStrip p.1 ∧ p.2 ≤ 1}) :
    (growthLocalEquiv μ υ p : YoungDiagram) = growthForward p.1.1 μ υ p.1.2 := by rfl

/-- Underlying `(ρ, m)` pair of `(YoungDiagram.growthLocalEquiv μ υ).symm`. -/
@[simp]
theorem growthLocalEquiv_symm_apply_coe (μ υ : YoungDiagram)
    (lam : {lam : YoungDiagram // lam.IsVerticalStrip μ ∧ lam.InterlacedBy υ}) :
    ((growthLocalEquiv μ υ).symm lam : YoungDiagram × ℕ) = growthBackward μ υ lam.1 := by rfl

end LocalBackwardRule

end YoungDiagram
