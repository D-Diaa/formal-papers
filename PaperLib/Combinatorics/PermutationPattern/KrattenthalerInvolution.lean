module

public import PaperLib.Combinatorics.PermutationPattern.FerrersWilf

import PaperLib.Combinatorics.PermutationPattern.SchenstedDecreasing
import TauCeti.Combinatorics.Young.Addable
import TauCeti.Combinatorics.Young.LongestSubsequence
import TauCeti.Combinatorics.Young.Schensted.Shape

/-!
# Krattenthaler's Ferrers-Board Chain-Transpose Involution

Krattenthaler's chain-transpose involution on board transversals of Ferrers boards via
one-dimensional oscillating tableaux along the Northeast boundary, under standard Lean axioms.

Given a Ferrers board `F : α → β → Prop` on linearly ordered types and finite subsets
`s : Finset α`, `t : Finset β`, each board transversal `f : s ≃ t` is encoded by an
oscillating sequence of Young diagrams along the Northeast staircase boundary of `F`, with
Schensted row insertion at horizontal steps and append/deletion of the row-maximal label at
vertical steps. Transposing every Young diagram in the oscillating path produces an involutive
bijection `FerrersBoard.chainTransposeEquiv` on board transversals of `F` that exchanges
`FerrersBoard.AvoidsIncreasingChain d` (controlled by first-row lengths via Schensted's
increasing-subsequence theorem) with `FerrersBoard.AvoidsDecreasingInBoard F d` (controlled by
first-column lengths via Schensted's decreasing-subsequence theorem).

## Main declarations

- `FerrersBoard.AvoidsIncreasingChain`, `FerrersBoard.avoidsIncreasingChain_def`,
  `FerrersBoard.avoidsIncreasingChain_iff`: avoidance of length-`d` strictly increasing chains.
- `FerrersBoard.AvoidsDecreasingInBoard`, `FerrersBoard.avoidsDecreasingInBoard_def`,
  `FerrersBoard.avoidsDecreasingInBoard_iff`: avoidance of length-`d` strictly decreasing chains
  whose upper-right bounding cell lies in `F`.
- `FerrersBoard.avoidsIncreasingChain_two_iff`,
  `FerrersBoard.avoidsDecreasingInBoard_two_iff`: identification of the `d = 2` chain-avoidance
  predicates with `Avoids12Transversal` and `Avoids21InBoard`.
- `FerrersBoard.chainTransposeEquiv`, `FerrersBoard.chainTransposeEquiv_involutive`,
  `FerrersBoard.chainTransposeEquiv_symm`: Krattenthaler's chain-transpose involution on board
  transversals of `F`.
- `FerrersBoard.avoidsDecreasingInBoard_chainTransposeEquiv_iff`,
  `FerrersBoard.avoidsIncreasingChain_chainTransposeEquiv_iff`: chain-avoidance duality under
  `chainTransposeEquiv`.
- `FerrersBoard.avoidsIncreasingEquivAvoidsDecreasing`,
  `FerrersBoard.avoidsIncreasingEquivAvoidsDecreasing_apply`,
  `FerrersBoard.avoidsIncreasingEquivAvoidsDecreasing_symm_apply`: canonical bijection between
  increasing-chain-avoiding and decreasing-in-board-avoiding transversals of `F`.
- `FerrersBoard.chainTransposeEquiv_witness_fin3`: concrete `Fin 3 × Fin 3` witness on the
  non-full Ferrers board `i.val + j.val ≤ 3`.

## References

* C. Krattenthaler, *Growth diagrams, increasing and decreasing chains in fillings of Ferrers
  shapes*, Adv. in Appl. Math. 37 (2006), 404–431.
* J. Backelin, J. West, and G. Xin, *Wilf-equivalence for singleton classes*, Adv. in Appl.
  Math. 38 (2007), 133–148.
-/

public section

namespace FerrersBoard

section Definitions

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A bijection `f : s ≃ t` avoids increasing chains of length `d` when there is no strictly
increasing map `g : Fin d ↪o s` along which `f ∘ g` is strictly increasing. -/
def AvoidsIncreasingChain (d : ℕ) {s : Finset α} {t : Finset β} (f : s ≃ t) : Prop :=
  ¬ ∃ g : Fin d ↪o s, StrictMono (fun k ↦ f (g k))

theorem avoidsIncreasingChain_def (d : ℕ) {s : Finset α} {t : Finset β} (f : s ≃ t) :
    AvoidsIncreasingChain d f ↔ ¬ ∃ g : Fin d ↪o s, StrictMono (fun k ↦ f (g k)) := Iff.rfl

@[simp, grind =] theorem avoidsIncreasingChain_iff (d : ℕ) {s : Finset α} {t : Finset β}
    (f : s ≃ t) :
    AvoidsIncreasingChain d f ↔ ¬ ∃ g : Fin d ↪o s, StrictMono (fun k ↦ f (g k)) := Iff.rfl

/-- A bijection `f : s ≃ t` avoids decreasing chains of length `d` inside `F` when there is no
`g : Fin d ↪o s` with `f ∘ g` strictly decreasing whose upper-right bounding cell
`(g (d - 1), f (g 0))` lies in `F`. -/
def AvoidsDecreasingInBoard (F : α → β → Prop) (d : ℕ) {s : Finset α} {t : Finset β}
    (f : s ≃ t) : Prop :=
  ¬ ∃ g : Fin d ↪o s, StrictAnti (fun k ↦ f (g k)) ∧
    ∀ h : 0 < d, F (g ⟨d - 1, by omega⟩).1 (f (g ⟨0, h⟩)).1

theorem avoidsDecreasingInBoard_def (F : α → β → Prop) (d : ℕ) {s : Finset α} {t : Finset β}
    (f : s ≃ t) :
    AvoidsDecreasingInBoard F d f ↔
      ¬ ∃ g : Fin d ↪o s, StrictAnti (fun k ↦ f (g k)) ∧
        ∀ h : 0 < d, F (g ⟨d - 1, by omega⟩).1 (f (g ⟨0, h⟩)).1 := Iff.rfl

@[simp, grind =] theorem avoidsDecreasingInBoard_iff (F : α → β → Prop) (d : ℕ)
    {s : Finset α} {t : Finset β} (f : s ≃ t) :
    AvoidsDecreasingInBoard F d f ↔
      ¬ ∃ g : Fin d ↪o s, StrictAnti (fun k ↦ f (g k)) ∧
        ∀ h : 0 < d, F (g ⟨d - 1, by omega⟩).1 (f (g ⟨0, h⟩)).1 := Iff.rfl

/-- Length-`2` increasing-chain avoidance coincides with `Avoids12Transversal`. -/
theorem avoidsIncreasingChain_two_iff {s : Finset α} {t : Finset β} (f : s ≃ t) :
    AvoidsIncreasingChain 2 f ↔ Avoids12Transversal f := by
  rw [avoidsIncreasingChain_def, avoids12Transversal_def]
  refine ⟨fun h x y hxy ↦ ?_, fun h ⟨g, hg⟩ ↦
    (h (g 0) (g 1) (g.strictMono (by decide))).asymm (hg (by decide))⟩
  by_contra hle
  have hfx : f x < f y := lt_of_le_of_ne (not_lt.mp hle) (fun heq ↦ hxy.ne (f.injective heq))
  let g : Fin 2 ↪o s := OrderEmbedding.ofStrictMono (fun k ↦ if k.val = 0 then x else y)
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
  exact h ⟨g, fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [g]⟩

/-- Length-`2` decreasing-chain-in-board avoidance coincides with `Avoids21InBoard`. -/
theorem avoidsDecreasingInBoard_two_iff (F : α → β → Prop) {s : Finset α} {t : Finset β}
    (f : s ≃ t) :
    AvoidsDecreasingInBoard F 2 f ↔ Avoids21InBoard F f := by
  rw [avoidsDecreasingInBoard_def, avoids21InBoard_def]
  refine ⟨fun h x y hxy hfy hFyx ↦ ?_, fun h ⟨g, hg, hFb⟩ ↦
    h (g 0) (g 1) (g.strictMono (by decide)) (hg (by decide)) (hFb (by decide))⟩
  let g : Fin 2 ↪o s := OrderEmbedding.ofStrictMono (fun k ↦ if k.val = 0 then x else y)
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
  exact h ⟨g, fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [g], fun _ ↦ hFyx⟩

end Definitions

section OscillatingBijection

open TauCeti
open scoped List

private lemma rowLen_tableauShape {α : Type*} [Preorder α] (P : List (List α))
    (hP : P.IsTableauRows) (j : ℕ) :
    (List.tableauShape P hP).rowLen j = (P.getD j []).length := by
  rw [← YoungDiagram.getD_rowLens, List.rowLens_tableauShape]
  induction P generalizing j with
  | nil => simp
  | cons r rs ih =>
    cases j with
    | zero => simp
    | succ j =>
      simpa only [List.map_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_succ] using
        ih hP.tail j

private lemma colLen_zero_tableauShape {α : Type*} [Preorder α] (P : List (List α))
    (hP : P.IsTableauRows) : (List.tableauShape P hP).colLen 0 = P.length := by
  have hiff : ∀ i, i < (List.tableauShape P hP).colLen 0 ↔ i < P.length := fun i ↦ by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_tableauShape]
    refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hge; rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hpos; simp at hpos
    · rw [List.getD_eq_getElem _ _ hlt, List.length_pos_iff]
      exact fun heq ↦ hP.nil_notMem (heq ▸ List.getElem_mem hlt)
  exact le_antisymm (not_lt.mp fun h ↦ lt_irrefl _ ((hiff _).mp h))
    (not_lt.mp fun h ↦ lt_irrefl _ ((hiff _).mpr h))

private lemma eq_nil_of_tableauShape_eq_bot {α : Type*} [Preorder α] {P : List (List α)}
    (hP : P.IsTableauRows) (hbot : List.tableauShape P hP = ⊥) : P = [] := by
  cases P with
  | nil => rfl
  | cons row rows =>
    have h0 := congrArg (fun μ : YoungDiagram ↦ μ.rowLen 0) hbot
    rw [rowLen_tableauShape] at h0
    simp only [List.getD_cons_zero, YoungDiagram.rowLen_bot, List.length_eq_zero_iff] at h0
    exact absurd (h0 ▸ List.mem_cons_self) hP.nil_notMem

private lemma tableauShape_rowInsert {α : Type*} [LinearOrder α] (x : α) (P : List (List α))
    (hP : P.IsTableauRows) :
    let μ := List.tableauShape P hP; let k := rowInsertIndex x P
    μ.IsAddable (k, μ.rowLen k) ∧
      List.tableauShape (rowInsert x P) (hP.rowInsert x) = μ.addCell (k, μ.rowLen k) := by
  dsimp only
  have hc : (List.tableauShape P hP).IsAddable
      (rowInsertIndex x P, (List.tableauShape P hP).rowLen (rowInsertIndex x P)) := by
    rw [YoungDiagram.isAddable_iff_rowLen]
    refine ⟨rfl, fun i' hk' ↦ ?_⟩
    rw [rowLen_tableauShape, rowLen_tableauShape, hk']
    exact length_getD_succ_lt_of_rowInsertIndex_eq_succ hP hk'
  refine ⟨hc, YoungDiagram.rowLen_injective <| funext fun j ↦ ?_⟩
  rw [rowLen_tableauShape, length_getD_rowInsert, ← rowLen_tableauShape P hP, hc.rowLen_addCell]
  dsimp only; split_ifs <;> omega

private lemma tableauShape_appendToRow {α : Type*} [Preorder α] (a : α) {s : ℕ}
    {P : List (List α)} (hP : P.IsTableauRows) (hs : s ≤ P.length)
    (hApp : (appendToRow a s P).IsTableauRows) :
    let μ := List.tableauShape P hP
    μ.IsAddable (s, μ.rowLen s) ∧
      List.tableauShape (appendToRow a s P) hApp = μ.addCell (s, μ.rowLen s) := by
  dsimp only
  have hc : (List.tableauShape P hP).IsAddable (s, (List.tableauShape P hP).rowLen s) := by
    rw [YoungDiagram.isAddable_iff_rowLen]
    refine ⟨rfl, fun i' hs' ↦ ?_⟩
    have hle := hApp.length_getD_succ_le i'
    rw [← hs', getD_appendToRow a hs s, getD_appendToRow a hs i'] at hle
    simp only [↓reduceIte, show i' ≠ s by omega,
      List.length_append, List.length_singleton] at hle
    rw [rowLen_tableauShape, rowLen_tableauShape]; omega
  refine ⟨hc, YoungDiagram.rowLen_injective <| funext fun j ↦ ?_⟩
  rw [rowLen_tableauShape, getD_appendToRow a hs j, hc.rowLen_addCell]
  dsimp only; split_ifs with h1 h2
  · subst h1; simp [rowLen_tableauShape]
  · omega
  · omega
  · rw [rowLen_tableauShape]

private lemma exists_robinsonSchensted_fst_eq_appendToRow {α : Type*} [LinearOrder α]
    {w : List α} {a : α} (hw : w.Nodup) (ha : a ∈ w) (hle : ∀ y ∈ w, y ≤ a) :
    ∃ s ≤ (robinsonSchensted (w.filter (fun y ↦ decide (y < a)))).1.length,
      (robinsonSchensted w).1 =
        appendToRow a s (robinsonSchensted (w.filter (fun y ↦ decide (y < a)))).1 := by
  induction w using List.reverseRecOn with
  | nil => cases ha
  | append_singleton u x ih =>
    rw [List.nodup_append] at hw
    by_cases hxa : x = a
    · subst hxa
      have hlt_u : ∀ y ∈ u, y < x := fun y hy ↦
        lt_of_le_of_ne (hle y (List.mem_append_left _ hy))
          (fun heq ↦ hw.2.2 y hy x List.mem_cons_self heq)
      have hfilt : (u ++ [x]).filter (fun y ↦ decide (y < x)) = u := by
        rw [List.filter_append, List.filter_eq_self.mpr (fun y hy ↦ decide_eq_true (hlt_u y hy))]
        simp
      rw [hfilt, robinsonSchensted_append_singleton, rowInsert_of_forall_le]
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · intro z hz
        have hmem : z ∈ (robinsonSchensted u).1.flatten := by
          cases hP : (robinsonSchensted u).1 with
          | nil => rw [hP] at hz; cases hz
          | cons r rs => rw [hP] at hz; exact List.mem_flatten.mpr ⟨r, List.mem_cons_self, hz⟩
        exact (hlt_u z ((flatten_robinsonSchensted_fst_perm u).subset hmem)).le
    · have hxa_lt : x < a := lt_of_le_of_ne (hle x (by simp)) hxa
      have ha_u : a ∈ u := (List.mem_append.mp ha).resolve_right fun hx ↦
        hxa (List.mem_singleton.mp hx).symm
      obtain ⟨s, hs, heq⟩ := ih hw.1 ha_u (fun y hy ↦ hle y (List.mem_append_left _ hy))
      have hfilt : (u ++ [x]).filter (fun y ↦ decide (y < a)) =
          u.filter (fun y ↦ decide (y < a)) ++ [x] := by simp [List.filter_append, hxa_lt]
      let P₀ := (robinsonSchensted (u.filter (fun y ↦ decide (y < a)))).1
      have hP₀_lt : ∀ z ∈ P₀.flatten, z < a := fun z hz ↦ by
        simpa using (List.mem_filter.mp ((flatten_robinsonSchensted_fst_perm _).subset hz)).2
      rw [hfilt, robinsonSchensted_append_singleton, robinsonSchensted_append_singleton, heq,
        rowInsert_appendToRow hxa_lt hP₀_lt]
      exact ⟨_, le_length_rowInsert x hs, rfl⟩

private lemma getLast_row_unique {α : Type*} {P : List (List α)} (hNodup : P.flatten.Nodup)
    {a : α} {k₁ k₂ : ℕ} (h₁ : (P.getD k₁ []).getLast? = some a)
    (h₂ : (P.getD k₂ []).getLast? = some a) : k₁ = k₂ := by
  have hlt₁ : k₁ < P.length := by
    by_contra hge; rw [List.getD_eq_default _ _ (not_lt.mp hge)] at h₁; simp at h₁
  have hlt₂ : k₂ < P.length := by
    by_contra hge; rw [List.getD_eq_default _ _ (not_lt.mp hge)] at h₂; simp at h₂
  rw [List.getD_eq_getElem _ _ hlt₁] at h₁; rw [List.getD_eq_getElem _ _ hlt₂] at h₂
  have hpw := (List.nodup_flatten.mp hNodup).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (List.pairwise_iff_getElem.mp hpw k₁ k₂ hlt₁ hlt₂ hlt)
      (List.mem_of_getLast? h₁) (List.mem_of_getLast? h₂)
  · exact (List.pairwise_iff_getElem.mp hpw k₂ k₁ hlt₂ hlt₁ hgt)
      (List.mem_of_getLast? h₂) (List.mem_of_getLast? h₁)

private lemma take_finRange_succ {r i : ℕ} (hi : i < r) :
    (List.finRange r).take (i + 1) = (List.finRange r).take i ++ [⟨i, hi⟩] := by
  rw [List.take_add_one]
  have hget : (List.finRange r)[i]? = some ⟨i, hi⟩ := by
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_finRange]; rfl
  simp [hget]

private lemma drop_finRange_succ {r i : ℕ} (hi : i < r) :
    (List.finRange r).drop i = ⟨i, hi⟩ :: (List.finRange r).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_finRange]; rfl

private lemma mem_take_finRange {r i : ℕ} {k : Fin r} :
    k ∈ (List.finRange r).take i ↔ k.val < i := by
  rw [List.mem_take_iff_getElem]
  simp only [List.length_finRange, List.getElem_finRange]
  exact ⟨fun ⟨n, hn, heq⟩ ↦ (congrArg Fin.val heq) ▸ (lt_min_iff.mp hn).1,
    fun hk ↦ ⟨k.val, lt_min hk k.isLt, Fin.ext rfl⟩⟩

private def capFloor {r : ℕ} (c : Fin r → ℕ) (i : ℕ) : ℕ :=
  if h : i < r then c ⟨i, h⟩ else 0

private def stairPos {r : ℕ} (c : Fin r → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, r)
  | t + 1 =>
    let p := stairPos c t
    if capFloor c p.1 < p.2 then (p.1, p.2 - 1) else (p.1 + 1, p.2)

private lemma stairPos_spec {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c) (hle : ∀ i, c i ≤ r) :
    ∀ t ≤ 2 * r,
      let p := stairPos c t
      p.1 ≤ r ∧ p.2 ≤ r ∧ capFloor c p.1 ≤ p.2 ∧ (r - p.1) + p.2 = 2 * r - t ∧
        (∀ i : Fin r, i.val + 1 = p.1 → p.2 ≤ c i) := by
  intro t; induction t with
  | zero =>
    intro _; dsimp [stairPos, capFloor]
    refine ⟨Nat.zero_le r, le_rfl, ?_, by omega, by simp⟩
    split_ifs with h <;> [exact hle ⟨0, h⟩; exact Nat.zero_le r]
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2, hcf, hsum, hprev⟩ := ih (by omega)
    dsimp only [stairPos]; set p := stairPos c t
    split_ifs with hcol
    · dsimp only
      exact ⟨h1, by omega, by omega, by omega,
        fun i hi ↦ (Nat.sub_le _ _).trans (hprev i hi)⟩
    · dsimp only
      have hp_eq : p.2 = capFloor c p.1 := le_antisymm (not_lt.mp hcol) hcf
      have hp1_lt : p.1 < r := by
        by_contra hge
        have hcf0 : capFloor c p.1 = 0 := by simp [capFloor, le_antisymm h1 (not_lt.mp hge)]
        omega
      have hcap_eq : p.2 = c ⟨p.1, hp1_lt⟩ := by simpa [capFloor, hp1_lt] using hp_eq
      refine ⟨by omega, h2, ?_, by omega, fun i hi ↦ ?_⟩
      · dsimp [capFloor]; split_ifs with hnext
        · rw [hcap_eq]; exact hc (Fin.mk_le_mk.mpr (Nat.le_succ p.1))
        · exact Nat.zero_le _
      · change i.val + 1 = p.1 + 1 at hi
        rw [show i = ⟨p.1, hp1_lt⟩ from Fin.ext (Nat.add_right_cancel hi), hcap_eq]

private lemma stairPos_end {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c) (hle : ∀ i, c i ≤ r) :
    stairPos c (2 * r) = (r, 0) := by
  obtain ⟨h1, _, _, hsum, _⟩ := stairPos_spec hc hle (2 * r) le_rfl
  ext <;> dsimp <;> omega

private lemma stairPos_snd_eq_zero_of_le {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c)
    (hle : ∀ i, c i ≤ r) {t : ℕ} (ht : 2 * r ≤ t) : (stairPos c t).2 = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp [stairPos_end hc hle]
  | succ d ih => simp [stairPos, ih (Nat.le_add_right _ _)]

private def StepRel {r : ℕ} (c : Fin r → ℕ) (t : ℕ) (μ ν : YoungDiagram) : Prop :=
  if capFloor c (stairPos c t).1 < (stairPos c t).2 then
    ∃ cell, ν.IsAddable cell ∧ μ = ν.addCell cell
  else
    ∃ cell, μ.IsAddable cell ∧ ν = μ.addCell cell

private def IsOscPath {r : ℕ} (c : Fin r → ℕ) (γ : ℕ → YoungDiagram) : Prop :=
  γ 0 = ⊥ ∧ (∀ t, 2 * r ≤ t → γ t = ⊥) ∧ ∀ t < 2 * r, StepRel c t (γ t) (γ (t + 1))

private lemma bot_transpose_eq : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp

private lemma isOscPath_transpose {r : ℕ} {c : Fin r → ℕ} {γ : ℕ → YoungDiagram}
    (hγ : IsOscPath c γ) : IsOscPath c (fun t ↦ (γ t).transpose) := by
  refine ⟨by dsimp; rw [hγ.1, bot_transpose_eq],
    fun t ht ↦ by dsimp; rw [hγ.2.1 t ht, bot_transpose_eq], fun t ht ↦ ?_⟩
  have hstep := hγ.2.2 t ht
  dsimp only [StepRel] at hstep ⊢
  split_ifs at hstep ⊢ <;> rcases hstep with ⟨cell, hc, heq⟩ <;>
    exact ⟨cell.swap, YoungDiagram.isAddable_transpose.mpr (by simpa using hc),
      by rw [heq, YoungDiagram.addCell_transpose, Prod.swap_swap]⟩

private def transposeOscEquiv {r : ℕ} (c : Fin r → ℕ) :
    {γ : ℕ → YoungDiagram // IsOscPath c γ} ≃ {γ : ℕ → YoungDiagram // IsOscPath c γ} where
  toFun γ := ⟨fun t ↦ (γ.1 t).transpose, isOscPath_transpose γ.2⟩
  invFun γ := ⟨fun t ↦ (γ.1 t).transpose, isOscPath_transpose γ.2⟩
  left_inv γ := Subtype.ext <| funext fun t ↦ YoungDiagram.transpose_transpose (γ.1 t)
  right_inv γ := Subtype.ext <| funext fun t ↦ YoungDiagram.transpose_transpose (γ.1 t)

@[simp] private lemma transposeOscEquiv_involutive {r : ℕ} (c : Fin r → ℕ)
    (γ : {γ : ℕ → YoungDiagram // IsOscPath c γ}) :
    transposeOscEquiv c (transposeOscEquiv c γ) = γ :=
  (transposeOscEquiv c).left_inv γ

private def scanWord {r : ℕ} (f : Fin r → Fin r) (i m : ℕ) : List (Fin r) :=
  (((List.finRange r).take i).map f).filter (fun y ↦ decide (y.val < m))

private lemma nodup_scanWord {r : ℕ} (f : Equiv.Perm (Fin r)) (i m : ℕ) :
    (scanWord f i m).Nodup :=
  (((List.nodup_finRange r).sublist (List.take_sublist _ _)).map f.injective).filter _

private def fwdTab {r : ℕ} (c : Fin r → ℕ) (f : Fin r → Fin r) (t : ℕ) : List (List (Fin r)) :=
  (robinsonSchensted (scanWord f (stairPos c t).1 (stairPos c t).2)).1

private lemma isTableauRows_fwdTab {r : ℕ} (c : Fin r → ℕ) (f : Fin r → Fin r) (t : ℕ) :
    (fwdTab c f t).IsTableauRows :=
  isTableauRows_robinsonSchensted_fst _

private lemma fwdTab_colStep {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c) (hle : ∀ i, c i ≤ r)
    (f : {f : Equiv.Perm (Fin r) // ∀ i, (f i).val < c i}) {t : ℕ} (ht : t < 2 * r)
    (hcol : capFloor c (stairPos c t).1 < (stairPos c t).2) :
    ∃ (hm : (stairPos c t).2 - 1 < r) (s : ℕ), s ≤ (fwdTab c f.1 (t + 1)).length ∧
      fwdTab c f.1 t = appendToRow ⟨(stairPos c t).2 - 1, hm⟩ s (fwdTab c f.1 (t + 1)) ∧
      stairPos c (t + 1) = ((stairPos c t).1, (stairPos c t).2 - 1) := by
  obtain ⟨_, h2, hcf, _, _⟩ := stairPos_spec hc hle t ht.le
  set i := (stairPos c t).1; set m := (stairPos c t).2; set m' := m - 1
  have hm_eq : m = m' + 1 := by omega
  have hm'_lt : m' < r := by omega
  have hcf_le : capFloor c i ≤ m' := by omega
  have hnext : stairPos c (t + 1) = (i, m') := by simp [stairPos, i, m, m', hcol]
  let a : Fin r := ⟨m', hm'_lt⟩
  have ha_mem : a ∈ scanWord f.1 i m := by
    let kw := f.1.symm a
    have hkw_lt : kw.val < i := by
      by_contra hge
      have hcap : m' < c kw := by simpa [kw, a] using f.2 kw
      have hci : c kw ≤ capFloor c i := by
        dsimp [capFloor]; split_ifs with hi_lt
        · exact hc (Fin.mk_le_mk.mpr (not_lt.mp hge))
        · exact absurd ((not_lt.mp hge).trans_lt kw.isLt) hi_lt
      omega
    rw [scanWord, List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨kw, mem_take_finRange.mpr hkw_lt, f.1.apply_symm_apply a⟩,
      decide_eq_true (by simp [a, hm_eq])⟩
  have hle_a : ∀ y ∈ scanWord f.1 i m, y ≤ a := fun y hy ↦
    Fin.mk_le_mk.mpr (by have := of_decide_eq_true (List.mem_filter.mp hy).2; omega)
  have hfilt : (scanWord f.1 i m).filter (fun y ↦ decide (y < a)) = scanWord f.1 i m' := by
    dsimp [scanWord]; rw [List.filter_filter]
    congr 1; funext y; apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.lt_def, a]; omega
  obtain ⟨s, hs, happ⟩ :=
    exists_robinsonSchensted_fst_eq_appendToRow (nodup_scanWord f.1 i m) ha_mem hle_a
  rw [hfilt] at hs happ
  have hft1 : fwdTab c f.1 (t + 1) = (robinsonSchensted (scanWord f.1 i m')).1 := by
    rw [fwdTab, hnext]
  exact ⟨hm'_lt, s, hft1 ▸ hs, hft1 ▸ happ, hnext⟩

private lemma fwdTab_rowStep {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c) (hle : ∀ i, c i ≤ r)
    (f : {f : Equiv.Perm (Fin r) // ∀ i, (f i).val < c i}) {t : ℕ} (ht : t < 2 * r)
    (hrow : ¬ capFloor c (stairPos c t).1 < (stairPos c t).2) :
    ∃ hi : (stairPos c t).1 < r,
      fwdTab c f.1 (t + 1) = rowInsert (f.1 ⟨(stairPos c t).1, hi⟩) (fwdTab c f.1 t) ∧
      stairPos c (t + 1) = ((stairPos c t).1 + 1, c ⟨(stairPos c t).1, hi⟩) := by
  obtain ⟨h1, _, hcf, _, _⟩ := stairPos_spec hc hle t ht.le
  set i := (stairPos c t).1; set m := (stairPos c t).2
  have hm_eq : m = capFloor c i := le_antisymm (not_lt.mp hrow) hcf
  have hi_lt : i < r := by
    by_contra hge
    have hcf0 : capFloor c i = 0 := by simp [capFloor, le_antisymm h1 (not_lt.mp hge)]
    omega
  have hm_cap : m = c ⟨i, hi_lt⟩ := by simpa [capFloor, hi_lt] using hm_eq
  have hnext : stairPos c (t + 1) = (i + 1, m) := by simp [stairPos, i, m, hrow]
  have hsw : scanWord f.1 (i + 1) m = scanWord f.1 i m ++ [f.1 ⟨i, hi_lt⟩] := by
    dsimp [scanWord]
    rw [take_finRange_succ hi_lt, List.map_append, List.map_singleton, List.filter_append]
    simp [hm_cap, f.2 ⟨i, hi_lt⟩]
  have hft1 : fwdTab c f.1 (t + 1) = rowInsert (f.1 ⟨i, hi_lt⟩) (fwdTab c f.1 t) := by
    rw [fwdTab, hnext, hsw, robinsonSchensted_append_singleton]; rfl
  exact ⟨hi_lt, hft1, hm_cap ▸ hnext⟩

private def fwdOsc {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c) (hle : ∀ i, c i ≤ r)
    (f : {f : Equiv.Perm (Fin r) // ∀ i, (f i).val < c i}) :
    {γ : ℕ → YoungDiagram // IsOscPath c γ} :=
  ⟨fun t ↦ List.tableauShape (fwdTab c f.1 t) (isTableauRows_fwdTab c f.1 t), by
    refine ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 : fwdTab c f.1 0 = [] := by simp [fwdTab, stairPos, scanWord]
      apply YoungDiagram.rowLen_injective; funext j; simp [rowLen_tableauShape, h0]
    · have ht0 : fwdTab c f.1 t = [] := by
        simp [fwdTab, stairPos_snd_eq_zero_of_le hc hle ht, scanWord]
      apply YoungDiagram.rowLen_injective; funext j; simp [rowLen_tableauShape, ht0]
    · dsimp only [StepRel]
      split_ifs with hcol
      · obtain ⟨hm, s, hs, happ, _⟩ := fwdTab_colStep hc hle f ht hcol
        have hApp : (appendToRow ⟨(stairPos c t).2 - 1, hm⟩ s
            (fwdTab c f.1 (t + 1))).IsTableauRows :=
          happ ▸ isTableauRows_fwdTab c f.1 t
        obtain ⟨hc_add, hsh⟩ := tableauShape_appendToRow ⟨(stairPos c t).2 - 1, hm⟩
          (isTableauRows_fwdTab c f.1 (t + 1)) hs hApp
        have heq0 : List.tableauShape (fwdTab c f.1 t) (isTableauRows_fwdTab c f.1 t) =
            List.tableauShape _ hApp := by
          apply YoungDiagram.rowLen_injective; funext j; simp [rowLen_tableauShape, happ]
        exact ⟨_, hc_add, heq0.trans hsh⟩
      · obtain ⟨hi, hins, _⟩ := fwdTab_rowStep hc hle f ht hcol
        let x := f.1 ⟨(stairPos c t).1, hi⟩
        obtain ⟨hc_add, hsh⟩ := tableauShape_rowInsert x (fwdTab c f.1 t)
          (isTableauRows_fwdTab c f.1 t)
        have heq1 : List.tableauShape (fwdTab c f.1 (t + 1))
              (isTableauRows_fwdTab c f.1 (t + 1)) =
            List.tableauShape (rowInsert x (fwdTab c f.1 t))
              ((isTableauRows_fwdTab c f.1 t).rowInsert x) := by
          apply YoungDiagram.rowLen_injective; funext j; simp [rowLen_tableauShape, hins, x]
        exact ⟨_, hc_add, heq1.trans hsh⟩⟩

private def diffRow (μ ν : YoungDiagram) : ℕ :=
  (List.range (max (μ.colLen 0) (ν.colLen 0) + 1)).findIdx
    (fun s ↦ decide (μ.rowLen s ≠ ν.rowLen s))

private lemma diffRow_addCell {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsAddable c) :
    diffRow μ (μ.addCell c) = c.1 ∧ diffRow (μ.addCell c) μ = c.1 := by
  have hc1 : c.1 < (List.range (max (μ.colLen 0) ((μ.addCell c).colLen 0) + 1)).length := by
    simp only [List.length_range]
    exact Nat.lt_succ_of_le (hc.fst_le_colLen_zero.trans (le_max_left _ _))
  have hc2 : c.1 < (List.range (max ((μ.addCell c).colLen 0) (μ.colLen 0) + 1)).length := by
    simp only [List.length_range]
    exact Nat.lt_succ_of_le (hc.fst_le_colLen_zero.trans (le_max_right _ _))
  refine ⟨(List.findIdx_eq hc1).mpr ⟨by simp [hc.rowLen_addCell], fun j hj ↦ ?_⟩,
    (List.findIdx_eq hc2).mpr ⟨by simp [hc.rowLen_addCell], fun j hj ↦ ?_⟩⟩ <;>
    simp [List.getElem_range, hc.rowLen_addCell, hj.ne']

private def bwdData {r : ℕ} (c : Fin r → ℕ) (γ : ℕ → YoungDiagram) :
    ℕ → List (List (Fin r)) × List (Fin r)
  | 0 => ([], [])
  | k + 1 =>
    let pv := bwdData c γ k
    let t := 2 * r - (k + 1)
    let s := diffRow (γ t) (γ (t + 1))
    if h : capFloor c (stairPos c t).1 < (stairPos c t).2 ∧ (stairPos c t).2 - 1 < r then
      (appendToRow ⟨(stairPos c t).2 - 1, h.2⟩ s pv.1, pv.2)
    else
      match reverseRowInsert s pv.1 with
      | (P', some x) => (P', x :: pv.2)
      | (P', none) => (P', pv.2)

private lemma bwdData_col {r : ℕ} (c : Fin r → ℕ) (γ : ℕ → YoungDiagram) {t : ℕ}
    (ht : t < 2 * r) (hcol : capFloor c (stairPos c t).1 < (stairPos c t).2)
    (hm : (stairPos c t).2 - 1 < r) :
    bwdData c γ (2 * r - t) =
      (appendToRow ⟨(stairPos c t).2 - 1, hm⟩ (diffRow (γ t) (γ (t + 1)))
        (bwdData c γ (2 * r - (t + 1))).1, (bwdData c γ (2 * r - (t + 1))).2) := by
  have hk : 2 * r - t = (2 * r - (t + 1)) + 1 := by omega
  have hsub : 2 * r - ((2 * r - (t + 1)) + 1) = t := by omega
  rw [hk]; dsimp only [bwdData]
  split_ifs with hc'
  · congr 1
    congr 1
    · ext; simp [hsub]
    · rw [hsub]
  · exfalso; apply hc'; rw [hsub]; exact ⟨hcol, hm⟩

private lemma bwdData_row {r : ℕ} (c : Fin r → ℕ) (γ : ℕ → YoungDiagram) {t : ℕ}
    (ht : t < 2 * r) (hrow : ¬ capFloor c (stairPos c t).1 < (stairPos c t).2) :
    bwdData c γ (2 * r - t) =
      match reverseRowInsert (diffRow (γ t) (γ (t + 1))) (bwdData c γ (2 * r - (t + 1))).1 with
      | (P', some x) => (P', x :: (bwdData c γ (2 * r - (t + 1))).2)
      | (P', none) => (P', (bwdData c γ (2 * r - (t + 1))).2) := by
  have hk : 2 * r - t = (2 * r - (t + 1)) + 1 := by omega
  have hsub : 2 * r - ((2 * r - (t + 1)) + 1) = t := by omega
  rw [hk]; dsimp only [bwdData]
  split_ifs with hc'
  · rw [hsub] at hc'; exact absurd hc'.1 hrow
  · rw [hsub]

private lemma perm_cons_filter_finRange {r m' : ℕ} (hm' : m' < r) :
    ((⟨m', hm'⟩ : Fin r) :: (List.finRange r).filter (fun y ↦ decide (y.val < m'))).Perm
      ((List.finRange r).filter (fun y ↦ decide (y.val < m' + 1))) := by
  refine (List.perm_ext_iff_of_nodup ?_ ((List.nodup_finRange r).filter _)).mpr fun y ↦ ?_
  · refine List.nodup_cons.mpr ⟨fun h ↦ ?_, (List.nodup_finRange r).filter _⟩
    simpa using (List.mem_filter.mp h).2
  · simp only [List.mem_cons, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      Fin.ext_iff]; omega

private lemma bwdData_spec {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c) (hle : ∀ i, c i ≤ r)
    {γ : ℕ → YoungDiagram} (hγ : IsOscPath c γ) :
    ∀ k ≤ 2 * r,
      let pv := bwdData c γ k; let p := stairPos c (2 * r - k)
      ∃ hTab : pv.1.IsTableauRows,
        List.tableauShape pv.1 hTab = γ (2 * r - k) ∧
        (pv.1.flatten ++ pv.2).Perm
          ((List.finRange r).filter (fun y ↦ decide (y.val < p.2))) ∧
        pv.2.length = r - p.1 ∧
        ∀ j (hj : j < pv.2.length) (hlt : p.1 + j < r),
          (pv.2[j]'hj).val < c ⟨p.1 + j, hlt⟩ := by
  intro k; induction k with
  | zero =>
    intro _; simp only [Nat.sub_zero, bwdData, stairPos_end hc hle]
    refine ⟨List.isTableauRows_nil, ?_, by simp, by simp,
      fun _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
    rw [hγ.2.1 (2 * r) le_rfl]
    exact YoungDiagram.rowLen_injective <| funext fun j ↦ by simp [rowLen_tableauShape]
  | succ k ih =>
    intro hk
    obtain ⟨hTab_p, hSh_p, hPerm_p, hLen_p, hCap_p⟩ := ih (by omega)
    set t := 2 * r - (k + 1)
    have ht_lt : t < 2 * r := by omega
    have hk_eq : k + 1 = 2 * r - t := by omega
    have hk_prev : k = 2 * r - (t + 1) := by omega
    have ht1 : 2 * r - k = t + 1 := by omega
    obtain ⟨h1, h2, hcf, _, _⟩ := stairPos_spec hc hle t ht_lt.le
    have hstep := hγ.2.2 t ht_lt; dsimp only [StepRel] at hstep
    set i := (stairPos c t).1; set m := (stairPos c t).2
    set pv := bwdData c γ k
    rw [hk_eq]
    by_cases hcol : capFloor c i < m
    · have hm'_lt : m - 1 < r := by omega
      rw [bwdData_col c γ ht_lt hcol hm'_lt, ← hk_prev]
      simp only [i, m, hcol, ↓reduceIte] at hstep
      rcases hstep with ⟨cell, hc_add, hγ_eq⟩
      have hs_eq : diffRow (γ t) (γ (t + 1)) = cell.1 := hγ_eq ▸ (diffRow_addCell hc_add).2
      rw [hs_eq]
      have hnext : stairPos c (2 * r - k) = (i, m - 1) := by rw [ht1]; simp [stairPos, i, m, hcol]
      let a : Fin r := ⟨m - 1, hm'_lt⟩
      have hprev_lt : ∀ z ∈ pv.1.flatten, z < a := fun z hz ↦ by
        have hmem := hPerm_p.subset (List.mem_append_left _ hz); rw [hnext] at hmem
        exact Fin.mk_lt_mk.mpr (of_decide_eq_true (List.mem_filter.mp hmem).2)
      have hs_sh : (List.tableauShape pv.1 hTab_p).IsAddable cell := by
        rw [hSh_p, ht1]; exact hc_add
      have hs_le : cell.1 ≤ pv.1.length := by
        rw [← colLen_zero_tableauShape pv.1 hTab_p]; exact hs_sh.fst_le_colLen_zero
      have hApp : (appendToRow a cell.1 pv.1).IsTableauRows :=
        hTab_p.appendToRow (fun z hz ↦ (hprev_lt z (by
          have hlt_s : cell.1 < pv.1.length := by
            by_contra hge; rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hz; simp at hz
          rw [List.getD_eq_getElem _ _ hlt_s] at hz
          exact List.mem_flatten.mpr ⟨_, List.getElem_mem hlt_s, hz⟩)).le)
          (fun i' hs' ↦ by
            have hlt_r := (YoungDiagram.isAddable_iff_rowLen.mp hs_sh).2 i' hs'
            rw [hs_sh.snd_eq_rowLen, rowLen_tableauShape, rowLen_tableauShape] at hlt_r
            refine ⟨hlt_r, hprev_lt _ ?_⟩
            have hi'_lt : i' < pv.1.length := by
              by_contra hge; rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hlt_r; simp at hlt_r
            exact List.mem_flatten.mpr ⟨pv.1.getD i' [],
              List.getD_eq_getElem _ [] hi'_lt ▸ List.getElem_mem hi'_lt,
              List.getElem_mem hlt_r⟩)
      have hsh := (tableauShape_appendToRow a hTab_p hs_le hApp).2
      have hcell_eq : (cell.1, (List.tableauShape pv.1 hTab_p).rowLen cell.1) = cell :=
        Prod.ext rfl (by rw [hSh_p, ht1]; exact hc_add.snd_eq_rowLen.symm)
      refine ⟨hApp, by rw [hsh, hcell_eq, hSh_p, ht1, hγ_eq], ?_, ?_, fun j hj hlt ↦ ?_⟩
      · have hp1 := (flatten_appendToRow_perm a cell.1 pv.1).append_right pv.2
        have hp2 : ((pv.1.flatten ++ [a]) ++ pv.2).Perm (a :: (pv.1.flatten ++ pv.2)) := by
          rw [List.append_assoc]; exact List.perm_middle
        have hp3 := hPerm_p; rw [hnext] at hp3
        have hm1 : (stairPos c t).2 = m - 1 + 1 := by omega
        dsimp only; conv_rhs => rw [hm1]
        exact hp1.trans (hp2.trans ((hp3.cons a).trans (perm_cons_filter_finRange hm'_lt)))
      · rw [hnext] at hLen_p; exact hLen_p
      · have hc' := hCap_p j hj (by rw [hnext]; exact hlt)
        have hfin : (⟨(stairPos c (2 * r - k)).1 + j, by rw [hnext]; exact hlt⟩ : Fin r) =
            ⟨i + j, hlt⟩ :=
          Fin.ext (by dsimp only; have h := congrArg Prod.fst hnext; dsimp at h; omega)
        rwa [hfin] at hc'
    · rw [bwdData_row c γ ht_lt hcol, ← hk_prev]
      simp only [i, m, hcol, ↓reduceIte] at hstep
      rcases hstep with ⟨cell, hc_add, hγ_eq⟩
      have hs_eq : diffRow (γ t) (γ (t + 1)) = cell.1 := hγ_eq ▸ (diffRow_addCell hc_add).1
      rw [hs_eq]
      have hm_eq : m = capFloor c i := le_antisymm (not_lt.mp hcol) hcf
      have hi_lt : i < r := by
        by_contra hge
        have hcf0 : capFloor c i = 0 := by simp [capFloor, le_antisymm h1 (not_lt.mp hge)]
        omega
      have hm_cap : m = c ⟨i, hi_lt⟩ := by simpa [capFloor, hi_lt] using hm_eq
      have hnext : stairPos c (2 * r - k) = (i + 1, m) := by rw [ht1]; simp [stairPos, i, m, hcol]
      have hs_lt : (pv.1.getD (cell.1 + 1) []).length < (pv.1.getD cell.1 []).length := by
        rw [← rowLen_tableauShape _ hTab_p, ← rowLen_tableauShape _ hTab_p,
          hSh_p, ht1, hγ_eq, hc_add.rowLen_addCell, hc_add.rowLen_addCell]
        have hanti := (γ t).rowLen_anti cell.1 (cell.1 + 1) (Nat.le_succ cell.1)
        split_ifs <;> omega
      obtain ⟨x, hret, hins, hidx⟩ := rowInsert_reverseRowInsert hTab_p hs_lt
      have hmatch : (match reverseRowInsert cell.1 pv.1 with
          | (P', some y) => (P', y :: pv.2)
          | (P', none) => (P', pv.2)) = ((reverseRowInsert cell.1 pv.1).1, x :: pv.2) := by
        cases hr : reverseRowInsert cell.1 pv.1 with | mk P' opt =>
        rw [hr] at hret; dsimp at hret; subst hret; rfl
      rw [hmatch]
      let Q := (reverseRowInsert cell.1 pv.1).1
      have hperm_ins : pv.1.flatten.Perm (x :: Q.flatten) := by
        rw [← hins]; exact flatten_rowInsert_perm x Q
      have hx_lt : x.val < c ⟨i, hi_lt⟩ := by
        have hmem := hPerm_p.subset (List.mem_append_left _
          (hperm_ins.symm.subset List.mem_cons_self))
        rw [hnext, hm_cap] at hmem
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
      refine ⟨hTab_p.reverseRowInsert hs_lt, YoungDiagram.rowLen_injective <| funext fun j ↦ ?_,
        ?_, ?_, fun j hj hlt ↦ ?_⟩
      · have hj := congrArg (fun μ : YoungDiagram ↦ μ.rowLen j) hSh_p
        rw [rowLen_tableauShape, ← hins, length_getD_rowInsert, hidx, ht1, hγ_eq,
          hc_add.rowLen_addCell] at hj
        dsimp only; rw [rowLen_tableauShape]; split_ifs at hj <;> omega
      · have hp3 := hPerm_p; rw [hnext] at hp3
        exact List.perm_middle.trans ((hperm_ins.symm.append_right pv.2).trans hp3)
      · rw [hnext] at hLen_p; dsimp at hLen_p ⊢; omega
      · cases j with
        | zero => simpa using hx_lt
        | succ j' =>
          have hj' : j' < pv.2.length := by simpa using hj
          have hlt' : (stairPos c (2 * r - k)).1 + j' < r := by rw [hnext]; dsimp; omega
          have hc' := hCap_p j' hj' hlt'
          have hfin : (⟨(stairPos c (2 * r - k)).1 + j', hlt'⟩ : Fin r) =
              ⟨i + (j' + 1), hlt⟩ :=
            Fin.ext (by dsimp only; have h := congrArg Prod.fst hnext; dsimp at h; omega)
          rwa [hfin] at hc'

private lemma bwdData_end_perm {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c) (hle : ∀ i, c i ≤ r)
    {γ : ℕ → YoungDiagram} (hγ : IsOscPath c γ) :
    (bwdData c γ (2 * r)).1 = [] ∧
      (bwdData c γ (2 * r)).2.Perm (List.finRange r) ∧
      ∀ (i : Fin r) (hi : i.val < (bwdData c γ (2 * r)).2.length),
        ((bwdData c γ (2 * r)).2[i.val]'hi).val < c i := by
  obtain ⟨hTab, hSh, hPerm, _, hCap⟩ := bwdData_spec hc hle hγ (2 * r) le_rfl
  have hP_nil : (bwdData c γ (2 * r)).1 = [] :=
    eq_nil_of_tableauShape_eq_bot hTab (by simpa [hγ.1] using hSh)
  refine ⟨hP_nil, ?_, fun i hi ↦ by simpa [stairPos] using hCap i.val hi (by simp [stairPos])⟩
  simp only [Nat.sub_self, stairPos, hP_nil, List.flatten_nil, List.nil_append] at hPerm
  rwa [List.filter_eq_self.mpr (fun y _ ↦ decide_eq_true y.isLt)] at hPerm

private def bwdOsc {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c) (hle : ∀ i, c i ≤ r)
    (γ : {γ : ℕ → YoungDiagram // IsOscPath c γ}) :
    {f : Equiv.Perm (Fin r) // ∀ i, (f i).val < c i} :=
  let h := bwdData_end_perm hc hle γ.2
  ⟨Equiv.Perm.ofWord (bwdData c γ.1 (2 * r)).2 h.2.1, fun i ↦ by
    rw [Equiv.Perm.ofWord_apply]; exact h.2.2 i _⟩

private lemma bwdOsc_toWord {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c) (hle : ∀ i, c i ≤ r)
    (γ : {γ : ℕ → YoungDiagram // IsOscPath c γ}) :
    (bwdOsc hc hle γ).1.toWord = (bwdData c γ.1 (2 * r)).2 :=
  Equiv.Perm.toWord_ofWord _ (bwdData_end_perm hc hle γ.2).2.1

private lemma bwdData_fwdOsc {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c) (hle : ∀ i, c i ≤ r)
    (f : {f : Equiv.Perm (Fin r) // ∀ i, (f i).val < c i}) :
    ∀ k ≤ 2 * r,
      bwdData c (fwdOsc hc hle f).1 k =
        (fwdTab c f.1 (2 * r - k),
          ((List.finRange r).drop (stairPos c (2 * r - k)).1).map f.1) := by
  intro k; induction k with
  | zero => intro _; simp [bwdData, fwdTab, stairPos_end hc hle, scanWord]
  | succ k ih =>
    intro hk
    set t := 2 * r - (k + 1)
    have ht_lt : t < 2 * r := by omega
    have hk_eq : k + 1 = 2 * r - t := by omega
    have hk_prev : k = 2 * r - (t + 1) := by omega
    have ihk := ih (by omega)
    rw [hk_prev, show 2 * r - (2 * r - (t + 1)) = t + 1 by omega] at ihk
    rw [hk_eq]
    by_cases hcol : capFloor c (stairPos c t).1 < (stairPos c t).2
    · obtain ⟨hm, s, hs, happ, hnext⟩ := fwdTab_colStep hc hle f ht_lt hcol
      rw [bwdData_col c _ ht_lt hcol hm, ihk]
      have hApp : (appendToRow ⟨(stairPos c t).2 - 1, hm⟩ s
          (fwdTab c f.1 (t + 1))).IsTableauRows :=
        happ ▸ isTableauRows_fwdTab c f.1 t
      obtain ⟨hc_s, hsh_s⟩ := tableauShape_appendToRow ⟨(stairPos c t).2 - 1, hm⟩
        (isTableauRows_fwdTab c f.1 (t + 1)) hs hApp
      have hc_s' : ((fwdOsc hc hle f).1 (t + 1)).IsAddable
          (s, ((fwdOsc hc hle f).1 (t + 1)).rowLen s) := hc_s
      have hsh0 : (fwdOsc hc hle f).1 t = ((fwdOsc hc hle f).1 (t + 1)).addCell
          (s, ((fwdOsc hc hle f).1 (t + 1)).rowLen s) :=
        (YoungDiagram.rowLen_injective <| funext fun j ↦ by
          simp [fwdOsc, rowLen_tableauShape, happ]).trans hsh_s
      rw [hsh0, (diffRow_addCell hc_s').2, ← happ, hnext]
    · obtain ⟨hi, hins, hnext⟩ := fwdTab_rowStep hc hle f ht_lt hcol
      rw [bwdData_row c _ ht_lt hcol, ihk]
      obtain ⟨hc_s, hsh_s⟩ := tableauShape_rowInsert (f.1 ⟨(stairPos c t).1, hi⟩)
        (fwdTab c f.1 t) (isTableauRows_fwdTab c f.1 t)
      have hsh1 : (fwdOsc hc hle f).1 (t + 1) = ((fwdOsc hc hle f).1 t).addCell _ :=
        (YoungDiagram.rowLen_injective <| funext fun j ↦ by
          simp [fwdOsc, rowLen_tableauShape, hins]).trans hsh_s
      have hs_diff : diffRow ((fwdOsc hc hle f).1 t) ((fwdOsc hc hle f).1 (t + 1)) =
          rowInsertIndex (f.1 ⟨(stairPos c t).1, hi⟩) (fwdTab c f.1 t) := by
        rw [hsh1]; exact (diffRow_addCell hc_s).1
      have hrev := reverseRowInsert_rowInsert (f.1 ⟨(stairPos c t).1, hi⟩)
        (isTableauRows_fwdTab c f.1 t).nil_notMem (isTableauRows_fwdTab c f.1 t).sortedLE
      rw [hs_diff, hins, hrev, hnext, drop_finRange_succ hi, List.map_cons]

private lemma fwdOsc_bwdOsc {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c) (hle : ∀ i, c i ≤ r)
    (γ : {γ : ℕ → YoungDiagram // IsOscPath c γ}) :
    fwdOsc hc hle (bwdOsc hc hle γ) = γ := by
  set f := bwdOsc hc hle γ
  have hmatch : ∀ t ≤ 2 * r,
      bwdData c γ.1 (2 * r - t) =
        (fwdTab c f.1 t, ((List.finRange r).drop (stairPos c t).1).map f.1) := by
    intro t; induction t with
    | zero =>
      intro _
      have hP_nil := (bwdData_end_perm hc hle γ.2).1
      have hV : (bwdData c γ.1 (2 * r)).2 = f.1.toWord := (bwdOsc_toWord hc hle γ).symm
      ext1 <;> simp [hP_nil, hV, Equiv.Perm.toWord_def, fwdTab, stairPos, scanWord]
    | succ t ih =>
      intro ht1
      have ht_lt : t < 2 * r := by omega
      have iht := ih ht_lt.le
      obtain ⟨hTab_p, hSh_p, _, _, _⟩ := bwdData_spec hc hle γ.2 (2 * r - (t + 1)) (by omega)
      rw [show 2 * r - (2 * r - (t + 1)) = t + 1 by omega] at hSh_p
      set pv := bwdData c γ.1 (2 * r - (t + 1))
      have hstep := γ.2.2.2 t ht_lt; dsimp only [StepRel] at hstep
      by_cases hcol : capFloor c (stairPos c t).1 < (stairPos c t).2
      · obtain ⟨hm, s', hs', happ, hnext⟩ := fwdTab_colStep hc hle f ht_lt hcol
        rw [bwdData_col c γ.1 ht_lt hcol hm] at iht
        obtain ⟨ihP, ihV⟩ := Prod.mk.inj iht
        simp only [hcol, ↓reduceIte] at hstep
        rcases hstep with ⟨cell, hc_add, hγ_eq⟩
        have hs1_eq : diffRow (γ.1 t) (γ.1 (t + 1)) = cell.1 := hγ_eq ▸ (diffRow_addCell hc_add).2
        have hs1_le : cell.1 ≤ pv.1.length := by
          rw [← colLen_zero_tableauShape pv.1 hTab_p]
          exact (hSh_p.symm ▸ hc_add).fst_le_colLen_zero
        let a : Fin r := ⟨(stairPos c t).2 - 1, hm⟩
        have happ₁ : appendToRow a cell.1 pv.1 = appendToRow a s' (fwdTab c f.1 (t + 1)) := by
          rw [← hs1_eq, ihP, happ]
        have hnodup_ft : (appendToRow a s' (fwdTab c f.1 (t + 1))).flatten.Nodup := by
          rw [← happ, fwdTab]
          exact (flatten_robinsonSchensted_fst_perm _).nodup_iff.mpr (nodup_scanWord f.1 _ _)
        have hlast₁ : ((appendToRow a cell.1 pv.1).getD cell.1 []).getLast? = some a := by
          rw [getD_appendToRow a hs1_le cell.1]; simp
        have hlast₂ :
            ((appendToRow a s' (fwdTab c f.1 (t + 1))).getD s' []).getLast? = some a := by
          rw [getD_appendToRow a hs' s']; simp
        rw [happ₁] at hlast₁
        have hcs_eq : cell.1 = s' := getLast_row_unique hnodup_ft hlast₁ hlast₂
        subst hcs_eq
        have hd := congrArg (dropLastOfRow cell.1) happ₁
        rw [dropLastOfRow_appendToRow a hTab_p.nil_notMem hs1_le,
          dropLastOfRow_appendToRow a (isTableauRows_fwdTab c f.1 (t + 1)).nil_notMem hs'] at hd
        exact Prod.ext hd (by rw [hnext]; exact ihV)
      · obtain ⟨hi, hins, hnext⟩ := fwdTab_rowStep hc hle f ht_lt hcol
        rw [bwdData_row c γ.1 ht_lt hcol] at iht
        simp only [hcol, ↓reduceIte] at hstep
        rcases hstep with ⟨cell, hc_add, hγ_eq⟩
        rw [show diffRow (γ.1 t) (γ.1 (t + 1)) = cell.1 from hγ_eq ▸ (diffRow_addCell hc_add).1]
          at iht
        have hs_lt : (pv.1.getD (cell.1 + 1) []).length < (pv.1.getD cell.1 []).length := by
          rw [← rowLen_tableauShape _ hTab_p, ← rowLen_tableauShape _ hTab_p,
            hSh_p, hγ_eq, hc_add.rowLen_addCell, hc_add.rowLen_addCell]
          have hanti := (γ.1 t).rowLen_anti cell.1 (cell.1 + 1) (Nat.le_succ cell.1)
          split_ifs <;> omega
        obtain ⟨x, hret, hins_rev, _⟩ := rowInsert_reverseRowInsert hTab_p hs_lt
        have hmatch_rev : (match reverseRowInsert cell.1 pv.1 with
            | (P', some y) => (P', y :: pv.2)
            | (P', none) => (P', pv.2)) = ((reverseRowInsert cell.1 pv.1).1, x :: pv.2) := by
          cases hr : reverseRowInsert cell.1 pv.1 with | mk P' opt =>
          rw [hr] at hret; dsimp at hret; subst hret; rfl
        rw [hmatch_rev, drop_finRange_succ hi, List.map_cons] at iht
        obtain ⟨ihP, ihV⟩ := Prod.mk.inj iht
        obtain ⟨hx_eq, hV_eq⟩ := List.cons.inj ihV
        exact Prod.ext (by rw [← hins_rev, hx_eq, ihP, hins]) (by rw [hnext]; exact hV_eq)
  refine Subtype.ext <| funext fun t ↦ ?_
  by_cases ht : t ≤ 2 * r
  · obtain ⟨hTab, hSh, _, _, _⟩ := bwdData_spec hc hle γ.2 (2 * r - t) (by omega)
    rw [show 2 * r - (2 * r - t) = t by omega] at hSh
    have hP_eq : (bwdData c γ.1 (2 * r - t)).1 = fwdTab c f.1 t := congrArg Prod.fst (hmatch t ht)
    rw [← hSh]
    apply YoungDiagram.rowLen_injective; funext j
    change ((fwdOsc hc hle f).1 t).rowLen j = _
    simp [fwdOsc, rowLen_tableauShape, hP_eq]
  · rw [(fwdOsc hc hle f).2.2.1 t (by omega), γ.2.2.1 t (by omega)]

private def finOscEquiv {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c) (hle : ∀ i, c i ≤ r) :
    {f : Equiv.Perm (Fin r) // ∀ i, (f i).val < c i} ≃
      {γ : ℕ → YoungDiagram // IsOscPath c γ} where
  toFun := fwdOsc hc hle
  invFun := bwdOsc hc hle
  left_inv f := Subtype.ext <| by
    have hV := congrArg Prod.snd (bwdData_fwdOsc hc hle f (2 * r) le_rfl)
    simp only [Nat.sub_self, stairPos, List.drop_zero] at hV
    apply Equiv.Perm.toWord_injective
    rw [bwdOsc_toWord, hV, Equiv.Perm.toWord_def]
  right_inv := fwdOsc_bwdOsc hc hle

private noncomputable def rowCap {r : ℕ} (F : Fin r → Fin r → Prop) (i : Fin r) : ℕ := by
  classical exact (Finset.univ.filter (F i)).card

private lemma lt_rowCap_iff {r : ℕ} {F : Fin r → Fin r → Prop} (hF : IsFerrersBoard F)
    (i j : Fin r) : j.val < rowCap F i ↔ F i j := by
  classical
  dsimp [rowCap]
  refine ⟨fun hlt ↦ ?_, fun hFij ↦ ?_⟩
  · by_contra hnot
    have hsub : Finset.univ.filter (F i) ⊆ Finset.Iio j := fun y hy ↦
      Finset.mem_Iio.mpr (lt_of_not_ge fun hge ↦ hnot (hF le_rfl hge (Finset.mem_filter.mp hy).2))
    have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio j); omega
  · have hsub : Finset.Iic j ⊆ Finset.univ.filter (F i) := fun y hy ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hF le_rfl (Finset.mem_Iic.mp hy) hFij⟩
    have hle := (Fin.card_Iic j).symm.trans_le (Finset.card_le_card hsub); omega

private lemma rowCap_anti {r : ℕ} {F : Fin r → Fin r → Prop} (hF : IsFerrersBoard F) :
    Antitone (rowCap F) := fun _ _ hi ↦ by
  classical
  exact Finset.card_le_card fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hF hi le_rfl (Finset.mem_filter.mp hj).2⟩

private lemma rowCap_le {r : ℕ} (F : Fin r → Fin r → Prop) (i : Fin r) : rowCap F i ≤ r := by
  classical exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin r)

private lemma exists_stairPos_after_row {r : ℕ} {c : Fin r → ℕ} (hc : Antitone c)
    (hle : ∀ i, c i ≤ r) (a : Fin r) :
    ∃ t ≤ 2 * r, stairPos c t = (a.val + 1, c a) := by
  have hex : ∃ t < 2 * r, (stairPos c t).1 ≤ a.val ∧ a.val < (stairPos c (t + 1)).1 := by
    by_contra! hno
    have hall : ∀ t ≤ 2 * r, (stairPos c t).1 ≤ a.val := by
      intro t; induction t with
      | zero => intro _; simp [stairPos]
      | succ t ih => intro ht; exact hno t (by omega) (ih (by omega))
    have hend := hall (2 * r) le_rfl
    rw [stairPos_end hc hle] at hend; exact a.isLt.not_ge hend
  obtain ⟨t, ht, hle_a, hlt_a⟩ := hex
  dsimp [stairPos] at hlt_a; split_ifs at hlt_a with hcol
  · omega
  · have ha_eq : (stairPos c t).1 = a.val := by omega
    obtain ⟨_, _, hcf, _, _⟩ := stairPos_spec hc hle t ht.le
    have hm_eq : (stairPos c t).2 = c a := by
      have hm1 : (stairPos c t).2 = capFloor c (stairPos c t).1 :=
        le_antisymm (not_lt.mp hcol) hcf
      simpa [capFloor, ha_eq, a.isLt] using hm1
    refine ⟨t + 1, Nat.succ_le_of_lt ht, ?_⟩
    dsimp only [stairPos]
    rw [ite_eq_right_iff.mpr fun hc' ↦ absurd hc' hcol, ha_eq, hm_eq]

private lemma map_sublist_take_finRange {r : ℕ} :
    ∀ {i : ℕ}, i ≤ r → ∀ {d : ℕ} (g : Fin d ↪o Fin r), (∀ q, (g q).val < i) →
      (List.finRange d).map g <+ (List.finRange r).take i
  | 0, _, 0, _, _ => by simp
  | 0, _, _ + 1, g, hi => absurd (hi 0) (Nat.not_lt_zero _)
  | _ + 1, _, 0, _, _ => by simp
  | i + 1, hir, d + 1, g, hi => by
    have hi_lt : i < r := by omega
    rw [take_finRange_succ hi_lt]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (hi (Fin.last d))) with heq | hlt
    · let g' : Fin d ↪o Fin r := Fin.castSuccOrderEmb.trans g
      have hi' : ∀ q : Fin d, (g' q).val < i := fun q ↦
        heq ▸ Fin.lt_def.mp (g.strictMono (Fin.castSucc_lt_last q))
      rw [List.finRange_succ_last, List.map_append, List.map_singleton,
        show g (Fin.last d) = ⟨i, hi_lt⟩ from Fin.ext heq]
      simpa [g', List.map_map] using
        (map_sublist_take_finRange hi_lt.le g' hi').append (List.Sublist.refl [⟨i, hi_lt⟩])
    · exact (map_sublist_take_finRange hi_lt.le g fun q ↦
        (Fin.le_def.mp (g.monotone (Fin.le_last q))).trans_lt hlt).trans
        (List.sublist_append_left _ _)

private lemma map_sublist_scanWord {r d : ℕ} (f : Fin r → Fin r) (g : Fin d ↪o Fin r)
    {i m : ℕ} (hir : i ≤ r) (hi : ∀ q, (g q).val < i) (hm : ∀ q, (f (g q)).val < m) :
    (List.finRange d).map (f ∘ g) <+ scanWord f i m := by
  have hsub : (List.finRange d).map (f ∘ g) <+ ((List.finRange r).take i).map f := by
    rw [← List.map_map]; exact (map_sublist_take_finRange hir g hi).map f
  have hfilt : ((List.finRange d).map (f ∘ g)).filter (fun y ↦ decide (y.val < m)) =
      (List.finRange d).map (f ∘ g) :=
    List.filter_eq_self.mpr fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨q, _, rfl⟩; exact decide_eq_true (hm q)
  rw [← hfilt]; exact hsub.filter _

private lemma extract_chain_of_sublist_scanWord {r : ℕ} (f : Fin r → Fin r) {i m : ℕ}
    {s : List (Fin r)} (hs : s <+ scanWord f i m) :
    ∃ g : Fin s.length ↪o Fin r,
      (∀ q, (g q).val < i) ∧ (∀ q, (f (g q)).val < m) ∧
        s = (List.finRange s.length).map (f ∘ g) := by
  have hsw : scanWord f i m =
      (((List.finRange r).take i).filter (fun k ↦ decide ((f k).val < m))).map f := by
    rw [scanWord, List.filter_map]; rfl
  rw [hsw] at hs
  obtain ⟨idx, hidx_sub, rfl⟩ := List.sublist_map_iff.mp hs
  have hpw_idx : idx.Pairwise (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun a b _ _ hab ↦ by
      simp only [List.getElem_finRange]; exact Fin.mk_lt_mk.mpr hab).sublist
      ((hidx_sub.trans List.filter_sublist).trans (List.take_sublist _ _))
  let g : Fin (idx.map f).length ↪o Fin r := OrderEmbedding.ofStrictMono
    (fun q ↦ idx[q.val]'(by simpa using q.isLt))
    (fun a b hab ↦ List.pairwise_iff_getElem.mp hpw_idx a.val b.val
      (by simpa using a.isLt) (by simpa using b.isLt) hab)
  refine ⟨g, fun q ↦ mem_take_finRange.mp (List.mem_of_mem_filter
      (hidx_sub.subset (List.getElem_mem (by simpa using q.isLt)))),
    fun q ↦ of_decide_eq_true (List.mem_filter.mp
      (hidx_sub.subset (List.getElem_mem (by simpa using q.isLt)))).2, ?_⟩
  rw [← List.map_map]; congr 1
  exact List.ext_getElem (by simp) (fun _ _ _ ↦ by simp [g]; rfl)

private lemma rowLen_zero_tableauShape {α : Type*} [Preorder α] (P : List (List α))
    (hP : P.IsTableauRows) :
    (List.tableauShape P hP).rowLen 0 = (P.headD []).length := by
  rw [rowLen_tableauShape]; cases P <;> rfl

private lemma finOsc_rowLen_iff {r : ℕ} {F : Fin r → Fin r → Prop} (hF : IsFerrersBoard F)
    (d : ℕ) (hd : 0 < d)
    (f : {f : Equiv.Perm (Fin r) // ∀ i, (f i).val < rowCap F i}) :
    (∃ t ≤ 2 * r, d ≤ ((finOscEquiv (rowCap_anti hF) (rowCap_le F) f).1 t).rowLen 0) ↔
      ∃ g : Fin d ↪o Fin r, StrictMono (fun q ↦ f.1 (g q)) := by
  constructor
  · rintro ⟨t, _, hlen⟩
    have hlen' : d ≤ ((robinsonSchensted (scanWord f.1 (stairPos (rowCap F) t).1
        (stairPos (rowCap F) t).2)).1.headD []).length := by
      simpa [finOscEquiv, fwdOsc, rowLen_zero_tableauShape, fwdTab] using hlen
    obtain ⟨s, hs, hsort, rfl⟩ :=
      (exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst _
        (nodup_scanWord f.1 _ _) d).mpr hlen'
    obtain ⟨g, _, _, hmap⟩ := extract_chain_of_sublist_scanWord f.1 hs
    refine ⟨g, fun a b hab ↦ ?_⟩
    have hpw := List.sortedLT_iff_pairwise.mp (hmap ▸ hsort)
    have hlt := List.pairwise_iff_getElem.mp hpw a.val b.val (by simp) (by simp) hab
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply,
      Fin.cast_mk, Fin.eta] at hlt
    exact hlt
  · rintro ⟨g, hg⟩
    let a := g ⟨d - 1, by omega⟩
    obtain ⟨t, ht, hpos⟩ := exists_stairPos_after_row (rowCap_anti hF) (rowCap_le F) a
    refine ⟨t, ht, ?_⟩
    have hi : ∀ q : Fin d, (g q).val < a.val + 1 := fun q ↦
      Nat.lt_succ_of_le (Fin.le_def.mp (g.monotone (Fin.mk_le_mk.mpr (by omega))))
    have hm : ∀ q : Fin d, (f.1 (g q)).val < rowCap F a := fun q ↦
      (Fin.le_def.mp (hg.monotone (Fin.mk_le_mk.mpr (by omega)))).trans_lt (f.2 a)
    have hsort : ((List.finRange d).map (f.1 ∘ g)).SortedLT :=
      List.sortedLT_iff_pairwise.mpr <| List.pairwise_iff_getElem.mpr fun x y hx hy hxy ↦ by
        simp only [List.length_map, List.length_finRange] at hx hy
        simpa using hg (Fin.mk_lt_mk.mpr hxy)
    have hle := (exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst _
      (nodup_scanWord f.1 _ _) d).mp
      ⟨_, map_sublist_scanWord f.1 g (by omega) hi hm, hsort, by simp⟩
    simpa [finOscEquiv, fwdOsc, rowLen_zero_tableauShape, fwdTab, hpos] using hle

private lemma finOsc_colLen_iff {r : ℕ} {F : Fin r → Fin r → Prop} (hF : IsFerrersBoard F)
    (d : ℕ) (hd : 0 < d)
    (f : {f : Equiv.Perm (Fin r) // ∀ i, (f i).val < rowCap F i}) :
    (∃ t ≤ 2 * r, d ≤ ((finOscEquiv (rowCap_anti hF) (rowCap_le F) f).1 t).colLen 0) ↔
      ∃ g : Fin d ↪o Fin r, StrictAnti (fun q ↦ f.1 (g q)) ∧
        F (g ⟨d - 1, by omega⟩) (f.1 (g ⟨0, hd⟩)) := by
  constructor
  · rintro ⟨t, ht, hlen⟩
    have hlen' : d ≤ (robinsonSchensted (scanWord f.1 (stairPos (rowCap F) t).1
        (stairPos (rowCap F) t).2)).1.length := by
      simpa [finOscEquiv, fwdOsc, colLen_zero_tableauShape, fwdTab] using hlen
    obtain ⟨s, hs, hpw, rfl⟩ :=
      (List.exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst _ d).mpr hlen'
    obtain ⟨g, hi, hm, hmap⟩ := extract_chain_of_sublist_scanWord f.1 hs
    refine ⟨g, fun a b hab ↦ ?_, ?_⟩
    · have hgt := List.pairwise_iff_getElem.mp (hmap ▸ hpw) a.val b.val (by simp) (by simp) hab
      simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply,
        Fin.cast_mk, Fin.eta, gt_iff_lt] at hgt
      exact hgt
    · obtain ⟨h1, _, _, _, hprev⟩ := stairPos_spec (rowCap_anti hF) (rowCap_le F) t ht
      have hp_pos : 0 < (stairPos (rowCap F) t).1 := Nat.zero_lt_of_lt (hi ⟨0, hd⟩)
      let ip : Fin r := ⟨(stairPos (rowCap F) t).1 - 1, by omega⟩
      have hF_prev := (lt_rowCap_iff hF ip _).mp
        ((hm ⟨0, hd⟩).trans_le (hprev ip (by dsimp [ip]; omega)))
      exact hF (Fin.mk_le_mk.mpr (by have := hi ⟨s.length - 1, by omega⟩; dsimp [ip]; omega))
        le_rfl hF_prev
  · rintro ⟨g, hg, hFb⟩
    let a := g ⟨d - 1, by omega⟩
    obtain ⟨t, ht, hpos⟩ := exists_stairPos_after_row (rowCap_anti hF) (rowCap_le F) a
    refine ⟨t, ht, ?_⟩
    have hi : ∀ q : Fin d, (g q).val < a.val + 1 := fun q ↦
      Nat.lt_succ_of_le (Fin.le_def.mp (g.monotone (Fin.mk_le_mk.mpr (by omega))))
    have hm : ∀ q : Fin d, (f.1 (g q)).val < rowCap F a := fun q ↦
      (Fin.le_def.mp (hg.antitone (Fin.mk_le_mk.mpr (Nat.zero_le q.val)))).trans_lt
        ((lt_rowCap_iff hF a _).mpr hFb)
    have hpw : ((List.finRange d).map (f.1 ∘ g)).Pairwise (· > ·) :=
      List.pairwise_iff_getElem.mpr fun x y hx hy hxy ↦ by
        simp only [List.length_map, List.length_finRange] at hx hy
        simpa using hg (Fin.mk_lt_mk.mpr hxy)
    have hle :=
      (List.exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst _ d).mp
        ⟨_, map_sublist_scanWord f.1 g (by omega) hi hm, hpw, by simp⟩
    simpa [finOscEquiv, fwdOsc, colLen_zero_tableauShape, fwdTab, hpos] using hle

private lemma isFerrersBoard_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    {F : α → β → Prop} (hF : IsFerrersBoard F) {s : Finset α} {t : Finset β} {r : ℕ}
    (eS : Fin r ≃o s) (eT : Fin r ≃o t) :
    IsFerrersBoard (fun i j : Fin r ↦ F (eS i).1 (eT j).1) :=
  (isFerrersBoard_iff _).mpr fun _ _ _ _ hi hj h ↦
    (isFerrersBoard_iff F).mp hF (Subtype.coe_le_coe.mpr (eS.monotone hi))
      (Subtype.coe_le_coe.mpr (eT.monotone hj)) h

private noncomputable def finBoardTransversalEquiv {α β : Type*} [LinearOrder α] [LinearOrder β]
    {F : α → β → Prop} (hF : IsFerrersBoard F) {s : Finset α} {t : Finset β} {r : ℕ}
    (eS : Fin r ≃o s) (eT : Fin r ≃o t) :
    {f : s ≃ t // IsBoardTransversal F f} ≃
      {f₀ : Equiv.Perm (Fin r) //
        ∀ i, (f₀ i).val < rowCap (fun i j ↦ F (eS i).1 (eT j).1) i} where
  toFun f := ⟨(eS.toEquiv.trans f.1).trans eT.symm.toEquiv, fun i ↦
    (lt_rowCap_iff (isFerrersBoard_orderIso hF eS eT) i _).mpr (by simp [f.2 (eS i)])⟩
  invFun f₀ := ⟨(eS.symm.toEquiv.trans f₀.1).trans eT.toEquiv, fun x ↦ by
    simpa using (lt_rowCap_iff (isFerrersBoard_orderIso hF eS eT) (eS.symm x) _).mp
      (f₀.2 (eS.symm x))⟩
  left_inv f := Subtype.ext <| Equiv.ext fun _ ↦ by simp
  right_inv f₀ := Subtype.ext <| Equiv.ext fun _ ↦ by simp

@[simp] private lemma finBoardTransversalEquiv_apply {α β : Type*}
    [LinearOrder α] [LinearOrder β] {F : α → β → Prop} (hF : IsFerrersBoard F)
    {s : Finset α} {t : Finset β} {r : ℕ} (eS : Fin r ≃o s) (eT : Fin r ≃o t)
    (f : {f : s ≃ t // IsBoardTransversal F f}) (i : Fin r) :
    (finBoardTransversalEquiv hF eS eT f).1 i = eT.symm (f.1 (eS i)) := rfl

@[simp] private lemma finBoardTransversalEquiv_symm_apply {α β : Type*}
    [LinearOrder α] [LinearOrder β] {F : α → β → Prop} (hF : IsFerrersBoard F)
    {s : Finset α} {t : Finset β} {r : ℕ} (eS : Fin r ≃o s) (eT : Fin r ≃o t)
    (f₀ : {f₀ : Equiv.Perm (Fin r) //
      ∀ i, (f₀ i).val < rowCap (fun i j ↦ F (eS i).1 (eT j).1) i}) (x : s) :
    ((finBoardTransversalEquiv hF eS eT).symm f₀).1 x = eT (f₀.1 (eS.symm x)) := rfl

/-- **Krattenthaler's Ferrers-board chain-transpose involution**: an involutive bijection on the
board transversals `f : s ≃ t` of any Ferrers board `F`, constructed by transposing the
corresponding one-dimensional oscillating tableau along the Northeast boundary of `F`. -/
noncomputable def chainTransposeEquiv {α β : Type*} [LinearOrder α] [LinearOrder β]
    {F : α → β → Prop} (hF : IsFerrersBoard F) {s : Finset α} {t : Finset β} :
    {f : s ≃ t // IsBoardTransversal F f} ≃ {f : s ≃ t // IsBoardTransversal F f} :=
  if hcard : s.card = t.card then
    let eS := s.orderIsoOfFin rfl; let eT := t.orderIsoOfFin hcard.symm
    let hF₀ := isFerrersBoard_orderIso hF eS eT
    let eB := finBoardTransversalEquiv hF eS eT
    let eO := finOscEquiv (rowCap_anti hF₀) (rowCap_le _)
    eB.trans ((eO.trans (transposeOscEquiv _)).trans (eB.trans eO).symm)
  else
    Equiv.refl _

/-- `FerrersBoard.chainTransposeEquiv` is an involution. -/
theorem chainTransposeEquiv_involutive {α β : Type*} [LinearOrder α] [LinearOrder β]
    {F : α → β → Prop} (hF : IsFerrersBoard F) {s : Finset α} {t : Finset β} :
    Function.Involutive (chainTransposeEquiv hF (s := s) (t := t)) := fun f ↦ by
  dsimp only [chainTransposeEquiv]; split_ifs with hcard
  · dsimp only [Equiv.trans_apply, Equiv.symm_trans_apply]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, transposeOscEquiv_involutive,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rfl

@[simp] theorem chainTransposeEquiv_symm {α β : Type*} [LinearOrder α] [LinearOrder β]
    {F : α → β → Prop} (hF : IsFerrersBoard F) {s : Finset α} {t : Finset β} :
    (chainTransposeEquiv hF (s := s) (t := t)).symm = chainTransposeEquiv hF :=
  Equiv.ext fun f ↦ (chainTransposeEquiv hF).symm_apply_eq.mpr
    (chainTransposeEquiv_involutive hF f).symm

/-- `chainTransposeEquiv` converts `AvoidsIncreasingChain d` into
`AvoidsDecreasingInBoard F d`. -/
theorem avoidsDecreasingInBoard_chainTransposeEquiv_iff {α β : Type*}
    [LinearOrder α] [LinearOrder β] {F : α → β → Prop} (hF : IsFerrersBoard F) (d : ℕ)
    {s : Finset α} {t : Finset β} (f : {f : s ≃ t // IsBoardTransversal F f}) :
    AvoidsDecreasingInBoard F d (chainTransposeEquiv hF f).1 ↔ AvoidsIncreasingChain d f.1 := by
  have hcard : s.card = t.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr f.1
  by_cases hd : d = 0
  · subst hd
    let hempty : Fin 0 ↪o s := ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun {a} ↦ Fin.elim0 a⟩
    have hni : ¬ AvoidsIncreasingChain 0 f.1 := fun h ↦ h ⟨hempty, fun a ↦ Fin.elim0 a⟩
    have hnd : ¬ AvoidsDecreasingInBoard F 0 (chainTransposeEquiv hF f).1 := fun h ↦
      h ⟨hempty, fun a ↦ Fin.elim0 a, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
    exact iff_of_false hnd hni
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    dsimp only [chainTransposeEquiv]
    simp only [hcard, ↓reduceDIte]
    set eS := s.orderIsoOfFin rfl; set eT := t.orderIsoOfFin hcard.symm
    let F₀ : Fin s.card → Fin s.card → Prop := fun i j ↦ F (eS i).1 (eT j).1
    have hF₀ : IsFerrersBoard F₀ := isFerrersBoard_orderIso hF eS eT
    set eB := finBoardTransversalEquiv hF eS eT
    set eO := finOscEquiv (rowCap_anti hF₀) (rowCap_le F₀)
    set f₀ := eB f
    set f₀' := eO.symm (transposeOscEquiv (rowCap F₀) (eO f₀))
    change AvoidsDecreasingInBoard F d (eB.symm f₀').1 ↔ AvoidsIncreasingChain d f.1
    have hinc_iff : (∃ g : Fin d ↪o s, StrictMono (fun q ↦ f.1 (g q))) ↔
        (∃ g₀ : Fin d ↪o Fin s.card, StrictMono (fun q ↦ f₀.1 (g₀ q))) :=
      ⟨fun ⟨g, hg⟩ ↦ ⟨g.trans eS.symm.toOrderEmbedding, fun a b hab ↦ by
        simpa [f₀, eB] using eT.symm.strictMono (hg hab)⟩,
       fun ⟨g₀, hg₀⟩ ↦ ⟨g₀.trans eS.toOrderEmbedding, fun a b hab ↦ by
        simpa [f₀, eB] using eT.strictMono (hg₀ hab)⟩⟩
    have hdec_iff : (∃ g : Fin d ↪o s, StrictAnti (fun q ↦ (eB.symm f₀').1 (g q)) ∧
          ∀ h : 0 < d, F (g ⟨d - 1, by omega⟩).1 ((eB.symm f₀').1 (g ⟨0, h⟩)).1) ↔
        (∃ g₀ : Fin d ↪o Fin s.card, StrictAnti (fun q ↦ f₀'.1 (g₀ q)) ∧
          F₀ (g₀ ⟨d - 1, by omega⟩) (f₀'.1 (g₀ ⟨0, hd_pos⟩))) :=
      ⟨fun ⟨g, hg, hFb⟩ ↦ ⟨g.trans eS.symm.toOrderEmbedding,
        fun a b hab ↦ by simpa [eB] using eT.symm.strictMono (hg hab),
        by simpa [F₀, eB] using hFb hd_pos⟩,
       fun ⟨g₀, hg₀, hFb₀⟩ ↦ ⟨g₀.trans eS.toOrderEmbedding,
        fun a b hab ↦ by simpa [eB] using eT.strictMono (hg₀ hab),
        fun _ ↦ by simpa [F₀, eB] using hFb₀⟩⟩
    rw [avoidsDecreasingInBoard_def, avoidsIncreasingChain_def, hdec_iff, hinc_iff]
    apply not_congr
    rw [← finOsc_colLen_iff hF₀ d hd_pos f₀', ← finOsc_rowLen_iff hF₀ d hd_pos f₀,
      eO.apply_symm_apply]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
      change d ≤ (((eO f₀).1 u).transpose).colLen 0 ↔ d ≤ ((eO f₀).1 u).rowLen 0
      rw [YoungDiagram.colLen_transpose]

/-- `chainTransposeEquiv` converts `AvoidsDecreasingInBoard F d` into
`AvoidsIncreasingChain d`. -/
theorem avoidsIncreasingChain_chainTransposeEquiv_iff {α β : Type*}
    [LinearOrder α] [LinearOrder β] {F : α → β → Prop} (hF : IsFerrersBoard F) (d : ℕ)
    {s : Finset α} {t : Finset β} (f : {f : s ≃ t // IsBoardTransversal F f}) :
    AvoidsIncreasingChain d (chainTransposeEquiv hF f).1 ↔ AvoidsDecreasingInBoard F d f.1 := by
  have h := (avoidsDecreasingInBoard_chainTransposeEquiv_iff hF d (chainTransposeEquiv hF f)).symm
  rwa [chainTransposeEquiv_involutive hF f] at h

/-- **Krattenthaler's chain-avoidance bijection on Ferrers boards**: board transversals of `F`
avoiding increasing chains of length `d` are in canonical bijection with board transversals of `F`
avoiding decreasing chains of length `d` inside `F`. -/
noncomputable def avoidsIncreasingEquivAvoidsDecreasing {α β : Type*}
    [LinearOrder α] [LinearOrder β] {F : α → β → Prop} (hF : IsFerrersBoard F) (d : ℕ)
    {s : Finset α} {t : Finset β} :
    {f : s ≃ t // IsBoardTransversal F f ∧ AvoidsIncreasingChain d f} ≃
      {f : s ≃ t // IsBoardTransversal F f ∧ AvoidsDecreasingInBoard F d f} where
  toFun x := ⟨(chainTransposeEquiv hF ⟨x.1, x.2.1⟩).1, (chainTransposeEquiv hF ⟨x.1, x.2.1⟩).2,
    (avoidsDecreasingInBoard_chainTransposeEquiv_iff hF d ⟨x.1, x.2.1⟩).mpr x.2.2⟩
  invFun y := ⟨(chainTransposeEquiv hF ⟨y.1, y.2.1⟩).1, (chainTransposeEquiv hF ⟨y.1, y.2.1⟩).2,
    (avoidsIncreasingChain_chainTransposeEquiv_iff hF d ⟨y.1, y.2.1⟩).mpr y.2.2⟩
  left_inv x := Subtype.ext <| by
    simpa using congrArg Subtype.val (chainTransposeEquiv_involutive hF ⟨x.1, x.2.1⟩)
  right_inv y := Subtype.ext <| by
    simpa using congrArg Subtype.val (chainTransposeEquiv_involutive hF ⟨y.1, y.2.1⟩)

@[simp] theorem avoidsIncreasingEquivAvoidsDecreasing_apply {α β : Type*}
    [LinearOrder α] [LinearOrder β] {F : α → β → Prop} (hF : IsFerrersBoard F) (d : ℕ)
    {s : Finset α} {t : Finset β}
    (x : {f : s ≃ t // IsBoardTransversal F f ∧ AvoidsIncreasingChain d f}) :
    (avoidsIncreasingEquivAvoidsDecreasing hF d x).1 =
      (chainTransposeEquiv hF ⟨x.1, x.2.1⟩).1 := by rfl

@[simp] theorem avoidsIncreasingEquivAvoidsDecreasing_symm_apply {α β : Type*}
    [LinearOrder α] [LinearOrder β] {F : α → β → Prop} (hF : IsFerrersBoard F) (d : ℕ)
    {s : Finset α} {t : Finset β}
    (y : {f : s ≃ t // IsBoardTransversal F f ∧ AvoidsDecreasingInBoard F d f}) :
    ((avoidsIncreasingEquivAvoidsDecreasing hF d).symm y).1 =
      (chainTransposeEquiv hF ⟨y.1, y.2.1⟩).1 := by rfl

end OscillatingBijection

section Witnesses

/-- Concrete `Fin 3 × Fin 3` witness on the non-full Ferrers board `i.val + j.val ≤ 3`:
`chainTransposeEquiv` acts nontrivially as an involution swapping `[2, 1, 0]` and `[0, 2, 1]`,
exchanging `AvoidsIncreasingChain` and `AvoidsDecreasingInBoard`. -/
theorem chainTransposeEquiv_witness_fin3 :
    let F : Fin 3 → Fin 3 → Prop := fun i j ↦ i.val + j.val ≤ 3
    let s : Finset (Fin 3) := Finset.univ
    ∃ (hF : IsFerrersBoard F)
      (f₁ f₂ : {f : s ≃ s // IsBoardTransversal F f}),
      f₁ ≠ f₂ ∧
      chainTransposeEquiv hF f₁ = f₂ ∧
      chainTransposeEquiv hF f₂ = f₁ ∧
      AvoidsIncreasingChain 2 f₁.1 ∧ ¬ AvoidsDecreasingInBoard F 2 f₁.1 ∧
      AvoidsDecreasingInBoard F 2 f₂.1 ∧ ¬ AvoidsIncreasingChain 2 f₂.1 ∧
      AvoidsDecreasingInBoard F 3 f₁.1 ∧ AvoidsIncreasingChain 3 f₂.1 := by
  intro F s
  have hF : IsFerrersBoard F := (isFerrersBoard_iff F).mpr fun a₁ a₂ b₁ b₂ ha hb h ↦ by
    dsimp [F] at h ⊢
    exact le_trans (Nat.add_le_add ha hb) h
  let b₁ : s ≃ s :=
    { toFun := fun x ↦ ⟨Equiv.swap (0 : Fin 3) 2 x.1, Finset.mem_univ _⟩
      invFun := fun x ↦ ⟨Equiv.swap (0 : Fin 3) 2 x.1, Finset.mem_univ _⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (by fin_cases i <;> rfl)
      right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (by fin_cases i <;> rfl) }
  let b₂ : s ≃ s :=
    { toFun := fun x ↦ ⟨Equiv.swap (1 : Fin 3) 2 x.1, Finset.mem_univ _⟩
      invFun := fun x ↦ ⟨Equiv.swap (1 : Fin 3) 2 x.1, Finset.mem_univ _⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (by fin_cases i <;> rfl)
      right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (by fin_cases i <;> rfl) }
  have hb₁_trans : IsBoardTransversal F b₁ := fun ⟨i, _⟩ ↦ by
    dsimp [F, b₁]; fin_cases i <;> decide
  have hb₂_trans : IsBoardTransversal F b₂ := fun ⟨i, _⟩ ↦ by
    dsimp [F, b₂]; fin_cases i <;> decide
  let f₁ : {f : s ≃ s // IsBoardTransversal F f} := ⟨b₁, hb₁_trans⟩
  let f₂ : {f : s ≃ s // IsBoardTransversal F f} := ⟨b₂, hb₂_trans⟩
  have hne : f₁ ≠ f₂ := fun h ↦ by
    have h0 := congrArg (fun g : {f : s ≃ s // IsBoardTransversal F f} ↦
      (g.1 ⟨0, Finset.mem_univ 0⟩).1) h
    dsimp [f₁, f₂, b₁, b₂] at h0
    exact absurd h0 (by decide)
  have hav12_f₁ : AvoidsIncreasingChain 2 f₁.1 := by
    rw [avoidsIncreasingChain_two_iff, avoids12Transversal_def]
    rintro ⟨x, _⟩ ⟨y, _⟩ hxy
    have hxy' : x < y := hxy
    change Equiv.swap (0 : Fin 3) 2 y < Equiv.swap (0 : Fin 3) 2 x
    fin_cases x <;> fin_cases y <;> revert hxy' <;> decide
  have hnot21_f₁ : ¬ AvoidsDecreasingInBoard F 2 f₁.1 := by
    rw [avoidsDecreasingInBoard_two_iff, avoids21InBoard_def]
    push Not
    refine ⟨⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩, ?_, ?_, ?_⟩
    · decide
    · change Equiv.swap (0 : Fin 3) 2 1 < Equiv.swap (0 : Fin 3) 2 0; decide
    · change (1 : Fin 3).val + (Equiv.swap (0 : Fin 3) 2 0).val ≤ 3; decide
  have hav21_f₂ : AvoidsDecreasingInBoard F 2 f₂.1 := by
    rw [avoidsDecreasingInBoard_two_iff, avoids21InBoard_def]
    rintro ⟨x, _⟩ ⟨y, _⟩ hxy hfy
    have hxy' : x < y := hxy
    have hfy' : Equiv.swap (1 : Fin 3) 2 y < Equiv.swap (1 : Fin 3) 2 x := hfy
    change ¬ (y.val + (Equiv.swap (1 : Fin 3) 2 x).val ≤ 3)
    fin_cases x <;> fin_cases y <;> revert hxy' hfy' <;> decide
  have hnot12_f₂ : ¬ AvoidsIncreasingChain 2 f₂.1 := by
    rw [avoidsIncreasingChain_two_iff, avoids12Transversal_def]
    push Not
    refine ⟨⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩, by decide, ?_⟩
    change Equiv.swap (1 : Fin 3) 2 0 ≤ Equiv.swap (1 : Fin 3) 2 1; decide
  have h12 : chainTransposeEquiv hF f₁ = f₂ := by
    obtain ⟨f_uniq, _, huniq⟩ := existsUnique_avoids21InBoard hF ⟨f₁.1, f₁.2⟩
    have h_img_av : Avoids21InBoard F (chainTransposeEquiv hF f₁).1 :=
      (avoidsDecreasingInBoard_two_iff F _).mp
        ((avoidsDecreasingInBoard_chainTransposeEquiv_iff hF 2 f₁).mpr hav12_f₁)
    have h_f₂_av : Avoids21InBoard F f₂.1 :=
      (avoidsDecreasingInBoard_two_iff F _).mp hav21_f₂
    have heq1 : (chainTransposeEquiv hF f₁).1 = f_uniq :=
      huniq (chainTransposeEquiv hF f₁).1 ⟨(chainTransposeEquiv hF f₁).2, h_img_av⟩
    have heq2 : f₂.1 = f_uniq := huniq f₂.1 ⟨f₂.2, h_f₂_av⟩
    exact Subtype.ext (heq1.trans heq2.symm)
  have h21 : chainTransposeEquiv hF f₂ = f₁ := by
    rw [← h12, chainTransposeEquiv_involutive hF f₁]
  have hav3_f₁ : AvoidsDecreasingInBoard F 3 f₁.1 := by
    rw [avoidsDecreasingInBoard_def]
    rintro ⟨g, _, hFb⟩
    have hg01 : (g 0).1.val < (g 1).1.val := g.strictMono (by decide : (0 : Fin 3) < 1)
    have hg12 : (g 1).1.val < (g 2).1.val := g.strictMono (by decide : (1 : Fin 3) < 2)
    have h0v : (g 0).1.val = 0 := by omega
    have h2v : (g 2).1.val = 2 := by omega
    have hg0 : g 0 = ⟨0, Finset.mem_univ 0⟩ := Subtype.ext (Fin.ext h0v)
    have hg2 : g 2 = ⟨2, Finset.mem_univ 2⟩ := Subtype.ext (Fin.ext h2v)
    have hcell : F (g ⟨3 - 1, by omega⟩).1 (f₁.1 (g ⟨0, by omega⟩)).1 := hFb (by omega)
    rw [show (⟨3 - 1, by omega⟩ : Fin 3) = 2 by rfl, hg2,
      show (⟨0, by omega⟩ : Fin 3) = 0 by rfl, hg0] at hcell
    change (2 : Fin 3).val + (Equiv.swap (0 : Fin 3) 2 0).val ≤ 3 at hcell
    exact absurd hcell (by decide)
  have hav3_f₂ : AvoidsIncreasingChain 3 f₂.1 := by
    rw [avoidsIncreasingChain_def]
    rintro ⟨g, hg⟩
    have hg01 : (g 0).1.val < (g 1).1.val := g.strictMono (by decide : (0 : Fin 3) < 1)
    have hg12 : (g 1).1.val < (g 2).1.val := g.strictMono (by decide : (1 : Fin 3) < 2)
    have h1v : (g 1).1.val = 1 := by omega
    have h2v : (g 2).1.val = 2 := by omega
    have hg1 : g 1 = ⟨1, Finset.mem_univ 1⟩ := Subtype.ext (Fin.ext h1v)
    have hg2 : g 2 = ⟨2, Finset.mem_univ 2⟩ := Subtype.ext (Fin.ext h2v)
    have hlt := hg (by decide : (1 : Fin 3) < 2)
    dsimp only at hlt
    rw [hg1, hg2] at hlt
    change Equiv.swap (1 : Fin 3) 2 1 < Equiv.swap (1 : Fin 3) 2 2 at hlt
    exact absurd hlt (by decide)
  exact ⟨hF, f₁, f₂, hne, h12, h21, hav12_f₁, hnot21_f₁, hav21_f₂, hnot12_f₂, hav3_f₁, hav3_f₂⟩

end Witnesses

end FerrersBoard
