module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin

/-!
# `k`-Dyck Words, `k`-Dyck Loops, and `k`-Poly-Slender Languages

Formalizes `k`-Dyck words over `Fin k × Bool`, `k`-Dyck loops and their affine length, monoid,
and conjugated group evaluation laws, `k`-poly-slender languages, and the Ilie–Rozenberg–Salomaa
Dyck-loop characterization as a (under standard Lean axioms) `Prop` predicate.

## Main declarations

* `List.IsDyckWord`, `List.IsDyckWord.length_eq`, `List.isDyckWord_zero_iff`,
  `List.flatDyckWord`, `List.isDyckWord_flatDyckWord`, `List.IsDyckWord.decomp`
* `DyckLoop`, `DyckLoop.eval`, `DyckLoop.language`, `DyckLoop.length_eval`,
  `DyckLoop.map_eval_eq_prod`, `DyckLoop.map_eval_single_outer_monoid`,
  `DyckLoop.map_eval_split_monoid`, `DyckLoop.map_eval_eq_conjProd_mul`,
  `DyckLoop.map_eval_single_outer_group`, `DyckLoop.map_eval_split_group`
* `Language.IsPolySlender`, `Language.IsPolySlenderBall`,
  `Language.IsPolySlender.isPolySlenderBall`, `DyckLoop.isPolySlender_language`,
  `Language.isPolySlender_iSup_dyckLoop`, `Language.not_isPolySlender_top`,
  `Language.HasPolySlenderDyckDecomposition`
-/

@[expose] public section

section DyckWords

/-- A word `w` over `Fin k × Bool` (`true` = `[ᵢ`, `false` = `]ᵢ`) is a `k`-Dyck word if every
symbol appears once, each `(i, true)` precedes `(i, false)`, and pairs are well-nested. -/
def List.IsDyckWord (k : ℕ) (w : List (Fin k × Bool)) : Prop :=
  (∀ i : Fin k, ∀ b : Bool, w.count (i, b) = 1) ∧
  (∀ i : Fin k, w.idxOf (i, true) < w.idxOf (i, false)) ∧
  (∀ i j : Fin k, w.idxOf (i, true) < w.idxOf (j, true) →
    w.idxOf (j, true) < w.idxOf (i, false) →
    w.idxOf (i, true) < w.idxOf (j, false) ∧ w.idxOf (j, false) < w.idxOf (i, false))

theorem List.isDyckWord_def (k : ℕ) (w : List (Fin k × Bool)) :
    w.IsDyckWord k =
      ((∀ i : Fin k, ∀ b : Bool, w.count (i, b) = 1) ∧
      (∀ i : Fin k, w.idxOf (i, true) < w.idxOf (i, false)) ∧
      (∀ i j : Fin k, w.idxOf (i, true) < w.idxOf (j, true) →
        w.idxOf (j, true) < w.idxOf (i, false) →
        w.idxOf (i, true) < w.idxOf (j, false) ∧ w.idxOf (j, false) < w.idxOf (i, false))) := rfl

@[simp, grind =]
theorem List.isDyckWord_iff (k : ℕ) (w : List (Fin k × Bool)) :
    w.IsDyckWord k ↔
      (∀ i : Fin k, ∀ b : Bool, w.count (i, b) = 1) ∧
      (∀ i : Fin k, w.idxOf (i, true) < w.idxOf (i, false)) ∧
      (∀ i j : Fin k, w.idxOf (i, true) < w.idxOf (j, true) →
        w.idxOf (j, true) < w.idxOf (i, false) →
        w.idxOf (i, true) < w.idxOf (j, false) ∧ w.idxOf (j, false) < w.idxOf (i, false)) :=
  Iff.rfl

namespace List.IsDyckWord
variable {k : ℕ} {w : List (Fin k × Bool)}

theorem count_eq_one (hw : w.IsDyckWord k) (i : Fin k) (b : Bool) : w.count (i, b) = 1 := hw.1 i b

theorem mem (hw : w.IsDyckWord k) (x : Fin k × Bool) : x ∈ w :=
  List.count_pos_iff.mp (by rw [hw.count_eq_one x.1 x.2]; exact Nat.one_pos)

theorem nodup (hw : w.IsDyckWord k) : w.Nodup :=
  List.nodup_iff_count_le_one.mpr fun x ↦ by rw [hw.count_eq_one x.1 x.2]

theorem idxOf_lt (hw : w.IsDyckWord k) (x : Fin k × Bool) : w.idxOf x < w.length :=
  List.idxOf_lt_length_iff.mpr (hw.mem x)

theorem getElem_idxOf (hw : w.IsDyckWord k) (x : Fin k × Bool) :
    w[w.idxOf x]'(hw.idxOf_lt x) = x := List.getElem_idxOf (hw.idxOf_lt x)

theorem idxOf_inj (hw : w.IsDyckWord k) {x y : Fin k × Bool} : w.idxOf x = w.idxOf y ↔ x = y :=
  ⟨fun h ↦ by rw [← hw.getElem_idxOf x, ← hw.getElem_idxOf y]; simp [h], fun h ↦ by rw [h]⟩

theorem idxOf_open_lt_close (hw : w.IsDyckWord k) (i : Fin k) :
    w.idxOf (i, true) < w.idxOf (i, false) := hw.2.1 i

theorem wellNested (hw : w.IsDyckWord k) {i j : Fin k}
    (h₁ : w.idxOf (i, true) < w.idxOf (j, true)) (h₂ : w.idxOf (j, true) < w.idxOf (i, false)) :
    w.idxOf (i, true) < w.idxOf (j, false) ∧ w.idxOf (j, false) < w.idxOf (i, false) :=
  hw.2.2 i j h₁ h₂

/-- Every `k`-Dyck word has length `2 * k`. -/
theorem length_eq (hw : w.IsDyckWord k) : w.length = 2 * k := by
  have hmem : w.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x ↦ List.mem_toFinset.mpr (hw.mem x)
  rw [← List.toFinset_card_of_nodup hw.nodup, hmem, Finset.card_univ]; simp [Nat.mul_comm]

/-- Distinct bracket pairs in a `k`-Dyck word are either disjoint or strictly nested. -/
theorem disjoint_or_nested (hw : w.IsDyckWord k) {i j : Fin k} (hij : i ≠ j) :
    w.idxOf (i, false) < w.idxOf (j, true) ∨ w.idxOf (j, false) < w.idxOf (i, true) ∨
    (w.idxOf (i, true) < w.idxOf (j, true) ∧ w.idxOf (j, false) < w.idxOf (i, false)) ∨
    (w.idxOf (j, true) < w.idxOf (i, true) ∧ w.idxOf (i, false) < w.idxOf (j, false)) := by
  have h1 : w.idxOf (i, true) ≠ w.idxOf (j, true) := fun h ↦
    hij (congrArg Prod.fst (hw.idxOf_inj.mp h))
  have h2 : w.idxOf (j, true) ≠ w.idxOf (i, false) := fun h ↦
    Bool.noConfusion (congrArg Prod.snd (hw.idxOf_inj.mp h))
  have h3 : w.idxOf (i, true) ≠ w.idxOf (j, false) := fun h ↦
    Bool.noConfusion (congrArg Prod.snd (hw.idxOf_inj.mp h))
  rcases Nat.lt_or_gt_of_ne h1 with h_ij | h_ji
  · rcases Nat.lt_or_gt_of_ne h2 with h' | h'
    · exact Or.inr (Or.inr (Or.inl ⟨h_ij, (hw.wellNested h_ij h').2⟩))
    · exact Or.inl h'
  · rcases Nat.lt_or_gt_of_ne h3 with h' | h'
    · exact Or.inr (Or.inr (Or.inr ⟨h_ji, (hw.wellNested h_ji h').2⟩))
    · exact Or.inr (Or.inl h')

end List.IsDyckWord

/-- A word over `Fin 0 × Bool` is a `0`-Dyck word iff it is empty. -/
theorem List.isDyckWord_zero_iff (w : List (Fin 0 × Bool)) : w.IsDyckWord 0 ↔ w = [] :=
  ⟨fun hw ↦ List.eq_nil_of_length_eq_zero (by simpa using hw.length_eq),
    fun h ↦ h ▸ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩

/-- The empty word `[]` is a `k`-Dyck word iff `k = 0`. -/
theorem List.isDyckWord_nil_iff {k : ℕ} : ([] : List (Fin k × Bool)).IsDyckWord k ↔ k = 0 :=
  ⟨fun hw ↦ by have h := hw.length_eq; simp only [List.length_nil] at h; omega,
    fun h ↦ h ▸ (List.isDyckWord_zero_iff []).mpr rfl⟩

/-- The canonical flat `k`-Dyck word `[_0 ]_0 [_1 ]_1 ... [_{k-1} ]_{k-1}`. -/
def List.flatDyckWord (k : ℕ) : List (Fin k × Bool) :=
  (List.finRange k).flatMap fun i ↦ [(i, true), (i, false)]

theorem List.flatDyckWord_def (k : ℕ) :
    List.flatDyckWord k = (List.finRange k).flatMap fun i ↦ [(i, true), (i, false)] := rfl

@[simp, grind =] theorem List.length_flatDyckWord (k : ℕ) :
    (List.flatDyckWord k).length = 2 * k := by
  simp [List.flatDyckWord, List.length_flatMap, Nat.mul_comm]

private theorem flatMap_pairs_nodup {k : ℕ} :
    ∀ l : List (Fin k), l.Nodup → (l.flatMap fun i ↦ [(i, true), (i, false)]).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    have hmem : ∀ b : Bool, (a, b) ∉ l.flatMap fun i ↦ [(i, true), (i, false)] := fun b hb ↦ by
      obtain ⟨j, hj, hjab⟩ := List.mem_flatMap.mp hb
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hjab
      rcases hjab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact h.1 hj
    simpa [List.flatMap_cons, hmem true, hmem false] using flatMap_pairs_nodup l h.2

private theorem idxOf_flatMap_pairs {k : ℕ} :
    ∀ (l : List (Fin k)) (i : Fin k) (b : Bool), i ∈ l →
      (l.flatMap fun j ↦ [(j, true), (j, false)]).idxOf (i, b) =
        2 * l.idxOf i + (if b then 0 else 1)
  | [], _, _, hi => False.elim (List.not_mem_nil hi)
  | a :: l, i, b, hi => by
    by_cases hia : i = a
    · subst hia; cases b <;> simp [List.flatMap_cons]
    · have hi' : i ∈ l := (List.mem_cons.mp hi).resolve_left hia
      have h1 : ((a, true) == (i, b)) = false :=
        beq_false_of_ne fun h ↦ hia (congrArg Prod.fst h).symm
      have h2 : ((a, false) == (i, b)) = false :=
        beq_false_of_ne fun h ↦ hia (congrArg Prod.fst h).symm
      have h3 : (a == i) = false := beq_false_of_ne (Ne.symm hia)
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.idxOf_cons,
        h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
      rw [idxOf_flatMap_pairs l i b hi']; omega

/-- `List.flatDyckWord k` is a `k`-Dyck word for every `k : ℕ`. -/
theorem List.isDyckWord_flatDyckWord (k : ℕ) : (List.flatDyckWord k).IsDyckWord k := by
  have hnodup := flatMap_pairs_nodup (List.finRange k) (List.nodup_finRange k)
  have hmem : ∀ i : Fin k, ∀ b : Bool, (i, b) ∈ List.flatDyckWord k := fun i b ↦
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by cases b <;> simp⟩
  have hidx : ∀ i : Fin k, ∀ b : Bool,
      (List.flatDyckWord k).idxOf (i, b) = 2 * i.1 + (if b then 0 else 1) := fun i b ↦ by
    rw [List.flatDyckWord, idxOf_flatMap_pairs _ i b (List.mem_finRange i), List.idxOf_finRange]
  refine ⟨fun i b ↦ List.count_eq_one_of_mem hnodup (hmem i b), fun i ↦ ?_, fun i j h₁ h₂ ↦ ?_⟩
  · simp only [hidx, ↓reduceIte, Bool.false_eq_true]; omega
  · simp only [hidx, ↓reduceIte, Bool.false_eq_true] at h₁ h₂; omega

/-- Positive witness: every `k : ℕ` admits a `k`-Dyck word. -/
theorem List.exists_isDyckWord (k : ℕ) : ∃ w : List (Fin k × Bool), w.IsDyckWord k :=
  ⟨List.flatDyckWord k, List.isDyckWord_flatDyckWord k⟩

/-- Negative witness: `[(0, false), (0, true)]` is not a `1`-Dyck word. -/
theorem List.not_isDyckWord_close_first :
    ¬ ([(0, false), (0, true)] : List (Fin 1 × Bool)).IsDyckWord 1 := fun hw ↦ by
  have h := hw.idxOf_open_lt_close 0; simp at h

/-- Negative witness: the crossing word `[_0 [_1 ]_0 ]_1` is not a `2`-Dyck word. -/
theorem List.not_isDyckWord_crossing :
    ¬ ([(0, true), (1, true), (0, false), (1, false)] : List (Fin 2 × Bool)).IsDyckWord 2 := by
  intro hw; have h := (hw.wellNested (i := 0) (j := 1) (by simp) (by simp)).2; simp at h

/-- For every `k > 0`, there exists a word of length `2 * k` that is not a `k`-Dyck word. -/
theorem List.exists_not_isDyckWord {k : ℕ} (hk : 0 < k) :
    ∃ w : List (Fin k × Bool), w.length = 2 * k ∧ ¬ w.IsDyckWord k :=
  ⟨List.replicate (2 * k) (⟨0, hk⟩, false), by simp, fun hw ↦ by
    have h := hw.count_eq_one ⟨0, hk⟩ true; simp [List.count_replicate] at h⟩

private theorem list_eq_cons_append_last {α : Type*} :
    ∀ (l : List α) (_ : 2 ≤ l.length) (a b : α),
      l[0]? = some a → l[l.length - 1]? = some b → ∃ mid : List α, l = a :: mid ++ [b]
  | [], hlen, _, _, _, _ | [_], hlen, _, _, _, _ => by simp at hlen
  | _ :: y :: xs, _, a, b, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha
    have hne : y :: xs ≠ [] := List.cons_ne_nil y xs
    have hlast : (y :: xs).getLast hne = b := by
      rw [List.getLast_eq_getElem]
      have hb' : (y :: xs)[(y :: xs).length - 1]? = some b := by simpa [List.length_cons] using hb
      rw [List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)]
        at hb'
      exact Option.some.inj hb'
    exact ⟨(y :: xs).dropLast, by
      have heq := List.dropLast_append_getLast hne; rw [hlast] at heq
      rw [List.cons_append, heq]⟩

private theorem take_mem_iff_idxOf_lt {α : Type*} [BEq α] [LawfulBEq α]
    {w : List α} (hnodup : w.Nodup) {x : α} {m : ℕ} (hm : m ≤ w.length) :
    x ∈ w.take m ↔ w.idxOf x < m :=
  ⟨fun hmem ↦ by
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
      rw [List.length_take, Nat.min_eq_left hm] at hj; rw [List.getElem_take] at hget
      have : w.idxOf x = j := by rw [← hget, List.Nodup.idxOf_getElem hnodup]
      omega,
    fun hlt ↦ List.mem_iff_getElem.mpr ⟨w.idxOf x, by
      rw [List.length_take, Nat.min_eq_left hm]; exact hlt,
      by rw [List.getElem_take, List.getElem_idxOf (lt_of_lt_of_le hlt hm)]⟩⟩

/-- Structural decomposition of any nonempty `k`-Dyck word: either a single outer pair
`(i₀, true) :: mid ++ [(i₀, false)]`, or a disjoint factorization `w = left ++ right` with
`left = (i₀, true) :: mid ++ [(i₀, false)]` and each `j : Fin k` wholly in `left` or `right`. -/
theorem List.IsDyckWord.decomp {k : ℕ} {w : List (Fin k × Bool)}
    (hw : w.IsDyckWord k) (hne : w ≠ []) :
    (∃ i₀ : Fin k, ∃ mid : List (Fin k × Bool), w = (i₀, true) :: mid ++ [(i₀, false)]) ∨
    (∃ i₀ : Fin k, ∃ mid left right : List (Fin k × Bool),
      w = left ++ right ∧ left = (i₀, true) :: mid ++ [(i₀, false)] ∧
      left ≠ [] ∧ right ≠ [] ∧
      (∀ j : Fin k,
        ((∀ b : Bool, (j, b) ∈ left) ∧ (∀ b : Bool, (j, b) ∉ right)) ∨
        ((∀ b : Bool, (j, b) ∉ left) ∧ (∀ b : Bool, (j, b) ∈ right)))) := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hne
  have hx₀_true : w[0].2 = true := by
    by_contra hfalse
    have hidx : w.idxOf (w[0].1, false) = 0 := by
      have : w[0] = (w[0].1, false) := Prod.ext rfl (Bool.eq_false_iff.mpr hfalse)
      rw [← this, List.Nodup.idxOf_getElem hw.nodup]
    have := hw.idxOf_open_lt_close w[0].1; omega
  let i₀ : Fin k := w[0].1
  have hw0 : w[0] = (i₀, true) := Prod.ext rfl hx₀_true
  have hidx_open : w.idxOf (i₀, true) = 0 := by rw [← hw0, List.Nodup.idxOf_getElem hw.nodup]
  let p : ℕ := w.idxOf (i₀, false)
  have hp_pos : 0 < p := hidx_open ▸ hw.idxOf_open_lt_close i₀
  have hp_lt : p < w.length := hw.idxOf_lt (i₀, false)
  let left := w.take (p + 1); let right := w.drop (p + 1)
  have hsplit : w = left ++ right := (List.take_append_drop (p + 1) w).symm
  have hleft_len : left.length = p + 1 := List.length_take_of_le hp_lt
  have hleft0 : left[0]? = some (i₀, true) := by
    simp only [left, List.getElem?_take, Nat.zero_lt_succ, ↓reduceIte]
    rw [List.getElem?_eq_getElem hpos, hw0]
  have hleft_last : left[left.length - 1]? = some (i₀, false) := by
    rw [hleft_len, Nat.add_sub_cancel]
    simp only [left, List.getElem?_take, Nat.lt_succ_self, ↓reduceIte]
    rw [List.getElem?_eq_getElem hp_lt]; exact congrArg some (hw.getElem_idxOf (i₀, false))
  obtain ⟨mid, hmid⟩ := list_eq_cons_append_last left (by omega) (i₀, true) (i₀, false)
    hleft0 hleft_last
  by_cases hfull : p + 1 = w.length
  · have hright_nil : right = [] := List.drop_eq_nil_of_le (by omega)
    exact Or.inl ⟨i₀, mid, by rw [hsplit, hright_nil, List.append_nil, hmid]⟩
  · have hleft_ne : left ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hright_ne : right ≠ [] := fun hnil ↦ by
      have := congrArg List.length hnil
      simp only [right, List.length_drop, List.length_nil] at this; omega
    refine Or.inr ⟨i₀, mid, left, right, hsplit, hmid, hleft_ne, hright_ne, fun j ↦ ?_⟩
    have hnodup_lr := List.nodup_append.mp (hsplit ▸ hw.nodup)
    have hmem_lr : ∀ x : Fin k × Bool, x ∈ left ∨ x ∈ right := fun x ↦ by
      simpa [← List.mem_append, ← hsplit] using hw.mem x
    have h_in_left : ∀ x : Fin k × Bool, x ∈ left ↔ w.idxOf x < p + 1 := fun x ↦
      take_mem_iff_idxOf_lt hw.nodup (Nat.succ_le_of_lt hp_lt)
    by_cases hji : j = i₀
    · subst hji
      exact Or.inl ⟨fun b ↦ by cases b <;> rw [h_in_left] <;> omega,
        fun b hb ↦ hnodup_lr.2.2 _ (by cases b <;> rw [h_in_left] <;> omega) _ hb rfl⟩
    · have hne_open : w.idxOf (j, true) ≠ 0 := fun h ↦
        hji (congrArg Prod.fst (hw.idxOf_inj.mp (h.trans hidx_open.symm)))
      have hne_close : w.idxOf (j, true) ≠ p := fun h ↦
        Bool.noConfusion (congrArg Prod.snd (hw.idxOf_inj.mp h))
      rcases Nat.lt_or_gt_of_ne hne_close with hlt_p | hgt_p
      · have hj_close_lt : w.idxOf (j, false) < p := (hw.wellNested (by omega) hlt_p).2
        exact Or.inl ⟨fun b ↦ by cases b <;> rw [h_in_left] <;> omega,
          fun b hb ↦ hnodup_lr.2.2 _ (by cases b <;> rw [h_in_left] <;> omega) _ hb rfl⟩
      · have hj_close_gt : p + 1 ≤ w.idxOf (j, false) := by
          have := hw.idxOf_open_lt_close j; omega
        exact Or.inr ⟨fun b hb ↦ by rw [h_in_left] at hb; cases b <;> omega,
          fun b ↦ (hmem_lr (j, b)).resolve_left (by rw [h_in_left]; cases b <;> omega)⟩

end DyckWords

section DyckLoops

/-- A `k`-Dyck loop over `α` with `k`-Dyck skeleton, iterated bracket words, and `2 * k + 1`
interleaved filler words. -/
@[ext]
structure DyckLoop (α : Type*) (k : ℕ) where
  /-- The underlying `k`-Dyck bracket skeleton. -/
  skeleton : List (Fin k × Bool)
  /-- Word substituted for the opening bracket `[_i`. -/
  openWord : Fin k → List α
  /-- Word substituted for the closing bracket `]_i`. -/
  closeWord : Fin k → List α
  /-- Fixed filler words `w_0, ..., w_{2k}` placed between the brackets. -/
  filler : Fin (2 * k + 1) → List α
  /-- Proof that `skeleton` is a valid `k`-Dyck word. -/
  isDyck : skeleton.IsDyckWord k

namespace DyckLoop
variable {α M G : Type*} {k : ℕ}

/-- Iterated word attached to a bracket token `(i, b)`. -/
def tokenWord (L : DyckLoop α k) (p : Fin k × Bool) : List α :=
  if p.2 then L.openWord p.1 else L.closeWord p.1

theorem tokenWord_def (L : DyckLoop α k) (p : Fin k × Bool) :
    L.tokenWord p = if p.2 then L.openWord p.1 else L.closeWord p.1 := rfl

@[simp, grind =] theorem tokenWord_true (L : DyckLoop α k) (i : Fin k) :
    L.tokenWord (i, true) = L.openWord i := rfl

@[simp, grind =] theorem tokenWord_false (L : DyckLoop α k) (i : Fin k) :
    L.tokenWord (i, false) = L.closeWord i := rfl

/-- Total length of the fixed filler words in `L`. -/
def baseLength (L : DyckLoop α k) : ℕ := ∑ j : Fin (2 * k + 1), (L.filler j).length

theorem baseLength_def (L : DyckLoop α k) :
    L.baseLength = ∑ j : Fin (2 * k + 1), (L.filler j).length := rfl

/-- Combined length `|u_i| + |v_i|` of the `i`-th iterated bracket pair in `L`. -/
def pairLength (L : DyckLoop α k) (i : Fin k) : ℕ :=
  (L.openWord i).length + (L.closeWord i).length

theorem pairLength_def (L : DyckLoop α k) (i : Fin k) :
    L.pairLength i = (L.openWord i).length + (L.closeWord i).length := rfl

/-- Evaluation of `L` at `n : Fin k → ℕ`, interleaving fillers with repeated token words. -/
def eval (L : DyckLoop α k) (n : Fin k → ℕ) : List α :=
  (List.ofFn fun r : Fin (2 * k) ↦
    let p := L.skeleton[r.1]'(by rw [L.isDyck.length_eq]; exact r.isLt)
    L.filler r.castSucc ++ (List.replicate (n p.1) (L.tokenWord p)).flatten).flatten ++
    L.filler (Fin.last (2 * k))

theorem eval_def (L : DyckLoop α k) (n : Fin k → ℕ) :
    L.eval n =
      (List.ofFn fun r : Fin (2 * k) ↦
        let p := L.skeleton[r.1]'(by rw [L.isDyck.length_eq]; exact r.isLt)
        L.filler r.castSucc ++ (List.replicate (n p.1) (L.tokenWord p)).flatten).flatten ++
        L.filler (Fin.last (2 * k)) := rfl

@[simp, grind =] theorem eval_zero (L : DyckLoop α 0) (n : Fin 0 → ℕ) :
    L.eval n = L.filler 0 := by simp [eval_def]

/-- The formal language generated by `L`. -/
def language (L : DyckLoop α k) : Language α := Set.range L.eval

theorem language_def (L : DyckLoop α k) : L.language = Set.range L.eval := rfl

@[simp, grind =] theorem mem_language_iff (L : DyckLoop α k) (w : List α) :
    w ∈ L.language ↔ ∃ n : Fin k → ℕ, L.eval n = w := Set.mem_range

private def fillerAt (filler : Fin (2 * k + 1) → List α) (j : ℕ) : List α :=
  if hj : j < 2 * k + 1 then filler ⟨j, hj⟩ else []

private theorem fillerAt_lt (filler : Fin (2 * k + 1) → List α) {j : ℕ} (hj : j < 2 * k + 1) :
    fillerAt filler j = filler ⟨j, hj⟩ := by simp [fillerAt, hj]

private def evalPrefix (openWord closeWord : Fin k → List α) (n : Fin k → ℕ)
    (f : ℕ → List α) (idx : ℕ) : List (Fin k × Bool) → List α
  | [] => []
  | p :: sk =>
    f idx ++ (List.replicate (n p.1) (if p.2 then openWord p.1 else closeWord p.1)).flatten ++
      evalPrefix openWord closeWord n f (idx + 1) sk

private theorem evalPrefix_append (openWord closeWord : Fin k → List α) (n : Fin k → ℕ)
    (f : ℕ → List α) (idx : ℕ) (left right : List (Fin k × Bool)) :
    evalPrefix openWord closeWord n f idx (left ++ right) =
      evalPrefix openWord closeWord n f idx left ++
        evalPrefix openWord closeWord n f (idx + left.length) right := by
  induction left generalizing idx with
  | nil => simp [evalPrefix]
  | cons _ left ih =>
    simp only [List.cons_append, evalPrefix, List.length_cons]
    rw [ih (idx + 1), show idx + (left.length + 1) = idx + 1 + left.length by omega]
    simp only [List.append_assoc]

private theorem evalPrefix_eq_flatten_ofFn (openWord closeWord : Fin k → List α) (n : Fin k → ℕ)
    (f : ℕ → List α) (idx : ℕ) (sk : List (Fin k × Bool)) :
    evalPrefix openWord closeWord n f idx sk =
      (List.ofFn fun r : Fin sk.length ↦
        f (idx + r.1) ++
          (List.replicate (n sk[r].1)
            (if sk[r].2 then openWord sk[r].1 else closeWord sk[r].1)).flatten).flatten := by
  induction sk generalizing idx with
  | nil => simp [evalPrefix]
  | cons _ sk ih =>
    simp only [evalPrefix, List.length_cons, List.ofFn_succ, List.flatten_cons, Fin.val_zero,
      Nat.add_zero, Fin.val_succ, List.append_assoc]
    rw [ih (idx + 1)]
    refine congrArg (fun (xs : List (List α)) ↦ _ ++ (_ ++ xs.flatten))
      (congrArg List.ofFn (funext fun r ↦ ?_))
    simp [show idx + 1 + r.1 = idx + (r.1 + 1) by omega]

private theorem eval_eq_evalPrefix (L : DyckLoop α k) (n : Fin k → ℕ) :
    L.eval n =
      evalPrefix L.openWord L.closeWord n (fillerAt L.filler) 0 L.skeleton ++
        L.filler (Fin.last (2 * k)) := by
  rw [eval_def, evalPrefix_eq_flatten_ofFn]
  refine congrArg (fun (xs : List (List α)) ↦ xs.flatten ++ _) ?_
  rw [List.ofFn_congr L.isDyck.length_eq]
  refine congrArg List.ofFn (funext fun r ↦ ?_)
  have hr : r.1 < 2 * k + 1 := Nat.lt_succ_of_lt r.isLt
  simp only [Nat.zero_add, fillerAt_lt L.filler hr, tokenWord_def, Fin.val_cast, Fin.getElem_fin]
  exact congrArg (fun x ↦ L.filler x ++ _) (Fin.ext rfl)

private theorem evalPrefix_eq_of_eq_on (openWord closeWord : Fin k → List α)
    {n₁ n₂ : Fin k → ℕ} (f : ℕ → List α) (idx : ℕ) :
    ∀ sk : List (Fin k × Bool), (∀ p ∈ sk, n₁ p.1 = n₂ p.1) →
      evalPrefix openWord closeWord n₁ f idx sk = evalPrefix openWord closeWord n₂ f idx sk
  | [], _ => rfl
  | p :: sk, h => by
    simp only [evalPrefix]
    rw [h p List.mem_cons_self, evalPrefix_eq_of_eq_on openWord closeWord f (idx + 1) sk
      fun q hq ↦ h q (List.mem_cons_of_mem p hq)]

/-- Modifying `n` where both `L.openWord i = []` and `L.closeWord i = []` preserves `L.eval n`. -/
theorem eval_eq_of_eq_on_nonempty (L : DyckLoop α k) {n₁ n₂ : Fin k → ℕ}
    (h : ∀ i : Fin k, L.openWord i ≠ [] ∨ L.closeWord i ≠ [] → n₁ i = n₂ i) :
    L.eval n₁ = L.eval n₂ := by
  have hstep : ∀ (idx : ℕ) (sk : List (Fin k × Bool)),
      evalPrefix L.openWord L.closeWord n₁ (fillerAt L.filler) idx sk =
        evalPrefix L.openWord L.closeWord n₂ (fillerAt L.filler) idx sk := fun idx sk ↦ by
    induction sk generalizing idx with
    | nil => rfl
    | cons p sk ih =>
      simp only [evalPrefix]; rw [ih (idx + 1)]; congr 2
      by_cases hne : L.openWord p.1 ≠ [] ∨ L.closeWord p.1 ≠ []
      · rw [h p.1 hne]
      · push Not at hne; cases p.2 <;> simp [hne.1, hne.2]
  simp only [eval_eq_evalPrefix]; rw [hstep]

private theorem length_evalPrefix (openWord closeWord : Fin k → List α) (n : Fin k → ℕ)
    (f : ℕ → List α) (idx : ℕ) (sk : List (Fin k × Bool)) :
    (evalPrefix openWord closeWord n f idx sk).length =
      (∑ j : Fin sk.length, (f (idx + j.1)).length) +
        (sk.map fun p ↦ n p.1 * (if p.2 then openWord p.1 else closeWord p.1).length).sum := by
  induction sk generalizing idx with
  | nil => simp [evalPrefix]
  | cons _ sk ih =>
    simp only [evalPrefix, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.length_cons, List.map_cons, List.sum_cons,
      Fin.sum_univ_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ]
    rw [ih (idx + 1)]
    simp only [show ∀ j : Fin sk.length, idx + 1 + j.1 = idx + (j.1 + 1) by intro; omega]; omega

/-- Exact affine length formula `(L.eval n).length = L.baseLength + ∑ i, n i * L.pairLength i`. -/
theorem length_eval (L : DyckLoop α k) (n : Fin k → ℕ) :
    (L.eval n).length = L.baseLength + ∑ i : Fin k, n i * L.pairLength i := by
  have hlen : L.skeleton.length = 2 * k := L.isDyck.length_eq
  have hfill :
      (∑ j : Fin L.skeleton.length, (fillerAt L.filler (0 + j.1)).length) +
          (L.filler (Fin.last (2 * k))).length = L.baseLength := by
    rw [baseLength_def, Fin.sum_univ_castSucc]; congr 1; rw [← Fin.sum_congr' _ hlen]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.zero_add, fillerAt_lt L.filler (Nat.lt_succ_of_lt (by rw [← hlen]; exact j.isLt))]
    exact congrArg (fun x ↦ (L.filler x).length) (Fin.ext rfl)
  have hmem : L.skeleton.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x ↦ List.mem_toFinset.mpr (L.isDyck.mem x)
  have htok :
      (L.skeleton.map fun p ↦
          n p.1 * (if p.2 then L.openWord p.1 else L.closeWord p.1).length).sum =
        ∑ i : Fin k, n i * L.pairLength i := by
    rw [← List.sum_toFinset _ L.isDyck.nodup, hmem, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [pairLength_def, Nat.mul_add]
  rw [eval_eq_evalPrefix, List.length_append, length_evalPrefix, Nat.add_assoc,
    Nat.add_comm _ (L.filler _).length, ← Nat.add_assoc, hfill, htok]

private theorem map_ofList_flatten_replicate [Monoid M] (φ : FreeMonoid α →* M)
    (m : ℕ) (w : List α) :
    φ (FreeMonoid.ofList (List.replicate m w).flatten) = φ (FreeMonoid.ofList w) ^ m := by
  induction m with
  | zero => simp
  | succ m => simp [List.replicate_succ, List.flatten_cons, pow_succ']

private theorem map_evalPrefix_eq_prod [Monoid M] (φ : FreeMonoid α →* M)
    (openWord closeWord : Fin k → List α) (n : Fin k → ℕ) (f : ℕ → List α)
    (idx : ℕ) (sk : List (Fin k × Bool)) :
    φ (FreeMonoid.ofList (evalPrefix openWord closeWord n f idx sk)) =
      (List.ofFn fun r : Fin sk.length ↦
        φ (FreeMonoid.ofList (f (idx + r.1))) *
          φ (FreeMonoid.ofList (if sk[r].2 then openWord sk[r].1 else closeWord sk[r].1)) ^
            n sk[r].1).prod := by
  induction sk generalizing idx with
  | nil => simp [evalPrefix]
  | cons _ sk ih =>
    simp only [evalPrefix, FreeMonoid.ofList_append, map_mul, map_ofList_flatten_replicate,
      List.length_cons, List.ofFn_succ, List.prod_cons, Fin.val_zero, Nat.add_zero,
      Fin.val_succ, mul_assoc]
    rw [ih (idx + 1)]
    refine congrArg (fun (xs : List M) ↦ _ * (_ * xs.prod))
      (congrArg List.ofFn (funext fun r ↦ ?_))
    simp [show idx + (r.1 + 1) = idx + 1 + r.1 by omega]

/-- Exact interleaved monoid evaluation law for `DyckLoop.eval`. -/
theorem map_eval_eq_prod [Monoid M] (φ : FreeMonoid α →* M) (L : DyckLoop α k)
    (n : Fin k → ℕ) :
    φ (FreeMonoid.ofList (L.eval n)) =
      (List.ofFn fun r : Fin (2 * k) ↦
        let p := L.skeleton[r.1]'(by rw [L.isDyck.length_eq]; exact r.isLt)
        φ (FreeMonoid.ofList (L.filler r.castSucc)) *
          φ (FreeMonoid.ofList (L.tokenWord p)) ^ n p.1).prod *
        φ (FreeMonoid.ofList (L.filler (Fin.last (2 * k)))) := by
  rw [eval_eq_evalPrefix, FreeMonoid.ofList_append, map_mul, map_evalPrefix_eq_prod]
  refine congrArg (fun (xs : List M) ↦ xs.prod * _) ?_
  rw [List.ofFn_congr L.isDyck.length_eq]
  refine congrArg List.ofFn (funext fun r ↦ ?_)
  have hr : r.1 < 2 * k + 1 := Nat.lt_succ_of_lt r.isLt
  simp only [Nat.zero_add, fillerAt_lt L.filler hr, tokenWord_def, Fin.val_cast, Fin.getElem_fin]
  exact congrArg (fun x ↦ φ (FreeMonoid.ofList (L.filler x)) * _) (Fin.ext rfl)

private theorem mid_ne_outer {k : ℕ} {sk mid : List (Fin k × Bool)} {i₀ : Fin k}
    (hnodup : sk.Nodup) (hsk : sk = (i₀, true) :: mid ++ [(i₀, false)]) :
    ∀ p ∈ mid, p.1 ≠ i₀ := fun p hp hpi ↦ by
  have hnd : ((i₀, true) :: mid ++ [(i₀, false)]).Nodup := hsk ▸ hnodup
  rcases Bool.dichotomy p.2 with hpf | hpt
  · exact (List.nodup_append.mp hnd).2.2 _ (List.mem_cons_of_mem _ ((Prod.ext hpi hpf :
      p = (i₀, false)) ▸ hp)) _ List.mem_cons_self rfl
  · exact (List.nodup_cons.mp hnd).1 (List.mem_append.mpr (Or.inl ((Prod.ext hpi hpt :
      p = (i₀, true)) ▸ hp)))

/-- Monoid evaluation law for a `k`-Dyck loop with a single outer bracket pair. -/
theorem map_eval_single_outer_monoid [Monoid M] (φ : FreeMonoid α →* M) (L : DyckLoop α k)
    {i₀ : Fin k} {mid : List (Fin k × Bool)}
    (hsk : L.skeleton = (i₀, true) :: mid ++ [(i₀, false)]) :
    ∃ inner : (Fin k → ℕ) → M,
      (∀ n₁ n₂ : Fin k → ℕ, (∀ j ≠ i₀, n₁ j = n₂ j) → inner n₁ = inner n₂) ∧
      ∀ n : Fin k → ℕ,
        φ (FreeMonoid.ofList (L.eval n)) =
          φ (FreeMonoid.ofList (L.filler 0)) *
            φ (FreeMonoid.ofList (L.openWord i₀)) ^ n i₀ * inner n *
            φ (FreeMonoid.ofList (L.closeWord i₀)) ^ n i₀ *
            φ (FreeMonoid.ofList (L.filler (Fin.last (2 * k)))) :=
  ⟨fun n ↦ φ (FreeMonoid.ofList
      (evalPrefix L.openWord L.closeWord n (fillerAt L.filler) 1 mid ++
        fillerAt L.filler (1 + mid.length))),
    fun _ _ hagree ↦ congrArg (fun x ↦ φ (FreeMonoid.ofList (x ++ _)))
      (evalPrefix_eq_of_eq_on _ _ _ _ mid fun p hp ↦
        hagree p.1 (mid_ne_outer L.isDyck.nodup hsk p hp)),
    fun n ↦ by
      have hkpos : 0 < 2 * k + 1 := Nat.succ_pos _
      rw [eval_eq_evalPrefix, hsk]
      simp only [List.cons_append, evalPrefix, ↓reduceIte, Bool.false_eq_true, evalPrefix_append,
        fillerAt_lt L.filler hkpos, List.append_nil, FreeMonoid.ofList_append, map_mul,
        map_ofList_flatten_replicate, mul_assoc]
      rw [show (⟨0, hkpos⟩ : Fin (2 * k + 1)) = 0 from Fin.ext rfl]⟩

/-- Prefix-suffix monoid evaluation law for `L.skeleton = left ++ right`. -/
theorem map_eval_split_monoid [Monoid M] (φ : FreeMonoid α →* M) (L : DyckLoop α k)
    {left right : List (Fin k × Bool)} (hsk : L.skeleton = left ++ right) :
    ∃ g₁ g₂ : (Fin k → ℕ) → M,
      (∀ n₁ n₂ : Fin k → ℕ, (∀ i, (∃ b, (i, b) ∈ left) → n₁ i = n₂ i) → g₁ n₁ = g₁ n₂) ∧
      (∀ n₁ n₂ : Fin k → ℕ, (∀ i, (∃ b, (i, b) ∈ right) → n₁ i = n₂ i) → g₂ n₁ = g₂ n₂) ∧
      ∀ n : Fin k → ℕ, φ (FreeMonoid.ofList (L.eval n)) = g₁ n * g₂ n :=
  ⟨fun n ↦ φ (FreeMonoid.ofList (evalPrefix L.openWord L.closeWord n (fillerAt L.filler) 0 left)),
    fun n ↦ φ (FreeMonoid.ofList
      (evalPrefix L.openWord L.closeWord n (fillerAt L.filler) left.length right ++
        L.filler (Fin.last (2 * k)))),
    fun _ _ h ↦ congrArg (fun x ↦ φ (FreeMonoid.ofList x))
      (evalPrefix_eq_of_eq_on _ _ _ _ left fun p hp ↦ h p.1 ⟨p.2, hp⟩),
    fun _ _ h ↦ congrArg (fun x ↦ φ (FreeMonoid.ofList (x ++ _)))
      (evalPrefix_eq_of_eq_on _ _ _ _ right fun p hp ↦ h p.1 ⟨p.2, hp⟩),
    fun n ↦ by
      rw [eval_eq_evalPrefix, hsk, evalPrefix_append, Nat.zero_add, List.append_assoc,
        FreeMonoid.ofList_append, map_mul]⟩

/-- Ordered product of all `2 * k + 1` filler words under `φ : FreeMonoid α →* M`. -/
def totalFiller [Monoid M] (L : DyckLoop α k) (φ : FreeMonoid α →* M) : M :=
  ((List.finRange (2 * k + 1)).map fun j ↦ φ (FreeMonoid.ofList (L.filler j))).prod

theorem totalFiller_def [Monoid M] (L : DyckLoop α k) (φ : FreeMonoid α →* M) :
    L.totalFiller φ =
      ((List.finRange (2 * k + 1)).map fun j ↦ φ (FreeMonoid.ofList (L.filler j))).prod := rfl

/-- Ordered prefix product of the first `r` filler words under `φ : FreeMonoid α →* M`. -/
def prefFiller [Monoid M] (L : DyckLoop α k) (φ : FreeMonoid α →* M) (r : ℕ) : M :=
  (((List.finRange (2 * k + 1)).take r).map fun j ↦ φ (FreeMonoid.ofList (L.filler j))).prod

theorem prefFiller_def [Monoid M] (L : DyckLoop α k) (φ : FreeMonoid α →* M) (r : ℕ) :
    L.prefFiller φ r =
      (((List.finRange (2 * k + 1)).take r).map fun j ↦ φ (FreeMonoid.ofList (L.filler j))).prod :=
  rfl

@[simp, grind =] theorem prefFiller_zero [Monoid M] (L : DyckLoop α k) (φ : FreeMonoid α →* M) :
    L.prefFiller φ 0 = 1 := by simp [prefFiller_def]

@[simp, grind =]
theorem prefFiller_two_mul_add_one [Monoid M] (L : DyckLoop α k) (φ : FreeMonoid α →* M) :
    L.prefFiller φ (2 * k + 1) = L.totalFiller φ := by
  rw [prefFiller_def, totalFiller_def, List.take_of_length_le (by simp)]

private theorem prefFiller_succ [Monoid M] (L : DyckLoop α k) (φ : FreeMonoid α →* M)
    {r : ℕ} (hr : r < 2 * k + 1) :
    L.prefFiller φ (r + 1) = L.prefFiller φ r * φ (FreeMonoid.ofList (L.filler ⟨r, hr⟩)) := by
  have hr_len : r < (List.finRange (2 * k + 1)).length := by simpa using hr
  simp only [prefFiller_def]
  rw [List.take_add_one, List.getElem?_eq_getElem hr_len, Option.toList_some,
    List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    List.getElem_finRange]
  exact congrArg (fun x ↦ _ * φ (FreeMonoid.ofList (L.filler x))) (Fin.ext rfl)

private def conjPref [Group G] (L : DyckLoop α k) (φ : FreeMonoid α →* G)
    (n : Fin k → ℕ) (idx : ℕ) : List (Fin k × Bool) → G
  | [] => 1
  | p :: sk =>
    let a := L.prefFiller φ (idx + 1)
    (a * φ (FreeMonoid.ofList (L.tokenWord p)) * a⁻¹) ^ n p.1 * conjPref L φ n (idx + 1) sk

private theorem conjPref_eq_prod_ofFn [Group G] (L : DyckLoop α k) (φ : FreeMonoid α →* G)
    (n : Fin k → ℕ) (idx : ℕ) (sk : List (Fin k × Bool)) :
    conjPref L φ n idx sk =
      (List.ofFn fun r : Fin sk.length ↦
        (L.prefFiller φ (idx + r.1 + 1) * φ (FreeMonoid.ofList (L.tokenWord sk[r])) *
          (L.prefFiller φ (idx + r.1 + 1))⁻¹) ^ n sk[r].1).prod := by
  induction sk generalizing idx with
  | nil => simp [conjPref]
  | cons _ sk ih =>
    simp only [conjPref, List.length_cons, List.ofFn_succ, List.prod_cons, Fin.val_zero,
      Nat.add_zero, Fin.val_succ]
    rw [ih (idx + 1)]
    refine congrArg (fun (xs : List G) ↦ _ * xs.prod) (congrArg List.ofFn (funext fun r ↦ ?_))
    simp [show idx + 1 + r.1 + 1 = idx + (r.1 + 1) + 1 by omega]

private theorem group_conj_pow {G : Type*} [Group G] (a x : G) (m : ℕ) :
    (a * x * a⁻¹) ^ m = a * x ^ m * a⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc (a * x * a⁻¹) ^ (m + 1) = (a * x * a⁻¹) ^ m * (a * x * a⁻¹) := pow_succ _ m
      _ = (a * x ^ m * a⁻¹) * (a * x * a⁻¹) := by rw [ih]
      _ = a * x ^ (m + 1) * a⁻¹ := by simp [pow_succ, mul_assoc]

private theorem prefFiller_mul_evalPrefix [Group G] (L : DyckLoop α k) (φ : FreeMonoid α →* G)
    (n : Fin k → ℕ) :
    ∀ (idx : ℕ) (sk : List (Fin k × Bool)), idx + sk.length ≤ 2 * k →
      L.prefFiller φ idx * φ (FreeMonoid.ofList (evalPrefix L.openWord L.closeWord n
          (fillerAt L.filler) idx sk)) =
        conjPref L φ n idx sk * L.prefFiller φ (idx + sk.length)
  | idx, [], _ => by simp [evalPrefix, conjPref]
  | idx, p :: sk, hle => by
    have hidx : idx < 2 * k + 1 := by simp only [List.length_cons] at hle; omega
    have hih := prefFiller_mul_evalPrefix L φ n (idx + 1) sk
      (by simp only [List.length_cons] at hle; omega)
    simp only [evalPrefix, FreeMonoid.ofList_append, map_mul, map_ofList_flatten_replicate,
      conjPref, List.length_cons, fillerAt_lt L.filler hidx]
    set a := L.prefFiller φ (idx + 1)
    set x := φ (FreeMonoid.ofList (L.tokenWord p))
    have ha : L.prefFiller φ idx * φ (FreeMonoid.ofList (L.filler ⟨idx, hidx⟩)) = a :=
      (prefFiller_succ L φ hidx).symm
    have htok : (if p.2 then L.openWord p.1 else L.closeWord p.1) = L.tokenWord p := rfl
    have hconj : a * x ^ n p.1 = (a * x * a⁻¹) ^ n p.1 * a := by
      rw [group_conj_pow, inv_mul_cancel_right]
    rw [htok]
    calc
      L.prefFiller φ idx * (φ (FreeMonoid.ofList (L.filler ⟨idx, hidx⟩)) * x ^ n p.1 *
          φ (FreeMonoid.ofList (evalPrefix L.openWord L.closeWord n (fillerAt L.filler)
            (idx + 1) sk)))
        = (a * x ^ n p.1) *
            φ (FreeMonoid.ofList (evalPrefix L.openWord L.closeWord n (fillerAt L.filler)
              (idx + 1) sk)) := by rw [← mul_assoc, ← mul_assoc, ha]
      _ = (a * x * a⁻¹) ^ n p.1 *
            (a * φ (FreeMonoid.ofList (evalPrefix L.openWord L.closeWord n (fillerAt L.filler)
              (idx + 1) sk))) := by rw [hconj, mul_assoc]
      _ = (a * x * a⁻¹) ^ n p.1 * conjPref L φ n (idx + 1) sk *
            L.prefFiller φ (idx + (sk.length + 1)) := by
          rw [hih, show idx + 1 + sk.length = idx + (sk.length + 1) by omega, ← mul_assoc]

/-- Conjugated normal-form group evaluation law for `DyckLoop.eval`. -/
theorem map_eval_eq_conjProd_mul [Group G] (φ : FreeMonoid α →* G) (L : DyckLoop α k)
    (n : Fin k → ℕ) :
    φ (FreeMonoid.ofList (L.eval n)) =
      (List.ofFn fun r : Fin (2 * k) ↦
        let p := L.skeleton[r.1]'(by rw [L.isDyck.length_eq]; exact r.isLt)
        (L.prefFiller φ (r.1 + 1) * φ (FreeMonoid.ofList (L.tokenWord p)) *
          (L.prefFiller φ (r.1 + 1))⁻¹) ^ n p.1).prod * L.totalFiller φ := by
  have h1 := prefFiller_mul_evalPrefix L φ n 0 L.skeleton (by rw [L.isDyck.length_eq]; simp)
  simp only [prefFiller_zero, one_mul, Nat.zero_add, L.isDyck.length_eq] at h1
  rw [eval_eq_evalPrefix, FreeMonoid.ofList_append, map_mul, h1, mul_assoc,
    show Fin.last (2 * k) = ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ from rfl,
    ← prefFiller_succ L φ (Nat.lt_succ_self (2 * k)), prefFiller_two_mul_add_one]
  congr 1; rw [conjPref_eq_prod_ofFn, List.ofFn_congr L.isDyck.length_eq]
  refine congrArg List.prod (congrArg List.ofFn (funext fun r ↦ ?_)); simp

/-- Single-outer-pair conjugated group evaluation law for
`L.skeleton = (i₀, true) :: mid ++ [(i₀, false)]`. -/
theorem map_eval_single_outer_group [Group G] (φ : FreeMonoid α →* G) (L : DyckLoop α k)
    {i₀ : Fin k} {mid : List (Fin k × Bool)}
    (hsk : L.skeleton = (i₀, true) :: mid ++ [(i₀, false)]) :
    ∃ inner : (Fin k → ℕ) → G,
      (∀ n₁ n₂ : Fin k → ℕ, (∀ j ≠ i₀, n₁ j = n₂ j) → inner n₁ = inner n₂) ∧
      ∀ n : Fin k → ℕ,
        φ (FreeMonoid.ofList (L.eval n)) =
          (φ (FreeMonoid.ofList (L.filler 0)) * φ (FreeMonoid.ofList (L.openWord i₀)) *
              (φ (FreeMonoid.ofList (L.filler 0)))⁻¹) ^ n i₀ *
            inner n * L.totalFiller φ *
            ((φ (FreeMonoid.ofList (L.filler (Fin.last (2 * k)))))⁻¹ *
              φ (FreeMonoid.ofList (L.closeWord i₀)) *
              φ (FreeMonoid.ofList (L.filler (Fin.last (2 * k))))) ^ n i₀ := by
  obtain ⟨innerM, hind, hev⟩ := map_eval_single_outer_monoid φ L hsk
  set f₀ := φ (FreeMonoid.ofList (L.filler 0))
  set f₂ := φ (FreeMonoid.ofList (L.filler (Fin.last (2 * k))))
  refine ⟨fun n ↦ f₀ * innerM n * f₂ * (L.totalFiller φ)⁻¹,
    fun n₁ n₂ h ↦ by simp [hind n₁ n₂ h], fun n ↦ ?_⟩
  have h2 := group_conj_pow f₂⁻¹ (φ (FreeMonoid.ofList (L.closeWord i₀))) (n i₀)
  rw [inv_inv] at h2; rw [hev n, group_conj_pow, h2]; simp [mul_assoc]

/-- Disjoint-factorization conjugated group evaluation law for `L.skeleton = left ++ right`. -/
theorem map_eval_split_group [Group G] (φ : FreeMonoid α →* G) (L : DyckLoop α k)
    {left right : List (Fin k × Bool)} (hsk : L.skeleton = left ++ right) :
    ∃ g₁ g₂ : (Fin k → ℕ) → G,
      (∀ n₁ n₂ : Fin k → ℕ, (∀ i, (∃ b, (i, b) ∈ left) → n₁ i = n₂ i) → g₁ n₁ = g₁ n₂) ∧
      (∀ n₁ n₂ : Fin k → ℕ, (∀ i, (∃ b, (i, b) ∈ right) → n₁ i = n₂ i) → g₂ n₁ = g₂ n₂) ∧
      ∀ n : Fin k → ℕ, φ (FreeMonoid.ofList (L.eval n)) = g₁ n * g₂ n * L.totalFiller φ := by
  obtain ⟨g₁, g₂, h1, h2, hev⟩ := map_eval_split_monoid φ L hsk
  exact ⟨g₁, fun n ↦ g₂ n * (L.totalFiller φ)⁻¹, h1,
    fun n₁ n₂ h ↦ by simp [h2 n₁ n₂ h], fun n ↦ by simp [hev n, mul_assoc]⟩

end DyckLoop

end DyckLoops

section PolySlender

variable {α : Type*}

/-- A language `L` is `k`-poly-slender if `Nat.card {w ∈ L | w.length = n} ≤ C * n ^ k`. -/
def Language.IsPolySlender (k : ℕ) (L : Language α) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.card {w : List α | w ∈ L ∧ w.length = n} ≤ C * n ^ k

theorem Language.isPolySlender_def (k : ℕ) (L : Language α) :
    L.IsPolySlender k =
      (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.card {w : List α | w ∈ L ∧ w.length = n} ≤ C * n ^ k) := rfl

@[simp, grind =] theorem Language.isPolySlender_iff (k : ℕ) (L : Language α) :
    L.IsPolySlender k ↔
      ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.card {w : List α | w ∈ L ∧ w.length = n} ≤ C * n ^ k :=
  Iff.rfl

/-- Ball-growth `k`-poly-slenderness: `Nat.card {w ∈ L | w.length ≤ n} ≤ C * n ^ k`. -/
def Language.IsPolySlenderBall (k : ℕ) (L : Language α) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.card {w : List α | w ∈ L ∧ w.length ≤ n} ≤ C * n ^ k

theorem Language.isPolySlenderBall_def (k : ℕ) (L : Language α) :
    L.IsPolySlenderBall k =
      (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.card {w : List α | w ∈ L ∧ w.length ≤ n} ≤ C * n ^ k) := rfl

@[simp, grind =] theorem Language.isPolySlenderBall_iff (k : ℕ) (L : Language α) :
    L.IsPolySlenderBall k ↔
      ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.card {w : List α | w ∈ L ∧ w.length ≤ n} ≤ C * n ^ k :=
  Iff.rfl

private theorem natCard_union_le {β : Type*} {A B : Set β} (hAB : (A ∪ B).Finite) :
    Nat.card (A ∪ B : Set β) ≤ Nat.card A + Nat.card B := by
  classical
  have hA := hAB.subset Set.subset_union_left; have hB := hAB.subset Set.subset_union_right
  rw [Nat.card_eq_card_finite_toFinset hAB, Nat.card_eq_card_finite_toFinset hA,
    Nat.card_eq_card_finite_toFinset hB]
  have hsub : hAB.toFinset ⊆ hA.toFinset ∪ hB.toFinset := fun x hx ↦
    (hAB.mem_toFinset.mp hx).elim (fun hxA ↦ Finset.mem_union_left _ (hA.mem_toFinset.mpr hxA))
      (fun hxB ↦ Finset.mem_union_right _ (hB.mem_toFinset.mpr hxB))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem natCard_subsingleton_le_one {β : Type*} {A : Set β} (hA : A.Subsingleton) :
    Nat.card A ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have heq : A = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun _ hy ↦ hA hy hx⟩
    simp [heq]

/-- Sphere `k`-poly-slenderness implies ball `(k + 1)`-poly-slenderness. -/
theorem Language.IsPolySlender.isPolySlenderBall {k : ℕ} {L : Language α}
    (h : L.IsPolySlender k) : L.IsPolySlenderBall (k + 1) := by
  obtain ⟨C, hC⟩ := h; refine ⟨C + 1, fun n hn ↦ ?_⟩
  by_cases hfin : {w : List α | w ∈ L ∧ w.length ≤ n}.Finite
  · have hind : ∀ m : ℕ, m ≤ n → {w : List α | w ∈ L ∧ w.length ≤ m}.Finite →
        Nat.card {w : List α | w ∈ L ∧ w.length ≤ m} ≤ 1 + m * (C * m ^ k) := by
      intro m hmn hfm
      induction m with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero]
        exact natCard_subsingleton_le_one (fun _ hu _ hv ↦
          (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hu.2)).trans
            (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hv.2)).symm)
      | succ m ih =>
        have heq : {w : List α | w ∈ L ∧ w.length ≤ m + 1} =
            {w : List α | w ∈ L ∧ w.length ≤ m} ∪ {w : List α | w ∈ L ∧ w.length = m + 1} := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_union]
          exact ⟨fun ⟨hL, hl⟩ ↦ (Nat.lt_or_eq_of_le hl).elim
            (fun hlt ↦ Or.inl ⟨hL, Nat.le_of_lt_succ hlt⟩) (fun heq' ↦ Or.inr ⟨hL, heq'⟩),
            fun hw ↦ hw.elim (fun ⟨hL, hl⟩ ↦ ⟨hL, Nat.le_succ_of_le hl⟩)
              (fun ⟨hL, hl⟩ ↦ ⟨hL, le_of_eq hl⟩)⟩
        have h1 := ih (Nat.le_of_succ_le hmn)
          (hfm.subset fun _ hw ↦ ⟨hw.1, Nat.le_succ_of_le hw.2⟩)
        have hle : Nat.card {w : List α | w ∈ L ∧ w.length ≤ m + 1} ≤
            Nat.card {w : List α | w ∈ L ∧ w.length ≤ m} +
              Nat.card {w : List α | w ∈ L ∧ w.length = m + 1} := by
          rw [heq]; exact natCard_union_le (heq ▸ hfm)
        have hpow : m ^ k ≤ (m + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ m) k
        calc
          Nat.card {w : List α | w ∈ L ∧ w.length ≤ m + 1}
            ≤ (1 + m * (C * m ^ k)) + C * (m + 1) ^ k :=
              hle.trans (Nat.add_le_add h1 (hC (m + 1) (Nat.succ_pos m)))
          _ ≤ (1 + m * (C * (m + 1) ^ k)) + C * (m + 1) ^ k := by gcongr
          _ = 1 + (m + 1) * (C * (m + 1) ^ k) := by rw [Nat.add_assoc, ← Nat.succ_mul]
    have hpow1 : 1 ≤ n ^ (k + 1) := Nat.one_le_pow (k + 1) n hn
    calc
      Nat.card {w : List α | w ∈ L ∧ w.length ≤ n}
        ≤ 1 + n * (C * n ^ k) := hind n le_rfl hfin
      _ = 1 + C * n ^ (k + 1) := by
        rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm n C, Nat.mul_assoc]
      _ ≤ 1 * n ^ (k + 1) + C * n ^ (k + 1) := by
        rw [Nat.one_mul]; exact Nat.add_le_add_right hpow1 _
      _ = (C + 1) * n ^ (k + 1) := by rw [← Nat.add_mul, Nat.add_comm 1 C]
  · rw [Set.Infinite.card_eq_zero hfin]; exact Nat.zero_le _

/-- Monotonicity of `IsPolySlender` in `k`. -/
theorem Language.IsPolySlender.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {L : Language α}
    (h : L.IsPolySlender k₁) : L.IsPolySlender k₂ :=
  let ⟨C, hC⟩ := h
  ⟨C, fun n hn ↦ (hC n hn).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hn hk))⟩

/-- Monotonicity of `IsPolySlenderBall` in `k`. -/
theorem Language.IsPolySlenderBall.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {L : Language α}
    (h : L.IsPolySlenderBall k₁) : L.IsPolySlenderBall k₂ :=
  let ⟨C, hC⟩ := h
  ⟨C, fun n hn ↦ (hC n hn).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hn hk))⟩

/-- The empty language `0 : Language α` is `0`-poly-slender. -/
theorem Language.isPolySlender_zero : (0 : Language α).IsPolySlender 0 := ⟨0, fun _ _ ↦ by simp⟩

/-- The unit language `1 : Language α` (`{[]}`) is `0`-poly-slender. -/
theorem Language.isPolySlender_one : (1 : Language α).IsPolySlender 0 :=
  ⟨0, fun n hn ↦ by
    have : IsEmpty {w : List α | w ∈ (1 : Language α) ∧ w.length = n} :=
      ⟨fun ⟨w, hw1, hwn⟩ ↦ by rw [Language.mem_one] at hw1; subst hw1; simp at hwn; omega⟩
    rw [Nat.card_of_isEmpty]; exact Nat.zero_le _⟩

/-- Any singleton language `{w}` is `0`-poly-slender. -/
theorem Language.isPolySlender_singleton (w : List α) : ({w} : Language α).IsPolySlender 0 :=
  ⟨1, fun n _ ↦ by
    have hsub : ({u : List α | u ∈ ({w} : Language α) ∧ u.length = n}).Subsingleton :=
      fun _ hu _ hv ↦ (Set.mem_singleton_iff.mp hu.1).trans (Set.mem_singleton_iff.mp hv.1).symm
    simpa using natCard_subsingleton_le_one hsub⟩

/-- Finite union closure of `IsPolySlender`. -/
theorem Language.IsPolySlender.union {k : ℕ} {L₁ L₂ : Language α}
    (h₁ : L₁.IsPolySlender k) (h₂ : L₂.IsPolySlender k) : (L₁ + L₂).IsPolySlender k := by
  obtain ⟨C₁, hC₁⟩ := h₁; obtain ⟨C₂, hC₂⟩ := h₂; refine ⟨C₁ + C₂, fun n hn ↦ ?_⟩
  by_cases hfin : {w : List α | w ∈ L₁ + L₂ ∧ w.length = n}.Finite
  · have heq : {w : List α | w ∈ L₁ + L₂ ∧ w.length = n} =
        {w : List α | w ∈ L₁ ∧ w.length = n} ∪ {w : List α | w ∈ L₂ ∧ w.length = n} := by
      ext w; simp only [Set.mem_ofPred_eq, Language.mem_add, Set.mem_union]; tauto
    rw [heq]
    calc
      Nat.card ({w : List α | w ∈ L₁ ∧ w.length = n} ∪
          {w : List α | w ∈ L₂ ∧ w.length = n} : Set _)
        ≤ Nat.card {w : List α | w ∈ L₁ ∧ w.length = n} +
            Nat.card {w : List α | w ∈ L₂ ∧ w.length = n} := natCard_union_le (heq ▸ hfin)
      _ ≤ C₁ * n ^ k + C₂ * n ^ k := Nat.add_le_add (hC₁ n hn) (hC₂ n hn)
      _ = (C₁ + C₂) * n ^ k := (Nat.add_mul C₁ C₂ (n ^ k)).symm
  · rw [Set.Infinite.card_eq_zero hfin]; exact Nat.zero_le _

/-- Indexed finite union closure of `IsPolySlender`. -/
theorem Language.IsPolySlender.iSup_fin {k m : ℕ} {L : Fin m → Language α}
    (h : ∀ i : Fin m, (L i).IsPolySlender k) : (⨆ i : Fin m, L i).IsPolySlender k := by
  induction m with
  | zero =>
    have hempty : (⨆ i : Fin 0, L i) = 0 := by
      ext w; simp only [Language.mem_iSup, Language.notMem_zero, iff_false, not_exists]
      exact fun i ↦ i.elim0
    rw [hempty]; exact Language.isPolySlender_zero.mono (Nat.zero_le k)
  | succ m ih =>
    have hsplit : (⨆ i : Fin (m + 1), L i) = (⨆ i : Fin m, L i.castSucc) + L (Fin.last m) := by
      ext w; simp [Language.mem_add, Language.mem_iSup, Fin.exists_fin_succ']
    rw [hsplit]; exact (ih fun i ↦ h i.castSucc).union (h (Fin.last m))

/-- Over a finite alphabet `α`, `IsPolySlender` is downward-closed under language inclusion. -/
theorem Language.IsPolySlender.of_le [Finite α] {k : ℕ} {L₁ L₂ : Language α}
    (hsub : L₁ ≤ L₂) (h₂ : L₂.IsPolySlender k) : L₁.IsPolySlender k := by
  classical
  obtain ⟨C, hC⟩ := h₂; refine ⟨C, fun n hn ↦ ?_⟩; have := Fintype.ofFinite α
  have hfin₂ : {w : List α | w ∈ L₂ ∧ w.length = n}.Finite := by
    refine (Finset.univ.image (List.ofFn : (Fin n → α) → List α)).finite_toSet.subset
      fun w hw ↦ ?_
    rw [Set.mem_ofPred_eq] at hw; obtain ⟨_, hwn⟩ := hw; subst hwn
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨fun i ↦ w[i], Finset.mem_univ _, List.ofFn_get w⟩)
  have := hfin₂.to_subtype
  exact (Nat.card_le_card_of_injective
    (fun w : {w : List α | w ∈ L₁ ∧ w.length = n} ↦
      (⟨w.1, hsub w.2.1, w.2.2⟩ : {w : List α | w ∈ L₂ ∧ w.length = n}))
    fun _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : {w : List α | w ∈ L₂ ∧ w.length = n} → List α) h)).trans
    (hC n hn)

/-- Any finite language is `0`-poly-slender. -/
theorem Language.IsPolySlender.of_finite {S : Language α} (hS : (S : Set (List α)).Finite) :
    S.IsPolySlender 0 := by
  classical
  let T : Set (List α) := S; have hT : T.Finite := hS; have := hT.to_subtype
  refine ⟨hT.toFinset.card, fun n _ ↦ ?_⟩
  have hle : Nat.card {w : List α | w ∈ S ∧ w.length = n} ≤ Nat.card T :=
    Nat.card_le_card_of_injective (fun w : {w : List α | w ∈ S ∧ w.length = n} ↦
      (⟨w.1, w.2.1⟩ : T)) fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → List α) h)
  simpa [Nat.card_eq_card_finite_toFinset hT] using hle

private theorem dyckLoop_pairLength_pos {k : ℕ} (L : DyckLoop α k) {i : Fin k}
    (hi : L.openWord i ≠ [] ∨ L.closeWord i ≠ []) : 1 ≤ L.pairLength i := by
  rcases hi with ho | hc
  · rw [DyckLoop.pairLength_def]; exact Nat.le_add_right_of_le (List.length_pos_of_ne_nil ho)
  · rw [DyckLoop.pairLength_def]; exact Nat.le_add_left_of_le (List.length_pos_of_ne_nil hc)

private theorem dyckLoop_coord_le_length {k : ℕ} (L : DyckLoop α k) (n : Fin k → ℕ) {i : Fin k}
    (hpos : 1 ≤ L.pairLength i) : n i ≤ (L.eval n).length := by
  have hterm : n i * L.pairLength i ≤ ∑ j : Fin k, n j * L.pairLength j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ n j * L.pairLength j) (Finset.mem_univ i)]
    exact Nat.le_add_right _ _
  calc
    n i = n i * 1 := (Nat.mul_one _).symm
    _ ≤ n i * L.pairLength i := Nat.mul_le_mul_left (n i) hpos
    _ ≤ L.baseLength + ∑ j : Fin k, n j * L.pairLength j := hterm.trans (Nat.le_add_left _ _)
    _ = (L.eval n).length := (L.length_eval n).symm

private theorem dyckLoop_slice_subset_eval_image {k : ℕ} (L : DyckLoop α k) (m : ℕ) :
    let I : Finset (Fin k) := Finset.univ.filter fun i ↦ L.openWord i ≠ [] ∨ L.closeWord i ≠ []
    let S : Finset (Fin k → ℕ) :=
      (Fintype.piFinset fun _ ↦ Finset.range (m + 1)).filter fun n ↦
        (∀ i ∉ I, n i = 0) ∧ (L.eval n).length = m
    {w : List α | w ∈ L.language ∧ w.length = m} ⊆ L.eval '' (S : Set _) := by
  classical
  intro I S w ⟨hwL, hwm⟩; obtain ⟨n, rfl⟩ := (L.mem_language_iff w).mp hwL
  let n' : Fin k → ℕ := fun i ↦ if i ∈ I then n i else 0
  have heval : L.eval n' = L.eval n := L.eval_eq_of_eq_on_nonempty fun i hi ↦ by
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩; simp [n', hiI]
  refine ⟨n', ?_, heval⟩
  rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i ↦ ?_, fun i hiI ↦ by simp [n', hiI], heval ▸ hwm⟩
  rw [Finset.mem_range, Nat.lt_succ_iff]
  by_cases hiI : i ∈ I
  · simpa [n', hiI, hwm] using
      dyckLoop_coord_le_length L n (dyckLoop_pairLength_pos L (Finset.mem_filter.mp hiI).2)
  · simp [n', hiI]

/-- Every `k`-Dyck loop generates a language whose fixed-length slices are finite. -/
theorem DyckLoop.finite_slice_language {k : ℕ} (L : DyckLoop α k) (m : ℕ) :
    {w : List α | w ∈ L.language ∧ w.length = m}.Finite := by
  classical
  exact ((Finset.finite_toSet _).image L.eval).subset (dyckLoop_slice_subset_eval_image L m)

/-- Every `(k + 1)`-Dyck loop generates a `k`-poly-slender language. -/
theorem DyckLoop.isPolySlender_language {k : ℕ} (L : DyckLoop α (k + 1)) :
    L.language.IsPolySlender k := by
  classical
  let I : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun i ↦ L.openWord i ≠ [] ∨ L.closeWord i ≠ []
  refine ⟨2 ^ k, fun m hm ↦ ?_⟩
  let dom : Finset (Fin (k + 1) → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (m + 1)
  let S : Finset (Fin (k + 1) → ℕ) :=
    dom.filter fun n ↦ (∀ i ∉ I, n i = 0) ∧ (L.eval n).length = m
  have hcover := dyckLoop_slice_subset_eval_image L m
  have hcard_le_S : Nat.card {w : List α | w ∈ L.language ∧ w.length = m} ≤ S.card := by
    let T := S.image L.eval; have := T.finite_toSet.to_subtype
    have h1 := Nat.card_le_card_of_injective
      (fun w : {w : List α | w ∈ L.language ∧ w.length = m} ↦ (⟨w.1, by
        obtain ⟨x, hx, hxw⟩ := hcover w.2
        exact Finset.mem_image.mpr ⟨x, hx, hxw⟩⟩ : T))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → List α) h)
    have hT : Nat.card ↥T = T.card := by simp
    rw [hT] at h1; exact h1.trans Finset.card_image_le
  refine hcard_le_S.trans ?_
  by_cases hI : I.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hI; let rest := I.erase i₀
    let cod : Finset (↑rest → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (m + 1)
    have hinj : ∀ n₁ ∈ S, ∀ n₂ ∈ S,
        (fun j : ↑rest ↦ n₁ j.1) = (fun j : ↑rest ↦ n₂ j.1) → n₁ = n₂ := by
      intro n₁ hn₁ n₂ hn₂ hrest
      obtain ⟨_, hzero₁, hlen₁⟩ := Finset.mem_filter.mp hn₁
      obtain ⟨_, hzero₂, hlen₂⟩ := Finset.mem_filter.mp hn₂
      have hne_i₀ : ∀ j : Fin (k + 1), j ≠ i₀ → n₁ j = n₂ j := fun j hji ↦ by
        by_cases hjI : j ∈ I
        · exact congrFun hrest ⟨j, Finset.mem_erase.mpr ⟨hji, hjI⟩⟩
        · exact (hzero₁ j hjI).trans (hzero₂ j hjI).symm
      have hsum_eq :
          ∑ j : Fin (k + 1), n₁ j * L.pairLength j = ∑ j : Fin (k + 1), n₂ j * L.pairLength j := by
        have := hlen₁.trans hlen₂.symm; simp only [L.length_eval] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum_eq
      have hrest_sum :
          ∑ j ∈ Finset.univ.erase i₀, n₁ j * L.pairLength j =
            ∑ j ∈ Finset.univ.erase i₀, n₂ j * L.pairLength j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hne_i₀ j (Finset.mem_erase.mp hj).1]
      have hi₀_eq : n₁ i₀ = n₂ i₀ := Nat.eq_of_mul_eq_mul_right
        (dyckLoop_pairLength_pos L (Finset.mem_filter.mp hi₀).2) (by omega)
      funext j; by_cases hji : j = i₀
      · exact hji ▸ hi₀_eq
      · exact hne_i₀ j hji
    have hcard_S_cod : S.card ≤ cod.card :=
      Finset.card_le_card_of_injOn (fun n j ↦ n j.1)
        (fun n hn ↦ Fintype.mem_piFinset.mpr fun j ↦
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn).1) j.1) hinj
    have hrest_le : rest.card ≤ k := by
      have hI_le : I.card ≤ k + 1 := (Finset.card_le_univ I).trans (by simp)
      have hce : rest.card + 1 = I.card := Finset.card_erase_add_one hi₀; omega
    calc
      S.card ≤ (m + 1) ^ rest.card := hcard_S_cod.trans (by simp [cod])
      _ ≤ (2 * m) ^ rest.card := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * m) ^ k := Nat.pow_le_pow_right (by omega) hrest_le
      _ = 2 ^ k * m ^ k := Nat.mul_pow 2 m k
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hle1 : S.card ≤ 1 := Finset.card_le_one.mpr fun n₁ hn₁ n₂ hn₂ ↦ funext fun i ↦
      ((Finset.mem_filter.mp hn₁).2.1 i (by simp [hI])).trans
        ((Finset.mem_filter.mp hn₂).2.1 i (by simp [hI])).symm
    exact hle1.trans (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hm))

/-- Every finite union of `(k + 1)`-Dyck loops generates a `k`-poly-slender language. -/
theorem Language.isPolySlender_iSup_dyckLoop {k m : ℕ}
    (loops : Fin m → DyckLoop α (k + 1)) :
    (⨆ i : Fin m, (loops i).language).IsPolySlender k :=
  Language.IsPolySlender.iSup_fin fun i ↦ (loops i).isPolySlender_language

private def mkSingletonDyckLoop (k : ℕ) (w : List α) : DyckLoop α (k + 1) where
  skeleton := List.flatDyckWord (k + 1)
  openWord := fun _ ↦ []
  closeWord := fun _ ↦ []
  filler := fun j ↦ if j = 0 then w else []
  isDyck := List.isDyckWord_flatDyckWord (k + 1)

private theorem mkSingletonDyckLoop_language (k : ℕ) (w : List α) :
    (mkSingletonDyckLoop k w).language = {w} := by
  have hge1 : ∀ (sk : List (Fin (k + 1) × Bool)) (idx : ℕ), 1 ≤ idx →
      DyckLoop.evalPrefix (fun _ ↦ ([] : List α)) (fun _ ↦ []) (fun _ ↦ 0)
        (DyckLoop.fillerAt (mkSingletonDyckLoop k w).filler) idx sk = [] := by
    intro sk; induction sk with
    | nil => intro _ _; rfl
    | cons _ sk ih =>
      intro idx hidx
      simp only [DyckLoop.evalPrefix, List.replicate_zero, List.flatten_nil, List.append_nil]
      rw [ih (idx + 1) (by omega), List.append_nil]
      by_cases hlt : idx < 2 * (k + 1) + 1
      · rw [DyckLoop.fillerAt_lt _ hlt]
        have hne0 : (⟨idx, hlt⟩ : Fin (2 * (k + 1) + 1)) ≠ 0 := by simp [Fin.ext_iff]; omega
        simp [mkSingletonDyckLoop, hne0]
      · simp [DyckLoop.fillerAt, hlt]
  have hev0 : (mkSingletonDyckLoop k w).eval (fun _ ↦ 0) = w := by
    rw [DyckLoop.eval_eq_evalPrefix]
    have hsk : (mkSingletonDyckLoop k w).skeleton =
        (0, true) :: (0, false) :: ((List.finRange k).map Fin.succ).flatMap
          fun i ↦ [(i, true), (i, false)] := by
      simp [mkSingletonDyckLoop, List.flatDyckWord, List.finRange_succ]
    have hopen : (mkSingletonDyckLoop k w).openWord = fun _ ↦ [] := rfl
    have hclose : (mkSingletonDyckLoop k w).closeWord = fun _ ↦ [] := rfl
    have hlast : Fin.last (2 * (k + 1)) ≠ 0 := by simp
    have hne1 : (⟨1, by omega⟩ : Fin (2 * (k + 1) + 1)) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
    rw [hopen, hclose, hsk]
    simp only [DyckLoop.evalPrefix, List.replicate_zero, List.flatten_nil, List.append_nil,
      Nat.zero_add, DyckLoop.fillerAt_lt _ (Nat.succ_pos _),
      DyckLoop.fillerAt_lt _ (by omega : 1 < 2 * (k + 1) + 1), hge1 _ (1 + 1) (by omega)]
    rw [show (⟨0, Nat.succ_pos (2 * (k + 1))⟩ : Fin (2 * (k + 1) + 1)) = 0 from Fin.ext rfl]
    simp only [mkSingletonDyckLoop, ↓reduceIte, hne1, hlast, List.append_nil]
  ext u; rw [DyckLoop.mem_language_iff]
  refine ⟨fun ⟨n, hnw⟩ ↦ ?_, fun hu ↦ ⟨fun _ ↦ 0, ?_⟩⟩
  · have hev := (mkSingletonDyckLoop k w).eval_eq_of_eq_on_nonempty (n₁ := n) (n₂ := fun _ ↦ 0)
      fun _ h ↦ h.elim (fun h' ↦ False.elim (h' rfl)) (fun h' ↦ False.elim (h' rfl))
    rw [← hnw, hev, hev0]; rfl
  · have huw : u = w := hu; rw [huw, hev0]

/-- Every finite language is a finite union of `(k + 1)`-Dyck loops for any `k : ℕ`. -/
theorem Language.exists_dyckLoop_union_of_finite {L : Language α}
    (hL : (L : Set (List α)).Finite) (k : ℕ) :
    ∃ m : ℕ, ∃ loops : Fin m → DyckLoop α (k + 1), L = ⨆ i : Fin m, (loops i).language := by
  classical
  let F := hL.toFinset; let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun i ↦ mkSingletonDyckLoop k (e i).1, ?_⟩
  ext w; simp only [Language.mem_iSup, mkSingletonDyckLoop_language]
  exact ⟨fun hw ↦ ⟨e.symm ⟨w, hL.mem_toFinset.mpr hw⟩, by simp; rfl⟩,
    fun ⟨i, hi⟩ ↦ by have : w = (e i).1 := hi; exact this ▸ hL.mem_toFinset.mp (e i).2⟩

private theorem sq_lt_two_pow_of_five_le : ∀ m : ℕ, 5 ≤ m → m ^ 2 < 2 ^ m
  | 0, hm | 1, hm | 2, hm | 3, hm | 4, hm => by omega
  | 5, _ => by decide
  | m + 6, _ => by
    have ih := sq_lt_two_pow_of_five_le (m + 5) (by omega)
    have h2m : 2 * (m + 5) + 1 ≤ (m + 5) * (m + 5) :=
      (by omega : 2 * (m + 5) + 1 ≤ 3 * (m + 5)).trans (Nat.mul_le_mul_right _ (by omega))
    calc
      (m + 6) ^ 2 = (m + 5) * (m + 5) + (2 * (m + 5) + 1) := by
          rw [sq, show m + 6 = (m + 5) + 1 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      _ ≤ (m + 5) * (m + 5) + (m + 5) * (m + 5) := Nat.add_le_add_left h2m _
      _ = 2 * (m + 5) ^ 2 := by rw [sq, Nat.two_mul]
      _ < 2 * 2 ^ (m + 5) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (m + 6) := by conv_rhs => rw [Nat.pow_succ, Nat.mul_comm]

private theorem exists_mul_pow_lt_two_pow (C k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ C * n ^ k < 2 ^ n := by
  let m := max 5 (C + k + 1)
  have hsq : m ^ 2 < 2 ^ m := sq_lt_two_pow_of_five_le m (le_max_left 5 _)
  have hCm : C < 2 ^ m := by
    have hm1 : C < m := by omega
    have hm2 : m ≤ m ^ 2 := by rw [sq]; exact Nat.le_mul_self m
    omega
  have hmk : m * (k + 1) < 2 ^ m := by
    have : m * (k + 1) ≤ m * m := Nat.mul_le_mul_left m (by omega)
    rw [← sq m] at this; omega
  refine ⟨2 ^ m, Nat.one_le_pow m 2 (by decide), ?_⟩
  calc
    C * (2 ^ m) ^ k < 2 ^ m * (2 ^ m) ^ k :=
      Nat.mul_lt_mul_of_pos_right hCm (Nat.pow_pos (Nat.pow_pos (by decide)))
    _ = 2 ^ (m * (k + 1)) := by
      rw [← pow_mul, ← pow_add, Nat.add_comm m (m * k),
        show m * k + m = m * (k + 1) by rw [Nat.mul_add, Nat.mul_one]]
    _ < 2 ^ (2 ^ m) := Nat.pow_lt_pow_right (by decide) hmk

/-- Negative witness on any nontrivial finite alphabet: `⊤` is not `k`-poly-slender. -/
theorem Language.not_isPolySlender_top [Nontrivial α] [Finite α] (k : ℕ) :
    ¬ (⊤ : Language α).IsPolySlender k := by
  classical
  intro ⟨C, hC⟩; obtain ⟨n, hn, hlt⟩ := exists_mul_pow_lt_two_pow C k
  have := Fintype.ofFinite α; have hcard_ge2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
  have heq : {w : List α | w ∈ (⊤ : Language α) ∧ w.length = n} =
      {w : List α | w.length = n} := by
    ext w; simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]; intro; trivial
  have hbi : Nat.card {w : List α | w.length = n} = (Fintype.card α) ^ n := by
    let e : (Fin n → α) ≃ {w : List α | w.length = n} :=
      { toFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
        invFun := fun w i ↦ w.1[i.1]'(by rw [w.2]; exact i.isLt)
        left_inv := fun f ↦ funext fun i ↦ List.getElem_ofFn _
        right_inv := fun w ↦ Subtype.ext
          (List.ext_getElem (by simpa using w.2.symm) fun i hi _ ↦ by simp) }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  have h2n : 2 ^ n ≤ Nat.card {w : List α | w ∈ (⊤ : Language α) ∧ w.length = n} := by
    rw [heq, hbi]; exact Nat.pow_le_pow_left hcard_ge2 n
  have := h2n.trans (hC n hn); omega

/-- Positive witness: every nonempty alphabet has a nonempty `k`-poly-slender language. -/
theorem Language.exists_ne_bot_isPolySlender [Nonempty α] (k : ℕ) :
    ∃ L : Language α, L ≠ ⊥ ∧ L.IsPolySlender k := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨{[a]}, ?_, (Language.isPolySlender_singleton [a]).mono (Nat.zero_le k)⟩
  intro hbot; exact (hbot ▸ Set.mem_singleton [a] : [a] ∈ (⊥ : Language α))

/-- Infinite `(k + 1)`-Dyck loop witness over any nonempty alphabet `α`. -/
theorem DyckLoop.exists_infinite_language [Nonempty α] (k : ℕ) :
    ∃ L : DyckLoop α (k + 1), (L.language : Set (List α)).Infinite := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let L : DyckLoop α (k + 1) :=
    { skeleton := List.flatDyckWord (k + 1)
      openWord := fun i ↦ if i = 0 then [a] else []
      closeWord := fun _ ↦ []
      filler := fun _ ↦ []
      isDyck := List.isDyckWord_flatDyckWord (k + 1) }
  refine ⟨L, Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ L.eval (fun _ ↦ m))
    (fun m₁ m₂ heq ↦ ?_) (fun m ↦ ⟨fun _ ↦ m, rfl⟩)⟩
  have hl := congrArg List.length heq; simp only [L.length_eval] at hl
  have hbase : L.baseLength = 0 := by simp [DyckLoop.baseLength_def, L]
  have hpair : ∀ i : Fin (k + 1), L.pairLength i = if i = 0 then 1 else 0 := fun i ↦ by
    by_cases hi : i = 0 <;> simp [DyckLoop.pairLength_def, L, hi]
  simpa [hbase, hpair] using hl

/-- **Ilie–Rozenberg–Salomaa Dyck-loop characterization** (canonical (under standard Lean axioms)
`Prop` predicate):
a context-free language is `k`-poly-slender iff it is a finite union of `(k + 1)`-Dyck loops. -/
def Language.HasPolySlenderDyckDecomposition (α : Type*) : Prop :=
  ∀ (k : ℕ) (L : Language α), L.IsContextFree →
    (L.IsPolySlender k ↔
      ∃ m : ℕ, ∃ loops : Fin m → DyckLoop α (k + 1), L = ⨆ i : Fin m, (loops i).language)

theorem Language.hasPolySlenderDyckDecomposition_def (α : Type*) :
    Language.HasPolySlenderDyckDecomposition α =
      (∀ (k : ℕ) (L : Language α), L.IsContextFree →
        (L.IsPolySlender k ↔
          ∃ m : ℕ, ∃ loops : Fin m → DyckLoop α (k + 1),
            L = ⨆ i : Fin m, (loops i).language)) := rfl

@[simp, grind =] theorem Language.hasPolySlenderDyckDecomposition_iff (α : Type*) :
    Language.HasPolySlenderDyckDecomposition α ↔
      ∀ (k : ℕ) (L : Language α), L.IsContextFree →
        (L.IsPolySlender k ↔
          ∃ m : ℕ, ∃ loops : Fin m → DyckLoop α (k + 1),
            L = ⨆ i : Fin m, (loops i).language) := Iff.rfl

/-- Under standard Lean axioms, reverse direction of Ilie–Rozenberg–Salomaa. -/
theorem Language.isPolySlender_of_eq_iSup_dyckLoop {k m : ℕ} {L : Language α}
    (loops : Fin m → DyckLoop α (k + 1)) (hL : L = ⨆ i : Fin m, (loops i).language) :
    L.IsPolySlender k :=
  hL ▸ Language.isPolySlender_iSup_dyckLoop loops

/-- Base case (under standard Lean axioms) of `Language.HasPolySlenderDyckDecomposition` on any
  empty
alphabet. -/
theorem Language.hasPolySlenderDyckDecomposition_of_isEmpty [IsEmpty α] :
    Language.HasPolySlenderDyckDecomposition α := fun k L _ ↦ by
  have hfin : (L : Set (List α)).Finite := (Set.finite_singleton ([] : List α)).subset
    fun w _ ↦ match w with | [] => rfl | a :: _ => isEmptyElim a
  exact ⟨fun _ ↦ Language.exists_dyckLoop_union_of_finite hfin k,
    fun ⟨_, loops, hL⟩ ↦ Language.isPolySlender_of_eq_iSup_dyckLoop loops hL⟩

/-- Conditional extraction of a `(k + 1)`-Dyck loop decomposition from
`Language.HasPolySlenderDyckDecomposition α`. -/
theorem Language.HasPolySlenderDyckDecomposition.exists_dyckLoop_of_isPolySlender
    (hIRS : Language.HasPolySlenderDyckDecomposition α) {k : ℕ} {L : Language α}
    (hcf : L.IsContextFree) (hps : L.IsPolySlender k) :
    ∃ m : ℕ, ∃ loops : Fin m → DyckLoop α (k + 1), L = ⨆ i : Fin m, (loops i).language :=
  (hIRS k L hcf).mp hps

end PolySlender
