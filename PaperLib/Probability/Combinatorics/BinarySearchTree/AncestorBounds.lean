module

public import PaperLib.Probability.Combinatorics.BinarySearchTree.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.WithBot
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Ancestor Interval Bounds and Continuity for Binary Search Trees

Polymorphic, extended (`WithBot (WithTop α)`), and unit-interval (`[0, 1]`) ancestor bounds on
`BinaryTree α`, subtree interval filtering, descendant index characterizations, and continuity of
unit-interval ancestor bounds on injective tuples in `(0, 1)^K`.

## Main declarations

- `BinaryTree.bstBoundsAux`, `BinaryTree.wordMapBounds`, `BinaryTree.bstExtLeftBound`,
  `BinaryTree.bstExtRightBound`, `BinaryTree.bstLeftBound`, `BinaryTree.bstRightBound`,
  `BinaryTree.IsBstOn`.
- `BinaryTree.bstBoundsAux_eq_wordMapBounds`, `BinaryTree.wordMapBounds_congr`,
  `BinaryTree.wordMapBounds_append_singleton`, `BinaryTree.wordSubtree_ofSeq_eq_filter`.
- `BinaryTree.mem_wordSubtree_ofTuple_ext_iff`,
  `BinaryTree.subtreeCount_ofTuple_eq_card_filter_ext`,
  `BinaryTree.subtreeCount_ofTuple_eq_card_filter`, `BinaryTree.bstLeftBound_ofSeq_bounds`,
  `BinaryTree.IsBstOn.bounds_lt`, `BinaryTree.IsBstOn.mem_wordDom_bstInsert`.
- `BinaryTree.exists_pos_ofTuple_Ioo_and_wordDom_eq`,
  `BinaryTree.continuousAt_bstLeftBound_ofTuple`,
  `BinaryTree.continuousAt_bstRightBound_ofTuple`.
-/

@[expose] public section

namespace BinaryTree

section Definitions

/-- Recursive ancestor interval bounds `(l, r)` of `t` at word `w` starting from `(l₀, r₀)`. -/
def bstBoundsAux {α : Type*} (l₀ r₀ : α) : BinaryTree α → List Bool → α × α
  | _, [] => (l₀, r₀)
  | .nil, _ :: _ => (l₀, r₀)
  | .node a l _, false :: w => bstBoundsAux l₀ a l w
  | .node a _ r, true :: w => bstBoundsAux a r₀ r w

@[simp]
theorem bstBoundsAux_nil_word {α : Type*} (l₀ r₀ : α) (t : BinaryTree α) :
    bstBoundsAux l₀ r₀ t [] = (l₀, r₀) := by
  cases t <;> rfl

@[simp]
theorem bstBoundsAux_nil_tree {α : Type*} (l₀ r₀ : α) (w : List Bool) :
    bstBoundsAux l₀ r₀ .nil w = (l₀, r₀) := by
  cases w <;> rfl

@[simp]
theorem bstBoundsAux_node_false {α : Type*} (l₀ r₀ a : α) (l r : BinaryTree α) (w : List Bool) :
    bstBoundsAux l₀ r₀ (.node a l r) (false :: w) = bstBoundsAux l₀ a l w := rfl

@[simp]
theorem bstBoundsAux_node_true {α : Type*} (l₀ r₀ a : α) (l r : BinaryTree α) (w : List Bool) :
    bstBoundsAux l₀ r₀ (.node a l r) (true :: w) = bstBoundsAux a r₀ r w := rfl

@[simp]
theorem bstBoundsAux_map {α β : Type*} (f : α → β) (l₀ r₀ : α) (t : BinaryTree α)
    (w : List Bool) :
    bstBoundsAux (f l₀) (f r₀) (t.map f) w =
      ((bstBoundsAux l₀ r₀ t w).1 |> f, (bstBoundsAux l₀ r₀ t w).2 |> f) := by
  induction w generalizing l₀ r₀ t with
  | nil => simp
  | cons b w ih =>
    cases t with
    | nil => simp [map]
    | node a l r => cases b <;> simp [map, ih]

/-- Recursive ancestor bounds computed from a partial word map `g : List Bool → Option α`. -/
def wordMapBounds {α : Type*} (l₀ r₀ : α) (g : List Bool → Option α) : List Bool → α × α
  | [] => (l₀, r₀)
  | b :: w =>
    match g [] with
    | none => (l₀, r₀)
    | some a =>
      if b then wordMapBounds a r₀ (fun v ↦ g (true :: v)) w
      else wordMapBounds l₀ a (fun v ↦ g (false :: v)) w

@[simp]
theorem wordMapBounds_nil {α : Type*} (l₀ r₀ : α) (g : List Bool → Option α) :
    wordMapBounds l₀ r₀ g [] = (l₀, r₀) := rfl

/-- Extended left ancestor bound in `WithBot (WithTop α)` starting from `(⊥, ⊤)`. -/
def bstExtLeftBound {α : Type*} (t : BinaryTree α) (w : List Bool) : WithBot (WithTop α) :=
  (bstBoundsAux ⊥ ⊤ (t.map fun x : α ↦ (x : WithBot (WithTop α))) w).1

theorem bstExtLeftBound_def {α : Type*} (t : BinaryTree α) (w : List Bool) :
    t.bstExtLeftBound w =
      (bstBoundsAux ⊥ ⊤ (t.map fun x : α ↦ (x : WithBot (WithTop α))) w).1 := rfl

/-- Extended right ancestor bound in `WithBot (WithTop α)` starting from `(⊥, ⊤)`. -/
def bstExtRightBound {α : Type*} (t : BinaryTree α) (w : List Bool) : WithBot (WithTop α) :=
  (bstBoundsAux ⊥ ⊤ (t.map fun x : α ↦ (x : WithBot (WithTop α))) w).2

theorem bstExtRightBound_def {α : Type*} (t : BinaryTree α) (w : List Bool) :
    t.bstExtRightBound w =
      (bstBoundsAux ⊥ ⊤ (t.map fun x : α ↦ (x : WithBot (WithTop α))) w).2 := rfl

/-- Unit-interval left ancestor bound of a real binary tree starting from `(0, 1)`. -/
def bstLeftBound (t : BinaryTree ℝ) (w : List Bool) : ℝ :=
  (bstBoundsAux 0 1 t w).1

theorem bstLeftBound_def (t : BinaryTree ℝ) (w : List Bool) :
    t.bstLeftBound w = (bstBoundsAux 0 1 t w).1 := rfl

@[simp]
theorem bstLeftBound_nil_word (t : BinaryTree ℝ) : t.bstLeftBound [] = 0 := by
  simp [bstLeftBound]

/-- Unit-interval right ancestor bound of a real binary tree starting from `(0, 1)`. -/
def bstRightBound (t : BinaryTree ℝ) (w : List Bool) : ℝ :=
  (bstBoundsAux 0 1 t w).2

theorem bstRightBound_def (t : BinaryTree ℝ) (w : List Bool) :
    t.bstRightBound w = (bstBoundsAux 0 1 t w).2 := rfl

@[simp]
theorem bstRightBound_nil_word (t : BinaryTree ℝ) : t.bstRightBound [] = 1 := by
  simp [bstRightBound]

/-- Strict binary search tree invariant for `t` on the open interval `(l₀, r₀)`. -/
def IsBstOn {α : Type*} [LinearOrder α] : α → α → BinaryTree α → Prop
  | l₀, r₀, .nil => l₀ < r₀
  | l₀, r₀, .node a l r => l₀ < a ∧ a < r₀ ∧ IsBstOn l₀ a l ∧ IsBstOn a r₀ r

end Definitions

section LocalityAndFiltering

/-- `bstBoundsAux` agrees with `wordMapBounds` evaluated on `t.getWord?`. -/
theorem bstBoundsAux_eq_wordMapBounds {α : Type*} (l₀ r₀ : α) (t : BinaryTree α)
    (w : List Bool) : bstBoundsAux l₀ r₀ t w = wordMapBounds l₀ r₀ t.getWord? w := by
  induction w generalizing l₀ r₀ t with
  | nil => simp
  | cons b w ih =>
    cases t with
    | nil => simp [wordMapBounds]
    | node a l r => cases b <;> simp [wordMapBounds, ih]

/-- `wordMapBounds` at `u` depends only on the values of `g` at proper prefixes of `u`. -/
theorem wordMapBounds_congr {α : Type*} (l₀ r₀ : α) {g₁ g₂ : List Bool → Option α}
    {u : List Bool} (h : ∀ v, v <+: u → v ≠ u → g₁ v = g₂ v) :
    wordMapBounds l₀ r₀ g₁ u = wordMapBounds l₀ r₀ g₂ u := by
  induction u generalizing l₀ r₀ g₁ g₂ with
  | nil => rfl
  | cons b u ih =>
    have hroot : g₁ [] = g₂ [] := h [] List.nil_prefix (by simp)
    dsimp [wordMapBounds]
    rw [hroot]
    cases g₂ [] with
    | none => rfl
    | some a =>
      cases b
      · exact ih l₀ a fun v hv hne ↦
          h (false :: v) (List.cons_prefix_cons.mpr ⟨rfl, hv⟩) (by simpa using hne)
      · exact ih a r₀ fun v hv hne ↦
          h (true :: v) (List.cons_prefix_cons.mpr ⟨rfl, hv⟩) (by simpa using hne)

/-- Child-word recurrence for `wordMapBounds` at `w ++ [false]` and `w ++ [true]`. -/
theorem wordMapBounds_append_singleton {α : Type*} (l₀ r₀ : α) {g : List Bool → Option α}
    {w : List Bool} {a : α} (hocc : ∀ p, p <+: w → (g p).isSome) (hw : g w = some a) :
    wordMapBounds l₀ r₀ g (w ++ [false]) = ((wordMapBounds l₀ r₀ g w).1, a) ∧
      wordMapBounds l₀ r₀ g (w ++ [true]) = (a, (wordMapBounds l₀ r₀ g w).2) := by
  induction w generalizing l₀ r₀ g with
  | nil =>
    simp [wordMapBounds, hw]
  | cons c w ih =>
    obtain ⟨root, hroot⟩ := Option.isSome_iff_exists.mp (hocc [] List.nil_prefix)
    cases c
    · dsimp [wordMapBounds]
      rw [hroot]
      simpa using ih l₀ root (g := fun v ↦ g (false :: v))
        (fun p hp ↦ hocc (false :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)) hw
    · dsimp [wordMapBounds]
      rw [hroot]
      simpa using ih root r₀ (g := fun v ↦ g (true :: v))
        (fun p hp ↦ hocc (true :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)) hw

/-- `bstBoundsAux` at `u` agrees for any two trees with identical labels on proper prefixes. -/
theorem bstBoundsAux_eq_of_properPrefix {α : Type*} (l₀ r₀ : α) {t₁ t₂ : BinaryTree α}
    {u : List Bool} (h : ∀ v, v <+: u → v ≠ u → t₁.getWord? v = t₂.getWord? v) :
    bstBoundsAux l₀ r₀ t₁ u = bstBoundsAux l₀ r₀ t₂ u := by
  rw [bstBoundsAux_eq_wordMapBounds, bstBoundsAux_eq_wordMapBounds]
  exact wordMapBounds_congr l₀ r₀ h

/-- Subtree at any occupied word `u` of `ofSeq ys` equals `ofSeq` of `ys` filtered by its
ancestor interval `(l, r)`. -/
theorem wordSubtree_ofSeq_eq_filter {α : Type*} [LinearOrder α] {l₀ r₀ : α} {ys : List α}
    (hys : ∀ y ∈ ys, y ∈ Set.Ioo l₀ r₀) {u : List Bool} (hu : u ∈ (ofSeq ys).wordDom) :
    l₀ ≤ (bstBoundsAux l₀ r₀ (ofSeq ys) u).1 ∧
      (bstBoundsAux l₀ r₀ (ofSeq ys) u).2 ≤ r₀ ∧
      (ofSeq ys).wordSubtree u =
        ofSeq (ys.filter fun y ↦
          decide ((bstBoundsAux l₀ r₀ (ofSeq ys) u).1 < y ∧
            y < (bstBoundsAux l₀ r₀ (ofSeq ys) u).2)) := by
  induction u generalizing l₀ r₀ ys with
  | nil =>
    simp only [bstBoundsAux_nil_word, le_rfl, true_and, wordSubtree_nil_word]
    have hf : (ys.filter fun y ↦ decide (l₀ < y ∧ y < r₀)) = ys :=
      List.filter_eq_self.mpr fun y hy ↦ decide_eq_true (hys y hy)
    rw [hf]
  | cons b u ih =>
    cases ys with
    | nil => simp at hu
    | cons a zs =>
      have ha : a ∈ Set.Ioo l₀ r₀ := hys a List.mem_cons_self
      rw [ofSeq_cons] at hu ⊢
      cases b
      · have hu' : u ∈ (ofSeq (zs.filter (· < a))).wordDom := by simpa using hu
        have hzsL : ∀ y ∈ zs.filter (· < a), y ∈ Set.Ioo l₀ a := fun y hy ↦ by
          rcases List.mem_filter.mp hy with ⟨hyz, hlt⟩
          exact ⟨(hys y (List.mem_cons_of_mem a hyz)).1, of_decide_eq_true hlt⟩
        obtain ⟨hl, hr, hsub⟩ := ih hzsL hu'
        simp only [bstBoundsAux_node_false, wordSubtree_node_false]
        refine ⟨hl, hr.trans ha.2.le, ?_⟩
        rw [hsub]
        congr 1
        have ha_not : ¬ ((bstBoundsAux l₀ a (ofSeq (zs.filter (· < a))) u).1 < a ∧
            a < (bstBoundsAux l₀ a (ofSeq (zs.filter (· < a))) u).2) :=
          fun h ↦ not_lt_of_ge hr h.2
        rw [List.filter_filter, List.filter_cons_of_neg (by simp [ha_not])]
        refine List.filter_congr fun y _ ↦ ?_
        by_cases h1 : (bstBoundsAux l₀ a (ofSeq (zs.filter (· < a))) u).1 < y ∧
            y < (bstBoundsAux l₀ a (ofSeq (zs.filter (· < a))) u).2
        · simp [h1, lt_of_lt_of_le h1.2 hr]
        · simp [h1]
      · have hu' : u ∈ (ofSeq (zs.filter (a < ·))).wordDom := by simpa using hu
        have hzsR : ∀ y ∈ zs.filter (a < ·), y ∈ Set.Ioo a r₀ := fun y hy ↦ by
          rcases List.mem_filter.mp hy with ⟨hyz, hgt⟩
          exact ⟨of_decide_eq_true hgt, (hys y (List.mem_cons_of_mem a hyz)).2⟩
        obtain ⟨hl, hr, hsub⟩ := ih hzsR hu'
        simp only [bstBoundsAux_node_true, wordSubtree_node_true]
        refine ⟨ha.1.le.trans hl, hr, ?_⟩
        rw [hsub]
        congr 1
        have ha_not : ¬ ((bstBoundsAux a r₀ (ofSeq (zs.filter (a < ·))) u).1 < a ∧
            a < (bstBoundsAux a r₀ (ofSeq (zs.filter (a < ·))) u).2) :=
          fun h ↦ not_lt_of_ge hl h.1
        rw [List.filter_filter, List.filter_cons_of_neg (by simp [ha_not])]
        refine List.filter_congr fun y _ ↦ ?_
        by_cases h1 : (bstBoundsAux a r₀ (ofSeq (zs.filter (a < ·))) u).1 < y ∧
            y < (bstBoundsAux a r₀ (ofSeq (zs.filter (a < ·))) u).2
        · simp [h1, lt_of_le_of_lt hl h1.1]
        · simp [h1]

end LocalityAndFiltering

section DescendantCharacterization

private lemma mem_wordSubtree_ofTuple_on_iff {α : Type*} [LinearOrder α] {l₀ r₀ : α} {n : ℕ}
    {y : Fin n → α} (hinj : Function.Injective y) (hy : ∀ i, y i ∈ Set.Ioo l₀ r₀)
    {u : List Bool} {k : Fin n} (hu : (ofTuple y).getWord? u = some (y k)) (j : Fin n) :
    (∃ d, ((ofTuple y).wordSubtree u).getWord? d = some (y j)) ↔
      k ≤ j ∧ (bstBoundsAux l₀ r₀ (ofTuple y) u).1 < y j ∧
        y j < (bstBoundsAux l₀ r₀ (ofTuple y) u).2 := by
  have hys : ∀ z ∈ List.ofFn y, z ∈ Set.Ioo l₀ r₀ := fun z hz ↦ by
    rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
    exact hy i
  have hu_dom : u ∈ (ofSeq (List.ofFn y)).wordDom := by
    rw [← ofTuple_def, mem_wordDom, hu]; rfl
  obtain ⟨_, _, hsub⟩ := wordSubtree_ofSeq_eq_filter hys hu_dom
  rw [← ofTuple_def] at hsub
  set L := (bstBoundsAux l₀ r₀ (ofTuple y) u).1
  set R := (bstBoundsAux l₀ r₀ (ofTuple y) u).2
  let p : α → Bool := fun z ↦ decide (L < z ∧ z < R)
  have hmap_flt : (List.ofFn y).filter p = ((List.finRange n).filter (p ∘ y)).map y := by
    rw [List.ofFn_eq_map, List.filter_map]
  have hroot : ((ofTuple y).wordSubtree u).getWord? [] = some (y k) := by
    simpa using hu
  rw [hsub] at hroot ⊢
  rw [exists_getWord?_ofSeq_iff_mem]
  have hk_in : y k ∈ (List.ofFn y).filter p := exists_getWord?_ofSeq_iff_mem.mp ⟨[], hroot⟩
  have hk_bounds : L < y k ∧ y k < R := of_decide_eq_true (List.mem_filter.mp hk_in).2
  rcases hflt : (List.finRange n).filter (p ∘ y) with _ | ⟨i₀, rest⟩
  · rw [hmap_flt, hflt] at hroot
    simp at hroot
  · rw [hmap_flt, hflt, List.map_cons, ofSeq_cons, getWord?_node_nil, Option.some.injEq] at hroot
    have hi₀ : i₀ = k := hinj hroot
    rw [hi₀] at hflt
    have hpair : (k :: rest).Pairwise (· < ·) :=
      hflt ▸ (List.pairwise_lt_finRange n).filter _
    rw [List.pairwise_cons] at hpair
    constructor
    · intro hj_mem
      have hj_bounds : L < y j ∧ y j < R := of_decide_eq_true (List.mem_filter.mp hj_mem).2
      have hj_idx : j ∈ k :: rest := by
        rw [hmap_flt, hflt, List.mem_map] at hj_mem
        rcases hj_mem with ⟨m, hm, hmy⟩
        exact hinj hmy ▸ hm
      rcases List.mem_cons.mp hj_idx with rfl | hj_rest
      · exact ⟨le_rfl, hj_bounds⟩
      · exact ⟨(hpair.1 j hj_rest).le, hj_bounds⟩
    · rintro ⟨_, hjL, hjR⟩
      exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨j, rfl⟩, decide_eq_true ⟨hjL, hjR⟩⟩

private lemma subtreeCount_ofTuple_on_eq_card_filter {α : Type*} [LinearOrder α] {l₀ r₀ : α}
    {n : ℕ} {y : Fin n → α} (hinj : Function.Injective y) (hy : ∀ i, y i ∈ Set.Ioo l₀ r₀)
    {u : List Bool} {k : Fin n} (hu : (ofTuple y).getWord? u = some (y k)) :
    (ofTuple y).subtreeCount u =
      (Finset.univ.filter fun j : Fin n ↦
        k ≤ j ∧ (bstBoundsAux l₀ r₀ (ofTuple y) u).1 < y j ∧
          y j < (bstBoundsAux l₀ r₀ (ofTuple y) u).2).card := by
  have hys : ∀ z ∈ List.ofFn y, z ∈ Set.Ioo l₀ r₀ := fun z hz ↦ by
    rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
    exact hy i
  have hu_dom : u ∈ (ofSeq (List.ofFn y)).wordDom := by
    rw [← ofTuple_def, mem_wordDom, hu]; rfl
  obtain ⟨_, _, hsub⟩ := wordSubtree_ofSeq_eq_filter hys hu_dom
  rw [← ofTuple_def] at hsub
  set L := (bstBoundsAux l₀ r₀ (ofTuple y) u).1
  set R := (bstBoundsAux l₀ r₀ (ofTuple y) u).2
  have hnd : ((List.ofFn y).filter fun z ↦ decide (L < z ∧ z < R)).Nodup :=
    (List.nodup_ofFn.mpr hinj).filter _
  rw [subtreeCount_def, hsub, numNodes_ofSeq_of_nodup hnd, ← List.toFinset_card_of_nodup hnd]
  let S := Finset.univ.filter fun j : Fin n ↦ k ≤ j ∧ L < y j ∧ y j < R
  have himg : S.image y = ((List.ofFn y).filter fun z ↦ decide (L < z ∧ z < R)).toFinset := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      S]
    constructor
    · rintro ⟨j, ⟨hkj, hjL, hjR⟩, rfl⟩
      have hmem := (mem_wordSubtree_ofTuple_on_iff hinj hy hu j).mpr ⟨hkj, hjL, hjR⟩
      rw [hsub, exists_getWord?_ofSeq_iff_mem] at hmem
      exact hmem
    · intro hz
      rcases List.mem_ofFn.mp (List.mem_filter.mp hz).1 with ⟨j, rfl⟩
      have hmem : ∃ d, ((ofTuple y).wordSubtree u).getWord? d = some (y j) := by
        rw [hsub, exists_getWord?_ofSeq_iff_mem]
        exact hz
      exact ⟨j, (mem_wordSubtree_ofTuple_on_iff hinj hy hu j).mp hmem, rfl⟩
  rw [← himg, Finset.card_image_of_injective S hinj]

private lemma strictMono_coe_withBot_withTop (α : Type*) [LinearOrder α] :
    StrictMono (fun x : α ↦ (x : WithBot (WithTop α))) := fun _ _ h ↦
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h)

private lemma coe_mem_Ioo_bot_top {α : Type*} [LinearOrder α] (x : α) :
    (x : WithBot (WithTop α)) ∈ Set.Ioo (⊥ : WithBot (WithTop α)) ⊤ :=
  ⟨WithBot.bot_lt_coe _, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top x)⟩

/-- Descendant characterization via extended order bounds in `WithBot (WithTop α)`. -/
theorem mem_wordSubtree_ofTuple_ext_iff {α : Type*} [LinearOrder α] {n : ℕ} {y : Fin n → α}
    (hinj : Function.Injective y) {u : List Bool} {k : Fin n}
    (hu : (ofTuple y).getWord? u = some (y k)) (j : Fin n) :
    (∃ d, ((ofTuple y).wordSubtree u).getWord? d = some (y j)) ↔
      k ≤ j ∧ (ofTuple y).bstExtLeftBound u < (y j : WithBot (WithTop α)) ∧
        (y j : WithBot (WithTop α)) < (ofTuple y).bstExtRightBound u := by
  let ι : α → WithBot (WithTop α) := fun x ↦ (x : WithBot (WithTop α))
  have hι : StrictMono ι := strictMono_coe_withBot_withTop α
  have hmap : ofTuple (ι ∘ y) = (ofTuple y).map ι :=
    ofTuple_comp_of_lt_iff fun a b ↦ hι.lt_iff_lt
  have hu' : (ofTuple (ι ∘ y)).getWord? u = some ((ι ∘ y) k) := by
    rw [hmap, getWord?_map, hu]; rfl
  have hiff := mem_wordSubtree_ofTuple_on_iff (l₀ := ⊥) (r₀ := ⊤) (hι.injective.comp hinj)
    (fun i ↦ coe_mem_Ioo_bot_top (y i)) hu' j
  rw [bstExtLeftBound_def, bstExtRightBound_def, ← hmap]
  refine Iff.trans ?_ hiff
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, by rw [hmap, getWord?_wordSubtree, getWord?_map, ← getWord?_wordSubtree, hd]; rfl⟩
  · rintro ⟨d, hd⟩
    rw [hmap, getWord?_wordSubtree, getWord?_map, ← getWord?_wordSubtree] at hd
    rcases hopt : ((ofTuple y).wordSubtree u).getWord? d with _ | z
    · simp [hopt] at hd
    · simp only [hopt, Option.map_some, Option.some.injEq] at hd
      exact ⟨d, hopt.trans (congrArg some (hι.injective hd))⟩

/-- Subtree node count via `Finset.filter` in `WithBot (WithTop α)`. -/
theorem subtreeCount_ofTuple_eq_card_filter_ext {α : Type*} [LinearOrder α] {n : ℕ}
    {y : Fin n → α} (hinj : Function.Injective y) {u : List Bool} {k : Fin n}
    (hu : (ofTuple y).getWord? u = some (y k)) :
    (ofTuple y).subtreeCount u =
      (Finset.univ.filter fun j : Fin n ↦
        k ≤ j ∧ (ofTuple y).bstExtLeftBound u < (y j : WithBot (WithTop α)) ∧
          (y j : WithBot (WithTop α)) < (ofTuple y).bstExtRightBound u).card := by
  let ι : α → WithBot (WithTop α) := fun x ↦ (x : WithBot (WithTop α))
  have hι : StrictMono ι := strictMono_coe_withBot_withTop α
  have hmap : ofTuple (ι ∘ y) = (ofTuple y).map ι :=
    ofTuple_comp_of_lt_iff fun a b ↦ hι.lt_iff_lt
  have hu' : (ofTuple (ι ∘ y)).getWord? u = some ((ι ∘ y) k) := by
    rw [hmap, getWord?_map, hu]; rfl
  have hcnt := subtreeCount_ofTuple_on_eq_card_filter (l₀ := ⊥) (r₀ := ⊤)
    (hι.injective.comp hinj) (fun i ↦ coe_mem_Ioo_bot_top (y i)) hu'
  rw [hmap, subtreeCount_map] at hcnt
  dsimp only [ι, Function.comp_apply] at hcnt
  rw [hcnt]
  congr 1

/-- Subtree node count via `Set.ncard` in `WithBot (WithTop α)`. -/
theorem subtreeCount_ofTuple_eq_ncard_ext {α : Type*} [LinearOrder α] {n : ℕ} {y : Fin n → α}
    (hinj : Function.Injective y) {u : List Bool} {k : Fin n}
    (hu : (ofTuple y).getWord? u = some (y k)) :
    (ofTuple y).subtreeCount u =
      {j : Fin n |
        k ≤ j ∧ (ofTuple y).bstExtLeftBound u < (y j : WithBot (WithTop α)) ∧
          (y j : WithBot (WithTop α)) < (ofTuple y).bstExtRightBound u}.ncard := by
  rw [subtreeCount_ofTuple_eq_card_filter_ext hinj hu, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp

/-- Unit-interval ancestor bounds sandwich the occupied label `a` inside `[0, 1]`. -/
theorem bstLeftBound_ofSeq_bounds {ys : List ℝ} (hys : ∀ z ∈ ys, z ∈ Set.Ioo (0 : ℝ) 1)
    {u : List Bool} {a : ℝ} (hu : (ofSeq ys).getWord? u = some a) :
    0 ≤ (ofSeq ys).bstLeftBound u ∧ (ofSeq ys).bstLeftBound u < a ∧
      a < (ofSeq ys).bstRightBound u ∧ (ofSeq ys).bstRightBound u ≤ 1 := by
  have hdom : u ∈ (ofSeq ys).wordDom := mem_wordDom.mpr (by simp [hu])
  obtain ⟨hl, hr, hsub⟩ := wordSubtree_ofSeq_eq_filter hys hdom
  have hroot : ((ofSeq ys).wordSubtree u).getWord? [] = some a := by simpa using hu
  rw [hsub] at hroot
  have hmem := exists_getWord?_ofSeq_iff_mem.mp ⟨[], hroot⟩
  have hab := of_decide_eq_true (List.mem_filter.mp hmem).2
  exact ⟨hl, hab.1, hab.2, hr⟩

/-- Appending keys preserves `bstLeftBound` at `u` when all proper prefixes of `u` are occupied. -/
theorem bstLeftBound_ofSeq_append {xs : List ℝ} {u : List Bool}
    (hpre : ∀ v, v <+: u → v ≠ u → v ∈ (ofSeq xs).wordDom) (zs : List ℝ) :
    (ofSeq (xs ++ zs)).bstLeftBound u = (ofSeq xs).bstLeftBound u := by
  rw [bstLeftBound_def, bstLeftBound_def, bstBoundsAux_eq_of_properPrefix 0 1]
  intro v hv hne
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (mem_wordDom.mp (hpre v hv hne))
  rw [hy, getWord?_ofSeq_append_of_eq_some hy zs]

/-- Appending keys preserves `bstRightBound` at `u` when all proper prefixes of `u` are occupied. -/
theorem bstRightBound_ofSeq_append {xs : List ℝ} {u : List Bool}
    (hpre : ∀ v, v <+: u → v ≠ u → v ∈ (ofSeq xs).wordDom) (zs : List ℝ) :
    (ofSeq (xs ++ zs)).bstRightBound u = (ofSeq xs).bstRightBound u := by
  rw [bstRightBound_def, bstRightBound_def, bstBoundsAux_eq_of_properPrefix 0 1]
  intro v hv hne
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (mem_wordDom.mp (hpre v hv hne))
  rw [hy, getWord?_ofSeq_append_of_eq_some hy zs]

/-- Descendant characterization via unit-interval ancestor bounds for injective tuples in
`(0, 1)`. -/
theorem mem_wordSubtree_ofTuple_iff {n : ℕ} {y : Fin n → ℝ} (hinj : Function.Injective y)
    (hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) {u : List Bool} {k : Fin n}
    (hu : (ofTuple y).getWord? u = some (y k)) (j : Fin n) :
    (∃ d, ((ofTuple y).wordSubtree u).getWord? d = some (y j)) ↔
      k ≤ j ∧ (ofTuple y).bstLeftBound u < y j ∧ y j < (ofTuple y).bstRightBound u :=
  mem_wordSubtree_ofTuple_on_iff hinj hy hu j

/-- Subtree node count via `Finset.filter` for injective tuples in `(0, 1)`. -/
theorem subtreeCount_ofTuple_eq_card_filter {n : ℕ} {y : Fin n → ℝ} (hinj : Function.Injective y)
    (hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) {u : List Bool} {k : Fin n}
    (hu : (ofTuple y).getWord? u = some (y k)) :
    (ofTuple y).subtreeCount u =
      (Finset.univ.filter fun j : Fin n ↦
        k ≤ j ∧ (ofTuple y).bstLeftBound u < y j ∧ y j < (ofTuple y).bstRightBound u).card :=
  subtreeCount_ofTuple_on_eq_card_filter hinj hy hu

/-- Subtree node count via `Set.ncard` for injective tuples in `(0, 1)`. -/
theorem subtreeCount_ofTuple_eq_ncard {n : ℕ} {y : Fin n → ℝ} (hinj : Function.Injective y)
    (hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) {u : List Bool} {k : Fin n}
    (hu : (ofTuple y).getWord? u = some (y k)) :
    (ofTuple y).subtreeCount u =
      {j : Fin n |
        k ≤ j ∧ (ofTuple y).bstLeftBound u < y j ∧ y j < (ofTuple y).bstRightBound u}.ncard := by
  rw [subtreeCount_ofTuple_eq_card_filter hinj hy hu, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp

private lemma isBstOn_bstInsert {α : Type*} [LinearOrder α] {l₀ r₀ : α} {t : BinaryTree α}
    (ht : IsBstOn l₀ r₀ t) {x : α} (hx : x ∈ Set.Ioo l₀ r₀) :
    IsBstOn l₀ r₀ (t.bstInsert x) := by
  induction t generalizing l₀ r₀ with
  | nil => exact ⟨hx.1, hx.2, hx.1, hx.2⟩
  | node a l r ihl ihr =>
    rcases ht with ⟨hla, har, hl, hr⟩
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [bstInsert_node_lt l r hlt]
      exact ⟨hla, har, ihl hl ⟨hx.1, hlt⟩, hr⟩
    · simpa using ⟨hla, har, hl, hr⟩
    · rw [bstInsert_node_gt l r hgt]
      exact ⟨hla, har, hl, ihr hr ⟨hgt, hx.2⟩⟩

private lemma isBstOn_ofSeq_of_lt {α : Type*} [LinearOrder α] {l₀ r₀ : α} (hlr : l₀ < r₀)
    {ys : List α} (hys : ∀ y ∈ ys, y ∈ Set.Ioo l₀ r₀) :
    IsBstOn l₀ r₀ (ofSeq ys) := by
  induction ys using List.reverseRecOn with
  | nil => exact hlr
  | append_singleton xs x ih =>
    rw [ofSeq_append_singleton]
    exact isBstOn_bstInsert
      (ih fun y hy ↦ hys y (List.mem_append_left _ hy))
      (hys x (by simp))

/-- Any list of real keys in `(0, 1)` builds a strict BST on `(0, 1)`. -/
theorem isBstOn_ofSeq {ys : List ℝ} (hys : ∀ y ∈ ys, y ∈ Set.Ioo (0 : ℝ) 1) :
    IsBstOn 0 1 (ofSeq ys) :=
  isBstOn_ofSeq_of_lt zero_lt_one hys

/-- Strict ancestor bound ordering `l₀ ≤ l < r ≤ r₀` at every word of `IsBstOn l₀ r₀ t`. -/
theorem IsBstOn.bounds_lt {α : Type*} [LinearOrder α] {l₀ r₀ : α} {t : BinaryTree α}
    (ht : IsBstOn l₀ r₀ t) (w : List Bool) :
    l₀ ≤ (bstBoundsAux l₀ r₀ t w).1 ∧
      (bstBoundsAux l₀ r₀ t w).1 < (bstBoundsAux l₀ r₀ t w).2 ∧
      (bstBoundsAux l₀ r₀ t w).2 ≤ r₀ := by
  induction w generalizing l₀ r₀ t with
  | nil =>
    cases t with
    | nil => exact ⟨le_rfl, ht, le_rfl⟩
    | node a l r => exact ⟨le_rfl, ht.1.trans ht.2.1, le_rfl⟩
  | cons b w ih =>
    cases t with
    | nil => exact ⟨le_rfl, ht, le_rfl⟩
    | node a l r =>
      rcases ht with ⟨hla, har, hl, hr⟩
      cases b
      · obtain ⟨h1, h2, h3⟩ := ih hl
        exact ⟨h1, h2, h3.trans har.le⟩
      · obtain ⟨h1, h2, h3⟩ := ih hr
        exact ⟨hla.le.trans h1, h2, h3⟩

/-- Frontier insertion into `IsBstOn l₀ r₀ t` occupies `w` when `x` falls strictly between the
ancestor bounds at `w`. -/
theorem IsBstOn.mem_wordDom_bstInsert {α : Type*} [LinearOrder α] {l₀ r₀ : α} {t : BinaryTree α}
    (ht : IsBstOn l₀ r₀ t) {w : List Bool} {x : α}
    (hpre : ∀ p, p <+: w → p ≠ w → p ∈ t.wordDom) (hnot : w ∉ t.wordDom)
    (hx : x ∈ Set.Ioo (bstBoundsAux l₀ r₀ t w).1 (bstBoundsAux l₀ r₀ t w).2) :
    w ∈ (t.bstInsert x).wordDom := by
  induction w generalizing l₀ r₀ t with
  | nil =>
    cases t with
    | nil => simp
    | node a l r => simp at hnot
  | cons b w ih =>
    cases t with
    | nil =>
      have := hpre [] List.nil_prefix (by simp)
      simp at this
    | node a l r =>
      rcases ht with ⟨_, _, hl, hr⟩
      cases b
      · have hbounds := hl.bounds_lt w
        have hxa : x < a := lt_of_lt_of_le hx.2 hbounds.2.2
        rw [bstInsert_node_lt l r hxa]
        have hpre' : ∀ p, p <+: w → p ≠ w → p ∈ l.wordDom := fun p hp hne ↦ by
          simpa using hpre (false :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
            (by simpa using hne)
        simpa using ih hl hpre' (by simpa using hnot) hx
      · have hbounds := hr.bounds_lt w
        have hax : a < x := lt_of_le_of_lt hbounds.1 hx.1
        rw [bstInsert_node_gt l r hax]
        have hpre' : ∀ p, p <+: w → p ≠ w → p ∈ r.wordDom := fun p hp hne ↦ by
          simpa using hpre (true :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
            (by simpa using hne)
        simpa using ih hr hpre' (by simpa using hnot) hx

end DescendantCharacterization

section Continuity

/-- Local constancy of relative strict order and `wordDom` around any injective tuple in `ℝ^K`. -/
theorem exists_pos_wordDom_ofTuple_eq {K : ℕ} {y : Fin K → ℝ} (hinj : Function.Injective y) :
    ∃ δ > 0, ∀ y' : Fin K → ℝ, (∀ i, |y' i - y i| < δ) →
      (∀ i j, y' i < y' j ↔ y i < y j) ∧ (ofTuple y').wordDom = (ofTuple y).wordDom := by
  classical
  let P : Finset (Fin K × Fin K) := Finset.univ.filter fun p ↦ y p.1 < y p.2
  by_cases hP : P.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := P.exists_min_image (fun p ↦ y p.2 - y p.1) hP
    have hp₀_lt : y p₀.1 < y p₀.2 := (Finset.mem_filter.mp hp₀).2
    let δ : ℝ := (y p₀.2 - y p₀.1) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    refine ⟨δ, hδ, fun y' hy' ↦ ?_⟩
    have hord : ∀ i j, y' i < y' j ↔ y i < y j := by
      have hf : ∀ i j, y i < y j → y' i < y' j := fun i j hij ↦ by
        have hgap : y p₀.2 - y p₀.1 ≤ y j - y i :=
          hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
        have hi := (abs_lt.mp (hy' i)).2
        have hj := (abs_lt.mp (hy' j)).1
        dsimp [δ] at hi hj
        linarith
      intro i j
      refine ⟨fun hlt ↦ ?_, hf i j⟩
      rcases lt_trichotomy (y i) (y j) with hij | heq | hji
      · exact hij
      · rw [hinj heq] at hlt; exact absurd hlt (lt_irrefl _)
      · exact absurd hlt (not_lt_of_gt (hf j i hji))
    have hshape : (ofTuple y').map (fun _ ↦ ()) = (ofTuple y).map (fun _ ↦ ()) := by
      let φ : ℝ → ℝ := fun x ↦ if hx : ∃ i, y i = x then y' hx.choose else x
      have hφ (i : Fin K) : φ (y i) = y' i := by
        dsimp [φ]
        have hex : ∃ j, y j = y i := ⟨i, rfl⟩
        simp only [hex, ↓reduceDIte]
        exact congrArg y' (hinj hex.choose_spec)
      have hcomp : y' = φ ∘ y := funext fun i ↦ (hφ i).symm
      rw [hcomp, map_unit_ofTuple_comp_of_lt_iff fun i j ↦ by rw [hφ, hφ]; exact hord i j]
    exact ⟨hord, by rw [← wordDom_map (fun _ ↦ ()), hshape, wordDom_map]⟩
  · refine ⟨1, zero_lt_one, fun y' _ ↦ ?_⟩
    have hsub : Subsingleton (Fin K) := ⟨fun i j ↦ by
      rcases lt_trichotomy (y i) (y j) with hij | heq | hji
      · exact absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ hP
      · exact hinj heq
      · exact absurd ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩⟩ hP⟩
    have hord : ∀ i j : Fin K, y' i < y' j ↔ y i < y j := fun i j ↦ by
      rw [Subsingleton.elim i j]; simp
    have hshape : (ofTuple y').map (fun _ ↦ ()) = (ofTuple y).map (fun _ ↦ ()) := by
      let φ : ℝ → ℝ := fun x ↦ if hx : ∃ i, y i = x then y' hx.choose else x
      have hφ (i : Fin K) : φ (y i) = y' i := by
        dsimp [φ]
        have hex : ∃ j, y j = y i := ⟨i, rfl⟩
        simp only [hex, ↓reduceDIte]
        exact congrArg y' (hinj hex.choose_spec)
      have hcomp : y' = φ ∘ y := funext fun i ↦ (hφ i).symm
      rw [hcomp, map_unit_ofTuple_comp_of_lt_iff fun i j ↦ by rw [hφ, hφ]; exact hord i j]
    exact ⟨hord, by rw [← wordDom_map (fun _ ↦ ()), hshape, wordDom_map]⟩

/-- Local constancy of injectivity, `(0, 1)`-membership, `wordDom`, and index-label assignments
around an injective tuple `y : Fin K → ℝ` in `(0, 1)^K`. -/
theorem exists_pos_ofTuple_Ioo_and_wordDom_eq {K : ℕ} {y : Fin K → ℝ}
    (hinj : Function.Injective y) (hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ y' : Fin K → ℝ, (∀ i, |y' i - y i| < δ) →
      Function.Injective y' ∧ (∀ i, y' i ∈ Set.Ioo (0 : ℝ) 1) ∧
        (ofTuple y').wordDom = (ofTuple y).wordDom ∧
        ∀ (i : Fin K) (w : List Bool),
          (ofTuple y').getWord? w = some (y' i) ↔ (ofTuple y).getWord? w = some (y i) := by
  classical
  obtain ⟨δ₀, hδ₀, hstab₀⟩ := exists_pos_wordDom_ofTuple_eq hinj
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨δ₀, hδ₀, fun y' _ ↦
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp, fun i ↦ Fin.elim0 i⟩⟩
  · have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hmin⟩ := Finset.univ.exists_min_image (fun i ↦ min (y i) (1 - y i)) hne
    have hmargin : 0 < min (y i₀) (1 - y i₀) :=
      lt_min (hy i₀).1 (sub_pos.mpr (hy i₀).2)
    let δ := min δ₀ (min (y i₀) (1 - y i₀))
    refine ⟨δ, lt_min hδ₀ hmargin, fun y' hy' ↦ ?_⟩
    obtain ⟨hord, hdom⟩ := hstab₀ y' fun i ↦ (hy' i).trans_le (min_le_left _ _)
    have hinj' : Function.Injective y' := fun i j hij ↦ by
      rcases lt_trichotomy (y i) (y j) with hlt | heq | hgt
      · exact absurd ((hord i j).mpr hlt) (by simp [hij])
      · exact hinj heq
      · exact absurd ((hord j i).mpr hgt) (by simp [hij])
    have hIoo' : ∀ i, y' i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
      have h1 := (hy' i).trans_le ((min_le_right _ _).trans (hmin i (Finset.mem_univ _)))
      have habs := abs_lt.mp h1
      exact ⟨by linarith [min_le_left (y i) (1 - y i)],
        by linarith [min_le_right (y i) (1 - y i)]⟩
    let φ : ℝ → ℝ := fun x ↦ if hx : ∃ j, y j = x then y' hx.choose else x
    have hφ (j : Fin K) : φ (y j) = y' j := by
      dsimp [φ]
      have hex : ∃ m, y m = y j := ⟨j, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg y' (hinj hex.choose_spec)
    have hmap : ofTuple y' = (ofTuple y).map φ := by
      have hcomp : y' = φ ∘ y := funext fun j ↦ (hφ j).symm
      rw [hcomp, ofTuple_comp_of_lt_iff fun a b ↦ by rw [hφ, hφ]; exact hord a b]
    refine ⟨hinj', hIoo', hdom, fun i w ↦ ?_⟩
    rw [hmap, getWord?_map]
    rcases hget : (ofTuple y).getWord? w with _ | z
    · simp
    · simp only [Option.map_some, Option.some.injEq]
      have hz_mem : z ∈ List.ofFn y :=
        exists_getWord?_ofSeq_iff_mem.mp ⟨w, ofTuple_def y ▸ hget⟩
      rcases List.mem_ofFn.mp hz_mem with ⟨j, rfl⟩
      rw [hφ j, hinj'.eq_iff, hinj.eq_iff]

private lemma continuousAt_bstBoundsAux_ofTuple {K : ℕ} {y : Fin K → ℝ}
    (hinj : Function.Injective y) (hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) (w : List Bool) :
    ContinuousAt (fun z : Fin K → ℝ ↦ bstBoundsAux 0 1 (ofTuple z) w) y := by
  classical
  obtain ⟨δ, hδ, hstab⟩ := exists_pos_wordDom_ofTuple_eq hinj
  let φ (z : Fin K → ℝ) (x : ℝ) : ℝ := if hx : ∃ i, y i = x then z hx.choose else x
  have hφ_cont (x : ℝ) : Continuous (fun z : Fin K → ℝ ↦ φ z x) := by
    dsimp [φ]
    split_ifs with hx
    · exact continuous_apply hx.choose
    · exact continuous_const
  let F : (Fin K → ℝ) → ℝ × ℝ := fun z ↦
    (φ z (bstBoundsAux 0 1 (ofTuple y) w).1, φ z (bstBoundsAux 0 1 (ofTuple y) w).2)
  have hF_cont : ContinuousAt F y :=
    ((hφ_cont _).prodMk (hφ_cont _)).continuousAt
  refine hF_cont.congr ?_
  filter_upwards [Metric.ball_mem_nhds y hδ] with z hz
  have hz_lt : ∀ i, |z i - y i| < δ := fun i ↦
    (Real.dist_eq (z i) (y i)).symm.trans_lt
      ((dist_le_pi_dist z y i).trans_lt (Metric.mem_ball.mp hz))
  obtain ⟨hord, _⟩ := hstab z hz_lt
  have hφy (i : Fin K) : φ z (y i) = z i := by
    dsimp [φ]
    have hex : ∃ j, y j = y i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg z (hinj hex.choose_spec)
  have hφ0 : φ z 0 = 0 := by
    dsimp [φ]
    have hno : ¬ ∃ i, y i = 0 := fun ⟨i, hi⟩ ↦ (hy i).1.ne' hi
    simp [hno]
  have hφ1 : φ z 1 = 1 := by
    dsimp [φ]
    have hno : ¬ ∃ i, y i = 1 := fun ⟨i, hi⟩ ↦ (hy i).2.ne hi
    simp [hno]
  have hmap : ofTuple z = (ofTuple y).map (φ z) := by
    have hcomp : z = φ z ∘ y := funext fun i ↦ (hφy i).symm
    conv_lhs => rw [hcomp]
    exact ofTuple_comp_of_lt_iff fun a b ↦ by rw [hφy, hφy]; exact hord a b
  have hbst := bstBoundsAux_map (φ z) 0 1 (ofTuple y) w
  rw [hφ0, hφ1, ← hmap] at hbst
  exact hbst.symm

/-- Continuity of `z ↦ (ofTuple z).bstLeftBound w` at any injective tuple `y` in `(0, 1)^K`. -/
theorem continuousAt_bstLeftBound_ofTuple {K : ℕ} {y : Fin K → ℝ}
    (hinj : Function.Injective y) (hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) (w : List Bool) :
    ContinuousAt (fun z : Fin K → ℝ ↦ (ofTuple z).bstLeftBound w) y :=
  continuous_fst.continuousAt.comp (continuousAt_bstBoundsAux_ofTuple hinj hy w)

/-- Continuity of `z ↦ (ofTuple z).bstRightBound w` at any injective tuple `y` in `(0, 1)^K`. -/
theorem continuousAt_bstRightBound_ofTuple {K : ℕ} {y : Fin K → ℝ}
    (hinj : Function.Injective y) (hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) (w : List Bool) :
    ContinuousAt (fun z : Fin K → ℝ ↦ (ofTuple z).bstRightBound w) y :=
  continuous_snd.continuousAt.comp (continuousAt_bstBoundsAux_ofTuple hinj hy w)

end Continuity

end BinaryTree
