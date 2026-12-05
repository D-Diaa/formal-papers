module

public import PaperLib.InformationTheory.Entropy.SourceCoding

import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Coding.PrefixFree
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Huffman Prefix Trees and Optimality of Bottom-Up Sibling Merging

Full binary prefix-code trees (`HuffmanTree`), prefix-freeness of induced leaf codewords
(`HuffmanTree.isPrefixFreeCode_codeword`), weighted external path length identities, the Huffman
exchange lemma (`HuffmanTree.huffmanTree_exchange_le`), merge reduction identities
(`HuffmanTree.weightedPathLength_expandLeaf`, `HuffmanTree.weightedPathLength_collapseSiblings`),
recursive bottom-up sibling merging (`huffmanBuild`, `huffmanTree`, `huffmanCode`), and Huffman
optimality (`huffmanSiblingMerge_optimalPrefixCode`).

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace InformationTheory.SourceCoding

/-! ### 3. Huffman Coding Tree and Optimality of Bottom-Up Sibling Merging -/

section HuffmanCoding

/-- Full binary prefix-code tree over leaf alphabet `α`. -/
inductive HuffmanTree (α : Type*) : Type _
  | leaf (a : α) : HuffmanTree α
  | node (left right : HuffmanTree α) : HuffmanTree α
  deriving DecidableEq, Repr

namespace HuffmanTree

variable {α : Type*}

/-- Left-to-right list of leaf symbols in a `HuffmanTree`. -/
@[expose] def leaves : HuffmanTree α → List α
  | .leaf a => [a] | .node l r => l.leaves ++ r.leaves

@[simp] lemma leaves_leaf (a : α) : (leaf a).leaves = [a] := rfl

@[simp] lemma leaves_node (l r : HuffmanTree α) : (node l r).leaves = l.leaves ++ r.leaves := rfl

/-- Predicate asserting that `t` contains each element of `S` as a leaf exactly once. -/
@[expose] def UniqueLeavesOn (t : HuffmanTree α) (S : Finset α) : Prop :=
  t.leaves.Nodup ∧ ∀ a : α, a ∈ t.leaves ↔ a ∈ S

lemma uniqueLeavesOn_def (t : HuffmanTree α) (S : Finset α) :
    t.UniqueLeavesOn S = (t.leaves.Nodup ∧ ∀ a : α, a ∈ t.leaves ↔ a ∈ S) := rfl

@[simp, grind =] lemma uniqueLeavesOn_iff {t : HuffmanTree α} {S : Finset α} :
    t.UniqueLeavesOn S ↔ t.leaves.Nodup ∧ ∀ a : α, a ∈ t.leaves ↔ a ∈ S := Iff.rfl

/-- Maximum leaf depth in a `HuffmanTree`. -/
@[expose] def maxDepth : HuffmanTree α → ℕ
  | .leaf _ => 0 | .node l r => max l.maxDepth r.maxDepth + 1

@[simp] lemma maxDepth_leaf (a : α) : (leaf a).maxDepth = 0 := rfl

@[simp] lemma maxDepth_node (l r : HuffmanTree α) :
    (node l r).maxDepth = max l.maxDepth r.maxDepth + 1 := rfl

/-- Optional binary path from the root of `t` to leaf `a` (`false` = left, `true` = right). -/
@[expose] def findCodeword [DecidableEq α] : HuffmanTree α → α → Option (List Bool)
  | .leaf b, a => if a = b then some [] else none
  | .node l r, a => match l.findCodeword a with
    | some w => some (false :: w) | none => (r.findCodeword a).map (true :: ·)

/-- Codeword assigned to `a` by a `HuffmanTree` (returning `[]` if `a` is absent). -/
@[expose] def codeword [DecidableEq α] (t : HuffmanTree α) (a : α) : List Bool :=
  (t.findCodeword a).getD []

lemma codeword_def [DecidableEq α] (t : HuffmanTree α) (a : α) :
    t.codeword a = (t.findCodeword a).getD [] := rfl

/-- Depth (codeword length) of symbol `a` in a `HuffmanTree`. -/
@[expose] def depth [DecidableEq α] (t : HuffmanTree α) (a : α) : ℕ := (t.codeword a).length

lemma depth_def [DecidableEq α] (t : HuffmanTree α) (a : α) :
    t.depth a = (t.codeword a).length := rfl

@[simp] lemma codeword_leaf [DecidableEq α] (b a : α) : (leaf b).codeword a = [] := by
  simp only [codeword, findCodeword]; split_ifs <;> rfl

@[simp] lemma depth_leaf [DecidableEq α] (b a : α) : (leaf b).depth a = 0 := by simp [depth]

lemma findCodeword_isSome_iff [DecidableEq α] (t : HuffmanTree α) (a : α) :
    (t.findCodeword a).isSome ↔ a ∈ t.leaves := by
  induction t with | leaf b => by_cases h : a = b <;> simp [findCodeword, h] | node l _ ihl ihr =>
    simp only [findCodeword, leaves_node, List.mem_append]
    cases h : l.findCodeword a with
    | some _ => simp [ihl.mp (by simp [h])]
    | none => simp [show a ∉ l.leaves from fun hm ↦ by have := ihl.mpr hm; simp [h] at this, ihr]

private lemma depth_of_not_mem [DecidableEq α] {t : HuffmanTree α} {a : α} (ha : a ∉ t.leaves) :
    t.depth a = 0 := by
  simp [depth, codeword, Option.not_isSome_iff_eq_none.mp (mt (findCodeword_isSome_iff t a).mp ha)]

lemma codeword_node_left [DecidableEq α] {l r : HuffmanTree α} {a : α} (ha : a ∈ l.leaves) :
    (node l r).codeword a = false :: l.codeword a := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((findCodeword_isSome_iff l a).mpr ha)
  simp [codeword, findCodeword, hw]

lemma codeword_node_right [DecidableEq α] {l r : HuffmanTree α} {a : α}
    (hl : a ∉ l.leaves) (hr : a ∈ r.leaves) : (node l r).codeword a = true :: r.codeword a := by
  have hn := Option.not_isSome_iff_eq_none.mp (mt (findCodeword_isSome_iff l a).mp hl)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((findCodeword_isSome_iff r a).mpr hr)
  simp [codeword, findCodeword, hn, hw]

lemma depth_node_left [DecidableEq α] {l r : HuffmanTree α} {a : α} (ha : a ∈ l.leaves) :
    (node l r).depth a = l.depth a + 1 := by simp [depth, codeword_node_left ha]

lemma depth_node_right [DecidableEq α] {l r : HuffmanTree α} {a : α}
    (hl : a ∉ l.leaves) (hr : a ∈ r.leaves) : (node l r).depth a = r.depth a + 1 := by
  simp [depth, codeword_node_right hl hr]

lemma depth_le_maxDepth [DecidableEq α] (t : HuffmanTree α) (a : α) : t.depth a ≤ t.maxDepth := by
  induction t with | leaf _ => simp | node l r _ _ =>
    by_cases hl : a ∈ l.leaves
    · rw [depth_node_left hl, maxDepth_node]; omega
    · by_cases hr : a ∈ r.leaves
      · rw [depth_node_right hl hr, maxDepth_node]; omega
      · rw [depth_of_not_mem (by simp [hl, hr])]; omega

private lemma prefix_eq_of_nodup [DecidableEq α] {t : HuffmanTree α} (hnd : t.leaves.Nodup)
    {a b : α} (ha : a ∈ t.leaves) (hb : b ∈ t.leaves) (hp : t.codeword a <+: t.codeword b) :
    a = b := by
  induction t with
  | leaf _ => simp only [leaves_leaf, List.mem_singleton] at ha hb; exact ha.trans hb.symm
  | node l r ihl ihr =>
    rw [leaves_node, List.nodup_append] at hnd; rcases hnd with ⟨hndl, hndr, hdisj⟩
    have hnot : ∀ {z}, z ∈ r.leaves → z ∉ l.leaves := fun hz hl ↦ hdisj _ hl _ hz rfl
    simp only [leaves_node, List.mem_append] at ha hb
    rcases ha with haL | haR <;> rcases hb with hbL | hbR
    · rw [codeword_node_left haL, codeword_node_left hbL] at hp
      exact ihl hndl haL hbL (List.cons_prefix_cons.mp hp).2
    · rw [codeword_node_left haL, codeword_node_right (hnot hbR) hbR] at hp
      rcases hp with ⟨_, ht⟩; cases ht
    · rw [codeword_node_right (hnot haR) haR, codeword_node_left hbL] at hp
      rcases hp with ⟨_, ht⟩; cases ht
    · rw [codeword_node_right (hnot haR) haR, codeword_node_right (hnot hbR) hbR] at hp
      exact ihr hndr haR hbR (List.cons_prefix_cons.mp hp).2

/-- Every `HuffmanTree` valid on `Finset.univ` induces an injective prefix-free binary code. -/
theorem isPrefixFreeCode_codeword [Fintype α] [DecidableEq α] {t : HuffmanTree α}
    (ht : t.UniqueLeavesOn Finset.univ) : IsPrefixFreeCode t.codeword :=
  isPrefixFreeCode_iff_forall_prefix.mpr fun a b ↦
    prefix_eq_of_nodup ht.1 ((ht.2 a).mpr (Finset.mem_univ a)) ((ht.2 b).mpr (Finset.mem_univ b))

/-- Sum of symbol weights across all leaves of `t`. -/
@[expose] def sumWeights (w : α → ℝ) : HuffmanTree α → ℝ
  | .leaf a => w a | .node l r => l.sumWeights w + r.sumWeights w

/-- Weighted external path length $\sum_{a} w(a)\, \mathrm{depth}_t(a)$. -/
@[expose] def weightedPathLength (w : α → ℝ) : HuffmanTree α → ℝ
  | .leaf _ => 0
  | .node l r => l.weightedPathLength w + r.weightedPathLength w + l.sumWeights w + r.sumWeights w

@[simp] lemma sumWeights_leaf (w : α → ℝ) (a : α) : (leaf a).sumWeights w = w a := rfl

@[simp] lemma sumWeights_node (w : α → ℝ) (l r : HuffmanTree α) :
    (node l r).sumWeights w = l.sumWeights w + r.sumWeights w := rfl

@[simp] lemma weightedPathLength_leaf (w : α → ℝ) (a : α) : (leaf a).weightedPathLength w = 0 := rfl

@[simp] lemma weightedPathLength_node (w : α → ℝ) (l r : HuffmanTree α) :
    (node l r).weightedPathLength w =
      l.weightedPathLength w + r.weightedPathLength w + l.sumWeights w + r.sumWeights w := rfl

private lemma leaves_disjoint [DecidableEq α] {l r : HuffmanTree α}
    (h : ∀ a ∈ l.leaves, ∀ b ∈ r.leaves, a ≠ b) : Disjoint l.leaves.toFinset r.leaves.toFinset :=
  Finset.disjoint_left.mpr fun a hal har ↦
    h a (List.mem_toFinset.mp hal) a (List.mem_toFinset.mp har) rfl

lemma sumWeights_eq_sum [DecidableEq α] (w : α → ℝ) {t : HuffmanTree α} (hnd : t.leaves.Nodup) :
    t.sumWeights w = ∑ a ∈ t.leaves.toFinset, w a := by
  induction t with | leaf _ => simp | node l r ihl ihr =>
    rw [leaves_node, List.nodup_append] at hnd
    rw [sumWeights_node, ihl hnd.1, ihr hnd.2.1, leaves_node, List.toFinset_append,
      Finset.sum_union (leaves_disjoint hnd.2.2)]

/-- Equivalence between `weightedPathLength` and $\sum_{a \in S} w(a)\, \mathrm{depth}_t(a)$. -/
theorem weightedPathLength_eq_sum_mul_depth [DecidableEq α] (w : α → ℝ) {t : HuffmanTree α}
    (hnd : t.leaves.Nodup) :
    t.weightedPathLength w = ∑ a ∈ t.leaves.toFinset, w a * (t.depth a : ℝ) := by
  induction t with | leaf _ => simp | node l r ihl ihr =>
    rw [leaves_node, List.nodup_append] at hnd
    have hcL : ∑ a ∈ l.leaves.toFinset, w a * ((node l r).depth a : ℝ) =
        ∑ a ∈ l.leaves.toFinset, (w a * (l.depth a : ℝ) + w a) := Finset.sum_congr rfl fun a ha ↦
      by rw [depth_node_left (List.mem_toFinset.mp ha), Nat.cast_add, Nat.cast_one]; ring
    have hcR : ∑ a ∈ r.leaves.toFinset, w a * ((node l r).depth a : ℝ) =
        ∑ a ∈ r.leaves.toFinset, (w a * (r.depth a : ℝ) + w a) := Finset.sum_congr rfl fun a ha ↦
      by have har := List.mem_toFinset.mp ha
         rw [depth_node_right (fun hm ↦ hnd.2.2 a hm a har rfl) har]; push_cast; ring
    rw [weightedPathLength_node, leaves_node, List.toFinset_append,
      Finset.sum_union (leaves_disjoint hnd.2.2), hcL, hcR, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← ihl hnd.1, ← ihr hnd.2.1, ← sumWeights_eq_sum w hnd.1,
      ← sumWeights_eq_sum w hnd.2.1]; ring

/-- Bridge from `weightedPathLength` to `expectedCodeLength` on `t.codeword`. -/
theorem weightedPathLength_eq_expectedCodeLength [Fintype α] [DecidableEq α] (p : PMF α)
    {t : HuffmanTree α} (ht : t.UniqueLeavesOn Finset.univ) :
    t.weightedPathLength (fun x ↦ (p x).toReal) =
      expectedCodeLength p (fun x ↦ (t.codeword x).length) := by
  rw [weightedPathLength_eq_sum_mul_depth _ ht.1, expectedCodeLength_def,
    show t.leaves.toFinset = Finset.univ from by ext x; simp [ht.2 x]]; rfl

/-- Sibling-leaf predicate: `a` and `b` appear as the two leaf children of a common node. -/
@[expose] def AreSiblings : HuffmanTree α → α → α → Prop
  | .leaf _, _, _ => False
  | .node l r, a, b => ((l = .leaf a ∧ r = .leaf b) ∨ (l = .leaf b ∧ r = .leaf a)) ∨
      l.AreSiblings a b ∨ r.AreSiblings a b

/-- Deepest-sibling predicate: `a` and `b` are siblings at maximum tree depth `t.maxDepth`. -/
@[expose] def AreDeepestSiblings [DecidableEq α] (t : HuffmanTree α) (a b : α) : Prop :=
  t.AreSiblings a b ∧ t.depth a = t.maxDepth ∧ t.depth b = t.maxDepth

private lemma areSiblings_symm {t : HuffmanTree α} {a b : α} :
    t.AreSiblings a b ↔ t.AreSiblings b a := by
  induction t with | leaf _ => simp [AreSiblings] | node _ _ ihl ihr =>
    simp only [AreSiblings, ihl, ihr]; tauto

private lemma areSiblings_mem_leaves {t : HuffmanTree α} {a b : α} (h : t.AreSiblings a b) :
    a ∈ t.leaves ∧ b ∈ t.leaves := by
  induction t with | leaf _ => simp [AreSiblings] at h | node _ _ ihl ihr =>
    simp only [AreSiblings, leaves_node, List.mem_append] at h ⊢
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h1 | h2
    exacts [by simp, by simp, ⟨.inl (ihl h1).1, .inl (ihl h1).2⟩,
      ⟨.inr (ihr h2).1, .inr (ihr h2).2⟩]

/-- Every `HuffmanTree` with distinct leaves and `1 ≤ t.maxDepth` possesses a pair of distinct
deepest sibling leaves. -/
theorem exists_deepest_siblings [DecidableEq α] {t : HuffmanTree α} (hnd : t.leaves.Nodup)
    (hmax : 1 ≤ t.maxDepth) : ∃ u v : α, u ≠ v ∧ t.AreDeepestSiblings u v := by
  induction t with | leaf _ => simp at hmax | node l r ihl ihr =>
    rw [leaves_node, List.nodup_append] at hnd; rcases hnd with ⟨hndl, hndr, hdisj⟩
    by_cases h0 : l.maxDepth = 0 ∧ r.maxDepth = 0
    · cases l with | node _ _ => simp at h0 | leaf x =>
      cases r with | node _ _ => simp at h0 | leaf y =>
      have hxy := hdisj x (by simp) y (by simp)
      exact ⟨x, y, hxy, by simp [AreSiblings], by rw [depth_node_left (by simp)]; simp,
        by rw [depth_node_right (by simp [hxy.symm]) (by simp)]; simp⟩
    · by_cases hle : r.maxDepth ≤ l.maxDepth
      · obtain ⟨u, v, huv, hs, hdu, hdv⟩ := ihl hndl (by omega)
        obtain ⟨hu, hv⟩ := areSiblings_mem_leaves hs
        exact ⟨u, v, huv, .inr (.inl hs), by rw [depth_node_left hu, hdu, maxDepth_node]; omega,
          by rw [depth_node_left hv, hdv, maxDepth_node]; omega⟩
      · obtain ⟨u, v, huv, hs, hdu, hdv⟩ := ihr hndr (by omega)
        obtain ⟨hu, hv⟩ := areSiblings_mem_leaves hs
        exact ⟨u, v, huv, .inr (.inr hs),
          by rw [depth_node_right (fun hm ↦ hdisj u hm u hu rfl) hu, hdu, maxDepth_node]; omega,
          by rw [depth_node_right (fun hm ↦ hdisj v hm v hv rfl) hv, hdv, maxDepth_node]; omega⟩

/-- Swaps two leaf labels `u` and `v` throughout a `HuffmanTree`. -/
@[expose] def swapLeaves [DecidableEq α] (u v : α) : HuffmanTree α → HuffmanTree α
  | .leaf a => .leaf (Equiv.swap u v a) | .node l r => .node (l.swapLeaves u v) (r.swapLeaves u v)

lemma swapLeaves_leaves [DecidableEq α] (u v : α) (t : HuffmanTree α) :
    (t.swapLeaves u v).leaves = t.leaves.map (Equiv.swap u v) := by
  induction t with | leaf _ => simp [swapLeaves] | node _ _ ihl ihr => simp [swapLeaves, ihl, ihr]

lemma swapLeaves_maxDepth [DecidableEq α] (u v : α) (t : HuffmanTree α) :
    (t.swapLeaves u v).maxDepth = t.maxDepth := by
  induction t with | leaf _ => simp [swapLeaves] | node _ _ ihl ihr => simp [swapLeaves, ihl, ihr]

lemma uniqueLeavesOn_swapLeaves [DecidableEq α] {t : HuffmanTree α} {S : Finset α}
    (ht : t.UniqueLeavesOn S) {u v : α} (hu : u ∈ S) (hv : v ∈ S) :
    (t.swapLeaves u v).UniqueLeavesOn S := by
  refine ⟨by rw [swapLeaves_leaves]; exact ht.1.map (Equiv.swap u v).injective, fun a ↦ ?_⟩
  conv_lhs => rw [(Equiv.swap_apply_self u v a).symm]
  rw [swapLeaves_leaves, List.mem_map_of_injective (Equiv.swap u v).injective, ht.2]
  rcases eq_or_ne a u with rfl | hau
  · simp [hu, hv]
  · rcases eq_or_ne a v with rfl | hav
    · simp [hu, hv]
    · simp [Equiv.swap_apply_of_ne_of_ne hau hav]

private lemma mem_swapLeaves_iff [DecidableEq α] (u v : α) (t : HuffmanTree α) (a : α) :
    a ∈ (t.swapLeaves u v).leaves ↔ Equiv.swap u v a ∈ t.leaves := by
  rw [swapLeaves_leaves]; exact ⟨fun h ↦ by rcases List.mem_map.mp h with ⟨b, hb, rfl⟩; simpa,
    fun h ↦ List.mem_map.mpr ⟨_, h, Equiv.swap_apply_self u v a⟩⟩

lemma depth_swapLeaves [DecidableEq α] (u v : α) (t : HuffmanTree α) (hnd : t.leaves.Nodup)
    (a : α) : (t.swapLeaves u v).depth a = t.depth (Equiv.swap u v a) := by
  induction t with | leaf _ => simp [swapLeaves] | node l r ihl ihr =>
    rw [leaves_node, List.nodup_append] at hnd
    by_cases haL : Equiv.swap u v a ∈ l.leaves
    · rw [swapLeaves, depth_node_left ((mem_swapLeaves_iff u v l a).mpr haL),
        depth_node_left haL, ihl hnd.1]
    · by_cases haR : Equiv.swap u v a ∈ r.leaves
      · rw [swapLeaves, depth_node_right (mt (mem_swapLeaves_iff u v l a).mp haL)
            ((mem_swapLeaves_iff u v r a).mpr haR), depth_node_right haL haR, ihr hnd.2.1]
      · rw [depth_of_not_mem (by simp [mem_swapLeaves_iff, haL, haR]),
          depth_of_not_mem (by simp [haL, haR])]

private lemma areSiblings_swapLeaves [DecidableEq α] (u v : α) {t : HuffmanTree α} {x y : α}
    (h : t.AreSiblings x y) :
    (t.swapLeaves u v).AreSiblings (Equiv.swap u v x) (Equiv.swap u v y) := by
  induction t with | leaf _ => simp [AreSiblings] at h | node _ _ ihl ihr =>
    simp only [AreSiblings] at h; rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h1 | h2
    exacts [.inl (.inl ⟨rfl, rfl⟩), .inl (.inr ⟨rfl, rfl⟩), .inr (.inl (ihl h1)),
      .inr (.inr (ihr h2))]

/-- Exact change in `weightedPathLength` upon swapping two leaves `u` and `v`. -/
theorem weightedPathLength_swapLeaves_sub [DecidableEq α] (w : α → ℝ) {t : HuffmanTree α}
    {S : Finset α} (ht : t.UniqueLeavesOn S) {u v : α} (hu : u ∈ S) (hv : v ∈ S) :
    (t.swapLeaves u v).weightedPathLength w - t.weightedPathLength w =
      (w u - w v) * ((t.depth v : ℝ) - (t.depth u : ℝ)) := by
  have ht' := uniqueLeavesOn_swapLeaves ht hu hv
  rw [weightedPathLength_eq_sum_mul_depth w ht'.1, weightedPathLength_eq_sum_mul_depth w ht.1,
    show (t.swapLeaves u v).leaves.toFinset = S from by ext x; simp [ht'.2 x],
    show t.leaves.toFinset = S from by ext x; simp [ht.2 x]]
  by_cases huv : u = v
  · subst huv; simp [depth_swapLeaves u u t ht.1]
  · have hv_in : v ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
    have hrest : ∑ a ∈ (S.erase u).erase v, w a * ((t.swapLeaves u v).depth a : ℝ) =
        ∑ a ∈ (S.erase u).erase v, w a * (t.depth a : ℝ) := Finset.sum_congr rfl fun a ha ↦ by
      obtain ⟨hav, ha'⟩ := Finset.mem_erase.mp ha
      simp [depth_swapLeaves u v t ht.1 a,
        Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp ha').1 hav]
    rw [← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hv_in, hrest,
      ← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hv_in,
      depth_swapLeaves u v t ht.1 u, depth_swapLeaves u v t ht.1 v,
      Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

private lemma swap_min_to_maxDepth [DecidableEq α] (w : α → ℝ) {t : HuffmanTree α} {S : Finset α}
    (ht : t.UniqueLeavesOn S) {a u : α} (haS : a ∈ S) (huS : u ∈ S) (hdu : t.depth u = t.maxDepth)
    (hmin : w a ≤ w u) :
    (t.swapLeaves a u).UniqueLeavesOn S ∧ (t.swapLeaves a u).depth a = (t.swapLeaves a u).maxDepth ∧
      (t.swapLeaves a u).weightedPathLength w ≤ t.weightedPathLength w := by
  have hdiff := weightedPathLength_swapLeaves_sub w ht haS huS
  have hle_d : (0 : ℝ) ≤ (t.depth u : ℝ) - (t.depth a : ℝ) := by
    rw [sub_nonneg]; exact_mod_cast hdu ▸ depth_le_maxDepth t a
  exact ⟨uniqueLeavesOn_swapLeaves ht haS huS,
    by simp [depth_swapLeaves a u t ht.1 a, swapLeaves_maxDepth, hdu],
    by nlinarith [sub_nonpos.mpr hmin]⟩

/-- **Huffman Exchange Lemma (general trees)**: minimum-weight symbols `a ≠ b` can be swapped
into a deepest sibling pair without increasing `weightedPathLength`. -/
theorem huffmanTree_exchange_le [DecidableEq α] (w : α → ℝ) {t : HuffmanTree α} {S : Finset α}
    (ht : t.UniqueLeavesOn S) (hcard : 2 ≤ S.card) {a b : α} (haS : a ∈ S) (hbS : b ∈ S)
    (hab : a ≠ b) (ha_min : ∀ x ∈ S, w a ≤ w x) (hb_min : ∀ x ∈ S, x ≠ a → w b ≤ w x) :
    ∃ t' : HuffmanTree α, t'.UniqueLeavesOn S ∧ t'.AreDeepestSiblings a b ∧
      t'.weightedPathLength w ≤ t.weightedPathLength w := by
  have hmax : 1 ≤ t.maxDepth := by
    cases t with
    | leaf x =>
      rw [show S = {x} from by ext y; simp [← ht.2 y], Finset.card_singleton] at hcard; omega
    | node _ _ => simp
  obtain ⟨u, v, huv, hsib, hdu, hdv⟩ := exists_deepest_siblings ht.1 hmax
  obtain ⟨huL, hvL⟩ := areSiblings_mem_leaves hsib
  have huS := (ht.2 u).mp huL; have hvS := (ht.2 v).mp hvL
  have step1 : ∃ (t₁ : HuffmanTree α) (v₁ : α), t₁.UniqueLeavesOn S ∧ v₁ ∈ S ∧ v₁ ≠ a ∧
      t₁.AreSiblings a v₁ ∧ t₁.depth a = t₁.maxDepth ∧ t₁.depth v₁ = t₁.maxDepth ∧
      t₁.weightedPathLength w ≤ t.weightedPathLength w := by
    by_cases hau : a = u
    · subst hau; exact ⟨t, v, ht, hvS, huv.symm, hsib, hdu, hdv, le_rfl⟩
    · by_cases hav : a = v
      · subst hav; exact ⟨t, u, ht, huS, huv, areSiblings_symm.mp hsib, hdv, hdu, le_rfl⟩
      · obtain ⟨ht₁, hda₁, hwpl₁⟩ := swap_min_to_maxDepth w ht haS huS hdu (ha_min u huS)
        exact ⟨t.swapLeaves a u, v, ht₁, hvS, Ne.symm hav, by
          simpa [Equiv.swap_apply_of_ne_of_ne (Ne.symm hav) huv.symm] using
            areSiblings_swapLeaves a u hsib, hda₁,
          by rw [depth_swapLeaves a u t ht.1 v,
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hav) huv.symm, swapLeaves_maxDepth, hdv], hwpl₁⟩
  obtain ⟨t₁, v₁, ht₁, hv₁S, hv₁a, hsib₁, hda₁, hdv₁, hwpl₁⟩ := step1
  by_cases hbv₁ : b = v₁
  · subst hbv₁; exact ⟨t₁, ht₁, ⟨hsib₁, hda₁, hdv₁⟩, hwpl₁⟩
  · obtain ⟨ht₂, hdb₂, hwpl₂⟩ := swap_min_to_maxDepth w ht₁ hbS hv₁S hdv₁ (hb_min v₁ hv₁S hv₁a)
    exact ⟨t₁.swapLeaves b v₁, ht₂, ⟨by
      simpa [Equiv.swap_apply_of_ne_of_ne hab hv₁a.symm] using areSiblings_swapLeaves b v₁ hsib₁,
      by rw [depth_swapLeaves b v₁ t₁ ht₁.1 a, Equiv.swap_apply_of_ne_of_ne hab hv₁a.symm,
        swapLeaves_maxDepth, hda₁], hdb₂⟩, hwpl₂.trans hwpl₁⟩

/-- **Huffman Exchange Lemma (optimal trees)**: in an optimal tree `t` on `S` (`2 ≤ S.card`), an
optimal tree `t'` of equal weighted path length places `a, b` as deepest sibling leaves. -/
theorem huffmanTree_optimal_exchange_siblings [DecidableEq α] (w : α → ℝ) {t : HuffmanTree α}
    {S : Finset α} (ht : t.UniqueLeavesOn S)
    (hopt : ∀ u : HuffmanTree α, u.UniqueLeavesOn S →
      t.weightedPathLength w ≤ u.weightedPathLength w)
    (hcard : 2 ≤ S.card) {a b : α} (haS : a ∈ S) (hbS : b ∈ S) (hab : a ≠ b)
    (ha_min : ∀ x ∈ S, w a ≤ w x) (hb_min : ∀ x ∈ S, x ≠ a → w b ≤ w x) :
    ∃ t' : HuffmanTree α, t'.UniqueLeavesOn S ∧ t'.AreDeepestSiblings a b ∧
      t'.weightedPathLength w = t.weightedPathLength w :=
  let ⟨t', ht', hsib, hle⟩ := huffmanTree_exchange_le w ht hcard haS hbS hab ha_min hb_min
  ⟨t', ht', hsib, le_antisymm hle (hopt t' ht')⟩

/-- Replaces every leaf labeled `a` by subtree `sub`. -/
@[expose] def expandLeaf [DecidableEq α] (t : HuffmanTree α) (a : α) (sub : HuffmanTree α) :
    HuffmanTree α := match t with
  | .leaf x => if x = a then sub else .leaf x
  | .node l r => .node (l.expandLeaf a sub) (r.expandLeaf a sub)

/-- Collapses a sibling pair `(a, b)` into a single leaf `a`. -/
@[expose] def collapseSiblings [DecidableEq α] (t : HuffmanTree α) (a b : α) : HuffmanTree α :=
  match t with
  | .leaf x => .leaf x
  | .node l r => if (l = .leaf a ∧ r = .leaf b) ∨ (l = .leaf b ∧ r = .leaf a) then .leaf a
    else .node (l.collapseSiblings a b) (r.collapseSiblings a b)

private lemma expandLeaf_of_not_mem [DecidableEq α] (t : HuffmanTree α) (a : α)
    (sub : HuffmanTree α) (ha : a ∉ t.leaves) : t.expandLeaf a sub = t := by
  induction t with | leaf _ => simp_all [expandLeaf, Ne.symm] | node _ _ ihl ihr =>
    simp only [leaves_node, List.mem_append, not_or] at ha; simp [expandLeaf, ihl ha.1, ihr ha.2]

private lemma sumWeights_congr_leaves (w w' : α → ℝ) {t : HuffmanTree α}
    (h : ∀ x ∈ t.leaves, w x = w' x) : t.sumWeights w = t.sumWeights w' := by
  induction t with | leaf x => exact h x List.mem_cons_self | node _ _ ihl ihr =>
    simp only [leaves_node, List.mem_append] at h
    simp [ihl fun x hx ↦ h x (.inl hx), ihr fun x hx ↦ h x (.inr hx)]

private lemma weightedPathLength_congr_leaves (w w' : α → ℝ) {t : HuffmanTree α}
    (h : ∀ x ∈ t.leaves, w x = w' x) : t.weightedPathLength w = t.weightedPathLength w' := by
  induction t with | leaf _ => simp | node _ _ ihl ihr =>
    simp only [leaves_node, List.mem_append] at h
    have hl := fun x hx ↦ h x (.inl hx); have hr := fun x hx ↦ h x (.inr hx)
    simp [ihl hl, ihr hr, sumWeights_congr_leaves w w' hl, sumWeights_congr_leaves w w' hr]

private lemma expandLeaf_sum_wpl [DecidableEq α] (w : α → ℝ) (a b : α) {t : HuffmanTree α}
    (hnd : t.leaves.Nodup) (ha : a ∈ t.leaves) :
    let w' : α → ℝ := fun x ↦ if x = a then w a + w b else w x
    (t.expandLeaf a (.node (.leaf a) (.leaf b))).sumWeights w = t.sumWeights w' ∧
      (t.expandLeaf a (.node (.leaf a) (.leaf b))).weightedPathLength w =
        t.weightedPathLength w' + (w a + w b) := by
  intro w'; induction t with
  | leaf _ => simp only [leaves_leaf, List.mem_singleton] at ha; subst ha; simp [expandLeaf, w']
  | node l r ihl ihr =>
    rw [leaves_node, List.nodup_append] at hnd; rcases hnd with ⟨hndl, hndr, hdisj⟩
    rcases List.mem_append.mp ha with haL | haR
    · have haR : a ∉ r.leaves := fun h ↦ hdisj a haL a h rfl
      have hc : ∀ x ∈ r.leaves, w x = w' x :=
        fun x hx ↦ by simp [w', show x ≠ a from fun h ↦ haR (h ▸ hx)]
      obtain ⟨hsL, hwL⟩ := ihl hndl haL
      rw [expandLeaf, expandLeaf_of_not_mem r a _ haR, sumWeights_node, weightedPathLength_node,
        hsL, hwL, sumWeights_congr_leaves w w' hc, weightedPathLength_congr_leaves w w' hc]
      exact ⟨rfl, by simp only [weightedPathLength_node]; ring⟩
    · have haL : a ∉ l.leaves := fun h ↦ hdisj a h a haR rfl
      have hc : ∀ x ∈ l.leaves, w x = w' x :=
        fun x hx ↦ by simp [w', show x ≠ a from fun h ↦ haL (h ▸ hx)]
      obtain ⟨hsR, hwR⟩ := ihr hndr haR
      rw [expandLeaf, expandLeaf_of_not_mem l a _ haL, sumWeights_node, weightedPathLength_node,
        hsR, hwR, sumWeights_congr_leaves w w' hc, weightedPathLength_congr_leaves w w' hc]
      exact ⟨rfl, by simp only [weightedPathLength_node]; ring⟩

lemma uniqueLeavesOn_expandLeaf [DecidableEq α] {t' : HuffmanTree α} {S' : Finset α}
    (ht' : t'.UniqueLeavesOn S') {a b : α} (ha : a ∈ S') (hb : b ∉ S') :
    (t'.expandLeaf a (.node (.leaf a) (.leaf b))).UniqueLeavesOn (insert b S') := by
  have hmem (u : HuffmanTree α) (x : α) :
      x ∈ (u.expandLeaf a (.node (.leaf a) (.leaf b))).leaves ↔
        x ∈ u.leaves ∨ (a ∈ u.leaves ∧ x = b) := by
    induction u with
    | leaf y => by_cases hy : y = a <;> simp [expandLeaf, hy, Ne.symm]
    | node _ _ ihl ihr => simp only [expandLeaf, leaves_node, List.mem_append, ihl, ihr]; tauto
  have hnd (u : HuffmanTree α) (hnd : u.leaves.Nodup) (hb_u : b ∉ u.leaves) :
      (u.expandLeaf a (.node (.leaf a) (.leaf b))).leaves.Nodup := by
    induction u with
    | leaf y =>
      by_cases hy : y = a
      · subst hy; simp [expandLeaf, show y ≠ b from fun h ↦ hb_u (by simp [h])]
      · simp only [expandLeaf, hy, ↓reduceIte, leaves_leaf, List.nodup_singleton]
    | node l r ihl ihr =>
      rw [leaves_node, List.nodup_append] at hnd
      simp only [leaves_node, List.mem_append, not_or] at hb_u
      rw [expandLeaf, leaves_node, List.nodup_append]
      refine ⟨ihl hnd.1 hb_u.1, ihr hnd.2.1 hb_u.2, fun x hxl y hxr ↦ ?_⟩; rintro rfl
      rw [hmem l x] at hxl; rw [hmem r x] at hxr
      rcases hxl with h1 | ⟨haL, rfl⟩ <;> rcases hxr with h2 | ⟨haR, hxb⟩
      exacts [hnd.2.2 x h1 x h2 rfl, (hb_u.1 (hxb ▸ h1)).elim, (hb_u.2 h2).elim,
        hnd.2.2 a haL a haR rfl]
  exact ⟨hnd t' ht'.1 fun h ↦ hb ((ht'.2 b).mp h), fun x ↦ by
    rw [hmem t' x, ht'.2 x, ht'.2 a, Finset.mem_insert]; tauto⟩

/-- **Merge Reduction Identity (expansion)**: expanding leaf `a` to `(a, b)` shifts weighted path
length by `w a + w b` under the merged weight `w'`. -/
theorem weightedPathLength_expandLeaf [DecidableEq α] (w : α → ℝ) {t' : HuffmanTree α}
    {S' : Finset α} (ht' : t'.UniqueLeavesOn S') {a : α} (b : α) (ha : a ∈ S') :
    (t'.expandLeaf a (.node (.leaf a) (.leaf b))).weightedPathLength w =
      t'.weightedPathLength (fun x ↦ if x = a then w a + w b else w x) + (w a + w b) :=
  (expandLeaf_sum_wpl w a b ht'.1 ((ht'.2 a).mpr ha)).2

private lemma collapseSiblings_of_not_mem [DecidableEq α] {a b : α} (t : HuffmanTree α)
    (hnot : a ∉ t.leaves ∨ b ∉ t.leaves) : t.collapseSiblings a b = t := by
  induction t with | leaf _ => rfl | node l r ihl ihr =>
    simp only [leaves_node, List.mem_append, not_or] at hnot; rw [collapseSiblings]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hnot with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp at h1 h2
    · rw [ihl (hnot.imp And.left And.left), ihr (hnot.imp And.right And.right)]

private lemma collapse_branch_step (w w' : α → ℝ) (a b : α)
    {t₁ t₁' t₂ : HuffmanTree α} (hnd₁' : t₁'.leaves.Nodup) (hnd₂ : t₂.leaves.Nodup)
    (hdisj : ∀ x ∈ t₁.leaves, ∀ y ∈ t₂.leaves, x ≠ y)
    (hmem₁ : ∀ z, z ∈ t₁'.leaves ↔ z ∈ t₁.leaves ∧ z ≠ b)
    (hsum₁ : t₁'.sumWeights w' = t₁.sumWeights w)
    (hwpl₁ : t₁.weightedPathLength w = t₁'.weightedPathLength w' + (w a + w b))
    (hb₂ : b ∉ t₂.leaves) (hc : ∀ z ∈ t₂.leaves, w z = w' z) :
    (t₁'.node t₂).leaves.Nodup ∧ (∀ z, z ∈ (t₁'.node t₂).leaves ↔
      (z ∈ t₁.leaves ∨ z ∈ t₂.leaves) ∧ z ≠ b) ∧
      (t₁'.node t₂).sumWeights w' = (t₁.node t₂).sumWeights w ∧
      (t₁.node t₂).weightedPathLength w = (t₁'.node t₂).weightedPathLength w' + (w a + w b) := by
  refine ⟨by rw [leaves_node, List.nodup_append]; exact ⟨hnd₁', hnd₂,
      fun z hz u hu heq ↦ hdisj z ((hmem₁ z).mp hz).1 u hu heq⟩,
    fun z ↦ ?_, by rw [sumWeights_node, sumWeights_node, hsum₁, ← sumWeights_congr_leaves w w' hc],
    by rw [weightedPathLength_node, weightedPathLength_node, hwpl₁,
      weightedPathLength_congr_leaves w w' hc, sumWeights_congr_leaves w w' hc, ← hsum₁]; ring⟩
  simp only [leaves_node, List.mem_append, hmem₁ z]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, hb⟩ ↦ ⟨.inl h1, hb⟩) (fun h2 ↦ ⟨.inr h2, fun hz ↦ hb₂ (hz ▸ h2)⟩),
    fun ⟨h, hzb⟩ ↦ h.elim (fun h1 ↦ .inl ⟨h1, hzb⟩) .inr⟩

private lemma collapseSiblings_sum_wpl [DecidableEq α] (w : α → ℝ) {t : HuffmanTree α}
    (hnd : t.leaves.Nodup) {a b : α} (hab : a ≠ b) (hsib : t.AreSiblings a b) :
    let w' : α → ℝ := fun x ↦ if x = a then w a + w b else w x
    (t.collapseSiblings a b).leaves.Nodup ∧
      (∀ z, z ∈ (t.collapseSiblings a b).leaves ↔ z ∈ t.leaves ∧ z ≠ b) ∧
      (t.collapseSiblings a b).sumWeights w' = t.sumWeights w ∧
      t.weightedPathLength w = (t.collapseSiblings a b).weightedPathLength w' + (w a + w b) := by
  intro w'; induction t with | leaf _ => simp [AreSiblings] at hsib | node l r ihl ihr =>
    rw [leaves_node, List.nodup_append] at hnd; rcases hnd with ⟨hndl, hndr, hdisj⟩
    by_cases hbase : (l = .leaf a ∧ r = .leaf b) ∨ (l = .leaf b ∧ r = .leaf a)
    · rw [show (node l r).collapseSiblings a b = leaf a by simp [collapseSiblings, hbase]]
      refine ⟨List.nodup_singleton a, fun z ↦ ?_,
        by rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [w']; ring,
        by rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp; ring⟩
      rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> by_cases hzb : z =
        b <;> simp [hzb, hab, eq_comm]
    · rw [show (node l r).collapseSiblings a b =
          node (l.collapseSiblings a b) (r.collapseSiblings a b) by simp [collapseSiblings, hbase]]
      simp only [AreSiblings, hbase, false_or] at hsib
      rcases hsib with hsL | hsR
      · obtain ⟨hndL, hmemL, hsumL, hwplL⟩ := ihl hndl hsL
        have ha_r : a ∉ r.leaves := fun h ↦ hdisj a (areSiblings_mem_leaves hsL).1 a h rfl
        rw [collapseSiblings_of_not_mem r (.inl ha_r)]
        obtain ⟨hnd', hmem', hsum', hwpl'⟩ := collapse_branch_step w w' a b hndL hndr hdisj
          hmemL hsumL hwplL (fun h ↦ hdisj b (areSiblings_mem_leaves hsL).2 b h rfl)
          (fun z hz ↦ by simp [w', show z ≠ a from fun h ↦ ha_r (h ▸ hz)])
        exact ⟨hnd', fun z ↦ by simpa only [leaves_node, List.mem_append] using hmem' z,
          hsum', hwpl'⟩
      · obtain ⟨hndR, hmemR, hsumR, hwplR⟩ := ihr hndr hsR
        have ha_l : a ∉ l.leaves := fun h ↦ hdisj a h a (areSiblings_mem_leaves hsR).1 rfl
        rw [collapseSiblings_of_not_mem l (.inl ha_l)]
        obtain ⟨hnd', hmem', hsum', hwpl'⟩ := collapse_branch_step w w' a b hndR hndl
          (fun x hx y hy heq ↦ (hdisj y hy x hx heq.symm)) hmemR hsumR hwplR
          (fun h ↦ hdisj b h b (areSiblings_mem_leaves hsR).2 rfl)
          (fun z hz ↦ by simp [w', show z ≠ a from fun h ↦ ha_l (h ▸ hz)])
        refine ⟨by rw [leaves_node]; exact (List.perm_append_comm.nodup_iff).mp hnd', fun z ↦ ?_,
          ?_, ?_⟩
        · simp only [leaves_node, List.mem_append] at hmem' ⊢
          rw [or_comm (a := z ∈ l.leaves), or_comm (a := z ∈ l.leaves) (b := z ∈ r.leaves)]
          exact hmem' z
        · rw [sumWeights_node, sumWeights_node] at hsum' ⊢; linarith
        · rw [weightedPathLength_node, weightedPathLength_node] at hwpl' ⊢; linarith

/-- **Merge Reduction Identity (collapse)**: collapsing sibling leaves `(a, b)` in a valid tree
`t` on `S` yields a valid tree on `S.erase b` satisfying the exact merge reduction identity. -/
theorem weightedPathLength_collapseSiblings [DecidableEq α] (w : α → ℝ) {t : HuffmanTree α}
    {S : Finset α} (ht : t.UniqueLeavesOn S) {a b : α} (hab : a ≠ b) (hsib : t.AreSiblings a b) :
    (t.collapseSiblings a b).UniqueLeavesOn (S.erase b) ∧
      t.weightedPathLength w =
        (t.collapseSiblings a b).weightedPathLength (fun x ↦ if x = a then w a + w b else w x) +
          (w a + w b) := by
  obtain ⟨hnd, hmem, _, hwpl⟩ := collapseSiblings_sum_wpl w ht.1 hab hsib
  exact ⟨⟨hnd, fun z ↦ by rw [hmem z, ht.2 z, Finset.mem_erase, and_comm]⟩, hwpl⟩

/-- Any injective prefix-free binary code `c` on a nonempty finite set `S` is dominated pointwise
in length by a valid `HuffmanTree` on `S`. -/
theorem exists_huffmanTree_depth_le_of_isPrefixFree [DecidableEq α] :
    ∀ (N : ℕ) (S : Finset α) (c : α → List Bool), ∑ x ∈ S, (c x).length ≤ N → S.Nonempty →
      (∀ x ∈ S, ∀ y ∈ S, c x <+: c y → x = y) →
      ∃ t : HuffmanTree α, t.UniqueLeavesOn S ∧ ∀ x ∈ S, t.depth x ≤ (c x).length := by
  intro N; induction N using Nat.strongRecOn with | _ N ih =>
    intro S c hsum hSne hpf
    by_cases hnil : ∃ x ∈ S, c x = []
    · obtain ⟨x, hx, hcx⟩ := hnil
      have hSx : S = {x} := by
        ext y; exact ⟨fun hy ↦ by simp [hpf x hx y hy (hcx ▸ List.nil_prefix)],
          fun hy ↦ Finset.mem_singleton.mp hy ▸ hx⟩
      exact ⟨.leaf x, ⟨List.nodup_singleton x, fun z ↦ by simp [hSx]⟩, fun y _ ↦ by simp⟩
    · push Not at hnil; let tail : α → List Bool := fun x ↦ (c x).tail
      let S₀ := S.filter fun x ↦ (c x).head? = some false
      let S₁ := S.filter fun x ↦ (c x).head? = some true
      have hsplit : ∀ x ∈ S, c x = false :: tail x ∨ c x = true :: tail x := fun x hx ↦ by
        obtain ⟨hd, _, hcd⟩ := List.exists_cons_of_ne_nil (hnil x hx); cases hd <;> simp [tail, hcd]
      have hdisj : Disjoint S₀ S₁ :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by rw [h1] at h2; simp at h2
      have hunion : S₀ ∪ S₁ = S := by
        ext x; exact ⟨fun hx ↦ (Finset.mem_union.mp hx).elim (fun h ↦ (Finset.mem_filter.mp h).1)
            (fun h ↦ (Finset.mem_filter.mp h).1),
          fun hx ↦ (hsplit x hx).elim
            (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, by simp [h]⟩))
            (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by simp [h]⟩))⟩
      have hmk (b : Bool) (T : Finset α) (hTS : T ⊆ S) (hTne : T.Nonempty)
          (hb : ∀ x ∈ T, (c x).head? = some b) :
          ∃ t : HuffmanTree α, t.UniqueLeavesOn T ∧ ∀ x ∈ T, t.depth x ≤ (tail x).length := by
        have h1 : ∑ x ∈ T, ((tail x).length + 1) = ∑ x ∈ T, (c x).length :=
          Finset.sum_congr rfl fun x hx ↦ by
            dsimp only [tail]; rw [List.length_tail]
            exact Nat.sub_add_cancel (List.length_pos_of_ne_nil (hnil x (hTS hx)))
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
        have h2 := Finset.sum_le_sum_of_subset (f := fun x ↦ (c x).length) hTS
        have hcard := Finset.card_pos.mpr hTne
        have hcT : ∀ x ∈ T, c x = b :: tail x := fun x hx ↦ by
          rcases hsplit x (hTS hx) with h | h <;>
            (have hbx := hb x hx; rw [h] at hbx; cases b <;> simp_all)
        exact ih _ (by omega) T tail le_rfl hTne fun x hx y hy hp ↦ hpf x (hTS hx) y (hTS hy)
          (by rw [hcT x hx, hcT y hy]; exact List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
      by_cases h0 : S₀.Nonempty <;> by_cases h1 : S₁.Nonempty
      · obtain ⟨t₀, ht₀, hd₀⟩ := hmk false S₀ (Finset.filter_subset _ _) h0
          fun x hx ↦ (Finset.mem_filter.mp hx).2
        obtain ⟨t₁, ht₁, hd₁⟩ := hmk true S₁ (Finset.filter_subset _ _) h1
          fun x hx ↦ (Finset.mem_filter.mp hx).2
        refine ⟨.node t₀ t₁, ⟨?_, fun x ↦ ?_⟩, fun x hx ↦ ?_⟩
        · rw [leaves_node, List.nodup_append]
          exact ⟨ht₀.1, ht₁.1, fun a ha b hb hab ↦ by
            subst hab; exact Finset.disjoint_left.mp hdisj ((ht₀.2 a).mp ha) ((ht₁.2 a).mp hb)⟩
        · rw [leaves_node, List.mem_append, ht₀.2 x, ht₁.2 x, ← Finset.mem_union, hunion]
        · have hxlen : (tail x).length + 1 = (c x).length := by
            dsimp only [tail]; rw [List.length_tail]
            exact Nat.sub_add_cancel (List.length_pos_of_ne_nil (hnil x hx))
          rcases Finset.mem_union.mp (hunion.symm ▸ hx) with hx0 | hx1
          · rw [depth_node_left ((ht₀.2 x).mpr hx0)]; have := hd₀ x hx0; omega
          · rw [depth_node_right (fun hm ↦ Finset.disjoint_left.mp hdisj ((ht₀.2 x).mp hm) hx1)
                ((ht₁.2 x).mpr hx1)]; have := hd₁ x hx1; omega
      · have hS₀ : S₀ = S := by simpa [Finset.not_nonempty_iff_eq_empty.mp h1] using hunion
        obtain ⟨t, ht, hd⟩ := hmk false S₀ (Finset.filter_subset _ _) h0
          fun x hx ↦ (Finset.mem_filter.mp hx).2
        exact ⟨t, hS₀ ▸ ht, fun x hx ↦ (hd x (hS₀ ▸ hx)).trans (by simp [tail])⟩
      · have hS₁ : S₁ = S := by simpa [Finset.not_nonempty_iff_eq_empty.mp h0] using hunion
        obtain ⟨t, ht, hd⟩ := hmk true S₁ (Finset.filter_subset _ _) h1
          fun x hx ↦ (Finset.mem_filter.mp hx).2
        exact ⟨t, hS₁ ▸ ht, fun x hx ↦ (hd x (hS₁ ▸ hx)).trans (by simp [tail])⟩
      · obtain ⟨x, hx⟩ := hSne; rcases Finset.mem_union.mp (hunion.symm ▸ hx) with hx0 | hx1
        exacts [absurd ⟨x, hx0⟩ h0, absurd ⟨x, hx1⟩ h1]

end HuffmanTree

/-- Extracts the minimum-weight `(weight, tree)` pair and remaining elements from `m :: xs`. -/
@[expose] def popMinPair {α : Type*} (m : ℝ × HuffmanTree α) :
    List (ℝ × HuffmanTree α) → (ℝ × HuffmanTree α) × List (ℝ × HuffmanTree α)
  | [] => (m, [])
  | x :: xs => let r := popMinPair (if x.1 < m.1 then x else m) xs
    (r.1, (if x.1 < m.1 then m else x) :: r.2)

private lemma popMinPair_length {α : Type*} (m : ℝ × HuffmanTree α)
    (xs : List (ℝ × HuffmanTree α)) : (popMinPair m xs).2.length = xs.length := by
  induction xs generalizing m with | nil => rfl | cons _ _ ih => simp [popMinPair, ih]

private lemma popMinPair_perm {α : Type*} (m : ℝ × HuffmanTree α)
    (xs : List (ℝ × HuffmanTree α)) :
    ((popMinPair m xs).1 :: (popMinPair m xs).2).Perm (m :: xs) := by
  induction xs generalizing m with | nil => exact .refl _ | cons x xs ih =>
    simp only [popMinPair]; set m' := if x.1 < m.1 then x else m
    set o := if x.1 < m.1 then m else x
    have hsw : List.Perm (m' :: o :: xs) (m :: x :: xs) := by
      by_cases h : x.1 < m.1 <;> simp only [m', o, h, ↓reduceIte]
      exacts [.swap m x xs, .refl _]
    exact (List.Perm.swap o _ _).trans (((ih m').cons o).trans ((List.Perm.swap _ _ _).trans hsw))

private lemma popMinPair_le {α : Type*} (m : ℝ × HuffmanTree α)
    (xs : List (ℝ × HuffmanTree α)) : ∀ y ∈ (popMinPair m xs).2, (popMinPair m xs).1.1 ≤ y.1 := by
  induction xs generalizing m with | nil => simp [popMinPair] | cons x xs ih =>
    simp only [popMinPair]; set m' := if x.1 < m.1 then x else m
    set o := if x.1 < m.1 then m else x
    have hm' : m'.1 ≤ o.1 := by dsimp [m', o]; split_ifs <;> linarith
    have hp : (popMinPair m' xs).1.1 ≤ m'.1 := by
      rcases List.mem_cons.mp ((popMinPair_perm m' xs).symm.subset List.mem_cons_self) with h | h
      exacts [le_of_eq (congrArg Prod.fst h.symm), ih m' m' h]
    intro y hy; rcases List.mem_cons.mp hy with rfl | hy'; exacts [hp.trans hm', ih m' y hy']

private lemma popMinPair_map {α : Type*} (f : HuffmanTree α → HuffmanTree α)
    (m : ℝ × HuffmanTree α) (xs : List (ℝ × HuffmanTree α)) :
    popMinPair (m.1, f m.2) (xs.map fun p ↦ (p.1, f p.2)) =
      (((popMinPair m xs).1.1, f (popMinPair m xs).1.2),
        (popMinPair m xs).2.map fun p ↦ (p.1, f p.2)) := by
  induction xs generalizing m with | nil => simp [popMinPair] | cons x _ ih =>
    simp only [List.map_cons, popMinPair]; by_cases h : x.1 < m.1 <;> simp [h, ih]

/-- Bottom-up recursive Huffman tree builder: merges the two minimum-weight pairs repeatedly. -/
@[expose] def huffmanBuild {α : Type*} : List (ℝ × HuffmanTree α) → Option (HuffmanTree α)
  | [] => none
  | [(_, t)] => some t
  | x :: y :: rest => match _h : popMinPair x (y :: rest) with
    | (_, []) => some (popMinPair x (y :: rest)).1.2
    | (p₁, x₁ :: xs₁') => let r₂ := popMinPair x₁ xs₁'
      huffmanBuild ((p₁.1 + r₂.1.1, .node p₁.2 r₂.1.2) :: r₂.2)
termination_by xs => xs.length
decreasing_by
  have h1 := popMinPair_length x (y :: rest); have h2 := popMinPair_length x₁ xs₁'
  rw [_h] at h1; simp only [List.length_cons] at h1 h2 ⊢; omega

@[simp] lemma huffmanBuild_nil {α : Type*} :
    huffmanBuild ([] : List (ℝ × HuffmanTree α)) = none := by rw [huffmanBuild]

@[simp] lemma huffmanBuild_singleton {α : Type*} (w : ℝ) (t : HuffmanTree α) :
    huffmanBuild [(w, t)] = some t := by rw [huffmanBuild]

private lemma huffmanBuild_cons_cons {α : Type*} (x y : ℝ × HuffmanTree α)
    (rest : List (ℝ × HuffmanTree α)) {p₁ x₁ : ℝ × HuffmanTree α}
    {xs₁' : List (ℝ × HuffmanTree α)} (h : popMinPair x (y :: rest) = (p₁, x₁ :: xs₁')) :
    huffmanBuild (x :: y :: rest) = huffmanBuild ((p₁.1 + (popMinPair x₁ xs₁').1.1,
      .node p₁.2 (popMinPair x₁ xs₁').1.2) :: (popMinPair x₁ xs₁').2) := by
  conv_lhs => rw [huffmanBuild]
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rename_i heq; rw [h] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; rfl

private lemma huffmanBuild_map {α : Type*} (f : HuffmanTree α → HuffmanTree α)
    (hf : ∀ l r, f (.node l r) = .node (f l) (f r)) :
    ∀ (N : ℕ) (items : List (ℝ × HuffmanTree α)), items.length ≤ N →
      huffmanBuild (items.map fun p ↦ (p.1, f p.2)) = (huffmanBuild items).map f := by
  intro N; induction N using Nat.strongRecOn with | _ N ih =>
    intro items hlen; match items with
    | [] | [(_, _)] => simp
    | x :: y :: rest =>
      have hp1 := popMinPair_map f x (y :: rest); have hlen1 := popMinPair_length x (y :: rest)
      rcases hres1 : popMinPair x (y :: rest) with ⟨p₁, _ | ⟨x₁, xs₁'⟩⟩
      · rw [hres1] at hlen1; simp at hlen1
      · have hp2 := popMinPair_map f x₁ xs₁'; have hlen2 := popMinPair_length x₁ xs₁'
        have hp1' : popMinPair (x.1, f x.2) ((y.1, f y.2) :: rest.map fun p ↦ (p.1, f p.2)) =
            ((p₁.1, f p₁.2), (x₁.1, f x₁.2) :: xs₁'.map fun p ↦ (p.1, f p.2)) := by
          simpa [hres1] using hp1
        rw [List.map_cons, List.map_cons, huffmanBuild_cons_cons _ _ _ hp1',
          huffmanBuild_cons_cons _ _ _ hres1]
        have hstep : ((p₁.1 + (popMinPair x₁ xs₁').1.1,
            HuffmanTree.node p₁.2 (popMinPair x₁ xs₁').1.2)
              :: (popMinPair x₁ xs₁').2).length < N := by
          rw [hres1] at hlen1; simp only [List.length_cons] at hlen1 hlen2 hlen ⊢; omega
        simp only [hp2, ← hf]; exact ih _ hstep _ le_rfl

private lemma exists_eq_map_of_perm_map {α β : Type*} (g : α → β) :
    ∀ {L₁ : List β} {L₂ : List α}, L₁.Perm (L₂.map g) →
      ∃ L₃ : List α, L₁ = L₃.map g ∧ L₃.Perm L₂
  | [], L₂, h => by cases L₂ with | nil => exact ⟨[], rfl, .nil⟩ | cons _ _ => simp at h
  | _ :: _, L₂, h => by
    classical
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (h.subset List.mem_cons_self)
    have hp2 := List.perm_cons_erase ha
    obtain ⟨L₃', rfl, hL₃'⟩ :=
      exists_eq_map_of_perm_map g (h.trans (by simpa using hp2.map g)).cons_inv
    exact ⟨a :: L₃', rfl, (hL₃'.cons a).trans hp2.symm⟩

private lemma huffmanTree_opt_fromList {α : Type*} [DecidableEq α] :
    ∀ (N : ℕ) (xs : List α) (w : α → ℝ),
      xs.length ≤ N → xs ≠ [] → xs.Nodup → (∀ x ∈ xs, 0 ≤ w x) →
      ∃ t : HuffmanTree α, huffmanBuild (xs.map fun a ↦ (w a, .leaf a)) = some t ∧
        t.UniqueLeavesOn xs.toFinset ∧ ∀ u : HuffmanTree α, u.UniqueLeavesOn xs.toFinset →
          t.weightedPathLength w ≤ u.weightedPathLength w := by
  intro N; induction N using Nat.strongRecOn with | _ N ih =>
    intro xs w hlen hne hnd hwnn
    cases xs with | nil => exact absurd rfl hne | cons x₀ xs' => cases xs' with
    | nil =>
      refine ⟨.leaf x₀, by simp, ⟨List.nodup_singleton x₀, fun z ↦ by simp⟩, fun u hu ↦ ?_⟩
      rw [HuffmanTree.weightedPathLength_leaf,
        HuffmanTree.weightedPathLength_eq_sum_mul_depth w hu.1,
        show u.leaves.toFinset = {x₀} from by ext z; simp [hu.2 z], Finset.sum_singleton]
      exact mul_nonneg (hwnn x₀ List.mem_cons_self) (Nat.cast_nonneg _)
    | cons x₁ rest =>
      have hlen1 := popMinPair_length (w x₀, .leaf x₀) ((x₁ :: rest).map fun a ↦ (w a, .leaf a))
      have hperm1 := popMinPair_perm (w x₀, .leaf x₀) ((x₁ :: rest).map fun a ↦ (w a, .leaf a))
      have hle1 := popMinPair_le (w x₀, .leaf x₀) ((x₁ :: rest).map fun a ↦ (w a, .leaf a))
      rcases hres1 : popMinPair (w x₀, .leaf x₀) ((x₁ :: rest).map fun a ↦ (w a, .leaf a)) with
        ⟨p₁, _ | ⟨y₁, ys₁⟩⟩
      · rw [hres1] at hlen1; simp at hlen1
      · set res₂ := popMinPair y₁ ys₁
        have hperm2 := popMinPair_perm y₁ ys₁; have hle2 := popMinPair_le y₁ ys₁
        obtain ⟨L₃, hL₃_map, hL₃_perm⟩ :=
          exists_eq_map_of_perm_map (L₂ := x₀ :: x₁ :: rest) (fun a : α ↦ (w a, .leaf a))
            ((hperm2.cons p₁).trans
              (by rw [hres1] at hperm1; simpa only [List.map_cons] using hperm1))
        rcases L₃ with _ | ⟨a, _ | ⟨b, ys⟩⟩
        · cases hL₃_map
        · cases (List.cons.inj hL₃_map).2
        simp only [List.map_cons, List.cons.injEq] at hL₃_map
        obtain ⟨ha_eq, hb_eq, hys_eq⟩ := hL₃_map
        have hnd_L₃ := hL₃_perm.nodup_iff.mpr hnd
        have hab : a ≠ b := fun h ↦ by subst h; simp at hnd_L₃
        have ha_ys : a ∉ ys := fun h ↦ by simp [h] at hnd_L₃
        have hb_ys : b ∉ ys := fun h ↦ by simp [h] at hnd_L₃
        let w' : α → ℝ := fun z ↦ if z = a then w a + w b else w z
        have hlen_sub : (a :: ys).length < N := by
          have hpeq := hL₃_perm.length_eq; simp only [List.length_cons] at hpeq hlen ⊢; omega
        obtain ⟨t', hbuild', ht', hopt'⟩ := ih _ hlen_sub (a :: ys) w' le_rfl (List.cons_ne_nil _ _)
          (List.nodup_cons.mpr ⟨ha_ys, (List.nodup_cons.mp (List.nodup_cons.mp hnd_L₃).2).2⟩)
          (fun z hz ↦ by
            dsimp [w']; split_ifs with hza
            · exact add_nonneg (hwnn a (hL₃_perm.subset List.mem_cons_self))
                (hwnn b (hL₃_perm.subset (.tail _ List.mem_cons_self)))
            · exact hwnn z ((List.mem_cons.mp hz).elim (fun h ↦ absurd h hza)
                fun h ↦ hL₃_perm.subset (.tail _ (.tail _ h))))
        let sub : HuffmanTree α := .node (.leaf a) (.leaf b); let t := t'.expandLeaf a sub
        have hmap_eq : ((p₁.1 + res₂.1.1, HuffmanTree.node p₁.2 res₂.1.2) :: res₂.2) =
            ((a :: ys).map fun z ↦ (w' z, HuffmanTree.leaf z)).map
              (fun p ↦ (p.1, p.2.expandLeaf a sub)) := by
          simp only [List.map_cons, List.map_map]; congr 1
          · rw [ha_eq, hb_eq]; simp [w', HuffmanTree.expandLeaf, sub]
          · rw [hys_eq, List.map_congr_left]; intro z hz
            simp [w', show z ≠ a from fun h ↦ ha_ys (h ▸ hz), HuffmanTree.expandLeaf]
        have hbuild_t : huffmanBuild ((x₀ :: x₁ :: rest).map fun z ↦ (w z, .leaf z)) = some t := by
          have hres1' := hres1; rw [List.map_cons] at hres1'; dsimp only [res₂] at hmap_eq
          rw [List.map_cons, List.map_cons, huffmanBuild_cons_cons _ _ _ hres1', hmap_eq,
            huffmanBuild_map (fun u : HuffmanTree α ↦ u.expandLeaf a sub) (fun _ _ ↦ rfl)
              (a :: ys).length _ (by simp), hbuild']; rfl
        have hS_eq : (x₀ :: x₁ :: rest).toFinset = insert b (a :: ys).toFinset := by
          ext z; simp only [List.mem_toFinset, Finset.mem_insert]
          rw [← hL₃_perm.mem_iff]; simp only [List.mem_cons]; tauto
        have ha_in' : a ∈ (a :: ys).toFinset := by simp
        have hb_not' : b ∉ (a :: ys).toFinset := by simp [hab.symm, hb_ys]
        refine ⟨t, hbuild_t, hS_eq ▸ HuffmanTree.uniqueLeavesOn_expandLeaf ht' ha_in' hb_not',
          fun u hu ↦ ?_⟩
        have ha_min : ∀ z ∈ (x₀ :: x₁ :: rest).toFinset, w a ≤ w z := fun z hz ↦ by
          rcases List.mem_cons.mp (hL₃_perm.symm.subset (List.mem_toFinset.mp hz)) with rfl | hz''
          · exact le_rfl
          · have h := hle1 _ (by rw [hres1]; exact hperm2.subset (by
              rcases List.mem_cons.mp hz'' with rfl | hzy
              · rw [hb_eq]; exact List.mem_cons_self
              · rw [hys_eq]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hzy)))
            rwa [hres1, ha_eq] at h
        have hb_min : ∀ z ∈ (x₀ :: x₁ :: rest).toFinset, z ≠ a → w b ≤ w z := fun z hz hza ↦ by
          rcases List.mem_cons.mp (hL₃_perm.symm.subset (List.mem_toFinset.mp hz)) with rfl | hz''
          · exact absurd rfl hza
          · rcases List.mem_cons.mp hz'' with rfl | hzy
            · exact le_rfl
            · have h := hle2 _ (by rw [hys_eq]; exact List.mem_map_of_mem hzy); rwa [hb_eq] at h
        obtain ⟨u_sw, hu_sw, hsib_sw, _⟩ := HuffmanTree.huffmanTree_exchange_le w hu
          (Finset.one_lt_card.mpr ⟨a, hS_eq ▸ Finset.mem_insert_of_mem ha_in',
            b, hS_eq ▸ Finset.mem_insert_self _ _, hab⟩)
          (hS_eq ▸ Finset.mem_insert_of_mem ha_in') (hS_eq ▸ Finset.mem_insert_self _ _)
          hab ha_min hb_min
        obtain ⟨hu_col, _⟩ := HuffmanTree.weightedPathLength_collapseSiblings w hu_sw hab hsib_sw.1
        rw [hS_eq, Finset.erase_insert hb_not'] at hu_col
        have hwpl_t := HuffmanTree.weightedPathLength_expandLeaf w ht' b ha_in'
        have hopt_u := hopt' (u_sw.collapseSiblings a b) hu_col
        dsimp only [t, sub] at hwpl_t ⊢; linarith

private lemma univ_toList_ne_nil {X : Type*} [Fintype X] (p : PMF X) :
    (Finset.univ : Finset X).toList ≠ [] :=
  let ⟨x₀, _⟩ := p.support_nonempty; List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_univ x₀))

/-- Optimal Huffman binary tree constructed by bottom-up minimum-weight sibling merging. -/
def huffmanTree {X : Type*} [Fintype X] (p : PMF X) : HuffmanTree X := by
  classical
  let xs := (Finset.univ : Finset X).toList
  exact (huffmanBuild (xs.map fun x ↦ ((p x).toReal, .leaf x))).get (by
    obtain ⟨t, ht, _⟩ := huffmanTree_opt_fromList xs.length xs (fun x ↦ (p x).toReal)
      le_rfl (univ_toList_ne_nil p) (Finset.nodup_toList _) fun _ _ ↦ ENNReal.toReal_nonneg
    simp [ht])

/-- Binary Huffman prefix-free code induced by `huffmanTree p`. -/
def huffmanCode {X : Type*} [Fintype X] (p : PMF X) (x : X) : List Bool :=
  let _ := Classical.decEq X; (huffmanTree p).codeword x

/-- Definitional unfolding of `huffmanCode`. -/
lemma huffmanCode_def {X : Type*} [Fintype X] [DecidableEq X] (p : PMF X) (x : X) :
    huffmanCode p x = (huffmanTree p).codeword x := by
  have heq : Classical.decEq X = ‹DecidableEq X› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  rw [huffmanCode, heq]

private lemma huffmanTree_spec {X : Type*} [Fintype X] (p : PMF X) :
    (huffmanTree p).UniqueLeavesOn Finset.univ ∧
      ∀ u : HuffmanTree X, u.UniqueLeavesOn Finset.univ →
        (huffmanTree p).weightedPathLength (fun x ↦ (p x).toReal) ≤
          u.weightedPathLength (fun x ↦ (p x).toReal) := by
  let _ := Classical.decEq X; let xs := (Finset.univ : Finset X).toList
  obtain ⟨t, ht_b, ht_v, ht_o⟩ := huffmanTree_opt_fromList xs.length xs (fun x ↦ (p x).toReal)
    le_rfl (univ_toList_ne_nil p) (Finset.nodup_toList _) fun _ _ ↦ ENNReal.toReal_nonneg
  have ht_eq : huffmanTree p = t := by dsimp [huffmanTree]; dsimp only [xs] at ht_b; simp [ht_b]
  rw [← ht_eq, show xs.toFinset = Finset.univ from by ext x; simp [xs]] at ht_v ht_o
  exact ⟨ht_v, fun u hu ↦ ht_o u hu⟩

/-- `huffmanCode p` is an injective prefix-free binary code for every `p : PMF X`. -/
theorem isPrefixFreeCode_huffmanCode {X : Type*} [Fintype X] (p : PMF X) :
    IsPrefixFreeCode (huffmanCode p) := by
  classical
  have hpf := HuffmanTree.isPrefixFreeCode_codeword (huffmanTree_spec p).1
  exact isPrefixFreeCode_iff_forall_prefix.mpr fun x₁ x₂ h ↦
    isPrefixFreeCode_iff_forall_prefix.mp hpf x₁ x₂ (by simpa [huffmanCode_def] using h)

/-- **Huffman optimality theorem**: for any finite `PMF X` and any injective prefix-free binary
code `c' : X → List Bool`, the expected length of `huffmanCode p` is at most that of `c'`. -/
theorem huffmanSiblingMerge_optimalPrefixCode {X : Type*} [Fintype X] (p : PMF X)
    (c' : X → List Bool) (hc' : IsPrefixFreeCode c') :
    expectedCodeLength p (fun x ↦ (huffmanCode p x).length) ≤
      expectedCodeLength p (fun x ↦ (c' x).length) := by
  classical
  obtain ⟨ht_val, ht_opt⟩ := huffmanTree_spec p; obtain ⟨x₀, _⟩ := p.support_nonempty
  obtain ⟨u, hu_val, hu_le⟩ := HuffmanTree.exists_huffmanTree_depth_le_of_isPrefixFree
    (∑ x : X, (c' x).length) Finset.univ c' le_rfl ⟨x₀, Finset.mem_univ x₀⟩
    (fun x _ y _ h ↦ isPrefixFreeCode_iff_forall_prefix.mp hc' x y h)
  calc expectedCodeLength p (fun x ↦ (huffmanCode p x).length)
    _ = (huffmanTree p).weightedPathLength (fun x ↦ (p x).toReal) := by
        simp only [huffmanCode_def]
        exact (HuffmanTree.weightedPathLength_eq_expectedCodeLength p ht_val).symm
    _ ≤ u.weightedPathLength (fun x ↦ (p x).toReal) := ht_opt u hu_val
    _ = ∑ x : X, (p x).toReal * (u.depth x : ℝ) := by
        rw [HuffmanTree.weightedPathLength_eq_sum_mul_depth _ hu_val.1,
          show u.leaves.toFinset = Finset.univ from by ext x; simp [hu_val.2 x]]
    _ ≤ expectedCodeLength p (fun x ↦ (c' x).length) := by
        rw [expectedCodeLength_def]; exact Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (by exact_mod_cast hu_le x (Finset.mem_univ x))
            ENNReal.toReal_nonneg

end HuffmanCoding

/-! ### Non-Vacuity and Optimality Witnesses -/

section Witnesses

/-- Positive and strict-optimality witness for binary Huffman coding: on `Fin 3` with
weights `(1/2, 1/4, 1/4)`, `huffmanCode p` is prefix-free and attains `H_2(p) = 3/2`; on
`(1/2, 1/4, 1/8, 1/8)`, `huffmanCode p` achieves strictly smaller expected length `7/4` than the
uniform fixed-length code `2`. -/
theorem exists_huffman_witness :
    (∃ p : PMF (Fin 3),
      IsPrefixFreeCode (huffmanCode p) ∧
      expectedCodeLength p (fun i ↦ (huffmanCode p i).length) = pmfEntropyBase 2 p ∧
      pmfEntropyBase 2 p = 3 / 2) ∧
    (∃ (p : PMF (Fin 4)) (c' : Fin 4 → List Bool),
      IsPrefixFreeCode c' ∧
      expectedCodeLength p (fun i ↦ (huffmanCode p i).length) <
        expectedCodeLength p (fun i ↦ (c' i).length)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, c, hpf, hexp, hent⟩ := exists_fin_three_dyadic_pmf_attaining_entropy
    have hopt := huffmanSiblingMerge_optimalPrefixCode p c hpf
    have hlo := (isPrefixFreeCode_huffmanCode p).pmfEntropyBase_le_expectedCodeLength
      (by simp [Fintype.card_bool]) p
    rw [Fintype.card_bool] at hlo
    exact ⟨p, isPrefixFreeCode_huffmanCode p, le_antisymm (hopt.trans_eq hexp) hlo, hent⟩
  · let w : Fin 4 → ℝ≥0∞ := ![2⁻¹, 4⁻¹, 8⁻¹, 8⁻¹]
    have hw_sum : ∑ i : Fin 4, w i = 1 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp [Fin.sum_univ_four, w]) ENNReal.one_ne_top,
        Fin.sum_univ_four]
      repeat rw [ENNReal.toReal_add (by simp [w]) (by simp [w])]
      simp [w]; norm_num
    let p : PMF (Fin 4) := PMF.ofFintype w hw_sum
    let c₀ : Fin 4 → List Bool :=
      ![[false], [true, false], [true, true, false], [true, true, true]]
    let c' : Fin 4 → List Bool :=
      ![[false, false], [false, true], [true, false], [true, true]]
    have hpf₀ : IsPrefixFreeCode c₀ := isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨t, ht⟩ ↦ by
      fin_cases i <;> fin_cases j <;> simp [c₀] at ht ⊢
    have hpf' : IsPrefixFreeCode c' := isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨t, ht⟩ ↦ by
      fin_cases i <;> fin_cases j <;> simp [c'] at ht ⊢
    have hopt := huffmanSiblingMerge_optimalPrefixCode p c₀ hpf₀
    have hp0 : (p 0).toReal = 1 / 2 := by simp [p, w]
    have hp1 : (p 1).toReal = 1 / 4 := by change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num
    have hp2 : (p 2).toReal = 1 / 8 := by change (8⁻¹ : ℝ≥0∞).toReal = 1 / 8; norm_num
    have hp3 : (p 3).toReal = 1 / 8 := by change (8⁻¹ : ℝ≥0∞).toReal = 1 / 8; norm_num
    have hexp₀ : expectedCodeLength p (fun i ↦ (c₀ i).length) = 7 / 4 := by
      rw [expectedCodeLength_def, Fin.sum_univ_four, hp0, hp1, hp2, hp3]; simp [c₀]; norm_num
    have hexp' : expectedCodeLength p (fun i ↦ (c' i).length) = 2 := by
      rw [expectedCodeLength_def, Fin.sum_univ_four, hp0, hp1, hp2, hp3]; simp [c']; norm_num
    exact ⟨p, c', hpf', lt_of_le_of_lt hopt (by linarith)⟩

end Witnesses

end InformationTheory.SourceCoding

end
