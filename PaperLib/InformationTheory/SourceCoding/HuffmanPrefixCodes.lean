module

public import PaperLib.InformationTheory.SourceCoding.Core.HuffmanCoding

import PaperLib.InformationTheory.SourceCoding.Core.KraftShannon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# D-ary Huffman Prefix Trees, Optimality, and Shannon Bounds

Self-contained theory of full `D`-ary prefix-code trees (`DaryTree`), leaf codewords and
prefix-freeness (`DaryTree.isPrefixFreeCode_codeword`), sibling-leaf exchange induction
(`DaryTree.daryTree_exchange_le`), zero-padded `D`-ary Huffman optimality over prefix-free and
uniquely decodable codes (`daryHuffmanCode_optimalPrefixCode`,
`daryHuffmanCode_optimalUniquelyDecodable`), binary equivalence with `huffmanCode`, and Shannon
expected-length bounds (`huffmanTree_minimalExpectedLength_shannon`) under standard Lean axioms.

## Main declarations

- Tree & code API: `DaryTree`, `DaryTree.leaves`, `DaryTree.UniqueLeavesOn`, `DaryTree.maxDepth`,
  `DaryTree.findCodeword`, `DaryTree.codeword`, `DaryTree.codeword_def`, `DaryTree.depth`,
  `DaryTree.depth_def`, `DaryTree.map`, `DaryTree.sumWeights`, `DaryTree.weightedPathLength`,
  `DaryTree.isPrefixFreeCode_codeword`, `DaryTree.weightedPathLength_eq_sum_mul_depth`,
  `DaryTree.weightedPathLength_swap_sub`.
- Exchange & collapse: `DaryTree.AreSiblingGroup`, `DaryTree.AreDeepestSiblingGroup`,
  `DaryTree.areDeepestSiblingGroup_iff`, `DaryTree.exists_deepest_siblingGroup`,
  `DaryTree.daryTree_exchange_le`, `DaryTree.expandLeaf`, `DaryTree.collapseSiblingGroup`,
  `DaryTree.collapseSiblingGroup_spec`.
- Huffman & Shannon: `daryPadCount`, `daryPadCount_spec`, `daryPadWeight`, `daryHuffmanTree`,
  `daryHuffmanTree_spec`, `daryHuffmanTree_wpl_eq`, `daryHuffmanCode`, `daryHuffmanCode_def`,
  `isPrefixFreeCode_daryHuffmanCode`, `daryHuffmanCode_optimalPrefixCode`,
  `daryHuffmanCode_optimalUniquelyDecodable`, `huffmanTree_minimalExpectedLength_shannon`.
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory.SourceCoding

noncomputable section

/-! ## D-ary Huffman Prefix-Tree Optimality and Shannon Bounds -/

section DaryHuffman

/-- Full `D`-ary prefix-code tree over leaf alphabet `α`. -/
inductive DaryTree (D : ℕ) (α : Type*) : Type _
  | leaf (a : α) : DaryTree D α
  | node (children : Fin D → DaryTree D α) : DaryTree D α

namespace DaryTree

variable {D : ℕ} {α β : Type*}

/-- Left-to-right list of leaf symbols in a `DaryTree`. -/
@[expose] def leaves : DaryTree D α → List α
  | .leaf a => [a]
  | .node ch => (List.finRange D).flatMap fun d ↦ (ch d).leaves

@[simp] lemma leaves_leaf (a : α) : (leaf a : DaryTree D α).leaves = [a] := rfl

@[simp] lemma leaves_node (ch : Fin D → DaryTree D α) :
    (node ch).leaves = (List.finRange D).flatMap fun d ↦ (ch d).leaves := rfl

lemma leaves_node_mem_iff (ch : Fin D → DaryTree D α) (a : α) :
    a ∈ (node ch).leaves ↔ ∃ d : Fin D, a ∈ (ch d).leaves := by
  simp [leaves_node]

/-- Predicate asserting that `t` contains each symbol of `S` as a leaf exactly once. -/
@[expose] def UniqueLeavesOn (t : DaryTree D α) (S : Finset α) : Prop :=
  t.leaves.Nodup ∧ ∀ a : α, a ∈ t.leaves ↔ a ∈ S

@[grind =] lemma uniqueLeavesOn_iff {t : DaryTree D α} {S : Finset α} :
    t.UniqueLeavesOn S ↔ t.leaves.Nodup ∧ ∀ a : α, a ∈ t.leaves ↔ a ∈ S := Iff.rfl

/-- Maximum leaf depth in a `DaryTree`. -/
@[expose] def maxDepth : DaryTree D α → ℕ
  | .leaf _ => 0
  | .node ch => Finset.univ.sup fun d : Fin D ↦ (ch d).maxDepth + 1

@[simp] lemma maxDepth_leaf (a : α) : (leaf a : DaryTree D α).maxDepth = 0 := rfl

@[simp] lemma maxDepth_node (ch : Fin D → DaryTree D α) :
    (node ch).maxDepth = Finset.univ.sup fun d : Fin D ↦ (ch d).maxDepth + 1 := rfl

/-- Optional `D`-ary codeword path from root to leaf `a`. -/
@[expose] def findCodeword [DecidableEq α] : DaryTree D α → α → Option (List (Fin D))
  | .leaf b, a => if a = b then some [] else none
  | .node ch, a => (List.finRange D).findSome? fun d ↦ ((ch d).findCodeword a).map (d :: ·)

/-- Codeword assigned to `a` by a `DaryTree` (returning `[]` if `a` is absent). -/
@[expose] def codeword [DecidableEq α] (t : DaryTree D α) (a : α) : List (Fin D) :=
  (t.findCodeword a).getD []

/-- Definitional unfolding of `DaryTree.codeword` via `findCodeword`. -/
lemma codeword_def [DecidableEq α] (t : DaryTree D α) (a : α) :
    t.codeword a = (t.findCodeword a).getD [] := rfl

/-- Depth (codeword length) of symbol `a` in a `DaryTree`. -/
@[expose] def depth [DecidableEq α] (t : DaryTree D α) (a : α) : ℕ := (t.codeword a).length

/-- Definitional unfolding of `DaryTree.depth` as `(t.codeword a).length`. -/
lemma depth_def [DecidableEq α] (t : DaryTree D α) (a : α) : t.depth a = (t.codeword a).length :=
    rfl

@[simp] lemma findCodeword_leaf [DecidableEq α] (b a : α) :
    (leaf b : DaryTree D α).findCodeword a = if a = b then some [] else none := rfl

@[simp] lemma findCodeword_node [DecidableEq α] (ch : Fin D → DaryTree D α) (a : α) :
    (node ch).findCodeword a =
      (List.finRange D).findSome? fun d ↦ ((ch d).findCodeword a).map (d :: ·) := rfl

@[simp] lemma codeword_leaf [DecidableEq α] (b a : α) :
    (leaf b : DaryTree D α).codeword a = [] := by
  simp only [codeword, findCodeword_leaf]; split_ifs <;> rfl

@[simp] lemma depth_leaf [DecidableEq α] (b a : α) : (leaf b : DaryTree D α).depth a = 0 := by
  simp [depth]

/-- Relabels every leaf of a `DaryTree` by `f`. -/
@[expose] def map (f : α → β) : DaryTree D α → DaryTree D β
  | .leaf a => .leaf (f a)
  | .node ch => .node fun d ↦ (ch d).map f

@[simp] lemma map_leaf (f : α → β) (a : α) : (leaf a : DaryTree D α).map f = leaf (f a) := rfl

@[simp] lemma map_node (f : α → β) (ch : Fin D → DaryTree D α) :
    (node ch).map f = node fun d ↦ (ch d).map f := rfl

/-- Sum of symbol weights across all leaves of a `DaryTree`. -/
@[expose] def sumWeights (w : α → ℝ) : DaryTree D α → ℝ
  | .leaf a => w a
  | .node ch => ∑ d : Fin D, (ch d).sumWeights w

/-- Weighted external path length $\sum_a w(a)\, \mathrm{depth}_t(a)$. -/
@[expose] def weightedPathLength (w : α → ℝ) : DaryTree D α → ℝ
  | .leaf _ => 0
  | .node ch => ∑ d : Fin D, ((ch d).weightedPathLength w + (ch d).sumWeights w)

@[simp] lemma sumWeights_leaf (w : α → ℝ) (a : α) : (leaf a : DaryTree D α).sumWeights w = w a :=
  rfl

@[simp] lemma sumWeights_node (w : α → ℝ) (ch : Fin D → DaryTree D α) :
    (node ch).sumWeights w = ∑ d : Fin D, (ch d).sumWeights w := rfl

@[simp] lemma weightedPathLength_leaf (w : α → ℝ) (a : α) :
    (leaf a : DaryTree D α).weightedPathLength w = 0 := rfl

@[simp] lemma weightedPathLength_node (w : α → ℝ) (ch : Fin D → DaryTree D α) :
    (node ch).weightedPathLength w =
      ∑ d : Fin D, ((ch d).weightedPathLength w + (ch d).sumWeights w) := rfl

lemma findCodeword_isSome_iff [DecidableEq α] (t : DaryTree D α) (a : α) :
    (t.findCodeword a).isSome ↔ a ∈ t.leaves := by
  induction t with
  | leaf b => by_cases h : a = b <;> simp [h]
  | node ch ih => simp [findCodeword_node, List.isSome_findSome?, ih]

private lemma depth_of_not_mem [DecidableEq α] {t : DaryTree D α} {a : α} (ha : a ∉ t.leaves) :
    t.depth a = 0 := by
  simp [depth, codeword, Option.not_isSome_iff_eq_none.mp (mt (findCodeword_isSome_iff t a).mp ha)]

private lemma leaves_node_nodup_branch {ch : Fin D → DaryTree D α} (hnd : (node ch).leaves.Nodup) :
    (∀ d, (ch d).leaves.Nodup) ∧
      ∀ d₁ d₂, d₁ ≠ d₂ → ∀ a, a ∈ (ch d₁).leaves → a ∉ (ch d₂).leaves := by
  rw [leaves_node, List.nodup_flatMap] at hnd
  refine ⟨fun d ↦ hnd.1 d (List.mem_finRange d), fun d₁ d₂ hne a ha1 ha2 ↦ ?_⟩
  have hpw := List.pairwise_iff_getElem.mp hnd.2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact (by simpa using hpw d₁.1 d₂.1 (by simp) (by simp) hlt : List.Disjoint _ _) ha1 ha2
  · exact (by simpa using hpw d₂.1 d₁.1 (by simp) (by simp) hlt : List.Disjoint _ _) ha2 ha1

private lemma findSome?_eq_some_unique {ι γ : Type*} {L : List ι} {f : ι → Option γ}
    {a : ι} {y : γ} (ha : a ∈ L) (hfa : f a = some y) (hu : ∀ x ∈ L, x ≠ a → f x = none) :
    L.findSome? f = some y := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hxs
    · simp [hfa]
    · by_cases hxa : x = a
      · subst hxa; simp [hfa]
      · simp only [List.findSome?_cons, hu x List.mem_cons_self hxa]
        exact ih hxs fun z hz ↦ hu z (List.mem_cons_of_mem x hz)

lemma codeword_node_of_mem [DecidableEq α] {ch : Fin D → DaryTree D α}
    (hnd : (node ch).leaves.Nodup) {d : Fin D} {a : α} (ha : a ∈ (ch d).leaves) :
    (node ch).codeword a = d :: (ch d).codeword a := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((findCodeword_isSome_iff (ch d) a).mpr ha)
  have hfind : (node ch).findCodeword a = some (d :: w) := by
    rw [findCodeword_node]
    refine findSome?_eq_some_unique (List.mem_finRange d) (by simp [hw]) fun d' _ hne ↦ ?_
    have hna := (leaves_node_nodup_branch hnd).2 d d' hne.symm a ha
    simp [Option.not_isSome_iff_eq_none.mp (mt (findCodeword_isSome_iff (ch d') a).mp hna)]
  simp [codeword, hfind, hw]

lemma depth_node_of_mem [DecidableEq α] {ch : Fin D → DaryTree D α}
    (hnd : (node ch).leaves.Nodup) {d : Fin D} {a : α} (ha : a ∈ (ch d).leaves) :
    (node ch).depth a = (ch d).depth a + 1 := by simp [depth, codeword_node_of_mem hnd ha]

lemma depth_le_maxDepth [DecidableEq α] (t : DaryTree D α) (hnd : t.leaves.Nodup) (a : α) :
    t.depth a ≤ t.maxDepth := by
  induction t with
  | leaf _ => simp
  | node ch ih =>
    by_cases ha : a ∈ (node ch).leaves
    · obtain ⟨d, had⟩ := (leaves_node_mem_iff ch a).mp ha
      rw [depth_node_of_mem hnd had, maxDepth_node]
      have h1 := ih d ((leaves_node_nodup_branch hnd).1 d)
      have h2 := Finset.le_sup (f := fun d' : Fin D ↦ (ch d').maxDepth + 1) (Finset.mem_univ d)
      omega
    · rw [depth_of_not_mem ha]; exact Nat.zero_le _

lemma prefix_eq_of_nodup [DecidableEq α] {t : DaryTree D α} (hnd : t.leaves.Nodup)
    {a b : α} (ha : a ∈ t.leaves) (hb : b ∈ t.leaves) (hp : t.codeword a <+: t.codeword b) :
    a = b := by
  induction t with
  | leaf _ => simp only [leaves_leaf, List.mem_singleton] at ha hb; exact ha.trans hb.symm
  | node ch ih =>
    obtain ⟨d₁, ha1⟩ := (leaves_node_mem_iff ch a).mp ha
    obtain ⟨d₂, hb2⟩ := (leaves_node_mem_iff ch b).mp hb
    rw [codeword_node_of_mem hnd ha1, codeword_node_of_mem hnd hb2] at hp
    have hd : d₁ = d₂ := by rcases hp with ⟨_, ht⟩; exact (List.cons.inj ht).1
    subst hd
    exact ih d₁ ((leaves_node_nodup_branch hnd).1 d₁) ha1 hb2 (List.cons_prefix_cons.mp hp).2

/-- Every `DaryTree` valid on `Finset.univ` induces an injective prefix-free `D`-ary code. -/
theorem isPrefixFreeCode_codeword [Fintype α] [DecidableEq α] {t : DaryTree D α}
    (ht : t.UniqueLeavesOn Finset.univ) : _root_.InformationTheory.IsPrefixFreeCode t.codeword :=
  _root_.InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun a b ↦
    prefix_eq_of_nodup ht.1 ((ht.2 a).mpr (Finset.mem_univ a)) ((ht.2 b).mpr (Finset.mem_univ b))

private lemma leaves_length_pos_and_mod (hD : 2 ≤ D) (t : DaryTree D α) :
    1 ≤ t.leaves.length ∧ (t.leaves.length - 1) % (D - 1) = 0 := by
  induction t with
  | leaf _ => simp
  | node ch ih =>
    have hlen : (node ch).leaves.length = ∑ d : Fin D, (ch d).leaves.length := by
      rw [leaves_node, List.length_flatMap, Fin.sum_univ_def]
    have hex : ∀ d : Fin D, ∃ k : ℕ, (ch d).leaves.length = 1 + k * (D - 1) := fun d ↦ by
      obtain ⟨hpos, hmod⟩ := ih d
      have hdiv := Nat.div_add_mod ((ch d).leaves.length - 1) (D - 1)
      rw [hmod, add_zero, mul_comm] at hdiv
      exact ⟨((ch d).leaves.length - 1) / (D - 1), by omega⟩
    choose k hk using hex
    have hsum : (node ch).leaves.length = 1 + (1 + ∑ d : Fin D, k d) * (D - 1) := by
      rw [hlen]; simp_rw [hk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.sum_mul]
      have : D = 1 + 1 * (D - 1) := by omega
      linarith
    rw [hsum]; exact ⟨by omega, by simp [Nat.mul_mod_left]⟩

private lemma leaves_toFinset_node [DecidableEq α] (ch : Fin D → DaryTree D α) :
    (node ch).leaves.toFinset = Finset.univ.biUnion fun d : Fin D ↦ (ch d).leaves.toFinset := by
  ext a; simp

private lemma branch_pairwiseDisjoint [DecidableEq α] {ch : Fin D → DaryTree D α}
    (hnd : (node ch).leaves.Nodup) :
    ((Finset.univ : Finset (Fin D)) : Set (Fin D)).PairwiseDisjoint
      fun d ↦ (ch d).leaves.toFinset := fun d₁ _ d₂ _ hne ↦
  Finset.disjoint_left.mpr fun a h1 h2 ↦
    (leaves_node_nodup_branch hnd).2 d₁ d₂ hne a (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)

lemma sumWeights_eq_sum [DecidableEq α] (w : α → ℝ) {t : DaryTree D α} (hnd : t.leaves.Nodup) :
    t.sumWeights w = ∑ a ∈ t.leaves.toFinset, w a := by
  induction t with | leaf _ => simp | node ch ih =>
    rw [sumWeights_node, leaves_toFinset_node, Finset.sum_biUnion (branch_pairwiseDisjoint hnd)]
    exact Finset.sum_congr rfl fun d _ ↦ ih d ((leaves_node_nodup_branch hnd).1 d)

/-- Weighted path length equals the sum over leaves of weight times codeword depth. -/
theorem weightedPathLength_eq_sum_mul_depth [DecidableEq α] (w : α → ℝ) {t : DaryTree D α}
    (hnd : t.leaves.Nodup) :
    t.weightedPathLength w = ∑ a ∈ t.leaves.toFinset, w a * (t.depth a : ℝ) := by
  induction t with | leaf _ => simp | node ch ih =>
    rw [weightedPathLength_node, leaves_toFinset_node,
      Finset.sum_biUnion (branch_pairwiseDisjoint hnd)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hnd_d := (leaves_node_nodup_branch hnd).1 d
    have hc : ∑ a ∈ (ch d).leaves.toFinset, w a * ((node ch).depth a : ℝ) =
        ∑ a ∈ (ch d).leaves.toFinset, (w a * ((ch d).depth a : ℝ) + w a) :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [depth_node_of_mem hnd (List.mem_toFinset.mp ha), Nat.cast_add, Nat.cast_one]; ring
    rw [hc, Finset.sum_add_distrib, ← ih d hnd_d, ← sumWeights_eq_sum w hnd_d]

lemma map_leaves (f : α → β) (t : DaryTree D α) : (t.map f).leaves = t.leaves.map f := by
  induction t with | leaf _ => simp | node ch ih =>
    simp only [map_node, leaves_node, List.map_flatMap]; congr 1; funext d; exact ih d

lemma map_maxDepth (f : α → β) (t : DaryTree D α) : (t.map f).maxDepth = t.maxDepth := by
  induction t with | leaf _ => simp | node ch ih =>
    simp only [map_node, maxDepth_node]; congr 1; funext d; rw [ih d]

lemma map_sumWeights (f : α → β) (w : β → ℝ) (t : DaryTree D α) :
    (t.map f).sumWeights w = t.sumWeights (w ∘ f) := by
  induction t with | leaf _ => simp | node ch ih =>
    simp only [map_node, sumWeights_node]; exact Finset.sum_congr rfl fun d _ ↦ ih d

lemma map_weightedPathLength (f : α → β) (w : β → ℝ) (t : DaryTree D α) :
    (t.map f).weightedPathLength w = t.weightedPathLength (w ∘ f) := by
  induction t with | leaf _ => simp | node ch ih =>
    simp only [map_node, weightedPathLength_node]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [ih d, map_sumWeights]

lemma map_depth_of_injOn [DecidableEq α] [DecidableEq β] {f : α → β} {t : DaryTree D α}
    (hnd : t.leaves.Nodup) (hinj : Set.InjOn f {a | a ∈ t.leaves}) {a : α} (ha : a ∈ t.leaves) :
    (t.map f).depth (f a) = t.depth a := by
  induction t with | leaf _ => simp | node ch ih =>
    obtain ⟨d, had⟩ := (leaves_node_mem_iff ch a).mp ha
    have hnd' : (node fun d' ↦ (ch d').map f).leaves.Nodup := by
      rw [← map_node, map_leaves]; exact hnd.map_on fun x hx y hy h ↦ hinj hx hy h
    rw [map_node, depth_node_of_mem hnd' (by rw [map_leaves]; exact List.mem_map_of_mem had),
      depth_node_of_mem hnd had, ih d ((leaves_node_nodup_branch hnd).1 d)
      (fun x hx y hy ↦ hinj ((leaves_node_mem_iff ch x).mpr ⟨d, hx⟩)
        ((leaves_node_mem_iff ch y).mpr ⟨d, hy⟩)) had]

private lemma uniqueLeavesOn_swap [DecidableEq α] {t : DaryTree D α} {S : Finset α}
    (ht : t.UniqueLeavesOn S) {u v : α} (hu : u ∈ S) (hv : v ∈ S) :
    (t.map (Equiv.swap u v)).UniqueLeavesOn S := by
  refine ⟨by rw [map_leaves]; exact ht.1.map (Equiv.swap u v).injective, fun a ↦ ?_⟩
  conv_lhs => rw [(Equiv.swap_apply_self u v a).symm]
  rw [map_leaves, List.mem_map_of_injective (Equiv.swap u v).injective, ht.2]
  rcases eq_or_ne a u with rfl | hau
  · simp [hu, hv]
  · rcases eq_or_ne a v with rfl | hav
    · simp [hu, hv]
    · simp [Equiv.swap_apply_of_ne_of_ne hau hav]

/-- Swapping two leaves `u, v ∈ S` changes weighted path length by `(w u - w v) * (d v - d u)`. -/
theorem weightedPathLength_swap_sub [DecidableEq α] (w : α → ℝ) {t : DaryTree D α}
    {S : Finset α} (ht : t.UniqueLeavesOn S) {u v : α} (hu : u ∈ S) (hv : v ∈ S) :
    (t.map (Equiv.swap u v)).weightedPathLength w - t.weightedPathLength w =
      (w u - w v) * ((t.depth v : ℝ) - (t.depth u : ℝ)) := by
  rw [map_weightedPathLength, weightedPathLength_eq_sum_mul_depth _ ht.1,
    weightedPathLength_eq_sum_mul_depth _ ht.1,
    show t.leaves.toFinset = S from by ext x; simp [ht.2 x]]
  by_cases huv : u = v
  · subst huv; simp
  · have hv_in : v ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
    have hrest : ∑ a ∈ (S.erase u).erase v, (w ∘ Equiv.swap u v) a * (t.depth a : ℝ) =
        ∑ a ∈ (S.erase u).erase v, w a * (t.depth a : ℝ) := Finset.sum_congr rfl fun a ha ↦ by
      obtain ⟨hav, ha'⟩ := Finset.mem_erase.mp ha
      simp [Function.comp, Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp ha').1 hav]
    rw [← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hv_in, hrest,
      ← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hv_in]
    simp [Function.comp]; ring

/-- `D`-ary sibling-leaf predicate: `A` is the set of `D` leaf children of some node in `t`. -/
@[expose] def AreSiblingGroup (A : Finset α) : DaryTree D α → Prop
  | .leaf _ => False
  | .node ch =>
    ((∀ d : Fin D, ∃ a : α, ch d = .leaf a) ∧ ∀ a : α, a ∈ A ↔ ∃ d : Fin D, ch d = .leaf a) ∨
      ∃ d : Fin D, (ch d).AreSiblingGroup A

/-- Deepest `D`-ary sibling-leaf predicate: every member of `A` lies at depth `t.maxDepth`. -/
@[expose] def AreDeepestSiblingGroup [DecidableEq α] (t : DaryTree D α) (A : Finset α) : Prop :=
  t.AreSiblingGroup A ∧ ∀ a ∈ A, t.depth a = t.maxDepth

/-- Characterization of `DaryTree.AreDeepestSiblingGroup`. -/
@[grind =] lemma areDeepestSiblingGroup_iff [DecidableEq α] {t : DaryTree D α}
    {A : Finset α} :
    t.AreDeepestSiblingGroup A ↔ t.AreSiblingGroup A ∧ ∀ a ∈ A, t.depth a = t.maxDepth := Iff.rfl

@[simp] lemma areSiblingGroup_leaf (A : Finset α) (a : α) :
    (leaf a : DaryTree D α).AreSiblingGroup A ↔ False := Iff.rfl

@[simp] lemma areSiblingGroup_node (A : Finset α) (ch : Fin D → DaryTree D α) :
    (node ch).AreSiblingGroup A ↔
      ((∀ d : Fin D, ∃ a : α, ch d = .leaf a) ∧
        ∀ a : α, a ∈ A ↔ ∃ d : Fin D, ch d = .leaf a) ∨
      ∃ d : Fin D, (ch d).AreSiblingGroup A := Iff.rfl

lemma areSiblingGroup_mem_leaves {t : DaryTree D α} {A : Finset α}
    (h : t.AreSiblingGroup A) : ∀ a ∈ A, a ∈ t.leaves := by
  induction t with | leaf _ => exact h.elim | node ch ih =>
    intro a ha; rcases h with ⟨_, hA⟩ | ⟨d, hd⟩
    · obtain ⟨d, hcd⟩ := (hA a).mp ha; exact (leaves_node_mem_iff ch a).mpr ⟨d, by simp [hcd]⟩
    · exact (leaves_node_mem_iff ch a).mpr ⟨d, ih d hd a ha⟩

private lemma areSiblingGroup_swap [DecidableEq α] (u v : α) {t : DaryTree D α} {A : Finset α}
    (h : t.AreSiblingGroup A) :
    (t.map (Equiv.swap u v)).AreSiblingGroup (A.image (Equiv.swap u v)) := by
  induction t with | leaf _ => exact h.elim | node ch ih =>
    rw [map_node, areSiblingGroup_node]
    rcases h with ⟨hch, hA⟩ | ⟨d, hd⟩
    · refine .inl ⟨fun d ↦ let ⟨a, ha⟩ := hch d; ⟨Equiv.swap u v a, by rw [ha, map_leaf]⟩,
        fun a ↦ by
          simp only [Finset.mem_image]
          refine ⟨fun ⟨b, hb, hba⟩ ↦ let ⟨d, hd⟩ := (hA b).mp hb; ⟨d, by rw [hd, map_leaf, hba]⟩,
            fun ⟨d, hd⟩ ↦ ?_⟩
          obtain ⟨b, hb⟩ := hch d; simp only [hb, map_leaf, leaf.injEq] at hd
          exact ⟨b, (hA b).mpr ⟨d, hb⟩, hd⟩⟩
    · exact .inr ⟨d, ih d hd⟩

private lemma leaf_of_maxDepth_zero (hD : 1 ≤ D) {t : DaryTree D α} (hmax : t.maxDepth = 0) :
    ∃ a : α, t = .leaf a := by
  cases t with | leaf a => exact ⟨a, rfl⟩ | node ch =>
    rw [maxDepth_node] at hmax
    have := Finset.le_sup (f := fun d : Fin D ↦ (ch d).maxDepth + 1) (Finset.mem_univ ⟨0, hD⟩)
    omega

/-- Any duplicate-free `D`-ary tree with `1 ≤ t.maxDepth` (`1 ≤ D`) has a `D`-element deepest
sibling group. -/
theorem exists_deepest_siblingGroup [DecidableEq α] (hD : 1 ≤ D) {t : DaryTree D α}
    (hnd : t.leaves.Nodup) (hmax : 1 ≤ t.maxDepth) :
    ∃ A : Finset α, A.card = D ∧ t.AreDeepestSiblingGroup A := by
  induction t with
  | leaf _ => simp at hmax
  | node ch ih =>
    have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
    obtain ⟨d₀, _, hd₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun d : Fin D ↦ (ch d).maxDepth + 1
    have hmax_eq : (node ch).maxDepth = (ch d₀).maxDepth + 1 := by rw [maxDepth_node, hd₀]
    by_cases hs0 : (ch d₀).maxDepth = 0
    · have hch_leaf : ∀ d : Fin D, ∃ a : α, ch d = .leaf a := fun d ↦
        leaf_of_maxDepth_zero hD (by
          have := Finset.le_sup (f := fun d' : Fin D ↦ (ch d').maxDepth + 1) (Finset.mem_univ d)
          omega)
      choose f hf_eq using hch_leaf
      have hf_inj : Function.Injective f := fun d₁ d₂ heq ↦ by
        by_contra hne
        exact (leaves_node_nodup_branch hnd).2 d₁ d₂ hne (f d₁)
          (by simp [hf_eq d₁]) (by simp [hf_eq d₂, heq])
      refine ⟨Finset.univ.image f, by simpa using Finset.card_image_of_injective Finset.univ hf_inj,
        .inl ⟨fun d ↦ ⟨f d, hf_eq d⟩, fun a ↦ ⟨fun ha ↦ by
          rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact ⟨d, hf_eq d⟩, fun ⟨d, hd⟩ ↦
          Finset.mem_image.mpr ⟨d, Finset.mem_univ d, leaf.inj ((hf_eq d).symm.trans hd)⟩⟩⟩,
        fun a ha ↦ ?_⟩
      rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩
      rw [depth_node_of_mem hnd (by simp [hf_eq d] : f d ∈ (ch d).leaves), hf_eq d, depth_leaf,
        hmax_eq, hs0]
    · obtain ⟨A, hAcard, hAsib, hAmax⟩ := ih d₀ ((leaves_node_nodup_branch hnd).1 d₀) (by omega)
      refine ⟨A, hAcard, .inr ⟨d₀, hAsib⟩, fun a ha ↦ ?_⟩
      rw [depth_node_of_mem hnd (areSiblingGroup_mem_leaves hAsib a ha), hAmax a ha, hmax_eq]

private lemma image_swap_eq [DecidableEq α] {F : Finset α} {a u : α}
    (ha : a ∉ F) (hu : u ∈ F) : F.image (Equiv.swap a u) = insert a (F.erase u) := by
  ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
  refine ⟨fun ⟨x, hx, hxz⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hxu : x = u
    · subst hxu; simp [← hxz]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h : x = a ↦ ha (h ▸ hx)) hxu] at hxz
      subst hxz; exact .inr ⟨hxu, hx⟩
  · rcases h with rfl | ⟨hzu, hzF⟩
    · exact ⟨u, hu, Equiv.swap_apply_right z u⟩
    · exact ⟨z, hzF, Equiv.swap_apply_of_ne_of_ne (fun h : z = a ↦ ha (h ▸ hzF)) hzu⟩

/-- **`D`-ary Exchange Lemma**: relocating `D` minimum-weight leaves `A ⊆ S` to a deepest
sibling group does not increase weighted path length. -/
theorem daryTree_exchange_le [DecidableEq α] (hD : 2 ≤ D) (w : α → ℝ) {t : DaryTree D α}
    {S A : Finset α} (ht : t.UniqueLeavesOn S) (hAS : A ⊆ S) (hAcard : A.card = D)
    (hmin : ∀ a ∈ A, ∀ x ∈ S, x ∉ A → w a ≤ w x) :
    ∃ t' : DaryTree D α, t'.UniqueLeavesOn S ∧ t'.AreDeepestSiblingGroup A ∧
      t'.weightedPathLength w ≤ t.weightedPathLength w := by
  have hScard : D ≤ S.card := hAcard ▸ Finset.card_le_card hAS
  have hmax : 1 ≤ t.maxDepth := by
    cases t with
    | leaf x =>
      rw [show S = {x} from by ext y; simp [← ht.2 y], Finset.card_singleton] at hScard; omega
    | node ch =>
      rw [maxDepth_node]
      have := Finset.le_sup (f := fun d : Fin D ↦ (ch d).maxDepth + 1)
        (Finset.mem_univ ⟨0, by omega⟩)
      omega
  obtain ⟨F, hFcard, hFsib⟩ := exists_deepest_siblingGroup (by omega) ht.1 hmax
  have haux : ∀ (m : ℕ) (t₀ : DaryTree D α) (F₀ : Finset α),
      (A \ F₀).card ≤ m → t₀.UniqueLeavesOn S → F₀.card = D → t₀.AreDeepestSiblingGroup F₀ →
      ∃ t' : DaryTree D α, t'.UniqueLeavesOn S ∧ t'.AreDeepestSiblingGroup A ∧
        t'.weightedPathLength w ≤ t₀.weightedPathLength w := by
    intro m; induction m with
    | zero =>
      intro t₀ F₀ hm ht₀ hF₀card hF₀sib
      have heq : A = F₀ := Finset.eq_of_subset_of_card_le
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hm)))
        (by omega)
      exact ⟨t₀, ht₀, heq ▸ hF₀sib, le_rfl⟩
    | succ m ih =>
      intro t₀ F₀ hm ht₀ hF₀card hF₀sib
      by_cases hdone : A \ F₀ = ∅
      · exact ⟨t₀, ht₀, (Finset.eq_of_subset_of_card_le
          (Finset.sdiff_eq_empty_iff_subset.mp hdone) (by omega)) ▸ hF₀sib, le_rfl⟩
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hdone
        obtain ⟨haA, haF⟩ := Finset.mem_sdiff.mp ha
        have hFAne : (F₀ \ A).Nonempty := by
          by_contra hFAe
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hFAe
          exact haF (Finset.eq_of_subset_of_card_le hFAe (by omega) ▸ haA)
        obtain ⟨u, hu⟩ := hFAne; obtain ⟨huF, huA⟩ := Finset.mem_sdiff.mp hu
        have haS : a ∈ S := hAS haA
        have huS : u ∈ S := (ht₀.2 u).mp (areSiblingGroup_mem_leaves hF₀sib.1 u huF)
        have hdle : t₀.depth a ≤ t₀.depth u :=
          hF₀sib.2 u huF ▸ depth_le_maxDepth t₀ ht₀.1 a
        have hswap_wpl :
            (t₀.map (Equiv.swap a u)).weightedPathLength w ≤ t₀.weightedPathLength w := by
          have hdiff := weightedPathLength_swap_sub w ht₀ haS huS
          have : (0 : ℝ) ≤ (t₀.depth u : ℝ) - (t₀.depth a : ℝ) := by
            rw [sub_nonneg]; exact_mod_cast hdle
          nlinarith [sub_nonpos.mpr (hmin a haA u huS huA)]
        let F₁ := F₀.image (Equiv.swap a u)
        have hF₁_eq : F₁ = insert a (F₀.erase u) := image_swap_eq haF huF
        have hF₁sib : (t₀.map (Equiv.swap a u)).AreDeepestSiblingGroup F₁ := by
          refine ⟨areSiblingGroup_swap a u hF₀sib.1, fun x hx ↦ ?_⟩
          rcases Finset.mem_image.mp hx with ⟨y, hyF, rfl⟩
          rw [map_depth_of_injOn ht₀.1 (fun _ _ _ _ h ↦ (Equiv.swap a u).injective h)
            (areSiblingGroup_mem_leaves hF₀sib.1 y hyF), map_maxDepth, hF₀sib.2 y hyF]
        have hsdiff : A \ F₁ ⊂ A \ F₀ := Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ by
          obtain ⟨hzA, hzF₁⟩ := Finset.mem_sdiff.mp hz
          rw [hF₁_eq, Finset.mem_insert, not_or] at hzF₁
          exact Finset.mem_sdiff.mpr ⟨hzA, fun hzF ↦
            hzF₁.2 (Finset.mem_erase.mpr ⟨fun hzu ↦ huA (hzu ▸ hzA), hzF⟩)⟩,
          fun heq ↦ by have ha1 : a ∈ A \ F₁ := heq ▸ ha; simp [hF₁_eq] at ha1⟩
        obtain ⟨t', ht', hs', hwpl'⟩ := ih (t₀.map (Equiv.swap a u)) F₁
          (by have := Finset.card_lt_card hsdiff; omega) (uniqueLeavesOn_swap ht₀ haS huS)
          ((Finset.card_image_of_injective F₀ (Equiv.swap a u).injective).trans hF₀card) hF₁sib
        exact ⟨t', ht', hs', hwpl'.trans hswap_wpl⟩
  exact haux (A \ F).card t F le_rfl ht hFcard hFsib

/-- Replaces every leaf labeled `a` by subtree `sub`. -/
@[expose] def expandLeaf [DecidableEq α] (t : DaryTree D α) (a : α) (sub : DaryTree D α) :
    DaryTree D α :=
  match t with
  | .leaf x => if x = a then sub else .leaf x
  | .node ch => .node fun d ↦ (ch d).expandLeaf a sub

@[simp] lemma expandLeaf_leaf [DecidableEq α] (a : α) (sub : DaryTree D α) (x : α) :
    (leaf x : DaryTree D α).expandLeaf a sub = if x = a then sub else leaf x := rfl

@[simp] lemma expandLeaf_node [DecidableEq α] (a : α) (sub : DaryTree D α)
    (ch : Fin D → DaryTree D α) :
    (node ch).expandLeaf a sub = node fun d ↦ (ch d).expandLeaf a sub := rfl

/-- Collapses the `D`-ary sibling leaf group `A` into a single leaf `a₀`. -/
@[expose] def collapseSiblingGroup (t : DaryTree D α) (A : Finset α) (a₀ : α) :
    DaryTree D α :=
  match t with
  | .leaf a => .leaf a
  | .node ch => @ite _
      ((∀ d : Fin D, ∃ a, ch d = .leaf a) ∧ (∀ a, a ∈ A ↔ ∃ d, ch d = .leaf a))
      (Classical.propDecidable _) (.leaf a₀)
      (.node fun d ↦ (ch d).collapseSiblingGroup A a₀)

/-- Collapsing a single leaf leaves it unchanged. -/
@[simp] lemma collapseSiblingGroup_leaf (A : Finset α) (a₀ a : α) :
    (leaf a : DaryTree D α).collapseSiblingGroup A a₀ = leaf a := rfl

/-- Unfolding `collapseSiblingGroup` at an internal node. -/
lemma collapseSiblingGroup_node (A : Finset α) (a₀ : α) (ch : Fin D → DaryTree D α) :
    (node ch).collapseSiblingGroup A a₀ =
      @ite _ ((∀ d : Fin D, ∃ a, ch d = leaf a) ∧ (∀ a, a ∈ A ↔ ∃ d, ch d = leaf a))
        (Classical.propDecidable _) (leaf a₀)
        (node fun d ↦ (ch d).collapseSiblingGroup A a₀) := rfl

/-- Collapsing an internal node whose leaf children equal `A` returns `leaf a₀`. -/
lemma collapseSiblingGroup_node_top {A : Finset α} {a₀ : α} {ch : Fin D → DaryTree D α}
    (h1 : ∀ d : Fin D, ∃ a, ch d = leaf a) (h2 : ∀ a, a ∈ A ↔ ∃ d, ch d = leaf a) :
    (node ch).collapseSiblingGroup A a₀ = leaf a₀ := by
  rw [collapseSiblingGroup_node]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)

/-- Collapsing an internal node not directly matching `A` recurses into its children. -/
lemma collapseSiblingGroup_node_ne_top {A : Finset α} {a₀ : α} {ch : Fin D → DaryTree D α}
    (h : ¬ ((∀ d : Fin D, ∃ a, ch d = leaf a) ∧ ∀ a, a ∈ A ↔ ∃ d, ch d = leaf a)) :
    (node ch).collapseSiblingGroup A a₀ = node fun d ↦ (ch d).collapseSiblingGroup A a₀ := by
  rw [collapseSiblingGroup_node]; exact ite_eq_right_of_eq_false _ _ (eq_false h)

private lemma expandLeaf_of_not_mem [DecidableEq α] {t : DaryTree D α} {a : α}
    (sub : DaryTree D α) (ha : a ∉ t.leaves) : t.expandLeaf a sub = t := by
  induction t with | leaf x => simp [show x ≠ a from fun h ↦ ha (by simp [h])] | node ch ih =>
    rw [expandLeaf_node]; congr 1; funext d
    exact ih d fun hm ↦ ha ((leaves_node_mem_iff ch a).mpr ⟨d, hm⟩)

private lemma sumWeights_congr_leaves (w w' : α → ℝ) {t : DaryTree D α}
    (h : ∀ x ∈ t.leaves, w x = w' x) : t.sumWeights w = t.sumWeights w' := by
  induction t with | leaf x => exact h x List.mem_cons_self | node ch ih =>
    rw [sumWeights_node w, sumWeights_node w']
    exact Finset.sum_congr rfl fun d _ ↦
      ih d fun x hx ↦ h x ((leaves_node_mem_iff ch x).mpr ⟨d, hx⟩)

private lemma wpl_congr_leaves (w w' : α → ℝ) {t : DaryTree D α}
    (h : ∀ x ∈ t.leaves, w x = w' x) : t.weightedPathLength w = t.weightedPathLength w' := by
  induction t with | leaf _ => rfl | node ch ih =>
    rw [weightedPathLength_node w, weightedPathLength_node w']
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hs : ∀ x ∈ (ch d).leaves, w x = w' x :=
      fun x hx ↦ h x ((leaves_node_mem_iff ch x).mpr ⟨d, hx⟩)
    rw [ih d hs, sumWeights_congr_leaves w w' hs]

lemma expandLeaf_sum_wpl [DecidableEq α] (w : α → ℝ) (a : α) (f : Fin D → α)
    (hf_inj : Function.Injective f) {t : DaryTree D α} (hnd : t.leaves.Nodup) (ha : a ∈ t.leaves) :
    let sub : DaryTree D α := .node fun d ↦ .leaf (f d)
    let A : Finset α := Finset.univ.image f
    let w' : α → ℝ := fun x ↦ if x = a then ∑ z ∈ A, w z else w x
    (t.expandLeaf a sub).sumWeights w = t.sumWeights w' ∧
      (t.expandLeaf a sub).weightedPathLength w = t.weightedPathLength w' + ∑ z ∈ A, w z := by
  intro sub A w'
  have hsum_A : sub.sumWeights w = ∑ z ∈ A, w z := by
    simp only [sub, sumWeights_node, sumWeights_leaf, A, Finset.sum_image fun _ _ _ _ h ↦ hf_inj h]
  have hwpl_A : sub.weightedPathLength w = ∑ z ∈ A, w z := by
    simp only [sub, weightedPathLength_node, weightedPathLength_leaf, sumWeights_leaf, zero_add, A,
      Finset.sum_image fun _ _ _ _ h ↦ hf_inj h]
  induction t with
  | leaf x =>
    simp only [leaves_leaf, List.mem_singleton] at ha; subst ha; simp [w', hsum_A, hwpl_A]
  | node ch ih =>
    obtain ⟨d₀, had₀⟩ := (leaves_node_mem_iff ch a).mp ha
    obtain ⟨hs₀, hw₀⟩ := ih d₀ ((leaves_node_nodup_branch hnd).1 d₀) had₀
    have hother : ∀ d ≠ d₀, ((ch d).expandLeaf a sub).sumWeights w = (ch d).sumWeights w' ∧
        ((ch d).expandLeaf a sub).weightedPathLength w = (ch d).weightedPathLength w' := by
      intro d hne
      have hna : a ∉ (ch d).leaves := (leaves_node_nodup_branch hnd).2 d₀ d hne.symm a had₀
      have hc : ∀ x ∈ (ch d).leaves, w x = w' x :=
        fun x hx ↦ by simp [w', show x ≠ a from fun h ↦ hna (h ▸ hx)]
      rw [expandLeaf_of_not_mem sub hna, sumWeights_congr_leaves w w' hc, wpl_congr_leaves w w' hc]
      exact ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [expandLeaf_node, sumWeights_node]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ d₀), hs₀]
      congr 1; exact Finset.sum_congr rfl fun d hd ↦ (hother d (Finset.mem_erase.mp hd).1).1
    · simp only [expandLeaf_node, weightedPathLength_node]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ d₀), hw₀, hs₀,
        Finset.sum_congr rfl fun d (hd : d ∈ Finset.univ.erase d₀) ↦ by
          obtain ⟨h1, h2⟩ := hother d (Finset.mem_erase.mp hd).1; rw [h1, h2]]
      ring

lemma uniqueLeavesOn_expandLeaf [DecidableEq α] {t' : DaryTree D α} {S' : Finset α}
    (ht' : t'.UniqueLeavesOn S') {a : α} (ha : a ∈ S') {f : Fin D → α}
    (hf_inj : Function.Injective f) (hf_disj : ∀ d : Fin D, f d = a ∨ f d ∉ S') :
    (t'.expandLeaf a (.node fun d ↦ .leaf (f d))).UniqueLeavesOn
      ((S'.erase a) ∪ Finset.univ.image f) := by
  set sub : DaryTree D α := .node fun d ↦ .leaf (f d)
  set A : Finset α := Finset.univ.image f
  have hmem (u : DaryTree D α) (x : α) :
      x ∈ (u.expandLeaf a sub).leaves ↔ (x ∈ u.leaves ∧ x ≠ a) ∨ (a ∈ u.leaves ∧ x ∈ A) := by
    induction u with
    | leaf y =>
      by_cases hy : y = a
      · subst hy
        simp only [expandLeaf_leaf, ↓reduceIte, leaves_leaf, List.mem_singleton, true_and, sub, A,
          leaves_node_mem_iff, Finset.mem_image, Finset.mem_univ]
        exact ⟨fun ⟨d, hd⟩ ↦ .inr ⟨d, hd.symm⟩, fun h ↦ h.elim (fun h1 ↦ absurd h1.1 h1.2)
          fun ⟨d, hd⟩ ↦ ⟨d, hd.symm⟩⟩
      · simp only [expandLeaf_leaf, hy, ↓reduceIte, leaves_leaf, List.mem_singleton]
        exact ⟨fun h ↦ .inl ⟨h, h ▸ hy⟩, fun h ↦ h.elim And.left fun ⟨h1, _⟩ ↦ absurd h1.symm hy⟩
    | node ch ih =>
      simp only [expandLeaf_node, leaves_node_mem_iff, ih]
      exact ⟨fun ⟨d, hd⟩ ↦ hd.imp (fun ⟨h1, h2⟩ ↦ ⟨⟨d, h1⟩, h2⟩) fun ⟨h1, h2⟩ ↦ ⟨⟨d, h1⟩, h2⟩,
        fun h ↦ h.elim (fun ⟨⟨d, h1⟩, h2⟩ ↦ ⟨d, .inl ⟨h1, h2⟩⟩)
          fun ⟨⟨d, h1⟩, h2⟩ ↦ ⟨d, .inr ⟨h1, h2⟩⟩⟩
  have hnd (u : DaryTree D α) (hnd_u : u.leaves.Nodup)
      (hdisj_u : ∀ d : Fin D, f d = a ∨ f d ∉ u.leaves) : (u.expandLeaf a sub).leaves.Nodup := by
    induction u with
    | leaf y =>
      by_cases hy : y = a
      · subst hy
        rw [expandLeaf_leaf, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        simp only [sub, leaves_node, leaves_leaf]
        rw [List.nodup_flatMap]; refine ⟨fun _ _ ↦ by simp, ?_⟩
        rw [List.pairwise_iff_getElem]; intro i j hi hj hij
        simp only [List.length_finRange] at hi hj
        simp only [List.getElem_finRange, Fin.cast_mk, List.disjoint_singleton]
        exact fun heq ↦ absurd (hf_inj (List.mem_singleton.mp heq).symm)
          (by simp [Fin.ext_iff]; omega)
      · simp [expandLeaf_leaf, hy]
    | node ch ih =>
      rw [expandLeaf_node, leaves_node, List.nodup_flatMap]
      refine ⟨fun d _ ↦ ih d ((leaves_node_nodup_branch hnd_u).1 d) fun k ↦
        (hdisj_u k).imp id fun h hm ↦ h ((leaves_node_mem_iff ch (f k)).mpr ⟨d, hm⟩), ?_⟩
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij
      simp only [List.length_finRange] at hi hj
      simp only [List.getElem_finRange, Fin.cast_mk, List.disjoint_left]
      intro x hx1 hx2; rw [hmem] at hx1 hx2
      have hne : (⟨i, hi⟩ : Fin D) ≠ ⟨j, hj⟩ := by simp [Fin.ext_iff]; omega
      rcases hx1 with ⟨h1s, hxa⟩ | ⟨ha1, hxA⟩ <;> rcases hx2 with ⟨h2s, hxa2⟩ | ⟨ha2, hxA'⟩
      · exact (leaves_node_nodup_branch hnd_u).2 _ _ hne x h1s h2s
      · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxA'
        exact (hdisj_u d).elim hxa fun h ↦ h ((leaves_node_mem_iff ch _).mpr ⟨⟨i, hi⟩, h1s⟩)
      · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxA
        exact (hdisj_u d).elim hxa2 fun h ↦ h ((leaves_node_mem_iff ch _).mpr ⟨⟨j, hj⟩, h2s⟩)
      · exact (leaves_node_nodup_branch hnd_u).2 _ _ hne a ha1 ha2
  refine ⟨hnd t' ht'.1 fun d ↦ (hf_disj d).imp id fun h hm ↦ h ((ht'.2 _).mp hm), fun x ↦ ?_⟩
  rw [hmem, ht'.2 x, ht'.2 a, Finset.mem_union, Finset.mem_erase]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩) (fun ⟨_, h2⟩ ↦ .inr h2),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩) (fun h2 ↦ .inr ⟨ha, h2⟩)⟩

lemma collapseSiblingGroup_spec [DecidableEq α] (w : α → ℝ) {t : DaryTree D α}
    {S A : Finset α} (ht : t.UniqueLeavesOn S) {a₀ : α} (ha₀ : a₀ ∈ A)
    (hsib : t.AreSiblingGroup A) :
    let S' : Finset α := insert a₀ (S \ A)
    let w' : α → ℝ := fun x ↦ if x = a₀ then ∑ z ∈ A, w z else w x
    (t.collapseSiblingGroup A a₀).UniqueLeavesOn S' ∧
      t.weightedPathLength w =
        (t.collapseSiblingGroup A a₀).weightedPathLength w' + ∑ z ∈ A, w z := by
  classical
  have hrec : ∀ (u : DaryTree D α), u.leaves.Nodup → u.AreSiblingGroup A →
      ∃ f : Fin D → α, Function.Injective f ∧ Finset.univ.image f = A ∧
        (u.collapseSiblingGroup A a₀).leaves.Nodup ∧
        (∀ x, x ∈ (u.collapseSiblingGroup A a₀).leaves ↔
          (x ∈ u.leaves ∧ x ∉ A) ∨ x = a₀) ∧
        (u.collapseSiblingGroup A a₀).expandLeaf a₀ (.node fun d ↦ .leaf (f d)) = u := by
    intro u; induction u with | leaf _ => intro _ h; exact h.elim | node ch ih =>
      intro hnd hs
      by_cases htop : (∀ d : Fin D, ∃ a, ch d = DaryTree.leaf a) ∧
          (∀ a, a ∈ A ↔ ∃ d, ch d = DaryTree.leaf a)
      · rw [collapseSiblingGroup_node_top htop.1 htop.2]
        choose f hf using htop.1
        have hf_inj : Function.Injective f := fun d₁ d₂ heq ↦ by
          by_contra hne; exact (leaves_node_nodup_branch hnd).2 d₁ d₂ hne (f d₁)
            (by simp [hf d₁]) (by simp [hf d₂, heq])
        have hf_im : Finset.univ.image f = A := by
          ext a; rw [htop.2 a, Finset.mem_image]
          exact ⟨fun ⟨d, _, h⟩ ↦ ⟨d, h ▸ hf d⟩, fun ⟨d, hd⟩ ↦
            ⟨d, Finset.mem_univ d, leaf.inj ((hf d).symm.trans hd)⟩⟩
        refine ⟨f, hf_inj, hf_im, by simp, fun x ↦ ?_, by
          simp only [expandLeaf_leaf, ↓reduceIte]; congr 1; funext d; exact (hf d).symm⟩
        simp only [leaves_leaf, List.mem_singleton, leaves_node_mem_iff, htop.2 x]
        refine ⟨fun rfl ↦ .inr rfl, fun h ↦ h.elim (fun ⟨⟨d, hd⟩, hna⟩ ↦ ?_) id⟩
        rw [hf d] at hd; simp only [leaves_leaf, List.mem_singleton] at hd
        exact absurd ⟨d, hd ▸ hf d⟩ hna
      · rw [collapseSiblingGroup_node_ne_top htop]
        obtain ⟨d₀, hd₀⟩ := hs.elim (fun h ↦ absurd h htop) id
        have hnot_sib : ∀ d ≠ d₀, ∀ a ∈ A, a ∉ (ch d).leaves := fun d hne a ha hm ↦
          (leaves_node_nodup_branch hnd).2 d₀ d hne.symm a (areSiblingGroup_mem_leaves hd₀ a ha) hm
        have hfix : ∀ u : DaryTree D α, (∀ a ∈ A, a ∉ u.leaves) →
            u.collapseSiblingGroup A a₀ = u := by
          intro u hu; induction u with | leaf _ => rfl | node ch' ih' =>
            have hne_top : ¬ ((∀ d : Fin D, ∃ a, ch' d = DaryTree.leaf a) ∧
                (∀ a, a ∈ A ↔ ∃ d, ch' d = DaryTree.leaf a)) := fun ⟨_, hA⟩ ↦ by
              obtain ⟨d, hd⟩ := (hA a₀).mp ha₀
              exact hu a₀ ha₀ ((leaves_node_mem_iff ch' a₀).mpr ⟨d, by simp [hd]⟩)
            rw [collapseSiblingGroup_node_ne_top hne_top]; congr 1; funext d
            exact ih' d fun a ha hm ↦ hu a ha ((leaves_node_mem_iff ch' a).mpr ⟨d, hm⟩)
        obtain ⟨f, hf_inj, hf_im, hnd₀, hmem₀, hexp₀⟩ :=
          ih d₀ ((leaves_node_nodup_branch hnd).1 d₀) hd₀
        have hbranch_fix : ∀ d ≠ d₀, (ch d).collapseSiblingGroup A a₀ = ch d :=
          fun d hne ↦ hfix (ch d) (hnot_sib d hne)
        have hnd_new : (node fun d ↦ (ch d).collapseSiblingGroup A a₀).leaves.Nodup := by
          rw [leaves_node, List.nodup_flatMap]
          refine ⟨fun d _ ↦ if hd : d = d₀ then hd ▸ hnd₀
            else (hbranch_fix d hd).symm ▸ (leaves_node_nodup_branch hnd).1 d,
            List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_⟩
          simp only [List.length_finRange] at hi hj
          simp only [List.getElem_finRange, Fin.cast_mk, List.disjoint_left]
          have hne : (⟨i, hi⟩ : Fin D) ≠ ⟨j, hj⟩ := by simp [Fin.ext_iff]; omega
          have hsplit : ∀ (d : Fin D) {x : α}, x ∈ ((ch d).collapseSiblingGroup A a₀).leaves →
              (d = d₀ ∧ x = a₀) ∨ (x ∈ (ch d).leaves ∧ x ≠ a₀) := fun d {x} hx ↦ by
            by_cases hd : d = d₀
            · rw [hd] at hx; rcases (hmem₀ x).mp hx with ⟨hx', hna⟩ | hxa
              · exact .inr ⟨hd ▸ hx', fun h ↦ hna (h ▸ ha₀)⟩
              · exact .inl ⟨hd, hxa⟩
            · rw [hbranch_fix d hd] at hx; exact .inr ⟨hx, fun h ↦ hnot_sib d hd a₀ ha₀ (h ▸ hx)⟩
          intro x hx1 hx2
          rcases hsplit ⟨i, hi⟩ hx1 with ⟨hi0, hxa1⟩ | ⟨h1, hna1⟩ <;>
            rcases hsplit ⟨j, hj⟩ hx2 with ⟨hj0, hxa2⟩ | ⟨h2, hna2⟩
          · exact hne (hi0.trans hj0.symm)
          · exact hna2 hxa1
          · exact hna1 hxa2
          · exact (leaves_node_nodup_branch hnd).2 _ _ hne x h1 h2
        refine ⟨f, hf_inj, hf_im, hnd_new, fun x ↦ ?_, ?_⟩
        · simp only [leaves_node_mem_iff]
          refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun h ↦ ?_⟩
          · by_cases hdd : d = d₀
            · rw [hdd] at hd; rcases (hmem₀ x).mp hd with ⟨hx, hna⟩ | hxa
              · exact .inl ⟨⟨d₀, hx⟩, hna⟩
              · exact .inr hxa
            · rw [hbranch_fix d hdd] at hd
              exact .inl ⟨⟨d, hd⟩, fun hxA ↦ hnot_sib d hdd x hxA hd⟩
          · rcases h with ⟨⟨d, hd⟩, hna⟩ | hxa
            · by_cases hdd : d = d₀
              · rw [hdd] at hd; exact ⟨d₀, (hmem₀ x).mpr (.inl ⟨hd, hna⟩)⟩
              · exact ⟨d, by rw [hbranch_fix d hdd]; exact hd⟩
            · rw [hxa]; exact ⟨d₀, (hmem₀ a₀).mpr (.inr rfl)⟩
        · rw [expandLeaf_node]; congr 1; funext d; by_cases hdd : d = d₀
          · rw [hdd]; exact hexp₀
          · rw [hbranch_fix d hdd, expandLeaf_of_not_mem _ (hnot_sib d hdd a₀ ha₀)]
  obtain ⟨f, hf_inj, hf_im, hnd', hmem', hexp⟩ := hrec t ht.1 hsib
  refine ⟨⟨hnd', fun x ↦ by rw [hmem' x, ht.2 x, Finset.mem_insert, Finset.mem_sdiff]; tauto⟩, ?_⟩
  have hwpl := (expandLeaf_sum_wpl w a₀ f hf_inj hnd' ((hmem' a₀).mpr (.inr rfl))).2
  rw [hf_im, hexp] at hwpl; exact hwpl

end DaryTree

private lemma exists_min_subset {α : Type*} (w : α → ℝ) {S : Finset α} {k : ℕ}
    (hk : k ≤ S.card) :
    ∃ A : Finset α, A ⊆ S ∧ A.card = k ∧ ∀ a ∈ A, ∀ x ∈ S, x ∉ A → w a ≤ w x := by
  classical
  induction k with
  | zero => exact ⟨∅, Finset.empty_subset S, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | succ k ih =>
    obtain ⟨A₀, hA₀S, hA₀card, hA₀min⟩ := ih (by omega)
    obtain ⟨m, hm, hm_min⟩ := Finset.exists_min_image (S \ A₀) w
      (Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hA₀S]; omega))
    obtain ⟨hmS, hmA₀⟩ := Finset.mem_sdiff.mp hm
    refine ⟨insert m A₀, Finset.insert_subset_iff.mpr ⟨hmS, hA₀S⟩,
      by rw [Finset.card_insert_of_notMem hmA₀, hA₀card], fun a ha x hxS hxA ↦ ?_⟩
    have hxA₀ : x ∉ A₀ := fun h ↦ hxA (Finset.mem_insert_of_mem h)
    exact (Finset.mem_insert.mp ha).elim (fun h ↦ h ▸ hm_min x (Finset.mem_sdiff.mpr ⟨hxS, hxA₀⟩))
      (fun ha₀ ↦ hA₀min a ha₀ x hxS hxA₀)

/-- Number of zero-weight dummy symbols needed so `n + padCount D n ≡ 1 [MOD (D - 1)]`. -/
@[expose] def daryPadCount (D n : ℕ) : ℕ := (D - 1 - (n - 1) % (D - 1)) % (D - 1)

/-- Definitional unfolding of `daryPadCount`. -/
lemma daryPadCount_def (D n : ℕ) :
    daryPadCount D n = (D - 1 - (n - 1) % (D - 1)) % (D - 1) := rfl

/-- Specification of `daryPadCount`: strictly less than `D - 1` and restores `n + r ≡ 1`
modulo `D - 1`. -/
lemma daryPadCount_spec {D n : ℕ} (hD : 2 ≤ D) (hn : 1 ≤ n) :
    daryPadCount D n < D - 1 ∧ ((n + daryPadCount D n) - 1) % (D - 1) = 0 := by
  rw [daryPadCount_def]; set d := D - 1; set r := (n - 1) % d
  have hd : 0 < d := by omega
  have hr : r < d := Nat.mod_lt _ hd
  refine ⟨Nat.mod_lt _ hd, ?_⟩
  by_cases hr0 : r = 0
  · simp [hr0, Nat.mod_self]; omega
  · have hdiv : n - 1 = d * ((n - 1) / d) + r := (Nat.div_add_mod (n - 1) d).symm
    have hsum : n + (d - r) - 1 = d * ((n - 1) / d + 1) := by rw [mul_add, mul_one]; omega
    rw [Nat.mod_eq_of_lt (by omega : d - r < d), hsum, Nat.mul_mod_right]

private def daryHuffmanTreeRec {α : Type*} [DecidableEq α] (D : ℕ) (hD : 2 ≤ D) (w : α → ℝ)
    (S : Finset α) (hS : S.Nonempty) : DaryTree D α :=
  if hcard : D ≤ S.card then
    let hA := exists_min_subset w hcard
    let A := hA.choose
    let e : Fin D ≃ A := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe]; exact hA.choose_spec.2.1.symm)
    let f : Fin D → α := fun d ↦ (e d).1
    let a₀ : α := f ⟨0, by omega⟩
    (daryHuffmanTreeRec D hD (fun x ↦ if x = a₀ then ∑ z ∈ A, w z else w x)
      (insert a₀ (S \ A)) ⟨a₀, Finset.mem_insert_self _ _⟩).expandLeaf a₀
      (.node fun d ↦ .leaf (f d))
  else .leaf hS.choose
termination_by S.card
decreasing_by
  simp_wf; rw [Finset.card_sdiff_of_subset hA.choose_spec.1, hA.choose_spec.2.1]; omega

private lemma daryHuffmanTreeRec_spec {α : Type*} [DecidableEq α] (D : ℕ) (hD : 2 ≤ D) :
    ∀ (n : ℕ) (S : Finset α) (hS : S.Nonempty) (w : α → ℝ),
      S.card = n → (S.card - 1) % (D - 1) = 0 →
      (daryHuffmanTreeRec D hD w S hS).UniqueLeavesOn S ∧
        ∀ t : DaryTree D α, t.UniqueLeavesOn S →
          (daryHuffmanTreeRec D hD w S hS).weightedPathLength w ≤ t.weightedPathLength w := by
  intro n; induction n using Nat.strongRecOn with | _ n ih =>
    intro S hS w hScard hmod
    rw [daryHuffmanTreeRec.eq_1]
    split_ifs with hcard
    · set hA := exists_min_subset w hcard
      set A := hA.choose
      have hAS : A ⊆ S := hA.choose_spec.1
      have hAcard : A.card = D := hA.choose_spec.2.1
      have hAmin : ∀ a ∈ A, ∀ x ∈ S, x ∉ A → w a ≤ w x := hA.choose_spec.2.2
      set e : Fin D ≃ A := Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_coe]; exact hAcard.symm)
      set f : Fin D → α := fun d ↦ (e d).1
      set a₀ : α := f ⟨0, by omega⟩
      set S' : Finset α := insert a₀ (S \ A)
      set w' : α → ℝ := fun x ↦ if x = a₀ then ∑ z ∈ A, w z else w x
      have ha₀A : a₀ ∈ A := (e ⟨0, by omega⟩).2
      have hf_inj : Function.Injective f := fun d₁ d₂ h ↦ e.injective (Subtype.ext h)
      have hf_im : Finset.univ.image f = A := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
        exact ⟨fun ⟨d, hd⟩ ↦ hd ▸ (e d).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
      have hS'card : S'.card = S.card - (D - 1) := by
        rw [Finset.card_insert_of_notMem fun h ↦ (Finset.mem_sdiff.mp h).2 ha₀A,
          Finset.card_sdiff_of_subset hAS, hAcard]; omega
      have hS'mod : (S'.card - 1) % (D - 1) = 0 := by
        rwa [show S.card - 1 = (S'.card - 1) + (D - 1) by omega, Nat.add_mod_right] at hmod
      obtain ⟨ht'u, ht'opt⟩ := ih S'.card (by omega) S' ⟨a₀, Finset.mem_insert_self _ _⟩ w'
        rfl hS'mod
      have hdisj : ∀ d : Fin D, f d = a₀ ∨ f d ∉ S' := fun d ↦ by
        by_cases h : f d = a₀
        · exact .inl h
        · exact .inr fun hm ↦ (Finset.mem_insert.mp hm).elim h fun h2 ↦
            (Finset.mem_sdiff.mp h2).2 (e d).2
      have hleaf := DaryTree.uniqueLeavesOn_expandLeaf ht'u (Finset.mem_insert_self _ _)
        hf_inj hdisj
      rw [hf_im, Finset.erase_insert fun h ↦ (Finset.mem_sdiff.mp h).2 ha₀A,
        Finset.sdiff_union_of_subset hAS] at hleaf
      refine ⟨hleaf, fun t ht ↦ ?_⟩
      obtain ⟨t₁, ht₁u, ht₁sib, ht₁wpl⟩ := DaryTree.daryTree_exchange_le hD w ht hAS hAcard hAmin
      obtain ⟨ht₁'u, ht₁'wpl⟩ := DaryTree.collapseSiblingGroup_spec w ht₁u ha₀A ht₁sib.1
      have hexp := (DaryTree.expandLeaf_sum_wpl w a₀ f hf_inj ht'u.1
        ((ht'u.2 a₀).mpr (Finset.mem_insert_self _ _))).2
      rw [hf_im] at hexp; linarith [ht'opt _ ht₁'u]
    · have hS1 : S.card = 1 := by
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr hS
        rw [Nat.mod_eq_of_lt (by omega : S.card - 1 < D - 1)] at hmod; omega
      have hSeq : S = {hS.choose} := by
        rcases Finset.card_eq_one.mp hS1 with ⟨a, ha⟩
        have hca : hS.choose = a := Finset.mem_singleton.mp (ha ▸ hS.choose_spec)
        rw [hca, ha]
      refine ⟨⟨by simp, fun a ↦ by
        simp only [DaryTree.leaves_leaf, List.mem_singleton]; conv_rhs => rw [hSeq]
        exact Finset.mem_singleton.symm⟩, fun t ht ↦ ?_⟩
      cases t with | leaf _ => simp | node ch =>
        have hcard_t : (DaryTree.node ch).leaves.length = S.card := by
          rw [← List.toFinset_card_of_nodup ht.1,
            show (DaryTree.node ch).leaves.toFinset = S from by
              ext x; rw [List.mem_toFinset, ht.2 x]]
        have hlen : (DaryTree.node ch).leaves.length = ∑ d : Fin D, (ch d).leaves.length := by
          rw [DaryTree.leaves_node, List.length_flatMap, Fin.sum_univ_def]
        have hge : D ≤ (DaryTree.node ch).leaves.length := by
          rw [hlen]; simpa using Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) ↦
            (DaryTree.leaves_length_pos_and_mod hD (ch d)).1
        omega

/-- Zero-padded symbol weight on `X ⊕ Fin k`. -/
@[expose] def daryPadWeight {X : Type*} (p : PMF X) {k : ℕ} : X ⊕ Fin k → ℝ
  | .inl x => (p x).toReal
  | .inr _ => 0

/-- Evaluation of `daryPadWeight` on real symbols. -/
@[simp] lemma daryPadWeight_inl {X : Type*} (p : PMF X) {k : ℕ} (x : X) :
    daryPadWeight p (Sum.inl x : X ⊕ Fin k) = (p x).toReal := rfl

/-- Evaluation of `daryPadWeight` on dummy padding symbols. -/
@[simp] lemma daryPadWeight_inr {X : Type*} (p : PMF X) {k : ℕ} (i : Fin k) :
    daryPadWeight p (Sum.inr i : X ⊕ Fin k) = 0 := rfl

/-- Optimal `D`-ary Huffman tree on `X` padded with `daryPadCount D (Fintype.card X)` dummies. -/
def daryHuffmanTree {X : Type*} [Fintype X] [DecidableEq X] (D : ℕ) (hD : 2 ≤ D) (p : PMF X) :
    DaryTree D (X ⊕ Fin (daryPadCount D (Fintype.card X))) :=
  have : Nonempty X := p.support_nonempty.nonempty
  daryHuffmanTreeRec D hD (daryPadWeight p) Finset.univ Finset.univ_nonempty

/-- Optimal `D`-ary Huffman prefix code for `p : PMF X` (`2 ≤ D`). -/
@[expose] def daryHuffmanCode {X : Type*} [Fintype X] [DecidableEq X] (D : ℕ) (hD : 2 ≤ D)
    (p : PMF X) (x : X) : List (Fin D) :=
  (daryHuffmanTree D hD p).codeword (.inl x)

/-- Definitional unfolding of `daryHuffmanCode` in terms of `daryHuffmanTree`. -/
lemma daryHuffmanCode_def {X : Type*} [Fintype X] [DecidableEq X] (D : ℕ) (hD : 2 ≤ D)
    (p : PMF X) (x : X) :
    daryHuffmanCode D hD p x = (daryHuffmanTree D hD p).codeword (.inl x) := rfl

/-- Uniqueness of leaves and weighted-path-length optimality of `daryHuffmanTree D hD p` across
all full `D`-ary trees over the padded alphabet `X ⊕ Fin (daryPadCount D (Fintype.card X))`. -/
lemma daryHuffmanTree_spec {X : Type*} [Fintype X] [DecidableEq X] (D : ℕ) (hD : 2 ≤ D)
    (p : PMF X) :
    (daryHuffmanTree D hD p).UniqueLeavesOn Finset.univ ∧
      ∀ t : DaryTree D (X ⊕ Fin (daryPadCount D (Fintype.card X))), t.UniqueLeavesOn Finset.univ →
        (daryHuffmanTree D hD p).weightedPathLength (daryPadWeight p) ≤
          t.weightedPathLength (daryPadWeight p) := by
  have : Nonempty X := p.support_nonempty.nonempty
  have hcard : (Finset.univ : Finset (X ⊕ Fin (daryPadCount D (Fintype.card X)))).card =
      Fintype.card X + daryPadCount D (Fintype.card X) := by simp
  exact daryHuffmanTreeRec_spec D hD _ Finset.univ Finset.univ_nonempty (daryPadWeight p) rfl
    (hcard ▸ (daryPadCount_spec hD Fintype.card_pos).2)

/-- The `D`-ary Huffman code is injective and prefix-free. -/
theorem isPrefixFreeCode_daryHuffmanCode {X : Type*} [Fintype X] [DecidableEq X] (D : ℕ)
    (hD : 2 ≤ D) (p : PMF X) : _root_.InformationTheory.IsPrefixFreeCode (daryHuffmanCode D hD p) :=
  _root_.InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun x y hp ↦
    Sum.inl.inj (DaryTree.prefix_eq_of_nodup (daryHuffmanTree_spec D hD p).1.1
      (((daryHuffmanTree_spec D hD p).1.2 (.inl x)).mpr (Finset.mem_univ _))
      (((daryHuffmanTree_spec D hD p).1.2 (.inl y)).mpr (Finset.mem_univ _)) hp)

/-- Weighted path length of `daryHuffmanTree D hD p` equals the expected length of
`daryHuffmanCode D hD p`. -/
lemma daryHuffmanTree_wpl_eq {X : Type*} [Fintype X] [DecidableEq X] (D : ℕ) (hD : 2 ≤ D)
    (p : PMF X) :
    (daryHuffmanTree D hD p).weightedPathLength (daryPadWeight p) =
      _root_.InformationTheory.expectedCodeLength p (fun x ↦ (daryHuffmanCode D hD p x).length)
        := by
  have hu := (daryHuffmanTree_spec D hD p).1
  rw [DaryTree.weightedPathLength_eq_sum_mul_depth _ hu.1,
    show (daryHuffmanTree D hD p).leaves.toFinset = Finset.univ from by ext a; simp [hu.2 a],
    Fintype.sum_sum_type, _root_.InformationTheory.expectedCodeLength_def]
  simp [daryPadWeight, daryHuffmanCode_def, DaryTree.depth]

private def ofPrefixCodeAux {X : Type*} [DecidableEq X] {D : ℕ} (c : X → List (Fin D))
    (S : Finset X) (path : List (Fin D)) : ℕ → DaryTree D (X ⊕ List (Fin D))
  | 0 => if h : ∃ x ∈ S, c x = path then .leaf (.inl h.choose) else .leaf (.inr path)
  | fuel + 1 =>
    if h : ∃ x ∈ S, c x = path then .leaf (.inl h.choose)
    else if S.Nonempty then
      .node fun d ↦
        ofPrefixCodeAux c (S.filter fun x ↦ (path ++ [d]) <+: c x) (path ++ [d]) fuel
    else .leaf (.inr path)

private lemma ofPrefixCodeAux_spec {X : Type*} [DecidableEq X] {D : ℕ} (c : X → List (Fin D)) :
    ∀ (fuel : ℕ) (S : Finset X) (path : List (Fin D)),
      (∀ x ∈ S, ∀ y ∈ S, c x <+: c y → x = y) →
      (∀ x ∈ S, path <+: c x) → (∀ x ∈ S, (c x).length ≤ path.length + fuel) →
      let t := ofPrefixCodeAux c S path fuel
      t.leaves.Nodup ∧ (∀ x : X, Sum.inl x ∈ t.leaves ↔ x ∈ S) ∧
        (∀ q : List (Fin D), Sum.inr q ∈ t.leaves → path <+: q) ∧
        (∀ x ∈ S, t.depth (.inl x) = (c x).length - path.length) := by
  have hhit : ∀ {S : Finset X} {path : List (Fin D)} (hpf : ∀ x ∈ S, ∀ y ∈ S, c x <+: c y → x = y)
      (hpre : ∀ x ∈ S, path <+: c x) (h : ∃ x ∈ S, c x = path),
      let u : DaryTree D (X ⊕ List (Fin D)) := .leaf (.inl h.choose)
      u.leaves.Nodup ∧ (∀ x : X, Sum.inl x ∈ u.leaves ↔ x ∈ S) ∧
        (∀ q : List (Fin D), Sum.inr q ∈ u.leaves → path <+: q) ∧
        (∀ x ∈ S, u.depth (.inl x) = (c x).length - path.length) := by
    intro S path hpf hpre h
    obtain ⟨hcS, hcp⟩ := h.choose_spec
    have huniq : ∀ y ∈ S, y = h.choose :=
      fun y hy ↦ (hpf h.choose hcS y hy (hcp.symm ▸ hpre y hy)).symm
    exact ⟨by simp, fun x ↦ ⟨fun hx ↦ (by simpa using hx : x = h.choose) ▸ hcS,
      fun hx ↦ by simp [huniq x hx]⟩, fun _ hq ↦ by simp at hq,
      fun x hx ↦ by simp [show c x = path by rw [huniq x hx, hcp]]⟩
  intro fuel; induction fuel with
  | zero =>
    intro S path hpf hpre hlen; dsimp only [ofPrefixCodeAux]; split_ifs with h
    · exact hhit hpf hpre h
    · have hSe : ∀ x ∈ S, False := fun x hx ↦ h ⟨x, hx, by
        rcases hpre x hx with ⟨r, hr⟩
        have hl := hlen x hx; rw [← hr, List.length_append] at hl
        simpa [List.eq_nil_of_length_eq_zero (by omega : r.length = 0)] using hr.symm⟩
      exact ⟨by simp, fun x ↦ ⟨by simp, fun hx ↦ (hSe x hx).elim⟩, fun q hq ↦ by
        simp only [DaryTree.leaves_leaf, List.mem_singleton, Sum.inr.injEq] at hq
        exact hq ▸ List.prefix_rfl, fun x hx ↦ (hSe x hx).elim⟩
  | succ fuel ih =>
    intro S path hpf hpre hlen; dsimp only [ofPrefixCodeAux]; split_ifs with h hne
    · exact hhit hpf hpre h
    · set ch : Fin D → DaryTree D (X ⊕ List (Fin D)) := fun d ↦
        ofPrefixCodeAux c (S.filter fun x ↦ (path ++ [d]) <+: c x) (path ++ [d]) fuel
      have hch_spec : ∀ d : Fin D, (ch d).leaves.Nodup ∧
          (∀ x : X, Sum.inl x ∈ (ch d).leaves ↔ x ∈ S.filter fun x ↦ (path ++ [d]) <+: c x) ∧
          (∀ q, Sum.inr q ∈ (ch d).leaves → path ++ [d] <+: q) ∧
          (∀ x ∈ S.filter fun x ↦ (path ++ [d]) <+: c x,
            (ch d).depth (.inl x) = (c x).length - (path.length + 1)) := fun d ↦ by
        simpa [List.length_append] using ih (S.filter fun x ↦ (path ++ [d]) <+: c x) (path ++ [d])
          (fun x hx y hy ↦ hpf x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
          (fun x hx ↦ (Finset.mem_filter.mp hx).2)
          (fun x hx ↦ by have := hlen x (Finset.mem_filter.mp hx).1; simp; omega)
      have hpre_inj : ∀ {d₁ d₂ : Fin D} {q : List (Fin D)},
          path ++ [d₁] <+: q → path ++ [d₂] <+: q → d₁ = d₂ := by
        rintro d₁ d₂ q ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
        have heq : [d₁] ++ r₁ = [d₂] ++ r₂ :=
          List.append_cancel_left (by rw [← List.append_assoc, hr₁, ← List.append_assoc, hr₂])
        exact (List.cons.inj heq).1
      have hnd : (DaryTree.node ch).leaves.Nodup := by
        rw [DaryTree.leaves_node, List.nodup_flatMap]
        refine ⟨fun d _ ↦ (hch_spec d).1, List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_⟩
        simp only [List.length_finRange] at hi hj
        simp only [List.getElem_finRange, Fin.cast_mk, List.disjoint_left]
        have hne_d : (⟨i, hi⟩ : Fin D) ≠ ⟨j, hj⟩ := by simp [Fin.ext_iff]; omega
        rintro (x | q) hx1 hx2
        · exact hne_d (hpre_inj (Finset.mem_filter.mp ((hch_spec _).2.1 x |>.mp hx1)).2
            (Finset.mem_filter.mp ((hch_spec _).2.1 x |>.mp hx2)).2)
        · exact hne_d (hpre_inj ((hch_spec _).2.2.1 q hx1) ((hch_spec _).2.2.1 q hx2))
      have hx_branch : ∀ x ∈ S, ∃ d : Fin D, path ++ [d] <+: c x := fun x hx ↦ by
        rcases hpre x hx with ⟨r, hr⟩
        cases r with
        | nil => exact absurd ⟨x, hx, by simpa using hr.symm⟩ h
        | cons d rs => exact ⟨d, ⟨rs, by simpa [List.append_assoc] using hr⟩⟩
      refine ⟨hnd, fun x ↦ ?_, fun q hq ↦ ?_, fun x hx ↦ ?_⟩
      · simp only [DaryTree.leaves_node_mem_iff, fun d ↦ (hch_spec d).2.1 x, Finset.mem_filter]
        exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ let ⟨d, hd⟩ := hx_branch x hx; ⟨d, hx, hd⟩⟩
      · obtain ⟨d, hd⟩ := (DaryTree.leaves_node_mem_iff ch (.inr q)).mp hq
        exact (List.prefix_append path [d]).trans ((hch_spec d).2.2.1 q hd)
      · obtain ⟨d, hd⟩ := hx_branch x hx
        have hxm : x ∈ S.filter fun y ↦ (path ++ [d]) <+: c y := Finset.mem_filter.mpr ⟨hx, hd⟩
        rw [DaryTree.depth_node_of_mem hnd (((hch_spec d).2.1 x).mpr hxm),
          (hch_spec d).2.2.2 x hxm]
        have hlt : path.length < (c x).length := by
          rcases hd with ⟨r, hr⟩; rw [← hr, List.length_append, List.length_append]; simp; omega
        omega
    · rcases Finset.not_nonempty_iff_eq_empty.mp hne with rfl
      exact ⟨by simp, fun x ↦ by simp, fun q hq ↦ by
        simp only [DaryTree.leaves_leaf, List.mem_singleton, Sum.inr.injEq] at hq
        exact hq ▸ List.prefix_rfl, fun _ h ↦ by simp at h⟩

private lemma reduceDummies_le {X : Type*} [Fintype X] [Nonempty X] {D : ℕ}
    (hD : 2 ≤ D) (p : PMF X) :
    let wExt : X ⊕ List (Fin D) → ℝ := fun | .inl x => (p x).toReal | .inr _ => 0
    ∀ (q : ℕ) (S : Finset (X ⊕ List (Fin D))) (t : DaryTree D (X ⊕ List (Fin D))),
      t.UniqueLeavesOn S → (∀ x : X, Sum.inl x ∈ S) →
      (S.filter (fun x ↦ x.isRight = true)).card = daryPadCount D (Fintype.card X) + q * (D - 1) →
      ∃ (S₁ : Finset (X ⊕ List (Fin D))) (t₁ : DaryTree D (X ⊕ List (Fin D))),
        t₁.UniqueLeavesOn S₁ ∧ (∀ x : X, Sum.inl x ∈ S₁) ∧
        (S₁.filter (fun x ↦ x.isRight = true)).card = daryPadCount D (Fintype.card X) ∧
        t₁.weightedPathLength wExt ≤ t.weightedPathLength wExt := by
  classical
  intro wExt q
  have hw_nonneg : ∀ a, 0 ≤ wExt a := fun a ↦ by cases a <;> simp [wExt]
  induction q with
  | zero => intro S t ht hX hcard; exact ⟨S, t, ht, hX, by simpa using hcard, le_rfl⟩
  | succ q ih =>
    intro S t ht hX hcard
    set R := S.filter (fun x ↦ x.isRight = true)
    have hR0 : ∀ z ∈ R, wExt z = 0 := fun z hz ↦ by
      cases z with
      | inl _ => simp [R] at hz
      | inr _ => rfl
    by_cases hRD : D ≤ R.card
    · obtain ⟨A, hAR, hAcard⟩ := Finset.exists_subset_card_eq hRD
      have hAS : A ⊆ S := hAR.trans (Finset.filter_subset _ S)
      have hAmin : ∀ a ∈ A, ∀ x ∈ S, x ∉ A → wExt a ≤ wExt x :=
        fun a ha x _ _ ↦ by rw [hR0 a (hAR ha)]; exact hw_nonneg x
      obtain ⟨a₀, ha₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨t₁, ht₁u, ht₁sib, ht₁wpl⟩ := DaryTree.daryTree_exchange_le hD wExt ht hAS hAcard hAmin
      obtain ⟨ht₁'u, ht₁'wpl⟩ := DaryTree.collapseSiblingGroup_spec wExt ht₁u ha₀A ht₁sib.1
      have hsumA0 : ∑ z ∈ A, wExt z = 0 := Finset.sum_eq_zero fun z hz ↦ hR0 z (hAR hz)
      have hw'_eq : (fun x ↦ if x = a₀ then (0 : ℝ) else wExt x) = wExt := funext fun x ↦ by
        by_cases hx : x = a₀ <;> simp [hx, hR0 a₀ (hAR ha₀A)]
      rw [hsumA0, add_zero, hw'_eq] at ht₁'wpl
      have hX' : ∀ x : X, Sum.inl x ∈ insert a₀ (S \ A) := fun x ↦ Finset.mem_insert_of_mem
        (Finset.mem_sdiff.mpr ⟨hX x, fun h ↦ by simpa using (Finset.mem_filter.mp (hAR h)).2⟩)
      have hR' : ((insert a₀ (S \ A)).filter (fun x ↦ x.isRight = true)) = insert a₀ (R \ A) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff, R]
        have ha₀r : a₀.isRight = true := (Finset.mem_filter.mp (hAR ha₀A)).2
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim .inl fun ⟨hs, ha⟩ ↦ .inr ⟨⟨hs, h2⟩, ha⟩,
          fun h ↦ h.elim (fun hz ↦ ⟨.inl hz, hz ▸ ha₀r⟩) fun ⟨⟨hs, hr⟩, ha⟩ ↦ ⟨.inr ⟨hs, ha⟩, hr⟩⟩
      have hR'card : ((insert a₀ (S \ A)).filter (fun x ↦ x.isRight = true)).card =
          daryPadCount D (Fintype.card X) + q * (D - 1) := by
        rw [show (q + 1) * (D - 1) = q * (D - 1) + (D - 1) by ring] at hcard
        rw [hR', Finset.card_insert_of_notMem fun h ↦ (Finset.mem_sdiff.mp h).2 ha₀A,
          Finset.card_sdiff_of_subset hAR, hAcard, hcard]; omega
      obtain ⟨S₁, t₂, ht₂u, ht₂X, ht₂R, ht₂wpl⟩ := ih _ _ ht₁'u hX' hR'card
      exact ⟨S₁, t₂, ht₂u, ht₂X, ht₂R, ht₂wpl.trans (by linarith)⟩
    · have hq0 : q = 0 := by
        by_contra hq; have : 2 * (D - 1) ≤ (q + 1) * (D - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      subst hq0; simp only [zero_add, one_mul] at hcard
      have hRm : R.card = D - 1 := by omega
      have hpad0 : daryPadCount D (Fintype.card X) = 0 := by omega
      obtain ⟨x₀, _, hx₀_min⟩ := Finset.exists_min_image Finset.univ
        (fun x : X ↦ (p x).toReal) Finset.univ_nonempty
      set A : Finset (X ⊕ List (Fin D)) := insert (.inl x₀) R
      have hx₀R : Sum.inl x₀ ∉ R := fun h ↦ by simp [R] at h
      have hAS : A ⊆ S := Finset.insert_subset_iff.mpr ⟨hX x₀, Finset.filter_subset _ S⟩
      have hAcard : A.card = D := by rw [Finset.card_insert_of_notMem hx₀R, hRm]; omega
      have hAmin : ∀ a ∈ A, ∀ x ∈ S, x ∉ A → wExt a ≤ wExt x := fun a ha x hxS hxA ↦ by
        cases x with
        | inr q => exact absurd (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hxS, rfl⟩ : Sum.inr q ∈ R)) hxA
        | inl y =>
          rcases Finset.mem_insert.mp ha with rfl | haR
          · exact hx₀_min y (Finset.mem_univ y)
          · rw [hR0 a haR]; exact hw_nonneg (.inl y)
      obtain ⟨t₁, ht₁u, ht₁sib, ht₁wpl⟩ := DaryTree.daryTree_exchange_le hD wExt ht hAS hAcard hAmin
      obtain ⟨ht₁'u, ht₁'wpl⟩ :=
        DaryTree.collapseSiblingGroup_spec wExt ht₁u (Finset.mem_insert_self _ _) ht₁sib.1
      have hsumA : ∑ z ∈ A, wExt z = (p x₀).toReal := by
        rw [Finset.sum_insert hx₀R, Finset.sum_eq_zero hR0, add_zero]
      have hw'_eq : (fun x ↦ if x = .inl x₀ then (p x₀).toReal else wExt x) = wExt := funext fun x ↦
        by by_cases hx : x = .inl x₀ <;> simp [hx, wExt]
      rw [hsumA, hw'_eq] at ht₁'wpl
      have hX' : ∀ x : X, Sum.inl x ∈ insert (.inl x₀) (S \ A) := fun x ↦ by
        by_cases hx : x = x₀
        · subst hx; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hX x, fun h ↦
            (Finset.mem_insert.mp h).elim (fun h1 ↦ hx (Sum.inl.inj h1))
              fun h2 ↦ by simp [R] at h2⟩)
      have hR'0 : ((insert (.inl x₀) (S \ A)).filter (fun x ↦ x.isRight = true)) = ∅ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | ⟨hzS, hzA⟩) hr
        · simp at hr
        · exact hzA (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzS, hr⟩))
      exact ⟨_, _, ht₁'u, hX', by rw [hR'0, Finset.card_empty, hpad0],
        by linarith [ENNReal.toReal_nonneg (a := p x₀)]⟩

/-- **D-ary Huffman Optimality**: `daryHuffmanCode D hD p` minimizes expected code length over all
`D`-ary prefix-free codes `c' : X → List (Fin D)`. -/
theorem daryHuffmanCode_optimalPrefixCode {X : Type*} [Fintype X] [DecidableEq X] (D : ℕ)
    (hD : 2 ≤ D) (p : PMF X) (c' : X → List (Fin D))
    (hc' : _root_.InformationTheory.IsPrefixFreeCode c') :
    _root_.InformationTheory.expectedCodeLength p (fun x ↦ (daryHuffmanCode D hD p x).length) ≤
      _root_.InformationTheory.expectedCodeLength p (fun x ↦ (c' x).length) := by
  have : Nonempty X := p.support_nonempty.nonempty
  set M := Finset.univ.sup fun x : X ↦ (c' x).length
  set t₀ := ofPrefixCodeAux c' Finset.univ [] M
  obtain ⟨ht₀nd, ht₀X, _, ht₀d⟩ := ofPrefixCodeAux_spec c' M Finset.univ []
    (fun x _ y _ hp ↦ _root_.InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hc' x y hp)
    (fun _ _ ↦ List.nil_prefix)
    (fun x _ ↦ by simpa using Finset.le_sup (f := fun y : X ↦ (c' y).length) (Finset.mem_univ x))
  set S₀ := t₀.leaves.toFinset
  have ht₀u : t₀.UniqueLeavesOn S₀ := ⟨ht₀nd, fun a ↦ List.mem_toFinset.symm⟩
  have hS₀X : ∀ x : X, Sum.inl x ∈ S₀ :=
    fun x ↦ List.mem_toFinset.mpr ((ht₀X x).mpr (Finset.mem_univ x))
  set wExt : X ⊕ List (Fin D) → ℝ := fun | .inl x => (p x).toReal | .inr _ => 0
  set R₀ := S₀.filter (fun x ↦ x.isRight = true)
  have hsplit : S₀ = Finset.univ.image Sum.inl ∪ R₀ := by
    ext a; cases a with | inl x => simp [hS₀X x] | inr q => simp [R₀]
  have hdisj : Disjoint (Finset.univ.image (Sum.inl : X → X ⊕ List (Fin D))) R₀ :=
    Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; simp [R₀] at h2
  have ht₀wpl : t₀.weightedPathLength wExt =
      _root_.InformationTheory.expectedCodeLength p (fun x ↦ (c' x).length) := by
    have hR₀ : ∑ a ∈ R₀, wExt a * (t₀.depth a : ℝ) = 0 := Finset.sum_eq_zero fun a ha ↦ by
      cases a with | inl _ => simp [R₀] at ha | inr _ => simp [wExt]
    rw [DaryTree.weightedPathLength_eq_sum_mul_depth wExt ht₀nd,
      _root_.InformationTheory.expectedCodeLength_def, show t₀.leaves.toFinset = S₀ from rfl,
      hsplit, Finset.sum_union hdisj, hR₀, add_zero,
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [ht₀d x (Finset.mem_univ x)]; simp [wExt]
  have hS₀card : S₀.card = Fintype.card X + R₀.card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
  have hmod : (S₀.card - 1) % (D - 1) = 0 := by
    have h0 := (DaryTree.leaves_length_pos_and_mod hD t₀).2
    rwa [← List.toFinset_card_of_nodup ht₀nd] at h0
  set pad := daryPadCount D (Fintype.card X)
  have hpad_mod : R₀.card = pad + (R₀.card / (D - 1)) * (D - 1) := by
    obtain ⟨hplt, hpmod⟩ := daryPadCount_spec hD (Fintype.card_pos (α := X))
    have hd : 0 < D - 1 := by omega
    have hposX := Fintype.card_pos (α := X)
    set e := (Fintype.card X - 1) % (D - 1)
    have h1 : (e + R₀.card % (D - 1)) % (D - 1) = 0 := by
      rw [← Nat.add_mod, show Fintype.card X - 1 + R₀.card = S₀.card - 1 by omega, hmod]
    have h2 : (e + pad % (D - 1)) % (D - 1) = 0 := by
      rw [← Nat.add_mod, show Fintype.card X - 1 + pad = Fintype.card X + pad - 1 by omega, hpmod]
    have hcancel : ∀ a < D - 1, (e + a) % (D - 1) = 0 →
        a = if e = 0 then 0 else D - 1 - e := fun a ha hm ↦ by
      have he : e < D - 1 := Nat.mod_lt _ hd
      by_cases hlt : e + a < D - 1
      · rw [Nat.mod_eq_of_lt hlt] at hm; simp [show e = 0 by omega]; omega
      · have hsub : (e + a - (D - 1)) % (D - 1) = 0 := by rwa [← Nat.mod_eq_sub_mod (by omega)]
        rw [Nat.mod_eq_of_lt (by omega)] at hsub; simp [show e ≠ 0 by omega]; omega
    have hrem : R₀.card % (D - 1) = pad := by
      rw [hcancel (R₀.card % (D - 1)) (Nat.mod_lt _ hd) h1,
        ← hcancel (pad % (D - 1)) (Nat.mod_lt _ hd) h2, Nat.mod_eq_of_lt hplt]
    have hdiv := Nat.div_add_mod R₀.card (D - 1)
    rw [hrem] at hdiv; linarith [mul_comm (D - 1) (R₀.card / (D - 1))]
  obtain ⟨S₁, t₁, ht₁u, ht₁X, ht₁R, ht₁wpl⟩ := reduceDummies_le hD p _ S₀ t₀ ht₀u hS₀X hpad_mod
  set R₁ := S₁.filter (fun x ↦ x.isRight = true)
  let eR : R₁ ≃ Fin pad := Fintype.equivOfCardEq (by simp [R₁, pad, ht₁R])
  let g : X ⊕ List (Fin D) → X ⊕ Fin pad := fun
    | .inl x => .inl x
    | .inr q => if h : .inr q ∈ R₁ then .inr (eR ⟨.inr q, h⟩) else .inl (Classical.arbitrary X)
  have hg_inj : Set.InjOn g {a | a ∈ t₁.leaves} := by
    intro a ha b hb hab
    have ha' : a ∈ S₁ := (ht₁u.2 a).mp ha; have hb' : b ∈ S₁ := (ht₁u.2 b).mp hb
    cases a with
    | inl x => cases b with
      | inl y => exact congrArg Sum.inl (Sum.inl.inj hab)
      | inr q => have hq : .inr q ∈ R₁ := Finset.mem_filter.mpr ⟨hb', rfl⟩; simp [g, hq] at hab
    | inr q₁ => cases b with
      | inl y => have hq₁ : .inr q₁ ∈ R₁ := Finset.mem_filter.mpr ⟨ha', rfl⟩; simp [g, hq₁] at hab
      | inr q₂ =>
        have hq₁ : .inr q₁ ∈ R₁ := Finset.mem_filter.mpr ⟨ha', rfl⟩
        have hq₂ : .inr q₂ ∈ R₁ := Finset.mem_filter.mpr ⟨hb', rfl⟩
        simp only [g, hq₁, hq₂, ↓reduceDIte, Sum.inr.injEq] at hab
        exact congrArg Subtype.val (eR.injective hab)
  have ht₂u : (t₁.map g).UniqueLeavesOn Finset.univ := by
    refine ⟨by rw [DaryTree.map_leaves]; exact ht₁u.1.map_on fun x hx y hy h ↦ hg_inj hx hy h,
      fun b ↦ ⟨fun _ ↦ Finset.mem_univ b, fun _ ↦ ?_⟩⟩
    rw [DaryTree.map_leaves, List.mem_map]
    cases b with
    | inl x => exact ⟨.inl x, (ht₁u.2 _).mpr (ht₁X x), rfl⟩
    | inr k =>
      obtain ⟨⟨a, haR⟩, hval⟩ := eR.surjective k
      cases a with
      | inl _ => simp [R₁] at haR
      | inr q => exact ⟨.inr q, (ht₁u.2 _).mpr (Finset.mem_filter.mp haR).1, by simp [g, haR, hval]⟩
  have ht₂wpl : (t₁.map g).weightedPathLength (daryPadWeight p) = t₁.weightedPathLength wExt := by
    rw [DaryTree.map_weightedPathLength]
    refine DaryTree.wpl_congr_leaves _ _ fun a ha ↦ ?_
    cases a with
    | inl _ => rfl
    | inr q =>
      have hq : .inr q ∈ R₁ := Finset.mem_filter.mpr ⟨(ht₁u.2 _).mp ha, rfl⟩
      simp [Function.comp, g, hq, daryPadWeight, wExt]
  linarith [(daryHuffmanTree_wpl_eq D hD p).symm,
    (daryHuffmanTree_spec D hD p).2 (t₁.map g) ht₂u, ht₂wpl, ht₁wpl, ht₀wpl]

/-- **D-ary Huffman Optimality over Uniquely Decodable Codes** via McMillan and Kraft. -/
theorem daryHuffmanCode_optimalUniquelyDecodable {X : Type*} [Fintype X] [DecidableEq X] (D : ℕ)
    (hD : 2 ≤ D) (p : PMF X) (c' : X → List (Fin D))
    (hc' : _root_.InformationTheory.IsUniquelyDecodableCode c') :
    _root_.InformationTheory.expectedCodeLength p (fun x ↦ (daryHuffmanCode D hD p x).length) ≤
      _root_.InformationTheory.expectedCodeLength p (fun x ↦ (c' x).length) := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (by omega)
  have hKraft : ∑ x : X, (1 / (D : ℝ)) ^ (c' x).length ≤ 1 := by
    simpa [Fintype.card_fin] using
      _root_.InformationTheory.SourceCoding.mcmillan_le_one_of_tensorPower hc'
  obtain ⟨c'', hc''pf, hc''len⟩ :=
    _root_.InformationTheory.SourceCoding.kraftExist_prefixFree_fin_of_sum_le_one (by omega) _
      hKraft
  simpa [hc''len] using daryHuffmanCode_optimalPrefixCode D hD p c'' hc''pf

private lemma daryHuffmanCode_eq_optimal {X : Type*} [Fintype X] [DecidableEq X] (D : ℕ)
    (hD : 2 ≤ D) (p : PMF X) :
    _root_.InformationTheory.expectedCodeLength p (fun x ↦ (daryHuffmanCode D hD p x).length) =
      _root_.InformationTheory.SourceCoding.optimalPrefixExpectedLength p D := by
  refine le_antisymm ?_ ?_
  · rw [_root_.InformationTheory.SourceCoding.optimalPrefixExpectedLength_def]
    refine le_csInf ⟨_, daryHuffmanCode D hD p, isPrefixFreeCode_daryHuffmanCode D hD p, rfl⟩ ?_
    rintro L ⟨c', hc', rfl⟩
    exact daryHuffmanCode_optimalPrefixCode D hD p c' hc'
  · simpa [Fintype.card_fin] using
      _root_.InformationTheory.SourceCoding.optimalPrefixExpectedLength_le_expectedCodeLength p
        (isPrefixFreeCode_daryHuffmanCode D hD p)

/-- **D-ary & Binary Huffman Optimality and Shannon Bounds**: `daryHuffmanCode D hD p` is
prefix-free, minimizes expected code length over all `D`-ary prefix-free and uniquely decodable
codes, satisfies the Shannon sandwich `H_D(p) ≤ L* ≤ H_D(p) + 1` (with strict `< H_D(p) + 1` on
full-support distributions), matches binary `_root_.InformationTheory.SourceCoding.huffmanCode`
at `D = 2`, and admits concrete dyadic and ternary witnesses. -/
theorem huffmanTree_minimalExpectedLength_shannon {X : Type*} [Fintype X] [DecidableEq X]
    (D : ℕ) (hD : 2 ≤ D) (p : PMF X) :
    _root_.InformationTheory.IsPrefixFreeCode (daryHuffmanCode D hD p) ∧
    (∀ c' : X → List (Fin D), _root_.InformationTheory.IsPrefixFreeCode c' →
      _root_.InformationTheory.expectedCodeLength p (fun x ↦ (daryHuffmanCode D hD p x).length) ≤
        _root_.InformationTheory.expectedCodeLength p (fun x ↦ (c' x).length)) ∧
    (∀ c' : X → List (Fin D), _root_.InformationTheory.IsUniquelyDecodableCode c' →
      _root_.InformationTheory.expectedCodeLength p (fun x ↦ (daryHuffmanCode D hD p x).length) ≤
        _root_.InformationTheory.expectedCodeLength p (fun x ↦ (c' x).length)) ∧
    (_root_.InformationTheory.pmfEntropyBase D p ≤
        _root_.InformationTheory.expectedCodeLength p (fun x ↦ (daryHuffmanCode D hD p x).length) ∧
      _root_.InformationTheory.expectedCodeLength p (fun x ↦ (daryHuffmanCode D hD p x).length) ≤
        _root_.InformationTheory.pmfEntropyBase D p + 1) ∧
    ((∀ x : X, p x ≠ 0) →
      _root_.InformationTheory.expectedCodeLength p (fun x ↦ (daryHuffmanCode D hD p x).length) <
        _root_.InformationTheory.pmfEntropyBase D p + 1) ∧
    _root_.InformationTheory.expectedCodeLength p
        (fun x ↦ (_root_.InformationTheory.SourceCoding.huffmanCode p x).length) =
      _root_.InformationTheory.expectedCodeLength p
        (fun x ↦ (daryHuffmanCode 2 le_rfl p x).length) ∧
    (∃ p₃ : PMF (Fin 3),
      _root_.InformationTheory.expectedCodeLength p₃
          (fun i ↦ (daryHuffmanCode 3 (by omega) p₃ i).length) =
        1 ∧
      _root_.InformationTheory.pmfEntropyBase 3 p₃ = 1) := by
  have heq := daryHuffmanCode_eq_optimal D hD p
  have hsh := _root_.InformationTheory.SourceCoding.shannonSourceCoding_expectedLength_le hD p
  have hbin : _root_.InformationTheory.expectedCodeLength p
        (fun x ↦ (_root_.InformationTheory.SourceCoding.huffmanCode p x).length) =
      _root_.InformationTheory.expectedCodeLength p (fun x ↦ (daryHuffmanCode 2 le_rfl p x).length)
        := by
    let e : Bool ≃ Fin 2 :=
      ⟨fun b ↦ if b then 1 else 0, fun i ↦ i = 1, by intro b; cases b <;> rfl,
       by intro i; fin_cases i <;> rfl⟩
    refine le_antisymm ?_ ?_
    · have hc' : _root_.InformationTheory.IsPrefixFreeCode
          (fun x ↦ (daryHuffmanCode 2 le_rfl p x).map e.symm) :=
        _root_.InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun x y hp ↦
          _root_.InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp
            (isPrefixFreeCode_daryHuffmanCode 2 le_rfl p) x y
            (by simpa [List.map_map] using hp.map e)
      simpa using
        _root_.InformationTheory.SourceCoding.huffmanSiblingMerge_optimalPrefixCode p _ hc'
    · have hc' : _root_.InformationTheory.IsPrefixFreeCode
          (fun x ↦ (_root_.InformationTheory.SourceCoding.huffmanCode p x).map e) :=
        _root_.InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun x y hp ↦
          _root_.InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp
            (_root_.InformationTheory.SourceCoding.isPrefixFreeCode_huffmanCode p) x y
            (by simpa [List.map_map] using hp.map e.symm)
      simpa using daryHuffmanCode_optimalPrefixCode 2 le_rfl p _ hc'
  refine ⟨isPrefixFreeCode_daryHuffmanCode D hD p, daryHuffmanCode_optimalPrefixCode D hD p,
    daryHuffmanCode_optimalUniquelyDecodable D hD p, heq ▸ hsh, fun hp ↦ ?_, hbin, ?_⟩
  · have hs :=
      _root_.InformationTheory.SourceCoding.shannonSourceCoding_expectedLength_sandwich hD hp
    linarith [heq, hs.2.1, hs.2.2]
  · let p₃ : PMF (Fin 3) := PMF.ofFintype (fun _ : Fin 3 ↦ (3 : ENNReal)⁻¹)
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
    refine ⟨p₃, ?_⟩
    have hp3 : ∀ i : Fin 3, (p₃ i).toReal = (1 / 3 : ℝ) := fun i ↦ by
      simp [p₃, PMF.ofFintype_apply, ENNReal.toReal_inv, one_div]
    have hH : _root_.InformationTheory.pmfEntropyBase 3 p₃ = 1 := by
      rw [_root_.InformationTheory.pmfEntropyBase_def]
      simp_rw [hp3, Real.negMulLog, one_div, Real.log_inv, Fin.sum_univ_three]
      have hne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hne]; ring
    have hle : _root_.InformationTheory.expectedCodeLength p₃
        (fun i ↦ (daryHuffmanCode 3 (by omega) p₃ i).length) ≤ 1 := by
      have hpf : _root_.InformationTheory.IsPrefixFreeCode (fun i : Fin 3 ↦ [i]) :=
        _root_.InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun _ _ ⟨_, hr⟩ ↦
          (List.cons.inj hr).1
      have hopt := daryHuffmanCode_optimalPrefixCode 3 (by omega) p₃ (fun i ↦ [i]) hpf
      have h1 : _root_.InformationTheory.expectedCodeLength p₃ (fun i : Fin 3 ↦ ([i]).length) =
        1 := by
        rw [_root_.InformationTheory.expectedCodeLength_def]; simp [hp3]
      linarith
    have hge := (_root_.InformationTheory.SourceCoding.shannonSourceCoding_expectedLength_le
      (D := 3) (by omega) p₃).1
    rw [← daryHuffmanCode_eq_optimal 3 (by omega) p₃, hH] at hge
    exact ⟨le_antisymm hle hge, hH⟩

end DaryHuffman

end

end PaperLib.InformationTheory.SourceCoding
