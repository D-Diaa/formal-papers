module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.BigOperators.Fin

/-!
# Complete Binary Trees

This module defines the complete binary tree of height $h$ on binary words of length at most $h$
and establishes its combinatorial, metric, and tree-theoretic properties under standard Lean
axioms:

1. **Vertex carrier and cardinality**: `SimpleGraph.BinaryTreeVertex h` consisting of binary words
   `w : List Bool` of length at most `h`, equipped with `DecidableEq`, `Fintype`, and `Nonempty`
   instances, and exact vertex count `Fintype.card (BinaryTreeVertex h) = 2 ^ (h + 1) - 1`.
2. **Graph structure, root, and leaves**: `SimpleGraph.completeBinaryTreeGraph h` with
   parent–child adjacency, unfolding API, decidable adjacency, local finiteness, root
   `SimpleGraph.completeBinaryTreeRoot h`, and leaf set `SimpleGraph.completeBinaryTreeLeaves h`
   of cardinality $2^h$.
3. **Exact degree profile**: for $h \ge 1$, the root has degree $2$, every leaf has degree $1$,
   and every internal vertex of depth $0 < |v| < h$ has degree $3$.
4. **Tree structure and root distance**: connectedness, acyclicity,
   `SimpleGraph.isTree_completeBinaryTreeGraph`, and the exact root-distance identity
   `dist (completeBinaryTreeRoot h) v = v.val.length`, together with a concrete witness at $h = 2$.

## Main declarations
* `SimpleGraph.BinaryTreeVertex`, `SimpleGraph.binaryTreeVertexEquivSigma`,
  `SimpleGraph.card_binaryTreeVertex`.
* `SimpleGraph.completeBinaryTreeGraph`, `SimpleGraph.completeBinaryTreeGraph_def`,
  `SimpleGraph.completeBinaryTreeGraph_adj`.
* `SimpleGraph.completeBinaryTreeRoot`, `SimpleGraph.completeBinaryTreeLeaves`,
  `SimpleGraph.card_completeBinaryTreeLeaves`.
* `SimpleGraph.degree_completeBinaryTreeRoot`, `SimpleGraph.degree_completeBinaryTree_leaf`,
  `SimpleGraph.degree_completeBinaryTree_internal`.
* `SimpleGraph.connected_completeBinaryTreeGraph`, `SimpleGraph.isAcyclic_completeBinaryTreeGraph`,
  `SimpleGraph.isTree_completeBinaryTreeGraph`, `SimpleGraph.dist_completeBinaryTreeRoot`.
* `SimpleGraph.completeBinaryTreeGraph_two_witness`.
-/

public section

namespace SimpleGraph

/-! ### 1. Vertex Carrier and Cardinality -/

/-- Vertices of the complete binary tree of height `h`, represented as binary words of length
at most `h`. -/
@[expose] def BinaryTreeVertex (h : ℕ) : Type :=
  {w : List Bool // w.length ≤ h}

/-- Definitional unfolding of `SimpleGraph.BinaryTreeVertex`. -/
theorem binaryTreeVertex_def (h : ℕ) :
    BinaryTreeVertex h = {w : List Bool // w.length ≤ h} := by
  rfl

/-- Decidable equality on `SimpleGraph.BinaryTreeVertex`. -/
instance instDecidableEqBinaryTreeVertex (h : ℕ) : DecidableEq (BinaryTreeVertex h) :=
  inferInstanceAs (DecidableEq {w : List Bool // w.length ≤ h})

/-- The root vertex `[]` of the complete binary tree of height `h`. -/
def completeBinaryTreeRoot (h : ℕ) : BinaryTreeVertex h :=
  ⟨[], Nat.zero_le h⟩

/-- Definitional unfolding of `SimpleGraph.completeBinaryTreeRoot`. -/
theorem completeBinaryTreeRoot_def (h : ℕ) :
    completeBinaryTreeRoot h = ⟨[], Nat.zero_le h⟩ := by
  rfl

/-- The underlying binary word of the root vertex is empty. -/
@[simp, grind =]
theorem completeBinaryTreeRoot_val (h : ℕ) : (completeBinaryTreeRoot h).val = [] := by
  rfl

/-- `SimpleGraph.BinaryTreeVertex` is nonempty, inhabited by the root. -/
instance instNonemptyBinaryTreeVertex (h : ℕ) : Nonempty (BinaryTreeVertex h) :=
  ⟨completeBinaryTreeRoot h⟩

private lemma fin_val_eq_of_heq {m n : ℕ} {a : Fin m} {b : Fin n} (h : m = n) (hab : a ≍ b) :
    a.val = b.val := by
  subst h
  cases hab
  rfl

/-- Explicit equivalence between `BinaryTreeVertex h` and the disjoint union of length-$k$ binary
tuples for $0 \le k \le h$. -/
def binaryTreeVertexEquivSigma (h : ℕ) :
    BinaryTreeVertex h ≃ Σ k : Fin (h + 1), Fin k.val → Bool where
  toFun v := ⟨⟨v.val.length, Nat.lt_succ_of_le v.property⟩, fun i ↦ v.val[i.val]'i.isLt⟩
  invFun p := ⟨List.ofFn p.2, by simp [Nat.le_of_lt_succ p.1.isLt]⟩
  left_inv v := Subtype.ext List.ofFn_getElem
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, f⟩
    refine Sigma.ext (Fin.ext (by simp)) ?_
    refine Function.hfunext (congrArg Fin (List.length_ofFn (f := f))) fun i j hij ↦ ?_
    have hval : i.val = j.val := fin_val_eq_of_heq (List.length_ofFn (f := f)) hij
    refine heq_of_eq ?_
    simp [List.getElem_ofFn, hval]

/-- Definitional formula for the forward map of `SimpleGraph.binaryTreeVertexEquivSigma`. -/
theorem binaryTreeVertexEquivSigma_def (h : ℕ) :
    (binaryTreeVertexEquivSigma h :
        BinaryTreeVertex h → Σ k : Fin (h + 1), Fin k.val → Bool) =
      fun v ↦ ⟨⟨v.val.length, Nat.lt_succ_of_le v.property⟩, fun i ↦ v.val[i.val]'i.isLt⟩ := by
  rfl

/-- Evaluation of `SimpleGraph.binaryTreeVertexEquivSigma` on a vertex. -/
@[simp]
theorem binaryTreeVertexEquivSigma_apply (h : ℕ) (v : BinaryTreeVertex h) :
    binaryTreeVertexEquivSigma h v =
      ⟨⟨v.val.length, Nat.lt_succ_of_le v.property⟩, fun i ↦ v.val[i.val]'i.isLt⟩ := by
  rfl

/-- Evaluation of the inverse of `SimpleGraph.binaryTreeVertexEquivSigma`. -/
@[simp]
theorem binaryTreeVertexEquivSigma_symm_apply (h : ℕ) (p : Σ k : Fin (h + 1), Fin k.val → Bool) :
    ((binaryTreeVertexEquivSigma h).symm p).val = List.ofFn p.2 := by
  rfl

/-- Computable finiteness of `SimpleGraph.BinaryTreeVertex`. -/
instance instFintypeBinaryTreeVertex (h : ℕ) : Fintype (BinaryTreeVertex h) :=
  Fintype.ofEquiv (Σ k : Fin (h + 1), Fin k.val → Bool) (binaryTreeVertexEquivSigma h).symm

private lemma sum_two_pow_fin (h : ℕ) :
    (∑ k : Fin (h + 1), (2 : ℕ) ^ k.val) = 2 ^ (h + 1) - 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow _ _ (by decide)
    omega

/-- The complete binary tree of height `h` has $2^{h + 1} - 1$ vertices. -/
theorem card_binaryTreeVertex (h : ℕ) :
    Fintype.card (BinaryTreeVertex h) = 2 ^ (h + 1) - 1 := by
  rw [Fintype.card_congr (binaryTreeVertexEquivSigma h), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact sum_two_pow_fin h

/-! ### 2. Graph Structure and Leaves -/

/-- The complete binary tree graph of height `h`, where two words are adjacent iff one is
obtained from the other by prepending a single bit. -/
def completeBinaryTreeGraph (h : ℕ) : SimpleGraph (BinaryTreeVertex h) where
  Adj u v := (∃ b : Bool, u.val = b :: v.val) ∨ (∃ b : Bool, v.val = b :: u.val)
  symm := ⟨fun _ _ huv ↦ huv.symm⟩
  loopless := ⟨fun u hu ↦ by
    rcases hu with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    · have hlen := congrArg List.length hb
      simp at hlen⟩

/-- Definitional unfolding of the adjacency relation of `SimpleGraph.completeBinaryTreeGraph`. -/
theorem completeBinaryTreeGraph_def (h : ℕ) :
    (completeBinaryTreeGraph h).Adj =
      fun u v ↦ (∃ b : Bool, u.val = b :: v.val) ∨ (∃ b : Bool, v.val = b :: u.val) := by
  rfl

/-- Adjacency characterization of `SimpleGraph.completeBinaryTreeGraph`. -/
@[simp, grind =]
theorem completeBinaryTreeGraph_adj {h : ℕ} {u v : BinaryTreeVertex h} :
    (completeBinaryTreeGraph h).Adj u v ↔
      (∃ b : Bool, u.val = b :: v.val) ∨ (∃ b : Bool, v.val = b :: u.val) := by
  rfl

/-- Decidable adjacency on `SimpleGraph.completeBinaryTreeGraph`. -/
instance instDecidableRelCompleteBinaryTreeGraphAdj (h : ℕ) :
    DecidableRel (completeBinaryTreeGraph h).Adj :=
  fun u v ↦ decidable_of_iff
    ((∃ b : Bool, u.val = b :: v.val) ∨ (∃ b : Bool, v.val = b :: u.val))
    completeBinaryTreeGraph_adj.symm

/-- Local finiteness of `SimpleGraph.completeBinaryTreeGraph`. -/
instance instLocallyFiniteCompleteBinaryTreeGraph (h : ℕ) :
    (completeBinaryTreeGraph h).LocallyFinite :=
  fun _ ↦ inferInstance

/-- The finset of leaves (depth-$h$ vertices) of the complete binary tree of height `h`. -/
def completeBinaryTreeLeaves (h : ℕ) : Finset (BinaryTreeVertex h) :=
  Finset.univ.filter fun v ↦ v.val.length = h

/-- Definitional unfolding of `SimpleGraph.completeBinaryTreeLeaves`. -/
theorem completeBinaryTreeLeaves_def (h : ℕ) :
    completeBinaryTreeLeaves h =
      Finset.univ.filter fun v : BinaryTreeVertex h ↦ v.val.length = h := by
  rfl

/-- Membership characterization of `SimpleGraph.completeBinaryTreeLeaves`. -/
@[simp, grind =]
theorem mem_completeBinaryTreeLeaves {h : ℕ} {v : BinaryTreeVertex h} :
    v ∈ completeBinaryTreeLeaves h ↔ v.val.length = h := by
  simp [completeBinaryTreeLeaves_def]

private def binaryTreeLeavesEquiv (h : ℕ) :
    {v : BinaryTreeVertex h // v.val.length = h} ≃ (Fin h → Bool) where
  toFun v i := v.1.val[i.val]'(v.2.symm ▸ i.isLt)
  invFun f := ⟨⟨List.ofFn f, by simp⟩, by simp⟩
  left_inv v := by
    refine Subtype.ext (Subtype.ext ?_)
    apply List.ext_getElem
    · simp [v.property]
    · intro i _ _
      simp
  right_inv f := by
    ext i
    simp

/-- The complete binary tree of height `h` has exactly $2^h$ leaves. -/
theorem card_completeBinaryTreeLeaves (h : ℕ) :
    (completeBinaryTreeLeaves h).card = 2 ^ h := by
  rw [completeBinaryTreeLeaves_def, ← Fintype.card_subtype]
  rw [Fintype.card_congr (binaryTreeLeavesEquiv h)]
  simp

/-! ### 3. Exact Vertex Degrees -/

/-- For $h \ge 1$, the root of the complete binary tree of height `h` has degree $2$. -/
theorem degree_completeBinaryTreeRoot {h : ℕ} (hh : 1 ≤ h) :
    (completeBinaryTreeGraph h).degree (completeBinaryTreeRoot h) = 2 := by
  rw [← card_neighborFinset_eq_degree]
  let c₀ : BinaryTreeVertex h := ⟨[false], hh⟩
  let c₁ : BinaryTreeVertex h := ⟨[true], hh⟩
  have hne : c₀ ≠ c₁ := by
    intro heq
    have := congrArg Subtype.val heq
    simp [c₀, c₁] at this
  have hset :
      (completeBinaryTreeGraph h).neighborFinset (completeBinaryTreeRoot h) = {c₀, c₁} := by
    ext u
    rw [mem_neighborFinset, completeBinaryTreeGraph_adj, completeBinaryTreeRoot_val,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨b, hb⟩ | ⟨b, hb⟩)
      · cases hb
      · cases b
        · exact Or.inl (Subtype.ext hb)
        · exact Or.inr (Subtype.ext hb)
    · rintro (rfl | rfl)
      · exact Or.inr ⟨false, rfl⟩
      · exact Or.inr ⟨true, rfl⟩
  rw [hset, Finset.card_pair hne]

/-- For $h \ge 1$, every leaf of the complete binary tree of height `h` has degree $1$. -/
theorem degree_completeBinaryTree_leaf {h : ℕ} (hh : 1 ≤ h) {v : BinaryTreeVertex h}
    (hv : v.val.length = h) :
    (completeBinaryTreeGraph h).degree v = 1 := by
  cases hw : v.val with
  | nil =>
    rw [hw] at hv
    simp at hv
    omega
  | cons b tl =>
    have htl : tl.length + 1 = h := by
      rw [hw, List.length_cons] at hv
      exact hv
    let p : BinaryTreeVertex h := ⟨tl, by omega⟩
    have hset : (completeBinaryTreeGraph h).neighborFinset v = {p} := by
      ext u
      rw [mem_neighborFinset, completeBinaryTreeGraph_adj, hw, Finset.mem_singleton]
      constructor
      · rintro (⟨b', hb'⟩ | ⟨b', hb'⟩)
        · exact Subtype.ext (List.cons.inj hb').2.symm
        · have hlen := congrArg List.length hb'
          have hu := u.property
          simp at hlen
          omega
      · rintro rfl
        exact Or.inl ⟨b, rfl⟩
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]

/-- Every internal vertex of depth $0 < |v| < h$ in the complete binary tree of height `h` has
degree $3$. -/
theorem degree_completeBinaryTree_internal {h : ℕ} {v : BinaryTreeVertex h}
    (hv0 : 0 < v.val.length) (hvh : v.val.length < h) :
    (completeBinaryTreeGraph h).degree v = 3 := by
  cases hw : v.val with
  | nil =>
    rw [hw] at hv0
    simp at hv0
  | cons b tl =>
    have htl : tl.length + 1 < h := by
      rw [hw, List.length_cons] at hvh
      exact hvh
    let p : BinaryTreeVertex h := ⟨tl, by omega⟩
    let c₀ : BinaryTreeVertex h := ⟨false :: b :: tl, by simp; omega⟩
    let c₁ : BinaryTreeVertex h := ⟨true :: b :: tl, by simp; omega⟩
    have hpc₀ : p ≠ c₀ := fun heq ↦ by
      have hlen := congrArg (fun x : BinaryTreeVertex h ↦ x.val.length) heq
      simp [p, c₀] at hlen
      omega
    have hpc₁ : p ≠ c₁ := fun heq ↦ by
      have hlen := congrArg (fun x : BinaryTreeVertex h ↦ x.val.length) heq
      simp [p, c₁] at hlen
      omega
    have hc₀c₁ : c₀ ≠ c₁ := fun heq ↦ by
      have := congrArg Subtype.val heq
      simp [c₀, c₁] at this
    have hset : (completeBinaryTreeGraph h).neighborFinset v = {p, c₀, c₁} := by
      ext u
      rw [mem_neighborFinset, completeBinaryTreeGraph_adj, hw, Finset.mem_insert,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨b', hb'⟩ | ⟨b', hb'⟩)
        · exact Or.inl (Subtype.ext (List.cons.inj hb').2.symm)
        · cases b'
          · exact Or.inr (Or.inl (Subtype.ext hb'))
          · exact Or.inr (Or.inr (Subtype.ext hb'))
      · rintro (rfl | rfl | rfl)
        · exact Or.inl ⟨b, rfl⟩
        · exact Or.inr ⟨false, rfl⟩
        · exact Or.inr ⟨true, rfl⟩
    rw [← card_neighborFinset_eq_degree, hset]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hc₀c₁]
    simp [hpc₀, hpc₁]

/-! ### 4. Connectedness, Acyclicity, Tree Structure, and Root Distance -/

private def mkBinaryTreeVertex {h : ℕ} (w : List Bool) (hw : w.length ≤ h) :
    BinaryTreeVertex h :=
  ⟨w, hw⟩

private def walkToRootAux (h : ℕ) :
    ∀ (w : List Bool) (hw : w.length ≤ h),
      (completeBinaryTreeGraph h).Walk (mkBinaryTreeVertex w hw) (completeBinaryTreeRoot h)
  | [], _ => Walk.nil
  | b :: tl, hw =>
    Walk.cons (completeBinaryTreeGraph_adj.mpr (Or.inl ⟨b, rfl⟩))
      (walkToRootAux h tl (Nat.le_of_succ_le hw))

private lemma length_walkToRootAux (h : ℕ) :
    ∀ (w : List Bool) (hw : w.length ≤ h), (walkToRootAux h w hw).length = w.length
  | [], _ => rfl
  | _ :: tl, hw => by
    rw [walkToRootAux, Walk.length_cons, length_walkToRootAux h tl (Nat.le_of_succ_le hw)]
    rfl

/-- The complete binary tree of height `h` is connected. -/
theorem connected_completeBinaryTreeGraph (h : ℕ) :
    (completeBinaryTreeGraph h).Connected where
  preconnected u v :=
    ⟨((walkToRootAux h u.val u.property).append
      (walkToRootAux h v.val v.property).reverse).copy (Subtype.eta u _) (Subtype.eta v _)⟩
  nonempty := inferInstance

private lemma parent_val_eq_tail_of_adj_of_length_le {h : ℕ} {u w : BinaryTreeVertex h}
    (hadj : (completeBinaryTreeGraph h).Adj u w) (hle : w.val.length ≤ u.val.length) :
    w.val = u.val.tail := by
  rw [completeBinaryTreeGraph_adj] at hadj
  rcases hadj with ⟨b, hb⟩ | ⟨b, hb⟩
  · rw [hb, List.tail_cons]
  · have hlen := congrArg List.length hb
    simp at hlen
    omega

/-- The complete binary tree of height `h` is acyclic. -/
theorem isAcyclic_completeBinaryTreeGraph (h : ℕ) :
    (completeBinaryTreeGraph h).IsAcyclic := by
  intro v₀ c hc
  have hne : c.support.toFinset.Nonempty :=
    ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image c.support.toFinset
    (fun w : BinaryTreeVertex h ↦ w.val.length) hne
  have hu : u ∈ c.support := List.mem_toFinset.mp hu_mem
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hsnd_mem : c'.snd ∈ c.support :=
    (Walk.mem_support_rotate_iff c u hu).mp (c'.getVert_mem_support 1)
  have hpen_mem : c'.penultimate ∈ c.support :=
    (Walk.mem_support_rotate_iff c u hu).mp (c'.getVert_mem_support (c'.length - 1))
  have hsnd_le : c'.snd.val.length ≤ u.val.length :=
    hu_max c'.snd (List.mem_toFinset.mpr hsnd_mem)
  have hpen_le : c'.penultimate.val.length ≤ u.val.length :=
    hu_max c'.penultimate (List.mem_toFinset.mpr hpen_mem)
  have hsnd_val : c'.snd.val = u.val.tail :=
    parent_val_eq_tail_of_adj_of_length_le (c'.adj_snd hc'.not_nil) hsnd_le
  have hpen_val : c'.penultimate.val = u.val.tail :=
    parent_val_eq_tail_of_adj_of_length_le (c'.adj_penultimate hc'.not_nil).symm hpen_le
  exact hc'.snd_ne_penultimate (Subtype.ext (hsnd_val.trans hpen_val.symm))

/-- The complete binary tree of height `h` is a tree. -/
theorem isTree_completeBinaryTreeGraph (h : ℕ) :
    (completeBinaryTreeGraph h).IsTree where
  connected := connected_completeBinaryTreeGraph h
  isAcyclic := isAcyclic_completeBinaryTreeGraph h

private lemma length_le_add_walk_length {h : ℕ} {u v : BinaryTreeVertex h}
    (p : (completeBinaryTreeGraph h).Walk u v) :
    v.val.length ≤ u.val.length + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [Walk.length_cons]
    rw [completeBinaryTreeGraph_adj] at hadj
    rcases hadj with ⟨bit, hbit⟩ | ⟨bit, hbit⟩
    · have hlen := congrArg List.length hbit
      simp at hlen
      omega
    · have hlen := congrArg List.length hbit
      simp at hlen
      omega

/-- The graph distance from the root to any vertex `v` in `completeBinaryTreeGraph h` equals the
word length `v.val.length`. -/
theorem dist_completeBinaryTreeRoot (h : ℕ) (v : BinaryTreeVertex h) :
    (completeBinaryTreeGraph h).dist (completeBinaryTreeRoot h) v = v.val.length := by
  apply le_antisymm
  · have hv : mkBinaryTreeVertex v.val v.property = v := Subtype.ext rfl
    let p : (completeBinaryTreeGraph h).Walk (completeBinaryTreeRoot h) v :=
      (walkToRootAux h v.val v.property).reverse.copy rfl hv
    calc (completeBinaryTreeGraph h).dist (completeBinaryTreeRoot h) v
        ≤ p.length := dist_le p
      _ = v.val.length := by
        dsimp [p]
        rw [Walk.length_copy, Walk.length_reverse, length_walkToRootAux]
  · obtain ⟨p, hp⟩ := (connected_completeBinaryTreeGraph h).exists_walk_length_eq_dist
      (completeBinaryTreeRoot h) v
    have hbound := length_le_add_walk_length p
    simpa [completeBinaryTreeRoot_val, hp] using hbound

/-! ### 5. Concrete Witness -/

/-- The complete binary tree of height $2$ is a tree on $7$ vertices with $4$ leaves, root degree
$2$, internal vertex degree $3$, and leaf degree $1$. -/
theorem completeBinaryTreeGraph_two_witness :
    Fintype.card (BinaryTreeVertex 2) = 7 ∧
      (completeBinaryTreeLeaves 2).card = 4 ∧
      (completeBinaryTreeGraph 2).degree (completeBinaryTreeRoot 2) = 2 ∧
      (∃ v : BinaryTreeVertex 2,
        v.val = [false] ∧ (completeBinaryTreeGraph 2).degree v = 3) ∧
      (∃ v : BinaryTreeVertex 2,
        v.val = [false, true] ∧ (completeBinaryTreeGraph 2).degree v = 1) ∧
      (completeBinaryTreeGraph 2).IsTree :=
  ⟨by rw [card_binaryTreeVertex]; decide,
    by rw [card_completeBinaryTreeLeaves]; decide,
    degree_completeBinaryTreeRoot (by decide),
    ⟨⟨[false], by decide⟩, rfl, degree_completeBinaryTree_internal (by decide) (by decide)⟩,
    ⟨⟨[false, true], by decide⟩, rfl, degree_completeBinaryTree_leaf (by decide) rfl⟩,
    isTree_completeBinaryTreeGraph 2⟩

end SimpleGraph
