module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ranked Trees, Tree Contexts, and Skeletal Alphabets

This module develops the foundational theory of finite trees over ranked alphabets, single-hole
tree contexts with hole substitution and context composition, skeletal alphabets and skeletal
projections, tree series, and one-step tree/context extensions. All results are proved under
standard Lean axioms.

## Main definitions
* `PaperLib.TreeAutomata.IsBoundedRank`: predicate asserting that all symbols of a ranked alphabet
  have arity at most `p`.
* `PaperLib.TreeAutomata.RankedTree`: finite ordered trees over a ranked alphabet `Ω : ℕ → Type u`.
* `PaperLib.TreeAutomata.RankedContext`: single-hole tree contexts over `Ω`, with substitution
  `RankedContext.plug` and composition `RankedContext.comp`.
* `PaperLib.TreeAutomata.SkeletalAlphabet` and `PaperLib.TreeAutomata.BoundedSkeletalAlphabet`:
  skeletal ranked alphabets whose nullary symbols are a terminal type `T` and whose internal
  symbols collapse to a single wildcard at each positive arity.
* `PaperLib.TreeAutomata.SkeletalTree`: abbreviation for `RankedTree (SkeletalAlphabet T)`.
* `PaperLib.TreeAutomata.TreeSeries` and `PaperLib.TreeAutomata.TreeLanguage`: formal tree series
  and tree languages over a ranked alphabet.
* `PaperLib.TreeAutomata.extTrees` and `PaperLib.TreeAutomata.extContexts`: one-step extensions of
  a tree set to trees and single-level contexts.

## Main results
* `PaperLib.TreeAutomata.RankedContext.plug_comp`: associativity of context composition with hole
  substitution.
* `PaperLib.TreeAutomata.RankedTree.skeleton_idempotent`: skeletal projection is idempotent.
* `PaperLib.TreeAutomata.SkeletalTree.length_yield_eq_leafCount`: the length of the yield of a
  skeletal tree equals its leaf count.
* `PaperLib.TreeAutomata.RankedTree.card_subtrees_le_size`: the number of subtrees of a ranked tree
  is at most its node count.

## References
* F. Gécseg and M. Steinby, *Tree Automata*, Akadémiai Kiadó, Budapest, 1984.
* J. Berstel and C. Reutenauer, *Recognizable formal power series on trees*, Theoretical Computer
  Science 18 (1982), 115–148. DOI: 10.1016/0304-3975(82)90019-6.
* M. Droste, W. Kuich, and H. Vogler (eds.), *Handbook of Weighted Automata*, Springer, 2009.
  DOI: 10.1007/978-3-642-01492-5.
* J. W. Thatcher, *Characterizing derivation trees of context-free grammars through a
  generalization of finite automata theory*, J. Comput. Syst. Sci. 1 (1967), 317–322.
  DOI: 10.1016/s0022-0000(67)80022-9.
-/

public section

namespace PaperLib.TreeAutomata

universe u v

/-! ### Ranked Alphabets -/

/-- A ranked alphabet `Ω : ℕ → Type u` has bounded rank `p` if every symbol of arity strictly
greater than `p` is uninhabited. -/
def IsBoundedRank (Ω : ℕ → Type u) (p : ℕ) : Prop :=
  ∀ k : ℕ, p < k → IsEmpty (Ω k)

/-- Unfolding lemma for `IsBoundedRank`. -/
theorem isBoundedRank_def (Ω : ℕ → Type u) (p : ℕ) :
    IsBoundedRank Ω p = ∀ k : ℕ, p < k → IsEmpty (Ω k) := by rfl

/-- Total number of symbols in a finite ranked alphabet of rank at most `p`. -/
noncomputable def alphabetCard (Ω : ℕ → Type u) [∀ k, Fintype (Ω k)] (p : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (p + 1), Fintype.card (Ω k)

/-- Unfolding lemma for `alphabetCard`. -/
theorem alphabetCard_def (Ω : ℕ → Type u) [∀ k, Fintype (Ω k)] (p : ℕ) :
    alphabetCard Ω p = ∑ k ∈ Finset.range (p + 1), Fintype.card (Ω k) := by rfl

/-! ### Ranked Trees -/

/-- Finite trees over a ranked alphabet `Ω : ℕ → Type u`, where a node labeled by `σ : Ω k` has
an ordered `Fin k`-indexed family of child subtrees. -/
inductive RankedTree (Ω : ℕ → Type u) : Type u
  | node {k : ℕ} (σ : Ω k) (children : Fin k → RankedTree Ω) : RankedTree Ω

namespace RankedTree

variable {Ω : ℕ → Type u}

/-- Construct a leaf tree from a nullary symbol `σ : Ω 0`. -/
@[expose] def leaf (σ : Ω 0) : RankedTree Ω :=
  .node σ Fin.elim0

/-- Unfolding lemma for `RankedTree.leaf`. -/
theorem leaf_def (σ : Ω 0) : leaf σ = RankedTree.node σ Fin.elim0 := rfl

/-- Injectivity of `RankedTree.leaf`. -/
theorem leaf_injective : Function.Injective (leaf (Ω := Ω)) := by
  intro σ₁ σ₂ h
  cases h
  rfl

/-- `RankedTree.leaf σ₁ = RankedTree.leaf σ₂` iff `σ₁ = σ₂`. -/
@[simp] theorem leaf_inj {σ₁ σ₂ : Ω 0} : leaf σ₁ = leaf σ₂ ↔ σ₁ = σ₂ :=
  leaf_injective.eq_iff

/-- Decidable equality on ranked trees when each rank slice `Ω k` has decidable equality. -/
@[expose] noncomputable def decidableEq [∀ k, DecidableEq (Ω k)] (t₁ t₂ : RankedTree Ω) :
    Decidable (t₁ = t₂) :=
  RankedTree.rec (motive := fun t₁ => ∀ t₂, Decidable (t₁ = t₂))
    (fun {k₁} σ₁ c₁ ih t₂ =>
      match t₂ with
      | .node (k := k₂) σ₂ c₂ =>
        if hk : k₁ = k₂ then
          by
            subst hk
            exact
              if hσ : σ₁ = σ₂ then
                by
                  subst hσ
                  let _ : ∀ i : Fin k₁, Decidable (c₁ i = c₂ i) := fun i => ih i (c₂ i)
                  exact
                    if hc : ∀ i : Fin k₁, c₁ i = c₂ i then
                      isTrue (by congr; funext i; exact hc i)
                    else
                      isFalse (by
                        intro h
                        cases h
                        exact hc (fun _ => rfl))
              else
                isFalse (by intro h; cases h; exact hσ rfl)
        else
          isFalse (by intro h; cases h; exact hk rfl))
    t₁ t₂

noncomputable instance instDecidableEq [∀ k, DecidableEq (Ω k)] : DecidableEq (RankedTree Ω) :=
  decidableEq

/-- Total number of nodes (internal nodes and leaves) in a ranked tree. -/
noncomputable def size (t : RankedTree Ω) : ℕ :=
  RankedTree.rec (motive := fun _ => ℕ) (fun _ _ ih => 1 + ∑ i, ih i) t

/-- Unfolding lemma for `RankedTree.size` at a general node. -/
@[simp] theorem size_node {k : ℕ} (σ : Ω k) (children : Fin k → RankedTree Ω) :
    (RankedTree.node σ children).size = 1 + ∑ i : Fin k, (children i).size := by rfl

/-- Unfolding lemma for `RankedTree.size` at a leaf. -/
@[simp] theorem size_leaf (σ : Ω 0) : (leaf σ).size = 1 := by
  simp [leaf]

/-- Every ranked tree has strictly positive size. -/
theorem size_pos (t : RankedTree Ω) : 0 < t.size := by
  cases t with
  | node σ children =>
    rw [size_node]
    omega

/-- Height of a ranked tree, with leaves having height `1` and internal nodes having height one
more than the maximum height of their children. -/
noncomputable def height (t : RankedTree Ω) : ℕ :=
  RankedTree.rec (motive := fun _ => ℕ)
    (fun {k} _ _ ih => 1 + (Finset.univ : Finset (Fin k)).sup ih) t

/-- Unfolding lemma for `RankedTree.height` at a general node. -/
@[simp] theorem height_node {k : ℕ} (σ : Ω k) (children : Fin k → RankedTree Ω) :
    (RankedTree.node σ children).height =
      1 + (Finset.univ : Finset (Fin k)).sup (fun i => (children i).height) := by rfl

/-- Unfolding lemma for `RankedTree.height` at a leaf. -/
@[simp] theorem height_leaf (σ : Ω 0) : (leaf σ).height = 1 := by
  simp [leaf]

/-- Every ranked tree has height at least `1`. -/
theorem one_le_height (t : RankedTree Ω) : 1 ≤ t.height := by
  cases t with
  | node σ children =>
    rw [height_node]
    omega

/-- Each child of a node has strictly smaller height than the node itself. -/
theorem height_child_lt {k : ℕ} (σ : Ω k) (children : Fin k → RankedTree Ω) (i : Fin k) :
    (children i).height < (RankedTree.node σ children).height := by
  rw [height_node]
  have hle : (children i).height ≤
      (Finset.univ : Finset (Fin k)).sup (fun j => (children j).height) :=
    Finset.le_sup (f := fun j => (children j).height) (Finset.mem_univ i)
  omega

/-- Number of leaves (nullary nodes) in a ranked tree. -/
noncomputable def leafCount (t : RankedTree Ω) : ℕ :=
  RankedTree.rec (motive := fun _ => ℕ)
    (fun {k} _ _ ih =>
      match k, ih with
      | 0, _ => 1
      | _ + 1, ih => ∑ i, ih i) t

/-- Leaf count of a leaf is `1`. -/
@[simp] theorem leafCount_leaf (σ : Ω 0) : (leaf σ).leafCount = 1 := by rfl

/-- Leaf count of a nullary node is `1`. -/
@[simp] theorem leafCount_node_zero (σ : Ω 0) (children : Fin 0 → RankedTree Ω) :
    (RankedTree.node σ children).leafCount = 1 := by rfl

/-- Leaf count of an internal node is the sum of its children's leaf counts. -/
@[simp] theorem leafCount_node_succ {k : ℕ} (σ : Ω (k + 1))
    (children : Fin (k + 1) → RankedTree Ω) :
    (RankedTree.node σ children).leafCount = ∑ i : Fin (k + 1), (children i).leafCount := by rfl

/-- Every ranked tree has at least one leaf. -/
theorem leafCount_pos (t : RankedTree Ω) : 0 < t.leafCount := by
  induction t with
  | node σ children ih =>
    rename_i k
    cases k with
    | zero => simp
    | succ k =>
      rw [leafCount_node_succ]
      have h0 : 0 < (children 0).leafCount := ih 0
      have hle : (children 0).leafCount ≤ ∑ i : Fin (k + 1), (children i).leafCount :=
        Finset.single_le_sum (f := fun i => (children i).leafCount)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      omega

/-- Finite set of all subtrees (also called prefixes) of a ranked tree. -/
noncomputable def subtrees [∀ k, DecidableEq (Ω k)] (t : RankedTree Ω) :
    Finset (RankedTree Ω) :=
  RankedTree.rec (motive := fun _ => Finset (RankedTree Ω))
    (fun σ children ih => insert (.node σ children) (Finset.univ.biUnion ih)) t

/-- Unfolding lemma for `RankedTree.subtrees` at a node. -/
@[simp] theorem subtrees_node [∀ k, DecidableEq (Ω k)] {k : ℕ} (σ : Ω k)
    (children : Fin k → RankedTree Ω) :
    (RankedTree.node σ children).subtrees =
      insert (RankedTree.node σ children)
        (Finset.univ.biUnion (fun i => (children i).subtrees)) := by rfl

/-- Unfolding lemma for `RankedTree.subtrees` at a leaf. -/
@[simp] theorem subtrees_leaf [∀ k, DecidableEq (Ω k)] (σ : Ω 0) :
    (leaf σ).subtrees = {leaf σ} := by
  simp [leaf]

/-- Every ranked tree belongs to its own set of subtrees. -/
@[simp] theorem mem_subtrees_self [∀ k, DecidableEq (Ω k)] (t : RankedTree Ω) :
    t ∈ t.subtrees := by
  cases t with
  | node σ children =>
    rw [subtrees_node]
    exact Finset.mem_insert_self _ _

/-- Every child of a node belongs to the node's set of subtrees. -/
theorem child_mem_subtrees [∀ k, DecidableEq (Ω k)] {k : ℕ} (σ : Ω k)
    (children : Fin k → RankedTree Ω) (i : Fin k) :
    children i ∈ (RankedTree.node σ children).subtrees := by
  rw [subtrees_node]
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_subtrees_self _⟩

/-- The subtree relation is transitive: if `s ∈ t.subtrees`, then `s.subtrees ⊆ t.subtrees`. -/
theorem subtrees_subset_of_mem [∀ k, DecidableEq (Ω k)] {s t : RankedTree Ω}
    (hs : s ∈ t.subtrees) : s.subtrees ⊆ t.subtrees := by
  induction t with
  | node σ children ih =>
    rw [subtrees_node, Finset.mem_insert] at hs
    rcases hs with rfl | hmem
    · exact Finset.Subset.rfl
    · rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨i, _, hi⟩
      intro u hu
      rw [subtrees_node]
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ih i hi hu⟩

/-- The number of distinct subtrees of a ranked tree is at most its total node count. -/
theorem card_subtrees_le_size [∀ k, DecidableEq (Ω k)] (t : RankedTree Ω) :
    t.subtrees.card ≤ t.size := by
  induction t with
  | node σ children ih =>
    rw [subtrees_node, size_node]
    have h1 := Finset.card_insert_le (RankedTree.node σ children)
      (Finset.univ.biUnion (fun i => (children i).subtrees))
    have h2 : (Finset.univ.biUnion (fun i => (children i).subtrees)).card ≤
        ∑ i, (children i).subtrees.card := Finset.card_biUnion_le
    have h3 : ∑ i, (children i).subtrees.card ≤ ∑ i, (children i).size :=
      Finset.sum_le_sum (fun i _ => ih i)
    omega

/-- Map a ranked tree along a family of symbol maps preserving arity. -/
def map {Ω' : ℕ → Type v} (f : ∀ {k}, Ω k → Ω' k) : RankedTree Ω → RankedTree Ω'
  | .node σ children => .node (f σ) (fun i => map f (children i))

/-- Unfolding lemma for `RankedTree.map` at a node. -/
@[simp] theorem map_node {Ω' : ℕ → Type v} (f : ∀ {k}, Ω k → Ω' k) {k : ℕ}
    (σ : Ω k) (children : Fin k → RankedTree Ω) :
    (RankedTree.node σ children).map f = .node (f σ) (fun i => (children i).map f) := by rfl

/-- Unfolding lemma for `RankedTree.map` at a leaf. -/
@[simp] theorem map_leaf {Ω' : ℕ → Type v} (f : ∀ {k}, Ω k → Ω' k) (σ : Ω 0) :
    (leaf σ).map f = leaf (f σ) := by
  simp only [leaf_def, map_node]
  congr
  funext i
  exact Fin.elim0 i

end RankedTree

/-! ### Single-Hole Tree Contexts -/

/-- A single-hole tree context over a ranked alphabet `Ω : ℕ → Type u`: either the empty hole
`hole` (`◇`), or an internal node of arity `k + 1` with a designated hole position
`pos : Fin (k + 1)`, fixed sibling subtrees `others : Fin k → RankedTree Ω`, and a recursive
sub-context `sub` occupying position `pos`. -/
inductive RankedContext (Ω : ℕ → Type u) : Type u
  | hole : RankedContext Ω
  | node {k : ℕ} (σ : Ω (k + 1)) (pos : Fin (k + 1))
      (others : Fin k → RankedTree Ω) (sub : RankedContext Ω) : RankedContext Ω

namespace RankedContext

variable {Ω : ℕ → Type u}

/-- Substitute a tree `t` into the unique hole of context `c`, written `c⟦t⟧`. -/
def plug : RankedContext Ω → RankedTree Ω → RankedTree Ω
  | .hole, t => t
  | .node σ pos others sub, t => .node σ (pos.insertNth (sub.plug t) others)

/-- Substituting into the empty hole returns the tree unchanged. -/
@[simp] theorem plug_hole (t : RankedTree Ω) :
    (RankedContext.hole (Ω := Ω)).plug t = t := by rfl

/-- Substituting into a compound context inserts the recursively substituted sub-context at
position `pos`. -/
@[simp] theorem plug_node {k : ℕ} (σ : Ω (k + 1)) (pos : Fin (k + 1))
    (others : Fin k → RankedTree Ω) (sub : RankedContext Ω) (t : RankedTree Ω) :
    (RankedContext.node σ pos others sub).plug t =
      RankedTree.node σ (pos.insertNth (sub.plug t) others) := by rfl

/-- Compose two contexts `c₁` and `c₂`, substituting `c₂` into the hole of `c₁`. -/
def comp : RankedContext Ω → RankedContext Ω → RankedContext Ω
  | .hole, c₂ => c₂
  | .node σ pos others sub, c₂ => .node σ pos others (sub.comp c₂)

/-- Left identity for context composition. -/
@[simp] theorem hole_comp (c : RankedContext Ω) :
    (RankedContext.hole (Ω := Ω)).comp c = c := by rfl

/-- Unfolding lemma for context composition at a node. -/
@[simp] theorem node_comp {k : ℕ} (σ : Ω (k + 1)) (pos : Fin (k + 1))
    (others : Fin k → RankedTree Ω) (sub c₂ : RankedContext Ω) :
    (RankedContext.node σ pos others sub).comp c₂ =
      RankedContext.node σ pos others (sub.comp c₂) := by rfl

/-- Right identity for context composition. -/
@[simp] theorem comp_hole (c : RankedContext Ω) : c.comp .hole = c := by
  induction c with
  | hole => rfl
  | node σ pos others sub ih => simp [ih]

/-- Associativity of context composition. -/
theorem comp_assoc (c₁ c₂ c₃ : RankedContext Ω) :
    (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) := by
  induction c₁ with
  | hole => rfl
  | node σ pos others sub ih => simp [ih]

/-- Substituting `t` into a composed context `c₁⟦c₂⟧` equals `c₁⟦c₂⟦t⟧⟧`. -/
@[simp] theorem plug_comp (c₁ c₂ : RankedContext Ω) (t : RankedTree Ω) :
    (c₁.comp c₂).plug t = c₁.plug (c₂.plug t) := by
  induction c₁ with
  | hole => rfl
  | node σ pos others sub ih => simp [ih]

/-- Number of internal nodes strictly above the hole in a context (`0` for the empty hole `◇`). -/
def holeDepth : RankedContext Ω → ℕ
  | .hole => 0
  | .node _ _ _ sub => sub.holeDepth + 1

/-- Hole depth of the empty hole is `0`. -/
@[simp] theorem holeDepth_hole : (RankedContext.hole (Ω := Ω)).holeDepth = 0 := by rfl

/-- Hole depth of a compound context is one more than its sub-context's hole depth. -/
@[simp] theorem holeDepth_node {k : ℕ} (σ : Ω (k + 1)) (pos : Fin (k + 1))
    (others : Fin k → RankedTree Ω) (sub : RankedContext Ω) :
    (RankedContext.node σ pos others sub).holeDepth = sub.holeDepth + 1 := by rfl

/-- Hole depth is additive under context composition. -/
@[simp] theorem holeDepth_comp (c₁ c₂ : RankedContext Ω) :
    (c₁.comp c₂).holeDepth = c₁.holeDepth + c₂.holeDepth := by
  induction c₁ with
  | hole => simp
  | node σ pos others sub ih =>
    simp [ih, Nat.add_comm, Nat.add_left_comm]

/-- A single-level (depth-1) context `σ(s₁, ..., ◇, ..., sₖ)` with one internal node above the
hole. -/
def single {k : ℕ} (σ : Ω (k + 1)) (pos : Fin (k + 1))
    (others : Fin k → RankedTree Ω) : RankedContext Ω :=
  .node σ pos others .hole

/-- Unfolding lemma for `RankedContext.single`. -/
theorem single_def {k : ℕ} (σ : Ω (k + 1)) (pos : Fin (k + 1))
    (others : Fin k → RankedTree Ω) :
    single σ pos others = RankedContext.node σ pos others .hole := by rfl

/-- Substituting into a single-level context creates a single node with `t` at `pos`. -/
@[simp] theorem plug_single {k : ℕ} (σ : Ω (k + 1)) (pos : Fin (k + 1))
    (others : Fin k → RankedTree Ω) (t : RankedTree Ω) :
    (single σ pos others).plug t = RankedTree.node σ (pos.insertNth t others) := by rfl

/-- Every context of positive hole depth decomposes as `c'.comp (single σ pos others)` with
strictly smaller outer hole depth. -/
theorem eq_comp_single_of_holeDepth_pos {c : RankedContext Ω} (hc : 0 < c.holeDepth) :
    ∃ (c' : RankedContext Ω) (k : ℕ) (σ : Ω (k + 1)) (pos : Fin (k + 1))
      (others : Fin k → RankedTree Ω),
      c = c'.comp (single σ pos others) ∧ c'.holeDepth + 1 = c.holeDepth := by
  induction c with
  | hole => simp at hc
  | node σ pos others sub ih =>
    cases sub with
    | hole =>
      exact ⟨.hole, _, σ, pos, others, rfl, rfl⟩
    | node σ' pos' others' sub' =>
      have hpos : 0 < (RankedContext.node σ' pos' others' sub').holeDepth := by simp
      rcases ih hpos with ⟨c', k', σ₂, pos₂, others₂, hsub, hdepth⟩
      refine ⟨.node σ pos others c', k', σ₂, pos₂, others₂, ?_, ?_⟩
      · simp [hsub]
      · simp [← hdepth]

/-- Decidable equality on ranked contexts when each rank slice `Ω k` has decidable equality. -/
@[expose] noncomputable def decidableEq [∀ k, DecidableEq (Ω k)] : DecidableEq (RankedContext Ω)
  | .hole, .hole => isTrue rfl
  | .hole, .node _ _ _ _ => isFalse (by intro h; cases h)
  | .node _ _ _ _, .hole => isFalse (by intro h; cases h)
  | .node (k := k₁) σ₁ pos₁ o₁ sub₁, .node (k := k₂) σ₂ pos₂ o₂ sub₂ =>
    if hk : k₁ = k₂ then
      by
        subst hk
        exact
          if hσ : σ₁ = σ₂ then
            by
              subst hσ
              exact
                if hp : pos₁ = pos₂ then
                  by
                    subst hp
                    exact
                      if ho : ∀ i : Fin k₁, o₁ i = o₂ i then
                        match decidableEq sub₁ sub₂ with
                        | isTrue hs =>
                          isTrue (by congr; funext i; exact ho i)
                        | isFalse hs =>
                          isFalse (by intro h; cases h; exact hs rfl)
                      else
                        isFalse (by intro h; cases h; exact ho (fun _ => rfl))
                else
                  isFalse (by intro h; cases h; exact hp rfl)
          else
            isFalse (by intro h; cases h; exact hσ rfl)
    else
      isFalse (by intro h; cases h; exact hk rfl)

noncomputable instance instDecidableEq [∀ k, DecidableEq (Ω k)] : DecidableEq (RankedContext Ω) :=
  decidableEq

/-- Map a single-hole context along a family of arity-preserving symbol maps. -/
def map {Ω' : ℕ → Type v} (f : ∀ {k}, Ω k → Ω' k) : RankedContext Ω → RankedContext Ω'
  | .hole => .hole
  | .node σ pos others sub =>
      .node (f σ) pos (fun i => (others i).map f) (sub.map f)

/-- Unfolding lemma for `RankedContext.map` at the empty hole. -/
@[simp] theorem map_hole {Ω' : ℕ → Type v} (f : ∀ {k}, Ω k → Ω' k) :
    (RankedContext.hole (Ω := Ω)).map f = .hole := by rfl

/-- Unfolding lemma for `RankedContext.map` at a compound context. -/
@[simp] theorem map_node {Ω' : ℕ → Type v} (f : ∀ {k}, Ω k → Ω' k) {k : ℕ} (σ : Ω (k + 1))
    (pos : Fin (k + 1)) (others : Fin k → RankedTree Ω) (sub : RankedContext Ω) :
    (RankedContext.node σ pos others sub).map f =
      .node (f σ) pos (fun i => (others i).map f) (sub.map f) := by rfl

/-- Mapping a context commutes with plugging a tree into its hole. -/
@[simp] theorem map_plug {Ω' : ℕ → Type v} (f : ∀ {k}, Ω k → Ω' k)
    (c : RankedContext Ω) (t : RankedTree Ω) :
    (c.map f).plug (t.map f) = (c.plug t).map f := by
  induction c with
  | hole => rfl
  | node σ pos others sub ih =>
    simp only [map_node, plug_node, RankedTree.map_node, ih]
    congr 1
    funext i
    refine Fin.succAboveCases pos ?_ ?_ i <;> simp

end RankedContext

/-! ### Skeletal Alphabets and Skeletal Trees -/

/-- The unbounded skeletal ranked alphabet over a terminal type `T`: nullary symbols are elements
of `T`, and for every positive arity `k + 1` there is a single wildcard symbol `?` modeled by
`PUnit`. -/
@[expose] def SkeletalAlphabet (T : Type u) : ℕ → Type u
  | 0 => T
  | _ + 1 => PUnit.{u + 1}

/-- The bounded-rank skeletal ranked alphabet over `T` with maximum rank `p`: nullary symbols
are `T`, positive arities `1 ≤ k + 1 ≤ p` have a unique wildcard symbol, and arities `> p` are
empty. -/
@[expose] def BoundedSkeletalAlphabet (T : Type u) (p : ℕ) : ℕ → Type u
  | 0 => T
  | k + 1 => ULift.{u} (PLift (k < p))

/-- `BoundedSkeletalAlphabet T p` has bounded rank `p`. -/
theorem isBoundedRank_boundedSkeletalAlphabet (T : Type u) (p : ℕ) :
    IsBoundedRank (BoundedSkeletalAlphabet T p) p := by
  intro k hk
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨fun x => ?_⟩
    have := x.down.down
    omega

/-- Forget the rank bound of a `BoundedSkeletalAlphabet T p` symbol into `SkeletalAlphabet T`. -/
@[expose] def BoundedSkeletalAlphabet.toSkeletal {T : Type u} {p : ℕ} :
    ∀ {k : ℕ}, BoundedSkeletalAlphabet T p k → SkeletalAlphabet T k
  | 0, a => a
  | _ + 1, _ => PUnit.unit

/-- Unfolding lemma for `BoundedSkeletalAlphabet.toSkeletal` on nullary symbols. -/
@[simp] theorem BoundedSkeletalAlphabet.toSkeletal_zero {T : Type u} {p : ℕ}
    (a : BoundedSkeletalAlphabet T p 0) :
    BoundedSkeletalAlphabet.toSkeletal a = a := by rfl

/-- Unfolding lemma for `BoundedSkeletalAlphabet.toSkeletal` on positive-arity symbols. -/
@[simp] theorem BoundedSkeletalAlphabet.toSkeletal_succ {T : Type u} {p k : ℕ}
    (x : BoundedSkeletalAlphabet T p (k + 1)) :
    BoundedSkeletalAlphabet.toSkeletal x = PUnit.unit := by rfl

/-- Skeletal trees over a terminal alphabet `T`. -/
abbrev SkeletalTree (T : Type u) : Type u :=
  RankedTree (SkeletalAlphabet T)

/-- Single-hole skeletal contexts over a terminal alphabet `T`. -/
abbrev SkeletalContext (T : Type u) : Type u :=
  RankedContext (SkeletalAlphabet T)

namespace SkeletalTree

variable {T : Type u}

/-- Construct a leaf skeletal tree labeled by terminal `a : T`. -/
@[expose] def leaf (a : T) : SkeletalTree T :=
  RankedTree.leaf (Ω := SkeletalAlphabet T) a

/-- Construct an internal skeletal tree `?(s₁, ..., s_{k+1})` of positive arity `k + 1`. -/
@[expose] def internal {k : ℕ} (children : Fin (k + 1) → SkeletalTree T) : SkeletalTree T :=
  RankedTree.node (Ω := SkeletalAlphabet T) (k := k + 1) PUnit.unit children

/-- Unfolding lemma for `SkeletalTree.leaf`. -/
theorem leaf_def (a : T) :
    leaf a = RankedTree.node (Ω := SkeletalAlphabet T) (k := 0) a Fin.elim0 := rfl

/-- Unfolding lemma for `SkeletalTree.internal`. -/
theorem internal_def {k : ℕ} (children : Fin (k + 1) → SkeletalTree T) :
    internal children =
      RankedTree.node (Ω := SkeletalAlphabet T) (k := k + 1) PUnit.unit children := rfl

/-- Left-to-right terminal yield (fringe) of a skeletal tree. -/
noncomputable def yield (s : SkeletalTree T) : List T :=
  RankedTree.rec (motive := fun _ => List T)
    (fun {k} σ _ ih =>
      match k, σ, ih with
      | 0, a, _ => [a]
      | _ + 1, _, ih => (List.ofFn ih).flatten) s

/-- Yield of a leaf skeletal tree is the singleton word `[a]`. -/
@[simp] theorem yield_leaf (a : T) : yield (leaf a) = [a] := by rfl

/-- Yield of a nullary skeletal node is `[a]`. -/
@[simp] theorem yield_node_zero (a : T) (children : Fin 0 → SkeletalTree T) :
    yield (RankedTree.node (Ω := SkeletalAlphabet T) (k := 0) a children) = [a] := by rfl

/-- Yield of an internal skeletal tree is the concatenation of its children's yields. -/
@[simp] theorem yield_internal {k : ℕ} (children : Fin (k + 1) → SkeletalTree T) :
    yield (internal children) = (List.ofFn (fun i => yield (children i))).flatten := by rfl

/-- The length of the yield of a skeletal tree equals its leaf count. -/
theorem length_yield_eq_leafCount (s : SkeletalTree T) : (yield s).length = s.leafCount := by
  induction s with
  | node σ children ih =>
    rename_i k
    cases k with
    | zero => rfl
    | succ k =>
      rw [RankedTree.leafCount_node_succ]
      cases σ
      change (yield (internal children)).length = ∑ i : Fin (k + 1), (children i).leafCount
      rw [yield_internal, List.length_flatten, List.map_ofFn, List.sum_ofFn]
      simp [ih]

/-- Every skeletal tree has non-empty yield. -/
theorem yield_ne_nil (s : SkeletalTree T) : yield s ≠ [] := by
  intro h
  have hlen := length_yield_eq_leafCount s
  have hpos := s.leafCount_pos
  rw [h] at hlen
  simp at hlen
  omega

/-- Pre-terminal leaf expansion of a skeletal tree: wraps each leaf `a` in a unary internal node
`?(a)` while preserving all existing internal branching. Used when passing between skeletal tree
automata and context-free grammars with explicit pre-terminal productions `V → a`. -/
noncomputable def expandPreterminals (s : SkeletalTree T) : SkeletalTree T :=
  RankedTree.rec (motive := fun _ => SkeletalTree T)
    (fun {k} σ _ ih =>
      match k, σ, ih with
      | 0, a, _ => internal (k := 0) (fun _ => leaf a)
      | _ + 1, _, ih => internal ih) s

/-- Unfolding lemma for `SkeletalTree.expandPreterminals` at a leaf. -/
@[simp] theorem expandPreterminals_leaf (a : T) :
    expandPreterminals (leaf a) = internal (k := 0) (fun _ => leaf a) := by rfl

/-- Unfolding lemma for `SkeletalTree.expandPreterminals` at an internal node. -/
@[simp] theorem expandPreterminals_internal {k : ℕ} (children : Fin (k + 1) → SkeletalTree T) :
    expandPreterminals (internal children) =
      internal (fun i => expandPreterminals (children i)) := by rfl

/-- Pre-terminal expansion preserves the terminal yield. -/
@[simp] theorem yield_expandPreterminals (s : SkeletalTree T) :
    yield (expandPreterminals s) = yield s := by
  induction s with
  | node σ children ih =>
    rename_i k
    cases k with
    | zero =>
      have hch : children = Fin.elim0 := funext (fun i => Fin.elim0 i)
      subst hch
      change yield (expandPreterminals (leaf σ)) = yield (leaf σ)
      rw [expandPreterminals_leaf, yield_internal, yield_leaf]
      simp
    | succ k =>
      cases σ
      change yield (expandPreterminals (internal children)) = yield (internal children)
      rw [expandPreterminals_internal, yield_internal, yield_internal]
      congr 1
      have hfun : (fun i => yield (expandPreterminals (children i))) =
          (fun i => yield (children i)) := funext ih
      rw [hfun]

end SkeletalTree

namespace RankedTree

variable {Ω : ℕ → Type u}

/-- Skeletal description `S(t)` of a ranked tree `t`: preserves all leaf labels in `Ω 0` and
replaces every internal node label of arity `k + 1` with the wildcard `?`. -/
noncomputable def skeleton (t : RankedTree Ω) : SkeletalTree (Ω 0) :=
  RankedTree.rec (motive := fun _ => SkeletalTree (Ω 0))
    (fun {k} σ _ ih =>
      match k, σ, ih with
      | 0, σ, _ => SkeletalTree.leaf σ
      | _ + 1, _, ih => SkeletalTree.internal ih) t

/-- Skeleton of a leaf is the same leaf. -/
@[simp] theorem skeleton_leaf (σ : Ω 0) : (leaf σ).skeleton = SkeletalTree.leaf σ := by rfl

/-- Skeleton of an internal node replaces the root label by `?` and recurses on children. -/
@[simp] theorem skeleton_node_succ {k : ℕ} (σ : Ω (k + 1))
    (children : Fin (k + 1) → RankedTree Ω) :
    (RankedTree.node σ children).skeleton =
      SkeletalTree.internal (fun i => (children i).skeleton) := by rfl

/-- Skeletal projection is idempotent on skeletal trees. -/
@[simp] theorem skeleton_idempotent {T : Type u} (s : SkeletalTree T) :
    s.skeleton = s := by
  induction s with
  | node σ children ih =>
    rename_i k
    cases k with
    | zero =>
      have hch : children = Fin.elim0 := funext (fun i => Fin.elim0 i)
      subst hch
      exact skeleton_leaf σ
    | succ k =>
      rw [skeleton_node_succ]
      cases σ
      change SkeletalTree.internal (fun i => (children i).skeleton) =
        SkeletalTree.internal children
      congr
      funext i
      exact ih i

end RankedTree

namespace RankedContext

variable {Ω : ℕ → Type u}

/-- Skeletal projection of a single-hole context `c : RankedContext Ω`, preserving the hole
position and replacing all internal node labels with `?`. -/
noncomputable def skeleton (c : RankedContext Ω) : SkeletalContext (Ω 0) :=
  c.map (fun {k} (σ : Ω k) =>
    match k, σ with
    | 0, a => a
    | _ + 1, _ => PUnit.unit)

/-- Skeletal projection of the empty hole is the empty hole. -/
@[simp] theorem skeleton_hole :
    (RankedContext.hole (Ω := Ω)).skeleton = RankedContext.hole := by rfl

/-- Skeletal projection of a compound context replaces the node label with `?` and takes the
skeletal projections of its sibling trees and sub-context. -/
@[simp] theorem skeleton_node {k : ℕ} (σ : Ω (k + 1)) (pos : Fin (k + 1))
    (others : Fin k → RankedTree Ω) (sub : RankedContext Ω) :
    (RankedContext.node σ pos others sub).skeleton =
      RankedContext.node (Ω := SkeletalAlphabet (Ω 0)) (PUnit.unit : SkeletalAlphabet (Ω 0) (k + 1))
        pos (fun i => (others i).skeleton) sub.skeleton := by
  simp only [skeleton, map_node]
  congr 1
  funext i
  induction others i with
  | node τ ch ih =>
    rename_i m
    cases m with
    | zero =>
      have hch : ch = Fin.elim0 := funext fun r => r.elim0
      subst hch
      rw [RankedTree.map_node, ← RankedTree.leaf_def, RankedTree.skeleton_leaf,
        SkeletalTree.leaf_def]
      congr 1
      funext r
      exact r.elim0
    | succ m =>
      simp only [RankedTree.map_node, RankedTree.skeleton_node_succ]
      congr 1
      funext r
      exact ih r

/-- Skeletal projection commutes with plugging a tree into a context. -/
@[simp] theorem skeleton_plug (c : RankedContext Ω) (t : RankedTree Ω) :
    (c.plug t).skeleton = c.skeleton.plug t.skeleton := by
  induction c with
  | hole => rfl
  | node σ pos others sub ih =>
    rw [plug_node, RankedTree.skeleton_node_succ, skeleton_node]
    have hplug :
        (RankedContext.node (Ω := SkeletalAlphabet (Ω 0))
            (PUnit.unit : SkeletalAlphabet (Ω 0) (_ + 1))
            pos (fun i => (others i).skeleton) sub.skeleton).plug t.skeleton =
          SkeletalTree.internal (pos.insertNth (sub.skeleton.plug t.skeleton)
            (fun i => (others i).skeleton)) := rfl
    rw [hplug]
    congr 1
    funext i
    refine Fin.succAboveCases pos ?_ ?_ i
    · simp [ih]
    · intro j
      simp

end RankedContext

namespace SkeletalContext

variable {T : Type u}

/-- Terminal leaves strictly to the left of the hole `◇` in a skeletal context. -/
noncomputable def leftYield : SkeletalContext T → List T
  | .hole => []
  | .node _ pos others sub =>
      ((List.ofFn (fun i => SkeletalTree.yield (others i))).take pos.1).flatten ++
        leftYield sub

/-- Terminal leaves strictly to the right of the hole `◇` in a skeletal context. -/
noncomputable def rightYield : SkeletalContext T → List T
  | .hole => []
  | .node _ pos others sub =>
      rightYield sub ++
        ((List.ofFn (fun i => SkeletalTree.yield (others i))).drop pos.1).flatten

/-- Left yield of the empty hole is empty. -/
@[simp] theorem leftYield_hole :
    leftYield (RankedContext.hole (Ω := SkeletalAlphabet T)) = [] := by rfl

/-- Right yield of the empty hole is empty. -/
@[simp] theorem rightYield_hole :
    rightYield (RankedContext.hole (Ω := SkeletalAlphabet T)) = [] := by rfl

/-- Left yield of a compound skeletal context. -/
@[simp] theorem leftYield_node {k : ℕ} (σ : SkeletalAlphabet T (k + 1)) (pos : Fin (k + 1))
    (others : Fin k → SkeletalTree T) (sub : SkeletalContext T) :
    leftYield (RankedContext.node σ pos others sub) =
      ((List.ofFn (fun i => SkeletalTree.yield (others i))).take pos.1).flatten ++
        leftYield sub := by rfl

/-- Right yield of a compound skeletal context. -/
@[simp] theorem rightYield_node {k : ℕ} (σ : SkeletalAlphabet T (k + 1)) (pos : Fin (k + 1))
    (others : Fin k → SkeletalTree T) (sub : SkeletalContext T) :
    rightYield (RankedContext.node σ pos others sub) =
      rightYield sub ++
        ((List.ofFn (fun i => SkeletalTree.yield (others i))).drop pos.1).flatten := by rfl

private lemma list_ofFn_insertNth {α : Type*} :
    ∀ {k : ℕ} (pos : Fin (k + 1)) (y : α) (g : Fin k → α),
      List.ofFn (pos.insertNth (α := fun _ => α) y g) =
        (List.ofFn g).take pos.1 ++ [y] ++ (List.ofFn g).drop pos.1
  | 0, pos, y, g => by
    have hp : pos = 0 := Fin.eq_zero pos
    subst hp
    simp
  | k + 1, pos, y, g => by
    refine Fin.cases ?_ ?_ pos
    · simp [List.ofFn_succ]
    · intro i
      rw [List.ofFn_succ]
      have h0 : Fin.insertNth (α := fun _ => α) i.succ y g 0 = g 0 := by
        have hzero : i.succ.succAbove (0 : Fin (k + 1)) = (0 : Fin (k + 2)) := by
          simp [Fin.succAbove]
        exact hzero ▸ Fin.insertNth_apply_succAbove (α := fun _ => α) i.succ y g 0
      have hsucc : (fun j : Fin (k + 1) => Fin.insertNth (α := fun _ => α) i.succ y g j.succ) =
          Fin.insertNth (α := fun _ => α) i y (fun j : Fin k => g j.succ) := by
        funext j
        refine Fin.succAboveCases i ?_ ?_ j
        · simp
        · intro m
          have hsm : i.succ.succAbove m.succ = (i.succAbove m).succ := by
            simp [Fin.succAbove]
            split_ifs <;> rfl
          exact hsm ▸
            ((Fin.insertNth_apply_succAbove (α := fun _ => α) i.succ y g m.succ).trans
              (Fin.insertNth_apply_succAbove (α := fun _ => α) i y
                (fun j : Fin k => g j.succ) m).symm)
      rw [h0, hsucc, list_ofFn_insertNth i y (fun j : Fin k => g j.succ)]
      simp [List.ofFn_succ]

/-- Plugging a skeletal tree `s` into a skeletal context `c` yields `leftYield c ++ s.yield ++
rightYield c`. -/
@[simp] theorem yield_plug (c : SkeletalContext T) (s : SkeletalTree T) :
    SkeletalTree.yield (c.plug s) = leftYield c ++ SkeletalTree.yield s ++ rightYield c := by
  induction c with
  | hole => simp
  | node σ pos others sub ih =>
    have hplug :
        (RankedContext.node σ pos others sub).plug s =
          SkeletalTree.internal
            (pos.insertNth (α := fun _ => SkeletalTree T) (sub.plug s) others) :=
      rfl
    rw [hplug, SkeletalTree.yield_internal]
    have hfun :
        (fun i => SkeletalTree.yield
            (pos.insertNth (α := fun _ => SkeletalTree T) (sub.plug s) others i)) =
          pos.insertNth (α := fun _ => List T) (SkeletalTree.yield (sub.plug s))
            (fun i => SkeletalTree.yield (others i)) := by
      funext i
      refine Fin.succAboveCases pos ?_ ?_ i <;> simp
    rw [hfun, list_ofFn_insertNth, List.flatten_append, List.flatten_append, List.flatten_singleton,
      ih, leftYield_node, rightYield_node]
    simp only [List.append_assoc]

end SkeletalContext

/-! ### Tree Series, Tree Languages, and One-Step Extensions -/

/-- A formal tree series over ranked alphabet `Ω` with coefficients in `K`. -/
abbrev TreeSeries (Ω : ℕ → Type u) (K : Type v) : Type (max u v) :=
  RankedTree Ω → K

/-- A tree language over ranked alphabet `Ω`. -/
abbrev TreeLanguage (Ω : ℕ → Type u) : Type u :=
  Set (RankedTree Ω)

/-- One-step tree extensions `Ω(T)` of a set of trees `T`: all trees `σ(t₁, ..., tₖ)` with
`σ ∈ Ω k` and every child `tᵢ ∈ T` (note that all leaves `leaf σ` for `σ ∈ Ω 0` belong to
`extTrees T` vacuously). -/
def extTrees {Ω : ℕ → Type u} (T : Set (RankedTree Ω)) : Set (RankedTree Ω) :=
  { t | ∃ (k : ℕ) (σ : Ω k) (children : Fin k → RankedTree Ω),
      t = RankedTree.node σ children ∧ ∀ i, children i ∈ T }

/-- Unfolding lemma for `extTrees`. -/
theorem extTrees_def {Ω : ℕ → Type u} (T : Set (RankedTree Ω)) :
    extTrees T =
      { t | ∃ (k : ℕ) (σ : Ω k) (children : Fin k → RankedTree Ω),
          t = RankedTree.node σ children ∧ ∀ i, children i ∈ T } := by rfl

/-- Membership characterization for `extTrees`. -/
theorem mem_extTrees_iff {Ω : ℕ → Type u} {T : Set (RankedTree Ω)} {t : RankedTree Ω} :
    t ∈ extTrees T ↔
      ∃ (k : ℕ) (σ : Ω k) (children : Fin k → RankedTree Ω),
        t = RankedTree.node σ children ∧ ∀ i, children i ∈ T := Iff.rfl

/-- One-step tree extensions `Ω(T, t₀)` containing a distinguished child `t₀`: trees in
`extTrees T` at least one of whose children equals `t₀`. -/
def extTreesWith {Ω : ℕ → Type u} (T : Set (RankedTree Ω)) (t₀ : RankedTree Ω) :
    Set (RankedTree Ω) :=
  { t | ∃ (k : ℕ) (σ : Ω (k + 1)) (children : Fin (k + 1) → RankedTree Ω),
      t = RankedTree.node σ children ∧ (∀ i, children i ∈ T) ∧ ∃ i, children i = t₀ }

/-- Unfolding lemma for `extTreesWith`. -/
theorem extTreesWith_def {Ω : ℕ → Type u} (T : Set (RankedTree Ω)) (t₀ : RankedTree Ω) :
    extTreesWith T t₀ =
      { t | ∃ (k : ℕ) (σ : Ω (k + 1)) (children : Fin (k + 1) → RankedTree Ω),
          t = RankedTree.node σ children ∧ (∀ i, children i ∈ T) ∧ ∃ i, children i = t₀ } := by rfl

/-- Membership characterization for `extTreesWith`. -/
theorem mem_extTreesWith_iff {Ω : ℕ → Type u} {T : Set (RankedTree Ω)}
    {t₀ t : RankedTree Ω} :
    t ∈ extTreesWith T t₀ ↔
      ∃ (k : ℕ) (σ : Ω (k + 1)) (children : Fin (k + 1) → RankedTree Ω),
        t = RankedTree.node σ children ∧ (∀ i, children i ∈ T) ∧ ∃ i, children i = t₀ := Iff.rfl

/-- One-step context extensions `Ω(T, ◇)`: single-level contexts all of whose non-hole children
belong to `T`. -/
def extContexts {Ω : ℕ → Type u} (T : Set (RankedTree Ω)) : Set (RankedContext Ω) :=
  { c | ∃ (k : ℕ) (σ : Ω (k + 1)) (pos : Fin (k + 1)) (others : Fin k → RankedTree Ω),
      c = RankedContext.single σ pos others ∧ ∀ i, others i ∈ T }

/-- Unfolding lemma for `extContexts`. -/
theorem extContexts_def {Ω : ℕ → Type u} (T : Set (RankedTree Ω)) :
    extContexts T =
      { c | ∃ (k : ℕ) (σ : Ω (k + 1)) (pos : Fin (k + 1)) (others : Fin k → RankedTree Ω),
          c = RankedContext.single σ pos others ∧ ∀ i, others i ∈ T } := by rfl

/-- Membership characterization for `extContexts`. -/
theorem mem_extContexts_iff {Ω : ℕ → Type u} {T : Set (RankedTree Ω)}
    {c : RankedContext Ω} :
    c ∈ extContexts T ↔
      ∃ (k : ℕ) (σ : Ω (k + 1)) (pos : Fin (k + 1)) (others : Fin k → RankedTree Ω),
        c = RankedContext.single σ pos others ∧ ∀ i, others i ∈ T := Iff.rfl

/-- Plugging a tree `t₀ ∈ T` into a context `c ∈ extContexts T` produces a tree in
`extTreesWith T t₀`. -/
theorem plug_mem_extTreesWith {Ω : ℕ → Type u} {T : Set (RankedTree Ω)} {c : RankedContext Ω}
    {t₀ : RankedTree Ω} (hc : c ∈ extContexts T) (ht₀ : t₀ ∈ T) :
    c.plug t₀ ∈ extTreesWith T t₀ := by
  rcases hc with ⟨k, σ, pos, others, rfl, hoth⟩
  refine ⟨k, σ, pos.insertNth t₀ others, rfl, ?_, ⟨pos, Fin.insertNth_apply_same _ _ _⟩⟩
  intro i
  refine Fin.succAboveCases pos ?_ ?_ i
  · simpa using ht₀
  · intro j
    simpa using hoth j

/-! ### Non-Degenerate Witness: Binary Leaf Alphabet -/

/-- A concrete ranked alphabet with one nullary symbol (`Ω 0 = PUnit`) and one binary symbol
(`Ω 2 = PUnit`), and no symbols of any other arity. -/
@[expose] def BinaryLeafAlphabet : ℕ → Type
  | 0 => PUnit
  | 2 => PUnit
  | _ => PEmpty

/-- `BinaryLeafAlphabet` has bounded rank `2`. -/
theorem isBoundedRank_binaryLeafAlphabet : IsBoundedRank BinaryLeafAlphabet 2 := by
  intro k hk
  match k with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | _ + 3 => exact ⟨fun x => x.elim⟩

/-- The leaf tree `a` over `BinaryLeafAlphabet`. -/
@[expose] def binaryLeaf : RankedTree BinaryLeafAlphabet :=
  RankedTree.leaf (Ω := BinaryLeafAlphabet) (PUnit.unit : BinaryLeafAlphabet 0)

/-- The binary node `b(t₁, t₂)` over `BinaryLeafAlphabet`. -/
@[expose] def binaryNode (t₁ t₂ : RankedTree BinaryLeafAlphabet) :
    RankedTree BinaryLeafAlphabet :=
  RankedTree.node (Ω := BinaryLeafAlphabet) (k := 2) (PUnit.unit : BinaryLeafAlphabet 2) ![t₁, t₂]

/-- Leaf count of `binaryLeaf` is `1`. -/
@[simp] theorem binaryLeaf_leafCount : binaryLeaf.leafCount = 1 := by rfl

/-- Leaf count of `binaryNode t₁ t₂` is the sum of its children's leaf counts. -/
@[simp] theorem binaryNode_leafCount (t₁ t₂ : RankedTree BinaryLeafAlphabet) :
    (binaryNode t₁ t₂).leafCount = t₁.leafCount + t₂.leafCount := by
  trans ∑ i : Fin 2, (![t₁, t₂] i).leafCount
  · rfl
  · simp [Fin.sum_univ_two]

/-- Size of `binaryLeaf` is `1`. -/
@[simp] theorem binaryLeaf_size : binaryLeaf.size = 1 := by rfl

/-- Size of `binaryNode t₁ t₂` is `1 + t₁.size + t₂.size`. -/
@[simp] theorem binaryNode_size (t₁ t₂ : RankedTree BinaryLeafAlphabet) :
    (binaryNode t₁ t₂).size = 1 + t₁.size + t₂.size := by
  trans 1 + ∑ i : Fin 2, (![t₁, t₂] i).size
  · rfl
  · simp [Fin.sum_univ_two, Nat.add_assoc]

/-- Height of `binaryLeaf` is `1`. -/
@[simp] theorem binaryLeaf_height : binaryLeaf.height = 1 := by rfl

/-- Height of `binaryNode t₁ t₂` is `1 + max t₁.height t₂.height`. -/
@[simp] theorem binaryNode_height (t₁ t₂ : RankedTree BinaryLeafAlphabet) :
    (binaryNode t₁ t₂).height = 1 + max t₁.height t₂.height := by
  trans 1 + (Finset.univ : Finset (Fin 2)).sup (fun i => (![t₁, t₂] i).height)
  · rfl
  · simp [Fin.univ_succ, Finset.sup_insert]

/-- The 3-leaf tree `b(b(a, a), a)` has `leafCount = 3`, `size = 5`, and `height = 3`. -/
theorem binaryNode_threeLeaves_stats :
    let t := binaryNode (binaryNode binaryLeaf binaryLeaf) binaryLeaf
    t.leafCount = 3 ∧ t.size = 5 ∧ t.height = 3 := by
  simp

end PaperLib.TreeAutomata

end
