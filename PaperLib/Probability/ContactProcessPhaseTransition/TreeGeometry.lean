module

public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Geometry, Automorphisms, Half-Tree Decomposition, and Horocycles on $\mathbb{T}^{k + 1}$

This module develops the structural graph theory of the $(k + 1)$-regular tree
`SimpleGraph.regularTreeBranchGraph k` and its rooted $k$-ary half-tree
`SimpleGraph.regularHalfTreeGraph k` needed for the Pemantle–Liggett–Stacey–Zhang
two-phase transition on regular trees.

## Main declarations
* `SimpleGraph.regularHalfTreeGraph`: the rooted $k$-ary half-tree on `List (Fin k)`, with
  self-embeddings `SimpleGraph.halfTreeSubtreeEmb`, branch embeddings
  `SimpleGraph.halfTreeToBranchEmb`, and the canonical single-edge-cut decomposition
  `SimpleGraph.halfTreeCompEmb` partitioning `regularTreeBranchGraph k` into two disjoint
  copies of `regularHalfTreeGraph k`.
* `SimpleGraph.treeRootPerm`, `SimpleGraph.treeFlipZero`, `SimpleGraph.treeCoordIso`:
  explicit automorphisms of `regularTreeBranchGraph k` establishing vertex transitivity,
  distance transitivity (`SimpleGraph.exists_iso_map_pair_of_dist_eq`), and geodesic-endpoint
  swap (`SimpleGraph.exists_iso_swap_pair`).
* `SimpleGraph.treeClosedBall`, `SimpleGraph.treeTube`: finite metric balls and symmetric
  geodesic tubes preserved by tree automorphisms.
* `SimpleGraph.halfTreeFreeVertices`, `SimpleGraph.card_le_two_mul_card_halfTreeFreeVertices`,
  `SimpleGraph.exists_disjoint_freeChild_subtrees`: the Tree Handshake Lemma on
  `regularHalfTreeGraph k` ($k \ge 2$).
* `SimpleGraph.treeHorHeight`, `SimpleGraph.treeHorParent`, `SimpleGraph.treeHorChild`:
  Busemann horocycle height and directed parent/child structure on `RegularTreeBranch k`
  ($k \ge 1$) used for directed-edge telescoping drift certificates.
-/

@[expose] public section

namespace SimpleGraph

/-! ### The rooted $k$-ary half-tree `regularHalfTreeGraph` -/

section RegularHalfTree

/-- The rooted $k$-ary half-tree on `List (Fin k)` (stored head-first from vertex to root `[]`),
where two vertices are adjacent iff one is the `tail?` (parent) of the other. -/
def regularHalfTreeGraph (k : ℕ) : SimpleGraph (List (Fin k)) where
  Adj u v := v.tail? = some u ∨ u.tail? = some v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | nil => simp at h
    | cons c l =>
      rcases h with h | h <;>
      · simp only [List.tail?_cons, Option.some.injEq] at h
        have hlen := congrArg List.length h
        simp only [List.length_cons] at hlen
        omega⟩

/-- Definitional adjacency formula for `regularHalfTreeGraph k`. -/
theorem regularHalfTreeGraph_def (k : ℕ) :
    (regularHalfTreeGraph k).Adj = fun u v ↦ v.tail? = some u ∨ u.tail? = some v := rfl

/-- Two vertices in `regularHalfTreeGraph k` are adjacent iff one is `tail?` of the other. -/
@[simp, grind =]
theorem regularHalfTreeGraph_adj {k : ℕ} {u v : List (Fin k)} :
    (regularHalfTreeGraph k).Adj u v ↔ v.tail? = some u ∨ u.tail? = some v := Iff.rfl

/-- Decidable adjacency on `regularHalfTreeGraph k`. -/
instance instDecidableRelRegularHalfTreeGraphAdj (k : ℕ) :
    DecidableRel (regularHalfTreeGraph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v.tail? = some u ∨ u.tail? = some v))

/-- Explicit finite neighbor set of a vertex `u` in `regularHalfTreeGraph k`. -/
def regularHalfTreeNeighbors {k : ℕ} : List (Fin k) → Finset (List (Fin k))
  | [] => Finset.univ.image fun c : Fin k ↦ [c]
  | c₀ :: l => insert l (Finset.univ.image fun c : Fin k ↦ c :: c₀ :: l)

/-- Pattern-match unfolding of `regularHalfTreeNeighbors`. -/
theorem regularHalfTreeNeighbors_def {k : ℕ} (u : List (Fin k)) :
    regularHalfTreeNeighbors u = match u with
      | [] => Finset.univ.image fun c : Fin k ↦ [c]
      | c₀ :: l => insert l (Finset.univ.image fun c : Fin k ↦ c :: c₀ :: l) := by
  cases u <;> rfl

/-- Membership in `regularHalfTreeNeighbors u` is equivalent to adjacency in
`regularHalfTreeGraph k`. -/
@[simp, grind =]
theorem mem_regularHalfTreeNeighbors {k : ℕ} {u v : List (Fin k)} :
    v ∈ regularHalfTreeNeighbors u ↔ (regularHalfTreeGraph k).Adj u v := by
  cases u with
  | nil =>
    simp only [regularHalfTreeNeighbors, Finset.mem_image, Finset.mem_univ, true_and,
      regularHalfTreeGraph_adj, List.tail?_nil, reduceCtorEq, or_false]
    cases v with
    | nil => simp
    | cons c l =>
      simp only [List.cons.injEq, List.tail?_cons, Option.some.injEq]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨c, rfl, rfl⟩
  | cons c₀ l =>
    simp only [regularHalfTreeNeighbors, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and, regularHalfTreeGraph_adj, List.tail?_cons, Option.some.injEq]
    cases v with
    | nil =>
      simp only [List.tail?_nil, reduceCtorEq, false_or]
      constructor
      · rintro (h | ⟨c, h⟩)
        · exact h.symm
        · cases h
      · intro h
        exact Or.inl h.symm
    | cons c l' =>
      simp only [List.cons.injEq, List.tail?_cons, Option.some.injEq]
      constructor
      · rintro (h | ⟨c', rfl, rfl⟩)
        · exact Or.inr h.symm
        · exact Or.inl rfl
      · rintro (rfl | h)
        · exact Or.inr ⟨c, rfl, rfl⟩
        · exact Or.inl h.symm

/-- Local finiteness of `regularHalfTreeGraph k`. -/
instance instLocallyFiniteRegularHalfTreeGraph (k : ℕ) :
    (regularHalfTreeGraph k).LocallyFinite :=
  fun u ↦ Fintype.ofFinset (regularHalfTreeNeighbors u) fun _ ↦ mem_regularHalfTreeNeighbors

/-- Every vertex of `regularHalfTreeGraph k` has degree at most `k + 1`. -/
theorem degree_regularHalfTreeGraph_le (k : ℕ) (u : List (Fin k)) :
    (regularHalfTreeGraph k).degree u ≤ k + 1 := by
  rw [← (regularHalfTreeGraph k).card_neighborFinset_eq_degree]
  have heq : (regularHalfTreeGraph k).neighborFinset u = regularHalfTreeNeighbors u := by
    ext v
    rw [mem_neighborFinset, mem_regularHalfTreeNeighbors]
  rw [heq]
  cases u with
  | nil =>
    rw [regularHalfTreeNeighbors]
    exact (Finset.card_image_le.trans (by simp)).trans (Nat.le_succ k)
  | cons c₀ l =>
    rw [regularHalfTreeNeighbors]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans (by simp)) 1)

/-- `regularHalfTreeGraph k` is connected. -/
theorem connected_regularHalfTreeGraph (k : ℕ) : (regularHalfTreeGraph k).Connected := by
  have hreach : ∀ u : List (Fin k), (regularHalfTreeGraph k).Reachable [] u := by
    intro u
    induction u with
    | nil => exact Reachable.refl []
    | cons c l ih =>
      exact ih.trans (Adj.reachable (regularHalfTreeGraph_adj.mpr (Or.inl rfl)))
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- Induced subtree embedding of `regularHalfTreeGraph k` rooted at `w`, sending `l ↦ l ++ w`. -/
def halfTreeSubtreeEmb (k : ℕ) (w : List (Fin k)) :
    regularHalfTreeGraph k ↪g regularHalfTreeGraph k where
  toFun l := l ++ w
  inj' := fun _ _ h ↦ List.append_cancel_right h
  map_rel_iff' {u v} := by
    change (regularHalfTreeGraph k).Adj (u ++ w) (v ++ w) ↔ (regularHalfTreeGraph k).Adj u v
    have htail : ∀ a b : List (Fin k), (a ++ w).tail? = some (b ++ w) ↔ a.tail? = some b := by
      intro a b
      cases a with
      | nil =>
        simp only [List.nil_append, List.tail?_nil, reduceCtorEq, iff_false]
        cases w with
        | nil => simp
        | cons c w' =>
          simp only [List.tail?_cons, Option.some.injEq]
          intro h
          have hlen := congrArg List.length h
          simp only [List.length_append, List.length_cons] at hlen
          omega
      | cons c a' =>
        simp only [List.cons_append, List.tail?_cons, Option.some.injEq]
        exact ⟨List.append_cancel_right, fun h ↦ congrArg (· ++ w) h⟩
    simp only [regularHalfTreeGraph_adj, htail]

/-- Evaluation of `halfTreeSubtreeEmb k w`. -/
@[simp, grind =]
theorem halfTreeSubtreeEmb_apply (k : ℕ) (w l : List (Fin k)) :
    halfTreeSubtreeEmb k w l = l ++ w := rfl

/-- Membership in the range of `halfTreeSubtreeEmb k w` is equivalent to `w <:+ x`. -/
theorem mem_range_halfTreeSubtreeEmb_iff {k : ℕ} {w x : List (Fin k)} :
    x ∈ Set.range (halfTreeSubtreeEmb k w) ↔ w <:+ x := by
  simp only [Set.mem_range, halfTreeSubtreeEmb_apply, List.IsSuffix]

/-- Two half-tree subtrees at `w₁` and `w₂` are disjoint if neither is a suffix of the other. -/
theorem disjoint_range_halfTreeSubtreeEmb_of_not_suffix {k : ℕ} {w₁ w₂ : List (Fin k)}
    (h12 : ¬ w₁ <:+ w₂) (h21 : ¬ w₂ <:+ w₁) :
    Disjoint (Set.range (halfTreeSubtreeEmb k w₁)) (Set.range (halfTreeSubtreeEmb k w₂)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_range_halfTreeSubtreeEmb_iff] at hx₁ hx₂
  rcases List.suffix_or_suffix_of_suffix hx₁ hx₂ with h | h
  · exact h12 h
  · exact h21 h

/-- Induced embedding of `regularHalfTreeGraph k` as branch `j` of `regularTreeBranchGraph k`. -/
def halfTreeToBranchEmb (k : ℕ) (j : Fin (k + 1)) :
    regularHalfTreeGraph k ↪g regularTreeBranchGraph k where
  toFun l := RegularTreeBranch.branch j l
  inj' := fun _ _ h ↦ (RegularTreeBranch.branch.inj h).2
  map_rel_iff' {u v} := by
    change (regularTreeBranchGraph k).Adj (.branch j u) (.branch j v) ↔
      (regularHalfTreeGraph k).Adj u v
    have hpar : ∀ a b : List (Fin k),
        (RegularTreeBranch.branch j a).parent = some (.branch j b) ↔ a.tail? = some b := by
      intro a b
      cases a <;> simp
    simp only [regularTreeBranchGraph_adj, regularHalfTreeGraph_adj, hpar]

/-- Evaluation of `halfTreeToBranchEmb k j`. -/
@[simp, grind =]
theorem halfTreeToBranchEmb_apply (k : ℕ) (j : Fin (k + 1)) (l : List (Fin k)) :
    halfTreeToBranchEmb k j l = RegularTreeBranch.branch j l := rfl

/-- Append one step `c : Fin k` to a vertex in the complement of branch `0`, sending `base`
to `branch c.succ []` and `branch j l` to `branch j (c :: l)`. -/
def RegularTreeBranch.consChild {k : ℕ} (c : Fin k) :
    RegularTreeBranch k → RegularTreeBranch k
  | .base => .branch c.succ []
  | .branch j l => .branch j (c :: l)

/-- `consChild` on `base` produces `branch c.succ []`. -/
@[simp, grind =]
theorem RegularTreeBranch.consChild_base {k : ℕ} (c : Fin k) :
    (RegularTreeBranch.base (k := k)).consChild c = .branch c.succ [] := rfl

/-- `consChild` on `branch j l` produces `branch j (c :: l)`. -/
@[simp, grind =]
theorem RegularTreeBranch.consChild_branch {k : ℕ} (c : Fin k) (j : Fin (k + 1))
    (l : List (Fin k)) :
    (RegularTreeBranch.branch j l).consChild c = .branch j (c :: l) := rfl

/-- Taking `parent` after `consChild` recovers the original vertex. -/
@[simp, grind =]
theorem RegularTreeBranch.parent_consChild {k : ℕ} (c : Fin k) (v : RegularTreeBranch k) :
    (v.consChild c).parent = some v := by
  cases v <;> rfl

/-- `consChild` increases `depth` by $1$. -/
@[simp, grind =]
theorem RegularTreeBranch.depth_consChild {k : ℕ} (c : Fin k) (v : RegularTreeBranch k) :
    (v.consChild c).depth = v.depth + 1 := by
  cases v <;> simp

/-- Underlying vertex map of the complementary half-tree (everything outside branch `0`). -/
def halfTreeCompFun {k : ℕ} : List (Fin k) → RegularTreeBranch k
  | [] => .base
  | c :: l => (halfTreeCompFun l).consChild c

/-- `halfTreeCompFun []` is `RegularTreeBranch.base`. -/
@[simp, grind =]
theorem halfTreeCompFun_nil (k : ℕ) : halfTreeCompFun (k := k) [] = .base := rfl

/-- Recursive step for `halfTreeCompFun`. -/
@[simp, grind =]
theorem halfTreeCompFun_cons {k : ℕ} (c : Fin k) (l : List (Fin k)) :
    halfTreeCompFun (c :: l) = (halfTreeCompFun l).consChild c := rfl

/-- `halfTreeCompFun l` has depth `l.length`. -/
@[simp, grind =]
theorem depth_halfTreeCompFun {k : ℕ} (l : List (Fin k)) :
    (halfTreeCompFun l).depth = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]

/-- `halfTreeCompFun l` is never in branch `0`. -/
theorem halfTreeCompFun_ne_branch_zero {k : ℕ} (l : List (Fin k)) (r : List (Fin k)) :
    halfTreeCompFun l ≠ RegularTreeBranch.branch 0 r := by
  induction l generalizing r with
  | nil => simp
  | cons c l ih =>
    cases h : halfTreeCompFun l with
    | base =>
      simp only [halfTreeCompFun_cons, h, RegularTreeBranch.consChild_base, ne_eq,
        RegularTreeBranch.branch.injEq, not_and]
      intro h0
      exact absurd h0 (Fin.succ_ne_zero c)
    | branch j r' =>
      simp only [halfTreeCompFun_cons, h, RegularTreeBranch.consChild_branch, ne_eq,
        RegularTreeBranch.branch.injEq, not_and]
      intro h0 _
      exact ih r' (by rw [h, h0])

/-- Explicit formula for `halfTreeCompFun (l ++ [c])`. -/
theorem halfTreeCompFun_append_singleton {k : ℕ} (l : List (Fin k)) (c : Fin k) :
    halfTreeCompFun (l ++ [c]) = RegularTreeBranch.branch c.succ l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Injectivity of `halfTreeCompFun`. -/
theorem injective_halfTreeCompFun (k : ℕ) : Function.Injective (halfTreeCompFun (k := k)) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons c₂ l₂ =>
      have hd := congrArg RegularTreeBranch.depth h
      simp at hd
  | cons c₁ l₁ ih =>
    cases l₂ with
    | nil =>
      have hd := congrArg RegularTreeBranch.depth h
      simp at hd
    | cons c₂ l₂ =>
      have hpar := congrArg RegularTreeBranch.parent h
      simp only [halfTreeCompFun_cons, RegularTreeBranch.parent_consChild,
        Option.some.injEq] at hpar
      have hl : l₁ = l₂ := ih hpar
      subst hl
      simp only [halfTreeCompFun_cons] at h
      cases hval : halfTreeCompFun l₁ with
      | base =>
        rw [hval] at h
        simp only [RegularTreeBranch.consChild_base, RegularTreeBranch.branch.injEq] at h
        exact congrArg (· :: l₁) (Fin.succ_injective _ h.1)
      | branch j r =>
        rw [hval] at h
        simp only [RegularTreeBranch.consChild_branch, RegularTreeBranch.branch.injEq,
          List.cons.injEq] at h
        exact congrArg (· :: l₁) h.2.1

/-- Induced embedding of `regularHalfTreeGraph k` onto the complement of branch `0` in
`regularTreeBranchGraph k`, mapping `[] ↦ .base`. -/
def halfTreeCompEmb (k : ℕ) : regularHalfTreeGraph k ↪g regularTreeBranchGraph k where
  toFun := halfTreeCompFun
  inj' := injective_halfTreeCompFun k
  map_rel_iff' {u v} := by
    change (regularTreeBranchGraph k).Adj (halfTreeCompFun u) (halfTreeCompFun v) ↔
      (regularHalfTreeGraph k).Adj u v
    have hpar : ∀ a b : List (Fin k),
        (halfTreeCompFun a).parent = some (halfTreeCompFun b) ↔ a.tail? = some b := by
      intro a b
      cases a with
      | nil => simp
      | cons c a' =>
        simp only [halfTreeCompFun_cons, RegularTreeBranch.parent_consChild, Option.some.injEq,
          List.tail?_cons]
        exact (injective_halfTreeCompFun k).eq_iff
    simp only [regularTreeBranchGraph_adj, regularHalfTreeGraph_adj, hpar]

/-- Evaluation of `halfTreeCompEmb k`. -/
@[simp, grind =]
theorem halfTreeCompEmb_apply (k : ℕ) (l : List (Fin k)) :
    halfTreeCompEmb k l = halfTreeCompFun l := rfl

/-- Branch `0` and its complement are disjoint subsets of `RegularTreeBranch k`. -/
theorem disjoint_range_halfTreeToBranchEmb_zero_compEmb (k : ℕ) :
    Disjoint (Set.range (halfTreeToBranchEmb k 0)) (Set.range (halfTreeCompEmb k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨l₁, rfl⟩ ⟨l₂, h⟩
  exact halfTreeCompFun_ne_branch_zero l₂ l₁ h

/-- Branch `0` and its complement partition all vertices of `RegularTreeBranch k`. -/
theorem union_range_halfTreeToBranchEmb_zero_compEmb (k : ℕ) :
    Set.range (halfTreeToBranchEmb k 0) ∪ Set.range (halfTreeCompEmb k) = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_range, halfTreeToBranchEmb_apply, halfTreeCompEmb_apply,
    Set.mem_univ, iff_true]
  cases v with
  | base => exact Or.inr ⟨[], rfl⟩
  | branch j l =>
    refine Fin.cases (Or.inl ⟨l, rfl⟩) (fun c ↦ Or.inr ⟨l ++ [c], ?_⟩) j
    exact halfTreeCompFun_append_singleton l c

/-- The only edge between branch `0` and its complement is `{branch 0 [], base}`. -/
theorem eq_cut_edge_of_adj_branch_zero_comp {k : ℕ} {u v : RegularTreeBranch k}
    (hu : u ∈ Set.range (halfTreeToBranchEmb k 0)) (hv : v ∈ Set.range (halfTreeCompEmb k))
    (hadj : (regularTreeBranchGraph k).Adj u v) :
    u = RegularTreeBranch.branch 0 [] ∧ v = RegularTreeBranch.base := by
  rcases hu with ⟨l₁, rfl⟩
  rcases hv with ⟨l₂, rfl⟩
  simp only [halfTreeToBranchEmb_apply, halfTreeCompEmb_apply] at hadj ⊢
  rcases regularTreeBranchGraph_adj.mp hadj with hvpar | hupar
  · cases l₂ with
    | nil => simp at hvpar
    | cons c l₂' =>
      simp only [halfTreeCompFun_cons, RegularTreeBranch.parent_consChild,
        Option.some.injEq] at hvpar
      exact absurd hvpar (halfTreeCompFun_ne_branch_zero l₂' l₁)
  · cases l₁ with
    | nil =>
      simp only [RegularTreeBranch.parent_branch_nil, Option.some.injEq] at hupar
      exact ⟨rfl, hupar.symm⟩
    | cons c l₁' =>
      simp only [RegularTreeBranch.parent_branch_cons, Option.some.injEq] at hupar
      exact absurd hupar.symm (halfTreeCompFun_ne_branch_zero l₂ l₁')

end RegularHalfTree

/-! ### Automorphisms, distance transitivity, balls, and tubes on `regularTreeBranchGraph` -/

section TreeAutomorphisms

/-- Root-branch permutation automorphism of `regularTreeBranchGraph k`. -/
def treeRootPerm (k : ℕ) (σ : Equiv.Perm (Fin (k + 1))) :
    regularTreeBranchGraph k ≃g regularTreeBranchGraph k where
  toFun
    | .base => .base
    | .branch j l => .branch (σ j) l
  invFun
    | .base => .base
    | .branch j l => .branch (σ.symm j) l
  left_inv v := by cases v <;> simp
  right_inv v := by cases v <;> simp
  map_rel_iff' {u v} := by
    let f : RegularTreeBranch k → RegularTreeBranch k
      | .base => .base
      | .branch j l => .branch (σ j) l
    have hpar : ∀ a b : RegularTreeBranch k, (f a).parent = some (f b) ↔ a.parent = some b := by
      intro a b
      cases a with
      | base => cases b <;> simp [f]
      | branch j₁ l₁ =>
        cases l₁ with
        | nil => cases b <;> simp [f]
        | cons c₁ l₁' =>
          cases b with
          | base => simp [f]
          | branch j₂ l₂ => simp [f]
    change (regularTreeBranchGraph k).Adj (f u) (f v) ↔ (regularTreeBranchGraph k).Adj u v
    simp only [regularTreeBranchGraph_adj, hpar]

/-- `treeRootPerm` fixes `base`. -/
@[simp, grind =]
theorem treeRootPerm_base (k : ℕ) (σ : Equiv.Perm (Fin (k + 1))) :
    treeRootPerm k σ RegularTreeBranch.base = RegularTreeBranch.base := rfl

/-- `treeRootPerm` permutes the branch index of `branch j l`. -/
@[simp, grind =]
theorem treeRootPerm_branch (k : ℕ) (σ : Equiv.Perm (Fin (k + 1))) (j : Fin (k + 1))
    (l : List (Fin k)) :
    treeRootPerm k σ (RegularTreeBranch.branch j l) = RegularTreeBranch.branch (σ j) l := rfl

/-- Underlying involutive map swapping branch `0` and its complementary half-tree. -/
def treeFlipZeroFun {k : ℕ} : RegularTreeBranch k → RegularTreeBranch k
  | .base => .branch 0 []
  | .branch j l =>
    Fin.cases (halfTreeCompFun l) (fun c ↦ .branch 0 (l ++ [c])) j

/-- `treeFlipZeroFun` maps `base` to `branch 0 []`. -/
@[simp, grind =]
theorem treeFlipZeroFun_base (k : ℕ) :
    treeFlipZeroFun (k := k) RegularTreeBranch.base = RegularTreeBranch.branch 0 [] := rfl

/-- `treeFlipZeroFun` maps `branch 0 l` to `halfTreeCompFun l`. -/
@[simp, grind =]
theorem treeFlipZeroFun_branch_zero {k : ℕ} (l : List (Fin k)) :
    treeFlipZeroFun (RegularTreeBranch.branch 0 l) = halfTreeCompFun l := by
  simp [treeFlipZeroFun]

/-- `treeFlipZeroFun` maps `branch c.succ l` to `branch 0 (l ++ [c])`. -/
@[simp, grind =]
theorem treeFlipZeroFun_branch_succ {k : ℕ} (c : Fin k) (l : List (Fin k)) :
    treeFlipZeroFun (RegularTreeBranch.branch c.succ l) =
      RegularTreeBranch.branch 0 (l ++ [c]) := by
  simp [treeFlipZeroFun]

/-- `treeFlipZeroFun` maps `halfTreeCompFun l` to `branch 0 l`. -/
@[simp, grind =]
theorem treeFlipZeroFun_halfTreeCompFun {k : ℕ} (l : List (Fin k)) :
    treeFlipZeroFun (halfTreeCompFun l) = RegularTreeBranch.branch 0 l := by
  cases h : halfTreeCompFun l with
  | base =>
    have hl : l = [] := injective_halfTreeCompFun k (by rw [h]; rfl)
    subst hl; simp
  | branch j r =>
    revert h
    refine Fin.cases ?_ (fun c ↦ ?_) j
    · intro h
      exact absurd h (halfTreeCompFun_ne_branch_zero l r)
    · intro h
      have hl : l = r ++ [c] :=
        injective_halfTreeCompFun k (by rw [h, halfTreeCompFun_append_singleton])
      subst hl; simp

/-- `treeFlipZeroFun` is an involution. -/
@[simp, grind =]
theorem treeFlipZeroFun_involutive (k : ℕ) (v : RegularTreeBranch k) :
    treeFlipZeroFun (treeFlipZeroFun v) = v := by
  cases v with
  | base => simp
  | branch j l =>
    refine Fin.cases ?_ (fun c ↦ ?_) j
    · simp
    · simp [halfTreeCompFun_append_singleton]

/-- Involutive graph automorphism of `regularTreeBranchGraph k` swapping `base` and
`branch 0 []` by exchanging the two halves of the single-edge cut. -/
def treeFlipZero (k : ℕ) : regularTreeBranchGraph k ≃g regularTreeBranchGraph k where
  toFun := treeFlipZeroFun
  invFun := treeFlipZeroFun
  left_inv := treeFlipZeroFun_involutive k
  right_inv := treeFlipZeroFun_involutive k
  map_rel_iff' {u v} := by
    have hdir : ∀ a b : RegularTreeBranch k,
        (regularTreeBranchGraph k).Adj a b →
        (regularTreeBranchGraph k).Adj (treeFlipZeroFun a) (treeFlipZeroFun b) := by
      intro a b hab
      have hmem : ∀ x : RegularTreeBranch k,
          x ∈ Set.range (halfTreeToBranchEmb k 0) ∨ x ∈ Set.range (halfTreeCompEmb k) := by
        intro x
        have hx : x ∈ Set.range (halfTreeToBranchEmb k 0) ∪ Set.range (halfTreeCompEmb k) := by
          rw [union_range_halfTreeToBranchEmb_zero_compEmb]; trivial
        exact hx
      rcases hmem a with ⟨la, rfl⟩ | ⟨la, rfl⟩ <;> rcases hmem b with ⟨lb, rfl⟩ | ⟨lb, rfl⟩
      · simp only [halfTreeToBranchEmb_apply, treeFlipZeroFun_branch_zero] at hab ⊢
        have hhalf : (regularHalfTreeGraph k).Adj la lb :=
          (halfTreeToBranchEmb k 0).map_rel_iff.mp hab
        exact (halfTreeCompEmb k).map_rel_iff.mpr hhalf
      · obtain ⟨ha, hb⟩ := eq_cut_edge_of_adj_branch_zero_comp ⟨la, rfl⟩ ⟨lb, rfl⟩ hab
        rw [ha, hb]
        simp only [treeFlipZeroFun_branch_zero, halfTreeCompFun_nil, treeFlipZeroFun_base]
        exact regularTreeBranchGraph_adj.mpr (Or.inl rfl)
      · obtain ⟨hb, ha⟩ := eq_cut_edge_of_adj_branch_zero_comp ⟨lb, rfl⟩ ⟨la, rfl⟩ hab.symm
        rw [ha, hb]
        simp only [treeFlipZeroFun_branch_zero, halfTreeCompFun_nil, treeFlipZeroFun_base]
        exact regularTreeBranchGraph_adj.mpr (Or.inr rfl)
      · simp only [halfTreeCompEmb_apply, treeFlipZeroFun_halfTreeCompFun] at hab ⊢
        have hhalf : (regularHalfTreeGraph k).Adj la lb :=
          (halfTreeCompEmb k).map_rel_iff.mp hab
        exact (halfTreeToBranchEmb k 0).map_rel_iff.mpr hhalf
    change (regularTreeBranchGraph k).Adj (treeFlipZeroFun u) (treeFlipZeroFun v) ↔
      (regularTreeBranchGraph k).Adj u v
    refine ⟨fun h ↦ ?_, hdir u v⟩
    have h' := hdir _ _ h
    simpa only [treeFlipZeroFun_involutive] using h'

/-- `treeFlipZero` sends `base` to `branch 0 []`. -/
@[simp, grind =]
theorem treeFlipZero_base (k : ℕ) :
    treeFlipZero k RegularTreeBranch.base = RegularTreeBranch.branch 0 [] := rfl

/-- `treeFlipZero` sends `branch 0 l` to `halfTreeCompFun l`. -/
@[simp, grind =]
theorem treeFlipZero_branch_zero {k : ℕ} (l : List (Fin k)) :
    treeFlipZero k (RegularTreeBranch.branch 0 l) = halfTreeCompFun l :=
  treeFlipZeroFun_branch_zero l

/-- Coordinate-wise list permutation indexed by suffix length. -/
def listCoordPerm {k : ℕ} (σ : ℕ → Equiv.Perm (Fin k)) : List (Fin k) → List (Fin k)
  | [] => []
  | c :: l => σ l.length c :: listCoordPerm σ l

/-- `listCoordPerm` preserves `[]`. -/
@[simp, grind =]
theorem listCoordPerm_nil {k : ℕ} (σ : ℕ → Equiv.Perm (Fin k)) :
    listCoordPerm σ [] = [] := rfl

/-- Recursive step of `listCoordPerm`. -/
@[simp, grind =]
theorem listCoordPerm_cons {k : ℕ} (σ : ℕ → Equiv.Perm (Fin k)) (c : Fin k) (l : List (Fin k)) :
    listCoordPerm σ (c :: l) = σ l.length c :: listCoordPerm σ l := rfl

/-- `listCoordPerm` preserves list length. -/
@[simp, grind =]
theorem length_listCoordPerm {k : ℕ} (σ : ℕ → Equiv.Perm (Fin k)) (l : List (Fin k)) :
    (listCoordPerm σ l).length = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]

/-- Applying `listCoordPerm` with inverse permutations cancels. -/
@[simp]
theorem listCoordPerm_symm_left {k : ℕ} (σ : ℕ → Equiv.Perm (Fin k)) (l : List (Fin k)) :
    listCoordPerm (fun n ↦ (σ n).symm) (listCoordPerm σ l) = l := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]

/-- Applying `listCoordPerm` after inverse permutations cancels. -/
@[simp]
theorem listCoordPerm_symm_right {k : ℕ} (σ : ℕ → Equiv.Perm (Fin k)) (l : List (Fin k)) :
    listCoordPerm σ (listCoordPerm (fun n ↦ (σ n).symm) l) = l := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]

/-- Root-fixing automorphism of `regularTreeBranchGraph k` permuting the root branch by `τ`
and each child coordinate at suffix length `n` by `σ n`. -/
def treeCoordIso (k : ℕ) (τ : Equiv.Perm (Fin (k + 1))) (σ : ℕ → Equiv.Perm (Fin k)) :
    regularTreeBranchGraph k ≃g regularTreeBranchGraph k where
  toFun
    | .base => .base
    | .branch j l => .branch (τ j) (listCoordPerm σ l)
  invFun
    | .base => .base
    | .branch j l => .branch (τ.symm j) (listCoordPerm (fun n ↦ (σ n).symm) l)
  left_inv v := by cases v <;> simp
  right_inv v := by cases v <;> simp
  map_rel_iff' {u v} := by
    let f : RegularTreeBranch k → RegularTreeBranch k
      | .base => .base
      | .branch j l => .branch (τ j) (listCoordPerm σ l)
    have hinj : Function.Injective (listCoordPerm σ) :=
      Function.LeftInverse.injective (listCoordPerm_symm_left σ)
    have hpar : ∀ a b : RegularTreeBranch k, (f a).parent = some (f b) ↔ a.parent = some b := by
      intro a b
      cases a with
      | base => cases b <;> simp [f]
      | branch j₁ l₁ =>
        cases l₁ with
        | nil => cases b <;> simp [f]
        | cons c₁ l₁' =>
          cases b with
          | base => simp [f]
          | branch j₂ l₂ => simp [f, hinj.eq_iff]
    change (regularTreeBranchGraph k).Adj (f u) (f v) ↔ (regularTreeBranchGraph k).Adj u v
    simp only [regularTreeBranchGraph_adj, hpar]

/-- `treeCoordIso` fixes `base`. -/
@[simp, grind =]
theorem treeCoordIso_base (k : ℕ) (τ : Equiv.Perm (Fin (k + 1))) (σ : ℕ → Equiv.Perm (Fin k)) :
    treeCoordIso k τ σ RegularTreeBranch.base = RegularTreeBranch.base := rfl

/-- `treeCoordIso` action on `branch j l`. -/
@[simp, grind =]
theorem treeCoordIso_branch (k : ℕ) (τ : Equiv.Perm (Fin (k + 1))) (σ : ℕ → Equiv.Perm (Fin k))
    (j : Fin (k + 1)) (l : List (Fin k)) :
    treeCoordIso k τ σ (RegularTreeBranch.branch j l) =
      RegularTreeBranch.branch (τ j) (listCoordPerm σ l) := rfl

/-- Canonical ray vertex at distance `n` from `base` along branch `0` and child `0`. -/
def treeRayVertex {k : ℕ} (hk : 1 ≤ k) : ℕ → RegularTreeBranch k
  | 0 => .base
  | n + 1 => .branch 0 (List.replicate n ⟨0, hk⟩)

/-- `treeRayVertex hk 0 = .base`. -/
@[simp, grind =]
theorem treeRayVertex_zero {k : ℕ} (hk : 1 ≤ k) :
    treeRayVertex hk 0 = RegularTreeBranch.base := rfl

/-- `treeRayVertex hk (n + 1) = .branch 0 (List.replicate n ⟨0, hk⟩)`. -/
@[simp, grind =]
theorem treeRayVertex_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    treeRayVertex hk (n + 1) = RegularTreeBranch.branch 0 (List.replicate n ⟨0, hk⟩) := rfl

/-- The depth of `treeRayVertex hk n` is `n`. -/
@[simp, grind =]
theorem depth_treeRayVertex {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (treeRayVertex hk n).depth = n := by
  cases n <;> simp

/-- Graph distance from `base` in `regularTreeBranchGraph k` equals `depth`. -/
theorem dist_base_regularTreeBranchGraph_eq_depth {k : ℕ} (v : RegularTreeBranch k) :
    (regularTreeBranchGraph k).dist RegularTreeBranch.base v = v.depth := by
  have hconn : (regularTreeBranchGraph k).Connected := connected_regularTreeGraph (k + 1)
  apply le_antisymm
  · cases v with
    | base => simp
    | branch j l =>
      induction l with
      | nil =>
        have hadj : (regularTreeBranchGraph k).Adj .base (.branch j []) :=
          regularTreeBranchGraph_adj.mpr (Or.inl rfl)
        exact ((regularTreeBranchGraph k).dist_eq_one_iff_adj.mpr hadj).le.trans (by simp)
      | cons c l ih =>
        have hadj : (regularTreeBranchGraph k).Adj (.branch j l) (.branch j (c :: l)) :=
          regularTreeBranchGraph_adj.mpr (Or.inl rfl)
        calc
          (regularTreeBranchGraph k).dist .base (.branch j (c :: l))
              ≤ (regularTreeBranchGraph k).dist .base (.branch j l) +
                (regularTreeBranchGraph k).dist (.branch j l) (.branch j (c :: l)) :=
            hconn.dist_triangle
          _ ≤ (RegularTreeBranch.branch j l).depth + 1 :=
            Nat.add_le_add ih ((regularTreeBranchGraph k).dist_eq_one_iff_adj.mpr hadj).le
          _ = (RegularTreeBranch.branch j (c :: l)).depth := by simp
  · have hreach : (regularTreeBranchGraph k).Reachable .base v := hconn .base v
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    rw [← hp]
    suffices ∀ {u w : RegularTreeBranch k} (q : (regularTreeBranchGraph k).Walk u w),
        w.depth ≤ u.depth + q.length by
      simpa using this p
    intro u w q
    induction q with
    | nil => simp
    | @cons x y z hxy q ih =>
      have hstep : y.depth ≤ x.depth + 1 := by
        rcases regularTreeBranchGraph_adj.mp hxy with hpar | hpar
        · have hd := RegularTreeBranch.depth_of_parent_eq_some hpar; omega
        · have hd := RegularTreeBranch.depth_of_parent_eq_some hpar; omega
      simp only [Walk.length_cons]
      omega

/-- Vertex transitivity of `regularTreeBranchGraph k`: every vertex can be mapped to `base`. -/
theorem exists_iso_map_eq_base {k : ℕ} (u : RegularTreeBranch k) :
    ∃ φ : regularTreeBranchGraph k ≃g regularTreeBranchGraph k, φ u = RegularTreeBranch.base := by
  suffices ∀ n : ℕ, ∀ v : RegularTreeBranch k, v.depth = n →
      ∃ φ : regularTreeBranchGraph k ≃g regularTreeBranchGraph k, φ v = .base from
    this u.depth u rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    cases v with
    | base => exact ⟨Iso.refl, rfl⟩
    | branch j l => simp at hv
  | succ n ih =>
    intro v hv
    cases v with
    | base => simp at hv
    | branch j l =>
      let φ₁ := treeRootPerm k (Equiv.swap j 0)
      let φ₂ := treeFlipZero k
      have hstep : (φ₁.trans φ₂) (.branch j l) = halfTreeCompFun l := by
        simp [φ₁, φ₂]
      have hdepth : (halfTreeCompFun l).depth = n := by
        simp only [depth_halfTreeCompFun]
        simp only [RegularTreeBranch.depth_branch] at hv
        omega
      obtain ⟨ψ, hψ⟩ := ih (halfTreeCompFun l) hdepth
      refine ⟨(φ₁.trans φ₂).trans ψ, ?_⟩
      change ψ ((φ₁.trans φ₂) (.branch j l)) = .base
      rw [hstep, hψ]

/-- Every vertex of depth `n` can be sent to `treeRayVertex hk n` by an automorphism fixing
`base`. -/
theorem exists_iso_fix_base_map_ray {k : ℕ} (hk : 1 ≤ k) (v : RegularTreeBranch k) :
    ∃ φ : regularTreeBranchGraph k ≃g regularTreeBranchGraph k,
      φ RegularTreeBranch.base = RegularTreeBranch.base ∧
      φ v = treeRayVertex hk v.depth := by
  cases v with
  | base => exact ⟨Iso.refl, rfl, rfl⟩
  | branch j l =>
    let z₀ : Fin k := ⟨0, hk⟩
    have hlist : ∀ r : List (Fin k), ∃ σ : ℕ → Equiv.Perm (Fin k),
        listCoordPerm σ r = List.replicate r.length z₀ := by
      intro r
      induction r with
      | nil => exact ⟨fun _ ↦ Equiv.refl _, rfl⟩
      | cons c r' ih =>
        obtain ⟨σ, hσ⟩ := ih
        refine ⟨fun m ↦ if m = r'.length then Equiv.swap c z₀ else σ m, ?_⟩
        have hagree : ∀ t : List (Fin k), t.length ≤ r'.length →
            listCoordPerm (fun m ↦ if m = r'.length then Equiv.swap c z₀ else σ m) t =
              listCoordPerm σ t := by
          intro t ht
          induction t with
          | nil => rfl
          | cons a t' iht =>
            have hlt : t'.length ≠ r'.length := by simp at ht; omega
            simp only [listCoordPerm_cons, hlt, ↓reduceIte]
            exact congrArg (σ t'.length a :: ·) (iht (by simp at ht; omega))
        simp only [listCoordPerm_cons, ↓reduceIte, Equiv.swap_apply_left, hagree r' le_rfl, hσ,
          List.length_cons, List.replicate_succ]
    obtain ⟨σ, hσ⟩ := hlist l
    refine ⟨treeCoordIso k (Equiv.swap j 0) σ, rfl, ?_⟩
    simp [hσ, z₀]

/-- Distance-based canonical positioning: any pair `(u, v)` can be mapped to
`(base, treeRayVertex hk (dist u v))`. -/
theorem exists_iso_map_base_and_ray {k : ℕ} (hk : 1 ≤ k) (u v : RegularTreeBranch k) :
    ∃ φ : regularTreeBranchGraph k ≃g regularTreeBranchGraph k,
      φ u = RegularTreeBranch.base ∧
      φ v = treeRayVertex hk ((regularTreeBranchGraph k).dist u v) := by
  obtain ⟨φ₁, hφ₁⟩ := exists_iso_map_eq_base u
  obtain ⟨φ₂, hφ₂_base, hφ₂_v⟩ := exists_iso_fix_base_map_ray hk (φ₁ v)
  refine ⟨φ₁.trans φ₂, ?_, ?_⟩
  · change φ₂ (φ₁ u) = .base
    rw [hφ₁, hφ₂_base]
  · change φ₂ (φ₁ v) = _
    rw [hφ₂_v, ← dist_base_regularTreeBranchGraph_eq_depth, ← hφ₁, φ₁.dist_eq]

/-- Two-point (distance) transitivity of `regularTreeBranchGraph k` ($k \ge 1$). -/
theorem exists_iso_map_pair_of_dist_eq {k : ℕ} (hk : 1 ≤ k)
    {u₁ v₁ u₂ v₂ : RegularTreeBranch k}
    (hdist : (regularTreeBranchGraph k).dist u₁ v₁ = (regularTreeBranchGraph k).dist u₂ v₂) :
    ∃ φ : regularTreeBranchGraph k ≃g regularTreeBranchGraph k,
      φ u₁ = u₂ ∧ φ v₁ = v₂ := by
  obtain ⟨φ₁, h1u, h1v⟩ := exists_iso_map_base_and_ray hk u₁ v₁
  obtain ⟨φ₂, h2u, h2v⟩ := exists_iso_map_base_and_ray hk u₂ v₂
  refine ⟨φ₁.trans φ₂.symm, ?_, ?_⟩
  · change φ₂.symm (φ₁ u₁) = u₂
    rw [h1u, ← h2u, RelIso.symm_apply_apply]
  · change φ₂.symm (φ₁ v₁) = v₂
    rw [h1v, hdist, ← h2v, RelIso.symm_apply_apply]

/-- Geodesic-endpoint swap automorphism on `regularTreeBranchGraph k` ($k \ge 1$). -/
theorem exists_iso_swap_pair {k : ℕ} (hk : 1 ≤ k) (u v : RegularTreeBranch k) :
    ∃ φ : regularTreeBranchGraph k ≃g regularTreeBranchGraph k, φ u = v ∧ φ v = u :=
  exists_iso_map_pair_of_dist_eq hk (regularTreeBranchGraph k).dist_comm

/-- Finite closed metric ball of radius `R` around `u` in `regularTreeBranchGraph k`, built
recursively by iterating `neighborFinset`. -/
def treeClosedBall (k : ℕ) (u : RegularTreeBranch k) : ℕ → Finset (RegularTreeBranch k)
  | 0 => {u}
  | R + 1 =>
    let prev := treeClosedBall k u R
    prev ∪ prev.biUnion (fun x ↦ (regularTreeBranchGraph k).neighborFinset x)

/-- `treeClosedBall k u 0 = {u}`. -/
@[simp, grind =]
theorem treeClosedBall_zero (k : ℕ) (u : RegularTreeBranch k) :
    treeClosedBall k u 0 = {u} := rfl

/-- Membership in `treeClosedBall k u R` is equivalent to `dist u v ≤ R`. -/
@[simp]
theorem mem_treeClosedBall_iff {k : ℕ} {u v : RegularTreeBranch k} {R : ℕ} :
    v ∈ treeClosedBall k u R ↔ (regularTreeBranchGraph k).dist u v ≤ R := by
  have hconn : (regularTreeBranchGraph k).Connected := connected_regularTreeGraph (k + 1)
  induction R generalizing v with
  | zero =>
    simp only [treeClosedBall_zero, Finset.mem_singleton, Nat.le_zero]
    rw [eq_comm, hconn.dist_eq_zero_iff]
  | succ R ih =>
    simp only [treeClosedBall, Finset.mem_union, Finset.mem_biUnion, mem_neighborFinset, ih]
    constructor
    · rintro (h | ⟨x, hx, hxv⟩)
      · exact h.trans (Nat.le_succ R)
      · exact hconn.dist_triangle.trans
          (Nat.add_le_add hx ((regularTreeBranchGraph k).dist_eq_one_iff_adj.mpr hxv).le)
    · intro hle
      by_cases hR : (regularTreeBranchGraph k).dist u v ≤ R
      · exact Or.inl hR
      · right
        have heq : (regularTreeBranchGraph k).dist u v = R + 1 := by omega
        obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
        rw [heq] at hp
        have hne : ¬ p.Nil := by
          intro hnil
          rw [Walk.length_eq_zero_iff.mpr hnil] at hp
          omega
        let q := p.dropLast
        refine ⟨p.penultimate, ?_, p.adj_penultimate hne⟩
        have hlen : q.length = R := by
          change p.dropLast.length = R
          rw [Walk.length_dropLast, hp]
          omega
        exact ((regularTreeBranchGraph k).dist_le q).trans hlen.le

/-- Symmetric finite geodesic tube of radius `R` around the geodesic `[u, v]`:
`{x | dist u x + dist x v ≤ dist u v + 2 * R}`. -/
noncomputable def treeTube (k : ℕ) (u v : RegularTreeBranch k) (R : ℕ) :
    Finset (RegularTreeBranch k) :=
  (treeClosedBall k u ((regularTreeBranchGraph k).dist u v + 2 * R)).filter fun x ↦
    (regularTreeBranchGraph k).dist u x + (regularTreeBranchGraph k).dist x v ≤
      (regularTreeBranchGraph k).dist u v + 2 * R

/-- Membership characterization of `treeTube`. -/
@[simp]
theorem mem_treeTube_iff {k : ℕ} {u v x : RegularTreeBranch k} {R : ℕ} :
    x ∈ treeTube k u v R ↔
      (regularTreeBranchGraph k).dist u x + (regularTreeBranchGraph k).dist x v ≤
        (regularTreeBranchGraph k).dist u v + 2 * R := by
  simp only [treeTube, Finset.mem_filter, mem_treeClosedBall_iff, and_iff_right_iff_imp]
  intro h
  omega

/-- `treeTube` is symmetric in `u` and `v`. -/
theorem treeTube_comm (k : ℕ) (u v : RegularTreeBranch k) (R : ℕ) :
    treeTube k u v R = treeTube k v u R := by
  ext x
  simp only [mem_treeTube_iff]
  rw [(regularTreeBranchGraph k).dist_comm (u := u) (v := x),
    (regularTreeBranchGraph k).dist_comm (u := x) (v := v),
    (regularTreeBranchGraph k).dist_comm (u := u) (v := v), add_comm]

/-- Tree automorphisms preserve `treeTube`. -/
theorem map_treeTube (k : ℕ) (φ : regularTreeBranchGraph k ≃g regularTreeBranchGraph k)
    (u v : RegularTreeBranch k) (R : ℕ) :
    (treeTube k u v R).image φ = treeTube k (φ u) (φ v) R := by
  ext y
  simp only [Finset.mem_image, mem_treeTube_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [φ.dist_eq] using hx
  · intro hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    have h1 : (regularTreeBranchGraph k).dist u (φ.symm y) =
        (regularTreeBranchGraph k).dist (φ u) y := by
      rw [← φ.dist_eq, φ.apply_symm_apply]
    have h2 : (regularTreeBranchGraph k).dist (φ.symm y) v =
        (regularTreeBranchGraph k).dist y (φ v) := by
      rw [← φ.dist_eq, φ.apply_symm_apply]
    rw [h1, h2, ← φ.dist_eq (u := u) (v := v)]
    exact hy

end TreeAutomorphisms

/-! ### The Tree Handshake Lemma on `regularHalfTreeGraph k` ($k \ge 2$) -/

section TreeHandshake

/-- Vertices `v ∈ A` in `regularHalfTreeGraph k` having at least one child `c :: v` whose
entire half-tree subtree is disjoint from `A`. -/
def halfTreeFreeVertices {k : ℕ} (A : Finset (List (Fin k))) : Finset (List (Fin k)) :=
  A.filter fun v ↦ ∃ c : Fin k, ∀ u ∈ A, ¬ (c :: v) <:+ u

/-- Membership in `halfTreeFreeVertices A`. -/
@[simp]
theorem mem_halfTreeFreeVertices_iff {k : ℕ} {A : Finset (List (Fin k))} {v : List (Fin k)} :
    v ∈ halfTreeFreeVertices A ↔ v ∈ A ∧ ∃ c : Fin k, ∀ u ∈ A, ¬ (c :: v) <:+ u := by
  simp [halfTreeFreeVertices]

/-- **Tree Handshake Lemma**: for every $k \ge 2$ and finite subset $A$ of `regularHalfTreeGraph k`,
at least half of the vertices of $A$ have a free child subtree disjoint from $A$:
$|A| \le 2 \cdot |\mathrm{halfTreeFreeVertices}(A)|$. -/
theorem card_le_two_mul_card_halfTreeFreeVertices {k : ℕ} (hk : 2 ≤ k)
    (A : Finset (List (Fin k))) :
    A.card ≤ 2 * (halfTreeFreeVertices A).card := by
  by_cases hA : A.Nonempty
  · let T : Finset (List (Fin k)) := A.biUnion fun u ↦ u.tails.toFinset
    have hmemT : ∀ x : List (Fin k), x ∈ T ↔ ∃ u ∈ A, x <:+ u := by
      intro x
      simp only [T, Finset.mem_biUnion, List.mem_toFinset, List.mem_tails]
    have hnilT : ([] : List (Fin k)) ∈ T := by
      rcases hA with ⟨u, hu⟩
      exact (hmemT []).mpr ⟨u, hu, List.nil_suffix⟩
    let ch : List (Fin k) → Finset (Fin k) := fun x ↦ Finset.univ.filter fun c ↦ c :: x ∈ T
    have hsum_ch : ∑ x ∈ T, (ch x).card = (T.erase []).card := by
      have hbi : T.biUnion (fun x ↦ (ch x).image (· :: x)) = T.erase [] := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_erase, ch]
        cases y with
        | nil => simp
        | cons c l =>
          constructor
          · rintro ⟨x, _, c', hc'T, heq⟩
            injection heq with hc hl
            subst hc; subst hl
            exact ⟨List.cons_ne_nil _ _, hc'T⟩
          · rintro ⟨_, hclT⟩
            obtain ⟨u, hu, hsuf⟩ := (hmemT (c :: l)).mp hclT
            have hlT : l ∈ T := (hmemT l).mpr ⟨u, hu, (List.suffix_cons c l).trans hsuf⟩
            exact ⟨l, hlT, c, hclT, rfl⟩
      have hdisj : Set.PairwiseDisjoint (T : Set (List (Fin k)))
          (fun x ↦ (ch x).image (· :: x)) := by
        intro x₁ _ x₂ _ hne
        change Disjoint ((ch x₁).image (· :: x₁)) ((ch x₂).image (· :: x₂))
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        simp only [Finset.mem_image] at hy₁ hy₂
        rcases hy₁ with ⟨c₁, _, rfl⟩
        rcases hy₂ with ⟨c₂, _, heq⟩
        injection heq with _ hx
        exact hne hx.symm
      rw [← hbi, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact (Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1)).symm
    let L : Finset (List (Fin k)) := T.filter fun x ↦ (ch x).card = 0
    let M : Finset (List (Fin k)) := T.filter fun x ↦ (ch x).card = 1
    let B : Finset (List (Fin k)) := T.filter fun x ↦ 2 ≤ (ch x).card
    have hT_card : T.card = L.card + M.card + B.card := by
      have hLM : Disjoint L M := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
      have hLMB : Disjoint (L ∪ M) B := by
        rw [Finset.disjoint_left]
        intro x hx hxB
        simp only [Finset.mem_union, Finset.mem_filter, L, M, B] at hx hxB
        omega
      have hunion : T = (L ∪ M) ∪ B := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, L, M, B]
        constructor
        · intro hx
          rcases Nat.lt_or_ge (ch x).card 2 with hlt | hge
          · left
            rcases Nat.eq_zero_or_pos (ch x).card with h0 | hpos
            · exact Or.inl ⟨hx, h0⟩
            · exact Or.inr ⟨hx, by omega⟩
          · exact Or.inr ⟨hx, hge⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      rw [hunion, Finset.card_union_of_disjoint hLMB, Finset.card_union_of_disjoint hLM]
    have hsum_ge : M.card + 2 * B.card ≤ (T.erase []).card := by
      rw [← hsum_ch]
      have hdisjMB : Disjoint M B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hsub : M ∪ B ⊆ T :=
        Finset.union_subset (Finset.filter_subset _ T) (Finset.filter_subset _ T)
      calc
        M.card + 2 * B.card
            = ∑ _x ∈ M, 1 + ∑ _x ∈ B, 2 := by simp [mul_comm]
        _ ≤ ∑ x ∈ M, (ch x).card + ∑ x ∈ B, (ch x).card := by
            refine Nat.add_le_add ?_ ?_
            · exact Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.ge
            · exact Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ = ∑ x ∈ M ∪ B, (ch x).card := (Finset.sum_union hdisjMB).symm
        _ ≤ ∑ x ∈ T, (ch x).card :=
            Finset.sum_le_sum_of_subset hsub
    have hB_le_L : B.card ≤ L.card := by
      have herase : (T.erase []).card + 1 = T.card := Finset.card_erase_add_one hnilT
      omega
    have hL_sub_F : L ⊆ halfTreeFreeVertices A := by
      intro x hxL
      obtain ⟨hxT, hch0⟩ := Finset.mem_filter.mp hxL
      obtain ⟨u, huA, hsuf⟩ := (hmemT x).mp hxT
      have hxu : x = u := by
        rcases hsuf with ⟨p, hp⟩
        cases p with
        | nil => simpa using hp
        | cons a p' =>
          obtain ⟨q, c, hq⟩ : ∃ q c, a :: p' = q ++ [c] := by
            have hne' : a :: p' ≠ [] := List.cons_ne_nil a p'
            exact ⟨(a :: p').dropLast, (a :: p').getLast hne',
              (List.dropLast_append_getLast hne').symm⟩
          have hcT : c :: x ∈ T := by
            refine (hmemT (c :: x)).mpr ⟨u, huA, ⟨q, ?_⟩⟩
            calc
              q ++ c :: x = (q ++ [c]) ++ x := by simp [List.append_assoc]
              _ = (a :: p') ++ x := by rw [← hq]
              _ = u := hp
          have hpos : 0 < (ch x).card :=
            Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcT⟩⟩
          omega
      subst hxu
      refine mem_halfTreeFreeVertices_iff.mpr ⟨huA, ⟨0, by omega⟩, fun w hw hs ↦ ?_⟩
      have hcT : (⟨0, by omega⟩ : Fin k) :: x ∈ T := (hmemT _).mpr ⟨w, hw, hs⟩
      have hpos : 0 < (ch x).card :=
        Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcT⟩⟩
      omega
    have hN_sub_B : A \ halfTreeFreeVertices A ⊆ B := by
      intro x hx
      obtain ⟨hxA, hxnotF⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_filter.mpr ⟨(hmemT x).mpr ⟨x, hxA, List.suffix_refl x⟩, ?_⟩
      have hall : ch x = Finset.univ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, ch]
        by_contra hnot
        exact hxnotF (mem_halfTreeFreeVertices_iff.mpr ⟨hxA, c, fun u hu hs ↦
          hnot ((hmemT _).mpr ⟨u, hu, hs⟩)⟩)
      rw [hall, Finset.card_univ, Fintype.card_fin]
      exact hk
    have hN_le_F : (A \ halfTreeFreeVertices A).card ≤ (halfTreeFreeVertices A).card :=
      (Finset.card_le_card hN_sub_B).trans (hB_le_L.trans (Finset.card_le_card hL_sub_F))
    have hF_sub : halfTreeFreeVertices A ⊆ A := Finset.filter_subset _ A
    have hsplit : (A \ halfTreeFreeVertices A).card + (halfTreeFreeVertices A).card = A.card :=
      Finset.card_sdiff_add_card_eq_card hF_sub
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

/-- Every vertex in `halfTreeFreeVertices A` has a chosen child `ch v :: v` whose half-tree
subtrees are disjoint from `A` and pairwise disjoint across `halfTreeFreeVertices A`. -/
theorem exists_disjoint_freeChild_subtrees {k : ℕ} (hk : 1 ≤ k) (A : Finset (List (Fin k))) :
    ∃ ch : List (Fin k) → Fin k,
      (∀ v ∈ halfTreeFreeVertices A,
        Disjoint (A : Set (List (Fin k)))
          (Set.range (halfTreeSubtreeEmb k (ch v :: v)))) ∧
      Set.PairwiseDisjoint (halfTreeFreeVertices A : Set (List (Fin k)))
        (fun v ↦ Set.range (halfTreeSubtreeEmb k (ch v :: v))) := by
  let c₀ : Fin k := ⟨0, hk⟩
  let ch : List (Fin k) → Fin k := fun v ↦
    if h : ∃ c : Fin k, ∀ u ∈ A, ¬ (c :: v) <:+ u then Classical.choose h else c₀
  have hch : ∀ v ∈ halfTreeFreeVertices A, ∀ u ∈ A, ¬ (ch v :: v) <:+ u := by
    intro v hv
    have hex : ∃ c : Fin k, ∀ u ∈ A, ¬ (c :: v) <:+ u := (mem_halfTreeFreeVertices_iff.mp hv).2
    simpa only [ch, hex, ↓reduceDIte] using Classical.choose_spec hex
  refine ⟨ch, ?_, ?_⟩
  · intro v hv
    rw [Set.disjoint_left]
    intro u huA huR
    rw [Finset.mem_coe] at huA
    rw [mem_range_halfTreeSubtreeEmb_iff] at huR
    exact hch v hv u huA huR
  · intro v₁ hv₁ v₂ hv₂ hne
    rw [Finset.mem_coe] at hv₁ hv₂
    refine disjoint_range_halfTreeSubtreeEmb_of_not_suffix ?_ ?_
    · intro hs
      rcases hs with ⟨p, hp⟩
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hp
        exact hne hp.2
      | cons a p' =>
        have htail := congrArg List.tail hp
        simp only [List.cons_append, List.tail_cons] at htail
        exact hch v₁ hv₁ v₂ (mem_halfTreeFreeVertices_iff.mp hv₂).1 ⟨p', htail⟩
    · intro hs
      rcases hs with ⟨p, hp⟩
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hp
        exact hne hp.2.symm
      | cons a p' =>
        have htail := congrArg List.tail hp
        simp only [List.cons_append, List.tail_cons] at htail
        exact hch v₂ hv₂ v₁ (mem_halfTreeFreeVertices_iff.mp hv₁).1 ⟨p', htail⟩

end TreeHandshake

/-! ### Horocycle height, parent, and children on `RegularTreeBranch k` ($k \ge 1$) -/

section Horocycle

/-- Number of trailing `0`-valued entries at the tail (root end) of `l : List (Fin k)`. -/
def listTrailingZeros {k : ℕ} : List (Fin k) → ℕ
  | [] => 0
  | c :: l =>
    let tz := listTrailingZeros l
    if tz = l.length ∧ c.val = 0 then tz + 1 else tz

/-- `listTrailingZeros [] = 0`. -/
@[simp, grind =]
theorem listTrailingZeros_nil (k : ℕ) : listTrailingZeros (k := k) [] = 0 := rfl

/-- Recursive step for `listTrailingZeros`. -/
@[simp]
theorem listTrailingZeros_cons {k : ℕ} (c : Fin k) (l : List (Fin k)) :
    listTrailingZeros (c :: l) =
      if listTrailingZeros l = l.length ∧ c.val = 0
      then listTrailingZeros l + 1
      else listTrailingZeros l := rfl

/-- `listTrailingZeros l ≤ l.length`. -/
theorem listTrailingZeros_le_length {k : ℕ} (l : List (Fin k)) :
    listTrailingZeros l ≤ l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [listTrailingZeros_cons, List.length_cons]
    split_ifs <;> omega

/-- `listTrailingZeros (c :: l) = (c :: l).length` iff `listTrailingZeros l = l.length`
and `c.val = 0`. -/
theorem listTrailingZeros_cons_eq_length_iff {k : ℕ} (c : Fin k) (l : List (Fin k)) :
    listTrailingZeros (c :: l) = (c :: l).length ↔
      listTrailingZeros l = l.length ∧ c.val = 0 := by
  have hle := listTrailingZeros_le_length l
  simp only [listTrailingZeros_cons, List.length_cons]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ by omega⟩
  · exact ⟨fun heq ↦ by omega, fun h' ↦ absurd h' h⟩

/-- Horocycle (Busemann) height $\ell : \mathbb{T}^{k + 1} \to \mathbb{Z}$ oriented away from
the canonical ray `0, 0, ...` in branch `0`, so `treeHorHeight base = 0`, every vertex has a
unique horocycle parent at height $\ell - 1$, and $k$ horocycle children at height $\ell + 1$. -/
def treeHorHeight {k : ℕ} : RegularTreeBranch k → ℤ
  | .base => 0
  | .branch j l =>
    if j.val = 0 then (l.length : ℤ) - 2 * (listTrailingZeros l : ℤ) - 1
    else (l.length : ℤ) + 1

/-- `treeHorHeight .base = 0`. -/
@[simp, grind =]
theorem treeHorHeight_base (k : ℕ) :
    treeHorHeight (RegularTreeBranch.base (k := k)) = 0 := rfl

/-- `treeHorHeight` on branch `0`. -/
@[simp]
theorem treeHorHeight_branch_zero {k : ℕ} (l : List (Fin k)) :
    treeHorHeight (RegularTreeBranch.branch 0 l) =
      (l.length : ℤ) - 2 * (listTrailingZeros l : ℤ) - 1 := by
  simp [treeHorHeight]

/-- `treeHorHeight` on a branch `j ≠ 0`. -/
@[simp]
theorem treeHorHeight_branch_ne_zero {k : ℕ} {j : Fin (k + 1)} (hj : j ≠ 0) (l : List (Fin k)) :
    treeHorHeight (RegularTreeBranch.branch j l) = (l.length : ℤ) + 1 := by
  have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
  simp [treeHorHeight, hne]

/-- Unique horocycle parent of a vertex in `RegularTreeBranch k` ($k \ge 1$), always at
horocycle height $\ell(x) - 1$. -/
def treeHorParent {k : ℕ} (hk : 1 ≤ k) : RegularTreeBranch k → RegularTreeBranch k
  | .base => .branch 0 []
  | .branch j l =>
    if j.val = 0 then
      if listTrailingZeros l = l.length then .branch 0 (⟨0, hk⟩ :: l)
      else match l with
        | [] => .branch 0 [⟨0, hk⟩]
        | _ :: l' => .branch 0 l'
    else match l with
      | [] => .base
      | _ :: l' => .branch j l'

/-- The $k$ horocycle children of a vertex in `RegularTreeBranch k`, always at horocycle height
$\ell(x) + 1$. -/
def treeHorChild {k : ℕ} : RegularTreeBranch k → Fin k → RegularTreeBranch k
  | .base, c => .branch c.succ []
  | .branch j l, c =>
    if j.val = 0 then
      if listTrailingZeros l = l.length then
        if c.val = 0 then
          match l with
          | [] => .base
          | _ :: l' => .branch 0 l'
        else .branch 0 (c :: l)
      else .branch 0 (c :: l)
    else .branch j (c :: l)

/-- `treeHorParent` decreases `treeHorHeight` by $1$. -/
@[simp]
theorem treeHorHeight_treeHorParent {k : ℕ} (hk : 1 ≤ k) (x : RegularTreeBranch k) :
    treeHorHeight (treeHorParent hk x) = treeHorHeight x - 1 := by
  cases x with
  | base => simp [treeHorParent]
  | branch j l =>
    by_cases hj : j = 0
    · subst hj
      by_cases hall : listTrailingZeros l = l.length
      · simp only [treeHorParent, Fin.val_zero, ↓reduceIte, hall, treeHorHeight_branch_zero,
          listTrailingZeros_cons, List.length_cons, and_self]
        push_cast
        omega
      · cases l with
        | nil => simp at hall
        | cons a l' =>
          have hnot : ¬ (listTrailingZeros l' = l'.length ∧ a.val = 0) := by
            rwa [← listTrailingZeros_cons_eq_length_iff]
          have hpar : treeHorParent hk (RegularTreeBranch.branch 0 (a :: l')) =
              RegularTreeBranch.branch 0 l' := by
            simp only [treeHorParent, Fin.val_zero, ↓reduceIte, hall]
          rw [hpar, treeHorHeight_branch_zero, treeHorHeight_branch_zero, listTrailingZeros_cons,
            ite_eq_right hnot, List.length_cons]
          push_cast
          omega
    · have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      cases l with
      | nil => simp [treeHorParent, hjv, hj]
      | cons a l' =>
        simp only [treeHorParent, hjv, ↓reduceIte, treeHorHeight_branch_ne_zero hj,
          List.length_cons]
        push_cast
        omega

/-- `treeHorChild` increases `treeHorHeight` by $1$. -/
@[simp]
theorem treeHorHeight_treeHorChild {k : ℕ} (x : RegularTreeBranch k) (c : Fin k) :
    treeHorHeight (treeHorChild x c) = treeHorHeight x + 1 := by
  cases x with
  | base =>
    simp [treeHorChild, Fin.succ_ne_zero c]
  | branch j l =>
    by_cases hj : j = 0
    · subst hj
      by_cases hall : listTrailingZeros l = l.length
      · by_cases hc : c.val = 0
        · cases l with
          | nil => simp [treeHorChild, hc]
          | cons a l' =>
            have hcons := (listTrailingZeros_cons_eq_length_iff a l').mp hall
            simp only [treeHorChild, Fin.val_zero, ↓reduceIte, hall, hc,
              treeHorHeight_branch_zero, hcons.1, List.length_cons]
            push_cast
            omega
        · have hnot : ¬ (listTrailingZeros l = l.length ∧ c.val = 0) := fun h ↦ hc h.2
          have hch : treeHorChild (RegularTreeBranch.branch 0 l) c =
              RegularTreeBranch.branch 0 (c :: l) := by
            simp only [treeHorChild, Fin.val_zero, ↓reduceIte, hall, hc]
          rw [hch, treeHorHeight_branch_zero, treeHorHeight_branch_zero, listTrailingZeros_cons,
            ite_eq_right hnot, List.length_cons]
          push_cast
          omega
      · have hnot : ¬ (listTrailingZeros l = l.length ∧ c.val = 0) := fun h ↦ hall h.1
        have hch : treeHorChild (RegularTreeBranch.branch 0 l) c =
            RegularTreeBranch.branch 0 (c :: l) := by
          simp only [treeHorChild, Fin.val_zero, ↓reduceIte, hall]
        rw [hch, treeHorHeight_branch_zero, treeHorHeight_branch_zero, listTrailingZeros_cons,
          ite_eq_right hnot, List.length_cons]
        push_cast
        omega
    · have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp only [treeHorChild, hjv, ↓reduceIte, treeHorHeight_branch_ne_zero hj, List.length_cons]
      push_cast
      omega

/-- Taking `treeHorParent` of a `treeHorChild` recovers `x`. -/
@[simp]
theorem treeHorParent_treeHorChild {k : ℕ} (hk : 1 ≤ k) (x : RegularTreeBranch k) (c : Fin k) :
    treeHorParent hk (treeHorChild x c) = x := by
  cases x with
  | base =>
    simp [treeHorChild, treeHorParent]
  | branch j l =>
    by_cases hj : j = 0
    · subst hj
      by_cases hall : listTrailingZeros l = l.length
      · by_cases hc : c.val = 0
        · cases l with
          | nil => simp [treeHorChild, treeHorParent, hc]
          | cons a l' =>
            have hcons := (listTrailingZeros_cons_eq_length_iff a l').mp hall
            have ha : a = ⟨0, hk⟩ := Fin.ext hcons.2
            simp [treeHorChild, treeHorParent, hc, hcons.1, ha]
        · have hnot : listTrailingZeros (c :: l) ≠ (c :: l).length := by
            rw [ne_eq, listTrailingZeros_cons_eq_length_iff]; exact fun h ↦ hc h.2
          have hch : treeHorChild (RegularTreeBranch.branch 0 l) c =
              RegularTreeBranch.branch 0 (c :: l) := by
            simp only [treeHorChild, Fin.val_zero, ↓reduceIte, hall, hc]
          rw [hch]
          simp only [treeHorParent, Fin.val_zero, ↓reduceIte, hnot]
      · have hnot : listTrailingZeros (c :: l) ≠ (c :: l).length := by
          rw [ne_eq, listTrailingZeros_cons_eq_length_iff]; exact fun h ↦ hall h.1
        have hch : treeHorChild (RegularTreeBranch.branch 0 l) c =
            RegularTreeBranch.branch 0 (c :: l) := by
          simp only [treeHorChild, Fin.val_zero, ↓reduceIte, hall]
        rw [hch]
        simp only [treeHorParent, Fin.val_zero, ↓reduceIte, hnot]
    · have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [treeHorChild, treeHorParent, hjv]

/-- `treeHorParent hk y = x` iff `y = treeHorChild x c` for some `c : Fin k`. -/
theorem treeHorParent_eq_iff {k : ℕ} (hk : 1 ≤ k) (x y : RegularTreeBranch k) :
    treeHorParent hk y = x ↔ ∃ c : Fin k, y = treeHorChild x c := by
  constructor
  · intro h
    subst h
    cases y with
    | base =>
      refine ⟨⟨0, hk⟩, ?_⟩
      simp [treeHorParent, treeHorChild]
    | branch j l =>
      by_cases hj : j = 0
      · subst hj
        by_cases hall : listTrailingZeros l = l.length
        · refine ⟨⟨0, hk⟩, ?_⟩
          have hall' : listTrailingZeros ((⟨0, hk⟩ : Fin k) :: l) =
              ((⟨0, hk⟩ : Fin k) :: l).length :=
            (listTrailingZeros_cons_eq_length_iff _ _).mpr ⟨hall, rfl⟩
          simp [treeHorParent, treeHorChild, hall, hall']
        · cases l with
          | nil => simp at hall
          | cons a l' =>
            refine ⟨a, ?_⟩
            have hpar : treeHorParent hk (RegularTreeBranch.branch 0 (a :: l')) =
                RegularTreeBranch.branch 0 l' := by
              simp only [treeHorParent, Fin.val_zero, ↓reduceIte, hall]
            rw [hpar]
            by_cases hall' : listTrailingZeros l' = l'.length
            · have ha : a.val ≠ 0 := fun h0 ↦ hall
                ((listTrailingZeros_cons_eq_length_iff a l').mpr ⟨hall', h0⟩)
              simp only [treeHorChild, Fin.val_zero, ↓reduceIte, hall', ha]
            · simp only [treeHorChild, Fin.val_zero, ↓reduceIte, hall']
      · have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        cases l with
        | nil =>
          revert hj
          refine Fin.cases (fun h ↦ absurd rfl h) (fun c _ ↦ ⟨c, ?_⟩) j
          simp [treeHorParent, treeHorChild]
        | cons a l' =>
          exact ⟨a, by simp [treeHorParent, treeHorChild, hjv]⟩
  · rintro ⟨c, rfl⟩
    exact treeHorParent_treeHorChild hk x c

/-- `treeHorChild x` is injective in `c : Fin k`. -/
theorem injective_treeHorChild {k : ℕ} (x : RegularTreeBranch k) :
    Function.Injective (treeHorChild x) := by
  intro c₁ c₂ h
  cases x with
  | base =>
    simp only [treeHorChild, RegularTreeBranch.branch.injEq] at h
    exact Fin.succ_injective _ h.1
  | branch j l =>
    by_cases hj : j = 0
    · subst hj
      by_cases hall : listTrailingZeros l = l.length
      · by_cases h1 : c₁.val = 0 <;> by_cases h2 : c₂.val = 0
        · exact Fin.ext (by omega)
        · simp only [treeHorChild, Fin.val_zero, ↓reduceIte, hall, h1, h2] at h
          cases l with
          | nil => cases h
          | cons a l' =>
            have hlen := congrArg List.length (RegularTreeBranch.branch.inj h).2
            simp only [List.length_cons] at hlen
            omega
        · simp only [treeHorChild, Fin.val_zero, ↓reduceIte, hall, h1, h2] at h
          cases l with
          | nil => cases h
          | cons a l' =>
            have hlen := congrArg List.length (RegularTreeBranch.branch.inj h).2
            simp only [List.length_cons] at hlen
            omega
        · simp only [treeHorChild, Fin.val_zero, ↓reduceIte, hall, h1, h2,
            RegularTreeBranch.branch.injEq, List.cons.injEq] at h
          exact h.2.1
      · simp only [treeHorChild, Fin.val_zero, ↓reduceIte, hall,
          RegularTreeBranch.branch.injEq, List.cons.injEq] at h
        exact h.2.1
    · have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp only [treeHorChild, hjv, ↓reduceIte, RegularTreeBranch.branch.injEq,
        List.cons.injEq] at h
      exact h.2.1

/-- `treeHorParent hk x` is never equal to any `treeHorChild x c`. -/
theorem treeHorParent_ne_treeHorChild {k : ℕ} (hk : 1 ≤ k) (x : RegularTreeBranch k) (c : Fin k) :
    treeHorParent hk x ≠ treeHorChild x c := by
  intro h
  have hh := congrArg treeHorHeight h
  simp only [treeHorHeight_treeHorParent, treeHorHeight_treeHorChild] at hh
  omega

/-- Every vertex is adjacent in `regularTreeBranchGraph k` to its `treeHorParent`. -/
theorem adj_treeHorParent {k : ℕ} (hk : 1 ≤ k) (x : RegularTreeBranch k) :
    (regularTreeBranchGraph k).Adj x (treeHorParent hk x) := by
  cases x with
  | base => exact regularTreeBranchGraph_adj.mpr (Or.inl rfl)
  | branch j l =>
    by_cases hj : j = 0
    · subst hj
      by_cases hall : listTrailingZeros l = l.length
      · simp only [treeHorParent, Fin.val_zero, ↓reduceIte, hall]
        exact regularTreeBranchGraph_adj.mpr (Or.inl rfl)
      · cases l with
        | nil => simp at hall
        | cons a l' =>
          simp only [treeHorParent, Fin.val_zero, ↓reduceIte, hall]
          exact regularTreeBranchGraph_adj.mpr (Or.inr rfl)
    · have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      cases l with
      | nil =>
        simp only [treeHorParent, hjv, ↓reduceIte]
        exact regularTreeBranchGraph_adj.mpr (Or.inr rfl)
      | cons a l' =>
        simp only [treeHorParent, hjv, ↓reduceIte]
        exact regularTreeBranchGraph_adj.mpr (Or.inr rfl)

/-- Neighbor finset decomposition in `regularTreeBranchGraph k` into `treeHorParent` and
the `k` distinct `treeHorChild` vertices. -/
theorem neighborFinset_regularTreeBranchGraph_eq_hor {k : ℕ} (hk : 1 ≤ k)
    (x : RegularTreeBranch k) :
    (regularTreeBranchGraph k).neighborFinset x =
      insert (treeHorParent hk x) (Finset.univ.image (treeHorChild x)) := by
  let rhs : Finset (RegularTreeBranch k) :=
    insert (treeHorParent hk x) (Finset.univ.image (treeHorChild x))
  have hsub : rhs ⊆ (regularTreeBranchGraph k).neighborFinset x := by
    intro y hy
    rw [mem_neighborFinset]
    simp only [rhs, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨c, rfl⟩
    · exact adj_treeHorParent hk x
    · have h := adj_treeHorParent hk (treeHorChild x c)
      rw [treeHorParent_treeHorChild] at h
      exact h.symm
  have hcard_rhs : rhs.card = k + 1 := by
    have hnot : treeHorParent hk x ∉ Finset.univ.image (treeHorChild x) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro c h
      exact treeHorParent_ne_treeHorChild hk x c h.symm
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (injective_treeHorChild x), Finset.card_fin]
  have hcard_lhs : ((regularTreeBranchGraph k).neighborFinset x).card = k + 1 := by
    rw [(regularTreeBranchGraph k).card_neighborFinset_eq_degree]
    exact degree_regularTreeGraph (k + 1) x
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Adjacency in `regularTreeBranchGraph k` ($k \ge 1$) is equivalent to one vertex being
the `treeHorParent` of the other. -/
theorem regularTreeBranchGraph_adj_iff_treeHorParent {k : ℕ} (hk : 1 ≤ k)
    {x y : RegularTreeBranch k} :
    (regularTreeBranchGraph k).Adj x y ↔
      y = treeHorParent hk x ∨ x = treeHorParent hk y := by
  rw [← mem_neighborFinset, neighborFinset_regularTreeBranchGraph_eq_hor hk x,
    Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨c, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (treeHorParent_treeHorChild hk x c).symm
  · rintro (rfl | h)
    · exact Or.inl rfl
    · obtain ⟨c, rfl⟩ := (treeHorParent_eq_iff hk x y).mp h.symm
      exact Or.inr ⟨c, Finset.mem_univ c, rfl⟩

end Horocycle

end SimpleGraph
