module

public import PaperLib.Combinatorics.GraphImmersion.Cutwidth
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Simple

/-!
# Complete Ternary Trees, Pathwidth Growth, Forest Minors, and Subcubic Forest Immersions

This module develops the complete ternary (subcubic) tree $T_k$ of height $k \in \mathbb{N}$, its
combinatorial and degree invariants, unbounded pathwidth and cutwidth lower bounds, universal minor
containment of finite forests, and universal immersion containment together with the forbidden
immersion characterization $\{\theta_2, K_{1,4}\}$ of finite subcubic forests:

1. **Vertex carrier and graph (`SimpleGraph.CompleteTernaryTreeVert`,
   `SimpleGraph.completeTernaryTree`)**: inductive vertex type with root at height $0$ and root
   attached to three copies of $BT_d$ at height $k = d + 1$, exact vertex count
   $1 + 3(2^k - 1)$, depth, and leaf predicate `SimpleGraph.IsTernaryLeaf`.
2. **Embeddings, degrees, and tree structure**: branch embeddings from `perfectBinaryTree`,
   root-preserving height embeddings `completeTernaryTreeSuccEmb` and `completeTernaryTreeMonoEmb`,
   minor and immersion monotonicity in $k$, exact internal degree $3$ and leaf degree $1$ for
   $k \ge 1$, maximum degree $\le 3$, edge count $3(2^k - 1)$, connectedness, `IsTree`, and
   `IsAcyclic`.
3. **Three-branch pathwidth lower bound**: general Scheffler–Takahashi–Ueno–Kajitani lemma
   `SimpleGraph.not_hasPathwidthLe_succ_of_three_branches` increasing pathwidth across three
   pairwise disjoint connected subgraphs linked through a connected hub, yielding
   $\lfloor k / 2 \rfloor + 1 \le \mathrm{pw}(T_k)$ for $k \ge 1$ and
   $\lfloor (k + 1) / 2 \rfloor \le \mathrm{pw}(T_k) \le \mathrm{cw}(T_k)$ for all
   $k \in \mathbb{N}$.
4. **Forest minor omnivore and subcubic forest immersions**: every finite forest is a minor of $T_k$
   for $k = |V| + 1$ (`SimpleGraph.isAcyclic_iff_exists_isMinor_completeTernaryTree`), every finite
   subcubic forest embeds as an induced subgraph into $T_k$, and a finite loopless multigraph is a
   subcubic forest (`Graph.IsSubcubicForest`) if and only if it excludes $\theta_2$ and $K_{1,4}$ as
   immersions, equivalently immerses into $T_k$ for some $k \in \mathbb{N}$.

## Main declarations

* `SimpleGraph.CompleteTernaryTreeVert`, `SimpleGraph.instFintypeCompleteTernaryTreeVert`,
  `SimpleGraph.card_completeTernaryTreeVert`, `SimpleGraph.CompleteTernaryTreeVert.depth`,
  `SimpleGraph.IsTernaryLeaf`, `SimpleGraph.completeTernaryTree`,
  `SimpleGraph.instDecidableRelCompleteTernaryTreeAdj`.
* `SimpleGraph.completeTernaryTreeBranchEmb`, `SimpleGraph.completeTernaryTreeSuccEmb`,
  `SimpleGraph.completeTernaryTreeMonoEmb`, `SimpleGraph.isMinor_completeTernaryTree_of_le`,
  `SimpleGraph.hasImmersion_completeTernaryTree_of_le`,
  `SimpleGraph.hasImmersion_ofSimpleGraph_completeTernaryTree_of_le`.
* `SimpleGraph.connected_completeTernaryTree`, `SimpleGraph.degree_completeTernaryTree_of_pos`,
  `SimpleGraph.degree_completeTernaryTree_eq_one_iff`,
  `SimpleGraph.degree_completeTernaryTree_eq_three_iff`,
  `SimpleGraph.maxDegree_completeTernaryTree_of_pos`,
  `SimpleGraph.maxDegree_completeTernaryTree_le`, `SimpleGraph.card_edgeFinset_completeTernaryTree`,
  `SimpleGraph.isTree_completeTernaryTree`, `SimpleGraph.isAcyclic_completeTernaryTree`.
* `SimpleGraph.not_hasPathwidthLe_succ_of_three_branches`,
  `SimpleGraph.le_pathwidth_completeTernaryTree_of_pos`,
  `SimpleGraph.div_two_le_pathwidth_completeTernaryTree`,
  `SimpleGraph.div_two_le_cutwidth_completeTernaryTree`,
  `SimpleGraph.exists_le_pathwidth_completeTernaryTree`.
* `SimpleGraph.isMinor_perfectBinaryTree_of_isAcyclic`,
  `SimpleGraph.isMinor_completeTernaryTree_of_isAcyclic`,
  `SimpleGraph.isAcyclic_iff_exists_isMinor_completeTernaryTree`,
  `SimpleGraph.nonempty_embedding_completeTernaryTree_of_isAcyclic_of_maxDegree_le`.
* `Graph.IsSubcubicForest`, `Graph.not_hasImmersion_bananaFinGraph_two_iff`,
  `Graph.isSubcubicForest_iff_not_hasImmersion`,
  `Graph.isSubcubicForest_iff_exists_hasImmersion_completeTernaryTree`.
-/

public section

open scoped Graph Sym2

namespace SimpleGraph

/-! ### Section 1: Vertex Carrier, Enumeration, Depth, and Leaf Predicate -/

/-- Vertices of the complete ternary tree $T_k$ of height $k \in \mathbb{N}$: a single root at
height $0$, and a root attached to three binary-tree branches of height $d$ at height $d + 1$. -/
inductive CompleteTernaryTreeVert : ℕ → Type
  | root {k : ℕ} : CompleteTernaryTreeVert k
  | branch {d : ℕ} (b : Fin 3) (u : PerfectBinaryTreeVertex d) : CompleteTernaryTreeVert (d + 1)
  deriving DecidableEq

/-- The root vertex canonically inhabits `CompleteTernaryTreeVert k`. -/
instance instInhabitedCompleteTernaryTreeVert (k : ℕ) : Inhabited (CompleteTernaryTreeVert k) :=
  ⟨.root⟩

/-- At height `0`, `CompleteTernaryTreeVert 0` has a single vertex. -/
instance instSubsingletonCompleteTernaryTreeVertZero :
    Subsingleton (CompleteTernaryTreeVert 0) where
  allEq u v := by cases u; cases v; rfl

/-- Canonical equivalence between `CompleteTernaryTreeVert 0` and `Unit`. -/
def completeTernaryTreeVertZeroEquiv : CompleteTernaryTreeVert 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .root
  left_inv v := by cases v; rfl
  right_inv u := by cases u; rfl

/-- Decomposition of `CompleteTernaryTreeVert (d + 1)` into the root and three copies of $BT_d$. -/
def completeTernaryTreeVertSuccEquiv (d : ℕ) :
    CompleteTernaryTreeVert (d + 1) ≃ Unit ⊕ (Fin 3 × PerfectBinaryTreeVertex d) where
  toFun | .root => .inl () | .branch b u => .inr (b, u)
  invFun | .inl () => .root | .inr (b, u) => .branch b u
  left_inv | .root | .branch _ _ => rfl
  right_inv | .inl () | .inr (_, _) => rfl

/-- Canonical `Fintype` instance on `CompleteTernaryTreeVert k`. -/
instance instFintypeCompleteTernaryTreeVert : (k : ℕ) → Fintype (CompleteTernaryTreeVert k)
  | 0 => Fintype.ofEquiv Unit completeTernaryTreeVertZeroEquiv.symm
  | d + 1 =>
    Fintype.ofEquiv (Unit ⊕ (Fin 3 × PerfectBinaryTreeVertex d))
      (completeTernaryTreeVertSuccEquiv d).symm

/-- Exact vertex count $|V(T_k)| = 1 + 3(2^k - 1)$ for every $k \in \mathbb{N}$. -/
theorem card_completeTernaryTreeVert (k : ℕ) :
    Fintype.card (CompleteTernaryTreeVert k) = 1 + 3 * (2 ^ k - 1) := by
  cases k with
  | zero => rw [Fintype.card_congr completeTernaryTreeVertZeroEquiv]; rfl
  | succ d =>
    rw [Fintype.card_congr (completeTernaryTreeVertSuccEquiv d)]
    simp [Fintype.card_sum, Fintype.card_prod, card_perfectBinaryTreeVertex]

namespace CompleteTernaryTreeVert

/-- Depth (distance from `.root`) of a vertex in $T_k$. -/
@[expose] def depth : {k : ℕ} → CompleteTernaryTreeVert k → ℕ
  | _, .root => 0
  | _, .branch _ u => u.depth + 1

@[simp] theorem depth_root {k : ℕ} : (.root : CompleteTernaryTreeVert k).depth = 0 := rfl

@[simp] theorem depth_branch {d : ℕ} (b : Fin 3) (u : PerfectBinaryTreeVertex d) :
    (branch b u).depth = u.depth + 1 := rfl

/-- Every vertex of $T_k$ has depth at most $k$. -/
theorem depth_le {k : ℕ} (v : CompleteTernaryTreeVert k) : v.depth ≤ k := by
  cases v with
  | root => exact Nat.zero_le k
  | branch _ u => exact Nat.succ_le_succ u.depth_le

@[simp] theorem depth_eq_zero_iff {k : ℕ} {v : CompleteTernaryTreeVert k} :
    v.depth = 0 ↔ v = .root := by cases v <;> simp

end CompleteTernaryTreeVert

/-- Leaf predicate on $T_k$: vertices lying at maximum depth $k$. -/
@[expose] def IsTernaryLeaf {k : ℕ} (v : CompleteTernaryTreeVert k) : Prop := v.depth = k

/-- Computable decidability of `SimpleGraph.IsTernaryLeaf`. -/
instance instDecidablePredIsTernaryLeaf (k : ℕ) : DecidablePred (@IsTernaryLeaf k) :=
  fun v ↦ inferInstanceAs (Decidable (v.depth = k))

lemma isTernaryLeaf_def {k : ℕ} (v : CompleteTernaryTreeVert k) :
    IsTernaryLeaf v = (v.depth = k) := rfl

@[simp] theorem isTernaryLeaf_iff {k : ℕ} {v : CompleteTernaryTreeVert k} :
    IsTernaryLeaf v ↔ v.depth = k := Iff.rfl

theorem not_isTernaryLeaf_root_succ (d : ℕ) :
    ¬ IsTernaryLeaf (.root : CompleteTernaryTreeVert (d + 1)) := by simp

/-! ### Section 2: Graph Structure, Monotonicity Embeddings, Degrees, and Treehood -/

/-- The complete ternary tree $T_k$ of height $k \in \mathbb{N}$. -/
@[expose] def completeTernaryTree : (k : ℕ) → SimpleGraph (CompleteTernaryTreeVert k)
  | 0 => ⊥
  | d + 1 =>
    { Adj
        | .root, .branch _ v => v = .root
        | .branch _ u, .root => u = .root
        | .branch b₁ u, .branch b₂ v => b₁ = b₂ ∧ (perfectBinaryTree d).Adj u v
        | .root, .root => False
      symm := ⟨fun u v huv ↦ by
        cases u <;> cases v
        exacts [huv, huv, huv, ⟨huv.1.symm, (perfectBinaryTree d).symm.symm _ _ huv.2⟩]⟩
      loopless := ⟨fun u hu ↦ by
        cases u with
        | root => exact hu
        | branch _ u => exact (perfectBinaryTree d).loopless.irrefl u hu.2⟩ }

/-- Computable decidability of adjacency in `completeTernaryTree k`. -/
instance instDecidableRelCompleteTernaryTreeAdj :
    (k : ℕ) → DecidableRel (completeTernaryTree k).Adj
  | 0, _, _ => isFalse id
  | _ + 1, .root, .root => isFalse id
  | _ + 1, .root, .branch _ v => inferInstanceAs (Decidable (v = .root))
  | _ + 1, .branch _ u, .root => inferInstanceAs (Decidable (u = .root))
  | d + 1, .branch b₁ u, .branch b₂ v =>
    inferInstanceAs (Decidable (b₁ = b₂ ∧ (perfectBinaryTree d).Adj u v))

@[simp] theorem completeTernaryTree_zero : completeTernaryTree 0 = ⊥ := rfl

theorem completeTernaryTree_adj_root_root {k : ℕ} :
    ¬ (completeTernaryTree k).Adj .root .root := by cases k <;> exact id

@[simp] theorem completeTernaryTree_adj_root_branch {d : ℕ} {b : Fin 3}
    {v : PerfectBinaryTreeVertex d} :
    (completeTernaryTree (d + 1)).Adj .root (.branch b v) ↔ v = .root := Iff.rfl

@[simp] theorem completeTernaryTree_adj_branch_root {d : ℕ} {b : Fin 3}
    {u : PerfectBinaryTreeVertex d} :
    (completeTernaryTree (d + 1)).Adj (.branch b u) .root ↔ u = .root := Iff.rfl

@[simp] theorem completeTernaryTree_adj_branch_branch {d : ℕ} {b₁ b₂ : Fin 3}
    {u v : PerfectBinaryTreeVertex d} :
    (completeTernaryTree (d + 1)).Adj (.branch b₁ u) (.branch b₂ v) ↔
      b₁ = b₂ ∧ (perfectBinaryTree d).Adj u v := Iff.rfl

/-- Induced subgraph embedding of `perfectBinaryTree d` as branch `b` of
`completeTernaryTree (d + 1)`. -/
@[expose] def completeTernaryTreeBranchEmb (d : ℕ) (b : Fin 3) :
    perfectBinaryTree d ↪g completeTernaryTree (d + 1) :=
  ⟨⟨CompleteTernaryTreeVert.branch b, fun _ _ h ↦ (CompleteTernaryTreeVert.branch.inj h).2⟩,
   by
     intro u v
     change (completeTernaryTree (d + 1)).Adj (.branch b u) (.branch b v) ↔ _
     simp⟩

@[simp] theorem completeTernaryTreeBranchEmb_apply (d : ℕ) (b : Fin 3)
    (u : PerfectBinaryTreeVertex d) :
    completeTernaryTreeBranchEmb d b u = .branch b u := rfl

private def perfectBinaryTreeTopFun : (d : ℕ) →
    PerfectBinaryTreeVertex d → PerfectBinaryTreeVertex (d + 1)
  | 0, _ => .root
  | _ + 1, .root => .root
  | d + 1, .left u => .left (perfectBinaryTreeTopFun d u)
  | d + 1, .right u => .right (perfectBinaryTreeTopFun d u)

private theorem perfectBinaryTreeTopFun_root (d : ℕ) :
    perfectBinaryTreeTopFun d .root = .root := by cases d <;> rfl

private theorem perfectBinaryTreeTopFun_injective :
    ∀ d : ℕ, Function.Injective (perfectBinaryTreeTopFun d)
  | 0, u, v, _ => Subsingleton.elim u v
  | _ + 1, .root, .root, _ => rfl
  | _ + 1, .root, .left _, h | _ + 1, .root, .right _, h | _ + 1, .left _, .root, h
  | _ + 1, .right _, .root, h | _ + 1, .left _, .right _, h | _ + 1, .right _, .left _, h => by
    cases h
  | d + 1, .left u, .left v, h =>
    congrArg _ (perfectBinaryTreeTopFun_injective d (PerfectBinaryTreeVertex.left.inj h))
  | d + 1, .right u, .right v, h =>
    congrArg _ (perfectBinaryTreeTopFun_injective d (PerfectBinaryTreeVertex.right.inj h))

private theorem perfectBinaryTreeTopFun_eq_root_iff {d : ℕ} {u : PerfectBinaryTreeVertex d} :
    perfectBinaryTreeTopFun d u = .root ↔ u = .root :=
  ⟨fun h ↦ perfectBinaryTreeTopFun_injective d (h.trans (perfectBinaryTreeTopFun_root d).symm),
   fun h ↦ h ▸ perfectBinaryTreeTopFun_root d⟩

private theorem perfectBinaryTreeTopFun_map_adj (d : ℕ) :
    ∀ {u v : PerfectBinaryTreeVertex d},
      (perfectBinaryTree (d + 1)).Adj (perfectBinaryTreeTopFun d u) (perfectBinaryTreeTopFun d v) ↔
        (perfectBinaryTree d).Adj u v := by
  induction d with
  | zero => intro u v; cases u; cases v; simp [perfectBinaryTreeTopFun]
  | succ d ih =>
    intro u v
    rcases u with _ | u | u <;> rcases v with _ | v | v
    · simp [perfectBinaryTreeTopFun]
    · simp [perfectBinaryTreeTopFun, perfectBinaryTreeTopFun_eq_root_iff]
    · simp [perfectBinaryTreeTopFun, perfectBinaryTreeTopFun_eq_root_iff]
    · simp [perfectBinaryTreeTopFun, perfectBinaryTreeTopFun_eq_root_iff]
    · simp [perfectBinaryTreeTopFun, @ih]
    · simp [perfectBinaryTreeTopFun]
    · simp [perfectBinaryTreeTopFun, perfectBinaryTreeTopFun_eq_root_iff]
    · simp [perfectBinaryTreeTopFun]
    · simp [perfectBinaryTreeTopFun, @ih]

/-- Root-preserving induced subgraph embedding of $T_k$ into $T_{k + 1}$. -/
def completeTernaryTreeSuccEmb : (k : ℕ) →
    completeTernaryTree k ↪g completeTernaryTree (k + 1)
  | 0 =>
    ⟨⟨fun _ ↦ .root, fun u v _ ↦ Subsingleton.elim u v⟩,
     by
       intro u v; cases u; cases v
       change (completeTernaryTree 1).Adj .root .root ↔ _
       simp⟩
  | d + 1 =>
    ⟨⟨fun | .root => .root | .branch b u => .branch b (perfectBinaryTreeTopFun d u), by
        intro u v h
        cases u with
        | root => cases v <;> cases h; rfl
        | branch b₁ u₁ =>
          cases v with
          | root => cases h
          | branch b₂ u₂ =>
            obtain ⟨rfl, h2⟩ := CompleteTernaryTreeVert.branch.inj h
            exact congrArg _ (perfectBinaryTreeTopFun_injective d h2)⟩,
     by
       intro u v
       rcases u with _ | ⟨b₁, u₁⟩ <;> rcases v with _ | ⟨b₂, u₂⟩
       · change (completeTernaryTree (d + 2)).Adj .root .root ↔ _; simp
       · change (completeTernaryTree (d + 2)).Adj .root (.branch b₂ _) ↔ _
         simp [perfectBinaryTreeTopFun_eq_root_iff]
       · change (completeTernaryTree (d + 2)).Adj (.branch b₁ _) .root ↔ _
         simp [perfectBinaryTreeTopFun_eq_root_iff]
       · change (completeTernaryTree (d + 2)).Adj (.branch b₁ _) (.branch b₂ _) ↔ _
         simp [@perfectBinaryTreeTopFun_map_adj]⟩

/-- Induced subgraph embedding of $T_{k_1}$ into $T_{k_2}$ whenever $k_1 \le k_2$. -/
def completeTernaryTreeMonoEmb {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    completeTernaryTree k₁ ↪g completeTernaryTree k₂ :=
  Nat.leRec .refl (fun k _ e ↦ e.trans (completeTernaryTreeSuccEmb k)) h

/-- Graph minor monotonicity of $T_k$: $k_1 \le k_2 \implies T_{k_1} \preceq_{\mathrm{m}} T_{k_2}$.
-/
theorem isMinor_completeTernaryTree_of_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    IsMinor (completeTernaryTree k₁) (completeTernaryTree k₂) :=
  Embedding.isMinor (completeTernaryTreeMonoEmb h)

/-- Simple-graph immersion monotonicity of $T_k$ for $k_1 \le k_2$. -/
theorem hasImmersion_completeTernaryTree_of_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (completeTernaryTree k₂).HasImmersion (completeTernaryTree k₁) :=
  (completeTernaryTreeMonoEmb h).toCopy.hasStrongTotallyOddImmersion.hasImmersion

/-- Multigraph immersion monotonicity of `Graph.ofSimpleGraph (completeTernaryTree k)` in $k$. -/
theorem hasImmersion_ofSimpleGraph_completeTernaryTree_of_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (Graph.ofSimpleGraph (completeTernaryTree k₂)).HasImmersion
      (Graph.ofSimpleGraph (completeTernaryTree k₁)) :=
  (Graph.hasImmersion_ofSimpleGraph_iff _ _).mpr (hasImmersion_completeTernaryTree_of_le h)

/-- The complete ternary tree $T_k$ is connected for every $k \in \mathbb{N}$. -/
theorem connected_completeTernaryTree (k : ℕ) : (completeTernaryTree k).Connected := by
  have toRoot : ∀ v : CompleteTernaryTreeVert k, (completeTernaryTree k).Reachable .root v := by
    intro v; cases v with
    | root => exact .refl _
    | @branch d b u =>
      have hadj : (completeTernaryTree (d + 1)).Adj .root (.branch b .root) := rfl
      have hsub : (completeTernaryTree (d + 1)).Reachable (.branch b .root) (.branch b u) := by
        simpa using ((connected_perfectBinaryTree d) .root u).map
          (completeTernaryTreeBranchEmb d b).toHom
      exact hadj.reachable.trans hsub
  exact ⟨fun u v ↦ (toRoot u).symm.trans (toRoot v)⟩

/-- Degree of `.root` in $T_k$: `0` when $k = 0$ and `3` when $k \ge 1$. -/
theorem degree_completeTernaryTree_root (k : ℕ) :
    (completeTernaryTree k).degree .root = if k = 0 then 0 else 3 := by
  cases k with
  | zero =>
    rw [← card_neighborFinset_eq_degree]
    simp only [↓reduceIte, Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem fun v hv ↦
      ((completeTernaryTree 0).mem_neighborFinset .root v).mp hv
  | succ d =>
    have hnf : (completeTernaryTree (d + 1)).neighborFinset .root =
        {.branch 0 .root, .branch 1 .root, .branch 2 .root} := by
      ext v; cases v with
      | root => simp
      | branch b u => fin_cases b <;> simp [eq_comm]
    rw [← card_neighborFinset_eq_degree, hnf]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]

private theorem degree_completeTernaryTree_branch (d : ℕ) (b : Fin 3)
    (u : PerfectBinaryTreeVertex d) :
    (completeTernaryTree (d + 1)).degree (.branch b u) =
      (perfectBinaryTree d).degree u + if u = .root then 1 else 0 := by
  let emb : PerfectBinaryTreeVertex d ↪ CompleteTernaryTreeVert (d + 1) :=
    ⟨.branch b, fun _ _ h ↦ (CompleteTernaryTreeVert.branch.inj h).2⟩
  have hemb : ∀ a, emb a = .branch b a := fun _ ↦ rfl
  by_cases hu : u = .root
  · subst hu
    have hnf : (completeTernaryTree (d + 1)).neighborFinset (.branch b .root) =
        insert .root (((perfectBinaryTree d).neighborFinset .root).map emb) := by
      ext v; cases v <;> simp [hemb, eq_comm, and_left_comm]
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem (by simp [hemb]),
      Finset.card_map, card_neighborFinset_eq_degree]
    simp
  · have hnf : (completeTernaryTree (d + 1)).neighborFinset (.branch b u) =
        ((perfectBinaryTree d).neighborFinset u).map emb := by
      ext v; cases v <;> simp [hemb, hu, eq_comm, and_left_comm]
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_map, card_neighborFinset_eq_degree]
    simp [hu]

/-- Exact vertex degree formula in $T_k$ for $k \ge 1$: leaves have degree `1` and all internal
vertices (including `.root`) have degree `3`. -/
theorem degree_completeTernaryTree_of_pos {k : ℕ} (hk : 1 ≤ k) (v : CompleteTernaryTreeVert k) :
    (completeTernaryTree k).degree v = if IsTernaryLeaf v then 1 else 3 := by
  cases k with
  | zero => omega
  | succ d =>
    cases v with
    | root => simp [degree_completeTernaryTree_root]
    | branch b u =>
      rw [degree_completeTernaryTree_branch]
      cases d with
      | zero => cases u; rw [degree_perfectBinaryTree_root]; simp
      | succ h =>
        have hh : 1 ≤ h + 1 := Nat.succ_le_succ (Nat.zero_le h)
        by_cases hu : u = .root
        · subst hu; rw [degree_perfectBinaryTree_root]; simp
        · have hdepth0 : u.depth ≠ 0 := mt PerfectBinaryTreeVertex.depth_eq_zero_iff.mp hu
          have hle : u.depth ≤ h + 1 := u.depth_le
          by_cases hleaf : u.depth = h + 1
          · have hdeg1 : (perfectBinaryTree (h + 1)).degree u = 1 :=
              (degree_perfectBinaryTree_eq_one_iff hh).mpr hleaf
            simp [hu, hdeg1, hleaf]
          · have hdeg3 : (perfectBinaryTree (h + 1)).degree u = 3 :=
              (degree_perfectBinaryTree_eq_three_iff hh).mpr ⟨by omega, by omega⟩
            simp [hu, hdeg3, hleaf]

/-- For $k \ge 1$, a vertex of $T_k$ has degree `1` if and only if it is a ternary leaf. -/
theorem degree_completeTernaryTree_eq_one_iff {k : ℕ} (hk : 1 ≤ k)
    {v : CompleteTernaryTreeVert k} :
    (completeTernaryTree k).degree v = 1 ↔ IsTernaryLeaf v := by
  rw [degree_completeTernaryTree_of_pos hk]
  split_ifs with h <;> simp_all

/-- For $k \ge 1$, a vertex of $T_k$ has degree `3` if and only if it is not a ternary leaf. -/
theorem degree_completeTernaryTree_eq_three_iff {k : ℕ} (hk : 1 ≤ k)
    {v : CompleteTernaryTreeVert k} :
    (completeTernaryTree k).degree v = 3 ↔ ¬ IsTernaryLeaf v := by
  rw [degree_completeTernaryTree_of_pos hk]
  split_ifs with h <;> simp_all

/-- Every complete ternary tree $T_k$ has maximum degree at most `3`. -/
theorem maxDegree_completeTernaryTree_le (k : ℕ) : (completeTernaryTree k).maxDegree ≤ 3 := by
  apply maxDegree_le_of_forall_degree_le; intro v
  cases k with
  | zero => cases v; rw [degree_completeTernaryTree_root]; decide
  | succ d =>
    rw [degree_completeTernaryTree_of_pos (Nat.succ_le_succ (Nat.zero_le d))]; split_ifs <;> omega

/-- For $k \ge 1$, $T_k$ has maximum degree `3`. -/
theorem maxDegree_completeTernaryTree_of_pos {k : ℕ} (hk : 1 ≤ k) :
    (completeTernaryTree k).maxDegree = 3 := by
  apply le_antisymm (maxDegree_completeTernaryTree_le k)
  have hdeg : (completeTernaryTree k).degree .root = 3 := by
    rw [degree_completeTernaryTree_root]; split_ifs <;> omega
  exact hdeg ▸ (completeTernaryTree k).degree_le_maxDegree .root

/-- Exact edge count $|E(T_k)| = 3(2^k - 1)$ for every $k \in \mathbb{N}$. -/
theorem card_edgeFinset_completeTernaryTree (k : ℕ) :
    (completeTernaryTree k).edgeFinset.card = 3 * (2 ^ k - 1) := by
  have hshake := (completeTernaryTree k).sum_degrees_eq_twice_card_edges
  cases k with
  | zero =>
    have hsum : ∑ v : CompleteTernaryTreeVert 0, (completeTernaryTree 0).degree v = 0 := by
      rw [Fintype.sum_equiv completeTernaryTreeVertZeroEquiv _ (fun _ ↦ 0)
        (fun v ↦ by cases v; exact degree_completeTernaryTree_root 0)]; simp
    omega
  | succ d =>
    have hsum : ∑ v : CompleteTernaryTreeVert (d + 1),
        (completeTernaryTree (d + 1)).degree v =
        (completeTernaryTree (d + 1)).degree .root +
          ∑ p : Fin 3 × PerfectBinaryTreeVertex d,
            (completeTernaryTree (d + 1)).degree (.branch p.1 p.2) := by
      rw [Fintype.sum_equiv (completeTernaryTreeVertSuccEquiv d) _
        (fun | .inl () => (completeTernaryTree (d + 1)).degree .root
             | .inr p => (completeTernaryTree (d + 1)).degree (.branch p.1 p.2))
        (fun v ↦ by cases v <;> rfl)]; simp [Fintype.sum_sum_type]
    rw [hsum, degree_completeTernaryTree_root, Fintype.sum_prod_type] at hshake
    simp_rw [degree_completeTernaryTree_branch, Finset.sum_add_distrib] at hshake
    have hite : ∀ _b : Fin 3,
        ∑ u : PerfectBinaryTreeVertex d, (if u = .root then 1 else 0) = 1 := fun _ ↦ by
      simp [Finset.sum_ite_eq']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hshake
    rw [hite 0] at hshake
    have hbt := (perfectBinaryTree d).sum_degrees_eq_twice_card_edges
    rw [card_edgeFinset_perfectBinaryTree] at hbt; rw [hbt] at hshake
    have hpow : 2 ≤ 2 ^ (d + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.succ_le_succ (Nat.zero_le d))
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hshake; omega

/-- The complete ternary tree $T_k$ is a tree for every $k \in \mathbb{N}$. -/
theorem isTree_completeTernaryTree (k : ℕ) : (completeTernaryTree k).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_completeTernaryTree k, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    card_edgeFinset_completeTernaryTree, card_completeTernaryTreeVert]
  omega

/-- The complete ternary tree $T_k$ is acyclic for every $k \in \mathbb{N}$. -/
theorem isAcyclic_completeTernaryTree (k : ℕ) : (completeTernaryTree k).IsAcyclic :=
  (isTree_completeTernaryTree k).isAcyclic

/-! ### Section 3: Three-Branch Pathwidth Obstruction and Pathwidth of $T_k$ -/

private noncomputable def isoInduceRange {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ↪g G) : H ≃g G.induce (Set.range e) where
  toEquiv := Equiv.ofInjective e e.injective
  map_rel_iff' := e.map_rel_iff'

/-- **Three-branch pathwidth step lemma**: if $C, T_0, T_1, T_2 \subseteq V$ are pairwise disjoint,
$G[C]$ is preconnected, each $G[T_b]$ is connected with at least one edge to $C$, and no $G[T_b]$
has pathwidth at most $k$, then $G$ does not have pathwidth at most $k + 1$. -/
theorem not_hasPathwidthLe_succ_of_three_branches {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {C : Set V} {T : Fin 3 → Set V} (hC : (G.induce C).Preconnected)
    (hdisjC : ∀ b : Fin 3, Disjoint C (T b))
    (hdisjT : Pairwise fun b₁ b₂ ↦ Disjoint (T b₁) (T b₂))
    (hconnT : ∀ b : Fin 3, (G.induce (T b)).Connected)
    (hadj : ∀ b : Fin 3, ∃ c ∈ C, ∃ u ∈ T b, G.Adj c u)
    (hpw : ∀ b : Fin 3, ¬ (G.induce (T b)).HasPathwidthLe k) :
    ¬ G.HasPathwidthLe (k + 1) := by
  rintro ⟨m, X, hPD, hbags⟩
  have hTD : G.IsTreeDecomposition (pathGraph m) X :=
    isPathDecomposition_iff_isTreeDecomposition_pathGraph.mp hPD
  have hex_full : ∀ b : Fin 3, ∃ i : Fin m, X i ⊆ T b ∧ (X i).Nonempty := by
    intro b; by_contra! hsmall; apply hpw b
    let Y : Fin m → Set (T b) := fun i ↦ Subtype.val ⁻¹' X i
    refine ⟨m, Y, ⟨hPD.one_le, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
    · ext ⟨x, hx⟩; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, Y]
      exact hPD.exists_mem_of_vertex x
    · intro u v huv; obtain ⟨i, hu, hv⟩ := hPD.exists_bag_of_adj huv; exact ⟨i, hu, hv⟩
    · intro i j l hij hjl u ⟨hui, hul⟩; exact hPD.inter_subset_of_le hij hjl ⟨hui, hul⟩
    · have himg : Subtype.val '' Y i = X i ∩ T b := by ext x; simp [Y, and_comm]
      have hfin_img : (Subtype.val '' Y i).Finite := by
        rw [himg]; exact (hbags i).1.subset Set.inter_subset_left
      refine ⟨hfin_img.of_finite_image Subtype.coe_injective.injOn, ?_⟩
      rw [show (Y i).ncard = (X i ∩ T b).ncard by
        rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective]]
      by_contra! hbig
      have heq : X i ∩ T b = X i :=
        Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by have := (hbags i).2; omega)
          (hbags i).1
      have hne : (X i).Nonempty := Set.ncard_pos (hbags i).1 |>.mp (by rw [← heq]; omega)
      exact hne.ne_empty (hsmall i fun x hx ↦ (heq ▸ hx).2)
  choose p hp_sub hp_ne using hex_full
  have hp_inj : Function.Injective p := by
    intro b₁ b₂ heq; by_contra hne; obtain ⟨x, hx⟩ := hp_ne b₁
    exact Set.disjoint_left.mp (hdisjT hne) (hp_sub b₁ hx) (hp_sub b₂ (heq ▸ hx))
  let S : Finset (Fin m) := Finset.univ.image p
  have hScard : S.card = 3 := by rw [Finset.card_image_of_injective _ hp_inj]; decide
  have hSpos : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b₁, -, hb₁⟩ := Finset.mem_image.mp (S.min'_mem hSpos)
  obtain ⟨b₂, -, hb₂⟩ := Finset.mem_image.mp (S.max'_mem hSpos)
  have hex_mid : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨bM, hne1, hne2⟩ := hex_mid b₁ b₂
  have hpM_mem : p bM ∈ S := Finset.mem_image_of_mem p (Finset.mem_univ bM)
  have hlt1 : p b₁ ≤ p bM := hb₁ ▸ S.min'_le (p bM) hpM_mem
  have hlt2 : p bM ≤ p b₂ := hb₂ ▸ S.le_max' (p bM) hpM_mem
  let U : Set V := C ∪ T b₁ ∪ T b₂
  have hdisjU : Disjoint U (T bM) :=
    Disjoint.union_left (Disjoint.union_left (hdisjC bM) (hdisjT hne1.symm)) (hdisjT hne2.symm)
  obtain ⟨c₁, hc₁, u₁, hu₁, hadj₁⟩ := hadj b₁
  obtain ⟨c₂, hc₂, u₂, hu₂, hadj₂⟩ := hadj b₂
  let liftC := (G.induceHomOfLE (Set.subset_union_left.trans Set.subset_union_left : C ⊆ U)).toHom
  let lift1 :=
    (G.induceHomOfLE (Set.subset_union_right.trans Set.subset_union_left : T b₁ ⊆ U)).toHom
  let lift2 := (G.induceHomOfLE (Set.subset_union_right : T b₂ ⊆ U)).toHom
  have hto_c₁ : ∀ x : U, (G.induce U).Reachable ⟨c₁, .inl (.inl hc₁)⟩ x := by
    rintro ⟨x, (hxC | hx1) | hx2⟩
    · exact (hC ⟨c₁, hc₁⟩ ⟨x, hxC⟩).map liftC
    · have he1 : (G.induce U).Adj ⟨c₁, .inl (.inl hc₁)⟩ ⟨u₁, .inl (.inr hu₁)⟩ := hadj₁
      exact he1.reachable.trans (((hconnT b₁).preconnected ⟨u₁, hu₁⟩ ⟨x, hx1⟩).map lift1)
    · have he2 : (G.induce U).Adj ⟨c₂, .inl (.inl hc₂)⟩ ⟨u₂, .inr hu₂⟩ := hadj₂
      exact ((hC ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩).map liftC).trans
        (he2.reachable.trans (((hconnT b₂).preconnected ⟨u₂, hu₂⟩ ⟨x, hx2⟩).map lift2))
  have hconv := preconnected_induce_pathGraph_iff.mp
    (hTD.preconnected_bagFiber fun x y ↦ (hto_c₁ x).symm.trans (hto_c₁ y))
  obtain ⟨x₁, hx₁⟩ := hp_ne b₁; obtain ⟨x₂, hx₂⟩ := hp_ne b₂
  obtain ⟨z, hzX, hzU⟩ := hconv hlt1 hlt2 ⟨x₁, hx₁, .inl (.inr (hp_sub b₁ hx₁))⟩
    ⟨x₂, hx₂, .inr (hp_sub b₂ hx₂)⟩
  exact Set.disjoint_left.mp hdisjU hzU (hp_sub bM hzX)

/-- For every $m \in \mathbb{N}$, the perfect binary tree $BT_{2m + 1}$ does not have pathwidth at
most $m$. -/
theorem not_hasPathwidthLe_perfectBinaryTree_two_mul_add_one (m : ℕ) :
    ¬ (perfectBinaryTree (2 * m + 1)).HasPathwidthLe m := by
  induction m with
  | zero =>
    rw [← pathwidth_le_iff, Nat.le_zero, pathwidth_eq_zero_iff]; intro hbot
    have hadj : (perfectBinaryTree 1).Adj .root (.left .root) := by simp
    rwa [hbot] at hadj
  | succ m ih =>
    let h := 2 * m + 1
    change ¬ (perfectBinaryTree (h + 2)).HasPathwidthLe (m + 1)
    let emb : Fin 3 → perfectBinaryTree h ↪g perfectBinaryTree (h + 2)
      | 0 => (perfectBinaryTreeLeftEmb h).trans (perfectBinaryTreeLeftEmb (h + 1))
      | 1 => (perfectBinaryTreeRightEmb h).trans (perfectBinaryTreeLeftEmb (h + 1))
      | 2 => (perfectBinaryTreeLeftEmb h).trans (perfectBinaryTreeRightEmb (h + 1))
    let C : Set (PerfectBinaryTreeVertex (h + 2)) := {.root, .left .root, .right .root}
    let T : Fin 3 → Set (PerfectBinaryTreeVertex (h + 2)) := fun b ↦ Set.range (emb b)
    apply not_hasPathwidthLe_succ_of_three_branches (C := C) (T := T)
    · have hl : ((perfectBinaryTree (h + 2)).induce C).Adj
          ⟨.root, .inl rfl⟩ ⟨.left .root, .inr (.inl rfl)⟩ := by simp
      have hr : ((perfectBinaryTree (h + 2)).induce C).Adj
          ⟨.root, .inl rfl⟩ ⟨.right .root, .inr (.inr rfl)⟩ := by simp
      have toR : ∀ x : C, ((perfectBinaryTree (h + 2)).induce C).Reachable ⟨.root, .inl rfl⟩ x := by
        rintro ⟨x, rfl | rfl | rfl⟩; exacts [.refl _, hl.reachable, hr.reachable]
      exact fun x y ↦ (toR x).symm.trans (toR y)
    · intro b; rw [Set.disjoint_left]
      rintro x (rfl | rfl | rfl) ⟨u, hu⟩ <;> fin_cases b
      all_goals dsimp [emb] at hu; cases hu
    · intro b₁ b₂ hne; rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩; fin_cases b₁ <;> fin_cases b₂
      all_goals first | exact hne rfl | (dsimp [emb] at hv; cases hv)
    · intro b
      exact (isoInduceRange (emb b)).connected_iff.mp (connected_perfectBinaryTree h)
    · intro b; fin_cases b
      · exact ⟨.left .root, .inr (.inl rfl), .left (.left .root), ⟨.root, rfl⟩, by simp⟩
      · exact ⟨.left .root, .inr (.inl rfl), .left (.right .root), ⟨.root, rfl⟩, by simp⟩
      · exact ⟨.right .root, .inr (.inr rfl), .right (.left .root), ⟨.root, rfl⟩, by simp⟩
    · intro b
      exact fun hpw ↦ ih ((isoInduceRange (emb b)).hasPathwidthLe_iff.mpr hpw)

/-- For every $m \in \mathbb{N}$, $T_{2m + 2}$ does not have pathwidth at most $m + 1$. -/
theorem not_hasPathwidthLe_completeTernaryTree_two_mul_add_two (m : ℕ) :
    ¬ (completeTernaryTree (2 * m + 2)).HasPathwidthLe (m + 1) := by
  let d := 2 * m + 1
  change ¬ (completeTernaryTree (d + 1)).HasPathwidthLe (m + 1)
  let C : Set (CompleteTernaryTreeVert (d + 1)) := {.root}
  let T : Fin 3 → Set (CompleteTernaryTreeVert (d + 1)) :=
    fun b ↦ Set.range (completeTernaryTreeBranchEmb d b)
  apply not_hasPathwidthLe_succ_of_three_branches (C := C) (T := T)
  · rintro ⟨_, rfl⟩ ⟨_, rfl⟩; exact .refl _
  · intro b; rw [Set.disjoint_singleton_left]; rintro ⟨u, hu⟩
    rw [completeTernaryTreeBranchEmb_apply] at hu; cases hu
  · intro b₁ b₂ hne; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    rw [completeTernaryTreeBranchEmb_apply, completeTernaryTreeBranchEmb_apply] at hv
    exact hne (CompleteTernaryTreeVert.branch.inj hv).1.symm
  · intro b
    exact (isoInduceRange (completeTernaryTreeBranchEmb d b)).connected_iff.mp
      (connected_perfectBinaryTree d)
  · intro b; exact ⟨.root, rfl, .branch b .root, ⟨.root, rfl⟩, rfl⟩
  · intro b hpw
    exact not_hasPathwidthLe_perfectBinaryTree_two_mul_add_one m
      ((isoInduceRange (completeTernaryTreeBranchEmb d b)).hasPathwidthLe_iff.mpr hpw)

/-- Pathwidth lower bound $\lfloor k / 2 \rfloor + 1 \le \mathrm{pw}(T_k)$ for all $k \ge 1$. -/
theorem le_pathwidth_completeTernaryTree_of_pos {k : ℕ} (hk : 1 ≤ k) :
    k / 2 + 1 ≤ (completeTernaryTree k).pathwidth := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · by_contra! hlt
    have hbot := pathwidth_eq_zero_iff.mp (by omega : (completeTernaryTree 1).pathwidth = 0)
    have hadj : (completeTernaryTree 1).Adj .root (.branch 0 .root) := rfl
    rwa [hbot] at hadj
  · let m := (k - 2) / 2
    have hle : 2 * m + 2 ≤ k := by omega
    have hpw_even : m + 2 ≤ (completeTernaryTree (2 * m + 2)).pathwidth := by
      by_contra! hlt
      exact not_hasPathwidthLe_completeTernaryTree_two_mul_add_two m
        (pathwidth_le_iff.mp (by omega))
    have hmono := (completeTernaryTreeMonoEmb hle).pathwidth_le
    omega

/-- Unconditional pathwidth lower bound $\lfloor (k + 1) / 2 \rfloor \le \mathrm{pw}(T_k)$ for all
$k \in \mathbb{N}$. -/
theorem div_two_le_pathwidth_completeTernaryTree (k : ℕ) :
    (k + 1) / 2 ≤ (completeTernaryTree k).pathwidth := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ d =>
    have h := le_pathwidth_completeTernaryTree_of_pos (k := d + 1) (by omega)
    omega

/-- Unconditional cutwidth lower bound $\lfloor (k + 1) / 2 \rfloor \le \mathrm{cw}(T_k)$ for all
$k \in \mathbb{N}$. -/
theorem div_two_le_cutwidth_completeTernaryTree (k : ℕ) :
    (k + 1) / 2 ≤ (Graph.ofSimpleGraph (completeTernaryTree k)).cutwidth :=
  (div_two_le_pathwidth_completeTernaryTree k).trans
    (pathwidth_le_cutwidth_ofSimpleGraph (completeTernaryTree k))

/-- Complete ternary trees achieve arbitrarily large pathwidth: for every $B \in \mathbb{N}$,
$B \le \mathrm{pw}(T_{2B})$. -/
theorem exists_le_pathwidth_completeTernaryTree (B : ℕ) :
    ∃ k : ℕ, B ≤ (completeTernaryTree k).pathwidth := by
  refine ⟨2 * B, ?_⟩
  have h := div_two_le_pathwidth_completeTernaryTree (2 * B)
  omega

/-! ### Section 4: Forest Minor Omnivore and Subcubic Forest Embeddings -/

private theorem card_subtype_add_card_compl {W : Type*} [Fintype W] (U : Set W)
    [DecidablePred (· ∈ U)] :
    Fintype.card U + Fintype.card (Uᶜ : Set W) = Fintype.card W := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.Set.sumCompl U)

private theorem minorModel_attachTree_perfectBinaryTree {I₁ I₂ : Type*}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {a : I₁} {b : I₂} {n : ℕ}
    {B₁ : I₁ → Set (PerfectBinaryTreeVertex n)} {B₂ : I₂ → Set (PerfectBinaryTreeVertex n)}
    (hB₁ : IsMinorModel T₁ (perfectBinaryTree n) B₁) (ha : .root ∈ B₁ a)
    (hB₂ : IsMinorModel T₂ (perfectBinaryTree n) B₂) (hb : .root ∈ B₂ b) :
    ∃ B : I₁ ⊕ I₂ → Set (PerfectBinaryTreeVertex (n + 1)),
      IsMinorModel (attachTree T₁ T₂ a b) (perfectBinaryTree (n + 1)) B ∧ .root ∈ B (.inl a) := by
  classical
  let B : I₁ ⊕ I₂ → Set (PerfectBinaryTreeVertex (n + 1)) := fun
    | .inl x => if x = a then insert .root (.left '' B₁ x) else .left '' B₁ x
    | .inr y => .right '' B₂ y
  have hL_conn : ∀ x : I₁,
      ((perfectBinaryTree (n + 1)).induce (.left '' B₁ x)).Connected := fun x ↦ by
    obtain ⟨u₀, hu₀⟩ := hB₁.1 x
    let fL : ((perfectBinaryTree n).induce (B₁ x)) →g
        ((perfectBinaryTree (n + 1)).induce (.left '' B₁ x)) :=
      { toFun := fun z ↦ ⟨.left z.1, z.1, z.2, rfl⟩, map_rel' := id }
    refine @Connected.mk _ _ ?_ ⟨⟨.left u₀, u₀, hu₀, rfl⟩⟩
    rintro ⟨_, u₁, hu₁, rfl⟩ ⟨_, u₂, hu₂, rfl⟩
    exact (((hB₁.2.1 x).preconnected ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩).map fL)
  have hR_conn : ∀ y : I₂,
      ((perfectBinaryTree (n + 1)).induce (.right '' B₂ y)).Connected := fun y ↦ by
    obtain ⟨u₀, hu₀⟩ := hB₂.1 y
    let fR : ((perfectBinaryTree n).induce (B₂ y)) →g
        ((perfectBinaryTree (n + 1)).induce (.right '' B₂ y)) :=
      { toFun := fun z ↦ ⟨.right z.1, z.1, z.2, rfl⟩, map_rel' := id }
    refine @Connected.mk _ _ ?_ ⟨⟨.right u₀, u₀, hu₀, rfl⟩⟩
    rintro ⟨_, u₁, hu₁, rfl⟩ ⟨_, u₂, hu₂, rfl⟩
    exact (((hB₂.2.1 y).preconnected ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩).map fR)
  refine ⟨B, ⟨?_, ?_, ?_, ?_⟩, by simp [B]⟩
  · rintro (x | y)
    · dsimp only [B]; split_ifs
      exacts [Set.insert_nonempty _ _, (hB₁.1 x).image _]
    · exact (hB₂.1 y).image _
  · rintro (x | y)
    · by_cases hxa : x = a
      · subst hxa
        change ((perfectBinaryTree (n + 1)).induce
          (if x = x then insert .root (.left '' B₁ x) else .left '' B₁ x)).Connected
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        let S : Set (PerfectBinaryTreeVertex (n + 1)) := insert .root (.left '' B₁ x)
        have hadj : ((perfectBinaryTree (n + 1)).induce S).Adj
            ⟨.root, Set.mem_insert _ _⟩
            ⟨.left .root, Set.mem_insert_of_mem _ ⟨.root, ha, rfl⟩⟩ := by simp
        let lift := ((perfectBinaryTree (n + 1)).induceHomOfLE
          (Set.subset_insert .root (.left '' B₁ x))).toHom
        have toR : ∀ z : S, ((perfectBinaryTree (n + 1)).induce S).Reachable
            ⟨.root, Set.mem_insert _ _⟩ z := by
          rintro ⟨z, rfl | hz⟩
          · exact .refl _
          · exact hadj.reachable.trans
              (((hL_conn x).preconnected ⟨.left .root, .root, ha, rfl⟩ ⟨z, hz⟩).map lift)
        exact @Connected.mk _ _ (fun z₁ z₂ ↦ (toR z₁).symm.trans (toR z₂))
          ⟨⟨.root, Set.mem_insert _ _⟩⟩
      · change ((perfectBinaryTree (n + 1)).induce
          (if x = a then insert .root (.left '' B₁ x) else .left '' B₁ x)).Connected
        rw [ite_eq_right_iff.mpr fun h ↦ (hxa h).elim]
        exact hL_conn x
    · exact hR_conn y
  · rintro (x₁ | y₁) (x₂ | y₂) hne
    · have hne' : x₁ ≠ x₂ := fun h ↦ hne (congrArg Sum.inl h)
      rw [Set.disjoint_left]; intro z hz₁ hz₂; dsimp only [B] at hz₁ hz₂
      split_ifs at hz₁ with h1 <;> split_ifs at hz₂ with h2
      · exact hne' (h1.trans h2.symm)
      · rcases hz₁ with rfl | ⟨u, hu, rfl⟩ <;> rcases hz₂ with ⟨v, hv, h⟩ <;> cases h
        exact Set.disjoint_left.mp (hB₁.2.2.1 hne') hu hv
      · rcases hz₂ with rfl | ⟨v, hv, rfl⟩ <;> rcases hz₁ with ⟨u, hu, h⟩ <;> cases h
        exact Set.disjoint_left.mp (hB₁.2.2.1 hne') hu hv
      · rcases hz₁ with ⟨u, hu, rfl⟩; rcases hz₂ with ⟨v, hv, h⟩; cases h
        exact Set.disjoint_left.mp (hB₁.2.2.1 hne') hu hv
    · rw [Set.disjoint_left]; intro z hz₁ hz₂; dsimp only [B] at hz₁ hz₂; split_ifs at hz₁
      · rcases hz₁ with rfl | ⟨_, _, rfl⟩ <;> rcases hz₂ with ⟨_, _, h⟩ <;> cases h
      · rcases hz₁ with ⟨_, _, rfl⟩; rcases hz₂ with ⟨_, _, h⟩; cases h
    · rw [Set.disjoint_left]; intro z hz₁ hz₂; dsimp only [B] at hz₁ hz₂; split_ifs at hz₂
      · rcases hz₂ with rfl | ⟨_, _, rfl⟩ <;> rcases hz₁ with ⟨_, _, h⟩ <;> cases h
      · rcases hz₁ with ⟨_, _, rfl⟩; rcases hz₂ with ⟨_, _, h⟩; cases h
    · have hne' : y₁ ≠ y₂ := fun h ↦ hne (congrArg Sum.inr h)
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩; cases h
      exact Set.disjoint_left.mp (hB₂.2.2.1 hne') hu hv
  · rintro (x₁ | y₁) (x₂ | y₂) hadj
    · obtain ⟨u, hu, v, hv, huv⟩ := hB₁.2.2.2 hadj
      refine ⟨.left u, ?_, .left v, ?_, huv⟩ <;> dsimp only [B] <;> split_ifs
      exacts [Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩, ⟨u, hu, rfl⟩,
        Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩, ⟨v, hv, rfl⟩]
    · rcases hadj with ⟨rfl, rfl⟩
      exact ⟨.root, by simp [B], .right .root, ⟨.root, hb, rfl⟩, by simp⟩
    · rcases hadj with ⟨rfl, rfl⟩
      exact ⟨.right .root, ⟨.root, hb, rfl⟩, .root, by simp [B], by simp⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := hB₂.2.2.2 hadj
      exact ⟨.right u, ⟨u, hu, rfl⟩, .right v, ⟨v, hv, rfl⟩, huv⟩

private theorem exists_rooted_minorModel_perfectBinaryTree :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (T : SimpleGraph W),
      T.IsTree → Fintype.card W ≤ n → ∀ r : W,
        ∃ B : W → Set (PerfectBinaryTreeVertex n),
          IsMinorModel T (perfectBinaryTree n) B ∧ .root ∈ B r
  | 0, W, _, _, _, hcard, r => by
    have : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩; omega
  | n + 1, W, _, T, hT, hcard, r => by
    classical
    by_cases hsub : Fintype.card W ≤ 1
    · have hss : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hsub
      let S₀ : Set (PerfectBinaryTreeVertex (n + 1)) := {.root}
      have hconn₀ : ((perfectBinaryTree (n + 1)).induce S₀).Connected :=
        @Connected.mk _ _ (fun ⟨_, rfl⟩ ⟨_, rfl⟩ ↦ .refl _) ⟨⟨.root, rfl⟩⟩
      exact ⟨fun _ ↦ S₀, ⟨fun _ ↦ ⟨.root, rfl⟩, fun _ ↦ hconn₀,
        fun u v hne ↦ (hne (hss.elim u v)).elim,
        fun u v hadj ↦ (hadj.ne (hss.elim u v)).elim⟩, rfl⟩
    · obtain ⟨x, hxr⟩ := Fintype.exists_ne_of_one_lt_card (by omega) r
      obtain ⟨p⟩ := hT.1 r x
      cases p with
      | nil => exact (hxr rfl).elim
      | @cons _ c _ hadj _ =>
        have hcut := hT.isTreeCut_bridgeReachSet hadj
        have hl1 : Nat.card (T.bridgeReachSet r c) < Nat.card W := hcut.card_lt
        have hl2 : Nat.card ((T.bridgeReachSet r c)ᶜ : Set W) < Nat.card W := hcut.symm.card_lt
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hl1 hl2
        obtain ⟨B₁, hB₁, ha⟩ := exists_rooted_minorModel_perfectBinaryTree n _
          (hcut.isTree_left hT) (by omega) ⟨r, hcut.u_mem⟩
        obtain ⟨B₂, hB₂, hb⟩ := exists_rooted_minorModel_perfectBinaryTree n _
          (hcut.isTree_right hT) (by omega) ⟨c, hcut.v_notMem⟩
        obtain ⟨B', hB', hr'⟩ := minorModel_attachTree_perfectBinaryTree hB₁ ha hB₂ hb
        let φ := hcut.attachTreeIso.symm
        have hφ_model : IsMinorModel T
            (attachTree (T.induce _) (T.induce _) ⟨r, hcut.u_mem⟩ ⟨c, hcut.v_notMem⟩)
            (fun w ↦ {φ w}) :=
          ⟨fun w ↦ ⟨φ w, rfl⟩,
           fun w ↦ @Connected.mk _ _ (fun ⟨_, rfl⟩ ⟨_, rfl⟩ ↦ .refl _) ⟨⟨φ w, rfl⟩⟩,
           fun u v hne ↦ Set.disjoint_singleton.mpr (φ.injective.ne hne),
           fun {u v} huv ↦ ⟨φ u, rfl, φ v, rfl, φ.map_adj_iff.mpr huv⟩⟩
        refine ⟨fun w ↦ B' (φ w), ?_, ?_⟩
        · simpa using hφ_model.comp hB'
        · dsimp
          have hφr : φ r = .inl ⟨r, hcut.u_mem⟩ := hcut.attachTreeIso_symm_of_mem hcut.u_mem
          rwa [hφr]

private theorem isMinor_perfectBinaryTree_of_isAcyclic_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (F : SimpleGraph W),
      F.IsAcyclic → Fintype.card W ≤ n → IsMinor F (perfectBinaryTree n)
  | 0, W, _, F, _, hcard => by
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp (by omega)
    exact ⟨isEmptyElim, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u,
      fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩
  | n + 1, W, _, F, hF, hcard => by
    classical
    by_cases hne : Nonempty W
    · by_cases hconn : F.Connected
      · obtain ⟨r⟩ := hne
        obtain ⟨B, hB, -⟩ :=
          exists_rooted_minorModel_perfectBinaryTree (n + 1) F ⟨hconn, hF⟩ hcard r
        exact ⟨B, hB⟩
      · have _ : Nonempty W := hne
        obtain ⟨r⟩ := hne
        have hex_unreach : ∃ y : W, ¬ F.Reachable r y := by
          by_contra! hall; exact hconn ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩
        obtain ⟨y₀, hy₀⟩ := hex_unreach
        let U₁ : Set W := {w : W | F.Reachable r w}
        have hpos₁ : 1 ≤ Fintype.card U₁ := Fintype.card_pos_iff.mpr ⟨⟨r, .refl r⟩⟩
        have hpos₂ : 1 ≤ Fintype.card (U₁ᶜ : Set W) := Fintype.card_pos_iff.mpr ⟨⟨y₀, hy₀⟩⟩
        have hsum := card_subtype_add_card_compl U₁
        have hm₁ := isMinor_perfectBinaryTree_of_isAcyclic_aux n (F.induce U₁)
          (hF.induce U₁) (by omega)
        have hm₂ := isMinor_perfectBinaryTree_of_isAcyclic_aux n (F.induce U₁ᶜ)
          (hF.induce U₁ᶜ) (by omega)
        let hiso : F ≃g (F.induce U₁ ⊕g F.induce U₁ᶜ) :=
          { toFun := fun w ↦ if hw : w ∈ U₁ then .inl ⟨w, hw⟩ else .inr ⟨w, hw⟩
            invFun := Sum.elim Subtype.val Subtype.val
            left_inv := fun w ↦ by dsimp; split_ifs <;> rfl
            right_inv := by
              rintro (⟨w, hw⟩ | ⟨w, hw⟩)
              · simp [hw]
              · simp [show w ∉ U₁ from hw]
            map_rel_iff' := fun {u v} ↦ by
              dsimp; split_ifs with hu hv hv
              · rfl
              · simp only [not_adj_sum_inl_inr, false_iff]
                exact fun huv ↦ hv (hu.trans huv.reachable)
              · refine ⟨fun h ↦ (not_adj_sum_inl_inr _ _ h.symm).elim,
                  fun huv ↦ (hu (hv.trans huv.symm.reachable)).elim⟩
              · rfl }
        let hsum_emb : (perfectBinaryTree n ⊕g perfectBinaryTree n) ↪g
            perfectBinaryTree (n + 1) :=
          ⟨⟨Sum.elim .left .right, by
              rintro (u | u) (v | v) h
              · exact congrArg Sum.inl (PerfectBinaryTreeVertex.left.inj h)
              · cases h
              · cases h
              · exact congrArg Sum.inr (PerfectBinaryTreeVertex.right.inj h)⟩,
           by
             rintro (u | u) (v | v)
             · change (perfectBinaryTree (n + 1)).Adj (.left u) (.left v) ↔ _; simp
             · change (perfectBinaryTree (n + 1)).Adj (.left u) (.right v) ↔ _; simp
             · change (perfectBinaryTree (n + 1)).Adj (.right u) (.left v) ↔ _; simp
             · change (perfectBinaryTree (n + 1)).Adj (.right u) (.right v) ↔ _; simp⟩
        exact (hiso.isMinor_congr_left.mpr (IsMinor.sum hm₁ hm₂)).trans
          (Embedding.isMinor hsum_emb)
    · have : IsEmpty W := not_nonempty_iff.mp hne
      exact ⟨isEmptyElim, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u,
        fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩

/-- Every finite forest $F$ on $W$ is a graph minor of $BT_{|W|}$. -/
theorem isMinor_perfectBinaryTree_of_isAcyclic {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.IsAcyclic) : IsMinor F (perfectBinaryTree (Nat.card W)) := by
  let _ : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card]
  exact isMinor_perfectBinaryTree_of_isAcyclic_aux (Fintype.card W) F hF le_rfl

/-- **Forest minor omnivore**: every finite forest $F$ on $W$ is a graph minor of
$T_{|W| + 1}$. -/
theorem isMinor_completeTernaryTree_of_isAcyclic {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.IsAcyclic) : IsMinor F (completeTernaryTree (Nat.card W + 1)) :=
  (isMinor_perfectBinaryTree_of_isAcyclic hF).trans
    (Embedding.isMinor (completeTernaryTreeBranchEmb (Nat.card W) 0))

/-- A finite simple graph is acyclic if and only if it is a minor of $T_k$ for some
$k \in \mathbb{N}$. -/
theorem isAcyclic_iff_exists_isMinor_completeTernaryTree {W : Type*} [Finite W]
    {F : SimpleGraph W} :
    F.IsAcyclic ↔ ∃ k : ℕ, IsMinor F (completeTernaryTree k) := by
  refine ⟨fun hF ↦ ⟨Nat.card W + 1, isMinor_completeTernaryTree_of_isAcyclic hF⟩, ?_⟩
  rintro ⟨k, hmin⟩
  rw [isAcyclic_iff_not_isMinor_completeGraph_fin3]
  intro hK3
  exact (isAcyclic_iff_not_isMinor_completeGraph_fin3.mp (isAcyclic_completeTernaryTree k))
    (hK3.trans hmin)

private theorem degree_induce_le {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (U : Set W) [Fintype U] [DecidableRel (G.induce U).Adj] (u : U) :
    (G.induce U).degree u ≤ G.degree u.1 := by
  have hsub : ((G.induce U).neighborFinset u).map (Function.Embedding.subtype _) ⊆
      G.neighborFinset u.1 := by
    intro w hw; rcases Finset.mem_map.mp hw with ⟨z, hz, rfl⟩
    exact (G.mem_neighborFinset u.1 z.1).mpr ((G.induce U).mem_neighborFinset u z |>.mp hz)
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle

private theorem degree_induce_le_pred_of_adj_notMem {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (U : Set W) [Fintype U]
    [DecidableRel (G.induce U).Adj] (u : U) {v : W} (huv : G.Adj u.1 v) (hv : v ∉ U) :
    (G.induce U).degree u + 1 ≤ G.degree u.1 := by
  classical
  have hv_mem : v ∈ G.neighborFinset u.1 := (G.mem_neighborFinset u.1 v).mpr huv
  have hsub : ((G.induce U).neighborFinset u).map (Function.Embedding.subtype _) ⊆
      (G.neighborFinset u.1).erase v := by
    intro w hw; rcases Finset.mem_map.mp hw with ⟨z, hz, rfl⟩
    rw [Finset.mem_erase]
    exact ⟨fun hzv ↦ hv (hzv ▸ z.2),
      (G.mem_neighborFinset u.1 z.1).mpr ((G.induce U).mem_neighborFinset u z |>.mp hz)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map, card_neighborFinset_eq_degree, Finset.card_erase_of_mem hv_mem,
    card_neighborFinset_eq_degree] at hle
  have hpos : 1 ≤ G.degree u.1 := by
    rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv_mem⟩
  omega

private theorem eq_of_isTree_of_degree_zero {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] (hT : T.IsTree) {r : W} (hdeg0 : T.degree r = 0) (w : W) : w = r := by
  obtain ⟨p⟩ := hT.1 r w
  cases p with
  | nil => rfl
  | @cons _ c _ hadj _ =>
    have hc : c ∈ T.neighborFinset r := (T.mem_neighborFinset r c).mpr hadj
    have h0 : (T.neighborFinset r).card = 0 := by rwa [card_neighborFinset_eq_degree]
    rw [Finset.card_eq_zero.mp h0] at hc
    exact absurd hc (Finset.notMem_empty c)

private theorem exists_rooted_subcubic_emb_perfectBinaryTree (n : ℕ) :
    ∀ {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
      T.IsTree → Fintype.card W ≤ n → (∀ w : W, T.degree w ≤ 3) →
        ∀ (r : W), T.degree r ≤ 2 → ∃ e : T ↪g perfectBinaryTree n, e r = .root := by
  induction n with
  | zero =>
    intro W _ _ _ _ hcard _ r _
    have : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩; omega
  | succ n ih =>
    intro W _ T _ hT hcard hdeg3 r hdegr
    classical
    by_cases hdeg0 : T.degree r = 0
    · have hsub := eq_of_isTree_of_degree_zero hT hdeg0
      refine ⟨⟨⟨fun _ ↦ .root, fun u v _ ↦ (hsub u).trans (hsub v).symm⟩, fun {u v} ↦
        ⟨fun h ↦ ((perfectBinaryTree (n + 1)).loopless.irrefl .root h).elim,
         fun huv ↦ (huv.ne ((hsub u).trans (hsub v).symm)).elim⟩⟩, rfl⟩
    · have hpos_deg : 0 < (T.neighborFinset r).card := by
        rw [card_neighborFinset_eq_degree]; omega
      obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp hpos_deg
      have hadj : T.Adj r c := (T.mem_neighborFinset r c).mp hc_mem
      have hcut := hT.isTreeCut_bridgeReachSet hadj
      let S₁ : Set W := T.bridgeReachSet r c
      let S₂ : Set W := S₁ᶜ
      have hT₁ : (T.induce S₁).IsTree := hcut.isTree_left hT
      have hT₂ : (T.induce S₂).IsTree := hcut.isTree_right hT
      have hl1 : Nat.card S₁ < Nat.card W := hcut.card_lt
      have hl2 : Nat.card S₂ < Nat.card W := hcut.symm.card_lt
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hl1 hl2
      have hdeg_r₁ : (T.induce S₁).degree ⟨r, hcut.u_mem⟩ ≤ 1 := by
        have h := degree_induce_le_pred_of_adj_notMem T S₁ ⟨r, hcut.u_mem⟩ hadj hcut.v_notMem
        dsimp only at h; omega
      have hdeg_c₂ : (T.induce S₂).degree ⟨c, hcut.v_notMem⟩ ≤ 2 := by
        have h := degree_induce_le_pred_of_adj_notMem T S₂ ⟨c, hcut.v_notMem⟩ hadj.symm
          (show r ∉ S₂ from not_not.mpr hcut.u_mem)
        dsimp only at h; have := hdeg3 c; omega
      obtain ⟨e₂, he₂⟩ := ih (T.induce S₂) hT₂ (by omega)
        (fun u ↦ (degree_induce_le T S₂ u).trans (hdeg3 u.1)) ⟨c, hcut.v_notMem⟩ hdeg_c₂
      by_cases hdeg_r₁_0 : (T.induce S₁).degree ⟨r, hcut.u_mem⟩ = 0
      · have hsub₁ := eq_of_isTree_of_degree_zero hT₁ hdeg_r₁_0
        let emb_att : attachTree (T.induce S₁) (T.induce S₂)
            ⟨r, hcut.u_mem⟩ ⟨c, hcut.v_notMem⟩ ↪g perfectBinaryTree (n + 1) :=
          ⟨⟨Sum.elim (fun _ ↦ .root) (fun y ↦ .right (e₂ y)), by
              rintro (x₁ | y₁) (x₂ | y₂) h
              · exact congrArg Sum.inl ((hsub₁ x₁).trans (hsub₁ x₂).symm)
              · cases h
              · cases h
              · exact congrArg Sum.inr (e₂.injective (PerfectBinaryTreeVertex.right.inj h))⟩,
           by
             rintro (x₁ | y₁) (x₂ | y₂)
             · change (perfectBinaryTree (n + 1)).Adj .root .root ↔ (T.induce S₁).Adj x₁ x₂
               simp only [(perfectBinaryTree (n + 1)).loopless.irrefl, false_iff]
               intro h
               exact SimpleGraph.Adj.ne h ((hsub₁ x₁).trans (hsub₁ x₂).symm)
             · change (perfectBinaryTree (n + 1)).Adj .root (.right (e₂ y₂)) ↔
                 x₁ = ⟨r, hcut.u_mem⟩ ∧ y₂ = ⟨c, hcut.v_notMem⟩
               simp only [perfectBinaryTree_adj_root_iff, reduceCtorEq,
                 PerfectBinaryTreeVertex.right.injEq, false_or]
               exact ⟨fun hy ↦ ⟨hsub₁ x₁, e₂.injective (hy.trans he₂.symm)⟩,
                 fun ⟨_, hy⟩ ↦ hy ▸ he₂⟩
             · change (perfectBinaryTree (n + 1)).Adj (.right (e₂ y₁)) .root ↔
                 y₁ = ⟨c, hcut.v_notMem⟩ ∧ x₂ = ⟨r, hcut.u_mem⟩
               simp only [perfectBinaryTree_adj_right_root]
               exact ⟨fun hy ↦ ⟨e₂.injective (hy.trans he₂.symm), hsub₁ x₂⟩,
                 fun ⟨hy, _⟩ ↦ hy ▸ he₂⟩
             · change (perfectBinaryTree (n + 1)).Adj (.right (e₂ y₁)) (.right (e₂ y₂)) ↔
                 (T.induce S₂).Adj y₁ y₂
               simp only [perfectBinaryTree_adj_right_right]
               exact e₂.map_rel_iff⟩
        refine ⟨hcut.attachTreeIso.symm.toEmbedding.trans emb_att, ?_⟩
        change emb_att (hcut.attachTreeIso.symm r) = .root
        rw [hcut.attachTreeIso_symm_of_mem hcut.u_mem]; rfl
      · have hpos₁ : 0 < ((T.induce S₁).neighborFinset ⟨r, hcut.u_mem⟩).card := by
          rw [card_neighborFinset_eq_degree]; omega
        obtain ⟨d, hd_mem⟩ := Finset.card_pos.mp hpos₁
        have hadj_d : (T.induce S₁).Adj ⟨r, hcut.u_mem⟩ d :=
          ((T.induce S₁).mem_neighborFinset _ _).mp hd_mem
        have hcut₁ := hT₁.isTreeCut_bridgeReachSet hadj_d
        let Q₂ : Set S₁ := ((T.induce S₁).bridgeReachSet ⟨r, hcut.u_mem⟩ d)ᶜ
        have hlQ₂ : Nat.card Q₂ < Nat.card S₁ := hcut₁.symm.card_lt
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlQ₂
        have hdeg_rQ₁ : ((T.induce S₁).induce
            ((T.induce S₁).bridgeReachSet ⟨r, hcut.u_mem⟩ d)).degree
            ⟨⟨r, hcut.u_mem⟩, hcut₁.u_mem⟩ = 0 := by
          have h := degree_induce_le_pred_of_adj_notMem (T.induce S₁) _
            ⟨⟨r, hcut.u_mem⟩, hcut₁.u_mem⟩ hadj_d hcut₁.v_notMem
          dsimp only at h; omega
        have hsubQ₁ := eq_of_isTree_of_degree_zero (hcut₁.isTree_left hT₁) hdeg_rQ₁
        have hdeg_dQ₂ : ((T.induce S₁).induce Q₂).degree ⟨d, hcut₁.v_notMem⟩ ≤ 2 := by
          have h := degree_induce_le_pred_of_adj_notMem (T.induce S₁) Q₂ ⟨d, hcut₁.v_notMem⟩
            hadj_d.symm (show ⟨r, hcut.u_mem⟩ ∉ Q₂ from not_not.mpr hcut₁.u_mem)
          dsimp only at h; have := (degree_induce_le T S₁ d).trans (hdeg3 d.1); omega
        obtain ⟨e₁, he₁⟩ := ih ((T.induce S₁).induce Q₂) (hcut₁.isTree_right hT₁) (by omega)
          (fun u ↦ (degree_induce_le (T.induce S₁) Q₂ u).trans
            ((degree_induce_le T S₁ u.1).trans (hdeg3 u.1.1)))
          ⟨d, hcut₁.v_notMem⟩ hdeg_dQ₂
        let g₁ : S₁ → PerfectBinaryTreeVertex (n + 1) := fun x ↦
          match hcut₁.attachTreeIso.symm x with
          | .inl _ => .root
          | .inr y => .left (e₁ y)
        let emb_att : attachTree (T.induce S₁) (T.induce S₂)
            ⟨r, hcut.u_mem⟩ ⟨c, hcut.v_notMem⟩ ↪g perfectBinaryTree (n + 1) :=
          ⟨⟨Sum.elim g₁ (fun y ↦ .right (e₂ y)), by
              rintro (x₁ | y₁) (x₂ | y₂) h
              · dsimp only [Sum.elim_inl, g₁] at h
                rcases hx₁ : hcut₁.attachTreeIso.symm x₁ with z₁ | z₁ <;>
                  rcases hx₂ : hcut₁.attachTreeIso.symm x₂ with z₂ | z₂ <;> rw [hx₁, hx₂] at h
                · have hz : z₁ = z₂ := (hsubQ₁ z₁).trans (hsubQ₁ z₂).symm
                  exact congrArg Sum.inl
                    (hcut₁.attachTreeIso.symm.injective (hx₁.trans (hz ▸ hx₂.symm)))
                · cases h
                · cases h
                · have hz := e₁.injective (PerfectBinaryTreeVertex.left.inj h)
                  exact congrArg Sum.inl
                    (hcut₁.attachTreeIso.symm.injective (hx₁.trans (hz ▸ hx₂.symm)))
              · dsimp only [Sum.elim_inl, Sum.elim_inr, g₁] at h
                rcases hx₁ : hcut₁.attachTreeIso.symm x₁ with _ | _ <;> rw [hx₁] at h <;> cases h
              · dsimp only [Sum.elim_inl, Sum.elim_inr, g₁] at h
                rcases hx₂ : hcut₁.attachTreeIso.symm x₂ with _ | _ <;> rw [hx₂] at h <;> cases h
              · exact congrArg Sum.inr (e₂.injective (PerfectBinaryTreeVertex.right.inj h))⟩,
           by
             rintro (x₁ | y₁) (x₂ | y₂)
             · change (perfectBinaryTree (n + 1)).Adj (g₁ x₁) (g₁ x₂) ↔ (T.induce S₁).Adj x₁ x₂
               rw [← hcut₁.attachTreeIso.symm.map_rel_iff]
               dsimp only [g₁]
               rcases hx₁ : hcut₁.attachTreeIso.symm x₁ with z₁ | z₁ <;>
                 rcases hx₂ : hcut₁.attachTreeIso.symm x₂ with z₂ | z₂ <;> dsimp only
               · simp only [(perfectBinaryTree (n + 1)).loopless.irrefl, attachTree_adj, false_iff]
                 intro h
                 exact SimpleGraph.Adj.ne h ((hsubQ₁ z₁).trans (hsubQ₁ z₂).symm)
               · simp only [perfectBinaryTree_adj_root_iff, PerfectBinaryTreeVertex.left.injEq,
                   reduceCtorEq, or_false, attachTree_adj]
                 exact ⟨fun hz ↦ ⟨hsubQ₁ z₁, e₁.injective (hz.trans he₁.symm)⟩,
                   fun ⟨_, hz⟩ ↦ hz ▸ he₁⟩
               · simp only [perfectBinaryTree_adj_left_root, attachTree_adj]
                 exact ⟨fun hz ↦ ⟨e₁.injective (hz.trans he₁.symm), hsubQ₁ z₂⟩,
                   fun ⟨hz, _⟩ ↦ hz ▸ he₁⟩
               · simp only [perfectBinaryTree_adj_left_left, attachTree_adj]
                 exact e₁.map_rel_iff
             · change (perfectBinaryTree (n + 1)).Adj (g₁ x₁) (.right (e₂ y₂)) ↔
                 x₁ = ⟨r, hcut.u_mem⟩ ∧ y₂ = ⟨c, hcut.v_notMem⟩
               dsimp only [g₁]
               rcases hx₁ : hcut₁.attachTreeIso.symm x₁ with z₁ | z₁ <;> dsimp only
               · simp only [perfectBinaryTree_adj_root_iff, reduceCtorEq,
                   PerfectBinaryTreeVertex.right.injEq, false_or]
                 have hx₁_eq : x₁ = ⟨r, hcut.u_mem⟩ := by
                   have h := congrArg hcut₁.attachTreeIso hx₁
                   rw [RelIso.apply_symm_apply, hsubQ₁ z₁] at h; exact h
                 exact ⟨fun hy ↦ ⟨hx₁_eq, e₂.injective (hy.trans he₂.symm)⟩,
                   fun ⟨_, hy⟩ ↦ hy ▸ he₂⟩
               · simp only [not_perfectBinaryTree_adj_left_right, false_iff]
                 rintro ⟨rfl, -⟩
                 rw [hcut₁.attachTreeIso_symm_of_mem hcut₁.u_mem] at hx₁; cases hx₁
             · change (perfectBinaryTree (n + 1)).Adj (.right (e₂ y₁)) (g₁ x₂) ↔
                 y₁ = ⟨c, hcut.v_notMem⟩ ∧ x₂ = ⟨r, hcut.u_mem⟩
               dsimp only [g₁]
               rcases hx₂ : hcut₁.attachTreeIso.symm x₂ with z₂ | z₂ <;> dsimp only
               · simp only [perfectBinaryTree_adj_right_root]
                 have hx₂_eq : x₂ = ⟨r, hcut.u_mem⟩ := by
                   have h := congrArg hcut₁.attachTreeIso hx₂
                   rw [RelIso.apply_symm_apply, hsubQ₁ z₂] at h; exact h
                 exact ⟨fun hy ↦ ⟨e₂.injective (hy.trans he₂.symm), hx₂_eq⟩,
                   fun ⟨hy, _⟩ ↦ hy ▸ he₂⟩
               · simp only [not_perfectBinaryTree_adj_right_left, false_iff]
                 rintro ⟨-, rfl⟩
                 rw [hcut₁.attachTreeIso_symm_of_mem hcut₁.u_mem] at hx₂; cases hx₂
             · change (perfectBinaryTree (n + 1)).Adj (.right (e₂ y₁)) (.right (e₂ y₂)) ↔
                 (T.induce S₂).Adj y₁ y₂
               simp only [perfectBinaryTree_adj_right_right]
               exact e₂.map_rel_iff⟩
        refine ⟨hcut.attachTreeIso.symm.toEmbedding.trans emb_att, ?_⟩
        change emb_att (hcut.attachTreeIso.symm r) = .root
        rw [hcut.attachTreeIso_symm_of_mem hcut.u_mem]
        change g₁ ⟨r, hcut.u_mem⟩ = .root
        dsimp only [g₁]
        rw [hcut₁.attachTreeIso_symm_of_mem hcut₁.u_mem]

private theorem nonempty_embedding_perfectBinaryTree_subcubic_aux (n : ℕ) :
    ∀ {W : Type*} [Fintype W] (F : SimpleGraph W) [DecidableRel F.Adj],
      F.IsAcyclic → Fintype.card W ≤ n → (∀ w : W, F.degree w ≤ 3) →
        Nonempty (F ↪g perfectBinaryTree n) := by
  induction n with
  | zero =>
    intro W _ F _ _ hcard _
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp (by omega)
    exact ⟨⟨⟨isEmptyElim, fun u ↦ isEmptyElim u⟩, fun {u} ↦ isEmptyElim u⟩⟩
  | succ n ih =>
    intro W _ F _ hF hcard hdeg
    classical
    by_cases hne : Nonempty W
    · by_cases hconn : F.Connected
      · have hT : F.IsTree := ⟨hconn, hF⟩
        have hex_leaf : ∃ r : W, F.degree r ≤ 1 := by
          by_contra! hall
          have hsum : ∑ _w : W, 2 ≤ ∑ w : W, F.degree w :=
            Finset.sum_le_sum fun w _ ↦ hall w
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
          have hshake := F.sum_degrees_eq_twice_card_edges
          have htree_card := (isTree_iff_connected_and_card.mp hT).2
          rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card] at htree_card
          omega
        obtain ⟨r, hr⟩ := hex_leaf
        obtain ⟨e, -⟩ := exists_rooted_subcubic_emb_perfectBinaryTree (n + 1) F hT hcard hdeg r
          (by omega)
        exact ⟨e⟩
      · have _ : Nonempty W := hne
        obtain ⟨r⟩ := hne
        have hex_unreach : ∃ y : W, ¬ F.Reachable r y := by
          by_contra! hall; exact hconn ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩
        obtain ⟨y₀, hy₀⟩ := hex_unreach
        let U₁ : Set W := {w : W | F.Reachable r w}
        have hpos₁ : 1 ≤ Fintype.card U₁ := Fintype.card_pos_iff.mpr ⟨⟨r, .refl r⟩⟩
        have hpos₂ : 1 ≤ Fintype.card (U₁ᶜ : Set W) := Fintype.card_pos_iff.mpr ⟨⟨y₀, hy₀⟩⟩
        have hsum := card_subtype_add_card_compl U₁
        obtain ⟨e₁⟩ := ih (F.induce U₁) (hF.induce U₁) (by omega)
          (fun u ↦ (degree_induce_le F U₁ u).trans (hdeg u.1))
        obtain ⟨e₂⟩ := ih (F.induce U₁ᶜ) (hF.induce U₁ᶜ) (by omega)
          (fun u ↦ (degree_induce_le F U₁ᶜ u).trans (hdeg u.1))
        let f : W → PerfectBinaryTreeVertex (n + 1) :=
          fun w ↦ if hw : w ∈ U₁ then .left (e₁ ⟨w, hw⟩) else .right (e₂ ⟨w, hw⟩)
        refine ⟨⟨⟨f, fun u v huv ↦ by
            dsimp only [f] at huv
            by_cases hu : u ∈ U₁ <;> by_cases hv : v ∈ U₁ <;>
              simp only [hu, hv, ↓reduceDIte] at huv
            · exact congrArg Subtype.val (e₁.injective (PerfectBinaryTreeVertex.left.inj huv))
            · cases huv
            · cases huv
            · exact congrArg Subtype.val (e₂.injective (PerfectBinaryTreeVertex.right.inj huv))⟩,
          fun {u v} ↦ by
            change (perfectBinaryTree (n + 1)).Adj (f u) (f v) ↔ F.Adj u v
            dsimp only [f]
            by_cases hu : u ∈ U₁ <;> by_cases hv : v ∈ U₁ <;>
              simp only [hu, hv, ↓reduceDIte]
            · simp only [perfectBinaryTree_adj_left_left]; exact e₁.map_rel_iff
            · simp only [not_perfectBinaryTree_adj_left_right, false_iff]
              exact fun huv ↦ hv (hu.trans huv.reachable)
            · simp only [not_perfectBinaryTree_adj_right_left, false_iff]
              exact fun huv ↦ hu (hv.trans huv.symm.reachable)
            · simp only [perfectBinaryTree_adj_right_right]; exact e₂.map_rel_iff⟩⟩
    · have : IsEmpty W := not_nonempty_iff.mp hne
      exact ⟨{ toFun := isEmptyElim, inj' := fun u ↦ isEmptyElim u,
               map_rel_iff' := fun {u} ↦ isEmptyElim u }⟩

/-- Every finite subcubic forest $F$ (`F.IsAcyclic` and `F.maxDegree ≤ 3`) embeds as an induced
subgraph into $BT_{|W|}$. -/
theorem nonempty_embedding_perfectBinaryTree_of_isAcyclic_of_maxDegree_le {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (hF : F.IsAcyclic) (hdeg : F.maxDegree ≤ 3) :
    Nonempty (F ↪g perfectBinaryTree (Fintype.card W)) :=
  nonempty_embedding_perfectBinaryTree_subcubic_aux (Fintype.card W) F hF le_rfl
    fun w ↦ (F.degree_le_maxDegree w).trans hdeg

/-- **Subcubic forest induced-embedding omnivore**: every finite subcubic forest $F$ embeds as an
induced subgraph into $T_{|W| + 1}$. -/
theorem nonempty_embedding_completeTernaryTree_of_isAcyclic_of_maxDegree_le {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (hF : F.IsAcyclic) (hdeg : F.maxDegree ≤ 3) :
    Nonempty (F ↪g completeTernaryTree (Fintype.card W + 1)) := by
  obtain ⟨e⟩ := nonempty_embedding_perfectBinaryTree_of_isAcyclic_of_maxDegree_le hF hdeg
  exact ⟨e.trans (completeTernaryTreeBranchEmb (Fintype.card W) 0)⟩

end SimpleGraph

/-! ### Section 5: Multigraph Subcubic Forests, $\{\theta_2, K_{1,4}\}$ Obstructions & Omnivore -/

namespace Graph

section SubcubicForest

variable {α β : Type*}

/-- A multigraph $G$ is a *subcubic forest* if it is simple (loopless with no parallel edges), its
underlying simple graph is acyclic, and every vertex has at most $3$ incident edges. -/
@[expose] def IsSubcubicForest (G : Graph α β) : Prop :=
  G.Simple ∧ G.toSimpleGraph.IsAcyclic ∧ ∀ v ∈ V(G), (G.incidenceSet v).encard ≤ 3

lemma isSubcubicForest_def (G : Graph α β) :
    G.IsSubcubicForest =
      (G.Simple ∧ G.toSimpleGraph.IsAcyclic ∧ ∀ v ∈ V(G), (G.incidenceSet v).encard ≤ 3) := rfl

@[simp] theorem isSubcubicForest_iff {G : Graph α β} :
    G.IsSubcubicForest ↔
      G.Simple ∧ G.toSimpleGraph.IsAcyclic ∧ ∀ v ∈ V(G), (G.incidenceSet v).encard ≤ 3 := Iff.rfl

/-- On finite-vertex, finite-edge multigraphs, `Graph.IsSubcubicForest` is equivalent to
`G.Simple ∧ G.toSimpleGraph.IsAcyclic ∧ G.edgeDegree ≤ 3`. -/
theorem isSubcubicForest_of_finite_iff {G : Graph α β} [Finite V(G)] [Finite E(G)] :
    G.IsSubcubicForest ↔ G.Simple ∧ G.toSimpleGraph.IsAcyclic ∧ G.edgeDegree ≤ 3 := by
  rw [isSubcubicForest_iff, edgeDegree_le_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  have hfin : (G.incidenceSet v).Finite :=
    (Set.finite_coe_iff.mp (inferInstance : Finite E(G))).subset fun e he ↦ he.edge_mem
  rw [← hfin.cast_ncard_eq, ← incidenceCount_def]; exact_mod_cast Iff.rfl

/-- For a finite simple graph $F$, `Graph.ofSimpleGraph F` is a subcubic forest if and only if
$F$ is acyclic and `F.maxDegree ≤ 3`. -/
theorem isSubcubicForest_ofSimpleGraph_iff {W : Type*} [Fintype W] (F : SimpleGraph W)
    [DecidableRel F.Adj] :
    (Graph.ofSimpleGraph F).IsSubcubicForest ↔ F.IsAcyclic ∧ F.maxDegree ≤ 3 := by
  have hS : (Graph.ofSimpleGraph F).Simple :=
    { not_isLoopAt := fun e x h ↦ by
        rw [IsLoopAt, ofSimpleGraph_isLink] at h
        exact F.loopless.irrefl x (F.mem_edgeSet.mp (h.1 ▸ h.2))
      eq_of_isLink := fun e₁ e₂ x y h₁ h₂ ↦ by
        rw [ofSimpleGraph_isLink] at h₁ h₂; exact h₁.1.trans h₂.1.symm }
  have _ : Finite V(Graph.ofSimpleGraph F) := Set.finite_univ
  have _ : Finite E(Graph.ofSimpleGraph F) :=
    Finite.of_equiv F.edgeSet (Graph.ofSimpleGraphEdgeSetEquiv F).symm
  rw [isSubcubicForest_of_finite_iff, edgeDegree_ofSimpleGraph]
  exact ⟨fun ⟨_, hacyc, hdeg⟩ ↦ ⟨(Graph.toSimpleGraphOfSimpleGraphIso F).isAcyclic_iff.mp hacyc,
    hdeg⟩, fun ⟨hacyc, hdeg⟩ ↦ ⟨hS, (Graph.toSimpleGraphOfSimpleGraphIso F).isAcyclic_iff.mpr hacyc,
      hdeg⟩⟩

/-- Every complete ternary tree $T_k$ is a subcubic forest when viewed as a multigraph. -/
theorem isSubcubicForest_completeTernaryTree (k : ℕ) :
    (Graph.ofSimpleGraph (SimpleGraph.completeTernaryTree k)).IsSubcubicForest :=
  (isSubcubicForest_ofSimpleGraph_iff _).mpr
    ⟨SimpleGraph.isAcyclic_completeTernaryTree k, SimpleGraph.maxDegree_completeTernaryTree_le k⟩

private lemma bananaFin2_isLink {e a b : Fin 2} (h : (bananaFinGraph 2).graph.IsLink e a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  change (Graph.banana (0 : Fin 2) (1 : Fin 2) (Set.univ : Set (Fin 2))).IsLink e a b at h
  exact ((banana_isLink 0 1 Set.univ e a b).mp h).2

/-- **Forbidden-immersion characterization of simple forests**: a loopless multigraph $G$ excludes
the $2$-banana $\theta_2$ (`bananaFinGraph 2`) as an immersion if and only if $G$ is simple and
`G.toSimpleGraph` is acyclic. -/
theorem not_hasImmersion_bananaFinGraph_two_iff {G : Graph α β} [G.Loopless] :
    ¬ G.HasImmersion (bananaFinGraph 2).graph ↔ G.Simple ∧ G.toSimpleGraph.IsAcyclic := by
  classical
  refine ⟨fun hn ↦ ?_, fun ⟨hS, hacyc⟩ himm ↦ ?_⟩
  · have hS : G.Simple :=
      { eq_of_isLink := fun e₁ e₂ x y h₁ h₂ ↦ by
          by_contra hne; apply hn
          have hxy : x ≠ y := h₁.ne
          let φ : (bananaFinGraph 2).graph.Hom G :=
            { vertexFun := fun i ↦ if i.1 = 0 then ⟨x, h₁.left_mem⟩ else ⟨y, h₁.right_mem⟩
              edgeFun := fun e ↦ if e.1 = 0 then ⟨e₁, h₁.edge_mem⟩ else ⟨e₂, h₂.edge_mem⟩
              map_isLink := fun e a b h ↦ by
                rcases bananaFin2_isLink h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  fin_cases e <;> simp [h₁, h₁.symm, h₂, h₂.symm] }
          refine φ.hasImmersion ?_ ?_
          · rintro ⟨a, ha⟩ ⟨b, hb⟩ heq; have hval := congrArg Subtype.val heq
            fin_cases a <;> fin_cases b <;> dsimp [φ] at hval
            exacts [rfl, (hxy hval).elim, (hxy hval.symm).elim, rfl]
          · rintro ⟨a, ha⟩ ⟨b, hb⟩ heq; have hval := congrArg Subtype.val heq
            fin_cases a <;> fin_cases b <;> dsimp [φ] at hval
            exacts [rfl, (hne hval).elim, (hne hval.symm).elim, rfl] }
    refine ⟨hS, ?_⟩; by_contra hnot_acyc
    have hn' : ¬ (Graph.ofSimpleGraph G.toSimpleGraph).HasImmersion (bananaFinGraph 2).graph :=
      fun h ↦ hn ((G.ofSimpleGraphToSimpleGraphIso.hasImmersion_congr_right).mp h)
    apply hn'
    rw [SimpleGraph.IsAcyclic] at hnot_acyc; push Not at hnot_acyc
    obtain ⟨u, c, hc⟩ := hnot_acyc
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ v _ hadj p =>
      have huv : u ≠ v := hadj.ne
      have htr := hc.isTrail
      rw [SimpleGraph.Walk.isTrail_cons] at htr
      obtain ⟨hp_trail, hnot_mem⟩ := htr
      let f : V((bananaFinGraph 2).graph) → V(Graph.ofSimpleGraph G.toSimpleGraph) :=
        fun i ↦ if i.1 = 0 then ⟨u, trivial⟩ else ⟨v, trivial⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ heq; have hval := congrArg Subtype.val heq
        fin_cases a <;> fin_cases b <;> dsimp [f] at hval
        exacts [rfl, (huv hval).elim, (huv hval.symm).elim, rfl]
      let q₀ := (SimpleGraph.Walk.cons hadj .nil).toGraph
      let q₁ := p.reverse.toGraph
      let P : ∀ (e : E((bananaFinGraph 2).graph)) (a b : V((bananaFinGraph 2).graph)),
          (bananaFinGraph 2).graph.IsLink e.1 a.1 b.1 →
            (Graph.ofSimpleGraph G.toSimpleGraph).Walk (f a).1 (f b).1 := fun e a b h ↦
        have hlink := bananaFin2_isLink h
        if e.1 = 0 then
          if hab : a.1 = 0 ∧ b.1 = 1 then q₀.copy (by simp [f, hab.1]) (by simp [f, hab.2])
          else
            have hba := hlink.resolve_left hab
            q₀.reverse.copy (by simp [f, hba.1]) (by simp [f, hba.2])
        else
          if hab : a.1 = 0 ∧ b.1 = 1 then q₁.copy (by simp [f, hab.1]) (by simp [f, hab.2])
          else
            have hba := hlink.resolve_left hab
            q₁.reverse.copy (by simp [f, hba.1]) (by simp [f, hba.2])
      refine ⟨f, IsImmersion.of_unsymmetrized hf_inj P (fun e a b h ↦ ?_)
        (fun e₁ e₂ hne x₁ y₁ x₂ y₂ h₁ h₂ z hz₁ hz₂ ↦ ?_)⟩
      · dsimp only [P]; split_ifs
        · rw [Walk.isTrail_copy, SimpleGraph.Walk.isTrail_toGraph_iff]; simp
        · rw [Walk.isTrail_copy, Walk.isTrail_reverse, SimpleGraph.Walk.isTrail_toGraph_iff]; simp
        · rw [Walk.isTrail_copy, SimpleGraph.Walk.isTrail_toGraph_iff]; exact hp_trail.reverse
        · rw [Walk.isTrail_copy, Walk.isTrail_reverse, SimpleGraph.Walk.isTrail_toGraph_iff]
          exact hp_trail.reverse
      · have hedges0 : ∀ (e : E((bananaFinGraph 2).graph)), e.1 = 0 → ∀ x y h,
            z ∈ (P e x y h).edges → z = s(u, v) := by
          intro e he0 x y h hz; dsimp only [P] at hz; simp only [he0, ↓reduceIte] at hz
          split_ifs at hz <;> simpa [Walk.edges_copy, q₀, Sym2.eq_swap] using hz
        have hedges1 : ∀ (e : E((bananaFinGraph 2).graph)), e.1 ≠ 0 → ∀ x y h,
            z ∈ (P e x y h).edges → z ∈ p.edges := by
          intro e he1 x y h hz; dsimp only [P] at hz; simp only [he1, ↓reduceIte] at hz
          split_ifs at hz <;> simpa [Walk.edges_copy, q₁] using hz
        by_cases he₁ : e₁.1 = 0 <;> by_cases he₂ : e₂.1 = 0
        · exact hne (Subtype.ext (he₁.trans he₂.symm))
        · exact hnot_mem (hedges0 e₁ he₁ _ _ h₁ hz₁ ▸ hedges1 e₂ he₂ _ _ h₂ hz₂)
        · exact hnot_mem (hedges0 e₂ he₂ _ _ h₂ hz₂ ▸ hedges1 e₁ he₁ _ _ h₁ hz₁)
        · have hlt₁ : e₁.1.1 < 2 := e₁.1.isLt
          have hlt₂ : e₂.1.1 < 2 := e₂.1.isLt
          have hnz₁ : e₁.1.1 ≠ 0 := fun h ↦ he₁ (Fin.ext h)
          have hnz₂ : e₂.1.1 ≠ 0 := fun h ↦ he₂ (Fin.ext h)
          exact hne (Subtype.ext (Fin.ext (by omega)))
  · have himm' : (Graph.ofSimpleGraph G.toSimpleGraph).HasImmersion (bananaFinGraph 2).graph :=
      (G.ofSimpleGraphToSimpleGraphIso.hasImmersion_congr_right).mpr himm
    rcases himm' with ⟨f, hf_inj, P, -, -, hdisj⟩
    let v₀ : V((bananaFinGraph 2).graph) := ⟨0, (bananaFinGraph 2).mem_vertexSet 0⟩
    let v₁ : V((bananaFinGraph 2).graph) := ⟨1, (bananaFinGraph 2).mem_vertexSet 1⟩
    let ed₀ : E((bananaFinGraph 2).graph) := ⟨0, (bananaFinGraph 2).mem_edgeSet 0⟩
    let ed₁ : E((bananaFinGraph 2).graph) := ⟨1, (bananaFinGraph 2).mem_edgeSet 1⟩
    have huv : (f v₀).1 ≠ (f v₁).1 := fun heq ↦
      absurd (congrArg Subtype.val (hf_inj (Subtype.ext heq))) (by decide)
    have hl₀ : (bananaFinGraph 2).graph.IsLink 0 0 1 :=
      (banana_isLink 0 1 Set.univ 0 0 1).mpr ⟨Set.mem_univ _, .inl ⟨rfl, rfl⟩⟩
    have hl₁ : (bananaFinGraph 2).graph.IsLink 1 0 1 :=
      (banana_isLink 0 1 Set.univ 1 0 1).mpr ⟨Set.mem_univ _, .inl ⟨rfl, rfl⟩⟩
    let w₀ := (P ed₀ v₀ v₁ hl₀).toSimpleGraph; let w₁ := (P ed₁ v₀ v₁ hl₁).toSimpleGraph
    let q₀ := w₀.toPath; let q₁ := w₁.toPath
    have hq_eq : q₀.val = q₁.val :=
      congrArg Subtype.val ((hacyc.subsingleton_path (f v₀).1 (f v₁).1).elim q₀ q₁)
    obtain ⟨z, _, _, hq⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne huv q₀.val
    have he₀ : s((f v₀).1, z) ∈ w₀.edges :=
      SimpleGraph.Walk.edges_toPath_subset_edges w₀ (by simp [q₀, hq])
    have he₁ : s((f v₀).1, z) ∈ w₁.edges :=
      SimpleGraph.Walk.edges_toPath_subset_edges w₁ (by simp [q₁, ← hq_eq, hq])
    rw [Graph.Walk.edges_toSimpleGraph] at he₀ he₁
    exact hdisj ed₀ ed₁ (by decide) v₀ v₁ v₀ v₁ hl₀ hl₁ he₀ he₁

/-- **Forbidden-immersion theorem for subcubic forests**: a finite loopless multigraph $G$ is a
subcubic forest if and only if $G$ excludes both $\theta_2$ (`bananaFinGraph 2`) and $K_{1,4}$
(`starFinGraph 4`) as immersions. -/
theorem isSubcubicForest_iff_not_hasImmersion {G : Graph α β} [G.Loopless]
    [Finite V(G)] [Finite E(G)] :
    G.IsSubcubicForest ↔
      ¬ G.HasImmersion (bananaFinGraph 2).graph ∧ ¬ G.HasImmersion (starFinGraph 4).graph := by
  classical
  rw [isSubcubicForest_of_finite_iff, not_hasImmersion_bananaFinGraph_two_iff]
  refine ⟨fun ⟨hS, hacyc, hdeg⟩ ↦ ⟨⟨hS, hacyc⟩, fun hstar ↦ ?_⟩,
    fun ⟨⟨hS, hacyc⟩, hnstar⟩ ↦ ⟨hS, hacyc, ?_⟩⟩
  · have hle := hstar.edgeDegree_le; rw [edgeDegree_starGraph 4] at hle; omega
  · let _ : Fintype V(G) := Fintype.ofFinite V(G)
    have hdeg_eq : G.edgeDegree = G.toSimpleGraph.maxDegree := by
      rw [← G.ofSimpleGraphToSimpleGraphIso.edgeDegree_eq, edgeDegree_ofSimpleGraph]
    rw [hdeg_eq]; apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v; by_contra! hgt; apply hnstar
    rw [← G.ofSimpleGraphToSimpleGraphIso.hasImmersion_congr_right]
    have hcard4 : 4 ≤ (G.toSimpleGraph.neighborFinset v).card := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard4
    let eqv : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    have hmem : ∀ j : Fin 4, G.toSimpleGraph.Adj v (eqv j).1 := fun j ↦
      (G.toSimpleGraph.mem_neighborFinset v (eqv j).1).mp (hS_sub (eqv j).2)
    let φ : (starFinGraph 4).graph.Hom (Graph.ofSimpleGraph G.toSimpleGraph) :=
      { vertexFun := fun i ↦ Fin.cases ⟨v, trivial⟩ (fun j ↦ ⟨(eqv j).1, trivial⟩) i.1
        edgeFun := fun e ↦ ⟨s(v, (eqv e.1).1), G.toSimpleGraph.mem_edgeSet.mpr (hmem e.1)⟩
        map_isLink := fun e a b h ↦ by
          rcases (starGraph_isLink 4 e a b).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · dsimp; rw [ofSimpleGraph_isLink]; exact ⟨rfl, G.toSimpleGraph.mem_edgeSet.mpr (hmem e)⟩
          · dsimp; rw [ofSimpleGraph_isLink]
            exact ⟨Sym2.eq_swap, G.toSimpleGraph.mem_edgeSet.mpr (hmem e)⟩ }
    refine φ.hasImmersion ?_ ?_
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
      have hval := congrArg Subtype.val heq
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩ <;> dsimp [φ] at hval
      · rfl
      · exact ((G.toSimpleGraph.loopless.irrefl v) (hval ▸ hmem j)).elim
      · exact ((G.toSimpleGraph.loopless.irrefl v) (hval.symm ▸ hmem i)).elim
      · exact Subtype.ext (congrArg Fin.succ (eqv.injective (Subtype.ext hval)))
    · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
      rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp heq) with ⟨-, h12⟩ | ⟨hv1, hv2⟩
      · exact Subtype.ext (eqv.injective (Subtype.ext h12))
      · exact ((G.toSimpleGraph.loopless.irrefl v) (hv2 ▸ hmem e₁)).elim

/-- **Subcubic forest immersion omnivore**: a finite loopless multigraph $G$ is a subcubic forest
if and only if $G$ immerses into $T_k$ for some $k \in \mathbb{N}$. -/
theorem isSubcubicForest_iff_exists_hasImmersion_completeTernaryTree {G : Graph α β} [G.Loopless]
    [Finite V(G)] [Finite E(G)] :
    G.IsSubcubicForest ↔
      ∃ k : ℕ, (Graph.ofSimpleGraph (SimpleGraph.completeTernaryTree k)).HasImmersion G := by
  classical
  refine ⟨fun hsub ↦ ?_, fun ⟨k, himm⟩ ↦ ?_⟩
  · obtain ⟨hS, hacyc, hdeg⟩ := isSubcubicForest_of_finite_iff.mp hsub
    let _ : Fintype V(G) := Fintype.ofFinite V(G)
    have hmax : G.toSimpleGraph.maxDegree ≤ 3 := by
      rwa [← G.ofSimpleGraphToSimpleGraphIso.edgeDegree_eq, edgeDegree_ofSimpleGraph] at hdeg
    obtain ⟨emb⟩ := SimpleGraph.nonempty_embedding_completeTernaryTree_of_isAcyclic_of_maxDegree_le
      hacyc hmax
    refine ⟨Fintype.card V(G) + 1, ?_⟩
    rw [← G.ofSimpleGraphToSimpleGraphIso.hasImmersion_congr_left, hasImmersion_ofSimpleGraph_iff]
    exact emb.toCopy.hasStrongTotallyOddImmersion.hasImmersion
  · have hTk := isSubcubicForest_completeTernaryTree k
    have _ : Finite V(Graph.ofSimpleGraph (SimpleGraph.completeTernaryTree k)) := Set.finite_univ
    have _ : Finite E(Graph.ofSimpleGraph (SimpleGraph.completeTernaryTree k)) :=
      Finite.of_equiv (SimpleGraph.completeTernaryTree k).edgeSet
        (Graph.ofSimpleGraphEdgeSetEquiv _).symm
    have _ : (Graph.ofSimpleGraph (SimpleGraph.completeTernaryTree k)).Loopless := hTk.1.toLoopless
    obtain ⟨hn_b, hn_s⟩ := (isSubcubicForest_iff_not_hasImmersion (G :=
      Graph.ofSimpleGraph (SimpleGraph.completeTernaryTree k))).mp hTk
    exact isSubcubicForest_iff_not_hasImmersion.mpr
      ⟨fun hb ↦ hn_b (himm.trans hb), fun hs ↦ hn_s (himm.trans hs)⟩

/-! ### Section 6: Concrete Non-Vacuity Witnesses -/

/-- Concrete witness at height `2`: $T_2$ has `10` vertices, `9` edges, maximum degree `3`,
pathwidth at least `2`, and is a subcubic forest excluding $\theta_2$ and $K_{1,4}$. -/
theorem completeTernaryTree_two_witness :
    Fintype.card (SimpleGraph.CompleteTernaryTreeVert 2) = 10 ∧
      (SimpleGraph.completeTernaryTree 2).edgeFinset.card = 9 ∧
      (SimpleGraph.completeTernaryTree 2).maxDegree = 3 ∧
      2 ≤ (SimpleGraph.completeTernaryTree 2).pathwidth ∧
      (Graph.ofSimpleGraph (SimpleGraph.completeTernaryTree 2)).IsSubcubicForest :=
  ⟨by simp [SimpleGraph.card_completeTernaryTreeVert],
   by simp [SimpleGraph.card_edgeFinset_completeTernaryTree],
   SimpleGraph.maxDegree_completeTernaryTree_of_pos (k := 2) (by decide),
   SimpleGraph.le_pathwidth_completeTernaryTree_of_pos (k := 2) (by decide),
   isSubcubicForest_completeTernaryTree 2⟩

end SubcubicForest

end Graph
