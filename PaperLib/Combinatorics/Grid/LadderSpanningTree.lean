module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.MatrixTree.ConeGraph

/-!
# Spanning-Tree Enumeration and Non-Hereditariness on $2 \times m$ Grids

This module formalizes spanning-tree enumeration on the $2 \times m$ grid graph
`Combinatorics.Grid.rectGridGraph` $2$ $m$ and proves non-hereditariness of column-prefix
restriction.

## Main declarations

- `Combinatorics.Grid.rectGridPrefixEmb`, `Combinatorics.Grid.rectGridRowSwap`: prefix embedding
  $\Gamma_{2, m} \hookrightarrow \Gamma_{2, m+1}$ and row-swap automorphism.
- `Combinatorics.Grid.ladderCombGraph`, `Combinatorics.Grid.ladderCombSpanningTree`,
  `Combinatorics.Grid.not_connected_comap_ladderCombSpanningTree`: comb spanning tree on
  $\Gamma_{2, m+1}$ with disconnected restriction on $\Gamma_{2, m}$ ($m = 1, 2$ witnesses).
- `Combinatorics.Grid.TwoColumnSplitForest`, `Combinatorics.Grid.extendLadder`: two-column split
  forests on $\Gamma_{2, m}$ ($m \ge 1$) and one-column extension.
- `Combinatorics.Grid.spanningTreeRectGridTwoSuccEquiv`,
  `Combinatorics.Grid.twoColumnSplitForestSuccEquiv`: coupled bijections for $m \ge 1$.
- `Combinatorics.Grid.card_spanningTree_rectGridGraph_two_one`,
  `Combinatorics.Grid.card_twoColumnSplitForest_one`,
  `Combinatorics.Grid.card_spanningTree_rectGridGraph_two_succ`,
  `Combinatorics.Grid.card_twoColumnSplitForest_succ`,
  `Combinatorics.Grid.card_spanningTree_rectGridGraph_two_add_two`: base values, coupled
  recurrences, $a_{m+2} = 4 a_{m+1} - a_m$, and concrete values $a_2 = 4$, $a_3 = 15$, $a_4 = 56$.
- `Combinatorics.Grid.three_pow_le_card_spanningTree_rectGridGraph_two`,
  `Combinatorics.Grid.two_pow_le_card_spanningTree_rectGridGraph_two`,
  `Combinatorics.Grid.card_spanningTree_rectGridGraph_two_lt_four_pow`: exponential bounds
  $3^{m-1} \le a_m$ ($m \ge 1$), $2^m \le a_m$ ($m \ge 2$), and $a_m < 4^m$ ($m \ge 1$).
-/

@[expose] public section

namespace Combinatorics.Grid

/-! ### Prefix Column Embeddings and Row Symmetry -/

section PrefixAndSymmetry

/-- Canonical column-prefix graph embedding $(i, j) \mapsto (i, \mathrm{castSucc}\,j)$ from
`Combinatorics.Grid.rectGridGraph` $2$ $m$ into `Combinatorics.Grid.rectGridGraph` $2$ $(m + 1)$. -/
def rectGridPrefixEmb (m : ℕ) : rectGridGraph 2 m ↪g rectGridGraph 2 (m + 1) where
  toEmbedding :=
    { toFun := fun u ↦ (u.1, u.2.castSucc)
      inj' := fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Fin.castSucc_inj.mp (Prod.mk.inj h).2) }
  map_rel_iff' {u v} := by
    change (rectGridGraph 2 (m + 1)).Adj (u.1, u.2.castSucc) (v.1, v.2.castSucc) ↔
      (rectGridGraph 2 m).Adj u v
    simp only [rectGridGraph_adj, rectGridDist_def, Fin.val_castSucc]

/-- Definitional unfolding of `Combinatorics.Grid.rectGridPrefixEmb`. -/
lemma rectGridPrefixEmb_def (m : ℕ) (u : Fin 2 × Fin m) :
    rectGridPrefixEmb m u = (u.1, u.2.castSucc) := rfl

/-- Evaluation of `Combinatorics.Grid.rectGridPrefixEmb`. -/
@[simp, grind =] lemma rectGridPrefixEmb_apply (m : ℕ) (u : Fin 2 × Fin m) :
    rectGridPrefixEmb m u = (u.1, u.2.castSucc) := rfl

/-- The image of `Combinatorics.Grid.rectGridPrefixEmb` $m$ never hits `Fin.last` $m$. -/
lemma rectGridPrefixEmb_ne_last (m : ℕ) (u : Fin 2 × Fin m) (i : Fin 2) :
    rectGridPrefixEmb m u ≠ (i, Fin.last m) := fun h ↦ by
  have hcol : (u.2 : ℕ) = m := by
    simpa [Fin.val_castSucc, Fin.val_last] using congrArg (fun p : Fin 2 × Fin _ ↦ (p.2 : ℕ)) h
  omega

/-- Row-swap graph automorphism $(i, j) \mapsto (\mathrm{swap}(0, 1)(i), j)$ of
`Combinatorics.Grid.rectGridGraph` $2$ $m$. -/
def rectGridRowSwap (m : ℕ) : rectGridGraph 2 m ≃g rectGridGraph 2 m where
  toEquiv := (Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl (Fin m))
  map_rel_iff' {u v} := by
    rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    fin_cases u1 <;> fin_cases v1 <;>
      simp [rectGridGraph_adj, rectGridDist_def, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- Definitional unfolding of `Combinatorics.Grid.rectGridRowSwap`. -/
lemma rectGridRowSwap_def (m : ℕ) (u : Fin 2 × Fin m) :
    rectGridRowSwap m u = (Equiv.swap (0 : Fin 2) 1 u.1, u.2) := rfl

/-- Evaluation of `Combinatorics.Grid.rectGridRowSwap`. -/
@[simp, grind =] lemma rectGridRowSwap_apply (m : ℕ) (u : Fin 2 × Fin m) :
    rectGridRowSwap m u = (Equiv.swap (0 : Fin 2) 1 u.1, u.2) := rfl

/-- `Combinatorics.Grid.rectGridRowSwap` is self-inverse. -/
@[simp, grind =] lemma rectGridRowSwap_symm (m : ℕ) :
    (rectGridRowSwap m).symm = rectGridRowSwap m := by
  ext ⟨i, j⟩
  · fin_cases i <;> rfl
  · rfl

/-- Inverse evaluation of `Combinatorics.Grid.rectGridRowSwap`. -/
@[grind =] lemma rectGridRowSwap_symm_apply (m : ℕ) (u : Fin 2 × Fin m) :
    (rectGridRowSwap m).symm u = rectGridRowSwap m u := by rw [rectGridRowSwap_symm]

/-- Action of `Combinatorics.Grid.rectGridRowSwap` on row `0`. -/
@[grind =] lemma rectGridRowSwap_apply_zero (m : ℕ) (j : Fin m) :
    rectGridRowSwap m (0, j) = (1, j) := by simp [Equiv.swap_apply_left]

/-- Action of `Combinatorics.Grid.rectGridRowSwap` on row `1`. -/
@[grind =] lemma rectGridRowSwap_apply_one (m : ℕ) (j : Fin m) :
    rectGridRowSwap m (1, j) = (0, j) := by simp [Equiv.swap_apply_right]

/-- `Combinatorics.Grid.rectGridRowSwap` commutes with `Combinatorics.Grid.rectGridPrefixEmb`. -/
lemma rectGridRowSwap_rectGridPrefixEmb (m : ℕ) (u : Fin 2 × Fin m) :
    rectGridRowSwap (m + 1) (rectGridPrefixEmb m u) =
      rectGridPrefixEmb m (rectGridRowSwap m u) := rfl

end PrefixAndSymmetry

/-! ### Explicit Comb Spanning Tree and Non-Hereditariness -/

section CombNonHereditary

private def ladderCombPathEquiv (m : ℕ) : Fin 2 × Fin (m + 1) ≃ Fin (2 * m + 2) where
  toFun u :=
    if u.1 = 0 then ⟨u.2.1, by omega⟩
    else ⟨2 * m + 1 - u.2.1, by omega⟩
  invFun k :=
    if hk : k.1 < m + 1 then (0, ⟨k.1, hk⟩)
    else (1, ⟨2 * m + 1 - k.1, by omega⟩)
  left_inv u := by
    rcases u with ⟨i, j⟩; have hj := j.isLt; fin_cases i
    · simp [hj]
    · dsimp only
      split_ifs with h1 h2
      · simp only [Fin.ext_iff] at h1; omega
      · dsimp only at h2; omega
      · exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  right_inv k := by
    have hk1 := k.isLt; dsimp only
    by_cases hk : k.1 < m + 1
    · simp [hk]
    · simp only [hk, ↓reduceDIte, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte]
      exact Fin.ext (by dsimp only; omega)

/-- The explicit comb subgraph on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,(m + 1)$ formed by the top
row $(0, 0)\text{--}\cdots\text{--}(0, m)$, the rightmost vertical rung $(0, m)\text{--}(1, m)$,
and the bottom row $(1, 0)\text{--}\cdots\text{--}(1, m)$. -/
def ladderCombGraph (m : ℕ) : SimpleGraph (Fin 2 × Fin (m + 1)) where
  Adj u v :=
    (u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)) ∨
      (u.2 = Fin.last m ∧ v.2 = Fin.last m ∧ u.1 ≠ v.1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h | h⟩ | ⟨_, _, hne⟩ <;> [omega; omega; exact hne rfl]⟩

/-- Definitional unfolding of `Combinatorics.Grid.ladderCombGraph`. -/
lemma ladderCombGraph_def (m : ℕ) :
    ladderCombGraph m = SimpleGraph.mk
      (fun u v ↦ (u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)) ∨
        (u.2 = Fin.last m ∧ v.2 = Fin.last m ∧ u.1 ≠ v.1)) := rfl

/-- Exact edge characterization of `Combinatorics.Grid.ladderCombGraph`: horizontal edges along
both rows together with the single rightmost rung $((0, m), (1, m))$. -/
@[simp, grind =] theorem ladderCombGraph_adj {m : ℕ} {u v : Fin 2 × Fin (m + 1)} :
    (ladderCombGraph m).Adj u v ↔
      (u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)) ∨
        (u.2 = Fin.last m ∧ v.2 = Fin.last m ∧ u.1 ≠ v.1) := Iff.rfl

/-- Adjacency in `Combinatorics.Grid.ladderCombGraph` is decidable. -/
instance instDecidableRelLadderCombGraphAdj (m : ℕ) : DecidableRel (ladderCombGraph m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)) ∨
      (u.2 = Fin.last m ∧ v.2 = Fin.last m ∧ u.1 ≠ v.1)))

/-- `Combinatorics.Grid.ladderCombGraph` $m$ is a subgraph of
`Combinatorics.Grid.rectGridGraph` $2$ $(m + 1)$. -/
theorem ladderCombGraph_le (m : ℕ) : ladderCombGraph m ≤ rectGridGraph 2 (m + 1) := fun u v huv ↦ by
  rw [ladderCombGraph_adj] at huv; rw [rectGridGraph_adj_iff]
  rcases huv with ⟨hrow, hcol⟩ | ⟨hu, hv, hne⟩
  · exact Or.inl ⟨hrow, hcol⟩
  · refine Or.inr ⟨by rw [hu, hv], ?_⟩
    have h1 := u.1.isLt; have h2 := v.1.isLt
    have hne' : (u.1 : ℕ) ≠ v.1 := fun h ↦ hne (Fin.ext h); omega

/-- `Combinatorics.Grid.ladderCombGraph` $m$ is a tree for every $m \in \mathbb{N}$. -/
theorem isTree_ladderCombGraph (m : ℕ) : (ladderCombGraph m).IsTree := by
  let e : ladderCombGraph m ≃g SimpleGraph.pathGraph (2 * m + 2) :=
    { toEquiv := ladderCombPathEquiv m
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨i, j⟩; rcases v with ⟨i', j'⟩
        have hj := j.isLt; have hj' := j'.isLt
        rw [SimpleGraph.pathGraph_adj, ladderCombGraph_adj]
        (fin_cases i <;> fin_cases i' <;>
          dsimp only [ladderCombPathEquiv, Equiv.coe_fn_mk] <;>
          simp [Fin.ext_iff, Fin.val_last]) <;> omega }
  exact e.isTree_iff.mpr (SimpleGraph.isTree_pathGraph_add_one (2 * m + 1))

/-- Explicit comb spanning tree of `Combinatorics.Grid.rectGridGraph` $2$ $(m + 1)$ for every
$m \in \mathbb{N}$. -/
def ladderCombSpanningTree (m : ℕ) : (rectGridGraph 2 (m + 1)).SpanningTree where
  toSimpleGraph := ladderCombGraph m
  le := ladderCombGraph_le m
  isTree := isTree_ladderCombGraph m

/-- Definitional unfolding of `Combinatorics.Grid.ladderCombSpanningTree`. -/
lemma ladderCombSpanningTree_def (m : ℕ) :
    ladderCombSpanningTree m =
      ⟨ladderCombGraph m, ladderCombGraph_le m, isTree_ladderCombGraph m⟩ := rfl

/-- Underlying graph of `Combinatorics.Grid.ladderCombSpanningTree` $m$. -/
@[simp, grind =] lemma ladderCombSpanningTree_toSimpleGraph (m : ℕ) :
    (ladderCombSpanningTree m).toSimpleGraph = ladderCombGraph m := rfl

/-- Restricting `Combinatorics.Grid.ladderCombSpanningTree` $m$ along
`Combinatorics.Grid.rectGridPrefixEmb` $m$ leaves only horizontal edges along rows $0$ and $1$. -/
theorem comap_ladderCombSpanningTree_adj (m : ℕ) (u v : Fin 2 × Fin m) :
    ((ladderCombSpanningTree m).toSimpleGraph.comap (rectGridPrefixEmb m)).Adj u v ↔
      u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2) := by
  rw [SimpleGraph.comap_adj, ladderCombSpanningTree_toSimpleGraph, ladderCombGraph_adj]
  simp only [rectGridPrefixEmb_apply, Fin.val_castSucc]
  have hne : (u.2.castSucc) ≠ Fin.last m := fun h ↦ by
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at this
    exact Nat.ne_of_lt u.2.isLt this
  simp [hne]

private lemma fst_eq_of_walk_comap_ladderComb {m : ℕ} {u v : Fin 2 × Fin m}
    (w : ((ladderCombSpanningTree m).toSimpleGraph.comap (rectGridPrefixEmb m)).Walk u v) :
    u.1 = v.1 := by
  induction w with
  | nil => rfl
  | @cons x y _ h _ ih => exact ((comap_ladderCombSpanningTree_adj m x y).mp h).1.trans ih

/-- For $1 \le m$, $(0, 0)$ and $(1, 0)$ are not reachable in the column-prefix restriction of
`Combinatorics.Grid.ladderCombSpanningTree` $m$. -/
theorem not_reachable_comap_ladderCombSpanningTree {m : ℕ} (hm : 1 ≤ m) :
    ¬ ((ladderCombSpanningTree m).toSimpleGraph.comap (rectGridPrefixEmb m)).Reachable
        (0, ⟨0, hm⟩) (1, ⟨0, hm⟩) := fun ⟨w⟩ ↦ by
  have h := fst_eq_of_walk_comap_ladderComb w; simp at h

/-- For $1 \le m$, the column-prefix restriction of
`Combinatorics.Grid.ladderCombSpanningTree` $m$ is not preconnected. -/
theorem not_preconnected_comap_ladderCombSpanningTree {m : ℕ} (hm : 1 ≤ m) :
    ¬ ((ladderCombSpanningTree m).toSimpleGraph.comap (rectGridPrefixEmb m)).Preconnected :=
  fun hpc ↦ not_reachable_comap_ladderCombSpanningTree hm (hpc (0, ⟨0, hm⟩) (1, ⟨0, hm⟩))

/-- **Non-Hereditariness of Ladder Spanning Trees**: for every $m \in \mathbb{N}$, restricting the
comb spanning tree `Combinatorics.Grid.ladderCombSpanningTree` $m$ of $\Gamma_{2, m+1}$ along
`Combinatorics.Grid.rectGridPrefixEmb` $m$ yields a graph that is not connected. -/
theorem not_connected_comap_ladderCombSpanningTree (m : ℕ) :
    ¬ ((ladderCombSpanningTree m).toSimpleGraph.comap (rectGridPrefixEmb m)).Connected := by
  cases m with
  | zero => intro hc; obtain ⟨u⟩ := hc.nonempty; exact Fin.elim0 u.2
  | succ k =>
    exact fun hc ↦ not_preconnected_comap_ladderCombSpanningTree (Nat.succ_pos k) hc.preconnected

/-- For every $m \in \mathbb{N}$, the column-prefix restriction of
`Combinatorics.Grid.ladderCombSpanningTree` $m$ is not a tree. -/
theorem not_isTree_comap_ladderCombSpanningTree (m : ℕ) :
    ¬ ((ladderCombSpanningTree m).toSimpleGraph.comap (rectGridPrefixEmb m)).IsTree :=
  fun ht ↦ not_connected_comap_ladderCombSpanningTree m ht.connected

/-- No spanning tree of `Combinatorics.Grid.rectGridGraph` $2$ $m$ equals the column-prefix
restriction of `Combinatorics.Grid.ladderCombSpanningTree` $m$. -/
theorem not_exists_spanningTree_eq_comap_ladderCombSpanningTree (m : ℕ) :
    ¬ ∃ T : (rectGridGraph 2 m).SpanningTree,
      T.toSimpleGraph = (ladderCombSpanningTree m).toSimpleGraph.comap (rectGridPrefixEmb m) :=
  fun ⟨T, hT⟩ ↦ not_isTree_comap_ladderCombSpanningTree m (hT ▸ T.isTree)

/-- At $m = 1$, restricting `Combinatorics.Grid.ladderCombSpanningTree` $1$ to $\Gamma_{2, 1}$
yields the edgeless graph `⊥`. -/
theorem comap_ladderCombSpanningTree_one_eq_bot :
    (ladderCombSpanningTree 1).toSimpleGraph.comap (rectGridPrefixEmb 1) = ⊥ := by
  ext ⟨_, uj⟩ ⟨_, vj⟩
  rw [comap_ladderCombSpanningTree_adj, Subsingleton.elim uj 0, Subsingleton.elim vj 0]
  simp

/-- Concrete $m = 1$ non-hereditariness witness: $\Gamma_{2, 1}$ is connected, whereas restricting
`Combinatorics.Grid.ladderCombSpanningTree` $1$ from $2 \times 2$ to $2 \times 1$ gives `⊥`,
which is disconnected and not a tree. -/
theorem witness_ladder_non_hereditary_one :
    (rectGridGraph 2 1).Connected ∧
      (ladderCombSpanningTree 1).toSimpleGraph.comap (rectGridPrefixEmb 1) = ⊥ ∧
      ¬ ((ladderCombSpanningTree 1).toSimpleGraph.comap (rectGridPrefixEmb 1)).Connected ∧
      ¬ ((ladderCombSpanningTree 1).toSimpleGraph.comap (rectGridPrefixEmb 1)).IsTree :=
  ⟨connected_rectGridGraph, comap_ladderCombSpanningTree_one_eq_bot,
    not_connected_comap_ladderCombSpanningTree 1, not_isTree_comap_ladderCombSpanningTree 1⟩

/-- Concrete $m = 2$ non-hereditariness witness: $\Gamma_{2, 2}$ is connected and the prefix
restriction of `Combinatorics.Grid.ladderCombSpanningTree` $2$ retains both horizontal edges
$(0, 0)\text{--}(0, 1)$ and $(1, 0)\text{--}(1, 1)$, yet $(0, 0)$ cannot reach $(1, 0)$, so the
restricted graph is neither connected nor a tree. -/
theorem witness_ladder_non_hereditary_two :
    (rectGridGraph 2 2).Connected ∧
      ((ladderCombSpanningTree 2).toSimpleGraph.comap (rectGridPrefixEmb 2)).Adj (0, 0) (0, 1) ∧
      ((ladderCombSpanningTree 2).toSimpleGraph.comap (rectGridPrefixEmb 2)).Adj (1, 0) (1, 1) ∧
      ¬ ((ladderCombSpanningTree 2).toSimpleGraph.comap (rectGridPrefixEmb 2)).Reachable
          (0, 0) (1, 0) ∧
      ¬ ((ladderCombSpanningTree 2).toSimpleGraph.comap (rectGridPrefixEmb 2)).Connected ∧
      ¬ ((ladderCombSpanningTree 2).toSimpleGraph.comap (rectGridPrefixEmb 2)).IsTree :=
  ⟨connected_rectGridGraph, by rw [comap_ladderCombSpanningTree_adj]; decide,
    by rw [comap_ladderCombSpanningTree_adj]; decide,
    not_reachable_comap_ladderCombSpanningTree (m := 2) (by omega),
    not_connected_comap_ladderCombSpanningTree 2, not_isTree_comap_ladderCombSpanningTree 2⟩

end CombNonHereditary

/-! ### Two-Column Split Forests and One-Column Ladder Extension -/

section SplitForestAndExtend

/-- The type of *two-column split forests* on the $2 \times m$ rectangular grid ($m \ge 1$):
acyclic spanning subgraphs $F \le \Gamma_{2, m}$ in which $(0, m - 1)$ and $(1, m - 1)$ are not
reachable from each other and every vertex is reachable from at least one of them. (Uninhabited for
$m = 0$.) -/
def TwoColumnSplitForest (m : ℕ) : Type :=
  { F : SimpleGraph (Fin 2 × Fin m) //
    F ≤ rectGridGraph 2 m ∧ F.IsAcyclic ∧
      ∃ hm : 1 ≤ m,
        ¬ F.Reachable (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
            (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ∧
        ∀ v, F.Reachable v (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ∨
             F.Reachable v (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) }

/-- Definitional unfolding of `Combinatorics.Grid.TwoColumnSplitForest`. -/
lemma twoColumnSplitForest_def (m : ℕ) :
    TwoColumnSplitForest m =
      { F : SimpleGraph (Fin 2 × Fin m) //
        F ≤ rectGridGraph 2 m ∧ F.IsAcyclic ∧
          ∃ hm : 1 ≤ m,
            ¬ F.Reachable (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
                (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ∧
            ∀ v, F.Reachable v (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ∨
                 F.Reachable v (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) } := rfl

/-- Finiteness of `Combinatorics.Grid.TwoColumnSplitForest` $m$ for every $m \in \mathbb{N}$. -/
noncomputable instance instFintypeTwoColumnSplitForest (m : ℕ) :
    Fintype (TwoColumnSplitForest m) := by
  classical
  have : Finite (SimpleGraph (Fin 2 × Fin m)) :=
    Finite.of_injective SimpleGraph.edgeSet SimpleGraph.edgeSet_injective
  have : Finite (TwoColumnSplitForest m) :=
    Finite.of_injective (fun F : TwoColumnSplitForest m ↦ F.1) Subtype.coe_injective
  exact Fintype.ofFinite (TwoColumnSplitForest m)

/-- Extensionality for `Combinatorics.Grid.TwoColumnSplitForest`. -/
@[ext] theorem TwoColumnSplitForest.ext {m : ℕ} {F₁ F₂ : TwoColumnSplitForest m}
    (h : F₁.1 = F₂.1) : F₁ = F₂ := Subtype.ext h

/-- A two-column split forest on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,m$ is a subgraph of
`Combinatorics.Grid.rectGridGraph` $2$ $m$. -/
lemma TwoColumnSplitForest.le {m : ℕ} (F : TwoColumnSplitForest m) :
    F.1 ≤ rectGridGraph 2 m := F.2.1

/-- A two-column split forest is acyclic. -/
lemma TwoColumnSplitForest.isAcyclic {m : ℕ} (F : TwoColumnSplitForest m) :
    F.1.IsAcyclic := F.2.2.1

/-- Every inhabited `Combinatorics.Grid.TwoColumnSplitForest` $m$ satisfies $1 \le m$. -/
lemma TwoColumnSplitForest.one_le {m : ℕ} (F : TwoColumnSplitForest m) : 1 ≤ m := F.2.2.2.choose

/-- `Combinatorics.Grid.TwoColumnSplitForest` $0$ is empty. -/
lemma TwoColumnSplitForest.isEmpty_zero : IsEmpty (TwoColumnSplitForest 0) :=
  ⟨fun F ↦ by have h := F.one_le; omega⟩

/-- The two rightmost vertices $(0, m - 1)$ and $(1, m - 1)$ lie in distinct components of a
`Combinatorics.Grid.TwoColumnSplitForest`. -/
lemma TwoColumnSplitForest.not_reachable {m : ℕ} (F : TwoColumnSplitForest m)
    (hm : 1 ≤ m := F.one_le) :
    ¬ F.1.Reachable (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
        (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) := F.2.2.2.choose_spec.1

/-- Every vertex in a `Combinatorics.Grid.TwoColumnSplitForest` is reachable from $(0, m - 1)$ or
$(1, m - 1)$. -/
lemma TwoColumnSplitForest.reachable_or {m : ℕ} (F : TwoColumnSplitForest m)
    (v : Fin 2 × Fin m) (hm : 1 ≤ m := F.one_le) :
    F.1.Reachable v (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ∨
      F.1.Reachable v (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) := F.2.2.2.choose_spec.2 v

/-- Constructor for `Combinatorics.Grid.TwoColumnSplitForest` $m$ when $1 \le m$. -/
def TwoColumnSplitForest.mkOfPos {m : ℕ} (hm : 1 ≤ m) (F : SimpleGraph (Fin 2 × Fin m))
    (hle : F ≤ rectGridGraph 2 m) (hacyc : F.IsAcyclic)
    (hnr : ¬ F.Reachable (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
      (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))
    (hr : ∀ v, F.Reachable v (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ∨
      F.Reachable v (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) : TwoColumnSplitForest m :=
  ⟨F, hle, hacyc, hm, hnr, hr⟩

/-- Underlying graph of `Combinatorics.Grid.TwoColumnSplitForest.mkOfPos`. -/
@[simp, grind =] lemma TwoColumnSplitForest.mkOfPos_val {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) (hle : F ≤ rectGridGraph 2 m) (hacyc : F.IsAcyclic)
    (hnr : ¬ F.Reachable (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
      (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))
    (hr : ∀ v, F.Reachable v (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ∨
      F.Reachable v (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) :
    (TwoColumnSplitForest.mkOfPos hm F hle hacyc hnr hr).1 = F := rfl

private lemma isolated_sup_edge_isAcyclic {V : Type*} (G : SimpleGraph V) {a b : V}
    (hab : a ≠ b) (ha : ∀ z, ¬ G.Adj a z) :
    (G ⊔ SimpleGraph.edge a b).IsAcyclic ↔ G.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_sup_fromEdgeSet_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hreach ↦ ?_⟩⟩
  exfalso
  rcases hreach with ⟨w⟩
  cases w with
  | nil => exact hab rfl
  | @cons _ y _ hadj _ => exact ha y hadj

private lemma not_mem_support_of_isolated_sup_edge {V : Type*} (G : SimpleGraph V) {a b : V}
    (hab : a ≠ b) (ha : ∀ z, ¬ G.Adj a z) {x y : V}
    (p : (G ⊔ SimpleGraph.edge a b).Walk x y) (hp : p.IsPath) (hx : x ≠ a) (hy : y ≠ a) :
    a ∉ p.support := by
  have hadj_a : ∀ z, (G ⊔ SimpleGraph.edge a b).Adj a z → z = b := fun z hz ↦ by
    rcases hz with hz | hz
    · exact absurd hz (ha z)
    · rw [SimpleGraph.edge_adj] at hz
      rcases hz.1 with ⟨_, rfl⟩ | ⟨hba, _⟩ <;> [rfl; exact absurd hba hab]
  induction p with
  | nil => simp [hx.symm]
  | @cons u v w h q ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro (rfl | hmem)
    · exact hx rfl
    · by_cases hva : v = a
      · subst hva
        cases q with
        | nil => exact hy rfl
        | @cons _ z _ h2 q2 =>
          have huz : u = z := (hadj_a u h.symm).trans (hadj_a z h2).symm
          have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          let supp := (SimpleGraph.Walk.cons h2 q2).support
          have hz_mem : z ∈ supp := by simp [supp]
          rw [← huz] at hz_mem
          exact hnd.1 hz_mem
      · exact ih hp.of_cons hva hy hmem

private lemma reachable_of_not_mem_support_sup_edge {V : Type*} (G : SimpleGraph V) {a b : V}
    {x y : V} (p : (G ⊔ SimpleGraph.edge a b).Walk x y) (ha : a ∉ p.support) :
    G.Reachable x y := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons u v w h q ih =>
    have hu : u ≠ a := fun heq ↦ ha (by simp [heq])
    have haq : a ∉ q.support := fun hmem ↦ ha (by simp [hmem])
    have hv : v ≠ a := fun heq ↦ haq (heq ▸ q.start_mem_support)
    have huv : G.Adj u v := by
      rcases h with h | h
      · exact h
      · rw [SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact absurd rfl hu; exact absurd rfl hv]
    exact huv.reachable.trans (ih haq)

private lemma isolated_sup_edge_reachable_ne {V : Type*} (G : SimpleGraph V) {a b : V}
    (hab : a ≠ b) (ha : ∀ z, ¬ G.Adj a z) {x y : V} (hx : x ≠ a) (hy : y ≠ a) :
    (G ⊔ SimpleGraph.edge a b).Reachable x y ↔ G.Reachable x y :=
  ⟨fun hr ↦ let ⟨p, hp⟩ := hr.exists_isPath
    reachable_of_not_mem_support_sup_edge G p
      (not_mem_support_of_isolated_sup_edge G hab ha p hp hx hy),
   SimpleGraph.Reachable.mono le_sup_left⟩

private lemma isolated_sup_edge_reachable_right {V : Type*} (G : SimpleGraph V) {a b x : V}
    (hab : a ≠ b) (ha : ∀ z, ¬ G.Adj a z) (hax : a ≠ x)
    (q : (G ⊔ SimpleGraph.edge a b).Walk a x) (hq : q.IsPath) : G.Reachable b x := by
  cases q with
  | nil => exact absurd rfl hax
  | @cons _ z _ h r =>
    have hzb : z = b := by
      rcases h with h | h
      · exact absurd h (ha z)
      · rw [SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨_, rfl⟩ | ⟨hba, _⟩ <;> [rfl; exact absurd hba hab]
    have hnd := hq.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hzb ▸ reachable_of_not_mem_support_sup_edge G r hnd.1

private lemma isolated_sup_edge_reachable_left {V : Type*} (G : SimpleGraph V) {a b : V}
    (hab : a ≠ b) (ha : ∀ z, ¬ G.Adj a z) {x : V} (hx : x ≠ a) :
    (G ⊔ SimpleGraph.edge a b).Reachable x a ↔ G.Reachable x b :=
  ⟨fun hr ↦ let ⟨p, hp⟩ := hr.exists_isPath
    (isolated_sup_edge_reachable_right G hab ha hx.symm p.reverse hp.reverse).symm,
   fun hr ↦ (hr.mono le_sup_left).trans (SimpleGraph.Adj.reachable
     (Or.inr ((SimpleGraph.edge_adj a b b a).mpr ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩)))⟩

private lemma liftWalk_map {V W : Type*} {G : SimpleGraph V} (f : V ↪ W)
    {a : V} {b : W} (w : (G.map f).Walk (f a) b) :
    ∃ (b' : V), f b' = b ∧ ∃ (q : G.Walk a b'),
      q.support.map f = w.support ∧ q.edges.map f.sym2Map = w.edges ∧ q.length = w.length := by
  generalize hu : f a = u at w
  induction w generalizing a with
  | nil => exact ⟨a, hu, .nil, by simp [hu], rfl, rfl⟩
  | @cons x y z h p ih =>
    obtain ⟨x', y', hxy, hx, hy⟩ := (SimpleGraph.map_adj f G x y).mp h
    have hxa : x' = a := f.injective (hx.trans hu.symm)
    subst hxa
    obtain ⟨b', hb, q, hsupp, hedges, hlen⟩ := ih hy
    exact ⟨b', hb, .cons hxy q,
      by simp [SimpleGraph.Walk.support_cons, hsupp, hu],
      by simp [SimpleGraph.Walk.edges_cons, hedges, hy, hu],
      by simp [hlen]⟩

private lemma isAcyclic_map_iff {V W : Type*} {G : SimpleGraph V} (f : V ↪ W) :
    (G.map f).IsAcyclic ↔ G.IsAcyclic := by
  refine ⟨SimpleGraph.IsAcyclic.of_map f, fun hG u c hc ↦ ?_⟩
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ y _ h p =>
    obtain ⟨a, _, _, ha, _⟩ := (SimpleGraph.map_adj f G u y).mp h; subst ha
    obtain ⟨b', hb, q, hsupp, hedges, hlen⟩ := liftWalk_map f (.cons h p)
    have hba : b' = a := f.injective hb; subst hba
    refine hG q ⟨⟨⟨List.Nodup.of_map f.sym2Map (hedges.symm ▸ hc.edges_nodup)⟩, fun hnil ↦ ?_⟩,
      ?_⟩
    · rw [hnil, SimpleGraph.Walk.length_nil] at hlen; exact Nat.zero_ne_add_one _ hlen
    · have htail : q.support.tail.map f = (SimpleGraph.Walk.cons h p).support.tail := by
        simpa [List.map_tail] using congrArg List.tail hsupp
      exact List.Nodup.of_map f (htail.symm ▸ hc.support_nodup)

private lemma reachable_map_iff {V W : Type*} {G : SimpleGraph V} (f : V ↪ W) (a b : V) :
    (G.map f).Reachable (f a) (f b) ↔ G.Reachable a b := by
  constructor
  · rintro ⟨w⟩
    obtain ⟨b', hb, q, -⟩ := liftWalk_map f w
    have hbb : b' = b := f.injective hb; subst hbb
    exact ⟨q⟩
  · rintro ⟨w⟩
    let hom : G →g G.map f := ⟨f, fun h ↦ ⟨f.injective.ne h.ne, _, _, h, rfl, rfl⟩⟩
    exact ⟨w.map hom⟩

/-- One-column extension of a subgraph $F$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,m$ ($m \ge 1$)
to $\mathrm{Fin}\,2 \times \mathrm{Fin}\,(m + 1)$ with Boolean indicators $(t, b, r)$ for the
top edge $((0, m - 1), (0, m))$, bottom edge $((1, m - 1), (1, m))$, and rightmost vertical
rung $((0, m), (1, m))$. -/
def extendLadder {m : ℕ} (hm : 1 ≤ m) (F : SimpleGraph (Fin 2 × Fin m)) (t b r : Bool) :
    SimpleGraph (Fin 2 × Fin (m + 1)) :=
  F.map (rectGridPrefixEmb m).toEmbedding ⊔
    (if t then SimpleGraph.edge
      (rectGridPrefixEmb m (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) (0, Fin.last m) else ⊥) ⊔
    (if b then SimpleGraph.edge
      (rectGridPrefixEmb m (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) (1, Fin.last m) else ⊥) ⊔
    (if r then SimpleGraph.edge (0, Fin.last m) (1, Fin.last m) else ⊥)

/-- Definitional unfolding of `Combinatorics.Grid.extendLadder`. -/
lemma extendLadder_def {m : ℕ} (hm : 1 ≤ m) (F : SimpleGraph (Fin 2 × Fin m)) (t b r : Bool) :
    extendLadder hm F t b r =
      F.map (rectGridPrefixEmb m).toEmbedding ⊔
        (if t then SimpleGraph.edge (rectGridPrefixEmb m
          (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) (0, Fin.last m) else ⊥) ⊔
        (if b then SimpleGraph.edge (rectGridPrefixEmb m
          (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) (1, Fin.last m) else ⊥) ⊔
        (if r then SimpleGraph.edge (0, Fin.last m) (1, Fin.last m) else ⊥) := rfl

private lemma extendLadder_endpoints_ne {m : ℕ} (hm : 1 ≤ m) :
    let q₀ : Fin 2 × Fin m := (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    let q₁ : Fin 2 × Fin m := (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    rectGridPrefixEmb m q₀ ≠ rectGridPrefixEmb m q₁ ∧
      rectGridPrefixEmb m q₀ ≠ (0, Fin.last m) ∧ rectGridPrefixEmb m q₀ ≠ (1, Fin.last m) ∧
      rectGridPrefixEmb m q₁ ≠ (0, Fin.last m) ∧ rectGridPrefixEmb m q₁ ≠ (1, Fin.last m) ∧
      ((0, Fin.last m) : Fin 2 × Fin (m + 1)) ≠ (1, Fin.last m) := by
  refine ⟨?_, rectGridPrefixEmb_ne_last m _ 0, rectGridPrefixEmb_ne_last m _ 1,
    rectGridPrefixEmb_ne_last m _ 0, rectGridPrefixEmb_ne_last m _ 1, ?_⟩ <;>
    exact fun h ↦ absurd (congrArg Prod.fst h) (by simp)

private lemma sym2_edge_adj_iff {V : Type*} {a b x y : V} (hab : a ≠ b) :
    (SimpleGraph.edge a b).Adj x y ↔ s(x, y) = s(a, b) := by
  rw [SimpleGraph.adj_edge]
  refine ⟨fun ⟨h, _⟩ ↦ h.symm, fun h ↦ ⟨h.symm, fun hxy ↦ ?_⟩⟩
  subst hxy; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab rfl

private lemma ite_edge_adj_iff {V : Type*} {c : Bool} {a b x y : V} (hab : a ≠ b) :
    (if c then SimpleGraph.edge a b else ⊥).Adj x y ↔ c = true ∧ s(x, y) = s(a, b) := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, SimpleGraph.bot_adj, false_and,
    true_and, sym2_edge_adj_iff hab]

/-- Exact edge characterization of `Combinatorics.Grid.extendLadder`. -/
theorem extendLadder_adj {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) (t b r : Bool) {x y : Fin 2 × Fin (m + 1)} :
    (extendLadder hm F t b r).Adj x y ↔
      (∃ x' y' : Fin 2 × Fin m, F.Adj x' y' ∧
        rectGridPrefixEmb m x' = x ∧ rectGridPrefixEmb m y' = y) ∨
      (t = true ∧ s(x, y) = s(rectGridPrefixEmb m (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩),
        (0, Fin.last m))) ∨
      (b = true ∧ s(x, y) = s(rectGridPrefixEmb m (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩),
        (1, Fin.last m))) ∨
      (r = true ∧ s(x, y) = s((0, Fin.last m), (1, Fin.last m))) := by
  obtain ⟨_, hp0u0, _, _, hp1u1, hu01⟩ := extendLadder_endpoints_ne hm
  rw [extendLadder_def]
  simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj, ite_edge_adj_iff hp0u0,
    ite_edge_adj_iff hp1u1, ite_edge_adj_iff hu01, or_assoc]
  simp only [RelEmbedding.coe_toEmbedding]

/-- Restricting `Combinatorics.Grid.extendLadder` back along
`Combinatorics.Grid.rectGridPrefixEmb` recovers $F$. -/
@[simp, grind =] theorem comap_extendLadder {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) (t b r : Bool) :
    (extendLadder hm F t b r).comap (rectGridPrefixEmb m) = F := by
  ext x y; rw [SimpleGraph.comap_adj, extendLadder_adj]; simp only [Sym2.eq_iff]
  refine ⟨?_, fun hxy ↦ Or.inl ⟨x, y, hxy, rfl, rfl⟩⟩
  rintro (⟨x', y', hxy, hx, hy⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
  · rwa [← (rectGridPrefixEmb m).injective hx, ← (rectGridPrefixEmb m).injective hy]
  · rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (rectGridPrefixEmb_ne_last m _ 0)
  · rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (rectGridPrefixEmb_ne_last m _ 1)
  · rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (rectGridPrefixEmb_ne_last m _ _)

/-- The top horizontal edge indicator of `Combinatorics.Grid.extendLadder`. -/
@[grind =] theorem extendLadder_adj_top {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) (t b r : Bool) :
    (extendLadder hm F t b r).Adj
      (rectGridPrefixEmb m (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) (0, Fin.last m) ↔
      t = true := by
  obtain ⟨_, _, hp0u1, _, _, hu01⟩ := extendLadder_endpoints_ne hm
  rw [extendLadder_adj]
  refine ⟨fun h ↦ ?_, fun ht ↦ Or.inr (Or.inl ⟨ht, rfl⟩)⟩
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨_, y', _, _, hy⟩ | ⟨ht, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact absurd hy (rectGridPrefixEmb_ne_last m y' 0)
  · exact ht
  · rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd h hu01; exact absurd h hp0u1]
  · rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;>
      [exact absurd h (rectGridPrefixEmb_ne_last m _ 0); exact absurd h hp0u1]

/-- The bottom horizontal edge indicator of `Combinatorics.Grid.extendLadder`. -/
@[grind =] theorem extendLadder_adj_bot {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) (t b r : Bool) :
    (extendLadder hm F t b r).Adj
      (rectGridPrefixEmb m (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) (1, Fin.last m) ↔
      b = true := by
  obtain ⟨_, _, _, hp1u0, _, hu01⟩ := extendLadder_endpoints_ne hm
  rw [extendLadder_adj]
  refine ⟨fun h ↦ ?_, fun hb ↦ Or.inr (Or.inr (Or.inl ⟨hb, rfl⟩))⟩
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨_, y', _, _, hy⟩ | ⟨_, h⟩ | ⟨hb, _⟩ | ⟨_, h⟩
  · exact absurd hy (rectGridPrefixEmb_ne_last m y' 1)
  · rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd h.symm hu01; exact absurd h hp1u0]
  · exact hb
  · rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;>
      [exact absurd h hp1u0; exact absurd h (rectGridPrefixEmb_ne_last m _ 1)]

/-- The rightmost vertical rung indicator of `Combinatorics.Grid.extendLadder`. -/
@[grind =] theorem extendLadder_adj_rung {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) (t b r : Bool) :
    (extendLadder hm F t b r).Adj (0, Fin.last m) (1, Fin.last m) ↔ r = true := by
  obtain ⟨_, hp0u0, hp0u1, hp1u0, hp1u1, _⟩ := extendLadder_endpoints_ne hm
  rw [extendLadder_adj]
  refine ⟨fun h ↦ ?_, fun hr ↦ Or.inr (Or.inr (Or.inr ⟨hr, rfl⟩))⟩
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨x', _, _, hx, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hr, _⟩
  · exact absurd hx (rectGridPrefixEmb_ne_last m x' 0)
  · rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact absurd h.symm hp0u0; exact absurd h.symm hp0u1]
  · rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact absurd h.symm hp1u0; exact absurd h.symm hp1u1]
  · exact hr

/-- `Combinatorics.Grid.extendLadder` stays inside `Combinatorics.Grid.rectGridGraph` $2$
$(m + 1)$ if and only if $F$ stays inside `Combinatorics.Grid.rectGridGraph` $2$ $m$. -/
theorem extendLadder_le_iff {m : ℕ} (hm : 1 ≤ m) (F : SimpleGraph (Fin 2 × Fin m))
    (t b r : Bool) :
    extendLadder hm F t b r ≤ rectGridGraph 2 (m + 1) ↔ F ≤ rectGridGraph 2 m := by
  refine ⟨fun h u v huv ↦ (rectGridPrefixEmb m).map_rel_iff.mp (h (by
    rwa [← comap_extendLadder hm F t b r, SimpleGraph.comap_adj] at huv)), fun hF x y hxy ↦ ?_⟩
  rw [extendLadder_adj] at hxy
  rcases hxy with ⟨x', y', hxy', rfl, rfl⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact (rectGridPrefixEmb m).map_rel_iff.mpr (hF hxy')
  · rw [rectGridGraph_adj, rectGridDist_def]
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Fin.val_last] <;> omega
  · rw [rectGridGraph_adj, rectGridDist_def]
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Fin.val_last] <;> omega
  · rw [rectGridGraph_adj, rectGridDist_def]
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma adj_last_of_le_rectGrid {m : ℕ} (hm : 1 ≤ m)
    {H : SimpleGraph (Fin 2 × Fin (m + 1))} (hH : H ≤ rectGridGraph 2 (m + 1))
    {x : Fin 2 × Fin (m + 1)} (hx : (x.2 : ℕ) < m) (i : Fin 2) (hadj : H.Adj x (i, Fin.last m)) :
    x = rectGridPrefixEmb m (i, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) := by
  rcases (rectGridGraph_adj_iff).mp (hH hadj) with ⟨hrow, hcol⟩ | ⟨hcol, _⟩
  · simp only [Fin.val_last] at hcol
    have hval : (x.2 : ℕ) = m - 1 := by omega
    ext <;> [exact congrArg Fin.val hrow; simpa [Fin.val_castSucc] using hval]
  · have hcol' : (x.2 : ℕ) = m := by simpa [Fin.val_last] using congrArg Fin.val hcol
    omega

private lemma adj_lt_last_iff_extend {m : ℕ} (hm : 1 ≤ m)
    {H : SimpleGraph (Fin 2 × Fin (m + 1))} (hH : H ≤ rectGridGraph 2 (m + 1)) {t b r : Bool}
    (ht : H.Adj (rectGridPrefixEmb m (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))
        (0, Fin.last m) ↔ t = true)
    (hb : H.Adj (rectGridPrefixEmb m (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))
        (1, Fin.last m) ↔ b = true)
    {x y : Fin 2 × Fin (m + 1)} (hx : (x.2 : ℕ) < m) (hy : ¬ (y.2 : ℕ) < m) :
    H.Adj x y ↔ (extendLadder hm (H.comap (rectGridPrefixEmb m)) t b r).Adj x y := by
  rcases y with ⟨yi, yj⟩; dsimp only at hy
  have hym : yj = Fin.last m := by ext; simp [Fin.val_last]; omega
  subst hym
  have hy01 : yi = 0 ∨ yi = 1 := by fin_cases yi <;> simp
  constructor
  · intro hadj
    have hxp := adj_last_of_le_rectGrid hm hH hx yi hadj
    rw [hxp]
    rcases hy01 with rfl | rfl
    · rw [extendLadder_adj_top]; exact ht.mp (hxp ▸ hadj)
    · rw [extendLadder_adj_bot]; exact hb.mp (hxp ▸ hadj)
  · intro hadj
    have hsub := (extendLadder_le_iff hm (H.comap (rectGridPrefixEmb m)) t b r).mpr
      (fun u v huv ↦ (rectGridPrefixEmb m).map_rel_iff.mp (hH huv))
    have hxp := adj_last_of_le_rectGrid hm hsub hx yi hadj
    rw [hxp] at hadj ⊢
    rcases hy01 with rfl | rfl
    · rw [extendLadder_adj_top] at hadj; exact ht.mpr hadj
    · rw [extendLadder_adj_bot] at hadj; exact hb.mpr hadj

/-- Indicator-predicate variant of `Combinatorics.Grid.eq_extendLadder_of_le`. -/
theorem eq_extendLadder_of_le_iff {m : ℕ} (hm : 1 ≤ m) {H : SimpleGraph (Fin 2 × Fin (m + 1))}
    (hH : H ≤ rectGridGraph 2 (m + 1)) {t b r : Bool}
    (ht : H.Adj (rectGridPrefixEmb m (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))
        (0, Fin.last m) ↔ t = true)
    (hb : H.Adj (rectGridPrefixEmb m (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))
        (1, Fin.last m) ↔ b = true)
    (hr : H.Adj (0, Fin.last m) (1, Fin.last m) ↔ r = true) :
    H = extendLadder hm (H.comap (rectGridPrefixEmb m)) t b r := by
  ext x y
  by_cases hx : (x.2 : ℕ) < m <;> by_cases hy : (y.2 : ℕ) < m
  · let x' : Fin 2 × Fin m := (x.1, ⟨x.2, hx⟩)
    let y' : Fin 2 × Fin m := (y.1, ⟨y.2, hy⟩)
    have hx' : rectGridPrefixEmb m x' = x := by ext <;> simp [x']
    have hy' : rectGridPrefixEmb m y' = y := by ext <;> simp [y']
    rw [← hx', ← hy']
    change (H.comap (rectGridPrefixEmb m)).Adj x' y' ↔
      ((extendLadder hm (H.comap (rectGridPrefixEmb m)) t b r).comap
        (rectGridPrefixEmb m)).Adj x' y'
    rw [comap_extendLadder]
  · exact adj_lt_last_iff_extend hm hH ht hb hx hy
  · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := extendLadder ..)]
    exact adj_lt_last_iff_extend hm hH ht hb hy hx
  · have hxm : x.2 = Fin.last m := by ext; simp [Fin.val_last]; omega
    have hym : y.2 = Fin.last m := by ext; simp [Fin.val_last]; omega
    rcases x with ⟨xi, xj⟩; rcases y with ⟨yi, yj⟩; dsimp only at hxm hym; subst hxm hym
    fin_cases xi <;> fin_cases yi <;>
      simp [SimpleGraph.irrefl, SimpleGraph.adj_comm, hr, extendLadder_adj_rung]

/-- Every subgraph $H \le \Gamma_{2, m+1}$ ($m \ge 1$) equals the `Combinatorics.Grid.extendLadder`
reconstruction from its column-prefix restriction and its three rightmost-column edge indicators. -/
theorem eq_extendLadder_of_le {m : ℕ} (hm : 1 ≤ m) {H : SimpleGraph (Fin 2 × Fin (m + 1))}
    (hH : H ≤ rectGridGraph 2 (m + 1)) :
    H = extendLadder hm (H.comap (rectGridPrefixEmb m))
      (by classical exact decide (H.Adj
        (rectGridPrefixEmb m (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) (0, Fin.last m)))
      (by classical exact decide (H.Adj
        (rectGridPrefixEmb m (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) (1, Fin.last m)))
      (by classical exact decide (H.Adj (0, Fin.last m) (1, Fin.last m))) := by
  classical
  exact eq_extendLadder_of_le_iff hm hH (Iff.of_eq decide_eq_true_eq.symm)
    (Iff.of_eq decide_eq_true_eq.symm) (Iff.of_eq decide_eq_true_eq.symm)

private lemma extendLadder_comap_rowSwap {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) (t b r : Bool) :
    (extendLadder hm F t b r).comap (rectGridRowSwap (m + 1)) =
      extendLadder hm (F.comap (rectGridRowSwap m)) b t r := by
  ext x y; rw [SimpleGraph.comap_adj, extendLadder_adj, extendLadder_adj]
  have hsym2_sw : ∀ a c : Fin 2 × Fin (m + 1),
      s(rectGridRowSwap (m + 1) x, rectGridRowSwap (m + 1) y) = s(a, c) ↔
        s(x, y) = s(rectGridRowSwap (m + 1) a, rectGridRowSwap (m + 1) c) := fun a c ↦
    ⟨fun h ↦ by simpa [Sym2.map_mk] using congrArg (Sym2.map (rectGridRowSwap (m + 1))) h,
     fun h ↦ by simpa [Sym2.map_mk] using congrArg (Sym2.map (rectGridRowSwap (m + 1))) h⟩
  have hmap : (∃ x' y', F.Adj x' y' ∧
        rectGridPrefixEmb m x' = rectGridRowSwap (m + 1) x ∧
        rectGridPrefixEmb m y' = rectGridRowSwap (m + 1) y) ↔
      (∃ x' y', (F.comap (rectGridRowSwap m)).Adj x' y' ∧
        rectGridPrefixEmb m x' = x ∧ rectGridPrefixEmb m y' = y) :=
    ⟨fun ⟨x', y', hxy, h1, h2⟩ ↦ ⟨rectGridRowSwap m x', rectGridRowSwap m y', by simpa using hxy,
        by simpa [rectGridRowSwap_rectGridPrefixEmb] using congrArg (rectGridRowSwap (m + 1)) h1,
        by simpa [rectGridRowSwap_rectGridPrefixEmb] using congrArg (rectGridRowSwap (m + 1)) h2⟩,
     fun ⟨x', y', hxy, h1, h2⟩ ↦ ⟨rectGridRowSwap m x', rectGridRowSwap m y', hxy,
       by rw [← h1]; rfl, by rw [← h2]; rfl⟩⟩
  rw [hmap, hsym2_sw, hsym2_sw, hsym2_sw]
  change _ ∨ t = true ∧ s(x, y) = s(rectGridPrefixEmb m (1, _), (1, Fin.last m)) ∨
      b = true ∧ s(x, y) = s(rectGridPrefixEmb m (0, _), (0, Fin.last m)) ∨
      r = true ∧ s(x, y) = s((1, Fin.last m), (0, Fin.last m)) ↔ _
  rw [Sym2.eq_swap (a := (1, Fin.last m)), or_left_comm (a := t = true ∧ _)]

private def rowSwapIso (m : ℕ) (G : SimpleGraph (Fin 2 × Fin m)) :
    G.comap (rectGridRowSwap m) ≃g G :=
  ⟨(rectGridRowSwap m).toEquiv, Iff.rfl⟩

private lemma isTree_comap_rowSwap {m : ℕ} (G : SimpleGraph (Fin 2 × Fin m)) :
    (G.comap (rectGridRowSwap m)).IsTree ↔ G.IsTree := (rowSwapIso m G).isTree_iff

private lemma not_adj_map_last {m : ℕ} (F : SimpleGraph (Fin 2 × Fin m)) (i : Fin 2)
    (z : Fin 2 × Fin (m + 1)) :
    ¬ (F.map (rectGridPrefixEmb m).toEmbedding).Adj (i, Fin.last m) z := by
  rw [SimpleGraph.map_adj]; rintro ⟨x', _, _, hx, _⟩; exact rectGridPrefixEmb_ne_last m x' i hx

private lemma adj_sup_edge_last_left {m : ℕ} (F : SimpleGraph (Fin 2 × Fin m))
    (p : Fin 2 × Fin m) (i j : Fin 2) (hij : i ≠ j) (z : Fin 2 × Fin (m + 1)) :
    ¬ (F.map (rectGridPrefixEmb m).toEmbedding ⊔
        SimpleGraph.edge (rectGridPrefixEmb m p) (i, Fin.last m)).Adj (j, Fin.last m) z := by
  rintro (h | h)
  · exact not_adj_map_last F j z h
  · rw [SimpleGraph.edge_adj] at h
    rcases h.1 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact rectGridPrefixEmb_ne_last m p j h1.symm
    · exact hij (congrArg Prod.fst h1).symm

private lemma extendLadder_true_false_false_spec {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) :
    let G₁ := extendLadder hm F true false false
    let q₀ : Fin 2 × Fin m := (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    let u₀ : Fin 2 × Fin (m + 1) := (0, Fin.last m)
    let u₁ : Fin 2 × Fin (m + 1) := (1, Fin.last m)
    (G₁.IsAcyclic ↔ F.IsAcyclic) ∧ (∀ z, ¬ G₁.Adj u₁ z) ∧
      (∀ v, G₁.Reachable (rectGridPrefixEmb m v) u₀ ↔ F.Reachable v q₀) ∧
      (∀ x y, G₁.Reachable (rectGridPrefixEmb m x) (rectGridPrefixEmb m y) ↔
        F.Reachable x y) := by
  let q₀ : Fin 2 × Fin m := (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
  let p₀ := rectGridPrefixEmb m q₀
  let u₀ : Fin 2 × Fin (m + 1) := (0, Fin.last m)
  let u₁ : Fin 2 × Fin (m + 1) := (1, Fin.last m)
  let G₀ := F.map (rectGridPrefixEmb m).toEmbedding
  let G₁ := G₀ ⊔ SimpleGraph.edge p₀ u₀
  have hG₁ : extendLadder hm F true false false = G₁ := by
    simp [extendLadder_def, G₁, G₀, p₀, q₀, u₀]
  have hp0u0 : u₀ ≠ p₀ := (rectGridPrefixEmb_ne_last m q₀ 0).symm
  have hiso0 : ∀ z, ¬ G₀.Adj u₀ z := not_adj_map_last F 0
  have hG₁e : G₁ = G₀ ⊔ SimpleGraph.edge u₀ p₀ := by rw [SimpleGraph.edge_comm]
  rw [hG₁]
  refine ⟨?_, adj_sup_edge_last_left F q₀ 0 1 (by simp), fun v ↦ ?_, fun x y ↦ ?_⟩
  · rw [hG₁e, isolated_sup_edge_isAcyclic G₀ hp0u0 hiso0]
    exact isAcyclic_map_iff (rectGridPrefixEmb m).toEmbedding
  · rw [hG₁e, isolated_sup_edge_reachable_left G₀ hp0u0 hiso0 (rectGridPrefixEmb_ne_last m v 0)]
    exact reachable_map_iff (rectGridPrefixEmb m).toEmbedding v q₀
  · rw [hG₁e, isolated_sup_edge_reachable_ne G₀ hp0u0 hiso0
      (rectGridPrefixEmb_ne_last m x 0) (rectGridPrefixEmb_ne_last m y 0)]
    exact reachable_map_iff (rectGridPrefixEmb m).toEmbedding x y

/-- Extension $(t, b, r) = (\mathrm{true}, \mathrm{false}, \mathrm{true})$ yields a tree iff $F$
is a tree. -/
theorem isTree_extendLadder_true_false_true {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) :
    (extendLadder hm F true false true).IsTree ↔ F.IsTree := by
  obtain ⟨hacyc1, hiso1, -, h_emb1⟩ := extendLadder_true_false_false_spec hm F
  let G₁ := extendLadder hm F true false false
  let G₂ := extendLadder hm F true false true
  let q₀ : Fin 2 × Fin m := (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
  let u₀ : Fin 2 × Fin (m + 1) := (0, Fin.last m)
  let u₁ : Fin 2 × Fin (m + 1) := (1, Fin.last m)
  have hG₂ : G₂ = G₁ ⊔ SimpleGraph.edge u₁ u₀ := by
    rw [SimpleGraph.edge_comm]; simp [G₂, G₁, extendLadder_def, u₀, u₁]
  have hu01 : u₁ ≠ u₀ := fun h ↦ absurd (congrArg Prod.fst h) (by change (1 : Fin 2) ≠ 0; decide)
  have hacyc : G₂.IsAcyclic ↔ F.IsAcyclic := by
    rw [hG₂, isolated_sup_edge_isAcyclic G₁ hu01 hiso1, hacyc1]
  have hreach : ∀ x y : Fin 2 × Fin m,
      G₂.Reachable (rectGridPrefixEmb m x) (rectGridPrefixEmb m y) ↔ F.Reachable x y := fun x y ↦ by
    rw [hG₂, isolated_sup_edge_reachable_ne G₁ hu01 hiso1
      (rectGridPrefixEmb_ne_last m x 1) (rectGridPrefixEmb_ne_last m y 1)]
    exact h_emb1 x y
  rw [SimpleGraph.isTree_iff, SimpleGraph.isTree_iff, hacyc]
  refine and_congr ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩ Iff.rfl
  · have hne : Nonempty (Fin 2 × Fin m) := ⟨q₀⟩
    exact ⟨fun x y ↦ (hreach x y).mp (hc (rectGridPrefixEmb m x) (rectGridPrefixEmb m y))⟩
  · have hne : Nonempty (Fin 2 × Fin (m + 1)) := ⟨u₀⟩
    have hto : ∀ w : Fin 2 × Fin (m + 1), G₂.Reachable u₀ w := fun w ↦ by
      by_cases hw : (w.2 : ℕ) < m
      · let w' : Fin 2 × Fin m := (w.1, ⟨w.2, hw⟩)
        have hww' : rectGridPrefixEmb m w' = w := by ext <;> simp [w']
        exact hww' ▸ ((extendLadder_adj_top hm F true false true).mpr rfl).symm.reachable.trans
          ((hreach q₀ w').mpr (hc q₀ w'))
      · have hwm : w.2 = Fin.last m := by ext; simp [Fin.val_last]; omega
        rcases w with ⟨wi, wj⟩; dsimp only at hwm; subst hwm
        fin_cases wi <;> [exact .rfl;
          exact ((extendLadder_adj_rung hm F true false true).mpr rfl).reachable]
    exact ⟨fun x y ↦ (hto x).symm.trans (hto y)⟩

/-- Extension $(t, b, r) = (\mathrm{false}, \mathrm{true}, \mathrm{true})$ yields a tree iff $F$
is a tree. -/
theorem isTree_extendLadder_false_true_true {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) :
    (extendLadder hm F false true true).IsTree ↔ F.IsTree := by
  rw [← isTree_comap_rowSwap, extendLadder_comap_rowSwap, isTree_extendLadder_true_false_true,
    isTree_comap_rowSwap]

private lemma extendLadder_true_true_false_spec {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) :
    let G := extendLadder hm F true true false
    let q₀ : Fin 2 × Fin m := (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    let q₁ : Fin 2 × Fin m := (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    let u₀ : Fin 2 × Fin (m + 1) := (0, Fin.last m)
    let u₁ : Fin 2 × Fin (m + 1) := (1, Fin.last m)
    (G.IsAcyclic ↔ F.IsAcyclic) ∧ (G.Reachable u₀ u₁ ↔ F.Reachable q₀ q₁) ∧
      (∀ v, G.Reachable (rectGridPrefixEmb m v) u₀ ↔ F.Reachable v q₀) ∧
      (∀ v, G.Reachable (rectGridPrefixEmb m v) u₁ ↔ F.Reachable v q₁) ∧
      (∀ x y, G.Reachable (rectGridPrefixEmb m x) (rectGridPrefixEmb m y) ↔
        F.Reachable x y) := by
  let q₀ : Fin 2 × Fin m := (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
  let q₁ : Fin 2 × Fin m := (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
  let p₀ := rectGridPrefixEmb m q₀
  let p₁ := rectGridPrefixEmb m q₁
  let u₀ : Fin 2 × Fin (m + 1) := (0, Fin.last m)
  let u₁ : Fin 2 × Fin (m + 1) := (1, Fin.last m)
  let G₀ := F.map (rectGridPrefixEmb m).toEmbedding
  let G₁ := G₀ ⊔ SimpleGraph.edge p₀ u₀
  let G₂ := G₁ ⊔ SimpleGraph.edge p₁ u₁
  have hG₂ : extendLadder hm F true true false = G₂ := by
    simp [extendLadder_def, G₂, G₁, G₀, p₀, p₁, q₀, q₁, u₀, u₁]
  have hp0u0 : u₀ ≠ p₀ := (rectGridPrefixEmb_ne_last m q₀ 0).symm
  have hp1u1 : u₁ ≠ p₁ := (rectGridPrefixEmb_ne_last m q₁ 1).symm
  have hu01 : u₀ ≠ u₁ := fun h ↦ absurd (congrArg Prod.fst h) (by change (0 : Fin 2) ≠ 1; decide)
  have hiso0 : ∀ z, ¬ G₀.Adj u₀ z := not_adj_map_last F 0
  have hiso1 : ∀ z, ¬ G₁.Adj u₁ z := adj_sup_edge_last_left F q₀ 0 1 (by decide)
  have hG₁e : G₁ = G₀ ⊔ SimpleGraph.edge u₀ p₀ := by rw [SimpleGraph.edge_comm]
  have hG₂e : G₂ = G₁ ⊔ SimpleGraph.edge u₁ p₁ := by rw [SimpleGraph.edge_comm]
  rw [hG₂]
  refine ⟨?_, ?_, fun v ↦ ?_, fun v ↦ ?_, fun x y ↦ ?_⟩
  · rw [hG₂e, isolated_sup_edge_isAcyclic G₁ hp1u1 hiso1, hG₁e,
      isolated_sup_edge_isAcyclic G₀ hp0u0 hiso0]
    exact isAcyclic_map_iff (rectGridPrefixEmb m).toEmbedding
  · rw [hG₂e, isolated_sup_edge_reachable_left G₁ hp1u1 hiso1 hu01, hG₁e]
    have hr := isolated_sup_edge_reachable_left G₀ hp0u0 hiso0 (rectGridPrefixEmb_ne_last m q₁ 0)
    have hr1 : (G₀ ⊔ SimpleGraph.edge u₀ p₀).Reachable p₁ u₀ ↔
        (G₀ ⊔ SimpleGraph.edge u₀ p₀).Reachable u₀ p₁ := SimpleGraph.reachable_comm
    rw [← hr1]; dsimp only [p₁]; rw [hr, SimpleGraph.reachable_comm]; dsimp only [p₀, G₀]
    exact reachable_map_iff (rectGridPrefixEmb m).toEmbedding q₀ q₁
  · rw [hG₂e, isolated_sup_edge_reachable_ne G₁ hp1u1 hiso1 (rectGridPrefixEmb_ne_last m v 1) hu01,
      hG₁e, isolated_sup_edge_reachable_left G₀ hp0u0 hiso0 (rectGridPrefixEmb_ne_last m v 0)]
    exact reachable_map_iff (rectGridPrefixEmb m).toEmbedding v q₀
  · rw [hG₂e, isolated_sup_edge_reachable_left G₁ hp1u1 hiso1 (rectGridPrefixEmb_ne_last m v 1),
      hG₁e, isolated_sup_edge_reachable_ne G₀ hp0u0 hiso0
        (rectGridPrefixEmb_ne_last m v 0) (rectGridPrefixEmb_ne_last m q₁ 0)]
    exact reachable_map_iff (rectGridPrefixEmb m).toEmbedding v q₁
  · rw [hG₂e, isolated_sup_edge_reachable_ne G₁ hp1u1 hiso1
        (rectGridPrefixEmb_ne_last m x 1) (rectGridPrefixEmb_ne_last m y 1),
      hG₁e, isolated_sup_edge_reachable_ne G₀ hp0u0 hiso0
        (rectGridPrefixEmb_ne_last m x 0) (rectGridPrefixEmb_ne_last m y 0)]
    exact reachable_map_iff (rectGridPrefixEmb m).toEmbedding x y

/-- Extension $(t, b, r) = (\mathrm{true}, \mathrm{true}, \mathrm{false})$ yields a tree iff $F$
is a tree. -/
theorem isTree_extendLadder_true_true_false {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) :
    (extendLadder hm F true true false).IsTree ↔ F.IsTree := by
  obtain ⟨hacyc, -, h_emb_u0, h_emb_u1, h_emb⟩ := extendLadder_true_true_false_spec hm F
  let q₀ : Fin 2 × Fin m := (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
  let q₁ : Fin 2 × Fin m := (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
  rw [SimpleGraph.isTree_iff, SimpleGraph.isTree_iff, hacyc]
  refine and_congr ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩ Iff.rfl
  · have hne : Nonempty (Fin 2 × Fin m) := ⟨q₀⟩
    exact ⟨fun x y ↦ (h_emb x y).mp (hc (rectGridPrefixEmb m x) (rectGridPrefixEmb m y))⟩
  · have hne : Nonempty (Fin 2 × Fin (m + 1)) := ⟨(0, Fin.last m)⟩
    have hto : ∀ w : Fin 2 × Fin (m + 1),
        (extendLadder hm F true true false).Reachable (rectGridPrefixEmb m q₀) w := fun w ↦ by
      by_cases hw : (w.2 : ℕ) < m
      · let w' : Fin 2 × Fin m := (w.1, ⟨w.2, hw⟩)
        have hww' : rectGridPrefixEmb m w' = w := by ext <;> simp [w']
        exact hww' ▸ (h_emb q₀ w').mpr (hc q₀ w')
      · have hwm : w.2 = Fin.last m := by ext; simp [Fin.val_last]; omega
        rcases w with ⟨wi, wj⟩; dsimp only at hwm; subst hwm
        fin_cases wi <;> [exact ((extendLadder_adj_top hm F true true false).mpr rfl).reachable;
          exact ((h_emb q₀ q₁).mpr (hc q₀ q₁)).trans
            ((extendLadder_adj_bot hm F true true false).mpr rfl).reachable]
    exact ⟨fun x y ↦ (hto x).symm.trans (hto y)⟩

/-- Extension $(t, b, r) = (\mathrm{true}, \mathrm{true}, \mathrm{true})$ yields a tree iff $F$
is a two-column split forest. -/
theorem isTree_extendLadder_true_true_true {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) :
    (extendLadder hm F true true true).IsTree ↔
      F.IsAcyclic ∧
        ¬ F.Reachable (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
            (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ∧
        ∀ v, F.Reachable v (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ∨
             F.Reachable v (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) := by
  obtain ⟨hacyc2, h_u0u1, h_emb_u0, h_emb_u1, h_emb2⟩ := extendLadder_true_true_false_spec hm F
  let G₂ := extendLadder hm F true true false
  let G₃ := extendLadder hm F true true true
  let q₀ : Fin 2 × Fin m := (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
  let q₁ : Fin 2 × Fin m := (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
  let u₀ : Fin 2 × Fin (m + 1) := (0, Fin.last m)
  let u₁ : Fin 2 × Fin (m + 1) := (1, Fin.last m)
  have hG₃ : G₃ = G₂ ⊔ SimpleGraph.edge u₀ u₁ := by simp [G₃, G₂, extendLadder_def, u₀, u₁]
  have hu01 : u₀ ≠ u₁ := fun h ↦ absurd (congrArg Prod.fst h) (by change (0 : Fin 2) ≠ 1; decide)
  have hnadj : ¬ G₂.Adj u₀ u₁ := by
    rw [show ¬ G₂.Adj u₀ u₁ ↔ _ from Iff.rfl, extendLadder_adj_rung]; simp
  have hacyc3 : G₃.IsAcyclic ↔ F.IsAcyclic ∧ ¬ F.Reachable q₀ q₁ := by
    rw [hG₃, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff, hacyc2, h_u0u1]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hr ↦ (h2 hr).elim hu01 hnadj⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun hr ↦ False.elim (h2 hr)⟩⟩
  have hconn3 : G₃.Connected ↔ ∀ v, F.Reachable v q₀ ∨ F.Reachable v q₁ := by
    have h0 : G₃.Adj (rectGridPrefixEmb m q₀) u₀ := (extendLadder_adj_top hm F _ _ _).mpr rfl
    have h1 : G₃.Adj u₀ u₁ := (extendLadder_adj_rung hm F _ _ _).mpr rfl
    have h2 : G₃.Adj (rectGridPrefixEmb m q₁) u₁ := (extendLadder_adj_bot hm F _ _ _).mpr rfl
    refine ⟨fun hc v ↦ ?_, fun hr ↦ ?_⟩
    · have hwalk : ∀ {x y : Fin 2 × Fin (m + 1)}, (G₂ ⊔ SimpleGraph.edge u₀ u₁).Walk x y →
          y = u₀ ∨ y = u₁ → G₂.Reachable x u₀ ∨ G₂.Reachable x u₁ := by
        intro x y p hy
        induction p with
        | nil => exact hy.imp (by rintro rfl; rfl) (by rintro rfl; rfl)
        | @cons a b c hadj _ ih =>
          rcases hadj with hadj | hadj
          · exact (ih hy).imp hadj.reachable.trans hadj.reachable.trans
          · rw [SimpleGraph.edge_adj] at hadj
            rcases hadj.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl .rfl; exact Or.inr .rfl]
      obtain ⟨w⟩ := hc (rectGridPrefixEmb m v) u₀
      exact (hwalk (hG₃ ▸ w) (Or.inl rfl)).imp (h_emb_u0 v).mp (h_emb_u1 v).mp
    · have hne : Nonempty (Fin 2 × Fin (m + 1)) := ⟨u₀⟩
      have hto : ∀ w : Fin 2 × Fin (m + 1), G₃.Reachable w u₀ := fun w ↦ by
        by_cases hw : (w.2 : ℕ) < m
        · let w' : Fin 2 × Fin m := (w.1, ⟨w.2, hw⟩)
          have hww' : rectGridPrefixEmb m w' = w := by ext <;> simp [w']
          rw [← hww']
          rcases hr w' with hq0 | hq1
          · exact (((h_emb2 w' q₀).mpr hq0).mono (hG₃ ▸ le_sup_left)).trans h0.reachable
          · exact (((h_emb2 w' q₁).mpr hq1).mono (hG₃ ▸ le_sup_left)).trans
              (h2.reachable.trans h1.symm.reachable)
        · have hwm : w.2 = Fin.last m := by ext; simp [Fin.val_last]; omega
          rcases w with ⟨wi, wj⟩; dsimp only at hwm; subst hwm
          fin_cases wi <;> [exact .rfl; exact h1.symm.reachable]
      exact ⟨fun x y ↦ (hto x).trans (hto y).symm⟩
  rw [SimpleGraph.isTree_iff, hacyc3, hconn3]; tauto

private lemma not_reachable_prefix_last_false_false {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) (r : Bool) (i : Fin 2) :
    ¬ (extendLadder hm F false false r).Reachable
        (rectGridPrefixEmb m (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) (i, Fin.last m) := by
  have hcol : ∀ {a b : Fin 2 × Fin (m + 1)},
      (extendLadder hm F false false r).Adj a b → ((a.2 : ℕ) < m ↔ (b.2 : ℕ) < m) := fun h ↦ by
    rw [extendLadder_adj] at h
    rcases h with ⟨a', b', _, rfl, rfl⟩ | ⟨ht, _⟩ | ⟨hb, _⟩ | ⟨_, hr⟩
    · simp [Fin.val_castSucc, a'.2.isLt, b'.2.isLt]
    · cases ht
    · cases hb
    · rcases Sym2.eq_iff.mp hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Fin.val_last]
  have hwalk : ∀ {a b : Fin 2 × Fin (m + 1)}, (extendLadder hm F false false r).Walk a b →
      ((a.2 : ℕ) < m ↔ (b.2 : ℕ) < m) := fun p ↦ by
    induction p with | nil => rfl | cons h _ ih => exact (hcol h).trans ih
  rintro ⟨w⟩; have hbad := hwalk w
  simp only [rectGridPrefixEmb_apply, Fin.val_castSucc, Fin.val_last,
    lt_self_iff_false, iff_false] at hbad
  exact hbad (Nat.sub_lt hm Nat.zero_lt_one)

private lemma walk_to_isolated_false_aux {V : Type*} (G : SimpleGraph V) {u v : V}
    (hne : v ≠ u) (hiso : ∀ z, ¬ G.Adj v z) (q : G.Walk v u) : False := by
  cases q with | nil => exact hne rfl | cons h _ => exact hiso _ h

private lemma walk_to_isolated_false {V : Type*} (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) (hiso : ∀ z, ¬ G.Adj v z) : ¬ G.Reachable u v :=
  fun ⟨w⟩ ↦ walk_to_isolated_false_aux G hne.symm hiso w.reverse

/-- No extension with $(t, b) = (\mathrm{false}, \mathrm{false})$ is a tree. -/
theorem not_isTree_extendLadder_false_false {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) (r : Bool) :
    ¬ (extendLadder hm F false false r).IsTree :=
  fun ht ↦ not_reachable_prefix_last_false_false hm F r 0 (ht.connected _ _)

/-- Extension $(t, b, r) = (\mathrm{true}, \mathrm{false}, \mathrm{false})$ is not a tree. -/
theorem not_isTree_extendLadder_true_false_false {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) :
    ¬ (extendLadder hm F true false false).IsTree := by
  intro ht
  obtain ⟨-, hiso1, -, -⟩ := extendLadder_true_false_false_spec hm F
  exact walk_to_isolated_false _ (fun h ↦ absurd (congrArg Prod.fst h)
    (by change (0 : Fin 2) ≠ 1; decide)) hiso1 (ht.connected (0, Fin.last m) (1, Fin.last m))

/-- Extension $(t, b, r) = (\mathrm{false}, \mathrm{true}, \mathrm{false})$ is not a tree. -/
theorem not_isTree_extendLadder_false_true_false {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) :
    ¬ (extendLadder hm F false true false).IsTree := by
  rw [← isTree_comap_rowSwap, extendLadder_comap_rowSwap]
  exact not_isTree_extendLadder_true_false_false hm _

/-- Split-forest boundary predicate on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,(m + 1)$: acyclicity,
non-reachability between $(0, m)$ and $(1, m)$, and reachability of every vertex to one of them. -/
def IsSplitEnds {m : ℕ} (H : SimpleGraph (Fin 2 × Fin (m + 1))) : Prop :=
  H.IsAcyclic ∧
    ¬ H.Reachable (0, Fin.last m) (1, Fin.last m) ∧
    ∀ w, H.Reachable w (0, Fin.last m) ∨ H.Reachable w (1, Fin.last m)

/-- Definitional unfolding of `Combinatorics.Grid.IsSplitEnds`. -/
lemma isSplitEnds_def {m : ℕ} (H : SimpleGraph (Fin 2 × Fin (m + 1))) :
    IsSplitEnds H ↔ H.IsAcyclic ∧
      ¬ H.Reachable (0, Fin.last m) (1, Fin.last m) ∧
      ∀ w, H.Reachable w (0, Fin.last m) ∨ H.Reachable w (1, Fin.last m) := Iff.rfl

private lemma isSplitEnds_comap_rowSwap {m : ℕ} (H : SimpleGraph (Fin 2 × Fin (m + 1))) :
    IsSplitEnds (H.comap (rectGridRowSwap (m + 1))) ↔ IsSplitEnds H := by
  let e := rowSwapIso (m + 1) H
  have heq : ∀ x y : Fin 2 × Fin (m + 1),
      (H.comap (rectGridRowSwap (m + 1))).Reachable x y ↔
        H.Reachable (rectGridRowSwap (m + 1) x) (rectGridRowSwap (m + 1) y) := fun x y ↦
    ⟨fun ⟨w⟩ ↦ ⟨w.map e.toHom⟩, fun ⟨w⟩ ↦ by
      have w' : (H.comap (rectGridRowSwap (m + 1))).Walk
          ((rectGridRowSwap (m + 1)) ((rectGridRowSwap (m + 1)) x))
          ((rectGridRowSwap (m + 1)) ((rectGridRowSwap (m + 1)) y)) := w.map e.symm.toHom
      simpa using w'.reachable⟩
  refine ⟨fun ⟨ha, hnr, hr⟩ ↦ ⟨e.isAcyclic_iff.mp ha, fun h ↦ hnr ((heq _ _).mpr ?_), fun w ↦ ?_⟩,
    fun ⟨ha, hnr, hr⟩ ↦ ⟨e.isAcyclic_iff.mpr ha, fun h ↦ hnr ?_, fun w ↦ ?_⟩⟩
  · simpa [rectGridRowSwap_apply_zero, rectGridRowSwap_apply_one] using h.symm
  · rcases hr (rectGridRowSwap (m + 1) w) with hw | hw <;>
      [right; left] <;> simpa using (heq _ _).mp hw
  · simpa [rectGridRowSwap_apply_zero, rectGridRowSwap_apply_one] using ((heq _ _).mp h).symm
  · rcases hr (rectGridRowSwap (m + 1) w) with hw | hw <;>
      [right; left] <;> exact (heq _ _).mpr (by simpa using hw)

/-- Extension $(t, b, r) = (\mathrm{true}, \mathrm{false}, \mathrm{false})$ satisfies
`Combinatorics.Grid.IsSplitEnds` iff $F$ is a tree. -/
theorem isSplitEnds_extendLadder_true_false_false {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) :
    IsSplitEnds (extendLadder hm F true false false) ↔ F.IsTree := by
  obtain ⟨hacyc, hiso1, h_u0, -⟩ := extendLadder_true_false_false_spec hm F
  let G₁ := extendLadder hm F true false false
  let q₀ : Fin 2 × Fin m := (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
  have hnr : ¬ G₁.Reachable (0, Fin.last m) (1, Fin.last m) :=
    walk_to_isolated_false G₁ (fun h ↦ absurd (congrArg Prod.fst h)
      (by change (0 : Fin 2) ≠ 1; decide)) hiso1
  have hnot_u1 : ∀ v : Fin 2 × Fin m,
      ¬ G₁.Reachable (rectGridPrefixEmb m v) (1, Fin.last m) := fun v ↦
    walk_to_isolated_false G₁ (rectGridPrefixEmb_ne_last m v 1) hiso1
  rw [IsSplitEnds, hacyc, SimpleGraph.isTree_iff]
  refine ⟨fun ⟨hF, _, hr⟩ ↦ ?_, fun ⟨hc, hF⟩ ↦ ⟨hF, hnr, fun w ↦ ?_⟩⟩
  · have hne : Nonempty (Fin 2 × Fin m) := ⟨q₀⟩
    exact ⟨⟨fun x y ↦ ((hr (rectGridPrefixEmb m x)).elim (h_u0 x).mp (absurd · (hnot_u1 x))).trans
      ((hr (rectGridPrefixEmb m y)).elim (h_u0 y).mp (absurd · (hnot_u1 y))).symm⟩, hF⟩
  · by_cases hw : (w.2 : ℕ) < m
    · let w' : Fin 2 × Fin m := (w.1, ⟨w.2, hw⟩)
      have hww' : rectGridPrefixEmb m w' = w := by ext <;> simp [w']
      exact hww' ▸ Or.inl ((h_u0 w').mpr (hc w' q₀))
    · have hwm : w.2 = Fin.last m := by ext; simp [Fin.val_last]; omega
      rcases w with ⟨wi, wj⟩; dsimp only at hwm; subst hwm
      fin_cases wi <;> [exact Or.inl .rfl; exact Or.inr .rfl]

/-- Extension $(t, b, r) = (\mathrm{false}, \mathrm{true}, \mathrm{false})$ satisfies
`Combinatorics.Grid.IsSplitEnds` iff $F$ is a tree. -/
theorem isSplitEnds_extendLadder_false_true_false {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) :
    IsSplitEnds (extendLadder hm F false true false) ↔ F.IsTree := by
  rw [← isSplitEnds_comap_rowSwap, extendLadder_comap_rowSwap,
    isSplitEnds_extendLadder_true_false_false, isTree_comap_rowSwap]

/-- Extension $(t, b, r) = (\mathrm{true}, \mathrm{true}, \mathrm{false})$ satisfies
`Combinatorics.Grid.IsSplitEnds` iff $F$ is a two-column split forest. -/
theorem isSplitEnds_extendLadder_true_true_false {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) :
    IsSplitEnds (extendLadder hm F true true false) ↔
      F.IsAcyclic ∧
        ¬ F.Reachable (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
            (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ∧
        ∀ v, F.Reachable v (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ∨
             F.Reachable v (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) := by
  obtain ⟨hacyc, h_u0u1, h_emb_u0, h_emb_u1, -⟩ := extendLadder_true_true_false_spec hm F
  rw [IsSplitEnds, hacyc, h_u0u1]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun hr v ↦
    (hr (rectGridPrefixEmb m v)).imp (h_emb_u0 v).mp (h_emb_u1 v).mp, fun hr w ↦ ?_⟩)
  by_cases hw : (w.2 : ℕ) < m
  · let w' : Fin 2 × Fin m := (w.1, ⟨w.2, hw⟩)
    have hww' : rectGridPrefixEmb m w' = w := by ext <;> simp [w']
    exact hww' ▸ (hr w').imp (h_emb_u0 w').mpr (h_emb_u1 w').mpr
  · have hwm : w.2 = Fin.last m := by ext; simp [Fin.val_last]; omega
    rcases w with ⟨wi, wj⟩; dsimp only at hwm; subst hwm
    fin_cases wi <;> [exact Or.inl .rfl; exact Or.inr .rfl]

/-- No extension with $r = \mathrm{true}$ satisfies `Combinatorics.Grid.IsSplitEnds`. -/
theorem not_isSplitEnds_rung_true {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) (t b : Bool) :
    ¬ IsSplitEnds (extendLadder hm F t b true) :=
  fun ⟨_, hnr, _⟩ ↦ hnr ((extendLadder_adj_rung hm F t b true).mpr rfl).reachable

/-- Extension $(t, b, r) = (\mathrm{false}, \mathrm{false}, \mathrm{false})$ does not satisfy
`Combinatorics.Grid.IsSplitEnds`. -/
theorem not_isSplitEnds_false_false_false {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin 2 × Fin m)) :
    ¬ IsSplitEnds (extendLadder hm F false false false) := fun ⟨_, _, hr⟩ ↦
  (hr (rectGridPrefixEmb m (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))).elim
    (not_reachable_prefix_last_false_false hm F false 0)
    (not_reachable_prefix_last_false_false hm F false 1)

end SplitForestAndExtend

/-! ### Coupled Bijections, Recurrences, and Exponential Bounds -/

section Enumeration

/-- Explicit bijection decomposing spanning trees of `Combinatorics.Grid.rectGridGraph` $2$
$(m + 1)$ ($m \ge 1$) into three copies of spanning trees of `Combinatorics.Grid.rectGridGraph`
$2$ $m$ and one copy of `Combinatorics.Grid.TwoColumnSplitForest` $m$. -/
noncomputable def spanningTreeRectGridTwoSuccEquiv (m : ℕ) (hm : 1 ≤ m) :
    (rectGridGraph 2 (m + 1)).SpanningTree ≃
      Fin 3 × (rectGridGraph 2 m).SpanningTree ⊕ TwoColumnSplitForest m where
  toFun T := by
    classical
    let F := T.toSimpleGraph.comap (rectGridPrefixEmb m)
    have hFle : F ≤ rectGridGraph 2 m := fun u v huv ↦
      (rectGridPrefixEmb m).map_rel_iff.mp (T.le huv)
    let p₀ := rectGridPrefixEmb m (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    let p₁ := rectGridPrefixEmb m (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    let u₀ : Fin 2 × Fin (m + 1) := (0, Fin.last m)
    let u₁ : Fin 2 × Fin (m + 1) := (1, Fin.last m)
    let hEq (t b r : Bool) (ht' : T.toSimpleGraph.Adj p₀ u₀ ↔ t = true)
        (hb' : T.toSimpleGraph.Adj p₁ u₁ ↔ b = true)
        (hr' : T.toSimpleGraph.Adj u₀ u₁ ↔ r = true) :=
      eq_extendLadder_of_le_iff hm T.le ht' hb' hr'
    let tT {P : Prop} (h : P) : P ↔ true = true := ⟨fun _ ↦ rfl, fun _ ↦ h⟩
    let tF {P : Prop} (h : ¬ P) : P ↔ false = true := ⟨(absurd · h), Bool.noConfusion⟩
    by_cases ht : T.toSimpleGraph.Adj p₀ u₀
    · by_cases hb : T.toSimpleGraph.Adj p₁ u₁
      · by_cases hr : T.toSimpleGraph.Adj u₀ u₁
        · have hsp := (isTree_extendLadder_true_true_true hm F).mp
            (hEq true true true (tT ht) (tT hb) (tT hr) ▸ T.isTree)
          exact Sum.inr (TwoColumnSplitForest.mkOfPos hm F hFle hsp.1 hsp.2.1 hsp.2.2)
        · exact Sum.inl (2, ⟨F, hFle, (isTree_extendLadder_true_true_false hm F).mp
            (hEq true true false (tT ht) (tT hb) (tF hr) ▸ T.isTree)⟩)
      · by_cases hr : T.toSimpleGraph.Adj u₀ u₁
        · exact Sum.inl (0, ⟨F, hFle, (isTree_extendLadder_true_false_true hm F).mp
            (hEq true false true (tT ht) (tF hb) (tT hr) ▸ T.isTree)⟩)
        · exact False.elim (not_isTree_extendLadder_true_false_false hm F
            (hEq true false false (tT ht) (tF hb) (tF hr) ▸ T.isTree))
    · by_cases hb : T.toSimpleGraph.Adj p₁ u₁
      · by_cases hr : T.toSimpleGraph.Adj u₀ u₁
        · exact Sum.inl (1, ⟨F, hFle, (isTree_extendLadder_false_true_true hm F).mp
            (hEq false true true (tF ht) (tT hb) (tT hr) ▸ T.isTree)⟩)
        · exact False.elim (not_isTree_extendLadder_false_true_false hm F
            (hEq false true false (tF ht) (tT hb) (tF hr) ▸ T.isTree))
      · have hTeq := eq_extendLadder_of_le hm T.le
        rw [decide_eq_false ht, decide_eq_false hb] at hTeq
        exact False.elim (not_isTree_extendLadder_false_false hm F _ (hTeq ▸ T.isTree))
  invFun
    | Sum.inl (0, T) => ⟨_, (extendLadder_le_iff hm T.toSimpleGraph true false true).mpr T.le,
        (isTree_extendLadder_true_false_true hm _).mpr T.isTree⟩
    | Sum.inl (1, T) => ⟨_, (extendLadder_le_iff hm T.toSimpleGraph false true true).mpr T.le,
        (isTree_extendLadder_false_true_true hm _).mpr T.isTree⟩
    | Sum.inl (2, T) => ⟨_, (extendLadder_le_iff hm T.toSimpleGraph true true false).mpr T.le,
        (isTree_extendLadder_true_true_false hm _).mpr T.isTree⟩
    | Sum.inr F => ⟨_, (extendLadder_le_iff hm F.1 true true true).mpr F.le,
        (isTree_extendLadder_true_true_true hm _).mpr
          ⟨F.isAcyclic, F.not_reachable hm, fun v ↦ F.reachable_or v hm⟩⟩
  left_inv T := by
    classical
    apply SimpleGraph.SpanningTree.ext; dsimp only
    let p₀ := rectGridPrefixEmb m (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    let p₁ := rectGridPrefixEmb m (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    let u₀ : Fin 2 × Fin (m + 1) := (0, Fin.last m)
    let u₁ : Fin 2 × Fin (m + 1) := (1, Fin.last m)
    let hEq (t b r : Bool) (ht' : T.toSimpleGraph.Adj p₀ u₀ ↔ t = true)
        (hb' : T.toSimpleGraph.Adj p₁ u₁ ↔ b = true)
        (hr' : T.toSimpleGraph.Adj u₀ u₁ ↔ r = true) :=
      eq_extendLadder_of_le_iff hm T.le ht' hb' hr'
    let tT {P : Prop} (h : P) : P ↔ true = true := ⟨fun _ ↦ rfl, fun _ ↦ h⟩
    let tF {P : Prop} (h : ¬ P) : P ↔ false = true := ⟨(absurd · h), Bool.noConfusion⟩
    by_cases ht : T.toSimpleGraph.Adj p₀ u₀ <;> by_cases hb : T.toSimpleGraph.Adj p₁ u₁
    · by_cases hr : T.toSimpleGraph.Adj u₀ u₁ <;>
        (have h1 := ht; have h2 := hb; have h3 := hr; dsimp only [p₀, p₁, u₀, u₁] at h1 h2 h3;
         simp only [h1, h2, h3, ↓reduceDIte])
      · exact (hEq true true true (tT ht) (tT hb) (tT hr)).symm
      · exact (hEq true true false (tT ht) (tT hb) (tF hr)).symm
    · by_cases hr : T.toSimpleGraph.Adj u₀ u₁ <;>
        (have h1 := ht; have h2 := hb; have h3 := hr; dsimp only [p₀, p₁, u₀, u₁] at h1 h2 h3;
         simp only [h1, h2, h3, ↓reduceDIte])
      · exact (hEq true false true (tT ht) (tF hb) (tT hr)).symm
      · exact False.elim (not_isTree_extendLadder_true_false_false hm _
          (hEq true false false (tT ht) (tF hb) (tF hr) ▸ T.isTree))
    · by_cases hr : T.toSimpleGraph.Adj u₀ u₁ <;>
        (have h1 := ht; have h2 := hb; have h3 := hr; dsimp only [p₀, p₁, u₀, u₁] at h1 h2 h3;
         simp only [h1, h2, h3, ↓reduceDIte])
      · exact (hEq false true true (tF ht) (tT hb) (tT hr)).symm
      · exact False.elim (not_isTree_extendLadder_false_true_false hm _
          (hEq false true false (tF ht) (tT hb) (tF hr) ▸ T.isTree))
    · have hTeq := eq_extendLadder_of_le hm T.le
      rw [decide_eq_false ht, decide_eq_false hb] at hTeq
      exact False.elim (not_isTree_extendLadder_false_false hm _ _ (hTeq ▸ T.isTree))
  right_inv x := by
    classical
    rcases x with ⟨i, T⟩ | F
    · fin_cases i <;> simp only [extendLadder_adj_top, extendLadder_adj_bot,
        extendLadder_adj_rung, Bool.false_eq_true, ↓reduceDIte, comap_extendLadder] <;> rfl
    · simp only [extendLadder_adj_top, extendLadder_adj_bot, extendLadder_adj_rung,
        ↓reduceDIte, comap_extendLadder]; rfl

/-- Explicit bijection decomposing `Combinatorics.Grid.TwoColumnSplitForest` $(m + 1)$ ($m \ge 1$)
into two copies of spanning trees of `Combinatorics.Grid.rectGridGraph` $2$ $m$ and one copy of
`Combinatorics.Grid.TwoColumnSplitForest` $m$. -/
noncomputable def twoColumnSplitForestSuccEquiv (m : ℕ) (hm : 1 ≤ m) :
    TwoColumnSplitForest (m + 1) ≃
      Fin 2 × (rectGridGraph 2 m).SpanningTree ⊕ TwoColumnSplitForest m where
  toFun H := by
    classical
    let F := H.1.comap (rectGridPrefixEmb m)
    have hFle : F ≤ rectGridGraph 2 m := fun u v huv ↦
      (rectGridPrefixEmb m).map_rel_iff.mp (H.le huv)
    let p₀ := rectGridPrefixEmb m (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    let p₁ := rectGridPrefixEmb m (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    let u₀ : Fin 2 × Fin (m + 1) := (0, Fin.last m)
    let u₁ : Fin 2 × Fin (m + 1) := (1, Fin.last m)
    have hsp₀ : IsSplitEnds H.1 :=
      ⟨H.isAcyclic, by simpa [Fin.last] using H.not_reachable (Nat.le_add_left 1 m),
        by simpa [Fin.last] using fun w ↦ H.reachable_or w (Nat.le_add_left 1 m)⟩
    let hEq (t b r : Bool) (ht' : H.1.Adj p₀ u₀ ↔ t = true)
        (hb' : H.1.Adj p₁ u₁ ↔ b = true) (hr' : H.1.Adj u₀ u₁ ↔ r = true) :=
      eq_extendLadder_of_le_iff hm H.le ht' hb' hr'
    let tT {P : Prop} (h : P) : P ↔ true = true := ⟨fun _ ↦ rfl, fun _ ↦ h⟩
    let tF {P : Prop} (h : ¬ P) : P ↔ false = true := ⟨(absurd · h), Bool.noConfusion⟩
    by_cases hr : H.1.Adj u₀ u₁
    · have hHeq := eq_extendLadder_of_le hm H.le
      rw [decide_eq_true hr] at hHeq
      exact False.elim (not_isSplitEnds_rung_true hm F _ _ (hHeq ▸ hsp₀))
    · by_cases ht : H.1.Adj p₀ u₀
      · by_cases hb : H.1.Adj p₁ u₁
        · have hFsp := (isSplitEnds_extendLadder_true_true_false hm F).mp
            (hEq true true false (tT ht) (tT hb) (tF hr) ▸ hsp₀)
          exact Sum.inr (TwoColumnSplitForest.mkOfPos hm F hFle hFsp.1 hFsp.2.1 hFsp.2.2)
        · exact Sum.inl (0, ⟨F, hFle, (isSplitEnds_extendLadder_true_false_false hm F).mp
            (hEq true false false (tT ht) (tF hb) (tF hr) ▸ hsp₀)⟩)
      · by_cases hb : H.1.Adj p₁ u₁
        · exact Sum.inl (1, ⟨F, hFle, (isSplitEnds_extendLadder_false_true_false hm F).mp
            (hEq false true false (tF ht) (tT hb) (tF hr) ▸ hsp₀)⟩)
        · exact False.elim (not_isSplitEnds_false_false_false hm F
            (hEq false false false (tF ht) (tF hb) (tF hr) ▸ hsp₀))
  invFun x :=
    let mkS {G : SimpleGraph _} (hle : G ≤ rectGridGraph 2 (m + 1)) (hsp : IsSplitEnds G) :=
      TwoColumnSplitForest.mkOfPos (Nat.le_add_left 1 m) G hle hsp.1
        (by simpa [Fin.last] using hsp.2.1) (by simpa [Fin.last] using hsp.2.2)
    match x with
    | Sum.inl (0, T) => mkS ((extendLadder_le_iff hm T.toSimpleGraph true false false).mpr T.le)
        ((isSplitEnds_extendLadder_true_false_false hm _).mpr T.isTree)
    | Sum.inl (1, T) => mkS ((extendLadder_le_iff hm T.toSimpleGraph false true false).mpr T.le)
        ((isSplitEnds_extendLadder_false_true_false hm _).mpr T.isTree)
    | Sum.inr F => mkS ((extendLadder_le_iff hm F.1 true true false).mpr F.le)
        ((isSplitEnds_extendLadder_true_true_false hm _).mpr
          ⟨F.isAcyclic, F.not_reachable hm, fun v ↦ F.reachable_or v hm⟩)
  left_inv H := by
    classical
    apply TwoColumnSplitForest.ext; dsimp only
    let p₀ := rectGridPrefixEmb m (0, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    let p₁ := rectGridPrefixEmb m (1, ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    let u₀ : Fin 2 × Fin (m + 1) := (0, Fin.last m)
    let u₁ : Fin 2 × Fin (m + 1) := (1, Fin.last m)
    have hsp₀ : IsSplitEnds H.1 :=
      ⟨H.isAcyclic, by simpa [Fin.last] using H.not_reachable (Nat.le_add_left 1 m),
        by simpa [Fin.last] using fun w ↦ H.reachable_or w (Nat.le_add_left 1 m)⟩
    let hEq (t b r : Bool) (ht' : H.1.Adj p₀ u₀ ↔ t = true)
        (hb' : H.1.Adj p₁ u₁ ↔ b = true) (hr' : H.1.Adj u₀ u₁ ↔ r = true) :=
      eq_extendLadder_of_le_iff hm H.le ht' hb' hr'
    let tT {P : Prop} (h : P) : P ↔ true = true := ⟨fun _ ↦ rfl, fun _ ↦ h⟩
    let tF {P : Prop} (h : ¬ P) : P ↔ false = true := ⟨(absurd · h), Bool.noConfusion⟩
    by_cases hr : H.1.Adj u₀ u₁
    · have hHeq := eq_extendLadder_of_le hm H.le
      rw [decide_eq_true hr] at hHeq
      exact False.elim (not_isSplitEnds_rung_true hm _ _ _ (hHeq ▸ hsp₀))
    · by_cases ht : H.1.Adj p₀ u₀ <;> by_cases hb : H.1.Adj p₁ u₁ <;>
        (have h1 := ht; have h2 := hb; have h3 := hr; dsimp only [p₀, p₁, u₀, u₁] at h1 h2 h3;
         simp only [h1, h2, h3, ↓reduceDIte])
      · exact (hEq true true false (tT ht) (tT hb) (tF hr)).symm
      · exact (hEq true false false (tT ht) (tF hb) (tF hr)).symm
      · exact (hEq false true false (tF ht) (tT hb) (tF hr)).symm
      · exact False.elim (not_isSplitEnds_false_false_false hm _
          (hEq false false false (tF ht) (tF hb) (tF hr) ▸ hsp₀))
  right_inv x := by
    classical
    rcases x with ⟨i, T⟩ | F
    · fin_cases i <;> simp only [TwoColumnSplitForest.mkOfPos_val, extendLadder_adj_top,
        extendLadder_adj_bot, extendLadder_adj_rung, Bool.false_eq_true, ↓reduceDIte,
        comap_extendLadder] <;> rfl
    · simp only [TwoColumnSplitForest.mkOfPos_val, extendLadder_adj_top, extendLadder_adj_bot,
        extendLadder_adj_rung, Bool.false_eq_true, ↓reduceDIte, comap_extendLadder]; rfl

/-- The $2 \times 1$ rectangular grid graph `Combinatorics.Grid.rectGridGraph` $2$ $1$ has a
unique spanning tree. -/
theorem card_spanningTree_rectGridGraph_two_one :
    Fintype.card (rectGridGraph 2 1).SpanningTree = 1 := by
  have he : rectGridGraph 2 1 ≃g SimpleGraph.pathGraph 2 :=
    { toFun := fun u ↦ u.1, invFun := fun i ↦ (i, 0)
      left_inv := fun ⟨_, j⟩ ↦ by rw [Subsingleton.elim j 0]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨ui, uj⟩; rcases v with ⟨vi, vj⟩
        rw [Subsingleton.elim uj 0, Subsingleton.elim vj 0]
        fin_cases ui <;> fin_cases vi <;>
          simp [rectGridGraph_adj, rectGridDist_def, SimpleGraph.pathGraph_adj] }
  let T₀ : (rectGridGraph 2 1).SpanningTree :=
    ⟨rectGridGraph 2 1, le_rfl, he.isTree_iff.mpr (SimpleGraph.isTree_pathGraph_add_one 1)⟩
  refine Fintype.card_eq_one_iff.mpr ⟨T₀, fun T ↦ SimpleGraph.SpanningTree.ext (by
    ext ⟨ui, uj⟩ ⟨vi, vj⟩; refine ⟨fun h ↦ T.le h, fun h ↦ ?_⟩
    obtain ⟨w⟩ := T.isTree.connected (ui, uj) (vi, vj)
    cases w with
    | nil => exact absurd rfl h.ne
    | @cons _ y _ hadj _ =>
      rcases y with ⟨yi, yj⟩
      have huj : uj = 0 := Subsingleton.elim _ _; have hvj : vj = 0 := Subsingleton.elim _ _
      have hyj : yj = 0 := Subsingleton.elim _ _; subst huj hvj hyj
      fin_cases ui <;> fin_cases vi <;> fin_cases yi <;> simp_all [SimpleGraph.irrefl])⟩

/-- There is a unique `Combinatorics.Grid.TwoColumnSplitForest` on the $2 \times 1$ grid (namely
the edgeless graph `⊥`). -/
theorem card_twoColumnSplitForest_one :
    Fintype.card (TwoColumnSplitForest 1) = 1 := by
  let F₀ : TwoColumnSplitForest 1 :=
    TwoColumnSplitForest.mkOfPos (by omega) ⊥ bot_le SimpleGraph.isAcyclic_bot
      (by rw [SimpleGraph.reachable_bot]; decide) (fun ⟨i, j⟩ ↦ by
        have hj : j = 0 := Subsingleton.elim _ _; subst hj
        fin_cases i <;> [exact Or.inl .rfl; exact Or.inr .rfl])
  refine Fintype.card_eq_one_iff.mpr ⟨F₀, fun F ↦ TwoColumnSplitForest.ext (by
    ext ⟨ui, uj⟩ ⟨vi, vj⟩
    simp only [F₀, TwoColumnSplitForest.mkOfPos_val, SimpleGraph.bot_adj, iff_false]
    intro hadj; have huj : uj = 0 := Subsingleton.elim _ _
    have hvj : vj = 0 := Subsingleton.elim _ _; subst huj hvj
    fin_cases ui <;> fin_cases vi <;>
      first | exact hadj.ne rfl | exact F.not_reachable (by omega) hadj.reachable |
        exact F.not_reachable (by omega) hadj.symm.reachable)⟩

/-- Coupled spanning-tree recurrence $a_{m+1} = 3 a_m + b_m$ for $1 \le m$. -/
theorem card_spanningTree_rectGridGraph_two_succ {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (rectGridGraph 2 (m + 1)).SpanningTree =
      3 * Fintype.card (rectGridGraph 2 m).SpanningTree +
        Fintype.card (TwoColumnSplitForest m) := by
  rw [Fintype.card_congr (spanningTreeRectGridTwoSuccEquiv m hm),
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- Coupled split-forest recurrence $b_{m+1} = 2 a_m + b_m$ for $1 \le m$. -/
theorem card_twoColumnSplitForest_succ {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (TwoColumnSplitForest (m + 1)) =
      2 * Fintype.card (rectGridGraph 2 m).SpanningTree +
        Fintype.card (TwoColumnSplitForest m) := by
  rw [Fintype.card_congr (twoColumnSplitForestSuccEquiv m hm),
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- Second-order linear recurrence $a_{m+2} = 4 a_{m+1} - a_m$ for spanning trees of
`Combinatorics.Grid.rectGridGraph` $2$ $m$ ($1 \le m$). -/
theorem card_spanningTree_rectGridGraph_two_add_two {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (rectGridGraph 2 (m + 2)).SpanningTree =
      4 * Fintype.card (rectGridGraph 2 (m + 1)).SpanningTree -
        Fintype.card (rectGridGraph 2 m).SpanningTree := by
  have h1 := card_spanningTree_rectGridGraph_two_succ hm
  have h2 := card_twoColumnSplitForest_succ hm
  have h3 := card_spanningTree_rectGridGraph_two_succ (m := m + 1) (by omega)
  rw [show m + 2 = m + 1 + 1 from rfl]; omega

/-- Concrete count $a_2 = 4$ for spanning trees of the $2 \times 2$ grid. -/
theorem card_spanningTree_rectGridGraph_two_two :
    Fintype.card (rectGridGraph 2 2).SpanningTree = 4 := by
  rw [card_spanningTree_rectGridGraph_two_succ (m := 1) (by omega),
    card_spanningTree_rectGridGraph_two_one, card_twoColumnSplitForest_one]

/-- Concrete count $a_3 = 15$ for spanning trees of the $2 \times 3$ grid. -/
theorem card_spanningTree_rectGridGraph_two_three :
    Fintype.card (rectGridGraph 2 3).SpanningTree = 15 := by
  rw [card_spanningTree_rectGridGraph_two_add_two (m := 1) (by omega),
    card_spanningTree_rectGridGraph_two_two, card_spanningTree_rectGridGraph_two_one]

/-- Concrete count $a_4 = 56$ for spanning trees of the $2 \times 4$ grid. -/
theorem card_spanningTree_rectGridGraph_two_four :
    Fintype.card (rectGridGraph 2 4).SpanningTree = 56 := by
  rw [card_spanningTree_rectGridGraph_two_add_two (m := 2) (by omega),
    card_spanningTree_rectGridGraph_two_three, card_spanningTree_rectGridGraph_two_two]

private lemma card_twoColumnSplitForest_le_card_spanningTree {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (TwoColumnSplitForest m) ≤ Fintype.card (rectGridGraph 2 m).SpanningTree := by
  induction m, hm using Nat.le_induction with
  | base => rw [card_twoColumnSplitForest_one, card_spanningTree_rectGridGraph_two_one]
  | succ k hk _ =>
    rw [card_twoColumnSplitForest_succ hk, card_spanningTree_rectGridGraph_two_succ hk]; omega

/-- Exponential lower bound $3^{m - 1} \le |\mathrm{SpanningTree}(\Gamma_{2, m})|$ for all
$1 \le m$. -/
theorem three_pow_le_card_spanningTree_rectGridGraph_two {m : ℕ} (hm : 1 ≤ m) :
    3 ^ (m - 1) ≤ Fintype.card (rectGridGraph 2 m).SpanningTree := by
  induction m, hm using Nat.le_induction with
  | base => rw [Nat.sub_self, pow_zero, card_spanningTree_rectGridGraph_two_one]
  | succ k hk _ =>
    rw [card_spanningTree_rectGridGraph_two_succ hk,
      show 3 ^ (k + 1 - 1) = 3 * 3 ^ (k - 1) by
        rw [show k + 1 - 1 = k - 1 + 1 by omega, pow_succ']]
    omega

/-- Exponential lower bound $2^m \le |\mathrm{SpanningTree}(\Gamma_{2, m})|$ for all
$2 \le m$. -/
theorem two_pow_le_card_spanningTree_rectGridGraph_two {m : ℕ} (hm : 2 ≤ m) :
    2 ^ m ≤ Fintype.card (rectGridGraph 2 m).SpanningTree := by
  induction m, hm using Nat.le_induction with
  | base => rw [card_spanningTree_rectGridGraph_two_two]; norm_num
  | succ k hk _ => rw [card_spanningTree_rectGridGraph_two_succ (by omega), pow_succ']; omega

/-- Exponential upper bound $|\mathrm{SpanningTree}(\Gamma_{2, m})| < 4^m$ for all $1 \le m$. -/
theorem card_spanningTree_rectGridGraph_two_lt_four_pow {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (rectGridGraph 2 m).SpanningTree < 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => rw [pow_one, card_spanningTree_rectGridGraph_two_one]; omega
  | succ k hk _ =>
    rw [card_spanningTree_rectGridGraph_two_succ hk, pow_succ']
    have hb := card_twoColumnSplitForest_le_card_spanningTree hk; omega

end Enumeration

end Combinatorics.Grid
