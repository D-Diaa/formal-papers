/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree

/-!
# Generalized Zagreb Index and Bridge-Join Splitting

Theory under standard Lean axioms of the generalized Zagreb index (degree-power moment)
$Z_G^{(k)} = \sum_{v \in V} d_G(v)^k$ on finite simple graphs `G : SimpleGraph V`, together with
the single-bridge join construction `SimpleGraph.joinRootEdge` and degree-split identities:

1. **Generalized Zagreb index**: `SimpleGraph.generalizedZagrebIndex` with complete API covering
   order `0` (`Fintype.card V`), edgeless (`⊥`), empty/subsingleton, small orders `1` (`2 * |E|`),
   `2` (`firstZagrebIndex`), and `3` (`forgottenIndex`), the successor and `1 ≤ k`-guarded
   edge-degree-sum formulas (`generalizedZagrebIndex_succ_eq_edgeDegreeSum`,
   `generalizedZagrebIndex_eq_edgeDegreeSum`), nonnegativity, spanning-subgraph monotonicity,
   graph-isomorphism invariance, regular and complete-graph evaluations, `[δ, Δ]` bounds, and
   global upper bounds (`≤ |V| * (|V| - 1)^k ≤ |V|^(k + 1)`).
2. **Single-bridge join**: `SimpleGraph.joinRootEdge` on `V₁ ⊕ V₂` joining roots `r₁ : V₁` and
   `r₂ : V₂` by a single bridge edge, with `DecidableRel` instance, `@[simp]` adjacency
   characterizations, symmetry and functorial isomorphisms, root-edge bridge certificate,
   `IsTree.joinRootEdge`, exact vertex degrees (`degree_joinRootEdge_inl`,
   `degree_joinRootEdge_inr`), and edge count.
3. **Degree-split and bridge-join identities**:
   `SimpleGraph.generalizedZagrebIndex_eq_of_degree_split` and
   `SimpleGraph.generalizedZagrebIndex_eq_add_sum_choose_of_degree_split` for arbitrary
   degree-split equivalences `e : V ≃ V₁ ⊕ V₂`, their specializations to `joinRootEdge`, and
   exact lower-bound inequalities (`+ 2 ≤` for `1 ≤ k`).
4. **Concrete `[Nontrivial]` witnesses on `Fin 3`**: complete graph `K_3`
   (`⊤ : SimpleGraph (Fin 3)`), tree/bridge-join evaluation on `pathGraph 3`, and a `k = 0`
   separation witness showing the `1 ≤ k` guard in `generalizedZagrebIndex_eq_edgeDegreeSum`
   cannot be dropped on `⊥ : SimpleGraph (Fin 3)`.

## Main declarations

- `SimpleGraph.generalizedZagrebIndex`, `SimpleGraph.generalizedZagrebIndex_def`,
  `SimpleGraph.generalizedZagrebIndex_zero`, `SimpleGraph.generalizedZagrebIndex_bot`,
  `SimpleGraph.generalizedZagrebIndex_bot_succ`, `SimpleGraph.generalizedZagrebIndex_one`,
  `SimpleGraph.generalizedZagrebIndex_two_eq_firstZagrebIndex`,
  `SimpleGraph.generalizedZagrebIndex_three_eq_forgottenIndex`,
  `SimpleGraph.generalizedZagrebIndex_succ_eq_edgeDegreeSum`,
  `SimpleGraph.generalizedZagrebIndex_eq_edgeDegreeSum`,
  `SimpleGraph.generalizedZagrebIndex_nonneg`, `SimpleGraph.generalizedZagrebIndex_mono`,
  `SimpleGraph.Iso.generalizedZagrebIndex_eq`,
  `SimpleGraph.IsRegularOfDegree.generalizedZagrebIndex_eq`,
  `SimpleGraph.generalizedZagrebIndex_top`,
  `SimpleGraph.generalizedZagrebIndex_le_card_pow_succ`.
- `SimpleGraph.joinRootEdge`, `SimpleGraph.joinRootEdge_def`,
  `SimpleGraph.instDecidableRelJoinRootEdgeAdj`, `SimpleGraph.joinRootEdge_adj_inl_inl`,
  `SimpleGraph.joinRootEdge_adj_inr_inr`, `SimpleGraph.joinRootEdge_adj_inl_inr`,
  `SimpleGraph.joinRootEdge_adj_inr_inl`, `SimpleGraph.joinRootEdgeSymmIso`,
  `SimpleGraph.Iso.joinRootEdge`, `SimpleGraph.isBridge_joinRootEdge_root`,
  `SimpleGraph.IsTree.joinRootEdge`, `SimpleGraph.degree_joinRootEdge_inl`,
  `SimpleGraph.degree_joinRootEdge_inr`, `SimpleGraph.card_edgeFinset_joinRootEdge`.
- `SimpleGraph.generalizedZagrebIndex_eq_of_degree_split`,
  `SimpleGraph.generalizedZagrebIndex_eq_add_sum_choose_of_degree_split`,
  `SimpleGraph.generalizedZagrebIndex_joinRootEdge`,
  `SimpleGraph.generalizedZagrebIndex_joinRootEdge_eq_add_sum_choose`,
  `SimpleGraph.generalizedZagrebIndex_add_le_of_degree_split`,
  `SimpleGraph.generalizedZagrebIndex_add_two_le_of_degree_split`,
  `SimpleGraph.generalizedZagrebIndex_add_le_joinRootEdge`,
  `SimpleGraph.generalizedZagrebIndex_add_two_le_joinRootEdge`.
- `SimpleGraph.generalizedZagrebIndex_top_fin_three`,
  `SimpleGraph.generalizedZagrebIndex_pathGraph_three`,
  `SimpleGraph.joinRootEdgePathGraphTwoBotUnitIso`,
  `SimpleGraph.isTree_joinRootEdge_pathGraph_two_bot_unit`,
  `SimpleGraph.generalizedZagrebIndex_joinRootEdge_pathGraph_two_bot_unit`,
  `SimpleGraph.generalizedZagrebIndex_zero_ne_edgeDegreeSum_bot_fin_three`.

## Formalization notes

None.
-/

@[expose] public section

namespace SimpleGraph

open scoped Finset

/-! ### 1. The Generalized Zagreb Index -/

section GeneralizedZagrebDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **generalized Zagreb index** $Z_G^{(k)} = \sum_{v \in V} d_G(v)^k$ of order `k : ℕ`
for a finite simple graph `G` (with $0^0 = 1$). -/
def generalizedZagrebIndex (k : ℕ) : ℝ :=
  ∑ v : V, (G.degree v : ℝ) ^ k

/-- Definitional expansion of `SimpleGraph.generalizedZagrebIndex`. -/
theorem generalizedZagrebIndex_def (k : ℕ) :
    G.generalizedZagrebIndex k = ∑ v : V, (G.degree v : ℝ) ^ k := rfl

/-- Zero-order evaluation: $Z_G^{(0)} = |V|$ unconditionally (including isolated vertices). -/
@[simp, grind =]
theorem generalizedZagrebIndex_zero :
    G.generalizedZagrebIndex 0 = (Fintype.card V : ℝ) := by
  simp [generalizedZagrebIndex_def]

/-- Empty-vertex-set evaluation: $Z_G^{(k)} = 0$ whenever `V` is empty. -/
theorem generalizedZagrebIndex_eq_zero_of_isEmpty [IsEmpty V] (k : ℕ) :
    G.generalizedZagrebIndex k = 0 := by
  simp [generalizedZagrebIndex_def]

/-- Subsingleton evaluation: $Z_G^{(k)} = |V|$ at `k = 0` and `0` otherwise when
`Subsingleton V`. -/
theorem generalizedZagrebIndex_eq_of_subsingleton [Subsingleton V] (k : ℕ) :
    G.generalizedZagrebIndex k = if k = 0 then (Fintype.card V : ℝ) else 0 := by
  cases k with
  | zero => simp
  | succ k => simp [generalizedZagrebIndex_def]

/-- Exact handshaking identity for order `1`: $Z_G^{(1)} = 2 |E(G)|$. -/
theorem generalizedZagrebIndex_one :
    G.generalizedZagrebIndex 1 = 2 * (#G.edgeFinset : ℝ) := by
  rw [generalizedZagrebIndex_def]
  simp only [pow_one]
  norm_cast
  exact G.sum_degrees_eq_twice_card_edges

/-- Coincidence at order `2`: $Z_G^{(2)} = M_1(G)$ (`SimpleGraph.firstZagrebIndex`). -/
theorem generalizedZagrebIndex_two_eq_firstZagrebIndex :
    G.generalizedZagrebIndex 2 = G.firstZagrebIndex := by
  rw [generalizedZagrebIndex_def, G.firstZagrebIndex_eq_sum_degree_sq]

/-- Coincidence at order `3`: $Z_G^{(3)} = F(G)$ (`SimpleGraph.forgottenIndex`). -/
theorem generalizedZagrebIndex_three_eq_forgottenIndex :
    G.generalizedZagrebIndex 3 = G.forgottenIndex := by
  rw [generalizedZagrebIndex_def, G.forgottenIndex_eq_sum_degree_cube]

/-- Unconditional edge-degree-sum formula for successor order `k + 1`:
$Z_G^{(k + 1)} = \sum_{uv \in E(G)} (d_u^k + d_v^k)$. -/
theorem generalizedZagrebIndex_succ_eq_edgeDegreeSum (k : ℕ) :
    G.generalizedZagrebIndex (k + 1) =
      G.edgeDegreeSum (fun x y ↦ (x : ℝ) ^ k + (y : ℝ) ^ k) (fun _ _ ↦ add_comm _ _) := by
  rw [generalizedZagrebIndex_def,
    G.edgeDegreeSum_add_eq_sum_degree_mul (fun d ↦ (d : ℝ) ^ k)]
  exact Finset.sum_congr rfl fun v _ ↦ pow_succ' (G.degree v : ℝ) k

/-- Guarded edge-degree-sum formula for `1 ≤ k`:
$Z_G^{(k)} = \sum_{uv \in E(G)} (d_u^{k - 1} + d_v^{k - 1})$. -/
theorem generalizedZagrebIndex_eq_edgeDegreeSum {k : ℕ} (hk : 1 ≤ k) :
    G.generalizedZagrebIndex k =
      G.edgeDegreeSum (fun x y ↦ (x : ℝ) ^ (k - 1) + (y : ℝ) ^ (k - 1))
        (fun _ _ ↦ add_comm _ _) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using G.generalizedZagrebIndex_succ_eq_edgeDegreeSum m

/-- Unconditional nonnegativity: $0 \le Z_G^{(k)}$. -/
theorem generalizedZagrebIndex_nonneg (k : ℕ) : 0 ≤ G.generalizedZagrebIndex k :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Lower `[δ, Δ]` bound: $|V|\,\delta(G)^k \le Z_G^{(k)}$. -/
theorem card_mul_minDegree_pow_le_generalizedZagrebIndex (k : ℕ) :
    (Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ k ≤ G.generalizedZagrebIndex k := by
  rw [generalizedZagrebIndex_def]
  calc
    (Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ k
      = ∑ _v : V, (G.minDegree : ℝ) ^ k := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ v : V, (G.degree v : ℝ) ^ k :=
        Finset.sum_le_sum fun v _ ↦
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (G.minDegree_le_degree v)) k

/-- Upper `[δ, Δ]` bound: $Z_G^{(k)} \le |V|\,\Delta(G)^k$. -/
theorem generalizedZagrebIndex_le_card_mul_maxDegree_pow (k : ℕ) :
    G.generalizedZagrebIndex k ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) ^ k := by
  rw [generalizedZagrebIndex_def]
  calc
    ∑ v : V, (G.degree v : ℝ) ^ k
      ≤ ∑ _v : V, (G.maxDegree : ℝ) ^ k :=
        Finset.sum_le_sum fun v _ ↦
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (G.degree_le_maxDegree v)) k
    _ = (Fintype.card V : ℝ) * (G.maxDegree : ℝ) ^ k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Global polynomial upper bound: $Z_G^{(k)} \le |V|^{k + 1}$. -/
theorem generalizedZagrebIndex_le_card_pow_succ (k : ℕ) :
    G.generalizedZagrebIndex k ≤ (Fintype.card V : ℝ) ^ (k + 1) := by
  rw [generalizedZagrebIndex_def]
  calc
    ∑ v : V, (G.degree v : ℝ) ^ k
      ≤ ∑ _v : V, (Fintype.card V : ℝ) ^ k :=
        Finset.sum_le_sum fun v _ ↦
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (G.degree_lt_card_verts v).le) k
    _ = (Fintype.card V : ℝ) ^ (k + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ']

end GeneralizedZagrebDefs

section GeneralizedZagrebProps

variable {V W : Type*} [Fintype V]

/-- Edgeless graph evaluation: `|V|` at `k = 0` and `0` otherwise. -/
@[simp, grind =]
theorem generalizedZagrebIndex_bot (k : ℕ) :
    (⊥ : SimpleGraph V).generalizedZagrebIndex k =
      if k = 0 then (Fintype.card V : ℝ) else 0 := by
  cases k with
  | zero => simp
  | succ k => simp [generalizedZagrebIndex_def]

/-- Positive-order edgeless graph evaluation: $Z_{\overline{K}_V}^{(k + 1)} = 0$. -/
theorem generalizedZagrebIndex_bot_succ (k : ℕ) :
    (⊥ : SimpleGraph V).generalizedZagrebIndex (k + 1) = 0 := by
  simp

/-- Spanning-subgraph monotonicity of `SimpleGraph.generalizedZagrebIndex`. -/
theorem generalizedZagrebIndex_mono {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hHG : H ≤ G) (k : ℕ) :
    H.generalizedZagrebIndex k ≤ G.generalizedZagrebIndex k := by
  rw [generalizedZagrebIndex_def, generalizedZagrebIndex_def]
  exact Finset.sum_le_sum fun v _ ↦
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (H.degree_le_of_le hHG)) k

/-- Graph isomorphisms preserve `SimpleGraph.generalizedZagrebIndex`. -/
theorem Iso.generalizedZagrebIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) :
    G.generalizedZagrebIndex k = H.generalizedZagrebIndex k := by
  rw [generalizedZagrebIndex_def, generalizedZagrebIndex_def]
  exact Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by simp [e.degree_eq]

/-- Exact evaluation on a `d`-regular finite simple graph: $Z_G^{(k)} = |V| d^k$. -/
theorem IsRegularOfDegree.generalizedZagrebIndex_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (h : G.IsRegularOfDegree d) (k : ℕ) :
    G.generalizedZagrebIndex k = (Fintype.card V : ℝ) * (d : ℝ) ^ k := by
  rw [generalizedZagrebIndex_def]
  simp only [h _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact evaluation on any regular finite simple graph in terms of `G.minDegree`. -/
theorem IsRegular.generalizedZagrebIndex_eq_minDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) (k : ℕ) :
    G.generalizedZagrebIndex k = (Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ k :=
  h.isRegularOfDegree_minDegree.generalizedZagrebIndex_eq k

/-- Exact evaluation on the complete graph:
$Z_{K_V}^{(k)} = |V| (|V| - 1)^k$ (with $0 - 1 = 0$ in `ℕ` when `V` is empty). -/
theorem generalizedZagrebIndex_top [DecidableEq V] (k : ℕ) :
    (⊤ : SimpleGraph V).generalizedZagrebIndex k =
      (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) ^ k :=
  IsRegularOfDegree.top.generalizedZagrebIndex_eq k

/-- Sharp global upper bound via the complete graph:
$Z_G^{(k)} \le |V| (|V| - 1)^k$. -/
theorem generalizedZagrebIndex_le_card_mul_card_sub_one_pow (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    G.generalizedZagrebIndex k ≤
      (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) ^ k := by
  classical
  exact (generalizedZagrebIndex_mono le_top k).trans_eq (generalizedZagrebIndex_top k)

end GeneralizedZagrebProps

/-! ### 2. Single-Bridge Join Construction and Tree Preservation -/

section JoinRootEdgeDefs

variable {V₁ V₂ : Type*}

/-- The **single-bridge join** of `G₁ : SimpleGraph V₁` and `G₂ : SimpleGraph V₂` at roots
`r₁ : V₁` and `r₂ : V₂`, defined on `V₁ ⊕ V₂` by retaining all internal edges of `G₁` and `G₂`
together with the unique cross-edge joining `.inl r₁` and `.inr r₂`. -/
def joinRootEdge (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | .inl u, .inl v => G₁.Adj u v
    | .inr u, .inr v => G₂.Adj u v
    | .inl u, .inr v => u = r₁ ∧ v = r₂
    | .inr u, .inl v => u = r₂ ∧ v = r₁
  symm := ⟨fun x y h ↦ by rcases x with u | u <;> rcases y with v | v <;> exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | u
    · exact G₁.loopless.irrefl u h
    · exact G₂.loopless.irrefl u h⟩

/-- Definitional expansion of `SimpleGraph.joinRootEdge`. -/
theorem joinRootEdge_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂)
    (x y : V₁ ⊕ V₂) :
    (joinRootEdge G₁ G₂ r₁ r₂).Adj x y ↔ match x, y with
      | .inl u, .inl v => G₁.Adj u v
      | .inr u, .inr v => G₂.Adj u v
      | .inl u, .inr v => u = r₁ ∧ v = r₂
      | .inr u, .inl v => u = r₂ ∧ v = r₁ := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.joinRootEdge`. -/
instance instDecidableRelJoinRootEdgeAdj [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (r₁ : V₁) (r₂ : V₂) : DecidableRel (joinRootEdge G₁ G₂ r₁ r₂).Adj
  | .inl u, .inl v => ‹DecidableRel G₁.Adj› u v
  | .inr u, .inr v => ‹DecidableRel G₂.Adj› u v
  | .inl u, .inr v => inferInstanceAs (Decidable (u = r₁ ∧ v = r₂))
  | .inr u, .inl v => inferInstanceAs (Decidable (u = r₂ ∧ v = r₁))

@[simp, grind =]
theorem joinRootEdge_adj_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂)
    (u v : V₁) : (joinRootEdge G₁ G₂ r₁ r₂).Adj (.inl u) (.inl v) ↔ G₁.Adj u v := Iff.rfl

@[simp, grind =]
theorem joinRootEdge_adj_inr_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂)
    (u v : V₂) : (joinRootEdge G₁ G₂ r₁ r₂).Adj (.inr u) (.inr v) ↔ G₂.Adj u v := Iff.rfl

@[simp, grind =]
theorem joinRootEdge_adj_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂)
    (u : V₁) (v : V₂) :
    (joinRootEdge G₁ G₂ r₁ r₂).Adj (.inl u) (.inr v) ↔ u = r₁ ∧ v = r₂ := Iff.rfl

@[simp, grind =]
theorem joinRootEdge_adj_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂)
    (u : V₂) (v : V₁) :
    (joinRootEdge G₁ G₂ r₁ r₂).Adj (.inr u) (.inl v) ↔ u = r₂ ∧ v = r₁ := Iff.rfl

/-- Symmetry isomorphism swapping the two sides of `SimpleGraph.joinRootEdge`. -/
def joinRootEdgeSymmIso (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂) :
    joinRootEdge G₁ G₂ r₁ r₂ ≃g joinRootEdge G₂ G₁ r₂ r₁ where
  toEquiv := Equiv.sumComm V₁ V₂
  map_rel_iff' {x y} := by rcases x with u | u <;> rcases y with v | v <;> simp [and_comm]

@[simp, grind =]
theorem joinRootEdgeSymmIso_apply_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁)
    (r₂ : V₂) (u : V₁) : joinRootEdgeSymmIso G₁ G₂ r₁ r₂ (.inl u) = .inr u := rfl

@[simp, grind =]
theorem joinRootEdgeSymmIso_apply_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁)
    (r₂ : V₂) (v : V₂) : joinRootEdgeSymmIso G₁ G₂ r₁ r₂ (.inr v) = .inl v := rfl

@[simp, grind =]
theorem joinRootEdgeSymmIso_symm_apply_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁)
    (r₂ : V₂) (v : V₂) : (joinRootEdgeSymmIso G₁ G₂ r₁ r₂).symm (.inl v) = .inr v := rfl

@[simp, grind =]
theorem joinRootEdgeSymmIso_symm_apply_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁)
    (r₂ : V₂) (u : V₁) : (joinRootEdgeSymmIso G₁ G₂ r₁ r₂).symm (.inr u) = .inl u := rfl

end JoinRootEdgeDefs

section JoinRootEdgeIso

variable {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}

/-- Functorial graph isomorphism on `SimpleGraph.joinRootEdge` induced by factor isomorphisms. -/
def Iso.joinRootEdge (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (r₁ : V₁) (r₂ : V₂) :
    SimpleGraph.joinRootEdge G₁ G₂ r₁ r₂ ≃g SimpleGraph.joinRootEdge H₁ H₂ (e₁ r₁) (e₂ r₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {x y} := by
    rcases x with u | u <;> rcases y with v | v <;> simp [e₁.map_rel_iff, e₂.map_rel_iff]

@[simp, grind =]
theorem Iso.joinRootEdge_apply_inl (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (r₁ : V₁) (r₂ : V₂)
    (u : V₁) : e₁.joinRootEdge e₂ r₁ r₂ (.inl u) = .inl (e₁ u) := rfl

@[simp, grind =]
theorem Iso.joinRootEdge_apply_inr (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (r₁ : V₁) (r₂ : V₂)
    (v : V₂) : e₁.joinRootEdge e₂ r₁ r₂ (.inr v) = .inr (e₂ v) := rfl

@[simp, grind =]
theorem Iso.joinRootEdge_symm_apply_inl (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (r₁ : V₁) (r₂ : V₂)
    (u : W₁) : (e₁.joinRootEdge e₂ r₁ r₂).symm (.inl u) = .inl (e₁.symm u) := rfl

@[simp, grind =]
theorem Iso.joinRootEdge_symm_apply_inr (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (r₁ : V₁) (r₂ : V₂)
    (v : W₂) : (e₁.joinRootEdge e₂ r₁ r₂).symm (.inr v) = .inr (e₂.symm v) := rfl

end JoinRootEdgeIso

section JoinRootEdgeTreeAndDegrees

variable {V₁ V₂ : Type*}

/-- The distinguished cross-edge `s(.inl r₁, .inr r₂)` is always a bridge in
`SimpleGraph.joinRootEdge G₁ G₂ r₁ r₂`. -/
theorem isBridge_joinRootEdge_root (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁)
    (r₂ : V₂) : (joinRootEdge G₁ G₂ r₁ r₂).IsBridge s(.inl r₁, .inr r₂) := by
  rw [isBridge_iff]
  rintro ⟨p⟩
  have hpres : ∀ {a b : V₁ ⊕ V₂},
      ((joinRootEdge G₁ G₂ r₁ r₂).deleteEdges {s(.inl r₁, .inr r₂)}).Walk a b →
      a.isLeft = b.isLeft := by
    intro a b q
    induction q with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      rw [deleteEdges_adj] at hab
      rcases a with u | u <;> rcases b with v | v
      · exact ih
      · obtain ⟨rfl, rfl⟩ := (joinRootEdge_adj_inl_inr G₁ G₂ r₁ r₂ u v).mp hab.1
        exact (hab.2 rfl).elim
      · obtain ⟨rfl, rfl⟩ := (joinRootEdge_adj_inr_inl G₁ G₂ r₁ r₂ u v).mp hab.1
        exact (hab.2 Sym2.eq_swap).elim
      · exact ih
  simpa using hpres p

private lemma isBridge_joinRootEdge_inl {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (r₁ : V₁)
    (r₂ : V₂) {u v : V₁} (hbr : G₁.IsBridge s(u, v)) :
    (joinRootEdge G₁ G₂ r₁ r₂).IsBridge s(.inl u, .inl v) := by
  rw [isBridge_iff]
  rintro ⟨p⟩
  let proj : V₁ ⊕ V₂ → V₁ := Sum.elim id (fun _ ↦ r₁)
  have hproj : ∀ {a b : V₁ ⊕ V₂},
      ((joinRootEdge G₁ G₂ r₁ r₂).deleteEdges {s(.inl u, .inl v)}).Walk a b →
      (G₁.deleteEdges {s(u, v)}).Reachable (proj a) (proj b) := by
    intro a b q
    induction q with
    | nil => exact Reachable.rfl
    | @cons a b _ hab _ ih =>
      refine Reachable.trans ?_ ih
      rw [deleteEdges_adj] at hab
      rcases a with x | x <;> rcases b with y | y
      · refine Adj.reachable (deleteEdges_adj.mpr ⟨hab.1, fun h ↦ hab.2 ?_⟩)
        simpa [proj, Sym2.eq_iff] using Set.mem_singleton_iff.mp h
      · obtain ⟨rfl, rfl⟩ := (joinRootEdge_adj_inl_inr G₁ G₂ r₁ r₂ x y).mp hab.1
        exact Reachable.rfl
      · obtain ⟨rfl, rfl⟩ := (joinRootEdge_adj_inr_inl G₁ G₂ r₁ r₂ x y).mp hab.1
        exact Reachable.rfl
      · exact Reachable.rfl
  exact isBridge_iff.mp hbr (hproj p)

/-- Joining two trees by a single root edge produces a tree. -/
theorem IsTree.joinRootEdge {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h₁ : G₁.IsTree)
    (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂) : (SimpleGraph.joinRootEdge G₁ G₂ r₁ r₂).IsTree := by
  have hconn : (SimpleGraph.joinRootEdge G₁ G₂ r₁ r₂).Connected := by
    refine (connected_iff _).mpr ⟨?_, ⟨Sum.inl r₁⟩⟩
    have hbr : (SimpleGraph.joinRootEdge G₁ G₂ r₁ r₂).Adj (.inl r₁) (.inr r₂) := ⟨rfl, rfl⟩
    have hreach : ∀ z : V₁ ⊕ V₂,
        (SimpleGraph.joinRootEdge G₁ G₂ r₁ r₂).Reachable (.inl r₁) z := fun
      | .inl u => (h₁.connected r₁ u).map ⟨Sum.inl, fun h ↦ h⟩
      | .inr v => hbr.reachable.trans ((h₂.connected r₂ v).map ⟨Sum.inr, fun h ↦ h⟩)
    exact fun x y ↦ (hreach x).symm.trans (hreach y)
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with u | u <;> rcases b with v | v
  · exact isBridge_joinRootEdge_inl G₂ r₁ r₂
      (isAcyclic_iff_forall_adj_isBridge.mp h₁.isAcyclic hab)
  · obtain ⟨rfl, rfl⟩ := (joinRootEdge_adj_inl_inr G₁ G₂ r₁ r₂ u v).mp hab
    exact isBridge_joinRootEdge_root G₁ G₂ u v
  · obtain ⟨rfl, rfl⟩ := (joinRootEdge_adj_inr_inl G₁ G₂ r₁ r₂ u v).mp hab
    rw [Sym2.eq_swap]
    exact isBridge_joinRootEdge_root G₁ G₂ v u
  · have hbr := isBridge_joinRootEdge_inl G₁ r₂ r₁
      (isAcyclic_iff_forall_adj_isBridge.mp h₂.isAcyclic hab)
    let hiso := joinRootEdgeSymmIso G₁ G₂ r₁ r₂
    rw [isBridge_iff]
    rintro ⟨p⟩
    refine isBridge_iff.mp hbr ⟨(p.map ⟨hiso, fun {c d} hcd ↦ ?_⟩).copy rfl rfl⟩
    rw [deleteEdges_adj] at hcd ⊢
    refine ⟨hiso.map_rel_iff.mpr hcd.1, fun h ↦ hcd.2 (Set.mem_singleton_iff.mpr ?_)⟩
    exact Sym2.map.injective hiso.injective
      (by simpa [hiso, joinRootEdgeSymmIso] using Set.mem_singleton_iff.mp h)

/-- Degree of a left vertex `.inl u` in `SimpleGraph.joinRootEdge`:
`G₁.degree u + 1` at `u = r₁` and `G₁.degree u` otherwise. -/
theorem degree_joinRootEdge_inl [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    (r₁ : V₁) (r₂ : V₂) [DecidableRel (joinRootEdge G₁ G₂ r₁ r₂).Adj] (u : V₁) :
    (joinRootEdge G₁ G₂ r₁ r₂).degree (.inl u) = G₁.degree u + if u = r₁ then 1 else 0 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  by_cases hur : u = r₁
  · subst hur
    simp only [↓reduceIte]
    let e : (joinRootEdge G₁ G₂ u r₂).neighborSet (.inl u) ≃ Option (G₁.neighborSet u) :=
      { toFun
          | ⟨.inl v, hv⟩ => some ⟨v, hv⟩
          | ⟨.inr _, _⟩ => none
        invFun
          | none => ⟨.inr r₂, ⟨rfl, rfl⟩⟩
          | some v => ⟨.inl v.1, v.2⟩
        left_inv
          | ⟨.inl _, _⟩ => rfl
          | ⟨.inr w, hw⟩ => by
            obtain ⟨_, rfl⟩ := (joinRootEdge_adj_inl_inr G₁ G₂ u r₂ u w).mp hw
            rfl
        right_inv
          | none => rfl
          | some _ => rfl }
    simpa [Fintype.card_option] using Fintype.card_congr e
  · simp only [hur, ↓reduceIte, add_zero]
    let e : (joinRootEdge G₁ G₂ r₁ r₂).neighborSet (.inl u) ≃ G₁.neighborSet u :=
      { toFun
          | ⟨.inl v, hv⟩ => ⟨v, hv⟩
          | ⟨.inr w, hw⟩ => (hur ((joinRootEdge_adj_inl_inr G₁ G₂ r₁ r₂ u w).mp hw).1).elim
        invFun v := ⟨.inl v.1, v.2⟩
        left_inv
          | ⟨.inl _, _⟩ => rfl
          | ⟨.inr w, hw⟩ => (hur ((joinRootEdge_adj_inl_inr G₁ G₂ r₁ r₂ u w).mp hw).1).elim
        right_inv _ := rfl }
    exact Fintype.card_congr e

/-- Degree of a right vertex `.inr v` in `SimpleGraph.joinRootEdge`:
`G₂.degree v + 1` at `v = r₂` and `G₂.degree v` otherwise. -/
theorem degree_joinRootEdge_inr [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (r₁ : V₁) (r₂ : V₂) [DecidableRel (joinRootEdge G₁ G₂ r₁ r₂).Adj] (v : V₂) :
    (joinRootEdge G₁ G₂ r₁ r₂).degree (.inr v) = G₂.degree v + if v = r₂ then 1 else 0 := by
  classical
  have hiso : (joinRootEdge G₁ G₂ r₁ r₂).degree (.inr v) =
      (joinRootEdge G₂ G₁ r₂ r₁).degree (.inl v) :=
    ((joinRootEdgeSymmIso G₁ G₂ r₁ r₂).degree_eq (.inr v)).symm
  rw [hiso, degree_joinRootEdge_inl]

/-- Edge count of a single-bridge join: `#E(G₁ ⊕_{r₁, r₂} G₂) = #E(G₁) + #E(G₂) + 1`. -/
theorem card_edgeFinset_joinRootEdge [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (r₁ : V₁) (r₂ : V₂) [DecidableRel (joinRootEdge G₁ G₂ r₁ r₂).Adj] :
    #(joinRootEdge G₁ G₂ r₁ r₂).edgeFinset = #G₁.edgeFinset + #G₂.edgeFinset + 1 := by
  classical
  have hsum := (joinRootEdge G₁ G₂ r₁ r₂).sum_degrees_eq_twice_card_edges
  have h1 := G₁.sum_degrees_eq_twice_card_edges
  have h2 := G₂.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp only [degree_joinRootEdge_inl, degree_joinRootEdge_inr, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  omega

end JoinRootEdgeTreeAndDegrees

/-! ### 3. Degree-Split and Bridge-Join Identities for `generalizedZagrebIndex` -/

section DegreeSplit

private lemma sum_pow_add_ite_eq {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (r : α) (k : ℕ) :
    ∑ v : α, ((f v + if v = r then 1 else 0 : ℕ) : ℝ) ^ k =
      (∑ v : α, (f v : ℝ) ^ k) + (((f r : ℝ) + 1) ^ k - (f r : ℝ) ^ k) := by
  have hpt : ∀ v : α, ((f v + if v = r then 1 else 0 : ℕ) : ℝ) ^ k =
      (f v : ℝ) ^ k + if v = r then ((f r : ℝ) + 1) ^ k - (f r : ℝ) ^ k else 0 := by
    intro v
    by_cases hv : v = r
    · subst hv
      simp
    · simp [hv]
  rw [Finset.sum_congr rfl fun v _ ↦ hpt v, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma add_one_pow_sub_pow (x : ℝ) (k : ℕ) :
    (x + 1) ^ k - x ^ k = ∑ l ∈ Finset.range k, (k.choose l : ℝ) * x ^ l := by
  have hbin := add_pow x (1 : ℝ) k
  rw [Finset.sum_range_succ] at hbin
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hbin
  have hcongr : ∑ l ∈ Finset.range k, x ^ l * (k.choose l : ℝ) =
      ∑ l ∈ Finset.range k, (k.choose l : ℝ) * x ^ l :=
    Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [hcongr] at hbin
  linarith

/-- **Degree-split identity** for `SimpleGraph.generalizedZagrebIndex`:
given any vertex equivalence `e : V ≃ V₁ ⊕ V₂` incrementing degrees solely at roots `r₁` and
`r₂`, $Z_G^{(k)} = Z_{G_1}^{(k)} + Z_{G_2}^{(k)} - d_1^k + (d_1 + 1)^k - d_2^k + (d_2 + 1)^k$. -/
theorem generalizedZagrebIndex_eq_of_degree_split
    {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : V₁} {r₂ : V₂} (e : V ≃ V₁ ⊕ V₂)
    (h₁ : ∀ v : V₁, G.degree (e.symm (.inl v)) = G₁.degree v + if v = r₁ then 1 else 0)
    (h₂ : ∀ v : V₂, G.degree (e.symm (.inr v)) = G₂.degree v + if v = r₂ then 1 else 0)
    (k : ℕ) :
    G.generalizedZagrebIndex k =
      G₁.generalizedZagrebIndex k + G₂.generalizedZagrebIndex k -
        (G₁.degree r₁ : ℝ) ^ k + ((G₁.degree r₁ : ℝ) + 1) ^ k -
        (G₂.degree r₂ : ℝ) ^ k + ((G₂.degree r₂ : ℝ) + 1) ^ k := by
  rw [generalizedZagrebIndex_def, generalizedZagrebIndex_def, generalizedZagrebIndex_def,
    ← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
  have hs₁ : ∑ v : V₁, (G.degree (e.symm (.inl v)) : ℝ) ^ k =
      (∑ v : V₁, (G₁.degree v : ℝ) ^ k) +
        (((G₁.degree r₁ : ℝ) + 1) ^ k - (G₁.degree r₁ : ℝ) ^ k) := by
    simp_rw [h₁, sum_pow_add_ite_eq]
  have hs₂ : ∑ v : V₂, (G.degree (e.symm (.inr v)) : ℝ) ^ k =
      (∑ v : V₂, (G₂.degree v : ℝ) ^ k) +
        (((G₂.degree r₂ : ℝ) + 1) ^ k - (G₂.degree r₂ : ℝ) ^ k) := by
    simp_rw [h₂, sum_pow_add_ite_eq]
  rw [hs₁, hs₂]
  ring

/-- **Binomial degree-split identity** for `SimpleGraph.generalizedZagrebIndex`:
$Z_G^{(k)} = Z_{G_1}^{(k)} + Z_{G_2}^{(k)} + \sum_{l < k} \binom{k}{l} (d_1^l + d_2^l)$. -/
theorem generalizedZagrebIndex_eq_add_sum_choose_of_degree_split
    {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : V₁} {r₂ : V₂} (e : V ≃ V₁ ⊕ V₂)
    (h₁ : ∀ v : V₁, G.degree (e.symm (.inl v)) = G₁.degree v + if v = r₁ then 1 else 0)
    (h₂ : ∀ v : V₂, G.degree (e.symm (.inr v)) = G₂.degree v + if v = r₂ then 1 else 0)
    (k : ℕ) :
    G.generalizedZagrebIndex k =
      G₁.generalizedZagrebIndex k + G₂.generalizedZagrebIndex k +
        ∑ l ∈ Finset.range k, (k.choose l : ℝ) *
          ((G₁.degree r₁ : ℝ) ^ l + (G₂.degree r₂ : ℝ) ^ l) := by
  rw [generalizedZagrebIndex_eq_of_degree_split e h₁ h₂ k]
  have hb₁ := add_one_pow_sub_pow (G₁.degree r₁ : ℝ) k
  have hb₂ := add_one_pow_sub_pow (G₂.degree r₂ : ℝ) k
  have hsum : ∑ l ∈ Finset.range k, (k.choose l : ℝ) *
        ((G₁.degree r₁ : ℝ) ^ l + (G₂.degree r₂ : ℝ) ^ l) =
      (∑ l ∈ Finset.range k, (k.choose l : ℝ) * (G₁.degree r₁ : ℝ) ^ l) +
        (∑ l ∈ Finset.range k, (k.choose l : ℝ) * (G₂.degree r₂ : ℝ) ^ l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ mul_add _ _ _
  rw [hsum, ← hb₁, ← hb₂]
  ring

/-- Superadditivity under degree splitting:
$Z_{G_1}^{(k)} + Z_{G_2}^{(k)} \le Z_G^{(k)}$. -/
theorem generalizedZagrebIndex_add_le_of_degree_split
    {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : V₁} {r₂ : V₂} (e : V ≃ V₁ ⊕ V₂)
    (h₁ : ∀ v : V₁, G.degree (e.symm (.inl v)) = G₁.degree v + if v = r₁ then 1 else 0)
    (h₂ : ∀ v : V₂, G.degree (e.symm (.inr v)) = G₂.degree v + if v = r₂ then 1 else 0)
    (k : ℕ) :
    G₁.generalizedZagrebIndex k + G₂.generalizedZagrebIndex k ≤ G.generalizedZagrebIndex k := by
  rw [generalizedZagrebIndex_eq_add_sum_choose_of_degree_split e h₁ h₂ k]
  have hnn : 0 ≤ ∑ l ∈ Finset.range k, (k.choose l : ℝ) *
      ((G₁.degree r₁ : ℝ) ^ l + (G₂.degree r₂ : ℝ) ^ l) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

/-- Guarded strict-jump bound under degree splitting for `1 ≤ k`:
$Z_{G_1}^{(k)} + Z_{G_2}^{(k)} + 2 \le Z_G^{(k)}$. -/
theorem generalizedZagrebIndex_add_two_le_of_degree_split
    {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : V₁} {r₂ : V₂} (e : V ≃ V₁ ⊕ V₂)
    (h₁ : ∀ v : V₁, G.degree (e.symm (.inl v)) = G₁.degree v + if v = r₁ then 1 else 0)
    (h₂ : ∀ v : V₂, G.degree (e.symm (.inr v)) = G₂.degree v + if v = r₂ then 1 else 0)
    {k : ℕ} (hk : 1 ≤ k) :
    G₁.generalizedZagrebIndex k + G₂.generalizedZagrebIndex k + 2 ≤
      G.generalizedZagrebIndex k := by
  rw [generalizedZagrebIndex_eq_add_sum_choose_of_degree_split e h₁ h₂ k]
  have h0mem : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
  have hsingle := Finset.single_le_sum (f := fun l ↦ (k.choose l : ℝ) *
    ((G₁.degree r₁ : ℝ) ^ l + (G₂.degree r₂ : ℝ) ^ l))
    (fun _ _ ↦ by positivity) h0mem
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero] at hsingle
  linarith

/-- Exact root-shift identity for `SimpleGraph.joinRootEdge`:
$Z_{G_1 \oplus_{r_1, r_2} G_2}^{(k)} = Z_{G_1}^{(k)} + Z_{G_2}^{(k)} - d_1^k + (d_1 + 1)^k
- d_2^k + (d_2 + 1)^k$. -/
theorem generalizedZagrebIndex_joinRootEdge {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (r₁ : V₁) (r₂ : V₂) [DecidableRel (joinRootEdge G₁ G₂ r₁ r₂).Adj] (k : ℕ) :
    (joinRootEdge G₁ G₂ r₁ r₂).generalizedZagrebIndex k =
      G₁.generalizedZagrebIndex k + G₂.generalizedZagrebIndex k -
        (G₁.degree r₁ : ℝ) ^ k + ((G₁.degree r₁ : ℝ) + 1) ^ k -
        (G₂.degree r₂ : ℝ) ^ k + ((G₂.degree r₂ : ℝ) + 1) ^ k := by
  classical
  exact generalizedZagrebIndex_eq_of_degree_split (Equiv.refl (V₁ ⊕ V₂))
    (fun v ↦ degree_joinRootEdge_inl G₁ G₂ r₁ r₂ v)
    (fun v ↦ degree_joinRootEdge_inr G₁ G₂ r₁ r₂ v) k

/-- Exact binomial expansion for `SimpleGraph.joinRootEdge`:
$Z_{G_1 \oplus_{r_1, r_2} G_2}^{(k)} = Z_{G_1}^{(k)} + Z_{G_2}^{(k)} +
\sum_{l < k} \binom{k}{l}(d_1^l + d_2^l)$. -/
theorem generalizedZagrebIndex_joinRootEdge_eq_add_sum_choose {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (r₁ : V₁) (r₂ : V₂)
    [DecidableRel (joinRootEdge G₁ G₂ r₁ r₂).Adj] (k : ℕ) :
    (joinRootEdge G₁ G₂ r₁ r₂).generalizedZagrebIndex k =
      G₁.generalizedZagrebIndex k + G₂.generalizedZagrebIndex k +
        ∑ l ∈ Finset.range k, (k.choose l : ℝ) *
          ((G₁.degree r₁ : ℝ) ^ l + (G₂.degree r₂ : ℝ) ^ l) := by
  classical
  exact generalizedZagrebIndex_eq_add_sum_choose_of_degree_split (Equiv.refl (V₁ ⊕ V₂))
    (fun v ↦ degree_joinRootEdge_inl G₁ G₂ r₁ r₂ v)
    (fun v ↦ degree_joinRootEdge_inr G₁ G₂ r₁ r₂ v) k

/-- Superadditivity for `SimpleGraph.joinRootEdge`:
$Z_{G_1}^{(k)} + Z_{G_2}^{(k)} \le Z_{G_1 \oplus_{r_1, r_2} G_2}^{(k)}$. -/
theorem generalizedZagrebIndex_add_le_joinRootEdge {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (r₁ : V₁) (r₂ : V₂) [DecidableRel (joinRootEdge G₁ G₂ r₁ r₂).Adj] (k : ℕ) :
    G₁.generalizedZagrebIndex k + G₂.generalizedZagrebIndex k ≤
      (joinRootEdge G₁ G₂ r₁ r₂).generalizedZagrebIndex k := by
  classical
  exact generalizedZagrebIndex_add_le_of_degree_split (Equiv.refl (V₁ ⊕ V₂))
    (fun v ↦ degree_joinRootEdge_inl G₁ G₂ r₁ r₂ v)
    (fun v ↦ degree_joinRootEdge_inr G₁ G₂ r₁ r₂ v) k

/-- Guarded strict-jump bound for `SimpleGraph.joinRootEdge` when `1 ≤ k`:
$Z_{G_1}^{(k)} + Z_{G_2}^{(k)} + 2 \le Z_{G_1 \oplus_{r_1, r_2} G_2}^{(k)}$. -/
theorem generalizedZagrebIndex_add_two_le_joinRootEdge {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (r₁ : V₁) (r₂ : V₂) [DecidableRel (joinRootEdge G₁ G₂ r₁ r₂).Adj] {k : ℕ} (hk : 1 ≤ k) :
    G₁.generalizedZagrebIndex k + G₂.generalizedZagrebIndex k + 2 ≤
      (joinRootEdge G₁ G₂ r₁ r₂).generalizedZagrebIndex k := by
  classical
  exact generalizedZagrebIndex_add_two_le_of_degree_split (Equiv.refl (V₁ ⊕ V₂))
    (fun v ↦ degree_joinRootEdge_inl G₁ G₂ r₁ r₂ v)
    (fun v ↦ degree_joinRootEdge_inr G₁ G₂ r₁ r₂ v) hk

end DegreeSplit

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Fin 3` -/

section Witnesses

/-- Complete graph witness on `Fin 3`: $Z_{K_3}^{(k)} = 3 \cdot 2^k$ for every `k : ℕ`. -/
theorem generalizedZagrebIndex_top_fin_three (k : ℕ) :
    (⊤ : SimpleGraph (Fin 3)).generalizedZagrebIndex k = 3 * (2 : ℝ) ^ k := by
  rw [generalizedZagrebIndex_top]
  norm_num

/-- Explicit evaluations of $Z_{K_3}^{(k)}$ for `k = 0, 1, 2, 3`. -/
theorem generalizedZagrebIndex_top_fin_three_eval :
    (⊤ : SimpleGraph (Fin 3)).generalizedZagrebIndex 0 = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).generalizedZagrebIndex 1 = 6 ∧
      (⊤ : SimpleGraph (Fin 3)).generalizedZagrebIndex 2 = 12 ∧
      (⊤ : SimpleGraph (Fin 3)).generalizedZagrebIndex 3 = 24 := by
  simp only [generalizedZagrebIndex_top_fin_three]
  norm_num

/-- Positive tree witness: `pathGraph 3` is a tree on `Fin 3`. -/
theorem isTree_pathGraph_three : (pathGraph 3).IsTree :=
  isTree_pathGraph_add_one 2

/-- Path graph witness on `Fin 3`: $Z_{P_3}^{(k)} = 2 + 2^k$ for every `k : ℕ`. -/
theorem generalizedZagrebIndex_pathGraph_three (k : ℕ) :
    (pathGraph 3).generalizedZagrebIndex k = 2 + (2 : ℝ) ^ k := by
  have hd0 : (pathGraph 3).degree 0 = 1 := by decide
  have hd1 : (pathGraph 3).degree 1 = 2 := by decide
  have hd2 : (pathGraph 3).degree 2 = 1 := by decide
  rw [generalizedZagrebIndex_def, Fin.sum_univ_three, hd0, hd1, hd2]
  norm_num
  ring

/-- Explicit evaluations of $Z_{P_3}^{(k)}$ for `k = 0, 1, 2, 3`. -/
theorem generalizedZagrebIndex_pathGraph_three_eval :
    (pathGraph 3).generalizedZagrebIndex 0 = 3 ∧
      (pathGraph 3).generalizedZagrebIndex 1 = 4 ∧
      (pathGraph 3).generalizedZagrebIndex 2 = 6 ∧
      (pathGraph 3).generalizedZagrebIndex 3 = 10 := by
  simp only [generalizedZagrebIndex_pathGraph_three]
  norm_num

/-- Explicit graph isomorphism realizing `pathGraph 3` as the single-bridge join of `pathGraph 2`
at vertex `1` and the single-vertex graph `⊥ : SimpleGraph Unit` at `()`. -/
def joinRootEdgePathGraphTwoBotUnitIso :
    joinRootEdge (pathGraph 2) (⊥ : SimpleGraph Unit) 1 () ≃g pathGraph 3 where
  toEquiv :=
    { toFun
        | .inl i => Fin.castLE (by omega) i
        | .inr () => 2
      invFun
        | ⟨0, _⟩ => .inl 0
        | ⟨1, _⟩ => .inl 1
        | ⟨2, _⟩ => .inr ()
      left_inv
        | .inl 0 => rfl
        | .inl 1 => rfl
        | .inr () => rfl
      right_inv
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl }
  map_rel_iff' {x y} := by
    rcases x with u | _ <;> rcases y with v | _
    · fin_cases u <;> fin_cases v <;> simp [pathGraph_adj]
    · fin_cases u <;> simp [pathGraph_adj]
    · fin_cases v <;> simp [pathGraph_adj]
    · simp

/-- Tree witness for `SimpleGraph.joinRootEdge` on `pathGraph 2` and `⊥ : SimpleGraph Unit`. -/
theorem isTree_joinRootEdge_pathGraph_two_bot_unit :
    (joinRootEdge (pathGraph 2) (⊥ : SimpleGraph Unit) 1 ()).IsTree :=
  (isTree_pathGraph_add_one 1).joinRootEdge IsTree.of_subsingleton 1 ()

/-- Bridge-join evaluation witness matching `pathGraph 3`:
$Z_{P_2 \oplus_{1, \star} K_1}^{(k)} = 2 + 2^k$. -/
theorem generalizedZagrebIndex_joinRootEdge_pathGraph_two_bot_unit (k : ℕ) :
    (joinRootEdge (pathGraph 2) (⊥ : SimpleGraph Unit) 1 ()).generalizedZagrebIndex k =
      2 + (2 : ℝ) ^ k := by
  rw [joinRootEdgePathGraphTwoBotUnitIso.generalizedZagrebIndex_eq,
    generalizedZagrebIndex_pathGraph_three]

/-- Separation witness on `⊥ : SimpleGraph (Fin 3)` at `k = 0`: the `1 ≤ k` guard in
`SimpleGraph.generalizedZagrebIndex_eq_edgeDegreeSum` is indispensable, because
$Z_{\overline{K}_3}^{(0)} = 3 \ne 0 = \sum_{uv \in E(\overline{K}_3)} (d_u^{0 - 1} + d_v^{0 - 1})$.
-/
theorem generalizedZagrebIndex_zero_ne_edgeDegreeSum_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).generalizedZagrebIndex 0 ≠
      (⊥ : SimpleGraph (Fin 3)).edgeDegreeSum
        (fun x y ↦ (x : ℝ) ^ (0 - 1 : ℕ) + (y : ℝ) ^ (0 - 1 : ℕ))
        (fun _ _ ↦ add_comm _ _) := by
  rw [generalizedZagrebIndex_zero, edgeDegreeSum_bot]
  norm_num

end Witnesses

end SimpleGraph
