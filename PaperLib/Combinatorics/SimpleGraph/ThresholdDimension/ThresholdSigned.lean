module

public import PaperLib.Combinatorics.SimpleGraph.CliqueGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Centrality.Basic
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Threshold Signed Graphs, Vicinal Chains, and Dilworth-$k$ Graphs

Theory of **threshold signed graphs** (`SimpleGraph.IsThresholdSignedRep`,
`SimpleGraph.IsThresholdSignedGraph`), **vicinal chains** (`SimpleGraph.IsVicinalChain`) for the
Foldes–Hammer vicinal preorder (`SimpleGraph.VicinalLe`), **Dilworth-$k$ graphs**
(`SimpleGraph.IsDilworthKGraph`, `SimpleGraph.IsDilworth2Graph`), and the **vicinal Dilworth
number** (`SimpleGraph.dilworthNumber`) on `SimpleGraph V`.

This formalization relies only on standard Lean axioms.
-/

public section

namespace SimpleGraph

/-! ### 1. Threshold Signed Representations and Graphs -/

section ThresholdSigned

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A real-valued **threshold signed representation** `(a, S, T)` of a simple graph `G`:
thresholds `0 < S, T` satisfy `|a v| < min S T` for every vertex `v`, and distinct vertices
`u ≠ v` are adjacent iff `S ≤ |a u + a v|` or `T ≤ |a u - a v|`. -/
def IsThresholdSignedRep (G : SimpleGraph V) (a : V → ℝ) (S T : ℝ) : Prop :=
  0 < S ∧ 0 < T ∧ (∀ v : V, |a v| < min S T) ∧
    ∀ u v : V, u ≠ v → (G.Adj u v ↔ S ≤ |a u + a v| ∨ T ≤ |a u - a v|)

/-- Definitional expansion of `SimpleGraph.IsThresholdSignedRep`. -/
theorem isThresholdSignedRep_def (G : SimpleGraph V) (a : V → ℝ) (S T : ℝ) :
    G.IsThresholdSignedRep a S T =
      (0 < S ∧ 0 < T ∧ (∀ v : V, |a v| < min S T) ∧
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ S ≤ |a u + a v| ∨ T ≤ |a u - a v|)) := by rfl

/-- Logical characterization of `SimpleGraph.IsThresholdSignedRep`. -/
@[simp, grind =]
theorem isThresholdSignedRep_iff {G : SimpleGraph V} {a : V → ℝ} {S T : ℝ} :
    G.IsThresholdSignedRep a S T ↔
      0 < S ∧ 0 < T ∧ (∀ v : V, |a v| < min S T) ∧
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ S ≤ |a u + a v| ∨ T ≤ |a u - a v|) := by rfl

/-- Positive sum threshold extracted from a threshold signed representation. -/
theorem IsThresholdSignedRep.pos_left {a : V → ℝ} {S T : ℝ}
    (h : G.IsThresholdSignedRep a S T) : 0 < S := by exact h.1

/-- Positive difference threshold extracted from a threshold signed representation. -/
theorem IsThresholdSignedRep.pos_right {a : V → ℝ} {S T : ℝ}
    (h : G.IsThresholdSignedRep a S T) : 0 < T := by exact h.2.1

/-- Vertex-weight bound `|a v| < min S T` extracted from a threshold signed representation. -/
theorem IsThresholdSignedRep.abs_lt_min {a : V → ℝ} {S T : ℝ}
    (h : G.IsThresholdSignedRep a S T) (v : V) : |a v| < min S T := by exact h.2.2.1 v

/-- Adjacency characterization for distinct vertices in a threshold signed representation. -/
theorem IsThresholdSignedRep.adj_iff {a : V → ℝ} {S T : ℝ}
    (h : G.IsThresholdSignedRep a S T) {u v : V} (huv : u ≠ v) :
    G.Adj u v ↔ S ≤ |a u + a v| ∨ T ≤ |a u - a v| := by exact h.2.2.2 u v huv

/-- Negating all vertex weights preserves a threshold signed representation. -/
theorem IsThresholdSignedRep.neg {a : V → ℝ} {S T : ℝ}
    (h : G.IsThresholdSignedRep a S T) : G.IsThresholdSignedRep (-a) S T := by
  refine ⟨h.pos_left, h.pos_right, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · simpa [Pi.neg_apply, abs_neg] using h.abs_lt_min v
  · rw [h.adj_iff huv, Pi.neg_apply, Pi.neg_apply, ← neg_add, abs_neg,
      show -a u - -a v = -(a u - a v) by linarith, abs_neg]

/-- Pulling back a threshold signed representation along an induced embedding. -/
theorem IsThresholdSignedRep.comap {a : W → ℝ} {S T : ℝ}
    (f : G ↪g H) (h : H.IsThresholdSignedRep a S T) :
    G.IsThresholdSignedRep (a ∘ f) S T := by
  refine ⟨h.pos_left, h.pos_right, fun v ↦ h.abs_lt_min (f v), fun u v huv ↦ ?_⟩
  rw [← f.map_adj_iff]
  exact h.adj_iff (f.injective.ne huv)

/-- On nonnegatively weighted vertices in a threshold signed representation, larger weights
vicinally dominate smaller weights. -/
theorem IsThresholdSignedRep.vicinalLe_of_nonneg_le {a : V → ℝ} {S T : ℝ}
    (h : G.IsThresholdSignedRep a S T) {u v : V} (hu : 0 ≤ a u) (huv : a u ≤ a v) :
    G.VicinalLe u v := by
  rw [vicinalLe_iff]; intro z huz
  by_cases hzv : z = v
  · exact Or.inl hzv
  · right
    have hzu : u ≠ z := fun hEq ↦ G.loopless.irrefl u (hEq ▸ huz)
    have hzm : |a z| < min S T := h.abs_lt_min z
    have hzS : |a z| < S := lt_of_lt_of_le hzm (min_le_left S T)
    have hzT : |a z| < T := lt_of_lt_of_le hzm (min_le_right S T)
    refine (h.adj_iff (Ne.symm hzv)).mpr ?_
    rcases (h.adj_iff hzu).mp huz with hadd | hsub
    · left
      have hpos : 0 ≤ a u + a z := by
        by_contra hlt; rw [not_le] at hlt
        have h1 : |a u + a z| = -(a u + a z) := abs_of_neg hlt
        have h2 : -a z ≤ |a z| := neg_le_abs (a z)
        linarith
      have hsum : S ≤ a u + a z := by rwa [abs_of_nonneg hpos] at hadd
      exact le_trans (by linarith) (le_abs_self (a v + a z))
    · right
      have hpos : 0 ≤ a u - a z := by
        by_contra hlt; rw [not_le] at hlt
        have h1 : |a u - a z| = -(a u - a z) := abs_of_neg hlt
        have h2 : a z ≤ |a z| := le_abs_self (a z)
        linarith
      have hdiff : T ≤ a u - a z := by rwa [abs_of_nonneg hpos] at hsub
      exact le_trans (by linarith) (le_abs_self (a v - a z))

/-- On negatively weighted vertices in a threshold signed representation, smaller (more negative)
weights vicinally dominate larger weights. -/
theorem IsThresholdSignedRep.vicinalLe_of_neg_ge {a : V → ℝ} {S T : ℝ}
    (h : G.IsThresholdSignedRep a S T) {u v : V} (hu : a u < 0) (hvu : a v ≤ a u) :
    G.VicinalLe u v :=
  h.neg.vicinalLe_of_nonneg_le (by simp [hu.le]) (by simp [hvu])

/-- A simple graph `G` is a **threshold signed graph** if it admits a threshold signed
representation `(a, S, T)`. -/
def IsThresholdSignedGraph (G : SimpleGraph V) : Prop :=
  ∃ (a : V → ℝ) (S T : ℝ), G.IsThresholdSignedRep a S T

/-- Definitional expansion of `SimpleGraph.IsThresholdSignedGraph`. -/
theorem isThresholdSignedGraph_def (G : SimpleGraph V) :
    G.IsThresholdSignedGraph = ∃ (a : V → ℝ) (S T : ℝ), G.IsThresholdSignedRep a S T := by rfl

/-- Logical characterization of `SimpleGraph.IsThresholdSignedGraph`. -/
@[simp, grind =]
theorem isThresholdSignedGraph_iff {G : SimpleGraph V} :
    G.IsThresholdSignedGraph ↔ ∃ (a : V → ℝ) (S T : ℝ), G.IsThresholdSignedRep a S T := by rfl

/-- Witnessing `SimpleGraph.IsThresholdSignedGraph` from an explicit representation. -/
theorem IsThresholdSignedRep.isThresholdSignedGraph {a : V → ℝ} {S T : ℝ}
    (h : G.IsThresholdSignedRep a S T) : G.IsThresholdSignedGraph :=
  ⟨a, S, T, h⟩

/-- Being a threshold signed graph is hereditary along induced graph embeddings. -/
theorem Embedding.isThresholdSignedGraph (f : G ↪g H) (hH : H.IsThresholdSignedGraph) :
    G.IsThresholdSignedGraph := by
  obtain ⟨a, S, T, h⟩ := isThresholdSignedGraph_iff.mp hH
  exact (h.comap f).isThresholdSignedGraph

/-- Every induced subgraph of a threshold signed graph is a threshold signed graph. -/
theorem IsThresholdSignedGraph.induce (hG : G.IsThresholdSignedGraph) (s : Set V) :
    (G.induce s).IsThresholdSignedGraph :=
  (Embedding.induce s).isThresholdSignedGraph hG

/-- Being a threshold signed graph is invariant under graph isomorphism. -/
theorem Iso.isThresholdSignedGraph_iff (e : G ≃g H) :
    G.IsThresholdSignedGraph ↔ H.IsThresholdSignedGraph :=
  ⟨fun h ↦ e.symm.toEmbedding.isThresholdSignedGraph h,
    fun h ↦ e.toEmbedding.isThresholdSignedGraph h⟩

/-- Every edgeless simple graph `⊥` is a threshold signed graph. -/
theorem isThresholdSignedGraph_bot : (⊥ : SimpleGraph V).IsThresholdSignedGraph :=
  ⟨fun _ ↦ 0, 1, 1, zero_lt_one, zero_lt_one, fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Every complete simple graph `⊤` is a threshold signed graph. -/
theorem isThresholdSignedGraph_top : (⊤ : SimpleGraph V).IsThresholdSignedGraph :=
  ⟨fun _ ↦ 1, 2, 2, by norm_num, by norm_num, fun _ ↦ by norm_num, fun u v huv ↦ by
    simp only [top_adj, huv, ne_eq, not_false_eq_true, true_iff]; left; norm_num⟩

end ThresholdSigned

/-! ### 2. Vicinal Chains, Dilworth-$k$ Graphs, and Dilworth Number -/

section VicinalChainsAndDilworth

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph embeddings reflect the Foldes–Hammer vicinal preorder. -/
theorem Embedding.vicinalLe_of_map (f : G ↪g H) {x y : V}
    (h : H.VicinalLe (f x) (f y)) : G.VicinalLe x y := by
  rw [vicinalLe_iff] at h ⊢; intro z hxz
  rcases h (f z) (f.map_adj_iff.mpr hxz) with heq | hadj
  · exact Or.inl (f.injective heq)
  · exact Or.inr (f.map_adj_iff.mp hadj)

/-- Graph isomorphisms preserve and reflect the Foldes–Hammer vicinal preorder. -/
theorem Iso.vicinalLe_iff (e : G ≃g H) {x y : V} :
    H.VicinalLe (e x) (e y) ↔ G.VicinalLe x y := by
  refine ⟨e.toEmbedding.vicinalLe_of_map, fun h ↦ ?_⟩
  have h' : G.VicinalLe (e.symm (e x)) (e.symm (e y)) := by simpa using h
  exact e.symm.toEmbedding.vicinalLe_of_map h'

/-- A **vicinal chain** in `G` is a duplicate-free list `L : List V` ordered by `G.VicinalLe`. -/
def IsVicinalChain (G : SimpleGraph V) (L : List V) : Prop :=
  L.Nodup ∧ L.Pairwise G.VicinalLe

/-- Definitional expansion of `SimpleGraph.IsVicinalChain`. -/
theorem isVicinalChain_def (G : SimpleGraph V) (L : List V) :
    G.IsVicinalChain L = (L.Nodup ∧ L.Pairwise G.VicinalLe) := by rfl

/-- Logical characterization of `SimpleGraph.IsVicinalChain`. -/
@[simp, grind =]
theorem isVicinalChain_iff {G : SimpleGraph V} {L : List V} :
    G.IsVicinalChain L ↔ L.Nodup ∧ L.Pairwise G.VicinalLe := by rfl

/-- A vicinal chain has no duplicate vertices. -/
theorem IsVicinalChain.nodup {L : List V} (h : G.IsVicinalChain L) : L.Nodup := by exact h.1

/-- Elements of a vicinal chain are pairwise ordered by `G.VicinalLe`. -/
theorem IsVicinalChain.pairwise {L : List V} (h : G.IsVicinalChain L) :
    L.Pairwise G.VicinalLe := by exact h.2

/-- The empty list is a vicinal chain in any simple graph. -/
theorem isVicinalChain_nil (G : SimpleGraph V) : G.IsVicinalChain [] := by simp

/-- Every singleton list is a vicinal chain in any simple graph. -/
theorem isVicinalChain_singleton (G : SimpleGraph V) (v : V) : G.IsVicinalChain [v] := by simp

/-- Every sublist of a vicinal chain is a vicinal chain. -/
theorem IsVicinalChain.sublist {L₁ L₂ : List V} (hs : List.Sublist L₁ L₂)
    (h : G.IsVicinalChain L₂) : G.IsVicinalChain L₁ :=
  ⟨h.nodup.sublist hs, h.pairwise.sublist hs⟩

/-- Along a vicinal chain `L`, `i ≤ j → G.VicinalLe L[i] L[j]`. -/
theorem IsVicinalChain.vicinalLe_of_le {L : List V} (hL : G.IsVicinalChain L)
    {i j : Fin L.length} (hij : i ≤ j) : G.VicinalLe L[i] L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact VicinalLe.refl G L[i]
  · exact (List.pairwise_iff_getElem.mp hL.pairwise) i.1 j.1 i.2 j.2 hlt

/-- Any two vertices occurring in a vicinal chain are comparable under `G.VicinalLe`. -/
theorem IsVicinalChain.vicinalLe_or_vicinalLe {L : List V} (hL : G.IsVicinalChain L)
    {u v : V} (hu : u ∈ L) (hv : v ∈ L) : G.VicinalLe u v ∨ G.VicinalLe v u := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  rcases le_total (⟨i, hi⟩ : Fin L.length) ⟨j, hj⟩ with hij | hji
  · exact Or.inl (hL.vicinalLe_of_le hij)
  · exact Or.inr (hL.vicinalLe_of_le hji)

/-- Graph isomorphisms preserve and reflect vicinal chains under `List.map`. -/
theorem Iso.isVicinalChain_map_iff (e : G ≃g H) {L : List V} :
    H.IsVicinalChain (L.map e) ↔ G.IsVicinalChain L := by
  simp only [isVicinalChain_iff, List.nodup_map_iff e.injective, List.pairwise_map,
    e.vicinalLe_iff]

/-- A simple graph `G` is a **Dilworth-$k$ graph** if its vertex set can be partitioned into at
most `k` pairwise disjoint vicinal chains. -/
def IsDilworthKGraph (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ chains : List (List V), chains.length ≤ k ∧ (∀ L ∈ chains, G.IsVicinalChain L) ∧
    chains.Pairwise (fun L₁ L₂ ↦ ∀ v : V, v ∈ L₁ → v ∉ L₂) ∧ ∀ v : V, ∃ L ∈ chains, v ∈ L

/-- Definitional expansion of `SimpleGraph.IsDilworthKGraph`. -/
theorem isDilworthKGraph_def (G : SimpleGraph V) (k : ℕ) :
    G.IsDilworthKGraph k =
      (∃ chains : List (List V), chains.length ≤ k ∧ (∀ L ∈ chains, G.IsVicinalChain L) ∧
        chains.Pairwise (fun L₁ L₂ ↦ ∀ v : V, v ∈ L₁ → v ∉ L₂) ∧
          ∀ v : V, ∃ L ∈ chains, v ∈ L) := by rfl

/-- Logical characterization of `SimpleGraph.IsDilworthKGraph`. -/
@[simp, grind =]
theorem isDilworthKGraph_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsDilworthKGraph k ↔
      ∃ chains : List (List V), chains.length ≤ k ∧ (∀ L ∈ chains, G.IsVicinalChain L) ∧
        chains.Pairwise (fun L₁ L₂ ↦ ∀ v : V, v ∈ L₁ → v ∉ L₂) ∧
          ∀ v : V, ∃ L ∈ chains, v ∈ L := by rfl

/-- Being a Dilworth-$k$ graph is monotone in `k`. -/
theorem IsDilworthKGraph.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : G.IsDilworthKGraph k₁) :
    G.IsDilworthKGraph k₂ := by
  obtain ⟨chains, hlen, hchains, hpair, hcov⟩ := isDilworthKGraph_iff.mp h
  exact ⟨chains, hlen.trans hk, hchains, hpair, hcov⟩

/-- `Finset`-disjointness formulation of `SimpleGraph.IsDilworthKGraph` when `[DecidableEq V]`. -/
theorem isDilworthKGraph_iff_toFinset [DecidableEq V] {G : SimpleGraph V} {k : ℕ} :
    G.IsDilworthKGraph k ↔
      ∃ chains : List (List V), chains.length ≤ k ∧ (∀ L ∈ chains, G.IsVicinalChain L) ∧
        (chains.map List.toFinset).Pairwise Disjoint ∧ ∀ v : V, ∃ L ∈ chains, v ∈ L := by
  rw [isDilworthKGraph_iff]
  constructor <;> rintro ⟨chains, hlen, hchains, hpair, hcov⟩ <;>
    refine ⟨chains, hlen, hchains, ?_, hcov⟩
  · rw [List.pairwise_map]
    exact hpair.imp fun {L₁ L₂} h ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      h v (List.mem_toFinset.mp hv₁) (List.mem_toFinset.mp hv₂)
  · rw [List.pairwise_map] at hpair
    exact hpair.imp fun {L₁ L₂} h v hv₁ hv₂ ↦
      Finset.disjoint_left.mp h (List.mem_toFinset.mpr hv₁) (List.mem_toFinset.mpr hv₂)

/-- Every finite graph on `[Fintype V]` is a Dilworth-`|V|` graph via singleton chains. -/
theorem isDilworthKGraph_card_univ [Fintype V] (G : SimpleGraph V) :
    G.IsDilworthKGraph (Fintype.card V) := by
  let verts : List V := Finset.univ.toList
  refine ⟨verts.map fun v ↦ [v], by simp [verts], fun L hL ↦ ?_, ?_, fun v ↦ ?_⟩
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hL
    exact isVicinalChain_singleton G v
  · rw [List.pairwise_map]
    exact (Finset.nodup_toList (Finset.univ : Finset V)).pairwise_of_forall_ne
      fun u _ v _ huv x hx₁ hx₂ ↦ huv (by simp_all)
  · exact ⟨[v], List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩, by simp⟩

private lemma nodup_filterMap_of_partial_inj {α β : Type*} (g : β → Option α)
    (hg : ∀ b₁ b₂ a, g b₁ = some a → g b₂ = some a → b₁ = b₂) :
    ∀ {L : List β}, L.Nodup → (L.filterMap g).Nodup
  | [], _ => List.nodup_nil
  | b :: L, hL => by
    rw [List.nodup_cons] at hL
    cases hgb : g b with
    | none => rw [List.filterMap_cons_none hgb]; exact nodup_filterMap_of_partial_inj g hg hL.2
    | some a =>
      rw [List.filterMap_cons_some (f := g) hgb, List.nodup_cons]
      refine ⟨fun ha ↦ ?_, nodup_filterMap_of_partial_inj g hg hL.2⟩
      obtain ⟨b', hb', hgb'⟩ := List.mem_filterMap.mp ha
      exact hL.1 ((hg b b' a hgb hgb') ▸ hb')

private lemma pairwise_filterMap_of_rel {α β : Type*} {Rα : α → α → Prop} {Rβ : β → β → Prop}
    (g : β → Option α) (hR : ∀ b₁ b₂ a₁ a₂, g b₁ = some a₁ → g b₂ = some a₂ → Rβ b₁ b₂ → Rα a₁ a₂) :
    ∀ {L : List β}, L.Pairwise Rβ → (L.filterMap g).Pairwise Rα
  | [], _ => List.Pairwise.nil
  | b :: L, hL => by
    rw [List.pairwise_cons] at hL
    cases hgb : g b with
    | none => rw [List.filterMap_cons_none hgb]; exact pairwise_filterMap_of_rel g hR hL.2
    | some a =>
      rw [List.filterMap_cons_some (f := g) hgb, List.pairwise_cons]
      refine ⟨fun a' ha' ↦ ?_, pairwise_filterMap_of_rel g hR hL.2⟩
      obtain ⟨b', hb', hgb'⟩ := List.mem_filterMap.mp ha'
      exact hR b b' a a' hgb hgb' (hL.1 b' hb')

/-- Pulling back a Dilworth-$k$ decomposition along an induced graph embedding. -/
theorem Embedding.isDilworthKGraph (f : G ↪g H) {k : ℕ} (hH : H.IsDilworthKGraph k) :
    G.IsDilworthKGraph k := by
  classical
  obtain ⟨chains, hlen, hchains, hpair, hcov⟩ := isDilworthKGraph_iff.mp hH
  let invF : W → Option V := fun w ↦ if h : ∃ v : V, f v = w then some h.choose else none
  have hinv_eq : ∀ {w : W} {v : V}, invF w = some v → f v = w := fun {w v} h ↦ by
    dsimp [invF] at h; split_ifs at h with hex; cases h; exact hex.choose_spec
  have hinv_self : ∀ v : V, invF (f v) = some v := fun v ↦ by
    dsimp [invF]; split_ifs with hex
    · exact congrArg some (f.injective hex.choose_spec)
    · exact absurd ⟨v, rfl⟩ hex
  have hinv_inj : ∀ w₁ w₂ v, invF w₁ = some v → invF w₂ = some v → w₁ = w₂ :=
    fun _ _ _ h₁ h₂ ↦ (hinv_eq h₁).symm.trans (hinv_eq h₂)
  refine ⟨chains.map (List.filterMap invF), by simpa using hlen, fun L' hL' ↦ ?_, ?_, fun v ↦ ?_⟩
  · obtain ⟨L, hLmem, rfl⟩ := List.mem_map.mp hL'
    have hL := hchains L hLmem
    refine isVicinalChain_iff.mpr ⟨nodup_filterMap_of_partial_inj invF hinv_inj hL.nodup, ?_⟩
    exact pairwise_filterMap_of_rel invF (fun w₁ w₂ v₁ v₂ h₁ h₂ hvic ↦ by
      have hw₁ := hinv_eq h₁; have hw₂ := hinv_eq h₂; subst hw₁ hw₂
      exact f.vicinalLe_of_map hvic) hL.pairwise
  · rw [List.pairwise_map]
    exact hpair.imp fun {L₁ L₂} h v hv₁ hv₂ ↦ by
      obtain ⟨w₁, hw₁, h1⟩ := List.mem_filterMap.mp hv₁
      obtain ⟨w₂, hw₂, h2⟩ := List.mem_filterMap.mp hv₂
      have heq₁ := hinv_eq h1; have heq₂ := hinv_eq h2; subst heq₁
      exact h (f v) hw₁ (heq₂ ▸ hw₂)
  · obtain ⟨L, hLmem, hfv⟩ := hcov (f v)
    exact ⟨L.filterMap invF, List.mem_map.mpr ⟨L, hLmem, rfl⟩,
      List.mem_filterMap.mpr ⟨f v, hfv, hinv_self v⟩⟩

/-- Being a Dilworth-$k$ graph is invariant under graph isomorphism. -/
theorem Iso.isDilworthKGraph_iff (e : G ≃g H) {k : ℕ} :
    G.IsDilworthKGraph k ↔ H.IsDilworthKGraph k :=
  ⟨fun h ↦ e.symm.toEmbedding.isDilworthKGraph h, fun h ↦ e.toEmbedding.isDilworthKGraph h⟩

/-- The **vicinal Dilworth number** $\mathcal{D}(G)$: minimum number of disjoint vicinal chains
covering `V`. -/
noncomputable def dilworthNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.IsDilworthKGraph k}

/-- Definitional expansion of `SimpleGraph.dilworthNumber`. -/
theorem dilworthNumber_def (G : SimpleGraph V) :
    G.dilworthNumber = sInf {k : ℕ | G.IsDilworthKGraph k} := by rfl

/-- On a finite vertex type `V`, `G` is a Dilworth-`G.dilworthNumber` graph. -/
theorem isDilworthKGraph_dilworthNumber [Finite V] (G : SimpleGraph V) :
    G.IsDilworthKGraph G.dilworthNumber := by
  let _ := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {k : ℕ | G.IsDilworthKGraph k})
    ⟨Fintype.card V, isDilworthKGraph_card_univ G⟩

/-- On finite `V`, `G.dilworthNumber ≤ k` if and only if `G` is a Dilworth-`k` graph. -/
@[simp, grind =]
theorem dilworthNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.dilworthNumber ≤ k ↔ G.IsDilworthKGraph k :=
  ⟨fun h ↦ (isDilworthKGraph_dilworthNumber G).mono h, fun h ↦ Nat.sInf_le h⟩

/-- On any finite `[Fintype V]` type, `G.dilworthNumber ≤ Fintype.card V`. -/
theorem dilworthNumber_le_card_univ [Fintype V] (G : SimpleGraph V) :
    G.dilworthNumber ≤ Fintype.card V :=
  dilworthNumber_le_iff.mpr (isDilworthKGraph_card_univ G)

/-- Graph isomorphisms preserve the vicinal Dilworth number. -/
theorem Iso.dilworthNumber_eq (e : G ≃g H) : G.dilworthNumber = H.dilworthNumber := by
  rw [dilworthNumber_def, dilworthNumber_def]
  exact congrArg sInf (Set.ext fun _ ↦ e.isDilworthKGraph_iff)

/-- Induced graph embeddings satisfy `G.dilworthNumber ≤ H.dilworthNumber` for finite `W`. -/
theorem Embedding.dilworthNumber_le [Finite W] (f : G ↪g H) :
    G.dilworthNumber ≤ H.dilworthNumber := by
  have : Finite V := Finite.of_injective f f.injective
  exact dilworthNumber_le_iff.mpr (f.isDilworthKGraph (isDilworthKGraph_dilworthNumber H))

/-- A simple graph `G` is a **Dilworth-$2$ graph** if `G.IsDilworthKGraph 2`. -/
def IsDilworth2Graph (G : SimpleGraph V) : Prop :=
  G.IsDilworthKGraph 2

/-- Definitional expansion of `SimpleGraph.IsDilworth2Graph`. -/
theorem isDilworth2Graph_def (G : SimpleGraph V) :
    G.IsDilworth2Graph = G.IsDilworthKGraph 2 := by rfl

/-- Logical characterization of `SimpleGraph.IsDilworth2Graph`. -/
@[simp, grind =]
theorem isDilworth2Graph_iff {G : SimpleGraph V} :
    G.IsDilworth2Graph ↔ G.IsDilworthKGraph 2 := by rfl

/-- Being a Dilworth-$2$ graph is hereditary along induced graph embeddings. -/
theorem Embedding.isDilworth2Graph (f : G ↪g H) (hH : H.IsDilworth2Graph) :
    G.IsDilworth2Graph :=
  f.isDilworthKGraph hH

/-- Being a Dilworth-$2$ graph is invariant under graph isomorphism. -/
theorem Iso.isDilworth2Graph_iff (e : G ≃g H) :
    G.IsDilworth2Graph ↔ H.IsDilworth2Graph :=
  e.isDilworthKGraph_iff

end VicinalChainsAndDilworth

/-! ### 3. Threshold Signed Graphs, Threshold Graphs, and Concrete Witnesses -/

section StructuralTheorems

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_nodup_pairwise_of_key {V : Type*} :
    ∀ (n : ℕ) (s : Finset V) (f : V → ℝ) {R : V → V → Prop},
      s.card = n → (∀ ⦃u v : V⦄, u ∈ s → v ∈ s → f u ≤ f v → R u v) →
      ∃ L : List V, L.Nodup ∧ L.Pairwise R ∧ ∀ v : V, v ∈ L ↔ v ∈ s
  | 0, s, _, _, hcard, _ => by
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs; exact ⟨[], List.nodup_nil, List.Pairwise.nil, fun v ↦ by simp⟩
  | n + 1, s, f, R, hcard, hR => by
    classical
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image s f hne
    have hcard' : (s.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    obtain ⟨L', hnodup', hpair', hmem'⟩ := exists_nodup_pairwise_of_key n (s.erase m) f hcard'
      fun u v hu hv huv ↦ hR (Finset.erase_subset m s hu) (Finset.erase_subset m s hv) huv
    refine ⟨m :: L', List.nodup_cons.mpr ⟨fun hmL ↦ ?_, hnodup'⟩,
      List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hpair'⟩, fun v ↦ ?_⟩
    · exact (Finset.notMem_erase m s) ((hmem' m).mp hmL)
    · have hys : y ∈ s := Finset.erase_subset m s ((hmem' y).mp hy)
      exact hR hm_mem hys (hm_min y hys)
    · rw [List.mem_cons, hmem', Finset.mem_erase]
      exact ⟨by rintro (rfl | ⟨_, hvs⟩); exacts [hm_mem, hvs],
        fun hvs ↦ by by_cases hvm : v = m <;> [exact Or.inl hvm; exact Or.inr ⟨hvm, hvs⟩]⟩

/-- Given `(a, S, T)` representing finite `G`, partitioning `V` into `{v | a v < 0}` (sorted
descending) and `{v | 0 ≤ a v}` (sorted ascending) yields two disjoint vicinal chains. -/
theorem IsThresholdSignedRep.exists_two_vicinalChains [Finite V] {a : V → ℝ} {S T : ℝ}
    (h : G.IsThresholdSignedRep a S T) :
    ∃ L₁ L₂ : List V, G.IsVicinalChain L₁ ∧ G.IsVicinalChain L₂ ∧
      (∀ v : V, v ∈ L₁ → v ∉ L₂) ∧ (∀ v : V, v ∈ L₁ ∨ v ∈ L₂) := by
  let _ := Fintype.ofFinite V
  classical
  let sNeg : Finset V := Finset.univ.filter fun v ↦ a v < 0
  let sNonneg : Finset V := Finset.univ.filter fun v ↦ 0 ≤ a v
  obtain ⟨L₁, hL₁_nd, hL₁_pw, hL₁_mem⟩ :=
    exists_nodup_pairwise_of_key sNeg.card sNeg (fun v ↦ -a v) rfl
      fun u v hu _ huv ↦ h.vicinalLe_of_neg_ge (Finset.mem_filter.mp hu).2 (by linarith)
  obtain ⟨L₂, hL₂_nd, hL₂_pw, hL₂_mem⟩ :=
    exists_nodup_pairwise_of_key sNonneg.card sNonneg a rfl
      fun u v hu _ huv ↦ h.vicinalLe_of_nonneg_le (Finset.mem_filter.mp hu).2 huv
  refine ⟨L₁, L₂, isVicinalChain_iff.mpr ⟨hL₁_nd, hL₁_pw⟩,
    isVicinalChain_iff.mpr ⟨hL₂_nd, hL₂_pw⟩, fun v hv₁ hv₂ ↦ ?_, fun v ↦ ?_⟩
  · have hlt : a v < 0 := (Finset.mem_filter.mp ((hL₁_mem v).mp hv₁)).2
    have hge : 0 ≤ a v := (Finset.mem_filter.mp ((hL₂_mem v).mp hv₂)).2
    linarith
  · rcases lt_or_ge (a v) 0 with hlt | hge
    · exact Or.inl ((hL₁_mem v).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩))
    · exact Or.inr ((hL₂_mem v).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hge⟩))

/-- Every finite threshold signed graph is a Dilworth-$2$ graph. -/
theorem IsThresholdSignedGraph.isDilworth2Graph [Finite V]
    (h : G.IsThresholdSignedGraph) : G.IsDilworth2Graph := by
  obtain ⟨a, S, T, hrep⟩ := isThresholdSignedGraph_iff.mp h
  obtain ⟨L₁, L₂, hL₁, hL₂, hdisj, hcov⟩ := hrep.exists_two_vicinalChains
  refine isDilworth2Graph_iff.mpr (isDilworthKGraph_iff.mpr ⟨[L₁, L₂], le_rfl, ?_, ?_, ?_⟩)
  · intro L hL; simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl <;> assumption
  · exact List.Pairwise.cons (fun L hL ↦ (List.mem_singleton.mp hL) ▸ hdisj)
      (List.Pairwise.cons (by simp) .nil)
  · intro v; rcases hcov v with h1 | h2 <;> [exact ⟨L₁, by simp, h1⟩; exact ⟨L₂, by simp, h2⟩]

/-- Every finite threshold graph is a threshold signed graph. -/
theorem IsThresholdGraph.isThresholdSignedGraph [Finite V]
    (h : G.IsThresholdGraph) : G.IsThresholdSignedGraph := by
  let _ := Fintype.ofFinite V
  obtain ⟨w, hw⟩ := isThresholdGraph_iff_exists_weightedThresholdGraphLe_one.mp h
  let M : ℝ := (∑ v : V, |w v|) + 2
  have hB : ∀ v : V, |w v| ≤ M - 2 := fun v ↦ by
    have hsum := Finset.single_le_sum (fun x _ ↦ abs_nonneg (w x)) (Finset.mem_univ v)
    dsimp [M]; linarith
  have hM : 2 ≤ M := by
    have hs : 0 ≤ ∑ v : V, |w v| := Finset.sum_nonneg fun x _ ↦ abs_nonneg (w x)
    linarith
  let a : V → ℝ := fun v ↦ w v + M
  let S : ℝ := 1 + 2 * M
  let T : ℝ := 1 + 2 * M
  refine ⟨a, S, T, by linarith, by linarith, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · have hv := abs_le.mp (hB v)
    have hpos : 0 ≤ a v := by dsimp [a]; linarith
    rw [abs_of_nonneg hpos, min_self]; dsimp [a, S]; linarith
  · rw [hw, weightedThresholdGraphLe_adj, and_iff_right huv]
    have hu := abs_le.mp (hB u); have hv := abs_le.mp (hB v)
    have hadd_pos : 0 ≤ a u + a v := by dsimp [a]; linarith
    have hsub_lt : |a u - a v| < T := by
      have heq : a u - a v = w u - w v := by dsimp [a]; linarith
      rw [heq]; have h1 := abs_sub (w u) (w v); have h2 := hB u; have h3 := hB v
      dsimp [T]; linarith
    rw [abs_of_nonneg hadd_pos, or_iff_left hsub_lt.not_ge]; dsimp [a, S]
    exact ⟨fun h1 ↦ by linarith, fun h2 ↦ by linarith⟩

/-- Every finite threshold graph is a Dilworth-$2$ graph. -/
theorem IsThresholdGraph.isDilworth2Graph [Finite V]
    (h : G.IsThresholdGraph) : G.IsDilworth2Graph :=
  h.isThresholdSignedGraph.isDilworth2Graph

end StructuralTheorems

section Witnesses

open PaperLib.SimpleGraph (octahedralGraph octahedralGraph_adj)

/-- Witness with `S < T`: `twoK2Graph` is a threshold signed graph (`[2, 2, -2, -2]`, `4, 5`). -/
theorem isThresholdSignedGraph_twoK2Graph : twoK2Graph.IsThresholdSignedGraph := by
  let a : Fin 2 ⊕ Fin 2 → ℝ := fun | .inl _ => 2 | .inr _ => -2
  refine ⟨a, 4, 5, by norm_num, by norm_num, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · rcases v with v | v <;> fin_cases v <;> norm_num [a]
  · rcases u with u | u <;> rcases v with v | v <;> fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl huv | exact iff_of_true (by decide) (by norm_num [a]) |
        exact iff_of_false (by decide) (by norm_num [a])

/-- Witness with `S > T`: `cycleGraph 4` is a threshold signed graph (`![2, -2, 2, -2]`, `5, 4`). -/
theorem isThresholdSignedGraph_cycleGraph_four : (cycleGraph 4).IsThresholdSignedGraph := by
  let a : Fin 4 → ℝ := ![2, -2, 2, -2]
  refine ⟨a, 5, 4, by norm_num, by norm_num, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · fin_cases v <;> norm_num [a]
  · fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl huv | exact iff_of_true (by decide) (by norm_num [a]) |
        exact iff_of_false (by decide) (by norm_num [a])

/-- Non-cograph witness: `pathGraph 4` is a threshold signed graph (`![2, 3, -3, -2]`, `5, 6`). -/
theorem isThresholdSignedGraph_pathGraph_four : (pathGraph 4).IsThresholdSignedGraph := by
  let a : Fin 4 → ℝ := ![2, 3, -3, -2]
  refine ⟨a, 5, 6, by norm_num, by norm_num, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · fin_cases v <;> norm_num [a]
  · fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl huv | exact iff_of_true (by decide) (by norm_num [a]) |
        exact iff_of_false (by decide) (by norm_num [a])

private lemma octahedralGraph_three_vicinalLe_iff {u v : Fin 3 × Fin 2} :
    (octahedralGraph 3).VicinalLe u v → u.1 = v.1 := by
  intro hvic; by_contra hne
  have hadj : (octahedralGraph 3).Adj u (v.1, v.2 + 1) := by rw [octahedralGraph_adj]; exact hne
  rcases (vicinalLe_iff.mp hvic) (v.1, v.2 + 1) hadj with heq | hadj'
  · have h2 : v.2 + 1 = v.2 := congrArg Prod.snd heq
    rcases v with ⟨_, j⟩; fin_cases j <;> simp at h2
  · rw [octahedralGraph_adj] at hadj'; exact hadj' rfl

/-- The 3-octahedron graph `octahedralGraph 3` is not a Dilworth-$2$ graph. -/
theorem not_isDilworth2Graph_octahedralGraph_three :
    ¬ (octahedralGraph 3).IsDilworth2Graph := by
  intro h; obtain ⟨chains, hlen, hchains, -, hcov⟩ := isDilworth2Graph_iff.mp h
  have hsame : ∃ L ∈ chains, ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ (i₁, (0 : Fin 2)) ∈ L ∧
      (i₂, (0 : Fin 2)) ∈ L := by
    obtain ⟨La, hLa, ha⟩ := hcov ((0 : Fin 3), (0 : Fin 2))
    obtain ⟨Lb, hLb, hb⟩ := hcov ((1 : Fin 3), (0 : Fin 2))
    obtain ⟨Lc, hLc, hc⟩ := hcov ((2 : Fin 3), (0 : Fin 2))
    rcases chains with _ | ⟨L₁, _ | ⟨L₂, _ | rest⟩⟩
    · simp at hLa
    · simp only [List.mem_singleton] at hLa hLb
      exact ⟨L₁, by simp, 0, 1, by decide, hLa ▸ ha, hLb ▸ hb⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hLa hLb hLc
      rcases hLa with hLa | hLa <;> rcases hLb with hLb | hLb <;> rcases hLc with hLc | hLc
      all_goals first
        | exact ⟨L₁, by simp, 0, 1, by decide, hLa ▸ ha, hLb ▸ hb⟩
        | exact ⟨L₁, by simp, 0, 2, by decide, hLa ▸ ha, hLc ▸ hc⟩
        | exact ⟨L₁, by simp, 1, 2, by decide, hLb ▸ hb, hLc ▸ hc⟩
        | exact ⟨L₂, by simp, 0, 1, by decide, hLa ▸ ha, hLb ▸ hb⟩
        | exact ⟨L₂, by simp, 0, 2, by decide, hLa ▸ ha, hLc ▸ hc⟩
        | exact ⟨L₂, by simp, 1, 2, by decide, hLb ▸ hb, hLc ▸ hc⟩
    · simp at hlen
  obtain ⟨L, hL, i₁, i₂, hne, hi₁, hi₂⟩ := hsame
  rcases (hchains L hL).vicinalLe_or_vicinalLe hi₁ hi₂ with h12 | h21
  · exact hne (octahedralGraph_three_vicinalLe_iff h12)
  · exact hne.symm (octahedralGraph_three_vicinalLe_iff h21)

/-- The 3-octahedron graph `octahedralGraph 3` admits a partition into three vicinal chains. -/
theorem isDilworthKGraph_octahedralGraph_three :
    (octahedralGraph 3).IsDilworthKGraph 3 := by
  let L0 : List (Fin 3 × Fin 2) := [(0, 0), (0, 1)]
  let L1 : List (Fin 3 × Fin 2) := [(1, 0), (1, 1)]
  let L2 : List (Fin 3 × Fin 2) := [(2, 0), (2, 1)]
  have hchain (i : Fin 3) : (octahedralGraph 3).IsVicinalChain [(i, 0), (i, 1)] := by
    refine isVicinalChain_iff.mpr ⟨by simp, List.pairwise_cons.mpr ⟨?_, by simp⟩⟩
    intro v hv; simp only [List.mem_singleton] at hv; subst hv
    rw [vicinalLe_iff]; intro z hz; rw [octahedralGraph_adj] at hz ⊢; exact Or.inr hz
  have hdisj (i j : Fin 3) (hij : i ≠ j) :
      ∀ v ∈ [(i, (0 : Fin 2)), (i, 1)], v ∉ [(j, (0 : Fin 2)), (j, 1)] := fun v hv₁ hv₂ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> exact hij (congrArg Prod.fst h)
  refine isDilworthKGraph_iff.mpr ⟨[L0, L1, L2], le_rfl, ?_, ?_, ?_⟩
  · intro L hL; simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl <;> exact hchain _
  · refine List.Pairwise.cons (fun L hL ↦ ?_)
      (List.Pairwise.cons (fun L hL ↦ ?_) (List.Pairwise.cons (by simp) .nil))
    · rcases List.mem_cons.mp hL with rfl | hL
      · exact hdisj 0 1 (by decide)
      · rw [List.mem_singleton.mp hL]; exact hdisj 0 2 (by decide)
    · rw [List.mem_singleton.mp hL]; exact hdisj 1 2 (by decide)
  · rintro ⟨i, j⟩
    fin_cases i
    · exact ⟨L0, by simp, by fin_cases j <;> simp [L0]⟩
    · exact ⟨L1, by simp, by fin_cases j <;> simp [L1]⟩
    · exact ⟨L2, by simp, by fin_cases j <;> simp [L2]⟩

/-- The vicinal Dilworth number of `octahedralGraph 3` equals `3`. -/
theorem dilworthNumber_octahedralGraph_three : (octahedralGraph 3).dilworthNumber = 3 := by
  have hle := dilworthNumber_le_iff.mpr isDilworthKGraph_octahedralGraph_three
  have hgt : ¬ (octahedralGraph 3).dilworthNumber ≤ 2 := by
    rw [dilworthNumber_le_iff]; exact not_isDilworth2Graph_octahedralGraph_three
  omega

/-- The 3-octahedron graph `octahedralGraph 3` is not a threshold signed graph. -/
theorem not_isThresholdSignedGraph_octahedralGraph_three :
    ¬ (octahedralGraph 3).IsThresholdSignedGraph :=
  fun h ↦ not_isDilworth2Graph_octahedralGraph_three h.isDilworth2Graph

private lemma cycleGraph_five_vicinalLe_eq {u v : Fin 5}
    (h : (cycleGraph 5).VicinalLe u v) : u = v := by
  rw [vicinalLe_iff] at h
  fin_cases u <;> fin_cases v <;> first | rfl | (exfalso; revert h; decide)

private lemma cycleGraph_five_chain_length_le_one {L : List (Fin 5)}
    (hL : (cycleGraph 5).IsVicinalChain L) : L.length ≤ 1 := by
  rcases L with _ | ⟨x, _ | ⟨y, _⟩⟩
  · simp
  · simp
  · exfalso
    have hnd := hL.nodup; have hpw := hL.pairwise
    rw [List.nodup_cons, List.mem_cons] at hnd; rw [List.pairwise_cons] at hpw
    exact (fun heq ↦ hnd.1 (Or.inl heq)) (cycleGraph_five_vicinalLe_eq (hpw.1 y (by simp)))

/-- The 5-cycle `cycleGraph 5` is not a Dilworth-$2$ graph. -/
theorem not_isDilworth2Graph_cycleGraph_five : ¬ (cycleGraph 5).IsDilworth2Graph := by
  intro h; obtain ⟨chains, hlen, hchains, -, hcov⟩ := isDilworth2Graph_iff.mp h
  have hflat_len : chains.flatten.length ≤ chains.length := by
    clear hlen hcov
    induction chains with
    | nil => simp
    | cons L rest ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      have h1 := cycleGraph_five_chain_length_le_one (hchains L (by simp))
      have h2 := ih fun L' hL' ↦ hchains L' (by simp [hL'])
      omega
  have hsub : Finset.univ ⊆ chains.flatten.toFinset := fun v _ ↦ by
    obtain ⟨L, hL, hv⟩ := hcov v
    exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨L, hL, hv⟩)
  have hcard : 5 ≤ chains.flatten.length := by
    simpa using (Finset.card_le_card hsub).trans (List.toFinset_card_le chains.flatten)
  omega

/-- The 5-cycle `cycleGraph 5` is not a threshold signed graph. -/
theorem not_isThresholdSignedGraph_cycleGraph_five :
    ¬ (cycleGraph 5).IsThresholdSignedGraph :=
  fun h ↦ not_isDilworth2Graph_cycleGraph_five h.isDilworth2Graph

/-- Sharpness of `|a v| < min S T`: dropping the bounded-weight hypothesis allows representing
`octahedralGraph 3` via `S ≤ |a u + a v| ∨ T ≤ |a u - a v|` with `0 < S, T`. -/
theorem not_isDilworth2Graph_of_unbounded_thresholdSignedRep :
    ∃ (G : SimpleGraph (Fin 3 × Fin 2)) (a : Fin 3 × Fin 2 → ℝ) (S T : ℝ),
      0 < S ∧ 0 < T ∧
        (∀ u v : Fin 3 × Fin 2, u ≠ v → (G.Adj u v ↔ S ≤ |a u + a v| ∨ T ≤ |a u - a v|)) ∧
        ¬ G.IsDilworth2Graph := by
  let a : Fin 3 × Fin 2 → ℝ := fun u ↦
    if u.2.val = 0 then (u.1.val : ℝ) + 1 else -((u.1.val : ℝ) + 1)
  have hbound : ∀ p : Fin 3 × Fin 2, |a p| ≤ 3 := fun ⟨i, j⟩ ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [a]
  refine ⟨octahedralGraph 3, a, 1, 10, zero_lt_one, by norm_num, fun u v huv ↦ ?_,
    not_isDilworth2Graph_octahedralGraph_three⟩
  rw [octahedralGraph_adj]
  rcases u with ⟨i, j⟩; rcases v with ⟨i', j'⟩
  by_cases hij : i = i'
  · subst hij
    have hj : j ≠ j' := fun h ↦ huv (by subst h; rfl)
    have hsum0 : a (i, j) + a (i, j') = 0 := by
      fin_cases j <;> fin_cases j' <;> simp [a] at hj ⊢
    have hdiff : |a (i, j) - a (i, j')| ≤ 6 :=
      (abs_sub _ _).trans (by linarith [hbound (i, j), hbound (i, j')])
    refine iff_of_false (not_not.mpr rfl) ?_
    rw [hsum0, abs_zero]
    exact not_or.mpr ⟨by norm_num, by linarith⟩
  · refine iff_of_true hij (Or.inl ?_)
    have hnat : i.val ≠ i'.val := fun h ↦ hij (Fin.ext h)
    have hlt_or : i.val + 1 ≤ i'.val ∨ i'.val + 1 ≤ i.val := by omega
    have h1 : 1 ≤ |(i.val : ℝ) - (i'.val : ℝ)| := by
      rcases hlt_or with hlt | hlt
      · have hr : (i.val : ℝ) + 1 ≤ (i'.val : ℝ) := by exact_mod_cast hlt
        exact le_trans (by linarith) (neg_le_abs _)
      · have hr : (i'.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
        exact le_trans (by linarith) (le_abs_self _)
    fin_cases j <;> fin_cases j' <;> simp only [a, ↓reduceIte, one_ne_zero]
    · exact le_trans (by linarith) (le_abs_self _)
    · rw [show (i.val : ℝ) + 1 + -((i'.val : ℝ) + 1) = (i.val : ℝ) - (i'.val : ℝ) by linarith]
      exact h1
    · rw [show -((i.val : ℝ) + 1) + ((i'.val : ℝ) + 1) = -((i.val : ℝ) - (i'.val : ℝ)) by
        linarith, abs_neg]
      exact h1
    · exact le_trans (by linarith) (neg_le_abs _)
end Witnesses
end SimpleGraph
