module

public import PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Subgraph
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Adjacency Rank, Induced Monotonicity, and Low-Rank Looped Graphs

This module develops the adjacency-matrix rank theory of looped graphs
(`PaperLib.SimpleGraph.LoopedGraph`) on top of
`PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Basic` and
`PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Subgraph`: the real adjacency rank
`PaperLib.SimpleGraph.LoopedGraph.rank`, rational-rank equivalence, minor characterizations,
induced-embedding rank monotonicity (`Embedding.rank_le`, `induce_rank_le`), twin-collapse
invariance (`rank_eq_of_twinCollapse`), zero-rank and bipartite-parity criteria
(`PaperLib.SimpleGraph.rank_toLoopedGraph_ne_one`,
`PaperLib.SimpleGraph.even_rank_toLoopedGraph_of_isBipartite`), and complete proofs of the
Abd Aziz–Akbari–Ang–Li–Lim characterizations of connected looped graphs of rank `1` and rank `2`,
together with concrete witnesses on `K₂`, `C₄`, `P₄`, and `(C₄)_{0}`.

## Main declarations

- `PaperLib.SimpleGraph.LoopedGraph.adjMatrix_submatrix_embedding`: pullback of `G.adjMatrix R`
  along `H ↪l G`.
- `PaperLib.SimpleGraph.LoopedGraph.rank`, `PaperLib.SimpleGraph.LoopedGraph.rank_def`,
  `PaperLib.SimpleGraph.LoopedGraph.rank_eq_rank_adjMatrix_rat`,
  `PaperLib.SimpleGraph.LoopedGraph.rank_le_card`,
  `PaperLib.SimpleGraph.LoopedGraph.rank_isEmpty`,
  `PaperLib.SimpleGraph.LoopedGraph.Embedding.rank_le`,
  `PaperLib.SimpleGraph.LoopedGraph.Iso.rank_eq`,
  `PaperLib.SimpleGraph.LoopedGraph.induce_rank_le`,
  `PaperLib.SimpleGraph.LoopedGraph.rank_le_of_adjMatrix_eq_mul`,
  `PaperLib.SimpleGraph.LoopedGraph.rank_eq_of_twinCollapse`,
  `PaperLib.SimpleGraph.LoopedGraph.rank_eq_zero_iff`: real adjacency rank API.
- `PaperLib.SimpleGraph.rank_toLoopedGraph_ne_one`,
  `PaperLib.SimpleGraph.even_rank_toLoopedGraph_of_isBipartiteWith`,
  `PaperLib.SimpleGraph.even_rank_toLoopedGraph_of_isBipartite`: loopless simple-graph rank
  constraints.
- `PaperLib.SimpleGraph.LoopedGraph.rank_eq_one_iff_of_connected`,
  `PaperLib.SimpleGraph.LoopedGraph.rank_eq_two_iff_of_connected_of_loopSet_nonempty`:
  characterizations of connected looped graphs of rank `1` and rank `2`.
- `PaperLib.SimpleGraph.LoopedGraph.rank_withLoops_univ_top_fin_two`,
  `PaperLib.SimpleGraph.LoopedGraph.rank_toLoopedGraph_top_fin_two`,
  `PaperLib.SimpleGraph.LoopedGraph.rank_toLoopedGraph_cycleGraph_four`,
  `PaperLib.SimpleGraph.LoopedGraph.rank_toLoopedGraph_pathGraph_four`,
  `PaperLib.SimpleGraph.LoopedGraph.rank_withLoops_singleton_cycleGraph_four`: concrete witnesses.

## Formalization notes

None.
-/

public section

namespace PaperLib.SimpleGraph

open Matrix
open scoped PaperLib.SimpleGraph.LoopedGraph

namespace LoopedGraph

section RankAPI

variable {V W : Type*}

/-- Pulling `G.adjMatrix R` back along an induced embedding `f : H ↪l G` recovers `H.adjMatrix R`.
-/
theorem adjMatrix_submatrix_embedding {H : LoopedGraph W} {G : LoopedGraph V} (R : Type*)
    [Zero R] [One R] (f : H ↪l G) :
    (G.adjMatrix R).submatrix f f = H.adjMatrix R := by
  ext a b
  by_cases hadj : H.Adj a b
  · rw [Matrix.submatrix_apply, adjMatrix_apply_of_adj (f.map_rel_iff.mpr hadj),
      adjMatrix_apply_of_adj hadj]
  · have hna : ¬ G.Adj (f a) (f b) := fun h ↦ hadj (f.map_rel_iff.mp h)
    rw [Matrix.submatrix_apply, adjMatrix_apply_of_not_adj hna, adjMatrix_apply_of_not_adj hadj]

/-- The real adjacency *rank* `L.rank` of a finite looped graph `L`, defined as the matrix rank
over `ℝ` of `L.adjMatrix ℝ`. -/
noncomputable def rank [Fintype V] (L : LoopedGraph V) : ℕ :=
  (L.adjMatrix ℝ).rank

/-- Definitional expansion of `LoopedGraph.rank`. -/
theorem rank_def [Fintype V] (L : LoopedGraph V) :
    L.rank = (L.adjMatrix ℝ).rank := by
  unfold rank
  rfl

/-- `L.rank` equals the matrix rank of `L.adjMatrix ℚ` over `ℚ`. -/
theorem rank_eq_rank_adjMatrix_rat [Fintype V] (L : LoopedGraph V) :
    L.rank = (L.adjMatrix ℚ).rank := by
  rw [rank_def, ← L.map_adjMatrix_ringHom (Rat.castHom ℝ), Matrix.rank_map]

/-- The rank of a finite looped graph is at most its number of vertices. -/
theorem rank_le_card [Fintype V] (L : LoopedGraph V) : L.rank ≤ Fintype.card V := by
  rw [rank_def]
  exact Matrix.rank_le_card_width _

/-- Any looped graph on an empty vertex type has rank `0`. -/
@[simp]
theorem rank_isEmpty [Fintype V] [IsEmpty V] (L : LoopedGraph V) : L.rank = 0 :=
  Nat.eq_zero_of_le_zero (L.rank_le_card.trans_eq Fintype.card_eq_zero)

/-- Rank monotonicity under induced looped-graph embeddings: `f : H ↪l G` implies
`H.rank ≤ G.rank`. -/
theorem Embedding.rank_le [Fintype W] [Fintype V] {H : LoopedGraph W} {G : LoopedGraph V}
    (f : H ↪l G) : H.rank ≤ G.rank := by
  rw [H.rank_def, G.rank_def, ← adjMatrix_submatrix_embedding ℝ f]
  exact Matrix.rank_submatrix_le (G.adjMatrix ℝ) f f

/-- Isomorphic finite looped graphs have equal rank. -/
theorem Iso.rank_eq [Fintype W] [Fintype V] {H : LoopedGraph W} {G : LoopedGraph V}
    (e : H ≃l G) : H.rank = G.rank :=
  le_antisymm e.toEmbedding.rank_le e.symm.toEmbedding.rank_le

/-- Passing to an induced looped subgraph `L.induce s` does not increase rank. -/
theorem induce_rank_le [Fintype V] (L : LoopedGraph V) (s : Set V) [Fintype s] :
    (L.induce s).rank ≤ L.rank :=
  (Embedding.induce L s).rank_le

/-- Over `ℝ`, a finite looped graph has rank at least `p` iff some `p × p` minor of
`L.adjMatrix ℝ` is nonzero. -/
theorem le_rank_iff_exists_det_submatrix_ne_zero [Fintype V] (L : LoopedGraph V) {p : ℕ} :
    p ≤ L.rank ↔
      ∃ (r : Fin p ↪ V) (c : Fin p ↪ V), ((L.adjMatrix ℝ).submatrix r c).det ≠ 0 := by
  rw [L.rank_def, Matrix.le_rank_iff_exists_det_submatrix_ne_zero]

/-- Over `ℝ`, a finite looped graph has rank at most `p` iff every `(p + 1) × (p + 1)` minor of
`L.adjMatrix ℝ` vanishes. -/
theorem rank_le_iff_forall_det_submatrix_eq_zero [Fintype V] (L : LoopedGraph V) {p : ℕ} :
    L.rank ≤ p ↔
      ∀ (r : Fin (p + 1) ↪ V) (c : Fin (p + 1) ↪ V), ((L.adjMatrix ℝ).submatrix r c).det = 0 := by
  rw [L.rank_def, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]

/-- A finite looped graph has rank `0` if and only if its underlying simple graph is edgeless and
its loop set is empty. -/
theorem rank_eq_zero_iff [Fintype V] (L : LoopedGraph V) :
    L.rank = 0 ↔ L.toSimpleGraph = ⊥ ∧ L.loopSet = ∅ := by
  constructor
  · intro hr
    have h0 : ∀ i j : V, L.adjMatrix ℝ i j = 0 := by
      by_contra! hne
      rcases hne with ⟨i, j, hij⟩
      have h1 : 1 ≤ L.rank := by
        rw [L.le_rank_iff_exists_det_submatrix_ne_zero]
        let r : Fin 1 ↪ V := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
        let c : Fin 1 ↪ V := ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩
        have hr0 : r 0 = i := rfl
        have hc0 : c 0 = j := rfl
        refine ⟨r, c, ?_⟩
        simpa [hr0, hc0] using hij
      omega
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [_root_.SimpleGraph.bot_adj, iff_false]
      intro hadj
      have h := h0 i j
      rw [adjMatrix_apply_of_adj hadj.1] at h
      norm_num at h
    · ext i
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hi
      have h := h0 i i
      rw [adjMatrix_apply_of_adj hi] at h
      norm_num at h
  · rintro ⟨hbot, hempty⟩
    have hM : L.adjMatrix ℝ = 0 := by
      ext i j
      by_cases hadj : L.Adj i j
      · exfalso
        by_cases hij : i = j
        · subst hij
          have : i ∈ L.loopSet := hadj
          rw [hempty] at this
          exact this
        · have : L.toSimpleGraph.Adj i j := ⟨hadj, hij⟩
          rw [hbot] at this
          exact this
      · rw [adjMatrix_apply_of_not_adj hadj, Matrix.zero_apply]
    rw [L.rank_def, hM, Matrix.rank_zero]

/-- If `L.adjMatrix ℝ` factors through a finite index type `α` as `A * B`, then
`L.rank ≤ Fintype.card α`. -/
theorem rank_le_of_adjMatrix_eq_mul [Fintype V] {α : Type*} [Fintype α]
    (L : LoopedGraph V) (A : Matrix V α ℝ) (B : Matrix α V ℝ) (h : L.adjMatrix ℝ = A * B) :
    L.rank ≤ Fintype.card α := by
  rw [L.rank_def, h]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

/-- Collapsing loopless twin classes onto a template `T` preserves rank: if `φ : V → W` is
surjective, preserves and reflects off-diagonal edges and self-loops, and maps no two distinct
vertices to a looped vertex of `T`, then `L.rank = T.rank`. -/
theorem rank_eq_of_twinCollapse [Fintype V] [Fintype W] {L : LoopedGraph V}
    {T : LoopedGraph W} (φ : V → W) (hsurj : Function.Surjective φ)
    (hadj : ∀ u v : V, L.toSimpleGraph.Adj u v ↔ T.toSimpleGraph.Adj (φ u) (φ v))
    (hloop : ∀ u : V, u ∈ L.loopSet ↔ φ u ∈ T.loopSet)
    (hnoloop : ∀ u v : V, u ≠ v → φ u = φ v → φ u ∉ T.loopSet) :
    L.rank = T.rank := by
  have hrel : ∀ u v : V, L.Adj u v ↔ T.Adj (φ u) (φ v) := by
    intro u v
    by_cases huv : u = v
    · subst huv; exact hloop u
    · by_cases hφ : φ u = φ v
      · have hL : ¬ L.Adj u v := fun h ↦ by
          have hT := (hadj u v).mp ⟨h, huv⟩
          rw [hφ] at hT
          exact T.toSimpleGraph.loopless.irrefl (φ v) hT
        have hT : ¬ T.Adj (φ u) (φ v) := fun h ↦
          hnoloop u v huv hφ (by rwa [← hφ] at h)
        exact iff_of_false hL hT
      · constructor
        · intro h; exact ((hadj u v).mp ⟨h, huv⟩).1
        · intro h; exact ((hadj u v).mpr ⟨h, hφ⟩).1
  refine le_antisymm ?_ ?_
  · rw [L.rank_def, T.rank_def]
    have hsub : L.adjMatrix ℝ = (T.adjMatrix ℝ).submatrix φ φ := by
      ext u v
      rw [Matrix.submatrix_apply]
      by_cases h : L.Adj u v
      · rw [adjMatrix_apply_of_adj h, adjMatrix_apply_of_adj ((hrel u v).mp h)]
      · have h' : ¬ T.Adj (φ u) (φ v) := fun ht ↦ h ((hrel u v).mpr ht)
        rw [adjMatrix_apply_of_not_adj h, adjMatrix_apply_of_not_adj h']
    rw [hsub]
    exact Matrix.rank_submatrix_le (T.adjMatrix ℝ) φ φ
  · choose ψ hψ using hsurj
    have hinj : Function.Injective ψ := fun w₁ w₂ heq ↦ by
      simpa [hψ] using congrArg φ heq
    let f : T ↪l L := {
      toEmbedding := ⟨ψ, hinj⟩
      map_rel_iff' := by
        intro a b
        change L.Adj (ψ a) (ψ b) ↔ T.Adj a b
        rw [hrel (ψ a) (ψ b), hψ, hψ]
    }
    exact f.rank_le

private lemma rank_fromBlocks_zero_diag {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix α β ℝ) :
    (Matrix.fromBlocks (0 : Matrix α α ℝ) B Bᵀ (0 : Matrix β β ℝ)).rank = 2 * B.rank := by
  classical
  let A : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks 0 B Bᵀ 0
  let e : (α ⊕ β → ℝ) ≃ₗ[ℝ] (α → ℝ) × (β → ℝ) := {
    toFun := fun f ↦ (fun a ↦ f (.inl a), fun b ↦ f (.inr b))
    invFun := fun p ↦ Sum.elim p.1 p.2
    left_inv := fun f ↦ by ext (a | b) <;> rfl
    right_inv := fun ⟨_, _⟩ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  }
  let pEquiv :
      ↥(Submodule.prod (LinearMap.range B.mulVecLin) (LinearMap.range Bᵀ.mulVecLin)) ≃ₗ[ℝ]
        ↥(LinearMap.range B.mulVecLin) × ↥(LinearMap.range Bᵀ.mulVecLin) := {
    toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
    invFun := fun y ↦ ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  }
  have hrange : LinearMap.range (e.toLinearMap ∘ₗ A.mulVecLin) =
      Submodule.prod (LinearMap.range B.mulVecLin) (LinearMap.range Bᵀ.mulVecLin) := by
    ext ⟨y₁, y₂⟩
    simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Matrix.mulVecLin_apply, Submodule.mem_prod]
    constructor
    · rintro ⟨x, hx⟩
      have hx₁ : B *ᵥ (fun b ↦ x (.inr b)) = y₁ := by
        ext a
        have h := congrFun (congrArg Prod.fst hx) a
        simpa [e, A, Matrix.mulVec, dotProduct] using h
      have hx₂ : Bᵀ *ᵥ (fun a ↦ x (.inl a)) = y₂ := by
        ext b
        have h := congrFun (congrArg Prod.snd hx) b
        simpa [e, A, Matrix.mulVec, dotProduct] using h
      exact ⟨⟨_, hx₁⟩, ⟨_, hx₂⟩⟩
    · rintro ⟨⟨x₂, rfl⟩, ⟨x₁, rfl⟩⟩
      refine ⟨Sum.elim x₁ x₂, ?_⟩
      ext
      · simp [e, A, Matrix.mulVec, dotProduct]
      · simp [e, A, Matrix.mulVec, dotProduct]
  have h1 : A.rank = Module.finrank ℝ (LinearMap.range (e.toLinearMap ∘ₗ A.mulVecLin)) := by
    rw [Matrix.rank, LinearMap.range_comp]
    exact (LinearEquiv.finrank_map_eq e (LinearMap.range A.mulVecLin)).symm
  rw [h1, hrange, pEquiv.finrank_eq, Module.finrank_prod]
  simp only [Matrix.rank]
  rw [← Matrix.rank, ← Matrix.rank, Matrix.rank_transpose, two_mul]

end RankAPI

end LoopedGraph

section SimpleRank

variable {V : Type*}

/-- No finite simple (loopless) graph has rank `1`. -/
theorem rank_toLoopedGraph_ne_one [Fintype V] (G : SimpleGraph V) : (toLoopedGraph G).rank ≠ 1 := by
  by_cases hbot : G = ⊥
  · have h0 : (toLoopedGraph G).rank = 0 :=
      ((toLoopedGraph G).rank_eq_zero_iff).mpr (by simp [hbot])
    omega
  · have hadj : ∃ u v : V, G.Adj u v := by
      by_contra! hall
      exact hbot (by ext u v; simp [hall u v])
    rcases hadj with ⟨u, v, huv⟩
    have hge : 2 ≤ (toLoopedGraph G).rank := by
      rw [(toLoopedGraph G).le_rank_iff_exists_det_submatrix_ne_zero]
      let r : Fin 2 ↪ V := ⟨![u, v], fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [huv.ne, huv.ne.symm]⟩
      have hr0 : r 0 = u := rfl
      have hr1 : r 1 = v := rfl
      refine ⟨r, r, ?_⟩
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, hr0, hr1]
      have h00 : (toLoopedGraph G).adjMatrix ℝ u u = 0 :=
        LoopedGraph.adjMatrix_apply_of_not_adj (by simp)
      have h11 : (toLoopedGraph G).adjMatrix ℝ v v = 0 :=
        LoopedGraph.adjMatrix_apply_of_not_adj (by simp)
      have h01 : (toLoopedGraph G).adjMatrix ℝ u v = 1 :=
        LoopedGraph.adjMatrix_apply_of_adj (by simp [huv])
      have h10 : (toLoopedGraph G).adjMatrix ℝ v u = 1 :=
        LoopedGraph.adjMatrix_apply_of_adj (by simp [huv.symm])
      rw [h00, h11, h01, h10]
      norm_num
    omega

/-- Every bipartite simple graph (with an explicit bipartition `s`, `t`) has even adjacency rank.
-/
theorem even_rank_toLoopedGraph_of_isBipartiteWith [Fintype V] {G : SimpleGraph V} {s t : Set V}
    (h : G.IsBipartiteWith s t) : Even (toLoopedGraph G).rank := by
  classical
  let e : V ≃ s ⊕ (sᶜ : Set V) := (Equiv.Set.sumCompl s).symm
  let B : Matrix s (sᶜ : Set V) ℝ := Matrix.of fun u w ↦ if G.Adj u.1 w.1 then 1 else 0
  have hl : ∀ x : s, e.symm (.inl x) = x.1 := fun _ ↦ rfl
  have hr : ∀ y : (sᶜ : Set V), e.symm (.inr y) = y.1 := fun _ ↦ rfl
  have hA : ((toLoopedGraph G).adjMatrix ℝ).reindex e e =
      Matrix.fromBlocks (0 : Matrix s s ℝ) B Bᵀ (0 : Matrix (sᶜ : Set V) (sᶜ : Set V) ℝ) := by
    ext (u | u) (v | v) <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hl, hr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply]
    · have hna : ¬ (toLoopedGraph G).Adj u.1 v.1 := fun hadj ↦ by
        have hg : G.Adj u.1 v.1 := (toLoopedGraph_adj G _ _).mp hadj
        rcases h.mem_of_adj hg with ⟨_, hvt⟩ | ⟨hut, _⟩
        · exact Set.disjoint_right.mp h.disjoint hvt v.2
        · exact Set.disjoint_right.mp h.disjoint hut u.2
      exact LoopedGraph.adjMatrix_apply_of_not_adj hna
    · by_cases hadj : G.Adj u.1 v.1
      · rw [LoopedGraph.adjMatrix_apply_of_adj ((toLoopedGraph_adj G _ _).mpr hadj)]
        simp [B, hadj]
      · rw [LoopedGraph.adjMatrix_apply_of_not_adj (mt (toLoopedGraph_adj G _ _).mp hadj)]
        simp [B, hadj]
    · by_cases hadj : G.Adj u.1 v.1
      · rw [LoopedGraph.adjMatrix_apply_of_adj ((toLoopedGraph_adj G _ _).mpr hadj)]
        simp [B, hadj, G.adj_comm v.1 u.1]
      · rw [LoopedGraph.adjMatrix_apply_of_not_adj (mt (toLoopedGraph_adj G _ _).mp hadj)]
        simp [B, hadj, G.adj_comm v.1 u.1]
    · have hna : ¬ (toLoopedGraph G).Adj u.1 v.1 := fun hadj ↦ by
        have hg : G.Adj u.1 v.1 := (toLoopedGraph_adj G _ _).mp hadj
        rcases h.mem_of_adj hg with ⟨hus, _⟩ | ⟨_, hvs⟩
        · exact u.2 hus
        · exact v.2 hvs
      exact LoopedGraph.adjMatrix_apply_of_not_adj hna
  rw [(toLoopedGraph G).rank_def, ← Matrix.rank_reindex e e ((toLoopedGraph G).adjMatrix ℝ), hA,
    LoopedGraph.rank_fromBlocks_zero_diag]
  exact even_two_mul _

/-- Every bipartite simple graph has even adjacency rank; in particular, no bipartite simple graph
has rank `3`. -/
theorem even_rank_toLoopedGraph_of_isBipartite [Fintype V] {G : SimpleGraph V}
    (h : G.IsBipartite) : Even (toLoopedGraph G).rank := by
  obtain ⟨s, t, hst⟩ := (_root_.SimpleGraph.isBipartite_iff_exists_isBipartiteWith).mp h
  exact even_rank_toLoopedGraph_of_isBipartiteWith hst

end SimpleRank

namespace LoopedGraph

section RankOneAndTwo

variable {V : Type*}

private lemma rank_withLoops_univ_top_fin {n : ℕ} (hn : 1 ≤ n) :
    (withLoops (⊤ : SimpleGraph (Fin n)) Set.univ).rank = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [rank_def]
  have hA : (withLoops (⊤ : SimpleGraph (Fin n)) Set.univ).adjMatrix ℝ =
      Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ)) := by
    ext i j
    have hadj : (withLoops (⊤ : SimpleGraph (Fin n)) Set.univ).Adj i j := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [withLoops_adj, hij]
    rw [adjMatrix_apply_of_adj hadj, Matrix.vecMulVec_apply]
    simp
  refine le_antisymm ?_ ?_
  · rw [hA]
    exact Matrix.rank_vecMulVec_le _ _
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
    simp

/-- **Rank 1 connected looped graph characterization** (Abd Aziz–Akbari–Ang–Li–Lim): a finite
connected looped graph `L` has rank `1` if and only if `L ≃l \widehat{K_n}` where `n = |V|`. -/
theorem rank_eq_one_iff_of_connected [Fintype V] {L : LoopedGraph V}
    (hL : L.toSimpleGraph.Connected) :
    L.rank = 1 ↔ Nonempty (L ≃l withLoops (⊤ : SimpleGraph (Fin (Fintype.card V))) Set.univ) := by
  classical
  constructor
  · intro hr
    have hcard : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hL.nonempty
    have hlt2 : ∀ (r : Fin 2 ↪ V) (c : Fin 2 ↪ V), ((L.adjMatrix ℝ).submatrix r c).det = 0 :=
      (L.rank_le_iff_forall_det_submatrix_eq_zero).mp (hr ▸ le_rfl)
    have hloops : L.loopSet = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      by_cases h1 : Fintype.card V = 1
      · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.le
        by_contra hv
        have hbot : L.toSimpleGraph = ⊥ := by
          ext a b; exact ⟨fun h ↦ h.ne (Subsingleton.elim a b), False.elim⟩
        have hempty : L.loopSet = ∅ := by
          ext x
          rw [Subsingleton.elim x v]
          simp [hv]
        have hr0 : L.rank = 0 := (L.rank_eq_zero_iff).mpr ⟨hbot, hempty⟩
        omega
      · have h2 : 1 < Fintype.card V := lt_of_le_of_ne hcard (Ne.symm h1)
        obtain ⟨w, hw⟩ := @exists_ne V (Fintype.one_lt_card_iff_nontrivial.mp h2) v
        obtain ⟨p, _⟩ := hL.exists_walk_length_eq_dist v w
        have hadj_ex : ∃ u : V, L.toSimpleGraph.Adj v u := by
          rcases p with _ | @⟨_, u, _, huv, _⟩
          · exact absurd rfl hw
          · exact ⟨u, huv⟩
        obtain ⟨u, huv⟩ := hadj_ex
        let r : Fin 2 ↪ V := ⟨![v, u], fun a b h ↦ by
          fin_cases a <;> fin_cases b <;> simp_all [huv.ne, huv.ne.symm]⟩
        have hdet := hlt2 r r
        rw [Matrix.det_fin_two] at hdet
        have hr0 : r 0 = v := rfl
        have hr1 : r 1 = u := rfl
        simp only [Matrix.submatrix_apply, hr0, hr1] at hdet
        have hvu : L.adjMatrix ℝ v u = 1 := adjMatrix_apply_of_adj huv.1
        have huv' : L.adjMatrix ℝ u v = 1 := adjMatrix_apply_of_adj (L.adj_symm huv.1)
        rw [hvu, huv'] at hdet
        by_cases hv : v ∈ L.loopSet
        · exact hv
        · exfalso
          have hvv : L.adjMatrix ℝ v v = 0 := adjMatrix_apply_of_not_adj hv
          rw [hvv] at hdet
          norm_num at hdet
    have hgraph : L.toSimpleGraph = ⊤ := by
      ext u v
      simp only [_root_.SimpleGraph.top_adj]
      constructor
      · exact _root_.SimpleGraph.Adj.ne
      · intro huv
        let r : Fin 2 ↪ V := ⟨![u, v], fun a b h ↦ by
          fin_cases a <;> fin_cases b <;> simp_all [huv.symm]⟩
        have hdet := hlt2 r r
        rw [Matrix.det_fin_two] at hdet
        have hr0 : r 0 = u := rfl
        have hr1 : r 1 = v := rfl
        simp only [Matrix.submatrix_apply, hr0, hr1] at hdet
        have hu : L.adjMatrix ℝ u u = 1 :=
          adjMatrix_apply_of_adj ((L.mem_loopSet u).mp (hloops ▸ Set.mem_univ u))
        have hv : L.adjMatrix ℝ v v = 1 :=
          adjMatrix_apply_of_adj ((L.mem_loopSet v).mp (hloops ▸ Set.mem_univ v))
        rw [hu, hv] at hdet
        by_contra hnadj
        have hnL : ¬ L.Adj u v := fun h ↦ hnadj ⟨h, huv⟩
        have hnL' : ¬ L.Adj v u := fun h ↦ hnL (L.adj_symm h)
        rw [adjMatrix_apply_of_not_adj hnL, adjMatrix_apply_of_not_adj hnL'] at hdet
        norm_num at hdet
    let e : L.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) := {
      toEquiv := Fintype.equivFin V
      map_rel_iff' := by
        intro a b
        rw [hgraph]
        simp [_root_.SimpleGraph.top_adj, (Fintype.equivFin V).injective.eq_iff]
    }
    rw [← L.toSimpleGraph_withLoops_loopSet]
    exact ⟨Iso.ofSimpleGraphIso e (fun _ ↦ by rw [hloops]; simp)⟩
  · rintro ⟨e⟩
    have hcard : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hL.nonempty
    rw [e.rank_eq, rank_withLoops_univ_top_fin hcard]

private lemma three_le_rank_of_loop_not_adj [Fintype V] {L : LoopedGraph V}
    (hL : L.toSimpleGraph.Connected) {s w : V} (hs : s ∈ L.loopSet) (hne : s ≠ w)
    (hnadj : ¬ L.toSimpleGraph.Adj s w) :
    3 ≤ L.rank := by
  classical
  obtain ⟨p, _⟩ := hL.exists_walk_length_eq_dist s w
  rcases p with _ | @⟨_, v₁, _, hs1, p₁⟩
  · exact absurd rfl hne
  rcases p₁ with _ | @⟨_, v₂, _, h12, q⟩
  · exact absurd hs1 hnadj
  have hsv₂ : s ≠ v₂ := by
    intro heq
    subst heq
    have hle : L.toSimpleGraph.dist s w ≤ q.length := by
      have hed := q.edist_le
      rw [← (hL s w).coe_dist_eq_edist] at hed
      exact Nat.cast_le.mp hed
    simp_all [_root_.SimpleGraph.Walk.length_cons]
    omega
  have hnsv₂ : ¬ L.toSimpleGraph.Adj s v₂ := by
    intro hadj
    have hle : L.toSimpleGraph.dist s w ≤ (_root_.SimpleGraph.Walk.cons hadj q).length := by
      have hed := (_root_.SimpleGraph.Walk.cons hadj q).edist_le
      rw [← (hL s w).coe_dist_eq_edist] at hed
      exact Nat.cast_le.mp hed
    simp_all [_root_.SimpleGraph.Walk.length_cons]
    omega
  let r : Fin 3 ↪ V := ⟨![s, v₁, v₂], fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [hs1.ne, hs1.ne.symm, hsv₂.symm, h12.ne,
      h12.ne.symm]⟩
  rw [L.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨r, r, ?_⟩
  rw [Matrix.det_fin_three]
  have hr0 : r 0 = s := rfl
  have hr1 : r 1 = v₁ := rfl
  have hr2 : r 2 = v₂ := rfl
  simp only [Matrix.submatrix_apply, hr0, hr1, hr2]
  have hss : L.adjMatrix ℝ s s = 1 := adjMatrix_apply_of_adj hs
  have hs1' : L.adjMatrix ℝ s v₁ = 1 := adjMatrix_apply_of_adj hs1.1
  have h1s' : L.adjMatrix ℝ v₁ s = 1 := adjMatrix_apply_of_adj (L.adj_symm hs1.1)
  have hs2' : L.adjMatrix ℝ s v₂ = 0 :=
    adjMatrix_apply_of_not_adj (fun h ↦ hnsv₂ ⟨h, hsv₂⟩)
  have h2s' : L.adjMatrix ℝ v₂ s = 0 :=
    adjMatrix_apply_of_not_adj (fun h ↦ hnsv₂ ⟨L.adj_symm h, hsv₂⟩)
  have h12' : L.adjMatrix ℝ v₁ v₂ = 1 := adjMatrix_apply_of_adj h12.1
  have h21' : L.adjMatrix ℝ v₂ v₁ = 1 := adjMatrix_apply_of_adj (L.adj_symm h12.1)
  rw [hss, hs1', h1s', hs2', h2s', h12', h21']
  by_cases hv₁ : v₁ ∈ L.loopSet <;> by_cases hv₂ : v₂ ∈ L.loopSet
  · rw [adjMatrix_apply_of_adj hv₁, adjMatrix_apply_of_adj hv₂]; norm_num
  · rw [adjMatrix_apply_of_adj hv₁, adjMatrix_apply_of_not_adj hv₂]; norm_num
  · rw [adjMatrix_apply_of_not_adj hv₁, adjMatrix_apply_of_adj hv₂]; norm_num
  · rw [adjMatrix_apply_of_not_adj hv₁, adjMatrix_apply_of_not_adj hv₂]; norm_num

private lemma rank_fullTop_join_looplessBot {σ τ : ℕ} (hσ : 1 ≤ σ) (hτ : 1 ≤ τ) :
    ((withLoops (⊤ : SimpleGraph (Fin σ)) Set.univ).join
      (toLoopedGraph (⊥ : SimpleGraph (Fin τ)))).rank = 2 := by
  let L₂ := (withLoops (⊤ : SimpleGraph (Fin σ)) Set.univ).join
    (toLoopedGraph (⊥ : SimpleGraph (Fin τ)))
  rw [L₂.rank_def]
  let A : Matrix (Fin σ ⊕ Fin τ) (Fin 2) ℝ := Matrix.of fun x k ↦
    match x with
    | .inl _ => if k = 0 then 1 else 0
    | .inr _ => if k = 0 then 0 else 1
  let B : Matrix (Fin 2) (Fin σ ⊕ Fin τ) ℝ := Matrix.of fun k y ↦
    match y with
    | .inl _ => 1
    | .inr _ => if k = 0 then 1 else 0
  have hAB : L₂.adjMatrix ℝ = A * B := by
    ext (u | w) (v | z)
    · have hadj : L₂.Adj (.inl u) (.inl v) := by
        by_cases huv : u = v
        · subst huv; simp [L₂]
        · simp [L₂, withLoops_adj, huv]
      rw [adjMatrix_apply_of_adj hadj]
      simp [A, B, Matrix.mul_apply]
    · rw [adjMatrix_apply_of_adj (by simp [L₂])]
      simp [A, B, Matrix.mul_apply]
    · rw [adjMatrix_apply_of_adj (by simp [L₂])]
      simp [A, B, Matrix.mul_apply]
    · have hnadj : ¬ L₂.Adj (.inr w) (.inr z) := by simp [L₂]
      rw [adjMatrix_apply_of_not_adj hnadj]
      simp [A, B, Matrix.mul_apply]
  refine le_antisymm ?_ ?_
  · rw [hAB]
    exact (Matrix.rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let i₀ : Fin σ := ⟨0, hσ⟩
    let j₀ : Fin τ := ⟨0, hτ⟩
    let r : Fin 2 ↪ Fin σ ⊕ Fin τ := ⟨![.inl i₀, .inr j₀], fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp_all⟩
    refine ⟨r, r, ?_⟩
    rw [Matrix.det_fin_two]
    have hr0 : r 0 = .inl i₀ := rfl
    have hr1 : r 1 = .inr j₀ := rfl
    simp only [Matrix.submatrix_apply, hr0, hr1]
    have h00 : L₂.adjMatrix ℝ (.inl i₀) (.inl i₀) = 1 :=
      adjMatrix_apply_of_adj (by simp [L₂])
    have h01 : L₂.adjMatrix ℝ (.inl i₀) (.inr j₀) = 1 :=
      adjMatrix_apply_of_adj (by simp [L₂])
    have h10 : L₂.adjMatrix ℝ (.inr j₀) (.inl i₀) = 1 :=
      adjMatrix_apply_of_adj (by simp [L₂])
    have h11 : L₂.adjMatrix ℝ (.inr j₀) (.inr j₀) = 0 :=
      adjMatrix_apply_of_not_adj (by simp [L₂])
    rw [h00, h01, h10, h11]
    norm_num

/-- **Rank 2 connected looped graph characterization** (Abd Aziz–Akbari–Ang–Li–Lim): a finite
connected looped graph `L` with nonempty loop set `L.loopSet.Nonempty` has rank `2` if and only
if `L ≃l \widehat{K_\sigma} \vee (n - \sigma) K_1` for some `1 ≤ \sigma ≤ n - 1`, where
`n = |V|`. -/
theorem rank_eq_two_iff_of_connected_of_loopSet_nonempty [Fintype V] {L : LoopedGraph V}
    (hL : L.toSimpleGraph.Connected) (hS : L.loopSet.Nonempty) :
    L.rank = 2 ↔
      ∃ σ : ℕ, 1 ≤ σ ∧ σ ≤ Fintype.card V - 1 ∧
        Nonempty (L ≃l (withLoops (⊤ : SimpleGraph (Fin σ)) Set.univ).join
          (toLoopedGraph (⊥ : SimpleGraph (Fin (Fintype.card V - σ))))) := by
  classical
  constructor
  · intro hr
    have hclique : ∀ u ∈ L.loopSet, ∀ v ∈ L.loopSet, u ≠ v → L.toSimpleGraph.Adj u v := by
      intro u hu v _ huv
      by_contra hnadj
      have h3 := three_le_rank_of_loop_not_adj hL hu huv hnadj
      omega
    have hjoin : ∀ u ∈ L.loopSet, ∀ w : V, w ∉ L.loopSet → L.toSimpleGraph.Adj u w := by
      intro u hu w hw
      have hne : u ≠ w := fun heq ↦ hw (heq ▸ hu)
      by_contra hnadj
      have h3 := three_le_rank_of_loop_not_adj hL hu hne hnadj
      omega
    have hindep : ∀ x : V, x ∉ L.loopSet → ∀ y : V, y ∉ L.loopSet →
        ¬ L.toSimpleGraph.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨s, hs⟩ := hS
      have hsx := hjoin s hs x hx
      have hsy := hjoin s hs y hy
      let r : Fin 3 ↪ V := ⟨![s, x, y], fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [hsx.ne, hsx.ne.symm, hsy.ne, hsy.ne.symm,
          hxy.ne, hxy.ne.symm]⟩
      have h3 : 3 ≤ L.rank := by
        rw [L.le_rank_iff_exists_det_submatrix_ne_zero]
        refine ⟨r, r, ?_⟩
        rw [Matrix.det_fin_three]
        have hr0 : r 0 = s := rfl
        have hr1 : r 1 = x := rfl
        have hr2 : r 2 = y := rfl
        simp only [Matrix.submatrix_apply, hr0, hr1, hr2]
        rw [adjMatrix_apply_of_adj hs, adjMatrix_apply_of_adj hsx.1, adjMatrix_apply_of_adj hsy.1,
          adjMatrix_apply_of_adj (L.adj_symm hsx.1), adjMatrix_apply_of_not_adj hx,
          adjMatrix_apply_of_adj hxy.1, adjMatrix_apply_of_adj (L.adj_symm hsy.1),
          adjMatrix_apply_of_adj (L.adj_symm hxy.1), adjMatrix_apply_of_not_adj hy]
        norm_num
      omega
    have hnot_univ : L.loopSet ≠ Set.univ := by
      intro huniv
      have htop : L.toSimpleGraph = ⊤ := by
        ext u v
        simp only [_root_.SimpleGraph.top_adj]
        exact ⟨_root_.SimpleGraph.Adj.ne,
          hclique u (huniv ▸ Set.mem_univ u) v (huniv ▸ Set.mem_univ v)⟩
      let e : L.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) := {
        toEquiv := Fintype.equivFin V
        map_rel_iff' := by
          intro a b
          rw [htop]
          simp [_root_.SimpleGraph.top_adj, (Fintype.equivFin V).injective.eq_iff]
      }
      have hiso :
          Nonempty (L ≃l withLoops (⊤ : SimpleGraph (Fin (Fintype.card V))) Set.univ) := by
        rw [← L.toSimpleGraph_withLoops_loopSet]
        exact ⟨Iso.ofSimpleGraphIso e (fun _ ↦ by rw [huniv]; simp)⟩
      have hr1 : L.rank = 1 := (rank_eq_one_iff_of_connected hL).mpr hiso
      omega
    have hcomp_ne : ∃ w : V, w ∉ L.loopSet := by
      by_contra! hall
      exact hnot_univ (Set.eq_univ_iff_forall.mpr hall)
    let S_sub := {v : V // v ∈ L.loopSet}
    let T_sub := {v : V // v ∉ L.loopSet}
    let σ := Fintype.card S_sub
    let τ := Fintype.card T_sub
    have hτeq : τ = Fintype.card V - σ := Fintype.card_subtype_compl (p := (· ∈ L.loopSet))
    have hσpos : 1 ≤ σ := by
      obtain ⟨s, hs⟩ := hS
      exact @Fintype.card_pos S_sub _ ⟨⟨s, hs⟩⟩
    have hτpos : 1 ≤ τ := by
      obtain ⟨w, hw⟩ := hcomp_ne
      exact @Fintype.card_pos T_sub _ ⟨⟨w, hw⟩⟩
    have hσle : σ ≤ Fintype.card V - 1 := by omega
    let eS : S_sub ≃ Fin σ := Fintype.equivFin S_sub
    let eT : T_sub ≃ Fin (Fintype.card V - σ) := (Fintype.equivFin T_sub).trans (finCongr hτeq)
    let fV : V → Fin σ ⊕ Fin (Fintype.card V - σ) := fun v ↦
      if hv : v ∈ L.loopSet then .inl (eS ⟨v, hv⟩) else .inr (eT ⟨v, hv⟩)
    have hfV_pos : ∀ {v : V} (hv : v ∈ L.loopSet), fV v = .inl (eS ⟨v, hv⟩) := fun hv ↦
      dite_eq_left_of_eq_true (eq_true hv)
    have hfV_neg : ∀ {v : V} (hv : v ∉ L.loopSet), fV v = .inr (eT ⟨v, hv⟩) := fun hv ↦
      dite_eq_right_of_eq_false (eq_false hv)
    let eV : V ≃ Fin σ ⊕ Fin (Fintype.card V - σ) := {
      toFun := fV
      invFun := Sum.elim (fun i ↦ (eS.symm i).1) (fun j ↦ (eT.symm j).1)
      left_inv := fun v ↦ by
        by_cases hv : v ∈ L.loopSet
        · rw [hfV_pos hv]; simp
        · rw [hfV_neg hv]; simp
      right_inv := by
        rintro (i | j)
        · have hi : (eS.symm i).1 ∈ L.loopSet := (eS.symm i).2
          simp only [Sum.elim_inl]
          rw [hfV_pos hi]
          simp
        · have hj : (eT.symm j).1 ∉ L.loopSet := (eT.symm j).2
          simp only [Sum.elim_inr]
          rw [hfV_neg hj]
          simp
    }
    refine ⟨σ, hσpos, hσle, ⟨{
      toEquiv := eV
      map_rel_iff' := by
        intro a b
        change ((withLoops (⊤ : SimpleGraph (Fin σ)) Set.univ).join
            (toLoopedGraph (⊥ : SimpleGraph (Fin (Fintype.card V - σ))))).Adj
            (fV a) (fV b) ↔ L.Adj a b
        by_cases ha : a ∈ L.loopSet <;> by_cases hb : b ∈ L.loopSet
        · rw [hfV_pos ha, hfV_pos hb]
          by_cases hab : a = b
          · subst hab; simp [(L.mem_loopSet a).mp ha]
          · have hne : eS ⟨a, ha⟩ ≠ eS ⟨b, hb⟩ := fun heq ↦
              hab (congrArg Subtype.val (eS.injective heq))
            have hL_adj : L.Adj a b := (hclique a ha b hb hab).1
            simp [withLoops_adj, hne, hL_adj]
        · rw [hfV_pos ha, hfV_neg hb]
          simp [(hjoin a ha b hb).1]
        · rw [hfV_neg ha, hfV_pos hb]
          simp [L.adj_symm (hjoin b hb a ha).1]
        · rw [hfV_neg ha, hfV_neg hb]
          by_cases hab : a = b
          · subst hab
            have hna : ¬ L.Adj a a := ha
            simp [hna]
          · have hna : ¬ L.Adj a b := fun h ↦ hindep a ha b hb ⟨h, hab⟩
            simp [hna]
    }⟩⟩
  · rintro ⟨σ, hσ, hσle, ⟨e⟩⟩
    have hτ : 1 ≤ Fintype.card V - σ := by omega
    rw [e.rank_eq, rank_fullTop_join_looplessBot hσ hτ]

end RankOneAndTwo

section Witnesses

private lemma cycleGraph_four_adj_iff (i j : Fin 4) :
    (_root_.SimpleGraph.cycleGraph 4).Adj i j ↔
      (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val := by
  fin_cases i <;> fin_cases j <;> decide

/-- `withLoops (⊤ : SimpleGraph (Fin 2)) Set.univ` has rank `1`. -/
theorem rank_withLoops_univ_top_fin_two :
    (withLoops (⊤ : SimpleGraph (Fin 2)) Set.univ).rank = 1 :=
  rank_withLoops_univ_top_fin (by decide)

/-- `toLoopedGraph (⊤ : SimpleGraph (Fin 2))` has rank `2`. Deleting self-loops from
`\widehat{K_2}` strictly increases the rank from `1` to `2`. -/
theorem rank_toLoopedGraph_top_fin_two :
    (toLoopedGraph (⊤ : SimpleGraph (Fin 2))).rank = 2 := by
  have hle : (toLoopedGraph (⊤ : SimpleGraph (Fin 2))).rank ≤ 2 :=
    (rank_le_card _).trans (by simp)
  have hge : 2 ≤ (toLoopedGraph (⊤ : SimpleGraph (Fin 2))).rank := by
    rw [le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨Function.Embedding.refl _, Function.Embedding.refl _, ?_⟩
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Function.Embedding.refl_apply]
    have h00 : (toLoopedGraph (⊤ : SimpleGraph (Fin 2))).adjMatrix ℝ 0 0 = 0 :=
      adjMatrix_apply_of_not_adj (by simp)
    have h11 : (toLoopedGraph (⊤ : SimpleGraph (Fin 2))).adjMatrix ℝ 1 1 = 0 :=
      adjMatrix_apply_of_not_adj (by simp)
    have h01 : (toLoopedGraph (⊤ : SimpleGraph (Fin 2))).adjMatrix ℝ 0 1 = 1 :=
      adjMatrix_apply_of_adj (by simp)
    have h10 : (toLoopedGraph (⊤ : SimpleGraph (Fin 2))).adjMatrix ℝ 1 0 = 1 :=
      adjMatrix_apply_of_adj (by simp)
    rw [h00, h11, h01, h10]
    norm_num
  omega

/-- `toLoopedGraph (_root_.SimpleGraph.cycleGraph 4)` has rank `2`. -/
theorem rank_toLoopedGraph_cycleGraph_four :
    (toLoopedGraph (_root_.SimpleGraph.cycleGraph 4)).rank = 2 := by
  classical
  rw [(toLoopedGraph (_root_.SimpleGraph.cycleGraph 4)).rank_eq_rank_adjMatrix_rat]
  let L : Matrix (Fin 4) (Fin 2) ℚ := Matrix.of fun i k ↦
    if (i.val % 2 = 0 ∧ k = 0) ∨ (i.val % 2 = 1 ∧ k = 1) then 1 else 0
  let R : Matrix (Fin 2) (Fin 4) ℚ := Matrix.of fun k j ↦
    if (k = 0 ∧ j.val % 2 = 1) ∨ (k = 1 ∧ j.val % 2 = 0) then 1 else 0
  have hLR : (toLoopedGraph (_root_.SimpleGraph.cycleGraph 4)).adjMatrix ℚ = L * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, L, R, cycleGraph_four_adj_iff]
  refine le_antisymm ?_ ?_
  · rw [hLR]
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let r : Fin 2 ↪ Fin 4 := ⟨![0, 1], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    have hr0 : r 0 = 0 := rfl
    have hr1 : r 1 = 1 := rfl
    refine ⟨r, r, ?_⟩
    rw [Matrix.det_fin_two]
    simp [Matrix.submatrix_apply, hr0, hr1, adjMatrix_toLoopedGraph,
      _root_.SimpleGraph.adjMatrix_apply, cycleGraph_four_adj_iff]

/-- `toLoopedGraph (_root_.SimpleGraph.pathGraph 4)` has rank `4`. Since `pathGraph 4` is a
spanning non-induced subgraph of `cycleGraph 4` of rank `2`, rank monotonicity fails for
non-induced subgraphs. -/
theorem rank_toLoopedGraph_pathGraph_four :
    (toLoopedGraph (_root_.SimpleGraph.pathGraph 4)).rank = 4 := by
  classical
  refine le_antisymm ((rank_le_card _).trans (by simp)) ?_
  rw [(toLoopedGraph (_root_.SimpleGraph.pathGraph 4)).rank_eq_rank_adjMatrix_rat,
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨Function.Embedding.refl _, Function.Embedding.refl _, ?_⟩
  rw [show (⇑(Function.Embedding.refl (Fin 4))) = id from rfl, Matrix.submatrix_id_id,
    adjMatrix_toLoopedGraph, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove,
    _root_.SimpleGraph.adjMatrix_apply, _root_.SimpleGraph.pathGraph_adj]

/-- `withLoops (_root_.SimpleGraph.cycleGraph 4) {0}` is a connected triangle-free looped graph of
rank `3`. -/
theorem rank_withLoops_singleton_cycleGraph_four :
    (withLoops (_root_.SimpleGraph.cycleGraph 4) ({0} : Set (Fin 4))).rank = 3 := by
  classical
  rw [(withLoops (_root_.SimpleGraph.cycleGraph 4) ({0} : Set (Fin 4))).rank_eq_rank_adjMatrix_rat]
  let L : Matrix (Fin 4) (Fin 3) ℚ := Matrix.of fun i k ↦
    match i, k with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 1 => 1 | _, _ => 0
  let R : Matrix (Fin 3) (Fin 4) ℚ := Matrix.of fun k j ↦
    match k, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 3 => 1
    | 1, 0 => 1 | 1, 2 => 1
    | 2, 1 => 1 | 2, 3 => 1
    | _, _ => 0
  have hLR :
      (withLoops (_root_.SimpleGraph.cycleGraph 4) ({0} : Set (Fin 4))).adjMatrix ℚ = L * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adjMatrix_withLoops, _root_.SimpleGraph.adjMatrix_apply,
        Matrix.mul_apply, Fin.sum_univ_three, L, R, cycleGraph_four_adj_iff]
  refine le_antisymm ?_ ?_
  · rw [hLR]
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let r : Fin 3 ↪ Fin 4 := ⟨Fin.castSucc, Fin.castSucc_injective 3⟩
    refine ⟨r, r, ?_⟩
    rw [Matrix.det_fin_three]
    simp [Matrix.submatrix_apply, r, adjMatrix_withLoops, _root_.SimpleGraph.adjMatrix_apply,
      cycleGraph_four_adj_iff]

end Witnesses

end LoopedGraph

end PaperLib.SimpleGraph
