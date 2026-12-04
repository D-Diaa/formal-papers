module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound

/-!
# Symmetric and Asymmetric Bipartite Ramsey Numbers

This module develops reusable combinatorics infrastructure for bipartite complements in complete
bipartite host graphs, symmetric and asymmetric multicolor and two-color bipartite Ramsey numbers
valued in `ℕ∞`, threshold and duality characterizations, chromatic and partite-sum impossibility
obstructions, $K_{2, 2}$-free neighborhood extraction in bipartite complements, and exact small
bipartite Ramsey evaluations.

## Main declarations

- `PaperLib.SimpleGraph.bipartiteCompl`,
  `PaperLib.SimpleGraph.isEdgeRamsey₂_completeBipartiteGraph_iff`,
  `PaperLib.SimpleGraph.isEdgeRamsey₂_completeBipartiteGraph_of_zarankiewicz_add_lt`: the bipartite
  complement `completeBipartiteGraph V W \ G`, its degree-sum and edge-cardinality identities, the
  two-color Ramsey bridge, and the Zarankiewicz sum criterion.
- `PaperLib.SimpleGraph.bipartiteRamseyNumber`, `PaperLib.SimpleGraph.bipartiteRamseyNumber₂`,
  `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber`,
  `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂`:
  multicolor and two-color symmetric and asymmetric bipartite Ramsey numbers in `ℕ∞` over nonempty
  complete bipartite host graphs (`1 ≤ b`, `1 ≤ n`).
- `PaperLib.SimpleGraph.completeBipartiteGraph_isContained_mono`,
  `PaperLib.SimpleGraph.isEdgeRamsey_completeBipartiteGraph_comm`,
  `PaperLib.SimpleGraph.isEdgeRamsey₂_completeBipartiteGraph_comm`,
  `PaperLib.SimpleGraph.bipartiteRamseyNumber_le_coe_iff`,
  `PaperLib.SimpleGraph.bipartiteRamseyNumber₂_le_coe_iff`,
  `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber_le_coe_iff`,
  `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂_le_coe_iff`,
  `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber_le_coe_comm`,
  `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂_le_coe_comm`: host monotonicity, part-swap
  symmetry, threshold and exact-value equivalences, antitonicity in `m`, target functoriality,
  diagonal bridge, and left-right Galois duality.
- `PaperLib.SimpleGraph.not_isBipartite_not_isContained_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber_eq_top_of_not_isBipartite`,
  `PaperLib.SimpleGraph.bipartiteRamseyNumber_eq_top_of_not_isBipartite`,
  `PaperLib.SimpleGraph.free_completeBipartiteGraph_of_card_lt_min`,
  `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂_completeBipartiteGraph_eq_top_of_le`:
  chromatic
  non-bipartite impossibility and the Bi–Chartrand–Zhang partite-sum obstruction.
- `PaperLib.SimpleGraph.completeBipartiteGraph_isContained_bipartiteCompl_of_forall_not_adj`,
  `PaperLib.SimpleGraph.free_completeBipartiteGraph_two_two_iff_card_common_inr_le_one`,
  `PaperLib.SimpleGraph.free_completeBipartiteGraph_two_two_iff_card_common_inl_le_one`,
  `PaperLib.SimpleGraph.completeBipartiteGraph_isContained_bipartiteCompl_of_free_two_two_inl`,
  `PaperLib.SimpleGraph.completeBipartiteGraph_isContained_bipartiteCompl_of_free_two_two_inr`,
  `PaperLib.SimpleGraph.card_edgeFinset_le_card_add_of_free_completeBipartiteGraph_two`,
  `PaperLib.SimpleGraph.zarankiewicz_two_le_add_choose_two`: non-adjacent block extraction in
  `bipartiteCompl G`, common-neighbor $K_{2, 2}$-freeness criteria, high-degree $K_{2, 2}$-free
  neighborhood lemmas, and the linear pair-covering Zarankiewicz bound.
- `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂_zero_one_one`,
  `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂_one_one`,
  `PaperLib.SimpleGraph.bipartiteRamseyNumber₂_one_one`,
  `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂_two_two_eq_top_of_le_two`,
  `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂_three_two_two`,
  `PaperLib.SimpleGraph.bipartiteRamseyNumber₂_two_two`: exact evaluations for $K_{1, 1}$ and $K_{2,
  2}$.

## References

- L. W. Beineke and A. J. Schwenk, *On a bipartite form of the Ramsey problem*, Congr. Numer.
  **XV** (1975), 17–22.
- Z. Bi, G. Chartrand, and P. Zhang, *Another view of bipartite Ramsey numbers*, Discuss. Math.
  Graph Theory **38** (2018), 587–605.
-/

public section

open Finset

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

universe u

/-! ### 1. Bipartite Complements and the Two-Color Edge-Ramsey Bridge -/

section BipartiteCompl

/-- The bipartite complement of `G` on `V ⊕ W`, retaining cross-edges of
`completeBipartiteGraph V W` absent from `G`. -/
def bipartiteCompl {V W : Type*} (G : SimpleGraph (V ⊕ W)) : SimpleGraph (V ⊕ W) :=
  completeBipartiteGraph V W \ G

/-- Definitional unfolding of `PaperLib.SimpleGraph.bipartiteCompl`. -/
lemma bipartiteCompl_def {V W : Type*} (G : SimpleGraph (V ⊕ W)) :
    bipartiteCompl G = completeBipartiteGraph V W \ G := by rfl

/-- Adjacency in `PaperLib.SimpleGraph.bipartiteCompl G` holds iff the endpoints lie in opposite
parts and
are non-adjacent in `G`. -/
@[simp, grind =]
lemma bipartiteCompl_adj {V W : Type*} (G : SimpleGraph (V ⊕ W)) (x y : V ⊕ W) :
    (bipartiteCompl G).Adj x y ↔ (completeBipartiteGraph V W).Adj x y ∧ ¬ G.Adj x y := by rfl

/-- Cross-part left-to-right adjacency in `PaperLib.SimpleGraph.bipartiteCompl G`. -/
lemma bipartiteCompl_adj_inl_inr {V W : Type*} (G : SimpleGraph (V ⊕ W)) (v : V) (w : W) :
    (bipartiteCompl G).Adj (Sum.inl v) (Sum.inr w) ↔ ¬ G.Adj (Sum.inl v) (Sum.inr w) := by simp

/-- Cross-part right-to-left adjacency in `PaperLib.SimpleGraph.bipartiteCompl G`. -/
lemma bipartiteCompl_adj_inr_inl {V W : Type*} (G : SimpleGraph (V ⊕ W)) (w : W) (v : V) :
    (bipartiteCompl G).Adj (Sum.inr w) (Sum.inl v) ↔ ¬ G.Adj (Sum.inr w) (Sum.inl v) := by simp

/-- No two vertices in the left part `V` are adjacent in `PaperLib.SimpleGraph.bipartiteCompl G`. -/
lemma bipartiteCompl_adj_inl_inl {V W : Type*} (G : SimpleGraph (V ⊕ W)) (v₁ v₂ : V) :
    ¬ (bipartiteCompl G).Adj (Sum.inl v₁) (Sum.inl v₂) := by simp

/-- No two vertices in the right part `W` are adjacent in `PaperLib.SimpleGraph.bipartiteCompl
G`. -/
lemma bipartiteCompl_adj_inr_inr {V W : Type*} (G : SimpleGraph (V ⊕ W)) (w₁ w₂ : W) :
    ¬ (bipartiteCompl G).Adj (Sum.inr w₁) (Sum.inr w₂) := by simp

/-- Decidability of adjacency in `PaperLib.SimpleGraph.bipartiteCompl G` from `[DecidableRel
G.Adj]`. -/
instance instDecidableRelBipartiteComplAdj {V W : Type*} (G : SimpleGraph (V ⊕ W))
    [DecidableRel G.Adj] : DecidableRel (bipartiteCompl G).Adj
  | .inl v, .inr w =>
    decidable_of_iff' (¬ G.Adj (.inl v) (.inr w)) (bipartiteCompl_adj_inl_inr G v w)
  | .inr w, .inl v =>
    decidable_of_iff' (¬ G.Adj (.inr w) (.inl v)) (bipartiteCompl_adj_inr_inl G w v)
  | .inl v₁, .inl v₂ => isFalse (bipartiteCompl_adj_inl_inl G v₁ v₂)
  | .inr w₁, .inr w₂ => isFalse (bipartiteCompl_adj_inr_inr G w₁ w₂)

/-- Every bipartite complement `bipartiteCompl G` is a subgraph of `completeBipartiteGraph V W`. -/
theorem bipartiteCompl_le {V W : Type*} (G : SimpleGraph (V ⊕ W)) :
    bipartiteCompl G ≤ completeBipartiteGraph V W := sdiff_le

/-- A graph `G` on `V ⊕ W` is edge-disjoint from its bipartite complement `bipartiteCompl G`. -/
theorem disjoint_bipartiteCompl {V W : Type*} (G : SimpleGraph (V ⊕ W)) :
    Disjoint G (bipartiteCompl G) := disjoint_sdiff_self_right

/-- For `G ≤ completeBipartiteGraph V W`, `G ⊔ bipartiteCompl G = completeBipartiteGraph V W`. -/
theorem sup_bipartiteCompl {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    (hG : G ≤ completeBipartiteGraph V W) : G ⊔ bipartiteCompl G = completeBipartiteGraph V W :=
  sup_sdiff_cancel_right hG

/-- Involution of `PaperLib.SimpleGraph.bipartiteCompl` on subgraphs of `completeBipartiteGraph V
W`. -/
@[simp]
theorem bipartiteCompl_bipartiteCompl {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    (hG : G ≤ completeBipartiteGraph V W) : bipartiteCompl (bipartiteCompl G) = G := by
  ext x y; simp only [bipartiteCompl_adj, not_and, not_not]
  exact ⟨fun ⟨hx, h⟩ ↦ h hx, fun h ↦ ⟨hG h, fun _ ↦ h⟩⟩

private lemma degree_inl_eq_card_filter {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V W) (v : V) :
    G.degree (Sum.inl v) = #(Finset.univ.filter fun w : W ↦ G.Adj (Sum.inl v) (Sum.inr w)) := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  have hnb : G.neighborFinset (Sum.inl v) =
      (Finset.univ.filter fun w : W ↦ G.Adj (Sum.inl v) (Sum.inr w)).map
        ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x with
    | inl _ =>
      simp only [mem_neighborFinset, mem_map, reduceCtorEq, and_false, exists_false, iff_false]
      intro hadj; have hc := hG hadj; simp [completeBipartiteGraph_adj] at hc
    | inr _ => simp
  rw [hnb, Finset.card_map]

private lemma degree_inr_eq_card_filter {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V W) (w : W) :
    G.degree (Sum.inr w) = #(Finset.univ.filter fun v : V ↦ G.Adj (Sum.inl v) (Sum.inr w)) := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  have hnb : G.neighborFinset (Sum.inr w) =
      (Finset.univ.filter fun v : V ↦ G.Adj (Sum.inl v) (Sum.inr w)).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; cases x with
    | inl _ => simp [adj_comm]
    | inr _ =>
      simp only [mem_neighborFinset, mem_map, reduceCtorEq, and_false, exists_false, iff_false]
      intro hadj; have hc := hG hadj; simp [completeBipartiteGraph_adj] at hc
  rw [hnb, Finset.card_map]

/-- Left degree-sum identity `G.degree (.inl v) + (bipartiteCompl G).degree (.inl v) = card W`. -/
theorem degree_add_degree_bipartiteCompl_inl {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] [DecidableRel (bipartiteCompl G).Adj]
    (hG : G ≤ completeBipartiteGraph V W) (v : V) :
    G.degree (Sum.inl v) + (bipartiteCompl G).degree (Sum.inl v) = Fintype.card W := by
  classical
  rw [degree_inl_eq_card_filter hG v, degree_inl_eq_card_filter (bipartiteCompl_le G) v]
  simp only [bipartiteCompl_adj_inl_inr]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- Right degree-sum identity `G.degree (.inr w) + (bipartiteCompl G).degree (.inr w) = card V`. -/
theorem degree_add_degree_bipartiteCompl_inr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] [DecidableRel (bipartiteCompl G).Adj]
    (hG : G ≤ completeBipartiteGraph V W) (w : W) :
    G.degree (Sum.inr w) + (bipartiteCompl G).degree (Sum.inr w) = Fintype.card V := by
  classical
  rw [degree_inr_eq_card_filter hG w, degree_inr_eq_card_filter (bipartiteCompl_le G) w]
  simp only [bipartiteCompl_adj_inl_inr]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- Edge-cardinality identity `#G.edgeFinset + #(bipartiteCompl G).edgeFinset = |V| * |W|`. -/
theorem card_edgeFinset_add_card_edgeFinset_bipartiteCompl {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] [DecidableRel (bipartiteCompl G).Adj]
    (hG : G ≤ completeBipartiteGraph V W) :
    #G.edgeFinset + #(bipartiteCompl G).edgeFinset = Fintype.card V * Fintype.card W := by
  rw [← sum_degree_inl_eq_card_edgeFinset hG,
    ← sum_degree_inl_eq_card_edgeFinset (bipartiteCompl_le G), ← Finset.sum_add_distrib]
  simp [degree_add_degree_bipartiteCompl_inl hG]

/-- In any `Fin 2`-edge-labeling of `completeBipartiteGraph V W`, `C.labelGraph 1` is the bipartite
complement of `C.labelGraph 0`. -/
theorem EdgeLabeling.labelGraph_one_eq_bipartiteCompl {V W : Type*}
    (C : (completeBipartiteGraph V W).EdgeLabeling (Fin 2)) :
    C.labelGraph 1 = bipartiteCompl (C.labelGraph 0) := by
  ext x y; simp only [EdgeLabeling.labelGraph_adj, bipartiteCompl_adj, not_exists]
  refine ⟨fun ⟨hxy, h1⟩ ↦ ⟨hxy, fun _ h0 ↦ one_ne_zero (h1.symm.trans h0)⟩,
    fun ⟨hxy, h0⟩ ↦ ⟨hxy, ?_⟩⟩
  have hne : C ⟨s(x, y), hxy⟩ ≠ 0 := h0 hxy; omega

/-- Two-color edge-Ramsey bridge on `completeBipartiteGraph V W` via subgraphs and
`bipartiteCompl`. -/
theorem isEdgeRamsey₂_completeBipartiteGraph_iff {V W W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    (completeBipartiteGraph V W).IsEdgeRamsey₂ H₀ H₁ ↔
      ∀ G ≤ completeBipartiteGraph V W, H₀ ⊑ G ∨ H₁ ⊑ bipartiteCompl G := by
  rw [isEdgeRamsey₂_iff]; refine ⟨fun h G hG ↦ ?_, fun h C ↦ ?_⟩
  · classical
    let C : (completeBipartiteGraph V W).EdgeLabeling (Fin 2) :=
      EdgeLabeling.mk (fun x y _ ↦ if G.Adj x y then 0 else 1) (fun x y _ ↦ by simp [adj_comm])
    have h0 : C.labelGraph 0 = G := by
      ext x y; simp only [EdgeLabeling.labelGraph_adj]
      refine ⟨fun ⟨hxy, hc⟩ ↦ ?_, fun hadj ↦ ⟨hG hadj, ?_⟩⟩
      · have hget : C.get x y hxy = 0 := hc
        change (if G.Adj x y then (0 : Fin 2) else 1) = 0 at hget
        by_contra hg; simp [hg] at hget
      · change (if G.Adj x y then (0 : Fin 2) else 1) = 0; simp [hadj]
    have h1 : C.labelGraph 1 = bipartiteCompl G := by
      rw [EdgeLabeling.labelGraph_one_eq_bipartiteCompl, h0]
    simpa only [h0, h1] using h C
  · rw [EdgeLabeling.labelGraph_one_eq_bipartiteCompl]; exact h (C.labelGraph 0) C.labelGraph_le

/-- Zarankiewicz sum criterion: if `zarankiewicz m n s₀ t₀ + zarankiewicz m n s₁ t₁ < m * n`, then
`completeBipartiteGraph (Fin m) (Fin n)` arrows `(K_{s₀, t₀}, K_{s₁, t₁})`. -/
theorem isEdgeRamsey₂_completeBipartiteGraph_of_zarankiewicz_add_lt {m n s₀ t₀ s₁ t₁ : ℕ}
    (hz : zarankiewicz m n s₀ t₀ + zarankiewicz m n s₁ t₁ < m * n) :
    (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin s₀) (Fin t₀)) (completeBipartiteGraph (Fin s₁) (Fin t₁)) := by
  rw [isEdgeRamsey₂_completeBipartiteGraph_iff]; intro G hG; classical
  by_contra hnot; rcases not_or.mp hnot with ⟨hfree₀, hfree₁⟩
  have he₀ := (zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin s₀) (Fintype.card_fin t₀) (zarankiewicz m n s₀ t₀)).mp le_rfl hG hfree₀
  have he₁ := (zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin s₁) (Fintype.card_fin t₁) (zarankiewicz m n s₁ t₁)).mp le_rfl
    (bipartiteCompl_le G) hfree₁
  have hsum := card_edgeFinset_add_card_edgeFinset_bipartiteCompl hG
  simp only [Fintype.card_fin] at hsum; omega

end BipartiteCompl

/-! ### 2. Symmetric and Asymmetric Bipartite Ramsey Numbers -/

section Defs

/-- Multicolor symmetric bipartite Ramsey number `BR(H)` in `ℕ∞` over `1 ≤ b`. -/
noncomputable def bipartiteRamseyNumber {κ : Type*} {W : κ → Type*}
    (H : ∀ i, SimpleGraph (W i)) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {b : ℕ | 1 ≤ b ∧ (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey H})

/-- Definitional unfolding of `PaperLib.SimpleGraph.bipartiteRamseyNumber`. -/
lemma bipartiteRamseyNumber_def {κ : Type*} {W : κ → Type*} (H : ∀ i, SimpleGraph (W i)) :
    bipartiteRamseyNumber H = sInf ((Nat.cast : ℕ → ℕ∞) ''
      {b : ℕ | 1 ≤ b ∧ (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey H}) := by rfl

/-- Two-color symmetric bipartite Ramsey number `BR(H₀, H₁)` in `ℕ∞` over `1 ≤ b`. -/
noncomputable def bipartiteRamseyNumber₂ {W₀ W₁ : Type*} (H₀ : SimpleGraph W₀)
    (H₁ : SimpleGraph W₁) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {b : ℕ | 1 ≤ b ∧ (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁})

/-- Definitional unfolding of `PaperLib.SimpleGraph.bipartiteRamseyNumber₂`. -/
lemma bipartiteRamseyNumber₂_def {W₀ W₁ : Type*} (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    bipartiteRamseyNumber₂ H₀ H₁ = sInf ((Nat.cast : ℕ → ℕ∞) ''
      {b : ℕ | 1 ≤ b ∧ (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁}) := by rfl

/-- Multicolor asymmetric `m`-bipartite Ramsey number `BR_m(H)` in `ℕ∞` over `1 ≤ n`. -/
noncomputable def asymmetricBipartiteRamseyNumber {κ : Type*} {W : κ → Type*} (m : ℕ)
    (H : ∀ i, SimpleGraph (W i)) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {n : ℕ | 1 ≤ n ∧ (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey H})

/-- Definitional unfolding of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber`. -/
lemma asymmetricBipartiteRamseyNumber_def {κ : Type*} {W : κ → Type*} (m : ℕ)
    (H : ∀ i, SimpleGraph (W i)) :
    asymmetricBipartiteRamseyNumber m H = sInf ((Nat.cast : ℕ → ℕ∞) ''
      {n : ℕ | 1 ≤ n ∧ (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey H}) := by rfl

/-- Two-color asymmetric `m`-bipartite Ramsey number `BR_m(H₀, H₁)` in `ℕ∞` over `1 ≤ n`. -/
noncomputable def asymmetricBipartiteRamseyNumber₂ {W₀ W₁ : Type*} (m : ℕ)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {n : ℕ | 1 ≤ n ∧ (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey₂ H₀ H₁})

/-- Definitional unfolding of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂`. -/
lemma asymmetricBipartiteRamseyNumber₂_def {W₀ W₁ : Type*} (m : ℕ)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    asymmetricBipartiteRamseyNumber₂ m H₀ H₁ = sInf ((Nat.cast : ℕ → ℕ∞) ''
      {n : ℕ | 1 ≤ n ∧ (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey₂ H₀ H₁}) := by rfl

end Defs

/-! ### 3. Threshold Characterizations, Functoriality, Symmetry, and Host Duality -/

section BasicProperties

private lemma one_le_of_one_le_cast {n : ℕ} (h : (1 : ℕ∞) ≤ (n : ℕ∞)) : 1 ≤ n := by
  cases n with | zero => simp at h | succ k => exact Nat.succ_pos k

private lemma one_le_sInf_pos (P : ℕ → Prop) :
    1 ≤ sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 1 ≤ k ∧ P k}) := by
  refine le_sInf ?_; rintro _ ⟨k, ⟨hk, _⟩, rfl⟩; exact Nat.one_le_cast.mpr hk

private lemma sInf_pos_le_coe_iff {P : ℕ → Prop} (hmono : ∀ ⦃a b⦄, a ≤ b → P a → P b) {n : ℕ}
    (hn : 1 ≤ n) : sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 1 ≤ k ∧ P k}) ≤ (n : ℕ∞) ↔ P n := by
  refine ⟨fun hle ↦ ?_, fun hP ↦ sInf_le ⟨n, ⟨hn, hP⟩, rfl⟩⟩
  have hlt := lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  rw [sInf_lt_iff] at hlt; obtain ⟨_, ⟨k, ⟨_, hk⟩, rfl⟩, hlt'⟩ := hlt
  exact hmono (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt')) hk

private lemma sInf_pos_eq_top_iff {P : ℕ → Prop} (hmono : ∀ ⦃a b⦄, a ≤ b → P a → P b) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 1 ≤ k ∧ P k}) = ⊤ ↔ ∀ n, 1 ≤ n → ¬ P n := by
  refine ⟨fun htop n hn hP ↦ not_lt_of_ge (htop ▸ (sInf_pos_le_coe_iff hmono hn).mpr hP)
    (WithTop.coe_lt_top n), fun h ↦ ?_⟩
  by_contra hne; have h1 := one_le_sInf_pos P
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne; rw [← hn] at h1
  have hn1 := one_le_of_one_le_cast h1
  exact h n hn1 ((sInf_pos_le_coe_iff hmono hn1).mp hn.symm.le)

private lemma sInf_pos_eq_coe_iff {P : ℕ → Prop} (hmono : ∀ ⦃a b⦄, a ≤ b → P a → P b) {n : ℕ}
    (hn : 1 ≤ n) : sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 1 ≤ k ∧ P k}) = (n : ℕ∞) ↔
      P n ∧ ∀ n', 1 ≤ n' → n' < n → ¬ P n' := by
  refine ⟨fun h ↦ ⟨(sInf_pos_le_coe_iff hmono hn).mp h.le, fun n' hn' hlt hP' ↦
    not_le_of_gt (h ▸ Nat.cast_lt.mpr hlt) ((sInf_pos_le_coe_iff hmono hn').mpr hP')⟩,
    fun ⟨hP, hlt⟩ ↦ le_antisymm ((sInf_pos_le_coe_iff hmono hn).mpr hP) ?_⟩
  by_contra! hlt'; have hne := (lt_trans hlt' (WithTop.coe_lt_top n)).ne_top
  have h1 := one_le_sInf_pos P; obtain ⟨n', hn'⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← hn'] at hlt' h1; have hn'1 := one_le_of_one_le_cast h1
  exact hlt n' hn'1 (Nat.cast_lt.mp hlt') ((sInf_pos_le_coe_iff hmono hn'1).mp hn'.symm.le)

private lemma sInf_pos_eq_coe_iff_of_two_le {P : ℕ → Prop} (hmono : ∀ ⦃a b⦄, a ≤ b → P a → P b)
    {n : ℕ} (hn : 2 ≤ n) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 1 ≤ k ∧ P k}) = (n : ℕ∞) ↔ P n ∧ ¬ P (n - 1) := by
  rw [sInf_pos_eq_coe_iff hmono (by omega)]
  exact and_congr_right' ⟨fun h ↦ h (n - 1) (by omega) (by omega),
    fun h n' _ hlt hP' ↦ h (hmono (by omega) hP')⟩

private lemma sInf_pos_eq_one_iff {P : ℕ → Prop} (hmono : ∀ ⦃a b⦄, a ≤ b → P a → P b) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 1 ≤ k ∧ P k}) = 1 ↔ P 1 :=
  ⟨fun h ↦ (sInf_pos_le_coe_iff hmono le_rfl).mp (by simpa using h.le),
    fun h ↦ le_antisymm (by simpa using (sInf_pos_le_coe_iff hmono le_rfl).mpr h)
      (one_le_sInf_pos P)⟩

/-- Monotonicity of `completeBipartiteGraph (Fin m) (Fin n)` under graph containment. -/
theorem completeBipartiteGraph_isContained_mono {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    completeBipartiteGraph (Fin m) (Fin n) ⊑ completeBipartiteGraph (Fin m') (Fin n') := by
  refine ⟨⟨⟨Sum.map (Fin.castLEEmb hm) (Fin.castLEEmb hn), fun {x y} hxy ↦ ?_⟩,
    Sum.map_injective.mpr ⟨(Fin.castLEEmb hm).injective, (Fin.castLEEmb hn).injective⟩⟩⟩
  cases x <;> cases y <;> simp_all [completeBipartiteGraph_adj]

private lemma mono_diag {κ : Type*} {W : κ → Type*} (H : ∀ i, SimpleGraph (W i)) :
    ∀ ⦃a b⦄, a ≤ b → (completeBipartiteGraph (Fin a) (Fin a)).IsEdgeRamsey H →
      (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey H :=
  fun _ _ hab hR ↦ (completeBipartiteGraph_isContained_mono hab hab).isEdgeRamsey hR

private lemma mono_diag₂ {W₀ W₁ : Type*} (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    ∀ ⦃a b⦄, a ≤ b → (completeBipartiteGraph (Fin a) (Fin a)).IsEdgeRamsey₂ H₀ H₁ →
      (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁ :=
  fun _ _ hab hR ↦ (completeBipartiteGraph_isContained_mono hab hab).isEdgeRamsey₂ hR

private lemma mono_asym {κ : Type*} {W : κ → Type*} (m : ℕ) (H : ∀ i, SimpleGraph (W i)) :
    ∀ ⦃a b⦄, a ≤ b → (completeBipartiteGraph (Fin m) (Fin a)).IsEdgeRamsey H →
      (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey H :=
  fun _ _ hab hR ↦ (completeBipartiteGraph_isContained_mono le_rfl hab).isEdgeRamsey hR

private lemma mono_asym₂ {W₀ W₁ : Type*} (m : ℕ) (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    ∀ ⦃a b⦄, a ≤ b → (completeBipartiteGraph (Fin m) (Fin a)).IsEdgeRamsey₂ H₀ H₁ →
      (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂ H₀ H₁ :=
  fun _ _ hab hR ↦ (completeBipartiteGraph_isContained_mono le_rfl hab).isEdgeRamsey₂ hR

/-- Symmetry of multicolor edge-Ramsey arrowing under swapping host parts `V` and `W`. -/
theorem isEdgeRamsey_completeBipartiteGraph_comm {V W κ : Type*} {U : κ → Type*}
    {H : ∀ i, SimpleGraph (U i)} :
    (completeBipartiteGraph V W).IsEdgeRamsey H ↔ (completeBipartiteGraph W V).IsEdgeRamsey H :=
  (completeBipartiteGraphSwapIso V W).isEdgeRamsey_iff

/-- Symmetry of two-color edge-Ramsey arrowing under swapping host parts `V` and `W`. -/
theorem isEdgeRamsey₂_completeBipartiteGraph_comm {V W W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    (completeBipartiteGraph V W).IsEdgeRamsey₂ H₀ H₁ ↔
      (completeBipartiteGraph W V).IsEdgeRamsey₂ H₀ H₁ :=
  (completeBipartiteGraphSwapIso V W).isEdgeRamsey₂_iff

/-- Positivity of `PaperLib.SimpleGraph.bipartiteRamseyNumber`. -/
theorem one_le_bipartiteRamseyNumber {κ : Type*} {W : κ → Type*} (H : ∀ i, SimpleGraph (W i)) :
    1 ≤ bipartiteRamseyNumber H := one_le_sInf_pos _

/-- Positivity of `PaperLib.SimpleGraph.bipartiteRamseyNumber₂`. -/
theorem one_le_bipartiteRamseyNumber₂ {W₀ W₁ : Type*} (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    1 ≤ bipartiteRamseyNumber₂ H₀ H₁ := one_le_sInf_pos _

/-- Positivity of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber`. -/
theorem one_le_asymmetricBipartiteRamseyNumber {κ : Type*} {W : κ → Type*} (m : ℕ)
    (H : ∀ i, SimpleGraph (W i)) : 1 ≤ asymmetricBipartiteRamseyNumber m H := one_le_sInf_pos _

/-- Positivity of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂`. -/
theorem one_le_asymmetricBipartiteRamseyNumber₂ {W₀ W₁ : Type*} (m : ℕ)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    1 ≤ asymmetricBipartiteRamseyNumber₂ m H₀ H₁ := one_le_sInf_pos _

/-- Upper threshold characterization of `PaperLib.SimpleGraph.bipartiteRamseyNumber` (`1 ≤ b`). -/
theorem bipartiteRamseyNumber_le_coe_iff {κ : Type*} {W : κ → Type*} {b : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hb : 1 ≤ b) :
    bipartiteRamseyNumber H ≤ (b : ℕ∞) ↔ (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey H :=
  sInf_pos_le_coe_iff (mono_diag H) hb

/-- Upper threshold characterization of `PaperLib.SimpleGraph.bipartiteRamseyNumber₂` (`1 ≤ b`). -/
theorem bipartiteRamseyNumber₂_le_coe_iff {W₀ W₁ : Type*} {b : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hb : 1 ≤ b) :
    bipartiteRamseyNumber₂ H₀ H₁ ≤ (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁ :=
  sInf_pos_le_coe_iff (mono_diag₂ H₀ H₁) hb

/-- Upper threshold characterization of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber` (`1 ≤
n`). -/
theorem asymmetricBipartiteRamseyNumber_le_coe_iff {κ : Type*} {W : κ → Type*} {m n : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hn : 1 ≤ n) :
    asymmetricBipartiteRamseyNumber m H ≤ (n : ℕ∞) ↔
      (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey H :=
  sInf_pos_le_coe_iff (mono_asym m H) hn

/-- Upper threshold characterization of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂` (`1
≤ n`). -/
theorem asymmetricBipartiteRamseyNumber₂_le_coe_iff {W₀ W₁ : Type*} {m n : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hn : 1 ≤ n) :
    asymmetricBipartiteRamseyNumber₂ m H₀ H₁ ≤ (n : ℕ∞) ↔
      (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey₂ H₀ H₁ :=
  sInf_pos_le_coe_iff (mono_asym₂ m H₀ H₁) hn

/-- Strict lower-bound characterization of `PaperLib.SimpleGraph.bipartiteRamseyNumber` (`1 ≤
b`). -/
theorem coe_lt_bipartiteRamseyNumber_iff {κ : Type*} {W : κ → Type*} {b : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hb : 1 ≤ b) :
    (b : ℕ∞) < bipartiteRamseyNumber H ↔
      ¬ (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey H := by
  rw [← not_le, bipartiteRamseyNumber_le_coe_iff hb]

/-- Strict lower-bound characterization of `PaperLib.SimpleGraph.bipartiteRamseyNumber₂` (`1 ≤
b`). -/
theorem coe_lt_bipartiteRamseyNumber₂_iff {W₀ W₁ : Type*} {b : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hb : 1 ≤ b) :
    (b : ℕ∞) < bipartiteRamseyNumber₂ H₀ H₁ ↔
      ¬ (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁ := by
  rw [← not_le, bipartiteRamseyNumber₂_le_coe_iff hb]

/-- Strict lower-bound equivalence for `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber` (`1 ≤
n`). -/
theorem coe_lt_asymmetricBipartiteRamseyNumber_iff {κ : Type*} {W : κ → Type*} {m n : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hn : 1 ≤ n) :
    (n : ℕ∞) < asymmetricBipartiteRamseyNumber m H ↔
      ¬ (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey H := by
  rw [← not_le, asymmetricBipartiteRamseyNumber_le_coe_iff hn]

/-- Strict lower-bound equivalence for `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂` (`1 ≤
n`). -/
theorem coe_lt_asymmetricBipartiteRamseyNumber₂_iff {W₀ W₁ : Type*} {m n : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hn : 1 ≤ n) :
    (n : ℕ∞) < asymmetricBipartiteRamseyNumber₂ m H₀ H₁ ↔
      ¬ (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey₂ H₀ H₁ := by
  rw [← not_le, asymmetricBipartiteRamseyNumber₂_le_coe_iff hn]

/-- Divergence characterization of `PaperLib.SimpleGraph.bipartiteRamseyNumber`. -/
@[grind =]
theorem bipartiteRamseyNumber_eq_top_iff {κ : Type*} {W : κ → Type*} {H : ∀ i, SimpleGraph (W i)} :
    bipartiteRamseyNumber H = ⊤ ↔
      ∀ b : ℕ, 1 ≤ b → ¬ (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey H :=
  sInf_pos_eq_top_iff (mono_diag H)

/-- Divergence characterization of `PaperLib.SimpleGraph.bipartiteRamseyNumber₂`. -/
@[grind =]
theorem bipartiteRamseyNumber₂_eq_top_iff {W₀ W₁ : Type*} {H₀ : SimpleGraph W₀}
    {H₁ : SimpleGraph W₁} : bipartiteRamseyNumber₂ H₀ H₁ = ⊤ ↔
      ∀ b : ℕ, 1 ≤ b → ¬ (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁ :=
  sInf_pos_eq_top_iff (mono_diag₂ H₀ H₁)

/-- Divergence characterization of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber`. -/
@[grind =]
theorem asymmetricBipartiteRamseyNumber_eq_top_iff {κ : Type*} {W : κ → Type*} {m : ℕ}
    {H : ∀ i, SimpleGraph (W i)} : asymmetricBipartiteRamseyNumber m H = ⊤ ↔
      ∀ n : ℕ, 1 ≤ n → ¬ (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey H :=
  sInf_pos_eq_top_iff (mono_asym m H)

/-- Divergence characterization of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂`. -/
@[grind =]
theorem asymmetricBipartiteRamseyNumber₂_eq_top_iff {W₀ W₁ : Type*} {m : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    asymmetricBipartiteRamseyNumber₂ m H₀ H₁ = ⊤ ↔
      ∀ n : ℕ, 1 ≤ n → ¬ (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey₂ H₀ H₁ :=
  sInf_pos_eq_top_iff (mono_asym₂ m H₀ H₁)

/-- Finiteness characterization of `PaperLib.SimpleGraph.bipartiteRamseyNumber`. -/
theorem bipartiteRamseyNumber_ne_top_iff {κ : Type*} {W : κ → Type*} {H : ∀ i, SimpleGraph (W i)} :
    bipartiteRamseyNumber H ≠ ⊤ ↔
      ∃ b : ℕ, 1 ≤ b ∧ (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey H := by
  rw [ne_eq, bipartiteRamseyNumber_eq_top_iff]; push Not; rfl

/-- Finiteness characterization of `PaperLib.SimpleGraph.bipartiteRamseyNumber₂`. -/
theorem bipartiteRamseyNumber₂_ne_top_iff {W₀ W₁ : Type*} {H₀ : SimpleGraph W₀}
    {H₁ : SimpleGraph W₁} : bipartiteRamseyNumber₂ H₀ H₁ ≠ ⊤ ↔
      ∃ b : ℕ, 1 ≤ b ∧ (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁ := by
  rw [ne_eq, bipartiteRamseyNumber₂_eq_top_iff]; push Not; rfl

/-- Finiteness characterization of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber`. -/
theorem asymmetricBipartiteRamseyNumber_ne_top_iff {κ : Type*} {W : κ → Type*} {m : ℕ}
    {H : ∀ i, SimpleGraph (W i)} : asymmetricBipartiteRamseyNumber m H ≠ ⊤ ↔
      ∃ n : ℕ, 1 ≤ n ∧ (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey H := by
  rw [ne_eq, asymmetricBipartiteRamseyNumber_eq_top_iff]; push Not; rfl

/-- Finiteness characterization of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂`. -/
theorem asymmetricBipartiteRamseyNumber₂_ne_top_iff {W₀ W₁ : Type*} {m : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} : asymmetricBipartiteRamseyNumber₂ m H₀ H₁ ≠ ⊤ ↔
      ∃ n : ℕ, 1 ≤ n ∧ (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey₂ H₀ H₁ := by
  rw [ne_eq, asymmetricBipartiteRamseyNumber₂_eq_top_iff]; push Not; rfl

/-- Exact finite-value characterization of `PaperLib.SimpleGraph.bipartiteRamseyNumber` (`1 ≤
b`). -/
theorem bipartiteRamseyNumber_eq_coe_iff {κ : Type*} {W : κ → Type*} {b : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hb : 1 ≤ b) : bipartiteRamseyNumber H = (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey H ∧
        ∀ b', 1 ≤ b' → b' < b → ¬ (completeBipartiteGraph (Fin b') (Fin b')).IsEdgeRamsey H :=
  sInf_pos_eq_coe_iff (mono_diag H) hb

/-- Exact finite-value characterization of `PaperLib.SimpleGraph.bipartiteRamseyNumber₂` (`1 ≤
b`). -/
theorem bipartiteRamseyNumber₂_eq_coe_iff {W₀ W₁ : Type*} {b : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hb : 1 ≤ b) :
    bipartiteRamseyNumber₂ H₀ H₁ = (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁ ∧
        ∀ b', 1 ≤ b' → b' < b →
          ¬ (completeBipartiteGraph (Fin b') (Fin b')).IsEdgeRamsey₂ H₀ H₁ :=
  sInf_pos_eq_coe_iff (mono_diag₂ H₀ H₁) hb

/-- Exact finite-value equivalence for `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber` (`1 ≤
n`). -/
theorem asymmetricBipartiteRamseyNumber_eq_coe_iff {κ : Type*} {W : κ → Type*} {m n : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hn : 1 ≤ n) : asymmetricBipartiteRamseyNumber m H = (n : ℕ∞) ↔
      (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey H ∧
        ∀ n', 1 ≤ n' → n' < n → ¬ (completeBipartiteGraph (Fin m) (Fin n')).IsEdgeRamsey H :=
  sInf_pos_eq_coe_iff (mono_asym m H) hn

/-- Exact finite-value equivalence for `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂` (`1 ≤
n`). -/
theorem asymmetricBipartiteRamseyNumber₂_eq_coe_iff {W₀ W₁ : Type*} {m n : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hn : 1 ≤ n) :
    asymmetricBipartiteRamseyNumber₂ m H₀ H₁ = (n : ℕ∞) ↔
      (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey₂ H₀ H₁ ∧
        ∀ n', 1 ≤ n' → n' < n →
          ¬ (completeBipartiteGraph (Fin m) (Fin n')).IsEdgeRamsey₂ H₀ H₁ :=
  sInf_pos_eq_coe_iff (mono_asym₂ m H₀ H₁) hn

/-- Single-predecessor exact-value criterion for `PaperLib.SimpleGraph.bipartiteRamseyNumber` (`2 ≤
b`). -/
theorem bipartiteRamseyNumber_eq_coe_iff_of_two_le {κ : Type*} {W : κ → Type*} {b : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hb : 2 ≤ b) : bipartiteRamseyNumber H = (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey H ∧
        ¬ (completeBipartiteGraph (Fin (b - 1)) (Fin (b - 1))).IsEdgeRamsey H :=
  sInf_pos_eq_coe_iff_of_two_le (mono_diag H) hb

/-- Single-predecessor exact-value criterion for `PaperLib.SimpleGraph.bipartiteRamseyNumber₂` (`2 ≤
b`). -/
theorem bipartiteRamseyNumber₂_eq_coe_iff_of_two_le {W₀ W₁ : Type*} {b : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hb : 2 ≤ b) :
    bipartiteRamseyNumber₂ H₀ H₁ = (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁ ∧
        ¬ (completeBipartiteGraph (Fin (b - 1)) (Fin (b - 1))).IsEdgeRamsey₂ H₀ H₁ :=
  sInf_pos_eq_coe_iff_of_two_le (mono_diag₂ H₀ H₁) hb

/-- Single-predecessor criterion for `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber` (`2 ≤
n`). -/
theorem asymmetricBipartiteRamseyNumber_eq_coe_iff_of_two_le {κ : Type*} {W : κ → Type*} {m n : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hn : 2 ≤ n) : asymmetricBipartiteRamseyNumber m H = (n : ℕ∞) ↔
      (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey H ∧
        ¬ (completeBipartiteGraph (Fin m) (Fin (n - 1))).IsEdgeRamsey H :=
  sInf_pos_eq_coe_iff_of_two_le (mono_asym m H) hn

/-- Single-predecessor criterion for `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂` (`2 ≤
n`). -/
theorem asymmetricBipartiteRamseyNumber₂_eq_coe_iff_of_two_le {W₀ W₁ : Type*} {m n : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hn : 2 ≤ n) :
    asymmetricBipartiteRamseyNumber₂ m H₀ H₁ = (n : ℕ∞) ↔
      (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey₂ H₀ H₁ ∧
        ¬ (completeBipartiteGraph (Fin m) (Fin (n - 1))).IsEdgeRamsey₂ H₀ H₁ :=
  sInf_pos_eq_coe_iff_of_two_le (mono_asym₂ m H₀ H₁) hn

/-- Unit-value characterization of `PaperLib.SimpleGraph.bipartiteRamseyNumber`. -/
@[simp, grind =]
theorem bipartiteRamseyNumber_eq_one_iff {κ : Type*} {W : κ → Type*} {H : ∀ i, SimpleGraph (W i)} :
    bipartiteRamseyNumber H = 1 ↔ (completeBipartiteGraph (Fin 1) (Fin 1)).IsEdgeRamsey H :=
  sInf_pos_eq_one_iff (mono_diag H)

/-- Unit-value characterization of `PaperLib.SimpleGraph.bipartiteRamseyNumber₂`. -/
@[simp, grind =]
theorem bipartiteRamseyNumber₂_eq_one_iff {W₀ W₁ : Type*} {H₀ : SimpleGraph W₀}
    {H₁ : SimpleGraph W₁} : bipartiteRamseyNumber₂ H₀ H₁ = 1 ↔
      (completeBipartiteGraph (Fin 1) (Fin 1)).IsEdgeRamsey₂ H₀ H₁ :=
  sInf_pos_eq_one_iff (mono_diag₂ H₀ H₁)

/-- Unit-value characterization of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber`. -/
@[simp, grind =]
theorem asymmetricBipartiteRamseyNumber_eq_one_iff {κ : Type*} {W : κ → Type*} {m : ℕ}
    {H : ∀ i, SimpleGraph (W i)} : asymmetricBipartiteRamseyNumber m H = 1 ↔
      (completeBipartiteGraph (Fin m) (Fin 1)).IsEdgeRamsey H :=
  sInf_pos_eq_one_iff (mono_asym m H)

/-- Unit-value characterization of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂`. -/
@[simp, grind =]
theorem asymmetricBipartiteRamseyNumber₂_eq_one_iff {W₀ W₁ : Type*} {m : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    asymmetricBipartiteRamseyNumber₂ m H₀ H₁ = 1 ↔
      (completeBipartiteGraph (Fin m) (Fin 1)).IsEdgeRamsey₂ H₀ H₁ :=
  sInf_pos_eq_one_iff (mono_asym₂ m H₀ H₁)

/-- Two-color `Fin 2` specialization of `PaperLib.SimpleGraph.bipartiteRamseyNumber`. -/
theorem bipartiteRamseyNumber_fin_two {W₀ W₁ : Type u} (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    bipartiteRamseyNumber (W := Fin.cases (motive := fun _ ↦ Type u) W₀ (fun _ : Fin 1 ↦ W₁))
      (Fin.cases H₀ (fun _ ↦ H₁)) = bipartiteRamseyNumber₂ H₀ H₁ := by
  simp_rw [bipartiteRamseyNumber_def, bipartiteRamseyNumber₂_def, isEdgeRamsey_fin_two_iff]

/-- Two-color `Fin 2` specialization of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber`. -/
theorem asymmetricBipartiteRamseyNumber_fin_two {W₀ W₁ : Type u} (m : ℕ)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    asymmetricBipartiteRamseyNumber m
      (W := Fin.cases (motive := fun _ ↦ Type u) W₀ (fun _ : Fin 1 ↦ W₁))
      (Fin.cases H₀ (fun _ ↦ H₁)) = asymmetricBipartiteRamseyNumber₂ m H₀ H₁ := by
  simp_rw [asymmetricBipartiteRamseyNumber_def, asymmetricBipartiteRamseyNumber₂_def,
    isEdgeRamsey_fin_two_iff]

/-- Color symmetry of `PaperLib.SimpleGraph.bipartiteRamseyNumber₂`. -/
theorem bipartiteRamseyNumber₂_comm {W₀ W₁ : Type*} (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    bipartiteRamseyNumber₂ H₀ H₁ = bipartiteRamseyNumber₂ H₁ H₀ := by
  have hiff : ∀ b : ℕ, (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁ ↔
      (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₁ H₀ :=
    fun _ ↦ ⟨IsEdgeRamsey₂.symm, IsEdgeRamsey₂.symm⟩
  simp_rw [bipartiteRamseyNumber₂_def, hiff]

/-- Color symmetry of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂`. -/
theorem asymmetricBipartiteRamseyNumber₂_comm {W₀ W₁ : Type*} (m : ℕ)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    asymmetricBipartiteRamseyNumber₂ m H₀ H₁ = asymmetricBipartiteRamseyNumber₂ m H₁ H₀ := by
  have hiff : ∀ n : ℕ, (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey₂ H₀ H₁ ↔
      (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey₂ H₁ H₀ :=
    fun _ ↦ ⟨IsEdgeRamsey₂.symm, IsEdgeRamsey₂.symm⟩
  simp_rw [asymmetricBipartiteRamseyNumber₂_def, hiff]

/-- Antitonicity of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber` in the left part size
`m`. -/
theorem asymmetricBipartiteRamseyNumber_anti_left {κ : Type*} {W : κ → Type*} {m m' : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hm : m ≤ m') :
    asymmetricBipartiteRamseyNumber m' H ≤ asymmetricBipartiteRamseyNumber m H :=
  sInf_le_sInf (Set.image_mono fun _ ⟨hn, hR⟩ ↦
    ⟨hn, (completeBipartiteGraph_isContained_mono hm le_rfl).isEdgeRamsey hR⟩)

/-- Antitonicity of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂` in the left part size
`m`. -/
theorem asymmetricBipartiteRamseyNumber₂_anti_left {W₀ W₁ : Type*} {m m' : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hm : m ≤ m') :
    asymmetricBipartiteRamseyNumber₂ m' H₀ H₁ ≤ asymmetricBipartiteRamseyNumber₂ m H₀ H₁ :=
  sInf_le_sInf (Set.image_mono fun _ ⟨hn, hR⟩ ↦
    ⟨hn, (completeBipartiteGraph_isContained_mono hm le_rfl).isEdgeRamsey₂ hR⟩)

/-- Target monotonicity of `PaperLib.SimpleGraph.bipartiteRamseyNumber` under `⊑`. -/
theorem bipartiteRamseyNumber_mono_target {κ : Type*} {W W' : κ → Type*}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)} (hH : ∀ i, H i ⊑ H' i) :
    bipartiteRamseyNumber H ≤ bipartiteRamseyNumber H' :=
  sInf_le_sInf (Set.image_mono fun _ ⟨hb, hR⟩ ↦ ⟨hb, hR.mono_target hH⟩)

/-- Target monotonicity of `PaperLib.SimpleGraph.bipartiteRamseyNumber₂` under `⊑`. -/
theorem bipartiteRamseyNumber₂_mono_target {W₀ W₀' W₁ W₁' : Type*}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (h₀ : H₀ ⊑ H₀') (h₁ : H₁ ⊑ H₁') :
    bipartiteRamseyNumber₂ H₀ H₁ ≤ bipartiteRamseyNumber₂ H₀' H₁' :=
  sInf_le_sInf (Set.image_mono fun _ ⟨hb, hR⟩ ↦ ⟨hb, hR.mono_target h₀ h₁⟩)

/-- Target monotonicity of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber` under `⊑`. -/
theorem asymmetricBipartiteRamseyNumber_mono_target {κ : Type*} {W W' : κ → Type*} {m : ℕ}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)} (hH : ∀ i, H i ⊑ H' i) :
    asymmetricBipartiteRamseyNumber m H ≤ asymmetricBipartiteRamseyNumber m H' :=
  sInf_le_sInf (Set.image_mono fun _ ⟨hn, hR⟩ ↦ ⟨hn, hR.mono_target hH⟩)

/-- Target monotonicity of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂` under `⊑`. -/
theorem asymmetricBipartiteRamseyNumber₂_mono_target {W₀ W₀' W₁ W₁' : Type*} {m : ℕ}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (h₀ : H₀ ⊑ H₀') (h₁ : H₁ ⊑ H₁') :
    asymmetricBipartiteRamseyNumber₂ m H₀ H₁ ≤ asymmetricBipartiteRamseyNumber₂ m H₀' H₁' :=
  sInf_le_sInf (Set.image_mono fun _ ⟨hn, hR⟩ ↦ ⟨hn, hR.mono_target h₀ h₁⟩)

/-- Invariance of `PaperLib.SimpleGraph.bipartiteRamseyNumber` under target graph isomorphisms. -/
theorem bipartiteRamseyNumber_eq_of_iso {κ : Type*} {W W' : κ → Type*}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)} (e : ∀ i, H i ≃g H' i) :
    bipartiteRamseyNumber H = bipartiteRamseyNumber H' :=
  le_antisymm (bipartiteRamseyNumber_mono_target fun i ↦ (e i).isContained)
    (bipartiteRamseyNumber_mono_target fun i ↦ (e i).isContained')

/-- Invariance of `PaperLib.SimpleGraph.bipartiteRamseyNumber₂` under target graph isomorphisms. -/
theorem bipartiteRamseyNumber₂_eq_of_iso {W₀ W₀' W₁ W₁' : Type*}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (e₀ : H₀ ≃g H₀') (e₁ : H₁ ≃g H₁') :
    bipartiteRamseyNumber₂ H₀ H₁ = bipartiteRamseyNumber₂ H₀' H₁' :=
  le_antisymm (bipartiteRamseyNumber₂_mono_target e₀.isContained e₁.isContained)
    (bipartiteRamseyNumber₂_mono_target e₀.isContained' e₁.isContained')

/-- Invariance of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber` under target graph
isomorphisms. -/
theorem asymmetricBipartiteRamseyNumber_eq_of_iso {κ : Type*} {W W' : κ → Type*} {m : ℕ}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)} (e : ∀ i, H i ≃g H' i) :
    asymmetricBipartiteRamseyNumber m H = asymmetricBipartiteRamseyNumber m H' :=
  le_antisymm (asymmetricBipartiteRamseyNumber_mono_target fun i ↦ (e i).isContained)
    (asymmetricBipartiteRamseyNumber_mono_target fun i ↦ (e i).isContained')

/-- Invariance of `PaperLib.SimpleGraph.asymmetricBipartiteRamseyNumber₂` under target graph
isomorphisms. -/
theorem asymmetricBipartiteRamseyNumber₂_eq_of_iso {W₀ W₀' W₁ W₁' : Type*} {m : ℕ}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (e₀ : H₀ ≃g H₀') (e₁ : H₁ ≃g H₁') :
    asymmetricBipartiteRamseyNumber₂ m H₀ H₁ = asymmetricBipartiteRamseyNumber₂ m H₀' H₁' :=
  le_antisymm (asymmetricBipartiteRamseyNumber₂_mono_target e₀.isContained e₁.isContained)
    (asymmetricBipartiteRamseyNumber₂_mono_target e₀.isContained' e₁.isContained')

/-- Diagonal bridge for multicolor symmetric and asymmetric bipartite Ramsey numbers (`1 ≤ b`). -/
theorem bipartiteRamseyNumber_le_coe_iff_asymmetric {κ : Type*} {W : κ → Type*} {b : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hb : 1 ≤ b) :
    bipartiteRamseyNumber H ≤ (b : ℕ∞) ↔ asymmetricBipartiteRamseyNumber b H ≤ (b : ℕ∞) := by
  rw [bipartiteRamseyNumber_le_coe_iff hb, asymmetricBipartiteRamseyNumber_le_coe_iff hb]

/-- Diagonal bridge for two-color symmetric and asymmetric bipartite Ramsey numbers (`1 ≤ b`). -/
theorem bipartiteRamseyNumber₂_le_coe_iff_asymmetric {W₀ W₁ : Type*} {b : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hb : 1 ≤ b) :
    bipartiteRamseyNumber₂ H₀ H₁ ≤ (b : ℕ∞) ↔
      asymmetricBipartiteRamseyNumber₂ b H₀ H₁ ≤ (b : ℕ∞) := by
  rw [bipartiteRamseyNumber₂_le_coe_iff hb, asymmetricBipartiteRamseyNumber₂_le_coe_iff hb]

/-- Left-right threshold duality for multicolor asymmetric bipartite Ramsey numbers (`1 ≤ m, n`). -/
theorem asymmetricBipartiteRamseyNumber_le_coe_comm {κ : Type*} {W : κ → Type*} {m n : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    asymmetricBipartiteRamseyNumber m H ≤ (n : ℕ∞) ↔
      asymmetricBipartiteRamseyNumber n H ≤ (m : ℕ∞) := by
  rw [asymmetricBipartiteRamseyNumber_le_coe_iff hn,
    asymmetricBipartiteRamseyNumber_le_coe_iff hm, isEdgeRamsey_completeBipartiteGraph_comm]

/-- Left-right threshold duality for two-color asymmetric bipartite Ramsey numbers (`1 ≤ m, n`). -/
theorem asymmetricBipartiteRamseyNumber₂_le_coe_comm {W₀ W₁ : Type*} {m n : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    asymmetricBipartiteRamseyNumber₂ m H₀ H₁ ≤ (n : ℕ∞) ↔
      asymmetricBipartiteRamseyNumber₂ n H₀ H₁ ≤ (m : ℕ∞) := by
  rw [asymmetricBipartiteRamseyNumber₂_le_coe_iff hn,
    asymmetricBipartiteRamseyNumber₂_le_coe_iff hm, isEdgeRamsey₂_completeBipartiteGraph_comm]

end BasicProperties

/-! ### 4. Chromatic and Partite-Sum Impossibility Obstructions -/

section Obstructions

/-- No non-bipartite graph is contained in any complete bipartite graph. -/
theorem not_isBipartite_not_isContained_completeBipartiteGraph {U V W : Type*}
    {H : SimpleGraph U} (hH : ¬ H.IsBipartite) : ¬ H ⊑ completeBipartiteGraph V W := by
  rintro ⟨f⟩; obtain ⟨c⟩ := IsBipartite.completeBipartiteGraph V W; exact hH ⟨c.comp f.toHom⟩

/-- Chromatic obstruction for multicolor asymmetric bipartite Ramsey numbers. -/
theorem asymmetricBipartiteRamseyNumber_eq_top_of_not_isBipartite {κ : Type*} {W : κ → Type*}
    {m : ℕ} {H : ∀ i, SimpleGraph (W i)} (i₀ : κ) (hbi : ¬ (H i₀).IsBipartite)
    (hne : ∀ i ≠ i₀, H i ≠ ⊥) : asymmetricBipartiteRamseyNumber m H = ⊤ := by
  rw [asymmetricBipartiteRamseyNumber_eq_top_iff]; intro n _ hR
  let C : (completeBipartiteGraph (Fin m) (Fin n)).EdgeLabeling κ := fun _ ↦ i₀
  obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp hR C
  by_cases hii₀ : i = i₀
  · subst hii₀
    exact not_isBipartite_not_isContained_completeBipartiteGraph hbi (hi.mono_right C.labelGraph_le)
  · obtain ⟨f⟩ := hi; apply hne i hii₀; ext u v; simp only [bot_adj, iff_false]; intro hadj
    have hc := f.toHom.map_adj hadj; rw [EdgeLabeling.labelGraph_adj] at hc
    exact hii₀ hc.2.symm

/-- Chromatic obstruction for multicolor symmetric bipartite Ramsey numbers. -/
theorem bipartiteRamseyNumber_eq_top_of_not_isBipartite {κ : Type*} {W : κ → Type*}
    {H : ∀ i, SimpleGraph (W i)} (i₀ : κ) (hbi : ¬ (H i₀).IsBipartite)
    (hne : ∀ i ≠ i₀, H i ≠ ⊥) : bipartiteRamseyNumber H = ⊤ := by
  rw [bipartiteRamseyNumber_eq_top_iff]; intro b hb
  rw [← bipartiteRamseyNumber_le_coe_iff hb, bipartiteRamseyNumber_le_coe_iff_asymmetric hb,
    asymmetricBipartiteRamseyNumber_eq_top_of_not_isBipartite i₀ hbi hne]
  exact not_le_of_gt (WithTop.coe_lt_top b)

/-- Two-color chromatic obstruction on the left target for `asymmetricBipartiteRamseyNumber₂`. -/
theorem asymmetricBipartiteRamseyNumber₂_eq_top_of_not_isBipartite_left {W₀ W₁ : Type*} {m : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (h₀ : ¬ H₀.IsBipartite) (h₁ : H₁ ≠ ⊥) :
    asymmetricBipartiteRamseyNumber₂ m H₀ H₁ = ⊤ := by
  rw [asymmetricBipartiteRamseyNumber₂_eq_top_iff]; intro n _ hR
  rw [isEdgeRamsey₂_completeBipartiteGraph_iff] at hR
  rcases hR (completeBipartiteGraph (Fin m) (Fin n)) le_rfl with hc₀ | hc₁
  · exact not_isBipartite_not_isContained_completeBipartiteGraph h₀ hc₀
  · obtain ⟨f⟩ := hc₁; apply h₁; ext u v; simp only [bot_adj, iff_false]; intro hadj
    have hc := f.toHom.map_adj hadj; rw [bipartiteCompl_adj] at hc; exact hc.2 hc.1

/-- Two-color chromatic obstruction on the right target for `asymmetricBipartiteRamseyNumber₂`. -/
theorem asymmetricBipartiteRamseyNumber₂_eq_top_of_not_isBipartite_right {W₀ W₁ : Type*} {m : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (h₀ : H₀ ≠ ⊥) (h₁ : ¬ H₁.IsBipartite) :
    asymmetricBipartiteRamseyNumber₂ m H₀ H₁ = ⊤ := by
  rw [asymmetricBipartiteRamseyNumber₂_comm]
  exact asymmetricBipartiteRamseyNumber₂_eq_top_of_not_isBipartite_left h₁ h₀

/-- Two-color chromatic obstruction on the left target for `bipartiteRamseyNumber₂`. -/
theorem bipartiteRamseyNumber₂_eq_top_of_not_isBipartite_left {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (h₀ : ¬ H₀.IsBipartite) (h₁ : H₁ ≠ ⊥) :
    bipartiteRamseyNumber₂ H₀ H₁ = ⊤ := by
  rw [bipartiteRamseyNumber₂_eq_top_iff]; intro b hb
  rw [← bipartiteRamseyNumber₂_le_coe_iff hb, bipartiteRamseyNumber₂_le_coe_iff_asymmetric hb,
    asymmetricBipartiteRamseyNumber₂_eq_top_of_not_isBipartite_left h₀ h₁]
  exact not_le_of_gt (WithTop.coe_lt_top b)

/-- Two-color chromatic obstruction on the right target for `bipartiteRamseyNumber₂`. -/
theorem bipartiteRamseyNumber₂_eq_top_of_not_isBipartite_right {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (h₀ : H₀ ≠ ⊥) (h₁ : ¬ H₁.IsBipartite) :
    bipartiteRamseyNumber₂ H₀ H₁ = ⊤ := by
  rw [bipartiteRamseyNumber₂_comm]
  exact bipartiteRamseyNumber₂_eq_top_of_not_isBipartite_left h₁ h₀

/-- At left part size `m = 0`, `asymmetricBipartiteRamseyNumber₂ 0 H₀ H₁ = ⊤` for non-edgeless
targets. -/
theorem asymmetricBipartiteRamseyNumber₂_zero_eq_top {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (h₀ : H₀ ≠ ⊥) (h₁ : H₁ ≠ ⊥) :
    asymmetricBipartiteRamseyNumber₂ 0 H₀ H₁ = ⊤ := by
  rw [asymmetricBipartiteRamseyNumber₂_eq_top_iff]; intro n _ hR
  rw [isEdgeRamsey₂_completeBipartiteGraph_iff] at hR
  rcases hR ⊥ bot_le with hc₀ | hc₁
  · obtain ⟨f⟩ := hc₀; apply h₀; ext u v
    exact ⟨fun hadj ↦ False.elim (f.toHom.map_adj hadj), False.elim⟩
  · obtain ⟨f⟩ := hc₁; apply h₁; ext u v; simp only [bot_adj, iff_false]; intro hadj
    have hc : (completeBipartiteGraph (Fin 0) (Fin n)).Adj (f u) (f v) :=
      bipartiteCompl_le _ (f.toHom.map_adj hadj)
    cases hfu : f u with
    | inl x => exact Fin.elim0 x
    | inr _ =>
      cases hfv : f v with
      | inl x => exact Fin.elim0 x
      | inr _ => rw [hfu, hfv] at hc; simp [completeBipartiteGraph_adj] at hc

private lemma exists_inl_inr_of_completeBetween {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    (hG : G ≤ completeBipartiteGraph V W) {L R : Finset (V ⊕ W)}
    (hL : L.Nonempty) (hR : R.Nonempty) (hcomp : G.IsCompleteBetween L R) :
    (∀ x ∈ L, ∃ v : V, x = Sum.inl v) ∧ (∀ y ∈ R, ∃ w : W, y = Sum.inr w) ∨
      (∀ x ∈ L, ∃ w : W, x = Sum.inr w) ∧ (∀ y ∈ R, ∃ v : V, y = Sum.inl v) := by
  obtain ⟨x₀, hx₀⟩ := hL; obtain ⟨y₀, hy₀⟩ := hR
  cases hx₀' : x₀ with
  | inl _ =>
    left
    have hR_inr : ∀ y ∈ R, ∃ w : W, y = Sum.inr w := fun y hy ↦ by
      have hadj := hG (hcomp hx₀ hy); rw [hx₀'] at hadj
      cases y with
      | inl _ => simp [completeBipartiteGraph_adj] at hadj
      | inr w => exact ⟨w, rfl⟩
    obtain ⟨w₀, hw₀⟩ := hR_inr y₀ hy₀
    refine ⟨fun x hx ↦ ?_, hR_inr⟩; have hadj := hG (hcomp hx hy₀); rw [hw₀] at hadj
    cases x with
    | inl v => exact ⟨v, rfl⟩
    | inr _ => simp [completeBipartiteGraph_adj] at hadj
  | inr _ =>
    right
    have hR_inl : ∀ y ∈ R, ∃ v : V, y = Sum.inl v := fun y hy ↦ by
      have hadj := hG (hcomp hx₀ hy); rw [hx₀'] at hadj
      cases y with
      | inl v => exact ⟨v, rfl⟩
      | inr _ => simp [completeBipartiteGraph_adj] at hadj
    obtain ⟨v₀, hv₀⟩ := hR_inl y₀ hy₀
    refine ⟨fun x hx ↦ ?_, hR_inl⟩; have hadj := hG (hcomp hx hy₀); rw [hv₀] at hadj
    cases x with
    | inl _ => simp [completeBipartiteGraph_adj] at hadj
    | inr w => exact ⟨w, rfl⟩

private lemma free_completeBipartiteGraph_of_support_left_subset {V W : Type*}
    {G : SimpleGraph (V ⊕ W)} {s t : ℕ} (hG : G ≤ completeBipartiteGraph V W)
    (P : Finset V) (hP : #P < min s t)
    (hsupp : ∀ v : V, ∀ w : W, G.Adj (Sum.inl v) (Sum.inr w) → v ∈ P) :
    (completeBipartiteGraph (Fin s) (Fin t)).Free G := by
  classical
  intro hcont; rw [completeBipartiteGraph_isContained_iff] at hcont
  rcases hcont with ⟨L, R, hLcard, hRcard, hcomp⟩
  simp only [Fintype.card_fin] at hLcard hRcard
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  rcases exists_inl_inr_of_completeBetween hG hLne hRne hcomp with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · obtain ⟨y₀, hy₀⟩ := hRne; obtain ⟨w₀, rfl⟩ := hR y₀ hy₀
    have hsub : L ⊆ P.map ⟨Sum.inl, Sum.inl_injective⟩ := fun x hx ↦ by
      obtain ⟨v, rfl⟩ := hL x hx; simp [hsupp v w₀ (hcomp hx hy₀)]
    have hle := Finset.card_le_card hsub; rw [Finset.card_map] at hle; omega
  · obtain ⟨x₀, hx₀⟩ := hLne; obtain ⟨w₀, rfl⟩ := hL x₀ hx₀
    have hsub : R ⊆ P.map ⟨Sum.inl, Sum.inl_injective⟩ := fun y hy ↦ by
      obtain ⟨v, rfl⟩ := hR y hy; simp [hsupp v w₀ (hcomp hx₀ hy).symm]
    have hle := Finset.card_le_card hsub; rw [Finset.card_map] at hle; omega

/-- Any subgraph `G ≤ completeBipartiteGraph V W` with `Fintype.card V < min s t` is
$K_{s, t}$-free (for arbitrary, possibly infinite `W`). -/
theorem free_completeBipartiteGraph_of_card_lt_min {V W : Type*} [Fintype V]
    {G : SimpleGraph (V ⊕ W)} {s t : ℕ} (hG : G ≤ completeBipartiteGraph V W)
    (hV : Fintype.card V < min s t) : (completeBipartiteGraph (Fin s) (Fin t)).Free G :=
  free_completeBipartiteGraph_of_support_left_subset hG Finset.univ (by simpa using hV)
    fun v _ _ ↦ Finset.mem_univ v

/-- Partite-sum obstruction (Bi–Chartrand–Zhang): for `1 ≤ s₀, t₀, s₁, t₁` and
`m ≤ min s₀ t₀ + min s₁ t₁ - 2`, `BR_m(K_{s₀, t₀}, K_{s₁, t₁}) = ⊤`. -/
theorem asymmetricBipartiteRamseyNumber₂_completeBipartiteGraph_eq_top_of_le
    {m s₀ t₀ s₁ t₁ : ℕ} (hs₀ : 1 ≤ s₀) (ht₀ : 1 ≤ t₀) (hs₁ : 1 ≤ s₁) (ht₁ : 1 ≤ t₁)
    (hm : m ≤ min s₀ t₀ + min s₁ t₁ - 2) :
    asymmetricBipartiteRamseyNumber₂ m
      (completeBipartiteGraph (Fin s₀) (Fin t₀))
      (completeBipartiteGraph (Fin s₁) (Fin t₁)) = ⊤ := by
  rw [asymmetricBipartiteRamseyNumber₂_eq_top_iff]; intro n _ hR
  rw [isEdgeRamsey₂_completeBipartiteGraph_iff] at hR
  let a₀ : ℕ := min s₀ t₀ - 1
  let G : SimpleGraph (Fin m ⊕ Fin n) := {
    Adj x y := match x, y with
      | .inl v, .inr _ | .inr _, .inl v => v.1 < a₀
      | _, _ => False
    symm := ⟨by rintro (v | w) (v' | w') h <;> exact h⟩
    loopless := ⟨by rintro (v | w) h <;> exact h⟩ }
  have hG : G ≤ completeBipartiteGraph (Fin m) (Fin n) := by
    rintro (v | w) (v' | w') h <;> simp [G, completeBipartiteGraph_adj] at h ⊢
  let P₀ : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦ v.1 < a₀
  let P₁ : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦ ¬ v.1 < a₀
  have hsumP : #P₀ + #P₁ = m := by
    simpa [P₀, P₁] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun v : Fin m ↦ v.1 < a₀))
  have hP : #P₀ < min s₀ t₀ ∧ #P₁ < min s₁ t₁ := by
    by_cases ham : a₀ ≤ m
    · have hmap : P₀ = (Finset.univ : Finset (Fin a₀)).map (Fin.castLEEmb ham) := by
        ext v; simp only [P₀, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
        exact ⟨fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩, by rintro ⟨u, rfl⟩; exact u.2⟩
      have h0 : #P₀ = a₀ := by rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega
    · have h0 : P₀ = Finset.univ := by
        ext v; simp only [P₀, mem_filter, mem_univ, true_and, iff_true]; omega
      have hcard₀ : #P₀ = m := by rw [h0, Finset.card_univ, Fintype.card_fin]
      omega
  rcases hR G hG with h₀ | h₁
  · exact free_completeBipartiteGraph_of_support_left_subset hG P₀ hP.1
      (fun v _ hadj ↦ by simpa [P₀, G] using hadj) h₀
  · exact free_completeBipartiteGraph_of_support_left_subset (bipartiteCompl_le G) P₁ hP.2
      (fun v _ hadj ↦ by simpa [P₁, G] using hadj) h₁

end Obstructions

/-! ### 5. $K_{2, 2}$-Free Neighborhood Extraction and Pair-Covering Bounds -/

section NeighborhoodPigeonhole

/-- Extracting `completeBipartiteGraph (Fin a) (Fin b) ⊑ bipartiteCompl G` from subsets
`S : Finset V` (`a ≤ #S`) and `T : Finset W` (`b ≤ #T`) with no `G`-edges between them. -/
theorem completeBipartiteGraph_isContained_bipartiteCompl_of_forall_not_adj {V W : Type*}
    {G : SimpleGraph (V ⊕ W)} {S : Finset V} {T : Finset W} {a b : ℕ}
    (ha : a ≤ #S) (hb : b ≤ #T)
    (hnot : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj (Sum.inl x) (Sum.inr y)) :
    completeBipartiteGraph (Fin a) (Fin b) ⊑ bipartiteCompl G := by
  classical
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hb
  rw [completeBipartiteGraph_isContained_iff]
  refine ⟨S'.map ⟨Sum.inl, Sum.inl_injective⟩, T'.map ⟨Sum.inr, Sum.inr_injective⟩,
    by simp [hS'card], by simp [hT'card], fun u hu v hv ↦ ?_⟩
  simp only [mem_coe, mem_map, Function.Embedding.coeFn_mk] at hu hv
  obtain ⟨x, hx, rfl⟩ := hu; obtain ⟨y, hy, rfl⟩ := hv
  exact (bipartiteCompl_adj_inl_inr G x y).mpr (hnot x (hS'sub hx) y (hT'sub hy))

private lemma exists_rect_of_k22_le {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    (hG : G ≤ completeBipartiteGraph V W)
    (hcont : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G) :
    ∃ (v₁ v₂ : V) (w₁ w₂ : W), v₁ ≠ v₂ ∧ w₁ ≠ w₂ ∧
      G.Adj (Sum.inl v₁) (Sum.inr w₁) ∧ G.Adj (Sum.inl v₁) (Sum.inr w₂) ∧
      G.Adj (Sum.inl v₂) (Sum.inr w₁) ∧ G.Adj (Sum.inl v₂) (Sum.inr w₂) := by
  classical
  rw [completeBipartiteGraph_isContained_iff] at hcont
  rcases hcont with ⟨L, R, hLcard, hRcard, hcomp⟩
  simp only [Fintype.card_fin] at hLcard hRcard
  obtain ⟨x₁, x₂, hxne, rfl⟩ := Finset.card_eq_two.mp hLcard
  obtain ⟨y₁, y₂, hyne, rfl⟩ := Finset.card_eq_two.mp hRcard
  rcases exists_inl_inr_of_completeBetween hG (by simp) (by simp) hcomp with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · obtain ⟨v₁, rfl⟩ := hL x₁ (by simp); obtain ⟨v₂, rfl⟩ := hL x₂ (by simp)
    obtain ⟨w₁, rfl⟩ := hR y₁ (by simp); obtain ⟨w₂, rfl⟩ := hR y₂ (by simp)
    exact ⟨v₁, v₂, w₁, w₂, fun h ↦ hxne (congrArg Sum.inl h), fun h ↦ hyne (congrArg Sum.inr h),
      hcomp (by simp) (by simp), hcomp (by simp) (by simp),
      hcomp (by simp) (by simp), hcomp (by simp) (by simp)⟩
  · obtain ⟨w₁, rfl⟩ := hL x₁ (by simp); obtain ⟨w₂, rfl⟩ := hL x₂ (by simp)
    obtain ⟨v₁, rfl⟩ := hR y₁ (by simp); obtain ⟨v₂, rfl⟩ := hR y₂ (by simp)
    exact ⟨v₁, v₂, w₁, w₂, fun h ↦ hyne (congrArg Sum.inl h), fun h ↦ hxne (congrArg Sum.inr h),
      (hcomp (by simp) (by simp)).symm, (hcomp (by simp) (by simp)).symm,
      (hcomp (by simp) (by simp)).symm, (hcomp (by simp) (by simp)).symm⟩

/-- Right common-neighbor characterization of $K_{2, 2}$-freeness in
`G ≤ completeBipartiteGraph V W`. -/
theorem free_completeBipartiteGraph_two_two_iff_card_common_inr_le_one {V W : Type*}
    [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V W) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free G ↔ ∀ x₁ x₂ : V, x₁ ≠ x₂ →
      #(Finset.univ.filter fun y : W ↦
        G.Adj (Sum.inl x₁) (Sum.inr y) ∧ G.Adj (Sum.inl x₂) (Sum.inr y)) ≤ 1 := by
  classical
  refine ⟨fun hfree x₁ x₂ hx ↦ Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_, fun hle hcont ↦ ?_⟩
  · by_contra hy; rw [mem_filter] at hy₁ hy₂
    refine hfree (completeBipartiteGraph_isContained_iff.mpr
      ⟨{Sum.inl x₁, Sum.inl x₂}, {Sum.inr y₁, Sum.inr y₂},
        Finset.card_pair (Sum.inl_injective.ne hx),
        Finset.card_pair (Sum.inr_injective.ne hy), fun u hu v hv ↦ ?_⟩)
    simp only [mem_coe, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [hy₁.2.1, hy₂.2.1, hy₁.2.2, hy₂.2.2]
  · obtain ⟨x₁, x₂, y₁, y₂, hx, hy, h11, h12, h21, h22⟩ := exists_rect_of_k22_le hG hcont
    exact hy (Finset.card_le_one.mp (hle x₁ x₂ hx) y₁ (mem_filter.mpr ⟨mem_univ y₁, h11, h21⟩)
      y₂ (mem_filter.mpr ⟨mem_univ y₂, h12, h22⟩))

/-- Left common-neighbor characterization of $K_{2, 2}$-freeness in
`G ≤ completeBipartiteGraph V W`. -/
theorem free_completeBipartiteGraph_two_two_iff_card_common_inl_le_one {V W : Type*}
    [Fintype V] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V W) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free G ↔ ∀ y₁ y₂ : W, y₁ ≠ y₂ →
      #(Finset.univ.filter fun x : V ↦
        G.Adj (Sum.inl x) (Sum.inr y₁) ∧ G.Adj (Sum.inl x) (Sum.inr y₂)) ≤ 1 := by
  classical
  refine ⟨fun hfree y₁ y₂ hy ↦ Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_, fun hle hcont ↦ ?_⟩
  · by_contra hx; rw [mem_filter] at hx₁ hx₂
    refine hfree (completeBipartiteGraph_isContained_iff.mpr
      ⟨{Sum.inl x₁, Sum.inl x₂}, {Sum.inr y₁, Sum.inr y₂},
        Finset.card_pair (Sum.inl_injective.ne hx),
        Finset.card_pair (Sum.inr_injective.ne hy), fun u hu v hv ↦ ?_⟩)
    simp only [mem_coe, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [hx₁.2.1, hx₁.2.2, hx₂.2.1, hx₂.2.2]
  · obtain ⟨x₁, x₂, y₁, y₂, hx, hy, h11, h12, h21, h22⟩ := exists_rect_of_k22_le hG hcont
    exact hx (Finset.card_le_one.mp (hle y₁ y₂ hy) x₁ (mem_filter.mpr ⟨mem_univ x₁, h11, h12⟩)
      x₂ (mem_filter.mpr ⟨mem_univ x₂, h21, h22⟩))

/-- High-degree $K_{2, 2}$-free neighborhood lemma on the left part: `a + 1 ≤ card V` and
`a + b ≤ G.degree (.inl x)` force `completeBipartiteGraph (Fin a) (Fin b) ⊑ bipartiteCompl G`. -/
theorem completeBipartiteGraph_isContained_bipartiteCompl_of_free_two_two_inl {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G)
    {x : V} {a b : ℕ} (hV : a + 1 ≤ Fintype.card V) (hdeg : a + b ≤ G.degree (Sum.inl x)) :
    completeBipartiteGraph (Fin a) (Fin b) ⊑ bipartiteCompl G := by
  classical
  let N : Finset W := Finset.univ.filter fun y : W ↦ G.Adj (Sum.inl x) (Sum.inr y)
  have hNcard : #N = G.degree (Sum.inl x) := (degree_inl_eq_card_filter hG x).symm
  have herase : a ≤ #(Finset.univ.erase x) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq herase
  let B : Finset W := S.biUnion fun x' ↦ N.filter fun y ↦ G.Adj (Sum.inl x') (Sum.inr y)
  have hBcard : #B ≤ a := by
    calc
      #B ≤ ∑ x' ∈ S, #(N.filter fun y ↦ G.Adj (Sum.inl x') (Sum.inr y)) := Finset.card_biUnion_le
      _ ≤ ∑ _x' ∈ S, 1 := Finset.sum_le_sum fun x' hx' ↦ by
        have hx'ne : x' ≠ x := (Finset.mem_erase.mp (hSsub hx')).1
        have hc :=
          (free_completeBipartiteGraph_two_two_iff_card_common_inr_le_one hG).mp hfree x x'
            hx'ne.symm
        have hf : (N.filter fun y ↦ G.Adj (Sum.inl x') (Sum.inr y)) = Finset.univ.filter fun y ↦
            G.Adj (Sum.inl x) (Sum.inr y) ∧ G.Adj (Sum.inl x') (Sum.inr y) := by ext y; simp [N]
        rwa [hf]
      _ = a := by simp [hScard]
  have hTcard : b ≤ #(N \ B) := by have := le_card_sdiff B N; omega
  refine completeBipartiteGraph_isContained_bipartiteCompl_of_forall_not_adj
    (S := S) (T := N \ B) hScard.symm.le hTcard fun x' hx' y hy hadj ↦ ?_
  rw [Finset.mem_sdiff] at hy
  exact hy.2 (Finset.mem_biUnion.mpr ⟨x', hx', Finset.mem_filter.mpr ⟨hy.1, hadj⟩⟩)

/-- High-degree $K_{2, 2}$-free neighborhood lemma on the right part: `b + 1 ≤ card W` and
`a + b ≤ G.degree (.inr y)` force `completeBipartiteGraph (Fin a) (Fin b) ⊑ bipartiteCompl G`. -/
theorem completeBipartiteGraph_isContained_bipartiteCompl_of_free_two_two_inr {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G)
    {y : W} {a b : ℕ} (hW : b + 1 ≤ Fintype.card W) (hdeg : a + b ≤ G.degree (Sum.inr y)) :
    completeBipartiteGraph (Fin a) (Fin b) ⊑ bipartiteCompl G := by
  classical
  let N : Finset V := Finset.univ.filter fun x : V ↦ G.Adj (Sum.inl x) (Sum.inr y)
  have hNcard : #N = G.degree (Sum.inr y) := (degree_inr_eq_card_filter hG y).symm
  have herase : b ≤ #(Finset.univ.erase y) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq herase
  let B : Finset V := T.biUnion fun y' ↦ N.filter fun x ↦ G.Adj (Sum.inl x) (Sum.inr y')
  have hBcard : #B ≤ b := by
    calc
      #B ≤ ∑ y' ∈ T, #(N.filter fun x ↦ G.Adj (Sum.inl x) (Sum.inr y')) := Finset.card_biUnion_le
      _ ≤ ∑ _y' ∈ T, 1 := Finset.sum_le_sum fun y' hy' ↦ by
        have hy'ne : y' ≠ y := (Finset.mem_erase.mp (hTsub hy')).1
        have hc :=
          (free_completeBipartiteGraph_two_two_iff_card_common_inl_le_one hG).mp hfree y y'
            hy'ne.symm
        have hf : (N.filter fun x ↦ G.Adj (Sum.inl x) (Sum.inr y')) = Finset.univ.filter fun x ↦
            G.Adj (Sum.inl x) (Sum.inr y) ∧ G.Adj (Sum.inl x) (Sum.inr y') := by ext x; simp [N]
        rwa [hf]
      _ = b := by simp [hTcard]
  have hScard : a ≤ #(N \ B) := by have := le_card_sdiff B N; omega
  refine completeBipartiteGraph_isContained_bipartiteCompl_of_forall_not_adj
    (S := N \ B) (T := T) hScard hTcard.symm.le fun x hx y' hy' hadj ↦ ?_
  rw [Finset.mem_sdiff] at hx
  exact hx.2 (Finset.mem_biUnion.mpr ⟨y', hy', Finset.mem_filter.mpr ⟨hx.1, hadj⟩⟩)

private lemma le_one_add_choose_two (d : ℕ) : d ≤ 1 + d.choose 2 := by
  have h2 : d.choose 2 * 2 = d * (d - 1) :=
    Nat.choose_two_right d ▸ Nat.div_mul_cancel (Nat.even_mul_pred_self d).two_dvd
  cases d with | zero => simp | succ k => rw [Nat.add_sub_cancel] at h2; nlinarith

/-- Linear pair-covering upper bound `#G.edgeFinset ≤ |W| + (t - 1) * (|V|).choose 2` for
$K_{2, t}$-free `G ≤ completeBipartiteGraph V W`. -/
theorem card_edgeFinset_le_card_add_of_free_completeBipartiteGraph_two {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {t : ℕ}
    (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    #G.edgeFinset ≤ Fintype.card W + (t - 1) * (Fintype.card V).choose 2 := by
  rw [← sum_degree_inr_eq_card_edgeFinset hG]
  calc
    ∑ w : W, G.degree (Sum.inr w)
      ≤ ∑ w : W, (1 + (G.degree (Sum.inr w)).choose 2) :=
        Finset.sum_le_sum fun _ _ ↦ le_one_add_choose_two _
    _ = Fintype.card W + ∑ w : W, (G.degree (Sum.inr w)).choose 2 := by
        rw [Finset.sum_add_distrib]; simp
    _ ≤ Fintype.card W + (t - 1) * (Fintype.card V).choose 2 :=
        Nat.add_le_add_left (sum_choose_degree_inr_le_of_free_completeBipartiteGraph hG hfree) _

/-- Linear pair-covering upper bound `zarankiewicz m n 2 t ≤ n + (t - 1) * m.choose 2`. -/
theorem zarankiewicz_two_le_add_choose_two (m n t : ℕ) :
    zarankiewicz m n 2 t ≤ n + (t - 1) * m.choose 2 := by
  rw [zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin 2) (Fintype.card_fin t)]
  intro G _ hG hfree
  simpa only [Fintype.card_fin] using
    card_edgeFinset_le_card_add_of_free_completeBipartiteGraph_two hG hfree

end NeighborhoodPigeonhole

/-! ### 6. Small Exact Bipartite Ramsey Evaluations -/

section SmallExact

private def bipartiteRelGraph {m n : ℕ} (r : Fin m → Fin n → Prop) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj a b := match a, b with
    | .inl x, .inr y | .inr y, .inl x => r x y
    | _, _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

@[simp]
private lemma bipartiteRelGraph_adj_inl_inr {m n : ℕ} (r : Fin m → Fin n → Prop)
    (x : Fin m) (y : Fin n) : (bipartiteRelGraph r).Adj (Sum.inl x) (Sum.inr y) ↔ r x y :=
  Iff.rfl

private lemma not_isEdgeRamsey₂_two_two_of_rel {m n : ℕ} (r : Fin m → Fin n → Prop)
    (hG : ∀ ⦃x₁ x₂ : Fin m⦄, x₁ ≠ x₂ → ∀ ⦃y₁ y₂ : Fin n⦄,
      r x₁ y₁ → r x₂ y₁ → r x₁ y₂ → r x₂ y₂ → y₁ = y₂)
    (hC : ∀ ⦃x₁ x₂ : Fin m⦄, x₁ ≠ x₂ → ∀ ⦃y₁ y₂ : Fin n⦄,
      ¬ r x₁ y₁ → ¬ r x₂ y₁ → ¬ r x₁ y₂ → ¬ r x₂ y₂ → y₁ = y₂) :
    ¬ (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeRamsey₂
        (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  classical
  rw [isEdgeRamsey₂_completeBipartiteGraph_iff]; intro hall
  have hle : bipartiteRelGraph r ≤ completeBipartiteGraph (Fin m) (Fin n) := by
    rintro (x | y) (x' | y') h <;> simp [bipartiteRelGraph, completeBipartiteGraph_adj] at h ⊢
  have hfG : (completeBipartiteGraph (Fin 2) (Fin 2)).Free (bipartiteRelGraph r) := by
    rw [free_completeBipartiteGraph_two_two_iff_card_common_inr_le_one hle]
    intro x₁ x₂ hx; refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
    simp only [mem_filter, mem_univ, true_and, bipartiteRelGraph_adj_inl_inr] at hy₁ hy₂
    exact hG hx hy₁.1 hy₁.2 hy₂.1 hy₂.2
  have hfC : (completeBipartiteGraph (Fin 2) (Fin 2)).Free
      (bipartiteCompl (bipartiteRelGraph r)) := by
    rw [free_completeBipartiteGraph_two_two_iff_card_common_inr_le_one (bipartiteCompl_le _)]
    intro x₁ x₂ hx; refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
    simp only [mem_filter, mem_univ, true_and, bipartiteCompl_adj_inl_inr,
      bipartiteRelGraph_adj_inl_inr] at hy₁ hy₂
    exact hC hx hy₁.1 hy₁.2 hy₂.1 hy₂.2
  exact (hall (bipartiteRelGraph r) hle).elim hfG hfC

/-- At `m = 0`, `BR_0(K_{1, 1}, K_{1, 1}) = ⊤`. -/
theorem asymmetricBipartiteRamseyNumber₂_zero_one_one :
    asymmetricBipartiteRamseyNumber₂ 0
      (completeBipartiteGraph (Fin 1) (Fin 1)) (completeBipartiteGraph (Fin 1) (Fin 1)) = ⊤ :=
  asymmetricBipartiteRamseyNumber₂_completeBipartiteGraph_eq_top_of_le
    le_rfl le_rfl le_rfl le_rfl (by omega)

/-- For every `1 ≤ m`, `BR_m(K_{1, 1}, K_{1, 1}) = 1`. -/
theorem asymmetricBipartiteRamseyNumber₂_one_one {m : ℕ} (hm : 1 ≤ m) :
    asymmetricBipartiteRamseyNumber₂ m
      (completeBipartiteGraph (Fin 1) (Fin 1)) (completeBipartiteGraph (Fin 1) (Fin 1)) = 1 := by
  rw [asymmetricBipartiteRamseyNumber₂_eq_one_iff]
  refine isEdgeRamsey₂_completeBipartiteGraph_of_zarankiewicz_add_lt ?_
  rw [zarankiewicz_one_one]; omega

/-- Exact symmetric bipartite Ramsey value `BR(K_{1, 1}, K_{1, 1}) = 1`. -/
theorem bipartiteRamseyNumber₂_one_one :
    bipartiteRamseyNumber₂
      (completeBipartiteGraph (Fin 1) (Fin 1)) (completeBipartiteGraph (Fin 1) (Fin 1)) = 1 := by
  rw [bipartiteRamseyNumber₂_eq_one_iff, ← asymmetricBipartiteRamseyNumber₂_eq_one_iff]
  exact asymmetricBipartiteRamseyNumber₂_one_one le_rfl

/-- For `m ≤ 2`, `BR_m(K_{2, 2}, K_{2, 2}) = ⊤`. -/
theorem asymmetricBipartiteRamseyNumber₂_two_two_eq_top_of_le_two {m : ℕ} (hm : m ≤ 2) :
    asymmetricBipartiteRamseyNumber₂ m
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 2) (Fin 2)) = ⊤ :=
  asymmetricBipartiteRamseyNumber₂_completeBipartiteGraph_eq_top_of_le
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Exact asymmetric bipartite Ramsey value `BR_3(K_{2, 2}, K_{2, 2}) = 7`. -/
theorem asymmetricBipartiteRamseyNumber₂_three_two_two :
    asymmetricBipartiteRamseyNumber₂ 3
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 2) (Fin 2)) = 7 := by
  change _ = ((7 : ℕ) : ℕ∞)
  rw [asymmetricBipartiteRamseyNumber₂_eq_coe_iff_of_two_le (by omega)]
  refine ⟨isEdgeRamsey₂_completeBipartiteGraph_of_zarankiewicz_add_lt ?_, ?_⟩
  · have h := zarankiewicz_two_le_add_choose_two 3 7 2
    have hc : Nat.choose 3 2 = 3 := by decide
    omega
  · refine not_isEdgeRamsey₂_two_two_of_rel
      (fun x y ↦ (y.1 < 3 ∧ x.1 ≠ y.1) ∨ (3 ≤ y.1 ∧ x.1 = y.1 - 3))
      (fun x₁ x₂ hx y₁ y₂ _ _ _ _ ↦ ?_) (fun x₁ x₂ hx y₁ y₂ _ _ _ _ ↦ ?_)
    · have := Fin.val_ne_of_ne hx; ext; omega
    · have := Fin.val_ne_of_ne hx; ext; omega

/-- Upper bound `zarankiewicz 5 5 2 2 ≤ 12` derived from the quadratic Zarankiewicz inequality. -/
theorem zarankiewicz_five_five_two_two_le : zarankiewicz 5 5 2 2 ≤ 12 := by
  have hq := zarankiewicz_two_sq_le 5 5 2; nlinarith

/-- Beineke–Schwenk theorem for four-cycles: `BR(K_{2, 2}, K_{2, 2}) = 5`. -/
theorem bipartiteRamseyNumber₂_two_two :
    bipartiteRamseyNumber₂
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 2) (Fin 2)) = 5 := by
  change _ = ((5 : ℕ) : ℕ∞)
  rw [bipartiteRamseyNumber₂_eq_coe_iff_of_two_le (by omega)]
  refine ⟨isEdgeRamsey₂_completeBipartiteGraph_of_zarankiewicz_add_lt ?_, ?_⟩
  · have hz := zarankiewicz_five_five_two_two_le; omega
  · refine not_isEdgeRamsey₂_two_two_of_rel
      (fun x y ↦ y.1 = x.1 ∨ y.1 = x.1 + 1 ∨ (x.1 = 3 ∧ y.1 = 0))
      (fun x₁ x₂ hx y₁ y₂ _ _ _ _ ↦ ?_) (fun x₁ x₂ hx y₁ y₂ _ _ _ _ ↦ ?_)
    · have := Fin.val_ne_of_ne hx; ext; omega
    · have := Fin.val_ne_of_ne hx; ext; omega

end SmallExact

end PaperLib.SimpleGraph
