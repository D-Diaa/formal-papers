module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Operations

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Alpha-Maximal Graphs and Bounded-Degree Edge Expanders

This module develops Tomon's $\alpha$-maximal graph density property, the resulting edge-expansion
estimates, and the Bradač–Methuku–Sudakov bounded-maximum-degree expander subgraph lemma:

1. **$\alpha$-maximal graphs (`SimpleGraph.IsAlphaMaximal`)**: a finite simple graph `G` on `V` is
   `α`-maximal if every induced subgraph `G[S]` satisfies
   `|E(G[S])| * |V| ^ (1 + α) ≤ |E(G)| * |S| ^ (1 + α)`. We provide the definitional and division
   characterizations, isomorphism invariance (`SimpleGraph.Iso.isAlphaMaximal_iff`), and nontrivial
   positive and negative witnesses (`SimpleGraph.isAlphaMaximal_completeGraph`,
   `SimpleGraph.isAlphaMaximal_completeGraph_fin_three`,
   `SimpleGraph.not_isAlphaMaximal_singleEdge_fin_three`).
2. **Existence of $\alpha$-maximal subgraphs (`SimpleGraph.exists_induce_isAlphaMaximal`)**: every
   nonempty finite simple graph contains a nonempty $\alpha$-maximal induced subgraph of at least
   the same normalized density.
3. **Tomon's edge-expansion lemma (`SimpleGraph.IsAlphaMaximal.quarter_le_density`,
   `SimpleGraph.IsAlphaMaximal.cut_card_ge`)**: for `0 < α < 1`, every $\alpha$-maximal graph
   with `|E(G)| = C * |V| ^ (1 + α)` satisfies `C ≥ 1 / 4` whenever `|E(G)| > 0`, and has cut
   size at least `|S| * α * C * |V| ^ α / 4` across every subset `S` of size at most `|V| / 2`.
4. **Bounded-maximum-degree expander subgraph
   (`SimpleGraph.exists_boundedMaxDegree_expander_subgraph`)**: when `1000 ≤ D ≤ C₁ / 1000` and
   `|E(G)| ≥ C₁ * |V| ^ (3 / 2)`, deleting edges incident to high-degree vertices from a
   `(1 / 2)`-maximal induced subgraph produces a subgraph `H` on `m ≥ 2` vertices with
   `|E(H)| = C * m ^ (3 / 2)` (`C ≥ C₁ / 2`), maximum degree at most `C * D * m ^ (1 / 2)`,
   sublinear local density `|E(H[T])| ≤ 2 * C * |T| ^ (3 / 2)`, and edge expansion
   `e_H(T, Tᶜ) ≥ |T| * C * m ^ (1 / 2) / 16` for all sets `T` with `1000 * m / D ≤ |T| ≤ m / 2`.

## Main declarations

* `SimpleGraph.IsAlphaMaximal`, `SimpleGraph.isAlphaMaximal_def`,
  `SimpleGraph.isAlphaMaximal_iff`, `SimpleGraph.isAlphaMaximal_iff_div_le`,
  `SimpleGraph.IsAlphaMaximal.card_edgeFinset_induce_le`, `SimpleGraph.Iso.isAlphaMaximal_iff`:
  $\alpha$-maximal graph predicate and core API.
* `SimpleGraph.isAlphaMaximal_completeGraph`,
  `SimpleGraph.isAlphaMaximal_completeGraph_fin_three`,
  `SimpleGraph.not_isAlphaMaximal_singleEdge_fin_three`: nontrivial positive and negative
  witnesses for `IsAlphaMaximal`.
* `SimpleGraph.exists_induce_isAlphaMaximal`: existence of a nonempty $\alpha$-maximal induced
  subgraph.
* `SimpleGraph.IsAlphaMaximal.quarter_le_density`, `SimpleGraph.IsAlphaMaximal.cut_card_ge`:
  Tomon's density lower bound and edge-expansion inequality for $\alpha$-maximal graphs.
* `SimpleGraph.exists_boundedMaxDegree_expander_subgraph`: Bradač–Methuku–Sudakov
  bounded-maximum-degree expander subgraph lemma.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Alpha-maximal graphs -/

section IsAlphaMaximal

variable {V W : Type*}

/-- A finite simple graph `G` on `V` is `α`-maximal if every induced subgraph `G[S]` satisfies
`|E(G[S])| * |V| ^ (1 + α) ≤ |E(G)| * |S| ^ (1 + α)`, which avoids division by zero when `S`
is empty. -/
@[expose]
def IsAlphaMaximal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Prop :=
  ∀ S : Finset V,
    ((G.induce (S : Set V)).edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ (1 + α) ≤
      (G.edgeFinset.card : ℝ) * (S.card : ℝ) ^ (1 + α)

theorem isAlphaMaximal_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.IsAlphaMaximal α =
      ∀ S : Finset V,
        ((G.induce (S : Set V)).edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ (1 + α) ≤
          (G.edgeFinset.card : ℝ) * (S.card : ℝ) ^ (1 + α) :=
  rfl

theorem isAlphaMaximal_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.IsAlphaMaximal α ↔
      ∀ S : Finset V,
        ((G.induce (S : Set V)).edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ (1 + α) ≤
          (G.edgeFinset.card : ℝ) * (S.card : ℝ) ^ (1 + α) :=
  Iff.rfl

/-- On a nonempty vertex type, for `0 < α`, `G` is `α`-maximal iff every nonempty subset `S` has
normalized edge density `|E(G[S])| / |S| ^ (1 + α)` at most `|E(G)| / |V| ^ (1 + α)`. -/
theorem isAlphaMaximal_iff_div_le [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α) :
    G.IsAlphaMaximal α ↔
      ∀ S : Finset V, S.Nonempty →
        ((G.induce (S : Set V)).edgeFinset.card : ℝ) / (S.card : ℝ) ^ (1 + α) ≤
          (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ^ (1 + α) := by
  have hn0 : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) ^ (1 + α) := by positivity
  constructor
  · intro h S hS
    have hSc : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    have hs : (0 : ℝ) < (S.card : ℝ) ^ (1 + α) := by positivity
    rw [div_le_div_iff₀ hs hn]
    exact h S
  · intro h S
    by_cases hS : S.Nonempty
    · have hSc : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
      have hs : (0 : ℝ) < (S.card : ℝ) ^ (1 + α) := by positivity
      exact (div_le_div_iff₀ hs hn).mp (h S hS)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      have hempty : (G.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
        ext e
        rcases e with ⟨⟨_, ha⟩, _⟩
        simp at ha
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
      have h0 : (0 : ℝ) ^ (1 + α) = 0 := Real.zero_rpow (by linarith)
      simp [h0]

/-- If `G` is `α`-maximal on a nonempty finite vertex set with `|E(G)| = C * |V| ^ (1 + α)`, then
every induced subgraph `G[S]` has at most `C * |S| ^ (1 + α)` edges. -/
theorem IsAlphaMaximal.card_edgeFinset_induce_le [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α C : ℝ} (hG : G.IsAlphaMaximal α)
    (hC : (G.edgeFinset.card : ℝ) = C * (Fintype.card V : ℝ) ^ (1 + α)) (S : Finset V) :
    ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + α) := by
  have hn0 : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) ^ (1 + α) := by positivity
  have hS := hG S
  rw [hC] at hS
  have hS' : ((G.induce (S : Set V)).edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ (1 + α) ≤
      (C * (S.card : ℝ) ^ (1 + α)) * (Fintype.card V : ℝ) ^ (1 + α) := by
    linarith [hS]
  exact le_of_mul_le_mul_right hS' hn

private lemma Iso.isAlphaMaximal_imp [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G') {α : ℝ}
    (hG' : G'.IsAlphaMaximal α) : G.IsAlphaMaximal α := by
  classical
  intro S
  let S' : Finset W := S.map e.toEquiv.toEmbedding
  have hcardV : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hcardE : G.edgeFinset.card = G'.edgeFinset.card := e.card_edgeFinset_eq
  have hS'card : S'.card = S.card := Finset.card_map _
  let eInd : G.induce (S : Set V) ≃g G'.induce (S' : Set W) :=
    { toFun := fun v ↦ ⟨e v.1, Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩
      invFun := fun w ↦ ⟨e.symm w.1, by
        rcases Finset.mem_map.mp w.2 with ⟨x, hx, hfx⟩
        have hfx' : e.symm w.1 = x := e.symm_apply_eq.mpr hfx.symm
        simpa [hfx'] using hx⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
      map_rel_iff' := fun {u v} ↦ e.map_rel_iff }
  have hIndCard : (G.induce (S : Set V)).edgeFinset.card =
      (G'.induce (S' : Set W)).edgeFinset.card :=
    eInd.card_edgeFinset_eq
  simpa [hcardV, hcardE, hS'card, hIndCard] using hG' S'

/-- Being `α`-maximal is invariant under graph isomorphism. -/
theorem Iso.isAlphaMaximal_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G') {α : ℝ} :
    G.IsAlphaMaximal α ↔ G'.IsAlphaMaximal α :=
  ⟨fun h ↦ Iso.isAlphaMaximal_imp e.symm h, fun h ↦ Iso.isAlphaMaximal_imp e h⟩

/-- Every finite complete graph is `α`-maximal for `α ≤ 1`. -/
theorem isAlphaMaximal_completeGraph [Fintype V] [DecidableEq V] {α : ℝ} (hα1 : α ≤ 1) :
    (completeGraph V).IsAlphaMaximal α := by
  intro S
  let s : ℕ := S.card
  let n : ℕ := Fintype.card V
  have hs_le_n : s ≤ n := Finset.card_le_univ S
  have hE_G : (completeGraph V).edgeFinset.card = n.choose 2 := by
    simpa [n] using (card_edgeFinset_top_eq_card_choose_two (V := V))
  have hE_S : ((completeGraph V).induce (S : Set V)).edgeFinset.card = s.choose 2 := by
    let eS : (completeGraph V).induce (S : Set V) ≃g completeGraph S :=
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {u v} ↦ Subtype.ext_iff.ne }
    rw [eS.card_edgeFinset_eq, card_edgeFinset_top_eq_card_choose_two (V := S),
      Fintype.card_coe]
  rw [hE_G, hE_S]
  by_cases hs2 : s < 2
  · have hch : s.choose 2 = 0 := Nat.choose_eq_zero_of_lt hs2
    rw [hch, Nat.cast_zero, zero_mul]
    positivity
  · have hs_ge2 : 2 ≤ s := by omega
    have hn_ge2 : 2 ≤ n := hs_ge2.trans hs_le_n
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hch_s : ((s.choose 2 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right, Nat.cast_div_charZero]
      · simp [Nat.cast_sub (by omega : 1 ≤ s)]
      · exact (Nat.even_mul_pred_self s).two_dvd
    have hch_n : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right, Nat.cast_div_charZero]
      · simp [Nat.cast_sub (by omega : 1 ≤ n)]
      · exact (Nat.even_mul_pred_self n).two_dvd
    rw [hch_s, hch_n]
    have hratio_nonneg : 0 ≤ (s : ℝ) / (n : ℝ) := by positivity
    have hratio_le1 : (s : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hs_le_n)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
      linarith
    have hstep1 : ((s : ℝ) - 1) / ((n : ℝ) - 1) ≤ (s : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hn1 hn_pos]
      have hsn : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le_n
      linarith
    have hstep2 : (s : ℝ) / (n : ℝ) ≤ ((s : ℝ) / (n : ℝ)) ^ α :=
      Real.self_le_rpow_of_le_one hratio_nonneg hratio_le1 hα1
    have hstep3 : ((s : ℝ) - 1) / ((n : ℝ) - 1) ≤ (s : ℝ) ^ α / (n : ℝ) ^ α := by
      rw [← Real.div_rpow hs_pos.le hn_pos.le]
      exact hstep1.trans hstep2
    have hmul : ((s : ℝ) - 1) * (n : ℝ) ^ α ≤ ((n : ℝ) - 1) * (s : ℝ) ^ α := by
      have h := (div_le_div_iff₀ hn1 (by positivity)).mp hstep3
      linarith
    have hpow_s : (s : ℝ) ^ (1 + α) = (s : ℝ) * (s : ℝ) ^ α := by
      rw [Real.rpow_add hs_pos, Real.rpow_one]
    have hpow_n : (n : ℝ) ^ (1 + α) = (n : ℝ) * (n : ℝ) ^ α := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    rw [hpow_s, hpow_n]
    calc
      (s : ℝ) * ((s : ℝ) - 1) / 2 * ((n : ℝ) * (n : ℝ) ^ α)
          = ((s : ℝ) * (n : ℝ) / 2) * (((s : ℝ) - 1) * (n : ℝ) ^ α) := by ring
      _ ≤ ((s : ℝ) * (n : ℝ) / 2) * (((n : ℝ) - 1) * (s : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (n : ℝ) * ((n : ℝ) - 1) / 2 * ((s : ℝ) * (s : ℝ) ^ α) := by ring

/-- Positive nontrivial witness: the triangle `K₃` is `(1 / 2)`-maximal. -/
theorem isAlphaMaximal_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsAlphaMaximal ((1 : ℝ) / 2) :=
  isAlphaMaximal_completeGraph (by norm_num)

/-- Negative nontrivial witness: a graph on `Fin 3` with a single edge `s(0, 1)` is not
`(1 / 2)`-maximal, because its `2`-vertex induced subgraph on `{0, 1}` already spans that edge. -/
theorem not_isAlphaMaximal_singleEdge_fin_three :
    ¬ (SimpleGraph.edge (0 : Fin 3) 1).IsAlphaMaximal ((1 : ℝ) / 2) := by
  intro h
  let S : Finset (Fin 3) := {0, 1}
  have hS := h S
  have hne : (0 : Fin 3) ≠ 1 := by decide
  have hEG : ∀ inst : Fintype (SimpleGraph.edge (0 : Fin 3) 1).edgeSet,
      (@edgeFinset _ (SimpleGraph.edge (0 : Fin 3) 1) inst).card = 1 := fun inst ↦ by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, edgeSet_edge_of_ne hne, Set.ncard_singleton]
  have h0S : (0 : Fin 3) ∈ S := by simp [S]
  have h1S : (1 : Fin 3) ∈ S := by simp [S]
  have hES : ∀ inst : Fintype ((SimpleGraph.edge (0 : Fin 3) 1).induce (S : Set (Fin 3))).edgeSet,
      (@edgeFinset _ ((SimpleGraph.edge (0 : Fin 3) 1).induce (S : Set (Fin 3))) inst).card =
        1 := fun inst ↦ by
    rw [edgeFinset_card, Fintype.card_eq_one_iff]
    refine ⟨⟨s(⟨0, h0S⟩, ⟨1, h1S⟩), by simp⟩, fun ⟨e, he⟩ ↦ ?_⟩
    rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [mem_edgeSet, comap_adj, Function.Embedding.coe_subtype, edge_adj] at he
    apply Subtype.ext
    simp only [Sym2.eq_iff, Subtype.mk.injEq]
    fin_cases a <;> fin_cases b <;> simp at he ⊢
  have hScard : S.card = 2 := by decide
  have hEG1 : ∀ (inst : Fintype (SimpleGraph.edge (0 : Fin 3) 1).edgeSet),
      ((@edgeFinset _ (SimpleGraph.edge (0 : Fin 3) 1) inst).card : ℝ) = 1 :=
    fun inst ↦ by exact_mod_cast hEG inst
  have hES1 :
      ∀ (inst : Fintype ((SimpleGraph.edge (0 : Fin 3) 1).induce (S : Set (Fin 3))).edgeSet),
      ((@edgeFinset _ ((SimpleGraph.edge (0 : Fin 3) 1).induce (S : Set (Fin 3))) inst).card :
        ℝ) = 1 :=
    fun inst ↦ by exact_mod_cast hES inst
  simp only [hEG1, hES1, hScard, Fintype.card_fin] at hS
  norm_num at hS
  have hlt : ((2 : ℝ) ^ ((3 : ℝ) / 2)) < (3 : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  linarith

end IsAlphaMaximal

/-! ### Existence of an alpha-maximal induced subgraph -/

section Existence

variable {V : Type*}

private def induceFinsetIso {G : SimpleGraph V} {S : Finset V} (T : Finset S) :
    (G.induce (S : Set V)).induce (T : Set S) ≃g
      G.induce ((T.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) where
  toFun v := ⟨v.1.1, Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩
  invFun w := ⟨⟨w.1, by
    rcases Finset.mem_map.mp w.2 with ⟨x, _, hwx⟩
    exact hwx ▸ x.2⟩, by
    rcases Finset.mem_map.mp w.2 with ⟨x, hx, hwx⟩
    have hsub : (⟨w.1, by
      rcases Finset.mem_map.mp w.2 with ⟨y, _, hwy⟩
      exact hwy ▸ y.2⟩ : S) = x := Subtype.ext hwx.symm
    simpa [hsub] using hx⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_rel_iff' := Iff.rfl

/-- Every nonempty finite simple graph `G` contains a nonempty `α`-maximal induced subgraph `G[S]`
whose normalized density is at least that of `G`. -/
theorem exists_induce_isAlphaMaximal [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α) :
    ∃ S : Finset V, S.Nonempty ∧ (G.induce (S : Set V)).IsAlphaMaximal α ∧
      (G.edgeFinset.card : ℝ) * (S.card : ℝ) ^ (1 + α) ≤
        ((G.induce (S : Set V)).edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ (1 + α) := by
  classical
  let cand : Finset (Finset V) := Finset.univ.filter Finset.Nonempty
  let f : Finset V → ℝ := fun T ↦
    ((G.induce (T : Set V)).edgeFinset.card : ℝ) / (T.card : ℝ) ^ (1 + α)
  have huniv_mem : (Finset.univ : Finset V) ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image cand f ⟨Finset.univ, huniv_mem⟩
  have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS_mem).2
  have hS_card_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
  have hS_pow : (0 : ℝ) < (S.card : ℝ) ^ (1 + α) := by positivity
  have hS_nonempty_type : Nonempty S := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
  refine ⟨S, hS_ne, ?_, ?_⟩
  · rw [isAlphaMaximal_iff_div_le _ hα]
    intro T hT
    let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let T' : Finset V := T.map emb
    have hT'_ne : T'.Nonempty := by
      obtain ⟨x, hx⟩ := hT
      exact ⟨emb x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
    have hT'_mem : T' ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'_ne⟩
    have hT'_card : T'.card = T.card := Finset.card_map _
    have hIndCard : ((G.induce (S : Set V)).induce (T : Set S)).edgeFinset.card =
        (G.induce (T' : Set V)).edgeFinset.card :=
      (induceFinsetIso T).card_edgeFinset_eq
    have hmax := hS_max T' hT'_mem
    dsimp only [f] at hmax
    rw [← hIndCard, hT'_card] at hmax
    simpa [Fintype.card_coe] using hmax
  · have hmax := hS_max Finset.univ huniv_mem
    dsimp only [f] at hmax
    let eU : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [eU.card_edgeFinset_eq, Finset.card_univ] at hmax
    have hn0 : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    have hn_pow : (0 : ℝ) < (Fintype.card V : ℝ) ^ (1 + α) := by positivity
    exact (div_le_div_iff₀ hn_pow hS_pow).mp hmax

end Existence

/-! ### Tomon's edge-expansion lemma for alpha-maximal graphs -/

section EdgeExpansion

variable {V : Type*}

/-- Any `α`-maximal graph (`0 < α < 1`) with at least one edge and
`|E(G)| = C * |V| ^ (1 + α)` satisfies `1 / 4 ≤ C`. -/
theorem IsAlphaMaximal.quarter_le_density [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hG : G.IsAlphaMaximal α)
    (hE_pos : 0 < G.edgeFinset.card)
    (hC : (G.edgeFinset.card : ℝ) = C * (Fintype.card V : ℝ) ^ (1 + α)) :
    (1 / 4 : ℝ) ≤ C := by
  classical
  obtain ⟨e, he⟩ := Finset.card_pos.mp hE_pos
  rcases e with ⟨u, v⟩
  have hadj : G.Adj u v := mem_edgeFinset.mp he
  have huv : u ≠ v := G.ne_of_adj hadj
  have hne : Nonempty V := ⟨u⟩
  let S : Finset V := {u, v}
  have hScard : S.card = 2 := Finset.card_pair huv
  have huS : u ∈ S := by simp [S]
  have hvS : v ∈ S := by simp [S]
  have hES_pos : 1 ≤ (G.induce (S : Set V)).edgeFinset.card := by
    refine Finset.card_pos.mpr ⟨s(⟨u, huS⟩, ⟨v, hvS⟩), ?_⟩
    simpa [mem_edgeFinset] using hadj
  have hle : (1 : ℝ) ≤ C * (2 : ℝ) ^ (1 + α) := by
    have h1 : (1 : ℝ) ≤ ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by exact_mod_cast hES_pos
    have h2 := hG.card_edgeFinset_induce_le hC S
    rw [hScard] at h2
    exact h1.trans h2
  have hC_pos : 0 ≤ C := by
    have hn0 : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    have hn : (0 : ℝ) < (Fintype.card V : ℝ) ^ (1 + α) := by positivity
    have hE' : (0 : ℝ) < C * (Fintype.card V : ℝ) ^ (1 + α) := by
      rw [← hC]
      exact_mod_cast hE_pos
    nlinarith
  have h2pow : (2 : ℝ) ^ (1 + α) ≤ 4 := by
    calc
      (2 : ℝ) ^ (1 + α) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hmul : C * (2 : ℝ) ^ (1 + α) ≤ C * 4 := mul_le_mul_of_nonneg_left h2pow hC_pos
  linarith

private lemma card_edgeFinset_eq_induce_add_between [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.edgeFinset.card =
      (G.induce (S : Set V)).edgeFinset.card +
      (G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.card +
      (G.between (S : Set V) (S : Set V)ᶜ).edgeFinset.card := by
  let imgS := (G.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let imgSc := (G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let imgB := (G.between (S : Set V) (S : Set V)ᶜ).edgeFinset
  have hcS : imgS.card = (G.induce (S : Set V)).edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcSc : imgSc.card = (G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hmemS : ∀ u v : V, s(u, v) ∈ imgS ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
    intro u v
    simp only [imgS, Finset.mem_image, mem_edgeFinset]
    constructor
    · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hadj, heq⟩
      change s(a, b) = s(u, v) at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, ha, hb⟩
      · exact ⟨hadj.symm, hb, ha⟩
    · rintro ⟨hadj, hu, hv⟩
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl⟩
  have hmemSc : ∀ u v : V, s(u, v) ∈ imgSc ↔ G.Adj u v ∧ u ∉ S ∧ v ∉ S := by
    intro u v
    simp only [imgSc, Finset.mem_image, mem_edgeFinset]
    constructor
    · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hadj, heq⟩
      change s(a, b) = s(u, v) at heq
      rw [Finset.mem_coe, Finset.mem_compl] at ha hb
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, ha, hb⟩
      · exact ⟨hadj.symm, hb, ha⟩
    · rintro ⟨hadj, hu, hv⟩
      exact ⟨s(⟨u, Finset.mem_compl.mpr hu⟩, ⟨v, Finset.mem_compl.mpr hv⟩), hadj, rfl⟩
  have hmemB : ∀ u v : V,
      s(u, v) ∈ imgB ↔ G.Adj u v ∧ (u ∈ S ∧ v ∉ S ∨ u ∉ S ∧ v ∈ S) := by
    intro u v
    simp [imgB, mem_edgeFinset, between_adj]
  have hd_SSc : Disjoint imgS imgSc := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    rcases e with ⟨u, v⟩
    rw [hmemS] at he1
    rw [hmemSc] at he2
    exact he2.2.1 he1.2.1
  have hd_SB : Disjoint imgS imgB := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    rcases e with ⟨u, v⟩
    rw [hmemS] at he1
    rw [hmemB] at he2
    rcases he2.2 with ⟨_, hv⟩ | ⟨hu, _⟩
    · exact hv he1.2.2
    · exact hu he1.2.1
  have hd_ScB : Disjoint imgSc imgB := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    rcases e with ⟨u, v⟩
    rw [hmemSc] at he1
    rw [hmemB] at he2
    rcases he2.2 with ⟨hu, _⟩ | ⟨_, hv⟩
    · exact he1.2.1 hu
    · exact he1.2.2 hv
  have hunion : G.edgeFinset = imgS ∪ imgSc ∪ imgB := by
    ext e
    rcases e with ⟨u, v⟩
    rw [Finset.mem_union, Finset.mem_union, hmemS, hmemSc, hmemB, mem_edgeFinset, mem_edgeSet]
    constructor
    · intro hadj
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · exact Or.inl (Or.inl ⟨hadj, hu, hv⟩)
      · exact Or.inr ⟨hadj, Or.inl ⟨hu, hv⟩⟩
      · exact Or.inr ⟨hadj, Or.inr ⟨hu, hv⟩⟩
      · exact Or.inl (Or.inr ⟨hadj, hu, hv⟩)
    · rintro ((h | h) | h) <;> exact h.1
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_SB, hd_ScB⟩),
    Finset.card_union_of_disjoint hd_SSc, hcS, hcSc]

/-- **Tomon's Edge-Expansion Lemma**: if `G` is `α`-maximal (`0 < α < 1`) with
`|E(G)| = C * |V| ^ (1 + α)`, then every subset `S` with `2 * |S| ≤ |V|` has at least
`|S| * (α * C * |V| ^ α / 4)` cut edges to `Sᶜ`. -/
theorem IsAlphaMaximal.cut_card_ge [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hG : G.IsAlphaMaximal α)
    (hC : (G.edgeFinset.card : ℝ) = C * (Fintype.card V : ℝ) ^ (1 + α)) (S : Finset V)
    (hS_half : 2 * S.card ≤ Fintype.card V) :
    (S.card : ℝ) * (α * C * (Fintype.card V : ℝ) ^ α / 4) ≤
      ((G.between (S : Set V) (S : Set V)ᶜ).edgeFinset.card : ℝ) := by
  by_cases hS0 : S.card = 0
  · rw [hS0, Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _
  · have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
    let n : ℕ := Fintype.card V
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega : 0 < n)
    have hC_nonneg : 0 ≤ C := by
      have hEnn : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
      rw [hC] at hEnn
      have hnp : (0 : ℝ) < (n : ℝ) ^ (1 + α) := by positivity
      exact nonneg_of_mul_nonneg_left hEnn hnp
    have hsplit : (G.edgeFinset.card : ℝ) =
        ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
        ((G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) +
        ((G.between (S : Set V) (S : Set V)ᶜ).edgeFinset.card : ℝ) := by
      exact_mod_cast card_edgeFinset_eq_induce_add_between G S
    have hES := hG.card_edgeFinset_induce_le hC S
    have hESc := hG.card_edgeFinset_induce_le hC (Sᶜ)
    have hcard_sum : S.card + Sᶜ.card = n := Finset.card_add_card_compl S
    have hSc_ge_S : S.card ≤ Sᶜ.card := by omega
    have hSc_pos : (0 : ℝ) < (Sᶜ.card : ℝ) := by exact_mod_cast (by omega : 0 < Sᶜ.card)
    have hSc_half : (n : ℝ) / 2 ≤ (Sᶜ.card : ℝ) := by
      have : (n : ℝ) ≤ 2 * (Sᶜ.card : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * Sᶜ.card)
      linarith
    have hn_eq : (n : ℝ) = (Sᶜ.card : ℝ) * (1 + (S.card : ℝ) / (Sᶜ.card : ℝ)) := by
      have h1 : (n : ℝ) = (S.card : ℝ) + (Sᶜ.card : ℝ) := by exact_mod_cast hcard_sum.symm
      rw [h1]
      field_simp [hSc_pos.ne']
      ring
    have hnn : 0 ≤ (S.card : ℝ) / (Sᶜ.card : ℝ) := by positivity
    have hbern : 1 + (1 + α) * ((S.card : ℝ) / (Sᶜ.card : ℝ)) ≤
        (1 + (S.card : ℝ) / (Sᶜ.card : ℝ)) ^ (1 + α) :=
      one_add_mul_self_le_rpow_one_add (by linarith) (by linarith)
    have hpow_n : ((Sᶜ.card : ℝ) ^ (1 + α) +
        (1 + α) * (S.card : ℝ) * (Sᶜ.card : ℝ) ^ α) ≤ (n : ℝ) ^ (1 + α) := by
      have hmul : (Sᶜ.card : ℝ) ^ (1 + α) * (1 + (1 + α) * ((S.card : ℝ) / (Sᶜ.card : ℝ))) ≤
          (Sᶜ.card : ℝ) ^ (1 + α) * (1 + (S.card : ℝ) / (Sᶜ.card : ℝ)) ^ (1 + α) :=
        mul_le_mul_of_nonneg_left hbern (by positivity)
      rw [← Real.mul_rpow hSc_pos.le (by positivity), ← hn_eq] at hmul
      have hsimp : (Sᶜ.card : ℝ) ^ (1 + α) * (1 + (1 + α) * ((S.card : ℝ) / (Sᶜ.card : ℝ))) =
          (Sᶜ.card : ℝ) ^ (1 + α) + (1 + α) * (S.card : ℝ) * (Sᶜ.card : ℝ) ^ α := by
        rw [Real.rpow_add hSc_pos, Real.rpow_one]
        field_simp [hSc_pos.ne']
      linarith [hmul, hsimp]
    have hS_pow_le : (S.card : ℝ) ^ (1 + α) ≤ (S.card : ℝ) * (Sᶜ.card : ℝ) ^ α := by
      rw [Real.rpow_add hS_pos, Real.rpow_one]
      have hSc_rpow : (S.card : ℝ) ^ α ≤ (Sᶜ.card : ℝ) ^ α :=
        Real.rpow_le_rpow hS_pos.le (by exact_mod_cast hSc_ge_S) hα0.le
      exact mul_le_mul_of_nonneg_left hSc_rpow hS_pos.le
    have hhalf_pow : (n : ℝ) ^ α / 4 ≤ (Sᶜ.card : ℝ) ^ α := by
      have h2le : (2 : ℝ) ^ α ≤ 4 := by
        calc
          (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
          _ = 2 := Real.rpow_one 2
          _ ≤ 4 := by norm_num
      have hndiv : ((n : ℝ) / 2) ^ α ≤ (Sᶜ.card : ℝ) ^ α :=
        Real.rpow_le_rpow (by positivity) hSc_half hα0.le
      rw [Real.div_rpow hn_pos.le (by norm_num)] at hndiv
      have hnα_nn : 0 ≤ (n : ℝ) ^ α := by positivity
      have h2α_pos : 0 < (2 : ℝ) ^ α := by positivity
      have hdiv4 : (n : ℝ) ^ α / 4 ≤ (n : ℝ) ^ α / (2 : ℝ) ^ α :=
        div_le_div_of_nonneg_left hnα_nn h2α_pos h2le
      exact hdiv4.trans hndiv
    have hcut_lb : C * ((n : ℝ) ^ (1 + α) - (Sᶜ.card : ℝ) ^ (1 + α) - (S.card : ℝ) ^ (1 + α)) ≤
        ((G.between (S : Set V) (S : Set V)ᶜ).edgeFinset.card : ℝ) := by
      linarith [hsplit, hC, hES, hESc]
    have hdiff_lb : (S.card : ℝ) * (α * (n : ℝ) ^ α / 4) ≤
        (n : ℝ) ^ (1 + α) - (Sᶜ.card : ℝ) ^ (1 + α) - (S.card : ℝ) ^ (1 + α) := by
      calc
        (S.card : ℝ) * (α * (n : ℝ) ^ α / 4)
            = α * (S.card : ℝ) * ((n : ℝ) ^ α / 4) := by ring
        _ ≤ α * (S.card : ℝ) * (Sᶜ.card : ℝ) ^ α :=
            mul_le_mul_of_nonneg_left hhalf_pow (by positivity)
        _ = (1 + α) * (S.card : ℝ) * (Sᶜ.card : ℝ) ^ α - (S.card : ℝ) * (Sᶜ.card : ℝ) ^ α := by
            ring
        _ ≤ (n : ℝ) ^ (1 + α) - (Sᶜ.card : ℝ) ^ (1 + α) - (S.card : ℝ) ^ (1 + α) := by
            linarith [hpow_n, hS_pow_le]
    calc
      (S.card : ℝ) * (α * C * (n : ℝ) ^ α / 4)
          = C * ((S.card : ℝ) * (α * (n : ℝ) ^ α / 4)) := by ring
      _ ≤ C * ((n : ℝ) ^ (1 + α) - (Sᶜ.card : ℝ) ^ (1 + α) - (S.card : ℝ) ^ (1 + α)) :=
          mul_le_mul_of_nonneg_left hdiff_lb hC_nonneg
      _ ≤ ((G.between (S : Set V) (S : Set V)ᶜ).edgeFinset.card : ℝ) := hcut_lb

end EdgeExpansion

/-! ### Bounded-maximum-degree expander subgraph lemma -/

section BoundedMaxDegreeExpander

variable {V : Type*}

private lemma sum_degree_le_two_mul_card_incident [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) :
    ∑ u ∈ U, H.degree u ≤ 2 * (H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e).card := by
  let F := H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e
  have hdeg : ∀ u ∈ U, H.degree u = ∑ e ∈ F, (if u ∈ e then 1 else 0) := by
    intro u hu
    rw [← H.card_incidenceFinset_eq_degree, H.incidenceFinset_eq_filter, ← Finset.card_filter]
    congr 1
    ext e
    simp only [F, Finset.mem_filter, mem_edgeFinset]
    exact ⟨fun ⟨he, hue⟩ ↦ ⟨⟨he, u, hu, hue⟩, hue⟩, fun ⟨⟨he, _⟩, hue⟩ ↦ ⟨he, hue⟩⟩
  rw [Finset.sum_congr rfl hdeg, Finset.sum_comm]
  have hle : ∀ e ∈ F, (∑ u ∈ U, if u ∈ e then 1 else 0) ≤ 2 := by
    intro e he
    have heE : e ∈ H.edgeFinset := (Finset.mem_filter.mp he).1
    have h2 : e.toFinset.card = 2 := H.card_toFinset_mem_edgeFinset ⟨e, heE⟩
    calc
      (∑ u ∈ U, if u ∈ e then 1 else 0) = (U.filter (· ∈ e)).card := by
        rw [Finset.card_filter]
      _ ≤ e.toFinset.card := Finset.card_le_card fun u hu ↦ by
        simpa using (Finset.mem_filter.mp hu).2
      _ = 2 := h2
  calc
    ∑ e ∈ F, ∑ u ∈ U, (if u ∈ e then 1 else 0) ≤ ∑ e ∈ F, 2 := Finset.sum_le_sum hle
    _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma exists_subset_powersetCard_incident_ge [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) {k : ℕ}
    (hk1 : 1 ≤ k) (hk_le : k ≤ (Uᶜ : Finset V).card) :
    ∃ W ∈ (Uᶜ : Finset V).powersetCard k,
      (H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e).card * k ≤
        Fintype.card V * (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card := by
  let F := H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e
  let Uc : Finset V := Uᶜ
  let P : Finset (Finset V) := Uc.powersetCard k
  let m : ℕ := Fintype.card V
  have hP_pos : 0 < P.card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hk_le
  have hUc_le_m : Uc.card ≤ m := Finset.card_le_univ Uc
  have h_ind_ge : ∀ W ∈ P,
      (F.filter fun e ↦ ∀ x ∈ e, x ∈ U ∪ W).card ≤
        (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card := by
    intro W _
    let img := (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.image (Sym2.map Subtype.val)
    have himg_card : img.card = (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card :=
      Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
    rw [← himg_card]
    refine Finset.card_le_card fun e he ↦ ?_
    rcases e with ⟨a, b⟩
    simp only [F, Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
    have ha : a ∈ U ∪ W := he.2 a (by simp)
    have hb : b ∈ U ∪ W := he.2 b (by simp)
    refine Finset.mem_image.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
    simpa [mem_edgeFinset] using he.1.1
  have hsum_eq : ∑ W ∈ P, (F.filter fun e ↦ ∀ x ∈ e, x ∈ U ∪ W).card =
      ∑ e ∈ F, (P.filter fun W ↦ ∀ x ∈ e, x ∈ U ∪ W).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have heach : ∀ e ∈ F, k * P.card ≤ m * (P.filter fun W ↦ ∀ x ∈ e, x ∈ U ∪ W).card := by
    intro e he
    rcases e with ⟨a, b⟩
    have hUab : a ∈ U ∨ b ∈ U := by
      rcases (Finset.mem_filter.mp he).2 with ⟨u, huU, hue⟩
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact Or.inl huU
      · exact Or.inr huU
    have hcount_mem : ∀ y ∈ Uc,
        (P.filter fun W ↦ y ∈ W).card = (Uc.card - 1).choose (k - 1) := by
      intro y hyUc
      have hbij : (P.filter fun W ↦ y ∈ W).card = ((Uc.erase y).powersetCard (k - 1)).card :=
        Finset.card_bij (fun W _ ↦ W.erase y)
          (fun W hW ↦ by
            rw [Finset.mem_filter, Finset.mem_powersetCard] at hW
            exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase y hW.1.1,
              by rw [Finset.card_erase_of_mem hW.2, hW.1.2]⟩)
          (fun W₁ hW₁ W₂ hW₂ heq ↦ by
            rw [Finset.mem_filter] at hW₁ hW₂
            rw [← Finset.insert_erase hW₁.2, ← Finset.insert_erase hW₂.2, heq])
          (fun T hT ↦ by
            rw [Finset.mem_powersetCard] at hT
            have hyT : y ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
            refine ⟨insert y T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.insert_subset hyUc (hT.1.trans (Finset.erase_subset _ _)),
                by rw [Finset.card_insert_of_notMem hyT, hT.2, Nat.sub_add_cancel hk1]⟩,
              Finset.mem_insert_self _ _⟩, Finset.erase_insert hyT⟩)
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hyUc]
    have hchoose : m * (Uc.card - 1).choose (k - 1) ≥ k * P.card := by
      have h1 : Uc.card * (Uc.card - 1).choose (k - 1) = Uc.card.choose k * k := by
        have h := Nat.add_one_mul_choose_eq (Uc.card - 1) (k - 1)
        rwa [Nat.sub_add_cancel (hk1.trans hk_le), Nat.sub_add_cancel hk1] at h
      calc
        k * P.card = Uc.card.choose k * k := by rw [Finset.card_powersetCard, mul_comm]
        _ = Uc.card * (Uc.card - 1).choose (k - 1) := h1.symm
        _ ≤ m * (Uc.card - 1).choose (k - 1) := Nat.mul_le_mul_right _ hUc_le_m
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · have hfilt : (P.filter fun W ↦ ∀ x ∈ s(a, b), x ∈ U ∪ W) = P := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_union, Sym2.mem_iff, and_iff_left_iff_imp]
        rintro _ x (rfl | rfl)
        · exact Or.inl haU
        · exact Or.inl hbU
      rw [hfilt]
      exact Nat.mul_le_mul_right P.card (hk_le.trans hUc_le_m)
    · have hbUc : b ∈ Uc := Finset.mem_compl.mpr hbU
      have hfilt : (P.filter fun W ↦ ∀ x ∈ s(a, b), x ∈ U ∪ W) = (P.filter fun W ↦ b ∈ W) := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_union, Sym2.mem_iff]
        constructor
        · rintro ⟨hW, h⟩
          exact ⟨hW, (h b (Or.inr rfl)).resolve_left hbU⟩
        · rintro ⟨hW, hbW⟩
          refine ⟨hW, fun x hx ↦ ?_⟩
          rcases hx with rfl | rfl
          · exact Or.inl haU
          · exact Or.inr hbW
      rw [hfilt, hcount_mem b hbUc]
      exact hchoose
    · have haUc : a ∈ Uc := Finset.mem_compl.mpr haU
      have hfilt : (P.filter fun W ↦ ∀ x ∈ s(a, b), x ∈ U ∪ W) = (P.filter fun W ↦ a ∈ W) := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_union, Sym2.mem_iff]
        constructor
        · rintro ⟨hW, h⟩
          exact ⟨hW, (h a (Or.inl rfl)).resolve_left haU⟩
        · rintro ⟨hW, haW⟩
          refine ⟨hW, fun x hx ↦ ?_⟩
          rcases hx with rfl | rfl
          · exact Or.inr haW
          · exact Or.inl hbU
      rw [hfilt, hcount_mem a haUc]
      exact hchoose
    · exact False.elim (hUab.elim haU hbU)
  have hsum_lb : F.card * k * P.card ≤
      m * ∑ W ∈ P, (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card := by
    calc
      F.card * k * P.card = ∑ e ∈ F, k * P.card := by
        rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ e ∈ F, m * (P.filter fun W ↦ ∀ x ∈ e, x ∈ U ∪ W).card := Finset.sum_le_sum heach
      _ = m * ∑ e ∈ F, (P.filter fun W ↦ ∀ x ∈ e, x ∈ U ∪ W).card := by
        rw [Finset.mul_sum]
      _ = m * ∑ W ∈ P, (F.filter fun e ↦ ∀ x ∈ e, x ∈ U ∪ W).card := by rw [hsum_eq]
      _ ≤ m * ∑ W ∈ P, (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card :=
        Nat.mul_le_mul_left m (Finset.sum_le_sum h_ind_ge)
  obtain ⟨W, hWP, hWmax⟩ := Finset.exists_max_image P
    (fun W ↦ (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card) (Finset.card_pos.mp hP_pos)
  have hmax_sum : ∑ W' ∈ P, (H.induce ((U ∪ W' : Finset V) : Set V)).edgeFinset.card ≤
      P.card * (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card := by
    calc
      ∑ W' ∈ P, (H.induce ((U ∪ W' : Finset V) : Set V)).edgeFinset.card
          ≤ ∑ W' ∈ P, (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card :=
        Finset.sum_le_sum hWmax
      _ = P.card * (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card := by
        rw [Finset.sum_const, smul_eq_mul]
  have hmul : P.card * (F.card * k) ≤
      P.card * (m * (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card) := by
    calc
      P.card * (F.card * k) = F.card * k * P.card := by ring
      _ ≤ m * ∑ W' ∈ P, (H.induce ((U ∪ W' : Finset V) : Set V)).edgeFinset.card := hsum_lb
      _ ≤ m * (P.card * (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card) :=
        Nat.mul_le_mul_left m hmax_sum
      _ = P.card * (m * (H.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card) := by ring
  exact ⟨W, hWP, Nat.le_of_mul_le_mul_left hmul hP_pos⟩

private lemma card_incident_edges_le [Fintype V] [Nonempty V] [DecidableEq V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj] {C₀ D : ℝ} (hC₀ : 0 < C₀) (hD : 1000 ≤ D)
    (hH₀_max : H₀.IsAlphaMaximal ((1 : ℝ) / 2))
    (hH₀_edges : (H₀.edgeFinset.card : ℝ) = 2 * C₀ * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) :
    let U : Finset V :=
      Finset.univ.filter (fun v : V ↦ C₀ * D * (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2) ≤
        (H₀.degree v : ℝ))
    ((H₀.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e).card : ℝ) ≤
      64 * C₀ * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) / D := by
  intro U
  let F := H₀.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e
  let t : ℕ := F.card
  let m : ℕ := Fintype.card V
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hD_pos : (0 : ℝ) < D := by linarith
  by_cases ht0 : t = 0
  · change (t : ℝ) ≤ 64 * C₀ * (m : ℝ) ^ ((3 : ℝ) / 2) / D
    rw [ht0, Nat.cast_zero]
    positivity
  · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    have ht_posR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have hU_ne : U.Nonempty := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp ht_pos
      rcases (Finset.mem_filter.mp he).2 with ⟨u, hu, _⟩
      exact ⟨u, hu⟩
    have hU_pos : 1 ≤ U.card := hU_ne.card_pos
    have hdeg_sum : (U.card : ℝ) * (C₀ * D * (m : ℝ) ^ ((1 : ℝ) / 2)) ≤ 2 * (t : ℝ) := by
      have h1 : (U.card : ℝ) * (C₀ * D * (m : ℝ) ^ ((1 : ℝ) / 2)) ≤
          ∑ u ∈ U, (H₀.degree u : ℝ) := by
        calc
          (U.card : ℝ) * (C₀ * D * (m : ℝ) ^ ((1 : ℝ) / 2))
              = ∑ u ∈ U, C₀ * D * (m : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ U, (H₀.degree u : ℝ) :=
            Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2
      have h2 : ∑ u ∈ U, (H₀.degree u : ℝ) ≤ 2 * (t : ℝ) := by
        exact_mod_cast sum_degree_le_two_mul_card_incident H₀ U
      exact h1.trans h2
    let s : ℝ := 2 * (t : ℝ) / (C₀ * D * (m : ℝ) ^ ((1 : ℝ) / 2))
    have hU_le_s : (U.card : ℝ) ≤ s := by
      have hden : 0 < C₀ * D * (m : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      exact (le_div_iff₀ hden).mpr hdeg_sum
    have hs_ge1 : 1 ≤ s := (by exact_mod_cast hU_pos : (1 : ℝ) ≤ (U.card : ℝ)).trans hU_le_s
    have ht_le_edges : (t : ℝ) ≤ 2 * C₀ * (m : ℝ) ^ ((3 : ℝ) / 2) := by
      have h1 : t ≤ H₀.edgeFinset.card := Finset.card_le_card (Finset.filter_subset _ _)
      exact (by exact_mod_cast h1 : (t : ℝ) ≤ (H₀.edgeFinset.card : ℝ)).trans_eq hH₀_edges
    have hs_le_m : s ≤ 4 * (m : ℝ) / D := by
      have hm32 : (m : ℝ) ^ ((3 : ℝ) / 2) = (m : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
      have hden : 0 < C₀ * D * (m : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      rw [div_le_div_iff₀ hden hD_pos]
      calc
        2 * (t : ℝ) * D ≤ 2 * (2 * C₀ * (m : ℝ) ^ ((3 : ℝ) / 2)) * D := by gcongr
        _ = 4 * (m : ℝ) * (C₀ * D * (m : ℝ) ^ ((1 : ℝ) / 2)) := by rw [hm32]; ring
    let k : ℕ := Nat.ceil (2 * s)
    have hk_lb : 2 * s ≤ (k : ℝ) := Nat.le_ceil (2 * s)
    have hk_ub : (k : ℝ) ≤ 3 * s := by
      have hceil : (k : ℝ) < 2 * s + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hk_ge1 : 1 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this.le
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
    have hUk_lt_m : (U.card : ℝ) + (k : ℝ) < (m : ℝ) := by
      have h4s : s ≤ 4 * (m : ℝ) / 1000 :=
        hs_le_m.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hD)
      linarith
    have hk_le_Uc : k ≤ (Uᶜ : Finset V).card := by
      have hUc : (Uᶜ : Finset V).card = m - U.card := by
        have := Finset.card_add_card_compl U
        omega
      have hUk : U.card + k ≤ m := by
        have : ((U.card + k : ℕ) : ℝ) ≤ (m : ℝ) := by
          push_cast
          exact hUk_lt_m.le
        exact_mod_cast this
      omega
    obtain ⟨W, hWP, hW_avg⟩ := exists_subset_powersetCard_incident_ge H₀ U hk_ge1 hk_le_Uc
    have hW_sub : W ⊆ Uᶜ := (Finset.mem_powersetCard.mp hWP).1
    have hW_card : W.card = k := (Finset.mem_powersetCard.mp hWP).2
    have hdisj : Disjoint U W := disjoint_compl_right.mono_right hW_sub
    have hQ_card : (U ∪ W).card = U.card + k := by
      rw [Finset.card_union_of_disjoint hdisj, hW_card]
    have hH₀_edges' : (H₀.edgeFinset.card : ℝ) =
        2 * C₀ * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / 2) := by
      rw [show (1 : ℝ) + (1 : ℝ) / 2 = (3 : ℝ) / 2 by norm_num]
      exact hH₀_edges
    have hH₀_Q := hH₀_max.card_edgeFinset_induce_le hH₀_edges' (U ∪ W)
    rw [show (1 : ℝ) + (1 : ℝ) / 2 = (3 : ℝ) / 2 by norm_num, hQ_card] at hH₀_Q
    have htk : (t : ℝ) * (k : ℝ) ≤ (m : ℝ) * (2 * C₀ * ((U.card + k : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) :=
      (by exact_mod_cast hW_avg : (t : ℝ) * (k : ℝ) ≤
        (m : ℝ) * ((H₀.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card : ℝ)).trans
        (mul_le_mul_of_nonneg_left hH₀_Q hm_pos.le)
    have hQ_le_sk : ((U.card + k : ℕ) : ℝ) ≤ s + (k : ℝ) := by
      push_cast
      linarith
    have hpow_sk : ((U.card + k : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ (s + (k : ℝ)) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hQ_le_sk (by norm_num)
    have htk2 : (t : ℝ) * (k : ℝ) ≤ (m : ℝ) * (2 * C₀ * (s + (k : ℝ)) ^ ((3 : ℝ) / 2)) :=
      htk.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_sk (by positivity))
        hm_pos.le)
    have hsq : ((t : ℝ) * (k : ℝ)) ^ 2 ≤
        ((m : ℝ) * (2 * C₀ * (s + (k : ℝ)) ^ ((3 : ℝ) / 2))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htk2 2
    have hrpow_sq : ((s + (k : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 = (s + (k : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast ((s + (k : ℝ)) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hpoly : (s + (k : ℝ)) ^ 3 ≤ 8 * (k : ℝ) ^ 2 * s := by
      have hfac : (s + (k : ℝ)) ^ 3 - 8 * (k : ℝ) ^ 2 * s =
          ((k : ℝ) - s) * ((k : ℝ) * ((k : ℝ) - 4 * s) - s ^ 2) := by ring
      have h1 : 0 ≤ (k : ℝ) - s := by linarith
      have h2 : (k : ℝ) * ((k : ℝ) - 4 * s) - s ^ 2 ≤ 0 := by
        have hk4s : (k : ℝ) - 4 * s ≤ -s := by linarith
        have hmul : (k : ℝ) * ((k : ℝ) - 4 * s) ≤ (k : ℝ) * (-s) :=
          mul_le_mul_of_nonneg_left hk4s hk_posR.le
        nlinarith
      linarith [mul_nonpos_of_nonneg_of_nonpos h1 h2]
    have hsq2 : (t : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤
        (m : ℝ) ^ 2 * (4 * C₀ ^ 2 * (8 * (k : ℝ) ^ 2 * s)) := by
      have hstep : ((m : ℝ) * (2 * C₀ * (s + (k : ℝ)) ^ ((3 : ℝ) / 2))) ^ 2 =
          (m : ℝ) ^ 2 * (4 * C₀ ^ 2 * ((s + (k : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2) := by ring
      rw [hstep, hrpow_sq] at hsq
      have hbound : (m : ℝ) ^ 2 * (4 * C₀ ^ 2 * (s + (k : ℝ)) ^ 3) ≤
          (m : ℝ) ^ 2 * (4 * C₀ ^ 2 * (8 * (k : ℝ) ^ 2 * s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by positivity)
      exact (by linarith [hsq] : (t : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ _).trans hbound
    have hs_subst : (m : ℝ) ^ 2 * (4 * C₀ ^ 2 * (8 * (k : ℝ) ^ 2 * s)) =
        (64 * C₀ * (m : ℝ) ^ ((3 : ℝ) / 2) / D) * (t : ℝ) * (k : ℝ) ^ 2 := by
      have hm2_eq : (m : ℝ) ^ 2 = (m : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hm_pos, show (3 : ℝ) / 2 + (1 : ℝ) / 2 = 2 by norm_num, Real.rpow_two]
      dsimp only [s]
      rw [hm2_eq]
      have hm12_ne : (m : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
      field_simp [hC₀.ne', hD_pos.ne', hm12_ne]
      ring
    rw [hs_subst] at hsq2
    have htk2_pos : 0 < (t : ℝ) * (k : ℝ) ^ 2 := by positivity
    have hfinal : (t : ℝ) * ((t : ℝ) * (k : ℝ) ^ 2) ≤
        (64 * C₀ * (m : ℝ) ^ ((3 : ℝ) / 2) / D) * ((t : ℝ) * (k : ℝ) ^ 2) := by
      linarith
    exact le_of_mul_le_mul_right hfinal htk2_pos

private lemma card_between_deleteEdges_ge [Fintype V] [DecidableEq V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj] (F : Finset (Sym2 V)) (T : Finset V) :
    (H₀.between (T : Set V) (T : Set V)ᶜ).edgeFinset.card ≤
      ((H₀.deleteEdges (F : Set (Sym2 V))).between (T : Set V) (T : Set V)ᶜ).edgeFinset.card +
        F.card := by
  have hsub : (H₀.between (T : Set V) (T : Set V)ᶜ).edgeFinset \ F ⊆
      ((H₀.deleteEdges (F : Set (Sym2 V))).between (T : Set V) (T : Set V)ᶜ).edgeFinset := by
    intro e he
    rw [Finset.mem_sdiff] at he
    rcases e with ⟨u, v⟩
    simp only [mem_edgeFinset, mem_edgeSet, between_adj, deleteEdges_adj, Finset.mem_coe] at he ⊢
    exact ⟨⟨he.1.1, he.2⟩, he.1.2⟩
  have hcard1 : (H₀.between (T : Set V) (T : Set V)ᶜ).edgeFinset.card ≤
      ((H₀.between (T : Set V) (T : Set V)ᶜ).edgeFinset \ F).card + F.card := by
    rw [Finset.card_sdiff_add_card]
    exact Finset.card_le_card Finset.subset_union_left
  have hcard2 := Finset.card_le_card hsub
  omega

/-- **Bradač–Methuku–Sudakov Bounded-Maximum-Degree Expander Subgraph Lemma**:
if `1000 ≤ D ≤ C₁ / 1000` and `G` is a finite simple graph on `n` vertices with at least
`C₁ * n ^ (3 / 2)` edges, then `G` contains a subgraph `H` on `m ≥ 2` vertices (`S : Finset V`,
`H ≤ G[S]`) and a constant `C ≥ C₁ / 2` (`0 < C`) such that:
- `|E(H)| = C * m ^ (3 / 2)`,
- `H.maxDegree ≤ C * D * m ^ (1 / 2)`,
- every subset `T ⊆ S` spans at most `2 * C * |T| ^ (3 / 2)` edges in `H`, and
- every subset `T ⊆ S` with `1000 * m / D ≤ |T| ≤ m / 2` has at least
  `|T| * (C * m ^ (1 / 2) / 16)` cut edges to `Tᶜ` in `H`. -/
theorem exists_boundedMaxDegree_expander_subgraph {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {C₁ D : ℝ}
    (hD_lo : 1000 ≤ D) (hDC₁ : D ≤ C₁ / 1000)
    (hE : C₁ * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) ≤ (G.edgeFinset.card : ℝ)) :
    ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj) (C : ℝ),
      2 ≤ S.card ∧ H ≤ G.induce (S : Set V) ∧ C₁ / 2 ≤ C ∧ 0 < C ∧
      (H.edgeFinset.card : ℝ) = C * (S.card : ℝ) ^ ((3 : ℝ) / 2) ∧
      (H.maxDegree : ℝ) ≤ C * D * (S.card : ℝ) ^ ((1 : ℝ) / 2) ∧
      (∀ T : Finset S,
        ((H.induce (T : Set S)).edgeFinset.card : ℝ) ≤ 2 * C * (T.card : ℝ) ^ ((3 : ℝ) / 2)) ∧
      (∀ T : Finset S,
        1000 * (S.card : ℝ) / D ≤ (T.card : ℝ) → (T.card : ℝ) ≤ (S.card : ℝ) / 2 →
          (T.card : ℝ) * (C * (S.card : ℝ) ^ ((1 : ℝ) / 2) / 16) ≤
            ((H.between (T : Set S) (T : Set S)ᶜ).edgeFinset.card : ℝ)) := by
  have hC₁_pos : 0 < C₁ := by linarith
  have hD_pos : 0 < D := by linarith
  obtain ⟨S, hS_ne, hH₀_max, hS_dense⟩ :=
    exists_induce_isAlphaMaximal G (α := (1 : ℝ) / 2) (by norm_num)
  have hS_type : Nonempty S := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
  let H₀ : SimpleGraph S := G.induce (S : Set V)
  let m : ℕ := S.card
  have hm_pos : 0 < m := hS_ne.card_pos
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hn_posR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hH₀_lb : C₁ * (m : ℝ) ^ ((3 : ℝ) / 2) ≤ (H₀.edgeFinset.card : ℝ) := by
    have h1 : C₁ * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) ^ ((3 : ℝ) / 2) ≤
        (H₀.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) := by
      have hmul : C₁ * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) ^ ((3 : ℝ) / 2) ≤
          (G.edgeFinset.card : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hE (by positivity)
      rw [show (1 : ℝ) + (1 : ℝ) / 2 = (3 : ℝ) / 2 by norm_num] at hS_dense
      exact hmul.trans hS_dense
    have hn32 : (0 : ℝ) < (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    exact le_of_mul_le_mul_right (by linarith [h1]) hn32
  have hH₀_pos : 0 < H₀.edgeFinset.card := by
    have : (0 : ℝ) < (H₀.edgeFinset.card : ℝ) := lt_of_lt_of_le (by positivity) hH₀_lb
    exact_mod_cast this
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : S.card = 1 := by omega
    have hch : H₀.edgeFinset.card ≤ (Fintype.card S).choose 2 :=
      H₀.card_edgeFinset_le_card_choose_two
    rw [Fintype.card_coe, hm1, Nat.choose_eq_zero_of_lt (by omega)] at hch
    omega
  let C₀ : ℝ := (H₀.edgeFinset.card : ℝ) / (2 * (m : ℝ) ^ ((3 : ℝ) / 2))
  have hC₀_ge : C₁ / 2 ≤ C₀ := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hH₀_lb]
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) hC₀_ge
  have hH₀_eq : (H₀.edgeFinset.card : ℝ) = 2 * C₀ * (m : ℝ) ^ ((3 : ℝ) / 2) := by
    dsimp only [C₀]
    have hm32 : (m : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
    field_simp [hm32]
  have hH₀_eq' : ((G.induce (S : Set V)).edgeFinset.card : ℝ) =
      2 * C₀ * (Fintype.card S : ℝ) ^ ((3 : ℝ) / 2) := by
    simpa [Fintype.card_coe] using hH₀_eq
  have hH₀_eq_alpha : ((G.induce (S : Set V)).edgeFinset.card : ℝ) =
      2 * C₀ * (Fintype.card S : ℝ) ^ (1 + (1 : ℝ) / 2) := by
    rw [show (1 : ℝ) + (1 : ℝ) / 2 = (3 : ℝ) / 2 by norm_num]
    exact hH₀_eq'
  let U : Finset S :=
    Finset.univ.filter (fun v : S ↦ C₀ * D * (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (H₀.degree v : ℝ))
  let F : Finset (Sym2 S) := H₀.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e
  have ht_bound : (F.card : ℝ) ≤ 64 * C₀ * (m : ℝ) ^ ((3 : ℝ) / 2) / D := by
    have h := card_incident_edges_le (G.induce (S : Set V)) hC₀_pos hD_lo hH₀_max hH₀_eq'
    simpa [Fintype.card_coe, m, U, F, H₀] using h
  let H : SimpleGraph S := H₀.deleteEdges (F : Set (Sym2 S))
  have hH_le : H ≤ H₀ := deleteEdges_le (F : Set (Sym2 S))
  have hF_sub : F ⊆ H₀.edgeFinset := Finset.filter_subset _ _
  have hH_edges_nat : H.edgeFinset.card = H₀.edgeFinset.card - F.card := by
    rw [show H.edgeFinset = H₀.edgeFinset \ F by simp [H]]
    exact Finset.card_sdiff_of_subset hF_sub
  have hH_edges_real : (H.edgeFinset.card : ℝ) = (H₀.edgeFinset.card : ℝ) - (F.card : ℝ) := by
    rw [hH_edges_nat, Nat.cast_sub (Finset.card_le_card hF_sub)]
  let C : ℝ := (H.edgeFinset.card : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 2)
  have hC_eq : (H.edgeFinset.card : ℝ) = C * (m : ℝ) ^ ((3 : ℝ) / 2) := by
    dsimp only [C]
    have hm32 : (m : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
    field_simp [hm32]
  have hC_ge_C₀ : C₀ ≤ C := by
    have ht_le_C₀ : (F.card : ℝ) ≤ C₀ * (m : ℝ) ^ ((3 : ℝ) / 2) := by
      have hdiv : 64 / D ≤ 1 := (div_le_one hD_pos).mpr (by linarith)
      calc
        (F.card : ℝ) ≤ 64 * C₀ * (m : ℝ) ^ ((3 : ℝ) / 2) / D := ht_bound
        _ = (64 / D) * (C₀ * (m : ℝ) ^ ((3 : ℝ) / 2)) := by ring
        _ ≤ 1 * (C₀ * (m : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = C₀ * (m : ℝ) ^ ((3 : ℝ) / 2) := one_mul _
    have hH_lb : C₀ * (m : ℝ) ^ ((3 : ℝ) / 2) ≤ (H.edgeFinset.card : ℝ) := by
      linarith [hH_edges_real, hH₀_eq, ht_le_C₀]
    rw [le_div_iff₀ (by positivity)]
    exact hH_lb
  have hC_le_2C₀ : C ≤ 2 * C₀ := by
    rw [div_le_iff₀ (by positivity)]
    have : (H.edgeFinset.card : ℝ) ≤ (H₀.edgeFinset.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (edgeFinset_mono hH_le)
    linarith [hH₀_eq]
  have hC_ge : C₁ / 2 ≤ C := hC₀_ge.trans hC_ge_C₀
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos hC_ge_C₀
  have hmaxDeg : (H.maxDegree : ℝ) ≤ C * D * (m : ℝ) ^ ((1 : ℝ) / 2) := by
    obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
    rw [hv]
    by_cases hvU : v ∈ U
    · have hv0 : H.degree v = 0 := by
        rw [SimpleGraph.degree_eq_zero]
        intro w hadj
        have hadj₀ : H₀.Adj v w := hH_le hadj
        have heF : s(v, w) ∈ F := Finset.mem_filter.mpr
          ⟨mem_edgeFinset.mpr hadj₀, v, hvU, Sym2.mem_mk_left v w⟩
        exact ((deleteEdges_adj.mp hadj).2 heF).elim
      rw [hv0, Nat.cast_zero]
      positivity
    · have hv_lt : (H₀.degree v : ℝ) < C₀ * D * (m : ℝ) ^ ((1 : ℝ) / 2) := by
        by_contra hle
        push Not at hle
        exact hvU (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hle⟩)
      have hdeg_le : (H.degree v : ℝ) ≤ (H₀.degree v : ℝ) := by
        exact_mod_cast H.degree_le_of_le hH_le
      have hCD_le : C₀ * D * (m : ℝ) ^ ((1 : ℝ) / 2) ≤ C * D * (m : ℝ) ^ ((1 : ℝ) / 2) := by
        gcongr
      exact hdeg_le.trans (hv_lt.le.trans hCD_le)
  have hP3 : ∀ T : Finset S,
      ((H.induce (T : Set S)).edgeFinset.card : ℝ) ≤ 2 * C * (T.card : ℝ) ^ ((3 : ℝ) / 2) := by
    intro T
    have hind_le : H.induce (T : Set S) ≤ H₀.induce (T : Set S) := fun _ _ h ↦ hH_le h
    have hcard_le : ((H.induce (T : Set S)).edgeFinset.card : ℝ) ≤
        ((H₀.induce (T : Set S)).edgeFinset.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (edgeFinset_mono hind_le)
    have hH₀_T := hH₀_max.card_edgeFinset_induce_le hH₀_eq_alpha T
    rw [show (1 : ℝ) + (1 : ℝ) / 2 = (3 : ℝ) / 2 by norm_num] at hH₀_T
    have hC_T : 2 * C₀ * (T.card : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 * C * (T.card : ℝ) ^ ((3 : ℝ) / 2) := by
      gcongr
    exact hcard_le.trans (hH₀_T.trans hC_T)
  have hP4 : ∀ T : Finset S,
      1000 * (m : ℝ) / D ≤ (T.card : ℝ) → (T.card : ℝ) ≤ (m : ℝ) / 2 →
        (T.card : ℝ) * (C * (m : ℝ) ^ ((1 : ℝ) / 2) / 16) ≤
          ((H.between (T : Set S) (T : Set S)ᶜ).edgeFinset.card : ℝ) := by
    intro T hT_lo hT_hi
    have hT_half : 2 * T.card ≤ Fintype.card S := by
      rw [Fintype.card_coe]
      exact_mod_cast (by linarith : (2 * T.card : ℝ) ≤ (m : ℝ))
    have hcut₀ := hH₀_max.cut_card_ge (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
      (by norm_num : ((1 : ℝ) / 2) < 1) hH₀_eq_alpha T hT_half
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at hcut₀
    have hdel : ((H₀.between (T : Set S) (T : Set S)ᶜ).edgeFinset.card : ℝ) - (F.card : ℝ) ≤
        ((H.between (T : Set S) (T : Set S)ᶜ).edgeFinset.card : ℝ) := by
      have hnat : ((H₀.between (T : Set S) (T : Set S)ᶜ).edgeFinset.card : ℝ) ≤
          ((H.between (T : Set S) (T : Set S)ᶜ).edgeFinset.card : ℝ) + (F.card : ℝ) := by
        exact_mod_cast card_between_deleteEdges_ge H₀ F T
      linarith
    have hm32_eq : (m : ℝ) ^ ((3 : ℝ) / 2) = (m : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hm_posR, Real.rpow_one]
    have hF_le_T : (F.card : ℝ) ≤ (T.card : ℝ) * (C₀ * (m : ℝ) ^ ((1 : ℝ) / 2) / 8) := by
      have hm_le_TD : (m : ℝ) / D ≤ (T.card : ℝ) / 1000 := by
        calc
          (m : ℝ) / D = (1000 * (m : ℝ) / D) / 1000 := by ring
          _ ≤ (T.card : ℝ) / 1000 := by gcongr
      calc
        (F.card : ℝ) ≤ 64 * C₀ * (m : ℝ) ^ ((3 : ℝ) / 2) / D := ht_bound
        _ = 64 * C₀ * (m : ℝ) ^ ((1 : ℝ) / 2) * ((m : ℝ) / D) := by rw [hm32_eq]; ring
        _ ≤ 64 * C₀ * (m : ℝ) ^ ((1 : ℝ) / 2) * ((T.card : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_left hm_le_TD (by positivity)
        _ ≤ (T.card : ℝ) * (C₀ * (m : ℝ) ^ ((1 : ℝ) / 2) / 8) := by
          have h64 : (64 : ℝ) / 1000 ≤ 1 / 8 := by norm_num
          nlinarith [show 0 ≤ C₀ * (m : ℝ) ^ ((1 : ℝ) / 2) * (T.card : ℝ) by positivity]
    have hstep1 : (T.card : ℝ) * (C₀ * (m : ℝ) ^ ((1 : ℝ) / 2) / 8) ≤
        ((H.between (T : Set S) (T : Set S)ᶜ).edgeFinset.card : ℝ) := by
      have hcoeff : (1 : ℝ) / 2 * (2 * C₀) * (m : ℝ) ^ ((1 : ℝ) / 2) / 4 =
          C₀ * (m : ℝ) ^ ((1 : ℝ) / 2) / 4 := by ring
      rw [hcoeff] at hcut₀
      linarith
    have hstep2 : (T.card : ℝ) * (C * (m : ℝ) ^ ((1 : ℝ) / 2) / 16) ≤
        (T.card : ℝ) * (C₀ * (m : ℝ) ^ ((1 : ℝ) / 2) / 8) := by
      have : C / 2 ≤ C₀ := by linarith
      nlinarith [show 0 ≤ (T.card : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) by positivity]
    exact hstep2.trans hstep1
  exact ⟨S, H, inferInstance, C, hm2, hH_le, hC_ge, hC_pos, hC_eq, hmaxDeg, hP3, hP4⟩

end BoundedMaxDegreeExpander

end SimpleGraph
