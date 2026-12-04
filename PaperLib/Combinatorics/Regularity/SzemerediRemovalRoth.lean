module

public import PaperLib.Combinatorics.HypergraphRegularity.RemovalConsequences
public import PaperLib.Combinatorics.Regularity.CliqueRemoval
public import PaperLib.Combinatorics.Regularity.TwoColorEquipartition
public import Mathlib.Combinatorics.Extremal.RuzsaSzemeredi
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.Regularity.DegreeForm
import Mathlib.Combinatorics.Additive.Corner.Roth

/-!
# Szemerédi Degree-Form Regularity, Hereditary Removal, and Roth–Behrend

This module unifies three components of graph regularity and removal in `namespace SimpleGraph`
(with an elementary arithmetic-progression wrapper in `namespace Nat`) under standard Lean axioms;
the partite-to-homomorphism density and induced counting bridges reside in
`PaperLib.Combinatorics.Regularity.HomDensityCounting`:

1. **Single-graph Szemerédi degree-form regularity and `regularityReduced` corollaries**:
   specializations of `SimpleGraph.szemeredi_regularity_twoColor_degreeForm` and `_top` to a
   single graph `G`, indiscrete-seed degree form, edge-loss and clique-preservation bounds, and
   the `Fin n` deleted-edges triangle removal corollary
   `SimpleGraph.exists_triangleFree_deleteEdges_of_triangleCount_le`.
2. **`SimpleGraph`-native hereditary removal and Ruzsa–Szemerédi `(6, 3)`**:
   the `IsInGraphProp` / `IsHereditaryGraphProp` / `graphEditDistance` /
   `nonMemberInducedSubsets` API, equivalence with `TauCeti.UniformHypergraph.IsHereditaryClass 2`,
   Alon–Shapira hereditary removal, single induced removal, and Ruzsa–Szemerédi `(6, 3)`.
3. **Roth's `3`-AP theorem, Behrend superpolynomial gap, and witnesses**:
   Roth's `3`-AP theorem from triangle removal (including `Nat.roth_three_term_ap`), the
   Roth–Behrend sandwich, the `SimpleGraph` lift of Behrend's superpolynomial barrier, and
   hereditary/non-hereditary witnesses.
-/

public section

open Finset Finpartition Function SzemerediRegularity
open scoped symmDiff

namespace SimpleGraph

/-! ### Section 1: Single-Graph Szemerédi Degree Form and `regularityReduced` -/

section DegreeFormSingle

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_sdiff_edgeFinset_le_of_deg_loss {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) {V₀ : Finset V}
    {c ε : ℝ} (hc : 0 ≤ c) (hV₀ : (#V₀ : ℝ) ≤ ε * Fintype.card V)
    (hdeg : ∀ v, v ∉ V₀ → (G.degree v : ℝ) - c * Fintype.card V ≤ H.degree v) :
    (#(G.edgeFinset \ H.edgeFinset) : ℝ) ≤ ((c + ε) / 2) * (Fintype.card V : ℝ) ^ 2 := by
  have hcard : (#(G.edgeFinset \ H.edgeFinset) : ℝ) + (#H.edgeFinset : ℝ) = (#G.edgeFinset : ℝ) :=
    by exact_mod_cast card_sdiff_add_card_eq_card (edgeFinset_mono hHG)
  have hGdeg : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hHdeg : ∑ v : V, (H.degree v : ℝ) = 2 * (#H.edgeFinset : ℝ) := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  have hsum_eq : 2 * (#(G.edgeFinset \ H.edgeFinset) : ℝ) =
      ∑ v : V, ((G.degree v : ℝ) - H.degree v) := by
    rw [Finset.sum_sub_distrib, hGdeg, hHdeg]; linarith
  have hsplit := Finset.sum_sdiff (f := fun v : V ↦ (G.degree v : ℝ) - H.degree v) (subset_univ V₀)
  have hV₀_sum : ∑ v ∈ V₀, ((G.degree v : ℝ) - H.degree v) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
    calc _ ≤ ∑ _v ∈ V₀, (Fintype.card V : ℝ) := Finset.sum_le_sum fun v _ ↦ by
            have hdv : (G.degree v : ℝ) ≤ Fintype.card V := mod_cast (G.degree_lt_card_verts v).le
            linarith [show (0 : ℝ) ≤ H.degree v from Nat.cast_nonneg _]
      _ = (#V₀ : ℝ) * Fintype.card V := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ε * Fintype.card V) * Fintype.card V := by gcongr
      _ = ε * (Fintype.card V : ℝ) ^ 2 := by ring
  have hcomp_sum :
      ∑ v ∈ univ \ V₀, ((G.degree v : ℝ) - H.degree v) ≤ c * (Fintype.card V : ℝ) ^ 2 := by
    calc _ ≤ ∑ _v ∈ univ \ V₀, (c * Fintype.card V) := Finset.sum_le_sum fun v hv ↦ by
            linarith [hdeg v (Finset.mem_sdiff.mp hv).2]
      _ = (#(univ \ V₀) : ℝ) * (c * Fintype.card V) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) * (c * Fintype.card V) := by
          gcongr; exact_mod_cast card_le_univ _
      _ = c * (Fintype.card V : ℝ) ^ 2 := by ring
  linarith

private lemma deg_loss_inf_le_of_top {G H_top : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H_top.Adj] [DecidableRel (H_top ⊓ G).Adj]
    {v : V} {c : ℝ}
    (htop : ((⊤ : SimpleGraph V).degree v : ℝ) - c * Fintype.card V ≤ H_top.degree v) :
    (G.degree v : ℝ) - c * Fintype.card V ≤ (H_top ⊓ G).degree v := by
  have hpart : G.neighborFinset v ∪ Gᶜ.neighborFinset v = (⊤ : SimpleGraph V).neighborFinset v := by
    ext w; simp only [mem_union, mem_neighborFinset, compl_adj, top_adj]
    exact ⟨fun h ↦ h.elim G.ne_of_adj And.left,
      fun hne ↦ if h : G.Adj v w then Or.inl h else Or.inr ⟨hne, h⟩⟩
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) :=
    Finset.disjoint_left.mpr fun w h1 h2 ↦ by rw [mem_neighborFinset] at h1 h2; exact h2.2 h1
  have htop_deg : ((⊤ : SimpleGraph V).degree v : ℝ) = G.degree v + Gᶜ.degree v := by
    exact_mod_cast show (⊤ : SimpleGraph V).degree v = G.degree v + Gᶜ.degree v by
      simp only [degree]; rw [← hpart, Finset.card_union_of_disjoint hdisj]
  have hsub : H_top.neighborFinset v ⊆ (H_top ⊓ G).neighborFinset v ∪ Gᶜ.neighborFinset v := by
    intro w hw; rw [mem_neighborFinset] at hw
    by_cases hadj : G.Adj v w
    · exact mem_union_left _ (by rw [mem_neighborFinset]; exact ⟨hw, hadj⟩)
    · exact mem_union_right _ (by rw [mem_neighborFinset]; exact ⟨H_top.ne_of_adj hw, hadj⟩)
  have hH_deg : (H_top.degree v : ℝ) ≤ (H_top ⊓ G).degree v + Gᶜ.degree v := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

/-- **Single-graph Szemerédi degree form** (general density `0 < d`). -/
theorem szemeredi_regularity_degreeForm (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finpartition (univ : Finset V)) {ε d : ℝ} {m₀ ℓ : ℕ} (hε : 0 < ε) (hd : 0 < d)
    (hℓ : 1 ≤ ℓ) (hW : #W.parts ≤ ℓ) (hn : twoColorDegBound ε m₀ ℓ ≤ Fintype.card V) :
    ∃ (V₀ : Finset V) (P' : Finpartition (univ \ V₀)) (q : ℕ) (H : SimpleGraph V),
      ∀ [DecidableRel H.Adj],
        m₀ ≤ #P'.parts ∧ #P'.parts ≤ twoColorDegBound ε m₀ ℓ ∧
        (∀ B ∈ P'.parts, ∃ A ∈ W.parts, B ⊆ A) ∧ (#V₀ : ℝ) ≤ ε * Fintype.card V ∧
        1 ≤ q ∧ q ≤ Nat.ceil (ε * Fintype.card V) ∧ (∀ B ∈ P'.parts, #B = q) ∧
        H ≤ G ∧ (∀ u v, H.Adj u v → u ∉ V₀ ∧ v ∉ V₀) ∧
        (∀ B ∈ P'.parts, ∀ u ∈ B, ∀ v ∈ B, ¬H.Adj u v) ∧
        (∀ B ∈ P'.parts, ∀ C ∈ P'.parts,
          H.IsUniform ε B C ∧ ((H.edgeDensity B C : ℝ) = 0 ∨ d ≤ (H.edgeDensity B C : ℝ))) ∧
        (∀ v, v ∉ V₀ → (G.degree v : ℝ) - (2 * d + ε) * Fintype.card V ≤ H.degree v) ∧
        (#(G.edgeFinset \ H.edgeFinset) : ℝ) ≤ (d + ε) * (Fintype.card V : ℝ) ^ 2 := by
  classical
  obtain ⟨V₀, P', q, H, hH⟩ := szemeredi_regularity_twoColor_degreeForm G G ⊥
    (by simp) disjoint_bot_right W hε hd hℓ hW hn
  refine ⟨V₀, P', q, H, fun {inst} ↦ ?_⟩
  obtain ⟨hm, hM, hW', hV₀, hq1, hq2, hqB, hHG, hnoV₀, hnoin, hunif, hdeg⟩ := hH
  have hinf : H ⊓ G = H := inf_of_le_left hHG
  refine ⟨hm, hM, hW', hV₀, hq1, hq2, hqB, hHG, hnoV₀, hnoin, fun B hB C hC ↦ ?_, hdeg, ?_⟩
  · obtain ⟨hu, -, hd', -⟩ := hunif B hB C hC
    exact ⟨by simpa [hinf] using hu, by simpa [hinf] using hd'⟩
  · linarith [card_sdiff_edgeFinset_le_of_deg_loss hHG (by positivity) hV₀ hdeg]

/-- **Single-graph Szemerédi degree form** (`0 < d ≤ 1 / 2`), sharpening the degree-loss bound
to `(d + ε) * |V|` and edge-deletion bound to `(d / 2 + ε) * |V| ^ 2`. -/
theorem szemeredi_regularity_degreeForm_of_le_half (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finpartition (univ : Finset V)) {ε d : ℝ} {m₀ ℓ : ℕ} (hε : 0 < ε) (hd : 0 < d)
    (hd_half : d ≤ 1 / 2) (hℓ : 1 ≤ ℓ) (hW : #W.parts ≤ ℓ)
    (hn : twoColorDegBound ε m₀ ℓ ≤ Fintype.card V) :
    ∃ (V₀ : Finset V) (P' : Finpartition (univ \ V₀)) (q : ℕ) (H : SimpleGraph V),
      ∀ [DecidableRel H.Adj],
        m₀ ≤ #P'.parts ∧ #P'.parts ≤ twoColorDegBound ε m₀ ℓ ∧
        (∀ B ∈ P'.parts, ∃ A ∈ W.parts, B ⊆ A) ∧ (#V₀ : ℝ) ≤ ε * Fintype.card V ∧
        1 ≤ q ∧ q ≤ Nat.ceil (ε * Fintype.card V) ∧ (∀ B ∈ P'.parts, #B = q) ∧
        H ≤ G ∧ (∀ u v, H.Adj u v → u ∉ V₀ ∧ v ∉ V₀) ∧
        (∀ B ∈ P'.parts, ∀ u ∈ B, ∀ v ∈ B, ¬H.Adj u v) ∧
        (∀ B ∈ P'.parts, ∀ C ∈ P'.parts,
          H.IsUniform ε B C ∧ ((H.edgeDensity B C : ℝ) = 0 ∨ d ≤ (H.edgeDensity B C : ℝ))) ∧
        (∀ v, v ∉ V₀ → (G.degree v : ℝ) - (d + ε) * Fintype.card V ≤ H.degree v) ∧
        (#(G.edgeFinset \ H.edgeFinset) : ℝ) ≤ (d / 2 + ε) * (Fintype.card V : ℝ) ^ 2 := by
  classical
  obtain ⟨V₀, P', q, H_top, hH⟩ := szemeredi_regularity_twoColor_degreeForm_top G Gᶜ
    sup_compl_eq_top disjoint_compl_right W hε hd hd_half hℓ hW hn
  obtain ⟨hm, hM, hW', hV₀, hq1, hq2, hqB, hnoV₀, hnoin, hunif, hdeg⟩ := hH
  refine ⟨V₀, P', q, H_top ⊓ G, fun {inst} ↦ ?_⟩
  have hle : H_top ⊓ G ≤ G := inf_le_right
  have hdeg' : ∀ v, v ∉ V₀ → (G.degree v : ℝ) - (d + ε) * Fintype.card V ≤ (H_top ⊓ G).degree v :=
    fun v hv ↦ deg_loss_inf_le_of_top (hdeg v hv)
  refine ⟨hm, hM, hW', hV₀, hq1, hq2, hqB, hle, fun u v huv ↦ hnoV₀ u v huv.1,
    fun B hB u hu v hv hadj ↦ hnoin B hB u hu v hv hadj.1, fun B hB C hC ↦ ?_, hdeg', ?_⟩
  · obtain ⟨hu, -, hd', -⟩ := hunif B hB C hC; exact ⟨by convert hu, by convert hd'⟩
  · linarith [card_sdiff_edgeFinset_le_of_deg_loss hle (by positivity) hV₀ hdeg']

/-- **Unrefined single-graph Szemerédi degree form** (`W = {univ}`). -/
theorem szemeredi_regularity_degreeForm_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε d : ℝ} {m₀ : ℕ} (hε : 0 < ε) (hd : 0 < d)
    (hn : twoColorDegBound ε m₀ 1 ≤ Fintype.card V) :
    ∃ (V₀ : Finset V) (P' : Finpartition (univ \ V₀)) (q : ℕ) (H : SimpleGraph V),
      ∀ [DecidableRel H.Adj],
        m₀ ≤ #P'.parts ∧ #P'.parts ≤ twoColorDegBound ε m₀ 1 ∧
        (#V₀ : ℝ) ≤ ε * Fintype.card V ∧
        1 ≤ q ∧ q ≤ Nat.ceil (ε * Fintype.card V) ∧ (∀ B ∈ P'.parts, #B = q) ∧
        H ≤ G ∧ (∀ u v, H.Adj u v → u ∉ V₀ ∧ v ∉ V₀) ∧
        (∀ B ∈ P'.parts, ∀ u ∈ B, ∀ v ∈ B, ¬H.Adj u v) ∧
        (∀ B ∈ P'.parts, ∀ C ∈ P'.parts,
          H.IsUniform ε B C ∧ ((H.edgeDensity B C : ℝ) = 0 ∨ d ≤ (H.edgeDensity B C : ℝ))) ∧
        (∀ v, v ∉ V₀ → (G.degree v : ℝ) - (2 * d + ε) * Fintype.card V ≤ H.degree v) ∧
        (#(G.edgeFinset \ H.edgeFinset) : ℝ) ≤ (d + ε) * (Fintype.card V : ℝ) ^ 2 := by
  have hne : (univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by simpa using lt_of_lt_of_le (twoColorDegBound_pos ε m₀ 1) hn)
  obtain ⟨V₀, P', q, H, hH⟩ := szemeredi_regularity_degreeForm G
    (Finpartition.indiscrete hne.ne_empty) hε hd le_rfl (by simp) hn
  refine ⟨V₀, P', q, H, fun {inst} ↦ ?_⟩
  obtain ⟨hm, hM, -, hV₀, hq1, hq2, hqB, hHG, hnoV₀, hnoin, hunif, hdeg, hdel⟩ := hH
  exact ⟨hm, hM, hV₀, hq1, hq2, hqB, hHG, hnoV₀, hnoin, hunif, hdeg, hdel⟩

/-- Edge deletion bound for `G.regularityReduced P ε' (ε / 4)`. -/
theorem card_sdiff_regularityReduced_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finpartition (univ : Finset V)} {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hε'_le : ε' ≤ ε / 8) (hP : P.IsEquipartition) (hPε' : P.IsUniform G ε')
    (hP' : 4 / ε ≤ #P.parts) :
    (#(G.edgeFinset \ (G.regularityReduced P ε' (ε / 4)).edgeFinset) : ℝ) ≤
      ε * (Fintype.card V : ℝ) ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Fintype.card_eq_zero]
  · have hsub : (G.regularityReduced P ε' (ε / 4)).edgeFinset ⊆ G.edgeFinset :=
      edgeFinset_mono regularityReduced_le
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    exact (regularityReduced_edges_card_lt hε hε' hε'_le hP hPε' hP').le

/-- Edge-count bound comparing `#G.edgeFinset` with
`#(G.regularityReduced P ε' (ε / 4)).edgeFinset + ε * |V| ^ 2`. -/
theorem card_edgeFinset_le_regularityReduced_add {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finpartition (univ : Finset V)} {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hε'_le : ε' ≤ ε / 8) (hP : P.IsEquipartition) (hPε' : P.IsUniform G ε')
    (hP' : 4 / ε ≤ #P.parts) :
    (#G.edgeFinset : ℝ) ≤
      #((G.regularityReduced P ε' (ε / 4)).edgeFinset) + ε * (Fintype.card V : ℝ) ^ 2 := by
  have hsub : (G.regularityReduced P ε' (ε / 4)).edgeFinset ⊆ G.edgeFinset :=
    edgeFinset_mono regularityReduced_le
  have hs := card_sdiff_regularityReduced_le hε hε' hε'_le hP hPε' hP'
  rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)] at hs
  linarith

/-- Any `q`-clique in `G.regularityReduced P ε' δ₀` extracts a tuple of `q` pairwise disjoint
parts of `P` that are pairwise `ε'`-uniform and at least `δ₀`-dense in `G`. -/
theorem exists_uniform_dense_parts_of_not_cliqueFree_regularityReduced
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finpartition (univ : Finset V)}
    {ε' δ₀ : ℝ} {q : ℕ} (hncf : ¬(G.regularityReduced P ε' δ₀).CliqueFree q) :
    ∃ U : Fin q → Finset V,
      (∀ i, U i ∈ P.parts) ∧ Pairwise (Disjoint on U) ∧
      (∀ ⦃i j : Fin q⦄, i ≠ j → G.IsUniform ε' (U i) (U j)) ∧
      (∀ ⦃i j : Fin q⦄, i ≠ j → δ₀ ≤ (G.edgeDensity (U i) (U j) : ℝ)) := by
  classical
  simp only [CliqueFree, not_forall, not_not] at hncf
  obtain ⟨t, ht⟩ := hncf
  let v : Fin q → V := fun i ↦ ((t.equivFinOfCardEq ht.2).symm i : V)
  let U : Fin q → Finset V := fun i ↦ P.part (v i)
  have hU_mem : ∀ i, U i ∈ P.parts := fun i ↦ P.part_mem.2 (mem_univ (v i))
  have hpair : ∀ ⦃i j : Fin q⦄, i ≠ j →
      U i ≠ U j ∧ G.IsUniform ε' (U i) (U j) ∧ δ₀ ≤ (G.edgeDensity (U i) (U j) : ℝ) := by
    intro i j hij
    have hv_inj : Injective v :=
      Subtype.coe_injective.comp (t.equivFinOfCardEq ht.2).symm.injective
    obtain ⟨-, A, hA, B, hB, hviA, hvjB, hAB, hunif, hdens⟩ :=
      ht.1 ((t.equivFinOfCardEq ht.2).symm i).2 ((t.equivFinOfCardEq ht.2).symm j).2 (hv_inj.ne hij)
    rw [P.disjoint.elim_finset hA (hU_mem i) (v i) hviA (P.mem_part (mem_univ _)),
      P.disjoint.elim_finset hB (hU_mem j) (v j) hvjB (P.mem_part (mem_univ _))] at hAB hunif hdens
    exact ⟨hAB, hunif, hdens⟩
  exact ⟨U, hU_mem, fun i j hij ↦ P.disjoint (hU_mem i) (hU_mem j) (hpair hij).1,
    fun i j hij ↦ (hpair hij).2.1, fun i j hij ↦ (hpair hij).2.2⟩

private lemma nat_lt_two_mul_mul_div_single {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    n < 2 * k * (n / k) := by
  rw [mul_assoc, two_mul, ← add_lt_add_iff_right (n % k), add_right_comm, add_assoc,
    Nat.mod_add_div n k, add_comm, add_lt_add_iff_right]
  exact (Nat.mod_lt n hk).trans_le
    (by simpa using Nat.mul_le_mul_left k ((Nat.one_le_div_iff hk).2 hn))

/-- If `G` has strictly fewer than `cliqueCountingConst q δ₀ * (|V| / (2 * #P.parts)) ^ q`
`q`-cliques, then `G.regularityReduced P ε' δ₀` is `q`-clique-free. -/
theorem cliqueFree_regularityReduced_of_card_cliqueFinset_lt
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finpartition (univ : Finset V)}
    {q : ℕ} (hq : 2 ≤ q) {ε' δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hε' : 0 < ε')
    (hε'_le : ε' ≤ cliqueCountingEps q δ₀) (hP : P.IsEquipartition)
    (hG : (#(G.cliqueFinset q) : ℝ) <
      cliqueCountingConst q δ₀ * ((Fintype.card V : ℝ) / (2 * (#P.parts : ℝ))) ^ q) :
    (G.regularityReduced P ε' δ₀).CliqueFree q := by
  by_contra hncf
  obtain ⟨U, hU_mem, hdisj, hunif, hdens⟩ :=
    exists_uniform_dense_parts_of_not_cliqueFree_regularityReduced hncf
  have hP_pos : 0 < #P.parts := Finset.Nonempty.card_pos ⟨U ⟨0, by omega⟩, hU_mem _⟩
  have hV_ne : Nonempty V := let ⟨x, _⟩ := P.nonempty_of_mem_parts (hU_mem ⟨0, by omega⟩); ⟨x⟩
  have hcount := clique_counting G hq hδ₀ hε' hε'_le hdisj hunif hdens
  have hpart_lb : ∀ s ∈ P.parts, (Fintype.card V : ℝ) / (2 * (#P.parts : ℝ)) ≤ #s := fun s hs ↦ by
    have hnat : Fintype.card V ≤ 2 * #P.parts * (Fintype.card V / #P.parts) :=
      (nat_lt_two_mul_mul_div_single hP_pos P.card_parts_le_card).le
    have hle : (Fintype.card V : ℝ) / (2 * (#P.parts : ℝ)) ≤ ↑(Fintype.card V / #P.parts) :=
      (div_le_iff₀ (by positivity)).2 <| by
        exact_mod_cast (by linarith [mul_comm (2 * #P.parts) (Fintype.card V / #P.parts)] :
          Fintype.card V ≤ (Fintype.card V / #P.parts) * (2 * #P.parts))
    exact hle.trans (mod_cast hP.average_le_card_part hs)
  have hprod_bound :
      ((Fintype.card V : ℝ) / (2 * (#P.parts : ℝ))) ^ q ≤ ∏ i : Fin q, (#(U i) : ℝ) := by
    calc _ = ∏ _i : Fin q, ((Fintype.card V : ℝ) / (2 * (#P.parts : ℝ))) := by
            rw [prod_const, card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin q, (#(U i) : ℝ) := by gcongr with i _; exact hpart_lb (U i) (hU_mem i)
  exact hG.not_ge ((mul_le_mul_of_nonneg_left hprod_bound
    (cliqueCountingConst_pos hq hδ₀).le).trans hcount)

end DegreeFormSingle

/-- **Triangle removal lemma** on `Fin n` expressed via deleted edges
`#(G.edgeFinset \ H.edgeFinset)`. -/
theorem exists_triangleFree_deleteEdges_of_triangleCount_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (#(G.cliqueFinset 3) : ℝ) ≤ δ * (n : ℝ) ^ 3 →
        ∃ H ≤ G, ∀ [DecidableRel H.Adj],
          H.CliqueFree 3 ∧ (#(G.edgeFinset \ H.edgeFinset) : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  obtain ⟨δ, hδ, hrem⟩ :=
    exists_cliqueFree_subgraph_of_card_cliqueFinset_le.{0} (q := 3) (by decide) hε
  refine ⟨δ, hδ, fun n G _ htri ↦ ?_⟩
  obtain ⟨H, hHG, hdec, hedges, hfree⟩ :=
    hrem G (by simpa only [Fintype.card_fin] using htri)
  refine ⟨H, hHG, fun {instH} ↦ ⟨hfree, ?_⟩⟩
  have hsub : H.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hHG
  have hdiff : (#(G.edgeFinset \ H.edgeFinset) : ℝ) = (#G.edgeFinset : ℝ) - #H.edgeFinset := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [hdiff, Subsingleton.elim instH hdec]
  simpa only [Fintype.card_fin] using hedges

/-! ### Section 2: `SimpleGraph`-Native Hereditary Removal and Ruzsa–Szemerédi `(6, 3)` -/

section HereditaryGraphRemoval

/-- Membership of a finite simple graph `G` in `P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop`. -/
def IsInGraphProp (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Prop :=
  ∃ e : V ≃ Fin (Fintype.card V), P (Fintype.card V) (G.comap e.symm)

/-- Definitional unfolding of `SimpleGraph.IsInGraphProp`. -/
lemma isInGraphProp_def (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.IsInGraphProp P =
      ∃ e : V ≃ Fin (Fintype.card V), P (Fintype.card V) (G.comap e.symm) := by rfl

/-- Characterization of `SimpleGraph.IsInGraphProp`. -/
@[simp, grind =]
lemma isInGraphProp_iff {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} {V : Type*} [Fintype V]
    {G : SimpleGraph V} :
    G.IsInGraphProp P ↔
      ∃ e : V ≃ Fin (Fintype.card V), P (Fintype.card V) (G.comap e.symm) := by exact Iff.rfl

private def isoComapSymm {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    (G.comap e.symm) ≃g G where
  toEquiv := e.symm
  map_rel_iff' := Iff.rfl

/-- Membership in `SimpleGraph.IsInGraphProp` is invariant under graph isomorphism. -/
theorem IsInGraphProp.of_iso {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} {V W : Type*}
    [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (φ : G₁ ≃g G₂) (h₁ : G₁.IsInGraphProp P) : G₂.IsInGraphProp P := by
  rcases h₁ with ⟨e₁, he₁⟩
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  let e₂ : W ≃ Fin (Fintype.card W) := (φ.toEquiv.symm.trans e₁).trans (finCongr hcard)
  refine ⟨e₂, ?_⟩
  have hcomap : G₂.comap e₂.symm = (G₁.comap e₁.symm).comap (finCongr hcard).symm := by
    ext i j; simp only [comap_adj, e₂, Equiv.symm_trans_apply, Equiv.symm_symm]; exact φ.map_rel_iff
  rw [hcomap]
  have htr : ∀ (m : ℕ) (hm : Fintype.card V = m),
      P m ((G₁.comap e₁.symm).comap (finCongr hm).symm) := by rintro _ rfl; simpa using he₁
  exact htr (Fintype.card W) hcard

/-- Graph isomorphisms preserve `SimpleGraph.IsInGraphProp P`. -/
theorem isInGraphProp_iff_of_iso {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} {V W : Type*}
    [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (φ : G₁ ≃g G₂) : G₁.IsInGraphProp P ↔ G₂.IsInGraphProp P :=
  ⟨fun h ↦ h.of_iso φ, fun h ↦ h.of_iso φ.symm⟩

/-- A graph property `P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop` is **hereditary** if it is
isomorphism-invariant and closed under induced subgraphs. -/
def IsHereditaryGraphProp (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  (∀ ⦃n : ℕ⦄ ⦃G₁ G₂ : SimpleGraph (Fin n)⦄, Nonempty (G₁ ≃g G₂) → P n G₁ → P n G₂) ∧
  (∀ ⦃n : ℕ⦄ ⦃G : SimpleGraph (Fin n)⦄ (S : Finset (Fin n)),
    P n G → (G.induce (S : Set (Fin n))).IsInGraphProp P)

/-- Definitional unfolding of `SimpleGraph.IsHereditaryGraphProp`. -/
lemma isHereditaryGraphProp_def (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) :
    IsHereditaryGraphProp P =
      ((∀ ⦃n : ℕ⦄ ⦃G₁ G₂ : SimpleGraph (Fin n)⦄, Nonempty (G₁ ≃g G₂) → P n G₁ → P n G₂) ∧
       (∀ ⦃n : ℕ⦄ ⦃G : SimpleGraph (Fin n)⦄ (S : Finset (Fin n)),
         P n G → (G.induce (S : Set (Fin n))).IsInGraphProp P)) := by rfl

/-- Characterization of `SimpleGraph.IsHereditaryGraphProp`. -/
@[simp, grind =]
lemma isHereditaryGraphProp_iff {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} :
    IsHereditaryGraphProp P ↔
      (∀ ⦃n : ℕ⦄ ⦃G₁ G₂ : SimpleGraph (Fin n)⦄, Nonempty (G₁ ≃g G₂) → P n G₁ → P n G₂) ∧
      (∀ ⦃n : ℕ⦄ ⦃G : SimpleGraph (Fin n)⦄ (S : Finset (Fin n)),
        P n G → (G.induce (S : Set (Fin n))).IsInGraphProp P) := by exact Iff.rfl

/-- Isomorphism invariance of a hereditary graph property `P`. -/
theorem IsHereditaryGraphProp.iso {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hP : IsHereditaryGraphProp P) {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (φ : G₁ ≃g G₂) (h₁ : P n G₁) : P n G₂ :=
  hP.1 ⟨φ⟩ h₁

/-- For a hereditary property `P`, `G.IsInGraphProp P` holds iff every relabelling maps `G`
into `P`. -/
theorem IsHereditaryGraphProp.inGraphProp_iff_forall
    {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (hP : IsHereditaryGraphProp P)
    {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.IsInGraphProp P ↔ ∀ e : V ≃ Fin (Fintype.card V), P (Fintype.card V) (G.comap e.symm) :=
  ⟨fun ⟨e₀, he₀⟩ e ↦ hP.iso ((isoComapSymm G e₀).trans (isoComapSymm G e).symm) he₀,
    fun hall ↦ ⟨Fintype.equivFin V, hall (Fintype.equivFin V)⟩⟩

/-- Membership in a hereditary graph property passes to induced subgraphs on any `Finset V`. -/
theorem IsHereditaryGraphProp.inGraphProp_induce
    {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (hP : IsHereditaryGraphProp P)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsInGraphProp P) (S : Finset V) :
    (G.induce (S : Set V)).IsInGraphProp P := by
  classical
  rcases hG with ⟨e, he⟩
  let S' : Finset (Fin (Fintype.card V)) := S.map e.toEmbedding
  let heqv : S ≃ S' :=
    { toFun := fun x ↦ ⟨e x.1, Finset.mem_map_of_mem _ x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨x, hx, hEq⟩
        exact (e.symm_apply_eq.mpr hEq.symm) ▸ hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  let φ : ((G.comap e.symm).induce (S' : Set (Fin (Fintype.card V)))) ≃g
      (G.induce (S : Set V)) :=
    { toEquiv := heqv.symm
      map_rel_iff' := by intro a b; rfl }
  exact (hP.2 S' he).of_iso φ

/-- Membership in a hereditary graph property passes downward along induced containment
`G₁ ⊴ G₂`. -/
theorem IsHereditaryGraphProp.of_isIndContained
    {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (hP : IsHereditaryGraphProp P)
    {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (hind : G₁ ⊴ G₂) (hG₂ : G₂.IsInGraphProp P) : G₁.IsInGraphProp P := by
  classical
  rcases hind with ⟨f⟩
  let S : Finset W := Finset.univ.image f
  have hS : (G₂.induce (S : Set W)).IsInGraphProp P := hP.inGraphProp_induce hG₂ S
  let φ : (G₂.induce (S : Set W)) ≃g G₁ := f.isoInduceRange.symm.comp
    { toEquiv := Equiv.subtypeEquivRight fun w ↦ by simp [S]
      map_rel_iff' := Iff.rfl }
  exact hS.of_iso φ

/-- Induced `F`-freeness `¬F ⊴ G` is a hereditary graph property for any pattern `F`. -/
theorem isHereditaryGraphProp_indFree {U : Type*} (F : SimpleGraph U) :
    IsHereditaryGraphProp (fun _ G ↦ ¬F ⊴ G) := by
  refine isHereditaryGraphProp_iff.mpr ⟨fun _ _ _ ⟨φ⟩ h₁ hind ↦ h₁ ?_, fun _ G S hG ↦ ?_⟩
  · exact hind.trans φ.symm.isIndContained
  · refine ⟨Fintype.equivFin S, fun hind ↦ hG ?_⟩
    exact hind.trans ((isoComapSymm (G.induce (S : Set _)) _).isIndContained.trans
      (Embedding.induce (G := G) (S : Set _)).isIndContained)

/-- `CliqueFree k` is a hereditary graph property for every `k : ℕ`. -/
theorem isHereditaryGraphProp_cliqueFree (k : ℕ) :
    IsHereditaryGraphProp (fun _ G ↦ G.CliqueFree k) := by
  refine isHereditaryGraphProp_iff.mpr ⟨fun _ _ _ ⟨φ⟩ h₁ s hs ↦ ?_, fun _ G S hG ↦ ?_⟩
  · refine h₁ (s.map φ.symm.toEquiv.toEmbedding) ⟨fun x hx y hy hxy ↦ ?_, by simp [hs.card_eq]⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact φ.symm.map_rel_iff.mpr (hs.1 ha hb (fun h ↦ hxy (congrArg _ h)))
  · refine ⟨Fintype.equivFin S, fun s hs ↦ ?_⟩
    let ψ : ((G.induce (S : Set _)).comap (Fintype.equivFin S).symm) ↪g G :=
      (Embedding.induce (S : Set _)).comp (isoComapSymm _ _).toEmbedding
    refine hG (s.map ψ.toEmbedding) ⟨fun x hx y hy hxy ↦ ?_, by simp [hs.card_eq]⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact ψ.map_rel_iff.mpr (hs.1 ha hb (fun h ↦ hxy (congrArg _ h)))

/-- Bipartiteness `SimpleGraph.IsBipartite` is a hereditary graph property. -/
theorem isHereditaryGraphProp_bipartite :
    IsHereditaryGraphProp (fun _ G ↦ G.IsBipartite) := by
  refine isHereditaryGraphProp_iff.mpr ⟨fun _ _ _ ⟨φ⟩ ⟨c⟩ ↦ ⟨c.comp φ.symm.toHom⟩, ?_⟩
  intro _ G S ⟨c⟩
  exact ⟨Fintype.equivFin S, ⟨c.comp ((Embedding.induce (S : Set _)).toHom.comp
    (isoComapSymm (G.induce (S : Set _)) (Fintype.equivFin S)).toHom)⟩⟩

/-- Symmetric-difference edge edit distance between two simple graphs on `V`. -/
noncomputable def graphEditDistance {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) : ℕ := by
  classical exact #(G₁.edgeFinset ∆ G₂.edgeFinset)

/-- Definitional unfolding of `SimpleGraph.graphEditDistance`. -/
lemma graphEditDistance_def {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    graphEditDistance G₁ G₂ = #(G₁.edgeFinset ∆ G₂.edgeFinset) := by
  dsimp only [graphEditDistance]; convert rfl

/-- Self edit distance is zero. -/
@[simp, grind =]
lemma graphEditDistance_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : graphEditDistance G G = 0 := by
  classical simp [graphEditDistance_def]

/-- `graphEditDistance G₁ G₂ = 0` iff `G₁ = G₂`. -/
@[simp, grind =]
lemma graphEditDistance_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} : graphEditDistance G₁ G₂ = 0 ↔ G₁ = G₂ := by
  classical
  rw [graphEditDistance_def, Finset.card_eq_zero, ← Finset.bot_eq_empty, symmDiff_eq_bot,
    ← edgeFinset_inj]

/-- Symmetry of `SimpleGraph.graphEditDistance`. -/
lemma graphEditDistance_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) : graphEditDistance G₁ G₂ = graphEditDistance G₂ G₁ := by
  classical rw [graphEditDistance_def, graphEditDistance_def, symmDiff_comm]

/-- Triangle inequality for `SimpleGraph.graphEditDistance`. -/
lemma graphEditDistance_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ G₃ : SimpleGraph V) :
    graphEditDistance G₁ G₃ ≤ graphEditDistance G₁ G₂ + graphEditDistance G₂ G₃ := by
  classical
  rw [graphEditDistance_def, graphEditDistance_def, graphEditDistance_def]
  have hsub : G₁.edgeFinset ∆ G₃.edgeFinset ⊆
      (G₁.edgeFinset ∆ G₂.edgeFinset) ∪ (G₂.edgeFinset ∆ G₃.edgeFinset) := fun e he ↦ by
    rw [Finset.mem_symmDiff] at he; rw [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_symmDiff]
    by_cases h2 : e ∈ G₂.edgeFinset <;> tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma card_sdiff_edgeFinset_eq_toUniform_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    #(G₁.edgeFinset \ G₂.edgeFinset) =
      #(G₁.toUniformHypergraph.edges \ G₂.toUniformHypergraph.edges) := by
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
    induction e using Sym2.inductionOn with | _ u v =>
      rw [Sym2.toFinset_mk_eq]; rw [mem_edgeFinset, mem_edgeSet] at he1 he2
      exact Finset.mem_sdiff.mpr ⟨insert_mem_toUniformHypergraph_edges.mpr he1,
        fun h ↦ he2 (insert_mem_toUniformHypergraph_edges.mp h)⟩
  · intro e₁ he₁ e₂ he₂ hEq
    have h₁ := G₁.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (Finset.mem_sdiff.mp he₁).1)
    induction e₁ using Sym2.inductionOn with | _ u₁ v₁ =>
      induction e₂ using Sym2.inductionOn with | _ u₂ v₂ =>
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq; rw [Sym2.mk_isDiag_iff] at h₁
        have hu₁ : u₁ = u₂ ∨ u₁ = v₂ := by
          simpa using (hEq ▸ Finset.mem_insert_self u₁ {v₁} : u₁ ∈ ({u₂, v₂} : Finset V))
        have hv₁ : v₁ = u₂ ∨ v₁ = v₂ := by
          simpa using (hEq ▸ Finset.mem_insert_of_mem
            (Finset.mem_singleton_self v₁) : v₁ ∈ ({u₂, v₂} : Finset V))
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl <;>
          first | exact (h₁ rfl).elim | rfl | exact Sym2.eq_swap
  · intro s hs
    rcases Finset.mem_sdiff.mp hs with ⟨hs1, hs2⟩
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (G₁.toUniformHypergraph.edge_card s hs1)
    refine ⟨s(u, v), Finset.mem_sdiff.mpr ⟨?_, ?_⟩, Sym2.toFinset_mk_eq⟩
    · rw [mem_edgeFinset, mem_edgeSet]; exact insert_mem_toUniformHypergraph_edges.mp hs1
    · rw [mem_edgeFinset, mem_edgeSet]
      exact fun h ↦ hs2 (insert_mem_toUniformHypergraph_edges.mpr h)

/-- Identification of `SimpleGraph.graphEditDistance` with `TauCeti.UniformHypergraph.editDist`
on `toUniformHypergraph`. -/
lemma graphEditDistance_eq_toUniform {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    graphEditDistance G₁ G₂ = G₁.toUniformHypergraph.editDist G₂.toUniformHypergraph := by
  rw [graphEditDistance_def, TauCeti.UniformHypergraph.editDist_def,
    Finset.symmDiff_def, Finset.symmDiff_def,
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    card_sdiff_edgeFinset_eq_toUniform_sdiff, card_sdiff_edgeFinset_eq_toUniform_sdiff]

/-- Number of `M`-element subsets `S ⊆ V` whose induced subgraph `G.induce S` does not belong to
`IsInGraphProp P`. -/
noncomputable def nonMemberInducedSubsets {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) (M : ℕ) : ℕ := by
  classical
  exact #(((univ : Finset V).powersetCard M).filter
    fun S : Finset V ↦ ¬(G.induce (S : Set V)).IsInGraphProp P)

/-- Definitional unfolding of `SimpleGraph.nonMemberInducedSubsets`. -/
lemma nonMemberInducedSubsets_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) (M : ℕ)
    [DecidablePred fun S : Finset V ↦ ¬(G.induce (S : Set V)).IsInGraphProp P] :
    G.nonMemberInducedSubsets P M =
      #(((univ : Finset V).powersetCard M).filter
        fun S : Finset V ↦ ¬(G.induce (S : Set V)).IsInGraphProp P) := by
  dsimp only [nonMemberInducedSubsets]; congr 1; ext S; simp

/-- `G.nonMemberInducedSubsets P M = 0` iff every `M`-element vertex subset induces a member of
`IsInGraphProp P`. -/
@[simp, grind =]
lemma nonMemberInducedSubsets_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} {M : ℕ} :
    G.nonMemberInducedSubsets P M = 0 ↔
      ∀ S : Finset V, #S = M → (G.induce (S : Set V)).IsInGraphProp P := by
  classical
  rw [nonMemberInducedSubsets_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [Finset.mem_powersetCard]

/-- `G.nonMemberInducedSubsets P M` is at most `(Fintype.card V).choose M`. -/
lemma nonMemberInducedSubsets_le_choose {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) (M : ℕ) :
    G.nonMemberInducedSubsets P M ≤ (Fintype.card V).choose M := by
  classical
  rw [nonMemberInducedSubsets_def]
  simpa only [Finset.card_powersetCard, Finset.card_univ] using
    Finset.card_filter_le ((univ : Finset V).powersetCard M)
      (fun S : Finset V ↦ ¬(G.induce (S : Set V)).IsInGraphProp P)

private def simpleGraphOfUniform {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 2 V) : SimpleGraph V where
  Adj u v := {u, v} ∈ H.edges
  symm := ⟨fun _ _ h ↦ by rwa [Finset.pair_comm]⟩
  loopless := ⟨fun u h ↦ by have hc := H.edge_card {u, u} h; simp at hc⟩

private lemma toUniformHypergraph_simpleGraphOfUniform {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 2 V) [DecidableRel (simpleGraphOfUniform H).Adj] :
    (simpleGraphOfUniform H).toUniformHypergraph = H := by
  ext e; refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp
      ((simpleGraphOfUniform H).toUniformHypergraph.edge_card e he)
    exact insert_mem_toUniformHypergraph_edges.mp he
  · obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (H.edge_card e he)
    exact insert_mem_toUniformHypergraph_edges.mpr he

private lemma simpleGraphOfUniform_toUniformHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    simpleGraphOfUniform G.toUniformHypergraph = G := by
  ext u v; exact insert_mem_toUniformHypergraph_edges

private lemma toUniformHypergraph_comap_symm {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W)
    [DecidableRel (G.comap e.symm).Adj] :
    (G.comap e.symm).toUniformHypergraph = G.toUniformHypergraph.mapEquiv e := by
  ext s
  rw [TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff, mem_toUniformHypergraph_edges,
    mem_toUniformHypergraph_edges, isNClique_iff, isNClique_iff]
  simp only [Finset.coe_map, Equiv.coe_toEmbedding, Finset.card_map, Set.Pairwise,
    Set.mem_image, Finset.mem_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    ne_eq, e.symm.injective.eq_iff, comap_adj]

private lemma toUniformHypergraph_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] :
    (G.induce (S : Set V)).toUniformHypergraph = G.toUniformHypergraph.induceSubtype S := by
  ext e
  rw [TauCeti.UniformHypergraph.mem_edges_induceSubtype_iff,
    mem_toUniformHypergraph_edges, mem_toUniformHypergraph_edges, isNClique_iff, isNClique_iff]
  simp only [Finset.coe_map, Function.Embedding.coe_subtype, Finset.card_map, Set.Pairwise,
    Set.mem_image, Finset.mem_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    ne_eq, Subtype.val_inj, induce_adj]
  exact and_congr_left fun _ ↦
    ⟨fun h a ha b hb hab ↦ h ha hb hab, fun h _ ha _ hb hab ↦ h _ ha _ hb hab⟩

/-- Equivalence between `SimpleGraph`-native hereditariness `IsHereditaryGraphProp P` and
`TauCeti.UniformHypergraph.IsHereditaryClass 2` for the `toUniformHypergraph`-lifted class. -/
theorem isHereditaryGraphProp_iff_uniformHypergraph
    (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) :
    IsHereditaryGraphProp P ↔
      TauCeti.UniformHypergraph.IsHereditaryClass 2
        fun n H ↦ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
          P n G ∧ G.toUniformHypergraph = H := by
  classical
  let Q : ∀ n : ℕ, TauCeti.UniformHypergraph 2 (Fin n) → Prop :=
    fun n H ↦ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      P n G ∧ G.toUniformHypergraph = H
  have hQ_iff : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Q n G.toUniformHypergraph ↔ P n G := fun G _ ↦
    ⟨fun ⟨G', _, hPG', hEq⟩ ↦ by
      have hG' : G' = G := by
        have := congrArg simpleGraphOfUniform hEq
        rwa [simpleGraphOfUniform_toUniformHypergraph, simpleGraphOfUniform_toUniformHypergraph]
          at this
      exact hG' ▸ hPG', fun hPG ↦ ⟨G, inferInstance, hPG, rfl⟩⟩
  have hin_iff : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj],
      TauCeti.UniformHypergraph.InClass Q G.toUniformHypergraph ↔ G.IsInGraphProp P := by
    intro W _ _ G _
    rw [TauCeti.UniformHypergraph.inClass_iff, isInGraphProp_iff]
    exact exists_congr fun e ↦ by rw [← toUniformHypergraph_comap_symm G e, hQ_iff]
  constructor
  · intro hP
    rw [TauCeti.UniformHypergraph.isHereditaryClass_iff]
    refine ⟨fun n H₁ H₂ hiso ⟨G₁, _, hPG₁, hEq₁⟩ ↦ ?_, fun n H S ⟨G, _, hPG, hEq⟩ ↦ ?_⟩
    · rcases TauCeti.UniformHypergraph.isIso_iff.mp hiso with ⟨φ⟩
      let G₂ : SimpleGraph (Fin n) := simpleGraphOfUniform H₂
      have hG₂ : G₂.toUniformHypergraph = H₂ := toUniformHypergraph_simpleGraphOfUniform H₂
      have hφ_iso : G₁ ≃g G₂ :=
        { toEquiv := φ.toEquiv
          map_rel_iff' := fun {a b} ↦ by
            by_cases hab : a = b
            · subst hab; simp
            · have ha : G₁.Adj a b ↔ G₂.Adj (φ a) (φ b) := by
                rw [← insert_mem_toUniformHypergraph_edges, ← insert_mem_toUniformHypergraph_edges,
                  hEq₁, hG₂]
                simpa [Finset.map_insert, Finset.map_singleton] using
                  φ.mem_edges_iff (Finset.card_pair hab)
              exact ha.symm }
      exact ⟨G₂, inferInstance, hP.iso hφ_iso hPG₁, hG₂⟩
    · subst hEq; rw [← toUniformHypergraph_induce G S, hin_iff]; exact hP.2 S hPG
  · intro hQ
    rw [TauCeti.UniformHypergraph.isHereditaryClass_iff] at hQ
    rw [isHereditaryGraphProp_iff]
    refine ⟨fun n G₁ G₂ ⟨φ⟩ hPG₁ ↦ ?_, fun n G S hPG ↦ ?_⟩
    · have hiso : G₁.toUniformHypergraph.IsIso G₂.toUniformHypergraph := by
        refine TauCeti.UniformHypergraph.isIso_iff.mpr ⟨{
          toEquiv := φ.toEquiv
          mem_edges_iff := fun {e} he ↦ by
            obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp he
            simp only [Finset.map_insert, Finset.map_singleton,
              insert_mem_toUniformHypergraph_edges]
            exact φ.map_rel_iff.symm }⟩
      exact (hQ_iff G₂).mp (hQ.1 hiso ((hQ_iff G₁).mpr hPG₁))
    · rw [← hin_iff, toUniformHypergraph_induce G S]; exact hQ.2 S ((hQ_iff G).mpr hPG)

/-- **Alon–Shapira Hereditary Graph Property Removal Lemma** (`SimpleGraph`-native). -/
theorem hereditary_graph_removal.{u} {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hP : IsHereditaryGraphProp P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, 2 ≤ M ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        M ≤ Fintype.card V →
        (G.nonMemberInducedSubsets P M : ℝ) ≤ δ * ((Fintype.card V).choose M : ℝ) →
        ∃ G' : SimpleGraph V,
          G'.IsInGraphProp P ∧
          (graphEditDistance G G' : ℝ) ≤ ε * ((Fintype.card V).choose 2 : ℝ) := by
  classical
  let Q : ∀ n : ℕ, TauCeti.UniformHypergraph 2 (Fin n) → Prop :=
    fun n H ↦ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      P n G ∧ G.toUniformHypergraph = H
  obtain ⟨δ, hδ, M, h2M, hrem⟩ :=
    induced_graph_removal.{u} ((isHereditaryGraphProp_iff_uniformHypergraph P).mp hP) hε
  refine ⟨δ, hδ, M, h2M, fun {V} _ _ G _ hMV hbad ↦ ?_⟩
  have hQ_iff : ∀ {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
      Q n K.toUniformHypergraph ↔ P n K := fun K _ ↦
    ⟨fun ⟨K', _, hPK', hEq⟩ ↦ by
      have hK' : K' = K := by
        have := congrArg simpleGraphOfUniform hEq
        rwa [simpleGraphOfUniform_toUniformHypergraph, simpleGraphOfUniform_toUniformHypergraph]
          at this
      exact hK' ▸ hPK', fun hPK ↦ ⟨K, inferInstance, hPK, rfl⟩⟩
  have hin_iff : ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (K : SimpleGraph W) [DecidableRel K.Adj],
      TauCeti.UniformHypergraph.InClass Q K.toUniformHypergraph ↔ K.IsInGraphProp P := by
    intro W _ _ K _
    rw [TauCeti.UniformHypergraph.inClass_iff, isInGraphProp_iff]
    exact exists_congr fun e ↦ by rw [← toUniformHypergraph_comap_symm K e, hQ_iff]
  have hnon_eq : G.toUniformHypergraph.nonMemberSubsets Q M = G.nonMemberInducedSubsets P M := by
    rw [TauCeti.UniformHypergraph.nonMemberSubsets_def, nonMemberInducedSubsets_def]
    congr 1; refine Finset.filter_congr fun S _ ↦ ?_; rw [← toUniformHypergraph_induce G S, hin_iff]
  rw [← hnon_eq] at hbad
  obtain ⟨G', _, hG'Q, hdist⟩ := hrem G hMV hbad
  exact ⟨G', (hin_iff G').mp hG'Q, by simpa only [graphEditDistance_def] using hdist⟩

private lemma pow_le_factorial_mul_two_pow_mul_choose {n k : ℕ} (hk : 2 * k ≤ n) :
    (n : ℝ) ^ k ≤ (k.factorial : ℝ) * 2 ^ k * (n.choose k : ℝ) := by
  have h1 : (n : ℝ) ^ k ≤ 2 ^ k * (n.descFactorial k : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc (n : ℝ) ^ k = ∏ _i ∈ range k, (n : ℝ) := by rw [Finset.prod_const, card_range]
      _ ≤ ∏ i ∈ range k, (2 : ℝ) * ((n - i : ℕ) : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i hi ↦ by
            have hi' : i < k := Finset.mem_range.mp hi
            exact_mod_cast (show n ≤ 2 * (n - i) by omega)
      _ = 2 ^ k * ∏ i ∈ range k, ((n - i : ℕ) : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, card_range]
  have h2 : (n.descFactorial k : ℝ) = (k.factorial : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
  rw [h2] at h1; linarith

/-- **Single-pattern induced subgraph removal lemma**. -/
theorem induced_subgraph_removal_single.{u, w} {U : Type w} [Fintype U]
    (F : SimpleGraph U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (Nat.card (F ↪g G) : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ Fintype.card U →
        ∃ G' : SimpleGraph V,
          ¬F ⊴ G' ∧
          (graphEditDistance G G' : ℝ) ≤ ε * ((Fintype.card V).choose 2 : ℝ) := by
  classical
  let P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop := fun _ H ↦ ¬F ⊴ H
  obtain ⟨δ₁, hδ₁, M, h2M, hrem⟩ :=
    hereditary_graph_removal.{u} (isHereditaryGraphProp_indFree F) hε
  let k : ℕ := Fintype.card U
  let N₀ : ℕ := max M (2 * k)
  let δ : ℝ := min (δ₁ / ((M.choose k : ℝ) * (k.factorial : ℝ) * 2 ^ k + 1))
    (1 / ((N₀ : ℝ) ^ k + 1))
  refine ⟨δ, lt_min (div_pos hδ₁ (by positivity)) (div_pos zero_lt_one (by positivity)),
    fun {V} _ _ G _ hG ↦ ?_⟩
  by_cases hV_small : Fintype.card V < N₀
  · have hlt1 : (Nat.card (F ↪g G) : ℝ) < 1 := by
      have h1 : δ * (Fintype.card V : ℝ) ^ k ≤ (1 / ((N₀ : ℝ) ^ k + 1)) * (N₀ : ℝ) ^ k :=
        mul_le_mul (min_le_right _ _)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hV_small.le) k)
          (by positivity) (by positivity)
      have h2 : (1 / ((N₀ : ℝ) ^ k + 1)) * (N₀ : ℝ) ^ k < 1 := by
        rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
      exact hG.trans_lt (h1.trans_lt h2)
    have hlt1_nat : Nat.card (F ↪g G) < 1 := by exact_mod_cast hlt1
    have hcard0 : Nat.card (F ↪g G) = 0 := Nat.lt_one_iff.mp hlt1_nat
    have hnot : ¬F ⊴ G := fun ⟨f⟩ ↦ by
      have : Finite (F ↪g G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      have : Nonempty (F ↪g G) := ⟨f⟩
      have := Nat.card_pos (α := F ↪g G); omega
    exact ⟨G, hnot, by rw [graphEditDistance_self, Nat.cast_zero]; positivity⟩
  · have hN₀V : N₀ ≤ Fintype.card V := not_lt.mp hV_small
    have hMV : M ≤ Fintype.card V := (le_max_left _ _).trans hN₀V
    have h2kV : 2 * k ≤ Fintype.card V := (le_max_right _ _).trans hN₀V
    have hin_indfree : ∀ {W : Type u} [Fintype W] (K : SimpleGraph W),
        K.IsInGraphProp P ↔ ¬F ⊴ K := fun K ↦
      ⟨fun ⟨e, he⟩ h ↦ he (h.trans (isoComapSymm K e).symm.isIndContained),
        fun hnot ↦ ⟨Fintype.equivFin _, fun h ↦ hnot (h.trans (isoComapSymm K _).isIndContained)⟩⟩
    have hbad : (G.nonMemberInducedSubsets P M : ℝ) ≤ δ₁ * ((Fintype.card V).choose M : ℝ) := by
      by_cases hMk : M < k
      · have hzero : G.nonMemberInducedSubsets P M = 0 := by
          rw [nonMemberInducedSubsets_eq_zero]; intro S hS; rw [hin_indfree]; rintro ⟨f⟩
          have hle := Fintype.card_le_of_embedding f.toEmbedding
          simp [hS] at hle; omega
        rw [hzero, Nat.cast_zero]; positivity
      · have hkM : k ≤ M := not_lt.mp hMk
        have : Finite (F ↪g G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
        have : Fintype (F ↪g G) := Fintype.ofFinite _
        have hcount_le : G.nonMemberInducedSubsets P M ≤
            Nat.card (F ↪g G) * (Fintype.card V - k).choose (M - k) := by
          rw [nonMemberInducedSubsets_def, Nat.card_eq_fintype_card]
          let badSets : Finset (Finset V) := ((univ : Finset V).powersetCard M).filter
            fun S : Finset V ↦ ¬(G.induce (S : Set V)).IsInGraphProp P
          let covers (f : F ↪g G) : Finset (Finset V) :=
            ((univ : Finset V).powersetCard M).filter fun S : Finset V ↦ univ.image f ⊆ S
          have hsub_bi : badSets ⊆ (univ : Finset (F ↪g G)).biUnion covers := fun S hS ↦ by
            have hnot := (Finset.mem_filter.mp hS).2
            rw [hin_indfree, not_not] at hnot
            rcases hnot with ⟨f⟩
            refine Finset.mem_biUnion.mpr ⟨(Embedding.induce (S : Set V)).comp f,
              Finset.mem_univ _, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, ?_⟩⟩
            intro v hv; rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact (f u).2
          have hcov_card : ∀ f : F ↪g G, #(covers f) = (Fintype.card V - k).choose (M - k) := by
            intro f
            have himg_card : #(univ.image f) = k := by
              rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
            have hrest_card : #((univ : Finset V) \ univ.image f) = Fintype.card V - k := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, himg_card]
            rw [← hrest_card, ← Finset.card_powersetCard]
            refine Finset.card_bij (fun S _ ↦ S \ univ.image f) ?_ ?_ ?_
            · intro S hS
              rcases Finset.mem_filter.mp hS with ⟨hSM, hfS⟩
              rw [Finset.mem_powersetCard] at hSM ⊢
              exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) subset_rfl,
                by rw [Finset.card_sdiff_of_subset hfS, hSM.2, himg_card]⟩
            · intro S₁ hS₁ S₂ hS₂ hEq
              rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2,
                ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2, hEq]
            · intro T hT
              rw [Finset.mem_powersetCard] at hT
              have hdisj : Disjoint T (univ.image f) :=
                Finset.disjoint_sdiff.symm.mono_left hT.1
              refine ⟨T ∪ univ.image f, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hT.2,
                  himg_card, Nat.sub_add_cancel hkM]⟩, Finset.subset_union_right⟩,
                Finset.union_sdiff_cancel_right hdisj⟩
          calc #badSets ≤ #((univ : Finset (F ↪g G)).biUnion covers) := Finset.card_le_card hsub_bi
            _ ≤ ∑ f : F ↪g G, #(covers f) := Finset.card_biUnion_le
            _ = Fintype.card (F ↪g G) * (Fintype.card V - k).choose (M - k) := by
                simp_rw [hcov_card]; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        have hV_lb := pow_le_factorial_mul_two_pow_mul_choose h2kV
        have hnat_choose : ((Fintype.card V).choose M : ℝ) * (M.choose k : ℝ) =
            ((Fintype.card V).choose k : ℝ) * ((Fintype.card V - k).choose (M - k) : ℝ) := by
          exact_mod_cast Nat.choose_mul (n := Fintype.card V) hkM
        have hMk_pos : (0 : ℝ) < (M.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkM
        have hden_pos : (0 : ℝ) < (M.choose k : ℝ) * (k.factorial : ℝ) * 2 ^ k + 1 := by positivity
        have hfrac : δ₁ / ((M.choose k : ℝ) * (k.factorial : ℝ) * 2 ^ k + 1) *
            ((k.factorial : ℝ) * 2 ^ k) ≤ δ₁ / (M.choose k : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos hMk_pos]; nlinarith [hδ₁.le]
        have hδ_le : δ ≤ δ₁ / ((M.choose k : ℝ) * (k.factorial : ℝ) * 2 ^ k + 1) := min_le_left _ _
        calc (G.nonMemberInducedSubsets P M : ℝ)
            ≤ (Nat.card (F ↪g G) : ℝ) * ((Fintype.card V - k).choose (M - k) : ℝ) := by
              exact_mod_cast hcount_le
          _ ≤ (δ * (Fintype.card V : ℝ) ^ k) * ((Fintype.card V - k).choose (M - k) : ℝ) := by
              gcongr
          _ ≤ (δ₁ / ((M.choose k : ℝ) * (k.factorial : ℝ) * 2 ^ k + 1)) *
                ((k.factorial : ℝ) * 2 ^ k * ((Fintype.card V).choose k : ℝ)) *
                ((Fintype.card V - k).choose (M - k) : ℝ) := by gcongr
          _ = (δ₁ / ((M.choose k : ℝ) * (k.factorial : ℝ) * 2 ^ k + 1) *
                ((k.factorial : ℝ) * 2 ^ k)) *
                (((Fintype.card V).choose k : ℝ) *
                  ((Fintype.card V - k).choose (M - k) : ℝ)) := by ring
          _ ≤ (δ₁ / (M.choose k : ℝ)) *
                (((Fintype.card V).choose k : ℝ) *
                  ((Fintype.card V - k).choose (M - k) : ℝ)) := by gcongr
          _ = (δ₁ / (M.choose k : ℝ)) * (((Fintype.card V).choose M : ℝ) * (M.choose k : ℝ)) := by
              rw [← hnat_choose]
          _ = δ₁ * ((Fintype.card V).choose M : ℝ) := by field_simp [hMk_pos.ne']
    obtain ⟨G', hG'P, hdist⟩ := hrem G hMV hbad
    exact ⟨G', (hin_indfree G').mp hG'P, hdist⟩

/-- **`SimpleGraph` Ruzsa–Szemerédi `(6, 3)`-Theorem**. -/
theorem ruzsa_szemeredi_six_three_graph.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (∀ S : Finset V, #S ≤ 6 → #((G.induce (S : Set V)).cliqueFinset 3) ≤ 2) →
      (#(G.cliqueFinset 3) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  obtain ⟨N₀, hRS⟩ := TauCeti.UniformHypergraph.ruzsa_szemeredi_six_three.{u} hε
  refine ⟨N₀, fun {V} _ _ G _ hcard h63 ↦ ?_⟩
  let H : TauCeti.UniformHypergraph 3 V :=
    { edges := G.cliqueFinset 3, edge_card := fun t ht ↦ (mem_cliqueFinset_iff.mp ht).2 }
  have hH63 : ∀ S : Finset V, #S ≤ 6 → #(H.induce S).edges ≤ 2 := fun S hS ↦ by
    have hbij : #((G.induce (S : Set V)).cliqueFinset 3) = #(H.induce S).edges := by
      refine Finset.card_bij (fun t' _ ↦ t'.map (Function.Embedding.subtype _)) ?_ ?_ ?_
      · intro t' ht'
        have htcl := mem_cliqueFinset_iff.mp ht'
        rw [TauCeti.UniformHypergraph.mem_induce_edges_iff]
        refine ⟨mem_cliqueFinset_iff.mpr ⟨fun x hx y hy hxy ↦ ?_, by simp [htcl.2]⟩,
          fun v hv ↦ by rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.2⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
        exact htcl.1 ha hb (fun h ↦ hxy (congrArg Subtype.val h))
      · intro _ _ _ _ h; exact (Finset.mapEmbedding (Function.Embedding.subtype _)).injective h
      · intro t ht
        rw [TauCeti.UniformHypergraph.mem_induce_edges_iff] at ht
        have htcl := mem_cliqueFinset_iff.mp ht.1
        have hmap : (t.subtype (· ∈ S)).map (Function.Embedding.subtype (· ∈ (S : Set V))) = t := by
          ext v; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
          exact ⟨fun ⟨x, hx, hEq⟩ ↦ hEq ▸ hx, fun hv ↦ ⟨⟨v, ht.2 hv⟩, hv, rfl⟩⟩
        refine ⟨t.subtype (· ∈ S), mem_cliqueFinset_iff.mpr ⟨fun x hx y hy hxy ↦
          htcl.1 (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
            (fun h ↦ hxy (Subtype.ext h)), ?_⟩, hmap⟩
        rw [← Finset.card_map (Function.Embedding.subtype (· ∈ (S : Set V))), hmap, htcl.2]
    rw [← hbij]; exact h63 S hS
  simpa [H] using hRS hcard H hH63

/-- **Edge-disjoint triangles bound**: every graph on `≥ N₀` vertices with `EdgeDisjointTriangles`
has at most `ε * |V| ^ 2` triangles. -/
theorem edgeDisjointTriangles_card_cliqueFinset_le.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.EdgeDisjointTriangles →
      (#(G.cliqueFinset 3) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  obtain ⟨δ, hδ, htri⟩ := triangle_removal_of_hypergraph_removal.{u} hε
  refine ⟨⌈(1 : ℝ) / δ⌉₊ + 1, fun {V} _ _ G _ hcard hedt ↦ ?_⟩
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  have htri_le_sq : (#(G.cliqueFinset 3) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have h1 : 3 * #(G.cliqueFinset 3) ≤ #G.edgeFinset := hedt.card_edgeFinset_le
    have h2 : #G.edgeFinset ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
    have h3 : (Fintype.card V).choose 2 ≤ Fintype.card V ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact_mod_cast (show #(G.cliqueFinset 3) ≤ Fintype.card V ^ 2 by omega)
  have h1_le : 1 ≤ δ * (Fintype.card V : ℝ) := by
    have hN : (1 : ℝ) / δ ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hcard)
    linarith [(div_le_iff₀ hδ).mp hN]
  have htri_bound : (#(G.cliqueFinset 3) : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 3 :=
    calc (#(G.cliqueFinset 3) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := htri_le_sq
      _ = 1 * (Fintype.card V : ℝ) ^ 2 := (one_mul _).symm
      _ ≤ (δ * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ^ 2 := by gcongr
      _ = δ * (Fintype.card V : ℝ) ^ 3 := by ring
  obtain ⟨G', _, hG'le, hG'del, hG'cf⟩ := htri G htri_bound
  have hfar : G.FarFromTriangleFree ((#(G.cliqueFinset 3) : ℝ) / (Fintype.card V : ℝ) ^ 2) :=
    hedt.farFromTriangleFree (by rw [Nat.cast_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hV_pos.ne')])
  have hdel_ge : (#(G.cliqueFinset 3) : ℝ) ≤ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
    have h := (farFromTriangleFree_iff.mp hfar) hG'le hG'cf
    rw [Nat.cast_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hV_pos.ne')] at h
    have hsub : G'.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hG'le
    rwa [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  exact hdel_ge.trans hG'del

/-- **Locally linear graph edge bound**: every `LocallyLinear` graph on `≥ N₀` vertices has at
most `ε * |V| ^ 2` edges. -/
theorem locallyLinear_card_edgeFinset_le.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.LocallyLinear →
      (#G.edgeFinset : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N₀, htri⟩ := edgeDisjointTriangles_card_cliqueFinset_le.{u} (show 0 < ε / 3 by positivity)
  refine ⟨N₀, fun {V} _ _ G _ hcard hG ↦ ?_⟩
  have hcast : (#G.edgeFinset : ℝ) = 3 * (#(G.cliqueFinset 3) : ℝ) := by
    exact_mod_cast hG.card_edgeFinset
  rw [hcast]; linarith [htri G hcard hG.edgeDisjointTriangles]

/-- Ruzsa–Szemerédi number subquadratic bound: eventually
`ruzsaSzemerediNumberNat N ≤ ε * N ^ 2`. -/
theorem ruzsaSzemerediNumberNat_le_mul_sq {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (ruzsaSzemerediNumberNat N : ℝ) ≤ ε * (N : ℝ) ^ 2 := by
  obtain ⟨N₀, htri⟩ := edgeDisjointTriangles_card_cliqueFinset_le.{0} hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨G, _, hcard, hG⟩ := ruzsaSzemerediNumber_spec (α := Fin N)
  rw [← ruzsaSzemerediNumberNat_card, Fintype.card_fin] at hcard
  rw [← hcard]
  simpa only [Fintype.card_fin] using htri G (by simpa only [Fintype.card_fin] using hN)
    hG.edgeDisjointTriangles

/-- **Ruzsa–Szemerédi asymptotic subquadratic bound**: `ruzsaSzemerediNumberNat N = o(N ^ 2)`. -/
theorem ruzsaSzemerediNumberNat_isLittleO_sq :
    Asymptotics.IsLittleO Filter.atTop
      (fun N : ℕ ↦ (ruzsaSzemerediNumberNat N : ℝ)) (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := ruzsaSzemerediNumberNat_le_mul_sq hε
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  rw [Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg _)]
  exact hN₀ N hN

end HereditaryGraphRemoval

/-! ### Section 3: Roth's `3`-AP Theorem, Behrend Superpolynomial Gap, and Witnesses -/

section RothAndBehrend

private def rothTripleEmb (N : ℕ) (A : Finset ℕ) (hA : A ⊆ range N) :
    Fin N × {a : ℕ // a ∈ A} ↪ Fin N × Fin (2 * N) × Fin (3 * N) where
  toFun xa := (xa.1, ⟨xa.1.1 + xa.2.1, by have := Finset.mem_range.mp (hA xa.2.2); omega⟩,
    ⟨xa.1.1 + 2 * xa.2.1, by have := Finset.mem_range.mp (hA xa.2.2); omega⟩)
  inj' := by
    rintro ⟨x₁, ⟨a₁, _⟩⟩ ⟨x₂, ⟨a₂, _⟩⟩ h
    have h1 : x₁ = x₂ := congrArg Prod.fst h
    have h2 : x₁.1 + a₁ = x₂.1 + a₂ := congrArg (fun p ↦ p.2.1.1) h
    subst h1; exact Prod.ext rfl (Subtype.ext (Nat.add_left_cancel h2))

private def rothTriples (N : ℕ) (A : Finset ℕ) (hA : A ⊆ range N) :
    Finset (Fin N × Fin (2 * N) × Fin (3 * N)) :=
  (univ ×ˢ A.attach).map (rothTripleEmb N A hA)

private lemma mem_rothTriples_iff {N : ℕ} {A : Finset ℕ} {hA : A ⊆ range N}
    {p : Fin N × Fin (2 * N) × Fin (3 * N)} :
    p ∈ rothTriples N A hA ↔
      ∃ (x : Fin N) (a : ℕ), a ∈ A ∧ p.1 = x ∧ p.2.1.1 = x.1 + a ∧ p.2.2.1 = x.1 + 2 * a := by
  simp only [rothTriples, rothTripleEmb, Finset.mem_map, Finset.mem_product, Finset.mem_univ,
    Finset.mem_attach, true_and, Prod.exists, Subtype.exists]
  exact ⟨fun ⟨x, a, ha, hEq⟩ ↦ hEq ▸ ⟨x, a, ha, rfl, rfl, rfl⟩, fun ⟨x, a, ha, h1, h2, h3⟩ ↦ by
    rcases p with ⟨p1, p2, p3⟩
    exact ⟨x, a, ha, Prod.ext h1.symm (Prod.ext (Fin.ext h2.symm) (Fin.ext h3.symm))⟩⟩

private lemma explicitDisjoint_rothTriples {N : ℕ} {A : Finset ℕ} {hA : A ⊆ range N} :
    TripartiteFromTriangles.ExplicitDisjoint (rothTriples N A hA) where
  inj₀ a b c a' h₁ h₂ := by
    rcases mem_rothTriples_iff.mp h₁ with ⟨x₁, d₁, _, hx₁, hb₁, hc₁⟩
    rcases mem_rothTriples_iff.mp h₂ with ⟨x₂, d₂, _, hx₂, hb₂, hc₂⟩
    dsimp only at hx₁ hb₁ hc₁ hx₂ hb₂ hc₂; rw [hx₁, hx₂]; exact Fin.ext (by omega)
  inj₁ a b c b' h₁ h₂ := by
    rcases mem_rothTriples_iff.mp h₁ with ⟨x₁, d₁, _, hx₁, hb₁, hc₁⟩
    rcases mem_rothTriples_iff.mp h₂ with ⟨x₂, d₂, _, hx₂, hb₂, hc₂⟩
    dsimp only at hx₁ hb₁ hc₁ hx₂ hb₂ hc₂
    have hx : x₁.1 = x₂.1 := by rw [← hx₁, hx₂]
    exact Fin.ext (by omega)
  inj₂ a b c c' h₁ h₂ := by
    rcases mem_rothTriples_iff.mp h₁ with ⟨x₁, d₁, _, hx₁, hb₁, hc₁⟩
    rcases mem_rothTriples_iff.mp h₂ with ⟨x₂, d₂, _, hx₂, hb₂, hc₂⟩
    dsimp only at hx₁ hb₁ hc₁ hx₂ hb₂ hc₂
    have hx : x₁.1 = x₂.1 := by rw [← hx₁, hx₂]
    exact Fin.ext (by omega)

private lemma noAccidental_rothTriples {N : ℕ} {A : Finset ℕ} {hA : A ⊆ range N}
    (hAP : ThreeAPFree (A : Set ℕ)) :
    TripartiteFromTriangles.NoAccidental (rothTriples N A hA) where
  eq_or_eq_or_eq a a' b b' c c' h₁ h₂ h₃ := by
    rcases mem_rothTriples_iff.mp h₁ with ⟨x₁, d₁, hd₁, hx₁, hb₁, hc₁⟩
    rcases mem_rothTriples_iff.mp h₂ with ⟨x₂, d₂, hd₂, hx₂, hb₂, hc₂⟩
    rcases mem_rothTriples_iff.mp h₃ with ⟨x₃, d₃, hd₃, hx₃, hb₃, hc₃⟩
    dsimp only at hx₁ hb₁ hc₁ hx₂ hb₂ hc₂ hx₃ hb₃ hc₃
    have hx23 : x₂.1 = x₃.1 := by rw [← hx₂, hx₃]
    have hd32 : d₃ = d₂ := hAP hd₃ hd₂ hd₁ (by omega)
    exact Or.inr (Or.inl (Fin.ext (by omega)))

/-- **Roth's `3`-AP theorem deduced directly from triangle removal**. -/
theorem roth_threeAP_of_triangle_removal {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Finset ℕ, A ⊆ range N → ε * (N : ℝ) ≤ (#A : ℝ) → ¬ThreeAPFree (A : Set ℕ) := by
  classical
  obtain ⟨δ, hδ, htri⟩ := triangle_removal_of_hypergraph_removal.{0} (show 0 < ε / 72 by positivity)
  refine ⟨max 1 (⌈(1 : ℝ) / (216 * δ)⌉₊ + 1), le_max_left _ _, fun N hN A hAN hAε hAP ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let t := rothTriples N A hAN
  have hexp : TripartiteFromTriangles.ExplicitDisjoint t := explicitDisjoint_rothTriples
  have hnoacc : TripartiteFromTriangles.NoAccidental t := noAccidental_rothTriples hAP
  let G : SimpleGraph (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) := TripartiteFromTriangles.graph t
  have hcardV : Fintype.card (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) = 6 * N := by simp; omega
  have hcard_t : #t = N * #A := by simp [t, rothTriples]
  have htri_cnt : #(G.cliqueFinset 3) = N * #A := by
    rw [TripartiteFromTriangles.card_triangles, hcard_t]
  have hA_le_N : #A ≤ N := (Finset.card_le_card hAN).trans_eq (Finset.card_range N)
  have h1_le : 1 ≤ 216 * δ * (N : ℝ) := by
    have hN' : (1 : ℝ) / (216 * δ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hN))
    linarith [(div_le_iff₀ (by positivity : 0 < 216 * δ)).mp hN']
  have htri_bound : (#(G.cliqueFinset 3) : ℝ) ≤
      δ * (Fintype.card (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) : ℝ) ^ 3 := by
    rw [htri_cnt, hcardV]
    have hle_sq : ((N * #A : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast (show N * #A ≤ N ^ 2 by rw [sq]; exact Nat.mul_le_mul_left N hA_le_N)
    calc ((N * #A : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := hle_sq
      _ = 1 * (N : ℝ) ^ 2 := (one_mul _).symm
      _ ≤ (216 * δ * (N : ℝ)) * (N : ℝ) ^ 2 := by gcongr
      _ = δ * ((6 * N : ℕ) : ℝ) ^ 3 := by push_cast; ring
  obtain ⟨G', _, hG'le, hG'del, hG'cf⟩ := htri G htri_bound
  have hfar : G.FarFromTriangleFree ((#t : ℝ) / ((6 * N : ℕ) : ℝ) ^ 2) := by
    refine TripartiteFromTriangles.farFromTriangleFree t ?_
    have hsum : Fintype.card (Fin N) + Fintype.card (Fin (2 * N)) + Fintype.card (Fin (3 * N)) =
        6 * N := by simp; omega
    rw [hsum, Nat.cast_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (by positivity))]
  have hdel_ge : (#t : ℝ) ≤ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
    have h := (farFromTriangleFree_iff.mp hfar) hG'le hG'cf
    rw [hcardV, Nat.cast_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (by positivity))] at h
    have hsub : G'.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hG'le
    rwa [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [show (Fintype.card (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) : ℝ) = 6 * (N : ℝ) by
    exact_mod_cast hcardV] at hG'del
  have ht_ge : ε * (N : ℝ) ^ 2 ≤ (#t : ℝ) := by rw [hcard_t, Nat.cast_mul]; nlinarith
  have hdel_lt : (#(G.edgeFinset \ G'.edgeFinset) : ℝ) < ε * (N : ℝ) ^ 2 :=
    calc (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ (ε / 72) * (6 * (N : ℝ)) ^ 2 := hG'del
      _ = (ε / 2) * (N : ℝ) ^ 2 := by ring
      _ < ε * (N : ℝ) ^ 2 := by nlinarith [sq_pos_of_pos hN_pos]
  linarith

/-- Roth number sublinear bound deduced from triangle removal. -/
theorem rothNumberNat_le_mul_of_triangle_removal {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (rothNumberNat N : ℝ) ≤ ε * (N : ℝ) := by
  obtain ⟨N₀, _, hroth⟩ := roth_threeAP_of_triangle_removal hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨A, hAN, hAcard, hAP⟩ := rothNumberNat_spec N
  rw [← hAcard]; exact le_of_not_gt fun hgt ↦ hroth N hN A hAN hgt.le hAP

/-- **Roth–Behrend asymptotic sandwich**: `N * exp (-4 * √(log N)) ≤ rothNumberNat N = o(N)`. -/
theorem roth_behrend_asymptotic_sandwich :
    (∀ N : ℕ, (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ (rothNumberNat N : ℝ)) ∧
    Asymptotics.IsLittleO Filter.atTop (fun N : ℕ ↦ (rothNumberNat N : ℝ)) (fun N : ℕ ↦ (N : ℝ)) :=
  ⟨fun _ ↦ Behrend.roth_lower_bound, rothNumberNat_isLittleO_id⟩

/-- **Behrend Superpolynomial Barrier for `SimpleGraph` Triangle Removal**. -/
theorem behrend_no_poly_triangle_removal {c : ℝ} (hc : 0 < c) (d : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∃ G : SimpleGraph (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)),
        ∃ ε : ℝ, 0 < ε ∧
          (∀ [DecidableRel G.Adj],
            (#(G.cliqueFinset 3) : ℝ) ≤
              c * ε ^ d * (Fintype.card (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) : ℝ) ^ 3) ∧
          ∀ G' : SimpleGraph (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)),
            G' ≤ G → G'.CliqueFree 3 →
            ε * (Fintype.card (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) : ℝ) ^ 2 <
              (graphEditDistance G G' : ℝ) := by
  classical
  obtain ⟨N, hN1, H, ε, hε, htri, hdel⟩ := TauCeti.UniformHypergraph.behrend_no_poly_removal hc d
  let G : SimpleGraph (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) := simpleGraphOfUniform H
  refine ⟨N, hN1, G, ε, hε, fun {decG} ↦ ?_, fun G' hG'le hG'cf ↦ ?_⟩
  · have hG_toU : G.toUniformHypergraph = H := toUniformHypergraph_simpleGraphOfUniform H
    have htop_eq : (TauCeti.UniformHypergraph.complete 2 (Fin 3)) =
        (⊤ : SimpleGraph (Fin 3)).toUniformHypergraph := by
      ext e
      rw [TauCeti.UniformHypergraph.mem_edges_complete, mem_toUniformHypergraph_edges,
        isNClique_iff]
      exact ⟨fun hc ↦ ⟨fun _ _ _ _ huv ↦ huv, hc⟩, fun h ↦ h.2⟩
    have hcount_le : (#(G.cliqueFinset 3) : ℝ) ≤
        ((TauCeti.UniformHypergraph.complete 2 (Fin 3)).injHomCount H : ℝ) := by
      rw [htop_eq, ← hG_toU, injHomCount_toUniformHypergraph,
        ← card_injective_hom_eq_labelledCopyCount, card_injective_top_hom G, card_top_hom,
        Fintype.card_fin]
      exact_mod_cast Nat.le_mul_of_pos_left (#(G.cliqueFinset 3)) (Nat.factorial_pos 3)
    exact hcount_le.trans htri
  · have hG_toU : G.toUniformHypergraph = H := toUniformHypergraph_simpleGraphOfUniform H
    have hH'sub : G'.toUniformHypergraph.edges ⊆ H.edges := by
      rw [← hG_toU]; intro e he
      obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (G'.toUniformHypergraph.edge_card e he)
      exact insert_mem_toUniformHypergraph_edges.mpr
        (hG'le (insert_mem_toUniformHypergraph_edges.mp he))
    have hH'free :
        ¬(TauCeti.UniformHypergraph.complete 2 (Fin 3)).Embeds G'.toUniformHypergraph := by
      intro hemb
      rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
      rw [TauCeti.UniformHypergraph.isEmbed_iff] at hf
      refine hG'cf (univ.image f) ⟨fun x hx y hy hxy ↦ ?_, by
        rw [Finset.card_image_of_injective _ hf.1, Finset.card_univ, Fintype.card_fin]⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
      have hmem :
          ({a, b} : Finset (Fin 3)) ∈ (TauCeti.UniformHypergraph.complete 2 (Fin 3)).edges := by
        rw [TauCeti.UniformHypergraph.mem_edges_complete,
          Finset.card_pair (fun h ↦ hxy (congrArg f h))]
      have himg := hf.2.image_mem hmem
      rw [Finset.image_insert, Finset.image_singleton] at himg
      exact insert_mem_toUniformHypergraph_edges.mp himg
    have hdist_eq : graphEditDistance G G' = #(H.edges \ G'.toUniformHypergraph.edges) := by
      rw [graphEditDistance_def, ← hG_toU]
      have hsub_e : G'.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hG'le
      have hsym : G.edgeFinset ∆ G'.edgeFinset = G.edgeFinset \ G'.edgeFinset := by
        rw [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hsub_e, Finset.union_empty]
      rw [hsym, card_sdiff_edgeFinset_eq_toUniform_sdiff]
    rw [hdist_eq]; exact hdel G'.toUniformHypergraph hH'sub hH'free

end RothAndBehrend

section Witnesses

/-- Every complete bipartite graph `completeBipartiteGraph α β` is triangle-free. -/
theorem completeBipartiteGraph_cliqueFree_three (α β : Type*) :
    (completeBipartiteGraph α β).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp ht
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp [completeBipartiteGraph] at hxy hxz hyz

/-- The complete graph on `Fin 3` is not triangle-free (contrasting `K_{n, n}`). -/
theorem not_cliqueFree_top_fin_three : ¬(⊤ : SimpleGraph (Fin 3)).CliqueFree 3 := fun hcf ↦
  hcf Finset.univ ⟨fun _ _ _ _ h ↦ h, by simp⟩

/-- Being regular of degree `k` (`1 ≤ k`) is not a hereditary graph property. -/
theorem not_isHereditaryGraphProp_isRegularOfDegree {k : ℕ} (hk : 1 ≤ k) :
    ¬IsHereditaryGraphProp (fun _ G ↦ ∀ [DecidableRel G.Adj], G.IsRegularOfDegree k) := by
  classical
  intro hP
  have htop : ∀ [DecidableRel (⊤ : SimpleGraph (Fin (k + 1))).Adj],
      (⊤ : SimpleGraph (Fin (k + 1))).IsRegularOfDegree k := fun {inst} ↦ by
    rw [Subsingleton.elim inst _]
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using
      IsRegularOfDegree.top (V := Fin (k + 1))
  let S : Finset (Fin (k + 1)) := {⟨0, by omega⟩}
  obtain ⟨e, he⟩ := hP.2 S htop
  let K := ((⊤ : SimpleGraph (Fin (k + 1))).induce (S : Set (Fin (k + 1)))).comap e.symm
  have h0 : K.degree (e ⟨⟨0, by omega⟩, by simp [S]⟩) = k := he _
  have hlt : K.degree (e ⟨⟨0, by omega⟩, by simp [S]⟩) < 1 := by
    have hcard : Fintype.card (Fin (Fintype.card S)) = 1 := by simp [S]
    simpa [hcard] using K.degree_lt_card_verts (e ⟨⟨0, by omega⟩, by simp [S]⟩)
  omega

/-- **Sharpness of hereditariness for `SimpleGraph` induced removal**. -/
theorem not_hereditary_graph_removal_without_hereditary {ε : ℝ} (hε1 : ε < 1) :
    ∃ P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop,
      (∀ ⦃n : ℕ⦄ ⦃G₁ G₂ : SimpleGraph (Fin n)⦄, Nonempty (G₁ ≃g G₂) → P n G₁ → P n G₂) ∧
      ∀ {δ : ℝ}, 0 < δ → ∀ {M : ℕ}, 2 ≤ M →
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
          M ≤ n ∧
          (G.nonMemberInducedSubsets P M : ℝ) ≤ δ * (n.choose M : ℝ) ∧
          ∀ G' : SimpleGraph (Fin n), G'.IsInGraphProp P →
            ε * (n.choose 2 : ℝ) < (graphEditDistance G G' : ℝ) := by
  classical
  let P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop := fun n G ↦ (Even n ∧ G = ⊥) ∨ (Odd n ∧ G = ⊤)
  refine ⟨P, fun _ G₁ G₂ ⟨φ⟩ h₁ ↦ ?_, fun {δ} hδ {M} h2M ↦ ?_⟩
  · rcases h₁ with ⟨hev, rfl⟩ | ⟨hodd, rfl⟩
    · exact Or.inl ⟨hev, by ext u v; simp [← φ.symm.map_rel_iff]⟩
    · refine Or.inr ⟨hodd, ?_⟩
      ext u v; simp only [top_adj]; refine ⟨G₂.ne_of_adj, fun huv ↦ ?_⟩
      exact φ.symm.map_rel_iff.mp (by simp [φ.symm.injective.ne_iff.mpr huv])
  · have hchoose_pos : (0 : ℝ) < ((M + 1).choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ M + 1)
    rcases Nat.even_or_odd M with hMeven | hModd
    · refine ⟨M + 1, (⊥ : SimpleGraph (Fin (M + 1))), Nat.le_succ M, ?_, ?_⟩
      · have hzero : (⊥ : SimpleGraph (Fin (M + 1))).nonMemberInducedSubsets P M = 0 := by
          rw [nonMemberInducedSubsets_eq_zero]
          intro S hS
          refine ⟨Fintype.equivFin S, Or.inl ⟨?_, ?_⟩⟩
          · simpa [hS] using hMeven
          · ext i j; simp
        rw [hzero, Nat.cast_zero]; positivity
      · intro G' ⟨e, hG'⟩
        have htop_map : G'.comap e.symm = ⊤ := by
          rcases hG' with ⟨hev, _⟩ | ⟨_, htop⟩
          · rw [Fintype.card_fin] at hev; exact (Nat.not_even_iff_odd.mpr hMeven.add_one hev).elim
          · exact htop
        have hG'top : G' = ⊤ := by
          ext u v
          have h := congrArg (fun K : SimpleGraph _ ↦ K.Adj (e u) (e v)) htop_map
          simpa [comap_adj, Equiv.symm_apply_apply] using h
        have hedit : graphEditDistance (⊥ : SimpleGraph (Fin (M + 1))) G' = (M + 1).choose 2 := by
          rw [graphEditDistance_def, hG'top]
          refine (congrArg Finset.card ?_).trans
            (by simpa only [Fintype.card_fin] using
              card_edgeFinset_top_eq_card_choose_two (V := Fin (M + 1)))
          ext e; simp [Finset.mem_symmDiff]
        rw [hedit]; nlinarith
    · refine ⟨M + 1, (⊤ : SimpleGraph (Fin (M + 1))), Nat.le_succ M, ?_, ?_⟩
      · have hzero : (⊤ : SimpleGraph (Fin (M + 1))).nonMemberInducedSubsets P M = 0 := by
          rw [nonMemberInducedSubsets_eq_zero]
          intro S hS
          refine ⟨Fintype.equivFin S, Or.inr ⟨?_, ?_⟩⟩
          · simpa [hS] using hModd
          · ext i j; simp only [comap_adj, top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
        rw [hzero, Nat.cast_zero]; positivity
      · intro G' ⟨e, hG'⟩
        have hbot_map : G'.comap e.symm = ⊥ := by
          rcases hG' with ⟨_, hbot⟩ | ⟨hodd, _⟩
          · exact hbot
          · rw [Fintype.card_fin] at hodd
            exact (Nat.not_odd_iff_even.mpr (hModd.add_odd odd_one) hodd).elim
        have hG'bot : G' = ⊥ := by
          ext u v
          have h := congrArg (fun K : SimpleGraph _ ↦ K.Adj (e u) (e v)) hbot_map
          simpa [comap_adj, Equiv.symm_apply_apply] using h
        have hedit : graphEditDistance (⊤ : SimpleGraph (Fin (M + 1))) G' = (M + 1).choose 2 := by
          rw [graphEditDistance_def, hG'bot]
          refine (congrArg Finset.card ?_).trans
            (by simpa only [Fintype.card_fin] using
              card_edgeFinset_top_eq_card_choose_two (V := Fin (M + 1)))
          ext e; simp [Finset.mem_symmDiff]
        rw [hedit]; nlinarith

end Witnesses

end SimpleGraph

namespace Nat

/-- **Roth's `3`-term arithmetic progression theorem** on `{0, ..., N - 1}`: for every `α > 0`,
any sufficiently large `N` and subset `A ⊆ {0, ..., N - 1}` of size at least `α * N` contains
a nontrivial three-term arithmetic progression `a, a + d, a + 2 * d` (`0 < d`). -/
theorem roth_three_term_ap {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ, (∀ a ∈ A, a < N) →
      α * (N : ℝ) ≤ (#A : ℝ) →
        ∃ a d, 0 < d ∧ a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A := by
  obtain ⟨N₀, _, hroth⟩ := SimpleGraph.roth_threeAP_of_triangle_removal hα
  refine ⟨N₀, fun N hN A hAN hcard ↦ ?_⟩
  have hsub : A ⊆ Finset.range N := fun a ha ↦ Finset.mem_range.mpr (hAN a ha)
  have hnot : ¬ThreeAPFree (A : Set ℕ) := hroth N hN A hsub hcard
  simp only [ThreeAPFree, not_forall] at hnot
  rcases hnot with ⟨a, ha, b, hb, c, hc, habc, hab⟩
  rw [Finset.mem_coe] at ha hb hc
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a, b - a, by omega, ha, ?_, ?_⟩
    · convert hb using 1; omega
    · convert hc using 1; omega
  · refine ⟨c, a - b, by omega, hc, ?_, ?_⟩
    · convert hb using 1; omega
    · convert ha using 1; omega

end Nat
