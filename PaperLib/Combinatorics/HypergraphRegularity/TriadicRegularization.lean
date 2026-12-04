module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import TauCeti.Combinatorics.Hypergraph.PairColor.SeededRegularization
public import TauCeti.Combinatorics.Hypergraph.Triadic.CountingParameters
public import TauCeti.Combinatorics.Hypergraph.Triadic.Nontransversal
public import TauCeti.Combinatorics.Hypergraph.Triadic.StrongTopRegularization

import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
import TauCeti.Combinatorics.Hypergraph.PairColor.Cleanup
import TauCeti.Combinatorics.Hypergraph.Triadic.InducedCounting
import TauCeti.Combinatorics.Hypergraph.Triadic.PairRecoloring
import TauCeti.Combinatorics.Hypergraph.Triadic.Slicing

/-!
# Two-Color Encoding, Global Triadic Regularization, and Induced `3`-Graph Counting

This module bridges uncolored `3`-uniform hypergraphs (`TauCeti.UniformHypergraph 3 V`) with totally
colored `3`-graphs (`TauCeti.Colored3Graph κ V`) and completes the global scheduled-rank
Rödl–Schacht triadic regularization and induced `3`-uniform hypergraph counting pipeline:

1. **Two-color encoding, patterns, and edit discrepancy**: `UniformHypergraph.toColored3Graph`,
   `Colored3Graph.toUniformHypergraph`, `UniformHypergraph.equivColored3GraphBool`,
   `UniformHypergraph.toPattern3`, `UniformHypergraph.inducedEmbedCopies`,
   `UniformHypergraph.inducedEmbedCount`, agreement with colored induced copies
   (`UniformHypergraph.isInducedCopy_toColored3Graph_iff`,
   `UniformHypergraph.inducedCopies_toColored3Graph`,
   `UniformHypergraph.inducedCopyCount_toColored3Graph`), exact edit-discrepancy dictionary
   (`UniformHypergraph.editDiscrepancy3_toColored3Graph`), and the induced-count edit Lipschitz
   bound (`UniformHypergraph.abs_inducedEmbedCount_sub_le_editDist`).
2. **Singleton-skeleton base regularity**: support cardinality bound `#P.support ≤ 1` over `⊥`
   (`Polyad3.card_support_bot_le_one`), `(δ, r)`-top regularity over every polyad of
   `(⊥, pairColors)` (`Colored3Graph.isTopRegularOverPolyad_bot`), and vanishing exceptional polyad
   mass (`Colored3Graph.exceptionalPolyadMass_bot`, `Colored3Graph.topRegularOverMostPolyads_bot`).
3. **Induced `3`-uniform hypergraph counting**: global induced embedding count approximation over a
   regular triadic polyad decomposition
   (`UniformHypergraph.abs_inducedEmbedCount_sub_expectedInducedCount_le`).
4. **Global scheduled-rank Rödl–Schacht triadic regularization**: monochromatic `1`-color pair
   system (`PairColorSystem.monoPairColors`), vertex-only coarsening fiber bound
   (`Polyad3.card_coarsen_fiber_id_le`), palette-relabeling invariance of pair-color regularity
   (`PairColorSystem.IsRegularPair.relabel`, `PairSkeleton3.IsPairColorRegular.relabel`), explicit
   complexity bound `UniformHypergraph.triadicRegularityBound`, global triadic decomposition for
   finite colored `3`-graphs (`Colored3Graph.exists_triadicRegularization`) and uncolored
   `3`-uniform hypergraphs (`UniformHypergraph.exists_triadicRegularization`), and nontrivial
   witnesses on `Fin 4`.

## Main declarations

- `UniformHypergraph.toColored3Graph`, `Colored3Graph.toUniformHypergraph`,
  `UniformHypergraph.equivColored3GraphBool`
- `UniformHypergraph.toPattern3`, `UniformHypergraph.inducedEmbedCopies`,
  `UniformHypergraph.inducedEmbedCount`
- `UniformHypergraph.isInducedCopy_toColored3Graph_iff`,
  `UniformHypergraph.inducedCopyCount_toColored3Graph`,
  `UniformHypergraph.editDiscrepancy3_toColored3Graph`,
  `UniformHypergraph.abs_inducedEmbedCount_sub_le_editDist`
- `Polyad3.card_support_bot_le_one`, `Colored3Graph.isTopRegularOverPolyad_bot`,
  `Colored3Graph.exceptionalPolyadMass_bot`,
  `Colored3Graph.topRegularOverMostPolyads_bot`
- `UniformHypergraph.abs_inducedEmbedCount_sub_expectedInducedCount_le`
- `PairColorSystem.monoPairColors`, `Polyad3.card_coarsen_fiber_id_le`,
  `PairColorSystem.pairColorDensity_relabel`, `PairColorSystem.IsRegularPair.relabel`,
  `PairSkeleton3.IsPairColorRegular.relabel`, `UniformHypergraph.triadicRegularityBound`,
  `Colored3Graph.exists_triadicRegularization`, `UniformHypergraph.exists_triadicRegularization`
-/

public section

open Finset TauCeti
open scoped symmDiff

/-! ### Two-color encoding of `3`-uniform hypergraphs and induced `3`-uniform patterns -/

namespace UniformHypergraph

section ToColored3Graph

open TauCeti.UniformHypergraph

variable {V : Type*} [DecidableEq V]

/-- The `{false, true}`-colored `3`-graph `χ_H` associated to a `3`-uniform hypergraph `H` on `V`,
coloring each `s : Set.powersetCard V 3` by `true` iff `(s : Finset V) ∈ H.edges`. -/
def toColored3Graph (H : UniformHypergraph 3 V) : Colored3Graph Bool V where
  color s := decide ((s : Finset V) ∈ H.edges)

/-- Definitional equality unfolding `toColored3Graph H`. -/
lemma toColored3Graph_def (H : UniformHypergraph 3 V) :
    toColored3Graph H = ⟨fun s ↦ decide ((s : Finset V) ∈ H.edges)⟩ := by rfl

/-- Color of a triple `s` in `toColored3Graph H`: `true` iff `(s : Finset V) ∈ H.edges`. -/
@[simp, grind =] lemma color_toColored3Graph (H : UniformHypergraph 3 V)
    (s : Set.powersetCard V 3) :
    (toColored3Graph H).color s = decide ((s : Finset V) ∈ H.edges) := by rfl

/-- The empty `3`-uniform hypergraph maps to the constant-`false` triple coloring. -/
@[simp, grind =] theorem toColored3Graph_empty :
    toColored3Graph (empty 3 V) = Colored3Graph.const false := by ext s; simp

/-- On a finite vertex type, the complete `3`-uniform hypergraph maps to the constant-`true`
triple coloring. -/
@[simp, grind =] theorem toColored3Graph_complete [Fintype V] :
    toColored3Graph (complete 3 V) = Colored3Graph.const true := by ext s; simp

end ToColored3Graph

end UniformHypergraph

namespace Colored3Graph

section ToUniformHypergraph

open TauCeti.Colored3Graph

variable {V : Type*} [Fintype V]

/-- The `3`-uniform hypergraph `𝓤(K)` on a finite vertex type `V` associated to a
`{false, true}`-colored `3`-graph `K`, retaining the `3`-element subsets colored `true`. -/
def toUniformHypergraph (K : Colored3Graph Bool V) : UniformHypergraph 3 V where
  edges := (univ.filter fun s : Set.powersetCard V 3 ↦ K.color s = true).map
    ⟨Subtype.val, Subtype.val_injective⟩
  edge_card e he := by rcases mem_map.mp he with ⟨s, _, rfl⟩; exact Set.powersetCard.card_eq s

/-- Definitional equality unfolding `toUniformHypergraph K`. -/
lemma toUniformHypergraph_def (K : Colored3Graph Bool V) :
    toUniformHypergraph K = ⟨(univ.filter fun s : Set.powersetCard V 3 ↦ K.color s = true).map
      ⟨Subtype.val, Subtype.val_injective⟩,
      fun e he ↦ by rcases mem_map.mp he with ⟨s, _, rfl⟩; exact Set.powersetCard.card_eq s⟩ := by
  rfl

/-- An edge belongs to `toUniformHypergraph K` iff it has size `3` and color `true` in `K`. -/
@[simp, grind =] lemma mem_toUniformHypergraph_edges_iff {K : Colored3Graph Bool V}
    {e : Finset V} :
    e ∈ (toUniformHypergraph K).edges ↔
      ∃ h : #e = 3, K.color (Set.powersetCard.ofCard h) = true := by
  rw [toUniformHypergraph_def]
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
  refine ⟨?_, fun ⟨h, hc⟩ ↦ ⟨Set.powersetCard.ofCard h, hc, rfl⟩⟩
  rintro ⟨s, hc, rfl⟩
  exact ⟨Set.powersetCard.card_eq s, by simpa using hc⟩

/-- A `3`-element subset `s` belongs to `(toUniformHypergraph K).edges` iff `K.color s = true`. -/
lemma coe_mem_toUniformHypergraph_edges_iff {K : Colored3Graph Bool V}
    {s : Set.powersetCard V 3} :
    (s : Finset V) ∈ (toUniformHypergraph K).edges ↔ K.color s = true := by simp

/-- The constant-`false` colored `3`-graph converts to the empty `3`-uniform hypergraph. -/
@[simp, grind =] lemma toUniformHypergraph_const_false :
    toUniformHypergraph (const false : Colored3Graph Bool V) = UniformHypergraph.empty 3 V := by
  ext e; simp

/-- The constant-`true` colored `3`-graph converts to the complete `3`-uniform hypergraph. -/
@[simp, grind =] lemma toUniformHypergraph_const_true :
    toUniformHypergraph (const true : Colored3Graph Bool V) = UniformHypergraph.complete 3 V := by
  ext e; simp

end ToUniformHypergraph

end Colored3Graph

namespace UniformHypergraph

section TwoColorBridge

open TauCeti.UniformHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Recovering a `3`-uniform hypergraph from its `{false, true}`-coloring `χ_H` yields `H`. -/
@[simp, grind =] theorem toUniformHypergraph_toColored3Graph (H : UniformHypergraph 3 V) :
    Colored3Graph.toUniformHypergraph (toColored3Graph H) = H := by
  ext e
  rw [Colored3Graph.mem_toUniformHypergraph_edges_iff]
  refine ⟨?_, fun he ↦ ⟨H.edge_card e he, ?_⟩⟩
  · rintro ⟨_, hc⟩
    rw [color_toColored3Graph, Set.powersetCard.val_ofCard] at hc
    exact of_decide_eq_true hc
  · rw [color_toColored3Graph, Set.powersetCard.val_ofCard]
    exact decide_eq_true he

/-- Taking the indicator coloring of `Colored3Graph.toUniformHypergraph K` recovers `K`. -/
@[simp, grind =] theorem toColored3Graph_toUniformHypergraph (K : Colored3Graph Bool V) :
    toColored3Graph (Colored3Graph.toUniformHypergraph K) = K := by ext s; simp

/-- Explicit equivalence `H ↦ χ_H` between `3`-uniform hypergraphs on `V` and
`{false, true}`-colored `3`-graphs on `V`, with inverse
`K ↦ Colored3Graph.toUniformHypergraph K`. -/
def equivColored3GraphBool : UniformHypergraph 3 V ≃ Colored3Graph Bool V where
  toFun := toColored3Graph
  invFun := Colored3Graph.toUniformHypergraph
  left_inv := toUniformHypergraph_toColored3Graph
  right_inv := toColored3Graph_toUniformHypergraph

/-- Definitional equality unfolding `equivColored3GraphBool`. -/
lemma equivColored3GraphBool_def :
    (equivColored3GraphBool (V := V)) =
      ⟨toColored3Graph, Colored3Graph.toUniformHypergraph,
       toUniformHypergraph_toColored3Graph, toColored3Graph_toUniformHypergraph⟩ := by rfl

/-- Forward application of `equivColored3GraphBool` is `toColored3Graph`. -/
@[simp, grind =] lemma equivColored3GraphBool_apply (H : UniformHypergraph 3 V) :
    equivColored3GraphBool H = toColored3Graph H := by rfl

/-- Inverse application of `equivColored3GraphBool` is `Colored3Graph.toUniformHypergraph`. -/
@[simp, grind =] lemma equivColored3GraphBool_symm_apply (K : Colored3Graph Bool V) :
    equivColored3GraphBool.symm K = Colored3Graph.toUniformHypergraph K := by rfl

end TwoColorBridge

section PatternAndCountingBridge

open TauCeti.UniformHypergraph

/-- Induced hypergraph embeddings from a finite vertex type `U` into a vertex type `V` with
decidable equality form a decidable predicate. -/
scoped instance instDecidableIsInducedEmbed {r : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] (F : UniformHypergraph r U) (H : UniformHypergraph r V) (f : U → V) :
    Decidable (F.IsInducedEmbed H f) :=
  decidable_of_iff' _ isInducedEmbed_iff

/-- The labeled `{false, true}`-colored `3`-pattern `Π(F) = (k, χ_F)` associated to a `3`-uniform
hypergraph `F` on `Fin k`. -/
@[expose] def toPattern3 {k : ℕ} (F : UniformHypergraph 3 (Fin k)) : FiniteColored3Pattern Bool :=
  ⟨k, toColored3Graph F⟩

/-- Definitional equality unfolding `toPattern3 F`. -/
lemma toPattern3_def {k : ℕ} (F : UniformHypergraph 3 (Fin k)) :
    toPattern3 F = ⟨k, toColored3Graph F⟩ := by rfl

/-- The vertex-count field of `toPattern3 F` is `k`. -/
@[simp, grind =] lemma k_toPattern3 {k : ℕ} (F : UniformHypergraph 3 (Fin k)) :
    (toPattern3 F).k = k := by rfl

/-- The underlying colored `3`-graph of `toPattern3 F` is `toColored3Graph F`. -/
@[simp, grind =] lemma graph_toPattern3 {k : ℕ} (F : UniformHypergraph 3 (Fin k)) :
    (toPattern3 F).graph = toColored3Graph F := by rfl

/-- The finite set of labeled induced embeddings `Fin k ↪ V` of `F` into `H`. -/
noncomputable def inducedEmbedCopies {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (F : UniformHypergraph 3 (Fin k)) (H : UniformHypergraph 3 V) : Finset (Fin k ↪ V) :=
  univ.filter fun f : Fin k ↪ V ↦ F.IsInducedEmbed H f

/-- Definitional equality unfolding `inducedEmbedCopies F H`. -/
lemma inducedEmbedCopies_def {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (F : UniformHypergraph 3 (Fin k)) (H : UniformHypergraph 3 V) :
    inducedEmbedCopies F H = univ.filter fun f : Fin k ↪ V ↦ F.IsInducedEmbed H f := by rfl

/-- An embedding `f : Fin k ↪ V` belongs to `inducedEmbedCopies F H` iff
`F.IsInducedEmbed H f`. -/
@[simp, grind =] lemma mem_inducedEmbedCopies_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {F : UniformHypergraph 3 (Fin k)} {H : UniformHypergraph 3 V} {f : Fin k ↪ V} :
    f ∈ inducedEmbedCopies F H ↔ F.IsInducedEmbed H f := by
  rw [inducedEmbedCopies_def, mem_filter]
  exact and_iff_right (mem_univ f)

/-- The labeled induced embedding count `ind(F, H) = #(inducedEmbedCopies F H)` of `F` in `H`. -/
noncomputable def inducedEmbedCount {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (F : UniformHypergraph 3 (Fin k)) (H : UniformHypergraph 3 V) : ℕ :=
  #(inducedEmbedCopies F H)

/-- Definitional equality unfolding `inducedEmbedCount F H`. -/
lemma inducedEmbedCount_def {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (F : UniformHypergraph 3 (Fin k)) (H : UniformHypergraph 3 V) :
    inducedEmbedCount F H = #(inducedEmbedCopies F H) := by rfl

/-- An injection `f : Fin k ↪ V` is an induced copy of `Π(F)` in `χ_H` if and only if `f` is an
induced hypergraph embedding of `F` into `H`. -/
@[simp, grind =] theorem isInducedCopy_toColored3Graph_iff {V : Type*} [DecidableEq V] {k : ℕ}
    (F : UniformHypergraph 3 (Fin k)) (H : UniformHypergraph 3 V) (f : Fin k ↪ V) :
    (toColored3Graph H).IsInducedCopy (toPattern3 F) f ↔ F.IsInducedEmbed H f := by
  rw [(toColored3Graph H).isInducedCopy_iff (toPattern3 F) f, isInducedEmbed_iff]
  change (∀ s : Set.powersetCard (Fin k) 3,
      (toColored3Graph H).color (Set.powersetCard.map 3 f s) = (toColored3Graph F).color s) ↔
    Function.Injective f ∧ ∀ ⦃e : Finset (Fin k)⦄, #e = 3 → (e ∈ F.edges ↔ e.image f ∈ H.edges)
  refine ⟨fun h ↦ ⟨f.injective, fun e he ↦ ?_⟩, fun ⟨_, h⟩ s ↦ ?_⟩
  · have hs := h (Set.powersetCard.ofCard he)
    rw [color_toColored3Graph, color_toColored3Graph, Set.powersetCard.val_map,
      Set.powersetCard.val_ofCard, map_eq_image, decide_eq_decide] at hs
    exact hs.symm
  · rw [color_toColored3Graph, color_toColored3Graph, Set.powersetCard.val_map, map_eq_image,
      decide_eq_decide]
    exact (h (Set.powersetCard.card_eq s)).symm

/-- The finset of colored induced copies of `Π(F)` in `χ_H` coincides with
`inducedEmbedCopies F H`. -/
@[simp, grind =] theorem inducedCopies_toColored3Graph {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (F : UniformHypergraph 3 (Fin k)) (H : UniformHypergraph 3 V) :
    (toColored3Graph H).inducedCopies (toPattern3 F) = inducedEmbedCopies F H := by
  ext (f : Fin k ↪ V)
  exact (Colored3Graph.mem_inducedCopies (toColored3Graph H) (toPattern3 F) f).trans
    ((isInducedCopy_toColored3Graph_iff F H f).trans mem_inducedEmbedCopies_iff.symm)

/-- The colored induced copy count of `Π(F)` in `χ_H` coincides with `inducedEmbedCount F H`. -/
@[simp, grind =] theorem inducedCopyCount_toColored3Graph {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (F : UniformHypergraph 3 (Fin k)) (H : UniformHypergraph 3 V) :
    (toColored3Graph H).inducedCopyCount (toPattern3 F) = inducedEmbedCount F H := by
  rw [Colored3Graph.inducedCopyCount_def, inducedEmbedCount_def, inducedCopies_toColored3Graph]
  rfl

private lemma ncard_color_toColored3Graph_ne_eq_editDist {V : Type*} [DecidableEq V]
    (H H' : UniformHypergraph 3 V) :
    {s : Set.powersetCard V 3 | (toColored3Graph H).color s ≠ (toColored3Graph H').color s}.ncard =
      H.editDist H' := by
  let S : Set (Set.powersetCard V 3) :=
    {s | (toColored3Graph H).color s ≠ (toColored3Graph H').color s}
  have himg : Subtype.val '' S = ((H.edges ∆ H'.edges : Finset (Finset V)) : Set (Finset V)) := by
    ext e
    simp only [S, Set.mem_image, Set.mem_ofPred_eq, color_toColored3Graph, ne_eq, decide_eq_decide,
      mem_coe, mem_symmDiff]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hiff, rfl⟩
      by_cases hsH : (s : Finset V) ∈ H.edges
      · exact Or.inl ⟨hsH, fun hsH' ↦ hiff (iff_of_true hsH hsH')⟩
      · exact Or.inr ⟨by_contra fun hsH' ↦ hiff (iff_of_false hsH hsH'), hsH⟩
    · rintro (⟨heH, heH'⟩ | ⟨heH', heH⟩)
      · exact ⟨Set.powersetCard.ofCard (H.edge_card e heH), fun hiff ↦ heH' (hiff.mp heH), rfl⟩
      · exact ⟨Set.powersetCard.ofCard (H'.edge_card e heH'), fun hiff ↦ heH (hiff.mpr heH'), rfl⟩
  rw [← Set.ncard_image_of_injective S Subtype.val_injective, himg, Set.ncard_coe_finset,
    editDist_def]

/-- The triple edit discrepancy between `χ_H` and `χ_{H'}` equals
`6 * (H.editDist H' : ℚ) / (Fintype.card V : ℚ) ^ 3`. -/
@[simp, grind =] theorem editDiscrepancy3_toColored3Graph {V : Type*} [Fintype V] [DecidableEq V]
    (H H' : UniformHypergraph 3 V) :
    (toColored3Graph H).editDiscrepancy3 (toColored3Graph H') =
      6 * (H.editDist H' : ℚ) / (Fintype.card V : ℚ) ^ 3 := by
  rw [Colored3Graph.editDiscrepancy3_def, ncard_color_toColored3Graph_ne_eq_editDist,
    Nat.card_eq_fintype_card]

/-- **Edit Lipschitz bound for labeled induced `3`-uniform embeddings**: modifying `H.editDist H'`
hyperedges between `H` and `H'` changes `inducedEmbedCount F` by at most
`6 * (k.choose 3 : ℝ) * (H.editDist H' : ℝ) * (Fintype.card V : ℝ) ^ (k - 3)`. -/
theorem abs_inducedEmbedCount_sub_le_editDist {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (F : UniformHypergraph 3 (Fin k)) (H H' : UniformHypergraph 3 V) :
    |(inducedEmbedCount F H : ℝ) - inducedEmbedCount F H'| ≤
      6 * (k.choose 3 : ℝ) * (H.editDist H' : ℝ) * (Fintype.card V : ℝ) ^ (k - 3) := by
  rw [← inducedCopyCount_toColored3Graph, ← inducedCopyCount_toColored3Graph]
  by_cases hk : k < 3
  · rw [(toColored3Graph H).inducedCopyCount_of_lt_three (toPattern3 F) hk,
      (toColored3Graph H').inducedCopyCount_of_lt_three (toPattern3 F) hk,
      Nat.choose_eq_zero_of_lt hk]
    simp
  · by_cases hn : Fintype.card V = 0
    · have hlt : Fintype.card V < (toPattern3 F).k := by rw [k_toPattern3]; omega
      rw [(toColored3Graph H).inducedCopyCount_eq_zero_of_card_lt (toPattern3 F) hlt,
        (toColored3Graph H').inducedCopyCount_eq_zero_of_card_lt (toPattern3 F) hlt]
      simp only [Nat.cast_zero, sub_zero, abs_zero]
      positivity
    · have htr :=
        (toColored3Graph H).inducedCopyCount_edit_transfer (toColored3Graph H') (toPattern3 F)
      rw [k_toPattern3, editDiscrepancy3_toColored3Graph] at htr
      refine htr.trans_eq ?_
      have hn' : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hpow : (Fintype.card V : ℝ) ^ k =
          (Fintype.card V : ℝ) ^ (k - 3) * (Fintype.card V : ℝ) ^ 3 := by
        rw [← pow_add, Nat.sub_add_cancel (not_lt.mp hk)]
      push_cast
      rw [hpow]
      field_simp

end PatternAndCountingBridge

end UniformHypergraph

/-! ### Singleton-skeleton base regularity -/

namespace Polyad3

open TauCeti.Polyad3

/-- Over the singleton vertex partition `⊥`, every polyad has support cardinality at most `1`. -/
theorem card_support_bot_le_one {κ₂ V : Type*} [Fintype V] [DecidableEq V]
    {pairColors : PairColorSystem κ₂ V}
    (P : Polyad3 (⟨⊥, pairColors⟩ : PairSkeleton3 κ₂ V)) :
    #P.support ≤ 1 := by
  obtain ⟨v₀, -, hv₀⟩ := Finpartition.mem_bot_iff.mp P.hc₀
  obtain ⟨v₁, -, hv₁⟩ := Finpartition.mem_bot_iff.mp P.hc₁
  obtain ⟨v₂, -, hv₂⟩ := Finpartition.mem_bot_iff.mp P.hc₂
  refine P.card_support_le.trans ?_
  rw [← hv₀, ← hv₁, ← hv₂, card_singleton, card_singleton, card_singleton, mul_one, mul_one]

end Polyad3

namespace Colored3Graph

open TauCeti.Colored3Graph

/-- Over the singleton vertex partition `⊥` and any pair-color system, every `κ`-colored `3`-graph
`H` is `(δ, r)`-top-regular over every polyad for every `δ > 0` and every rank `r`. -/
theorem isTopRegularOverPolyad_bot {κ κ₂ V : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    (H : Colored3Graph κ V) {pairColors : PairColorSystem κ₂ V}
    (P : Polyad3 (⟨⊥, pairColors⟩ : PairSkeleton3 κ₂ V)) {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    H.IsTopRegularOverPolyad P δ r := by
  rw [isTopRegularOverPolyad_iff]
  intro c Q hQ
  have hsub := Subpolyad3.unionSupport_subset Q
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Polyad3.card_support_bot_le_one P) with h0 | h1
  · have hP : P.support = ∅ := card_eq_zero.mp h0
    have hU : Subpolyad3.unionSupport Q = ∅ := subset_empty.mp (hP ▸ hsub)
    rw [H.relativeDensity_def, hP, hU, relDensityOn_empty, sub_self, abs_zero]
    exact hδ.le
  · rw [h1, Nat.cast_one, mul_one] at hQ
    have hUpos : 0 < #(Subpolyad3.unionSupport Q) := by exact_mod_cast hδ.trans_le hQ
    have hUeq : Subpolyad3.unionSupport Q = P.support := eq_of_subset_of_card_le hsub (by omega)
    rw [H.relativeDensity_def, hUeq, sub_self, abs_zero]
    exact hδ.le

/-- Over a singleton-partition skeleton `(⊥, pairColors)`, the exceptional polyad mass of any
coloring `H` at any `δ > 0` and rank `r` vanishes. -/
@[scoped simp] theorem exceptionalPolyadMass_bot {κ V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq κ] (H : Colored3Graph κ V) (m : ℕ) (pairColors : PairColorSystem (Fin m) V)
    (polyads : Finset (Polyad3 (⟨⊥, pairColors⟩ : PairSkeleton3 (Fin m) V)))
    {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    H.exceptionalPolyadMass ⟨m, ⟨⊥, pairColors⟩, polyads⟩ δ r = 0 :=
  exceptionalPolyadMass_eq_zero fun P _ ↦ isTopRegularOverPolyad_bot H P hδ r

/-- Over a singleton-partition skeleton `(⊥, pairColors)`, every coloring `H` is
`(δ, r)`-top-regular over most polyads for every `δ > 0`, `0 ≤ ε`, and rank `r`. -/
theorem topRegularOverMostPolyads_bot {κ V : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    (H : Colored3Graph κ V) (m : ℕ) (pairColors : PairColorSystem (Fin m) V)
    (polyads : Finset (Polyad3 (⟨⊥, pairColors⟩ : PairSkeleton3 (Fin m) V)))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (r : ℕ) :
    H.TopRegularOverMostPolyads ⟨m, ⟨⊥, pairColors⟩, polyads⟩ δ ε r :=
  topRegularOverMostPolyads_of_forall (fun P _ ↦ isTopRegularOverPolyad_bot H P hδ r) hε

end Colored3Graph

/-! ### Induced `3`-uniform hypergraph counting over a regular triadic complex -/

namespace UniformHypergraph

open TauCeti.UniformHypergraph

/-- **Induced `3`-uniform hypergraph counting over a regular triadic complex**: let `C` be a polyad
decomposition on `V`, `0 < ε`, `F` a `3`-uniform hypergraph on `Fin k`, and `H, H'` `3`-uniform
hypergraphs on `V` such that `6 * H.editDist H' ≤ inducedCountingParameter3 k ε * |V| ^ 3`, the
lower skeleton of `C` is regular for `inducedCountingSchedule3 k ε`, `χ_{H'}` is top-regular over
`C` at tolerance `inducedCountingSchedule3 k ε C.complexity`, positive rank `1 ≤ r`, and
exceptional proportion `inducedCountingParameter3 k ε`, and `C` has controlled equitable vertex
cells at floor `diagonalControl3 k ε`. Then `inducedEmbedCount F H` lies within `ε * |V| ^ k` of
`(toColored3Graph H').expectedInducedCount C (toPattern3 F)`. -/
theorem abs_inducedEmbedCount_sub_expectedInducedCount_le {V : Type*} [Fintype V] [DecidableEq V]
    {C : TriadicComplex3 V} (hC : C.IsPolyadDecomposition) {k : ℕ}
    (F : UniformHypergraph 3 (Fin k)) {H H' : UniformHypergraph 3 V} {ε : ℝ} (hε : 0 < ε)
    (hedit : 6 * (H.editDist H' : ℝ) ≤ inducedCountingParameter3 k ε * (Fintype.card V : ℝ) ^ 3)
    (hlower : C.skeleton.LowerSkeletonRegular (inducedCountingSchedule3 k ε))
    {r : ℕ} (hr : 1 ≤ r)
    (htop : (toColored3Graph H').TopRegularOverMostPolyads C
      (inducedCountingSchedule3 k ε C.complexity) (inducedCountingParameter3 k ε) r)
    (hcells : C.VertexCellsControlled (diagonalControl3 k ε)) :
    |(inducedEmbedCount F H : ℝ) - (toColored3Graph H').expectedInducedCount C (toPattern3 F)| ≤
      ε * (Fintype.card V : ℝ) ^ k := by
  have hedit' : (toColored3Graph H).Approximates3 (toColored3Graph H')
      (inducedCountingParameter3 (toPattern3 F).k ε) := by
    rw [Colored3Graph.approximates3_iff, editDiscrepancy3_toColored3Graph, k_toPattern3]
    push_cast
    by_cases hn : Fintype.card V = 0
    · rw [hn, Nat.cast_zero, zero_pow (by decide), div_zero]
      exact inducedCountingParameter3_nonneg k hε.le
    · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 3 :=
        pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) 3
      rwa [div_le_iff₀ hpos]
  simpa using Colored3Graph.abs_inducedCopyCount_sub_expectedInducedCount_le_of_topRegular
    (F := toPattern3 F) hC hε hedit' hlower hr htop hcells

end UniformHypergraph

/-! ### Global scheduled-rank Rödl–Schacht triadic regularization -/

namespace PairColorSystem

open TauCeti.PairColorSystem

/-- The monochromatic `1`-color coherent pair-color system on `V` with palette `Fin 1` and identity
reversal. -/
def monoPairColors (V : Type*) : PairColorSystem (Fin 1) V :=
  ⟨fun _ ↦ 0, id, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional equality unfolding `monoPairColors V`. -/
lemma monoPairColors_def (V : Type*) :
    monoPairColors V = ⟨fun _ ↦ 0, id, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Every ordered pair of distinct vertices has color `0` in `monoPairColors V`. -/
@[simp, grind =] lemma monoPairColors_color {V : Type*} (p : {p : V × V // p.1 ≠ p.2}) :
    (monoPairColors V).color p = 0 := by rfl

/-- Color reversal on `monoPairColors V` is the identity on `Fin 1`. -/
@[simp, grind =] lemma monoPairColors_rev {V : Type*} (c : Fin 1) :
    (monoPairColors V).rev c = c := by rfl

end PairColorSystem

namespace Polyad3

open TauCeti.Polyad3

/-- When refining only the vertex partition (`f = id`), the fiber of fine polyads over any fixed
coarse polyad `P` has cardinality at most `#S₁.vertexPart.parts ^ 3`, independently of the pair
palette cardinality. -/
theorem card_coarsen_fiber_id_le {κ₂ V : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ₂] [DecidableEq κ₂] {S₀ S₁ : PairSkeleton3 κ₂ V}
    (hV : S₁.vertexPart ≤ S₀.vertexPart) (P : Polyad3 S₀) :
    #{Q : Polyad3 S₁ | Q.coarsen hV id = P} ≤ #S₁.vertexPart.parts ^ 3 := by
  have hprod : #(S₁.vertexPart.parts ×ˢ S₁.vertexPart.parts ×ˢ S₁.vertexPart.parts) =
      #S₁.vertexPart.parts ^ 3 := by rw [card_product, card_product]; ring
  rw [← hprod]
  refine card_le_card_of_injOn (fun Q ↦ (Q.c₀, Q.c₁, Q.c₂)) (fun Q _ ↦ ?_) fun Q₁ hQ₁ Q₂ hQ₂ h ↦ ?_
  · exact mem_product.mpr ⟨Q.hc₀, mem_product.mpr ⟨Q.hc₁, Q.hc₂⟩⟩
  · have hp₁ : Q₁.coarsen hV id = P := (mem_filter.mp hQ₁).2
    have hp₂ : Q₂.coarsen hV id = P := (mem_filter.mp hQ₂).2
    simp only [Prod.mk.injEq] at h
    exact ext_data h.1 h.2.1 h.2.2 (by simpa [← hp₂] using congrArg color₀₁ hp₁)
      (by simpa [← hp₂] using congrArg color₀₂ hp₁) (by simpa [← hp₂] using congrArg color₁₂ hp₁)

end Polyad3

namespace PairColorSystem

open TauCeti.PairColorSystem

/-- Relabeling a coherent pair-color system along an equivalence `e : κ ≃ κ'` transports pair-color
densities via `e.symm`. -/
@[scoped simp] theorem pairColorDensity_relabel {κ κ' V : Type*} (S : PairColorSystem κ V)
    (e : κ ≃ κ') (c : κ') (s t : Finset V) :
    pairColorDensity (S.relabel e) c s t = pairColorDensity S (e.symm c) s t := by
  classical
  rw [pairColorDensity_def, pairColorDensity_def]
  have hfilt : ((s ×ˢ t).filter fun p ↦ (S.relabel e).colorOfPair p.1 p.2 = some c) =
      (s ×ˢ t).filter fun p ↦ S.colorOfPair p.1 p.2 = some (e.symm c) := by
    refine filter_congr fun p _ ↦ ?_
    by_cases hp : p.1 = p.2
    · simp [hp]
    · simp [hp, ← e.eq_symm_apply]
  rw [hfilt]

/-- Relabeling the pair palette along an equivalence preserves `ε`-regularity of vertex-set
pairs. -/
theorem IsRegularPair.relabel {κ κ' V : Type*} {S : PairColorSystem κ V} {ε : ℝ}
    {s t : Finset V} (h : S.IsRegularPair ε s t) (e : κ ≃ κ') :
    (S.relabel e).IsRegularPair ε s t := by
  rw [isRegularPair_iff] at h ⊢
  intro c s' hs' t' ht' hs ht
  simpa [pairColorDensity_relabel] using h (e.symm c) s' hs' t' ht' hs ht

end PairColorSystem

namespace PairSkeleton3

open TauCeti.PairSkeleton3

/-- Relabeling the pair palette of a lower skeleton along an equivalence preserves `ε`-pair-color
regularity. -/
theorem IsPairColorRegular.relabel {κ κ' V : Type*} [Fintype V] [DecidableEq V]
    {S : PairSkeleton3 κ V} {ε : ℝ} (h : S.IsPairColorRegular ε) (e : κ ≃ κ') :
    (S.relabel e).IsPairColorRegular ε := by
  rw [isPairColorRegular_iff]
  intro c A hA B hB
  rw [relabel_vertexPart] at hA hB
  rw [relabel_pairColors]
  exact PairColorSystem.isRegularPair_iff.mp
    (PairColorSystem.IsRegularPair.relabel (h.isRegularPair hA hB) e) c

end PairSkeleton3

namespace UniformHypergraph

open TauCeti.UniformHypergraph

/-- Host-independent upper bound on `C.complexity` in global scheduled-rank Rödl–Schacht triadic
regularization for top palette size `q`, top tolerance `δ`, exceptional proportion `ε`, lower
pair-color regularity tolerance `ηLow`, rank schedule `r`, and minimum vertex-cell count `t₀`. -/
noncomputable def triadicRegularityBound (q : ℕ) (δ ε ηLow : ℝ) (r : ℕ → ℕ) (t₀ : ℕ) : ℕ :=
  let δ₀ : ℝ := min δ (1 / 2); let η₁ : ℝ := δ₀ ^ 2 / 4; let δ₁ : ℝ := δ₀ / 4
  let Kdiv : ℝ := 1 + 2 / η₁; let Tinit : ℕ := max (max t₀ 4) (⌈96 * Kdiv / ε⌉₊ + 1)
  let γ : ℝ := min (ηLow / 2) (ε / (96 * Kdiv))
  let Tmax : ℕ := equitablePairColorRegularityBound γ Tinit
  let αslice : ℝ := ε / (3 * (Tmax : ℝ) ^ 3); let δ₂ : ℝ := min (δ₁ / 2) (αslice * δ₁)
  let Bcand : ℕ → ℕ := fun c ↦ Tmax + (c + 1) + Tmax ^ 3 * (c + 1) ^ 3
  let r₀ : ℕ → ℕ := fun c ↦ max 1 ((range (Bcand c + 1)).sup r)
  let M₁ : ℕ := strongTopRegularityBound Tinit ((ε / 3 * δ₂ ^ 2 / (4 * ((q : ℝ) + 1))) ^ 2)
    (fun _ ↦ δ₂ ^ 2 / 2) (fun _ ↦ ε / 3 * δ₂ ^ 2 / 4) r₀ 1
  let Nmax : ℕ := max (max 6 (2 * Tmax)) (⌈((M₁ + 2 : ℕ) * Tmax : ℝ) / γ ^ 6⌉₊ + 2 * Tmax)
  max (2 * Nmax + 1 + Nmax ^ 3) (Tmax + (M₁ + 1) + Tmax ^ 3 * (M₁ + 1) ^ 3)

/-- Definitional equality unfolding `triadicRegularityBound q δ ε ηLow r t₀`. -/
lemma triadicRegularityBound_def (q : ℕ) (δ ε ηLow : ℝ) (r : ℕ → ℕ) (t₀ : ℕ) :
    triadicRegularityBound q δ ε ηLow r t₀ =
      let δ₀ : ℝ := min δ (1 / 2); let η₁ : ℝ := δ₀ ^ 2 / 4; let δ₁ : ℝ := δ₀ / 4
      let Kdiv : ℝ := 1 + 2 / η₁; let Tinit : ℕ := max (max t₀ 4) (⌈96 * Kdiv / ε⌉₊ + 1)
      let γ : ℝ := min (ηLow / 2) (ε / (96 * Kdiv))
      let Tmax : ℕ := equitablePairColorRegularityBound γ Tinit
      let αslice : ℝ := ε / (3 * (Tmax : ℝ) ^ 3); let δ₂ : ℝ := min (δ₁ / 2) (αslice * δ₁)
      let Bcand : ℕ → ℕ := fun c ↦ Tmax + (c + 1) + Tmax ^ 3 * (c + 1) ^ 3
      let r₀ : ℕ → ℕ := fun c ↦ max 1 ((range (Bcand c + 1)).sup r)
      let M₁ : ℕ := strongTopRegularityBound Tinit ((ε / 3 * δ₂ ^ 2 / (4 * ((q : ℝ) + 1))) ^ 2)
        (fun _ ↦ δ₂ ^ 2 / 2) (fun _ ↦ ε / 3 * δ₂ ^ 2 / 4) r₀ 1
      let Nmax : ℕ := max (max 6 (2 * Tmax)) (⌈((M₁ + 2 : ℕ) * Tmax : ℝ) / γ ^ 6⌉₊ + 2 * Tmax)
      max (2 * Nmax + 1 + Nmax ^ 3) (Tmax + (M₁ + 1) + Tmax ^ 3 * (M₁ + 1) ^ 3) := by rfl

end UniformHypergraph

private lemma pow_three_le_four_mul_descFactorial_three {n : ℕ} (hn : 6 ≤ n) :
    n ^ 3 ≤ 4 * n.descFactorial 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hdesc : (k + 6).descFactorial 3 = (k + 6 - 2) * ((k + 6 - 1) * (k + 6)) := by
    simp [Nat.descFactorial_succ]
  have h1 : k + 6 - 2 = k + 4 := by omega
  have h2 : k + 6 - 1 = k + 5 := by omega
  rw [hdesc, h1, h2]
  calc (k + 6) ^ 3
      ≤ (k + 6) ^ 3 + (3 * k ^ 3 + 42 * k ^ 2 + 188 * k + 264) := Nat.le_add_right _ _
    _ = 4 * ((k + 4) * ((k + 5) * (k + 6))) := by ring

private lemma sum_card_mul_sub_one_le_div {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition) {t : ℕ} (ht : 0 < t)
    (htP : t ≤ #P.parts) :
    (∑ A ∈ P.parts, (#A * (#A - 1) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / t := by
  set n := Fintype.card V
  have hterm : ∀ A ∈ P.parts, #A * (#A - 1) ≤ #A * (n / t) := fun A hA ↦ by
    have hcard : #A ≤ n / #P.parts + 1 := by simpa [n] using hP.card_part_le_average_add_one hA
    exact Nat.mul_le_mul_left #A
      ((Nat.sub_le_iff_le_add.mpr hcard).trans (Nat.div_le_div_left htP ht))
  have hsum : (∑ A ∈ P.parts, #A * (#A - 1)) * t ≤ n ^ 2 := by
    calc (∑ A ∈ P.parts, #A * (#A - 1)) * t
        ≤ (∑ A ∈ P.parts, #A * (n / t)) * t := Nat.mul_le_mul_right t (sum_le_sum hterm)
      _ = (∑ A ∈ P.parts, #A) * ((n / t) * t) := by rw [← sum_mul, mul_assoc]
      _ ≤ n * n := by
          rw [P.sum_card_parts, card_univ]
          exact Nat.mul_le_mul_left n (Nat.div_mul_le_self n t)
      _ = n ^ 2 := (sq n).symm
  rw [le_div_iff₀ (Nat.cast_pos.mpr ht)]
  exact_mod_cast hsum

private lemma pairRecoloring_extra_le {ε Kdiv γ : ℝ} {Tinit E n : ℕ}
    (hε : 0 < ε) (hKdiv : 0 < Kdiv) (hTinit : 0 < Tinit)
    (hTinit_ge : 96 * Kdiv / ε ≤ (Tinit : ℝ)) (hγ_le : γ ≤ ε / (96 * Kdiv)) (hn : 6 ≤ n)
    (hE : (E : ℝ) ≤ γ * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 / Tinit) :
    Kdiv * (3 * E * n : ℕ) / (n.descFactorial 3 : ℝ) ≤ ε / 3 := by
  have hTinv : 1 / (Tinit : ℝ) ≤ ε / (96 * Kdiv) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hTinit) (by positivity), one_mul]
    linarith [(div_le_iff₀ hε).mp hTinit_ge]
  have hE' : (E : ℝ) ≤ (ε / (48 * Kdiv)) * (n : ℝ) ^ 2 := by
    have hdiv_eq : (n : ℝ) ^ 2 / Tinit = (1 / (Tinit : ℝ)) * (n : ℝ) ^ 2 := by ring
    have h1 := mul_le_mul_of_nonneg_right hγ_le (sq_nonneg (n : ℝ))
    have h2 := mul_le_mul_of_nonneg_right hTinv (sq_nonneg (n : ℝ))
    have hhalf : (ε / (96 * Kdiv)) * (n : ℝ) ^ 2 + (ε / (96 * Kdiv)) * (n : ℝ) ^ 2 =
        (ε / (48 * Kdiv)) * (n : ℝ) ^ 2 := by ring
    linarith
  have hnum : Kdiv * (3 * E * n : ℕ) ≤ (ε / 16) * (n : ℝ) ^ 3 := by
    push_cast
    calc Kdiv * (3 * (E : ℝ) * n)
        ≤ Kdiv * (3 * ((ε / (48 * Kdiv)) * (n : ℝ) ^ 2) * n) := by gcongr
      _ = (ε / 16) * (n : ℝ) ^ 3 := by have := hKdiv.ne'; field_simp; ring
  have hdesc_nat := pow_three_le_four_mul_descFactorial_three hn
  have hdesc_pos : (0 : ℝ) < n.descFactorial 3 := by
    have : 6 ^ 3 ≤ 4 * n.descFactorial 3 := (Nat.pow_le_pow_left hn 3).trans hdesc_nat
    exact Nat.cast_pos.mpr (by omega)
  have hdesc_real : (n : ℝ) ^ 3 ≤ 4 * (n.descFactorial 3 : ℝ) := by exact_mod_cast hdesc_nat
  rw [div_le_iff₀ hdesc_pos]
  calc Kdiv * (3 * E * n : ℕ)
      ≤ (ε / 16) * (n : ℝ) ^ 3 := hnum
    _ ≤ (ε / 16) * (4 * (n.descFactorial 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdesc_real (by positivity)
    _ ≤ (ε / 3) * (n.descFactorial 3 : ℝ) := by nlinarith

namespace Colored3Graph

open TauCeti.Colored3Graph

/-- **Global scheduled-rank Rödl–Schacht triadic regularization**: for any finite palette `κ`,
`0 < δ`, `0 < ε`, `0 < ηLow`, rank schedule `r : ℕ → ℕ`, and `t₀ ≤ Fintype.card V`, every
`H : Colored3Graph κ V` admits a complete triadic polyad decomposition `C` whose vertex cells form
an equipartition into at least `t₀` parts, whose lower skeleton is `ηLow`-pair-color regular, over
which `H` is `(δ, r C.complexity)`-top-regular off at most an `ε`-proportion of the injective
triples, and whose complexity is at most
`UniformHypergraph.triadicRegularityBound (Nat.card κ) δ ε ηLow r t₀`. -/
theorem exists_triadicRegularization {κ V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq κ] [Finite κ] (H : Colored3Graph κ V) {δ ε ηLow : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hηLow : 0 < ηLow) (r : ℕ → ℕ) {t₀ : ℕ}
    (ht₀ : t₀ ≤ Fintype.card V) :
    ∃ C : TriadicComplex3 V, C.polyads = univ ∧ C.IsPolyadDecomposition ∧
      C.VertexCellsControlled t₀ ∧ C.skeleton.IsPairColorRegular ηLow ∧
      H.TopRegularOverMostPolyads C δ ε (r C.complexity) ∧
      C.complexity ≤ UniformHypergraph.triadicRegularityBound (Nat.card κ) δ ε ηLow r t₀ := by
  set q := Nat.card κ; set δ₀ : ℝ := min δ (1 / 2)
  set η₁ : ℝ := δ₀ ^ 2 / 4; set δ₁ : ℝ := δ₀ / 4; set Kdiv : ℝ := 1 + 2 / η₁
  set Tinit : ℕ := max (max t₀ 4) (⌈96 * Kdiv / ε⌉₊ + 1)
  set γ : ℝ := min (ηLow / 2) (ε / (96 * Kdiv))
  set Tmax : ℕ := equitablePairColorRegularityBound γ Tinit
  set αslice : ℝ := ε / (3 * (Tmax : ℝ) ^ 3); set δ₂ : ℝ := min (δ₁ / 2) (αslice * δ₁)
  set Bcand : ℕ → ℕ := fun c ↦ Tmax + (c + 1) + Tmax ^ 3 * (c + 1) ^ 3
  set r₀ : ℕ → ℕ := fun c ↦ max 1 ((range (Bcand c + 1)).sup r)
  set M₁ : ℕ := strongTopRegularityBound Tinit ((ε / 3 * δ₂ ^ 2 / (4 * ((q : ℝ) + 1))) ^ 2)
    (fun _ ↦ δ₂ ^ 2 / 2) (fun _ ↦ ε / 3 * δ₂ ^ 2 / 4) r₀ 1
  set Nmax : ℕ := max (max 6 (2 * Tmax)) (⌈((M₁ + 2 : ℕ) * Tmax : ℝ) / γ ^ 6⌉₊ + 2 * Tmax)
  have hbound_eq : UniformHypergraph.triadicRegularityBound q δ ε ηLow r t₀ =
      max (2 * Nmax + 1 + Nmax ^ 3) (Tmax + (M₁ + 1) + Tmax ^ 3 * (M₁ + 1) ^ 3) := by
    rw [UniformHypergraph.triadicRegularityBound_def]
  have hδ₀ : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_right _ _
  have hη₁ : 0 < η₁ := by positivity
  have hδ₁ : 0 < δ₁ := by positivity
  have hKdiv : 0 < Kdiv := by positivity
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  have hTinit_ge4 : 4 ≤ Tinit := (le_max_right t₀ 4).trans (le_max_left _ _)
  have hTinit_le_Tmax : Tinit ≤ Tmax := (le_max_left Tinit 1).trans <| by
    simpa [Tmax, equitablePairColorRegularityBound_def] using
      Function.id_le_iterate_of_id_le (le_ceil_mul_mul_four_pow_sq hγ)
        (⌊2 / γ ^ 5⌋₊ + 1) (max Tinit 1)
  have hTmax_pos : 0 < Tmax := by omega
  have hαslice : 0 < αslice := by positivity
  have hδ₂ : 0 < δ₂ := lt_min (by positivity) (by positivity)
  set n := Fintype.card V
  by_cases hn : n ≤ Nmax
  · let C : TriadicComplex3 V := ⟨1, ⟨⊥, PairColorSystem.monoPairColors V⟩, univ⟩
    have hdec : C.IsPolyadDecomposition :=
      C.isPolyadDecomposition_iff_ofTriple_mem.mpr fun _ ↦ mem_univ _
    have hcells : C.VertexCellsControlled t₀ :=
      TriadicComplex3.vertexCellsControlled_iff.mpr
        ⟨Finpartition.bot_isEquipartition _, by simpa [C, n] using ht₀⟩
    have hcomp : C.complexity ≤ 2 * Nmax + 1 + Nmax ^ 3 := by
      have hle := C.complexity_le
      have hparts : #C.skeleton.vertexPart.parts = n :=
        (Finpartition.card_bot (univ : Finset V)).trans card_univ
      have hm : C.pairColorCount = 1 := rfl
      rw [hparts, hm] at hle
      have hn3 : n ^ 3 ≤ Nmax ^ 3 := Nat.pow_le_pow_left hn 3
      omega
    refine ⟨C, rfl, hdec, hcells,
      PairSkeleton3.isPairColorRegular_bot hηLow (PairColorSystem.monoPairColors V),
      topRegularOverMostPolyads_bot H 1 (PairColorSystem.monoPairColors V) univ hδ hε.le
        (r C.complexity), ?_⟩
    rw [hbound_eq]
    exact hcomp.trans (le_max_left _ _)
  · have hn_gt : Nmax < n := not_le.mp hn
    have hn_ge6 : 6 ≤ n := ((le_max_left 6 (2 * Tmax)).trans (le_max_left _ _)).trans hn_gt.le
    have hTinit_le_n : Tinit ≤ #(univ : Finset V) := by
      rw [card_univ]
      have : 2 * Tmax ≤ Nmax := (le_max_right 6 (2 * Tmax)).trans (le_max_left _ _)
      omega
    obtain ⟨P₀, hP₀eq, hP₀card⟩ :=
      Finpartition.exists_equipartition_card_eq (univ : Finset V) (by omega) hTinit_le_n
    let S₀ : PairSkeleton3 (Fin 1) V := ⟨P₀, PairColorSystem.monoPairColors V⟩
    obtain ⟨C₁, -, hC₁m, hC₁V, -, -, hC₁pol, hC₁top⟩ :=
      H.exists_topRegularOverMostPolyads_scheduledRank S₀ hδ₂ (by positivity : 0 < ε / 3) r₀
    have hm₁M₁ : C₁.pairColorCount ≤ M₁ := by simpa [S₀, hP₀card, M₁, q] using hC₁m
    obtain ⟨P₁, hP₁P₀, hP₁eq, hP₁max, hP₁irr⟩ :=
      C₁.skeleton.pairColors.exists_refining_equipartition_sum_irregularPairs_le P₀ hP₀eq hγ
    rw [hP₀card] at hP₁max
    have hP₁min : Tinit ≤ #P₁.parts := hP₀card ▸ Finpartition.card_mono hP₁P₀
    have hP₁pos : 0 < #P₁.parts := by omega
    let C₂ : TriadicComplex3 V := ⟨C₁.pairColorCount, ⟨P₁, C₁.skeleton.pairColors⟩, univ⟩
    have hC₁dec : C₁.IsPolyadDecomposition :=
      C₁.isPolyadDecomposition_iff_ofTriple_mem.mpr fun _ ↦ hC₁pol ▸ mem_univ _
    have hC₂dec : C₂.IsPolyadDecomposition :=
      C₂.isPolyadDecomposition_iff_ofTriple_mem.mpr fun _ ↦ mem_univ _
    have hV₂₁ : C₂.skeleton.vertexPart ≤ C₁.skeleton.vertexPart := hC₁V.symm ▸ hP₁P₀
    have hfiber : ∀ P : Polyad3 C₁.skeleton,
        #{Q : Polyad3 C₂.skeleton | Q.coarsen hV₂₁ id = P} ≤ Tmax ^ 3 := fun P ↦
      (Polyad3.card_coarsen_fiber_id_le hV₂₁ P).trans (Nat.pow_le_pow_left hP₁max 3)
    have hr₀_pos : 1 ≤ r₀ C₁.complexity := le_max_left 1 _
    have hslice := H.exceptionalPolyadMass_coarsen_le (δ := δ₂) (r := r₀ C₁.complexity)
      hC₁dec hC₂dec hV₂₁ id (fun _ ↦ rfl) hαslice hr₀_pos hfiber
    have hslice_param : max (2 * δ₂) (δ₂ / αslice) ≤ δ₁ :=
      max_le (by linarith [min_le_left (δ₁ / 2) (αslice * δ₁)])
        ((div_le_iff₀' hαslice).mpr (min_le_right _ _))
    have hC₂top : H.TopRegularOverMostPolyads C₂ δ₁ (2 * ε / 3) (r₀ C₁.complexity) := by
      rw [topRegularOverMostPolyads_iff]
      have hαM : αslice * ((Tmax ^ 3 : ℕ) : ℝ) = ε / 3 := by
        have : (Tmax : ℝ) ^ 3 ≠ 0 := by positivity
        dsimp [αslice]; push_cast; field_simp
      have h₁ := (exceptionalPolyadMass_le_exceptionalPolyadMass hslice_param le_rfl).trans hslice
      linarith [topRegularOverMostPolyads_iff.mp hC₁top]
    have hsize : ∀ A ∈ P₁.parts,
        (Fintype.card (Fin C₁.pairColorCount) : ℝ) + 1 ≤ γ ^ 6 * #A := fun A hA ↦ by
      have hdiv_le : n / Tmax ≤ #A :=
        (Nat.div_le_div_left hP₁max hP₁pos).trans (by simpa [n] using hP₁eq.average_le_card_part hA)
      set L := ⌈((M₁ + 2 : ℕ) * Tmax : ℝ) / γ ^ 6⌉₊
      have hLN : L + 2 * Tmax < n := (le_max_right _ _).trans_lt hn_gt
      have hLlt : L < Tmax * (n / Tmax) := by
        have := Nat.mod_lt n hTmax_pos; have := Nat.div_add_mod n Tmax; omega
      have hLreal : (((M₁ + 2 : ℕ) : ℝ) * Tmax) / γ ^ 6 ≤ (Tmax : ℝ) * (n / Tmax : ℕ) := by
        have h1 : (((M₁ + 2 : ℕ) : ℝ) * Tmax) / γ ^ 6 ≤ L := Nat.le_ceil _
        have h2 : (L : ℝ) ≤ (Tmax : ℝ) * (n / Tmax : ℕ) := by exact_mod_cast hLlt.le
        exact h1.trans h2
      have hmul := (div_le_iff₀ (pow_pos hγ 6)).mp hLreal
      have hcancel : ((M₁ + 2 : ℕ) : ℝ) ≤ γ ^ 6 * (n / Tmax : ℕ) :=
        le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.mpr hTmax_pos)
      have hm₁_r : (C₁.pairColorCount : ℝ) + 1 ≤ (M₁ + 2 : ℕ) := by
        exact_mod_cast Nat.add_le_add hm₁M₁ (by decide : 1 ≤ 2)
      rw [Fintype.card_fin]
      exact (hm₁_r.trans hcancel).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hdiv_le) (by positivity))
    classical
    obtain ⟨T, -, hTreg, -, hTedits⟩ :=
      C₁.skeleton.pairColors.exists_recoloring_isPairColorRegular P₁ hγ hsize
    let e : Option (Fin C₁.pairColorCount) ≃ Fin (C₁.pairColorCount + 1) :=
      (finSuccEquiv C₁.pairColorCount).symm
    let C : TriadicComplex3 V :=
      ⟨C₁.pairColorCount + 1, (⟨P₁, T⟩ : PairSkeleton3 _ V).relabel e, univ⟩
    have hCdec : C.IsPolyadDecomposition :=
      C.isPolyadDecomposition_iff_ofTriple_mem.mpr fun _ ↦ mem_univ _
    have hCV_eq : C.skeleton.vertexPart = P₁ := PairSkeleton3.relabel_vertexPart e
    have hCcells : C.VertexCellsControlled t₀ := by
      rw [TriadicComplex3.vertexCellsControlled_iff, hCV_eq]
      exact ⟨hP₁eq, ((le_max_left t₀ 4).trans (le_max_left _ _)).trans hP₁min⟩
    have hCpair : C.skeleton.IsPairColorRegular ηLow :=
      (PairSkeleton3.IsPairColorRegular.relabel hTreg e).mono
        (by linarith [min_le_left (ηLow / 2) (ε / (96 * Kdiv))])
    let g : Fin C₂.pairColorCount → Fin C.pairColorCount := fun c ↦ e (some c)
    have hg : Function.Injective g := e.injective.comp (Option.some_injective _)
    have hbudget : δ₁ + 2 * η₁ + η₁ / δ₀ ≤ δ₀ := by
      have hdiv_δ₀ : η₁ / δ₀ = δ₀ / 4 := by have := hδ₀.ne'; dsimp [η₁]; field_simp
      rw [hdiv_δ₀]; dsimp [δ₁, η₁]; nlinarith
    have hrecol := hC₂top.of_pairRecoloring hC₂dec hCdec hCV_eq.symm hg hδ₀ hη₁ hbudget
    set Esub := #{p | C.skeleton.pairColors.color p ≠ g (C₂.skeleton.pairColors.color p)}
    have hEsub_le : Esub ≤
        #{p : V × V | T.colorOfPair p.1 p.2 ≠
          (C₁.skeleton.pairColors.colorOfPair p.1 p.2).map some} := by
      refine card_le_card_of_injOn Subtype.val (fun p hp ↦ ?_) Subtype.val_injective.injOn
      have hne := (mem_filter.mp hp).2
      simp only [C, C₂, PairSkeleton3.relabel_pairColors, PairColorSystem.relabel_color, g, ne_eq,
        e.injective.eq_iff] at hne
      rw [mem_coe, mem_filter, T.colorOfPair_of_ne p.2,
        C₁.skeleton.pairColors.colorOfPair_of_ne p.2, Option.map_some]
      exact ⟨mem_univ _, (Option.some_injective _).ne hne⟩
    have hE_real : (Esub : ℝ) ≤ γ * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 / Tinit := by
      have hdec : #{p : V × V | T.colorOfPair p.1 p.2 ≠
            (C₁.skeleton.pairColors.colorOfPair p.1 p.2).map some} ≤ _ :=
        (card_le_card fun p hp ↦ by simp only [mem_filter] at hp ⊢; exact hp).trans hTedits
      have h1 : (Esub : ℝ) ≤
          ((∑ AB ∈ C₁.skeleton.pairColors.irregularPairs γ P₁, #AB.1 * #AB.2 : ℕ) : ℝ) +
            ((∑ A ∈ P₁.parts, #A * (#A - 1) : ℕ) : ℝ) := by exact_mod_cast hEsub_le.trans hdec
      have h1' : ((∑ AB ∈ C₁.skeleton.pairColors.irregularPairs γ P₁, #AB.1 * #AB.2 : ℕ) : ℝ) ≤
          γ * (n : ℝ) ^ 2 := by simpa [n] using hP₁irr
      have h2 : ((∑ A ∈ P₁.parts, #A * (#A - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / Tinit := by
        rw [Nat.cast_sum]
        simpa [n] using sum_card_mul_sub_one_le_div hP₁eq (by omega : 0 < Tinit) hP₁min
      linarith
    have hTinit_ge : 96 * Kdiv / ε ≤ (Tinit : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 1).trans (le_max_right _ _))
    have hextra : Kdiv * (3 * Esub * n : ℕ) / (n.descFactorial 3 : ℝ) ≤ ε / 3 :=
      pairRecoloring_extra_le hε hKdiv (by omega) hTinit_ge (min_le_right _ _) hn_ge6 hE_real
    have hCcomp_cand : C.complexity ≤ Bcand C₁.complexity := by
      have hle := C.complexity_le
      have hm_le : C₁.pairColorCount ≤ C₁.complexity := C₁.pairColorCount_le_complexity
      simp only [C, PairSkeleton3.relabel_vertexPart] at hle
      dsimp [Bcand]
      exact hle.trans (by gcongr)
    have hr_le : r C.complexity ≤ r₀ C₁.complexity :=
      (le_sup (f := r) (mem_range.mpr (Nat.lt_succ_of_le hCcomp_cand))).trans (le_max_right _ _)
    have hCtop : H.TopRegularOverMostPolyads C δ ε (r C.complexity) :=
      hrecol.mono (min_le_left _ _) (by dsimp only [Kdiv, n] at hextra; linarith) hr_le
    have hCcomp_M₁ : C.complexity ≤ Tmax + (M₁ + 1) + Tmax ^ 3 * (M₁ + 1) ^ 3 := by
      have hle := C.complexity_le
      simp only [C, PairSkeleton3.relabel_vertexPart] at hle
      exact hle.trans (by gcongr)
    refine ⟨C, rfl, hCdec, hCcells, hCpair, hCtop, ?_⟩
    rw [hbound_eq]
    exact hCcomp_M₁.trans (le_max_right _ _)

end Colored3Graph

namespace UniformHypergraph

open TauCeti.UniformHypergraph

/-- **Global scheduled-rank Rödl–Schacht triadic regularization for `3`-uniform hypergraphs**: for
`0 < δ`, `0 < ε`, `0 < ηLow`, rank schedule `r : ℕ → ℕ`, and `t₀ ≤ Fintype.card V`, every
`H : UniformHypergraph 3 V` admits a complete triadic polyad decomposition `C` whose vertex cells
form an equipartition into at least `t₀` parts, whose lower skeleton is `ηLow`-pair-color regular,
over which `toColored3Graph H` is `(δ, r C.complexity)`-top-regular off at most an `ε`-proportion
of the injective triples, and whose complexity is at most
`triadicRegularityBound 2 δ ε ηLow r t₀`. -/
theorem exists_triadicRegularization {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {δ ε ηLow : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hηLow : 0 < ηLow)
    (r : ℕ → ℕ) {t₀ : ℕ} (ht₀ : t₀ ≤ Fintype.card V) :
    ∃ C : TriadicComplex3 V, C.polyads = univ ∧ C.IsPolyadDecomposition ∧
      C.VertexCellsControlled t₀ ∧ C.skeleton.IsPairColorRegular ηLow ∧
      (toColored3Graph H).TopRegularOverMostPolyads C δ ε (r C.complexity) ∧
      C.complexity ≤ triadicRegularityBound 2 δ ε ηLow r t₀ := by
  simpa using Colored3Graph.exists_triadicRegularization (toColored3Graph H) hδ hε hηLow r ht₀

/-! ### Non-vacuity and separation witnesses on `Fin 4` -/

section Witnesses

/-- The single-hyperedge `3`-uniform hypergraph `{{0, 1, 2}}` on `Fin 4`. -/
def singleTripleFin4 : UniformHypergraph 3 (Fin 4) :=
  ⟨{{0, 1, 2}}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩

/-- The edge set of `singleTripleFin4` is `{{0, 1, 2}}`. -/
@[simp] lemma edges_singleTripleFin4 : singleTripleFin4.edges = {{0, 1, 2}} := by rfl

/-- Nontrivial separation witnesses on `Fin 3` and `Fin 4` for `toColored3Graph`,
`inducedEmbedCopies`, and `inducedEmbedCount`. -/
theorem exists_nontrivial_twoColorBridge_witnesses :
    toColored3Graph singleTripleFin4 ≠ Colored3Graph.const false ∧
      toColored3Graph singleTripleFin4 ≠ Colored3Graph.const true ∧
      Fin.castSuccEmb ∈ inducedEmbedCopies (complete 3 (Fin 3)) singleTripleFin4 ∧
      Fin.succEmb 3 ∉ inducedEmbedCopies (complete 3 (Fin 3)) singleTripleFin4 ∧
      0 < inducedEmbedCount (complete 3 (Fin 3)) singleTripleFin4 ∧
      inducedEmbedCount (complete 3 (Fin 3)) singleTripleFin4 < 24 := by
  have hcast_mem :
      Fin.castSuccEmb ∈ inducedEmbedCopies (complete 3 (Fin 3)) singleTripleFin4 := by
    rw [mem_inducedEmbedCopies_iff, isInducedEmbed_iff]
    refine ⟨Fin.castSuccEmb.injective, fun e he ↦ ?_⟩
    have he_univ : e = univ := eq_univ_of_card e (by simpa using he)
    rw [he_univ, mem_edges_complete, edges_singleTripleFin4]
    decide
  have hsucc_notMem :
      Fin.succEmb 3 ∉ inducedEmbedCopies (complete 3 (Fin 3)) singleTripleFin4 := by
    rw [mem_inducedEmbedCopies_iff, isInducedEmbed_iff]
    rintro ⟨_, hiff⟩
    have hcard : #(univ : Finset (Fin 3)) = 3 := by decide
    have hmem := (hiff hcard).mp (by simp [hcard])
    rw [edges_singleTripleFin4] at hmem
    revert hmem
    decide
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, hcast_mem, hsucc_notMem, ?_, ?_⟩
  · have h012 := congrArg (fun K ↦ K.color
      (Set.powersetCard.ofCard (s := ({0, 1, 2} : Finset (Fin 4))) (by decide))) h
    simp at h012
  · have h123 := congrArg (fun K ↦ K.color
      (Set.powersetCard.ofCard (s := ({1, 2, 3} : Finset (Fin 4))) (by decide))) h
    simp only [color_toColored3Graph, Set.powersetCard.val_ofCard, edges_singleTripleFin4,
      mem_singleton, Colored3Graph.color_const] at h123
    revert h123
    decide
  · rw [inducedEmbedCount_def, card_pos]
    exact ⟨Fin.castSuccEmb, hcast_mem⟩
  · rw [inducedEmbedCount_def]
    have hlt : #(inducedEmbedCopies (complete 3 (Fin 3)) singleTripleFin4) <
        #(univ : Finset (Fin 3 ↪ Fin 4)) :=
      card_lt_card ⟨subset_univ _, fun hsub ↦ hsucc_notMem (hsub (mem_univ _))⟩
    refine hlt.trans_eq ?_
    rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    decide

/-- Active witness on `Fin 4` for `UniformHypergraph.exists_triadicRegularization`, together with
positive and negative witnesses separating `Colored3Graph.IsTopRegularOverPolyad`. -/
theorem exists_nontrivial_triadicRegularization_witnesses :
    (∃ C : TriadicComplex3 (Fin 4), C.polyads = univ ∧ C.IsPolyadDecomposition ∧
      C.VertexCellsControlled 2 ∧ C.skeleton.IsPairColorRegular (1 / 4) ∧
      (toColored3Graph singleTripleFin4).TopRegularOverMostPolyads C (1 / 4) (1 / 4) C.complexity ∧
      C.complexity ≤ triadicRegularityBound 2 (1 / 4) (1 / 4) (1 / 4) id 2) ∧
    (∀ P : Polyad3 (⟨⊥, PairColorSystem.monoPairColors (Fin 4)⟩ : PairSkeleton3 (Fin 1) (Fin 4)),
      (toColored3Graph singleTripleFin4).IsTopRegularOverPolyad P (1 / 4) 1) ∧
    (∃ P : Polyad3 (⟨⊤, PairColorSystem.monoPairColors (Fin 4)⟩ : PairSkeleton3 (Fin 1) (Fin 4)),
      ¬ (toColored3Graph singleTripleFin4).IsTopRegularOverPolyad P (1 / 4) 1) := by
  refine ⟨exists_triadicRegularization singleTripleFin4
    (by norm_num) (by norm_num) (by norm_num) id (by decide),
    fun P ↦ Colored3Graph.isTopRegularOverPolyad_bot (toColored3Graph singleTripleFin4) P
      (by norm_num) 1, ?_⟩
  let S : PairSkeleton3 (Fin 1) (Fin 4) := ⟨⊤, PairColorSystem.monoPairColors (Fin 4)⟩
  have huniv_mem : (univ : Finset (Fin 4)) ∈ S.vertexPart.parts := by
    have htop := Finpartition.parts_top (a := (univ : Finset (Fin 4)))
      (univ_nonempty (α := Fin 4)).ne_empty
    simp [S, htop]
  let P : Polyad3 S := Polyad3.ofData univ univ univ huniv_mem huniv_mem huniv_mem 0 0 0
  let Q : Subpolyad3 P := Subpolyad3.ofSubcells P {0, 1, 2} {0, 1, 2} {0, 1, 2}
  refine ⟨P, fun hreg ↦ ?_⟩
  have hPsupp : P.support = univ := by
    ext x
    rw [P.mem_support]
    simp [P, S, x.2.ne (by decide : (0 : Fin 3) ≠ 1), x.2.ne (by decide : (0 : Fin 3) ≠ 2),
      x.2.ne (by decide : (1 : Fin 3) ≠ 2)]
  have hPcard : #P.support = 24 := by
    rw [hPsupp, card_univ, Fintype.card_subtype_injective, Fintype.card_fin, Fintype.card_fin]
    decide
  have hQmem : ∀ x : {x : Fin 3 → Fin 4 // Function.Injective x},
      x ∈ Q.support ↔
        x.1 0 ∈ ({0, 1, 2} : Finset (Fin 4)) ∧
        x.1 1 ∈ ({0, 1, 2} : Finset (Fin 4)) ∧
        x.1 2 ∈ ({0, 1, 2} : Finset (Fin 4)) := fun x ↦ by
    dsimp only [Q]
    rw [Subpolyad3.mem_ofSubcells_support, hPsupp]
    exact and_iff_right (mem_univ x)
  have hQiff : ∀ x : {x : Fin 3 → Fin 4 // Function.Injective x},
      (toColored3Graph singleTripleFin4).color
        (Set.powersetCard.ofFinEmb 3 (Fin 4) ⟨x.1, x.2⟩) = true ↔ x ∈ Q.support := fun x ↦ by
    rw [hQmem]
    simp only [color_toColored3Graph, Set.powersetCard.val_ofFinEmb, edges_singleTripleFin4,
      mem_singleton, decide_eq_true_eq]
    refine ⟨fun hEq ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
    · have hmem (i : Fin 3) : x.1 i ∈ ({0, 1, 2} : Finset (Fin 4)) := by
        rw [← hEq]; exact mem_map.mpr ⟨i, mem_univ i, rfl⟩
      exact ⟨hmem 0, hmem 1, hmem 2⟩
    · refine eq_of_subset_of_card_le (fun v hv ↦ ?_) (by simp)
      rcases mem_map.mp hv with ⟨i, _, rfl⟩
      fin_cases i <;> first | exact h0 | exact h1 | exact h2
  let emb : (Fin 3 ↪ Fin 3) ↪ {x : Fin 3 → Fin 4 // Function.Injective x} :=
    ⟨fun f ↦ ⟨Fin.castSucc ∘ f, (Fin.castSucc_injective 3).comp f.injective⟩,
     fun f₁ f₂ h ↦ Function.Embedding.ext fun i ↦
       Fin.castSucc_injective 3 (congrFun (congrArg Subtype.val h) i)⟩
  have hlt_of_mem : ∀ v : Fin 4, v ∈ ({0, 1, 2} : Finset (Fin 4)) → v.val < 3 := by decide
  have hQeq_map : Q.support = (univ : Finset (Fin 3 ↪ Fin 3)).map emb := by
    ext x
    rw [hQmem, mem_map]
    refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, ?_⟩
    · have hlt (i : Fin 3) : (x.1 i).val < 3 := by
        fin_cases i <;> exact hlt_of_mem _ (by assumption)
      let f : Fin 3 ↪ Fin 3 :=
        ⟨fun i ↦ ⟨(x.1 i).val, hlt i⟩, fun i j hij ↦ by
          have hv : (x.1 i).val = (x.1 j).val := congrArg (Fin.val : Fin 3 → ℕ) hij
          exact x.2 (Fin.ext hv)⟩
      exact ⟨f, mem_univ f, Subtype.ext (funext fun i ↦ Fin.ext rfl)⟩
    · rintro ⟨f, _, rfl⟩
      have hmem : ∀ j : Fin 3, Fin.castSucc j ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
      exact ⟨hmem (f 0), hmem (f 1), hmem (f 2)⟩
  have hQcard : #Q.support = 6 := by
    rw [hQeq_map, card_map, card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
    decide
  have hrelQ : (toColored3Graph singleTripleFin4).relDensityOn true Q.support = 1 := by
    rw [Colored3Graph.relDensityOn_def, filter_true_of_mem fun x hx ↦ (hQiff x).mpr hx, hQcard]
    norm_num
  have hrelP : (toColored3Graph singleTripleFin4).relativeDensity true P = 1 / 4 := by
    rw [Colored3Graph.relativeDensity_def, Colored3Graph.relDensityOn_def]
    have hfilt : {x ∈ P.support | (toColored3Graph singleTripleFin4).color
        (Set.powersetCard.ofFinEmb 3 (Fin 4) ⟨x.1, x.2⟩) = true} = Q.support := by
      ext x; rw [mem_filter, hPsupp, and_iff_right (mem_univ x), hQiff]
    rw [hfilt, hQcard, hPcard]
    norm_num
  have htest := (Colored3Graph.isTopRegularOverPolyad_one_iff.mp hreg) true Q
    (by rw [hPcard, hQcard]; norm_num)
  rw [hrelQ, hrelP] at htest
  norm_num at htest

end Witnesses

end UniformHypergraph
