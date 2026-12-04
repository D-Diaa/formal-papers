module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import TauCeti.Combinatorics.Hypergraph.PairColor.SeededRegularization

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Bipartite Degree-Form Two-Color Regularity Lemma and Reduced Graph

This module establishes the neighborhood degree bound in uniform pairs, the two-colored bipartite
degree-form regularity lemma via `TauCeti.PairColorSystem`, and the two-colored `(ε, d)`-reduced
bipartite graph API with minimum-degree transfer, base cases, and sharpness witnesses.

## Main declarations

* `SimpleGraph.IsUniform.card_bad_neighbors_lt`,
  `SimpleGraph.IsUniform.card_bad_neighbors_lt_of_lt`,
  `SimpleGraph.IsUniform.card_bad_neighbors_le`,
  `SimpleGraph.IsUniform.card_bad_neighbors_le_of_nonempty`: neighborhood degree lower-bound
  exception counts in `ε`-uniform pairs.
* `SimpleGraph.bipartiteTwoColorPairColors`,
  `SimpleGraph.bipartiteTwoColorPairColors_def`,
  `SimpleGraph.isUniform_labelGraph_of_isRegularPair`: `PairColorSystem (Fin 3) α` encoding of a
  `2`-edge-colored graph and regularity-to-uniformity transfer.
* `SimpleGraph.bipartiteDegreeRegularityBound`,
  `SimpleGraph.bipartiteDegreeRegularityBound_def`,
  `SimpleGraph.exists_bipartite_twoColor_degree_regularity`: two-colored bipartite degree-form
  regularity lemma.
* `SimpleGraph.bipartiteReducedGraph`, `SimpleGraph.bipartiteReducedGraph_def`,
  `SimpleGraph.bipartiteReducedColoring`, `SimpleGraph.bipartiteReducedColoring_def`,
  `SimpleGraph.bipartiteReducedGraph_isBipartiteWith`,
  `SimpleGraph.bipartiteReducedGraph_adj_iff_interedges_nonempty`,
  `SimpleGraph.minDegree_bipartiteReducedGraph_ge`,
  `SimpleGraph.minDegree_bipartiteReducedGraph_gt_of_degree_sub_lt`: two-colored `(ε, d)`-reduced
  bipartite graph and minimum-degree transfer.
-/

@[expose] public section

open Finset TauCeti

namespace SimpleGraph

/-! ### Section 1: Neighborhood Degree Bound in Uniform Pairs -/

section BadNeighbors

private lemma card_interedges_eq_sum_card_neighborFinset_inter {α : Type*} [DecidableEq α]
    [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] (B V' : Finset α) :
    #(G.interedges B V') = ∑ u ∈ B, #(G.neighborFinset u ∩ V') := by
  have heq : G.interedges B V' =
      B.biUnion fun u ↦ (G.neighborFinset u ∩ V').map ⟨(u, ·), Prod.mk_right_injective u⟩ := by
    ext ⟨u, v⟩; simp [mem_interedges_iff, mem_neighborFinset, and_assoc, and_left_comm, and_comm]
  rw [heq, card_biUnion]
  · simp
  · intro u _ v _ huv; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hx hy; simp only [mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq] at hx hy
    obtain ⟨_, _, rfl, rfl⟩ := hx; obtain ⟨_, _, hxv, _⟩ := hy; exact huv hxv.symm

variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {ε : ℝ} {U V V' : Finset α}

/-- **Neighborhood degree bound in uniform pairs (`≤` threshold, strict count).** -/
theorem IsUniform.card_bad_neighbors_lt (h : G.IsUniform ε U V) (hU : U.Nonempty)
    (hV : V.Nonempty) (hV' : V' ⊆ V) (hcard : ε * (#V : ℝ) ≤ (#V' : ℝ)) :
    (#(U.filter fun u ↦ (#(G.neighborFinset u ∩ V') : ℝ) ≤
      ((G.edgeDensity U V : ℝ) - ε) * (#V' : ℝ)) : ℝ) < ε * (#U : ℝ) := by
  by_contra! hle
  set B := U.filter fun u ↦
    (#(G.neighborFinset u ∩ V') : ℝ) ≤ ((G.edgeDensity U V : ℝ) - ε) * (#V' : ℝ)
  have hBpos : 0 < (#B : ℝ) := lt_of_lt_of_le (mul_pos h.pos (Nat.cast_pos.2 hU.card_pos)) hle
  have hV'pos : 0 < (#V' : ℝ) := lt_of_lt_of_le (mul_pos h.pos (Nat.cast_pos.2 hV.card_pos)) hcard
  have hdens : (G.edgeDensity U V : ℝ) - ε < (G.edgeDensity B V' : ℝ) := by
    have := (abs_sub_lt_iff.1 (h (filter_subset _ U) hV' (by rwa [mul_comm])
      (by rwa [mul_comm]))).2; linarith
  have hmul : ((G.edgeDensity U V : ℝ) - ε) * ((#B : ℝ) * (#V' : ℝ)) <
      (#(G.interedges B V') : ℝ) := by
    rw [← G.card_mul_card_mul_edgeDensity_real B V', mul_comm ((#B : ℝ) * (#V' : ℝ))]
    exact mul_lt_mul_of_pos_right hdens (mul_pos hBpos hV'pos)
  have hsum : (#(G.interedges B V') : ℝ) ≤
      ((G.edgeDensity U V : ℝ) - ε) * ((#B : ℝ) * (#V' : ℝ)) := by
    rw [card_interedges_eq_sum_card_neighborFinset_inter G B V', Nat.cast_sum]
    exact (sum_le_sum fun u hu ↦ (mem_filter.1 hu).2).trans_eq
      (by rw [sum_const, nsmul_eq_mul]; ring)
  linarith

/-- **Neighborhood degree bound in uniform pairs (`|V'| > ε |V|` form).** -/
theorem IsUniform.card_bad_neighbors_lt_of_lt (h : G.IsUniform ε U V) (hU : U.Nonempty)
    (hV' : V' ⊆ V) (hcard : ε * (#V : ℝ) < (#V' : ℝ)) :
    (#(U.filter fun u ↦ (#(G.neighborFinset u ∩ V') : ℝ) ≤
      ((G.edgeDensity U V : ℝ) - ε) * (#V' : ℝ)) : ℝ) < ε * (#U : ℝ) :=
  h.card_bad_neighbors_lt hU ((card_pos.1 <| Nat.cast_pos.1 <|
    (mul_nonneg h.pos.le (Nat.cast_nonneg _)).trans_lt hcard).mono hV') hV' hcard.le

/-- **Neighborhood degree bound in uniform pairs (`≤` threshold, non-strict count).** -/
theorem IsUniform.card_bad_neighbors_le_of_nonempty (h : G.IsUniform ε U V) (hV : V.Nonempty)
    (hV' : V' ⊆ V) (hcard : ε * (#V : ℝ) ≤ (#V' : ℝ)) :
    (#(U.filter fun u ↦ (#(G.neighborFinset u ∩ V') : ℝ) ≤
      ((G.edgeDensity U V : ℝ) - ε) * (#V' : ℝ)) : ℝ) ≤ ε * (#U : ℝ) :=
  U.eq_empty_or_nonempty.elim (fun hU ↦ by simp [hU]) fun hU ↦
    (h.card_bad_neighbors_lt hU hV hV' hcard).le

/-- **Neighborhood degree bound in uniform pairs (`<` threshold, non-strict count).** -/
theorem IsUniform.card_bad_neighbors_le (h : G.IsUniform ε U V) (hV' : V' ⊆ V)
    (hcard : ε * (#V : ℝ) ≤ (#V' : ℝ)) :
    (#(U.filter fun u ↦ (#(G.neighborFinset u ∩ V') : ℝ) <
      ((G.edgeDensity U V : ℝ) - ε) * (#V' : ℝ)) : ℝ) ≤ ε * (#U : ℝ) := by
  set B := U.filter fun u ↦
    (#(G.neighborFinset u ∩ V') : ℝ) < ((G.edgeDensity U V : ℝ) - ε) * (#V' : ℝ)
  rcases B.eq_empty_or_nonempty with hB | ⟨u, hu⟩
  · rw [hB, card_empty, Nat.cast_zero]; exact mul_nonneg h.pos.le (Nat.cast_nonneg _)
  · obtain ⟨huU, huDeg⟩ := mem_filter.1 hu
    have hV'pos : 0 < (#V' : ℝ) := by
      by_contra! h0; rw [le_antisymm h0 (Nat.cast_nonneg _), mul_zero] at huDeg
      exact (Nat.cast_nonneg _).not_gt huDeg
    exact (Nat.cast_le.2 (card_le_card fun v hv ↦
        mem_filter.2 ⟨(mem_filter.1 hv).1, (mem_filter.1 hv).2.le⟩)).trans
      (h.card_bad_neighbors_lt ⟨u, huU⟩ ((card_pos.1 (Nat.cast_pos.1 hV'pos)).mono hV')
        hV' hcard).le

end BadNeighbors

/-! ### Section 2: Pair-Color Encoding of Two-Edge-Colored Graphs -/

section PairColorEncoding

variable {α : Type*}

/-- Encode `C : G.EdgeLabeling (Fin 2)` as a three-color pair system on `α`. -/
def bipartiteTwoColorPairColors (G : SimpleGraph α) [DecidableRel G.Adj]
    (C : G.EdgeLabeling (Fin 2)) : PairColorSystem (Fin 3) α where
  color p := if h : G.Adj p.1.1 p.1.2 then (C.get p.1.1 p.1.2 h).castSucc else 2
  rev := id
  rev_involutive _ := rfl
  color_rev p := by
    by_cases h : G.Adj p.1.1 p.1.2 <;> simp only [Prod.fst_swap, Prod.snd_swap, id_eq]
    · simp only [h, h.symm, dite_true]; exact congrArg Fin.castSucc (EdgeLabeling.get_comm _ _ _)
    · simp only [h, mt (fun (hs : G.Adj p.1.2 p.1.1) ↦ hs.symm) h, dite_false]

/-- Definitional expansion of `SimpleGraph.bipartiteTwoColorPairColors`. -/
lemma bipartiteTwoColorPairColors_def (G : SimpleGraph α) [DecidableRel G.Adj]
    (C : G.EdgeLabeling (Fin 2)) : (G.bipartiteTwoColorPairColors C).color = fun p ↦
      if h : G.Adj p.1.1 p.1.2 then (C.get p.1.1 p.1.2 h).castSucc else 2 := rfl

@[simp] theorem bipartiteTwoColorPairColors_rev (G : SimpleGraph α) [DecidableRel G.Adj]
    (C : G.EdgeLabeling (Fin 2)) (c : Fin 3) : (G.bipartiteTwoColorPairColors C).rev c = c := rfl

@[simp] theorem colorOfPair_bipartiteTwoColorPairColors_castSucc (G : SimpleGraph α)
    [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2)) (i : Fin 2) (u v : α) :
    (G.bipartiteTwoColorPairColors C).colorOfPair u v = some i.castSucc ↔
      (C.labelGraph i).Adj u v := by
  rw [PairColorSystem.colorOfPair_eq_some_iff, EdgeLabeling.labelGraph_adj]
  refine ⟨fun ⟨_, hcol⟩ ↦ ?_, fun ⟨hadj, hc⟩ ↦ ⟨hadj.ne, ?_⟩⟩
  · dsimp [bipartiteTwoColorPairColors] at hcol; split_ifs at hcol with hadj
    · exact ⟨hadj, Fin.castSucc_injective 2 hcol⟩
    · exact absurd hcol (Fin.castSucc_ne_last i).symm
  · dsimp [bipartiteTwoColorPairColors]; rw [dite_eq_left hadj]; exact congrArg Fin.castSucc hc

@[simp] theorem colorOfPair_bipartiteTwoColorPairColors_two (G : SimpleGraph α)
    [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2)) (u v : α) :
    (G.bipartiteTwoColorPairColors C).colorOfPair u v = some (2 : Fin 3) ↔ Gᶜ.Adj u v := by
  rw [PairColorSystem.colorOfPair_eq_some_iff, compl_adj]
  refine ⟨fun ⟨hne, hcol⟩ ↦ ?_, fun ⟨hne, hnot⟩ ↦ ⟨hne, ?_⟩⟩
  · dsimp [bipartiteTwoColorPairColors] at hcol; split_ifs at hcol with hadj
    · exact absurd hcol (Fin.castSucc_ne_last _)
    · exact ⟨hne, hadj⟩
  · dsimp [bipartiteTwoColorPairColors]; rw [dite_eq_right hnot]

/-- Identify the pair-color density of `i.castSucc` on disjoint vertex sets `s, t` with the edge
density of `C.labelGraph i`. -/
theorem pairColorDensity_bipartiteTwoColorPairColors_castSucc (G : SimpleGraph α)
    [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2)) (i : Fin 2) {s t : Finset α}
    (hst : Disjoint s t) : pairColorDensity (G.bipartiteTwoColorPairColors C) i.castSucc s t =
      (C.labelGraph i).edgeDensity s t := by
  classical
  rw [pairColorDensity_eq_edgeDensity_of_disjoint _ _ hst, Rel.edgeDensity, Rel.interedges,
    edgeDensity_def, interedges_def]; congr 3; ext p
  simp [colorOfPair_bipartiteTwoColorPairColors_castSucc]

/-- Transfer `PairColorSystem.IsRegularPair` at `ε'` to `SimpleGraph.IsUniform` at `ε > ε'`. -/
theorem isUniform_labelGraph_of_isRegularPair {G : SimpleGraph α} [DecidableRel G.Adj]
    {C : G.EdgeLabeling (Fin 2)} {ε' ε : ℝ} {s t : Finset α}
    (h : (G.bipartiteTwoColorPairColors C).IsRegularPair ε' s t) (hst : Disjoint s t)
    (hε : ε' < ε) (i : Fin 2) : (C.labelGraph i).IsUniform ε s t := fun s' hs' t' ht' hs ht ↦ by
  have hd := PairColorSystem.isRegularPair_iff.1 h i.castSucc s' hs' t' ht'
    ((mul_le_mul_of_nonneg_right hε.le (Nat.cast_nonneg _)).trans (by rwa [mul_comm]))
    ((mul_le_mul_of_nonneg_right hε.le (Nat.cast_nonneg _)).trans (by rwa [mul_comm]))
  rw [pairColorDensity_bipartiteTwoColorPairColors_castSucc G C i (hst.mono hs' ht'),
    pairColorDensity_bipartiteTwoColorPairColors_castSucc G C i hst] at hd; exact hd.trans_lt hε
end PairColorEncoding

/-! ### Section 3: Two-Colored Bipartite Degree-Form Regularity Lemma -/
section BipartiteDegreeRegularity

/-- Explicit upper bound on the number of parts per side in the two-colored bipartite degree-form
regularity lemma, depending only on `ε` and `k₀`. -/
noncomputable def bipartiteDegreeRegularityBound (ε : ℝ) (k₀ : ℕ) : ℕ :=
  let ε₀ : ℝ := min ε 1; let B : ℕ := equitablePairColorRegularityBound ((ε₀ / 4) ^ 2 / 8) (4 * k₀)
  max (4 * k₀) (max (B ^ 2 + 1) (B * max 4 ⌈4 / ε₀⌉₊))

/-- Definitional expansion of `SimpleGraph.bipartiteDegreeRegularityBound`. -/
lemma bipartiteDegreeRegularityBound_def (ε : ℝ) (k₀ : ℕ) : bipartiteDegreeRegularityBound ε k₀ =
    let ε₀ : ℝ := min ε 1; let B := equitablePairColorRegularityBound ((ε₀ / 4) ^ 2 / 8) (4 * k₀)
    max (4 * k₀) (max (B ^ 2 + 1) (B * max 4 ⌈4 / ε₀⌉₊)) := rfl

/-- `bipartiteDegreeRegularityBound ε k₀` is at least `k₀`. -/
theorem le_bipartiteDegreeRegularityBound (ε : ℝ) (k₀ : ℕ) :
    k₀ ≤ bipartiteDegreeRegularityBound ε k₀ :=
  (Nat.le_mul_of_pos_left k₀ (by norm_num)).trans (le_max_left _ _)

/-- Positivity of `bipartiteDegreeRegularityBound ε k₀` for `0 < k₀`. -/
theorem bipartiteDegreeRegularityBound_pos (ε : ℝ) {k₀ : ℕ} (hk₀ : 0 < k₀) :
    0 < bipartiteDegreeRegularityBound ε k₀ :=
  hk₀.trans_le (le_bipartiteDegreeRegularityBound ε k₀)

private lemma exists_bipartite_seed_equipartition {α : Type*} [Fintype α] [DecidableEq α]
    {X Y : Finset α} (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) (hXY : #X = #Y)
    {L : ℕ} (hL : 0 < L) (hLX : L ≤ #X) : ∃ P₀ : Finpartition (univ : Finset α),
      P₀.IsEquipartition ∧ #P₀.parts = 2 * L ∧ ∀ C ∈ P₀.parts, C ⊆ X ∨ C ⊆ Y := by
  obtain ⟨PX, hPX, hPXc⟩ := Finpartition.exists_equipartition_card_eq X hL.ne' hLX
  obtain ⟨PY, hPY, hPYc⟩ := Finpartition.exists_equipartition_card_eq Y hL.ne' (hXY ▸ hLX)
  have hdisjP : Disjoint PX.parts PY.parts := Finset.disjoint_left.2 fun A hAX hAY ↦ by
    obtain ⟨a, ha⟩ := PX.nonempty_of_mem_parts hAX
    exact Finset.disjoint_left.1 hdisj (PX.le hAX ha) (PY.le hAY ha)
  have hcu : #(univ : Finset α) = 2 * #X := by
    rw [← huniv, card_union_of_disjoint hdisj, hXY, two_mul]
  have hcp : #(PX.parts ∪ PY.parts) = 2 * L := by
    rw [card_union_of_disjoint hdisjP, hPXc, hPYc, two_mul]
  refine ⟨⟨PX.parts ∪ PY.parts, ?_, by rw [Finset.sup_union, PX.sup_parts, PY.sup_parts, huniv],
    fun h ↦ (mem_union.1 h).elim PX.bot_notMem PY.bot_notMem⟩, ?_, hcp,
    fun C hC ↦ (mem_union.1 hC).imp (fun h ↦ PX.le h) (fun h ↦ PY.le h)⟩
  · rw [Finset.supIndep_iff_pairwiseDisjoint]; rintro A hA B hB hAB
    rcases mem_union.1 (mem_coe.1 hA) with hA | hA <;>
      rcases mem_union.1 (mem_coe.1 hB) with hB | hB
    exacts [PX.disjoint hA hB hAB, hdisj.mono (PX.le hA) (PY.le hB),
      hdisj.symm.mono (PY.le hA) (PX.le hB), PY.disjoint hA hB hAB]
  · rw [Finpartition.isEquipartition_iff_card_parts_eq_average, hcu, hcp,
      Nat.mul_div_mul_left _ _ two_pos]
    rintro A hA; rcases mem_union.1 hA with h | h
    · simpa [hPXc] using hPX.card_parts_eq_average h
    · simpa [hPYc, hXY] using hPY.card_parts_eq_average h

private lemma split_bipartite_finpartition {α : Type*} [Fintype α] [DecidableEq α]
    {X Y : Finset α} (hdisj : Disjoint X Y) {P P₀ : Finpartition (univ : Finset α)}
    (hPP₀ : P ≤ P₀) (hP₀ : ∀ C ∈ P₀.parts, C ⊆ X ∨ C ⊆ Y) :
    let PX' := P.parts.filter (· ⊆ X); let PY' := P.parts.filter (· ⊆ Y)
    Disjoint PX' PY' ∧ P.parts = PX' ∪ PY' ∧ ∑ A ∈ PX', #A = #X ∧ ∑ B ∈ PY', #B = #Y := by
  intro PX' PY'
  have hdisj' : Disjoint PX' PY' := Finset.disjoint_left.2 fun A hAX hAY ↦ by
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts (mem_filter.1 hAX).1
    exact Finset.disjoint_left.1 hdisj ((mem_filter.1 hAX).2 ha) ((mem_filter.1 hAY).2 ha)
  have hun : P.parts = PX' ∪ PY' := by
    ext A; simp only [PX', PY', mem_union, mem_filter]
    refine ⟨fun hA ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    obtain ⟨C, hC, hAC⟩ := hPP₀ hA
    exact (hP₀ C hC).imp (fun hCX ↦ ⟨hA, hAC.trans hCX⟩) (fun hCY ↦ ⟨hA, hAC.trans hCY⟩)
  have hZ : ∀ A ∈ P.parts, A ⊆ X ∨ A ⊆ Y := fun A hA ↦ by
    rcases mem_union.1 (hun ▸ hA) with h | h
    exacts [Or.inl (mem_filter.1 h).2, Or.inr (mem_filter.1 h).2]
  have hbi (Z W : Finset α) (hZW : Disjoint Z W) (hZWp : ∀ A ∈ P.parts, A ⊆ Z ∨ A ⊆ W) :
      (P.parts.filter (· ⊆ Z)).biUnion id = Z := by
    ext x; simp only [mem_biUnion, id_eq, mem_filter]
    refine ⟨fun ⟨A, ⟨_, hAZ⟩, hx⟩ ↦ hAZ hx, fun hx ↦ ?_⟩
    obtain ⟨A, hA, hxA⟩ := P.exists_mem (mem_univ x); rcases hZWp A hA with hAZ | hAW
    exacts [⟨A, ⟨hA, hAZ⟩, hxA⟩, (Finset.disjoint_left.1 hZW hx (hAW hxA)).elim]
  exact ⟨hdisj', hun,
    by rw [← hbi X Y hdisj hZ, card_biUnion (P.supIndep.pairwiseDisjoint.subset
        (filter_subset _ _))]; rfl,
    by rw [← hbi Y X hdisj.symm (fun A hA ↦ (hZ A hA).symm),
        card_biUnion (P.supIndep.pairwiseDisjoint.subset (filter_subset _ _))]; rfl⟩

private lemma card_parts_left_eq_right {α : Type*} [Fintype α] [DecidableEq α]
    {X Y : Finset α} (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) (hXY : #X = #Y)
    {P : Finpartition (univ : Finset α)} (hP : P.IsEquipartition)
    {PX' PY' : Finset (Finset α)} (hdisj' : Disjoint PX' PY') (hun : P.parts = PX' ∪ PY')
    (hsumX : ∑ A ∈ PX', #A = #X) (hsumY : ∑ B ∈ PY', #B = #Y)
    (hB2 : #P.parts ^ 2 < 2 * #X) : #PX' = #PY' := by
  let m := #(univ : Finset α) / #P.parts
  have hcu : #(univ : Finset α) = 2 * #X := by
    rw [← huniv, card_union_of_disjoint hdisj, hXY, two_mul]
  have hpc : #P.parts = #PX' + #PY' := by rw [hun, card_union_of_disjoint hdisj']
  have contra (S₁ S₂ : Finset (Finset α)) (hS₁ : S₁ ⊆ P.parts) (hS₂ : S₂ ⊆ P.parts)
      (hs₁ : ∑ A ∈ S₁, #A = #X) (hs₂ : ∑ B ∈ S₂, #B = #X) (hlt : #S₁ < #S₂)
      (hsp : #S₁ + #S₂ = #P.parts) : False := by
    have hlow : #S₂ * m ≤ #X := hs₂ ▸ (sum_const_nat fun _ _ ↦ rfl).symm ▸
      sum_le_sum fun B hB ↦ hP.average_le_card_part (hS₂ hB)
    have hhigh : #X ≤ #S₁ * (m + 1) := hs₁ ▸ (sum_const_nat fun _ _ ↦ rfl) ▸
      sum_le_sum fun A hA ↦ hP.card_part_le_average_add_one (hS₁ hA)
    have hm_le : m ≤ #S₁ := by nlinarith only [hlow, hhigh, hlt]
    have htotal : 2 * #X ≤ #P.parts ^ 2 :=
      (hcu ▸ P.sum_card_parts.symm).trans_le <|
        (sum_le_sum fun A hA ↦ hP.card_part_le_average_add_one hA).trans <|
          (sum_const_nat fun _ _ ↦ rfl).le.trans <|
            (Nat.mul_le_mul_left _ (by omega)).trans (sq _).symm.le
    omega
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  exacts [contra PX' PY' (fun _ hA ↦ hun ▸ mem_union_left _ hA)
    (fun _ hB ↦ hun ▸ mem_union_right _ hB) hsumX (hsumY.trans hXY.symm) h hpc.symm,
    contra PY' PX' (fun _ hB ↦ hun ▸ mem_union_right _ hB)
    (fun _ hA ↦ hun ▸ mem_union_left _ hA) (hsumY.trans hXY.symm) hsumX h (by omega)]

private lemma card_bad_part_le {α κ : Type*} [Fintype α] [DecidableEq α]
    (S : PairColorSystem κ α) {P : Finpartition (univ : Finset α)}
    {X : Finset α} {PX' PY' : Finset (Finset α)} {k_raw m : ℕ} (hk_raw : 0 < k_raw) (hm : 4 ≤ m)
    (hPX'_mem : ∀ A ∈ PX', A ∈ P.parts ∧ m ≤ #A) (hPY'_mem : ∀ B ∈ PY', B ∈ P.parts ∧ m ≤ #B)
    (hdisj : ∀ A ∈ PX', ∀ B ∈ PY', Disjoint A B)
    (hN : (#X : ℝ) ≤ (k_raw : ℝ) * ((m : ℝ) + 1)) {δ₁ ε' : ℝ} (hδ₁ : 0 < δ₁)
    (hε' : ε' = δ₁ ^ 2 / 8) [∀ A B, Decidable (S.IsRegularPair ε' A B)]
    (hirr : ∑ AB ∈ S.irregularPairs ε' P, (#AB.1 * #AB.2 : ℝ) ≤ ε' * (2 * (#X : ℝ)) ^ 2) :
    (#(PX'.filter fun A ↦ δ₁ * (k_raw : ℝ) <
      (#(PY'.filter fun B ↦ ¬S.IsRegularPair ε' A B) : ℝ)) : ℝ) ≤ δ₁ * (k_raw : ℝ) := by
  let I := (PX' ×ˢ PY').filter fun AB ↦ ¬S.IsRegularPair ε' AB.1 AB.2
  have hIsub : I ⊆ S.irregularPairs ε' P := fun ⟨A, B⟩ hAB ↦ by
    obtain ⟨hA, hB⟩ := mem_product.1 (mem_filter.1 hAB).1
    have hne : A ≠ B := fun heq ↦ by
      obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts (hPX'_mem A hA).1
      exact Finset.disjoint_left.1 (hdisj A hA B hB) ha (heq ▸ ha)
    exact S.mem_irregularPairs.2 ⟨(hPX'_mem A hA).1, (hPY'_mem B hB).1, hne, (mem_filter.1 hAB).2⟩
  have hI_mul : (#I : ℝ) * (m : ℝ) ^ 2 ≤ ∑ AB ∈ I, (#AB.1 * #AB.2 : ℝ) :=
    ((sum_const _).trans (nsmul_eq_mul _ _)).symm.trans_le <| sum_le_sum fun AB hAB ↦ by
      obtain ⟨hA, hB⟩ := mem_product.1 (mem_filter.1 hAB).1
      simpa only [sq] using mul_le_mul (by exact_mod_cast (hPX'_mem AB.1 hA).2)
        (by exact_mod_cast (hPY'_mem AB.2 hB).2) (by positivity) (by positivity)
  have hRHS : ε' * (2 * (#X : ℝ)) ^ 2 ≤ δ₁ ^ 2 * (k_raw : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
    have hε'_nn : 0 ≤ ε' := by rw [hε']; positivity
    have hX2 : (#X : ℝ) ^ 2 ≤ (k_raw : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
    have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hm1sq : ((m : ℝ) + 1) ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by nlinarith only [hm4]
    calc ε' * (2 * (#X : ℝ)) ^ 2 = 4 * ε' * (#X : ℝ) ^ 2 := by ring
      _ ≤ 4 * ε' * ((k_raw : ℝ) ^ 2 * (2 * (m : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left
          (hX2.trans (mul_le_mul_of_nonneg_left hm1sq (by positivity))) (by positivity)
      _ = δ₁ ^ 2 * (k_raw : ℝ) ^ 2 * (m : ℝ) ^ 2 := by rw [hε']; ring
  have hI_bound : (#I : ℝ) ≤ δ₁ ^ 2 * (k_raw : ℝ) ^ 2 := le_of_mul_le_mul_right
    (hI_mul.trans (((sum_le_sum_of_subset_of_nonneg hIsub fun _ _ _ ↦ by positivity).trans
      hirr).trans hRHS)) (sq_pos_of_pos (Nat.cast_pos.2 (by omega)))
  have hI_eq : (#I : ℝ) = ∑ A ∈ PX', (#(PY'.filter fun B ↦ ¬S.IsRegularPair ε' A B) : ℝ) := by
    exact_mod_cast (by simp only [I, card_filter, sum_product] :
      #I = ∑ A ∈ PX', #(PY'.filter fun B ↦ ¬S.IsRegularPair ε' A B))
  set Bad := PX'.filter fun A ↦
    δ₁ * (k_raw : ℝ) < (#(PY'.filter fun B ↦ ¬S.IsRegularPair ε' A B) : ℝ)
  rcases Bad.eq_empty_or_nonempty with hBad | hBad
  · rw [hBad, card_empty, Nat.cast_zero]; positivity
  · have hlt : (#Bad : ℝ) * (δ₁ * (k_raw : ℝ)) < (δ₁ * (k_raw : ℝ)) * (δ₁ * (k_raw : ℝ)) :=
      ((sum_const _).trans (nsmul_eq_mul _ _)).symm.trans_lt <|
        (sum_lt_sum_of_nonempty hBad fun A hA ↦ (mem_filter.1 hA).2).trans_le <|
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
            Nat.cast_nonneg _).trans_eq hI_eq.symm |>.trans (hI_bound.trans_eq (by ring))
    exact (lt_of_mul_lt_mul_right hlt (mul_pos hδ₁ (Nat.cast_pos.2 hk_raw)).le).le

private lemma exists_trimmed_good_part {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    {X Y : Finset α} (hdisj : Disjoint X Y) {A : Finset α} (hAX : A ⊆ X)
    {k m : ℕ} (hm2 : 2 ≤ m) (hmA : m ≤ #A) (hAm : #A ≤ m + 1)
    (fY : Fin k → Finset α) (hfYsub : ∀ j, fY j ⊆ Y)
    (hfYdisj : Pairwise fun j₁ j₂ ↦ Disjoint (fY j₁) (fY j₂))
    {ε' d : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hd0 : 0 ≤ d)
    [∀ B, Decidable ((G.bipartiteTwoColorPairColors C).IsRegularPair ε' A B)] :
    ∃ A' ⊆ A, #A' = m - ⌊3 * ε' * (m : ℝ)⌋₊ ∧ ∀ (c : Fin 2) (u : α), u ∈ A' →
      (#((C.labelGraph c).neighborFinset u ∩ (Finset.univ.filter fun j ↦
        (G.bipartiteTwoColorPairColors C).IsRegularPair ε' A (fY j) ∧
          ((C.labelGraph c).edgeDensity A (fY j) : ℝ) ≤ d + ε').biUnion fY) : ℝ) ≤
        (d + 2 * ε') * (#Y : ℝ) := by
  classical
  obtain ⟨A_trim, hA_trim_sub, hA_trim_card⟩ := exists_subset_card_eq hmA
  let S := G.bipartiteTwoColorPairColors C
  let Sc (c : Fin 2) := Finset.univ.filter fun j ↦
    S.IsRegularPair ε' A (fY j) ∧ ((C.labelGraph c).edgeDensity A (fY j) : ℝ) ≤ d + ε'
  let Bad (c : Fin 2) := A_trim.filter fun u ↦
    (d + 2 * ε') * (#Y : ℝ) < (#((C.labelGraph c).neighborFinset u ∩ (Sc c).biUnion fY) : ℝ)
  have hBad_lt (c : Fin 2) : (#(Bad c) : ℝ) < ε' * ((m : ℝ) + 1) := by
    by_contra! hle
    have hBad_sub : Bad c ⊆ A := (filter_subset _ _).trans hA_trim_sub
    have hBad_ne : (Bad c).Nonempty :=
      card_pos.1 <| Nat.cast_pos.1 <| lt_of_lt_of_le (mul_pos hε'0 (by positivity)) hle
    have hBad_card : ε' * (#A : ℝ) ≤ (#(Bad c) : ℝ) :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hAm) hε'0.le).trans hle
    have hdens (j : Fin k) (hj : j ∈ Sc c) : (#((C.labelGraph c).interedges (Bad c) (fY j)) : ℝ) ≤
        (#(Bad c) : ℝ) * (#(fY j) : ℝ) * (d + 2 * ε') := by
      obtain ⟨hreg, hdens_le⟩ := (mem_filter.1 hj).2
      have hdev := PairColorSystem.isRegularPair_iff.1 hreg c.castSucc (Bad c) hBad_sub
        (fY j) Subset.rfl hBad_card (mul_le_of_le_one_left (Nat.cast_nonneg _) hε'1)
      have hdisj_Aj : Disjoint A (fY j) := hdisj.mono hAX (hfYsub j)
      rw [pairColorDensity_bipartiteTwoColorPairColors_castSucc G C c (hdisj_Aj.mono_left hBad_sub),
        pairColorDensity_bipartiteTwoColorPairColors_castSucc G C c hdisj_Aj] at hdev
      rw [← (C.labelGraph c).card_mul_card_mul_edgeDensity_real (Bad c) (fY j)]
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_sub_le_iff.1 hdev).1, hdens_le])
        (by positivity)
    have hsum_gt : (#(Bad c) : ℝ) * ((d + 2 * ε') * (#Y : ℝ)) <
        ∑ u ∈ Bad c, (#((C.labelGraph c).neighborFinset u ∩ (Sc c).biUnion fY) : ℝ) :=
      ((sum_const _).trans (nsmul_eq_mul _ _)).symm.trans_lt <|
        sum_lt_sum_of_nonempty hBad_ne fun u hu ↦ (mem_filter.1 hu).2
    have hsum_eq : ∑ u ∈ Bad c, (#((C.labelGraph c).neighborFinset u ∩ (Sc c).biUnion fY) : ℝ) =
        ∑ j ∈ Sc c, (#((C.labelGraph c).interedges (Bad c) (fY j)) : ℝ) := by
      exact_mod_cast (calc
        ∑ u ∈ Bad c, #((C.labelGraph c).neighborFinset u ∩ (Sc c).biUnion fY)
          = ∑ u ∈ Bad c, ∑ j ∈ Sc c, #((C.labelGraph c).neighborFinset u ∩ fY j) :=
            sum_congr rfl fun u _ ↦ by
              rw [inter_biUnion, card_biUnion]
              exact fun _ _ _ _ hj ↦ (hfYdisj hj).mono inf_le_right inf_le_right
        _ = ∑ j ∈ Sc c, ∑ u ∈ Bad c, #((C.labelGraph c).neighborFinset u ∩ fY j) := sum_comm
        _ = ∑ j ∈ Sc c, #((C.labelGraph c).interedges (Bad c) (fY j)) := sum_congr rfl fun j _ ↦
            (card_interedges_eq_sum_card_neighborFinset_inter _ (Bad c) (fY j)).symm)
    have hunion_nat : ∑ j ∈ Sc c, #(fY j) ≤ #Y := by
      rw [← card_biUnion (fun _ _ _ _ hj ↦ hfYdisj hj)]
      exact card_le_card (biUnion_subset.2 fun j _ ↦ hfYsub j)
    have hsum_le : ∑ j ∈ Sc c, (#((C.labelGraph c).interedges (Bad c) (fY j)) : ℝ) ≤
        (#(Bad c) : ℝ) * ((d + 2 * ε') * (#Y : ℝ)) := by
      calc ∑ j ∈ Sc c, (#((C.labelGraph c).interedges (Bad c) (fY j)) : ℝ)
          ≤ ∑ j ∈ Sc c, (#(Bad c) : ℝ) * (#(fY j) : ℝ) * (d + 2 * ε') := sum_le_sum hdens
        _ = (#(Bad c) : ℝ) * (d + 2 * ε') * ∑ j ∈ Sc c, (#(fY j) : ℝ) := by
            rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
        _ ≤ (#(Bad c) : ℝ) * (d + 2 * ε') * (#Y : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hunion_nat) (by positivity)
        _ = (#(Bad c) : ℝ) * ((d + 2 * ε') * (#Y : ℝ)) := by ring
    linarith only [hsum_gt, hsum_eq, hsum_le]
  have hUnion_lt : (#(Bad 0 ∪ Bad 1) : ℝ) < 3 * ε' * (m : ℝ) := by
    have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    calc (#(Bad 0 ∪ Bad 1) : ℝ) ≤ (#(Bad 0) : ℝ) + (#(Bad 1) : ℝ) :=
          by exact_mod_cast card_union_le (Bad 0) (Bad 1)
      _ < 2 * ε' * ((m : ℝ) + 1) := by linarith only [hBad_lt 0, hBad_lt 1]
      _ ≤ 3 * ε' * (m : ℝ) := by nlinarith only [hm2r, hε'0]
  have hrem_ge : m - ⌊3 * ε' * (m : ℝ)⌋₊ ≤ #(A_trim \ (Bad 0 ∪ Bad 1)) := by
    rw [card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _)), hA_trim_card]
    exact Nat.sub_le_sub_left (Nat.le_floor hUnion_lt.le) m
  obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq hrem_ge
  refine ⟨A', hA'sub.trans (sdiff_subset.trans hA_trim_sub), hA'card, fun c u hu ↦ ?_⟩
  have hu' := mem_sdiff.1 (hA'sub hu)
  have hu_not : u ∉ Bad c := by
    fin_cases c
    · exact fun h ↦ hu'.2 (mem_union_left _ h)
    · exact fun h ↦ hu'.2 (mem_union_right _ h)
  dsimp only [Bad] at hu_not; rw [mem_filter] at hu_not; push Not at hu_not; exact hu_not hu'.1

private def prunedColorGraph {α : Type*} (G : SimpleGraph α) (C : G.EdgeLabeling (Fin 2))
    (c : Fin 2) {k : ℕ} (XPart YPart : Fin k → Finset α)
    (keep : Fin k → Fin k → Prop) : SimpleGraph α where
  Adj u v := (C.labelGraph c).Adj u v ∧
    ¬∃ i j : Fin k, ¬keep i j ∧ (u ∈ XPart i ∧ v ∈ YPart j ∨ v ∈ XPart i ∧ u ∈ YPart j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨i, j, hnk, huv⟩ ↦ h.2 ⟨i, j, hnk, huv.symm⟩⟩⟩
  loopless := ⟨fun u h ↦ (C.labelGraph c).loopless.irrefl u h.1⟩

private lemma prunedColorGraph_swap {α : Type*} (G : SimpleGraph α) (C : G.EdgeLabeling (Fin 2))
    (c : Fin 2) {k : ℕ} (XPart YPart : Fin k → Finset α) (keep : Fin k → Fin k → Prop) :
    prunedColorGraph G C c XPart YPart keep =
      prunedColorGraph G C c YPart XPart (fun j i ↦ keep i j) := by
  ext u v; simp only [prunedColorGraph, not_exists, not_and]
  exact ⟨fun ⟨h, hdel⟩ ↦ ⟨h, fun j i hnk hmem ↦ hdel i j hnk (by tauto)⟩,
    fun ⟨h, hdel⟩ ↦ ⟨h, fun i j hnk hmem ↦ hdel j i hnk (by tauto)⟩⟩

private lemma prunedColorGraph_uniform_and_density {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] {C : G.EdgeLabeling (Fin 2)} (c : Fin 2) {k : ℕ}
    {X Y : Finset α} (hdisj : Disjoint X Y) {XPart YPart A_orig B_orig : Fin k → Finset α}
    (hXbi : Finset.univ.biUnion XPart ⊆ X) (hYbi : Finset.univ.biUnion YPart ⊆ Y)
    (hXPart_disj : Pairwise fun i₁ i₂ ↦ Disjoint (XPart i₁) (XPart i₂))
    (hYPart_disj : Pairwise fun j₁ j₂ ↦ Disjoint (YPart j₁) (YPart j₂))
    (hXsub : ∀ i, XPart i ⊆ A_orig i) (hYsub : ∀ j, YPart j ⊆ B_orig j)
    (hAsub : ∀ i, A_orig i ⊆ X) (hBsub : ∀ j, B_orig j ⊆ Y)
    {ε' ε d : ℝ} (hε : 0 < ε) (h2ε' : 2 * ε' < ε) (hε'half : ε' ≤ 1 / 2)
    (hXhalf : ∀ i, (1 / 2 : ℝ) * (#(A_orig i) : ℝ) ≤ (#(XPart i) : ℝ))
    (hYhalf : ∀ j, (1 / 2 : ℝ) * (#(B_orig j) : ℝ) ≤ (#(YPart j) : ℝ))
    (keep : Fin k → Fin k → Prop)
    (hreg : ∀ i j, keep i j → (G.bipartiteTwoColorPairColors C).IsRegularPair ε'
      (A_orig i) (B_orig j) ∧ d + ε' < ((C.labelGraph c).edgeDensity (A_orig i) (B_orig j) : ℝ))
    (i j : Fin k) :
    let H := prunedColorGraph G C c XPart YPart keep
    ∀ [DecidableRel H.Adj], H.IsUniform ε (XPart i) (YPart j) ∧
      ((H.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
        d < (H.edgeDensity (XPart i) (YPart j) : ℝ)) := by
  classical
  intro H _
  have hbetween : ∀ u ∈ XPart i, ∀ v ∈ YPart j, H.Adj u v ↔ keep i j ∧ (C.labelGraph c).Adj u v :=
    fun u hu v hv ↦ ⟨fun hadj ↦ ⟨by_contra fun hnk ↦ hadj.2 ⟨i, j, hnk, Or.inl ⟨hu, hv⟩⟩, hadj.1⟩,
      fun ⟨hkc, hadj⟩ ↦ ⟨hadj, fun ⟨i', j', hnk', hmem⟩ ↦ by
        rcases hmem with ⟨hu', hv'⟩ | ⟨hv', hu'⟩
        · have hi : i = i' := by_contra fun hne ↦ Finset.disjoint_left.1 (hXPart_disj hne) hu hu'
          have hj : j = j' := by_contra fun hne ↦ Finset.disjoint_left.1 (hYPart_disj hne) hv hv'
          exact hnk' (hi ▸ hj ▸ hkc)
        · exact Finset.disjoint_left.1 hdisj (hXbi (mem_biUnion.2 ⟨i, mem_univ i, hu⟩))
            (hYbi (mem_biUnion.2 ⟨j', mem_univ j', hu'⟩))⟩⟩
  by_cases hk : keep i j
  · obtain ⟨hregAB, hdensAB⟩ := hreg i j hk
    have hdens_eq {s' t' : Finset α} (hs' : s' ⊆ XPart i) (ht' : t' ⊆ YPart j) :
        H.edgeDensity s' t' = (C.labelGraph c).edgeDensity s' t' := by
      have hinter : H.interedges s' t' = (C.labelGraph c).interedges s' t' := by
        ext ⟨u, v⟩; simp only [mem_interedges_iff]
        exact and_congr_right fun hu ↦ and_congr_right fun hv ↦ by
          simp [hbetween u (hs' hu) v (ht' hv), hk]
      simp [edgeDensity_def, hinter]
    have hregUV : (G.bipartiteTwoColorPairColors C).IsRegularPair (2 * ε') (XPart i) (YPart j) := by
      have hsub := hregAB.of_subset (hXsub i) (hYsub j) (by norm_num : (0 : ℝ) < 1 / 2)
        (hXhalf i) (hYhalf j)
      rwa [show max (2 * ε') (ε' / (1 / 2)) = 2 * ε' by
        rw [div_div_eq_mul_div, div_one, mul_comm, max_self]] at hsub
    have hdisjAB := hdisj.mono (hAsub i) (hBsub j)
    have hunifC := isUniform_labelGraph_of_isRegularPair hregUV
      (hdisjAB.mono (hXsub i) (hYsub j)) h2ε' c
    have hunifH : H.IsUniform ε (XPart i) (YPart j) := fun s' hs' t' ht' hs ht ↦ by
      rw [hdens_eq hs' ht', hdens_eq Subset.rfl Subset.rfl]; exact hunifC hs' ht' hs ht
    have hdev := PairColorSystem.isRegularPair_iff.1 hregAB c.castSucc (XPart i) (hXsub i)
      (YPart j) (hYsub j) ((mul_le_mul_of_nonneg_right hε'half (Nat.cast_nonneg _)).trans
        (hXhalf i))
      ((mul_le_mul_of_nonneg_right hε'half (Nat.cast_nonneg _)).trans (hYhalf j))
    rw [pairColorDensity_bipartiteTwoColorPairColors_castSucc G C c
        (hdisjAB.mono (hXsub i) (hYsub j)),
      pairColorDensity_bipartiteTwoColorPairColors_castSucc G C c hdisjAB] at hdev
    refine ⟨hunifH, Or.inr ?_⟩
    rw [hdens_eq Subset.rfl Subset.rfl]; linarith only [(abs_sub_le_iff.1 hdev).2, hdensAB]
  · have hdens0 {s' t' : Finset α} (hs' : s' ⊆ XPart i) (ht' : t' ⊆ YPart j) :
        H.edgeDensity s' t' = 0 := by
      have hempty : H.interedges s' t' = ∅ := by
        rw [eq_empty_iff_forall_notMem]; rintro ⟨u, v⟩ huv; rw [H.mem_interedges_iff] at huv
        exact hk ((hbetween u (hs' huv.1) v (ht' huv.2.1)).1 huv.2.2).1
      simp [edgeDensity_def, hempty]
    refine ⟨fun s' hs' t' ht' _ _ ↦ ?_, Or.inl (by simp [hdens0 Subset.rfl Subset.rfl])⟩
    simpa [hdens0 hs' ht', hdens0 Subset.rfl Subset.rfl] using hε

private lemma degree_sub_lt_of_pruned {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {C : G.EdgeLabeling (Fin 2)}
    {X Y X₀ : Finset α} {PX' PY' : Finset (Finset α)} {k k_raw n m : ℕ}
    (hYcard : #Y = #X) (hXpos : 0 < #X) (hdisjXY : Disjoint X Y)
    {XPart YPart : Fin k → Finset α}
    (hXcov : X₀ ∪ Finset.univ.biUnion XPart = X) (hX₀d : Disjoint X₀ (Finset.univ.biUnion XPart))
    (hXbi : Finset.univ.biUnion XPart ⊆ X) (hYbi : Finset.univ.biUnion YPart ⊆ Y)
    (hXPart_disj : Pairwise fun i₁ i₂ ↦ Disjoint (XPart i₁) (XPart i₂))
    (hYpart_card : ∀ j, #(YPart j) = n) (hnm : n ≤ m)
    {A_orig B_orig : Fin k → Finset α} (hB_inj : Function.Injective B_orig)
    (hYsub : ∀ j, YPart j ⊆ B_orig j) (hB_mem : ∀ j, B_orig j ∈ PY')
    (hPX'_mem : ∀ A ∈ PX', m ≤ #A) (hsumX : ∑ A ∈ PX', #A = #X) (hPX'_card : #PX' = k_raw)
    {ε ε' δ₁ d : ℝ} (hε : 0 < ε) (hd0 : 0 ≤ d) (hδ₁0 : 0 ≤ δ₁) (hloss : 4 * ε' + δ₁ < ε)
    [∀ A B, Decidable ((G.bipartiteTwoColorPairColors C).IsRegularPair ε' A B)]
    (hA_mem : ∀ i, A_orig i ∈ PX' ∧ ¬δ₁ * (k_raw : ℝ) < (#(PY'.filter fun B ↦
      ¬(G.bipartiteTwoColorPairColors C).IsRegularPair ε' (A_orig i) B) : ℝ))
    (hbad_deg : ∀ i, ∀ u ∈ XPart i, ∀ (c : Fin 2),
      (#((C.labelGraph c).neighborFinset u ∩ (Finset.univ.filter fun j ↦
        (G.bipartiteTwoColorPairColors C).IsRegularPair ε' (A_orig i) (B_orig j) ∧
          ((C.labelGraph c).edgeDensity (A_orig i) (B_orig j) : ℝ) ≤ d + ε').biUnion
        B_orig) : ℝ) ≤ (d + 2 * ε') * (#Y : ℝ))
    (keep : Fin 2 → Fin k → Fin k → Prop)
    (hkeep_iff : ∀ c i j, keep c i j ↔
      (G.bipartiteTwoColorPairColors C).IsRegularPair ε' (A_orig i) (B_orig j) ∧
        d + ε' < ((C.labelGraph c).edgeDensity (A_orig i) (B_orig j) : ℝ))
    {G' : SimpleGraph α} [DecidableRel G'.Adj]
    (hG'eq : G' = prunedColorGraph G C 0 XPart YPart (keep 0) ⊔
      prunedColorGraph G C 1 XPart YPart (keep 1)) (v : α) (hvX : v ∈ X) :
    (G.degree v : ℝ) - (2 * d + ε) * (#X : ℝ) < (G'.degree v : ℝ) := by
  subst hG'eq
  let GR := prunedColorGraph G C 0 XPart YPart (keep 0)
  let GB := prunedColorGraph G C 1 XPart YPart (keep 1)
  have hG'le : GR ⊔ GB ≤ G := sup_le (le_trans (fun _ _ h ↦ h.1) C.labelGraph_le)
    (le_trans (fun _ _ h ↦ h.1) C.labelGraph_le)
  have hkeep_edge {u w : α} (hadj : G.Adj u w) (hnot : ¬(GR ⊔ GB).Adj u w) :
      ∃ c : Fin 2, ∃ i j : Fin k, (C.labelGraph c).Adj u w ∧ ¬keep c i j ∧
        (u ∈ XPart i ∧ w ∈ YPart j ∨ w ∈ XPart i ∧ u ∈ YPart j) := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 2, (C.labelGraph c).Adj u w :=
      ⟨C.get u w hadj, (EdgeLabeling.labelGraph_adj _ _).2 ⟨hadj, rfl⟩⟩
    have hnot_c : ¬(prunedColorGraph G C c XPart YPart (keep c)).Adj u w := fun hgc ↦ by
      apply hnot; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · exact (sup_adj (x := GR) (y := GB) (v := u) (w := w)).2 (Or.inl hgc)
      · exact (sup_adj (x := GR) (y := GB) (v := u) (w := w)).2 (Or.inr hgc)
    obtain ⟨i, j, hnk, huw⟩ := by_contra fun hnone ↦ hnot_c ⟨hc, hnone⟩
    exact ⟨c, i, j, hc, hnk, huw⟩
  have hXposR : (0 : ℝ) < #X := Nat.cast_pos.2 hXpos
  have h2dε_pos : 0 < (2 * d + ε) * (#X : ℝ) := mul_pos (by linarith only [hd0, hε]) hXposR
  rw [← hXcov, mem_union] at hvX
  rcases hvX with hv₀ | hvPart
  · have hkeep₀ : ∀ w, G.Adj v w → (GR ⊔ GB).Adj v w := fun w hadj ↦ by_contra fun hnot ↦ by
      obtain ⟨_, i, j, _, _, ⟨huX, _⟩ | ⟨_, huY⟩⟩ := hkeep_edge hadj hnot
      · exact Finset.disjoint_left.1 hX₀d hv₀ (mem_biUnion.2 ⟨i, mem_univ i, huX⟩)
      · exact Finset.disjoint_left.1 hdisjXY (hXcov ▸ mem_union_left _ hv₀)
          (hYbi (mem_biUnion.2 ⟨j, mem_univ j, huY⟩))
    have hdeg_le : (G.degree v : ℝ) ≤ ((GR ⊔ GB).degree v : ℝ) := by
      exact_mod_cast (by
        simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact card_le_card fun w hw ↦ (SimpleGraph.mem_neighborFinset _ _ _).2
          (hkeep₀ w ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)) :
        G.degree v ≤ (GR ⊔ GB).degree v)
    linarith only [h2dε_pos, hdeg_le]
  · obtain ⟨i, -, hvi⟩ := mem_biUnion.1 hvPart
    let S := G.bipartiteTwoColorPairColors C
    let Irr := Finset.univ.filter fun j ↦ ¬S.IsRegularPair ε' (A_orig i) (B_orig j)
    let Sc (c : Fin 2) := Finset.univ.filter fun j ↦
      S.IsRegularPair ε' (A_orig i) (B_orig j) ∧
        ((C.labelGraph c).edgeDensity (A_orig i) (B_orig j) : ℝ) ≤ d + ε'
    let D₀ := Irr.biUnion YPart
    let D₁ := (C.labelGraph 0).neighborFinset v ∩ (Sc 0).biUnion B_orig
    let D₂ := (C.labelGraph 1).neighborFinset v ∩ (Sc 1).biUnion B_orig
    have hsub : G.neighborFinset v \ (GR ⊔ GB).neighborFinset v ⊆ D₀ ∪ (D₁ ∪ D₂) := by
      intro w hw
      rw [mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨c, i', j, hc, hnk, ⟨hu', hw'⟩ | ⟨hw', hu'⟩⟩ := hkeep_edge hw.1 hw.2
      · have hi : i = i' := by_contra fun hne ↦ Finset.disjoint_left.1 (hXPart_disj hne) hvi hu'
        subst hi; by_cases hreg : S.IsRegularPair ε' (A_orig i) (B_orig j)
        · have hdens : ((C.labelGraph c).edgeDensity (A_orig i) (B_orig j) : ℝ) ≤ d + ε' :=
            not_lt.1 fun hlt ↦ hnk ((hkeep_iff c i j).2 ⟨hreg, hlt⟩)
          have hmem : w ∈ (C.labelGraph c).neighborFinset v ∩ (Sc c).biUnion B_orig :=
            mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hc,
              mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ j, hreg, hdens⟩, hYsub j hw'⟩⟩
          fin_cases c
          · exact mem_union_right _ (mem_union_left _ hmem)
          · exact mem_union_right _ (mem_union_right _ hmem)
        · exact mem_union_left _ (mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ j, hreg⟩, hw'⟩)
      · exact (Finset.disjoint_left.1 hdisjXY (hXbi (mem_biUnion.2 ⟨i, mem_univ i, hvi⟩))
          (hYbi (mem_biUnion.2 ⟨j, mem_univ j, hu'⟩))).elim
    have hdiff_nat : G.degree v - (GR ⊔ GB).degree v ≤ #D₀ + (#D₁ + #D₂) := by
      have hG'sub : (GR ⊔ GB).neighborFinset v ⊆ G.neighborFinset v := fun w hw ↦
        (SimpleGraph.mem_neighborFinset _ _ _).2
          (hG'le ((SimpleGraph.mem_neighborFinset _ _ _).1 hw))
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← card_sdiff_of_subset hG'sub]
      exact (card_le_card hsub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have hD₀_le : (#D₀ : ℝ) ≤ δ₁ * (#X : ℝ) := by
      have hcard_inj : #Irr ≤ #(PY'.filter fun B ↦ ¬S.IsRegularPair ε' (A_orig i) B) := by
        rw [← card_image_of_injective _ hB_inj]; refine card_le_card fun B hB ↦ ?_
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hB; exact mem_filter.2 ⟨hB_mem j, (mem_filter.1 hj).2⟩
      have hkm_le : (k_raw : ℝ) * (m : ℝ) ≤ (#X : ℝ) := by
        exact_mod_cast (hsumX ▸ calc k_raw * m = #PX' * m := by rw [hPX'_card]
          _ = ∑ _A ∈ PX', m := (sum_const_nat fun _ _ ↦ rfl).symm
          _ ≤ ∑ A ∈ PX', #A := sum_le_sum hPX'_mem)
      have hbad_irr : (#Irr : ℝ) * (m : ℝ) ≤ δ₁ * (#X : ℝ) :=
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_inj) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (not_lt.1 (hA_mem i).2) (Nat.cast_nonneg _))).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkm_le hδ₁0)
      have hnat : #D₀ ≤ #Irr * m := card_biUnion_le.trans
        ((sum_congr rfl fun j _ ↦ hYpart_card j).le.trans
          ((sum_const_nat fun _ _ ↦ rfl).le.trans (Nat.mul_le_mul_left _ hnm)))
      exact (by exact_mod_cast hnat : (#D₀ : ℝ) ≤ (#Irr : ℝ) * (m : ℝ)).trans hbad_irr
    have hD₁_le : (#D₁ : ℝ) ≤ (d + 2 * ε') * (#X : ℝ) := by simpa [hYcard] using hbad_deg i v hvi 0
    have hD₂_le : (#D₂ : ℝ) ≤ (d + 2 * ε') * (#X : ℝ) := by simpa [hYcard] using hbad_deg i v hvi 1
    have hdiff_real : (G.degree v : ℝ) - ((GR ⊔ GB).degree v : ℝ) ≤
        (#D₀ : ℝ) + ((#D₁ : ℝ) + (#D₂ : ℝ)) := by
      rw [← Nat.cast_sub (SimpleGraph.degree_le_of_le hG'le)]; exact_mod_cast hdiff_nat
    have hstrict : (δ₁ + 2 * (d + 2 * ε')) * (#X : ℝ) < (2 * d + ε) * (#X : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith only [hloss]) hXposR
    linarith only [hdiff_real, hD₀_le, hD₁_le, hD₂_le, hstrict]

private lemma card_sdiff_remainder_le {α : Type*}
    {X : Finset α} {PX' : Finset (Finset α)} {k_raw b_bad m r : ℕ}
    (hPX'_card : #PX' = k_raw) (hPX'_mem : ∀ A ∈ PX', m ≤ #A)
    (hsumX : ∑ A ∈ PX', #A = #X) (hN_le : (#X : ℝ) ≤ (k_raw : ℝ) * ((m : ℝ) + 1))
    (hb_le : b_bad ≤ k_raw) (hr_le_m : r ≤ m)
    {ε ε₀ ε' δ₁ : ℝ} (hε₀ : 0 < ε₀) (hε₀ε : ε₀ ≤ ε) (hε' : 0 ≤ ε')
    (hm_ceil : 4 / ε₀ ≤ (m : ℝ)) (hb_bad_le : (b_bad : ℝ) ≤ δ₁ * (k_raw : ℝ))
    (hr_le : (r : ℝ) ≤ 3 * ε' * (m : ℝ)) (hδ₁ : δ₁ = ε₀ / 4) (hε'_bound : 3 * ε' ≤ ε₀ / 2) :
    ((#X - (k_raw - b_bad) * (m - r) : ℕ) : ℝ) ≤ ε * (#X : ℝ) := by
  have hkm_le : k_raw * m ≤ #X := hsumX ▸ (calc k_raw * m = #PX' * m := by rw [hPX'_card]
    _ = ∑ _A ∈ PX', m := (sum_const_nat fun _ _ ↦ rfl).symm
    _ ≤ ∑ A ∈ PX', #A := sum_le_sum hPX'_mem)
  have hkmR : (k_raw : ℝ) * (m : ℝ) ≤ (#X : ℝ) := by exact_mod_cast hkm_le
  have hkn_le : (k_raw - b_bad) * (m - r) ≤ #X :=
    (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans hkm_le
  have hk_raw_le : (k_raw : ℝ) ≤ (ε₀ / 4) * (#X : ℝ) := by
    have h1 : 1 ≤ (ε₀ / 4) * (m : ℝ) := by
      rw [div_mul_eq_mul_div, one_le_div (by norm_num : (0 : ℝ) < 4)]
      exact (div_le_iff₀' hε₀).1 hm_ceil
    calc (k_raw : ℝ) ≤ (k_raw : ℝ) * ((ε₀ / 4) * (m : ℝ)) :=
          by simpa using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (ε₀ / 4) * ((k_raw : ℝ) * (m : ℝ)) := by ring
      _ ≤ (ε₀ / 4) * (#X : ℝ) := mul_le_mul_of_nonneg_left hkmR (by positivity)
  have hb_mul_m : (b_bad : ℝ) * (m : ℝ) ≤ (ε₀ / 4) * (#X : ℝ) :=
    (mul_le_mul_of_nonneg_right hb_bad_le (Nat.cast_nonneg _)).trans
      (by rw [hδ₁, show ε₀ / 4 * (k_raw : ℝ) * (m : ℝ) = (ε₀ / 4) * ((k_raw : ℝ) * (m : ℝ)) by
            ring]
          exact mul_le_mul_of_nonneg_left hkmR (by positivity))
  have hk_mul_r : ((k_raw - b_bad : ℕ) : ℝ) * (r : ℝ) ≤ 3 * ε' * (#X : ℝ) :=
    (mul_le_mul (by exact_mod_cast Nat.sub_le k_raw b_bad) hr_le (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)).trans
      (by rw [show (k_raw : ℝ) * (3 * ε' * (m : ℝ)) = 3 * ε' * ((k_raw : ℝ) * (m : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left hkmR (by positivity))
  have hcast : ((#X - (k_raw - b_bad) * (m - r) : ℕ) : ℝ) =
      ((#X : ℝ) - (k_raw : ℝ) * (m : ℝ)) + (b_bad : ℝ) * (m : ℝ) +
        ((k_raw - b_bad : ℕ) : ℝ) * (r : ℝ) := by
    rw [Nat.cast_sub hkn_le, Nat.cast_mul, Nat.cast_sub hb_le, Nat.cast_sub hr_le_m]; ring
  nlinarith only [hcast, hN_le, hk_raw_le, hb_mul_m, hk_mul_r, hε'_bound, hε₀ε,
    (Nat.cast_nonneg #X : (0 : ℝ) ≤ #X)]

private lemma regularity_good_parts_of_equipartition {α : Type*} [Fintype α] [DecidableEq α]
    {X Y : Finset α} (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) (hXY : #X = #Y)
    {P₀ P : Finpartition (univ : Finset α)} (hPP₀ : P ≤ P₀) (hPeq : P.IsEquipartition)
    {k₀ : ℕ} (hk₀ : 0 < k₀) (hP₀card : #P₀.parts = 4 * k₀)
    (hP₀sub : ∀ C ∈ P₀.parts, C ⊆ X ∨ C ⊆ Y)
    {B m₀ : ℕ} (hPbound : #P.parts ≤ B) (hB2_lt : B ^ 2 < 2 * #X)
    (hBm₀_le : B * m₀ ≤ 2 * #X) (hm₀_4 : 4 ≤ m₀)
    (S : PairColorSystem (Fin 3) α) {ε' δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 4)
    (hε' : ε' = δ₁ ^ 2 / 8) [∀ A B, Decidable (S.IsRegularPair ε' A B)]
    (hirr : ∑ AB ∈ S.irregularPairs ε' P, (#AB.1 * #AB.2 : ℝ) ≤ ε' * (2 * (#X : ℝ)) ^ 2) :
    let PX' := P.parts.filter (· ⊆ X); let PY' := P.parts.filter (· ⊆ Y)
    let m := #(univ : Finset α) / #P.parts
    ∃ k : ℕ, k₀ ≤ k ∧ k ≤ B ∧ 4 ≤ m ∧ m₀ ≤ m ∧ #PX' = #PY' ∧
      (∀ A ∈ PX', A ∈ P.parts ∧ m ≤ #A) ∧ (∀ B ∈ PY', B ∈ P.parts ∧ m ≤ #B) ∧
      ∑ A ∈ PX', #A = #X ∧ ∑ B ∈ PY', #B = #Y ∧ (#X : ℝ) ≤ (#PX' : ℝ) * ((m : ℝ) + 1) ∧
      (((#PX' - k : ℕ) : ℝ) ≤ δ₁ * (#PX' : ℝ)) ∧ k ≤ #PX' ∧
      ∃ (A_orig B_orig : Fin k → Finset α), Function.Injective A_orig ∧ Function.Injective B_orig ∧
        (∀ i, A_orig i ∈ PX' ∧ ¬δ₁ * (#PX' : ℝ) < (#(PY'.filter fun B ↦
          ¬S.IsRegularPair ε' (A_orig i) B) : ℝ)) ∧
        (∀ j, B_orig j ∈ PY' ∧ ¬δ₁ * (#PX' : ℝ) < (#(PX'.filter fun A ↦
          ¬S.IsRegularPair ε' (B_orig j) A) : ℝ)) ∧
        (Pairwise fun i₁ i₂ ↦ Disjoint (A_orig i₁) (A_orig i₂)) ∧
        (Pairwise fun j₁ j₂ ↦ Disjoint (B_orig j₁) (B_orig j₂)) := by
  obtain ⟨hdisj', hun', hsumX, hsumY⟩ := split_bipartite_finpartition hdisj hPP₀ hP₀sub
  set PX' := P.parts.filter (· ⊆ X); set PY' := P.parts.filter (· ⊆ Y)
  have hcard_eq : #PX' = #PY' := card_parts_left_eq_right hdisj huniv hXY hPeq hdisj' hun'
    hsumX hsumY ((Nat.pow_le_pow_left hPbound 2).trans_lt hB2_lt)
  set k_raw : ℕ := #PX'; set m : ℕ := #(univ : Finset α) / #P.parts
  have hP_parts_eq : #P.parts = 2 * k_raw := by
    rw [hun', card_union_of_disjoint hdisj', ← hcard_eq, two_mul]
  have hk_raw_ge : 2 * k₀ ≤ k_raw := by
    have hle := Finpartition.card_mono hPP₀; rw [hP₀card, hP_parts_eq] at hle; omega
  have hm_ge_m₀ : m₀ ≤ m := by
    rw [Nat.le_div_iff_mul_le (by omega), show #(univ : Finset α) = 2 * #X by
      rw [← huniv, card_union_of_disjoint hdisj, hXY, two_mul], mul_comm m₀]
    exact (Nat.mul_le_mul_right m₀ hPbound).trans hBm₀_le
  have hm4 : 4 ≤ m := hm₀_4.trans hm_ge_m₀
  have hPX'_mem : ∀ A ∈ PX', A ∈ P.parts ∧ m ≤ #A := fun A hA ↦
    ⟨(mem_filter.1 hA).1, hPeq.average_le_card_part (mem_filter.1 hA).1⟩
  have hPY'_mem : ∀ B ∈ PY', B ∈ P.parts ∧ m ≤ #B := fun B hB ↦
    ⟨(mem_filter.1 hB).1, hPeq.average_le_card_part (mem_filter.1 hB).1⟩
  have hdisj_XY : ∀ A ∈ PX', ∀ B ∈ PY', Disjoint A B := fun A hA B hB ↦
    hdisj.mono (mem_filter.1 hA).2 (mem_filter.1 hB).2
  have hN_le : (#X : ℝ) ≤ (k_raw : ℝ) * ((m : ℝ) + 1) := by
    exact_mod_cast (hsumX ▸
      ((sum_le_sum fun A hA ↦ hPeq.card_part_le_average_add_one (hPX'_mem A hA).1).trans_eq
        (sum_const_nat fun _ _ ↦ rfl)))
  set BadX := PX'.filter fun A ↦
    δ₁ * (k_raw : ℝ) < (#(PY'.filter fun B ↦ ¬S.IsRegularPair ε' A B) : ℝ)
  set BadY := PY'.filter fun B ↦
    δ₁ * (k_raw : ℝ) < (#(PX'.filter fun A ↦ ¬S.IsRegularPair ε' A B) : ℝ)
  have hBadX_le :=
    card_bad_part_le S (by omega) hm4 hPX'_mem hPY'_mem hdisj_XY hN_le hδ₁_pos hε' hirr
  have hBadY_le : (#BadY : ℝ) ≤ δ₁ * (k_raw : ℝ) := by
    rw [show BadY = PY'.filter fun B ↦
        δ₁ * (k_raw : ℝ) < (#(PX'.filter fun A ↦ ¬S.IsRegularPair ε' B A) : ℝ) by
      ext B; simp only [BadY, mem_filter, PairColorSystem.isRegularPair_comm]]
    exact card_bad_part_le S (by omega) hm4 hPY'_mem hPX'_mem
      (fun B hB A hA ↦ (hdisj_XY A hA B hB).symm)
      (by rwa [← hXY]) hδ₁_pos hε' (by simpa [hXY] using hirr)
  set b_bad : ℕ := max #BadX #BadY
  have hb_bad_le : (b_bad : ℝ) ≤ δ₁ * (k_raw : ℝ) := by
    dsimp [b_bad]; rw [Nat.cast_max]; exact max_le hBadX_le hBadY_le
  have hb_bad_nat : 4 * b_bad ≤ k_raw := by
    exact_mod_cast (by nlinarith only [hb_bad_le, hδ₁_le, Nat.cast_nonneg (α := ℝ) k_raw] :
      (4 : ℝ) * (b_bad : ℝ) ≤ (k_raw : ℝ))
  set k : ℕ := k_raw - b_bad
  obtain ⟨GoodX, hGoodX_sub, hGoodX_card⟩ := exists_subset_card_eq (by
    rw [card_sdiff_of_subset (filter_subset _ _)]; exact Nat.sub_le_sub_left (le_max_left _ _) _ :
    k ≤ #(PX' \ BadX))
  obtain ⟨GoodY, hGoodY_sub, hGoodY_card⟩ := exists_subset_card_eq (by
    rw [card_sdiff_of_subset (filter_subset _ _), ← hcard_eq]
    exact Nat.sub_le_sub_left (le_max_right _ _) _ : k ≤ #(PY' \ BadY))
  let fX_eq := (GoodX.equivFinOfCardEq hGoodX_card).symm
  let fY_eq := (GoodY.equivFinOfCardEq hGoodY_card).symm
  let A_orig : Fin k → Finset α := fun i ↦ (fX_eq i).1
  let B_orig : Fin k → Finset α := fun j ↦ (fY_eq j).1
  have hA_mem (i) : A_orig i ∈ PX' ∧ A_orig i ∉ BadX := mem_sdiff.1 (hGoodX_sub (fX_eq i).2)
  have hB_mem (j) : B_orig j ∈ PY' ∧ B_orig j ∉ BadY := mem_sdiff.1 (hGoodY_sub (fY_eq j).2)
  have hk_raw_sub : ((#PX' - k : ℕ) : ℝ) ≤ δ₁ * (#PX' : ℝ) := by
    rwa [show #PX' - k = b_bad by dsimp [k, k_raw]; omega]
  refine ⟨k, by omega, by omega, hm4, hm_ge_m₀, hcard_eq, hPX'_mem, hPY'_mem, hsumX, hsumY,
    hN_le, hk_raw_sub, Nat.sub_le _ _, A_orig, B_orig,
    fun _ _ h ↦ fX_eq.injective (Subtype.ext h), fun _ _ h ↦ fY_eq.injective (Subtype.ext h),
    fun i ↦ ⟨(hA_mem i).1, fun hlt ↦ (hA_mem i).2 (mem_filter.2 ⟨(hA_mem i).1, hlt⟩)⟩,
    fun j ↦ ⟨(hB_mem j).1, fun hlt ↦ (hB_mem j).2 (by
      rw [mem_filter]
      exact ⟨(hB_mem j).1, by simpa only [PairColorSystem.isRegularPair_comm] using hlt⟩)⟩,
    fun _ _ hi ↦ P.disjoint (hPX'_mem _ (hA_mem _).1).1 (hPX'_mem _ (hA_mem _).1).1
      fun heq ↦ hi (fX_eq.injective (Subtype.ext heq)),
    fun _ _ hj ↦ P.disjoint (hPY'_mem _ (hB_mem _).1).1 (hPY'_mem _ (hB_mem _).1).1
      fun heq ↦ hj (fY_eq.injective (Subtype.ext heq))⟩

/-- **2-Colored Regularity Lemma — Bipartite Degree Form.** For every `ε > 0` and `k₀ > 0`,
there exists `M ≥ k₀` (`M > 0`) such that every `2`-edge-colored balanced bipartite graph `G[X, Y]`
on `2 * #X ≥ M` vertices and every `d ∈ [0, 1]` admit `k ∈ [k₀, M]`, balanced partitions
`X = X₀ ∪ ⋃ i, XPart i` and `Y = Y₀ ∪ ⋃ j, YPart j` into `k` equal parts of size `n > 0` plus
`#X₀ = #Y₀ ≤ ε * #X`, and disjoint color subgraphs `G'R ≤ C.labelGraph 0` and
`G'B ≤ C.labelGraph 1` (`G' := G'R ⊔ G'B ≤ G`) satisfying `(iv)` degree preservation up to
`(2 * d + ε) * #X` and `(v)` `ε`-uniformity and density `0` or `> d` for both `G'R` and `G'B`. -/
theorem exists_bipartite_twoColor_degree_regularity.{u} {ε : ℝ} (hε : 0 < ε)
    {k₀ : ℕ} (hk₀ : 0 < k₀) :
    ∃ M : ℕ, k₀ ≤ M ∧ 0 < M ∧
      ∀ {α : Type u} [Fintype α] [DecidableEq α] (X Y : Finset α),
        Disjoint X Y → X ∪ Y = Finset.univ → #X = #Y → M ≤ 2 * #X →
        ∀ (G : SimpleGraph α) [DecidableRel G.Adj], G.IsBipartiteWith X Y →
        ∀ (C : G.EdgeLabeling (Fin 2)) (d : ℝ), d ∈ Set.Icc (0 : ℝ) 1 →
        ∃ (k n : ℕ), k₀ ≤ k ∧ k ≤ M ∧ 0 < n ∧
        ∃ (X₀ : Finset α) (XPart : Fin k → Finset α)
          (Y₀ : Finset α) (YPart : Fin k → Finset α),
          X₀ ∪ Finset.univ.biUnion XPart = X ∧ Disjoint X₀ (Finset.univ.biUnion XPart) ∧
          Pairwise (fun i₁ i₂ ↦ Disjoint (XPart i₁) (XPart i₂)) ∧
          (∀ i : Fin k, #(XPart i) = n) ∧ (#X₀ : ℝ) ≤ ε * (#X : ℝ) ∧
          Y₀ ∪ Finset.univ.biUnion YPart = Y ∧ Disjoint Y₀ (Finset.univ.biUnion YPart) ∧
          Pairwise (fun j₁ j₂ ↦ Disjoint (YPart j₁) (YPart j₂)) ∧
          (∀ j : Fin k, #(YPart j) = n) ∧ (#Y₀ : ℝ) ≤ ε * (#Y : ℝ) ∧ #X₀ = #Y₀ ∧
          ∃ G'R G'B : SimpleGraph α,
            G'R ≤ C.labelGraph 0 ∧ G'B ≤ C.labelGraph 1 ∧ G'R ⊓ G'B = ⊥ ∧ G'R ⊔ G'B ≤ G ∧
            ∀ [DecidableRel G'R.Adj] [DecidableRel G'B.Adj] [DecidableRel (G'R ⊔ G'B).Adj],
              (∀ v : α, (G.degree v : ℝ) - (2 * d + ε) * (#X : ℝ) <
                ((G'R ⊔ G'B).degree v : ℝ)) ∧
              (∀ i j : Fin k, G'R.IsUniform ε (XPart i) (YPart j) ∧
                ((G'R.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
                  d < (G'R.edgeDensity (XPart i) (YPart j) : ℝ))) ∧
              (∀ i j : Fin k, G'B.IsUniform ε (XPart i) (YPart j) ∧
                ((G'B.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
                  d < (G'B.edgeDensity (XPart i) (YPart j) : ℝ))) := by
  refine ⟨bipartiteDegreeRegularityBound ε k₀, le_bipartiteDegreeRegularityBound ε k₀,
    bipartiteDegreeRegularityBound_pos ε hk₀, ?_⟩
  intro α _ _ X Y hdisj huniv hXY hM G _ hG C d hd; classical
  let ε₀ := min ε 1; let δ₁ := ε₀ / 4; let ε' := δ₁ ^ 2 / 8
  let L := 2 * k₀; let B := equitablePairColorRegularityBound ε' (4 * k₀)
  let m₀ := max 4 ⌈4 / ε₀⌉₊
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le_one : ε₀ ≤ 1 := min_le_right ε 1; have hε₀_le_ε : ε₀ ≤ ε := min_le_left ε 1
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le : ε' ≤ 1 / 128 := by dsimp [ε', δ₁]; nlinarith only [hε₀_pos, hε₀_le_one]
  have h2ε'_lt : 2 * ε' < ε := by dsimp [ε', δ₁]; nlinarith only [hε₀_pos, hε₀_le_one, hε₀_le_ε]
  have hloss : 4 * ε' + δ₁ < ε := by dsimp [ε', δ₁]; nlinarith only [hε₀_pos, hε₀_le_one, hε₀_le_ε]
  have hε'_bound : 3 * ε' ≤ ε₀ / 2 := by dsimp [ε', δ₁]; nlinarith only [hε₀_pos, hε₀_le_one]
  have hM_eq : bipartiteDegreeRegularityBound ε k₀ = max (4 * k₀) (max (B ^ 2 + 1) (B * m₀)) := rfl
  have h4k₀_le : 4 * k₀ ≤ 2 * #X := (le_max_left _ _).trans (hM_eq ▸ hM)
  have hB2_lt : B ^ 2 < 2 * #X :=
    Nat.lt_of_succ_le ((le_max_left _ _).trans ((le_max_right _ _).trans (hM_eq ▸ hM)))
  have hBm₀_le : B * m₀ ≤ 2 * #X := (le_max_right _ _).trans ((le_max_right _ _).trans (hM_eq ▸ hM))
  have hLX : L ≤ #X := by omega
  have hXpos : 0 < #X := (by omega : 0 < L).trans_le hLX
  obtain ⟨P₀, hP₀eq, hP₀card, hP₀sub⟩ :=
    exists_bipartite_seed_equipartition hdisj huniv hXY (by omega) hLX
  let S := G.bipartiteTwoColorPairColors C
  obtain ⟨P, hPP₀, hPeq, hPbound, hirr⟩ :=
    S.exists_refining_equipartition_sum_irregularPairs_le P₀ hP₀eq hε'_pos
  have hPbound' : #P.parts ≤ B := by
    have h4 : 2 * L = 4 * k₀ := by omega
    rwa [hP₀card, h4] at hPbound
  have hcard_alpha : Fintype.card α = 2 * #X := by
    rw [← card_univ, ← huniv, card_union_of_disjoint hdisj, hXY, two_mul]
  rw [hcard_alpha, Nat.cast_mul, Nat.cast_ofNat] at hirr
  obtain ⟨k, hk_ge_k₀, hk_le_B, hm4, hm_ge_m₀, hcard_eq, hPX'_mem, hPY'_mem, hsumX, hsumY, hN_le,
    hk_raw_sub, hk_le_PX', A_orig, B_orig, hA_inj, hB_inj, hA_mem, hB_mem, hA_disj, hB_disj⟩ :=
    regularity_good_parts_of_equipartition hdisj huniv hXY hPP₀ hPeq hk₀ (by omega) hP₀sub
      hPbound' hB2_lt hBm₀_le (le_max_left 4 _) S hδ₁_pos (by dsimp [δ₁]; linarith) rfl hirr
  set m : ℕ := #(univ : Finset α) / #P.parts
  have hk_le_M : k ≤ bipartiteDegreeRegularityBound ε k₀ := by
    rw [hM_eq]; exact hk_le_B.trans ((Nat.le_mul_of_pos_right B (by omega : 0 < m₀)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hm_ceil : 4 / ε₀ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right 4 _).trans hm_ge_m₀))
  set r : ℕ := ⌊3 * ε' * (m : ℝ)⌋₊; set n : ℕ := m - r
  have hr_le : (r : ℝ) ≤ 3 * ε' * (m : ℝ) := Nat.floor_le (by positivity)
  have h2r_lt : 2 * r + 1 ≤ m := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    exact_mod_cast (by nlinarith only [hr_le, hε'_le, this] : (2 : ℝ) * (r : ℝ) + 1 ≤ (m : ℝ))
  have hr_lt_m : r < m := by omega
  have hXside : ∀ i, ∃ X_i ⊆ A_orig i, #X_i = n ∧ ∀ (c : Fin 2) (u : α), u ∈ X_i →
      (#((C.labelGraph c).neighborFinset u ∩
        (Finset.univ.filter fun j ↦ S.IsRegularPair ε' (A_orig i) (B_orig j) ∧
          ((C.labelGraph c).edgeDensity (A_orig i) (B_orig j) : ℝ) ≤ d + ε').biUnion
          B_orig) : ℝ) ≤ (d + 2 * ε') * (#Y : ℝ) := fun i ↦
    exists_trimmed_good_part G C hdisj (mem_filter.1 (hA_mem i).1).2 (by omega)
      (hPX'_mem _ (hA_mem i).1).2 (hPeq.card_part_le_average_add_one (hPX'_mem _ (hA_mem i).1).1)
      B_orig (fun j ↦ (mem_filter.1 (hB_mem j).1).2) hB_disj hε'_pos
      (hε'_le.trans (by norm_num)) hd.1
  have hYside : ∀ j, ∃ Y_j ⊆ B_orig j, #Y_j = n ∧ ∀ (c : Fin 2) (w : α), w ∈ Y_j →
      (#((C.labelGraph c).neighborFinset w ∩
        (Finset.univ.filter fun i ↦ S.IsRegularPair ε' (B_orig j) (A_orig i) ∧
          ((C.labelGraph c).edgeDensity (B_orig j) (A_orig i) : ℝ) ≤ d + ε').biUnion
          A_orig) : ℝ) ≤ (d + 2 * ε') * (#X : ℝ) := fun j ↦
    exists_trimmed_good_part G C hdisj.symm (mem_filter.1 (hB_mem j).1).2 (by omega)
      (hPY'_mem _ (hB_mem j).1).2 (hPeq.card_part_le_average_add_one (hPY'_mem _ (hB_mem j).1).1)
      A_orig (fun i ↦ (mem_filter.1 (hA_mem i).1).2) hA_disj hε'_pos
      (hε'_le.trans (by norm_num)) hd.1
  choose XPart hXPart_sub hXPart_card hXPart_deg using hXside
  choose YPart hYPart_sub hYPart_card hYPart_deg using hYside
  let X₀ := X \ Finset.univ.biUnion XPart; let Y₀ := Y \ Finset.univ.biUnion YPart
  have hXPart_disj : Pairwise fun i₁ i₂ ↦ Disjoint (XPart i₁) (XPart i₂) :=
    fun _ _ h ↦ (hA_disj h).mono (hXPart_sub _) (hXPart_sub _)
  have hYPart_disj : Pairwise fun j₁ j₂ ↦ Disjoint (YPart j₁) (YPart j₂) :=
    fun _ _ h ↦ (hB_disj h).mono (hYPart_sub _) (hYPart_sub _)
  have hXbi_sub : Finset.univ.biUnion XPart ⊆ X :=
    biUnion_subset.2 fun i _ ↦ (hXPart_sub i).trans (mem_filter.1 (hA_mem i).1).2
  have hYbi_sub : Finset.univ.biUnion YPart ⊆ Y :=
    biUnion_subset.2 fun j _ ↦ (hYPart_sub j).trans (mem_filter.1 (hB_mem j).1).2
  have hX₀_card : #X₀ = #X - k * n := by
    rw [card_sdiff_of_subset hXbi_sub, card_biUnion (fun _ _ _ _ h ↦ hXPart_disj h)]
    simp [hXPart_card]
  have hY₀_card : #Y₀ = #Y - k * n := by
    rw [card_sdiff_of_subset hYbi_sub, card_biUnion (fun _ _ _ _ h ↦ hYPart_disj h)]
    simp [hYPart_card]
  have hX₀_eq_Y₀ : #X₀ = #Y₀ := by rw [hX₀_card, hY₀_card, hXY]
  have hX₀_le : (#X₀ : ℝ) ≤ ε * (#X : ℝ) := by
    have hk_eq : #(P.parts.filter (· ⊆ X)) - (#(P.parts.filter (· ⊆ X)) - k) = k :=
      Nat.sub_sub_self hk_le_PX'
    rw [hX₀_card, ← hk_eq]
    exact card_sdiff_remainder_le rfl (fun A hA ↦ (hPX'_mem A hA).2) hsumX hN_le
      (Nat.sub_le _ _) hr_lt_m.le hε₀_pos hε₀_le_ε hε'_pos.le hm_ceil hk_raw_sub hr_le rfl
      hε'_bound
  have hY₀_le : (#Y₀ : ℝ) ≤ ε * (#Y : ℝ) := by rw [← hX₀_eq_Y₀, ← hXY]; exact hX₀_le
  let keep (c : Fin 2) (i j : Fin k) : Prop :=
    S.IsRegularPair ε' (A_orig i) (B_orig j) ∧
      d + ε' < ((C.labelGraph c).edgeDensity (A_orig i) (B_orig j) : ℝ)
  let G'R := prunedColorGraph G C 0 XPart YPart (keep 0)
  let G'B := prunedColorGraph G C 1 XPart YPart (keep 1)
  have hG'R_le : G'R ≤ C.labelGraph 0 := fun _ _ h ↦ h.1
  have hG'B_le : G'B ≤ C.labelGraph 1 := fun _ _ h ↦ h.1
  refine ⟨k, n, hk_ge_k₀, hk_le_M, by omega, X₀, XPart, Y₀, YPart,
    sdiff_union_of_subset hXbi_sub, sdiff_disjoint, hXPart_disj, hXPart_card, hX₀_le,
    sdiff_union_of_subset hYbi_sub, sdiff_disjoint, hYPart_disj, hYPart_card, hY₀_le, hX₀_eq_Y₀,
    G'R, G'B, hG'R_le, hG'B_le, le_bot_iff.1 <| (inf_le_inf hG'R_le hG'B_le).trans_eq
      (EdgeLabeling.pairwise_disjoint_labelGraph (C := C) (by decide : (0 : Fin 2) ≠ 1)).eq_bot,
    sup_le (hG'R_le.trans C.labelGraph_le) (hG'B_le.trans C.labelGraph_le),
    fun {instR instB instSup} ↦ ?_⟩
  obtain rfl := Subsingleton.elim instR (Classical.decRel _)
  obtain rfl := Subsingleton.elim instB (Classical.decRel _)
  obtain rfl := Subsingleton.elim instSup (Classical.decRel _)
  have h2rR : (2 : ℝ) * (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2r_lt
  have hhalf (U A : Finset α) (hU : #U = n) (hA : A ∈ P.parts) : (1 / 2 : ℝ) * (#A : ℝ) ≤ #U := by
    have hmA : (#A : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hPeq.card_part_le_average_add_one hA
    have hnc : (n : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hr_lt_m.le
    rw [hU, hnc]; linarith only [hmA, h2rR]
  have hunif_c (c : Fin 2) (i j : Fin k) :=
    prunedColorGraph_uniform_and_density c hdisj hXbi_sub hYbi_sub hXPart_disj hYPart_disj
      hXPart_sub hYPart_sub (fun i' ↦ (mem_filter.1 (hA_mem i').1).2)
      (fun j' ↦ (mem_filter.1 (hB_mem j').1).2) hε h2ε'_lt (hε'_le.trans (by norm_num))
      (fun i' ↦ hhalf _ _ (hXPart_card i') (hPX'_mem _ (hA_mem i').1).1)
      (fun j' ↦ hhalf _ _ (hYPart_card j') (hPY'_mem _ (hB_mem j').1).1)
      (keep c) (fun _ _ h ↦ h) i j
  refine ⟨fun v ↦ ?_, hunif_c 0, hunif_c 1⟩
  rcases mem_union.1 (huniv.symm ▸ mem_univ v) with hvX | hvY
  · convert degree_sub_lt_of_pruned hXY.symm hXpos hdisj (sdiff_union_of_subset hXbi_sub)
      sdiff_disjoint hXbi_sub hYbi_sub hXPart_disj hYPart_card (Nat.sub_le _ _) hB_inj
      hYPart_sub (fun j ↦ (hB_mem j).1) (fun A hA ↦ (hPX'_mem A hA).2) hsumX rfl hε hd.1
      hδ₁_pos.le hloss hA_mem (fun i u hu c ↦ hXPart_deg i c u hu) keep (fun _ _ _ ↦ Iff.rfl)
      rfl v hvX
  · have hG'swap : G'R ⊔ G'B = prunedColorGraph G C 0 YPart XPart (fun j i ↦ keep 0 i j) ⊔
        prunedColorGraph G C 1 YPart XPart (fun j i ↦ keep 1 i j) := by
      congr 1 <;> exact prunedColorGraph_swap G C _ XPart YPart _
    rw [hXY]
    convert degree_sub_lt_of_pruned hXY (hXY ▸ hXpos) hdisj.symm (sdiff_union_of_subset hYbi_sub)
      sdiff_disjoint hYbi_sub hXbi_sub hYPart_disj hXPart_card (Nat.sub_le _ _) hA_inj
      hXPart_sub (fun i ↦ (hA_mem i).1) (fun B hB ↦ (hPY'_mem B hB).2) hsumY hcard_eq.symm
      hε hd.1 hδ₁_pos.le hloss hB_mem (fun j w hw c ↦ hYPart_deg j c w hw)
      (fun c j i ↦ keep c i j)
      (fun c j i ↦ by dsimp only [keep]; rw [PairColorSystem.isRegularPair_comm, edgeDensity_comm])
      hG'swap v hvY

end BipartiteDegreeRegularity

/-! ### Section 4: The Two-Colored `(ε, d)`-Reduced Bipartite Graph -/

section BipartiteReduced

/-- The two-colored `(ε, d)`-reduced bipartite graph on `Fin k ⊕ Fin k` associated to subgraphs
`G'R`, `G'B` and vertex parts `XPart`, `YPart`. -/
def bipartiteReducedGraph {α : Type*} {k : ℕ} (G'R G'B : SimpleGraph α)
    [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    (XPart YPart : Fin k → Finset α) (d : ℝ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj
    | .inl i, .inr j => d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) ∨
        d ≤ (G'B.edgeDensity (XPart i) (YPart j) : ℝ)
    | .inr j, .inl i => d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) ∨
        d ≤ (G'B.edgeDensity (XPart i) (YPart j) : ℝ)
    | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | i <;> rcases y with j | j <;> exact h⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Definitional expansion of `SimpleGraph.bipartiteReducedGraph`. -/
lemma bipartiteReducedGraph_def {α : Type*} {k : ℕ} (G'R G'B : SimpleGraph α)
    [DecidableRel G'R.Adj] [DecidableRel G'B.Adj] (XPart YPart : Fin k → Finset α) (d : ℝ) :
    (bipartiteReducedGraph G'R G'B XPart YPart d).Adj = fun x y ↦ match x, y with
      | .inl i, .inr j => d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) ∨
          d ≤ (G'B.edgeDensity (XPart i) (YPart j) : ℝ)
      | .inr j, .inl i => d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) ∨
          d ≤ (G'B.edgeDensity (XPart i) (YPart j) : ℝ)
      | _, _ => False := rfl

@[simp] theorem bipartiteReducedGraph_inl_inl {α : Type*} {k : ℕ} (G'R G'B : SimpleGraph α)
    [DecidableRel G'R.Adj] [DecidableRel G'B.Adj] (XPart YPart : Fin k → Finset α) (d : ℝ)
    (i₁ i₂ : Fin k) : ¬(bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inl i₁) (.inl i₂) := id

@[simp] theorem bipartiteReducedGraph_inr_inr {α : Type*} {k : ℕ} (G'R G'B : SimpleGraph α)
    [DecidableRel G'R.Adj] [DecidableRel G'B.Adj] (XPart YPart : Fin k → Finset α) (d : ℝ)
    (j₁ j₂ : Fin k) : ¬(bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inr j₁) (.inr j₂) := id

@[simp] theorem bipartiteReducedGraph_inl_inr {α : Type*} {k : ℕ} (G'R G'B : SimpleGraph α)
    [DecidableRel G'R.Adj] [DecidableRel G'B.Adj] (XPart YPart : Fin k → Finset α) (d : ℝ)
    (i j : Fin k) : (bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inl i) (.inr j) ↔
      d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) ∨
        d ≤ (G'B.edgeDensity (XPart i) (YPart j) : ℝ) := Iff.rfl

@[simp] theorem bipartiteReducedGraph_inr_inl {α : Type*} {k : ℕ} (G'R G'B : SimpleGraph α)
    [DecidableRel G'R.Adj] [DecidableRel G'B.Adj] (XPart YPart : Fin k → Finset α) (d : ℝ)
    (j i : Fin k) : (bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inr j) (.inl i) ↔
      d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) ∨
        d ≤ (G'B.edgeDensity (XPart i) (YPart j) : ℝ) := Iff.rfl

@[simp] theorem bipartiteReducedGraph_bot_bot {α : Type*} {k : ℕ} (XPart YPart : Fin k → Finset α)
    {d : ℝ} (hd : 0 < d) :
    bipartiteReducedGraph (⊥ : SimpleGraph α) (⊥ : SimpleGraph α) XPart YPart d = ⊥ := by
  ext x y; rcases x with i | i <;> rcases y with j | j <;>
    simp [edgeDensity_def, interedges_def, hd.not_ge]

/-- The canonical `2`-edge-coloring of `bipartiteReducedGraph`: color `0` when
`d ≤ G'R.edgeDensity (XPart i) (YPart j)`, and color `1` otherwise. -/
noncomputable def bipartiteReducedColoring {α : Type*} {k : ℕ} (G'R G'B : SimpleGraph α)
    [DecidableRel G'R.Adj] [DecidableRel G'B.Adj] (XPart YPart : Fin k → Finset α) (d : ℝ) :
    (bipartiteReducedGraph G'R G'B XPart YPart d).EdgeLabeling (Fin 2) := by
  classical
  exact EdgeLabeling.mk
    (fun x y _ ↦ match x, y with
      | .inl i, .inr j => if d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) then 0 else 1
      | .inr j, .inl i => if d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) then 0 else 1
      | _, _ => 0)
    (fun x y _ ↦ by cases x <;> cases y <;> rfl)

/-- Definitional expansion of `SimpleGraph.bipartiteReducedColoring` on adjacent vertices. -/
lemma bipartiteReducedColoring_def {α : Type*} {k : ℕ} (G'R G'B : SimpleGraph α)
    [DecidableRel G'R.Adj] [DecidableRel G'B.Adj] (XPart YPart : Fin k → Finset α) (d : ℝ)
    {x y : Fin k ⊕ Fin k} (h : (bipartiteReducedGraph G'R G'B XPart YPart d).Adj x y) :
    (bipartiteReducedColoring G'R G'B XPart YPart d).get x y h = by
      classical exact match x, y with
        | .inl i, .inr j => if d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) then 0 else 1
        | .inr j, .inl i => if d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) then 0 else 1
        | _, _ => 0 := by
  classical
  cases x <;> cases y <;> simp [bipartiteReducedColoring, EdgeLabeling.get_mk]

@[simp] theorem bipartiteReducedColoring_get_eq_zero_iff {α : Type*} {k : ℕ}
    (G'R G'B : SimpleGraph α) [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    (XPart YPart : Fin k → Finset α) (d : ℝ) {i j : Fin k}
    (h : (bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inl i) (.inr j)) :
    (bipartiteReducedColoring G'R G'B XPart YPart d).get (.inl i) (.inr j) h = 0 ↔
      d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) := by
  classical
  rw [bipartiteReducedColoring, EdgeLabeling.get_mk]; dsimp; split_ifs with hr <;> simp [hr]

@[simp] theorem bipartiteReducedColoring_get_eq_one_iff {α : Type*} {k : ℕ}
    (G'R G'B : SimpleGraph α) [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    (XPart YPart : Fin k → Finset α) (d : ℝ) {i j : Fin k}
    (h : (bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inl i) (.inr j)) :
    (bipartiteReducedColoring G'R G'B XPart YPart d).get (.inl i) (.inr j) h = 1 ↔
      ¬d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) := by
  classical
  rw [bipartiteReducedColoring, EdgeLabeling.get_mk]; dsimp; split_ifs with hr <;> simp [hr]

@[simp] theorem bipartiteReducedColoring_get_inr_inl_eq_zero_iff {α : Type*} {k : ℕ}
    (G'R G'B : SimpleGraph α) [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    (XPart YPart : Fin k → Finset α) (d : ℝ) {j i : Fin k}
    (h : (bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inr j) (.inl i)) :
    (bipartiteReducedColoring G'R G'B XPart YPart d).get (.inr j) (.inl i) h = 0 ↔
      d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) :=
  (EdgeLabeling.get_comm _ _ _).symm ▸
    bipartiteReducedColoring_get_eq_zero_iff G'R G'B XPart YPart d h.symm

@[simp] theorem bipartiteReducedColoring_get_inr_inl_eq_one_iff {α : Type*} {k : ℕ}
    (G'R G'B : SimpleGraph α) [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    (XPart YPart : Fin k → Finset α) (d : ℝ) {j i : Fin k}
    (h : (bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inr j) (.inl i)) :
    (bipartiteReducedColoring G'R G'B XPart YPart d).get (.inr j) (.inl i) h = 1 ↔
      ¬d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) :=
  (EdgeLabeling.get_comm _ _ _).symm ▸
    bipartiteReducedColoring_get_eq_one_iff G'R G'B XPart YPart d h.symm

/-- Red edges (`0`) of `bipartiteReducedColoring` have `G'R`-edge-density at least `d`. -/
theorem edgeDensity_ge_of_bipartiteReducedColoring_eq_zero {α : Type*} {k : ℕ}
    {G'R G'B : SimpleGraph α} [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    {XPart YPart : Fin k → Finset α} {d : ℝ} {i j : Fin k}
    (h : (bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inl i) (.inr j))
    (hc : (bipartiteReducedColoring G'R G'B XPart YPart d).get (.inl i) (.inr j) h = 0) :
    d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) :=
  (bipartiteReducedColoring_get_eq_zero_iff G'R G'B XPart YPart d h).1 hc

/-- Blue edges (`1`) of `bipartiteReducedColoring` have `G'B`-edge-density at least `d`. -/
theorem edgeDensity_ge_of_bipartiteReducedColoring_eq_one {α : Type*} {k : ℕ}
    {G'R G'B : SimpleGraph α} [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    {XPart YPart : Fin k → Finset α} {d : ℝ} {i j : Fin k}
    (h : (bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inl i) (.inr j))
    (hc : (bipartiteReducedColoring G'R G'B XPart YPart d).get (.inl i) (.inr j) h = 1) :
    d ≤ (G'B.edgeDensity (XPart i) (YPart j) : ℝ) :=
  ((bipartiteReducedGraph_inl_inr G'R G'B XPart YPart d i j).1 h).resolve_left
    ((bipartiteReducedColoring_get_eq_one_iff G'R G'B XPart YPart d h).1 hc)

/-- Red edges (`0`) of `bipartiteReducedColoring` (in `(.inr j, .inl i)` order) have
`G'R`-edge-density at least `d`. -/
theorem edgeDensity_ge_of_bipartiteReducedColoring_inr_inl_eq_zero {α : Type*} {k : ℕ}
    {G'R G'B : SimpleGraph α} [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    {XPart YPart : Fin k → Finset α} {d : ℝ} {j i : Fin k}
    (h : (bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inr j) (.inl i))
    (hc : (bipartiteReducedColoring G'R G'B XPart YPart d).get (.inr j) (.inl i) h = 0) :
    d ≤ (G'R.edgeDensity (XPart i) (YPart j) : ℝ) :=
  (bipartiteReducedColoring_get_inr_inl_eq_zero_iff G'R G'B XPart YPart d h).1 hc

/-- Blue edges (`1`) of `bipartiteReducedColoring` (in `(.inr j, .inl i)` order) have
`G'B`-edge-density at least `d`. -/
theorem edgeDensity_ge_of_bipartiteReducedColoring_inr_inl_eq_one {α : Type*} {k : ℕ}
    {G'R G'B : SimpleGraph α} [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    {XPart YPart : Fin k → Finset α} {d : ℝ} {j i : Fin k}
    (h : (bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inr j) (.inl i))
    (hc : (bipartiteReducedColoring G'R G'B XPart YPart d).get (.inr j) (.inl i) h = 1) :
    d ≤ (G'B.edgeDensity (XPart i) (YPart j) : ℝ) :=
  ((bipartiteReducedGraph_inr_inl G'R G'B XPart YPart d j i).1 h).resolve_left
    ((bipartiteReducedColoring_get_inr_inl_eq_one_iff G'R G'B XPart YPart d h).1 hc)

/-- `bipartiteReducedGraph` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem bipartiteReducedGraph_isBipartiteWith {α : Type*} {k : ℕ} (G'R G'B : SimpleGraph α)
    [DecidableRel G'R.Adj] [DecidableRel G'B.Adj] (XPart YPart : Fin k → Finset α) (d : ℝ) :
    (bipartiteReducedGraph G'R G'B XPart YPart d).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.2 fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ Sum.inl_ne_inr (hi.trans hj.symm)
  mem_of_adj := by
    rintro (i | i) (j | j) h
    exacts [False.elim h, Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, Or.inr ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, False.elim h]

/-- Under `(v)` and `0 < d`, `bipartiteReducedGraph` joins `.inl i` and `.inr j` iff at least
one of `G'R`, `G'B` has an edge between `XPart i` and `YPart j`. -/
theorem bipartiteReducedGraph_adj_iff_interedges_nonempty {α : Type*} {k : ℕ}
    {G'R G'B : SimpleGraph α} [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    {XPart YPart : Fin k → Finset α} {d : ℝ} (hd : 0 < d)
    (hvR : ∀ i j : Fin k, (G'R.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
      d < (G'R.edgeDensity (XPart i) (YPart j) : ℝ))
    (hvB : ∀ i j : Fin k, (G'B.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
      d < (G'B.edgeDensity (XPart i) (YPart j) : ℝ)) (i j : Fin k) :
    (bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inl i) (.inr j) ↔
      (G'R.interedges (XPart i) (YPart j)).Nonempty ∨
        (G'B.interedges (XPart i) (YPart j)).Nonempty := by
  rw [bipartiteReducedGraph_inl_inr]
  have aux (H : SimpleGraph α) [DecidableRel H.Adj]
      (hH : (H.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
        d < (H.edgeDensity (XPart i) (YPart j) : ℝ)) :
      d ≤ (H.edgeDensity (XPart i) (YPart j) : ℝ) ↔
        (H.interedges (XPart i) (YPart j)).Nonempty := by
    refine ⟨fun hle ↦ ?_, fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
    · have hpos : (0 : ℝ) < (H.edgeDensity (XPart i) (YPart j) : ℝ) := hd.trans_le hle
      by_contra hne
      rw [edgeDensity_def, not_nonempty_iff_eq_empty.1 hne, card_empty, Nat.cast_zero,
        zero_div, Rat.cast_zero] at hpos
      exact lt_irrefl 0 hpos
    · rw [H.mem_interedges_iff] at hxy
      have hpos : (0 : ℝ) < (H.edgeDensity (XPart i) (YPart j) : ℝ) := by
        rw [edgeDensity_def]; push_cast
        exact div_pos (Nat.cast_pos.2 (card_pos.2 ⟨(x, y), H.mem_interedges_iff.2 hxy⟩))
          (mul_pos (Nat.cast_pos.2 (card_pos.2 ⟨x, hxy.1⟩))
            (Nat.cast_pos.2 (card_pos.2 ⟨y, hxy.2.1⟩)))
      exact (hH.resolve_left hpos.ne').le
  exact or_congr (aux G'R (hvR i j)) (aux G'B (hvB i j))

private lemma degree_le_bipartiteReducedGraph_side {α : Type*} [Fintype α] [DecidableEq α]
    {k n : ℕ} (hn : 0 < n) {X Y Y₀ : Finset α} {XPart YPart : Fin k → Finset α}
    (hXcov : ∀ i, XPart i ⊆ X) (hYcov : Y₀ ∪ Finset.univ.biUnion YPart = Y)
    (hXcard : ∀ i, #(XPart i) = n) (hYcard : ∀ j, #(YPart j) = n)
    {G' : SimpleGraph α} [DecidableRel G'.Adj] (hG' : G'.IsBipartiteWith X Y)
    {Γ : SimpleGraph (Fin k ⊕ Fin k)} [DecidableRel Γ.Adj]
    (hadj_mem : ∀ {i j : Fin k} {u w : α}, u ∈ XPart i → w ∈ YPart j → G'.Adj u w →
      .inr j ∈ Γ.neighborFinset (.inl i))
    (i : Fin k) : ∃ u ∈ XPart i, G'.degree u ≤ #Y₀ + Γ.degree (.inl i) * n := by
  obtain ⟨u, hu⟩ := card_pos.1 (by rw [hXcard i]; exact hn)
  refine ⟨u, hu, ?_⟩
  let f : Fin k ⊕ Fin k → Finset α := fun | .inl _ => ∅ | .inr j => YPart j
  have hsub : G'.neighborFinset u ⊆ Y₀ ∪ (Γ.neighborFinset (.inl i)).biUnion f := by
    intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
    have hwY := hG'.mem_of_mem_adj (hXcov i hu) hw
    rw [Finset.mem_coe, ← hYcov, mem_union, mem_biUnion] at hwY
    rcases hwY with hw₀ | ⟨j, _, hwj⟩
    · exact mem_union_left _ hw₀
    · exact mem_union_right _ (mem_biUnion.2 ⟨.inr j, hadj_mem hu hwj hw, hwj⟩)
  calc G'.degree u = #(G'.neighborFinset u) := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    _ ≤ #(Y₀ ∪ (Γ.neighborFinset (.inl i)).biUnion f) := card_le_card hsub
    _ ≤ #Y₀ + #((Γ.neighborFinset (.inl i)).biUnion f) := card_union_le _ _
    _ ≤ #Y₀ + ∑ v ∈ Γ.neighborFinset (.inl i), #(f v) := Nat.add_le_add_left card_biUnion_le _
    _ ≤ #Y₀ + ∑ _v ∈ Γ.neighborFinset (.inl i), n := Nat.add_le_add_left (sum_le_sum fun v _ ↦ by
        cases v with | inl _ => simp [f] | inr j => exact (hYcard j).le) _
    _ = #Y₀ + Γ.degree (.inl i) * n := by
        rw [sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]

private lemma degree_le_bipartiteReducedGraph_degree {α : Type*} [Fintype α] [DecidableEq α]
    {k n : ℕ} (hn : 0 < n) {X Y X₀ Y₀ : Finset α} {XPart YPart : Fin k → Finset α}
    (hXcov : X₀ ∪ Finset.univ.biUnion XPart = X) (hYcov : Y₀ ∪ Finset.univ.biUnion YPart = Y)
    (hXcard : ∀ i, #(XPart i) = n) (hYcard : ∀ j, #(YPart j) = n)
    {G'R G'B : SimpleGraph α} [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    [DecidableRel (G'R ⊔ G'B).Adj] (hG' : (G'R ⊔ G'B).IsBipartiteWith X Y) {d : ℝ} (hd : 0 ≤ d)
    (hvR : ∀ i j : Fin k, (G'R.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
      d < (G'R.edgeDensity (XPart i) (YPart j) : ℝ))
    (hvB : ∀ i j : Fin k, (G'B.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
      d < (G'B.edgeDensity (XPart i) (YPart j) : ℝ))
    [DecidableRel (bipartiteReducedGraph G'R G'B XPart YPart d).Adj] (z : Fin k ⊕ Fin k) :
    (∃ u ∈ XPart (z.elim id id), z.isLeft ∧
      (G'R ⊔ G'B).degree u ≤ #Y₀ + (bipartiteReducedGraph G'R G'B XPart YPart d).degree z * n) ∨
    (∃ w ∈ YPart (z.elim id id), z.isRight ∧
      (G'R ⊔ G'B).degree w ≤ #X₀ + (bipartiteReducedGraph G'R G'B XPart YPart d).degree z * n) := by
  have hmem_adj {i j : Fin k} {u w : α} (hu : u ∈ XPart i) (hw : w ∈ YPart j)
      (hadj : (G'R ⊔ G'B).Adj u w) :
      (bipartiteReducedGraph G'R G'B XPart YPart d).Adj (.inl i) (.inr j) := by
    rw [bipartiteReducedGraph_inl_inr]
    rcases hd.eq_or_lt with rfl | hdpos
    · exact Or.inl (by exact_mod_cast G'R.edgeDensity_nonneg (XPart i) (YPart j))
    · rw [← bipartiteReducedGraph_inl_inr,
        bipartiteReducedGraph_adj_iff_interedges_nonempty hdpos hvR hvB]
      rcases (sup_adj (x := G'R) (y := G'B) (v := u) (w := w)).1 hadj with hR | hB
      · exact Or.inl ⟨(u, w), G'R.mem_interedges_iff.2 ⟨hu, hw, hR⟩⟩
      · exact Or.inr ⟨(u, w), G'B.mem_interedges_iff.2 ⟨hu, hw, hB⟩⟩
  rcases z with i | j
  · obtain ⟨u, hu, hdeg⟩ := degree_le_bipartiteReducedGraph_side hn (fun _ _ hx ↦ hXcov ▸
        mem_union_right _ (mem_biUnion.2 ⟨_, mem_univ _, hx⟩)) hYcov hXcard hYcard hG'
      (fun hu' hw' hadj' ↦ (SimpleGraph.mem_neighborFinset _ _ _).2 (hmem_adj hu' hw' hadj')) i
    exact Or.inl ⟨u, hu, rfl, hdeg⟩
  · let swapG := (bipartiteReducedGraph G'R G'B XPart YPart d).comap
      (Equiv.sumComm (Fin k) (Fin k)).toEmbedding
    have hswap_deg : swapG.degree (.inl j) =
        (bipartiteReducedGraph G'R G'B XPart YPart d).degree (.inr j) := by
      simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact card_bij (fun x _ ↦ Equiv.sumComm (Fin k) (Fin k) x)
        (fun _ hx ↦ by rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx)
        (fun _ _ _ _ h ↦ (Equiv.sumComm _ _).injective h) (fun y hy ↦
          ⟨(Equiv.sumComm (Fin k) (Fin k)).symm y,
            by rw [SimpleGraph.mem_neighborFinset] at hy ⊢; simpa [swapG] using hy, by simp⟩)
    obtain ⟨w, hw, hdeg⟩ := degree_le_bipartiteReducedGraph_side hn (fun _ _ hy ↦ hYcov ▸
        mem_union_right _ (mem_biUnion.2 ⟨_, mem_univ _, hy⟩)) hXcov hYcard hXcard
      hG'.symm (Γ := swapG) (fun hw' hu' hadj' ↦
        (SimpleGraph.mem_neighborFinset _ _ _).2 ((hmem_adj hu' hw' hadj'.symm).symm)) j
    exact Or.inr ⟨w, hw, rfl, by rwa [hswap_deg] at hdeg⟩

/-- **Minimum-degree transfer to the two-colored reduced bipartite graph.** -/
theorem minDegree_bipartiteReducedGraph_ge {α : Type*} [Fintype α] [DecidableEq α]
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {X Y X₀ Y₀ : Finset α} {XPart YPart : Fin k → Finset α}
    (hXcov : X₀ ∪ Finset.univ.biUnion XPart = X) (hYcov : Y₀ ∪ Finset.univ.biUnion YPart = Y)
    (hXcard : ∀ i, #(XPart i) = n) (hYcard : ∀ j, #(YPart j) = n)
    {G'R G'B : SimpleGraph α} [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    [DecidableRel (G'R ⊔ G'B).Adj] (hG' : (G'R ⊔ G'B).IsBipartiteWith X Y) {d : ℝ} (hd : 0 ≤ d)
    (hvR : ∀ i j : Fin k, (G'R.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
      d < (G'R.edgeDensity (XPart i) (YPart j) : ℝ))
    (hvB : ∀ i j : Fin k, (G'B.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
      d < (G'B.edgeDensity (XPart i) (YPart j) : ℝ))
    [DecidableRel (bipartiteReducedGraph G'R G'B XPart YPart d).Adj] :
    (G'R ⊔ G'B).minDegree ≤
      max #X₀ #Y₀ + (bipartiteReducedGraph G'R G'B XPart YPart d).minDegree * n := by
  have : Nonempty (Fin k ⊕ Fin k) := ⟨.inl ⟨0, hk⟩⟩
  obtain ⟨z, hz⟩ := (bipartiteReducedGraph G'R G'B XPart YPart d).exists_minimal_degree_vertex
  rcases degree_le_bipartiteReducedGraph_degree hn hXcov hYcov hXcard hYcard hG' hd hvR hvB z with
    ⟨u, -, -, hu⟩ | ⟨w, -, -, hw⟩
  exacts [((G'R ⊔ G'B).minDegree_le_degree u).trans
      ((hz ▸ hu).trans (Nat.add_le_add_right (le_max_right _ _) _)),
    ((G'R ⊔ G'B).minDegree_le_degree w).trans
      ((hz ▸ hw).trans (Nat.add_le_add_right (le_max_left _ _) _))]

/-- **Strict minimum-degree transfer from the degree-form regularity bound.** -/
theorem minDegree_bipartiteReducedGraph_gt_of_degree_sub_lt {α : Type*} [Fintype α] [DecidableEq α]
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {X Y X₀ Y₀ : Finset α} {XPart YPart : Fin k → Finset α}
    (hXcov : X₀ ∪ Finset.univ.biUnion XPart = X) (hYcov : Y₀ ∪ Finset.univ.biUnion YPart = Y)
    (hXcard : ∀ i, #(XPart i) = n) (hYcard : ∀ j, #(YPart j) = n)
    (hXeqY : #X = #Y) {ε d : ℝ} (hd : 0 ≤ d)
    (hX₀ : (#X₀ : ℝ) ≤ ε * (#X : ℝ)) (hY₀ : (#Y₀ : ℝ) ≤ ε * (#Y : ℝ))
    {G G'R G'B : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel G'R.Adj] [DecidableRel G'B.Adj]
    [DecidableRel (G'R ⊔ G'B).Adj] (hG' : (G'R ⊔ G'B).IsBipartiteWith X Y)
    (hdeg : ∀ v : α, (G.degree v : ℝ) - (2 * d + ε) * (#X : ℝ) < ((G'R ⊔ G'B).degree v : ℝ))
    (hvR : ∀ i j : Fin k, (G'R.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
      d < (G'R.edgeDensity (XPart i) (YPart j) : ℝ))
    (hvB : ∀ i j : Fin k, (G'B.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
      d < (G'B.edgeDensity (XPart i) (YPart j) : ℝ))
    [DecidableRel (bipartiteReducedGraph G'R G'B XPart YPart d).Adj] :
    ((G.minDegree : ℝ) - (2 * d + 2 * ε) * (#X : ℝ)) / (n : ℝ) <
      ((bipartiteReducedGraph G'R G'B XPart YPart d).minDegree : ℝ) := by
  have : Nonempty (Fin k ⊕ Fin k) := ⟨.inl ⟨0, hk⟩⟩
  obtain ⟨z, hz⟩ := (bipartiteReducedGraph G'R G'B XPart YPart d).exists_minimal_degree_vertex
  rw [div_lt_iff₀ (Nat.cast_pos.2 hn : (0 : ℝ) < n), hz]
  rcases degree_le_bipartiteReducedGraph_degree hn hXcov hYcov hXcard hYcard hG' hd hvR hvB z with
    ⟨u, -, -, hu⟩ | ⟨w, -, -, hw⟩
  · have h1 : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast G.minDegree_le_degree u
    linarith only [h1, hdeg u, (by exact_mod_cast hu : ((G'R ⊔ G'B).degree u : ℝ) ≤
        (#Y₀ : ℝ) + ((bipartiteReducedGraph G'R G'B XPart YPart d).degree z : ℝ) * (n : ℝ)),
      (by simpa [hXeqY] using hY₀ : (#Y₀ : ℝ) ≤ ε * (#X : ℝ))]
  · have h1 : (G.minDegree : ℝ) ≤ (G.degree w : ℝ) := by exact_mod_cast G.minDegree_le_degree w
    linarith only [h1, hdeg w, (by exact_mod_cast hw : ((G'R ⊔ G'B).degree w : ℝ) ≤
        (#X₀ : ℝ) + ((bipartiteReducedGraph G'R G'B XPart YPart d).degree z : ℝ) * (n : ℝ)), hX₀]

end BipartiteReduced

/-! ### Section 5: Base Cases and Sharpness Witnesses -/

section BaseCasesAndSharpness

private lemma exists_equipartition_trimmed {α : Type*} [DecidableEq α]
    (S : Finset α) {k : ℕ} (hk : 0 < k) (hkS : k ≤ #S) :
    ∃ (S₀ : Finset α) (SPart : Fin k → Finset α),
      S₀ ∪ Finset.univ.biUnion SPart = S ∧ Disjoint S₀ (Finset.univ.biUnion SPart) ∧
      Pairwise (fun i₁ i₂ ↦ Disjoint (SPart i₁) (SPart i₂)) ∧
      (∀ i : Fin k, #(SPart i) = #S / k) ∧ #S₀ = #S % k := by
  obtain ⟨P, hP, hPcard⟩ := Finpartition.exists_equipartition_card_eq S hk.ne' hkS
  let f := (P.parts.equivFinOfCardEq hPcard).symm
  have htrim (i : Fin k) : ∃ T ⊆ (f i).1, #T = #S / k :=
    exists_subset_card_eq (by have h := hP.average_le_card_part (f i).2; rwa [hPcard] at h)
  choose SPart hsub hcard using htrim
  have hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (SPart i₁) (SPart i₂) := fun i₁ i₂ hne ↦
    (P.disjoint (f i₁).2 (f i₂).2 fun h ↦ hne (f.injective (Subtype.ext h))).mono (hsub _) (hsub _)
  have hbi_sub : Finset.univ.biUnion SPart ⊆ S :=
    biUnion_subset.2 fun i _ ↦ (hsub i).trans (P.le (f i).2)
  refine ⟨S \ Finset.univ.biUnion SPart, SPart, sdiff_union_of_subset hbi_sub, sdiff_disjoint,
    hdisj, hcard, ?_⟩
  rw [card_sdiff_of_subset hbi_sub, card_biUnion (fun _ _ _ _ h ↦ hdisj h)]
  simp only [hcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have := Nat.div_add_mod #S k; omega

/-- **Constructive `d = 1` and `G = ⊥` base case of the bipartite degree-form regularity lemma.** -/
theorem exists_bipartite_twoColor_degree_regularity_base {ε : ℝ} (hε : 0 < ε)
    {k₀ : ℕ} (hk₀ : 0 < k₀) :
    ∃ M : ℕ, k₀ ≤ M ∧ 0 < M ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] (X Y : Finset α),
        Disjoint X Y → X ∪ Y = Finset.univ → #X = #Y → M ≤ 2 * #X →
        ∀ (G : SimpleGraph α) [DecidableRel G.Adj], G.IsBipartiteWith X Y →
        ∀ (C : G.EdgeLabeling (Fin 2)) (d : ℝ), d ∈ Set.Icc (0 : ℝ) 1 → (d = 1 ∨ G = ⊥) →
        ∃ (k n : ℕ), k₀ ≤ k ∧ k ≤ M ∧ 0 < n ∧
        ∃ (X₀ : Finset α) (XPart : Fin k → Finset α) (Y₀ : Finset α) (YPart : Fin k → Finset α),
          X₀ ∪ Finset.univ.biUnion XPart = X ∧ Disjoint X₀ (Finset.univ.biUnion XPart) ∧
          Pairwise (fun i₁ i₂ ↦ Disjoint (XPart i₁) (XPart i₂)) ∧
          (∀ i : Fin k, #(XPart i) = n) ∧ (#X₀ : ℝ) ≤ ε * (#X : ℝ) ∧
          Y₀ ∪ Finset.univ.biUnion YPart = Y ∧ Disjoint Y₀ (Finset.univ.biUnion YPart) ∧
          Pairwise (fun j₁ j₂ ↦ Disjoint (YPart j₁) (YPart j₂)) ∧
          (∀ j : Fin k, #(YPart j) = n) ∧ (#Y₀ : ℝ) ≤ ε * (#Y : ℝ) ∧ #X₀ = #Y₀ ∧
          ∃ G'R G'B : SimpleGraph α,
            G'R ≤ C.labelGraph 0 ∧ G'B ≤ C.labelGraph 1 ∧ G'R ⊓ G'B = ⊥ ∧ G'R ⊔ G'B ≤ G ∧
            ∀ [DecidableRel G'R.Adj] [DecidableRel G'B.Adj] [DecidableRel (G'R ⊔ G'B).Adj],
              (∀ v : α, (G.degree v : ℝ) - (2 * d + ε) * (#X : ℝ) <
                ((G'R ⊔ G'B).degree v : ℝ)) ∧
              (∀ i j : Fin k, G'R.IsUniform ε (XPart i) (YPart j) ∧
                ((G'R.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
                  d < (G'R.edgeDensity (XPart i) (YPart j) : ℝ))) ∧
              (∀ i j : Fin k, G'B.IsUniform ε (XPart i) (YPart j) ∧
                ((G'B.edgeDensity (XPart i) (YPart j) : ℝ) = 0 ∨
                  d < (G'B.edgeDensity (XPart i) (YPart j) : ℝ))) := by
  let M : ℕ := 2 * max k₀ ⌈(k₀ : ℝ) / ε⌉₊
  refine ⟨M, by omega, by omega, fun {α} _ _ X Y hdisj huniv hXY hM G _ hG C d hd hbase ↦ ?_⟩
  have hkX : k₀ ≤ #X := by omega
  have hceil : (k₀ : ℝ) ≤ ε * (#X : ℝ) := (div_le_iff₀' hε).1
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(k₀ : ℝ) / ε⌉₊ ≤ #X)))
  obtain ⟨X₀, XPart, hXcov, hX₀d, hXpd, hXcard, hX₀card⟩ := exists_equipartition_trimmed X hk₀ hkX
  obtain ⟨Y₀, YPart, hYcov, hY₀d, hYpd, hYcard, hY₀card⟩ :=
    exists_equipartition_trimmed Y hk₀ (hXY ▸ hkX)
  have hX₀_le : (#X₀ : ℝ) ≤ ε * (#X : ℝ) :=
    (by exact_mod_cast hX₀card ▸ (Nat.mod_lt #X hk₀).le : (#X₀ : ℝ) ≤ k₀).trans hceil
  refine ⟨k₀, #X / k₀, le_rfl, by omega, Nat.div_pos hkX hk₀, X₀, XPart, Y₀, YPart,
    hXcov, hX₀d, hXpd, hXcard, hX₀_le, hYcov, hY₀d, hYpd,
    fun j ↦ (hYcard j).trans (by rw [hXY]), by rw [hY₀card, ← hXY, ← hX₀card]; exact hX₀_le,
    by rw [hX₀card, hY₀card, hXY], ⊥, ⊥, bot_le, bot_le, by simp, by simp,
    fun {dR dB dS} ↦ ⟨fun v ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩⟩
  · have hXposR : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.2 (by omega)
    rw [show (((⊥ : SimpleGraph α) ⊔ (⊥ : SimpleGraph α)).degree v : ℝ) = 0 by simp]
    rcases hbase with rfl | rfl
    · have hdeg_le : G.degree v ≤ #X := by
        rcases mem_union.1 (huniv.symm ▸ mem_univ v) with hvX | hvY
        exacts [(SimpleGraph.isBipartiteWith_degree_le hG hvX).trans_eq hXY.symm,
          SimpleGraph.isBipartiteWith_degree_le' hG hvY]
      nlinarith only [(by exact_mod_cast hdeg_le : (G.degree v : ℝ) ≤ #X), hXposR, hε]
    · have h0 : ((⊥ : SimpleGraph α).degree v : ℝ) = 0 := by simp
      rw [h0, zero_sub]; exact neg_lt_zero.2 (mul_pos (by linarith only [hd.1, hε]) hXposR)
  all_goals exact ⟨fun s' _ t' _ _ _ ↦ by simp [edgeDensity_def, interedges_def, hε],
    Or.inl (by simp [edgeDensity_def, interedges_def])⟩

/-- **Sharpness witness for `SimpleGraph.IsUniform.card_bad_neighbors_lt`.** -/
theorem not_card_bad_neighbors_lt_of_not_isUniform :
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun u v ↦ (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 2 ∨ u = 3))
        symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩ }
    let _ : DecidableRel G.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))
    let U : Finset (Fin 4) := {0, 1}; let V : Finset (Fin 4) := {2, 3}; let ε : ℝ := 1 / 4
    U.Nonempty ∧ V.Nonempty ∧ ε * (#V : ℝ) ≤ (#V : ℝ) ∧
      ¬((#(U.filter fun u ↦ (#(G.neighborFinset u ∩ V) : ℝ) ≤
            ((G.edgeDensity U V : ℝ) - ε) * (#V : ℝ)) : ℝ) < ε * (#U : ℝ)) ∧
      ¬G.IsUniform ε U V := by
  intro G _ U V ε
  have hdens : (G.edgeDensity U V : ℝ) = 1 / 2 := by
    rw [edgeDensity_def]; push_cast
    rw [show (#(G.interedges U V) : ℝ) = 2 by exact_mod_cast (by decide : #(G.interedges U V) = 2),
      show (#U : ℝ) * (#V : ℝ) = 4 by norm_num [U, V]]; norm_num
  have h0 : ¬((#(G.neighborFinset 0 ∩ V) : ℝ) ≤ ((G.edgeDensity U V : ℝ) - ε) * (#V : ℝ)) := by
    rw [hdens, show (#V : ℝ) = 2 by norm_num [V], show (#(G.neighborFinset 0 ∩ V) : ℝ) = 2 by
      exact_mod_cast (by decide : #(G.neighborFinset 0 ∩ V) = 2)]; norm_num [ε]
  have h1 : (#(G.neighborFinset 1 ∩ V) : ℝ) ≤ ((G.edgeDensity U V : ℝ) - ε) * (#V : ℝ) := by
    rw [hdens, show (#V : ℝ) = 2 by norm_num [V], show (#(G.neighborFinset 1 ∩ V) : ℝ) = 0 by
      exact_mod_cast (by decide : #(G.neighborFinset 1 ∩ V) = 0)]; norm_num [ε]
  have hfail : ¬((#(U.filter fun u ↦ (#(G.neighborFinset u ∩ V) : ℝ) ≤
      ((G.edgeDensity U V : ℝ) - ε) * (#V : ℝ)) : ℝ) < ε * (#U : ℝ)) := by
    rw [show U.filter (fun u ↦ (#(G.neighborFinset u ∩ V) : ℝ) ≤
      ((G.edgeDensity U V : ℝ) - ε) * (#V : ℝ)) = {1} by ext u; fin_cases u <;> simp [U, h0, h1],
      card_singleton, show (#U : ℝ) = 2 by norm_num [U]]; norm_num [ε]
  exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by norm_num [V, ε], hfail, fun hunif ↦
    hfail (hunif.card_bad_neighbors_lt ⟨0, by decide⟩ ⟨2, by decide⟩ Subset.rfl
      (by norm_num [V, ε]))⟩

/-- **Non-vacuity witness for the two-colored reduced bipartite graph.** -/
theorem bipartiteReducedGraph_nontrivial_witness :
    let G := completeBipartiteGraph (Fin 2) (Fin 2)
    let C : G.EdgeLabeling (Fin 2) := EdgeLabeling.mk
      (fun x y _ ↦ match x, y with
        | .inl i, .inr j => if i = j then 0 else 1
        | .inr j, .inl i => if i = j then 0 else 1
        | _, _ => 0)
      (fun x y _ ↦ by rcases x with i | i <;> rcases y with j | j <;> simp)
    let G'R := C.labelGraph 0; let G'B := C.labelGraph 1
    let _ : DecidableRel G'R.Adj := Classical.decRel _
    let _ : DecidableRel G'B.Adj := Classical.decRel _
    let XPart : Fin 2 → Finset (Fin 2 ⊕ Fin 2) := fun i ↦ {.inl i}
    let YPart : Fin 2 → Finset (Fin 2 ⊕ Fin 2) := fun j ↦ {.inr j}
    let Γ := bipartiteReducedGraph G'R G'B XPart YPart (1 / 2)
    let _ : DecidableRel Γ.Adj := Classical.decRel _
    Γ ≠ ⊥ ∧
      (∃ h0 : Γ.Adj (.inl 0) (.inr 0),
        (bipartiteReducedColoring G'R G'B XPart YPart (1 / 2)).get (.inl 0) (.inr 0) h0 = 0) ∧
      (∃ h1 : Γ.Adj (.inl 0) (.inr 1),
        (bipartiteReducedColoring G'R G'B XPart YPart (1 / 2)).get (.inl 0) (.inr 1) h1 = 1) ∧
      Γ.minDegree = 2 := by
  intro G C G'R G'B _ _ XPart YPart Γ _
  have hAdj_R (i j : Fin 2) : G'R.Adj (.inl i) (.inr j) ↔ i = j := by
    rw [EdgeLabeling.labelGraph_adj]; refine ⟨fun ⟨h, hc⟩ ↦ ?_, fun heq ↦ ⟨by simp [G], ?_⟩⟩
    · change C.get (.inl i) (.inr j) h = 0 at hc; rw [EdgeLabeling.get_mk] at hc; simpa using hc
    · subst heq; change C.get (.inl i) (.inr i) _ = 0; rw [EdgeLabeling.get_mk]; simp
  have hAdj_B (i j : Fin 2) : G'B.Adj (.inl i) (.inr j) ↔ i ≠ j := by
    rw [EdgeLabeling.labelGraph_adj]; refine ⟨fun ⟨h, hc⟩ ↦ ?_, fun hne ↦ ⟨by simp [G], ?_⟩⟩
    · change C.get (.inl i) (.inr j) h = 1 at hc; rw [EdgeLabeling.get_mk] at hc; simpa using hc
    · change C.get (.inl i) (.inr j) _ = 1; rw [EdgeLabeling.get_mk]; simp [hne]
  have hd_singleton (H : SimpleGraph (Fin 2 ⊕ Fin 2)) [DecidableRel H.Adj] (i j : Fin 2) :
      (H.edgeDensity (XPart i) (YPart j) : ℝ) = if H.Adj (.inl i) (.inr j) then 1 else 0 := by
    by_cases hadj : H.Adj (.inl i) (.inr j)
    · have hinter : H.interedges (XPart i) (YPart j) = {(.inl i, .inr j)} := by
        ext ⟨u, v⟩; simp only [mem_interedges_iff, XPart, YPart, mem_singleton]
        exact ⟨fun ⟨rfl, rfl, _⟩ ↦ rfl,
          fun heq ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨rfl, rfl, hadj⟩⟩
      simp [edgeDensity_def, hinter, XPart, YPart, hadj]
    · have hinter : H.interedges (XPart i) (YPart j) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; rintro ⟨u, v⟩ huv; rw [mem_interedges_iff] at huv
        simp only [XPart, YPart, mem_singleton] at huv; exact hadj (huv.1 ▸ huv.2.1 ▸ huv.2.2)
      simp [edgeDensity_def, hinter, hadj]
  have hAdjΓ (i j : Fin 2) : Γ.Adj (.inl i) (.inr j) := by
    dsimp [Γ]; rw [bipartiteReducedGraph_inl_inr]; by_cases h : i = j
    · exact Or.inl (by rw [hd_singleton]; simp [(hAdj_R i j).2 h]; norm_num)
    · exact Or.inr (by rw [hd_singleton G'B]; simp [(hAdj_B i j).2 h]; norm_num)
  refine ⟨fun h ↦ by have := hAdjΓ 0 0; rw [h] at this; exact this,
    ⟨hAdjΓ 0 0, (bipartiteReducedColoring_get_eq_zero_iff G'R G'B XPart YPart (1 / 2)
      (hAdjΓ 0 0)).2 (by rw [hd_singleton]; simp [(hAdj_R 0 0).2 rfl]; norm_num)⟩,
    ⟨hAdjΓ 0 1, (bipartiteReducedColoring_get_eq_one_iff G'R G'B XPart YPart (1 / 2)
      (hAdjΓ 0 1)).2 (by rw [hd_singleton]; simp [mt (hAdj_R 0 1).1 (by decide)])⟩, ?_⟩
  have hns (z : Fin 2 ⊕ Fin 2) : Γ.neighborFinset z = match z with
      | .inl _ => {.inr 0, .inr 1} | .inr _ => {.inl 0, .inl 1} := by
    ext w; rw [SimpleGraph.mem_neighborFinset]
    rcases z with i | i <;> rcases w with a | b <;> dsimp <;> simp only [mem_insert, mem_singleton]
    exacts [⟨fun h ↦ (bipartiteReducedGraph_inl_inl G'R G'B XPart YPart (1 / 2) i a h).elim,
        fun h ↦ by cases h <;> simp at *⟩,
      ⟨fun _ ↦ by fin_cases b <;> simp, fun _ ↦ hAdjΓ i b⟩,
      ⟨fun _ ↦ by fin_cases a <;> simp, fun _ ↦ (hAdjΓ a i).symm⟩,
      ⟨fun h ↦ (bipartiteReducedGraph_inr_inr G'R G'B XPart YPart (1 / 2) i b h).elim,
        fun h ↦ by cases h <;> simp at *⟩]
  have hdeg_all (z : Fin 2 ⊕ Fin 2) : Γ.degree z = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hns z]; rcases z with _ | _ <;> simp
  exact le_antisymm ((Γ.minDegree_le_degree (.inl 0)).trans_eq (hdeg_all (.inl 0)))
    (Γ.le_minDegree_of_forall_le_degree 2 fun z ↦ (hdeg_all z).ge)
end BaseCasesAndSharpness
end SimpleGraph
