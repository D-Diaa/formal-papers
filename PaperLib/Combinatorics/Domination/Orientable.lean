module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Domination
public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber

import Mathlib.Tactic.FinCases

/-!
# Orientable Domination Number of Simple Graphs

This module develops the orientable domination number $\mathrm{DOM}(G)$ of a simple graph $G$,
introduced by Chartrand, VanderJagt, and Yue (1996) and studied further by Caro and Henning
(2012), defined as the maximum (extended) out-domination number over all orientations $D$ of $G$:

1. **Definition and basic API**: `SimpleGraph.eorientableDominationNumber` (`ℕ∞`-valued,
   universe-polymorphic without finiteness data) and `SimpleGraph.orientableDominationNumber`
   (`ℕ`-valued), attainment of the maximum on finite vertex types, isomorphism invariance,
   cardinality bounds, empty/subsingleton/edgeless evaluations, and disjoint-union (`⊕g` and
   `sigmaGraph`) additivity.
2. **Induced-subgraph, spanning-subgraph, and covering monotonicity** (Caro–Henning 2012,
   Observations 3–4 and Lemma 3):
   - `SimpleGraph.Embedding.orientableDominationNumber_le` and
     `SimpleGraph.orientableDominationNumber_induce_le`: induced subgraph lower monotonicity;
   - `SimpleGraph.orientableDominationNumber_anti`: spanning subgraph antitonicity;
   - `SimpleGraph.orientableDominationNumber_le_sum_induce`: subadditivity over finite vertex
     covers.
3. **Independence, matching, and bipartite bounds** (Caro–Henning 2012, Theorems 2(a) and 4(a)):
   - `SimpleGraph.indepNum_le_orientableDominationNumber`: $\alpha(G) \le \mathrm{DOM}(G)$;
   - `SimpleGraph.orientableDominationNumber_le_card_sub_matchingNumber`:
     $\mathrm{DOM}(G) \le |V(G)| - \nu(G)$;
   - `SimpleGraph.IsBipartite.orientableDominationNumber_eq_indepNum`: $\mathrm{DOM}(G) = \alpha(G)$
     for every finite bipartite graph $G$ via König's theorem.
4. **Concrete witnesses**: exact evaluations $\mathrm{DOM}(K_2) = 1$ and $\mathrm{DOM}(K_3) = 2$,
   separating non-bipartite graphs from the independence lower bound $\alpha(K_3) = 1 < 2$.

## Main declarations

- `SimpleGraph.eorientableDominationNumber`, `SimpleGraph.orientableDominationNumber`
- `SimpleGraph.exists_isOrientationOf_outDominationNumber_eq`,
  `SimpleGraph.outDominationNumber_le_orientableDominationNumber`,
  `SimpleGraph.orientableDominationNumber_le_iff`
- `SimpleGraph.Iso.orientableDominationNumber_eq`,
  `SimpleGraph.orientableDominationNumber_bot`,
  `SimpleGraph.orientableDominationNumber_sum`,
  `SimpleGraph.orientableDominationNumber_sigmaGraph`
- `SimpleGraph.Embedding.orientableDominationNumber_le`,
  `SimpleGraph.orientableDominationNumber_induce_le`,
  `SimpleGraph.orientableDominationNumber_anti`,
  `SimpleGraph.orientableDominationNumber_le_sum_induce`
- `SimpleGraph.indepNum_le_orientableDominationNumber`,
  `SimpleGraph.orientableDominationNumber_le_card_sub_matchingNumber`,
  `SimpleGraph.indepNum_add_vertexCoverNum_eq_card`,
  `SimpleGraph.IsBipartite.orientableDominationNumber_eq_indepNum`
- `SimpleGraph.orientableDominationNumber_top_fin_two`,
  `SimpleGraph.orientableDominationNumber_top_fin_three`
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Definition and Basic API -/

section Basic

variable {V W : Type*}

/-- The extended (`ℕ∞`-valued) orientable domination number of a simple graph `G`: the supremum
of the extended out-domination numbers `D.edominationNumber` over all orientations `D` of `G`. -/
noncomputable def eorientableDominationNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (D : Digraph V) (_ : D.IsOrientationOf G), D.edominationNumber

/-- Definitional unfolding of `SimpleGraph.eorientableDominationNumber`. -/
lemma eorientableDominationNumber_def (G : SimpleGraph V) :
    G.eorientableDominationNumber =
      ⨆ (D : Digraph V) (_ : D.IsOrientationOf G), D.edominationNumber :=
  rfl

/-- The `ℕ`-valued orientable domination number $\mathrm{DOM}(G)$ of a simple graph `G`,
defined as `G.eorientableDominationNumber.toNat` (Chartrand–VanderJagt–Yue, 1996). -/
noncomputable def orientableDominationNumber (G : SimpleGraph V) : ℕ :=
  G.eorientableDominationNumber.toNat

/-- Definitional unfolding of `SimpleGraph.orientableDominationNumber`. -/
lemma orientableDominationNumber_def (G : SimpleGraph V) :
    G.orientableDominationNumber = G.eorientableDominationNumber.toNat :=
  rfl

/-- Characterization of upper bounds on `eorientableDominationNumber`. -/
theorem eorientableDominationNumber_le_iff {G : SimpleGraph V} {k : ℕ∞} :
    G.eorientableDominationNumber ≤ k ↔
      ∀ D : Digraph V, D.IsOrientationOf G → D.edominationNumber ≤ k := by
  simp [eorientableDominationNumber]

/-- For every orientation `D` of `G`, `D.edominationNumber ≤ G.eorientableDominationNumber`. -/
theorem edominationNumber_le_eorientableDominationNumber {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) : D.edominationNumber ≤ G.eorientableDominationNumber :=
  le_iSup₂ (f := fun (D : Digraph V) (_ : D.IsOrientationOf G) ↦ D.edominationNumber) D hD

/-- On a finite vertex type, `G.eorientableDominationNumber` is bounded above by `Nat.card V`. -/
theorem eorientableDominationNumber_le_card [Finite V] (G : SimpleGraph V) :
    G.eorientableDominationNumber ≤ Nat.card V :=
  eorientableDominationNumber_le_iff.mpr fun D _ ↦ by
    rw [← D.natCast_outDominationNumber_eq_edominationNumber, Nat.cast_le]
    exact D.outDominationNumber_le_card

/-- On a finite vertex type, `G.eorientableDominationNumber ≠ ⊤`. -/
theorem eorientableDominationNumber_ne_top [Finite V] (G : SimpleGraph V) :
    G.eorientableDominationNumber ≠ ⊤ :=
  ((eorientableDominationNumber_le_card G).trans_lt (ENat.natCast_lt_top _)).ne

/-- Cast identity connecting `orientableDominationNumber` and `eorientableDominationNumber` on
finite vertex types. -/
theorem natCast_orientableDominationNumber_eq [Finite V] (G : SimpleGraph V) :
    (G.orientableDominationNumber : ℕ∞) = G.eorientableDominationNumber :=
  ENat.natCast_toNat (eorientableDominationNumber_ne_top G)

/-- For every orientation `D` of a finite simple graph `G`,
`D.outDominationNumber ≤ G.orientableDominationNumber`. -/
theorem outDominationNumber_le_orientableDominationNumber [Finite V] {G : SimpleGraph V}
    {D : Digraph V} (hD : D.IsOrientationOf G) :
    D.outDominationNumber ≤ G.orientableDominationNumber := by
  rw [← Nat.cast_le (α := ℕ∞), D.natCast_outDominationNumber_eq_edominationNumber,
    natCast_orientableDominationNumber_eq]
  exact edominationNumber_le_eorientableDominationNumber hD

/-- Upper-bound characterization of `orientableDominationNumber` on finite vertex types. -/
theorem orientableDominationNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.orientableDominationNumber ≤ k ↔
      ∀ D : Digraph V, D.IsOrientationOf G → D.outDominationNumber ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_orientableDominationNumber_eq,
    eorientableDominationNumber_le_iff]
  refine forall₂_congr fun D _ ↦ ?_
  rw [← D.natCast_outDominationNumber_eq_edominationNumber, Nat.cast_le]

/-- Every finite simple graph `G` admits an orientation `D` achieving
`D.outDominationNumber = G.orientableDominationNumber`. -/
theorem exists_isOrientationOf_outDominationNumber_eq [Finite V] (G : SimpleGraph V) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧
      D.outDominationNumber = G.orientableDominationNumber := by
  classical
  have hne : {n : ℕ | ∃ D : Digraph V, D.IsOrientationOf G ∧ D.outDominationNumber = n}.Nonempty :=
    let ⟨D, hD⟩ := G.exists_isOrientationOf
    ⟨D.outDominationNumber, D, hD, rfl⟩
  have hbdd : BddAbove {n : ℕ | ∃ D : Digraph V, D.IsOrientationOf G ∧ D.outDominationNumber = n} :=
    ⟨Nat.card V, by rintro _ ⟨D, -, rfl⟩; exact D.outDominationNumber_le_card⟩
  obtain ⟨D, hD, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨D, hD, le_antisymm (outDominationNumber_le_orientableDominationNumber hD) ?_⟩
  rw [hcard]
  exact orientableDominationNumber_le_iff.mpr fun D' hD' ↦ le_csSup hbdd ⟨D', hD', rfl⟩

/-- On a finite vertex type, `G.orientableDominationNumber ≤ Nat.card V`. -/
theorem orientableDominationNumber_le_card [Finite V] (G : SimpleGraph V) :
    G.orientableDominationNumber ≤ Nat.card V :=
  orientableDominationNumber_le_iff.mpr fun D _ ↦ D.outDominationNumber_le_card

/-- On a finite vertex type, `G.orientableDominationNumber = 0` if and only if `V` is empty. -/
theorem orientableDominationNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.orientableDominationNumber = 0 ↔ IsEmpty V := by
  constructor
  · intro h
    obtain ⟨D, hD⟩ := G.exists_isOrientationOf
    have h0 : D.outDominationNumber = 0 :=
      Nat.eq_zero_of_le_zero ((outDominationNumber_le_orientableDominationNumber hD).trans_eq h)
    exact (D.outDominationNumber_eq_zero_iff).mp h0
  · intro hV
    exact Nat.eq_zero_of_le_zero <|
      (orientableDominationNumber_le_card G).trans_eq (Nat.card_eq_zero.mpr (Or.inl hV))

/-- Every finite simple graph on a nonempty vertex type has `1 ≤ G.orientableDominationNumber`. -/
theorem one_le_orientableDominationNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.orientableDominationNumber := by
  by_contra h
  have h0 : G.orientableDominationNumber = 0 := by omega
  exact ((orientableDominationNumber_eq_zero_iff G).mp h0).false (Classical.arbitrary V)

/-- Transporting an orientation along a simple-graph isomorphism produces an orientation of the
target graph. -/
private def isoMapDigraph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Digraph V) : Digraph W where
  Adj u v := D.Adj (e.symm u) (e.symm v)

private def isoMapDigraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Digraph V) : D.Iso (isoMapDigraph e D) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    change D.Adj (e.symm (e a)) (e.symm (e b)) ↔ D.Adj a b
    simp

private lemma isOrientationOf_isoMapDigraph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {D : Digraph V} (hD : D.IsOrientationOf G) : (isoMapDigraph e D).IsOrientationOf H := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨fun u v huv hvu ↦ hD.isOriented huv hvu, ?_⟩
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, isoMapDigraph, ne_eq]
  rw [← e.symm.map_adj_iff]
  have hinc := congrArg (fun K : SimpleGraph V ↦ K.Adj (e.symm u) (e.symm v))
    hD.toSimpleGraphInclusive_eq
  simpa [Digraph.toSimpleGraphInclusive, fromRel_adj, e.symm.injective.ne_iff] using hinc

private lemma iso_orientableDominationNumber_le [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.orientableDominationNumber ≤ H.orientableDominationNumber := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isOrientationOf_outDominationNumber_eq
  rw [← hcard, (isoMapDigraphIso e D).outDominationNumber_eq]
  exact outDominationNumber_le_orientableDominationNumber (isOrientationOf_isoMapDigraph e hD)

/-- Graph isomorphisms preserve `orientableDominationNumber`. -/
theorem Iso.orientableDominationNumber_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.orientableDominationNumber = H.orientableDominationNumber :=
  le_antisymm (iso_orientableDominationNumber_le e) (iso_orientableDominationNumber_le e.symm)

/-- The orientable domination number of the edgeless graph `⊥` on a finite type `V` is
`Nat.card V`. -/
@[simp]
theorem orientableDominationNumber_bot [Finite V] :
    (⊥ : SimpleGraph V).orientableDominationNumber = Nat.card V := by
  refine le_antisymm (orientableDominationNumber_le_card ⊥) ?_
  have hbot : (⊥ : Digraph V).IsOrientationOf (⊥ : SimpleGraph V) := by
    rw [Digraph.isOrientationOf_iff]
    refine ⟨Digraph.isOriented_bot, ?_⟩
    ext u v
    simp [Digraph.toSimpleGraphInclusive]
  have hdom : (⊥ : Digraph V).outDominationNumber = Nat.card V := by
    obtain ⟨S, hS, hc⟩ := (⊥ : Digraph V).exists_isDominatingSet_ncard_eq_outDominationNumber
    have hSuniv : S = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      by_contra hv
      obtain ⟨_, -, hadj⟩ := hS v hv
      exact hadj
    rw [← hc, hSuniv, Set.ncard_univ]
  rw [← hdom]
  exact outDominationNumber_le_orientableDominationNumber hbot

/-- On a finite subsingleton type, `G.orientableDominationNumber = Nat.card V`. -/
theorem orientableDominationNumber_of_subsingleton [Finite V] [Subsingleton V]
    (G : SimpleGraph V) : G.orientableDominationNumber = Nat.card V := by
  have hG : G = ⊥ := by
    ext u v
    simp only [bot_adj, iff_false]
    exact fun h ↦ h.ne (Subsingleton.elim u v)
  rw [hG, orientableDominationNumber_bot]

end Basic

/-! ### 2. Induced-Subgraph, Spanning-Subgraph, and Covering Monotonicity -/

section Monotonicity

variable {V W : Type*}

/-- **Caro–Henning (2012), Observation 3 (induced-subgraph form)**: if `S` is a vertex subset of a
finite graph `G`, then `DOM(G[S]) ≤ DOM(G)`. -/
theorem orientableDominationNumber_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).orientableDominationNumber ≤ G.orientableDominationNumber := by
  classical
  obtain ⟨D_S, hD_S, hcard⟩ := (G.induce S).exists_isOrientationOf_outDominationNumber_eq
  obtain ⟨D_G, hD_G⟩ := G.exists_isOrientationOf
  let D : Digraph V :=
    { Adj := fun u v ↦
        if hu : u ∈ S then
          if hv : v ∈ S then D_S.Adj ⟨u, hu⟩ ⟨v, hv⟩ else G.Adj u v
        else
          if _ : v ∈ S then False else D_G.Adj u v }
  have hD : D.IsOrientationOf G := by
    rw [Digraph.isOrientationOf_iff]
    refine ⟨?_, ?_⟩
    · intro u v huv hvu
      dsimp only [D] at huv hvu
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · simp only [hu, hv, ↓reduceDIte] at huv hvu
        exact hD_S.isOriented huv hvu
      · simp only [hu, hv, ↓reduceDIte] at hvu
      · simp only [hu, hv, ↓reduceDIte] at huv
      · simp only [hu, hv, ↓reduceDIte] at huv hvu
        exact hD_G.isOriented huv hvu
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, ne_eq]
      dsimp only [D]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · simp only [hu, hv, ↓reduceDIte]
        have hinc := congrArg (fun H : SimpleGraph S ↦ H.Adj ⟨u, hu⟩ ⟨v, hv⟩)
          hD_S.toSimpleGraphInclusive_eq
        simpa [Digraph.toSimpleGraphInclusive, fromRel_adj, Subtype.mk.injEq] using hinc
      · simp only [hu, hv, ↓reduceDIte, or_false]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
      · simp only [hu, hv, ↓reduceDIte, false_or]
        exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h.ne, h.symm⟩⟩
      · simp only [hu, hv, ↓reduceDIte]
        have hinc := congrArg (fun H : SimpleGraph V ↦ H.Adj u v)
          hD_G.toSimpleGraphInclusive_eq
        simpa [Digraph.toSimpleGraphInclusive, fromRel_adj] using hinc
  rw [← hcard]
  refine le_trans ?_ (outDominationNumber_le_orientableDominationNumber hD)
  obtain ⟨T, hT, hTcard⟩ := D.exists_isDominatingSet_ncard_eq_outDominationNumber
  let T_S : Set S := Subtype.val ⁻¹' T
  have hTS_dom : PaperLib.Digraph.IsDominatingSet D_S T_S := by
    intro x hx
    have hx' : x.1 ∉ T := hx
    obtain ⟨y, hyT, hyx⟩ := hT x.1 hx'
    dsimp only [D] at hyx
    by_cases hyS : y ∈ S
    · simp only [hyS, x.2, ↓reduceDIte] at hyx
      exact ⟨⟨y, hyS⟩, hyT, hyx⟩
    · simp only [hyS, x.2, ↓reduceDIte] at hyx
  calc
    D_S.outDominationNumber ≤ T_S.ncard := D_S.outDominationNumber_le_of_isDominatingSet hTS_dom
    _ = (Subtype.val '' T_S).ncard := (Set.ncard_image_of_injective T_S Subtype.val_injective).symm
    _ ≤ T.ncard := Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite T)
    _ = D.outDominationNumber := hTcard

/-- **Caro–Henning (2012), Observation 3 (embedding form)**: if `H ↪g G` is an induced-subgraph
embedding into a finite graph `G`, then `DOM(H) ≤ DOM(G)`. -/
theorem Embedding.orientableDominationNumber_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) : G.orientableDominationNumber ≤ H.orientableDominationNumber := by
  have : Finite V := Finite.of_injective e e.injective
  have hiso : G ≃g H.induce (Set.range e) :=
    { toEquiv := Equiv.ofInjective e e.injective
      map_rel_iff' := by
        intro u v
        exact e.map_adj_iff }
  rw [hiso.orientableDominationNumber_eq]
  exact orientableDominationNumber_induce_le H (Set.range e)

/-- **Caro–Henning (2012), Observation 4**: if `H` is a spanning subgraph of a finite graph `G`
(`H ≤ G`), then `DOM(G) ≤ DOM(H)`. -/
theorem orientableDominationNumber_anti [Finite V] {H G : SimpleGraph V} (hle : H ≤ G) :
    G.orientableDominationNumber ≤ H.orientableDominationNumber := by
  refine orientableDominationNumber_le_iff.mpr fun D hD ↦ ?_
  let D_H : Digraph V := D ⊓ H.toDigraph
  have hD_H : D_H.IsOrientationOf H := by
    rw [Digraph.isOrientationOf_iff]
    refine ⟨fun u v huv hvu ↦ hD.isOriented huv.1 hvu.1, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D_H, Digraph.inf_adj,
      SimpleGraph.toDigraph_adj]
    constructor
    · rintro ⟨_, ⟨_, huv⟩ | ⟨_, hvu⟩⟩
      · exact huv
      · exact hvu.symm
    · intro huv
      refine ⟨huv.ne, ?_⟩
      rcases hD.adj_or_adj_of_adj (hle huv) with h | h
      · exact Or.inl ⟨h, huv⟩
      · exact Or.inr ⟨h, huv.symm⟩
  calc
    D.outDominationNumber ≤ D_H.outDominationNumber := Digraph.outDominationNumber_of_le inf_le_left
    _ ≤ H.orientableDominationNumber := outDominationNumber_le_orientableDominationNumber hD_H

/-- **Caro–Henning (2012), Lemma 3**: if finite subsets `V_i` cover `Set.univ` of a finite graph
`G`, then `DOM(G) ≤ ∑ i, DOM(G[V_i])`. -/
theorem orientableDominationNumber_le_sum_induce [Finite V] {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (P : ι → Set V) (hcov : ⋃ i, P i = Set.univ) :
    G.orientableDominationNumber ≤ ∑ i : ι, (G.induce (P i)).orientableDominationNumber := by
  classical
  refine orientableDominationNumber_le_iff.mpr fun D hD ↦ ?_
  have hD_ind : ∀ i : ι, (D.induce (P i)).IsOrientationOf (G.induce (P i)) := by
    intro i
    rw [Digraph.isOrientationOf_iff]
    refine ⟨hD.isOriented.induce (P i), ?_⟩
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, Digraph.induce_adj, ne_eq,
      Subtype.mk.injEq, induce_adj]
    have hinc := congrArg (fun H : SimpleGraph V ↦ H.Adj u v) hD.toSimpleGraphInclusive_eq
    simpa [Digraph.toSimpleGraphInclusive, fromRel_adj] using hinc
  have hchoose : ∀ i : ι, ∃ S : Set (P i), PaperLib.Digraph.IsDominatingSet (D.induce (P i)) S ∧
      S.ncard ≤ (G.induce (P i)).orientableDominationNumber := by
    intro i
    obtain ⟨S, hS, hScard⟩ := (D.induce (P i)).exists_isDominatingSet_ncard_eq_outDominationNumber
    exact ⟨S, hS, hScard.trans_le (outDominationNumber_le_orientableDominationNumber (hD_ind i))⟩
  choose S hSdom hScard using hchoose
  let U : Set V := ⋃ i : ι, Subtype.val '' S i
  have hUdom : PaperLib.Digraph.IsDominatingSet D U := by
    intro v hv
    have hv_mem : v ∈ ⋃ i, P i := by rw [hcov]; exact Set.mem_univ v
    obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hv_mem
    have hv_not : ⟨v, hvi⟩ ∉ S i := fun h ↦ hv (Set.mem_iUnion.mpr ⟨i, ⟨⟨v, hvi⟩, h, rfl⟩⟩)
    obtain ⟨w, hw, hwx⟩ := hSdom i ⟨v, hvi⟩ hv_not
    exact ⟨w.1, Set.mem_iUnion.mpr ⟨i, ⟨w, hw, rfl⟩⟩, Digraph.induce_adj.mp hwx⟩
  have hUcard : U.ncard ≤ ∑ i : ι, (S i).ncard := by
    calc
      U.ncard = (⋃ i ∈ (Finset.univ : Finset ι), (Subtype.val '' S i : Set V)).ncard := by
        simp [U]
      _ ≤ ∑ i ∈ (Finset.univ : Finset ι), (Subtype.val '' S i : Set V).ncard := by
        have hstep : ∀ s : Finset ι,
            (⋃ i ∈ s, (Subtype.val '' S i : Set V)).ncard ≤
              ∑ i ∈ s, (Subtype.val '' S i : Set V).ncard := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a t hat ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
        exact hstep Finset.univ
      _ = ∑ i : ι, (S i).ncard := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Set.ncard_image_of_injective (S i) Subtype.val_injective
  exact (D.outDominationNumber_le_of_isDominatingSet hUdom).trans
    (hUcard.trans (Finset.sum_le_sum fun i _ ↦ hScard i))

/-- Disjoint-union additivity: `DOM(G ⊕g H) = DOM(G) + DOM(H)` for finite graphs. -/
theorem orientableDominationNumber_sum [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G ⊕g H).orientableDominationNumber =
      G.orientableDominationNumber + H.orientableDominationNumber := by
  classical
  refine le_antisymm ?_ ?_
  · have hcov : (⋃ b : Bool, if b then Set.range (Sum.inl (β := W))
        else Set.range (Sum.inr (α := V))) = Set.univ := by
      ext (v | w)
      · exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨true, ⟨v, rfl⟩⟩⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨false, ⟨w, rfl⟩⟩⟩
    have hle := orientableDominationNumber_le_sum_induce (G ⊕g H)
      (fun b : Bool ↦ if b then Set.range (Sum.inl (β := W)) else Set.range (Sum.inr (α := V)))
      hcov
    rw [Fintype.sum_bool] at hle
    have hG : ((G ⊕g H).induce (Set.range (Sum.inl (β := W)))).orientableDominationNumber =
        G.orientableDominationNumber := by
      symm
      exact Iso.orientableDominationNumber_eq
        { toEquiv := Equiv.ofInjective Sum.inl Sum.inl_injective
          map_rel_iff' := by intro u v; rfl }
    have hH : ((G ⊕g H).induce (Set.range (Sum.inr (α := V)))).orientableDominationNumber =
        H.orientableDominationNumber := by
      symm
      exact Iso.orientableDominationNumber_eq
        { toEquiv := Equiv.ofInjective Sum.inr Sum.inr_injective
          map_rel_iff' := by intro u v; rfl }
    simpa [hG, hH] using hle
  · obtain ⟨D₁, hD₁, hc₁⟩ := G.exists_isOrientationOf_outDominationNumber_eq
    obtain ⟨D₂, hD₂, hc₂⟩ := H.exists_isOrientationOf_outDominationNumber_eq
    let D : Digraph (V ⊕ W) :=
      { Adj := fun x y ↦ match x, y with
          | .inl u, .inl v => D₁.Adj u v
          | .inr u, .inr v => D₂.Adj u v
          | .inl _, .inr _ | .inr _, .inl _ => False }
    have hD : D.IsOrientationOf (G ⊕g H) := by
      rw [Digraph.isOrientationOf_iff]
      refine ⟨?_, ?_⟩
      · intro x y hxy hyx
        cases x <;> cases y
        · exact hD₁.isOriented hxy hyx
        · exact hxy
        · exact hxy
        · exact hD₂.isOriented hxy hyx
      · ext (u | u) (v | v)
        · have hinc := congrArg (fun K : SimpleGraph V ↦ K.Adj u v) hD₁.toSimpleGraphInclusive_eq
          simpa [Digraph.toSimpleGraphInclusive, fromRel_adj, D] using hinc
        · simp [Digraph.toSimpleGraphInclusive, fromRel_adj, D]
        · simp [Digraph.toSimpleGraphInclusive, fromRel_adj, D]
        · have hinc := congrArg (fun K : SimpleGraph W ↦ K.Adj u v) hD₂.toSimpleGraphInclusive_eq
          simpa [Digraph.toSimpleGraphInclusive, fromRel_adj, D] using hinc
    rw [← hc₁, ← hc₂]
    refine le_trans ?_ (outDominationNumber_le_orientableDominationNumber hD)
    obtain ⟨S, hS, hScard⟩ := D.exists_isDominatingSet_ncard_eq_outDominationNumber
    have hS₁ : PaperLib.Digraph.IsDominatingSet D₁ (Sum.inl ⁻¹' S) := by
      intro u hu
      obtain ⟨y, hy, hyu⟩ := hS (.inl u) hu
      rcases y with v | w
      · exact ⟨v, hy, hyu⟩
      · exact hyu.elim
    have hS₂ : PaperLib.Digraph.IsDominatingSet D₂ (Sum.inr ⁻¹' S) := by
      intro w hw
      obtain ⟨y, hy, hyw⟩ := hS (.inr w) hw
      rcases y with v | w'
      · exact hyw.elim
      · exact ⟨w', hy, hyw⟩
    have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S)) (Sum.inr '' (Sum.inr ⁻¹' S)) :=
      Set.disjoint_left.mpr fun _ ⟨_, _, hx⟩ ⟨_, _, hy⟩ ↦ Sum.inl_ne_inr (hx.trans hy.symm)
    have hunion : (Sum.inl '' (Sum.inl ⁻¹' S)) ∪ (Sum.inr '' (Sum.inr ⁻¹' S)) = S := by
      ext (u | w) <;> simp
    calc
      D₁.outDominationNumber + D₂.outDominationNumber
          ≤ (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard :=
            Nat.add_le_add (D₁.outDominationNumber_le_of_isDominatingSet hS₁)
              (D₂.outDominationNumber_le_of_isDominatingSet hS₂)
      _ = (Sum.inl '' (Sum.inl ⁻¹' S)).ncard + (Sum.inr '' (Sum.inr ⁻¹' S)).ncard := by
            rw [Set.ncard_image_of_injective _ Sum.inl_injective,
              Set.ncard_image_of_injective _ Sum.inr_injective]
      _ = ((Sum.inl '' (Sum.inl ⁻¹' S)) ∪ (Sum.inr '' (Sum.inr ⁻¹' S))).ncard :=
            (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm
      _ = D.outDominationNumber := by rw [hunion, hScard]

/-- Indexed disjoint-union additivity: `DOM(sigmaGraph G) = ∑ i, DOM(G i)` for finite families of
finite graphs. -/
theorem orientableDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph G).orientableDominationNumber = ∑ i : ι, (G i).orientableDominationNumber := by
  classical
  refine le_antisymm ?_ ?_
  · have hcov : (⋃ i : ι, {x : Σ j, W j | x.1 = i}) = Set.univ := by
      ext ⟨i, w⟩
      simp
    have hle := orientableDominationNumber_le_sum_induce (sigmaGraph G)
      (fun i : ι ↦ {x : Σ j, W j | x.1 = i}) hcov
    refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    symm
    refine Iso.orientableDominationNumber_eq
      { toFun := fun w ↦ ⟨⟨i, w⟩, rfl⟩
        invFun := fun x ↦ x.2 ▸ x.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨j, w⟩, hj⟩ ↦ by subst hj; rfl
        map_rel_iff' := by
          intro u v
          simp [sigmaGraph_adj_mk_mk] }
  · choose Df hDf hcard using fun i ↦ (G i).exists_isOrientationOf_outDominationNumber_eq
    let D : Digraph (Σ i, W i) :=
      { Adj := fun x y ↦ ∃ h : x.1 = y.1, (Df x.1).Adj x.2 (h ▸ y.2) }
    have hD : D.IsOrientationOf (sigmaGraph G) := by
      rw [Digraph.isOrientationOf_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, u⟩ ⟨j, v⟩ ⟨hij, huv⟩ ⟨_, hvu⟩
        dsimp only at hij huv hvu
        cases hij
        exact (hDf i).isOriented huv hvu
      · ext ⟨i, u⟩ ⟨j, v⟩
        by_cases hij : i = j
        · subst hij
          simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D, sigmaGraph_adj_mk_mk,
            exists_true_left, ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
          have hinc := congrArg (fun K : SimpleGraph (W i) ↦ K.Adj u v)
            (hDf i).toSimpleGraphInclusive_eq
          simpa [Digraph.toSimpleGraphInclusive, fromRel_adj] using hinc
        · simp [Digraph.toSimpleGraphInclusive, fromRel_adj, D, sigmaGraph_adj_mk, hij,
            Ne.symm hij]
    have hsum_eq : ∑ i : ι, (G i).orientableDominationNumber =
        ∑ i : ι, (Df i).outDominationNumber :=
      Finset.sum_congr rfl fun i _ ↦ (hcard i).symm
    rw [hsum_eq]
    refine le_trans ?_ (outDominationNumber_le_orientableDominationNumber hD)
    obtain ⟨S, hS, hScard⟩ := D.exists_isDominatingSet_ncard_eq_outDominationNumber
    have hSi_dom : ∀ i : ι,
        PaperLib.Digraph.IsDominatingSet (Df i) {w : W i | (⟨i, w⟩ : Σ j, W j) ∈ S} := by
      intro i w hw
      obtain ⟨⟨j, u⟩, huS, hju⟩ := hS ⟨i, w⟩ hw
      rcases hju with ⟨hji, huw⟩
      dsimp only at hji huw
      cases hji
      exact ⟨u, huS, huw⟩
    have hparts : ∀ i : ι,
        (Df i).outDominationNumber ≤ (S ∩ {x : Σ j, W j | x.1 = i}).ncard := by
      intro i
      refine (Df i).outDominationNumber_le_of_isDominatingSet (hSi_dom i) |>.trans_eq ?_
      have himg : (Sigma.mk i) '' {w : W i | (⟨i, w⟩ : Σ j, W j) ∈ S} =
          S ∩ {x : Σ j, W j | x.1 = i} := by
        ext ⟨j, w⟩
        constructor
        · rintro ⟨u, huS, hmk⟩
          cases hmk
          exact ⟨huS, rfl⟩
        · rintro ⟨hmem, rfl⟩
          exact ⟨w, hmem, rfl⟩
      rw [← himg]
      exact (Set.ncard_image_of_injective _ sigma_mk_injective).symm
    have hsum_inter : ∑ i : ι, (S ∩ {x : Σ j, W j | x.1 = i}).ncard = S.ncard := by
      have hstep : ∀ s : Finset ι,
          ∑ i ∈ s, (S ∩ {x : Σ j, W j | x.1 = i}).ncard =
            (S ∩ {x : Σ j, W j | x.1 ∈ s}).ncard := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.sum_insert hat, ih]
          have hdisj : Disjoint (S ∩ {x : Σ j, W j | x.1 = a})
              (S ∩ {x : Σ j, W j | x.1 ∈ t}) :=
            Set.disjoint_left.mpr fun x hx1 hx2 ↦ hat (hx1.2 ▸ hx2.2)
          rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
          congr 1
          ext x
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert]
          tauto
      simpa using hstep Finset.univ
    calc
      ∑ i : ι, (Df i).outDominationNumber
          ≤ ∑ i : ι, (S ∩ {x : Σ j, W j | x.1 = i}).ncard := Finset.sum_le_sum fun i _ ↦ hparts i
      _ = S.ncard := hsum_inter
      _ = D.outDominationNumber := hScard

end Monotonicity

/-! ### 3. Independence, Matching, and Bipartite Bounds (Caro–Henning 2012) -/

section Bounds

variable {V : Type*}

/-- **Caro–Henning (2012), Theorem 2(a) (lower bound)**: for every finite simple graph `G`,
`G.indepNum ≤ G.orientableDominationNumber`. -/
theorem indepNum_le_orientableDominationNumber [Finite V] (G : SimpleGraph V) :
    G.indepNum ≤ G.orientableDominationNumber := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨D₀, hD₀⟩ := G.exists_isOrientationOf
  let D : Digraph V :=
    { Adj := fun u v ↦
        if u ∈ I then v ∉ I ∧ G.Adj u v
        else if v ∈ I then False
        else D₀.Adj u v }
  have hD : D.IsOrientationOf G := by
    rw [Digraph.isOrientationOf_iff]
    refine ⟨?_, ?_⟩
    · intro u v huv hvu
      dsimp only [D] at huv hvu
      by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
      · simp [hu, hv] at huv
      · simp only [hu, hv, ↓reduceIte] at hvu
      · simp only [hu, hv, ↓reduceIte] at huv
      · simp only [hu, hv, ↓reduceIte] at huv hvu
        exact hD₀.isOriented huv hvu
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, ne_eq]
      dsimp only [D]
      by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
      · simp only [hu, hv, not_true_eq_false, false_and, ↓reduceIte, or_self, and_false, false_iff]
        intro huv
        exact hI.isIndepSet hu hv huv.ne huv
      · simp only [hu, hv, not_false_eq_true, true_and, ↓reduceIte, or_false]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
      · simp only [hu, hv, not_false_eq_true, true_and, ↓reduceIte, false_or]
        exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h.ne, h.symm⟩⟩
      · simp only [hu, hv, ↓reduceIte]
        have hinc := congrArg (fun H : SimpleGraph V ↦ H.Adj u v) hD₀.toSimpleGraphInclusive_eq
        simpa [Digraph.toSimpleGraphInclusive, fromRel_adj] using hinc
  rw [← hI.card_eq]
  refine le_trans ?_ (outDominationNumber_le_orientableDominationNumber hD)
  obtain ⟨S, hS, hScard⟩ := D.exists_isDominatingSet_ncard_eq_outDominationNumber
  have hIS : (I : Set V) ⊆ S := by
    intro v hv
    have hv' : v ∈ I := Finset.mem_coe.mp hv
    by_contra hvS
    obtain ⟨u, -, huv⟩ := hS v hvS
    dsimp only [D] at huv
    by_cases hu : u ∈ I
    · simp [hu, hv'] at huv
    · simp [hu, hv'] at huv
  rw [← hScard, ← Set.ncard_coe_finset I]
  exact Set.ncard_le_ncard hIS (Set.toFinite S)

/-- **Caro–Henning (2012), Theorem 4(a)**: for every finite simple graph `G`,
`G.orientableDominationNumber ≤ Nat.card V - G.matchingNumber`. -/
theorem orientableDominationNumber_le_card_sub_matchingNumber [Finite V] (G : SimpleGraph V) :
    G.orientableDominationNumber ≤ Nat.card V - G.matchingNumber := by
  classical
  cases nonempty_fintype V
  rcases cliqueUnion_two_isContained_iff.mp (cliqueUnion_two_isContained_matchingNumber G) with
    ⟨f, g, hf, hg, hfg, hadj⟩
  refine orientableDominationNumber_le_iff.mpr fun D hD ↦ ?_
  let k := G.matchingNumber
  let m : Fin k → V := fun i ↦ if D.Adj (f i) (g i) then f i else g i
  let M_f : Finset V := Finset.univ.image f
  let M_g : Finset V := Finset.univ.image g
  let M_m : Finset V := Finset.univ.image m
  let S : Finset V := M_m ∪ (Finset.univ \ (M_f ∪ M_g))
  have hSdom : PaperLib.Digraph.IsDominatingSet D (S : Set V) := by
    intro v hv
    have hv' : v ∉ S := hv
    have hv_in : v ∈ M_f ∪ M_g := by
      by_contra hnot
      exact hv' (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩))
    rcases Finset.mem_union.mp hv_in with hvf | hvg
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvf
      have hm_in : m i ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem m (Finset.mem_univ i))
      by_cases hdir : D.Adj (f i) (g i)
      · exact absurd (by simpa [m, hdir] using hm_in) hv'
      · have hrev : D.Adj (g i) (f i) := (hD.adj_or_adj_of_adj (hadj i)).resolve_left hdir
        exact ⟨g i, by simpa [m, hdir] using hm_in, hrev⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvg
      have hm_in : m i ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem m (Finset.mem_univ i))
      by_cases hdir : D.Adj (f i) (g i)
      · exact ⟨f i, by simpa [m, hdir] using hm_in, hdir⟩
      · exact absurd (by simpa [m, hdir] using hm_in) hv'
  have hdisj : Disjoint M_f M_g := by
    rw [Finset.disjoint_left]
    intro x hxf hxg
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxf
    obtain ⟨j, -, hji⟩ := Finset.mem_image.mp hxg
    exact hfg i j hji.symm
  have hcard_f : M_f.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hcard_g : M_g.card = k := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
  have hcard_fg : (M_f ∪ M_g).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_f, hcard_g, two_mul]
  have hcard_m : M_m.card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have h2k : 2 * k ≤ Fintype.card V := by
    rw [← hcard_fg]
    exact Finset.card_le_univ _
  have hcard_S : S.card ≤ Fintype.card V - k := by
    have h1 : S.card ≤ M_m.card + (Finset.univ \ (M_f ∪ M_g)).card := Finset.card_union_le _ _
    have h2 : (Finset.univ \ (M_f ∪ M_g)).card = Fintype.card V - 2 * k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_fg]
    omega
  calc
    D.outDominationNumber ≤ (S : Set V).ncard := D.outDominationNumber_le_of_isDominatingSet hSdom
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ Fintype.card V - k := hcard_S
    _ = Nat.card V - G.matchingNumber := by rw [Nat.card_eq_fintype_card]

/-- Gallai's identity for finite graphs: `G.indepNum + G.vertexCoverNum = Nat.card V`
(in `ℕ∞`). -/
theorem indepNum_add_vertexCoverNum_eq_card [Finite V] (G : SimpleGraph V) :
    (G.indepNum : ℕ∞) + G.vertexCoverNum = Nat.card V := by
  classical
  cases nonempty_fintype V
  obtain ⟨C, hCenc, hCcov⟩ := G.vertexCoverNum_exists
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hC_ind : G.IsIndepSet (Cᶜ : Set V) := by
    intro u hu v hv _ huv
    rcases hCcov huv with h | h
    · exact hu h
    · exact hv h
  have hI_cov : G.IsVertexCover ((I : Set V)ᶜ) := by
    intro u v huv
    by_contra h
    push Not at h
    exact hI.isIndepSet (Set.notMem_compl_iff.mp h.1) (Set.notMem_compl_iff.mp h.2) huv.ne huv
  have hle1 : G.vertexCoverNum ≤ ((I : Set V)ᶜ).encard := hI_cov.vertexCoverNum_le
  have hle2 : ((Cᶜ : Set V).toFinset).card ≤ G.indepNum := by
    have hind : G.IsIndepSet (((Cᶜ : Set V).toFinset : Finset V) : Set V) := by
      simpa using hC_ind
    exact hind.card_le_indepNum
  have hCcard : C.ncard + (Cᶜ : Set V).ncard = Fintype.card V := by
    have hdisj : Disjoint C Cᶜ := disjoint_compl_right
    have hunion : C ∪ Cᶜ = Set.univ := Set.union_compl_self C
    rw [← Set.ncard_union_eq hdisj (Set.toFinite C) (Set.toFinite Cᶜ), hunion, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have hIcard : I.card + ((I : Set V)ᶜ).ncard = Fintype.card V := by
    have hdisj : Disjoint (I : Set V) (I : Set V)ᶜ := disjoint_compl_right
    have hunion : (I : Set V) ∪ (I : Set V)ᶜ = Set.univ := Set.union_compl_self _
    rw [← Set.ncard_coe_finset I,
      ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have hCenc' : G.vertexCoverNum = (C.ncard : ℕ∞) := by
    rw [← hCenc, (Set.toFinite C).cast_ncard_eq]
  rw [hCenc', Nat.card_eq_fintype_card, ← Nat.cast_add, Nat.cast_inj]
  have h1 : C.ncard ≤ ((I : Set V)ᶜ).ncard := by
    rw [← Nat.cast_le (α := ℕ∞), ← hCenc', (Set.toFinite _).cast_ncard_eq]
    exact hle1
  have h2 : (Cᶜ : Set V).ncard ≤ G.indepNum := by
    rw [Set.ncard_eq_toFinset_card']
    exact hle2
  rw [hI.card_eq] at hIcard
  omega

/-- **Caro–Henning (2012), Theorem 2(a) (bipartite equality)**: if `G` is a finite bipartite
simple graph, then `DOM(G) = α(G)`. -/
theorem IsBipartite.orientableDominationNumber_eq_indepNum [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) : G.orientableDominationNumber = G.indepNum := by
  refine le_antisymm ?_ (indepNum_le_orientableDominationNumber G)
  have hkonig := hG.matchingNumber_eq_vertexCoverNum
  have hgallai := indepNum_add_vertexCoverNum_eq_card G
  rw [← hkonig, ← Nat.cast_add, Nat.cast_inj] at hgallai
  have hle := orientableDominationNumber_le_card_sub_matchingNumber G
  omega

end Bounds

/-! ### 4. Concrete Witnesses ($K_2$ and $K_3$) -/

section Witnesses

/-- The orientable domination number of $K_2$ is `1`. -/
@[simp]
theorem orientableDominationNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).orientableDominationNumber = 1 := by
  refine le_antisymm ?_ (one_le_orientableDominationNumber _)
  have hmatch : 1 ≤ (⊤ : SimpleGraph (Fin 2)).matchingNumber := by
    rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff]
    refine ⟨fun _ ↦ (0 : Fin 2), fun _ ↦ (1 : Fin 2),
      fun i j _ ↦ Subsingleton.elim i j, fun i j _ ↦ Subsingleton.elim i j,
      fun _ _ ↦ Fin.zero_ne_one, fun _ ↦ Fin.zero_ne_one⟩
  have hle := orientableDominationNumber_le_card_sub_matchingNumber (⊤ : SimpleGraph (Fin 2))
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

/-- The orientable domination number of $K_3$ is `2`, separating non-bipartite graphs from
the independence lower bound $\alpha(K_3) = 1$. -/
@[simp]
theorem orientableDominationNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).orientableDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hmatch : 1 ≤ (⊤ : SimpleGraph (Fin 3)).matchingNumber := by
      rw [matchingNumber_completeGraph_fin3]
    have hle := orientableDominationNumber_le_card_sub_matchingNumber (⊤ : SimpleGraph (Fin 3))
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    omega
  · let D : Digraph (Fin 3) := { Adj := fun u v ↦ v = u + 1 }
    have hD : D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) := by
      rw [Digraph.isOrientationOf_iff]
      refine ⟨?_, ?_⟩
      · intro u v huv hvu
        fin_cases u <;> fin_cases v <;> simp [D] at huv hvu
      · ext u v
        fin_cases u <;> fin_cases v <;> simp [D, Digraph.toSimpleGraphInclusive]
    have hdom : 2 ≤ D.outDominationNumber := by
      classical
      obtain ⟨S, hS, hc⟩ := D.exists_isDominatingSet_ncard_eq_outDominationNumber
      rw [← hc]
      by_contra hlt
      have hle1 : S.toFinset.card ≤ 1 := by
        rw [← Set.ncard_eq_toFinset_card']
        omega
      rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨v, hv⟩
      have hnot : (v + 2 : Fin 3) ∉ S := by
        intro hmem
        have hsub := hv (Set.mem_toFinset.mpr hmem)
        rw [Finset.mem_singleton] at hsub
        fin_cases v <;> simp at hsub
      obtain ⟨u, hu, huv⟩ := hS (v + 2) hnot
      have hu_eq : u = v := Finset.mem_singleton.mp (hv (Set.mem_toFinset.mpr hu))
      subst hu_eq
      fin_cases u <;> simp [D] at huv
    exact hdom.trans (outDominationNumber_le_orientableDominationNumber hD)

end Witnesses

end SimpleGraph
