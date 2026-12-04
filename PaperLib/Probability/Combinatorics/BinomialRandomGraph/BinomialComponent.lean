module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Connected-Component Cylinders and Tree-Counting Bounds in Binomial Random Graphs

This module develops the cut-isolation geometry, fixed-tree cylinder probabilities, and
tree-counting upper bounds for connected components of the binomial random graph `G(V, p)` on a
finite vertex set `V`:

1. **Cut-isolation, complete-cut edge counts, and spanning-tree cylinders**:
   characterization `PaperLib.SimpleGraph.connectedComponentMk_supp_eq_iff` of
   `(G.connectedComponentMk v)` having vertex set `S` via connectivity of `G.induce S` and
   disjointness of `G.edgeSet` from the complete-graph cut
   `((⊤ : SimpleGraph V).between S Sᶜ).edgeSet`, the exact cut cardinality
   `PaperLib.SimpleGraph.ncard_edgeSet_top_between_compl` (`S.ncard * (Nat.card V - S.ncard)`),
   and the fixed-tree component cylinder identity
   `PaperLib.SimpleGraph.setOf_ncard_connectedComponentMk_eq_and_map_le`.
2. **Exact two-sided cylinder, component-tree, and isolated-vertex probabilities in `G(V, p)`**:
   two-sided subgraph/disjoint-edge cylinder formula
   (`PaperLib.SimpleGraph.binomialRandom_real_le_and_disjoint`), exact probability
   `(p : ℝ) ^ (r - 1) * (1 - (p : ℝ)) ^ (r * (Nat.card V - r))` for a vertex `v` having a
   size-`r` component containing a fixed tree `T` on `S`, and the exact isolated-vertex law
   `(1 - (p : ℝ)) ^ (Nat.card V - 1)`
   (`PaperLib.SimpleGraph.binomialRandom_real_ncard_connectedComponentMk_eq_one`).
3. **Tree-counting upper bounds and component-range union/sum bounds**:
   fixed-subset upper bound in terms of `Nat.card {T : SimpleGraph S // T.IsTree}`, size-`r`
   component upper bounds with `(Nat.card V - 1).choose (r - 1)` and `(Nat.card V).choose (r - 1)`
   times `Nat.card {T : SimpleGraph (Fin r) // T.IsTree}`, component-size existence transfer,
   deterministic small-component vertex-sum bound, and finite/subset union bounds over `V`.

## Main results

- `PaperLib.SimpleGraph.connectedComponentMk_supp_eq_iff`,
  `PaperLib.SimpleGraph.ncard_edgeSet_top_between_compl`,
  `PaperLib.SimpleGraph.setOf_ncard_connectedComponentMk_eq_and_map_le_of_connected`,
  `PaperLib.SimpleGraph.setOf_ncard_connectedComponentMk_eq_and_map_le`:
  cut-isolation characterization, complete-cut edge cardinality, and spanning-cylinder identities.
- `PaperLib.SimpleGraph.binomialRandom_real_le_and_disjoint`,
  `PaperLib.SimpleGraph.binomialRandom_real_ncard_connectedComponentMk_and_map_le`,
  `PaperLib.SimpleGraph.binomialRandom_real_ncard_connectedComponentMk_eq_one`:
  two-sided cylinder probability, exact fixed-tree component probability, and isolated-vertex law.
- `PaperLib.SimpleGraph.binomialRandom_real_connectedComponentMk_supp_eq_le`,
  `PaperLib.SimpleGraph.binomialRandom_real_ncard_connectedComponentMk_eq_le_choose_pred`,
  `PaperLib.SimpleGraph.binomialRandom_real_ncard_connectedComponentMk_eq_le_choose`:
  tree-counting upper bounds for fixed-subset and size-`r` component events.
- `PaperLib.SimpleGraph.exists_connectedComponent_ncard_mem_iff`,
  `PaperLib.SimpleGraph.ncard_setOf_ncard_connectedComponentMk_le_le_sum`,
  `PaperLib.SimpleGraph.binomialRandom_real_exists_le`,
  `PaperLib.SimpleGraph.binomialRandom_real_exists_connectedComponent_mem_set_le`,
  `PaperLib.SimpleGraph.binomialRandom_real_exists_connectedComponent_mem_le`:
  component-size existence equivalence, small-component vertex-sum bound, and union bounds.

## References

- B. Bollobás, *The evolution of random graphs*, Trans. Amer. Math. Soc. 286 (1984), 257–274,
  DOI `10.1090/s0002-9947-1984-0756039-5`.
- B. Bollobás, *Random Graphs*, 2nd ed., Cambridge Univ. Press, 2001,
  DOI `10.1017/cbo9780511814068`.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, John Wiley & Sons, 2000,
  DOI `10.1002/0471722154`.
- S. Janson, T. Łuczak, and A. Ruciński, *Random Graphs*, John Wiley & Sons, 2000,
  DOI `10.1002/9781118032718`.
- A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge Univ. Press, 2015,
  DOI `10.1017/cbo9781316339831`.
-/

public section

open MeasureTheory Measure ProbabilityTheory SimpleGraph
open scoped ENNReal Finset ProbabilityTheory SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Connected-component cut-isolation and spanning-tree cylinders -/

section CutIsolation

private lemma subset_connectedComponentMk_supp_of_induce_connected {V : Type*} (G : SimpleGraph V)
    {v : V} {S : Set V} (hv : v ∈ S) (hconn : (G.induce S).Connected) :
    S ⊆ (G.connectedComponentMk v).supp := by
  intro u hu
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact (hconn ⟨u, hu⟩ ⟨v, hv⟩).map (Embedding.induce S).toHom

private lemma walk_end_mem_of_disjoint_top_between {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hdisj : Disjoint ((⊤ : SimpleGraph V).between S Sᶜ).edgeSet G.edgeSet) {x y : V}
    (p : G.Walk x y) (hx : x ∈ S) : y ∈ S := by
  induction p with
  | nil => exact hx
  | @cons a b _ hadj _ ih =>
    refine ih ?_
    by_contra hb
    have hcut : s(a, b) ∈ ((⊤ : SimpleGraph V).between S Sᶜ).edgeSet := by
      rw [mem_edgeSet, between_adj, top_adj]
      exact ⟨hadj.ne, Or.inl ⟨hx, hb⟩⟩
    exact Set.disjoint_left.mp hdisj hcut (G.mem_edgeSet.mpr hadj)

/-- **Cut-isolation characterization of a vertex component**: for any simple graph `G` on `V`, any
vertex `v ∈ V`, and any subset `S ⊆ V` with `v ∈ S`, the connected component of `v` in `G` has
vertex set `S` if and only if the induced subgraph `G.induce S` is connected and `G.edgeSet` is
disjoint from the complete-graph cut `((⊤ : SimpleGraph V).between S Sᶜ).edgeSet`. -/
theorem connectedComponentMk_supp_eq_iff {V : Type*} (G : SimpleGraph V) {v : V} {S : Set V}
    (hv : v ∈ S) :
    (G.connectedComponentMk v).supp = S ↔
      (G.induce S).Connected ∧
        Disjoint ((⊤ : SimpleGraph V).between S Sᶜ).edgeSet G.edgeSet := by
  constructor
  · rintro rfl
    refine ⟨(G.connectedComponentMk v).connected_toSimpleGraph, Set.disjoint_left.mpr ?_⟩
    intro e he hG
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet] at he hG
    obtain ⟨-, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := between_adj.mp he
    · exact hy ((G.connectedComponentMk v).mem_supp_of_adj_mem_supp hx hG)
    · exact hx ((G.connectedComponentMk v).mem_supp_of_adj_mem_supp hy hG.symm)
  · rintro ⟨hconn, hdisj⟩
    refine Set.Subset.antisymm (fun u hu ↦ ?_)
      (subset_connectedComponentMk_supp_of_induce_connected G hv hconn)
    obtain ⟨p⟩ := (ConnectedComponent.exact hu).symm
    exact walk_end_mem_of_disjoint_top_between hdisj p hv

/-- On a finite vertex set `V`, the complete-graph cut `(⊤ : SimpleGraph V).between S Sᶜ` across
`(S, Sᶜ)` has exactly `S.ncard * (Nat.card V - S.ncard)` edges. -/
theorem ncard_edgeSet_top_between_compl {V : Type*} [Finite V] (S : Set V) :
    (((⊤ : SimpleGraph V).between S Sᶜ).edgeSet).ncard = S.ncard * (Nat.card V - S.ncard) := by
  let f : ↥S × ↥(Sᶜ) → Sym2 V := fun p ↦ s(p.1.1, p.2.1)
  have hf : Function.Injective f := by
    rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hy₂ hx₁).elim
  have hrange : ((⊤ : SimpleGraph V).between S Sᶜ).edgeSet = f '' Set.univ := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeSet, between_adj, top_adj, Set.mem_compl_iff, Set.mem_image, Set.mem_univ,
      true_and, Prod.exists, Subtype.exists, f, Sym2.eq_iff]
    constructor
    · rintro ⟨_, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
      · exact ⟨x, hx, y, hy, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨y, hy, x, hx, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨fun h ↦ hb (h ▸ ha), Or.inl ⟨ha, hb⟩⟩
      · exact ⟨fun h ↦ hb (h ▸ ha), Or.inr ⟨hb, ha⟩⟩
  rw [hrange, Set.ncard_image_of_injective Set.univ hf, Set.ncard_univ, Nat.card_prod,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_compl]

/-- **Connected-subgraph component cylinder identity**: on a finite vertex set `V`, for `v ∈ S ⊆ V`
with `S.ncard = r` and any connected graph `T : SimpleGraph S`, a graph `G : SimpleGraph V` has
`(G.connectedComponentMk v).supp.ncard = r` and contains
`T.map (Function.Embedding.subtype (· ∈ S))` if and only if `G` contains
`T.map (Function.Embedding.subtype (· ∈ S))` and `G.edgeSet` is disjoint from
`((⊤ : SimpleGraph V).between S Sᶜ).edgeSet`. -/
theorem setOf_ncard_connectedComponentMk_eq_and_map_le_of_connected {V : Type*} [Finite V] {v : V}
    {S : Set V} {r : ℕ} (hv : v ∈ S) (hS : S.ncard = r) {T : SimpleGraph S} (hT : T.Connected) :
    {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r ∧
        T.map (Function.Embedding.subtype (· ∈ S)) ≤ G} =
      {G : SimpleGraph V | T.map (Function.Embedding.subtype (· ∈ S)) ≤ G ∧
        Disjoint ((⊤ : SimpleGraph V).between S Sᶜ).edgeSet G.edgeSet} := by
  ext G
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hcard, hle⟩
    have hconn : (G.induce S).Connected := hT.mono (map_le_iff_le_comap.mp hle)
    have hsub : S ⊆ (G.connectedComponentMk v).supp :=
      subset_connectedComponentMk_supp_of_induce_connected G hv hconn
    have heq : S = (G.connectedComponentMk v).supp :=
      Set.eq_of_subset_of_ncard_le hsub (hcard.trans hS.symm).le (Set.toFinite _)
    exact ⟨hle, ((connectedComponentMk_supp_eq_iff G hv).mp heq.symm).2⟩
  · rintro ⟨hle, hdisj⟩
    have hconn : (G.induce S).Connected := hT.mono (map_le_iff_le_comap.mp hle)
    have heq : (G.connectedComponentMk v).supp = S :=
      (connectedComponentMk_supp_eq_iff G hv).mpr ⟨hconn, hdisj⟩
    exact ⟨heq ▸ hS, hle⟩

/-- **Fixed-tree component cylinder identity**: specialization of
`setOf_ncard_connectedComponentMk_eq_and_map_le_of_connected` to a tree `T : SimpleGraph S`. -/
theorem setOf_ncard_connectedComponentMk_eq_and_map_le {V : Type*} [Finite V] {v : V} {S : Set V}
    {r : ℕ} (hv : v ∈ S) (hS : S.ncard = r) {T : SimpleGraph S} (hT : T.IsTree) :
    {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r ∧
        T.map (Function.Embedding.subtype (· ∈ S)) ≤ G} =
      {G : SimpleGraph V | T.map (Function.Embedding.subtype (· ∈ S)) ≤ G ∧
        Disjoint ((⊤ : SimpleGraph V).between S Sᶜ).edgeSet G.edgeSet} :=
  setOf_ncard_connectedComponentMk_eq_and_map_le_of_connected hv hS hT.connected

end CutIsolation

/-! ### 2. Component-tree cylinder probabilities and tree-counting tail bounds in `G(V, p)` -/

section ComponentTreeBounds

/-- **Two-sided cylinder probability in `G(V, p)`**: on a finite vertex set `V`, for edge-disjoint
subgraphs `H₁ H₂ : SimpleGraph V`, the probability under `G(V, p)` that `H₁ ≤ G` and `G.edgeSet` is
disjoint from `H₂.edgeSet` equals `p ^ H₁.edgeSet.ncard * (1 - p) ^ H₂.edgeSet.ncard`. -/
theorem binomialRandom_real_le_and_disjoint {V : Type*} [Finite V] (p : unitInterval)
    {H₁ H₂ : SimpleGraph V} (hdisj : Disjoint H₁.edgeSet H₂.edgeSet) :
    (G(V, p)).real {G : SimpleGraph V | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} =
      (p : ℝ) ^ H₁.edgeSet.ncard * (1 - (p : ℝ)) ^ H₂.edgeSet.ncard := by
  classical
  have hH₁ : H₁.edgeSet.Finite := Set.toFinite _
  have hH₂ : H₂.edgeSet.Finite := Set.toFinite _
  let B : Finset (Sym2 V) := hH₁.toFinset
  let C : Finset (Sym2 V) := hH₂.toFinset
  have hBC : Disjoint B C := (Set.Finite.disjoint_toFinset (hs := hH₁) (ht := hH₂)).mpr hdisj
  let E : Set (SimpleGraph V) := {G : SimpleGraph V | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet}
  have hmE : MeasurableSet E := (Set.toFinite E).measurableSet
  let t : Sym2 V → Set Prop := fun e ↦ if e ∈ B then {True} else {False}
  have hpre : (fun q : Sym2 V → Prop ↦ {e | q e}) ⁻¹' (fromEdgeSet ⁻¹' E) =
      ((B ∪ C : Finset (Sym2 V)) : Set (Sym2 V)).pi t := by
    ext q
    simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, ← edgeSet_subset_edgeSet,
      edgeSet_fromEdgeSet, Set.subset_def, Set.mem_sdiff, Sym2.mem_diagSet, Set.disjoint_left,
      Set.mem_pi, Finset.mem_coe, Finset.mem_union, Set.Finite.mem_toFinset, B, C, t]
    constructor
    · rintro ⟨h1, h2⟩ e (heB | heC)
      · simp [heB, (h1 e heB).1]
      · have heB : e ∉ H₁.edgeSet := Set.disjoint_right.mp hdisj heC
        have hnd : ¬ e.IsDiag := H₂.not_isDiag_of_mem_edgeSet heC
        have hnq : ¬ q e := fun hqe ↦ h2 heC ⟨hqe, hnd⟩
        simp [heB, hnq]
    · intro h
      refine ⟨fun e he ↦ ⟨?_, H₁.not_isDiag_of_mem_edgeSet he⟩, fun e he ⟨hqe, _⟩ ↦ ?_⟩
      · simpa [he] using h e (Or.inl he)
      · have heB : e ∉ H₁.edgeSet := Set.disjoint_right.mp hdisj he
        have hf := h e (Or.inr he)
        simp [heB, hqe] at hf
  have hmass : G(V, p) E =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ H₁.edgeSet.ncard *
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ H₂.edgeSet.ncard := by
    rw [binomialRandom_eq_map, Measure.map_apply measurable_fromEdgeSet hmE,
      ProbabilityTheory.setBernoulli_apply', hpre,
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_union hBC]
    congr 1
    · have hprod : ∏ e ∈ B, Ber(e ∈ Sym2.diagSetᶜ, False, p) (t e) =
          ∏ _ ∈ B, (unitInterval.toNNReal p : ℝ≥0∞) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hnd : ¬ e.IsDiag := H₁.not_isDiag_of_mem_edgeSet (hH₁.mem_toFinset.mp he)
        simp [t, he, hnd]
      rw [hprod, Finset.prod_const, ← Set.ncard_eq_toFinset_card H₁.edgeSet hH₁]
    · have hprod : ∏ e ∈ C, Ber(e ∈ Sym2.diagSetᶜ, False, p) (t e) =
          ∏ _ ∈ C, (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hnd : ¬ e.IsDiag := H₂.not_isDiag_of_mem_edgeSet (hH₂.mem_toFinset.mp he)
        simp [t, Finset.disjoint_right.mp hBC he, hnd]
      rw [hprod, Finset.prod_const, ← Set.ncard_eq_toFinset_card H₂.edgeSet hH₂]
  rw [measureReal_def, hmass]
  simp

/-- **Exact fixed-tree component probability**: on a finite vertex set `V`, for any `p ∈ [0, 1]`,
any `v ∈ S ⊆ V` with `S.ncard = r`, and any tree `T : SimpleGraph S`, the probability under
`G(V, p)` that the connected component of `v` has size `r` and contains `T` is
`p ^ (r - 1) * (1 - p) ^ (r * (Nat.card V - r))`. -/
theorem binomialRandom_real_ncard_connectedComponentMk_and_map_le {V : Type*} [Finite V]
    (p : unitInterval) {v : V} {S : Set V} {r : ℕ} (hv : v ∈ S) (hS : S.ncard = r)
    {T : SimpleGraph S} (hT : T.IsTree) :
    (G(V, p)).real {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r ∧
        T.map (Function.Embedding.subtype (· ∈ S)) ≤ G} =
      (p : ℝ) ^ (r - 1) * (1 - (p : ℝ)) ^ (r * (Nat.card V - r)) := by
  have hdisj : Disjoint (T.map (Function.Embedding.subtype (· ∈ S))).edgeSet
      ((⊤ : SimpleGraph V).between S Sᶜ).edgeSet := by
    rw [Set.disjoint_left]
    intro e heT heB
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet, map_adj] at heT
    obtain ⟨u', v', -, rfl, rfl⟩ := heT
    rw [mem_edgeSet, between_adj] at heB
    rcases heB.2 with ⟨_, hy⟩ | ⟨hx, _⟩
    · exact hy v'.2
    · exact hx u'.2
  have hcardT : (T.map (Function.Embedding.subtype (· ∈ S))).edgeSet.ncard = r - 1 := by
    rw [edgeSet_map,
      Set.ncard_image_of_injective _ (Function.Embedding.subtype (· ∈ S)).sym2Map.injective]
    have htree := hT.ncard_edgeSet_add_one
    rw [Nat.card_coe_set_eq, hS] at htree
    omega
  rw [setOf_ncard_connectedComponentMk_eq_and_map_le hv hS hT,
    binomialRandom_real_le_and_disjoint p hdisj, hcardT, ncard_edgeSet_top_between_compl S, hS]

/-- **Exact isolated-vertex probability**: on a finite vertex set `V`, for any `p ∈ [0, 1]` and
`v ∈ V`, the probability under `G(V, p)` that the connected component of `v` has cardinality `1` is
`(1 - p) ^ (Nat.card V - 1)`. -/
theorem binomialRandom_real_ncard_connectedComponentMk_eq_one {V : Type*} [Finite V]
    (p : unitInterval) (v : V) :
    (G(V, p)).real {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = 1} =
      (1 - (p : ℝ)) ^ (Nat.card V - 1) := by
  let S : Set V := {v}
  have hv : v ∈ S := Set.mem_singleton v
  have hS : S.ncard = 1 := Set.ncard_singleton v
  have hT : (⊥ : SimpleGraph S).IsTree := IsTree.of_subsingleton
  have heq : {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = 1} =
      {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = 1 ∧
        (⊥ : SimpleGraph S).map (Function.Embedding.subtype (· ∈ S)) ≤ G} := by
    ext G
    simp only [Set.mem_ofPred_eq, iff_self_and]
    exact fun _ _ _ ⟨_, _, _, h, _, _⟩ ↦ h.elim
  rw [heq, binomialRandom_real_ncard_connectedComponentMk_and_map_le p hv hS hT]
  simp

/-- **Fixed-subset component probability upper bound**: on a finite vertex set `V`, for any
`v ∈ S ⊆ V` with `S.ncard = r`, the probability under `G(V, p)` that `(G.connectedComponentMk v)`
has vertex set `S` is at most
`(Nat.card {T : SimpleGraph S // T.IsTree} : ℝ) * p ^ (r - 1) *
(1 - p) ^ (r * (Nat.card V - r))`. -/
theorem binomialRandom_real_connectedComponentMk_supp_eq_le {V : Type*} [Finite V]
    (p : unitInterval) {v : V} {S : Set V} {r : ℕ} (hv : v ∈ S) (hS : S.ncard = r) :
    (G(V, p)).real {G : SimpleGraph V | (G.connectedComponentMk v).supp = S} ≤
      (Nat.card {T : SimpleGraph S // T.IsTree} : ℝ) *
        (p : ℝ) ^ (r - 1) * (1 - (p : ℝ)) ^ (r * (Nat.card V - r)) := by
  classical
  have : Fintype {T : SimpleGraph S // T.IsTree} := Fintype.ofFinite _
  have hsub : {G : SimpleGraph V | (G.connectedComponentMk v).supp = S} ⊆
      ⋃ T : {T : SimpleGraph S // T.IsTree},
        {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r ∧
          T.1.map (Function.Embedding.subtype (· ∈ S)) ≤ G} := by
    intro G hG
    have hconn : (G.induce S).Connected := ((connectedComponentMk_supp_eq_iff G hv).mp hG).1
    obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
    exact Set.mem_iUnion.mpr ⟨⟨T, hT⟩, hG ▸ hS, map_le_iff_le_comap.mpr hTG⟩
  calc
    (G(V, p)).real {G : SimpleGraph V | (G.connectedComponentMk v).supp = S}
      ≤ (G(V, p)).real (⋃ T : {T : SimpleGraph S // T.IsTree},
          {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r ∧
            T.1.map (Function.Embedding.subtype (· ∈ S)) ≤ G}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ T : {T : SimpleGraph S // T.IsTree},
          (G(V, p)).real {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r ∧
            T.1.map (Function.Embedding.subtype (· ∈ S)) ≤ G} := measureReal_iUnion_fintype_le _
    _ = ∑ _ : {T : SimpleGraph S // T.IsTree},
          ((p : ℝ) ^ (r - 1) * (1 - (p : ℝ)) ^ (r * (Nat.card V - r))) := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        exact binomialRandom_real_ncard_connectedComponentMk_and_map_le p hv hS T.2
    _ = (Nat.card {T : SimpleGraph S // T.IsTree} : ℝ) *
          (p : ℝ) ^ (r - 1) * (1 - (p : ℝ)) ^ (r * (Nat.card V - r)) := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
          mul_assoc]

private lemma natCard_isTree_congr {W₁ W₂ : Type*} (φ : W₁ ≃ W₂) :
    Nat.card {T : SimpleGraph W₁ // T.IsTree} = Nat.card {T : SimpleGraph W₂ // T.IsTree} := by
  refine Nat.card_congr (Equiv.subtypeEquiv φ.simpleGraph fun T ↦ ?_)
  let iso : T ≃g φ.simpleGraph T :=
    { toEquiv := φ
      map_rel_iff' := by simp }
  exact iso.isTree_iff

/-- **Size-`r` component probability upper bound (`choose (r - 1)` on `Nat.card V - 1`)**: on a
finite vertex set `V`, for any `v ∈ V` and `1 ≤ r`, the probability under `G(V, p)` that the
connected component of `v` has cardinality `r` is at most
`((Nat.card V - 1).choose (r - 1) : ℝ) * t_r * p ^ (r - 1) * (1 - p) ^ (r * (Nat.card V - r))`,
where `t_r = Nat.card {T : SimpleGraph (Fin r) // T.IsTree}`. -/
theorem binomialRandom_real_ncard_connectedComponentMk_eq_le_choose_pred {V : Type*} [Finite V]
    (p : unitInterval) (v : V) {r : ℕ} (hr : 1 ≤ r) :
    (G(V, p)).real {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r} ≤
      ((Nat.card V - 1).choose (r - 1) : ℝ) *
        (Nat.card {T : SimpleGraph (Fin r) // T.IsTree} : ℝ) *
        (p : ℝ) ^ (r - 1) * (1 - (p : ℝ)) ^ (r * (Nat.card V - r)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let B : Finset (Finset V) := (Finset.univ.erase v).powersetCard (r - 1)
  have hsub : {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r} ⊆
      ⋃ A ∈ B, {G : SimpleGraph V |
        (G.connectedComponentMk v).supp = ((insert v A : Finset V) : Set V)} := by
    intro G hG
    let C : Finset V := ((G.connectedComponentMk v).supp.toFinite).toFinset
    have hvC : v ∈ C := (Set.Finite.mem_toFinset _).mpr ConnectedComponent.connectedComponentMk_mem
    have hcardC : #C = r := by
      rwa [← Set.ncard_eq_toFinset_card _ ((G.connectedComponentMk v).supp.toFinite)]
    let A : Finset V := C.erase v
    have hAB : A ∈ B := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, ?_⟩
      rw [Finset.card_erase_of_mem hvC, hcardC]
    refine Set.mem_biUnion hAB ?_
    rw [Set.mem_ofPred_eq, Finset.insert_erase hvC, Set.Finite.coe_toFinset]
  have hterm : ∀ A ∈ B,
      (G(V, p)).real {G : SimpleGraph V |
          (G.connectedComponentMk v).supp = ((insert v A : Finset V) : Set V)} ≤
        (Nat.card {T : SimpleGraph (Fin r) // T.IsTree} : ℝ) *
          (p : ℝ) ^ (r - 1) * (1 - (p : ℝ)) ^ (r * (Nat.card V - r)) := by
    intro A hA
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    have hvA : v ∉ A := fun hvA ↦ (Finset.mem_erase.mp (hAsub hvA)).1 rfl
    let S : Set V := ((insert v A : Finset V) : Set V)
    have hvS : v ∈ S := Finset.mem_coe.mpr (Finset.mem_insert_self v A)
    have hS : S.ncard = r := by
      rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hvA, hAcard, Nat.sub_add_cancel hr]
    have hcardS : Nat.card ↥S = r := (Nat.card_coe_set_eq S).trans hS
    have htree_eq : Nat.card {T : SimpleGraph S // T.IsTree} =
        Nat.card {T : SimpleGraph (Fin r) // T.IsTree} :=
      natCard_isTree_congr (Finite.equivFinOfCardEq hcardS)
    rw [← htree_eq]
    exact binomialRandom_real_connectedComponentMk_supp_eq_le p hvS hS
  have hcardB : #B = (Nat.card V - 1).choose (r - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Nat.card_eq_fintype_card]
  calc
    (G(V, p)).real {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r}
      ≤ (G(V, p)).real (⋃ A ∈ B, {G : SimpleGraph V |
          (G.connectedComponentMk v).supp = ((insert v A : Finset V) : Set V)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ A ∈ B, (G(V, p)).real {G : SimpleGraph V |
          (G.connectedComponentMk v).supp = ((insert v A : Finset V) : Set V)} :=
        measureReal_biUnion_finset_le B _
    _ ≤ ∑ _ ∈ B, ((Nat.card {T : SimpleGraph (Fin r) // T.IsTree} : ℝ) *
          (p : ℝ) ^ (r - 1) * (1 - (p : ℝ)) ^ (r * (Nat.card V - r))) :=
        Finset.sum_le_sum hterm
    _ = ((Nat.card V - 1).choose (r - 1) : ℝ) *
          (Nat.card {T : SimpleGraph (Fin r) // T.IsTree} : ℝ) *
          (p : ℝ) ^ (r - 1) * (1 - (p : ℝ)) ^ (r * (Nat.card V - r)) := by
        rw [Finset.sum_const, hcardB, nsmul_eq_mul]
        ring

/-- **Size-`r` component probability upper bound (`choose (r - 1)` on `Nat.card V`)**: weakened
binomial form bounding `((Nat.card V - 1).choose (r - 1))` above by `((Nat.card V).choose (r - 1))`.
-/
theorem binomialRandom_real_ncard_connectedComponentMk_eq_le_choose {V : Type*} [Finite V]
    (p : unitInterval) (v : V) {r : ℕ} (hr : 1 ≤ r) :
    (G(V, p)).real {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r} ≤
      ((Nat.card V).choose (r - 1) : ℝ) *
        (Nat.card {T : SimpleGraph (Fin r) // T.IsTree} : ℝ) *
        (p : ℝ) ^ (r - 1) * (1 - (p : ℝ)) ^ (r * (Nat.card V - r)) := by
  refine (binomialRandom_real_ncard_connectedComponentMk_eq_le_choose_pred p v hr).trans ?_
  have h1 : 0 ≤ (p : ℝ) := unitInterval.nonneg'
  have h2 : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  gcongr
  exact Nat.sub_le (Nat.card V) 1

end ComponentTreeBounds

/-! ### 3. Component-range existence, small-component vertex sums, and union bounds -/

section RangeAndSums

/-- A connected component of `G` has `ncard` in `I` if and only if the connected component of some
vertex `v : V` has `ncard` in `I`. -/
theorem exists_connectedComponent_ncard_mem_iff {V : Type*} (G : SimpleGraph V) (I : Set ℕ) :
    (∃ c : G.ConnectedComponent, c.supp.ncard ∈ I) ↔
      ∃ v : V, (G.connectedComponentMk v).supp.ncard ∈ I :=
  ConnectedComponent.exists

/-- On a finite vertex set `V`, the number of vertices lying in connected components of size at
most `K` is bounded above by `∑ v : V, |C_G(v)| * 1_{|C_G(v)| ≤ K}` (via the pointwise inequality
`1 ≤ |C_G(v)|`). -/
theorem ncard_setOf_ncard_connectedComponentMk_le_le_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (K : ℝ) :
    ({v : V | ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ K}.ncard : ℝ) ≤
      ∑ v : V, if ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ K then
        ((G.connectedComponentMk v).supp.ncard : ℝ) else 0 := by
  classical
  have hcard : ({v : V | ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ K}.ncard : ℝ) =
      ∑ v : V, if ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ K then (1 : ℝ) else 0 := by
    have hfin := Set.toFinite {v : V | ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ K}
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have htf : hfin.toFinset =
        Finset.univ.filter (fun v : V ↦ ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ K) := by
      ext v; simp
    rw [htf, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  rw [hcard]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs with hv
  · have hpos : 1 ≤ (G.connectedComponentMk v).supp.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
    exact_mod_cast hpos
  · exact le_rfl

/-- Finite vertex union bound under `G(V, p)`: the probability that some vertex `v : V` satisfies
`P G v` is at most `∑ v : V, (G(V, p)).real {G | P G v}`. -/
theorem binomialRandom_real_exists_le {V : Type*} [Fintype V] (p : unitInterval)
    (P : SimpleGraph V → V → Prop) :
    (G(V, p)).real {G : SimpleGraph V | ∃ v : V, P G v} ≤
      ∑ v : V, (G(V, p)).real {G : SimpleGraph V | P G v} := by
  rw [Set.ofPred_exists]
  exact measureReal_iUnion_fintype_le _

/-- **Component-range union bound (`Set ℕ` form)**: for any subset `I : Set ℕ` on a finite vertex
type `V`, the probability under `G(V, p)` that some connected component has cardinality in `I` is
at most the sum over `v : V` and `r ∈ {1, ..., Fintype.card V}` of `I.indicator` of
`(G(V, p)).real {G | (G.connectedComponentMk v).supp.ncard = r}`. -/
theorem binomialRandom_real_exists_connectedComponent_mem_set_le {V : Type*} [Fintype V]
    (p : unitInterval) (I : Set ℕ) :
    (G(V, p)).real {G : SimpleGraph V | ∃ c : G.ConnectedComponent, c.supp.ncard ∈ I} ≤
      ∑ v : V, ∑ r ∈ Finset.Icc 1 (Fintype.card V),
        I.indicator (fun r ↦ (G(V, p)).real
          {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r}) r := by
  classical
  have hex : {G : SimpleGraph V | ∃ c : G.ConnectedComponent, c.supp.ncard ∈ I} =
      {G : SimpleGraph V | ∃ v : V, (G.connectedComponentMk v).supp.ncard ∈ I} := by
    ext G; exact exists_connectedComponent_ncard_mem_iff G I
  rw [hex]
  refine (binomialRandom_real_exists_le p _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  let R : Finset ℕ := (Finset.Icc 1 (Fintype.card V)).filter (· ∈ I)
  have hsub : {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard ∈ I} ⊆
      ⋃ r ∈ R, {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r} := by
    intro G hG
    have h1 : 1 ≤ (G.connectedComponentMk v).supp.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
    have h2 : (G.connectedComponentMk v).supp.ncard ≤ Fintype.card V := by
      have hle := Set.ncard_le_ncard (Set.subset_univ (G.connectedComponentMk v).supp)
        (Set.toFinite _)
      rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at hle
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hG⟩) rfl
  calc
    (G(V, p)).real {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard ∈ I}
      ≤ (G(V, p)).real
          (⋃ r ∈ R, {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ r ∈ R, (G(V, p)).real {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r} :=
        measureReal_biUnion_finset_le R _
    _ = ∑ r ∈ Finset.Icc 1 (Fintype.card V),
          I.indicator (fun r ↦ (G(V, p)).real
            {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r}) r := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r ∈ I <;> simp [Set.indicator, hr]

/-- **Component-range union bound (`Finset ℕ` form)**: for any finite range `I : Finset ℕ` on a
finite vertex type `V`, the probability under `G(V, p)` that some connected component has
cardinality in `I` is at most
`∑ v : V, ∑ r ∈ I, (G(V, p)).real {G | (G.connectedComponentMk v).supp.ncard = r}`. -/
theorem binomialRandom_real_exists_connectedComponent_mem_le {V : Type*} [Fintype V]
    (p : unitInterval) (I : Finset ℕ) :
    (G(V, p)).real {G : SimpleGraph V | ∃ c : G.ConnectedComponent, c.supp.ncard ∈ I} ≤
      ∑ v : V, ∑ r ∈ I,
        (G(V, p)).real {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r} := by
  have hex : {G : SimpleGraph V | ∃ c : G.ConnectedComponent, c.supp.ncard ∈ (I : Set ℕ)} =
      {G : SimpleGraph V | ∃ v : V, (G.connectedComponentMk v).supp.ncard ∈ I} := by
    ext G; exact exists_connectedComponent_ncard_mem_iff G (I : Set ℕ)
  change (G(V, p)).real {G : SimpleGraph V | ∃ c : G.ConnectedComponent, c.supp.ncard ∈ (I : Set ℕ)}
    ≤ _
  rw [hex]
  refine (binomialRandom_real_exists_le p _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  have hsub : {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard ∈ I} ⊆
      ⋃ r ∈ I, {G : SimpleGraph V | (G.connectedComponentMk v).supp.ncard = r} :=
    fun G hG ↦ Set.mem_biUnion hG rfl
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le I _)

end RangeAndSums

end PaperLib.SimpleGraph
