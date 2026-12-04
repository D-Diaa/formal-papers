module

public import PaperLib.Combinatorics.GraphFactor.ParityFactor
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle

import Mathlib.Combinatorics.SimpleGraph.Hall

/-!
# `{1, 2}`-Factors, Finite Bipartite Matchings, and Double-Cover Lifts

This module develops `{1, 2}`-factors (`PaperLib.SimpleGraph.IsOneTwoFactor` and
`PaperLib.SimpleGraph.HasOneTwoFactor`), their finite bipartite characterization via perfect
matchings, and lifting results for `SimpleGraph.bipartiteDoubleCover`.

## Main definitions

* `PaperLib.SimpleGraph.IsOneTwoFactor`: spanning subgraph whose connected components are uniformly
  `1`-regular or uniformly `2`-regular.
* `PaperLib.SimpleGraph.HasOneTwoFactor`: existence of a `{1, 2}`-factor in a simple graph.
* `PaperLib.SimpleGraph.doubleCoverLiftSet`: lift of a vertex subset to `V ⊕ V`.
* `PaperLib.SimpleGraph.bipartiteDoubleCoverInduceIso`: canonical isomorphism between the induced
  subgraph of `G.bipartiteDoubleCover` on `doubleCoverLiftSet S` and
  `(G.induce S).bipartiteDoubleCover`.
* `PaperLib.SimpleGraph.Copy.cycleFourBipartiteDoubleCover`: lift of a `4`-cycle copy to the
  bipartite double cover.

## Main results

* `PaperLib.SimpleGraph.isOneTwoFactor_iff_local`,
  `PaperLib.SimpleGraph.isOneTwoFactor_iff_degree`,
  `PaperLib.SimpleGraph.isOneTwoFactor_iff_regular_components`,
  `PaperLib.SimpleGraph.Iso.isOneTwoFactor_map`, `PaperLib.SimpleGraph.Iso.hasOneTwoFactor_iff`:
  local, degree, and regular-component characterizations, and invariance under graph isomorphisms.
* `PaperLib.SimpleGraph.IsOneTwoFactor.isGFFactor`,
  `PaperLib.SimpleGraph.HasOneTwoFactor.hasGFFactor`,
  `PaperLib.SimpleGraph.hasGFFactor_one_two_pathGraph_three`,
  `PaperLib.SimpleGraph.not_hasOneTwoFactor_pathGraph_three`: implication to `(1, 2)`-factors and
  strict separation witnessed by `pathGraph 3`.
* `PaperLib.SimpleGraph.Subgraph.IsPerfectMatching.isOneTwoFactor_spanningCoe`,
  `PaperLib.SimpleGraph.HasOneTwoFactor.of_isPerfectMatching`,
  `PaperLib.SimpleGraph.hasOneTwoFactor_iff_exists_isPerfectMatching_of_isBipartite`: finite
  bipartite equivalence between having a `{1, 2}`-factor and admitting a perfect matching.
* `PaperLib.SimpleGraph.IsOneTwoFactor.bipartiteDoubleCover`,
  `PaperLib.SimpleGraph.HasOneTwoFactor.bipartiteDoubleCover`,
  `PaperLib.SimpleGraph.cycleGraph_four_isContained_bipartiteDoubleCover`,
  `PaperLib.SimpleGraph.exists_disjoint_induced_cycleGraph_four_bipartiteDoubleCover`,
  `PaperLib.SimpleGraph.HasInducedCycle.two_mul_bipartiteDoubleCover_of_odd`: lifts of
  `{1, 2}`-factors, `4`-cycles, and odd induced cycles to the bipartite double cover.

## References

* Béla Bollobás, *Modern Graph Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-0619-4`.
* Bob Chen, Jeong Han Kim, Michael Tait, and Jacques Verstraete, *On coupon colorings of graphs*,
  Discrete Applied Mathematics 193 (2015), 94–101. DOI: `10.1016/j.dam.2015.04.026`.
* Michael A. Henning, *A survey of selected recent results on total domination in graphs*,
  Discrete Mathematics 309(1) (2009), 32–63. DOI: `10.1016/j.disc.2007.12.044`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. `{1, 2}`-Factors and Characterizations -/

section OneTwoFactor

variable {V W : Type*}

/-- A spanning subgraph `F` of `G` is a **`{1, 2}`-factor** of `G` if `F ≤ G` and every
connected component of `F` is uniformly `1`-regular or uniformly `2`-regular in neighbor-set
cardinality. -/
@[expose]
def IsOneTwoFactor (F G : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∀ c : F.ConnectedComponent,
    (∀ v ∈ c.supp, (F.neighborSet v).encard = 1) ∨
      (∀ v ∈ c.supp, (F.neighborSet v).encard = 2)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsOneTwoFactor`. -/
theorem isOneTwoFactor_def (F G : SimpleGraph V) :
    IsOneTwoFactor F G = (F ≤ G ∧ ∀ c : F.ConnectedComponent,
      (∀ v ∈ c.supp, (F.neighborSet v).encard = 1) ∨
        (∀ v ∈ c.supp, (F.neighborSet v).encard = 2)) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsOneTwoFactor`. -/
@[grind =]
theorem isOneTwoFactor_iff {F G : SimpleGraph V} :
    IsOneTwoFactor F G ↔
      F ≤ G ∧ ∀ c : F.ConnectedComponent,
        (∀ v ∈ c.supp, (F.neighborSet v).encard = 1) ∨
          (∀ v ∈ c.supp, (F.neighborSet v).encard = 2) :=
  Iff.rfl

/-- A graph `G` **has a `{1, 2}`-factor** if there exists a spanning subgraph `F` satisfying
`IsOneTwoFactor F G`. -/
@[expose]
def HasOneTwoFactor (G : SimpleGraph V) : Prop :=
  ∃ F : SimpleGraph V, IsOneTwoFactor F G

/-- Definitional expansion of `PaperLib.SimpleGraph.HasOneTwoFactor`. -/
theorem hasOneTwoFactor_def (G : SimpleGraph V) :
    HasOneTwoFactor G = ∃ F : SimpleGraph V, IsOneTwoFactor F G :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.HasOneTwoFactor`. -/
@[grind =]
theorem hasOneTwoFactor_iff {G : SimpleGraph V} :
    HasOneTwoFactor G ↔ ∃ F : SimpleGraph V, IsOneTwoFactor F G :=
  Iff.rfl

/-- A `{1, 2}`-factor `F` of `G` is a spanning subgraph (`F ≤ G`). -/
theorem IsOneTwoFactor.le {F G : SimpleGraph V} (h : IsOneTwoFactor F G) : F ≤ G :=
  h.1

/-- Monotonicity of `PaperLib.SimpleGraph.IsOneTwoFactor` in the ambient graph. -/
theorem IsOneTwoFactor.mono {F G G' : SimpleGraph V} (h : IsOneTwoFactor F G) (hle : G ≤ G') :
    IsOneTwoFactor F G' :=
  ⟨h.le.trans hle, h.2⟩

/-- Monotonicity of `PaperLib.SimpleGraph.HasOneTwoFactor` in the ambient graph. -/
theorem HasOneTwoFactor.mono {G G' : SimpleGraph V} (h : HasOneTwoFactor G) (hle : G ≤ G') :
    HasOneTwoFactor G' :=
  let ⟨F, hF⟩ := h
  ⟨F, hF.mono hle⟩

private lemma encard_neighborSet_eq_of_walk {F : SimpleGraph V}
    (hadj : ∀ ⦃a b : V⦄, F.Adj a b → (F.neighborSet a).encard = (F.neighborSet b).encard)
    {u v : V} (p : F.Walk u v) :
    (F.neighborSet u).encard = (F.neighborSet v).encard := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj h).trans ih

/-- Local characterization of `PaperLib.SimpleGraph.IsOneTwoFactor`: `F ≤ G`, every vertex has
`F`-degree `1` or `2` (in `Set.encard`), and adjacent vertices in `F` have equal `F`-degree. -/
theorem isOneTwoFactor_iff_local {F G : SimpleGraph V} :
    IsOneTwoFactor F G ↔
      F ≤ G ∧ (∀ v : V, (F.neighborSet v).encard = 1 ∨ (F.neighborSet v).encard = 2) ∧
        (∀ ⦃u v : V⦄, F.Adj u v → (F.neighborSet u).encard = (F.neighborSet v).encard) := by
  rw [isOneTwoFactor_iff]
  refine and_congr_right fun _ ↦ ⟨fun hc ↦ ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩, fun ⟨hv, hadj⟩ c ↦ ?_⟩
  · rcases hc (F.connectedComponentMk v) with h1 | h2
    · exact Or.inl (h1 v rfl)
    · exact Or.inr (h2 v rfl)
  · have hu : u ∈ (F.connectedComponentMk u).supp := rfl
    have hv' : v ∈ (F.connectedComponentMk u).supp :=
      (F.connectedComponentMk u).mem_supp_of_adj_mem_supp hu huv
    rcases hc (F.connectedComponentMk u) with h1 | h2
    · exact (h1 u hu).trans (h1 v hv').symm
    · exact (h2 u hu).trans (h2 v hv').symm
  · obtain ⟨u, rfl⟩ := c.exists_rep
    have hreach : ∀ v ∈ (F.connectedComponentMk u).supp,
        (F.neighborSet v).encard = (F.neighborSet u).encard := fun v hv' ↦ by
      obtain ⟨p⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ v).mp hv')
      exact encard_neighborSet_eq_of_walk hadj p
    rcases hv u with h1 | h2
    · exact Or.inl fun v hv' ↦ (hreach v hv').trans h1
    · exact Or.inr fun v hv' ↦ (hreach v hv').trans h2

/-- Degree characterization of `PaperLib.SimpleGraph.IsOneTwoFactor` for a locally finite subgraph
`F`. -/
theorem isOneTwoFactor_iff_degree {F G : SimpleGraph V} [F.LocallyFinite] :
    IsOneTwoFactor F G ↔
      F ≤ G ∧ (∀ v : V, F.degree v = 1 ∨ F.degree v = 2) ∧
        (∀ ⦃u v : V⦄, F.Adj u v → F.degree u = F.degree v) := by
  rw [isOneTwoFactor_iff_local]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun v ↦ ?_
    rw [F.encard_neighborSet v]
    norm_cast
  · refine forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ ?_
    rw [F.encard_neighborSet u, F.encard_neighborSet v, Nat.cast_inj]

/-- Every vertex in an induced connected component `F.induce c.supp` has a finite neighbor set when
`F` is locally finite, since all `F`-neighbors of `v ∈ c.supp` remain in `c.supp`. -/
scoped instance instFintypeInduceSuppNeighborSet {F : SimpleGraph V} (c : F.ConnectedComponent)
    (v : c.supp) [Fintype (F.neighborSet v.1)] :
    Fintype ((F.induce c.supp).neighborSet v) :=
  Fintype.ofEquiv (F.neighborSet v.1)
    { toFun := fun w ↦ ⟨⟨w.1, c.mem_supp_of_adj_mem_supp v.2 w.2⟩, w.2⟩
      invFun := fun w ↦ ⟨w.1.1, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma degree_induce_supp {F : SimpleGraph V} (c : F.ConnectedComponent) (v : c.supp)
    [Fintype (F.neighborSet v.1)] [Fintype ((F.induce c.supp).neighborSet v)] :
    (F.induce c.supp).degree v = F.degree v.1 := by
  rw [← (F.induce c.supp).card_neighborSet_eq_degree, ← F.card_neighborSet_eq_degree]
  exact Fintype.card_congr
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩
      invFun := fun w ↦ ⟨⟨w.1, c.mem_supp_of_adj_mem_supp v.2 w.2⟩, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Regular-component characterization of `PaperLib.SimpleGraph.IsOneTwoFactor`: a locally finite
spanning subgraph `F` of `G` is a `{1, 2}`-factor if and only if each connected component of `F` is
`1`-regular or `2`-regular. -/
theorem isOneTwoFactor_iff_regular_components {F G : SimpleGraph V} [F.LocallyFinite] :
    IsOneTwoFactor F G ↔
      F ≤ G ∧ ∀ c : F.ConnectedComponent,
        (F.induce c.supp).IsRegularOfDegree 1 ∨ (F.induce c.supp).IsRegularOfDegree 2 := by
  rw [isOneTwoFactor_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
  have hdeg1 :
      (∀ v ∈ c.supp, (F.neighborSet v).encard = 1) ↔ (F.induce c.supp).IsRegularOfDegree 1 := by
    refine ⟨fun h v ↦ ?_, fun h v hv ↦ ?_⟩
    · rw [degree_induce_supp]
      have hv1 := h v.1 v.2
      rw [F.encard_neighborSet v.1] at hv1
      exact Nat.cast_injective hv1
    · rw [F.encard_neighborSet v, ← degree_induce_supp c ⟨v, hv⟩, h ⟨v, hv⟩, Nat.cast_one]
  have hdeg2 :
      (∀ v ∈ c.supp, (F.neighborSet v).encard = 2) ↔ (F.induce c.supp).IsRegularOfDegree 2 := by
    refine ⟨fun h v ↦ ?_, fun h v hv ↦ ?_⟩
    · rw [degree_induce_supp]
      have hv2 := h v.1 v.2
      rw [F.encard_neighborSet v.1] at hv2
      exact Nat.cast_injective hv2
    · rw [F.encard_neighborSet v, ← degree_induce_supp c ⟨v, hv⟩, h ⟨v, hv⟩, Nat.cast_ofNat]
  exact or_congr hdeg1 hdeg2

private lemma map_le_of_le_iso {G : SimpleGraph V} {G' : SimpleGraph W} {F : SimpleGraph V}
    (hFG : F ≤ G) (e : G ≃g G') : F.map e.toEquiv.toEmbedding ≤ G' := by
  intro x y hxy
  obtain ⟨u, v, huv, rfl, rfl⟩ := (F.map_adj e.toEquiv.toEmbedding x y).mp hxy
  exact e.map_adj_iff.mpr (hFG huv)

private lemma encard_neighborSet_map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (F : SimpleGraph V) (e : G ≃g G') (w : W) :
    ((F.map e.toEquiv.toEmbedding).neighborSet w).encard =
      (F.neighborSet (e.symm w)).encard := by
  have hw : w = e.toEquiv.toEmbedding (e.symm w) := (e.apply_symm_apply w).symm
  conv_lhs => rw [hw]
  rw [F.neighborSet_map e.toEquiv.toEmbedding (e.symm w),
    e.toEquiv.toEmbedding.injective.encard_image]

/-- Transporting a `{1, 2}`-factor along a graph isomorphism `e : G ≃g G'`. -/
theorem Iso.isOneTwoFactor_map {F G : SimpleGraph V} {G' : SimpleGraph W}
    (h : IsOneTwoFactor F G) (e : G ≃g G') :
    IsOneTwoFactor (F.map e.toEquiv.toEmbedding) G' := by
  rw [isOneTwoFactor_iff_local] at h ⊢
  refine ⟨map_le_of_le_iso h.1 e, fun w ↦ ?_, fun u' v' huv' ↦ ?_⟩
  · rw [encard_neighborSet_map_iso F e w]
    exact h.2.1 (e.symm w)
  · rw [encard_neighborSet_map_iso F e u', encard_neighborSet_map_iso F e v']
    obtain ⟨u, v, huv, hu, hv⟩ := (F.map_adj e.toEquiv.toEmbedding u' v').mp huv'
    have hu' : e.symm u' = u := by simpa using congrArg e.symm hu.symm
    have hv' : e.symm v' = v := by simpa using congrArg e.symm hv.symm
    rw [hu', hv']
    exact h.2.2 huv

/-- Graph isomorphisms preserve and reflect the existence of a `{1, 2}`-factor. -/
theorem Iso.hasOneTwoFactor_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    HasOneTwoFactor G ↔ HasOneTwoFactor G' := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨F.map e.toEquiv.toEmbedding, Iso.isOneTwoFactor_map hF e⟩
  · rintro ⟨F', hF'⟩
    exact ⟨F'.map e.symm.toEquiv.toEmbedding, Iso.isOneTwoFactor_map hF' e.symm⟩

/-- Every `{1, 2}`-factor of `G` is in particular a `(1, 2)`-factor (`SimpleGraph.IsGFFactor`). -/
theorem IsOneTwoFactor.isGFFactor {F G : SimpleGraph V} (h : IsOneTwoFactor F G) :
    F.IsGFFactor (fun _ ↦ 1) (fun _ ↦ 2) G := by
  rw [isOneTwoFactor_iff_local] at h
  rw [isGFFactor_iff]
  refine ⟨h.1, fun v ↦ ?_⟩
  rcases h.2.1 v with h1 | h2
  · obtain ⟨w, hw⟩ := Set.encard_eq_one.mp h1
    simp [hw]
  · obtain ⟨w₁, w₂, hne, hw⟩ := Set.encard_eq_two.mp h2
    simp [hw, Set.ncard_pair hne]

/-- Every graph admitting a `{1, 2}`-factor admits a `(1, 2)`-factor (`SimpleGraph.HasGFFactor`). -/
theorem HasOneTwoFactor.hasGFFactor {G : SimpleGraph V} (h : HasOneTwoFactor G) :
    G.HasGFFactor (fun _ ↦ 1) (fun _ ↦ 2) :=
  let ⟨F, hF⟩ := h
  ⟨F, hF.isGFFactor⟩

/-- Positive witness for `(1, 2)`-factors: the 3-vertex path `pathGraph 3` admits a
`(1, 2)`-factor (namely itself). -/
theorem hasGFFactor_one_two_pathGraph_three :
    (pathGraph 3).HasGFFactor (fun _ ↦ 1) (fun _ ↦ 2) := by
  rw [hasGFFactor_iff]
  refine ⟨pathGraph 3, ?_⟩
  rw [isGFFactor_iff_degree]
  refine ⟨le_rfl, fun v ↦ ?_⟩
  have hdeg : (pathGraph 3).degree v = if v = 1 then 2 else 1 := by
    have hns : (pathGraph 3).neighborFinset v =
        if v = 0 then {1} else if v = 1 then {0, 2} else {1} := by
      ext w
      fin_cases v <;> fin_cases w <;> simp [pathGraph_adj]
    rw [← (pathGraph 3).card_neighborFinset_eq_degree, hns]
    fin_cases v <;> decide
  rw [hdeg]
  split_ifs <;> omega

/-- Negative witness separating `{1, 2}`-factors from `(1, 2)`-factors: `pathGraph 3` has no
`{1, 2}`-factor. -/
theorem not_hasOneTwoFactor_pathGraph_three : ¬ HasOneTwoFactor (pathGraph 3) := by
  classical
  rintro ⟨F, hF⟩
  have hle : F ≤ pathGraph 3 := hF.le
  rw [isOneTwoFactor_iff_degree] at hF
  have hdeg_le : ∀ v : Fin 3, F.degree v ≤ (pathGraph 3).degree v :=
    fun v ↦ degree_le_of_le hle
  have hdeg0_p : (pathGraph 3).degree 0 = 1 := by
    have : (pathGraph 3).neighborFinset 0 = {1} := by
      ext w; fin_cases w <;> simp [pathGraph_adj]
    rw [← (pathGraph 3).card_neighborFinset_eq_degree, this, Finset.card_singleton]
  have hdeg2_p : (pathGraph 3).degree 2 = 1 := by
    have : (pathGraph 3).neighborFinset 2 = {1} := by
      ext w; fin_cases w <;> simp [pathGraph_adj]
    rw [← (pathGraph 3).card_neighborFinset_eq_degree, this, Finset.card_singleton]
  have hdeg0 : F.degree 0 = 1 := by
    have h0 := hF.2.1 0
    have hle0 := hdeg_le 0
    omega
  have hdeg2 : F.degree 2 = 1 := by
    have h2 := hF.2.1 2
    have hle2 := hdeg_le 2
    omega
  have hadj01 : F.Adj 0 1 := by
    obtain ⟨w, hw⟩ := (F.degree_pos_iff_exists_adj 0).mp (by omega)
    have hpw : (pathGraph 3).Adj 0 w := hle hw
    have hw1 : w = 1 := by
      fin_cases w <;> simp [pathGraph_adj] at hpw ⊢
    exact hw1 ▸ hw
  have hadj21 : F.Adj 2 1 := by
    obtain ⟨w, hw⟩ := (F.degree_pos_iff_exists_adj 2).mp (by omega)
    have hpw : (pathGraph 3).Adj 2 w := hle hw
    have hw1 : w = 1 := by
      fin_cases w <;> simp [pathGraph_adj] at hpw ⊢
    exact hw1 ▸ hw
  have hdeg1 : F.degree 1 = 1 := (hF.2.2 hadj01).symm.trans hdeg0
  have hsub : ({0, 2} : Finset (Fin 3)) ⊆ F.neighborFinset 1 := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact hadj01.symm
    · exact hadj21.symm
  have htwo : 2 ≤ F.degree 1 := by
    rw [← F.card_neighborFinset_eq_degree]
    exact le_trans (by decide) (Finset.card_le_card hsub)
  omega

end OneTwoFactor

/-! ### 2. Perfect Matchings and Finite Bipartite Characterization -/

section BipartiteOneTwoFactor

variable {V : Type*} {G : SimpleGraph V}

/-- The spanning graph underlying a perfect matching `M : G.Subgraph` is a `{1, 2}`-factor of `G`.
-/
theorem Subgraph.IsPerfectMatching.isOneTwoFactor_spanningCoe {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : IsOneTwoFactor M.spanningCoe G := by
  refine ⟨M.spanningCoe_le, fun c ↦ Or.inl fun v _ ↦ ?_⟩
  obtain ⟨w, hw, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM v
  have hns : M.spanningCoe.neighborSet v = {w} := by
    ext u
    rw [mem_neighborSet, Subgraph.spanningCoe_adj, Set.mem_singleton_iff]
    exact ⟨fun hu ↦ huniq u hu, fun hu ↦ hu ▸ hw⟩
  rw [hns, Set.encard_singleton]

/-- Any graph admitting a perfect matching admits a `{1, 2}`-factor. -/
theorem HasOneTwoFactor.of_isPerfectMatching {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    HasOneTwoFactor G :=
  ⟨M.spanningCoe, Subgraph.IsPerfectMatching.isOneTwoFactor_spanningCoe hM⟩

private lemma card_le_card_biUnion_of_const_degree [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {k : ℕ} (hk : 0 < k) (A : Finset V)
    (hA : ∀ u ∈ A, F.degree u = k)
    (hB : ∀ w ∈ A.biUnion (fun v ↦ F.neighborFinset v), F.degree w = k) :
    A.card ≤ (A.biUnion (fun v ↦ F.neighborFinset v)).card := by
  let B : Finset V := A.biUnion (fun v ↦ F.neighborFinset v)
  have hleft :
      (∑ u ∈ A, ∑ w ∈ B, if F.Adj u w then 1 else 0) = A.card * k := by
    calc
      (∑ u ∈ A, ∑ w ∈ B, if F.Adj u w then 1 else 0)
          = ∑ u ∈ A, (B.filter (F.Adj u)).card := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ _u ∈ A, k := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hfilt : B.filter (F.Adj u) = F.neighborFinset u := by
              ext w
              simp only [Finset.mem_filter, mem_neighborFinset, and_iff_right_iff_imp]
              intro hadj
              exact Finset.mem_biUnion.mpr ⟨u, hu, (F.mem_neighborFinset u w).mpr hadj⟩
            rw [hfilt, F.card_neighborFinset_eq_degree, hA u hu]
      _ = A.card * k := by rw [Finset.sum_const, smul_eq_mul]
  have hright :
      (∑ u ∈ A, ∑ w ∈ B, if F.Adj u w then 1 else 0) ≤ B.card * k := by
    rw [Finset.sum_comm]
    calc
      (∑ w ∈ B, ∑ u ∈ A, if F.Adj u w then 1 else 0)
          = ∑ w ∈ B, (A.filter (fun u ↦ F.Adj u w)).card := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id]
      _ ≤ ∑ _w ∈ B, k := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hsub : A.filter (fun u ↦ F.Adj u w) ⊆ F.neighborFinset w := by
              intro u hu
              rw [Finset.mem_filter] at hu
              exact (F.mem_neighborFinset w u).mpr hu.2.symm
            exact (Finset.card_le_card hsub).trans_eq
              ((F.card_neighborFinset_eq_degree w).trans (hB w hw))
      _ = B.card * k := by rw [Finset.sum_const, smul_eq_mul]
  exact Nat.le_of_mul_le_mul_right (hleft.symm.trans_le hright) hk

private lemma card_le_card_biUnion_neighborFinset_of_isOneTwoFactor [Fintype V] [DecidableEq V]
    {F G : SimpleGraph V} [DecidableRel F.Adj] (hF : IsOneTwoFactor F G) (S : Finset V) :
    S.card ≤ (S.biUnion (fun v ↦ F.neighborFinset v)).card := by
  have hdeg := (isOneTwoFactor_iff_degree.mp hF).2
  let S₁ : Finset V := S.filter fun v ↦ F.degree v = 1
  let S₂ : Finset V := S.filter fun v ↦ F.degree v = 2
  let T₁ : Finset V := S₁.biUnion (fun v ↦ F.neighborFinset v)
  let T₂ : Finset V := S₂.biUnion (fun v ↦ F.neighborFinset v)
  have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    have h1 : F.degree v = 1 := (Finset.mem_filter.mp hv₁).2
    have h2 : F.degree v = 2 := (Finset.mem_filter.mp hv₂).2
    omega
  have hS_union : S₁ ∪ S₂ = S := by
    ext v
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases hdeg.1 v with h1 | h2
      · exact Or.inl ⟨hv, h1⟩
      · exact Or.inr ⟨hv, h2⟩
  have hT₁_deg : ∀ w ∈ T₁, F.degree w = 1 := fun w hw ↦ by
    obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
    exact (hdeg.2 ((F.mem_neighborFinset u w).mp hwu)).symm.trans (Finset.mem_filter.mp hu).2
  have hT₂_deg : ∀ w ∈ T₂, F.degree w = 2 := fun w hw ↦ by
    obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
    exact (hdeg.2 ((F.mem_neighborFinset u w).mp hwu)).symm.trans (Finset.mem_filter.mp hu).2
  have hT_disj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    have h1 := hT₁_deg w hw₁
    have h2 := hT₂_deg w hw₂
    omega
  have hT_sub : T₁ ∪ T₂ ⊆ S.biUnion (fun v ↦ F.neighborFinset v) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw₁ | hw₂
    · obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw₁
      exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_filter.mp hu).1, hwu⟩
    · obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw₂
      exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_filter.mp hu).1, hwu⟩
  have hle1 : S₁.card ≤ T₁.card :=
    card_le_card_biUnion_of_const_degree one_pos S₁ (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
      hT₁_deg
  have hle2 : S₂.card ≤ T₂.card :=
    card_le_card_biUnion_of_const_degree two_pos S₂ (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
      hT₂_deg
  calc
    S.card = (S₁ ∪ S₂).card := by rw [hS_union]
    _ = S₁.card + S₂.card := Finset.card_union_of_disjoint hS_disj
    _ ≤ T₁.card + T₂.card := Nat.add_le_add hle1 hle2
    _ = (T₁ ∪ T₂).card := (Finset.card_union_of_disjoint hT_disj).symm
    _ ≤ (S.biUnion (fun v ↦ F.neighborFinset v)).card := Finset.card_le_card hT_sub

/-- A finite bipartite graph has a `{1, 2}`-factor if and only if it has a perfect matching. -/
theorem hasOneTwoFactor_iff_exists_isPerfectMatching_of_isBipartite [Finite V]
    (hG : G.IsBipartite) :
    HasOneTwoFactor G ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨F, hF⟩
    cases nonempty_fintype V
    classical
    obtain ⟨A, B, hAB⟩ := hG.exists_isBipartiteWith
    have hbip : F.IsBipartiteWith A B :=
      { disjoint := hAB.disjoint
        mem_of_adj := fun _ _ hadj ↦ hAB.mem_of_adj (hF.le hadj) }
    have hhall : ∀ s : Set V, s.ncard ≤ (⋃ x ∈ s, F.neighborSet x).ncard := fun s ↦ by
      have hfin := card_le_card_biUnion_neighborFinset_of_isOneTwoFactor hF s.toFinset
      have hset :
          ((s.toFinset.biUnion (fun v ↦ F.neighborFinset v) : Finset V) : Set V) =
            ⋃ x ∈ s, F.neighborSet x := by
        ext w
        simp
      rw [← Set.ncard_coe_finset (s.toFinset.biUnion _), hset,
        ← Set.ncard_coe_finset s.toFinset, Set.coe_toFinset] at hfin
      exact hfin
    obtain ⟨M, hM⟩ := F.exists_isPerfectMatching_of_forall_ncard_le hbip hhall
    exact ⟨G.toSubgraph M.spanningCoe (M.spanningCoe_le.trans hF.le),
      (Subgraph.IsPerfectMatching.toSubgraph_iff _).mpr hM⟩
  · rintro ⟨M, hM⟩
    exact HasOneTwoFactor.of_isPerfectMatching hM

end BipartiteOneTwoFactor

/-! ### 3. Bipartite Double-Cover Lifts -/

section DoubleCoverLifts

variable {V : Type*}

/-- The lift of a vertex subset `S : Set V` to the bipartite double cover `V ⊕ V`, containing both
copies `Sum.inl v` and `Sum.inr v` for each `v ∈ S`. -/
@[expose]
def doubleCoverLiftSet (S : Set V) : Set (V ⊕ V) :=
  {x | Sum.elim (· ∈ S) (· ∈ S) x}

/-- Definitional expansion of `PaperLib.SimpleGraph.doubleCoverLiftSet`. -/
theorem doubleCoverLiftSet_def (S : Set V) :
    doubleCoverLiftSet S = {x | Sum.elim (· ∈ S) (· ∈ S) x} :=
  rfl

/-- Membership of `Sum.inl v` in `doubleCoverLiftSet S` reduces to `v ∈ S`. -/
@[simp, grind =]
theorem mem_doubleCoverLiftSet_inl (S : Set V) (v : V) :
    Sum.inl v ∈ doubleCoverLiftSet S ↔ v ∈ S :=
  Iff.rfl

/-- Membership of `Sum.inr v` in `doubleCoverLiftSet S` reduces to `v ∈ S`. -/
@[simp, grind =]
theorem mem_doubleCoverLiftSet_inr (S : Set V) (v : V) :
    Sum.inr v ∈ doubleCoverLiftSet S ↔ v ∈ S :=
  Iff.rfl

/-- Lifting the complement of `S` coincides with the complement of `doubleCoverLiftSet S`. -/
theorem doubleCoverLiftSet_compl (S : Set V) :
    doubleCoverLiftSet Sᶜ = (doubleCoverLiftSet S)ᶜ := by
  ext (v | v) <;> simp

/-- `doubleCoverLiftSet S` is nonempty if and only if `S` is nonempty. -/
theorem doubleCoverLiftSet_nonempty_iff (S : Set V) :
    (doubleCoverLiftSet S).Nonempty ↔ S.Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ by rcases x with v | v <;> exact ⟨v, hx⟩, fun ⟨v, hv⟩ ↦ ⟨.inl v, hv⟩⟩

/-- `doubleCoverLiftSet S` is a proper subset of `Set.univ` if and only if `S` is. -/
theorem doubleCoverLiftSet_ssubset_univ_iff (S : Set V) :
    doubleCoverLiftSet S ⊂ Set.univ ↔ S ⊂ Set.univ := by
  rw [Set.ssubset_univ_iff, Set.ssubset_univ_iff]
  constructor
  · intro hne hS
    apply hne
    ext (v | v) <;> simp [hS]
  · intro hne hD
    apply hne
    ext v
    have hmem : Sum.inl v ∈ doubleCoverLiftSet S := hD ▸ Set.mem_univ (Sum.inl v)
    simpa using hmem

/-- Canonical graph isomorphism between the subgraph of `G.bipartiteDoubleCover` induced on
`doubleCoverLiftSet S` and the bipartite double cover `(G.induce S).bipartiteDoubleCover`. -/
@[expose]
def bipartiteDoubleCoverInduceIso (G : SimpleGraph V) (S : Set V) :
    G.bipartiteDoubleCover.induce (doubleCoverLiftSet S) ≃g (G.induce S).bipartiteDoubleCover where
  toFun
    | ⟨.inl v, hv⟩ => .inl ⟨v, hv⟩
    | ⟨.inr v, hv⟩ => .inr ⟨v, hv⟩
  invFun
    | .inl v => ⟨.inl v.1, v.2⟩
    | .inr v => ⟨.inr v.1, v.2⟩
  left_inv := by rintro ⟨v | v, _⟩ <;> rfl
  right_inv := by rintro (⟨v, _⟩ | ⟨v, _⟩) <;> rfl
  map_rel_iff' := by rintro ⟨u | u, _⟩ ⟨v | v, _⟩ <;> simp

/-- Evaluation of `PaperLib.SimpleGraph.bipartiteDoubleCoverInduceIso` on a left vertex
`Sum.inl v`. -/
@[simp]
theorem bipartiteDoubleCoverInduceIso_inl (G : SimpleGraph V) (S : Set V) {v : V}
    (hv : Sum.inl v ∈ doubleCoverLiftSet S) :
    bipartiteDoubleCoverInduceIso G S ⟨.inl v, hv⟩ = .inl ⟨v, hv⟩ :=
  rfl

/-- Evaluation of `PaperLib.SimpleGraph.bipartiteDoubleCoverInduceIso` on a right vertex
`Sum.inr v`. -/
@[simp]
theorem bipartiteDoubleCoverInduceIso_inr (G : SimpleGraph V) (S : Set V) {v : V}
    (hv : Sum.inr v ∈ doubleCoverLiftSet S) :
    bipartiteDoubleCoverInduceIso G S ⟨.inr v, hv⟩ = .inr ⟨v, hv⟩ :=
  rfl

/-- Inverse evaluation of `PaperLib.SimpleGraph.bipartiteDoubleCoverInduceIso` on `Sum.inl v`. -/
@[simp]
theorem bipartiteDoubleCoverInduceIso_symm_inl (G : SimpleGraph V) (S : Set V) (v : S) :
    (bipartiteDoubleCoverInduceIso G S).symm (.inl v) = ⟨.inl v.1, v.2⟩ :=
  rfl

/-- Inverse evaluation of `PaperLib.SimpleGraph.bipartiteDoubleCoverInduceIso` on `Sum.inr v`. -/
@[simp]
theorem bipartiteDoubleCoverInduceIso_symm_inr (G : SimpleGraph V) (S : Set V) (v : S) :
    (bipartiteDoubleCoverInduceIso G S).symm (.inr v) = ⟨.inr v.1, v.2⟩ :=
  rfl

private lemma neighborSet_bipartiteDoubleCover_inl (F : SimpleGraph V) (v : V) :
    F.bipartiteDoubleCover.neighborSet (.inl v) = Sum.inr '' F.neighborSet v := by
  ext (w | w)
  · simp [mem_neighborSet]
  · simp [mem_neighborSet]

private lemma neighborSet_bipartiteDoubleCover_inr (F : SimpleGraph V) (v : V) :
    F.bipartiteDoubleCover.neighborSet (.inr v) = Sum.inl '' F.neighborSet v := by
  ext (w | w)
  · simp [mem_neighborSet]
  · simp [mem_neighborSet]

private lemma encard_neighborSet_bipartiteDoubleCover (F : SimpleGraph V) (x : V ⊕ V) :
    (F.bipartiteDoubleCover.neighborSet x).encard =
      (F.neighborSet (Sum.elim id id x)).encard := by
  rcases x with v | v
  · rw [neighborSet_bipartiteDoubleCover_inl, Sum.inr_injective.encard_image]; rfl
  · rw [neighborSet_bipartiteDoubleCover_inr, Sum.inl_injective.encard_image]; rfl

/-- If `F` is a `{1, 2}`-factor of `G`, then `F.bipartiteDoubleCover` is a `{1, 2}`-factor of
`G.bipartiteDoubleCover`. -/
theorem IsOneTwoFactor.bipartiteDoubleCover {F G : SimpleGraph V} (h : IsOneTwoFactor F G) :
    IsOneTwoFactor F.bipartiteDoubleCover G.bipartiteDoubleCover := by
  rw [isOneTwoFactor_iff_local] at h ⊢
  refine ⟨?_, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · rintro (u | u) (v | v) huv
    · exact False.elim huv
    · exact h.1 huv
    · exact h.1 huv
    · exact False.elim huv
  · rw [encard_neighborSet_bipartiteDoubleCover]
    exact h.2.1 (Sum.elim id id x)
  · rw [encard_neighborSet_bipartiteDoubleCover, encard_neighborSet_bipartiteDoubleCover]
    rcases x with u | u <;> rcases y with v | v
    · exact False.elim hxy
    · exact h.2.2 hxy
    · exact h.2.2 hxy
    · exact False.elim hxy

/-- If `G` admits a `{1, 2}`-factor, then `G.bipartiteDoubleCover` admits a `{1, 2}`-factor. -/
theorem HasOneTwoFactor.bipartiteDoubleCover {G : SimpleGraph V} (h : HasOneTwoFactor G) :
    HasOneTwoFactor G.bipartiteDoubleCover :=
  let ⟨F, hF⟩ := h
  ⟨F.bipartiteDoubleCover, hF.bipartiteDoubleCover⟩

/-- Lifting a `4`-cycle copy `f : Copy (cycleGraph 4) G` to `G.bipartiteDoubleCover`. -/
@[expose]
def Copy.cycleFourBipartiteDoubleCover {G : SimpleGraph V} (f : Copy (cycleGraph 4) G) :
    Copy (cycleGraph 4) G.bipartiteDoubleCover where
  toHom :=
    { toFun := fun i ↦ if i.val % 2 = 0 then .inl (f i) else .inr (f i)
      map_rel' := fun {i j} hij ↦ by
        have hfg : G.Adj (f i) (f j) := f.toHom.map_adj hij
        fin_cases i <;> fin_cases j
        all_goals first | exact absurd hij (by decide) | simpa using hfg }
  injective' i j hij := by
    change (if i.val % 2 = 0 then Sum.inl (f i) else Sum.inr (f i)) =
      (if j.val % 2 = 0 then Sum.inl (f j) else Sum.inr (f j)) at hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp only [hi, hj, ↓reduceIte, Sum.inl.injEq] at hij
      exact f.injective hij
    · simp only [hi, hj, ↓reduceIte] at hij
      exact (Sum.inl_ne_inr hij).elim
    · simp only [hi, hj, ↓reduceIte] at hij
      exact (Sum.inr_ne_inl hij).elim
    · simp only [hi, hj, ↓reduceIte, Sum.inr.injEq] at hij
      exact f.injective hij

/-- If `G` contains a `4`-cycle (`cycleGraph 4 ⊑ G`), then `G.bipartiteDoubleCover` also contains a
`4`-cycle. -/
theorem cycleGraph_four_isContained_bipartiteDoubleCover {G : SimpleGraph V}
    (h : cycleGraph 4 ⊑ G) : cycleGraph 4 ⊑ G.bipartiteDoubleCover :=
  let ⟨f⟩ := h
  ⟨Copy.cycleFourBipartiteDoubleCover f⟩

private def cycleFourBipartiteDoubleCoverEmb {G : SimpleGraph V} (f : Copy (cycleGraph 4) G)
    (flip : Bool) : cycleGraph 4 ↪g G.bipartiteDoubleCover where
  toFun i := if (i.val % 2 == 0) ^^ flip then .inl (f i) else .inr (f i)
  inj' i j hij := by
    dsimp only at hij
    cases h1 : (i.val % 2 == 0) ^^ flip <;> cases h2 : (j.val % 2 == 0) ^^ flip <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at hij
    · exact f.injective hij
    · exact f.injective hij
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;> cases flip
    all_goals
      first
      | exact ⟨fun h ↦ False.elim h, fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ f.toHom.map_adj (by decide)⟩

/-- If `G` contains a `4`-cycle (`cycleGraph 4 ⊑ G`), then `G.bipartiteDoubleCover` contains two
vertex-disjoint induced `4`-cycles. -/
theorem exists_disjoint_induced_cycleGraph_four_bipartiteDoubleCover {G : SimpleGraph V}
    (h : cycleGraph 4 ⊑ G) :
    ∃ f₁ f₂ : cycleGraph 4 ↪g G.bipartiteDoubleCover, Disjoint (Set.range f₁) (Set.range f₂) := by
  obtain ⟨f⟩ := h
  refine ⟨cycleFourBipartiteDoubleCoverEmb f false, cycleFourBipartiteDoubleCoverEmb f true, ?_⟩
  rw [Set.disjoint_left]
  rintro x ⟨i, rfl⟩ ⟨j, hj⟩
  change (if (j.val % 2 == 0) ^^ true then Sum.inl (f j) else Sum.inr (f j)) =
    (if (i.val % 2 == 0) ^^ false then Sum.inl (f i) else Sum.inr (f i)) at hj
  cases h1 : (j.val % 2 == 0) <;> cases h2 : (i.val % 2 == 0) <;>
    simp only [h1, h2, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hj
  · have hij := f.injective hj
    rw [hij, h2] at h1
    exact Bool.false_ne_true h1.symm
  · have hij := f.injective hj
    rw [hij, h2] at h1
    exact Bool.false_ne_true h1

private lemma cycleGraph_adj_iff_succ_mod {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔ (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val := by
  have hsub_iff : ∀ x y : Fin n, (x - y).val = 1 ↔ (y.val + 1) % n = x.val := by
    intro x y
    rcases le_or_gt y x with hle | hlt
    · rw [Fin.sub_val_of_le hle]
      constructor
      · intro h
        have hx : y.val + 1 = x.val := by omega
        rw [hx, Nat.mod_eq_of_lt x.isLt]
      · intro h
        have hy1 : y.val + 1 ≤ n := y.isLt
        rcases eq_or_lt_of_le hy1 with heq | hlt'
        · rw [heq, Nat.mod_self] at h
          omega
        · rw [Nat.mod_eq_of_lt hlt'] at h
          omega
    · rw [Fin.coe_sub_iff_lt.mpr hlt]
      constructor
      · intro h
        have hy1 : y.val + 1 = n := by omega
        have hx0 : x.val = 0 := by omega
        rw [hy1, Nat.mod_self, hx0]
      · intro h
        have hy1 : y.val + 1 ≤ n := y.isLt
        rcases eq_or_lt_of_le hy1 with heq | hlt'
        · rw [heq, Nat.mod_self] at h
          omega
        · rw [Nat.mod_eq_of_lt hlt'] at h
          omega
  rw [cycleGraph_adj', hsub_iff a b, hsub_iff b a, or_comm]

private lemma eq_of_mod_eq_of_parity_eq_of_lt_two_mul {s a b : ℕ} (hodd : Odd s)
    (ha : a < 2 * s) (hb : b < 2 * s) (hmod : a % s = b % s) (hpar : a % 2 = b % 2) :
    a = b := by
  obtain ⟨k, hk⟩ := hodd
  have ha_split : a < s ∧ a = a % s ∨ s ≤ a ∧ a = a % s + s := by
    by_cases h : a < s
    · exact Or.inl ⟨h, (Nat.mod_eq_of_lt h).symm⟩
    · refine Or.inr ⟨le_of_not_gt h, ?_⟩
      have hlt : a - s < s := by omega
      have hmod_sub : a % s = a - s := by
        rw [← Nat.mod_eq_of_lt hlt]
        have := Nat.add_mod_right (a - s) s
        rwa [Nat.sub_add_cancel (le_of_not_gt h)] at this
      omega
  have hb_split : b < s ∧ b = b % s ∨ s ≤ b ∧ b = b % s + s := by
    by_cases h : b < s
    · exact Or.inl ⟨h, (Nat.mod_eq_of_lt h).symm⟩
    · refine Or.inr ⟨le_of_not_gt h, ?_⟩
      have hlt : b - s < s := by omega
      have hmod_sub : b % s = b - s := by
        rw [← Nat.mod_eq_of_lt hlt]
        have := Nat.add_mod_right (b - s) s
        rwa [Nat.sub_add_cancel (le_of_not_gt h)] at this
      omega
  rcases ha_split with ⟨_, haeq⟩ | ⟨_, haeq⟩ <;>
    rcases hb_split with ⟨_, hbeq⟩ | ⟨_, hbeq⟩ <;> omega

/-- Lifting an odd induced `s`-cycle (`s ≥ 3`) in `G` to an induced `(2 * s)`-cycle in
`G.bipartiteDoubleCover`. -/
theorem HasInducedCycle.two_mul_bipartiteDoubleCover_of_odd {G : SimpleGraph V} {s : ℕ}
    (hs : 3 ≤ s) (hodd : Odd s) (h : G.HasInducedCycle s) :
    G.bipartiteDoubleCover.HasInducedCycle (2 * s) := by
  obtain ⟨f⟩ := h
  let q : Fin (2 * s) → Fin s := fun i ↦ ⟨i.val % s, Nat.mod_lt _ (by omega)⟩
  let φ : Fin (2 * s) → V ⊕ V := fun i ↦
    if i.val % 2 = 0 then .inl (f (q i)) else .inr (f (q i))
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    dsimp only [φ] at hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp only [hi, hj, ↓reduceIte, Sum.inl.injEq] at hij
      have hq : i.val % s = j.val % s := congrArg Fin.val (f.injective hij)
      exact Fin.ext (eq_of_mod_eq_of_parity_eq_of_lt_two_mul hodd i.isLt j.isLt hq (by omega))
    · simp only [hi, hj, ↓reduceIte] at hij
      exact (Sum.inl_ne_inr hij).elim
    · simp only [hi, hj, ↓reduceIte] at hij
      exact (Sum.inr_ne_inl hij).elim
    · simp only [hi, hj, ↓reduceIte, Sum.inr.injEq] at hij
      have hq : i.val % s = j.val % s := congrArg Fin.val (f.injective hij)
      exact Fin.ext (eq_of_mod_eq_of_parity_eq_of_lt_two_mul hodd i.isLt j.isLt hq (by omega))
  refine ⟨⟨⟨φ, hφ_inj⟩, ?_⟩⟩
  intro i j
  change G.bipartiteDoubleCover.Adj (φ i) (φ j) ↔ (cycleGraph (2 * s)).Adj i j
  have hdc : G.bipartiteDoubleCover.Adj (φ i) (φ j) ↔
      i.val % 2 ≠ j.val % 2 ∧ (cycleGraph s).Adj (q i) (q j) := by
    dsimp only [φ]
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte, bipartiteDoubleCover, f.map_adj_iff]
      exact ⟨fun h ↦ ⟨by omega, h⟩, fun ⟨_, h⟩ ↦ h⟩
    · simp only [hi, hj, ↓reduceIte, bipartiteDoubleCover, f.map_adj_iff]
      exact ⟨fun h ↦ ⟨by omega, h⟩, fun ⟨_, h⟩ ↦ h⟩
    · simp [hj, show i.val % 2 = j.val % 2 by omega]
  rw [hdc, cycleGraph_adj_iff_succ_mod (by omega : 2 ≤ 2 * s),
    cycleGraph_adj_iff_succ_mod (by omega : 2 ≤ s)]
  have hq_succ : ∀ a : Fin (2 * s), ((q a).val + 1) % s = (a.val + 1) % s := fun a ↦ by
    dsimp only [q]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hq_succ i, hq_succ j]
  have hdir : ∀ a b : Fin (2 * s),
      (a.val % 2 ≠ b.val % 2 ∧ (a.val + 1) % s = b.val % s) →
        (a.val + 1) % (2 * s) = b.val := by
    intro a b ⟨hpar, hmod⟩
    have hm1 : ((a.val + 1) % (2 * s)) % s = b.val % s := by
      have hdvd : s ∣ 2 * s := ⟨2, by ring⟩
      rw [Nat.mod_mod_of_dvd _ hdvd, hmod]
    have hm2 : ((a.val + 1) % (2 * s)) % 2 = b.val % 2 := by
      have hdvd : 2 ∣ 2 * s := ⟨s, rfl⟩
      rw [Nat.mod_mod_of_dvd _ hdvd]
      omega
    exact eq_of_mod_eq_of_parity_eq_of_lt_two_mul hodd (Nat.mod_lt _ (by omega)) b.isLt hm1 hm2
  have hrev : ∀ a b : Fin (2 * s),
      (a.val + 1) % (2 * s) = b.val →
        a.val % 2 ≠ b.val % 2 ∧ (a.val + 1) % s = b.val % s := by
    intro a b h
    refine ⟨?_, ?_⟩
    · have hm2 : ((a.val + 1) % (2 * s)) % 2 = b.val % 2 := congrArg (· % 2) h
      rw [Nat.mod_mod_of_dvd _ ⟨s, rfl⟩] at hm2
      omega
    · have hms : ((a.val + 1) % (2 * s)) % s = b.val % s := congrArg (· % s) h
      rwa [Nat.mod_mod_of_dvd _ ⟨2, by ring⟩] at hms
  constructor
  · rintro ⟨hpar, h1 | h2⟩
    · exact Or.inl (hdir i j ⟨hpar, h1⟩)
    · exact Or.inr (hdir j i ⟨hpar.symm, h2⟩)
  · rintro (h1 | h2)
    · obtain ⟨hpar, hmod⟩ := hrev i j h1
      exact ⟨hpar, Or.inl hmod⟩
    · obtain ⟨hpar, hmod⟩ := hrev j i h2
      exact ⟨hpar.symm, Or.inr hmod⟩

end DoubleCoverLifts

end PaperLib.SimpleGraph
