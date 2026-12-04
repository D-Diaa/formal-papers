module

public import PaperLib.Combinatorics.Domination.MultiDomination

/-!
# $k$-Tuple Dominating Sets and the $k$-Tuple Domination Number

Foundational combinatorics of $k$-tuple dominating sets
(`PaperLib.SimpleGraph.IsTupleDominatingSet`) and the $k$-tuple domination number
$\gamma_{\times k}(G)$ (`PaperLib.SimpleGraph.tupleDominationNumber`) on canonical Mathlib
`SimpleGraph` carriers, building directly on `SimpleGraph.IsMultiDominatingSet`,
`SimpleGraph.multiDominationNumber`, `SimpleGraph.relDegree`, and `SimpleGraph.closedNeighborSet`.

Whereas $k$-domination requires $|N_G(u) \cap D| \ge k$ only for external vertices $u \notin D$,
$k$-tuple domination (introduced by Harary and Haynes, with $k = 2$ called double domination)
imposes the uniform closed-neighborhood requirement $|N_G[v] \cap D| \ge k$ at every vertex
$v \in V$. All set-level definitions avoid `[DecidableRel G.Adj]` and `[Fintype V]` hypotheses,
accompanied by relative-degree, closed-neighborhood-finset, and degree/minimum-degree/maximum-degree
interfaces on finite graphs.

## Main declarations

- **$k$-tuple dominating sets**: `PaperLib.SimpleGraph.IsTupleDominatingSet`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_def`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_iff`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_iff_exists_finset`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_iff_isMultiDominatingSet`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_coe_iff_relDegree`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_coe_iff_closedNeighborFinset`,
  `PaperLib.SimpleGraph.decidableIsTupleDominatingSetCoe`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_zero`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_empty_iff`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_one_iff`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_two_iff`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_coe_univ_iff_degree`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_univ_iff_degree`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_univ_of_minDegree`,
  `PaperLib.SimpleGraph.IsTupleDominatingSet.isMultiDominatingSet`,
  `PaperLib.SimpleGraph.IsTupleDominatingSet.isDominatingSet`,
  `PaperLib.SimpleGraph.IsTupleDominatingSet.le_relDegree_of_notMem`,
  `PaperLib.SimpleGraph.IsTupleDominatingSet.sub_one_le_relDegree_of_mem`,
  `PaperLib.SimpleGraph.IsTupleDominatingSet.mono`,
  `PaperLib.SimpleGraph.IsTupleDominatingSet.anti_left`,
  `PaperLib.SimpleGraph.IsTupleDominatingSet.of_le`,
  `PaperLib.SimpleGraph.IsTupleDominatingSet.le_card_of_nonempty`,
  `PaperLib.SimpleGraph.IsTupleDominatingSet.sub_one_le_minDegree`,
  `PaperLib.SimpleGraph.IsTupleDominatingSet.mul_card_le_maxDegree_add_one_mul_card`,
  `PaperLib.SimpleGraph.Iso.isTupleDominatingSet_image_iff`,
  `PaperLib.SimpleGraph.Iso.isTupleDominatingSet_map_coe_iff`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_sum_iff`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_bot_iff`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_bot_one_iff`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_bot_iff_of_two_le`,
  `PaperLib.SimpleGraph.exists_isTupleDominatingSet_nontrivial`,
  `PaperLib.SimpleGraph.exists_not_isTupleDominatingSet_nontrivial`.
- **$k$-tuple domination number**: `PaperLib.SimpleGraph.tupleDominationNumber`,
  `PaperLib.SimpleGraph.tupleDominationNumber_def`,
  `PaperLib.SimpleGraph.exists_isTupleDominatingSet_card_eq_tupleDominationNumber`,
  `PaperLib.SimpleGraph.exists_isTupleDominatingSet_card_eq_of_minDegree`,
  `PaperLib.SimpleGraph.tupleDominationNumber_le_of_isTupleDominatingSet`,
  `PaperLib.SimpleGraph.tupleDominationNumber_le_card`,
  `PaperLib.SimpleGraph.le_tupleDominationNumber_of_nonempty`,
  `PaperLib.SimpleGraph.multiDominationNumber_le_tupleDominationNumber`,
  `PaperLib.SimpleGraph.mul_card_le_maxDegree_add_one_mul_tupleDominationNumber`,
  `PaperLib.SimpleGraph.tupleDominationNumber_zero`,
  `PaperLib.SimpleGraph.tupleDominationNumber_one`,
  `PaperLib.SimpleGraph.tupleDominationNumber_of_isEmpty`,
  `PaperLib.SimpleGraph.tupleDominationNumber_mono_right`,
  `PaperLib.SimpleGraph.tupleDominationNumber_anti_graph`,
  `PaperLib.SimpleGraph.Iso.tupleDominationNumber_eq`,
  `PaperLib.SimpleGraph.tupleDominationNumber_sum`,
  `PaperLib.SimpleGraph.tupleDominationNumber_top`,
  `PaperLib.SimpleGraph.tupleDominationNumber_bot_one`.
- **Concrete $C_4$ benchmarks**:
  `PaperLib.SimpleGraph.not_isTupleDominatingSet_cycleGraph_four_pair`,
  `PaperLib.SimpleGraph.isTupleDominatingSet_cycleGraph_four_triple`,
  `PaperLib.SimpleGraph.tupleDominationNumber_cycleGraph_four_two`.
-/

public section

open _root_.SimpleGraph Finset

namespace PaperLib.SimpleGraph

/-! ### 1. $k$-Tuple Dominating Sets -/

section TupleDomination

variable {V W : Type*}

private lemma closedNeighborSet_inter_eq_of_notMem {G : SimpleGraph V} {D : Set V} {v : V}
    (hv : v ∉ D) : G.closedNeighborSet v ∩ D = G.neighborSet v ∩ D := by
  ext w
  simp only [Set.mem_inter_iff, mem_closedNeighborSet, mem_neighborSet]
  exact ⟨fun ⟨h, hw⟩ ↦ ⟨h.resolve_left fun hvw ↦ hv (hvw ▸ hw), hw⟩,
    fun ⟨hadj, hw⟩ ↦ ⟨Or.inr hadj, hw⟩⟩

private lemma encard_closedNeighborSet_inter_of_mem {G : SimpleGraph V} {D : Set V} {v : V}
    (hv : v ∈ D) :
    (G.closedNeighborSet v ∩ D).encard = (G.neighborSet v ∩ D).encard + 1 := by
  have heq : G.closedNeighborSet v ∩ D = insert v (G.neighborSet v ∩ D) := by
    ext w
    simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_insert_iff, mem_neighborSet]
    exact ⟨fun ⟨h, hw⟩ ↦ h.imp id fun hadj ↦ ⟨hadj, hw⟩,
      fun h ↦ h.elim (fun hvw ↦ ⟨Or.inl hvw, hvw ▸ hv⟩) fun ⟨hadj, hw⟩ ↦ ⟨Or.inr hadj, hw⟩⟩
  have hnot : v ∉ G.neighborSet v ∩ D := fun ⟨hadj, _⟩ ↦ G.loopless.irrefl v hadj
  rw [heq, Set.encard_insert_of_notMem hnot]

private lemma natCast_le_add_one_iff (k : ℕ) (a : ℕ∞) :
    (k : ℕ∞) ≤ a + 1 ↔ ((k - 1 : ℕ) : ℕ∞) ≤ a := by
  cases k with
  | zero => simp
  | succ m =>
    match a with
    | ⊤ => simp
    | (n : ℕ) => norm_cast; omega

/-- A vertex subset `D` is a **`k`-tuple dominating set** of `G` if every vertex `v : V` has at
least `k` members of `D` in its closed neighborhood `G.closedNeighborSet v`, expressed via extended
cardinality `(k : ℕ∞) ≤ (G.closedNeighborSet v ∩ D).encard`. -/
def IsTupleDominatingSet (G : SimpleGraph V) (k : ℕ) (D : Set V) : Prop :=
  ∀ v : V, (k : ℕ∞) ≤ (G.closedNeighborSet v ∩ D).encard

lemma isTupleDominatingSet_def (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    IsTupleDominatingSet G k D = (∀ v : V, (k : ℕ∞) ≤ (G.closedNeighborSet v ∩ D).encard) := by rfl

@[grind =]
lemma isTupleDominatingSet_iff (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    IsTupleDominatingSet G k D ↔ ∀ v : V, (k : ℕ∞) ≤ (G.closedNeighborSet v ∩ D).encard := by rfl

/-- `D` is `k`-tuple dominating in `G` if and only if for every vertex `v`,
`G.closedNeighborSet v ∩ D` contains a `k`-element `Finset`. -/
theorem isTupleDominatingSet_iff_exists_finset (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    IsTupleDominatingSet G k D ↔
      ∀ v : V, ∃ T : Finset V, (T : Set V) ⊆ G.closedNeighborSet v ∩ D ∧ T.card = k := by
  refine forall_congr' fun v ↦ ⟨fun h ↦ ?_, fun ⟨T, hsub, hc⟩ ↦ ?_⟩
  · obtain ⟨t, hts, hte⟩ := Set.exists_subset_encard_eq h
    have hfin : t.Finite := Set.finite_of_encard_eq_coe hte
    refine ⟨hfin.toFinset, fun w hw ↦ hts (hfin.mem_toFinset.mp hw), ?_⟩
    have hc : (hfin.toFinset.card : ℕ∞) = (k : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset, hte]
    exact Nat.cast_injective hc
  · simpa [Set.encard_coe_eq_coe_finsetCard, hc] using Set.encard_le_encard hsub

/-- Decomposition of `k`-tuple domination into `k`-domination from outside `D` together with minimum
internal open-neighborhood multiplicity `k - 1` at every vertex of `D`. -/
theorem isTupleDominatingSet_iff_isMultiDominatingSet (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    IsTupleDominatingSet G k D ↔
      G.IsMultiDominatingSet k D ∧ ∀ v ∈ D, ((k - 1 : ℕ) : ℕ∞) ≤ (G.neighborSet v ∩ D).encard := by
  refine ⟨fun h ↦ ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, fun ⟨hout, hin⟩ v ↦ ?_⟩
  · simpa [closedNeighborSet_inter_eq_of_notMem hu] using h u
  · have hv' := h v
    rwa [encard_closedNeighborSet_inter_of_mem hv, natCast_le_add_one_iff] at hv'
  · by_cases hv : v ∈ D
    · rw [encard_closedNeighborSet_inter_of_mem hv, natCast_le_add_one_iff]
      exact hin v hv
    · rw [closedNeighborSet_inter_eq_of_notMem hv]
      exact hout v hv

/-- Finite `k`-tuple domination criterion via `SimpleGraph.relDegree`: a finset `D` is `k`-tuple
dominating in `G` iff `k ≤ G.relDegree v D` for all `v ∉ D` and `k - 1 ≤ G.relDegree v D` for all
`v ∈ D`. -/
theorem isTupleDominatingSet_coe_iff_relDegree (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    IsTupleDominatingSet G k (D : Set V) ↔
      (∀ v, v ∉ D → k ≤ G.relDegree v D) ∧ (∀ v ∈ D, k - 1 ≤ G.relDegree v D) := by
  rw [isTupleDominatingSet_iff_isMultiDominatingSet, isMultiDominatingSet_coe_iff_relDegree]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [← G.coe_relDegree_eq_encard_inter v D, Nat.cast_le]

/-- On a finite graph, a finset `D` is `k`-tuple dominating iff every closed-neighborhood
intersection `G.closedNeighborFinset v ∩ D` has cardinality at least `k`. -/
theorem isTupleDominatingSet_coe_iff_closedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    IsTupleDominatingSet G k (D : Set V) ↔ ∀ v : V, k ≤ (G.closedNeighborFinset v ∩ D).card := by
  refine forall_congr' fun v ↦ ?_
  have hcoe : G.closedNeighborSet v ∩ (D : Set V) =
      ((G.closedNeighborFinset v ∩ D : Finset V) : Set V) := by
    simp
  rw [hcoe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- Decidability of `k`-tuple domination for a finset in a finite decidable graph. -/
instance decidableIsTupleDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (D : Finset V) :
    Decidable (IsTupleDominatingSet G k (D : Set V)) :=
  decidable_of_iff'
    ((∀ v : V, v ∉ D → k ≤ #(D.filter (G.Adj v))) ∧
      (∀ v ∈ D, k - 1 ≤ #(D.filter (G.Adj v)))) <| by
    simpa [G.relDegree_eq_card_filter] using isTupleDominatingSet_coe_iff_relDegree G k D

/-- Every vertex subset is `0`-tuple dominating. -/
@[simp]
theorem isTupleDominatingSet_zero (G : SimpleGraph V) (D : Set V) :
    IsTupleDominatingSet G 0 D := fun _ ↦ zero_le

/-- The empty set is `k`-tuple dominating in `G` if and only if `k = 0` or `V` is empty. -/
@[simp, grind =]
theorem isTupleDominatingSet_empty_iff (G : SimpleGraph V) (k : ℕ) :
    IsTupleDominatingSet G k ∅ ↔ k = 0 ∨ IsEmpty V := by
  rw [isTupleDominatingSet_iff_isMultiDominatingSet, isMultiDominatingSet_empty_iff]
  simp

/-- `1`-tuple domination coincides with ordinary domination `SimpleGraph.IsDominatingSet`. -/
@[simp, grind =]
theorem isTupleDominatingSet_one_iff (G : SimpleGraph V) (D : Set V) :
    IsTupleDominatingSet G 1 D ↔ G.IsDominatingSet D := by
  rw [isTupleDominatingSet_iff_isMultiDominatingSet, isMultiDominatingSet_one_iff]
  simp

/-- Double (`2`-tuple) domination: every vertex outside `D` has at least two distinct neighbors in
`D`, and every vertex in `D` has at least one neighbor in `D`. -/
theorem isTupleDominatingSet_two_iff (G : SimpleGraph V) (D : Set V) :
    IsTupleDominatingSet G 2 D ↔
      (∀ u, u ∉ D → ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ G.Adj u x ∧ G.Adj u y) ∧
        (∀ v ∈ D, ∃ w ∈ D, G.Adj v w) := by
  rw [isTupleDominatingSet_iff_isMultiDominatingSet, isMultiDominatingSet_two_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  simp only [Nat.reduceSub, Nat.cast_one, Set.one_le_encard_iff_nonempty]
  exact ⟨fun ⟨w, hadj, hw⟩ ↦ ⟨w, hw, hadj⟩, fun ⟨w, hw, hadj⟩ ↦ ⟨w, hadj, hw⟩⟩

/-- On a finite decidable graph, `Finset.univ` is `k`-tuple dominating iff every vertex has degree
at least `k - 1`. -/
theorem isTupleDominatingSet_coe_univ_iff_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    IsTupleDominatingSet G k ((Finset.univ : Finset V) : Set V) ↔
      ∀ v : V, k - 1 ≤ G.degree v := by
  rw [isTupleDominatingSet_coe_iff_relDegree G k Finset.univ]
  simp

/-- On a finite decidable graph, `Set.univ` is `k`-tuple dominating iff every vertex has degree at
least `k - 1`. -/
theorem isTupleDominatingSet_univ_iff_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : IsTupleDominatingSet G k Set.univ ↔ ∀ v : V, k - 1 ≤ G.degree v := by
  simpa using isTupleDominatingSet_coe_univ_iff_degree G k

/-- On a finite decidable graph with `k - 1 ≤ G.minDegree`, `Set.univ` is `k`-tuple dominating. -/
theorem isTupleDominatingSet_univ_of_minDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k - 1 ≤ G.minDegree) : IsTupleDominatingSet G k Set.univ :=
  (isTupleDominatingSet_univ_iff_degree G k).mpr fun v ↦ hk.trans (G.minDegree_le_degree v)

/-- Every `k`-tuple dominating set is a `k`-dominating set. -/
theorem IsTupleDominatingSet.isMultiDominatingSet {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : IsTupleDominatingSet G k D) : G.IsMultiDominatingSet k D :=
  ((isTupleDominatingSet_iff_isMultiDominatingSet G k D).mp hD).1

/-- Every `k`-tuple dominating set with `1 ≤ k` is a dominating set. -/
theorem IsTupleDominatingSet.isDominatingSet {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : IsTupleDominatingSet G k D) (hk : 1 ≤ k) : G.IsDominatingSet D :=
  hD.isMultiDominatingSet.isDominatingSet hk

/-- If `D` is `k`-tuple dominating and `v ∉ D`, then `k ≤ G.relDegree v D`. -/
theorem IsTupleDominatingSet.le_relDegree_of_notMem {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : IsTupleDominatingSet G k (D : Set V)) {v : V} (hv : v ∉ D) :
    k ≤ G.relDegree v D :=
  ((isTupleDominatingSet_coe_iff_relDegree G k D).mp hD).1 v hv

/-- If `D` is `k`-tuple dominating and `v ∈ D`, then `k - 1 ≤ G.relDegree v D`. -/
theorem IsTupleDominatingSet.sub_one_le_relDegree_of_mem {G : SimpleGraph V} {k : ℕ}
    {D : Finset V} (hD : IsTupleDominatingSet G k (D : Set V)) {v : V} (hv : v ∈ D) :
    k - 1 ≤ G.relDegree v D :=
  ((isTupleDominatingSet_coe_iff_relDegree G k D).mp hD).2 v hv

/-- `k`-tuple dominating sets are upward closed under subset inclusion. -/
theorem IsTupleDominatingSet.mono {G : SimpleGraph V} {k : ℕ} {D D' : Set V}
    (hD : IsTupleDominatingSet G k D) (hDD' : D ⊆ D') : IsTupleDominatingSet G k D' :=
  fun v ↦ (hD v).trans <| Set.encard_le_encard (Set.inter_subset_inter_right _ hDD')

/-- Every `ℓ`-tuple dominating set is `k`-tuple dominating whenever `k ≤ ℓ`. -/
theorem IsTupleDominatingSet.anti_left {G : SimpleGraph V} {k ℓ : ℕ} {D : Set V}
    (hD : IsTupleDominatingSet G ℓ D) (hkℓ : k ≤ ℓ) : IsTupleDominatingSet G k D :=
  fun v ↦ (Nat.cast_le.mpr hkℓ).trans (hD v)

/-- Adding edges preserves `k`-tuple dominating sets (`G ≤ H`). -/
theorem IsTupleDominatingSet.of_le {G H : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : IsTupleDominatingSet G k D) (hGH : G ≤ H) : IsTupleDominatingSet H k D :=
  fun v ↦ (hD v).trans <|
    Set.encard_le_encard (Set.inter_subset_inter_left D (closedNeighborSet_mono hGH v))

/-- On a nonempty graph, every `k`-tuple dominating finset has cardinality at least `k`. -/
theorem IsTupleDominatingSet.le_card_of_nonempty [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    {D : Finset V} (hD : IsTupleDominatingSet G k (D : Set V)) : k ≤ D.card := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hle : (k : ℕ∞) ≤ (D.card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact (hD v).trans (Set.encard_le_encard Set.inter_subset_right)
  exact Nat.cast_le.mp hle

/-- On a nonempty finite graph, existence of any `k`-tuple dominating set forces
`k - 1 ≤ G.minDegree`. -/
theorem IsTupleDominatingSet.sub_one_le_minDegree [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {D : Set V} (hD : IsTupleDominatingSet G k D) :
    k - 1 ≤ G.minDegree := by
  have huniv : IsTupleDominatingSet G k Set.univ := hD.mono (Set.subset_univ D)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact (isTupleDominatingSet_univ_iff_degree G k).mp huniv v

/-- **Harary–Haynes closed-neighborhood degree-sum bound**: for every `k`-tuple dominating finset
`D` in a finite decidable graph `G`, `k * |V| ≤ (Δ(G) + 1) * |D|`. -/
theorem IsTupleDominatingSet.mul_card_le_maxDegree_add_one_mul_card [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {D : Finset V}
    (hD : IsTupleDominatingSet G k (D : Set V)) :
    k * Fintype.card V ≤ (G.maxDegree + 1) * D.card := by
  classical
  have hlow : k * Fintype.card V ≤ ∑ v : V, (G.closedNeighborFinset v ∩ D).card := by
    have hle := (isTupleDominatingSet_coe_iff_closedNeighborFinset G k D).mp hD
    calc
      k * Fintype.card V = ∑ _v : V, k := by simp [Nat.mul_comm]
      _ ≤ ∑ v : V, (G.closedNeighborFinset v ∩ D).card := Finset.sum_le_sum fun v _ ↦ hle v
  have hswap : ∑ v : V, (G.closedNeighborFinset v ∩ D).card =
      ∑ u ∈ D, (G.closedNeighborFinset u).card := by
    have hl : ∀ v : V, (G.closedNeighborFinset v ∩ D).card =
        ∑ u ∈ D, if u ∈ G.closedNeighborFinset v then 1 else 0 := fun v ↦ by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones,
        Finset.sum_filter]
    have hr : ∀ u : V, (G.closedNeighborFinset u).card =
        ∑ v : V, if u ∈ G.closedNeighborFinset v then 1 else 0 := fun u ↦ by
      have heq : G.closedNeighborFinset u =
          Finset.univ.filter fun v ↦ u ∈ G.closedNeighborFinset v := by
        ext v
        simp [mem_closedNeighborFinset, eq_comm, adj_comm]
      rw [heq, Finset.card_eq_sum_ones, Finset.sum_filter]
    simp_rw [hl, hr]
    exact Finset.sum_comm
  have hup : ∑ u ∈ D, (G.closedNeighborFinset u).card ≤ (G.maxDegree + 1) * D.card := by
    calc
      ∑ u ∈ D, (G.closedNeighborFinset u).card
        ≤ ∑ _u ∈ D, (G.maxDegree + 1) := Finset.sum_le_sum fun u _ ↦ by
          rw [G.closedNeighborFinset_def u, Finset.card_insert_of_notMem (by simp),
            G.card_neighborFinset_eq_degree]
          exact Nat.add_le_add_right (G.degree_le_maxDegree u) 1
      _ = (G.maxDegree + 1) * D.card := by simp [Nat.mul_comm]
  exact hlow.trans (hswap.trans_le hup)

private lemma isTupleDominatingSet_image_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} {D : Set V} (hD : IsTupleDominatingSet G k D) :
    IsTupleDominatingSet H k (e '' D) := by
  intro w
  have himg : e '' (G.closedNeighborSet (e.symm w) ∩ D) ⊆ H.closedNeighborSet w ∩ (e '' D) := by
    rintro _ ⟨v, ⟨hnb, hv⟩, rfl⟩
    have hw : e v ∈ H.closedNeighborSet w := by
      rw [← e.apply_symm_apply w, ← e.image_closedNeighborSet]
      exact ⟨v, hnb, rfl⟩
    exact ⟨hw, v, hv, rfl⟩
  exact (hD (e.symm w)).trans <|
    (e.injective.encard_image _).symm.le.trans (Set.encard_le_encard himg)

/-- Graph isomorphisms preserve and reflect `k`-tuple dominating sets. -/
theorem Iso.isTupleDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (D : Set V) : IsTupleDominatingSet H k (e '' D) ↔ IsTupleDominatingSet G k D := by
  refine ⟨fun h ↦ ?_, isTupleDominatingSet_image_imp e⟩
  have heq : e.symm '' (e '' D) = D := by ext x; simp
  simpa [heq] using isTupleDominatingSet_image_imp e.symm h

/-- Graph isomorphisms preserve and reflect `k`-tuple dominating finsets. -/
theorem Iso.isTupleDominatingSet_map_coe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (D : Finset V) :
    IsTupleDominatingSet H k ((D.map e.toEquiv.toEmbedding : Finset W) : Set W) ↔
      IsTupleDominatingSet G k (D : Set V) := by
  simpa [Finset.coe_map] using Iso.isTupleDominatingSet_image_iff e k (D : Set V)

/-- A subset `S` of `V ⊕ W` is `k`-tuple dominating in `G ⊕g H` iff its left and right preimages
are `k`-tuple dominating in `G` and `H`. -/
@[simp]
theorem isTupleDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ)
    (S : Set (V ⊕ W)) :
    IsTupleDominatingSet (G ⊕g H) k S ↔
      IsTupleDominatingSet G k (Sum.inl ⁻¹' S) ∧ IsTupleDominatingSet H k (Sum.inr ⁻¹' S) := by
  have hinl : ∀ u : V, (G ⊕g H).closedNeighborSet (.inl u) ∩ S =
      Sum.inl '' (G.closedNeighborSet u ∩ (Sum.inl ⁻¹' S)) := fun u ↦ by
    ext (v | w) <;> simp
  have hinr : ∀ w : W, (G ⊕g H).closedNeighborSet (.inr w) ∩ S =
      Sum.inr '' (H.closedNeighborSet w ∩ (Sum.inr ⁻¹' S)) := fun w ↦ by
    ext (v | u) <;> simp
  refine ⟨fun h ↦ ⟨fun u ↦ ?_, fun w ↦ ?_⟩, fun ⟨hG, hH⟩ x ↦ ?_⟩
  · have h1 := h (.inl u)
    rwa [hinl, Sum.inl_injective.encard_image] at h1
  · have h1 := h (.inr w)
    rwa [hinr, Sum.inr_injective.encard_image] at h1
  · rcases x with u | w
    · rw [hinl, Sum.inl_injective.encard_image]
      exact hG u
    · rw [hinr, Sum.inr_injective.encard_image]
      exact hH w

/-- On an edgeless graph `⊥`, only `Set.univ` is `1`-tuple dominating. -/
theorem isTupleDominatingSet_bot_one_iff (D : Set V) :
    IsTupleDominatingSet (⊥ : SimpleGraph V) 1 D ↔ D = Set.univ := by
  rw [isTupleDominatingSet_one_iff, ← isMultiDominatingSet_one_iff,
    isMultiDominatingSet_bot_iff le_rfl]

/-- On an edgeless graph `⊥`, for `2 ≤ k`, a `k`-tuple dominating set exists iff `V` is empty. -/
theorem isTupleDominatingSet_bot_iff_of_two_le {k : ℕ} (hk : 2 ≤ k) (D : Set V) :
    IsTupleDominatingSet (⊥ : SimpleGraph V) k D ↔ IsEmpty V := by
  refine ⟨fun h ↦ ⟨fun v ↦ ?_⟩, fun _ v ↦ isEmptyElim v⟩
  have hv := h v
  rw [closedNeighborSet_bot] at hv
  have hle : (({v} ∩ D : Set V).encard) ≤ 1 := by
    simpa using Set.encard_le_encard (Set.inter_subset_left (s := {v}) (t := D))
  have hcontra : (k : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := hv.trans hle
  have hk1 : k ≤ 1 := Nat.cast_le.mp hcontra
  omega

/-- Complete characterization of `k`-tuple dominating sets on an edgeless graph `⊥`. -/
theorem isTupleDominatingSet_bot_iff (k : ℕ) (D : Set V) :
    IsTupleDominatingSet (⊥ : SimpleGraph V) k D ↔
      k = 0 ∨ (k = 1 ∧ D = Set.univ) ∨ IsEmpty V := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_ne k 1 with rfl | hk1
    · rw [isTupleDominatingSet_bot_one_iff]
      simp only [Nat.one_ne_zero, true_and, false_or]
      exact ⟨Or.inl, fun h ↦ h.elim id fun _ ↦ Set.eq_univ_of_forall fun v ↦ isEmptyElim v⟩
    · have hk2 : 2 ≤ k := by omega
      rw [isTupleDominatingSet_bot_iff_of_two_le hk2]
      simp [hk0, hk1]

/-- Positive witness for `PaperLib.SimpleGraph.IsTupleDominatingSet`: in any nontrivial finite
graph with `k - 1 ≤ G.minDegree`, `Set.univ` is a nontrivial `k`-tuple dominating set. -/
theorem exists_isTupleDominatingSet_nontrivial [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k - 1 ≤ G.minDegree) :
    ∃ D : Set V, D.Nontrivial ∧ IsTupleDominatingSet G k D :=
  ⟨Set.univ, Set.nontrivial_univ, isTupleDominatingSet_univ_of_minDegree G hk⟩

/-- Negative witness for `PaperLib.SimpleGraph.IsTupleDominatingSet`: for `1 ≤ k`, `∅` is never
`k`-tuple dominating on a nonempty graph. -/
theorem exists_not_isTupleDominatingSet_nontrivial [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : ∃ D : Set V, ¬ IsTupleDominatingSet G k D :=
  ⟨∅, by simp [not_isEmpty_of_nonempty, Nat.ne_of_gt hk]⟩

end TupleDomination

/-! ### 2. The $k$-Tuple Domination Number -/

section TupleDominationNumber

variable {V W : Type*} [Fintype V]

/-- The **`k`-tuple domination number** $\gamma_{\times k}(G)$ of a finite graph `G`: the infimum of
`D.card` over all `k`-tuple dominating finsets `D` of `G` (attained as a minimum whenever a
`k`-tuple dominating set exists, in particular when `k - 1 ≤ G.minDegree`, and equal to `0` by
`Nat.sInf_empty` if none exists). -/
noncomputable def tupleDominationNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m | m ≤ Fintype.card V ∧ ∃ D : Finset V, IsTupleDominatingSet G k (D : Set V) ∧ D.card = m}

lemma tupleDominationNumber_def (G : SimpleGraph V) (k : ℕ) :
    tupleDominationNumber G k =
      sInf {m | ∃ D : Finset V, IsTupleDominatingSet G k (D : Set V) ∧ D.card = m} := by
  rw [tupleDominationNumber]
  congr 1
  ext m
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨D, hD, hc⟩ ↦ ⟨hc ▸ D.card_le_univ, D, hD, hc⟩⟩

/-- Whenever `G` admits at least one `k`-tuple dominating finset, it admits one of cardinality
`tupleDominationNumber G k`. -/
theorem exists_isTupleDominatingSet_card_eq_tupleDominationNumber {G : SimpleGraph V} {k : ℕ}
    (h : ∃ D : Finset V, IsTupleDominatingSet G k (D : Set V)) :
    ∃ D : Finset V, IsTupleDominatingSet G k (D : Set V) ∧ D.card = tupleDominationNumber G k := by
  obtain ⟨D₀, hD₀⟩ := h
  rw [tupleDominationNumber_def]
  exact Nat.sInf_mem
    (s := {m | ∃ D : Finset V, IsTupleDominatingSet G k (D : Set V) ∧ D.card = m})
    ⟨D₀.card, D₀, hD₀, rfl⟩

/-- Any finite decidable graph with `k - 1 ≤ G.minDegree` admits a `k`-tuple dominating finset
achieving `tupleDominationNumber G k`. -/
theorem exists_isTupleDominatingSet_card_eq_of_minDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k - 1 ≤ G.minDegree) :
    ∃ D : Finset V, IsTupleDominatingSet G k (D : Set V) ∧ D.card = tupleDominationNumber G k :=
  exists_isTupleDominatingSet_card_eq_tupleDominationNumber
    ⟨Finset.univ, by simpa using isTupleDominatingSet_univ_of_minDegree G hk⟩

lemma tupleDominationNumber_le_of_isTupleDominatingSet {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : IsTupleDominatingSet G k (D : Set V)) : tupleDominationNumber G k ≤ D.card := by
  rw [tupleDominationNumber_def]
  exact Nat.sInf_le ⟨D, hD, rfl⟩

/-- Unconditional upper bound $\gamma_{\times k}(G) \le |V|$ for every finite graph `G` and `k`. -/
theorem tupleDominationNumber_le_card (G : SimpleGraph V) (k : ℕ) :
    tupleDominationNumber G k ≤ Fintype.card V := by
  by_cases h : ∃ D : Finset V, IsTupleDominatingSet G k (D : Set V)
  · obtain ⟨D, _, hcard⟩ := exists_isTupleDominatingSet_card_eq_tupleDominationNumber h
    exact hcard ▸ D.card_le_univ
  · have hemp : {m | ∃ D : Finset V, IsTupleDominatingSet G k (D : Set V) ∧ D.card = m} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun D hD _ ↦ h ⟨D, hD⟩
    rw [tupleDominationNumber_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

/-- On a nonempty finite graph with `k - 1 ≤ G.minDegree`, `k ≤ tupleDominationNumber G k`. -/
theorem le_tupleDominationNumber_of_nonempty [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k - 1 ≤ G.minDegree) : k ≤ tupleDominationNumber G k := by
  obtain ⟨D, hD, hcard⟩ := exists_isTupleDominatingSet_card_eq_of_minDegree G hk
  exact hcard ▸ hD.le_card_of_nonempty

/-- Comparison $\gamma_k(G) \le \gamma_{\times k}(G)$ whenever `k - 1 ≤ G.minDegree`. -/
theorem multiDominationNumber_le_tupleDominationNumber (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k - 1 ≤ G.minDegree) :
    G.multiDominationNumber k ≤ tupleDominationNumber G k := by
  obtain ⟨D, hD, hcard⟩ := exists_isTupleDominatingSet_card_eq_of_minDegree G hk
  exact hcard ▸ G.multiDominationNumber_le_of_isMultiDominatingSet hD.isMultiDominatingSet

/-- **Harary–Haynes lower bound** on $\gamma_{\times k}(G)$: whenever `k - 1 ≤ G.minDegree`,
`k * |V| ≤ (Δ(G) + 1) * tupleDominationNumber G k`. -/
theorem mul_card_le_maxDegree_add_one_mul_tupleDominationNumber (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k - 1 ≤ G.minDegree) :
    k * Fintype.card V ≤ (G.maxDegree + 1) * tupleDominationNumber G k := by
  obtain ⟨D, hD, hcard⟩ := exists_isTupleDominatingSet_card_eq_of_minDegree G hk
  exact hcard ▸ hD.mul_card_le_maxDegree_add_one_mul_card

/-- The `0`-tuple domination number of every finite graph is `0`. -/
@[simp, grind =]
theorem tupleDominationNumber_zero (G : SimpleGraph V) : tupleDominationNumber G 0 = 0 :=
  Nat.eq_zero_of_le_zero <|
    (tupleDominationNumber_le_of_isTupleDominatingSet (G := G) (D := ∅) (by simp)).trans_eq
      Finset.card_empty

/-- The `1`-tuple domination number coincides with the ordinary domination number. -/
@[simp, grind =]
theorem tupleDominationNumber_one (G : SimpleGraph V) :
    tupleDominationNumber G 1 = G.dominationNumber := by
  rw [tupleDominationNumber_def, dominationNumber_def]
  simp_rw [isTupleDominatingSet_one_iff]

/-- On an empty vertex type, the `k`-tuple domination number is `0` for every `k : ℕ`. -/
@[simp]
theorem tupleDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    tupleDominationNumber G k = 0 :=
  Nat.eq_zero_of_le_zero ((tupleDominationNumber_le_card G k).trans_eq Fintype.card_eq_zero)

/-- Monotonicity of $\gamma_{\times k}(G)$ in `k` within the feasible range
`k₂ - 1 ≤ G.minDegree`. -/
theorem tupleDominationNumber_mono_right (G : SimpleGraph V) [DecidableRel G.Adj] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hk₂ : k₂ - 1 ≤ G.minDegree) :
    tupleDominationNumber G k₁ ≤ tupleDominationNumber G k₂ := by
  obtain ⟨D, hD, hcard⟩ := exists_isTupleDominatingSet_card_eq_of_minDegree G hk₂
  exact hcard ▸ tupleDominationNumber_le_of_isTupleDominatingSet (hD.anti_left hk)

/-- Adding edges (`G ≤ H`) can only decrease or preserve $\gamma_{\times k}$ when
`k - 1 ≤ G.minDegree`. -/
theorem tupleDominationNumber_anti_graph {G H : SimpleGraph V} [DecidableRel G.Adj] (hGH : G ≤ H)
    {k : ℕ} (hk : k - 1 ≤ G.minDegree) :
    tupleDominationNumber H k ≤ tupleDominationNumber G k := by
  obtain ⟨D, hD, hcard⟩ := exists_isTupleDominatingSet_card_eq_of_minDegree G hk
  exact hcard ▸ tupleDominationNumber_le_of_isTupleDominatingSet (hD.of_le hGH)

/-- Graph isomorphisms preserve the `k`-tuple domination number. -/
theorem Iso.tupleDominationNumber_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : tupleDominationNumber G k = tupleDominationNumber H k := by
  rw [tupleDominationNumber_def, tupleDominationNumber_def]
  congr 1
  ext m
  refine ⟨fun ⟨D, hD, hc⟩ ↦
      ⟨D.map e.toEquiv.toEmbedding, (Iso.isTupleDominatingSet_map_coe_iff e k D).mpr hD,
        by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦
      ⟨T.map e.symm.toEquiv.toEmbedding, (Iso.isTupleDominatingSet_map_coe_iff e.symm k T).mpr hT,
        by simpa using hc⟩⟩

/-- Additivity of the `k`-tuple domination number across binary disjoint sums `G ⊕g H` whenever
both summands satisfy the minimum-degree feasibility condition `k - 1 ≤ minDegree`. -/
theorem tupleDominationNumber_sum [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {k : ℕ}
    (hG : k - 1 ≤ G.minDegree) (hH : k - 1 ≤ H.minDegree) :
    tupleDominationNumber (G ⊕g H) k = tupleDominationNumber G k + tupleDominationNumber H k := by
  classical
  obtain ⟨D₁, hD₁, hc₁⟩ := exists_isTupleDominatingSet_card_eq_of_minDegree G hG
  obtain ⟨D₂, hD₂, hc₂⟩ := exists_isTupleDominatingSet_card_eq_of_minDegree H hH
  have hdom : IsTupleDominatingSet (G ⊕g H) k
      ((D₁.disjSum D₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
    rw [isTupleDominatingSet_sum_iff]
    have h1 : Sum.inl ⁻¹' ((D₁.disjSum D₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) = (D₁ : Set V) := by
      ext; simp
    have h2 : Sum.inr ⁻¹' ((D₁.disjSum D₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) = (D₂ : Set W) := by
      ext; simp
    exact ⟨h1 ▸ hD₁, h2 ▸ hD₂⟩
  refine le_antisymm ?_ ?_
  · exact (tupleDominationNumber_le_of_isTupleDominatingSet hdom).trans_eq <| by
      rw [Finset.card_disjSum, hc₁, hc₂]
  · obtain ⟨S, hS, hc⟩ :=
      exists_isTupleDominatingSet_card_eq_tupleDominationNumber ⟨D₁.disjSum D₂, hdom⟩
    rw [isTupleDominatingSet_sum_iff] at hS
    have h1 : Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext; simp
    have h2 : Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext; simp
    have hle₁ := tupleDominationNumber_le_of_isTupleDominatingSet (G := G) (h1 ▸ hS.1)
    have hle₂ := tupleDominationNumber_le_of_isTupleDominatingSet (G := H) (h2 ▸ hS.2)
    have hcard : S.toLeft.card + S.toRight.card = S.card := by
      rw [← Finset.card_disjSum, Finset.toLeft_disjSum_toRight]
    omega

/-- Exact evaluation on complete graphs: $\gamma_{\times k}(K_V) = k$ whenever `k ≤ |V|`. -/
theorem tupleDominationNumber_top {k : ℕ} (hcard : k ≤ Fintype.card V) :
    tupleDominationNumber (⊤ : SimpleGraph V) k = k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact tupleDominationNumber_zero (⊤ : SimpleGraph V)
  · have hpos : 0 < Fintype.card V := lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) hcard
    have : Nonempty V := Fintype.card_pos_iff.mp hpos
    obtain ⟨D, _, hc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) hcard
    have hD : IsTupleDominatingSet (⊤ : SimpleGraph V) k (D : Set V) := fun v ↦ by
      rw [closedNeighborSet_top, Set.univ_inter, Set.encard_coe_eq_coe_finsetCard, hc]
    refine le_antisymm
      ((tupleDominationNumber_le_of_isTupleDominatingSet hD).trans_eq hc) ?_
    obtain ⟨S, hS, hScard⟩ :=
      exists_isTupleDominatingSet_card_eq_tupleDominationNumber ⟨D, hD⟩
    exact hScard ▸ hS.le_card_of_nonempty

/-- Exact evaluation on edgeless graphs at `k = 1`: $\gamma_{\times 1}(\overline{K_V}) = |V|$. -/
theorem tupleDominationNumber_bot_one :
    tupleDominationNumber (⊥ : SimpleGraph V) 1 = Fintype.card V := by
  rw [tupleDominationNumber_one, ← multiDominationNumber_one, multiDominationNumber_bot le_rfl]

end TupleDominationNumber

/-! ### 3. Concrete Benchmarks on $C_4$ -/

section CycleFourBenchmarks

/-- On $C_4$, the antipodal pair $\{0, 2\}$ is `2`-dominating
(`SimpleGraph.isMultiDominatingSet_cycleGraph_four_zero_two`) yet NOT `2`-tuple dominating, since
vertex `0` has no neighbor inside `{0, 2}`. -/
theorem not_isTupleDominatingSet_cycleGraph_four_pair :
    ¬ IsTupleDominatingSet (cycleGraph 4) 2 (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [isTupleDominatingSet_coe_iff_relDegree]
  rintro ⟨_, hin⟩
  have h0 := hin 0 (by decide)
  rw [relDegree_eq_card_filter] at h0
  revert h0
  decide

/-- On $C_4$, the vertex triple $\{0, 1, 2\}$ is a `2`-tuple dominating set. -/
theorem isTupleDominatingSet_cycleGraph_four_triple :
    IsTupleDominatingSet (cycleGraph 4) 2 (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [isTupleDominatingSet_coe_iff_closedNeighborFinset]
  intro v
  rw [closedNeighborFinset_def]
  fin_cases v <;> decide

/-- Exact `2`-tuple (double) domination number of $C_4$:
$\gamma_{\times 2}(C_4) = 3 > 2 = \gamma_2(C_4)$. -/
theorem tupleDominationNumber_cycleGraph_four_two :
    tupleDominationNumber (cycleGraph 4) 2 = 3 := by
  refine le_antisymm ?_ ?_
  · exact (tupleDominationNumber_le_of_isTupleDominatingSet
      isTupleDominatingSet_cycleGraph_four_triple).trans_eq (by decide)
  · obtain ⟨D, hD, hcard⟩ :=
      exists_isTupleDominatingSet_card_eq_tupleDominationNumber
        ⟨{0, 1, 2}, isTupleDominatingSet_cycleGraph_four_triple⟩
    have hmul := hD.mul_card_le_maxDegree_add_one_mul_card
    have hmax : (cycleGraph 4).maxDegree ≤ 2 :=
      (cycleGraph 4).maxDegree_le_of_forall_degree_le 2 fun v ↦
        (cycleGraph_degree_three_le (n := 1) (v := v)).le
    rw [Fintype.card_fin, hcard] at hmul
    have hle : ((cycleGraph 4).maxDegree + 1) * tupleDominationNumber (cycleGraph 4) 2 ≤
        3 * tupleDominationNumber (cycleGraph 4) 2 :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hmax 1)
    omega

end CycleFourBenchmarks

end PaperLib.SimpleGraph
