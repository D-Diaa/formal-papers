module

public import PaperLib.Combinatorics.SimpleGraph.FriedmanPippenger
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Hall.Deficiency

/-!
# 2-Matchings, Contraction, Tutte–Berge Formula, and Generalized Cycles

This module develops fractional-capacity-$2$ integer matchings (**2-matchings**) on finite simple
graphs `G : SimpleGraph V`, vertex-set **contraction** of independent sets, the **Tutte–Berge
formula for 2-matchings**, edge-copy list realization, and **generalized cycles**.

## Main declarations

- `SimpleGraph.IsTwoMatching`, `SimpleGraph.twoMatchingSize`,
  `SimpleGraph.two_mul_twoMatchingSize_eq_sum`, `SimpleGraph.IsTwoMatching.twoMatchingSize_le_card`:
  edge-weight functions `w : Sym2 V → ℕ` supported on `G.edgeSet` with `w e ≤ 2` and incident
  vertex sum `≤ 2`, their total weight `∑ e ∈ G.edgeFinset, w e`, and the degree-sum identity.
- `SimpleGraph.contraction`, `SimpleGraph.IsContractingWith`, `SimpleGraph.IsContracting`:
  contraction $|S| - |N_G(S)|$ (built on `SimpleGraph.externalNeighbors`) and $c$-contracting /
  contracting independent sets with monotonicity and subset/difference APIs.
- `SimpleGraph.twoMatchingSize_le_card_sub_contraction`,
  `SimpleGraph.exists_twoMatching_tutte_berge`,
  `SimpleGraph.exists_twoMatching_of_not_isContractingWith`,
  `SimpleGraph.exists_twoMatching_card_of_not_isContracting`: weak duality, the Tutte–Berge
  minimax theorem for 2-matchings proved unconditionally via the deficiency form of Hall's theorem
  (`Finset.exists_partialInjective_card_add_card_eq_card_add_card_biUnion`), and characterizations
  when no $c$-contracting (or contracting) independent set exists.
- `SimpleGraph.IsTwoMatching.exists_edgeCopyList`: realization of any 2-matching as a list of
  oriented graph edges with total length `G.twoMatchingSize w` and at most `2` incidences per
  vertex.
- `SimpleGraph.IsGeneralizedCycle`, `SimpleGraph.IsGeneralizedCycle.mono`,
  `SimpleGraph.IsGeneralizedCycle.subset_component`,
  `SimpleGraph.IsGeneralizedCycle.card_inter_indepSet_le`,
  `SimpleGraph.IsGeneralizedCycle.card_inter_indepSet_le_of_two_le_card`: empty sets, singletons,
  adjacent vertex pairs, and vertex sets of simple cycles, together with component containment and
  independence intersection bounds.
- Concrete nontrivial witnesses on `Fin 3` and `Fin 4` ($K_3$, $C_4$, and $K_{1,3}$).
-/

@[expose] public section

open Finset

namespace SimpleGraph

section TwoMatching

variable {V : Type*}

/-- A weight function `w : Sym2 V → ℕ` is a **2-matching** of `G` if `w` vanishes outside
`G.edgeSet`, takes values at most `2` on every edge, and has total weight at most `2` incident to
every vertex `v`. -/
def IsTwoMatching [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) : Prop :=
  (∀ e, e ∉ G.edgeSet → w e = 0) ∧ (∀ e, w e ≤ 2) ∧ (∀ v, ∑ u ∈ G.neighborFinset v, w s(v, u) ≤ 2)

theorem isTwoMatching_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) :
    G.IsTwoMatching w =
      ((∀ e, e ∉ G.edgeSet → w e = 0) ∧ (∀ e, w e ≤ 2) ∧
        (∀ v, ∑ u ∈ G.neighborFinset v, w s(v, u) ≤ 2)) := rfl

@[simp, grind =]
theorem isTwoMatching_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℕ} :
    G.IsTwoMatching w ↔
      (∀ e, e ∉ G.edgeSet → w e = 0) ∧ (∀ e, w e ≤ 2) ∧
        (∀ v, ∑ u ∈ G.neighborFinset v, w s(v, u) ≤ 2) := Iff.rfl

theorem IsTwoMatching.eq_zero_of_notMem_edgeSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ℕ} (h : G.IsTwoMatching w) {e : Sym2 V}
    (he : e ∉ G.edgeSet) : w e = 0 := h.1 e he

theorem IsTwoMatching.le_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℕ} (h : G.IsTwoMatching w) (e : Sym2 V) : w e ≤ 2 := h.2.1 e

theorem IsTwoMatching.sum_neighborFinset_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ℕ} (h : G.IsTwoMatching w) (v : V) :
    ∑ u ∈ G.neighborFinset v, w s(v, u) ≤ 2 := h.2.2 v

/-- The identically zero weight function is a 2-matching of `G`. -/
theorem isTwoMatching_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsTwoMatching (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ Nat.zero_le 2, fun _ ↦ by simp⟩

/-- Monotonicity of `SimpleGraph.IsTwoMatching` under graph inclusion `G ≤ G'`. -/
theorem IsTwoMatching.mono [Fintype V] {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] {w : Sym2 V → ℕ} (h : G.IsTwoMatching w) (hGG' : G ≤ G') :
    G'.IsTwoMatching w := by
  refine ⟨fun e he ↦ h.eq_zero_of_notMem_edgeSet fun heG ↦ he (edgeSet_mono hGG' heG), h.le_two,
    fun v ↦ ?_⟩
  have hsub : G.neighborFinset v ⊆ G'.neighborFinset v := fun u hu ↦
    (G'.mem_neighborFinset v u).mpr (hGG' ((G.mem_neighborFinset v u).mp hu))
  have hsum : ∑ u ∈ G'.neighborFinset v, w s(v, u) =
      ∑ u ∈ G.neighborFinset v, w s(v, u) := by
    rw [← Finset.sum_subset hsub]
    exact fun u _ huG ↦ h.eq_zero_of_notMem_edgeSet (by simpa using huG)
  rw [hsum]
  exact h.sum_neighborFinset_le_two v

/-- The **size** of a weight function `w : Sym2 V → ℕ` on `G`, defined as
`∑ e ∈ G.edgeFinset, w e`. -/
def twoMatchingSize (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) : ℕ :=
  ∑ e ∈ G.edgeFinset, w e

theorem twoMatchingSize_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) : G.twoMatchingSize w = ∑ e ∈ G.edgeFinset, w e := rfl

@[simp]
theorem twoMatchingSize_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.twoMatchingSize (fun _ ↦ 0) = 0 := by simp [twoMatchingSize]

@[simp]
theorem twoMatchingSize_bot [Fintype V] (w : Sym2 V → ℕ) :
    (⊥ : SimpleGraph V).twoMatchingSize w = 0 := by simp [twoMatchingSize]

/-- Handshaking identity for edge weights: twice `G.twoMatchingSize w` equals the sum over all
vertices of the incident edge weights. -/
theorem two_mul_twoMatchingSize_eq_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℕ) :
    2 * G.twoMatchingSize w = ∑ v : V, ∑ u ∈ G.neighborFinset v, w s(v, u) := by
  classical
  have hfst : ∑ d : G.Dart, w d.edge = ∑ v : V, ∑ u ∈ G.neighborFinset v, w s(v, u) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset G.Dart) (fun d ↦ d.fst)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hfib : Finset.univ.filter (fun d : G.Dart ↦ d.fst = v) =
        Finset.univ.image (G.dartOfNeighborSet v) := by simpa using G.dart_fst_fiber v
    rw [hfib, Finset.sum_image (fun x _ y _ hxy ↦ G.dartOfNeighborSet_injective v hxy),
      ← Finset.sum_coe_sort (G.neighborFinset v)]
    exact Finset.sum_equiv (Equiv.subtypeEquivRight fun u ↦ (G.mem_neighborFinset v u).symm)
      (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  have hedge : ∑ d : G.Dart, w d.edge = 2 * G.twoMatchingSize w := by
    have hsum_d :
        ∑ e ∈ G.edgeFinset, ∑ _d ∈ (Finset.univ : Finset G.Dart).filter (fun d ↦ d.edge = e),
          w e = ∑ d : G.Dart, w d.edge :=
      Finset.sum_fiberwise_of_maps_to' (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem) w
    rw [← hsum_d, twoMatchingSize_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_const, smul_eq_mul,
      G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)]
  exact hedge.symm.trans hfst

/-- Passing to a supergraph `G ≤ G'` preserves the size of any 2-matching of `G`. -/
theorem IsTwoMatching.twoMatchingSize_mono_graph [Fintype V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {w : Sym2 V → ℕ} (h : G.IsTwoMatching w)
    (hGG' : G ≤ G') : G'.twoMatchingSize w = G.twoMatchingSize w := by
  rw [twoMatchingSize_def, twoMatchingSize_def, ← Finset.sum_subset (edgeFinset_mono hGG')]
  exact fun e _ heG ↦ h.eq_zero_of_notMem_edgeSet (by simpa using heG)

/-- Every 2-matching of `G` has size at most `Fintype.card V`. -/
theorem IsTwoMatching.twoMatchingSize_le_card [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ℕ} (h : G.IsTwoMatching w) :
    G.twoMatchingSize w ≤ Fintype.card V := by
  classical
  have hsum : 2 * G.twoMatchingSize w ≤ 2 * Fintype.card V := by
    rw [G.two_mul_twoMatchingSize_eq_sum w]
    calc
      ∑ v : V, ∑ u ∈ G.neighborFinset v, w s(v, u) ≤ ∑ _ : V, 2 :=
        Finset.sum_le_sum fun v _ ↦ h.sum_neighborFinset_le_two v
      _ = 2 * Fintype.card V := by simp [mul_comm]
  omega

end TwoMatching

section Contraction

variable {V : Type*} [Fintype V]

/-- Computable biUnion-minus-self representation of `SimpleGraph.externalNeighbors`. -/
theorem externalNeighbors_eq_biUnion_sdiff [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    G.externalNeighbors S = (S.biUnion fun v ↦ G.neighborFinset v) \ S := by
  ext v
  simp [mem_externalNeighbors, and_comm]

theorem mem_externalNeighbors_iff {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ G.externalNeighbors S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v :=
  G.mem_externalNeighbors

/-- A vertex set `S` is disjoint from its external neighborhood `G.externalNeighbors S`. -/
theorem disjoint_externalNeighbors (G : SimpleGraph V) (S : Finset V) :
    Disjoint S (G.externalNeighbors S) :=
  (G.disjoint_externalNeighbors_self S).symm

@[simp]
theorem externalNeighbors_bot (S : Finset V) : (⊥ : SimpleGraph V).externalNeighbors S = ∅ := by
  ext v; simp

/-- Every external neighbor of `S` belongs to `S.biUnion fun v ↦ G.neighborFinset v`. -/
theorem externalNeighbors_subset_biUnion [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    G.externalNeighbors S ⊆ S.biUnion fun v ↦ G.neighborFinset v := by
  rw [G.externalNeighbors_eq_biUnion_sdiff]; exact Finset.sdiff_subset

/-- For an independent set `S`, `G.externalNeighbors S` coincides with
`S.biUnion fun v ↦ G.neighborFinset v`. -/
theorem externalNeighbors_eq_biUnion_of_isIndepSet [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.externalNeighbors S = S.biUnion fun v ↦ G.neighborFinset v := by
  ext v
  rw [mem_externalNeighbors_iff, Finset.mem_biUnion]
  refine ⟨fun ⟨_, u, hu, hadj⟩ ↦ ⟨u, hu, (G.mem_neighborFinset u v).mpr hadj⟩,
    fun ⟨u, hu, huv⟩ ↦ ?_⟩
  have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp huv
  exact ⟨fun hv ↦ hS hu hv (G.ne_of_adj hadj) hadj, u, hu, hadj⟩

/-- Every neighbor of a vertex in an independent set `S` lies in `G.externalNeighbors S`. -/
theorem neighborFinset_subset_externalNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) {v : V} (hv : v ∈ S) :
    G.neighborFinset v ⊆ G.externalNeighbors S := by
  classical
  rw [G.externalNeighbors_eq_biUnion_of_isIndepSet hS]
  exact Finset.subset_biUnion_of_mem (fun w ↦ G.neighborFinset w) hv

/-- Every external neighbor of `S` lies in `Finset.univ \ S`. -/
theorem externalNeighbors_subset_sdiff [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    G.externalNeighbors S ⊆ Finset.univ \ S := fun v hv ↦
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (mem_externalNeighbors_iff.mp hv).1⟩

/-- The cardinality of `S` plus the cardinality of `G.externalNeighbors S` is at most
`Fintype.card V`. -/
theorem card_add_card_externalNeighbors_le (G : SimpleGraph V) (S : Finset V) :
    #S + #(G.externalNeighbors S) ≤ Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint (G.disjoint_externalNeighbors S)]
  exact Finset.card_le_univ _

/-- External neighborhoods are subadditive under union. -/
theorem externalNeighbors_union_subset [DecidableEq V] (G : SimpleGraph V) (S T : Finset V) :
    G.externalNeighbors (S ∪ T) ⊆ G.externalNeighbors S ∪ G.externalNeighbors T := by
  intro v hv
  obtain ⟨hvST, u, hu, hadj⟩ := mem_externalNeighbors_iff.mp hv
  rw [Finset.mem_union] at hu ⊢
  rcases hu with huS | huT
  · exact Or.inl (mem_externalNeighbors_iff.mpr ⟨fun h ↦ hvST (Finset.mem_union_left T h),
      u, huS, hadj⟩)
  · exact Or.inr (mem_externalNeighbors_iff.mpr ⟨fun h ↦ hvST (Finset.mem_union_right S h),
      u, huT, hadj⟩)

/-- Deleting `T.biUnion fun v ↦ G.neighborFinset v` from `T` produces an independent set. -/
theorem isIndepSet_sdiff_biUnion [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) :
    G.IsIndepSet ((T \ T.biUnion fun v ↦ G.neighborFinset v : Finset V) : Set V) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, Finset.mem_sdiff] at hu hv
  exact hv.2 (Finset.mem_biUnion.mpr ⟨u, hu.1, (G.mem_neighborFinset u v).mpr hadj⟩)

/-- For `S = T \ T.biUnion fun v ↦ G.neighborFinset v`, `G.externalNeighbors S` is contained in
`(T.biUnion fun v ↦ G.neighborFinset v) \ T`. -/
theorem externalNeighbors_sdiff_biUnion_subset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) :
    G.externalNeighbors (T \ T.biUnion fun v ↦ G.neighborFinset v) ⊆
      (T.biUnion fun v ↦ G.neighborFinset v) \ T := by
  intro x hx
  obtain ⟨_, v, hv, hadj⟩ := mem_externalNeighbors_iff.mp hx
  rw [Finset.mem_sdiff] at hv
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
    ⟨v, hv.1, (G.mem_neighborFinset v x).mpr hadj⟩, fun hxT ↦ hv.2 ?_⟩
  exact Finset.mem_biUnion.mpr ⟨x, hxT, (G.mem_neighborFinset x v).mpr hadj.symm⟩

/-- The **contraction** of a vertex finset `S` in `G`, defined as
`(#S : ℤ) - #(G.externalNeighbors S)`. -/
noncomputable def contraction (G : SimpleGraph V) (S : Finset V) : ℤ :=
  (#S : ℤ) - #(G.externalNeighbors S)

theorem contraction_def (G : SimpleGraph V) (S : Finset V) :
    G.contraction S = (#S : ℤ) - #(G.externalNeighbors S) := rfl

@[simp]
theorem contraction_empty (G : SimpleGraph V) :
    G.contraction ∅ = 0 := by simp [contraction]

@[simp]
theorem contraction_bot (S : Finset V) :
    (⊥ : SimpleGraph V).contraction S = #S := by simp [contraction]

/-- The contraction of a singleton `{v}` is `1 - (G.degree v : ℤ)`. -/
theorem contraction_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.contraction {v} = 1 - (G.degree v : ℤ) := by
  rw [contraction_def, externalNeighbors_singleton, Finset.card_singleton,
    card_neighborFinset_eq_degree]; rfl

/-- The contraction of `S` is at most `#S`. -/
theorem contraction_le_card (G : SimpleGraph V) (S : Finset V) :
    G.contraction S ≤ #S := by rw [contraction_def]; omega

/-- Antitonicity of `SimpleGraph.contraction` in the ambient graph: adding edges can only decrease
contraction. -/
theorem contraction_antitone_graph {G G' : SimpleGraph V} (hGG' : G ≤ G') (S : Finset V) :
    G'.contraction S ≤ G.contraction S := by
  have hle : #(G.externalNeighbors S) ≤ #(G'.externalNeighbors S) :=
    Finset.card_le_card (externalNeighbors_mono_graph hGG' S)
  rw [contraction_def, contraction_def]; omega

/-- Passing from any finset `T` to the independent set
`S = T \ T.biUnion fun v ↦ G.neighborFinset v` can only increase contraction. -/
theorem le_contraction_sdiff_biUnion [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) :
    (#T : ℤ) - #(T.biUnion fun v ↦ G.neighborFinset v) ≤
      G.contraction (T \ T.biUnion fun v ↦ G.neighborFinset v) := by
  set N : Finset V := T.biUnion fun v ↦ G.neighborFinset v
  have hT : #(T \ N) + #(T ∩ N) = #T := Finset.card_sdiff_add_card_inter T N
  have hN : #(N \ T) + #(N ∩ T) = #N := Finset.card_sdiff_add_card_inter N T
  have hinter : #(T ∩ N) = #(N ∩ T) := Finset.inter_comm T N ▸ rfl
  have hsub : #(G.externalNeighbors (T \ N)) ≤ #(N \ T) :=
    Finset.card_le_card (G.externalNeighbors_sdiff_biUnion_subset T)
  rw [contraction_def]; omega

/-- A vertex finset `S` is **`c`-contracting** in `G` if `S` is independent and
`c < (G.contraction S : ℝ)`. -/
def IsContractingWith (G : SimpleGraph V) (c : ℝ) (S : Finset V) : Prop :=
  G.IsIndepSet (S : Set V) ∧ c < (G.contraction S : ℝ)

theorem isContractingWith_def (G : SimpleGraph V) (c : ℝ) (S : Finset V) :
    G.IsContractingWith c S = (G.IsIndepSet (S : Set V) ∧ c < (G.contraction S : ℝ)) := rfl

@[simp, grind =]
theorem isContractingWith_iff {G : SimpleGraph V} {c : ℝ} {S : Finset V} :
    G.IsContractingWith c S ↔ G.IsIndepSet (S : Set V) ∧ c < (G.contraction S : ℝ) := Iff.rfl

theorem IsContractingWith.isIndepSet {G : SimpleGraph V} {c : ℝ}
    {S : Finset V} (h : G.IsContractingWith c S) : G.IsIndepSet (S : Set V) := h.1

theorem IsContractingWith.lt_contraction {G : SimpleGraph V} {c : ℝ}
    {S : Finset V} (h : G.IsContractingWith c S) : c < (G.contraction S : ℝ) := h.2

/-- Antitonicity of `SimpleGraph.IsContractingWith` in the threshold `c`. -/
theorem IsContractingWith.mono_const {G : SimpleGraph V} {c c' : ℝ}
    {S : Finset V} (h : G.IsContractingWith c S) (hc : c' ≤ c) : G.IsContractingWith c' S :=
  ⟨h.isIndepSet, lt_of_le_of_lt hc h.lt_contraction⟩

/-- Antitonicity of `SimpleGraph.IsContractingWith` in the ambient graph: if `G' ≤ G` and `S` is
`c`-contracting in `G`, then `S` is `c`-contracting in `G'`. -/
theorem IsContractingWith.antitone_graph {G G' : SimpleGraph V}
    {c : ℝ} {S : Finset V} (h : G.IsContractingWith c S) (hG'G : G' ≤ G) :
    G'.IsContractingWith c S := by
  refine ⟨fun u hu v hv hne hadj ↦ h.isIndepSet hu hv hne (hG'G hadj), ?_⟩
  have hle : (G.contraction S : ℝ) ≤ (G'.contraction S : ℝ) := by
    exact_mod_cast contraction_antitone_graph hG'G S
  exact lt_of_lt_of_le h.lt_contraction hle

/-- The empty set is non-`c`-contracting if and only if `0 ≤ c`. -/
theorem not_isContractingWith_empty_iff (G : SimpleGraph V) {c : ℝ} :
    ¬ G.IsContractingWith c ∅ ↔ 0 ≤ c := by simp [isContractingWith_iff, IsIndepSet]

/-- A vertex finset `S` is **contracting** in `G` if it is `0`-contracting. -/
def IsContracting (G : SimpleGraph V) (S : Finset V) : Prop :=
  G.IsContractingWith 0 S

theorem isContracting_def (G : SimpleGraph V) (S : Finset V) :
    G.IsContracting S = G.IsContractingWith 0 S := rfl

@[simp, grind =]
theorem isContracting_iff {G : SimpleGraph V} {S : Finset V} :
    G.IsContracting S ↔ G.IsIndepSet (S : Set V) ∧ 0 < G.contraction S := by
  rw [isContracting_def, isContractingWith_iff]
  exact and_congr_right fun _ ↦ by exact_mod_cast Iff.rfl

/-- Characterization of `SimpleGraph.IsContracting` by comparing cardinalities of `S` and
`G.externalNeighbors S`. -/
theorem isContracting_iff_card {G : SimpleGraph V} {S : Finset V} :
    G.IsContracting S ↔ G.IsIndepSet (S : Set V) ∧ #(G.externalNeighbors S) < #S := by
  rw [isContracting_iff, contraction_def]
  exact and_congr_right fun _ ↦ by omega

theorem isContractingWith_zero_iff {G : SimpleGraph V} {S : Finset V} :
    G.IsContractingWith 0 S ↔ G.IsContracting S := Iff.rfl

/-- For `0 ≤ c`, every `c`-contracting set is contracting. -/
theorem IsContractingWith.isContracting {G : SimpleGraph V} {c : ℝ}
    {S : Finset V} (hc : 0 ≤ c) (h : G.IsContractingWith c S) : G.IsContracting S :=
  h.mono_const hc

theorem IsContracting.isIndepSet {G : SimpleGraph V} {S : Finset V}
    (h : G.IsContracting S) : G.IsIndepSet (S : Set V) := (isContracting_iff.mp h).1

theorem IsContracting.contraction_pos {G : SimpleGraph V} {S : Finset V}
    (h : G.IsContracting S) : 0 < G.contraction S := (isContracting_iff.mp h).2

/-- Antitonicity of `SimpleGraph.IsContracting` in the ambient graph `G' ≤ G`. -/
theorem IsContracting.antitone_graph {G G' : SimpleGraph V}
    {S : Finset V} (h : G.IsContracting S) (hG'G : G' ≤ G) :
    G'.IsContracting S := IsContractingWith.antitone_graph h hG'G

/-- The empty set is never contracting. -/
theorem not_isContracting_empty (G : SimpleGraph V) :
    ¬ G.IsContracting ∅ := by simp

/-- Every contracting set is nonempty. -/
theorem IsContracting.nonempty {G : SimpleGraph V} {S : Finset V}
    (h : G.IsContracting S) : S.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  exact G.not_isContracting_empty (hempty ▸ h)

/-- For `0 ≤ c`, every `c`-contracting set is nonempty. -/
theorem IsContractingWith.nonempty {G : SimpleGraph V} {c : ℝ}
    {S : Finset V} (hc : 0 ≤ c) (h : G.IsContractingWith c S) : S.Nonempty :=
  (h.isContracting hc).nonempty

end Contraction

section TutteBerge

variable {V : Type*} [Fintype V]

/-- Weak duality in `ℕ`: for any 2-matching `w` and independent set `S`,
`G.twoMatchingSize w + #S ≤ Fintype.card V + #(G.externalNeighbors S)`. -/
theorem IsTwoMatching.twoMatchingSize_add_card_le_card_add_externalNeighbors {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ℕ} (hw : G.IsTwoMatching w) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) :
    G.twoMatchingSize w + #S ≤ Fintype.card V + #(G.externalNeighbors S) := by
  classical
  set N : Finset V := G.externalNeighbors S
  set R : Finset V := Finset.univ \ (S ∪ N)
  let d : V → ℕ := fun v ↦ ∑ u ∈ G.neighborFinset v, w s(v, u)
  have hSN : Disjoint S N := G.disjoint_externalNeighbors S
  have hSNR : Disjoint (S ∪ N) R := Finset.disjoint_sdiff
  have huniv : (S ∪ N) ∪ R = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hcard : #S + #N + #R = Fintype.card V := by
    rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hSNR,
      Finset.card_union_of_disjoint hSN]
  have hsplit : ∑ v : V, d v = (∑ v ∈ S, d v) + (∑ v ∈ N, d v) + ∑ v ∈ R, d v := by
    rw [← Finset.sum_union hSN, ← Finset.sum_union hSNR, huniv]
  have hS_bound : ∑ v ∈ S, d v ≤ ∑ u ∈ N, d u := by
    have hS_eq : ∑ v ∈ S, d v = ∑ v ∈ S, ∑ u ∈ N, (if G.Adj v u then w s(v, u) else 0) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hsub : G.neighborFinset v ⊆ N := G.neighborFinset_subset_externalNeighbors hS hv
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp only [Finset.mem_filter, mem_neighborFinset]
      exact ⟨fun hadj ↦ ⟨hsub ((G.mem_neighborFinset v u).mpr hadj), hadj⟩, fun ⟨_, hadj⟩ ↦ hadj⟩
    rw [hS_eq, Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hswap : (∑ v ∈ S, if G.Adj v u then w s(v, u) else 0) =
        ∑ v ∈ S ∩ G.neighborFinset u, w s(u, v) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ congrArg w Sym2.eq_swap
      ext v; simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, G.adj_comm]
    rw [hswap]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hdN : ∑ v ∈ N, d v ≤ 2 * #N :=
    (Finset.sum_le_sum fun v _ ↦ hw.sum_neighborFinset_le_two v).trans_eq (by simp [mul_comm])
  have hdR : ∑ v ∈ R, d v ≤ 2 * #R :=
    (Finset.sum_le_sum fun v _ ↦ hw.sum_neighborFinset_le_two v).trans_eq (by simp [mul_comm])
  have htwo : 2 * G.twoMatchingSize w ≤ 2 * (2 * #N + #R) := by
    rw [G.two_mul_twoMatchingSize_eq_sum w]
    change ∑ v : V, d v ≤ 2 * (2 * #N + #R)
    rw [hsplit]; omega
  omega

/-- Weak duality for 2-matchings: for any 2-matching `w` and independent set `S`,
`(G.twoMatchingSize w : ℤ) ≤ Fintype.card V - G.contraction S`. -/
theorem twoMatchingSize_le_card_sub_contraction (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : Sym2 V → ℕ} (hw : G.IsTwoMatching w) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (G.twoMatchingSize w : ℤ) ≤ Fintype.card V - G.contraction S := by
  have hnat := hw.twoMatchingSize_add_card_le_card_add_externalNeighbors hS
  rw [contraction_def]; omega

private theorem twoMatching_of_partialInjective [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : Finset V} (f : D → V) (hf : Function.Injective f)
    (hft : ∀ i : D, f i ∈ G.neighborFinset i) :
    let w : Sym2 V → ℕ := fun e ↦ #{i : D | s(i.1, f i) = e}
    G.IsTwoMatching w ∧ G.twoMatchingSize w = #D := by
  intro w
  have hadj : ∀ i : D, G.Adj i.1 (f i) := fun i ↦ (G.mem_neighborFinset i.1 (f i)).mp (hft i)
  have hw_edge : ∀ e, e ∉ G.edgeSet → w e = 0 := fun e he ↦
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hEq ↦ he (hEq ▸ hadj i))
  have hw_le : ∀ e, w e ≤ 2 := fun e ↦ by
    refine (Finset.card_le_card_of_injOn (s := Finset.univ.filter fun i : D ↦ s(i.1, f i) = e)
      (t := e.toFinset) Subtype.val (fun i hi ↦ ?_) fun _ _ _ _ hij ↦ Subtype.ext hij).trans ?_
    · rw [Finset.mem_coe, Finset.mem_filter] at hi
      rw [Finset.mem_coe, Sym2.mem_toFinset, ← hi.2]; exact Sym2.mem_mk_left i.1 (f i)
    · rcases e with ⟨a, b⟩
      exact (Finset.card_le_card fun x hx ↦ by simpa [Sym2.mem_iff] using hx).trans
        Finset.card_le_two
  have hw_deg : ∀ v, ∑ u ∈ G.neighborFinset v, w s(v, u) ≤ 2 := by
    intro v
    have hinner : ∀ i : D,
        ∑ u ∈ G.neighborFinset v, (if s(i.1, f i) = s(v, u) then 1 else 0) ≤
          (if i.1 = v then 1 else 0) + (if f i = v then 1 else 0) := by
      intro i
      by_cases hi : i.1 = v
      · have hfilt : (G.neighborFinset v).filter (fun u ↦ s(i.1, f i) = s(v, u)) = {f i} := by
          ext u
          simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton, hi,
            Sym2.eq_iff, true_and]
          exact ⟨fun ⟨hvu, h⟩ ↦ h.elim Eq.symm fun ⟨hvu', _⟩ ↦ absurd hvu' hvu.ne,
            fun h ↦ by subst h; exact ⟨hi ▸ hadj i, Or.inl rfl⟩⟩
        rw [← Finset.sum_filter, hfilt, Finset.sum_singleton,
          ite_eq_left_iff.mpr fun h ↦ absurd hi h]; omega
      · by_cases hfi : f i = v
        · have hfilt : (G.neighborFinset v).filter (fun u ↦ s(i.1, f i) = s(v, u)) = {i.1} := by
            ext u
            simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton, hfi,
              Sym2.eq_iff, and_true]
            exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨hiv, _⟩ ↦ absurd hiv hi) Eq.symm,
              fun h ↦ by subst h; exact ⟨hfi ▸ (hadj i).symm, Or.inr rfl⟩⟩
          rw [← Finset.sum_filter, hfilt, Finset.sum_singleton,
            ite_eq_left_iff.mpr fun h ↦ absurd hfi h]; omega
        · have hsum0 : ∑ u ∈ G.neighborFinset v, (if s(i.1, f i) = s(v, u) then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim <| by
              have hvmem : v ∈ s(i.1, f i) := by rw [heq]; exact Sym2.mem_mk_left v u
              rw [Sym2.mem_iff] at hvmem
              exact hvmem.elim (fun h ↦ hi h.symm) (fun h ↦ hfi h.symm)
          rw [hsum0]; exact Nat.zero_le _
    have hinj_sum : ∀ g : D → V, Function.Injective g →
        ∑ i : D, (if g i = v then 1 else 0) ≤ 1 := fun g hg ↦ by
      rw [← Finset.card_filter]
      exact Finset.card_le_one.mpr fun a ha b hb ↦
        hg (((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm)
    calc
      ∑ u ∈ G.neighborFinset v, w s(v, u) =
          ∑ i : D, ∑ u ∈ G.neighborFinset v, (if s(i.1, f i) = s(v, u) then 1 else 0) := by
          simp_rw [w, Finset.card_filter]; exact Finset.sum_comm
      _ ≤ ∑ i : D, ((if i.1 = v then 1 else 0) + (if f i = v then 1 else 0)) :=
          Finset.sum_le_sum fun i _ ↦ hinner i
      _ = (∑ i : D, if i.1 = v then 1 else 0) + (∑ i : D, if f i = v then 1 else 0) :=
          Finset.sum_add_distrib
      _ ≤ 1 + 1 := Nat.add_le_add (hinj_sum Subtype.val Subtype.val_injective) (hinj_sum f hf)
      _ = 2 := rfl
  have hsize : G.twoMatchingSize w = #D := by
    rw [twoMatchingSize_def]; simp_rw [w, Finset.card_filter]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl (g := fun _ : D ↦ 1) fun i _ ↦ ?_).trans (by simp)
    simp [G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (hadj i))]
  exact ⟨⟨hw_edge, hw_le, hw_deg⟩, hsize⟩

/-- **Tutte–Berge formula for 2-matchings**: every finite simple graph `G` admits a 2-matching `w`
and an independent set `S` satisfying
`(G.twoMatchingSize w : ℤ) = Fintype.card V - G.contraction S`. -/
theorem exists_twoMatching_tutte_berge (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (w : Sym2 V → ℕ) (S : Finset V), G.IsTwoMatching w ∧ G.IsIndepSet (S : Set V) ∧
      (G.twoMatchingSize w : ℤ) = Fintype.card V - G.contraction S := by
  classical
  obtain ⟨D, T, f, hf, hft, heq, -⟩ :=
    Finset.exists_partialInjective_card_add_card_eq_card_add_card_biUnion
      (fun v ↦ G.neighborFinset v)
  obtain ⟨hw, hsize⟩ := twoMatching_of_partialInjective G f hf hft
  let S : Finset V := T \ T.biUnion fun v ↦ G.neighborFinset v
  have hS : G.IsIndepSet (S : Set V) := G.isIndepSet_sdiff_biUnion T
  have hcon : (#T : ℤ) - #(T.biUnion fun v ↦ G.neighborFinset v) ≤ G.contraction S :=
    G.le_contraction_sdiff_biUnion T
  have hlow : (Fintype.card V : ℤ) - G.contraction S ≤
      (G.twoMatchingSize (fun e ↦ #{i : D | s(i.1, f i) = e}) : ℤ) := by omega
  exact ⟨_, S, hw, hS, le_antisymm (G.twoMatchingSize_le_card_sub_contraction hw hS) hlow⟩

/-- If no independent set `S` is `c`-contracting, then `0 ≤ c` (automatically from `S = ∅`). -/
theorem nonneg_of_forall_not_isContractingWith (G : SimpleGraph V) {c : ℝ}
    (h : ∀ S : Finset V, ¬ G.IsContractingWith c S) : 0 ≤ c :=
  (G.not_isContractingWith_empty_iff).mp (h ∅)

/-- If `G` has no `c`-contracting independent set, then `G` admits a 2-matching of size at least
`Fintype.card V - c`. -/
theorem exists_twoMatching_of_not_isContractingWith (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℝ} (h : ∀ S : Finset V, ¬ G.IsContractingWith c S) :
    ∃ w : Sym2 V → ℕ, G.IsTwoMatching w ∧ (Fintype.card V : ℝ) - c ≤ G.twoMatchingSize w := by
  obtain ⟨w, S, hw, hS, heq⟩ := G.exists_twoMatching_tutte_berge
  have hle : (G.contraction S : ℝ) ≤ c := by
    by_contra hlt; push Not at hlt; exact h S ⟨hS, hlt⟩
  refine ⟨w, hw, ?_⟩
  have heqR : (G.twoMatchingSize w : ℝ) = (Fintype.card V : ℝ) - (G.contraction S : ℝ) := by
    exact_mod_cast heq
  rw [heqR]
  exact sub_le_sub_left hle _

/-- If `G` has no contracting independent set, then `G` admits a 2-matching of size equal to
`Fintype.card V`. -/
theorem exists_twoMatching_card_of_not_isContracting (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ S : Finset V, ¬ G.IsContracting S) :
    ∃ w : Sym2 V → ℕ, G.IsTwoMatching w ∧ G.twoMatchingSize w = Fintype.card V := by
  have h0 : ∀ S : Finset V, ¬ G.IsContractingWith 0 S := fun S hS ↦ h S hS
  obtain ⟨w, hw, hge⟩ := G.exists_twoMatching_of_not_isContractingWith h0
  have hge_nat : Fintype.card V ≤ G.twoMatchingSize w := by
    have hge' : (Fintype.card V : ℝ) ≤ (G.twoMatchingSize w : ℝ) := by simpa using hge
    exact_mod_cast hge'
  exact ⟨w, hw, le_antisymm hw.twoMatchingSize_le_card hge_nat⟩

/-- Every 2-matching `w` of `G` can be realized as a list `L` of oriented edges of length
`G.twoMatchingSize w` in which each vertex appears at most `2` times as an endpoint. -/
theorem IsTwoMatching.exists_edgeCopyList [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℕ} (hw : G.IsTwoMatching w) :
    ∃ L : List (V × V), L.length = G.twoMatchingSize w ∧ (∀ p ∈ L, G.Adj p.1 p.2) ∧
      ∀ v : V, L.countP (fun p ↦ decide (p.1 = v ∨ p.2 = v)) ≤ 2 := by
  let L : List (V × V) := G.edgeFinset.toList.flatMap fun e ↦ List.replicate (w e) (Quot.out e)
  refine ⟨L, ?_, ?_, ?_⟩
  · simp only [L, List.length_flatMap, List.length_replicate]
    rw [Finset.sum_map_toList, twoMatchingSize_def]
  · intro p hp
    simp only [L, List.mem_flatMap, Finset.mem_toList, List.mem_replicate] at hp
    obtain ⟨e, he, -, rfl⟩ := hp
    have hadj : s((Quot.out e).1, (Quot.out e).2) ∈ G.edgeSet := by
      have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
      rw [hq]; exact G.mem_edgeFinset.mp he
    exact hadj
  · intro v
    let q : V × V → Bool := fun p ↦ decide (p.1 = v ∨ p.2 = v)
    have hcount : L.countP q = ∑ e ∈ G.edgeFinset, (if v ∈ e then w e else 0) := by
      simp only [L, List.countP_flatMap, Function.comp_def, List.countP_replicate]
      have hmap : G.edgeFinset.toList.map (fun e ↦ if q (Quot.out e) = true then w e else 0) =
          G.edgeFinset.toList.map (fun e ↦ if v ∈ e then w e else 0) := by
        refine List.map_congr_left fun e _ ↦ ?_
        have hiff : q (Quot.out e) = true ↔ v ∈ e := by
          simp only [q, decide_eq_true_eq]
          conv_rhs => rw [← Quot.out_eq e]
          rw [Sym2.mem_iff]; tauto
        by_cases hv : v ∈ e <;> simp [hv, hiff.mpr, mt hiff.mp]
      rw [hmap, Finset.sum_map_toList]
    rw [hcount, ← Finset.sum_filter, ← G.incidenceFinset_eq_filter]
    have hsum_inc : ∑ e ∈ G.incidenceFinset v, w e = ∑ u ∈ G.neighborFinset v, w s(v, u) := by
      refine Finset.sum_bij (fun e he ↦ Sym2.Mem.other (G.mem_incidenceFinset.mp he).2)
        (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun u hu ↦ ?_) (fun e he ↦ ?_)
      · have he' := G.mem_incidenceFinset.mp he
        exact (G.mem_neighborFinset v _).mpr
          (by rw [← mem_edgeSet, Sym2.other_spec he'.2]; exact he'.1)
      · rw [← Sym2.other_spec (G.mem_incidenceFinset.mp he₁).2,
          ← Sym2.other_spec (G.mem_incidenceFinset.mp he₂).2, heq]
      · have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
        refine ⟨s(v, u), G.mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_left v u⟩, ?_⟩
        have hspec := Sym2.other_spec (Sym2.mem_mk_left v u)
        rw [Sym2.eq_iff] at hspec
        exact hspec.elim And.right fun ⟨hvu, _⟩ ↦ absurd hvu hadj.ne
      · exact congrArg w (Sym2.other_spec (G.mem_incidenceFinset.mp he).2).symm
    rw [hsum_inc]
    exact hw.sum_neighborFinset_le_two v

end TutteBerge

section GeneralizedCycle

variable {V : Type*}

/-- A vertex finset `S : Finset V` is a **generalized cycle** of `G` if `S` is empty, a
singleton, an adjacent pair `{u, v}`, or the vertex support of a simple cycle walk in `G`. -/
def IsGeneralizedCycle (G : SimpleGraph V) (S : Finset V) : Prop :=
  S = ∅ ∨ (∃ v, S = {v}) ∨ (∃ u v, G.Adj u v ∧ (S : Set V) = {u, v}) ∨
    (∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ (S : Set V) = {x | x ∈ c.support})

theorem isGeneralizedCycle_def (G : SimpleGraph V) (S : Finset V) :
    G.IsGeneralizedCycle S =
      (S = ∅ ∨ (∃ v, S = {v}) ∨ (∃ u v, G.Adj u v ∧ (S : Set V) = {u, v}) ∨
        (∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ (S : Set V) = {x | x ∈ c.support})) := rfl

@[simp, grind =]
theorem isGeneralizedCycle_iff [DecidableEq V] {G : SimpleGraph V} {S : Finset V} :
    G.IsGeneralizedCycle S ↔
      S = ∅ ∨ (∃ v, S = {v}) ∨ (∃ u v, G.Adj u v ∧ S = {u, v}) ∨
        (∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.support.toFinset = S) := by
  rw [isGeneralizedCycle_def]
  refine or_congr_right <| or_congr_right <| or_congr ?_ ?_
  · refine exists₂_congr fun u v ↦ and_congr_right fun _ ↦ ?_
    rw [← Finset.coe_inj, Finset.coe_insert, Finset.coe_singleton]
  · refine exists₂_congr fun u c ↦ and_congr_right fun _ ↦ ?_
    rw [eq_comm, ← Finset.coe_inj, List.coe_toFinset]

/-- Monotonicity of `SimpleGraph.IsGeneralizedCycle` under graph inclusion `G ≤ G'`. -/
theorem IsGeneralizedCycle.mono {G G' : SimpleGraph V} {S : Finset V}
    (h : G.IsGeneralizedCycle S) (hGG' : G ≤ G') : G'.IsGeneralizedCycle S := by
  rcases h with rfl | ⟨v, rfl⟩ | ⟨u, v, hadj, hS⟩ | ⟨u, c, hc, hS⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨v, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, v, hGG' hadj, hS⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨u, c.mapLe hGG', hc.mapLe hGG', ?_⟩))
    simpa [Walk.support_map] using hS

/-- Any two vertices in a generalized cycle of `G` are reachable from one another in `G`. -/
theorem IsGeneralizedCycle.reachable {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsGeneralizedCycle S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) : G.Reachable u v := by
  rcases hS with rfl | ⟨w, rfl⟩ | ⟨a, b, hadj, hSet⟩ | ⟨w, c, _, hSet⟩
  · exact absurd hu (Finset.notMem_empty u)
  · rw [Finset.mem_singleton] at hu hv; rw [hu, hv]
  · have hu' : u ∈ ({a, b} : Set V) := hSet ▸ hu
    have hv' : v ∈ ({a, b} : Set V) := hSet ▸ hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact Reachable.rfl
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact Reachable.rfl
  · have hu' : u ∈ ({x | x ∈ c.support} : Set V) := hSet ▸ hu
    have hv' : v ∈ ({x | x ∈ c.support} : Set V) := hSet ▸ hv
    exact Walk.reachable_of_mem_support hu' hv'

/-- Every nonempty generalized cycle of `G` is contained in a single connected component of `G`. -/
theorem IsGeneralizedCycle.subset_component {G : SimpleGraph V} {S : Finset V}
    (hS_ne : S.Nonempty) (hS : G.IsGeneralizedCycle S) :
    ∃ u ∈ S, ∀ v ∈ S, G.Reachable u v :=
  let ⟨u, hu⟩ := hS_ne; ⟨u, hu, fun _ hv ↦ hS.reachable hu hv⟩

/-- If `S` is a generalized cycle of size at least `2` and `I` is an independent set, then
`#(S ∩ I) ≤ #(S \ I)`. -/
theorem IsGeneralizedCycle.card_inter_indepSet_le_of_two_le_card [DecidableEq V]
    {G : SimpleGraph V} {S I : Finset V} (hS : G.IsGeneralizedCycle S)
    (hI : G.IsIndepSet (I : Set V)) (hcard : 2 ≤ #S) : #(S ∩ I) ≤ #(S \ I) := by
  rcases isGeneralizedCycle_iff.mp hS with rfl | ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩ | ⟨u, c, hc, rfl⟩
  · simp at hcard
  · simp at hcard
  · have hne : u ≠ v := G.ne_of_adj hadj
    have hnot : ¬ ({u, v} ⊆ I) := fun hsub ↦
      hI (hsub (Finset.mem_insert_self u {v}))
        (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))) hne hadj
    obtain ⟨w, hwS, hwI⟩ := Finset.not_subset.mp hnot
    have hsdiff_pos : 1 ≤ #({u, v} \ I) := Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwS, hwI⟩⟩
    have hsum : #({u, v} ∩ I) + #({u, v} \ I) = #({u, v} : Finset V) :=
      Finset.card_inter_add_card_sdiff {u, v} I
    have hpair : #({u, v} : Finset V) = 2 := Finset.card_pair hne
    omega
  · let n : ℕ := c.length
    have hn : 3 ≤ n := hc.three_le_length
    have : NeZero n := ⟨by omega⟩
    let g : Fin n → V := fun i ↦ c.getVert i.val
    have hg_inj : Function.Injective g := fun i j hij ↦ Fin.ext
      (hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) hij)
    have hg_mem : ∀ i : Fin n, g i ∈ c.support.toFinset :=
      fun i ↦ List.mem_toFinset.mpr (c.getVert_mem_support i.val)
    have hg_surj : ∀ x ∈ c.support.toFinset, ∃ i : Fin n, g i = x := by
      intro x hx
      obtain ⟨k, hkx, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hx)
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact ⟨⟨k, hlt⟩, hkx⟩
      · exact ⟨⟨0, by omega⟩, by simpa [g] using c.getVert_length.symm.trans hkx⟩
    have hg_adj : ∀ i : Fin n, G.Adj (g i) (g (i + 1)) := by
      intro i
      have h1 : (1 : Fin n).val = 1 :=
        Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 3) hn)
      by_cases hlt : i.val + 1 < n
      · have hval : (i + 1).val = i.val + 1 := by
          change (i.val + (1 : Fin n).val) % n = i.val + 1
          rw [h1, Nat.mod_eq_of_lt hlt]
        simpa [g, hval] using c.adj_getVert_succ i.isLt
      · have hilast : i.val = n - 1 := by omega
        have hzero : (i + 1).val = 0 := by
          change (i.val + (1 : Fin n).val) % n = 0
          rw [h1, show i.val + 1 = n by omega, Nat.mod_self]
        simpa [g, hilast, hzero, Walk.penultimate] using c.adj_penultimate hc.not_nil
    have hcard_p : ∀ (p : V → Prop) [DecidablePred p],
        #(Finset.univ.filter fun i ↦ p (g i)) = #(c.support.toFinset.filter p) := by
      intro p _
      refine Finset.card_bij (fun i _ ↦ g i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨hg_mem i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ hg_inj h) fun x hx ↦ ?_
      obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, rfl⟩ := hg_surj x hxS
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxp⟩, rfl⟩
    let A : Finset (Fin n) := Finset.univ.filter fun i ↦ g i ∈ I
    let B : Finset (Fin n) := Finset.univ.filter fun i ↦ g i ∉ I
    have hA_eq : c.support.toFinset ∩ I = c.support.toFinset.filter (· ∈ I) := by ext; simp
    have hB_eq : c.support.toFinset \ I = c.support.toFinset.filter (· ∉ I) := by ext; simp
    have hshift : A.image (· + 1) ⊆ B := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hgi1 ↦ ?_⟩
      have hadj := hg_adj i
      exact hI (Finset.mem_filter.mp hi).2 hgi1 (G.ne_of_adj hadj) hadj
    rw [hA_eq, hB_eq, ← hcard_p (· ∈ I), ← hcard_p (· ∉ I),
      ← Finset.card_image_of_injective A (add_left_injective 1)]
    exact Finset.card_le_card hshift

/-- For any generalized cycle `S` and independent set `I`, `#(S ∩ I) ≤ max 1 #(S \ I)`. -/
theorem IsGeneralizedCycle.card_inter_indepSet_le [DecidableEq V] {G : SimpleGraph V}
    {S I : Finset V} (hS : G.IsGeneralizedCycle S) (hI : G.IsIndepSet (I : Set V)) :
    #(S ∩ I) ≤ max 1 #(S \ I) := by
  by_cases hcard : 2 ≤ #S
  · exact (hS.card_inter_indepSet_le_of_two_le_card hI hcard).trans (le_max_right _ _)
  · exact ((Finset.card_le_card Finset.inter_subset_left).trans (by omega)).trans (le_max_left _ _)

end GeneralizedCycle

section Witnesses

private theorem not_isContracting_top_fin_three :
    ∀ S : Finset (Fin 3), ¬ (⊤ : SimpleGraph (Fin 3)).IsContracting S := by
  intro S hS
  rw [isContracting_iff_card] at hS
  have hle : #S ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    by_contra hne; exact hS.1 ha hb hne hne
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #S)
  have hS_eq : S = {v} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hv, fun x hx ↦ Finset.card_le_one.mp hle x hx v hv⟩
  subst hS_eq
  have h2 : #((⊤ : SimpleGraph (Fin 3)).externalNeighbors {v}) = 2 := by
    rw [externalNeighbors_singleton]; fin_cases v <;> decide
  omega

private theorem isGeneralizedCycle_univ_cycleGraph (k : ℕ) :
    (cycleGraph (k + 3)).IsGeneralizedCycle Finset.univ := by
  rw [isGeneralizedCycle_iff]
  refine Or.inr (Or.inr (Or.inr ⟨0, cycleGraph.cycle k, cycleGraph.isCycle_cycle, ?_⟩))
  ext v
  exact ⟨fun _ ↦ Finset.mem_univ v,
    fun _ ↦ List.mem_toFinset.mpr (cycleGraph.mem_support_cycle v)⟩

/-- Concrete witness on `Fin 3`: `K₃` admits a 2-matching of size `3` (`Fintype.card (Fin 3)`),
and `Finset.univ` is a generalized cycle of `K₃` whereas it is not a generalized cycle of the
edgeless graph `⊥`. -/
theorem witness_twoMatching_top_fin_three :
    (∃ w : Sym2 (Fin 3) → ℕ, (⊤ : SimpleGraph (Fin 3)).IsTwoMatching w ∧
      (⊤ : SimpleGraph (Fin 3)).twoMatchingSize w = 3) ∧
    (⊤ : SimpleGraph (Fin 3)).IsGeneralizedCycle Finset.univ ∧
    ¬ (⊥ : SimpleGraph (Fin 3)).IsGeneralizedCycle Finset.univ := by
  obtain ⟨w, hw, hcard⟩ :=
    (⊤ : SimpleGraph (Fin 3)).exists_twoMatching_card_of_not_isContracting
      not_isContracting_top_fin_three
  have hcyc : (⊤ : SimpleGraph (Fin 3)).IsGeneralizedCycle Finset.univ := by
    rw [← cycleGraph_three_eq_top]; exact isGeneralizedCycle_univ_cycleGraph 0
  have hbot : ¬ (⊥ : SimpleGraph (Fin 3)).IsGeneralizedCycle Finset.univ := fun h ↦ by
    have hI : (⊥ : SimpleGraph (Fin 3)).IsIndepSet ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) :=
      fun _ _ _ _ _ hadj ↦ hadj
    have hle := h.card_inter_indepSet_le_of_two_le_card hI (by decide); simp at hle
  exact ⟨⟨w, hw, by simpa using hcard⟩, hcyc, hbot⟩

/-- Concrete witness on `Fin 4`: the 4-cycle `cycleGraph 4` has no contracting set, admits a
2-matching of size `4`, and `Finset.univ` is a generalized cycle of `cycleGraph 4`. -/
theorem witness_twoMatching_cycleGraph_four :
    (∀ S : Finset (Fin 4), ¬ (cycleGraph 4).IsContracting S) ∧
    (∃ w : Sym2 (Fin 4) → ℕ, (cycleGraph 4).IsTwoMatching w ∧
      (cycleGraph 4).twoMatchingSize w = 4) ∧
    (cycleGraph 4).IsGeneralizedCycle Finset.univ := by
  have hnoc : ∀ S : Finset (Fin 4), ¬ (cycleGraph 4).IsContracting S := by
    intro S hS
    rw [isContracting_iff_card, externalNeighbors_eq_biUnion_sdiff] at hS
    have hind : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (cycleGraph 4).Adj a b := fun a ha b hb ↦ hS.1 ha hb
    have hlt := hS.2
    revert S; decide
  obtain ⟨w, hw, hcard⟩ := (cycleGraph 4).exists_twoMatching_card_of_not_isContracting hnoc
  exact ⟨hnoc, ⟨w, hw, by simpa using hcard⟩, isGeneralizedCycle_univ_cycleGraph 1⟩

/-- Concrete witness on `Fin 4`: in the star graph `starGraph (0 : Fin 4)` ($K_{1,3}$), the leaf
set `{1, 2, 3}` is contracting with contraction `2` (so it is `1`-contracting and not
`2`-contracting), every 2-matching has size at most `2` (attained at `2`), and `{1, 2, 3}` is not a
generalized cycle. -/
theorem witness_twoMatching_starGraph_four :
    (starGraph (0 : Fin 4)).IsContracting {1, 2, 3} ∧
    (starGraph (0 : Fin 4)).IsContractingWith 1 {1, 2, 3} ∧
    ¬ (starGraph (0 : Fin 4)).IsContractingWith 2 {1, 2, 3} ∧
    (∀ w : Sym2 (Fin 4) → ℕ, (starGraph (0 : Fin 4)).IsTwoMatching w →
      (starGraph (0 : Fin 4)).twoMatchingSize w ≤ 2) ∧
    (∃ w : Sym2 (Fin 4) → ℕ, (starGraph (0 : Fin 4)).IsTwoMatching w ∧
      (starGraph (0 : Fin 4)).twoMatchingSize w = 2) ∧
    ¬ (starGraph (0 : Fin 4)).IsGeneralizedCycle {1, 2, 3} := by
  let G := starGraph (0 : Fin 4)
  let S : Finset (Fin 4) := {1, 2, 3}
  have hS_indep : G.IsIndepSet (S : Set (Fin 4)) := by
    intro a ha b hb _ hadj; fin_cases a <;> fin_cases b <;> simp_all [G, S]
  have hN : G.externalNeighbors S = {0} := by
    rw [G.externalNeighbors_eq_biUnion_sdiff]; decide
  have hcon : G.contraction S = 2 := by rw [contraction_def, hN]; decide
  have hc0 : G.IsContracting S := isContracting_iff.mpr ⟨hS_indep, by omega⟩
  have hc1 : G.IsContractingWith 1 S := isContractingWith_iff.mpr
    ⟨hS_indep, by rw [hcon]; exact_mod_cast (by decide : (1 : ℤ) < 2)⟩
  have hnc2 : ¬ G.IsContractingWith 2 S := fun h ↦
    absurd (by exact_mod_cast hcon ▸ h.lt_contraction : (2 : ℤ) < 2) (lt_irrefl 2)
  have hle2 : ∀ w : Sym2 (Fin 4) → ℕ, G.IsTwoMatching w → G.twoMatchingSize w ≤ 2 := fun w hw ↦ by
    have hbound := G.twoMatchingSize_le_card_sub_contraction hw hS_indep
    rw [hcon, Fintype.card_fin] at hbound; omega
  let w2 : Sym2 (Fin 4) → ℕ := fun e ↦ if e = s(0, 1) then 2 else 0
  have hw2 : G.IsTwoMatching w2 := ⟨fun e he ↦ by simp [w2, show e ≠ s(0, 1) from
    fun h ↦ he (h ▸ by simp [G])], fun e ↦ by simp only [w2]; split_ifs <;> omega,
    fun v ↦ by fin_cases v <;> decide⟩
  have hnot_gc : ¬ G.IsGeneralizedCycle S := fun h ↦ by
    have hle := h.card_inter_indepSet_le_of_two_le_card hS_indep (by decide); simp [S] at hle
  exact ⟨hc0, hc1, hnc2, hle2, ⟨w2, hw2, by decide⟩, hnot_gc⟩

end Witnesses

end SimpleGraph
