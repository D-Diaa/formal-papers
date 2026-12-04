module

public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import TauCeti.Combinatorics.Graph.Regular
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import TauCeti.Combinatorics.Graph.Matching.Regular
import TauCeti.Combinatorics.Graph.Orientation.Hakimi

/-!
# Petersen's 2-Factor Decomposition Theorem for Regular Multigraphs

This module formalizes $2$-factors (`Graph.IsTwoFactor`) and $2$-factorizations
(`Graph.IsTwoFactorization`) for multigraphs `G : Graph α β`, union and restriction degree
identities for edge-disjoint $2$-factor families, and Petersen's 1891 $2$-factor decomposition
theorem (`Graph.exists_isTwoFactorization_of_isRegularOfDegree_two_mul`): every finite loopless
$(2d)$-regular multigraph decomposes into $d$ edge-disjoint $2$-factors, proved under standard
Lean axioms via Hakimi's prescribed-indegree orientation theorem and Kőnig's bipartite perfect
matching decomposition.

## Main declarations

- `Graph.IsTwoFactor`, `Graph.isTwoFactor_def`, `Graph.isTwoFactor_iff`: spanning $2$-regular
  subgraphs of a multigraph, with projection lemmas (`Graph.IsTwoFactor.isSpanningSubgraph`,
  `Graph.IsTwoFactor.le`, `Graph.IsTwoFactor.vertexSet_eq`,
  `Graph.IsTwoFactor.edgeSet_subset`, `Graph.IsTwoFactor.isRegularOfDegree`,
  `Graph.IsTwoFactor.loopless`).
- `Graph.IsTwoFactorization`, `Graph.isTwoFactorization_def`, `Graph.isTwoFactorization_iff`:
  edge-disjoint families of $2$-factors whose edge sets partition `E(G)`, with projection and
  restriction API (`Graph.IsTwoFactorization.edgeSet_restrict_biUnion`,
  `Graph.IsTwoFactorization.isRegularOfDegree_restrict_biUnion`,
  `Graph.isRegularOfDegree_two_mul_of_isTwoFactorization`).
- `Graph.exists_isTwoFactorization_of_isRegularOfDegree_two_mul`: Petersen's 1891 theorem for
  finite loopless $(2d)$-regular multigraphs.
- Base-case and sharpness witnesses: `Graph.exists_isTwoFactorization_zero`,
  `Graph.exists_isTwoFactorization_banana_two_edges`,
  `Graph.exists_isTwoFactorization_banana_four_edges`,
  `Graph.exists_isTwoFactorization_ofSimpleGraph_top_fin_three`, and
  `Graph.not_exists_isTwoFactorization_ofSimpleGraph_top_fin_four`.
-/

public section

open Finset Function

universe u v

namespace Graph

section TwoFactor

variable {α : Type u} {β : Type v}

/-- A spanning subgraph `H` of a multigraph `G` is a **`2`-factor** of `G` when `H ≤s G` and
every actual vertex has degree `2` in `H`. -/
def IsTwoFactor (G H : Graph α β) : Prop :=
  H ≤s G ∧ H.IsRegularOfDegree 2

/-- Definitional expansion of `Graph.IsTwoFactor`. -/
theorem isTwoFactor_def (G H : Graph α β) :
    G.IsTwoFactor H = (H ≤s G ∧ H.IsRegularOfDegree 2) := by
  unfold IsTwoFactor
  rfl

/-- Characterization of `Graph.IsTwoFactor`. -/
@[simp, grind =]
theorem isTwoFactor_iff {G H : Graph α β} :
    G.IsTwoFactor H ↔ H ≤s G ∧ H.IsRegularOfDegree 2 := by
  unfold IsTwoFactor
  exact Iff.rfl

/-- A `2`-factor of `G` is a spanning subgraph of `G`. -/
theorem IsTwoFactor.isSpanningSubgraph {G H : Graph α β} (h : G.IsTwoFactor H) : H ≤s G :=
  h.1

/-- A `2`-factor of `G` is a subgraph of `G`. -/
theorem IsTwoFactor.le {G H : Graph α β} (h : G.IsTwoFactor H) : H ≤ G :=
  h.isSpanningSubgraph.le

/-- A `2`-factor of `G` has the same actual vertex set as `G`. -/
theorem IsTwoFactor.vertexSet_eq {G H : Graph α β} (h : G.IsTwoFactor H) : V(H) = V(G) :=
  h.isSpanningSubgraph.vertexSet_eq

/-- Every actual edge of a `2`-factor of `G` is an actual edge of `G`. -/
theorem IsTwoFactor.edgeSet_subset {G H : Graph α β} (h : G.IsTwoFactor H) : E(H) ⊆ E(G) :=
  h.le.edgeSet_mono

/-- Every `2`-factor is `2`-regular. -/
theorem IsTwoFactor.isRegularOfDegree {G H : Graph α β} (h : G.IsTwoFactor H) :
    H.IsRegularOfDegree 2 :=
  h.2

/-- Every `2`-factor of a loopless multigraph is loopless. -/
theorem IsTwoFactor.loopless {G H : Graph α β} [G.Loopless] (h : G.IsTwoFactor H) :
    H.Loopless :=
  Loopless.anti h.le

end TwoFactor

section TwoFactorization

variable {α : Type u} {β : Type v}

/-- A family `F : ι → Graph α β` is a **`2`-factorization** of `G` when each `F i` is a
`2`-factor of `G`, distinct members have disjoint edge sets, and their edge sets cover `E(G)`. -/
def IsTwoFactorization (G : Graph α β) {ι : Type*} (F : ι → Graph α β) : Prop :=
  (∀ i, G.IsTwoFactor (F i)) ∧ Pairwise (Disjoint on (fun i ↦ E(F i))) ∧
    ⋃ i, E(F i) = E(G)

/-- Definitional expansion of `Graph.IsTwoFactorization`. -/
theorem isTwoFactorization_def (G : Graph α β) {ι : Type*} (F : ι → Graph α β) :
    G.IsTwoFactorization F =
      ((∀ i, G.IsTwoFactor (F i)) ∧ Pairwise (Disjoint on (fun i ↦ E(F i))) ∧
        ⋃ i, E(F i) = E(G)) := by
  unfold IsTwoFactorization
  rfl

/-- Characterization of `Graph.IsTwoFactorization`. -/
@[simp, grind =]
theorem isTwoFactorization_iff {G : Graph α β} {ι : Type*} {F : ι → Graph α β} :
    G.IsTwoFactorization F ↔
      (∀ i, G.IsTwoFactor (F i)) ∧ Pairwise (Disjoint on (fun i ↦ E(F i))) ∧
        ⋃ i, E(F i) = E(G) := by
  unfold IsTwoFactorization
  exact Iff.rfl

/-- Each component `F i` in a `2`-factorization is a `2`-factor of `G`. -/
theorem IsTwoFactorization.isTwoFactor {G : Graph α β} {ι : Type*} {F : ι → Graph α β}
    (hF : G.IsTwoFactorization F) (i : ι) : G.IsTwoFactor (F i) :=
  hF.1 i

/-- Distinct factors in a `2`-factorization have disjoint actual edge sets. -/
theorem IsTwoFactorization.pairwise_disjoint_edgeSet {G : Graph α β} {ι : Type*}
    {F : ι → Graph α β} (hF : G.IsTwoFactorization F) :
    Pairwise (Disjoint on (fun i ↦ E(F i))) :=
  hF.2.1

/-- The union of the edge sets of a `2`-factorization equals `E(G)`. -/
theorem IsTwoFactorization.iUnion_edgeSet {G : Graph α β} {ι : Type*} {F : ι → Graph α β}
    (hF : G.IsTwoFactorization F) : ⋃ i, E(F i) = E(G) :=
  hF.2.2

/-- Every factor's actual edge set is contained in `E(G)`. -/
theorem IsTwoFactorization.edgeSet_subset {G : Graph α β} {ι : Type*} {F : ι → Graph α β}
    (hF : G.IsTwoFactorization F) (i : ι) : E(F i) ⊆ E(G) :=
  (hF.isTwoFactor i).edgeSet_subset

/-- Every actual edge of `G` belongs to some factor in a `2`-factorization. -/
theorem IsTwoFactorization.exists_mem_edgeSet {G : Graph α β} {ι : Type*}
    {F : ι → Graph α β} (hF : G.IsTwoFactorization F) {e : β} (he : e ∈ E(G)) :
    ∃ i : ι, e ∈ E(F i) :=
  Set.mem_iUnion.mp (by rw [hF.iUnion_edgeSet]; exact he)

/-- The edge set of `G` restricted to a finite subfamily `s` of a `2`-factorization is precisely
the union of those factors' edge sets. -/
theorem IsTwoFactorization.edgeSet_restrict_biUnion {G : Graph α β} {ι : Type*}
    {F : ι → Graph α β} (hF : G.IsTwoFactorization F) (s : Finset ι) :
    E(G.restrict (⋃ i ∈ s, E(F i))) = ⋃ i ∈ s, E(F i) := by
  rw [edgeSet_restrict, Set.inter_eq_right]
  exact Set.iUnion₂_subset fun i _ ↦ hF.edgeSet_subset i

/-- Restricting `G` to `s.card` factors of a `2`-factorization produces a `(2 * s.card)`-regular
multigraph. -/
theorem IsTwoFactorization.isRegularOfDegree_restrict_biUnion {G : Graph α β} {ι : Type*}
    {F : ι → Graph α β} (hF : G.IsTwoFactorization F) (s : Finset ι) :
    (G.restrict (⋃ i ∈ s, E(F i))).IsRegularOfDegree (2 * s.card) := by
  rw [isRegularOfDegree_def]
  intro x hx
  change x ∈ V(G) at hx
  have hset : (G.restrict (⋃ i ∈ s, E(F i))).incidenceSet x =
      ⋃ i ∈ s, (F i).incidenceSet x := by
    ext e
    simp only [mem_incidenceSet, restrict_inc, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨hex, i, his, hei⟩ ↦
        ⟨i, his, ((hF.isTwoFactor i).le.inc_congr hei).2 hex⟩,
      fun ⟨i, his, hex⟩ ↦ ⟨hex.mono (hF.isTwoFactor i).le, i, his, hex.edge_mem⟩⟩
  rw [hset]
  clear hset
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha := isRegularOfDegree_def.mp (hF.isTwoFactor a).isRegularOfDegree
      x ((hF.isTwoFactor a).vertexSet_eq ▸ hx)
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem has, Set.encard_union_eq,
      ih, ha]
    · rw [← Nat.cast_add]
      congr 1
      omega
    · rw [Set.disjoint_iUnion₂_right]
      intro i his
      refine (hF.pairwise_disjoint_edgeSet (ne_of_mem_of_not_mem his has).symm).mono ?_ ?_
      · exact (F a).incidenceSet_subset_edgeSet x
      · exact (F i).incidenceSet_subset_edgeSet x

/-- A multigraph admitting a `2`-factorization indexed by a finite type `ι` is
`(2 * Fintype.card ι)`-regular. -/
theorem isRegularOfDegree_two_mul_of_isTwoFactorization {G : Graph α β} {ι : Type*}
    [Fintype ι] {F : ι → Graph α β} (hF : G.IsTwoFactorization F) :
    G.IsRegularOfDegree (2 * Fintype.card ι) := by
  have hreg := hF.isRegularOfDegree_restrict_biUnion Finset.univ
  have hres : G.restrict (⋃ i ∈ (Finset.univ : Finset ι), E(F i)) = G := by
    simp only [Finset.mem_univ, Set.iUnion_true, hF.iUnion_edgeSet, restrict_self]
  rw [hres, Finset.card_univ] at hreg
  exact hreg

end TwoFactorization

section Petersen

variable {α : Type u} {β : Type v}

private theorem finite_edgeSet_of_isRegularOfDegree {G : Graph α β} {k : ℕ}
    [Finite V(G)] (hk : G.IsRegularOfDegree k) : Finite E(G) := by
  have hV : V(G).Finite := Set.finite_coe_iff.mp inferInstance
  have hinc : ∀ x ∈ V(G), (G.incidenceSet x).Finite :=
    fun x hx ↦ Set.finite_of_encard_eq_coe (isRegularOfDegree_def.mp hk x hx)
  have hE : E(G) = ⋃ x ∈ V(G), G.incidenceSet x := by
    ext e
    simp only [Set.mem_iUnion, mem_incidenceSet, exists_prop]
    refine ⟨fun he ↦ ?_, fun ⟨_, _, hex⟩ ↦ hex.edge_mem⟩
    obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ⟨x, hxy.left_mem, hxy.inc_left⟩
  exact (hE ▸ hV.biUnion hinc).to_subtype

private theorem card_filter_inc_eq_two_of_mem_internalEdges {G : Graph α β}
    [G.Loopless] [Fintype E(G)] [∀ e x, Decidable (G.Inc e x)]
    (S : Finset V(G)) {e : E(G)} (he : e ∈ G.internalEdges S) :
    #{x ∈ S | G.Inc e.1 x.1} = 2 := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := G.mem_internalEdges.1 he
  have hne : x ≠ y := fun h ↦ hxy.ne (congrArg Subtype.val h)
  have hfilt : {z ∈ S | G.Inc e.1 z.1} = {x, y} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hz⟩ ↦ ?_, ?_⟩
    · rcases hz.eq_or_eq_of_isLink hxy with hzx | hzy
      · exact Or.inl (Subtype.ext hzx)
      · exact Or.inr (Subtype.ext hzy)
    · rintro (rfl | rfl)
      · exact ⟨hx, hxy.inc_left⟩
      · exact ⟨hy, hxy.inc_right⟩
  rw [hfilt, Finset.card_pair hne]

private theorem two_mul_card_internalEdges_le_sum_incidenceCount {G : Graph α β}
    [G.Loopless] [Fintype E(G)] (S : Finset V(G)) :
    2 * #(G.internalEdges S) ≤ ∑ x ∈ S, G.incidenceCount x.1 := by
  classical
  calc
    2 * #(G.internalEdges S)
      = ∑ _ ∈ G.internalEdges S, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ e ∈ G.internalEdges S, #{x ∈ S | G.Inc e.1 x.1} :=
        Finset.sum_congr rfl fun e he ↦
          (card_filter_inc_eq_two_of_mem_internalEdges S he).symm
    _ ≤ ∑ e : E(G), #{x ∈ S | G.Inc e.1 x.1} :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ x ∈ S, G.incidenceCount x.1 := by
        have h := G.sum_sum_incidentEdges_eq_sum_sum_filter_inc S (fun _ ↦ (1 : ℕ))
        simpa only [Finset.sum_const, smul_eq_mul, mul_one,
          G.card_incidentEdges_singleton] using h.symm

private theorem two_mul_card_edgeSet_eq_sum_incidenceCount {G : Graph α β}
    [G.Loopless] [Fintype V(G)] [Fintype E(G)] :
    2 * Fintype.card E(G) = ∑ x : V(G), G.incidenceCount x.1 := by
  classical
  have h := G.sum_sum_incidentEdges_eq_sum_sum_filter_inc Finset.univ (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, G.card_incidentEdges_singleton] at h
  rw [h]
  have heq : ∀ e : E(G), #{x ∈ (Finset.univ : Finset V(G)) | G.Inc e.1 x.1} = 2 := fun e ↦
    card_filter_inc_eq_two_of_mem_internalEdges Finset.univ
      (G.internalEdges_univ ▸ Finset.mem_univ e)
  simp_rw [heq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem indegree_add_outdegree_eq_incidenceCount {G : Graph α β}
    [G.Loopless] [Fintype E(G)] (o : Orientation G) (x : V(G)) :
    o.indegree x + o.outdegree x = G.incidenceCount x.1 := by
  classical
  rw [o.indegree_def, o.outdegree_def, ← G.card_incidentEdges_singleton x]
  have hdisj : Disjoint (Finset.univ.filter fun e : E(G) ↦ o.head e = x)
      (Finset.univ.filter fun e : E(G) ↦ o.tail e = x) := by
    rw [Finset.disjoint_left]
    intro e hhead htail
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hhead htail
    have hlink := o.isLink e
    rw [congrArg Subtype.val htail, congrArg Subtype.val hhead, isLink_self_iff] at hlink
    exact not_isLoopAt G e.1 x.1 hlink
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    G.mem_incidentEdges, Finset.mem_singleton, exists_eq_left]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    · exact o.head_inc e
    · exact o.tail_inc e
  · intro hex
    rcases hex.eq_or_eq_of_isLink (o.isLink e) with h | h
    · exact Or.inr (Subtype.ext h.symm)
    · exact Or.inl (Subtype.ext h.symm)

private def splitBipartite {G : Graph α β} (o : Orientation G) :
    Graph (V(G) ⊕ V(G)) E(G) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (u = .inl (o.tail e) ∧ v = .inr (o.head e)) ∨
      (u = .inr (o.head e) ∧ v = .inl (o.tail e))
  isLink_symm e _ := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨.inl (o.tail e), .inr (o.head e), Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private theorem splitBipartite_inc_inl {G : Graph α β} (o : Orientation G)
    (e : E(G)) (x : V(G)) :
    (splitBipartite o).Inc e (.inl x) ↔ o.tail e = x := by
  refine ⟨fun ⟨w, h⟩ ↦ ?_, fun h ↦ ⟨.inr (o.head e), Or.inl ⟨congrArg Sum.inl h.symm, rfl⟩⟩⟩
  rcases h with ⟨hx, -⟩ | ⟨hx, -⟩
  · exact (Sum.inl_injective hx).symm
  · exact (Sum.inl_ne_inr hx).elim

private theorem splitBipartite_inc_inr {G : Graph α β} (o : Orientation G)
    (e : E(G)) (x : V(G)) :
    (splitBipartite o).Inc e (.inr x) ↔ o.head e = x := by
  refine ⟨fun ⟨w, h⟩ ↦ ?_, fun h ↦ ⟨.inl (o.tail e), Or.inr ⟨congrArg Sum.inr h.symm, rfl⟩⟩⟩
  rcases h with ⟨hx, -⟩ | ⟨hx, -⟩
  · exact (Sum.inr_ne_inl hx).elim
  · exact (Sum.inr_injective hx).symm

private def splitLeft {G : Graph α β} [Fintype V(G)] (o : Orientation G) :
    Finset V(splitBipartite o) :=
  Finset.univ.map ⟨fun x : V(G) ↦ ⟨.inl x, Set.mem_univ _⟩,
    fun _ _ h ↦ Sum.inl_injective (congrArg Subtype.val h)⟩

private def splitRight {G : Graph α β} [Fintype V(G)] (o : Orientation G) :
    Finset V(splitBipartite o) :=
  Finset.univ.map ⟨fun x : V(G) ↦ ⟨.inr x, Set.mem_univ _⟩,
    fun _ _ h ↦ Sum.inr_injective (congrArg Subtype.val h)⟩

private theorem mem_splitLeft_iff {G : Graph α β} [Fintype V(G)] (o : Orientation G)
    {z : V(splitBipartite o)} : z ∈ splitLeft o ↔ ∃ x : V(G), z.1 = .inl x := by
  simp only [splitLeft, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx |>.symm⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx.symm⟩⟩

private theorem mem_splitRight_iff {G : Graph α β} [Fintype V(G)] (o : Orientation G)
    {z : V(splitBipartite o)} : z ∈ splitRight o ↔ ∃ x : V(G), z.1 = .inr x := by
  simp only [splitRight, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx |>.symm⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx.symm⟩⟩

private theorem isBipartition_splitBipartite {G : Graph α β} [Fintype V(G)]
    (o : Orientation G) :
    (splitBipartite o).IsBipartition (splitLeft o) (splitRight o) where
  disjoint := Finset.disjoint_left.2 fun z hzL hzR ↦ by
    obtain ⟨x, hx⟩ := (mem_splitLeft_iff o).1 hzL
    obtain ⟨y, hy⟩ := (mem_splitRight_iff o).1 hzR
    exact Sum.inl_ne_inr (hx.symm.trans hy)
  mem_or_mem z := by
    rw [mem_splitLeft_iff, mem_splitRight_iff]
    rcases z with ⟨x | x, _⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  isLink {e u v} huv := by
    rw [mem_splitLeft_iff, mem_splitRight_iff, mem_splitLeft_iff, mem_splitRight_iff]
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨⟨o.tail e, hu⟩, ⟨o.head e, hv⟩⟩
    · exact Or.inr ⟨⟨o.head e, hu⟩, ⟨o.tail e, hv⟩⟩

private theorem isRegularOfDegree_splitBipartite {G : Graph α β} [Fintype E(G)]
    (o : Orientation G) {d : ℕ} (hin : ∀ x, o.indegree x = d)
    (hout : ∀ x, o.outdegree x = d) :
    (splitBipartite o).IsRegularOfDegree d := by
  classical
  rw [isRegularOfDegree_def]
  intro z _
  rcases z with x | x
  · have hset : (splitBipartite o).incidenceSet (.inl x) =
        ((Finset.univ.filter fun e : E(G) ↦ o.tail e = x : Finset E(G)) : Set E(G)) := by
      ext e
      simp [splitBipartite_inc_inl]
    rw [hset, Set.encard_coe_eq_coe_finsetCard, ← o.outdegree_def, hout x]
  · have hset : (splitBipartite o).incidenceSet (.inr x) =
        ((Finset.univ.filter fun e : E(G) ↦ o.head e = x : Finset E(G)) : Set E(G)) := by
      ext e
      simp [splitBipartite_inc_inr]
    rw [hset, Set.encard_coe_eq_coe_finsetCard, ← o.indegree_def, hin x]

/-- **Petersen's 2-factor decomposition theorem (1891).** Every finite loopless
`(2 * d)`-regular multigraph admits a `2`-factorization into `d` edge-disjoint `2`-factors. -/
theorem exists_isTwoFactorization_of_isRegularOfDegree_two_mul {G : Graph α β} {d : ℕ}
    [Finite V(G)] (hloop : G.Loopless) (hd : G.IsRegularOfDegree (2 * d)) :
    ∃ F : Fin d → Graph α β, G.IsTwoFactorization F := by
  classical
  have := Fintype.ofFinite V(G)
  have := finite_edgeSet_of_isRegularOfDegree hd
  have := Fintype.ofFinite E(G)
  have hsum_eq : ∑ _x : V(G), d = Fintype.card E(G) := by
    have h1 := two_mul_card_edgeSet_eq_sum_incidenceCount (G := G)
    have h2 : ∑ x : V(G), G.incidenceCount x.1 = ∑ _x : V(G), (2 * d) :=
      Finset.sum_congr rfl fun x _ ↦ hd.incidenceCount_eq x.2
    rw [h2, ← Finset.mul_sum] at h1
    omega
  have hinternal_le : ∀ S : Finset V(G), #(G.internalEdges S) ≤ ∑ _x ∈ S, d := by
    intro S
    have h1 := two_mul_card_internalEdges_le_sum_incidenceCount (G := G) S
    have h2 : ∑ x ∈ S, G.incidenceCount x.1 = ∑ _x ∈ S, (2 * d) :=
      Finset.sum_congr rfl fun x _ ↦ hd.incidenceCount_eq x.2
    rw [h2, ← Finset.mul_sum] at h1
    omega
  obtain ⟨o, ho_in⟩ := (G.exists_orientation_indegree_eq_iff (fun _ ↦ d)).2
    ⟨hsum_eq, hinternal_le⟩
  have ho_out : ∀ x : V(G), o.outdegree x = d := by
    intro x
    have hsum := indegree_add_outdegree_eq_incidenceCount o x
    rw [ho_in x, hd.incidenceCount_eq x.2] at hsum
    omega
  let B : Graph (V(G) ⊕ V(G)) E(G) := splitBipartite o
  have hbip : B.IsBipartition (splitLeft o) (splitRight o) :=
    isBipartition_splitBipartite o
  have hBreg : B.IsRegularOfDegree d := isRegularOfDegree_splitBipartite o ho_in ho_out
  have hEBfin : Finite E(B) := by
    change Finite (Set.univ : Set E(G))
    infer_instance
  obtain ⟨M, hM, hdisj, hunion⟩ := hbip.exists_perfectMatching_decomposition hBreg
  let S : Fin d → Set β := fun i ↦
    {e : β | ∃ he : e ∈ E(G), (⟨⟨e, he⟩, Set.mem_univ _⟩ : E(B)) ∈ M i}
  refine ⟨fun i ↦ G.restrict (S i), ?_⟩
  rw [isTwoFactorization_iff]
  refine ⟨fun i ↦ ⟨⟨restrict_le, rfl⟩, ?_⟩, ?_, ?_⟩
  · rw [isRegularOfDegree_def]
    intro x hx
    change x ∈ V(G) at hx
    let x' : V(G) := ⟨x, hx⟩
    obtain ⟨e₁, ⟨he₁M, he₁inc⟩, he₁uniq⟩ :=
      (hM i).existsUnique_inc ⟨.inl x', Set.mem_univ _⟩
    obtain ⟨e₂, ⟨he₂M, he₂inc⟩, he₂uniq⟩ :=
      (hM i).existsUnique_inc ⟨.inr x', Set.mem_univ _⟩
    have he_ne : e₁.1.1 ≠ e₂.1.1 := by
      intro hval
      have he_eq : e₁ = e₂ := Subtype.ext (Subtype.ext hval)
      have htail : o.tail e₁.1 = x' := (splitBipartite_inc_inl o e₁.1 x').1 he₁inc
      have hhead : o.head e₁.1 = x' := (splitBipartite_inc_inr o e₁.1 x').1 (he_eq ▸ he₂inc)
      have hlink := o.isLink e₁.1
      rw [congrArg Subtype.val htail, congrArg Subtype.val hhead, isLink_self_iff] at hlink
      exact hloop.not_isLoopAt e₁.1.1 x hlink
    have hset : (G.restrict (S i)).incidenceSet x = {e₁.1.1, e₂.1.1} := by
      ext e
      simp only [mem_incidenceSet, restrict_inc, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨hex, heG, heM⟩
        let eB : E(B) := ⟨⟨e, heG⟩, Set.mem_univ _⟩
        rcases hex.eq_or_eq_of_isLink (o.isLink ⟨e, heG⟩) with htail | hhead
        · have hinc : B.Inc eB (.inl x') :=
            (splitBipartite_inc_inl o ⟨e, heG⟩ x').2 (Subtype.ext htail.symm)
          exact Or.inl (congrArg (fun z : E(B) ↦ z.1.1) (he₁uniq eB ⟨heM, hinc⟩))
        · have hinc : B.Inc eB (.inr x') :=
            (splitBipartite_inc_inr o ⟨e, heG⟩ x').2 (Subtype.ext hhead.symm)
          exact Or.inr (congrArg (fun z : E(B) ↦ z.1.1) (he₂uniq eB ⟨heM, hinc⟩))
      · rintro (rfl | rfl)
        · have ht : (o.tail e₁.1).1 = x :=
            congrArg Subtype.val ((splitBipartite_inc_inl o e₁.1 x').1 he₁inc)
          exact ⟨ht ▸ o.tail_inc e₁.1, e₁.1.2, he₁M⟩
        · have hh : (o.head e₂.1).1 = x :=
            congrArg Subtype.val ((splitBipartite_inc_inr o e₂.1 x').1 he₂inc)
          exact ⟨hh ▸ o.head_inc e₂.1, e₂.1.2, he₂M⟩
    rw [hset, Set.encard_pair he_ne]
    rfl
  · intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro e hei hej
    simp only [edgeSet_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq, S] at hei hej
    obtain ⟨_, _, hMi⟩ := hei
    obtain ⟨_, _, hMj⟩ := hej
    exact (Set.disjoint_left.1 (hdisj hij) hMi) hMj
  · ext e
    simp only [Set.mem_iUnion, edgeSet_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq, S]
    refine ⟨fun ⟨_, heG, _⟩ ↦ heG, fun heG ↦ ?_⟩
    have hun : (⟨⟨e, heG⟩, Set.mem_univ _⟩ : E(B)) ∈ ⋃ i, M i := hunion ▸ Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hun
    exact ⟨i, heG, heG, hi⟩

end Petersen

section Witnesses

variable {α : Type u} {β : Type v}

/-- Base case `d = 0`: every `0`-regular multigraph admits the empty `2`-factorization. -/
theorem exists_isTwoFactorization_zero (G : Graph α β) (h0 : G.IsRegularOfDegree 0) :
    ∃ F : Fin 0 → Graph α β, G.IsTwoFactorization F := by
  refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
  rw [Set.iUnion_of_empty, eq_comm, Set.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  have hinc : G.incidenceSet x = ∅ :=
    Set.encard_eq_zero.mp (isRegularOfDegree_def.mp h0 x hxy.left_mem)
  exact (Set.eq_empty_iff_forall_notMem.mp hinc e) hxy.inc_left

/-- Concrete parallel-edge multigraph witness: the `2`-edge dipole on `Fin 2` admits a
`2`-factorization into `1` factor. -/
theorem exists_isTwoFactorization_banana_two_edges :
    ∃ F : Fin 1 → Graph (Fin 2) ℕ,
      (Graph.banana (0 : Fin 2) 1 {0, 1}).IsTwoFactorization F := by
  have hloop : (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set ℕ)).Loopless :=
    ⟨fun e x hx ↦ by simp at hx⟩
  have hreg : (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set ℕ)).IsRegularOfDegree (2 * 1) := by
    rw [isRegularOfDegree_def]
    intro x hx
    simp only [vertexSet_banana, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [incidenceSet_banana_left, Set.encard_pair (by decide)]
      rfl
    · rw [banana_comm, incidenceSet_banana_left, Set.encard_pair (by decide)]
      rfl
  exact exists_isTwoFactorization_of_isRegularOfDegree_two_mul hloop hreg

/-- Concrete `4`-regular parallel-edge multigraph witness: the `4`-edge dipole on `Fin 2`
decomposes into `2` edge-disjoint `2`-factors. -/
theorem exists_isTwoFactorization_banana_four_edges :
    ∃ F : Fin 2 → Graph (Fin 2) ℕ,
      (Graph.banana (0 : Fin 2) 1 {0, 1, 2, 3}).IsTwoFactorization F := by
  have hloop : (Graph.banana (0 : Fin 2) 1 ({0, 1, 2, 3} : Set ℕ)).Loopless :=
    ⟨fun e x hx ↦ by simp at hx⟩
  have hcard : ({0, 1, 2, 3} : Set ℕ).encard = 4 := by
    have hs : ({0, 1, 2, 3} : Set ℕ) = (({0, 1, 2, 3} : Finset ℕ) : Set ℕ) := by
      simp [Finset.coe_insert, Finset.coe_singleton]
    rw [hs, Set.encard_coe_eq_coe_finsetCard]
    decide
  have hreg : (Graph.banana (0 : Fin 2) 1 ({0, 1, 2, 3} : Set ℕ)).IsRegularOfDegree (2 * 2) := by
    rw [isRegularOfDegree_def]
    intro x hx
    simp only [vertexSet_banana, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [incidenceSet_banana_left, hcard]
      rfl
    · rw [banana_comm, incidenceSet_banana_left, hcard]
      rfl
  exact exists_isTwoFactorization_of_isRegularOfDegree_two_mul hloop hreg

/-- Concrete simple-graph witness: the triangle `K₃` admits a `2`-factorization into `1`
factor. -/
theorem exists_isTwoFactorization_ofSimpleGraph_top_fin_three :
    ∃ F : Fin 1 → Graph (Fin 3) (Sym2 (Fin 3)),
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsTwoFactorization F := by
  have hreg : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsRegularOfDegree (2 * 1) := by
    rw [isRegularOfDegree_ofSimpleGraph_iff]
    simpa using SimpleGraph.IsRegularOfDegree.top (V := Fin 3)
  exact exists_isTwoFactorization_of_isRegularOfDegree_two_mul inferInstance hreg

/-- Sharpness witness: the odd-regular complete graph `K₄` admits no `2`-factorization. -/
theorem not_exists_isTwoFactorization_ofSimpleGraph_top_fin_four :
    ¬ ∃ (d : ℕ) (F : Fin d → Graph (Fin 4) (Sym2 (Fin 4))),
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).IsTwoFactorization F := by
  rintro ⟨d, F, hF⟩
  have h2d := isRegularOfDegree_two_mul_of_isTwoFactorization hF
  rw [Fintype.card_fin] at h2d
  have h3 : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).IsRegularOfDegree 3 := by
    rw [isRegularOfDegree_ofSimpleGraph_iff]
    simpa using SimpleGraph.IsRegularOfDegree.top (V := Fin 4)
  have h0 : (0 : Fin 4) ∈ V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) := Set.mem_univ _
  have hc : ((2 * d : ℕ) : ℕ∞) = (3 : ℕ∞) :=
    (isRegularOfDegree_def.mp h2d 0 h0).symm.trans (isRegularOfDegree_def.mp h3 0 h0)
  have hd : 2 * d = 3 := Nat.cast_injective hc
  omega

end Witnesses

end Graph
