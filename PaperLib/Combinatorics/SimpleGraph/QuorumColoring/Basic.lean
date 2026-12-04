module

public import PaperLib.Combinatorics.Domination.Product

/-!
# Quorum Vertices, Quorum Classes, and Quorum Colorings

Reusable foundations under standard Lean axioms for quorum vertices, quorum classes (defensive
alliances), quorum colorings (partitions of a graph's vertex set into quorum classes), and the
quorum coloring number $\psi_q(G)$ on canonical Mathlib `SimpleGraph` carriers.

## Main definitions

- **Quorum vertices & quorum classes**: `PaperLib.SimpleGraph.IsQuorumVertex`,
  `PaperLib.SimpleGraph.IsQuorumClass`.
- **Quorum colorings**: `PaperLib.SimpleGraph.QuorumColoring`,
  `PaperLib.SimpleGraph.QuorumColoring.classOf`, `PaperLib.SimpleGraph.QuorumColoring.card`,
  `PaperLib.SimpleGraph.QuorumColoring.empty`, `PaperLib.SimpleGraph.QuorumColoring.trivial`,
  `PaperLib.SimpleGraph.QuorumColoring.singletons`, `PaperLib.SimpleGraph.QuorumColoring.map`,
  `PaperLib.SimpleGraph.QuorumColoring.sum`, `PaperLib.SimpleGraph.QuorumColoring.restrictLeft`,
  `PaperLib.SimpleGraph.QuorumColoring.restrictRight`,
  `PaperLib.SimpleGraph.QuorumColoring.splitPart`.
- **Quorum coloring number & split isomorphism**: `PaperLib.SimpleGraph.quorumColoringNum`,
  `PaperLib.SimpleGraph.IsMaxQuorumColoring`, `PaperLib.SimpleGraph.maxQuorumColoring`,
  `PaperLib.SimpleGraph.isoSumInduceCompl`.

## Main results

- **Quorum vertices & quorum classes**: `PaperLib.SimpleGraph.isQuorumVertex_iff`,
  `PaperLib.SimpleGraph.isQuorumVertex_iff_ncard`,
  `PaperLib.SimpleGraph.isQuorumVertex_iff_closedNeighborSet_diff`,
  `PaperLib.SimpleGraph.isQuorumVertex_iff_neighborSet_diff`,
  `PaperLib.SimpleGraph.IsQuorumVertex.degree_add_one_le_two_mul_ncard`,
  `PaperLib.SimpleGraph.IsQuorumVertex.degree_add_two_div_two_le_ncard`,
  `PaperLib.SimpleGraph.Iso.isQuorumVertex_iff`, `PaperLib.SimpleGraph.isQuorumClass_iff`,
  `PaperLib.SimpleGraph.isQuorumClass_iff_closedNeighborSet_diff`,
  `PaperLib.SimpleGraph.isQuorumClass_iff_neighborSet_diff`,
  `PaperLib.SimpleGraph.Iso.isQuorumClass_image_iff`,
  `PaperLib.SimpleGraph.IsQuorumClass.subset_of_no_adj`,
  `PaperLib.SimpleGraph.isQuorumClass_sum_inl_image_iff`,
  `PaperLib.SimpleGraph.isQuorumClass_sum_inr_image_iff`.
- **Quorum coloring bounds**:
  `PaperLib.SimpleGraph.QuorumColoring.card_le_one_add_compl_classOf`,
  `PaperLib.SimpleGraph.QuorumColoring.card_add_ncard_classOf_le`,
  `PaperLib.SimpleGraph.QuorumColoring.sum_ncard_parts`.
- **Quorum coloring number & core theorems**:
  `PaperLib.SimpleGraph.exists_isMaxQuorumColoring`,
  `PaperLib.SimpleGraph.Iso.quorumColoringNum_eq`, `PaperLib.SimpleGraph.quorumColoringNum_sum`,
  `PaperLib.SimpleGraph.quorumColoringNum_eq_add_induce_compl`,
  `PaperLib.SimpleGraph.quorumColoringNum_sigmaGraph`,
  `PaperLib.SimpleGraph.quorumColoringNum_eq_sum_connectedComponent`,
  `PaperLib.SimpleGraph.IsMaxQuorumColoring.connected_induce`,
  `PaperLib.SimpleGraph.quorumColoringNum_of_isEmpty`,
  `PaperLib.SimpleGraph.one_le_quorumColoringNum`,
  `PaperLib.SimpleGraph.quorumColoringNum_le_natCard`,
  `PaperLib.SimpleGraph.quorumColoringNum_le_card`, `PaperLib.SimpleGraph.quorumColoringNum_bot`,
  `PaperLib.SimpleGraph.quorumColoringNum_compl_top`,
  `PaperLib.SimpleGraph.quorumColoringNum_top_of_odd`,
  `PaperLib.SimpleGraph.quorumColoringNum_top_of_even`.
- **Witnesses**: `PaperLib.SimpleGraph.not_isQuorumVertex_top_fin_three_singleton`,
  `PaperLib.SimpleGraph.not_isQuorumClass_top_fin_three_singleton`,
  `PaperLib.SimpleGraph.isQuorumVertex_top_fin_three_pair`,
  `PaperLib.SimpleGraph.isQuorumClass_top_fin_three_pair`,
  `PaperLib.SimpleGraph.quorumColoringNum_top_fin_three`,
  `PaperLib.SimpleGraph.quorumColoringNum_top_fin_two`,
  `PaperLib.SimpleGraph.quorumColoringNum_bot_fin_two`,
  `PaperLib.SimpleGraph.not_connected_induce_trivial_bot_fin_two`.

## References

- T. W. Haynes, S. T. Hedetniemi, and M. A. Henning, *Global Defensive Alliances in Graphs*,
  The Electronic Journal of Combinatorics (2003), doi:10.37236/1740.
- C. Bazgan, Z. Tuza, and D. Vanderpooten, *The satisfactory partition problem*, Discrete Applied
  Mathematics (2006), doi:10.1016/j.dam.2005.10.014.
- I. Broere, J. H. Hattingh, M. A. Henning, and A. A. McRae, *Majority domination in graphs*,
  Discrete Mathematics (1995), doi:10.1016/0012-365x(94)00194-n.
- O. Favaron, G. H. Fricke, W. Goddard, S. M. Hedetniemi, S. T. Hedetniemi, P. Kristiansen, and
  R. D. Skaggs, *Offensive alliances in graphs*, Discussiones Mathematicae Graph Theory (2004),
  doi:10.7151/dmgt.1230.
- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  doi:10.1201/9780429438868.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, 1998,
  doi:10.1007/978-1-4612-0619-4.

## Tags

graph theory, defensive alliance, quorum vertex, quorum class, quorum coloring, graph partition
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Quorum Vertices and Quorum Classes (Defensive Alliances) -/

section Alliances

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex `v` is a **quorum vertex** of a subset `S` in `G` if `v ∈ S` and at least half of
its closed neighborhood $N_G[v]$ lies in `S`: $|N_G[v]| \le 2 |N_G[v] \cap S|$ in `ℕ∞`. -/
@[expose] def IsQuorumVertex (G : SimpleGraph V) (S : Set V) (v : V) : Prop :=
  v ∈ S ∧ (G.closedNeighborSet v).encard ≤ 2 * (G.closedNeighborSet v ∩ S).encard

lemma isQuorumVertex_def (G : SimpleGraph V) (S : Set V) (v : V) :
    IsQuorumVertex G S v =
      (v ∈ S ∧ (G.closedNeighborSet v).encard ≤ 2 * (G.closedNeighborSet v ∩ S).encard) :=
  rfl

@[grind =]
lemma isQuorumVertex_iff (G : SimpleGraph V) (S : Set V) (v : V) :
    IsQuorumVertex G S v ↔
      v ∈ S ∧ (G.closedNeighborSet v).encard ≤ 2 * (G.closedNeighborSet v ∩ S).encard :=
  Iff.rfl

lemma IsQuorumVertex.mem {S : Set V} {v : V} (h : IsQuorumVertex G S v) : v ∈ S := h.1

lemma IsQuorumVertex.encard_le {S : Set V} {v : V} (h : IsQuorumVertex G S v) :
    (G.closedNeighborSet v).encard ≤ 2 * (G.closedNeighborSet v ∩ S).encard := h.2

lemma IsQuorumVertex.mono {S T : Set V} {v : V} (h : IsQuorumVertex G S v) (hST : S ⊆ T) :
    IsQuorumVertex G T v :=
  ⟨hST h.1, h.2.trans (mul_le_mul_right
    (Set.encard_le_encard (Set.inter_subset_inter_right _ hST)) 2)⟩

lemma isQuorumVertex_univ (G : SimpleGraph V) (v : V) : IsQuorumVertex G Set.univ v :=
  ⟨Set.mem_univ v, by rw [Set.inter_univ, two_mul]; exact le_self_add⟩

lemma isQuorumVertex_bot_iff (S : Set V) (v : V) :
    IsQuorumVertex (⊥ : SimpleGraph V) S v ↔ v ∈ S :=
  ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, by
    rw [closedNeighborSet_bot, Set.singleton_inter_of_mem hv, two_mul]; exact le_self_add⟩⟩

lemma isQuorumVertex_top_iff (S : Set V) (v : V) :
    IsQuorumVertex (⊤ : SimpleGraph V) S v ↔
      v ∈ S ∧ (Set.univ : Set V).encard ≤ 2 * S.encard := by
  simp [isQuorumVertex_iff, closedNeighborSet_top]

/-- Finite-neighborhood characterization of a quorum vertex via `Set.ncard`. -/
lemma isQuorumVertex_iff_ncard {S : Set V} {v : V} (hfin : (G.closedNeighborSet v).Finite) :
    IsQuorumVertex G S v ↔
      v ∈ S ∧ (G.closedNeighborSet v).ncard ≤ 2 * (G.closedNeighborSet v ∩ S).ncard := by
  have hfinI : (G.closedNeighborSet v ∩ S).Finite := hfin.inter_of_left S
  rw [isQuorumVertex_iff, ← hfin.cast_ncard_eq, ← hfinI.cast_ncard_eq]; norm_cast

/-- Differential characterization on a finite closed neighborhood:
$|N_G[v] \setminus S| \le |N_G[v] \cap S|$. -/
lemma isQuorumVertex_iff_closedNeighborSet_diff {S : Set V} {v : V}
    (hfin : (G.closedNeighborSet v).Finite) :
    IsQuorumVertex G S v ↔
      v ∈ S ∧ (G.closedNeighborSet v \ S).encard ≤ (G.closedNeighborSet v ∩ S).encard := by
  have hdisj : Disjoint (G.closedNeighborSet v \ S) (G.closedNeighborSet v ∩ S) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.2
  have hpart : (G.closedNeighborSet v \ S).encard + (G.closedNeighborSet v ∩ S).encard =
      (G.closedNeighborSet v).encard := by
    rw [← Set.encard_union_eq hdisj, Set.sdiff_union_inter]
  rw [isQuorumVertex_iff, ← hpart, two_mul]
  exact and_congr_right fun _ ↦
    ENat.add_le_add_iff_right (hfin.inter_of_left S).encard_lt_top.ne

/-- Open-neighborhood differential characterization of a quorum vertex:
$|N_G(v) \setminus S| \le |N_G(v) \cap S| + 1$. -/
lemma isQuorumVertex_iff_neighborSet_diff {S : Set V} {v : V} (hfin : (G.neighborSet v).Finite) :
    IsQuorumVertex G S v ↔
      v ∈ S ∧ (G.neighborSet v \ S).encard ≤ (G.neighborSet v ∩ S).encard + 1 := by
  have hfinC : (G.closedNeighborSet v).Finite := by rw [closedNeighborSet_def]; exact hfin.insert v
  rw [isQuorumVertex_iff_closedNeighborSet_diff hfinC]
  refine and_congr_right fun hv ↦ ?_
  have hdiff : G.closedNeighborSet v \ S = G.neighborSet v \ S := by
    ext w; simp only [Set.mem_sdiff, mem_closedNeighborSet, mem_neighborSet]
    exact ⟨fun ⟨h, hw⟩ ↦ ⟨h.resolve_left fun hEq ↦ hw (hEq ▸ hv), hw⟩,
      fun ⟨h, hw⟩ ↦ ⟨Or.inr h, hw⟩⟩
  have hinter : G.closedNeighborSet v ∩ S = insert v (G.neighborSet v ∩ S) := by
    ext w; simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_insert_iff, mem_neighborSet]
    exact ⟨fun ⟨h, hw⟩ ↦ h.elim Or.inl fun hadj ↦ Or.inr ⟨hadj, hw⟩,
      fun h ↦ h.elim (fun hEq ↦ ⟨Or.inl hEq, hEq ▸ hv⟩) fun ⟨hadj, hw⟩ ↦ ⟨Or.inr hadj, hw⟩⟩
  have hvnot : v ∉ G.neighborSet v ∩ S := fun h ↦ G.irrefl h.1
  rw [hdiff, hinter, Set.encard_insert_of_notMem hvnot]

/-- The closed neighborhood size of a quorum vertex `v ∈ S` is at most `2 * S.ncard`. -/
lemma IsQuorumVertex.closedNeighborSet_ncard_le_two_mul_ncard [Finite V] {S : Set V} {v : V}
    (h : IsQuorumVertex G S v) : (G.closedNeighborSet v).ncard ≤ 2 * S.ncard :=
  ((isQuorumVertex_iff_ncard (Set.toFinite _)).mp h).2.trans
    (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite S)))

/-- A quorum vertex `v` of `S` satisfies `G.degree v + 1 ≤ 2 * S.ncard`. -/
theorem IsQuorumVertex.degree_add_one_le_two_mul_ncard [Finite V] {S : Set V} {v : V}
    [Fintype (G.neighborSet v)] (h : IsQuorumVertex G S v) : G.degree v + 1 ≤ 2 * S.ncard := by
  have h1 := h.closedNeighborSet_ncard_le_two_mul_ncard
  have hvnot : v ∉ G.neighborSet v := fun hm ↦ G.irrefl hm
  have h2 : (G.closedNeighborSet v).ncard = G.degree v + 1 := by
    rw [closedNeighborSet_def, Set.ncard_insert_of_notMem hvnot (Set.toFinite _),
      ← G.coe_neighborFinset v, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
  omega

/-- A quorum vertex `v` of `S` satisfies `(G.degree v + 2) / 2 ≤ S.ncard`, i.e.,
$\lceil (d_G(v) + 1) / 2 \rceil \le |S|$. -/
theorem IsQuorumVertex.degree_add_two_div_two_le_ncard [Finite V] {S : Set V} {v : V}
    [Fintype (G.neighborSet v)] (h : IsQuorumVertex G S v) : (G.degree v + 2) / 2 ≤ S.ncard := by
  have := h.degree_add_one_le_two_mul_ncard; omega

/-- Graph isomorphisms preserve and reflect quorum vertices. -/
lemma Iso.isQuorumVertex_iff (e : G ≃g H) (S : Set V) (v : V) :
    IsQuorumVertex H (e '' S) (e v) ↔ IsQuorumVertex G S v := by
  rw [_root_.PaperLib.SimpleGraph.isQuorumVertex_iff,
    _root_.PaperLib.SimpleGraph.isQuorumVertex_iff, ← e.image_closedNeighborSet v,
    ← Set.image_inter e.injective, e.injective.encard_image, e.injective.encard_image,
    e.injective.mem_set_image]

/-- A vertex subset `S` is a **quorum class** (or **defensive alliance**) of `G` if `S` is
nonempty and every vertex `v ∈ S` is a quorum vertex of `S` in `G`. -/
@[expose] def IsQuorumClass (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ v ∈ S, IsQuorumVertex G S v

lemma isQuorumClass_def (G : SimpleGraph V) (S : Set V) :
    IsQuorumClass G S = (S.Nonempty ∧ ∀ v ∈ S, IsQuorumVertex G S v) := rfl

@[grind =]
lemma isQuorumClass_iff (G : SimpleGraph V) (S : Set V) :
    IsQuorumClass G S ↔ S.Nonempty ∧ ∀ v ∈ S, IsQuorumVertex G S v := Iff.rfl

lemma not_isQuorumClass_empty (G : SimpleGraph V) : ¬ IsQuorumClass G ∅ :=
  fun h ↦ Set.not_nonempty_empty h.1

lemma isQuorumClass_univ [Nonempty V] (G : SimpleGraph V) : IsQuorumClass G Set.univ :=
  ⟨Set.univ_nonempty, fun v _ ↦ isQuorumVertex_univ G v⟩

lemma isQuorumClass_bot_iff (S : Set V) :
    IsQuorumClass (⊥ : SimpleGraph V) S ↔ S.Nonempty :=
  ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, fun v hv ↦ (isQuorumVertex_bot_iff S v).mpr hv⟩⟩

/-- In a finite graph `G`, `S` is a quorum class iff `S` is nonempty and every `v ∈ S`
satisfies $|N_G[v] \setminus S| \le |N_G[v] \cap S|$. -/
theorem isQuorumClass_iff_closedNeighborSet_diff [Finite V] (G : SimpleGraph V) (S : Set V) :
    IsQuorumClass G S ↔ S.Nonempty ∧
      ∀ v ∈ S, (G.closedNeighborSet v \ S).encard ≤ (G.closedNeighborSet v ∩ S).encard :=
  and_congr_right fun _ ↦ forall₂_congr fun v hv ↦ by
    rw [isQuorumVertex_iff_closedNeighborSet_diff (Set.toFinite _)]; exact and_iff_right hv

/-- In a finite graph `G`, `S` is a quorum class iff `S` is nonempty and every `v ∈ S`
satisfies $|N_G(v) \setminus S| \le |N_G(v) \cap S| + 1$. -/
theorem isQuorumClass_iff_neighborSet_diff [Finite V] (G : SimpleGraph V) (S : Set V) :
    IsQuorumClass G S ↔ S.Nonempty ∧
      ∀ v ∈ S, (G.neighborSet v \ S).encard ≤ (G.neighborSet v ∩ S).encard + 1 :=
  and_congr_right fun _ ↦ forall₂_congr fun v hv ↦ by
    rw [isQuorumVertex_iff_neighborSet_diff (Set.toFinite _)]; exact and_iff_right hv

/-- Graph isomorphisms preserve and reflect quorum classes. -/
lemma Iso.isQuorumClass_image_iff (e : G ≃g H) (S : Set V) :
    IsQuorumClass H (e '' S) ↔ IsQuorumClass G S := by
  simp only [isQuorumClass_iff, Set.image_nonempty]
  refine and_congr_right fun _ ↦
    ⟨fun h v hv ↦ (Iso.isQuorumVertex_iff e S v).mp (h (e v) ⟨v, hv, rfl⟩),
      by rintro h _ ⟨v, hv, rfl⟩; exact (Iso.isQuorumVertex_iff e S v).mpr (h v hv)⟩

/-- **Alliance splitting lemma**: if `S` is a quorum class and `A ⊆ S` is a nonempty subset
with no edges between `A` and `S \ A`, then `A` is also a quorum class of `G`. -/
theorem IsQuorumClass.subset_of_no_adj {S A : Set V} (hS : IsQuorumClass G S)
    (hA : A.Nonempty) (hAS : A ⊆ S) (hno : ∀ u ∈ A, ∀ w ∈ S \ A, ¬ G.Adj u w) :
    IsQuorumClass G A := by
  refine ⟨hA, fun v hv ↦ ⟨hv, ?_⟩⟩
  have hEq : G.closedNeighborSet v ∩ S = G.closedNeighborSet v ∩ A := by
    ext w; refine ⟨fun ⟨hwN, hwS⟩ ↦ ⟨hwN, ?_⟩, fun ⟨hwN, hwA⟩ ↦ ⟨hwN, hAS hwA⟩⟩
    exact hwN.elim (fun h ↦ h ▸ hv) fun hadj ↦ by_contra fun hwA ↦ hno v hv w ⟨hwS, hwA⟩ hadj
  rw [← hEq]; exact (hS.2 v (hAS hv)).2

lemma closedNeighborSet_sum_inl (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    (G ⊕g H).closedNeighborSet (.inl v) = Sum.inl '' G.closedNeighborSet v := by
  ext x; rcases x with u | w <;> simp [mem_closedNeighborSet]

lemma closedNeighborSet_sum_inr (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    (G ⊕g H).closedNeighborSet (.inr w) = Sum.inr '' H.closedNeighborSet w := by
  ext x; rcases x with u | u <;> simp [mem_closedNeighborSet]

private lemma isQuorumVertex_sum_inl_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) (v : V) :
    IsQuorumVertex (G ⊕g H) S (.inl v) ↔ IsQuorumVertex G (Sum.inl ⁻¹' S) v := by
  have hi : (G ⊕g H).closedNeighborSet (.inl v) ∩ S =
      Sum.inl '' (G.closedNeighborSet v ∩ Sum.inl ⁻¹' S) := by
    rw [closedNeighborSet_sum_inl]; ext x; rcases x with u | w <;> simp
  rw [isQuorumVertex_iff, isQuorumVertex_iff, hi, closedNeighborSet_sum_inl,
    Sum.inl_injective.encard_image, Sum.inl_injective.encard_image]; rfl

private lemma isQuorumVertex_sum_inr_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) (w : W) :
    IsQuorumVertex (G ⊕g H) S (.inr w) ↔ IsQuorumVertex H (Sum.inr ⁻¹' S) w := by
  have hi : (G ⊕g H).closedNeighborSet (.inr w) ∩ S =
      Sum.inr '' (H.closedNeighborSet w ∩ Sum.inr ⁻¹' S) := by
    rw [closedNeighborSet_sum_inr]; ext x; rcases x with u | u <;> simp
  rw [isQuorumVertex_iff, isQuorumVertex_iff, hi, closedNeighborSet_sum_inr,
    Sum.inr_injective.encard_image, Sum.inr_injective.encard_image]; rfl

lemma isQuorumClass_sum_inl_image_iff (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V) :
    IsQuorumClass (G ⊕g H) (Sum.inl '' S) ↔ IsQuorumClass G S := by
  have hp := Set.preimage_image_eq S (Sum.inl_injective (β := W))
  simp only [isQuorumClass_iff, Set.image_nonempty]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, ?_⟩
  · simpa [hp] using (isQuorumVertex_sum_inl_iff G H _ v).mp (h (.inl v) ⟨v, hv, rfl⟩)
  · rintro h _ ⟨v, hv, rfl⟩
    exact (isQuorumVertex_sum_inl_iff G H _ v).mpr (by simpa [hp] using h v hv)

lemma isQuorumClass_sum_inr_image_iff (G : SimpleGraph V) (H : SimpleGraph W) (T : Set W) :
    IsQuorumClass (G ⊕g H) (Sum.inr '' T) ↔ IsQuorumClass H T := by
  have hp := Set.preimage_image_eq T (Sum.inr_injective (α := V))
  simp only [isQuorumClass_iff, Set.image_nonempty]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, ?_⟩
  · simpa [hp] using (isQuorumVertex_sum_inr_iff G H _ w).mp (h (.inr w) ⟨w, hw, rfl⟩)
  · rintro h _ ⟨w, hw, rfl⟩
    exact (isQuorumVertex_sum_inr_iff G H _ w).mpr (by simpa [hp] using h w hw)

end Alliances

/-! ### 2. Quorum Colorings -/

section QuorumColoringDef

variable {V W : Type*}

/-- A **quorum coloring** of a simple graph `G` is a partition of its vertex set into nonempty
quorum classes (defensive alliances). -/
@[ext]
structure QuorumColoring (G : SimpleGraph V) where
  /-- The family of quorum classes (color classes) forming the partition. -/
  parts : Set (Set V)
  /-- Every quorum class is nonempty. -/
  nonempty_of_mem : ∀ S ∈ parts, S.Nonempty
  /-- Distinct quorum classes are pairwise disjoint. -/
  pairwiseDisjoint : parts.PairwiseDisjoint id
  /-- The union of all quorum classes is the full vertex set. -/
  sUnion_eq : ⋃₀ parts = Set.univ
  /-- Every quorum class is a quorum class (defensive alliance) in `G`. -/
  isQuorumClass : ∀ S ∈ parts, IsQuorumClass G S

namespace QuorumColoring

variable {G : SimpleGraph V} {H : SimpleGraph W}

lemma exists_mem (π : QuorumColoring G) (v : V) : ∃ S ∈ π.parts, v ∈ S :=
  Set.mem_sUnion.mp (π.sUnion_eq ▸ Set.mem_univ v)

lemma eq_of_mem_of_mem (π : QuorumColoring G) {S T : Set V} (hS : S ∈ π.parts) (hT : T ∈ π.parts)
    {v : V} (hvS : v ∈ S) (hvT : v ∈ T) : S = T :=
  by_contra fun hne ↦ Set.disjoint_left.mp (π.pairwiseDisjoint hS hT hne) hvS hvT

/-- The unique quorum class $\mathcal{C}_\pi(v)$ containing a vertex `v` in `π`. -/
noncomputable def classOf (π : QuorumColoring G) (v : V) : Set V := (π.exists_mem v).choose

lemma classOf_mem (π : QuorumColoring G) (v : V) : π.classOf v ∈ π.parts :=
  (π.exists_mem v).choose_spec.1

lemma mem_classOf_self (π : QuorumColoring G) (v : V) : v ∈ π.classOf v :=
  (π.exists_mem v).choose_spec.2

lemma classOf_eq_of_mem (π : QuorumColoring G) {S : Set V} (hS : S ∈ π.parts) {v : V}
    (hv : v ∈ S) : π.classOf v = S :=
  π.eq_of_mem_of_mem (π.classOf_mem v) hS (π.mem_classOf_self v) hv

lemma mem_classOf_iff (π : QuorumColoring G) {v w : V} :
    w ∈ π.classOf v ↔ π.classOf w = π.classOf v :=
  ⟨fun hw ↦ π.classOf_eq_of_mem (π.classOf_mem v) hw, fun h ↦ h ▸ π.mem_classOf_self w⟩

lemma isQuorumClass_classOf (π : QuorumColoring G) (v : V) :
    IsQuorumClass G (π.classOf v) :=
  π.isQuorumClass _ (π.classOf_mem v)

lemma isQuorumVertex_classOf (π : QuorumColoring G) (v : V) :
    IsQuorumVertex G (π.classOf v) v :=
  (π.isQuorumClass_classOf v).2 v (π.mem_classOf_self v)

lemma range_classOf (π : QuorumColoring G) : Set.range π.classOf = π.parts := by
  ext S; refine ⟨by rintro ⟨v, rfl⟩; exact π.classOf_mem v, fun hS ↦ ?_⟩
  obtain ⟨v, hv⟩ := π.nonempty_of_mem S hS; exact ⟨v, π.classOf_eq_of_mem hS hv⟩

lemma degree_add_one_le_two_mul_ncard_classOf [Finite V] (π : QuorumColoring G) (v : V)
    [Fintype (G.neighborSet v)] : G.degree v + 1 ≤ 2 * (π.classOf v).ncard :=
  (π.isQuorumVertex_classOf v).degree_add_one_le_two_mul_ncard

lemma degree_add_two_div_two_le_ncard_classOf [Finite V] (π : QuorumColoring G) (v : V)
    [Fintype (G.neighborSet v)] : (G.degree v + 2) / 2 ≤ (π.classOf v).ncard :=
  (π.isQuorumVertex_classOf v).degree_add_two_div_two_le_ncard

/-- The cardinality `|π|` of a quorum coloring `π`, defined as `π.parts.ncard`. -/
noncomputable def card (π : QuorumColoring G) : ℕ := π.parts.ncard

lemma card_def (π : QuorumColoring G) : π.card = π.parts.ncard := by rfl

lemma parts_finite [Finite V] (π : QuorumColoring G) : π.parts.Finite := Set.toFinite _

lemma parts_eq_empty_of_isEmpty [IsEmpty V] (π : QuorumColoring G) : π.parts = ∅ := by
  ext S; simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hS ↦ let ⟨v, _⟩ := π.nonempty_of_mem S hS; isEmptyElim v

lemma card_eq_zero_of_isEmpty [IsEmpty V] (π : QuorumColoring G) : π.card = 0 := by
  rw [card_def, π.parts_eq_empty_of_isEmpty, Set.ncard_empty]

lemma one_le_card [Finite V] [Nonempty V] (π : QuorumColoring G) : 1 ≤ π.card := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Nat.succ_le_of_lt ((Set.ncard_pos π.parts_finite).mpr ⟨π.classOf v, π.classOf_mem v⟩)

lemma card_le_natCard [Finite V] (π : QuorumColoring G) : π.card ≤ Nat.card V := by
  rw [card_def, ← π.range_classOf, ← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans_eq (Set.ncard_univ V)

lemma card_le_card [Fintype V] (π : QuorumColoring G) : π.card ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using π.card_le_natCard

lemma image_classOf_compl (π : QuorumColoring G) (v : V) :
    π.classOf '' (π.classOf v)ᶜ = π.parts \ {π.classOf v} := by
  ext S; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨π.classOf_mem w, fun h ↦ hw (h ▸ π.mem_classOf_self w)⟩,
    fun ⟨hS, hne⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := π.nonempty_of_mem S hS
  exact ⟨w, fun hwv ↦ hne (π.eq_of_mem_of_mem hS (π.classOf_mem v) hw hwv),
    π.classOf_eq_of_mem hS hw⟩

/-- Key bound relating `π.card` to the complement of a single quorum class:
$|\pi| \le 1 + |V \setminus \mathcal{C}_\pi(v)|$. -/
theorem card_le_one_add_compl_classOf [Finite V] (π : QuorumColoring G) (v : V) :
    π.card ≤ 1 + (π.classOf v)ᶜ.ncard := by
  have hins : insert (π.classOf v) (π.parts \ {π.classOf v}) = π.parts :=
    Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem (π.classOf_mem v))
  have hnot : π.classOf v ∉ π.parts \ {π.classOf v} := fun h ↦ h.2 rfl
  have hle : (π.parts \ {π.classOf v}).ncard ≤ (π.classOf v)ᶜ.ncard := by
    rw [← π.image_classOf_compl v]; exact Set.ncard_image_le (Set.toFinite _)
  rw [card_def, ← hins, Set.ncard_insert_of_notMem hnot π.parts_finite.sdiff]; omega

/-- Equivalent form of `card_le_one_add_compl_classOf`:
$|\pi| + |\mathcal{C}_\pi(v)| \le |V| + 1$. -/
theorem card_add_ncard_classOf_le [Finite V] (π : QuorumColoring G) (v : V) :
    π.card + (π.classOf v).ncard ≤ Nat.card V + 1 := by
  have h1 := π.card_le_one_add_compl_classOf v; have h2 := Set.ncard_add_ncard_compl (π.classOf v)
  omega

/-- On a finite vertex set, the sizes of all quorum classes sum to `Nat.card V`. -/
theorem sum_ncard_parts [Finite V] (π : QuorumColoring G) :
    ∑ S ∈ π.parts_finite.toFinset, S.ncard = Nat.card V := by
  classical
  let f : Set V → Finset V := fun S ↦ (Set.toFinite S).toFinset
  have hdisj : Set.PairwiseDisjoint (π.parts_finite.toFinset : Set (Set V)) f :=
    fun S hS T hT h ↦ Finset.disjoint_left.mpr fun v hvS hvT ↦
      Set.disjoint_left.mp (π.pairwiseDisjoint ((Set.Finite.mem_toFinset _).mp hS)
        ((Set.Finite.mem_toFinset _).mp hT) h)
        ((Set.Finite.mem_toFinset _).mp hvS) ((Set.Finite.mem_toFinset _).mp hvT)
  have hunion :
      π.parts_finite.toFinset.biUnion f = (Set.toFinite (Set.univ : Set V)).toFinset := by
    ext v; simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, f, Set.mem_univ, iff_true]
    exact π.exists_mem v
  calc ∑ S ∈ π.parts_finite.toFinset, S.ncard
      = ∑ S ∈ π.parts_finite.toFinset, (f S).card :=
        Finset.sum_congr rfl fun S _ ↦ Set.ncard_eq_toFinset_card S (Set.toFinite S)
    _ = (π.parts_finite.toFinset.biUnion f).card := (Finset.card_biUnion hdisj).symm
    _ = (Set.univ : Set V).ncard := by
        rw [hunion]; exact (Set.ncard_eq_toFinset_card Set.univ (Set.toFinite _)).symm
    _ = Nat.card V := Set.ncard_univ V

/-! #### Standard constructions -/

/-- The unique (empty) quorum coloring on an empty vertex type. -/
def empty [IsEmpty V] (G : SimpleGraph V) : QuorumColoring G where
  parts := ∅
  nonempty_of_mem _ h := False.elim h
  pairwiseDisjoint := Set.pairwiseDisjoint_empty
  sUnion_eq := by ext v; exact isEmptyElim v
  isQuorumClass _ h := False.elim h

@[simp] lemma parts_empty [IsEmpty V] (G : SimpleGraph V) : (empty G).parts = ∅ := by rfl

@[simp] lemma card_empty [IsEmpty V] (G : SimpleGraph V) : (empty G).card = 0 := by
  rw [card_def, parts_empty, Set.ncard_empty]

/-- The trivial one-class quorum coloring `{Set.univ}` on any nonempty vertex type. -/
def trivial [Nonempty V] (G : SimpleGraph V) : QuorumColoring G where
  parts := {Set.univ}
  nonempty_of_mem := by rintro _ rfl; exact Set.univ_nonempty
  pairwiseDisjoint := Set.pairwiseDisjoint_singleton _ _
  sUnion_eq := Set.sUnion_singleton Set.univ
  isQuorumClass := by rintro _ rfl; exact isQuorumClass_univ G

@[simp] lemma parts_trivial [Nonempty V] (G : SimpleGraph V) :
    (trivial G).parts = {Set.univ} := by rfl

@[simp] lemma card_trivial [Nonempty V] (G : SimpleGraph V) : (trivial G).card = 1 := by
  rw [card_def, parts_trivial, Set.ncard_singleton]

/-- The singleton quorum coloring on the edgeless graph `⊥ : SimpleGraph V`. -/
def singletons (V : Type*) : QuorumColoring (⊥ : SimpleGraph V) where
  parts := Set.range (fun v : V ↦ ({v} : Set V))
  nonempty_of_mem := by rintro _ ⟨v, rfl⟩; exact Set.singleton_nonempty v
  pairwiseDisjoint := by
    rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne; exact Set.disjoint_singleton.mpr fun h ↦ hne (by rw [h])
  sUnion_eq := by ext v; simp
  isQuorumClass := by
    rintro _ ⟨v, rfl⟩; exact (isQuorumClass_bot_iff {v}).mpr (Set.singleton_nonempty v)

@[simp] lemma parts_singletons (V : Type*) :
    (singletons V).parts = Set.range (fun v : V ↦ ({v} : Set V)) := by rfl

lemma card_singletons : (singletons V).card = Nat.card V := by
  rw [card_def, parts_singletons, ← Set.image_univ,
    Set.ncard_image_of_injective _ Set.singleton_injective, Set.ncard_univ V]

lemma card_singletons_fintype [Fintype V] : (singletons V).card = Fintype.card V := by
  rw [card_singletons, Nat.card_eq_fintype_card]

/-- Transport of a quorum coloring along a graph isomorphism `e : G ≃g H`. -/
def map (e : G ≃g H) (π : QuorumColoring G) : QuorumColoring H where
  parts := (Set.image e) '' π.parts
  nonempty_of_mem := by rintro _ ⟨S, hS, rfl⟩; exact (π.nonempty_of_mem S hS).image e
  pairwiseDisjoint := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ hne
    exact Set.disjoint_image_of_injective e.injective
      (π.pairwiseDisjoint hS hT fun h ↦ hne (by rw [h]))
  sUnion_eq := by
    ext w
    simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_univ, iff_true]
    obtain ⟨S, hS, hv⟩ := π.exists_mem (e.symm w)
    exact ⟨S, hS, e.symm w, hv, e.apply_symm_apply w⟩
  isQuorumClass := by
    rintro _ ⟨S, hS, rfl⟩
    exact (Iso.isQuorumClass_image_iff e S).mpr (π.isQuorumClass S hS)

@[simp] lemma parts_map (e : G ≃g H) (π : QuorumColoring G) :
    (π.map e).parts = (Set.image e) '' π.parts := by rfl

lemma map_finite_iff (e : G ≃g H) (π : QuorumColoring G) :
    (π.map e).parts.Finite ↔ π.parts.Finite :=
  Set.finite_image_iff (Set.image_injective.mpr e.injective).injOn

@[simp] lemma card_map (e : G ≃g H) (π : QuorumColoring G) : (π.map e).card = π.card := by
  rw [card_def, parts_map, Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective),
    card_def]

/-- The disjoint union of quorum colorings of `G` and `H` on `G ⊕g H`. -/
def sum (π₁ : QuorumColoring G) (π₂ : QuorumColoring H) : QuorumColoring (G ⊕g H) where
  parts := (Set.image Sum.inl '' π₁.parts) ∪ (Set.image Sum.inr '' π₂.parts)
  nonempty_of_mem := by
    rintro _ (⟨S, hS, rfl⟩ | ⟨T, hT, rfl⟩)
    exacts [(π₁.nonempty_of_mem S hS).image Sum.inl, (π₂.nonempty_of_mem T hT).image Sum.inr]
  pairwiseDisjoint := by
    rintro _ (⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩) _ (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩) hne
    · exact Set.disjoint_image_of_injective Sum.inl_injective
        (π₁.pairwiseDisjoint hS hT fun h ↦ hne (by rw [h]))
    · exact Set.disjoint_left.mpr fun _ ⟨_, _, hu⟩ ⟨_, _, hw⟩ ↦ Sum.inl_ne_inr (hu.trans hw.symm)
    · exact Set.disjoint_left.mpr fun _ ⟨_, _, hu⟩ ⟨_, _, hw⟩ ↦ Sum.inl_ne_inr (hw.trans hu.symm)
    · exact Set.disjoint_image_of_injective Sum.inr_injective
        (π₂.pairwiseDisjoint hS hT fun h ↦ hne (by rw [h]))
  sUnion_eq := by
    ext x; simp only [Set.mem_sUnion, Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
    rcases x with u | w
    · obtain ⟨S, hS, hu⟩ := π₁.exists_mem u; exact ⟨Sum.inl '' S, Or.inl ⟨S, hS, rfl⟩, u, hu, rfl⟩
    · obtain ⟨T, hT, hw⟩ := π₂.exists_mem w; exact ⟨Sum.inr '' T, Or.inr ⟨T, hT, rfl⟩, w, hw, rfl⟩
  isQuorumClass := by
    rintro _ (⟨S, hS, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact (isQuorumClass_sum_inl_image_iff G H S).mpr (π₁.isQuorumClass S hS)
    · exact (isQuorumClass_sum_inr_image_iff G H T).mpr (π₂.isQuorumClass T hT)

@[simp] lemma parts_sum (π₁ : QuorumColoring G) (π₂ : QuorumColoring H) :
    (π₁.sum π₂).parts = (Set.image Sum.inl '' π₁.parts) ∪ (Set.image Sum.inr '' π₂.parts) := by rfl

lemma card_sum {π₁ : QuorumColoring G} {π₂ : QuorumColoring H}
    (h₁ : π₁.parts.Finite) (h₂ : π₂.parts.Finite) : (π₁.sum π₂).card = π₁.card + π₂.card := by
  have hdisj : Disjoint (Set.image Sum.inl '' π₁.parts) (Set.image Sum.inr '' π₂.parts) := by
    rw [Set.disjoint_left]; rintro _ ⟨S, hS, rfl⟩ ⟨T, _, hEq⟩
    obtain ⟨u, hu⟩ := π₁.nonempty_of_mem S hS
    obtain ⟨_, _, hw⟩ : (Sum.inl u : V ⊕ W) ∈ Sum.inr '' T := hEq ▸ ⟨u, hu, rfl⟩
    exact Sum.inl_ne_inr hw.symm
  rw [card_def, parts_sum, Set.ncard_union_eq hdisj (h₁.image _) (h₂.image _),
    Set.ncard_image_of_injective _ (Set.image_injective.mpr Sum.inl_injective),
    Set.ncard_image_of_injective _ (Set.image_injective.mpr Sum.inr_injective), card_def, card_def]

/-- Restriction of a quorum coloring of `G ⊕g H` to the left summand `G`. -/
def restrictLeft (π : QuorumColoring (G ⊕g H)) : QuorumColoring G where
  parts := (fun S ↦ Sum.inl ⁻¹' S) '' {S ∈ π.parts | (Sum.inl ⁻¹' S).Nonempty}
  nonempty_of_mem := by rintro _ ⟨_, ⟨_, hne⟩, rfl⟩; exact hne
  pairwiseDisjoint := by
    rintro _ ⟨S, ⟨hS, _⟩, rfl⟩ _ ⟨T, ⟨hT, _⟩, rfl⟩ hne
    exact Set.disjoint_left.mpr fun _ hvS hvT ↦
      hne (congrArg (Sum.inl ⁻¹' ·) (π.eq_of_mem_of_mem hS hT hvS hvT))
  sUnion_eq := by
    ext v; simp only [Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨S, hS, hv⟩ := π.exists_mem (.inl v); exact ⟨Sum.inl ⁻¹' S, ⟨S, ⟨hS, v, hv⟩, rfl⟩, hv⟩
  isQuorumClass := by
    rintro _ ⟨S, ⟨hS, hne⟩, rfl⟩
    exact ⟨hne, fun v hv ↦
      (isQuorumVertex_sum_inl_iff G H S v).mp ((π.isQuorumClass S hS).2 (.inl v) hv)⟩

@[simp] lemma parts_restrictLeft (π : QuorumColoring (G ⊕g H)) :
    π.restrictLeft.parts =
      (fun S ↦ Sum.inl ⁻¹' S) '' {S ∈ π.parts | (Sum.inl ⁻¹' S).Nonempty} := by rfl

/-- Restriction of a quorum coloring of `G ⊕g H` to the right summand `H`. -/
def restrictRight (π : QuorumColoring (G ⊕g H)) : QuorumColoring H where
  parts := (fun S ↦ Sum.inr ⁻¹' S) '' {S ∈ π.parts | (Sum.inr ⁻¹' S).Nonempty}
  nonempty_of_mem := by rintro _ ⟨_, ⟨_, hne⟩, rfl⟩; exact hne
  pairwiseDisjoint := by
    rintro _ ⟨S, ⟨hS, _⟩, rfl⟩ _ ⟨T, ⟨hT, _⟩, rfl⟩ hne
    exact Set.disjoint_left.mpr fun _ hwS hwT ↦
      hne (congrArg (Sum.inr ⁻¹' ·) (π.eq_of_mem_of_mem hS hT hwS hwT))
  sUnion_eq := by
    ext w; simp only [Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨S, hS, hw⟩ := π.exists_mem (.inr w); exact ⟨Sum.inr ⁻¹' S, ⟨S, ⟨hS, w, hw⟩, rfl⟩, hw⟩
  isQuorumClass := by
    rintro _ ⟨S, ⟨hS, hne⟩, rfl⟩
    exact ⟨hne, fun w hw ↦
      (isQuorumVertex_sum_inr_iff G H S w).mp ((π.isQuorumClass S hS).2 (.inr w) hw)⟩

@[simp] lemma parts_restrictRight (π : QuorumColoring (G ⊕g H)) :
    π.restrictRight.parts =
      (fun S ↦ Sum.inr ⁻¹' S) '' {S ∈ π.parts | (Sum.inr ⁻¹' S).Nonempty} := by rfl

/-- Restricting a finite quorum coloring of `G ⊕g H` to `G` and `H` bounds its cardinality:
$|\pi| \le |\pi|_G| + |\pi|_H|$. -/
theorem card_le_card_restrictLeft_add_restrictRight (π : QuorumColoring (G ⊕g H))
    (hfin : π.parts.Finite) : π.card ≤ π.restrictLeft.card + π.restrictRight.card := by
  let L := {S ∈ π.parts | (Sum.inl ⁻¹' S).Nonempty}
  let R := {S ∈ π.parts | (Sum.inr ⁻¹' S).Nonempty}
  have hcov : π.parts ⊆ L ∪ R := fun S hS ↦ by
    obtain ⟨u | w, hx⟩ := π.nonempty_of_mem S hS
    exacts [Or.inl ⟨hS, u, hx⟩, Or.inr ⟨hS, w, hx⟩]
  have hinjL : Set.InjOn (fun S : Set (V ⊕ W) ↦ Sum.inl ⁻¹' S) L := fun S hS T hT hEq ↦
    let ⟨v, hv⟩ := hS.2; π.eq_of_mem_of_mem hS.1 hT.1 hv ((Set.ext_iff.mp hEq v).mp hv)
  have hinjR : Set.InjOn (fun S : Set (V ⊕ W) ↦ Sum.inr ⁻¹' S) R := fun S hS T hT hEq ↦
    let ⟨w, hw⟩ := hS.2; π.eq_of_mem_of_mem hS.1 hT.1 hw ((Set.ext_iff.mp hEq w).mp hw)
  have hfinL : L.Finite := hfin.subset fun _ h ↦ h.1
  have hfinR : R.Finite := hfin.subset fun _ h ↦ h.1
  rw [card_def, card_def, card_def, parts_restrictLeft, parts_restrictRight,
    hinjL.ncard_image, hinjR.ncard_image]
  exact (Set.ncard_le_ncard hcov (hfinL.union hfinR)).trans (Set.ncard_union_le L R)

/-- Splitting a quorum class `S ∈ π.parts` along a proper cut `A ⊆ S` with no edges between `A`
and `S \ A` produces a new quorum coloring with cardinality `π.card + 1`. -/
def splitPart (π : QuorumColoring G) {S A : Set V} (hS : S ∈ π.parts) (hA : A.Nonempty)
    (hSA : (S \ A).Nonempty) (hAS : A ⊆ S) (hno : ∀ u ∈ A, ∀ w ∈ S \ A, ¬ G.Adj u w) :
    QuorumColoring G where
  parts := insert A (insert (S \ A) (π.parts \ {S}))
  nonempty_of_mem := by rintro T (rfl | rfl | ⟨hT, _⟩); exacts [hA, hSA, π.nonempty_of_mem T hT]
  pairwiseDisjoint := by
    have hdisjT : ∀ T ∈ π.parts \ {S}, Disjoint S T := fun T hT ↦
      π.pairwiseDisjoint hS hT.1 (Ne.symm hT.2)
    rintro T₁ (rfl | rfl | hT₁) T₂ (rfl | rfl | hT₂) hne
    · exact absurd rfl hne
    · exact disjoint_sdiff_self_right
    · exact (hdisjT T₂ hT₂).mono_left hAS
    · exact disjoint_sdiff_self_left
    · exact absurd rfl hne
    · exact (hdisjT T₂ hT₂).mono_left Set.sdiff_subset
    · exact (hdisjT T₁ hT₁).symm.mono_right hAS
    · exact (hdisjT T₁ hT₁).symm.mono_right Set.sdiff_subset
    · exact π.pairwiseDisjoint hT₁.1 hT₂.1 hne
  sUnion_eq := by
    rw [Set.sUnion_insert, Set.sUnion_insert, ← Set.union_assoc, Set.union_sdiff_cancel hAS,
      ← Set.sUnion_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hS, π.sUnion_eq]
  isQuorumClass := by
    rintro T (rfl | rfl | ⟨hT, _⟩)
    · exact (π.isQuorumClass S hS).subset_of_no_adj hA hAS hno
    · exact (π.isQuorumClass S hS).subset_of_no_adj hSA Set.sdiff_subset fun u hu w hw h ↦
        hno w (by_contra fun hn ↦ hw.2 ⟨hw.1, hn⟩) u hu h.symm
    · exact π.isQuorumClass T hT

@[simp] lemma parts_splitPart (π : QuorumColoring G) {S A : Set V} (hS : S ∈ π.parts)
    (hA : A.Nonempty) (hSA : (S \ A).Nonempty) (hAS : A ⊆ S)
    (hno : ∀ u ∈ A, ∀ w ∈ S \ A, ¬ G.Adj u w) :
    (π.splitPart hS hA hSA hAS hno).parts = insert A (insert (S \ A) (π.parts \ {S})) := by rfl

lemma card_splitPart (π : QuorumColoring G) {S A : Set V} (hS : S ∈ π.parts) (hA : A.Nonempty)
    (hSA : (S \ A).Nonempty) (hAS : A ⊆ S) (hno : ∀ u ∈ A, ∀ w ∈ S \ A, ¬ G.Adj u w)
    (hfin : π.parts.Finite) : (π.splitPart hS hA hSA hAS hno).card = π.card + 1 := by
  have hAne : A ≠ S := fun h ↦ let ⟨_, hwS, hwA⟩ := hSA; hwA (h.symm ▸ hwS)
  have hSAne : S \ A ≠ S := fun h ↦ let ⟨u, huA⟩ := hA; (h.symm ▸ hAS huA).2 huA
  have hAnot2 : A ∉ insert (S \ A) (π.parts \ {S}) := by
    rintro (h | ⟨hAmem, _⟩)
    · exact let ⟨u, huA⟩ := hA; (h ▸ huA).2 huA
    · exact let ⟨u, huA⟩ := hA; hAne (π.eq_of_mem_of_mem hAmem hS huA (hAS huA))
  have hSAnot : S \ A ∉ π.parts \ {S} := fun ⟨hSAmem, _⟩ ↦
    let ⟨_, hwS, hwA⟩ := hSA; hSAne (π.eq_of_mem_of_mem hSAmem hS ⟨hwS, hwA⟩ hwS)
  have hbase : π.parts.ncard = (π.parts \ {S}).ncard + 1 := by
    conv_lhs => rw [← Set.insert_eq_of_mem hS, ← Set.insert_sdiff_singleton]
    exact Set.ncard_insert_of_notMem (fun h ↦ h.2 rfl) hfin.sdiff
  rw [card_def, card_def, parts_splitPart,
    Set.ncard_insert_of_notMem hAnot2 (hfin.sdiff.insert _),
    Set.ncard_insert_of_notMem hSAnot hfin.sdiff, hbase]

end QuorumColoring

end QuorumColoringDef

/-! ### 3. Quorum Coloring Number and Optimality -/

section QuorumColoringNum

variable {V W : Type*}

/-- The **quorum coloring number** $\psi_q(G)$ of a simple graph `G`: the supremum of the
cardinalities of finite quorum colorings of `G`. -/
@[expose] noncomputable def quorumColoringNum (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ π : QuorumColoring G, π.parts.Finite ∧ π.card = k}

lemma quorumColoringNum_def (G : SimpleGraph V) :
    quorumColoringNum G = sSup {k | ∃ π : QuorumColoring G, π.parts.Finite ∧ π.card = k} := rfl

/-- A quorum coloring `π` of `G` is a **maximum quorum coloring** (or **$\psi_q$-coloring**)
if it has finitely many quorum classes and achieves `quorumColoringNum G`. -/
@[expose] def IsMaxQuorumColoring (G : SimpleGraph V) (π : QuorumColoring G) : Prop :=
  π.parts.Finite ∧ π.card = quorumColoringNum G

lemma isMaxQuorumColoring_def (G : SimpleGraph V) (π : QuorumColoring G) :
    IsMaxQuorumColoring G π = (π.parts.Finite ∧ π.card = quorumColoringNum G) := rfl

@[grind =]
lemma isMaxQuorumColoring_iff (G : SimpleGraph V) (π : QuorumColoring G) :
    IsMaxQuorumColoring G π ↔ π.parts.Finite ∧ π.card = quorumColoringNum G := Iff.rfl

private lemma bddAbove_quorumColoringCards [Finite V] (G : SimpleGraph V) :
    BddAbove {k | ∃ π : QuorumColoring G, π.parts.Finite ∧ π.card = k} :=
  ⟨Nat.card V, fun _ ⟨π, _, hcard⟩ ↦ hcard ▸ π.card_le_natCard⟩

private lemma nonempty_quorumColoringCards (G : SimpleGraph V) :
    {k | ∃ π : QuorumColoring G, π.parts.Finite ∧ π.card = k}.Nonempty := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact ⟨0, QuorumColoring.empty G, Set.finite_empty, QuorumColoring.card_empty G⟩
  · exact ⟨1, QuorumColoring.trivial G, Set.finite_singleton _, QuorumColoring.card_trivial G⟩

lemma QuorumColoring.card_le_quorumColoringNum [Finite V] {G : SimpleGraph V}
    (π : QuorumColoring G) : π.card ≤ quorumColoringNum G :=
  le_csSup (bddAbove_quorumColoringCards G) ⟨π, π.parts_finite, rfl⟩

lemma quorumColoringNum_le_of_forall {G : SimpleGraph V} {n : ℕ}
    (h : ∀ π : QuorumColoring G, π.parts.Finite → π.card ≤ n) : quorumColoringNum G ≤ n :=
  csSup_le' fun _ ⟨π, hfin, hcard⟩ ↦ hcard ▸ h π hfin

/-- Every finite graph admits a maximum quorum coloring. -/
theorem exists_isMaxQuorumColoring [Finite V] (G : SimpleGraph V) :
    ∃ π : QuorumColoring G, IsMaxQuorumColoring G π :=
  Nat.sSup_mem (nonempty_quorumColoringCards G) (bddAbove_quorumColoringCards G)

/-- A chosen maximum quorum coloring of a finite graph `G`. -/
noncomputable def maxQuorumColoring [Finite V] (G : SimpleGraph V) : QuorumColoring G :=
  (exists_isMaxQuorumColoring G).choose

lemma isMaxQuorumColoring_maxQuorumColoring [Finite V] (G : SimpleGraph V) :
    IsMaxQuorumColoring G (maxQuorumColoring G) :=
  (exists_isMaxQuorumColoring G).choose_spec

lemma card_maxQuorumColoring [Finite V] (G : SimpleGraph V) :
    (maxQuorumColoring G).card = quorumColoringNum G :=
  (isMaxQuorumColoring_maxQuorumColoring G).2

/-- Isomorphic graphs have equal quorum coloring numbers (without finiteness hypotheses). -/
theorem Iso.quorumColoringNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    quorumColoringNum G = quorumColoringNum H := by
  rw [quorumColoringNum_def, quorumColoringNum_def]; congr 1; ext k
  refine ⟨fun ⟨π, hfin, hc⟩ ↦ ⟨π.map e, (π.map_finite_iff e).mpr hfin, by simpa using hc⟩,
    fun ⟨ρ, hfin, hc⟩ ↦ ⟨ρ.map e.symm, (ρ.map_finite_iff e.symm).mpr hfin, by simpa using hc⟩⟩

end QuorumColoringNum

/-! ### 4. Core Structural Theorems (Additivity, Connectivity, Bounds, Sharpness) -/

section CoreTheorems

variable {V W : Type*}

/-- The quorum coloring number of an empty graph is `0`. -/
@[simp] lemma quorumColoringNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    quorumColoringNum G = 0 :=
  Nat.eq_zero_of_le_zero <| quorumColoringNum_le_of_forall fun π _ ↦ π.card_eq_zero_of_isEmpty.le

/-- Additivity of the quorum coloring number over binary disjoint sums:
$\psi_q(G \oplus H) = \psi_q(G) + \psi_q(H)$. -/
theorem quorumColoringNum_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    quorumColoringNum (G ⊕g H) = quorumColoringNum G + quorumColoringNum H := by
  refine le_antisymm ?_ ?_
  · exact quorumColoringNum_le_of_forall fun π hfin ↦
      (π.card_le_card_restrictLeft_add_restrictRight hfin).trans
        (Nat.add_le_add π.restrictLeft.card_le_quorumColoringNum
          π.restrictRight.card_le_quorumColoringNum)
  · obtain ⟨π₁, hfin₁, hc₁⟩ := exists_isMaxQuorumColoring G
    obtain ⟨π₂, hfin₂, hc₂⟩ := exists_isMaxQuorumColoring H
    rw [← hc₁, ← hc₂, ← QuorumColoring.card_sum hfin₁ hfin₂]
    exact (π₁.sum π₂).card_le_quorumColoringNum

/-- A vertex subset `A` with no edges crossing between `A` and `Aᶜ` splits `G` into the
disjoint sum `(G.induce A) ⊕g (G.induce Aᶜ)`. -/
noncomputable def isoSumInduceCompl (G : SimpleGraph V) (A : Set V)
    (hcut : ∀ u ∈ A, ∀ w ∈ Aᶜ, ¬ G.Adj u w) : G ≃g (G.induce A) ⊕g (G.induce Aᶜ) where
  toFun v := by classical exact if hv : v ∈ A then .inl ⟨v, hv⟩ else .inr ⟨v, hv⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by classical by_cases hv : v ∈ A <;> simp [hv]
  right_inv x := by
    classical rcases x with ⟨u, hu⟩ | ⟨w, hw⟩
    · simp [hu]
    · have hnot : w ∉ A := hw; simp [hnot]
  map_rel_iff' := by
    classical intro u v; by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · simp [hu, hv]
    · have hno : ¬ G.Adj u v := hcut u hu v hv; simp [hu, hv, hno]
    · have hno : ¬ G.Adj u v := fun h ↦ hcut v hv u hu h.symm; simp [hu, hv, hno]
    · simp [hu, hv]

@[simp] lemma isoSumInduceCompl_apply_of_mem (G : SimpleGraph V) (A : Set V)
    (hcut : ∀ u ∈ A, ∀ w ∈ Aᶜ, ¬ G.Adj u w) {v : V} (hv : v ∈ A) :
    isoSumInduceCompl G A hcut v = .inl ⟨v, hv⟩ := by classical simp [isoSumInduceCompl, hv]

@[simp] lemma isoSumInduceCompl_apply_of_notMem (G : SimpleGraph V) (A : Set V)
    (hcut : ∀ u ∈ A, ∀ w ∈ Aᶜ, ¬ G.Adj u w) {v : V} (hv : v ∉ A) :
    isoSumInduceCompl G A hcut v = .inr ⟨v, hv⟩ := by classical simp [isoSumInduceCompl, hv]

@[simp] lemma isoSumInduceCompl_symm_inl (G : SimpleGraph V) (A : Set V)
    (hcut : ∀ u ∈ A, ∀ w ∈ Aᶜ, ¬ G.Adj u w) (u : A) :
    (isoSumInduceCompl G A hcut).symm (.inl u) = u.1 := by rfl

@[simp] lemma isoSumInduceCompl_symm_inr (G : SimpleGraph V) (A : Set V)
    (hcut : ∀ u ∈ A, ∀ w ∈ Aᶜ, ¬ G.Adj u w) (w : (Aᶜ : Set V)) :
    (isoSumInduceCompl G A hcut).symm (.inr w) = w.1 := by rfl

/-- Component-closed cut additivity: if no edge crosses between `A` and `Aᶜ`, then
$\psi_q(G) = \psi_q(G[A]) + \psi_q(G[A^c])$. -/
theorem quorumColoringNum_eq_add_induce_compl [Finite V] (G : SimpleGraph V) (A : Set V)
    (hcut : ∀ u ∈ A, ∀ w ∈ Aᶜ, ¬ G.Adj u w) :
    quorumColoringNum G = quorumColoringNum (G.induce A) + quorumColoringNum (G.induce Aᶜ) := by
  rw [Iso.quorumColoringNum_eq (isoSumInduceCompl G A hcut), quorumColoringNum_sum]

/-- Additivity of the quorum coloring number over finite indexed disjoint unions:
$\psi_q(\bigsqcup_{i \in \iota} G_i) = \sum_{i \in \iota} \psi_q(G_i)$. -/
theorem quorumColoringNum_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    quorumColoringNum (sigmaGraph G) = ∑ i : ι, quorumColoringNum (G i) := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (U : α → Type _) [∀ i, Finite (U i)] (H : ∀ i, SimpleGraph (U i)),
        quorumColoringNum (sigmaGraph H) = ∑ i : α, quorumColoringNum (H i))
    ?_ ?_ ?_ ι W G
  · intro α β _ e ih U _ H
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have heq := Iso.quorumColoringNum_eq
      (sigmaGraphCongrIso e fun i ↦ (_root_.SimpleGraph.Iso.refl : H (e i) ≃g H (e i)))
    rw [← heq, ih (fun i ↦ U (e i)) (fun i ↦ H (e i))]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · intro _ _ _; simp
  · intro α _ ih U _ H
    rw [Iso.quorumColoringNum_eq (sigmaGraphOptionIso H), quorumColoringNum_sum,
      ih (fun i ↦ U (some i)) (fun i ↦ H (some i)), Fintype.sum_option]

/-- Component additivity of the quorum coloring number: for every finite graph `G`,
$\psi_q(G) = \sum_{C \in \pi_0(G)} \psi_q(G[C])$. -/
theorem quorumColoringNum_eq_sum_connectedComponent [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    quorumColoringNum G = ∑ c : G.ConnectedComponent, quorumColoringNum (G.induce c.supp) := by
  rw [Iso.quorumColoringNum_eq G.connectedComponentSigmaIso, quorumColoringNum_sigmaGraph]; rfl

/-- Every quorum class of a maximum quorum coloring of a finite graph `G` induces a connected
subgraph of `G`. -/
theorem IsMaxQuorumColoring.connected_induce [Finite V] {G : SimpleGraph V}
    {π : QuorumColoring G} (hπ : IsMaxQuorumColoring G π) {S : Set V} (hS : S ∈ π.parts) :
    (G.induce S).Connected := by
  by_contra hnc
  obtain ⟨u, huS⟩ := π.nonempty_of_mem S hS
  let A : Set V := {w : V | ∃ hw : w ∈ S, (G.induce S).Reachable ⟨u, huS⟩ ⟨w, hw⟩}
  have hAS : A ⊆ S := fun _ ⟨hw, _⟩ ↦ hw
  have hA : A.Nonempty := ⟨u, huS, Reachable.refl _⟩
  have hSA : (S \ A).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ x : S, (G.induce S).Reachable ⟨u, huS⟩ x := fun ⟨x, hxS⟩ ↦ by
      by_contra hnr; have hmem : x ∈ S \ A := ⟨hxS, fun ⟨_, hr⟩ ↦ hnr hr⟩; rwa [hemp] at hmem
    have : Nonempty S := ⟨⟨u, huS⟩⟩
    exact hnc ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩
  have hno : ∀ x ∈ A, ∀ y ∈ S \ A, ¬ G.Adj x y := fun _ ⟨_, hrx⟩ _ ⟨hyS, hyA⟩ hadj ↦
    hyA ⟨hyS, hrx.trans (Adj.reachable (G := G.induce S) hadj)⟩
  let ρ := π.splitPart hS hA hSA hAS hno
  have hcard : ρ.card = π.card + 1 := π.card_splitPart hS hA hSA hAS hno hπ.1
  have hle : ρ.card ≤ quorumColoringNum G := ρ.card_le_quorumColoringNum
  have hEq : π.card = quorumColoringNum G := hπ.2
  omega

/-- On any nonempty finite graph, $1 \le \psi_q(G)$. -/
theorem one_le_quorumColoringNum [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ quorumColoringNum G :=
  (QuorumColoring.card_trivial G) ▸ (QuorumColoring.trivial G).card_le_quorumColoringNum

@[grind =]
lemma quorumColoringNum_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    quorumColoringNum G = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by have := one_le_quorumColoringNum G; omega,
    fun _ ↦ quorumColoringNum_of_isEmpty G⟩

/-- On any finite graph, $\psi_q(G) \le |V|$ (via `Nat.card`). -/
theorem quorumColoringNum_le_natCard [Finite V] (G : SimpleGraph V) :
    quorumColoringNum G ≤ Nat.card V :=
  quorumColoringNum_le_of_forall fun π _ ↦ π.card_le_natCard

/-- On any finite graph, $\psi_q(G) \le |V|$ (via `Fintype.card`). -/
theorem quorumColoringNum_le_card [Fintype V] (G : SimpleGraph V) :
    quorumColoringNum G ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using quorumColoringNum_le_natCard G

/-- The edgeless graph attains the upper bound $\psi_q(\bot) = |V|$ (via `Nat.card`). -/
theorem quorumColoringNum_bot_eq_natCard [Finite V] :
    quorumColoringNum (⊥ : SimpleGraph V) = Nat.card V :=
  le_antisymm (quorumColoringNum_le_natCard (⊥ : SimpleGraph V)) <|
    (QuorumColoring.card_singletons (V := V)) ▸
      (QuorumColoring.singletons V).card_le_quorumColoringNum

/-- The edgeless graph attains the upper bound $\psi_q(\bot) = |V|$ (via `Fintype.card`). -/
@[simp] theorem quorumColoringNum_bot [Fintype V] :
    quorumColoringNum (⊥ : SimpleGraph V) = Fintype.card V := by
  rw [quorumColoringNum_bot_eq_natCard, Nat.card_eq_fintype_card]

/-- The complement of the complete graph attains $\psi_q(\overline{K_n}) = n$. -/
theorem quorumColoringNum_compl_top [Fintype V] :
    quorumColoringNum (⊤ : SimpleGraph V)ᶜ = Fintype.card V := by
  rw [compl_top, quorumColoringNum_bot]

private lemma card_mul_le_of_top_quorumColoring [Fintype V]
    (π : QuorumColoring (⊤ : SimpleGraph V)) (m : ℕ) (hm : ∀ S ∈ π.parts, m ≤ S.ncard) :
    π.card * m ≤ Fintype.card V := by
  have hsum : ∑ _S ∈ π.parts_finite.toFinset, m ≤ ∑ S ∈ π.parts_finite.toFinset, S.ncard :=
    Finset.sum_le_sum fun S hS ↦ hm S ((Set.Finite.mem_toFinset _).mp hS)
  have hcard : π.parts_finite.toFinset.card = π.card :=
    (Set.ncard_eq_toFinset_card π.parts π.parts_finite).symm
  rw [Finset.sum_const, smul_eq_mul, hcard, π.sum_ncard_parts, Nat.card_eq_fintype_card] at hsum
  exact hsum

private lemma top_part_ncard_ge [Fintype V] (π : QuorumColoring (⊤ : SimpleGraph V))
    {S : Set V} (hS : S ∈ π.parts) : Fintype.card V ≤ 2 * S.ncard := by
  obtain ⟨v, hv⟩ := π.nonempty_of_mem S hS
  have hq := (isQuorumVertex_iff_ncard (Set.toFinite _)).mp ((π.isQuorumClass S hS).2 v hv)
  rw [closedNeighborSet_top, Set.univ_inter, Set.ncard_univ V, Nat.card_eq_fintype_card] at hq
  exact hq.2

/-- The complete graph of odd order attains the lower bound $\psi_q(K_{2m+1}) = 1$. -/
theorem quorumColoringNum_top_of_odd [Fintype V] (hodd : Odd (Fintype.card V)) :
    quorumColoringNum (⊤ : SimpleGraph V) = 1 := by
  obtain ⟨m, hm⟩ := hodd
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine le_antisymm (quorumColoringNum_le_of_forall fun π _ ↦ ?_)
    (one_le_quorumColoringNum (⊤ : SimpleGraph V))
  have hmul := card_mul_le_of_top_quorumColoring π (m + 1) fun S hS ↦ by
    have := top_part_ncard_ge π hS; omega
  by_contra hgt
  have : 2 * (m + 1) ≤ π.card * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
  omega

/-- The complete graph of positive even order has $\psi_q(K_{2m}) = 2$. -/
theorem quorumColoringNum_top_of_even [Fintype V] (heven : Even (Fintype.card V))
    (hne : 0 < Fintype.card V) : quorumColoringNum (⊤ : SimpleGraph V) = 2 := by
  obtain ⟨m, hm⟩ := heven
  refine le_antisymm (quorumColoringNum_le_of_forall fun π _ ↦ ?_) ?_
  · have hmul := card_mul_le_of_top_quorumColoring π m fun S hS ↦ by
      have := top_part_ncard_ge π hS; omega
    by_contra hgt
    have : 3 * m ≤ π.card * m := Nat.mul_le_mul_right m (by omega)
    omega
  · classical
    obtain ⟨s, _, hscard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := m)
      (by rw [Finset.card_univ]; omega)
    let A : Set V := (s : Set V)
    have hAcard : A.ncard = m := by rw [Set.ncard_coe_finset, hscard]
    have hAccard : Aᶜ.ncard = m := by
      have htot := Set.ncard_add_ncard_compl A; rw [hAcard, Nat.card_eq_fintype_card] at htot; omega
    have hAne : A.Nonempty := (Set.ncard_pos (Set.toFinite A)).mp (by omega)
    have hAcne : Aᶜ.Nonempty := (Set.ncard_pos (Set.toFinite Aᶜ)).mp (by omega)
    have hdef : ∀ B : Set V, B.Nonempty → B.ncard = m →
        IsQuorumClass (⊤ : SimpleGraph V) B := fun B hB hBc ↦
      ⟨hB, fun v hv ↦ (isQuorumVertex_iff_ncard (Set.toFinite _)).mpr ⟨hv, by
        rw [closedNeighborSet_top, Set.univ_inter, Set.ncard_univ V, Nat.card_eq_fintype_card, hBc]
        omega⟩⟩
    have hneA : A ≠ Aᶜ := fun h ↦ let ⟨v, hv⟩ := hAne; (h ▸ hv : v ∈ Aᶜ) hv
    let π : QuorumColoring (⊤ : SimpleGraph V) := {
      parts := {A, Aᶜ}
      nonempty_of_mem := by rintro T (rfl | rfl); exacts [hAne, hAcne]
      pairwiseDisjoint := by
        rintro T₁ (rfl | rfl) T₂ (rfl | rfl) h
        exacts [absurd rfl h, disjoint_compl_right, disjoint_compl_left, absurd rfl h]
      sUnion_eq := by rw [Set.sUnion_pair, Set.union_compl_self]
      isQuorumClass := by
        rintro T (rfl | rfl); exacts [hdef A hAne hAcard, hdef Aᶜ hAcne hAccard]
    }
    exact (Set.ncard_pair hneA : π.card = 2) ▸ π.card_le_quorumColoringNum

end CoreTheorems

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Negative witness on $K_3$: `{0}` is not a quorum vertex class for `0` in `K_3` since
$|N[0]| = 3 > 2 = 2 |\{0\}|$. -/
theorem not_isQuorumVertex_top_fin_three_singleton :
    ¬ IsQuorumVertex (⊤ : SimpleGraph (Fin 3)) ({0} : Set (Fin 3)) 0 := by
  rw [isQuorumVertex_iff_ncard (Set.toFinite _), closedNeighborSet_top, Set.univ_inter,
    Set.ncard_univ (Fin 3), Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton]
  omega

/-- Negative witness for `IsQuorumClass` on $K_3$: `{0}` is not a quorum class. -/
theorem not_isQuorumClass_top_fin_three_singleton :
    ¬ IsQuorumClass (⊤ : SimpleGraph (Fin 3)) ({0} : Set (Fin 3)) :=
  fun h ↦ not_isQuorumVertex_top_fin_three_singleton (h.2 0 rfl)

/-- Positive witness for `IsQuorumClass` on $K_3$: `{0, 1}` is a quorum class. -/
theorem isQuorumClass_top_fin_three_pair :
    IsQuorumClass (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Set (Fin 3)) := by
  refine ⟨⟨0, Or.inl rfl⟩, fun v hv ↦ ?_⟩
  rw [isQuorumVertex_iff_ncard (Set.toFinite _), closedNeighborSet_top, Set.univ_inter,
    Set.ncard_univ (Fin 3), Nat.card_eq_fintype_card, Fintype.card_fin,
    Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
  exact ⟨hv, by omega⟩

/-- Positive witness for `IsQuorumVertex` on $K_3$: `0` is a quorum vertex of `{0, 1}`. -/
theorem isQuorumVertex_top_fin_three_pair :
    IsQuorumVertex (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Set (Fin 3)) 0 :=
  isQuorumClass_top_fin_three_pair.2 0 (Or.inl rfl)

/-- Concrete evaluation on $K_3$: $\psi_q(K_3) = 1$. -/
theorem quorumColoringNum_top_fin_three :
    quorumColoringNum (⊤ : SimpleGraph (Fin 3)) = 1 :=
  quorumColoringNum_top_of_odd (V := Fin 3) (by decide)

/-- Concrete evaluation on $K_2$: $\psi_q(K_2) = 2$. -/
theorem quorumColoringNum_top_fin_two :
    quorumColoringNum (⊤ : SimpleGraph (Fin 2)) = 2 :=
  quorumColoringNum_top_of_even (V := Fin 2) (by decide) (by decide)

/-- Concrete evaluation on $\overline{K_2}$: $\psi_q(\overline{K_2}) = 2$. -/
theorem quorumColoringNum_bot_fin_two :
    quorumColoringNum (⊥ : SimpleGraph (Fin 2)) = 2 := by
  rw [quorumColoringNum_bot, Fintype.card_fin]

/-- Sharpness witness for connectedness of quorum classes: on the edgeless graph on `Fin 2`,
the non-maximum trivial coloring has `card = 1 < 2 = ψ_q` and its unique class `Set.univ`
induces a disconnected subgraph. -/
theorem not_connected_induce_trivial_bot_fin_two :
    let G : SimpleGraph (Fin 2) := ⊥
    let π := QuorumColoring.trivial G
    Set.univ ∈ π.parts ∧ ¬ (G.induce Set.univ).Connected ∧
      π.card < quorumColoringNum G ∧ ¬ IsMaxQuorumColoring G π := by
  intro G π
  have hcard : π.card = 1 := QuorumColoring.card_trivial G
  have hnum : quorumColoringNum G = 2 := quorumColoringNum_bot_fin_two
  have hnc : ¬ (G.induce (Set.univ : Set (Fin 2))).Connected := fun hc ↦ by
    obtain ⟨w⟩ := hc.preconnected ⟨0, trivial⟩ ⟨1, trivial⟩
    cases w with | cons hadj _ => exact hadj
  refine ⟨by simp [π], hnc, by omega, fun hmax ↦ by have := hmax.2; omega⟩

end Witnesses

end PaperLib.SimpleGraph
