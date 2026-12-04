module

public import PaperLib.Combinatorics.Domination.OpenPacking
public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# $k$-Limited Packings, Open Packings, and Limited Packing Partitions

Reusable combinatorics on canonical `Mathlib` `SimpleGraph` carriers using standard Lean axioms:
closed-neighborhood $k$-limited packings (`SimpleGraph.IsLimitedPacking`) and $L_k(G)$
(`SimpleGraph.limitedPackingNumber`), open-neighborhood $k$-total limited packings
(`SimpleGraph.IsTotalLimitedPacking`) and $L_{k,t}(G)$ (`SimpleGraph.totalLimitedPackingNumber`),
equivalences with `SimpleGraph.IsOpenPacking` and `SimpleGraph.openPackingNumber` ($\rho_o(G)$),
and $k$-limited packing partitions (`SimpleGraph.IsLimitedPackingPartition`,
`SimpleGraph.limitedPackingPartitionNumber`).

## Main declarations

- **Closed-neighborhood $k$-limited packings & $L_k(G)$**: `SimpleGraph.IsLimitedPacking`,
  `SimpleGraph.isLimitedPacking_one_iff_isTwoPacking`, `SimpleGraph.decidableIsLimitedPackingCoe`,
  `SimpleGraph.IsLimitedPacking.preimage_hom`, `SimpleGraph.isLimitedPacking_sum_iff`,
  `SimpleGraph.isLimitedPacking_sigmaGraph_iff`, `SimpleGraph.limitedPackingNumber`,
  `SimpleGraph.limitedPackingNumber_one`, `SimpleGraph.limitedPackingNumber_sum`,
  `SimpleGraph.limitedPackingNumber_sigmaGraph`,
  `SimpleGraph.limitedPackingNumber_eq_sum_connectedComponents`,
  `SimpleGraph.limitedPackingNumber_bot`, `SimpleGraph.limitedPackingNumber_top`,
  `SimpleGraph.limitedPackingNumber_of_forall_degree_add_one_le`,
  `SimpleGraph.limitedPackingNumber_eq_induce_support_add`,
  `SimpleGraph.limitedPackingNumber_le_mul_dominationNumber`.
- **Total $k$-limited packings & $L_{k,t}(G)$**: `SimpleGraph.IsTotalLimitedPacking`,
  `SimpleGraph.decidableIsTotalLimitedPackingCoe`,
  `SimpleGraph.IsTotalLimitedPacking.preimage_hom`, `SimpleGraph.isTotalLimitedPacking_sum_iff`,
  `SimpleGraph.isTotalLimitedPacking_sigmaGraph_iff`,
  `SimpleGraph.sum_degree_le_mul_card_of_isTotalLimitedPacking`,
  `SimpleGraph.totalLimitedPackingNumber`,
  `SimpleGraph.limitedPackingNumber_le_totalLimitedPackingNumber`,
  `SimpleGraph.totalLimitedPackingNumber_sum`, `SimpleGraph.totalLimitedPackingNumber_sigmaGraph`,
  `SimpleGraph.totalLimitedPackingNumber_eq_sum_connectedComponents`,
  `SimpleGraph.totalLimitedPackingNumber_bot`,
  `SimpleGraph.totalLimitedPackingNumber_top`, `SimpleGraph.totalLimitedPackingNumber_zero`,
  `SimpleGraph.totalLimitedPackingNumber_of_forall_degree_le`,
  `SimpleGraph.totalLimitedPackingNumber_eq_induce_support_add`,
  `SimpleGraph.totalLimitedPackingNumber_le_mul_totalDominationNumber`,
  `SimpleGraph.min_totalLimitedPackingNumber_add_one_le_totalLimitedPackingNumber_succ`.
- **Open packings & $\rho_o(G)$ bridge**:
  `SimpleGraph.isOpenPacking_iff_isTotalLimitedPacking_one`,
  `SimpleGraph.isOpenPacking_sum_iff`,
  `SimpleGraph.openPackingNumber_eq_totalLimitedPackingNumber_one`,
  `SimpleGraph.openPackingNumber_sum`, `SimpleGraph.openPackingNumber_top`,
  `SimpleGraph.packingNumber_lt_openPackingNumber_cycleGraph_four`.
- **$k$-limited packing partitions & $\chi_{\times k}(G)$**:
  `SimpleGraph.IsLimitedPackingPartition`, `SimpleGraph.limitedPackingPartitionNumber`,
  `SimpleGraph.card_le_limitedPackingPartitionNumber_mul_limitedPackingNumber`,
  `SimpleGraph.limitedPackingPartitionNumber_mono_graph`,
  `SimpleGraph.limitedPackingPartitionNumber_le_of_hom`,
  `SimpleGraph.limitedPackingPartitionNumber_anti_right`,
  `SimpleGraph.Iso.limitedPackingPartitionNumber_eq`,
  `SimpleGraph.limitedPackingPartitionNumber_eq_one_iff`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

variable {V W : Type*}

/-! ### Private Neighborhood & Decomposition Helpers -/

private lemma closedNeighborSet_sum_inl (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    (G ⊕g H).closedNeighborSet (.inl v) = Sum.inl '' G.closedNeighborSet v := by
  ext (_ | _) <;> simp [mem_closedNeighborSet]

private lemma closedNeighborSet_sum_inr (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    (G ⊕g H).closedNeighborSet (.inr w) = Sum.inr '' H.closedNeighborSet w := by
  ext (_ | _) <;> simp [mem_closedNeighborSet]

private noncomputable def supportSumBotIso (G : SimpleGraph V) :
    (G.induce G.support) ⊕g (⊥ : SimpleGraph {v : V // v ∉ G.support}) ≃g G where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := by
    classical
    exact if hv : v ∈ G.support then .inl ⟨v, hv⟩ else .inr ⟨v, hv⟩
  left_inv x := by
    classical
    rcases x with ⟨v, hv⟩ | ⟨v, hv⟩ <;> dsimp [Sum.elim] <;> simp [hv]
  right_inv v := by classical by_cases hv : v ∈ G.support <;> simp [hv]
  map_rel_iff' {x y} := by
    rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨v, hv⟩ | ⟨v, hv⟩
    · simp
    · dsimp; exact ⟨fun h ↦ absurd h.mem_support_right hv, by simp⟩
    · dsimp; exact ⟨fun h ↦ absurd h.mem_support_left hu, by simp⟩
    · dsimp; exact ⟨fun h ↦ absurd h.mem_support_left hu, by simp⟩

private def finsetMapOrderIso (e : V ≃ W) : Finset V ≃o Finset W where
  toFun s := s.map e.toEmbedding
  invFun t := t.map e.symm.toEmbedding
  left_inv s := by ext; simp
  right_inv t := by ext; simp
  map_rel_iff' := Finset.map_subset_map

private lemma closedNeighborSet_sigmaGraph {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (i : ι) (u : W i) :
    (sigmaGraph G).closedNeighborSet ⟨i, u⟩ = Sigma.mk i '' (G i).closedNeighborSet u := by
  ext ⟨j, v⟩
  simp only [mem_closedNeighborSet, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro (h | hadj)
    · cases h
      exact ⟨u, Or.inl rfl, rfl⟩
    · obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G u v).mp hadj
      exact ⟨v, Or.inr hadj', rfl⟩
  · rintro ⟨w, hw, heq⟩
    cases heq
    rcases hw with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr ((sigmaGraph_adj_mk_mk G u w).mpr hadj)

private lemma neighborSet_sigmaGraph {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (i : ι) (u : W i) :
    (sigmaGraph G).neighborSet ⟨i, u⟩ = Sigma.mk i '' (G i).neighborSet u := by
  ext ⟨j, v⟩
  simp only [mem_neighborSet, Set.mem_image]
  refine ⟨fun hadj ↦ ?_, fun ⟨w, hw, heq⟩ ↦ ?_⟩
  · obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G u v).mp hadj
    exact ⟨v, hadj', rfl⟩
  · cases heq
    exact (sigmaGraph_adj_mk_mk G u w).mpr hw

private lemma preimage_sigmaMk_coe_finset {ι : Type*} {W : ι → Type*}
    (S : Finset (Σ i, W i)) (i : ι) :
    Sigma.mk i ⁻¹' (S : Set (Σ i, W i)) =
      ((S.preimage (Sigma.mk i) sigma_mk_injective.injOn : Finset (W i)) : Set (W i)) := by
  ext; simp

private lemma preimage_sigmaMk_coe_sigma {ι : Type*} [Fintype ι] {W : ι → Type*}
    (f : ∀ i, Finset (W i)) (i : ι) :
    Sigma.mk i ⁻¹' ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) =
      (f i : Set (W i)) := by
  ext; simp

/-! ### 1. Closed-Neighborhood $k$-Limited Packings -/

/-- A vertex set `B` is a **closed-neighborhood $k$-limited packing** in `G` if every closed
neighborhood $N_G[v]$ contains at most `k` vertices of `B`. -/
def IsLimitedPacking (G : SimpleGraph V) (k : ℕ) (B : Set V) : Prop :=
  ∀ v : V, (G.closedNeighborSet v ∩ B).encard ≤ k

lemma isLimitedPacking_def (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    G.IsLimitedPacking k B = (∀ v : V, (G.closedNeighborSet v ∩ B).encard ≤ k) := by rfl

@[grind =]
lemma isLimitedPacking_iff (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    G.IsLimitedPacking k B ↔ ∀ v : V, (G.closedNeighborSet v ∩ B).encard ≤ k := Iff.rfl

@[simp] lemma isLimitedPacking_empty (G : SimpleGraph V) (k : ℕ) :
    G.IsLimitedPacking k ∅ := fun _ ↦ by simp

@[simp, grind =]
lemma isLimitedPacking_zero_iff (G : SimpleGraph V) (B : Set V) :
    G.IsLimitedPacking 0 B ↔ B = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_, fun h ↦ h ▸ by simp⟩
  have h1 : (1 : ℕ∞) ≤ (G.closedNeighborSet v ∩ B).encard :=
    Set.one_le_encard_iff_nonempty.mpr ⟨v, G.self_mem_closedNeighborSet v, hv⟩
  exact absurd (h1.trans (h v)) (by simp)

@[simp, grind =]
lemma isLimitedPacking_singleton_iff (G : SimpleGraph V) (k : ℕ) (u : V) :
    G.IsLimitedPacking k {u} ↔ 1 ≤ k := by
  refine ⟨fun h ↦ ?_, fun hk v ↦ (Set.encard_le_encard Set.inter_subset_right).trans ?_⟩
  · have hu := h u
    rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (G.self_mem_closedNeighborSet u)),
      Set.encard_singleton] at hu
    exact Nat.cast_le.mp hu
  · rw [Set.encard_singleton]; exact Nat.cast_le.mpr hk

lemma isLimitedPacking_singleton (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) (u : V) :
    G.IsLimitedPacking k {u} := (G.isLimitedPacking_singleton_iff k u).mpr hk

lemma IsLimitedPacking.subset {G : SimpleGraph V} {k : ℕ} {B₁ B₂ : Set V}
    (hsub : B₁ ⊆ B₂) (hB₂ : G.IsLimitedPacking k B₂) : G.IsLimitedPacking k B₁ := fun v ↦
  (Set.encard_le_encard (Set.inter_subset_inter_right _ hsub)).trans (hB₂ v)

lemma IsLimitedPacking.mono_right {G : SimpleGraph V} {k ℓ : ℕ} {B : Set V}
    (hB : G.IsLimitedPacking k B) (hkℓ : k ≤ ℓ) : G.IsLimitedPacking ℓ B := fun v ↦
  (hB v).trans (Nat.cast_le.mpr hkℓ)

lemma IsLimitedPacking.anti {G H : SimpleGraph V} {k : ℕ} {B : Set V}
    (hGH : G ≤ H) (hB : H.IsLimitedPacking k B) : G.IsLimitedPacking k B := fun v ↦
  (Set.encard_le_encard (Set.inter_subset_inter_left _ (closedNeighborSet_mono hGH v))).trans
    (hB v)

lemma IsLimitedPacking.of_encard_le (G : SimpleGraph V) {k : ℕ} {B : Set V}
    (hB : B.encard ≤ k) : G.IsLimitedPacking k B := fun _ ↦
  (Set.encard_le_encard Set.inter_subset_right).trans hB

/-- Graph isomorphisms preserve and reflect $k$-limited packings. -/
lemma Iso.isLimitedPacking_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (B : Set V) : H.IsLimitedPacking k (e '' B) ↔ G.IsLimitedPacking k B := by
  simp only [isLimitedPacking_iff]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · simpa [← e.image_closedNeighborSet v, ← Set.image_inter e.injective,
      e.injective.encard_image] using h (e v)
  · obtain ⟨v, rfl⟩ := e.surjective w
    rw [← e.image_closedNeighborSet v, ← Set.image_inter e.injective, e.injective.encard_image]
    exact h v

/-- Closed-neighborhood $1$-limited packings coincide with `2`-packings. -/
theorem isLimitedPacking_one_iff_isTwoPacking (G : SimpleGraph V) (P : Set V) :
    G.IsLimitedPacking 1 P ↔ G.IsTwoPacking P := by
  rw [isLimitedPacking_iff, isTwoPacking_iff]
  simp only [Nat.cast_one, Set.encard_le_one_iff, Set.mem_inter_iff, mem_closedNeighborSet]
  refine ⟨fun h u hu v hv hne ↦ Set.disjoint_left.mpr fun w hwu hwv ↦ hne ?_,
    fun h w u v ⟨hwu, hu⟩ ⟨hwv, hv⟩ ↦ by_contra fun hne ↦ Set.disjoint_left.mp (h hu hv hne)
      ((G.mem_closedNeighborSet u w).mpr (hwu.imp eq_comm.mp (·.symm)))
      ((G.mem_closedNeighborSet v w).mpr (hwv.imp eq_comm.mp (·.symm)))⟩
  exact h w u v ⟨((G.mem_closedNeighborSet u w).mp hwu).imp eq_comm.mp (·.symm), hu⟩
    ⟨((G.mem_closedNeighborSet v w).mp hwv).imp eq_comm.mp (·.symm), hv⟩

/-- Characterization of $k$-limited packings for a `Finset` via closed neighbor finsets. -/
theorem isLimitedPacking_coe_iff_card_inter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (B : Finset V) :
    G.IsLimitedPacking k (B : Set V) ↔ ∀ v : V, (G.closedNeighborFinset v ∩ B).card ≤ k := by
  rw [isLimitedPacking_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← coe_closedNeighborFinset, ← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard,
    Nat.cast_le]

/-- Decidability of $k$-limited packing membership for finsets in a finite decidable graph. -/
instance decidableIsLimitedPackingCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (B : Finset V) :
    Decidable (G.IsLimitedPacking k (B : Set V)) := by
  refine decidable_of_iff' (∀ v : V, (B.filter (fun u ↦ u = v ∨ G.Adj v u)).card ≤ k) ?_
  rw [isLimitedPacking_iff]
  refine forall_congr' fun v ↦ ?_
  have hcoe : (↑(B.filter (fun u ↦ u = v ∨ G.Adj v u)) : Set V) =
      G.closedNeighborSet v ∩ (B : Set V) := by
    ext; simp [mem_closedNeighborSet, and_comm]
  rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- A vertex set `B` is a $k$-limited packing in `G ⊕g H` iff its preimages are $k$-limited
packings in `G` and `H`. -/
theorem isLimitedPacking_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ)
    (B : Set (V ⊕ W)) :
    (G ⊕g H).IsLimitedPacking k B ↔
      G.IsLimitedPacking k (Sum.inl ⁻¹' B) ∧ H.IsLimitedPacking k (Sum.inr ⁻¹' B) := by
  rw [isLimitedPacking_iff, isLimitedPacking_iff, isLimitedPacking_iff]
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun w ↦ ?_⟩, fun ⟨hG, hH⟩ x ↦ ?_⟩
  · simpa [closedNeighborSet_sum_inl, ← Set.image_inter_preimage,
      Sum.inl_injective.encard_image] using h (.inl v)
  · simpa [closedNeighborSet_sum_inr, ← Set.image_inter_preimage,
      Sum.inr_injective.encard_image] using h (.inr w)
  · rcases x with v | w <;> simpa [closedNeighborSet_sum_inl, closedNeighborSet_sum_inr,
      ← Set.image_inter_preimage, Sum.inl_injective.encard_image,
      Sum.inr_injective.encard_image] using by first | exact hG v | exact hH w

/-- Pulling back a $k$-limited packing along an injective graph homomorphism produces a $k$-limited
packing. -/
lemma IsLimitedPacking.preimage_hom {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G)
    (hf : Function.Injective f) {k : ℕ} {B : Set V} (hB : G.IsLimitedPacking k B) :
    H.IsLimitedPacking k (f ⁻¹' B) := by
  intro w
  rw [← hf.encard_image]
  refine (Set.encard_le_encard ?_).trans (hB (f w))
  rintro x ⟨y, ⟨hyw, hyB⟩, rfl⟩
  exact ⟨(H.mem_closedNeighborSet w y).mp hyw |>.elim
    (fun h ↦ h ▸ G.self_mem_closedNeighborSet _)
    (fun hadj ↦ (G.mem_closedNeighborSet _ _).mpr (Or.inr (f.map_adj hadj))), hyB⟩

/-- A vertex set `B` is a $k$-limited packing in `sigmaGraph G` iff for every `i`,
`Sigma.mk i ⁻¹' B` is a $k$-limited packing in `G i`. -/
theorem isLimitedPacking_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (k : ℕ) (B : Set (Σ i, W i)) :
    (sigmaGraph G).IsLimitedPacking k B ↔
      ∀ i, (G i).IsLimitedPacking k (Sigma.mk i ⁻¹' B) := by
  simp only [isLimitedPacking_iff]
  refine ⟨fun h i u ↦ ?_, fun h ⟨i, u⟩ ↦ ?_⟩
  · simpa [closedNeighborSet_sigmaGraph, ← Set.image_inter_preimage,
      sigma_mk_injective.encard_image] using h ⟨i, u⟩
  · simpa [closedNeighborSet_sigmaGraph, ← Set.image_inter_preimage,
      sigma_mk_injective.encard_image] using h i u

/-! ### 2. The $k$-Limited Packing Number -/

/-- The **$k$-limited packing number** $L_k(G)$ of a finite graph `G`: the maximum cardinality of a
closed-neighborhood $k$-limited packing in `G`. -/
noncomputable def limitedPackingNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m | m ≤ Fintype.card V ∧ ∃ B : Finset V, G.IsLimitedPacking k (B : Set V) ∧ B.card = m}

lemma limitedPackingNumber_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.limitedPackingNumber k =
      sSup {m | ∃ B : Finset V, G.IsLimitedPacking k (B : Set V) ∧ B.card = m} := by
  rw [limitedPackingNumber]
  congr 1
  ext m
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨B, hB, hc⟩ ↦ ⟨hc ▸ B.card_le_univ, B, hB, hc⟩⟩

/-- Every finite graph admits a $k$-limited packing finset achieving `limitedPackingNumber`. -/
theorem exists_isLimitedPacking_card_eq_limitedPackingNumber [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    ∃ B : Finset V, G.IsLimitedPacking k (B : Set V) ∧ B.card = G.limitedPackingNumber k :=
  limitedPackingNumber_def G k ▸ Nat.sSup_mem
    (s := {m | ∃ B : Finset V, G.IsLimitedPacking k (B : Set V) ∧ B.card = m})
    ⟨0, ∅, by simp, Finset.card_empty⟩ ⟨Fintype.card V, fun _ ⟨B, _, hc⟩ ↦ hc ▸ B.card_le_univ⟩

lemma le_limitedPackingNumber_of_isLimitedPacking [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {B : Finset V} (hB : G.IsLimitedPacking k (B : Set V)) :
    B.card ≤ G.limitedPackingNumber k :=
  limitedPackingNumber_def G k ▸
    le_csSup ⟨Fintype.card V, fun _ ⟨Q, _, hc⟩ ↦ hc ▸ Q.card_le_univ⟩ ⟨B, hB, rfl⟩

lemma limitedPackingNumber_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.limitedPackingNumber k ≤ Fintype.card V := by
  obtain ⟨B, _, hcard⟩ := G.exists_isLimitedPacking_card_eq_limitedPackingNumber k
  exact hcard ▸ B.card_le_univ

@[simp]
theorem limitedPackingNumber_zero [Fintype V] (G : SimpleGraph V) :
    G.limitedPackingNumber 0 = 0 := by
  obtain ⟨B, hB, hcard⟩ := G.exists_isLimitedPacking_card_eq_limitedPackingNumber 0
  rw [← hcard]; simp [Finset.coe_eq_empty.mp ((G.isLimitedPacking_zero_iff (B : Set V)).mp hB)]

@[simp]
theorem limitedPackingNumber_one [Fintype V] (G : SimpleGraph V) :
    G.limitedPackingNumber 1 = G.packingNumber := by
  rw [limitedPackingNumber_def, packingNumber_def]
  congr 1; ext; simp only [isLimitedPacking_one_iff_isTwoPacking]

@[simp] lemma limitedPackingNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    (k : ℕ) : G.limitedPackingNumber k = 0 :=
  Nat.eq_zero_of_le_zero ((G.limitedPackingNumber_le_card k).trans_eq Fintype.card_eq_zero)

/-- Monotonicity of `limitedPackingNumber` in the limit parameter `k`. -/
theorem limitedPackingNumber_mono_right [Fintype V] (G : SimpleGraph V) {k ℓ : ℕ}
    (hkℓ : k ≤ ℓ) : G.limitedPackingNumber k ≤ G.limitedPackingNumber ℓ := by
  obtain ⟨B, hB, hcard⟩ := G.exists_isLimitedPacking_card_eq_limitedPackingNumber k
  exact hcard ▸ G.le_limitedPackingNumber_of_isLimitedPacking (hB.mono_right hkℓ)

/-- `limitedPackingNumber` is antitone under spanning subgraph inclusions. -/
theorem limitedPackingNumber_anti_graph [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (k : ℕ) : H.limitedPackingNumber k ≤ G.limitedPackingNumber k := by
  obtain ⟨B, hB, hcard⟩ := H.exists_isLimitedPacking_card_eq_limitedPackingNumber k
  exact hcard ▸ G.le_limitedPackingNumber_of_isLimitedPacking (hB.anti hGH)

/-- Graph isomorphisms preserve the $k$-limited packing number. -/
theorem Iso.limitedPackingNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.limitedPackingNumber k = H.limitedPackingNumber k := by
  rw [limitedPackingNumber_def, limitedPackingNumber_def]
  congr 1; ext m
  refine ⟨fun ⟨B, hB, hc⟩ ↦ ⟨B.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨B, hB, hc⟩ ↦ ⟨B.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isLimitedPacking_image_iff k (B : Set V)).mpr hB
  · simpa [Finset.coe_map] using (e.symm.isLimitedPacking_image_iff k (B : Set W)).mpr hB

/-- The $k$-limited packing number is additive over binary disjoint sums:
$L_k(G \oplus H) = L_k(G) + L_k(H)$. -/
theorem limitedPackingNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) : (G ⊕g H).limitedPackingNumber k =
      G.limitedPackingNumber k + H.limitedPackingNumber k := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hcard⟩ := (G ⊕g H).exists_isLimitedPacking_card_eq_limitedPackingNumber k
    have hLR := (G.isLimitedPacking_sum_iff H k (B : Set (V ⊕ W))).mp hB
    rw [show Sum.inl ⁻¹' (B : Set (V ⊕ W)) = (B.toLeft : Set V) from by ext; simp,
      show Sum.inr ⁻¹' (B : Set (V ⊕ W)) = (B.toRight : Set W) from by ext; simp] at hLR
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := B)]
    exact Nat.add_le_add (G.le_limitedPackingNumber_of_isLimitedPacking hLR.1)
      (H.le_limitedPackingNumber_of_isLimitedPacking hLR.2)
  · obtain ⟨B₁, hB₁, hc₁⟩ := G.exists_isLimitedPacking_card_eq_limitedPackingNumber k
    obtain ⟨B₂, hB₂, hc₂⟩ := H.exists_isLimitedPacking_card_eq_limitedPackingNumber k
    have hsum : (G ⊕g H).IsLimitedPacking k
        ((B₁.disjSum B₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isLimitedPacking_sum_iff]
      refine ⟨?_, ?_⟩ <;> [convert hB₁; convert hB₂] <;> ext <;> simp
    exact ((G ⊕g H).le_limitedPackingNumber_of_isLimitedPacking hsum).trans_eq'
      (by rw [Finset.card_disjSum, hc₁, hc₂])

/-- The $k$-limited packing number is additive over finite indexed disjoint unions:
$L_k(\bigsqcup_i G_i) = \sum_i L_k(G_i)$. -/
theorem limitedPackingNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) (k : ℕ) :
    (sigmaGraph G).limitedPackingNumber k = ∑ i : ι, (G i).limitedPackingNumber k := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hcard⟩ := (sigmaGraph G).exists_isLimitedPacking_card_eq_limitedPackingNumber k
    have hfib := (isLimitedPacking_sigmaGraph_iff G k (B : Set (Σ i, W i))).mp hB
    have hsum : (Finset.univ.sigma fun i ↦
        B.preimage (Sigma.mk i) sigma_mk_injective.injOn) = B := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    calc
      (sigmaGraph G).limitedPackingNumber k = B.card := hcard.symm
      _ = (Finset.univ.sigma fun i ↦
            B.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := by rw [hsum]
      _ = ∑ i : ι, (B.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := Finset.card_sigma _ _
      _ ≤ ∑ i : ι, (G i).limitedPackingNumber k := Finset.sum_le_sum fun i _ ↦ by
            have hi := hfib i
            rw [preimage_sigmaMk_coe_finset] at hi
            exact (G i).le_limitedPackingNumber_of_isLimitedPacking hi
  · choose f hf hcard using fun i ↦
      (G i).exists_isLimitedPacking_card_eq_limitedPackingNumber k
    have hpack : (sigmaGraph G).IsLimitedPacking k
        ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) :=
      (isLimitedPacking_sigmaGraph_iff G k _).mpr fun i ↦ by
        rw [preimage_sigmaMk_coe_sigma]
        exact hf i
    exact ((sigmaGraph G).le_limitedPackingNumber_of_isLimitedPacking hpack).trans_eq' <| by
      simp [Finset.card_sigma, hcard]

/-- The $k$-limited packing number of a finite graph equals the sum across its connected
components. -/
theorem limitedPackingNumber_eq_sum_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] (k : ℕ) :
    G.limitedPackingNumber k =
      ∑ c : G.ConnectedComponent, (G.induce c.supp).limitedPackingNumber k := by
  rw [G.connectedComponentSigmaIso.limitedPackingNumber_eq k, limitedPackingNumber_sigmaGraph]
  rfl

/-- Every finite graph satisfies $\min(|V|, k) \le L_k(G)$. -/
theorem min_card_le_limitedPackingNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    min (Fintype.card V) k ≤ G.limitedPackingNumber k := by
  obtain ⟨B, -, hcard⟩ := Finset.exists_subset_card_eq
    (show min (Fintype.card V) k ≤ (Finset.univ : Finset V).card by
      rw [Finset.card_univ]; exact min_le_left _ _)
  have hB : G.IsLimitedPacking k (B : Set V) := IsLimitedPacking.of_encard_le G <| by
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]; exact Nat.cast_le.mpr (min_le_right _ _)
  exact hcard ▸ G.le_limitedPackingNumber_of_isLimitedPacking hB

/-- The $k$-limited packing number of an edgeless graph is `0` if `k = 0` and $|V|$ otherwise. -/
theorem limitedPackingNumber_bot [Fintype V] (k : ℕ) :
    (⊥ : SimpleGraph V).limitedPackingNumber k = if k = 0 then 0 else Fintype.card V := by
  split_ifs with hk
  · subst hk; simp
  · refine le_antisymm ((⊥ : SimpleGraph V).limitedPackingNumber_le_card k) ?_
    simpa using (⊥ : SimpleGraph V).le_limitedPackingNumber_of_isLimitedPacking (B := Finset.univ)
      fun v ↦ by simp [Nat.one_le_iff_ne_zero.mpr hk]

/-- The $k$-limited packing number of a complete graph is $\min(|V|, k)$. -/
theorem limitedPackingNumber_top [Fintype V] (k : ℕ) :
    (⊤ : SimpleGraph V).limitedPackingNumber k = min (Fintype.card V) k := by
  refine le_antisymm ?_ ((⊤ : SimpleGraph V).min_card_le_limitedPackingNumber k)
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · obtain ⟨v₀⟩ := hNE
    obtain ⟨B, hB, hcard⟩ :=
      (⊤ : SimpleGraph V).exists_isLimitedPacking_card_eq_limitedPackingNumber k
    have hv₀ := hB v₀
    rw [closedNeighborSet_top, Set.univ_inter, Set.encard_coe_eq_coe_finsetCard] at hv₀
    exact hcard ▸ le_min B.card_le_univ (Nat.cast_le.mp hv₀)

/-- If $\deg_G(v) + 1 \le k$ for every vertex $v$, then $L_k(G) = |V|$. -/
theorem limitedPackingNumber_of_forall_degree_add_one_le [Fintype V] {G : SimpleGraph V}
    [LocallyFinite G] {k : ℕ} (h : ∀ v : V, G.degree v + 1 ≤ k) :
    G.limitedPackingNumber k = Fintype.card V := by
  refine le_antisymm (G.limitedPackingNumber_le_card k) ?_
  have huniv : G.IsLimitedPacking k ((Finset.univ : Finset V) : Set V) := fun v ↦ by
    rw [Finset.coe_univ, Set.inter_univ, closedNeighborSet_def,
      Set.encard_insert_of_notMem (G.loopless.irrefl v), encard_neighborSet]
    exact_mod_cast h v
  simpa using G.le_limitedPackingNumber_of_isLimitedPacking huniv

/-- Decomposition of $L_k(G)$ into the support induced subgraph and isolated vertices for
`1 ≤ k`. -/
theorem limitedPackingNumber_eq_induce_support_add [Fintype V] (G : SimpleGraph V)
    [Fintype G.support] [Fintype {v : V // v ∉ G.support}] {k : ℕ} (hk : 1 ≤ k) :
    G.limitedPackingNumber k =
      (G.induce G.support).limitedPackingNumber k + Fintype.card {v : V // v ∉ G.support} := by
  rw [← (supportSumBotIso G).limitedPackingNumber_eq k, limitedPackingNumber_sum,
    limitedPackingNumber_bot, ite_eq_right_iff.mpr fun hk0 ↦ absurd hk0 (Nat.ne_of_gt hk)]

/-- In any finite graph, $L_k(G) \le k\,\gamma(G)$. -/
theorem limitedPackingNumber_le_mul_dominationNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.limitedPackingNumber k ≤ k * G.dominationNumber := by
  classical
  obtain ⟨B, hB, hBcard⟩ := G.exists_isLimitedPacking_card_eq_limitedPackingNumber k
  obtain ⟨D, hD, hDcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hsub : B ⊆ D.biUnion fun d ↦ G.closedNeighborFinset d ∩ B := by
    intro b hb
    by_cases hbD : b ∈ D
    · exact Finset.mem_biUnion.mpr ⟨b, hbD, Finset.mem_inter.mpr
        ⟨(G.mem_closedNeighborFinset b b).mpr (Or.inl rfl), hb⟩⟩
    · obtain ⟨d, hd, hbd⟩ := (G.isDominatingSet_iff (D : Set V)).mp hD b hbD
      exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_inter.mpr
        ⟨(G.mem_closedNeighborFinset d b).mpr (Or.inr hbd.symm), hb⟩⟩
  calc
    G.limitedPackingNumber k = B.card := hBcard.symm
    _ ≤ (D.biUnion fun d ↦ G.closedNeighborFinset d ∩ B).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ D, (G.closedNeighborFinset d ∩ B).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ D, k := Finset.sum_le_sum fun d _ ↦
      (G.isLimitedPacking_coe_iff_card_inter k B).mp hB d
    _ = k * G.dominationNumber := by simp [hDcard, Nat.mul_comm]

/-! ### 3. Open-Neighborhood $k$-Total Limited Packings -/

/-- A vertex set `B` is an **open-neighborhood $k$-total limited packing** in `G` if every open
neighborhood $N_G(v)$ contains at most `k` vertices of `B`. -/
def IsTotalLimitedPacking (G : SimpleGraph V) (k : ℕ) (B : Set V) : Prop :=
  ∀ v : V, (G.neighborSet v ∩ B).encard ≤ k

lemma isTotalLimitedPacking_def (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    G.IsTotalLimitedPacking k B = (∀ v : V, (G.neighborSet v ∩ B).encard ≤ k) := by rfl

@[grind =]
lemma isTotalLimitedPacking_iff (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    G.IsTotalLimitedPacking k B ↔ ∀ v : V, (G.neighborSet v ∩ B).encard ≤ k := Iff.rfl

@[simp] lemma isTotalLimitedPacking_empty (G : SimpleGraph V) (k : ℕ) :
    G.IsTotalLimitedPacking k ∅ := fun _ ↦ by simp

/-- A vertex set is a $0$-total limited packing iff it consists entirely of isolated vertices. -/
lemma isTotalLimitedPacking_zero_iff (G : SimpleGraph V) (B : Set V) :
    G.IsTotalLimitedPacking 0 B ↔ ∀ v ∈ B, v ∉ G.support := by
  rw [isTotalLimitedPacking_iff]
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero,
    Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, mem_neighborSet, not_and, mem_support,
    not_exists]
  exact ⟨fun h v hv w hvw ↦ h w v hvw.symm hv, fun h w v hwv hv ↦ h v hv w hwv.symm⟩

lemma isTotalLimitedPacking_singleton (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) (u : V) :
    G.IsTotalLimitedPacking k {u} := fun _ ↦
  (Set.encard_le_encard Set.inter_subset_right).trans <| by
    rw [Set.encard_singleton]; exact Nat.cast_le.mpr hk

lemma IsTotalLimitedPacking.subset {G : SimpleGraph V} {k : ℕ} {B₁ B₂ : Set V}
    (hsub : B₁ ⊆ B₂) (hB₂ : G.IsTotalLimitedPacking k B₂) :
    G.IsTotalLimitedPacking k B₁ := fun v ↦
  (Set.encard_le_encard (Set.inter_subset_inter_right _ hsub)).trans (hB₂ v)

lemma IsTotalLimitedPacking.mono_right {G : SimpleGraph V} {k ℓ : ℕ} {B : Set V}
    (hB : G.IsTotalLimitedPacking k B) (hkℓ : k ≤ ℓ) : G.IsTotalLimitedPacking ℓ B := fun v ↦
  (hB v).trans (Nat.cast_le.mpr hkℓ)

lemma IsTotalLimitedPacking.anti {G H : SimpleGraph V} {k : ℕ} {B : Set V}
    (hGH : G ≤ H) (hB : H.IsTotalLimitedPacking k B) : G.IsTotalLimitedPacking k B := fun v ↦
  (Set.encard_le_encard (Set.inter_subset_inter_left _ (neighborSet_mono hGH v))).trans (hB v)

lemma IsTotalLimitedPacking.of_encard_le (G : SimpleGraph V) {k : ℕ} {B : Set V}
    (hB : B.encard ≤ k) : G.IsTotalLimitedPacking k B := fun _ ↦
  (Set.encard_le_encard Set.inter_subset_right).trans hB

lemma IsLimitedPacking.isTotalLimitedPacking {G : SimpleGraph V} {k : ℕ} {B : Set V}
    (hB : G.IsLimitedPacking k B) : G.IsTotalLimitedPacking k B := fun v ↦
  (Set.encard_le_encard
    (Set.inter_subset_inter_left _ (G.neighborSet_subset_closedNeighborSet v))).trans (hB v)

/-- Graph isomorphisms preserve and reflect $k$-total limited packings. -/
lemma Iso.isTotalLimitedPacking_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (B : Set V) : H.IsTotalLimitedPacking k (e '' B) ↔ G.IsTotalLimitedPacking k B := by
  simp only [isTotalLimitedPacking_iff]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · simpa [← e.image_neighborSet, ← Set.image_inter e.injective,
      e.injective.encard_image] using h (e v)
  · obtain ⟨v, rfl⟩ := e.surjective w
    rw [← e.image_neighborSet, ← Set.image_inter e.injective, e.injective.encard_image]
    exact h v

/-- Characterization of $k$-total limited packings for a `Finset` via neighbor finsets. -/
theorem isTotalLimitedPacking_coe_iff_card_inter [DecidableEq V] (G : SimpleGraph V)
    [LocallyFinite G] (k : ℕ) (B : Finset V) :
    G.IsTotalLimitedPacking k (B : Set V) ↔ ∀ v : V, (G.neighborFinset v ∩ B).card ≤ k := by
  rw [isTotalLimitedPacking_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← coe_neighborFinset, ← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- Decidability of $k$-total limited packing membership for finsets in a finite decidable
graph. -/
instance decidableIsTotalLimitedPackingCoe [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (B : Finset V) : Decidable (G.IsTotalLimitedPacking k (B : Set V)) := by
  refine decidable_of_iff' (∀ v : V, (B.filter (G.Adj v)).card ≤ k) ?_
  rw [isTotalLimitedPacking_iff]
  refine forall_congr' fun v ↦ ?_
  have hcoe : (↑(B.filter (G.Adj v)) : Set V) = G.neighborSet v ∩ (B : Set V) := by
    ext; simp [and_comm]
  rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- A vertex set `B` is a $k$-total limited packing in `G ⊕g H` iff its preimages are $k$-total
limited packings in `G` and `H`. -/
theorem isTotalLimitedPacking_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ)
    (B : Set (V ⊕ W)) :
    (G ⊕g H).IsTotalLimitedPacking k B ↔
      G.IsTotalLimitedPacking k (Sum.inl ⁻¹' B) ∧ H.IsTotalLimitedPacking k (Sum.inr ⁻¹' B) := by
  rw [isTotalLimitedPacking_iff, isTotalLimitedPacking_iff, isTotalLimitedPacking_iff]
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun w ↦ ?_⟩, fun ⟨hG, hH⟩ x ↦ ?_⟩
  · simpa [neighborSet_sum_inl, ← Set.image_inter_preimage,
      Sum.inl_injective.encard_image] using h (.inl v)
  · simpa [neighborSet_sum_inr, ← Set.image_inter_preimage,
      Sum.inr_injective.encard_image] using h (.inr w)
  · rcases x with v | w <;> simpa [neighborSet_sum_inl, neighborSet_sum_inr,
      ← Set.image_inter_preimage, Sum.inl_injective.encard_image,
      Sum.inr_injective.encard_image] using by first | exact hG v | exact hH w

/-- Pulling back a $k$-total limited packing along an injective graph homomorphism produces a
$k$-total limited packing. -/
lemma IsTotalLimitedPacking.preimage_hom {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G)
    (hf : Function.Injective f) {k : ℕ} {B : Set V} (hB : G.IsTotalLimitedPacking k B) :
    H.IsTotalLimitedPacking k (f ⁻¹' B) := by
  intro w
  rw [← hf.encard_image]
  refine (Set.encard_le_encard ?_).trans (hB (f w))
  rintro x ⟨y, ⟨hyw, hyB⟩, rfl⟩
  exact ⟨f.map_adj hyw, hyB⟩

/-- A vertex set `B` is a $k$-total limited packing in `sigmaGraph G` iff for every `i`,
`Sigma.mk i ⁻¹' B` is a $k$-total limited packing in `G i`. -/
theorem isTotalLimitedPacking_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (k : ℕ) (B : Set (Σ i, W i)) :
    (sigmaGraph G).IsTotalLimitedPacking k B ↔
      ∀ i, (G i).IsTotalLimitedPacking k (Sigma.mk i ⁻¹' B) := by
  simp only [isTotalLimitedPacking_iff]
  refine ⟨fun h i u ↦ ?_, fun h ⟨i, u⟩ ↦ ?_⟩
  · simpa [neighborSet_sigmaGraph, ← Set.image_inter_preimage,
      sigma_mk_injective.encard_image] using h ⟨i, u⟩
  · simpa [neighborSet_sigmaGraph, ← Set.image_inter_preimage,
      sigma_mk_injective.encard_image] using h i u

/-- Double-counting degree bound for $k$-total limited packings:
$\sum_{v \in B} \deg_G(v) \le k |V|$. -/
theorem sum_degree_le_mul_card_of_isTotalLimitedPacking [Fintype V] {G : SimpleGraph V}
    [LocallyFinite G] {k : ℕ} {B : Finset V} (hB : G.IsTotalLimitedPacking k (B : Set V)) :
    ∑ v ∈ B, G.degree v ≤ k * Fintype.card V := by
  classical
  have hdeg : ∀ v : V, G.degree v = ∑ u : V, (if G.Adj u v then 1 else 0) := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, show G.neighborFinset v = Finset.univ.filter (G.Adj · v)
      from by ext; simp [adj_comm], Finset.card_filter]
  have hrow : ∀ u : V, (∑ v ∈ B, if G.Adj u v then 1 else 0) = (G.neighborFinset u ∩ B).card :=
    fun u ↦ by rw [show G.neighborFinset u ∩ B = B.filter (G.Adj u) from by ext; simp [and_comm],
      Finset.card_filter]
  calc
    ∑ v ∈ B, G.degree v
        = ∑ v ∈ B, ∑ u : V, (if G.Adj u v then 1 else 0) := Finset.sum_congr rfl fun v _ ↦ hdeg v
    _ = ∑ u : V, ∑ v ∈ B, (if G.Adj u v then 1 else 0) := Finset.sum_comm
    _ = ∑ u : V, (G.neighborFinset u ∩ B).card := Finset.sum_congr rfl fun u _ ↦ hrow u
    _ ≤ ∑ _u : V, k := Finset.sum_le_sum fun u _ ↦
      (G.isTotalLimitedPacking_coe_iff_card_inter k B).mp hB u
    _ = k * Fintype.card V := by simp [Nat.mul_comm]

/-! ### 4. The Total $k$-Limited Packing Number -/

/-- The **total $k$-limited packing number** $L_{k,t}(G)$ of a finite graph `G`: the maximum
cardinality of an open-neighborhood $k$-total limited packing in `G`. -/
noncomputable def totalLimitedPackingNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m |
    m ≤ Fintype.card V ∧ ∃ B : Finset V, G.IsTotalLimitedPacking k (B : Set V) ∧ B.card = m}

lemma totalLimitedPackingNumber_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.totalLimitedPackingNumber k =
      sSup {m | ∃ B : Finset V, G.IsTotalLimitedPacking k (B : Set V) ∧ B.card = m} := by
  rw [totalLimitedPackingNumber]
  congr 1
  ext m
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨B, hB, hc⟩ ↦ ⟨hc ▸ B.card_le_univ, B, hB, hc⟩⟩

/-- Every finite graph admits a $k$-total limited packing finset achieving
`totalLimitedPackingNumber`. -/
theorem exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    ∃ B : Finset V, G.IsTotalLimitedPacking k (B : Set V) ∧
      B.card = G.totalLimitedPackingNumber k :=
  totalLimitedPackingNumber_def G k ▸ Nat.sSup_mem
    (s := {m | ∃ B : Finset V, G.IsTotalLimitedPacking k (B : Set V) ∧ B.card = m})
    ⟨0, ∅, by simp, Finset.card_empty⟩ ⟨Fintype.card V, fun _ ⟨B, _, hc⟩ ↦ hc ▸ B.card_le_univ⟩

lemma le_totalLimitedPackingNumber_of_isTotalLimitedPacking [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {B : Finset V} (hB : G.IsTotalLimitedPacking k (B : Set V)) :
    B.card ≤ G.totalLimitedPackingNumber k :=
  totalLimitedPackingNumber_def G k ▸
    le_csSup ⟨Fintype.card V, fun _ ⟨Q, _, hc⟩ ↦ hc ▸ Q.card_le_univ⟩ ⟨B, hB, rfl⟩

lemma totalLimitedPackingNumber_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.totalLimitedPackingNumber k ≤ Fintype.card V := by
  obtain ⟨B, _, hcard⟩ := G.exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber k
  exact hcard ▸ B.card_le_univ

/-- For every graph and limit `k`, $L_k(G) \le L_{k,t}(G)$. -/
theorem limitedPackingNumber_le_totalLimitedPackingNumber [Fintype V] (G : SimpleGraph V)
    (k : ℕ) : G.limitedPackingNumber k ≤ G.totalLimitedPackingNumber k := by
  obtain ⟨B, hB, hcard⟩ := G.exists_isLimitedPacking_card_eq_limitedPackingNumber k
  exact hcard ▸ G.le_totalLimitedPackingNumber_of_isTotalLimitedPacking hB.isTotalLimitedPacking

@[simp] lemma totalLimitedPackingNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    (k : ℕ) : G.totalLimitedPackingNumber k = 0 :=
  Nat.eq_zero_of_le_zero ((G.totalLimitedPackingNumber_le_card k).trans_eq Fintype.card_eq_zero)

/-- Monotonicity of `totalLimitedPackingNumber` in the limit parameter `k`. -/
theorem totalLimitedPackingNumber_mono_right [Fintype V] (G : SimpleGraph V) {k ℓ : ℕ}
    (hkℓ : k ≤ ℓ) : G.totalLimitedPackingNumber k ≤ G.totalLimitedPackingNumber ℓ := by
  obtain ⟨B, hB, hcard⟩ := G.exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber k
  exact hcard ▸ G.le_totalLimitedPackingNumber_of_isTotalLimitedPacking (hB.mono_right hkℓ)

/-- `totalLimitedPackingNumber` is antitone under spanning subgraph inclusions. -/
theorem totalLimitedPackingNumber_anti_graph [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (k : ℕ) : H.totalLimitedPackingNumber k ≤ G.totalLimitedPackingNumber k := by
  obtain ⟨B, hB, hcard⟩ := H.exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber k
  exact hcard ▸ G.le_totalLimitedPackingNumber_of_isTotalLimitedPacking (hB.anti hGH)

/-- Graph isomorphisms preserve the total $k$-limited packing number. -/
theorem Iso.totalLimitedPackingNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.totalLimitedPackingNumber k = H.totalLimitedPackingNumber k := by
  rw [totalLimitedPackingNumber_def, totalLimitedPackingNumber_def]
  congr 1; ext m
  refine ⟨fun ⟨B, hB, hc⟩ ↦ ⟨B.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨B, hB, hc⟩ ↦ ⟨B.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isTotalLimitedPacking_image_iff k (B : Set V)).mpr hB
  · simpa [Finset.coe_map] using (e.symm.isTotalLimitedPacking_image_iff k (B : Set W)).mpr hB

/-- The total $k$-limited packing number is additive over binary disjoint sums:
$L_{k,t}(G \oplus H) = L_{k,t}(G) + L_{k,t}(H)$. -/
theorem totalLimitedPackingNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (k : ℕ) :
    (G ⊕g H).totalLimitedPackingNumber k =
      G.totalLimitedPackingNumber k + H.totalLimitedPackingNumber k := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hcard⟩ :=
      (G ⊕g H).exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber k
    have hLR := (G.isTotalLimitedPacking_sum_iff H k (B : Set (V ⊕ W))).mp hB
    rw [show Sum.inl ⁻¹' (B : Set (V ⊕ W)) = (B.toLeft : Set V) from by ext; simp,
      show Sum.inr ⁻¹' (B : Set (V ⊕ W)) = (B.toRight : Set W) from by ext; simp] at hLR
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := B)]
    exact Nat.add_le_add (G.le_totalLimitedPackingNumber_of_isTotalLimitedPacking hLR.1)
      (H.le_totalLimitedPackingNumber_of_isTotalLimitedPacking hLR.2)
  · obtain ⟨B₁, hB₁, hc₁⟩ := G.exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber k
    obtain ⟨B₂, hB₂, hc₂⟩ := H.exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber k
    have hsum : (G ⊕g H).IsTotalLimitedPacking k
        ((B₁.disjSum B₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isTotalLimitedPacking_sum_iff]
      refine ⟨?_, ?_⟩ <;> [convert hB₁; convert hB₂] <;> ext <;> simp
    exact ((G ⊕g H).le_totalLimitedPackingNumber_of_isTotalLimitedPacking hsum).trans_eq'
      (by rw [Finset.card_disjSum, hc₁, hc₂])

/-- The total $k$-limited packing number is additive over finite indexed disjoint unions:
$L_{k,t}(\bigsqcup_i G_i) = \sum_i L_{k,t}(G_i)$. -/
theorem totalLimitedPackingNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) (k : ℕ) :
    (sigmaGraph G).totalLimitedPackingNumber k =
      ∑ i : ι, (G i).totalLimitedPackingNumber k := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hcard⟩ :=
      (sigmaGraph G).exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber k
    have hfib := (isTotalLimitedPacking_sigmaGraph_iff G k (B : Set (Σ i, W i))).mp hB
    have hsum : (Finset.univ.sigma fun i ↦
        B.preimage (Sigma.mk i) sigma_mk_injective.injOn) = B := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    calc
      (sigmaGraph G).totalLimitedPackingNumber k = B.card := hcard.symm
      _ = (Finset.univ.sigma fun i ↦
            B.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := by rw [hsum]
      _ = ∑ i : ι, (B.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := Finset.card_sigma _ _
      _ ≤ ∑ i : ι, (G i).totalLimitedPackingNumber k := Finset.sum_le_sum fun i _ ↦ by
            have hi := hfib i
            rw [preimage_sigmaMk_coe_finset] at hi
            exact (G i).le_totalLimitedPackingNumber_of_isTotalLimitedPacking hi
  · choose f hf hcard using fun i ↦
      (G i).exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber k
    have hpack : (sigmaGraph G).IsTotalLimitedPacking k
        ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) :=
      (isTotalLimitedPacking_sigmaGraph_iff G k _).mpr fun i ↦ by
        rw [preimage_sigmaMk_coe_sigma]
        exact hf i
    exact ((sigmaGraph G).le_totalLimitedPackingNumber_of_isTotalLimitedPacking hpack).trans_eq' <|
      by simp [Finset.card_sigma, hcard]

/-- The total $k$-limited packing number of a finite graph equals the sum across its connected
components. -/
theorem totalLimitedPackingNumber_eq_sum_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] (k : ℕ) :
    G.totalLimitedPackingNumber k =
      ∑ c : G.ConnectedComponent, (G.induce c.supp).totalLimitedPackingNumber k := by
  rw [G.connectedComponentSigmaIso.totalLimitedPackingNumber_eq k,
    totalLimitedPackingNumber_sigmaGraph]
  rfl

/-- Every finite graph satisfies $\min(|V|, k) \le L_{k,t}(G)$. -/
theorem min_card_le_totalLimitedPackingNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    min (Fintype.card V) k ≤ G.totalLimitedPackingNumber k :=
  (G.min_card_le_limitedPackingNumber k).trans
    (G.limitedPackingNumber_le_totalLimitedPackingNumber k)

/-- The total $k$-limited packing number of an edgeless graph is $|V|$ for every `k`. -/
theorem totalLimitedPackingNumber_bot [Fintype V] (k : ℕ) :
    (⊥ : SimpleGraph V).totalLimitedPackingNumber k = Fintype.card V :=
  le_antisymm ((⊥ : SimpleGraph V).totalLimitedPackingNumber_le_card k) <| by
    simpa using (⊥ : SimpleGraph V).le_totalLimitedPackingNumber_of_isTotalLimitedPacking
      (B := Finset.univ) fun v ↦ by simp

/-- The total $k$-limited packing number of a complete graph is $|V|$ if $|V| \le k + 1$ and `k`
otherwise. -/
theorem totalLimitedPackingNumber_top [Fintype V] (k : ℕ) :
    (⊤ : SimpleGraph V).totalLimitedPackingNumber k =
      if Fintype.card V ≤ k + 1 then Fintype.card V else k := by
  classical
  split_ifs with hcard
  · refine le_antisymm ((⊤ : SimpleGraph V).totalLimitedPackingNumber_le_card k) ?_
    have huniv :
        (⊤ : SimpleGraph V).IsTotalLimitedPacking k ((Finset.univ : Finset V) : Set V) := fun v ↦ by
      have hinter : (⊤ : SimpleGraph V).neighborSet v ∩ ((Finset.univ : Finset V) : Set V) =
          ((Finset.univ.erase v : Finset V) : Set V) := by ext; simp [ne_comm]
      rw [hinter, Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ]
      exact Nat.cast_le.mpr (Nat.sub_le_iff_le_add.mpr (by omega))
    simpa using (⊤ : SimpleGraph V).le_totalLimitedPackingNumber_of_isTotalLimitedPacking huniv
  · refine le_antisymm ?_ (by simpa [show k ≤ Fintype.card V by omega] using
        (⊤ : SimpleGraph V).min_card_le_totalLimitedPackingNumber k)
    obtain ⟨B, hB, hc⟩ :=
      (⊤ : SimpleGraph V).exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber k
    rw [← hc]
    by_cases hBuniv : B = Finset.univ
    · exfalso
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
      have hv := hB v
      have hinter : (⊤ : SimpleGraph V).neighborSet v ∩ (B : Set V) =
          ((Finset.univ.erase v : Finset V) : Set V) := by ext; simp [hBuniv, ne_comm]
      rw [hinter, Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ] at hv
      have hle : Fintype.card V - 1 ≤ k := Nat.cast_le.mp hv
      omega
    · have hex : ∃ v : V, v ∉ B := by
        by_contra hno; push Not at hno; exact hBuniv (Finset.eq_univ_iff_forall.mpr hno)
      obtain ⟨v, hv⟩ := hex
      have hBv := hB v
      have hinter : (⊤ : SimpleGraph V).neighborSet v ∩ (B : Set V) = (B : Set V) :=
        Set.inter_eq_right.mpr fun w hw hweq ↦ hv (by simpa [hweq] using hw)
      rw [hinter, Set.encard_coe_eq_coe_finsetCard] at hBv
      exact Nat.cast_le.mp hBv

/-- If $\deg_G(v) \le k$ for every vertex $v$, then $L_{k,t}(G) = |V|$. -/
theorem totalLimitedPackingNumber_of_forall_degree_le [Fintype V] {G : SimpleGraph V}
    [LocallyFinite G] {k : ℕ} (h : ∀ v : V, G.degree v ≤ k) :
    G.totalLimitedPackingNumber k = Fintype.card V := by
  refine le_antisymm (G.totalLimitedPackingNumber_le_card k) ?_
  have huniv : G.IsTotalLimitedPacking k ((Finset.univ : Finset V) : Set V) := fun v ↦ by
    rw [Finset.coe_univ, Set.inter_univ, encard_neighborSet]
    exact Nat.cast_le.mpr (h v)
  simpa using G.le_totalLimitedPackingNumber_of_isTotalLimitedPacking huniv

/-- $L_{0,t}(G)$ equals the number of isolated vertices of `G`. -/
theorem totalLimitedPackingNumber_zero [Fintype V] (G : SimpleGraph V)
    [Fintype {v : V // v ∉ G.support}] :
    G.totalLimitedPackingNumber 0 = Fintype.card {v : V // v ∉ G.support} := by
  classical
  let isoSet : Finset V := Finset.univ.filter (· ∉ G.support)
  have hiso_card : isoSet.card = Fintype.card {v : V // v ∉ G.support} := by
    convert (Fintype.card_subtype (fun v : V ↦ v ∉ G.support)).symm
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hcard⟩ := G.exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber 0
    have hsub : B ⊆ isoSet := fun v hv ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, (G.isTotalLimitedPacking_zero_iff (B : Set V)).mp hB v hv⟩
    exact hcard ▸ (Finset.card_le_card hsub).trans_eq hiso_card
  · have hIso : G.IsTotalLimitedPacking 0 (isoSet : Set V) :=
      (G.isTotalLimitedPacking_zero_iff (isoSet : Set V)).mpr fun v hv ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    exact hiso_card ▸ G.le_totalLimitedPackingNumber_of_isTotalLimitedPacking hIso

/-- Decomposition of $L_{k,t}(G)$ into the support induced subgraph and isolated vertices for
all `k`. -/
theorem totalLimitedPackingNumber_eq_induce_support_add [Fintype V] (G : SimpleGraph V)
    [Fintype G.support] [Fintype {v : V // v ∉ G.support}] (k : ℕ) :
    G.totalLimitedPackingNumber k =
      (G.induce G.support).totalLimitedPackingNumber k +
        Fintype.card {v : V // v ∉ G.support} := by
  rw [← (supportSumBotIso G).totalLimitedPackingNumber_eq k, totalLimitedPackingNumber_sum,
    totalLimitedPackingNumber_bot]

/-- In any isolate-free finite graph, $L_{k,t}(G) \le k\,\gamma_t(G)$. -/
theorem totalLimitedPackingNumber_le_mul_totalDominationNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) (k : ℕ) :
    G.totalLimitedPackingNumber k ≤ k * totalDominationNumber G := by
  classical
  obtain ⟨B, hB, hBcard⟩ := G.exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber k
  obtain ⟨D, hD, hDcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
  have hsub : B ⊆ D.biUnion fun d ↦ G.neighborFinset d ∩ B := by
    intro b hb
    obtain ⟨d, hd, hbd⟩ := hD b
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset d b).mpr hbd.symm, hb⟩⟩
  calc
    G.totalLimitedPackingNumber k = B.card := hBcard.symm
    _ ≤ (D.biUnion fun d ↦ G.neighborFinset d ∩ B).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ D, (G.neighborFinset d ∩ B).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ D, k := Finset.sum_le_sum fun d _ ↦
      (G.isTotalLimitedPacking_coe_iff_card_inter k B).mp hB d
    _ = k * totalDominationNumber G := by simp [hDcard, Nat.mul_comm]

/-- Incrementing `k` increases $L_{k,t}(G)$ by at least `1` whenever $L_{k,t}(G) < |V|$:
$\min(L_{k,t}(G) + 1, |V|) \le L_{k+1,t}(G)$. -/
theorem min_totalLimitedPackingNumber_add_one_le_totalLimitedPackingNumber_succ [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    min (G.totalLimitedPackingNumber k + 1) (Fintype.card V) ≤
      G.totalLimitedPackingNumber (k + 1) := by
  classical
  obtain ⟨B, hB, hcard⟩ := G.exists_isTotalLimitedPacking_card_eq_totalLimitedPackingNumber k
  by_cases hBuniv : B = Finset.univ
  · have hcardUniv : G.totalLimitedPackingNumber k = Fintype.card V :=
      hcard.symm.trans (hBuniv ▸ Finset.card_univ)
    rw [hcardUniv, min_eq_right (Nat.le_succ _)]
    exact hcardUniv ▸ G.totalLimitedPackingNumber_mono_right (Nat.le_succ k)
  · have hex : ∃ u : V, u ∉ B := by
      by_contra hno; push Not at hno; exact hBuniv (Finset.eq_univ_iff_forall.mpr hno)
    obtain ⟨u, hu⟩ := hex
    have hB' : G.IsTotalLimitedPacking (k + 1) ((insert u B : Finset V) : Set V) := fun v ↦ by
      rw [Finset.coe_insert]
      have hsub : G.neighborSet v ∩ insert u (B : Set V) ⊆ insert u (G.neighborSet v ∩ B) :=
        fun _ hw ↦ hw.2.elim (· ▸ Set.mem_insert _ _)
          (fun hwB ↦ Set.mem_insert_of_mem _ ⟨hw.1, hwB⟩)
      calc
        (G.neighborSet v ∩ insert u (B : Set V)).encard
            ≤ (insert u (G.neighborSet v ∩ B)).encard := Set.encard_le_encard hsub
        _ ≤ (G.neighborSet v ∩ B).encard + 1 := Set.encard_insert_le _ _
        _ ≤ (k : ℕ∞) + 1 := add_le_add (hB v) le_rfl
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    exact (min_le_left _ _).trans <|
      (hcard ▸ Finset.card_insert_of_notMem hu ▸
        G.le_totalLimitedPackingNumber_of_isTotalLimitedPacking hB')

/-! ### 5. Open-Packing and Total `1`-Limited Bridges -/

/-- Open packings coincide with open-neighborhood `1`-total limited packings. -/
theorem isOpenPacking_iff_isTotalLimitedPacking_one (G : SimpleGraph V) (B : Set V) :
    G.IsOpenPacking B ↔ G.IsTotalLimitedPacking 1 B := by
  rw [isOpenPacking_iff, isTotalLimitedPacking_iff]
  simp only [Nat.cast_one, Set.encard_le_one_iff, Set.mem_inter_iff, mem_neighborSet]
  refine ⟨fun h w u v ⟨hwu, hu⟩ ⟨hwv, hv⟩ ↦ by_contra fun hne ↦
      Set.disjoint_left.mp (h hu hv hne) hwu.symm hwv.symm,
    fun h u hu v hv hne ↦ Set.disjoint_left.mpr fun w hwu hwv ↦ hne <|
      h w u v ⟨(G.mem_neighborSet u w).mp hwu |>.symm, hu⟩
        ⟨(G.mem_neighborSet v w).mp hwv |>.symm, hv⟩⟩

/-- A vertex set `B` is an open packing in `G ⊕g H` iff its left and right preimages are open
packings in `G` and `H`. -/
theorem isOpenPacking_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (B : Set (V ⊕ W)) :
    (G ⊕g H).IsOpenPacking B ↔
      G.IsOpenPacking (Sum.inl ⁻¹' B) ∧ H.IsOpenPacking (Sum.inr ⁻¹' B) := by
  simp only [isOpenPacking_iff_isTotalLimitedPacking_one, isTotalLimitedPacking_sum_iff]

/-- The open packing number coincides with the total `1`-limited packing number:
$\rho_o(G) = L_{1,t}(G)$. -/
theorem openPackingNumber_eq_totalLimitedPackingNumber_one [Fintype V] (G : SimpleGraph V) :
    G.openPackingNumber = G.totalLimitedPackingNumber 1 := by
  rw [openPackingNumber_def, totalLimitedPackingNumber_def]
  congr 1; ext; simp only [isOpenPacking_iff_isTotalLimitedPacking_one]

/-- The open packing number is additive over binary disjoint sums:
$\rho_o(G \oplus H) = \rho_o(G) + \rho_o(H)$. -/
theorem openPackingNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).openPackingNumber = G.openPackingNumber + H.openPackingNumber := by
  simp only [openPackingNumber_eq_totalLimitedPackingNumber_one, totalLimitedPackingNumber_sum]

/-- The open packing number of a complete graph is $|V|$ when $|V| \le 2$ and `1` otherwise. -/
theorem openPackingNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).openPackingNumber = if Fintype.card V ≤ 2 then Fintype.card V else 1 := by
  rw [openPackingNumber_eq_totalLimitedPackingNumber_one, totalLimitedPackingNumber_top]

/-- Strict-inequality witness: $\rho(C_4) = 1 < 2 \le \rho_o(C_4)$. -/
theorem packingNumber_lt_openPackingNumber_cycleGraph_four :
    (cycleGraph 4).packingNumber < (cycleGraph 4).openPackingNumber := by
  rw [packingNumber_cycleGraph_four]
  have hB : (cycleGraph 4).IsOpenPacking (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by decide
  have hle := (cycleGraph 4).openPackingNumber_le_of_isOpenPacking hB
  have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  omega

/-! ### 7. $k$-Limited Packing Partitions -/

/-- A finite partition `P` of `Finset.univ` is a **$k$-limited packing partition** of `G` if
every part of `P` is a $k$-limited packing in `G`. -/
def IsLimitedPackingPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ B ∈ P.parts, G.IsLimitedPacking k (B : Set V)

lemma isLimitedPackingPartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (P : Finpartition (Finset.univ : Finset V)) :
    G.IsLimitedPackingPartition k P = (∀ B ∈ P.parts, G.IsLimitedPacking k (B : Set V)) := by
  rfl

@[grind =]
lemma isLimitedPackingPartition_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (P : Finpartition (Finset.univ : Finset V)) :
    G.IsLimitedPackingPartition k P ↔ ∀ B ∈ P.parts, G.IsLimitedPacking k (B : Set V) :=
  Iff.rfl

/-- The **$k$-limited packing partition number** $\chi_{\times k}(G)$ of a finite graph `G`: the
minimum number of parts in a $k$-limited packing partition of `V` (defaulting to `0` if `k = 0`
on a nonempty vertex type). -/
noncomputable def limitedPackingPartitionNumber [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) : ℕ :=
  sInf {m | ∃ P : Finpartition (Finset.univ : Finset V),
    G.IsLimitedPackingPartition k P ∧ P.parts.card = m}

lemma limitedPackingPartitionNumber_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) :
    G.limitedPackingPartitionNumber k =
      sInf {m | ∃ P : Finpartition (Finset.univ : Finset V),
        G.IsLimitedPackingPartition k P ∧ P.parts.card = m} := by rfl

private lemma bot_isLimitedPackingPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    G.IsLimitedPackingPartition k (⊥ : Finpartition (Finset.univ : Finset V)) := by
  intro B hB; rw [Finpartition.mem_bot_iff] at hB
  obtain ⟨v, -, rfl⟩ := hB; simpa using G.isLimitedPacking_singleton hk v

/-- For every `1 ≤ k`, every finite graph admits a $k$-limited packing partition achieving
`limitedPackingPartitionNumber`. -/
theorem exists_isLimitedPackingPartition_card_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      G.IsLimitedPackingPartition k P ∧ P.parts.card = G.limitedPackingPartitionNumber k :=
  limitedPackingPartitionNumber_def G k ▸ Nat.sInf_mem
    (s := {m | ∃ P : Finpartition (Finset.univ : Finset V),
      G.IsLimitedPackingPartition k P ∧ P.parts.card = m})
    ⟨_, ⊥, G.bot_isLimitedPackingPartition hk, rfl⟩

lemma limitedPackingPartitionNumber_le_of_isLimitedPackingPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : G.IsLimitedPackingPartition k P) :
    G.limitedPackingPartitionNumber k ≤ P.parts.card :=
  limitedPackingPartitionNumber_def G k ▸ Nat.sInf_le ⟨P, hP, rfl⟩

lemma limitedPackingPartitionNumber_le_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) : G.limitedPackingPartitionNumber k ≤ Fintype.card V :=
  (G.limitedPackingPartitionNumber_le_of_isLimitedPackingPartition
    (G.bot_isLimitedPackingPartition hk)).trans_eq
    (by rw [Finpartition.card_bot, Finset.card_univ])

@[simp]
lemma limitedPackingPartitionNumber_of_isEmpty [Fintype V] [DecidableEq V] [IsEmpty V]
    (G : SimpleGraph V) (k : ℕ) : G.limitedPackingPartitionNumber k = 0 := by
  let P : Finpartition (Finset.univ : Finset V) :=
    (Finpartition.empty (Finset V)).copy Finset.univ_eq_empty.symm
  have hP : G.IsLimitedPackingPartition k P := fun B hB ↦ by simp [P] at hB
  exact Nat.eq_zero_of_le_zero
    ((G.limitedPackingPartitionNumber_le_of_isLimitedPackingPartition hP).trans_eq (by simp [P]))

@[simp]
theorem limitedPackingPartitionNumber_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.limitedPackingPartitionNumber 0 = 0 := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · exact G.limitedPackingPartitionNumber_of_isEmpty 0
  · rw [limitedPackingPartitionNumber_def]
    have hempty : {m | ∃ P : Finpartition (Finset.univ : Finset V),
        G.IsLimitedPackingPartition 0 P ∧ P.parts.card = m} = ∅ := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro P hP _
      obtain ⟨B, hB⟩ := P.parts_nonempty Finset.univ_nonempty.ne_empty
      exact P.ne_empty hB (Finset.coe_eq_empty.mp ((G.isLimitedPacking_zero_iff (B : Set V)).mp
        (hP B hB)))
    rw [hempty, Nat.sInf_empty]

/-- Every nonempty finite graph has $\chi_{\times k}(G) \ge 1$ for `1 ≤ k`. -/
theorem one_le_limitedPackingPartitionNumber [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ G.limitedPackingPartitionNumber k := by
  obtain ⟨P, _, hcard⟩ := G.exists_isLimitedPackingPartition_card_eq hk
  exact hcard ▸ Finset.card_pos.mpr (P.parts_nonempty Finset.univ_nonempty.ne_empty)

/-- Product lower bound relating vertex count, $k$-limited packing partition number, and
$k$-limited packing number for `1 ≤ k`: $|V| \le \chi_{\times k}(G) \cdot L_k(G)$. -/
theorem card_le_limitedPackingPartitionNumber_mul_limitedPackingNumber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card V ≤ G.limitedPackingPartitionNumber k * G.limitedPackingNumber k := by
  obtain ⟨P, hP, hcard⟩ := G.exists_isLimitedPackingPartition_card_eq hk
  calc
    Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = ∑ B ∈ P.parts, B.card := P.sum_card_parts.symm
    _ ≤ ∑ _B ∈ P.parts, G.limitedPackingNumber k :=
      Finset.sum_le_sum fun B hB ↦ G.le_limitedPackingNumber_of_isLimitedPacking (hP B hB)
    _ = G.limitedPackingPartitionNumber k * G.limitedPackingNumber k := by simp [hcard]

/-- `limitedPackingPartitionNumber` is monotone under spanning subgraph inclusions. -/
theorem limitedPackingPartitionNumber_mono_graph [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} (hGH : G ≤ H) (k : ℕ) :
    G.limitedPackingPartitionNumber k ≤ H.limitedPackingPartitionNumber k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨P, hP, hcard⟩ := H.exists_isLimitedPackingPartition_card_eq hk
    exact (G.limitedPackingPartitionNumber_le_of_isLimitedPackingPartition
      fun B hB ↦ (hP B hB).anti hGH).trans_eq hcard

/-- `limitedPackingPartitionNumber` is antitone in `k` for `1 ≤ k`. -/
theorem limitedPackingPartitionNumber_anti_right [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k ℓ : ℕ} (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) :
    G.limitedPackingPartitionNumber ℓ ≤ G.limitedPackingPartitionNumber k := by
  obtain ⟨P, hP, hcard⟩ := G.exists_isLimitedPackingPartition_card_eq hk
  exact (G.limitedPackingPartitionNumber_le_of_isLimitedPackingPartition
    fun B hB ↦ (hP B hB).mono_right hkℓ).trans_eq hcard

/-- Pulling back a $k$-limited packing partition along an injective graph homomorphism yields
$\chi_{\times k}(H) \le \chi_{\times k}(G)$. -/
theorem limitedPackingPartitionNumber_le_of_hom [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G)
    (hf : Function.Injective f) (k : ℕ) :
    H.limitedPackingPartitionNumber k ≤ G.limitedPackingPartitionNumber k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨P, hP, hcard⟩ := G.exists_isLimitedPackingPartition_card_eq hk
    let pre : Finset V → Finset W := fun B ↦ Finset.univ.filter (fun w ↦ f w ∈ B)
    let parts' : Finset (Finset W) := (P.parts.image pre).filter Finset.Nonempty
    have hsupIndep : parts'.SupIndep id := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro A₁ hA₁ A₂ hA₂ hne
      obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA₁).1
      obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA₂).1
      have hBne : B₁ ≠ B₂ := fun heq ↦ hne (heq ▸ rfl)
      refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        Finset.disjoint_left.mp (P.disjoint hB₁ hB₂ hBne)
          (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
    have hsup : parts'.sup id = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun w ↦ ?_
      have hmem : f w ∈ P.parts.sup id := P.sup_parts.symm ▸ Finset.mem_univ (f w)
      obtain ⟨B, hB, hfw⟩ := Finset.mem_sup.mp hmem
      have hpre_mem : w ∈ pre B := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hfw⟩
      have hparts_mem : pre B ∈ parts' := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem pre hB, ⟨w, hpre_mem⟩⟩
      exact Finset.mem_sup.mpr ⟨pre B, hparts_mem, hpre_mem⟩
    have hbot : (⊥ : Finset W) ∉ parts' := fun hmem ↦
      Finset.not_nonempty_empty (Finset.mem_filter.mp hmem).2
    let Q : Finpartition (Finset.univ : Finset W) := ⟨parts', hsupIndep, hsup, hbot⟩
    have hQ : H.IsLimitedPackingPartition k Q := by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
      have hcoe : (pre B : Set W) = f ⁻¹' (B : Set V) := by ext; simp [pre]
      rw [hcoe]
      exact (hP B hB).preimage_hom f hf
    calc
      H.limitedPackingPartitionNumber k ≤ Q.parts.card :=
        H.limitedPackingPartitionNumber_le_of_isLimitedPackingPartition hQ
      _ ≤ (P.parts.image pre).card := Finset.card_filter_le _ _
      _ ≤ P.parts.card := Finset.card_image_le
      _ = G.limitedPackingPartitionNumber k := hcard

private def mapFinpartitionUniv [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (P : Finpartition (Finset.univ : Finset V)) :
    Finpartition (Finset.univ : Finset W) :=
  (P.map (finsetMapOrderIso e)).copy <| by
    ext w
    simp only [finsetMapOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Finset.mem_map,
      Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨e.symm w, e.apply_symm_apply w⟩

private lemma isLimitedPackingPartition_map [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    {P : Finpartition (Finset.univ : Finset V)} (hP : G.IsLimitedPackingPartition k P) :
    H.IsLimitedPackingPartition k (mapFinpartitionUniv e.toEquiv P) := by
  intro B' hB'
  rw [mapFinpartitionUniv, Finpartition.copy_parts, Finpartition.parts_map] at hB'
  rcases Finset.mem_map.mp hB' with ⟨B, hB, rfl⟩
  have hcoe : (((finsetMapOrderIso e.toEquiv) B : Finset W) : Set W) = e '' (B : Set V) := by
    ext; simp [finsetMapOrderIso]
  change H.IsLimitedPacking k (((finsetMapOrderIso e.toEquiv) B : Finset W) : Set W)
  rw [hcoe]
  exact (e.isLimitedPacking_image_iff k (B : Set V)).mpr (hP B hB)

/-- Graph isomorphisms preserve the $k$-limited packing partition number. -/
theorem Iso.limitedPackingPartitionNumber_eq [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.limitedPackingPartitionNumber k = H.limitedPackingPartitionNumber k := by
  rw [limitedPackingPartitionNumber_def, limitedPackingPartitionNumber_def]
  congr 1; ext m
  exact ⟨fun ⟨P, hP, hc⟩ ↦ ⟨mapFinpartitionUniv e.toEquiv P, isLimitedPackingPartition_map e hP,
      by simpa [mapFinpartitionUniv] using hc⟩,
    fun ⟨Q, hQ, hc⟩ ↦ ⟨mapFinpartitionUniv e.symm.toEquiv Q,
      isLimitedPackingPartition_map e.symm hQ, by simpa [mapFinpartitionUniv] using hc⟩⟩

/-- For a nonempty graph and `1 ≤ k`, $\chi_{\times k}(G) = 1$ iff $\deg_G(v) + 1 \le k$ for
every vertex $v$. -/
theorem limitedPackingPartitionNumber_eq_one_iff [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [LocallyFinite G] {k : ℕ} (hk : 1 ≤ k) :
    G.limitedPackingPartitionNumber k = 1 ↔ ∀ v : V, G.degree v + 1 ≤ k := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨P, hP, hcard⟩ := G.exists_isLimitedPackingPartition_card_eq hk
    obtain ⟨B, hBparts⟩ := Finset.card_eq_one.mp (h ▸ hcard)
    have hBuniv : B = Finset.univ := by simpa [hBparts] using P.biUnion_parts
    have hBv := hP B (hBparts ▸ Finset.mem_singleton_self B) v
    rw [hBuniv, Finset.coe_univ, Set.inter_univ, closedNeighborSet_def,
      Set.encard_insert_of_notMem (G.loopless.irrefl v), encard_neighborSet] at hBv
    exact_mod_cast hBv
  · refine le_antisymm ?_ (G.one_le_limitedPackingPartitionNumber hk)
    let P : Finpartition (Finset.univ : Finset V) :=
      Finpartition.indiscrete Finset.univ_nonempty.ne_empty
    have hP : G.IsLimitedPackingPartition k P := fun B hB v ↦ by
      have hBeq : B = Finset.univ := by simpa [P] using hB
      rw [hBeq, Finset.coe_univ, Set.inter_univ, closedNeighborSet_def,
        Set.encard_insert_of_notMem (G.loopless.irrefl v), encard_neighborSet]
      exact_mod_cast h v
    exact (G.limitedPackingPartitionNumber_le_of_isLimitedPackingPartition hP).trans_eq
      (by simp [P])

end SimpleGraph
