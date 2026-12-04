module

public import PaperLib.Combinatorics.HypergraphRegularity.AddressPartition
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicRegularity
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicSimplexCounting

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equitable Polyadic Partition Families, Complex Regularity, and Address Bijections

Core definitions and counting theory for equitable and exact-equitable polyadic partition families
on canonical `TauCeti.PartitePartitionFamily k a V`, their equivalence with partite-complex
regularity, perfect regularity and density partitions, and simplex-counting bijectivity of address
maps. Re-exported publicly by `PaperLib.Combinatorics.HypergraphRegularity.EquitablePartition`.

## Main declarations

* Finpartition bridge & polyad regularity calculus: `PartitePartitionFamily.finpartition`,
  `PartitePartitionFamily.truncate`, `isPolyadRegular_finpartition_iff_isPolyadicRegular`,
  `IsPolyadRegular.slice_one`, `IsPolyadRegular.density_shift`, `IsPolyadRegular.to_selfRegular`.
* Equitable & regular predicates: `PartitePartitionFamily.IsEquitable`,
  `PartitePartitionFamily.IsExactEquitable`, `PartitePartitionFamily.setComplex`,
  `PartitePartitionFamily.isEquitable_regularity_iff_setComplex`,
  `PartitePartitionFamily.IsEquitable.card_sdiff_crossEdgesOf_le`,
  `PartitePartitionFamily.IsPerfectlyRegular`, `PartitePartitionFamily.IsDensityPartition`,
  `PartitePartitionFamily.isPerfectlyRegular_iff_exists_isDensityPartition`.
* Address-space bijections & counting: `PartitePartitionFamily.exists_eps_all_nonemptyAddresses`.
-/

public section

open Finset

namespace TauCeti

/-! ### Polyad regularity calculus -/

section PolyadRegularityCalculus

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Density-shift stability for `IsPolyadRegular`. -/
theorem IsPolyadRegular.density_shift {P₁ : Finpartition (univ : Finset V)} {j r : ℕ}
    {δ d d' η : ℝ} {H G : Finset (Finset V)} (hreg : IsPolyadRegular P₁ j δ d r H G)
    (hη : 0 ≤ η) (hdd' : |d - d'| ≤ η) : IsPolyadRegular P₁ j (δ + η) d' r H G := by
  rw [isPolyadRegular_iff] at hreg ⊢; intro Q hQ hpos hge
  have hQ' := hreg Q hQ hpos <|
    (mul_le_mul_of_nonneg_right (by linarith : δ ≤ δ + η) (Nat.cast_nonneg _)).trans hge
  linarith [abs_sub_le ((#(H ∩ univ.biUnion fun s ↦ polyadSupportedCliques P₁ j (Q s)) : ℝ) /
    (#(univ.biUnion fun s ↦ polyadSupportedCliques P₁ j (Q s)) : ℝ)) d d']

/-- Dense sub-polyad restriction (`r = 1`): if `H` is `(δ, d, 1)`-polyad-regular on `G`,
`G' ⊆ G`, and `α₀ * #K_j(G) ≤ #K_j(G')` (`0 < α₀ ≤ 1`), then `H` is `(δ / α₀, d, 1)`-regular
on `G'`. -/
theorem IsPolyadRegular.slice_one {P₁ : Finpartition (univ : Finset V)} {j : ℕ} {δ d α₀ : ℝ}
    {H G G' : Finset (Finset V)} (hreg : IsPolyadRegular P₁ j δ d 1 H G) (hδ : 0 ≤ δ)
    (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1) (hG' : G' ⊆ G)
    (hK' : α₀ * (#(polyadSupportedCliques P₁ j G) : ℝ) ≤ (#(polyadSupportedCliques P₁ j G') : ℝ)) :
    IsPolyadRegular P₁ j (δ / α₀) d 1 H G' := by
  rw [isPolyadRegular_one_iff] at hreg ⊢; intro Q hQ hpos hge
  have hgeG : δ * (#(polyadSupportedCliques P₁ j G) : ℝ) ≤
      (#(polyadSupportedCliques P₁ j Q) : ℝ) := calc
    δ * (#(polyadSupportedCliques P₁ j G) : ℝ)
        = (δ / α₀) * (α₀ * (#(polyadSupportedCliques P₁ j G) : ℝ)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hα0.ne']
    _ ≤ (δ / α₀) * (#(polyadSupportedCliques P₁ j G') : ℝ) :=
          mul_le_mul_of_nonneg_left hK' (div_nonneg hδ hα0.le)
    _ ≤ (#(polyadSupportedCliques P₁ j Q) : ℝ) := hge
  exact (hreg Q (hQ.trans hG') hpos hgeG).trans ((le_div_iff₀ hα0).mpr (by nlinarith))

/-- Sharp density closeness for `IsPolyadRegular` (`r = 1`, `δ ≤ 1`, nonempty cliques). -/
theorem IsPolyadRegular.abs_density_sub_le {P₁ : Finpartition (univ : Finset V)} {j : ℕ}
    {δ d : ℝ} {H G : Finset (Finset V)} (hreg : IsPolyadRegular P₁ j δ d 1 H G)
    (hK : (polyadSupportedCliques P₁ j G).Nonempty) (hδ1 : δ ≤ 1) :
    |(#(H ∩ polyadSupportedCliques P₁ j G) : ℝ) / (#(polyadSupportedCliques P₁ j G) : ℝ) - d| ≤
      δ :=
  isPolyadRegular_one_iff.mp hreg G Subset.rfl (card_pos.mpr hK) <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg _)

/-- Every `(δ, d, 1)`-polyad-regular hypergraph (`0 ≤ δ ≤ 1`, nonempty cliques) is
`(2 * δ, 1)`-polyad-self-regular. -/
theorem IsPolyadRegular.to_selfRegular {P₁ : Finpartition (univ : Finset V)} {j : ℕ} {δ d : ℝ}
    {H G : Finset (Finset V)} (hreg : IsPolyadRegular P₁ j δ d 1 H G)
    (hK : (polyadSupportedCliques P₁ j G).Nonempty) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsPolyadSelfRegular P₁ j (2 * δ) 1 H G := by
  have hdG := hreg.abs_density_sub_le hK hδ1
  rw [isPolyadSelfRegular_iff, isPolyadRegular_one_iff]; intro Q hQ hpos hge
  have hQ' := isPolyadRegular_one_iff.mp hreg Q hQ hpos <|
    (mul_le_mul_of_nonneg_right (by linarith : δ ≤ 2 * δ) (Nat.cast_nonneg _)).trans hge
  linarith [abs_sub_le ((#(H ∩ polyadSupportedCliques P₁ j Q) : ℝ) /
      (#(polyadSupportedCliques P₁ j Q) : ℝ)) d
      ((#(H ∩ polyadSupportedCliques P₁ j G) : ℝ) / (#(polyadSupportedCliques P₁ j G) : ℝ)),
    abs_sub_comm d
      ((#(H ∩ polyadSupportedCliques P₁ j G) : ℝ) / (#(polyadSupportedCliques P₁ j G) : ℝ))]

end PolyadRegularityCalculus

/-! ### Finpartition bridge, truncation, equitable and regular partition families -/

namespace AddressSpace

/-- Cast the cluster-count parameter `ℓ₁` of an `AddressSpace` along an equality `ℓ₁ = ℓ₂`. -/
def castEll {a : ℕ → ℕ} {ℓ₁ ℓ₂ r : ℕ} (h : ℓ₁ = ℓ₂) (x : AddressSpace a ℓ₁ r) :
    AddressSpace a ℓ₂ r where
  clusters := x.clusters
  card_clusters := h ▸ x.card_clusters
  label := x.label
  label_lt := x.label_lt
  label_eq_zero := x.label_eq_zero

@[simp, grind =] lemma castEll_clusters {a : ℕ → ℕ} {ℓ₁ ℓ₂ r : ℕ} (h : ℓ₁ = ℓ₂)
    (x : AddressSpace a ℓ₁ r) : (x.castEll h).clusters = x.clusters := by rfl

@[simp, grind =] lemma castEll_label {a : ℕ → ℕ} {ℓ₁ ℓ₂ r : ℕ} (h : ℓ₁ = ℓ₂)
    (x : AddressSpace a ℓ₁ r) (j : ℕ) (Λ : Finset (Fin (a 1))) :
    (x.castEll h).label j Λ = x.label j Λ := by rfl

lemma castEll_castEll {a : ℕ → ℕ} {ℓ₁ ℓ₂ ℓ₃ r : ℕ} (h₁ : ℓ₁ = ℓ₂) (h₂ : ℓ₂ = ℓ₃)
    (x : AddressSpace a ℓ₁ r) : (x.castEll h₁).castEll h₂ = x.castEll (h₁.trans h₂) :=
  AddressSpace.ext rfl rfl

@[simp] lemma castEll_refl {a : ℕ → ℕ} {ℓ r : ℕ} (x : AddressSpace a ℓ r) :
    x.castEll rfl = x := AddressSpace.ext rfl rfl

end AddressSpace

namespace PartitePartitionFamily

section BasicAPI

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {a : ℕ → ℕ}

/-- The canonical `Finpartition (univ : Finset V)` formed by the clusters of `P`. -/
def finpartition (P : PartitePartitionFamily k a V) : Finpartition (univ : Finset V) where
  parts := univ.image P.cluster
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hA _ hB hneAB ↦ by
    rcases mem_image.mp hA with ⟨s, _, rfl⟩; rcases mem_image.mp hB with ⟨t, _, rfl⟩
    exact P.cluster_disjoint fun h ↦ hneAB (congrArg P.cluster h)
  sup_parts := by
    ext v; simp only [mem_sup, id_eq, mem_image, mem_univ, true_and, iff_true]
    rcases mem_biUnion.mp (P.cluster_cover.symm ▸ mem_univ v) with ⟨s, _, hs⟩
    exact ⟨P.cluster s, ⟨s, rfl⟩, hs⟩
  bot_notMem := fun h ↦ let ⟨s, _, hs⟩ := mem_image.mp h
    (P.cluster_nonempty s).ne_empty (hs.trans bot_eq_empty)

@[simp, grind =] lemma finpartition_parts (P : PartitePartitionFamily k a V) :
    P.finpartition.parts = univ.image P.cluster := by rfl

lemma cluster_injective (P : PartitePartitionFamily k a V) : Function.Injective P.cluster :=
  fun s _ h ↦ by_contra fun hne ↦ let ⟨_, hv⟩ := P.cluster_nonempty s
    Finset.disjoint_left.mp (P.cluster_disjoint hne) hv (h ▸ hv)

@[grind =] lemma card_finpartition_parts (P : PartitePartitionFamily k a V) :
    #P.finpartition.parts = a 1 := by
  rw [finpartition_parts, card_image_of_injective _ P.cluster_injective, card_univ]
  exact Fintype.card_fin _

lemma crossEdges_finpartition (P : PartitePartitionFamily k a V) (j : ℕ) :
    crossEdges P.finpartition j = crossEdgesOf P.cluster j := by
  ext e; simp [mem_crossEdges]

lemma polyadSupportedCliques_finpartition (P : PartitePartitionFamily k a V) (j : ℕ)
    (G : Finset (Finset V)) :
    polyadSupportedCliques P.finpartition j G = crossCliquesOf P.cluster (j - 1) j G := by
  ext M; simp [mem_polyadSupportedCliques, mem_crossCliquesOf, P.crossEdges_finpartition]; tauto

lemma mem_polyads_iff (P : PartitePartitionFamily k a V) {j : ℕ} (hj : j ∈ Icc 1 (k - 1))
    {Phat : Finset (Finset V)} :
    Phat ∈ P.polyads j ↔ ∃ J ∈ crossEdgesOf P.cluster (j + 1), P.polyadOfSet j J = Phat := by
  obtain ⟨φ⟩ := P.exists_labelling; have hbij := φ.polyadOfAddress_bijOn hj
  constructor
  · intro hP; obtain ⟨x, hx, rfl⟩ := hbij.surjOn (mem_coe.mpr hP)
    rcases (φ.mem_nonemptyAddresses (mem_Icc.mp hj).2).mp (mem_coe.mp hx) with ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, (φ.polyadOfAddress_addressOfSet hj hJ).symm⟩
  · rintro ⟨J, hJ, rfl⟩; rw [← φ.polyadOfAddress_addressOfSet hj hJ]
    exact mem_coe.mp (hbij.mapsTo (mem_coe.mpr ((φ.mem_nonemptyAddresses _).mpr ⟨J, hJ, rfl⟩)))

lemma polyadOfSet_mem_polyads (P : PartitePartitionFamily k a V) {j : ℕ} (hj : j ∈ Icc 1 (k - 1))
    {J : Finset V} (hJ : J ∈ crossEdgesOf P.cluster (j + 1)) :
    P.polyadOfSet j J ∈ P.polyads j := (P.mem_polyads_iff hj).mpr ⟨J, hJ, rfl⟩

/-- For `3 ≤ j` and `G ⊆ crossEdgesOf P.cluster (j - 1)`, polyad regularity with respect to
`P.finpartition` is equivalent to `IsPolyadicRegular univ`. -/
theorem isPolyadRegular_finpartition_iff_isPolyadicRegular (P : PartitePartitionFamily k a V)
    {j r : ℕ} (hj : 3 ≤ j) {δ d : ℝ} {H G : Finset (Finset V)}
    (hG : G ⊆ crossEdgesOf P.cluster (j - 1)) :
    IsPolyadRegular P.finpartition j δ d r H G ↔ IsPolyadicRegular univ j δ d r H G := by
  have heq : ∀ Q ⊆ G, polyadSupportedCliques P.finpartition j Q =
      supportedCliques univ (j - 1) j Q := fun Q hQ ↦ by
    rw [P.polyadSupportedCliques_finpartition,
      crossCliquesOf_eq_supportedCliques (by omega) (by omega) (hQ.trans hG)]
  have hU_eq : ∀ Q : Fin r → Finset (Finset V), (∀ s, Q s ⊆ G) →
      (univ.biUnion fun s ↦ polyadSupportedCliques P.finpartition j (Q s)) =
        tupleSupportedCliques univ j r Q := fun Q hQ ↦ by
    ext M; simp only [mem_biUnion, mem_univ, true_and, mem_tupleSupportedCliques]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, heq _ (hQ s) ▸ hs⟩, fun ⟨s, hs⟩ ↦ ⟨s, (heq _ (hQ s)).symm ▸ hs⟩⟩
  simp only [isPolyadRegular_iff, isPolyadicRegular_iff, tupleRelativeDensity_def]
  exact ⟨fun h Q hQ hpos hge ↦ by
      rw [← hU_eq Q hQ] at hpos hge ⊢; rw [← heq G Subset.rfl] at hge; exact h Q hQ hpos hge,
    fun h Q hQ hpos hge ↦ by
      rw [hU_eq Q hQ] at hpos hge ⊢; rw [heq G Subset.rfl] at hge; exact h Q hQ hpos hge⟩

/-- Truncating a `PartitePartitionFamily (m + 1) a V` to levels `1..m - 1` (`2 ≤ m`). -/
def truncate {m : ℕ} (hm : 2 ≤ m) (Q : PartitePartitionFamily (m + 1) a V) :
    PartitePartitionFamily m a V where
  two_le_k := hm
  k_le_a1 := (Nat.le_succ m).trans Q.k_le_a1
  cluster := Q.cluster
  cluster_disjoint := Q.cluster_disjoint
  cluster_nonempty := Q.cluster_nonempty
  cluster_cover := Q.cluster_cover
  parts := Q.parts
  parts_nonempty j hj := Q.parts_nonempty j (Icc_subset_Icc_right (by omega) hj)
  parts_disjoint j hj := Q.parts_disjoint j (Icc_subset_Icc_right (by omega) hj)
  parts_cover j hj := Q.parts_cover j (Icc_subset_Icc_right (by omega) hj)
  parts_refines j hj := Q.parts_refines j (Icc_subset_Icc_right (by omega) hj)
  parts_card_in_polyad j hj := Q.parts_card_in_polyad j (Icc_subset_Icc_right (by omega) hj)

@[simp] lemma truncate_cluster {m : ℕ} (hm : 2 ≤ m) (Q : PartitePartitionFamily (m + 1) a V) :
    (Q.truncate hm).cluster = Q.cluster := by rfl

@[simp] lemma truncate_parts {m : ℕ} (hm : 2 ≤ m) (Q : PartitePartitionFamily (m + 1) a V) :
    (Q.truncate hm).parts = Q.parts := by rfl

lemma truncate_finpartition {m : ℕ} (hm : 2 ≤ m) (Q : PartitePartitionFamily (m + 1) a V) :
    (Q.truncate hm).finpartition = Q.finpartition := by ext; rfl

lemma truncate_polyads {m : ℕ} (hm : 2 ≤ m) (Q : PartitePartitionFamily (m + 1) a V)
    {j : ℕ} (hj : j ∈ Icc 1 (m - 1)) : (Q.truncate hm).polyads j = Q.polyads j := by
  have hjQ : j ∈ Icc 1 (m + 1 - 1) := Icc_subset_Icc_right (by omega) hj
  have hps : ∀ {J : Finset V}, J ∈ crossEdgesOf Q.cluster (j + 1) →
      (Q.truncate hm).polyadOfSet j J = Q.polyadOfSet j J := fun {J} hJ ↦ by
    have hjm := (mem_Icc.mp hj).2
    rcases eq_or_lt_of_le (mem_Icc.mp hj).1 with rfl | hj2
    · obtain ⟨φT⟩ := (Q.truncate hm).exists_labelling; obtain ⟨φQ⟩ := Q.exists_labelling
      have hJT : J ∈ crossEdgesOf (Q.truncate hm).cluster (1 + 1) := hJ
      rw [← φT.polyadOfAddress_addressOfSet hj hJT, ← φQ.polyadOfAddress_addressOfSet hjQ hJ,
        Labelling.polyadOfAddress_one, Labelling.polyadOfAddress_one,
        Labelling.addressOfSet_clusters, Labelling.addressOfSet_clusters]; rfl
    · rw [(Q.truncate hm).polyadOfSet_eq_biUnion_cellOfEdge (mem_Icc.mp hj).1 hjm hJ,
        Q.polyadOfSet_eq_biUnion_cellOfEdge (mem_Icc.mp hj).1 (by omega) hJ]
      refine biUnion_congr rfl fun I hI ↦ ?_
      have hIc := (mem_powersetCard.mp hI).2 ▸
        Q.subset_mem_crossEdgesOf hJ (mem_powersetCard.mp hI).1
      have hC := Q.cellOfEdge_mem (mem_Icc.mpr ⟨hj2, by omega⟩) hIc
      exact (Q.truncate hm).cellOfEdge_eq_of_mem (mem_Icc.mpr ⟨hj2, hjm⟩) hC.1 hC.2
  ext Phat; rw [(Q.truncate hm).mem_polyads_iff hj, Q.mem_polyads_iff hjQ]
  exact ⟨fun ⟨J, hJ, hEq⟩ ↦ ⟨J, hJ, (hps hJ).symm.trans hEq⟩,
    fun ⟨J, hJ, hEq⟩ ↦ ⟨J, hJ, (hps hJ).trans hEq⟩⟩

variable {P : PartitePartitionFamily k a V}

lemma Refines.cluster_subset {aQ : ℕ → ℕ} {Q : PartitePartitionFamily k aQ V} (href : P.Refines Q)
    (s : Fin (a 1)) : ∃ t : Fin (aQ 1), P.cluster s ⊆ Q.cluster t := by
  rcases (P.refines_iff.mp href).1 (P.cluster s) (mem_image_of_mem _ (mem_univ s)) with
      ⟨C, hC, hsub⟩ | hsub
  · rcases mem_image.mp hC with ⟨t, _, rfl⟩; exact ⟨t, hsub⟩
  · rw [sdiff_self] at hsub
    obtain ⟨v, hv⟩ := P.cluster_nonempty s; exact absurd (hsub hv) (by simp)

lemma Refines.finpartition_le {aQ : ℕ → ℕ} {Q : PartitePartitionFamily k aQ V}
    (href : P.Refines Q) : P.finpartition ≤ Q.finpartition := fun A hA ↦ by
  rw [P.finpartition_parts] at hA; rcases mem_image.mp hA with ⟨s, _, rfl⟩
  obtain ⟨t, hsub⟩ := href.cluster_subset s
  exact ⟨Q.cluster t, Q.finpartition_parts.symm ▸ mem_image_of_mem _ (mem_univ t), hsub⟩

lemma Refines.crossEdgesOf_subset {aQ : ℕ → ℕ} {Q : PartitePartitionFamily k aQ V}
    (href : P.Refines Q) (j : ℕ) : crossEdgesOf Q.cluster j ⊆ crossEdgesOf P.cluster j :=
  fun _ he ↦ let ⟨hc, hle⟩ := mem_crossEdgesOf.mp he
    mem_crossEdgesOf.mpr ⟨hc, fun s ↦ let ⟨t, hsub⟩ := href.cluster_subset s
      (card_le_card (inter_subset_inter_left hsub)).trans (hle t)⟩

lemma Refines.polyad_subset_of_crossCliques_subset {aQ : ℕ → ℕ}
    {Q : PartitePartitionFamily k aQ V} (href : P.Refines Q) {j : ℕ} (hj : j ∈ Icc 1 (k - 1))
    {Phat Qhat : Finset (Finset V)} (hPhat : Phat ∈ P.polyads j) (hQhat : Qhat ∈ Q.polyads j)
    (hsub : crossCliquesOf P.cluster j (j + 1) Phat ⊆ crossCliquesOf Q.cluster j (j + 1) Qhat) :
    Phat ⊆ Qhat := by
  rcases (P.mem_polyads_iff hj).mp hPhat with ⟨J, hJP, rfl⟩
  have hJQcl := hsub (P.mem_crossCliquesOf_polyadOfSet (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hJP)
  have hJQ := (mem_crossCliquesOf.mp hJQcl).1
  rw [← Q.polyadOfSet_eq_of_mem_crossCliques hj hQhat hJQcl]
  have hj1 := (mem_Icc.mp hj).1; have hjk := (mem_Icc.mp hj).2
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · obtain ⟨φP⟩ := P.exists_labelling; obtain ⟨φQ⟩ := Q.exists_labelling
    rw [← φP.polyadOfAddress_addressOfSet hj hJP, ← φQ.polyadOfAddress_addressOfSet hj hJQ,
      Labelling.polyadOfAddress_one, Labelling.polyadOfAddress_one,
      Labelling.addressOfSet_clusters, Labelling.addressOfSet_clusters]
    refine powersetCard_mono (biUnion_subset.mpr fun s hs ↦ ?_)
    obtain ⟨v, hv⟩ := mem_clusterSetOf.mp hs; obtain ⟨t, hvt, _⟩ := Q.existsUnique_cluster_mem v
    obtain ⟨t', hst'⟩ := href.cluster_subset s
    have htt : t' = t := (Q.existsUnique_cluster_mem v).unique (hst' (mem_inter.mp hv).2) hvt
    exact (htt ▸ hst').trans (subset_biUnion_of_mem Q.cluster
      (mem_clusterSetOf.mpr ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, hvt⟩⟩))
  · have hjIcc : j ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨hj2, hjk⟩
    rw [P.polyadOfSet_eq_biUnion_cellOfEdge hj1 hjk hJP,
      Q.polyadOfSet_eq_biUnion_cellOfEdge hj1 hjk hJQ]
    refine biUnion_mono fun I hIJ ↦ ?_
    have hIP := (mem_powersetCard.mp hIJ).2 ▸
      P.subset_mem_crossEdgesOf hJP (mem_powersetCard.mp hIJ).1
    have hIQ := (mem_powersetCard.mp hIJ).2 ▸
      Q.subset_mem_crossEdgesOf hJQ (mem_powersetCard.mp hIJ).1
    rcases (P.refines_iff.mp href).2 j hjIcc _ (P.cellOfEdge_mem hjIcc hIP).1 with
        ⟨D, hD, hsubD⟩ | hsubD
    · rwa [Q.cellOfEdge_eq_of_mem hjIcc hD (hsubD (P.cellOfEdge_mem hjIcc hIP).2)]
    · exact absurd (mem_sdiff.mp (hsubD (P.cellOfEdge_mem hjIcc hIP).2)).2 (not_not.mpr hIQ)

end BasicAPI

/-! ### Equitable, exact-equitable, perfectly regular, and density partitions -/

section EquitableDefs

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {a : ℕ → ℕ}
  (P : PartitePartitionFamily k a V)

/-- `P` is `(η, ε, lam)`-equitable: `1 ≤ η * a 1`, cluster sizes lie in `(1 ± lam) * |V| / a 1`,
and every level-`j` cell (`2 ≤ j ≤ k - 1`) is `(ε, 1 / a j, 1)`-polyad-regular on its supporting
`(j - 1)`-polyad. -/
def IsEquitable (η ε lam : ℝ) : Prop :=
  1 ≤ η * (a 1 : ℝ) ∧
  (∀ s : Fin (a 1),
    (1 - lam) * (Fintype.card V : ℝ) / (a 1 : ℝ) ≤ (#(P.cluster s) : ℝ) ∧
    (#(P.cluster s) : ℝ) ≤ (1 + lam) * (Fintype.card V : ℝ) / (a 1 : ℝ)) ∧
  (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ P.polyads (j - 1), ∀ C ∈ P.parts j,
    C ⊆ crossCliquesOf P.cluster (j - 1) j Phat →
    IsPolyadRegular P.finpartition j ε (1 / (a j : ℝ)) 1 C Phat)

@[grind =] lemma isEquitable_iff {η ε lam : ℝ} :
    P.IsEquitable η ε lam ↔
      1 ≤ η * (a 1 : ℝ) ∧
      (∀ s : Fin (a 1),
        (1 - lam) * (Fintype.card V : ℝ) / (a 1 : ℝ) ≤ (#(P.cluster s) : ℝ) ∧
        (#(P.cluster s) : ℝ) ≤ (1 + lam) * (Fintype.card V : ℝ) / (a 1 : ℝ)) ∧
      (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ P.polyads (j - 1), ∀ C ∈ P.parts j,
        C ⊆ crossCliquesOf P.cluster (j - 1) j Phat →
        IsPolyadRegular P.finpartition j ε (1 / (a j : ℝ)) 1 C Phat) := by rfl

/-- `P` is `(η, ε)`-exact-equitable: `1 ≤ η * a 1`, vertex clusters form an equipartition
(sizes in `{|V| / a 1, |V| / a 1 + 1}`), and every level-`j` cell is `(ε, 1 / a j, 1)`-regular. -/
def IsExactEquitable (η ε : ℝ) : Prop :=
  1 ≤ η * (a 1 : ℝ) ∧
  (∀ s : Fin (a 1),
    #(P.cluster s) = Fintype.card V / a 1 ∨ #(P.cluster s) = Fintype.card V / a 1 + 1) ∧
  (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ P.polyads (j - 1), ∀ C ∈ P.parts j,
    C ⊆ crossCliquesOf P.cluster (j - 1) j Phat →
    IsPolyadRegular P.finpartition j ε (1 / (a j : ℝ)) 1 C Phat)

@[grind =] lemma isExactEquitable_iff {η ε : ℝ} :
    P.IsExactEquitable η ε ↔
      1 ≤ η * (a 1 : ℝ) ∧
      (∀ s : Fin (a 1),
        #(P.cluster s) = Fintype.card V / a 1 ∨ #(P.cluster s) = Fintype.card V / a 1 + 1) ∧
      (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ P.polyads (j - 1), ∀ C ∈ P.parts j,
        C ⊆ crossCliquesOf P.cluster (j - 1) j Phat →
        IsPolyadRegular P.finpartition j ε (1 / (a j : ℝ)) 1 C Phat) := by rfl

variable {P}

lemma IsEquitable.mono {η₁ η₂ ε₁ ε₂ lam₁ lam₂ : ℝ} (hη : η₁ ≤ η₂) (hε : ε₁ ≤ ε₂)
    (hlam : lam₁ ≤ lam₂) (h : P.IsEquitable η₁ ε₁ lam₁) : P.IsEquitable η₂ ε₂ lam₂ := by
  have hna : (0 : ℝ) ≤ (Fintype.card V : ℝ) / (a 1 : ℝ) := by positivity
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)), fun s ↦ ⟨?_, ?_⟩,
    fun j hj Phat hPhat C hC hsub ↦ (h.2.2 j hj Phat hPhat C hC hsub).mono_delta hε⟩
  · have h1 := (h.2.1 s).1; rw [mul_div_assoc] at h1 ⊢; nlinarith
  · have h2 := (h.2.1 s).2; rw [mul_div_assoc] at h2 ⊢; nlinarith

lemma IsEquitable.inv_a1 {η ε lam : ℝ} (h : P.IsEquitable η ε lam) :
    P.IsEquitable (1 / (a 1 : ℝ)) ε lam :=
  ⟨by rw [one_div_mul_cancel (Nat.cast_pos.mpr
      (by have := P.two_le_k; have := P.k_le_a1; omega)).ne'], h.2.1, h.2.2⟩

lemma IsExactEquitable.mono {η₁ η₂ ε₁ ε₂ : ℝ} (hη : η₁ ≤ η₂) (hε : ε₁ ≤ ε₂)
    (h : P.IsExactEquitable η₁ ε₁) : P.IsExactEquitable η₂ ε₂ :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)), h.2.1,
    fun j hj Phat hPhat C hC hsub ↦ (h.2.2 j hj Phat hPhat C hC hsub).mono_delta hε⟩

lemma IsExactEquitable.inv_a1 {η ε : ℝ} (h : P.IsExactEquitable η ε) :
    P.IsExactEquitable (1 / (a 1 : ℝ)) ε :=
  ⟨by rw [one_div_mul_cancel (Nat.cast_pos.mpr
      (by have := P.two_le_k; have := P.k_le_a1; omega)).ne'], h.2.1, h.2.2⟩

lemma IsExactEquitable.isEquipartition {η ε : ℝ} (h : P.IsExactEquitable η ε) :
    P.finpartition.IsEquipartition := by
  rw [Finpartition.isEquipartition_iff_card_parts_eq_average]
  intro A hA; rw [P.finpartition_parts] at hA; rcases mem_image.mp hA with ⟨s, _, rfl⟩
  rw [card_univ, P.card_finpartition_parts]; exact h.2.1 s

lemma IsExactEquitable.truncate {m : ℕ} (hm : 2 ≤ m) {Q : PartitePartitionFamily (m + 1) a V}
    {η ε : ℝ} (h : Q.IsExactEquitable η ε) : (Q.truncate hm).IsExactEquitable η ε :=
  ⟨h.1, h.2.1, fun j hj Phat hPhat C hC hsub ↦ by
    have hj1 := (mem_Icc.mp hj).1; have hj2 := (mem_Icc.mp hj).2
    rw [truncate_finpartition]
    exact h.2.2 j (Icc_subset_Icc_right (by omega) hj) Phat
      (truncate_polyads hm Q (j := j - 1) (mem_Icc.mpr ⟨by omega, by omega⟩) ▸ hPhat) C hC hsub⟩

/-- Every `(η, ε)`-exact-equitable family is `(η, ε, lam)`-equitable whenever
`(a 1 : ℝ) ≤ lam * (Fintype.card V : ℝ)`. -/
theorem IsExactEquitable.isEquitable {η ε lam : ℝ} (h : P.IsExactEquitable η ε)
    (hlam : (a 1 : ℝ) ≤ lam * (Fintype.card V : ℝ)) : P.IsEquitable η ε lam := by
  have ha1N : 0 < a 1 := by have := P.two_le_k; have := P.k_le_a1; omega
  have ha1 : (0 : ℝ) < (a 1 : ℝ) := Nat.cast_pos.mpr ha1N
  have h1le : (1 : ℝ) ≤ lam * (Fintype.card V : ℝ) / (a 1 : ℝ) :=
    (le_div_iff₀ ha1).mpr (by simpa only [one_mul] using hlam)
  have hdiv_le : ((Fintype.card V / a 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / (a 1 : ℝ) :=
    (le_div_iff₀ ha1).mpr (by exact_mod_cast Nat.div_mul_le_self (Fintype.card V) (a 1))
  have hdiv_ge : (Fintype.card V : ℝ) / (a 1 : ℝ) - 1 ≤ ((Fintype.card V / a 1 : ℕ) : ℝ) := by
    have := Nat.mod_lt (Fintype.card V) ha1N; have := Nat.div_add_mod (Fintype.card V) (a 1)
    have hR : (Fintype.card V : ℝ) < ((Fintype.card V / a 1 : ℕ) : ℝ) * (a 1 : ℝ) + (a 1 : ℝ) := by
      exact_mod_cast (by nlinarith : Fintype.card V < (Fintype.card V / a 1) * a 1 + a 1)
    rw [sub_le_iff_le_add, div_le_iff₀ ha1]; linarith
  have hL : (1 - lam) * (Fintype.card V : ℝ) / (a 1 : ℝ) =
      (Fintype.card V : ℝ) / (a 1 : ℝ) - lam * (Fintype.card V : ℝ) / (a 1 : ℝ) := by ring
  have hU : (1 + lam) * (Fintype.card V : ℝ) / (a 1 : ℝ) =
      (Fintype.card V : ℝ) / (a 1 : ℝ) + lam * (Fintype.card V : ℝ) / (a 1 : ℝ) := by ring
  refine ⟨h.1, fun s ↦ ?_, h.2.2⟩
  rcases h.2.1 s with hs | hs <;> simp only [hs, Nat.cast_add, Nat.cast_one] <;>
    exact ⟨by linarith, by linarith⟩

/-- Non-crossing `k`-set bound: for any `(η, ε, lam)`-equitable family with `0 ≤ lam ≤ 1 / 3`,
`#(univ.powersetCard k \ crossEdgesOf P.cluster k) ≤ k ^ 2 * η * C(|V|, k)`. -/
theorem IsEquitable.card_sdiff_crossEdgesOf_le {η ε lam : ℝ} (h : P.IsEquitable η ε lam)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 3) :
    (#((univ : Finset V).powersetCard k \ crossEdgesOf P.cluster k) : ℝ) ≤
      (k : ℝ) ^ 2 * η * ((Fintype.card V).choose k : ℝ) := by
  set n := Fintype.card V; have hk2 := P.two_le_k; have ha1_ge2 : 2 ≤ a 1 := hk2.trans P.k_le_a1
  have ha1_pos : (0 : ℝ) < (a 1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have htwo : ∀ m : ℕ, 2 ≤ m → (2 : ℝ) * ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) :=
    fun m hm ↦ by
      have h1 : ((2 * m.choose 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by rw [Nat.choose_two_right,
          Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd] : 2 * m.choose 2 = m * (m - 1))
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)] at h1; simpa using h1
  have hcover : (univ : Finset V).powersetCard k \ crossEdgesOf P.cluster k ⊆
      (univ : Finset (Fin (a 1))).biUnion fun s ↦ ((P.cluster s).powersetCard 2).biUnion fun p ↦
        ((univ \ p).powersetCard (k - 2)).image (p ∪ ·) := fun K hK ↦ by
    rcases mem_sdiff.mp hK with ⟨hKp, hnot⟩
    have hKc := (mem_powersetCard.mp hKp).2
    have ⟨s, hs⟩ : ∃ s : Fin (a 1), 2 ≤ #(K ∩ P.cluster s) := by
      by_contra hall; push Not at hall
      exact hnot (mem_crossEdgesOf.mpr ⟨hKc, fun s ↦ Nat.lt_succ_iff.mp (hall s)⟩)
    obtain ⟨p, hpsub, hpc⟩ := exists_subset_card_eq hs
    exact mem_biUnion.mpr ⟨s, mem_univ s, mem_biUnion.mpr ⟨p,
      mem_powersetCard.mpr ⟨hpsub.trans inter_subset_right, hpc⟩, mem_image.mpr ⟨K \ p,
        mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
          by rw [card_sdiff_of_subset (hpsub.trans inter_subset_left), hKc, hpc]⟩,
        union_sdiff_of_subset (hpsub.trans inter_subset_left)⟩⟩⟩
  have hnat : #((univ : Finset V).powersetCard k \ crossEdgesOf P.cluster k) ≤
      (∑ s : Fin (a 1), (#(P.cluster s)).choose 2) * (n - 2).choose (k - 2) :=
    ((card_le_card hcover).trans card_biUnion_le).trans <|
      (sum_le_sum fun _ _ ↦ card_biUnion_le.trans <| sum_le_sum fun p hp ↦ card_image_le.trans <| by
        rw [card_powersetCard, card_sdiff_of_subset (subset_univ p), card_univ,
          (mem_powersetCard.mp hp).2]).trans <| by
        simp_rw [sum_const, card_powersetCard, smul_eq_mul, ← sum_mul]; exact le_rfl
  have hchoose_s : ∀ s : Fin (a 1), (((#(P.cluster s)).choose 2 : ℕ) : ℝ) ≤
      ((1 + lam) / (a 1 : ℝ)) ^ 2 * ((n.choose 2 : ℕ) : ℝ) := fun s ↦ by
    set m := #(P.cluster s)
    by_cases hm2 : m < 2
    · rw [Nat.choose_eq_zero_of_lt hm2, Nat.cast_zero]; positivity
    · push Not at hm2
      have h1lam : 1 + lam ≤ (a 1 : ℝ) := by
        have : (2 : ℝ) ≤ (a 1 : ℝ) := by exact_mod_cast ha1_ge2
        linarith
      have hm1_le : (m : ℝ) - 1 ≤ (1 + lam) * ((n : ℝ) - 1) / (a 1 : ℝ) := by
        have := (h.2.1 s).2
        have hstep : (1 + lam) * (n : ℝ) / (a 1 : ℝ) - 1 ≤ (1 + lam) * ((n : ℝ) - 1) / (a 1 : ℝ) :=
          (sub_le_iff_le_add.mpr ((div_le_iff₀ ha1_pos).mpr (by
            have : ((1 + lam) * ((n : ℝ) - 1) / (a 1 : ℝ) + 1) * (a 1 : ℝ) =
                (1 + lam) * ((n : ℝ) - 1) + (a 1 : ℝ) := by field_simp [ha1_pos.ne']
            linarith)))
        linarith
      have h0 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hmul := mul_le_mul (h.2.1 s).2 hm1_le h0 (by positivity)
      rw [← htwo m hm2] at hmul
      have h2 : ((1 + lam) * (n : ℝ) / (a 1 : ℝ)) * ((1 + lam) * ((n : ℝ) - 1) / (a 1 : ℝ)) =
          ((1 + lam) / (a 1 : ℝ)) ^ 2 * ((2 : ℝ) * ((n.choose 2 : ℕ) : ℝ)) := by
        rw [htwo n (hm2.trans (card_le_univ _))]; ring
      linarith
  have hsum_s : (∑ s : Fin (a 1), (((#(P.cluster s)).choose 2 : ℕ) : ℝ)) ≤
      ((1 + lam) ^ 2 / (a 1 : ℝ)) * ((n.choose 2 : ℕ) : ℝ) :=
    (sum_le_sum fun s _ ↦ hchoose_s s).trans <| by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ha1_pos.ne']; exact le_rfl
  have hbinom : ((n.choose 2 : ℕ) : ℝ) * (((n - 2).choose (k - 2) : ℕ) : ℝ) =
      ((k.choose 2 : ℕ) : ℝ) * ((n.choose k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_mul hk2 (n := n)).symm.trans (mul_comm _ _)
  have hk_choose : ((k.choose 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
    have := htwo k hk2; nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hinv_le : (1 : ℝ) / (a 1 : ℝ) ≤ η := (div_le_iff₀ ha1_pos).mpr h.1
  calc (#((univ : Finset V).powersetCard k \ crossEdgesOf P.cluster k) : ℝ)
      ≤ (∑ s : Fin (a 1), (((#(P.cluster s)).choose 2 : ℕ) : ℝ)) *
          (((n - 2).choose (k - 2) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ ((1 + lam) ^ 2 / (a 1 : ℝ)) * (((k.choose 2 : ℕ) : ℝ) * ((n.choose k : ℕ) : ℝ)) := by
        rw [← hbinom, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hsum_s (Nat.cast_nonneg _)
    _ ≤ (2 / (a 1 : ℝ)) * (((k : ℝ) ^ 2 / 2) * ((n.choose k : ℕ) : ℝ)) :=
        mul_le_mul (div_le_div_of_nonneg_right (by nlinarith) ha1_pos.le)
          (mul_le_mul_of_nonneg_right hk_choose (Nat.cast_nonneg _)) (by positivity) (by positivity)
    _ = (k : ℝ) ^ 2 * (1 / (a 1 : ℝ)) * ((n.choose k : ℕ) : ℝ) := by ring
    _ ≤ (k : ℝ) ^ 2 * η * ((n.choose k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _))
          (Nat.cast_nonneg _)

/-- Non-crossing `k`-set bound for exact-equitable partition families when
`3 * a 1 ≤ Fintype.card V`. -/
theorem IsExactEquitable.card_sdiff_crossEdgesOf_le {η ε : ℝ} (h : P.IsExactEquitable η ε)
    (hn : 3 * a 1 ≤ Fintype.card V) :
    (#((univ : Finset V).powersetCard k \ crossEdgesOf P.cluster k) : ℝ) ≤
      (k : ℝ) ^ 2 * η * ((Fintype.card V).choose k : ℝ) :=
  (h.isEquitable (lam := 1 / 3) (by
    have : (3 : ℝ) * (a 1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith)).card_sdiff_crossEdgesOf_le (by norm_num) le_rfl

/-- `H` is **perfectly `ε`-regular** with respect to `P` if on every `(k - 1)`-polyad `Phat`,
`H` is `(ε, d, 1)`-polyad-regular for some `d ∈ [0, 1]`. -/
def IsPerfectlyRegular (P : PartitePartitionFamily k a V) (ε : ℝ) (H : Finset (Finset V)) : Prop :=
  ∀ Phat ∈ P.polyads (k - 1), ∃ d ∈ Set.Icc (0 : ℝ) 1,
    IsPolyadRegular P.finpartition k ε d 1 H Phat

@[grind =] lemma isPerfectlyRegular_iff {ε : ℝ} {H : Finset (Finset V)} :
    P.IsPerfectlyRegular ε H ↔
      ∀ Phat ∈ P.polyads (k - 1), ∃ d ∈ Set.Icc (0 : ℝ) 1,
        IsPolyadRegular P.finpartition k ε d 1 H Phat := by rfl

lemma IsPerfectlyRegular.mono_eps {ε₁ ε₂ : ℝ} {H : Finset (Finset V)} (hε : ε₁ ≤ ε₂)
    (h : P.IsPerfectlyRegular ε₁ H) : P.IsPerfectlyRegular ε₂ H := fun Phat hPhat ↦
  let ⟨d, hd, hr⟩ := h Phat hPhat; ⟨d, hd, hr.mono_delta hε⟩

/-- The top-level `(k - 1)`-polyad indexed by `x : AddressSpace a k (k - 1)`. -/
def Labelling.topPolyad (φ : P.Labelling) (x : AddressSpace a k (k - 1)) : Finset (Finset V) :=
  φ.polyadOfAddress (k - 1) (x.castEll (Nat.sub_add_cancel (by have := P.two_le_k; omega)).symm)

@[grind =] lemma Labelling.topPolyad_def (φ : P.Labelling) (x : AddressSpace a k (k - 1)) :
    φ.topPolyad x = φ.polyadOfAddress (k - 1)
      (x.castEll (Nat.sub_add_cancel (by have := P.two_le_k; omega)).symm) := by rfl

/-- `P` (with labelling `φ`) is an `(ε, d)`-density partition of `H` if `H` is
`(ε, d x, 1)`-polyad-regular on `φ.topPolyad x` for every address `x : AddressSpace a k (k - 1)`. -/
def IsDensityPartition (P : PartitePartitionFamily k a V) (φ : P.Labelling) (ε : ℝ)
    (d : AddressSpace a k (k - 1) → ℝ) (H : Finset (Finset V)) : Prop :=
  ∀ x : AddressSpace a k (k - 1), IsPolyadRegular P.finpartition k ε (d x) 1 H (φ.topPolyad x)

@[grind =] lemma isDensityPartition_iff {φ : P.Labelling} {ε : ℝ}
    {d : AddressSpace a k (k - 1) → ℝ} {H : Finset (Finset V)} :
    P.IsDensityPartition φ ε d H ↔
      ∀ x : AddressSpace a k (k - 1),
        IsPolyadRegular P.finpartition k ε (d x) 1 H (φ.topPolyad x) := by rfl

/-- Equivalence between perfect regularity and existence of a `[0, 1]`-valued density partition
when every `(k - 1)`-address is nonempty. -/
theorem isPerfectlyRegular_iff_exists_isDensityPartition (φ : P.Labelling)
    (hne : φ.nonemptyAddresses (k - 1) le_rfl = univ) {ε : ℝ} {H : Finset (Finset V)} :
    P.IsPerfectlyRegular ε H ↔
      ∃ d : AddressSpace a k (k - 1) → ℝ,
        (∀ x, d x ∈ Set.Icc (0 : ℝ) 1) ∧ P.IsDensityPartition φ ε d H := by
  classical
  have hksub : k - 1 + 1 = k := Nat.sub_add_cancel (by have := P.two_le_k; omega)
  have hk1 : k - 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by have := P.two_le_k; omega, le_rfl⟩
  have hbij := φ.polyadOfAddress_bijOn hk1
  constructor
  · intro hperf
    have hex : ∀ x : AddressSpace a k (k - 1), ∃ d ∈ Set.Icc (0 : ℝ) 1,
        IsPolyadRegular P.finpartition k ε d 1 H (φ.topPolyad x) := fun x ↦
      hperf _ (mem_coe.mp (hbij.mapsTo (mem_coe.mpr (hne ▸ mem_univ _))))
    exact ⟨fun x ↦ (hex x).choose, fun x ↦ (hex x).choose_spec.1, fun x ↦ (hex x).choose_spec.2⟩
  · rintro ⟨d, hd, hdp⟩ Phat hPhat
    obtain ⟨y, _, rfl⟩ := hbij.surjOn (mem_coe.mpr hPhat)
    refine ⟨d (y.castEll hksub), hd _, ?_⟩
    have hEq : φ.topPolyad (y.castEll hksub) = φ.polyadOfAddress (k - 1) y := by
      simp [Labelling.topPolyad, AddressSpace.castEll_castEll]
    exact hEq ▸ hdp (y.castEll hksub)

end EquitableDefs

/-! ### Explicit address/set complexes, regularity equivalence, and counting bijections -/

private lemma exists_subset_between_ep {α : Type*} {s t : Finset α} (hst : s ⊆ t) {n : ℕ}
    (h1 : #s ≤ n) (h2 : n ≤ #t) : ∃ u, s ⊆ u ∧ u ⊆ t ∧ #u = n := by
  classical
  obtain ⟨w, hw, hwc⟩ := exists_subset_card_eq (s := t \ s) (n := n - #s)
    (by rw [card_sdiff_of_subset hst]; omega)
  exact ⟨s ∪ w, subset_union_left, union_subset hst (hw.trans sdiff_subset),
    by rw [card_union_of_disjoint (disjoint_sdiff.mono_right hw), hwc]; omega⟩

private lemma down_closed_of_step_ep {V : Type*} {r : ℕ}
    (F : (i : ℕ) → i ≤ r → Finset (Finset V))
    (hcard : ∀ i (hi : i ≤ r), ∀ s ∈ F i hi, #s = i)
    (hstep : ∀ i (hi : i ≤ r), 1 ≤ i → ∀ s ∈ F i hi, ∀ u ⊆ s, #u = i - 1 →
      u ∈ F (i - 1) (by omega)) :
    ∀ i (hi : i ≤ r), ∀ s ∈ F i hi, ∀ t ⊆ s, ∀ htr : #t ≤ r, t ∈ F #t htr := by
  intro i hi s hs t hts htr; have hsc := hcard i hi s hs
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hsc ▸ card_le_card hts)
  induction d generalizing i s with
  | zero => obtain rfl : t = s := eq_of_subset_of_card_le hts (by omega); simpa [hsc] using hs
  | succ d ihd =>
    obtain ⟨u, htu, hus, huc⟩ := exists_subset_between_ep (n := i - 1) hts (by omega) (by omega)
    exact ihd (i - 1) (by omega) u (hstep i hi (by omega) s hs u hus huc) htu huc (by omega)

section ComplexAndCounting

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {a : ℕ → ℕ}
  {P : PartitePartitionFamily k a V}

private lemma clusterSetOf_mem_cellOfAddress {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ k - 1)
    (φ : P.Labelling) {z : AddressSpace a (j + 1) j} {b : ℕ} (hb : b < a (j + 1)) {e : Finset V}
    (he : e ∈ φ.cellOfAddress j z b) :
    e ∈ crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j z) ∧
      clusterSetOf P.cluster e = z.clusters := by
  have hjIcc : j ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨hj1, by omega⟩
  have hecl : e ∈ crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j z) :=
    (φ.cellOfAddress_refines_polyadOfAddress hj1 hj z).symm ▸
      mem_biUnion.mpr ⟨b, mem_range.mpr hb, he⟩
  have hzmem := (φ.mem_nonemptyAddresses_iff_crossCliques_nonempty hjIcc).mpr ⟨e, hecl⟩
  have hbij := φ.polyadOfAddress_bijOn hjIcc
  have hPhat : φ.polyadOfAddress j z ∈ P.polyads j := mem_coe.mp (hbij.mapsTo (mem_coe.mpr hzmem))
  have hec := (mem_crossCliquesOf.mp hecl).1
  have hz_eq := hbij.injOn (mem_coe.mpr hzmem)
    (mem_coe.mpr ((φ.mem_nonemptyAddresses (by omega)).mpr ⟨e, hec, rfl⟩)) <| by
    rw [φ.polyadOfAddress_addressOfSet hjIcc hec,
      P.polyadOfSet_eq_of_mem_crossCliques hjIcc hPhat hecl]
  exact ⟨hecl, by rw [hz_eq, Labelling.addressOfSet_clusters]⟩

/-- Explicit rank-`j` hypergraph complex associated with an address `x : AddressSpace a (j + 1) j`,
with exposed face API (`addressComplex_faces_one`, `addressComplex_faces_add_two`). -/
def Labelling.addressComplex (φ : P.Labelling) {j : ℕ} (hj : j ∈ Icc 1 (k - 1))
    (x : AddressSpace a (j + 1) j) : HypergraphComplex j V :=
  let F : (i : ℕ) → i ≤ j → Finset (Finset V) := fun i _ ↦ match i with
    | 0 => {∅}
    | 1 => (x.clusters.biUnion P.cluster).powersetCard 1
    | m + 2 => (univ.filter fun z : AddressSpace a (m + 2) (m + 1) ↦ z.IsSubAddress x).biUnion
        fun z ↦ φ.cellOfAddress (m + 1) z (x.label (m + 2) z.clusters)
  have hfc : ∀ i (hi : i ≤ j), ∀ s ∈ F i hi, #s = i := fun i hi s hs ↦ by
    match i with
    | 0 => simpa [F] using hs
    | 1 => exact (mem_powersetCard.mp hs).2
    | m + 2 =>
      rcases mem_biUnion.mp hs with ⟨z, hz, hsz⟩
      have hzx := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hz).2
      have hlt := x.label_lt (m + 2) (mem_Icc.mpr ⟨by omega, hi⟩) z.clusters
        (mem_powersetCard.mpr ⟨hzx.2.1, z.card_clusters⟩)
      exact (mem_crossEdgesOf.mp (mem_crossCliquesOf.mp
        (clusterSetOf_mem_cellOfAddress (by omega) (hi.trans (mem_Icc.mp hj).2) φ hlt hsz).1).1).1
  { faces := F, face_card := hfc, empty_mem := by simp [F]
    down_closed := down_closed_of_step_ep F hfc fun i hi hi1 u hu v hvu hvc ↦ by
      match i with
      | 0 => omega
      | 1 => simp [F, card_eq_zero.mp hvc]
      | m + 2 =>
        rcases mem_biUnion.mp hu with ⟨z, hz, huz⟩
        have hzx := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hz).2
        have hlt := x.label_lt (m + 2) (mem_Icc.mpr ⟨by omega, hi⟩) z.clusters
          (mem_powersetCard.mpr ⟨hzx.2.1, z.card_clusters⟩)
        have hvP := (mem_crossCliquesOf.mp (clusterSetOf_mem_cellOfAddress (by omega)
          (hi.trans (mem_Icc.mp hj).2) φ hlt huz).1).2 (mem_powersetCard.mpr ⟨hvu, hvc⟩)
        cases m with
        | zero =>
          rw [Labelling.polyadOfAddress_one] at hvP
          exact powersetCard_mono (biUnion_subset_biUnion_of_subset_left P.cluster hzx.2.1) hvP
        | succ r =>
          rw [φ.polyadOfAddress_eq_biUnion_cellOfAddress (by omega)] at hvP
          rcases mem_biUnion.mp hvP with ⟨w, hw, hvw⟩
          have hwz := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hw).2
          refine mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp hw).2.trans (mem_filter.mp hz).2⟩, ?_⟩
          rwa [← hzx.2.2 (r + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩) w.clusters
            (mem_powersetCard.mpr ⟨hwz.2.1, w.card_clusters⟩)] }

lemma Labelling.addressComplex_faces_one (φ : P.Labelling) {j : ℕ} (hj : j ∈ Icc 1 (k - 1))
    (x : AddressSpace a (j + 1) j) (h1 : 1 ≤ j) :
    (φ.addressComplex hj x).faces 1 h1 = (x.clusters.biUnion P.cluster).powersetCard 1 := by rfl

lemma Labelling.addressComplex_faces_add_two (φ : P.Labelling) {j : ℕ} (hj : j ∈ Icc 1 (k - 1))
    (x : AddressSpace a (j + 1) j) {m : ℕ} (hm : m + 2 ≤ j) :
    (φ.addressComplex hj x).faces (m + 2) hm =
      (univ.filter fun z : AddressSpace a (m + 2) (m + 1) ↦ z.IsSubAddress x).biUnion fun z ↦
        φ.cellOfAddress (m + 1) z (x.label (m + 2) z.clusters) := by rfl

/-- `φ.addressComplex hj x` is a `(j + 1)`-partite complex on the clusters of `x`. -/
theorem Labelling.addressComplex_isPartiteComplex (φ : P.Labelling) {j : ℕ}
    (hj : j ∈ Icc 1 (k - 1)) (x : AddressSpace a (j + 1) j) (eΛ : Fin (j + 1) ≃ x.clusters) :
    (φ.addressComplex hj x).IsPartiteComplex (fun i ↦ P.cluster (eΛ i).1) := by
  have hbi : univ.biUnion (fun i ↦ P.cluster (eΛ i).1) = x.clusters.biUnion P.cluster := by
    ext v; simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨i, hv⟩ ↦ ⟨(eΛ i).1, (eΛ i).2, hv⟩,
      fun ⟨s, hs, hv⟩ ↦ ⟨eΛ.symm ⟨s, hs⟩, by simpa using hv⟩⟩
  refine HypergraphComplex.isPartiteComplex_iff.mpr
    ⟨fun _ _ hne ↦ P.cluster_disjoint fun h ↦ hne (eΛ.injective (Subtype.ext h)),
      fun i hi f hf ↦ ?_, fun h1 ↦ by rw [φ.addressComplex_faces_one hj x h1, hbi]⟩
  match i with
  | 0 => obtain rfl : f = ∅ := card_eq_zero.mp ((φ.addressComplex hj x).face_card 0 hi f hf); simp
  | 1 =>
    rw [φ.addressComplex_faces_one hj x hi] at hf
    exact ⟨hbi.symm ▸ (mem_powersetCard.mp hf).1, fun _ ↦
      (card_le_card inter_subset_left).trans (mem_powersetCard.mp hf).2.le⟩
  | m + 2 =>
    rw [φ.addressComplex_faces_add_two hj x hi] at hf
    rcases mem_biUnion.mp hf with ⟨z, hz, hfz⟩
    have hzx := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hz).2
    have hlt := x.label_lt (m + 2) (mem_Icc.mpr ⟨by omega, hi⟩) z.clusters
      (mem_powersetCard.mpr ⟨hzx.2.1, z.card_clusters⟩)
    obtain ⟨hfcl, hfcs⟩ := clusterSetOf_mem_cellOfAddress (by omega)
      (hi.trans (mem_Icc.mp hj).2) φ hlt hfz
    refine ⟨fun v hv ↦ ?_,
      fun q ↦ (mem_crossEdgesOf.mp (mem_crossCliquesOf.mp hfcl).1).2 (eΛ q).1⟩
    obtain ⟨s, hvs, _⟩ := P.existsUnique_cluster_mem v; rw [hbi]
    exact mem_biUnion.mpr ⟨s, hzx.2.1 (hfcs ▸ mem_clusterSetOf.mpr ⟨v, mem_inter.mpr ⟨hv, hvs⟩⟩),
      hvs⟩

private lemma partiteCliques_addressComplex_eq (φ : P.Labelling) {j : ℕ}
    (hj : j ∈ Icc 1 (k - 1)) (x : AddressSpace a (j + 1) j) (eΛ : Fin (j + 1) ≃ x.clusters)
    {m : ℕ} (hm : m + 2 ≤ j) {S : Finset (Fin (j + 1))} (hS : #S = m + 2) :
    let Vx : Fin (j + 1) → Finset V := fun i ↦ P.cluster (eΛ i).1
    let Λ : Finset (Fin (a 1)) := S.image fun i ↦ (eΛ i).1
    have hΛsub : Λ ⊆ x.clusters := fun _ h ↦ let ⟨i, _, hi⟩ := mem_image.mp h; hi ▸ (eΛ i).2
    have hΛcard : #Λ = m + 2 := by
      rw [card_image_of_injective _ fun _ _ h ↦ eΛ.injective (Subtype.ext h), hS]
    let z : AddressSpace a (m + 2) (m + 1) := x.restrict (by omega) Λ hΛsub hΛcard
    let J := φ.addressComplex hj x
    (∀ Q ⊆ J.faces (m + 1) (by omega),
      HypergraphComplex.partiteCliques Vx S Q =
        crossCliquesOf P.cluster (m + 1) (m + 2) (Q ∩ φ.polyadOfAddress (m + 1) z)) ∧
    φ.polyadOfAddress (m + 1) z ⊆ J.faces (m + 1) (by omega) ∧
    J.faces (m + 2) hm ∩ crossCliquesOf P.cluster (m + 1) (m + 2) (φ.polyadOfAddress (m + 1) z) =
      φ.cellOfAddress (m + 1) z (x.label (m + 2) Λ) ∩
        crossCliquesOf P.cluster (m + 1) (m + 2) (φ.polyadOfAddress (m + 1) z) := by
  intro Vx Λ hΛsub hΛcard z J; have hjk := (mem_Icc.mp hj).2
  have hzc : z.clusters = Λ := AddressSpace.restrict_clusters _ _ _ _ _
  have hbiS : S.biUnion Vx = Λ.biUnion P.cluster := by
    ext v; simp only [mem_biUnion, Vx, Λ, mem_image]
    exact ⟨fun ⟨i, hiS, hv⟩ ↦ ⟨(eΛ i).1, ⟨i, hiS, rfl⟩, hv⟩,
      fun ⟨_, ⟨i, hiS, rfl⟩, hv⟩ ↦ ⟨i, hiS, hv⟩⟩
  have hpoly_sub : φ.polyadOfAddress (m + 1) z ⊆ J.faces (m + 1) (by omega) := by
    cases m with
    | zero =>
      rw [Labelling.polyadOfAddress_one, φ.addressComplex_faces_one hj x (by omega), hzc]
      exact powersetCard_mono (biUnion_subset_biUnion_of_subset_left P.cluster hΛsub)
    | succ r =>
      rw [φ.polyadOfAddress_eq_biUnion_cellOfAddress (by omega),
        φ.addressComplex_faces_add_two hj x (by omega)]
      intro f hf; rcases mem_biUnion.mp hf with ⟨w, hw, hfw⟩
      have hwz := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hw).2
      refine mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hw).2.trans (x.restrict_isSubAddress _ _ _ _)⟩, ?_⟩
      rwa [AddressSpace.restrict_label x _ Λ hΛsub hΛcard (mem_Icc.mpr ⟨by omega, le_rfl⟩)
        (mem_powersetCard.mpr ⟨hzc ▸ hwz.2.1, w.card_clusters⟩)] at hfw
  have hpoly_cl : ∀ f ∈ φ.polyadOfAddress (m + 1) z, clusterSetOf P.cluster f ⊆ Λ := fun f hf ↦ by
    cases m with
    | zero =>
      rw [Labelling.polyadOfAddress_one, hzc] at hf
      obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hf).2
      obtain ⟨s, hsΛ, hvs⟩ := mem_biUnion.mp ((mem_powersetCard.mp hf).1 (mem_singleton_self v))
      exact fun _ ht ↦ let ⟨_, hw⟩ := mem_clusterSetOf.mp ht
        (P.existsUnique_cluster_mem v).unique
          (mem_singleton.mp (mem_inter.mp hw).1 ▸ (mem_inter.mp hw).2) hvs ▸ hsΛ
    | succ r =>
      rw [φ.polyadOfAddress_eq_biUnion_cellOfAddress (by omega)] at hf
      rcases mem_biUnion.mp hf with ⟨w, hw, hfw⟩
      have hwz := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hw).2
      have hlt := z.label_lt (r + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩) w.clusters
        (mem_powersetCard.mpr ⟨hwz.2.1, w.card_clusters⟩)
      rw [(clusterSetOf_mem_cellOfAddress (by omega) (by omega) φ hlt hfw).2]; exact hzc ▸ hwz.2.1
  have hfaces_mem_poly : ∀ f ∈ J.faces (m + 1) (by omega),
      clusterSetOf P.cluster f ⊆ Λ → f ∈ φ.polyadOfAddress (m + 1) z := fun f hf hfΛ ↦ by
    cases m with
    | zero =>
      rw [Labelling.polyadOfAddress_one, hzc, mem_powersetCard]
      refine ⟨fun v hv ↦ let ⟨s, hvs, _⟩ := P.existsUnique_cluster_mem v
        mem_biUnion.mpr ⟨s, hfΛ (mem_clusterSetOf.mpr ⟨v, mem_inter.mpr ⟨hv, hvs⟩⟩), hvs⟩,
        J.face_card 1 (by omega) f hf⟩
    | succ r =>
      rw [φ.addressComplex_faces_add_two hj x (by omega)] at hf
      rcases mem_biUnion.mp hf with ⟨w, hw, hfw⟩
      have hwx := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hw).2
      have hlt := x.label_lt (r + 2) (mem_Icc.mpr ⟨by omega, by omega⟩) w.clusters
        (mem_powersetCard.mpr ⟨hwx.2.1, w.card_clusters⟩)
      have hwsub : w.clusters ⊆ Λ :=
        (clusterSetOf_mem_cellOfAddress (by omega) (by omega) φ hlt hfw).2 ▸ hfΛ
      rw [φ.polyadOfAddress_eq_biUnion_cellOfAddress (by omega)]
      refine mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, ⟨Nat.le_succ (r + 1), hzc.symm ▸ hwsub,
        fun i hi Δ hΔ ↦ by rw [hwx.2.2 i hi Δ hΔ, AddressSpace.restrict_label x _ Λ hΛsub hΛcard
          (Icc_subset_Icc_right (Nat.le_succ _) hi) (powersetCard_mono hwsub hΔ)]⟩⟩, ?_⟩
      rwa [AddressSpace.restrict_label x _ Λ hΛsub hΛcard (mem_Icc.mpr ⟨by omega, le_rfl⟩)
        (mem_powersetCard.mpr ⟨hwsub, w.card_clusters⟩)]
  refine ⟨fun Q hQ ↦ ?_, hpoly_sub, ?_⟩
  · ext e; simp only [HypergraphComplex.mem_partiteCliques, mem_powersetCard, mem_crossCliquesOf,
      mem_crossEdgesOf, hS]
    refine ⟨fun ⟨⟨hesub, hecard⟩, hcross, hpow⟩ ↦ ⟨⟨hecard, fun s ↦ ?_⟩, fun f hf ↦ mem_inter.mpr
      ⟨hpow hf, hfaces_mem_poly f (hQ (hpow hf)) fun _ hs ↦ by
        obtain ⟨v, hv⟩ := mem_clusterSetOf.mp hs
        obtain ⟨i, hiS, hvi⟩ := mem_biUnion.mp
          (hesub ((mem_powersetCard.mp hf).1 (mem_inter.mp hv).1))
        exact mem_image.mpr
          ⟨i, hiS, (P.existsUnique_cluster_mem v).unique hvi (mem_inter.mp hv).2⟩⟩⟩,
      fun ⟨⟨hecard, hle1⟩, hpow⟩ ↦ ?_⟩
    · by_cases hs : ∃ i ∈ S, (eΛ i).1 = s
      · rcases hs with ⟨i, hiS, rfl⟩; exact (hcross i hiS).le
      · have hemp : e ∩ P.cluster s = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
          obtain ⟨i, hiS, hvi⟩ := mem_biUnion.mp (hesub (mem_inter.mp hv).1)
          exact hs ⟨i, hiS, (P.existsUnique_cluster_mem v).unique hvi (mem_inter.mp hv).2⟩
        rw [hemp, card_empty]; omega
    · have heΛ : clusterSetOf P.cluster e ⊆ Λ := fun _ hs ↦ by
        obtain ⟨v, hv⟩ := mem_clusterSetOf.mp hs
        obtain ⟨f, hfv, hfc⟩ := exists_subset_card_eq (s := e.erase v) (n := m)
          (by rw [card_erase_of_mem (mem_inter.mp hv).1, hecard]; omega)
        have hfmem : insert v f ∈ e.powersetCard (m + 1) := mem_powersetCard.mpr
          ⟨insert_subset (mem_inter.mp hv).1 (hfv.trans (erase_subset _ _)),
            by rw [card_insert_of_notMem fun h ↦ (mem_erase.mp (hfv h)).1 rfl, hfc]⟩
        exact hpoly_cl _ (mem_inter.mp (hpow hfmem)).2
          (mem_clusterSetOf.mpr ⟨v, mem_inter.mpr ⟨mem_insert_self v f, (mem_inter.mp hv).2⟩⟩)
      have hecl_eq := eq_of_subset_of_card_le heΛ
        (by rw [hΛcard, P.card_clusterSetOf (mem_crossEdgesOf.mpr ⟨hecard, hle1⟩)])
      refine ⟨⟨fun v hv ↦ ?_, hecard⟩, fun i hiS ↦ le_antisymm (hle1 (eΛ i).1)
        (card_pos.mpr ((mem_clusterSetOf (cluster := P.cluster)).mp
          (hecl_eq.symm ▸ mem_image_of_mem (fun t ↦ (eΛ t).1) hiS))),
        fun f hf ↦ (mem_inter.mp (hpow hf)).1⟩
      obtain ⟨s, hvs, _⟩ := P.existsUnique_cluster_mem v; rw [hbiS]
      exact mem_biUnion.mpr ⟨s, heΛ (mem_clusterSetOf.mpr ⟨v, mem_inter.mpr ⟨hv, hvs⟩⟩), hvs⟩
  · ext e; simp only [mem_inter, J, φ.addressComplex_faces_add_two hj x hm]
    refine ⟨fun ⟨heJ, hecl⟩ ↦ ⟨?_, hecl⟩, fun ⟨hec, hecl⟩ ↦ ⟨mem_biUnion.mpr ⟨z, mem_filter.mpr
      ⟨mem_univ _, x.restrict_isSubAddress _ _ _ _⟩, by rwa [hzc]⟩, hecl⟩⟩
    rcases mem_biUnion.mp heJ with ⟨w, hw, hew⟩
    have hwx := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hw).2
    have hlt := x.label_lt (m + 2) (mem_Icc.mpr ⟨by omega, hm⟩) w.clusters
      (mem_powersetCard.mpr ⟨hwx.2.1, w.card_clusters⟩)
    have hwz : w = z := by_contra fun hne ↦ Finset.disjoint_left.mp
      ((φ.polyadOfAddress_crossCliques_partition (mem_Icc.mpr ⟨by omega, by omega⟩)).2 hne)
      (clusterSetOf_mem_cellOfAddress (by omega) (by omega) φ hlt hew).1 hecl
    subst hwz; rwa [hzc] at hew

/-- If every cell of `P` is `(ε, 1 / a r, 1)`-polyad-regular, then `φ.addressComplex hj x` is
`(ε, 1 / a r, 1)`-partite-polyadic-regular on every `r`-subset of clusters (`2 ≤ r ≤ j`). -/
theorem Labelling.addressComplex_isPartitePolyadicRegular (φ : P.Labelling) {ε : ℝ}
    (hreg : ∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ P.polyads (j - 1), ∀ C ∈ P.parts j,
      C ⊆ crossCliquesOf P.cluster (j - 1) j Phat →
      IsPolyadRegular P.finpartition j ε (1 / (a j : ℝ)) 1 C Phat)
    {j : ℕ} (hj : j ∈ Icc 1 (k - 1)) (x : AddressSpace a (j + 1) j)
    (eΛ : Fin (j + 1) ≃ x.clusters) {r : ℕ} (hr : r ∈ Icc 2 j)
    {S : Finset (Fin (j + 1))} (hSr : #S = r) :
    (φ.addressComplex hj x).IsPartitePolyadicRegular (fun i ↦ P.cluster (eΛ i).1) S
      (hSr.le.trans (mem_Icc.mp hr).2) ε (1 / (a r : ℝ)) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by have := (mem_Icc.mp hr).1; omega⟩
  have hm := (mem_Icc.mp hr).2; have hjk := (mem_Icc.mp hj).2
  set Λ : Finset (Fin (a 1)) := S.image fun i ↦ (eΛ i).1
  have hΛsub : Λ ⊆ x.clusters := fun _ h ↦ let ⟨i, _, hi⟩ := mem_image.mp h; hi ▸ (eΛ i).2
  have hΛcard : #Λ = m + 2 := by
    rw [card_image_of_injective _ fun _ _ h ↦ eΛ.injective (Subtype.ext h), hSr]
  let z : AddressSpace a (m + 2) (m + 1) := x.restrict (by omega) Λ hΛsub hΛcard
  obtain ⟨hQeq, hpsub, hface_eq⟩ := partiteCliques_addressComplex_eq φ hj x eΛ hm hSr
  rw [HypergraphComplex.isPartitePolyadicRegular_iff]; intro Q hQ hpos hge
  have hSm1 : #S - 1 = m + 1 := by omega
  have hQ0 : Q 0 ⊆ (φ.addressComplex hj x).faces (m + 1) (by omega) := by
    have h := hQ 0
    rwa [HypergraphComplex.PolyadicCounting.faces_eq_of_eq _ hSm1 (hb := by omega)] at h
  have hU_eq : (univ.biUnion fun s : Fin 1 ↦
      HypergraphComplex.partiteCliques (fun i ↦ P.cluster (eΛ i).1) S (Q s)) =
      crossCliquesOf P.cluster (m + 1) (m + 2) (Q 0 ∩ φ.polyadOfAddress (m + 1) z) := by
    rw [show (univ.biUnion fun s : Fin 1 ↦
        HypergraphComplex.partiteCliques (fun i ↦ P.cluster (eΛ i).1) S (Q s)) =
        HypergraphComplex.partiteCliques (fun i ↦ P.cluster (eΛ i).1) S (Q 0) by ext M; simp]
    exact hQeq (Q 0) hQ0
  have hS_eq : (φ.addressComplex hj x).partiteSupportedCliques (fun i ↦ P.cluster (eΛ i).1) S
      (hSr.le.trans hm) =
      crossCliquesOf P.cluster (m + 1) (m + 2) (φ.polyadOfAddress (m + 1) z) := by
    rw [show (φ.addressComplex hj x).partiteSupportedCliques (fun i ↦ P.cluster (eΛ i).1) S
        (hSr.le.trans hm) = HypergraphComplex.partiteCliques (fun i ↦ P.cluster (eΛ i).1) S
          ((φ.addressComplex hj x).faces (#S - 1) (by omega)) by
        ext f; simp [HypergraphComplex.mem_partiteSupportedCliques,
          HypergraphComplex.mem_partiteCliques],
      HypergraphComplex.PolyadicCounting.faces_eq_of_eq _ hSm1 (hb := by omega),
      hQeq _ Subset.rfl, inter_eq_right.mpr hpsub]
  rw [hU_eq] at hpos hge ⊢; rw [hS_eq] at hge
  have hmIcc : m + 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hz_ne := (φ.mem_nonemptyAddresses_iff_crossCliques_nonempty hmIcc).mpr
    ((card_pos.mp hpos).mono fun _ he ↦ mem_crossCliquesOf.mpr
      ⟨(mem_crossCliquesOf.mp he).1, (mem_crossCliquesOf.mp he).2.trans inter_subset_right⟩)
  have hlt := x.label_lt (m + 2) (mem_Icc.mpr ⟨by omega, hm⟩) Λ
    (mem_powersetCard.mpr ⟨hΛsub, hΛcard⟩)
  have hregC' := isPolyadRegular_one_iff.mp (hreg (m + 2) (mem_Icc.mpr ⟨by omega, by omega⟩) _
    (mem_coe.mp ((φ.polyadOfAddress_bijOn hmIcc).mapsTo (mem_coe.mpr hz_ne))) _
    (mem_coe.mp ((φ.cellOfAddress_bijOn (by omega) (by omega)).mapsTo
      (Set.mk_mem_prod (mem_coe.mpr hz_ne) (mem_coe.mpr (mem_range.mpr hlt)))))
    ((subset_biUnion_of_mem (φ.cellOfAddress (m + 1) z) (mem_range.mpr hlt)).trans
      (φ.cellOfAddress_refines_polyadOfAddress (by omega) (by omega) z).subset))
    (Q 0 ∩ φ.polyadOfAddress (m + 1) z) inter_subset_right
  simp only [P.polyadSupportedCliques_finpartition] at hregC'
  have hsubQ : crossCliquesOf P.cluster (m + 1) (m + 2) (Q 0 ∩ φ.polyadOfAddress (m + 1) z) ⊆
      crossCliquesOf P.cluster (m + 1) (m + 2) (φ.polyadOfAddress (m + 1) z) := fun _ he ↦
    mem_crossCliquesOf.mpr ⟨(mem_crossCliquesOf.mp he).1,
      (mem_crossCliquesOf.mp he).2.trans inter_subset_right⟩
  rw [HypergraphComplex.PolyadicCounting.faces_eq_of_eq _ hSr (hb := hm),
    show (φ.addressComplex hj x).faces (m + 2) hm ∩
      crossCliquesOf P.cluster (m + 1) (m + 2) (Q 0 ∩ φ.polyadOfAddress (m + 1) z) =
      φ.cellOfAddress (m + 1) z (x.label (m + 2) Λ) ∩
        crossCliquesOf P.cluster (m + 1) (m + 2) (Q 0 ∩ φ.polyadOfAddress (m + 1) z) by
      rw [← inter_eq_right.mpr hsubQ, ← inter_assoc, hface_eq, inter_assoc]]
  exact hregC' hpos hge

/-- Explicit rank-`(k - 1)` hypergraph complex `\hat{𝒫}(K)` of a crossing `k`-set
`K ∈ crossEdgesOf P.cluster k`. -/
noncomputable def setComplex (P : PartitePartitionFamily k a V) (K : Finset V)
    (hK : K ∈ crossEdgesOf P.cluster k) : HypergraphComplex (k - 1) V :=
  let φ := P.exists_labelling.some
  have hk1 : k - 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by have := P.two_le_k; omega, le_rfl⟩
  have hKc : K ∈ crossEdgesOf P.cluster (k - 1 + 1) := by
    rwa [Nat.sub_add_cancel (by have := P.two_le_k; omega)]
  φ.addressComplex hk1 (φ.addressOfSet (k - 1) le_rfl K hKc)

/-- Equivalence between the polyad-regularity condition in `IsEquitable` and
`(ε, (1/a_2, ..., 1/a_{k-1}))`-regularity of `P.setComplex K hK` for every crossing `k`-set
`K ∈ crossEdgesOf P.cluster k`. -/
theorem isEquitable_regularity_iff_setComplex (P : PartitePartitionFamily k a V) {ε : ℝ} :
    (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ P.polyads (j - 1), ∀ C ∈ P.parts j,
      C ⊆ crossCliquesOf P.cluster (j - 1) j Phat →
      IsPolyadRegular P.finpartition j ε (1 / (a j : ℝ)) 1 C Phat) ↔
    (∀ K (hK : K ∈ crossEdgesOf P.cluster k) (eK : Fin k ≃ clusterSetOf P.cluster K),
      ∀ r (hr : r ∈ Icc 2 (k - 1)) (S : Finset (Fin k))
        (hS : S ∈ (univ : Finset (Fin k)).powersetCard r),
        (P.setComplex K hK).IsPartitePolyadicRegular (fun i ↦ P.cluster (eK i).1) S
          ((mem_powersetCard.mp hS).2.le.trans (mem_Icc.mp hr).2) ε (1 / (a r : ℝ)) 1) := by
  classical
  have hk2 := P.two_le_k; let φ := P.exists_labelling.some
  constructor
  · intro hreg K hK eK r hr S hS
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    let x := φ.addressOfSet m le_rfl K hK
    have hxcl : x.clusters = clusterSetOf P.cluster K := Labelling.addressOfSet_clusters _ _ _ _ _
    let eK' : Fin (m + 1) ≃ x.clusters := eK.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hxcl])
    exact φ.addressComplex_isPartitePolyadicRegular hreg (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      x eK' hr (mem_powersetCard.mp hS).2
  · intro hcomp j hj Phat hPhat C hC hCsub
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : m ∈ Icc 1 m := mem_Icc.mpr ⟨by omega, le_rfl⟩
    obtain ⟨e, heC⟩ := P.parts_nonempty j hj C hC
    have hecl := hCsub heC; have hec := (mem_crossCliquesOf.mp hecl).1
    have hcs_card : #(clusterSetOf P.cluster e) = j := P.card_clusterSetOf hec
    obtain ⟨Λ, hcsΛ, _, hΛc⟩ := exists_subset_between_ep (subset_univ (clusterSetOf P.cluster e))
      (n := m + 1) (by rw [hcs_card]; have := (mem_Icc.mp hj).2; omega)
      (by rw [card_univ, Fintype.card_fin]; exact P.k_le_a1)
    let extV : Fin (a 1) → V := fun s ↦ (P.cluster_nonempty s).choose
    have hextV : ∀ s, extV s ∈ P.cluster s := fun s ↦ (P.cluster_nonempty s).choose_spec
    have huniq := fun t s (h : extV t ∈ P.cluster s) ↦
      (P.existsUnique_cluster_mem (extV t)).unique (hextV t) h
    let K : Finset V := e ∪ (Λ \ clusterSetOf P.cluster e).image extV
    have hKcl : clusterSetOf P.cluster K = Λ := by
      ext s; simp only [mem_clusterSetOf, K, union_inter_distrib_right]
      refine ⟨fun ⟨v, hv⟩ ↦ (mem_union.mp hv).elim (fun h ↦ hcsΛ (mem_clusterSetOf.mpr ⟨v, h⟩))
        (fun h ↦ let ⟨t, ht, htv⟩ := mem_image.mp (mem_inter.mp h).1
          huniq t s (htv ▸ (mem_inter.mp h).2) ▸ (mem_sdiff.mp ht).1), fun hsΛ ↦ ?_⟩
      by_cases hse : s ∈ clusterSetOf P.cluster e
      · obtain ⟨v, hv⟩ := mem_clusterSetOf.mp hse; exact ⟨v, mem_union_left _ hv⟩
      · exact ⟨extV s, mem_union_right _ (mem_inter.mpr
          ⟨mem_image_of_mem extV (mem_sdiff.mpr ⟨hsΛ, hse⟩), hextV s⟩)⟩
    have hKc : K ∈ crossEdgesOf P.cluster (m + 1) := by
      have hdisj : Disjoint e ((Λ \ clusterSetOf P.cluster e).image extV) :=
        Finset.disjoint_left.mpr fun _ hve hvi ↦ let ⟨s, hs, hse⟩ := mem_image.mp hvi
          (mem_sdiff.mp hs).2 (mem_clusterSetOf.mpr ⟨extV s, mem_inter.mpr ⟨hse ▸ hve, hextV s⟩⟩)
      have hinj : Function.Injective extV := fun _ t h ↦ huniq _ t (h ▸ hextV t)
      refine mem_crossEdgesOf.mpr ⟨by
        rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj,
          card_sdiff_of_subset hcsΛ, (mem_crossEdgesOf.mp hec).1, hΛc, hcs_card]
        have := (mem_Icc.mp hj).2; omega, fun s ↦ ?_⟩
      rw [show K ∩ P.cluster s = (e ∩ P.cluster s) ∪
          (((Λ \ clusterSetOf P.cluster e).image extV) ∩ P.cluster s) by
          simp [K, union_inter_distrib_right]]
      by_cases hse : s ∈ clusterSetOf P.cluster e
      · have hemp : ((Λ \ clusterSetOf P.cluster e).image extV) ∩ P.cluster s = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun _ hv ↦
            let ⟨t, ht, htv⟩ := mem_image.mp (mem_inter.mp hv).1
            (mem_sdiff.mp ht).2 (huniq t s (htv ▸ (mem_inter.mp hv).2) ▸ hse)
        rw [hemp, union_empty]; exact (mem_crossEdgesOf.mp hec).2 s
      · rw [not_nonempty_iff_eq_empty.mp fun h ↦ hse (mem_clusterSetOf.mpr h), empty_union]
        exact card_le_one.mpr fun _ hu _ hv ↦ by
          rcases mem_image.mp (mem_inter.mp hu).1 with ⟨su, _, rfl⟩
          rcases mem_image.mp (mem_inter.mp hv).1 with ⟨sv, _, rfl⟩
          exact congrArg extV ((huniq su s (mem_inter.mp hu).2).trans
            (huniq sv s (mem_inter.mp hv).2).symm)
    let x := φ.addressOfSet m le_rfl K hKc
    have hxcl : x.clusters = clusterSetOf P.cluster K := Labelling.addressOfSet_clusters _ _ _ _ _
    let eK : Fin (m + 1) ≃ clusterSetOf P.cluster K :=
      (Finset.equivFinOfCardEq (P.card_clusterSetOf hKc)).symm
    let eK' : Fin (m + 1) ≃ x.clusters := eK.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hxcl])
    let S : Finset (Fin (m + 1)) := univ.filter fun i ↦ (eK i).1 ∈ clusterSetOf P.cluster e
    have hSimg : S.image (fun i ↦ (eK' i).1) = clusterSetOf P.cluster e := by
      ext s; simp only [mem_image, S, mem_filter, mem_univ, true_and, eK', Equiv.trans_apply,
        Equiv.subtypeEquivRight_apply_coe]
      exact ⟨fun ⟨_, h, heq⟩ ↦ heq ▸ h, fun hs ↦ ⟨eK.symm ⟨s, hKcl.symm ▸ hcsΛ hs⟩,
        by simpa using hs, by simp⟩⟩
    have hScard : #S = j := by
      rw [← card_image_of_injective S fun _ _ h ↦ eK'.injective (Subtype.ext h), hSimg, hcs_card]
    have hregK := hcomp K hKc eK j hj S (mem_powersetCard.mpr ⟨subset_univ _, hScard⟩)
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 2 := ⟨j - 2, by have := (mem_Icc.mp hj).1; omega⟩
    have hrm : r + 2 ≤ m := (mem_Icc.mp hj).2
    obtain ⟨hQeq, hpsub, hface_eq⟩ := partiteCliques_addressComplex_eq φ hm1 x eK' hrm hScard
    set z : AddressSpace a (r + 2) (r + 1) := x.restrict (by omega)
      (S.image fun i ↦ (eK' i).1)
      (fun _ h ↦ let ⟨i, _, hi⟩ := mem_image.mp h; hi ▸ (eK' i).2)
      (by rw [card_image_of_injective _ fun _ _ h ↦ eK'.injective (Subtype.ext h), hScard])
    have hz_eq : z = φ.addressOfSet (r + 1) (by omega) e hec :=
      AddressSpace.eq_of_isSubAddress_of_clusters_eq (x.restrict_isSubAddress _ _ _ _)
        (φ.addressOfSet_isSubAddress (by omega) le_rfl hec hKc subset_union_left)
        (by rw [AddressSpace.restrict_clusters, hSimg, Labelling.addressOfSet_clusters])
    have hr1Icc : r + 1 ∈ Icc 1 m := mem_Icc.mpr ⟨by omega, by omega⟩
    have hPhat_eq : φ.polyadOfAddress (r + 1) z = Phat := by
      rw [hz_eq, φ.polyadOfAddress_addressOfSet hr1Icc hec]
      exact P.polyadOfSet_eq_of_mem_crossCliques hr1Icc hPhat hecl
    have hlabel_eq : x.label (r + 2) (S.image fun i ↦ (eK' i).1) = φ.toFun (r + 2) C := by
      rw [hSimg]; have hsp := P.subEdgeOfClusters_spec hKc (hKcl.symm ▸ hcsΛ)
      simpa [P.eq_of_subset_of_clusterSetOf_eq hKc hsp.1 subset_union_left hsp.2.1,
        P.cellOfEdge_eq_of_mem hj hC heC] using φ.addressOfSet_label m le_rfl K hKc hj
        (mem_powersetCard.mpr ⟨hKcl.symm ▸ hcsΛ, hcs_card⟩)
    have hCeq : φ.cellOfAddress (r + 1) z (x.label (r + 2) (S.image fun i ↦ (eK' i).1)) = C := by
      rw [hlabel_eq]
      obtain ⟨J', heJ', hJ'K, hJ'c⟩ := exists_subset_between_ep (s := e) (t := K) (n := r + 3)
        subset_union_left (by rw [(mem_crossEdgesOf.mp hec).1]; omega)
        (by rw [(mem_crossEdgesOf.mp hKc).1]; omega)
      have hJ'cl : J' ∈ crossEdgesOf P.cluster (r + 3) := hJ'c ▸ P.subset_mem_crossEdgesOf hKc hJ'K
      let y := φ.addressOfSet (r + 2) hrm J' hJ'cl
      have he_poly : e ∈ φ.polyadOfAddress (r + 2) y := by
        rw [φ.polyadOfAddress_addressOfSet (mem_Icc.mpr ⟨by omega, hrm⟩) hJ'cl,
          P.polyadOfSet_eq_biUnion_cellOfEdge (by omega) hrm hJ'cl]
        exact mem_biUnion.mpr ⟨e, mem_powersetCard.mpr ⟨heJ', (mem_crossEdgesOf.mp hec).1⟩,
          (P.cellOfEdge_mem hj hec).2⟩
      rw [φ.polyadOfAddress_eq_biUnion_cellOfAddress (by omega)] at he_poly
      rcases mem_biUnion.mp he_poly with ⟨w, hw, hew⟩
      have hwy := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hw).2
      have hwlt := y.label_lt (r + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩) w.clusters
        (mem_powersetCard.mpr ⟨hwy.2.1, w.card_clusters⟩)
      have hwz : w = z := AddressSpace.eq_of_isSubAddress_of_clusters_eq (mem_filter.mp hw).2
        (hz_eq ▸ φ.addressOfSet_isSubAddress (by omega) hrm hec hJ'cl heJ')
        ((clusterSetOf_mem_cellOfAddress (by omega) hrm φ hwlt hew).2.symm.trans
          (by rw [hz_eq, Labelling.addressOfSet_clusters]))
      subst hwz
      have hsp := P.subEdgeOfClusters_spec hJ'cl (clusterSetOf_mono heJ')
      have hylab : y.label (r + 2) z.clusters = φ.toFun (r + 2) C := by
        rw [show z.clusters = clusterSetOf P.cluster e by
          rw [hz_eq, Labelling.addressOfSet_clusters]]
        simpa [P.eq_of_subset_of_clusterSetOf_eq hJ'cl hsp.1 heJ' hsp.2.1,
          P.cellOfEdge_eq_of_mem hj hC heC] using φ.addressOfSet_label (r + 2) hrm J' hJ'cl
          (mem_Icc.mpr ⟨by omega, le_rfl⟩)
          (mem_powersetCard.mpr ⟨clusterSetOf_mono heJ', hcs_card⟩)
      rw [hylab] at hew
      have hcell_f := mem_coe.mp ((φ.cellOfAddress_bijOn (by omega) hrm).mapsTo
        (Set.mk_mem_prod (mem_coe.mpr ((φ.mem_nonemptyAddresses_iff_crossCliques_nonempty
          hr1Icc).mpr ⟨e, hPhat_eq.symm ▸ hecl⟩))
          (mem_coe.mpr (mem_range.mpr (φ.lt_a (r + 2) hj C hC)))))
      exact by_contra fun hne ↦
        Finset.disjoint_left.mp (P.parts_disjoint (r + 2) hj hcell_f hC hne) hew heC
    rw [isPolyadRegular_one_iff]; intro Q hQ hpos hge
    simp only [P.polyadSupportedCliques_finpartition] at hpos hge ⊢
    rw [HypergraphComplex.isPartitePolyadicRegular_iff] at hregK
    have hSm1 : #S - 1 = r + 1 := by omega
    have hsc : P.setComplex K hKc = φ.addressComplex hm1 x := rfl
    have hres := hregK (fun _ ↦ Q) (fun _ ↦ hsc.symm ▸ by
      rw [HypergraphComplex.PolyadicCounting.faces_eq_of_eq _ hSm1 (hb := by omega)]
      exact hQ.trans (hPhat_eq.symm ▸ hpsub))
    rw [hsc] at hres
    have hU_eq : (univ.biUnion fun _ : Fin 1 ↦
        HypergraphComplex.partiteCliques (fun i ↦ P.cluster (eK i).1) S Q) =
        crossCliquesOf P.cluster (r + 1) (r + 2) Q := by
      rw [show (univ.biUnion fun _ : Fin 1 ↦
          HypergraphComplex.partiteCliques (fun i ↦ P.cluster (eK i).1) S Q) =
          HypergraphComplex.partiteCliques (fun i ↦ P.cluster (eK' i).1) S Q by ext M; simp [eK'],
        hQeq Q (hQ.trans (hPhat_eq.symm ▸ hpsub)), inter_eq_left.mpr (hPhat_eq.symm ▸ hQ)]
    have hS_eq : (φ.addressComplex hm1 x).partiteSupportedCliques (fun i ↦ P.cluster (eK i).1) S
        (by omega) = crossCliquesOf P.cluster (r + 1) (r + 2) Phat := by
      rw [show (φ.addressComplex hm1 x).partiteSupportedCliques (fun i ↦ P.cluster (eK i).1) S
            (by omega) = HypergraphComplex.partiteCliques (fun i ↦ P.cluster (eK' i).1) S
            ((φ.addressComplex hm1 x).faces (#S - 1) (by omega)) by
          ext f; simp [HypergraphComplex.mem_partiteSupportedCliques,
            HypergraphComplex.mem_partiteCliques, eK'],
        HypergraphComplex.PolyadicCounting.faces_eq_of_eq _ hSm1 (hb := by omega),
        hQeq _ Subset.rfl, inter_eq_right.mpr hpsub, hPhat_eq]
    have hF_eq : (φ.addressComplex hm1 x).faces #S (by omega) ∩
        crossCliquesOf P.cluster (r + 1) (r + 2) Q =
        C ∩ crossCliquesOf P.cluster (r + 1) (r + 2) Q := by
      have hsubQ : crossCliquesOf P.cluster (r + 1) (r + 2) Q ⊆
          crossCliquesOf P.cluster (r + 1) (r + 2) (φ.polyadOfAddress (r + 1) z) := fun f hf ↦
        mem_crossCliquesOf.mpr ⟨(mem_crossCliquesOf.mp hf).1,
          (mem_crossCliquesOf.mp hf).2.trans (hPhat_eq.symm ▸ hQ)⟩
      rw [HypergraphComplex.PolyadicCounting.faces_eq_of_eq _ hScard (hb := hrm),
        ← inter_eq_right.mpr hsubQ, ← inter_assoc, hface_eq, hCeq, inter_assoc]
    rw [hU_eq, hS_eq, hF_eq] at hres; exact hres hpos hge

private lemma simplexCliques_addressComplex_eq (φ : P.Labelling) {j : ℕ}
    (hj : j ∈ Icc 1 (k - 1)) (x : AddressSpace a (j + 1) j) (eΛ : Fin (j + 1) ≃ x.clusters) :
    (φ.addressComplex hj x).simplexCliques (fun r ↦ P.cluster (eΛ r).1) =
      crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x) := by
  let Vx : Fin (j + 1) → Finset V := fun r ↦ P.cluster (eΛ r).1
  have hJ_top : (φ.addressComplex hj x).faces j le_rfl = φ.polyadOfAddress j x := by
    cases j with
    | zero => have := (mem_Icc.mp hj).1; omega
    | succ j' =>
      cases j' with
      | zero => rw [φ.addressComplex_faces_one hj x le_rfl, Labelling.polyadOfAddress_one]
      | succ m =>
        rw [φ.addressComplex_faces_add_two hj x le_rfl,
          φ.polyadOfAddress_eq_biUnion_cellOfAddress (by omega)]
  have hbi : univ.biUnion Vx = x.clusters.biUnion P.cluster := by
    ext v; simp only [mem_biUnion, mem_univ, true_and, Vx]
    exact ⟨fun ⟨r, hv⟩ ↦ ⟨(eΛ r).1, (eΛ r).2, hv⟩,
      fun ⟨s, hs, hv⟩ ↦ ⟨eΛ.symm ⟨s, hs⟩, by simpa using hv⟩⟩
  ext M; simp only [HypergraphComplex.mem_simplexCliques, mem_powersetCard,
    mem_crossCliquesOf, mem_crossEdgesOf, hJ_top]
  refine ⟨fun ⟨⟨hMsub, hMcard⟩, hcross, hpow⟩ ↦ ⟨⟨hMcard, fun s ↦ ?_⟩, hpow⟩,
    fun ⟨⟨hMcard, hle1⟩, hpow⟩ ↦ ?_⟩
  · by_cases hs : s ∈ x.clusters
    · exact (show #(M ∩ P.cluster s) = 1 by simpa [Vx] using hcross (eΛ.symm ⟨s, hs⟩)).le
    · have hemp : M ∩ P.cluster s = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        obtain ⟨r, _, hvr⟩ := mem_biUnion.mp (hMsub (mem_inter.mp hv).1)
        exact hs ((P.existsUnique_cluster_mem v).unique hvr (mem_inter.mp hv).2 ▸ (eΛ r).2)
      rw [hemp, card_empty]; omega
  · have hMcl : clusterSetOf P.cluster M = x.clusters := eq_of_subset_of_card_le (fun s hs ↦ by
      obtain ⟨v, hv⟩ := mem_clusterSetOf.mp hs
      obtain ⟨f, hfv, hfc⟩ := exists_subset_card_eq (s := M.erase v) (n := j - 1)
        (by rw [card_erase_of_mem (mem_inter.mp hv).1, hMcard]; omega)
      have hfmem : insert v f ∈ M.powersetCard j := mem_powersetCard.mpr
        ⟨insert_subset (mem_inter.mp hv).1 (hfv.trans (erase_subset _ _)),
          by rw [card_insert_of_notMem fun h ↦ (mem_erase.mp (hfv h)).1 rfl, hfc]
             have := (mem_Icc.mp hj).1; omega⟩
      have hpart := (HypergraphComplex.isPartiteComplex_iff.mp
        (φ.addressComplex_isPartiteComplex hj x eΛ)).2.1 j le_rfl _ (hJ_top ▸ hpow hfmem)
      obtain ⟨r, _, hvr⟩ := mem_biUnion.mp (hpart.1 (mem_insert_self v f))
      exact (P.existsUnique_cluster_mem v).unique hvr (mem_inter.mp hv).2 ▸ (eΛ r).2)
      (by rw [x.card_clusters, P.card_clusterSetOf (mem_crossEdgesOf.mpr ⟨hMcard, hle1⟩)])
    refine ⟨⟨fun v hv ↦ ?_, hMcard⟩, fun r ↦ le_antisymm (hle1 (eΛ r).1)
      (card_pos.mpr (mem_clusterSetOf.mp (hMcl.symm ▸ (eΛ r).2))), hpow⟩
    obtain ⟨s, hvs, _⟩ := P.existsUnique_cluster_mem v; rw [hbi]
    exact mem_biUnion.mpr ⟨s, hMcl ▸ mem_clusterSetOf.mpr ⟨v, mem_inter.mpr ⟨hv, hvs⟩⟩, hvs⟩

/-- **Bijection, Counting, and Complex Regularity Lemma**:
for `2 ≤ k ≤ t` and `0 < γ < 1`, there exists `ε₀ > 0` such that every `t`-bounded
`(1 / a 1, ε, lam)`-equitable `P : PartitePartitionFamily k a V` (`0 ≤ ε ≤ ε₀`) satisfies the
`(1 ± γ)` simplex-counting formula on every `φ.polyadOfAddress j x`, has
`φ.nonemptyAddresses j _ = univ`, and makes `φ.polyadOfAddress j` and `φ.cellOfAddress j`
bijections on the full address spaces. -/
theorem exists_eps_all_nonemptyAddresses.{u} {k t : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] {a : ℕ → ℕ}
        (P : PartitePartitionFamily k a V) (φ : P.Labelling) {ε lam : ℝ},
        0 ≤ ε → ε ≤ ε₀ → P.IsBounded t → P.IsEquitable (1 / (a 1 : ℝ)) ε lam →
        (∀ j ∈ Icc 1 (k - 1), ∀ x : AddressSpace a (j + 1) j,
          |(#(crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)) : ℝ) -
            (∏ s ∈ x.clusters, (#(P.cluster s) : ℝ)) *
              (∏ i ∈ Icc 2 j, (1 / (a i : ℝ)) ^ ((j + 1).choose i))| ≤
            γ * ((∏ s ∈ x.clusters, (#(P.cluster s) : ℝ)) *
              (∏ i ∈ Icc 2 j, (1 / (a i : ℝ)) ^ ((j + 1).choose i))) ∧
          (crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)).Nonempty) ∧
        (∀ j (hj : j ∈ Icc 1 (k - 1)), φ.nonemptyAddresses j (mem_Icc.mp hj).2 = univ) ∧
        (∀ j ∈ Icc 1 (k - 1),
          Set.BijOn (φ.polyadOfAddress j) Set.univ (P.polyads j : Set (Finset (Finset V)))) ∧
        (∀ j, 1 ≤ j → j + 1 ≤ k - 1 →
          Set.BijOn (fun p : AddressSpace a (j + 1) j × ℕ ↦ φ.cellOfAddress j p.1 p.2)
            (Set.univ ×ˢ (range (a (j + 1)) : Set ℕ))
            (P.parts (j + 1) : Set (Finset (Finset V)))) := by
  classical
  have hd₀ : (0 : ℝ) < 1 / (t : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hex_j := fun j (hj : j ∈ Icc 2 (k - 1)) ↦
    HypergraphComplex.exists_eps_simplex_counting_uniform.{u} (mem_Icc.mp hj).1 (Nat.le_succ j)
      hγ0 hd₀
  let ε_of (j : ℕ) : ℝ := if h : j ∈ Icc 2 (k - 1) then (hex_j j h).choose else 1
  let S_ε : Finset ℝ := insert 1 ((Icc 2 (k - 1)).image ε_of)
  have hS_ne : S_ε.Nonempty := ⟨1, mem_insert_self _ _⟩
  let ε₀ : ℝ := S_ε.min' hS_ne
  have hε₀_pos : 0 < ε₀ := by
    rcases mem_insert.mp (min'_mem S_ε hS_ne) with h1 | himg
    · change 0 < S_ε.min' hS_ne; rw [h1]; exact one_pos
    · rcases mem_image.mp himg with ⟨j, hj, hje⟩
      change 0 < S_ε.min' hS_ne; rw [← hje]; simp only [ε_of, hj, ↓reduceDIte]
      exact (hex_j j hj).choose_spec.1
  have hε₀_le : ∀ j (hj : j ∈ Icc 2 (k - 1)), ε₀ ≤ (hex_j j hj).choose := fun j hj ↦ by
    simpa only [ε_of, hj, ↓reduceDIte] using
      min'_le S_ε (ε_of j) (mem_insert_of_mem (mem_image_of_mem ε_of hj))
  refine ⟨ε₀, hε₀_pos, min'_le S_ε 1 (mem_insert_self _ _),
    fun V _ _ a P φ ε _ hε0 hε_le ht heq ↦ ?_⟩
  have hcount_all : ∀ j ∈ Icc 1 (k - 1), ∀ x : AddressSpace a (j + 1) j,
      |(#(crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)) : ℝ) -
        (∏ s ∈ x.clusters, (#(P.cluster s) : ℝ)) *
          (∏ i ∈ Icc 2 j, (1 / (a i : ℝ)) ^ ((j + 1).choose i))| ≤
        γ * ((∏ s ∈ x.clusters, (#(P.cluster s) : ℝ)) *
          (∏ i ∈ Icc 2 j, (1 / (a i : ℝ)) ^ ((j + 1).choose i))) ∧
      (crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)).Nonempty := fun j hj x ↦ by
    let eΛ : Fin (j + 1) ≃ x.clusters := (Finset.equivFinOfCardEq x.card_clusters).symm
    have hprod_eq : (∏ r : Fin (j + 1), (#(P.cluster (eΛ r).1) : ℝ)) =
        ∏ s ∈ x.clusters, (#(P.cluster s) : ℝ) :=
      (prod_coe_sort x.clusters fun s ↦ (#(P.cluster s) : ℝ)) ▸
        Fintype.prod_equiv eΛ _ _ fun _ ↦ rfl
    have hsimp_eq := simplexCliques_addressComplex_eq φ hj x eΛ
    have ha_pos : ∀ i ∈ Icc 2 j, 1 ≤ a i := fun i hi ↦ by
      have hi2 : i ∈ Icc 2 (k - 1) :=
        mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (mem_Icc.mp hj).2⟩
      obtain ⟨S, _, hSc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (a 1)))) (n := i)
        (by rw [card_univ, Fintype.card_fin]; have := (mem_Icc.mp hi2).2; have := P.k_le_a1; omega)
      obtain ⟨e, he, _⟩ := P.exists_crossEdge_clusterSetOf S
      rw [hSc, ← P.parts_cover i hi2] at he; rcases mem_biUnion.mp he with ⟨C, hC, _⟩
      rcases P.parts_refines i hi2 C hC with ⟨Phat, hPhat, hCPhat⟩
      rw [← P.parts_card_in_polyad i hi2 Phat hPhat]
      exact card_pos.mpr ⟨C, mem_filter.mpr ⟨hC, hCPhat⟩⟩
    have hbound : |(#(crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)) : ℝ) -
        (∏ s ∈ x.clusters, (#(P.cluster s) : ℝ)) *
          (∏ i ∈ Icc 2 j, (1 / (a i : ℝ)) ^ ((j + 1).choose i))| ≤
        γ * ((∏ s ∈ x.clusters, (#(P.cluster s) : ℝ)) *
          (∏ i ∈ Icc 2 j, (1 / (a i : ℝ)) ^ ((j + 1).choose i))) := by
      rcases eq_or_lt_of_le (mem_Icc.mp hj).1 with rfl | hj2
      · have hIcc : Icc 2 1 = ∅ := Icc_eq_empty (by omega)
        have habs := HypergraphComplex.abs_card_simplexCliques_sub_expected_le (k := 1) (ℓ := 2)
          le_rfl (by omega) (φ.addressComplex_isPartiteComplex hj x eΛ) hε0 (d := fun _ ↦ 1)
          (fun _ _ _ ↦ by omega)
          (fun _ hi ↦ by have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2; omega)
        rw [hsimp_eq, hprod_eq, hIcc, prod_empty, mul_one, sum_empty, zero_mul] at habs
        rw [hIcc, prod_empty, mul_one]
        exact habs.trans (mul_nonneg hγ0.le (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
      · have hjIcc : j ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨hj2, (mem_Icc.mp hj).2⟩
        have hmain := (hex_j j hjIcc).choose_spec.2.2 (φ.addressComplex_isPartiteComplex hj x eΛ)
          hε0 (hε_le.trans (hε₀_le j hjIcc)) (d_lvl := fun i ↦ 1 / (a i : ℝ))
          (fun i hi ↦ ⟨one_div_le_one_div_of_le (Nat.cast_pos.mpr (ha_pos i hi))
              (by exact_mod_cast (P.isBounded_iff.mp ht i (mem_Icc.mpr
                ⟨by have := (mem_Icc.mp hi).1; omega, (mem_Icc.mp hi).2.trans (mem_Icc.mp hj).2⟩))),
            div_le_one_of_le₀ (by exact_mod_cast ha_pos i hi) (Nat.cast_nonneg _)⟩)
          (fun i hi S hS ↦ φ.addressComplex_isPartitePolyadicRegular heq.2.2 hj x eΛ hi
            (mem_powersetCard.mp hS).2)
        rwa [hsimp_eq, hprod_eq] at hmain
    set E := (∏ s ∈ x.clusters, (#(P.cluster s) : ℝ)) *
        (∏ i ∈ Icc 2 j, (1 / (a i : ℝ)) ^ ((j + 1).choose i))
    have hmul_pos : 0 < E :=
      mul_pos (prod_pos fun s _ ↦ Nat.cast_pos.mpr (card_pos.mpr (P.cluster_nonempty s)))
        (prod_pos fun i hi ↦ pow_pos (by have := ha_pos i hi; positivity) _)
    exact ⟨hbound, card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by
      have hlo := (abs_le.mp hbound).1
      have hpos : (0 : ℝ) < (1 - γ) * E := mul_pos (sub_pos.mpr hγ1) hmul_pos
      rw [sub_mul, one_mul] at hpos; linarith))⟩
  refine ⟨hcount_all, fun j hj ↦ eq_univ_iff_forall.mpr fun x ↦
      (φ.mem_nonemptyAddresses_iff_crossCliques_nonempty hj).mpr (hcount_all j hj x).2,
    fun j hj ↦ (φ.polyadOfAddress_bijective_of_all_nonempty hj fun x ↦ (hcount_all j hj x).2).1,
    fun j hj1 hj2 ↦ (φ.polyadOfAddress_bijective_of_all_nonempty (mem_Icc.mpr ⟨hj1, by omega⟩)
      fun x ↦ (hcount_all j (mem_Icc.mpr ⟨hj1, by omega⟩) x).2).2 hj2⟩

end ComplexAndCounting

end PartitePartitionFamily
end TauCeti
