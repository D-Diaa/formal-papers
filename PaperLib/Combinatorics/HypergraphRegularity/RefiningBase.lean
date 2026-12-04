module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicRebalancing
import PaperLib.Combinatorics.HypergraphRegularity.PolyadicGraphBase

/-!
# Base Infrastructure for Refining Hypergraph Regularity

This module supplies the core definitions and base case for the mutual induction proving the
Rödl–Schacht Regular Approximation Lemma.

## Main declarations

- `PartitePartitionFamily.polyadBlocks` and its disjointness, covering, and refinement lemmas,
- `PartitePartitionFamily.irregularPolyadEdges` and `PartitePartitionFamily.card_polyad_le_pow`,
- `PartitePartitionFamily.revector` preservation lemmas,
- `PartitionRAL` and `RefiningRL` inductive predicates,
- `refiningRL_two`: base case `k = 2` from Szemerédi's seeded graph regularity lemma,
- `exists_venn_refinement`: common Venn refinement of `P₀.parts m` and witness polyad subsets.
-/

open Finset
open scoped symmDiff

namespace TauCeti

public section

/-! ### Core definitions: polyad blocks, irregular edges, `revector` API -/

namespace PartitePartitionFamily

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Top-level polyad cross-clique partition `{K_P(Phat) | Phat ∈ P.polyads (k - 1)}`. -/
@[expose] noncomputable def polyadBlocks {k : ℕ} {a : ℕ → ℕ}
    (P : PartitePartitionFamily k a V) : Finset (Finset (Finset V)) :=
  (P.polyads (k - 1)).image (crossCliquesOf P.cluster (k - 1) k)

lemma polyadBlocks_def {k : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily k a V) :
    P.polyadBlocks = (P.polyads (k - 1)).image (crossCliquesOf P.cluster (k - 1) k) := rfl

lemma polyadBlocks_pairwiseDisjoint {k : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily k a V) :
    (P.polyadBlocks : Set (Finset (Finset V))).PairwiseDisjoint id := by
  intro B₁ hB₁ B₂ hB₂ hne
  rcases mem_image.mp hB₁ with ⟨P₁, hP₁, rfl⟩
  rcases mem_image.mp hB₂ with ⟨P₂, hP₂, rfl⟩
  have hPne : P₁ ≠ P₂ := fun h ↦ hne (by rw [h])
  have h2 := P.two_le_k
  exact P.polyads_crossCliques_disjoint (mem_Icc.mpr ⟨by omega, le_rfl⟩) hP₁ hP₂ hPne

lemma polyadBlocks_biUnion {k : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily k a V) :
    P.polyadBlocks.biUnion id = crossEdgesOf P.cluster k := by
  have h2 := P.two_le_k; have hsub : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  ext e; simp only [polyadBlocks, mem_biUnion, mem_image, id]
  constructor
  · rintro ⟨B, ⟨Phat, _, rfl⟩, he⟩
    exact (mem_crossCliquesOf.mp he).1
  · intro he
    have he' : e ∈ crossEdgesOf P.cluster (k - 1 + 1) := hsub.symm ▸ he
    have hPhat : P.polyadOfSet (k - 1) e ∈ P.polyads (k - 1) :=
      P.polyadOfSet_mem_polyads (mem_Icc.mpr ⟨by omega, le_rfl⟩) he'
    refine ⟨crossCliquesOf P.cluster (k - 1) k (P.polyadOfSet (k - 1) e),
      ⟨P.polyadOfSet (k - 1) e, hPhat, rfl⟩, ?_⟩
    simpa only [hsub] using P.mem_crossCliquesOf_polyadOfSet (by omega) le_rfl he'

lemma polyadBlocks_subset {k : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily k a V) :
    P.polyadBlocks.biUnion id ⊆ (univ : Finset V).powersetCard k := by
  rw [P.polyadBlocks_biUnion]
  exact fun e he ↦ mem_powersetCard.mpr ⟨subset_univ _, (mem_crossEdgesOf.mp he).1⟩

lemma polyadBlocks_refines_of_refines {k : ℕ} {aP aQ : ℕ → ℕ}
    {P : PartitePartitionFamily k aP V} {Q : PartitePartitionFamily k aQ V}
    (href : P.Refines Q) {C : Finset (Finset V)} (hC : C ∈ P.polyadBlocks)
    (hne : (C ∩ crossEdgesOf Q.cluster k).Nonempty) :
    ∃ B ∈ Q.polyadBlocks, C ⊆ B := by
  have h2 := P.two_le_k; have hsub : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have hj : k - 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
  rcases mem_image.mp hC with ⟨Qhat, hQhat, rfl⟩
  obtain ⟨e₀, he₀⟩ := hne
  have heQ : e₀ ∈ crossEdgesOf Q.cluster (k - 1 + 1) := hsub.symm ▸ (mem_inter.mp he₀).2
  set Phat := Q.polyadOfSet (k - 1) e₀
  have hPhat : Phat ∈ Q.polyads (k - 1) := Q.polyadOfSet_mem_polyads hj heQ
  have hmemP : e₀ ∈ crossCliquesOf Q.cluster (k - 1) k Phat := by
    simpa only [hsub] using Q.mem_crossCliquesOf_polyadOfSet (by omega) le_rfl heQ
  have hpar := polyad_exact_partition_of_refines href (mem_Icc.mpr ⟨h2, le_rfl⟩) hPhat
  set S := (P.polyads (k - 1)).filter fun Q' ↦
    crossCliquesOf P.cluster (k - 1) k Q' ⊆ crossCliquesOf Q.cluster (k - 1) k Phat
  have hS_cov : S.biUnion (crossCliquesOf P.cluster (k - 1) k) =
      crossCliquesOf Q.cluster (k - 1) k Phat := hpar.2.1
  have heS : e₀ ∈ S.biUnion (crossCliquesOf P.cluster (k - 1) k) := hS_cov.symm ▸ hmemP
  rcases mem_biUnion.mp heS with ⟨Qhat', hQhat'S, heQ'⟩
  have h1 := P.polyadOfSet_eq_of_mem_crossCliques hj hQhat
    (by simpa only [hsub] using (mem_inter.mp he₀).1)
  have h2eq := P.polyadOfSet_eq_of_mem_crossCliques hj (mem_filter.mp hQhat'S).1
    (by simpa only [hsub] using heQ')
  have hQhat_in_S : Qhat ∈ S := (h1.symm.trans h2eq) ▸ hQhat'S
  exact ⟨crossCliquesOf Q.cluster (k - 1) k Phat, mem_image_of_mem _ hPhat,
    hS_cov ▸ subset_biUnion_of_mem (crossCliquesOf P.cluster (k - 1) k) hQhat_in_S⟩

/-- Union of `K_P(Phat)` over all top-level polyads `Phat ∈ P.polyads (k - 1)` that fail
`(δ, 1)`-self-regularity for at least one color `b : Fin s` of `χ`. -/
@[expose] noncomputable def irregularPolyadEdges {k s : ℕ} {a : ℕ → ℕ}
    (P : PartitePartitionFamily k a V) (δ : ℝ) (χ : Finset V → Fin s) : Finset (Finset V) := by
  classical
  exact (P.polyads (k - 1)).biUnion fun Phat ↦
    if ∀ b : Fin s, IsPolyadSelfRegular P.finpartition k δ 1
        ((crossCliquesOf P.cluster (k - 1) k Phat).filter fun e ↦ χ e = b) Phat
    then ∅
    else crossCliquesOf P.cluster (k - 1) k Phat

lemma mem_irregularPolyadEdges {k s : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily k a V)
    (δ : ℝ) (χ : Finset V → Fin s) {e : Finset V} :
    e ∈ P.irregularPolyadEdges δ χ ↔
      ∃ Phat ∈ P.polyads (k - 1),
        (¬ ∀ b : Fin s, IsPolyadSelfRegular P.finpartition k δ 1
          ((crossCliquesOf P.cluster (k - 1) k Phat).filter fun f ↦ χ f = b) Phat) ∧
        e ∈ crossCliquesOf P.cluster (k - 1) k Phat := by
  classical
  simp only [irregularPolyadEdges, mem_biUnion]
  constructor
  · rintro ⟨Phat, hPhat, he⟩
    split_ifs at he with hall
    · exact (notMem_empty e he).elim
    · exact ⟨Phat, hPhat, hall, he⟩
  · rintro ⟨Phat, hPhat, hnot, he⟩
    exact ⟨Phat, hPhat, by simp [hnot, he]⟩

/-- Every `j`-polyad of `P` has cardinality at most `|V| ^ j`. -/
lemma card_polyad_le_pow {k : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily k a V) {j : ℕ}
    (hj : j ∈ Icc 1 (k - 1)) {Phat : Finset (Finset V)} (hPhat : Phat ∈ P.polyads j) :
    #Phat ≤ (Fintype.card V) ^ j := by
  have hj1 := (mem_Icc.mp hj).1; have hjk := (mem_Icc.mp hj).2
  rcases (P.mem_polyads_iff hj).mp hPhat with ⟨J, hJ, rfl⟩
  have hsub : P.polyadOfSet j J ⊆ (univ : Finset V).powersetCard j := by
    intro f hf
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · obtain ⟨φ⟩ := P.exists_labelling
      rw [← φ.polyadOfAddress_addressOfSet hj hJ, Labelling.polyadOfAddress_one] at hf
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hf).2⟩
    · rw [P.polyadOfSet_eq_biUnion_cellOfEdge hj1 hjk hJ] at hf
      rcases mem_biUnion.mp hf with ⟨I, hI, hfI⟩
      have hIc := (mem_powersetCard.mp hI).2 ▸
        P.subset_mem_crossEdgesOf hJ (mem_powersetCard.mp hI).1
      have hC := (P.cellOfEdge_mem (mem_Icc.mpr ⟨hj2, hjk⟩) hIc).1
      have hsubC : P.cellOfEdge j I ⊆ crossEdgesOf P.cluster j :=
        P.parts_cover j (mem_Icc.mpr ⟨hj2, hjk⟩) ▸ subset_biUnion_of_mem id hC
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_crossEdgesOf.mp (hsubC hfI)).1⟩
  calc #(P.polyadOfSet j J) ≤ #((univ : Finset V).powersetCard j) := card_le_card hsub
    _ = (Fintype.card V).choose j := by rw [card_powersetCard, card_univ]
    _ ≤ (Fintype.card V).descFactorial j := by
        rw [Nat.choose_eq_descFactorial_div_factorial]; exact Nat.div_le_self _ _
    _ ≤ (Fintype.card V) ^ j := Nat.descFactorial_le_pow _ _

/-- Exposed re-indexing of `P : PartitePartitionFamily m a V` to `extendVec a m M` without
altering any cluster, part, or polyad. -/
@[expose] def revectorExt {m : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily m a V) (M : ℕ) :
    PartitePartitionFamily m (extendVec a m M) V where
  two_le_k := P.two_le_k
  k_le_a1 := P.k_le_a1
  cluster := P.cluster
  cluster_disjoint := P.cluster_disjoint
  cluster_nonempty := P.cluster_nonempty
  cluster_cover := P.cluster_cover
  parts := P.parts
  parts_nonempty := P.parts_nonempty
  parts_disjoint := P.parts_disjoint
  parts_cover := P.parts_cover
  parts_refines := P.parts_refines
  parts_card_in_polyad j hj Phat hPhat :=
    (P.parts_card_in_polyad j hj Phat hPhat).trans
      (extendVec_of_ne a (by have := P.two_le_k; have := (mem_Icc.mp hj).2; omega) M).symm

@[simp] lemma revectorExt_cluster {m : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily m a V) (M : ℕ) :
    (P.revectorExt M).cluster = P.cluster := rfl

@[simp] lemma revectorExt_parts {m : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily m a V) (M : ℕ) :
    (P.revectorExt M).parts = P.parts := rfl

lemma revectorExt_finpartition {m : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily m a V) (M : ℕ) :
    (P.revectorExt M).finpartition = P.finpartition :=
  Finpartition.ext (by simp [finpartition_parts]; rfl)

lemma revectorExt_polyads {m : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily m a V) (M : ℕ)
    {j : ℕ} (hj : j ∈ Icc 1 (m - 1)) : (P.revectorExt M).polyads j = P.polyads j := by
  have hps : ∀ {J : Finset V}, J ∈ crossEdgesOf P.cluster (j + 1) →
      (P.revectorExt M).polyadOfSet j J = P.polyadOfSet j J := fun {J} hJ ↦ by
    have hjm := (mem_Icc.mp hj).2
    rcases eq_or_lt_of_le (mem_Icc.mp hj).1 with rfl | hj2
    · obtain ⟨φR⟩ := (P.revectorExt M).exists_labelling; obtain ⟨φP⟩ := P.exists_labelling
      have hJR : J ∈ crossEdgesOf (P.revectorExt M).cluster (1 + 1) := hJ
      rw [← φR.polyadOfAddress_addressOfSet hj hJR, ← φP.polyadOfAddress_addressOfSet hj hJ,
        Labelling.polyadOfAddress_one, Labelling.polyadOfAddress_one,
        Labelling.addressOfSet_clusters, Labelling.addressOfSet_clusters]; rfl
    · rw [(P.revectorExt M).polyadOfSet_eq_biUnion_cellOfEdge (mem_Icc.mp hj).1 hjm hJ,
        P.polyadOfSet_eq_biUnion_cellOfEdge (mem_Icc.mp hj).1 hjm hJ]
      refine biUnion_congr rfl fun I hI ↦ ?_
      have hIc := (mem_powersetCard.mp hI).2 ▸
        P.subset_mem_crossEdgesOf hJ (mem_powersetCard.mp hI).1
      have hC := P.cellOfEdge_mem (mem_Icc.mpr ⟨hj2, hjm⟩) hIc
      exact (P.revectorExt M).cellOfEdge_eq_of_mem (mem_Icc.mpr ⟨hj2, hjm⟩) hC.1 hC.2
  ext Phat; rw [(P.revectorExt M).mem_polyads_iff hj, P.mem_polyads_iff hj]
  exact ⟨fun ⟨J, hJ, hEq⟩ ↦ ⟨J, hJ, (hps hJ).symm.trans hEq⟩,
    fun ⟨J, hJ, hEq⟩ ↦ ⟨J, hJ, (hps hJ).trans hEq⟩⟩

lemma revectorExt_isExactEquitable {m : ℕ} {a : ℕ → ℕ} {P : PartitePartitionFamily m a V}
    {η ε : ℝ} (h : P.IsExactEquitable η ε) (M : ℕ) : (P.revectorExt M).IsExactEquitable η ε := by
  have h' := P.isExactEquitable_iff.mp h
  refine (P.revectorExt M).isExactEquitable_iff.mpr
    ⟨h'.1, h'.2.1, fun j hj Phat hPhat C hC hsub ↦ ?_⟩
  have h2 := P.two_le_k
  have hj1 : j - 1 ∈ Icc 1 (m - 1) :=
    mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, by have := (mem_Icc.mp hj).2; omega⟩
  rw [extendVec_of_ne a (by have := (mem_Icc.mp hj).2; omega) M, revectorExt_finpartition]
  exact h'.2.2 j hj Phat (P.revectorExt_polyads M hj1 ▸ hPhat) C hC hsub

lemma revectorExt_isBounded {m t : ℕ} {a : ℕ → ℕ} {P : PartitePartitionFamily m a V}
    (h : P.IsBounded t) (M : ℕ) : (P.revectorExt M).IsBounded t :=
  (P.revectorExt M).isBounded_iff.mpr fun j hj ↦ by
    have h2 := P.two_le_k
    rw [extendVec_of_ne a (by have := (mem_Icc.mp hj).2; omega) M]
    exact P.isBounded_iff.mp h j hj

lemma revectorExt_refines {m : ℕ} {a aQ : ℕ → ℕ} {P : PartitePartitionFamily m a V}
    {Q : PartitePartitionFamily m aQ V} (h : P.Refines Q) (M : ℕ) :
    (P.revectorExt M).Refines Q :=
  (P.revectorExt M).refines_iff.mpr (P.refines_iff.mp h)

lemma revectorExt_isPerfectlyRegular {m : ℕ} {a : ℕ → ℕ} {P : PartitePartitionFamily m a V}
    {ε : ℝ} {H : Finset (Finset V)} (h : P.IsPerfectlyRegular ε H) (M : ℕ) :
    (P.revectorExt M).IsPerfectlyRegular ε H := by
  refine (P.revectorExt M).isPerfectlyRegular_iff.mpr fun Phat hPhat ↦ ?_
  have hm1 : m - 1 ∈ Icc 1 (m - 1) := mem_Icc.mpr ⟨by have := P.two_le_k; omega, le_rfl⟩
  rw [revectorExt_finpartition]
  exact P.isPerfectlyRegular_iff.mp h Phat (P.revectorExt_polyads M hm1 ▸ hPhat)

end PartitePartitionFamily

/-! ### Inductive statements `PartitionRAL` and `RefiningRL` -/

/-- **Partition Regular Approximation Lemma** with canonical-vector bound and exact cell
preservation. -/
@[expose] def PartitionRAL.{u} (k : ℕ) : Prop :=
  (hk : 2 ≤ k) →
  ∀ {o s : ℕ}, k + 1 ≤ o → 1 ≤ s →
  ∀ {η ν : ℝ}, 0 < η → 0 < ν →
  ∀ (ε : (ℕ → ℕ) → ℝ), (∀ a, 0 < ε a ∧ ε a ≤ 1) →
    ∃ (μ : ℝ) (t n₀ : ℕ), 0 < μ ∧ μ ≤ 1 ∧ o ≤ t ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] {aQ : ℕ → ℕ}
        (Q : PartitePartitionFamily (k + 1) aQ V)
        (H : Fin s → Finset (Finset V)),
        n₀ ≤ Fintype.card V →
        Q.IsExactEquitable (1 / (aQ 1 : ℝ)) μ →
        Q.IsBounded o →
        (Pairwise fun i j ↦ Disjoint (H i) (H j)) →
        univ.biUnion H = (univ : Finset V).powersetCard k →
        (∀ i : Fin s, (∃ C ∈ Q.parts k, H i ⊆ C) ∨
          H i ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k) →
        ∃ (aP : ℕ → ℕ) (P : PartitePartitionFamily k aP V)
          (G : Fin s → Finset (Finset V)),
          P.IsExactEquitable η (ε aP) ∧
          P.IsBounded t ∧
          IsCanonVec k t aP ∧
          (∀ j ∈ Icc 1 (k - 1), aQ j ∣ aP j) ∧
          P.Refines (Q.truncate hk) ∧
          (Pairwise fun i j ↦ Disjoint (G i) (G j)) ∧
          univ.biUnion G = (univ : Finset V).powersetCard k ∧
          (∀ i : Fin s, P.IsPerfectlyRegular (ε aP) (G i)) ∧
          (∑ i : Fin s, (#(G i ∆ H i) : ℝ)) ≤ ν * ((Fintype.card V).choose k : ℝ) ∧
          (∀ i : Fin s, (∀ C ∈ Q.parts k, H i ⊆ C → G i ⊆ C) ∧
            (H i ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k →
              G i ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k))

/-- **Refining Hypergraph Regularity Lemma**: refines an exact-equitable `o`-bounded family `P₀`
into an `(η, ε a)`-exact-equitable `t`-bounded family `P` (with `a₀ j ∣ a j`) whose irregular
top-level polyads cover at most `δ * C(|V|, k)` `k`-sets. -/
@[expose] def RefiningRL.{u} (k : ℕ) : Prop :=
  2 ≤ k →
  ∀ {o s : ℕ}, k ≤ o → 1 ≤ s →
  ∀ {η δ : ℝ}, 0 < η → 0 < δ → δ ≤ 1 →
  ∀ (ε : (ℕ → ℕ) → ℝ), (∀ a, 0 < ε a ∧ ε a ≤ 1) →
    ∃ (μ : ℝ) (t n₀ : ℕ), 0 < μ ∧ μ ≤ 1 ∧ o ≤ t ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] {a₀ : ℕ → ℕ}
        (P₀ : PartitePartitionFamily k a₀ V)
        (χ : Finset V → Fin s),
        n₀ ≤ Fintype.card V →
        P₀.IsExactEquitable (1 / (a₀ 1 : ℝ)) μ →
        P₀.IsBounded o →
        ∃ (a : ℕ → ℕ) (P : PartitePartitionFamily k a V),
          P.IsExactEquitable η (ε a) ∧
          P.IsBounded t ∧
          IsCanonVec k t a ∧
          P.Refines P₀ ∧
          (∀ j ∈ Icc 1 (k - 1), a₀ j ∣ a j) ∧
          (#(P.irregularPolyadEdges δ χ) : ℝ) ≤ δ * ((Fintype.card V).choose k : ℝ)

/-! ### Base case `k = 2`: `refiningRL_two` -/

/-- Builds a 2-level `PartitePartitionFamily 2 (canonVec 2 a) V` directly from a vertex
equipartition `P₁` with `#P₁.parts = a 1 ≥ 2`. -/
private noncomputable def familyTwoOfFinpartition {V : Type*} [Fintype V] [DecidableEq V]
    {a : ℕ → ℕ} (P₁ : Finpartition (univ : Finset V)) (hcard : #P₁.parts = a 1) (ha2 : 2 ≤ a 1) :
    PartitePartitionFamily 2 (canonVec 2 a) V := by
  classical
  let e : Fin (canonVec 2 a 1) ≃ P₁.parts :=
    (P₁.parts.equivFin.trans (finCongr (hcard.trans (canonVec_one 2 a).symm))).symm
  exact
    { two_le_k := le_rfl
      k_le_a1 := by simpa only [canonVec_one] using ha2
      cluster := fun s ↦ (e s).1
      cluster_disjoint := fun s₁ s₂ hne ↦ P₁.disjoint (e s₁).2 (e s₂).2 (fun h ↦
        hne (e.injective (Subtype.ext h)))
      cluster_nonempty := fun s ↦ P₁.nonempty_of_mem_parts (e s).2
      cluster_cover := by
        ext v; simp only [mem_biUnion, mem_univ, true_and, iff_true]
        obtain ⟨A, hA, hv⟩ := P₁.exists_mem (mem_univ v)
        exact ⟨e.symm ⟨A, hA⟩, by simpa only [Equiv.apply_symm_apply] using hv⟩
      parts := fun _ ↦ ∅
      parts_nonempty := fun j hj ↦ by
        exfalso; have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
      parts_disjoint := fun j hj ↦ by
        exfalso; have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
      parts_cover := fun j hj ↦ by
        exfalso; have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
      parts_refines := fun j hj ↦ by
        exfalso; have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
      parts_card_in_polyad := fun j hj ↦ by
        exfalso; have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega }

private lemma familyTwoOfFinpartition_finpartition {V : Type*} [Fintype V] [DecidableEq V]
    {a : ℕ → ℕ} (P₁ : Finpartition (univ : Finset V)) (hcard : #P₁.parts = a 1) (ha2 : 2 ≤ a 1) :
    (familyTwoOfFinpartition P₁ hcard ha2).finpartition = P₁ := by
  classical
  ext A
  simp only [PartitePartitionFamily.finpartition_parts, mem_image, mem_univ, true_and,
    familyTwoOfFinpartition]
  let e : Fin (canonVec 2 a 1) ≃ P₁.parts :=
    (P₁.parts.equivFin.trans (finCongr (hcard.trans (canonVec_one 2 a).symm))).symm
  exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ (e s).2,
    fun hA ↦ ⟨e.symm ⟨A, hA⟩, congrArg Subtype.val (e.apply_symm_apply ⟨A, hA⟩)⟩⟩

private lemma familyTwoOfFinpartition_polyads_one {V : Type*} [Fintype V] [DecidableEq V]
    {a : ℕ → ℕ} (P₁ : Finpartition (univ : Finset V)) (hcard : #P₁.parts = a 1) (ha2 : 2 ≤ a 1)
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)) :
    (familyTwoOfFinpartition P₁ hcard ha2).polyads 1 = polyads P₁ cell a 1 := by
  classical
  set P := familyTwoOfFinpartition P₁ hcard ha2
  have hfp : P.finpartition = P₁ := familyTwoOfFinpartition_finpartition P₁ hcard ha2
  obtain ⟨φ⟩ := P.exists_labelling
  ext Phat
  rw [P.mem_polyads_iff (mem_Icc.mpr ⟨le_rfl, le_rfl⟩), polyads_one, mem_image]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    have hJP : P.polyadOfSet 1 J =
        ((clusterSetOf P.cluster J).biUnion P.cluster).powersetCard 1 := by
      rw [← φ.polyadOfAddress_addressOfSet (mem_Icc.mpr ⟨le_rfl, le_rfl⟩) hJ,
        PartitePartitionFamily.Labelling.polyadOfAddress_one,
        PartitePartitionFamily.Labelling.addressOfSet_clusters]
    refine ⟨(clusterSetOf P.cluster J).image P.cluster, ?_, ?_⟩
    · rw [mem_powersetCard]; refine ⟨?_, ?_⟩
      · intro A hA; rcases mem_image.mp hA with ⟨s, _, rfl⟩
        rw [← hfp, P.finpartition_parts]; exact mem_image_of_mem _ (mem_univ s)
      · rw [card_image_of_injective _ P.cluster_injective, P.card_clusterSetOf hJ]
    · rw [hJP]; congr 1; ext v; simp only [mem_biUnion, mem_image, id]
      exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hv⟩ ↦ ⟨s, hs, hv⟩,
        fun ⟨s, hs, hv⟩ ↦ ⟨P.cluster s, ⟨s, hs, rfl⟩, hv⟩⟩
  · rintro ⟨I, hI, rfl⟩
    rcases mem_powersetCard.mp hI with ⟨hIsub, hIcard⟩
    rcases card_eq_two.mp hIcard with ⟨A₁, A₂, hAne, rfl⟩
    have hA₁ : A₁ ∈ P.finpartition.parts := hfp.symm ▸ hIsub (mem_insert_self _ _)
    have hA₂ : A₂ ∈ P.finpartition.parts :=
      hfp.symm ▸ hIsub (mem_insert_of_mem (mem_singleton_self _))
    rw [P.finpartition_parts] at hA₁ hA₂
    rcases mem_image.mp hA₁ with ⟨s₁, _, rfl⟩
    rcases mem_image.mp hA₂ with ⟨s₂, _, rfl⟩
    have hsne : s₁ ≠ s₂ := fun h ↦ hAne (by rw [h])
    obtain ⟨v₁, hv₁⟩ := P.cluster_nonempty s₁
    obtain ⟨v₂, hv₂⟩ := P.cluster_nonempty s₂
    have hvne : v₁ ≠ v₂ := fun h ↦
      Finset.disjoint_left.mp (P.cluster_disjoint hsne) hv₁ (h ▸ hv₂)
    have hJ : ({v₁, v₂} : Finset V) ∈ crossEdgesOf P.cluster 2 := by
      refine mem_crossEdgesOf.mpr ⟨card_pair hvne, fun s ↦ ?_⟩
      by_cases h1 : s = s₁
      · subst h1
        have hnot : v₂ ∉ P.cluster s :=
          fun hv ↦ Finset.disjoint_left.mp (P.cluster_disjoint hsne) hv hv₂
        have : ({v₁, v₂} : Finset V) ∩ P.cluster s = {v₁} := by
          ext x; simp only [mem_inter, mem_insert, mem_singleton]
          refine ⟨fun ⟨hx, hxs⟩ ↦ ?_, fun hx ↦ ⟨Or.inl hx, hx ▸ hv₁⟩⟩
          rcases hx with rfl | rfl
          · exact rfl
          · exact absurd hxs hnot
        rw [this, card_singleton]
      · by_cases h2 : s = s₂
        · subst h2
          have hnot : v₁ ∉ P.cluster s :=
            fun hv ↦ Finset.disjoint_left.mp (P.cluster_disjoint hsne.symm) hv hv₁
          have : ({v₁, v₂} : Finset V) ∩ P.cluster s = {v₂} := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton]
            refine ⟨fun ⟨hx, hxs⟩ ↦ ?_, fun hx ↦ ⟨Or.inr hx, hx ▸ hv₂⟩⟩
            rcases hx with rfl | rfl
            · exact absurd hxs hnot
            · exact rfl
          rw [this, card_singleton]
        · have hn1 : v₁ ∉ P.cluster s :=
            fun hv ↦ Finset.disjoint_left.mp (P.cluster_disjoint h1) hv hv₁
          have hn2 : v₂ ∉ P.cluster s :=
            fun hv ↦ Finset.disjoint_left.mp (P.cluster_disjoint h2) hv hv₂
          have : ({v₁, v₂} : Finset V) ∩ P.cluster s = ∅ := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
            rintro ⟨rfl | rfl, hxs⟩
            · exact hn1 hxs
            · exact hn2 hxs
          rw [this, card_empty]; omega
    refine ⟨{v₁, v₂}, hJ, ?_⟩
    rw [← φ.polyadOfAddress_addressOfSet (mem_Icc.mpr ⟨le_rfl, le_rfl⟩) hJ,
      PartitePartitionFamily.Labelling.polyadOfAddress_one,
      PartitePartitionFamily.Labelling.addressOfSet_clusters]
    congr 1; ext v; simp only [mem_biUnion, mem_insert, mem_singleton, id, mem_clusterSetOf]
    constructor
    · rintro ⟨s, ⟨x, hx⟩, hvs⟩
      rcases mem_inter.mp hx with ⟨hxv, hxs⟩
      rcases mem_insert.mp hxv with h1 | hx2
      · rw [h1] at hxs
        have : s = s₁ := (P.existsUnique_cluster_mem v₁).unique hxs hv₁
        exact ⟨P.cluster s₁, Or.inl rfl, this ▸ hvs⟩
      · rw [mem_singleton.mp hx2] at hxs
        have : s = s₂ := (P.existsUnique_cluster_mem v₂).unique hxs hv₂
        exact ⟨P.cluster s₂, Or.inr rfl, this ▸ hvs⟩
    · rintro ⟨A, rfl | rfl, hv⟩
      · exact ⟨s₁, ⟨v₁, mem_inter.mpr ⟨mem_insert_self _ _, hv₁⟩⟩, hv⟩
      · exact ⟨s₂, ⟨v₂, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hv₂⟩⟩, hv⟩

/-- Base case `k = 2` of the Refining Regularity Lemma, proved from Szemerédi's seeded graph
regularity lemma (`regularity_two_seeded`) and `card_parts_dvd_of_equipartition_le`. -/
theorem refiningRL_two.{u} : RefiningRL.{u} 2 := by
  classical
  intro _ o s ho hs η δ hη hδ _ ε _
  let Lη : ℕ := max 1 (Nat.ceil (1 / η))
  have hLη_pos : 1 ≤ Lη := le_max_left _ _
  have hLη_ge : 1 ≤ η * (Lη : ℝ) := by
    have h1 : 1 / η ≤ (Lη : ℝ) :=
      (Nat.le_ceil (1 / η)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / η)))
    have := mul_le_mul_of_nonneg_left h1 hη.le
    rwa [mul_one_div_cancel hη.ne'] at this
  obtain ⟨ε_ref, hε_ref0, hε_ref1, href_all⟩ :=
    PartitePartitionFamily.exists_exactEquitable_refinement.{u} (k := 2) (t := o * Lη)
      le_rfl (by nlinarith)
  obtain ⟨n_ref, href_seed⟩ := href_all hε_ref0 le_rfl
  let runSeed (t_seed : ℕ) (ht : 1 ≤ t_seed) :=
    regularity_two_seeded.{u} ht (fun _ ↦ s) (fun _ ↦ hs) hδ (fun _ ↦ 1)
      (fun _ _ ↦ one_pos) (fun _ _ ↦ 1) (fun _ _ _ _ ↦ ⟨one_pos, le_rfl⟩)
      (fun _ ↦ 1) (fun _ _ ↦ le_rfl)
  let T_of (a1 : ℕ) : ℕ :=
    if h : 1 ≤ a1 * Lη then (runSeed (a1 * Lη) h).choose else o
  let N_of (a1 : ℕ) : ℕ :=
    if h : 1 ≤ a1 * Lη then (runSeed (a1 * Lη) h).choose_spec.choose else 2
  let t : ℕ := max o ((Icc 2 o).sup T_of)
  let n₀ : ℕ := max (max ((t + 2) * t) ((Icc 2 o).sup N_of)) n_ref
  refine ⟨ε_ref, t, n₀, hε_ref0, hε_ref1, le_max_left _ _, fun V _ _ a₀ P₀ χ hn hex hb ↦ ?_⟩
  have ha1_lo : 2 ≤ a₀ 1 := P₀.k_le_a1
  have ha1_hi : a₀ 1 ≤ o := P₀.isBounded_iff.mp hb 1 (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  have ha1_mem : a₀ 1 ∈ Icc 2 o := mem_Icc.mpr ⟨ha1_lo, ha1_hi⟩
  have hseed_pos : 1 ≤ a₀ 1 * Lη := Nat.mul_pos (by omega) hLη_pos
  let b_seed : ℕ → ℕ := fun i ↦ if i = 1 then a₀ 1 * Lη else 1
  obtain ⟨P_seed, hseed_ex, hseed_ref⟩ := href_seed V P₀ ((le_max_right _ _).trans hn) hex
    (b := b_seed) (fun i hi ↦ by
      have hi1 : i = 1 := by have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2; omega
      subst hi1; simp only [b_seed, ↓reduceIte]
      exact ⟨mem_Icc.mpr ⟨hseed_pos, Nat.mul_le_mul_right Lη ha1_hi⟩, dvd_mul_right _ _⟩)
  have hspec := (runSeed (a₀ 1 * Lη) hseed_pos).choose_spec.choose_spec
  let T_s := (runSeed (a₀ 1 * Lη) hseed_pos).choose
  let N_s := (runSeed (a₀ 1 * Lη) hseed_pos).choose_spec.choose
  have hTs_le : T_s ≤ t := (le_sup (f := T_of) ha1_mem).trans (le_max_right _ _) |>.trans' (by
    simp only [T_of, hseed_pos, ↓reduceDIte, T_s]; exact le_rfl)
  have hNs_le : N_s ≤ Fintype.card V := by
    have h1 : N_s = N_of (a₀ 1) := by simp only [N_of, hseed_pos, ↓reduceDIte, N_s]
    exact h1 ▸ (le_sup (f := N_of) ha1_mem).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  obtain ⟨a, P₁, cell, _, _, hfam, hcanon, hseed_le_a1, hP₁_le, _, _, _, hirr⟩ :=
    hspec.2.2 V P_seed.finpartition hseed_ex.isEquipartition
      (by rw [P_seed.card_finpartition_parts]; simp [b_seed]) hNs_le (fun _ ↦ χ)
  rcases hfam with ⟨_, _, hP₁_eq, hP₁_card, _⟩
  have ha1_ge2 : 2 ≤ a 1 := by nlinarith
  have ha1_le_t : a 1 ≤ t := (hcanon.1 1 (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)).2.trans hTs_le
  set P := familyTwoOfFinpartition P₁ hP₁_card ha1_ge2
  have hfp : P.finpartition = P₁ := familyTwoOfFinpartition_finpartition P₁ hP₁_card ha1_ge2
  have hP₁_le_P₀ : P₁ ≤ P₀.finpartition := hP₁_le.trans hseed_ref.finpartition_le
  have ha1_dvd : a₀ 1 ∣ a 1 := by
    have hn_dvd : (#P₁.parts + 2) * #P₁.parts ≤ Fintype.card V := by
      rw [hP₁_card]
      have h1 : (a 1 + 2) * a 1 ≤ (t + 2) * t := Nat.mul_le_mul (by omega) ha1_le_t
      exact h1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    have hdvd := card_parts_dvd_of_equipartition_le hex.isEquipartition hP₁_eq hP₁_le_P₀
      (by rw [P₀.card_finpartition_parts]; omega) hn_dvd
    rwa [P₀.card_finpartition_parts, hP₁_card] at hdvd
  refine ⟨canonVec 2 a, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine P.isExactEquitable_iff.mpr ⟨?_, ?_, fun j hj ↦ by
      exfalso; have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega⟩
    · rw [canonVec_one]
      have hLle : (Lη : ℝ) ≤ (a 1 : ℝ) := by
        exact_mod_cast (le_mul_of_one_le_left (Nat.zero_le _) (by omega : 1 ≤ a₀ 1)).trans
          hseed_le_a1
      exact hLη_ge.trans (mul_le_mul_of_nonneg_left hLle hη.le)
    · intro s'
      have hmem : P.cluster s' ∈ P₁.parts :=
        hfp ▸ P.finpartition_parts.symm ▸ mem_image_of_mem _ (mem_univ s')
      have hbd := (Finpartition.isEquipartition_iff_card_parts_eq_average P₁).mp hP₁_eq _ hmem
      rwa [card_univ, hP₁_card, ← canonVec_one 2 a] at hbd
  · refine P.isBounded_iff.mpr fun j hj ↦ ?_
    have hj1 : j = 1 := by have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
    subst hj1; simpa only [canonVec_one] using ha1_le_t
  · exact isCanonVec_canonVec le_rfl (fun j hj ↦ by
      have hj1 : j = 1 := by have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
      subst hj1; exact ⟨by omega, ha1_le_t⟩)
  · refine P.refines_iff.mpr ⟨fun A hA ↦ ?_, fun j hj ↦ by
      exfalso; have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega⟩
    have hA1 : A ∈ P₁.parts := by rw [← hfp, P.finpartition_parts]; exact hA
    rcases hP₁_le_P₀ hA1 with ⟨B, hB, hAB⟩
    rw [P₀.finpartition_parts] at hB
    exact Or.inl ⟨B, hB, hAB⟩
  · intro j hj
    have hj1 : j = 1 := by have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
    subst hj1; simpa only [canonVec_one] using ha1_dvd
  · have hpoly1 : P.polyads 1 = polyads P₁ cell a 1 :=
      familyTwoOfFinpartition_polyads_one P₁ hP₁_card ha1_ge2 cell
    have hirr_eq : P.irregularPolyadEdges δ χ = irregularColoredCliques P₁ cell a 2 δ 1 χ := by
      ext e
      simp only [PartitePartitionFamily.irregularPolyadEdges, mem_biUnion,
        mem_irregularColoredCliques, hfp, show 2 - 1 = 1 by rfl]
      constructor
      · rintro ⟨Phat, hPhat, he⟩
        have hKeq : crossCliquesOf P.cluster 1 2 Phat = polyadSupportedCliques P₁ 2 Phat := by
          rw [← hfp, P.polyadSupportedCliques_finpartition 2 Phat]
        rw [hKeq] at he; split_ifs at he with hall
        · exact (notMem_empty e he).elim
        · exact ⟨Phat, hpoly1 ▸ hPhat, hall, he⟩
      · rintro ⟨Phat, hPhat, hall, he⟩
        have hKeq : crossCliquesOf P.cluster 1 2 Phat = polyadSupportedCliques P₁ 2 Phat := by
          rw [← hfp, P.polyadSupportedCliques_finpartition 2 Phat]
        exact ⟨Phat, hpoly1.symm ▸ hPhat, by rw [hKeq]; simp [hall, he]⟩
    simpa only [hirr_eq] using hirr

/-! ### Venn witness refinement helper -/

/-- Builds a finite partition `Z : Fin ((N_parts + 1) * 2 ^ N_poly) → Finset (Finset V)` of
`univ.powersetCard m` refining `P₀.parts m` AND every witness set `w ∈ W`. -/
theorem exists_venn_refinement {V : Type*} [Fintype V] [DecidableEq V] {m N_parts N_poly : ℕ}
    (hm : 2 ≤ m) {a₀ : ℕ → ℕ} (P₀ : PartitePartitionFamily (m + 1) a₀ V)
    (W : Finset (Finset (Finset V)))
    (hNp : #(P₀.parts m) ≤ N_parts) (hNw : #W ≤ N_poly) :
    ∃ Z : Fin ((N_parts + 1) * 2 ^ N_poly) → Finset (Finset V),
      (Pairwise fun i j ↦ Disjoint (Z i) (Z j)) ∧
      univ.biUnion Z = (univ : Finset V).powersetCard m ∧
      (∀ i, (∃ C ∈ P₀.parts m, Z i ⊆ C) ∨
        Z i ⊆ (univ : Finset V).powersetCard m \ crossEdgesOf P₀.cluster m) ∧
      (∀ i, ∀ w ∈ W, Z i ⊆ w ∨ Disjoint (Z i) w) := by
  classical
  let eP : Fin #(P₀.parts m) ≃ P₀.parts m := (P₀.parts m).equivFin.symm
  let eW : Fin #W ≃ W := W.equivFin.symm
  have hcard_code : Fintype.card (Fin (N_parts + 1) × (Fin N_poly → Bool)) =
      (N_parts + 1) * 2 ^ N_poly := by
    simp [Fintype.card_prod]
  let equiv := Fintype.equivFinOfCardEq hcard_code
  have hmIcc : m ∈ Icc 2 (m + 1 - 1) := mem_Icc.mpr ⟨hm, by omega⟩
  let idxP (f : Finset V) : Fin (N_parts + 1) :=
    if h : f ∈ crossEdgesOf P₀.cluster m then
      ⟨(eP.symm ⟨P₀.cellOfEdge m f, (P₀.cellOfEdge_mem hmIcc h).1⟩).1,
        lt_of_lt_of_le (eP.symm _).2 (Nat.le_succ_of_le hNp)⟩
    else ⟨N_parts, Nat.lt_succ_self N_parts⟩
  let bits (f : Finset V) : Fin N_poly → Bool := fun r ↦
    if hr : r.1 < #W then decide (f ∈ (eW ⟨r.1, hr⟩).1) else false
  let code (f : Finset V) : Fin ((N_parts + 1) * 2 ^ N_poly) := equiv (idxP f, bits f)
  let Z : Fin ((N_parts + 1) * 2 ^ N_poly) → Finset (Finset V) := fun i ↦
    ((univ : Finset V).powersetCard m).filter fun f ↦ code f = i
  refine ⟨Z, ?_, ?_, ?_, ?_⟩
  · intro i j hne; rw [Finset.disjoint_left]
    intro f hfi hfj
    exact hne ((mem_filter.mp hfi).2.symm.trans (mem_filter.mp hfj).2)
  · ext f; simp only [Z, mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨_, hf, _⟩ ↦ hf, fun hf ↦ ⟨code f, hf, rfl⟩⟩
  · intro i
    rcases (Z i).eq_empty_or_nonempty with hemp | ⟨f₀, hf₀⟩
    · exact Or.inr (hemp ▸ empty_subset _)
    · have hf₀_code : code f₀ = i := (mem_filter.mp hf₀).2
      by_cases hcross : f₀ ∈ crossEdgesOf P₀.cluster m
      · refine Or.inl ⟨P₀.cellOfEdge m f₀, (P₀.cellOfEdge_mem hmIcc hcross).1, fun f hf ↦ ?_⟩
        have hpair : (idxP f, bits f) = (idxP f₀, bits f₀) :=
          equiv.injective ((mem_filter.mp hf).2.trans hf₀_code.symm)
        have hidx : idxP f = idxP f₀ := congrArg Prod.fst hpair
        have hfc : f ∈ crossEdgesOf P₀.cluster m := by
          by_contra hnot
          have h1 : (idxP f).1 = N_parts := by simp only [idxP, hnot, ↓reduceDIte]
          have h2 : (idxP f₀).1 < #(P₀.parts m) := by
            simp only [idxP, hcross, ↓reduceDIte]; exact (eP.symm _).2
          have h3 : (idxP f).1 = (idxP f₀).1 := congrArg Fin.val hidx
          omega
        have heq_val : (eP.symm ⟨P₀.cellOfEdge m f, (P₀.cellOfEdge_mem hmIcc hfc).1⟩).1 =
            (eP.symm ⟨P₀.cellOfEdge m f₀, (P₀.cellOfEdge_mem hmIcc hcross).1⟩).1 := by
          simpa only [idxP, hfc, hcross, ↓reduceDIte] using congrArg Fin.val hidx
        have hcell_eq : P₀.cellOfEdge m f = P₀.cellOfEdge m f₀ :=
          congrArg Subtype.val (eP.symm.injective (Fin.ext heq_val))
        exact hcell_eq ▸ (P₀.cellOfEdge_mem hmIcc hfc).2
      · refine Or.inr fun f hf ↦ mem_sdiff.mpr ⟨(mem_filter.mp hf).1, fun hfc ↦ ?_⟩
        have hpair : (idxP f, bits f) = (idxP f₀, bits f₀) :=
          equiv.injective ((mem_filter.mp hf).2.trans hf₀_code.symm)
        have hidx : (idxP f).1 = (idxP f₀).1 := congrArg Fin.val (congrArg Prod.fst hpair)
        have h1 : (idxP f).1 < #(P₀.parts m) := by
          simp only [idxP, hfc, ↓reduceDIte]; exact (eP.symm _).2
        have h2 : (idxP f₀).1 = N_parts := by simp only [idxP, hcross, ↓reduceDIte]
        omega
  · intro i w hw
    let r0 : Fin #W := eW.symm ⟨w, hw⟩
    let r : Fin N_poly := ⟨r0.1, lt_of_lt_of_le r0.2 hNw⟩
    have hr_lt : r.1 < #W := r0.2
    have hr_val : (eW ⟨r.1, hr_lt⟩).1 = w := by simp [r, r0]
    rcases (Z i).eq_empty_or_nonempty with hemp | ⟨f₀, hf₀⟩
    · exact Or.inl (hemp ▸ empty_subset _)
    · have hf₀_code : code f₀ = i := (mem_filter.mp hf₀).2
      have hbit_eq : ∀ f ∈ Z i, decide (f ∈ w) = decide (f₀ ∈ w) := fun f hf ↦ by
        have hpair : (idxP f, bits f) = (idxP f₀, bits f₀) :=
          equiv.injective ((mem_filter.mp hf).2.trans hf₀_code.symm)
        have hbr : bits f r = bits f₀ r := congrFun (congrArg Prod.snd hpair) r
        simpa only [bits, hr_lt, ↓reduceDIte, hr_val] using hbr
      by_cases hf₀w : f₀ ∈ w
      · exact Or.inl fun f hf ↦ of_decide_eq_true ((hbit_eq f hf).trans (decide_eq_true hf₀w))
      · refine Or.inr (Finset.disjoint_left.mpr fun f hf hfw ↦ ?_)
        have := (hbit_eq f hf).symm.trans (decide_eq_true hfw)
        exact hf₀w (of_decide_eq_true this)

end

end TauCeti
