module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.AsimowRoth
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarLaman
public import PaperLib.Combinatorics.Matroid.FinsetUnion

import PaperLib.Combinatorics.FrameworkGlobalRigidity.Hendrickson
import Mathlib.Data.Finset.Max

/-!
# Planar Rigid Coverings and Spanning Rigid Graph Packings

This module develops planar rigid coverings (`SimpleGraph.IsRigidCovering`), the Nash--Williams
and Lovász--Yemini covering rank formula for the generic $2$-rigidity matroid
(`SimpleGraph.rigidityRank_two_le_sum_covering`,
`SimpleGraph.exists_rigidityRank_two_eq_sum_covering`),
edge-disjoint packings of $k$ spanning $2$-rigid subgraphs (`SimpleGraph.HasSpanningRigidPacking`),
the matroid-union characterization (`SimpleGraph.hasSpanningRigidPacking_iff_finUnionOn_rank_eq`),
the covering sufficiency theorem (`SimpleGraph.hasSpanningRigidPacking_of_forall_covering`),
$2$-vertex-connectivity of $2$-rigid graphs (`SimpleGraph.IsRigidGraph.isVertexConnected_two`),
and concrete witnesses on $K_4$, $C_4$, $K_8$, and intersecting $K_4$ cliques.

## Main declarations

* `SimpleGraph.IsRigidCovering`, `SimpleGraph.isRigidCovering_def`,
  `SimpleGraph.isRigidCovering_iff`.
* `SimpleGraph.rigidityRank_two_le_sum_covering`,
  `SimpleGraph.exists_rigidityRank_two_eq_sum_covering`.
* `SimpleGraph.HasSpanningRigidPacking`, `SimpleGraph.hasSpanningRigidPacking_def`,
  `SimpleGraph.hasSpanningRigidPacking_zero`, `SimpleGraph.hasSpanningRigidPacking_one_iff`,
  `SimpleGraph.HasSpanningRigidPacking.mono`, `SimpleGraph.HasSpanningRigidPacking.anti`.
* `SimpleGraph.hasSpanningRigidPacking_iff_finUnionOn_rank_eq`,
  `SimpleGraph.hasSpanningRigidPacking_of_forall_covering`.
* `SimpleGraph.IsRigidGraph.isVertexConnected_two`.
* `SimpleGraph.isRigidCovering_top_fin_four`,
  `SimpleGraph.hasSpanningRigidPacking_top_fin_four_one`,
  `SimpleGraph.hasSpanningRigidPacking_top_fin_eight_two`,
  `SimpleGraph.not_hasSpanningRigidPacking_cycleGraph_four_one`.
-/

public section

open Function

namespace SimpleGraph

section RigidCovering

/-- A family $\mathcal{C}$ of vertex subsets of $V$ is a *planar rigid covering*
(`SimpleGraph.IsRigidCovering`) if every member has size at least $3$ and any two distinct members
share at most $1$ vertex. -/
@[expose] def IsRigidCovering {V : Type*} (𝒞 : Finset (Finset V)) : Prop :=
  (∀ S ∈ 𝒞, 3 ≤ S.card) ∧
    (𝒞 : Set (Finset V)).Pairwise fun S₁ S₂ ↦ ((S₁ : Set V) ∩ S₂).ncard ≤ 1

/-- Definitional unfolding of `SimpleGraph.IsRigidCovering`. -/
theorem isRigidCovering_def {V : Type*} (𝒞 : Finset (Finset V)) :
    IsRigidCovering 𝒞 =
      ((∀ S ∈ 𝒞, 3 ≤ S.card) ∧
        (𝒞 : Set (Finset V)).Pairwise fun S₁ S₂ ↦ ((S₁ : Set V) ∩ S₂).ncard ≤ 1) := rfl

/-- Characterization of `SimpleGraph.IsRigidCovering` using any `[DecidableEq V]` instance. -/
@[simp] theorem isRigidCovering_iff {V : Type*} [DecidableEq V] {𝒞 : Finset (Finset V)} :
    IsRigidCovering 𝒞 ↔
      (∀ S ∈ 𝒞, 3 ≤ S.card) ∧
        (𝒞 : Set (Finset V)).Pairwise fun S₁ S₂ ↦ (S₁ ∩ S₂).card ≤ 1 := by
  simp only [isRigidCovering_def, ← Finset.coe_inter, Set.ncard_coe_finset]

private lemma fromEdgeSet_edgeSet_eq_of_subset {V : Type*} {G : SimpleGraph V}
    {E : Set (Sym2 V)} (hE : E ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet E).edgeSet = E := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, and_iff_left_iff_imp]
  intro he hdiag
  exact G.not_isDiag_of_mem_edgeSet (hE he) hdiag

private lemma isRigidityIndep_fromEdgeSet_of_indep {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set (Sym2 V)} (hB_sub : B ⊆ G.edgeSet) (hB_ind : (G.rigidityMatroid 2).Indep B) :
    (SimpleGraph.fromEdgeSet B).IsRigidityIndep 2 := by
  let H := SimpleGraph.fromEdgeSet B
  have hHle : H ≤ G := fromEdgeSet_le_of_subset hB_sub
  have hHE : H.edgeSet = B := fromEdgeSet_edgeSet_eq_of_subset hB_sub
  rw [isRigidityIndep_def, ← rigidityMatroid_restrict_of_le hHle 2, Matroid.restrict_indep_iff, hHE]
  exact ⟨hB_ind, Set.Subset.rfl⟩

/-- Upper covering bound for the generic $2$-rigidity matroid rank: for every edge subset
$A \subseteq E_G$ and every family $\mathcal{C}$ of vertex subsets of cardinality at least $2$,
$\mathrm{rk}_{\mathcal{R}_2(G)}(A) \le \sum_{S \in \mathcal{C}} (2|S| - 3) +
|A \setminus \bigcup_{S \in \mathcal{C}} E(S)|$. -/
theorem rigidityRank_two_le_sum_covering {V : Type*} [Finite V]
    (G : SimpleGraph V) {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) {𝒞 : Finset (Finset V)}
    (h𝒞 : ∀ S ∈ 𝒞, 2 ≤ S.card) :
    (G.rigidityMatroid 2).rk A ≤
      (∑ S ∈ 𝒞, (2 * S.card - 3)) + (A \ ⋃ S ∈ 𝒞, {e : Sym2 V | ∀ v ∈ e, v ∈ S}).ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨B, hB⟩ := (G.rigidityMatroid 2).exists_isBasis' A
  have hBA : B ⊆ A := hB.subset
  have hBG : B ⊆ G.edgeSet := hBA.trans hA
  have hH_sparse : (SimpleGraph.fromEdgeSet B).IsLamanSparse :=
    (isRigidityIndep_fromEdgeSet_of_indep hBG hB.indep).isLamanSparse
  obtain ⟨H_B, -, hH_edge⟩ : ∃ H_B : SimpleGraph V, H_B ≤ G ∧ H_B.edgeSet = B :=
    ⟨SimpleGraph.fromEdgeSet B, fromEdgeSet_le_of_subset hBG, fromEdgeSet_edgeSet_eq_of_subset hBG⟩
  have hH_sparse' : H_B.IsLamanSparse := by
    have hEq : H_B = SimpleGraph.fromEdgeSet B :=
      SimpleGraph.edgeSet_injective (hH_edge.trans (fromEdgeSet_edgeSet_eq_of_subset hBG).symm)
    exact hEq ▸ hH_sparse
  let U : Set (Sym2 V) := ⋃ S ∈ 𝒞, {e : Sym2 V | ∀ v ∈ e, v ∈ S}
  have hB_sub : B ⊆ ((𝒞.biUnion (H_B.edgeFinsetOn) : Finset (Sym2 V)) : Set (Sym2 V)) ∪
      (A \ U) := by
    intro e heB
    by_cases heU : e ∈ U
    · left
      rw [Finset.mem_coe, Finset.mem_biUnion]
      obtain ⟨S, hS, heS⟩ := Set.mem_iUnion₂.mp heU
      refine ⟨S, hS, (H_B.mem_edgeFinsetOn).mpr ⟨?_, heS⟩⟩
      rw [mem_edgeFinset, hH_edge]
      exact heB
    · exact Or.inr ⟨hBA heB, heU⟩
  have hfin_left : ((𝒞.biUnion (H_B.edgeFinsetOn) : Finset (Sym2 V)) : Set (Sym2 V)).Finite :=
    Set.toFinite _
  have hfin_right : (A \ U).Finite := Set.toFinite _
  have hncard : B.ncard ≤ (𝒞.biUnion (H_B.edgeFinsetOn)).card + (A \ U).ncard := by
    calc B.ncard
        ≤ (((𝒞.biUnion (H_B.edgeFinsetOn) : Finset (Sym2 V)) : Set (Sym2 V)) ∪
            (A \ U)).ncard :=
          Set.ncard_le_ncard hB_sub (hfin_left.union hfin_right)
      _ ≤ ((𝒞.biUnion (H_B.edgeFinsetOn) : Finset (Sym2 V)) : Set (Sym2 V)).ncard +
            (A \ U).ncard :=
          Set.ncard_union_le _ _
      _ = (𝒞.biUnion (H_B.edgeFinsetOn)).card + (A \ U).ncard := by
          rw [Set.ncard_coe_finset]
  have hsum_le : (𝒞.biUnion (H_B.edgeFinsetOn)).card ≤ ∑ S ∈ 𝒞, (2 * S.card - 3) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S hS ↦ ?_)
    exact (isLamanSparse_iff_edgeFinsetOn H_B).mp hH_sparse' S (h𝒞 S hS)
  rw [hB.rk_eq_ncard]
  exact hncard.trans (Nat.add_le_add_right hsum_le _)

/-- **Lovász--Yemini / Nash--Williams covering attainment theorem** for the generic
$2$-rigidity matroid rank: every $A \subseteq E_G$ admits a planar rigid covering $\mathcal{C}$
achieving equality $\mathrm{rk}_{\mathcal{R}_2(G)}(A) = \sum_{S \in \mathcal{C}} (2|S| - 3) +
|A \setminus \bigcup_{S \in \mathcal{C}} E(S)|$. -/
theorem exists_rigidityRank_two_eq_sum_covering {V : Type*} [Finite V]
    (G : SimpleGraph V) {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) :
    ∃ 𝒞 : Finset (Finset V), IsRigidCovering 𝒞 ∧
      (G.rigidityMatroid 2).rk A =
        (∑ S ∈ 𝒞, (2 * S.card - 3)) +
          (A \ ⋃ S ∈ 𝒞, {e : Sym2 V | ∀ v ∈ e, v ∈ S}).ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨B, hB⟩ := (G.rigidityMatroid 2).exists_isBasis' A
  have hBA : B ⊆ A := hB.subset
  have hBG : B ⊆ G.edgeSet := hBA.trans hA
  have hH_sparse₀ : (SimpleGraph.fromEdgeSet B).IsLamanSparse :=
    (isRigidityIndep_fromEdgeSet_of_indep hBG hB.indep).isLamanSparse
  obtain ⟨H_B, hH_le, hH_edge⟩ : ∃ H_B : SimpleGraph V, H_B ≤ G ∧ H_B.edgeSet = B :=
    ⟨SimpleGraph.fromEdgeSet B, fromEdgeSet_le_of_subset hBG, fromEdgeSet_edgeSet_eq_of_subset hBG⟩
  have hH_sparse : H_B.IsLamanSparse := by
    have hEq : H_B = SimpleGraph.fromEdgeSet B := by
      ext u v
      rw [← mem_edgeSet, ← mem_edgeSet, hH_edge, fromEdgeSet_edgeSet_eq_of_subset hBG]
    exact hEq ▸ hH_sparse₀
  let MaxTight : Finset (Finset V) :=
    Finset.univ.filter fun S ↦
      H_B.IsLamanTight S ∧ ∀ T : Finset V, H_B.IsLamanTight T → S ⊆ T → T = S
  have hex_max : ∀ S : Finset V, H_B.IsLamanTight S → ∃ M ∈ MaxTight, S ⊆ M := by
    intro S hS
    let Supers : Finset (Finset V) :=
      Finset.univ.filter fun T ↦ H_B.IsLamanTight T ∧ S ⊆ T
    have hSne : Supers.Nonempty :=
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, Finset.Subset.rfl⟩⟩
    obtain ⟨M, hMSup, hMmax⟩ := Finset.exists_max_image Supers Finset.card hSne
    obtain ⟨_, hMt, hSM⟩ := Finset.mem_filter.mp hMSup
    refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMt, fun T hTt hMT ↦ ?_⟩, hSM⟩
    have hT_mem : T ∈ Supers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTt, hSM.trans hMT⟩
    exact (Finset.eq_of_subset_of_card_le hMT (hMmax T hT_mem)).symm
  have hpw : (MaxTight : Set (Finset V)).Pairwise fun M₁ M₂ ↦ (M₁ ∩ M₂).card ≤ 1 := by
    intro M₁ hM₁ M₂ hM₂ hne
    by_contra hinter
    have h2 : 2 ≤ (M₁ ∩ M₂).card := by omega
    have hMt₁ : H_B.IsLamanTight M₁ := (Finset.mem_filter.mp hM₁).2.1
    have hMmax₁ := (Finset.mem_filter.mp hM₁).2.2
    have hMt₂ : H_B.IsLamanTight M₂ := (Finset.mem_filter.mp hM₂).2.1
    have hMmax₂ := (Finset.mem_filter.mp hM₂).2.2
    have hU : H_B.IsLamanTight (M₁ ∪ M₂) := (hMt₁.union_and_inter hH_sparse hMt₂ h2).1
    have h1 := hMmax₁ (M₁ ∪ M₂) hU Finset.subset_union_left
    have h2' := hMmax₂ (M₁ ∪ M₂) hU Finset.subset_union_right
    exact hne (h1.symm.trans h2')
  have hcov_A : ∀ e ∈ A, ∃ M ∈ MaxTight, ∀ v ∈ e, v ∈ M := by
    intro e heA
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hadjG : G.Adj a b := hA heA
      have hab : a ≠ b := hadjG.ne
      have hdisj : H_B.Adj a b ∨
          ¬ (H_B ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsLamanSparse := by
        by_cases hadjH : H_B.Adj a b
        · exact Or.inl hadjH
        · right
          intro hsp'
          let H' := H_B ⊔ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 V))
          have hH'le : H' ≤ G :=
            sup_le hH_le (fromEdgeSet_le_of_subset (Set.singleton_subset_iff.mpr (hA heA)))
          have hH'edge : H'.edgeSet = insert s(a, b) B := by
            ext x
            induction x using Sym2.inductionOn with
            | _ u v =>
              simp only [H', mem_edgeSet, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
                Set.mem_insert_iff]
              rw [← mem_edgeSet (G := H_B), hH_edge]
              constructor
              · rintro (h | ⟨hs, _⟩)
                · exact Or.inr h
                · exact Or.inl hs
              · rintro (hs | h)
                · refine Or.inr ⟨hs, ?_⟩
                  rintro rfl
                  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab rfl
                · exact Or.inl h
          have hH'ind : H'.IsRigidityIndep 2 := (isRigidityIndep_two_iff_isLamanSparse H').mpr hsp'
          rw [isRigidityIndep_def, ← rigidityMatroid_restrict_of_le hH'le 2,
            Matroid.restrict_indep_iff, hH'edge] at hH'ind
          have hnotB : s(a, b) ∉ B := by
            rw [← hH_edge]
            exact hadjH
          exact hB.insert_not_indep ⟨heA, hnotB⟩ hH'ind.1
      obtain ⟨S, hSt, haS, hbS⟩ := exists_isLamanTight_of_adj_or_not_sparse hH_sparse hab hdisj
      obtain ⟨M, hM, hSM⟩ := hex_max S hSt
      refine ⟨M, hM, fun v hv ↦ ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hSM haS
      · exact hSM hbS
  let 𝒞 : Finset (Finset V) := MaxTight.filter fun S ↦ 3 ≤ S.card
  let Small : Finset (Finset V) := MaxTight.filter fun S ↦ ¬ 3 ≤ S.card
  have h𝒞_cov : IsRigidCovering 𝒞 := by
    rw [isRigidCovering_iff]
    refine ⟨fun S hS ↦ (Finset.mem_filter.mp hS).2, ?_⟩
    exact hpw.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hSmall_card : ∀ M ∈ Small, M.card = 2 ∧ (H_B.edgeFinsetOn M).card = 1 := by
    intro M hM
    obtain ⟨hMt, hlt⟩ := Finset.mem_filter.mp hM
    have hMtight := (Finset.mem_filter.mp hMt).2.1
    have hM2 : M.card = 2 := by have := hMtight.1; omega
    have hMe : (H_B.edgeFinsetOn M).card = 1 := by rw [hMtight.2, hM2]
    exact ⟨hM2, hMe⟩
  have hpw_disj : (MaxTight : Set (Finset V)).PairwiseDisjoint H_B.edgeFinsetOn := by
    intro M₁ hM₁ M₂ hM₂ hne
    exact H_B.disjoint_edgeFinsetOn_of_card_inter_le_one (hpw hM₁ hM₂ hne)
  have hbiUnion_eq : MaxTight.biUnion H_B.edgeFinsetOn = H_B.edgeFinset := by
    refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun M _ ↦
      H_B.edgeFinsetOn_subset_edgeFinset M) fun e he ↦ ?_
    have heB : e ∈ B := by rwa [← hH_edge, ← mem_edgeFinset]
    obtain ⟨M, hM, heM⟩ := hcov_A e (hBA heB)
    exact Finset.mem_biUnion.mpr ⟨M, hM, (H_B.mem_edgeFinsetOn).mpr ⟨he, heM⟩⟩
  have hH_card : H_B.edgeFinset.card = (∑ S ∈ 𝒞, (2 * S.card - 3)) + Small.card := by
    rw [← hbiUnion_eq, Finset.card_biUnion hpw_disj,
      ← Finset.sum_filter_add_sum_filter_not MaxTight (fun S ↦ 3 ≤ S.card)]
    congr 1
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1).2
    · calc ∑ M ∈ Small, (H_B.edgeFinsetOn M).card
          = ∑ _ ∈ Small, 1 := Finset.sum_congr rfl fun M hM ↦ (hSmall_card M hM).2
        _ = Small.card := by simp
  let U : Set (Sym2 V) := ⋃ S ∈ 𝒞, {e : Sym2 V | ∀ v ∈ e, v ∈ S}
  have hsdiff_eq : A \ U = ((Small.biUnion H_B.edgeFinsetOn : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext e
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_biUnion, mem_edgeFinsetOn, mem_edgeFinset,
      hH_edge]
    constructor
    · rintro ⟨heA, heU⟩
      obtain ⟨M, hM, heM⟩ := hcov_A e heA
      have hM_small : M ∈ Small := Finset.mem_filter.mpr ⟨hM, fun h3 ↦
        heU (Set.mem_iUnion₂.mpr ⟨M, Finset.mem_filter.mpr ⟨hM, h3⟩, heM⟩)⟩
      obtain ⟨hM2, hMe1⟩ := hSmall_card M hM_small
      obtain ⟨x, y, hxy, hMxy⟩ := Finset.card_eq_two.mp hM2
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < (H_B.edgeFinsetOn M).card)
      have he_eq : e = e₀ := by
        have hpair : ∀ f : Sym2 V, ¬ f.IsDiag → (∀ v ∈ f, v ∈ M) → f = s(x, y) := by
          intro f hfdiag hfM
          induction f using Sym2.inductionOn with
          | _ u v =>
            have huv : u ≠ v := by simpa using hfdiag
            have hu : u = x ∨ u = y := by
              simpa [hMxy] using hfM u (Sym2.mem_mk_left u v)
            have hv : v = x ∨ v = y := by
              simpa [hMxy] using hfM v (Sym2.mem_mk_right u v)
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact (huv rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (huv rfl).elim
        have he_not_diag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hA heA)
        obtain ⟨he₀_mem, he₀_sub⟩ := H_B.mem_edgeFinsetOn.mp he₀
        have he₀_not_diag : ¬ e₀.IsDiag :=
          H_B.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he₀_mem)
        exact (hpair e he_not_diag heM).trans (hpair e₀ he₀_not_diag he₀_sub).symm
      rw [he_eq]
      obtain ⟨he₀_mem, he₀_sub⟩ := H_B.mem_edgeFinsetOn.mp he₀
      rw [mem_edgeFinset, hH_edge] at he₀_mem
      exact ⟨M, hM_small, he₀_mem, he₀_sub⟩
    · rintro ⟨M, hM, heB, heM⟩
      refine ⟨hBA heB, fun heU ↦ ?_⟩
      obtain ⟨S, hS, heS⟩ := Set.mem_iUnion₂.mp heU
      induction e using Sym2.inductionOn with
      | _ u v =>
        have huv : u ≠ v := (hA (hBA heB)).ne
        have hsub : ({u, v} : Finset V) ⊆ S ∩ M := by
          intro w hw
          rw [Finset.mem_inter]
          rcases Finset.mem_insert.mp hw with hwu | hwv
          · rw [hwu]
            exact ⟨heS u (Sym2.mem_mk_left u v), heM u (Sym2.mem_mk_left u v)⟩
          · rw [Finset.mem_singleton.mp hwv]
            exact ⟨heS v (Sym2.mem_mk_right u v), heM v (Sym2.mem_mk_right u v)⟩
        have h2 : 2 ≤ (S ∩ M).card := by
          simpa [Finset.card_pair huv] using Finset.card_le_card hsub
        have hne : S ≠ M := fun heq ↦ by
          have h3 := (Finset.mem_filter.mp hS).2
          have hlt := (Finset.mem_filter.mp hM).2
          exact hlt (heq ▸ h3)
        have hle1 := hpw (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hM).1 hne
        omega
  have hSmall_pw : (Small : Set (Finset V)).PairwiseDisjoint H_B.edgeFinsetOn :=
    hpw_disj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hsdiff_card : (A \ U).ncard = Small.card := by
    rw [hsdiff_eq, Set.ncard_coe_finset, Finset.card_biUnion hSmall_pw]
    calc ∑ M ∈ Small, (H_B.edgeFinsetOn M).card
        = ∑ _ ∈ Small, 1 := Finset.sum_congr rfl fun M hM ↦ (hSmall_card M hM).2
      _ = Small.card := by simp
  have hB_card : B.ncard = H_B.edgeFinset.card := by
    rw [← hH_edge, ← Set.ncard_coe_finset, coe_edgeFinset]
  refine ⟨𝒞, h𝒞_cov, ?_⟩
  rw [hB.rk_eq_ncard, hB_card, hH_card, hsdiff_card]

end RigidCovering

section SpanningRigidPacking

/-- A simple graph $G$ has a *spanning $2$-rigid $k$-packing*
(`SimpleGraph.HasSpanningRigidPacking`) if there exist $k$ pairwise edge-disjoint spanning
subgraphs $H_0, \dots, H_{k-1} \le G$ each of which is generically $2$-rigid. -/
@[expose] def HasSpanningRigidPacking {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : Fin k → SimpleGraph V,
    (∀ i, H i ≤ G ∧ (H i).IsRigidGraph 2) ∧
    Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet

/-- Definitional unfolding of `SimpleGraph.HasSpanningRigidPacking`. -/
theorem hasSpanningRigidPacking_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    G.HasSpanningRigidPacking k =
      (∃ H : Fin k → SimpleGraph V,
        (∀ i, H i ≤ G ∧ (H i).IsRigidGraph 2) ∧
        Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) := rfl

/-- Every simple graph trivially admits a spanning $2$-rigid $0$-packing. -/
@[simp] theorem hasSpanningRigidPacking_zero {V : Type*} (G : SimpleGraph V) :
    G.HasSpanningRigidPacking 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- A simple graph admits a spanning $2$-rigid $1$-packing iff it is generically $2$-rigid. -/
theorem hasSpanningRigidPacking_one_iff {V : Type*} {G : SimpleGraph V} :
    G.HasSpanningRigidPacking 1 ↔ G.IsRigidGraph 2 := by
  constructor
  · rintro ⟨H, hH, -⟩
    exact (hH 0).2.mono (hH 0).1
  · intro hG
    exact ⟨fun _ ↦ G, fun _ ↦ ⟨le_rfl, hG⟩, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩

/-- Spanning-supergraph monotonicity of `SimpleGraph.HasSpanningRigidPacking`. -/
theorem HasSpanningRigidPacking.mono {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G')
    {k : ℕ} (h : G.HasSpanningRigidPacking k) : G'.HasSpanningRigidPacking k := by
  obtain ⟨H, hH, hdisj⟩ := h
  exact ⟨H, fun i ↦ ⟨(hH i).1.trans hle, (hH i).2⟩, hdisj⟩

/-- Downward monotonicity of `SimpleGraph.HasSpanningRigidPacking` in the packing count $k$. -/
theorem HasSpanningRigidPacking.anti {V : Type*} {G : SimpleGraph V} {k l : ℕ} (hkl : k ≤ l)
    (h : G.HasSpanningRigidPacking l) : G.HasSpanningRigidPacking k := by
  obtain ⟨H, hH, hdisj⟩ := h
  exact ⟨fun i ↦ H (Fin.castLE hkl i), fun i ↦ hH _,
    fun i j hij ↦ hdisj ((Fin.castLE_injective hkl).ne hij)⟩

/-- **Matroid-union characterization of spanning $2$-rigid packings**: on $|V| \ge 2$ vertices, $G$
admits $k$ edge-disjoint spanning $2$-rigid subgraphs iff the $k$-fold matroid union of
$\mathcal{R}_2(G)$ on $E_G$ has rank $k(2|V| - 3)$. -/
theorem hasSpanningRigidPacking_iff_finUnionOn_rank_eq {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) (k : ℕ) :
    G.HasSpanningRigidPacking k ↔
      (Matroid.finUnionOn G.edgeSet (Set.toFinite G.edgeSet)
        (fun _ : Fin k ↦ G.rigidityMatroid 2)).rank = k * (2 * Fintype.card V - 3) := by
  have hch : (2 + 1).choose 2 = 3 := by decide
  rcases k with _ | k
  · simp only [hasSpanningRigidPacking_zero, Matroid.finUnionOn_zero, Nat.zero_mul, true_iff]
    rw [← Matroid.rk_ground, Matroid.loopyOn_ground]
    obtain ⟨J, hJ⟩ := (Matroid.loopyOn G.edgeSet).exists_isBasis' G.edgeSet
    have hJ0 : J = ∅ := Matroid.loopyOn_indep_iff.mp hJ.indep
    rw [hJ.rk_eq_ncard, hJ0, Set.ncard_empty]
  · let M : Fin (k + 1) → Matroid (Sym2 V) := fun _ ↦ G.rigidityMatroid 2
    constructor
    · rintro ⟨H, hH, hdisj⟩
      have hGrig : G.IsRigidGraph 2 := (hH 0).2.mono (hH 0).1
      have hGrk : G.rigidityRank 2 = 2 * Fintype.card V - 3 := by
        have h := (isRigidGraph_iff_rigidityRank hV).mp hGrig
        rw [hch] at h
        omega
      have hHrk : ∀ i, (H i).rigidityRank 2 = 2 * Fintype.card V - 3 := fun i ↦ by
        have h := (isRigidGraph_iff_rigidityRank hV).mp (hH i).2
        rw [hch] at h
        omega
      choose Bs hBs using fun i ↦ ((H i).rigidityMatroid 2).exists_isBase
      have hBs_base : ∀ i, (G.rigidityMatroid 2).IsBase (Bs i) := fun i ↦ by
        have hInd : (G.rigidityMatroid 2).Indep (Bs i) := by
          have hi := (hBs i).indep
          rw [← rigidityMatroid_restrict_of_le (hH i).1 2, Matroid.restrict_indep_iff] at hi
          exact hi.1
        obtain ⟨B', hB', hsub⟩ := hInd.exists_isBase_superset
        have hcard : B'.ncard ≤ (Bs i).ncard := by
          rw [hB'.ncard_eq_rank, (hBs i).ncard_eq_rank]
          change G.rigidityRank 2 ≤ (H i).rigidityRank 2
          rw [hGrk, hHrk i]
        exact (Set.eq_of_subset_of_ncard_le hsub hcard hB'.finite) ▸ hB'
      have hBs_disj : Pairwise (Disjoint on Bs) := fun i j hij ↦
        (hdisj hij).mono (hBs i).subset_ground (hBs j).subset_ground
      rw [Matroid.finUnionOn_rank_eq_sum_iff G.edgeSet (Set.toFinite G.edgeSet) M |>.mpr
        ⟨Bs, hBs_base, hBs_disj⟩]
      simp only [M, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      change (k + 1) * G.rigidityRank 2 = (k + 1) * (2 * Fintype.card V - 3)
      rw [hGrk]
    · intro hrank
      have hle_sum : (Matroid.finUnionOn G.edgeSet (Set.toFinite G.edgeSet) M).rank ≤
          ∑ i : Fin (k + 1), (M i).rank := by
        rw [Matroid.finUnionOn_rank_eq]
        exact Matroid.finUnion_rank_le_sum M
      simp only [M, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle_sum
      have hmax := G.rigidityRank_add_choose_le_of_le (d := 2) hV
      rw [hch] at hmax
      change (Matroid.finUnionOn G.edgeSet (Set.toFinite G.edgeSet) M).rank ≤
        (k + 1) * G.rigidityRank 2 at hle_sum
      rw [hrank] at hle_sum
      have hle_rk : 2 * Fintype.card V - 3 ≤ G.rigidityRank 2 :=
        Nat.le_of_mul_le_mul_left hle_sum (Nat.succ_pos k)
      have hGrk : G.rigidityRank 2 = 2 * Fintype.card V - 3 := by omega
      have hsum_eq : (Matroid.finUnionOn G.edgeSet (Set.toFinite G.edgeSet) M).rank =
          ∑ i : Fin (k + 1), (M i).rank := by
        simp only [M, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        change _ = (k + 1) * G.rigidityRank 2
        rw [hrank, hGrk]
      obtain ⟨Bs, hBs_base, hBs_disj⟩ :=
        (Matroid.finUnionOn_rank_eq_sum_iff G.edgeSet (Set.toFinite G.edgeSet) M).mp hsum_eq
      refine ⟨fun i ↦ SimpleGraph.fromEdgeSet (Bs i), fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · have hBs_sub : Bs i ⊆ G.edgeSet := (hBs_base i).subset_ground
        have hH_le : SimpleGraph.fromEdgeSet (Bs i) ≤ G := fromEdgeSet_le_of_subset hBs_sub
        have hH_edge : (SimpleGraph.fromEdgeSet (Bs i)).edgeSet = Bs i :=
          fromEdgeSet_edgeSet_eq_of_subset hBs_sub
        have hH_ind : (SimpleGraph.fromEdgeSet (Bs i)).IsRigidityIndep 2 :=
          isRigidityIndep_fromEdgeSet_of_indep hBs_sub (hBs_base i).indep
        have hH_rk : (SimpleGraph.fromEdgeSet (Bs i)).rigidityRank 2 =
            2 * Fintype.card V - 3 := by
          rw [(isRigidityIndep_iff_rigidityRank_eq_card_edgeSet _ 2).mp hH_ind, hH_edge,
            Nat.card_coe_set_eq, (hBs_base i).ncard_eq_rank]
          exact hGrk
        refine ⟨hH_le, (isRigidGraph_iff_rigidityRank hV).mpr ?_⟩
        rw [hch, hH_rk]
        omega
      · dsimp only
        rw [fromEdgeSet_edgeSet_eq_of_subset (hBs_base i).subset_ground,
          fromEdgeSet_edgeSet_eq_of_subset (hBs_base j).subset_ground]
        exact hBs_disj hij

/-- **Covering sufficiency theorem for spanning $2$-rigid packings**: if $|V| \ge 2$ and every
planar rigid covering $\mathcal{C}$ of $V$ satisfies
$\sum_{S \in \mathcal{C}} |E_G(S)| + k(2|V| - 3) \le |E_G| + k \sum_{S \in \mathcal{C}} (2|S| - 3)$,
then $G$ contains $k$ pairwise edge-disjoint spanning $2$-rigid subgraphs. -/
theorem hasSpanningRigidPacking_of_forall_covering {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hcov : ∀ 𝒞 : Finset (Finset V), IsRigidCovering 𝒞 →
      (∑ S ∈ 𝒞, (G.edgeFinsetOn S).card) + k * (2 * Fintype.card V - 3) ≤
        G.edgeFinset.card + k * ∑ S ∈ 𝒞, (2 * S.card - 3)) :
    G.HasSpanningRigidPacking k := by
  rcases k with _ | k
  · exact hasSpanningRigidPacking_zero G
  · rw [hasSpanningRigidPacking_iff_finUnionOn_rank_eq hV G (k + 1)]
    let M : Fin (k + 1) → Matroid (Sym2 V) := fun _ ↦ G.rigidityMatroid 2
    have hch : (2 + 1).choose 2 = 3 := by decide
    have hmax := G.rigidityRank_add_choose_le_of_le (d := 2) hV
    rw [hch, rigidityRank_def] at hmax
    have hle : (Matroid.finUnionOn G.edgeSet (Set.toFinite G.edgeSet) M).rank ≤
        (k + 1) * (2 * Fintype.card V - 3) := by
      rw [Matroid.finUnionOn_rank_eq]
      refine (Matroid.finUnion_rank_le_sum M).trans ?_
      simp only [M, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_left (k + 1) (by omega)
    have hE_eq : (⋃ i : Fin (k + 1), (M i).E) = G.edgeSet := by
      ext e
      simp only [M, Set.mem_iUnion, rigidityMatroid_ground, exists_const]
    have hrk_ge : (k + 1) * (2 * Fintype.card V - 3) ≤
        (Matroid.finUnionOn G.edgeSet (Set.toFinite G.edgeSet) M).rank := by
      rw [Matroid.finUnionOn_rank_eq, ← Matroid.rk_ground, Matroid.finUnion_ground, hE_eq]
      obtain ⟨A, hA_sub, hA_eq⟩ := Matroid.exists_finUnion_rk_eq M G.edgeSet
      rw [hE_eq, Set.inter_self] at hA_sub hA_eq
      obtain ⟨𝒞, h𝒞_cov, h𝒞_eq⟩ := exists_rigidityRank_two_eq_sum_covering G hA_sub
      let E_𝒞 : Set (Sym2 V) := ⋃ S ∈ 𝒞, {e : Sym2 V | ∀ v ∈ e, v ∈ S}
      have hcov_inst := hcov 𝒞 h𝒞_cov
      have h𝒞_pw : (𝒞 : Set (Finset V)).PairwiseDisjoint G.edgeFinsetOn := by
        intro S₁ h₁ S₂ h₂ hne
        exact G.disjoint_edgeFinsetOn_of_card_inter_le_one
          ((isRigidCovering_iff.mp h𝒞_cov).2 h₁ h₂ hne)
      have hbiUnion_eq : ((𝒞.biUnion (G.edgeFinsetOn) : Finset (Sym2 V)) : Set (Sym2 V)) =
          G.edgeSet ∩ E_𝒞 := by
        ext e
        simp only [Finset.mem_coe, Finset.mem_biUnion, mem_edgeFinsetOn, mem_edgeFinset,
          Set.mem_inter_iff, E_𝒞, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        exact ⟨fun ⟨S, hS, heG, heS⟩ ↦ ⟨heG, S, hS, heS⟩,
          fun ⟨heG, S, hS, heS⟩ ↦ ⟨S, hS, heG, heS⟩⟩
      have hsum_inter : ∑ S ∈ 𝒞, (G.edgeFinsetOn S).card = (G.edgeSet ∩ E_𝒞).ncard := by
        rw [← Finset.card_biUnion h𝒞_pw, ← Set.ncard_coe_finset, hbiUnion_eq]
      have hedge_split : G.edgeFinset.card =
          (G.edgeSet ∩ E_𝒞).ncard + (G.edgeSet \ E_𝒞).ncard := by
        rw [← Set.ncard_coe_finset, coe_edgeFinset]
        exact (Set.ncard_inter_add_ncard_sdiff_eq_ncard
          G.edgeSet E_𝒞 (Set.toFinite G.edgeSet)).symm
      have hsdiff_cov : (G.edgeSet \ E_𝒞).ncard ≤
          (k + 1) * (A \ E_𝒞).ncard + (G.edgeSet \ A).ncard := by
        have hsub : G.edgeSet \ E_𝒞 ⊆ (A \ E_𝒞) ∪ (G.edgeSet \ A) := by
          intro e ⟨heG, heE⟩
          by_cases heA : e ∈ A
          · exact Or.inl ⟨heA, heE⟩
          · exact Or.inr ⟨heG, heA⟩
        have h1 : (G.edgeSet \ E_𝒞).ncard ≤ ((A \ E_𝒞) ∪ (G.edgeSet \ A)).ncard :=
          Set.ncard_le_ncard hsub ((Set.toFinite _).union (Set.toFinite _))
        have h2 : ((A \ E_𝒞) ∪ (G.edgeSet \ A)).ncard ≤ (A \ E_𝒞).ncard + (G.edgeSet \ A).ncard :=
          Set.ncard_union_le _ _
        have h3 : (A \ E_𝒞).ncard ≤ (k + 1) * (A \ E_𝒞).ncard :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
        omega
      have hrk_sum : (∑ i : Fin (k + 1), (M i).rk A) =
          (k + 1) * ∑ S ∈ 𝒞, (2 * S.card - 3) + (k + 1) * (A \ E_𝒞).ncard := by
        simp only [M, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [h𝒞_eq, Nat.mul_add]
      rw [hA_eq, hrk_sum]
      omega
    exact le_antisymm hle hrk_ge

/-- Every generically $2$-rigid finite simple graph on at least $3$ vertices is
$2$-vertex-connected. -/
theorem IsRigidGraph.isVertexConnected_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hV : 3 ≤ Fintype.card V) (hG : G.IsRigidGraph 2) : G.IsVertexConnected 2 := by
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V 2
  have hrig := isRigidGraph_iff_forall_isGenericConfig.mp hG p hp
  exact hrig.isVertexConnected (by decide : 1 ≤ 2) hV hp.inGeneralPosition

end SpanningRigidPacking

section ConcreteWitnesses

/-- Concrete witness for `SimpleGraph.IsRigidCovering`: two $K_4$-sized vertex sets sharing a
single cut vertex in `Fin 7` form a planar rigid covering. -/
theorem isRigidCovering_top_fin_four :
    IsRigidCovering ({({0, 1, 2, 3} : Finset (Fin 7)), ({3, 4, 5, 6} : Finset (Fin 7))}) := by
  rw [isRigidCovering_iff]
  refine ⟨?_, ?_⟩
  · intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> decide
  · intro S₁ h₁ S₂ h₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact (hne rfl).elim
    · decide
    · decide
    · exact (hne rfl).elim

/-- Concrete witness: $K_4$ admits a spanning $2$-rigid $1$-packing. -/
theorem hasSpanningRigidPacking_top_fin_four_one :
    (⊤ : SimpleGraph (Fin 4)).HasSpanningRigidPacking 1 :=
  hasSpanningRigidPacking_one_iff.mpr (isRigidGraph_top 2)

private lemma card_edgeFinsetOn_top {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    ((⊤ : SimpleGraph V).edgeFinsetOn S).card = S.card.choose 2 := by
  rw [card_edgeFinsetOn_eq_natCard_induce]
  have hind : ((⊤ : SimpleGraph V).induce (S : Set V)) = ⊤ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp
  rw [hind, Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_top_eq_card_choose_two,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Concrete witness via `SimpleGraph.hasSpanningRigidPacking_of_forall_covering`: $K_8$ packs
$2$ edge-disjoint spanning $2$-rigid subgraphs (since $\binom{8}{2} = 28 \ge 26 = 2(2\cdot 8 - 3)$
and every proper subset $S$ satisfies $\binom{|S|}{2} \le 2(2|S| - 3)$). -/
theorem hasSpanningRigidPacking_top_fin_eight_two :
    (⊤ : SimpleGraph (Fin 8)).HasSpanningRigidPacking 2 := by
  refine hasSpanningRigidPacking_of_forall_covering (by decide : 2 ≤ Fintype.card (Fin 8))
    fun 𝒞 h𝒞 ↦ ?_
  have htop_card : (⊤ : SimpleGraph (Fin 8)).edgeFinset.card = 28 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  rw [htop_card, Fintype.card_fin]
  simp_rw [card_edgeFinsetOn_top]
  rw [isRigidCovering_iff] at h𝒞
  by_cases huniv : Finset.univ ∈ 𝒞
  · have h𝒞_eq : 𝒞 = {Finset.univ} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨huniv, fun S hS ↦ ?_⟩
      by_contra hne
      have h3 := h𝒞.1 S hS
      have h1 := h𝒞.2 huniv hS (Ne.symm hne)
      dsimp only at h1
      rw [Finset.univ_inter] at h1
      omega
    rw [h𝒞_eq, Finset.sum_singleton, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]
    decide
  · have hterm : ∀ S ∈ 𝒞, S.card.choose 2 ≤ 2 * (2 * S.card - 3) := by
      intro S hS
      have h3 : 3 ≤ S.card := h𝒞.1 S hS
      have h7 : S.card ≤ 7 := by
        have hlt : S.card < (Finset.univ : Finset (Fin 8)).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq ↦ huniv (heq ▸ hS))
        rw [Finset.card_univ, Fintype.card_fin] at hlt
        omega
      have hbound : ∀ n ≤ 7, 3 ≤ n → n.choose 2 ≤ 2 * (2 * n - 3) := by decide
      exact hbound S.card h7 h3
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    omega

/-- Negative concrete witness: the $4$-cycle $C_4$ does not admit a spanning $2$-rigid
$1$-packing (it has only $4 < 2 \cdot 4 - 3 = 5$ edges). -/
theorem not_hasSpanningRigidPacking_cycleGraph_four_one :
    ¬ (cycleGraph 4).HasSpanningRigidPacking 1 := by
  rw [hasSpanningRigidPacking_one_iff, isRigidGraph_iff_rigidityRank (by decide)]
  have hle := (cycleGraph 4).rigidityRank_le_card_edgeSet 2
  have hcard : Nat.card (cycleGraph 4).edgeSet = 4 := by
    rw [Nat.card_eq_fintype_card, card_edgeSet]
    decide
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [Fintype.card_fin, hch]
  omega

end ConcreteWitnesses

end SimpleGraph
