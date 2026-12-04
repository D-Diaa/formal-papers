module

public import PaperLib.Combinatorics.BoundedExpansion.CenteredColoring
public import PaperLib.Combinatorics.BoundedExpansion.FraternalTree

/-!
# Centered Colorings and Sparse Graph Class Equivalences

This module derives $p$-centered colorings from `1`-indexed transitive fraternal augmentation
sequences (`Digraph.IsTransFratAugSeq`) and proves the fundamental equivalences between bounded
expansion, bounded $p$-centered colorings, bounded $\chi_p$, low tree-depth colorings, and low
tree-width colorings:

1. **Centered coloring bounds from transitive fraternal augmentations**:
   `SimpleGraph.hasPCenteredColoring_of_isTransFratAugSeq` and
   `SimpleGraph.treedepthChromatic_le_of_isTransFratAugSeq` prove
   `χ_p(G) ≤ 2 * (seq (tfaStepBound p p)).maxInDegree + 1`, yielding
   `SimpleGraph.hasBoundedPCenteredColoring_of_exists_transFratAugSeq`.
2. **Main sparse graph class equivalences**:
   `SimpleGraph.hasBoundedExpansion_iff_hasBoundedPCenteredColoring`,
   `SimpleGraph.hasBoundedPCenteredColoring_of_treewidth_le`,
   `SimpleGraph.hasLowTreedepthColoring_of_treewidth_le`,
   `SimpleGraph.hasLowTreewidthColoring_iff_hasLowTreedepthColoring`, and
   `SimpleGraph.HasLowTreewidthColoring.hasBoundedExpansion`.

## Main declarations

- `SimpleGraph.hasPCenteredColoring_of_isTransFratAugSeq`,
  `SimpleGraph.treedepthChromatic_le_of_isTransFratAugSeq`,
  `SimpleGraph.hasBoundedPCenteredColoring_of_exists_transFratAugSeq`
- `SimpleGraph.hasBoundedExpansion_iff_hasBoundedPCenteredColoring`,
  `SimpleGraph.hasBoundedPCenteredColoring_of_treewidth_le`,
  `SimpleGraph.hasLowTreedepthColoring_of_treewidth_le`,
  `SimpleGraph.hasLowTreewidthColoring_iff_hasLowTreedepthColoring`,
  `SimpleGraph.HasLowTreewidthColoring.hasBoundedExpansion`
-/

@[expose] public section

open Finset Function Relation

namespace SimpleGraph

section CenteredColoringsAndEquivalences

open PaperLib.BoundedExpansion

/-- For any finite simple graph `G`, loopless digraph `D` with `D.toSimpleGraphInclusive = G`,
`1`-indexed transitive fraternal augmentation sequence `seq` of `D`, and `p : ℕ`, `G` admits a
$p$-centered coloring with at most `2 * (seq (Digraph.tfaStepBound p p)).maxInDegree + 1`
colors. -/
theorem hasPCenteredColoring_of_isTransFratAugSeq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : Digraph V} {seq : ℕ → Digraph V} (hD : D.IsLoopless)
    (hundir : D.toSimpleGraphInclusive = G) (hseq : D.IsTransFratAugSeq seq) (p : ℕ) :
    HasPCenteredColoring G p (2 * (seq (Digraph.tfaStepBound p p)).maxInDegree + 1) := by
  classical
  let R := Digraph.tfaStepBound p p
  obtain ⟨β, hβ⟩ := Digraph.exists_proper_coloring_two_mul_maxInDegree_add_one (seq R)
  rw [hasPCenteredColoring_def G]
  refine ⟨β, ?_⟩
  rw [isPCenteredColoring_def G]
  intro U hU_conn
  by_cases hlt_p : (β '' U).ncard < p
  · left
    have : Nonempty U := hU_conn.nonempty
    have hundir_U : (D.induce U).toSimpleGraphInclusive = G.induce U := by
      rw [← hundir]
      ext x y
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.induce_adj,
        SimpleGraph.induce_adj, ne_eq, Subtype.ext_iff]
    have hno_cl : ¬ ((seq R).induce U).HasAcyclicClique p := by
      rw [Digraph.hasAcyclicClique_def]
      rintro ⟨S, T, hS_card, hT_le, hT_tour, -⟩
      let S_V : Set V := Subtype.val '' S
      have hSV_sub : S_V ⊆ U := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have hβ_inj : Set.InjOn β S_V := by
        rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩ hβ_eq
        by_contra hne_val
        have hne_S : (⟨x, hxS⟩ : S) ≠ ⟨y, hyS⟩ :=
          fun h ↦ hne_val (congrArg Subtype.val (congrArg Subtype.val h))
        rcases hT_tour.adj_or_adj hne_S with hxy | hyx
        · have hadj_R : (seq R).Adj x.1 y.1 :=
            Digraph.induce_adj.mp (Digraph.induce_adj.mp (hT_le hxy))
          exact hβ hne_val (.inl hadj_R) hβ_eq
        · have hadj_R : (seq R).Adj y.1 x.1 :=
            Digraph.induce_adj.mp (Digraph.induce_adj.mp (hT_le hyx))
          exact hβ hne_val (.inr hadj_R) hβ_eq
      have hcard_eq : (β '' S_V).ncard = p := by
        rw [hβ_inj.ncard_image, Set.ncard_image_of_injective S Subtype.val_injective, hS_card]
      have hcard_le : (β '' S_V).ncard ≤ (β '' U).ncard :=
        Set.ncard_le_ncard (Set.image_mono hSV_sub) (Set.toFinite _)
      omega
    rcases (hseq.induce U).hasAcyclicClique_or_treedepth_lt (hD.induce U) p with
      hcl | ⟨-, YU, hYU, hcov_U, hdir_U⟩
    · exact (hno_cl hcl).elim
    · rw [hundir_U] at hcov_U
      have hYU_tree : YU.IsRootedTree :=
        hYU.isRootedTree_of_connected hU_conn hcov_U
      obtain ⟨r₀, ⟨_, hr₀_all⟩, -⟩ := hYU_tree.existsUnique_root
      refine ⟨β r₀.1, ?_⟩
      have hset_eq : U ∩ β ⁻¹' {β r₀.1} = {r₀.1} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun ⟨hxU, hβx⟩ ↦ ?_, fun hx_eq ↦ ⟨hx_eq ▸ r₀.2, congrArg β hx_eq⟩⟩
        by_contra hne_r
        have hne_U : r₀ ≠ ⟨x, hxU⟩ := fun h ↦ hne_r (congrArg Subtype.val h).symm
        have hdc : YU.directedClosure.Adj r₀ ⟨x, hxU⟩ :=
          YU.directedClosure_adj.mpr ⟨hne_U, hr₀_all ⟨x, hxU⟩⟩
        have hadj_R : (seq R).Adj r₀.1 x := Digraph.induce_adj.mp (hdir_U hdc)
        exact hβ (Ne.symm hne_r) (.inl hadj_R) hβx.symm
      rw [hset_eq, Set.ncard_singleton]
  · right
    rw [← (Set.toFinite (β '' U)).cast_ncard_eq, Nat.cast_le]
    omega

/-- For any finite simple graph `G`, loopless digraph `D` with `D.toSimpleGraphInclusive = G`,
`1`-indexed transitive fraternal augmentation sequence `seq` of `D`, and `p : ℕ`,
`treedepthChromatic G p ≤ 2 * (seq (Digraph.tfaStepBound p p)).maxInDegree + 1`. -/
theorem treedepthChromatic_le_of_isTransFratAugSeq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : Digraph V} {seq : ℕ → Digraph V} (hD : D.IsLoopless)
    (hundir : D.toSimpleGraphInclusive = G) (hseq : D.IsTransFratAugSeq seq) (p : ℕ) :
    treedepthChromatic G p ≤ 2 * (seq (Digraph.tfaStepBound p p)).maxInDegree + 1 :=
  treedepthChromatic_le_of_hasPCenteredColoring
    (hasPCenteredColoring_of_isTransFratAugSeq hD hundir hseq p)

/-- If every graph in `𝒞` admits a loopless digraph cover with a `1`-indexed transitive fraternal
augmentation sequence uniformly bounded in maximum indegree by `f i`, then `𝒞` has bounded
$p$-centered colorings. -/
theorem hasBoundedPCenteredColoring_of_exists_transFratAugSeq
    {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (h : ∃ f : ℕ → ℕ, ∀ G ∈ 𝒞, ∃ (D : Digraph (Fin G.1)) (seq : ℕ → Digraph (Fin G.1)),
      D.IsLoopless ∧ D.toSimpleGraphInclusive = G.2 ∧ D.IsTransFratAugSeq seq ∧
        ∀ i : ℕ, 1 ≤ i → (seq i).maxInDegree ≤ f i) :
    HasBoundedPCenteredColoring 𝒞 := by
  obtain ⟨f, hf⟩ := h
  rw [hasBoundedPCenteredColoring_def]
  intro p
  let R := Digraph.tfaStepBound p p
  refine ⟨2 * f R + 1, fun G hG ↦ ?_⟩
  obtain ⟨D, seq, hD, hundir, hseq, hdeg⟩ := hf G hG
  have hp_D := hasPCenteredColoring_of_isTransFratAugSeq hD hundir hseq p
  rw [hasPCenteredColoring_def G.2] at hp_D ⊢
  obtain ⟨c, hc⟩ := hp_D
  have hle : 2 * (seq R).maxInDegree + 1 ≤ 2 * f R + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hdeg R (Digraph.one_le_tfaStepBound p p))) 1
  let emb : Fin (2 * (seq R).maxInDegree + 1) ↪ Fin (2 * f R + 1) := Fin.castLEEmb hle
  refine ⟨emb ∘ c, ?_⟩
  rw [isPCenteredColoring_def G.2] at hc ⊢
  intro U hU
  rcases hc U hU with hcent | hmany
  · left
    obtain ⟨col, hcol⟩ := hcent
    refine ⟨emb col, ?_⟩
    have hset : U ∩ (emb ∘ c) ⁻¹' {emb col} = U ∩ c ⁻¹' {col} := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Function.comp_apply, emb.injective.eq_iff]
    rwa [hset]
  · right
    rw [Set.image_comp, emb.injective.encard_image]
    exact hmany

/-- A class `𝒞` of finite simple graphs has bounded expansion if and only if it has bounded
$p$-centered colorings. -/
theorem hasBoundedExpansion_iff_hasBoundedPCenteredColoring
    {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))} :
    HasBoundedExpansion 𝒞 ↔ HasBoundedPCenteredColoring 𝒞 := by
  refine ⟨fun hBE ↦ ?_, fun hPC ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hBE.exists_transFratAugSeq
    refine hasBoundedPCenteredColoring_of_exists_transFratAugSeq ⟨g, fun G hG ↦ ?_⟩
    obtain ⟨D, seq, hD_or, htight, hdeg⟩ := hg G hG
    exact ⟨D, seq, hD_or.1.isLoopless, hD_or.2, htight.isTransFratAugSeq, hdeg⟩
  · exact SimpleGraph.HasLowTreedepthColoring.hasBoundedExpansion
      (hasLowTreedepthColoring_iff_hasBoundedTreedepthChromatic.mpr
        hPC.hasBoundedTreedepthChromatic)

/-- Every class `𝒞` of finite simple graphs of tree-width at most `k` has bounded $p$-centered
colorings. -/
theorem hasBoundedPCenteredColoring_of_treewidth_le
    {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))} (k : ℕ)
    (h𝒞 : ∀ G ∈ 𝒞, G.2.treewidth ≤ k) :
    HasBoundedPCenteredColoring 𝒞 :=
  hasBoundedExpansion_iff_hasBoundedPCenteredColoring.mp (hasBoundedExpansion_of_treewidth_le k h𝒞)

/-- Every class `𝒞` of finite simple graphs of tree-width at most `k` has low tree-depth
colorings. -/
theorem hasLowTreedepthColoring_of_treewidth_le
    {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))} (k : ℕ)
    (h𝒞 : ∀ G ∈ 𝒞, G.2.treewidth ≤ k) :
    HasLowTreedepthColoring 𝒞 :=
  hasLowTreedepthColoring_iff_hasBoundedTreedepthChromatic.mpr
    (hasBoundedPCenteredColoring_of_treewidth_le k h𝒞).hasBoundedTreedepthChromatic

/-- A class `𝒞` of finite simple graphs has low tree-width colorings if and only if it has low
tree-depth colorings. -/
theorem hasLowTreewidthColoring_iff_hasLowTreedepthColoring
    {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))} :
    HasLowTreewidthColoring 𝒞 ↔ HasLowTreedepthColoring 𝒞 := by
  refine ⟨fun htw ↦ ?_, fun htd ↦ htd.hasLowTreewidthColoring⟩
  refine hasLowTreedepthColoring_iff_hasBoundedTreedepthChromatic.mpr ?_
  refine (exists_hasPCenteredColoring_of_induce_class fun p hp ↦ ?_).hasBoundedTreedepthChromatic
  rw [hasLowTreewidthColoring_def] at htw
  obtain ⟨C_p, hC_p⟩ := htw p hp
  let 𝒞_p : Set (Σ n : ℕ, SimpleGraph (Fin n)) := {H | H.2.treewidth ≤ p - 1}
  have hPC_p : HasBoundedPCenteredColoring 𝒞_p :=
    hasBoundedPCenteredColoring_of_treewidth_le (p - 1) fun H hH ↦ hH
  rw [hasBoundedPCenteredColoring_def] at hPC_p
  obtain ⟨N_p, hN_p⟩ := hPC_p p
  refine ⟨𝒞_p, N_p, C_p, hN_p, fun G hG ↦ ?_⟩
  obtain ⟨cbar, hcbar⟩ := hC_p G hG
  refine ⟨cbar, fun P hP ↦ ?_⟩
  classical
  let S := cbar ⁻¹' (P : Set (Fin C_p))
  let instFT1 : Fintype S := Fintype.ofFinite _
  let m := Fintype.card S
  let eS : S ≃ Fin m := Fintype.equivFin S
  let HS : SimpleGraph (Fin m) := SimpleGraph.comap eS.symm (G.2.induce S)
  have hiso : G.2.induce S ≃g HS :=
    { toEquiv := eS
      map_rel_iff' := by
        intro a b
        simp [HS] }
  have htw_HS : HS.treewidth ≤ p - 1 := by
    rw [← hiso.treewidth_eq]
    exact (hcbar P hP).trans (Nat.sub_le_sub_right hP 1)
  exact ⟨⟨m, HS⟩, htw_HS, ⟨hiso⟩⟩

/-- Every class `𝒞` of finite simple graphs with low tree-width colorings has bounded
expansion. -/
theorem HasLowTreewidthColoring.hasBoundedExpansion
    {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))} (h : HasLowTreewidthColoring 𝒞) :
    HasBoundedExpansion 𝒞 :=
  SimpleGraph.HasLowTreedepthColoring.hasBoundedExpansion
    (hasLowTreewidthColoring_iff_hasLowTreedepthColoring.mp h)

end CenteredColoringsAndEquivalences

end SimpleGraph
