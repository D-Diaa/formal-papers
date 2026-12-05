module

public import PaperLib.Probability.AncestralGraph.Defs

/-!
# Ordered Stability and Graphical Faithfulness

Axiomatic independence-model theory of ordered upward- and downward-stability, directed skeletons,
compatible partial orders, global and minimal ancestral Markovianity via moralization and the
Pearl–Paz theorem, Sadeghi's graphical faithfulness characterization for maximal directed ancestral
graphs, and the 4-vertex non-maximal sharpness counterexample.

## Main declarations
- `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isDisjointCompositionalGraphoid_mSeparated`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isOrderedUpwardStable_mSeparated`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isOrderedDownwardStable_mSeparated`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isOrderedStable_mSeparated`
- `ProbabilityTheory.IsOrderedDownwardStable.sdiff_ancestorsPair`,
  `ProbabilityTheory.IsOrderedUpwardStable.union_of_subset_ancestorsPair`,
  `ProbabilityTheory.IsOrderedStable.ancestorsPair_of_indep`
- `ProbabilityTheory.DirectedMixedGraph.IsAncestral.indepSkeleton_mSeparated_of_isMaximal`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.directedSkeleton_minimalOrder_of_skeleton`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.directedSkeleton_mSeparated_minimalOrder`,
  `ProbabilityTheory.DirectedMixedGraph.IsFaithful.indepSkeleton_eq_skeleton`,
  `ProbabilityTheory.DirectedMixedGraph.IsFaithful.directedSkeleton_minimalOrder_eq`,
  `ProbabilityTheory.DirectedMixedGraph.IsFaithful.isMinimallyMarkov`,
  `ProbabilityTheory.DirectedMixedGraph.IsFaithful.isOrderedStable_minimalOrder`,
  `ProbabilityTheory.DirectedMixedGraph.IsFaithful.isDisjointCompositionalGraphoid`,
  `ProbabilityTheory.DirectedMixedGraph.IsFaithful.isSingletonTransitive`
- `ProbabilityTheory.isAncestralMarkov_directedSkeleton`,
  `ProbabilityTheory.isMinimallyMarkov_directedSkeleton`,
  `ProbabilityTheory.isFaithful_directedSkeleton`,
  `ProbabilityTheory.isGraphicalIndepModel_iff_exists_compatibleOrder`
- `ProbabilityTheory.nonMaximalCounterexampleDAG`,
  `ProbabilityTheory.nonMaximalCounterexampleGraph`,
  `ProbabilityTheory.isDAG_nonMaximalCounterexampleDAG`,
  `ProbabilityTheory.isAncestral_nonMaximalCounterexampleGraph`,
  `ProbabilityTheory.not_isMaximal_nonMaximalCounterexampleGraph`,
  `ProbabilityTheory.nonMaximalCounterexample_sharpness`
-/

@[expose] public section
open Function Relation
namespace ProbabilityTheory
/-! ### 1. Bridge Lemmas, Iterated Stability, and Faithfulness Recovery -/
namespace DirectedMixedGraph
section StabilityAndRecovery
variable {V : Type*}
/-- On every ancestral graph `G`, `G.MSeparated` satisfies the disjoint-subset compositional
graphoid axioms. -/
theorem IsAncestral.isDisjointCompositionalGraphoid_mSeparated {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) : IsDisjointCompositionalGraphoid G.MSeparated :=
  hG.isCompositionalGraphoid_mSeparated.isDisjointCompositionalGraphoid

/-- On every ancestral graph `G`, `G.MSeparated` satisfies ordered upward-stability with respect to
`G.minimalOrder hG`. -/
theorem IsAncestral.isOrderedUpwardStable_mSeparated {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) : IsOrderedUpwardStable (G.minimalOrder hG) G.MSeparated := by
  rw [isOrderedUpwardStable_iff]; intro i j k C _ _ _ _ _ hlt hsep
  rw [minimalOrder_lt_iff, minimalOrder_lt_iff] at hlt
  exact hG.mSeparated_insert_of_ancestor hlt hsep

/-- On every ancestral graph `G`, `G.MSeparated` satisfies ordered downward-stability with respect
to `G.minimalOrder hG`. -/
theorem IsAncestral.isOrderedDownwardStable_mSeparated {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) : IsOrderedDownwardStable (G.minimalOrder hG) G.MSeparated := by
  rw [isOrderedDownwardStable_iff]; intro i j k C _ _ _ hki hkj hni hnj hnC hsep
  rw [minimalOrder_lt_iff] at hni hnj
  exact hG.mSeparated_erase_of_not_ancestor hki hkj hni hnj
    (fun l hl ↦ by simpa only [minimalOrder_lt_iff] using hnC l hl) hsep

/-- On every ancestral graph `G`, `G.MSeparated` satisfies combined ordered stability with respect
to `G.minimalOrder hG`. -/
theorem IsAncestral.isOrderedStable_mSeparated {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) : IsOrderedStable (G.minimalOrder hG) G.MSeparated :=
  isOrderedStable_iff.mpr
    ⟨hG.isOrderedUpwardStable_mSeparated, hG.isOrderedDownwardStable_mSeparated⟩

/-- On a maximal ancestral graph `G`, the independence skeleton `indepSkeleton G.MSeparated`
coincides with `G.skeleton`. -/
theorem IsAncestral.indepSkeleton_mSeparated_of_isMaximal {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) (hM : G.IsMaximal) : indepSkeleton G.MSeparated = G.skeleton := by
  ext i j; rw [indepSkeleton_adj]
  refine ⟨fun ⟨hne, hno⟩ ↦ by_contra fun hnadj ↦
    (hno (G.ancestorsPair i j) (by simp) (by simp)).1
      (hG.isMaximal_iff_mSeparated_ancestorsPair.mp hM hne hnadj),
    fun hadj ↦ ⟨hadj.ne, fun C hiC hjC ↦ ?_⟩⟩
  have hconn : G.IsConnectingWalk C hadj.toWalk :=
    isConnectingWalk_iff.mpr ⟨hiC, hjC, fun _ hk ↦ by simp at hk⟩
  have hpath : hadj.toWalk.IsPath := (isColliderPath_iff.mp (isColliderPath_toWalk hadj)).1
  exact ⟨fun hsep ↦ mSeparated_iff.mp hsep rfl rfl hadj.toWalk hpath hconn,
    fun hsep ↦ mSeparated_iff.mp hsep rfl rfl hadj.toWalk.reverse hpath.reverse hconn.reverse⟩

/-- Recovering an ancestral graph `G` as `directedSkeleton J (G.minimalOrder hG)` whenever
`indepSkeleton J = G.skeleton`. -/
theorem IsAncestral.directedSkeleton_minimalOrder_of_skeleton {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {J : Set V → Set V → Set V → Prop} (hsk : indepSkeleton J = G.skeleton) :
    directedSkeleton J (G.minimalOrder hG) = G := by
  ext u v
  · simp only [toDigraph_adj]
    rw [directedSkeleton_arrow, hsk, minimalOrder_lt_iff, skeleton_adj, mem_ancestors_iff]
    exact ⟨fun ⟨hadj, htr⟩ ↦ hadj.elim id fun h' ↦ h'.elim
      (fun hvu ↦ (isAcyclic_iff.mp hG.isAcyclic u (htr.tail hvu)).elim)
      (fun harc ↦ ((isAncestral_iff.mp hG).2 harc (mem_ancestors_iff.mpr htr)).elim),
      fun harr ↦ ⟨.inl harr, .single harr⟩⟩
  · rw [directedSkeleton_arc_adj, hsk, minimalOrder_le_iff, minimalOrder_le_iff, skeleton_adj]
    refine ⟨fun ⟨hadj, hnuv, hnvu⟩ ↦ hadj.elim
      (fun huv ↦ (hnvu (.inr (mem_ancestors_iff.mpr (.single huv)))).elim) fun h' ↦ h'.elim
        (fun hvu ↦ (hnuv (.inr (mem_ancestors_iff.mpr (.single hvu)))).elim) id,
      fun harc ↦ ⟨.inr (.inr harc), ?_⟩⟩
    simpa only [minimalOrder_le_iff] using
      (isCompatibleOrder_iff.mp hG.isCompatibleOrder_minimalOrder).2 harc

/-- On a maximal ancestral graph `G`, `directedSkeleton G.MSeparated (G.minimalOrder hG)` recovers
`G`. -/
theorem IsAncestral.directedSkeleton_mSeparated_minimalOrder {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) (hM : G.IsMaximal) :
    directedSkeleton G.MSeparated (G.minimalOrder hG) = G :=
  hG.directedSkeleton_minimalOrder_of_skeleton (hG.indepSkeleton_mSeparated_of_isMaximal hM)

private lemma IsFaithful.indepSkeleton_eq_mSeparated {G : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} (hF : G.IsFaithful J) :
    indepSkeleton J = indepSkeleton G.MSeparated := by
  ext i j; simp only [indepSkeleton_adj]
  refine and_congr_right fun hne ↦ forall_congr' fun C ↦ imp_congr_right fun hiC ↦
    imp_congr_right fun hjC ↦ ?_
  have hij := Set.disjoint_singleton.mpr hne
  have hiC' := Set.disjoint_singleton_left.mpr hiC
  have hjC' := Set.disjoint_singleton_left.mpr hjC
  rw [isFaithful_iff.mp hF hij hiC' hjC', isFaithful_iff.mp hF hij.symm hjC' hiC']

/-- If `J` is faithful to a maximal ancestral graph `G`, then `indepSkeleton J = G.skeleton`. -/
theorem IsFaithful.indepSkeleton_eq_skeleton {G : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} (hG : G.IsAncestral) (hM : G.IsMaximal)
    (hF : G.IsFaithful J) : indepSkeleton J = G.skeleton :=
  hF.indepSkeleton_eq_mSeparated.trans (hG.indepSkeleton_mSeparated_of_isMaximal hM)

/-- If `J` is faithful to a maximal ancestral graph `G`, then
`directedSkeleton J (G.minimalOrder hG) = G`. -/
theorem IsFaithful.directedSkeleton_minimalOrder_eq {G : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} (hG : G.IsAncestral) (hM : G.IsMaximal)
    (hF : G.IsFaithful J) : directedSkeleton J (G.minimalOrder hG) = G :=
  hG.directedSkeleton_minimalOrder_of_skeleton (hF.indepSkeleton_eq_skeleton hG hM)

/-- If `J` is faithful to a maximal ancestral graph `G`, then `J` is minimally Markovian to `G`. -/
theorem IsFaithful.isMinimallyMarkov {G : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} (hG : G.IsAncestral) (hM : G.IsMaximal)
    (hF : G.IsFaithful J) : G.IsMinimallyMarkov J :=
  isMinimallyMarkov_iff.mpr ⟨hF.isAncestralMarkov, hF.indepSkeleton_eq_skeleton hG hM⟩

/-- If `J` is faithful to an ancestral graph `G`, then `J` satisfies ordered stability with respect
to `G.minimalOrder hG`. -/
theorem IsFaithful.isOrderedStable_minimalOrder {G : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} (hG : G.IsAncestral) (hF : G.IsFaithful J) :
    IsOrderedStable (G.minimalOrder hG) J := by
  rw [isOrderedStable_iff, isOrderedUpwardStable_iff, isOrderedDownwardStable_iff]
  have hup := isOrderedUpwardStable_iff.mp hG.isOrderedUpwardStable_mSeparated
  have hdown := isOrderedDownwardStable_iff.mp hG.isOrderedDownwardStable_mSeparated
  have hf := isFaithful_iff.mp hF
  refine ⟨fun i j k C hij hiC hjC hki hkj hlt hJ ↦ ?_,
    fun i j k C hij hiC hjC hki hkj hni hnj hnC hJ ↦ ?_⟩
  · have hdisj := Set.disjoint_singleton.mpr hij
    have hiC' := Set.disjoint_singleton_left.mpr hiC
    have hjC' := Set.disjoint_singleton_left.mpr hjC
    have hiCk : Disjoint ({i} : Set V) (insert k C) :=
      Set.disjoint_singleton_left.mpr fun h ↦ (Set.mem_insert_iff.mp h).elim hki.symm hiC
    have hjCk : Disjoint ({j} : Set V) (insert k C) :=
      Set.disjoint_singleton_left.mpr fun h ↦ (Set.mem_insert_iff.mp h).elim hkj.symm hjC
    exact (hf hdisj hiCk hjCk).mpr (hup hij hiC hjC hki hkj hlt ((hf hdisj hiC' hjC').mp hJ))
  · have hdisj := Set.disjoint_singleton.mpr hij
    have hiC' := Set.disjoint_singleton_left.mpr hiC
    have hjC' := Set.disjoint_singleton_left.mpr hjC
    exact (hf hdisj (hiC'.mono_right Set.sdiff_subset) (hjC'.mono_right Set.sdiff_subset)).mpr
      (hdown hij hiC hjC hki hkj hni hnj hnC ((hf hdisj hiC' hjC').mp hJ))

/-- If `J` is faithful to an ancestral graph `G`, then `J` is a disjoint-subset compositional
graphoid. -/
theorem IsFaithful.isDisjointCompositionalGraphoid {G : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} (hG : G.IsAncestral) (hF : G.IsFaithful J) :
    IsDisjointCompositionalGraphoid J := by
  have hsdiff : sdiffIndep J = sdiffIndep G.MSeparated := by
    ext A B C; simp only [sdiffIndep_iff]
    exact and_congr_right fun hAB ↦
      isFaithful_iff.mp hF hAB Set.disjoint_sdiff_left Set.disjoint_sdiff_left
  exact isCompositionalGraphoid_sdiffIndep_iff.mp (hsdiff ▸
    isCompositionalGraphoid_sdiffIndep_iff.mpr hG.isDisjointCompositionalGraphoid_mSeparated)

/-- If `J` is faithful to an ancestral graph `G`, then `J` satisfies singleton-transitivity. -/
theorem IsFaithful.isSingletonTransitive {G : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} (hG : G.IsAncestral) (hF : G.IsFaithful J) :
    IsSingletonTransitive J := by
  rw [isSingletonTransitive_iff]
  intro i j k C hij hik hjk hiC hjC hkC h1 h2
  have hf := isFaithful_iff.mp hF
  have dij := Set.disjoint_singleton.mpr hij
  have diC := Set.disjoint_singleton_left.mpr hiC
  have djC := Set.disjoint_singleton_left.mpr hjC
  have dkC := Set.disjoint_singleton_left.mpr hkC
  have diCk := Set.disjoint_singleton_left.mpr fun h ↦ (Set.mem_insert_iff.mp h).elim hik hiC
  have djCk := Set.disjoint_singleton_left.mpr fun h ↦ (Set.mem_insert_iff.mp h).elim hjk hjC
  rcases hG.isSingletonTransitive_mSeparated ((hf dij diC djC).mp h1)
      ((hf dij diCk djCk).mp h2) with hik_sep | hjk_sep
  exacts [.inl ((hf (Set.disjoint_singleton.mpr hik) diC dkC).mpr hik_sep),
    .inr ((hf (Set.disjoint_singleton.mpr hjk) djC dkC).mpr hjk_sep)]
end StabilityAndRecovery
end DirectedMixedGraph
open DirectedMixedGraph

section IteratedStability
variable {V : Type*}
private lemma ncard_sdiff_singleton_lt [Finite V] {S : Set V} {w : V} (hw : w ∈ S) :
    (S \ {w}).ncard < S.ncard := by
  rw [Set.ncard_sdiff_singleton_of_mem hw]
  have hne0 : S.ncard ≠ 0 :=
    fun h0 ↦ Set.notMem_empty w (((Set.ncard_eq_zero (s := S)).mp h0) ▸ hw)
  omega

private lemma exists_le_of_linearOrder {S : Set V} (hfin : S.Finite) (hne : S.Nonempty)
    (lo : LinearOrder V) : ∃ z ∈ S, ∀ x ∈ S, lo.le z x := by
  refine Set.Finite.induction_on S hfin
    (motive := fun T _ ↦ T.Nonempty → ∃ z ∈ T, ∀ x ∈ T, lo.le z x)
    (fun h ↦ (Set.not_nonempty_empty h).elim) (fun {a T} _ _ ih _ ↦ ?_) hne
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · refine ⟨a, Set.mem_insert a ∅, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx
    exact hx ▸ @le_refl V lo.toPreorder a
  · obtain ⟨z, hzT, hzle⟩ := ih hTne
    rcases @le_total V lo a z with haz | hza
    · refine ⟨a, Set.mem_insert a T, fun x hx ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hx with heq | hxT
      exacts [heq ▸ @le_refl V lo.toPreorder a, @le_trans V lo.toPreorder _ _ _ haz (hzle x hxT)]
    · refine ⟨z, Set.mem_insert_of_mem a hzT, fun x hx ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hx with heq | hxT
      exacts [heq ▸ hza, hzle x hxT]

private lemma exists_not_mem_ancestors_of_nonempty [Finite V] {G : DirectedMixedGraph V}
    (hG : G.IsAcyclic) {S : Set V} (hne : S.Nonempty) :
    ∃ z ∈ S, ∀ x ∈ S, z ∉ G.ancestors x := by
  obtain ⟨lo, hlo⟩ := hG.exists_isTopologicalOrder
  obtain ⟨z, hzS, hzle⟩ := exists_le_of_linearOrder S.toFinite hne lo
  exact ⟨z, hzS, fun x hxS hanc ↦
    @not_lt_of_ge V lo.toPreorder _ _ (hzle x hxS) (hlo.lt_of_mem_ancestors hanc)⟩

private lemma exists_sdiff_singleton_indep [Finite V] {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {J : Set V → Set V → Set V → Prop}
    (hdown : IsOrderedDownwardStable (G.minimalOrder hG) J) {i j : V} {C : Set V}
    (hij : i ≠ j) (hiC : i ∉ C) (hjC : j ∉ C) (hne : (C \ G.ancestorsPair i j).Nonempty)
    (hJ : J {i} {j} C) :
    ∃ z ∈ C \ G.ancestorsPair i j, J {i} {j} (C \ {z}) := by
  obtain ⟨z, ⟨hzC, hknotP⟩, hkno⟩ := exists_not_mem_ancestors_of_nonempty hG.isAcyclic hne
  have hzi : z ≠ i := fun h ↦ hiC (h ▸ hzC)
  have hzj : z ≠ j := fun h ↦ hjC (h ▸ hzC)
  have ⟨hnot_i, hnot_j⟩ : z ∉ G.ancestors i ∧ z ∉ G.ancestors j := by
    rw [mem_ancestorsPair_iff] at hknotP; tauto
  have hni : ¬ (G.minimalOrder hG).lt i z := by rwa [minimalOrder_lt_iff]
  have hnj : ¬ (G.minimalOrder hG).lt j z := by rwa [minimalOrder_lt_iff]
  have hnC : ∀ l ∈ C \ {z}, ¬ (G.minimalOrder hG).lt l z := by
    intro l hl hlt; rw [minimalOrder_lt_iff, mem_ancestors_iff] at hlt
    by_cases hlP : l ∈ G.ancestorsPair i j
    · exact ((mem_ancestorsPair_iff.mp hlP).1).elim
        (fun hli ↦ hnot_i (mem_ancestors_iff.mpr (hlt.trans (mem_ancestors_iff.mp hli))))
        (fun hlj ↦ hnot_j (mem_ancestors_iff.mpr (hlt.trans (mem_ancestors_iff.mp hlj))))
    · exact hkno l ⟨hl.1, hlP⟩ (mem_ancestors_iff.mpr hlt)
  exact ⟨z, ⟨hzC, hknotP⟩,
    isOrderedDownwardStable_iff.mp hdown hij hiC hjC hzi hzj hni hnj hnC hJ⟩

/-- Iterated ordered downward-stability on `[Finite V]`: removing all conditioning vertices outside
`G.ancestorsPair i j` preserves `J {i} {j}` under `IsOrderedDownwardStable (G.minimalOrder hG) J`.
-/
theorem IsOrderedDownwardStable.sdiff_ancestorsPair [Finite V] {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {J : Set V → Set V → Set V → Prop}
    (hdown : IsOrderedDownwardStable (G.minimalOrder hG) J) {i j : V} {C : Set V}
    (hij : i ≠ j) (hiC : i ∉ C) (hjC : j ∉ C) (hJ : J {i} {j} C) :
    J {i} {j} (C ∩ G.ancestorsPair i j) := by
  suffices ∀ n : ℕ, ∀ (C : Set V), (C \ G.ancestorsPair i j).ncard = n →
      i ∉ C → j ∉ C → J {i} {j} C → J {i} {j} (C ∩ G.ancestorsPair i j) from
    this (C \ G.ancestorsPair i j).ncard C rfl hiC hjC hJ
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hcard hiC hjC hJ
    rcases (C \ G.ancestorsPair i j).eq_empty_or_nonempty with hemp | hne
    · rwa [Set.inter_eq_self_of_subset_left (Set.sdiff_eq_empty.mp hemp)]
    · obtain ⟨k, hk_mem, hJ'⟩ := exists_sdiff_singleton_indep hG hdown hij hiC hjC hne hJ
      have hsdiff_eq : (C \ {k}) \ G.ancestorsPair i j = (C \ G.ancestorsPair i j) \ {k} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; tauto
      have hinter_eq : (C \ {k}) ∩ G.ancestorsPair i j = C ∩ G.ancestorsPair i j := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
          fun ⟨hxC, hxP⟩ ↦ ⟨⟨hxC, fun hxk ↦ hk_mem.2 (hxk ▸ hxP)⟩, hxP⟩⟩
      rw [← hinter_eq]
      exact ih _ (hsdiff_eq ▸ hcard ▸ ncard_sdiff_singleton_lt hk_mem) (C \ {k}) rfl
        (fun h ↦ hiC h.1) (fun h ↦ hjC h.1) hJ'

/-- Iterated ordered upward-stability on `[Finite V]`: adjoining any subset
`U ⊆ G.ancestorsPair i j` to a conditioning set `C ⊆ V \ {i, j}` preserves `J {i} {j}` under
`IsOrderedUpwardStable (G.minimalOrder hG) J`. -/
theorem IsOrderedUpwardStable.union_of_subset_ancestorsPair [Finite V] {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {J : Set V → Set V → Set V → Prop}
    (hup : IsOrderedUpwardStable (G.minimalOrder hG) J) {i j : V} {C U : Set V}
    (hij : i ≠ j) (hiC : i ∉ C) (hjC : j ∉ C) (hU : U ⊆ G.ancestorsPair i j)
    (hJ : J {i} {j} C) : J {i} {j} (U ∪ C) := by
  refine Set.Finite.induction_on U U.toFinite
    (motive := fun T _ ↦ T ⊆ G.ancestorsPair i j → J {i} {j} (T ∪ C))
    (fun _ ↦ by simpa using hJ) (fun {k S} _ _ ih hU' ↦ ?_) hU
  have hS : S ⊆ G.ancestorsPair i j := (Set.subset_insert k S).trans hU'
  obtain ⟨hk_anc, hki, hkj⟩ := mem_ancestorsPair_iff.mp (hU' (Set.mem_insert k S))
  have hiSC : i ∉ S ∪ C := fun h ↦
    h.elim (fun hiS ↦ (mem_ancestorsPair_iff.mp (hS hiS)).2.1 rfl) hiC
  have hjSC : j ∉ S ∪ C := fun h ↦
    h.elim (fun hjS ↦ (mem_ancestorsPair_iff.mp (hS hjS)).2.2 rfl) hjC
  have hlt : (G.minimalOrder hG).lt i k ∨ (G.minimalOrder hG).lt j k := by
    rwa [minimalOrder_lt_iff, minimalOrder_lt_iff]
  rw [Set.insert_union]
  exact isOrderedUpwardStable_iff.mp hup hij hiSC hjSC hki hkj hlt (ih hS)

/-- Under ordered stability `IsOrderedStable (G.minimalOrder hG) J` on `[Finite V]`, any separating
set `C ⊆ V \ {i, j}` satisfying `J {i} {j} C` implies `J {i} {j} (G.ancestorsPair i j)`. -/
theorem IsOrderedStable.ancestorsPair_of_indep [Finite V] {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {J : Set V → Set V → Set V → Prop}
    (hstab : IsOrderedStable (G.minimalOrder hG) J) {i j : V} {C : Set V}
    (hij : i ≠ j) (hiC : i ∉ C) (hjC : j ∉ C) (hJ : J {i} {j} C) :
    J {i} {j} (G.ancestorsPair i j) := by
  obtain ⟨hup, hdown⟩ := isOrderedStable_iff.mp hstab
  have h1 := hdown.sdiff_ancestorsPair hG hij hiC hjC hJ
  have hi' : i ∉ C ∩ G.ancestorsPair i j := fun h ↦ hiC h.1
  have hj' : j ∉ C ∩ G.ancestorsPair i j := fun h ↦ hjC h.1
  have h2 := hup.union_of_subset_ancestorsPair hG hij hi' hj' Set.Subset.rfl h1
  rwa [Set.union_eq_self_of_subset_right Set.inter_subset_right] at h2
end IteratedStability

/-! ### 2. Global and Minimal Markovianity of Directed Skeletons -/

section DirectedSkeletonMarkov

variable {V : Type*}

private def ancestralSinks (G : DirectedMixedGraph V) (U : Set V) : Set V :=
  {z ∈ U | ∀ x ∈ U, ¬ G.arrow z x}

private lemma exists_sink_reachable [Finite V] {G : DirectedMixedGraph V} (hG : G.IsAcyclic)
    {U : Set V} {x : V} (hxU : x ∈ U) :
    ∃ z ∈ ancestralSinks G U, ReflTransGen G.arrow x z := by
  let R : Set V := {y ∈ U | ReflTransGen G.arrow x y}
  obtain ⟨z, ⟨hzU, hxz⟩, hzno⟩ := exists_not_mem_ancestors_of_nonempty hG (S := R) ⟨x, hxU, .refl⟩
  exact ⟨z, ⟨hzU, fun y hyU hzy ↦
    hzno y ⟨hyU, hxz.tail hzy⟩ (mem_ancestors_iff.mpr (.single hzy))⟩, hxz⟩

private lemma isAncestralSet_mem_of_ancestors {G : DirectedMixedGraph V} {U : Set V}
    (hU : G.IsAncestralSet U) {x y : V} (hxy : x ∈ G.ancestors y) (hyU : y ∈ U) : x ∈ U := by
  rw [mem_ancestors_iff] at hxy
  induction hxy with
  | single harr => exact isAncestralSet_iff.mp hU harr hyU
  | tail _ harr ih => exact ih (isAncestralSet_iff.mp hU harr hyU)

private lemma sdiff_pair_eq_ancestorsPair_of_sinks_subset [Finite V] {G : DirectedMixedGraph V}
    (hG : G.IsAcyclic) {U : Set V} (hU : G.IsAncestralSet U) {u v : V} (huU : u ∈ U)
    (hvU : v ∈ U) (hsinks : ancestralSinks G U \ {u, v} = ∅) :
    U \ {u, v} = G.ancestorsPair u v := by
  ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    mem_ancestorsPair_iff]
  refine ⟨fun ⟨hxU, hxu, hxv⟩ ↦ ⟨?_, hxu, hxv⟩, fun ⟨hanc, hxu, hxv⟩ ↦
    ⟨hanc.elim (fun h ↦ isAncestralSet_mem_of_ancestors hU h huU)
      (fun h ↦ isAncestralSet_mem_of_ancestors hU h hvU), hxu, hxv⟩⟩
  obtain ⟨z, hzS, hxz⟩ := exists_sink_reachable hG hxU
  have hz_uv : z = u ∨ z = v := by_contra fun hnot ↦ Set.notMem_empty z (hsinks ▸ ⟨hzS, hnot⟩)
  rcases reflTransGen_iff_eq_or_transGen.mp hxz with rfl | htr
  exacts [(hz_uv.elim hxu hxv).elim,
    hz_uv.elim (fun hzu ↦ .inl (hzu ▸ mem_ancestors_iff.mpr htr))
      (fun hzv ↦ .inr (hzv ▸ mem_ancestors_iff.mpr htr))]

private lemma isAncestralSet_sdiff_sink {G : DirectedMixedGraph V} {U : Set V}
    (hU : G.IsAncestralSet U) {w : V} (hw : w ∈ ancestralSinks G U) :
    G.IsAncestralSet (U \ {w}) := by
  rw [isAncestralSet_iff]; intro x y hxy hy
  exact ⟨isAncestralSet_iff.mp hU hxy hy.1, fun hxw ↦ hw.2 y hy.1 (hxw ▸ hxy)⟩

private lemma exists_lt_getVert_eq_of_not_isPath' {H : SimpleGraph V} {a b : V} {p : H.Walk a b}
    (hnot : ¬ p.IsPath) : ∃ i j : ℕ, i < j ∧ j ≤ p.length ∧ p.getVert i = p.getVert j := by
  by_contra hno; push Not at hno; rw [SimpleGraph.Walk.isPath_def] at hnot
  refine hnot (List.nodup_iff_injective_get.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ ?_)
  simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
  have hi' : i ≤ p.length := by have := p.length_support; omega
  have hj' : j ≤ p.length := by have := p.length_support; omega
  rcases lt_trichotomy i j with hlt | rfl | hgt
  exacts [(hno i j hlt hj' heq).elim, rfl, (hno j i hgt hi' heq.symm).elim]

private lemma exists_isColliderPath_of_isColliderWalk {W : Type*} {H : DirectedMixedGraph W}
    {u v : W} (hne : u ≠ v) {w : H.skeleton.Walk u v} (hw : H.IsColliderWalk w) :
    ∃ p : H.skeleton.Walk u v, H.IsColliderPath p := by
  suffices ∀ n : ℕ, ∀ (w : H.skeleton.Walk u v), w.length = n → H.IsColliderWalk w →
      ∃ p : H.skeleton.Walk u v, H.IsColliderPath p from this w.length w rfl hw
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw
    by_cases hpath : w.IsPath
    · exact ⟨w, isColliderPath_iff.mpr ⟨hpath, hw⟩⟩
    obtain ⟨a, b, hab, hble, heq⟩ := exists_lt_getVert_eq_of_not_isPath' hpath
    let qR : H.skeleton.Walk (w.getVert a) v := (w.drop b).copy heq.symm rfl
    let w' : H.skeleton.Walk u v := (w.take a).append qR
    have hw'_len : w'.length < n := by
      simp only [w', qR, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]; omega
    have hw'_pos : 1 ≤ w'.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (w'.eq_of_length_eq_zero h0)
    refine ih w'.length hw'_len w' rfl (isColliderWalk_iff.mpr ⟨hw'_pos, ?_⟩)
    intro k hk
    have htake_len : (w.take a).length = a := by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega : a ≤ w.length)]
    rw [SimpleGraph.Walk.length_append, htake_len] at hk
    have hcol := (isColliderWalk_iff.mp hw).2
    have hgetL : ∀ m ≤ a, w'.getVert m = w.getVert m := fun m hm ↦ by
      simp only [w', SimpleGraph.Walk.getVert_append', htake_len, hm, ↓reduceIte,
        SimpleGraph.Walk.take_getVert, Nat.min_eq_right hm]
    have hgetR : ∀ m, a ≤ m → w'.getVert m = qR.getVert (m - a) := fun m hm ↦ by
      have hnot : ¬ m < a := not_lt_of_ge hm
      simp only [w', SimpleGraph.Walk.getVert_append, htake_len, hnot, ↓reduceIte]
    rcases lt_trichotomy (k + 1) a with hlt | heq_k | hgt
    · rw [hgetL k (by omega), hgetL (k + 1) (by omega), hgetL (k + 2) (by omega)]
      exact hcol k (by omega)
    · have hk2 : w'.getVert (k + 2) = w.getVert (b + 1) := by
        rw [show k + 2 = a + 1 by omega, hgetR (a + 1) (by omega), Nat.add_sub_cancel_left]
        simp [qR, SimpleGraph.Walk.drop_getVert]
      rw [show k = a - 1 by omega, hgetL (a - 1) (by omega),
        show a - 1 + 1 = a by omega, hgetL a le_rfl,
        show a - 1 + 2 = k + 2 by omega, hk2]
      simp only [qR, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length] at hk
      have hl := (hcol (a - 1) (by omega)).1
      have hr := (hcol (b - 1) (by omega)).2
      rw [show a - 1 + 1 = a by omega] at hl
      rw [show b - 1 + 2 = b + 1 by omega, show b - 1 + 1 = b by omega, ← heq] at hr
      exact ⟨hl, hr⟩
    · have hr0 : w'.getVert k = w.getVert (b + (k - a)) := by
        rw [hgetR k (by omega)]; simp [qR, SimpleGraph.Walk.drop_getVert]
      have hr1 : w'.getVert (k + 1) = w.getVert (b + (k - a) + 1) := by
        rw [hgetR (k + 1) (by omega)]; simp only [qR, SimpleGraph.Walk.getVert_copy,
          SimpleGraph.Walk.drop_getVert]; congr 1; omega
      have hr2 : w'.getVert (k + 2) = w.getVert (b + (k - a) + 2) := by
        rw [hgetR (k + 2) (by omega)]; simp only [qR, SimpleGraph.Walk.getVert_copy,
          SimpleGraph.Walk.drop_getVert]; congr 1; omega
      rw [hr0, hr1, hr2]
      simp only [qR, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length] at hk
      exact hcol (b + (k - a)) (by omega)

private lemma not_both_augmented_adj_of_sink {G : DirectedMixedGraph V} {U : Set V}
    {u v w : U} (hw : w.1 ∈ ancestralSinks G U)
    (hnadj : ¬ (G.induce U).augmentedGraph.Adj u v) (huv : u ≠ v) :
    ¬ (G.induce U).augmentedGraph.Adj u w ∨ ¬ (G.induce U).augmentedGraph.Adj v w := by
  by_contra hboth; push Not at hboth
  rw [augmentedGraph_adj, augmentedGraph_adj] at hboth
  obtain ⟨⟨-, p₁, hp₁⟩, ⟨-, p₂, hp₂⟩⟩ := hboth
  obtain ⟨hp₁_len, hp₁_col⟩ := isColliderWalk_iff.mp (isColliderPath_iff.mp hp₁).2
  obtain ⟨hq₂_len, hq₂_col⟩ := isColliderWalk_iff.mp (isColliderPath_iff.mp hp₂).2.reverse
  let q := p₁.append p₂.reverse
  have hq_col : (G.induce U).IsColliderWalk q := by
    rw [isColliderWalk_iff]
    refine ⟨by simp [q]; omega, fun k hk ↦ ?_⟩
    rw [SimpleGraph.Walk.length_append] at hk
    have hgetL : ∀ m ≤ p₁.length, q.getVert m = p₁.getVert m := fun m hm ↦ by
      simp only [q, SimpleGraph.Walk.getVert_append', hm, ↓reduceIte]
    have hgetR : ∀ m, p₁.length ≤ m → q.getVert m = p₂.reverse.getVert (m - p₁.length) :=
      fun m hm ↦ by simp only [q, SimpleGraph.Walk.getVert_append, not_lt_of_ge hm, ↓reduceIte]
    rcases lt_trichotomy (k + 1) p₁.length with hlt | heq | hgt
    · rw [hgetL k (by omega), hgetL (k + 1) (by omega), hgetL (k + 2) (by omega)]
      exact hp₁_col k hlt
    · have hk2 : q.getVert (k + 2) = p₂.reverse.getVert 1 := by
        rw [show k + 2 = p₁.length + 1 by omega, hgetR (p₁.length + 1) (by omega),
          Nat.add_sub_cancel_left]
      rw [show k = p₁.length - 1 by omega, hgetL (p₁.length - 1) (by omega),
        show p₁.length - 1 + 1 = p₁.length by omega, hgetL p₁.length le_rfl,
        SimpleGraph.Walk.getVert_length, show p₁.length - 1 + 2 = k + 2 by omega, hk2]
      have hadj1 : (G.induce U).skeleton.Adj (p₁.getVert (p₁.length - 1)) w := by
        have h := p₁.adj_getVert_succ (i := p₁.length - 1) (by omega)
        rwa [show p₁.length - 1 + 1 = p₁.length by omega, SimpleGraph.Walk.getVert_length] at h
      have hadj2 : (G.induce U).skeleton.Adj w (p₂.reverse.getVert 1) := by
        simpa using p₂.reverse.adj_getVert_succ (i := 0) (by omega)
      exact ⟨by_contra fun hnh ↦ hw.2 _ (p₁.getVert (p₁.length - 1)).2
          ((induce_arrow G U _ _).mp (arrow_of_skeleton_adj_of_not_hasHead hadj1 hnh)),
        by_contra fun hnh ↦ hw.2 _ (p₂.reverse.getVert 1).2
          ((induce_arrow G U _ _).mp (arrow_of_skeleton_adj_of_not_hasHead hadj2.symm hnh))⟩
    · rw [hgetR k (by omega), hgetR (k + 1) (by omega), hgetR (k + 2) (by omega),
        show k + 1 - p₁.length = k - p₁.length + 1 by omega,
        show k + 2 - p₁.length = k - p₁.length + 2 by omega]
      exact hq₂_col (k - p₁.length) (by omega)
  obtain ⟨p, hp⟩ := exists_isColliderPath_of_isColliderWalk huv hq_col
  exact hnadj ((augmentedGraph_adj _ u v).mpr ⟨huv, p, hp⟩)

private lemma pairwise_sdiffIndep_of_augmented_nonadj [Finite V]
    {J : Set V → Set V → Set V → Prop} {po : PartialOrder V}
    (hCG : IsDisjointCompositionalGraphoid J) (hcompat : IsIndepCompatibleOrder J po)
    (hstab : IsOrderedStable po J) :
    let G := directedSkeleton J po
    ∀ (U : Set V), G.IsAncestralSet U → ∀ {u v : V} (huU : u ∈ U) (hvU : v ∈ U),
      u ≠ v → ¬ (G.induce U).augmentedGraph.Adj ⟨u, huU⟩ ⟨v, hvU⟩ →
      sdiffIndep J {u} {v} (U \ {u, v}) := by
  intro G
  have hG : G.IsAncestral := isAncestral_directedSkeleton J po
  have hstab' : IsOrderedStable (G.minimalOrder hG) J :=
    (isIndepCompatibleOrder_iff.mp hcompat) ▸ hstab
  have hCG' : IsCompositionalGraphoid (sdiffIndep J) :=
    isCompositionalGraphoid_sdiffIndep_iff.mpr hCG
  have hsymJ : ∀ ⦃i j : V⦄ ⦃C : Set V⦄, i ≠ j → i ∉ C → j ∉ C → J {i} {j} C → J {j} {i} C :=
    fun i j C hij hiC hjC ↦
      (isDisjointSemiGraphoid_iff.mp (isDisjointGraphoid_iff.mp
        (isDisjointCompositionalGraphoid_iff.mp hCG).1).1).2.1
        (Set.disjoint_singleton.mpr hij) (Set.disjoint_singleton_left.mpr hiC)
        (Set.disjoint_singleton_left.mpr hjC)
  suffices ∀ n : ℕ, ∀ (U : Set V), U.ncard = n → G.IsAncestralSet U →
      ∀ m : ℕ, ∀ {u v : V} (huU : u ∈ U) (hvU : v ∈ U),
        (ancestralSinks G U \ {u, v}).ncard = m → u ≠ v →
        ¬ (G.induce U).augmentedGraph.Adj ⟨u, huU⟩ ⟨v, hvU⟩ →
        sdiffIndep J {u} {v} (U \ {u, v}) from
    fun U hU _ _ huU hvU huv hnadj ↦ this U.ncard U rfl hU _ huU hvU rfl huv hnadj
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih_out =>
    intro U hU_card hU m; induction m using Nat.strong_induction_on with
    | ind m ih_in =>
      intro u v huU hvU hm_card huv hnadj
      rcases (ancestralSinks G U \ {u, v}).eq_empty_or_nonempty with hemp | ⟨w, hwS, hw_not_uv⟩
      · have hn_sk : ¬ (indepSkeleton J).Adj u v := by
          rw [← directedSkeleton_skeleton J po]; intro hadj
          exact hnadj ((G.induce U).skeleton_le_augmentedGraph
            ((G.induce_skeleton_adj U ⟨u, huU⟩ ⟨v, hvU⟩).mpr hadj))
        rw [indepSkeleton_adj_of_symm hsymJ] at hn_sk; push Not at hn_sk
        obtain ⟨C₀, huC₀, hvC₀, hJC₀⟩ := hn_sk huv
        rw [sdiff_pair_eq_ancestorsPair_of_sinks_subset hG.isAcyclic hU huU hvU hemp]
        exact (sdiffIndep_of_disjoint J (Set.disjoint_singleton.mpr huv)
          (Set.disjoint_singleton_left.mpr (by simp))
          (Set.disjoint_singleton_left.mpr (by simp))).mpr
          (hstab'.ancestorsPair_of_indep hG huv huC₀ hvC₀ hJC₀)
      · have hwU : w ∈ U := hwS.1
        have hwu : w ≠ u := fun h ↦ hw_not_uv (Set.mem_insert_iff.mpr (.inl h))
        have hwv : w ≠ v := fun h ↦ hw_not_uv (Set.mem_insert_iff.mpr (.inr h))
        let U' : Set V := U \ {w}
        have h_uv : sdiffIndep J {u} {v} (U' \ {u, v}) :=
          ih_out _ (hU_card ▸ ncard_sdiff_singleton_lt hwU) U' rfl
            (isAncestralSet_sdiff_sink hU hwS) _ ⟨huU, hwu.symm⟩ ⟨hvU, hwv.symm⟩ rfl huv
            (fun h ↦ hnadj (augmentedGraph_induce_mono Set.sdiff_subset h))
        have step_side : ∀ {x y : V} (hxU : x ∈ U) (hyU : y ∈ U), x ≠ y → w ≠ x → w ≠ y →
            (ancestralSinks G U \ {x, y}).ncard = m → sdiffIndep J {x} {y} (U' \ {x, y}) →
            ¬ (G.induce U).augmentedGraph.Adj ⟨x, hxU⟩ ⟨w, hwU⟩ →
            sdiffIndep J {x} {y} (U \ {x, y}) := by
          intro x y hxU hyU hxy hwx hwy hm_xy h_xy hnadj_xw
          have hC_un : (U' \ {x, y}) ∪ {w} = U \ {x, y} := by
            ext z; simp only [U', Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
              Set.mem_singleton_iff]
            exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1.1, h1.2⟩)
              (fun hzw ↦ ⟨hzw ▸ hwU, fun h' ↦ h'.elim (fun hzx ↦ hwx (hzw ▸ hzx))
                (fun hzy ↦ hwy (hzw ▸ hzy))⟩),
              fun ⟨hzU, hnot⟩ ↦ by_cases Or.inr fun hzw ↦ .inl ⟨⟨hzU, hzw⟩, hnot⟩⟩
          rw [← hC_un]
          by_cases hyS : y ∈ ancestralSinks G U
          · have h_xw := ih_out _ (hU_card ▸ ncard_sdiff_singleton_lt hyU) (U \ {y}) rfl
              (isAncestralSet_sdiff_sink hU hyS) _ ⟨hxU, hxy⟩ ⟨hwU, hwy⟩ rfl hwx.symm
              (fun h ↦ hnadj_xw (augmentedGraph_induce_mono Set.sdiff_subset h))
            have hW_eq : (U \ {y}) \ {x, w} = U' \ {x, y} := by
              ext z; simp only [U', Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            exact hCG'.isSemiGraphoid.weak_union (hCG'.composition h_xy (hW_eq ▸ h_xw))
          · have hssub : ancestralSinks G U \ {x, w} ⊂ ancestralSinks G U \ {x, y} :=
              ⟨fun z ⟨hzS, hzxw⟩ ↦ ⟨hzS, fun hzxy ↦ (Set.mem_insert_iff.mp hzxy).elim
                (fun h ↦ hzxw (h ▸ Set.mem_insert z {w})) (fun h ↦ hyS (h ▸ hzS))⟩,
               fun hsub ↦ (hsub ⟨hwS, fun h ↦ (Set.mem_insert_iff.mp h).elim hwx hwy⟩).2
                (Set.mem_insert_of_mem x rfl)⟩
            have hm_lt : (ancestralSinks G U \ {x, w}).ncard < m :=
              hm_xy ▸ Set.ncard_lt_ncard hssub (ancestralSinks G U \ {x, y}).toFinite
            have h_xw := ih_in _ hm_lt hxU hwU rfl hwx.symm hnadj_xw
            have h_eq : U \ {x, w} = {y} ∪ (U' \ {x, y}) := by
              ext z; simp only [U', Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              exact ⟨fun ⟨hzU, hnot⟩ ↦ by_cases Or.inl fun hzy ↦
                .inr ⟨⟨hzU, fun hzw ↦ hnot (.inr hzw)⟩,
                  fun h' ↦ h'.elim (fun hzx ↦ hnot (.inl hzx)) hzy⟩,
                fun h ↦ h.elim (fun hzy ↦ ⟨hzy ▸ hyU,
                  fun h' ↦ h'.elim (fun hzx ↦ hxy (hzy ▸ hzx).symm)
                    (fun hzw ↦ hwy (hzy ▸ hzw).symm)⟩)
                  (fun ⟨⟨hzU, hzw⟩, hnot⟩ ↦ ⟨hzU, fun h' ↦ h'.elim (hnot ∘ .inl) hzw⟩)⟩
            rw [h_eq] at h_xw
            exact hCG'.isSemiGraphoid.weak_union (hCG'.isSemiGraphoid.contraction h_xy h_xw)
        have huv_sub : (⟨u, huU⟩ : U) ≠ ⟨v, hvU⟩ := fun h ↦ huv (congrArg Subtype.val h)
        rcases not_both_augmented_adj_of_sink (w := ⟨w, hwU⟩) hwS hnadj huv_sub with hn_uw | hn_vw
        · exact step_side huU hvU huv hwu hwv hm_card h_uv hn_uw
        · have hpair : ({v, u} : Set V) = {u, v} := Set.pair_comm v u
          have res := step_side hvU huU huv.symm hwv hwu (hpair ▸ hm_card)
            (hpair ▸ hCG'.isSemiGraphoid.symm h_uv) hn_vw
          exact hCG'.isSemiGraphoid.symm (hpair ▸ res)

private lemma isGraphoid_image_subtype {U : Set V} {I : Set V → Set V → Set V → Prop}
    (hI : IsGraphoid I) : IsGraphoid
      (fun X Y Z : Set U ↦ I (Subtype.val '' X) (Subtype.val '' Y) (Subtype.val '' Z)) := by
  have hs := hI.isSemiGraphoid
  rw [isGraphoid_iff, isSemiGraphoid_iff]
  refine ⟨⟨fun X Z ↦ by simpa using hs.trivial_right (Subtype.val '' X) (Subtype.val '' Z),
    fun _ _ _ h ↦ hs.symm h,
    fun X Y D Z h ↦ by rw [Set.image_union] at h; exact hs.decomp h,
    fun X Y D Z h ↦ by rw [Set.image_union] at h ⊢; exact hs.weak_union h,
    fun X Y D Z h1 h2 ↦ by rw [Set.image_union] at h2 ⊢; exact hs.contraction h1 h2⟩,
    fun X Y D Z hYD h1 h2 ↦ ?_⟩
  rw [Set.image_union] at h1 h2 ⊢
  exact hI.intersection (Set.disjoint_image_of_injective Subtype.val_injective hYD) h1 h2

/-- **Global Markovianity of directed skeletons**: on `[Finite V]`, if `J` is a disjoint-subset
compositional graphoid, `po` is a `J`-compatible partial order, and `J` satisfies `IsOrderedStable`
with respect to `po`, then `J` is Markovian to `directedSkeleton J po`. -/
theorem isAncestralMarkov_directedSkeleton [Finite V] {J : Set V → Set V → Set V → Prop}
    {po : PartialOrder V} (hCG : IsDisjointCompositionalGraphoid J)
    (hcompat : IsIndepCompatibleOrder J po) (hstab : IsOrderedStable po J) :
    (directedSkeleton J po).IsAncestralMarkov J := by
  rw [isAncestralMarkov_iff]; intro A B C hAB hAC hBC hsep
  let G := directedSkeleton J po
  have hG : G.IsAncestral := isAncestral_directedSkeleton J po
  have hCG' : IsCompositionalGraphoid (sdiffIndep J) :=
    isCompositionalGraphoid_sdiffIndep_iff.mpr hCG
  let U : Set V := G.ancestralHull (A ∪ B ∪ C)
  let J_U : Set U → Set U → Set U → Prop :=
    fun X Y Z ↦ sdiffIndep J (Subtype.val '' X) (Subtype.val '' Y) (Subtype.val '' Z)
  have hPM : IsPairwiseMarkov (G.induce U).augmentedGraph J_U := by
    rw [isPairwiseMarkov_iff]; intro x y hne hnadj
    have hpair := pairwise_sdiffIndep_of_augmented_nonadj hCG hcompat hstab U
      (G.isAncestralSet_ancestralHull (A ∪ B ∪ C)) x.2 y.2 (fun h ↦ hne (Subtype.ext h)) hnadj
    have himg : Subtype.val '' (Set.univ \ ({x, y} : Set U)) = U \ {x.1, y.1} := by
      ext z; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_and, Subtype.exists]
      exact ⟨fun ⟨w, hwU, hnot, hzw⟩ ↦ ⟨hzw ▸ hwU, fun h ↦ hnot (h.elim
          (fun hzx ↦ .inl (Subtype.ext (hzw.trans hzx)))
          (fun hzy ↦ .inr (Subtype.ext (hzw.trans hzy))))⟩,
        fun ⟨hzU, hnot⟩ ↦ ⟨z, hzU, fun h ↦ hnot (h.elim
          (fun hzx ↦ .inl (congrArg Subtype.val hzx))
          (fun hzy ↦ .inr (congrArg Subtype.val hzy))), rfl⟩⟩
    change sdiffIndep J (Subtype.val '' ({x} : Set U)) (Subtype.val '' ({y} : Set U))
      (Subtype.val '' (Set.univ \ ({x, y} : Set U)))
    rwa [Set.image_singleton, Set.image_singleton, himg]
  have hGM := hPM.isGlobalMarkov_of_isGraphoid (isGraphoid_image_subtype hCG'.isGraphoid)
  have hJU := isGlobalMarkov_iff.mp hGM (hAB.preimage Subtype.val) (hAC.preimage Subtype.val)
    (hBC.preimage Subtype.val) ((hG.mSeparated_iff_separates_augmented_induce A B C).mp hsep)
  have himg_sub : ∀ {S : Set V}, S ⊆ U → Subtype.val '' (Subtype.val ⁻¹' S : Set U) = S :=
    fun hS ↦ (Subtype.image_preimage_coe U _).trans (Set.inter_eq_self_of_subset_right hS)
  change sdiffIndep J (Subtype.val '' (Subtype.val ⁻¹' A : Set U))
    (Subtype.val '' (Subtype.val ⁻¹' B : Set U))
    (Subtype.val '' (Subtype.val ⁻¹' C : Set U)) at hJU
  rw [himg_sub ((Set.subset_union_left.trans Set.subset_union_left).trans
      (G.subset_ancestralHull _)),
    himg_sub ((Set.subset_union_right.trans Set.subset_union_left).trans
      (G.subset_ancestralHull _)),
    himg_sub (Set.subset_union_right.trans (G.subset_ancestralHull _))] at hJU
  exact (sdiffIndep_of_disjoint J hAB hAC hBC).mp hJU

/-- **Minimal Markovianity of directed skeletons**: under the hypotheses of
`isAncestralMarkov_directedSkeleton`, `J` is minimally Markovian to `directedSkeleton J po`. -/
theorem isMinimallyMarkov_directedSkeleton [Finite V] {J : Set V → Set V → Set V → Prop}
    {po : PartialOrder V} (hCG : IsDisjointCompositionalGraphoid J)
    (hcompat : IsIndepCompatibleOrder J po) (hstab : IsOrderedStable po J) :
    (directedSkeleton J po).IsMinimallyMarkov J :=
  isMinimallyMarkov_iff.mpr
    ⟨isAncestralMarkov_directedSkeleton hCG hcompat hstab, (directedSkeleton_skeleton J po).symm⟩

end DirectedSkeletonMarkov

/-! ### 3. Sadeghi's Graphical Faithfulness Characterization -/

section SadeghiFaithfulness

variable {V : Type*}

private lemma isPath_drop {H : SimpleGraph V} {a b : V} {p : H.Walk a b} (hp : p.IsPath)
    {s : ℕ} (hs : s ≤ p.length) : (p.drop s).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_get]
  intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
  simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert,
    SimpleGraph.Walk.drop_getVert] at heq
  have hm₁' : m₁ ≤ p.length - s := by
    have := (p.drop s).length_support; rw [SimpleGraph.Walk.drop_length] at this; omega
  have hm₂' : m₂ ≤ p.length - s := by
    have := (p.drop s).length_support; rw [SimpleGraph.Walk.drop_length] at this; omega
  have hinj := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
    (by rw [Set.mem_ofPred_eq]; omega) heq
  exact Fin.ext (by omega : m₁ = m₂)

private lemma path_getVert_ne' {H : SimpleGraph V} {a b : V} {p : H.Walk a b} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (hne : i ≠ j) :
    p.getVert i ≠ p.getVert j := fun heq ↦
  hne (hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; exact hi)
    (by rw [Set.mem_ofPred_eq]; exact hj) heq)

private lemma isConnectingWalk_take {G : DirectedMixedGraph V} {C : Set V} {a b : V}
    {p : G.skeleton.Walk a b} {s : ℕ} (hs : s ≤ p.length) (haC : a ∉ C) (hsC : p.getVert s ∉ C)
    (hint : ∀ k < s - 1,
      ((G.HasHead (p.getVert k) (p.getVert (k + 1)) ∧
          G.HasHead (p.getVert (k + 2)) (p.getVert (k + 1))) →
        p.getVert (k + 1) ∈ G.ancestralHull C) ∧
      (¬ (G.HasHead (p.getVert k) (p.getVert (k + 1)) ∧
          G.HasHead (p.getVert (k + 2)) (p.getVert (k + 1))) →
        p.getVert (k + 1) ∉ C)) :
    G.IsConnectingWalk C (p.take s) := by
  rw [isConnectingWalk_iff]; refine ⟨haC, hsC, fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hs] at hk
  simp only [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : k ≤ s),
    Nat.min_eq_right (by omega : k + 1 ≤ s), Nat.min_eq_right (by omega : k + 2 ≤ s)]
  exact hint k (by omega)

private lemma indep_backward_arrow_step {J : Set V → Set V → Set V → Prop} {po : PartialOrder V}
    (hST : IsSingletonTransitive J) (hup : IsOrderedUpwardStable po J) {x a b : V} {C' : Set V}
    (hab : (directedSkeleton J po).arrow a b) (hxC' : x ∉ C') (haC' : a ∉ C') (hbC' : b ∉ C')
    (hxb_ne : x ≠ b) (hJxb : J {x} {b} C') : x ≠ a ∧ J {x} {a} C' := by
  obtain ⟨hadj_ab, hlt_ba⟩ := (directedSkeleton_arrow J po a b).mp hab
  have hxa : x ≠ a := fun h ↦ ((indepSkeleton_adj.mp hadj_ab).2 C' (h ▸ hxC') hbC').1 (h ▸ hJxb)
  have hba : b ≠ a := hadj_ab.ne.symm
  have hJ_ins : J {x} {b} (insert a C') :=
    isOrderedUpwardStable_iff.mp hup hxb_ne hxC' hbC' hxa.symm hba.symm (.inr hlt_ba) hJxb
  rcases isSingletonTransitive_iff.mp hST hxb_ne hxa hba hxC' hbC' haC' hJxb hJ_ins with
    hJxa | hJba
  exacts [⟨hxa, hJxa⟩, (((indepSkeleton_adj.mp hadj_ab).2 C' haC' hbC').2 hJba).elim]

private lemma indep_of_deactivated_hull {J : Set V → Set V → Set V → Prop} {po : PartialOrder V}
    (hST : IsSingletonTransitive J) (hup : IsOrderedUpwardStable po J) {x v z : V} {C' : Set V}
    (hxC' : x ∉ C') (hxz : x ≠ z) (hJxz : J {x} {z} C')
    (hvC : v ∈ (directedSkeleton J po).ancestralHull (insert z C'))
    (hvnotC' : v ∉ (directedSkeleton J po).ancestralHull C') :
    x ≠ v ∧ J {x} {v} C' := by
  let G := directedSkeleton J po
  have hvz : ReflTransGen G.arrow v z := by
    rcases mem_ancestralHull_iff.mp hvC with hv_mem | ⟨w, hw_mem, hvw⟩
    · exact (Set.mem_insert_iff.mp hv_mem).elim (fun h ↦ h ▸ .refl)
        fun hvC' ↦ (hvnotC' (G.subset_ancestralHull C' hvC')).elim
    · exact (Set.mem_insert_iff.mp hw_mem).elim (fun h ↦ h ▸ hvw.to_reflTransGen) fun hwC' ↦
        (hvnotC' (mem_ancestralHull_iff.mpr (.inr ⟨w, hwC', hvw⟩))).elim
  suffices ∀ {u : V}, ReflTransGen G.arrow u z → u ∉ G.ancestralHull C' → x ≠ u ∧ J {x} {u} C' from
    this hvz hvnotC'
  intro u huz; induction huz using ReflTransGen.head_induction_on with
  | refl => exact fun _ ↦ ⟨hxz, hJxz⟩
  | @head a b hab _ ih =>
    intro ha_not
    have hb_not : b ∉ G.ancestralHull C' := fun hb ↦ ha_not (mem_ancestralHull_of_arrow hab hb)
    obtain ⟨hxb_ne, hJxb⟩ := ih hb_not
    exact indep_backward_arrow_step hST hup hab hxC'
      (fun h ↦ ha_not (G.subset_ancestralHull C' h))
      (fun h ↦ hb_not (G.subset_ancestralHull C' h)) hxb_ne hJxb

private lemma noncollider_right_mem_ancestors {G : DirectedMixedGraph V} {a b : V}
    (q : G.skeleton.Walk a b)
    (hcol_anc : ∀ k, k + 1 < q.length →
      G.HasHead (q.getVert k) (q.getVert (k + 1)) ∧
        G.HasHead (q.getVert (k + 2)) (q.getVert (k + 1)) →
      q.getVert (k + 1) ∈ G.ancestors a ∪ G.ancestors b) :
    ∀ d : ℕ, ∀ s : ℕ, q.length - s = d → 0 < s → s < q.length →
      ¬ G.HasHead (q.getVert (s + 1)) (q.getVert s) →
      q.getVert s ∈ G.ancestors a ∪ G.ancestors b
  | 0, _, hd, _, hs, _ => by omega
  | d + 1, s, hd, _, hs, hnh => by
    have hfwd : G.arrow (q.getVert s) (q.getVert (s + 1)) :=
      arrow_of_skeleton_adj_of_not_hasHead (q.adj_getVert_succ hs).symm hnh
    have lift_anc : q.getVert (s + 1) ∈ G.ancestors a ∪ G.ancestors b →
        q.getVert s ∈ G.ancestors a ∪ G.ancestors b := fun h1 ↦
      h1.elim (fun ha ↦ .inl (mem_ancestors_iff.mpr (.head hfwd (mem_ancestors_iff.mp ha))))
        (fun hb ↦ .inr (mem_ancestors_iff.mpr (.head hfwd (mem_ancestors_iff.mp hb))))
    rcases eq_or_lt_of_le (by omega : s + 1 ≤ q.length) with heq | hlt
    · right; rw [mem_ancestors_iff]
      have hlast : q.getVert (s + 1) = b := by rw [heq, SimpleGraph.Walk.getVert_length]
      rw [hlast] at hfwd; exact .single hfwd
    · by_cases hbwd : G.HasHead (q.getVert (s + 2)) (q.getVert (s + 1))
      · exact lift_anc (hcol_anc s hlt ⟨hasHead_iff.mpr (.inl hfwd), hbwd⟩)
      · exact lift_anc (noncollider_right_mem_ancestors q hcol_anc d (s + 1) (by omega)
          (by omega) hlt hbwd)

private lemma isInducingPath_of_subset_ancestorsPair {G : DirectedMixedGraph V} {i j : V}
    {C : Set V} {p : G.skeleton.Walk i j} (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (hconn : G.IsConnectingWalk C p) (hC_sub : C ⊆ G.ancestorsPair i j)
    (hno_nc : ¬ ∃ r : ℕ, r + 1 < p.length ∧
      ¬ (G.HasHead (p.getVert r) (p.getVert (r + 1)) ∧
          G.HasHead (p.getVert (r + 2)) (p.getVert (r + 1))) ∧
      p.getVert (r + 1) ∈ G.ancestors i ∪ G.ancestors j) :
    G.IsInducingPath p := by
  have hint := (isConnectingWalk_iff.mp hconn).2.2
  have hcol_anc : ∀ r, r + 1 < p.length →
      G.HasHead (p.getVert r) (p.getVert (r + 1)) ∧
        G.HasHead (p.getVert (r + 2)) (p.getVert (r + 1)) →
      p.getVert (r + 1) ∈ G.ancestors i ∪ G.ancestors j := fun r hr hcol ↦ by
    rcases mem_ancestralHull_iff.mp ((hint r hr).1 hcol) with hvC | ⟨w, hwC, hvw⟩
    · exact (mem_ancestorsPair_iff.mp (hC_sub hvC)).1
    · exact ((mem_ancestorsPair_iff.mp (hC_sub hwC)).1).elim
        (fun hwi ↦ .inl (mem_ancestors_iff.mpr (hvw.trans (mem_ancestors_iff.mp hwi))))
        (fun hwj ↦ .inr (mem_ancestors_iff.mpr (hvw.trans (mem_ancestors_iff.mp hwj))))
  rw [isInducingPath_iff]; refine ⟨hp, hlen, fun r hr ↦ ?_⟩
  by_cases hcol : G.HasHead (p.getVert r) (p.getVert (r + 1)) ∧
      G.HasHead (p.getVert (r + 2)) (p.getVert (r + 1))
  · exact ⟨hcol.1, hcol.2, hcol_anc r hr hcol⟩
  · exfalso; apply hno_nc; refine ⟨r, hr, hcol, ?_⟩
    by_cases hr_head : ¬ G.HasHead (p.getVert (r + 2)) (p.getVert (r + 1))
    · exact noncollider_right_mem_ancestors p hcol_anc (p.length - (r + 1))
        (r + 1) rfl (Nat.succ_pos r) hr hr_head
    · push Not at hr_head
      have hl_nh : ¬ G.HasHead (p.getVert r) (p.getVert (r + 1)) := fun hl ↦ hcol ⟨hl, hr_head⟩
      have hrev_col : ∀ s, s + 1 < p.reverse.length →
          G.HasHead (p.reverse.getVert s) (p.reverse.getVert (s + 1)) ∧
            G.HasHead (p.reverse.getVert (s + 2)) (p.reverse.getVert (s + 1)) →
          p.reverse.getVert (s + 1) ∈ G.ancestors j ∪ G.ancestors i := fun s hs hc_rev ↦ by
        rw [SimpleGraph.Walk.length_reverse] at hs
        have h0 : p.reverse.getVert s = p.getVert (p.length - (s + 2) + 2) := by
          rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
        have h1 : p.reverse.getVert (s + 1) = p.getVert (p.length - (s + 2) + 1) := by
          rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
        rw [h0, h1, SimpleGraph.Walk.getVert_reverse p (s + 2)] at hc_rev
        rw [h1, Set.union_comm]
        exact hcol_anc (p.length - (s + 2)) (by omega) ⟨hc_rev.2, hc_rev.1⟩
      have hrev_nh : ¬ G.HasHead (p.reverse.getVert (p.length - (r + 1) + 1))
          (p.reverse.getVert (p.length - (r + 1))) := by
        rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse,
          show p.length - (p.length - (r + 1)) = r + 1 by omega,
          show p.length - (p.length - (r + 1) + 1) = r by omega]
        exact hl_nh
      have hmem := noncollider_right_mem_ancestors p.reverse hrev_col (r + 1)
        (p.length - (r + 1)) (by rw [SimpleGraph.Walk.length_reverse]; omega)
        (by omega) (by rw [SimpleGraph.Walk.length_reverse]; omega) hrev_nh
      rwa [SimpleGraph.Walk.getVert_reverse,
        show p.length - (p.length - (r + 1)) = r + 1 by omega, Set.union_comm] at hmem

private lemma exists_first_deactivated_collider {J : Set V → Set V → Set V → Prop}
    {po : PartialOrder V} (hST : IsSingletonTransitive J) (hup : IsOrderedUpwardStable po J)
    {a b z : V} {C : Set V} (hzC : z ∈ C)
    (q : (directedSkeleton J po).skeleton.Walk a b) (hqp : q.IsPath)
    (hqC : (directedSkeleton J po).IsConnectingWalk C q)
    (hqnC' : ¬ (directedSkeleton J po).IsConnectingWalk (C \ {z}) q)
    (haz : a ≠ z) (haC' : a ∉ C \ {z}) (hJaz : J {a} {z} (C \ {z})) :
    ∃ (r₀ : ℕ), r₀ + 1 < q.length ∧ a ≠ q.getVert (r₀ + 1) ∧
      (q.take (r₀ + 1)).IsPath ∧ (q.take (r₀ + 1)).length = r₀ + 1 ∧
      (directedSkeleton J po).IsConnectingWalk (C \ {z}) (q.take (r₀ + 1)) ∧
      J {a} {q.getVert (r₀ + 1)} (C \ {z}) := by
  let G := directedSkeleton J po
  obtain ⟨-, hbC_q, hq_int⟩ := isConnectingWalk_iff.mp hqC
  have hex_col : ∃ r : ℕ, r + 1 < q.length ∧
      G.HasHead (q.getVert r) (q.getVert (r + 1)) ∧
      G.HasHead (q.getVert (r + 2)) (q.getVert (r + 1)) ∧
      q.getVert (r + 1) ∉ G.ancestralHull (C \ {z}) := by
    by_contra hno; push Not at hno; apply hqnC'
    rw [isConnectingWalk_iff]
    exact ⟨haC', fun h ↦ hbC_q h.1, fun r hr ↦
      ⟨fun hc ↦ hno r hr hc.1 hc.2, fun hnc hmem ↦ (hq_int r hr).2 hnc hmem.1⟩⟩
  classical
  let r₀ := Nat.find hex_col
  obtain ⟨hr₀_lt, hh1, hh2, hv_notC'⟩ := Nat.find_spec hex_col
  have hins : insert z (C \ {z}) = C := by ext x; by_cases hxz : x = z <;> simp [hxz, hzC]
  obtain ⟨hav, hJav⟩ := indep_of_deactivated_hull hST hup haC' haz hJaz
    (hins.symm ▸ (hq_int r₀ hr₀_lt).1 ⟨hh1, hh2⟩) hv_notC'
  refine ⟨r₀, hr₀_lt, hav, hqp.take (r₀ + 1), ?_, ?_, hJav⟩
  · rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (le_of_lt hr₀_lt)]
  · refine isConnectingWalk_take (le_of_lt hr₀_lt) haC'
      (fun h ↦ hv_notC' (G.subset_ancestralHull _ h)) fun s hs ↦ ?_
    exact ⟨fun hc ↦ by_contra fun hout ↦
      Nat.find_min hex_col (by omega : s < r₀) ⟨by omega, hc.1, hc.2, hout⟩,
      fun hnc hmem ↦ (hq_int s (by omega)).2 hnc hmem.1⟩

/-- **Faithfulness of maximal directed skeletons**: on `[Finite V]`, if `J` is a
singleton-transitive disjoint-subset compositional graphoid and `po` is a `J`-compatible partial
order such that `directedSkeleton J po` is maximal and `J` satisfies `IsOrderedStable po J`, then
`J` is faithful to `directedSkeleton J po`. -/
theorem isFaithful_directedSkeleton [Finite V] {J : Set V → Set V → Set V → Prop}
    {po : PartialOrder V} (hCG : IsDisjointCompositionalGraphoid J)
    (hST : IsSingletonTransitive J) (hcompat : IsIndepCompatibleOrder J po)
    (hmax : (directedSkeleton J po).IsMaximal) (hstab : IsOrderedStable po J) :
    (directedSkeleton J po).IsFaithful J := by
  let G := directedSkeleton J po
  have hG : G.IsAncestral := isAncestral_directedSkeleton J po
  have hpo : po = G.minimalOrder hG := isIndepCompatibleOrder_iff.mp hcompat
  obtain ⟨hup, hdown⟩ := isOrderedStable_iff.mp hstab
  have hupG : IsOrderedUpwardStable (G.minimalOrder hG) J := hpo ▸ hup
  have hdownG : IsOrderedDownwardStable (G.minimalOrder hG) J := hpo ▸ hdown
  have hCG' : IsCompositionalGraphoid (sdiffIndep J) :=
    isCompositionalGraphoid_sdiffIndep_iff.mpr hCG
  have hno_conn : ∀ m c : ℕ, ∀ {i j : V} {C : Set V} (p : G.skeleton.Walk i j),
      p.length = m → C.ncard = c → i ≠ j → p.IsPath → G.IsConnectingWalk C p → ¬ J {i} {j} C := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih_m =>
      intro c; induction c using Nat.strong_induction_on with
      | ind c ih_c =>
        intro i j C p hm hc hij hp hconn hJ
        obtain ⟨hiC, hjC, hint⟩ := isConnectingWalk_iff.mp hconn
        have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hij (p.eq_of_length_eq_zero (hm ▸ h0))
        rcases eq_or_lt_of_le hm_pos with hm1 | hm2
        · have hadj := p.adj_getVert_succ (i := 0) (by omega)
          rw [SimpleGraph.Walk.getVert_zero, Nat.zero_add, show (1 : ℕ) = p.length by omega,
            SimpleGraph.Walk.getVert_length, directedSkeleton_skeleton J po] at hadj
          exact ((indepSkeleton_adj.mp hadj).2 C hiC hjC).1 hJ
        · by_cases hex_nc : ∃ r : ℕ, r + 1 < p.length ∧
              ¬ (G.HasHead (p.getVert r) (p.getVert (r + 1)) ∧
                  G.HasHead (p.getVert (r + 2)) (p.getVert (r + 1))) ∧
              p.getVert (r + 1) ∈ G.ancestors i ∪ G.ancestors j
          · obtain ⟨r, hr_lt, hr_nc, hr_anc⟩ := hex_nc
            let k := p.getVert (r + 1)
            have hkC : k ∉ C := (hint r hr_lt).2 hr_nc
            have hik : i ≠ k := p.getVert_zero ▸
              path_getVert_ne' hp (Nat.zero_le _) (le_of_lt hr_lt) (Nat.succ_ne_zero r).symm
            have hjk : j ≠ k := p.getVert_length ▸
              path_getVert_ne' hp le_rfl (le_of_lt hr_lt) hr_lt.ne'
            have hlt : (G.minimalOrder hG).lt i k ∨ (G.minimalOrder hG).lt j k := by
              rwa [minimalOrder_lt_iff, minimalOrder_lt_iff]
            have hJ_ins := isOrderedUpwardStable_iff.mp hupG hij hiC hjC hik.symm hjk.symm hlt hJ
            rcases isSingletonTransitive_iff.mp hST hij hik hjk hiC hjC hkC hJ hJ_ins with
              hJik | hJjk
            · have hp1_len : (p.take (r + 1)).length = r + 1 := by
                rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (le_of_lt hr_lt)]
              exact ih_m (r + 1) (by omega) C.ncard (p.take (r + 1)) hp1_len rfl hik
                (hp.take (r + 1))
                (isConnectingWalk_take (le_of_lt hr_lt) hiC hkC fun s hs ↦ hint s (by omega)) hJik
            · have hdrop_conn : G.IsConnectingWalk C (p.drop (r + 1)) := by
                rw [isConnectingWalk_iff]; refine ⟨hkC, hjC, fun s hs ↦ ?_⟩
                rw [SimpleGraph.Walk.drop_length] at hs
                simp only [SimpleGraph.Walk.drop_getVert,
                  show r + 1 + (s + 1) = r + 1 + s + 1 by omega,
                  show r + 1 + (s + 2) = r + 1 + s + 2 by omega]
                exact hint (r + 1 + s) (by omega)
              exact ih_m (m - (r + 1)) (by omega) C.ncard (p.drop (r + 1)).reverse
                (by simp [SimpleGraph.Walk.drop_length, hm]) rfl hjk
                (isPath_drop hp (le_of_lt hr_lt)).reverse hdrop_conn.reverse hJjk
          · rcases (C \ G.ancestorsPair i j).eq_empty_or_nonempty with hemp | hne_diff
            · have hnadj : ¬ G.skeleton.Adj i j := fun hadj ↦ by
                rw [directedSkeleton_skeleton J po] at hadj
                exact ((indepSkeleton_adj.mp hadj).2 C hiC hjC).1 hJ
              exact hG.isMaximal_iff_no_inducingPath.mp hmax hij hnadj ⟨p,
                isInducingPath_of_subset_ancestorsPair hp (hm ▸ hm_pos) hconn
                  (Set.sdiff_eq_empty.mp hemp) hex_nc⟩
            · obtain ⟨z, ⟨hzC, -⟩, hJC'⟩ :=
                exists_sdiff_singleton_indep hG hdownG hij hiC hjC hne_diff hJ
              by_cases hconn' : G.IsConnectingWalk (C \ {z}) p
              · exact ih_c _ (hc ▸ ncard_sdiff_singleton_lt hzC) p hm rfl hij hp hconn' hJC'
              · have hins : insert z (C \ {z}) = C := by
                  ext x; by_cases hxz : x = z <;> simp [hxz, hzC]
                have hiz : i ≠ z := fun h ↦ hiC (h ▸ hzC)
                have hjz : j ≠ z := fun h ↦ hjC (h ▸ hzC)
                have hiC' : i ∉ C \ {z} := fun h ↦ hiC h.1
                have hjC' : j ∉ C \ {z} := fun h ↦ hjC h.1
                have hzC' : z ∉ C \ {z} := fun h ↦ h.2 rfl
                rcases isSingletonTransitive_iff.mp hST hij hiz hjz hiC' hjC' hzC'
                    hJC' (hins.symm ▸ hJ) with hJiz | hJjz
                · obtain ⟨r₀, hr₀, hav, htp, htl, htc, hJav⟩ :=
                    exists_first_deactivated_collider hST hup hzC p hp hconn hconn' hiz hiC' hJiz
                  exact ih_m (r₀ + 1) (by omega) _ _ htl rfl hav htp htc hJav
                · have hrev_nconn : ¬ G.IsConnectingWalk (C \ {z}) p.reverse := fun hr ↦ hconn'
                    (by have hr' := hr.reverse; rwa [SimpleGraph.Walk.reverse_reverse] at hr')
                  obtain ⟨r₀, hr₀, hav, htp, htl, htc, hJav⟩ :=
                    exists_first_deactivated_collider hST hup hzC p.reverse hp.reverse
                      hconn.reverse hrev_nconn hjz hjC' hJjz
                  rw [SimpleGraph.Walk.length_reverse] at hr₀
                  exact ih_m (r₀ + 1) (by omega) _ _ htl rfl hav htp htc hJav
  rw [isFaithful_iff]; intro A B C hAB hAC hBC
  refine ⟨fun hJ ↦ ?_,
    isAncestralMarkov_iff.mp (isAncestralMarkov_directedSkeleton hCG hcompat hstab) hAB hAC hBC⟩
  rw [mSeparated_iff]; intro i hi j hj p hp hconn
  have hij : i ≠ j := fun h ↦ Set.disjoint_left.mp hAB hi (h ▸ hj)
  have hJ'_ij : sdiffIndep J {i} {j} C :=
    hCG'.isSemiGraphoid.mono (Set.singleton_subset_iff.mpr hi)
      (Set.singleton_subset_iff.mpr hj) ((sdiffIndep_of_disjoint J hAB hAC hBC).mpr hJ)
  exact hno_conn p.length C.ncard p rfl rfl hij hp hconn
    ((sdiffIndep_of_disjoint J (Set.disjoint_singleton.mpr hij)
      (Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp hAC hi))
      (Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp hBC hj))).mp hJ'_ij)

/-- **Sadeghi's graphical faithfulness characterization**: an independence relation `J` over a
finite vertex set `V` is graphical (faithful to some maximal directed ancestral graph on `V`) if
and only if `J` is a singleton-transitive disjoint-subset compositional graphoid admitting a
`J`-compatible partial order `po` for which `directedSkeleton J po` is maximal and `J` satisfies
`IsOrderedStable po J`. -/
theorem isGraphicalIndepModel_iff_exists_compatibleOrder [Finite V]
    {J : Set V → Set V → Set V → Prop} :
    IsGraphicalIndepModel J ↔
      IsDisjointCompositionalGraphoid J ∧ IsSingletonTransitive J ∧
        ∃ po : PartialOrder V,
          IsIndepCompatibleOrder J po ∧ (directedSkeleton J po).IsMaximal ∧
            IsOrderedStable po J := by
  rw [isGraphicalIndepModel_iff]
  refine ⟨fun ⟨G, hG, hM, hF⟩ ↦ ⟨hF.isDisjointCompositionalGraphoid hG,
    hF.isSingletonTransitive hG, G.minimalOrder hG, ?_, ?_,
    hF.isOrderedStable_minimalOrder hG⟩,
    fun ⟨hCG, hST, po, hcompat, hmax, hstab⟩ ↦
      ⟨directedSkeleton J po, isAncestral_directedSkeleton J po, hmax,
        isFaithful_directedSkeleton hCG hST hcompat hmax hstab⟩⟩
  · rw [isIndepCompatibleOrder_iff]; ext x y
    rw [minimalOrder_le_iff, minimalOrder_le_iff, hF.directedSkeleton_minimalOrder_eq hG hM]
  · rwa [hF.directedSkeleton_minimalOrder_eq hG hM]

end SadeghiFaithfulness

/-! ### 4. Non-Maximal 4-Vertex Sharpness Counterexample -/
section NonMaximalCounterexample
/-- The 4-vertex DAG on `Fin 4` (`0 = v₁`, `1 = v₂`, `2 = i`, `3 = j`) with arrows `(0, 1)`,
`(0, 2)`, `(0, 3)`, `(1, 2)`, `(1, 3)` and no bidirected arcs, witnessing that maximality of
`directedSkeleton J po` cannot be omitted from Sadeghi's faithfulness theorem. -/
def nonMaximalCounterexampleDAG : DirectedMixedGraph (Fin 4) where
  toDigraph := ⟨fun u v ↦ (u = 0 ∨ u = 1) ∧ u < v⟩
  arc := ⊥
  loopless_arrow v h := lt_irrefl v h.2
  antisymm_arrow _ _ h₁ h₂ := lt_asymm h₁.2 h₂.2
  disjoint_arrow_arc _ _ _ h := h

lemma nonMaximalCounterexampleDAG_def :
    nonMaximalCounterexampleDAG =
      { toDigraph := ⟨fun u v ↦ (u = 0 ∨ u = 1) ∧ u < v⟩
        arc := ⊥
        loopless_arrow := fun v h ↦ lt_irrefl v h.2
        antisymm_arrow := fun _ _ h₁ h₂ ↦ lt_asymm h₁.2 h₂.2
        disjoint_arrow_arc := fun _ _ _ h ↦ h } := rfl

@[simp, grind =] theorem nonMaximalCounterexampleDAG_arrow (u v : Fin 4) :
    nonMaximalCounterexampleDAG.arrow u v ↔ (u = 0 ∨ u = 1) ∧ u < v := .rfl

@[simp, grind =] theorem nonMaximalCounterexampleDAG_arc :
    nonMaximalCounterexampleDAG.arc = ⊥ := rfl

/-- The non-maximal 4-vertex directed ancestral graph on `Fin 4` (`0 = v₁`, `1 = v₂`, `2 = i`,
`3 = j`) with directed arrows `0 → 3`, `1 → 2` and bidirected arcs `{0, 2}`, `{1, 3}`, `{0, 1}`. -/
def nonMaximalCounterexampleGraph : DirectedMixedGraph (Fin 4) where
  toDigraph := ⟨fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2)⟩
  arc :=
    { Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
      symm := ⟨by intro u v; fin_cases u <;> fin_cases v <;> simp⟩
      loopless := ⟨by intro v; fin_cases v <;> simp⟩ }
  loopless_arrow := by intro v; fin_cases v <;> simp
  antisymm_arrow := by intro u v; fin_cases u <;> fin_cases v <;> simp
  disjoint_arrow_arc := by intro u v; fin_cases u <;> fin_cases v <;> simp

lemma nonMaximalCounterexampleGraph_def :
    nonMaximalCounterexampleGraph.arrow =
      (fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2)) := rfl

@[simp, grind =] theorem nonMaximalCounterexampleGraph_arrow (u v : Fin 4) :
    nonMaximalCounterexampleGraph.arrow u v ↔ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) := .rfl

@[simp, grind =] theorem nonMaximalCounterexampleGraph_arc_adj (u v : Fin 4) :
    nonMaximalCounterexampleGraph.arc.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := .rfl

/-- `nonMaximalCounterexampleDAG` is a directed acyclic graph (`IsDAG`). -/
theorem isDAG_nonMaximalCounterexampleDAG : nonMaximalCounterexampleDAG.IsDAG := by
  rw [isDAG_iff, isAcyclic_iff]; refine ⟨fun v hv ↦ ?_, rfl⟩
  have hlt : ∀ {a b : Fin 4}, TransGen nonMaximalCounterexampleDAG.arrow a b → a < b := by
    intro a b hab; induction hab with
    | single h => exact h.2
    | tail _ h ih => exact lt_trans ih h.2
  exact lt_irrefl v (hlt hv)

/-- `nonMaximalCounterexampleGraph` is a directed ancestral graph (`IsAncestral`). -/
theorem isAncestral_nonMaximalCounterexampleGraph :
    nonMaximalCounterexampleGraph.IsAncestral := by
  have htr : ∀ {a b : Fin 4}, TransGen nonMaximalCounterexampleGraph.arrow a b →
      nonMaximalCounterexampleGraph.arrow a b := by
    intro a b hab; induction hab with
    | single h => exact h
    | @tail c d _ hcd ih => rcases ih with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp at hcd
  rw [isAncestral_iff, isAcyclic_iff]
  refine ⟨fun v hv ↦ nonMaximalCounterexampleGraph.loopless_arrow v (htr hv),
    fun u v harc hanc ↦ ?_⟩
  exact nonMaximalCounterexampleGraph.disjoint_arrow_arc u v
    (htr (mem_ancestors_iff.mp hanc)) harc

private lemma not_mSeparated_two_three_nonMaximalCounterexampleGraph :
    ¬ nonMaximalCounterexampleGraph.MSeparated {2} {3}
        (nonMaximalCounterexampleGraph.ancestorsPair 2 3) := by
  rw [nonMaximalCounterexampleGraph.mSeparated_ancestorsPair_iff_no_inducingPath (by decide)]
  push Not
  let q : nonMaximalCounterexampleGraph.skeleton.Walk 2 3 :=
    .cons (by simp : nonMaximalCounterexampleGraph.skeleton.Adj 2 0)
      (.cons (by simp : nonMaximalCounterexampleGraph.skeleton.Adj 0 1)
        (.cons (by simp : nonMaximalCounterexampleGraph.skeleton.Adj 1 3) .nil))
  refine ⟨q, isInducingPath_iff.mpr ⟨by simp [q], by simp [q], fun k hk ↦ ?_⟩⟩
  change k + 1 < 3 at hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨by simp [q], by simp [q], .inr (mem_ancestors_iff.mpr (.single (by simp [q])))⟩
  · exact ⟨by simp [q], by simp [q], .inl (mem_ancestors_iff.mpr (.single (by simp [q])))⟩

/-- `nonMaximalCounterexampleGraph` is not maximal (`¬ IsMaximal`), witnessed by the inducing path
`2 ↔ 0 ↔ 1 ↔ 3` between the non-adjacent vertices `2` and `3`. -/
theorem not_isMaximal_nonMaximalCounterexampleGraph :
    ¬ nonMaximalCounterexampleGraph.IsMaximal := by
  rw [isAncestral_nonMaximalCounterexampleGraph.isMaximal_iff_mSeparated_ancestorsPair]
  exact fun hM ↦ not_mSeparated_two_three_nonMaximalCounterexampleGraph (hM (by decide) (by simp))

private lemma skeleton_nonMaximalCounterexample_eq :
    nonMaximalCounterexampleDAG.skeleton = nonMaximalCounterexampleGraph.skeleton := by
  ext u v; fin_cases u <;> fin_cases v <;> simp

private lemma mSeparated_singleton_nonMaximalCounterexampleDAG {a b : Fin 4} {C : Set (Fin 4)}
    (hab : a ≠ b) (haC : a ∉ C) (hbC : b ∉ C)
    (hsep : nonMaximalCounterexampleDAG.MSeparated {a} {b} C) :
    ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ C = {0, 1} := by
  have hnadj : ¬ nonMaximalCounterexampleDAG.skeleton.Adj a b := fun hadj ↦
    mSeparated_iff.mp hsep rfl rfl hadj.toWalk
      (isColliderPath_iff.mp (isColliderPath_toWalk hadj)).1
      (isConnectingWalk_iff.mpr ⟨haC, hbC, fun _ hk ↦ by simp at hk⟩)
  have hpair : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by
    fin_cases a <;> fin_cases b <;> simp at hab hnadj ⊢
  have hsep23 : nonMaximalCounterexampleDAG.MSeparated {2} {3} C :=
    hpair.elim (fun h ↦ h.1 ▸ h.2 ▸ hsep) (fun h ↦ (h.1 ▸ h.2 ▸ hsep).symm)
  have h2C : (2 : Fin 4) ∉ C := hpair.elim (fun h ↦ h.1 ▸ haC) (fun h ↦ h.2 ▸ hbC)
  have h3C : (3 : Fin 4) ∉ C := hpair.elim (fun h ↦ h.2 ▸ hbC) (fun h ↦ h.1 ▸ haC)
  have hmem01 : ∀ v : Fin 4, (v = 0 ∨ v = 1) → v ∈ C := fun v hv ↦ by
    by_contra hvC
    have hadj2v : nonMaximalCounterexampleDAG.skeleton.Adj 2 v := by
      rcases hv with rfl | rfl <;> simp
    have hadjv3 : nonMaximalCounterexampleDAG.skeleton.Adj v 3 := by
      rcases hv with rfl | rfl <;> simp
    let w : nonMaximalCounterexampleDAG.skeleton.Walk 2 3 := .cons hadj2v (.cons hadjv3 .nil)
    have hw_path : w.IsPath := by rcases hv with rfl | rfl <;> simp [w]
    refine mSeparated_iff.mp hsep23 rfl rfl w hw_path
      (isConnectingWalk_iff.mpr ⟨h2C, h3C, fun k hk ↦ ?_⟩)
    change k + 1 < 2 at hk; obtain rfl : k = 0 := by omega
    have hnh : ¬ nonMaximalCounterexampleDAG.HasHead 3 v := by rcases hv with rfl | rfl <;> simp
    exact ⟨fun hc ↦ (hnh hc.2).elim, fun _ ↦ hvC⟩
  refine ⟨hpair, ?_⟩
  ext x; have h0 := hmem01 0 (.inl rfl); have h1 := hmem01 1 (.inr rfl)
  fin_cases x <;> simp [h0, h1, h2C, h3C]

private lemma ancestorsPair_two_three_nonMaximalCounterexampleDAG :
    nonMaximalCounterexampleDAG.ancestorsPair 2 3 = {0, 1} := by
  ext x; fin_cases x <;>
    simp only [mem_ancestorsPair_iff, mem_ancestors_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  · exact ⟨fun _ ↦ .inl rfl, fun _ ↦ ⟨.inl (.single (by simp)), by decide, by decide⟩⟩
  · exact ⟨fun _ ↦ .inr rfl, fun _ ↦ ⟨.inl (.single (by simp)), by decide, by decide⟩⟩
  · simp
  · simp

private lemma ancestorsPair_two_three_nonMaximalCounterexampleGraph :
    nonMaximalCounterexampleGraph.ancestorsPair 2 3 = {0, 1} := by
  ext x; fin_cases x <;>
    simp only [mem_ancestorsPair_iff, mem_ancestors_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  · exact ⟨fun _ ↦ .inl rfl, fun _ ↦ ⟨.inr (.single (by simp)), by decide, by decide⟩⟩
  · exact ⟨fun _ ↦ .inr rfl, fun _ ↦ ⟨.inl (.single (by simp)), by decide, by decide⟩⟩
  · simp
  · simp

/-- **Sharpness of maximality in Sadeghi's graphical faithfulness characterization**: for
`J := nonMaximalCounterexampleDAG.MSeparated` and
`po := nonMaximalCounterexampleGraph.minimalOrder isAncestral_nonMaximalCounterexampleGraph`, `J`
is a graphical independence model (hence a singleton-transitive disjoint-subset compositional
graphoid), `po` is `J`-compatible with `directedSkeleton J po = nonMaximalCounterexampleGraph`, and
`J` satisfies `IsOrderedStable po J`, yet `directedSkeleton J po` is not faithful to `J` and is not
Markov equivalent to `nonMaximalCounterexampleDAG`. -/
theorem nonMaximalCounterexample_sharpness :
    let J := nonMaximalCounterexampleDAG.MSeparated
    let po := nonMaximalCounterexampleGraph.minimalOrder isAncestral_nonMaximalCounterexampleGraph
    IsGraphicalIndepModel J ∧
      (IsDisjointCompositionalGraphoid J ∧ IsSingletonTransitive J) ∧
      (directedSkeleton J po = nonMaximalCounterexampleGraph ∧ IsIndepCompatibleOrder J po) ∧
      IsOrderedStable po J ∧
      (¬ (directedSkeleton J po).IsFaithful J ∧
        ¬ nonMaximalCounterexampleGraph.MarkovEquiv nonMaximalCounterexampleDAG) := by
  intro J po
  have hD := isDAG_nonMaximalCounterexampleDAG
  have hH := isAncestral_nonMaximalCounterexampleGraph
  have hF_D : nonMaximalCounterexampleDAG.IsFaithful J :=
    isFaithful_iff.mpr fun _ _ _ _ _ _ ↦ .rfl
  have hdsk : directedSkeleton J po = nonMaximalCounterexampleGraph :=
    hH.directedSkeleton_minimalOrder_of_skeleton
      ((hD.isAncestral.indepSkeleton_mSeparated_of_isMaximal hD.isMaximal).trans
        skeleton_nonMaximalCounterexample_eq)
  have hcompat : IsIndepCompatibleOrder J po := by
    rw [isIndepCompatibleOrder_iff]; ext x y
    rw [minimalOrder_le_iff, minimalOrder_le_iff, hdsk]
  have hstab : IsOrderedStable po J := by
    rw [isOrderedStable_iff, isOrderedUpwardStable_iff, isOrderedDownwardStable_iff]
    refine ⟨fun a b k C hab haC hbC hka hkb _ hJ ↦ ?_,
      fun a b k C hab haC hbC hka hkb hna hnb _ hJ ↦ ?_⟩
    · obtain ⟨hpair, rfl⟩ := mSeparated_singleton_nonMaximalCounterexampleDAG hab haC hbC hJ
      have hk01 : k ∈ ({0, 1} : Set (Fin 4)) := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp at hka hkb ⊢
      rwa [Set.insert_eq_of_mem hk01]
    · exfalso
      obtain ⟨hpair, -⟩ := mSeparated_singleton_nonMaximalCounterexampleDAG hab haC hbC hJ
      have hk01 : k = 0 ∨ k = 1 := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp at hka hkb ⊢
      rcases hk01 with rfl | rfl
      · have hlt30 : po.lt 3 0 :=
          (minimalOrder_lt_iff hH).mpr (mem_ancestors_iff.mpr (.single (by simp)))
        exact hpair.elim (fun h ↦ hnb (h.2 ▸ hlt30)) (fun h ↦ hna (h.1 ▸ hlt30))
      · have hlt21 : po.lt 2 1 :=
          (minimalOrder_lt_iff hH).mpr (mem_ancestors_iff.mpr (.single (by simp)))
        exact hpair.elim (fun h ↦ hna (h.1 ▸ hlt21)) (fun h ↦ hnb (h.2 ▸ hlt21))
  have hD23 : J {2} {3} {0, 1} := by
    rw [← ancestorsPair_two_three_nonMaximalCounterexampleDAG]
    exact hD.isAncestral.isMaximal_iff_mSeparated_ancestorsPair.mp hD.isMaximal
      (by decide) (by simp)
  have hH23 : ¬ nonMaximalCounterexampleGraph.MSeparated {2} {3} {0, 1} := by
    rw [← ancestorsPair_two_three_nonMaximalCounterexampleGraph]
    exact not_mSeparated_two_three_nonMaximalCounterexampleGraph
  have hnotF : ¬ (directedSkeleton J po).IsFaithful J := by
    rw [hdsk, isFaithful_iff]; intro hf
    exact hH23 ((hf (by simp) (by simp) (by simp)).mp hD23)
  have hnotME : ¬ nonMaximalCounterexampleGraph.MarkovEquiv nonMaximalCounterexampleDAG := by
    rw [markovEquiv_iff]; intro hme
    exact hH23 ((hme {2} {3} {0, 1}).mpr hD23)
  exact ⟨isGraphicalIndepModel_iff.mpr ⟨nonMaximalCounterexampleDAG, hD.isAncestral,
    hD.isMaximal, hF_D⟩,
    ⟨hF_D.isDisjointCompositionalGraphoid hD.isAncestral,
      hF_D.isSingletonTransitive hD.isAncestral⟩,
    ⟨hdsk, hcompat⟩, hstab, ⟨hnotF, hnotME⟩⟩

end NonMaximalCounterexample

end ProbabilityTheory
