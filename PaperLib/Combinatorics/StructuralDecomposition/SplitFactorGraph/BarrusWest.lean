module

public import PaperLib.Combinatorics.StructuralDecomposition.SplitFactorGraph.AlternatingFour

/-!
# The Barrus–West Characterization of Tyshkevich-Indecomposable Graphs

This module completes the proof of the Barrus–West theorem characterizing Tyshkevich-indecomposable
finite simple graphs via connectedness of the alternating 4-cycle graph `A_4(G)`:

1. **Leftmost split-factor theorem**
   (`SimpleGraph.exists_leftmost_split_factor_of_not_preconnected_alternatingFourGraph`): if `V` is
   finite and `A_4(G)` is not preconnected, then there exists a connected component `c` of `A_4(G)`
   and a split partition `(K, I)` of `G[c.supp]` such that every external vertex `y ∉ c.supp` is
   complete to `K` and anticomplete to `I`.
2. **Barrus–West theorem**: a finite simple graph `G` is Tyshkevich-indecomposable iff `A_4(G)` is
   preconnected (`SimpleGraph.isTyshkevichIndecomposable_iff_preconnected_alternatingFourGraph`),
   and for nonempty finite `V` iff `A_4(G)` is connected
   (`SimpleGraph.isTyshkevichIndecomposable_iff_connected_alternatingFourGraph`).
3. **Non-degenerate witness**: `cycleGraph 4` is Tyshkevich-indecomposable
   (`SimpleGraph.isTyshkevichIndecomposable_cycleGraph_four`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `SimpleGraph.exists_leftmost_split_factor_of_not_preconnected_alternatingFourGraph`
* `SimpleGraph.isTyshkevichIndecomposable_iff_preconnected_alternatingFourGraph`
* `SimpleGraph.isTyshkevichIndecomposable_iff_connected_alternatingFourGraph`
* `SimpleGraph.isTyshkevichIndecomposable_cycleGraph_four`
-/

public section

universe u

namespace SimpleGraph

section BarrusWest

private def IsActiveComp {V : Type*} (G : SimpleGraph V)
    (c : G.alternatingFourGraph.ConnectedComponent) : Prop :=
  ∃ u ∈ c.supp, G.IsActiveVertex u

private lemma isActiveVertex_of_isActiveComp {V : Type*} {G : SimpleGraph V}
    {c : G.alternatingFourGraph.ConnectedComponent} (hc : IsActiveComp G c)
    {x : V} (hx : x ∈ c.supp) : G.IsActiveVertex x := by
  obtain ⟨u, hu, hu_act⟩ := hc
  by_cases hxu : x = u
  · exact hxu ▸ hu_act
  · have hreach : G.alternatingFourGraph.Reachable x u :=
      ConnectedComponent.exact (hx.trans hu.symm)
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact absurd rfl hxu
    | @cons _ w _ hadj _ =>
      exact isActiveVertex_iff_exists_alternatingFourGraph_adj.mpr ⟨w, hadj⟩

private lemma isActiveGraph_induce_of_isActiveComp {V : Type*} {G : SimpleGraph V}
    {c : G.alternatingFourGraph.ConnectedComponent} (hc : IsActiveComp G c) :
    (G.induce c.supp).IsActiveGraph := by
  intro ⟨x, hx⟩
  rw [isActiveVertex_iff_exists_alternatingFourGraph_adj,
    alternatingFourGraph_induce_connectedComponent_supp]
  obtain ⟨w, hadj⟩ := isActiveVertex_iff_exists_alternatingFourGraph_adj.mp
    (isActiveVertex_of_isActiveComp hc hx)
  have hw : w ∈ c.supp := (ConnectedComponent.sound hadj.reachable).symm.trans hx
  exact ⟨⟨w, hw⟩, hadj⟩

private lemma isActiveComp_of_nontrivial_supp {V : Type*} {G : SimpleGraph V}
    {c : G.alternatingFourGraph.ConnectedComponent} {x y : V}
    (hx : x ∈ c.supp) (hy : y ∈ c.supp) (hne : x ≠ y) : IsActiveComp G c := by
  have hreach : G.alternatingFourGraph.Reachable x y :=
    ConnectedComponent.exact (hx.trans hy.symm)
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj _ =>
    exact ⟨x, hx, isActiveVertex_iff_exists_alternatingFourGraph_adj.mpr ⟨w, hadj⟩⟩

private lemma supp_eq_singleton_of_not_isActiveVertex {V : Type*} {G : SimpleGraph V}
    {u : V} (hu : ¬ G.IsActiveVertex u) :
    (G.alternatingFourGraph.connectedComponentMk u).supp = {u} := by
  ext x
  simp only [ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    have hreach : G.alternatingFourGraph.Reachable u x := ConnectedComponent.exact hx.symm
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact hne rfl
    | @cons _ w _ hadj _ =>
      exact hu (isActiveVertex_iff_exists_alternatingFourGraph_adj.mpr ⟨w, hadj⟩)
  · rintro rfl; rfl

private def CompPrecedes {V : Type*} (G : SimpleGraph V)
    (c₁ c₂ : G.alternatingFourGraph.ConnectedComponent) : Prop :=
  c₁ ≠ c₂ ∧ ∃ K₁ I₁ : Set V,
    Disjoint K₁ I₁ ∧ K₁ ∪ I₁ = c₁.supp ∧ K₁.Nonempty ∧ I₁.Nonempty ∧
    G.IsClique K₁ ∧ G.IsIndepSet I₁ ∧
    ∀ x ∈ c₁.supp, ∀ y ∈ c₂.supp, G.Adj x y ↔ x ∈ K₁

private lemma splitPartition_unique_on_activeComp {V : Type u} [Finite V] {G : SimpleGraph V}
    {c : G.alternatingFourGraph.ConnectedComponent} (hc : IsActiveComp G c)
    {K₁ I₁ K₂ I₂ : Set V}
    (hd₁ : Disjoint K₁ I₁) (hu₁ : K₁ ∪ I₁ = c.supp) (hcl₁ : G.IsClique K₁) (hi₁ : G.IsIndepSet I₁)
    (hd₂ : Disjoint K₂ I₂) (hu₂ : K₂ ∪ I₂ = c.supp) (hcl₂ : G.IsClique K₂) (hi₂ : G.IsIndepSet I₂) :
    K₁ = K₂ ∧ I₁ = I₂ := by
  let K₁' : Set ↥c.supp := {x | x.1 ∈ K₁}
  let I₁' : Set ↥c.supp := {x | x.1 ∈ I₁}
  let K₂' : Set ↥c.supp := {x | x.1 ∈ K₂}
  let I₂' : Set ↥c.supp := {x | x.1 ∈ I₂}
  have hp₁ : (G.induce c.supp).IsSplitPartition K₁' I₁' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro x hx1 hx2; exact Set.disjoint_left.mp hd₁ hx1 hx2
    · ext ⟨x, hx⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, K₁', I₁']
      exact (Set.mem_union _ _ _).mp (hu₁.symm ▸ hx)
    · intro x hx y hy hne; exact hcl₁ hx hy (fun heq ↦ hne (Subtype.ext heq))
    · intro x hx y hy hne; exact hi₁ hx hy (fun heq ↦ hne (Subtype.ext heq))
  have hp₂ : (G.induce c.supp).IsSplitPartition K₂' I₂' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro x hx1 hx2; exact Set.disjoint_left.mp hd₂ hx1 hx2
    · ext ⟨x, hx⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, K₂', I₂']
      exact (Set.mem_union _ _ _).mp (hu₂.symm ▸ hx)
    · intro x hx y hy hne; exact hcl₂ hx hy (fun heq ↦ hne (Subtype.ext heq))
    · intro x hx y hy hne; exact hi₂ hx hy (fun heq ↦ hne (Subtype.ext heq))
  have hsp : (G.induce c.supp).IsSplit := ⟨K₁', I₁', hp₁⟩
  have hbal : (G.induce c.supp).IsSplitBalanced :=
    hsp.isSplitBalanced_of_isActiveGraph (isActiveGraph_induce_of_isActiveComp hc)
  obtain ⟨p, -, huniq⟩ := (hsp.isSplitBalanced_iff_existsUnique_isSplitPartition).mp hbal
  have heq : (K₁', I₁') = (K₂', I₂') := (huniq (K₁', I₁') hp₁).trans (huniq (K₂', I₂') hp₂).symm
  have hK' : K₁' = K₂' := congrArg Prod.fst heq
  have hI' : I₁' = I₂' := congrArg Prod.snd heq
  constructor
  · ext x
    by_cases hx : x ∈ c.supp
    · exact Set.ext_iff.mp hK' ⟨x, hx⟩
    · exact ⟨fun h ↦ absurd (hu₁ ▸ Or.inl h) hx, fun h ↦ absurd (hu₂ ▸ Or.inl h) hx⟩
  · ext x
    by_cases hx : x ∈ c.supp
    · exact Set.ext_iff.mp hI' ⟨x, hx⟩
    · exact ⟨fun h ↦ absurd (hu₁ ▸ Or.inr h) hx, fun h ↦ absurd (hu₂ ▸ Or.inr h) hx⟩

private lemma exists_nonadj_in_indep_of_activeComp {V : Type u} {G : SimpleGraph V}
    {c : G.alternatingFourGraph.ConnectedComponent} (hc : IsActiveComp G c)
    {K I : Set V} (hu : K ∪ I = c.supp) (hcl : G.IsClique K)
    {a : V} (haK : a ∈ K) : ∃ b ∈ I, ¬ G.Adj a b := by
  by_contra hall
  push Not at hall
  have ha_supp : a ∈ c.supp := hu ▸ Or.inl haK
  have huniv : (G.induce c.supp).IsUniversalVertex ⟨a, ha_supp⟩ := by
    rintro ⟨w, hw⟩ hne
    rcases (Set.mem_union _ _ _).mp (hu.symm ▸ hw) with hwK | hwI
    · exact hcl haK hwK (fun heq ↦ hne (Subtype.ext heq.symm))
    · exact hall w hwI
  exact huniv.not_isActiveVertex (isActiveGraph_induce_of_isActiveComp hc ⟨a, ha_supp⟩)

private lemma exists_nonadj_in_clique_of_activeComp {V : Type u} {G : SimpleGraph V}
    {c : G.alternatingFourGraph.ConnectedComponent} (hc : IsActiveComp G c)
    {K I : Set V} (hd : Disjoint K I) (hu : K ∪ I = c.supp)
    (hcl : G.IsClique K) (hi : G.IsIndepSet I)
    {b : V} (hbI : b ∈ I) : ∃ a ∈ K, ¬ G.Adj b a := by
  by_contra hall
  push Not at hall
  have hb_supp : b ∈ c.supp := hu ▸ Or.inr hbI
  let K' : Set ↥c.supp := {x | x.1 ∈ K}
  let I' : Set ↥c.supp := {x | x.1 ∈ I}
  have hp₁ : (G.induce c.supp).IsSplitPartition K' I' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro x hx1 hx2; exact Set.disjoint_left.mp hd hx1 hx2
    · ext ⟨x, hx⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, K', I']
      exact (Set.mem_union _ _ _).mp (hu.symm ▸ hx)
    · intro x hx y hy hne; exact hcl hx hy (fun heq ↦ hne (Subtype.ext heq))
    · intro x hx y hy hne; exact hi hx hy (fun heq ↦ hne (Subtype.ext heq))
  let K₂ : Set ↥c.supp := insert ⟨b, hb_supp⟩ K'
  let I₂ : Set ↥c.supp := I' \ {⟨b, hb_supp⟩}
  have hp₂ : (G.induce c.supp).IsSplitPartition K₂ I₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro x (rfl | hxK) ⟨hxI, hne⟩
      · exact hne rfl
      · exact Set.disjoint_left.mp hd hxK hxI
    · ext ⟨x, hx⟩
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_univ, iff_true, K₂, I₂, K', I']
      by_cases hxb : x = b
      · exact Or.inl (Or.inl (Subtype.ext hxb))
      · rcases (Set.mem_union _ _ _).mp (hu.symm ▸ hx) with hxK | hxI
        · exact Or.inl (Or.inr hxK)
        · exact Or.inr ⟨hxI, fun h ↦ hxb (congrArg Subtype.val h)⟩
    · rintro x (rfl | hxK) y (rfl | hyK) hne
      · exact absurd rfl hne
      · exact hall y.1 hyK
      · exact (hall x.1 hxK).symm
      · exact hcl hxK hyK (fun heq ↦ hne (Subtype.ext heq))
    · intro x hx y hy hne
      exact hi hx.1 hy.1 (fun heq ↦ hne (Subtype.ext heq))
  have hswing : (⟨b, hb_supp⟩ : ↥c.supp) ∈ (G.induce c.supp).swingVertices :=
    ⟨K₂, I₂, K', I', hp₂, hp₁, Set.mem_insert _ _, hbI⟩
  exact IsSplitPartition.not_isActiveVertex_of_mem_swingVertices hswing
    (isActiveGraph_induce_of_isActiveComp hc ⟨b, hb_supp⟩)

private lemma exists_adj_in_activeComp {V : Type u} {G : SimpleGraph V}
    {c : G.alternatingFourGraph.ConnectedComponent} (hc : IsActiveComp G c)
    {y : V} (hy : y ∈ c.supp) : ∃ y' ∈ c.supp, G.Adj y y' := by
  by_contra hall
  push Not at hall
  have hiso : (G.induce c.supp).neighborSet ⟨y, hy⟩ = ∅ := by
    ext ⟨z, hz⟩
    simp only [mem_neighborSet, induce_adj, Set.mem_empty_iff_false, iff_false]
    exact hall z hz
  exact not_isActiveVertex_of_neighborSet_eq_empty hiso
    (isActiveGraph_induce_of_isActiveComp hc ⟨y, hy⟩)

private lemma not_complete_and_splitAttached {V : Type u} [Finite V] {G : SimpleGraph V}
    {c₁ c₂ : G.alternatingFourGraph.ConnectedComponent} (hne : c₁ ≠ c₂)
    {y₀ y₁ : V} (hy₀ : y₀ ∈ c₂.supp) (hy₁ : y₁ ∈ c₂.supp)
    (hA : (G.neighborSet y₀ ∩ c₁.supp).Nonempty)
    (hB : (c₁.supp \ G.neighborSet y₀).Nonempty)
    (hcomp : ∀ x ∈ c₁.supp, G.Adj y₁ x) : False := by
  have hy₀_not : y₀ ∉ c₁.supp := fun h ↦ hne (h.symm.trans hy₀)
  obtain ⟨hcl₁, hi₁⟩ := isClique_and_isIndepSet_of_splitAttached_connectedComponent c₁ hy₀_not hA hB
  set K₁ : Set V := G.neighborSet y₀ ∩ c₁.supp
  set I₁ : Set V := c₁.supp \ G.neighborSet y₀
  have hd₁ : Disjoint K₁ I₁ := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact hx2.2 hx1.1
  have hu₁ : K₁ ∪ I₁ = c₁.supp := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, K₁, I₁]; tauto
  have ⟨a, haK₁⟩ := hA
  have ⟨b, hbI₁⟩ := hB
  have hc₁_act : IsActiveComp G c₁ :=
    isActiveComp_of_nontrivial_supp haK₁.2 hbI₁.1 (fun heq ↦ hbI₁.2 (heq ▸ haK₁.1))
  have hy₀₁_ne : y₀ ≠ y₁ := fun heq ↦ hbI₁.2 (heq ▸ hcomp b hbI₁.1)
  have hc₂_act : IsActiveComp G c₂ := isActiveComp_of_nontrivial_supp hy₀ hy₁ hy₀₁_ne
  have hb_not : b ∉ c₂.supp := fun h ↦ hne (hbI₁.1.symm.trans h)
  have hbA : (G.neighborSet b ∩ c₂.supp).Nonempty := ⟨y₁, (hcomp b hbI₁.1).symm, hy₁⟩
  have hbB : (c₂.supp \ G.neighborSet b).Nonempty := ⟨y₀, hy₀, fun h ↦ hbI₁.2 h.symm⟩
  obtain ⟨hcl₂, hi₂⟩ :=
    isClique_and_isIndepSet_of_splitAttached_connectedComponent c₂ hb_not hbA hbB
  set K₂ : Set V := G.neighborSet b ∩ c₂.supp
  set I₂ : Set V := c₂.supp \ G.neighborSet b
  have hd₂ : Disjoint K₂ I₂ := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact hx2.2 hx1.1
  have hu₂ : K₂ ∪ I₂ = c₂.supp := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, K₂, I₂]; tauto
  have hy₀I₂ : y₀ ∈ I₂ := ⟨hy₀, fun h ↦ hbI₁.2 h.symm⟩
  have ha_comp_c₂ : ∀ y ∈ c₂.supp, G.Adj a y := by
    intro y hy
    by_contra hnadj
    have ha_not : a ∉ c₂.supp := fun h ↦ hne (haK₁.2.symm.trans h)
    have haA : (G.neighborSet a ∩ c₂.supp).Nonempty := ⟨y₀, haK₁.1.symm, hy₀⟩
    have haB : (c₂.supp \ G.neighborSet a).Nonempty := ⟨y, hy, hnadj⟩
    obtain ⟨hcl₂', hi₂'⟩ :=
      isClique_and_isIndepSet_of_splitAttached_connectedComponent c₂ ha_not haA haB
    have hK_eq := (splitPartition_unique_on_activeComp hc₂_act hd₂ hu₂ hcl₂ hi₂
      (by rw [Set.disjoint_left]; intro z hz1 hz2; exact hz2.2 hz1.1)
      (by ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto)
      hcl₂' hi₂').1
    have hy₀K₂ : y₀ ∈ K₂ := hK_eq.symm ▸ ⟨haK₁.1.symm, hy₀⟩
    exact Set.disjoint_left.mp hd₂ hy₀K₂ hy₀I₂
  obtain ⟨b', hb'I₁, hab'⟩ := exists_nonadj_in_indep_of_activeComp hc₁_act hu₁ hcl₁ haK₁
  have hb'_not : b' ∉ c₂.supp := fun h ↦ hne (hb'I₁.1.symm.trans h)
  have hb'A : (G.neighborSet b' ∩ c₂.supp).Nonempty := ⟨y₁, (hcomp b' hb'I₁.1).symm, hy₁⟩
  have hb'B : (c₂.supp \ G.neighborSet b').Nonempty := ⟨y₀, hy₀, fun h ↦ hb'I₁.2 h.symm⟩
  obtain ⟨hcl₂'', hi₂''⟩ :=
    isClique_and_isIndepSet_of_splitAttached_connectedComponent c₂ hb'_not hb'A hb'B
  have hK₂_eq := (splitPartition_unique_on_activeComp hc₂_act hd₂ hu₂ hcl₂ hi₂
    (by rw [Set.disjoint_left]; intro z hz1 hz2; exact hz2.2 hz1.1)
    (by ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto)
    hcl₂'' hi₂'').1
  obtain ⟨y₂, hy₂K₂, hy₀y₂⟩ := exists_nonadj_in_clique_of_activeComp hc₂_act hd₂ hu₂ hcl₂ hi₂ hy₀I₂
  have hb'y₂ : G.Adj b' y₂ := (hK₂_eq ▸ hy₂K₂).1
  have ha_ne_y₀ : a ≠ y₀ := fun heq ↦ hne (haK₁.2.symm.trans (heq ▸ hy₀))
  have ha_ne_b' : a ≠ b' := fun heq ↦ Set.disjoint_left.mp hd₁ haK₁ (heq ▸ hb'I₁)
  have ha_ne_y₂ : a ≠ y₂ := fun heq ↦ hne (haK₁.2.symm.trans (heq ▸ hy₂K₂.2))
  have hy₀_ne_b' : y₀ ≠ b' := fun heq ↦ hne (hb'I₁.1.symm.trans (heq ▸ hy₀))
  have hy₀_ne_y₂ : y₀ ≠ y₂ := fun heq ↦ Set.disjoint_left.mp hd₂ hy₂K₂ (heq ▸ hy₀I₂)
  have hb'_ne_y₂ : b' ≠ y₂ := fun heq ↦ hne (hb'I₁.1.symm.trans (heq ▸ hy₂K₂.2))
  have hq : G.IsTwoSwitchQuad a y₀ b' y₂ := by
    refine ⟨?_, ha_comp_c₂ y₀ hy₀, hb'y₂, hab', hy₀y₂⟩
    simp [ha_ne_y₀, ha_ne_b', ha_ne_y₂, hy₀_ne_b', hy₀_ne_y₂, hb'_ne_y₂]
  have hadj4 : G.alternatingFourGraph.Adj a y₀ :=
    alternatingFourGraph_adj.mpr ⟨ha_ne_y₀, a, y₀, b', y₂, hq, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  exact hne (haK₁.2.symm.trans ((ConnectedComponent.sound hadj4.reachable).trans hy₀))

private lemma compPrecedes_of_splitAttached {V : Type u} [Finite V] {G : SimpleGraph V}
    {c₁ c₂ : G.alternatingFourGraph.ConnectedComponent} (hne : c₁ ≠ c₂)
    {y₀ : V} (hy₀ : y₀ ∈ c₂.supp)
    (hA : (G.neighborSet y₀ ∩ c₁.supp).Nonempty)
    (hB : (c₁.supp \ G.neighborSet y₀).Nonempty) : CompPrecedes G c₁ c₂ := by
  have hy₀_not : y₀ ∉ c₁.supp := fun h ↦ hne (h.symm.trans hy₀)
  obtain ⟨hcl₁, hi₁⟩ := isClique_and_isIndepSet_of_splitAttached_connectedComponent c₁ hy₀_not hA hB
  set K₁ : Set V := G.neighborSet y₀ ∩ c₁.supp
  set I₁ : Set V := c₁.supp \ G.neighborSet y₀
  have hd₁ : Disjoint K₁ I₁ := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact hx2.2 hx1.1
  have hu₁ : K₁ ∪ I₁ = c₁.supp := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, K₁, I₁]; tauto
  have ⟨a, haK₁⟩ := hA
  have ⟨b, hbI₁⟩ := hB
  have hc₁_act : IsActiveComp G c₁ :=
    isActiveComp_of_nontrivial_supp haK₁.2 hbI₁.1 (fun heq ↦ hbI₁.2 (heq ▸ haK₁.1))
  refine ⟨hne, K₁, I₁, hd₁, hu₁, hA, hB, hcl₁, hi₁, fun x hx y hy ↦ ?_⟩
  have hy_not : y ∉ c₁.supp := fun h ↦ hne (h.symm.trans hy)
  have hyA : (G.neighborSet y ∩ c₁.supp).Nonempty := by
    by_contra hAe
    rw [Set.not_nonempty_iff_eq_empty] at hAe
    have hanti : ∀ z ∈ c₁.supp, ¬ G.Adj y z := fun z hz hadj ↦
      Set.notMem_empty z (hAe ▸ ⟨hadj, hz⟩)
    obtain ⟨w₁, hw₁⟩ := c₁.nonempty_supp
    obtain ⟨w₂, hw₂⟩ := c₂.nonempty_supp
    let c₁' : Gᶜ.alternatingFourGraph.ConnectedComponent :=
      Gᶜ.alternatingFourGraph.connectedComponentMk w₁
    let c₂' : Gᶜ.alternatingFourGraph.ConnectedComponent :=
      Gᶜ.alternatingFourGraph.connectedComponentMk w₂
    have hsupp₁ : c₁'.supp = c₁.supp := by
      ext z
      simp only [ConnectedComponent.mem_supp_iff, c₁']
      have hreach : Gᶜ.alternatingFourGraph.Reachable z w₁ ↔
          G.alternatingFourGraph.Reachable z w₁ := by
        rw [alternatingFourGraph_compl]
      constructor
      · intro hz
        exact (ConnectedComponent.sound (hreach.mp (ConnectedComponent.exact hz))).trans hw₁
      · intro hz
        exact ConnectedComponent.sound (hreach.mpr (ConnectedComponent.exact (hz.trans hw₁.symm)))
    have hsupp₂ : c₂'.supp = c₂.supp := by
      ext z
      simp only [ConnectedComponent.mem_supp_iff, c₂']
      have hreach : Gᶜ.alternatingFourGraph.Reachable z w₂ ↔
          G.alternatingFourGraph.Reachable z w₂ := by
        rw [alternatingFourGraph_compl]
      constructor
      · intro hz
        exact (ConnectedComponent.sound (hreach.mp (ConnectedComponent.exact hz))).trans hw₂
      · intro hz
        exact ConnectedComponent.sound (hreach.mpr (ConnectedComponent.exact (hz.trans hw₂.symm)))
    have hne' : c₁' ≠ c₂' := fun h ↦ by
      have hmem : w₁ ∈ c₂.supp := hsupp₂ ▸ (h ▸ (show w₁ ∈ c₁'.supp from rfl))
      exact hne (hw₁.symm.trans hmem)
    refine not_complete_and_splitAttached (c₁ := c₁') (c₂ := c₂') hne'
      (hsupp₂.symm ▸ hy₀) (hsupp₂.symm ▸ hy) ?_ ?_ ?_
    · exact ⟨b, ⟨fun heq ↦ hy₀_not (heq ▸ hbI₁.1), hbI₁.2⟩, hsupp₁.symm ▸ hbI₁.1⟩
    · exact ⟨a, hsupp₁.symm ▸ haK₁.2, fun h ↦ h.2 haK₁.1⟩
    · intro z hz
      rw [hsupp₁] at hz
      exact ⟨fun heq ↦ hy_not (heq ▸ hz), hanti z hz⟩
  have hyB : (c₁.supp \ G.neighborSet y).Nonempty := by
    by_contra hBe
    rw [Set.not_nonempty_iff_eq_empty] at hBe
    have hcomp : ∀ z ∈ c₁.supp, G.Adj y z := by
      intro z hz
      by_contra hnadj
      exact Set.notMem_empty z (hBe ▸ ⟨hz, hnadj⟩)
    exact not_complete_and_splitAttached hne hy₀ hy hA hB hcomp
  obtain ⟨hcl₁', hi₁'⟩ :=
    isClique_and_isIndepSet_of_splitAttached_connectedComponent c₁ hy_not hyA hyB
  have hK_eq := (splitPartition_unique_on_activeComp hc₁_act hd₁ hu₁ hcl₁ hi₁
    (by rw [Set.disjoint_left]; intro z hz1 hz2; exact hz2.2 hz1.1)
    (by ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto)
    hcl₁' hi₁').1
  constructor
  · intro hxy
    exact hK_eq.symm ▸ ⟨hxy.symm, hx⟩
  · intro hxK₁
    exact (hK_eq ▸ hxK₁).1.symm

private lemma compPrecedes_or_of_activeComps {V : Type u} [Finite V] {G : SimpleGraph V}
    {c₁ c₂ : G.alternatingFourGraph.ConnectedComponent} (hne : c₁ ≠ c₂)
    (hc₁ : IsActiveComp G c₁) (hc₂ : IsActiveComp G c₂) :
    CompPrecedes G c₁ c₂ ∨ CompPrecedes G c₂ c₁ := by
  have hnot_anti : ¬ ∀ x ∈ c₁.supp, ∀ y ∈ c₂.supp, ¬ G.Adj x y := by
    intro hanti
    have ⟨u₁, hu₁, _⟩ := hc₁
    obtain ⟨v₁, hv₁, hadj₁⟩ := exists_adj_in_activeComp hc₁ hu₁
    have ⟨u₂, hu₂, _⟩ := hc₂
    obtain ⟨v₂, hv₂, hadj₂⟩ := exists_adj_in_activeComp hc₂ hu₂
    have hq : G.IsTwoSwitchQuad u₁ v₁ u₂ v₂ := by
      have h12 : u₁ ≠ u₂ := fun h ↦ hne (hu₁.symm.trans (h ▸ hu₂))
      have h13 : u₁ ≠ v₂ := fun h ↦ hne (hu₁.symm.trans (h ▸ hv₂))
      have h22 : v₁ ≠ u₂ := fun h ↦ hne (hv₁.symm.trans (h ▸ hu₂))
      have h23 : v₁ ≠ v₂ := fun h ↦ hne (hv₁.symm.trans (h ▸ hv₂))
      refine ⟨?_, hadj₁, hadj₂, hanti u₁ hu₁ u₂ hu₂, hanti v₁ hv₁ v₂ hv₂⟩
      simp [hadj₁.ne, h12, h13, h22, h23, hadj₂.ne]
    have hadj4 : G.alternatingFourGraph.Adj u₁ u₂ :=
      alternatingFourGraph_adj.mpr ⟨fun h ↦ hne (hu₁.symm.trans (h ▸ hu₂)), u₁, v₁, u₂, v₂, hq,
        Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    exact hne (hu₁.symm.trans ((ConnectedComponent.sound hadj4.reachable).trans hu₂))
  have hnot_comp : ¬ ∀ x ∈ c₁.supp, ∀ y ∈ c₂.supp, G.Adj x y := by
    intro hcomp
    have ⟨u₁, hu₁, _⟩ := hc₁
    have hact₁ : Gᶜ.IsActiveVertex u₁ := by
      rw [isActiveVertex_iff_exists_alternatingFourGraph_adj, alternatingFourGraph_compl]
      exact isActiveVertex_iff_exists_alternatingFourGraph_adj.mp
        (isActiveVertex_of_isActiveComp hc₁ hu₁)
    obtain ⟨a₁, b₁, x₁, y₁, hq₁, hu₁'⟩ := isActiveVertex_iff.mp hact₁
    have hmem₁ : ∀ z, (z = a₁ ∨ z = b₁ ∨ z = x₁ ∨ z = y₁) → z ∈ c₁.supp := by
      intro z hz
      by_cases hzu : z = u₁
      · exact hzu ▸ hu₁
      · have hadj4 : G.alternatingFourGraph.Adj u₁ z := by
          rw [← alternatingFourGraph_compl]
          exact alternatingFourGraph_adj.mpr ⟨Ne.symm hzu, a₁, b₁, x₁, y₁, hq₁, hu₁', hz⟩
        exact (ConnectedComponent.sound hadj4.reachable).symm.trans hu₁
    have ha₁ : a₁ ∈ c₁.supp := hmem₁ a₁ (Or.inl rfl)
    have hb₁ : b₁ ∈ c₁.supp := hmem₁ b₁ (Or.inr (Or.inl rfl))
    have ⟨u₂, hu₂, _⟩ := hc₂
    have hact₂ : Gᶜ.IsActiveVertex u₂ := by
      rw [isActiveVertex_iff_exists_alternatingFourGraph_adj, alternatingFourGraph_compl]
      exact isActiveVertex_iff_exists_alternatingFourGraph_adj.mp
        (isActiveVertex_of_isActiveComp hc₂ hu₂)
    obtain ⟨a₂, b₂, x₂, y₂, hq₂, hu₂'⟩ := isActiveVertex_iff.mp hact₂
    have hmem₂ : ∀ z, (z = a₂ ∨ z = b₂ ∨ z = x₂ ∨ z = y₂) → z ∈ c₂.supp := by
      intro z hz
      by_cases hzu : z = u₂
      · exact hzu ▸ hu₂
      · have hadj4 : G.alternatingFourGraph.Adj u₂ z := by
          rw [← alternatingFourGraph_compl]
          exact alternatingFourGraph_adj.mpr ⟨Ne.symm hzu, a₂, b₂, x₂, y₂, hq₂, hu₂', hz⟩
        exact (ConnectedComponent.sound hadj4.reachable).symm.trans hu₂
    have ha₂ : a₂ ∈ c₂.supp := hmem₂ a₂ (Or.inl rfl)
    have hb₂ : b₂ ∈ c₂.supp := hmem₂ b₂ (Or.inr (Or.inl rfl))
    have hq : Gᶜ.IsTwoSwitchQuad a₁ b₁ a₂ b₂ := by
      have h12 : a₁ ≠ a₂ := fun h ↦ hne (ha₁.symm.trans (h ▸ ha₂))
      have h13 : a₁ ≠ b₂ := fun h ↦ hne (ha₁.symm.trans (h ▸ hb₂))
      have h22 : b₁ ≠ a₂ := fun h ↦ hne (hb₁.symm.trans (h ▸ ha₂))
      have h23 : b₁ ≠ b₂ := fun h ↦ hne (hb₁.symm.trans (h ▸ hb₂))
      refine ⟨?_, hq₁.adj_ab, hq₂.adj_ab,
        fun h ↦ h.2 (hcomp a₁ ha₁ a₂ ha₂), fun h ↦ h.2 (hcomp b₁ hb₁ b₂ hb₂)⟩
      simp [hq₁.ne_ab, h12, h13, h22, h23, hq₂.ne_ab]
    have hadj4 : G.alternatingFourGraph.Adj a₁ a₂ := by
      rw [← alternatingFourGraph_compl]
      exact alternatingFourGraph_adj.mpr ⟨fun h ↦ hne (ha₁.symm.trans (h ▸ ha₂)), a₁, b₁, a₂, b₂,
        hq, Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    exact hne (ha₁.symm.trans ((ConnectedComponent.sound hadj4.reachable).trans ha₂))
  push Not at hnot_anti hnot_comp
  obtain ⟨x₁, hx₁, y₁, hy₁, hadj₁⟩ := hnot_anti
  obtain ⟨x₂, hx₂, y₂, hy₂, hnadj₂⟩ := hnot_comp
  by_cases h12 : G.Adj x₁ y₂
  · exact Or.inl (compPrecedes_of_splitAttached hne hy₂
      ⟨x₁, h12.symm, hx₁⟩ ⟨x₂, hx₂, fun h ↦ hnadj₂ h.symm⟩)
  · exact Or.inr (compPrecedes_of_splitAttached hne.symm hx₁
      ⟨y₁, hadj₁, hy₁⟩ ⟨y₂, hy₂, h12⟩)

private lemma compPrecedes_asymm {V : Type u} {G : SimpleGraph V}
    {c₁ c₂ : G.alternatingFourGraph.ConnectedComponent}
    (h12 : CompPrecedes G c₁ c₂) (h21 : CompPrecedes G c₂ c₁) : False := by
  obtain ⟨_, K₁, I₁, hd₁, hu₁, ⟨k₁, hk₁⟩, ⟨i₁, hi₁⟩, _, _, hadj12⟩ := h12
  obtain ⟨_, K₂, I₂, hd₂, hu₂, ⟨k₂, hk₂⟩, ⟨i₂, hi₂⟩, _, _, hadj21⟩ := h21
  have h1 : G.Adj k₁ i₂ := (hadj12 k₁ (hu₁ ▸ Or.inl hk₁) i₂ (hu₂ ▸ Or.inr hi₂)).mpr hk₁
  have h2 : ¬ G.Adj i₂ k₁ := fun h ↦
    Set.disjoint_left.mp hd₂ ((hadj21 i₂ (hu₂ ▸ Or.inr hi₂) k₁ (hu₁ ▸ Or.inl hk₁)).mp h) hi₂
  exact h2 h1.symm

private lemma compPrecedes_trans {V : Type u} [Finite V] {G : SimpleGraph V}
    {c₁ c₂ c₃ : G.alternatingFourGraph.ConnectedComponent}
    (hc₁ : IsActiveComp G c₁) (hc₂ : IsActiveComp G c₂) (hc₃ : IsActiveComp G c₃)
    (h12 : CompPrecedes G c₁ c₂) (h23 : CompPrecedes G c₂ c₃) : CompPrecedes G c₁ c₃ := by
  have hne13 : c₁ ≠ c₃ := fun heq ↦ compPrecedes_asymm h12 (heq ▸ h23)
  rcases compPrecedes_or_of_activeComps hne13 hc₁ hc₃ with h13 | h31
  · exact h13
  · exfalso
    obtain ⟨hne12, K₁, I₁, _, hu₁, ⟨k₁, hk₁⟩, _, _, _, hadj12⟩ := h12
    obtain ⟨hne23, K₂, I₂, hd₂, hu₂, _, ⟨i₂, hi₂⟩, hcl₂, hi₂_set, hadj23⟩ := h23
    obtain ⟨hne31, K₃, I₃, hd₃, hu₃, _, ⟨i₃, hi₃⟩, _, _, hadj31⟩ := h31
    obtain ⟨k₂, hk₂, hi₂k₂⟩ := exists_nonadj_in_clique_of_activeComp hc₂ hd₂ hu₂ hcl₂ hi₂_set hi₂
    have hk₁_s : k₁ ∈ c₁.supp := hu₁ ▸ Or.inl hk₁
    have hi₂_s : i₂ ∈ c₂.supp := hu₂ ▸ Or.inr hi₂
    have hk₂_s : k₂ ∈ c₂.supp := hu₂ ▸ Or.inl hk₂
    have hi₃_s : i₃ ∈ c₃.supp := hu₃ ▸ Or.inr hi₃
    have hq : G.IsTwoSwitchQuad k₁ i₂ i₃ k₂ := by
      have h1 : k₁ ≠ i₂ := fun h ↦ hne12 (hk₁_s.symm.trans (h ▸ hi₂_s))
      have h2 : k₁ ≠ i₃ := fun h ↦ hne13 (hk₁_s.symm.trans (h ▸ hi₃_s))
      have h3 : k₁ ≠ k₂ := fun h ↦ hne12 (hk₁_s.symm.trans (h ▸ hk₂_s))
      have h4 : i₂ ≠ i₃ := fun h ↦ hne23 (hi₂_s.symm.trans (h ▸ hi₃_s))
      have h5 : i₂ ≠ k₂ := fun h ↦ Set.disjoint_left.mp hd₂ (h ▸ hk₂) hi₂
      have h6 : i₃ ≠ k₂ := fun h ↦ hne23 (hk₂_s.symm.trans (h ▸ hi₃_s))
      refine ⟨?_, (hadj12 k₁ hk₁_s i₂ hi₂_s).mpr hk₁,
        ((hadj23 k₂ hk₂_s i₃ hi₃_s).mpr hk₂).symm, ?_, hi₂k₂⟩
      · simp [h1, h2, h3, h4, h5, h6]
      · intro hadj
        exact Set.disjoint_left.mp hd₃ ((hadj31 i₃ hi₃_s k₁ hk₁_s).mp hadj.symm) hi₃
    have hadj4 : G.alternatingFourGraph.Adj k₁ i₂ :=
      alternatingFourGraph_adj.mpr ⟨fun h ↦ hne12 (hk₁_s.symm.trans (h ▸ hi₂_s)), k₁, i₂, i₃, k₂,
        hq, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    exact hne12 (hk₁_s.symm.trans ((ConnectedComponent.sound hadj4.reachable).trans hi₂_s))

private lemma exists_min_activeComp {V : Type u} [Finite V] {G : SimpleGraph V}
    (hex : ∃ c, IsActiveComp G c) :
    ∃ c₀, IsActiveComp G c₀ ∧ ∀ c, IsActiveComp G c → c ≠ c₀ → CompPrecedes G c₀ c := by
  have : Fintype G.alternatingFourGraph.ConnectedComponent := Fintype.ofFinite _
  classical
  let S : Finset G.alternatingFourGraph.ConnectedComponent :=
    Finset.univ.filter (IsActiveComp G)
  have hS_ne : S.Nonempty := by
    obtain ⟨c, hc⟩ := hex
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  have haux : ∀ (T : Finset G.alternatingFourGraph.ConnectedComponent),
      T.Nonempty → (∀ c ∈ T, IsActiveComp G c) →
      ∃ c₀ ∈ T, ∀ c ∈ T, c ≠ c₀ → CompPrecedes G c₀ c := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert a T' ha ih =>
      intro _ hact
      by_cases hT' : T'.Nonempty
      · obtain ⟨c₀, hc₀T', hmin⟩ := ih hT' fun c hc ↦ hact c (Finset.mem_insert_of_mem hc)
        have hne : a ≠ c₀ := fun heq ↦ ha (heq ▸ hc₀T')
        have ha_act : IsActiveComp G a := hact a (Finset.mem_insert_self a T')
        have hc₀_act : IsActiveComp G c₀ := hact c₀ (Finset.mem_insert_of_mem hc₀T')
        rcases compPrecedes_or_of_activeComps hne ha_act hc₀_act with hlt | hgt
        · refine ⟨a, Finset.mem_insert_self a T', fun c hc hca ↦ ?_⟩
          rcases Finset.mem_insert.mp hc with rfl | hcT'
          · exact absurd rfl hca
          · by_cases hcc₀ : c = c₀
            · exact hcc₀ ▸ hlt
            · exact compPrecedes_trans ha_act hc₀_act
                (hact c (Finset.mem_insert_of_mem hcT')) hlt (hmin c hcT' hcc₀)
        · refine ⟨c₀, Finset.mem_insert_of_mem hc₀T', fun c hc hcc₀ ↦ ?_⟩
          rcases Finset.mem_insert.mp hc with rfl | hcT'
          · exact hgt
          · exact hmin c hcT' hcc₀
      · rw [Finset.not_nonempty_iff_eq_empty] at hT'
        subst hT'
        refine ⟨a, Finset.mem_insert_self a ∅, fun c hc hca ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hc
        exact absurd hc hca
  obtain ⟨c₀, hc₀S, hmin⟩ := haux S hS_ne fun c hc ↦ (Finset.mem_filter.mp hc).2
  exact ⟨c₀, (Finset.mem_filter.mp hc₀S).2, fun c hc hne ↦
    hmin c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩) hne⟩

/-- Leftmost split-factor lemma: if `V` is finite and `A_4(G)` is not preconnected, then there
exists a connected component `c` of `A_4(G)` and a split partition `(K, I)` of `G[c.supp]` such
that every external vertex `y ∉ c.supp` is complete to `K` and anticomplete to `I`. -/
theorem exists_leftmost_split_factor_of_not_preconnected_alternatingFourGraph {V : Type u}
    [Finite V] {G : SimpleGraph V} (hnot : ¬ G.alternatingFourGraph.Preconnected) :
    ∃ (c : G.alternatingFourGraph.ConnectedComponent) (K I : Set V),
      Disjoint K I ∧ K ∪ I = c.supp ∧ G.IsClique K ∧ G.IsIndepSet I ∧
      ∀ x ∈ c.supp, ∀ y ∉ c.supp, G.Adj x y ↔ x ∈ K := by
  by_cases huniv : ∃ u, G.IsUniversalVertex u
  · obtain ⟨u, hu⟩ := huniv
    have hsupp := supp_eq_singleton_of_not_isActiveVertex hu.not_isActiveVertex
    refine ⟨G.alternatingFourGraph.connectedComponentMk u, {u}, ∅,
      Set.disjoint_empty _, by rw [Set.union_empty, hsupp], isClique_singleton u,
      (by simp [IsIndepSet]), fun x hx y hy ↦ ?_⟩
    rw [hsupp, Set.mem_singleton_iff] at hx hy
    subst hx
    exact ⟨fun _ ↦ Set.mem_singleton x, fun _ ↦ hu y hy⟩
  · by_cases hiso : ∃ u, G.neighborSet u = ∅
    · obtain ⟨u, hu⟩ := hiso
      have hsupp := supp_eq_singleton_of_not_isActiveVertex
        (not_isActiveVertex_of_neighborSet_eq_empty hu)
      refine ⟨G.alternatingFourGraph.connectedComponentMk u, ∅, {u},
        Set.empty_disjoint _, by rw [Set.empty_union, hsupp], isClique_empty,
        (by simp [IsIndepSet]),
        fun x hx y hy ↦ ?_⟩
      rw [hsupp, Set.mem_singleton_iff] at hx
      subst hx
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hadj ↦ Set.notMem_empty y (hu ▸ hadj)
    · have hneV : Nonempty V := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        exact hnot fun u ↦ isEmptyElim u
      have hex_act : ∃ c, IsActiveComp G c := by
        by_contra hno_act
        have hno_quad : ∀ a b x y, ¬ G.IsTwoSwitchQuad a b x y := fun a b x y hq ↦
          hno_act ⟨G.alternatingFourGraph.connectedComponentMk a, a, rfl,
            a, b, x, y, hq, Or.inl rfl⟩
        rcases exists_isUniversalVertex_or_isolated_of_not_isTwoSwitchQuad hno_quad with h1 | h2
        · exact huniv h1
        · exact hiso h2
      obtain ⟨c₀, hc₀_act, hc₀_min⟩ := exists_min_activeComp hex_act
      have hex_out : ∃ v, v ∉ c₀.supp := by
        by_contra hall
        push Not at hall
        exact hnot fun u v ↦
          ConnectedComponent.exact ((hall u).trans (hall v).symm)
      -- Partition inactive vertices according to their attachment to `c₀`.
      let Ucomp : Set V := {v | ¬ G.IsActiveVertex v ∧ ∀ x ∈ c₀.supp, G.Adj v x}
      let Uanti : Set V := {v | ¬ G.IsActiveVertex v ∧ ∀ x ∈ c₀.supp, ¬ G.Adj v x}
      let Usplit : Set V := {v | ¬ G.IsActiveVertex v ∧
        (G.neighborSet v ∩ c₀.supp).Nonempty ∧ (c₀.supp \ G.neighborSet v).Nonempty}
      -- First prove `Ucomp` is complete to every active component `c`.
      have hUcomp_act : ∀ u ∈ Ucomp, ∀ c, IsActiveComp G c → ∀ y ∈ c.supp, G.Adj u y := by
        intro u hu c hc y hy
        by_cases hcc₀ : c = c₀
        · exact hu.2 y (hcc₀ ▸ hy)
        · by_contra hnadj
          obtain ⟨_, K₀, I₀, hd₀, hu₀, _, ⟨i₀, hi₀⟩, _, _, hadj₀⟩ := hc₀_min c hc hcc₀
          obtain ⟨y', hy', hyy'⟩ := exists_adj_in_activeComp hc hy
          have hi₀_s : i₀ ∈ c₀.supp := hu₀ ▸ Or.inr hi₀
          have hu_not₀ : u ∉ c₀.supp := fun h ↦ hu.1 (isActiveVertex_of_isActiveComp hc₀_act h)
          have hu_notc : u ∉ c.supp := fun h ↦ hu.1 (isActiveVertex_of_isActiveComp hc h)
          have hq : G.IsTwoSwitchQuad u i₀ y y' := by
            have h1 : u ≠ i₀ := fun h ↦ hu_not₀ (h ▸ hi₀_s)
            have h2 : u ≠ y := fun h ↦ hu_notc (h ▸ hy)
            have h3 : u ≠ y' := fun h ↦ hu_notc (h ▸ hy')
            have h4 : i₀ ≠ y := fun h ↦ hcc₀ (hy.symm.trans (h ▸ hi₀_s))
            have h5 : i₀ ≠ y' := fun h ↦ hcc₀ (hy'.symm.trans (h ▸ hi₀_s))
            refine ⟨?_, hu.2 i₀ hi₀_s, hyy', hnadj, fun hadj ↦ ?_⟩
            · simp [h1, h2, h3, h4, h5, hyy'.ne]
            · exact Set.disjoint_left.mp hd₀ ((hadj₀ i₀ hi₀_s y' hy').mp hadj) hi₀
          exact hu.1 ⟨u, i₀, y, y', hq, Or.inl rfl⟩
      -- Similarly, `Uanti` is anticomplete to every active component `c`.
      have hUanti_act : ∀ w ∈ Uanti, ∀ c, IsActiveComp G c → ∀ y ∈ c.supp, ¬ G.Adj w y := by
        intro w hw c hc y hy hadj
        by_cases hcc₀ : c = c₀
        · exact hw.2 y (hcc₀ ▸ hy) hadj
        · obtain ⟨_, K₀, I₀, hd₀, hu₀, ⟨k₀, hk₀⟩, _, _, _, hadj₀⟩ := hc₀_min c hc hcc₀
          -- Pick a non-neighbor `y' ∈ c.supp` of `y` in `G` (since `y` is active in `c`).
          have hy_not_univ : ¬ (G.induce c.supp).IsUniversalVertex ⟨y, hy⟩ := fun h ↦
            h.not_isActiveVertex (isActiveGraph_induce_of_isActiveComp hc ⟨y, hy⟩)
          rw [isUniversalVertex_iff] at hy_not_univ
          push Not at hy_not_univ
          obtain ⟨⟨y', hy'⟩, hy'ne, hyy'⟩ := hy_not_univ
          have hy_ne_y' : y ≠ y' := fun h ↦ hy'ne (Subtype.ext h.symm)
          have hk₀_s : k₀ ∈ c₀.supp := hu₀ ▸ Or.inl hk₀
          have hw_not₀ : w ∉ c₀.supp := fun h ↦ hw.1 (isActiveVertex_of_isActiveComp hc₀_act h)
          have hw_notc : w ∉ c.supp := fun h ↦ hw.1 (isActiveVertex_of_isActiveComp hc h)
          have hq : G.IsTwoSwitchQuad w y k₀ y' := by
            have h1 : w ≠ y := fun h ↦ hw_notc (h ▸ hy)
            have h2 : w ≠ k₀ := fun h ↦ hw_not₀ (h ▸ hk₀_s)
            have h3 : w ≠ y' := fun h ↦ hw_notc (h ▸ hy')
            have h4 : y ≠ k₀ := fun h ↦ hcc₀ (hy.symm.trans (h ▸ hk₀_s))
            have h5 : k₀ ≠ y' := fun h ↦ hcc₀ (hy'.symm.trans (h ▸ hk₀_s))
            refine ⟨?_, hadj, (hadj₀ k₀ hk₀_s y' hy').mpr hk₀, hw.2 k₀ hk₀_s, hyy'⟩
            simp [h1, h2, h3, h4, hy_ne_y', h5]
          exact hw.1 ⟨w, y, k₀, y', hq, Or.inl rfl⟩
      -- Every `u ∈ Ucomp` is adjacent to every `s ∈ Usplit`.
      have hUcomp_split : ∀ u ∈ Ucomp, ∀ s ∈ Usplit, G.Adj u s := by
        intro u hu s hs
        by_contra hnadj
        have hs_not : s ∉ c₀.supp := fun h ↦ hs.1 (isActiveVertex_of_isActiveComp hc₀_act h)
        obtain ⟨hcl₀, hi₀⟩ :=
          isClique_and_isIndepSet_of_splitAttached_connectedComponent c₀ hs_not hs.2.1 hs.2.2
        set K₀ := G.neighborSet s ∩ c₀.supp
        set I₀ := c₀.supp \ G.neighborSet s
        have hu₀ : K₀ ∪ I₀ = c₀.supp := by
          ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, K₀, I₀]; tauto
        obtain ⟨k₀, hk₀⟩ := hs.2.1
        obtain ⟨i₀, hi₀_mem, hk₀i₀⟩ := exists_nonadj_in_indep_of_activeComp hc₀_act hu₀ hcl₀ hk₀
        have hu_not : u ∉ c₀.supp := fun h ↦ hu.1 (isActiveVertex_of_isActiveComp hc₀_act h)
        have hus : u ≠ s := fun heq ↦ hi₀_mem.2 (heq ▸ hu.2 i₀ hi₀_mem.1)
        have hq : G.IsTwoSwitchQuad u i₀ s k₀ := by
          have h1 : u ≠ i₀ := fun h ↦ hu_not (h ▸ hi₀_mem.1)
          have h2 : u ≠ k₀ := fun h ↦ hu_not (h ▸ hk₀.2)
          have h3 : i₀ ≠ s := fun h ↦ hs_not (h ▸ hi₀_mem.1)
          have h4 : i₀ ≠ k₀ := fun h ↦ hi₀_mem.2 (h ▸ hk₀.1)
          have h5 : s ≠ k₀ := fun h ↦ hs_not (h ▸ hk₀.2)
          refine ⟨?_, hu.2 i₀ hi₀_mem.1, hk₀.1, hnadj, fun h ↦ hk₀i₀ h.symm⟩
          simp [h1, hus, h2, h3, h4, h5]
        exact hu.1 ⟨u, i₀, s, k₀, hq, Or.inl rfl⟩
      -- Every `w ∈ Uanti` is non-adjacent to every `s ∈ Usplit`.
      have hUanti_split : ∀ w ∈ Uanti, ∀ s ∈ Usplit, ¬ G.Adj w s := by
        intro w hw s hs hadj
        have hs_not : s ∉ c₀.supp := fun h ↦ hs.1 (isActiveVertex_of_isActiveComp hc₀_act h)
        obtain ⟨hcl₀, hi₀⟩ :=
          isClique_and_isIndepSet_of_splitAttached_connectedComponent c₀ hs_not hs.2.1 hs.2.2
        set K₀ := G.neighborSet s ∩ c₀.supp
        set I₀ := c₀.supp \ G.neighborSet s
        have hd₀ : Disjoint K₀ I₀ := by
          rw [Set.disjoint_left]; intro x hx1 hx2; exact hx2.2 hx1.1
        have hu₀ : K₀ ∪ I₀ = c₀.supp := by
          ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, K₀, I₀]; tauto
        obtain ⟨i₀, hi₀_mem⟩ := hs.2.2
        obtain ⟨k₀, hk₀, hi₀k₀⟩ :=
          exists_nonadj_in_clique_of_activeComp hc₀_act hd₀ hu₀ hcl₀ hi₀ hi₀_mem
        -- Wait: we need an edge `k₀ i₀`? No! `w ~ s`, `k₀ ~ i₀`? Let's get a neighbor `k₀' ∈ K₀`
        -- of `i₀`? Even simpler: `i₀` is active in `c₀`, so `i₀` has a neighbor `k₀' ∈ c₀.supp`,
        -- which must lie in `K₀` since `I₀` is independent!
        obtain ⟨k₀', hk₀'_s, hi₀k₀'⟩ := exists_adj_in_activeComp hc₀_act hi₀_mem.1
        have hk₀' : k₀' ∈ K₀ := by
          rcases (Set.mem_union _ _ _).mp (hu₀.symm ▸ hk₀'_s) with h | h
          · exact h
          · exact absurd hi₀k₀' (hi₀ hi₀_mem h hi₀k₀'.ne)
        have hw_not : w ∉ c₀.supp := fun h ↦ hw.1 (isActiveVertex_of_isActiveComp hc₀_act h)
        have hws : w ≠ s := hadj.ne
        have h1 : w ≠ i₀ := fun h ↦ hw_not (h ▸ hi₀_mem.1)
        have h2 : w ≠ k₀' := fun h ↦ hw_not (h ▸ hk₀'_s)
        have h3 : s ≠ i₀ := fun h ↦ hs_not (h ▸ hi₀_mem.1)
        have h4 : s ≠ k₀' := fun h ↦ hs_not (h ▸ hk₀'_s)
        have hq' : G.IsTwoSwitchQuad w s k₀' i₀ := by
          refine ⟨?_, hadj, hi₀k₀'.symm, hw.2 k₀' hk₀'_s, hi₀_mem.2⟩
          simp [hws, h2, h1, h4, h3, hi₀k₀'.ne.symm]
        exact hw.1 ⟨w, s, k₀', i₀, hq', Or.inl rfl⟩
      -- `Ucomp` is a clique and `Uanti` is an independent set.
      have hUcomp_clique : G.IsClique Ucomp := by
        intro u₁ hu₁ u₂ hu₂ hne
        by_contra hnadj
        have ⟨x₀, hx₀, hx₀_act⟩ := hc₀_act
        obtain ⟨a, b, x, y, hq₀, hx₀'⟩ := isActiveVertex_iff.mp hx₀_act
        have ha : a ∈ c₀.supp := by
          by_cases h : a = x₀
          · exact h ▸ hx₀
          · exact (ConnectedComponent.sound
              (alternatingFourGraph_adj.mpr
                ⟨Ne.symm h, a, b, x, y, hq₀, hx₀', Or.inl rfl⟩).reachable).symm.trans hx₀
        have hx : x ∈ c₀.supp := by
          by_cases h : x = x₀
          · exact h ▸ hx₀
          · exact (ConnectedComponent.sound
              (alternatingFourGraph_adj.mpr
                ⟨Ne.symm h, a, b, x, y, hq₀, hx₀', Or.inr (Or.inr (Or.inl rfl))⟩).reachable
              ).symm.trans hx₀
        have hu₁_not : u₁ ∉ c₀.supp := fun h ↦ hu₁.1 (isActiveVertex_of_isActiveComp hc₀_act h)
        have hu₂_not : u₂ ∉ c₀.supp := fun h ↦ hu₂.1 (isActiveVertex_of_isActiveComp hc₀_act h)
        have h1 : u₁ ≠ a := fun h ↦ hu₁_not (h ▸ ha)
        have h2 : u₁ ≠ x := fun h ↦ hu₁_not (h ▸ hx)
        have h3 : a ≠ u₂ := fun h ↦ hu₂_not (h ▸ ha)
        have h4 : u₂ ≠ x := fun h ↦ hu₂_not (h ▸ hx)
        have hq : G.IsTwoSwitchQuad u₁ a u₂ x := by
          refine ⟨?_, hu₁.2 a ha, hu₂.2 x hx, hnadj, hq₀.not_adj_ax⟩
          simp [h1, hne, h2, h3, hq₀.ne_ax, h4]
        exact hu₁.1 ⟨u₁, a, u₂, x, hq, Or.inl rfl⟩
      have hUanti_indep : G.IsIndepSet Uanti := by
        intro w₁ hw₁ w₂ hw₂ hne hadj
        have ⟨x₀, hx₀, _⟩ := hc₀_act
        obtain ⟨y₀, hy₀, hxy₀⟩ := exists_adj_in_activeComp hc₀_act hx₀
        have hw₁_not : w₁ ∉ c₀.supp := fun h ↦ hw₁.1 (isActiveVertex_of_isActiveComp hc₀_act h)
        have hw₂_not : w₂ ∉ c₀.supp := fun h ↦ hw₂.1 (isActiveVertex_of_isActiveComp hc₀_act h)
        have h1 : w₁ ≠ x₀ := fun h ↦ hw₁_not (h ▸ hx₀)
        have h2 : w₁ ≠ y₀ := fun h ↦ hw₁_not (h ▸ hy₀)
        have h3 : w₂ ≠ x₀ := fun h ↦ hw₂_not (h ▸ hx₀)
        have h4 : w₂ ≠ y₀ := fun h ↦ hw₂_not (h ▸ hy₀)
        have hq : G.IsTwoSwitchQuad w₁ w₂ x₀ y₀ := by
          refine ⟨?_, hadj, hxy₀, hw₁.2 x₀ hx₀, hw₂.2 y₀ hy₀⟩
          simp [hne, h1, h2, h3, h4, hxy₀.ne]
        exact hw₁.1 ⟨w₁, w₂, x₀, y₀, hq, Or.inl rfl⟩
      -- Show `U' := Ucomp ∪ Uanti` must be empty.
      let U' : Set V := Ucomp ∪ Uanti
      have hU'_empty : U' = ∅ := by
        by_contra hne_U'
        have hU'_ne : U'.Nonempty := Set.nonempty_iff_ne_empty.mpr hne_U'
        have : Nonempty ↥U' := hU'_ne.to_subtype
        have hno_quad' : ∀ a b x y : ↥U', ¬ (G.induce U').IsTwoSwitchQuad a b x y := by
          intro a b x y hq
          have ha_inact : ¬ G.IsActiveVertex a.1 := by
            rcases a.2 with h | h <;> exact h.1
          refine ha_inact ⟨a.1, b.1, x.1, y.1, ⟨?_, hq.adj_ab, hq.adj_xy,
            hq.not_adj_ax, hq.not_adj_by⟩, Or.inl rfl⟩
          simp [Subtype.ext_iff.not.mp hq.ne_ab, Subtype.ext_iff.not.mp hq.ne_ax,
            Subtype.ext_iff.not.mp hq.ne_ay, Subtype.ext_iff.not.mp hq.ne_bx,
            Subtype.ext_iff.not.mp hq.ne_by, Subtype.ext_iff.not.mp hq.ne_xy]
        have hall_V : ∀ z : V, z ∈ U' ∨ z ∈ Usplit ∨ G.IsActiveVertex z := by
          intro z
          by_cases hact : G.IsActiveVertex z
          · exact Or.inr (Or.inr hact)
          · by_cases hA : (G.neighborSet z ∩ c₀.supp).Nonempty
            · by_cases hB : (c₀.supp \ G.neighborSet z).Nonempty
              · exact Or.inr (Or.inl ⟨hact, hA, hB⟩)
              · rw [Set.not_nonempty_iff_eq_empty] at hB
                refine Or.inl (Or.inl ⟨hact, fun x hx ↦ ?_⟩)
                by_contra hnadj
                exact Set.notMem_empty x (hB ▸ ⟨hx, hnadj⟩)
            · rw [Set.not_nonempty_iff_eq_empty] at hA
              exact Or.inl (Or.inr ⟨hact, fun x hx hadj ↦
                Set.notMem_empty x (hA ▸ ⟨hadj, hx⟩)⟩)
        rcases exists_isUniversalVertex_or_isolated_of_not_isTwoSwitchQuad hno_quad' with
          ⟨⟨z, hzU'⟩, hz_univ⟩ | ⟨⟨z, hzU'⟩, hz_iso⟩
        · rcases hzU' with hzC | hzA
          · refine huniv ⟨z, fun w hwz ↦ ?_⟩
            rcases hall_V w with hwU' | hwS | hwAct
            · exact hz_univ ⟨w, hwU'⟩ (fun heq ↦ hwz (congrArg Subtype.val heq))
            · exact hUcomp_split z hzC w hwS
            · exact hUcomp_act z hzC (G.alternatingFourGraph.connectedComponentMk w)
                ⟨w, rfl, hwAct⟩ w rfl
          · by_cases hUc : Ucomp.Nonempty
            · obtain ⟨u, huC⟩ := hUc
              refine huniv ⟨u, fun w hwu ↦ ?_⟩
              rcases hall_V w with (hwC | hwA) | hwS | hwAct
              · exact hUcomp_clique huC hwC hwu.symm
              · have hwz : w = z := by
                  by_contra hne'
                  exact hUanti_indep hzA hwA (Ne.symm hne')
                    (hz_univ ⟨w, Or.inr hwA⟩ (fun heq ↦ hne' (congrArg Subtype.val heq)))
                have huz : u ≠ z := fun heq ↦
                  let ⟨x, hx, _⟩ := hc₀_act; hzA.2 x hx (heq ▸ huC.2 x hx)
                subst hwz
                exact (hz_univ ⟨u, Or.inl huC⟩ (fun heq ↦ huz (congrArg Subtype.val heq))).symm
              · exact hUcomp_split u huC w hwS
              · exact hUcomp_act u huC (G.alternatingFourGraph.connectedComponentMk w)
                  ⟨w, rfl, hwAct⟩ w rfl
            · rw [Set.not_nonempty_iff_eq_empty] at hUc
              refine hiso ⟨z, Set.eq_empty_iff_forall_notMem.mpr fun w hzw ↦ ?_⟩
              rw [mem_neighborSet] at hzw
              rcases hall_V w with (hwC | hwA) | hwS | hwAct
              · exact Set.notMem_empty w (hUc ▸ hwC)
              · exact hUanti_indep hzA hwA hzw.ne hzw
              · exact hUanti_split z hzA w hwS hzw
              · exact hUanti_act z hzA (G.alternatingFourGraph.connectedComponentMk w)
                  ⟨w, rfl, hwAct⟩ w rfl hzw
        · rcases hzU' with hzC | hzA
          · by_cases hUa : Uanti.Nonempty
            · obtain ⟨w, hwA⟩ := hUa
              refine hiso ⟨w, Set.eq_empty_iff_forall_notMem.mpr fun y hwy ↦ ?_⟩
              rw [mem_neighborSet] at hwy
              rcases hall_V y with (hyC | hyA) | hyS | hyAct
              · have hyz : y = z := by
                  by_contra hne'
                  exact Set.notMem_empty (⟨y, Or.inl hyC⟩ : ↥U')
                    (hz_iso ▸ hUcomp_clique hzC hyC (Ne.symm hne'))
                exact Set.notMem_empty (⟨w, Or.inr hwA⟩ : ↥U') (hz_iso ▸ (hyz ▸ hwy).symm)
              · exact hUanti_indep hwA hyA hwy.ne hwy
              · exact hUanti_split w hwA y hyS hwy
              · exact hUanti_act w hwA (G.alternatingFourGraph.connectedComponentMk y)
                  ⟨y, rfl, hyAct⟩ y rfl hwy
            · rw [Set.not_nonempty_iff_eq_empty] at hUa
              refine huniv ⟨z, fun w hwz ↦ ?_⟩
              rcases hall_V w with (hwC | hwA) | hwS | hwAct
              · exact hUcomp_clique hzC hwC hwz.symm
              · exact absurd (hUa ▸ hwA) (Set.notMem_empty w)
              · exact hUcomp_split z hzC w hwS
              · exact hUcomp_act z hzC (G.alternatingFourGraph.connectedComponentMk w)
                  ⟨w, rfl, hwAct⟩ w rfl
          · refine hiso ⟨z, Set.eq_empty_iff_forall_notMem.mpr fun w hzw ↦ ?_⟩
            rw [mem_neighborSet] at hzw
            rcases hall_V w with hwU' | hwS | hwAct
            · exact Set.notMem_empty (⟨w, hwU'⟩ : ↥U') (hz_iso ▸ hzw)
            · exact hUanti_split z hzA w hwS hzw
            · exact hUanti_act z hzA (G.alternatingFourGraph.connectedComponentMk w)
                ⟨w, rfl, hwAct⟩ w rfl hzw
      -- Now every `y ∉ c₀.supp` is split-attached to `c₀`!
      have hall_split : ∀ y ∉ c₀.supp,
          (G.neighborSet y ∩ c₀.supp).Nonempty ∧ (c₀.supp \ G.neighborSet y).Nonempty := by
        intro y hy
        by_cases hact : G.IsActiveVertex y
        · let cy := G.alternatingFourGraph.connectedComponentMk y
          have hne_c : cy ≠ c₀ := fun heq ↦ hy (heq ▸ rfl)
          obtain ⟨_, K₀, I₀, hd₀, hu₀, ⟨k₀, hk₀⟩, ⟨i₀, hi₀⟩, _, _, hadj₀⟩ :=
            hc₀_min cy ⟨y, rfl, hact⟩ hne_c
          refine ⟨⟨k₀, ((hadj₀ k₀ (hu₀ ▸ Or.inl hk₀) y rfl).mpr hk₀).symm, hu₀ ▸ Or.inl hk₀⟩,
            ⟨i₀, hu₀ ▸ Or.inr hi₀, fun hadj ↦ Set.disjoint_left.mp hd₀
              ((hadj₀ i₀ (hu₀ ▸ Or.inr hi₀) y rfl).mp hadj.symm) hi₀⟩⟩
        · by_cases hA : (G.neighborSet y ∩ c₀.supp).Nonempty
          · by_cases hB : (c₀.supp \ G.neighborSet y).Nonempty
            · exact ⟨hA, hB⟩
            · rw [Set.not_nonempty_iff_eq_empty] at hB
              have hyU : y ∈ U' := Or.inl ⟨hact, fun x hx ↦ by
                by_contra hnadj; exact Set.notMem_empty x (hB ▸ ⟨hx, hnadj⟩)⟩
              exact absurd (hU'_empty ▸ hyU) (Set.notMem_empty y)
          · rw [Set.not_nonempty_iff_eq_empty] at hA
            have hyU : y ∈ U' := Or.inr ⟨hact, fun x hx hadj ↦
              Set.notMem_empty x (hA ▸ ⟨hadj, hx⟩)⟩
            exact absurd (hU'_empty ▸ hyU) (Set.notMem_empty y)
      obtain ⟨v₀, hv₀⟩ := hex_out
      obtain ⟨hA₀, hB₀⟩ := hall_split v₀ hv₀
      obtain ⟨hcl₀, hi₀⟩ :=
        isClique_and_isIndepSet_of_splitAttached_connectedComponent c₀ hv₀ hA₀ hB₀
      set K₀ := G.neighborSet v₀ ∩ c₀.supp
      set I₀ := c₀.supp \ G.neighborSet v₀
      have hd₀ : Disjoint K₀ I₀ := by
        rw [Set.disjoint_left]; intro x hx1 hx2; exact hx2.2 hx1.1
      have hu₀ : K₀ ∪ I₀ = c₀.supp := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, K₀, I₀]; tauto
      refine ⟨c₀, K₀, I₀, hd₀, hu₀, hcl₀, hi₀, fun x hx y hy ↦ ?_⟩
      obtain ⟨hAy, hBy⟩ := hall_split y hy
      obtain ⟨hcly, hiy⟩ :=
        isClique_and_isIndepSet_of_splitAttached_connectedComponent c₀ hy hAy hBy
      have hK_eq := (splitPartition_unique_on_activeComp hc₀_act hd₀ hu₀ hcl₀ hi₀
        (by rw [Set.disjoint_left]; intro z hz1 hz2; exact hz2.2 hz1.1)
        (by ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto)
        hcly hiy).1
      constructor
      · intro hxy; exact hK_eq.symm ▸ ⟨hxy.symm, hx⟩
      · intro hxK₀; exact (hK_eq ▸ hxK₀).1.symm

/-- **Barrus–West Theorem (2012)**: A finite simple graph `G` is Tyshkevich-indecomposable if and
only if its alternating 4-cycle graph `A_4(G)` is preconnected. -/
theorem isTyshkevichIndecomposable_iff_preconnected_alternatingFourGraph {V : Type u} [Finite V]
    {G : SimpleGraph V} :
    G.IsTyshkevichIndecomposable ↔ G.alternatingFourGraph.Preconnected := by
  refine ⟨fun hindecomp ↦ ?_, isTyshkevichIndecomposable_of_preconnected_alternatingFourGraph⟩
  by_contra hnot
  obtain ⟨c, K, I, hd, hu, hcl, hi, hadj⟩ :=
    exists_leftmost_split_factor_of_not_preconnected_alternatingFourGraph hnot
  have hc_ne : c.supp.Nonempty := c.nonempty_supp
  have hcomp_ne : (c.supp)ᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    exact hnot fun u v ↦
      ConnectedComponent.exact ((hempty ▸ Set.mem_univ u).trans (hempty ▸ Set.mem_univ v).symm)
  let K' : Set ↥c.supp := {x | x.1 ∈ K}
  let I' : Set ↥c.supp := {x | x.1 ∈ I}
  have hKI' : (G.induce c.supp).IsSplitPartition K' I' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro x hx1 hx2; exact Set.disjoint_left.mp hd hx1 hx2
    · ext ⟨x, hx⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, K', I']
      exact (Set.mem_union _ _ _).mp (hu.symm ▸ hx)
    · intro x hx y hy hne; exact hcl hx hy (fun heq ↦ hne (Subtype.ext heq))
    · intro x hx y hy hne; exact hi hx hy (fun heq ↦ hne (Subtype.ext heq))
  refine hindecomp ?_
  rw [isTyshkevichDecomposable_iff]
  refine ⟨↥c.supp, ↥(c.supp)ᶜ, hc_ne.to_subtype, hcomp_ne.to_subtype,
    G.induce c.supp, K', I', G.induce (c.supp)ᶜ, hKI', ⟨?_⟩⟩
  classical
  refine
    { toFun := fun x ↦ if hx : x ∈ c.supp then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
      invFun := fun
        | Sum.inl x => x.1
        | Sum.inr x => x.1
      left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | Sum.inl ⟨x, hx⟩ => by simp [hx]
        | Sum.inr ⟨x, hx⟩ => by simp [show x ∉ c.supp from hx]
      map_rel_iff' := by
        intro x y
        dsimp only [Equiv.coe_fn_mk]
        split_ifs with hx hy hy
        · simp [tyshkevichJoin_adj_inl_inl]
        · simp only [tyshkevichJoin_adj_inl_inr, Set.mem_ofPred_eq, K']
          exact (hadj x hx y hy).symm
        · simp only [tyshkevichJoin_adj_inr_inl, Set.mem_ofPred_eq, K']
          exact (hadj y hy x hx).symm.trans (G.adj_comm y x)
        · simp [tyshkevichJoin_adj_inr_inr] }

/-- **Barrus–West Theorem (2012)** (nonempty form): A nonempty finite simple graph `G` is
Tyshkevich-indecomposable if and only if its alternating 4-cycle graph `A_4(G)` is connected. -/
theorem isTyshkevichIndecomposable_iff_connected_alternatingFourGraph {V : Type u} [Finite V]
    [Nonempty V] {G : SimpleGraph V} :
    G.IsTyshkevichIndecomposable ↔ G.alternatingFourGraph.Connected := by
  rw [isTyshkevichIndecomposable_iff_preconnected_alternatingFourGraph, connected_iff]
  exact ⟨fun h ↦ ⟨h, ‹Nonempty V›⟩, fun h ↦ h.1⟩

end BarrusWest

section Witnesses

/-- The 4-cycle `C₄` is Tyshkevich-indecomposable. -/
theorem isTyshkevichIndecomposable_cycleGraph_four :
    (cycleGraph 4).IsTyshkevichIndecomposable :=
  isTyshkevichIndecomposable_iff_connected_alternatingFourGraph.mpr
    connected_alternatingFourGraph_cycleGraph_four

end Witnesses

end SimpleGraph
