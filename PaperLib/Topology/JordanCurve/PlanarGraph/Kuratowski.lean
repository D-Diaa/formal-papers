module

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Topology.JordanCurve.ArcCrossing
import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.JordanCurve.ThetaCurve.Planar
import TauCeti.Topology.JordanCurve.Path
import TauCeti.Topology.Path.Arc

/-!
# Kuratowski Non-Planarity of $K_{3,3}$, $K_5$, and the Petersen Graph

Building on the topological planar drawing framework and topological-minor permanence in
`PaperLib.Topology.JordanCurve.PlanarGraph.Basic`, this module proves Kuratowski's obstruction
theorem: neither $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`) nor $K_5$
(`completeGraph (Fin 5)`) admits a topological planar drawing in `ℂ` (via the planar theta-curve
theorem and the interior and exterior alternating-chord crossing theorems, respectively).
Consequently, no topologically planar simple graph contains $K_{3,3}$ or $K_5$ as a topological
minor or $K_{3,3}$ as a graph minor, and the Petersen graph (`SimpleGraph.petersenGraph`) is not
topologically planar.

## Main declarations

- `SimpleGraph.not_isTopologicallyPlanar_completeBipartiteGraph_fin3`: non-planarity of $K_{3,3}$
  (`completeBipartiteGraph (Fin 3) (Fin 3)`).
- `SimpleGraph.not_isTopologicallyPlanar_completeGraph_fin5`: non-planarity of $K_5$
  (`completeGraph (Fin 5)`).
- `SimpleGraph.IsTopologicallyPlanar.not_isTopologicalMinor_completeBipartiteGraph_fin3`,
  `SimpleGraph.IsTopologicallyPlanar.not_isTopologicalMinor_completeGraph_fin5`: no topologically
  planar simple graph contains $K_{3,3}$ or $K_5$ as a topological minor.
- `SimpleGraph.IsTopologicallyPlanar.not_isMinor_completeBipartiteGraph_fin3`: no topologically
  planar simple graph contains $K_{3,3}$ as a graph minor.
- `SimpleGraph.not_isTopologicallyPlanar_petersenGraph`: non-planarity of the Petersen graph.
-/

public section

namespace SimpleGraph

open Complex Function Set

/-! ### 1. Kuratowski non-planarity of $K_{3,3}$ and $K_5$ and minor consequences -/

section Kuratowski

variable {V : Type*}

private lemma mid_mem_trans_image_Ioo {x y z : ℂ} (α : _root_.Path x y) (β : _root_.Path y z) :
    y ∈ (α.trans β) '' Ioo (0 : unitInterval) 1 := by
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, ?_⟩
  rw [_root_.Path.trans_apply, dite_eq_left (by norm_num)]
  have h1 : (⟨2 * (1 / 2 : ℝ), by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
  rw [h1, α.target]

/-- **Kuratowski non-planarity of $K_{3,3}$ (`¬ IsTopologicallyPlanar`)**: the complete bipartite
graph `completeBipartiteGraph (Fin 3) (Fin 3)` admits no topological planar drawing in `ℂ`. -/
theorem not_isTopologicallyPlanar_completeBipartiteGraph_fin3 :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsTopologicallyPlanar := by
  intro hP
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hP
  let a : Fin 3 → Fin 3 ⊕ Fin 3 := Sum.inl
  let b : Fin 3 → Fin 3 ⊕ Fin 3 := Sum.inr
  have hadj : ∀ i j : Fin 3, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (a i) (b j) :=
    fun _ _ ↦ Or.inl ⟨rfl, rfl⟩
  let P : Fin 3 → _root_.Path (ν (a 0)) (ν (a 1)) :=
    fun j ↦ (γ (hadj 0 j)).trans (γ (hadj 1 j).symm)
  have ha01 : a 0 ≠ a 1 := by decide
  have hTheta : TauCeti.IsThetaTriad (P 0) (P 1) (P 2) :=
    TauCeti.isThetaTriad_iff.mpr
      ⟨hD.injective_trans_of_ne _ _ ha01, hD.injective_trans_of_ne _ _ ha01,
        hD.injective_trans_of_ne _ _ ha01,
        hD.range_trans_inter_eq_pair (hadj 0 0) (hadj 1 0).symm (hadj 0 1) (hadj 1 1).symm
          (by decide),
        hD.range_trans_inter_eq_pair (hadj 0 1) (hadj 1 1).symm (hadj 0 2) (hadj 1 2).symm
          (by decide),
        hD.range_trans_inter_eq_pair (hadj 0 0) (hadj 1 0).symm (hadj 0 2) (hadj 1 2).symm
          (by decide)⟩
  have ha2_notMem : ν (a 2) ∉ TauCeti.thetaSet (P 0) (P 1) (P 2) := by
    rw [TauCeti.mem_thetaSet_iff]
    have hnotP : ∀ j : Fin 3, ν (a 2) ∉ range (P j) := fun j hj ↦ by
      rw [_root_.Path.trans_range] at hj
      rcases hj with hj | hj
      · exact hD.vertex_notMem_range (hadj 0 j) (by simp [a]) Sum.inl_ne_inr hj
      · exact hD.vertex_notMem_range (hadj 1 j).symm Sum.inl_ne_inr (by simp [a]) hj
    exact fun h ↦ h.elim (hnotP 0) fun h' ↦ h'.elim (hnotP 1) (hnotP 2)
  have hreach : ∀ j : Fin 3,
      ν (b j) ∈ closure (connectedComponentIn (TauCeti.thetaSet (P 0) (P 1) (P 2))ᶜ (ν (a 2))) := by
    intro j
    let α := γ (hadj 2 j)
    have hsub_compl : α '' Ico (0 : unitInterval) 1 ⊆ (TauCeti.thetaSet (P 0) (P 1) (P 2))ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases ht0 : t = 0
      · subst ht0; change α 0 ∉ _; rwa [α.source]
      · have hmem_ioo : α t ∈ α '' Ioo (0 : unitInterval) 1 :=
          mem_image_of_mem α ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
        have hnotP : ∀ k : Fin 3, α t ∉ range (P k) := fun k hk ↦ by
          have hne0 : s(a 2, b j) ≠ s(a 0, b k) := fun heq ↦
            (Sym2.eq_iff.mp heq).elim (fun h ↦ absurd (Sum.inl.inj h.1) (by decide))
              (fun h ↦ Sum.inl_ne_inr h.1)
          have hne1 : s(a 2, b j) ≠ s(b k, a 1) := fun heq ↦
            (Sym2.eq_iff.mp heq).elim (fun h ↦ Sum.inl_ne_inr h.1)
              (fun h ↦ absurd (Sum.inl.inj h.1) (by decide))
          rw [_root_.Path.trans_range] at hk
          rcases hk with hk | hk
          · exact Set.disjoint_left.mp
              (hD.disjoint_image_Ioo_range_of_ne (hadj 2 j) (hadj 0 k) hne0) hmem_ioo hk
          · exact Set.disjoint_left.mp
              (hD.disjoint_image_Ioo_range_of_ne (hadj 2 j) (hadj 1 k).symm hne1) hmem_ioo hk
        rw [mem_compl_iff, TauCeti.mem_thetaSet_iff]
        exact fun h ↦ h.elim (hnotP 0) fun h' ↦ h'.elim (hnotP 1) (hnotP 2)
    exact closure_mono ((isPreconnected_Ico.image α α.continuous.continuousOn)
        |>.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_lt_one⟩, α.source⟩ hsub_compl)
      (closure_mono (image_mono Ioo_subset_Ico_self) (α.closure_image_Ioo ▸ α.target_mem_range))
  rcases hTheta.exists_notMem_closure_connectedComponentIn_compl_of_mem_open_arcs
    (mid_mem_trans_image_Ioo _ _) (mid_mem_trans_image_Ioo _ _) (mid_mem_trans_image_Ioo _ _)
    ha2_notMem with h0 | h1 | h2
  · exact h0 (hreach 0)
  · exact h1 (hreach 1)
  · exact h2 (hreach 2)

/-- **Kuratowski non-planarity of $K_5$ (`¬ IsTopologicallyPlanar`)**: the complete graph
`completeGraph (Fin 5)` admits no topological planar drawing in `ℂ`. -/
theorem not_isTopologicallyPlanar_completeGraph_fin5 :
    ¬ (completeGraph (Fin 5)).IsTopologicallyPlanar := by
  intro hP
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hP
  have hadj : ∀ {i j : Fin 5}, i ≠ j → (completeGraph (Fin 5)).Adj i j := fun h ↦ h
  have h02 : (0 : Fin 5) ≠ 2 := by decide
  have h21 : (2 : Fin 5) ≠ 1 := by decide
  have h03 : (0 : Fin 5) ≠ 3 := by decide
  have h31 : (3 : Fin 5) ≠ 1 := by decide
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have h23 : (2 : Fin 5) ≠ 3 := by decide
  let P_top : _root_.Path (ν 0) (ν 1) := (γ (hadj h02)).trans (γ (hadj h21))
  let P_bot : _root_.Path (ν 0) (ν 1) := (γ (hadj h03)).trans (γ (hadj h31))
  let C : Set ℂ := range P_top ∪ range P_bot
  have hinter : range P_top ∩ range P_bot = {ν 0, ν 1} :=
    hD.range_trans_inter_eq_pair (hadj h02) (hadj h21) (hadj h03) (hadj h31) h23
  have hC : TauCeti.IsJordanCurve C :=
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair
      (hD.injective_trans_of_ne _ _ h01) (hD.injective_trans_of_ne _ _ h01) hinter
  have hsep : TauCeti.CurveSeparates C (ν 0) (ν 1) (ν 2) (ν 3) := by
    refine TauCeti.curveSeparates_of_isClosed_cover
      (isCompact_range P_top.continuous).isClosed (isCompact_range P_bot.continuous).isClosed rfl
      hinter.subset (Or.inl P_top.source_mem_range) (Or.inl P_top.target_mem_range)
      (hD.injective_vertex.ne h01) (image_subset_range _ _ (mid_mem_trans_image_Ioo _ _)) ?_
      (image_subset_range _ _ (mid_mem_trans_image_Ioo _ _)) ?_
    · rintro (heq | heq) <;> exact absurd (hD.injective_vertex heq) (by decide)
    · rintro (heq | heq) <;> exact absurd (hD.injective_vertex heq) (by decide)
  have hdisj_C : ∀ {u v : Fin 5} (h : (completeGraph (Fin 5)).Adj u v),
      s(u, v) ≠ s(0, 2) → s(u, v) ≠ s(2, 1) → s(u, v) ≠ s(0, 3) → s(u, v) ≠ s(3, 1) →
      Disjoint (γ h '' Ioo (0 : unitInterval) 1) C := fun h hn1 hn2 hn3 hn4 ↦ by
    dsimp [C, P_top, P_bot]
    rw [_root_.Path.trans_range, _root_.Path.trans_range]
    exact ((hD.disjoint_image_Ioo_range_of_ne h _ hn1).union_right
        (hD.disjoint_image_Ioo_range_of_ne h _ hn2)).union_right
      ((hD.disjoint_image_Ioo_range_of_ne h _ hn3).union_right
        (hD.disjoint_image_Ioo_range_of_ne h _ hn4))
  have h01_side := hC.subset_jordanInside_or_jordanOutside
    (isPreconnected_Ioo.image _ (γ (hadj h01)).continuous.continuousOn)
    (hdisj_C (hadj h01) (by decide) (by decide) (by decide) (by decide))
  have h23_side := hC.subset_jordanInside_or_jordanOutside
    (isPreconnected_Ioo.image _ (γ (hadj h23)).continuous.continuousOn)
    (hdisj_C (hadj h23) (by decide) (by decide) (by decide) (by decide))
  have hdisj_01_23 : Disjoint (γ (hadj h01) '' Ioo (0 : unitInterval) 1)
      (γ (hadj h23) '' Ioo (0 : unitInterval) 1) :=
    hD.disjoint_image_Ioo (hadj h01) (hadj h23) (by decide)
  have h4_notMem : ν 4 ∉ C := by
    dsimp [C, P_top, P_bot]; rw [_root_.Path.trans_range, _root_.Path.trans_range]
    rintro ((h | h) | (h | h))
    · exact hD.vertex_notMem_range (hadj h02) (by decide) (by decide) h
    · exact hD.vertex_notMem_range (hadj h21) (by decide) (by decide) h
    · exact hD.vertex_notMem_range (hadj h03) (by decide) (by decide) h
    · exact hD.vertex_notMem_range (hadj h31) (by decide) (by decide) h
  have h4_ico_disj : ∀ (i : Fin 5) (h4i : (4 : Fin 5) ≠ i),
      Disjoint (γ (hadj h4i) '' Ico (0 : unitInterval) 1) C := by
    intro i h4i
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t, ht, rfl⟩ hzC
    by_cases ht0 : t = 0
    · subst ht0; rw [(γ (hadj h4i)).source] at hzC; exact h4_notMem hzC
    · have hn : ∀ a b : Fin 5, a ≠ 4 → b ≠ 4 → s(4, i) ≠ s(a, b) := fun a b ha hb heq ↦
        (Sym2.eq_iff.mp heq).elim (fun h ↦ ha h.1.symm) (fun h ↦ hb h.1.symm)
      exact Set.disjoint_left.mp
        (hdisj_C (hadj h4i) (hn 0 2 (by decide) (by decide)) (hn 2 1 (by decide) (by decide))
          (hn 0 3 (by decide) (by decide)) (hn 3 1 (by decide) (by decide)))
        (mem_image_of_mem _ ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩) hzC
  let P041 : _root_.Path (ν 0) (ν 1) :=
    (γ (hadj (by decide : (0 : Fin 5) ≠ 4))).trans (γ (hadj (by decide : (4 : Fin 5) ≠ 1)))
  let P243 : _root_.Path (ν 2) (ν 3) :=
    (γ (hadj (by decide : (2 : Fin 5) ≠ 4))).trans (γ (hadj (by decide : (4 : Fin 5) ≠ 3)))
  have hdisj_P041_23 : Disjoint (P041 '' Ioo (0 : unitInterval) 1)
      (γ (hadj h23) '' Ioo (0 : unitInterval) 1) := by
    dsimp [P041]; rw [hD.image_Ioo_trans_of_ne _ _ h01]
    exact ((hD.disjoint_image_Ioo _ _ (by decide)).union_left
        (disjoint_singleton_left.mpr (hD.vertex_notMem_image_Ioo (hadj h23) 4))).union_left
      (hD.disjoint_image_Ioo _ _ (by decide))
  have hdisj_01_P243 : Disjoint (γ (hadj h01) '' Ioo (0 : unitInterval) 1)
      (P243 '' Ioo (0 : unitInterval) 1) := by
    dsimp [P243]; rw [hD.image_Ioo_trans_of_ne _ _ h23]
    exact ((hD.disjoint_image_Ioo _ _ (by decide)).union_right
        (disjoint_singleton_right.mpr (hD.vertex_notMem_image_Ioo (hadj h01) 4))).union_right
      (hD.disjoint_image_Ioo _ _ (by decide))
  have h4_edge_side : ∀ (i : Fin 5) (h4i : (4 : Fin 5) ≠ i) {U V_alt : Set ℂ},
      (γ (hadj h4i) '' Ico (0 : unitInterval) 1 ⊆ U ∨
        γ (hadj h4i) '' Ico (0 : unitInterval) 1 ⊆ V_alt) →
      Disjoint U V_alt → ν 4 ∈ U → γ (hadj h4i) '' Ioo (0 : unitInterval) 1 ⊆ U := by
    intro i h4i U V_alt hor hdisjUV h4U
    exact hor.elim (image_mono Ioo_subset_Ico_self).trans fun hV ↦
      (Set.disjoint_left.mp hdisjUV h4U (hV ⟨0, ⟨le_rfl, zero_lt_one⟩, (γ (hadj h4i)).source⟩)).elim
  have hcross_in : ∀ {α : _root_.Path (ν 0) (ν 1)} {β : _root_.Path (ν 2) (ν 3)},
      Disjoint (α '' Ioo (0 : unitInterval) 1) (β '' Ioo (0 : unitInterval) 1) →
      α '' Ioo (0 : unitInterval) 1 ⊆ TauCeti.jordanInside C →
      β '' Ioo (0 : unitInterval) 1 ⊆ TauCeti.jordanInside C → False := by
    intro α β hdisj hα hβ
    rw [TauCeti.jordanInside_def] at hα hβ
    have hne := hC.image_Ioo_inter_nonempty_of_curveSeparates_inside hsep hα hβ
    exact hdisj.notMem_of_mem_left hne.some_mem.1 hne.some_mem.2
  have hcross_out : ∀ {α : _root_.Path (ν 0) (ν 1)} {β : _root_.Path (ν 2) (ν 3)},
      Disjoint (α '' Ioo (0 : unitInterval) 1) (β '' Ioo (0 : unitInterval) 1) →
      α '' Ioo (0 : unitInterval) 1 ⊆ TauCeti.jordanOutside C →
      β '' Ioo (0 : unitInterval) 1 ⊆ TauCeti.jordanOutside C → False := by
    intro α β hdisj hα hβ
    rw [TauCeti.jordanOutside_def] at hα hβ
    have hne := hC.image_Ioo_inter_nonempty_of_curveSeparates_outside hsep hα hβ
    exact hdisj.notMem_of_mem_left hne.some_mem.1 hne.some_mem.2
  have htwo_sub : ∀ {U : Set ℂ}
      (hall : ∀ (i : Fin 5) (h4i : (4 : Fin 5) ≠ i),
        γ (hadj h4i) '' Ioo (0 : unitInterval) 1 ⊆ U)
      (h4U : ν 4 ∈ U),
      P041 '' Ioo (0 : unitInterval) 1 ⊆ U ∧ P243 '' Ioo (0 : unitInterval) 1 ⊆ U := by
    intro U hall h4U
    refine ⟨?_, ?_⟩
    · dsimp [P041]
      rw [hD.image_Ioo_trans_of_ne _ _ h01,
        ← hD.image_Ioo_symm (hadj (by decide : (0 : Fin 5) ≠ 4))]
      exact union_subset (union_subset (hall 0 (by decide)) (singleton_subset_iff.mpr h4U))
        (hall 1 (by decide))
    · dsimp [P243]
      rw [hD.image_Ioo_trans_of_ne _ _ h23,
        ← hD.image_Ioo_symm (hadj (by decide : (2 : Fin 5) ≠ 4))]
      exact union_subset (union_subset (hall 2 (by decide)) (singleton_subset_iff.mpr h4U))
        (hall 3 (by decide))
  have h4_in_or_out : ν 4 ∈ TauCeti.jordanInside C ∨ ν 4 ∈ TauCeti.jordanOutside C := by
    have hmem : ν 4 ∈ Cᶜ := h4_notMem
    rwa [← TauCeti.jordanInside_union_jordanOutside] at hmem
  rcases h4_in_or_out with h4_in | h4_out
  · obtain ⟨hP041_in, hP243_in⟩ := htwo_sub (fun i h4i ↦
      h4_edge_side i h4i (hC.subset_jordanInside_or_jordanOutside
        (isPreconnected_Ico.image _ (γ (hadj h4i)).continuous.continuousOn) (h4_ico_disj i h4i))
        (TauCeti.disjoint_jordanInside_jordanOutside C) h4_in) h4_in
    rcases h01_side with h01_in | h01_out
    · exact hcross_in hdisj_01_P243 h01_in hP243_in
    · rcases h23_side with h23_in | h23_out
      · exact hcross_in hdisj_P041_23 hP041_in h23_in
      · exact hcross_out hdisj_01_23 h01_out h23_out
  · obtain ⟨hP041_out, hP243_out⟩ := htwo_sub (fun i h4i ↦
      h4_edge_side i h4i (hC.subset_jordanInside_or_jordanOutside
        (isPreconnected_Ico.image _ (γ (hadj h4i)).continuous.continuousOn)
        (h4_ico_disj i h4i)).symm
        (TauCeti.disjoint_jordanInside_jordanOutside C).symm h4_out) h4_out
    rcases h01_side with h01_in | h01_out
    · rcases h23_side with h23_in | h23_out
      · exact hcross_in hdisj_01_23 h01_in h23_in
      · exact hcross_out hdisj_P041_23 hP041_out h23_out
    · exact hcross_out hdisj_01_P243 h01_out hP243_out

/-- No topologically planar simple graph contains $K_{3,3}$
(`completeBipartiteGraph (Fin 3) (Fin 3)`) as a topological minor. -/
theorem IsTopologicallyPlanar.not_isTopologicalMinor_completeBipartiteGraph_fin3
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    ¬ IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
  fun h ↦ not_isTopologicallyPlanar_completeBipartiteGraph_fin3 (h.isTopologicallyPlanar hG)

/-- No topologically planar simple graph contains $K_5$ (`completeGraph (Fin 5)`) as a topological
minor. -/
theorem IsTopologicallyPlanar.not_isTopologicalMinor_completeGraph_fin5
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    ¬ IsTopologicalMinor (completeGraph (Fin 5)) G :=
  fun h ↦ not_isTopologicallyPlanar_completeGraph_fin5 (h.isTopologicallyPlanar hG)

/-- Because $K_{3,3}$ is $3$-regular, no topologically planar simple graph contains $K_{3,3}$
(`completeBipartiteGraph (Fin 3) (Fin 3)`) as a graph minor. -/
theorem IsTopologicallyPlanar.not_isMinor_completeBipartiteGraph_fin3
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  have hdeg : ∀ w : Fin 3 ⊕ Fin 3,
      ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet w).ncard ≤ 3 := by
    rintro (i | j)
    · refine (ncard_le_ncard (t := range Sum.inr) fun x hx ↦ ?_).trans
        (by rw [ncard_range_of_injective Sum.inr_injective, Nat.card_fin])
      rcases x with _ | j
      · simp [mem_neighborSet] at hx
      · exact ⟨j, rfl⟩
    · refine (ncard_le_ncard (t := range Sum.inl) fun x hx ↦ ?_).trans
        (by rw [ncard_range_of_injective Sum.inl_injective, Nat.card_fin])
      rcases x with i | _
      · exact ⟨i, rfl⟩
      · simp [mem_neighborSet] at hx
  rw [isMinor_iff_isTopologicalMinor_of_forall_ncard_neighborSet_le_three
    (fun _ ↦ Set.toFinite _) hdeg]
  exact hG.not_isTopologicalMinor_completeBipartiteGraph_fin3

/-- The $3$-regular Petersen graph (`SimpleGraph.petersenGraph`, which excludes $K_5$ as a
topological minor) is nevertheless not topologically planar because it contains $K_{3,3}$ as a
graph minor (and hence as a topological minor). -/
theorem not_isTopologicallyPlanar_petersenGraph :
    ¬ petersenGraph.IsTopologicallyPlanar := by
  intro hG
  apply hG.not_isMinor_completeBipartiteGraph_fin3
  let B : Fin 3 ⊕ Fin 3 → Set (Fin 5 × Bool) := fun x ↦
    match x with
    | Sum.inl 0 => {(0, false)}
    | Sum.inl 1 => {(2, false), (2, true)}
    | Sum.inl 2 => {(3, false), (3, true)}
    | Sum.inr 0 => {(1, false), (1, true)}
    | Sum.inr 1 => {(4, false), (4, true)}
    | Sum.inr 2 => {(0, true)}
  have hspoke : ∀ i : Fin 5, (petersenGraph.induce {(i, false), (i, true)}).Connected := fun i ↦ by
    rw [connected_iff]
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨(i, false), by simp⟩⟩⟩
    have hadj : (petersenGraph.induce {(i, false), (i, true)}).Adj
        ⟨(i, false), by simp⟩ ⟨(i, true), by simp⟩ := by simp
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact .refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact .refl _
  have hsing : ∀ p : Fin 5 × Bool, (petersenGraph.induce {p}).Connected := fun p ↦ by
    rw [connected_iff]; exact ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ by simp_all, ⟨⟨p, by simp⟩⟩⟩
  rw [isMinor_iff]
  refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (i | j)
    · fin_cases i <;> simp [B]
    · fin_cases j <;> simp [B]
  · rintro (i | j)
    · fin_cases i
      · exact hsing (0, false)
      · exact hspoke 2
      · exact hspoke 3
    · fin_cases j
      · exact hspoke 1
      · exact hspoke 4
      · exact hsing (0, true)
  · intro u v huv
    rw [Set.disjoint_left]
    intro z hzu hzv
    rcases u with i | i <;> rcases v with j | j
    · fin_cases i <;> fin_cases j <;> first | exact huv rfl |
        (rcases hzu with rfl | rfl <;> rcases hzv with h | h <;> cases h)
    · fin_cases i <;> fin_cases j <;>
        (rcases hzu with rfl | rfl <;> rcases hzv with h | h <;> cases h)
    · fin_cases i <;> fin_cases j <;>
        (rcases hzu with rfl | rfl <;> rcases hzv with h | h <;> cases h)
    · fin_cases i <;> fin_cases j <;> first | exact huv rfl |
        (rcases hzu with rfl | rfl <;> rcases hzv with h | h <;> cases h)
  · intro u v huv
    have hpair : ∀ (a c : Fin 3),
        ∃ x ∈ B (Sum.inl a), ∃ y ∈ B (Sum.inr c), petersenGraph.Adj x y := by
      intro a c
      fin_cases a <;> fin_cases c
      · exact ⟨(0, false), by simp [B], (1, false), by simp [B], by decide⟩
      · exact ⟨(0, false), by simp [B], (4, false), by simp [B], by decide⟩
      · exact ⟨(0, false), by simp [B], (0, true), by simp [B], by decide⟩
      · exact ⟨(2, false), by simp [B], (1, false), by simp [B], by decide⟩
      · exact ⟨(2, true), by simp [B], (4, true), by simp [B], by decide⟩
      · exact ⟨(2, true), by simp [B], (0, true), by simp [B], by decide⟩
      · exact ⟨(3, true), by simp [B], (1, true), by simp [B], by decide⟩
      · exact ⟨(3, false), by simp [B], (4, false), by simp [B], by decide⟩
      · exact ⟨(3, true), by simp [B], (0, true), by simp [B], by decide⟩
    rcases u with a | c <;> rcases v with a' | c'
    · simp at huv
    · exact hpair a c'
    · obtain ⟨x, hx, y, hy, hxy⟩ := hpair a' c
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · simp at huv

end Kuratowski

end SimpleGraph

end
