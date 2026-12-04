module

public import PaperLib.Combinatorics.MixedMetricDimension.GraphFamilies

/-!
# Girth Upper Bound for Mixed Metric Dimension and Sharpness Families

This module proves that every finite graph `G` containing a cycle (`¬ G.IsAcyclic`) satisfies the
girth upper bound
`G.mixedMetricDim ≤ Fintype.card V - G.girth + 3`,
via the isometric and chordless embedding of any shortest cycle `Copy (cycleGraph G.girth) G`,
and establishes equality (`G.mixedMetricDim = Fintype.card V - G.girth + 3`) across four distinct
sharpness families:

1. Cycle graphs `SimpleGraph.cycleGraph n` (`3 ≤ n`),
2. Complete graphs `(⊤ : SimpleGraph V)` (`3 ≤ Fintype.card V`),
3. Complete bipartite graphs `SimpleGraph.completeBipartiteGraph α β` with `Fintype.card α = 2`
   and `2 ≤ Fintype.card β` (`K_{2, t}`), and
4. Connected graphs of order `3 ≤ Fintype.card V` in which every vertex possesses a maximal
   neighbor (`∀ v, ∃ u, G.IsMaximalNeighbor u v`).

## Main declarations

* `SimpleGraph.edist_copy_cycleGraph_of_girth`: any shortest-cycle copy
  `φ : Copy (cycleGraph G.girth) G` is an isometric embedding.
* `SimpleGraph.adj_copy_cycleGraph_iff_of_girth`: any shortest-cycle copy is an induced subgraph.
* `SimpleGraph.mixedMetricDim_le_card_sub_girth_add_three`:
  `G.mixedMetricDim ≤ Fintype.card V - G.girth + 3` for every finite graph `G` with `¬ G.IsAcyclic`.
* `SimpleGraph.mixedMetricDim_eq_card_sub_girth_add_three_cycleGraph`,
  `SimpleGraph.mixedMetricDim_eq_card_sub_girth_add_three_top`,
  `SimpleGraph.girth_completeBipartiteGraph_of_two_le`,
  `SimpleGraph.mixedMetricDim_eq_card_sub_girth_add_three_completeBipartiteGraph_two`,
  `SimpleGraph.Connected.girth_eq_three_of_forall_exists_isMaximalNeighbor`,
  `SimpleGraph.Connected.mixedMetricDim_eq_card_sub_girth_add_three_of_isMaximalNeighbor`.
-/

public section

namespace SimpleGraph

/-! ### 1. Isometric and induced structure of shortest cycles -/

section ShortestCycleIsometry

variable {V : Type*}

/-- Every copy `φ : Copy (cycleGraph G.girth) G` of a shortest cycle in a graph `G` containing a
cycle (`¬ G.IsAcyclic`) is isometric: `G.edist (φ i) (φ j) = (cycleGraph G.girth).edist i j`. -/
theorem edist_copy_cycleGraph_of_girth {G : SimpleGraph V} (hG : ¬ G.IsAcyclic)
    (φ : Copy (cycleGraph G.girth) G) (i j : Fin G.girth) :
    G.edist (φ i) (φ j) = (cycleGraph G.girth).edist i j := by
  classical
  have hg3 : 3 ≤ G.girth := three_le_girth hG
  have hconnC : (cycleGraph G.girth).Connected := by
    obtain ⟨m, hm⟩ : ∃ m, G.girth = m + 3 := ⟨G.girth - 3, by omega⟩
    exact hm ▸ connected_cycleGraph_add_one
  refine le_antisymm (φ.toHom.edist_le i j) ?_
  rw [← (hconnC i j).coe_dist_eq_edist]
  refine le_iInf fun p ↦ Nat.cast_le.mpr ?_
  suffices hstrong : ∀ (k : ℕ) (a b : Fin G.girth) (w : G.Walk (φ a) (φ b)),
      w.length = k → (cycleGraph G.girth).dist a b ≤ k from hstrong p.length i j p rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a b w hw
    by_contra hnot
    have hlt : k < (cycleGraph G.girth).dist a b := Nat.lt_of_not_ge hnot
    set d := (cycleGraph G.girth).dist a b
    let p' : G.Walk (φ a) (φ b) := (w.toPath : G.Walk (φ a) (φ b))
    have hp' : p'.IsPath := w.toPath.2
    have hp'_len : p'.length ≤ k := hw ▸ w.length_bypass_le_length
    have hab_ne : a ≠ b := fun h ↦ by subst h; simp [d] at hlt
    have hφab_ne : φ a ≠ φ b := φ.injective.ne hab_ne
    have hno_mid : ∀ m : Fin G.girth, φ m ∈ p'.support → m = a ∨ m = b := by
      intro m hmem
      by_contra hm_ne
      push Not at hm_ne
      let p₁ := p'.takeUntil (φ m) hmem
      let p₂ := p'.dropUntil (φ m) hmem
      have hsplit : p₁.length + p₂.length = p'.length := by
        simpa only [Walk.length_append] using congrArg Walk.length (Walk.take_spec p' hmem)
      have hp₁_pos : 1 ≤ p₁.length :=
        Nat.pos_of_ne_zero fun h0 ↦
          φ.injective.ne hm_ne.1.symm (Walk.eq_of_length_eq_zero h0)
      have hp₂_pos : 1 ≤ p₂.length :=
        Nat.pos_of_ne_zero fun h0 ↦
          φ.injective.ne hm_ne.2 (Walk.eq_of_length_eq_zero h0)
      have hd1 := ih p₁.length (by omega) a m p₁ rfl
      have hd2 := ih p₂.length (by omega) m b p₂ rfl
      have htri := hconnC.dist_triangle (u := a) (v := m) (w := b)
      omega
    obtain ⟨u, hadj, p_tail, hp'_eq⟩ :=
      Walk.not_nil_iff.mp (p'.not_nil_of_ne hφab_ne)
    have hp'_cons : (Walk.cons hadj p_tail).IsPath := by rw [← hp'_eq]; exact hp'
    have hφa_not : φ a ∉ p_tail.support := ((Walk.cons_isPath_iff hadj p_tail).mp hp'_cons).2
    obtain ⟨q, hq, hq_len⟩ := hconnC.exists_path_of_dist b a
    have hq_d : q.length = d := by rw [hq_len, dist_comm]
    let qG : G.Walk (φ b) (φ a) := q.map φ.toHom
    let r : G.Walk u (φ a) := p_tail.append qG
    have hnot_edge : s(φ a, u) ∉ r.edges := by
      rw [Walk.edges_append, List.mem_append, not_or]
      refine ⟨fun he₁ ↦ hφa_not ?_, fun he₂ ↦ ?_⟩
      · exact Walk.mem_support_iff_exists_mem_edges.mpr
          (Or.inr ⟨s(φ a, u), he₁, Sym2.mem_mk_left _ _⟩)
      · rw [Walk.edges_map, List.mem_map] at he₂
        obtain ⟨e, heq, he_eq⟩ := he₂
        have hadjC : e ∈ (cycleGraph G.girth).edgeSet := q.edges_subset_edgeSet heq
        have ekey : ∀ s : Sym2 (Fin G.girth), s ∈ (cycleGraph G.girth).edgeSet →
            Sym2.map φ s = s(φ a, u) → False :=
          Sym2.ind fun x y hadjC he_eq ↦ by
            rw [mem_edgeSet] at hadjC
            simp only [Sym2.map_mk, Sym2.eq_iff] at he_eq
            have hex_c : ∃ c : Fin G.girth, (cycleGraph G.girth).Adj a c ∧ u = φ c := by
              rcases he_eq with ⟨hx, hy⟩ | ⟨hx, hy⟩
              · exact ⟨y, φ.injective hx ▸ hadjC, hy.symm⟩
              · exact ⟨x, φ.injective hy ▸ hadjC.symm, hx.symm⟩
            obtain ⟨c, hac, rfl⟩ := hex_c
            have hc_supp : φ c ∈ p'.support := by rw [hp'_eq]; simp
            rcases hno_mid c hc_supp with hca | hcb
            · subst hca; exact (cycleGraph G.girth).loopless.irrefl c hac
            · subst hcb; have hd1 : d = 1 := dist_eq_one_iff_adj.mpr hac
              rw [hp'_eq, Walk.length_cons] at hp'_len
              omega
        exact ekey e hadjC he_eq
    let r_path : G.Walk u (φ a) := (r.toPath : G.Walk u (φ a))
    have hnot_rpath : s(φ a, u) ∉ r_path.edges :=
      fun h ↦ hnot_edge (r.edges_toPath_subset_edges h)
    have hcyc : (Walk.cons hadj r_path).IsCycle :=
      (Walk.cons_isCycle_iff r_path hadj).mpr ⟨r.toPath.2, hnot_rpath⟩
    have hg_le : G.girth ≤ (Walk.cons hadj r_path).length := hcyc.girth_le_length
    have hr_le : r_path.length ≤ p_tail.length + d := by
      calc r_path.length ≤ r.length := r.length_bypass_le_length
        _ = p_tail.length + (q.map φ.toHom).length := Walk.length_append _ _
        _ = p_tail.length + d := by rw [Walk.length_map, hq_d]
    rw [hp'_eq] at hp'_len
    rw [Walk.length_cons] at hg_le hp'_len
    have h2d := two_mul_dist_cycleGraph_le hg3 a b
    omega

/-- Every copy `φ : Copy (cycleGraph G.girth) G` of a shortest cycle in a graph `G` containing a
cycle (`¬ G.IsAcyclic`) is induced (`G.Adj (φ i) (φ j) ↔ (cycleGraph G.girth).Adj i j`). -/
theorem adj_copy_cycleGraph_iff_of_girth {G : SimpleGraph V} (hG : ¬ G.IsAcyclic)
    (φ : Copy (cycleGraph G.girth) G) (i j : Fin G.girth) :
    G.Adj (φ i) (φ j) ↔ (cycleGraph G.girth).Adj i j := by
  rw [← edist_eq_one_iff_adj, ← edist_eq_one_iff_adj, edist_copy_cycleGraph_of_girth hG φ]

end ShortestCycleIsometry

/-! ### 2. Girth upper bound for mixed metric dimension -/

section GirthUpperBound

variable {V : Type*}

private def mapCycleElem {G : SimpleGraph V} (hG : ¬ G.IsAcyclic)
    (φ : Copy (cycleGraph G.girth) G)
    (z : Fin G.girth ⊕ (cycleGraph G.girth).edgeSet) : V ⊕ G.edgeSet :=
  Sum.map φ (fun e ↦ ⟨Sym2.map φ e.1, by
    have key : ∀ s : Sym2 (Fin G.girth), s ∈ (cycleGraph G.girth).edgeSet →
        Sym2.map φ s ∈ G.edgeSet :=
      Sym2.ind fun i j hs ↦ (adj_copy_cycleGraph_iff_of_girth hG φ i j).mpr hs
    exact key e.1 e.2⟩) z

private lemma sep_cycle_subset {G : SimpleGraph V} (hG : ¬ G.IsAcyclic) (hg4 : 4 ≤ G.girth)
    (φ : Copy (cycleGraph G.girth) G)
    (z₁ z₂ : Fin G.girth ⊕ (cycleGraph G.girth).edgeSet) (hne : z₁ ≠ z₂) :
    ∃ a ∈ cycleMixedBasis G.girth hg4,
      G.elemEDist (φ a) (mapCycleElem hG φ z₁) ≠ G.elemEDist (φ a) (mapCycleElem hG φ z₂) := by
  obtain ⟨a, ha, hdiff⟩ := isMixedMetricGenerator_cycleMixedBasis hg4 hne
  refine ⟨a, ha, ?_⟩
  have heq_elem : ∀ z : Fin G.girth ⊕ (cycleGraph G.girth).edgeSet,
      G.elemEDist (φ a) (mapCycleElem hG φ z) = (cycleGraph G.girth).elemEDist a z := by
    rintro (i | ⟨s, hs⟩)
    · simp [mapCycleElem, edist_copy_cycleGraph_of_girth hG φ]
    · have key : ∀ (s : Sym2 (Fin G.girth)) (hs : s ∈ (cycleGraph G.girth).edgeSet),
          G.edgeEDist (φ a) (Sym2.map φ s) = (cycleGraph G.girth).edgeEDist a s :=
        Sym2.ind fun i j _ ↦ by simp [edgeEDist_mk, edist_copy_cycleGraph_of_girth hG φ]
      simpa [mapCycleElem, elemEDist_inr] using key s hs
  rw [heq_elem z₁, heq_elem z₂]
  exact hdiff

private lemma not_adj_two_outside_cycleBasis {G : SimpleGraph V}
    (hg4 : 4 ≤ G.girth) (φ : Copy (cycleGraph G.girth) G) {u : V}
    (hu_out : u ∉ Set.range φ) {j₁ j₂ : Fin G.girth}
    (hj₁ : j₁ ∉ cycleMixedBasis G.girth hg4) (hj₂ : j₂ ∉ cycleMixedBasis G.girth hg4)
    (h1 : G.Adj u (φ j₁)) (h2 : G.Adj u (φ j₂)) : j₁ = j₂ := by
  classical
  by_contra hne
  have hconnC : (cycleGraph G.girth).Connected := by
    obtain ⟨m, hm⟩ : ∃ m, G.girth = m + 3 := ⟨G.girth - 3, by omega⟩
    exact hm ▸ connected_cycleGraph_add_one
  obtain ⟨q, hq, hq_len⟩ := hconnC.exists_path_of_dist j₁ j₂
  let r : G.Walk (φ j₁) u := (q.map φ.toHom).concat h2.symm
  have hnot_edge : s(u, φ j₁) ∉ r.edges := by
    simp only [r, Walk.concat_eq_append, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨fun he ↦ ?_, fun heq ↦ ?_⟩
    · rw [Walk.edges_map, List.mem_map] at he
      obtain ⟨e, -, he_eq⟩ := he
      have ekey : ∀ s : Sym2 (Fin G.girth), Sym2.map φ s = s(u, φ j₁) → False :=
        Sym2.ind fun a b he_eq ↦ by
          simp only [Sym2.map_mk, Sym2.eq_iff] at he_eq
          rcases he_eq with ⟨h, -⟩ | ⟨-, h⟩ <;> exact hu_out ⟨_, h⟩
      exact ekey e he_eq
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, -⟩ | ⟨-, h⟩
      · exact hu_out ⟨j₂, h.symm⟩
      · exact hne (φ.injective h)
  let r_path : G.Walk (φ j₁) u := (r.toPath : G.Walk (φ j₁) u)
  have hcyc : (Walk.cons h1 r_path).IsCycle :=
    (Walk.cons_isCycle_iff r_path h1).mpr
      ⟨r.toPath.2, fun h ↦ hnot_edge (r.edges_toPath_subset_edges h)⟩
  have hg_le := hcyc.girth_le_length
  have hr_len : r_path.length ≤ (cycleGraph G.girth).dist j₁ j₂ + 1 := by
    calc r_path.length ≤ r.length := r.length_bypass_le_length
      _ = (q.map φ.toHom).length + 1 := by simp [r]
      _ = (cycleGraph G.girth).dist j₁ j₂ + 1 := by rw [Walk.length_map, hq_len]
  rw [Walk.length_cons] at hg_le
  have h2d := two_mul_dist_cycleGraph_le (by omega) j₁ j₂
  have hg_eq4 : G.girth = 4 := by omega
  have hcard_compl : (Finset.univ \ cycleMixedBasis G.girth hg4).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_cycleMixedBasis hg4, hg_eq4]
  have hj₁m : j₁ ∈ Finset.univ \ cycleMixedBasis G.girth hg4 :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj₁⟩
  have hj₂m : j₂ ∈ Finset.univ \ cycleMixedBasis G.girth hg4 :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj₂⟩
  exact hne (Finset.card_le_one.mp hcard_compl j₁ hj₁m j₂ hj₂m)

private lemma sep_outside_vert_and_cycle_edge {G : SimpleGraph V} (hG : ¬ G.IsAcyclic)
    (hg4 : 4 ≤ G.girth) (φ : Copy (cycleGraph G.girth) G) {x : V} (hx_out : x ∉ Set.range φ)
    {k : Fin G.girth} (hk : k ∉ cycleMixedBasis G.girth hg4) (hxk : G.Adj x (φ k)) :
    ∃ a ∈ cycleMixedBasis G.girth hg4,
      G.edist (φ a) x ≠ G.edgeEDist (φ a) s(x, φ k) := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨a, ha, h2d_lt⟩ := exists_mem_cycleMixedBasis_two_mul_dist_add_one_lt hg4 k hk
  have hconnC : (cycleGraph G.girth).Connected := by
    obtain ⟨m, hm⟩ : ∃ m, G.girth = m + 3 := ⟨G.girth - 3, by omega⟩
    exact hm ▸ connected_cycleGraph_add_one
  set d := (cycleGraph G.girth).dist a k
  have hed_ak : G.edist (φ a) (φ k) = (d : ℕ∞) := by
    rw [edist_copy_cycleGraph_of_girth hG φ, (hconnC a k).coe_dist_eq_edist]
  have heq := hnot a ha
  rw [edgeEDist_mk, hed_ak] at heq
  have hed_le : G.edist (φ a) x ≤ (d : ℕ∞) := heq.trans_le (min_le_right _ _)
  have hreach : G.Reachable x (φ a) := by
    have hne_top : G.edist x (φ a) ≠ ⊤ := by
      rw [edist_comm]
      exact ne_of_lt (hed_le.trans_lt (WithTop.coe_lt_top d))
    obtain ⟨w, -⟩ := exists_walk_of_edist_ne_top hne_top
    exact ⟨w⟩
  obtain ⟨p_G, hp_G, hp_G_len⟩ := hreach.exists_path_of_dist
  have hd_le : p_G.length ≤ d := by
    rw [hp_G_len, dist_comm]
    exact ENat.toNat_le_of_le_natCast hed_le
  have hφk_not_supp : φ k ∉ p_G.support := by
    intro hmem
    let p₁ := p_G.takeUntil (φ k) hmem
    let p₂ := p_G.dropUntil (φ k) hmem
    have hsplit : p₁.length + p₂.length = p_G.length := by
      simpa only [Walk.length_append] using congrArg Walk.length (Walk.take_spec p_G hmem)
    have hp₁_pos : 1 ≤ p₁.length :=
      Nat.pos_of_ne_zero fun h0 ↦
        hx_out ⟨k, (Walk.eq_of_length_eq_zero h0).symm⟩
    have hed_ka : G.edist (φ k) (φ a) ≤ (p₂.length : ℕ∞) := edist_le p₂
    rw [edist_comm, hed_ak, Nat.cast_le] at hed_ka
    omega
  obtain ⟨p_C, hp_C, hp_C_len⟩ := hconnC.exists_path_of_dist a k
  let r : G.Walk (φ k) x := ((p_G.append (p_C.map φ.toHom)).reverse : G.Walk (φ k) x)
  have hnot_edge : s(x, φ k) ∉ r.edges := by
    simp only [r, Walk.edges_reverse, List.mem_reverse, Walk.edges_append, List.mem_append, not_or]
    refine ⟨fun he₁ ↦ hφk_not_supp ?_, fun he₂ ↦ ?_⟩
    · exact Walk.mem_support_iff_exists_mem_edges.mpr
        (Or.inr ⟨s(x, φ k), he₁, Sym2.mem_mk_right _ _⟩)
    · rw [Walk.edges_map, List.mem_map] at he₂
      obtain ⟨e, -, he_eq⟩ := he₂
      have ekey : ∀ s : Sym2 (Fin G.girth), Sym2.map φ s = s(x, φ k) → False :=
        Sym2.ind fun i j he_eq ↦ by
          simp only [Sym2.map_mk, Sym2.eq_iff] at he_eq
          rcases he_eq with ⟨h, -⟩ | ⟨-, h⟩ <;> exact hx_out ⟨_, h⟩
      exact ekey e he_eq
  let r_path : G.Walk (φ k) x := (r.toPath : G.Walk (φ k) x)
  have hcyc : (Walk.cons hxk r_path).IsCycle :=
    (Walk.cons_isCycle_iff r_path hxk).mpr
      ⟨r.toPath.2, fun h ↦ hnot_edge (r.edges_toPath_subset_edges h)⟩
  have hg_le := hcyc.girth_le_length
  have hr_len : r_path.length ≤ p_G.length + d := by
    calc r_path.length ≤ r.length := r.length_bypass_le_length
      _ = p_G.length + (p_C.map φ.toHom).length := by
        rw [Walk.length_reverse, Walk.length_append]
      _ = p_G.length + d := by rw [Walk.length_map, hp_C_len]
  rw [Walk.length_cons] at hg_le
  omega

private noncomputable def girthBasisSet {G : SimpleGraph V} (hg4 : 4 ≤ G.girth)
    (φ : Copy (cycleGraph G.girth) G) : Set V :=
  (φ '' (cycleMixedBasis G.girth hg4 : Set (Fin G.girth))) ∪ (Set.range φ)ᶜ

private lemma notMem_girthBasisSet_iff {G : SimpleGraph V} (hg4 : 4 ≤ G.girth)
    (φ : Copy (cycleGraph G.girth) G) (x : V) :
    x ∉ girthBasisSet hg4 φ ↔
      ∃ i : Fin G.girth, i ∉ cycleMixedBasis G.girth hg4 ∧ φ i = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · simp only [girthBasisSet, Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_compl_iff,
      Set.mem_range] at hx
    push Not at hx
    obtain ⟨i, rfl⟩ := hx.2
    exact ⟨i, fun hi ↦ hx.1 i hi rfl, rfl⟩
  · rintro ⟨i, hi, rfl⟩ hmem
    rcases hmem with ⟨j, hj, hji⟩ | hout
    · exact hi (φ.injective hji ▸ hj)
    · exact hout ⟨i, rfl⟩

private lemma sep_ve_girthBasisSet {G : SimpleGraph V} (hG : ¬ G.IsAcyclic) (hg4 : 4 ≤ G.girth)
    (φ : Copy (cycleGraph G.girth) G) (v : V) (e : G.edgeSet) :
    ∃ w ∈ girthBasisSet hg4 φ, G.elemEDist w (.inl v) ≠ G.elemEDist w (.inr e) := by
  classical
  have mem_B : ∀ a ∈ cycleMixedBasis G.girth hg4, φ a ∈ girthBasisSet hg4 φ :=
    fun a ha ↦ Or.inl ⟨a, ha, rfl⟩
  rcases e with ⟨s, hs⟩
  have key : ∀ (a : Sym2 V) (hs : a ∈ G.edgeSet),
      ∃ w ∈ girthBasisSet hg4 φ, G.elemEDist w (.inl v) ≠ G.elemEDist w (.inr ⟨a, hs⟩) :=
    Sym2.ind fun x y hs ↦ by
      rw [mem_edgeSet] at hs
      by_cases hxS : x ∈ girthBasisSet hg4 φ
      · by_cases hxv : x = v
        · subst hxv
          by_cases hyS : y ∈ girthBasisSet hg4 φ
          · refine ⟨y, hyS, ?_⟩
            simp only [elemEDist_inl, elemEDist_inr, edgeEDist_mk, edist_self, min_zero]
            exact fun h ↦ G.ne_of_adj hs (edist_eq_zero_iff.mp h).symm
          · obtain ⟨k, hk, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ y).mp hyS
            by_cases hx_range : x ∈ Set.range φ
            · obtain ⟨i, rfl⟩ := hx_range
              have hadjC : (cycleGraph G.girth).Adj i k :=
                (adj_copy_cycleGraph_iff_of_girth hG φ i k).mp hs
              let eC : (cycleGraph G.girth).edgeSet := ⟨s(i, k), hadjC⟩
              obtain ⟨a, ha, hd⟩ := sep_cycle_subset hG hg4 φ (.inl i) (.inr eC) Sum.inl_ne_inr
              exact ⟨φ a, mem_B a ha, hd⟩
            · obtain ⟨a, ha, hd⟩ := sep_outside_vert_and_cycle_edge hG hg4 φ hx_range hk hs
              exact ⟨φ a, mem_B a ha, by simpa [elemEDist_inl, elemEDist_inr] using hd⟩
        · refine ⟨x, hxS, ?_⟩
          simp only [elemEDist_inl, elemEDist_inr, edgeEDist_mk, edist_self, zero_min]
          exact fun h ↦ hxv (edist_eq_zero_iff.mp h)
      · by_cases hyS : y ∈ girthBasisSet hg4 φ
        · by_cases hyv : y = v
          · subst hyv
            obtain ⟨k, hk, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ x).mp hxS
            by_cases hy_range : y ∈ Set.range φ
            · obtain ⟨i, rfl⟩ := hy_range
              have hadjC : (cycleGraph G.girth).Adj k i :=
                (adj_copy_cycleGraph_iff_of_girth hG φ k i).mp hs
              let eC : (cycleGraph G.girth).edgeSet := ⟨s(k, i), hadjC⟩
              obtain ⟨a, ha, hd⟩ := sep_cycle_subset hG hg4 φ (.inl i) (.inr eC) Sum.inl_ne_inr
              exact ⟨φ a, mem_B a ha, hd⟩
            · obtain ⟨a, ha, hd⟩ := sep_outside_vert_and_cycle_edge hG hg4 φ hy_range hk hs.symm
              refine ⟨φ a, mem_B a ha, ?_⟩
              simpa [elemEDist_inl, elemEDist_inr, Sym2.eq_swap] using hd
          · refine ⟨y, hyS, ?_⟩
            simp only [elemEDist_inl, elemEDist_inr, edgeEDist_mk, edist_self, min_zero]
            exact fun h ↦ hyv (edist_eq_zero_iff.mp h)
        · by_cases hvS : v ∈ girthBasisSet hg4 φ
          · refine ⟨v, hvS, ?_⟩
            simp only [elemEDist_inl, elemEDist_inr, edist_self]
            intro h
            rcases Sym2.mem_iff.mp (G.edgeEDist_eq_zero_iff.mp h.symm) with hvx | hvy
            · exact hxS (hvx ▸ hvS)
            · exact hyS (hvy ▸ hvS)
          · obtain ⟨kv, -, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ v).mp hvS
            obtain ⟨kx, -, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ x).mp hxS
            obtain ⟨ky, -, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ y).mp hyS
            have hadjC : (cycleGraph G.girth).Adj kx ky :=
              (adj_copy_cycleGraph_iff_of_girth hG φ kx ky).mp hs
            let eC : (cycleGraph G.girth).edgeSet := ⟨s(kx, ky), hadjC⟩
            obtain ⟨a, ha, hd⟩ := sep_cycle_subset hG hg4 φ (.inl kv) (.inr eC) Sum.inl_ne_inr
            exact ⟨φ a, mem_B a ha, hd⟩
  exact key s hs

private lemma sep_ee_shared_girthBasisSet {G : SimpleGraph V} (hG : ¬ G.IsAcyclic)
    (hg4 : 4 ≤ G.girth) (φ : Copy (cycleGraph G.girth) G) {u v₁ v₂ : V}
    (hv₁S : v₁ ∉ girthBasisSet hg4 φ) (hv₂S : v₂ ∉ girthBasisSet hg4 φ)
    (hadj₁ : G.Adj u v₁) (hadj₂ : G.Adj u v₂) (hv_ne : v₁ ≠ v₂) :
    ∃ w ∈ girthBasisSet hg4 φ, G.edgeEDist w s(u, v₁) ≠ G.edgeEDist w s(u, v₂) := by
  obtain ⟨j₁, hj₁, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ v₁).mp hv₁S
  obtain ⟨j₂, hj₂, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ v₂).mp hv₂S
  by_cases hu_range : u ∈ Set.range φ
  · obtain ⟨i, rfl⟩ := hu_range
    have hc₁ : (cycleGraph G.girth).Adj i j₁ :=
      (adj_copy_cycleGraph_iff_of_girth hG φ i j₁).mp hadj₁
    have hc₂ : (cycleGraph G.girth).Adj i j₂ :=
      (adj_copy_cycleGraph_iff_of_girth hG φ i j₂).mp hadj₂
    let eC₁ : (cycleGraph G.girth).edgeSet := ⟨s(i, j₁), hc₁⟩
    let eC₂ : (cycleGraph G.girth).edgeSet := ⟨s(i, j₂), hc₂⟩
    have heC_ne : (Sum.inr eC₁ : Fin G.girth ⊕ (cycleGraph G.girth).edgeSet) ≠ .inr eC₂ := by
      intro h
      have hsym := congrArg Subtype.val (Sum.inr.inj h)
      simp only [eC₁, eC₂, Sym2.eq_iff] at hsym
      rcases hsym with ⟨-, hj₁₂⟩ | ⟨hij₂, -⟩
      · exact hv_ne (congrArg φ hj₁₂)
      · exact (cycleGraph G.girth).loopless.irrefl i (hij₂ ▸ hc₂)
    obtain ⟨a, ha, hd⟩ := sep_cycle_subset hG hg4 φ (.inr eC₁) (.inr eC₂) heC_ne
    refine ⟨φ a, Or.inl ⟨a, ha, rfl⟩, ?_⟩
    simpa [mapCycleElem, elemEDist_inr, eC₁, eC₂, Sym2.map_mk, edgeEDist_mk] using hd
  · exact (hv_ne (congrArg φ
      (not_adj_two_outside_cycleBasis hg4 φ hu_range hj₁ hj₂ hadj₁ hadj₂))).elim

private lemma sep_ee_girthBasisSet {G : SimpleGraph V} (hG : ¬ G.IsAcyclic) (hg4 : 4 ≤ G.girth)
    (φ : Copy (cycleGraph G.girth) G) (e₁ e₂ : G.edgeSet) (hne : e₁ ≠ e₂) :
    ∃ w ∈ girthBasisSet hg4 φ, G.elemEDist w (.inr e₁) ≠ G.elemEDist w (.inr e₂) := by
  classical
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (Subtype.ext h)
  by_cases hex1 : ∃ w ∈ girthBasisSet hg4 φ, w ∈ s₁ ∧ w ∉ s₂
  · obtain ⟨w, hwS, hw1, hw2⟩ := hex1
    refine ⟨w, hwS, ?_⟩
    simp only [elemEDist_inr, (G.edgeEDist_eq_zero_iff).mpr hw1]
    exact fun h ↦ hw2 ((G.edgeEDist_eq_zero_iff).mp h.symm)
  · by_cases hex2 : ∃ w ∈ girthBasisSet hg4 φ, w ∈ s₂ ∧ w ∉ s₁
    · obtain ⟨w, hwS, hw2, hw1⟩ := hex2
      refine ⟨w, hwS, ?_⟩
      simp only [elemEDist_inr, (G.edgeEDist_eq_zero_iff).mpr hw2]
      exact fun h ↦ hw1 ((G.edgeEDist_eq_zero_iff).mp h)
    · push Not at hex1 hex2
      have key : ∀ (a₁ a₂ : Sym2 V) (hs₁ : a₁ ∈ G.edgeSet) (hs₂ : a₂ ∈ G.edgeSet),
          a₁ ≠ a₂ →
          (∀ w ∈ girthBasisSet hg4 φ, w ∈ a₁ → w ∈ a₂) →
          (∀ w ∈ girthBasisSet hg4 φ, w ∈ a₂ → w ∈ a₁) →
          ∃ w ∈ girthBasisSet hg4 φ,
            G.elemEDist w (.inr ⟨a₁, hs₁⟩) ≠ G.elemEDist w (.inr ⟨a₂, hs₂⟩) :=
        Sym2.ind fun x₁ y₁ ↦ Sym2.ind fun x₂ y₂ hs₁ hs₂ hs_ne hex1 hex2 ↦ by
          rw [mem_edgeSet] at hs₁ hs₂
          by_cases hx₁S : x₁ ∈ girthBasisSet hg4 φ <;> by_cases hy₁S : y₁ ∈ girthBasisSet hg4 φ
          · have hx₁₂ := hex1 x₁ hx₁S (Sym2.mem_mk_left _ _)
            have hy₁₂ := hex1 y₁ hy₁S (Sym2.mem_mk_right _ _)
            have heq_s : s(x₁, y₁) = s(x₂, y₂) := by
              rw [Sym2.mem_iff] at hx₁₂ hy₁₂
              rcases hx₁₂ with rfl | rfl <;> rcases hy₁₂ with h | h
              · exact (G.ne_of_adj hs₁ h.symm).elim
              · subst h; rfl
              · subst h; exact Sym2.eq_swap
              · exact (G.ne_of_adj hs₁ h.symm).elim
            exact (hs_ne heq_s).elim
          · rcases Sym2.mem_iff.mp (hex1 x₁ hx₁S (Sym2.mem_mk_left _ _)) with rfl | rfl
            · have hy₂S : y₂ ∉ girthBasisSet hg4 φ := fun h ↦ by
                rcases Sym2.mem_iff.mp (hex2 y₂ h (Sym2.mem_mk_right _ _)) with rfl | rfl
                · exact G.ne_of_adj hs₂ rfl
                · exact hy₁S h
              obtain ⟨w, hw, hd⟩ := sep_ee_shared_girthBasisSet hG hg4 φ hy₁S hy₂S hs₁ hs₂
                (fun h ↦ hs_ne (h ▸ rfl))
              exact ⟨w, hw, by simpa [elemEDist_inr] using hd⟩
            · have hx₂S : x₂ ∉ girthBasisSet hg4 φ := fun h ↦ by
                rcases Sym2.mem_iff.mp (hex2 x₂ h (Sym2.mem_mk_left _ _)) with rfl | rfl
                · exact G.ne_of_adj hs₂ rfl
                · exact hy₁S h
              obtain ⟨w, hw, hd⟩ := sep_ee_shared_girthBasisSet hG hg4 φ hy₁S hx₂S hs₁ hs₂.symm
                (fun h ↦ hs_ne (h ▸ Sym2.eq_swap))
              exact ⟨w, hw, by simpa [elemEDist_inr, Sym2.eq_swap] using hd⟩
          · rcases Sym2.mem_iff.mp (hex1 y₁ hy₁S (Sym2.mem_mk_right _ _)) with rfl | rfl
            · have hy₂S : y₂ ∉ girthBasisSet hg4 φ := fun h ↦ by
                rcases Sym2.mem_iff.mp (hex2 y₂ h (Sym2.mem_mk_right _ _)) with rfl | rfl
                · exact hx₁S h
                · exact G.ne_of_adj hs₂ rfl
              obtain ⟨w, hw, hd⟩ := sep_ee_shared_girthBasisSet hG hg4 φ hx₁S hy₂S hs₁.symm hs₂
                (fun h ↦ hs_ne (h ▸ Sym2.eq_swap))
              exact ⟨w, hw, by simpa [elemEDist_inr, Sym2.eq_swap] using hd⟩
            · have hx₂S : x₂ ∉ girthBasisSet hg4 φ := fun h ↦ by
                rcases Sym2.mem_iff.mp (hex2 x₂ h (Sym2.mem_mk_left _ _)) with rfl | rfl
                · exact hx₁S h
                · exact G.ne_of_adj hs₂ rfl
              obtain ⟨w, hw, hd⟩ := sep_ee_shared_girthBasisSet hG hg4 φ hx₁S hx₂S hs₁.symm hs₂.symm
                (fun h ↦ hs_ne (h ▸ rfl))
              exact ⟨w, hw, by simpa [elemEDist_inr, Sym2.eq_swap] using hd⟩
          · have hx₂S : x₂ ∉ girthBasisSet hg4 φ := fun h ↦ by
              rcases Sym2.mem_iff.mp (hex2 x₂ h (Sym2.mem_mk_left _ _)) with rfl | rfl <;>
                exact absurd h (by assumption)
            have hy₂S : y₂ ∉ girthBasisSet hg4 φ := fun h ↦ by
              rcases Sym2.mem_iff.mp (hex2 y₂ h (Sym2.mem_mk_right _ _)) with rfl | rfl <;>
                exact absurd h (by assumption)
            obtain ⟨ix₁, -, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ x₁).mp hx₁S
            obtain ⟨iy₁, -, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ y₁).mp hy₁S
            obtain ⟨ix₂, -, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ x₂).mp hx₂S
            obtain ⟨iy₂, -, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ y₂).mp hy₂S
            have hc₁ : (cycleGraph G.girth).Adj ix₁ iy₁ :=
              (adj_copy_cycleGraph_iff_of_girth hG φ ix₁ iy₁).mp hs₁
            have hc₂ : (cycleGraph G.girth).Adj ix₂ iy₂ :=
              (adj_copy_cycleGraph_iff_of_girth hG φ ix₂ iy₂).mp hs₂
            let eC₁ : (cycleGraph G.girth).edgeSet := ⟨s(ix₁, iy₁), hc₁⟩
            let eC₂ : (cycleGraph G.girth).edgeSet := ⟨s(ix₂, iy₂), hc₂⟩
            have heC_ne :
                (Sum.inr eC₁ : Fin G.girth ⊕ (cycleGraph G.girth).edgeSet) ≠ .inr eC₂ := by
              intro h
              have hsym := congrArg Subtype.val (Sum.inr.inj h)
              simp only [eC₁, eC₂] at hsym
              exact hs_ne (by simpa using congrArg (Sym2.map φ) hsym)
            obtain ⟨a, ha, hd⟩ := sep_cycle_subset hG hg4 φ (.inr eC₁) (.inr eC₂) heC_ne
            exact ⟨φ a, Or.inl ⟨a, ha, rfl⟩, hd⟩
      exact key s₁ s₂ hs₁ hs₂ hs_ne hex1 hex2

/-- **Girth upper bound for mixed metric dimension**: every finite simple graph `G` containing a
cycle (`¬ G.IsAcyclic`) satisfies `G.mixedMetricDim ≤ Fintype.card V - G.girth + 3`. -/
theorem mixedMetricDim_le_card_sub_girth_add_three [Fintype V] {G : SimpleGraph V}
    (hG : ¬ G.IsAcyclic) : G.mixedMetricDim ≤ Fintype.card V - G.girth + 3 := by
  classical
  have hg3 : 3 ≤ G.girth := three_le_girth hG
  by_cases hg4 : 4 ≤ G.girth
  · obtain ⟨v₀, c, hc, hg_eq⟩ := exists_girth_eq_length.mpr hG
    obtain ⟨φ⟩ := (cycleGraph_isContained_iff (by omega : 2 < G.girth)).mpr
      ⟨v₀, c, hc, hg_eq.symm⟩
    let Cset : Finset V := Finset.univ.map ⟨φ, φ.injective⟩
    let Bset : Finset V := (cycleMixedBasis G.girth hg4).map ⟨φ, φ.injective⟩
    let S : Finset V := Bset ∪ (Finset.univ \ Cset)
    have hBC : Bset ⊆ Cset := Finset.map_subset_map.mpr (Finset.subset_univ _)
    have hCcard : Cset.card = G.girth := by simp [Cset]
    have hC_le : G.girth ≤ Fintype.card V := hCcard ▸ Cset.card_le_univ
    have hScard : S.card = Fintype.card V - G.girth + 3 := by
      have hdisj : Disjoint Bset (Finset.univ \ Cset) :=
        Finset.disjoint_left.mpr fun x hxB hxC ↦ (Finset.mem_sdiff.mp hxC).2 (hBC hxB)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, card_cycleMixedBasis hg4,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hCcard]
      omega
    have hScoe : (S : Set V) = girthBasisSet hg4 φ := by
      ext x
      simp [S, Bset, Cset, girthBasisSet]
    suffices hgen : G.IsMixedMetricGenerator (girthBasisSet hg4 φ) from
      (mixedMetricDim_le_of_isMixedMetricGenerator (hScoe ▸ hgen)).trans_eq hScard
    rintro (u | e₁) (v | e₂) hne
    · have huv : u ≠ v := fun h ↦ hne (h ▸ rfl)
      by_cases huS : u ∈ girthBasisSet hg4 φ
      · refine ⟨u, huS, ?_⟩
        simp only [elemEDist_inl, edist_self]
        exact fun h ↦ huv (edist_eq_zero_iff.mp h.symm)
      · by_cases hvS : v ∈ girthBasisSet hg4 φ
        · refine ⟨v, hvS, ?_⟩
          simp only [elemEDist_inl, edist_self]
          exact fun h ↦ huv (edist_eq_zero_iff.mp h).symm
        · obtain ⟨ku, -, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ u).mp huS
          obtain ⟨kv, -, rfl⟩ := (notMem_girthBasisSet_iff hg4 φ v).mp hvS
          have hneC : (Sum.inl ku : Fin G.girth ⊕ (cycleGraph G.girth).edgeSet) ≠ .inl kv :=
            fun h ↦ huv (congrArg φ (Sum.inl.inj h))
          obtain ⟨a, ha, hd⟩ := sep_cycle_subset hG hg4 φ (.inl ku) (.inl kv) hneC
          exact ⟨φ a, Or.inl ⟨a, ha, rfl⟩, hd⟩
    · exact sep_ve_girthBasisSet hG hg4 φ u e₂
    · obtain ⟨w, hw, hd⟩ := sep_ve_girthBasisSet hG hg4 φ v e₁
      exact ⟨w, hw, hd.symm⟩
    · exact sep_ee_girthBasisSet hG hg4 φ e₁ e₂ (fun h ↦ hne (h ▸ rfl))
  · have hg_eq3 : G.girth = 3 := by omega
    have hV3 : 3 ≤ Fintype.card V := by
      obtain ⟨v₀, c, hc, hg_eq⟩ := exists_girth_eq_length.mpr hG
      obtain ⟨φ⟩ := (cycleGraph_isContained_iff (by omega : 2 < G.girth)).mpr
        ⟨v₀, c, hc, hg_eq.symm⟩
      calc 3 = G.girth := hg_eq3.symm
        _ = Fintype.card (Fin G.girth) := (Fintype.card_fin _).symm
        _ ≤ Fintype.card V := Fintype.card_le_of_injective φ φ.injective
    calc G.mixedMetricDim ≤ Fintype.card V := G.mixedMetricDim_le_card
      _ = Fintype.card V - G.girth + 3 := by omega

end GirthUpperBound

/-! ### 3. Sharpness families for the girth upper bound -/

section GirthSharpness

/-- **Sharpness of the girth bound on cycle graphs**: for `3 ≤ n`,
`(cycleGraph n).mixedMetricDim = Fintype.card (Fin n) - (cycleGraph n).girth + 3`. -/
theorem mixedMetricDim_eq_card_sub_girth_add_three_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).mixedMetricDim = Fintype.card (Fin n) - (cycleGraph n).girth + 3 := by
  rw [mixedMetricDim_cycleGraph hn, Fintype.card_fin, girth_cycleGraph_of_three_le hn]
  omega

/-- **Sharpness of the girth bound on complete graphs**: for any finite type `V` with
`3 ≤ Fintype.card V`, `(⊤ : SimpleGraph V).mixedMetricDim` attains `|V| - girth + 3`. -/
theorem mixedMetricDim_eq_card_sub_girth_add_three_top {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).mixedMetricDim =
      Fintype.card V - (⊤ : SimpleGraph V).girth + 3 := by
  have hecard : 3 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hV
  rw [girth_top hecard]
  have hmax : ∀ v : V, ∃ u : V, (⊤ : SimpleGraph V).IsMaximalNeighbor u v := fun v ↦ by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, huv⟩ := exists_ne v
    refine ⟨u, ?_⟩
    rw [isMaximalNeighbor_def]
    refine ⟨huv.symm, fun x _ ↦ ?_⟩
    by_cases hxu : x = u
    · exact Or.inl hxu
    · exact Or.inr (Ne.symm hxu)
  rw [(mixedMetricDim_eq_card_iff_forall_exists_isMaximalNeighbor _).mpr hmax]
  omega

/-- Every complete bipartite graph `completeBipartiteGraph α β` with `2 ≤ Fintype.card α`
and `2 ≤ Fintype.card β` is non-acyclic and has girth `4`. -/
theorem girth_completeBipartiteGraph_of_two_le {α β : Type*} [Fintype α] [Fintype β]
    (hα : 2 ≤ Fintype.card α) (hβ : 2 ≤ Fintype.card β) :
    ¬ (completeBipartiteGraph α β).IsAcyclic ∧ (completeBipartiteGraph α β).girth = 4 := by
  have hntα : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hntβ : Nontrivial β := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne α
  obtain ⟨b₀, b₁, hb⟩ := exists_pair_ne β
  let p0 : α ⊕ β := .inl a₀
  let p1 : α ⊕ β := .inr b₀
  let p2 : α ⊕ β := .inl a₁
  let p3 : α ⊕ β := .inr b₁
  have h01 : (completeBipartiteGraph α β).Adj p0 p1 := Or.inl ⟨rfl, rfl⟩
  have h12 : (completeBipartiteGraph α β).Adj p1 p2 := Or.inr ⟨rfl, rfl⟩
  have h23 : (completeBipartiteGraph α β).Adj p2 p3 := Or.inl ⟨rfl, rfl⟩
  have h30 : (completeBipartiteGraph α β).Adj p3 p0 := Or.inr ⟨rfl, rfl⟩
  have hpath : (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil))).IsPath := by
    rw [Walk.isPath_def]
    simp [p0, p1, p2, p3, ha.symm, hb]
  have hcyc : (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))).IsCycle := by
    refine (Walk.cons_isCycle_iff _ h01).mpr ⟨hpath, ?_⟩
    intro hedge
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hedge
    rcases hedge with h | h | h
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Sum.inl_ne_inr h1
      · exact ha (Sum.inl.inj h1)
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact ha (Sum.inl.inj h1)
      · exact Sum.inl_ne_inr h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Sum.inl_ne_inr h1
      · exact hb (Sum.inr.inj h2)
  have hnot_acyc : ¬ (completeBipartiteGraph α β).IsAcyclic := fun h ↦ h _ hcyc
  refine ⟨hnot_acyc, le_antisymm ?_ ?_⟩
  · exact hcyc.girth_le_length
  · have hg3 := three_le_girth hnot_acyc
    by_contra hlt4
    have hg_eq3 : (completeBipartiteGraph α β).girth = 3 := by omega
    obtain ⟨v, w, hw, hlen⟩ := exists_girth_eq_length.mpr hnot_acyc
    rw [hg_eq3] at hlen
    cases w with
    | nil => simp at hlen
    | @cons _ x _ hvx w1 =>
      cases w1 with
      | nil => simp at hlen
      | @cons _ y _ hxy w2 =>
        cases w2 with
        | nil => simp at hlen
        | @cons _ z _ hyz w3 =>
          cases w3 with
          | nil =>
            rcases v with a | b <;> rcases x with a' | b' <;> rcases y with a'' | b'' <;>
              simp [completeBipartiteGraph_adj] at hvx hxy hyz
          | cons _ _ => simp at hlen

/-- **Sharpness of the girth bound on `K_{2, t}`**: for finite types `α` and `β` with
`Fintype.card α = 2` and `2 ≤ Fintype.card β`,
`(completeBipartiteGraph α β).mixedMetricDim` attains `|α ⊕ β| - girth + 3`. -/
theorem mixedMetricDim_eq_card_sub_girth_add_three_completeBipartiteGraph_two {α β : Type*}
    [Fintype α] [Fintype β] (hα : Fintype.card α = 2) (hβ : 2 ≤ Fintype.card β) :
    (completeBipartiteGraph α β).mixedMetricDim =
      Fintype.card (α ⊕ β) - (completeBipartiteGraph α β).girth + 3 := by
  rw [mixedMetricDim_completeBipartiteGraph_two_left hα hβ,
    (girth_completeBipartiteGraph_of_two_le (by omega) hβ).2, Fintype.card_sum, hα]
  omega

/-- Every finite connected graph `G` of order `3 ≤ Fintype.card V` in which every vertex has a
maximal neighbor contains a triangle and therefore satisfies `¬ G.IsAcyclic` and `G.girth = 3`. -/
theorem Connected.girth_eq_three_of_forall_exists_isMaximalNeighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hV : 3 ≤ Fintype.card V)
    (hmax : ∀ v : V, ∃ u : V, G.IsMaximalNeighbor u v) :
    ¬ G.IsAcyclic ∧ G.girth = 3 := by
  classical
  have hex_tri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
    obtain ⟨v₀⟩ : Nonempty V := hconn.nonempty
    obtain ⟨u₀, hmax₀⟩ := hmax v₀
    rw [isMaximalNeighbor_def] at hmax₀
    rcases hmax₀ with ⟨hv₀u₀, hsub₀⟩
    obtain ⟨w₀, hmax₁⟩ := hmax u₀
    rw [isMaximalNeighbor_def] at hmax₁
    rcases hmax₁ with ⟨hu₀w₀, hsub₁⟩
    by_cases hw₀v₀ : w₀ = v₀
    · subst w₀
      have hlt : ({v₀, u₀} : Finset V).card < (Finset.univ : Finset V).card := by
        have h2 := Finset.card_le_two (a := v₀) (b := u₀)
        rw [Finset.card_univ]; omega
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨d, _, ha, hb⟩ := ((hconn v₀ z).some).exists_boundary_dart
        ({v₀, u₀} : Set V) (by simp) (by simpa using hz)
      have hhb : d.snd ≠ v₀ ∧ d.snd ≠ u₀ := by simpa [not_or] using hb
      rcases ha with rfl | ha_u
      · rcases hsub₀ d.snd d.adj with h1 | h2
        · exact (hhb.2 h1).elim
        · exact ⟨d.fst, u₀, d.snd, hv₀u₀, h2, d.adj.symm⟩
      · rw [Set.mem_singleton_iff] at ha_u
        rcases hsub₁ d.snd (ha_u ▸ d.adj) with h1 | h2
        · exact (hhb.1 h1).elim
        · exact ⟨u₀, v₀, d.snd, hu₀w₀, h2, ha_u ▸ d.adj.symm⟩
    · rcases hsub₁ v₀ hv₀u₀.symm with h1 | h2
      · exact (hw₀v₀ h1.symm).elim
      · exact ⟨v₀, u₀, w₀, hv₀u₀, hu₀w₀, h2⟩
  obtain ⟨a, b, c, hab, hbc, hca⟩ := hex_tri
  have hpath : (Walk.cons hbc (Walk.cons hca Walk.nil)).IsPath := by
    rw [Walk.isPath_def]
    simp [G.ne_of_adj hbc, G.ne_of_adj hab.symm, G.ne_of_adj hca]
  have hcyc : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle := by
    refine (Walk.cons_isCycle_iff _ hab).mpr ⟨hpath, ?_⟩
    intro hedge
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hedge
    rcases hedge with h | h
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact G.ne_of_adj hab h1
      · exact G.ne_of_adj hca h1.symm
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact G.ne_of_adj hca h1.symm
      · exact G.ne_of_adj hbc h2
  have hnot_acyc : ¬ G.IsAcyclic := fun h ↦ h _ hcyc
  exact ⟨hnot_acyc, le_antisymm hcyc.girth_le_length (three_le_girth hnot_acyc)⟩

/-- **Sharpness of the girth bound on connected graphs where every vertex has a maximal neighbor**:
for any finite connected graph `G` with `3 ≤ Fintype.card V` and
`∀ v, ∃ u, G.IsMaximalNeighbor u v`, `G.mixedMetricDim = Fintype.card V - G.girth + 3`. -/
theorem Connected.mixedMetricDim_eq_card_sub_girth_add_three_of_isMaximalNeighbor
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hV : 3 ≤ Fintype.card V) (hmax : ∀ v : V, ∃ u : V, G.IsMaximalNeighbor u v) :
    G.mixedMetricDim = Fintype.card V - G.girth + 3 := by
  rw [(mixedMetricDim_eq_card_iff_forall_exists_isMaximalNeighbor G).mpr hmax,
    (hconn.girth_eq_three_of_forall_exists_isMaximalNeighbor hV hmax).2]
  omega

end GirthSharpness

end SimpleGraph
