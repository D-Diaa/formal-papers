module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.DegreeChoosability

/-!
# Brooks' List-Coloring Theorem via Gallai Trees

This module derives Brooks' list-coloring theorem (Vizing 1976; Erdős–Rubin–Taylor 1979) from the
Erdős–Rubin–Taylor degree-choosability characterization and the greedy list-coloring lemma:

1. A finite connected `d`-regular graph that is neither complete nor an odd cycle is not a Gallai
   tree
   (`SimpleGraph.Connected.not_isGallaiTree_of_isRegularOfDegree_of_ne_top_of_not_isOddCycle`).
2. Consequently, any finite connected graph `G` that is neither complete nor an odd cycle admits
   an `L`-list coloring whenever every vertex has degree at most `k ≤ (L v).card`
   (`SimpleGraph.Connected.hasListColoring_of_forall_degree_le`), and in particular whenever
   `G.maxDegree ≤ (L v).card` for all vertices `v`
   (`SimpleGraph.Connected.hasListColoring_of_maxDegree`).
3. Concrete sharpness and non-vacuity witnesses under standard Lean axioms for `cycleGraph 4`
   (`2`-choosable), `cycleGraph 5` (sharpness of `¬ G.IsOddCycle`), `completeGraph (Fin 4)`
   (sharpness of `G ≠ ⊤`), and `completeBipartiteGraph (Fin 3) (Fin 3)` (`3`-choosability at
   maximum degree `3`).

## Main declarations

- **Non-Gallai-tree theorem for regular graphs**:
  `SimpleGraph.Connected.not_isGallaiTree_of_isRegularOfDegree_of_ne_top_of_not_isOddCycle`.
- **Brooks' list-coloring theorem**:
  `SimpleGraph.Connected.hasListColoring_of_forall_degree_le`,
  `SimpleGraph.Connected.hasListColoring_of_maxDegree`.
- **Sharpness and non-vacuity witnesses**:
  `SimpleGraph.hasListColoring_cycleGraph_four`,
  `SimpleGraph.not_hasListColoring_cycleGraph_five`,
  `SimpleGraph.not_hasListColoring_completeGraph_four`,
  `SimpleGraph.hasListColoring_completeBipartiteGraph_fin_three_three`.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Regular Non-Complete Non-Odd-Cycle Graphs Are Not Gallai Trees -/

section RegularNonGallaiTree

variable {V : Type*}

private lemma eq_top_of_connected_of_forall_degree_le_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ 1) : G = ⊤ := by
  classical
  rw [eq_top_iff]
  intro u v huv
  obtain ⟨p⟩ := hconn u v
  let q := p.bypass
  have hnd : q.support.Nodup := p.bypass_isPath.support_nodup
  revert hnd
  cases q with
  | nil => exact fun _ ↦ (huv rfl).elim
  | @cons _ b _ hab r =>
    cases r with
    | nil => exact fun _ ↦ hab
    | @cons _ c _ hbc r' =>
      intro hnd
      exfalso
      have huc : u ≠ c := fun h ↦ by
        rw [Walk.support_cons, List.nodup_cons] at hnd
        subst h
        exact hnd.1 (List.mem_cons_of_mem b r'.start_mem_support)
      have hsub : ({u, c} : Finset V) ⊆ G.neighborFinset b := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact (mem_neighborFinset G b _).mpr hab.symm
        · rcases Finset.mem_singleton.mp hz' with rfl
          exact (mem_neighborFinset G b _).mpr hbc
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair huc, card_neighborFinset_eq_degree] at hle
      have := hdeg b
      omega

private lemma degree_induce_eq_of_forall_adj_mem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Set V} [Fintype B] (w : B) (hmem : ∀ y, G.Adj w.1 y → y ∈ B) :
    (G.induce B).degree w = G.degree w.1 := by
  let emb : B ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ((G.induce B).neighborFinset w).map emb = G.neighborFinset w.1 := by
    ext y
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset,
      Subtype.exists]
    exact ⟨fun ⟨_, _, ha, hy⟩ ↦ hy ▸ ha, fun hy ↦ ⟨y, hmem y hy, hy, rfl⟩⟩
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map emb, hmap, card_neighborFinset_eq_degree]

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {B : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ B) (hb : b ∉ B) :
    ∃ x ∈ B, ∃ z ∉ B, G.Adj x z := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj q ih =>
    by_cases hv : v ∈ B
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

/-- A finite connected `d`-regular simple graph that is neither complete nor an odd cycle is not
a Gallai tree. -/
theorem Connected.not_isGallaiTree_of_isRegularOfDegree_of_ne_top_of_not_isOddCycle
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d)
    (hntop : G ≠ ⊤) (hnodd : ¬ G.IsOddCycle) : ¬ G.IsGallaiTree := by
  classical
  rcases (by omega : d ≤ 1 ∨ d = 2 ∨ 3 ≤ d) with hd1 | rfl | hd3
  · exact (hntop (eq_top_of_connected_of_forall_degree_le_one hconn
      fun v ↦ (hreg v).le.trans hd1)).elim
  · intro hgt
    obtain ⟨n, hn3, ⟨e⟩⟩ :=
      connected_and_isRegularOfDegree_two_iff_nonempty_iso_cycleGraph.mp ⟨hconn, hreg⟩
    have hcyc_gt : (cycleGraph n).IsGallaiTree := e.isGallaiTree_iff.mp hgt
    have hB : (cycleGraph n).IsBlock Set.univ := (isBlock_cycleGraph_iff hn3).mpr rfl
    rcases isGallaiForest_iff.mp hcyc_gt.2 Set.univ hB with hcl | hodd
    · apply hntop
      rw [eq_top_iff]
      intro u v huv
      exact e.map_rel_iff.mp
        (hcl (Set.mem_univ (e u)) (Set.mem_univ (e v)) (e.injective.ne huv))
    · exact hnodd (e.isOddCycle_iff.mpr (((cycleGraph n).induceUnivIso.isOddCycle_iff).mp hodd))
  · intro hgt
    by_cases hcut : ∃ v, G.IsCutVertex v
    · obtain ⟨B, -, -, hB, -, ⟨c, ⟨hcB, hc_cut⟩, huniq⟩, -⟩ :=
        exists_two_endblocks_of_exists_isCutVertex hconn hcut
      have huniq' : ∀ v ∈ B, G.IsCutVertex v → v = c := fun v hv hc ↦ huniq v ⟨hv, hc⟩
      have : Nontrivial V := by
        obtain ⟨v₀, _⟩ := hcut
        obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
          (by rw [card_neighborFinset_eq_degree, hreg v₀]; omega : 0 < (G.neighborFinset v₀).card)
        exact ⟨⟨v₀, w₀, ((mem_neighborFinset G v₀ w₀).mp hw₀).ne⟩⟩
      obtain ⟨w, hwB, hwc⟩ := (hB.nontrivial_of_connected hconn).exists_ne c
      have hw_ncut : ¬ G.IsCutVertex w := fun hc ↦ hwc (huniq' w hwB hc)
      have hw_nbr : ∀ y, G.Adj w y → y ∈ B := fun y hy ↦
        forall_adj_mem_isBlock_of_not_isCutVertex hB hwB hw_ncut hy
      have hw_deg : (G.induce B).degree ⟨w, hwB⟩ = d := by
        rw [degree_induce_eq_of_forall_adj_mem ⟨w, hwB⟩ hw_nbr, hreg w]
      have hB_ne_univ : B ≠ Set.univ := fun hBu ↦ by
        let iso : G.induce B ≃g G :=
          { toFun := Subtype.val
            invFun := fun v ↦ ⟨v, hBu ▸ Set.mem_univ v⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        exact hB.not_isCutVertex ⟨c, hcB⟩ ((iso.isCutVertex_iff (v := ⟨c, hcB⟩)).mp hc_cut)
      obtain ⟨y, hyB⟩ : ∃ y : V, y ∉ B := by
        by_contra hall
        push Not at hall
        exact hB_ne_univ (Set.eq_univ_of_forall hall)
      obtain ⟨p⟩ := hconn c y
      obtain ⟨x, hxB, z, hzB, hxz⟩ := exists_adj_mem_notMem_of_walk p hcB hyB
      have hxc : x = c := huniq' x hxB <| by_contra fun hnc ↦
        hzB (forall_adj_mem_isBlock_of_not_isCutVertex hB hxB hnc hxz)
      have hcz : G.Adj c z := hxc ▸ hxz
      rcases isGallaiForest_iff.mp hgt.2 B hB with hcl | hodd
      · let B_fin : Finset V := Finset.univ.filter (· ∈ B)
        have hw_fin : w ∈ B_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwB⟩
        have hc_fin : c ∈ B_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcB⟩
        have hz_not : z ∉ B_fin.erase c := fun h ↦
          hzB (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
        have hsub_w : G.neighborFinset w ⊆ B_fin.erase w := fun u hu ↦
          Finset.mem_erase.mpr ⟨((mem_neighborFinset G w u).mp hu).ne',
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ u, hw_nbr u ((mem_neighborFinset G w u).mp hu)⟩⟩
        have hsub_c : insert z (B_fin.erase c) ⊆ G.neighborFinset c := fun u hu ↦ by
          rcases Finset.mem_insert.mp hu with huz | hu'
          · exact (mem_neighborFinset G c u).mpr (huz ▸ hcz)
          · have hu_ne : u ≠ c := (Finset.mem_erase.mp hu').1
            have huB : u ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu')).2
            exact (mem_neighborFinset G c u).mpr (hcl hcB huB hu_ne.symm)
        have hcard_w := Finset.card_le_card hsub_w
        have hcard_c := Finset.card_le_card hsub_c
        rw [card_neighborFinset_eq_degree, hreg w, Finset.card_erase_of_mem hw_fin] at hcard_w
        rw [Finset.card_insert_of_notMem hz_not, Finset.card_erase_of_mem hc_fin,
          card_neighborFinset_eq_degree, hreg c] at hcard_c
        omega
      · obtain ⟨k, hk3, -, ⟨e⟩⟩ := isOddCycle_iff.mp hodd
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
        have hdeg2 : (G.induce B).degree ⟨w, hwB⟩ = 2 := by
          rw [← e.degree_eq ⟨w, hwB⟩, cycleGraph_degree_three_le]
        omega
    · push Not at hcut
      have hB : G.IsBlock Set.univ := isBlock_univ_of_forall_not_isCutVertex hconn hcut
      rcases isGallaiForest_iff.mp hgt.2 Set.univ hB with hcl | hodd
      · exact hntop (eq_top_iff.mpr fun u v huv ↦ hcl (Set.mem_univ u) (Set.mem_univ v) huv)
      · exact hnodd ((G.induceUnivIso.isOddCycle_iff).mp hodd)

end RegularNonGallaiTree

/-! ### 2. Brooks' List-Coloring Theorem -/

section BrooksListColoring

variable {V α : Type*}

/-- **Brooks' list-coloring theorem** (degree-bound form): a finite connected simple graph `G`
that is neither complete nor an odd cycle admits an `L`-list coloring whenever
`G.degree v ≤ k ≤ (L v).card` for all vertices `v`. -/
theorem Connected.hasListColoring_of_forall_degree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {k : ℕ} (hconn : G.Connected)
    (hntop : G ≠ ⊤) (hnodd : ¬ G.IsOddCycle)
    (hdeg : ∀ v : V, G.degree v ≤ k) (hL : ∀ v : V, k ≤ (L v).card) :
    G.HasListColoring L := by
  by_cases hreg : G.IsRegularOfDegree k
  · have hng : ¬ G.IsGallaiTree :=
      hconn.not_isGallaiTree_of_isRegularOfDegree_of_ne_top_of_not_isOddCycle hreg hntop hnodd
    exact hasListColoring_of_connected_of_not_isGallaiTree hconn hng
      fun v ↦ (hdeg v).trans (hL v)
  · rw [IsRegularOfDegree] at hreg
    push Not at hreg
    obtain ⟨r, hr_ne⟩ := hreg
    have hr_lt : G.degree r < (L r).card :=
      lt_of_lt_of_le (lt_of_le_of_ne (hdeg r) hr_ne) (hL r)
    exact hasListColoring_of_connected_of_exists_degree_lt hconn
      (fun v ↦ (hdeg v).trans (hL v)) ⟨r, hr_lt⟩

/-- **Brooks' list-coloring theorem** (maximum-degree form): a finite connected simple graph `G`
that is neither complete nor an odd cycle admits an `L`-list coloring whenever
`G.maxDegree ≤ (L v).card` for all vertices `v`. -/
theorem Connected.hasListColoring_of_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected)
    (hntop : G ≠ ⊤) (hnodd : ¬ G.IsOddCycle)
    (hmax : ∀ v : V, G.maxDegree ≤ (L v).card) :
    G.HasListColoring L :=
  hconn.hasListColoring_of_forall_degree_le hntop hnodd G.degree_le_maxDegree hmax

end BrooksListColoring

/-! ### 3. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness for Brooks' list-coloring theorem at maximum degree `2`: `cycleGraph 4`
admits an `L`-list coloring for any assignment `L` of lists of size at least `2`. -/
theorem hasListColoring_cycleGraph_four {α : Type*} {L : Fin 4 → Finset α}
    (hL : ∀ v : Fin 4, 2 ≤ (L v).card) : (cycleGraph 4).HasListColoring L := by
  refine connected_cycleGraph_four.hasListColoring_of_maxDegree
    (cycleGraph_eq_top_iff.not.mpr (by decide)) not_isOddCycle_cycleGraph_four fun v ↦ ?_
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun w ↦ cycleGraph_degree_three_le (n := 1)
  rw [hreg.maxDegree_eq]
  exact hL v

/-- Sharpness of the `¬ G.IsOddCycle` hypothesis: `cycleGraph 5` is connected, `2`-regular, and
not complete, yet admits no `{0, 1}`-list coloring. -/
theorem not_hasListColoring_cycleGraph_five :
    ¬ (cycleGraph 5).HasListColoring (fun _ : Fin 5 ↦ ({0, 1} : Finset ℕ)) := by
  rintro ⟨c, hc⟩
  have hcol : (cycleGraph 5).Colorable 2 := by
    refine ⟨Coloring.mk (fun v ↦ if c v = 0 then 0 else 1) fun {u v} huv heq ↦ c.valid huv ?_⟩
    rcases Finset.mem_insert.mp (hc u) with hu | hu <;>
      rcases Finset.mem_insert.mp (hc v) with hv | hv <;>
      simp_all [Finset.mem_singleton]
  exact not_colorable_cycleGraph_five_two hcol

/-- Sharpness of the `G ≠ ⊤` hypothesis: `completeGraph (Fin 4)` is connected, `3`-regular, and
not an odd cycle, yet admits no `{0, 1, 2}`-list coloring. -/
theorem not_hasListColoring_completeGraph_four :
    ¬ (completeGraph (Fin 4)).HasListColoring (fun _ : Fin 4 ↦ ({0, 1, 2} : Finset ℕ)) := by
  rintro ⟨c, hc⟩
  have hinj : Function.Injective c := fun x y hxy ↦
    by_contra fun hne ↦ c.valid (by simp [hne]) hxy
  have hle := Finset.card_le_card (s := Finset.univ.image c) (t := ({0, 1, 2} : Finset ℕ))
    fun z hz ↦ by obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hz; exact hc v
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
  revert hle
  decide

/-- Positive non-vacuity witness at maximum degree `3`: `completeBipartiteGraph (Fin 3) (Fin 3)`
is connected, `3`-regular, neither complete nor an odd cycle, and `3`-choosable. -/
theorem hasListColoring_completeBipartiteGraph_fin_three_three {α : Type*}
    {L : Fin 3 ⊕ Fin 3 → Finset α} (hL : ∀ v, 3 ≤ (L v).card) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).HasListColoring L := by
  classical
  have hconn : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
    have hto : ∀ v : Fin 3 ⊕ Fin 3,
        (completeBipartiteGraph (Fin 3) (Fin 3)).Reachable v (Sum.inl 0) := by
      rintro (x | y)
      · exact (Adj.reachable (by simp :
          (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl x) (Sum.inr 0))).trans
          (Adj.reachable (by simp :
            (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr 0) (Sum.inl 0)))
      · exact Adj.reachable (by simp :
          (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr y) (Sum.inl 0))
    exact Connected.mk fun u v ↦ (hto u).trans (hto v).symm
  have hntop : completeBipartiteGraph (Fin 3) (Fin 3) ≠ ⊤ := fun htop ↦ by
    have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inl 1) := by
      rw [htop]
      simp
    simp at hadj
  have hnodd : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsOddCycle := fun hodd ↦ by
    obtain ⟨-, hr⟩ := hodd.card_odd_and_three_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hr
    exact (by decide : ¬ Odd (3 + 3)) hr
  refine hconn.hasListColoring_of_forall_degree_le (k := 3) hntop hnodd (fun v ↦ ?_) hL
  rcases v with x | y
  · have hsub : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inl x) ⊆
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := fun z hz ↦ by
      rcases z with a | b
      · have hmem := (mem_neighborFinset _ _ _).mp hz
        simp at hmem
      · exact Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_map _).le
    simpa [card_neighborFinset_eq_degree] using hle
  · have hsub : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inr y) ⊆
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := fun z hz ↦ by
      rcases z with a | b
      · exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
      · have hmem := (mem_neighborFinset _ _ _).mp hz
        simp at hmem
    have hle := (Finset.card_le_card hsub).trans (Finset.card_map _).le
    simpa [card_neighborFinset_eq_degree] using hle

end Witnesses

end SimpleGraph
