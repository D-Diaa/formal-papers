module

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
public import PaperLib.Combinatorics.MinDegreeThreshold.Basic

import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic

/-!
# General Andrásfai–Erdős–Sós Theorem and Hajnal–Kneser Clique Chromatic Thresholds

This module establishes the standard Lean axioms extremal degree and chromatic-threshold theory for
cliques:
1. **Turán minimum-degree bound for `K_m`-free graphs**: every finite nonempty `K_m`-free graph `G`
   (`1 ≤ m`) has a vertex `u` satisfying `(m - 1) * G.degree u ≤ (m - 2) * Fintype.card V`, hence
   `(m - 1) * G.minDegree ≤ (m - 2) * Fintype.card V`.
2. **General Andrásfai–Erdős–Sós theorem for all cliques**: every finite `K_{r + 1}`-free graph `G`
   (`1 ≤ r`) with `((3 * r - 4) / (3 * r - 1)) * Fintype.card V < G.minDegree` is `r`-colorable
   (equivalently, every `K_s`-free graph with `2 ≤ s` and
   `((3 * s - 7) / (3 * s - 4)) * Fintype.card V < G.minDegree` is `(s - 1)`-colorable), yielding
   the upper bound `δ_χ(K_s) ≤ (3 * s - 7) / (3 * s - 4)` (`3 ≤ s`) and sharpness at `cycleGraph 5`.
3. **Hajnal–Kneser chromatic-threshold lower bound**: joining Kneser graphs `KG(Fin m, k)`
   embedded into a triangle-free dense bipartite scaffold with balanced complete `(s - 3)`-partite
   Turán graphs shows that no `α < (2 * s - 5) / (2 * s - 3)` is chromatically admissible for `K_s`
   (`3 ≤ s`), whence `(2 * s - 5) / (2 * s - 3) ≤ δ_χ(K_s)` and `1 / 3 ≤ δ_χ(K_3)`.

## Main declarations

- `SimpleGraph.exists_degree_mul_le_of_free_top_fin`,
  `SimpleGraph.minDegree_mul_le_of_free_top_fin`: Turán minimum-degree bound for `K_m`-free graphs.
- `SimpleGraph.colorable_of_free_top_fin_of_minDegree_gt`,
  `SimpleGraph.colorable_sub_one_of_free_top_fin_of_minDegree_gt`,
  `SimpleGraph.andrasfai_erdos_sos_cliques`,
  `SimpleGraph.chromaticThreshold_top_fin_le`: general Andrásfai–Erdős–Sós theorem for cliques and
  resulting chromatic-threshold upper bound.
- `SimpleGraph.free_top_fin_three_cycleGraph_five`,
  `SimpleGraph.not_colorable_two_cycleGraph_five` (reusing `SimpleGraph.minDegree_cycleGraph_five`
  from `PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability`): sharpness of the
  `(3 * s - 7) / (3 * s - 4)` bound at `s = 3` (`cycleGraph 5`).
- `SimpleGraph.not_isChromaticAdmissible_top_fin_of_lt`,
  `SimpleGraph.chromaticThreshold_top_fin_ge`,
  `SimpleGraph.one_third_le_chromaticThreshold_top_fin_three`: Hajnal–Kneser chromatic-threshold
  lower bound for all cliques `K_s` (`3 ≤ s`).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Turán Minimum-Degree Bound for `K_m`-Free Graphs -/

section TuranMinDegree

private lemma not_free_top_fin_one {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    ¬ (⊤ : SimpleGraph (Fin 1)).Free G := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine fun hfree ↦ hfree ⟨⟨⟨fun _ ↦ v₀, fun {a b} hab ↦ ?_⟩, fun a b _ ↦ Subsingleton.elim a b⟩⟩
  exact (hab (Subsingleton.elim a b)).elim

private lemma free_top_fin_of_embedding_adj {k : ℕ} {V W : Type*} {G : SimpleGraph V}
    {K : SimpleGraph W} (hfree : (⊤ : SimpleGraph (Fin (k + 1))).Free G) (x : V) (f : K ↪g G)
    (hadj : ∀ w : W, G.Adj x (f w)) :
    (⊤ : SimpleGraph (Fin k)).Free K := by
  rintro ⟨ψ⟩
  let g : Fin (k + 1) → V := Fin.cases x (fun i ↦ f (ψ i))
  have hg_inj : Function.Injective g := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exact (G.ne_of_adj (hadj (ψ j')) hij).elim
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exact (G.ne_of_adj (hadj (ψ i')) hij.symm).elim
      | succ j' =>
        exact congrArg Fin.succ (ψ.injective (f.injective hij))
  refine hfree ⟨⟨⟨g, fun {i j} hne ↦ ?_⟩, hg_inj⟩⟩
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hne rfl).elim
    | succ j' => exact hadj (ψ j')
  | succ i' =>
    cases j using Fin.cases with
    | zero => exact (hadj (ψ i')).symm
    | succ j' =>
      have hij : i' ≠ j' := fun h ↦ hne (congrArg Fin.succ h)
      exact f.map_rel_iff.mpr (ψ.toHom.map_rel hij)

private lemma card_coe_set_eq {V : Type*} (S : Finset V) [inst : Fintype (S : Set V)] :
    @Fintype.card (S : Set V) inst = #S :=
  Fintype.card_coe S

private lemma degree_add_card_le_card_add_degree_induce {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] (u : S) :
    G.degree u.1 + #S ≤ Fintype.card V + (G.induce (S : Set V)).degree u := by
  classical
  have hind : (G.induce (S : Set V)).degree u = #(G.neighborFinset u.1 ∩ S) := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (w : S) _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u.1 w.1).mpr
          (((G.induce (S : Set V)).mem_neighborFinset u w).mp hw), w.2⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro z hz
      obtain ⟨hzu, hzS⟩ := Finset.mem_inter.mp hz
      exact ⟨⟨z, hzS⟩, ((G.induce (S : Set V)).mem_neighborFinset u ⟨z, hzS⟩).mpr
        ((G.mem_neighborFinset u.1 z).mp hzu), rfl⟩
  have hunion : #(G.neighborFinset u.1 ∪ S) + #(G.neighborFinset u.1 ∩ S) =
      G.degree u.1 + #S := by
    simpa only [card_neighborFinset_eq_degree] using
      Finset.card_union_add_card_inter (G.neighborFinset u.1) S
  have hle : #(G.neighborFinset u.1 ∪ S) ≤ Fintype.card V :=
    (G.neighborFinset u.1 ∪ S).card_le_univ
  omega

/-- **Turán minimum-degree witness for `K_m`-free graphs**: for `1 ≤ m`, every finite nonempty
`(⊤ : SimpleGraph (Fin m))`-free graph `G` on `V` has a vertex `u : V` satisfying
`(m - 1) * G.degree u ≤ (m - 2) * Fintype.card V`. -/
theorem exists_degree_mul_le_of_free_top_fin {m : ℕ} (hm : 1 ≤ m) {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : (⊤ : SimpleGraph (Fin m)).Free G) :
    ∃ u : V, (m - 1) * G.degree u ≤ (m - 2) * Fintype.card V := by
  induction m generalizing V with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · exact (not_free_top_fin_one G hfree).elim
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with rfl | hm_gt1
      · obtain rfl := eq_bot_of_top_fin_two_free hfree
        exact ⟨Classical.arbitrary V, by simp⟩
      · classical
        obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
        by_cases hle : m * G.degree x ≤ (m - 1) * Fintype.card V
        · exact ⟨x, hle⟩
        · push Not at hle
          have hdeg_pos : 0 < G.degree x := by
            by_contra h0
            have h0' : G.degree x = 0 := by omega
            rw [h0', mul_zero] at hle
            omega
          let A : Finset V := G.neighborFinset x
          have hcardA : #A = G.degree x := G.card_neighborFinset_eq_degree x
          have hAne : A.Nonempty := Finset.card_pos.mp (hcardA.symm ▸ hdeg_pos)
          have hNonemptyA : Nonempty A := hAne.to_subtype
          have hAfree : (⊤ : SimpleGraph (Fin m)).Free (G.induce (A : Set V)) :=
            free_top_fin_of_embedding_adj hfree x (Embedding.induce (A : Set V))
              fun w ↦ (G.mem_neighborFinset x w.1).mp w.2
          obtain ⟨u, hu⟩ := ih (by omega : 1 ≤ m) (G.induce (A : Set V)) hAfree
          rw [card_coe_set_eq A] at hu
          have hdeg_ind := degree_add_card_le_card_add_degree_induce G A u
          have hu_le_x : G.degree u.1 ≤ #A := by
            rw [hcardA, ← hx]
            exact G.degree_le_maxDegree u.1
          obtain ⟨a, rfl⟩ : ∃ a, m = a + 2 := ⟨m - 2, by omega⟩
          refine ⟨u.1, ?_⟩
          have h1 : (a + 1) * (G.induce (A : Set V)).degree u ≤ a * #A := by
            simpa using hu
          change (a + 2) * G.degree u.1 ≤ (a + 1) * Fintype.card V
          nlinarith

/-- **Turán minimum-degree bound for `K_m`-free graphs**: for `1 ≤ m`, every finite nonempty
`(⊤ : SimpleGraph (Fin m))`-free graph `G` on `V` satisfies
`(m - 1) * G.minDegree ≤ (m - 2) * Fintype.card V`. -/
theorem minDegree_mul_le_of_free_top_fin {m : ℕ} (hm : 1 ≤ m) {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : (⊤ : SimpleGraph (Fin m)).Free G) :
    (m - 1) * G.minDegree ≤ (m - 2) * Fintype.card V := by
  obtain ⟨u, hu⟩ := exists_degree_mul_le_of_free_top_fin hm G hfree
  exact (Nat.mul_le_mul_left (m - 1) (G.minDegree_le_degree u)).trans hu

end TuranMinDegree

/-! ### 2. General Andrásfai–Erdős–Sós Theorem for All Cliques -/

section AndrasfaiErdosSos

private lemma maxFree_nonedge_common_neighbor_bound {m : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {G' : SimpleGraph V} [DecidableRel G'.Adj]
    (hmax : (⊤ : SimpleGraph (Fin (m + 2))).IsMaximalFree G') {u w : V} (hne : u ≠ w)
    (hnadj : ¬ G'.Adj u w) :
    (m + 2) * G'.minDegree ≤
      m * Fintype.card V + #(G'.neighborFinset u ∩ G'.neighborFinset w) := by
  obtain ⟨hfree, hmax_edge⟩ := isMaximalFree_iff_forall_not_adj.mp hmax
  obtain ⟨φ⟩ := not_free.mp (hmax_edge u w hne hnadj)
  let T : Finset V := Finset.univ.map φ.toEmbedding
  have hcardT : #T = m + 2 := by simp [T]
  have hadj_or : ∀ i j : Fin (m + 2), i ≠ j →
      G'.Adj (φ i) (φ j) ∨ (φ i = u ∧ φ j = w) ∨ (φ i = w ∧ φ j = u) := by
    intro i j hij
    rcases φ.toHom.map_rel hij with hG | hedge
    · exact Or.inl hG
    · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hedge
      exact Or.inr hedge.1
  have huw_mem : u ∈ T ∧ w ∈ T := by
    by_contra hnot
    refine hfree ⟨⟨⟨φ, fun {i j} hij ↦ ?_⟩, φ.injective⟩⟩
    rcases hadj_or i j hij with hG | ⟨hiu, hjw⟩ | ⟨hiw, hju⟩
    · exact hG
    · exact (hnot ⟨hiu ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i),
        hjw ▸ Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩).elim
    · exact (hnot ⟨hju ▸ Finset.mem_map_of_mem _ (Finset.mem_univ j),
        hiw ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩).elim
  have hno_full : ∀ v₀ : V, (v₀ = u ∨ v₀ = w) →
      ∀ z : V, ¬ (T.erase v₀ ⊆ G'.neighborFinset z) := by
    intro v₀ hv₀ z hsub
    let ψ : Fin (m + 2) → V := fun i ↦ if φ i = v₀ then z else φ i
    have hnot_v₀ : ∀ i : Fin (m + 2), φ i ≠ v₀ → G'.Adj z (φ i) := fun i hi ↦ by
      have hmem : φ i ∈ T.erase v₀ :=
        Finset.mem_erase.mpr ⟨hi, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
      exact (G'.mem_neighborFinset z (φ i)).mp (hsub hmem)
    have hψ_inj : Function.Injective ψ := by
      intro i j hij
      dsimp only [ψ] at hij
      split_ifs at hij with hi hj hj
      · exact φ.injective (hi.trans hj.symm)
      · exact (G'.ne_of_adj (hnot_v₀ j hj) hij).elim
      · exact (G'.ne_of_adj (hnot_v₀ i hi) hij.symm).elim
      · exact φ.injective hij
    refine hfree ⟨⟨⟨ψ, fun {i j} hij ↦ ?_⟩, hψ_inj⟩⟩
    dsimp only [ψ]
    split_ifs with hi hj hj
    · exact (hij (φ.injective (hi.trans hj.symm))).elim
    · exact hnot_v₀ j hj
    · exact (hnot_v₀ i hi).symm
    · rcases hadj_or i j hij with hG | ⟨hiu, hjw⟩ | ⟨hiw, hju⟩
      · exact hG
      · rcases hv₀ with rfl | rfl
        · exact (hi hiu).elim
        · exact (hj hjw).elim
      · rcases hv₀ with rfl | rfl
        · exact (hj hju).elim
        · exact (hi hiw).elim
  let C : Finset V := G'.neighborFinset u ∩ G'.neighborFinset w
  have hle_m1 : ∀ z : V, #(G'.neighborFinset z ∩ T) ≤ m + 1 := fun z ↦ by
    have hnot := hno_full w (Or.inr rfl) z
    rw [Finset.not_subset] at hnot
    obtain ⟨y, hyT, hyz⟩ := hnot
    have hy_mem : y ∈ T := Finset.mem_of_mem_erase hyT
    have hsub : G'.neighborFinset z ∩ T ⊆ T.erase y := fun a ha ↦ by
      obtain ⟨haz, haT⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_erase.mpr ⟨fun hay ↦ hyz (hay ▸ haz), haT⟩
    have hce : #(T.erase y) = m + 1 := by
      rw [Finset.card_erase_of_mem hy_mem, hcardT]
      omega
    exact (Finset.card_le_card hsub).trans_eq hce
  have hle_m : ∀ z : V, z ∉ C → #(G'.neighborFinset z ∩ T) ≤ m := fun z hzC ↦ by
    have hv₀_ex : ∃ v₀ : V, (v₀ = u ∨ v₀ = w) ∧ v₀ ∈ T ∧ v₀ ∉ G'.neighborFinset z := by
      rw [Finset.mem_inter] at hzC
      by_cases hzu : z ∈ G'.neighborFinset u
      · have hzw : z ∉ G'.neighborFinset w := fun h ↦ hzC ⟨hzu, h⟩
        refine ⟨w, Or.inr rfl, huw_mem.2, fun hwz ↦ hzw ?_⟩
        exact (G'.mem_neighborFinset w z).mpr ((G'.mem_neighborFinset z w).mp hwz).symm
      · refine ⟨u, Or.inl rfl, huw_mem.1, fun huz ↦ hzu ?_⟩
        exact (G'.mem_neighborFinset u z).mpr ((G'.mem_neighborFinset z u).mp huz).symm
    obtain ⟨v₀, hv₀_or, hv₀T, hv₀z⟩ := hv₀_ex
    have hnot := hno_full v₀ hv₀_or z
    rw [Finset.not_subset] at hnot
    obtain ⟨y, hy_er, hyz⟩ := hnot
    have hsub : G'.neighborFinset z ∩ T ⊆ (T.erase v₀).erase y := fun a ha ↦ by
      obtain ⟨haz, haT⟩ := Finset.mem_inter.mp ha
      refine Finset.mem_erase.mpr ⟨fun hay ↦ hyz (hay ▸ haz), ?_⟩
      exact Finset.mem_erase.mpr ⟨fun hav₀ ↦ hv₀z (hav₀ ▸ haz), haT⟩
    have hce : #((T.erase v₀).erase y) = m := by
      rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hv₀T, hcardT]
      omega
    exact (Finset.card_le_card hsub).trans_eq hce
  have hsum_eq : ∑ v ∈ T, G'.degree v = ∑ z : V, #(G'.neighborFinset z ∩ T) := by
    have h1 : ∀ v : V, G'.degree v = ∑ z : V, if G'.Adj v z then 1 else 0 := fun v ↦ by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
    have h2 : ∀ z : V, #(G'.neighborFinset z ∩ T) = ∑ v ∈ T, if G'.Adj v z then 1 else 0 :=
      fun z ↦ by
        have hfilt : G'.neighborFinset z ∩ T = T.filter (fun v ↦ G'.Adj v z) := by
          ext v
          simp [adj_comm, and_comm]
        rw [hfilt, Finset.card_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hsum_lb : (m + 2) * G'.minDegree ≤ ∑ v ∈ T, G'.degree v := by
    calc
      (m + 2) * G'.minDegree = ∑ _v ∈ T, G'.minDegree := by simp [hcardT]
      _ ≤ ∑ v ∈ T, G'.degree v := Finset.sum_le_sum fun v _ ↦ G'.minDegree_le_degree v
  have hsum_ub : ∑ z : V, #(G'.neighborFinset z ∩ T) ≤ m * Fintype.card V + #C := by
    rw [← Finset.sum_sdiff (Finset.subset_univ C)]
    have hs1 : ∑ z ∈ Finset.univ \ C, #(G'.neighborFinset z ∩ T) ≤ #(Finset.univ \ C) * m := by
      calc
        ∑ z ∈ Finset.univ \ C, #(G'.neighborFinset z ∩ T) ≤ ∑ _z ∈ Finset.univ \ C, m :=
          Finset.sum_le_sum fun z hz ↦ hle_m z (Finset.mem_sdiff.mp hz).2
        _ = #(Finset.univ \ C) * m := by simp
    have hs2 : ∑ z ∈ C, #(G'.neighborFinset z ∩ T) ≤ #C * (m + 1) := by
      calc
        ∑ z ∈ C, #(G'.neighborFinset z ∩ T) ≤ ∑ _z ∈ C, (m + 1) :=
          Finset.sum_le_sum fun z _ ↦ hle_m1 z
        _ = #C * (m + 1) := by simp
    have hcard_part : #(Finset.univ \ C) + #C = Fintype.card V := by
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    nlinarith
  dsimp only [C] at hsum_ub
  omega

private lemma colorable_succ_of_induce_of_outside_indep {m : ℕ} {V : Type*}
    {G' : SimpleGraph V} {A : Finset V}
    (hcolA : (G'.induce (A : Set V)).Colorable m)
    (hindep : ∀ a d : V, a ∉ A → d ∉ A → ¬ G'.Adj a d) :
    G'.Colorable (m + 1) := by
  classical
  obtain ⟨cA⟩ := hcolA
  refine ⟨Coloring.mk (fun v ↦ if hv : v ∈ A then (cA ⟨v, hv⟩).castSucc else Fin.last m) ?_⟩
  intro u v hadj heq
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · simp only [hu, hv, dite_true] at heq
    exact cA.valid (show (G'.induce (A : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)
      (Fin.castSucc_injective m heq)
  · simp only [hu, hv, dite_true, dite_false] at heq
    exact Fin.castSucc_ne_last (cA ⟨u, hu⟩) heq
  · simp only [hu, hv, dite_true, dite_false] at heq
    exact Fin.castSucc_ne_last (cA ⟨v, hv⟩) heq.symm
  · exact hindep u v hu hv hadj

private lemma free_top_fin_induce_common_of_adj {m : ℕ} {V : Type*} {G' : SimpleGraph V}
    (hfree : (⊤ : SimpleGraph (Fin (m + 2))).Free G') {a d : V} (hadj : G'.Adj a d)
    {U : Finset V} (hU : ∀ u ∈ U, G'.Adj a u ∧ G'.Adj d u) :
    (⊤ : SimpleGraph (Fin m)).Free (G'.induce (U : Set V)) := by
  let S₁ : Set V := (U : Set V) ∪ {a}
  have hfree₁ : (⊤ : SimpleGraph (Fin (m + 1))).Free (G'.induce S₁) := by
    refine free_top_fin_of_embedding_adj hfree d (Embedding.induce S₁) ?_
    rintro ⟨z, hz | rfl⟩
    · exact (hU z hz).2
    · exact hadj.symm
  let emb : G'.induce (U : Set V) ↪g G'.induce S₁ :=
    { toFun := fun u ↦ ⟨u.1, Or.inl u.2⟩
      inj' := by
        intro u₁ u₂ h
        exact Subtype.ext (Subtype.mk.inj h)
      map_rel_iff' := Iff.rfl }
  exact free_top_fin_of_embedding_adj hfree₁ ⟨a, Or.inr rfl⟩ emb fun u ↦ (hU u.1 u.2).1

private lemma colorable_of_free_top_fin_of_int_lt {r : ℕ} (hr : 1 ≤ r) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (⊤ : SimpleGraph (Fin (r + 1))).Free G →
      (3 * (r : ℤ) - 4) * (Fintype.card V : ℤ) < (3 * (r : ℤ) - 1) * (G.minDegree : ℤ) →
      G.Colorable r := by
  induction r with
  | zero => omega
  | succ m ih =>
    intro V _ G _ hfree hdeg
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · obtain rfl := eq_bot_of_top_fin_two_free hfree
      exact colorable_one_iff.mpr rfl
    · have hm : 1 ≤ m := hm_pos
      cases isEmpty_or_nonempty V
      · exact Colorable.of_isEmpty (m + 1)
      · classical
        obtain ⟨G', hle, hmax⟩ := exists_le_isMaximalFree hfree
        have hmin_le : G.minDegree ≤ G'.minDegree := minDegree_le_minDegree hle
        have hdegG' :
            (3 * (m : ℤ) - 1) * (Fintype.card V : ℤ) <
              (3 * (m : ℤ) + 2) * (G'.minDegree : ℤ) := by
          have hmZ : (3 * ((m + 1 : ℕ) : ℤ) - 4) = 3 * (m : ℤ) - 1 := by push_cast; ring
          have hmZ2 : (3 * ((m + 1 : ℕ) : ℤ) - 1) = 3 * (m : ℤ) + 2 := by push_cast; ring
          have hleZ : (G.minDegree : ℤ) ≤ (G'.minDegree : ℤ) := by exact_mod_cast hmin_le
          rw [hmZ, hmZ2] at hdeg
          nlinarith
        suffices hcolG' : G'.Colorable (m + 1) from hcolG'.of_hom (Hom.ofLE hle)
        obtain ⟨x, hx⟩ := G'.exists_minimal_degree_vertex
        let A : Finset V := G'.neighborFinset x
        have hcardA : #A = G'.minDegree := by
          rw [G'.card_neighborFinset_eq_degree x, ← hx]
        have hcardV_pos : 0 < Fintype.card V := Fintype.card_pos
        have hmin_pos : 0 < G'.minDegree := by
          by_contra h0
          have h0' : G'.minDegree = 0 := by omega
          rw [h0', Nat.cast_zero, mul_zero] at hdegG'
          have hmZ : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
          have hnZ : (1 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcardV_pos
          nlinarith
        have hNonemptyA : Nonempty A := (Finset.card_pos.mp (hcardA.symm ▸ hmin_pos)).to_subtype
        have hAfree : (⊤ : SimpleGraph (Fin (m + 1))).Free (G'.induce (A : Set V)) :=
          free_top_fin_of_embedding_adj hmax.1 x (Embedding.induce (A : Set V))
            fun w ↦ (G'.mem_neighborFinset x w.1).mp w.2
        have hcolA : (G'.induce (A : Set V)).Colorable m := by
          refine ih hm (G'.induce (A : Set V)) hAfree ?_
          rw [card_coe_set_eq A, hcardA]
          obtain ⟨y₀, hy₀⟩ := (G'.induce (A : Set V)).exists_minimal_degree_vertex
          have hind_y := degree_add_card_le_card_add_degree_induce G' A y₀
          rw [← hy₀, hcardA] at hind_y
          have hmin_y : G'.minDegree ≤ G'.degree y₀.1 := G'.minDegree_le_degree y₀.1
          have hindZ :
              2 * (G'.minDegree : ℤ) ≤
                (Fintype.card V : ℤ) + ((G'.induce (A : Set V)).minDegree : ℤ) := by
            exact_mod_cast (by omega : 2 * G'.minDegree ≤
              Fintype.card V + (G'.induce (A : Set V)).minDegree)
          nlinarith
        refine colorable_succ_of_induce_of_outside_indep hcolA fun a d haA hdA hadj_ad ↦ ?_
        have hxa_ne : x ≠ a := fun h ↦ hdA ((G'.mem_neighborFinset x d).mpr (h ▸ hadj_ad))
        have hxd_ne : x ≠ d := fun h ↦ haA ((G'.mem_neighborFinset x a).mpr (h ▸ hadj_ad.symm))
        have hxa_nadj : ¬ G'.Adj x a := fun h ↦ haA ((G'.mem_neighborFinset x a).mpr h)
        have hxd_nadj : ¬ G'.Adj x d := fun h ↦ hdA ((G'.mem_neighborFinset x d).mpr h)
        let B₁ : Finset V := A ∩ G'.neighborFinset a
        let B₂ : Finset V := A ∩ G'.neighborFinset d
        let U : Finset V := B₁ ∩ B₂
        have hb₁ := maxFree_nonedge_common_neighbor_bound hmax hxa_ne hxa_nadj
        have hb₂ := maxFree_nonedge_common_neighbor_bound hmax hxd_ne hxd_nadj
        change (m + 2) * G'.minDegree ≤ m * Fintype.card V + #B₁ at hb₁
        change (m + 2) * G'.minDegree ≤ m * Fintype.card V + #B₂ at hb₂
        have hunion_le : #(B₁ ∪ B₂) ≤ G'.minDegree := by
          rw [← hcardA]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
            Finset.inter_subset_left)
        have hunion_inter : #(B₁ ∪ B₂) + #U = #B₁ + #B₂ :=
          Finset.card_union_add_card_inter B₁ B₂
        have hcardU_lb :
            (2 * (m : ℤ) + 3) * (G'.minDegree : ℤ) - 2 * (m : ℤ) * (Fintype.card V : ℤ) ≤
              (#U : ℤ) := by
          have hb₁Z : ((m : ℤ) + 2) * (G'.minDegree : ℤ) ≤
              (m : ℤ) * (Fintype.card V : ℤ) + (#B₁ : ℤ) := by exact_mod_cast hb₁
          have hb₂Z : ((m : ℤ) + 2) * (G'.minDegree : ℤ) ≤
              (m : ℤ) * (Fintype.card V : ℤ) + (#B₂ : ℤ) := by exact_mod_cast hb₂
          have huZ : (#(B₁ ∪ B₂) : ℤ) ≤ (G'.minDegree : ℤ) := by exact_mod_cast hunion_le
          have huiZ : (#(B₁ ∪ B₂) : ℤ) + (#U : ℤ) = (#B₁ : ℤ) + (#B₂ : ℤ) := by
            exact_mod_cast hunion_inter
          linarith
        have hUposZ : 0 < (#U : ℤ) := by
          have hmul :
              0 < (3 * (m : ℤ) + 2) *
                ((2 * (m : ℤ) + 3) * (G'.minDegree : ℤ) -
                  2 * (m : ℤ) * (Fintype.card V : ℤ)) := by
            have hident :
                (3 * (m : ℤ) + 2) *
                  ((2 * (m : ℤ) + 3) * (G'.minDegree : ℤ) -
                    2 * (m : ℤ) * (Fintype.card V : ℤ)) =
                (2 * (m : ℤ) + 3) *
                  ((3 * (m : ℤ) + 2) * (G'.minDegree : ℤ) -
                    (3 * (m : ℤ) - 1) * (Fintype.card V : ℤ)) +
                3 * ((m : ℤ) - 1) * (Fintype.card V : ℤ) := by ring
            rw [hident]
            have hm1 : 0 ≤ (m : ℤ) - 1 := by omega
            have hn1 : 0 < (Fintype.card V : ℤ) := by exact_mod_cast hcardV_pos
            nlinarith
          have hpos_lhs :
              0 < (2 * (m : ℤ) + 3) * (G'.minDegree : ℤ) -
                2 * (m : ℤ) * (Fintype.card V : ℤ) := by nlinarith
          linarith
        have hUpos : 0 < #U := by exact_mod_cast hUposZ
        have hNonemptyU : Nonempty U := (Finset.card_pos.mp hUpos).to_subtype
        have hUfree : (⊤ : SimpleGraph (Fin m)).Free (G'.induce (U : Set V)) := by
          refine free_top_fin_induce_common_of_adj hmax.1 hadj_ad fun z hz ↦ ?_
          obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
          exact ⟨(G'.mem_neighborFinset a z).mp (Finset.mem_inter.mp hz₁).2,
            (G'.mem_neighborFinset d z).mp (Finset.mem_inter.mp hz₂).2⟩
        rcases eq_or_lt_of_le hm with rfl | hm2
        · exact not_free_top_fin_one (G'.induce (U : Set V)) hUfree
        · obtain ⟨u, hu⟩ := exists_degree_mul_le_of_free_top_fin hm (G'.induce (U : Set V)) hUfree
          rw [card_coe_set_eq U] at hu
          have hind_u := degree_add_card_le_card_add_degree_induce G' U u
          have hmin_u : G'.minDegree ≤ G'.degree u.1 := G'.minDegree_le_degree u.1
          have huZ :
              ((m : ℤ) - 1) * ((G'.induce (U : Set V)).degree u : ℤ) ≤
                ((m : ℤ) - 2) * (#U : ℤ) := by
            have hm_sub1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
            have hm_sub2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
            rw [← hm_sub1, ← hm_sub2]
            exact_mod_cast hu
          have hinduZ :
              (G'.minDegree : ℤ) + (#U : ℤ) ≤
                (Fintype.card V : ℤ) + ((G'.induce (U : Set V)).degree u : ℤ) := by
            exact_mod_cast (by omega : G'.minDegree + #U ≤
              Fintype.card V + (G'.induce (U : Set V)).degree u)
          have hmZ2 : 2 ≤ (m : ℤ) := by exact_mod_cast hm2
          have hU_ub :
              ((m : ℤ) - 1) * (G'.minDegree : ℤ) + (#U : ℤ) ≤
                ((m : ℤ) - 1) * (Fintype.card V : ℤ) := by
            nlinarith
          linarith

/-- **General Andrásfai–Erdős–Sós theorem for cliques** (`r`-colorability form): for `1 ≤ r`,
every finite `(⊤ : SimpleGraph (Fin (r + 1)))`-free (`K_{r + 1}`-free) graph `G` on `V` satisfying
`((3 * r - 4) / (3 * r - 1)) * Fintype.card V < G.minDegree` is `r`-colorable. -/
theorem colorable_of_free_top_fin_of_minDegree_gt {r : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : (⊤ : SimpleGraph (Fin (r + 1))).Free G)
    (hdeg : ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (Fintype.card V : ℝ) <
      (G.minDegree : ℝ)) :
    G.Colorable r := by
  have hden : (0 : ℝ) < 3 * (r : ℝ) - 1 := by
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hmulR :
      (3 * (r : ℝ) - 4) * (Fintype.card V : ℝ) < (3 * (r : ℝ) - 1) * (G.minDegree : ℝ) := by
    rwa [div_mul_eq_mul_div, div_lt_iff₀ hden, mul_comm (G.minDegree : ℝ)] at hdeg
  have hmulZ :
      (3 * (r : ℤ) - 4) * (Fintype.card V : ℤ) < (3 * (r : ℤ) - 1) * (G.minDegree : ℤ) := by
    exact_mod_cast hmulR
  exact colorable_of_free_top_fin_of_int_lt hr G hfree hmulZ

/-- **General Andrásfai–Erdős–Sós theorem for `K_s`-free graphs**: for `2 ≤ s`, every finite
`(⊤ : SimpleGraph (Fin s))`-free graph `G` on `V` satisfying
`((3 * s - 7) / (3 * s - 4)) * Fintype.card V < G.minDegree` is `(s - 1)`-colorable. -/
theorem colorable_sub_one_of_free_top_fin_of_minDegree_gt {s : ℕ} (hs : 2 ≤ s) {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : (⊤ : SimpleGraph (Fin s)).Free G)
    (hdeg : ((3 * (s : ℝ) - 7) / (3 * (s : ℝ) - 4)) * (Fintype.card V : ℝ) <
      (G.minDegree : ℝ)) :
    G.Colorable (s - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  refine colorable_of_free_top_fin_of_minDegree_gt (by omega : 1 ≤ r) G hfree ?_
  have hnum : (3 * ((r + 1 : ℕ) : ℝ) - 7) = 3 * (r : ℝ) - 4 := by push_cast; ring
  have hden : (3 * ((r + 1 : ℕ) : ℝ) - 4) = 3 * (r : ℝ) - 1 := by push_cast; ring
  rwa [hnum, hden] at hdeg

/-- **`Fin n` specialization of the Andrásfai–Erdős–Sós clique theorem**: for `2 ≤ s`, every
`K_s`-free graph `G` on `Fin n` with `((3 * s - 7) / (3 * s - 4)) * n < G.minDegree` is
`(s - 1)`-colorable. -/
theorem andrasfai_erdos_sos_cliques {s n : ℕ} (hs : 2 ≤ s) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hfree : (⊤ : SimpleGraph (Fin s)).Free G)
    (hdeg : ((3 * (s : ℝ) - 7) / (3 * (s : ℝ) - 4)) * (n : ℝ) < (G.minDegree : ℝ)) :
    G.Colorable (s - 1) := by
  refine colorable_sub_one_of_free_top_fin_of_minDegree_gt hs G hfree ?_
  simpa [Fintype.card_fin] using hdeg

/-- Erdős–Simonovits upper bound on the chromatic threshold of cliques deduced from the
Andrásfai–Erdős–Sós theorem: for `3 ≤ s`,
`(⊤ : SimpleGraph (Fin s)).chromaticThreshold ≤ (3 * s - 7) / (3 * s - 4)`. -/
theorem chromaticThreshold_top_fin_le {s : ℕ} (hs : 3 ≤ s) :
    (⊤ : SimpleGraph (Fin s)).chromaticThreshold ≤ (3 * (s : ℝ) - 7) / (3 * (s : ℝ) - 4) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let α : ℝ := (3 * (s : ℝ) - 7) / (3 * (s : ℝ) - 4) + ε
  have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h0 : 0 ≤ (3 * (s : ℝ) - 7) / (3 * (s : ℝ) - 4) :=
    div_nonneg (by linarith) (by linarith)
  have hα_adm : IsChromaticAdmissible (⊤ : SimpleGraph (Fin s)) α := by
    refine isChromaticAdmissible_iff.mpr ⟨s - 1, fun n G _ hfree hdeg ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · exact Colorable.of_isEmpty (s - 1)
    · refine andrasfai_erdos_sos_cliques (by omega : 2 ≤ s) G hfree ?_
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hlt : ((3 * (s : ℝ) - 7) / (3 * (s : ℝ) - 4)) * (n : ℝ) < α * (n : ℝ) :=
        mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hε) hnR
      exact hlt.trans_le hdeg
  exact csInf_le (bddBelow_chromaticAdmissibleSet _) ⟨by linarith, hα_adm⟩

/-- The `5`-cycle `cycleGraph 5` is triangle-free (`(⊤ : SimpleGraph (Fin 3))`-free). -/
theorem free_top_fin_three_cycleGraph_five :
    (⊤ : SimpleGraph (Fin 3)).Free (cycleGraph 5) :=
  (free_congr Iso.refl PaperLib.SimpleGraph.andrasfaiGraphTwoIsoCycleGraphFive).mp
    (cliqueFree_iff_free_top_fin.mp (PaperLib.SimpleGraph.cliqueFree_three_andrasfaiGraph 2))

/-- Sharpness witness for the Andrásfai–Erdős–Sós theorem at `r = 2` (`s = 3`): `cycleGraph 5` is
`K_3`-free with `minDegree = 2 = ((3 * 3 - 7) / (3 * 3 - 4)) * 5`, yet is not `2`-colorable. -/
theorem not_colorable_two_cycleGraph_five : ¬ (cycleGraph 5).Colorable 2 :=
  fun h ↦ PaperLib.SimpleGraph.not_colorable_two_andrasfaiGraph (by decide : 2 ≤ 2)
    ((colorable_congr PaperLib.SimpleGraph.andrasfaiGraphTwoIsoCycleGraphFive).mpr h)

end AndrasfaiErdosSos

/-! ### 3. Hajnal–Kneser Chromatic-Threshold Lower Bound for Cliques -/

section HajnalCliqueChromatic

private def hajnalCoreGraph (m k t : ℕ) :
    SimpleGraph ({s : Finset (Fin m) // s.card = k} ⊕ (Fin m × Fin t) ⊕ Fin (k * t)) where
  Adj
    | .inl s₁, .inl s₂ => (kneserGraph (Fin m) k).Adj s₁ s₂
    | .inl s, .inr (.inl a) => a.1 ∈ s.1
    | .inr (.inl a), .inl s => a.1 ∈ s.1
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False
  symm := ⟨by
    rintro (s₁ | (a₁ | b₁)) (s₂ | (a₂ | b₂)) h
    · exact (kneserGraph (Fin m) k).adj_symm h
    · exact h
    · exact False.elim h
    · exact h
    · exact False.elim h
    · exact trivial
    · exact False.elim h
    · exact trivial
    · exact False.elim h⟩
  loopless := ⟨by
    rintro (s | (a | b)) h
    · exact (kneserGraph (Fin m) k).loopless.irrefl s h
    · exact h
    · exact h⟩

private lemma hajnalCoreGraph_no_triangle {m k t : ℕ} (hm : m < 3 * k)
    (x y z : {s : Finset (Fin m) // s.card = k} ⊕ (Fin m × Fin t) ⊕ Fin (k * t))
    (hxy : (hajnalCoreGraph m k t).Adj x y)
    (hxz : (hajnalCoreGraph m k t).Adj x z)
    (hyz : (hajnalCoreGraph m k t).Adj y z) : False := by
  rcases x with s₁ | (a₁ | b₁) <;> rcases y with s₂ | (a₂ | b₂) <;>
    rcases z with s₃ | (a₃ | b₃)
  · have h12 : Disjoint s₁.1 s₂.1 := hxy.2
    have h13 : Disjoint s₁.1 s₃.1 := hxz.2
    have h23 : Disjoint s₂.1 s₃.1 := hyz.2
    have h123 : Disjoint (s₁.1 ∪ s₂.1) s₃.1 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
    have hcard : #(s₁.1 ∪ s₂.1 ∪ s₃.1) = 3 * k := by
      rw [Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12,
        s₁.2, s₂.2, s₃.2]
      omega
    have hle : #(s₁.1 ∪ s₂.1 ∪ s₃.1) ≤ m := by
      simpa using (s₁.1 ∪ s₂.1 ∪ s₃.1).card_le_univ
    omega
  all_goals
    first
    | exact hxy
    | exact hxz
    | exact hyz
    | exact Finset.disjoint_left.mp hxy.2 hxz hyz
    | exact Finset.disjoint_left.mp hxz.2 hxy hyz
    | exact Finset.disjoint_left.mp hyz.2 hxy hxz

private lemma hajnalCoreGraph_degree_ge {m k t : ℕ} (hkm : k ≤ m)
    [DecidableRel (hajnalCoreGraph m k t).Adj]
    (v : {s : Finset (Fin m) // s.card = k} ⊕ (Fin m × Fin t) ⊕ Fin (k * t)) :
    k * t ≤ (hajnalCoreGraph m k t).degree v := by
  rw [← card_neighborFinset_eq_degree]
  rcases v with s | (a | b)
  · let emb : {x : Fin m // x ∈ s.1} × Fin t ↪
        {s : Finset (Fin m) // s.card = k} ⊕ (Fin m × Fin t) ⊕ Fin (k * t) :=
      { toFun := fun p ↦ .inr (.inl (p.1.1, p.2))
        inj' := by
          rintro ⟨⟨x₁, hx₁⟩, j₁⟩ ⟨⟨x₂, hx₂⟩, j₂⟩ h
          simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
          exact Prod.ext (Subtype.ext h.1) h.2 }
    have hsub : Finset.univ.map emb ⊆ (hajnalCoreGraph m k t).neighborFinset (.inl s) := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (mem_neighborFinset _ _ _).mpr p.1.2
    have hcard : #(Finset.univ.map emb) = k * t := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, s.2,
        Fintype.card_fin]
    exact hcard.symm.le.trans (Finset.card_le_card hsub)
  · let emb : Fin (k * t) ↪
        {s : Finset (Fin m) // s.card = k} ⊕ (Fin m × Fin t) ⊕ Fin (k * t) :=
      ⟨fun j ↦ .inr (.inr j), fun _ _ h ↦ by injection h with h'; injection h'⟩
    have hsub : Finset.univ.map emb ⊆
        (hajnalCoreGraph m k t).neighborFinset (.inr (.inl a)) := by
      intro w hw
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hw
      exact (mem_neighborFinset _ _ _).mpr trivial
    have hcard : #(Finset.univ.map emb) = k * t := by simp
    exact hcard.symm.le.trans (Finset.card_le_card hsub)
  · let emb : Fin m × Fin t ↪
        {s : Finset (Fin m) // s.card = k} ⊕ (Fin m × Fin t) ⊕ Fin (k * t) :=
      ⟨fun p ↦ .inr (.inl p), fun _ _ h ↦ by injection h with h'; injection h'⟩
    have hsub : Finset.univ.map emb ⊆
        (hajnalCoreGraph m k t).neighborFinset (.inr (.inr b)) := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (mem_neighborFinset _ _ _).mpr trivial
    have hcard : #(Finset.univ.map emb) = m * t := by simp
    exact (Nat.mul_le_mul_right t hkm).trans (hcard.symm.le.trans (Finset.card_le_card hsub))

private def hajnalGraph (s m k t : ℕ) :
    SimpleGraph
      (({u : Finset (Fin m) // u.card = k} ⊕ (Fin m × Fin t) ⊕ Fin (k * t)) ⊕
        (Fin (s - 3) × Fin (2 * k * t))) :=
  (hajnalCoreGraph m k t).completeJoin ((⊤ : SimpleGraph (Fin (s - 3))).comap Prod.fst)

private lemma free_top_fin_hajnalGraph {s m k t : ℕ} (hs : 3 ≤ s) (hm : m < 3 * k) :
    (⊤ : SimpleGraph (Fin s)).Free (hajnalGraph s m k t) := by
  classical
  rintro ⟨φ⟩
  let L : Finset (Fin s) := Finset.univ.filter (fun i ↦ (φ i).isLeft)
  let R : Finset (Fin s) := Finset.univ.filter (fun i ↦ ¬ (φ i).isLeft)
  have hpart : #L + #R = s :=
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
      (fun i : Fin s ↦ (φ i).isLeft)).trans (by simp)
  have hR_le : #R ≤ s - 3 := by
    let proj : R → Fin (s - 3) := fun i ↦
      ((φ i.1).getRight (Sum.not_isLeft.mp (Finset.mem_filter.mp i.2).2)).1
    have hproj_inj : Function.Injective proj := by
      intro i₁ i₂ heq
      by_contra hne
      have hadj : (hajnalGraph s m k t).Adj (φ i₁.1) (φ i₂.1) :=
        φ.toHom.map_rel (Subtype.val_injective.ne hne)
      rcases h1 : φ i₁.1 with v₁ | p₁
      · exact (Finset.mem_filter.mp i₁.2).2 (by simp [h1])
      · rcases h2 : φ i₂.1 with v₂ | p₂
        · exact (Finset.mem_filter.mp i₂.2).2 (by simp [h2])
        · rw [h1, h2] at hadj
          have hp_ne : p₁.1 ≠ p₂.1 := hadj
          have hp_eq : p₁.1 = p₂.1 := by simpa [proj, h1, h2] using heq
          exact hp_ne hp_eq
    have hcard := Fintype.card_le_of_injective proj hproj_inj
    simpa only [Fintype.card_coe, Fintype.card_fin] using hcard
  have hL_ge : 3 ≤ #L := by omega
  obtain ⟨T, hTL, hTcard⟩ := Finset.exists_subset_card_eq hL_ge
  obtain ⟨i₁, i₂, i₃, hi12, hi13, hi23, rfl⟩ := Finset.card_eq_three.mp hTcard
  have hL1 : (φ i₁).isLeft := (Finset.mem_filter.mp (hTL (by simp))).2
  have hL2 : (φ i₂).isLeft := (Finset.mem_filter.mp (hTL (by simp))).2
  have hL3 : (φ i₃).isLeft := (Finset.mem_filter.mp (hTL (by simp))).2
  rcases h1 : φ i₁ with x₁ | _
  · rcases h2 : φ i₂ with x₂ | _
    · rcases h3 : φ i₃ with x₃ | _
      · have hadj12 : (hajnalCoreGraph m k t).Adj x₁ x₂ := by
          have h : (hajnalGraph s m k t).Adj (φ i₁) (φ i₂) := φ.toHom.map_rel hi12
          rwa [h1, h2] at h
        have hadj13 : (hajnalCoreGraph m k t).Adj x₁ x₃ := by
          have h : (hajnalGraph s m k t).Adj (φ i₁) (φ i₃) := φ.toHom.map_rel hi13
          rwa [h1, h3] at h
        have hadj23 : (hajnalCoreGraph m k t).Adj x₂ x₃ := by
          have h : (hajnalGraph s m k t).Adj (φ i₂) (φ i₃) := φ.toHom.map_rel hi23
          rwa [h2, h3] at h
        exact hajnalCoreGraph_no_triangle hm x₁ x₂ x₃ hadj12 hadj13 hadj23
      · simp [h3] at hL3
    · simp [h2] at hL2
  · simp [h1] at hL1

private lemma hajnalGraph_degree_ge {s m k t : ℕ} (hs : 3 ≤ s) (h2km : 2 * k ≤ m)
    [DecidableRel (hajnalGraph s m k t).Adj]
    (w : ({u : Finset (Fin m) // u.card = k} ⊕ (Fin m × Fin t) ⊕ Fin (k * t)) ⊕
      (Fin (s - 3) × Fin (2 * k * t))) :
    (2 * s - 5) * k * t ≤ (hajnalGraph s m k t).degree w := by
  classical
  let W₀ := {u : Finset (Fin m) // u.card = k} ⊕ (Fin m × Fin t) ⊕ Fin (k * t)
  let W₁ := Fin (s - 3) × Fin (2 * k * t)
  rw [← card_neighborFinset_eq_degree]
  rcases w with v | p
  · let S₁ : Finset (W₀ ⊕ W₁) :=
      ((hajnalCoreGraph m k t).neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩
    let S₂ : Finset (W₀ ⊕ W₁) := (Finset.univ : Finset W₁).map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint S₁ S₂ := by
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hz₁
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hz₂
      simp at h
    have hsub : S₁ ∪ S₂ ⊆ (hajnalGraph s m k t).neighborFinset (.inl v) := by
      intro z hz
      rw [mem_neighborFinset]
      rcases Finset.mem_union.mp hz with hz₁ | hz₂
      · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hz₁
        exact ((hajnalCoreGraph m k t).mem_neighborFinset v v').mp hv'
      · obtain ⟨p', _, rfl⟩ := Finset.mem_map.mp hz₂
        exact trivial
    have hcard₁ : k * t ≤ #S₁ := by
      rw [Finset.card_map, card_neighborFinset_eq_degree]
      exact hajnalCoreGraph_degree_ge (by omega) v
    have hcard₂ : #S₂ = (s - 3) * (2 * k * t) := by
      simp [S₂, W₁]
    have htot : (2 * s - 5) * k * t ≤ #(S₁ ∪ S₂) := by
      rw [Finset.card_union_of_disjoint hdisj, hcard₂]
      have hlin : (2 * s - 5) * k * t = k * t + (s - 3) * (2 * k * t) := by
        have hs1 : 2 * s - 5 = 1 + 2 * (s - 3) := by omega
        rw [hs1]; ring
      omega
    exact htot.trans (Finset.card_le_card hsub)
  · have hs4 : 4 ≤ s := by
      have hp := p.1.isLt
      omega
    let S₁ : Finset (W₀ ⊕ W₁) := (Finset.univ : Finset W₀).map ⟨Sum.inl, Sum.inl_injective⟩
    let S₂ : Finset (W₀ ⊕ W₁) :=
      ((Finset.univ.erase p.1) ×ˢ (Finset.univ : Finset (Fin (2 * k * t)))).map
        ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint S₁ S₂ := by
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hz₁
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hz₂
      simp at h
    have hsub : S₁ ∪ S₂ ⊆ (hajnalGraph s m k t).neighborFinset (.inr p) := by
      intro z hz
      rw [mem_neighborFinset]
      rcases Finset.mem_union.mp hz with hz₁ | hz₂
      · obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hz₁
        exact trivial
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hz₂
        exact (Finset.mem_erase.mp (Finset.mem_product.mp hq).1).1.symm
    have hcard₁ : 3 * k * t ≤ #S₁ := by
      have hc : #S₁ = m.choose k + (m * t + k * t) := by
        simp [S₁, W₀]
      rw [hc]
      nlinarith
    have hcard₂ : #S₂ = (s - 4) * (2 * k * t) := by
      rw [Finset.card_map, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
      have hsub4 : s - 3 - 1 = s - 4 := by omega
      rw [hsub4]
    have htot : (2 * s - 5) * k * t ≤ #(S₁ ∪ S₂) := by
      rw [Finset.card_union_of_disjoint hdisj, hcard₂]
      have hlin : (2 * s - 5) * k * t = 3 * k * t + (s - 4) * (2 * k * t) := by
        have hs1 : 2 * s - 5 = 3 + 2 * (s - 4) := by omega
        rw [hs1]; ring
      omega
    exact htot.trans (Finset.card_le_card hsub)

private lemma not_colorable_hajnalGraph {s m k t C : ℕ} (hk : 1 ≤ k) (h2km : 2 * k ≤ m)
    (hC : C < m - 2 * k + 2) :
    ¬ (hajnalGraph s m k t).Colorable C := by
  intro hcol
  let ι : kneserGraph (Fin m) k →g hajnalGraph s m k t :=
    { toFun := fun u ↦ .inl (.inl u)
      map_rel' := fun h ↦ h }
  have hcolK : (kneserGraph (Fin m) k).Colorable C := hcol.of_hom ι
  have hle : (kneserGraph (Fin m) k).chromaticNumber ≤ (C : ℕ∞) := hcolK.chromaticNumber_le
  rw [chromaticNumber_kneserGraph_fin hk h2km] at hle
  have hle_nat : m - 2 * k + 2 ≤ C := by exact_mod_cast hle
  omega

/-- **Hajnal–Kneser chromatic-threshold non-admissibility**: for `3 ≤ s`, no real parameter
`α < (2 * s - 5) / (2 * s - 3)` is chromatically admissible for the clique
`(⊤ : SimpleGraph (Fin s))`. -/
theorem not_isChromaticAdmissible_top_fin_of_lt {s : ℕ} (hs : 3 ≤ s) {α : ℝ}
    (hα : α < (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3)) :
    ¬ (⊤ : SimpleGraph (Fin s)).IsChromaticAdmissible α := by
  classical
  rw [isChromaticAdmissible_iff]
  rintro ⟨C, hC⟩
  let c : ℕ := max C 1
  have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hden_pos : 0 < 2 * (s : ℝ) - 3 := by linarith
  let D : ℝ := (2 * (s : ℝ) - 5) - α * (2 * (s : ℝ) - 3)
  have hD_pos : 0 < D := by
    have hmul := (lt_div_iff₀ hden_pos).mp hα
    dsimp only [D]
    linarith
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((max α 0 * (c : ℝ) + 1) / D)
  let k : ℕ := max k₀ (c + 1)
  have hck : c < k := lt_of_lt_of_le (Nat.lt_succ_self c) (le_max_right _ _)
  have hk1 : 1 ≤ k := by
    have hc1 : 1 ≤ c := le_max_right C 1
    omega
  let m : ℕ := 2 * k + c
  have h2km : 2 * k ≤ m := Nat.le_add_right _ _
  have hm3k : m < 3 * k := by omega
  obtain ⟨t₀, ht₀⟩ := exists_nat_gt (max α 0 * (m.choose k : ℝ))
  let t : ℕ := max t₀ 1
  have ht1 : 1 ≤ t := le_max_right _ _
  let W := ({u : Finset (Fin m) // u.card = k} ⊕ (Fin m × Fin t) ⊕ Fin (k * t)) ⊕
    (Fin (s - 3) × Fin (2 * k * t))
  let G : SimpleGraph W := hajnalGraph s m k t
  let n : ℕ := Fintype.card W
  have hn_eq : n = m.choose k + ((2 * s - 3) * k + c) * t := by
    have hcardW : n = m.choose k + (m * t + k * t) + (s - 3) * (2 * k * t) := by
      simp [n, W]
    rw [hcardW]
    have h2s : 2 * s - 3 = 3 + 2 * (s - 3) := by omega
    rw [h2s]
    dsimp only [m]
    ring
  have hn_pos : 0 < n := by
    have hch : 0 < m.choose k := Nat.choose_pos (by omega : k ≤ m)
    omega
  let e : W ≃ Fin n := Fintype.equivFin W
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by simp [G'] }
  have hfreeG' : (⊤ : SimpleGraph (Fin s)).Free G' :=
    (free_congr Iso.refl iso).mp (free_top_fin_hajnalGraph hs hm3k)
  have hNonemptyFin : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hminG' : (2 * s - 5) * k * t ≤ G'.minDegree := by
    refine G'.le_minDegree_of_forall_le_degree _ fun y ↦ ?_
    have hdeg_eq : G'.degree y = G.degree (iso.symm y) := (iso.symm.degree_eq y).symm
    rw [hdeg_eq]
    exact hajnalGraph_degree_ge hs h2km (iso.symm y)
  have hdegR : α * (n : ℝ) ≤ (G'.minDegree : ℝ) := by
    have hminR : ((2 * (s : ℝ) - 5) * (k : ℝ) * (t : ℝ)) ≤ (G'.minDegree : ℝ) := by
      have h2s5 : ((2 * s - 5 : ℕ) : ℝ) = 2 * (s : ℝ) - 5 := by
        rw [Nat.cast_sub (by omega : 5 ≤ 2 * s), Nat.cast_mul]; norm_num
      rw [← h2s5]
      exact_mod_cast hminG'
    by_cases hα0 : α ≤ 0
    · have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hnonpos : α * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα0 hn0
      have hkt0 : 0 ≤ (2 * (s : ℝ) - 5) * (k : ℝ) * (t : ℝ) := by
        have h1 : 0 ≤ 2 * (s : ℝ) - 5 := by linarith
        positivity
      linarith
    · push Not at hα0
      have hmaxα : max α 0 = α := max_eq_left hα0.le
      have hk_gt : (α * (c : ℝ) + 1) / D < (k : ℝ) := by
        have hk_le : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k₀ (c + 1)
        rw [hmaxα] at hk₀
        exact hk₀.trans_le hk_le
      have hDk : 1 < D * (k : ℝ) - α * (c : ℝ) := by
        have hmul := (div_lt_iff₀ hD_pos).mp hk_gt
        linarith
      have ht_gt : α * (m.choose k : ℝ) < (t : ℝ) := by
        have ht_le : (t₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_max_left t₀ 1
        rw [hmaxα] at ht₀
        exact ht₀.trans_le ht_le
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
      have hprod : α * (m.choose k : ℝ) < (D * (k : ℝ) - α * (c : ℝ)) * (t : ℝ) := by
        have h1t : 1 * (t : ℝ) < (D * (k : ℝ) - α * (c : ℝ)) * (t : ℝ) :=
          mul_lt_mul_of_pos_right hDk ht_pos
        linarith
      have hnR :
          (n : ℝ) =
            (m.choose k : ℝ) + ((2 * (s : ℝ) - 3) * (k : ℝ) + (c : ℝ)) * (t : ℝ) := by
        rw [hn_eq]
        have h2s3 : ((2 * s - 3 : ℕ) : ℝ) = 2 * (s : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega : 3 ≤ 2 * s), Nat.cast_mul]; norm_num
        push_cast
        rw [h2s3]
      rw [hnR]
      have hexp :
          (D * (k : ℝ) - α * (c : ℝ)) * (t : ℝ) =
            (2 * (s : ℝ) - 5) * (k : ℝ) * (t : ℝ) -
              α * ((2 * (s : ℝ) - 3) * (k : ℝ) + (c : ℝ)) * (t : ℝ) := by
        dsimp only [D]; ring
      linarith
  have hcolG' : G'.Colorable C := hC n G' hfreeG' hdegR
  have hcolG : G.Colorable C := (colorable_congr iso).mpr hcolG'
  have hC_lt : C < m - 2 * k + 2 := by
    have hc_ge : C ≤ c := le_max_left C 1
    dsimp only [m]
    omega
  exact not_colorable_hajnalGraph hk1 h2km hC_lt hcolG

/-- **Hajnal–Kneser chromatic-threshold lower bound for cliques**: for every `s ≥ 3`,
`(2 * s - 5) / (2 * s - 3) ≤ (⊤ : SimpleGraph (Fin s)).chromaticThreshold`. -/
theorem chromaticThreshold_top_fin_ge {s : ℕ} (hs : 3 ≤ s) :
    (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) ≤ (⊤ : SimpleGraph (Fin s)).chromaticThreshold := by
  refine le_csInf (nonempty_chromaticAdmissibleSet _) fun α ⟨_, hα⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  exact not_isChromaticAdmissible_top_fin_of_lt hs hlt hα

/-- Standard Lean axioms lower bound `1 / 3 ≤ (⊤ : SimpleGraph (Fin 3)).chromaticThreshold` on the
  chromatic
threshold of a triangle. -/
theorem one_third_le_chromaticThreshold_top_fin_three :
    (1 / 3 : ℝ) ≤ (⊤ : SimpleGraph (Fin 3)).chromaticThreshold := by
  have h := chromaticThreshold_top_fin_ge (le_rfl : 3 ≤ 3)
  norm_num at h ⊢
  exact h

end HajnalCliqueChromatic

end SimpleGraph
