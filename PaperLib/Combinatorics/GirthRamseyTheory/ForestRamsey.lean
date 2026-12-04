module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth

/-!
# Chromatic Forest Arrowing and Chvátal's Tree–Clique Ramsey Theorem

This module establishes chromatic-number sufficiency criteria for vertex-Ramsey and edge-Ramsey
arrowing of finite families of nonempty finite forests, derives the resulting multicolor product
upper bound for forest edge-Ramsey numbers, proves Chvátal's exact formula for tree–clique Ramsey
numbers together with its path–clique specialization, and formalizes the disconnected-matching
counterexample showing that connectivity is indispensable for Chvátal's lower bound.

## Main declarations

- `SimpleGraph.isVertexRamsey_of_forall_isAcyclic_of_not_colorable_sum`,
  `SimpleGraph.isEdgeRamsey_of_forall_isAcyclic_of_not_colorable_prod`:
  chromatic sum and product sufficiency criteria forcing vertex-Ramsey and edge-Ramsey arrowing of
  finite families of nonempty finite acyclic graphs.
- `SimpleGraph.edgeRamseyNumber_le_prod_sub_one_add_one`:
  multicolor product upper bound `edgeRamseyNumber H ≤ 1 + ∏ i, (Nat.card (W i) - 1)` for finite
  families of nonempty finite forests.
- `SimpleGraph.IsAcyclic.edgeRamseyNumber₂_completeGraph_le`,
  `SimpleGraph.Connected.le_edgeRamseyNumber₂_completeGraph`,
  `SimpleGraph.IsTree.edgeRamseyNumber₂_completeGraph`,
  `SimpleGraph.edgeRamseyNumber₂_pathGraph_completeGraph`:
  forest–clique upper bound, connected–clique block-coloring lower bound, Chvátal's exact
  tree–clique Ramsey theorem `R(T, K_m) = (|W| - 1)(m - 1) + 1`, and the path–clique formula
  `R(P_{t+1}, K_m) = t(m - 1) + 1`.
- `SimpleGraph.isAcyclic_sum_iff`,
  `SimpleGraph.edgeRamseyNumber₂_sum_completeGraph_fin_two_fin_three`,
  `SimpleGraph.edgeRamseyNumber₂_sum_completeGraph_fin_two_lt`,
  `SimpleGraph.exists_isAcyclic_not_connected_edgeRamseyNumber₂_lt`:
  acyclicity of disjoint graph sums and exact evaluation `R(K₂ ⊕g K₂, K₃) = 5 < 7`, witnessing the
  necessity of connectivity in Chvátal's lower bound.
-/

public section

namespace SimpleGraph

/-! ### 1. Chromatic Sufficiency and Multicolor Forest Ramsey Bound -/

/-- **Chromatic sum sufficiency for vertex-Ramsey forest arrowing.** Let `κ` be a finite palette
and `H` a `κ`-indexed family of finite acyclic graphs on nonempty vertex types `W i`. Any finite
simple graph `G` that is not `(∑ i, (Nat.card (W i) - 1))`-colorable is vertex-Ramsey for `H`. -/
theorem isVertexRamsey_of_forall_isAcyclic_of_not_colorable_sum {V κ : Type*} [Finite V]
    [Fintype κ] {W : κ → Type*} [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} (hacyc : ∀ i, (H i).IsAcyclic)
    (hnc : ¬ G.Colorable (∑ i, (Nat.card (W i) - 1))) : G.IsVertexRamsey H := by
  rw [isVertexRamsey_iff_exists_isContained_induce]
  intro c
  obtain ⟨i, hi⟩ :=
    exists_not_colorable_induce_of_not_colorable_sum c (fun i ↦ Nat.card (W i) - 1) hnc
  exact ⟨i, (hacyc i).isContained_of_not_colorable hi⟩

/-- **Chromatic product sufficiency for edge-Ramsey forest arrowing.** Let `κ` be a finite palette
and `H` a `κ`-indexed family of finite acyclic graphs on nonempty vertex types `W i`. Any finite
simple graph `G` that is not `(∏ i, (Nat.card (W i) - 1))`-colorable is edge-Ramsey for `H`. -/
theorem isEdgeRamsey_of_forall_isAcyclic_of_not_colorable_prod {V κ : Type*} [Finite V]
    [Fintype κ] {W : κ → Type*} [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} (hacyc : ∀ i, (H i).IsAcyclic)
    (hnc : ¬ G.Colorable (∏ i, (Nat.card (W i) - 1))) : G.IsEdgeRamsey H := by
  rw [isEdgeRamsey_iff]
  intro C
  obtain ⟨i, hi⟩ :=
    exists_not_colorable_labelGraph_of_not_colorable_prod C (fun i ↦ Nat.card (W i) - 1) hnc
  exact ⟨i, (hacyc i).isContained_of_not_colorable hi⟩

/-- **Multicolor forest edge-Ramsey product bound.** For any finite palette `κ` and any `κ`-indexed
family `H` of finite acyclic graphs on nonempty vertex types `W i`, the multicolor edge-Ramsey
number satisfies `edgeRamseyNumber H ≤ 1 + ∏ i, (Nat.card (W i) - 1)`. -/
theorem edgeRamseyNumber_le_prod_sub_one_add_one {κ : Type*} [Fintype κ] {W : κ → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] {H : ∀ i, SimpleGraph (W i)}
    (hacyc : ∀ i, (H i).IsAcyclic) :
    edgeRamseyNumber H ≤ 1 + ∏ i, (Nat.card (W i) - 1) := by
  rw [edgeRamseyNumber_le_iff]
  refine isEdgeRamsey_of_forall_isAcyclic_of_not_colorable_prod hacyc ?_
  rw [← chromaticNumber_le_iff_colorable, chromaticNumber_top, Fintype.card_fin]
  norm_cast
  omega

/-! ### 2. Chvátal's Exact Tree–Clique Ramsey Theorem -/

/-- **Chvátal's forest–clique upper bound.** For every finite acyclic graph `T` on a nonempty
vertex type `W` and every `m ≥ 1`,
`edgeRamseyNumber₂ T (⊤ : SimpleGraph (Fin m)) ≤ (Nat.card W - 1) * (m - 1) + 1`. -/
theorem IsAcyclic.edgeRamseyNumber₂_completeGraph_le {W : Type*} [Finite W] [Nonempty W]
    {T : SimpleGraph W} (hT : T.IsAcyclic) {m : ℕ} (hm : 1 ≤ m) :
    edgeRamseyNumber₂ T (⊤ : SimpleGraph (Fin m)) ≤ (Nat.card W - 1) * (m - 1) + 1 := by
  set N := (Nat.card W - 1) * (m - 1) + 1
  rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
  intro C
  rw [or_iff_not_imp_right]
  intro hnot1
  have hfree : (C.labelGraph 0).IndepSetFree m := by
    intro s hs
    have hs1 : (C.labelGraph 1).IsNClique m s :=
      (TopEdgeLabeling.labelGraph_one_eq_compl C).symm ▸ (C.labelGraph 0).isNClique_compl.mpr hs
    exact hnot1 ((not_cliqueFree_iff_top_isContained m).mp hs1.not_cliqueFree)
  have hind : (C.labelGraph 0).indepNum ≤ m - 1 := hfree.indepNum_le hm
  have hlt : (Nat.card W - 1) * (C.labelGraph 0).indepNum < Nat.card (Fin N) := by
    rw [Nat.card_fin]
    have hmul : (Nat.card W - 1) * (C.labelGraph 0).indepNum ≤ (Nat.card W - 1) * (m - 1) :=
      Nat.mul_le_mul_left _ hind
    omega
  exact hT.isContained_of_not_colorable (not_colorable_of_mul_indepNum_lt_natCard hlt)

/-- **Block-coloring lower bound for connected–clique Ramsey numbers.** For every finite connected
graph `T` on `W` and every `m ≥ 1`,
`(Nat.card W - 1) * (m - 1) + 1 ≤ edgeRamseyNumber₂ T (⊤ : SimpleGraph (Fin m))`. -/
theorem Connected.le_edgeRamseyNumber₂_completeGraph {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.Connected) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.card W - 1) * (m - 1) + 1 ≤ edgeRamseyNumber₂ T (⊤ : SimpleGraph (Fin m)) := by
  have := hT.nonempty
  have := Fintype.ofFinite W
  have ht1 : 1 ≤ Nat.card W := Nat.card_pos
  set a := Nat.card W - 1
  set b := m - 1
  set M := a * b
  by_contra! hlt
  have hR : (⊤ : SimpleGraph (Fin M)).IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin m)) :=
    edgeRamseyNumber₂_le_iff.mp (Nat.lt_succ_iff.mp hlt)
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · rcases isEdgeRamsey₂_iff.mp hR (fun _ ↦ 0) with h0 | h1
    · obtain ⟨f⟩ := h0
      have hlt0 : (f hT.nonempty.some).val < M := (f hT.nonempty.some).isLt
      omega
    · obtain ⟨g⟩ := h1
      have hlt0 : (g ⟨0, hm⟩).val < M := (g ⟨0, hm⟩).isLt
      omega
  · have ha : 0 < a := Nat.pos_of_mul_pos_right hMpos
    let C : TopEdgeLabeling (Fin M) (Fin 2) :=
      EdgeLabeling.mk (fun u v _ ↦ if u.val / a = v.val / a then 0 else 1)
        (fun u v _ ↦ by simp only [eq_comm])
    rcases isEdgeRamsey₂_iff.mp hR C with h0 | h1
    · obtain ⟨f⟩ := h0
      let w₀ : W := hT.nonempty.some
      have hwalk : ∀ {u v : W}, T.Walk u v → (f u).val / a = (f v).val / a := by
        intro u v p
        induction p with
        | nil => rfl
        | @cons x y z hadj p' ih =>
          have hadj0 : (C.labelGraph 0).Adj (f x) (f y) := f.toHom.map_adj hadj
          rw [TopEdgeLabeling.labelGraph_adj] at hadj0
          obtain ⟨_, hget⟩ := hadj0
          rw [EdgeLabeling.get_mk, ite_eq_left_iff] at hget
          have hdiv : (f x).val / a = (f y).val / a := by
            by_contra hne
            exact absurd (hget hne) one_ne_zero
          exact hdiv.trans ih
      have hconst : ∀ w : W, (f w).val / a = (f w₀).val / a :=
        fun w ↦ (hwalk (hT w₀ w).some).symm
      let φ : W → Fin a := fun w ↦ ⟨(f w).val % a, Nat.mod_lt _ ha⟩
      have hφ : Function.Injective φ := by
        intro w₁ w₂ heq
        have hmod : (f w₁).val % a = (f w₂).val % a := congrArg Fin.val heq
        have hval : (f w₁).val = (f w₂).val := by
          rw [← Nat.div_add_mod (f w₁).val a, ← Nat.div_add_mod (f w₂).val a,
            hconst w₁, hconst w₂, hmod]
        exact f.injective (Fin.ext hval)
      have hcard : Fintype.card W ≤ Fintype.card (Fin a) := Fintype.card_le_of_injective φ hφ
      rw [← Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      omega
    · obtain ⟨g⟩ := h1
      let ψ : Fin m → Fin b := fun i ↦
        ⟨(g i).val / a, (Nat.div_lt_iff_lt_mul ha).mpr (by rw [mul_comm]; exact (g i).isLt)⟩
      have hψ : Function.Injective ψ := by
        intro i j heq
        by_contra hij
        have hadj1 : (C.labelGraph 1).Adj (g i) (g j) := g.toHom.map_adj hij
        rw [TopEdgeLabeling.labelGraph_adj] at hadj1
        obtain ⟨_, hget⟩ := hadj1
        have hdiv : (g i).val / a = (g j).val / a := congrArg Fin.val heq
        rw [EdgeLabeling.get_mk, ite_eq_right_iff] at hget
        exact zero_ne_one (hget hdiv)
      have hcard : Fintype.card (Fin m) ≤ Fintype.card (Fin b) :=
        Fintype.card_le_of_injective ψ hψ
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      omega

/-- **Chvátal's tree–clique Ramsey theorem (1977).** For every finite tree `T` on `W` and every
`m ≥ 1`, `edgeRamseyNumber₂ T (⊤ : SimpleGraph (Fin m)) = (Nat.card W - 1) * (m - 1) + 1`. -/
theorem IsTree.edgeRamseyNumber₂_completeGraph {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {m : ℕ} (hm : 1 ≤ m) :
    edgeRamseyNumber₂ T (⊤ : SimpleGraph (Fin m)) = (Nat.card W - 1) * (m - 1) + 1 := by
  have := hT.connected.nonempty
  exact le_antisymm (hT.isAcyclic.edgeRamseyNumber₂_completeGraph_le hm)
    (hT.connected.le_edgeRamseyNumber₂_completeGraph hm)

/-- **Path–clique Ramsey number formula.** For every `t : ℕ` and `m ≥ 1`,
`edgeRamseyNumber₂ (pathGraph (t + 1)) (⊤ : SimpleGraph (Fin m)) = t * (m - 1) + 1`. -/
theorem edgeRamseyNumber₂_pathGraph_completeGraph (t : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    edgeRamseyNumber₂ (pathGraph (t + 1)) (⊤ : SimpleGraph (Fin m)) = t * (m - 1) + 1 := by
  simpa using (isTree_pathGraph_add_one t).edgeRamseyNumber₂_completeGraph hm

/-! ### 3. Necessity of Connectivity in Chvátal's Lower Bound -/

private lemma isAcyclic_induce_not_inr {V W : Type*} {G : SimpleGraph V} (H : SimpleGraph W)
    (hG : G.IsAcyclic) : ((G ⊕g H).induce {z : V ⊕ W | ∀ w, z ≠ .inr w}).IsAcyclic := by
  let proj : {z : V ⊕ W | ∀ w, z ≠ .inr w} → V
    | ⟨.inl x, _⟩ => x
    | ⟨.inr w, hw⟩ => (hw w rfl).elim
  have hproj_inj : Function.Injective proj := by
    rintro ⟨x₁ | w₁, h₁⟩ ⟨x₂ | w₂, h₂⟩ heq
    · exact Subtype.ext (congrArg Sum.inl heq)
    · exact (h₂ w₂ rfl).elim
    · exact (h₁ w₁ rfl).elim
    · exact (h₁ w₁ rfl).elim
  refine hG.comap ⟨proj, ?_⟩ hproj_inj
  rintro ⟨x₁ | w₁, h₁⟩ ⟨x₂ | w₂, h₂⟩ hadj
  · exact sum_adj_inl.mp (induce_adj.mp hadj)
  · exact (h₂ w₂ rfl).elim
  · exact (h₁ w₁ rfl).elim
  · exact (h₁ w₁ rfl).elim

private lemma not_isCycle_sum_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsAcyclic) (a : V) (c : (G ⊕g H).Walk (.inl a) (.inl a)) : ¬ c.IsCycle := by
  intro hc
  classical
  have hsupp : ∀ z ∈ c.support, z ∈ ({z : V ⊕ W | ∀ w, z ≠ .inr w} : Set (V ⊕ W)) := by
    intro z hz w hzw
    exact not_reachable_sum_inl_inr a w (hzw ▸ (c.takeUntil z hz).reachable)
  have hcyc : (c.induce {z : V ⊕ W | ∀ w, z ≠ .inr w} hsupp).IsCycle :=
    Walk.IsCycle.of_map (f := (Embedding.induce _).toHom) (by rwa [c.map_induce hsupp])
  exact isAcyclic_induce_not_inr H hG _ hcyc

/-- The disjoint sum `G ⊕g H` of two simple graphs is acyclic if and only if both `G` and `H` are
acyclic. -/
@[simp, grind =]
theorem isAcyclic_sum_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    (G ⊕g H).IsAcyclic ↔ G.IsAcyclic ∧ H.IsAcyclic := by
  refine ⟨fun h ↦ ⟨h.embedding Embedding.sumInl, h.embedding Embedding.sumInr⟩, ?_⟩
  rintro ⟨hG, hH⟩ (a | b) c hc
  · exact not_isCycle_sum_inl hG a c hc
  · exact not_isCycle_sum_inl (H := G) hH b (c.map Iso.sumComm.toHom)
      (hc.map Iso.sumComm.injective)

/-- Exact two-color Ramsey number `R(K₂ ⊕g K₂, K₃) = 5` for the disconnected `4`-vertex matching
against `K₃`. -/
theorem edgeRamseyNumber₂_sum_completeGraph_fin_two_fin_three :
    edgeRamseyNumber₂ ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)))
      (⊤ : SimpleGraph (Fin 3)) = 5 := by
  apply le_antisymm
  · rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
    intro C
    by_cases he : ∃ u v : Fin 5, (C.labelGraph 0).Adj u v
    · obtain ⟨u, v, huv⟩ := he
      let S : Finset (Fin 5) := (Finset.univ.erase u).erase v
      by_cases hS : ∃ x ∈ S, ∃ y ∈ S, (C.labelGraph 0).Adj x y
      · obtain ⟨x, hxS, y, hyS, hxy⟩ := hS
        have hxv : x ≠ v := Finset.ne_of_mem_erase hxS
        have hxu : x ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxS)
        have hyv : y ≠ v := Finset.ne_of_mem_erase hyS
        have hyu : y ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hyS)
        let f : Fin 2 ⊕ Fin 2 → Fin 5
          | .inl 0 => u
          | .inl 1 => v
          | .inr 0 => x
          | .inr 1 => y
        have hf_inj : Function.Injective f := by
          rintro (i | i) (j | j) heq
          · fin_cases i <;> fin_cases j <;> dsimp [f] at heq
            exacts [rfl, (huv.ne heq).elim, (huv.ne.symm heq).elim, rfl]
          · fin_cases i <;> fin_cases j <;> dsimp [f] at heq
            exacts [(hxu.symm heq).elim, (hyu.symm heq).elim,
              (hxv.symm heq).elim, (hyv.symm heq).elim]
          · fin_cases i <;> fin_cases j <;> dsimp [f] at heq
            exacts [(hxu heq).elim, (hxv heq).elim, (hyu heq).elim, (hyv heq).elim]
          · fin_cases i <;> fin_cases j <;> dsimp [f] at heq
            exacts [rfl, (hxy.ne heq).elim, (hxy.ne.symm heq).elim, rfl]
        refine Or.inl ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
        rintro (i | i) (j | j) hadj
        · rw [sum_adj_inl] at hadj
          fin_cases i <;> fin_cases j
          exacts [(hadj rfl).elim, huv, huv.symm, (hadj rfl).elim]
        · exact (not_adj_sum_inl_inr i j hadj).elim
        · exact (not_adj_sum_inl_inr j i hadj.symm).elim
        · rw [sum_adj_inr] at hadj
          fin_cases i <;> fin_cases j
          exacts [(hadj rfl).elim, hxy, hxy.symm, (hadj rfl).elim]
      · push Not at hS
        have hcardS : S.card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        have hcl : (C.labelGraph 1).IsNClique 3 S := by
          rw [TopEdgeLabeling.labelGraph_one_eq_compl]
          exact ⟨fun a ha b hb hab ↦ (compl_adj _ _ _).mpr ⟨hab, hS a ha b hb⟩, hcardS⟩
        exact Or.inr ((not_cliqueFree_iff_top_isContained 3).mp hcl.not_cliqueFree)
    · push Not at he
      let emb : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
      exact Or.inr ⟨⟨⟨emb, fun {i j} hij ↦ by
        rw [TopEdgeLabeling.labelGraph_one_eq_compl, compl_adj]
        exact ⟨emb.injective.ne hij, he _ _⟩⟩, emb.injective⟩⟩
  · by_contra! hlt
    have hR : (⊤ : SimpleGraph (Fin 4)).IsEdgeRamsey₂
        ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) (⊤ : SimpleGraph (Fin 3)) :=
      edgeRamseyNumber₂_le_iff.mp (Nat.lt_succ_iff.mp hlt)
    let C : TopEdgeLabeling (Fin 4) (Fin 2) :=
      EdgeLabeling.mk (fun u v _ ↦ if u ≠ 3 ∧ v ≠ 3 then 0 else 1)
        (fun u v _ ↦ by simp only [and_comm])
    rcases isEdgeRamsey₂_iff.mp hR C with h0 | h1
    · obtain ⟨f⟩ := h0
      have hsurj : Function.Surjective f :=
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by decide⟩).2
      obtain ⟨z, hfz⟩ := hsurj 3
      let z' : Fin 2 ⊕ Fin 2 := Sum.map (1 - ·) (1 - ·) z
      have hadj : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).Adj z z' := by
        rcases z with i | i <;> fin_cases i <;> simp [z']
      have hadj0 : (C.labelGraph 0).Adj (f z) (f z') := f.toHom.map_adj hadj
      rw [TopEdgeLabeling.labelGraph_adj] at hadj0
      obtain ⟨_, hget⟩ := hadj0
      rw [EdgeLabeling.get_mk, hfz] at hget
      simp at hget
    · obtain ⟨g⟩ := h1
      have hadj1 : ∀ {i j : Fin 3}, i ≠ j → g i = 3 ∨ g j = 3 := by
        intro i j hij
        have hadjg : (C.labelGraph 1).Adj (g i) (g j) := g.toHom.map_adj hij
        rw [TopEdgeLabeling.labelGraph_adj] at hadjg
        obtain ⟨_, hget⟩ := hadjg
        rw [EdgeLabeling.get_mk, ite_eq_right_iff] at hget
        by_contra! hne3
        exact zero_ne_one (hget hne3)
      rcases hadj1 (by decide : (0 : Fin 3) ≠ 1) with h03 | h13
      · rcases hadj1 (by decide : (1 : Fin 3) ≠ 2) with h13 | h23
        · exact absurd (g.injective (h03.trans h13.symm)) (by decide)
        · exact absurd (g.injective (h03.trans h23.symm)) (by decide)
      · rcases hadj1 (by decide : (0 : Fin 3) ≠ 2) with h03 | h23
        · exact absurd (g.injective (h03.trans h13.symm)) (by decide)
        · exact absurd (g.injective (h13.trans h23.symm)) (by decide)

/-- Strict failure of Chvátal's tree–clique formula for the disconnected `4`-vertex matching
`K₂ ⊕g K₂` against `K₃`: `R(K₂ ⊕g K₂, K₃) = 5 < (4 - 1) * (3 - 1) + 1 = 7`. -/
theorem edgeRamseyNumber₂_sum_completeGraph_fin_two_lt :
    edgeRamseyNumber₂ ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)))
      (⊤ : SimpleGraph (Fin 3)) <
      (Nat.card (Fin 2 ⊕ Fin 2) - 1) * (3 - 1) + 1 := by
  rw [edgeRamseyNumber₂_sum_completeGraph_fin_two_fin_three, Nat.card_sum, Nat.card_fin]
  decide

/-- Connectivity in Chvátal's lower bound cannot be dropped: there exists a disconnected finite
acyclic graph `F` on `Fin 2 ⊕ Fin 2` whose Ramsey number against `K₃` is strictly smaller than
`(Nat.card (Fin 2 ⊕ Fin 2) - 1) * (3 - 1) + 1`. -/
theorem exists_isAcyclic_not_connected_edgeRamseyNumber₂_lt :
    ∃ F : SimpleGraph (Fin 2 ⊕ Fin 2),
      F.IsAcyclic ∧ ¬ F.Connected ∧
        edgeRamseyNumber₂ F (⊤ : SimpleGraph (Fin 3)) <
          (Nat.card (Fin 2 ⊕ Fin 2) - 1) * (3 - 1) + 1 :=
  ⟨(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)),
    isAcyclic_sum_iff.mpr ⟨.of_card_le_two (by simp), .of_card_le_two (by simp)⟩,
    not_connected_sum,
    edgeRamseyNumber₂_sum_completeGraph_fin_two_lt⟩

end SimpleGraph

end
