module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.Domination.Product

/-!
# Domination Polynomial Recurrences

Vertex contraction–deletion, edge elimination–contraction, and vertex-appending recurrences for
domination polynomials of finite `SimpleGraph`s.

## Main declarations

- **Vertex contraction–deletion recurrence**:
  `SimpleGraph.dominationPolynomial_eq_contractVertex_add_deleteVertex`.
- **Edge elimination–contraction recurrence**:
  `SimpleGraph.dominationPolynomial_sub_deleteEdges_eq_pVertexPolynomial_sub`,
  `SimpleGraph.mul_dominationPolynomial_sub_deleteEdges`,
  `SimpleGraph.eval_dominationPolynomial_eq_eval_deleteEdges_add`.
- **Vertex-appending recurrences ($G + e$)**:
  `SimpleGraph.isClique_neighborSet_appendVertex_none`,
  `SimpleGraph.dominationPolynomial_appendVertex_eq_at_none`,
  `SimpleGraph.pVertexPolynomial_appendVertex_none_eq_deleteVertex_sub_pVertexPolynomial`,
  `SimpleGraph.dominationPolynomial_appendVertex_eq_at_some`,
  `SimpleGraph.dominationPolynomial_appendVertex_of_isClique_neighborSet`.
- **Nontrivial witnesses**:
  `SimpleGraph.dominationPolynomial_top_recurrence_witness`,
  `SimpleGraph.eval_dominationPolynomial_top_fin_two_deleteEdges_witness`,
  `SimpleGraph.dominationPolynomial_appendVertex_top_fin_two`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Vertex Contraction–Deletion Recurrence -/

section VertexRecurrence

variable {V : Type*}

private def subtypeNeEmb (u : V) : {v : V // v ≠ u} ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

private lemma mem_map_subtypeNeEmb {u : V} (T : Finset {v : V // v ≠ u}) (w : V) :
    w ∈ T.map (subtypeNeEmb u) ↔ ∃ h : w ≠ u, ⟨w, h⟩ ∈ T := by
  simp only [Finset.mem_map, subtypeNeEmb, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨x, hx, hxw⟩ ↦ ?_, fun ⟨h, hx⟩ ↦ ⟨⟨w, h⟩, hx, rfl⟩⟩
  rcases x with ⟨a, ha⟩
  dsimp only at hxw
  subst hxw
  exact ⟨ha, hx⟩

private lemma notMem_map_subtypeNeEmb_self {u : V} (T : Finset {v : V // v ≠ u}) :
    u ∉ T.map (subtypeNeEmb u) := by
  rw [mem_map_subtypeNeEmb]
  rintro ⟨h, _⟩
  exact h rfl

private def closedNeighborComplToNeEmb (G : SimpleGraph V) (u : V) :
    {v : V // v ∉ G.closedNeighborSet u} ↪ {v : V // v ≠ u} :=
  ⟨fun y ↦ ⟨y.1, fun h ↦ y.2 ((G.mem_closedNeighborSet u y.1).mpr (Or.inl h))⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : {v : V // v ≠ u} ↦ z.1) h)⟩

private lemma notMem_closedNeighborSet_of_ne_of_not_adj {G : SimpleGraph V} {u x : V}
    (hxu : x ≠ u) (hnadj : ¬ G.Adj u x) : x ∉ G.closedNeighborSet u := by
  rw [mem_closedNeighborSet]
  exact not_or.mpr ⟨hxu, hnadj⟩

private lemma isDominatingSet_contractVertex_iff_of_exists_adj (G : SimpleGraph V) (u : V)
    [DecidableEq V] {T : Finset {v : V // v ≠ u}} (hN : ∃ x ∈ T, G.Adj u x.1) :
    (G.contractVertex u).IsDominatingSet (T : Set {v : V // v ≠ u}) ↔
      G.IsDominatingSet ((insert u (T.map (subtypeNeEmb u)) : Finset V) : Set V) := by
  simp only [isDominatingSet_iff, Finset.mem_coe, Finset.mem_insert, mem_map_subtypeNeEmb,
    contractVertex_adj]
  refine ⟨fun h w hw ↦ ?_, fun h y hy ↦ ?_⟩
  · have hwu : w ≠ u := fun heq ↦ hw (Or.inl heq)
    have hwT : (⟨w, hwu⟩ : {v : V // v ≠ u}) ∉ T := fun hmem ↦ hw (Or.inr ⟨hwu, hmem⟩)
    obtain ⟨x, hxT, _, hadj⟩ := h ⟨w, hwu⟩ hwT
    rcases hadj with hwx | ⟨huw, _⟩
    · exact ⟨x.1, Or.inr ⟨x.2, hxT⟩, hwx⟩
    · exact ⟨u, Or.inl rfl, huw.symm⟩
  · by_cases huy : G.Adj u y.1
    · obtain ⟨x, hxT, hux⟩ := hN
      refine ⟨x, hxT, fun heq ↦ hy (heq ▸ hxT), Or.inr ⟨huy, hux⟩⟩
    · have hy_notMem : ¬ (y.1 = u ∨ ∃ h : y.1 ≠ u, ⟨y.1, h⟩ ∈ T) := by
        rintro (heq | ⟨_, hmem⟩)
        · exact y.2 heq
        · exact hy hmem
      obtain ⟨z, hz, hadj⟩ := h y.1 hy_notMem
      rcases hz with rfl | ⟨hz_ne, hzT⟩
      · exact absurd hadj.symm huy
      · exact ⟨⟨z, hz_ne⟩, hzT, fun heq ↦ G.ne_of_adj hadj (congrArg Subtype.val heq),
          Or.inl hadj⟩

private lemma isDominatingSet_deleteVertex_iff_of_exists_adj (G : SimpleGraph V) (u : V)
    {T : Finset {v : V // v ≠ u}} (hN : ∃ x ∈ T, G.Adj u x.1) :
    (G.deleteVertex u).IsDominatingSet (T : Set {v : V // v ≠ u}) ↔
      G.IsDominatingSet ((T.map (subtypeNeEmb u) : Finset V) : Set V) := by
  simp only [isDominatingSet_iff, Finset.mem_coe, mem_map_subtypeNeEmb, deleteVertex_adj]
  refine ⟨fun h w hw ↦ ?_, fun h y hy ↦ ?_⟩
  · by_cases hwu : w = u
    · subst hwu
      obtain ⟨x, hxT, hux⟩ := hN
      exact ⟨x.1, ⟨x.2, hxT⟩, hux⟩
    · have hwT : (⟨w, hwu⟩ : {v : V // v ≠ u}) ∉ T := fun hmem ↦ hw ⟨hwu, hmem⟩
      obtain ⟨x, hxT, hadj⟩ := h ⟨w, hwu⟩ hwT
      exact ⟨x.1, ⟨x.2, hxT⟩, hadj⟩
  · have hy_notMem : ¬ ∃ h : y.1 ≠ u, ⟨y.1, h⟩ ∈ T := fun ⟨_, hmem⟩ ↦ hy hmem
    obtain ⟨z, ⟨hz_ne, hzT⟩, hadj⟩ := h y.1 hy_notMem
    exact ⟨⟨z, hz_ne⟩, hzT, hadj⟩

private lemma isDominatingSet_contractVertex_iff_of_forall_not_adj (G : SimpleGraph V) (u : V)
    {T : Finset {v : V // v ≠ u}} (hN : ∀ x ∈ T, ¬ G.Adj u x.1) :
    (G.contractVertex u).IsDominatingSet (T : Set {v : V // v ≠ u}) ↔
      (G.deleteVertex u).IsDominatingSet (T : Set {v : V // v ≠ u}) := by
  simp only [isDominatingSet_iff, Finset.mem_coe, contractVertex_adj, deleteVertex_adj]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨x, hxT, _, hadj⟩ := h y hy
    exact ⟨x, hxT, hadj.resolve_right fun ⟨_, hux⟩ ↦ hN x hxT hux⟩
  · obtain ⟨x, hxT, hadj⟩ := h y hy
    exact ⟨x, hxT, fun heq ↦ G.ne_of_adj hadj (congrArg Subtype.val heq), Or.inl hadj⟩

private lemma not_isDominatingSet_map_of_forall_not_adj (G : SimpleGraph V) (u : V)
    {T : Finset {v : V // v ≠ u}} (hN : ∀ x ∈ T, ¬ G.Adj u x.1) :
    ¬ G.IsDominatingSet ((T.map (subtypeNeEmb u) : Finset V) : Set V) := by
  intro hdom
  obtain ⟨z, hz, hadj⟩ := hdom u (by simpa using notMem_map_subtypeNeEmb_self T)
  obtain ⟨hz_ne, hzT⟩ := (mem_map_subtypeNeEmb T z).mp (Finset.mem_coe.mp hz)
  exact hN ⟨z, hz_ne⟩ hzT hadj

private lemma isDominatingSet_insert_iff_deleteClosedNeighborhood_of_forall_not_adj
    (G : SimpleGraph V) (u : V) [DecidableEq V] {T : Finset {v : V // v ≠ u}}
    (hN : ∀ x ∈ T, ¬ G.Adj u x.1) :
    G.IsDominatingSet ((insert u (T.map (subtypeNeEmb u)) : Finset V) : Set V) ↔
      (G.deleteClosedNeighborhood u).IsDominatingSet
        ((T.preimage (closedNeighborComplToNeEmb G u)
          (closedNeighborComplToNeEmb G u).injective.injOn :
            Finset {v : V // v ∉ G.closedNeighborSet u}) :
          Set {v : V // v ∉ G.closedNeighborSet u}) := by
  simp only [isDominatingSet_iff, Finset.mem_coe, Finset.mem_insert, mem_map_subtypeNeEmb,
    Finset.mem_preimage, closedNeighborComplToNeEmb, deleteClosedNeighborhood_adj]
  refine ⟨fun h y hy ↦ ?_, fun h w hw ↦ ?_⟩
  · have hy_ne : y.1 ≠ u := fun heq ↦ y.2 ((G.mem_closedNeighborSet u y.1).mpr (Or.inl heq))
    have hy_notMem : ¬ (y.1 = u ∨ ∃ h : y.1 ≠ u, ⟨y.1, h⟩ ∈ T) := by
      rintro (heq | ⟨_, hmem⟩)
      · exact hy_ne heq
      · exact hy hmem
    obtain ⟨z, hz, hadj⟩ := h y.1 hy_notMem
    rcases hz with hzu | ⟨hz_ne, hzT⟩
    · have hadj' : G.Adj u y.1 := hzu ▸ hadj.symm
      exact absurd ((G.mem_closedNeighborSet u y.1).mpr (Or.inr hadj')) y.2
    · exact ⟨⟨z, notMem_closedNeighborSet_of_ne_of_not_adj hz_ne (hN ⟨z, hz_ne⟩ hzT)⟩,
        hzT, hadj⟩
  · by_cases hw_cl : w ∈ G.closedNeighborSet u
    · rw [mem_closedNeighborSet] at hw_cl
      exact ⟨u, Or.inl rfl, (hw_cl.resolve_left fun heq ↦ hw (Or.inl heq)).symm⟩
    · have hw_ne : w ≠ u := fun heq ↦ hw (Or.inl heq)
      have hwT : (⟨w, hw_ne⟩ : {v : V // v ≠ u}) ∉ T := fun hmem ↦ hw (Or.inr ⟨hw_ne, hmem⟩)
      obtain ⟨z, hzT, hadj⟩ := h ⟨w, hw_cl⟩ hwT
      exact ⟨z.1, Or.inr ⟨fun heq ↦ z.2 ((G.mem_closedNeighborSet u z.1).mpr (Or.inl heq)),
        hzT⟩, hadj⟩

private lemma dominationPolynomial_eq_sum_univ_ite [Fintype V] (G : SimpleGraph V)
    [DecidablePred fun S : Finset V ↦ G.IsDominatingSet (S : Set V)] :
    G.dominationPolynomial =
      ∑ S : Finset V, if G.IsDominatingSet (S : Set V) then Polynomial.X ^ S.card else 0 := by
  rw [G.dominationPolynomial_eq_sum_dominatingFinsets, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp

private lemma pVertexPolynomial_eq_sum_univ_ite [Fintype V] (G : SimpleGraph V) (u : V)
    [Fintype {v : V // v ≠ u}]
    [DecidablePred fun T : Finset {v : V // v ≠ u} ↦
      G.IsPVertexDominatingSet u (T : Set {v : V // v ≠ u})] :
    G.pVertexPolynomial u =
      ∑ T : Finset {v : V // v ≠ u},
        if G.IsPVertexDominatingSet u (T : Set {v : V // v ≠ u}) then
          Polynomial.X ^ T.card
        else 0 := by
  rw [G.pVertexPolynomial_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext T
  simp

private lemma sum_filter_notMem_eq_sum_subtypeNe [Fintype V] [DecidableEq V] (u : V)
    [Fintype {v : V // v ≠ u}] (f : Finset V → Polynomial ℤ) :
    ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ u ∉ S), f S =
      ∑ T : Finset {v : V // v ≠ u}, f (T.map (subtypeNeEmb u)) := by
  refine Finset.sum_bij
    (fun S _ ↦ S.preimage (subtypeNeEmb u) (subtypeNeEmb u).injective.injOn)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun S₁ hS₁ S₂ hS₂ hpre ↦ ?_)
    (fun T _ ↦ ⟨T.map (subtypeNeEmb u),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, notMem_map_subtypeNeEmb_self T⟩, ?_⟩)
    (fun S hS ↦ ?_)
  · have hu₁ : u ∉ S₁ := (Finset.mem_filter.mp hS₁).2
    have hu₂ : u ∉ S₂ := (Finset.mem_filter.mp hS₂).2
    ext w
    by_cases hwu : w = u
    · subst hwu; simp [hu₁, hu₂]
    · have hmem : (⟨w, hwu⟩ : {v : V // v ≠ u}) ∈
          S₁.preimage (subtypeNeEmb u) (subtypeNeEmb u).injective.injOn ↔
          (⟨w, hwu⟩ : {v : V // v ≠ u}) ∈
          S₂.preimage (subtypeNeEmb u) (subtypeNeEmb u).injective.injOn := by rw [hpre]
      simpa [subtypeNeEmb] using hmem
  · ext x
    simp [subtypeNeEmb]
  · have hu : u ∉ S := (Finset.mem_filter.mp hS).2
    have hS_eq :
        (S.preimage (subtypeNeEmb u) (subtypeNeEmb u).injective.injOn).map
          (subtypeNeEmb u) = S := by
      ext w
      by_cases hwu : w = u
      · subst hwu
        simp only [notMem_map_subtypeNeEmb_self, hu]
      · simp [hwu, subtypeNeEmb]
    rw [hS_eq]

private lemma sum_filter_mem_eq_sum_subtypeNe [Fintype V] [DecidableEq V] (u : V)
    [Fintype {v : V // v ≠ u}] (f : Finset V → Polynomial ℤ) :
    ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ u ∈ S), f S =
      ∑ T : Finset {v : V // v ≠ u}, f (insert u (T.map (subtypeNeEmb u))) := by
  refine Finset.sum_bij
    (fun S _ ↦ S.preimage (subtypeNeEmb u) (subtypeNeEmb u).injective.injOn)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun S₁ hS₁ S₂ hS₂ hpre ↦ ?_)
    (fun T _ ↦ ⟨insert u (T.map (subtypeNeEmb u)), by simp, ?_⟩)
    (fun S hS ↦ ?_)
  · have hu₁ : u ∈ S₁ := (Finset.mem_filter.mp hS₁).2
    have hu₂ : u ∈ S₂ := (Finset.mem_filter.mp hS₂).2
    ext w
    by_cases hwu : w = u
    · subst hwu; simp [hu₁, hu₂]
    · have hmem : (⟨w, hwu⟩ : {v : V // v ≠ u}) ∈
          S₁.preimage (subtypeNeEmb u) (subtypeNeEmb u).injective.injOn ↔
          (⟨w, hwu⟩ : {v : V // v ≠ u}) ∈
          S₂.preimage (subtypeNeEmb u) (subtypeNeEmb u).injective.injOn := by rw [hpre]
      simpa [subtypeNeEmb] using hmem
  · ext x
    simp [subtypeNeEmb, x.2]
  · have hu : u ∈ S := (Finset.mem_filter.mp hS).2
    have hS_eq : insert u
        ((S.preimage (subtypeNeEmb u) (subtypeNeEmb u).injective.injOn).map
          (subtypeNeEmb u)) = S := by
      ext w
      by_cases hwu : w = u
      · subst hwu; simp [hu]
      · simp [hwu, subtypeNeEmb]
    rw [hS_eq]

private lemma dominationPolynomial_eq_sum_subtypeNe [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) [Fintype {v : V // v ≠ u}]
    [DecidablePred fun S : Finset V ↦ G.IsDominatingSet (S : Set V)] :
    G.dominationPolynomial =
      ∑ T : Finset {v : V // v ≠ u},
        ((if G.IsDominatingSet ((insert u (T.map (subtypeNeEmb u)) : Finset V) : Set V)
          then Polynomial.X * Polynomial.X ^ T.card else 0) +
         (if G.IsDominatingSet ((T.map (subtypeNeEmb u) : Finset V) : Set V)
          then Polynomial.X ^ T.card else 0)) := by
  rw [dominationPolynomial_eq_sum_univ_ite, Finset.sum_add_distrib]
  have hpart : (Finset.univ : Finset (Finset V)) =
      Finset.univ.filter (fun S : Finset V ↦ u ∈ S) ∪
      Finset.univ.filter (fun S : Finset V ↦ u ∉ S) := by
    ext S
    simp [em]
  have hdisj : Disjoint (Finset.univ.filter fun S : Finset V ↦ u ∈ S)
      (Finset.univ.filter fun S : Finset V ↦ u ∉ S) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    exact h2 h1
  rw [hpart, Finset.sum_union hdisj, sum_filter_mem_eq_sum_subtypeNe u,
    sum_filter_notMem_eq_sum_subtypeNe u]
  congr 1
  · refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.card_insert_of_notMem (notMem_map_subtypeNeEmb_self T), Finset.card_map, pow_succ']
  · refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.card_map]

private lemma dominationPolynomial_deleteClosedNeighborhood_eq_sum_subtypeNe
    (G : SimpleGraph V) (u : V) [Fintype {v : V // v ≠ u}]
    [Fintype {v : V // v ∉ G.closedNeighborSet u}]
    [DecidablePred fun T : Finset {v : V // v ≠ u} ↦
      (∀ x ∈ T, ¬ G.Adj u x.1) ∧
        (G.deleteClosedNeighborhood u).IsDominatingSet
          ((T.preimage (closedNeighborComplToNeEmb G u)
            (closedNeighborComplToNeEmb G u).injective.injOn :
              Finset {v : V // v ∉ G.closedNeighborSet u}) :
            Set {v : V // v ∉ G.closedNeighborSet u})] :
    (G.deleteClosedNeighborhood u).dominationPolynomial =
      ∑ T : Finset {v : V // v ≠ u},
        if (∀ x ∈ T, ¬ G.Adj u x.1) ∧
          (G.deleteClosedNeighborhood u).IsDominatingSet
            ((T.preimage (closedNeighborComplToNeEmb G u)
              (closedNeighborComplToNeEmb G u).injective.injOn :
                Finset {v : V // v ∉ G.closedNeighborSet u}) :
              Set {v : V // v ∉ G.closedNeighborSet u})
        then Polynomial.X ^ T.card else 0 := by
  classical
  rw [dominationPolynomial_eq_sum_univ_ite, ← Finset.sum_filter, ← Finset.sum_filter]
  let f := closedNeighborComplToNeEmb G u
  refine Finset.sum_bij (fun U _ ↦ U.map f)
    (fun U hU ↦ ?_)
    (fun U₁ _ U₂ _ hmap ↦ Finset.map_injective f hmap)
    (fun T hT ↦ ?_)
    (fun U _ ↦ by rw [Finset.card_map])
  · have hdom : (G.deleteClosedNeighborhood u).IsDominatingSet
        (U : Set {v : V // v ∉ G.closedNeighborSet u}) := (Finset.mem_filter.mp hU).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro x hx hadj
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2 ((G.mem_closedNeighborSet u y.1).mpr (Or.inr hadj))
    · convert hdom using 1
      ext y
      simp [f]
  · obtain ⟨hno, hdom⟩ := (Finset.mem_filter.mp hT).2
    refine ⟨T.preimage f f.injective.injOn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom⟩, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_preimage]
    refine ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ?_⟩
    exact ⟨⟨x.1, notMem_closedNeighborSet_of_ne_of_not_adj x.2 (hno x hx)⟩, hx, rfl⟩

/-- **Vertex contraction–deletion recurrence** for the domination polynomial: for any finite graph
`G` and any vertex `u` of `G`,
$$D(G, x) = x\,D(G/u, x) + D(G - u, x) + x\,D(G - N[u], x) - (1 + x)\,p_u(G, x).$$ -/
theorem dominationPolynomial_eq_contractVertex_add_deleteVertex [Fintype V]
    (G : SimpleGraph V) (u : V) [Fintype {v : V // v ≠ u}]
    [Fintype {v : V // v ∉ G.closedNeighborSet u}] :
    G.dominationPolynomial =
      Polynomial.X * (G.contractVertex u).dominationPolynomial +
        (G.deleteVertex u).dominationPolynomial +
        Polynomial.X * (G.deleteClosedNeighborhood u).dominationPolynomial -
        (1 + Polynomial.X) * G.pVertexPolynomial u := by
  classical
  rw [dominationPolynomial_eq_sum_subtypeNe G u,
    dominationPolynomial_eq_sum_univ_ite (G.contractVertex u),
    dominationPolynomial_eq_sum_univ_ite (G.deleteVertex u),
    dominationPolynomial_deleteClosedNeighborhood_eq_sum_subtypeNe G u,
    pVertexPolynomial_eq_sum_univ_ite G u,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hN : ∃ x ∈ T, G.Adj u x.1
  · have h1 := isDominatingSet_contractVertex_iff_of_exists_adj G u hN
    have h2 := isDominatingSet_deleteVertex_iff_of_exists_adj G u hN
    have hnot : ¬ ∀ x ∈ T, ¬ G.Adj u x.1 := by
      push Not
      exact hN
    have hp : ¬ G.IsPVertexDominatingSet u (T : Set {v : V // v ≠ u}) := fun h ↦
      hnot fun x hx ↦ h.2 x hx
    simp only [h1, h2, hnot, hp, false_and, ↓reduceIte, mul_zero, add_zero, sub_zero]
    split_ifs <;> ring
  · have hall : ∀ x ∈ T, ¬ G.Adj u x.1 := by
      push Not at hN
      exact hN
    have h1 := isDominatingSet_contractVertex_iff_of_forall_not_adj G u hall
    have h2 := not_isDominatingSet_map_of_forall_not_adj G u hall
    have h3 := isDominatingSet_insert_iff_deleteClosedNeighborhood_of_forall_not_adj G u hall
    have hp : G.IsPVertexDominatingSet u (T : Set {v : V // v ≠ u}) ↔
        (G.deleteVertex u).IsDominatingSet (T : Set {v : V // v ≠ u}) := by
      simp only [isPVertexDominatingSet_iff, Finset.mem_coe]
      exact and_iff_left hall
    have h4 : ((∀ x ∈ T, ¬ G.Adj u x.1) ∧
          (G.deleteClosedNeighborhood u).IsDominatingSet
            ((T.preimage (closedNeighborComplToNeEmb G u)
              (closedNeighborComplToNeEmb G u).injective.injOn :
                Finset {v : V // v ∉ G.closedNeighborSet u}) :
              Set {v : V // v ∉ G.closedNeighborSet u})) ↔
        (G.deleteClosedNeighborhood u).IsDominatingSet
          ((T.preimage (closedNeighborComplToNeEmb G u)
            (closedNeighborComplToNeEmb G u).injective.injOn :
              Finset {v : V // v ∉ G.closedNeighborSet u}) :
            Set {v : V // v ∉ G.closedNeighborSet u}) := and_iff_right hall
    simp only [h1, h2, h3, h4, hp, ↓reduceIte, add_zero]
    split_ifs <;> ring

end VertexRecurrence

/-! ### 2. Edge Elimination–Contraction Recurrence -/

section EdgeRecurrence

variable {V : Type*}

private lemma deleteEdges_singleton_deleteVertex_left (G : SimpleGraph V) (u v : V) :
    (G.deleteEdges {s(u, v)}).deleteVertex u = G.deleteVertex u := by
  ext x y
  simp only [deleteVertex_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, not_or,
    not_and]
  exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, ⟨fun h _ ↦ x.2 h, fun _ h ↦ y.2 h⟩⟩⟩

private lemma deleteEdges_singleton_deleteVertex_right (G : SimpleGraph V) (u v : V) :
    (G.deleteEdges {s(u, v)}).deleteVertex v = G.deleteVertex v := by
  rw [Sym2.eq_swap]
  exact deleteEdges_singleton_deleteVertex_left G v u

private lemma isDominatingSet_deleteEdges_singleton_iff_of_mem_of_mem (G : SimpleGraph V)
    (u v : V) {S : Set V} (hu : u ∈ S) (hv : v ∈ S) :
    (G.deleteEdges {s(u, v)}).IsDominatingSet S ↔ G.IsDominatingSet S := by
  simp only [isDominatingSet_iff, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨z, hz, hadj, _⟩ := h w hw
    exact ⟨z, hz, hadj⟩
  · obtain ⟨z, hz, hadj⟩ := h w hw
    refine ⟨z, hz, hadj, ?_⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact hw hu
    · exact hw hv

private lemma isDominatingSet_deleteEdges_singleton_iff_of_notMem_of_notMem (G : SimpleGraph V)
    (u v : V) {S : Set V} (hu : u ∉ S) (hv : v ∉ S) :
    (G.deleteEdges {s(u, v)}).IsDominatingSet S ↔ G.IsDominatingSet S := by
  simp only [isDominatingSet_iff, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨z, hz, hadj, _⟩ := h w hw
    exact ⟨z, hz, hadj⟩
  · obtain ⟨z, hz, hadj⟩ := h w hw
    refine ⟨z, hz, hadj, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact hv hz
    · exact hu hz

private lemma sum_filter_notMem_domination_eq_deleteVertex_sub_pVertexPolynomial
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u : V) [Fintype {v : V // v ≠ u}]
    [DecidablePred fun S : Finset V ↦ G.IsDominatingSet (S : Set V)] :
    ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ u ∉ S),
        (if G.IsDominatingSet (S : Set V) then (Polynomial.X : Polynomial ℤ) ^ S.card else 0) =
      (G.deleteVertex u).dominationPolynomial - G.pVertexPolynomial u := by
  classical
  rw [sum_filter_notMem_eq_sum_subtypeNe u,
    dominationPolynomial_eq_sum_univ_ite (G.deleteVertex u),
    pVertexPolynomial_eq_sum_univ_ite G u, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.card_map]
  by_cases hN : ∃ x ∈ T, G.Adj u x.1
  · have h1 := isDominatingSet_deleteVertex_iff_of_exists_adj G u hN
    have hp : ¬ G.IsPVertexDominatingSet u (T : Set {v : V // v ≠ u}) := fun h ↦ by
      obtain ⟨x, hxT, hux⟩ := hN
      exact h.2 x hxT hux
    simp only [h1, hp, ↓reduceIte, sub_zero]
  · have hall : ∀ x ∈ T, ¬ G.Adj u x.1 := by
      push Not at hN
      exact hN
    have h2 := not_isDominatingSet_map_of_forall_not_adj G u hall
    have hp : G.IsPVertexDominatingSet u (T : Set {v : V // v ≠ u}) ↔
        (G.deleteVertex u).IsDominatingSet (T : Set {v : V // v ≠ u}) := by
      simp only [isPVertexDominatingSet_iff, Finset.mem_coe]
      exact and_iff_left hall
    simp only [h2, hp, ↓reduceIte]
    split_ifs <;> ring

/-- Intermediate edge-deletion identity expressing $D(G, x) - D(G - e, x)$ in terms of the
differences of $p_u$ and $p_v$ between $G - e$ and $G$:
$$D(G, x) - D(G - e, x) = (p_u(G - e, x) - p_u(G, x)) + (p_v(G - e, x) - p_v(G, x)).$$ -/
theorem dominationPolynomial_sub_deleteEdges_eq_pVertexPolynomial_sub [Fintype V]
    (G : SimpleGraph V) (u v : V) :
    G.dominationPolynomial - (G.deleteEdges {s(u, v)}).dominationPolynomial =
      ((G.deleteEdges {s(u, v)}).pVertexPolynomial u - G.pVertexPolynomial u) +
        ((G.deleteEdges {s(u, v)}).pVertexPolynomial v - G.pVertexPolynomial v) := by
  classical
  have hdel_u := deleteEdges_singleton_deleteVertex_left G u v
  have hdel_v := deleteEdges_singleton_deleteVertex_right G u v
  let f : Finset V → Polynomial ℤ := fun S ↦
    (if G.IsDominatingSet (S : Set V) then Polynomial.X ^ S.card else 0) -
      (if (G.deleteEdges {s(u, v)}).IsDominatingSet (S : Set V) then Polynomial.X ^ S.card else 0)
  have h1 : (G.deleteEdges {s(u, v)}).pVertexPolynomial u - G.pVertexPolynomial u =
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ u ∉ S), f S := by
    simp only [f]
    rw [Finset.sum_sub_distrib,
      sum_filter_notMem_domination_eq_deleteVertex_sub_pVertexPolynomial G u,
      sum_filter_notMem_domination_eq_deleteVertex_sub_pVertexPolynomial
        (G.deleteEdges {s(u, v)}) u, hdel_u]
    ring
  have h2 : (G.deleteEdges {s(u, v)}).pVertexPolynomial v - G.pVertexPolynomial v =
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ v ∉ S), f S := by
    simp only [f]
    rw [Finset.sum_sub_distrib,
      sum_filter_notMem_domination_eq_deleteVertex_sub_pVertexPolynomial G v,
      sum_filter_notMem_domination_eq_deleteVertex_sub_pVertexPolynomial
        (G.deleteEdges {s(u, v)}) v, hdel_v]
    ring
  rw [h1, h2, dominationPolynomial_eq_sum_univ_ite G,
    dominationPolynomial_eq_sum_univ_ite (G.deleteEdges {s(u, v)}), ← Finset.sum_sub_distrib]
  change ∑ S : Finset V, f S =
    (∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ u ∉ S), f S) +
      (∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ v ∉ S), f S)
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · have hiff := isDominatingSet_deleteEdges_singleton_iff_of_mem_of_mem G u v hu hv
    simp [f, hu, hv, hiff]
  · simp [hu, hv]
  · simp [hu, hv]
  · have hiff := isDominatingSet_deleteEdges_singleton_iff_of_notMem_of_notMem G u v hu hv
    simp [f, hu, hv, hiff]

/-- **Edge elimination–contraction recurrence** (cleared-denominator polynomial form in
$\mathbb{Z}[x]$): for any finite graph `G` and arbitrary vertices `u v : V` (not necessarily
adjacent), letting $e = \{u, v\}$,
$$(x - 1)\bigl(D(G, x) - D(G - e, x)\bigr) = x\bigl(D((G - e)/u, x) + D((G - e)/v, x)
  - D(G/u, x) - D(G/v, x) - D(G - N[u], x) - D(G - N[v], x)
  + D((G - e) - N[u], x) + D((G - e) - N[v], x)\bigr).$$ -/
theorem mul_dominationPolynomial_sub_deleteEdges [Fintype V] (G : SimpleGraph V) (u v : V)
    [Fintype {w : V // w ≠ u}] [Fintype {w : V // w ≠ v}]
    [Fintype {w : V // w ∉ G.closedNeighborSet u}]
    [Fintype {w : V // w ∉ G.closedNeighborSet v}]
    [Fintype {w : V // w ∉ (G.deleteEdges {s(u, v)}).closedNeighborSet u}]
    [Fintype {w : V // w ∉ (G.deleteEdges {s(u, v)}).closedNeighborSet v}] :
    (Polynomial.X - 1) *
        (G.dominationPolynomial - (G.deleteEdges {s(u, v)}).dominationPolynomial) =
      Polynomial.X *
        (((G.deleteEdges {s(u, v)}).contractVertex u).dominationPolynomial +
          ((G.deleteEdges {s(u, v)}).contractVertex v).dominationPolynomial -
          (G.contractVertex u).dominationPolynomial -
          (G.contractVertex v).dominationPolynomial -
          (G.deleteClosedNeighborhood u).dominationPolynomial -
          (G.deleteClosedNeighborhood v).dominationPolynomial +
          ((G.deleteEdges {s(u, v)}).deleteClosedNeighborhood u).dominationPolynomial +
          ((G.deleteEdges {s(u, v)}).deleteClosedNeighborhood v).dominationPolynomial) := by
  have hGu := G.dominationPolynomial_eq_contractVertex_add_deleteVertex u
  have hGv := G.dominationPolynomial_eq_contractVertex_add_deleteVertex v
  have hGeu := (G.deleteEdges {s(u, v)}).dominationPolynomial_eq_contractVertex_add_deleteVertex u
  have hGev := (G.deleteEdges {s(u, v)}).dominationPolynomial_eq_contractVertex_add_deleteVertex v
  have hdel_u : ((G.deleteEdges {s(u, v)}).deleteVertex u).dominationPolynomial =
      (G.deleteVertex u).dominationPolynomial := by
    rw [deleteEdges_singleton_deleteVertex_left]
  have hdel_v : ((G.deleteEdges {s(u, v)}).deleteVertex v).dominationPolynomial =
      (G.deleteVertex v).dominationPolynomial := by
    rw [deleteEdges_singleton_deleteVertex_right]
  have hsub := G.dominationPolynomial_sub_deleteEdges_eq_pVertexPolynomial_sub u v
  linear_combination (1 + Polynomial.X) * hsub - hGu - hGv + hGeu + hGev + hdel_u + hdel_v

/-- **Edge elimination–contraction recurrence** (rational evaluated form in any field $\mathbb{F}$
at $x \neq 1$): for any finite graph `G` and vertices `u v : V`,
$$D(G, x) = D(G - e, x) + \frac{x}{x - 1}\bigl(D((G - e)/u, x) + D((G - e)/v, x)
  - D(G/u, x) - D(G/v, x) - D(G - N[u], x) - D(G - N[v], x)
  + D((G - e) - N[u], x) + D((G - e) - N[v], x)\bigr).$$ -/
theorem eval_dominationPolynomial_eq_eval_deleteEdges_add [Fintype V] (G : SimpleGraph V)
    (u v : V) [Fintype {w : V // w ≠ u}] [Fintype {w : V // w ≠ v}]
    [Fintype {w : V // w ∉ G.closedNeighborSet u}]
    [Fintype {w : V // w ∉ G.closedNeighborSet v}]
    [Fintype {w : V // w ∉ (G.deleteEdges {s(u, v)}).closedNeighborSet u}]
    [Fintype {w : V // w ∉ (G.deleteEdges {s(u, v)}).closedNeighborSet v}]
    {𝔽 : Type*} [Field 𝔽] {x : 𝔽} (hx : x ≠ 1) :
    Polynomial.eval₂ (Int.castRingHom 𝔽) x G.dominationPolynomial =
      Polynomial.eval₂ (Int.castRingHom 𝔽) x (G.deleteEdges {s(u, v)}).dominationPolynomial +
        x / (x - 1) *
          (Polynomial.eval₂ (Int.castRingHom 𝔽) x
              ((G.deleteEdges {s(u, v)}).contractVertex u).dominationPolynomial +
            Polynomial.eval₂ (Int.castRingHom 𝔽) x
              ((G.deleteEdges {s(u, v)}).contractVertex v).dominationPolynomial -
            Polynomial.eval₂ (Int.castRingHom 𝔽) x (G.contractVertex u).dominationPolynomial -
            Polynomial.eval₂ (Int.castRingHom 𝔽) x (G.contractVertex v).dominationPolynomial -
            Polynomial.eval₂ (Int.castRingHom 𝔽) x
              (G.deleteClosedNeighborhood u).dominationPolynomial -
            Polynomial.eval₂ (Int.castRingHom 𝔽) x
              (G.deleteClosedNeighborhood v).dominationPolynomial +
            Polynomial.eval₂ (Int.castRingHom 𝔽) x
              ((G.deleteEdges {s(u, v)}).deleteClosedNeighborhood u).dominationPolynomial +
            Polynomial.eval₂ (Int.castRingHom 𝔽) x
              ((G.deleteEdges {s(u, v)}).deleteClosedNeighborhood v).dominationPolynomial) := by
  have hmul := congrArg (Polynomial.eval₂ (Int.castRingHom 𝔽) x)
    (G.mul_dominationPolynomial_sub_deleteEdges u v)
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_X, Polynomial.eval₂_one] at hmul
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hdiff : Polynomial.eval₂ (Int.castRingHom 𝔽) x G.dominationPolynomial -
      Polynomial.eval₂ (Int.castRingHom 𝔽) x (G.deleteEdges {s(u, v)}).dominationPolynomial =
      x / (x - 1) *
        (Polynomial.eval₂ (Int.castRingHom 𝔽) x
            ((G.deleteEdges {s(u, v)}).contractVertex u).dominationPolynomial +
          Polynomial.eval₂ (Int.castRingHom 𝔽) x
            ((G.deleteEdges {s(u, v)}).contractVertex v).dominationPolynomial -
          Polynomial.eval₂ (Int.castRingHom 𝔽) x (G.contractVertex u).dominationPolynomial -
          Polynomial.eval₂ (Int.castRingHom 𝔽) x (G.contractVertex v).dominationPolynomial -
          Polynomial.eval₂ (Int.castRingHom 𝔽) x
            (G.deleteClosedNeighborhood u).dominationPolynomial -
          Polynomial.eval₂ (Int.castRingHom 𝔽) x
            (G.deleteClosedNeighborhood v).dominationPolynomial +
          Polynomial.eval₂ (Int.castRingHom 𝔽) x
            ((G.deleteEdges {s(u, v)}).deleteClosedNeighborhood u).dominationPolynomial +
          Polynomial.eval₂ (Int.castRingHom 𝔽) x
            ((G.deleteEdges {s(u, v)}).deleteClosedNeighborhood v).dominationPolynomial) := by
    apply mul_left_cancel₀ hx1
    calc
      (x - 1) * (Polynomial.eval₂ (Int.castRingHom 𝔽) x G.dominationPolynomial -
          Polynomial.eval₂ (Int.castRingHom 𝔽) x (G.deleteEdges {s(u, v)}).dominationPolynomial)
          = x * (Polynomial.eval₂ (Int.castRingHom 𝔽) x
              ((G.deleteEdges {s(u, v)}).contractVertex u).dominationPolynomial +
            Polynomial.eval₂ (Int.castRingHom 𝔽) x
              ((G.deleteEdges {s(u, v)}).contractVertex v).dominationPolynomial -
            Polynomial.eval₂ (Int.castRingHom 𝔽) x (G.contractVertex u).dominationPolynomial -
            Polynomial.eval₂ (Int.castRingHom 𝔽) x (G.contractVertex v).dominationPolynomial -
            Polynomial.eval₂ (Int.castRingHom 𝔽) x
              (G.deleteClosedNeighborhood u).dominationPolynomial -
            Polynomial.eval₂ (Int.castRingHom 𝔽) x
              (G.deleteClosedNeighborhood v).dominationPolynomial +
            Polynomial.eval₂ (Int.castRingHom 𝔽) x
              ((G.deleteEdges {s(u, v)}).deleteClosedNeighborhood u).dominationPolynomial +
            Polynomial.eval₂ (Int.castRingHom 𝔽) x
              ((G.deleteEdges {s(u, v)}).deleteClosedNeighborhood v).dominationPolynomial) := hmul
      _ = (x - 1) * (x / (x - 1) *
            (Polynomial.eval₂ (Int.castRingHom 𝔽) x
                ((G.deleteEdges {s(u, v)}).contractVertex u).dominationPolynomial +
              Polynomial.eval₂ (Int.castRingHom 𝔽) x
                ((G.deleteEdges {s(u, v)}).contractVertex v).dominationPolynomial -
              Polynomial.eval₂ (Int.castRingHom 𝔽) x (G.contractVertex u).dominationPolynomial -
              Polynomial.eval₂ (Int.castRingHom 𝔽) x (G.contractVertex v).dominationPolynomial -
              Polynomial.eval₂ (Int.castRingHom 𝔽) x
                (G.deleteClosedNeighborhood u).dominationPolynomial -
              Polynomial.eval₂ (Int.castRingHom 𝔽) x
                (G.deleteClosedNeighborhood v).dominationPolynomial +
              Polynomial.eval₂ (Int.castRingHom 𝔽) x
                ((G.deleteEdges {s(u, v)}).deleteClosedNeighborhood u).dominationPolynomial +
              Polynomial.eval₂ (Int.castRingHom 𝔽) x
                ((G.deleteEdges {s(u, v)}).deleteClosedNeighborhood v).dominationPolynomial)) := by
          rw [← mul_assoc, mul_div_cancel₀ _ hx1]
  exact eq_add_of_sub_eq' hdiff

end EdgeRecurrence

/-! ### 3. Vertex-Appending Recurrences ($G + e$) -/

section AppendVertexRecurrence

variable {V : Type*}

/-- The open neighborhood of the appended pendant vertex `none` in `G.appendVertex v` is a
singleton, hence a clique. -/
theorem isClique_neighborSet_appendVertex_none (G : SimpleGraph V) (v : V) :
    (G.appendVertex v).IsClique ((G.appendVertex v).neighborSet none) := by
  intro x hx y hy hxy
  rcases x with _ | a
  · exact absurd hx (G.not_appendVertex_adj_none_none v)
  · rcases y with _ | b
    · exact absurd hy (G.not_appendVertex_adj_none_none v)
    · have ha : a = v := (G.appendVertex_adj_none_some v a).mp hx
      have hb : b = v := (G.appendVertex_adj_none_some v b).mp hy
      exact absurd (congrArg some (ha.trans hb.symm)) hxy

/-- Applying the vertex contraction–deletion recurrence at the pendant vertex `none` of
`G.appendVertex v` yields
$$D(G + e, x) = (1 + x)\,D(G, x) + x\,D(G - v, x) - (1 + x)\,p_{\mathrm{none}}(G + e, x).$$ -/
theorem dominationPolynomial_appendVertex_eq_at_none [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype {w : V // w ≠ v}] :
    (G.appendVertex v).dominationPolynomial =
      (1 + Polynomial.X) * G.dominationPolynomial +
        Polynomial.X * (G.deleteVertex v).dominationPolynomial -
        (1 + Polynomial.X) * (G.appendVertex v).pVertexPolynomial none := by
  classical
  have hrec := (G.appendVertex v).dominationPolynomial_eq_contractVertex_add_deleteVertex none
  have hcon : ((G.appendVertex v).contractVertex none).dominationPolynomial =
      ((G.appendVertex v).deleteVertex none).dominationPolynomial :=
    (G.appendVertex v).dominationPolynomial_contractVertex_eq_deleteVertex_of_isClique_neighborSet
      none (G.isClique_neighborSet_appendVertex_none v)
  have hdel : ((G.appendVertex v).deleteVertex none).dominationPolynomial =
      G.dominationPolynomial :=
    (G.appendVertexDeleteNoneIso v).dominationPolynomial_eq
  have hdelN : ((G.appendVertex v).deleteClosedNeighborhood none).dominationPolynomial =
      (G.deleteVertex v).dominationPolynomial :=
    (G.appendVertexDeleteClosedNeighborhoodNoneIso v).dominationPolynomial_eq
  rw [hrec, hcon, hdel, hdelN]
  ring

/-- The auxiliary polynomial at the pendant vertex `none` of `G.appendVertex v` satisfies
$$p_{\mathrm{none}}(G + e, x) = D(G - v, x) - p_v(G, x).$$ -/
theorem pVertexPolynomial_appendVertex_none_eq_deleteVertex_sub_pVertexPolynomial [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype {w : V // w ≠ v}] :
    (G.appendVertex v).pVertexPolynomial none =
      (G.deleteVertex v).dominationPolynomial - G.pVertexPolynomial v := by
  classical
  have hdom_iff : ∀ T : Finset {w : Option V // w ≠ none},
      (G.appendVertex v).IsPVertexDominatingSet none (T : Set {w : Option V // w ≠ none}) ↔
        G.IsDominatingSet
          ((T.map (G.appendVertexDeleteNoneIso v).toEquiv.toEmbedding : Finset V) : Set V) ∧
          v ∉ T.map (G.appendVertexDeleteNoneIso v).toEquiv.toEmbedding := by
    intro T
    rw [isPVertexDominatingSet_iff]
    refine and_congr ?_ ?_
    · have himg := ((G.appendVertexDeleteNoneIso v).isDominatingSet_image_iff
        (T : Set {w : Option V // w ≠ none})).symm
      simpa [Finset.coe_map] using himg
    · simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      constructor
      · rintro h ⟨⟨_ | a, ha⟩, hxT, hav⟩
        · exact ha rfl
        · have hav' : a = v := by simpa using hav
          exact h ⟨some a, ha⟩ hxT ((G.appendVertex_adj_none_some v a).mpr hav')
      · rintro h ⟨_ | a, ha⟩ hxT hadj
        · exact ha rfl
        · exact h ⟨⟨some a, ha⟩, hxT, by simpa using (G.appendVertex_adj_none_some v a).mp hadj⟩
  rw [← sum_filter_notMem_domination_eq_deleteVertex_sub_pVertexPolynomial G v,
    pVertexPolynomial_eq_sum_univ_ite, ← Finset.sum_filter]
  have hfilter : (∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ v ∉ S),
      if G.IsDominatingSet (S : Set V) then (Polynomial.X : Polynomial ℤ) ^ S.card else 0) =
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter
          (fun S : Finset V ↦ v ∉ S ∧ G.IsDominatingSet (S : Set V)),
        (Polynomial.X : Polynomial ℤ) ^ S.card := by
    rw [← Finset.sum_filter, Finset.filter_filter]
  rw [hfilter]
  let e := (G.appendVertexDeleteNoneIso v).toEquiv.toEmbedding
  refine Finset.sum_bij (fun T _ ↦ T.map e)
    (fun T hT ↦ ?_)
    (fun T₁ _ T₂ _ hmap ↦ Finset.map_injective e hmap)
    (fun S hS ↦ ?_)
    (fun T _ ↦ by rw [Finset.card_map])
  · have hp := (hdom_iff T).mp (Finset.mem_filter.mp hT).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2, hp.1⟩
  · obtain ⟨hvS, hdomS⟩ := (Finset.mem_filter.mp hS).2
    refine ⟨S.map (G.appendVertexDeleteNoneIso v).symm.toEquiv.toEmbedding, ?_, ?_⟩
    · have hmap_eq :
          (S.map (G.appendVertexDeleteNoneIso v).symm.toEquiv.toEmbedding).map e = S := by
        rw [Finset.map_map]
        ext a
        simp [e]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdom_iff _).mpr ?_⟩
      rw [hmap_eq]
      exact ⟨hdomS, hvS⟩
    · rw [Finset.map_map]
      ext a
      simp [e]

/-- Applying the vertex contraction–deletion recurrence at the attachment vertex `some v` of
`G.appendVertex v` yields
$$D(G + e, x) = x\,D((G + e)/v, x) + x\,D(G - v, x) + x\,D(G - N[v], x).$$ -/
theorem dominationPolynomial_appendVertex_eq_at_some [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype {w : V // w ≠ v}] [Fintype {w : V // w ∉ G.closedNeighborSet v}]
    [Fintype {w : Option V // w ≠ some v}] :
    (G.appendVertex v).dominationPolynomial =
      Polynomial.X * ((G.appendVertex v).contractVertex (some v)).dominationPolynomial +
        Polynomial.X * (G.deleteVertex v).dominationPolynomial +
        Polynomial.X * (G.deleteClosedNeighborhood v).dominationPolynomial := by
  classical
  have hrec := (G.appendVertex v).dominationPolynomial_eq_contractVertex_add_deleteVertex (some v)
  have hp : (G.appendVertex v).pVertexPolynomial (some v) = 0 :=
    G.pVertexPolynomial_appendVertex_some_eq_zero v
  have hdel : ((G.appendVertex v).deleteVertex (some v)).dominationPolynomial =
      Polynomial.X * (G.deleteVertex v).dominationPolynomial := by
    rw [(G.appendVertexDeleteSomeIso v).dominationPolynomial_eq, dominationPolynomial_sum,
      dominationPolynomial_bot_unit]
  have hdelN : ((G.appendVertex v).deleteClosedNeighborhood (some v)).dominationPolynomial =
      (G.deleteClosedNeighborhood v).dominationPolynomial :=
    (G.appendVertexDeleteClosedNeighborhoodSomeIso v).dominationPolynomial_eq
  rw [hrec, hp, hdel, hdelN]
  ring

/-- When $N_G(v)$ is a clique in `G`, appending a pendant vertex at `v` satisfies
$$D(G + e, x) = x\bigl(D(G, x) + D(G - v, x) + D(G - N[v], x)\bigr).$$ -/
theorem dominationPolynomial_appendVertex_of_isClique_neighborSet [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype {w : V // w ≠ v}]
    [Fintype {w : V // w ∉ G.closedNeighborSet v}] (h : G.IsClique (G.neighborSet v)) :
    (G.appendVertex v).dominationPolynomial =
      Polynomial.X *
        (G.dominationPolynomial + (G.deleteVertex v).dominationPolynomial +
          (G.deleteClosedNeighborhood v).dominationPolynomial) := by
  classical
  rw [G.dominationPolynomial_appendVertex_eq_at_some v,
    (G.appendVertexContractSomeIsoOfIsClique h).dominationPolynomial_eq]
  ring

end AppendVertexRecurrence

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial witness for the vertex contraction–deletion recurrence on $K_2$: for any finite
vertex type `V` with `Fintype.card V = 2` and any vertex `u : V`, the right-hand side of
`dominationPolynomial_eq_contractVertex_add_deleteVertex` on `⊤` evaluates to $x^2 + 2x$. -/
theorem dominationPolynomial_top_recurrence_witness {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 2) (u : V) [Fintype {v : V // v ≠ u}]
    [Fintype {v : V // v ∉ (⊤ : SimpleGraph V).closedNeighborSet u}] :
    let G : SimpleGraph V := ⊤
    Polynomial.X * (G.contractVertex u).dominationPolynomial +
      (G.deleteVertex u).dominationPolynomial +
      Polynomial.X * (G.deleteClosedNeighborhood u).dominationPolynomial -
      (1 + Polynomial.X) * G.pVertexPolynomial u = Polynomial.X ^ 2 + 2 * Polynomial.X := by
  intro G
  rw [← G.dominationPolynomial_eq_contractVertex_add_deleteVertex u]
  let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let iso : G ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := e
      map_rel_iff' := by simp [G] }
  rw [iso.dominationPolynomial_eq, dominationPolynomial_top_fin_two]

/-- Nontrivial witness for the edge elimination–contraction recurrence on $K_2$ over $\mathbb{Q}$
at $x = 2 \neq 1$: removing the unique edge $\{0, 1\}$ drops $D(K_2, 2) = 8$ to
$D(\overline{K_2}, 2) = 4$. -/
theorem eval_dominationPolynomial_top_fin_two_deleteEdges_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : SimpleGraph (Fin 2) := G.deleteEdges {s((0 : Fin 2), (1 : Fin 2))}
    H = ⊥ ∧
      Polynomial.eval₂ (Int.castRingHom ℚ) 2 G.dominationPolynomial =
        Polynomial.eval₂ (Int.castRingHom ℚ) 2 H.dominationPolynomial + 4 := by
  intro G H
  have hH : H = ⊥ := by
    ext a b
    simp only [H, G, deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff, bot_adj,
      iff_false]
    fin_cases a <;> fin_cases b <;> decide
  refine ⟨hH, ?_⟩
  rw [hH, dominationPolynomial_top_fin_two, dominationPolynomial_bot_fin_two]
  norm_num [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_ofNat]

/-- Nontrivial witness for `dominationPolynomial_appendVertex_of_isClique_neighborSet` on $K_2$:
appending a pendant vertex to $K_2$ yields the path $P_3$ with domination polynomial
$x^3 + 3x^2 + x$. -/
theorem dominationPolynomial_appendVertex_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).appendVertex 0).dominationPolynomial =
      Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + Polynomial.X := by
  classical
  have hcl : (⊤ : SimpleGraph (Fin 2)).IsClique ((⊤ : SimpleGraph (Fin 2)).neighborSet 0) :=
    fun _ _ _ _ hab ↦ hab
  have hfin2 : ∀ a : Fin 2, a ≠ 0 → a = 1 := fun a ha ↦ by omega
  have hdel : ((⊤ : SimpleGraph (Fin 2)).deleteVertex 0).dominationPolynomial = Polynomial.X := by
    let iso : (⊤ : SimpleGraph (Fin 2)).deleteVertex 0 ≃g (⊥ : SimpleGraph Unit) :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨1, by decide⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (hfin2 v hv).symm
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          simp [hfin2 a ha, hfin2 b hb] }
    rw [iso.dominationPolynomial_eq, dominationPolynomial_bot_unit]
  have hdelN :
      ((⊤ : SimpleGraph (Fin 2)).deleteClosedNeighborhood 0).dominationPolynomial = 1 := by
    have : IsEmpty {v : Fin 2 // v ∉ (⊤ : SimpleGraph (Fin 2)).closedNeighborSet 0} :=
      ⟨fun ⟨v, hv⟩ ↦ hv (by simp)⟩
    exact dominationPolynomial_of_isEmpty _
  rw [(⊤ : SimpleGraph (Fin 2)).dominationPolynomial_appendVertex_of_isClique_neighborSet 0 hcl,
    dominationPolynomial_top_fin_two, hdel, hdelN]
  ring

end Witnesses

end SimpleGraph
