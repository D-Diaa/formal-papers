module

public import PaperLib.Combinatorics.EdgeColoring.TotalColoring
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Conformability Parity and Cycle Total Coloring

This module develops structural parity invariants and exact total chromatic numbers for regular
simple graphs and cycle graphs on `SimpleGraph.totalGraph` under standard Lean axioms:

1. **Chetwynd–Hilton Conformability Theorem (1988)**: in any `(d + 1)`-coloring `c` of the total
   graph of a finite `d`-regular simple graph `G`, every closed star clique
   `G.totalGraphStarClique v` has size `d + 1` and sees every color exactly once. Consequently, for
   each color `j : Fin (d + 1)`, the `j`-colored edges induce a perfect matching
   (`G.totalColoringEdgeMatch c j`) on the complement of the `j`-colored vertex class `V_j`, giving
   `2 * |E_j| + |V_j| = |V|`, the parity invariant `|V_j| % 2 = |V| % 2`, and balanced part
   intersection `|V_j ∩ A| = |V_j ∩ B|` on balanced regular bipartite graphs.
2. **Cycle Total `4`-Coloring and Exact Evaluation**: every cycle graph `cycleGraph n` admits a
   proper `4`-total-coloring (`colorable_totalGraph_cycleGraph_four`), and for `n ≥ 3` its total
   chromatic number is `3` when `3 ∣ n` and `4` otherwise
   (`chromaticNumber_totalGraph_cycleGraph`).
3. **Sharpness and non-vacuity witnesses**: `K_{4,4}` (`completeBipartiteGraph (Fin 4) (Fin 4)`)
   is `4`-regular and is not `5`-total-colorable
   (`not_colorable_totalGraph_completeBipartiteGraph_four_four_five`) via bipartite Chetwynd–Hilton
   balance, while `K_5` (`⊤ : SimpleGraph (Fin 5)`) is `4`-regular and satisfies `χ''(K_5) = 5`
   (`chromaticNumber_totalGraph_top_fin_five`).

## Main declarations

- `SimpleGraph.totalColoringEdgeMatch`,
  `SimpleGraph.totalColoringEdgeMatch_def`,
  `SimpleGraph.IsRegularOfDegree.isMatchOn_compl_vertexColorClass`,
  `SimpleGraph.IsRegularOfDegree.matchedOn_totalColoringEdgeMatch`,
  `SimpleGraph.IsRegularOfDegree.two_mul_card_edgeColorClass_add_card_vertexColorClass`,
  `SimpleGraph.IsRegularOfDegree.even_card_sub_card_vertexColorClass`,
  `SimpleGraph.IsRegularOfDegree.card_vertexColorClass_mod_two_eq`,
  `SimpleGraph.IsRegularOfDegree.exists_coloring_card_mod_two_eq_of_colorable_totalGraph`,
  `SimpleGraph.IsRegularOfDegree.exists_coloring_card_mod_two_eq_of_colorable_totalGraph_maxDegree`,
  `SimpleGraph.IsRegularOfDegree.card_vertexColorClass_inter_eq_of_isBipartiteWith`.
- `SimpleGraph.colorable_totalGraph_cycleGraph_four`,
  `SimpleGraph.chromaticNumber_totalGraph_cycleGraph_le_four`,
  `SimpleGraph.colorable_totalGraph_cycleGraph_three_of_dvd`,
  `SimpleGraph.not_colorable_totalGraph_cycleGraph_three_of_not_dvd`,
  `SimpleGraph.chromaticNumber_totalGraph_cycleGraph`.
- `SimpleGraph.not_colorable_totalGraph_completeBipartiteGraph_four_four_five`,
  `SimpleGraph.chromaticNumber_totalGraph_top_fin_five`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Chetwynd–Hilton Conformability Parity and Bipartite Balance -/

section Conformability

variable {V W : Type*}

/-- Given a coloring `c : G.totalGraph.Coloring α` and a color `j : α`, `G.totalColoringEdgeMatch`
maps each vertex `v` to a neighbor `w` joined by a `j`-colored edge if one exists, and `none`
otherwise. -/
noncomputable def totalColoringEdgeMatch {α : Type*} (G : SimpleGraph V)
    (c : G.totalGraph.Coloring α) (j : α) (v : V) : Option V := by
  classical
  exact if h : ∃ w : V, ∃ hw : G.Adj v w, c (Sum.inr ⟨s(v, w), hw⟩) = j then
    some h.choose
  else none

/-- Definitional expansion of `SimpleGraph.totalColoringEdgeMatch`. -/
lemma totalColoringEdgeMatch_def {α : Type*} (G : SimpleGraph V) (c : G.totalGraph.Coloring α)
    (j : α) (v : V) :
    G.totalColoringEdgeMatch c j v =
      have _ := Classical.propDecidable
      if h : ∃ w : V, ∃ hw : G.Adj v w, c (Sum.inr ⟨s(v, w), hw⟩) = j then
        some h.choose
      else none := rfl

private def starFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset (V ⊕ G.edgeSet) :=
  insert (Sum.inl v)
    ((G.neighborFinset v).attach.map
      ⟨fun w ↦ Sum.inr ⟨s(v, w.1), G.mem_edgeSet.2 ((mem_neighborFinset G v w.1).1 w.2)⟩,
       fun w₁ w₂ h ↦ by
         rcases Sym2.eq_iff.1 (congrArg Subtype.val (Sum.inr.inj h)) with ⟨_, hw⟩ | ⟨_, hxv⟩
         · exact Subtype.ext hw
         · exact (G.ne_of_adj ((mem_neighborFinset G v w₁.1).1 w₁.2) hxv.symm).elim⟩)

private lemma starFinset_image_eq_univ [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.totalGraph.Coloring (Fin (d + 1))) (v : V) :
    (starFinset G v).image c = Finset.univ := by
  have hmem_cl : ∀ {x}, x ∈ starFinset G v → x ∈ G.totalGraphStarClique v := fun hx ↦ by
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact mem_totalGraphStarClique_inl.2 rfl
    · obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hx'
      exact mem_totalGraphStarClique_inr.2 (Sym2.mem_mk_left v w.1)
  have hinj : Set.InjOn c (starFinset G v : Set (V ⊕ G.edgeSet)) := fun x hx y hy hxy ↦
    by_contra fun hne ↦ c.valid (G.isClique_totalGraphStarClique v (hmem_cl hx) (hmem_cl hy) hne)
      hxy
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  have hcard : (starFinset G v).card = d + 1 := by
    rw [starFinset, Finset.card_insert_of_notMem, Finset.card_map, Finset.card_attach,
      card_neighborFinset_eq_degree, hreg v, Nat.add_comm]
    intro h; obtain ⟨_, _, h'⟩ := Finset.mem_map.1 h; cases h'
  rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_univ, Fintype.card_fin]

/-- In a `(d + 1)`-total-coloring of a finite `d`-regular graph, every vertex not colored `j` is
incident to a unique `j`-colored edge. -/
theorem IsRegularOfDegree.existsUnique_adj_edge_color_of_ne [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.totalGraph.Coloring (Fin (d + 1))) (j : Fin (d + 1)) {v : V}
    (hv : c (Sum.inl v) ≠ j) :
    ∃! w : V, ∃ hw : G.Adj v w, c (Sum.inr ⟨s(v, w), hw⟩) = j := by
  classical
  have hmem : j ∈ (starFinset G v).image c := by
    rw [starFinset_image_eq_univ hreg c v]; exact Finset.mem_univ j
  obtain ⟨x, hx, hcx⟩ := Finset.mem_image.1 hmem
  rcases Finset.mem_insert.1 hx with rfl | hx'
  · exact (hv hcx).elim
  · obtain ⟨⟨w, hw⟩, -, rfl⟩ := Finset.mem_map.1 hx'
    have hadj : G.Adj v w := (mem_neighborFinset G v w).1 hw
    refine ⟨w, ⟨hadj, hcx⟩, fun w' ⟨hadj', hcx'⟩ ↦ by_contra fun hne ↦ ?_⟩
    have hedge_ne : (⟨s(v, w'), G.mem_edgeSet.2 hadj'⟩ : G.edgeSet) ≠
        ⟨s(v, w), G.mem_edgeSet.2 hadj⟩ := fun heq ↦ by
      rcases Sym2.eq_iff.1 (congrArg Subtype.val heq) with ⟨_, hww⟩ | ⟨_, hxv⟩
      · exact hne hww
      · exact G.ne_of_adj hadj' hxv.symm
    exact c.valid (totalGraph_adj_inr_inr.2 ⟨hedge_ne, v, Sym2.mem_mk_left v w',
      Sym2.mem_mk_left v w⟩) (hcx'.trans hcx.symm)

@[simp]
theorem totalColoringEdgeMatch_eq_none_of_color_eq {α : Type*} {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} {j : α} {v : V} (hv : c (Sum.inl v) = j) :
    G.totalColoringEdgeMatch c j v = none := by
  classical
  rw [totalColoringEdgeMatch_def]
  split_ifs with h
  · obtain ⟨w, hw, hcw⟩ := h
    exact (c.valid (totalGraph_adj_inl_inr.2 (Sym2.mem_mk_left v w)) (hv.trans hcw.symm)).elim
  · rfl

theorem IsRegularOfDegree.totalColoringEdgeMatch_eq_some_iff [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.totalGraph.Coloring (Fin (d + 1))) (j : Fin (d + 1)) (u w : V) :
    G.totalColoringEdgeMatch c j u = some w ↔
      ∃ huw : G.Adj u w, c (Sum.inr ⟨s(u, w), huw⟩) = j := by
  classical
  constructor
  · intro hm
    by_cases hu : c (Sum.inl u) = j
    · rw [totalColoringEdgeMatch_eq_none_of_color_eq hu] at hm; cases hm
    · rw [totalColoringEdgeMatch_def] at hm
      split_ifs at hm with hex
      cases hm; exact hex.choose_spec
  · rintro ⟨huw, hcol⟩
    have hu : c (Sum.inl u) ≠ j := fun h ↦
      c.valid (totalGraph_adj_inl_inr.2 (Sym2.mem_mk_left u w)) (h.trans hcol.symm)
    obtain ⟨_, _, huniq⟩ := hreg.existsUnique_adj_edge_color_of_ne c j hu
    have hex : ∃ z : V, ∃ hz : G.Adj u z, c (Sum.inr ⟨s(u, z), hz⟩) = j := ⟨w, huw, hcol⟩
    rw [totalColoringEdgeMatch_def]
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    exact (huniq hex.choose hex.choose_spec).trans (huniq w ⟨huw, hcol⟩).symm

/-- **Chetwynd–Hilton Conformability Matching**: in a `(d + 1)`-coloring `c` of `G.totalGraph` for
a finite `d`-regular graph `G`, the `j`-colored edges form a matching on `{v | c (Sum.inl v) ≠ j}`.
-/
theorem IsRegularOfDegree.isMatchOn_compl_vertexColorClass [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.totalGraph.Coloring (Fin (d + 1))) (j : Fin (d + 1)) :
    G.IsMatchOn (Finset.univ.filter fun v : V ↦ c (Sum.inl v) ≠ j)
      (G.totalColoringEdgeMatch c j) := by
  refine ⟨fun u w hm ↦ ?_, fun u w hm ↦ ?_⟩
  · obtain ⟨huw, hcol⟩ := (hreg.totalColoringEdgeMatch_eq_some_iff c j u w).1 hm
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ u, fun hu ↦
        c.valid (totalGraph_adj_inl_inr.2 (Sym2.mem_mk_left u w)) (hu.trans hcol.symm)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ w, fun hw ↦
        c.valid (totalGraph_adj_inl_inr.2 (Sym2.mem_mk_right u w)) (hw.trans hcol.symm)⟩, huw⟩
  · obtain ⟨huw, hcol⟩ := (hreg.totalColoringEdgeMatch_eq_some_iff c j u w).1 hm
    refine (hreg.totalColoringEdgeMatch_eq_some_iff c j w u).2 ⟨huw.symm, ?_⟩
    have heq : (⟨s(w, u), huw.symm⟩ : G.edgeSet) = ⟨s(u, w), huw⟩ := Subtype.ext Sym2.eq_swap
    rwa [heq]

@[simp]
theorem IsRegularOfDegree.isSome_totalColoringEdgeMatch_iff [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.totalGraph.Coloring (Fin (d + 1))) (j : Fin (d + 1)) (v : V) :
    (G.totalColoringEdgeMatch c j v).isSome ↔ c (Sum.inl v) ≠ j := by
  refine ⟨fun hs hv ↦ by rw [totalColoringEdgeMatch_eq_none_of_color_eq hv] at hs; simp at hs,
    fun hv ↦ ?_⟩
  obtain ⟨w, hw, -⟩ := hreg.existsUnique_adj_edge_color_of_ne c j hv
  exact Option.isSome_iff_exists.2 ⟨w, (hreg.totalColoringEdgeMatch_eq_some_iff c j v w).2 hw⟩

/-- Every vertex outside the `j`-colored vertex class is covered by `totalColoringEdgeMatch`. -/
theorem IsRegularOfDegree.matchedOn_totalColoringEdgeMatch [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.totalGraph.Coloring (Fin (d + 1))) (j : Fin (d + 1)) :
    matchedOn (Finset.univ.filter fun v : V ↦ c (Sum.inl v) ≠ j)
      (G.totalColoringEdgeMatch c j) =
      (Finset.univ.filter fun v : V ↦ c (Sum.inl v) ≠ j).card := by
  rw [matchedOn_def]; congr 1; ext v; simp [hreg.isSome_totalColoringEdgeMatch_iff c j v]

/-- **Chetwynd–Hilton Conformability Counting Identity (1988)**: in any `(d + 1)`-coloring `c` of
`G.totalGraph` for a finite `d`-regular graph `G`, every color `j : Fin (d + 1)` satisfies
`2 * |E_j| + |V_j| = |V|`. -/
theorem IsRegularOfDegree.two_mul_card_edgeColorClass_add_card_vertexColorClass
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (c : G.totalGraph.Coloring (Fin (d + 1))) (j : Fin (d + 1)) :
    2 * (Finset.univ.filter fun e : G.edgeSet ↦ c (Sum.inr e) = j).card +
      (Finset.univ.filter fun v : V ↦ c (Sum.inl v) = j).card = Fintype.card V := by
  classical
  set U := Finset.univ.filter fun v : V ↦ ¬ c (Sum.inl v) = j
  set Vj := Finset.univ.filter fun v : V ↦ c (Sum.inl v) = j
  set Ej := Finset.univ.filter fun e : G.edgeSet ↦ c (Sum.inr e) = j
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (p := fun v : V ↦ c (Sum.inl v) = j)
  change Vj.card + U.card = (Finset.univ : Finset V).card at hpart
  rw [Finset.card_univ] at hpart
  let ends (e : G.edgeSet) : Finset V := Finset.univ.filter fun u : V ↦ u ∈ (e : Sym2 V)
  have hbi : U = Ej.biUnion ends := by
    ext u
    simp only [U, Ej, ends, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu
      obtain ⟨w, ⟨huw, hcol⟩, -⟩ := hreg.existsUnique_adj_edge_color_of_ne c j hu
      exact ⟨⟨s(u, w), G.mem_edgeSet.2 huw⟩, hcol, Sym2.mem_mk_left u w⟩
    · rintro ⟨e, hcol, hue⟩ hu
      exact c.valid (totalGraph_adj_inl_inr.2 hue) (hu.trans hcol.symm)
  have hdisj : (Ej : Set G.edgeSet).PairwiseDisjoint ends := fun e₁ he₁ e₂ he₂ hne ↦ by
    change Disjoint (ends e₁) (ends e₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hc₁ := (Finset.mem_filter.1 he₁).2
    have hc₂ := (Finset.mem_filter.1 he₂).2
    exact c.valid (totalGraph_adj_inr_inr.2 ⟨hne, u, (Finset.mem_filter.1 hu₁).2,
      (Finset.mem_filter.1 hu₂).2⟩) (hc₁.trans hc₂.symm)
  have hcard2 : ∀ e ∈ Ej, (ends e).card = 2 := fun ⟨s, hs⟩ _ ↦ by
    induction s using Sym2.ind with | _ a b =>
    have hset : ends ⟨s(a, b), hs⟩ = {a, b} := by ext u; simp [ends]
    rw [hset, Finset.card_pair (G.ne_of_adj (G.mem_edgeSet.1 hs))]
  have hUcard : U.card = 2 * Ej.card := by
    rw [hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard2, Finset.sum_const,
      smul_eq_mul, Nat.mul_comm]
  omega

/-- **Chetwynd–Hilton Conformability Parity**: in any `(d + 1)`-coloring `c` of `G.totalGraph` for
a finite `d`-regular graph `G`, `|V| - |V_j|` is even for every color `j`. -/
theorem IsRegularOfDegree.even_card_sub_card_vertexColorClass [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.totalGraph.Coloring (Fin (d + 1))) (j : Fin (d + 1)) :
    Even (Fintype.card V - (Finset.univ.filter fun v : V ↦ c (Sum.inl v) = j).card) := by
  classical
  have h := hreg.two_mul_card_edgeColorClass_add_card_vertexColorClass c j
  exact ⟨(Finset.univ.filter fun e : G.edgeSet ↦ c (Sum.inr e) = j).card, by omega⟩

/-- **Chetwynd–Hilton Conformability Mod-2 Invariant (1988)**: every vertex color class `V_j` has
the same parity as `Fintype.card V`. -/
theorem IsRegularOfDegree.card_vertexColorClass_mod_two_eq [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.totalGraph.Coloring (Fin (d + 1))) (j : Fin (d + 1)) :
    (Finset.univ.filter fun v : V ↦ c (Sum.inl v) = j).card % 2 = Fintype.card V % 2 := by
  classical
  have h := hreg.two_mul_card_edgeColorClass_add_card_vertexColorClass c j
  omega

/-- **Chetwynd–Hilton Conformability Colorability Obstruction**: if a finite `d`-regular graph `G`
is `(d + 1)`-total-colorable, then `G` admits a proper `(d + 1)`-vertex-coloring every color class
of which has the same parity as `Fintype.card V`. -/
theorem IsRegularOfDegree.exists_coloring_card_mod_two_eq_of_colorable_totalGraph
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hc : G.totalGraph.Colorable (d + 1)) :
    ∃ c₀ : G.Coloring (Fin (d + 1)), ∀ j : Fin (d + 1),
      (Finset.univ.filter fun v : V ↦ c₀ v = j).card % 2 = Fintype.card V % 2 := by
  obtain ⟨c⟩ := hc
  exact ⟨c.comp G.totalGraphInlEmb.toHom, fun j ↦ by
    simpa using hreg.card_vertexColorClass_mod_two_eq c j⟩

/-- `maxDegree + 1` form of Chetwynd–Hilton conformability on nonempty finite `d`-regular graphs.
-/
theorem IsRegularOfDegree.exists_coloring_card_mod_two_eq_of_colorable_totalGraph_maxDegree
    [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hc : G.totalGraph.Colorable (G.maxDegree + 1)) :
    ∃ c₀ : G.Coloring (Fin (G.maxDegree + 1)), ∀ j : Fin (G.maxDegree + 1),
      (Finset.univ.filter fun v : V ↦ c₀ v = j).card % 2 = Fintype.card V % 2 := by
  rw [hreg.maxDegree_eq] at hc ⊢
  exact hreg.exists_coloring_card_mod_two_eq_of_colorable_totalGraph hc

/-- **Bipartite Chetwynd–Hilton Balance**: in a finite `d`-regular graph `G` with a balanced
vertex bipartition `V = A ⊔ B` (`|A| = |B|`), every `(d + 1)`-coloring `c` of `G.totalGraph`
satisfies `|V_j ∩ A| = |V_j ∩ B|` for every color `j : Fin (d + 1)`. -/
theorem IsRegularOfDegree.card_vertexColorClass_inter_eq_of_isBipartiteWith
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) (hbal : A.card = B.card)
    (c : G.totalGraph.Coloring (Fin (d + 1))) (j : Fin (d + 1)) :
    (A.filter fun v : V ↦ c (Sum.inl v) = j).card =
      (B.filter fun v : V ↦ c (Sum.inl v) = j).card := by
  classical
  set U_A := A.filter fun v : V ↦ ¬ c (Sum.inl v) = j
  set U_B := B.filter fun v : V ↦ ¬ c (Sum.inl v) = j
  have hpartA := Finset.card_filter_add_card_filter_not (s := A) (p := fun v ↦ c (Sum.inl v) = j)
  have hpartB := Finset.card_filter_add_card_filter_not (s := B) (p := fun v ↦ c (Sum.inl v) = j)
  change (A.filter fun v : V ↦ c (Sum.inl v) = j).card + U_A.card = A.card at hpartA
  change (B.filter fun v : V ↦ c (Sum.inl v) = j).card + U_B.card = B.card at hpartB
  suffices hU : U_A.card = U_B.card by omega
  let m := G.totalColoringEdgeMatch c j
  have hm := hreg.isMatchOn_compl_vertexColorClass c j
  let f : V → V := fun v ↦ (m v).getD v
  have hmapsAB : Set.MapsTo f (U_A : Set V) (U_B : Set V) := fun u hu ↦ by
    obtain ⟨huA, hne⟩ := Finset.mem_filter.1 hu
    obtain ⟨w, hmw⟩ := Option.isSome_iff_exists.1
      ((hreg.isSome_totalColoringEdgeMatch_iff c j u).2 hne)
    have hadj : G.Adj u w := (hm.1 u w hmw).2.2
    have hwU : ¬ c (Sum.inl w) = j := (Finset.mem_filter.1 (hm.1 u w hmw).2.1).2
    have hw : w ∈ U_B := Finset.mem_filter.2 ⟨hbip.mem_of_mem_adj huA hadj, hwU⟩
    simpa [f, m, hmw] using hw
  have hmapsBA : Set.MapsTo f (U_B : Set V) (U_A : Set V) := fun u hu ↦ by
    obtain ⟨huB, hne⟩ := Finset.mem_filter.1 hu
    obtain ⟨w, hmw⟩ := Option.isSome_iff_exists.1
      ((hreg.isSome_totalColoringEdgeMatch_iff c j u).2 hne)
    have hadj : G.Adj u w := (hm.1 u w hmw).2.2
    have hwU : ¬ c (Sum.inl w) = j := (Finset.mem_filter.1 (hm.1 u w hmw).2.1).2
    have hw : w ∈ U_A := Finset.mem_filter.2 ⟨hbip.symm.mem_of_mem_adj huB hadj, hwU⟩
    simpa [f, m, hmw] using hw
  have hinj : ∀ S : Finset V, (∀ u ∈ S, c (Sum.inl u) ≠ j) → Set.InjOn f (S : Set V) :=
    fun S hS x₁ hx₁ x₂ hx₂ heq ↦ by
      obtain ⟨w₁, hw₁⟩ := Option.isSome_iff_exists.1
        ((hreg.isSome_totalColoringEdgeMatch_iff c j x₁).2 (hS x₁ hx₁))
      obtain ⟨w₂, hw₂⟩ := Option.isSome_iff_exists.1
        ((hreg.isSome_totalColoringEdgeMatch_iff c j x₂).2 (hS x₂ hx₂))
      simp only [f, m, hw₁, hw₂, Option.getD_some] at heq
      subst heq
      exact Option.some.inj ((hm.2 x₁ w₁ hw₁).symm.trans (hm.2 x₂ w₁ hw₂))
  exact le_antisymm
    (Finset.card_le_card_of_injOn f hmapsAB (hinj U_A fun _ h ↦ (Finset.mem_filter.1 h).2))
    (Finset.card_le_card_of_injOn f hmapsBA (hinj U_B fun _ h ↦ (Finset.mem_filter.1 h).2))

end Conformability

/-! ### 2. Total `4`-Coloring and Exact Evaluation of Cycle Graphs -/

section CycleTotalColoring

private lemma cyc_adj_iff_succ {m : ℕ} {u v : Fin (m + 3)} :
    (cycleGraph (m + 3)).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  rw [cycleGraph_adj]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (sub_eq_iff_eq_add'.1 h))
      (fun h ↦ Or.inl (sub_eq_iff_eq_add'.1 h)),
    fun h ↦ h.elim (fun h ↦ h ▸ Or.inr (add_sub_cancel_left u 1))
      (fun h ↦ h ▸ Or.inl (add_sub_cancel_left v 1))⟩

private lemma cyc_existsUnique_start {m : ℕ} (e : (cycleGraph (m + 3)).edgeSet) :
    ∃! i : Fin (m + 3), e.1 = s(i, i + 1) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ u v =>
  have hne2 : ∀ x : Fin (m + 3), x + 1 + 1 ≠ x := fun x h ↦ by
    have hv := congrArg Fin.val (show (2 : Fin (m + 3)) = 0 by
      have h1 : x + (1 + 1) = x + 0 := by simpa [add_assoc] using h
      exact add_left_cancel h1)
    simp only [Fin.val_two, Fin.val_zero] at hv
    have := Nat.mod_eq_of_lt (by omega : 2 < m + 3); omega
  rcases cyc_adj_iff_succ.1 ((mem_edgeSet _).1 hs) with rfl | rfl
  · refine ⟨u, rfl, fun j hj ↦ ?_⟩
    rcases Sym2.eq_iff.1 hj with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1.symm
    · exact (hne2 j (h1 ▸ h2)).elim
  · refine ⟨v, Sym2.eq_swap, fun j hj ↦ ?_⟩
    rcases Sym2.eq_iff.1 hj with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact (hne2 v (h1 ▸ h2.symm)).elim
    · exact (add_right_cancel h1).symm

private noncomputable def cycStart {m : ℕ} (e : (cycleGraph (m + 3)).edgeSet) : Fin (m + 3) :=
  (cyc_existsUnique_start e).choose

private lemma cycStart_spec {m : ℕ} (e : (cycleGraph (m + 3)).edgeSet) :
    e.1 = s(cycStart e, cycStart e + 1) :=
  (cyc_existsUnique_start e).choose_spec.1

private def cycVertCol4 (n i : ℕ) : Fin 4 :=
  if n % 3 = 0 then ![0, 1, 2] ⟨i % 3, Nat.mod_lt _ (by decide)⟩
  else if n % 3 = 1 then
    if hi : i < 4 then ![0, 1, 2, 3] ⟨i, hi⟩
    else ![0, 1, 2] ⟨(i - 4) % 3, Nat.mod_lt _ (by decide)⟩
  else
    if hi : i < 5 then ![0, 1, 0, 1, 2] ⟨i, hi⟩
    else ![0, 1, 2] ⟨(i - 5) % 3, Nat.mod_lt _ (by decide)⟩

private def cycEdgeCol4 (n i : ℕ) : Fin 4 :=
  if n % 3 = 0 then ![2, 0, 1] ⟨i % 3, Nat.mod_lt _ (by decide)⟩
  else if n % 3 = 1 then
    if hi : i < 4 then ![2, 3, 0, 1] ⟨i, hi⟩
    else ![2, 0, 1] ⟨(i - 4) % 3, Nat.mod_lt _ (by decide)⟩
  else
    if hi : i < 5 then ![2, 3, 2, 0, 1] ⟨i, hi⟩
    else ![2, 0, 1] ⟨(i - 5) % 3, Nat.mod_lt _ (by decide)⟩

private lemma cycCol4_step_nat {n i : ℕ} (hn : 3 ≤ n) (hi : i < n) :
    let j := if i + 1 = n then 0 else i + 1
    cycVertCol4 n i ≠ cycVertCol4 n j ∧
      cycEdgeCol4 n i ≠ cycVertCol4 n i ∧
      cycEdgeCol4 n i ≠ cycVertCol4 n j ∧
      cycEdgeCol4 n i ≠ cycEdgeCol4 n j := by
  dsimp only
  have hb3 : ∀ r : ℕ,
      (![0, 1, 2] ⟨r % 3, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠
        ![0, 1, 2] ⟨(r + 1) % 3, Nat.mod_lt _ (by decide)⟩ ∧
      (![2, 0, 1] ⟨r % 3, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠
        ![0, 1, 2] ⟨r % 3, Nat.mod_lt _ (by decide)⟩ ∧
      (![2, 0, 1] ⟨r % 3, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠
        ![0, 1, 2] ⟨(r + 1) % 3, Nat.mod_lt _ (by decide)⟩ ∧
      (![2, 0, 1] ⟨r % 3, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠
        ![2, 0, 1] ⟨(r + 1) % 3, Nat.mod_lt _ (by decide)⟩ := fun r ↦ by
    rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with hr | hr | hr
    · have hr' : (r + 1) % 3 = 1 := by omega
      simp [hr, hr']
    · have hr' : (r + 1) % 3 = 2 := by omega
      simp [hr, hr']
    · have hr' : (r + 1) % 3 = 0 := by omega
      simp [hr, hr']
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hm | hm | hm
  · by_cases hlast : i + 1 = n
    · have hr : i % 3 = 2 := by omega
      simp [cycVertCol4, cycEdgeCol4, hm, hlast, hr]
    · simpa [cycVertCol4, cycEdgeCol4, hm, hlast] using hb3 i
  · have hm0 : ¬ n % 3 = 0 := by omega
    by_cases hlast : i + 1 = n
    · by_cases hi4 : i < 4
      · obtain rfl : i = 3 := by omega
        simp [cycVertCol4, cycEdgeCol4, hm, hlast]
      · have hr : (i - 4) % 3 = 2 := by omega
        simp [cycVertCol4, cycEdgeCol4, hm, hlast, hi4, hr]
    · by_cases hi4 : i < 4
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          simp [cycVertCol4, cycEdgeCol4, hm, hlast]
      · have hi4' : ¬ i + 1 < 4 := by omega
        have hsub : i + 1 - 4 = (i - 4) + 1 := by omega
        simpa [cycVertCol4, cycEdgeCol4, hm, hm0, hlast, hi4, hi4', hsub] using hb3 (i - 4)
  · have hm0 : ¬ n % 3 = 0 := by omega
    have hm1 : ¬ n % 3 = 1 := by omega
    by_cases hlast : i + 1 = n
    · by_cases hi5 : i < 5
      · obtain rfl : i = 4 := by omega
        simp [cycVertCol4, cycEdgeCol4, hm0, hm1, hlast]
      · have hr : (i - 5) % 3 = 2 := by omega
        simp [cycVertCol4, cycEdgeCol4, hm0, hm1, hlast, hi5, hr]
    · by_cases hi5 : i < 5
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
            rfl | rfl | rfl | rfl | rfl <;>
          simp [cycVertCol4, cycEdgeCol4, hm0, hm1, hlast]
      · have hi5' : ¬ i + 1 < 5 := by omega
        have hsub : i + 1 - 5 = (i - 5) + 1 := by omega
        simpa [cycVertCol4, cycEdgeCol4, hm0, hm1, hlast, hi5, hi5', hsub] using hb3 (i - 5)

private lemma cycCol4_step {m : ℕ} (u : Fin (m + 3)) :
    cycVertCol4 (m + 3) u.val ≠ cycVertCol4 (m + 3) (u + 1).val ∧
      cycEdgeCol4 (m + 3) u.val ≠ cycVertCol4 (m + 3) u.val ∧
      cycEdgeCol4 (m + 3) u.val ≠ cycVertCol4 (m + 3) (u + 1).val ∧
      cycEdgeCol4 (m + 3) u.val ≠ cycEdgeCol4 (m + 3) (u + 1).val := by
  have hj_eq : (u + 1).val = if u.val + 1 = m + 3 then 0 else u.val + 1 := by
    rw [Fin.val_add, Fin.val_one' (m + 3), Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
    have := u.isLt
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hj_eq]
  exact cycCol4_step_nat (by omega) u.isLt

private noncomputable def cycleTotalColoring4 (m : ℕ) :
    (cycleGraph (m + 3)).totalGraph.Coloring (Fin 4) :=
  Coloring.mk
    (fun
      | Sum.inl v => cycVertCol4 (m + 3) v.val
      | Sum.inr e => cycEdgeCol4 (m + 3) (cycStart e).val)
    (by
      rintro (u | e₁) (v | e₂) hadj
      · rcases cyc_adj_iff_succ.1 hadj with rfl | rfl
        · exact (cycCol4_step u).1
        · exact (cycCol4_step v).1.symm
      · rw [totalGraph_adj_inl_inr, cycStart_spec e₂, Sym2.mem_iff] at hadj
        rcases hadj with rfl | rfl
        · exact (cycCol4_step (cycStart e₂)).2.1.symm
        · exact (cycCol4_step (cycStart e₂)).2.2.1.symm
      · rw [totalGraph_adj_inr_inl, cycStart_spec e₁, Sym2.mem_iff] at hadj
        rcases hadj with rfl | rfl
        · exact (cycCol4_step (cycStart e₁)).2.1
        · exact (cycCol4_step (cycStart e₁)).2.2.1
      · obtain ⟨hne, w, hw₁, hw₂⟩ := hadj
        change cycEdgeCol4 (m + 3) (cycStart e₁).val ≠ cycEdgeCol4 (m + 3) (cycStart e₂).val
        rw [cycStart_spec e₁, Sym2.mem_iff] at hw₁
        rw [cycStart_spec e₂, Sym2.mem_iff] at hw₂
        have hne_s : cycStart e₁ ≠ cycStart e₂ := fun h ↦ hne <| Subtype.ext <| by
          rw [cycStart_spec e₁, cycStart_spec e₂, h]
        rcases hw₁ with rfl | rfl <;> rcases hw₂ with h2 | h2
        · exact (hne_s h2).elim
        · rw [h2]; exact (cycCol4_step (cycStart e₂)).2.2.2.symm
        · rw [← h2]; exact (cycCol4_step (cycStart e₁)).2.2.2
        · exact (hne_s (add_right_cancel h2)).elim)

/-- Every cycle graph `cycleGraph n` (`n : ℕ`) has a `4`-colorable total graph. -/
theorem colorable_totalGraph_cycleGraph_four (n : ℕ) :
    (cycleGraph n).totalGraph.Colorable 4 := by
  rcases lt_or_ge n 3 with hn | hn
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · rw [cycleGraph_zero_eq_bot, totalGraph_bot]; exact Colorable.of_isEmpty 4
    · rw [cycleGraph_one_eq_bot, totalGraph_bot]; exact ⟨Coloring.mk (fun _ ↦ 0) (by simp)⟩
    · have heq : cycleGraph 2 = pathGraph 2 := by
        ext u v; fin_cases u <;> fin_cases v <;> decide
      rw [heq]; exact Colorable.mono (by decide) ⟨pathGraphTotalColoring 2⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact ⟨cycleTotalColoring4 m⟩

/-- For every `n : ℕ`, the total chromatic number of `cycleGraph n` is at most `4`. -/
theorem chromaticNumber_totalGraph_cycleGraph_le_four (n : ℕ) :
    (cycleGraph n).totalGraph.chromaticNumber ≤ 4 :=
  (colorable_totalGraph_cycleGraph_four n).chromaticNumber_le

/-- When `3 ∣ n`, `cycleGraph n` has a `3`-colorable total graph. -/
theorem colorable_totalGraph_cycleGraph_three_of_dvd {n : ℕ} (hdvd : 3 ∣ n) :
    (cycleGraph n).totalGraph.Colorable 3 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [cycleGraph_zero_eq_bot, totalGraph_bot]; exact Colorable.of_isEmpty 3
  · have hn3 : 3 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hm : (m + 3) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hlt3 : ∀ x, (cycleTotalColoring4 m x).val < 3 := by
      rintro (v | e)
      · change (cycVertCol4 (m + 3) v.val).val < 3
        rcases (by omega : v.val % 3 = 0 ∨ v.val % 3 = 1 ∨ v.val % 3 = 2) with hr | hr | hr <;>
          simp [cycVertCol4, hm, hr]
      · change (cycEdgeCol4 (m + 3) (cycStart e).val).val < 3
        rcases (by omega : (cycStart e).val % 3 = 0 ∨ (cycStart e).val % 3 = 1 ∨
            (cycStart e).val % 3 = 2) with hr | hr | hr <;>
          simp [cycEdgeCol4, hm, hr]
    exact ⟨Coloring.mk (fun x ↦ ⟨(cycleTotalColoring4 m x).val, hlt3 x⟩)
      fun {x y} hadj hcol ↦ (cycleTotalColoring4 m).valid hadj
        (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) hcol))⟩

/-- For `n ≥ 3` with `¬ (3 ∣ n)`, `(cycleGraph n).totalGraph` is not `3`-colorable. -/
theorem not_colorable_totalGraph_cycleGraph_three_of_not_dvd {n : ℕ} (hn : 3 ≤ n)
    (hndvd : ¬ 3 ∣ n) : ¬ (cycleGraph n).totalGraph.Colorable 3 := by
  rintro ⟨c⟩
  let vf (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ (by omega)⟩
  have hadj_step : ∀ k : ℕ, (cycleGraph n).Adj (vf k) (vf (k + 1)) := fun k ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [cyc_adj_iff_succ]; left; apply Fin.ext
    rw [Fin.val_add, Fin.val_one' (m + 3), Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
    simp [vf, Nat.add_mod]
  have hne2 : ∀ k : ℕ, vf k ≠ vf (k + 2) := fun k h ↦ by
    have hv := congrArg Fin.val h
    simp only [vf] at hv
    rw [Nat.add_mod k 2 n, Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
    have hk : k % n < n := Nat.mod_lt _ (by omega)
    by_cases hc1 : k % n + 2 < n
    · rw [Nat.mod_eq_of_lt hc1] at hv; omega
    · have hmod : (k % n + 2) % n = k % n + 2 - n := by
        conv_lhs => rw [show k % n + 2 = (k % n + 2 - n) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : k % n + 2 - n < n)]
      rw [hmod] at hv; omega
  have hdist2 : ∀ k : ℕ, c (Sum.inl (vf k)) ≠ c (Sum.inl (vf (k + 2))) := fun k ↦ by
    let e₁ : (cycleGraph n).edgeSet := ⟨s(vf k, vf (k + 1)), hadj_step k⟩
    let e₂ : (cycleGraph n).edgeSet := ⟨s(vf (k + 1), vf (k + 2)), hadj_step (k + 1)⟩
    have he_ne : e₁ ≠ e₂ := fun heq ↦ by
      rcases Sym2.eq_iff.1 (congrArg Subtype.val heq) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (cycleGraph n).ne_of_adj (hadj_step k) h1
      · exact hne2 k h1
    have hce := c.valid (totalGraph_adj_inr_inr.2 ⟨he_ne, vf (k + 1),
      Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
    have ha1 := c.valid (totalGraph_adj_inl_inl.2 (hadj_step k))
    have ha2 := c.valid ((totalGraph_adj_inl_inr (e := e₁)).2 (Sym2.mem_mk_left _ _))
    have hb2 := c.valid ((totalGraph_adj_inl_inr (e := e₂)).2 (Sym2.mem_mk_right _ _))
    have he1v := c.valid ((totalGraph_adj_inr_inl (e := e₁)).2 (Sym2.mem_mk_right _ _))
    have he2v := c.valid ((totalGraph_adj_inr_inl (e := e₂)).2 (Sym2.mem_mk_left _ _))
    intro heq
    have hfin3 : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → w ≠ y → w ≠ z → z ≠ y → x = w := by
      intro x y z w; fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> simp_all
    exact hb2 (heq ▸ hfin3 _ _ _ _ ha1 ha2 he2v hce.symm he1v)
  have hper3 : ∀ k : ℕ, c (Sum.inl (vf (k + 3))) = c (Sum.inl (vf k)) := fun k ↦ by
    have hfin3 : ∀ a b d e : Fin 3, a ≠ b → b ≠ d → a ≠ d → d ≠ e → b ≠ e → e = a := by
      intro a b d e; fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> simp_all
    exact hfin3 _ _ _ _ (c.valid (totalGraph_adj_inl_inl.2 (hadj_step k)))
      (c.valid (totalGraph_adj_inl_inl.2 (hadj_step (k + 1)))) (hdist2 k)
      (c.valid (totalGraph_adj_inl_inl.2 (hadj_step (k + 2)))) (hdist2 (k + 1))
  have hmul3 : ∀ q : ℕ, c (Sum.inl (vf (3 * q))) = c (Sum.inl (vf 0)) := fun q ↦ by
    induction q with | zero => rfl | succ q ih => rw [Nat.mul_succ, hper3 (3 * q), ih]
  rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with hr | hr
  · have hcol := hmul3 (n / 3)
    rw [show 3 * (n / 3) = n - 1 by omega] at hcol
    have hadj_end : (cycleGraph n).Adj (vf (n - 1)) (vf 0) := by
      have h := hadj_step (n - 1)
      rwa [show vf (n - 1 + 1) = vf 0 from Fin.ext (by simp [vf, show n - 1 + 1 = n by omega])]
        at h
    exact c.valid (totalGraph_adj_inl_inl.2 hadj_end) hcol
  · have hcol := hmul3 (n / 3 + 1)
    rw [show 3 * (n / 3 + 1) = n + 1 by omega, show vf (n + 1) = vf 1 from
      Fin.ext (by simp [vf, Nat.add_mod_left n 1])] at hcol
    exact c.valid (totalGraph_adj_inl_inl.2 (hadj_step 0)) hcol.symm

/-- Exact total chromatic number of `cycleGraph n` for all `n ≥ 3`:
`χ''(cycleGraph n) = 3` if `3 ∣ n`, and `4` otherwise. -/
theorem chromaticNumber_totalGraph_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).totalGraph.chromaticNumber = if 3 ∣ n then 3 else 4 := by
  by_cases hdvd : 3 ∣ n
  · simp only [hdvd, ↓reduceIte]
    apply le_antisymm (colorable_totalGraph_cycleGraph_three_of_dvd hdvd).chromaticNumber_le
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h := (cycleGraph (m + 3)).degree_add_one_le_chromaticNumber_totalGraph 0
    rw [cycleGraph_degree_three_le] at h
    exact h
  · simp only [hdvd, ↓reduceIte]
    apply le_antisymm (chromaticNumber_totalGraph_cycleGraph_le_four n)
    have hnc : ¬ (cycleGraph n).totalGraph.chromaticNumber ≤ 3 := by
      rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, chromaticNumber_le_iff_colorable]
      exact not_colorable_totalGraph_cycleGraph_three_of_not_dvd hn hdvd
    rcases lt_or_ge (cycleGraph n).totalGraph.chromaticNumber 4 with hlt | hge
    · exact (hnc (Order.le_of_lt_add_one hlt)).elim
    · exact hge

end CycleTotalColoring

/-! ### 3. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- The complete bipartite graph `K_{4,4}` (`completeBipartiteGraph (Fin 4) (Fin 4)`) is
`4`-regular and is not `5`-total-colorable by bipartite Chetwynd–Hilton balance. -/
theorem not_colorable_totalGraph_completeBipartiteGraph_four_four_five :
    ¬ (completeBipartiteGraph (Fin 4) (Fin 4)).totalGraph.Colorable 5 := by
  classical
  rintro ⟨c⟩
  set G := completeBipartiteGraph (Fin 4) (Fin 4)
  set A : Finset (Fin 4 ⊕ Fin 4) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  set B : Finset (Fin 4 ⊕ Fin 4) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hreg : G.IsRegularOfDegree 4 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    rcases v with i | j
    · have hneib : G.neighborFinset (Sum.inl i) = B := by
        ext x; rw [mem_neighborFinset]; rcases x with a | b <;> simp [G, B, completeBipartiteGraph]
      rw [hneib]; simp [B]
    · have hneib : G.neighborFinset (Sum.inr j) = A := by
        ext x; rw [mem_neighborFinset]; rcases x with a | b <;> simp [G, A, completeBipartiteGraph]
      rw [hneib]; simp [A]
  have hbip : G.IsBipartiteWith (A : Set (Fin 4 ⊕ Fin 4)) (B : Set (Fin 4 ⊕ Fin 4)) :=
    ⟨Set.disjoint_left.2 (fun x hxA hxB ↦ by
      rcases Finset.mem_map.1 (Finset.mem_coe.1 hxA) with ⟨i, _, rfl⟩
      rcases Finset.mem_map.1 (Finset.mem_coe.1 hxB) with ⟨j, _, h⟩
      cases h),
     fun {x y} hadj ↦ by
      rcases x with i | j <;> rcases y with a | b <;>
        simp [G, A, B, completeBipartiteGraph] at hadj ⊢⟩
  have hbal : A.card = B.card := by simp [A, B]
  have hsum_A : ∑ j : Fin 5, (A.filter fun v ↦ c (Sum.inl v) = j).card = 4 := by
    rw [← Finset.card_biUnion]
    · have huniv :
          Finset.univ.biUnion (fun j : Fin 5 ↦ A.filter fun v ↦ c (Sum.inl v) = j) = A := by
        ext v; simp
      rw [huniv]; simp [A]
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.2 fun v hv₁ hv₂ ↦
        hne ((Finset.mem_filter.1 hv₁).2.symm.trans (Finset.mem_filter.1 hv₂).2)
  have hall_zero : ∀ j : Fin 5, (A.filter fun v ↦ c (Sum.inl v) = j).card = 0 := by
    intro j
    by_contra hne0
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne0)
    have hBpos : 0 < (B.filter fun v ↦ c (Sum.inl v) = j).card := by
      rw [← hreg.card_vertexColorClass_inter_eq_of_isBipartiteWith hbip hbal c j]
      exact Finset.card_pos.2 ⟨u, hu⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.1 hBpos
    obtain ⟨huA, hcu⟩ := Finset.mem_filter.1 hu
    obtain ⟨hwB, hcw⟩ := Finset.mem_filter.1 hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 huA
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.1 hwB
    exact c.valid (totalGraph_adj_inl_inl.2 (by simp [G, completeBipartiteGraph]))
      (hcu.trans hcw.symm)
  simp [hall_zero] at hsum_A

/-- The complete graph `K_5` (`⊤ : SimpleGraph (Fin 5)`) is `4`-regular and has total chromatic
number `χ''(K_5) = 5`. -/
theorem chromaticNumber_totalGraph_top_fin_five :
    (⊤ : SimpleGraph (Fin 5)).totalGraph.chromaticNumber = 5 := by
  let c : (⊤ : SimpleGraph (Fin 5)).totalGraph.Coloring (Fin 5) :=
    Coloring.mk
      (fun
        | Sum.inl v => v + v
        | Sum.inr e => Sym2.lift ⟨fun a b ↦ a + b, fun a b ↦ add_comm a b⟩ e.1)
      (by
        rintro (u | e₁) (v | e₂) hadj
        · intro h
          have heq : u = v := by fin_cases u <;> fin_cases v <;> simp_all
          exact hadj heq
        · rw [totalGraph_adj_inl_inr] at hadj
          rcases e₂ with ⟨s, hs⟩
          induction s using Sym2.ind with | _ a b =>
          simp only [Sym2.mem_iff] at hadj
          change u + u ≠ a + b
          rcases hadj with rfl | rfl
          · intro h; exact hs (by simp [(add_left_cancel h).symm])
          · intro h; exact hs (by simp [(add_right_cancel h).symm])
        · rw [totalGraph_adj_inr_inl] at hadj
          rcases e₁ with ⟨s, hs⟩
          induction s using Sym2.ind with | _ a b =>
          simp only [Sym2.mem_iff] at hadj
          change a + b ≠ v + v
          rcases hadj with rfl | rfl
          · intro h; exact hs (by simp [add_left_cancel h])
          · intro h; exact hs (by simp [add_right_cancel h])
        · obtain ⟨hne, w, hw₁, hw₂⟩ := hadj
          rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
          induction s₁ using Sym2.ind with | _ a₁ b₁ =>
          induction s₂ using Sym2.ind with | _ a₂ b₂ =>
          simp only [Sym2.mem_iff] at hw₁ hw₂
          change a₁ + b₁ ≠ a₂ + b₂
          intro hsum
          rcases hw₁ with rfl | rfl <;> rcases hw₂ with h2 | h2
          · subst h2; have hb : b₁ = b₂ := add_left_cancel hsum; subst hb; exact hne rfl
          · subst h2; have hb : b₁ = a₂ := by
              have : w + b₁ = w + a₂ := by simpa [add_comm] using hsum
              exact add_left_cancel this
            subst hb; exact hne (Subtype.ext (Sym2.eq_swap))
          · subst h2; have ha : a₁ = b₂ := by
              have : w + a₁ = w + b₂ := by simpa [add_comm] using hsum
              exact add_left_cancel this
            subst ha; exact hne (Subtype.ext (Sym2.eq_swap))
          · subst h2; have ha : a₁ = a₂ := add_right_cancel hsum; subst ha; exact hne rfl)
  apply le_antisymm (Colorable.chromaticNumber_le ⟨c⟩)
  have h := (⊤ : SimpleGraph (Fin 5)).degree_add_one_le_chromaticNumber_totalGraph 0
  have hdeg : (⊤ : SimpleGraph (Fin 5)).degree 0 = 4 := by decide
  rw [hdeg] at h
  exact h

end Witnesses

end SimpleGraph
