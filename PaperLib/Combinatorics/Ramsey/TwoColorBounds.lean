module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Two-Color Graph Ramsey Bounds, Triangle Dichotomy, and Degree Pigeonhole

This module provides finite-graph two-color Ramsey bounds, the six-vertex triangle/antitriangle
dichotomy with its 5-cycle sharpness witness, and the pigeonhole principle for vertex degrees in
finite simple graphs:

1. **General two-color Ramsey bounds on finite graphs**: clique/independent-set forcing from
   `SimpleGraph.cliqueRamsey` and the Erdős–Szekeres binomial bound
   `Nat.choose (r + s - 2) (r - 1) ≤ Fintype.card V`, both in `CliqueFree` and `Finset` forms.
2. **Six-vertex triangle/antitriangle dichotomy and `C₅` sharpness**: every finite simple graph on
   at least `6` vertices contains either a `3`-clique or a `3`-independent set (equivalently, three
   distinct pairwise adjacent or pairwise nonadjacent vertices), while `cycleGraph 5` and
   `(cycleGraph 5)ᶜ` are both triangle-free.
3. **Degree pigeonhole principle**: every finite simple graph on at least `2` vertices has two
   distinct vertices of equal degree, with sharpness on `Fin 1`.

## Main declarations

- `SimpleGraph.not_cliqueFree_or_not_compl_cliqueFree_of_cliqueRamsey_le`,
  `SimpleGraph.exists_isNClique_or_isNIndepSet_of_cliqueRamsey_le`: Ramsey forcing from
  `cliqueRamsey r s ≤ Fintype.card V`.
- `SimpleGraph.not_cliqueFree_or_not_compl_cliqueFree_of_choose_le`,
  `SimpleGraph.exists_isNClique_or_isNIndepSet_of_choose_le_card`: Erdős–Szekeres two-color
  Ramsey forcing from `Nat.choose (r + s - 2) (r - 1) ≤ Fintype.card V`.
- `SimpleGraph.exists_isNClique_three_or_isNIndepSet_three_of_six_le`,
  `SimpleGraph.exists_triangle_or_antitriangle_of_six_le`: six-vertex triangle/antitriangle
  dichotomy.
- `SimpleGraph.cycleGraph_five_isCliqueFree_three`,
  `SimpleGraph.compl_cycleGraph_five_cliqueFree_three`,
  `SimpleGraph.not_exists_triangle_or_antitriangle_cycleGraph_five`: sharpness witnesses on
  `cycleGraph 5`.
- `SimpleGraph.exists_distinct_eq_degree_of_two_le_card`,
  `SimpleGraph.not_exists_distinct_eq_degree_fin_one`: degree pigeonhole theorem and `Fin 1`
  sharpness witness.
-/

public section

namespace SimpleGraph

/-! ### 1. General Two-Color Ramsey Bounds on Finite Simple Graphs -/

section GeneralTwoColorBounds

/-- If `cliqueRamsey r s ≤ Fintype.card V`, then every simple graph `G` on `V` either fails to be
`r`-clique-free or its complement `Gᶜ` fails to be `s`-clique-free. -/
theorem not_cliqueFree_or_not_compl_cliqueFree_of_cliqueRamsey_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) {r s : ℕ}
    (h : cliqueRamsey r s ≤ Fintype.card V) :
    ¬ G.CliqueFree r ∨ ¬ Gᶜ.CliqueFree s := by
  classical
  rw [cliqueRamsey_comm] at h
  have hR : (⊤ : SimpleGraph (Fin (Fintype.card V))).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin r)) :=
    cliqueRamsey_le_iff.mp h
  have hRV : (⊤ : SimpleGraph V).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin r)) :=
    (Iso.completeGraph (Fintype.equivFin V).symm).isContained.isEdgeRamsey₂ hR
  rcases isEdgeRamsey₂_iff.mp hRV G.toTopEdgeLabeling with h0 | h1
  · rw [G.toTopEdgeLabeling_labelGraph_compl, ← not_cliqueFree_iff_top_isContained] at h0
    exact Or.inr h0
  · rw [G.toTopEdgeLabeling_labelGraph, ← not_cliqueFree_iff_top_isContained] at h1
    exact Or.inl h1

/-- If `cliqueRamsey r s ≤ Fintype.card V`, then every simple graph `G` on `V` contains either an
`r`-clique or an `s`-independent set. -/
theorem exists_isNClique_or_isNIndepSet_of_cliqueRamsey_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) {r s : ℕ}
    (h : cliqueRamsey r s ≤ Fintype.card V) :
    ∃ S : Finset V, G.IsNClique r S ∨ G.IsNIndepSet s S := by
  rcases not_cliqueFree_or_not_compl_cliqueFree_of_cliqueRamsey_le G h with hr | hs
  · rw [CliqueFree] at hr
    push Not at hr
    obtain ⟨S, hS⟩ := hr
    exact ⟨S, Or.inl hS⟩
  · rw [CliqueFree] at hs
    push Not at hs
    obtain ⟨S, hS⟩ := hs
    exact ⟨S, Or.inr (G.isNClique_compl.mp hS)⟩

/-- **Erdős–Szekeres two-color clique-free dichotomy.** For `1 ≤ r`, `1 ≤ s`, and
`Nat.choose (r + s - 2) (r - 1) ≤ Fintype.card V`, either `¬ G.CliqueFree r` or
`¬ Gᶜ.CliqueFree s`. -/
theorem not_cliqueFree_or_not_compl_cliqueFree_of_choose_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) {r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (h : Nat.choose (r + s - 2) (r - 1) ≤ Fintype.card V) :
    ¬ G.CliqueFree r ∨ ¬ Gᶜ.CliqueFree s :=
  not_cliqueFree_or_not_compl_cliqueFree_of_cliqueRamsey_le G
    ((cliqueRamsey_le_choose hr hs).trans h)

/-- **Erdős–Szekeres two-color Ramsey bound.** For `1 ≤ r`, `1 ≤ s`, and
`Nat.choose (r + s - 2) (r - 1) ≤ Fintype.card V`, every simple graph `G` on `V` contains either
an `r`-clique or an `s`-independent set. -/
theorem exists_isNClique_or_isNIndepSet_of_choose_le_card
    {V : Type*} [Fintype V] (G : SimpleGraph V) {r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (h : Nat.choose (r + s - 2) (r - 1) ≤ Fintype.card V) :
    ∃ S : Finset V, G.IsNClique r S ∨ G.IsNIndepSet s S :=
  exists_isNClique_or_isNIndepSet_of_cliqueRamsey_le G
    ((cliqueRamsey_le_choose hr hs).trans h)

end GeneralTwoColorBounds

/-! ### 2. Six-Vertex Triangle/Antitriangle Dichotomy and `C₅` Sharpness -/

section TriangleDichotomyAndSharpness

/-- Every finite simple graph on at least `6` vertices contains either a `3`-clique or a
`3`-independent set. -/
theorem exists_isNClique_three_or_isNIndepSet_three_of_six_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) (h : 6 ≤ Fintype.card V) :
    ∃ S : Finset V, G.IsNClique 3 S ∨ G.IsNIndepSet 3 S :=
  exists_isNClique_or_isNIndepSet_of_cliqueRamsey_le G
    (cliqueRamsey_three_three.le.trans h)

/-- **Six-vertex triangle/antitriangle dichotomy.** Every finite simple graph on at least `6`
vertices contains three distinct vertices that are either pairwise adjacent or pairwise
nonadjacent. -/
theorem exists_triangle_or_antitriangle_of_six_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) (h : 6 ≤ Fintype.card V) :
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ((G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) ∨ (¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj c a)) := by
  classical
  obtain ⟨S, hS | hS⟩ := exists_isNClique_three_or_isNIndepSet_three_of_six_le G h
  · obtain ⟨a, b, c, hab, hac, hbc, -⟩ := G.is3Clique_iff.mp hS
    exact ⟨a, b, c, hab.ne, hbc.ne, hac.ne, Or.inl ⟨hab, hbc, hac.symm⟩⟩
  · obtain ⟨a, b, c, hab, hac, hbc, -⟩ := Gᶜ.is3Clique_iff.mp (G.isNClique_compl.mpr hS)
    rw [G.compl_adj] at hab hac hbc
    exact ⟨a, b, c, hab.1, hbc.1, hac.1, Or.inr ⟨hab.2, hbc.2, fun hca ↦ hac.2 hca.symm⟩⟩

/-- Sharpness witness for `R(3, 3) = 6`: the `5`-cycle `cycleGraph 5` contains no `3`-clique. -/
theorem cycleGraph_five_isCliqueFree_three : (cycleGraph 5).CliqueFree 3 := by
  intro s hs
  have hmem : s ∈ (cycleGraph 5).cliqueFinset 3 := (cycleGraph 5).mem_cliqueFinset_iff.mpr hs
  have hemp : ((cycleGraph 5).cliqueFinset 3).card = 0 := by decide
  rw [Finset.card_eq_zero.mp hemp] at hmem
  exact Finset.notMem_empty s hmem

/-- Sharpness witness for `R(3, 3) = 6`: the complement `(cycleGraph 5)ᶜ` contains no
`3`-clique. -/
theorem compl_cycleGraph_five_cliqueFree_three : (cycleGraph 5)ᶜ.CliqueFree 3 := by
  intro s hs
  have hmem : s ∈ (cycleGraph 5)ᶜ.cliqueFinset 3 := (cycleGraph 5)ᶜ.mem_cliqueFinset_iff.mpr hs
  have hemp : ((cycleGraph 5)ᶜ.cliqueFinset 3).card = 0 := by decide
  rw [Finset.card_eq_zero.mp hemp] at hmem
  exact Finset.notMem_empty s hmem

/-- Explicit triple-witness form of `C₅` sharpness: `cycleGraph 5` has no three distinct vertices
that are pairwise adjacent or pairwise nonadjacent. -/
theorem not_exists_triangle_or_antitriangle_cycleGraph_five :
    ¬ ∃ a b c : Fin 5, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj b c ∧ (cycleGraph 5).Adj c a) ∨
        (¬ (cycleGraph 5).Adj a b ∧ ¬ (cycleGraph 5).Adj b c ∧ ¬ (cycleGraph 5).Adj c a)) := by
  rintro ⟨a, b, c, hab, hbc, hac, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
  · exact cycleGraph_five_isCliqueFree_three {a, b, c}
      (is3Clique_triple_iff.mpr ⟨h1, h3.symm, h2⟩)
  · refine compl_cycleGraph_five_cliqueFree_three {a, b, c} (is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩)
    · exact (compl_adj _ _ _).mpr ⟨hab, h1⟩
    · exact (compl_adj _ _ _).mpr ⟨hac, fun hca ↦ h3 hca.symm⟩
    · exact (compl_adj _ _ _).mpr ⟨hbc, h2⟩

end TriangleDichotomyAndSharpness

/-! ### 3. Pigeonhole Principle for Simple Graph Degrees -/

section DegreePigeonhole

/-- **Simple graph degree pigeonhole theorem.** Every finite simple graph `G` on at least `2`
vertices possesses two distinct vertices `u ≠ v` with `G.degree u = G.degree v`. -/
theorem exists_distinct_eq_degree_of_two_le_card
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ G.degree u = G.degree v := by
  classical
  by_contra! hinj
  let f : V → Fin (Fintype.card V) := fun v ↦ ⟨G.degree v, G.degree_lt_card_verts v⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_contra huv_ne
    exact hinj u v huv_ne (congrArg Fin.val huv)
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, (Fintype.card_fin _).symm⟩ |>.2
  obtain ⟨v₀, hv₀⟩ := hf_surj ⟨0, by omega⟩
  obtain ⟨v₁, hv₁⟩ := hf_surj ⟨Fintype.card V - 1, by omega⟩
  have hdeg₀ : G.degree v₀ = 0 := congrArg Fin.val hv₀
  have hdeg₁ : G.degree v₁ = Fintype.card V - 1 := congrArg Fin.val hv₁
  have hne : v₀ ≠ v₁ := by
    rintro rfl
    omega
  have hadj : G.Adj v₁ v₀ := by
    by_contra hnadj
    have hv₀_notMem : v₀ ∉ G.neighborFinset v₁ :=
      (G.mem_neighborFinset v₁ v₀).not.mpr hnadj
    have hv₁_notMem : v₁ ∉ insert v₀ (G.neighborFinset v₁) := by
      simp [hne.symm, G.notMem_neighborFinset_self v₁]
    have hlt := Finset.card_lt_univ_of_notMem hv₁_notMem
    rw [Finset.card_insert_of_notMem hv₀_notMem, G.card_neighborFinset_eq_degree, hdeg₁] at hlt
    omega
  have hpos : 0 < G.degree v₀ := hadj.symm.degree_pos_left
  omega

/-- Sharpness witness for `exists_distinct_eq_degree_of_two_le_card`: on `Fin 1`, no simple graph
has two distinct vertices of equal degree. -/
theorem not_exists_distinct_eq_degree_fin_one
    (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj] :
    ¬ ∃ u v : Fin 1, u ≠ v ∧ G.degree u = G.degree v := by
  rintro ⟨u, v, huv, -⟩
  exact huv (Subsingleton.elim u v)

end DegreePigeonhole

end SimpleGraph
