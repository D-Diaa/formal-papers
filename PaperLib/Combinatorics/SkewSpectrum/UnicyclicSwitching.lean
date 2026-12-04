/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SkewSpectrum.EdgeDeletion

/-!
# Acyclic and Unicyclic Switching Equivalence and Cycle Orientation Classification

This module classifies switching equivalence (`Matrix.SwitchingEquiv`) of real skew adjacency
matrices on finite acyclic and unicyclic simple graphs, introduces the canonical unique-cycle
orientation sign `SimpleGraph.IsUnicyclic.uniqueCycleSign`, defines evenly (`G⁻`,
`SimpleGraph.IsUnicyclic.IsCycleMinOriented`) and oddly (`G⁺`,
`SimpleGraph.IsUnicyclic.IsCycleMaxOriented`) oriented skew adjacency matrices, proves their
existence, switching invariance, isomorphism invariance, and stability under pendant-vertex
deletion, and establishes the odd-girth up-to-negation switching classification together with an
even-girth sharpness counterexample on `C₄`.

## Main declarations

* **Acyclic switching equivalence**:
  `SimpleGraph.IsAcyclic.switchingEquiv_of_isSkewAdjMatrix`,
  `SimpleGraph.IsTree.switchingEquiv_of_isSkewAdjMatrix`.
* **Unique cycle structure and cycle sign on unicyclic graphs**:
  `SimpleGraph.IsUnicyclic.uniqueSimpleCycle`, `SimpleGraph.IsUnicyclic.eq_uniqueSimpleCycle`,
  `SimpleGraph.IsUnicyclic.girth`, `SimpleGraph.IsUnicyclic.three_le_girth`,
  `SimpleGraph.IsUnicyclic.girth_le_card`, `SimpleGraph.IsUnicyclic.even_girth_iff_isBipartite`,
  `SimpleGraph.IsUnicyclic.odd_girth_iff_isOddCycleGraph`,
  `SimpleGraph.IsUnicyclic.uniqueCyclePerm`, `SimpleGraph.IsUnicyclic.uniqueEvenCyclePair`,
  `SimpleGraph.IsUnicyclic.isEvenDicycle_uniqueCyclePerm`,
  `SimpleGraph.IsUnicyclic.pair_inv_eq_uniqueEvenCyclePair`,
  `SimpleGraph.IsUnicyclic.uniqueCycleSign`,
  `SimpleGraph.IsUnicyclic.uniqueCycleSign_eq_dicycleSign`,
  `SimpleGraph.IsUnicyclic.uniqueCycleSign_eq_one_or_neg_one`,
  `SimpleGraph.IsUnicyclic.uniqueCycleSign_sign_diagonal_conj`,
  `SimpleGraph.Iso.unicyclic_girth_eq`, `SimpleGraph.Iso.uniqueCycleSign_reindex`.
* **Unicyclic switching classification and `G⁻`/`G⁺` orientation classes**:
  `SimpleGraph.IsUnicyclic.switchingEquiv_iff_dicycleSign_eq`,
  `SimpleGraph.IsUnicyclic.switchingEquiv_iff_uniqueCycleSign_eq`,
  `SimpleGraph.IsUnicyclic.switchingEquiv_or_neg`,
  `SimpleGraph.IsUnicyclic.IsCycleMinOriented`, `SimpleGraph.IsUnicyclic.IsCycleMaxOriented`,
  `SimpleGraph.IsUnicyclic.exists_isCycleMinOriented`,
  `SimpleGraph.IsUnicyclic.exists_isCycleMaxOriented`,
  `SimpleGraph.IsUnicyclic.switchingEquiv_of_isCycleMinOriented`,
  `SimpleGraph.IsUnicyclic.switchingEquiv_of_isCycleMaxOriented`,
  `SimpleGraph.IsUnicyclic.charpoly_eq_of_isCycleMinOriented`,
  `SimpleGraph.IsUnicyclic.charpoly_eq_of_isCycleMaxOriented`,
  `SimpleGraph.IsUnicyclic.skewEnergy_eq_of_isCycleMinOriented`,
  `SimpleGraph.IsUnicyclic.skewEnergy_eq_of_isCycleMaxOriented`,
  `SimpleGraph.Iso.isCycleMinOriented_reindex_iff`,
  `SimpleGraph.Iso.isCycleMaxOriented_reindex_iff`.
* **Pendant-deletion stability**:
  `SimpleGraph.IsUnicyclic.induce_erase_of_degree_eq_one`,
  `SimpleGraph.IsUnicyclic.girth_induce_erase_of_degree_eq_one`,
  `SimpleGraph.IsUnicyclic.uniqueCycleSign_submatrix_erase_of_degree_eq_one`,
  `SimpleGraph.IsUnicyclic.IsCycleMinOriented.induce_erase_of_degree_eq_one`,
  `SimpleGraph.IsUnicyclic.IsCycleMaxOriented.induce_erase_of_degree_eq_one`.
* **Concrete witnesses**:
  `SimpleGraph.isUnicyclic_cycleGraph_four`, `SimpleGraph.girth_cycleGraph_four`,
  `SimpleGraph.isCycleMinOriented_cycleGraph_four_neg`,
  `SimpleGraph.isCycleMaxOriented_cycleGraph_four_pos`,
  `SimpleGraph.switchingEquiv_neg_self_cycleGraph_four_pos`,
  `SimpleGraph.not_switchingEquiv_cycleGraph_four_neg_neg_pos`,
  `SimpleGraph.switchingEquiv_or_neg_completeGraph_fin_three`.
-/

@[expose] public section

open Matrix Polynomial
open scoped Finset

namespace SimpleGraph

/-! ### 1. Switching Equivalence on Acyclic Graphs -/

section AcyclicSwitching

private lemma isAcyclic_switchingEquiv_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsAcyclic →
        ∀ {S₁ S₂ : Matrix V V ℝ}, G.IsSkewAdjMatrix S₁ → G.IsSkewAdjMatrix S₂ →
          S₁.SwitchingEquiv S₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G hn hG S₁ S₂ hS₁ hS₂
    classical
    by_cases hadj : ∃ a b : V, G.Adj a b
    · obtain ⟨a, b, hab⟩ := hadj
      obtain ⟨v, hv⟩ := hG.exists_degree_eq_one_of_adj hab
      obtain ⟨u, huv, huniq⟩ := (isPendant_iff.mpr hv).existsUnique_adj
      let P : Set V := {w : V | w ≠ v}
      let G' := G.induce P
      have hcardP : Fintype.card P = n - 1 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun _ ↦ by simp [P]),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
      have hlt : n - 1 < n := by
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      obtain ⟨d', hd', hd'_eq⟩ :=
        ih (n - 1) hlt G' hcardP (hG.induce P) (hS₁.induce P) (hS₂.induce P)
      let d : V → ℝ := fun x ↦
        if hx : x = v then (d' ⟨u, huv.ne.symm⟩ * S₁ v u) * S₂ v u else d' ⟨x, hx⟩
      refine ⟨d, fun x ↦ ?_, ?_⟩
      · by_cases hx : x = v
        · simp only [d, hx, ↓reduceDIte]
          rcases hd' ⟨u, huv.ne.symm⟩ with h1 | h1 <;>
            rcases hS₁.eq_one_or_neg_one_of_adj huv with h2 | h2 <;>
            rcases hS₂.eq_one_or_neg_one_of_adj huv with h3 | h3 <;>
            simp [h1, h2, h3]
        · simp only [d, hx, ↓reduceDIte]
          exact hd' ⟨x, hx⟩
      · ext i j
        rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hi : i = v <;> by_cases hj : j = v
        · subst hi; subst hj
          simp [hS₁.diag_zero, hS₂.diag_zero]
        · subst hi
          by_cases hju : j = u
          · subst hju
            simp only [d, ↓reduceDIte, hj]
            have hd'sq : d' ⟨j, huv.ne.symm⟩ * d' ⟨j, huv.ne.symm⟩ = 1 := by
              rcases hd' ⟨j, huv.ne.symm⟩ with h | h <;> simp [h]
            have hS1sq : S₁ i j * S₁ i j = 1 := by
              rcases hS₁.eq_one_or_neg_one_of_adj huv with h | h <;> simp [h]
            symm
            calc (d' ⟨j, huv.ne.symm⟩ * S₁ i j * S₂ i j) * (S₁ i j * d' ⟨j, hj⟩)
                = (d' ⟨j, huv.ne.symm⟩ * d' ⟨j, huv.ne.symm⟩) * (S₁ i j * S₁ i j) * S₂ i j := by
                    ring
              _ = S₂ i j := by rw [hd'sq, hS1sq, one_mul, one_mul]
          · have hna : ¬ G.Adj i j := fun hij ↦ hju (huniq j hij)
            simp [hS₁.eq_zero_of_not_adj hna, hS₂.eq_zero_of_not_adj hna]
        · subst hj
          by_cases hiu : i = u
          · subst hiu
            simp only [d, ↓reduceDIte, hi]
            have hS1_sym : S₁ i j = -S₁ j i := hS₁.apply_symm j i
            have hS2_sym : S₂ i j = -S₂ j i := hS₂.apply_symm j i
            have hd'sq : d' ⟨i, huv.ne.symm⟩ * d' ⟨i, huv.ne.symm⟩ = 1 := by
              rcases hd' ⟨i, huv.ne.symm⟩ with h | h <;> simp [h]
            have hS1sq : S₁ j i * S₁ j i = 1 := by
              rcases hS₁.eq_one_or_neg_one_of_adj huv with h | h <;> simp [h]
            symm
            calc d' ⟨i, hi⟩ * (S₁ i j * (d' ⟨i, huv.ne.symm⟩ * S₁ j i * S₂ j i))
                = -(d' ⟨i, huv.ne.symm⟩ * d' ⟨i, huv.ne.symm⟩) * (S₁ j i * S₁ j i) * S₂ j i := by
                    rw [hS1_sym]; ring
              _ = -S₂ j i := by rw [hd'sq, hS1sq]; ring
              _ = S₂ i j := hS2_sym.symm
          · have hna : ¬ G.Adj i j := fun hij ↦ hiu (huniq i hij.symm)
            simp [hS₁.eq_zero_of_not_adj hna, hS₂.eq_zero_of_not_adj hna]
        · have hij := congrFun (congrFun hd'_eq ⟨i, hi⟩) ⟨j, hj⟩
          simp only [Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
          simpa only [d, hi, hj, ↓reduceDIte, mul_assoc] using hij
    · push Not at hadj
      have h0 : S₁ = S₂ := Matrix.ext fun i j ↦
        (hS₁.eq_zero_of_not_adj (hadj i j)).trans (hS₂.eq_zero_of_not_adj (hadj i j)).symm
      subst h0
      exact Matrix.SwitchingEquiv.refl S₁

/-- Every two skew adjacency matrices of a finite acyclic simple graph are switching-equivalent. -/
theorem IsAcyclic.switchingEquiv_of_isSkewAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {S₁ S₂ : Matrix V V ℝ}
    (hS₁ : G.IsSkewAdjMatrix S₁) (hS₂ : G.IsSkewAdjMatrix S₂) :
    S₁.SwitchingEquiv S₂ :=
  isAcyclic_switchingEquiv_aux (Fintype.card V) G rfl hG hS₁ hS₂

/-- Every two skew adjacency matrices of a finite tree are switching-equivalent. -/
theorem IsTree.switchingEquiv_of_isSkewAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {S₁ S₂ : Matrix V V ℝ}
    (hS₁ : G.IsSkewAdjMatrix S₁) (hS₂ : G.IsSkewAdjMatrix S₂) :
    S₁.SwitchingEquiv S₂ :=
  hG.isAcyclic.switchingEquiv_of_isSkewAdjMatrix hS₁ hS₂

end AcyclicSwitching

/-! ### 2. Unique Cycle, Cycle Sign, and Unicyclic Switching Classification -/

section UnicyclicCycle

variable {V W : Type*} [Fintype V]

/-- The unique unoriented simple cycle of a finite unicyclic graph `G`. -/
noncomputable def IsUnicyclic.uniqueSimpleCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : SimpleCycle G :=
  (hG.existsUnique_simpleCycle).choose

/-- Definitional unfolding of `IsUnicyclic.uniqueSimpleCycle`. -/
theorem IsUnicyclic.uniqueSimpleCycle_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) :
    hG.uniqueSimpleCycle = (hG.existsUnique_simpleCycle).choose :=
  rfl

/-- Any simple cycle of a unicyclic graph `G` coincides with `hG.uniqueSimpleCycle`. -/
theorem IsUnicyclic.eq_uniqueSimpleCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (γ : SimpleCycle G) : γ = hG.uniqueSimpleCycle :=
  (hG.existsUnique_simpleCycle.choose_spec.2 γ trivial).trans
    (hG.existsUnique_simpleCycle.choose_spec.2 hG.uniqueSimpleCycle trivial).symm

/-- The girth (length of the unique simple cycle) of a finite unicyclic graph. -/
noncomputable def IsUnicyclic.girth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : ℕ :=
  hG.uniqueSimpleCycle.length

/-- Definitional unfolding of `IsUnicyclic.girth`. -/
theorem IsUnicyclic.girth_def {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    hG.girth = hG.uniqueSimpleCycle.length :=
  rfl

/-- Every unicyclic graph has girth at least `3`. -/
theorem IsUnicyclic.three_le_girth {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    3 ≤ hG.girth :=
  hG.uniqueSimpleCycle.three_le_length

/-- Every unicyclic graph has girth at most `Fintype.card V`. -/
theorem IsUnicyclic.girth_le_card {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    hG.girth ≤ Fintype.card V :=
  hG.uniqueSimpleCycle.length_le_card

/-- A unicyclic graph has even girth if and only if it is bipartite. -/
theorem IsUnicyclic.even_girth_iff_isBipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : Even hG.girth ↔ G.IsBipartite := by
  constructor
  · intro heven
    by_contra hnb
    exact Nat.not_even_iff_odd.mpr (hG.odd_length_of_not_isBipartite hnb hG.uniqueSimpleCycle)
      heven
  · intro hbip
    rw [isBipartite_iff_forall_isCycle_even] at hbip
    obtain ⟨u, w, hw, heq⟩ := hG.uniqueSimpleCycle.exists_ofWalk_eq
    rw [IsUnicyclic.girth_def, ← heq, SimpleCycle.length_ofWalk]
    exact hbip w hw

/-- A unicyclic graph has odd girth if and only if it is an odd-cycle graph. -/
theorem IsUnicyclic.odd_girth_iff_isOddCycleGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : Odd hG.girth ↔ G.IsOddCycleGraph := by
  constructor
  · intro hodd u w hw
    rw [← SimpleCycle.length_ofWalk w hw, hG.eq_uniqueSimpleCycle (SimpleCycle.ofWalk w hw),
      ← IsUnicyclic.girth_def]
    exact Nat.not_even_iff_odd.mpr hodd
  · intro hodd
    obtain ⟨u, w, hw, heq⟩ := hG.uniqueSimpleCycle.exists_ofWalk_eq
    rw [IsUnicyclic.girth_def, ← heq, SimpleCycle.length_ofWalk, ← Nat.not_even_iff_odd]
    exact hodd w hw

/-- Graph isomorphisms preserve the girth of unicyclic graphs. -/
theorem Iso.unicyclic_girth_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsUnicyclic) (hH : H.IsUnicyclic) (e : G ≃g H) :
    hG.girth = hH.girth := by
  classical
  obtain ⟨u, w, hw, hweq⟩ := hG.uniqueSimpleCycle.exists_ofWalk_eq
  let w' : H.Walk (e u) (e u) := w.map e.toHom
  have hw' : w'.IsCycle := hw.map e.injective
  let γ' : SimpleCycle H := SimpleCycle.ofWalk w' hw'
  have hγ' : γ' = hH.uniqueSimpleCycle := hH.eq_uniqueSimpleCycle γ'
  calc hG.girth = hG.uniqueSimpleCycle.length := hG.girth_def
    _ = (SimpleCycle.ofWalk w hw).length := by rw [hweq]
    _ = w.length := SimpleCycle.length_ofWalk w hw
    _ = w'.length := (w.length_map e.toHom).symm
    _ = γ'.length := (SimpleCycle.length_ofWalk w' hw').symm
    _ = hH.uniqueSimpleCycle.length := by rw [hγ']
    _ = hH.girth := hH.girth_def.symm

variable [DecidableEq V]

/-- A canonical cyclic permutation traversing the unique simple cycle of a unicyclic graph. -/
noncomputable def IsUnicyclic.uniqueCyclePerm {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : Equiv.Perm V :=
  (PaperLib.SimpleGraph.SimpleCycle.exists_permCycle hG.uniqueSimpleCycle).choose

/-- `hG.uniqueCyclePerm` is a cyclic permutation. -/
theorem IsUnicyclic.uniqueCyclePerm_isCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : hG.uniqueCyclePerm.IsCycle :=
  (PaperLib.SimpleGraph.SimpleCycle.exists_permCycle hG.uniqueSimpleCycle).choose_spec.1

/-- The support size of `hG.uniqueCyclePerm` equals `hG.girth`. -/
@[simp]
theorem IsUnicyclic.card_support_uniqueCyclePerm {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : #hG.uniqueCyclePerm.support = hG.girth :=
  (PaperLib.SimpleGraph.SimpleCycle.exists_permCycle hG.uniqueSimpleCycle).choose_spec.2.1

/-- Every arc `(x, hG.uniqueCyclePerm x)` on the support is an edge of `G`. -/
theorem IsUnicyclic.adj_uniqueCyclePerm {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {x : V} (hx : x ∈ hG.uniqueCyclePerm.support) :
    G.Adj x (hG.uniqueCyclePerm x) :=
  (PaperLib.SimpleGraph.SimpleCycle.exists_permCycle hG.uniqueSimpleCycle).choose_spec.2.2.1 x hx

/-- The undirected edge set of `hG.uniqueCyclePerm` equals `hG.uniqueSimpleCycle.edges`. -/
@[simp]
theorem IsUnicyclic.dicycleEdges_uniqueCyclePerm {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : dicycleEdges hG.uniqueCyclePerm = hG.uniqueSimpleCycle.edges :=
  (PaperLib.SimpleGraph.SimpleCycle.exists_permCycle hG.uniqueSimpleCycle).choose_spec.2.2.2

/-- The canonical undirected cycle pair `s(c, c⁻¹)` of a finite unicyclic graph. -/
noncomputable def IsUnicyclic.uniqueEvenCyclePair {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : Sym2 (Equiv.Perm V) :=
  s(hG.uniqueCyclePerm, hG.uniqueCyclePerm⁻¹)

/-- Definitional unfolding of `IsUnicyclic.uniqueEvenCyclePair`. -/
theorem IsUnicyclic.uniqueEvenCyclePair_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) :
    hG.uniqueEvenCyclePair = s(hG.uniqueCyclePerm, hG.uniqueCyclePerm⁻¹) :=
  rfl

/-- In an even-girth unicyclic graph, `hG.uniqueCyclePerm` is an even dicycle. -/
theorem IsUnicyclic.isEvenDicycle_uniqueCyclePerm {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (heven : Even hG.girth) :
    G.IsEvenDicycle hG.uniqueCyclePerm := by
  have h4 : 4 ≤ hG.girth := by
    have h3 := hG.three_le_girth
    rcases heven with ⟨m, hm⟩
    omega
  exact ⟨hG.uniqueCyclePerm_isCycle, hG.card_support_uniqueCyclePerm.symm ▸ h4,
    hG.card_support_uniqueCyclePerm.symm ▸ heven, fun _ hx ↦ hG.adj_uniqueCyclePerm hx⟩

/-- Every even dicycle `c` in a unicyclic graph produces the same undirected cycle pair
`s(c, c⁻¹) = hG.uniqueEvenCyclePair`. -/
theorem IsUnicyclic.pair_inv_eq_uniqueEvenCyclePair {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {c : Equiv.Perm V} (hc : G.IsEvenDicycle c) :
    s(c, c⁻¹) = hG.uniqueEvenCyclePair := by
  have heven : Even hG.girth := by
    by_contra hnod
    exact hc.not_isOddCycleGraph
      (hG.odd_girth_iff_isOddCycleGraph.mp (Nat.not_even_iff_odd.mp hnod))
  have hc0 := hG.isEvenDicycle_uniqueCyclePerm heven
  have hed : dicycleEdges c = dicycleEdges hG.uniqueCyclePerm := by
    rw [← PaperLib.SimpleGraph.IsEvenDicycle.edges_toSimpleCycle hc,
      hG.eq_uniqueSimpleCycle (PaperLib.SimpleGraph.IsEvenDicycle.toSimpleCycle hc),
      hG.dicycleEdges_uniqueCyclePerm]
  exact hc.pair_inv_eq_of_dicycleEdges_eq hc0 hed

/-- The canonical undirected cycle sign of a matrix `S` along the unique cycle of a unicyclic
graph (`cycleSign S hG.uniqueEvenCyclePair`). For even-girth unicyclic graphs and skew-symmetric
matrices `S`, this equals `+1` (`G⁻`) or `-1` (`G⁺`); for odd-girth unicyclic graphs and
skew-symmetric `S`, it equals `0`. -/
noncomputable def IsUnicyclic.uniqueCycleSign {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (S : Matrix V V ℝ) : ℝ :=
  cycleSign S hG.uniqueEvenCyclePair

/-- Definitional unfolding of `IsUnicyclic.uniqueCycleSign`. -/
theorem IsUnicyclic.uniqueCycleSign_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (S : Matrix V V ℝ) :
    hG.uniqueCycleSign S = cycleSign S hG.uniqueEvenCyclePair :=
  rfl

/-- For a skew-symmetric matrix `Sᵀ = -S` on an even-girth unicyclic graph, `uniqueCycleSign`
agrees with `dicycleSign S hG.uniqueCyclePerm`. -/
theorem IsUnicyclic.uniqueCycleSign_eq_dicycleSign {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (heven : Even hG.girth) {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    hG.uniqueCycleSign S = dicycleSign S hG.uniqueCyclePerm := by
  rw [uniqueCycleSign_def, uniqueEvenCyclePair_def]
  exact cycleSign_pair_inv hS (hG.card_support_uniqueCyclePerm.symm ▸ heven)

/-- On an odd-girth unicyclic graph, `uniqueCycleSign` vanishes for every skew-symmetric matrix. -/
theorem IsUnicyclic.uniqueCycleSign_eq_zero_of_odd {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hodd : Odd hG.girth) {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    hG.uniqueCycleSign S = 0 := by
  rw [uniqueCycleSign_def, uniqueEvenCyclePair_def, cycleSign_mk,
    dicycleSign_inv_of_transpose_eq_neg hS, hG.card_support_uniqueCyclePerm, hodd.neg_one_pow]
  ring

/-- On an even-girth unicyclic graph, `uniqueCycleSign` of any skew adjacency matrix equals `1` or
`-1`. -/
theorem IsUnicyclic.uniqueCycleSign_eq_one_or_neg_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (heven : Even hG.girth) {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S) :
    hG.uniqueCycleSign S = 1 ∨ hG.uniqueCycleSign S = -1 := by
  rw [hG.uniqueCycleSign_eq_dicycleSign heven hS.transpose_eq_neg]
  exact dicycleSign_eq_one_or_neg_one hS fun _ hx ↦ hG.adj_uniqueCyclePerm hx

/-- Flipping a single edge of the unique cycle negates `uniqueCycleSign` when `Sᵀ = -S` and
`Even hG.girth`. -/
theorem IsUnicyclic.uniqueCycleSign_flipEdge_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (heven : Even hG.girth) {S : Matrix V V ℝ} (hS : Sᵀ = -S)
    {e : Sym2 V} (he : e ∈ hG.uniqueSimpleCycle.edges) :
    hG.uniqueCycleSign (flipEdge S e) = -hG.uniqueCycleSign S := by
  have hc := hG.isEvenDicycle_uniqueCyclePerm heven
  rw [uniqueCycleSign_def, uniqueEvenCyclePair_def, hc.cycleSign_flipEdge hS e, cycleEdges_pair_inv,
    hG.dicycleEdges_uniqueCyclePerm, ← uniqueEvenCyclePair_def, ← uniqueCycleSign_def]
  simp [he]

private lemma dicycleSign_sign_diagonal_conj {S : Matrix V V ℝ} {d : V → ℝ}
    (hd : ∀ v, d v = 1 ∨ d v = -1) (c : Equiv.Perm V) :
    dicycleSign (Matrix.diagonal d * S * Matrix.diagonal d) c = dicycleSign S c := by
  rw [dicycleSign_eq_prod, dicycleSign_eq_prod]
  have hmul : ∏ u ∈ c.support, (Matrix.diagonal d * S * Matrix.diagonal d) u (c u) =
      (∏ u ∈ c.support, d u) * (∏ u ∈ c.support, d (c u)) * ∏ u ∈ c.support, S u (c u) := by
    have hfac : ∀ u ∈ c.support,
        (Matrix.diagonal d * S * Matrix.diagonal d) u (c u) = d u * d (c u) * S u (c u) := by
      intro u _
      rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hperm : ∏ u ∈ c.support, d (c u) = ∏ u ∈ c.support, d u :=
    Finset.prod_nbij (fun u ↦ c u) (fun _ hu ↦ Equiv.Perm.apply_mem_support.mpr hu)
      (fun _ _ _ _ h ↦ c.injective h)
      (fun u hu ↦ ⟨c⁻¹ u, by
        rw [← Equiv.Perm.support_inv] at hu ⊢; exact Equiv.Perm.apply_mem_support.mpr hu,
        by simp⟩)
      (fun _ _ ↦ rfl)
  have hsq : (∏ u ∈ c.support, d u) * (∏ u ∈ c.support, d u) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun u _ ↦ by rcases hd u with h | h <;> simp [h]
  rw [hmul, hperm, hsq, one_mul]

/-- Sign-diagonal conjugation preserves `uniqueCycleSign`. -/
theorem IsUnicyclic.uniqueCycleSign_sign_diagonal_conj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (S : Matrix V V ℝ) {d : V → ℝ} (hd : ∀ v, d v = 1 ∨ d v = -1) :
    hG.uniqueCycleSign (Matrix.diagonal d * S * Matrix.diagonal d) = hG.uniqueCycleSign S := by
  simp only [uniqueCycleSign_def, uniqueEvenCyclePair_def, cycleSign_mk,
    dicycleSign_sign_diagonal_conj hd]

/-- Vertex switching preserves `uniqueCycleSign`. -/
theorem IsUnicyclic.uniqueCycleSign_switchVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (S : Matrix V V ℝ) (W : Set V) :
    hG.uniqueCycleSign (S.switchVerts W) = hG.uniqueCycleSign S := by
  obtain ⟨d, hd, hEq⟩ := Matrix.switchVerts_eq_diagonal_conj S W
  rw [hEq]
  exact hG.uniqueCycleSign_sign_diagonal_conj S hd

/-- Graph isomorphism reindexing preserves `uniqueCycleSign` for skew-symmetric matrices. -/
theorem Iso.uniqueCycleSign_reindex [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsUnicyclic) (hH : H.IsUnicyclic) (e : G ≃g H)
    {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    hH.uniqueCycleSign (Matrix.reindex e.toEquiv e.toEquiv S) = hG.uniqueCycleSign S := by
  have hS' : (Matrix.reindex e.toEquiv e.toEquiv S)ᵀ = -(Matrix.reindex e.toEquiv e.toEquiv S) := by
    ext i j
    change S (e.symm j) (e.symm i) = -S (e.symm i) (e.symm j)
    exact congrFun (congrFun hS (e.symm i)) (e.symm j)
  rcases Nat.even_or_odd hG.girth with heven | hodd
  · have heven' : Even hH.girth := e.unicyclic_girth_eq hG hH ▸ heven
    let c₀ := hG.isEvenDicycle_uniqueCyclePerm heven
    let c' : Equiv.Perm W := e.toEquiv.permCongr hG.uniqueCyclePerm
    have hc'_cyc : c'.IsCycle := by
      obtain ⟨x, hx, hsame⟩ := hG.uniqueCyclePerm_isCycle
      refine ⟨e x, fun h ↦ hx ?_, fun y hy ↦ ?_⟩
      · change e (hG.uniqueCyclePerm (e.symm (e x))) = e x at h
        rw [e.symm_apply_apply] at h
        exact e.injective h
      · have hy' : hG.uniqueCyclePerm (e.symm y) ≠ e.symm y := fun h ↦ hy (by
          change e (hG.uniqueCyclePerm (e.symm y)) = y
          rw [h, e.apply_symm_apply])
        obtain ⟨k, hk⟩ := hsame hy'
        refine ⟨k, ?_⟩
        have hpow_nat : ∀ (n : ℕ) (z : V), (c' ^ n) (e z) = e ((hG.uniqueCyclePerm ^ n) z) := by
          intro n
          induction n with
          | zero => intro z; rfl
          | succ n ih =>
            intro z
            rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
            change e (hG.uniqueCyclePerm (e.symm (e ((hG.uniqueCyclePerm ^ n) z)))) =
              e (hG.uniqueCyclePerm ((hG.uniqueCyclePerm ^ n) z))
            rw [e.symm_apply_apply]
        have hpow_inv : ∀ (n : ℕ) (z : V),
            (c'⁻¹ ^ n) (e z) = e ((hG.uniqueCyclePerm⁻¹ ^ n) z) := by
          intro n
          induction n with
          | zero => intro z; rfl
          | succ n ih =>
            intro z
            rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
            change e (hG.uniqueCyclePerm⁻¹ (e.symm (e ((hG.uniqueCyclePerm⁻¹ ^ n) z)))) =
              e (hG.uniqueCyclePerm⁻¹ ((hG.uniqueCyclePerm⁻¹ ^ n) z))
            rw [e.symm_apply_apply]
        have hpow : ∀ (m : ℤ) (z : V), (c' ^ m) (e z) = e ((hG.uniqueCyclePerm ^ m) z) := by
          intro m z
          cases m with
          | ofNat n => simpa using hpow_nat n z
          | negSucc n =>
            rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, hpow_inv (n + 1) z]
        rw [hpow k x, hk, e.apply_symm_apply]
    have hsupp_eq : c'.support = hG.uniqueCyclePerm.support.map e.toEquiv.toEmbedding := by
      ext w
      simp only [c', Equiv.Perm.mem_support, Equiv.permCongr_apply, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro hw
        refine ⟨e.toEquiv.symm w, fun hfix ↦ hw ?_, by simp⟩
        rw [hfix, Equiv.apply_symm_apply]
      · rintro ⟨v, hv, rfl⟩
        intro hfix
        apply hv
        change e (hG.uniqueCyclePerm (e.symm (e v))) = e v at hfix
        rw [e.symm_apply_apply] at hfix
        exact e.injective hfix
    have hc'_card : #c'.support = #hG.uniqueCyclePerm.support := by
      rw [hsupp_eq, Finset.card_map]
    have hc'_even : Even #c'.support := hc'_card ▸ c₀.even_card_support
    have hc'_4 : 4 ≤ #c'.support := hc'_card ▸ c₀.four_le_card_support
    have hc'_adj : ∀ w ∈ c'.support, H.Adj w (c' w) := fun w hw ↦ by
      rw [hsupp_eq, Finset.mem_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      have hvw := hG.adj_uniqueCyclePerm hv
      change H.Adj (e v) (e (hG.uniqueCyclePerm (e.symm (e v))))
      rw [e.symm_apply_apply, e.map_rel_iff]
      exact hvw
    have hc' : H.IsEvenDicycle c' := ⟨hc'_cyc, hc'_4, hc'_even, hc'_adj⟩
    have hpair : s(c', c'⁻¹) = hH.uniqueEvenCyclePair :=
      hH.pair_inv_eq_uniqueEvenCyclePair hc'
    have hsign_c' :
        dicycleSign (Matrix.reindex e.toEquiv e.toEquiv S) c' =
          dicycleSign S hG.uniqueCyclePerm := by
      rw [dicycleSign_eq_prod, dicycleSign_eq_prod, hsupp_eq, Finset.prod_map]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      change S (e.symm (e v)) (e.symm (e (hG.uniqueCyclePerm (e.symm (e v))))) =
        S v (hG.uniqueCyclePerm v)
      simp only [RelIso.symm_apply_apply]
    rw [IsUnicyclic.uniqueCycleSign_def, ← hpair, cycleSign_pair_inv hS' hc'_even, hsign_c',
      ← hG.uniqueCycleSign_eq_dicycleSign heven hS]
  · have hodd' : Odd hH.girth := e.unicyclic_girth_eq hG hH ▸ hodd
    rw [hH.uniqueCycleSign_eq_zero_of_odd hodd' hS', hG.uniqueCycleSign_eq_zero_of_odd hodd hS]

end UnicyclicCycle

/-! ### 3. Unicyclic Switching Classification and Extremal Cycle Orientations -/

section UnicyclicSwitching

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- **Switching Equivalence Classification on Unicyclic Graphs**: two skew adjacency matrices `S₁`,
`S₂` of a finite unicyclic graph `G` are switching-equivalent if and only if they have the same
dicycle sign along `hG.uniqueCyclePerm`. -/
theorem IsUnicyclic.switchingEquiv_iff_dicycleSign_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {S₁ S₂ : Matrix V V ℝ}
    (hS₁ : G.IsSkewAdjMatrix S₁) (hS₂ : G.IsSkewAdjMatrix S₂) :
    S₁.SwitchingEquiv S₂ ↔
      dicycleSign S₁ hG.uniqueCyclePerm = dicycleSign S₂ hG.uniqueCyclePerm := by
  let c := hG.uniqueCyclePerm
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact (dicycleSign_sign_diagonal_conj hd c).symm
  · intro hsign
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp
      (by linarith [hG.three_le_girth, hG.card_support_uniqueCyclePerm] : 0 < #c.support)
    let v₀ := c u₀
    let e₀ : Sym2 V := s(u₀, v₀)
    have he₀ : e₀ ∈ hG.uniqueSimpleCycle.edges := by
      rw [← hG.dicycleEdges_uniqueCyclePerm]
      exact mem_dicycleEdges_iff.mpr ⟨u₀, hu₀, rfl⟩
    have hT : (G.deleteEdges {e₀}).IsTree := hG.deleteEdge_isTree_of_mem he₀
    obtain ⟨d, hd, hd_eq⟩ := hT.switchingEquiv_of_isSkewAdjMatrix
      (hS₁.deleteEdges_singleton e₀) (hS₂.deleteEdges_singleton e₀)
    let S₁' := Matrix.diagonal d * S₁ * Matrix.diagonal d
    have hSw : S₁.SwitchingEquiv S₁' := ⟨d, hd, rfl⟩
    have hS₁' : G.IsSkewAdjMatrix S₁' := hS₁.switchingEquiv hSw
    have hsign' : dicycleSign S₁' c = dicycleSign S₂ c := by
      simpa [S₁', dicycleSign_sign_diagonal_conj hd c] using hsign
    have hother : ∀ x y : V, s(x, y) ≠ e₀ → S₁' x y = S₂ x y := fun x y hxy ↦ by
      have h := congrFun (congrFun hd_eq x) y
      rw [Matrix.deleteEdgeMatrix_apply_of_ne hxy] at h
      have hl : (Matrix.diagonal d * Matrix.deleteEdgeMatrix S₁ e₀ * Matrix.diagonal d) x y =
          (Matrix.diagonal d * S₁ * Matrix.diagonal d) x y := by
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal,
          Matrix.deleteEdgeMatrix_apply_of_ne hxy]
      rw [hl] at h
      exact h.symm
    have he_u₀ : ∀ x ∈ c.support, s(x, c x) = e₀ → x = u₀ := fun x hx hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · have hpow2 : (c ^ 2) u₀ = u₀ := by
          rw [pow_two, Equiv.Perm.mul_apply, show c u₀ = v₀ from rfl, ← h1, h2]
        have hdvd2 : #c.support ∣ 2 := hG.uniqueCyclePerm_isCycle.orderOf ▸
          orderOf_dvd_of_pow_eq_one
            ((hG.uniqueCyclePerm_isCycle.pow_eq_one_iff'
              (Equiv.Perm.mem_support.mp hu₀)).mpr hpow2)
        have hle2 : #c.support ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
        linarith [hG.three_le_girth, hG.card_support_uniqueCyclePerm]
    have hprod_erase : ∏ x ∈ c.support.erase u₀, S₁' x (c x) =
        ∏ x ∈ c.support.erase u₀, S₂ x (c x) := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx_ne : x ≠ u₀ := Finset.ne_of_mem_erase hx
      have hx_mem : x ∈ c.support := Finset.mem_of_mem_erase hx
      exact hother x (c x) fun hEq ↦ hx_ne (he_u₀ x hx_mem hEq)
    have hprod_ne : ∏ x ∈ c.support.erase u₀, S₂ x (c x) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun x hx ↦ ?_
      exact hS₂.ne_zero_of_adj (hG.adj_uniqueCyclePerm (Finset.mem_of_mem_erase hx))
    rw [dicycleSign_eq_prod, dicycleSign_eq_prod, ← Finset.mul_prod_erase _ _ hu₀,
      ← Finset.mul_prod_erase _ _ hu₀, hprod_erase] at hsign'
    have hu₀v₀ : S₁' u₀ v₀ = S₂ u₀ v₀ := mul_right_cancel₀ hprod_ne hsign'
    have hv₀u₀ : S₁' v₀ u₀ = S₂ v₀ u₀ := by
      rw [hS₁'.apply_symm u₀ v₀, hS₂.apply_symm u₀ v₀, hu₀v₀]
    have hEq_mat : S₁' = S₂ := by
      ext i j
      by_cases hij : s(i, j) = e₀
      · rcases Sym2.eq_iff.mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu₀v₀
        · exact hv₀u₀
      · exact hother i j hij
    exact hEq_mat ▸ hSw

/-- On an even-girth unicyclic graph, two skew adjacency matrices are switching-equivalent if and
only if they have the same `uniqueCycleSign`. -/
theorem IsUnicyclic.switchingEquiv_iff_uniqueCycleSign_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (heven : Even hG.girth) {S₁ S₂ : Matrix V V ℝ}
    (hS₁ : G.IsSkewAdjMatrix S₁) (hS₂ : G.IsSkewAdjMatrix S₂) :
    S₁.SwitchingEquiv S₂ ↔ hG.uniqueCycleSign S₁ = hG.uniqueCycleSign S₂ := by
  rw [hG.switchingEquiv_iff_dicycleSign_eq hS₁ hS₂,
    hG.uniqueCycleSign_eq_dicycleSign heven hS₁.transpose_eq_neg,
    hG.uniqueCycleSign_eq_dicycleSign heven hS₂.transpose_eq_neg]

/-- On an odd-girth unicyclic graph, every two skew adjacency matrices are switching-equivalent up
to negation: `S₁.SwitchingEquiv S₂ ∨ S₁.SwitchingEquiv (-S₂)`. -/
theorem IsUnicyclic.switchingEquiv_or_neg {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hodd : Odd hG.girth) {S₁ S₂ : Matrix V V ℝ}
    (hS₁ : G.IsSkewAdjMatrix S₁) (hS₂ : G.IsSkewAdjMatrix S₂) :
    S₁.SwitchingEquiv S₂ ∨ S₁.SwitchingEquiv (-S₂) := by
  have hadj : ∀ x ∈ hG.uniqueCyclePerm.support, G.Adj x (hG.uniqueCyclePerm x) :=
    fun _ hx ↦ hG.adj_uniqueCyclePerm hx
  rcases dicycleSign_eq_one_or_neg_one hS₁ hadj with h1 | h1 <;>
    rcases dicycleSign_eq_one_or_neg_one hS₂ hadj with h2 | h2
  · left; exact (hG.switchingEquiv_iff_dicycleSign_eq hS₁ hS₂).mpr (h1.trans h2.symm)
  · right
    have hneg : dicycleSign (-S₂) hG.uniqueCyclePerm = -dicycleSign S₂ hG.uniqueCyclePerm := by
      rw [dicycleSign_eq_prod, dicycleSign_eq_prod]
      simp_rw [Matrix.neg_apply]
      rw [Finset.prod_neg, hG.card_support_uniqueCyclePerm, hodd.neg_one_pow, neg_one_mul]
    exact (hG.switchingEquiv_iff_dicycleSign_eq hS₁ hS₂.neg).mpr (by rw [hneg, h1, h2]; norm_num)
  · right
    have hneg : dicycleSign (-S₂) hG.uniqueCyclePerm = -dicycleSign S₂ hG.uniqueCyclePerm := by
      rw [dicycleSign_eq_prod, dicycleSign_eq_prod]
      simp_rw [Matrix.neg_apply]
      rw [Finset.prod_neg, hG.card_support_uniqueCyclePerm, hodd.neg_one_pow, neg_one_mul]
    exact (hG.switchingEquiv_iff_dicycleSign_eq hS₁ hS₂.neg).mpr (by rw [hneg, h1, h2])
  · left; exact (hG.switchingEquiv_iff_dicycleSign_eq hS₁ hS₂).mpr (h1.trans h2.symm)

/-- A skew adjacency matrix `S` of a unicyclic graph `G` is **min-cycle-oriented** (`G⁻`) if it
orients the unique cycle evenly (`uniqueCycleSign S = 1`) whenever `G` has even girth. For odd
girth, every skew adjacency matrix of `G` satisfies this predicate. -/
def IsUnicyclic.IsCycleMinOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (S : Matrix V V ℝ) : Prop :=
  G.IsSkewAdjMatrix S ∧ (Even hG.girth → hG.uniqueCycleSign S = 1)

/-- Definitional unfolding of `IsUnicyclic.IsCycleMinOriented`. -/
theorem IsUnicyclic.isCycleMinOriented_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (S : Matrix V V ℝ) :
    hG.IsCycleMinOriented S =
      (G.IsSkewAdjMatrix S ∧ (Even hG.girth → hG.uniqueCycleSign S = 1)) :=
  rfl

/-- Characterization of `IsUnicyclic.IsCycleMinOriented`. -/
@[grind =]
theorem IsUnicyclic.isCycleMinOriented_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {S : Matrix V V ℝ} :
    hG.IsCycleMinOriented S ↔ G.IsSkewAdjMatrix S ∧ (Even hG.girth → hG.uniqueCycleSign S = 1) :=
  Iff.rfl

/-- A skew adjacency matrix `S` of a unicyclic graph `G` is **max-cycle-oriented** (`G⁺`) if it
orients the unique cycle oddly (`uniqueCycleSign S = -1`) whenever `G` has even girth. For odd
girth, every skew adjacency matrix of `G` satisfies this predicate. -/
def IsUnicyclic.IsCycleMaxOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (S : Matrix V V ℝ) : Prop :=
  G.IsSkewAdjMatrix S ∧ (Even hG.girth → hG.uniqueCycleSign S = -1)

/-- Definitional unfolding of `IsUnicyclic.IsCycleMaxOriented`. -/
theorem IsUnicyclic.isCycleMaxOriented_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (S : Matrix V V ℝ) :
    hG.IsCycleMaxOriented S =
      (G.IsSkewAdjMatrix S ∧ (Even hG.girth → hG.uniqueCycleSign S = -1)) :=
  rfl

/-- Characterization of `IsUnicyclic.IsCycleMaxOriented`. -/
@[grind =]
theorem IsUnicyclic.isCycleMaxOriented_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {S : Matrix V V ℝ} :
    hG.IsCycleMaxOriented S ↔ G.IsSkewAdjMatrix S ∧ (Even hG.girth → hG.uniqueCycleSign S = -1) :=
  Iff.rfl

theorem IsUnicyclic.IsCycleMinOriented.isSkewAdjMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.IsUnicyclic} {S : Matrix V V ℝ} (h : hG.IsCycleMinOriented S) :
    G.IsSkewAdjMatrix S :=
  h.1

theorem IsUnicyclic.IsCycleMinOriented.uniqueCycleSign_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.IsUnicyclic} {S : Matrix V V ℝ} (h : hG.IsCycleMinOriented S) (heven : Even hG.girth) :
    hG.uniqueCycleSign S = 1 :=
  h.2 heven

theorem IsUnicyclic.IsCycleMaxOriented.isSkewAdjMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.IsUnicyclic} {S : Matrix V V ℝ} (h : hG.IsCycleMaxOriented S) :
    G.IsSkewAdjMatrix S :=
  h.1

theorem IsUnicyclic.IsCycleMaxOriented.uniqueCycleSign_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.IsUnicyclic} {S : Matrix V V ℝ} (h : hG.IsCycleMaxOriented S) (heven : Even hG.girth) :
    hG.uniqueCycleSign S = -1 :=
  h.2 heven

/-- Every finite unicyclic graph admits a min-cycle-oriented skew adjacency matrix (`G⁻`). -/
theorem IsUnicyclic.exists_isCycleMinOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : ∃ S : Matrix V V ℝ, hG.IsCycleMinOriented S := by
  let S₀ := G.defaultSkewAdjMatrix
  have hS₀ : G.IsSkewAdjMatrix S₀ := G.isSkewAdjMatrix_defaultSkewAdjMatrix
  by_cases heven : Even hG.girth
  · rcases hG.uniqueCycleSign_eq_one_or_neg_one heven hS₀ with h | h
    · exact ⟨S₀, hS₀, fun _ ↦ h⟩
    · obtain ⟨e, he⟩ := Finset.card_pos.mp
        (by rw [← SimpleCycle.length_def, ← hG.girth_def]; linarith [hG.three_le_girth] :
          0 < #hG.uniqueSimpleCycle.edges)
      refine ⟨flipEdge S₀ e, hS₀.flipEdge e, fun _ ↦ ?_⟩
      rw [hG.uniqueCycleSign_flipEdge_of_mem heven hS₀.transpose_eq_neg he, h]
      norm_num
  · exact ⟨S₀, hS₀, fun h ↦ absurd h heven⟩

/-- Every finite unicyclic graph admits a max-cycle-oriented skew adjacency matrix (`G⁺`). -/
theorem IsUnicyclic.exists_isCycleMaxOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : ∃ S : Matrix V V ℝ, hG.IsCycleMaxOriented S := by
  let S₀ := G.defaultSkewAdjMatrix
  have hS₀ : G.IsSkewAdjMatrix S₀ := G.isSkewAdjMatrix_defaultSkewAdjMatrix
  by_cases heven : Even hG.girth
  · rcases hG.uniqueCycleSign_eq_one_or_neg_one heven hS₀ with h | h
    · obtain ⟨e, he⟩ := Finset.card_pos.mp
        (by rw [← SimpleCycle.length_def, ← hG.girth_def]; linarith [hG.three_le_girth] :
          0 < #hG.uniqueSimpleCycle.edges)
      refine ⟨flipEdge S₀ e, hS₀.flipEdge e, fun _ ↦ ?_⟩
      rw [hG.uniqueCycleSign_flipEdge_of_mem heven hS₀.transpose_eq_neg he, h]
    · exact ⟨S₀, hS₀, fun _ ↦ h⟩
  · exact ⟨S₀, hS₀, fun h ↦ absurd h heven⟩

/-- Switching equivalence preserves `IsUnicyclic.IsCycleMinOriented`. -/
theorem IsUnicyclic.isCycleMinOriented_switchingEquiv {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {S₁ S₂ : Matrix V V ℝ}
    (h1 : hG.IsCycleMinOriented S₁) (hsw : S₁.SwitchingEquiv S₂) :
    hG.IsCycleMinOriented S₂ := by
  refine ⟨h1.isSkewAdjMatrix.switchingEquiv hsw, fun hev ↦ ?_⟩
  obtain ⟨d, hd, rfl⟩ := hsw
  rw [hG.uniqueCycleSign_sign_diagonal_conj S₁ hd, h1.uniqueCycleSign_eq hev]

/-- Switching equivalence preserves `IsUnicyclic.IsCycleMaxOriented`. -/
theorem IsUnicyclic.isCycleMaxOriented_switchingEquiv {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {S₁ S₂ : Matrix V V ℝ}
    (h1 : hG.IsCycleMaxOriented S₁) (hsw : S₁.SwitchingEquiv S₂) :
    hG.IsCycleMaxOriented S₂ := by
  refine ⟨h1.isSkewAdjMatrix.switchingEquiv hsw, fun hev ↦ ?_⟩
  obtain ⟨d, hd, rfl⟩ := hsw
  rw [hG.uniqueCycleSign_sign_diagonal_conj S₁ hd, h1.uniqueCycleSign_eq hev]

/-- Any two min-cycle-oriented skew adjacency matrices of an even-girth unicyclic graph are
switching-equivalent. -/
theorem IsUnicyclic.switchingEquiv_of_isCycleMinOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (heven : Even hG.girth) {S₁ S₂ : Matrix V V ℝ}
    (h1 : hG.IsCycleMinOriented S₁) (h2 : hG.IsCycleMinOriented S₂) :
    S₁.SwitchingEquiv S₂ :=
  (hG.switchingEquiv_iff_uniqueCycleSign_eq heven h1.isSkewAdjMatrix h2.isSkewAdjMatrix).mpr
    ((h1.uniqueCycleSign_eq heven).trans (h2.uniqueCycleSign_eq heven).symm)

/-- Any two max-cycle-oriented skew adjacency matrices of an even-girth unicyclic graph are
switching-equivalent. -/
theorem IsUnicyclic.switchingEquiv_of_isCycleMaxOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (heven : Even hG.girth) {S₁ S₂ : Matrix V V ℝ}
    (h1 : hG.IsCycleMaxOriented S₁) (h2 : hG.IsCycleMaxOriented S₂) :
    S₁.SwitchingEquiv S₂ :=
  (hG.switchingEquiv_iff_uniqueCycleSign_eq heven h1.isSkewAdjMatrix h2.isSkewAdjMatrix).mpr
    ((h1.uniqueCycleSign_eq heven).trans (h2.uniqueCycleSign_eq heven).symm)

/-- All min-cycle-oriented skew adjacency matrices of a unicyclic graph are cospectral. -/
theorem IsUnicyclic.charpoly_eq_of_isCycleMinOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {S₁ S₂ : Matrix V V ℝ}
    (h1 : hG.IsCycleMinOriented S₁) (h2 : hG.IsCycleMinOriented S₂) :
    S₁.charpoly = S₂.charpoly := by
  rcases Nat.even_or_odd hG.girth with hev | hodd
  · exact (hG.switchingEquiv_of_isCycleMinOriented hev h1 h2).charpoly_eq
  · exact (hG.odd_girth_iff_isOddCycleGraph.mp hodd).charpoly_eq_of_isSkewAdjMatrix
      h1.isSkewAdjMatrix h2.isSkewAdjMatrix

/-- All max-cycle-oriented skew adjacency matrices of a unicyclic graph are cospectral. -/
theorem IsUnicyclic.charpoly_eq_of_isCycleMaxOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {S₁ S₂ : Matrix V V ℝ}
    (h1 : hG.IsCycleMaxOriented S₁) (h2 : hG.IsCycleMaxOriented S₂) :
    S₁.charpoly = S₂.charpoly := by
  rcases Nat.even_or_odd hG.girth with hev | hodd
  · exact (hG.switchingEquiv_of_isCycleMaxOriented hev h1 h2).charpoly_eq
  · exact (hG.odd_girth_iff_isOddCycleGraph.mp hodd).charpoly_eq_of_isSkewAdjMatrix
      h1.isSkewAdjMatrix h2.isSkewAdjMatrix

/-- All min-cycle-oriented skew adjacency matrices of a unicyclic graph have the same skew
energy. -/
theorem IsUnicyclic.skewEnergy_eq_of_isCycleMinOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {S₁ S₂ : Matrix V V ℝ}
    (h1 : hG.IsCycleMinOriented S₁) (h2 : hG.IsCycleMinOriented S₂) :
    S₁.skewEnergy = S₂.skewEnergy :=
  Matrix.skewEnergy_of_charpoly_eq (hG.charpoly_eq_of_isCycleMinOriented h1 h2)

/-- All max-cycle-oriented skew adjacency matrices of a unicyclic graph have the same skew
energy. -/
theorem IsUnicyclic.skewEnergy_eq_of_isCycleMaxOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {S₁ S₂ : Matrix V V ℝ}
    (h1 : hG.IsCycleMaxOriented S₁) (h2 : hG.IsCycleMaxOriented S₂) :
    S₁.skewEnergy = S₂.skewEnergy :=
  Matrix.skewEnergy_of_charpoly_eq (hG.charpoly_eq_of_isCycleMaxOriented h1 h2)

omit [Fintype V] [DecidableEq V] in
private lemma isSkewAdjMatrix_reindex_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Matrix V V ℝ) :
    H.IsSkewAdjMatrix (Matrix.reindex e.toEquiv e.toEquiv S) ↔ G.IsSkewAdjMatrix S := by
  refine ⟨fun h ↦ ?_, e.isSkewAdjMatrix_reindex⟩
  have h1 := e.symm.isSkewAdjMatrix_reindex h
  have hEq : Matrix.reindex e.symm.toEquiv e.symm.toEquiv
      (Matrix.reindex e.toEquiv e.toEquiv S) = S := by
    ext i j
    change S (e.symm (e i)) (e.symm (e j)) = S i j
    simp [RelIso.symm_apply_apply]
  exact hEq ▸ h1

/-- Graph isomorphism reindexing preserves `IsUnicyclic.IsCycleMinOriented`. -/
theorem Iso.isCycleMinOriented_reindex_iff [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsUnicyclic) (hH : H.IsUnicyclic) (e : G ≃g H) (S : Matrix V V ℝ) :
    hH.IsCycleMinOriented (Matrix.reindex e.toEquiv e.toEquiv S) ↔ hG.IsCycleMinOriented S := by
  have hge := e.unicyclic_girth_eq hG hH
  simp only [IsUnicyclic.isCycleMinOriented_iff, isSkewAdjMatrix_reindex_iff]
  refine and_congr_right fun hS ↦ ?_
  rw [e.uniqueCycleSign_reindex hG hH hS.transpose_eq_neg, hge]

/-- Graph isomorphism reindexing preserves `IsUnicyclic.IsCycleMaxOriented`. -/
theorem Iso.isCycleMaxOriented_reindex_iff [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsUnicyclic) (hH : H.IsUnicyclic) (e : G ≃g H) (S : Matrix V V ℝ) :
    hH.IsCycleMaxOriented (Matrix.reindex e.toEquiv e.toEquiv S) ↔ hG.IsCycleMaxOriented S := by
  have hge := e.unicyclic_girth_eq hG hH
  simp only [IsUnicyclic.isCycleMaxOriented_iff, isSkewAdjMatrix_reindex_iff]
  refine and_congr_right fun hS ↦ ?_
  rw [e.uniqueCycleSign_reindex hG hH hS.transpose_eq_neg, hge]

end UnicyclicSwitching

/-! ### 4. Pendant-Deletion Stability -/

section PendantStability

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma notMem_support_of_isPath_of_degree_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hv : G.degree v = 1) {a b : V} (ha : a ≠ v) (hb : b ≠ v)
    {p : G.Walk a b} (hp : p.IsPath) : v ∉ p.support := by
  classical
  intro hmem
  obtain ⟨u, _, huniq⟩ := (isPendant_iff.mpr hv).existsUnique_adj
  induction p with
  | nil => exact ha (List.mem_singleton.mp hmem).symm
  | @cons x y z hxy q ih =>
    rcases List.mem_cons.mp hmem with rfl | hzq
    · exact ha rfl
    · by_cases hy : y = v
      · subst hy
        cases q with
        | nil => exact hb rfl
        | @cons _ w _ hyw r =>
          have hxw : x = w := (huniq x hxy.symm).trans (huniq w hyw).symm
          subst hxw
          have hnodup := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          exact hnodup.1 (Or.inr r.start_mem_support)
      · exact ih hy hb hp.of_cons hzq

private def induceWalkOfNotMem {G : SimpleGraph V} {v : V} :
    ∀ {a b : V} (p : G.Walk a b), v ∉ p.support →
      ∀ (ha : a ≠ v) (hb : b ≠ v),
        (G.induce {w : V | w ≠ v}).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | a, _, .cons (v := y) hxy q, hv, ha, hb =>
    have hy : y ≠ v := fun h ↦ hv (h ▸ List.mem_cons_of_mem a q.start_mem_support)
    have hq : v ∉ q.support := fun h ↦ hv (List.mem_cons_of_mem a h)
    Walk.cons (show (G.induce {w : V | w ≠ v}).Adj ⟨a, ha⟩ ⟨y, hy⟩ from hxy)
      (induceWalkOfNotMem q hq hy hb)

omit [Fintype V] [DecidableEq V] in
private lemma map_induceWalkOfNotMem {G : SimpleGraph V} {v : V} :
    ∀ {a b : V} (p : G.Walk a b) (hv : v ∉ p.support) (ha : a ≠ v) (hb : b ≠ v),
      (induceWalkOfNotMem p hv ha hb).map ⟨Subtype.val, fun h ↦ h⟩ = p
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons hxy q, _, _, _ =>
    congrArg (Walk.cons hxy) (map_induceWalkOfNotMem q _ _ _)

/-- Deleting a pendant vertex `v` (`G.degree v = 1`) from a finite unicyclic graph leaves a
unicyclic graph. -/
theorem IsUnicyclic.induce_erase_of_degree_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {v : V} (hv : G.degree v = 1) :
    (G.induce {w : V | w ≠ v}).IsUnicyclic := by
  classical
  let P : Set V := {w : V | w ≠ v}
  let G' := G.induce P
  obtain ⟨u, huv, huniq⟩ := (isPendant_iff.mpr hv).existsUnique_adj
  have hne : Nonempty P := ⟨⟨u, huv.ne.symm⟩⟩
  have hConn : G'.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p, hp⟩ := (hG.1 a.1 b.1).exists_isPath
    exact ⟨induceWalkOfNotMem p (notMem_support_of_isPath_of_degree_eq_one hv a.2 b.2 hp) a.2 b.2⟩
  have hcardP : Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun _ ↦ by simp),
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hedge : G'.edgeFinset.card + 1 = G.edgeFinset.card := by
    let emb : P ↪ V := Function.Embedding.subtype _
    have hbij : (G.edgeFinset.erase s(v, u)).card = G'.edgeFinset.card := by
      refine (Finset.card_bij (fun e _ ↦ emb.sym2Map e) ?_ ?_ ?_).symm
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a.1 b.1 := (G'.mem_edgeFinset.mp he)
          refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, G.mem_edgeFinset.mpr hadj⟩
          rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact a.2 ha
          · exact b.2 hb
      · intro _ _ _ _ hEq
        exact emb.sym2Map.injective hEq
      · intro e he
        obtain ⟨hne_e, heG⟩ := Finset.mem_erase.mp he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
          have ha : a ≠ v := by
            rintro rfl
            exact hne_e (by rw [huniq b hadj])
          have hb : b ≠ v := by
            rintro rfl
            exact hne_e (by rw [huniq a hadj.symm, Sym2.eq_swap])
          exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), G'.mem_edgeFinset.mpr hadj, rfl⟩
    rw [← hbij, Finset.card_erase_add_one (G.mem_edgeFinset.mpr huv)]
  have hcardG : G.edgeFinset.card = Fintype.card V := hG.2
  have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(v, u), G.mem_edgeFinset.mpr huv⟩
  rw [isUnicyclic_def]
  refine ⟨hConn, ?_⟩
  change G'.edgeFinset.card = Fintype.card {w : V | w ≠ v}
  omega

/-- Deleting a pendant vertex preserves the girth of a finite unicyclic graph. -/
theorem IsUnicyclic.girth_induce_erase_of_degree_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {v : V} (hv : G.degree v = 1) :
    (hG.induce_erase_of_degree_eq_one hv).girth = hG.girth := by
  classical
  let P : Set V := {w : V | w ≠ v}
  let G' := G.induce P
  let hG' := hG.induce_erase_of_degree_eq_one hv
  obtain ⟨u, c, hc, hceq⟩ := hG.uniqueSimpleCycle.exists_ofWalk_eq
  have hc_notMem : v ∉ c.support := fun hmem ↦ by
    have h2 := two_le_degree_of_mem_cycle_support hc hmem
    omega
  have hu : u ≠ v := fun h ↦ hc_notMem (h ▸ c.start_mem_support)
  let c' : G'.Walk ⟨u, hu⟩ ⟨u, hu⟩ := induceWalkOfNotMem c hc_notMem hu hu
  have hmap : c'.map ⟨Subtype.val, fun h ↦ h⟩ = c := map_induceWalkOfNotMem c hc_notMem hu hu
  have hc'_cyc : c'.IsCycle := by
    have hc_trail := hc.isTrail
    have hc_ne := hc.ne_nil
    have hc_nodup := hc.support_nodup
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · have hnd := hc_trail.edges_nodup
      rw [← hmap, Walk.edges_map] at hnd
      exact hnd.of_map _
    · intro hnil
      apply hc_ne
      rw [← hmap, hnil]
      rfl
    · rw [← hmap, Walk.support_map] at hc_nodup
      have htail : (c'.support.map Subtype.val).tail = c'.support.tail.map Subtype.val := by
        cases c' <;> rfl
      change (c'.support.map Subtype.val).tail.Nodup at hc_nodup
      rw [htail] at hc_nodup
      exact hc_nodup.of_map _
  have hlen : c'.length = c.length := by
    rw [← hmap, Walk.length_map]
  let γ' : SimpleCycle G' := SimpleCycle.ofWalk c' hc'_cyc
  have hγ' : γ' = hG'.uniqueSimpleCycle := hG'.eq_uniqueSimpleCycle γ'
  calc hG'.girth = hG'.uniqueSimpleCycle.length := hG'.girth_def
    _ = γ'.length := by rw [hγ']
    _ = c'.length := SimpleCycle.length_ofWalk c' hc'_cyc
    _ = c.length := hlen
    _ = (SimpleCycle.ofWalk c hc).length := (SimpleCycle.length_ofWalk c hc).symm
    _ = hG.uniqueSimpleCycle.length := by rw [hceq]
    _ = hG.girth := hG.girth_def.symm

/-- Deleting a pendant vertex preserves `uniqueCycleSign` for skew-symmetric matrices. -/
theorem IsUnicyclic.uniqueCycleSign_submatrix_erase_of_degree_eq_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v : V} (hv : G.degree v = 1)
    {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    (hG.induce_erase_of_degree_eq_one hv).uniqueCycleSign
        (S.submatrix (Subtype.val : {w : V | w ≠ v} → V) Subtype.val) =
      hG.uniqueCycleSign S := by
  let P : Set V := {w : V | w ≠ v}
  let G' := G.induce P
  let hG' := hG.induce_erase_of_degree_eq_one hv
  let S' : Matrix P P ℝ := S.submatrix (Subtype.val : P → V) (Subtype.val : P → V)
  have hS' : S'ᵀ = -S' := by
    ext i j
    change S j.1 i.1 = -S i.1 j.1
    exact congrFun (congrFun hS i.1) j.1
  rcases Nat.even_or_odd hG.girth with hev | hodd
  · have hev' : Even hG'.girth := (hG.girth_induce_erase_of_degree_eq_one hv).symm ▸ hev
    let c' := hG'.uniqueCyclePerm
    let hc'_even := hG'.isEvenDicycle_uniqueCyclePerm hev'
    let c : Equiv.Perm V := Equiv.Perm.ofSubtype c'
    have hsupp_c : c.support = c'.support.map (Function.Embedding.subtype _) := by
      ext x
      simp only [c, Equiv.Perm.mem_support, Finset.mem_map, Function.Embedding.coe_subtype,
        Subtype.exists]
      by_cases hx : x ∈ P
      · rw [Equiv.Perm.ofSubtype_apply_of_mem c' hx]
        refine ⟨fun h ↦ ⟨x, hx, fun h' ↦ h (congrArg Subtype.val h'), rfl⟩, ?_⟩
        rintro ⟨y, hy, hne, rfl⟩
        exact fun h ↦ hne (Subtype.ext h)
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem c' hx]
        refine ⟨fun h ↦ absurd rfl h, ?_⟩
        rintro ⟨y, hy, _, rfl⟩
        exact absurd hy hx
    have hc_cyc : c.IsCycle := by
      obtain ⟨x, hx, hsame⟩ := hG'.uniqueCyclePerm_isCycle
      refine ⟨x.1, fun h ↦ hx (Subtype.ext (by
        simpa [c, Equiv.Perm.ofSubtype_apply_of_mem c' x.2] using h)), fun y hy ↦ ?_⟩
      have hyP : y ∈ P := by
        by_contra hnot
        exact hy (by simp [c, Equiv.Perm.ofSubtype_apply_of_not_mem c' hnot])
      have hy' : c' ⟨y, hyP⟩ ≠ ⟨y, hyP⟩ := fun h ↦ hy (by
        simp [c, Equiv.Perm.ofSubtype_apply_of_mem c' hyP, h])
      obtain ⟨k, hk⟩ := hsame hy'
      refine ⟨k, ?_⟩
      have hpow : ∀ (m : ℤ) (z : P), (c ^ m) z.1 = ((c' ^ m) z).1 := by
        intro m z
        have heq : Equiv.Perm.ofSubtype (c' ^ m) = c ^ m := map_zpow Equiv.Perm.ofSubtype c' m
        rw [← heq, Equiv.Perm.ofSubtype_apply_of_mem (c' ^ m) z.2]
      rw [hpow k x, hk]
    have hc_card : #c.support = #c'.support := by rw [hsupp_c, Finset.card_map]
    have hc_adj : ∀ x ∈ c.support, G.Adj x (c x) := fun x hx ↦ by
      rw [hsupp_c, Finset.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hadj : G'.Adj y (c' y) := hG'.adj_uniqueCyclePerm hy
      change G.Adj y.1 (c y.1)
      rw [show c y.1 = (c' y).1 from Equiv.Perm.ofSubtype_apply_of_mem c' y.2]
      exact hadj
    have hc : G.IsEvenDicycle c :=
      ⟨hc_cyc, hc_card ▸ hc'_even.four_le_card_support, hc_card ▸ hc'_even.even_card_support,
        hc_adj⟩
    have hpair : s(c, c⁻¹) = hG.uniqueEvenCyclePair :=
      hG.pair_inv_eq_uniqueEvenCyclePair hc
    have hsign_eq : dicycleSign S c = dicycleSign S' c' := by
      rw [dicycleSign_eq_prod, dicycleSign_eq_prod, hsupp_c, Finset.prod_map]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      simp [c, S', Equiv.Perm.ofSubtype_apply_of_mem c' y.2]
    rw [hG'.uniqueCycleSign_eq_dicycleSign hev' hS', ← hsign_eq,
      ← cycleSign_pair_inv hS hc.even_card_support, hpair, IsUnicyclic.uniqueCycleSign_def]
  · have hodd' : Odd hG'.girth := (hG.girth_induce_erase_of_degree_eq_one hv).symm ▸ hodd
    rw [hG'.uniqueCycleSign_eq_zero_of_odd hodd' hS', hG.uniqueCycleSign_eq_zero_of_odd hodd hS]

/-- Deleting a pendant vertex preserves `IsUnicyclic.IsCycleMinOriented`. -/
theorem IsUnicyclic.IsCycleMinOriented.induce_erase_of_degree_eq_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.IsUnicyclic} {S : Matrix V V ℝ}
    (hmin : hG.IsCycleMinOriented S) {v : V} (hv : G.degree v = 1) :
    (hG.induce_erase_of_degree_eq_one hv).IsCycleMinOriented
      (S.submatrix (Subtype.val : {w : V | w ≠ v} → V) Subtype.val) := by
  refine ⟨hmin.isSkewAdjMatrix.induce {w : V | w ≠ v}, fun hev ↦ ?_⟩
  rw [hG.uniqueCycleSign_submatrix_erase_of_degree_eq_one hv hmin.isSkewAdjMatrix.transpose_eq_neg]
  exact hmin.uniqueCycleSign_eq ((hG.girth_induce_erase_of_degree_eq_one hv) ▸ hev)

/-- Deleting a pendant vertex preserves `IsUnicyclic.IsCycleMaxOriented`. -/
theorem IsUnicyclic.IsCycleMaxOriented.induce_erase_of_degree_eq_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.IsUnicyclic} {S : Matrix V V ℝ}
    (hmax : hG.IsCycleMaxOriented S) {v : V} (hv : G.degree v = 1) :
    (hG.induce_erase_of_degree_eq_one hv).IsCycleMaxOriented
      (S.submatrix (Subtype.val : {w : V | w ≠ v} → V) Subtype.val) := by
  refine ⟨hmax.isSkewAdjMatrix.induce {w : V | w ≠ v}, fun hev ↦ ?_⟩
  rw [hG.uniqueCycleSign_submatrix_erase_of_degree_eq_one hv hmax.isSkewAdjMatrix.transpose_eq_neg]
  exact hmax.uniqueCycleSign_eq ((hG.girth_induce_erase_of_degree_eq_one hv) ▸ hev)

end PendantStability

/-! ### 5. Concrete Witnesses and Sharpness -/

section Witnesses

/-- `cycleGraph 4` is unicyclic. -/
theorem isUnicyclic_cycleGraph_four : (cycleGraph 4).IsUnicyclic := by
  rw [isUnicyclic_def]
  refine ⟨connected_cycleGraph_add_one (n := 3), ?_⟩
  have h : (cycleGraph 4).edgeFinset.card = 4 := by decide
  simpa using h

/-- `cycleGraph 4` has girth `4`. -/
theorem girth_cycleGraph_four : isUnicyclic_cycleGraph_four.girth = 4 := by
  have hle : isUnicyclic_cycleGraph_four.girth ≤ 4 :=
    isUnicyclic_cycleGraph_four.girth_le_card.trans (by simp)
  have h3 : 3 ≤ isUnicyclic_cycleGraph_four.girth := isUnicyclic_cycleGraph_four.three_le_girth
  have hbip : (cycleGraph 4).IsBipartite :=
    ⟨⟨fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩,
      fun {i j} hij ↦ by revert hij; fin_cases i <;> fin_cases j <;> decide⟩⟩
  have hev : Even isUnicyclic_cycleGraph_four.girth :=
    isUnicyclic_cycleGraph_four.even_girth_iff_isBipartite.mpr hbip
  rcases hev with ⟨m, hm⟩
  omega

/-- `skewAdjMatrixCycleGraphFourNeg` is min-cycle-oriented (`C_4^-`). -/
theorem isCycleMinOriented_cycleGraph_four_neg :
    isUnicyclic_cycleGraph_four.IsCycleMinOriented skewAdjMatrixCycleGraphFourNeg := by
  refine ⟨isSkewAdjMatrix_cycleGraph_four_neg, fun _ ↦ ?_⟩
  have hc : (cycleGraph 4).IsEvenDicycle (finRotate 4) := isEvenDicycle_finRotate_four
  have hpair := isUnicyclic_cycleGraph_four.pair_inv_eq_uniqueEvenCyclePair hc
  rw [IsUnicyclic.uniqueCycleSign_def, ← hpair,
    cycleSign_pair_inv isSkewAdjMatrix_cycleGraph_four_neg.transpose_eq_neg hc.even_card_support,
    dicycleSign_eq_prod, support_finRotate, Fin.prod_univ_four]
  have h01 : skewAdjMatrixCycleGraphFourNeg 0 1 = 1 := rfl
  have h12 : skewAdjMatrixCycleGraphFourNeg 1 2 = 1 := rfl
  have h23 : skewAdjMatrixCycleGraphFourNeg 2 3 = 1 := rfl
  have h30 : skewAdjMatrixCycleGraphFourNeg 3 0 = 1 := rfl
  change skewAdjMatrixCycleGraphFourNeg 0 1 * skewAdjMatrixCycleGraphFourNeg 1 2 *
      skewAdjMatrixCycleGraphFourNeg 2 3 * skewAdjMatrixCycleGraphFourNeg 3 0 = 1
  rw [h01, h12, h23, h30]
  norm_num

/-- `skewAdjMatrixCycleGraphFourPos` is max-cycle-oriented (`C_4^+`). -/
theorem isCycleMaxOriented_cycleGraph_four_pos :
    isUnicyclic_cycleGraph_four.IsCycleMaxOriented skewAdjMatrixCycleGraphFourPos := by
  refine ⟨isSkewAdjMatrix_cycleGraph_four_pos, fun _ ↦ ?_⟩
  have hc : (cycleGraph 4).IsEvenDicycle (finRotate 4) := isEvenDicycle_finRotate_four
  have hpair := isUnicyclic_cycleGraph_four.pair_inv_eq_uniqueEvenCyclePair hc
  rw [IsUnicyclic.uniqueCycleSign_def, ← hpair,
    cycleSign_pair_inv isSkewAdjMatrix_cycleGraph_four_pos.transpose_eq_neg hc.even_card_support,
    dicycleSign_eq_prod, support_finRotate, Fin.prod_univ_four]
  have h01 : skewAdjMatrixCycleGraphFourPos 0 1 = 1 := rfl
  have h12 : skewAdjMatrixCycleGraphFourPos 1 2 = 1 := rfl
  have h23 : skewAdjMatrixCycleGraphFourPos 2 3 = 1 := rfl
  have h30 : skewAdjMatrixCycleGraphFourPos 3 0 = -1 := rfl
  change skewAdjMatrixCycleGraphFourPos 0 1 * skewAdjMatrixCycleGraphFourPos 1 2 *
      skewAdjMatrixCycleGraphFourPos 2 3 * skewAdjMatrixCycleGraphFourPos 3 0 = -1
  rw [h01, h12, h23, h30]
  norm_num

/-- Sharpness witness for `switchingEquiv_or_neg`: on `C₄` (even girth), `-S` is
switching-equivalent to `S` (`(-S).SwitchingEquiv S`), so negation does not flip the switching
class of `C_4^-` to `C_4^+`. -/
theorem switchingEquiv_neg_self_cycleGraph_four_pos :
    skewAdjMatrixCycleGraphFourPos.SwitchingEquiv (-skewAdjMatrixCycleGraphFourPos) := by
  have hmax : isUnicyclic_cycleGraph_four.IsCycleMaxOriented (-skewAdjMatrixCycleGraphFourPos) := by
    refine ⟨isSkewAdjMatrix_cycleGraph_four_pos.neg, fun hev ↦ ?_⟩
    have hsig :
        isUnicyclic_cycleGraph_four.uniqueCycleSign (-skewAdjMatrixCycleGraphFourPos) =
          isUnicyclic_cycleGraph_four.uniqueCycleSign skewAdjMatrixCycleGraphFourPos := by
      rw [isUnicyclic_cycleGraph_four.uniqueCycleSign_eq_dicycleSign hev
          isSkewAdjMatrix_cycleGraph_four_pos.neg.transpose_eq_neg,
        isUnicyclic_cycleGraph_four.uniqueCycleSign_eq_dicycleSign hev
          isSkewAdjMatrix_cycleGraph_four_pos.transpose_eq_neg,
        dicycleSign_eq_prod, dicycleSign_eq_prod]
      simp_rw [Matrix.neg_apply]
      rw [Finset.prod_neg, isUnicyclic_cycleGraph_four.card_support_uniqueCyclePerm,
        girth_cycleGraph_four]
      norm_num
    rw [hsig]
    exact isCycleMaxOriented_cycleGraph_four_pos.uniqueCycleSign_eq hev
  exact isUnicyclic_cycleGraph_four.switchingEquiv_of_isCycleMaxOriented
    (by rw [girth_cycleGraph_four]; decide) isCycleMaxOriented_cycleGraph_four_pos hmax

/-- Even-girth sharpness counterexample for `IsUnicyclic.switchingEquiv_or_neg`: on `C₄`,
`C_4^-` is neither switching-equivalent to `C_4^+` nor to `-C_4^+`. -/
theorem not_switchingEquiv_cycleGraph_four_neg_neg_pos :
    ¬ skewAdjMatrixCycleGraphFourNeg.SwitchingEquiv skewAdjMatrixCycleGraphFourPos ∧
      ¬ skewAdjMatrixCycleGraphFourNeg.SwitchingEquiv (-skewAdjMatrixCycleGraphFourPos) :=
  ⟨not_switchingEquiv_cycleGraph_four, fun h ↦
    not_switchingEquiv_cycleGraph_four
      (h.trans switchingEquiv_neg_self_cycleGraph_four_pos.symm)⟩

/-- Positive odd-girth witness on `K₃`: every two skew adjacency matrices of `completeGraph (Fin 3)`
are switching-equivalent up to negation. -/
theorem switchingEquiv_or_neg_completeGraph_fin_three
    {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hS₁ : (completeGraph (Fin 3)).IsSkewAdjMatrix S₁)
    (hS₂ : (completeGraph (Fin 3)).IsSkewAdjMatrix S₂) :
    S₁.SwitchingEquiv S₂ ∨ S₁.SwitchingEquiv (-S₂) := by
  have hodd : Odd isUnicyclic_completeGraph_fin_three.girth :=
    isUnicyclic_completeGraph_fin_three.odd_girth_iff_isOddCycleGraph.mpr
      isOddCycleGraph_top_fin_three
  exact isUnicyclic_completeGraph_fin_three.switchingEquiv_or_neg hodd hS₁ hS₂

end Witnesses

end SimpleGraph
