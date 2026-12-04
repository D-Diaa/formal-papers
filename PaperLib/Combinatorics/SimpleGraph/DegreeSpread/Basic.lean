/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.Finset.Max

/-!
# Degree Spread and Repetition Number of Finite Simple Graphs

Theory (under standard Lean axioms) of the degree spread of vertex subsets, degree-window counts,
the $k$-degree spread number $\mathrm{sp}(G, k)$, and the repetition number
$\mathrm{rep}(G) = \mathrm{sp}(G, 0)$ on finite simple graphs `G : SimpleGraph V`
(`[Fintype V] [DecidableRel G.Adj]`):

1. **Vertex-set degree spread**: `SimpleGraph.vertexSetSpread`
   ($\max_{v \in B} \deg_G(v) - \min_{v \in B} \deg_G(v)$ for nonempty $B$, and $0$ for
   $B = \emptyset$), interval and pairwise characterizations (`vertexSetSpread_le_iff`,
   `vertexSetSpread_le_iff_forall`), monotonicity (`vertexSetSpread_mono`), and complement
   invariance (`vertexSetSpread_compl`).
2. **Degree-window counts**: `SimpleGraph.degreeWindowCount`
   ($\sum_{j = p}^{p + k} n_j(G)$), filtered-cardinality identity
   (`degreeWindowCount_eq_card_filter`), monotonicity, vertex-count upper bound, vanishing above
   $|V|$, and isomorphism invariance (`Iso.degreeWindowCount_eq`).
3. **Graph degree spread number**: `SimpleGraph.degreeSpreadNum`
   ($\mathrm{sp}(G, k) = \max \{|B| : B \subseteq V,\, \mathrm{spread}_G(B) \le k\}$), maximizer
   existence, the fundamental window characterization
   (`degreeSpreadNum_eq_sup_degreeWindowCount`, `exists_degreeWindowCount_eq_degreeSpreadNum`,
   `degreeSpreadNum_le_iff_forall_degreeWindowCount`), monotonicity, complement and isomorphism
   invariance, dependence only on the degree multiplicity sequence
   (`degreeSpreadNum_eq_of_degreeCount_eq`), and evaluations on `⊥` and `⊤`.
4. **Repetition number and pigeonhole bounds**: `SimpleGraph.repetitionNumber`
   ($\mathrm{rep}(G) = \mathrm{sp}(G, 0) = \max_r n_r(G)$), upper bound
   $\mathrm{sp}(G, k) \le (k + 1) \mathrm{rep}(G)$ (`degreeSpreadNum_le_mul_repetitionNumber`),
   window-cover pigeonhole lower bounds (`card_le_window_cover_mul_degreeSpreadNum`,
   `card_le_natCeil_div_mul_degreeSpreadNum`), the classical pigeonhole theorem
   `two_le_repetitionNumber` ($|V| \ge 2 \implies \mathrm{rep}(G) \ge 2$), and concrete evaluations
   on `⊤ : SimpleGraph (Fin 4)`, `pathGraph 4`, and `completeBipartiteGraph (Fin 1) (Fin 3)`.

## Main declarations

- `SimpleGraph.vertexSetSpread`, `SimpleGraph.vertexSetSpread_def`,
  `SimpleGraph.vertexSetSpread_empty`, `SimpleGraph.vertexSetSpread_singleton`,
  `SimpleGraph.vertexSetSpread_of_nonempty`, `SimpleGraph.vertexSetSpread_le_iff`,
  `SimpleGraph.vertexSetSpread_le_iff_forall`, `SimpleGraph.vertexSetSpread_mono`,
  `SimpleGraph.vertexSetSpread_compl`.
- `SimpleGraph.degreeWindowCount`, `SimpleGraph.degreeWindowCount_def`,
  `SimpleGraph.degreeWindowCount_eq_card_filter`, `SimpleGraph.degreeWindowCount_zero_right`,
  `SimpleGraph.degreeWindowCount_mono`, `SimpleGraph.degreeWindowCount_le_card`,
  `SimpleGraph.degreeWindowCount_eq_zero_of_card_le`, `SimpleGraph.Iso.degreeWindowCount_eq`.
- `SimpleGraph.degreeSpreadNum`, `SimpleGraph.degreeSpreadNum_def`,
  `SimpleGraph.card_le_degreeSpreadNum`, `SimpleGraph.exists_finset_card_eq_degreeSpreadNum`,
  `SimpleGraph.degreeSpreadNum_le_iff`, `SimpleGraph.degreeWindowCount_le_degreeSpreadNum`,
  `SimpleGraph.degreeSpreadNum_eq_sup_degreeWindowCount`,
  `SimpleGraph.exists_degreeWindowCount_eq_degreeSpreadNum`,
  `SimpleGraph.degreeSpreadNum_le_iff_forall_degreeWindowCount`,
  `SimpleGraph.degreeSpreadNum_mono`, `SimpleGraph.degreeSpreadNum_le_card`,
  `SimpleGraph.degreeSpreadNum_eq_card_of_maxDegree_sub_minDegree_le`,
  `SimpleGraph.degreeSpreadNum_compl`, `SimpleGraph.Iso.degreeSpreadNum_eq`,
  `SimpleGraph.degreeSpreadNum_eq_of_degreeCount_eq`, `SimpleGraph.degreeSpreadNum_bot`,
  `SimpleGraph.degreeSpreadNum_top`.
- `SimpleGraph.repetitionNumber`, `SimpleGraph.repetitionNumber_def`,
  `SimpleGraph.repetitionNumber_eq_degreeSpreadNum_zero`,
  `SimpleGraph.repetitionNumber_eq_sup_degreeCount`,
  `SimpleGraph.degreeCount_le_repetitionNumber`, `SimpleGraph.Iso.repetitionNumber_eq`,
  `SimpleGraph.repetitionNumber_compl`, `SimpleGraph.degreeSpreadNum_le_mul_repetitionNumber`,
  `SimpleGraph.card_le_window_cover_mul_degreeSpreadNum`,
  `SimpleGraph.card_le_natCeil_div_mul_degreeSpreadNum`, `SimpleGraph.two_le_repetitionNumber`.
- `SimpleGraph.degreeSpreadNum_top_fin_four`, `SimpleGraph.repetitionNumber_pathGraph_four`,
  `SimpleGraph.degreeSpreadNum_one_pathGraph_four`,
  `SimpleGraph.degreeSpreadNum_one_completeBipartiteGraph_one_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Vertex-Set Degree Spread -/

section VertexSetSpread

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **degree spread** of a vertex subset `B`, equal to the difference between the maximum
and minimum degrees of vertices in `B`, and `0` when `B` is empty. -/
def vertexSetSpread (B : Finset V) : ℕ :=
  if hB : B.Nonempty then B.sup' hB (fun v ↦ G.degree v) - B.inf' hB (fun v ↦ G.degree v) else 0

/-- Definitional unfolding of `SimpleGraph.vertexSetSpread`. -/
theorem vertexSetSpread_def (B : Finset V) :
    G.vertexSetSpread B =
      if hB : B.Nonempty then
        B.sup' hB (fun v ↦ G.degree v) - B.inf' hB (fun v ↦ G.degree v)
      else 0 := by rfl

/-- The empty vertex set has degree spread `0`. -/
@[simp]
theorem vertexSetSpread_empty : G.vertexSetSpread ∅ = 0 := by
  simp [vertexSetSpread_def]

/-- A singleton vertex set has degree spread `0`. -/
@[simp]
theorem vertexSetSpread_singleton (v : V) : G.vertexSetSpread {v} = 0 := by
  simp [vertexSetSpread_def]

/-- On a nonempty vertex set `B`, the degree spread is `sup' - inf'` of `G.degree`. -/
theorem vertexSetSpread_of_nonempty {B : Finset V} (hB : B.Nonempty) :
    G.vertexSetSpread B = B.sup' hB (fun v ↦ G.degree v) - B.inf' hB (fun v ↦ G.degree v) := by
  simp [vertexSetSpread_def, hB]

/-- A vertex set `B` has degree spread at most `k` if and only if all degrees in `B` lie in some
closed interval `[p, p + k]`. -/
theorem vertexSetSpread_le_iff {B : Finset V} {k : ℕ} :
    G.vertexSetSpread B ≤ k ↔
      ∃ p : ℕ, ∀ v ∈ B, p ≤ G.degree v ∧ G.degree v ≤ p + k := by
  by_cases hB : B.Nonempty
  · rw [vertexSetSpread_of_nonempty G hB]
    constructor
    · intro h
      refine ⟨B.inf' hB (fun v ↦ G.degree v), fun v hv ↦ ⟨Finset.inf'_le _ hv, ?_⟩⟩
      have hle : G.degree v ≤ B.sup' hB (fun w ↦ G.degree w) :=
        Finset.le_sup' (f := fun w ↦ G.degree w) hv
      omega
    · rintro ⟨p, hp⟩
      have hinf : p ≤ B.inf' hB (fun v ↦ G.degree v) :=
        Finset.le_inf' hB _ fun v hv ↦ (hp v hv).1
      have hsup : B.sup' hB (fun v ↦ G.degree v) ≤ p + k :=
        Finset.sup'_le hB _ fun v hv ↦ (hp v hv).2
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, vertexSetSpread_empty]
    simp

/-- A vertex set `B` has degree spread at most `k` if and only if any two vertices in `B` have
degrees differing by at most `k`. -/
theorem vertexSetSpread_le_iff_forall {B : Finset V} {k : ℕ} :
    G.vertexSetSpread B ≤ k ↔ ∀ u ∈ B, ∀ v ∈ B, G.degree u ≤ G.degree v + k := by
  by_cases hB : B.Nonempty
  · rw [vertexSetSpread_of_nonempty G hB]
    constructor
    · intro h u hu v hv
      have hmin : B.inf' hB (fun w ↦ G.degree w) ≤ G.degree v := Finset.inf'_le _ hv
      have hmax : G.degree u ≤ B.sup' hB (fun w ↦ G.degree w) :=
        Finset.le_sup' (f := fun w ↦ G.degree w) hu
      omega
    · intro h
      obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup' hB (fun w ↦ G.degree w)
      obtain ⟨v, hv, hinf⟩ := Finset.exists_mem_eq_inf' hB (fun w ↦ G.degree w)
      have huv := h u hu v hv
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, vertexSetSpread_empty]
    simp

/-- Degree spread is monotone under inclusion of vertex subsets. -/
theorem vertexSetSpread_mono {B₁ B₂ : Finset V} (h : B₁ ⊆ B₂) :
    G.vertexSetSpread B₁ ≤ G.vertexSetSpread B₂ := by
  rw [vertexSetSpread_le_iff_forall]
  intro u hu v hv
  exact (G.vertexSetSpread_le_iff_forall.mp le_rfl) u (h hu) v (h hv)

private theorem vertexSetSpread_compl_le_iff [DecidableRel Gᶜ.Adj] (B : Finset V) (k : ℕ) :
    Gᶜ.vertexSetSpread B ≤ k ↔ G.vertexSetSpread B ≤ k := by
  rw [vertexSetSpread_le_iff_forall, vertexSetSpread_le_iff_forall]
  constructor
  · intro h u hu v hv
    have hvu := h v hv u hu
    rw [G.degree_compl, G.degree_compl] at hvu
    have hdu : G.degree u < Fintype.card V := G.degree_lt_card_verts u
    have hdv : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    omega
  · intro h u hu v hv
    have hvu := h v hv u hu
    rw [G.degree_compl, G.degree_compl]
    have hdu : G.degree u < Fintype.card V := G.degree_lt_card_verts u
    have hdv : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    omega

/-- Passing to the complement graph preserves the degree spread of every vertex subset. -/
theorem vertexSetSpread_compl [DecidableRel Gᶜ.Adj] (B : Finset V) :
    Gᶜ.vertexSetSpread B = G.vertexSetSpread B := by
  apply le_antisymm
  · exact (G.vertexSetSpread_compl_le_iff B (G.vertexSetSpread B)).mpr le_rfl
  · exact (G.vertexSetSpread_compl_le_iff B (Gᶜ.vertexSetSpread B)).mp le_rfl

end VertexSetSpread

/-! ### 2. Degree-Window Counts -/

section DegreeWindowCount

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **degree-window count** $\sum_{j = p}^{p + k} n_j(G)$, equal to the number of vertices
whose degree lies in the closed interval $[p, p + k]$. -/
def degreeWindowCount (p k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc p (p + k), G.degreeCount j

/-- Definitional unfolding of `SimpleGraph.degreeWindowCount`. -/
theorem degreeWindowCount_def (p k : ℕ) :
    G.degreeWindowCount p k = ∑ j ∈ Finset.Icc p (p + k), G.degreeCount j := by rfl

/-- The degree-window count equals the cardinality of the vertex set with degrees in
`[p, p + k]`. -/
theorem degreeWindowCount_eq_card_filter (p k : ℕ) :
    G.degreeWindowCount p k =
      (Finset.univ.filter fun v ↦ p ≤ G.degree v ∧ G.degree v ≤ p + k).card := by
  classical
  rw [degreeWindowCount_def]
  have hpart :
      (Finset.univ.filter fun v ↦ p ≤ G.degree v ∧ G.degree v ≤ p + k) =
        (Finset.Icc p (p + k)).biUnion (fun j ↦ Finset.univ.filter fun v ↦ G.degree v = j) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨G.degree v, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j _ ↦ (G.degreeCount_def j).symm
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (hvi.symm.trans hvj)

/-- A window of width `0` counts vertices of exact degree `p`. -/
@[simp]
theorem degreeWindowCount_zero_right (p : ℕ) :
    G.degreeWindowCount p 0 = G.degreeCount p := by
  simp [degreeWindowCount_def]

/-- Increasing the window width cannot decrease the degree-window count. -/
theorem degreeWindowCount_mono {p k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    G.degreeWindowCount p k₁ ≤ G.degreeWindowCount p k₂ := by
  rw [degreeWindowCount_def, degreeWindowCount_def]
  refine Finset.sum_le_sum_of_subset ?_
  intro j hj
  simp only [Finset.mem_Icc] at hj ⊢
  omega

/-- Every degree-window count is bounded above by the number of vertices. -/
theorem degreeWindowCount_le_card (p k : ℕ) :
    G.degreeWindowCount p k ≤ Fintype.card V := by
  rw [degreeWindowCount_eq_card_filter]
  exact Finset.card_le_univ _

/-- Any degree window starting at or above `Fintype.card V` contains no vertices. -/
theorem degreeWindowCount_eq_zero_of_card_le {p k : ℕ} (hp : Fintype.card V ≤ p) :
    G.degreeWindowCount p k = 0 := by
  rw [degreeWindowCount_def]
  refine Finset.sum_eq_zero fun j hj ↦ G.degreeCount_eq_zero_of_card_le ?_
  simp only [Finset.mem_Icc] at hj
  omega

end DegreeWindowCount

section DegreeWindowCountIso

variable {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Graph isomorphisms preserve all degree-window counts. -/
theorem Iso.degreeWindowCount_eq (e : G₁ ≃g G₂) (p k : ℕ) :
    G₁.degreeWindowCount p k = G₂.degreeWindowCount p k := by
  simp only [degreeWindowCount_def]
  exact Finset.sum_congr rfl fun j _ ↦ e.degreeCount_eq j

end DegreeWindowCountIso

/-! ### 3. Graph Degree Spread Number -/

section DegreeSpreadNum

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **$k$-degree spread number** $\mathrm{sp}(G, k)$: the maximum cardinality of a vertex
subset whose degrees span an interval of length at most `k`. -/
def degreeSpreadNum (k : ℕ) : ℕ :=
  (Finset.univ.powerset.filter fun B : Finset V ↦ G.vertexSetSpread B ≤ k).sup Finset.card

/-- Definitional unfolding of `SimpleGraph.degreeSpreadNum`. -/
theorem degreeSpreadNum_def (k : ℕ) :
    G.degreeSpreadNum k =
      (Finset.univ.powerset.filter fun B : Finset V ↦ G.vertexSetSpread B ≤ k).sup Finset.card :=
  by rfl

/-- Every vertex subset of degree spread at most `k` has cardinality at most
`G.degreeSpreadNum k`. -/
theorem card_le_degreeSpreadNum {B : Finset V} {k : ℕ} (hB : G.vertexSetSpread B ≤ k) :
    B.card ≤ G.degreeSpreadNum k := by
  rw [degreeSpreadNum_def]
  exact Finset.le_sup (f := Finset.card) (by simp [hB])

/-- There exists a vertex subset of degree spread at most `k` attaining `G.degreeSpreadNum k`. -/
theorem exists_finset_card_eq_degreeSpreadNum (k : ℕ) :
    ∃ B : Finset V, G.vertexSetSpread B ≤ k ∧ B.card = G.degreeSpreadNum k := by
  let S := Finset.univ.powerset.filter fun B : Finset V ↦ G.vertexSetSpread B ≤ k
  have hS : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_mem_eq_sup' hS Finset.card
  refine ⟨B, (Finset.mem_filter.mp hBmem).2, ?_⟩
  rw [degreeSpreadNum_def]
  change B.card = S.sup Finset.card
  rw [← Finset.sup'_eq_sup hS]
  exact hBmax.symm

/-- Universal characterization of upper bounds on `G.degreeSpreadNum k`. -/
theorem degreeSpreadNum_le_iff {k m : ℕ} :
    G.degreeSpreadNum k ≤ m ↔ ∀ B : Finset V, G.vertexSetSpread B ≤ k → B.card ≤ m := by
  simp [degreeSpreadNum_def, Finset.sup_le_iff]

/-- Every degree-window count of width `k` is a lower bound on `G.degreeSpreadNum k`. -/
theorem degreeWindowCount_le_degreeSpreadNum (p k : ℕ) :
    G.degreeWindowCount p k ≤ G.degreeSpreadNum k := by
  rw [degreeWindowCount_eq_card_filter]
  refine G.card_le_degreeSpreadNum ?_
  rw [vertexSetSpread_le_iff]
  exact ⟨p, fun v hv ↦ (Finset.mem_filter.mp hv).2⟩

/-- Fundamental window characterization: `G.degreeSpreadNum k` equals the maximum of
`G.degreeWindowCount p k` over `p ∈ {0, ..., |V|}`. -/
theorem degreeSpreadNum_eq_sup_degreeWindowCount (k : ℕ) :
    G.degreeSpreadNum k =
      (Finset.range (Fintype.card V + 1)).sup fun p ↦ G.degreeWindowCount p k := by
  apply le_antisymm
  · rw [degreeSpreadNum_le_iff]
    intro B hB
    by_cases hBne : B.Nonempty
    · obtain ⟨v₀, hv₀, hinf⟩ := Finset.exists_mem_eq_inf' hBne (fun v ↦ G.degree v)
      have hp_lt : G.degree v₀ < Fintype.card V + 1 :=
        Nat.lt_succ_of_lt (G.degree_lt_card_verts v₀)
      have hsub :
          B ⊆ Finset.univ.filter fun v ↦
            G.degree v₀ ≤ G.degree v ∧ G.degree v ≤ G.degree v₀ + k := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmin : G.degree v₀ ≤ G.degree v := by
          rw [← hinf]; exact Finset.inf'_le (fun w ↦ G.degree w) hv
        have hpair := (G.vertexSetSpread_le_iff_forall.mp hB) v hv v₀ hv₀
        exact ⟨hmin, hpair⟩
      calc
        B.card ≤ (Finset.univ.filter fun v ↦
            G.degree v₀ ≤ G.degree v ∧ G.degree v ≤ G.degree v₀ + k).card :=
          Finset.card_le_card hsub
        _ = G.degreeWindowCount (G.degree v₀) k := (G.degreeWindowCount_eq_card_filter _ _).symm
        _ ≤ (Finset.range (Fintype.card V + 1)).sup fun p ↦ G.degreeWindowCount p k :=
          Finset.le_sup (f := fun p ↦ G.degreeWindowCount p k) (Finset.mem_range.mpr hp_lt)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBne, Finset.card_empty]
      exact Nat.zero_le _
  · exact Finset.sup_le fun p _ ↦ G.degreeWindowCount_le_degreeSpreadNum p k

/-- There exists a window starting point `p` whose degree-window count attains
`G.degreeSpreadNum k`. -/
theorem exists_degreeWindowCount_eq_degreeSpreadNum (k : ℕ) :
    ∃ p : ℕ, G.degreeWindowCount p k = G.degreeSpreadNum k := by
  have hne : (Finset.range (Fintype.card V + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨p, _, hpmax⟩ :=
    Finset.exists_mem_eq_sup' hne (fun p ↦ G.degreeWindowCount p k)
  refine ⟨p, ?_⟩
  rw [degreeSpreadNum_eq_sup_degreeWindowCount, ← Finset.sup'_eq_sup hne]
  exact hpmax.symm

/-- `G.degreeSpreadNum k ≤ m` if and only if every degree-window count of width `k` is at most
`m`. -/
theorem degreeSpreadNum_le_iff_forall_degreeWindowCount {k m : ℕ} :
    G.degreeSpreadNum k ≤ m ↔ ∀ p : ℕ, G.degreeWindowCount p k ≤ m := by
  constructor
  · intro h p
    exact (G.degreeWindowCount_le_degreeSpreadNum p k).trans h
  · intro h
    rw [degreeSpreadNum_eq_sup_degreeWindowCount]
    exact Finset.sup_le fun p _ ↦ h p

/-- The degree spread number is monotone in the spread parameter `k`. -/
theorem degreeSpreadNum_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    G.degreeSpreadNum k₁ ≤ G.degreeSpreadNum k₂ := by
  rw [degreeSpreadNum_le_iff]
  intro B hB
  exact G.card_le_degreeSpreadNum (hB.trans h)

/-- The degree spread number is bounded above by the total number of vertices. -/
theorem degreeSpreadNum_le_card (k : ℕ) : G.degreeSpreadNum k ≤ Fintype.card V := by
  rw [degreeSpreadNum_le_iff]
  intro B _
  exact Finset.card_le_univ B

/-- When `G.maxDegree - G.minDegree ≤ k`, all vertices fit in a single spread-`k` subset. -/
theorem degreeSpreadNum_eq_card_of_maxDegree_sub_minDegree_le {k : ℕ}
    (h : G.maxDegree - G.minDegree ≤ k) :
    G.degreeSpreadNum k = Fintype.card V := by
  apply le_antisymm (G.degreeSpreadNum_le_card k)
  have huniv : G.vertexSetSpread Finset.univ ≤ k := by
    rw [vertexSetSpread_le_iff_forall]
    intro u _ v _
    have hu : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
    have hv : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    omega
  simpa using G.card_le_degreeSpreadNum huniv

/-- Passing to the complement graph preserves the $k$-degree spread number. -/
theorem degreeSpreadNum_compl [DecidableRel Gᶜ.Adj] (k : ℕ) :
    Gᶜ.degreeSpreadNum k = G.degreeSpreadNum k := by
  simp only [degreeSpreadNum_def, G.vertexSetSpread_compl]

/-- In the edgeless graph `⊥`, all vertices have degree `0`, so every spread number equals
`Fintype.card V`. -/
theorem degreeSpreadNum_bot (k : ℕ) :
    (⊥ : SimpleGraph V).degreeSpreadNum k = Fintype.card V := by
  apply le_antisymm ((⊥ : SimpleGraph V).degreeSpreadNum_le_card k)
  have huniv : (⊥ : SimpleGraph V).vertexSetSpread Finset.univ ≤ k := by
    rw [vertexSetSpread_le_iff_forall]
    intro u _ v _
    simp
  simpa using (⊥ : SimpleGraph V).card_le_degreeSpreadNum huniv

/-- In the complete graph `⊤`, all vertices have equal degree, so every spread number equals
`Fintype.card V`. -/
theorem degreeSpreadNum_top [DecidableEq V] (k : ℕ) :
    (⊤ : SimpleGraph V).degreeSpreadNum k = Fintype.card V := by
  apply le_antisymm ((⊤ : SimpleGraph V).degreeSpreadNum_le_card k)
  have huniv : (⊤ : SimpleGraph V).vertexSetSpread Finset.univ ≤ k := by
    rw [vertexSetSpread_le_iff_forall]
    intro u _ v _
    simp
  simpa using (⊤ : SimpleGraph V).card_le_degreeSpreadNum huniv

end DegreeSpreadNum

section DegreeSpreadNumIso

variable {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Two graphs with identical degree multiplicity counts have identical degree spread numbers. -/
theorem degreeSpreadNum_eq_of_degreeCount_eq
    (h : ∀ r : ℕ, G₁.degreeCount r = G₂.degreeCount r) (k : ℕ) :
    G₁.degreeSpreadNum k = G₂.degreeSpreadNum k := by
  have hwin : ∀ p : ℕ, G₁.degreeWindowCount p k = G₂.degreeWindowCount p k := fun p ↦ by
    simp only [degreeWindowCount_def]
    exact Finset.sum_congr rfl fun j _ ↦ h j
  apply le_antisymm
  · rw [degreeSpreadNum_le_iff_forall_degreeWindowCount]
    intro p
    rw [hwin p]
    exact G₂.degreeWindowCount_le_degreeSpreadNum p k
  · rw [degreeSpreadNum_le_iff_forall_degreeWindowCount]
    intro p
    rw [← hwin p]
    exact G₁.degreeWindowCount_le_degreeSpreadNum p k

/-- Graph isomorphisms preserve all degree spread numbers. -/
theorem Iso.degreeSpreadNum_eq (e : G₁ ≃g G₂) (k : ℕ) :
    G₁.degreeSpreadNum k = G₂.degreeSpreadNum k :=
  degreeSpreadNum_eq_of_degreeCount_eq (fun r ↦ e.degreeCount_eq r) k

end DegreeSpreadNumIso

/-! ### 4. Repetition Number and Pigeonhole Bounds -/

section RepetitionNumber

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **repetition number** $\mathrm{rep}(G) = \mathrm{sp}(G, 0)$: the maximum multiplicity of
a vertex degree in `G`. -/
def repetitionNumber : ℕ := G.degreeSpreadNum 0

/-- Definitional unfolding of `SimpleGraph.repetitionNumber`. -/
theorem repetitionNumber_def : G.repetitionNumber = G.degreeSpreadNum 0 := by rfl

/-- The repetition number is the `k = 0` specialization of `degreeSpreadNum`. -/
theorem repetitionNumber_eq_degreeSpreadNum_zero :
    G.repetitionNumber = G.degreeSpreadNum 0 := by rfl

/-- The repetition number equals the maximum degree count over `{0, ..., |V|}`. -/
theorem repetitionNumber_eq_sup_degreeCount :
    G.repetitionNumber = (Finset.range (Fintype.card V + 1)).sup G.degreeCount := by
  rw [repetitionNumber_def, degreeSpreadNum_eq_sup_degreeWindowCount]
  simp

/-- Every degree count is bounded above by the repetition number. -/
theorem degreeCount_le_repetitionNumber (r : ℕ) :
    G.degreeCount r ≤ G.repetitionNumber := by
  rw [repetitionNumber_def, ← degreeWindowCount_zero_right]
  exact G.degreeWindowCount_le_degreeSpreadNum r 0

/-- Passing to the complement graph preserves the repetition number. -/
theorem repetitionNumber_compl [DecidableRel Gᶜ.Adj] :
    Gᶜ.repetitionNumber = G.repetitionNumber :=
  G.degreeSpreadNum_compl 0

/-- Every spread-`k` window sums `k + 1` consecutive degree counts, yielding
$\mathrm{sp}(G, k) \le (k + 1) \mathrm{rep}(G)$. -/
theorem degreeSpreadNum_le_mul_repetitionNumber (k : ℕ) :
    G.degreeSpreadNum k ≤ (k + 1) * G.repetitionNumber := by
  rw [degreeSpreadNum_le_iff_forall_degreeWindowCount]
  intro p
  calc
    G.degreeWindowCount p k = ∑ j ∈ Finset.Icc p (p + k), G.degreeCount j :=
      G.degreeWindowCount_def p k
    _ ≤ ∑ _j ∈ Finset.Icc p (p + k), G.repetitionNumber :=
      Finset.sum_le_sum fun j _ ↦ G.degreeCount_le_repetitionNumber j
    _ = (Finset.Icc p (p + k)).card * G.repetitionNumber := by simp
    _ = (k + 1) * G.repetitionNumber := by
      congr 1
      rw [Nat.card_Icc]
      omega

/-- Window-cover pigeonhole lower bound in natural-number ceiling arithmetic:
$|V| \le \lceil (\Delta(G) - \delta(G) + 1) / (k + 1) \rceil \cdot \mathrm{sp}(G, k)$. -/
theorem card_le_window_cover_mul_degreeSpreadNum (k : ℕ) :
    Fintype.card V ≤
      ((G.maxDegree - G.minDegree + 1 + k) / (k + 1)) * G.degreeSpreadNum k := by
  classical
  have hkpos : 0 < k + 1 := Nat.add_one_pos k
  let q : ℕ := (G.maxDegree - G.minDegree + 1 + k) / (k + 1)
  have hcov : G.maxDegree - G.minDegree + 1 ≤ q * (k + 1) := by
    have hdiv := Nat.div_add_mod (G.maxDegree - G.minDegree + 1 + k) (k + 1)
    have hmod := Nat.mod_lt (G.maxDegree - G.minDegree + 1 + k) hkpos
    change (k + 1) * q + (G.maxDegree - G.minDegree + 1 + k) % (k + 1) =
      G.maxDegree - G.minDegree + 1 + k at hdiv
    rw [mul_comm] at hdiv
    omega
  have hsub :
      (Finset.univ : Finset V) ⊆
        (Finset.range q).biUnion fun i ↦
          Finset.univ.filter fun v ↦
            G.minDegree + i * (k + 1) ≤ G.degree v ∧
              G.degree v ≤ G.minDegree + i * (k + 1) + k := by
    intro v _
    rw [Finset.mem_biUnion]
    have hmin : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    have hmax : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    let i : ℕ := (G.degree v - G.minDegree) / (k + 1)
    have hi_lt : i < q := by
      refine (Nat.div_lt_iff_lt_mul hkpos).mpr ?_
      omega
    have hdm := Nat.div_add_mod (G.degree v - G.minDegree) (k + 1)
    have hml := Nat.mod_lt (G.degree v - G.minDegree) hkpos
    change (k + 1) * i + (G.degree v - G.minDegree) % (k + 1) =
      G.degree v - G.minDegree at hdm
    rw [mul_comm] at hdm
    refine ⟨i, Finset.mem_range.mpr hi_lt, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  calc
    Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
    _ ≤ ((Finset.range q).biUnion fun i ↦
          Finset.univ.filter fun v ↦
            G.minDegree + i * (k + 1) ≤ G.degree v ∧
              G.degree v ≤ G.minDegree + i * (k + 1) + k).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range q,
          (Finset.univ.filter fun v ↦
            G.minDegree + i * (k + 1) ≤ G.degree v ∧
              G.degree v ≤ G.minDegree + i * (k + 1) + k).card :=
      Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range q, G.degreeWindowCount (G.minDegree + i * (k + 1)) k := by
      exact Finset.sum_congr rfl fun i _ ↦ (G.degreeWindowCount_eq_card_filter _ _).symm
    _ ≤ ∑ _i ∈ Finset.range q, G.degreeSpreadNum k :=
      Finset.sum_le_sum fun i _ ↦ G.degreeWindowCount_le_degreeSpreadNum _ k
    _ = q * G.degreeSpreadNum k := by simp

private theorem natCeil_div_eq_add_div (a k : ℕ) :
    ⌈(a : ℝ) / ((k + 1 : ℕ) : ℝ)⌉₊ = (a + k) / (k + 1) := by
  have hkpos : 0 < k + 1 := Nat.add_one_pos k
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hkpos
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hk_pos]
    have hdiv := Nat.div_add_mod (a + k) (k + 1)
    have hmod := Nat.mod_lt (a + k) hkpos
    have hnat : a ≤ ((a + k) / (k + 1)) * (k + 1) := by
      rw [mul_comm] at hdiv
      omega
    exact_mod_cast hnat
  · have hceil : (a : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (⌈(a : ℝ) / ((k + 1 : ℕ) : ℝ)⌉₊ : ℝ) :=
      Nat.le_ceil _
    rw [div_le_iff₀ hk_pos] at hceil
    have hnat : a ≤ ⌈(a : ℝ) / ((k + 1 : ℕ) : ℝ)⌉₊ * (k + 1) := by
      exact_mod_cast hceil
    refine (Nat.div_le_iff_le_mul_add_pred hkpos).mpr ?_
    rw [mul_comm] at hnat
    omega

/-- Real-ceiling form of the window-cover pigeonhole lower bound:
$|V| \le \lceil (\Delta(G) - \delta(G) + 1) / (k + 1) \rceil \cdot \mathrm{sp}(G, k)$. -/
theorem card_le_natCeil_div_mul_degreeSpreadNum (k : ℕ) :
    Fintype.card V ≤
      ⌈((G.maxDegree - G.minDegree + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)⌉₊ *
        G.degreeSpreadNum k := by
  rw [natCeil_div_eq_add_div]
  exact G.card_le_window_cover_mul_degreeSpreadNum k

/-- Classical pigeonhole theorem: every finite simple graph on at least `2` vertices has two
distinct vertices of the same degree, i.e., `2 ≤ G.repetitionNumber`. -/
theorem two_le_repetitionNumber (hV : 2 ≤ Fintype.card V) :
    2 ≤ G.repetitionNumber := by
  classical
  have hex : ∃ u v : V, u ≠ v ∧ G.degree u = G.degree v := by
    by_cases h0 : ∃ v₀ : V, G.degree v₀ = 0
    · obtain ⟨v₀, hv₀⟩ := h0
      have hlt : ∀ v : V, G.degree v < Fintype.card V - 1 := by
        intro v
        have hlt_n : G.degree v < Fintype.card V := G.degree_lt_card_verts v
        by_contra hge
        have hdeg : G.degree v = Fintype.card V - 1 := by omega
        have hvne : v₀ ≠ v := by
          intro heq
          subst heq
          omega
        have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
          intro w hw
          rw [Finset.mem_erase]
          exact ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩
        have hcard : (Finset.univ.erase v).card ≤ (G.neighborFinset v).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
            G.card_neighborFinset_eq_degree, hdeg]
        have heq_set : G.neighborFinset v = Finset.univ.erase v :=
          Finset.eq_of_subset_of_card_le hsub hcard
        have hv₀_mem : v₀ ∈ G.neighborFinset v := by
          rw [heq_set, Finset.mem_erase]
          exact ⟨hvne, Finset.mem_univ v₀⟩
        have hadj : G.Adj v₀ v := ((G.mem_neighborFinset v v₀).mp hv₀_mem).symm
        have hv_mem : v ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ v).mpr hadj
        have hpos : 0 < G.degree v₀ := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, hv_mem⟩
        omega
      let f : V → Fin (Fintype.card V - 1) := fun v ↦ ⟨G.degree v, hlt v⟩
      have hcard_lt : Fintype.card (Fin (Fintype.card V - 1)) < Fintype.card V := by
        simp only [Fintype.card_fin]
        omega
      obtain ⟨u, v, huv, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
      exact ⟨u, v, huv, congrArg Fin.val hfeq⟩
    · push Not at h0
      have hpos : ∀ v : V, 1 ≤ G.degree v := fun v ↦ Nat.pos_of_ne_zero (h0 v)
      let f : V → Fin (Fintype.card V - 1) := fun v ↦
        ⟨G.degree v - 1, by
          have hlt_n := G.degree_lt_card_verts v
          have hp := hpos v
          omega⟩
      have hcard_lt : Fintype.card (Fin (Fintype.card V - 1)) < Fintype.card V := by
        simp only [Fintype.card_fin]
        omega
      obtain ⟨u, v, huv, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
      have hval : G.degree u - 1 = G.degree v - 1 := congrArg Fin.val hfeq
      have hu := hpos u
      have hv := hpos v
      exact ⟨u, v, huv, by omega⟩
  obtain ⟨u, v, huv, hdeg⟩ := hex
  have hspread : G.vertexSetSpread ({u, v} : Finset V) ≤ 0 := by
    rw [vertexSetSpread_le_iff_forall]
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  have hle : ({u, v} : Finset V).card ≤ G.repetitionNumber := by
    rw [repetitionNumber_def]
    exact G.card_le_degreeSpreadNum hspread
  rwa [Finset.card_pair huv] at hle

end RepetitionNumber

section RepetitionNumberIso

variable {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Graph isomorphisms preserve the repetition number. -/
theorem Iso.repetitionNumber_eq (e : G₁ ≃g G₂) :
    G₁.repetitionNumber = G₂.repetitionNumber :=
  e.degreeSpreadNum_eq 0

end RepetitionNumberIso

/-! ### 5. Concrete Benchmark Evaluations -/

section Benchmarks

/-- On the complete graph `K₄`, every degree spread number equals `4`. -/
theorem degreeSpreadNum_top_fin_four (k : ℕ) :
    (⊤ : SimpleGraph (Fin 4)).degreeSpreadNum k = 4 := by
  simpa using (degreeSpreadNum_top (V := Fin 4) k)

/-- On the four-vertex path `P₄`, two vertices have degree `1` and two have degree `2`, so
the repetition number is `2` (strictly less than `4`). -/
theorem repetitionNumber_pathGraph_four :
    (pathGraph 4).repetitionNumber = 2 := by
  rw [repetitionNumber_eq_sup_degreeCount]
  decide

/-- On the four-vertex path `P₄`, all degrees lie in `[1, 2]`, so the `1`-degree spread number
equals `4`. -/
theorem degreeSpreadNum_one_pathGraph_four :
    (pathGraph 4).degreeSpreadNum 1 = 4 := by
  rw [degreeSpreadNum_eq_sup_degreeWindowCount]
  decide

/-- On the four-vertex star `K_{1, 3}`, three leaves have degree `1` and the center has degree
`3`, so the `1`-degree spread number is `3` (strictly less than `4`). -/
theorem degreeSpreadNum_one_completeBipartiteGraph_one_three
    (inst : DecidableRel (completeBipartiteGraph (Fin 1) (Fin 3)).Adj) :
    (completeBipartiteGraph (Fin 1) (Fin 3)).degreeSpreadNum 1 = 3 := by
  have hdeg_l : ∀ i : Fin 1, (completeBipartiteGraph (Fin 1) (Fin 3)).degree (Sum.inl i) = 3 := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin 1) (Fin 3)).neighborFinset (Sum.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      cases x with
      | inl a => simp [completeBipartiteGraph]
      | inr b => simp [completeBipartiteGraph]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_r : ∀ j : Fin 3, (completeBipartiteGraph (Fin 1) (Fin 3)).degree (Sum.inr j) = 1 := by
    intro j
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin 1) (Fin 3)).neighborFinset (Sum.inr j) =
        {Sum.inl 0} := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      cases x with
      | inl a =>
        have ha : a = 0 := Subsingleton.elim a 0
        simp [completeBipartiteGraph, ha]
      | inr b => simp [completeBipartiteGraph]
    rw [hset, Finset.card_singleton]
  apply le_antisymm
  · rw [degreeSpreadNum_le_iff]
    intro B hB
    by_contra hgt
    have huniv : Fintype.card (Fin 1 ⊕ Fin 3) = 4 := by decide
    have hcard : B.card = 4 := by
      have hle := Finset.card_le_univ B
      omega
    have hBeq : B = Finset.univ := Finset.eq_univ_of_card B (by omega)
    have hpair :=
      ((completeBipartiteGraph (Fin 1) (Fin 3)).vertexSetSpread_le_iff_forall.mp hB)
        (Sum.inl 0) (by rw [hBeq]; exact Finset.mem_univ _)
        (Sum.inr 0) (by rw [hBeq]; exact Finset.mem_univ _)
    rw [hdeg_l 0, hdeg_r 0] at hpair
    omega
  · let leaves : Finset (Fin 1 ⊕ Fin 3) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hspread : (completeBipartiteGraph (Fin 1) (Fin 3)).vertexSetSpread leaves ≤ 1 := by
      rw [vertexSetSpread_le_iff_forall]
      intro u hu v hv
      simp only [leaves, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and] at hu hv
      obtain ⟨j₁, rfl⟩ := hu
      obtain ⟨j₂, rfl⟩ := hv
      rw [hdeg_r j₁, hdeg_r j₂]
      omega
    have hle := (completeBipartiteGraph (Fin 1) (Fin 3)).card_le_degreeSpreadNum hspread
    simpa [leaves] using hle

end Benchmarks

end SimpleGraph
