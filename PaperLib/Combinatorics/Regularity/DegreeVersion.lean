module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Logic.Embedding.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Hypergraph.PairColor.EquitableRegularization
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# `(ε, d)`-Regular Pairs, Slicing, and the Two-Colour Degree Version of Szemerédi's Regularity Lemma

This module develops `(ε, d)`-regular pairs, the slicing lemma for subsets of uniform and regular
pairs, degree-approximating subgraphs, balanced `(ε, d)`-regular reduced partitions, the two-colour
Szemerédi equipartition lemma, and the two-colour degree version of Szemerédi's regularity lemma.

1. **`(ε, d)`-regular pairs and slicing**: `SimpleGraph.IsRegularPair G ε d A B` combines
   `G.IsUniform ε A B` with `d ≤ G.edgeDensity A B`. The slicing lemmas
   `SimpleGraph.IsUniform.subset_of_card_le` and `SimpleGraph.IsRegularPair.subset_of_card_le`
   show that subsets `A' ⊆ A`, `B' ⊆ B` of relative sizes at least `c ≥ ε > 0` deviate in edge
   density by strictly less than `ε` and remain `max (2 * ε) (ε / c)`-uniform (and hence
   `(max (2 * ε) (ε / c), d - ε)`-regular).
2. **Degree-approximating subgraphs and balanced regular reduced partitions**:
   `SimpleGraph.IsApproxSubgraph G G' V' ε d` captures a subgraph `G' ≤ G` supported on `V' ⊆ V`
   with `#V' ≥ (1 - ε) * |V|` and degree loss at most `d * |V|` at every `v ∈ V'`.
   `SimpleGraph.IsReducedPartition G' Vfam R` and
   `SimpleGraph.IsBalancedRegularReduced G' Vfam R ε d` capture `R`-partite decompositions into
   pairwise disjoint equal-size nonempty independent sets that are `(ε, d)`-regular along edges of
   `R`, with `SimpleGraph.card_part_bounds` bounding part sizes by
   `(1 - ε) * |V| / r ≤ #(Vfam i) ≤ |V| / r`.
3. **Two-colour Szemerédi equipartition lemma**:
   `SimpleGraph.exists_equipartition_isUniform_two.{u}` applies
   `TauCeti.PairColorSystem.exists_equipartition_sum_irregularPairs_le` to the `Bool × Bool`
   pair-colouring of two graphs `G₁, G₂` to produce an equipartition `P` that is simultaneously
   `ε`-uniform for both `G₁` and `G₂`.
4. **Two-colour degree version of Szemerédi's regularity lemma**:
   `SimpleGraph.exists_twoColor_degree_regularity.{u}` prunes irregular clusters, atypical vertices
   whose degree loss into regular sparse pairs exceeds `(d + 2 * ε') * |V|`, and excess vertices
   so that any two sufficiently large graphs `G₁, G₂` share balanced clusters
   `Vfam : Fin r → Finset V` (`r₀ ≤ r ≤ r₁`) supporting reduced regular subgraphs `G'₁, G'₂`
   approximating degrees up to `(d + ε) * |V|`.
5. **Finite witnesses**: concrete examples on `Fin 4` demonstrating `K₄` reduced to `C₄`,
   tightness of the `1 / 4` degree-loss parameter, regularity vs. non-regularity on a matching of
   density `1 / 2`, and a joint two-colour witness.

## Main declarations

* `SimpleGraph.IsRegularPair`, `SimpleGraph.isRegularPair_def`, `SimpleGraph.isRegularPair_iff`,
  `SimpleGraph.IsRegularPair.symm`, `SimpleGraph.isRegularPair_comm`,
  `SimpleGraph.IsRegularPair.mono`: `(ε, d)`-regular pairs and their calculus.
* `SimpleGraph.IsUniform.abs_edgeDensity_sub_lt_of_card_le`,
  `SimpleGraph.IsUniform.subset_of_card_le`,
  `SimpleGraph.IsRegularPair.abs_edgeDensity_sub_lt_of_card_le`,
  `SimpleGraph.IsRegularPair.subset_of_card_le`: slicing lemmas.
* `SimpleGraph.IsApproxSubgraph`, `SimpleGraph.IsReducedPartition`,
  `SimpleGraph.IsBalancedRegularReduced`, `SimpleGraph.card_part_bounds`:
  approximate subgraphs, balanced `(ε, d)`-regular `R`-partitions, and cluster size bounds.
* `SimpleGraph.exists_equipartition_isUniform_two`: two-colour Szemerédi equipartition lemma.
* `SimpleGraph.exists_twoColor_degree_regularity`: two-colour degree version of Szemerédi's
  regularity lemma.
-/

@[expose] public section

open Finset Finpartition

namespace SimpleGraph

/-! ### Section 1: `(ε, d)`-Regular Pairs and Slicing Lemmas -/

section RegularPairs

variable {V : Type*}

/-- A pair of vertex finsets `(A, B)` is `(ε, d)`-regular in `G` if it is `ε`-uniform in `G`
and has edge density at least `d`. -/
def IsRegularPair' (G : SimpleGraph V) [DecidableRel G.Adj] (ε d : ℝ) (A B : Finset V) : Prop :=
  G.IsUniform ε A B ∧ d ≤ (G.edgeDensity A B : ℝ)

/-- Definitional unfolding of `SimpleGraph.IsRegularPair`. -/
private
theorem isRegularPair_def (G : SimpleGraph V) [DecidableRel G.Adj] (ε d : ℝ) (A B : Finset V) :
    G.IsRegularPair' ε d A B = (G.IsUniform ε A B ∧ d ≤ (G.edgeDensity A B : ℝ)) :=
  rfl

variable {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' d d' : ℝ} {A B : Finset V}

/-- Characterization of `(ε, d)`-regularity in terms of uniformity and edge density. -/
@[simp, grind =]
theorem isRegularPair_iff :
    G.IsRegularPair' ε d A B ↔ G.IsUniform ε A B ∧ d ≤ (G.edgeDensity A B : ℝ) :=
  Iff.rfl

/-- An `(ε, d)`-regular pair is `ε`-uniform. -/
theorem IsRegularPair'.isUniform (h : G.IsRegularPair' ε d A B) : G.IsUniform ε A B := h.1

/-- An `(ε, d)`-regular pair has edge density at least `d`. -/
theorem IsRegularPair'.le_edgeDensity (h : G.IsRegularPair' ε d A B) :
    d ≤ (G.edgeDensity A B : ℝ) := h.2

/-- The uniformity parameter of an `(ε, d)`-regular pair is strictly positive. -/
theorem IsRegularPair'.pos (h : G.IsRegularPair' ε d A B) : 0 < ε := h.1.pos

/-- `(ε, d)`-regularity is symmetric in the two vertex sets. -/
theorem IsRegularPair'.symm (h : G.IsRegularPair' ε d A B) : G.IsRegularPair' ε d B A :=
  ⟨h.1.symm, by simpa [G.edgeDensity_comm] using h.2⟩

/-- Symmetry equivalence for `(ε, d)`-regular pairs. -/
theorem isRegularPair_comm : G.IsRegularPair' ε d A B ↔ G.IsRegularPair' ε d B A :=
  ⟨IsRegularPair'.symm, IsRegularPair'.symm⟩

/-- `(ε, d)`-regularity is monotone in `ε` and antitone in `d`. -/
theorem IsRegularPair'.mono (h : G.IsRegularPair' ε d A B) (hε : ε ≤ ε') (hd : d' ≤ d) :
    G.IsRegularPair' ε' d' A B :=
  ⟨h.1.mono hε, hd.trans h.2⟩

/-- If `G₁` and `G₂` have the same adjacencies between `A` and `B`, then `ε`-uniformity of
`(A, B)` transfers between `G₁` and `G₂`. -/
theorem IsUniform.congr_adj {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁.IsUniform ε A B) (hadj : ∀ x ∈ A, ∀ y ∈ B, G₁.Adj x y ↔ G₂.Adj x y) :
    G₂.IsUniform ε A B := by
  intro A' hA' B' hB' hA'card hB'card
  have hed : ∀ {X Y : Finset V}, X ⊆ A → Y ⊆ B → G₂.edgeDensity X Y = G₁.edgeDensity X Y := by
    intro X Y hX hY
    have hinter : G₂.interedges X Y = G₁.interedges X Y := by
      ext ⟨x, y⟩
      simp only [mem_interedges_iff]
      exact and_congr_right fun hx ↦ and_congr_right fun hy ↦ (hadj x (hX hx) y (hY hy)).symm
    rw [edgeDensity_def, edgeDensity_def, hinter]
  rw [hed hA' hB', hed Subset.rfl Subset.rfl]
  exact h hA' hB' hA'card hB'card

/-- If `G₁` and `G₂` have the same adjacencies between `A` and `B`, then `(ε, d)`-regularity of
`(A, B)` transfers between `G₁` and `G₂`. -/
theorem IsRegularPair'.congr_adj {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁.IsRegularPair' ε d A B) (hadj : ∀ x ∈ A, ∀ y ∈ B, G₁.Adj x y ↔ G₂.Adj x y) :
    G₂.IsRegularPair' ε d A B := by
  refine ⟨h.1.congr_adj hadj, ?_⟩
  have hinter : G₂.interedges A B = G₁.interedges A B := by
    ext ⟨x, y⟩
    simp only [mem_interedges_iff]
    exact and_congr_right fun hx ↦ and_congr_right fun hy ↦ (hadj x hx y hy).symm
  rw [edgeDensity_def, hinter, ← edgeDensity_def]
  exact h.2

/-- **Density stability in the slicing lemma.** Large subsets `A' ⊆ A`, `B' ⊆ B` of relative sizes
at least `c ≥ ε` in an `ε`-uniform pair have edge density strictly within `ε` of `(A, B)`. -/
theorem IsUniform.abs_edgeDensity_sub_lt_of_card_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {ε c : 𝕜} (h : G.IsUniform ε A B)
    {A' B' : Finset V} (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hcA : c * #A ≤ #A') (hcB : c * #B ≤ #B') (hεc : ε ≤ c) :
    |(G.edgeDensity A' B' : 𝕜) - G.edgeDensity A B| < ε := by
  have hs : (#A : 𝕜) * ε ≤ #A' :=
    (mul_comm (#A : 𝕜) ε).trans_le ((mul_le_mul_of_nonneg_right hεc (Nat.cast_nonneg _)).trans hcA)
  have ht : (#B : 𝕜) * ε ≤ #B' :=
    (mul_comm (#B : 𝕜) ε).trans_le ((mul_le_mul_of_nonneg_right hεc (Nat.cast_nonneg _)).trans hcB)
  exact h hA' hB' hs ht

/-- **Slicing lemma for uniform pairs.** If `(A, B)` is `ε`-uniform in `G` and `A' ⊆ A`, `B' ⊆ B`
satisfy `c * #A ≤ #A'` and `c * #B ≤ #B'` with `0 < c` and `ε ≤ c`, then `(A', B')` is
`max (2 * ε) (ε / c)`-uniform in `G`. -/
theorem IsUniform.subset_of_card_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {ε c : 𝕜} (h : G.IsUniform ε A B)
    {A' B' : Finset V} (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hc : 0 < c)
    (hcA : c * #A ≤ #A') (hcB : c * #B ≤ #B') (hεc : ε ≤ c) :
    G.IsUniform (max (2 * ε) (ε / c)) A' B' := by
  have hε : 0 < ε := h.pos
  have hdiv_nonneg : 0 ≤ ε / c := div_nonneg hε.le hc.le
  have hmid : |(G.edgeDensity A' B' : 𝕜) - G.edgeDensity A B| < ε :=
    h.abs_edgeDensity_sub_lt_of_card_le hA' hB' hcA hcB hεc
  have hstep : ∀ {U U' U'' : Finset V}, c * #U ≤ #U' →
      (#U' : 𝕜) * max (2 * ε) (ε / c) ≤ #U'' → (#U : 𝕜) * ε ≤ #U'' := by
    intro U U' U'' hcU hU''
    calc (#U : 𝕜) * ε = (ε / c) * (c * #U) := by field_simp [hc.ne']
      _ ≤ (ε / c) * #U' := mul_le_mul_of_nonneg_left hcU hdiv_nonneg
      _ = (#U' : 𝕜) * (ε / c) := mul_comm _ _
      _ ≤ (#U' : 𝕜) * max (2 * ε) (ε / c) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
      _ ≤ #U'' := hU''
  intro A'' hA'' B'' hB'' hA''card hB''card
  have htop := h (hA''.trans hA') (hB''.trans hB') (hstep hcA hA''card) (hstep hcB hB''card)
  calc |(G.edgeDensity A'' B'' : 𝕜) - G.edgeDensity A' B'|
      = |((G.edgeDensity A'' B'' : 𝕜) - G.edgeDensity A B) -
          ((G.edgeDensity A' B' : 𝕜) - G.edgeDensity A B)| := by ring_nf
    _ ≤ |(G.edgeDensity A'' B'' : 𝕜) - G.edgeDensity A B| +
          |(G.edgeDensity A' B' : 𝕜) - G.edgeDensity A B| := abs_sub _ _
    _ < ε + ε := add_lt_add htop hmid
    _ = 2 * ε := by ring
    _ ≤ max (2 * ε) (ε / c) := le_max_left _ _

/-- **Density stability for `(ε, d)`-regular pairs.** Large subsets `A' ⊆ A`, `B' ⊆ B` of
relative sizes at least `c ≥ ε` in an `(ε, d)`-regular pair have edge density strictly within `ε`
of `(A, B)`. -/
theorem IsRegularPair'.abs_edgeDensity_sub_lt_of_card_le {c : ℝ}
    (h : G.IsRegularPair' ε d A B) {A' B' : Finset V} (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hcA : c * #A ≤ #A') (hcB : c * #B ≤ #B') (hεc : ε ≤ c) :
    |(G.edgeDensity A' B' : ℝ) - G.edgeDensity A B| < ε :=
  h.1.abs_edgeDensity_sub_lt_of_card_le hA' hB' hcA hcB hεc

/-- **Slicing lemma for `(ε, d)`-regular pairs.** If `(A, B)` is `(ε, d)`-regular in `G` and
`A' ⊆ A`, `B' ⊆ B` satisfy `c * #A ≤ #A'` and `c * #B ≤ #B'` with `0 < c` and `ε ≤ c`, then
`(A', B')` is `(max (2 * ε) (ε / c), d - ε)`-regular in `G`. -/
theorem IsRegularPair'.subset_of_card_le {c : ℝ} (h : G.IsRegularPair' ε d A B)
    {A' B' : Finset V} (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hc : 0 < c)
    (hcA : c * #A ≤ #A') (hcB : c * #B ≤ #B') (hεc : ε ≤ c) :
    G.IsRegularPair' (max (2 * ε) (ε / c)) (d - ε) A' B' := by
  refine ⟨h.1.subset_of_card_le hA' hB' hc hcA hcB hεc, ?_⟩
  have hlow := (abs_sub_lt_iff.1 (h.abs_edgeDensity_sub_lt_of_card_le hA' hB' hcA hcB hεc)).2
  linarith [h.2]

end RegularPairs

/-! ### Section 2: Degree-Approximating Subgraphs and Balanced Regular Reduced Partitions -/

section ApproxAndReduced

/-- A subgraph `G' ≤ G` is an `(ε, d)`-approximation of `G` on `V'` if all edges of `G'` lie
inside `V'`, `#V' ≥ (1 - ε) * |V|`, and every `v ∈ V'` loses at most `d * |V|` neighbors in passing
from `G` to `G'`. -/
def IsApproxSubgraph {V : Type*} [Fintype V] (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (V' : Finset V) (ε d : ℝ) : Prop :=
  G' ≤ G ∧
  (∀ u v, G'.Adj u v → u ∈ V' ∧ v ∈ V') ∧
  (1 - ε) * (Fintype.card V : ℝ) ≤ (#V' : ℝ) ∧
  ∀ v ∈ V', (G.degree v : ℝ) - d * (Fintype.card V : ℝ) ≤ (G'.degree v : ℝ)

/-- Definitional unfolding of `SimpleGraph.IsApproxSubgraph`. -/
theorem isApproxSubgraph_def {V : Type*} [Fintype V] (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (V' : Finset V) (ε d : ℝ) :
    G.IsApproxSubgraph G' V' ε d =
      (G' ≤ G ∧
        (∀ u v, G'.Adj u v → u ∈ V' ∧ v ∈ V') ∧
        (1 - ε) * (Fintype.card V : ℝ) ≤ (#V' : ℝ) ∧
        ∀ v ∈ V', (G.degree v : ℝ) - d * (Fintype.card V : ℝ) ≤ (G'.degree v : ℝ)) :=
  rfl

/-- Characterization of `SimpleGraph.IsApproxSubgraph`. -/
@[simp, grind =]
theorem isApproxSubgraph_iff {V : Type*} [Fintype V] (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (V' : Finset V) (ε d : ℝ) :
    G.IsApproxSubgraph G' V' ε d ↔
      G' ≤ G ∧
      (∀ u v, G'.Adj u v → u ∈ V' ∧ v ∈ V') ∧
      (1 - ε) * (Fintype.card V : ℝ) ≤ (#V' : ℝ) ∧
      ∀ v ∈ V', (G.degree v : ℝ) - d * (Fintype.card V : ℝ) ≤ (G'.degree v : ℝ) :=
  Iff.rfl

/-- `SimpleGraph.IsApproxSubgraph` is monotone in `ε` and `d`. -/
theorem IsApproxSubgraph.mono {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {V' : Finset V} {ε ε' d d' : ℝ}
    (h : G.IsApproxSubgraph G' V' ε d) (hε : ε ≤ ε') (hd : d ≤ d') :
    G.IsApproxSubgraph G' V' ε' d' := by
  refine ⟨h.1, h.2.1, le_trans (by gcongr) h.2.2.1, fun v hv ↦ le_trans (by gcongr) (h.2.2.2 v hv)⟩

/-- A family of nonempty pairwise-disjoint vertex clusters `Vfam : Fin r → Finset V` forms an
`R`-reduced partition for `G'` if every `Vfam i` is independent in `G'` and every edge of `G'`
crosses between clusters adjacent in `R`. -/
def IsReducedPartition {V : Type*} {r : ℕ} (G' : SimpleGraph V) (Vfam : Fin r → Finset V)
    (R : SimpleGraph (Fin r)) : Prop :=
  Pairwise (fun i j ↦ Disjoint (Vfam i) (Vfam j)) ∧
  (∀ i, (Vfam i).Nonempty) ∧
  (∀ i, ∀ u ∈ Vfam i, ∀ v ∈ Vfam i, ¬ G'.Adj u v) ∧
  (∀ u v, G'.Adj u v → ∃ i j, u ∈ Vfam i ∧ v ∈ Vfam j ∧ R.Adj i j)

/-- Definitional unfolding of `SimpleGraph.IsReducedPartition`. -/
theorem isReducedPartition_def {V : Type*} {r : ℕ} (G' : SimpleGraph V)
    (Vfam : Fin r → Finset V) (R : SimpleGraph (Fin r)) :
    G'.IsReducedPartition Vfam R =
      (Pairwise (fun i j ↦ Disjoint (Vfam i) (Vfam j)) ∧
        (∀ i, (Vfam i).Nonempty) ∧
        (∀ i, ∀ u ∈ Vfam i, ∀ v ∈ Vfam i, ¬ G'.Adj u v) ∧
        (∀ u v, G'.Adj u v → ∃ i j, u ∈ Vfam i ∧ v ∈ Vfam j ∧ R.Adj i j)) :=
  rfl

/-- Characterization of `SimpleGraph.IsReducedPartition`. -/
@[simp, grind =]
theorem isReducedPartition_iff {V : Type*} {r : ℕ} (G' : SimpleGraph V)
    (Vfam : Fin r → Finset V) (R : SimpleGraph (Fin r)) :
    G'.IsReducedPartition Vfam R ↔
      Pairwise (fun i j ↦ Disjoint (Vfam i) (Vfam j)) ∧
      (∀ i, (Vfam i).Nonempty) ∧
      (∀ i, ∀ u ∈ Vfam i, ∀ v ∈ Vfam i, ¬ G'.Adj u v) ∧
      (∀ u v, G'.Adj u v → ∃ i j, u ∈ Vfam i ∧ v ∈ Vfam j ∧ R.Adj i j) :=
  Iff.rfl

/-- A family `Vfam : Fin r → Finset V` is a balanced `(ε, d)`-regular `R`-partition for `G'` if it
is an `R`-reduced partition for `G'`, all clusters have equal cardinality, and every edge of `R`
corresponds to an `(ε, d)`-regular pair in `G'`. -/
def IsBalancedRegularReduced {V : Type*} {r : ℕ} (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (Vfam : Fin r → Finset V) (R : SimpleGraph (Fin r)) (ε d : ℝ) : Prop :=
  G'.IsReducedPartition Vfam R ∧
  (∀ i j, #(Vfam i) = #(Vfam j)) ∧
  (∀ i j, R.Adj i j → G'.IsRegularPair' ε d (Vfam i) (Vfam j))

/-- Definitional unfolding of `SimpleGraph.IsBalancedRegularReduced`. -/
theorem isBalancedRegularReduced_def {V : Type*} {r : ℕ} (G' : SimpleGraph V)
    [DecidableRel G'.Adj] (Vfam : Fin r → Finset V) (R : SimpleGraph (Fin r)) (ε d : ℝ) :
    G'.IsBalancedRegularReduced Vfam R ε d =
      (G'.IsReducedPartition Vfam R ∧
        (∀ i j, #(Vfam i) = #(Vfam j)) ∧
        (∀ i j, R.Adj i j → G'.IsRegularPair' ε d (Vfam i) (Vfam j))) :=
  rfl

/-- Characterization of `SimpleGraph.IsBalancedRegularReduced`. -/
@[simp, grind =]
theorem isBalancedRegularReduced_iff {V : Type*} {r : ℕ} (G' : SimpleGraph V)
    [DecidableRel G'.Adj] (Vfam : Fin r → Finset V) (R : SimpleGraph (Fin r)) (ε d : ℝ) :
    G'.IsBalancedRegularReduced Vfam R ε d ↔
      G'.IsReducedPartition Vfam R ∧
      (∀ i j, #(Vfam i) = #(Vfam j)) ∧
      (∀ i j, R.Adj i j → G'.IsRegularPair' ε d (Vfam i) (Vfam j)) :=
  Iff.rfl

/-- `SimpleGraph.IsBalancedRegularReduced` is monotone in `ε` and antitone in `d`. -/
theorem IsBalancedRegularReduced.mono {V : Type*} {r : ℕ} {G' : SimpleGraph V}
    [DecidableRel G'.Adj] {Vfam : Fin r → Finset V} {R : SimpleGraph (Fin r)}
    {ε ε' d d' : ℝ} (h : G'.IsBalancedRegularReduced Vfam R ε d)
    (hε : ε ≤ ε') (hd : d' ≤ d) :
    G'.IsBalancedRegularReduced Vfam R ε' d' :=
  ⟨h.1, h.2.1, fun i j hij ↦ (h.2.2 i j hij).mono hε hd⟩

/-- **Cluster size bounds.** If `V' = Finset.univ.biUnion Vfam` supports an `(ε, d')`-approximation
`G'` of `G` and `Vfam` is a balanced `(ε, d)`-regular `R`-partition for `G'`, then for every
`i : Fin r` (which forces `1 ≤ r`), `(1 - ε) * |V| / r ≤ #(Vfam i)` and `#(Vfam i) ≤ |V| / r`.
-/
theorem card_part_bounds {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {V' : Finset V} {Vfam : Fin r → Finset V} {R : SimpleGraph (Fin r)} {ε d d' : ℝ}
    (hV' : V' = Finset.univ.biUnion Vfam)
    (happ : G.IsApproxSubgraph G' V' ε d')
    (hbal : G'.IsBalancedRegularReduced Vfam R ε d) (i : Fin r) :
    (1 - ε) * (Fintype.card V : ℝ) / (r : ℝ) ≤ (#(Vfam i) : ℝ) ∧
      (#(Vfam i) : ℝ) ≤ (Fintype.card V : ℝ) / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hcard_V' : (#V' : ℝ) = (r : ℝ) * (#(Vfam i) : ℝ) := by
    rw [hV', card_biUnion (fun a _ b _ hab ↦ hbal.1.1 hab)]
    have hsum : ∑ j : Fin r, #(Vfam j) = ∑ _j : Fin r, #(Vfam i) :=
      sum_congr rfl fun j _ ↦ hbal.2.1 j i
    rw [hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    push_cast
    rfl
  have hlower : (1 - ε) * (Fintype.card V : ℝ) ≤ (r : ℝ) * (#(Vfam i) : ℝ) := by
    rw [← hcard_V']
    exact happ.2.2.1
  have hupper : (r : ℝ) * (#(Vfam i) : ℝ) ≤ (Fintype.card V : ℝ) := by
    rw [← hcard_V']
    exact_mod_cast card_le_univ V'
  exact ⟨(div_le_iff₀ hr_pos).2 (by linarith), (le_div_iff₀ hr_pos).2 (by linarith)⟩

end ApproxAndReduced

/-! ### Section 3: Two-Colour Szemerédi Equipartition Lemma -/

section TwoColorEquipartition

/-- Symmetric `Bool × Bool` pair-colouring encoding edges of two simple graphs `G₁` and `G₂`. -/
private def twoGraphColor {V : Type*} (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : TauCeti.PairColorSystem (Bool × Bool) V where
  color p := (decide (G₁.Adj p.1.1 p.1.2), decide (G₂.Adj p.1.1 p.1.2))
  rev := id
  rev_involutive _ := rfl
  color_rev p := by simp [G₁.adj_comm, G₂.adj_comm]

private lemma edgeDensity_eq_sum_twoGraphColor {V : Type*} (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c₁ c₂ : Bool × Bool) (hcne : c₁ ≠ c₂)
    (hiff : ∀ x y, x ≠ y → (G.Adj x y ↔
      (twoGraphColor G₁ G₂).colorOfPair x y = some c₁ ∨
        (twoGraphColor G₁ G₂).colorOfPair x y = some c₂))
    {s t : Finset V} (hst : Disjoint s t) :
    (G.edgeDensity s t : ℝ) =
      (TauCeti.pairColorDensity (twoGraphColor G₁ G₂) c₁ s t : ℝ) +
        (TauCeti.pairColorDensity (twoGraphColor G₁ G₂) c₂ s t : ℝ) := by
  classical
  set S := twoGraphColor G₁ G₂
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [S]
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [S]
  have hne : (#s * #t : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hs.card_pos.ne') (Nat.cast_ne_zero.2 ht.card_pos.ne')
  have hpart : G.interedges s t =
      ((s ×ˢ t).filter fun p ↦ S.colorOfPair p.1 p.2 = some c₁) ∪
        ((s ×ˢ t).filter fun p ↦ S.colorOfPair p.1 p.2 = some c₂) := by
    ext ⟨x, y⟩
    simp only [mem_interedges_iff, mem_union, mem_filter, mem_product]
    constructor
    · rintro ⟨hx, hy, hadj⟩
      rcases (hiff x y (hst.forall_ne_finset hx hy)).1 hadj with h1 | h2
      · exact Or.inl ⟨⟨hx, hy⟩, h1⟩
      · exact Or.inr ⟨⟨hx, hy⟩, h2⟩
    · rintro (⟨⟨hx, hy⟩, h1⟩ | ⟨⟨hx, hy⟩, h2⟩)
      · exact ⟨hx, hy, (hiff x y (hst.forall_ne_finset hx hy)).2 (Or.inl h1)⟩
      · exact ⟨hx, hy, (hiff x y (hst.forall_ne_finset hx hy)).2 (Or.inr h2)⟩
  have hdisj_f : Disjoint
      ((s ×ˢ t).filter fun p ↦ S.colorOfPair p.1 p.2 = some c₁)
      ((s ×ˢ t).filter fun p ↦ S.colorOfPair p.1 p.2 = some c₂) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_filter] at hp1 hp2
    exact hcne (Option.some.inj (hp1.2.symm.trans hp2.2))
  have hq : G.edgeDensity s t =
      TauCeti.pairColorDensity S c₁ s t + TauCeti.pairColorDensity S c₂ s t := by
    apply mul_left_cancel₀ hne
    rw [mul_add, G.card_mul_card_mul_edgeDensity s t,
      mul_comm (#s * #t : ℚ) (TauCeti.pairColorDensity S c₁ s t),
      mul_comm (#s * #t : ℚ) (TauCeti.pairColorDensity S c₂ s t),
      TauCeti.pairColorDensity_mul_card_of_disjoint S c₁ hst,
      TauCeti.pairColorDensity_mul_card_of_disjoint S c₂ hst,
      hpart, card_union_of_disjoint hdisj_f, Nat.cast_add]
  exact_mod_cast hq

private lemma isUniform_of_twoGraphColor {V : Type*} (G₁ G₂ G : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G.Adj]
    (c₁ c₂ : Bool × Bool) (hcne : c₁ ≠ c₂)
    (hiff : ∀ x y, x ≠ y → (G.Adj x y ↔
      (twoGraphColor G₁ G₂).colorOfPair x y = some c₁ ∨
        (twoGraphColor G₁ G₂).colorOfPair x y = some c₂))
    {ε ε' : ℝ} (hε' : 2 * ε' < ε) {A B : Finset V} (hst : Disjoint A B)
    (hreg : (twoGraphColor G₁ G₂).IsRegularPair ε' A B) : G.IsUniform ε A B := by
  have hε'_nn : 0 ≤ ε' := hreg.nonneg
  have hε'le : ε' ≤ ε := by linarith
  have hreg_iff := TauCeti.PairColorSystem.isRegularPair_iff.1 hreg
  intro A' hA' B' hB' hA'card hB'card
  have hA'_reg : ε' * #A ≤ #A' :=
    (mul_le_mul_of_nonneg_right hε'le (Nat.cast_nonneg _)).trans (by rwa [mul_comm])
  have hB'_reg : ε' * #B ≤ #B' :=
    (mul_le_mul_of_nonneg_right hε'le (Nat.cast_nonneg _)).trans (by rwa [mul_comm])
  have hc1 := hreg_iff c₁ A' hA' B' hB' hA'_reg hB'_reg
  have hc2 := hreg_iff c₂ A' hA' B' hB' hA'_reg hB'_reg
  rw [edgeDensity_eq_sum_twoGraphColor G₁ G₂ G c₁ c₂ hcne hiff (hst.mono hA' hB'),
    edgeDensity_eq_sum_twoGraphColor G₁ G₂ G c₁ c₂ hcne hiff hst]
  set S := twoGraphColor G₁ G₂
  have htri : |((TauCeti.pairColorDensity S c₁ A' B' : ℝ) +
        TauCeti.pairColorDensity S c₂ A' B') -
        ((TauCeti.pairColorDensity S c₁ A B : ℝ) +
        TauCeti.pairColorDensity S c₂ A B)| ≤
      |(TauCeti.pairColorDensity S c₁ A' B' : ℝ) - TauCeti.pairColorDensity S c₁ A B| +
      |(TauCeti.pairColorDensity S c₂ A' B' : ℝ) - TauCeti.pairColorDensity S c₂ A B| := by
    have hsub :
        ((TauCeti.pairColorDensity S c₁ A' B' : ℝ) + TauCeti.pairColorDensity S c₂ A' B') -
          ((TauCeti.pairColorDensity S c₁ A B : ℝ) + TauCeti.pairColorDensity S c₂ A B) =
        ((TauCeti.pairColorDensity S c₁ A' B' : ℝ) - TauCeti.pairColorDensity S c₁ A B) +
        ((TauCeti.pairColorDensity S c₂ A' B' : ℝ) - TauCeti.pairColorDensity S c₂ A B) := by ring
    rw [hsub]
    exact abs_add_le _ _
  linarith

private lemma isUniform_two_of_isRegularPair {V : Type*} (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {ε ε' : ℝ} (hε' : 2 * ε' < ε)
    {A B : Finset V} (hst : Disjoint A B)
    (hreg : (twoGraphColor G₁ G₂).IsRegularPair ε' A B) :
    G₁.IsUniform ε A B ∧ G₂.IsUniform ε A B := by
  refine ⟨?_, ?_⟩
  · refine isUniform_of_twoGraphColor G₁ G₂ G₁ (true, true) (true, false) (by decide)
      (fun x y hxy ↦ ?_) hε' hst hreg
    rw [(twoGraphColor G₁ G₂).colorOfPair_of_ne hxy]
    simp only [twoGraphColor, Option.some.injEq, Prod.mk.injEq]
    cases decide (G₂.Adj x y) <;> simp
  · refine isUniform_of_twoGraphColor G₁ G₂ G₂ (true, true) (false, true) (by decide)
      (fun x y hxy ↦ ?_) hε' hst hreg
    rw [(twoGraphColor G₁ G₂).colorOfPair_of_ne hxy]
    simp only [twoGraphColor, Option.some.injEq, Prod.mk.injEq]
    cases decide (G₁.Adj x y) <;> simp

/-- **Two-colour Szemerédi equipartition lemma.** For every `ε > 0` and `l : ℕ`, there exist
constants `M N₀ : ℕ` (depending only on `ε` and `l`) with `l ≤ M` and `1 ≤ M` such that every
finite vertex type `V` with `N₀ ≤ Fintype.card V` and any two simple graphs `G₁, G₂` on `V`
admit a single equipartition `P` of `Finset.univ` with `l ≤ #P.parts ≤ M` that is simultaneously
`ε`-uniform for both `G₁` and `G₂`. -/
theorem exists_equipartition_isUniform_two.{u} {ε : ℝ} (hε : 0 < ε) (l : ℕ) :
    ∃ M N₀ : ℕ, l ≤ M ∧ 1 ≤ M ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
      ∃ P : Finpartition (Finset.univ : Finset V),
        P.IsEquipartition ∧ l ≤ #P.parts ∧ #P.parts ≤ M ∧
        P.IsUniform G₁ ε ∧ P.IsUniform G₂ ε := by
  let ε' : ℝ := ε / 8
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  let l' : ℕ := max l 2
  let M : ℕ := TauCeti.equitablePairColorRegularityBound ε' l'
  have hl'M : l' ≤ M := by
    dsimp [M]
    rw [TauCeti.equitablePairColorRegularityBound_def, max_eq_left (by omega : 1 ≤ l')]
    exact Function.id_le_iterate_of_id_le (TauCeti.le_ceil_mul_mul_four_pow_sq hε') _ _
  refine ⟨M, M, (le_max_left l 2).trans hl'M, (by omega : 1 ≤ l').trans hl'M, ?_⟩
  intro V _ _ hN₀ G₁ G₂ _ _
  let S := twoGraphColor G₁ G₂
  obtain ⟨P, hPeq, hl'P, hPM, hsum⟩ :=
    S.exists_equipartition_sum_irregularPairs_le hε' (hl'M.trans hN₀)
  refine ⟨P, hPeq, (le_max_left l 2).trans hl'P, hPM, ?_⟩
  let k : ℕ := #P.parts
  let n : ℕ := Fintype.card V
  have hk2 : 2 ≤ k := (le_max_right l 2).trans hl'P
  have hk_pos : 0 < k := by omega
  have hkn : k ≤ n := hPM.trans hN₀
  have hpart_lower : ∀ A ∈ P.parts, (n : ℝ) ≤ 2 * (k : ℝ) * (#A : ℝ) := by
    intro A hA
    have hdiv : n / k ≤ #A := by simpa [card_univ] using hPeq.average_le_card_part hA
    have hmod : n % k < k := Nat.mod_lt n hk_pos
    have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
    have hdiv_pos : 1 ≤ n / k := Nat.div_pos hkn hk_pos
    have hn_le : n ≤ 2 * k * #A := by nlinarith
    exact_mod_cast hn_le
  have hcard_irreg : (#(S.irregularPairs ε' P) : ℝ) ≤ 4 * ε' * (k : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : 0 < n := lt_of_lt_of_le hk_pos hkn
      positivity
    have hlow_sum :
        (#(S.irregularPairs ε' P) : ℝ) * (n : ℝ) ^ 2 ≤
          4 * (k : ℝ) ^ 2 * ∑ AB ∈ S.irregularPairs ε' P, (#AB.1 * #AB.2 : ℝ) := by
      calc (#(S.irregularPairs ε' P) : ℝ) * (n : ℝ) ^ 2
          = ∑ _AB ∈ S.irregularPairs ε' P, (n : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ AB ∈ S.irregularPairs ε' P, (2 * (k : ℝ) * #AB.1) * (2 * (k : ℝ) * #AB.2) := by
            gcongr with AB hAB
            have hmem := S.mem_irregularPairs.1 hAB
            rw [sq]
            exact mul_le_mul (hpart_lower AB.1 hmem.1) (hpart_lower AB.2 hmem.2.1)
              (by positivity) (by positivity)
        _ = 4 * (k : ℝ) ^ 2 * ∑ AB ∈ S.irregularPairs ε' P, (#AB.1 * #AB.2 : ℝ) := by
            rw [mul_sum]
            exact sum_congr rfl fun AB _ ↦ by ring
    exact le_of_mul_le_mul_right (hlow_sum.trans (by
      calc 4 * (k : ℝ) ^ 2 * ∑ AB ∈ S.irregularPairs ε' P, (#AB.1 * #AB.2 : ℝ)
          ≤ 4 * (k : ℝ) ^ 2 * (ε' * (n : ℝ) ^ 2) := by gcongr
        _ = (4 * ε' * (k : ℝ) ^ 2) * (n : ℝ) ^ 2 := by ring)) hn_pos
  have hk_sq : (k : ℝ) ^ 2 ≤ 2 * ((k * (k - 1) : ℕ) : ℝ) := by
    have hk_nat : k * k ≤ 2 * (k * (k - 1)) := by
      have : k ≤ 2 * (k - 1) := by omega
      calc k * k ≤ k * (2 * (k - 1)) := Nat.mul_le_mul_left k this
        _ = 2 * (k * (k - 1)) := by ring
    have hreal : ((k * k : ℕ) : ℝ) ≤ ((2 * (k * (k - 1)) : ℕ) : ℝ) := by exact_mod_cast hk_nat
    push_cast at hreal
    simpa [sq] using hreal
  have h2ε' : 2 * ε' < ε := by dsimp [ε']; linarith
  have hsub_of : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ {A B}, Disjoint A B → (twoGraphColor G₁ G₂).IsRegularPair ε' A B → G.IsUniform ε A B) →
      P.nonUniforms G ε ⊆ S.irregularPairs ε' P := by
    intro G _ himp AB hAB
    rw [P.mk_mem_nonUniforms] at hAB
    rw [S.mem_irregularPairs]
    exact ⟨hAB.1, hAB.2.1, hAB.2.2.1,
      fun hreg ↦ hAB.2.2.2 (himp (P.disjoint hAB.1 hAB.2.1 hAB.2.2.1) hreg)⟩
  have hunif_of : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      P.nonUniforms G ε ⊆ S.irregularPairs ε' P → P.IsUniform G ε := by
    intro G _ hsub
    rw [Finpartition.IsUniform]
    calc (#(P.nonUniforms G ε) : ℝ) ≤ (#(S.irregularPairs ε' P) : ℝ) :=
          Nat.cast_le.2 (card_le_card hsub)
      _ ≤ 4 * ε' * (k : ℝ) ^ 2 := hcard_irreg
      _ = (ε / 2) * (k : ℝ) ^ 2 := by dsimp [ε']; ring
      _ ≤ (ε / 2) * (2 * ((k * (k - 1) : ℕ) : ℝ)) := by gcongr
      _ = (#P.parts * (#P.parts - 1) : ℕ) * ε := by dsimp [k]; push_cast; ring
  exact ⟨hunif_of G₁ (hsub_of G₁ fun hdisj hr ↦
      (isUniform_two_of_isRegularPair G₁ G₂ h2ε' hdisj hr).1),
    hunif_of G₂ (hsub_of G₂ fun hdisj hr ↦
      (isUniform_two_of_isRegularPair G₁ G₂ h2ε' hdisj hr).2)⟩

end TwoColorEquipartition

/-! ### Section 4: Two-Colour Degree Version of Szemerédi's Regularity Lemma -/

section TwoColorDegreeVersion

private lemma one_sub_three_prod_ge {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) : 1 - a - b - c ≤ (1 - a) * (1 - b) * (1 - c) := by
  have h1 : 1 - a - b ≤ (1 - a) * (1 - b) := by nlinarith
  have h2 : 0 ≤ 1 - c := by linarith
  have h3 : (1 - a - b) * (1 - c) ≤ (1 - a) * (1 - b) * (1 - c) :=
    mul_le_mul_of_nonneg_right h1 h2
  have h4 : 1 - a - b - c ≤ (1 - a - b) * (1 - c) := by nlinarith
  exact h4.trans h3

private lemma card_interedges_eq_sum_deg_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    #(G.interedges A B) = ∑ a ∈ A, #(G.neighborFinset a ∩ B) := by
  have hbi : G.interedges A B = A.biUnion fun a ↦
      (G.neighborFinset a ∩ B).map ⟨(a, ·), Prod.mk_right_injective a⟩ := by
    ext ⟨a, b⟩
    simp only [mem_interedges_iff, mem_biUnion, mem_map, mem_inter,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    exact ⟨fun ⟨ha, hb, hadj⟩ ↦ ⟨a, ha, b, ⟨(mem_neighborFinset G a b).2 hadj, hb⟩, rfl, rfl⟩,
      fun ⟨_, ha', _, ⟨hadj, hb'⟩, h1, h2⟩ ↦
        h1 ▸ h2 ▸ ⟨ha', hb', (mem_neighborFinset G _ _).1 hadj⟩⟩
  rw [hbi, card_biUnion]
  · exact sum_congr rfl fun _ _ ↦ card_map _
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases mem_map.1 hx₁ with ⟨_, _, rfl⟩
    rcases mem_map.1 hx₂ with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

private lemma card_badVerts_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) {ε' d : ℝ}
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hd : 0 ≤ d)
    {U : Finset V} (hU : U ∈ P.parts) :
    let sparseGood := P.parts.filter fun W ↦
      U ≠ W ∧ G.IsUniform ε' U W ∧ (G.edgeDensity U W : ℝ) < d + ε'
    let badVerts := U.filter fun v ↦
      (d + 2 * ε') * (Fintype.card V : ℝ) <
        ∑ W ∈ sparseGood, (#(G.neighborFinset v ∩ W) : ℝ)
    (#badVerts : ℝ) < ε' * (#U : ℝ) := by
  intro sparseGood badVerts
  by_contra hge
  push Not at hge
  have hU_ne : U.Nonempty := P.nonempty_of_mem_parts hU
  have hbad_pos : (0 : ℝ) < (#badVerts : ℝ) :=
    (mul_pos hε'0 (Nat.cast_pos.2 hU_ne.card_pos)).trans_le hge
  have hbad_ne : badVerts.Nonempty := card_pos.1 (Nat.cast_pos.1 hbad_pos)
  have hsp_ne : sparseGood.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    obtain ⟨v, hv⟩ := hbad_ne
    have hvlt := (mem_filter.1 hv).2
    rw [hemp, sum_empty] at hvlt
    have hnn : 0 ≤ (d + 2 * ε') * (Fintype.card V : ℝ) := by positivity
    linarith
  have hlow :
      (#badVerts : ℝ) * ((d + 2 * ε') * (Fintype.card V : ℝ)) <
        ∑ v ∈ badVerts, ∑ W ∈ sparseGood, (#(G.neighborFinset v ∩ W) : ℝ) := by
    calc (#badVerts : ℝ) * ((d + 2 * ε') * (Fintype.card V : ℝ))
        = ∑ _v ∈ badVerts, (d + 2 * ε') * (Fintype.card V : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ < ∑ v ∈ badVerts, ∑ W ∈ sparseGood, (#(G.neighborFinset v ∩ W) : ℝ) :=
          sum_lt_sum_of_nonempty hbad_ne fun v hv ↦ (mem_filter.1 hv).2
  have hterm : ∀ W ∈ sparseGood,
      ∑ v ∈ badVerts, (#(G.neighborFinset v ∩ W) : ℝ) <
        (#badVerts : ℝ) * (d + 2 * ε') * (#W : ℝ) := by
    intro W hW
    have hWf := mem_filter.1 hW
    have hW_ne : W.Nonempty := P.nonempty_of_mem_parts hWf.1
    have hbad_ε : (#U : ℝ) * ε' ≤ (#badVerts : ℝ) := by linarith
    have hW_ε : (#W : ℝ) * ε' ≤ (#W : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) hε'1
    have hdiff := hWf.2.2.1 (filter_subset _ _) Subset.rfl hbad_ε hW_ε
    have hdens_bad : (G.edgeDensity badVerts W : ℝ) < d + 2 * ε' := by
      have hup := (abs_sub_lt_iff.1 hdiff).1
      linarith [hWf.2.2.2]
    have hinter_eq :
        ∑ v ∈ badVerts, (#(G.neighborFinset v ∩ W) : ℝ) =
          (#badVerts : ℝ) * (#W : ℝ) * (G.edgeDensity badVerts W : ℝ) := by
      have hreal : (∑ v ∈ badVerts, (#(G.neighborFinset v ∩ W) : ℝ)) =
          (#(G.interedges badVerts W) : ℝ) := by
        exact_mod_cast (card_interedges_eq_sum_deg_inter G badVerts W).symm
      rw [hreal, G.card_mul_card_mul_edgeDensity_real badVerts W]
    rw [hinter_eq]
    have hbw_pos : (0 : ℝ) < (#badVerts : ℝ) * (#W : ℝ) :=
      mul_pos hbad_pos (Nat.cast_pos.2 hW_ne.card_pos)
    calc (#badVerts : ℝ) * (#W : ℝ) * (G.edgeDensity badVerts W : ℝ)
        < (#badVerts : ℝ) * (#W : ℝ) * (d + 2 * ε') := mul_lt_mul_of_pos_left hdens_bad hbw_pos
      _ = (#badVerts : ℝ) * (d + 2 * ε') * (#W : ℝ) := by ring
  have hsum_W_le : (∑ W ∈ sparseGood, (#W : ℝ)) ≤ (Fintype.card V : ℝ) := by
    have hdisj : (sparseGood : Set (Finset V)).PairwiseDisjoint id := fun A hA B hB hab ↦
      P.disjoint (mem_filter.1 hA).1 (mem_filter.1 hB).1 hab
    have hnat : ∑ W ∈ sparseGood, #W ≤ Fintype.card V := by
      have hbi : #(sparseGood.biUnion id) = ∑ W ∈ sparseGood, #W := card_biUnion hdisj
      exact hbi ▸ card_le_univ _
    exact_mod_cast hnat
  have hup : ∑ v ∈ badVerts, ∑ W ∈ sparseGood, (#(G.neighborFinset v ∩ W) : ℝ) <
      (#badVerts : ℝ) * ((d + 2 * ε') * (Fintype.card V : ℝ)) := by
    rw [sum_comm]
    calc ∑ W ∈ sparseGood, ∑ v ∈ badVerts, (#(G.neighborFinset v ∩ W) : ℝ)
        < ∑ W ∈ sparseGood, (#badVerts : ℝ) * (d + 2 * ε') * (#W : ℝ) :=
          sum_lt_sum_of_nonempty hsp_ne hterm
      _ = (#badVerts : ℝ) * (d + 2 * ε') * ∑ W ∈ sparseGood, (#W : ℝ) := by rw [mul_sum]
      _ ≤ (#badVerts : ℝ) * (d + 2 * ε') * (Fintype.card V : ℝ) := by gcongr
      _ = (#badVerts : ℝ) * ((d + 2 * ε') * (Fintype.card V : ℝ)) := by ring
  linarith

private lemma twoColor_degree_regularity_of_one_le.{u} (r₀ : ℕ) {ε d : ℝ}
    (hε : 1 ≤ ε) (hd : 0 < d) :
    ∃ r₁ N₀ : ℕ, r₀ ≤ r₁ ∧ 1 ≤ r₁ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
      ∃ (r : ℕ) (Vfam : Fin r → Finset V)
        (G'₁ G'₂ : SimpleGraph V) (decG'₁ : DecidableRel G'₁.Adj) (decG'₂ : DecidableRel G'₂.Adj)
        (R₁ R₂ : SimpleGraph (Fin r)) (_ : DecidableRel R₁.Adj) (_ : DecidableRel R₂.Adj),
        r₀ ≤ r ∧ r ≤ r₁ ∧ 1 ≤ r ∧
        @IsApproxSubgraph V _ G₁ G'₁ _ decG'₁ (Finset.univ.biUnion Vfam) ε (d + ε) ∧
        @IsApproxSubgraph V _ G₂ G'₂ _ decG'₂ (Finset.univ.biUnion Vfam) ε (d + ε) ∧
        @IsBalancedRegularReduced V r G'₁ decG'₁ Vfam R₁ ε d ∧
        @IsBalancedRegularReduced V r G'₂ decG'₂ Vfam R₂ ε d := by
  let r₁ : ℕ := max r₀ 1
  refine ⟨r₁, r₁, le_max_left r₀ 1, le_max_right r₀ 1, ?_⟩
  intro V _ _ hN₀ G₁ G₂ _ _
  classical
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hN₀ : Fintype.card (Fin r₁) ≤ Fintype.card V)
  let Vfam : Fin r₁ → Finset V := fun i ↦ {emb i}
  have happ : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      IsApproxSubgraph G ⊥ (Finset.univ.biUnion Vfam) ε (d + ε) := by
    intro G _
    refine ⟨bot_le, fun u v hadj ↦ False.elim hadj, ?_, fun v _ ↦ ?_⟩
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans
        (Nat.cast_nonneg _)
    · have hdeg : (G.degree v : ℝ) ≤ Fintype.card V :=
        Nat.cast_le.2 (G.degree_lt_card_verts v).le
      have hsub : (G.degree v : ℝ) - (d + ε) * (Fintype.card V : ℝ) ≤ 0 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
      simpa using hsub
  have hbal : IsBalancedRegularReduced (⊥ : SimpleGraph V) Vfam (⊥ : SimpleGraph (Fin r₁)) ε d :=
    ⟨⟨fun i j hij ↦ disjoint_singleton.2 (emb.injective.ne hij),
      fun i ↦ singleton_nonempty _, fun i u _ v _ hadj ↦ hadj, fun u v hadj ↦ False.elim hadj⟩,
      fun i j ↦ by simp [Vfam], fun i j hadj ↦ False.elim hadj⟩
  exact ⟨r₁, Vfam, ⊥, ⊥, inferInstance, inferInstance, ⊥, ⊥, inferInstance, inferInstance,
    le_max_left r₀ 1, le_rfl, le_max_right r₀ 1, happ G₁, happ G₂, hbal, hbal⟩

private def prunedReduced {V : Type*} {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (Ufam : Fin r → Finset V) (ε' d : ℝ) :
    SimpleGraph (Fin r) where
  Adj a b := a ≠ b ∧ G.IsUniform ε' (Ufam a) (Ufam b) ∧
    d + ε' ≤ (G.edgeDensity (Ufam a) (Ufam b) : ℝ)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, by simpa [G.edgeDensity_comm] using h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def prunedSubgraph {V : Type*} {r : ℕ} (G : SimpleGraph V)
    (Vfam : Fin r → Finset V) (R : SimpleGraph (Fin r)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∃ a b : Fin r, u ∈ Vfam a ∧ v ∈ Vfam b ∧ R.Adj a b
  symm := ⟨fun _ _ ⟨huv, a, b, ha, hb, hab⟩ ↦ ⟨huv.symm, b, a, hb, ha, hab.symm⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

private lemma isApproxSubgraph_pruned {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset V))
    {r k m l' : ℕ} {ε ε' β₁ γ d : ℝ}
    (hε0 : 0 < ε) (h4ε' : 4 * ε' ≤ ε / 16) (hγ : 0 < γ) (hl'_pos : 0 < l') (hk_pos : 0 < k)
    (hk_eq : #P.parts = k) (hm_eq : Fintype.card V / k = m) (hl'P : l' ≤ k)
    (hl'ceil : 8 / ε ≤ (l' : ℝ)) (hk_γ : (k : ℝ) ≤ γ * (Fintype.card V : ℝ))
    (hPeq : P.IsEquipartition)
    (Ufam Vfam : Fin r → Finset V)
    (hUfam_parts : ∀ a, Ufam a ∈ P.parts) (hUfam_inj : Function.Injective Ufam)
    (hVfam_U : ∀ a, Vfam a ⊆ Ufam a)
    (hV'_lower : (1 - (ε / 8 + 2 * ε' + γ)) * (Fintype.card V : ℝ) ≤
      (#(Finset.univ.biUnion Vfam) : ℝ))
    (hbad_le : ∀ a, (#(Finset.univ.filter fun b : Fin r ↦
        b ≠ a ∧ ¬ G.IsUniform ε' (Ufam a) (Ufam b)) : ℝ) ≤ β₁ * (k : ℝ))
    (hclean_mem : ∀ a v, v ∈ Vfam a →
      (∑ W ∈ P.parts.filter (fun W ↦ Ufam a ≠ W ∧ G.IsUniform ε' (Ufam a) W ∧
          (G.edgeDensity (Ufam a) W : ℝ) < d + ε'),
        (#(G.neighborFinset v ∩ W) : ℝ)) ≤ (d + 2 * ε') * (Fintype.card V : ℝ))
    (hβγ_bound : β₁ * (1 + γ) ≤ (17 / 64 : ℝ) * ε)
    (hγ_def : γ = ε / 16) :
    let R := prunedReduced G Ufam ε' d
    let G' := prunedSubgraph G Vfam R
    @IsApproxSubgraph V _ G G' _ (Classical.decRel G'.Adj)
      (Finset.univ.biUnion Vfam) ε (d + ε) := by
  classical
  let R := prunedReduced G Ufam ε' d
  let G' := prunedSubgraph G Vfam R
  let V' := Finset.univ.biUnion Vfam
  let n := Fintype.card V
  let sparseGood := fun U ↦ P.parts.filter fun W ↦
    U ≠ W ∧ G.IsUniform ε' U W ∧ (G.edgeDensity U W : ℝ) < d + ε'
  refine ⟨fun _ _ h ↦ h.1, fun u v ⟨_, a, b, ha, hb, _⟩ ↦
      ⟨mem_biUnion.2 ⟨a, mem_univ _, ha⟩, mem_biUnion.2 ⟨b, mem_univ _, hb⟩⟩, ?_, fun v hv ↦ ?_⟩
  · have hcoeff_V' : ε / 8 + 2 * ε' + γ ≤ ε := by rw [hγ_def]; linarith
    exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hV'_lower
  · obtain ⟨a, _, hva⟩ := mem_biUnion.1 hv
    let lost := G.neighborFinset v \ G'.neighborFinset v
    have hsub_deg : (G.degree v : ℝ) - (G'.degree v : ℝ) = (#lost : ℝ) := by
      have hG'le : G'.neighborFinset v ⊆ G.neighborFinset v := fun w hw ↦
        (mem_neighborFinset G v w).2 ((mem_neighborFinset G' v w).1 hw).1
      have hnat : G.degree v - G'.degree v = #lost := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
          card_sdiff_of_subset hG'le]
      have hle_deg : G'.degree v ≤ G.degree v := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact card_le_card hG'le
      rw [← Nat.cast_sub hle_deg, hnat]
    let badIdx := Finset.univ.filter fun b : Fin r ↦ b ≠ a ∧ ¬ G.IsUniform ε' (Ufam a) (Ufam b)
    have hlost_sub : lost ⊆ (Finset.univ \ V') ∪ Vfam a ∪ badIdx.biUnion Vfam ∪
          ((sparseGood (Ufam a)).biUnion fun W ↦ G.neighborFinset v ∩ W) := by
      intro w hw
      rw [mem_sdiff, mem_neighborFinset, mem_neighborFinset] at hw
      obtain ⟨hvw, hnot⟩ := hw
      by_cases hwV' : w ∈ V'
      · obtain ⟨b, _, hwb⟩ := mem_biUnion.1 hwV'
        by_cases hba : b = a
        · subst hba; exact mem_union_left _ (mem_union_left _ (mem_union_right _ hwb))
        · have hnotR : ¬ R.Adj a b := fun hab ↦ hnot ⟨hvw, a, b, hva, hwb, hab⟩
          by_cases hunif : G.IsUniform ε' (Ufam a) (Ufam b)
          · have hlt : (G.edgeDensity (Ufam a) (Ufam b) : ℝ) < d + ε' := by
              by_contra hge; push Not at hge; exact hnotR ⟨Ne.symm hba, hunif, hge⟩
            exact mem_union_right _ (mem_biUnion.2 ⟨Ufam b, mem_filter.2
              ⟨hUfam_parts b, hUfam_inj.ne (Ne.symm hba), hunif, hlt⟩,
              mem_inter.2 ⟨(mem_neighborFinset G v w).2 hvw, hVfam_U b hwb⟩⟩)
          · exact mem_union_left _ (mem_union_right _
              (mem_biUnion.2 ⟨b, mem_filter.2 ⟨mem_univ _, hba, hunif⟩, hwb⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_sdiff.2 ⟨mem_univ _, hwV'⟩)))
    have hcard_miss : (#(Finset.univ \ V') : ℝ) ≤ (ε / 8 + 2 * ε' + γ) * (n : ℝ) := by
      rw [card_sdiff_of_subset (subset_univ V'), card_univ, Nat.cast_sub (card_le_univ V')]
      linarith
    have hpart_ub : ∀ U ∈ P.parts, #U ≤ m + 1 := fun U hU ↦ by
      simpa [← hm_eq, ← hk_eq, card_univ] using hPeq.card_part_le_average_add_one hU
    have hcard_self : (#(Vfam a) : ℝ) ≤ ((1 : ℝ) / (l' : ℝ) + γ) * (n : ℝ) := by
      have hm1 : (#(Vfam a) : ℝ) ≤ (m : ℝ) + 1 := by
        exact_mod_cast (card_le_card (hVfam_U a)).trans (hpart_ub (Ufam a) (hUfam_parts a))
      have hm_div : (m : ℝ) ≤ (n : ℝ) / (l' : ℝ) := (le_div_iff₀ (Nat.cast_pos.2 hl'_pos)).2 <| by
        exact_mod_cast (Nat.mul_le_mul_left m hl'P).trans
          (hm_eq ▸ Nat.div_mul_le_self n k)
      have h1_le_γn : (1 : ℝ) ≤ γ * (n : ℝ) := le_trans (by exact_mod_cast hk_pos) hk_γ
      calc (#(Vfam a) : ℝ) ≤ (n : ℝ) / (l' : ℝ) + γ * (n : ℝ) := by linarith
        _ = ((1 : ℝ) / (l' : ℝ) + γ) * (n : ℝ) := by ring
    have hcard_bad : (#(badIdx.biUnion Vfam) : ℝ) ≤ β₁ * (1 + γ) * (n : ℝ) := by
      have hbadIdx_le := hbad_le a
      have hsum_V : (#(badIdx.biUnion Vfam) : ℝ) ≤ (#badIdx : ℝ) * ((m : ℝ) + 1) := by
        exact_mod_cast card_biUnion_le.trans <| (sum_le_sum fun b _ ↦
          (card_le_card (hVfam_U b)).trans (hpart_ub (Ufam b) (hUfam_parts b))).trans <|
          by rw [sum_const, smul_eq_mul]
      have hkm_le : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hm_eq ▸ Nat.mul_div_le n k
      have hβ₁_nn : 0 ≤ β₁ := by
        have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk_pos
        exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hbad_le a)) hk0
      calc (#(badIdx.biUnion Vfam) : ℝ) ≤ (#badIdx : ℝ) * ((m : ℝ) + 1) := hsum_V
        _ ≤ (β₁ * (k : ℝ)) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_right hbadIdx_le (by positivity)
        _ = β₁ * ((k : ℝ) * (m : ℝ) + (k : ℝ)) := by ring
        _ ≤ β₁ * ((n : ℝ) + γ * (n : ℝ)) := by gcongr
        _ = β₁ * (1 + γ) * (n : ℝ) := by ring
    have hcard_sparse :
        (#((sparseGood (Ufam a)).biUnion fun W ↦ G.neighborFinset v ∩ W) : ℝ) ≤
          (d + 2 * ε') * (n : ℝ) := by
      have hdisj_sp :
          ((sparseGood (Ufam a)).biUnion fun W ↦ G.neighborFinset v ∩ W).card =
            ∑ W ∈ sparseGood (Ufam a), #(G.neighborFinset v ∩ W) :=
        card_biUnion fun A hA B hB hab ↦
          (P.disjoint (mem_filter.1 hA).1 (mem_filter.1 hB).1 hab).mono
            inter_subset_right inter_subset_right
      rw [hdisj_sp, Nat.cast_sum]
      exact hclean_mem a v hva
    have hl'_bound : (1 : ℝ) / (l' : ℝ) ≤ ε / 8 := by
      have h1 : 8 ≤ ε * (l' : ℝ) := (div_le_iff₀' hε0).1 hl'ceil
      have h2 : 8 * ((1 : ℝ) / (l' : ℝ)) ≤ ε := by
        rw [← div_eq_mul_one_div]
        exact (div_le_iff₀ (Nat.cast_pos.2 hl'_pos)).2 h1
      linarith
    have hunion_real : (#lost : ℝ) ≤ (#(Finset.univ \ V') : ℝ) + (#(Vfam a) : ℝ) +
        (#(badIdx.biUnion Vfam) : ℝ) +
        (#((sparseGood (Ufam a)).biUnion fun W ↦ G.neighborFinset v ∩ W) : ℝ) := by
      exact_mod_cast (card_le_card hlost_sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right
          (card_union_le _ _) _)) _))
    have hcoeff : ε / 8 + 2 * ε' + γ + ((1 : ℝ) / (l' : ℝ) + γ) + β₁ * (1 + γ) + 2 * ε' ≤ ε := by
      rw [hγ_def] at hβγ_bound ⊢
      linarith
    have hlost_bound : (#lost : ℝ) ≤ (d + ε) * (n : ℝ) := by
      calc (#lost : ℝ) ≤ (d + (ε / 8 + 2 * ε' + γ + ((1 : ℝ) / (l' : ℝ) + γ) +
            β₁ * (1 + γ) + 2 * ε')) * (n : ℝ) := by linarith
        _ ≤ (d + ε) * (n : ℝ) := by gcongr
    linarith

private lemma isBalancedRegularReduced_pruned {V : Type*} {r m' : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε ε' d : ℝ}
    (hε'_half : ε' ≤ 1 / 2) (h2ε' : 2 * ε' ≤ ε) (hm'_pos : 0 < m')
    (Ufam Vfam : Fin r → Finset V) (hVfam_disj : Pairwise fun a b ↦ Disjoint (Vfam a) (Vfam b))
    (hVfam_U : ∀ a, Vfam a ⊆ Ufam a) (hVfam_card : ∀ a, #(Vfam a) = m')
    (hm'_half : ∀ a, (1 / 2 : ℝ) * (#(Ufam a) : ℝ) ≤ (m' : ℝ)) :
    let R := prunedReduced G Ufam ε' d
    let G' := prunedSubgraph G Vfam R
    @IsBalancedRegularReduced V r G' (Classical.decRel G'.Adj) Vfam R ε d := by
  classical
  let R := prunedReduced G Ufam ε' d
  let G' := prunedSubgraph G Vfam R
  refine ⟨⟨hVfam_disj, fun a ↦ card_pos.1 (by rw [hVfam_card a]; exact hm'_pos), ?_,
    fun u v ⟨_, a, b, ha, hb, hab⟩ ↦ ⟨a, b, ha, hb, hab⟩⟩,
    fun a b ↦ by rw [hVfam_card a, hVfam_card b], fun a b hab ↦ ?_⟩
  · intro a u hu v hv ⟨_, b, c, hub, hvc, hbc⟩
    have hba : b = a := by_contra fun h ↦ Finset.disjoint_left.1 (hVfam_disj h) hub hu
    have hca : c = a := by_contra fun h ↦ Finset.disjoint_left.1 (hVfam_disj h) hvc hv
    rw [hba, hca] at hbc
    exact R.loopless.irrefl a hbc
  · have hreg_U : G.IsRegularPair' ε' (d + ε') (Ufam a) (Ufam b) := ⟨hab.2.1, hab.2.2⟩
    have hcard_a : (1 / 2 : ℝ) * (#(Ufam a) : ℝ) ≤ (#(Vfam a) : ℝ) := by
      rw [hVfam_card a]; exact hm'_half a
    have hcard_b : (1 / 2 : ℝ) * (#(Ufam b) : ℝ) ≤ (#(Vfam b) : ℝ) := by
      rw [hVfam_card b]; exact hm'_half b
    have hslice := hreg_U.subset_of_card_le (hVfam_U a) (hVfam_U b) (by norm_num)
      hcard_a hcard_b hε'_half
    have hmax_le : max (2 * ε') (ε' / (1 / 2)) ≤ ε := by
      rw [show ε' / (1 / 2) = 2 * ε' by ring, max_self]; exact h2ε'
    exact (hslice.mono hmax_le (by linarith)).congr_adj fun x hx y hy ↦
      ⟨fun hxy ↦ ⟨hxy, a, b, hx, hy, hab⟩, fun hxy ↦ hxy.1⟩

private lemma card_badClusters_le {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (P : Finpartition (Finset.univ : Finset V)) {ε ε' β₁ : ℝ}
    (hε0 : 0 < ε) (hε' : 0 ≤ ε') (hβ₁ : 0 < β₁) (hk_pos : 0 < #P.parts)
    (hPU₁ : P.IsUniform G₁ ε') (hPU₂ : P.IsUniform G₂ ε')
    (hrel : ε' = ε ^ 2 / 64) (hβrel : β₁ = ε / 4) :
    let badPartners : Finset V → Finset (Finset V) := fun U ↦
      P.parts.filter fun W ↦ U ≠ W ∧ (¬ G₁.IsUniform ε' U W ∨ ¬ G₂.IsUniform ε' U W)
    (#(P.parts.filter fun U ↦ β₁ * (#P.parts : ℝ) < (#(badPartners U) : ℝ)) : ℝ) ≤
      (ε / 8) * (#P.parts : ℝ) := by
  classical
  intro badPartners
  let k := #P.parts
  let badPairs : Finset (Finset V × Finset V) := P.nonUniforms G₁ ε' ∪ P.nonUniforms G₂ ε'
  let badClusters := P.parts.filter fun U ↦ β₁ * (k : ℝ) < (#(badPartners U) : ℝ)
  have hsum_badPartners : ∑ U ∈ P.parts, #(badPartners U) = #badPairs := by
    have hfib : ∀ U ∈ P.parts, #(badPartners U) = #(badPairs.filter fun p ↦ p.1 = U) := by
      intro U hU
      refine card_bij (fun W _ ↦ (U, W)) ?_ (fun _ _ _ _ h ↦ congrArg Prod.snd h) ?_
      · intro W hW
        rw [mem_filter] at hW ⊢
        rw [mem_union, P.mk_mem_nonUniforms, P.mk_mem_nonUniforms]
        rcases hW.2.2 with h1 | h2
        · exact ⟨Or.inl ⟨hU, hW.1, hW.2.1, h1⟩, rfl⟩
        · exact ⟨Or.inr ⟨hU, hW.1, hW.2.1, h2⟩, rfl⟩
      · rintro ⟨U', W⟩ hp
        rw [mem_filter] at hp
        rcases hp with ⟨hpU, rfl⟩
        rw [mem_union, P.mk_mem_nonUniforms, P.mk_mem_nonUniforms] at hpU
        rcases hpU with ⟨_, hW, hne, h1⟩ | ⟨_, hW, hne, h2⟩
        · exact ⟨W, mem_filter.2 ⟨hW, hne, Or.inl h1⟩, rfl⟩
        · exact ⟨W, mem_filter.2 ⟨hW, hne, Or.inr h2⟩, rfl⟩
    rw [sum_congr rfl hfib, sum_card_fiberwise_eq_card_filter]
    congr 1
    rw [filter_eq_self]
    intro p hp
    rw [mem_union, P.mk_mem_nonUniforms, P.mk_mem_nonUniforms] at hp
    rcases hp with h1 | h2 <;> [exact h1.1; exact h2.1]
  have hkk1 : ((#P.parts * (#P.parts - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk_nat : #P.parts * (#P.parts - 1) ≤ k * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have : ((#P.parts * (#P.parts - 1) : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast hk_nat
    push_cast at this; simpa [sq] using this
  have hsum_real : (∑ U ∈ P.parts, (#(badPartners U) : ℝ)) ≤ 2 * ε' * (k : ℝ) ^ 2 := by
    have hcast : (∑ U ∈ P.parts, (#(badPartners U) : ℝ)) ≤
        (#(P.nonUniforms G₁ ε') : ℝ) + (#(P.nonUniforms G₂ ε') : ℝ) := by
      rw [← Nat.cast_sum, hsum_badPartners]; exact_mod_cast card_union_le _ _
    linarith [hPU₁.trans (mul_le_mul_of_nonneg_right hkk1 hε'),
      hPU₂.trans (mul_le_mul_of_nonneg_right hkk1 hε')]
  have hmarkov : (#badClusters : ℝ) * (β₁ * (k : ℝ)) ≤ 2 * ε' * (k : ℝ) ^ 2 :=
    calc (#badClusters : ℝ) * (β₁ * (k : ℝ))
        = ∑ _U ∈ badClusters, β₁ * (k : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ U ∈ badClusters, (#(badPartners U) : ℝ) :=
          sum_le_sum fun U hU ↦ (mem_filter.1 hU).2.le
      _ ≤ ∑ U ∈ P.parts, (#(badPartners U) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ 2 * ε' * (k : ℝ) ^ 2 := hsum_real
  have hdiv := (le_div_iff₀ (mul_pos hβ₁ (Nat.cast_pos.2 hk_pos))).2 hmarkov
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk_pos.ne'
  have heq : (2 * ε' * (k : ℝ) ^ 2) / (β₁ * (k : ℝ)) = (ε / 8) * (k : ℝ) := by
    rw [hrel, hβrel]; field_simp [hk_ne, hε0.ne']; ring
  linarith

private lemma card_clean_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (P : Finpartition (Finset.univ : Finset V)) {ε' d : ℝ}
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hd : 0 ≤ d)
    {U : Finset V} (hU : U ∈ P.parts) :
    let sparseGood := fun (G : SimpleGraph V) [DecidableRel G.Adj] ↦ P.parts.filter fun W ↦
      U ≠ W ∧ G.IsUniform ε' U W ∧ (G.edgeDensity U W : ℝ) < d + ε'
    let badVerts := fun (G : SimpleGraph V) [DecidableRel G.Adj] ↦ U.filter fun v ↦
      (d + 2 * ε') * (Fintype.card V : ℝ) <
        ∑ W ∈ sparseGood G, (#(G.neighborFinset v ∩ W) : ℝ)
    (1 - 2 * ε') * (#U : ℝ) ≤ (#(U \ (badVerts G₁ ∪ badVerts G₂)) : ℝ) := by
  intro sparseGood badVerts
  have hb1 := card_badVerts_lt G₁ P hε'0 hε'1 hd hU
  have hb2 := card_badVerts_lt G₂ P hε'0 hε'1 hd hU
  have hclean_nat :
      #U ≤ #(U \ (badVerts G₁ ∪ badVerts G₂)) + (#(badVerts G₁) + #(badVerts G₂)) := by
    have hsub : U ⊆ (U \ (badVerts G₁ ∪ badVerts G₂)) ∪ (badVerts G₁ ∪ badVerts G₂) := fun x hx ↦ by
      by_cases hbx : x ∈ badVerts G₁ ∪ badVerts G₂
      · exact mem_union_right _ hbx
      · exact mem_union_left _ (mem_sdiff.2 ⟨hx, hbx⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  have hclean_real : (#U : ℝ) ≤ (#(U \ (badVerts G₁ ∪ badVerts G₂)) : ℝ) +
      ((#(badVerts G₁) : ℝ) + (#(badVerts G₂) : ℝ)) := by exact_mod_cast hclean_nat
  linarith

private lemma twoColor_degree_regularity_of_lt_one.{u} (r₀ : ℕ) {ε d : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hd : 0 < d) :
    ∃ r₁ N₀ : ℕ, r₀ ≤ r₁ ∧ 1 ≤ r₁ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
      ∃ (r : ℕ) (Vfam : Fin r → Finset V)
        (G'₁ G'₂ : SimpleGraph V) (decG'₁ : DecidableRel G'₁.Adj) (decG'₂ : DecidableRel G'₂.Adj)
        (R₁ R₂ : SimpleGraph (Fin r)) (_ : DecidableRel R₁.Adj) (_ : DecidableRel R₂.Adj),
        r₀ ≤ r ∧ r ≤ r₁ ∧ 1 ≤ r ∧
        @IsApproxSubgraph V _ G₁ G'₁ _ decG'₁ (Finset.univ.biUnion Vfam) ε (d + ε) ∧
        @IsApproxSubgraph V _ G₂ G'₂ _ decG'₂ (Finset.univ.biUnion Vfam) ε (d + ε) ∧
        @IsBalancedRegularReduced V r G'₁ decG'₁ Vfam R₁ ε d ∧
        @IsBalancedRegularReduced V r G'₂ decG'₂ Vfam R₂ ε d := by
  let β₁ : ℝ := ε / 4
  let ε' : ℝ := ε ^ 2 / 64
  let γ : ℝ := ε / 16
  let l' : ℕ := max (2 * max r₀ 1) ⌈8 / ε⌉₊
  have hβ₁ : 0 < β₁ := by dsimp [β₁]; positivity
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  have hε'_le : ε' ≤ 1 / 64 := by dsimp [ε']; nlinarith
  have hε'_le_half : ε' ≤ 1 / 2 := by linarith
  have hε'_le_one : ε' ≤ 1 := by linarith
  have h2ε'_le_ε : 2 * ε' ≤ ε := by dsimp [ε']; nlinarith
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ_lt : γ < 1 / 16 := by dsimp [γ]; linarith
  have hl'_pos : 0 < l' := lt_of_lt_of_le (by omega) (le_max_left _ _)
  obtain ⟨M, N₁, hl'M, hM1, hpart⟩ := exists_equipartition_isUniform_two.{u} hε' l'
  let N₀ : ℕ := max N₁ ⌈(M : ℝ) / γ⌉₊
  refine ⟨M, N₀, (le_trans (by omega : r₀ ≤ 2 * max r₀ 1) (le_max_left _ _)).trans hl'M,
    hM1, ?_⟩
  intro V _ _ hN₀ G₁ G₂ _ _
  classical
  obtain ⟨P, hPeq, hl'P, hPM, hPU₁, hPU₂⟩ := hpart ((le_max_left _ _).trans hN₀) G₁ G₂
  let k : ℕ := #P.parts
  let n : ℕ := Fintype.card V
  let m : ℕ := n / k
  have hk_pos : 0 < k := lt_of_lt_of_le hl'_pos hl'P
  have hk_γ : (k : ℝ) ≤ γ * (n : ℝ) := by
    have hceil : (M : ℝ) / γ ≤ (⌈(M : ℝ) / γ⌉₊ : ℝ) := Nat.le_ceil _
    have hN₀' : (⌈(M : ℝ) / γ⌉₊ : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.2 ((le_max_right N₁ ⌈(M : ℝ) / γ⌉₊).trans hN₀)
    exact (Nat.cast_le.2 hPM).trans ((div_le_iff₀' hγ).1 (hceil.trans hN₀'))
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    have hkR : (k : ℝ) ≤ 0 := by simpa [hn_eq] using hk_γ
    have hkposR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk_pos
    linarith
  have hm_ge_two : 2 ≤ m := by
    have h16 : (k : ℝ) < (n : ℝ) / 16 :=
      hk_γ.trans_lt (by simpa [div_eq_mul_inv, mul_comm] using
        mul_lt_mul_of_pos_right hγ_lt (Nat.cast_pos.2 hn_pos))
    exact (Nat.le_div_iff_mul_le hk_pos).2 (by exact_mod_cast (by linarith : (2 * k : ℝ) ≤ n))
  have hkm_ge : (1 - γ) * (n : ℝ) ≤ (k : ℝ) * (m : ℝ) := by
    have hdm : k * m + n % k = n := Nat.div_add_mod n k
    have hmod : n % k < k := Nat.mod_lt n hk_pos
    have hn_le : (n : ℝ) ≤ (k : ℝ) * (m : ℝ) + (k : ℝ) := by
      exact_mod_cast (by omega : n ≤ k * m + k)
    linarith
  have hpart_bounds : ∀ U ∈ P.parts, m ≤ #U ∧ #U ≤ m + 1 := fun U hU ↦
    ⟨by simpa [m, card_univ] using hPeq.average_le_card_part hU,
      by simpa [m, card_univ] using hPeq.card_part_le_average_add_one hU⟩
  let badPartners : Finset V → Finset (Finset V) := fun U ↦
    P.parts.filter fun W ↦ U ≠ W ∧ (¬ G₁.IsUniform ε' U W ∨ ¬ G₂.IsUniform ε' U W)
  let badClusters : Finset (Finset V) :=
    P.parts.filter fun U ↦ β₁ * (k : ℝ) < (#(badPartners U) : ℝ)
  have hbadClusters_le : (#badClusters : ℝ) ≤ (ε / 8) * (k : ℝ) :=
    card_badClusters_le G₁ G₂ P hε0 hε'.le hβ₁ hk_pos hPU₁ hPU₂ rfl rfl
  let goodClusters : Finset (Finset V) := P.parts \ badClusters
  let r : ℕ := #goodClusters
  have hr_ge : (1 - ε / 8) * (k : ℝ) ≤ (r : ℝ) := by
    have hsub : badClusters ⊆ P.parts := filter_subset _ _
    have hcast : (r : ℝ) = (k : ℝ) - (#badClusters : ℝ) := by
      rw [show r = k - #badClusters from card_sdiff_of_subset hsub,
        Nat.cast_sub (card_le_card hsub)]
    linarith
  have hr_max : max r₀ 1 ≤ r := by
    have hl1 : 2 * ((max r₀ 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (le_max_left (2 * max r₀ 1) ⌈8 / ε⌉₊).trans hl'P
    have hhalf : ((max r₀ 1 : ℕ) : ℝ) ≤ (r : ℝ) :=
      calc ((max r₀ 1 : ℕ) : ℝ) ≤ (1 - ε / 8) * (2 * ((max r₀ 1 : ℕ) : ℝ)) := by nlinarith
        _ ≤ (1 - ε / 8) * (k : ℝ) := mul_le_mul_of_nonneg_left hl1 (by linarith)
        _ ≤ (r : ℝ) := hr_ge
    exact_mod_cast hhalf
  have hgood_ne : goodClusters.Nonempty := card_pos.1 (by omega : 0 < r)
  let sparseGood : (G : SimpleGraph V) → [DecidableRel G.Adj] → Finset V → Finset (Finset V) :=
    fun G _ U ↦ P.parts.filter fun W ↦ U ≠ W ∧ G.IsUniform ε' U W ∧ (G.edgeDensity U W : ℝ) < d + ε'
  let badVerts : (G : SimpleGraph V) → [DecidableRel G.Adj] → Finset V → Finset V :=
    fun G _ U ↦ U.filter fun v ↦
      (d + 2 * ε') * (n : ℝ) < ∑ W ∈ sparseGood G U, (#(G.neighborFinset v ∩ W) : ℝ)
  let clean : Finset V → Finset V := fun U ↦ U \ (badVerts G₁ U ∪ badVerts G₂ U)
  have h4ε'_le : 4 * ε' ≤ ε / 16 := by dsimp [ε']; nlinarith
  let m' : ℕ := goodClusters.inf' hgood_ne (fun U ↦ #(clean U))
  have hm'_ge : (1 - 2 * ε') * (m : ℝ) ≤ (m' : ℝ) := by
    obtain ⟨U₀, hU₀, hU₀_eq⟩ := exists_mem_eq_inf' hgood_ne (fun U ↦ #(clean U))
    have hm'_eq : m' = #(clean U₀) := hU₀_eq
    rw [hm'_eq]
    have hU₀P : U₀ ∈ P.parts := (mem_sdiff.1 hU₀).1
    have hm_le_U₀ : (m : ℝ) ≤ (#U₀ : ℝ) := by exact_mod_cast (hpart_bounds U₀ hU₀P).1
    have h12 : 0 ≤ 1 - 2 * ε' := by linarith
    exact (mul_le_mul_of_nonneg_left hm_le_U₀ h12).trans
      (card_clean_ge G₁ G₂ P hε' hε'_le_one hd.le hU₀P)
  have hm'_half : ∀ U ∈ P.parts, (1 / 2 : ℝ) * (#U : ℝ) ≤ (m' : ℝ) := by
    intro U hU
    have hUm : (#U : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (hpart_bounds U hU).2
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_two
    have h34 : (3 / 4 : ℝ) * (m : ℝ) ≤ (1 - 2 * ε') * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have hm'_pos : 0 < m' := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_two
    have h34 : (3 / 4 : ℝ) * (m : ℝ) ≤ (1 - 2 * ε') * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact Nat.cast_pos.1 (by linarith : (0 : ℝ) < m')
  let eGood : Fin r ≃ goodClusters := goodClusters.equivFin.symm
  let Ufam : Fin r → Finset V := fun a ↦ (eGood a).1
  have hUfam_good : ∀ a : Fin r, Ufam a ∈ goodClusters := fun a ↦ (eGood a).2
  have hUfam_parts : ∀ a : Fin r, Ufam a ∈ P.parts := fun a ↦ (mem_sdiff.1 (hUfam_good a)).1
  have hUfam_inj : Function.Injective Ufam := fun a b hab ↦ eGood.injective (Subtype.ext hab)
  choose Vfam hVfam_sub hVfam_card using fun a : Fin r ↦
    exists_subset_card_eq (inf'_le (fun U ↦ #(clean U)) (hUfam_good a))
  have hVfam_U : ∀ a : Fin r, Vfam a ⊆ Ufam a := fun a ↦ (hVfam_sub a).trans sdiff_subset
  have hVfam_disj : Pairwise (fun a b ↦ Disjoint (Vfam a) (Vfam b)) := fun a b hab ↦
    (P.disjoint (hUfam_parts a) (hUfam_parts b) (hUfam_inj.ne hab)).mono (hVfam_U a) (hVfam_U b)
  let V' : Finset V := Finset.univ.biUnion Vfam
  have hV'_lower : (1 - (ε / 8 + 2 * ε' + γ)) * (n : ℝ) ≤ (#V' : ℝ) := by
    have hV'_card : (#V' : ℝ) = (r : ℝ) * (m' : ℝ) := by
      rw [show V' = Finset.univ.biUnion Vfam from rfl,
        card_biUnion (fun a _ b _ hab ↦ hVfam_disj hab)]
      have hsum : ∑ a : Fin r, #(Vfam a) = ∑ _a : Fin r, m' :=
        sum_congr rfl fun a _ ↦ hVfam_card a
      rw [hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      push_cast; rfl
    have h3 : (1 - ε / 8) * (1 - 2 * ε') * (1 - γ) * (n : ℝ) ≤ (#V' : ℝ) := by
      rw [hV'_card]
      calc (1 - ε / 8) * (1 - 2 * ε') * (1 - γ) * (n : ℝ)
          = (1 - ε / 8) * (1 - 2 * ε') * ((1 - γ) * (n : ℝ)) := by ring
        _ ≤ (1 - ε / 8) * (1 - 2 * ε') * ((k : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hkm_ge (mul_nonneg (by linarith) (by linarith))
        _ = ((1 - ε / 8) * (k : ℝ)) * ((1 - 2 * ε') * (m : ℝ)) := by ring
        _ ≤ (r : ℝ) * (m' : ℝ) :=
            mul_le_mul hr_ge hm'_ge (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)
    have hprod := one_sub_three_prod_ge (a := ε / 8) (b := 2 * ε') (c := γ)
      (by positivity) (by positivity) hγ.le (hγ_lt.le.trans (by norm_num))
    exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans h3
  have hbad_idx_le : ∀ (G : SimpleGraph V) [DecidableRel G.Adj]
      (himp : ∀ a b, b ≠ a → ¬ G.IsUniform ε' (Ufam a) (Ufam b) →
        Ufam b ∈ badPartners (Ufam a)) (a : Fin r),
      (#(Finset.univ.filter fun b : Fin r ↦ b ≠ a ∧ ¬ G.IsUniform ε' (Ufam a) (Ufam b)) : ℝ) ≤
        β₁ * (k : ℝ) := by
    intro G _ himp a
    have hgood_a : Ufam a ∉ badClusters := (mem_sdiff.1 (hUfam_good a)).2
    have hnot_lt : (#(badPartners (Ufam a)) : ℝ) ≤ β₁ * (k : ℝ) :=
      not_lt.1 fun hlt ↦ hgood_a (mem_filter.2 ⟨hUfam_parts a, hlt⟩)
    have hinj_bad : #(Finset.univ.filter fun b : Fin r ↦
        b ≠ a ∧ ¬ G.IsUniform ε' (Ufam a) (Ufam b)) ≤ #(badPartners (Ufam a)) :=
      card_le_card_of_injOn Ufam (fun b hb ↦ by
        rw [Finset.mem_coe, mem_filter] at hb
        exact himp a b hb.2.1 hb.2.2) (fun _ _ _ _ h ↦ hUfam_inj h)
    exact (Nat.cast_le.2 hinj_bad).trans hnot_lt
  have hceil_l' : 8 / ε ≤ (l' : ℝ) :=
    (Nat.le_ceil (8 / ε)).trans (by exact_mod_cast le_max_right (2 * max r₀ 1) ⌈8 / ε⌉₊)
  have hβγ_bound : β₁ * (1 + γ) ≤ (17 / 64 : ℝ) * ε := by dsimp [β₁, γ]; nlinarith
  have hclean_1 : ∀ a v, v ∈ Vfam a →
      (∑ W ∈ sparseGood G₁ (Ufam a), (#(G₁.neighborFinset v ∩ W) : ℝ)) ≤
        (d + 2 * ε') * (n : ℝ) := by
    intro a v hva
    by_contra hlt; push Not at hlt
    exact (mem_sdiff.1 (hVfam_sub a hva)).2
      (mem_union_left _ (mem_filter.2 ⟨hVfam_U a hva, hlt⟩))
  have hclean_2 : ∀ a v, v ∈ Vfam a →
      (∑ W ∈ sparseGood G₂ (Ufam a), (#(G₂.neighborFinset v ∩ W) : ℝ)) ≤
        (d + 2 * ε') * (n : ℝ) := by
    intro a v hva
    by_contra hlt; push Not at hlt
    exact (mem_sdiff.1 (hVfam_sub a hva)).2
      (mem_union_right _ (mem_filter.2 ⟨hVfam_U a hva, hlt⟩))
  have hbad_1 : ∀ a b : Fin r, b ≠ a → ¬ G₁.IsUniform ε' (Ufam a) (Ufam b) →
      Ufam b ∈ badPartners (Ufam a) := fun a b hba hnu ↦
    mem_filter.2 ⟨hUfam_parts b, hUfam_inj.ne hba.symm, Or.inl hnu⟩
  have hbad_2 : ∀ a b : Fin r, b ≠ a → ¬ G₂.IsUniform ε' (Ufam a) (Ufam b) →
      Ufam b ∈ badPartners (Ufam a) := fun a b hba hnu ↦
    mem_filter.2 ⟨hUfam_parts b, hUfam_inj.ne hba.symm, Or.inr hnu⟩
  exact ⟨r, Vfam, prunedSubgraph G₁ Vfam (prunedReduced G₁ Ufam ε' d),
    prunedSubgraph G₂ Vfam (prunedReduced G₂ Ufam ε' d), inferInstance, inferInstance,
    prunedReduced G₁ Ufam ε' d, prunedReduced G₂ Ufam ε' d, inferInstance, inferInstance,
    (le_max_left r₀ 1).trans hr_max, (card_le_card sdiff_subset).trans hPM,
    (le_max_right r₀ 1).trans hr_max,
    isApproxSubgraph_pruned G₁ P hε0 h4ε'_le hγ hl'_pos hk_pos rfl rfl hl'P hceil_l' hk_γ
      hPeq Ufam Vfam hUfam_parts hUfam_inj hVfam_U hV'_lower (hbad_idx_le G₁ hbad_1)
      hclean_1 hβγ_bound rfl,
    isApproxSubgraph_pruned G₂ P hε0 h4ε'_le hγ hl'_pos hk_pos rfl rfl hl'P hceil_l' hk_γ
      hPeq Ufam Vfam hUfam_parts hUfam_inj hVfam_U hV'_lower (hbad_idx_le G₂ hbad_2)
      hclean_2 hβγ_bound rfl,
    isBalancedRegularReduced_pruned G₁ hε'_le_half h2ε'_le_ε hm'_pos Ufam Vfam hVfam_disj
      hVfam_U hVfam_card (fun a ↦ hm'_half _ (hUfam_parts a)),
    isBalancedRegularReduced_pruned G₂ hε'_le_half h2ε'_le_ε hm'_pos Ufam Vfam hVfam_disj
      hVfam_U hVfam_card (fun a ↦ hm'_half _ (hUfam_parts a))⟩

/-- **Two-colour degree version of Szemerédi's regularity lemma.** For every `r₀ : ℕ` and
`ε, d > 0`, there exist `r₁ N₀ : ℕ` (depending only on `r₀, ε, d`) with `r₀ ≤ r₁` and `1 ≤ r₁`
such that for any finite vertex type `V` with `N₀ ≤ Fintype.card V` and any two simple graphs
`G₁, G₂` on `V`, there exist `r` with `r₀ ≤ r ≤ r₁` and `1 ≤ r`, pairwise disjoint equal-size
nonempty clusters `Vfam : Fin r → Finset V`, reduced graphs `R₁, R₂` on `Fin r`, and subgraphs
`G'₁ ≤ G₁`, `G'₂ ≤ G₂` such that for each `i ∈ {1, 2}`, `G'ᵢ` is an `(ε, d + ε)`-approximation
of `Gᵢ` on `Finset.univ.biUnion Vfam` and `Vfam` is a balanced `(ε, d)`-regular `Rᵢ`-partition
for `G'ᵢ`. -/
theorem exists_twoColor_degree_regularity.{u} (r₀ : ℕ) {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d) :
    ∃ r₁ N₀ : ℕ, r₀ ≤ r₁ ∧ 1 ≤ r₁ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
      ∃ (r : ℕ) (Vfam : Fin r → Finset V)
        (G'₁ G'₂ : SimpleGraph V) (decG'₁ : DecidableRel G'₁.Adj) (decG'₂ : DecidableRel G'₂.Adj)
        (R₁ R₂ : SimpleGraph (Fin r)) (_ : DecidableRel R₁.Adj) (_ : DecidableRel R₂.Adj),
        r₀ ≤ r ∧ r ≤ r₁ ∧ 1 ≤ r ∧
        @IsApproxSubgraph V _ G₁ G'₁ _ decG'₁ (Finset.univ.biUnion Vfam) ε (d + ε) ∧
        @IsApproxSubgraph V _ G₂ G'₂ _ decG'₂ (Finset.univ.biUnion Vfam) ε (d + ε) ∧
        @IsBalancedRegularReduced V r G'₁ decG'₁ Vfam R₁ ε d ∧
        @IsBalancedRegularReduced V r G'₂ decG'₂ Vfam R₂ ε d := by
  by_cases hε1 : 1 ≤ ε
  · exact twoColor_degree_regularity_of_one_le.{u} r₀ hε1 hd
  · push Not at hε1
    exact twoColor_degree_regularity_of_lt_one.{u} r₀ hε hε1 hd

end TwoColorDegreeVersion

/-! ### Section 5: Concrete Finite Witnesses on `Fin 4` -/

section Witnesses

private def c4Fin4 : SimpleGraph (Fin 4) where
  Adj u v := (u.val < 2) ≠ (v.val < 2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelC4Fin4Adj : DecidableRel c4Fin4.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((_ < 2) ≠ (_ < 2)))

private def regMatchingFin4 : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private instance instDecidableRelRegMatchingFin4Adj : DecidableRel regMatchingFin4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)))

private def fin4Parts : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}

private lemma c4Fin4_isRegularPair {ε : ℝ} (hε : 0 < ε) :
    c4Fin4.IsRegularPair' ε 1 {0, 1} {2, 3} := by
  have hcomplete : ∀ x ∈ ({0, 1} : Finset (Fin 4)), ∀ y ∈ ({2, 3} : Finset (Fin 4)),
      c4Fin4.Adj x y := by decide
  have hinter0 : c4Fin4.interedges ({0, 1} : Finset (Fin 4)) {2, 3} =
      ({0, 1} : Finset (Fin 4)) ×ˢ ({2, 3} : Finset (Fin 4)) := by decide
  have hed : c4Fin4.edgeDensity {0, 1} {2, 3} = 1 := by
    rw [edgeDensity_def, hinter0]; norm_num
  refine ⟨fun A' hA' B' hB' hAc hBc ↦ ?_, by simp [hed]⟩
  have hA'_ne : A'.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    rw [card_empty, Nat.cast_zero] at hAc
    have hpos : (0 : ℝ) < (#({0, 1} : Finset (Fin 4)) : ℝ) * ε := by positivity
    linarith
  have hB'_ne : B'.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    rw [card_empty, Nat.cast_zero] at hBc
    have hpos : (0 : ℝ) < (#({2, 3} : Finset (Fin 4)) : ℝ) * ε := by positivity
    linarith
  have hinter : c4Fin4.interedges A' B' = A' ×ˢ B' := by
    ext ⟨x, y⟩
    simp only [mem_interedges_iff, mem_product]
    exact ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, hcomplete x (hA' hx) y (hB' hy)⟩⟩
  have hed' : c4Fin4.edgeDensity A' B' = 1 := by
    rw [edgeDensity_def, hinter, card_product, Nat.cast_mul, div_self]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hA'_ne.card_pos.ne')
      (Nat.cast_ne_zero.2 hB'_ne.card_pos.ne')
  simpa [hed, hed'] using hε

private lemma witness_top_c4_fin4_aux {ε : ℝ} (hε : 0 < ε) :
    (⊤ : SimpleGraph (Fin 4)).IsApproxSubgraph c4Fin4 (Finset.univ.biUnion fin4Parts) 0 (1 / 4) ∧
      c4Fin4.IsBalancedRegularReduced fin4Parts (⊤ : SimpleGraph (Fin 2)) ε 1 ∧
      ∀ {d : ℝ}, d < 1 / 4 →
        ¬ (⊤ : SimpleGraph (Fin 4)).IsApproxSubgraph c4Fin4
          (Finset.univ.biUnion fin4Parts) 0 d := by
  have hunion : Finset.univ.biUnion fin4Parts = (Finset.univ : Finset (Fin 4)) := by decide
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨le_top, fun u v _ ↦ ⟨hunion ▸ mem_univ u, hunion ▸ mem_univ v⟩, ?_, ?_⟩
    · rw [hunion, card_univ, Fintype.card_fin]; norm_num
    · intro v _
      have hdeg_top : (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by fin_cases v <;> decide
      have hdeg_c4 : c4Fin4.degree v = 2 := by fin_cases v <;> decide
      rw [hdeg_top, hdeg_c4, Fintype.card_fin]; norm_num
  · refine ⟨⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide,
      fun i ↦ by fin_cases i <;> decide,
      fun i u hu v hv ↦ by
        fin_cases i <;> fin_cases u <;> fin_cases v <;> simp_all [fin4Parts, c4Fin4],
      fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;>
          first
          | exact (by decide : ¬ c4Fin4.Adj _ _) huv |>.elim
          | exact ⟨0, 1, by decide, by decide, by decide⟩
          | exact ⟨1, 0, by decide, by decide, by decide⟩⟩,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> decide, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact c4Fin4_isRegularPair hε
    · exact (c4Fin4_isRegularPair hε).symm
    · exact False.elim (hij rfl)
  · intro d hd happ
    have hdeg := happ.2.2.2 0 (hunion ▸ mem_univ 0)
    have hdeg_top : (⊤ : SimpleGraph (Fin 4)).degree 0 = 3 := by decide
    have hdeg_c4 : c4Fin4.degree 0 = 2 := by decide
    rw [hdeg_top, hdeg_c4, Fintype.card_fin] at hdeg
    norm_num at hdeg
    linarith

/-- **Positive witness on `Fin 4`**: reducing the complete graph `K₄` to `C₄` on `{0, 1}, {2, 3}`
yields a `(0, 1 / 4)`-approximation of `K₄` (sharp in `1 / 4`) and a balanced `(ε, 1)`-regular
`K₂`-partition for every `ε > 0`. -/
theorem witness_top_c4_fin4 {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : SimpleGraph (Fin 4)) (_ : DecidableRel H.Adj) (Vfam : Fin 2 → Finset (Fin 4)),
      Vfam 0 = {0, 1} ∧ Vfam 1 = {2, 3} ∧
      (⊤ : SimpleGraph (Fin 4)).IsApproxSubgraph H (Finset.univ.biUnion Vfam) 0 (1 / 4) ∧
      H.IsBalancedRegularReduced Vfam (⊤ : SimpleGraph (Fin 2)) ε 1 ∧
      ∀ {d : ℝ}, d < 1 / 4 →
        ¬ (⊤ : SimpleGraph (Fin 4)).IsApproxSubgraph H (Finset.univ.biUnion Vfam) 0 d := by
  obtain ⟨h1, h2, h3⟩ := witness_top_c4_fin4_aux hε
  exact ⟨c4Fin4, instDecidableRelC4Fin4Adj, fin4Parts, rfl, rfl, h1, h2, h3⟩

/-- **Two-colour and regularity-threshold witness on `Fin 4`**: on `A = {0, 1}`, `B = {2, 3}`,
the matching `{(0, 2), (1, 3)}` has edge density `1 / 2`, fails `(1 / 2, 1 / 2)`-regularity
(witnessed by `{0}, {2}`), satisfies `(3 / 4, 1 / 2)`-regularity, and with `(⊤, M)` forms a joint
two-colour `(1 / 3, 1 / 2)`-regular reduced witness `(C₄, ⊥)` with `d' = 1 / 4`. -/
theorem witness_matching_twoColor_fin4 :
    ∃ (M H : SimpleGraph (Fin 4)) (_ : DecidableRel M.Adj) (_ : DecidableRel H.Adj)
      (Vfam : Fin 2 → Finset (Fin 4)),
      Vfam 0 = {0, 1} ∧ Vfam 1 = {2, 3} ∧
      (M.edgeDensity {0, 1} {2, 3} : ℝ) = 1 / 2 ∧
      ¬ M.IsRegularPair' (1 / 2) (1 / 2) {0, 1} {2, 3} ∧
      M.IsRegularPair' (3 / 4) (1 / 2) {0, 1} {2, 3} ∧
      ((⊤ : SimpleGraph (Fin 4)).IsApproxSubgraph H (Finset.univ.biUnion Vfam) 0 (1 / 4) ∧
        M.IsApproxSubgraph ⊥ (Finset.univ.biUnion Vfam) 0 (1 / 4) ∧
        H.IsBalancedRegularReduced Vfam (⊤ : SimpleGraph (Fin 2)) (1 / 3) (1 / 2) ∧
        (⊥ : SimpleGraph (Fin 4)).IsBalancedRegularReduced Vfam
          (⊥ : SimpleGraph (Fin 2)) (1 / 3) (1 / 2)) := by
  refine ⟨regMatchingFin4, c4Fin4, instDecidableRelRegMatchingFin4Adj,
    instDecidableRelC4Fin4Adj, fin4Parts, rfl, rfl, ?_⟩
  have hinter : regMatchingFin4.interedges {0, 1} {2, 3} = {(0, 2), (1, 3)} := by decide
  have hed : regMatchingFin4.edgeDensity {0, 1} {2, 3} = 1 / 2 := by
    rw [edgeDensity_def, hinter]; norm_num
  have hunion : Finset.univ.biUnion fin4Parts = (Finset.univ : Finset (Fin 4)) := by decide
  refine ⟨by norm_num [hed], ?_, ?_, ?_⟩
  · intro hreg
    have hunif := hreg.1 (show ({0} : Finset (Fin 4)) ⊆ {0, 1} by decide)
      (show ({2} : Finset (Fin 4)) ⊆ {2, 3} by decide) (by norm_num) (by norm_num)
    have hinter02 : regMatchingFin4.interedges {0} {2} = {(0, 2)} := by decide
    have hed02 : regMatchingFin4.edgeDensity {0} {2} = 1 := by
      rw [edgeDensity_def, hinter02]; norm_num
    rw [hed, hed02] at hunif
    norm_num at hunif
  · refine ⟨fun A' hA' B' hB' hAc hBc ↦ ?_, by norm_num [hed]⟩
    have hA_eq : A' = {0, 1} := eq_of_subset_of_card_le hA' (by
      have h2 : (#({0, 1} : Finset (Fin 4)) : ℝ) = 2 := by norm_num
      have h1 : (1 : ℝ) < (#A' : ℝ) := by linarith
      exact_mod_cast (by exact_mod_cast h1 : 1 < #A'))
    have hB_eq : B' = {2, 3} := eq_of_subset_of_card_le hB' (by
      have h2 : (#({2, 3} : Finset (Fin 4)) : ℝ) = 2 := by norm_num
      have h1 : (1 : ℝ) < (#B' : ℝ) := by linarith
      exact_mod_cast (by exact_mod_cast h1 : 1 < #B'))
    subst hA_eq hB_eq
    norm_num
  · obtain ⟨happ_top, hbal_top, -⟩ := witness_top_c4_fin4_aux (ε := 1 / 3) (by norm_num)
    refine ⟨happ_top, ?_, hbal_top.mono le_rfl (by norm_num), ?_⟩
    · refine ⟨bot_le, fun _ _ h ↦ False.elim h, ?_, ?_⟩
      · rw [hunion, card_univ, Fintype.card_fin]; norm_num
      · intro v _
        have hdeg : regMatchingFin4.degree v = 1 := by fin_cases v <;> decide
        have hbot : (⊥ : SimpleGraph (Fin 4)).degree v = 0 := by simp [degree]
        rw [hdeg, hbot, Fintype.card_fin]; norm_num
    · refine ⟨⟨fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide,
        fun i ↦ by fin_cases i <;> decide, fun _ _ _ _ _ h ↦ h, fun _ _ h ↦ False.elim h⟩,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> decide, fun _ _ h ↦ False.elim h⟩

end Witnesses

end SimpleGraph
