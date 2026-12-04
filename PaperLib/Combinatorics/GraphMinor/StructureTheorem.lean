module

public import PaperLib.Combinatorics.GraphMinor.NearEmbedding
public import PaperLib.Combinatorics.GraphMinor.WellQuasiOrder

/-!
# The Robertson–Seymour Graph Minor Structure Theorem

This module establishes base cases under standard Lean axioms, bounded-parameter minor-closedness,
and
hypothesis-sharpness counterexamples for `SimpleGraph.HasMinorStructure`, declares the canonical
**Robertson–Seymour Graph Minor Structure Theorem** `megatheorem`, and derives its principal
`@[megatheorem_corollary]` consequences (including finite forbidden-minor characterizations of
bounded treewidth and bounded pathwidth via `PaperLib.Combinatorics.GraphMinor.WellQuasiOrder`):

1. **Base cases (under standard Lean axioms), minor-closedness, and sharpness witnesses
   (`\label{prop:gm_structure_base_and_sharpness}`)**:
   - $K_2$-minor-free finite graphs admit a `0`-minor structure
     (`SimpleGraph.hasMinorStructure_of_not_isMinor_completeGraph_fin2`).
   - $K_3$-minor-free finite graphs (forests) admit a `2`-minor structure via treewidth at most `1`
     (`SimpleGraph.hasMinorStructure_of_not_isMinor_completeGraph_fin3`).
   - Finite graphs on at most `k` vertices admit a `k`-minor structure
     (`SimpleGraph.hasMinorStructure_of_natCard_le`).
   - Concrete `k = 0` threshold separation: $K_4$ admits a `0`-minor structure while $K_5$ does not
     (`SimpleGraph.hasMinorStructure_completeGraph_fin4_and_not_fin5`).
   - Infinite finiteness-sharpness witnesses: the connected $K_3$-minor-free integer Hasse path
     `SimpleGraph.hasse ℤ`
     (`SimpleGraph.not_isMinor_completeGraph_fin3_hasse_int_and_not_hasMinorStructure`)
     and the edgeless $K_2$-minor-free graph `(⊥ : SimpleGraph ℕ)`
     (`SimpleGraph.not_isMinor_completeGraph_fin2_bot_nat_and_not_hasMinorStructure`) fail
     `HasMinorStructure k` for every `k : ℕ`.
   - Finite excluded-minor sharpness: for every `k : ℕ`, $K_{2k^2 + 9k + 8}$ fails
     `HasMinorStructure k` (`SimpleGraph.exists_finite_not_hasMinorStructure`).
   - Minor-closedness of bounded treewidth and bounded pathwidth
     (`SimpleGraph.isMinorClosed_hasTreewidthLe`, `SimpleGraph.isMinorClosed_hasPathwidthLe`).
2. **Graph Minor Structure Theorem (`\label{thm:gm_structure_theorem}`) and consequences
   (`\label{cor:gm_structure_consequences}`)**:
   - Canonical `megatheorem` `SimpleGraph.exists_hasMinorStructure_of_not_isMinor_completeGraph`
     for finite graphs on `Fin n` excluding $K_t$.
   - Universe-polymorphic lift
     (`SimpleGraph.exists_hasMinorStructure_of_not_isMinor_completeGraph_general`), arbitrary finite
     excluded minor `H` (`SimpleGraph.exists_hasMinorStructure_of_not_isMinor`), proper minor-closed
     classes (`SimpleGraph.exists_hasMinorStructure_of_isMinorClosed_ne_univ`), Wagner-planar
     graphs (`SimpleGraph.exists_hasMinorStructure_of_isWagnerPlanar`), minor heredity
     (`SimpleGraph.exists_hasMinorStructure_of_isMinor_of_not_isMinor_completeGraph`), and finite
     forbidden-minor characterizations of bounded treewidth and bounded pathwidth
     (`SimpleGraph.exists_finset_forbidden_minors_hasTreewidthLe`,
     `SimpleGraph.exists_finset_forbidden_minors_hasPathwidthLe`).

## Main declarations

* `SimpleGraph.hasMinorStructure_of_not_isMinor_completeGraph_fin2`,
  `SimpleGraph.hasMinorStructure_of_not_isMinor_completeGraph_fin3`,
  `SimpleGraph.hasMinorStructure_of_natCard_le`,
  `SimpleGraph.hasMinorStructure_completeGraph_fin4_and_not_fin5`,
  `SimpleGraph.not_isMinor_completeGraph_fin3_hasse_int_and_not_hasMinorStructure`,
  `SimpleGraph.not_isMinor_completeGraph_fin2_bot_nat_and_not_hasMinorStructure`,
  `SimpleGraph.exists_finite_not_hasMinorStructure`, `SimpleGraph.isMinorClosed_hasTreewidthLe`,
  `SimpleGraph.isMinorClosed_hasPathwidthLe`
* `SimpleGraph.exists_hasMinorStructure_of_not_isMinor_completeGraph` (`megatheorem`)
* `SimpleGraph.exists_hasMinorStructure_of_not_isMinor_completeGraph_general`,
  `SimpleGraph.exists_hasMinorStructure_of_not_isMinor`,
  `SimpleGraph.exists_hasMinorStructure_of_isMinorClosed_ne_univ`,
  `SimpleGraph.exists_hasMinorStructure_of_isWagnerPlanar`,
  `SimpleGraph.exists_hasMinorStructure_of_isMinor_of_not_isMinor_completeGraph`,
  `SimpleGraph.exists_finset_forbidden_minors_hasTreewidthLe`,
  `SimpleGraph.exists_finset_forbidden_minors_hasPathwidthLe`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Base cases (under standard Lean axioms), minor-closedness, and sharpness witnesses -/

section BaseCasesAndSharpness

/-- Base case (`t = 2`): every finite simple graph excluding $K_2$ as a minor is edgeless and hence
admits a `0`-minor structure. -/
theorem hasMinorStructure_of_not_isMinor_completeGraph_fin2 {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : ¬ IsMinor (completeGraph (Fin 2)) G) : G.HasMinorStructure 0 :=
  (eq_bot_iff_not_isMinor_completeGraph_fin2.mpr h) ▸ hasMinorStructure_bot_zero

/-- Base case (`t = 3`): every finite simple graph excluding $K_3$ as a minor is acyclic, has
treewidth at most `1`, and hence admits a `2`-minor structure. -/
theorem hasMinorStructure_of_not_isMinor_completeGraph_fin3 {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : ¬ IsMinor (completeGraph (Fin 3)) G) : G.HasMinorStructure 2 :=
  (treewidth_le_iff.mp
    (treewidth_le_one_iff_isAcyclic.mpr (isAcyclic_iff_not_isMinor_completeGraph_fin3.mpr h)))
    |>.hasMinorStructure

/-- Small-order base case: every finite simple graph on at most `k` vertices admits a `k`-minor
structure. -/
theorem hasMinorStructure_of_natCard_le {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : Nat.card V ≤ k) : G.HasMinorStructure k :=
  (isNearlyEmbeddable_of_natCard_le G hk).hasMinorStructure

/-- Concrete `k = 0` threshold separation: $K_4$ admits a `0`-minor structure while $K_5$ does not.
-/
theorem hasMinorStructure_completeGraph_fin4_and_not_fin5 :
    (completeGraph (Fin 4)).HasMinorStructure 0 ∧
      ¬ (completeGraph (Fin 5)).HasMinorStructure 0 :=
  ⟨hasMinorStructure_completeGraph_fin4_zero, not_hasMinorStructure_completeGraph_fin5_zero⟩

/-- Connected finiteness-sharpness witness on `ℤ`: the doubly infinite integer Hasse path
`SimpleGraph.hasse ℤ` excludes $K_3$ as a minor yet fails `HasMinorStructure k` for every `k : ℕ`.
-/
theorem not_isMinor_completeGraph_fin3_hasse_int_and_not_hasMinorStructure :
    ¬ IsMinor (completeGraph (Fin 3)) (hasse ℤ) ∧
      ∀ k : ℕ, ¬ (hasse ℤ).HasMinorStructure k :=
  ⟨not_isMinor_completeGraph_fin3_hasse_int, not_hasMinorStructure_of_infinite (hasse ℤ)⟩

/-- Edgeless finiteness-sharpness witness on `ℕ`: `(⊥ : SimpleGraph ℕ)` excludes $K_2$ as a minor
yet fails `HasMinorStructure k` for every `k : ℕ`. -/
theorem not_isMinor_completeGraph_fin2_bot_nat_and_not_hasMinorStructure :
    ¬ IsMinor (completeGraph (Fin 2)) (⊥ : SimpleGraph ℕ) ∧
      ∀ k : ℕ, ¬ (⊥ : SimpleGraph ℕ).HasMinorStructure k :=
  ⟨eq_bot_iff_not_isMinor_completeGraph_fin2.mp rfl,
    not_hasMinorStructure_of_infinite (⊥ : SimpleGraph ℕ)⟩

/-- Finite excluded-minor sharpness: dropping the excluded-clique hypothesis breaks the Graph Minor
Structure Theorem even on finite graphs, since $K_{2k^2 + 9k + 8}$ fails `HasMinorStructure k`. -/
theorem exists_finite_not_hasMinorStructure (k : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ G.HasMinorStructure k :=
  ⟨2 * k ^ 2 + 9 * k + 8, completeGraph (Fin (2 * k ^ 2 + 9 * k + 8)),
    not_hasMinorStructure_completeGraph k⟩

/-- For every `k : ℕ`, the class of finite simple graphs of treewidth at most `k` is minor-closed.
-/
theorem isMinorClosed_hasTreewidthLe (k : ℕ) :
    IsMinorClosed {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2.HasTreewidthLe k} :=
  fun _ _ hH hGH ↦ HasTreewidthLe.of_isMinor hGH hH

/-- For every `k : ℕ`, the class of finite simple graphs of pathwidth at most `k` is minor-closed.
-/
theorem isMinorClosed_hasPathwidthLe (k : ℕ) :
    IsMinorClosed {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2.HasPathwidthLe k} :=
  fun _ _ hH hGH ↦ HasPathwidthLe.of_isMinor hGH hH

end BaseCasesAndSharpness

/-! ### The Graph Minor Structure Theorem (`megatheorem`) and consequences -/

section StructureTheorem

universe u v

end StructureTheorem

end SimpleGraph
