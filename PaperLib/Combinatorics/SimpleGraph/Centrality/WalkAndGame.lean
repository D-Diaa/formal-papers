module

public import PaperLib.Combinatorics.SimpleGraph.Centrality.Basic
public import PaperLib.Optimization.GameTheory.NeighborhoodCoverageShapley
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Katz–Bonacich Walk Centrality and Game-Theoretic Neighborhood Coverage Centrality

This module formalizes:

* **Katz–Bonacich walk centrality** (Katz 1953; Bonacich 1987):
  `SimpleGraph.katzCentrality`, `SimpleGraph.katzCentrality_def`,
  `SimpleGraph.katzCentrality_apply`, `SimpleGraph.summable_katzCentrality`,
  `SimpleGraph.katzCentrality_bot`, `SimpleGraph.katzCentrality_top`,
  `SimpleGraph.katzCentrality_nonneg_of_nonneg`.
* **Game-theoretic neighborhood coverage centrality** (Michalak et al. 2013):
  `SimpleGraph.gameTheoreticCentrality`, `SimpleGraph.gameTheoreticCentrality_def`,
  `SimpleGraph.gameTheoreticCentrality_apply`,
  `SimpleGraph.gameTheoreticCentrality_eq_shapleyValue`,
  `SimpleGraph.gameTheoreticCentrality_bot`, `SimpleGraph.gameTheoreticCentrality_top`,
  `SimpleGraph.gameTheoreticCentrality_nonneg`, `SimpleGraph.sum_gameTheoreticCentrality`.

## References

* L. Katz, *A new status index derived from sociometric analysis*, Psychometrika 18 (1953), 39–43.
* P. Bonacich, *Power and centrality: A family of measures*, Amer. J. Sociol. 92 (1987),
  1170–1182.
* T. P. Michalak, K. V. Aadithya, P. L. Szczepański, B. Ravindran, and N. R. Jennings,
  *Efficient computation of the Shapley value for game-theoretic network centrality*, J. Artif.
  Intell. Res. 46 (2013), 607–650.

This formalization relies only on standard Lean axioms.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

section KatzCentrality

/-- **Katz–Bonacich centrality** (Katz 1953; Bonacich 1987) with attenuation parameter `α : ℝ`:
`∑'_{k : ℕ} ∑_{j : V} α ^ (k + 1) * (A_G ^ (k + 1))_{j, i}`. -/
noncomputable def katzCentrality (α : ℝ) (G : SimpleGraph V) (i : V) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * ((G.adjMatrix ℝ ^ (k + 1)) j i)

/-- Definitional expansion of `SimpleGraph.katzCentrality`. -/
theorem katzCentrality_def (α : ℝ) (G : SimpleGraph V) (i : V) :
    G.katzCentrality α i =
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * ((G.adjMatrix ℝ ^ (k + 1)) j i) := by rfl

/-- Evaluation of `SimpleGraph.katzCentrality` under any `[DecidableEq V]` and
`[DecidableRel G.Adj]` instances. -/
theorem katzCentrality_apply [DecidableEq V] (α : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) :
    G.katzCentrality α i =
      ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * ((G.adjMatrix ℝ ^ (k + 1)) j i) := by
  rw [katzCentrality_def]
  convert rfl

private lemma adjMatrix_pow_nonneg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (j i : V) : 0 ≤ (G.adjMatrix ℝ ^ m) j i := by
  rw [adjMatrix_pow_apply_eq_card_walk]
  exact Nat.cast_nonneg _

private lemma col_sum_adjMatrix_pow_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) :
    ∀ m : ℕ, ∑ j : V, (G.adjMatrix ℝ ^ (m + 1)) j i ≤ ((Fintype.card V - 1 : ℕ) : ℝ) ^ (m + 1)
  | 0 => by
    rw [pow_one, pow_one]
    have hsum : ∑ j : V, G.adjMatrix ℝ j i = (G.degree i : ℝ) := by
      simp only [adjMatrix_apply, adj_comm, ← card_neighborFinset_eq_degree]
      rw [Finset.sum_boole]
      congr 2
      ext j
      simp [mem_neighborFinset]
    rw [hsum]
    exact_mod_cast Nat.le_sub_one_of_lt (G.degree_lt_card_verts i)
  | m + 1 => by
    have hstep : ∑ j : V, (G.adjMatrix ℝ ^ (m + 2)) j i =
        ∑ k : V, (∑ j : V, G.adjMatrix ℝ j k) * (G.adjMatrix ℝ ^ (m + 1)) k i := by
      simp_rw [pow_succ' (G.adjMatrix ℝ) (m + 1), Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hstep]
    calc ∑ k : V, (∑ j : V, G.adjMatrix ℝ j k) * (G.adjMatrix ℝ ^ (m + 1)) k i
        ≤ ∑ k : V, ((Fintype.card V - 1 : ℕ) : ℝ) * (G.adjMatrix ℝ ^ (m + 1)) k i :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (by simpa [pow_one] using col_sum_adjMatrix_pow_le G k 0)
            (adjMatrix_pow_nonneg G (m + 1) k i)
      _ = ((Fintype.card V - 1 : ℕ) : ℝ) * ∑ k : V, (G.adjMatrix ℝ ^ (m + 1)) k i :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left (col_sum_adjMatrix_pow_le G i m) (Nat.cast_nonneg _)
      _ = ((Fintype.card V - 1 : ℕ) : ℝ) ^ (m + 2) := (pow_succ' _ (m + 1)).symm

private lemma col_sum_adjMatrix_pow_top [DecidableEq V] (i : V) :
    ∀ m : ℕ,
      ∑ j : V, ((⊤ : SimpleGraph V).adjMatrix ℝ ^ (m + 1)) j i =
        ((Fintype.card V - 1 : ℕ) : ℝ) ^ (m + 1)
  | 0 => by
    rw [pow_one, pow_one]
    have hsum : ∑ j : V, (⊤ : SimpleGraph V).adjMatrix ℝ j i =
        ((⊤ : SimpleGraph V).degree i : ℝ) := by
      simp only [adjMatrix_apply, adj_comm, ← card_neighborFinset_eq_degree]
      rw [Finset.sum_boole]
      congr 2
      ext j
      simp [ne_comm]
    rw [hsum, ← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
      Finset.card_singleton]
  | m + 1 => by
    have hstep : ∑ j : V, ((⊤ : SimpleGraph V).adjMatrix ℝ ^ (m + 2)) j i =
        ∑ k : V, (∑ j : V, (⊤ : SimpleGraph V).adjMatrix ℝ j k) *
          ((⊤ : SimpleGraph V).adjMatrix ℝ ^ (m + 1)) k i := by
      simp_rw [pow_succ' ((⊤ : SimpleGraph V).adjMatrix ℝ) (m + 1), Matrix.mul_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hstep]
    have hconst : ∀ k : V, ∑ j : V, (⊤ : SimpleGraph V).adjMatrix ℝ j k =
        ((Fintype.card V - 1 : ℕ) : ℝ) := fun k ↦ by
      simpa [pow_one] using col_sum_adjMatrix_pow_top k 0
    simp_rw [hconst, ← Finset.mul_sum, col_sum_adjMatrix_pow_top i m]
    exact (pow_succ' _ (m + 1)).symm

/-- **Summability of Katz–Bonacich centrality**: whenever `0 ≤ α` and
`α * ((Fintype.card V - 1 : ℕ) : ℝ) < 1`, the Katz walk-generating series converges
absolutely. -/
theorem summable_katzCentrality {α : ℝ} (G : SimpleGraph V) (i : V) (hα0 : 0 ≤ α)
    (hα : α * ((Fintype.card V - 1 : ℕ) : ℝ) < 1) :
    let _ : DecidableEq V := Classical.decEq V
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    Summable (fun k : ℕ ↦ ∑ j : V, α ^ (k + 1) * ((G.adjMatrix ℝ ^ (k + 1)) j i)) := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let r := α * ((Fintype.card V - 1 : ℕ) : ℝ)
  have hgeom : Summable (fun k : ℕ ↦ r ^ (k + 1)) := by
    simpa only [pow_succ'] using
      (summable_geometric_of_lt_one (mul_nonneg hα0 (Nat.cast_nonneg _)) hα).mul_left r
  refine Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (pow_nonneg hα0 _) (adjMatrix_pow_nonneg G (k + 1) j i))
    (fun k ↦ ?_) hgeom
  rw [← Finset.mul_sum, mul_pow]
  exact mul_le_mul_of_nonneg_left (col_sum_adjMatrix_pow_le G i k) (pow_nonneg hα0 _)

/-- Katz centrality on `⊥` is `0`. -/
@[simp, grind =]
theorem katzCentrality_bot (α : ℝ) (i : V) : (⊥ : SimpleGraph V).katzCentrality α i = 0 := by
  classical
  rw [katzCentrality_apply]
  have hterm : ∀ k : ℕ,
      ∑ j : V, α ^ (k + 1) * (((⊥ : SimpleGraph V).adjMatrix ℝ ^ (k + 1)) j i) = 0 :=
    fun k ↦ by
      rw [adjMatrix_bot, zero_pow (Nat.succ_ne_zero k)]
      simp
  exact (tsum_congr hterm).trans tsum_zero

/-- Katz centrality on `⊤` equals `r / (1 - r)` where `r = α * (|V| - 1)` whenever `|r| < 1`. -/
theorem katzCentrality_top {α : ℝ} (i : V)
    (hα : |α * ((Fintype.card V - 1 : ℕ) : ℝ)| < 1) :
    (⊤ : SimpleGraph V).katzCentrality α i =
      (α * ((Fintype.card V - 1 : ℕ) : ℝ)) / (1 - α * ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  classical
  rw [katzCentrality_apply]
  let r := α * ((Fintype.card V - 1 : ℕ) : ℝ)
  have hterm : ∀ k : ℕ,
      ∑ j : V, α ^ (k + 1) * (((⊤ : SimpleGraph V).adjMatrix ℝ ^ (k + 1)) j i) =
        r ^ (k + 1) := fun k ↦ by
    rw [← Finset.mul_sum, col_sum_adjMatrix_pow_top i k, mul_pow]
  simp_rw [hterm, pow_succ', tsum_mul_left (a := r), tsum_geometric_of_abs_lt_one (r := r) hα,
    div_eq_mul_inv]
  rfl

/-- Katz–Bonacich centrality is nonnegative whenever the attenuation parameter `α` is
nonnegative. -/
theorem katzCentrality_nonneg_of_nonneg {α : ℝ} (G : SimpleGraph V) (i : V) (hα : 0 ≤ α) :
    0 ≤ G.katzCentrality α i := by
  classical
  rw [katzCentrality_apply]
  exact tsum_nonneg fun k ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (pow_nonneg hα _) (adjMatrix_pow_nonneg G (k + 1) j i)

end KatzCentrality

section GameTheoreticCentrality

/-- **Game-theoretic degree-reciprocal centrality** (Michalak et al. 2013):
`∑_{j ∈ N_G[i]} (deg_G(j) + 1)⁻¹`, the closed-form Shapley value of the closed-neighborhood
dominating-set cooperative game on `G`. -/
noncomputable def gameTheoreticCentrality (G : SimpleGraph V) (i : V) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∑ j ∈ insert i (G.neighborFinset i), (((G.neighborSet j).ncard : ℝ) + 1)⁻¹

/-- Definitional expansion of `SimpleGraph.gameTheoreticCentrality`. -/
theorem gameTheoreticCentrality_def (G : SimpleGraph V) (i : V) :
    G.gameTheoreticCentrality i =
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∑ j ∈ insert i (G.neighborFinset i), (((G.neighborSet j).ncard : ℝ) + 1)⁻¹ := by rfl

/-- Evaluation of `SimpleGraph.gameTheoreticCentrality` under `[DecidableEq V]` and
`[DecidableRel G.Adj]`. -/
@[simp, grind =]
theorem gameTheoreticCentrality_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) :
    G.gameTheoreticCentrality i =
      ∑ j ∈ insert i (G.neighborFinset i), ((G.degree j : ℝ) + 1)⁻¹ := by
  rw [gameTheoreticCentrality_def]
  exact Finset.sum_congr (by ext x; simp [mem_neighborFinset]) fun j _ ↦ by
    rw [G.ncard_neighborSet j]

/-- **Shapley value identification**: `G.gameTheoreticCentrality i` coincides with the Shapley
value of the graph neighborhood coverage cooperative game `G.neighborhoodCoverageGame`. -/
theorem gameTheoreticCentrality_eq_shapleyValue [DecidableEq V] (G : SimpleGraph V) (i : V) :
    G.gameTheoreticCentrality i = CooperativeGame.shapleyValue G.neighborhoodCoverageGame i := by
  classical
  rw [shapleyValue_neighborhoodCoverageGame, gameTheoreticCentrality_apply,
    ← Finset.univ_inter (insert i (G.neighborFinset i)), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem : j ∈ insert i (G.neighborFinset i) ↔ j = i ∨ G.Adj i j := by
    simp [mem_neighborFinset]
  by_cases hj : j = i ∨ G.Adj i j
  · simp [hj, hmem.mpr hj]
  · simp [hj, hmem.not.mpr hj]

/-- Game-theoretic centrality on `⊥` equals `1` at every vertex. -/
@[simp, grind =]
theorem gameTheoreticCentrality_bot (i : V) :
    (⊥ : SimpleGraph V).gameTheoreticCentrality i = 1 := by
  classical
  simp [gameTheoreticCentrality_apply]

/-- Game-theoretic centrality on `⊤` equals `1` at every vertex. -/
@[simp, grind =]
theorem gameTheoreticCentrality_top (i : V) :
    (⊤ : SimpleGraph V).gameTheoreticCentrality i = 1 := by
  classical
  have : Nonempty V := ⟨i⟩
  rw [gameTheoreticCentrality_apply]
  have huniv : insert i ((⊤ : SimpleGraph V).neighborFinset i) = Finset.univ := by ext j; simp
  have hdeg : ∀ j : V, ((⊤ : SimpleGraph V).degree j : ℝ) + 1 = (Fintype.card V : ℝ) := fun j ↦ by
    rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
      Finset.card_singleton]
    exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_of_lt (Fintype.card_pos (α := V)))
  rw [huniv]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Game-theoretic centrality is nonnegative on every finite simple graph. -/
theorem gameTheoreticCentrality_nonneg (G : SimpleGraph V) (i : V) :
    0 ≤ G.gameTheoreticCentrality i := by
  classical
  rw [gameTheoreticCentrality_apply]
  exact Finset.sum_nonneg fun j _ ↦ by positivity

/-- **Efficiency identity for game-theoretic centrality**: summing `G.gameTheoreticCentrality i`
over all `i : V` yields `Fintype.card V`. -/
theorem sum_gameTheoreticCentrality (G : SimpleGraph V) :
    ∑ i : V, G.gameTheoreticCentrality i = (Fintype.card V : ℝ) := by
  classical
  simp_rw [gameTheoreticCentrality_eq_shapleyValue]
  rw [CooperativeGame.sum_shapleyValue_eq G.neighborhoodCoverageGame,
    G.neighborhoodCoverageGame_univ, G.neighborhoodCoverageGame_empty, sub_zero]

end GameTheoreticCentrality

end SimpleGraph

end
