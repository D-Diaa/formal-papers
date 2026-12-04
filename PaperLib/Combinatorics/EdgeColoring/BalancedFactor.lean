module

public import PaperLib.Combinatorics.SimpleGraph.HFactor
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

import Mathlib.Data.Nat.Cast.Field

/-!
# Color-Balanced Edge Labelings, Factor Deviation, and Balanced Factors

This module develops subgraph color counts, balanced edge labelings, and $L^1$ factor deviation for
`SimpleGraph.EdgeLabeling`, formulates the Pardey–Rautenbach balanced perfect matching conjecture
in both $1$-factor and $K_2$-factor forms, and proves concrete $1$-color and $K_4$ exact-balance
base cases and witnesses.

## Main declarations

- **Subgraph color counts**: `SimpleGraph.EdgeLabeling.subgraphColorCount`,
  `SimpleGraph.EdgeLabeling.subgraphColorCount_def`,
  `SimpleGraph.EdgeLabeling.subgraphColorCount_eq_card_edgeFinset`,
  `SimpleGraph.EdgeLabeling.sum_subgraphColorCount_eq_ncard`.
- **Balanced edge labelings**: `SimpleGraph.EdgeLabeling.IsEdgeCountBalanced`,
  `SimpleGraph.EdgeLabeling.isEdgeCountBalanced_def`,
  `SimpleGraph.EdgeLabeling.isEdgeCountBalanced_iff`,
  `SimpleGraph.EdgeLabeling.IsEdgeCountBalanced.ncard_labelGraph_eq`,
  `SimpleGraph.EdgeLabeling.IsEdgeCountBalanced.card_mul_ncard_eq`.
- **Factor deviation**: `SimpleGraph.EdgeLabeling.factorDeviation`,
  `SimpleGraph.EdgeLabeling.factorDeviation_def`,
  `SimpleGraph.EdgeLabeling.factorDeviation_nonneg`,
  `SimpleGraph.EdgeLabeling.factorDeviation_eq_zero_iff`,
  `SimpleGraph.EdgeLabeling.factorDeviation_eq_of_isSpanningHFactor`.
- **Conjecture & witnesses**: `SimpleGraph.BalancedPerfectMatchingConjecture` (Pardey &
  Rautenbach, *Discrete Math.* 345 (2022), 112701),
  `SimpleGraph.balancedPerfectMatchingConjecture_def`,
  `SimpleGraph.balancedPerfectMatchingConjecture_iff`,
  `SimpleGraph.balancedPerfectMatchingConjecture_iff_isSpanningHFactor`,
  `SimpleGraph.EdgeLabeling.factorDeviation_eq_zero_of_unique`,
  `SimpleGraph.EdgeLabeling.factorDeviation_eq_zero_of_isSpanningHFactor_fin_one`,
  `SimpleGraph.exists_isKFactor_one_factorDeviation_eq_zero_fin_one`,
  `SimpleGraph.witness_balanced_top_fin_four`.
-/

public section

open Finset

namespace SimpleGraph

namespace EdgeLabeling

section BalanceAndDeviation

variable {V W K : Type*} {G : SimpleGraph V}

/-- The number of edges of `F : SimpleGraph V` assigned label `i : K` under `C : G.EdgeLabeling K`,
defined as `(F ⊓ C.labelGraph i).edgeSet.ncard`. -/
noncomputable def subgraphColorCount (C : G.EdgeLabeling K) (F : SimpleGraph V) (i : K) : ℕ :=
  (F ⊓ C.labelGraph i).edgeSet.ncard

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.subgraphColorCount`. -/
theorem subgraphColorCount_def (C : G.EdgeLabeling K) (F : SimpleGraph V) (i : K) :
    C.subgraphColorCount F i = (F ⊓ C.labelGraph i).edgeSet.ncard := by
  rfl

/-- On finite edge sets, `C.subgraphColorCount F i` equals `#(F ⊓ C.labelGraph i).edgeFinset`. -/
@[simp]
theorem subgraphColorCount_eq_card_edgeFinset (C : G.EdgeLabeling K) (F : SimpleGraph V) (i : K)
    [Fintype (F ⊓ C.labelGraph i).edgeSet] :
    C.subgraphColorCount F i = #(F ⊓ C.labelGraph i).edgeFinset := by
  rw [subgraphColorCount_def, ← coe_edgeFinset, Set.ncard_coe_finset]

/-- For any spanning subgraph `F ≤ G` on a finite vertex type `V`, summing
`C.subgraphColorCount F i` over a finite label type `K` recovers `F.edgeSet.ncard`. -/
theorem sum_subgraphColorCount_eq_ncard [Finite V] [Fintype K]
    (C : G.EdgeLabeling K) {F : SimpleGraph V} (hFG : F ≤ G) :
    ∑ i : K, C.subgraphColorCount F i = F.edgeSet.ncard := by
  classical
  let s : Finset (Sym2 V) := (Set.toFinite F.edgeSet).toFinset
  let t : K → Finset (Sym2 V) := fun i ↦ (Set.toFinite (F ⊓ C.labelGraph i).edgeSet).toFinset
  have hbi : s = Finset.univ.biUnion t := by
    ext e
    simp only [s, t, Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      edgeSet_inf, Set.mem_inter_iff]
    constructor
    · intro he
      have heG : e ∈ G.edgeSet := edgeSet_mono hFG he
      rw [← C.iSup_labelGraph, edgeSet_iSup, Set.mem_iUnion] at heG
      obtain ⟨i, hi⟩ := heG
      exact ⟨i, he, hi⟩
    · rintro ⟨i, he, -⟩
      exact he
  have hdisj : ((Finset.univ : Finset K) : Set K).Pairwise (fun i j ↦ Disjoint (t i) (t j)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro e hi hj
    simp only [t, Set.Finite.mem_toFinset, edgeSet_inf, Set.mem_inter_iff] at hi hj
    exact Set.disjoint_left.mp (disjoint_edgeSet.mpr (C.pairwise_disjoint_labelGraph hij))
      hi.2 hj.2
  have hcard : #s = ∑ i : K, #(t i) := by
    rw [hbi, Finset.card_biUnion hdisj]
  have hncard_s : F.edgeSet.ncard = #s := by
    rw [← Set.ncard_coe_finset s]
    congr 1
    simp [s]
  have hncard_t : ∀ i : K, C.subgraphColorCount F i = #(t i) := fun i ↦ by
    rw [subgraphColorCount_def, ← Set.ncard_coe_finset (t i)]
    congr 1
    simp [t]
  rw [hncard_s, hcard]
  exact Finset.sum_congr rfl fun i _ ↦ hncard_t i

/-- An edge labeling `C : G.EdgeLabeling K` is **balanced** if all color classes
`C.labelGraph i` have equal `Set.ncard` edge counts. -/
def IsEdgeCountBalanced (C : G.EdgeLabeling K) : Prop :=
  ∀ i j : K, (C.labelGraph i).edgeSet.ncard = (C.labelGraph j).edgeSet.ncard

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsEdgeCountBalanced`. -/
theorem isEdgeCountBalanced_def (C : G.EdgeLabeling K) :
    C.IsEdgeCountBalanced =
      (∀ i j : K, (C.labelGraph i).edgeSet.ncard = (C.labelGraph j).edgeSet.ncard) := by
  rfl

/-- Logical characterization of `SimpleGraph.EdgeLabeling.IsEdgeCountBalanced`. -/
@[simp, grind =]
theorem isEdgeCountBalanced_iff {C : G.EdgeLabeling K} :
    C.IsEdgeCountBalanced ↔
      ∀ i j : K, (C.labelGraph i).edgeSet.ncard = (C.labelGraph j).edgeSet.ncard := by
  rfl

/-- Any two color classes of a balanced edge labeling have equal `Set.ncard` edge counts. -/
theorem IsEdgeCountBalanced.ncard_labelGraph_eq {C : G.EdgeLabeling K}
    (hC : C.IsEdgeCountBalanced) (i j : K) :
    (C.labelGraph i).edgeSet.ncard = (C.labelGraph j).edgeSet.ncard :=
  hC i j

/-- In a balanced edge labeling of a finite graph with a finite label set `K`, every color class
`C.labelGraph i` satisfies `Fintype.card K * (C.labelGraph i).edgeSet.ncard = G.edgeSet.ncard`. -/
theorem IsEdgeCountBalanced.card_mul_ncard_eq [Finite V] [Fintype K] {C : G.EdgeLabeling K}
    (hC : C.IsEdgeCountBalanced) (i : K) :
    Fintype.card K * (C.labelGraph i).edgeSet.ncard = G.edgeSet.ncard := by
  have hsum := C.sum_subgraphColorCount_eq_ncard (F := G) le_rfl
  have hterm : ∀ j : K, C.subgraphColorCount G j = (C.labelGraph i).edgeSet.ncard := fun j ↦ by
    rw [subgraphColorCount_def, inf_eq_right.mpr C.labelGraph_le]
    exact hC j i
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  exact hsum

/-- The $L^1$ color-count deviation of a subgraph `F : SimpleGraph V` under a finite-palette edge
labeling `C : G.EdgeLabeling K`. -/
noncomputable def factorDeviation [Fintype K] (C : G.EdgeLabeling K) (F : SimpleGraph V) : ℝ :=
  ∑ i : K, |(C.subgraphColorCount F i : ℝ) - (F.edgeSet.ncard : ℝ) / Fintype.card K|

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.factorDeviation`. -/
theorem factorDeviation_def [Fintype K] (C : G.EdgeLabeling K) (F : SimpleGraph V) :
    C.factorDeviation F =
      ∑ i : K, |(C.subgraphColorCount F i : ℝ) - (F.edgeSet.ncard : ℝ) / Fintype.card K| := by
  rfl

/-- `EdgeLabeling.factorDeviation` is nonnegative. -/
theorem factorDeviation_nonneg [Fintype K] (C : G.EdgeLabeling K) (F : SimpleGraph V) :
    0 ≤ C.factorDeviation F :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Exact zero `factorDeviation` means every color meets `F` in `F.edgeSet.ncard / |K|` edges. -/
theorem factorDeviation_eq_zero_iff [Fintype K] (C : G.EdgeLabeling K) (F : SimpleGraph V) :
    C.factorDeviation F = 0 ↔
      ∀ i : K, (C.subgraphColorCount F i : ℝ) = (F.edgeSet.ncard : ℝ) / Fintype.card K := by
  rw [factorDeviation_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero]

/-- Rewriting `factorDeviation` of an `H`-factor `F` on finite vertex types in terms of the host
order, pattern order, pattern edge count, and palette size. -/
theorem factorDeviation_eq_of_isSpanningHFactor [Fintype V] [Fintype W] [Fintype K]
    {G F : SimpleGraph V} {H : SimpleGraph W}
    (C : G.EdgeLabeling K) (hF : G.IsSpanningHFactor F H) :
    C.factorDeviation F =
      ∑ i : K, |(C.subgraphColorCount F i : ℝ) -
        ((Fintype.card V : ℝ) * H.edgeSet.ncard) / (Fintype.card W * Fintype.card K)| := by
  rw [factorDeviation_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [ncard_edgeSet_eq_of_isSpanningHFactor hF]
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hW0 | hWpos
  · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
    have hHbot : H = ⊥ := Subsingleton.elim _ _
    simp [hHbot]
  · have hdvd : Fintype.card W ∣ Fintype.card V := hF.card_dvd_card
    rw [Nat.cast_mul, Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hWpos.ne')]
    ring

end BalanceAndDeviation

end EdgeLabeling

section Conjecture

/-- **Pardey–Rautenbach Balanced Perfect Matching Conjecture** (Pardey & Rautenbach,
*Discrete Math.* 345 (2022), 112701): there exists a constant `C ≥ 0` such that for all positive
integers `k, n` and every balanced `k`-edge-labeling `c` of the complete graph on `2 * k * n`
vertices, there exists a `1`-factor `M` of `K_{2kn}` with `c.factorDeviation M ≤ C * k ^ 2`. -/
def BalancedPerfectMatchingConjecture : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 0 < k → 0 < n →
    ∀ c : TopEdgeLabeling (Fin (2 * k * n)) (Fin k), c.IsEdgeCountBalanced →
    ∃ M : SimpleGraph (Fin (2 * k * n)),
      (⊤ : SimpleGraph (Fin (2 * k * n))).IsKFactor M 1 ∧ c.factorDeviation M ≤ C * (k : ℝ) ^ 2

/-- Definitional expansion of `SimpleGraph.BalancedPerfectMatchingConjecture`. -/
theorem balancedPerfectMatchingConjecture_def :
    BalancedPerfectMatchingConjecture =
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 0 < k → 0 < n →
        ∀ c : TopEdgeLabeling (Fin (2 * k * n)) (Fin k), c.IsEdgeCountBalanced →
        ∃ M : SimpleGraph (Fin (2 * k * n)),
          (⊤ : SimpleGraph (Fin (2 * k * n))).IsKFactor M 1 ∧
          c.factorDeviation M ≤ C * (k : ℝ) ^ 2) := by
  rfl

/-- Logical characterization of `SimpleGraph.BalancedPerfectMatchingConjecture`. -/
@[simp, grind =]
theorem balancedPerfectMatchingConjecture_iff :
    BalancedPerfectMatchingConjecture ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 0 < k → 0 < n →
        ∀ c : TopEdgeLabeling (Fin (2 * k * n)) (Fin k), c.IsEdgeCountBalanced →
        ∃ M : SimpleGraph (Fin (2 * k * n)),
          (⊤ : SimpleGraph (Fin (2 * k * n))).IsKFactor M 1 ∧
          c.factorDeviation M ≤ C * (k : ℝ) ^ 2 := by
  rfl

/-- `K₂`-factor formulation of `SimpleGraph.BalancedPerfectMatchingConjecture`, using
`SimpleGraph.IsSpanningHFactor` instead of `SimpleGraph.IsKFactor _ 1`. -/
theorem balancedPerfectMatchingConjecture_iff_isSpanningHFactor :
    BalancedPerfectMatchingConjecture ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 0 < k → 0 < n →
        ∀ c : TopEdgeLabeling (Fin (2 * k * n)) (Fin k), c.IsEdgeCountBalanced →
        ∃ M : SimpleGraph (Fin (2 * k * n)),
          (⊤ : SimpleGraph (Fin (2 * k * n))).IsSpanningHFactor M (⊤ : SimpleGraph (Fin 2)) ∧
          c.factorDeviation M ≤ C * (k : ℝ) ^ 2 := by
  simp_rw [balancedPerfectMatchingConjecture_iff, isSpanningHFactor_top_fin_two_iff_isKFactor_one]

end Conjecture

section Witnesses

/-- Under any `1`-color edge labeling (`[Unique K]`), every spanning subgraph `F ≤ G` has exact
zero `factorDeviation`. -/
theorem EdgeLabeling.factorDeviation_eq_zero_of_unique {V K : Type*} [Finite V] [Unique K]
    {G : SimpleGraph V} (C : G.EdgeLabeling K) {F : SimpleGraph V} (hFG : F ≤ G) :
    C.factorDeviation F = 0 := by
  rw [EdgeLabeling.factorDeviation_eq_zero_iff]
  intro i
  have hsum := C.sum_subgraphColorCount_eq_ncard hFG
  rw [Fintype.sum_unique] at hsum
  have hcard : Fintype.card K = 1 := Fintype.card_unique
  rw [Unique.eq_default i, hsum, hcard, Nat.cast_one, div_one]

/-- Base case `k = 1`: every `H`-factor `F` under a `Fin 1` edge labeling has zero
`factorDeviation`. -/
theorem EdgeLabeling.factorDeviation_eq_zero_of_isSpanningHFactor_fin_one {V W : Type*} [Finite V]
    {G F : SimpleGraph V} {H : SimpleGraph W}
    (C : G.EdgeLabeling (Fin 1)) (hF : G.IsSpanningHFactor F H) :
    C.factorDeviation F = 0 :=
  C.factorDeviation_eq_zero_of_unique hF.le

/-- Unconditional `k = 1` case of the balanced perfect matching conjecture: for every `n > 0` and
every `1`-edge-labeling `c` of `K_{2n}`, some `1`-factor `M` has `c.factorDeviation M = 0`. -/
theorem exists_isKFactor_one_factorDeviation_eq_zero_fin_one (n : ℕ) (hn : 0 < n)
    (c : TopEdgeLabeling (Fin (2 * 1 * n)) (Fin 1)) :
    ∃ M : SimpleGraph (Fin (2 * 1 * n)),
      (⊤ : SimpleGraph (Fin (2 * 1 * n))).IsKFactor M 1 ∧ c.factorDeviation M = 0 := by
  have heven : Even (Fintype.card (Fin (2 * 1 * n))) := by
    rw [Fintype.card_fin]
    exact ⟨n, by ring⟩
  obtain ⟨H, hH⟩ := exists_isKFactorization_top_of_even_card heven
  have hpos : 0 < Fintype.card (Fin (2 * 1 * n)) - 1 := by
    rw [Fintype.card_fin]
    omega
  let M := H ⟨0, hpos⟩
  have hM : (⊤ : SimpleGraph (Fin (2 * 1 * n))).IsKFactor M 1 := hH.isKFactor ⟨0, hpos⟩
  exact ⟨M, hM, c.factorDeviation_eq_zero_of_unique hM.le⟩

/-- Positive balanced witness on `K₄`: partitioning the `6` edges of `⊤ : SimpleGraph (Fin 4)` into
a triangle `{0,1,2}` (color `0`) and a star at `3` (color `1`) yields a balanced `2`-coloring
admitting a `K₂`-factor with exact zero deviation. -/
theorem witness_balanced_top_fin_four :
    ∃ (c : TopEdgeLabeling (Fin 4) (Fin 2)) (M : SimpleGraph (Fin 4)),
      c.IsEdgeCountBalanced ∧
      (⊤ : SimpleGraph (Fin 4)).IsSpanningHFactor M (⊤ : SimpleGraph (Fin 2)) ∧
      c.factorDeviation M = 0 := by
  let c : TopEdgeLabeling (Fin 4) (Fin 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if u = 3 ∨ v = 3 then (1 : Fin 2) else 0)
      (fun u v _ ↦ by simp [or_comm])
  let μ : Fin 4 → Fin 4 := fun i ↦
    if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2
  have hμ : (⊤ : SimpleGraph (Fin 4)).IsOneFactor μ := by
    rw [isOneFactor_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> decide
  let M := hμ.toSimpleGraph
  have hMK : (⊤ : SimpleGraph (Fin 4)).IsKFactor M 1 := hμ.isKFactor_toSimpleGraph
  have hMH : (⊤ : SimpleGraph (Fin 4)).IsSpanningHFactor M (⊤ : SimpleGraph (Fin 2)) :=
    isSpanningHFactor_top_fin_two_iff_isKFactor_one.mpr hMK
  have hc0 : (c.labelGraph 0).edgeSet.ncard = 3 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have hmem : (c.labelGraph 0).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
      ext e
      induction e using Sym2.ind with | _ u v
      rw [mem_edgeFinset, mem_edgeSet, TopEdgeLabeling.labelGraph_adj]
      fin_cases u <;> fin_cases v <;> simp [c, EdgeLabeling.get_mk]
    rw [hmem]
    decide
  have hc1 : (c.labelGraph 1).edgeSet.ncard = 3 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have hmem : (c.labelGraph 1).edgeFinset = {s(0, 3), s(1, 3), s(2, 3)} := by
      ext e
      induction e using Sym2.ind with | _ u v
      rw [mem_edgeFinset, mem_edgeSet, TopEdgeLabeling.labelGraph_adj]
      fin_cases u <;> fin_cases v <;> simp [c, EdgeLabeling.get_mk]
    rw [hmem]
    decide
  have hbal : c.IsEdgeCountBalanced := by
    rw [EdgeLabeling.isEdgeCountBalanced_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hc0, hc1]
  have hM0 : c.subgraphColorCount M 0 = 1 := by
    classical
    rw [EdgeLabeling.subgraphColorCount_eq_card_edgeFinset]
    have hmem : (M ⊓ c.labelGraph 0).edgeFinset = {s(0, 1)} := by
      ext e
      induction e using Sym2.ind with | _ u v
      rw [mem_edgeFinset, mem_edgeSet, inf_adj, IsOneFactor.toSimpleGraph_adj,
        TopEdgeLabeling.labelGraph_adj, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> simp [μ, c, EdgeLabeling.get_mk]
    simp [hmem]
  have hM1 : c.subgraphColorCount M 1 = 1 := by
    classical
    rw [EdgeLabeling.subgraphColorCount_eq_card_edgeFinset]
    have hmem : (M ⊓ c.labelGraph 1).edgeFinset = {s(2, 3)} := by
      ext e
      induction e using Sym2.ind with | _ u v
      rw [mem_edgeFinset, mem_edgeSet, inf_adj, IsOneFactor.toSimpleGraph_adj,
        TopEdgeLabeling.labelGraph_adj, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> simp [μ, c, EdgeLabeling.get_mk]
    simp [hmem]
  have hMtot : M.edgeSet.ncard = 2 := by
    have hsum := c.sum_subgraphColorCount_eq_ncard hMK.le
    rw [Fin.sum_univ_two, hM0, hM1] at hsum
    exact hsum.symm
  have hdev : c.factorDeviation M = 0 := by
    rw [EdgeLabeling.factorDeviation_eq_zero_iff]
    intro i
    fin_cases i
    · norm_num [hM0, hMtot]
    · norm_num [hM1, hMtot]
  exact ⟨c, M, hbal, hMH, hdev⟩

end Witnesses

end SimpleGraph
