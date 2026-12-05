module

public import PaperLib.Combinatorics.StructuralDecomposition.ObliviousRouting.RegionGrowing
public import PaperLib.Combinatorics.StructuralDecomposition.ObliviousRouting.RackeTransport

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Balanced Cluster Partition for Harrelson–Hildrum–Rao Routing

This module formalizes the foundational cluster-partition machinery and Step 1 (balanced
minimum-cut partition) of the Harrelson–Hildrum–Rao (`[HHR03]`) cluster decomposition on
finite simple graphs `G : SimpleGraph V`.

Given a connected cluster `C : Finset V` with `2 ≤ C.card`, choosing a partition `P₀` of `C`
that minimizes `twoCut G C P` subject to `4 * A.card ≤ 3 * C.card` for all `A ∈ P₀` yields an
internal cut-degree weight `nu0` satisfying
`∑ u ∈ T, nu0 u ≤ 2 * |∂_{G[C]} T|` for all `T ⊆ C` with `4 * T.card ≤ 3 * C.card`.

## Main definitions

- `PaperLib.SimpleGraph.hhrLog`, `PaperLib.SimpleGraph.hhrM0`, `PaperLib.SimpleGraph.hhrAlpha`:
  logarithmic scale and scaling constants for HHR cluster decompositions.
- `PaperLib.SimpleGraph.bWeight`: external boundary degree of a vertex with respect to a cluster.
- `PaperLib.SimpleGraph.IsPartition`, `PaperLib.SimpleGraph.mergePartition`,
  `PaperLib.SimpleGraph.splitPartition`: finite cluster partitions and merge/split operations.
- `PaperLib.SimpleGraph.twoCut`: twice the number of internal cut edges of a partition inside
  `G[C]`.
- `PaperLib.SimpleGraph.BalancedCutWitness`: Step 1 witness packaging a `(3 / 4)`-balanced
  partition of `C` and its internal cut-degree weight `nu0`.

## Main results

- `PaperLib.SimpleGraph.twoCut_mergePartition_add`: exact `twoCut` identity for merging a subset
  `T ⊆ C` into a partition.
- `PaperLib.SimpleGraph.twoCut_splitPartition`: exact `twoCut` identity for splitting a part `B`
  into `S` and `B \ S`.
- `PaperLib.SimpleGraph.exists_balancedCutWitness`: every connected cluster `C` with
  `2 ≤ C.card` admits a `BalancedCutWitness G C`.

## References

- C. Harrelson, K. Hildrum, and S. Rao, *A polynomial-time tree decomposition to minimize
  congestion*, Proc. 15th Annual ACM Symposium on Parallelism in Algorithms and Architectures
  (SPAA), 2003, pp. 34–43, `doi:10.1145/777412.777419`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset Function
open scoped BigOperators

/-! ### 1. Constants and Elementary Logarithm Inequalities -/

section Constants

/-- Universal logarithmic scale `log (4 * n ^ 3)` for HHR cluster potentials. -/
@[expose] noncomputable def hhrLog (n : ℕ) : ℝ := Real.log (4 * (n : ℝ) ^ 3)

/-- Potential penalty constant `M₀ = 4 * log (4 * n ^ 3)`. -/
@[expose] noncomputable def hhrM0 (n : ℕ) : ℝ := 4 * hhrLog n

theorem hhrM0_eq (n : ℕ) : hhrM0 n = 4 * hhrLog n := rfl

/-- Cut-expansion constant `α = 1 / (48 * log (4 * n ^ 3))`. -/
@[expose] noncomputable def hhrAlpha (n : ℕ) : ℝ := 1 / (48 * hhrLog n)

theorem hhrAlpha_eq (n : ℕ) : hhrAlpha n = 1 / (48 * hhrLog n) := rfl

/-- For `2 ≤ n`, `3 < hhrLog n`. -/
theorem three_lt_hhrLog {n : ℕ} (hn : 2 ≤ n) : (3 : ℝ) < hhrLog n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hexp3 : Real.exp 3 < 32 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    nlinarith [sq_nonneg (Real.exp 1)]
  have h32 : (32 : ℝ) ≤ 4 * (n : ℝ) ^ 3 := by
    have : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    exact_mod_cast (by omega : 32 ≤ 4 * n ^ 3)
  have hlt : Real.exp 3 < 4 * (n : ℝ) ^ 3 := lt_of_lt_of_le hexp3 h32
  have := Real.log_lt_log (Real.exp_pos 3) hlt
  rwa [Real.log_exp] at this

/-- For `2 ≤ n`, `0 < hhrLog n`. -/
theorem hhrLog_pos {n : ℕ} (hn : 2 ≤ n) : 0 < hhrLog n :=
  lt_trans (by norm_num) (three_lt_hhrLog hn)

/-- For `2 ≤ n`, `0 < hhrAlpha n`. -/
theorem hhrAlpha_pos {n : ℕ} (hn : 2 ≤ n) : 0 < hhrAlpha n := by
  unfold hhrAlpha; exact div_pos one_pos (mul_pos (by norm_num) (hhrLog_pos hn))

/-- For `2 ≤ n`, `hhrLog n ≤ 4 * Real.log (n + 2)`. -/
theorem hhrLog_le_four_log {n : ℕ} (hn : 2 ≤ n) :
    hhrLog n ≤ 4 * Real.log ((n : ℝ) + 2) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hle : 4 * (n : ℝ) ^ 3 ≤ ((n : ℝ) + 2) ^ 4 := by nlinarith [sq_nonneg (n : ℝ)]
  calc hhrLog n = Real.log (4 * (n : ℝ) ^ 3) := rfl
    _ ≤ Real.log (((n : ℝ) + 2) ^ 4) := Real.log_le_log (by positivity) hle
    _ = 4 * Real.log ((n : ℝ) + 2) := by rw [Real.log_pow]; norm_num

end Constants

/-! ### 2. Boundary Weights, Partitions, and Two-Cut Identities -/

section BoundaryWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- External boundary degree of vertex `u` with respect to cluster `C`. -/
@[expose] def bWeight (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (u : V) : ℝ :=
  ((G.neighborFinset u \ C).card : ℝ)

theorem bWeight_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (u : V) :
    0 ≤ bWeight G C u := Nat.cast_nonneg _

theorem bWeight_eq (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (u : V) :
    bWeight G C u = ((G.neighborFinset u \ C).card : ℝ) := rfl

@[simp] theorem bWeight_univ (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    bWeight G Finset.univ u = 0 := by simp [bWeight]

/-- Summing `bWeight G C` over `C` recovers the cardinality of `G.edgeBoundaryFinset C`. -/
theorem sum_bWeight_eq_card_edgeBoundaryFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) :
    ∑ u ∈ C, bWeight G C u = ((G.edgeBoundaryFinset C).card : ℝ) := by
  simp only [bWeight, ← Nat.cast_sum, card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]

/-- Splitting the global boundary of `S ⊆ C` into external boundary of `C` plus internal
boundary inside `G[C]`. -/
theorem card_edgeBoundaryFinset_subset_split (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C : Finset V} (hSC : S ⊆ C) :
    ((G.edgeBoundaryFinset S).card : ℝ) =
      (∑ u ∈ S, bWeight G C u) + (((restrictGraph G C).edgeBoundaryFinset S).card : ℝ) := by
  simp only [bWeight, card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff,
    ← Nat.cast_sum, ← Nat.cast_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huC : u ∈ C := hSC hu
  have hdisj : Disjoint (G.neighborFinset u \ C) ((restrictGraph G C).neighborFinset u \ S) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvC : v ∉ C := (Finset.mem_sdiff.mp hv1).2
    have hadj : (restrictGraph G C).Adj u v :=
      (mem_neighborFinset _ u v).mp (Finset.mem_sdiff.mp hv2).1
    exact hvC hadj.2.1
  have hunion : G.neighborFinset u \ S =
      (G.neighborFinset u \ C) ∪ ((restrictGraph G C).neighborFinset u \ S) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_neighborFinset, restrictGraph_adj]
    constructor
    · intro ⟨huv, hvS⟩
      by_cases hvC : v ∈ C
      · exact Or.inr ⟨⟨huC, hvC, huv⟩, hvS⟩
      · exact Or.inl ⟨huv, hvC⟩
    · rintro (⟨huv, hvC⟩ | ⟨⟨_, _, huv⟩, hvS⟩)
      · exact ⟨huv, fun hvS ↦ hvC (hSC hvS)⟩
      · exact ⟨huv, hvS⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- For `B ⊆ C` and `u ∈ B`, `bWeight G B u` splits into `bWeight G C u` plus neighbors of `u`
in `C \ B`. -/
theorem bWeight_subset_split (G : SimpleGraph V) [DecidableRel G.Adj] {B C : Finset V}
    (hBC : B ⊆ C) (u : V) :
    bWeight G B u = bWeight G C u + ((G.neighborFinset u ∩ (C \ B)).card : ℝ) := by
  simp only [bWeight, ← Nat.cast_add]
  congr 1
  have hdisj : Disjoint (G.neighborFinset u \ C) (G.neighborFinset u ∩ (C \ B)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).2).1
  have hunion : G.neighborFinset u \ B =
      (G.neighborFinset u \ C) ∪ (G.neighborFinset u ∩ (C \ B)) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Connectedness of `G` implies every proper nonempty subset has at least one boundary edge. -/
theorem one_le_card_edgeBoundaryFinset_of_ssubset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {S : Finset V} (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    1 ≤ (G.edgeBoundaryFinset S).card := by
  obtain ⟨u, hu⟩ := hSne
  have hcompl : (Sᶜ).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
    exact hSuniv h
  obtain ⟨v, hv⟩ := hcompl
  obtain ⟨w⟩ := hconn.preconnected u v
  have hex : ∃ a ∈ S, ∃ b ∈ Sᶜ, G.Adj a b := by
    induction w with
    | nil => exact (Finset.mem_compl.mp hv hu).elim
    | @cons x y z hxy w' ih =>
      by_cases hy : y ∈ S
      · exact ih hy hv
      · exact ⟨x, hu, y, Finset.mem_compl.mpr hy, hxy⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hex
  exact Finset.card_pos.mpr ⟨s(a, b), sym2_mem_edgeBoundaryFinset_iff.mpr
    ⟨hab, Or.inl ⟨ha, Finset.mem_compl.mp hb⟩⟩⟩

/-- Boundary size of any subset is at most `|S| * |V|`. -/
theorem card_edgeBoundaryFinset_le_card_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    (G.edgeBoundaryFinset S).card ≤ S.card * Fintype.card V := by
  rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
  calc ∑ u ∈ S, (G.neighborFinset u \ S).card
      ≤ ∑ _u ∈ S, Fintype.card V :=
        Finset.sum_le_sum fun u _ ↦ Finset.card_le_univ _
    _ = S.card * Fintype.card V := by simp

/-- For any subset `S` and `B`, `W_S * |B| ≤ |V| ^ 3 < 4 * |V| ^ 3` when `2 ≤ |V|`. -/
theorem card_edgeBoundaryFinset_mul_le_cube (G : SimpleGraph V) [DecidableRel G.Adj]
    (S B : Finset V) :
    ((G.edgeBoundaryFinset S).card : ℝ) * (B.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
  have h1 : ((G.edgeBoundaryFinset S).card : ℝ) ≤ (S.card : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast card_edgeBoundaryFinset_le_card_mul G S
  have hS : (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ S
  have hB : (B.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ B
  have h2 : ((G.edgeBoundaryFinset S).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have h3 : ((G.edgeBoundaryFinset S).card : ℝ) * (B.card : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ) :=
    mul_le_mul h2 hB (Nat.cast_nonneg _) (sq_nonneg _)
  linarith [show (Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ) = (Fintype.card V : ℝ) ^ 3 by ring]

end BoundaryWeights

section PurePartitions

variable {V : Type*} [DecidableEq V]

/-- `IsPartition C P` means `P` is a finite partition of `C` into nonempty subsets. -/
@[expose] def IsPartition (C : Finset V) (P : Finset (Finset V)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = C

theorem IsPartition.subset {C : Finset V} {P : Finset (Finset V)} (hP : IsPartition C P)
    {A : Finset V} (hA : A ∈ P) : A ⊆ C := by
  rw [← hP.2.2]
  exact Finset.subset_biUnion_of_mem id hA

theorem IsPartition.exists_unique_mem {C : Finset V} {P : Finset (Finset V)}
    (hP : IsPartition C P) {u : V} (hu : u ∈ C) :
    ∃! A, A ∈ P ∧ u ∈ A := by
  rw [← hP.2.2, Finset.mem_biUnion] at hu
  obtain ⟨A, hAP, huA⟩ := hu
  refine ⟨A, ⟨hAP, huA⟩, fun B ⟨hBP, huB⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hP.2.1 hBP hAP hne) huB huA

theorem IsPartition.sum_biUnion {α : Type*} [AddCommMonoid α] {C : Finset V}
    {P : Finset (Finset V)} (hP : IsPartition C P) (f : V → α) :
    ∑ A ∈ P, ∑ u ∈ A, f u = ∑ u ∈ C, f u := by
  rw [← hP.2.2, Finset.sum_biUnion hP.2.1]; rfl

/-- The discrete singleton partition of `C`. -/
@[expose] def singletonPartition (C : Finset V) : Finset (Finset V) :=
  C.image fun v ↦ ({v} : Finset V)

theorem isPartition_singletonPartition (C : Finset V) :
    IsPartition C (singletonPartition C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨v, _, rfl⟩
    exact Finset.singleton_nonempty v
  · intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨v, _, rfl⟩
    have huv : u ≠ v := fun h ↦ hne (h ▸ rfl)
    exact Finset.disjoint_singleton.mpr huv
  · ext x
    simp [singletonPartition]

/-- Merging a nonempty subset `T ⊆ C` into a partition `P` of `C`. -/
@[expose] def mergePartition (P : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  insert T ((P.image fun A ↦ A \ T).filter Finset.Nonempty)

theorem mergePartition_eq (P : Finset (Finset V)) (T : Finset V) :
    mergePartition P T = insert T ((P.image fun A ↦ A \ T).filter Finset.Nonempty) := rfl

theorem isPartition_mergePartition {C : Finset V} {P : Finset (Finset V)} (hP : IsPartition C P)
    {T : Finset V} (hTne : T.Nonempty) (hTC : T ⊆ C) :
    IsPartition C (mergePartition P T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact hTne
    · exact (Finset.mem_filter.mp hA').2
  · intro A hA B hB hne
    rcases Finset.mem_insert.mp hA with rfl | hA' <;>
      rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact (hne rfl).elim
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp hB').1 with ⟨B₀, _, rfl⟩
      exact Finset.disjoint_sdiff
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp hA').1 with ⟨A₀, _, rfl⟩
      exact Finset.sdiff_disjoint
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp hA').1 with ⟨A₀, hA₀, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hB').1 with ⟨B₀, hB₀, rfl⟩
      have hAB : A₀ ≠ B₀ := fun h ↦ hne (h ▸ rfl)
      exact (hP.2.1 hA₀ hB₀ hAB).mono Finset.sdiff_subset Finset.sdiff_subset
  · ext x
    simp only [mergePartition, Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_image]
    constructor
    · rintro ⟨A, rfl | ⟨⟨A₀, hA₀, rfl⟩, _⟩, hx⟩
      · exact hTC hx
      · exact hP.subset hA₀ (Finset.mem_sdiff.mp hx).1
    · intro hx
      by_cases hxT : x ∈ T
      · exact ⟨T, Or.inl rfl, hxT⟩
      · obtain ⟨A₀, ⟨hA₀, hxA₀⟩, _⟩ := hP.exists_unique_mem hx
        exact ⟨A₀ \ T, Or.inr ⟨⟨A₀, hA₀, rfl⟩, ⟨x, Finset.mem_sdiff.mpr ⟨hxA₀, hxT⟩⟩⟩,
          Finset.mem_sdiff.mpr ⟨hxA₀, hxT⟩⟩

/-- Splitting a single part `B ∈ P` into nonempty `S` and `B \ S`. -/
@[expose] def splitPartition (P : Finset (Finset V)) (B S : Finset V) : Finset (Finset V) :=
  insert S (insert (B \ S) (P.erase B))

theorem splitPartition_eq (P : Finset (Finset V)) (B S : Finset V) :
    splitPartition P B S = insert S (insert (B \ S) (P.erase B)) := rfl

theorem isPartition_splitPartition {C : Finset V} {P : Finset (Finset V)} (hP : IsPartition C P)
    {B S : Finset V} (hB : B ∈ P) (hSB : S ⊆ B) (hSne : S.Nonempty)
    (hBSne : (B \ S).Nonempty) :
    IsPartition C (splitPartition P B S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact hSne
    · rcases Finset.mem_insert.mp hA' with rfl | hA''
      · exact hBSne
      · exact hP.1 A (Finset.mem_of_mem_erase hA'')
  · intro A hA D hD hne
    have hdisj_er : ∀ X ∈ P.erase B, Disjoint X B := fun X hX ↦
      hP.2.1 (Finset.mem_of_mem_erase hX) hB (Finset.ne_of_mem_erase hX)
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · rcases Finset.mem_insert.mp hD with rfl | hD'
      · exact (hne rfl).elim
      · rcases Finset.mem_insert.mp hD' with rfl | hD''
        · exact Finset.disjoint_sdiff
        · exact (hdisj_er D hD'').symm.mono_left hSB
    · rcases Finset.mem_insert.mp hA' with rfl | hA''
      · rcases Finset.mem_insert.mp hD with rfl | hD'
        · exact Finset.sdiff_disjoint
        · rcases Finset.mem_insert.mp hD' with rfl | hD''
          · exact (hne rfl).elim
          · exact (hdisj_er D hD'').symm.mono_left Finset.sdiff_subset
      · rcases Finset.mem_insert.mp hD with rfl | hD'
        · exact (hdisj_er A hA'').mono_right hSB
        · rcases Finset.mem_insert.mp hD' with rfl | hD''
          · exact (hdisj_er A hA'').mono_right Finset.sdiff_subset
          · exact hP.2.1 (Finset.mem_of_mem_erase hA'') (Finset.mem_of_mem_erase hD'') hne
  · ext x
    simp only [splitPartition, Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨A, rfl | rfl | ⟨_, hA⟩, hx⟩
      · exact hP.subset hB (hSB hx)
      · exact hP.subset hB (Finset.mem_sdiff.mp hx).1
      · exact hP.subset hA hx
    · intro hx
      obtain ⟨A, ⟨hA, hxA⟩, _⟩ := hP.exists_unique_mem hx
      by_cases hAB : A = B
      · subst hAB
        by_cases hxS : x ∈ S
        · exact ⟨S, Or.inl rfl, hxS⟩
        · exact ⟨A \ S, Or.inr (Or.inl rfl), Finset.mem_sdiff.mpr ⟨hxA, hxS⟩⟩
      · exact ⟨A, Or.inr (Or.inr ⟨hAB, hA⟩), hxA⟩

/-- Symmetry of the distinct-part indicator for a partition `P` of `C`. -/
theorem exists_mem_not_mem_symm {C : Finset V} {P : Finset (Finset V)} (hP : IsPartition C P)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    (∃ A ∈ P, u ∈ A ∧ v ∉ A) ↔ (∃ A ∈ P, v ∈ A ∧ u ∉ A) := by
  constructor <;> rintro ⟨A, hA, h1, h2⟩
  · obtain ⟨B, ⟨hB, hvB⟩, _⟩ := hP.exists_unique_mem hv
    refine ⟨B, hB, hvB, fun huB ↦ h2 ?_⟩
    have hAB : B = A := (hP.exists_unique_mem hu).unique ⟨hB, huB⟩ ⟨hA, h1⟩
    exact hAB ▸ hvB
  · obtain ⟨B, ⟨hB, huB⟩, _⟩ := hP.exists_unique_mem hu
    refine ⟨B, hB, huB, fun hvB ↦ h2 ?_⟩
    have hAB : B = A := (hP.exists_unique_mem hv).unique ⟨hB, hvB⟩ ⟨hA, h1⟩
    exact hAB ▸ huB

end PurePartitions

section TwoCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Twice the number of internal cut edges of partition `P` of `C` inside `G[C]`. -/
@[expose] def twoCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (P : Finset (Finset V)) : ℕ :=
  ∑ A ∈ P, ((restrictGraph G C).edgeBoundaryFinset A).card

/-- Double-sum formula for `twoCut G C P`: counts ordered adjacent pairs `(u, v) ∈ C × C`
lying in distinct parts of `P`. -/
theorem twoCut_eq_double_sum (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    {P : Finset (Finset V)} (hP : IsPartition C P) :
    twoCut G C P =
      ∑ u ∈ C, ∑ v ∈ C, if G.Adj u v ∧ (∃ A ∈ P, u ∈ A ∧ v ∉ A) then 1 else 0 := by
  have hpart : ∀ A ∈ P, ((restrictGraph G C).edgeBoundaryFinset A).card =
      ∑ u ∈ A, ∑ v ∈ C, if G.Adj u v ∧ (∃ B ∈ P, u ∈ B ∧ v ∉ B) then 1 else 0 := by
    intro A hA
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huC : u ∈ C := hP.subset hA hu
    have hset : (restrictGraph G C).neighborFinset u \ A =
        C.filter fun v ↦ G.Adj u v ∧ (∃ B ∈ P, u ∈ B ∧ v ∉ B) := by
      ext v
      simp only [Finset.mem_sdiff, mem_neighborFinset, restrictGraph_adj, Finset.mem_filter]
      constructor
      · intro ⟨⟨_, hvC, huv⟩, hvA⟩
        exact ⟨hvC, huv, A, hA, hu, hvA⟩
      · rintro ⟨hvC, huv, B, hBP, huB, hvB⟩
        have hBA : B = A := (hP.exists_unique_mem huC).unique ⟨hBP, huB⟩ ⟨hA, hu⟩
        exact ⟨⟨huC, hvC, huv⟩, hBA ▸ hvB⟩
    rw [hset, Finset.card_filter]
  unfold twoCut
  rw [Finset.sum_congr rfl hpart, hP.sum_biUnion]

/-- Number of ordered adjacent pairs inside `T × T` separated by partition `P`. -/
@[expose] def intCutCount (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Finset V))
    (T : Finset V) : ℕ :=
  ∑ u ∈ T, ∑ v ∈ T, if G.Adj u v ∧ (∃ A ∈ P, u ∈ A ∧ v ∉ A) then 1 else 0

/-- Number of ordered adjacent pairs in `T × (C \ T)` already separated by partition `P`. -/
@[expose] def bdCutCount (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (P : Finset (Finset V)) (T : Finset V) : ℕ :=
  ∑ u ∈ T, ∑ v ∈ C \ T, if G.Adj u v ∧ (∃ A ∈ P, u ∈ A ∧ v ∉ A) then 1 else 0

omit [Fintype V] in
@[simp] theorem intCutCount_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset (Finset V)) : intCutCount G P ∅ = 0 := rfl

omit [Fintype V] in
@[simp] theorem bdCutCount_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (P : Finset (Finset V)) : bdCutCount G C P ∅ = 0 := rfl

/-- Exact `twoCut` identity for `mergePartition P T`:
`twoCut G C (mergePartition P T) + intCutCount G P T + 2 * bdCutCount G C P T =
twoCut G C P + 2 * |(restrictGraph G C).edgeBoundaryFinset T|`. -/
theorem twoCut_mergePartition_add (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    {P : Finset (Finset V)} (hP : IsPartition C P) {T : Finset V} (hTne : T.Nonempty)
    (hTC : T ⊆ C) :
    twoCut G C (mergePartition P T) + intCutCount G P T + 2 * bdCutCount G C P T =
      twoCut G C P + 2 * ((restrictGraph G C).edgeBoundaryFinset T).card := by
  have hPT : IsPartition C (mergePartition P T) := isPartition_mergePartition hP hTne hTC
  rw [twoCut_eq_double_sum G hPT, twoCut_eq_double_sum G hP]
  let f1 : V → V → ℕ := fun u v ↦
    if G.Adj u v ∧ (∃ A ∈ mergePartition P T, u ∈ A ∧ v ∉ A) then 1 else 0
  let f0 : V → V → ℕ := fun u v ↦
    if G.Adj u v ∧ (∃ A ∈ P, u ∈ A ∧ v ∉ A) then 1 else 0
  have hsplit : ∀ (g : V → V → ℕ),
      ∑ u ∈ C, ∑ v ∈ C, g u v =
        (∑ u ∈ T, ∑ v ∈ T, g u v) + (∑ u ∈ T, ∑ v ∈ C \ T, g u v) +
        (∑ u ∈ C \ T, ∑ v ∈ T, g u v) + (∑ u ∈ C \ T, ∑ v ∈ C \ T, g u v) := by
    intro g
    have hC : C = T ∪ (C \ T) := (Finset.union_sdiff_of_subset hTC).symm
    have hdisj : Disjoint T (C \ T) := Finset.disjoint_sdiff
    conv_lhs => rw [hC]
    rw [Finset.sum_union hdisj]
    have hinner : ∀ u, ∑ v ∈ T ∪ (C \ T), g u v =
        (∑ v ∈ T, g u v) + ∑ v ∈ C \ T, g u v := fun u ↦ Finset.sum_union hdisj
    simp_rw [hinner, Finset.sum_add_distrib]
    omega
  have hf1_TT : ∑ u ∈ T, ∑ v ∈ T, f1 u v = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    simp only [f1, ite_eq_right_iff, one_ne_zero, imp_false, not_and, not_exists]
    intro _ A hA huA hvA
    have hTmem : T ∈ mergePartition P T := Finset.mem_insert_self T _
    have hAT : A = T := (hPT.exists_unique_mem (hTC hu)).unique ⟨hA, huA⟩ ⟨hTmem, hu⟩
    exact hvA (hAT ▸ hv)
  have hf1_TC : ∑ u ∈ T, ∑ v ∈ C \ T, f1 u v = ((restrictGraph G C).edgeBoundaryFinset T).card := by
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hset : (restrictGraph G C).neighborFinset u \ T =
        (C \ T).filter fun v ↦ G.Adj u v ∧ (∃ A ∈ mergePartition P T, u ∈ A ∧ v ∉ A) := by
      ext v
      simp only [Finset.mem_sdiff, mem_neighborFinset, restrictGraph_adj, Finset.mem_filter]
      constructor
      · intro ⟨⟨_, hvC, huv⟩, hvT⟩
        exact ⟨⟨hvC, hvT⟩, huv, T, Finset.mem_insert_self T _, hu, hvT⟩
      · rintro ⟨⟨hvC, hvT⟩, huv, _⟩
        exact ⟨⟨hTC hu, hvC, huv⟩, hvT⟩
    rw [hset, Finset.card_filter]
  have hf1_CT : ∑ u ∈ C \ T, ∑ v ∈ T, f1 u v = ((restrictGraph G C).edgeBoundaryFinset T).card := by
    rw [Finset.sum_comm, ← hf1_TC]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [f1]
    congr 1
    exact propext ⟨fun ⟨h, hex⟩ ↦ ⟨h.symm, (exists_mem_not_mem_symm hPT (Finset.mem_sdiff.mp hv).1
      (hTC hu)).mp hex⟩,
      fun ⟨h, hex⟩ ↦ ⟨h.symm, (exists_mem_not_mem_symm hPT (hTC hu)
        (Finset.mem_sdiff.mp hv).1).mp hex⟩⟩
  have hf1_CC : ∑ u ∈ C \ T, ∑ v ∈ C \ T, f1 u v = ∑ u ∈ C \ T, ∑ v ∈ C \ T, f0 u v := by
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [f1, f0]
    have huC : u ∈ C := (Finset.mem_sdiff.mp hu).1
    have huT : u ∉ T := (Finset.mem_sdiff.mp hu).2
    have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
    congr 1
    refine propext (and_congr_right fun _ ↦ ?_)
    constructor
    · rintro ⟨A, hA, huA, hvA⟩
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact (huT huA).elim
      · rcases Finset.mem_image.mp (Finset.mem_filter.mp hA').1 with ⟨A₀, hA₀, rfl⟩
        exact ⟨A₀, hA₀, (Finset.mem_sdiff.mp huA).1, fun hvA₀ ↦
          hvA (Finset.mem_sdiff.mpr ⟨hvA₀, hvT⟩)⟩
    · rintro ⟨A₀, hA₀, huA₀, hvA₀⟩
      refine ⟨A₀ \ T, Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ hA₀, ⟨u, Finset.mem_sdiff.mpr ⟨huA₀, huT⟩⟩⟩),
        Finset.mem_sdiff.mpr ⟨huA₀, huT⟩, fun hv' ↦ hvA₀ (Finset.mem_sdiff.mp hv').1⟩
  have hf0_CT : ∑ u ∈ C \ T, ∑ v ∈ T, f0 u v = bdCutCount G C P T := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [f0]
    congr 1
    exact propext ⟨fun ⟨h, hex⟩ ↦ ⟨h.symm, (exists_mem_not_mem_symm hP (Finset.mem_sdiff.mp hv).1
      (hTC hu)).mp hex⟩,
      fun ⟨h, hex⟩ ↦ ⟨h.symm, (exists_mem_not_mem_symm hP (hTC hu)
        (Finset.mem_sdiff.mp hv).1).mp hex⟩⟩
  change ∑ u ∈ C, ∑ v ∈ C, f1 u v + intCutCount G P T + 2 * bdCutCount G C P T =
    ∑ u ∈ C, ∑ v ∈ C, f0 u v + 2 * ((restrictGraph G C).edgeBoundaryFinset T).card
  rw [hsplit f1, hsplit f0, hf1_TT, hf1_TC, hf1_CT, hf1_CC, hf0_CT]
  change 0 + ((restrictGraph G C).edgeBoundaryFinset T).card +
      ((restrictGraph G C).edgeBoundaryFinset T).card + _ + intCutCount G P T +
      2 * bdCutCount G C P T =
    intCutCount G P T + bdCutCount G C P T + bdCutCount G C P T + _ +
      2 * ((restrictGraph G C).edgeBoundaryFinset T).card
  omega

/-- Exact `twoCut` identity for `splitPartition P B S`: splitting `B` into `S` and `B \ S`
increases `twoCut` by `2 * |(restrictGraph G B).edgeBoundaryFinset S|`. -/
theorem twoCut_splitPartition (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    {P : Finset (Finset V)} (hP : IsPartition C P) {B S : Finset V} (hB : B ∈ P)
    (hSB : S ⊆ B) (hSne : S.Nonempty) (hBSne : (B \ S).Nonempty) :
    twoCut G C (splitPartition P B S) =
      twoCut G C P + 2 * ((restrictGraph G B).edgeBoundaryFinset S).card := by
  have hBsub : B ⊆ C := hP.subset hB
  have hS_not_er : S ∉ P.erase B := fun h ↦ by
    have hdisj := hP.2.1 (Finset.mem_of_mem_erase h) hB (Finset.ne_of_mem_erase h)
    obtain ⟨x, hx⟩ := hSne
    exact Finset.disjoint_left.mp hdisj hx (hSB hx)
  have hBS_not_er : B \ S ∉ P.erase B := fun h ↦ by
    have hdisj := hP.2.1 (Finset.mem_of_mem_erase h) hB (Finset.ne_of_mem_erase h)
    obtain ⟨x, hx⟩ := hBSne
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_sdiff.mp hx).1
  have hS_ne_BS : S ≠ B \ S := fun h ↦ by
    obtain ⟨x, hx⟩ := hSne
    have hx' : x ∈ B \ S := h ▸ hx
    exact (Finset.mem_sdiff.mp hx').2 hx
  have hsum_split : twoCut G C (splitPartition P B S) =
      ((restrictGraph G C).edgeBoundaryFinset S).card +
      ((restrictGraph G C).edgeBoundaryFinset (B \ S)).card +
      ∑ A ∈ P.erase B, ((restrictGraph G C).edgeBoundaryFinset A).card := by
    unfold twoCut splitPartition
    rw [Finset.sum_insert (by simp [hS_ne_BS, hS_not_er]), Finset.sum_insert hBS_not_er, add_assoc]
  have hsum_P : twoCut G C P =
      ((restrictGraph G C).edgeBoundaryFinset B).card +
      ∑ A ∈ P.erase B, ((restrictGraph G C).edgeBoundaryFinset A).card := by
    unfold twoCut
    rw [← Finset.add_sum_erase _ _ hB]
  have hS_bd : ((restrictGraph G C).edgeBoundaryFinset S).card =
      (∑ u ∈ S, ((restrictGraph G C).neighborFinset u \ B).card) +
      ((restrictGraph G B).edgeBoundaryFinset S).card := by
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff,
      card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hdisj : Disjoint ((restrictGraph G C).neighborFinset u \ B)
        ((restrictGraph G B).neighborFinset u \ S) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv1).2
        ((mem_neighborFinset _ u v).mp (Finset.mem_sdiff.mp hv2).1).2.1
    have hunion : (restrictGraph G C).neighborFinset u \ S =
        ((restrictGraph G C).neighborFinset u \ B) ∪
        ((restrictGraph G B).neighborFinset u \ S) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union, mem_neighborFinset, restrictGraph_adj]
      constructor
      · intro ⟨⟨huC, hvC, huv⟩, hvS⟩
        by_cases hvB : v ∈ B
        · exact Or.inr ⟨⟨hSB hu, hvB, huv⟩, hvS⟩
        · exact Or.inl ⟨⟨huC, hvC, huv⟩, hvB⟩
      · rintro (⟨⟨huC, hvC, huv⟩, hvB⟩ | ⟨⟨_, hvB, huv⟩, hvS⟩)
        · exact ⟨⟨huC, hvC, huv⟩, fun hvS ↦ hvB (hSB hvS)⟩
        · exact ⟨⟨hBsub (hSB hu), hBsub hvB, huv⟩, hvS⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hBS_bd : ((restrictGraph G C).edgeBoundaryFinset (B \ S)).card =
      (∑ u ∈ B \ S, ((restrictGraph G C).neighborFinset u \ B).card) +
      ((restrictGraph G B).edgeBoundaryFinset (B \ S)).card := by
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff,
      card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
    have hdisj : Disjoint ((restrictGraph G C).neighborFinset u \ B)
        ((restrictGraph G B).neighborFinset u \ (B \ S)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv1).2
        ((mem_neighborFinset _ u v).mp (Finset.mem_sdiff.mp hv2).1).2.1
    have hunion : (restrictGraph G C).neighborFinset u \ (B \ S) =
        ((restrictGraph G C).neighborFinset u \ B) ∪
        ((restrictGraph G B).neighborFinset u \ (B \ S)) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union, mem_neighborFinset, restrictGraph_adj]
      constructor
      · intro ⟨⟨huC, hvC, huv⟩, hvBS⟩
        by_cases hvB : v ∈ B
        · exact Or.inr ⟨⟨huB, hvB, huv⟩, hvBS⟩
        · exact Or.inl ⟨⟨huC, hvC, huv⟩, hvB⟩
      · rintro (⟨⟨huC, hvC, huv⟩, hvB⟩ | ⟨⟨_, hvB, huv⟩, hvBS⟩)
        · exact ⟨⟨huC, hvC, huv⟩, fun h ↦ hvB h.1⟩
        · exact ⟨⟨hBsub huB, hBsub hvB, huv⟩, hvBS⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hsymm_bd : ((restrictGraph G B).edgeBoundaryFinset (B \ S)).card =
      ((restrictGraph G B).edgeBoundaryFinset S).card := by
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [sym2_mem_edgeBoundaryFinset_iff, restrictGraph_adj, Finset.mem_sdiff]
      constructor <;> rintro ⟨⟨hxB, hyB, hxy⟩, h⟩ <;> exact ⟨⟨hxB, hyB, hxy⟩, by tauto⟩
  have hB_eq : ((restrictGraph G C).edgeBoundaryFinset B).card =
      (∑ u ∈ S, ((restrictGraph G C).neighborFinset u \ B).card) +
      (∑ u ∈ B \ S, ((restrictGraph G C).neighborFinset u \ B).card) := by
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff,
      ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSB]
  omega

end TwoCut

/-! ### 3. Step 1: Balanced Minimum-Cut Partition -/

section Step1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Step 1 witness on a connected cluster `C` (`2 ≤ C.card`): a `(3/4)`-balanced partition `P₀`
of `C` whose internal cut-degree weight `nu0` is `1/2`-well-linked on subsets of size
`≤ (3/4) * |C|`. -/
structure BalancedCutWitness (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) where
  /-- Balanced partition of `C`. -/
  parts : Finset (Finset V)
  /-- `parts` partitions `C`. -/
  isPart : IsPartition C parts
  /-- Every part has cardinality at most `(3/4) * |C|`. -/
  balanced : ∀ A ∈ parts, 4 * A.card ≤ 3 * C.card
  /-- Internal cut-degree weight of vertex `u` with respect to `parts`. -/
  nu0 : V → ℝ
  /-- Exact formula for `nu0` on `u ∈ A ∈ parts`. -/
  nu0_eq : ∀ A ∈ parts, ∀ u ∈ A, nu0 u = ((G.neighborFinset u ∩ (C \ A)).card : ℝ)
  /-- `nu0` vanishes outside `C`. -/
  nu0_zero_of_not_mem : ∀ u ∉ C, nu0 u = 0
  /-- Total internal cut weight is strictly positive when `G[C]` is connected. -/
  sum_nu0_pos : 0 < ∑ u ∈ C, nu0 u
  /-- For every `T ⊆ C` with `4 * |T| ≤ 3 * |C|`, `nu0(T) ≤ 2 * |∂_{G[C]} T|`. -/
  nu0_cut_le : ∀ T ⊆ C, 4 * T.card ≤ 3 * C.card →
    ∑ u ∈ T, nu0 u ≤ 2 * (((restrictGraph G C).edgeBoundaryFinset T).card : ℝ)

theorem BalancedCutWitness.nu0_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (w : BalancedCutWitness G C) (u : V) : 0 ≤ w.nu0 u := by
  by_cases hu : u ∈ C
  · obtain ⟨A, ⟨hA, huA⟩, _⟩ := w.isPart.exists_unique_mem hu
    rw [w.nu0_eq A hA u huA]
    exact Nat.cast_nonneg _
  · rw [w.nu0_zero_of_not_mem u hu]

theorem BalancedCutWitness.sum_nu0_eq_twoCut {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} (w : BalancedCutWitness G C) :
    ∑ u ∈ C, w.nu0 u = (twoCut G C w.parts : ℝ) := by
  rw [← w.isPart.sum_biUnion]
  unfold twoCut
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [w.nu0_eq A hA u hu]
  congr 2
  ext v
  simp only [Finset.mem_inter, Finset.mem_sdiff, mem_neighborFinset, restrictGraph_adj]
  have huC : u ∈ C := w.isPart.subset hA hu
  tauto

theorem BalancedCutWitness.nu0_is_nat {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (w : BalancedCutWitness G C) (u : V) : ∃ k : ℕ, w.nu0 u = (k : ℝ) := by
  by_cases hu : u ∈ C
  · obtain ⟨A, ⟨hA, huA⟩, _⟩ := w.isPart.exists_unique_mem hu
    exact ⟨_, w.nu0_eq A hA u huA⟩
  · exact ⟨0, by simp [w.nu0_zero_of_not_mem u hu]⟩

/-- Step 1 existence: every connected cluster `C` with `2 ≤ C.card` admits a
`BalancedCutWitness G C`. -/
theorem exists_balancedCutWitness {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hCconn : (G.induce (C : Set V)).Connected) (hCcard : 2 ≤ C.card) :
    Nonempty (BalancedCutWitness G C) := by
  classical
  let valid : Finset (Finset (Finset V)) :=
    (Finset.powerset (Finset.powerset C)).filter fun P ↦
      IsPartition C P ∧ ∀ A ∈ P, 4 * A.card ≤ 3 * C.card
  have hsing_mem : singletonPartition C ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun A hA ↦ ?_,
      isPartition_singletonPartition C, fun A hA ↦ ?_⟩
    · rcases Finset.mem_image.mp hA with ⟨v, hv, rfl⟩
      exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv)
    · rcases Finset.mem_image.mp hA with ⟨v, _, rfl⟩
      simp only [Finset.card_singleton]; omega
  obtain ⟨P₀, hP₀_mem, hP₀_min⟩ :=
    Finset.exists_min_image valid (fun P ↦ twoCut G C P) ⟨singletonPartition C, hsing_mem⟩
  obtain ⟨_, hP₀, hbal⟩ := Finset.mem_filter.mp hP₀_mem
  let nu0 : V → ℝ := fun u ↦
    ∑ A ∈ P₀, if u ∈ A then ((G.neighborFinset u ∩ (C \ A)).card : ℝ) else 0
  have hnu0_eq : ∀ A ∈ P₀, ∀ u ∈ A, nu0 u = ((G.neighborFinset u ∩ (C \ A)).card : ℝ) := by
    intro A hA u hu
    dsimp only [nu0]
    rw [Finset.sum_eq_single A]
    · simp [hu]
    · intro B hBP hBA
      have hnot : u ∉ B := Finset.disjoint_left.mp (hP₀.2.1 hA hBP hBA.symm) hu
      simp [hnot]
    · intro hnot; exact (hnot hA).elim
  have hnu0_zero : ∀ u ∉ C, nu0 u = 0 := fun u hu ↦
    Finset.sum_eq_zero fun A hA ↦ by
      have hnot : u ∉ A := fun huA ↦ hu (hP₀.subset hA huA)
      simp [hnot]
  have hpos : 0 < ∑ u ∈ C, nu0 u := by
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    obtain ⟨A₀, ⟨hA₀, hu₀A₀⟩, _⟩ := hP₀.exists_unique_mem hu₀
    have hA₀_lt : A₀.card < C.card := by have := hbal A₀ hA₀; omega
    have hdiff_ne : (C \ A₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (hP₀.subset hA₀)]
      omega
    obtain ⟨v₀, hv₀⟩ := hdiff_ne
    obtain ⟨w⟩ := hCconn.preconnected ⟨u₀, hu₀⟩ ⟨v₀, (Finset.mem_sdiff.mp hv₀).1⟩
    have hex : ∀ (a b : (C : Set V)), (G.induce (C : Set V)).Walk a b →
        a.1 ∈ A₀ → b.1 ∉ A₀ → ∃ u ∈ A₀, ∃ v ∈ C \ A₀, G.Adj u v := by
      intro a b w' ha hb
      induction w' with
      | nil => exact (hb ha).elim
      | @cons x y z hxy w'' ih =>
        by_cases hy : y.1 ∈ A₀
        · exact ih hy hb
        · exact ⟨x.1, ha, y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩, hxy⟩
    obtain ⟨a, haA₀, b, hbCA₀, hab⟩ :=
      hex ⟨u₀, hu₀⟩ ⟨v₀, (Finset.mem_sdiff.mp hv₀).1⟩ w hu₀A₀ (Finset.mem_sdiff.mp hv₀).2
    have ha_pos : (1 : ℝ) ≤ nu0 a := by
      rw [hnu0_eq A₀ hA₀ a haA₀]
      exact_mod_cast Finset.card_pos.mpr
        ⟨b, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr hab, hbCA₀⟩⟩
    have hnu0_nn : ∀ u, 0 ≤ nu0 u := fun u ↦
      Finset.sum_nonneg fun A _ ↦ by split_ifs <;> positivity
    have hle : nu0 a ≤ ∑ u ∈ C, nu0 u :=
      Finset.single_le_sum (fun u _ ↦ hnu0_nn u) (hP₀.subset hA₀ haA₀)
    linarith
  have hcut : ∀ T ⊆ C, 4 * T.card ≤ 3 * C.card →
      ∑ u ∈ T, nu0 u ≤ 2 * (((restrictGraph G C).edgeBoundaryFinset T).card : ℝ) := by
    intro T hTC hTbal
    by_cases hTne : T.Nonempty
    · have hPT_mem : mergePartition P₀ T ∈ valid := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun A hA ↦ ?_,
          isPartition_mergePartition hP₀ hTne hTC, fun A hA ↦ ?_⟩
        · exact Finset.mem_powerset.mpr
            ((isPartition_mergePartition hP₀ hTne hTC).subset hA)
        · rcases Finset.mem_insert.mp hA with rfl | hA'
          · exact hTbal
          · rcases Finset.mem_image.mp (Finset.mem_filter.mp hA').1 with ⟨A₀, hA₀, rfl⟩
            exact (Nat.mul_le_mul_left 4 (Finset.card_le_card Finset.sdiff_subset)).trans
              (hbal A₀ hA₀)
      have hmin := hP₀_min (mergePartition P₀ T) hPT_mem
      have hid := twoCut_mergePartition_add G hP₀ hTne hTC
      have hsum_nu0_eq : ∑ u ∈ T, nu0 u =
          ((intCutCount G P₀ T + bdCutCount G C P₀ T : ℕ) : ℝ) := by
        rw [Nat.cast_add]
        have h1 : ∀ u ∈ T, nu0 u =
            ((∑ v ∈ C, if G.Adj u v ∧ (∃ A ∈ P₀, u ∈ A ∧ v ∉ A) then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          intro u hu
          obtain ⟨A, ⟨hA, huA⟩, _⟩ := hP₀.exists_unique_mem (hTC hu)
          rw [hnu0_eq A hA u huA]
          congr 1
          rw [← Finset.card_filter]
          congr 1
          ext v
          simp only [Finset.mem_inter, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter]
          constructor
          · intro ⟨huv, hvC, hvA⟩
            exact ⟨hvC, huv, A, hA, huA, hvA⟩
          · rintro ⟨hvC, huv, B, hBP, huB, hvB⟩
            have hBA : B = A := (hP₀.exists_unique_mem (hTC hu)).unique ⟨hBP, huB⟩ ⟨hA, huA⟩
            exact ⟨huv, hvC, hBA ▸ hvB⟩
        rw [Finset.sum_congr rfl h1, ← Nat.cast_sum, ← Nat.cast_add]
        congr 1
        have hC : C = T ∪ (C \ T) := (Finset.union_sdiff_of_subset hTC).symm
        conv_lhs => arg 2; ext u; rw [hC, Finset.sum_union Finset.disjoint_sdiff]
        rw [Finset.sum_add_distrib]
        rfl
      rw [hsum_nu0_eq]
      exact_mod_cast (by omega : intCutCount G P₀ T + bdCutCount G C P₀ T ≤
        2 * ((restrictGraph G C).edgeBoundaryFinset T).card)
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      subst hTne; simp
  exact ⟨⟨P₀, hP₀, hbal, nu0, hnu0_eq, hnu0_zero, hpos, hcut⟩⟩

end Step1

end PaperLib.SimpleGraph
