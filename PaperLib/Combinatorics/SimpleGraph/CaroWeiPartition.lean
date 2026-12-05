module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Caro–Wei Random Greedy Clique Partition and Local Harmonic Inequality

Formalizes the Caro–Wei random greedy clique partition process on finite simple graphs and proves
the Liu–Tang–Zhang (2026) local harmonic inequality under standard Lean axioms.

## Main declarations

- `SimpleGraph.caroWeiMin`, `SimpleGraph.caroWeiPivots`, `SimpleGraph.caroWeiBlocks`,
  `SimpleGraph.caroWeiBlockIdx`, `SimpleGraph.caroWeiPivots_isClique`,
  `SimpleGraph.caroWeiBlocks_pairwise_disjoint`,
  `SimpleGraph.caroWeiBlocks_length_le_of_cliqueFree`,
  `SimpleGraph.caroWeiBlocks_getLast_isIndepSet`.
- `SimpleGraph.caroWeiPivotProb`, `SimpleGraph.caroWeiSepProb`,
  `SimpleGraph.sum_caroWeiPivotProb_le_of_cliqueFree`,
  `SimpleGraph.avg_separated_weight_eq_sum_caroWeiSepProb`,
  `SimpleGraph.card_mul_caroWeiPivotProb_eq`, `SimpleGraph.card_mul_caroWeiSepProb_eq`.
- `SimpleGraph.sum_inv_add_sum_inv_one_add_le_one`, `SimpleGraph.caroWei_local_harmonic`,
  `SimpleGraph.sum_inv_caroWeiPivotProb_add_sum_inv_caroWeiSepProb_le`, and `Fin 2` witnesses.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. The Caro–Wei Random Greedy Clique Partition Process -/

section Min

variable {V : Type*} [Fintype V]

/-- The unique vertex of a nonempty finset `S` minimizing the ordering `σ`. -/
def caroWeiMin (σ : V ≃ Fin (Fintype.card V)) (S : Finset V) (hS : S.Nonempty) : V :=
  σ.symm ((S.image σ).min' (hS.image σ))

/-- The `σ`-minimum vertex of `S` belongs to `S`. -/
lemma caroWeiMin_mem (σ : V ≃ Fin (Fintype.card V)) (S : Finset V) (hS : S.Nonempty) :
    caroWeiMin σ S hS ∈ S := by
  obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image σ) (hS.image σ))
  rw [caroWeiMin, ← hEq, Equiv.symm_apply_apply]; exact hy

/-- The `σ`-minimum vertex of `S` precedes every vertex in `S` under `σ`. -/
lemma caroWeiMin_le (σ : V ≃ Fin (Fintype.card V)) (S : Finset V) (hS : S.Nonempty)
    {y : V} (hy : y ∈ S) : σ (caroWeiMin σ S hS) ≤ σ y := by
  simpa only [caroWeiMin, Equiv.apply_symm_apply] using
    Finset.min'_le _ _ (Finset.mem_image_of_mem σ hy)

/-- Characterization of the `σ`-minimum vertex of a nonempty finset `S`. -/
lemma caroWeiMin_eq_iff (σ : V ≃ Fin (Fintype.card V)) (S : Finset V) (hS : S.Nonempty) (x : V) :
    caroWeiMin σ S hS = x ↔ x ∈ S ∧ ∀ y ∈ S, σ x ≤ σ y :=
  ⟨fun h ↦ h ▸ ⟨caroWeiMin_mem σ S hS, fun _ hy ↦ caroWeiMin_le σ S hS hy⟩,
    fun ⟨hx, hm⟩ ↦ σ.injective
      (le_antisymm (caroWeiMin_le σ S hS hx) (hm _ (caroWeiMin_mem σ S hS)))⟩

/-- A vertex placed at position `0` by `σ` is the `σ`-minimum of `Finset.univ`. -/
lemma caroWeiMin_univ_eq_of_eq_zero (σ : V ≃ Fin (Fintype.card V)) {w : V}
    (h0 : σ w = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩) :
    caroWeiMin σ Finset.univ (Finset.univ_nonempty_iff.mpr ⟨w⟩) = w :=
  (caroWeiMin_eq_iff σ Finset.univ _ w).mpr
    ⟨Finset.mem_univ w, fun _ _ ↦ by rw [h0]; exact Fin.le_def.mpr (Nat.zero_le _)⟩

private lemma exists_equiv_zero (v : V) :
    ∃ σ : V ≃ Fin (Fintype.card V), σ v = ⟨0, Fintype.card_pos_iff.mpr ⟨v⟩⟩ := by
  classical exact ⟨(Fintype.equivFin V).trans
    (Equiv.swap (Fintype.equivFin V v) ⟨0, Fintype.card_pos_iff.mpr ⟨v⟩⟩), by simp⟩

end Min

section Process

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (σ : V ≃ Fin (Fintype.card V))

private lemma caroWeiAux_ssubset {S : Finset V} (hS : S.Nonempty) :
    S.filter (G.Adj (caroWeiMin σ S hS)) ⊂ S := by
  classical exact Finset.filter_ssubset.mpr ⟨_, caroWeiMin_mem σ S hS, G.loopless.irrefl _⟩

/-- The list of greedy clique pivots extracted from an active subset `S` under ordering `σ`. -/
def caroWeiPivotsAux (S : Finset V) : List V :=
  if hS : S.Nonempty then
    let x := caroWeiMin σ S hS; x :: caroWeiPivotsAux (S.filter (G.Adj x))
  else []
termination_by S.card
decreasing_by exact Finset.card_lt_card (caroWeiAux_ssubset G σ hS)

/-- The list of partition blocks extracted from an active subset `S` under ordering `σ`. -/
def caroWeiBlocksAux (S : Finset V) : List (Finset V) :=
  if hS : S.Nonempty then
    let x := caroWeiMin σ S hS
    (S.filter fun y ↦ ¬ G.Adj x y) :: caroWeiBlocksAux (S.filter (G.Adj x))
  else []
termination_by S.card
decreasing_by exact Finset.card_lt_card (caroWeiAux_ssubset G σ hS)

@[simp] lemma caroWeiPivotsAux_empty : caroWeiPivotsAux G σ ∅ = [] := by rw [caroWeiPivotsAux]; simp

@[simp] lemma caroWeiBlocksAux_empty : caroWeiBlocksAux G σ ∅ = [] := by rw [caroWeiBlocksAux]; simp

/-- Recursive step of `SimpleGraph.caroWeiPivotsAux` on a nonempty active subset `S`. -/
lemma caroWeiPivotsAux_of_nonempty {S : Finset V} (hS : S.Nonempty) :
    caroWeiPivotsAux G σ S =
      caroWeiMin σ S hS :: caroWeiPivotsAux G σ (S.filter (G.Adj (caroWeiMin σ S hS))) := by
  rw [caroWeiPivotsAux]; simp [hS]

/-- Recursive step of `SimpleGraph.caroWeiBlocksAux` on a nonempty active subset `S`. -/
lemma caroWeiBlocksAux_of_nonempty {S : Finset V} (hS : S.Nonempty) :
    caroWeiBlocksAux G σ S =
      (S.filter fun y ↦ ¬ G.Adj (caroWeiMin σ S hS) y) ::
        caroWeiBlocksAux G σ (S.filter (G.Adj (caroWeiMin σ S hS))) := by
  rw [caroWeiBlocksAux]; simp [hS]

/-- The list of greedy clique pivots of `G` under vertex ordering `σ`. -/
def caroWeiPivots : List V := caroWeiPivotsAux G σ Finset.univ

/-- Definitional expansion of `SimpleGraph.caroWeiPivots`. -/
lemma caroWeiPivots_def : caroWeiPivots G σ = caroWeiPivotsAux G σ Finset.univ := rfl

/-- The list of partition blocks of `G` under vertex ordering `σ`. -/
def caroWeiBlocks : List (Finset V) := caroWeiBlocksAux G σ Finset.univ

/-- Definitional expansion of `SimpleGraph.caroWeiBlocks`. -/
lemma caroWeiBlocks_def : caroWeiBlocks G σ = caroWeiBlocksAux G σ Finset.univ := rfl

private lemma caroWeiAux_invariants (S : Finset V) :
    (caroWeiPivotsAux G σ S).length = (caroWeiBlocksAux G σ S).length ∧
      (∀ v ∈ caroWeiPivotsAux G σ S, v ∈ S) ∧ (caroWeiPivotsAux G σ S).Nodup ∧
      G.IsClique {v | v ∈ caroWeiPivotsAux G σ S} ∧
      (∀ B ∈ caroWeiBlocksAux G σ S, B.Nonempty ∧ B ⊆ S) ∧
      (caroWeiBlocksAux G σ S).Pairwise Disjoint ∧
      (∀ v, v ∈ S ↔ ∃ B ∈ caroWeiBlocksAux G σ S, v ∈ B) := by
  induction S using Finset.strongInduction with | H S ih =>
  by_cases hS : S.Nonempty
  · obtain ⟨hlen, hpm, hnd, hclq, hblk, hdisj, hcov⟩ := ih _ (caroWeiAux_ssubset G σ hS)
    rw [caroWeiPivotsAux_of_nonempty G σ hS, caroWeiBlocksAux_of_nonempty G σ hS]
    refine ⟨congrArg (· + 1) hlen, fun v hv ↦ (List.mem_cons.mp hv).elim
        (· ▸ caroWeiMin_mem σ S hS) (fun h ↦ (Finset.mem_filter.mp (hpm v h)).1),
      List.nodup_cons.mpr ⟨fun h ↦ G.loopless.irrefl _ (Finset.mem_filter.mp (hpm _ h)).2, hnd⟩,
      fun a ha b hb hab ↦ ?_, fun B hB ↦ (List.mem_cons.mp hB).elim
        (fun h ↦ h ▸ ⟨⟨_, Finset.mem_filter.mpr ⟨caroWeiMin_mem σ S hS, G.loopless.irrefl _⟩⟩,
          Finset.filter_subset _ S⟩)
        (fun h ↦ ⟨(hblk B h).1, (hblk B h).2.trans (Finset.filter_subset _ S)⟩),
      List.pairwise_cons.mpr ⟨fun B hB ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp ((hblk B hB).2 h2)).2, hdisj⟩,
      fun v ↦ ⟨fun hv ↦ ?_, fun ⟨B, hB, hvB⟩ ↦ (List.mem_cons.mp hB).elim
        (fun h ↦ (Finset.mem_filter.mp (h ▸ hvB)).1)
        (fun h ↦ (Finset.mem_filter.mp ((hcov v).mpr ⟨B, h, hvB⟩)).1)⟩⟩
    · rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb <;>
        first
        | exact (hab rfl).elim | exact (Finset.mem_filter.mp (hpm _ hb)).2
        | exact (Finset.mem_filter.mp (hpm _ ha)).2.symm | exact hclq ha hb hab
    · by_cases hadj : G.Adj (caroWeiMin σ S hS) v
      · obtain ⟨B, hB, hvB⟩ := (hcov v).mp (Finset.mem_filter.mpr ⟨hv, hadj⟩)
        exact ⟨B, List.mem_cons_of_mem _ hB, hvB⟩
      · exact ⟨_, List.mem_cons_self, Finset.mem_filter.mpr ⟨hv, hadj⟩⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

private lemma caroWeiPivotsAux_adj_caroWeiBlocksAux (S : Finset V) {i j : ℕ} (hij : i < j)
    (hj : j < (caroWeiBlocksAux G σ S).length) {v : V} (hv : v ∈ (caroWeiBlocksAux G σ S)[j]) :
    G.Adj ((caroWeiPivotsAux G σ S)[i]'(by
      rw [(caroWeiAux_invariants G σ S).1]; exact hij.trans hj)) v := by
  induction S using Finset.strongInduction generalizing i j with | H S ih =>
  by_cases hS : S.Nonempty
  · rcases j with _ | j'
    · exact (Nat.not_lt_zero i hij).elim
    · have hj' : j' < (caroWeiBlocksAux G σ (S.filter (G.Adj (caroWeiMin σ S hS)))).length := by
        rw [caroWeiBlocksAux_of_nonempty G σ hS, List.length_cons] at hj; omega
      have hv' : v ∈ (caroWeiBlocksAux G σ (S.filter (G.Adj (caroWeiMin σ S hS))))[j'] := by
        simpa [caroWeiBlocksAux_of_nonempty G σ hS] using hv
      rcases i with _ | i'
      · simpa [caroWeiPivotsAux_of_nonempty G σ hS] using (Finset.mem_filter.mp
          (((caroWeiAux_invariants G σ _).2.2.2.2.1 _ (List.getElem_mem hj')).2 hv')).2
      · simpa [caroWeiPivotsAux_of_nonempty G σ hS] using
          ih _ (caroWeiAux_ssubset G σ hS) (Nat.lt_of_succ_lt_succ hij) hj' hv'
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS] at hj

/-- The pivot list and block list of `G` under `σ` have the same length. -/
theorem caroWeiPivots_length_eq : (caroWeiPivots G σ).length = (caroWeiBlocks G σ).length :=
  (caroWeiAux_invariants G σ Finset.univ).1

/-- The pivots of `G` under `σ` are pairwise distinct. -/
theorem caroWeiPivots_nodup : (caroWeiPivots G σ).Nodup :=
  (caroWeiAux_invariants G σ Finset.univ).2.2.1

/-- The pivots of `G` under `σ` form a clique in `G`. -/
theorem caroWeiPivots_isClique [DecidableEq V] : G.IsClique (caroWeiPivots G σ).toFinset := by
  rw [caroWeiPivots_def]
  simpa only [List.coe_toFinset] using (caroWeiAux_invariants G σ Finset.univ).2.2.2.1

/-- Every block in the Caro–Wei partition of `G` under `σ` is nonempty. -/
theorem caroWeiBlocks_nonempty {B : Finset V} (hB : B ∈ caroWeiBlocks G σ) : B.Nonempty :=
  ((caroWeiAux_invariants G σ Finset.univ).2.2.2.2.1 B hB).1

/-- The blocks of the Caro–Wei partition of `G` under `σ` are pairwise disjoint. -/
theorem caroWeiBlocks_pairwise_disjoint : (caroWeiBlocks G σ).Pairwise Disjoint :=
  (caroWeiAux_invariants G σ Finset.univ).2.2.2.2.2.1

/-- Every vertex belongs to a unique block of `caroWeiBlocks G σ`. -/
theorem existsUnique_caroWeiBlockIdx (v : V) :
    ∃! i : Fin (caroWeiBlocks G σ).length, v ∈ (caroWeiBlocks G σ)[i] := by
  obtain ⟨B, hB, hvB⟩ :=
    ((caroWeiAux_invariants G σ Finset.univ).2.2.2.2.2.2 v).mp (Finset.mem_univ v)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
  refine ⟨⟨i, hi⟩, hvB, fun j hj ↦ by_contra fun hne ↦ ?_⟩
  have hpw := List.pairwise_iff_getElem.mp (caroWeiBlocks_pairwise_disjoint G σ)
  exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
    (fun h ↦ Finset.disjoint_left.mp (hpw j.1 i j.2 hi h) hj hvB)
    (fun h ↦ Finset.disjoint_left.mp (hpw i j.1 hi j.2 h) hvB hj)

/-- The unique block index of vertex `v` in the Caro–Wei partition of `G` under `σ`. -/
noncomputable def caroWeiBlockIdx (v : V) : Fin (caroWeiBlocks G σ).length :=
  (existsUnique_caroWeiBlockIdx G σ v).choose

/-- Vertex `v` belongs to block `caroWeiBlockIdx G σ v`. -/
theorem mem_caroWeiBlocks_caroWeiBlockIdx (v : V) :
    v ∈ (caroWeiBlocks G σ)[caroWeiBlockIdx G σ v] :=
  (existsUnique_caroWeiBlockIdx G σ v).choose_spec.1

/-- Characterization of `caroWeiBlockIdx G σ v = i` by membership in the `i`-th block. -/
theorem caroWeiBlockIdx_eq_iff (v : V) (i : Fin (caroWeiBlocks G σ).length) :
    caroWeiBlockIdx G σ v = i ↔ v ∈ (caroWeiBlocks G σ)[i] :=
  ⟨fun h ↦ h ▸ mem_caroWeiBlocks_caroWeiBlockIdx G σ v,
    fun hv ↦ ((existsUnique_caroWeiBlockIdx G σ v).choose_spec.2 i hv).symm⟩

/-- If `G` has no `(r + 1)`-clique, then the Caro–Wei partition produces at most `r` blocks. -/
theorem caroWeiBlocks_length_le_of_cliqueFree {r : ℕ} (hcf : G.CliqueFree (r + 1)) :
    (caroWeiBlocks G σ).length ≤ r := by
  classical
  by_contra hlt; push Not at hlt
  have hlen : r + 1 ≤ (caroWeiPivots G σ).length := by rw [caroWeiPivots_length_eq]; omega
  refine hcf ((caroWeiPivots G σ).take (r + 1)).toFinset ⟨fun a ha b hb hab ↦
    caroWeiPivots_isClique G σ
      (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp ha)))
      (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hb))) hab, ?_⟩
  rw [List.toFinset_card_of_nodup ((caroWeiPivots_nodup G σ).sublist (List.take_sublist _ _)),
    List.length_take, Nat.min_eq_left hlen]

/-- If `G` has no `(r + 1)`-clique and the Caro–Wei partition attains `r` blocks, then the final
block is an independent set in `G`. -/
theorem caroWeiBlocks_getLast_isIndepSet {r : ℕ} (hcf : G.CliqueFree (r + 1))
    (hlen : (caroWeiBlocks G σ).length = r) (hne : caroWeiBlocks G σ ≠ []) :
    G.IsIndepSet ((caroWeiBlocks G σ).getLast hne : Set V) := by
  classical
  intro u hu v hv huv hadj
  have hr : 1 ≤ r := hlen ▸ List.length_pos_of_ne_nil hne
  have hlenAux : (caroWeiBlocksAux G σ Finset.univ).length = r := hlen
  have hlast : (caroWeiBlocks G σ).getLast hne = (caroWeiBlocks G σ)[r - 1]'(by omega) := by
    rw [List.getLast_eq_getElem]; congr 1; omega
  set P := ((caroWeiPivots G σ).take (r - 1)).toFinset
  have hP_len : r - 1 ≤ (caroWeiPivots G σ).length := by rw [caroWeiPivots_length_eq, hlen]; omega
  have hP_adj : ∀ p ∈ P, G.Adj p u ∧ G.Adj p v := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hp)
    rw [List.length_take, Nat.min_eq_left hP_len] at hi; rw [List.getElem_take]
    exact ⟨caroWeiPivotsAux_adj_caroWeiBlocksAux G σ Finset.univ hi (by omega) (hlast ▸ hu),
      caroWeiPivotsAux_adj_caroWeiBlocksAux G σ Finset.univ hi (by omega) (hlast ▸ hv)⟩
  refine hcf (insert u (insert v P)) ⟨fun a ha b hb hab ↦ ?_, ?_⟩
  · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb <;>
      first
      | exact (hab rfl).elim | exact hadj | exact hadj.symm
      | exact (hP_adj _ ‹_›).1 | exact (hP_adj _ ‹_›).1.symm
      | exact (hP_adj _ ‹_›).2 | exact (hP_adj _ ‹_›).2.symm
      | exact caroWeiPivots_isClique G σ
          (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp ha)))
          (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hb))) hab
  · have huP : u ∉ P := fun h ↦ G.loopless.irrefl u (hP_adj u h).1
    have hvP : v ∉ P := fun h ↦ G.loopless.irrefl v (hP_adj v h).2
    rw [Finset.card_insert_of_notMem (by simp [huv, huP]), Finset.card_insert_of_notMem hvP,
      List.toFinset_card_of_nodup ((caroWeiPivots_nodup G σ).sublist (List.take_sublist _ _)),
      List.length_take, Nat.min_eq_left hP_len]; omega

end Process

/-! ### 2. Pivot and Separation Probabilities -/

section Probabilities

private lemma card_equiv_fin (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (α ≃ Fin (Fintype.card α)) = (Fintype.card α).factorial := by
  simpa using Fintype.card_equiv (Fintype.equivFin α)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Uniform probability over `σ : V ≃ Fin (Fintype.card V)` that `v` is a Caro–Wei pivot. -/
noncomputable def caroWeiPivotProb (v : V) : ℝ :=
  ((Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦ v ∈ caroWeiPivots G σ).card : ℝ) /
    ((Fintype.card V).factorial : ℝ)

/-- Definitional expansion of `SimpleGraph.caroWeiPivotProb`. -/
lemma caroWeiPivotProb_def (v : V) : caroWeiPivotProb G v =
    ((Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦ v ∈ caroWeiPivots G σ).card : ℝ) /
      ((Fintype.card V).factorial : ℝ) := rfl

/-- Uniform probability over `σ : V ≃ Fin (Fintype.card V)` that `u` and `v` lie in distinct
Caro–Wei blocks. -/
noncomputable def caroWeiSepProb (u v : V) : ℝ :=
  ((Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦
    caroWeiBlockIdx G σ u ≠ caroWeiBlockIdx G σ v).card : ℝ) / ((Fintype.card V).factorial : ℝ)

/-- Definitional expansion of `SimpleGraph.caroWeiSepProb`. -/
lemma caroWeiSepProb_def (u v : V) : caroWeiSepProb G u v =
    ((Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦
      caroWeiBlockIdx G σ u ≠ caroWeiBlockIdx G σ v).card : ℝ) /
      ((Fintype.card V).factorial : ℝ) := rfl

/-- Every vertex has strictly positive Caro–Wei pivot probability. -/
theorem caroWeiPivotProb_pos (v : V) : 0 < caroWeiPivotProb G v := by
  obtain ⟨σ, hσ⟩ := exists_equiv_zero v
  refine div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ?_⟩⟩)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [caroWeiPivots_def, caroWeiPivotsAux_of_nonempty _ _ (Finset.univ_nonempty_iff.mpr ⟨v⟩),
    caroWeiMin_univ_eq_of_eq_zero σ hσ]; exact List.mem_cons_self

/-- Every vertex has Caro–Wei pivot probability at most `1`. -/
theorem caroWeiPivotProb_le_one (v : V) : caroWeiPivotProb G v ≤ 1 := by
  rw [caroWeiPivotProb_def, div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_equiv_fin V)

/-- Every adjacent pair of vertices has strictly positive Caro–Wei separation probability. -/
theorem caroWeiSepProb_pos {u v : V} (huv : G.Adj u v) : 0 < caroWeiSepProb G u v := by
  obtain ⟨σ, hσ⟩ := exists_equiv_zero u
  refine div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun heq ↦ ?_⟩⟩)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hblk : caroWeiBlocks G σ = (Finset.univ.filter fun y ↦ ¬ G.Adj u y) ::
      caroWeiBlocksAux G σ (Finset.univ.filter (G.Adj u)) := by
    rw [caroWeiBlocks_def, caroWeiBlocksAux_of_nonempty _ _ (Finset.univ_nonempty_iff.mpr ⟨u⟩),
      caroWeiMin_univ_eq_of_eq_zero σ hσ]
  have hpos : 0 < (caroWeiBlocks G σ).length := by rw [hblk]; simp
  have hv0 : v ∈ (caroWeiBlocks G σ)[(⟨0, hpos⟩ : Fin _)] := by
    rw [← caroWeiBlockIdx_eq_iff, ← heq]
    exact (caroWeiBlockIdx_eq_iff G σ u ⟨0, hpos⟩).mpr (by simp [hblk])
  simp [hblk, huv] at hv0

/-- Every pair of vertices has Caro–Wei separation probability at most `1`. -/
theorem caroWeiSepProb_le_one (u v : V) : caroWeiSepProb G u v ≤ 1 := by
  rw [caroWeiSepProb_def, div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_equiv_fin V)

/-- Caro–Wei separation probability is symmetric in its two vertices. -/
theorem caroWeiSepProb_symm (u v : V) : caroWeiSepProb G u v = caroWeiSepProb G v u := by
  simp only [caroWeiSepProb_def, ne_comm]

/-- The sum of all pivot probabilities equals the average number of Caro–Wei pivots. -/
theorem sum_caroWeiPivotProb_eq_avg_length :
    ∑ v : V, caroWeiPivotProb G v =
      (∑ σ : V ≃ Fin (Fintype.card V), ((caroWeiPivots G σ).length : ℝ)) /
        ((Fintype.card V).factorial : ℝ) := by
  simp only [caroWeiPivotProb_def, ← Finset.sum_div]; congr 1
  simp_rw [← Finset.sum_boole (R := ℝ)]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_boole, show Finset.univ.filter (· ∈ caroWeiPivots G σ) =
    (caroWeiPivots G σ).toFinset by ext; simp]
  exact_mod_cast List.toFinset_card_of_nodup (caroWeiPivots_nodup G σ)

/-- If `G` has no `(r + 1)`-clique, the sum of all Caro–Wei pivot probabilities is at most `r`. -/
theorem sum_caroWeiPivotProb_le_of_cliqueFree {r : ℕ} (hcf : G.CliqueFree (r + 1)) :
    ∑ v : V, caroWeiPivotProb G v ≤ (r : ℝ) := by
  rw [sum_caroWeiPivotProb_eq_avg_length, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  calc ∑ σ : V ≃ Fin (Fintype.card V), ((caroWeiPivots G σ).length : ℝ)
      ≤ ∑ _σ : V ≃ Fin (Fintype.card V), (r : ℝ) := Finset.sum_le_sum fun σ _ ↦ by
        rw [caroWeiPivots_length_eq]; exact_mod_cast caroWeiBlocks_length_le_of_cliqueFree G σ hcf
    _ = (r : ℝ) * ((Fintype.card V).factorial : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, card_equiv_fin V, mul_comm]

/-- The expected total weight of edges separated by the Caro–Wei partition equals the weighted sum
of separation probabilities over adjacent pairs. -/
theorem avg_separated_weight_eq_sum_caroWeiSepProb (w : V → V → ℝ) :
    (∑ σ : V ≃ Fin (Fintype.card V), ∑ u : V, ∑ v : V,
        if G.Adj u v ∧ caroWeiBlockIdx G σ u ≠ caroWeiBlockIdx G σ v then w u v else 0) /
      ((Fintype.card V).factorial : ℝ) =
      ∑ u : V, ∑ v : V, if G.Adj u v then caroWeiSepProb G u v * w u v else 0 := by
  rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : G.Adj u v
  · simp only [huv, true_and, ↓reduceIte, caroWeiSepProb_def, div_mul_eq_mul_div]
    congr 1; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  · simp [huv]

end Probabilities

/-! ### 3. Order-Preserving Restriction and First-Pivot Recurrences -/

section Recurrences

private lemma card_coe_set {V : Type*} (T : Finset V) :
    Fintype.card ↥(T : Set V) = T.card := by simp

private lemma filter_map_subtype {V : Type*} (T : Finset V) (S : Finset ↥(T : Set V))
    (p : V → Prop) [DecidablePred p] :
    (S.map ⟨Subtype.val, Subtype.val_injective⟩).filter p =
      (S.filter fun z ↦ p z.1).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext y; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨z, hz, h⟩, hp⟩ ↦ ⟨z, ⟨hz, h ▸ hp⟩, h⟩, fun ⟨z, ⟨hz, hp⟩, h⟩ ↦ ⟨⟨z, hz, h⟩, h ▸ hp⟩⟩

private lemma sdiff_eq_insert_sdiff_insert {α : Type*} [DecidableEq α] (A B : Finset α) {v : α}
    (hvA : v ∈ A) (hvB : v ∉ B) : A \ B = insert v (A \ insert v B) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
  exact ⟨fun ⟨hA, hB⟩ ↦ if h : x = v then Or.inl h else Or.inr ⟨hA, by tauto⟩,
    fun h ↦ h.elim (· ▸ ⟨hvA, hvB⟩) (fun ⟨hA, hn⟩ ↦ ⟨hA, fun hB ↦ hn (Or.inr hB)⟩)⟩

variable {V : Type*} [Fintype V]

private lemma mem_nb_symm (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V}
    (h : b ∈ G.neighborFinset a) : a ∈ (G.neighborFinset b : Set V) :=
  (G.mem_neighborFinset b a).mpr ((G.mem_neighborFinset a b).mp h).symm

private lemma filter_adj_eq_map_nb (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    Finset.univ.filter (G.Adj w) = (Finset.univ : Finset ↥(G.neighborFinset w : Set V)).map
      ⟨Subtype.val, Subtype.val_injective⟩ := by ext x; simp [SimpleGraph.mem_neighborFinset]

private noncomputable def restrictOrderEquiv (T : Finset V) (σ : V ≃ Fin (Fintype.card V)) :
    ↥(T : Set V) ≃ Fin (Fintype.card ↥(T : Set V)) :=
  ({ toFun := fun x ↦ ⟨σ x.1, Finset.mem_image_of_mem σ x.2⟩
     invFun := fun y ↦ ⟨σ.symm y.1, by
       rcases Finset.mem_image.mp y.2 with ⟨z, hz, hEq⟩; simpa [← hEq] using hz⟩
     left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
     right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) } :
      ↥(T : Set V) ≃ ↥(T.image σ : Set (Fin (Fintype.card V)))).trans
    (((T.image σ).orderIsoOfFin (Finset.card_image_of_injective T σ.injective)).symm.trans
      (Fin.castOrderIso (card_coe_set T).symm)).toEquiv

private lemma restrictOrderEquiv_le_iff (T : Finset V) (σ : V ≃ Fin (Fintype.card V))
    (a b : ↥(T : Set V)) : restrictOrderEquiv T σ a ≤ restrictOrderEquiv T σ b ↔ σ a.1 ≤ σ b.1 := by
  simp only [restrictOrderEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv]
  exact OrderIso.le_iff_le _

private lemma restrictOrderEquiv_comp_perm [DecidableEq V] (T : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (π : Equiv.Perm ↥(T : Set V)) :
    restrictOrderEquiv T ((Equiv.Perm.ofSubtype π).trans σ) = π.trans (restrictOrderEquiv T σ) := by
  have him : T.image ((Equiv.Perm.ofSubtype π).trans σ) = T.image σ := by
    ext y; simp only [Finset.mem_image, Equiv.trans_apply]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨(π ⟨x, hx⟩).1, (π ⟨x, hx⟩).2, by
        simpa [Equiv.Perm.ofSubtype_apply_of_mem _ hx] using h⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨(π.symm ⟨x, hx⟩).1, (π.symm ⟨x, hx⟩).2, by
        rw [Equiv.Perm.ofSubtype_apply_of_mem _ (π.symm ⟨x, hx⟩).2]; simpa using h⟩⟩
  have hcast : ∀ (S₁ S₂ : Finset (Fin (Fintype.card V))) (h : S₁ = S₂)
      (h₁ : S₁.card = T.card) (h₂ : S₂.card = T.card) (a : ↥(S₁ : Set _)),
      ((S₁.orderIsoOfFin h₁).symm a).val = ((S₂.orderIsoOfFin h₂).symm ⟨a.1, h ▸ a.2⟩).val := by
    rintro S _ rfl _ _ _; rfl
  ext x; simp only [restrictOrderEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv,
    OrderIso.trans_apply, Fin.castOrderIso_apply, Fin.val_cast]
  rw [hcast _ _ him _ (Finset.card_image_of_injective T σ.injective)]
  congr 2; ext; simp [Equiv.Perm.ofSubtype_apply_of_mem _ x.2]

private lemma caroWeiMin_induce (T : Finset V) (σ : V ≃ Fin (Fintype.card V))
    (S : Finset ↥(T : Set V)) (hS : S.Nonempty) :
    caroWeiMin σ (S.map ⟨Subtype.val, Subtype.val_injective⟩) hS.map =
      (caroWeiMin (restrictOrderEquiv T σ) S hS).1 := by
  rw [caroWeiMin_eq_iff]
  refine ⟨Finset.mem_map.mpr ⟨caroWeiMin (restrictOrderEquiv T σ) S hS,
    caroWeiMin_mem _ S hS, rfl⟩, fun y hy ↦ ?_⟩
  rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
  exact (restrictOrderEquiv_le_iff T σ _ z).mp (caroWeiMin_le _ S hS hz)

private lemma caroWeiAux_map_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (σ : V ≃ Fin (Fintype.card V)) (S : Finset ↥(T : Set V)) :
    caroWeiPivotsAux G σ (S.map ⟨Subtype.val, Subtype.val_injective⟩) =
      (caroWeiPivotsAux (G.induce (T : Set V)) (restrictOrderEquiv T σ) S).map Subtype.val ∧
    caroWeiBlocksAux G σ (S.map ⟨Subtype.val, Subtype.val_injective⟩) =
      (caroWeiBlocksAux (G.induce (T : Set V)) (restrictOrderEquiv T σ) S).map
        (Finset.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  induction S using Finset.strongInduction with | H S ih =>
  by_cases hS : S.Nonempty
  · obtain ⟨hp, hb⟩ :=
      ih _ (caroWeiAux_ssubset (G.induce (T : Set V)) (restrictOrderEquiv T σ) hS)
    exact ⟨by rw [caroWeiPivotsAux_of_nonempty _ _ hS.map, caroWeiPivotsAux_of_nonempty _ _ hS,
        caroWeiMin_induce T σ S hS, List.map_cons, filter_map_subtype T S]; exact congrArg _ hp,
      by rw [caroWeiBlocksAux_of_nonempty _ _ hS.map, caroWeiBlocksAux_of_nonempty _ _ hS,
        caroWeiMin_induce T σ S hS, List.map_cons, filter_map_subtype T S,
        filter_map_subtype T S]; exact congrArg _ hb⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

private noncomputable def firstTerm [DecidableEq V] (w : V)
    (Q : (V ≃ Fin (Fintype.card V)) → Prop) [DecidablePred Q] : ℝ :=
  (Fintype.card V : ℝ) * (((Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦
    σ w = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩ ∧ Q σ).card : ℝ) / ((Fintype.card V).factorial : ℝ))

private lemma card_filter_partition_first [DecidableEq V] (hpos : 0 < Fintype.card V)
    (Q : (V ≃ Fin (Fintype.card V)) → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card = ∑ w : V, (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦
      σ w = ⟨0, hpos⟩ ∧ Q σ).card := by
  rw [← Finset.card_biUnion]
  · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hQ ↦ ⟨σ.symm ⟨0, hpos⟩, by simp, hQ⟩, fun ⟨_, _, hQ⟩ ↦ hQ⟩
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun σ h1 h2 ↦
      hne (σ.injective ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))

private lemma firstTerm_sum [DecidableEq V] (hpos : 0 < Fintype.card V)
    (Q : (V ≃ Fin (Fintype.card V)) → Prop) [DecidablePred Q] :
    (Fintype.card V : ℝ) * (((Finset.univ.filter Q).card : ℝ) /
      ((Fintype.card V).factorial : ℝ)) = ∑ w : V, firstTerm w Q := by
  simp only [firstTerm, card_filter_partition_first hpos Q, Nat.cast_sum, Finset.sum_div,
    Finset.mul_sum]

private lemma card_filter_first_vertex_mul [DecidableEq V] (w : V) :
    Fintype.card V * (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦
      σ w = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩).card = (Fintype.card V).factorial := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  have hconst : ∀ u : V, (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦
      σ u = ⟨0, hpos⟩).card = (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦
      σ w = ⟨0, hpos⟩).card := fun u ↦ Finset.card_equiv
    { toFun := fun σ ↦ (Equiv.swap u w).trans σ, invFun := fun σ ↦ (Equiv.swap u w).trans σ
      left_inv := fun σ ↦ by ext x; simp, right_inv := fun σ ↦ by ext x; simp } (fun _ ↦ by simp)
  simpa [hconst, Finset.sum_const, smul_eq_mul, card_equiv_fin V] using
    (card_filter_partition_first hpos (fun _ ↦ True)).symm

private lemma firstTerm_restrict [DecidableEq V] {w : V} {T : Finset V} (hw : w ∉ T)
    (P : (↥(T : Set V) ≃ Fin (Fintype.card ↥(T : Set V))) → Prop) [DecidablePred P]
    (Q : (V ≃ Fin (Fintype.card V)) → Prop) [DecidablePred Q]
    (hQP : ∀ σ : V ≃ Fin (Fintype.card V),
      σ w = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩ → (Q σ ↔ P (restrictOrderEquiv T σ))) :
    firstTerm w Q =
      ((Finset.univ.filter P).card : ℝ) / ((Fintype.card ↥(T : Set V)).factorial : ℝ) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  set Fw : Finset (V ≃ Fin (Fintype.card V)) := Finset.univ.filter fun σ ↦ σ w = ⟨0, hpos⟩
  let τ₀ := Fintype.equivFin ↥(T : Set V)
  set c := (Fw.filter fun σ ↦ restrictOrderEquiv T σ = τ₀).card
  have hfiber : ∀ τ, (Fw.filter fun σ ↦ restrictOrderEquiv T σ = τ).card = c := fun τ ↦ by
    let π : Equiv.Perm ↥(T : Set V) := τ₀.trans τ.symm
    refine Finset.card_equiv
      { toFun := fun σ ↦ (Equiv.Perm.ofSubtype π).trans σ
        invFun := fun σ ↦ (Equiv.Perm.ofSubtype π⁻¹).trans σ
        left_inv := fun σ ↦ Equiv.ext fun x ↦ by
          change σ ((Equiv.Perm.ofSubtype π * Equiv.Perm.ofSubtype π⁻¹) x) = σ x
          rw [← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
        right_inv := fun σ ↦ Equiv.ext fun x ↦ by
          change σ ((Equiv.Perm.ofSubtype π⁻¹ * Equiv.Perm.ofSubtype π) x) = σ x
          rw [← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] } fun σ ↦ by
      simp only [Fw, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk,
        Equiv.trans_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ hw, restrictOrderEquiv_comp_perm]
      exact and_congr_right fun _ ↦ ⟨fun h ↦ Equiv.ext fun x ↦ by simp [h, π],
        fun h ↦ Equiv.ext fun x ↦ by simpa [π] using Equiv.congr_fun h (π.symm x)⟩
  have hbi : ∀ s : Finset (↥(T : Set V) ≃ Fin (Fintype.card ↥(T : Set V))),
      (Fw.filter fun σ ↦ restrictOrderEquiv T σ ∈ s).card = s.card * c := fun s ↦ by
    rw [show Fw.filter (fun σ ↦ restrictOrderEquiv T σ ∈ s) =
        s.biUnion (fun τ ↦ Fw.filter fun σ ↦ restrictOrderEquiv T σ = τ) by ext; simp [and_comm],
      Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)),
      Finset.sum_congr rfl (fun τ _ ↦ hfiber τ), Finset.sum_const, smul_eq_mul]
  have hP := hbi (Finset.univ.filter P); have hA := hbi Finset.univ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, card_equiv_fin] at hA
  rw [firstTerm, show (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦
      σ w = ⟨0, hpos⟩ ∧ Q σ) = Fw.filter fun σ ↦ P (restrictOrderEquiv T σ) by
        ext σ; simp only [Fw, Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right (hQP σ),
    mul_div_assoc', div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  exact_mod_cast (by
    rw [hP, ← card_filter_first_vertex_mul w]; change _ * (_ * c) * _ = _ * (_ * Fw.card)
    rw [hA]; ring : Fintype.card V * (Fw.filter fun σ ↦ P (restrictOrderEquiv T σ)).card *
      (Fintype.card ↥(T : Set V)).factorial =
        (Finset.univ.filter P).card * (Fintype.card V).factorial)

private lemma firstTerm_eq_one [DecidableEq V] (w : V)
    (Q : (V ≃ Fin (Fintype.card V)) → Prop) [DecidablePred Q]
    (hQ : ∀ σ, σ w = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩ → Q σ) : firstTerm w Q = 1 := by
  rw [firstTerm, show (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦
      σ w = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩ ∧ Q σ) =
      Finset.univ.filter fun σ ↦ σ w = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩ by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        exact hQ σ,
    mul_div_assoc', div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  exact_mod_cast card_filter_first_vertex_mul w

private lemma firstTerm_eq_zero [DecidableEq V] (w : V)
    (Q : (V ≃ Fin (Fintype.card V)) → Prop) [DecidablePred Q]
    (hQ : ∀ σ, σ w = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩ → ¬ Q σ) : firstTerm w Q = 0 := by
  rw [firstTerm, show (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦
      σ w = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩ ∧ Q σ) = ∅ by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; exact fun ⟨h0, h⟩ ↦ hQ σ h0 h]; simp

private lemma mem_caroWeiPivots_of_first_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) {w : V}
    (h0 : σ w = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩) (v : V) :
    v ∈ caroWeiPivots G σ ↔ v = w ∨ ∃ hv : v ∈ (G.neighborFinset w : Set V),
      ⟨v, hv⟩ ∈ caroWeiPivots (G.induce (G.neighborFinset w : Set V))
        (restrictOrderEquiv (G.neighborFinset w) σ) := by
  rw [caroWeiPivots_def, caroWeiPivotsAux_of_nonempty _ _ (Finset.univ_nonempty_iff.mpr ⟨w⟩),
    caroWeiMin_univ_eq_of_eq_zero σ h0, filter_adj_eq_map_nb, (caroWeiAux_map_induce G _ σ _).1,
    List.mem_cons, List.mem_map]
  exact ⟨fun h ↦ h.elim Or.inl (fun ⟨⟨_, hx⟩, hm, hEq⟩ ↦ Or.inr ⟨hEq ▸ hx, hEq ▸ hm⟩),
    fun h ↦ h.elim Or.inl (fun ⟨hv, hm⟩ ↦ Or.inr ⟨⟨v, hv⟩, hm, rfl⟩)⟩

private lemma caroWeiBlockIdx_ne_of_first_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) {w : V}
    (h0 : σ w = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩) (u v : V) :
    caroWeiBlockIdx G σ u ≠ caroWeiBlockIdx G σ v ↔
      (G.Adj w u ∧ ¬ G.Adj w v) ∨ (¬ G.Adj w u ∧ G.Adj w v) ∨
        ∃ (hu : u ∈ (G.neighborFinset w : Set V)) (hv : v ∈ (G.neighborFinset w : Set V)),
          caroWeiBlockIdx (G.induce (G.neighborFinset w : Set V))
              (restrictOrderEquiv (G.neighborFinset w) σ) ⟨u, hu⟩ ≠
            caroWeiBlockIdx (G.induce (G.neighborFinset w : Set V))
              (restrictOrderEquiv (G.neighborFinset w) σ) ⟨v, hv⟩ := by
  let Gw := G.induce (G.neighborFinset w : Set V)
  let τ := restrictOrderEquiv (G.neighborFinset w) σ
  have hblk : caroWeiBlocks G σ = (Finset.univ.filter fun y ↦ ¬ G.Adj w y) ::
      (caroWeiBlocks Gw τ).map (Finset.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    rw [caroWeiBlocks_def, caroWeiBlocksAux_of_nonempty _ _ (Finset.univ_nonempty_iff.mpr ⟨w⟩),
      caroWeiMin_univ_eq_of_eq_zero σ h0, filter_adj_eq_map_nb, (caroWeiAux_map_induce G _ σ _).2]
    rfl
  have h0_idx : ∀ x, ¬ G.Adj w x → (caroWeiBlockIdx G σ x).val = 0 := fun x hx ↦ by
    rw [(caroWeiBlockIdx_eq_iff G σ x ⟨0, by rw [hblk]; simp⟩).mpr (by simp [hblk, hx])]
  have h1_idx : ∀ (x : V) (hx : x ∈ (G.neighborFinset w : Set V)),
      (caroWeiBlockIdx G σ x).val = (caroWeiBlockIdx Gw τ ⟨x, hx⟩).val + 1 := fun x hx ↦ by
    set i := caroWeiBlockIdx Gw τ ⟨x, hx⟩
    have hi : i.val + 1 < (caroWeiBlocks G σ).length := by
      rw [hblk, List.length_cons, List.length_map]; exact Nat.succ_lt_succ i.2
    rw [(caroWeiBlockIdx_eq_iff G σ x ⟨i.val + 1, hi⟩).mpr (by
      rw [show (caroWeiBlocks G σ)[(⟨i.val + 1, hi⟩ : Fin _)] = (caroWeiBlocks G σ)[i.val + 1]'hi
          from rfl, List.getElem_of_eq hblk, List.getElem_cons_succ, List.getElem_map]
      exact Finset.mem_map.mpr ⟨⟨x, hx⟩, mem_caroWeiBlocks_caroWeiBlockIdx _ _ _, rfl⟩)]
  by_cases hu : G.Adj w u <;> by_cases hv : G.Adj w v
  · have huT := (G.mem_neighborFinset w u).mpr hu; have hvT := (G.mem_neighborFinset w v).mpr hv
    simp only [hu, hv, not_true_eq_false, and_false, false_and, false_or, ne_eq, ← Fin.val_inj]
    rw [h1_idx u huT, h1_idx v hvT, Nat.add_right_cancel_iff]
    exact ⟨fun h ↦ ⟨huT, hvT, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  · simp only [hu, hv, not_false_eq_true, and_true, true_or, iff_true, ne_eq, ← Fin.val_inj]
    rw [h1_idx u ((G.mem_neighborFinset w u).mpr hu), h0_idx v hv]; omega
  · simp only [hu, hv, not_false_eq_true, and_true, true_or, or_true, iff_true, ne_eq,
      ← Fin.val_inj]
    rw [h0_idx u hu, h1_idx v ((G.mem_neighborFinset w v).mpr hv)]; omega
  · exact by simp [hu, hv, Fin.ext ((h0_idx u hu).trans (h0_idx v hv).symm)]

/-- First-pivot recurrence for the Caro–Wei pivot probability of a vertex `v`. -/
theorem card_mul_caroWeiPivotProb_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    (Fintype.card V : ℝ) * caroWeiPivotProb G v =
      1 + ∑ w ∈ (G.neighborFinset v).attach,
        caroWeiPivotProb (G.induce (G.neighborFinset w.1 : Set V))
          ⟨v, (G.mem_neighborFinset w.1 v).mpr ((G.mem_neighborFinset v w.1).mp w.2).symm⟩ := by
  rw [caroWeiPivotProb_def, firstTerm_sum (Fintype.card_pos_iff.mpr ⟨v⟩),
    ← Finset.sum_subset (Finset.subset_univ (insert v (G.neighborFinset v))) (fun w _ hw ↦ ?_),
    Finset.sum_insert (by simp [SimpleGraph.mem_neighborFinset]), ← Finset.sum_attach]
  · refine congrArg₂ (· + ·) (firstTerm_eq_one v _ fun σ h0 ↦
      (mem_caroWeiPivots_of_first_eq G σ h0 v).mpr (Or.inl rfl))
      (Finset.sum_congr rfl fun w _ ↦ ?_)
    rw [caroWeiPivotProb_def]
    convert firstTerm_restrict (w := w.1) (T := G.neighborFinset w.1)
      (by simp [SimpleGraph.mem_neighborFinset])
      (fun τ ↦ ⟨v, mem_nb_symm G w.2⟩ ∈ caroWeiPivots (G.induce (G.neighborFinset w.1 : Set V)) τ)
      (fun σ ↦ v ∈ caroWeiPivots G σ)
      (fun σ h0 ↦ (mem_caroWeiPivots_of_first_eq G σ h0 v).trans
        ⟨fun h ↦ h.elim (fun h ↦ ((G.ne_of_adj ((G.mem_neighborFinset v w.1).mp w.2)) h).elim)
          (fun ⟨_, hm⟩ ↦ hm), fun hm ↦ Or.inr ⟨mem_nb_symm G w.2, hm⟩⟩)
  · simp only [Finset.mem_insert, not_or] at hw
    exact firstTerm_eq_zero w _ fun σ h0 hm ↦
      ((mem_caroWeiPivots_of_first_eq G σ h0 v).mp hm).elim (fun h ↦ hw.1 h.symm)
        (fun ⟨hvT, _⟩ ↦ hw.2 (mem_nb_symm G hvT))

/-- First-pivot recurrence for the Caro–Wei separation probability of an adjacent pair `u, v`. -/
theorem card_mul_caroWeiSepProb_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    (Fintype.card V : ℝ) * caroWeiSepProb G u v =
      1 + ((G.neighborFinset v \ G.neighborFinset u).card : ℝ) +
        ((G.neighborFinset u \ insert v (G.neighborFinset v)).card : ℝ) +
        ∑ w ∈ (G.neighborFinset v ∩ G.neighborFinset u).attach,
          caroWeiSepProb (G.induce (G.neighborFinset w.1 : Set V))
            ⟨u, (G.mem_neighborFinset w.1 u).mpr
              ((G.mem_neighborFinset u w.1).mp (Finset.mem_inter.mp w.2).2).symm⟩
            ⟨v, (G.mem_neighborFinset w.1 v).mpr
              ((G.mem_neighborFinset v w.1).mp (Finset.mem_inter.mp w.2).1).symm⟩ := by
  set N_both := G.neighborFinset v ∩ G.neighborFinset u
  set N_xor := (G.neighborFinset v \ G.neighborFinset u) ∪ (G.neighborFinset u \ G.neighborFinset v)
  rw [caroWeiSepProb_def, firstTerm_sum (Fintype.card_pos_iff.mpr ⟨v⟩),
    ← Finset.sum_subset (Finset.subset_univ (N_xor ∪ N_both)) (fun w _ hw ↦ ?_),
    Finset.sum_union (Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      simp only [N_xor, N_both, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at h1 h2
      tauto), ← Finset.sum_attach (s := N_both)]
  · congr 1
    · rw [Finset.sum_congr rfl fun w hw ↦ by
          simp only [N_xor, Finset.mem_union, Finset.mem_sdiff,
            SimpleGraph.mem_neighborFinset] at hw
          exact firstTerm_eq_one w _ fun σ h0 ↦ (caroWeiBlockIdx_ne_of_first_eq G σ h0 u v).mpr
            (hw.elim (fun ⟨hv, hu⟩ ↦ Or.inr (Or.inl ⟨fun h ↦ hu h.symm, hv.symm⟩))
              (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hu.symm, fun h ↦ hv h.symm⟩)),
        Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
        sdiff_eq_insert_sdiff_insert _ _ ((G.mem_neighborFinset u v).mpr huv)
          (by simp [SimpleGraph.mem_neighborFinset]), Finset.card_insert_of_notMem (by simp)]
      push_cast; ring
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      have huT := mem_nb_symm G (Finset.mem_inter.mp w.2).2
      have hvT := mem_nb_symm G (Finset.mem_inter.mp w.2).1
      rw [caroWeiSepProb_def]
      exact firstTerm_restrict (w := w.1) (T := G.neighborFinset w.1)
        (by simp [SimpleGraph.mem_neighborFinset])
        (fun τ ↦ caroWeiBlockIdx (G.induce (G.neighborFinset w.1 : Set V)) τ ⟨u, huT⟩ ≠
          caroWeiBlockIdx (G.induce (G.neighborFinset w.1 : Set V)) τ ⟨v, hvT⟩)
        (fun σ ↦ caroWeiBlockIdx G σ u ≠ caroWeiBlockIdx G σ v)
        (fun σ h0 ↦ (caroWeiBlockIdx_ne_of_first_eq G σ h0 u v).trans
          ⟨fun h ↦ h.elim (fun ⟨_, h⟩ ↦ (h ((G.mem_neighborFinset w.1 v).mp hvT)).elim)
            (fun h ↦ h.elim (fun ⟨h, _⟩ ↦ (h ((G.mem_neighborFinset w.1 u).mp huT)).elim)
              (fun ⟨_, _, hne⟩ ↦ hne)), fun hne ↦ Or.inr (Or.inr ⟨huT, hvT, hne⟩)⟩)
  · simp only [N_xor, N_both, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset] at hw
    exact firstTerm_eq_zero w _ fun σ h0 hne ↦ by
      rcases (caroWeiBlockIdx_ne_of_first_eq G σ h0 u v).mp hne with ⟨h, _⟩ | ⟨_, h⟩ | ⟨huT, _, _⟩
      · exact hw (by by_cases hv : G.Adj v w <;> simp [hv, h.symm])
      · exact hw (by by_cases hu : G.Adj u w <;> simp [hu, h.symm])
      · exact hw (by
          by_cases hv : G.Adj v w <;> simp [hv, ((G.mem_neighborFinset w u).mp huT).symm])

end Recurrences

/-! ### 4. Algebraic Harmonic Inequality and Liu–Tang–Zhang Local Harmonic Inequality -/

section LocalHarmonic

private lemma two_var_harmonic_symm {x y b₁ b₂ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    2 * x * y ≤ (y ^ 2 * b₁ + x ^ 2 / (1 + b₁)) + (x ^ 2 * b₂ + y ^ 2 / (1 + b₂)) := by
  suffices h : ∀ {a c d₁ d₂ : ℝ}, 0 ≤ a → a ≤ c → 0 ≤ d₁ → 0 ≤ d₂ →
      2 * a * c ≤ (c ^ 2 * d₁ + a ^ 2 / (1 + d₁)) + (a ^ 2 * d₂ + c ^ 2 / (1 + d₂)) from
    (le_total x y).elim (h hx · hb₁ hb₂) (fun hyx ↦ by linarith [h hy hyx hb₂ hb₁])
  intro a c d₁ d₂ ha hac hd₁ hd₂
  have hp1 : 0 < 1 + d₁ := by linarith
  have hp2 : 0 < 1 + d₂ := by linarith
  have h1 : 0 ≤ d₁ * ((c ^ 2 - a ^ 2) + c ^ 2 * d₁) / (1 + d₁) :=
    div_nonneg (mul_nonneg hd₁ (add_nonneg (by nlinarith) (mul_nonneg (sq_nonneg c) hd₁))) hp1.le
  have h2 : 0 ≤ (a * (1 + d₂) - c) ^ 2 / (1 + d₂) := div_nonneg (sq_nonneg _) hp2.le
  have e1 : c ^ 2 * d₁ + a ^ 2 / (1 + d₁) - a ^ 2 =
      d₁ * ((c ^ 2 - a ^ 2) + c ^ 2 * d₁) / (1 + d₁) := by field_simp; ring
  have e2 : a ^ 2 * d₂ + c ^ 2 / (1 + d₂) - (2 * a * c - a ^ 2) =
      (a * (1 + d₂) - c) ^ 2 / (1 + d₂) := by field_simp; ring
  linarith

/-- Symmetrized algebraic harmonic inequality: for any finite index type `I` and any nonnegative
matrix `b : I → I → ℝ`, setting `D i = (∑ r, b r i) + ∑ j, 1 / (1 + b i j)` yields
`∑ i, 1 / D i ≤ 1`. -/
theorem sum_inv_add_sum_inv_one_add_le_one {I : Type*} [Fintype I] (b : I → I → ℝ)
    (hb : ∀ i j, 0 ≤ b i j) :
    ∑ i : I, 1 / ((∑ r : I, b r i) + ∑ j : I, 1 / (1 + b i j)) ≤ 1 := by
  by_cases hI : IsEmpty I
  · simp
  · have : Nonempty I := not_isEmpty_iff.mp hI
    set D : I → ℝ := fun i ↦ (∑ r : I, b r i) + ∑ j : I, 1 / (1 + b i j)
    have hD : ∀ i, 0 < D i := fun i ↦ add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun r _ ↦ hb r i)
      (Finset.sum_pos (fun j _ ↦ one_div_pos.mpr (by linarith [hb i j])) Finset.univ_nonempty)
    set t : I → ℝ := fun i ↦ 1 / D i; set S : ℝ := ∑ i : I, t i
    have ht : ∀ i, 0 < t i := fun i ↦ one_div_pos.mpr (hD i)
    have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ ht i) Finset.univ_nonempty
    have hS : S = ∑ i : I, ∑ j : I, (t j ^ 2 * b i j + t i ^ 2 / (1 + b i j)) := by
      rw [show S = ∑ i : I, t i ^ 2 * D i from Finset.sum_congr rfl fun i _ ↦ by
        have := (hD i).ne'; simp only [t]; field_simp]
      simp_rw [D, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_one_div]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have h2S : 2 * S ^ 2 ≤ 2 * S := by
      rw [show 2 * S ^ 2 = ∑ i : I, ∑ j : I, 2 * t i * t j by
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
        show 2 * S = ∑ i : I, ∑ j : I, ((t j ^ 2 * b i j + t i ^ 2 / (1 + b i j)) +
            (t i ^ 2 * b j i + t j ^ 2 / (1 + b j i))) by
          rw [two_mul]; conv_lhs => arg 1; rw [hS]
          conv_lhs => arg 2; rw [hS, Finset.sum_comm]
          simp_rw [← Finset.sum_add_distrib]]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        two_var_harmonic_symm (ht i).le (ht j).le (hb i j) (hb j i)
    nlinarith

private lemma one_div_one_add_one_div_sub_one {p : ℝ} (hp : p ≠ 0) :
    1 / (1 + (1 / p - 1)) = p := by field_simp; ring

private lemma caroWei_local_harmonic_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (_hcard : Fintype.card V = n) (v : V),
      1 / caroWeiPivotProb G v + ∑ u ∈ G.neighborFinset v, 1 / caroWeiSepProb G u v ≤
        (Fintype.card V : ℝ) := by
  induction n using Nat.strongRecOn with | ind n ih =>
  intro V _ _ G _ hcard v
  let N := G.neighborFinset; let Gnb (x : V) := G.induce (N x : Set V); let I := Option ↥(N v)
  let b : I → I → ℝ := fun i j ↦ match i, j with
    | _, none => 0
    | none, some w => 1 / caroWeiPivotProb (Gnb w.1) ⟨v, mem_nb_symm G w.2⟩ - 1
    | some u, some w => if h : G.Adj u.1 w.1 then
        1 / caroWeiSepProb (Gnb w.1) ⟨u.1, (G.mem_neighborFinset w.1 u.1).mpr h.symm⟩
          ⟨v, mem_nb_symm G w.2⟩ - 1 else 0
  have hb : ∀ i j : I, 0 ≤ b i j := fun i j ↦ by
    rcases i with _ | u <;> rcases j with _ | w <;> try exact le_rfl
    · simp only [b, sub_nonneg, le_div_iff₀ (caroWeiPivotProb_pos _ _), one_mul]
      exact caroWeiPivotProb_le_one _ _
    · simp only [b]; split_ifs with h
      · have hp := caroWeiSepProb_pos (Gnb w.1)
          (u := ⟨u.1, (G.mem_neighborFinset w.1 u.1).mpr h.symm⟩) (v := ⟨v, mem_nb_symm G w.2⟩)
          ((G.mem_neighborFinset v u.1).mp u.2).symm
        rw [sub_nonneg, le_div_iff₀ hp, one_mul]; exact caroWeiSepProb_le_one _ _ _
      · exact le_rfl
  let D : I → ℝ := fun i ↦ (∑ r : I, b r i) + ∑ j : I, 1 / (1 + b i j)
  have hD : ∀ i, 0 < D i := fun i ↦ add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun r _ ↦ hb r i)
    (Finset.sum_pos (fun j _ ↦ one_div_pos.mpr (by linarith [hb i j])) ⟨none, Finset.mem_univ _⟩)
  have hDv : D none = (Fintype.card V : ℝ) * caroWeiPivotProb G v := by
    change (∑ r : I, b r none) + ∑ j : I, 1 / (1 + b none j) = _
    rw [Finset.sum_eq_zero fun r _ ↦ by cases r <;> rfl, zero_add, Fintype.sum_option,
      show 1 / (1 + b none none) = 1 by norm_num [b],
      Finset.sum_coe_sort_eq_attach (N v) (fun w ↦ 1 / (1 + b none (some w))),
      card_mul_caroWeiPivotProb_eq]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun w _ ↦
      one_div_one_add_one_div_sub_one (caroWeiPivotProb_pos _ _).ne')
  have hDu : ∀ u : ↥(N v), D (some u) ≤ (Fintype.card V : ℝ) * caroWeiSepProb G u.1 v := fun u ↦ by
    set vu : ↥(N u.1 : Set V) := ⟨v, mem_nb_symm G u.2⟩
    have hu : G.Adj v u.1 := (G.mem_neighborFinset v u.1).mp u.2
    have hIH := ih _ (by
      rw [card_coe_set, ← hcard]; exact Finset.card_lt_card ⟨Finset.subset_univ _, fun h ↦
        G.loopless.irrefl u.1 ((G.mem_neighborFinset u.1 u.1).mp (h (Finset.mem_univ u.1)))⟩)
      (Gnb u.1) rfl vu
    have hcol : ∑ r : I, b r (some u) ≤ ((N u.1 \ insert v (N v)).card : ℝ) := by
      rw [Fintype.sum_option, show ∑ r : ↥(N v), b (some r) (some u) =
            ∑ z ∈ (Gnb u.1).neighborFinset vu, (1 / caroWeiSepProb (Gnb u.1) z vu - 1) by
          rw [← Finset.sum_filter_of_ne (p := fun r : ↥(N v) ↦ G.Adj r.1 u.1)
            (fun r _ hne ↦ by_contra fun h ↦ hne (by simp [b, h]))]
          exact Finset.sum_bij
            (fun r hr ↦ ⟨r.1, (G.mem_neighborFinset u.1 r.1).mpr (Finset.mem_filter.mp hr).2.symm⟩)
            (fun r _ ↦ ((Gnb u.1).mem_neighborFinset vu _).mpr
              ((G.mem_neighborFinset v r.1).mp r.2))
            (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun z hz ↦ ⟨⟨z.1, (G.mem_neighborFinset v z.1).mpr
              (((Gnb u.1).mem_neighborFinset vu z).mp hz)⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ((G.mem_neighborFinset u.1 z.1).mp z.2).symm⟩, rfl⟩)
            (fun r hr ↦ by simp [b, (Finset.mem_filter.mp hr).2, Gnb, vu]),
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hpart : ((N u.1 \ insert v (N v)).card : ℝ) + 1 +
          (((Gnb u.1).neighborFinset vu).card : ℝ) = ((N u.1).card : ℝ) := by
        exact_mod_cast (by
          rw [show ((Gnb u.1).neighborFinset vu).card = (N u.1 ∩ N v).card by
            rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]; congr 1
            ext x; simp [Gnb, N, vu, SimpleGraph.mem_neighborFinset, and_comm]]
          have h := Finset.card_sdiff_add_card_inter (N u.1) (N v)
          rw [sdiff_eq_insert_sdiff_insert _ _ (mem_nb_symm G u.2)
            (by simp [N, SimpleGraph.mem_neighborFinset]),
            Finset.card_insert_of_notMem (by simp)] at h; omega :
          (N u.1 \ insert v (N v)).card + 1 + ((Gnb u.1).neighborFinset vu).card = (N u.1).card)
      rw [card_coe_set] at hIH
      change (1 / caroWeiPivotProb (Gnb u.1) vu - 1) + _ ≤ _; linarith
    have hrow : ∑ j : I, 1 / (1 + b (some u) j) = 1 + ((N v \ N u.1).card : ℝ) +
        ∑ w ∈ (N v ∩ N u.1).attach, caroWeiSepProb (Gnb w.1)
          ⟨u.1, mem_nb_symm G (Finset.mem_inter.mp w.2).2⟩
          ⟨v, mem_nb_symm G (Finset.mem_inter.mp w.2).1⟩ := by
      rw [Fintype.sum_option, show 1 / (1 + b (some u) none) = 1 by norm_num [b],
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : ↥(N v) ↦ G.Adj u.1 w.1),
        Finset.sum_congr (s₁ := Finset.univ.filter fun w : ↥(N v) ↦ ¬ G.Adj u.1 w.1) rfl
          (g := fun _ ↦ (1 : ℝ)) (fun w hw ↦ by simp [b, (Finset.mem_filter.mp hw).2]),
        Finset.sum_const, nsmul_eq_mul, mul_one,
        show (Finset.univ.filter fun w : ↥(N v) ↦ ¬ G.Adj u.1 w.1).card = (N v \ N u.1).card by
          rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]; congr 1
          ext x; simp [N, SimpleGraph.mem_neighborFinset, and_comm],
        Finset.sum_bij (t := (N v ∩ N u.1).attach)
          (g := fun w ↦ caroWeiSepProb (Gnb w.1) ⟨u.1, mem_nb_symm G (Finset.mem_inter.mp w.2).2⟩
            ⟨v, mem_nb_symm G (Finset.mem_inter.mp w.2).1⟩)
          (fun w hw ↦ ⟨w.1, Finset.mem_inter.mpr
            ⟨w.2, (G.mem_neighborFinset u.1 w.1).mpr (Finset.mem_filter.mp hw).2⟩⟩)
          (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun w _ ↦ ⟨⟨w.1, (Finset.mem_inter.mp w.2).1⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (G.mem_neighborFinset u.1 w.1).mp (Finset.mem_inter.mp w.2).2⟩,
            rfl⟩)
          (fun w hw ↦ by
            have hju : G.Adj u.1 w.1 := (Finset.mem_filter.mp hw).2
            have hp := caroWeiSepProb_pos (Gnb w.1)
              (u := ⟨u.1, (G.mem_neighborFinset w.1 u.1).mpr hju.symm⟩)
              (v := ⟨v, mem_nb_symm G w.2⟩) hu.symm
            simp only [b, hju, ↓reduceDIte]; exact one_div_one_add_one_div_sub_one hp.ne')]; ring
    rw [card_mul_caroWeiSepProb_eq G hu.symm]
    change (∑ r : I, b r (some u)) + ∑ j : I, 1 / (1 + b (some u) j) ≤ _; linarith
  rw [← div_le_one (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)), add_div, Finset.sum_div]
  simp only [div_div, mul_comm (caroWeiPivotProb G v), mul_comm (caroWeiSepProb G _ v)]
  rw [← Finset.sum_coe_sort (N v) (fun x ↦ 1 / ((Fintype.card V : ℝ) * caroWeiSepProb G x v)),
    ← hDv]
  refine (add_le_add le_rfl (Finset.sum_le_sum fun u _ ↦
    one_div_le_one_div_of_le (hD (some u)) (hDu u))).trans ?_
  rw [← Fintype.sum_option (fun i : I ↦ 1 / D i)]; exact sum_inv_add_sum_inv_one_add_le_one b hb

/-- **Liu–Tang–Zhang (2026) Local Harmonic Inequality**: for every finite simple graph `G` and
every vertex `v`, `1 / p_v + ∑_{u ∈ N(v)} 1 / q_{uv} ≤ |V|`. -/
theorem caroWei_local_harmonic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    1 / caroWeiPivotProb G v + ∑ u ∈ G.neighborFinset v, 1 / caroWeiSepProb G u v ≤
      (Fintype.card V : ℝ) :=
  caroWei_local_harmonic_aux (Fintype.card V) G rfl v

/-- Global summed form of the Liu–Tang–Zhang local harmonic inequality. -/
theorem sum_inv_caroWeiPivotProb_add_sum_inv_caroWeiSepProb_le {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, 1 / caroWeiPivotProb G v) +
        ∑ v : V, ∑ u ∈ G.neighborFinset v, 1 / caroWeiSepProb G u v ≤
      (Fintype.card V : ℝ) ^ 2 := by
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum fun v _ ↦ caroWei_local_harmonic G v).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, sq])

end LocalHarmonic

/-! ### 5. Nontrivial Witnesses on `K₂` and `⊥` on `Fin 2` -/

section Witnesses

private lemma caroWeiPivotProb_eq_one_of_card_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 1) (v : V) :
    caroWeiPivotProb G v = 1 := by
  have h := card_mul_caroWeiPivotProb_eq G v
  rw [hcard, Finset.sum_eq_zero fun w _ ↦ False.elim (G.ne_of_adj
    ((G.mem_neighborFinset v w.1).mp w.2) ((Fintype.card_le_one_iff.mp hcard.le) v w.1))] at h
  norm_num at h; linarith

/-- On `K₂` (`⊤ : SimpleGraph (Fin 2)`), every vertex has Caro–Wei pivot probability `1`. -/
theorem caroWeiPivotProb_top_fin_two (v : Fin 2) :
    caroWeiPivotProb (⊤ : SimpleGraph (Fin 2)) v = 1 := by
  have h := card_mul_caroWeiPivotProb_eq (⊤ : SimpleGraph (Fin 2)) v
  have hnb : ∀ a : Fin 2, ((⊤ : SimpleGraph (Fin 2)).neighborFinset a).card = 1 := by decide
  rw [Finset.sum_congr rfl fun w _ ↦ caroWeiPivotProb_eq_one_of_card_one _
      (by rw [card_coe_set]; exact hnb w.1) _,
    Finset.sum_const, Finset.card_attach, hnb v, Fintype.card_fin] at h
  norm_num at h; linarith

/-- On `K₂` (`⊤ : SimpleGraph (Fin 2)`), `0` and `1` have separation probability `1`. -/
theorem caroWeiSepProb_top_fin_two : caroWeiSepProb (⊤ : SimpleGraph (Fin 2)) 0 1 = 1 := by
  let G : SimpleGraph (Fin 2) := ⊤
  have h := card_mul_caroWeiSepProb_eq G (u := 0) (v := 1) (by decide)
  rw [Finset.sum_eq_zero fun w _ ↦ ((by decide : ∀ x : Fin 2,
      x ∉ G.neighborFinset 1 ∩ G.neighborFinset 0) w.1 w.2).elim,
    (by decide : (G.neighborFinset 1 \ G.neighborFinset 0).card = 1),
    (by decide : (G.neighborFinset 0 \ insert 1 (G.neighborFinset 1)).card = 0),
    Fintype.card_fin] at h; norm_num at h; linarith

/-- On `⊥ : SimpleGraph (Fin 2)`, each vertex has Caro–Wei pivot probability `1 / 2`. -/
theorem caroWeiPivotProb_bot_fin_two (v : Fin 2) :
    caroWeiPivotProb (⊥ : SimpleGraph (Fin 2)) v = 1 / 2 := by
  have h := card_mul_caroWeiPivotProb_eq (⊥ : SimpleGraph (Fin 2)) v
  rw [Finset.sum_eq_zero fun w _ ↦ False.elim (((⊥ : SimpleGraph (Fin 2)).mem_neighborFinset v
      w.1).mp w.2), add_zero, Fintype.card_fin] at h; norm_num at h; linarith

/-- On `⊥ : SimpleGraph (Fin 2)`, vertices `0` and `1` are never separated. -/
theorem caroWeiSepProb_bot_fin_two : caroWeiSepProb (⊥ : SimpleGraph (Fin 2)) 0 1 = 0 := by
  have hcf : (⊥ : SimpleGraph (Fin 2)).CliqueFree 2 := fun s ⟨hcl, hc⟩ ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hc]; omega); exact hcl ha hb hab
  rw [caroWeiSepProb_def, show (Finset.univ.filter fun σ : Fin 2 ≃ Fin (Fintype.card (Fin 2)) ↦
      caroWeiBlockIdx (⊥ : SimpleGraph (Fin 2)) σ 0 ≠
        caroWeiBlockIdx (⊥ : SimpleGraph (Fin 2)) σ 1) = ∅ by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_not]
    have hle := caroWeiBlocks_length_le_of_cliqueFree (⊥ : SimpleGraph (Fin 2)) σ hcf
    exact Fin.ext (by have := (caroWeiBlockIdx (⊥ : SimpleGraph (Fin 2)) σ 0).2
                      have := (caroWeiBlockIdx (⊥ : SimpleGraph (Fin 2)) σ 1).2; omega)]; simp

end Witnesses

end SimpleGraph
