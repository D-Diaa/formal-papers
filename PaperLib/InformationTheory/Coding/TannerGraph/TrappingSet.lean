module

public import PaperLib.InformationTheory.Coding.TannerGraph
public import PaperLib.InformationTheory.Coding.TannerGraph.BeliefPropagation
public import PaperLib.InformationTheory.Coding.TannerGraph.Regular
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# Tanner Graph Trapping Sets, Neighborhood Expansion, and Cycle Variable Sets

This module develops trapping sets, breadth-first neighborhood expansion, and cycle variable
supports (parameterized by an arbitrary cycle-length predicate) for bipartite Tanner graphs under
standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.IsTrappingSetType`: $(a, b)$ trapping-set predicate on binary
  parity-check matrices.
* `PaperLib.InformationTheory.tannerStep`, `PaperLib.InformationTheory.tannerBall`,
  `PaperLib.InformationTheory.tannerBallVars`: computable adjacency closure, $r$-step Tanner balls,
  and variable-node projections.
* `PaperLib.InformationTheory.cycleVarSets`, `PaperLib.InformationTheory.boundedCycleVarSets`,
  `PaperLib.InformationTheory.expandedCycleVars`: variable-node supports of cycles satisfying a
  length predicate $P$, bounded-length cycle supports (`· ≤ k`), and their $r$-step expansions.

## Main results

* `PaperLib.InformationTheory.vnDegreeIn_eq_induced_degree`,
  `PaperLib.InformationTheory.isTrappingSetType_def`,
  `PaperLib.InformationTheory.isTrappingSetType_iff`,
  `PaperLib.InformationTheory.IsTrappingSetType.nonempty`,
  `PaperLib.InformationTheory.IsTrappingSetType.card_eq`,
  `PaperLib.InformationTheory.IsTrappingSetType.card_odd_checks`,
  `PaperLib.InformationTheory.IsTrappingSetType.isStoppingSet`,
  `PaperLib.InformationTheory.isTrappingSetType_submatrix`,
  `PaperLib.InformationTheory.isTrappingSetType_of_checkedBy_ne_zero`.
* `PaperLib.InformationTheory.tannerStep_def`, `PaperLib.InformationTheory.mem_tannerStep_iff`,
  `PaperLib.InformationTheory.subset_tannerStep`, `PaperLib.InformationTheory.tannerStep_mono`,
  `PaperLib.InformationTheory.tannerBall_def`, `PaperLib.InformationTheory.tannerBall_zero`,
  `PaperLib.InformationTheory.tannerBall_succ`, `PaperLib.InformationTheory.subset_tannerBall`,
  `PaperLib.InformationTheory.tannerBall_mono_set`,
  `PaperLib.InformationTheory.tannerBall_mono_radius`, `PaperLib.InformationTheory.tannerBall_add`,
  `PaperLib.InformationTheory.mem_tannerBall_iff_exists_walk`,
  `PaperLib.InformationTheory.mem_tannerBall_iff_dist_le`,
  `PaperLib.InformationTheory.tannerBallVars_def`,
  `PaperLib.InformationTheory.mem_tannerBallVars_iff`,
  `PaperLib.InformationTheory.tannerBallVars_map_inl_zero`,
  `PaperLib.InformationTheory.subset_tannerBallVars_map_inl`,
  `PaperLib.InformationTheory.tannerBallVars_mono_set`,
  `PaperLib.InformationTheory.tannerBallVars_mono_radius`.
* `PaperLib.InformationTheory.cycleVarSets_def`,
  `PaperLib.InformationTheory.mem_cycleVarSets_iff`,
  `PaperLib.InformationTheory.cycleVarSets_mono`,
  `PaperLib.InformationTheory.two_le_card_of_mem_cycleVarSets`,
  `PaperLib.InformationTheory.nonempty_of_mem_cycleVarSets`,
  `PaperLib.InformationTheory.cycleVarSets_submatrix`,
  `PaperLib.InformationTheory.boundedCycleVarSets_mono`,
  `PaperLib.InformationTheory.expandedCycleVars_def`,
  `PaperLib.InformationTheory.mem_expandedCycleVars_iff`,
  `PaperLib.InformationTheory.expandedCycleVars_mono_pred`,
  `PaperLib.InformationTheory.cycleVarSets_subset_expandedCycleVars_zero`,
  `PaperLib.InformationTheory.nonempty_of_mem_expandedCycleVars`.

* `\label{sec:tanner-ts}`: module scope and overview.
* `\label{def:tanner-ts-type}`: `PaperLib.InformationTheory.IsTrappingSetType`,
  `PaperLib.InformationTheory.isTrappingSetType_def`,
  `PaperLib.InformationTheory.isTrappingSetType_iff`,
  `PaperLib.InformationTheory.IsTrappingSetType.nonempty`,
  `PaperLib.InformationTheory.IsTrappingSetType.card_eq`,
  `PaperLib.InformationTheory.IsTrappingSetType.card_odd_checks`.
* `\label{thm:tanner-ts-props}`: `PaperLib.InformationTheory.vnDegreeIn_eq_induced_degree`,
  `PaperLib.InformationTheory.IsTrappingSetType.isStoppingSet`,
  `PaperLib.InformationTheory.isTrappingSetType_submatrix`,
  `PaperLib.InformationTheory.isTrappingSetType_of_checkedBy_ne_zero`.
* `\label{def:tanner-ts-ball}`: `PaperLib.InformationTheory.tannerStep`,
  `PaperLib.InformationTheory.tannerStep_def`, `PaperLib.InformationTheory.mem_tannerStep_iff`,
  `PaperLib.InformationTheory.tannerBall`, `PaperLib.InformationTheory.tannerBall_def`,
  `PaperLib.InformationTheory.tannerBall_zero`, `PaperLib.InformationTheory.tannerBall_succ`,
  `PaperLib.InformationTheory.tannerBallVars`, `PaperLib.InformationTheory.tannerBallVars_def`,
  `PaperLib.InformationTheory.mem_tannerBallVars_iff`.
* `\label{thm:tanner-ts-ball}`: `PaperLib.InformationTheory.subset_tannerStep`,
  `PaperLib.InformationTheory.tannerStep_mono`, `PaperLib.InformationTheory.subset_tannerBall`,
  `PaperLib.InformationTheory.tannerBall_mono_set`,
  `PaperLib.InformationTheory.tannerBall_mono_radius`, `PaperLib.InformationTheory.tannerBall_add`,
  `PaperLib.InformationTheory.mem_tannerBall_iff_exists_walk`,
  `PaperLib.InformationTheory.mem_tannerBall_iff_dist_le`,
  `PaperLib.InformationTheory.tannerBallVars_map_inl_zero`,
  `PaperLib.InformationTheory.subset_tannerBallVars_map_inl`,
  `PaperLib.InformationTheory.tannerBallVars_mono_set`,
  `PaperLib.InformationTheory.tannerBallVars_mono_radius`.
* `\label{def:tanner-ts-cycles}`: `PaperLib.InformationTheory.cycleVarSets`,
  `PaperLib.InformationTheory.cycleVarSets_def`,
  `PaperLib.InformationTheory.mem_cycleVarSets_iff`,
  `PaperLib.InformationTheory.boundedCycleVarSets`,
  `PaperLib.InformationTheory.expandedCycleVars`,
  `PaperLib.InformationTheory.expandedCycleVars_def`,
  `PaperLib.InformationTheory.mem_expandedCycleVars_iff`.
* `\label{prop:tanner-ts-cycles}`:
  `PaperLib.InformationTheory.cycleVarSets_mono`,
  `PaperLib.InformationTheory.two_le_card_of_mem_cycleVarSets`,
  `PaperLib.InformationTheory.nonempty_of_mem_cycleVarSets`,
  `PaperLib.InformationTheory.cycleVarSets_submatrix`,
  `PaperLib.InformationTheory.boundedCycleVarSets_mono`,
  `PaperLib.InformationTheory.expandedCycleVars_mono_pred`,
  `PaperLib.InformationTheory.cycleVarSets_subset_expandedCycleVars_zero`,
  `PaperLib.InformationTheory.nonempty_of_mem_expandedCycleVars`.

## References

* S. K. Chilappagari, M. Chertkov, M. G. Stepanov, and B. Vasić,
  *Instanton-based techniques for analysis and reduction of error floors of LDPC codes*,
  IEEE Journal on Selected Areas in Communications 27 (2009), 855–865,
  DOI `10.1109/jsac.2009.090804`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*,
  Cambridge University Press, 2003, ISBN 978-0-521-78280-7.
-/

public section

open InformationTheory (vnDegreeIn vnDegreeIn_def vnDegreeIn_submatrix IsStoppingSet
  isStoppingSet_iff_forall_ne_one tannerGraph_isCycle_four_le_length
  tannerGraph_isCycle_length_eq_two_mul_card_filter witnessMatrix4x8 witnessMatrix4x8_girth_eq_four)

namespace PaperLib.InformationTheory

/-! ### 1. Induced Check Degree and Trapping Sets -/

section TrappingSets

variable {C V V' R : Type*}

/-- `vnDegreeIn H c T` equals the cardinality of the neighbor set of `Sum.inr c` in the subgraph
of `tannerGraph H` induced by `Sum.inl '' (T : Set V) ∪ Set.range Sum.inr`. -/
theorem vnDegreeIn_eq_induced_degree [Zero R] [DecidableEq R]
    (H : Matrix C V R) (T : Finset V) (c : C) :
    vnDegreeIn H c T =
      Nat.card (((tannerGraph H).induce
        (Sum.inl '' (T : Set V) ∪ Set.range Sum.inr)).neighborSet
        ⟨.inr c, Or.inr ⟨c, rfl⟩⟩) := by
  classical
  let e : {v : V // v ∈ T.filter (fun v ↦ H c v ≠ 0)} ≃
      ((tannerGraph H).induce (Sum.inl '' (T : Set V) ∪ Set.range Sum.inr)).neighborSet
        ⟨.inr c, Or.inr ⟨c, rfl⟩⟩ :=
    { toFun := fun v ↦
        ⟨⟨.inl v.1, Or.inl ⟨v.1, (Finset.mem_filter.mp v.2).1, rfl⟩⟩,
          (Finset.mem_filter.mp v.2).2⟩
      invFun := fun ⟨⟨u, huS⟩, hadj⟩ ↦ match u, huS, hadj with
        | .inl v, huS, hadj => ⟨v, Finset.mem_filter.mpr ⟨by
            rcases huS with ⟨v', hv', hEq⟩ | ⟨_, hEq⟩
            · cases Sum.inl.inj hEq; exact hv'
            · exact absurd hEq (by simp), hadj⟩⟩
        | .inr c', _, hadj => False.elim (tannerGraph_adj_inr_inr H c c' hadj)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨u, huS⟩, hadj⟩ ↦ match u, huS, hadj with
        | .inl _, _, _ => rfl
        | .inr c', _, hadj => absurd hadj (tannerGraph_adj_inr_inr H c c') }
  rw [vnDegreeIn_def, ← Fintype.card_coe (T.filter (fun v ↦ H c v ≠ 0)),
    ← Nat.card_eq_fintype_card, Nat.card_congr e]

/-- A nonempty variable-node subset `T : Finset V` is an **`(a, b)` trapping set** of
`H : Matrix C V (ZMod 2)` when `|T| = a` and `b` check nodes have odd induced degree. -/
@[expose]
def IsTrappingSetType [Fintype C] (H : Matrix C V (ZMod 2)) (T : Finset V) (a b : ℕ) : Prop :=
  T.Nonempty ∧ T.card = a ∧
    (Finset.univ.filter (fun c ↦ Odd (vnDegreeIn H c T))).card = b

/-- Definitional unfolding of `IsTrappingSetType`. -/
theorem isTrappingSetType_def [Fintype C] (H : Matrix C V (ZMod 2)) (T : Finset V) (a b : ℕ) :
    IsTrappingSetType H T a b = (T.Nonempty ∧ T.card = a ∧
      (Finset.univ.filter (fun c ↦ Odd (vnDegreeIn H c T))).card = b) := rfl

/-- Logical equivalence unfolding `IsTrappingSetType`. -/
@[grind =]
theorem isTrappingSetType_iff [Fintype C] (H : Matrix C V (ZMod 2)) (T : Finset V) (a b : ℕ) :
    IsTrappingSetType H T a b ↔ T.Nonempty ∧ T.card = a ∧
      (Finset.univ.filter (fun c ↦ Odd (vnDegreeIn H c T))).card = b := Iff.rfl

/-- Every trapping set is nonempty. -/
theorem IsTrappingSetType.nonempty [Fintype C] {H : Matrix C V (ZMod 2)} {T : Finset V}
    {a b : ℕ} (h : IsTrappingSetType H T a b) : T.Nonempty := h.1

/-- An `(a, b)` trapping set has variable-node cardinality `a`. -/
theorem IsTrappingSetType.card_eq [Fintype C] {H : Matrix C V (ZMod 2)} {T : Finset V}
    {a b : ℕ} (h : IsTrappingSetType H T a b) : T.card = a := h.2.1

/-- An `(a, b)` trapping set has `b` odd-degree check nodes. -/
theorem IsTrappingSetType.card_odd_checks [Fintype C] {H : Matrix C V (ZMod 2)} {T : Finset V}
    {a b : ℕ} (h : IsTrappingSetType H T a b) :
    (Finset.univ.filter (fun c ↦ Odd (vnDegreeIn H c T))).card = b := h.2.2

/-- Every `(a, 0)` trapping set is a stopping set of `H`. -/
theorem IsTrappingSetType.isStoppingSet [Fintype C] {H : Matrix C V (ZMod 2)} {T : Finset V}
    {a : ℕ} (h : IsTrappingSetType H T a 0) : IsStoppingSet H T := by
  rw [isStoppingSet_iff_forall_ne_one]
  refine ⟨h.nonempty, fun c h1 ↦ ?_⟩
  have hcard0 := h.card_odd_checks
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
  exact hcard0 (Finset.mem_univ c) (h1 ▸ odd_one)

/-- Column permutation invariance of `(a, b)` trapping sets. -/
theorem isTrappingSetType_submatrix [Fintype C] (H : Matrix C V (ZMod 2)) (e : V' ≃ V)
    (T : Finset V') (a b : ℕ) :
    IsTrappingSetType (H.submatrix id e) T a b ↔ IsTrappingSetType H (T.map e.toEmbedding) a b := by
  simp only [isTrappingSetType_iff, Finset.map_nonempty, Finset.card_map, vnDegreeIn_submatrix]

private lemma zmod_two_mul_eq_ite {a b : ZMod 2} :
    a * b = if a ≠ 0 ∧ b ≠ 0 then (1 : ZMod 2) else 0 := by fin_cases a <;> fin_cases b <;> decide

/-- Every nonzero binary codeword `x ∈ H.checkedBy` has support
`S = Finset.univ.filter fun v ↦ x v ≠ 0` forming an `(S.card, 0)` trapping set of `H`. -/
theorem isTrappingSetType_of_checkedBy_ne_zero [Fintype C] [Fintype V]
    (H : Matrix C V (ZMod 2)) {x : V → ZMod 2} (hx : x ∈ H.checkedBy) (hx0 : x ≠ 0) :
    IsTrappingSetType H (Finset.univ.filter fun v : V ↦ x v ≠ 0)
      (Finset.univ.filter fun v : V ↦ x v ≠ 0).card 0 := by
  classical
  let S : Finset V := Finset.univ.filter fun v : V ↦ x v ≠ 0
  rw [isTrappingSetType_iff]
  refine ⟨?_, rfl, ?_⟩
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hx0
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hodd
    have hmul : H.mulVec x c = 0 := congrFun (Matrix.mem_checkedBy_iff.mp hx) c
    rw [Matrix.mulVec, dotProduct] at hmul
    have hsum : ∑ v : V, H c v * x v = (vnDegreeIn H c S : ZMod 2) := by
      have hcard : vnDegreeIn H c S =
          (Finset.univ.filter fun v : V ↦ H c v ≠ 0 ∧ x v ≠ 0).card := by
        rw [vnDegreeIn_def]; congr 1; ext v; simp [S, and_comm]
      rw [hcard, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [zmod_two_mul_eq_ite]; split_ifs <;> simp
    exact (Nat.not_odd_iff_even.mpr (ZMod.natCast_eq_zero_iff_even.mp (hsum.symm.trans hmul))) hodd

end TrappingSets

/-! ### 2. Subgraph Neighborhood Expansion -/

section Expansion

variable {C V R : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  [Zero R] [DecidableEq R]

/-- Computable one-step adjacency closure on `Finset (V ⊕ C)` in `tannerGraph H`. -/
@[expose]
def tannerStep (H : Matrix C V R) (S : Finset (V ⊕ C)) : Finset (V ⊕ C) :=
  S ∪ S.biUnion fun u ↦ match u with
    | .inl v => (Finset.univ.filter fun c : C ↦ H c v ≠ 0).map Function.Embedding.inr
    | .inr c => (Finset.univ.filter fun v : V ↦ H c v ≠ 0).map Function.Embedding.inl

/-- Characterization of `tannerStep` via `PaperLib.Matrix.tannerVarNeighbors` and
`PaperLib.Matrix.tannerChkNeighbors`. -/
theorem tannerStep_def (H : Matrix C V R) (S : Finset (V ⊕ C)) :
    tannerStep H S =
      S ∪ S.biUnion fun u ↦ match u with
        | .inl v => (PaperLib.Matrix.tannerVarNeighbors H v).map Function.Embedding.inr
        | .inr c => (PaperLib.Matrix.tannerChkNeighbors H c).map Function.Embedding.inl := by
  simp only [tannerStep, PaperLib.Matrix.tannerVarNeighbors_def,
    PaperLib.Matrix.tannerChkNeighbors_def]

/-- Membership characterization for `tannerStep`. -/
@[grind =]
theorem mem_tannerStep_iff (H : Matrix C V R) (S : Finset (V ⊕ C)) (x : V ⊕ C) :
    x ∈ tannerStep H S ↔ x ∈ S ∨ ∃ s ∈ S, (tannerGraph H).Adj s x := by
  simp only [tannerStep, Finset.mem_union, Finset.mem_biUnion]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨u, hu, hux⟩
    rcases u with v | c <;> simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.inr_apply, Function.Embedding.inl_apply] at hux
    · rcases hux with ⟨c, hcv, rfl⟩; exact ⟨.inl v, hu, hcv⟩
    · rcases hux with ⟨v, hcv, rfl⟩; exact ⟨.inr c, hu, hcv⟩
  · rintro ⟨s, hs, hadj⟩
    rcases s with v | c <;> rcases x with v' | c'
    · exact False.elim hadj
    · exact ⟨.inl v, hs,
        Finset.mem_map.mpr ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩⟩
    · exact ⟨.inr c, hs,
        Finset.mem_map.mpr ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩⟩
    · exact False.elim hadj

/-- Every seed set `S` is contained in `tannerStep H S`. -/
theorem subset_tannerStep (H : Matrix C V R) (S : Finset (V ⊕ C)) : S ⊆ tannerStep H S :=
  Finset.subset_union_left

/-- Monotonicity of `tannerStep` under set inclusion. -/
theorem tannerStep_mono (H : Matrix C V R) {S T : Finset (V ⊕ C)} (hST : S ⊆ T) :
    tannerStep H S ⊆ tannerStep H T := fun x hx ↦
  match (mem_tannerStep_iff H S x).mp hx with
  | Or.inl hxS => (mem_tannerStep_iff H T x).mpr (Or.inl (hST hxS))
  | Or.inr ⟨s, hs, hadj⟩ => (mem_tannerStep_iff H T x).mpr (Or.inr ⟨s, hST hs, hadj⟩)

/-- The `r`-step closed ball around `S : Finset (V ⊕ C)` in `tannerGraph H`. -/
@[expose]
def tannerBall (H : Matrix C V R) (S : Finset (V ⊕ C)) (r : ℕ) : Finset (V ⊕ C) :=
  (tannerStep H)^[r] S

/-- Definitional unfolding of `tannerBall`. -/
theorem tannerBall_def (H : Matrix C V R) (S : Finset (V ⊕ C)) (r : ℕ) :
    tannerBall H S r = (tannerStep H)^[r] S := rfl

@[simp]
theorem tannerBall_zero (H : Matrix C V R) (S : Finset (V ⊕ C)) : tannerBall H S 0 = S := rfl

@[simp]
theorem tannerBall_succ (H : Matrix C V R) (S : Finset (V ⊕ C)) (r : ℕ) :
    tannerBall H S (r + 1) = tannerStep H (tannerBall H S r) :=
  Function.iterate_succ_apply' (tannerStep H) r S

/-- Every seed set `S` is contained in `tannerBall H S r`. -/
theorem subset_tannerBall (H : Matrix C V R) (S : Finset (V ⊕ C)) (r : ℕ) :
    S ⊆ tannerBall H S r := by
  induction r with
  | zero => exact Finset.Subset.rfl
  | succ r ih => rw [tannerBall_succ]; exact ih.trans (subset_tannerStep H _)

/-- Set monotonicity of `tannerBall`. -/
theorem tannerBall_mono_set (H : Matrix C V R) {S T : Finset (V ⊕ C)} (hST : S ⊆ T) (r : ℕ) :
    tannerBall H S r ⊆ tannerBall H T r := by
  induction r with
  | zero => exact hST
  | succ r ih => rw [tannerBall_succ, tannerBall_succ]; exact tannerStep_mono H ih

/-- Radius monotonicity of `tannerBall`. -/
theorem tannerBall_mono_radius (H : Matrix C V R) (S : Finset (V ⊕ C)) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : tannerBall H S r₁ ⊆ tannerBall H S r₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => rw [← Nat.add_assoc, tannerBall_succ]; exact ih.trans (subset_tannerStep H _)

/-- Semigroup composition law `tannerBall H (tannerBall H S r₁) r₂ = tannerBall H S (r₁ + r₂)`. -/
theorem tannerBall_add (H : Matrix C V R) (S : Finset (V ⊕ C)) (r₁ r₂ : ℕ) :
    tannerBall H (tannerBall H S r₁) r₂ = tannerBall H S (r₁ + r₂) := by
  simp only [tannerBall_def, ← Function.iterate_add_apply, Nat.add_comm]

/-- Walk characterization of `tannerBall`: `x ∈ tannerBall H S r` iff `x` is reachable from
some `s ∈ S` by a walk in `tannerGraph H` of length at most `r`. -/
theorem mem_tannerBall_iff_exists_walk (H : Matrix C V R) (S : Finset (V ⊕ C)) (r : ℕ)
    (x : V ⊕ C) :
    x ∈ tannerBall H S r ↔
      ∃ s ∈ S, ∃ w : (tannerGraph H).Walk s x, w.length ≤ r := by
  induction r generalizing x with
  | zero =>
    simp only [tannerBall_zero, nonpos_iff_eq_zero]
    refine ⟨fun hx ↦ ⟨x, hx, .nil, rfl⟩, ?_⟩
    rintro ⟨s, hs, w, hlen⟩
    cases w with
    | nil => exact hs
    | cons _ _ => simp at hlen
  | succ r ih =>
    rw [tannerBall_succ, mem_tannerStep_iff]
    constructor
    · rintro (hx | ⟨u, hu, hadj⟩)
      · obtain ⟨s, hs, w, hlen⟩ := (ih x).mp hx
        exact ⟨s, hs, w, Nat.le_succ_of_le hlen⟩
      · obtain ⟨s, hs, w, hlen⟩ := (ih u).mp hu
        exact ⟨s, hs, w.concat hadj, by simpa using Nat.succ_le_succ hlen⟩
    · rintro ⟨s, hs, w, hlen⟩
      rcases Nat.le_succ_iff.mp hlen with hle | heq
      · exact Or.inl ((ih x).mpr ⟨s, hs, w, hle⟩)
      · cases hrev : w.reverse with
        | nil =>
          have h0 : w.length = 0 := by simpa using congrArg SimpleGraph.Walk.length hrev
          omega
        | @cons _ u _ hadj q =>
          have hq : q.length = r := by
            have h1 := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h1
            omega
          exact Or.inr ⟨u, (ih u).mpr ⟨s, hs, q.reverse, by simp [hq]⟩, hadj.symm⟩

/-- Metric characterization of `tannerBall`: `x ∈ tannerBall H S r` iff `x` is reachable from
some `s ∈ S` at graph distance `(tannerGraph H).dist s x ≤ r`. -/
theorem mem_tannerBall_iff_dist_le (H : Matrix C V R) (S : Finset (V ⊕ C)) (r : ℕ)
    (x : V ⊕ C) :
    x ∈ tannerBall H S r ↔
      ∃ s ∈ S, (tannerGraph H).Reachable s x ∧ (tannerGraph H).dist s x ≤ r := by
  rw [mem_tannerBall_iff_exists_walk]
  refine ⟨fun ⟨s, hs, w, hlen⟩ ↦ ⟨s, hs, ⟨w⟩, (SimpleGraph.dist_le w).trans hlen⟩, ?_⟩
  rintro ⟨s, hs, hreach, hdist⟩
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  exact ⟨s, hs, w, hw ▸ hdist⟩

/-- Variable-node projection of `tannerBall H S r`. -/
@[expose]
def tannerBallVars (H : Matrix C V R) (S : Finset (V ⊕ C)) (r : ℕ) : Finset V :=
  Finset.univ.filter fun v : V ↦ Sum.inl v ∈ tannerBall H S r

/-- Definitional unfolding of `tannerBallVars`. -/
theorem tannerBallVars_def (H : Matrix C V R) (S : Finset (V ⊕ C)) (r : ℕ) :
    tannerBallVars H S r = Finset.univ.filter fun v : V ↦ Sum.inl v ∈ tannerBall H S r := rfl

@[simp, grind =]
theorem mem_tannerBallVars_iff (H : Matrix C V R) (S : Finset (V ⊕ C)) (r : ℕ) (v : V) :
    v ∈ tannerBallVars H S r ↔ Sum.inl v ∈ tannerBall H S r := by simp [tannerBallVars]

@[simp]
theorem tannerBallVars_map_inl_zero (H : Matrix C V R) (T : Finset V) :
    tannerBallVars H (T.map Function.Embedding.inl) 0 = T := by ext v; simp

/-- Every variable-node seed set `T` is contained in its `r`-step Tanner variable ball. -/
theorem subset_tannerBallVars_map_inl (H : Matrix C V R) (T : Finset V) (r : ℕ) :
    T ⊆ tannerBallVars H (T.map Function.Embedding.inl) r := fun v hv ↦
  (mem_tannerBallVars_iff H _ r v).mpr (subset_tannerBall H _ r (Finset.mem_map.mpr ⟨v, hv, rfl⟩))

/-- Set monotonicity of `tannerBallVars`. -/
theorem tannerBallVars_mono_set (H : Matrix C V R) {S₁ S₂ : Finset (V ⊕ C)} (hS : S₁ ⊆ S₂)
    (r : ℕ) : tannerBallVars H S₁ r ⊆ tannerBallVars H S₂ r := fun v hv ↦
  (mem_tannerBallVars_iff H S₂ r v).mpr
    (tannerBall_mono_set H hS r ((mem_tannerBallVars_iff H S₁ r v).mp hv))

/-- Radius monotonicity of `tannerBallVars`. -/
theorem tannerBallVars_mono_radius (H : Matrix C V R) (S : Finset (V ⊕ C)) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : tannerBallVars H S r₁ ⊆ tannerBallVars H S r₂ := fun v hv ↦
  (mem_tannerBallVars_iff H S r₂ v).mpr
    (tannerBall_mono_radius H S hr ((mem_tannerBallVars_iff H S r₁ v).mp hv))

end Expansion

/-! ### 3. Cycle Variable Supports and Expanded Cycle Neighborhoods -/

section CycleVarSets

variable {C V V' R : Type*}

/-- Variable-node supports `Finset.univ.filter fun v ↦ Sum.inl v ∈ w.support` of cycles `w` in
`tannerGraph H` whose length satisfies `P w.length`. -/
@[expose]
def cycleVarSets [Fintype V] [DecidableEq V] [DecidableEq C] [Zero R]
    (H : Matrix C V R) (P : ℕ → Prop) : Set (Finset V) :=
  {S : Finset V | ∃ (a : V ⊕ C) (w : (tannerGraph H).Walk a a), w.IsCycle ∧ P w.length ∧
    S = Finset.univ.filter fun v : V ↦ Sum.inl v ∈ w.support}

/-- Definitional unfolding of `cycleVarSets`. -/
theorem cycleVarSets_def [Fintype V] [DecidableEq V] [DecidableEq C] [Zero R]
    (H : Matrix C V R) (P : ℕ → Prop) :
    cycleVarSets H P =
      {S : Finset V | ∃ (a : V ⊕ C) (w : (tannerGraph H).Walk a a), w.IsCycle ∧ P w.length ∧
        S = Finset.univ.filter fun v : V ↦ Sum.inl v ∈ w.support} := rfl

/-- Membership characterization for `cycleVarSets`. -/
@[grind =]
theorem mem_cycleVarSets_iff [Fintype V] [DecidableEq V] [DecidableEq C] [Zero R]
    (H : Matrix C V R) (P : ℕ → Prop) (S : Finset V) :
    S ∈ cycleVarSets H P ↔
      ∃ (a : V ⊕ C) (w : (tannerGraph H).Walk a a), w.IsCycle ∧ P w.length ∧
        S = Finset.univ.filter fun v : V ↦ Sum.inl v ∈ w.support := Iff.rfl

/-- Predicate monotonicity of `cycleVarSets`. -/
theorem cycleVarSets_mono [Fintype V] [DecidableEq V] [DecidableEq C] [Zero R]
    (H : Matrix C V R) {P Q : ℕ → Prop} (hPQ : ∀ n, P n → Q n) :
    cycleVarSets H P ⊆ cycleVarSets H Q :=
  fun _ ⟨a, w, hw, hP, hS⟩ ↦ ⟨a, w, hw, hPQ w.length hP, hS⟩

/-- Every cycle variable support has cardinality at least `2`. -/
theorem two_le_card_of_mem_cycleVarSets [Fintype V] [DecidableEq V] [DecidableEq C] [Zero R]
    {H : Matrix C V R} {P : ℕ → Prop} {S : Finset V} (hS : S ∈ cycleVarSets H P) :
    2 ≤ S.card := by
  obtain ⟨_, w, hw, _, rfl⟩ := hS
  have h4 := (tannerGraph_isCycle_four_le_length H hw).2
  have hlen := tannerGraph_isCycle_length_eq_two_mul_card_filter H hw
  omega

/-- Every cycle variable support is nonempty. -/
theorem nonempty_of_mem_cycleVarSets [Fintype V] [DecidableEq V] [DecidableEq C] [Zero R]
    {H : Matrix C V R} {P : ℕ → Prop} {S : Finset V} (hS : S ∈ cycleVarSets H P) :
    S.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide) (two_le_card_of_mem_cycleVarSets hS))

private lemma filter_support_map_sumCongr [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
    [DecidableEq C] {G₁ : SimpleGraph (V' ⊕ C)} {G₂ : SimpleGraph (V ⊕ C)} (e : V' ≃ V)
    (φ : G₁ ≃g G₂) (hφ : ∀ x, φ x = Equiv.sumCongr e (Equiv.refl C) x)
    {a : V' ⊕ C} (w : G₁.Walk a a) :
    (Finset.univ.filter fun v' : V' ↦ Sum.inl v' ∈ w.support).map e.toEmbedding =
      Finset.univ.filter fun v : V ↦ Sum.inl v ∈ (w.map φ.toHom).support := by
  ext v
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, SimpleGraph.Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨v', hv', rfl⟩; exact ⟨.inl v', hv', by simp [hφ]⟩
  · rintro ⟨u, hu, huEq⟩
    rcases u with v' | c
    · exact ⟨v', hu, Sum.inl.inj (by simpa [hφ] using huEq : (Sum.inl (e v') : V ⊕ C) = .inl v)⟩
    · simp [hφ] at huEq

/-- Column permutation invariance of `cycleVarSets`. -/
theorem cycleVarSets_submatrix [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
    [DecidableEq C] [Zero R] (H : Matrix C V R) (e : V' ≃ V) (P : ℕ → Prop) (S : Finset V') :
    S ∈ cycleVarSets (H.submatrix id e) P ↔ S.map e.toEmbedding ∈ cycleVarSets H P := by
  rw [mem_cycleVarSets_iff, mem_cycleVarSets_iff]
  let φ := InformationTheory.tannerGraphSubmatrixIso H e
  constructor
  · rintro ⟨a, w, hw, hlen, rfl⟩
    exact ⟨φ a, w.map φ.toHom,
      (SimpleGraph.Walk.isCycle_map_iff_of_injective φ.injective).mpr hw,
      by simpa using hlen, filter_support_map_sumCongr e φ (fun _ ↦ rfl) w⟩
  · rintro ⟨b, w, hw, hlen, hS⟩
    refine ⟨φ.symm b, w.map φ.symm.toHom,
      (SimpleGraph.Walk.isCycle_map_iff_of_injective φ.symm.injective).mpr hw,
      by simpa using hlen, ?_⟩
    have hmap := filter_support_map_sumCongr e.symm φ.symm (fun _ ↦ rfl) w
    rw [← hS] at hmap
    have hback : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by ext v'; simp
    exact hback.symm.trans hmap

/-- Variable-node supports of cycles in `tannerGraph H` of length at most `k`. -/
abbrev boundedCycleVarSets [Fintype V] [DecidableEq V] [DecidableEq C] [Zero R]
    (H : Matrix C V R) (k : ℕ) : Set (Finset V) :=
  cycleVarSets H (· ≤ k)

/-- Bound monotonicity of `boundedCycleVarSets`. -/
theorem boundedCycleVarSets_mono [Fintype V] [DecidableEq V] [DecidableEq C] [Zero R]
    (H : Matrix C V R) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    boundedCycleVarSets H k₁ ⊆ boundedCycleVarSets H k₂ :=
  cycleVarSets_mono H (fun _ hn ↦ le_trans hn hk)

/-- The `r`-step variable-node neighborhood expansions
`tannerBallVars H (S.map Function.Embedding.inl) r` seeded by `S ∈ cycleVarSets H P`. -/
@[expose]
def expandedCycleVars [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Zero R] [DecidableEq R] (H : Matrix C V R) (P : ℕ → Prop) (r : ℕ) : Set (Finset V) :=
  {T : Finset V | ∃ S ∈ cycleVarSets H P, T = tannerBallVars H (S.map Function.Embedding.inl) r}

/-- Definitional unfolding of `expandedCycleVars`. -/
theorem expandedCycleVars_def [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Zero R] [DecidableEq R] (H : Matrix C V R) (P : ℕ → Prop) (r : ℕ) :
    expandedCycleVars H P r = {T : Finset V |
      ∃ S ∈ cycleVarSets H P, T = tannerBallVars H (S.map Function.Embedding.inl) r} := rfl

/-- Membership characterization for `expandedCycleVars`. -/
@[grind =]
theorem mem_expandedCycleVars_iff [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Zero R] [DecidableEq R] (H : Matrix C V R) (P : ℕ → Prop) (r : ℕ) (T : Finset V) :
    T ∈ expandedCycleVars H P r ↔
      ∃ S ∈ cycleVarSets H P, T = tannerBallVars H (S.map Function.Embedding.inl) r := Iff.rfl

/-- Predicate monotonicity of `expandedCycleVars`. -/
theorem expandedCycleVars_mono_pred [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Zero R] [DecidableEq R] (H : Matrix C V R) {P Q : ℕ → Prop} (hPQ : ∀ n, P n → Q n)
    (r : ℕ) :
    expandedCycleVars H P r ⊆ expandedCycleVars H Q r :=
  fun _ ⟨S, hS, hT⟩ ↦ ⟨S, cycleVarSets_mono H hPQ hS, hT⟩

/-- Every cycle variable support lies in `expandedCycleVars H P 0`. -/
theorem cycleVarSets_subset_expandedCycleVars_zero [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] [Zero R] [DecidableEq R] (H : Matrix C V R)
    (P : ℕ → Prop) :
    cycleVarSets H P ⊆ expandedCycleVars H P 0 :=
  fun S hS ↦ ⟨S, hS, (tannerBallVars_map_inl_zero H S).symm⟩

/-- Every expanded cycle variable set is nonempty. -/
theorem nonempty_of_mem_expandedCycleVars [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] [Zero R] [DecidableEq R]
    {H : Matrix C V R} {P : ℕ → Prop} {r : ℕ} {T : Finset V}
    (hT : T ∈ expandedCycleVars H P r) :
    T.Nonempty := by
  obtain ⟨S, hS, rfl⟩ := hT
  exact (nonempty_of_mem_cycleVarSets hS).mono (subset_tannerBallVars_map_inl H S r)

end CycleVarSets

/-! ### 4. Intended-Domain Trapping Set, Cycle, and Expansion Witness -/

section Witnesses

/-- Intended-domain witness on `witnessMatrix4x8`: exhibits a `(2, 2)` trapping set `{0, 2}`,
a `(2, 0)` trapping set `{0, 1}` in `cycleVarSets H (· = (tannerGraph H).girth)`,
`boundedCycleVarSets H 4`, and `expandedCycleVars H (· ≤ 4) 0`, and strictly expanding Tanner
balls (`1 < 4 < 11`) and variable projections (`1 < 8`) across radii `0`, `1`, and `2`. -/
private theorem exists_trappingSetType_and_expansion_witness :
    ∃ (H : Matrix (Fin 4) (Fin 8) (ZMod 2)) (T₁ T₂ : Finset (Fin 8)),
      IsTrappingSetType H T₁ 2 2 ∧ IsTrappingSetType H T₂ 2 0 ∧
      T₂ ∈ cycleVarSets H (· = (tannerGraph H).girth) ∧
      T₂ ∈ boundedCycleVarSets H 4 ∧
      T₂ ∈ expandedCycleVars H (· ≤ 4) 0 ∧
      (tannerBall H {.inl 0} 0).card = 1 ∧ (tannerBall H {.inl 0} 1).card = 4 ∧
      (tannerBall H {.inl 0} 2).card = 11 ∧ tannerBallVars H {.inl 0} 0 = {0} ∧
      tannerBallVars H {.inl 0} 2 = Finset.univ := by
  let w : (tannerGraph witnessMatrix4x8).Walk (.inl 0) (.inl 0) :=
    .cons (v := .inr 1) (by change witnessMatrix4x8 1 0 ≠ 0; decide)
      (.cons (v := .inl 1) (by change witnessMatrix4x8 1 1 ≠ 0; decide)
        (.cons (v := .inr 2) (by change witnessMatrix4x8 2 1 ≠ 0; decide)
          (.cons (v := .inl 0) (by change witnessMatrix4x8 2 0 ≠ 0; decide) .nil)))
  have hw : w.IsCycle := by rw [SimpleGraph.Walk.isCycle_def]; refine ⟨⟨by decide⟩, by decide⟩
  have hsupp : ({0, 1} : Finset (Fin 8)) =
      Finset.univ.filter fun v : Fin 8 ↦ Sum.inl v ∈ w.support := by decide
  have hcyc : ({0, 1} : Finset (Fin 8)) ∈
      cycleVarSets witnessMatrix4x8 (· = (tannerGraph witnessMatrix4x8).girth) :=
    ⟨.inl 0, w, hw, by rw [witnessMatrix4x8_girth_eq_four]; rfl, hsupp⟩
  have hbdd : ({0, 1} : Finset (Fin 8)) ∈ boundedCycleVarSets witnessMatrix4x8 4 :=
    ⟨.inl 0, w, hw, by decide, hsupp⟩
  refine ⟨witnessMatrix4x8, {0, 2}, {0, 1},
    ⟨⟨0, by simp⟩, by decide, by decide⟩, ⟨⟨0, by simp⟩, by decide, by decide⟩,
    hcyc, hbdd, cycleVarSets_subset_expandedCycleVars_zero witnessMatrix4x8 (· ≤ 4) hbdd,
    by decide, by decide, by decide, by decide, by decide⟩

end Witnesses

end PaperLib.InformationTheory

end
