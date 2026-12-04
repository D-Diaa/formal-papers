/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition
public import PaperLib.Optimization.Combinatorial.CliquePartitioning.Formulation

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Clique Partitioning Equivalences and Bell-Number Enumeration

This module establishes the canonical bijections between feasible clique-partitioning edge vectors
`Optimization.CliquePartitioning.feasibleSetP V`, equivalence relations `Setoid V`, and finite set
partitions `Finpartition (Finset.univ : Finset V)`, and proves exact Bell-number enumeration of
`feasibleSetP V` via `Finpartition.card_finpartition` from
`PaperLib.Combinatorics.Enumerative.Twelvefold`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Optimization.CliquePartitioning.setoidGraph`: the simple graph on `V` whose edges join
  distinct elements equivalent under `s : Setoid V`.
- `PaperLib.Optimization.CliquePartitioning.feasibleSetPEquivSetoid`: canonical bijection between
  `feasibleSetP V` and `Setoid V`.
- `PaperLib.Optimization.CliquePartitioning.setoidEquivFinpartition`: canonical bijection between
  `Setoid V` and `Finpartition (Finset.univ : Finset V)` for finite `V`.
- `PaperLib.Optimization.CliquePartitioning.feasibleSetPEquivFinpartition`: canonical bijection
  between `feasibleSetP V` and `Finpartition (Finset.univ : Finset V)` for finite `V`.
- `PaperLib.Optimization.CliquePartitioning.finThreeWedgeVec`: the `2`-edge path (wedge) binary
  vector on `Fin 3`.

## Main results

- `PaperLib.Optimization.CliquePartitioning.setoidGraph_adj`,
  `PaperLib.Optimization.CliquePartitioning.graphIndicator_setoidGraph_mem_feasibleSetP`:
  characterization of `setoidGraph s` and feasibility of its indicator vector.
- `PaperLib.Optimization.CliquePartitioning.feasibleSetPEquivSetoid_rel_iff`,
  `PaperLib.Optimization.CliquePartitioning.feasibleSetPEquivSetoid_rel_of_ne`,
  `PaperLib.Optimization.CliquePartitioning.feasibleSetPEquivSetoid_eq_reachableSetoid`,
  `PaperLib.Optimization.CliquePartitioning.feasibleSetPEquivSetoid_symm_apply_completeEdge`:
  equivalence-relation and reachability characterizations for `feasibleSetPEquivSetoid`.
- `PaperLib.Optimization.CliquePartitioning.mem_part_feasibleSetPEquivFinpartition_iff`:
  part-membership characterization for `feasibleSetPEquivFinpartition`.
- `PaperLib.Optimization.CliquePartitioning.natCard_feasibleSetP`,
  `PaperLib.Optimization.CliquePartitioning.natCard_feasibleSetP_subsingleton`,
  `PaperLib.Optimization.CliquePartitioning.natCard_feasibleSetP_fin_three`: exact Bell-number
  enumeration `Nat.card (feasibleSetP V) = (Nat.card V).bell`, singleton/empty collapse, and
  `B_3 = 5`.
- `PaperLib.Optimization.CliquePartitioning.isBinaryEdgeVec_finThreeWedgeVec`,
  `PaperLib.Optimization.CliquePartitioning.finThreeWedgeVec_notMem_feasibleSetP`: separation of
  binary edge vectors from `feasibleSetP (Fin 3)` via `finThreeWedgeVec`.

## References

* M. Grötschel and Y. Wakabayashi, *A cutting plane algorithm for a clustering problem*,
  Math. Program. 45(1) (1989), 59–96, doi:10.1007/bf01589097.
* M. Grötschel and Y. Wakabayashi, *Facets of the clique partitioning polytope*,
  Math. Program. 47 (1990), 367–387, doi:10.1007/bf01580870.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 1*, Cambridge Studies in Advanced Mathematics,
  Vol. 49, Cambridge University Press, 1997, doi:10.1017/cbo9780511805967.

## Tags

clique partitioning, set partition, equivalence relation, Bell numbers, combinatorial optimization
-/

public section

section

open Optimization.CliquePartitioning

namespace PaperLib.Optimization.CliquePartitioning

section PartitionEquivalence

variable {V : Type*}

/-- The simple graph on `V` whose edges join distinct elements equivalent under `s : Setoid V`. -/
@[expose] def setoidGraph (s : Setoid V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ s i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, s.symm' h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `setoidGraph s`. -/
@[simp, grind =]
theorem setoidGraph_adj (s : Setoid V) {i j : V} :
    (setoidGraph s).Adj i j ↔ i ≠ j ∧ s i j :=
  Iff.rfl

/-- For any `s : Setoid V`, the indicator vector of `setoidGraph s` belongs to `feasibleSetP V`. -/
theorem graphIndicator_setoidGraph_mem_feasibleSetP (s : Setoid V) :
    graphIndicator (setoidGraph s) ∈ feasibleSetP V := by
  rw [mem_feasibleSetP_iff_adj_trans, solutionGraph_graphIndicator]
  refine ⟨isBinaryEdgeVec_graphIndicator _, fun i j k hik hij hjk ↦ ?_⟩
  exact ⟨hik, s.trans' hij.2 hjk.2⟩

/-- Canonical bijection between feasible clique-partitioning edge vectors `feasibleSetP V` and
equivalence relations `Setoid V`. -/
@[expose] noncomputable def feasibleSetPEquivSetoid (V : Type*) : feasibleSetP V ≃ Setoid V where
  toFun x :=
    { r := fun i j ↦ i = j ∨ (solutionGraph x.1).Adj i j
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := by
            rintro _ _ (rfl | h)
            · exact Or.inl rfl
            · exact Or.inr h.symm
          trans := by
            classical
            rintro i j k (rfl | hij) (rfl | hjk)
            · exact Or.inl rfl
            · exact Or.inr hjk
            · exact Or.inr hij
            · by_cases hik : i = k
              · exact Or.inl hik
              · exact Or.inr ((mem_feasibleSetP_iff_adj_trans.mp x.2).2 hik hij hjk) } }
  invFun s := ⟨graphIndicator (setoidGraph s), graphIndicator_setoidGraph_mem_feasibleSetP s⟩
  left_inv x := by
    classical
    ext e
    revert e
    rw [forall_completeEdge_iff]
    intro i j hij
    dsimp only
    rw [graphIndicator_completeEdge]
    simp only [setoidGraph_adj, hij, ne_eq, not_false_eq_true, true_and, false_or,
      solutionGraph_adj_of_ne]
    rcases isBinaryEdgeVec_iff.mp x.2.1 (completeEdge hij) with h | h <;> simp [h]
  right_inv s := by
    classical
    ext i j
    change (i = j ∨ (solutionGraph (graphIndicator (setoidGraph s))).Adj i j) ↔ s i j
    rw [solutionGraph_graphIndicator]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

/-- Relation characterization of `feasibleSetPEquivSetoid V x`. -/
@[simp]
theorem feasibleSetPEquivSetoid_rel_iff (x : feasibleSetP V) {i j : V} :
    feasibleSetPEquivSetoid V x i j ↔ i = j ∨ (solutionGraph x.1).Adj i j :=
  Iff.rfl

/-- For distinct vertices `i ≠ j`, `feasibleSetPEquivSetoid V x` relates `i` and `j` if and only if
`x` assigns weight `1` to `completeEdge hij`. -/
theorem feasibleSetPEquivSetoid_rel_of_ne (x : feasibleSetP V) {i j : V} (hij : i ≠ j) :
    feasibleSetPEquivSetoid V x i j ↔ x.1 (completeEdge hij) = 1 := by
  simp [hij]

/-- The equivalence relation `feasibleSetPEquivSetoid V x` coincides with reachability in
`solutionGraph x.1`. -/
theorem feasibleSetPEquivSetoid_eq_reachableSetoid (x : feasibleSetP V) :
    feasibleSetPEquivSetoid V x = (solutionGraph x.1).reachableSetoid := by
  classical
  ext i j
  change feasibleSetPEquivSetoid V x i j ↔ (solutionGraph x.1).Reachable i j
  rw [feasibleSetPEquivSetoid_rel_iff]
  constructor
  · rintro (rfl | hadj)
    · exact SimpleGraph.Reachable.refl i
    · exact hadj.reachable
  · rintro ⟨p⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr (adj_of_walk_of_adj_trans (mem_feasibleSetP_iff_adj_trans.mp x.2).2 p hij)

/-- Evaluating `(feasibleSetPEquivSetoid V).symm s` at `completeEdge hij`. -/
@[simp]
theorem feasibleSetPEquivSetoid_symm_apply_completeEdge (s : Setoid V) {i j : V} (hij : i ≠ j) :
    ((feasibleSetPEquivSetoid V).symm s : (⊤ : SimpleGraph V).edgeSet → ℝ) (completeEdge hij) =
      @ite ℝ (s i j) (Classical.propDecidable _) 1 0 := by
  classical
  change graphIndicator (setoidGraph s) (completeEdge hij) = _
  rw [graphIndicator_completeEdge]
  by_cases hs : s i j <;> simp [hij, hs]

/-- Canonical bijection between equivalence relations `Setoid V` and finite partitions
`Finpartition (Finset.univ : Finset V)` on a finite type `V`. -/
@[expose] noncomputable def setoidEquivFinpartition (V : Type*) [Fintype V] [DecidableEq V] :
    Setoid V ≃ Finpartition (Finset.univ : Finset V) where
  toFun s := @Finpartition.ofSetoid V _ _ s (Classical.decRel s.r)
  invFun P := Setoid.ker P.part
  left_inv s := by
    ext a b
    let P := @Finpartition.ofSetoid V _ _ s (Classical.decRel s.r)
    have hmem : b ∈ P.part a ↔ s a b :=
      @Finpartition.mem_part_ofSetoid_iff_rel V _ a _ s (Classical.decRel s.r) b
    change P.part a = P.part b ↔ s a b
    rw [eq_comm, ← P.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ a), hmem]
  right_inv P := by
    let s : Setoid V := Setoid.ker P.part
    let Q := @Finpartition.ofSetoid V _ _ s (Classical.decRel s.r)
    have hpart : ∀ a : V, Q.part a = P.part a := fun a ↦ Finset.ext fun b ↦ by
      have hmem : b ∈ Q.part a ↔ s a b :=
        @Finpartition.mem_part_ofSetoid_iff_rel V _ a _ s (Classical.decRel s.r) b
      rw [hmem, P.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ a)]
      exact eq_comm
    ext p
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨a, -, rfl⟩ := Q.part_surjOn hp
      rw [hpart]
      exact P.part_mem.2 (Finset.mem_univ a)
    · obtain ⟨a, -, rfl⟩ := P.part_surjOn hp
      rw [← hpart]
      exact Q.part_mem.2 (Finset.mem_univ a)

/-- Canonical bijection between feasible clique-partitioning edge vectors `feasibleSetP V` and
finite partitions `Finpartition (Finset.univ : Finset V)` on a finite vertex type `V`. -/
@[expose] noncomputable def feasibleSetPEquivFinpartition (V : Type*) [Fintype V] [DecidableEq V] :
    feasibleSetP V ≃ Finpartition (Finset.univ : Finset V) :=
  (feasibleSetPEquivSetoid V).trans (setoidEquivFinpartition V)

/-- Membership in the partition part of `feasibleSetPEquivFinpartition V x`. -/
@[simp]
theorem mem_part_feasibleSetPEquivFinpartition_iff [Fintype V] [DecidableEq V]
    (x : feasibleSetP V) (i j : V) :
    j ∈ (feasibleSetPEquivFinpartition V x).part i ↔ i = j ∨ (solutionGraph x.1).Adj i j := by
  let s := feasibleSetPEquivSetoid V x
  exact @Finpartition.mem_part_ofSetoid_iff_rel V _ i _ s (Classical.decRel s.r) j

private def setoidCongr {W : Type*} (e : V ≃ W) : Setoid V ≃ Setoid W where
  toFun := Setoid.comap e.symm
  invFun := Setoid.comap e
  left_inv s := by ext i j; change s (e.symm (e i)) (e.symm (e j)) ↔ s i j; simp
  right_inv s := by ext i j; change s (e (e.symm i)) (e (e.symm j)) ↔ s i j; simp

/-- On any finite vertex set `V`, the cardinality of `feasibleSetP V` is the Bell number
`(Nat.card V).bell`. -/
theorem natCard_feasibleSetP [Finite V] :
    Nat.card (feasibleSetP V) = (Nat.card V).bell := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  have hcardV : Nat.card V = n := by
    rw [Nat.card_congr e, Nat.card_fin]
  have hequiv :
      feasibleSetP V ≃ Finpartition (Finset.univ : Finset (Fin n)) :=
    (feasibleSetPEquivSetoid V).trans
      ((setoidCongr e).trans (setoidEquivFinpartition (Fin n)))
  rw [hcardV, Nat.card_congr hequiv, Nat.card_eq_fintype_card,
    Finpartition.card_finpartition (Finset.univ : Finset (Fin n)), Finset.card_univ,
    Fintype.card_fin]

/-- On a `Subsingleton` vertex type (`0` or `1` vertex), `feasibleSetP V` has cardinality `1`. -/
theorem natCard_feasibleSetP_subsingleton [Subsingleton V] :
    Nat.card (feasibleSetP V) = 1 := by
  rw [natCard_feasibleSetP]
  rcases isEmpty_or_nonempty V with h_empty | h_nonempty
  · rw [Nat.card_of_isEmpty, Nat.bell_zero]
  · rw [Nat.card_unique, Nat.bell_one]

/-- On `3` vertices, `feasibleSetP (Fin 3)` has cardinality `B_3 = 5`. -/
theorem natCard_feasibleSetP_fin_three : Nat.card (feasibleSetP (Fin 3)) = 5 := by
  rw [natCard_feasibleSetP, Nat.card_fin, Nat.bell_succ 2]
  have hIic : Finset.Iic 2 = ({0, 1, 2} : Finset ℕ) := by decide
  rw [hIic]
  simp [Nat.choose]

/-- Explicit `2`-edge path (wedge) indicator vector on `Fin 3` assigning `1` to `{0, 1}` and
`{1, 2}` and `0` to `{0, 2}`. -/
@[expose] def finThreeWedgeVec : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℝ :=
  fun e ↦ if (e : Sym2 (Fin 3)) = s(0, 2) then 0 else 1

/-- Definitional expansion of `finThreeWedgeVec`. -/
lemma finThreeWedgeVec_def :
    finThreeWedgeVec =
      fun e : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦ if (e : Sym2 (Fin 3)) = s(0, 2) then 0 else 1 :=
  rfl

/-- `finThreeWedgeVec` is a binary edge vector on `Fin 3`. -/
theorem isBinaryEdgeVec_finThreeWedgeVec : IsBinaryEdgeVec finThreeWedgeVec := by
  intro e
  rw [finThreeWedgeVec_def]
  dsimp only
  split_ifs <;> simp

/-- `finThreeWedgeVec` violates the triangle transitivity constraint on `(0, 1, 2)` and hence does
not belong to `feasibleSetP (Fin 3)`. -/
theorem finThreeWedgeVec_notMem_feasibleSetP : finThreeWedgeVec ∉ feasibleSetP (Fin 3) := by
  intro hmem
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hineq := hmem.2 h01 h12 h02
  have hx01 : finThreeWedgeVec (completeEdge h01) = 1 := by
    simp only [finThreeWedgeVec_def, coe_completeEdge]
    norm_num [Sym2.eq]
  have hx12 : finThreeWedgeVec (completeEdge h12) = 1 := by
    simp only [finThreeWedgeVec_def, coe_completeEdge]
    norm_num [Sym2.eq]
  have hx02 : finThreeWedgeVec (completeEdge h02) = 0 := by
    simp only [finThreeWedgeVec_def, coe_completeEdge, ↓reduceIte]
  rw [hx01, hx12, hx02] at hineq
  norm_num at hineq

end PartitionEquivalence

end PaperLib.Optimization.CliquePartitioning

end
