/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Linear Propagation Along Walks and Global Positivity on Connected Graphs

This module establishes affine-linear propagation of vertex-function inequalities along walks in a
simple graph and deduces global strict positivity on finite connected graphs under a single-vertex
threshold exceeding the worst-case path accumulation term. A sharpness counterexample on `Fin 2`
with the edgeless graph `⊥` and integer scalars demonstrates that connectedness cannot be omitted.

All results are universe-polymorphic in the vertex type and scalar semiring, and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Combinatorics.SimpleGraph.walk_le_linear_of_adj`: if `0 ≤ C₁` and
  `a x ≤ C₁ * a y + C₂` along every edge `G.Adj x y`, then along every `u`–`v` walk `p`,
  `a u ≤ C₁ ^ p.length * a v + C₂ * ∑ r ∈ Finset.range p.length, C₁ ^ r`.
* `PaperLib.Combinatorics.SimpleGraph.connected_pos_of_adj_le_linear`: on a finite connected graph
  `G`, if `0 ≤ C₁`, `0 ≤ C₂`, `a x ≤ C₁ * a y + C₂` along every edge, and some vertex `u₀`
  satisfies `C₂ * ∑ r ∈ Finset.range (Fintype.card V - 1), C₁ ^ r < a u₀`, then `0 < a v` for all
  vertices `v`.
* `PaperLib.Combinatorics.SimpleGraph.exists_disconnected_counterexample_adj_le_linear`: explicit
  `ℤ`-valued counterexample on `⊥ : SimpleGraph (Fin 2)` showing that connectedness is essential.

## References

* R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics **173**, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.

## Tags

simple graph, walk, path, connectivity, linear propagation
-/

public section

namespace PaperLib.Combinatorics.SimpleGraph

open _root_.SimpleGraph

section LinearPropagation

/-- Propagates an affine-linear edge inequality `a x ≤ C₁ * a y + C₂` with `0 ≤ C₁` along any
walk `p : G.Walk u v` in a simple graph `G`, taking values in a linearly ordered commutative
semiring `R`. -/
theorem walk_le_linear_of_adj {V R : Type*} [CommSemiring R] [LinearOrder R] [IsOrderedRing R]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) {a : V → R} {C₁ C₂ : R} (hC₁ : 0 ≤ C₁)
    (hadj : ∀ x y, G.Adj x y → a x ≤ C₁ * a y + C₂) :
    a u ≤ C₁ ^ p.length * a v + C₂ * ∑ r ∈ Finset.range p.length, C₁ ^ r := by
  induction p with
  | nil => simp
  | @cons u w v huw q ih =>
    have hstep : a u ≤ C₁ * a w + C₂ := hadj u w huw
    have hmul : C₁ * a w ≤ C₁ * (C₁ ^ q.length * a v +
        C₂ * ∑ r ∈ Finset.range q.length, C₁ ^ r) :=
      mul_le_mul_of_nonneg_left ih hC₁
    have hadd : a u ≤ C₁ * (C₁ ^ q.length * a v +
        C₂ * ∑ r ∈ Finset.range q.length, C₁ ^ r) + C₂ :=
      hstep.trans (add_le_add hmul le_rfl)
    calc
      a u ≤ C₁ * (C₁ ^ q.length * a v + C₂ * ∑ r ∈ Finset.range q.length, C₁ ^ r) + C₂ := hadd
      _ = (C₁ * C₁ ^ q.length) * a v +
            (C₂ * (C₁ * ∑ r ∈ Finset.range q.length, C₁ ^ r) + C₂) := by
          rw [mul_add, add_assoc, ← mul_assoc, ← mul_assoc, mul_comm C₁ C₂, mul_assoc C₂]
      _ = C₁ ^ (q.length + 1) * a v +
            C₂ * (∑ r ∈ Finset.range q.length, C₁ ^ (r + 1) + C₁ ^ 0) := by
          rw [← pow_succ', Finset.mul_sum]
          simp_rw [← pow_succ']
          rw [pow_zero, mul_add, mul_one]
      _ = C₁ ^ (q.length + 1) * a v + C₂ * ∑ r ∈ Finset.range (q.length + 1), C₁ ^ r := by
          rw [← Finset.sum_range_succ' (fun r ↦ C₁ ^ r) q.length]

/-- On a finite connected simple graph `G`, an affine-linear edge inequality `a x ≤ C₁ * a y + C₂`
with `0 ≤ C₁` and `0 ≤ C₂` propagates global strict positivity `0 < a v` from any single vertex
`u₀` where `a u₀` exceeds the path-length accumulation bound `C₂ * ∑ r < |V| - 1, C₁ ^ r`. -/
theorem connected_pos_of_adj_le_linear {V R : Type*} [Fintype V] [CommSemiring R]
    [LinearOrder R] [IsOrderedRing R] {G : SimpleGraph V} (hG : G.Connected) {a : V → R}
    {C₁ C₂ : R} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hadj : ∀ x y, G.Adj x y → a x ≤ C₁ * a y + C₂)
    (hu₀ : ∃ u₀ : V, C₂ * ∑ r ∈ Finset.range (Fintype.card V - 1), C₁ ^ r < a u₀) :
    ∀ v : V, 0 < a v := by
  classical
  obtain ⟨u₀, hu₀⟩ := hu₀
  intro v
  by_contra hv
  have hv_le : a v ≤ 0 := le_of_not_gt hv
  obtain ⟨p₀⟩ := hG.preconnected u₀ v
  let p : G.Walk u₀ v := p₀.bypass
  have hp_len : p.length ≤ Fintype.card V - 1 :=
    Nat.le_sub_one_of_lt p₀.bypass_isPath.length_lt
  have hwalk := walk_le_linear_of_adj p hC₁ hadj
  have hpow_nonneg : 0 ≤ C₁ ^ p.length := pow_nonneg hC₁ p.length
  have hterm₁ : C₁ ^ p.length * a v ≤ 0 := by
    simpa only [mul_zero] using mul_le_mul_of_nonneg_left hv_le hpow_nonneg
  have hsum_le : ∑ r ∈ Finset.range p.length, C₁ ^ r ≤
      ∑ r ∈ Finset.range (Fintype.card V - 1), C₁ ^ r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp_len) fun r _ _ ↦ pow_nonneg hC₁ r
  have hterm₂ : C₂ * ∑ r ∈ Finset.range p.length, C₁ ^ r ≤
      C₂ * ∑ r ∈ Finset.range (Fintype.card V - 1), C₁ ^ r :=
    mul_le_mul_of_nonneg_left hsum_le hC₂
  have hle : a u₀ ≤ C₂ * ∑ r ∈ Finset.range (Fintype.card V - 1), C₁ ^ r := by
    calc
      a u₀ ≤ C₁ ^ p.length * a v + C₂ * ∑ r ∈ Finset.range p.length, C₁ ^ r := hwalk
      _ ≤ 0 + C₂ * ∑ r ∈ Finset.range (Fintype.card V - 1), C₁ ^ r := add_le_add hterm₁ hterm₂
      _ = C₂ * ∑ r ∈ Finset.range (Fintype.card V - 1), C₁ ^ r := zero_add _
  exact absurd hu₀ (not_lt_of_ge hle)

/-- Connectedness is necessary in `connected_pos_of_adj_le_linear`: on `Fin 2` with the edgeless
graph `⊥` and integer scalars, all edge and threshold hypotheses can hold while positivity fails
at a vertex in another connected component. -/
theorem exists_disconnected_counterexample_adj_le_linear :
    ∃ (G : SimpleGraph (Fin 2)) (a : Fin 2 → ℤ) (C₁ C₂ : ℤ),
      ¬G.Connected ∧
      0 ≤ C₁ ∧
      0 ≤ C₂ ∧
      (∀ x y, G.Adj x y → a x ≤ C₁ * a y + C₂) ∧
      (∃ u₀ : Fin 2, C₂ * ∑ r ∈ Finset.range (Fintype.card (Fin 2) - 1), C₁ ^ r < a u₀) ∧
      ¬∀ v : Fin 2, 0 < a v := by
  refine ⟨(⊥ : SimpleGraph (Fin 2)), fun i ↦ if i = 0 then 2 else 0, 1, 1, ?_,
    zero_le_one, zero_le_one, ?_, ?_, ?_⟩
  · intro hconn
    obtain ⟨w⟩ := hconn.preconnected 0 1
    cases w with
    | cons hadj _ => exact hadj
  · intro x y hxy
    exact False.elim hxy
  · refine ⟨0, ?_⟩
    simp
  · intro hpos
    have h1 := hpos 1
    simp at h1

example :
    ∀ v : Fin 3, 0 < (fun i : Fin 3 ↦ if i = 0 then (4 : ℤ) else 2) v := by
  refine connected_pos_of_adj_le_linear (G := (⊤ : SimpleGraph (Fin 3)))
    (a := fun i : Fin 3 ↦ if i = 0 then (4 : ℤ) else 2) (C₁ := 2) (C₂ := 1)
    ⟨fun u v ↦ ?_⟩ (by decide) (by decide) ?_ ?_
  · by_cases huv : u = v
    · subst huv; rfl
    · exact SimpleGraph.Adj.reachable huv
  · intro x y _
    split_ifs <;> omega
  · exact ⟨0, by simp [Finset.sum_range_succ]⟩

end LinearPropagation

end PaperLib.Combinatorics.SimpleGraph
