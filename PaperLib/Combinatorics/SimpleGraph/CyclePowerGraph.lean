/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Cycle Power Graphs

This module defines the `k`-th power `C_N^k` (`PaperLib.SimpleGraph.cyclePowerGraph N k`) of the
`N`-cycle on `Fin N` as a lightweight shared graph construction under standard Lean axioms,
together with its decidable adjacency instance, adjacency characterization, and basic monotonicity
properties.

For metric, circulant, edge-cut, and critical-group theory of
`(SimpleGraph.cycleGraph N).graphPower k` and `SimpleGraph.squareCycleGraph`, see
`PaperLib.Combinatorics.SimpleGraph.CyclePower` and
`PaperLib.Combinatorics.SimpleGraph.SquareCycle`; this module provides the standalone arithmetic
`Fin N` model with a minimal 3-Mathlib-import cone for consumers such as `GraphMinor` and
`HypergraphRegularity`.

## Main definitions

* `PaperLib.SimpleGraph.cyclePowerGraph`: the `k`-th power `C_N^k` of the `N`-cycle on `Fin N`,
  where distinct vertices `x ≠ y` are adjacent iff `y.val ≡ x.val + s [MOD N]` or
  `x.val ≡ y.val + s [MOD N]` for some `1 ≤ s ≤ k`.
* `PaperLib.SimpleGraph.instDecidableRelCyclePowerGraph`: decidability of adjacency in
  `PaperLib.SimpleGraph.cyclePowerGraph`.

## Main results

* `PaperLib.SimpleGraph.cyclePowerGraph_adj`: adjacency characterization for `cyclePowerGraph`.
* `PaperLib.SimpleGraph.cyclePowerGraph_zero_right`: `cyclePowerGraph N 0 = ⊥`.
* `PaperLib.SimpleGraph.cyclePowerGraph_mono`: monotonicity of `cyclePowerGraph N k` in `k`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  2007, DOI `10.1007/978-1-84628-970-5`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
-/

public section

namespace PaperLib.SimpleGraph

/-- The `k`-th power `C_N^k` of the `N`-cycle on `Fin N`, where distinct vertices `x ≠ y` are
adjacent iff `y.val ≡ x.val + s [MOD N]` or `x.val ≡ y.val + s [MOD N]` for some `1 ≤ s ≤ k`. -/
@[expose] def cyclePowerGraph (N k : ℕ) : _root_.SimpleGraph (Fin N) where
  Adj x y := x ≠ y ∧ ∃ s ∈ Finset.Icc 1 k,
    y.val ≡ x.val + s [MOD N] ∨ x.val ≡ y.val + s [MOD N]
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hs, hm⟩ ↦ ⟨hs, hm.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `PaperLib.SimpleGraph.cyclePowerGraph`. -/
instance instDecidableRelCyclePowerGraph (N k : ℕ) :
    DecidableRel (cyclePowerGraph N k).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (x ≠ y ∧ ∃ s ∈ Finset.Icc 1 k,
      y.val ≡ x.val + s [MOD N] ∨ x.val ≡ y.val + s [MOD N]))

/-- Adjacency characterization in `PaperLib.SimpleGraph.cyclePowerGraph`. -/
@[simp, grind =]
theorem cyclePowerGraph_adj {N k : ℕ} {x y : Fin N} :
    (cyclePowerGraph N k).Adj x y ↔
      x ≠ y ∧ ∃ s ∈ Finset.Icc 1 k, y.val ≡ x.val + s [MOD N] ∨ x.val ≡ y.val + s [MOD N] := by
  rfl

/-- The `0`-th power `C_N^0` of the `N`-cycle is the edgeless graph `⊥`. -/
@[simp]
theorem cyclePowerGraph_zero_right (N : ℕ) : cyclePowerGraph N 0 = ⊥ := by
  ext x y
  simp [cyclePowerGraph_adj]

/-- Increasing the power exponent `k` adds edges to `cyclePowerGraph N k`. -/
theorem cyclePowerGraph_mono {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cyclePowerGraph N k₁ ≤ cyclePowerGraph N k₂ := fun _ _ ⟨hne, s, hs, hmod⟩ ↦
  ⟨hne, s, Finset.Icc_subset_Icc_right hk hs, hmod⟩

example : (cyclePowerGraph 6 2).Adj 0 2 := by decide

example : ¬ (cyclePowerGraph 6 2).Adj 0 3 := by decide

end PaperLib.SimpleGraph
