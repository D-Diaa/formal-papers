module

public import TauCeti.LowDimTopology.Plumbing.SpinC

import all TauCeti.LowDimTopology.Plumbing.SpinC

/-!
# Shared Plumbing-Graph Extensionality, $\mathrm{Spin}^c$, Neighbor-Sum, and `A₂` Helpers

This module consolidates foundational `TauCeti.PlumbingGraph` lemmas shared across the
`PaperLib.LowDimTopology.Plumbing` modules:

1. **Extensionality (`TauCeti.PlumbingGraph.ext`)**: two plumbing graphs on the same vertex type
   agree when their underlying simple graphs and framing weight functions agree.
2. **Explicit $\mathrm{Spin}^c$-equivalence characterizations
   (`TauCeti.PlumbingGraph.isSpinCEquivalent_iff`, `TauCeti.PlumbingGraph.spinCSetoid_equiv_iff`,
   `TauCeti.PlumbingGraph.characteristicOrbit_eq_mk`)**:
   exposes the lattice-orbit definition of `PlumbingGraph.IsSpinCEquivalent`, the setoid
   relation of `PlumbingGraph.spinCSetoid`, and the quotient-class presentation of
   `PlumbingGraph.characteristicOrbit`.
3. **Adjacency indicator sums (`TauCeti.PlumbingGraph.sum_ite_adj_const`)**: summing a constant
   `c` over vertices adjacent to `i` equals `degree i • c` in any additive commutative monoid.
4. **Framing weights of `A₂` (`TauCeti.a2Plumbing_weight`)**: every vertex of `TauCeti.a2Plumbing`
   has framing weight `-2`, mirroring `TauCeti.e8Plumbing_weight`.

## Main declarations

- `TauCeti.PlumbingGraph.ext`, `TauCeti.PlumbingGraph.ext_iff`: extensionality for
  `PlumbingGraph V` in `toSimpleGraph` and `weight`.
- `TauCeti.PlumbingGraph.isSpinCEquivalent_iff`: explicit lattice-translation characterization of
  `PlumbingGraph.IsSpinCEquivalent`.
- `TauCeti.PlumbingGraph.spinCSetoid_equiv_iff`: identification of `PlumbingGraph.spinCSetoid`
  equivalence with `PlumbingGraph.IsSpinCEquivalent`.
- `TauCeti.PlumbingGraph.characteristicOrbit_eq_mk`: identification of
  `PlumbingGraph.characteristicOrbit` with `Quotient.mk P.spinCSetoid`.
- `TauCeti.PlumbingGraph.sum_ite_adj_const`: constant adjacency indicator sum equals
  `P.toSimpleGraph.degree i • c`.
- `TauCeti.a2Plumbing_weight`: `a2Plumbing.weight v = -2` for all `v : Fin 2`.

## Implementation notes

`TauCeti.LowDimTopology.Plumbing.SpinC` keeps the bodies of `PlumbingGraph.IsSpinCEquivalent`,
`PlumbingGraph.spinCSetoid`, and `PlumbingGraph.characteristicOrbit` private, so this module
centralizes `import all TauCeti.LowDimTopology.Plumbing.SpinC` to expose `isSpinCEquivalent_iff`,
`spinCSetoid_equiv_iff`, and `characteristicOrbit_eq_mk` for all downstream `Plumbing` modules
without modifying `TauCeti`.
-/

open scoped Matrix

public section

namespace TauCeti

namespace PlumbingGraph

/-- Two plumbing graphs on the same vertex type are equal if their underlying simple graphs
and framing weight functions agree. -/
@[ext (iff := false)]
theorem ext {V : Type*} {P Q : PlumbingGraph V}
    (hG : P.toSimpleGraph = Q.toSimpleGraph) (hw : P.weight = Q.weight) : P = Q := by
  cases P with | mk G₁ d₁ w₁ =>
  cases Q with | mk G₂ d₂ w₂ =>
  dsimp at hG hw
  subst hG hw
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  subst hd
  rfl

/-- Two plumbing graphs on the same vertex type are equal if and only if their underlying simple
graphs and framing weight functions agree. -/
protected theorem ext_iff {V : Type*} {P Q : PlumbingGraph V} :
    P = Q ↔ P.toSimpleGraph = Q.toSimpleGraph ∧ P.weight = Q.weight :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hG, hw⟩ ↦ ext hG hw⟩

/-- Explicit characterization of `P.IsSpinCEquivalent`: two characteristic covectors lie in the
same lattice orbit if and only if they differ by twice a vector in the image of
`P.intersectionMatrix`. -/
@[grind =]
theorem isSpinCEquivalent_iff {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (k l : P.characteristicVectors) :
    P.IsSpinCEquivalent k l ↔
      ∃ x : V → ℤ, l.val = fun v ↦ k.val v + 2 * (P.intersectionMatrix *ᵥ x) v :=
  (Iff.rfl)

/-- Equivalence in `P.spinCSetoid` is `P.IsSpinCEquivalent`. -/
theorem spinCSetoid_equiv_iff {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (k l : P.characteristicVectors) :
    @HasEquiv.Equiv P.characteristicVectors (@instHasEquivOfSetoid _ P.spinCSetoid) k l ↔
      P.IsSpinCEquivalent k l :=
  (Iff.rfl)

/-- `P.characteristicOrbit k` is the quotient class `Quotient.mk P.spinCSetoid k`. -/
theorem characteristicOrbit_eq_mk {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (k : P.characteristicVectors) :
    P.characteristicOrbit k = Quotient.mk P.spinCSetoid k :=
  (rfl)

/-- Summing a constant `c` over vertices adjacent to `i` equals `degree i • c`. -/
theorem sum_ite_adj_const {V M : Type*} [Fintype V] [AddCommMonoid M]
    (P : PlumbingGraph V) (i : V) (c : M) :
    (∑ j : V, if P.toSimpleGraph.Adj i j then c else 0) =
      P.toSimpleGraph.degree i • c := by
  rw [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree]

end PlumbingGraph

/-- Every vertex of the `A₂` plumbing graph has framing weight `-2`. -/
@[simp]
theorem a2Plumbing_weight (v : Fin 2) : a2Plumbing.weight v = -2 := by
  rw [← a2Plumbing.intersectionMatrix_diag v, a2Plumbing_intersectionMatrix]
  match v with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

end TauCeti
