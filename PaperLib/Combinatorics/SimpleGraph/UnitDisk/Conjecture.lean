/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.SimpleGraph.UnitDisk.Basic

/-!
# The Unit Disk Domination--Packing Conjecture

This module defines canonical `Prop` predicates for the unit disk domination--packing
conjecture relating the domination number $\gamma(G)$ and the closed-neighborhood `2`-packing
number $\rho(G)$ of finite unit disk graphs:

* `PaperLib.SimpleGraph.UnitDiskDominationPackingFor`: for a finite simple graph `G`, if `G` is a
  unit disk graph (`G.IsUnitDiskGraph`), then `G.dominationNumber ≤ 3 * G.packingNumber`.
* `PaperLib.SimpleGraph.UnitDiskDominationPackingConjecture`: universal conjecture over all `n : ℕ`
  and `G : SimpleGraph (Fin n)` that `UnitDiskDominationPackingFor G` holds (with
  universe-polymorphic characterization
  `PaperLib.SimpleGraph.unitDiskDominationPackingConjecture_iff.{u}` over arbitrary `Fintype V` and
  isomorphism/connected-component reductions).

Defined strictly as `Prop` predicates in Lean with standard Lean axioms (never `megatheorem` or
`axiom`), together with conditional consequences and unconditional verification on $K_V$,
$\overline{K_n}$, $C_4$, and $C_6$.

## Main definitions

* `PaperLib.SimpleGraph.UnitDiskDominationPackingFor`: domination--packing bound
  $\gamma(G) \le 3\rho(G)$ for a fixed finite unit disk graph `G`.
* `PaperLib.SimpleGraph.UnitDiskDominationPackingConjecture`: universal open conjecture asserting
  `UnitDiskDominationPackingFor G` for every finite graph `G`.

## Main results

* `PaperLib.SimpleGraph.unitDiskDominationPackingFor_def`,
  `PaperLib.SimpleGraph.unitDiskDominationPackingFor_iff`,
  `PaperLib.SimpleGraph.Iso.unitDiskDominationPackingFor_iff`,
  `PaperLib.SimpleGraph.unitDiskDominationPackingFor_of_forall_connectedComponent`,
  `PaperLib.SimpleGraph.UnitDiskDominationPackingFor.sum`.
* `PaperLib.SimpleGraph.unitDiskDominationPackingConjecture_def`,
  `PaperLib.SimpleGraph.unitDiskDominationPackingConjecture_iff_fin`,
  `PaperLib.SimpleGraph.unitDiskDominationPackingConjecture_iff`, and
  `UnitDiskDominationPackingConjecture.dominationNumber_le_three_mul_packingNumber`.
* Unconditional benchmarks ($K_V$, $\overline{K_n}$, $C_4$, $C_6$):
  `PaperLib.SimpleGraph.unitDiskDominationPackingFor_top`,
  `PaperLib.SimpleGraph.unitDiskDominationPackingFor_bot_fin`,
  `PaperLib.SimpleGraph.unitDiskDominationPackingFor_cycleGraph_four`,
  `PaperLib.SimpleGraph.unitDiskDominationPackingFor_cycleGraph_six`.

## References

- B. N. Clark, C. J. Colbourn, and D. S. Johnson, *Unit disk graphs*,
  Discrete Mathematics **86** (1990), 165–177. DOI: `10.1016/0012-365x(90)90358-o`.
- M. R. Cerioli, L. Faria, T. O. Ferreira, and F. Protti, *On minimum clique partition and
  maximum independent set on unit disk graphs and penny graphs: complexity and approximation*,
  Electronic Notes in Discrete Mathematics **18** (2004), 73–79.
  DOI: `10.1016/j.endm.2004.06.012`.
- A. Dumitrescu and J. Pach, *Minimum Clique Partition in Unit Disk Graphs*,
  Graphs and Combinatorics **27** (2011), 399–411. DOI: `10.1007/s00373-011-1026-1`.
- J. Pach and P. K. Agarwal, *Combinatorial Geometry*, John Wiley & Sons, 1995.
  DOI: `10.1002/9781118033203`.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer, 2017.
  DOI: `10.1007/978-3-662-53622-3`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ConjectureDef

variable {V W : Type*}

/-- The unit disk domination--packing inequality holds for a finite graph `G`: whenever `G` is a
unit disk graph, its domination number is at most three times its packing number,
$\gamma(G) \le 3\rho(G)$. -/
def UnitDiskDominationPackingFor [Fintype V] (G : SimpleGraph V) : Prop :=
  G.IsUnitDiskGraph → G.dominationNumber ≤ 3 * G.packingNumber

/-- Definitional unfolding of `PaperLib.SimpleGraph.UnitDiskDominationPackingFor`. -/
lemma unitDiskDominationPackingFor_def [Fintype V] (G : SimpleGraph V) :
    UnitDiskDominationPackingFor G =
      (G.IsUnitDiskGraph → G.dominationNumber ≤ 3 * G.packingNumber) := by
  rfl

/-- Characterization of `PaperLib.SimpleGraph.UnitDiskDominationPackingFor`. -/
@[grind =]
lemma unitDiskDominationPackingFor_iff [Fintype V] (G : SimpleGraph V) :
    UnitDiskDominationPackingFor G ↔
      (G.IsUnitDiskGraph → G.dominationNumber ≤ 3 * G.packingNumber) := by
  rfl

/-- `UnitDiskDominationPackingFor` is invariant under graph isomorphism. -/
theorem Iso.unitDiskDominationPackingFor_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    UnitDiskDominationPackingFor G ↔ UnitDiskDominationPackingFor H := by
  rw [PaperLib.SimpleGraph.unitDiskDominationPackingFor_iff,
    PaperLib.SimpleGraph.unitDiskDominationPackingFor_iff, Iso.isUnitDiskGraph_iff e,
    e.dominationNumber_eq, e.packingNumber_eq]

/-- **Unit Disk Domination--Packing Conjecture** (Gutiérrez–Paul, 2026): every finite unit disk
graph `G` satisfies $\gamma(G) \le 3\rho(G)$. Defined on `Fin n` (with universe-polymorphic
equivalence `PaperLib.SimpleGraph.unitDiskDominationPackingConjecture_iff.{u}`). -/
def UnitDiskDominationPackingConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), UnitDiskDominationPackingFor G

/-- Definitional unfolding of `PaperLib.SimpleGraph.UnitDiskDominationPackingConjecture`. -/
lemma unitDiskDominationPackingConjecture_def :
    UnitDiskDominationPackingConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), UnitDiskDominationPackingFor G := by
  rfl

/-- Characterization of `PaperLib.SimpleGraph.UnitDiskDominationPackingConjecture` over `Fin n`. -/
@[grind =]
lemma unitDiskDominationPackingConjecture_iff_fin :
    UnitDiskDominationPackingConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), UnitDiskDominationPackingFor G := by
  rfl

/-- Universe-polymorphic characterization of
`PaperLib.SimpleGraph.UnitDiskDominationPackingConjecture` over arbitrary `Fintype` vertex
types. -/
theorem unitDiskDominationPackingConjecture_iff.{u} :
    UnitDiskDominationPackingConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), UnitDiskDominationPackingFor G := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := _root_.SimpleGraph.Iso.comap e.symm G
    exact (Iso.unitDiskDominationPackingFor_iff iso).mp
      (h (Fintype.card V) (G.comap e.symm))
  · let iso : G.comap Equiv.ulift.{u} ≃g G := _root_.SimpleGraph.Iso.comap Equiv.ulift.{u} G
    exact (Iso.unitDiskDominationPackingFor_iff iso).mp
      (h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}))

/-- Universe-polymorphic elimination of
`PaperLib.SimpleGraph.UnitDiskDominationPackingConjecture`. -/
theorem UnitDiskDominationPackingConjecture.dominationNumber_le_three_mul_packingNumber.{u}
    (h : UnitDiskDominationPackingConjecture) {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsUnitDiskGraph) :
    G.dominationNumber ≤ 3 * G.packingNumber := by
  exact (unitDiskDominationPackingConjecture_iff.{u}.mp h V G) hG

end ConjectureDef

section ReductionAndCorollaries

variable {V W : Type*}

/-- Componentwise reduction: if every connected component of a finite unit disk graph `G` satisfies
`UnitDiskDominationPackingFor`, then `G` satisfies `UnitDiskDominationPackingFor`. -/
theorem unitDiskDominationPackingFor_of_forall_connectedComponent [Fintype V]
    (G : SimpleGraph V) [∀ c : G.ConnectedComponent, Fintype c.supp]
    (hcomp : ∀ c : G.ConnectedComponent, UnitDiskDominationPackingFor (G.induce c.supp)) :
    UnitDiskDominationPackingFor G := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  intro hG
  have hdom := G.dominationNumber_eq_sum_connectedComponents
  have hpack := G.packingNumber_eq_sum_connectedComponents
  rw [hdom, hpack, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ hcomp c (IsUnitDiskGraph.induce hG c.supp)

/-- Additivity over binary disjoint sums: `UnitDiskDominationPackingFor` is preserved under
`G ⊕g H`. -/
theorem UnitDiskDominationPackingFor.sum [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : UnitDiskDominationPackingFor G)
    (hH : UnitDiskDominationPackingFor H) (hsumG : G.IsUnitDiskGraph)
    (hsumH : H.IsUnitDiskGraph) :
    UnitDiskDominationPackingFor (G ⊕g H) := by
  intro _
  rw [G.dominationNumber_sum H, G.packingNumber_sum H, Nat.mul_add]
  exact Nat.add_le_add (hG hsumG) (hH hsumH)

end ReductionAndCorollaries

section Benchmarks

/-- Unconditional verification of `UnitDiskDominationPackingFor` on every finite complete graph
$K_V$ ($\gamma = 1 \le 3\cdot 1$ when nonempty, `0 ≤ 0` when empty). -/
theorem unitDiskDominationPackingFor_top {V : Type*} [Fintype V] :
    UnitDiskDominationPackingFor (⊤ : SimpleGraph V) := by
  intro _
  by_cases hV : IsEmpty V
  · simp
  · have : Nonempty V := not_isEmpty_iff.mp hV
    rw [dominationNumber_top, packingNumber_top]
    omega

/-- Unconditional verification of `UnitDiskDominationPackingFor` on every finite edgeless graph
$\overline{K_n}$ ($\gamma = n \le 3n = 3\rho$). -/
theorem unitDiskDominationPackingFor_bot_fin (n : ℕ) :
    UnitDiskDominationPackingFor (⊥ : SimpleGraph (Fin n)) := by
  intro _
  rw [dominationNumber_bot_fin, packingNumber_bot_fin]
  omega

/-- Unconditional verification of `UnitDiskDominationPackingFor` on the `4`-cycle $C_4$
($\gamma(C_4) = 2 \le 3 = 3\rho(C_4)$). -/
theorem unitDiskDominationPackingFor_cycleGraph_four :
    UnitDiskDominationPackingFor (cycleGraph 4) := by
  intro _
  rw [dominationNumber_cycleGraph_four, packingNumber_cycleGraph_four]
  omega

/-- Unconditional verification of `UnitDiskDominationPackingFor` on the `6`-cycle $C_6$
($\gamma(C_6) = 2 \le 3 = 3\rho(C_6)$). -/
theorem unitDiskDominationPackingFor_cycleGraph_six :
    UnitDiskDominationPackingFor (cycleGraph 6) := by
  intro _
  have hdom : (cycleGraph 6).dominationNumber ≤ 2 := by
    have hD : (cycleGraph 6).IsDominatingSet (({0, 3} : Finset (Fin 6)) : Set (Fin 6)) := by
      intro u hu
      fin_cases u
      · exact absurd (by simp) hu
      · exact ⟨0, by simp, by decide⟩
      · exact ⟨3, by simp, by decide⟩
      · exact absurd (by simp) hu
      · exact ⟨3, by simp, by decide⟩
      · exact ⟨0, by simp, by decide⟩
    exact ((cycleGraph 6).dominationNumber_le_of_isDominatingSet hD).trans_eq (by decide)
  have hpack : 1 ≤ (cycleGraph 6).packingNumber :=
    (cycleGraph 6).one_le_packingNumber_of_nonempty
  omega

end Benchmarks

end PaperLib.SimpleGraph
