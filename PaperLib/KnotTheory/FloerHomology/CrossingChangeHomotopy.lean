module

public import TauCeti.KnotTheory.Grid.CrossingChange.Homotopy.InitialTerminal
public import TauCeti.KnotTheory.Grid.CrossingChange.Homotopy.Mixed
public import TauCeti.KnotTheory.Grid.CrossingChange.Homotopy.SameSide
public import TauCeti.KnotTheory.Grid.CrossingChange.Homotopy.Unpaired

import TauCeti.Algebra.BigOperators.Finset.Pairing

/-!
# The Crossing-Change Chain Homotopy Equation in Grid Homology

Let `C` be a column turn at cyclically adjacent columns `a = C.column` and `b = finRotate n a` of
a grid diagram `G`, turning in row `s = C.turnRow`, and let `t` be a second row distinct from `s`
such that the annulus squares `G.crossingChangeAnnulusSquares C t` carry no `X`-marking. Write
`Φ = G.commutationMap R C : GC⁻(G) → GC⁻(G')` for the forward commutation map to
`G' = G.swapColumns a b`, `Ψ = G'.commutationMap R (C.withTurnRow t) : GC⁻(G') → GC⁻(G)` for the
return commutation map, and `H = G.crossingChangeHomotopy R C t : GC⁻(G) → GC⁻(G)` for the
crossing-change hexagon-counting map.

`TauCeti.KnotTheory.Grid.CrossingChange.Homotopy.*` reduces the homotopy equation
`∂ ∘ H + H ∘ ∂ = w + Ψ ∘ Φ` over any commutative semiring `R` of characteristic two to an
off-diagonal weight identity (`Recut.lean`), establishes the unique geometric matching of all four
turn-side branches of pentagon pairs with unpaired hexagon composites (`Mixed.lean`,
`SameSide.lean`), proves the terminal--initial finite-sum bijection (`TerminalInitialSum.lean`),
and shows that every off-diagonal unpaired composite arises from a counted pentagon pair
(`Unpaired.lean`).

This module completes the finite-sum assembly under standard Lean axioms:

1. Proves the remaining three off-diagonal finite-sum bijections (initial--terminal,
   terminal--terminal, and initial--initial pentagon pairs to their exact unpaired hexagon
   composite partner `Finset`s), valid over every commutative semiring `R`.
2. Proves that the four partner `Finset`s are pairwise disjoint inside
   `G.crossingChangeUnpairedHexagonComposites C t x z` and that their union exhausts all
   off-diagonal unpaired composites.
3. Combines the four branches to prove the off-diagonal weight identity, the general crossing-change
   homotopy equation `∂ ∘ H + H ∘ ∂ = w + Ψ ∘ Φ`, its two interleaving-column specializations
   (`∂H + H∂ = V_b + ΨΦ` and `∂H + H∂ = V_a + ΨΦ`), and the paired Ozsváth--Stipsicz--Szabó
   crossing-change chain homotopy theorem `TauCeti.GridDiagram.crossingChange_homotopy`.

## Main declarations

* `TauCeti.GridDiagram.crossingChangeInitialTerminalPairs`,
  `TauCeti.GridDiagram.crossingChangeInitialTerminalPartners`,
  `TauCeti.GridDiagram.sum_rename_initialPentagonCoefficient_mul_pentagonCoefficient_eq_partners`:
  the off-diagonal initial--terminal pentagon-pair finite-sum bijection.
* `TauCeti.GridDiagram.crossingChangeTerminalPairs`,
  `TauCeti.GridDiagram.crossingChangeTerminalPartners`,
  `TauCeti.GridDiagram.sum_rename_pentagonCoefficient_mul_pentagonCoefficient_eq_partners`:
  the off-diagonal terminal--terminal pentagon-pair recut finite-sum bijection.
* `TauCeti.GridDiagram.crossingChangeInitialPairs`,
  `TauCeti.GridDiagram.crossingChangeInitialPartners`,
  `TauCeti.GridDiagram.sum_rename_initialPentagonCoefficient_mul_initialPentagon_eq_partners`:
  the off-diagonal initial--initial pentagon-pair recut finite-sum bijection.
* `TauCeti.GridDiagram.crossingChangeUnpairedHexagonComposites_eq_union_partners`: off the
  diagonal, the four pairwise-disjoint partner families exhaust all unpaired hexagon composites.
* `TauCeti.GridDiagram.sum_crossingChangeHexagonCompositeWeight_unpaired_eq_sum_pentagon`:
  off-diagonal equality between the unpaired hexagon-composite sum and the round-trip pentagon
  coefficient sum over every commutative semiring.
*
  `TauCeti.GridDiagram.unblockedDifferential_crossingChangeHomotopy_add_eq_crossing_change_homotopy`
  and
  `TauCeti.GridDiagram.unblockedDifferential_crossingChangeHomotopy_add_eq_of_mem_columnArc_crossin`
  and
  `TauCeti.GridDiagram.unblockedDifferential_crossingChangeHomotopy_add_eq_of_notMem_columnArc_cros`
  give the crossing-change chain homotopy equations `∂H + H∂ = w + ΨΦ`, `∂H + H∂ = V_b + ΨΦ`, and
  `∂H + H∂ = V_a + ΨΦ` over any commutative semiring of characteristic two.
* `TauCeti.GridDiagram.crossingChange_homotopy`: the Ozsváth--Stipsicz--Szabó paired
  crossing-change chain homotopy theorem under standard Lean axioms.

## Source correspondence

- `\label{subsec:fkh_grid_crossing_change}` and `\label{thm:fkh_oss_crossing_change_homotopy}`
  (Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Proposition 6.1.1 / Section 6.1;
  Sarkar 2011; Kendall, arXiv:2303.04227, Section 3).
-/

public section

namespace TauCeti.GridDiagram

section

variable {n : ℕ} (G : GridDiagram n) (C : ColumnTurn n) (t : Fin n)

local notation "a" => C.column
local notation "b" => finRotate n C.column

/-! ### Terminal--initial and initial--terminal pentagon pairs and partners -/

/-- The terminal--initial pentagon pairs in the round trip through the exchanged diagram:
a terminal-side pentagon turning in row `C.turnRow` followed by an initial-side pentagon
turning in row `t`. -/
noncomputable def crossingChangeTerminalInitialPairs (x z : GridState n) :
    Finset (GridTwoStepDecomposition (GridPentagonBetween a C.turnRow)
      (GridInitialPentagonBetween a t) x z) :=
  GridTwoStepDecomposition.decompositionsOf (G.pentagons C)
    ((G.swapColumns a b).initialPentagons (C.withTurnRow t)) x z

/-- A terminal--initial pair is counted exactly when each of its pentagons is counted. -/
@[simp]
theorem mem_crossingChangeTerminalInitialPairs {x z : GridState n}
    (D : GridTwoStepDecomposition (GridPentagonBetween a C.turnRow)
      (GridInitialPentagonBetween a t) x z) :
    D ∈ G.crossingChangeTerminalInitialPairs C t x z ↔
      D.first ∈ G.pentagons C x D.middle ∧
        D.second ∈ (G.swapColumns a b).initialPentagons (C.withTurnRow t) D.middle z := by
  rw [crossingChangeTerminalInitialPairs, GridTwoStepDecomposition.mem_decompositionsOf]

/-- The exact image of terminal--initial pairs among the unpaired crossing-change composites. -/
noncomputable def crossingChangeTerminalInitialPartners (x z : GridState n) :
    Finset (GridHexagonCompositeDecomposition a C.turnRow t x z) := by
  classical
  exact (G.crossingChangeUnpairedHexagonComposites C t x z).filter fun F =>
    ∃ D ∈ G.crossingChangeTerminalInitialPairs C t x z,
      (⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩ :
        GridRectangleDecomposition x z) = F.toRectangleDecomposition

/-- Terminal--initial partners are exactly the unpaired composites sharing the underlying
rectangle decomposition of a counted terminal--initial pair. -/
@[simp]
theorem mem_crossingChangeTerminalInitialPartners {x z : GridState n}
    (F : GridHexagonCompositeDecomposition a C.turnRow t x z) :
    F ∈ G.crossingChangeTerminalInitialPartners C t x z ↔
      F ∈ G.crossingChangeUnpairedHexagonComposites C t x z ∧
        ∃ D ∈ G.crossingChangeTerminalInitialPairs C t x z,
          (⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩ :
            GridRectangleDecomposition x z) = F.toRectangleDecomposition := by
  classical
  simp only [crossingChangeTerminalInitialPartners, Finset.mem_filter]

/-- Every terminal--initial partner is an unpaired crossing-change composite. -/
theorem crossingChangeTerminalInitialPartners_subset (x z : GridState n) :
    G.crossingChangeTerminalInitialPartners C t x z ⊆
      G.crossingChangeUnpairedHexagonComposites C t x z :=
  fun F hF => ((G.mem_crossingChangeTerminalInitialPartners C t F).mp hF).1

/-- Off the diagonal (`z ≠ x`), for distinct turn rows and with no `X`-marking in the
crossing-change annulus, the terminal--initial terms of the round-trip coefficient sum have the
same total weight as their unpaired hexagon-composite partners over every commutative semiring. -/
theorem sum_rename_pentagonCoefficient_mul_eq_sum_crossingChangeTerminalInitialPartners
    (R : Type*) [CommSemiring R] (hst : C.turnRow ≠ t)
    (hX : Disjoint (crossingChangeAnnulusSquares C t) G.XSet)
    {x z : GridState n} (hzx : z ≠ x) :
    (∑ y : GridState n,
      MvPolynomial.rename (Equiv.swap a b) (G.pentagonCoefficient R C x y) *
        (G.swapColumns a b).initialPentagonCoefficient R (C.withTurnRow t) y z) =
      ∑ F ∈ G.crossingChangeTerminalInitialPartners C t x z,
        G.crossingChangeHexagonCompositeWeight C t R F := by
  classical
  let rect (D : GridTwoStepDecomposition (GridPentagonBetween a C.turnRow)
      (GridInitialPentagonBetween a t) x z) : GridRectangleDecomposition x z :=
    ⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩
  have hinj : Function.Injective rect := fun D E h =>
    GridTwoStepDecomposition.ext_of_middle_eq
      (congrArg (fun F : GridRectangleDecomposition x z => F.middle) h)
  have hcounted {F} (hF : F ∈ G.crossingChangeTerminalInitialPartners C t x z) :=
    ((G.mem_crossingChangeUnpairedHexagonComposites C t F).mp
      (G.crossingChangeTerminalInitialPartners_subset C t x z hF)).1
  simp_rw [G.pentagonCoefficient_def R C,
    (G.swapColumns a b).initialPentagonCoefficient_def R (C.withTurnRow t),
    map_sum, Finset.sum_mul_sum]
  rw [← GridTwoStepDecomposition.sum_decompositionsOf]
  refine Finset.sum_bij_of_rel (fun D F => rect D = F.toRectangleDecomposition)
    (fun D hD => ?_) (fun D _ E _ F _ hDF hEF => hinj (hDF.trans hEF.symm))
    (fun D _ F hF F' hF' hDF hDF' => ?_)
    (fun F hF => ((G.mem_crossingChangeTerminalInitialPartners C t F).mp hF).2)
  · obtain ⟨hP, hQ⟩ := (G.mem_crossingChangeTerminalInitialPairs C t D).mp hD
    obtain ⟨F, ⟨hF, hFD, hw⟩, -⟩ :=
      existsUnique_crossingChangeUnpairedHexagonComposite_of_terminalInitialPentagonPair
        R hst hX D.first D.second hP hQ hzx
    exact ⟨F, (G.mem_crossingChangeTerminalInitialPartners C t F).mpr
      ⟨hF, D, hD, hFD.symm⟩, hFD.symm, hw.symm⟩
  · exact injOn_toRectangleDecomposition_crossingChangeHexagonCompositeDecompositions hX x z
      (hcounted hF) (hcounted hF') (hDF.symm.trans hDF')

/-- The initial--terminal pentagon pairs in the round trip through the exchanged diagram:
an initial-side pentagon turning in row `C.turnRow` followed by a terminal-side pentagon
turning in row `t`. -/
noncomputable def crossingChangeInitialTerminalPairs (x z : GridState n) :
    Finset (GridTwoStepDecomposition (GridInitialPentagonBetween a C.turnRow)
      (GridPentagonBetween a t) x z) :=
  GridTwoStepDecomposition.decompositionsOf (G.initialPentagons C)
    ((G.swapColumns a b).pentagons (C.withTurnRow t)) x z

/-- An initial--terminal pair is counted exactly when each of its pentagons is counted. -/
@[simp]
theorem mem_crossingChangeInitialTerminalPairs {x z : GridState n}
    (D : GridTwoStepDecomposition (GridInitialPentagonBetween a C.turnRow)
      (GridPentagonBetween a t) x z) :
    D ∈ G.crossingChangeInitialTerminalPairs C t x z ↔
      D.first ∈ G.initialPentagons C x D.middle ∧
        D.second ∈ (G.swapColumns a b).pentagons (C.withTurnRow t) D.middle z := by
  rw [crossingChangeInitialTerminalPairs, GridTwoStepDecomposition.mem_decompositionsOf]

/-- The exact image of initial--terminal pairs among the unpaired crossing-change composites. -/
noncomputable def crossingChangeInitialTerminalPartners (x z : GridState n) :
    Finset (GridHexagonCompositeDecomposition a C.turnRow t x z) := by
  classical
  exact (G.crossingChangeUnpairedHexagonComposites C t x z).filter fun F =>
    ∃ D ∈ G.crossingChangeInitialTerminalPairs C t x z,
      (⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩ :
        GridRectangleDecomposition x z) = F.toRectangleDecomposition

/-- Initial--terminal partners are exactly the unpaired composites sharing the underlying
rectangle decomposition of a counted initial--terminal pair. -/
@[simp]
theorem mem_crossingChangeInitialTerminalPartners {x z : GridState n}
    (F : GridHexagonCompositeDecomposition a C.turnRow t x z) :
    F ∈ G.crossingChangeInitialTerminalPartners C t x z ↔
      F ∈ G.crossingChangeUnpairedHexagonComposites C t x z ∧
        ∃ D ∈ G.crossingChangeInitialTerminalPairs C t x z,
          (⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩ :
            GridRectangleDecomposition x z) = F.toRectangleDecomposition := by
  classical
  simp only [crossingChangeInitialTerminalPartners, Finset.mem_filter]

/-- Every initial--terminal partner is an unpaired crossing-change composite. -/
theorem crossingChangeInitialTerminalPartners_subset (x z : GridState n) :
    G.crossingChangeInitialTerminalPartners C t x z ⊆
      G.crossingChangeUnpairedHexagonComposites C t x z :=
  fun F hF => ((G.mem_crossingChangeInitialTerminalPartners C t F).mp hF).1

/-- Off the diagonal (`z ≠ x`), for distinct turn rows and with no `X`-marking in the
crossing-change annulus, the initial--terminal terms of the round-trip coefficient sum have the
same total weight as their unpaired hexagon-composite partners over every commutative semiring. -/
theorem sum_rename_initialPentagonCoefficient_mul_pentagonCoefficient_eq_partners
    (R : Type*) [CommSemiring R] (hst : C.turnRow ≠ t)
    (hX : Disjoint (crossingChangeAnnulusSquares C t) G.XSet)
    {x z : GridState n} (hzx : z ≠ x) :
    (∑ y : GridState n,
      MvPolynomial.rename (Equiv.swap a b) (G.initialPentagonCoefficient R C x y) *
        (G.swapColumns a b).pentagonCoefficient R (C.withTurnRow t) y z) =
      ∑ F ∈ G.crossingChangeInitialTerminalPartners C t x z,
        G.crossingChangeHexagonCompositeWeight C t R F := by
  classical
  let rect (D : GridTwoStepDecomposition (GridInitialPentagonBetween a C.turnRow)
      (GridPentagonBetween a t) x z) : GridRectangleDecomposition x z :=
    ⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩
  have hinj : Function.Injective rect := by
    intro D E h
    exact GridTwoStepDecomposition.ext_of_middle_eq
      (congrArg (fun F : GridRectangleDecomposition x z => F.middle) h)
  have hcounted {F} (hF : F ∈ G.crossingChangeInitialTerminalPartners C t x z) :=
    ((G.mem_crossingChangeUnpairedHexagonComposites C t F).mp
      (G.crossingChangeInitialTerminalPartners_subset C t x z hF)).1
  simp_rw [G.initialPentagonCoefficient_def R C,
    (G.swapColumns a b).pentagonCoefficient_def R (C.withTurnRow t),
    map_sum, Finset.sum_mul_sum]
  rw [← GridTwoStepDecomposition.sum_decompositionsOf]
  refine Finset.sum_bij_of_rel (fun D F => rect D = F.toRectangleDecomposition)
    (fun D hD => ?_) (fun D _ E _ F _ hDF hEF => hinj (hDF.trans hEF.symm))
    (fun D _ F hF F' hF' hDF hDF' => ?_)
    (fun F hF => ((G.mem_crossingChangeInitialTerminalPartners C t F).mp hF).2)
  · obtain ⟨hP, hQ⟩ := (G.mem_crossingChangeInitialTerminalPairs C t D).mp hD
    obtain ⟨F, ⟨hF, hFD, hw⟩, -⟩ :=
      existsUnique_crossingChangeUnpairedHexagonComposite_of_initialTerminalPentagonPair
        R hst hX D.first D.second hP hQ hzx
    exact ⟨F, (G.mem_crossingChangeInitialTerminalPartners C t F).mpr
      ⟨hF, D, hD, hFD.symm⟩, hFD.symm, hw.symm⟩
  · exact injOn_toRectangleDecomposition_crossingChangeHexagonCompositeDecompositions hX x z
      (hcounted hF) (hcounted hF') (hDF.symm.trans hDF')

/-! ### Terminal--terminal pentagon pairs and partners -/

/-- The terminal--terminal pentagon pairs in the round trip through the exchanged diagram:
a terminal-side pentagon turning in row `C.turnRow` followed by a terminal-side pentagon
turning in row `t`. -/
noncomputable def crossingChangeTerminalPairs (x z : GridState n) :
    Finset (GridTwoStepDecomposition (GridPentagonBetween a C.turnRow)
      (GridPentagonBetween a t) x z) :=
  GridTwoStepDecomposition.decompositionsOf (G.pentagons C)
    ((G.swapColumns a b).pentagons (C.withTurnRow t)) x z

/-- A terminal--terminal pair is counted exactly when each of its pentagons is counted. -/
@[simp]
theorem mem_crossingChangeTerminalPairs {x z : GridState n}
    (D : GridTwoStepDecomposition (GridPentagonBetween a C.turnRow)
      (GridPentagonBetween a t) x z) :
    D ∈ G.crossingChangeTerminalPairs C t x z ↔
      D.first ∈ G.pentagons C x D.middle ∧
        D.second ∈ (G.swapColumns a b).pentagons (C.withTurnRow t) D.middle z := by
  rw [crossingChangeTerminalPairs, GridTwoStepDecomposition.mem_decompositionsOf]

/-- The exact recut image of terminal--terminal pairs among the unpaired crossing-change
composites. -/
noncomputable def crossingChangeTerminalPartners (x z : GridState n) :
    Finset (GridHexagonCompositeDecomposition a C.turnRow t x z) := by
  classical
  exact (G.crossingChangeUnpairedHexagonComposites C t x z).filter fun F =>
    ∃ D ∈ G.crossingChangeTerminalPairs C t x z,
      GridRectangleDecomposition.IsRecut
        (⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩ :
          GridRectangleDecomposition x z) F.toRectangleDecomposition

/-- Terminal--terminal partners are exactly the unpaired composites recutting a counted
terminal--terminal pentagon pair. -/
@[simp]
theorem mem_crossingChangeTerminalPartners {x z : GridState n}
    (F : GridHexagonCompositeDecomposition a C.turnRow t x z) :
    F ∈ G.crossingChangeTerminalPartners C t x z ↔
      F ∈ G.crossingChangeUnpairedHexagonComposites C t x z ∧
        ∃ D ∈ G.crossingChangeTerminalPairs C t x z,
          GridRectangleDecomposition.IsRecut
            (⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩ :
              GridRectangleDecomposition x z) F.toRectangleDecomposition := by
  classical
  simp only [crossingChangeTerminalPartners, Finset.mem_filter]

/-- Every terminal--terminal partner is an unpaired crossing-change composite. -/
theorem crossingChangeTerminalPartners_subset (x z : GridState n) :
    G.crossingChangeTerminalPartners C t x z ⊆
      G.crossingChangeUnpairedHexagonComposites C t x z :=
  fun F hF => ((G.mem_crossingChangeTerminalPartners C t F).mp hF).1

/-- Off the diagonal (`z ≠ x`), with no `X`-marking in the crossing-change annulus, the
terminal--terminal terms of the round-trip coefficient sum have the same total weight as their
unpaired hexagon-composite recut partners over every commutative semiring. -/
theorem sum_rename_pentagonCoefficient_mul_pentagonCoefficient_eq_partners
    (R : Type*) [CommSemiring R]
    (hX : Disjoint (crossingChangeAnnulusSquares C t) G.XSet)
    {x z : GridState n} (hzx : z ≠ x) :
    (∑ y : GridState n,
      MvPolynomial.rename (Equiv.swap a b) (G.pentagonCoefficient R C x y) *
        (G.swapColumns a b).pentagonCoefficient R (C.withTurnRow t) y z) =
      ∑ F ∈ G.crossingChangeTerminalPartners C t x z,
        G.crossingChangeHexagonCompositeWeight C t R F := by
  classical
  let rect (D : GridTwoStepDecomposition (GridPentagonBetween a C.turnRow)
      (GridPentagonBetween a t) x z) : GridRectangleDecomposition x z :=
    ⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩
  have hinj : Function.Injective rect := by
    intro D E h
    exact GridTwoStepDecomposition.ext_of_middle_eq
      (congrArg (fun F : GridRectangleDecomposition x z => F.middle) h)
  have hcounted {F} (hF : F ∈ G.crossingChangeTerminalPartners C t x z) :=
    ((G.mem_crossingChangeUnpairedHexagonComposites C t F).mp
      (G.crossingChangeTerminalPartners_subset C t x z hF)).1
  have hempty {D} (hD : D ∈ G.crossingChangeTerminalPairs C t x z) :
      (rect D).first.IsEmpty ∧ (rect D).second.IsEmpty := by
    obtain ⟨hP, hQ⟩ := (G.mem_crossingChangeTerminalPairs C t D).mp hD
    exact ⟨((G.mem_pentagons D.first).mp hP).1,
      (((G.swapColumns a b).mem_pentagons (C := C.withTurnRow t) D.second).mp hQ).1⟩
  simp_rw [G.pentagonCoefficient_def R C,
    (G.swapColumns a b).pentagonCoefficient_def R (C.withTurnRow t),
    map_sum, Finset.sum_mul_sum]
  rw [← GridTwoStepDecomposition.sum_decompositionsOf]
  refine Finset.sum_bij_of_rel (fun D F => (rect D).IsRecut F.toRectangleDecomposition)
    (fun D hD => ?_) (fun D hD E hE F _ hDF hEF => ?_)
    (fun D hD F hF F' hF' hDF hDF' => ?_)
    (fun F hF => ((G.mem_crossingChangeTerminalPartners C t F).mp hF).2)
  · obtain ⟨hP, hQ⟩ := (G.mem_crossingChangeTerminalPairs C t D).mp hD
    obtain ⟨⟨F, ⟨hF, hrecut⟩, -⟩, hw⟩ :=
      existsUnique_crossingChangeUnpairedHexagonComposite_of_terminalPentagonPair
        R hX D.first D.second hP hQ hzx
    exact ⟨F, (G.mem_crossingChangeTerminalPartners C t F).mpr ⟨hF, D, hD, hrecut⟩,
      hrecut, (hw F hF hrecut).symm⟩
  · obtain ⟨hfD, hsD⟩ := hempty hD
    obtain ⟨hfE, hsE⟩ := hempty hE
    exact hinj (hDF.eq_of_isRecut hEF hfD hsD hfE hsE)
  · obtain ⟨hfD, hsD⟩ := hempty hD
    exact injOn_toRectangleDecomposition_crossingChangeHexagonCompositeDecompositions hX x z
      (hcounted hF) (hcounted hF')
      (((rect D).existsUnique_isRecut
        (GridRectangleDecomposition.hasOneCommonSide_of_isRecut hDF) hfD hsD).unique hDF hDF')

/-! ### Initial--initial pentagon pairs and partners -/

/-- The initial--initial pentagon pairs in the round trip through the exchanged diagram:
an initial-side pentagon turning in row `C.turnRow` followed by an initial-side pentagon
turning in row `t`. -/
noncomputable def crossingChangeInitialPairs (x z : GridState n) :
    Finset (GridTwoStepDecomposition (GridInitialPentagonBetween a C.turnRow)
      (GridInitialPentagonBetween a t) x z) :=
  GridTwoStepDecomposition.decompositionsOf (G.initialPentagons C)
    ((G.swapColumns a b).initialPentagons (C.withTurnRow t)) x z

/-- An initial--initial pair is counted exactly when each of its pentagons is counted. -/
@[simp]
theorem mem_crossingChangeInitialPairs {x z : GridState n}
    (D : GridTwoStepDecomposition (GridInitialPentagonBetween a C.turnRow)
      (GridInitialPentagonBetween a t) x z) :
    D ∈ G.crossingChangeInitialPairs C t x z ↔
      D.first ∈ G.initialPentagons C x D.middle ∧
        D.second ∈ (G.swapColumns a b).initialPentagons (C.withTurnRow t) D.middle z := by
  rw [crossingChangeInitialPairs, GridTwoStepDecomposition.mem_decompositionsOf]

/-- The exact recut image of initial--initial pairs among the unpaired crossing-change
composites. -/
noncomputable def crossingChangeInitialPartners (x z : GridState n) :
    Finset (GridHexagonCompositeDecomposition a C.turnRow t x z) := by
  classical
  exact (G.crossingChangeUnpairedHexagonComposites C t x z).filter fun F =>
    ∃ D ∈ G.crossingChangeInitialPairs C t x z,
      GridRectangleDecomposition.IsRecut
        (⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩ :
          GridRectangleDecomposition x z) F.toRectangleDecomposition

/-- Initial--initial partners are exactly the unpaired composites recutting a counted
initial--initial pentagon pair. -/
@[simp]
theorem mem_crossingChangeInitialPartners {x z : GridState n}
    (F : GridHexagonCompositeDecomposition a C.turnRow t x z) :
    F ∈ G.crossingChangeInitialPartners C t x z ↔
      F ∈ G.crossingChangeUnpairedHexagonComposites C t x z ∧
        ∃ D ∈ G.crossingChangeInitialPairs C t x z,
          GridRectangleDecomposition.IsRecut
            (⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩ :
              GridRectangleDecomposition x z) F.toRectangleDecomposition := by
  classical
  simp only [crossingChangeInitialPartners, Finset.mem_filter]

/-- Every initial--initial partner is an unpaired crossing-change composite. -/
theorem crossingChangeInitialPartners_subset (x z : GridState n) :
    G.crossingChangeInitialPartners C t x z ⊆
      G.crossingChangeUnpairedHexagonComposites C t x z :=
  fun F hF => ((G.mem_crossingChangeInitialPartners C t F).mp hF).1

/-- Off the diagonal (`z ≠ x`), with no `X`-marking in the crossing-change annulus, the
initial--initial terms of the round-trip coefficient sum have the same total weight as their
unpaired hexagon-composite recut partners over every commutative semiring. -/
theorem sum_rename_initialPentagonCoefficient_mul_initialPentagon_eq_partners
    (R : Type*) [CommSemiring R]
    (hX : Disjoint (crossingChangeAnnulusSquares C t) G.XSet)
    {x z : GridState n} (hzx : z ≠ x) :
    (∑ y : GridState n,
      MvPolynomial.rename (Equiv.swap a b) (G.initialPentagonCoefficient R C x y) *
        (G.swapColumns a b).initialPentagonCoefficient R (C.withTurnRow t) y z) =
      ∑ F ∈ G.crossingChangeInitialPartners C t x z,
        G.crossingChangeHexagonCompositeWeight C t R F := by
  classical
  let rect (D : GridTwoStepDecomposition (GridInitialPentagonBetween a C.turnRow)
      (GridInitialPentagonBetween a t) x z) : GridRectangleDecomposition x z :=
    ⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩
  have hinj : Function.Injective rect := by
    intro D E h
    exact GridTwoStepDecomposition.ext_of_middle_eq
      (congrArg (fun F : GridRectangleDecomposition x z => F.middle) h)
  have hcounted {F} (hF : F ∈ G.crossingChangeInitialPartners C t x z) :=
    ((G.mem_crossingChangeUnpairedHexagonComposites C t F).mp
      (G.crossingChangeInitialPartners_subset C t x z hF)).1
  have hempty {D} (hD : D ∈ G.crossingChangeInitialPairs C t x z) :
      (rect D).first.IsEmpty ∧ (rect D).second.IsEmpty := by
    obtain ⟨hP, hQ⟩ := (G.mem_crossingChangeInitialPairs C t D).mp hD
    exact ⟨((G.mem_initialPentagons D.first).mp hP).1,
      (((G.swapColumns a b).mem_initialPentagons (C := C.withTurnRow t) D.second).mp hQ).1⟩
  simp_rw [G.initialPentagonCoefficient_def R C,
    (G.swapColumns a b).initialPentagonCoefficient_def R (C.withTurnRow t),
    map_sum, Finset.sum_mul_sum]
  rw [← GridTwoStepDecomposition.sum_decompositionsOf]
  refine Finset.sum_bij_of_rel (fun D F => (rect D).IsRecut F.toRectangleDecomposition)
    (fun D hD => ?_) (fun D hD E hE F _ hDF hEF => ?_)
    (fun D hD F hF F' hF' hDF hDF' => ?_)
    (fun F hF => ((G.mem_crossingChangeInitialPartners C t F).mp hF).2)
  · obtain ⟨hP, hQ⟩ := (G.mem_crossingChangeInitialPairs C t D).mp hD
    obtain ⟨⟨F, ⟨hF, hrecut⟩, -⟩, hw⟩ :=
      existsUnique_crossingChangeUnpairedHexagonComposite_of_initialPentagonPair
        R hX D.first D.second hP hQ hzx
    exact ⟨F, (G.mem_crossingChangeInitialPartners C t F).mpr ⟨hF, D, hD, hrecut⟩,
      hrecut, (hw F hF hrecut).symm⟩
  · obtain ⟨hfD, hsD⟩ := hempty hD
    obtain ⟨hfE, hsE⟩ := hempty hE
    exact hinj (hDF.eq_of_isRecut hEF hfD hsD hfE hsE)
  · obtain ⟨hfD, hsD⟩ := hempty hD
    exact injOn_toRectangleDecomposition_crossingChangeHexagonCompositeDecompositions hX x z
      (hcounted hF) (hcounted hF')
      (((rect D).existsUnique_isRecut
        (GridRectangleDecomposition.hasOneCommonSide_of_isRecut hDF) hfD hsD).unique hDF hDF')

/-! ### Pairwise disjointness and exhaustion of the four partner families -/

/-- A terminal--initial partner has the replaced grid line `b` as the terminal side of its first
rectangle and the initial side of its second rectangle, so `b` is a common side column. -/
private theorem finRotate_mem_commonSideColumns_of_mem_terminalInitialPartners {x z : GridState n}
    {F : GridHexagonCompositeDecomposition a C.turnRow t x z}
    (hF : F ∈ G.crossingChangeTerminalInitialPartners C t x z) :
    b ∈ F.toRectangleDecomposition.commonSideColumns := by
  obtain ⟨-, D, -, hDF⟩ := (G.mem_crossingChangeTerminalInitialPartners C t F).mp hF
  rw [← hDF]
  simp [GridRectangleDecomposition.mem_commonSideColumns, GridRectangleBetween.mem_sideColumns,
    D.first.right_eq, D.second.left_eq]

/-- An initial--terminal partner has the replaced grid line `b` as the initial side of its first
rectangle and the terminal side of its second rectangle, so `b` is a common side column. -/
private theorem finRotate_mem_commonSideColumns_of_mem_initialTerminalPartners {x z : GridState n}
    {F : GridHexagonCompositeDecomposition a C.turnRow t x z}
    (hF : F ∈ G.crossingChangeInitialTerminalPartners C t x z) :
    b ∈ F.toRectangleDecomposition.commonSideColumns := by
  obtain ⟨-, D, -, hDF⟩ := (G.mem_crossingChangeInitialTerminalPartners C t F).mp hF
  rw [← hDF]
  simp [GridRectangleDecomposition.mem_commonSideColumns, GridRectangleBetween.mem_sideColumns,
    D.first.left_eq, D.second.right_eq]

/-- A terminal--terminal partner is a recut of a pair sharing terminal side `b`, so `b` is not a
common side column of the partner. -/
private theorem finRotate_notMem_commonSideColumns_of_mem_terminalPartners {x z : GridState n}
    {F : GridHexagonCompositeDecomposition a C.turnRow t x z}
    (hF : F ∈ G.crossingChangeTerminalPartners C t x z) :
    b ∉ F.toRectangleDecomposition.commonSideColumns := by
  obtain ⟨-, D, -, hrecut⟩ := (G.mem_crossingChangeTerminalPartners C t F).mp hF
  have hcommon := hrecut.isRecutOfRightEqRight (D.first.right_eq.trans D.second.right_eq.symm)
  simpa only [D.first.right_eq] using hcommon.first_right_notMem_commonSideColumns

/-- An initial--initial partner is a recut of a pair sharing initial side `b`, so `b` is not a
common side column of the partner. -/
private theorem finRotate_notMem_commonSideColumns_of_mem_initialPartners {x z : GridState n}
    {F : GridHexagonCompositeDecomposition a C.turnRow t x z}
    (hF : F ∈ G.crossingChangeInitialPartners C t x z) :
    b ∉ F.toRectangleDecomposition.commonSideColumns := by
  obtain ⟨-, D, -, hrecut⟩ := (G.mem_crossingChangeInitialPartners C t F).mp hF
  have hcommon := hrecut.isRecutOfLeftEqLeft (D.first.left_eq.trans D.second.left_eq.symm)
  simpa only [D.first.left_eq] using hcommon.first_left_notMem_commonSideColumns

/-- Terminal--initial and initial--terminal partners are disjoint: the replaced grid line `b`
cannot be both the left and the right side of the first rectangle. -/
theorem disjoint_crossingChangeTerminalInitialPartners_initialTerminalPartners
    {x z : GridState n} :
    Disjoint (G.crossingChangeTerminalInitialPartners C t x z)
      (G.crossingChangeInitialTerminalPartners C t x z) := by
  rw [Finset.disjoint_left]
  intro F hTI hIT
  obtain ⟨-, D, -, hDF⟩ := (G.mem_crossingChangeTerminalInitialPartners C t F).mp hTI
  obtain ⟨-, E, -, hEF⟩ := (G.mem_crossingChangeInitialTerminalPartners C t F).mp hIT
  have hright : F.toRectangleDecomposition.first.right = b := by
    rw [← hDF]
    exact D.first.right_eq
  have hleft : F.toRectangleDecomposition.first.left = b := by
    rw [← hEF]
    exact E.first.left_eq
  exact F.toRectangleDecomposition.first.left_ne_right (hleft.trans hright.symm)

/-- Terminal--terminal and terminal--initial partners are disjoint: `b` is a common side of every
terminal--initial partner but of no terminal--terminal partner. -/
theorem disjoint_crossingChangeTerminalPartners_terminalInitialPartners {x z : GridState n} :
    Disjoint (G.crossingChangeTerminalPartners C t x z)
      (G.crossingChangeTerminalInitialPartners C t x z) :=
  Finset.disjoint_left.mpr fun _ hTT hTI =>
    G.finRotate_notMem_commonSideColumns_of_mem_terminalPartners C t hTT
      (G.finRotate_mem_commonSideColumns_of_mem_terminalInitialPartners C t hTI)

/-- Terminal--terminal and initial--terminal partners are disjoint. -/
theorem disjoint_crossingChangeTerminalPartners_initialTerminalPartners {x z : GridState n} :
    Disjoint (G.crossingChangeTerminalPartners C t x z)
      (G.crossingChangeInitialTerminalPartners C t x z) :=
  Finset.disjoint_left.mpr fun _ hTT hIT =>
    G.finRotate_notMem_commonSideColumns_of_mem_terminalPartners C t hTT
      (G.finRotate_mem_commonSideColumns_of_mem_initialTerminalPartners C t hIT)

/-- Initial--initial and terminal--initial partners are disjoint. -/
theorem disjoint_crossingChangeInitialPartners_terminalInitialPartners {x z : GridState n} :
    Disjoint (G.crossingChangeInitialPartners C t x z)
      (G.crossingChangeTerminalInitialPartners C t x z) :=
  Finset.disjoint_left.mpr fun _ hII hTI =>
    G.finRotate_notMem_commonSideColumns_of_mem_initialPartners C t hII
      (G.finRotate_mem_commonSideColumns_of_mem_terminalInitialPartners C t hTI)

/-- Initial--initial and initial--terminal partners are disjoint. -/
theorem disjoint_crossingChangeInitialPartners_initialTerminalPartners {x z : GridState n} :
    Disjoint (G.crossingChangeInitialPartners C t x z)
      (G.crossingChangeInitialTerminalPartners C t x z) :=
  Finset.disjoint_left.mpr fun _ hII hIT =>
    G.finRotate_notMem_commonSideColumns_of_mem_initialPartners C t hII
      (G.finRotate_mem_commonSideColumns_of_mem_initialTerminalPartners C t hIT)

/-- Terminal--terminal and initial--initial partners are disjoint: recutting an empty
decomposition is invertible, so a common recut would force the first rectangle to have both sides
equal to `b`. -/
theorem disjoint_crossingChangeTerminalPartners_initialPartners {x z : GridState n} :
    Disjoint (G.crossingChangeTerminalPartners C t x z)
      (G.crossingChangeInitialPartners C t x z) := by
  rw [Finset.disjoint_left]
  intro F hTT hII
  obtain ⟨-, D, hD, hDrec⟩ := (G.mem_crossingChangeTerminalPartners C t F).mp hTT
  obtain ⟨-, E, hE, hErec⟩ := (G.mem_crossingChangeInitialPartners C t F).mp hII
  obtain ⟨hDP, hDQ⟩ := (G.mem_crossingChangeTerminalPairs C t D).mp hD
  obtain ⟨hEP, hEQ⟩ := (G.mem_crossingChangeInitialPairs C t E).mp hE
  have heq : (⟨D.middle, D.first.toGridRectangleBetween, D.second.toGridRectangleBetween⟩ :
      GridRectangleDecomposition x z) =
      ⟨E.middle, E.first.toGridRectangleBetween, E.second.toGridRectangleBetween⟩ :=
    hDrec.eq_of_isRecut hErec
      ((G.mem_pentagons D.first).mp hDP).1
      (((G.swapColumns a b).mem_pentagons (C := C.withTurnRow t) D.second).mp hDQ).1
      ((G.mem_initialPentagons E.first).mp hEP).1
      (((G.swapColumns a b).mem_initialPentagons (C := C.withTurnRow t) E.second).mp hEQ).1
  have hleft : D.first.toGridRectangleBetween.left = b := by
    have h1 := congrArg (fun R : GridRectangleDecomposition x z => R.first.left) heq
    exact h1.trans E.first.left_eq
  exact D.first.toGridRectangleBetween.left_ne_right (hleft.trans D.first.right_eq.symm)

/-- Off the diagonal (`z ≠ x`), with no `X`-marking in the crossing-change annulus, the four
partner families partition `G.crossingChangeUnpairedHexagonComposites C t x z`. -/
theorem crossingChangeUnpairedHexagonComposites_eq_union_partners
    (hX : Disjoint (crossingChangeAnnulusSquares C t) G.XSet)
    {x z : GridState n} [DecidableEq (GridHexagonCompositeDecomposition a C.turnRow t x z)]
    (hzx : z ≠ x) :
    G.crossingChangeUnpairedHexagonComposites C t x z =
      ((G.crossingChangeTerminalPartners C t x z ∪
          G.crossingChangeTerminalInitialPartners C t x z) ∪
        G.crossingChangeInitialTerminalPartners C t x z) ∪
      G.crossingChangeInitialPartners C t x z := by
  ext F
  constructor
  · intro hF
    obtain ⟨⟨m, P, Q⟩, hD, hcase⟩ :=
      exists_pentagonPair_of_mem_crossingChangeUnpairedHexagonComposites hX hzx hF
    obtain ⟨hP, hQ⟩ := (G.mem_pentagonPairDecompositions C (C.withTurnRow t) ⟨m, P, Q⟩).mp hD
    cases P with
    | inl P =>
      cases Q with
      | inl Q =>
        simp only [GridPentagonPairDecomposition.toRectangleDecomposition,
          GridCommutationPentagonBetween.toGridRectangleBetween_inl, Sum.isLeft_inl,
          ne_eq, not_true_eq_false, false_and, or_false, true_and] at hcase
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
        exact (G.mem_crossingChangeTerminalPartners C t F).mpr
          ⟨hF, ⟨m, P, Q⟩, (G.mem_crossingChangeTerminalPairs C t _).mpr
            ⟨(G.inl_mem_commutationPentagons C P).mp hP,
              ((G.swapColumns a b).inl_mem_commutationPentagons (C.withTurnRow t) Q).mp hQ⟩, hcase⟩
      | inr Q =>
        simp only [GridPentagonPairDecomposition.toRectangleDecomposition,
          GridCommutationPentagonBetween.toGridRectangleBetween_inl,
          GridCommutationPentagonBetween.toGridRectangleBetween_inr, Sum.isLeft_inl,
          Sum.isLeft_inr, Bool.true_eq_false, false_and, ne_eq, not_false_eq_true, true_and,
          false_or] at hcase
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        exact (G.mem_crossingChangeTerminalInitialPartners C t F).mpr
          ⟨hF, ⟨m, P, Q⟩, (G.mem_crossingChangeTerminalInitialPairs C t _).mpr
            ⟨(G.inl_mem_commutationPentagons C P).mp hP,
              ((G.swapColumns a b).inr_mem_commutationPentagons (C.withTurnRow t) Q).mp hQ⟩, hcase⟩
    | inr P =>
      cases Q with
      | inl Q =>
        simp only [GridPentagonPairDecomposition.toRectangleDecomposition,
          GridCommutationPentagonBetween.toGridRectangleBetween_inl,
          GridCommutationPentagonBetween.toGridRectangleBetween_inr, Sum.isLeft_inl,
          Sum.isLeft_inr, Bool.false_eq_true, false_and, ne_eq, not_false_eq_true, true_and,
          false_or] at hcase
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact (G.mem_crossingChangeInitialTerminalPartners C t F).mpr
          ⟨hF, ⟨m, P, Q⟩, (G.mem_crossingChangeInitialTerminalPairs C t _).mpr
            ⟨(G.inr_mem_commutationPentagons C P).mp hP,
              ((G.swapColumns a b).inl_mem_commutationPentagons (C.withTurnRow t) Q).mp hQ⟩, hcase⟩
      | inr Q =>
        simp only [GridPentagonPairDecomposition.toRectangleDecomposition,
          GridCommutationPentagonBetween.toGridRectangleBetween_inr, Sum.isLeft_inr,
          ne_eq, not_true_eq_false, false_and, or_false, true_and] at hcase
        refine Finset.mem_union_right _ ?_
        exact (G.mem_crossingChangeInitialPartners C t F).mpr
          ⟨hF, ⟨m, P, Q⟩, (G.mem_crossingChangeInitialPairs C t _).mpr
            ⟨(G.inr_mem_commutationPentagons C P).mp hP,
              ((G.swapColumns a b).inr_mem_commutationPentagons (C.withTurnRow t) Q).mp hQ⟩, hcase⟩
  · intro hF
    rcases Finset.mem_union.mp hF with hF | hII
    · rcases Finset.mem_union.mp hF with hF | hIT
      · rcases Finset.mem_union.mp hF with hTT | hTI
        · exact G.crossingChangeTerminalPartners_subset C t x z hTT
        · exact G.crossingChangeTerminalInitialPartners_subset C t x z hTI
      · exact G.crossingChangeInitialTerminalPartners_subset C t x z hIT
    · exact G.crossingChangeInitialPartners_subset C t x z hII

/-! ### Off-diagonal coefficient identity and the crossing-change homotopy equations -/

/-- Off the diagonal (`x ≠ z`), for distinct turn rows and with no `X`-marking in the
crossing-change annulus, the unpaired crossing-change hexagon composites have the exact total
weight of the round-trip pentagon coefficient products over every commutative semiring. -/
theorem sum_crossingChangeHexagonCompositeWeight_unpaired_eq_sum_pentagon
    (R : Type*) [CommSemiring R] (hst : C.turnRow ≠ t)
    (hX : Disjoint (crossingChangeAnnulusSquares C t) G.XSet)
    {x z : GridState n} (hxz : x ≠ z) :
    ∑ D ∈ G.crossingChangeUnpairedHexagonComposites C t x z,
        G.crossingChangeHexagonCompositeWeight C t R D =
      ∑ y : GridState n,
        MvPolynomial.rename (Equiv.swap a b) (G.commutationPentagonCoefficient R C x y) *
          (G.swapColumns a b).commutationPentagonCoefficient R (C.withTurnRow t) y z := by
  classical
  have hzx : z ≠ x := hxz.symm
  have hTT_TI := G.disjoint_crossingChangeTerminalPartners_terminalInitialPartners C t (x := x)
    (z := z)
  have hTT_IT := G.disjoint_crossingChangeTerminalPartners_initialTerminalPartners C t (x := x)
    (z := z)
  have hTT_II := G.disjoint_crossingChangeTerminalPartners_initialPartners C t (x := x) (z := z)
  have hTI_IT := G.disjoint_crossingChangeTerminalInitialPartners_initialTerminalPartners C t
    (x := x) (z := z)
  have hII_TI := G.disjoint_crossingChangeInitialPartners_terminalInitialPartners C t (x := x)
    (z := z)
  have hII_IT := G.disjoint_crossingChangeInitialPartners_initialTerminalPartners C t (x := x)
    (z := z)
  rw [G.crossingChangeUnpairedHexagonComposites_eq_union_partners C t hX hzx,
    Finset.sum_union ((Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hTT_II, hII_TI.symm⟩, hII_IT.symm⟩)),
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hTT_IT, hTI_IT⟩),
    Finset.sum_union hTT_TI,
    ← G.sum_rename_pentagonCoefficient_mul_pentagonCoefficient_eq_partners C t R hX hzx,
    ← G.sum_rename_pentagonCoefficient_mul_eq_sum_crossingChangeTerminalInitialPartners C t R hst
      hX hzx,
    ← G.sum_rename_initialPentagonCoefficient_mul_pentagonCoefficient_eq_partners C t R hst
      hX hzx,
    ← G.sum_rename_initialPentagonCoefficient_mul_initialPentagon_eq_partners C t R hX hzx]
  simp_rw [commutationPentagonCoefficient_def, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  ac_rfl

/-- **General crossing-change chain homotopy equation.** If the turn rows `C.turnRow` and `t`
differ and the annulus squares carry no `X`-marking, then over any commutative semiring `R` of
characteristic two, `∂ ∘ H + H ∘ ∂ = w + Ψ ∘ Φ` on every chain `c`, where `w` is the annulus
weight `G.crossingChangeAnnulusWeight R C t`. -/
theorem unblockedDifferential_crossingChangeHomotopy_add_eq_crossing_change_homotopy
    (R : Type*) [CommSemiring R] [CharP R 2] (hst : C.turnRow ≠ t)
    (hX : Disjoint (crossingChangeAnnulusSquares C t) G.XSet) (c : GridChainMinus R n) :
    G.unblockedDifferential R (G.crossingChangeHomotopy R C t c) +
        G.crossingChangeHomotopy R C t (G.unblockedDifferential R c) =
      G.crossingChangeAnnulusWeight R C t • c +
        (G.swapColumns a b).commutationMap R (C.withTurnRow t) (G.commutationMap R C c) :=
  (G.unblockedDifferential_crossingChangeHomotopy_add_eq_iff_unpaired (C := C) (t := t) R hst
    hX).mpr (fun _ _ hxz =>
      G.sum_crossingChangeHexagonCompositeWeight_unpaired_eq_sum_pentagon
        C t R hst hX hxz) c

/-- **Crossing-change chain homotopy equation (`O_b, O_a, X_b, X_a` ordering).** If cyclically
adjacent columns `a` and `b = finRotate n a` interleave with `G.O a ∈ G.columnArc b` and `C` turns
in row `G.O a`, then over any commutative semiring `R` of characteristic two,
`∂ ∘ H + H ∘ ∂ = V_b + Ψ ∘ Φ` with `H = G.crossingChangeHomotopy R C (G.X b)`. -/
theorem unblockedDifferential_crossingChangeHomotopy_add_eq_of_mem_columnArc_crossin
    (R : Type*) [CommSemiring R] [CharP R 2]
    (h : G.ColumnsInterleaving a b) (hO : G.O a ∈ G.columnArc b) (hs : C.turnRow = G.O a)
    (c : GridChainMinus R n) :
    G.unblockedDifferential R (G.crossingChangeHomotopy R C (G.X b) c) +
        G.crossingChangeHomotopy R C (G.X b) (G.unblockedDifferential R c) =
      (MvPolynomial.X b : MvPolynomial (Fin n) R) • c +
        (G.swapColumns a b).commutationMap R (C.withTurnRow (G.X b)) (G.commutationMap R C c) := by
  have hst : C.turnRow ≠ G.X b := by
    rw [hs]
    exact ((columnsInterleaving_iff_not_columnsNoninterleaving G a b).mp h).2.1
  have hX := disjoint_crossingChangeAnnulusSquares_XSet_of_mem_columnArc (C := C) (t := G.X b)
    h hO hs rfl
  exact (G.unblockedDifferential_crossingChangeHomotopy_add_eq_iff_unpaired_of_mem_columnArc
    (C := C) (t := G.X b) R h hO hs rfl).mpr (fun _ _ hxz =>
      G.sum_crossingChangeHexagonCompositeWeight_unpaired_eq_sum_pentagon
        C (G.X b) R hst hX hxz) c

/-- **Crossing-change chain homotopy equation (`O_b, X_a, X_b, O_a` ordering).** If cyclically
adjacent columns `a` and `b = finRotate n a` interleave with `G.O a ∉ G.columnArc b` and `C` turns
in row `G.X a`, then over any commutative semiring `R` of characteristic two,
`∂ ∘ H + H ∘ ∂ = V_a + Ψ ∘ Φ` with `H = G.crossingChangeHomotopy R C (G.O b)`. -/
theorem unblockedDifferential_crossingChangeHomotopy_add_eq_of_notMem_columnArc_cros
    (R : Type*) [CommSemiring R] [CharP R 2]
    (h : G.ColumnsInterleaving a b) (hO : G.O a ∉ G.columnArc b) (hs : C.turnRow = G.X a)
    (c : GridChainMinus R n) :
    G.unblockedDifferential R (G.crossingChangeHomotopy R C (G.O b) c) +
        G.crossingChangeHomotopy R C (G.O b) (G.unblockedDifferential R c) =
      (MvPolynomial.X a : MvPolynomial (Fin n) R) • c +
        (G.swapColumns a b).commutationMap R (C.withTurnRow (G.O b)) (G.commutationMap R C c) := by
  have hst : C.turnRow ≠ G.O b := by
    rw [hs]
    exact ((columnsInterleaving_iff_not_columnsNoninterleaving G a b).mp h).2.2
  have hX := disjoint_crossingChangeAnnulusSquares_XSet_of_notMem_columnArc (C := C) (t := G.O b)
    h hO hs rfl
  exact (G.unblockedDifferential_crossingChangeHomotopy_add_eq_iff_unpaired_of_notMem_columnArc
    (C := C) (t := G.O b) R h hO hs rfl).mpr (fun _ _ hxz =>
      G.sum_crossingChangeHexagonCompositeWeight_unpaired_eq_sum_pentagon
        C (G.O b) R hst hX hxz) c

end

/-- **Crossing-change chain homotopy theorem** (Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots
and Links*, 2015, Proposition 6.1.1 / Section 6.1; Sarkar 2011): for a grid diagram `G` with
cyclically adjacent interleaving columns `a = C.column` and `b = finRotate n a` oriented so that
`G.O a ∈ G.columnArc b`, let `Φ` be the commutation map turning in row `G.O a` and `Ψ` the return
commutation map of `G' = G.swapColumns a b` turning in row `G.X b`. Over any commutative semiring
`K` of characteristic two, there exist `MvPolynomial (Fin n) K`-linear chain homotopies `H` and
`H'` such that `∂H + H∂ = V_b + ΨΦ` and `∂'H' + H'∂' = V_a + ΦΨ`. -/
theorem crossingChange_homotopy {n : ℕ} (G : GridDiagram n) (K : Type*) [CommSemiring K]
    [CharP K 2] (C : ColumnTurn n)
    (h : G.ColumnsInterleaving C.column (finRotate n C.column))
    (hO : G.O C.column ∈ G.columnArc (finRotate n C.column))
    (hs : C.turnRow = G.O C.column) :
    (∃ H : GridChainMinus K n →ₗ[MvPolynomial (Fin n) K] GridChainMinus K n,
      ∀ c, G.unblockedDifferential K (H c) + H (G.unblockedDifferential K c) =
        (MvPolynomial.X (finRotate n C.column) : MvPolynomial (Fin n) K) • c +
          (G.swapColumns C.column (finRotate n C.column)).commutationMap K
            (C.withTurnRow (G.X (finRotate n C.column))) (G.commutationMap K C c)) ∧
    (∃ H' : GridChainMinus K n →ₗ[MvPolynomial (Fin n) K] GridChainMinus K n,
      ∀ c, (G.swapColumns C.column (finRotate n C.column)).unblockedDifferential K (H' c) +
        H' ((G.swapColumns C.column (finRotate n C.column)).unblockedDifferential K c) =
        (MvPolynomial.X C.column : MvPolynomial (Fin n) K) • c +
          ((G.swapColumns C.column (finRotate n C.column)).swapColumns C.column
              (finRotate n C.column)).commutationMap K
            ((C.withTurnRow (G.X (finRotate n C.column))).withTurnRow (G.O C.column))
            ((G.swapColumns C.column (finRotate n C.column)).commutationMap K
              (C.withTurnRow (G.X (finRotate n C.column))) c)) := by
  let a := C.column
  let b := finRotate n C.column
  refine ⟨⟨G.crossingChangeHomotopy K C (G.X b), fun c =>
    G.unblockedDifferential_crossingChangeHomotopy_add_eq_of_mem_columnArc_crossin C K h hO hs c⟩,
      ?_⟩
  let G' := G.swapColumns a b
  let C' := C.withTurnRow (G.X b)
  have h' : G'.ColumnsInterleaving C'.column (finRotate n C'.column) :=
    (columnsInterleaving_swapColumns G a b).mpr h.symm
  have hO' : G'.O C'.column ∉ G'.columnArc (finRotate n C'.column) :=
    fun hmem => h.O_swapColumns_mem_columnArc_iff.mp hmem hO
  have hs' : C'.turnRow = G'.X C'.column := by
    simp [C', G', a, b, swapColumns_X, GridState.swapColumns_apply]
  have hOb' : G'.O (finRotate n C'.column) = G.O a := by
    simp [C', G', a, b, swapColumns_O, GridState.swapColumns_apply]
  refine ⟨G'.crossingChangeHomotopy K C' (G.O a), fun c => ?_⟩
  have h0 := G'.unblockedDifferential_crossingChangeHomotopy_add_eq_of_notMem_columnArc_cros C' K h'
    hO' hs' c
  rw [hOb'] at h0
  exact h0

end TauCeti.GridDiagram
