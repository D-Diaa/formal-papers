module

public import PaperLib.KnotTheory.Grid.Bennequin

import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.ModEq
import TauCeti.KnotTheory.Grid.Diagram.Components
import TauCeti.KnotTheory.Grid.Grading.Parity
import TauCeti.KnotTheory.Grid.TorusLink.Basic

/-!
# Legendrian Parity on Canonical Grid Diagrams

Extends `PaperLib.KnotTheory.Grid.Bennequin` with the closed cusp-balance formula
`G.rotationNumber = |NE_O(G)| - |SW_O(G)|` and Legendrian parity congruences
`tb(G) + rot(G) ≡ |π₀(G)| (mod 2)` (and `tb(G) + rot(G) ≡ 1 (mod 2)` for grid knots) on
canonical `TauCeti.GridDiagram` fronts under standard Lean axioms.

## Main results

- `PaperLib.KnotTheory.ConcordanceUnknotLegend` (extension):
  `gridDiagram_rotationNumber_eq_neOCorners_sub_swOCorners` gives the explicit cusp-balance formula
  for `TauCeti.GridDiagram.rotationNumber`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.gridDiagram_tb_add_rot_modEq_componentCount` and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.gridDiagram_tb_add_rot_modEq_one_of_knot`:
  Legendrian parity on grid fronts and knots.

## References

- P. S. Ozsváth, A. I. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, 2015, Chapter 12.
- L. Ng and D. Thurston, *Grid invariants and Legendrian knots*, in *Proceedings of Gökova
  Geometry-Topology Conference 2008*, International Press, 2009, 120–136.
-/

public section

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

/-- Closed cusp-balance formula for the canonical integral rotation number `G.rotationNumber`. -/
theorem gridDiagram_rotationNumber_eq_neOCorners_sub_swOCorners {n : ℕ}
    (G : TauCeti.GridDiagram n) :
    G.rotationNumber = (G.neOCorners.card : ℤ) - G.swOCorners.card := by
  have hbal := G.card_neOCorners_add_card_neXCorners
  have htwo := G.two_mul_rotationNumber
  rw [G.doubleRotationNumber_def] at htwo
  omega

/-- **Legendrian parity theorem on grid fronts**: for every grid diagram `G` of size `n`,
`tb(G) + rot(G) ≡ |π₀(G)| (mod 2)`. -/
theorem gridDiagram_tb_add_rot_modEq_componentCount {n : ℕ} (G : TauCeti.GridDiagram n) :
    G.thurstonBennequin + G.rotationNumber ≡ (G.componentCount : ℤ) [ZMOD 2] := by
  have h1 := G.negOnePow_alexanderTwoℤ G.xPlus
  rw [G.alexanderTwoℤ_xPlus_eq_thurstonBennequin_add_rotationNumber] at h1
  have hne : (1 : ℤˣ) ≠ (-1 : ℤˣ) := by decide
  rcases Int.even_or_odd (G.thurstonBennequin + G.rotationNumber + 1) with he1 | ho1 <;>
    rcases Int.even_or_odd ((G.componentCount : ℤ) + 1) with he2 | ho2
  · rw [Int.negOnePow_even _ he1, Int.negOnePow_even _ he2] at h1
    rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩; rw [Int.ModEq]; omega
  · rw [Int.negOnePow_even _ he1, Int.negOnePow_odd _ ho2] at h1; exact absurd h1 hne
  · rw [Int.negOnePow_odd _ ho1, Int.negOnePow_even _ he2] at h1; exact absurd h1.symm hne
  · rw [Int.negOnePow_odd _ ho1, Int.negOnePow_odd _ ho2] at h1
    rcases ho1 with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩; rw [Int.ModEq]; omega

/-- **Legendrian knot parity**: every single-component Legendrian grid front satisfies
`tb(G) + rot(G) ≡ 1 (mod 2)`. -/
theorem gridDiagram_tb_add_rot_modEq_one_of_knot {n : ℕ} {G : TauCeti.GridDiagram n}
    (hG : G.IsKnot) : G.thurstonBennequin + G.rotationNumber ≡ 1 [ZMOD 2] := by
  simpa [G.isKnot_def.mp hG] using gridDiagram_tb_add_rot_modEq_componentCount G

-- Non-degenerate witness on the trefoil grid `torusLink 1 2`.
example : (TauCeti.GridDiagram.torusLink 1 2).thurstonBennequin +
    (TauCeti.GridDiagram.torusLink 1 2).rotationNumber ≡ 1 [ZMOD 2] :=
  gridDiagram_tb_add_rot_modEq_one_of_knot TauCeti.GridDiagram.isKnot_torusLink_one_two

-- Non-degenerate witness on the unknot grid `unknot 0`.
example : (TauCeti.GridDiagram.unknot 0).thurstonBennequin +
    (TauCeti.GridDiagram.unknot 0).rotationNumber ≡ 1 [ZMOD 2] := by
  simpa [TauCeti.GridDiagram.thurstonBennequin_unknot_zero,
    TauCeti.GridDiagram.rotationNumber_unknot_zero] using
    gridDiagram_tb_add_rot_modEq_one_of_knot (TauCeti.GridDiagram.isKnot_unknot 0)

end PaperLib.KnotTheory.ConcordanceUnknotLegend
