module

public import PaperLib.Computability.Complexity.PlanarGraph
public import PaperLib.Computability.Complexity.PlanarThreeColoring.Grid
public import PaperLib.Computability.Complexity.PlanarThreeColoring.Templates

/-!
# Garey–Johnson–Stockmeyer: Unconditional $\mathrm{NP}$-Completeness of Planar 3-Colorability

Combines unconditional $\mathrm{NP}$ membership of topological planarity recognition
(`Computability.planarFinGraphLanguage_inNP`), deterministic polynomial-time bounded-degree
recognition (`Computability.inP_maxDegLeFinGraphLanguage`), binary intersection closure of
`Computability.InNP` (`Computability.InNP.inter`), and the two-dimensional integer-grid Karp
reduction (`Computability.toPlanarMaxDegFourThreeColorable`) to establish unconditional standard
Lean axioms
$\mathrm{NP}$-completeness and $\mathrm{P} = \mathrm{NP}$ collapse criteria for both Planar Graph
3-Colorability of maximum degree at most $4$
(`Computability.planarMaxDegFourThreeColorableLanguage`) and general Planar Graph 3-Colorability
(`Computability.planarThreeColorableLanguage`).

## Main declarations

- **$\mathrm{NP}$ membership**:
  `Computability.planarThreeColorableLanguage_inNP`,
  `Computability.planarMaxDegFourThreeColorableLanguage_inNP`.
- **Unconditional $\mathrm{NP}$-completeness & $\mathrm{P} = \mathrm{NP}$ collapse**:
  `Computability.planarMaxDegFourThreeColorableLanguage_isNPComplete`,
  `Computability.planarThreeColorableLanguage_isNPComplete`,
  `Computability.inP_planarMaxDegFourThreeColorableLanguage_iff_eq`,
  `Computability.inP_planarThreeColorableLanguage_iff_eq`.
- **Concrete positive and negative reduction witnesses**:
  `Computability.toPlanarMaxDegFourThreeColorable_triangleFinGraph_mem`,
  `Computability.toPlanarMaxDegFourThreeColorable_k4FinGraph_not_mem`.
-/

@[expose] public section

namespace Computability

/-- Unconditional standard Lean axioms $\mathrm{NP}$ membership of Planar Graph 3-Colorability
(`planarThreeColorableLanguage`) under `SimpleGraph.encodeFinGraph`. -/
theorem planarThreeColorableLanguage_inNP :
    InNP SimpleGraph.encodeFinGraph planarThreeColorableLanguage := by
  have heq : planarThreeColorableLanguage = planarFinGraphLanguage ∩ threeColorableLanguage := by
    ext I; simp
  rw [heq]
  exact planarFinGraphLanguage_inNP.inter threeColorableLanguage_inNP

/-- Unconditional standard Lean axioms $\mathrm{NP}$ membership of Planar Maximum-Degree-$4$ Graph
3-Colorability (`planarMaxDegFourThreeColorableLanguage`) under `SimpleGraph.encodeFinGraph`. -/
theorem planarMaxDegFourThreeColorableLanguage_inNP :
    InNP SimpleGraph.encodeFinGraph planarMaxDegFourThreeColorableLanguage := by
  have heq : planarMaxDegFourThreeColorableLanguage =
      planarThreeColorableLanguage ∩ maxDegLeFinGraphLanguage 4 := by
    ext I
    simp only [Set.mem_inter_iff, mem_planarMaxDegFourThreeColorableLanguage_iff,
      mem_planarThreeColorableLanguage_iff, mem_maxDegLeFinGraphLanguage_iff]
    tauto
  rw [heq]
  exact planarThreeColorableLanguage_inNP.inter_inP (inP_maxDegLeFinGraphLanguage 4)

/-- **Garey--Johnson--Stockmeyer (1976)**: Planar Graph 3-Colorability of maximum degree at most $4$
(`planarMaxDegFourThreeColorableLanguage`) is unconditionally $\mathrm{NP}$-complete under
`SimpleGraph.encodeFinGraph`. -/
theorem planarMaxDegFourThreeColorableLanguage_isNPComplete :
    IsNPComplete SimpleGraph.encodeFinGraph planarMaxDegFourThreeColorableLanguage :=
  isNPComplete_iff.mpr
    ⟨planarMaxDegFourThreeColorableLanguage_inNP, planarMaxDegFourThreeColorableLanguage_isNPHard⟩

/-- **Garey--Johnson--Stockmeyer (1976)**: Planar Graph 3-Colorability
(`planarThreeColorableLanguage`) is unconditionally $\mathrm{NP}$-complete under
`SimpleGraph.encodeFinGraph`. -/
theorem planarThreeColorableLanguage_isNPComplete :
    IsNPComplete SimpleGraph.encodeFinGraph planarThreeColorableLanguage :=
  isNPComplete_iff.mpr
    ⟨planarThreeColorableLanguage_inNP, planarThreeColorableLanguage_isNPHard⟩

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for Planar Maximum-Degree-$4$ Graph
3-Colorability. -/
theorem inP_planarMaxDegFourThreeColorableLanguage_iff_eq :
    InP SimpleGraph.encodeFinGraph planarMaxDegFourThreeColorableLanguage ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  planarMaxDegFourThreeColorableLanguage_isNPComplete.inP_iff_eq

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for Planar Graph 3-Colorability. -/
theorem inP_planarThreeColorableLanguage_iff_eq :
    InP SimpleGraph.encodeFinGraph planarThreeColorableLanguage ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  planarThreeColorableLanguage_isNPComplete.inP_iff_eq

/-- Concrete positive reduction witness: applying `toPlanarMaxDegFourThreeColorable` to $K_3$
(`triangleFinGraph`) yields a member of `planarMaxDegFourThreeColorableLanguage`. -/
theorem toPlanarMaxDegFourThreeColorable_triangleFinGraph_mem :
    toPlanarMaxDegFourThreeColorable triangleFinGraph ∈ planarMaxDegFourThreeColorableLanguage :=
  (toPlanarMaxDegFourThreeColorable_mem_iff triangleFinGraph).mpr
    triangleFinGraph_mem_threeColorableLanguage

/-- Concrete negative reduction witness: applying `toPlanarMaxDegFourThreeColorable` to $K_4$
(`k4FinGraph`) yields an instance outside `planarMaxDegFourThreeColorableLanguage`. -/
theorem toPlanarMaxDegFourThreeColorable_k4FinGraph_not_mem :
    toPlanarMaxDegFourThreeColorable k4FinGraph ∉ planarMaxDegFourThreeColorableLanguage :=
  fun h ↦
    k4FinGraph_not_mem_threeColorableLanguage
      ((toPlanarMaxDegFourThreeColorable_mem_iff k4FinGraph).mp h)

end Computability
