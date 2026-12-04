module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.SurfaceMappingClass.PantsComplex
public import PaperLib.Topology.SurfaceMappingClass.WalkHomotopy

import PaperLib.AlgebraicTopology.Singular.SimplicialVolume

/-!
# Hatcher–Lochak–Schneps Pants 2-Complex Simple Connectivity Theorem

Establishes the five canonical $2$-cell families (`3S`, `3A`, `5A`, `6AS`, `DC`) of the
Hatcher–Thurston pants $2$-complex on a topological space, proves their homeomorphism and
mapping-class-group invariance together with the $S^2$ base case and non-compactness sharpness
counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), states the
Hatcher–Thurston / Hatcher–Lochak–Schneps simple connectivity theorem for closed orientable
topological surfaces as a literature `megatheorem`, and derives standard `@[megatheorem_corollary]`
consequences.

## Main definitions

- `PaperLib.TopologicalSpace.IsPants3SCell`, `PaperLib.TopologicalSpace.IsPants3ACell`,
  `PaperLib.TopologicalSpace.IsPants5ACell`, `PaperLib.TopologicalSpace.IsPants6ASCell`,
  `PaperLib.TopologicalSpace.IsPantsDCCell`: the five elementary $2$-cell boundary walk families
  (`3S`, `3A`, `5A`, `6AS`, `DC`) in `pantsGraph X`.
- `PaperLib.TopologicalSpace.IsHatcherPantsCell`: the union of the five elementary $2$-cell families
  on `pantsGraph X`.

## Main results

- `PaperLib.TopologicalSpace.isPants3SCell_iff`, `PaperLib.TopologicalSpace.isPants3ACell_iff`,
  `PaperLib.TopologicalSpace.isPants5ACell_iff`, `PaperLib.TopologicalSpace.isPants6ASCell_iff`,
  `PaperLib.TopologicalSpace.isPantsDCCell_iff`,
  `PaperLib.TopologicalSpace.isHatcherPantsCell_iff`: defining characterizations of the five cell
  families and `IsHatcherPantsCell`.
- `PaperLib.TopologicalSpace.isHatcherPantsCell_map_congrIso`,
  `PaperLib.TopologicalSpace.isHatcherPantsCell_map_congrIso_iff`,
  `PaperLib.TopologicalSpace.isHatcherPantsCell_map_smulIso`,
  `PaperLib.TopologicalSpace.isHatcherPantsCell_map_smulIso_iff`,
  `PaperLib.TopologicalSpace.isRelSimplyConnected_pantsGraph_of_homeomorph_iff`: homeomorphism and
  mapping-class-group invariance of `IsHatcherPantsCell` and of pants $2$-complex simple
  connectivity.
- `PaperLib.TopologicalSpace.isRelSimplyConnected_pantsGraph_sphere_two`,
  `PaperLib.TopologicalSpace.not_isRelSimplyConnected_pantsGraph_sigma_torus`: base case $g = 0$
  ($S^2$) and non-compactness sharpness counterexample ($\bigsqcup_{n \in \mathbb{N}} T^2$) under
  standard Lean axioms.
- `PaperLib.TopologicalSpace.hatcher_lochak_schneps_simplyConnected_pantsComplex`: Hatcher–Thurston
  / Hatcher–Lochak–Schneps simple connectivity of the pants $2$-complex (`megatheorem`).
- `PaperLib.TopologicalSpace.relHomotopic_nil_pantsGraph`,
  `PaperLib.TopologicalSpace.relHomotopic_pantsGraph_of_same_endpoints`,
  `PaperLib.TopologicalSpace.subsingleton_relHomotopyClass_pantsGraph`,
  `PaperLib.TopologicalSpace.nonempty_relHomotopyClass_pantsGraph`,
  `PaperLib.TopologicalSpace.unique_relHomotopyClass_pantsGraph`,
  `PaperLib.TopologicalSpace.subsingleton_relFundamentalGroup_pantsGraph`,
  `PaperLib.TopologicalSpace.isRelSimplyConnected_pantsGraph_of_homeomorph`,
  `PaperLib.TopologicalSpace.isRelSimplyConnected_pantsGraph_torus`,
  `PaperLib.TopologicalSpace.relHomotopic_nil_pantsGraph_torus`: `@[megatheorem_corollary]`
  consequences.

## References

- A. Hatcher and W. Thurston, "A presentation for the mapping class group of a closed orientable
  surface", *Topology* **19** (1980), no. 3, 221–237, Appendix (pp. 235–237),
  DOI `10.1016/0040-9383(80)90009-9`.
- A. Hatcher, P. Lochak, and L. Schneps, "On the Teichmüller tower of mapping class groups",
  *J. Reine Angew. Math.* **521** (2000), 1–24, DOI `10.1515/crll.2000.028`.
- D. Margalit, "Automorphisms of the pants complex", *Duke Math. J.* **121** (2004), no. 3,
  457–479, DOI `10.1215/S0012-7094-04-12133-5`.
- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series **49**,
  Princeton University Press, 2012, DOI `10.1515/9781400839049`, ISBN `978-1-4008-3904-9`.
-/

public section

open TopologicalSpace

namespace PaperLib.TopologicalSpace

/-! ### 1. The Five Canonical Hatcher–Lochak–Schneps 2-Cell Families -/

section HatcherPantsCells

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed walk `w` in `pantsGraph X` is a *`3S` (triangle of $S$-moves) $2$-cell* if it
traverses a length-$3$ cycle of elementary $S$-moves on one active curve outside a common fixed
complement `R`. -/
def IsPants3SCell {P : PantsDecomposition X} (w : (pantsGraph X).Walk P P) : Prop :=
  ∃ (P₁ P₂ : PantsDecomposition X) (h₀₁ : (pantsGraph X).Adj P P₁)
    (h₁₂ : (pantsGraph X).Adj P₁ P₂) (h₂₀ : (pantsGraph X).Adj P₂ P),
    w = .cons h₀₁ (.cons h₁₂ (.cons h₂₀ .nil)) ∧
      IsPantsSMove P P₁ ∧ IsPantsSMove P₁ P₂ ∧ IsPantsSMove P₂ P ∧
      ∃ R : Finset (EssentialCurveClass X),
        (∃ α₀, α₀ ∉ R ∧ ∀ γ, γ ∈ P.1 ↔ γ = α₀ ∨ γ ∈ R) ∧
        (∃ α₁, α₁ ∉ R ∧ ∀ γ, γ ∈ P₁.1 ↔ γ = α₁ ∨ γ ∈ R) ∧
        (∃ α₂, α₂ ∉ R ∧ ∀ γ, γ ∈ P₂.1 ↔ γ = α₂ ∨ γ ∈ R)

/-- Unpacked characterization of `IsPants3SCell`. -/
theorem isPants3SCell_iff {P : PantsDecomposition X} {w : (pantsGraph X).Walk P P} :
    IsPants3SCell w ↔
      ∃ (P₁ P₂ : PantsDecomposition X) (h₀₁ : (pantsGraph X).Adj P P₁)
        (h₁₂ : (pantsGraph X).Adj P₁ P₂) (h₂₀ : (pantsGraph X).Adj P₂ P),
        w = .cons h₀₁ (.cons h₁₂ (.cons h₂₀ .nil)) ∧
          IsPantsSMove P P₁ ∧ IsPantsSMove P₁ P₂ ∧ IsPantsSMove P₂ P ∧
          ∃ R : Finset (EssentialCurveClass X),
            (∃ α₀, α₀ ∉ R ∧ ∀ γ, γ ∈ P.1 ↔ γ = α₀ ∨ γ ∈ R) ∧
            (∃ α₁, α₁ ∉ R ∧ ∀ γ, γ ∈ P₁.1 ↔ γ = α₁ ∨ γ ∈ R) ∧
            (∃ α₂, α₂ ∉ R ∧ ∀ γ, γ ∈ P₂.1 ↔ γ = α₂ ∨ γ ∈ R) := Iff.rfl

/-- A closed walk `w` in `pantsGraph X` is a *`3A` (triangle of $A$-moves) $2$-cell* if it
traverses a length-$3$ cycle of elementary $A$-moves on one active curve outside a common fixed
complement `R`. -/
def IsPants3ACell {P : PantsDecomposition X} (w : (pantsGraph X).Walk P P) : Prop :=
  ∃ (P₁ P₂ : PantsDecomposition X) (h₀₁ : (pantsGraph X).Adj P P₁)
    (h₁₂ : (pantsGraph X).Adj P₁ P₂) (h₂₀ : (pantsGraph X).Adj P₂ P),
    w = .cons h₀₁ (.cons h₁₂ (.cons h₂₀ .nil)) ∧
      IsPantsAMove P P₁ ∧ IsPantsAMove P₁ P₂ ∧ IsPantsAMove P₂ P ∧
      ∃ R : Finset (EssentialCurveClass X),
        (∃ α₀, α₀ ∉ R ∧ ∀ γ, γ ∈ P.1 ↔ γ = α₀ ∨ γ ∈ R) ∧
        (∃ α₁, α₁ ∉ R ∧ ∀ γ, γ ∈ P₁.1 ↔ γ = α₁ ∨ γ ∈ R) ∧
        (∃ α₂, α₂ ∉ R ∧ ∀ γ, γ ∈ P₂.1 ↔ γ = α₂ ∨ γ ∈ R)

/-- Unpacked characterization of `IsPants3ACell`. -/
theorem isPants3ACell_iff {P : PantsDecomposition X} {w : (pantsGraph X).Walk P P} :
    IsPants3ACell w ↔
      ∃ (P₁ P₂ : PantsDecomposition X) (h₀₁ : (pantsGraph X).Adj P P₁)
        (h₁₂ : (pantsGraph X).Adj P₁ P₂) (h₂₀ : (pantsGraph X).Adj P₂ P),
        w = .cons h₀₁ (.cons h₁₂ (.cons h₂₀ .nil)) ∧
          IsPantsAMove P P₁ ∧ IsPantsAMove P₁ P₂ ∧ IsPantsAMove P₂ P ∧
          ∃ R : Finset (EssentialCurveClass X),
            (∃ α₀, α₀ ∉ R ∧ ∀ γ, γ ∈ P.1 ↔ γ = α₀ ∨ γ ∈ R) ∧
            (∃ α₁, α₁ ∉ R ∧ ∀ γ, γ ∈ P₁.1 ↔ γ = α₁ ∨ γ ∈ R) ∧
            (∃ α₂, α₂ ∉ R ∧ ∀ γ, γ ∈ P₂.1 ↔ γ = α₂ ∨ γ ∈ R) := Iff.rfl

/-- A closed walk `w` in `pantsGraph X` is a *`5A` (pentagon of $A$-moves) $2$-cell* if it
traverses a length-$5$ cycle of elementary $A$-moves across five pairwise distinct active curves
`c : Fin 5 → EssentialCurveClass X` appearing as consecutive pairs `{c i, c (i + 1)}` outside a
common fixed complement `R` (the five-holed sphere associativity pentagon). -/
def IsPants5ACell {P : PantsDecomposition X} (w : (pantsGraph X).Walk P P) : Prop :=
  ∃ (P₁ P₂ P₃ P₄ : PantsDecomposition X) (h₀₁ : (pantsGraph X).Adj P P₁)
    (h₁₂ : (pantsGraph X).Adj P₁ P₂) (h₂₃ : (pantsGraph X).Adj P₂ P₃)
    (h₃₄ : (pantsGraph X).Adj P₃ P₄) (h₄₀ : (pantsGraph X).Adj P₄ P),
    w = .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₀ .nil)))) ∧
      IsPantsAMove P P₁ ∧ IsPantsAMove P₁ P₂ ∧ IsPantsAMove P₂ P₃ ∧
      IsPantsAMove P₃ P₄ ∧ IsPantsAMove P₄ P ∧
      ∃ (R : Finset (EssentialCurveClass X)) (c : Fin 5 → EssentialCurveClass X),
        Function.Injective c ∧ (∀ i, c i ∉ R) ∧
        ∀ i : Fin 5, ∀ γ, γ ∈ (![P, P₁, P₂, P₃, P₄] i).1 ↔ γ = c i ∨ γ = c (i + 1) ∨ γ ∈ R

/-- Unpacked characterization of `IsPants5ACell`. -/
theorem isPants5ACell_iff {P : PantsDecomposition X} {w : (pantsGraph X).Walk P P} :
    IsPants5ACell w ↔
      ∃ (P₁ P₂ P₃ P₄ : PantsDecomposition X) (h₀₁ : (pantsGraph X).Adj P P₁)
        (h₁₂ : (pantsGraph X).Adj P₁ P₂) (h₂₃ : (pantsGraph X).Adj P₂ P₃)
        (h₃₄ : (pantsGraph X).Adj P₃ P₄) (h₄₀ : (pantsGraph X).Adj P₄ P),
        w = .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₀ .nil)))) ∧
          IsPantsAMove P P₁ ∧ IsPantsAMove P₁ P₂ ∧ IsPantsAMove P₂ P₃ ∧
          IsPantsAMove P₃ P₄ ∧ IsPantsAMove P₄ P ∧
          ∃ (R : Finset (EssentialCurveClass X)) (c : Fin 5 → EssentialCurveClass X),
            Function.Injective c ∧ (∀ i, c i ∉ R) ∧
            ∀ i : Fin 5, ∀ γ, γ ∈ (![P, P₁, P₂, P₃, P₄] i).1 ↔
              γ = c i ∨ γ = c (i + 1) ∨ γ ∈ R :=
  Iff.rfl

/-- A closed walk `w` in `pantsGraph X` is a *`6AS` (two-holed torus hexagon) $2$-cell* if it
traverses a cyclic rotation of a length-$6$ Hatcher–Lochak–Schneps hexagon
`U 0 →A U 1 →S U 2 →A U 3 →A U 4 →S U 5 →A U 0` of four elementary $A$-moves and two opposite
elementary $S$-moves on six pairwise distinct active curves `c = ![a₁, a₂, s₁, b₁, b₂, s₂]`
outside a common fixed complement `R` (`U 0 = {a₁, a₂} ⊔ R`, `U 1 = {a₁, s₁} ⊔ R`,
`U 2 = {b₁, s₁} ⊔ R`, `U 3 = {b₁, b₂} ⊔ R`, `U 4 = {s₂, b₂} ⊔ R`, `U 5 = {s₂, a₁} ⊔ R`, with
`i(a₂, b₁) = i(a₂, b₂) = 1` and `i(s₁, s₂) = 4`). -/
def IsPants6ASCell {P : PantsDecomposition X} (w : (pantsGraph X).Walk P P) : Prop :=
  ∃ (P₁ P₂ P₃ P₄ P₅ : PantsDecomposition X) (h₀₁ : (pantsGraph X).Adj P P₁)
    (h₁₂ : (pantsGraph X).Adj P₁ P₂) (h₂₃ : (pantsGraph X).Adj P₂ P₃)
    (h₃₄ : (pantsGraph X).Adj P₃ P₄) (h₄₅ : (pantsGraph X).Adj P₄ P₅)
    (h₅₀ : (pantsGraph X).Adj P₅ P),
    w = .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₀ .nil))))) ∧
      ∃ (U : Fin 6 → PantsDecomposition X) (k : Fin 6)
        (R : Finset (EssentialCurveClass X)) (c : Fin 6 → EssentialCurveClass X),
        (∀ i : Fin 6, ![P, P₁, P₂, P₃, P₄, P₅] i = U (i + k)) ∧
        IsPantsAMove (U 0) (U 1) ∧ IsPantsSMove (U 1) (U 2) ∧ IsPantsAMove (U 2) (U 3) ∧
        IsPantsAMove (U 3) (U 4) ∧ IsPantsSMove (U 4) (U 5) ∧ IsPantsAMove (U 5) (U 0) ∧
        Function.Injective c ∧ (∀ i, c i ∉ R) ∧
        (∀ γ, γ ∈ (U 0).1 ↔ γ = c 0 ∨ γ = c 1 ∨ γ ∈ R) ∧
        (∀ γ, γ ∈ (U 1).1 ↔ γ = c 0 ∨ γ = c 2 ∨ γ ∈ R) ∧
        (∀ γ, γ ∈ (U 2).1 ↔ γ = c 3 ∨ γ = c 2 ∨ γ ∈ R) ∧
        (∀ γ, γ ∈ (U 3).1 ↔ γ = c 3 ∨ γ = c 4 ∨ γ ∈ R) ∧
        (∀ γ, γ ∈ (U 4).1 ↔ γ = c 5 ∨ γ = c 4 ∨ γ ∈ R) ∧
        (∀ γ, γ ∈ (U 5).1 ↔ γ = c 5 ∨ γ = c 0 ∨ γ ∈ R) ∧
        geomIntersectionNum (c 1) (c 3) = 1 ∧
        geomIntersectionNum (c 1) (c 4) = 1 ∧
        geomIntersectionNum (c 2) (c 5) = 4

/-- Unpacked characterization of `IsPants6ASCell`. -/
theorem isPants6ASCell_iff {P : PantsDecomposition X} {w : (pantsGraph X).Walk P P} :
    IsPants6ASCell w ↔
      ∃ (P₁ P₂ P₃ P₄ P₅ : PantsDecomposition X) (h₀₁ : (pantsGraph X).Adj P P₁)
        (h₁₂ : (pantsGraph X).Adj P₁ P₂) (h₂₃ : (pantsGraph X).Adj P₂ P₃)
        (h₃₄ : (pantsGraph X).Adj P₃ P₄) (h₄₅ : (pantsGraph X).Adj P₄ P₅)
        (h₅₀ : (pantsGraph X).Adj P₅ P),
        w = .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₀ .nil))))) ∧
          ∃ (U : Fin 6 → PantsDecomposition X) (k : Fin 6)
            (R : Finset (EssentialCurveClass X)) (c : Fin 6 → EssentialCurveClass X),
            (∀ i : Fin 6, ![P, P₁, P₂, P₃, P₄, P₅] i = U (i + k)) ∧
            IsPantsAMove (U 0) (U 1) ∧ IsPantsSMove (U 1) (U 2) ∧ IsPantsAMove (U 2) (U 3) ∧
            IsPantsAMove (U 3) (U 4) ∧ IsPantsSMove (U 4) (U 5) ∧ IsPantsAMove (U 5) (U 0) ∧
            Function.Injective c ∧ (∀ i, c i ∉ R) ∧
            (∀ γ, γ ∈ (U 0).1 ↔ γ = c 0 ∨ γ = c 1 ∨ γ ∈ R) ∧
            (∀ γ, γ ∈ (U 1).1 ↔ γ = c 0 ∨ γ = c 2 ∨ γ ∈ R) ∧
            (∀ γ, γ ∈ (U 2).1 ↔ γ = c 3 ∨ γ = c 2 ∨ γ ∈ R) ∧
            (∀ γ, γ ∈ (U 3).1 ↔ γ = c 3 ∨ γ = c 4 ∨ γ ∈ R) ∧
            (∀ γ, γ ∈ (U 4).1 ↔ γ = c 5 ∨ γ = c 4 ∨ γ ∈ R) ∧
            (∀ γ, γ ∈ (U 5).1 ↔ γ = c 5 ∨ γ = c 0 ∨ γ ∈ R) ∧
            geomIntersectionNum (c 1) (c 3) = 1 ∧
            geomIntersectionNum (c 1) (c 4) = 1 ∧
            geomIntersectionNum (c 2) (c 5) = 4 :=
  Iff.rfl

/-- A closed walk `w` in `pantsGraph X` is a *`DC` (disjoint commutativity square) $2$-cell* if it
traverses a length-$4$ cycle `P₀ → P₁ → P₂ → P₃ → P₀` performing two elementary moves of matching
types on disjoint supports outside a common fixed complement `R`. -/
def IsPantsDCCell {P : PantsDecomposition X} (w : (pantsGraph X).Walk P P) : Prop :=
  ∃ (P₁ P₂ P₃ : PantsDecomposition X) (h₀₁ : (pantsGraph X).Adj P P₁)
    (h₁₂ : (pantsGraph X).Adj P₁ P₂) (h₂₃ : (pantsGraph X).Adj P₂ P₃)
    (h₃₀ : (pantsGraph X).Adj P₃ P),
    w = .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₀ .nil))) ∧
      (IsPantsSMove P P₁ ↔ IsPantsSMove P₃ P₂) ∧ (IsPantsAMove P P₁ ↔ IsPantsAMove P₃ P₂) ∧
      (IsPantsSMove P₁ P₂ ↔ IsPantsSMove P P₃) ∧ (IsPantsAMove P₁ P₂ ↔ IsPantsAMove P P₃) ∧
      ∃ (R : Finset (EssentialCurveClass X)) (α α' β β' : EssentialCurveClass X),
        α ∉ R ∧ α' ∉ R ∧ β ∉ R ∧ β' ∉ R ∧ α ≠ β ∧ α' ≠ β ∧ α' ≠ β' ∧ α ≠ β' ∧
        (∀ γ, γ ∈ P.1 ↔ γ = α ∨ γ = β ∨ γ ∈ R) ∧ (∀ γ, γ ∈ P₁.1 ↔ γ = α' ∨ γ = β ∨ γ ∈ R) ∧
        (∀ γ, γ ∈ P₂.1 ↔ γ = α' ∨ γ = β' ∨ γ ∈ R) ∧ (∀ γ, γ ∈ P₃.1 ↔ γ = α ∨ γ = β' ∨ γ ∈ R)

/-- Unpacked characterization of `IsPantsDCCell`. -/
theorem isPantsDCCell_iff {P : PantsDecomposition X} {w : (pantsGraph X).Walk P P} :
    IsPantsDCCell w ↔
      ∃ (P₁ P₂ P₃ : PantsDecomposition X) (h₀₁ : (pantsGraph X).Adj P P₁)
        (h₁₂ : (pantsGraph X).Adj P₁ P₂) (h₂₃ : (pantsGraph X).Adj P₂ P₃)
        (h₃₀ : (pantsGraph X).Adj P₃ P),
        w = .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₀ .nil))) ∧
          (IsPantsSMove P P₁ ↔ IsPantsSMove P₃ P₂) ∧ (IsPantsAMove P P₁ ↔ IsPantsAMove P₃ P₂) ∧
          (IsPantsSMove P₁ P₂ ↔ IsPantsSMove P P₃) ∧ (IsPantsAMove P₁ P₂ ↔ IsPantsAMove P P₃) ∧
          ∃ (R : Finset (EssentialCurveClass X)) (α α' β β' : EssentialCurveClass X),
            α ∉ R ∧ α' ∉ R ∧ β ∉ R ∧ β' ∉ R ∧ α ≠ β ∧ α' ≠ β ∧ α' ≠ β' ∧ α ≠ β' ∧
            (∀ γ, γ ∈ P.1 ↔ γ = α ∨ γ = β ∨ γ ∈ R) ∧ (∀ γ, γ ∈ P₁.1 ↔ γ = α' ∨ γ = β ∨ γ ∈ R) ∧
            (∀ γ, γ ∈ P₂.1 ↔ γ = α' ∨ γ = β' ∨ γ ∈ R) ∧
            (∀ γ, γ ∈ P₃.1 ↔ γ = α ∨ γ = β' ∨ γ ∈ R) := Iff.rfl

end HatcherPantsCells

/-- The canonical Hatcher–Thurston / Hatcher–Lochak–Schneps $2$-cell family on `pantsGraph X`,
consisting of the five elementary cycle families `3S`, `3A`, `5A`, `6AS`, and `DC`. -/
def IsHatcherPantsCell (X : Type*) [TopologicalSpace X] {P : PantsDecomposition X}
    (w : (pantsGraph X).Walk P P) : Prop :=
  IsPants3SCell w ∨ IsPants3ACell w ∨ IsPants5ACell w ∨ IsPants6ASCell w ∨ IsPantsDCCell w

section HatcherPantsCellsInvariance
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Characterization of `IsHatcherPantsCell`. -/
@[grind =] theorem isHatcherPantsCell_iff {P : PantsDecomposition X} {w : (pantsGraph X).Walk P P} :
    IsHatcherPantsCell X w ↔
      IsPants3SCell w ∨ IsPants3ACell w ∨ IsPants5ACell w ∨ IsPants6ASCell w ∨
        IsPantsDCCell w := Iff.rfl

private lemma exists_one_outside_map_congr (e : X ≃ₜ Y) {R : Finset (EssentialCurveClass X)}
    {P : PantsDecomposition X} (h : ∃ α, α ∉ R ∧ ∀ γ, γ ∈ P.1 ↔ γ = α ∨ γ ∈ R) :
    ∃ α', α' ∉ R.map (EssentialCurveClass.congr e).toEmbedding ∧
      ∀ γ, γ ∈ (PantsDecomposition.congr e P).1 ↔
        γ = α' ∨ γ ∈ R.map (EssentialCurveClass.congr e).toEmbedding := by
  obtain ⟨α, hα, hmem⟩ := h
  refine ⟨EssentialCurveClass.congr e α, by simpa using hα, fun γ ↦ ?_⟩
  obtain ⟨γ₀, rfl⟩ := (EssentialCurveClass.congr e).surjective γ
  simpa [(EssentialCurveClass.congr e).injective.eq_iff] using hmem γ₀

private lemma mem_two_outside_map_congr (e : X ≃ₜ Y) {R : Finset (EssentialCurveClass X)}
    {P : PantsDecomposition X} {α β : EssentialCurveClass X}
    (hmem : ∀ γ, γ ∈ P.1 ↔ γ = α ∨ γ = β ∨ γ ∈ R) :
    ∀ γ, γ ∈ (PantsDecomposition.congr e P).1 ↔
      γ = EssentialCurveClass.congr e α ∨ γ = EssentialCurveClass.congr e β ∨
        γ ∈ R.map (EssentialCurveClass.congr e).toEmbedding := by
  intro γ
  obtain ⟨γ₀, rfl⟩ := (EssentialCurveClass.congr e).surjective γ
  simpa [(EssentialCurveClass.congr e).injective.eq_iff] using hmem γ₀

private lemma isPants3SCell_map_congrIso (e : X ≃ₜ Y) {P : PantsDecomposition X}
    {w : (pantsGraph X).Walk P P} (hw : IsPants3SCell w) :
    IsPants3SCell (w.map (pantsGraphCongrIso e).toHom) := by
  obtain ⟨P₁, P₂, h₀₁, h₁₂, h₂₀, rfl, hs₀₁, hs₁₂, hs₂₀, R, hP, hP₁, hP₂⟩ := hw
  exact ⟨pantsGraphCongrIso e P₁, pantsGraphCongrIso e P₂,
    (pantsGraphCongrIso e).map_rel_iff.mpr h₀₁, (pantsGraphCongrIso e).map_rel_iff.mpr h₁₂,
    (pantsGraphCongrIso e).map_rel_iff.mpr h₂₀, rfl,
    hs₀₁.congr e, hs₁₂.congr e, hs₂₀.congr e, R.map (EssentialCurveClass.congr e).toEmbedding,
    exists_one_outside_map_congr e hP, exists_one_outside_map_congr e hP₁,
    exists_one_outside_map_congr e hP₂⟩

private lemma isPants3ACell_map_congrIso (e : X ≃ₜ Y) {P : PantsDecomposition X}
    {w : (pantsGraph X).Walk P P} (hw : IsPants3ACell w) :
    IsPants3ACell (w.map (pantsGraphCongrIso e).toHom) := by
  obtain ⟨P₁, P₂, h₀₁, h₁₂, h₂₀, rfl, ha₀₁, ha₁₂, ha₂₀, R, hP, hP₁, hP₂⟩ := hw
  exact ⟨pantsGraphCongrIso e P₁, pantsGraphCongrIso e P₂,
    (pantsGraphCongrIso e).map_rel_iff.mpr h₀₁, (pantsGraphCongrIso e).map_rel_iff.mpr h₁₂,
    (pantsGraphCongrIso e).map_rel_iff.mpr h₂₀, rfl,
    ha₀₁.congr e, ha₁₂.congr e, ha₂₀.congr e, R.map (EssentialCurveClass.congr e).toEmbedding,
    exists_one_outside_map_congr e hP, exists_one_outside_map_congr e hP₁,
    exists_one_outside_map_congr e hP₂⟩

private lemma isPants5ACell_map_congrIso (e : X ≃ₜ Y) {P : PantsDecomposition X}
    {w : (pantsGraph X).Walk P P} (hw : IsPants5ACell w) :
    IsPants5ACell (w.map (pantsGraphCongrIso e).toHom) := by
  obtain ⟨P₁, P₂, P₃, P₄, h₀₁, h₁₂, h₂₃, h₃₄, h₄₀, rfl,
    ha₀₁, ha₁₂, ha₂₃, ha₃₄, ha₄₀, R, c, hc_inj, hcR, hmem⟩ := hw
  refine ⟨pantsGraphCongrIso e P₁, pantsGraphCongrIso e P₂,
    pantsGraphCongrIso e P₃, pantsGraphCongrIso e P₄,
    (pantsGraphCongrIso e).map_rel_iff.mpr h₀₁, (pantsGraphCongrIso e).map_rel_iff.mpr h₁₂,
    (pantsGraphCongrIso e).map_rel_iff.mpr h₂₃, (pantsGraphCongrIso e).map_rel_iff.mpr h₃₄,
    (pantsGraphCongrIso e).map_rel_iff.mpr h₄₀, rfl,
    ha₀₁.congr e, ha₁₂.congr e, ha₂₃.congr e, ha₃₄.congr e, ha₄₀.congr e,
    R.map (EssentialCurveClass.congr e).toEmbedding, fun i ↦ EssentialCurveClass.congr e (c i),
    (EssentialCurveClass.congr e).injective.comp hc_inj, fun i ↦ by simpa using hcR i,
    fun i ↦ ?_⟩
  have h := mem_two_outside_map_congr e (hmem i)
  fin_cases i <;> exact h

private lemma isPants6ASCell_map_congrIso (e : X ≃ₜ Y) {P : PantsDecomposition X}
    {w : (pantsGraph X).Walk P P} (hw : IsPants6ASCell w) :
    IsPants6ASCell (w.map (pantsGraphCongrIso e).toHom) := by
  obtain ⟨P₁, P₂, P₃, P₄, P₅, h₀₁, h₁₂, h₂₃, h₃₄, h₄₅, h₅₀, rfl,
    U, k, R, c, hUk, hm₀, hm₁, hm₂, hm₃, hm₄, hm₅, hc_inj, hcR,
    hU₀, hU₁, hU₂, hU₃, hU₄, hU₅, hi₁₃, hi₁₄, hi₂₅⟩ := hw
  refine ⟨pantsGraphCongrIso e P₁, pantsGraphCongrIso e P₂,
    pantsGraphCongrIso e P₃, pantsGraphCongrIso e P₄, pantsGraphCongrIso e P₅,
    (pantsGraphCongrIso e).map_rel_iff.mpr h₀₁, (pantsGraphCongrIso e).map_rel_iff.mpr h₁₂,
    (pantsGraphCongrIso e).map_rel_iff.mpr h₂₃, (pantsGraphCongrIso e).map_rel_iff.mpr h₃₄,
    (pantsGraphCongrIso e).map_rel_iff.mpr h₄₅, (pantsGraphCongrIso e).map_rel_iff.mpr h₅₀, rfl,
    fun i ↦ PantsDecomposition.congr e (U i), k,
    R.map (EssentialCurveClass.congr e).toEmbedding, fun i ↦ EssentialCurveClass.congr e (c i),
    fun i ↦ by have h := congrArg (PantsDecomposition.congr e) (hUk i); fin_cases i <;> exact h,
    hm₀.congr e, hm₁.congr e, hm₂.congr e, hm₃.congr e, hm₄.congr e, hm₅.congr e,
    (EssentialCurveClass.congr e).injective.comp hc_inj, fun i ↦ by simpa using hcR i,
    mem_two_outside_map_congr e hU₀, mem_two_outside_map_congr e hU₁,
    mem_two_outside_map_congr e hU₂, mem_two_outside_map_congr e hU₃,
    mem_two_outside_map_congr e hU₄, mem_two_outside_map_congr e hU₅,
    by simpa using hi₁₃, by simpa using hi₁₄, by simpa using hi₂₅⟩

private lemma isPantsDCCell_map_congrIso (e : X ≃ₜ Y) {P : PantsDecomposition X}
    {w : (pantsGraph X).Walk P P} (hw : IsPantsDCCell w) :
    IsPantsDCCell (w.map (pantsGraphCongrIso e).toHom) := by
  obtain ⟨P₁, P₂, P₃, h₀₁, h₁₂, h₂₃, h₃₀, rfl,
    hs₁, ha₁, hs₂, ha₂, R, α, α', β, β', hα, hα', hβ, hβ',
    hne₁, hne₂, hne₃, hne₄, hP, hP₁, hP₂, hP₃⟩ := hw
  have hinj := (EssentialCurveClass.congr e).injective
  exact ⟨pantsGraphCongrIso e P₁, pantsGraphCongrIso e P₂, pantsGraphCongrIso e P₃,
    (pantsGraphCongrIso e).map_rel_iff.mpr h₀₁, (pantsGraphCongrIso e).map_rel_iff.mpr h₁₂,
    (pantsGraphCongrIso e).map_rel_iff.mpr h₂₃, (pantsGraphCongrIso e).map_rel_iff.mpr h₃₀, rfl,
    by simpa using hs₁, by simpa using ha₁, by simpa using hs₂, by simpa using ha₂,
    R.map (EssentialCurveClass.congr e).toEmbedding,
    EssentialCurveClass.congr e α, EssentialCurveClass.congr e α',
    EssentialCurveClass.congr e β, EssentialCurveClass.congr e β',
    by simpa using hα, by simpa using hα', by simpa using hβ, by simpa using hβ',
    hinj.ne hne₁, hinj.ne hne₂, hinj.ne hne₃, hinj.ne hne₄,
    mem_two_outside_map_congr e hP, mem_two_outside_map_congr e hP₁,
    mem_two_outside_map_congr e hP₂, mem_two_outside_map_congr e hP₃⟩

/-- Homeomorphism transport of `IsHatcherPantsCell` along `pantsGraphCongrIso e`. -/
theorem isHatcherPantsCell_map_congrIso (e : X ≃ₜ Y) {P : PantsDecomposition X}
    {w : (pantsGraph X).Walk P P} (hw : IsHatcherPantsCell X w) :
    IsHatcherPantsCell Y (w.map (pantsGraphCongrIso e).toHom) := by
  rcases hw with h | h | h | h | h
  · exact Or.inl (isPants3SCell_map_congrIso e h)
  · exact Or.inr (Or.inl (isPants3ACell_map_congrIso e h))
  · exact Or.inr (Or.inr (Or.inl (isPants5ACell_map_congrIso e h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (isPants6ASCell_map_congrIso e h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (isPantsDCCell_map_congrIso e h))))

private lemma pantsGraphCongrIso_symm_comp (e : X ≃ₜ Y) :
    (pantsGraphCongrIso e.symm).toHom.comp (pantsGraphCongrIso e).toHom = SimpleGraph.Hom.id :=
  DFunLike.ext _ _ fun P ↦ by simp [← PantsDecomposition.congr_symm]

private lemma isHatcherPantsCell_of_map_eq_id {f : pantsGraph X →g pantsGraph X}
    (hf : f = SimpleGraph.Hom.id) {P : PantsDecomposition X} {w : (pantsGraph X).Walk P P}
    (hw : IsHatcherPantsCell X (w.map f)) : IsHatcherPantsCell X w := by subst hf; simpa using hw

/-- Homeomorphism invariance of `IsHatcherPantsCell` along `pantsGraphCongrIso e`. -/
@[simp] theorem isHatcherPantsCell_map_congrIso_iff (e : X ≃ₜ Y) {P : PantsDecomposition X}
    {w : (pantsGraph X).Walk P P} :
    IsHatcherPantsCell Y (w.map (pantsGraphCongrIso e).toHom) ↔ IsHatcherPantsCell X w := by
  refine ⟨fun hw ↦ ?_, isHatcherPantsCell_map_congrIso e⟩
  have h := isHatcherPantsCell_map_congrIso e.symm hw
  rw [SimpleGraph.Walk.map_map] at h
  exact isHatcherPantsCell_of_map_eq_id (pantsGraphCongrIso_symm_comp e) h

private lemma pantsGraphSmulIso_mk_eq_congrIso (f : X ≃ₜ X) :
    (pantsGraphSmulIso (Homeomorph.MappingClassGroup.mk f)).toHom = (pantsGraphCongrIso f).toHom :=
  DFunLike.ext _ _ fun P ↦ PantsDecomposition.smul_eq_congr f P

/-- `MappingClassGroup X`-transport of `IsHatcherPantsCell` along `pantsGraphSmulIso g`. -/
theorem isHatcherPantsCell_map_smulIso (g : Homeomorph.MappingClassGroup X)
    {P : PantsDecomposition X} {w : (pantsGraph X).Walk P P} (hw : IsHatcherPantsCell X w) :
    IsHatcherPantsCell X (w.map (pantsGraphSmulIso g).toHom) := by
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective X g
  rw [pantsGraphSmulIso_mk_eq_congrIso f]; exact isHatcherPantsCell_map_congrIso f hw

/-- `MappingClassGroup X`-invariance of `IsHatcherPantsCell` along `pantsGraphSmulIso g`. -/
@[simp] theorem isHatcherPantsCell_map_smulIso_iff (g : Homeomorph.MappingClassGroup X)
    {P : PantsDecomposition X} {w : (pantsGraph X).Walk P P} :
    IsHatcherPantsCell X (w.map (pantsGraphSmulIso g).toHom) ↔ IsHatcherPantsCell X w := by
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective X g
  rw [pantsGraphSmulIso_mk_eq_congrIso f]; exact isHatcherPantsCell_map_congrIso_iff f

/-- Under standard Lean axioms, homeomorphism invariance of simple connectivity of the
Hatcher–Thurston pants $2$-complex `(pantsGraph X, IsHatcherPantsCell X)`. -/
theorem isRelSimplyConnected_pantsGraph_of_homeomorph_iff (e : X ≃ₜ Y) :
    (pantsGraph X).IsRelSimplyConnected (IsHatcherPantsCell X) ↔
      (pantsGraph Y).IsRelSimplyConnected (IsHatcherPantsCell Y) :=
  ⟨fun h ↦ h.of_iso (pantsGraphCongrIso e) (fun _ hc ↦ isHatcherPantsCell_map_congrIso e hc),
    fun h ↦ h.of_iso (pantsGraphCongrIso e.symm)
      (fun _ hc ↦ isHatcherPantsCell_map_congrIso e.symm hc)⟩

end HatcherPantsCellsInvariance

/-! ### 2. Base Case and Sharpness Counterexample (under standard Lean axioms) -/

section BaseCaseAndSharpness

/-- Base case $g = 0$ (under standard Lean axioms): the Hatcher–Thurston pants $2$-complex of the
two-sphere $S^2 \subset \mathbb{R}^3$ is simply connected (its vertex set is a singleton). -/
theorem isRelSimplyConnected_pantsGraph_sphere_two :
    (pantsGraph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).IsRelSimplyConnected
      (IsHatcherPantsCell (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  SimpleGraph.isRelSimplyConnected_of_subsingleton _ _

/-- Compactness sharpness counterexample (under standard Lean axioms): the Hatcher–Thurston pants
$2$-complex of the non-compact surface `Σ _ : ℕ, Circle × Circle` is not simply connected (its
$1$-skeleton is empty, hence disconnected). -/
theorem not_isRelSimplyConnected_pantsGraph_sigma_torus :
    ¬ (pantsGraph (Σ _ : ℕ, Circle × Circle)).IsRelSimplyConnected
      (IsHatcherPantsCell (Σ _ : ℕ, Circle × Circle)) :=
  fun h ↦ not_connected_pantsGraph_sigma_torus h.connected

end BaseCaseAndSharpness

/-! ### 3. Canonical Megatheorem: Hatcher–Lochak–Schneps Simple Connectivity -/

/-- **Hatcher–Thurston / Hatcher–Lochak–Schneps Pants 2-Complex Simple Connectivity Theorem**
(A. Hatcher and W. Thurston, "A presentation for the mapping class group of a closed orientable
surface", *Topology* **19** (1980), no. 3, 221–237, Appendix, pp. 235–237,
DOI `10.1016/0040-9383(80)90009-9`; A. Hatcher, P. Lochak, and L. Schneps, "On the Teichmüller
tower of mapping class groups", *J. Reine Angew. Math.* **521** (2000), 1–24,
DOI `10.1515/crll.2000.028`; see also D. Margalit, "Automorphisms of the pants complex",
*Duke Math. J.* **121** (2004), no. 3, 457–479, DOI `10.1215/S0012-7094-04-12133-5` for the
combinatorial $2$-cell structure): for every compact, path-connected, Hausdorff, homologically
orientable topological $2$-manifold $S$ without boundary (modeled on a $2$-dimensional real normed
space $E$), the Hatcher–Thurston pants $2$-complex—obtained by attaching the five families of
elementary $2$-cells `3S`, `3A`, `5A`, `6AS`, and `DC` (`IsHatcherPantsCell S`) to
`pantsGraph S`—is simply connected.

Base cases (under standard Lean axioms) are proved for $S^2$
(`isRelSimplyConnected_pantsGraph_sphere_two`) and for the projective Farey triangulation model of
$\Sigma_{1,1}/\Sigma_{0,4}/T^2$ (`isRelSimplyConnected_projectiveFareyGraph`); sharpness of
compactness and of attaching the $2$-cells is established in
`not_isRelSimplyConnected_pantsGraph_sigma_torus` and
`not_isRelSimplyConnected_projectiveFareyGraph_false`. -/
megatheorem hatcher_lochak_schneps_simplyConnected_pantsComplex
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2)) :
    (pantsGraph S).IsRelSimplyConnected (IsHatcherPantsCell S)

/-! ### 4. Standard Corollaries of Hatcher–Lochak–Schneps Simple Connectivity -/

section HatcherLochakSchnepsCorollaries

section SurfaceCorollaries
variable {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]

/-- Every closed walk in `pantsGraph S` on a closed orientable topological surface is nullhomotopic
modulo the five Hatcher–Lochak–Schneps $2$-cell families. -/
@[megatheorem_corollary]
theorem relHomotopic_nil_pantsGraph (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    {P : PantsDecomposition S} (w : (pantsGraph S).Walk P P) :
    w.RelHomotopic (IsHatcherPantsCell S) .nil :=
  (hatcher_lochak_schneps_simplyConnected_pantsComplex hE hO).relHomotopic_nil w

/-- Any two walks in `pantsGraph S` with the same endpoints on a closed orientable topological
surface are homotopic modulo the five Hatcher–Lochak–Schneps $2$-cell families. -/
@[megatheorem_corollary]
theorem relHomotopic_pantsGraph_of_same_endpoints (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    {P Q : PantsDecomposition S} (w₁ w₂ : (pantsGraph S).Walk P Q) :
    w₁.RelHomotopic (IsHatcherPantsCell S) w₂ :=
  (hatcher_lochak_schneps_simplyConnected_pantsComplex hE hO).relHomotopic_of_same_endpoints w₁ w₂

/-- Relative walk homotopy classes between any two pants decompositions of a closed orientable
topological surface form a subsingleton. -/
@[megatheorem_corollary]
theorem subsingleton_relHomotopyClass_pantsGraph (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2)) (P Q : PantsDecomposition S) :
    Subsingleton (SimpleGraph.RelHomotopyClass (pantsGraph S) (IsHatcherPantsCell S) P Q) :=
  (hatcher_lochak_schneps_simplyConnected_pantsComplex hE hO).subsingleton_relHomotopyClass P Q

/-- Between any two pants decompositions of a closed orientable topological surface there exists at
least one relative walk homotopy class in the pants $2$-complex. -/
@[megatheorem_corollary]
theorem nonempty_relHomotopyClass_pantsGraph (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2)) (P Q : PantsDecomposition S) :
    Nonempty (SimpleGraph.RelHomotopyClass (pantsGraph S) (IsHatcherPantsCell S) P Q) :=
  let ⟨w⟩ :=
    (hatcher_lochak_schneps_simplyConnected_pantsComplex hE hO).connected.preconnected P Q
  ⟨SimpleGraph.RelHomotopyClass.mk w⟩

/-- Between any two pants decompositions of a closed orientable topological surface there is a
unique homotopy class of walks in the Hatcher–Thurston pants $2$-complex. -/
@[megatheorem_corollary]
theorem unique_relHomotopyClass_pantsGraph (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2)) (P Q : PantsDecomposition S) :
    Nonempty (Unique (SimpleGraph.RelHomotopyClass (pantsGraph S) (IsHatcherPantsCell S) P Q)) := by
  let ⟨c⟩ := nonempty_relHomotopyClass_pantsGraph hE hO P Q
  have := subsingleton_relHomotopyClass_pantsGraph hE hO P Q
  exact ⟨⟨⟨c⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- The combinatorial fundamental group of the Hatcher–Thurston pants $2$-complex at every base
pants decomposition `P` of a closed orientable topological surface is trivial. -/
@[megatheorem_corollary]
theorem subsingleton_relFundamentalGroup_pantsGraph (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2)) (P : PantsDecomposition S) :
    Subsingleton (SimpleGraph.RelFundamentalGroup (pantsGraph S) (IsHatcherPantsCell S) P) :=
  (hatcher_lochak_schneps_simplyConnected_pantsComplex hE hO).subsingleton_relFundamentalGroup P

/-- Homeomorphism transport of Hatcher–Lochak–Schneps simple connectivity: any space homeomorphic
to a closed orientable topological surface has a simply connected pants $2$-complex. -/
@[megatheorem_corollary]
theorem isRelSimplyConnected_pantsGraph_of_homeomorph {Y : Type*} [TopologicalSpace Y]
    (hE : Module.finrank ℝ E = 2) (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (e : S ≃ₜ Y) :
    (pantsGraph Y).IsRelSimplyConnected (IsHatcherPantsCell Y) :=
  (isRelSimplyConnected_pantsGraph_of_homeomorph_iff e).mp
    (hatcher_lochak_schneps_simplyConnected_pantsComplex hE hO)

end SurfaceCorollaries

/-- Unconditional simple connectivity of the Hatcher–Thurston pants $2$-complex on the two-torus
`Circle × Circle`. -/
@[megatheorem_corollary]
theorem isRelSimplyConnected_pantsGraph_torus :
    (pantsGraph (Circle × Circle)).IsRelSimplyConnected
      (IsHatcherPantsCell (Circle × Circle)) := by
  let e : (Circle × Circle) ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) :=
    TauCeti.circleProdHomeomorphUnitAddTorus
  have : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
  have : PathConnectedSpace (Fin 2 → AddCircle (1 : ℝ)) :=
    e.surjective.pathConnectedSpace e.continuous
  obtain ⟨cs, hO⟩ :=
    TauCeti.HomologicalOrientation.exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos
      1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  let _ := cs
  exact isRelSimplyConnected_pantsGraph_of_homeomorph (Module.finrank_fin_fun ℝ) hO e.symm

/-- Unconditionally on the two-torus `Circle × Circle`, every closed walk in `pantsGraph` is
nullhomotopic modulo `IsHatcherPantsCell (Circle × Circle)`. -/
@[megatheorem_corollary]
theorem relHomotopic_nil_pantsGraph_torus {P : PantsDecomposition (Circle × Circle)}
    (w : (pantsGraph (Circle × Circle)).Walk P P) :
    w.RelHomotopic (IsHatcherPantsCell (Circle × Circle)) .nil :=
  isRelSimplyConnected_pantsGraph_torus.relHomotopic_nil w

end HatcherLochakSchnepsCorollaries

end PaperLib.TopologicalSpace
