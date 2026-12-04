module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.MultipleZeta.CombinatorialMES

/-!
# Existence Pillar for Combinatorial Bi-Multiple Eisenstein Series

Registers the Bachmann–Burmester existence theorem for combinatorial bi-multiple Eisenstein series
morphisms `PaperLib.MultipleZeta.exists_combinatorialMESMorphism` (H. Bachmann and A. Burmester,
*Combinatorial multiple Eisenstein series*, Res. Math. Sci. **10** (2023), Paper No. 15,
Theorems 1.1 and 6.13, and Remark 6.16) and exposes the canonical `@[megatheorem_corollary]` witness
`PaperLib.MultipleZeta.combinatorialMESMorphism` together with its defining properties and
bracket-span corollary. The four standard-axiom base-case and sharpness witnesses are proved
unconditionally in `PaperLib.NumberTheory.MultipleZeta.CombinatorialMES`.

## Main declarations

- `PaperLib.MultipleZeta.exists_combinatorialMESMorphism`: existence of a combinatorial bi-multiple
  Eisenstein series algebra morphism $G : \mathrm{BiStuffleAlgebra} \toₐ[\mathbb{Q}]
  \mathbb{Q}\llbracket q\rrbracket$.
- `PaperLib.MultipleZeta.combinatorialMESMorphism`: canonical chosen combinatorial bi-multiple
  Eisenstein series morphism (`@[megatheorem_corollary]`).
- `PaperLib.MultipleZeta.isCombinatorialMESMorphism_combinatorialMESMorphism`,
  `PaperLib.MultipleZeta.range_combinatorialMESMorphism`,
  `PaperLib.MultipleZeta.combinatorialMESMorphism_depthOne`,
  `PaperLib.MultipleZeta.combinatorialMESMorphism_swap`,
  `PaperLib.MultipleZeta.combinatorialMESMorphism_leading_biBracket`,
  `PaperLib.MultipleZeta.combinatorialMESMorphism_leading_bracket`,
  `PaperLib.MultipleZeta.span_range_combinatorialMESMorphism_zero_eq_bracketSpan`: canonical
  `@[megatheorem_corollary]` consequences.
-/

public section

open MultipleZeta

namespace PaperLib.MultipleZeta

open BiStuffleAlgebra

/-- **Existence of combinatorial bi-multiple Eisenstein series** (H. Bachmann and
A. Burmester, *Combinatorial multiple Eisenstein series*, Res. Math. Sci. **10** (2023),
Paper No. 15, Theorems 1.1 and 6.13, and Remark 6.16): there exists a $\mathbb{Q}$-algebra
homomorphism $G : (\mathbb{Q}\langle\mathcal{Y}^{\mathrm{bi}}\rangle, *) \toₐ[\mathbb{Q}]
\mathbb{Q}\llbracket q\rrbracket$ (`BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ`) satisfying
`IsCombinatorialMESMorphism G` (range equal to `biBracketSpan`, depth-$1$ evaluation
`cmesDepthOne`, swap-invariant generating series in every depth $d \ge 1$, and leading-weight
congruences modulo `biBracketWeightFiltration` and `bracketWeightFiltration`). -/
megatheorem exists_combinatorialMESMorphism :
    ∃ G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ, IsCombinatorialMESMorphism G

/-- Canonical combinatorial bi-multiple Eisenstein series morphism chosen from
`exists_combinatorialMESMorphism`. -/
@[expose, megatheorem_corollary]
noncomputable def combinatorialMESMorphism : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ :=
  exists_combinatorialMESMorphism.choose

/-- The canonical morphism `combinatorialMESMorphism` satisfies
`IsCombinatorialMESMorphism`. -/
@[megatheorem_corollary]
theorem isCombinatorialMESMorphism_combinatorialMESMorphism :
    IsCombinatorialMESMorphism combinatorialMESMorphism :=
  exists_combinatorialMESMorphism.choose_spec

/-- The $\mathbb{Q}$-linear range of `combinatorialMESMorphism` equals `biBracketSpan`. -/
@[megatheorem_corollary]
theorem range_combinatorialMESMorphism :
    combinatorialMESMorphism.range.toSubmodule = biBracketSpan :=
  isCombinatorialMESMorphism_combinatorialMESMorphism.range_eq

/-- On depth-$1$ bi-words, `combinatorialMESMorphism` evaluates to `cmesDepthOne`. -/
@[megatheorem_corollary]
theorem combinatorialMESMorphism_depthOne (k : ℕ+) (m : ℕ) :
    combinatorialMESMorphism (ofBiWord [(k, m)]) = cmesDepthOne k m :=
  isCombinatorialMESMorphism_combinatorialMESMorphism.depthOne k m

/-- Generating series of `combinatorialMESMorphism` are swap-invariant in every depth
$d \ge 1$. -/
@[megatheorem_corollary]
theorem combinatorialMESMorphism_swap (d : ℕ) (hd : 1 ≤ d) (a b : Fin d → ℕ) :
    cmesGenCoeff combinatorialMESMorphism d a b = cmesSwapGenCoeff combinatorialMESMorphism d a b :=
  isCombinatorialMESMorphism_combinatorialMESMorphism.swap d hd a b

/-- On every nonempty bi-word $u$, `combinatorialMESMorphism (ofBiWord u)` agrees with
`biBracket u` modulo `biBracketWeightFiltration (biWordWeight u - 1)`. -/
@[megatheorem_corollary]
theorem combinatorialMESMorphism_leading_biBracket (u : List (ℕ+ × ℕ)) (hu : u ≠ []) :
    combinatorialMESMorphism (ofBiWord u) - biBracket u ∈
      biBracketWeightFiltration (biWordWeight u - 1) :=
  isCombinatorialMESMorphism_combinatorialMESMorphism.leading_biBracket u hu

/-- On every nonempty positive word $w$, `combinatorialMESMorphism (ofBiWord (w.map (·, 0)))`
agrees with `bracket w` modulo `bracketWeightFiltration (posWordWeight w - 1)`. -/
@[megatheorem_corollary]
theorem combinatorialMESMorphism_leading_bracket (w : List ℕ+) (hw : w ≠ []) :
    combinatorialMESMorphism (ofBiWord (w.map (·, 0))) - bracket w ∈
      bracketWeightFiltration (posWordWeight w - 1) :=
  isCombinatorialMESMorphism_combinatorialMESMorphism.leading_bracket w hw

/-- The $\mathbb{Q}$-linear span of the combinatorial multiple Eisenstein series
$\{G_{\mathrm{cmes}}(y_{k_1, 0} \cdots y_{k_d, 0})\}$ equals `bracketSpan`. -/
@[megatheorem_corollary]
theorem span_range_combinatorialMESMorphism_zero_eq_bracketSpan :
    Submodule.span ℚ
        (Set.range fun w : List ℕ+ ↦ combinatorialMESMorphism (ofBiWord (w.map (·, 0)))) =
      bracketSpan :=
  isCombinatorialMESMorphism_combinatorialMESMorphism.bracket_span_eq

end PaperLib.MultipleZeta
