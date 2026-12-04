/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Defs
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Operations
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.DiscreteQuotient
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.LocallyProfinite
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Archimedean
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Criteria
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.AdelicGroups

/-!
# $D$-Sequences, $D'$-Sequences, and $D''$-Sequences in Locally Compact Abelian Groups

This module re-exports the complete foundation for $D$-sequences, $D'$-sequences, and
$D''$-sequences on Hausdorff locally compact groups (both multiplicative and additive) together
with structural permanence theorems, discrete-quotient transfer, existence criteria,
first-countability obstructions, and concrete instantiations on all adelic and idelic locally
compact abelian groups of a number field, following Hewitt–Ross (*Abstract Harmonic Analysis II*,
Chapter XI, §44.50) and Edwards–Hewitt (1965).

## Architecture

- `PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Defs`: core definitions
  (`MeasureTheory.IsDSequence`, `MeasureTheory.IsBorelDSequence`, `MeasureTheory.IsOpenDSequence`,
  `MeasureTheory.IsSymmetricDSequence`, `MeasureTheory.IsDPrimeSequence`,
  `MeasureTheory.IsDDoublePrimeSequence`, and their `@[to_additive]` counterparts), scaling and
  Haar-measure independence, subsequence/shift permanence, `Multiplicative`-tag bridging, and
  benchmark witnesses on $\mathbb{R}$.
- `PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Operations`: functorial permanence under
  continuous group isomorphisms (`ContinuousMulEquiv`), binary and finite direct products, and
  open subgroups (`OpenSubgroup`).
- `PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.DiscreteQuotient`: Lusin–Suslin Borel image
  theorem on second-countable locally compact Hausdorff spaces, canonical quotient Haar measure
  `MeasureTheory.quotientHaarMeasure` for discrete normal subgroups without compactness of $G/H$,
  local measure identity $\mu_G(q^{-1}(A) \cap E) = \mu_{G/H}(A)$ and its outer-measure extension,
  and exact bidirectional transfer of Borel $D$-, $D'$-, and $D''$-sequences between $G$ and
  $G/H$.
- `PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.LocallyProfinite`: compact open subgroup
  sequences, van Dantzig's theorem, first-countable locally profinite groups, discrete groups,
  nonarchimedean local fields $K$ and $K^\times$, and finite adeles/ideles
  `FiniteAdeleRing (𝓞 K) K`, `(FiniteAdeleRing (𝓞 K) K)ˣ`, and $S$-integral finite ideles.
- `PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Archimedean`: finite-dimensional real normed
  spaces, positive reals `ℝ≥0ˣ`, real units `ℝˣ`, `AddCircle T`, `Circle`, complex units `ℂˣ`, and
  archimedean completions `w.Completion`, `(w.Completion)ˣ`, and `completionUnitSphere w`.
- `PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Criteria`: tail shrinking, precompactness,
  trivial intersection, measure convergence to $\mu(\{1\})$ (and to $0$ in non-discrete groups),
  first-countability obstructions with sharp uncountable-product witnesses (`ℝ → ZMod 2`), local
  Euclidean-by-locally-profinite criteria, discrete quotients, split extensions and modulated
  abelian groups, and elementary locally compact abelian groups.
- `PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.AdelicGroups`: open symmetric $D'$- and
  $D''$-sequences for arbitrary Haar measures on `AdeleRing (𝓞 K) K`,
  `AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K`, `IdeleGroup (𝓞 K) K`,
  `(ideleNorm (K := K)).ker`, `IdeleClassGroup (𝓞 K) K`, `IdeleClassGroup.normOne K`,
  $S$-ideles, norm-$1$ $S$-ideles, $S$-idele class groups, norm-$1$ $S$-idele class groups,
  truncated $S$-ideles $J_{K,S}$, and norm-$1$ truncated $S$-ideles $J_{K,S}^1$.

## Main declarations

- `MeasureTheory.exists_open_symmetric_isDPrimeSequence_of_rat_ideleClassGroup`: concrete
  non-vacuity witness on the idele class group $C_{\mathbb{Q}}$ of $\mathbb{Q}$.
- `MeasureTheory.exists_open_symmetric_isDPrimeSequence_of_rat_ideleClassGroup_normOne`: concrete
  non-vacuity witness on the compact norm-$1$ idele class group $C_{\mathbb{Q}}^1$ of $\mathbb{Q}$.

## References

- E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis II*, Springer, 1970, Chapter XI, §44.50.
- R. E. Edwards and E. Hewitt, *Pointwise limits for sequences of convolution operators*,
  Acta Math. **113** (1965), 181–218.
- J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter VI, §1.
-/

@[expose] public section

open MeasureTheory NumberField TauCeti.GlobalNumberFields
open scoped NumberField Pointwise

namespace MeasureTheory

/-- Concrete intended-domain witness: the idele class group $C_{\mathbb{Q}}$ of $\mathbb{Q}$,
equipped with its Borel $\sigma$-algebra and canonical Haar measure, admits an open symmetric
$D'$-sequence. -/
theorem exists_open_symmetric_isDPrimeSequence_of_rat_ideleClassGroup :
    let _ : MeasurableSpace (IdeleClassGroup (𝓞 ℚ) ℚ) := borel _
    let _ : BorelSpace (IdeleClassGroup (𝓞 ℚ) ℚ) := ⟨rfl⟩
    ∃ U : ℕ → Set (IdeleClassGroup (𝓞 ℚ) ℚ),
      IsDPrimeSequence (Measure.haar : Measure (IdeleClassGroup (𝓞 ℚ) ℚ)) U ∧
        (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  let _ : MeasurableSpace (IdeleClassGroup (𝓞 ℚ) ℚ) := borel _
  let _ : BorelSpace (IdeleClassGroup (𝓞 ℚ) ℚ) := ⟨rfl⟩
  exact exists_open_symmetric_isDPrimeSequence_ideleClassGroup ℚ Measure.haar

/-- Concrete intended-domain witness: the compact norm-$1$ idele class group $C_{\mathbb{Q}}^1$
of $\mathbb{Q}$, equipped with its Borel $\sigma$-algebra and canonical Haar measure, admits an
open symmetric $D'$-sequence. -/
theorem exists_open_symmetric_isDPrimeSequence_of_rat_ideleClassGroup_normOne :
    let _ : MeasurableSpace (IdeleClassGroup.normOne ℚ) := borel _
    let _ : BorelSpace (IdeleClassGroup.normOne ℚ) := ⟨rfl⟩
    let _ : LocallyCompactSpace (IdeleClassGroup.normOne ℚ) :=
      (IdeleClassGroup.isClosed_normOne ℚ).locallyCompactSpace
    ∃ U : ℕ → Set (IdeleClassGroup.normOne ℚ),
      IsDPrimeSequence (Measure.haar : Measure (IdeleClassGroup.normOne ℚ)) U ∧
        (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  let _ : MeasurableSpace (IdeleClassGroup.normOne ℚ) := borel _
  let _ : BorelSpace (IdeleClassGroup.normOne ℚ) := ⟨rfl⟩
  let _ : LocallyCompactSpace (IdeleClassGroup.normOne ℚ) :=
    (IdeleClassGroup.isClosed_normOne ℚ).locallyCompactSpace
  exact exists_open_symmetric_isDPrimeSequence_ideleClassGroup_normOne ℚ Measure.haar

end MeasureTheory
