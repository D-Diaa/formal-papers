module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Symbol

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Kodaira Fibres, Ogg--Saito Valuations, and the Shioda--Tate Formula

This module extends `TauCeti.ReductionSymbol` (`.I 0` for $\mathrm{I}_0$, `.I (n + 1)` for
$\mathrm{I}_{n+1}$, `.IStar 0` for $\mathrm{I}_0^*$, and `.IStar (n + 1)` for $\mathrm{I}_{n+1}^*$)
with Kodaira fibre predicates and numerical invariants, ADE local Shioda height weights, Ogg--Saito
conductor and discriminant valuation formulas, Tate valuation triple and $(v_\Delta, v_j)$
classifiers, multiset Shioda--Tate Picard number formulas on `WeierstrassCurve`, and rational
Gram-determinant rank bounds on finitely generated abelian groups and Mordell--Weil groups.

## Main definitions

* `PaperLib.ReductionSymbol.IsSmooth`, `IsSingular`, `IsMultiplicative`, `IsAdditive`,
  `IsNonReduced`, `IsReduced`, `IsReducible`: Kodaira reduction-type and reducibility predicates.
* `PaperLib.ReductionSymbol.rootLatticeRank`, `eulerNumber`, `simpleComponentCount`,
  `rootDeterminant`, `shiodaLocalWeight`: ADE root-lattice, Euler, and Shioda height invariants.
* `PaperLib.ReductionSymbol.tameConductorExponent`, `conductorExponent`, `discriminantValuation`,
  `MatchesValuationTriple`, `ofValuationTriple`, `ofDiscJOrder`: Ogg--Saito and Tate classifiers.
* `PaperLib.ReductionSymbol.totalEulerNumber`, `totalRootLatticeRank`, `trivialLatticeRank`,
  `shiodaTatePicardNumber`, `IsRationalSurfaceConfig`, `IsK3SurfaceConfig`,
  `shiodaTateQuotientAddEquiv`, `PaperLib.WeierstrassCurve.ellipticSurfacePicardNumber`:
  Shioda--Tate multiset invariants and elliptic surface Picard number.

## Main results

* `PaperLib.ReductionSymbol.eulerNumber_eq_rootLatticeRank_add_tameConductorExponent`,
  `discriminantValuation_eq_eulerNumber_add`, `matchesValuationTriple_ofValuationTriple`,
  `ofValuationTriple_eq_of_matchesValuationTriple`, `ofDiscJOrder_eq_of_matchesValuationTriple`:
  Ogg--Saito conductor-discriminant relations and uniqueness/completeness of Tate classifiers.
* `PaperLib.ReductionSymbol.finrank_int_eq_add_of_surjective`,
  `PaperLib.WeierstrassCurve.finrank_int_eq_ellipticSurfacePicardNumber`:
  Shioda--Tate rank additivity.
* `PaperLib.AddCommGroup.linearIndependent_int_of_gram_det_ne_zero`,
  `PaperLib.AddCommGroup.card_le_finrank_int_of_gram_det_ne_zero`,
  `PaperLib.AddCommGroup.card_le_finrank_int_of_gram_det_ne_zero_fg`,
  `PaperLib.WeierstrassCurve.card_le_finrank_point_of_gram_det_ne_zero`,
  `PaperLib.WeierstrassCurve.card_le_finrank_point_of_gram_det_ne_zero_fg`:
  rational Gram-determinant rank bounds.

## References

* K. Kodaira, "On Compact Analytic Surfaces: II", *Annals of Mathematics* (1963),
  DOI 10.2307/1970131.
* J. Tate, "Algorithm for determining the type of a singular fiber in an elliptic pencil",
  *Lecture Notes in Mathematics* (1975), DOI 10.1007/bfb0097582.
* T. Shioda, "On the Mordell-Weil Lattices",
  *Commentarii Mathematici Universitatis Sancti Pauli* (1990).
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Springer (1994),
  DOI 10.1007/978-1-4612-0851-8.
* W. P. Barth, K. Hulek, C. A. M. Peters, and A. Van de Ven, *Compact Complex Surfaces*,
  Springer (2004), DOI 10.1007/978-3-642-57739-0.
-/

public section

namespace PaperLib.ReductionSymbol

open TauCeti
open TauCeti.ReductionSymbol

section KodairaInvariants

/-- Distinctness of `.I 0` and `.II` makes `TauCeti.ReductionSymbol` nontrivial. -/
scoped instance instNontrivial : Nontrivial ReductionSymbol :=
  ⟨⟨.I 0, .II, nofun⟩⟩

/-- A Kodaira reduction symbol is smooth (`IsSmooth`) when it equals `.I 0` ($\mathrm{I}_0$). -/
@[expose] def IsSmooth (s : ReductionSymbol) : Prop := s = .I 0

/-- Unfolding characterization of `IsSmooth`. -/
@[simp, grind =] theorem isSmooth_iff (s : ReductionSymbol) : IsSmooth s ↔ s = .I 0 := Iff.rfl

/-- A Kodaira reduction symbol is singular (`IsSingular`) when it is not `.I 0`. -/
@[expose] def IsSingular (s : ReductionSymbol) : Prop := s ≠ .I 0

/-- Unfolding characterization of `IsSingular`. -/
@[simp, grind =] theorem isSingular_iff (s : ReductionSymbol) : IsSingular s ↔ s ≠ .I 0 := Iff.rfl

/-- Multiplicative reduction (`IsMultiplicative`): symbols `.I (n + 1)` ($\mathrm{I}_{n+1}$). -/
@[expose] def IsMultiplicative : ReductionSymbol → Prop | .I (_ + 1) => True | _ => False

/-- Existential characterization of multiplicative reduction symbols. -/
@[grind =] theorem isMultiplicative_iff (s : ReductionSymbol) :
    IsMultiplicative s ↔ ∃ n : ℕ, s = .I (n + 1) := by
  cases s with | I m => cases m <;> simp [IsMultiplicative] | _ => simp [IsMultiplicative]

/-- Along `.I n`, `IsMultiplicative (I n)` holds if and only if `0 < n`. -/
@[simp, grind =] theorem isMultiplicative_I (n : ℕ) : IsMultiplicative (I n) ↔ 0 < n := by
  cases n <;> simp [IsMultiplicative]

/-- The Kodaira symbol `.II` is not multiplicative. -/
@[simp, grind .] theorem not_isMultiplicative_II : ¬ IsMultiplicative .II := not_false

/-- The Kodaira symbol `.III` is not multiplicative. -/
@[simp, grind .] theorem not_isMultiplicative_III : ¬ IsMultiplicative .III := not_false

/-- The Kodaira symbol `.IV` is not multiplicative. -/
@[simp, grind .] theorem not_isMultiplicative_IV : ¬ IsMultiplicative .IV := not_false

/-- Every Kodaira symbol `.IStar n` is not multiplicative. -/
@[simp, grind .] theorem not_isMultiplicative_IStar (n : ℕ) : ¬ IsMultiplicative (IStar n) :=
  not_false

/-- The Kodaira symbol `.IVStar` is not multiplicative. -/
@[simp, grind .] theorem not_isMultiplicative_IVStar : ¬ IsMultiplicative .IVStar := not_false

/-- The Kodaira symbol `.IIIStar` is not multiplicative. -/
@[simp, grind .] theorem not_isMultiplicative_IIIStar : ¬ IsMultiplicative .IIIStar := not_false

/-- The Kodaira symbol `.IIStar` is not multiplicative. -/
@[simp, grind .] theorem not_isMultiplicative_IIStar : ¬ IsMultiplicative .IIStar := not_false

/-- Additive reduction (`IsAdditive`): symbols outside the `.I n` family. -/
@[expose] def IsAdditive : ReductionSymbol → Prop | .I _ => False | _ => True

/-- Universal characterization of additive reduction symbols. -/
@[grind =] theorem isAdditive_iff (s : ReductionSymbol) :
    IsAdditive s ↔ ∀ n : ℕ, s ≠ .I n := by cases s <;> simp [IsAdditive]

/-- No Kodaira symbol `.I n` in the $\mathrm{I}_n$ series has additive reduction. -/
@[simp, grind .] theorem not_isAdditive_I (n : ℕ) : ¬ IsAdditive (I n) := not_false

/-- The Kodaira symbol `.II` has additive reduction. -/
@[simp, grind .] theorem isAdditive_II : IsAdditive .II := trivial

/-- The Kodaira symbol `.III` has additive reduction. -/
@[simp, grind .] theorem isAdditive_III : IsAdditive .III := trivial

/-- The Kodaira symbol `.IV` has additive reduction. -/
@[simp, grind .] theorem isAdditive_IV : IsAdditive .IV := trivial

/-- Every symbol `.IStar n` in the $\mathrm{I}_n^*$ series has additive reduction. -/
@[simp, grind .] theorem isAdditive_IStar (n : ℕ) : IsAdditive (IStar n) := trivial

/-- The Kodaira symbol `.IVStar` has additive reduction. -/
@[simp, grind .] theorem isAdditive_IVStar : IsAdditive .IVStar := trivial

/-- The Kodaira symbol `.IIIStar` has additive reduction. -/
@[simp, grind .] theorem isAdditive_IIIStar : IsAdditive .IIIStar := trivial

/-- The Kodaira symbol `.IIStar` has additive reduction. -/
@[simp, grind .] theorem isAdditive_IIStar : IsAdditive .IIStar := trivial

/-- Non-reduced Kodaira symbols (`IsNonReduced`): `.IStar n`, `.IVStar`, `.IIIStar`, `.IIStar`. -/
@[expose] def IsNonReduced : ReductionSymbol → Prop
  | .IStar _ | .IVStar | .IIIStar | .IIStar => True | _ => False

/-- Disjunctive characterization of non-reduced Kodaira symbols. -/
@[grind =] theorem isNonReduced_iff (s : ReductionSymbol) :
    IsNonReduced s ↔ (∃ n : ℕ, s = .IStar n) ∨ s = .IVStar ∨ s = .IIIStar ∨ s = .IIStar := by
  cases s <;> simp [IsNonReduced]

/-- No Kodaira symbol `.I n` in the $\mathrm{I}_n$ series is non-reduced. -/
@[simp, grind .] theorem not_isNonReduced_I (n : ℕ) : ¬ IsNonReduced (I n) := not_false

/-- The Kodaira symbol `.II` is not non-reduced. -/
@[simp, grind .] theorem not_isNonReduced_II : ¬ IsNonReduced .II := not_false

/-- The Kodaira symbol `.III` is not non-reduced. -/
@[simp, grind .] theorem not_isNonReduced_III : ¬ IsNonReduced .III := not_false

/-- The Kodaira symbol `.IV` is not non-reduced. -/
@[simp, grind .] theorem not_isNonReduced_IV : ¬ IsNonReduced .IV := not_false

/-- Every symbol `.IStar n` in the $\mathrm{I}_n^*$ series is non-reduced. -/
@[simp, grind .] theorem isNonReduced_IStar (n : ℕ) : IsNonReduced (IStar n) := trivial

/-- The Kodaira symbol `.IVStar` is non-reduced. -/
@[simp, grind .] theorem isNonReduced_IVStar : IsNonReduced .IVStar := trivial

/-- The Kodaira symbol `.IIIStar` is non-reduced. -/
@[simp, grind .] theorem isNonReduced_IIIStar : IsNonReduced .IIIStar := trivial

/-- The Kodaira symbol `.IIStar` is non-reduced. -/
@[simp, grind .] theorem isNonReduced_IIStar : IsNonReduced .IIStar := trivial

/-- Reduced Kodaira symbols (`IsReduced`): all geometric components have multiplicity $1$. -/
@[expose] def IsReduced (s : ReductionSymbol) : Prop := ¬ IsNonReduced s

/-- Definitional unfolding of `IsReduced` as the negation of `IsNonReduced`. -/
theorem isReduced_def (s : ReductionSymbol) : IsReduced s ↔ ¬ IsNonReduced s := Iff.rfl

/-- Disjunctive characterization of reduced Kodaira symbols. -/
@[grind =] theorem isReduced_iff (s : ReductionSymbol) :
    IsReduced s ↔ (∃ n : ℕ, s = .I n) ∨ s = .II ∨ s = .III ∨ s = .IV := by
  cases s <;> simp [IsReduced, IsNonReduced]

/-- Every symbol `.I n` in the $\mathrm{I}_n$ series is reduced. -/
@[simp, grind .] theorem isReduced_I (n : ℕ) : IsReduced (I n) := not_isNonReduced_I n

/-- The Kodaira symbol `.II` is reduced. -/
@[simp, grind .] theorem isReduced_II : IsReduced .II := not_isNonReduced_II

/-- The Kodaira symbol `.III` is reduced. -/
@[simp, grind .] theorem isReduced_III : IsReduced .III := not_isNonReduced_III

/-- The Kodaira symbol `.IV` is reduced. -/
@[simp, grind .] theorem isReduced_IV : IsReduced .IV := not_isNonReduced_IV

/-- No Kodaira symbol `.IStar n` in the $\mathrm{I}_n^*$ series is reduced. -/
@[simp, grind .] theorem not_isReduced_IStar (n : ℕ) : ¬ IsReduced (IStar n) :=
  not_not.mpr (isNonReduced_IStar n)

/-- The Kodaira symbol `.IVStar` is not reduced. -/
@[simp, grind .] theorem not_isReduced_IVStar : ¬ IsReduced .IVStar :=
  not_not.mpr isNonReduced_IVStar

/-- The Kodaira symbol `.IIIStar` is not reduced. -/
@[simp, grind .] theorem not_isReduced_IIIStar : ¬ IsReduced .IIIStar :=
  not_not.mpr isNonReduced_IIIStar

/-- The Kodaira symbol `.IIStar` is not reduced. -/
@[simp, grind .] theorem not_isReduced_IIStar : ¬ IsReduced .IIStar :=
  not_not.mpr isNonReduced_IIStar

/-- A Kodaira reduction symbol is reducible (`IsReducible`) when `2 ≤ s.componentCount`. -/
@[expose] def IsReducible (s : ReductionSymbol) : Prop := 2 ≤ s.componentCount

/-- Unfolding characterization of `IsReducible`. -/
@[simp, grind =] theorem isReducible_iff (s : ReductionSymbol) :
    IsReducible s ↔ 2 ≤ s.componentCount := Iff.rfl

/-- Rank $r(s) = m(s) - 1$ of the local ADE root lattice of non-identity fibre components. -/
@[expose] def rootLatticeRank : ReductionSymbol → ℕ
  | .I n => n - 1 | .II => 0 | .III => 1 | .IV => 2
  | .IStar n => n + 4 | .IVStar => 6 | .IIIStar => 7 | .IIStar => 8

/-- Definitional pattern-matching formula for `rootLatticeRank`. -/
theorem rootLatticeRank_def (s : ReductionSymbol) :
    rootLatticeRank s = match s with
      | .I n => n - 1 | .II => 0 | .III => 1 | .IV => 2
      | .IStar n => n + 4 | .IVStar => 6 | .IIIStar => 7 | .IIStar => 8 := rfl

/-- Root-lattice rank of `.I n` is `n - 1`. -/
@[simp, grind =] theorem rootLatticeRank_I (n : ℕ) : rootLatticeRank (I n) = n - 1 := rfl

/-- Root-lattice rank of `.II` is `0`. -/
@[simp, grind =] theorem rootLatticeRank_II : rootLatticeRank .II = 0 := rfl

/-- Root-lattice rank of `.III` is `1`. -/
@[simp, grind =] theorem rootLatticeRank_III : rootLatticeRank .III = 1 := rfl

/-- Root-lattice rank of `.IV` is `2`. -/
@[simp, grind =] theorem rootLatticeRank_IV : rootLatticeRank .IV = 2 := rfl

/-- Root-lattice rank of `.IStar n` is `n + 4`. -/
@[simp, grind =] theorem rootLatticeRank_IStar (n : ℕ) : rootLatticeRank (IStar n) = n + 4 := rfl

/-- Root-lattice rank of `.IVStar` is `6`. -/
@[simp, grind =] theorem rootLatticeRank_IVStar : rootLatticeRank .IVStar = 6 := rfl

/-- Root-lattice rank of `.IIIStar` is `7`. -/
@[simp, grind =] theorem rootLatticeRank_IIIStar : rootLatticeRank .IIIStar = 7 := rfl

/-- Root-lattice rank of `.IIStar` is `8`. -/
@[simp, grind =] theorem rootLatticeRank_IIStar : rootLatticeRank .IIStar = 8 := rfl

/-- For every reduction symbol `s`, the root-lattice rank satisfies $r(s) + 1 = m(s)$. -/
@[simp, grind =] theorem rootLatticeRank_add_one_eq_componentCount (s : ReductionSymbol) :
    rootLatticeRank s + 1 = s.componentCount := by
  cases s with | I n => cases n <;> simp | _ => simp

/-- For every reduction symbol `s`, $r(s) = m(s) - 1$. -/
theorem rootLatticeRank_eq_componentCount_sub_one (s : ReductionSymbol) :
    rootLatticeRank s = s.componentCount - 1 := by
  have h := rootLatticeRank_add_one_eq_componentCount s; omega

/-- The root-lattice rank vanishes if and only if `s` is `.I 0`, `.I 1`, or `.II`. -/
theorem rootLatticeRank_eq_zero_iff (s : ReductionSymbol) :
    rootLatticeRank s = 0 ↔ s = .I 0 ∨ s = .I 1 ∨ s = .II := by
  cases s with
  | I n => cases n with | zero => simp | succ m => cases m <;> simp
  | _ => simp

/-- Topological Euler characteristic $e(s)$ of a Kodaira fibre with symbol `s`. -/
@[expose] def eulerNumber : ReductionSymbol → ℕ
  | .I n => n | .II => 2 | .III => 3 | .IV => 4
  | .IStar n => n + 6 | .IVStar => 8 | .IIIStar => 9 | .IIStar => 10

/-- Definitional pattern-matching formula for `eulerNumber`. -/
theorem eulerNumber_def (s : ReductionSymbol) :
    eulerNumber s = match s with
      | .I n => n | .II => 2 | .III => 3 | .IV => 4
      | .IStar n => n + 6 | .IVStar => 8 | .IIIStar => 9 | .IIStar => 10 := rfl

/-- Topological Euler number of `.I n` is `n`. -/
@[simp, grind =] theorem eulerNumber_I (n : ℕ) : eulerNumber (I n) = n := rfl

/-- Topological Euler number of `.II` is `2`. -/
@[simp, grind =] theorem eulerNumber_II : eulerNumber .II = 2 := rfl

/-- Topological Euler number of `.III` is `3`. -/
@[simp, grind =] theorem eulerNumber_III : eulerNumber .III = 3 := rfl

/-- Topological Euler number of `.IV` is `4`. -/
@[simp, grind =] theorem eulerNumber_IV : eulerNumber .IV = 4 := rfl

/-- Topological Euler number of `.IStar n` is `n + 6`. -/
@[simp, grind =] theorem eulerNumber_IStar (n : ℕ) : eulerNumber (IStar n) = n + 6 := rfl

/-- Topological Euler number of `.IVStar` is `8`. -/
@[simp, grind =] theorem eulerNumber_IVStar : eulerNumber .IVStar = 8 := rfl

/-- Topological Euler number of `.IIIStar` is `9`. -/
@[simp, grind =] theorem eulerNumber_IIIStar : eulerNumber .IIIStar = 9 := rfl

/-- Topological Euler number of `.IIStar` is `10`. -/
@[simp, grind =] theorem eulerNumber_IIStar : eulerNumber .IIStar = 10 := rfl

/-- The topological Euler characteristic vanishes if and only if `s = .I 0`. -/
@[simp, grind =] theorem eulerNumber_eq_zero_iff (s : ReductionSymbol) :
    eulerNumber s = 0 ↔ s = .I 0 := by cases s <;> simp

/-- The topological Euler characteristic is positive if and only if `s` is singular. -/
theorem eulerNumber_pos_iff_isSingular (s : ReductionSymbol) :
    0 < eulerNumber s ↔ IsSingular s := by
  rw [Nat.pos_iff_ne_zero, ne_eq, eulerNumber_eq_zero_iff, isSingular_iff]

/-- For every reduction symbol `s`, the root-lattice rank is at most the Euler number. -/
theorem rootLatticeRank_le_eulerNumber (s : ReductionSymbol) :
    rootLatticeRank s ≤ eulerNumber s := by cases s <;> simp

/-- For every singular reduction symbol `s`, the component count is at most the Euler number. -/
theorem componentCount_le_eulerNumber_of_isSingular {s : ReductionSymbol} (hs : IsSingular s) :
    s.componentCount ≤ eulerNumber s := by
  cases s with | I n => cases n <;> simp at hs ⊢ | _ => simp

/-- Number of simple (multiplicity-$1$) geometric components of a Kodaira fibre `s`. -/
@[expose] def simpleComponentCount : ReductionSymbol → ℕ
  | .I n => max 1 n | .II => 1 | .III => 2 | .IV => 3
  | .IStar _ => 4 | .IVStar => 3 | .IIIStar => 2 | .IIStar => 1

/-- Definitional pattern-matching formula for `simpleComponentCount`. -/
theorem simpleComponentCount_def (s : ReductionSymbol) :
    simpleComponentCount s = match s with
      | .I n => max 1 n | .II => 1 | .III => 2 | .IV => 3
      | .IStar _ => 4 | .IVStar => 3 | .IIIStar => 2 | .IIStar => 1 := rfl

/-- Simple component count of `.I n` is `max 1 n`. -/
@[simp, grind =] theorem simpleComponentCount_I (n : ℕ) :
    simpleComponentCount (I n) = max 1 n := rfl

/-- Simple component count of `.II` is `1`. -/
@[simp, grind =] theorem simpleComponentCount_II : simpleComponentCount .II = 1 := rfl

/-- Simple component count of `.III` is `2`. -/
@[simp, grind =] theorem simpleComponentCount_III : simpleComponentCount .III = 2 := rfl

/-- Simple component count of `.IV` is `3`. -/
@[simp, grind =] theorem simpleComponentCount_IV : simpleComponentCount .IV = 3 := rfl

/-- Simple component count of `.IStar n` is `4`. -/
@[simp, grind =] theorem simpleComponentCount_IStar (n : ℕ) :
    simpleComponentCount (IStar n) = 4 := rfl

/-- Simple component count of `.IVStar` is `3`. -/
@[simp, grind =] theorem simpleComponentCount_IVStar : simpleComponentCount .IVStar = 3 := rfl

/-- Simple component count of `.IIIStar` is `2`. -/
@[simp, grind =] theorem simpleComponentCount_IIIStar : simpleComponentCount .IIIStar = 2 := rfl

/-- Simple component count of `.IIStar` is `1`. -/
@[simp, grind =] theorem simpleComponentCount_IIStar : simpleComponentCount .IIStar = 1 := rfl

/-- Absolute Gram determinant of the local ADE root lattice attached to a Kodaira fibre `s`. -/
@[expose] def rootDeterminant : ReductionSymbol → ℕ
  | .I n => max 1 n | .II => 1 | .III => 2 | .IV => 3
  | .IStar _ => 4 | .IVStar => 3 | .IIIStar => 2 | .IIStar => 1

/-- Definitional pattern-matching formula for `rootDeterminant`. -/
theorem rootDeterminant_def (s : ReductionSymbol) :
    rootDeterminant s = match s with
      | .I n => max 1 n | .II => 1 | .III => 2 | .IV => 3
      | .IStar _ => 4 | .IVStar => 3 | .IIIStar => 2 | .IIStar => 1 := rfl

/-- The ADE root-lattice determinant equals the simple component count. -/
@[simp, grind =] theorem rootDeterminant_eq_simpleComponentCount (s : ReductionSymbol) :
    rootDeterminant s = simpleComponentCount s := by cases s <;> rfl

/-- Every Kodaira fibre has at least one simple component. -/
theorem one_le_simpleComponentCount (s : ReductionSymbol) : 1 ≤ simpleComponentCount s := by
  cases s <;> simp

/-- The number of simple components never exceeds the total component count. -/
theorem simpleComponentCount_le_componentCount (s : ReductionSymbol) :
    simpleComponentCount s ≤ s.componentCount := by cases s <;> simp

/-- The ADE root-lattice determinant is at least $1$. -/
theorem one_le_rootDeterminant (s : ReductionSymbol) : 1 ≤ rootDeterminant s := by
  rw [rootDeterminant_eq_simpleComponentCount]; exact one_le_simpleComponentCount s

/-- The ADE root-lattice determinant never exceeds the total component count. -/
theorem rootDeterminant_le_componentCount (s : ReductionSymbol) :
    rootDeterminant s ≤ s.componentCount := by
  rw [rootDeterminant_eq_simpleComponentCount]; exact simpleComponentCount_le_componentCount s

/-- Every Kodaira symbol is smooth, multiplicative, or additive. -/
theorem isSmooth_or_isMultiplicative_or_isAdditive (s : ReductionSymbol) :
    IsSmooth s ∨ IsMultiplicative s ∨ IsAdditive s := by
  cases s with | I n => cases n <;> simp | _ => simp

/-- No Kodaira symbol is simultaneously smooth and multiplicative. -/
theorem not_isSmooth_and_isMultiplicative (s : ReductionSymbol) :
    ¬ (IsSmooth s ∧ IsMultiplicative s) := by rintro ⟨rfl, hm⟩; simp at hm

/-- No Kodaira symbol is simultaneously smooth and additive. -/
theorem not_isSmooth_and_isAdditive (s : ReductionSymbol) : ¬ (IsSmooth s ∧ IsAdditive s) := by
  rintro ⟨rfl, ha⟩; exact (isAdditive_iff (.I 0)).mp ha 0 rfl

/-- No Kodaira symbol is simultaneously multiplicative and additive. -/
theorem not_isMultiplicative_and_isAdditive (s : ReductionSymbol) :
    ¬ (IsMultiplicative s ∧ IsAdditive s) := by
  rintro ⟨hm, ha⟩; obtain ⟨n, rfl⟩ := (isMultiplicative_iff s).mp hm
  exact (isAdditive_iff (.I (n + 1))).mp ha (n + 1) rfl

/-- A Kodaira symbol is singular if and only if it is multiplicative or additive. -/
theorem isSingular_iff_isMultiplicative_or_isAdditive (s : ReductionSymbol) :
    IsSingular s ↔ IsMultiplicative s ∨ IsAdditive s := by
  cases s with | I n => cases n <;> simp | _ => simp

/-- A Kodaira fibre is irreducible (`¬ IsReducible s`) iff `s` is `.I 0`, `.I 1`, or `.II`. -/
theorem not_isReducible_iff (s : ReductionSymbol) :
    ¬ IsReducible s ↔ s = .I 0 ∨ s = .I 1 ∨ s = .II := by
  rw [isReducible_iff, ← rootLatticeRank_add_one_eq_componentCount]
  have : ¬ 2 ≤ rootLatticeRank s + 1 ↔ rootLatticeRank s = 0 := by omega
  rw [this, rootLatticeRank_eq_zero_iff]

/-- Every non-reduced Kodaira fibre has at least $5$ irreducible components. -/
theorem five_le_componentCount_of_isNonReduced {s : ReductionSymbol} (hs : IsNonReduced s) :
    5 ≤ s.componentCount := by cases s <;> simp at hs ⊢

/-- Every non-reduced Kodaira fibre has root-lattice rank at least $4$. -/
theorem four_le_rootLatticeRank_of_isNonReduced {s : ReductionSymbol} (hs : IsNonReduced s) :
    4 ≤ rootLatticeRank s := by cases s <;> simp at hs ⊢

/-- Every non-reduced Kodaira fibre has topological Euler number at least $6$. -/
theorem six_le_eulerNumber_of_isNonReduced {s : ReductionSymbol} (hs : IsNonReduced s) :
    6 ≤ eulerNumber s := by cases s <;> simp at hs ⊢

/-- Among non-reduced Kodaira fibres, the Euler number equals $6$ iff `s = .IStar 0`. -/
theorem eulerNumber_eq_six_iff_of_isNonReduced {s : ReductionSymbol} (hs : IsNonReduced s) :
    eulerNumber s = 6 ↔ s = .IStar 0 := by cases s <;> simp at hs ⊢

/-- Along `.I n`, `IsSmooth (I n)` holds if and only if `n = 0`. -/
theorem isSmooth_I_iff (n : ℕ) : IsSmooth (I n) ↔ n = 0 := by simp

/-- Along `.I n`, `IsMultiplicative (I n)` holds if and only if `1 ≤ n`. -/
theorem isMultiplicative_I_iff (n : ℕ) : IsMultiplicative (I n) ↔ 1 ≤ n := by cases n <;> simp

end KodairaInvariants

section ShiodaLocalWeights

/-- Diagonal local Shioda height weight $c(s, k, w) \in \mathbb{Q}$ attached to a Kodaira symbol
`s`, unoriented local singularity index $k \in \mathbb{N}$, and $3$-division valuation
$w \in \mathbb{N} \cup \{\infty\}$ (distinguishing near $w \le 4$ from far $w > 4$ components on
$\mathrm{I}_{n+1}^*$). -/
@[expose] def shiodaLocalWeight : ReductionSymbol → ℕ → WithTop ℕ → ℚ
  | .I 0, _, _ | .II, _, _ | .IIStar, _, _ => 0
  | .I (n + 1), k, _ =>
    let j := min k ((n + 1) / 2); ((j : ℚ) * ((n + 1 : ℚ) - (j : ℚ))) / (n + 1 : ℚ)
  | .III, k, _ => if k = 0 then 0 else 1 / 2
  | .IV, k, _ => if k = 0 then 0 else 2 / 3
  | .IStar 0, k, _ => if k = 0 then 0 else 1
  | .IStar (n + 1), k, w => if k = 0 then 0 else if w ≤ 4 then 1 else ((n + 5 : ℚ) / 4)
  | .IVStar, k, _ => if k = 0 then 0 else 4 / 3
  | .IIIStar, k, _ => if k = 0 then 0 else 3 / 2

/-- Definitional pattern-matching formula for `shiodaLocalWeight`. -/
theorem shiodaLocalWeight_def (s : ReductionSymbol) (k : ℕ) (w : WithTop ℕ) :
    shiodaLocalWeight s k w = match s with
      | .I 0 | .II | .IIStar => 0
      | .I (n + 1) =>
        let j := min k ((n + 1) / 2); ((j : ℚ) * ((n + 1 : ℚ) - (j : ℚ))) / (n + 1 : ℚ)
      | .III => if k = 0 then 0 else 1 / 2 | .IV => if k = 0 then 0 else 2 / 3
      | .IStar 0 => if k = 0 then 0 else 1
      | .IStar (n + 1) => if k = 0 then 0 else if w ≤ 4 then 1 else ((n + 5 : ℚ) / 4)
      | .IVStar => if k = 0 then 0 else 4 / 3 | .IIIStar => if k = 0 then 0 else 3 / 2 := by
  cases s with | I n => cases n <;> rfl | IStar n => cases n <;> rfl | _ => rfl

/-- The local Shioda height weight vanishes at singularity index `0`. -/
@[simp, grind =] theorem shiodaLocalWeight_zero_middle (s : ReductionSymbol) (w : WithTop ℕ) :
    shiodaLocalWeight s 0 w = 0 := by
  cases s with
  | I n => cases n <;> simp [shiodaLocalWeight]
  | IStar n => cases n <;> simp [shiodaLocalWeight]
  | _ => simp [shiodaLocalWeight]

/-- The local Shioda height weight on `.I 0` is `0`. -/
@[simp, grind =] theorem shiodaLocalWeight_I_zero (k : ℕ) (w : WithTop ℕ) :
    shiodaLocalWeight (.I 0) k w = 0 := rfl

/-- Local Shioda height weight formula on `.I (n + 1)`. -/
@[simp, grind =] theorem shiodaLocalWeight_I_succ (n k : ℕ) (w : WithTop ℕ) :
    shiodaLocalWeight (.I (n + 1)) k w =
      ((min k ((n + 1) / 2) : ℕ) : ℚ) *
        ((n + 1 : ℚ) - ((min k ((n + 1) / 2) : ℕ) : ℚ)) / (n + 1 : ℚ) := rfl

/-- The local Shioda height weight on `.II` is `0`. -/
@[simp, grind =] theorem shiodaLocalWeight_II (k : ℕ) (w : WithTop ℕ) :
    shiodaLocalWeight .II k w = 0 := rfl

/-- Local Shioda height weight on `.III`: `0` when `k = 0`, else `1 / 2`. -/
@[simp, grind =] theorem shiodaLocalWeight_III (k : ℕ) (w : WithTop ℕ) :
    shiodaLocalWeight .III k w = if k = 0 then 0 else 1 / 2 := rfl

/-- Local Shioda height weight on `.IV`: `0` when `k = 0`, else `2 / 3`. -/
@[simp, grind =] theorem shiodaLocalWeight_IV (k : ℕ) (w : WithTop ℕ) :
    shiodaLocalWeight .IV k w = if k = 0 then 0 else 2 / 3 := rfl

/-- Local Shioda height weight on `.IStar 0`: `0` when `k = 0`, else `1`. -/
@[simp, grind =] theorem shiodaLocalWeight_IStar_zero (k : ℕ) (w : WithTop ℕ) :
    shiodaLocalWeight (.IStar 0) k w = if k = 0 then 0 else 1 := rfl

/-- Local Shioda height weight on `.IStar (n + 1)`: `0`, `1` (near), or `(n + 5) / 4` (far). -/
@[simp, grind =] theorem shiodaLocalWeight_IStar_succ (n k : ℕ) (w : WithTop ℕ) :
    shiodaLocalWeight (.IStar (n + 1)) k w =
      if k = 0 then 0 else if w ≤ 4 then 1 else ((n + 5 : ℚ) / 4) := rfl

/-- Local Shioda height weight on `.IVStar`: `0` when `k = 0`, else `4 / 3`. -/
@[simp, grind =] theorem shiodaLocalWeight_IVStar (k : ℕ) (w : WithTop ℕ) :
    shiodaLocalWeight .IVStar k w = if k = 0 then 0 else 4 / 3 := rfl

/-- Local Shioda height weight on `.IIIStar`: `0` when `k = 0`, else `3 / 2`. -/
@[simp, grind =] theorem shiodaLocalWeight_IIIStar (k : ℕ) (w : WithTop ℕ) :
    shiodaLocalWeight .IIIStar k w = if k = 0 then 0 else 3 / 2 := rfl

/-- The local Shioda height weight on `.IIStar` is `0`. -/
@[simp, grind =] theorem shiodaLocalWeight_IIStar (k : ℕ) (w : WithTop ℕ) :
    shiodaLocalWeight .IIStar k w = 0 := rfl

/-- Local Shioda height weights are nonnegative for every Kodaira symbol `s`. -/
theorem shiodaLocalWeight_nonneg (s : ReductionSymbol) (k : ℕ) (w : WithTop ℕ) :
    0 ≤ shiodaLocalWeight s k w := by
  cases s with
  | I n =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [shiodaLocalWeight_I_succ]
      have hjN : min k ((m + 1) / 2) ≤ m + 1 :=
        (min_le_right k ((m + 1) / 2)).trans (Nat.div_le_self (m + 1) 2)
      have hj : ((min k ((m + 1) / 2) : ℕ) : ℚ) ≤ (m : ℚ) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℚ)).mpr hjN
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hj)) (by positivity)
  | IStar n => cases n <;> (simp only [shiodaLocalWeight]; split_ifs <;> positivity)
  | _ => simp only [shiodaLocalWeight]; (try split_ifs) <;> norm_num

/-- On `.I n` ($1 \le n$) with $k \le \lfloor n / 2 \rfloor$, `shiodaLocalWeight` equals
$k(n - k)/n$. -/
theorem shiodaLocalWeight_I_of_le_half {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2) (w : WithTop ℕ) :
    shiodaLocalWeight (.I n) k w = (k : ℚ) * ((n : ℚ) - (k : ℚ)) / (n : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [min_eq_left hk]

end ShiodaLocalWeights

section OggSaitoAndTateValuations

/-- Tame conductor exponent $\varepsilon(s) \in \{0, 1, 2\}$ of a Kodaira symbol `s`. -/
@[expose] def tameConductorExponent : ReductionSymbol → ℕ
  | .I 0 => 0 | .I (_ + 1) => 1 | _ => 2

/-- Definitional pattern-matching formula for `tameConductorExponent`. -/
theorem tameConductorExponent_def (s : ReductionSymbol) :
    tameConductorExponent s = match s with | .I 0 => 0 | .I (_ + 1) => 1 | _ => 2 := rfl

/-- Tame conductor exponent of `.I 0` is `0`. -/
@[simp, grind =] theorem tameConductorExponent_I_zero : tameConductorExponent (.I 0) = 0 := rfl

/-- Tame conductor exponent of `.I (n + 1)` is `1`. -/
@[simp, grind =] theorem tameConductorExponent_I_succ (n : ℕ) :
    tameConductorExponent (.I (n + 1)) = 1 := rfl

/-- Tame conductor exponent of `.II` is `2`. -/
@[simp, grind =] theorem tameConductorExponent_II : tameConductorExponent .II = 2 := rfl

/-- Tame conductor exponent of `.III` is `2`. -/
@[simp, grind =] theorem tameConductorExponent_III : tameConductorExponent .III = 2 := rfl

/-- Tame conductor exponent of `.IV` is `2`. -/
@[simp, grind =] theorem tameConductorExponent_IV : tameConductorExponent .IV = 2 := rfl

/-- Tame conductor exponent of `.IStar n` is `2`. -/
@[simp, grind =] theorem tameConductorExponent_IStar (n : ℕ) :
    tameConductorExponent (IStar n) = 2 := rfl

/-- Tame conductor exponent of `.IVStar` is `2`. -/
@[simp, grind =] theorem tameConductorExponent_IVStar : tameConductorExponent .IVStar = 2 := rfl

/-- Tame conductor exponent of `.IIIStar` is `2`. -/
@[simp, grind =] theorem tameConductorExponent_IIIStar : tameConductorExponent .IIIStar = 2 := rfl

/-- Tame conductor exponent of `.IIStar` is `2`. -/
@[simp, grind =] theorem tameConductorExponent_IIStar : tameConductorExponent .IIStar = 2 := rfl

/-- Full local conductor exponent $f = \varepsilon(s) + \delta$ with wild defect $\delta$. -/
@[expose] def conductorExponent (s : ReductionSymbol) (δ : ℕ) : ℕ :=
  tameConductorExponent s + δ

/-- Unfolding formula for `conductorExponent`. -/
@[simp, grind =] theorem conductorExponent_eq (s : ReductionSymbol) (δ : ℕ) :
    conductorExponent s δ = tameConductorExponent s + δ := rfl

/-- Ogg--Saito minimal discriminant valuation $r(s) + \varepsilon(s) + \delta$. -/
@[expose] def discriminantValuation (s : ReductionSymbol) (δ : ℕ) : ℕ :=
  rootLatticeRank s + conductorExponent s δ

/-- Unfolding formula for `discriminantValuation`. -/
@[grind =] theorem discriminantValuation_eq (s : ReductionSymbol) (δ : ℕ) :
    discriminantValuation s δ = rootLatticeRank s + conductorExponent s δ := rfl

/-- Tame Ogg--Saito identity: $e(s) = r(s) + \varepsilon(s)$ for every Kodaira symbol `s`. -/
theorem eulerNumber_eq_rootLatticeRank_add_tameConductorExponent (s : ReductionSymbol) :
    eulerNumber s = rootLatticeRank s + tameConductorExponent s := by
  cases s with | I n => cases n <;> simp | _ => simp

/-- For every multiplicative Kodaira fibre `s`, $e(s) = m(s)$. -/
theorem eulerNumber_eq_componentCount_of_isMultiplicative {s : ReductionSymbol}
    (hs : IsMultiplicative s) : eulerNumber s = s.componentCount := by
  obtain ⟨n, rfl⟩ := (isMultiplicative_iff s).mp hs; simp

/-- For every additive Kodaira fibre `s`, $e(s) = m(s) + 1$. -/
theorem eulerNumber_eq_componentCount_add_one_of_isAdditive {s : ReductionSymbol}
    (hs : IsAdditive s) : eulerNumber s = s.componentCount + 1 := by
  cases s with | I n => exact absurd rfl ((isAdditive_iff (.I n)).mp hs n) | _ => simp

/-- General Ogg--Saito formula: $v_{\mathrm{OS}}(\Delta; s, \delta) = e(s) + \delta$. -/
@[simp, grind =] theorem discriminantValuation_eq_eulerNumber_add (s : ReductionSymbol) (δ : ℕ) :
    discriminantValuation s δ = eulerNumber s + δ := by
  rw [discriminantValuation_eq, conductorExponent_eq, ← add_assoc,
    ← eulerNumber_eq_rootLatticeRank_add_tameConductorExponent]

/-- In the tame case ($\delta = 0$), the Ogg--Saito discriminant valuation equals $e(s)$. -/
theorem discriminantValuation_zero (s : ReductionSymbol) :
    discriminantValuation s 0 = eulerNumber s := by
  rw [discriminantValuation_eq_eulerNumber_add, add_zero]

/-- Evaluating `algorithmicOggExponent` at $e(s) + \delta$ recovers $\varepsilon(s) + \delta$. -/
@[simp, grind =] theorem algorithmicOggExponent_eulerNumber_add (s : ReductionSymbol) (δ : ℕ) :
    s.algorithmicOggExponent (eulerNumber s + δ) = (tameConductorExponent s : ℤ) + (δ : ℤ) := by
  rw [algorithmicOggExponent_def, eulerNumber_eq_rootLatticeRank_add_tameConductorExponent,
    ← rootLatticeRank_add_one_eq_componentCount]; push_cast; ring

/-- Evaluating `algorithmicOggExponent` at `discriminantValuation s δ` gives
`(conductorExponent s δ : ℤ)`. -/
@[grind =] theorem algorithmicOggExponent_discriminantValuation (s : ReductionSymbol) (δ : ℕ) :
    s.algorithmicOggExponent (discriminantValuation s δ) = (conductorExponent s δ : ℤ) := by simp

/-- Evaluating `algorithmicOggExponent` at `eulerNumber s` gives
`(tameConductorExponent s : ℤ)`. -/
@[simp, grind =] theorem algorithmicOggExponent_eulerNumber (s : ReductionSymbol) :
    s.algorithmicOggExponent (eulerNumber s) = (tameConductorExponent s : ℤ) := by
  simpa using algorithmicOggExponent_eulerNumber_add s 0

/-- Kodaira--Tate tame valuation criterion relating `s` to $(v_4, v_6, v_\Delta)$. -/
@[expose] def MatchesValuationTriple : ReductionSymbol → ℕ × ℕ × ℕ → Prop
  | .I 0, (_, _, vΔ) => vΔ = 0
  | .I (n + 1), (v₄, v₆, vΔ) => v₄ = 0 ∧ v₆ = 0 ∧ vΔ = n + 1
  | .II, (v₄, v₆, vΔ) => 1 ≤ v₄ ∧ v₆ = 1 ∧ vΔ = 2
  | .III, (v₄, v₆, vΔ) => v₄ = 1 ∧ 2 ≤ v₆ ∧ vΔ = 3
  | .IV, (v₄, v₆, vΔ) => 2 ≤ v₄ ∧ v₆ = 2 ∧ vΔ = 4
  | .IStar 0, (v₄, v₆, vΔ) => 2 ≤ v₄ ∧ 3 ≤ v₆ ∧ vΔ = 6
  | .IStar (n + 1), (v₄, v₆, vΔ) => v₄ = 2 ∧ v₆ = 3 ∧ vΔ = n + 7
  | .IVStar, (v₄, v₆, vΔ) => 3 ≤ v₄ ∧ v₆ = 4 ∧ vΔ = 8
  | .IIIStar, (v₄, v₆, vΔ) => v₄ = 3 ∧ 5 ≤ v₆ ∧ vΔ = 9
  | .IIStar, (v₄, v₆, vΔ) => 4 ≤ v₄ ∧ v₆ = 5 ∧ vΔ = 10

/-- Kodaira--Tate valuation criterion for `.I 0`: $v_\Delta = 0$. -/
@[simp, grind =] theorem matchesValuationTriple_I_zero (v : ℕ × ℕ × ℕ) :
    MatchesValuationTriple (.I 0) v ↔ v.2.2 = 0 := Iff.rfl

/-- Kodaira--Tate valuation criterion for `.I (n + 1)`: $v_4 = 0$, $v_6 = 0$, $v_\Delta = n + 1$. -/
@[simp, grind =] theorem matchesValuationTriple_I_succ (n : ℕ) (v : ℕ × ℕ × ℕ) :
    MatchesValuationTriple (.I (n + 1)) v ↔ v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = n + 1 := Iff.rfl

/-- Kodaira--Tate valuation criterion for `.II`: $v_4 \ge 1$, $v_6 = 1$, $v_\Delta = 2$. -/
@[simp, grind =] theorem matchesValuationTriple_II (v : ℕ × ℕ × ℕ) :
    MatchesValuationTriple .II v ↔ 1 ≤ v.1 ∧ v.2.1 = 1 ∧ v.2.2 = 2 := Iff.rfl

/-- Kodaira--Tate valuation criterion for `.III`: $v_4 = 1$, $v_6 \ge 2$, $v_\Delta = 3$. -/
@[simp, grind =] theorem matchesValuationTriple_III (v : ℕ × ℕ × ℕ) :
    MatchesValuationTriple .III v ↔ v.1 = 1 ∧ 2 ≤ v.2.1 ∧ v.2.2 = 3 := Iff.rfl

/-- Kodaira--Tate valuation criterion for `.IV`: $v_4 \ge 2$, $v_6 = 2$, $v_\Delta = 4$. -/
@[simp, grind =] theorem matchesValuationTriple_IV (v : ℕ × ℕ × ℕ) :
    MatchesValuationTriple .IV v ↔ 2 ≤ v.1 ∧ v.2.1 = 2 ∧ v.2.2 = 4 := Iff.rfl

/-- Kodaira--Tate valuation criterion for `.IStar 0`: $v_4 \ge 2$, $v_6 \ge 3$, $v_\Delta = 6$. -/
@[simp, grind =] theorem matchesValuationTriple_IStar_zero (v : ℕ × ℕ × ℕ) :
    MatchesValuationTriple (.IStar 0) v ↔ 2 ≤ v.1 ∧ 3 ≤ v.2.1 ∧ v.2.2 = 6 := Iff.rfl

/-- Kodaira--Tate valuation criterion for `.IStar (n + 1)`: $v_4 = 2$, $v_6 = 3$,
$v_\Delta = n + 7$. -/
@[simp, grind =] theorem matchesValuationTriple_IStar_succ (n : ℕ) (v : ℕ × ℕ × ℕ) :
    MatchesValuationTriple (.IStar (n + 1)) v ↔ v.1 = 2 ∧ v.2.1 = 3 ∧ v.2.2 = n + 7 := Iff.rfl

/-- Kodaira--Tate valuation criterion for `.IVStar`: $v_4 \ge 3$, $v_6 = 4$, $v_\Delta = 8$. -/
@[simp, grind =] theorem matchesValuationTriple_IVStar (v : ℕ × ℕ × ℕ) :
    MatchesValuationTriple .IVStar v ↔ 3 ≤ v.1 ∧ v.2.1 = 4 ∧ v.2.2 = 8 := Iff.rfl

/-- Kodaira--Tate valuation criterion for `.IIIStar`: $v_4 = 3$, $v_6 \ge 5$, $v_\Delta = 9$. -/
@[simp, grind =] theorem matchesValuationTriple_IIIStar (v : ℕ × ℕ × ℕ) :
    MatchesValuationTriple .IIIStar v ↔ v.1 = 3 ∧ 5 ≤ v.2.1 ∧ v.2.2 = 9 := Iff.rfl

/-- Kodaira--Tate valuation criterion for `.IIStar`: $v_4 \ge 4$, $v_6 = 5$, $v_\Delta = 10$. -/
@[simp, grind =] theorem matchesValuationTriple_IIStar (v : ℕ × ℕ × ℕ) :
    MatchesValuationTriple .IIStar v ↔ 4 ≤ v.1 ∧ v.2.1 = 5 ∧ v.2.2 = 10 := Iff.rfl

/-- Disjunctive case-by-case characterization of `MatchesValuationTriple`. -/
@[grind =] theorem matchesValuationTriple_iff (s : ReductionSymbol) (v : ℕ × ℕ × ℕ) :
    MatchesValuationTriple s v ↔
      (s = .I 0 ∧ v.2.2 = 0) ∨ (∃ n : ℕ, s = .I (n + 1) ∧ v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = n + 1) ∨
      (s = .II ∧ 1 ≤ v.1 ∧ v.2.1 = 1 ∧ v.2.2 = 2) ∨ (s = .III ∧ v.1 = 1 ∧ 2 ≤ v.2.1 ∧ v.2.2 = 3) ∨
      (s = .IV ∧ 2 ≤ v.1 ∧ v.2.1 = 2 ∧ v.2.2 = 4) ∨
      (s = .IStar 0 ∧ 2 ≤ v.1 ∧ 3 ≤ v.2.1 ∧ v.2.2 = 6) ∨
      (∃ n : ℕ, s = .IStar (n + 1) ∧ v.1 = 2 ∧ v.2.1 = 3 ∧ v.2.2 = n + 7) ∨
      (s = .IVStar ∧ 3 ≤ v.1 ∧ v.2.1 = 4 ∧ v.2.2 = 8) ∨
      (s = .IIIStar ∧ v.1 = 3 ∧ 5 ≤ v.2.1 ∧ v.2.2 = 9) ∨
      (s = .IIStar ∧ 4 ≤ v.1 ∧ v.2.1 = 5 ∧ v.2.2 = 10) := by
  rcases v with ⟨v₄, v₆, vΔ⟩
  cases s with
  | I n => cases n <;> simp [MatchesValuationTriple]
  | IStar n => cases n <;> simp [MatchesValuationTriple]
  | _ => simp [MatchesValuationTriple]

/-- If `MatchesValuationTriple s v`, then $v_\Delta$ equals the topological Euler number
$e(s)$. -/
theorem MatchesValuationTriple.snd_snd_eq_eulerNumber {s : ReductionSymbol} {v : ℕ × ℕ × ℕ}
    (h : MatchesValuationTriple s v) : v.2.2 = eulerNumber s := by
  rcases v with ⟨v₄, v₆, vΔ⟩
  cases s with
  | I n => cases n <;> (simp at h ⊢; omega)
  | IStar n => cases n <;> (simp at h ⊢; omega)
  | _ => simp at h ⊢; omega

/-- If `MatchesValuationTriple s v`, then $v_\Delta$ equals `discriminantValuation s 0`. -/
theorem MatchesValuationTriple.snd_snd_eq_discriminantValuation_zero {s : ReductionSymbol}
    {v : ℕ × ℕ × ℕ} (h : MatchesValuationTriple s v) : v.2.2 = discriminantValuation s 0 := by
  rw [discriminantValuation_zero, h.snd_snd_eq_eulerNumber]

/-- If `MatchesValuationTriple s v`, then `s.algorithmicOggExponent v.2.2` equals
`(tameConductorExponent s : ℤ)`. -/
theorem MatchesValuationTriple.algorithmicOggExponent_eq_tameConductorExponent
    {s : ReductionSymbol} {v : ℕ × ℕ × ℕ} (h : MatchesValuationTriple s v) :
    s.algorithmicOggExponent v.2.2 = (tameConductorExponent s : ℤ) := by
  rw [h.snd_snd_eq_eulerNumber, algorithmicOggExponent_eulerNumber]

/-- If `MatchesValuationTriple s v` and $v_4 = 4$, then $v_\Delta \le 10$. -/
theorem MatchesValuationTriple.vΔ_le_ten_of_v4_eq_four {s : ReductionSymbol} {v : ℕ × ℕ × ℕ}
    (h : MatchesValuationTriple s v) (hv4 : v.1 = 4) : v.2.2 ≤ 10 := by
  rcases v with ⟨a, b, d⟩; dsimp only at hv4 ⊢; subst hv4
  cases s with | I n => cases n <;> simp_all | IStar n => cases n <;> simp_all | _ => simp_all

/-- Assigns a `ReductionSymbol` from a minimal tame valuation triple $(v_4, v_6, v_\Delta)$. -/
@[expose] def ofValuationTriple (v : ℕ × ℕ × ℕ) : ReductionSymbol :=
  if v.2.2 = 0 then .I 0 else if v.1 = 0 ∨ v.2.1 = 0 then .I v.2.2
  else if v.2.2 = 2 then .II else if v.2.2 = 3 then .III else if v.2.2 = 4 then .IV
  else if v.2.2 = 6 then .IStar 0 else if v.1 = 2 ∧ v.2.1 = 3 then .IStar (v.2.2 - 6)
  else if v.2.2 = 8 then .IVStar else if v.2.2 = 9 then .IIIStar else .IIStar

/-- Definitional conditional formula for `ofValuationTriple`. -/
theorem ofValuationTriple_def (v : ℕ × ℕ × ℕ) :
    ofValuationTriple v =
      if v.2.2 = 0 then .I 0 else if v.1 = 0 ∨ v.2.1 = 0 then .I v.2.2
      else if v.2.2 = 2 then .II else if v.2.2 = 3 then .III else if v.2.2 = 4 then .IV
      else if v.2.2 = 6 then .IStar 0 else if v.1 = 2 ∧ v.2.1 = 3 then .IStar (v.2.2 - 6)
      else if v.2.2 = 8 then .IVStar else if v.2.2 = 9 then .IIIStar else .IIStar := rfl

/-- `ofValuationTriple v` equals `.I 0` if and only if $v_\Delta = 0$. -/
@[simp, grind =] theorem ofValuationTriple_eq_I_zero_iff (v : ℕ × ℕ × ℕ) :
    ofValuationTriple v = .I 0 ↔ v.2.2 = 0 := by
  rw [ofValuationTriple_def]; split_ifs with h0 <;> simp_all

/-- Completeness of `ofValuationTriple` under minimal Weierstrass syzygy bounds. -/
theorem matchesValuationTriple_ofValuationTriple {v : ℕ × ℕ × ℕ}
    (hmin : v.1 < 4 ∨ v.2.1 < 6 ∨ v.2.2 < 12)
    (hrel : (v.1 = 4 ∧ v.2.2 = 2 * v.2.1) ∨ (v.2.1 = 6 ∧ v.2.2 = 3 * v.1) ∨
      (min (3 * v.1) (2 * v.2.1) ≤ v.2.2 ∧
        (3 * v.1 ≠ 2 * v.2.1 → v.2.2 = min (3 * v.1) (2 * v.2.1)))) :
    MatchesValuationTriple (ofValuationTriple v) v := by
  rcases v with ⟨a, b, d⟩; rw [ofValuationTriple_def]; dsimp only at hmin hrel ⊢
  split_ifs with hd0 hab hd2 hd3 hd4 hd6 hab23 hd8 hd9
  · simp [hd0]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    simp only [matchesValuationTriple_I_succ, and_true]; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 7 := ⟨d - 7, by omega⟩
    rw [show m + 7 - 6 = m + 1 by omega, matchesValuationTriple_IStar_succ]
    exact ⟨hab23.1, hab23.2, rfl⟩
  · simp; omega
  · simp; omega
  · simp; omega

/-- If `MatchesValuationTriple s v`, then `ofValuationTriple v` recovers `s`. -/
theorem ofValuationTriple_eq_of_matchesValuationTriple {s : ReductionSymbol} {v : ℕ × ℕ × ℕ}
    (h : MatchesValuationTriple s v) : ofValuationTriple v = s := by
  rcases v with ⟨a, b, d⟩
  cases s with
  | I n =>
    cases n with
    | zero => rw [show d = 0 from h]; rfl
    | succ m => rcases h with ⟨rfl, rfl, rfl⟩; simp [ofValuationTriple_def]
  | II | IV => rcases h with ⟨ha, rfl, rfl⟩; simp [ofValuationTriple_def, show a ≠ 0 by omega]
  | III | IIIStar => rcases h with ⟨rfl, hb, rfl⟩; simp [ofValuationTriple_def, show b ≠ 0 by omega]
  | IStar n =>
    cases n with
    | zero =>
      rcases h with ⟨ha, hb, rfl⟩; simp [ofValuationTriple_def, show a ≠ 0 ∧ b ≠ 0 by omega]
    | succ m =>
      rcases h with ⟨rfl, rfl, rfl⟩
      simp [ofValuationTriple_def, show m + 7 ≠ 0 ∧ m + 7 ≠ 2 ∧ m + 7 ≠ 3 ∧ m + 7 ≠ 4 ∧
        m + 7 ≠ 6 ∧ m + 7 - 6 = m + 1 by omega]
  | IVStar | IIStar =>
    rcases h with ⟨ha, rfl, rfl⟩; simp [ofValuationTriple_def, show a ≠ 0 ∧ a ≠ 2 by omega]

/-- The Kodaira--Tate valuation criteria are mutually exclusive: `v` matches at most one symbol. -/
theorem MatchesValuationTriple.eq_of_matchesValuationTriple {s₁ s₂ : ReductionSymbol}
    {v : ℕ × ℕ × ℕ} (h₁ : MatchesValuationTriple s₁ v) (h₂ : MatchesValuationTriple s₂ v) :
    s₁ = s₂ :=
  (ofValuationTriple_eq_of_matchesValuationTriple h₁).symm.trans
    (ofValuationTriple_eq_of_matchesValuationTriple h₂)

/-- Recovers the `ReductionSymbol` of a minimal tame Weierstrass equation from $(v_\Delta, v_j)$. -/
@[expose] def ofDiscJOrder (vΔ vj : ℕ) : ReductionSymbol :=
  if vΔ = 0 then .I 0 else if vj = vΔ then .I vΔ else if 0 < vj then .IStar vj
  else if vΔ = 2 then .II else if vΔ = 3 then .III else if vΔ = 4 then .IV
  else if vΔ = 6 then .IStar 0 else if vΔ = 8 then .IVStar else if vΔ = 9 then .IIIStar
  else .IIStar

/-- Definitional conditional formula for `ofDiscJOrder`. -/
theorem ofDiscJOrder_def (vΔ vj : ℕ) :
    ofDiscJOrder vΔ vj =
      if vΔ = 0 then .I 0 else if vj = vΔ then .I vΔ else if 0 < vj then .IStar vj
      else if vΔ = 2 then .II else if vΔ = 3 then .III else if vΔ = 4 then .IV
      else if vΔ = 6 then .IStar 0 else if vΔ = 8 then .IVStar else if vΔ = 9 then .IIIStar
      else .IIStar := rfl

/-- When $v_\Delta = 0$, `ofDiscJOrder` returns the smooth symbol `.I 0`. -/
@[simp, grind =] theorem ofDiscJOrder_zero (vj : ℕ) : ofDiscJOrder 0 vj = .I 0 := rfl

/-- If `MatchesValuationTriple s v`, then `ofDiscJOrder v.2.2 (v.2.2 - 3 * v.1)` recovers `s`. -/
theorem ofDiscJOrder_eq_of_matchesValuationTriple {s : ReductionSymbol} {v : ℕ × ℕ × ℕ}
    (h : MatchesValuationTriple s v) : ofDiscJOrder v.2.2 (v.2.2 - 3 * v.1) = s := by
  rcases v with ⟨a, b, d⟩; dsimp only
  cases s with
  | I n =>
    cases n with
    | zero => rw [show d = 0 from h]; rfl
    | succ m => rcases h with ⟨rfl, rfl, rfl⟩; simp [ofDiscJOrder_def]
  | II | IV | IVStar | IIStar =>
    rcases h with ⟨ha, rfl, hd⟩; have hsub : d - 3 * a = 0 := by omega
    subst hd; simp [ofDiscJOrder_def, hsub]
  | III | IIIStar => rcases h with ⟨rfl, hb, rfl⟩; simp [ofDiscJOrder_def]
  | IStar n =>
    cases n with
    | zero => rcases h with ⟨ha, hb, rfl⟩; simp [ofDiscJOrder_def, show 6 - 3 * a = 0 by omega]
    | succ m =>
      rcases h with ⟨rfl, rfl, rfl⟩
      simp [ofDiscJOrder_def, show m + 7 - 3 * 2 = m + 1 by omega,
        show m + 7 ≠ 0 ∧ m + 1 ≠ m + 7 ∧ 0 < m + 1 by omega]

end OggSaitoAndTateValuations

section ShiodaTateConfigurations

/-- Total topological Euler characteristic $\sum_{s \in \mathcal{F}} e(s)$ of a fibre multiset. -/
@[expose] def totalEulerNumber (fibres : Multiset ReductionSymbol) : ℕ :=
  (fibres.map eulerNumber).sum

/-- Definitional multiset-sum formula for `totalEulerNumber`. -/
theorem totalEulerNumber_def (fibres : Multiset ReductionSymbol) :
    totalEulerNumber fibres = (fibres.map eulerNumber).sum := rfl

/-- The total Euler number of the empty fibre multiset is `0`. -/
@[simp, grind =] theorem totalEulerNumber_zero : totalEulerNumber 0 = 0 := rfl

/-- Prepending a fibre adds its Euler number to `totalEulerNumber`. -/
@[simp, grind =] theorem totalEulerNumber_cons (s : ReductionSymbol)
    (fibres : Multiset ReductionSymbol) :
    totalEulerNumber (s ::ₘ fibres) = eulerNumber s + totalEulerNumber fibres := by
  simp [totalEulerNumber]

/-- The total Euler number of a singleton fibre multiset `{s}` is `eulerNumber s`. -/
@[simp, grind =] theorem totalEulerNumber_singleton (s : ReductionSymbol) :
    totalEulerNumber {s} = eulerNumber s := by simp [totalEulerNumber]

/-- `totalEulerNumber` is additive under multiset sum. -/
@[simp, grind =] theorem totalEulerNumber_add (f₁ f₂ : Multiset ReductionSymbol) :
    totalEulerNumber (f₁ + f₂) = totalEulerNumber f₁ + totalEulerNumber f₂ := by
  simp [totalEulerNumber]

/-- `totalEulerNumber` scales linearly under natural-number scalar multiplication. -/
@[simp, grind =] theorem totalEulerNumber_nsmul (n : ℕ) (fibres : Multiset ReductionSymbol) :
    totalEulerNumber (n • fibres) = n * totalEulerNumber fibres := by
  induction n with
  | zero => simp
  | succ m ih => rw [succ_nsmul, totalEulerNumber_add, ih, Nat.succ_mul, add_comm]

/-- The total Euler number of `n` copies of `s` is `n * eulerNumber s`. -/
@[simp, grind =] theorem totalEulerNumber_replicate (n : ℕ) (s : ReductionSymbol) :
    totalEulerNumber (Multiset.replicate n s) = n * eulerNumber s := by simp [totalEulerNumber]

/-- Total local root-lattice rank $\sum_{s \in \mathcal{F}} r(s)$ of a fibre multiset. -/
@[expose] def totalRootLatticeRank (fibres : Multiset ReductionSymbol) : ℕ :=
  (fibres.map rootLatticeRank).sum

/-- Definitional multiset-sum formula for `totalRootLatticeRank`. -/
theorem totalRootLatticeRank_def (fibres : Multiset ReductionSymbol) :
    totalRootLatticeRank fibres = (fibres.map rootLatticeRank).sum := rfl

/-- The total root-lattice rank of the empty fibre multiset is `0`. -/
@[simp, grind =] theorem totalRootLatticeRank_zero : totalRootLatticeRank 0 = 0 := rfl

/-- Prepending a fibre adds its root-lattice rank to `totalRootLatticeRank`. -/
@[simp, grind =] theorem totalRootLatticeRank_cons (s : ReductionSymbol)
    (fibres : Multiset ReductionSymbol) :
    totalRootLatticeRank (s ::ₘ fibres) = rootLatticeRank s + totalRootLatticeRank fibres := by
  simp [totalRootLatticeRank]

/-- The total root-lattice rank of a singleton fibre multiset `{s}` is `rootLatticeRank s`. -/
@[simp, grind =] theorem totalRootLatticeRank_singleton (s : ReductionSymbol) :
    totalRootLatticeRank {s} = rootLatticeRank s := by simp [totalRootLatticeRank]

/-- `totalRootLatticeRank` is additive under multiset sum. -/
@[simp, grind =] theorem totalRootLatticeRank_add (f₁ f₂ : Multiset ReductionSymbol) :
    totalRootLatticeRank (f₁ + f₂) = totalRootLatticeRank f₁ + totalRootLatticeRank f₂ := by
  simp [totalRootLatticeRank]

/-- `totalRootLatticeRank` scales linearly under natural-number scalar multiplication. -/
@[simp, grind =] theorem totalRootLatticeRank_nsmul (n : ℕ) (fibres : Multiset ReductionSymbol) :
    totalRootLatticeRank (n • fibres) = n * totalRootLatticeRank fibres := by
  induction n with
  | zero => simp
  | succ m ih => rw [succ_nsmul, totalRootLatticeRank_add, ih, Nat.succ_mul, add_comm]

/-- The total root-lattice rank of `n` copies of `s` is `n * rootLatticeRank s`. -/
@[simp, grind =] theorem totalRootLatticeRank_replicate (n : ℕ) (s : ReductionSymbol) :
    totalRootLatticeRank (Multiset.replicate n s) = n * rootLatticeRank s := by
  simp [totalRootLatticeRank]

/-- `totalRootLatticeRank` equals $\sum_{s \in \mathcal{F}} (m(s) - 1)$. -/
theorem totalRootLatticeRank_eq_sum_componentCount_sub_one (fibres : Multiset ReductionSymbol) :
    totalRootLatticeRank fibres = (fibres.map fun s ↦ s.componentCount - 1).sum := by
  rw [totalRootLatticeRank_def]; congr 1
  exact Multiset.map_congr rfl fun s _ ↦ rootLatticeRank_eq_componentCount_sub_one s

/-- For every multiset of Kodaira fibres, $r(\mathcal{F}) \le e(\mathcal{F})$. -/
theorem totalRootLatticeRank_le_totalEulerNumber (fibres : Multiset ReductionSymbol) :
    totalRootLatticeRank fibres ≤ totalEulerNumber fibres := by
  induction fibres using Multiset.induction_on with
  | empty => simp
  | cons s fs ih =>
    rw [totalRootLatticeRank_cons, totalEulerNumber_cons]
    exact Nat.add_le_add (rootLatticeRank_le_eulerNumber s) ih

/-- When every fibre in `fibres` is multiplicative, $r(\mathcal{F}) + |\mathcal{F}| =
e(\mathcal{F})$. -/
theorem totalRootLatticeRank_add_card_eq_totalEulerNumber {fibres : Multiset ReductionSymbol}
    (hmult : ∀ s ∈ fibres, IsMultiplicative s) :
    totalRootLatticeRank fibres + Multiset.card fibres = totalEulerNumber fibres := by
  induction fibres using Multiset.induction_on with
  | empty => simp
  | cons s fs ih =>
    have hfs := ih fun t ht ↦ hmult t (Multiset.mem_cons_of_mem ht)
    have hse := eulerNumber_eq_componentCount_of_isMultiplicative
      (hmult s (Multiset.mem_cons_self s fs))
    have hsr := rootLatticeRank_add_one_eq_componentCount s
    rw [totalRootLatticeRank_cons, totalEulerNumber_cons, Multiset.card_cons]; omega

/-- Rank $2 + \sum_{s \in \mathcal{F}} (m(s) - 1)$ of the trivial sublattice. -/
@[expose] def trivialLatticeRank (fibres : Multiset ReductionSymbol) : ℕ :=
  2 + totalRootLatticeRank fibres

/-- Unfolding formula for `trivialLatticeRank`. -/
@[simp, grind =] theorem trivialLatticeRank_eq (fibres : Multiset ReductionSymbol) :
    trivialLatticeRank fibres = 2 + totalRootLatticeRank fibres := rfl

/-- Shioda--Tate Picard number $2 + r_{\mathrm{MW}} + \sum_{s \in \mathcal{F}} (m(s) - 1)$. -/
@[expose] def shiodaTatePicardNumber (fibres : Multiset ReductionSymbol) (mwRank : ℕ) : ℕ :=
  2 + mwRank + totalRootLatticeRank fibres

/-- Unfolding formula for `shiodaTatePicardNumber`. -/
@[simp, grind =] theorem shiodaTatePicardNumber_eq (fibres : Multiset ReductionSymbol)
    (mwRank : ℕ) :
    shiodaTatePicardNumber fibres mwRank = 2 + mwRank + totalRootLatticeRank fibres := rfl

/-- Picard squeeze: if $\rho(\mathcal{F}, r_{\mathrm{MW}}) \le \rho_{\max}$,
$\mathrm{rk}\,\mathrm{Triv}(\mathcal{F}) + 1 = \rho_{\max}$, and $1 \le r_{\mathrm{MW}}$, then
$r_{\mathrm{MW}} = 1$. -/
theorem mwRank_eq_one_of_shiodaTatePicardNumber_le {fibres : Multiset ReductionSymbol}
    {mwRank ρmax : ℕ} (hle : shiodaTatePicardNumber fibres mwRank ≤ ρmax)
    (htriv : trivialLatticeRank fibres + 1 = ρmax) (hpos : 1 ≤ mwRank) : mwRank = 1 := by
  simp only [shiodaTatePicardNumber_eq, trivialLatticeRank_eq] at hle htriv; omega

/-- Picard squeeze: under the same bounds, $\rho(\mathcal{F}, r_{\mathrm{MW}}) = \rho_{\max}$. -/
theorem shiodaTatePicardNumber_eq_of_le {fibres : Multiset ReductionSymbol} {mwRank ρmax : ℕ}
    (hle : shiodaTatePicardNumber fibres mwRank ≤ ρmax)
    (htriv : trivialLatticeRank fibres + 1 = ρmax) (hpos : 1 ≤ mwRank) :
    shiodaTatePicardNumber fibres mwRank = ρmax := by
  have h1 := mwRank_eq_one_of_shiodaTatePicardNumber_le hle htriv hpos
  simp only [shiodaTatePicardNumber_eq, trivialLatticeRank_eq] at htriv ⊢; omega

/-- Rational elliptic surface configuration: $e(\mathcal{F}) = 12$ and $r(\mathcal{F}) \le 8$. -/
@[expose] def IsRationalSurfaceConfig (fibres : Multiset ReductionSymbol) : Prop :=
  totalEulerNumber fibres = 12 ∧ totalRootLatticeRank fibres ≤ 8

/-- Unfolding characterization of `IsRationalSurfaceConfig`. -/
@[simp, grind =] theorem isRationalSurfaceConfig_iff (fibres : Multiset ReductionSymbol) :
    IsRationalSurfaceConfig fibres ↔
      totalEulerNumber fibres = 12 ∧ totalRootLatticeRank fibres ≤ 8 := Iff.rfl

/-- Elliptic K3 surface configuration: $e(\mathcal{F}) = 24$ and $r(\mathcal{F}) \le 18$. -/
@[expose] def IsK3SurfaceConfig (fibres : Multiset ReductionSymbol) : Prop :=
  totalEulerNumber fibres = 24 ∧ totalRootLatticeRank fibres ≤ 18

/-- Unfolding characterization of `IsK3SurfaceConfig`. -/
@[simp, grind =] theorem isK3SurfaceConfig_iff (fibres : Multiset ReductionSymbol) :
    IsK3SurfaceConfig fibres ↔
      totalEulerNumber fibres = 24 ∧ totalRootLatticeRank fibres ≤ 18 := Iff.rfl

/-- Canonical Shioda--Tate quotient additive equivalence $\mathrm{NS} / \ker(\Phi) \simeq_+
\mathrm{MW}$ induced by a surjective specialization homomorphism $\Phi : \mathrm{NS} \to_+
\mathrm{MW}$. -/
@[expose] noncomputable def shiodaTateQuotientAddEquiv {NS MW : Type*}
    [AddCommGroup NS] [AddCommGroup MW]
    (Φ : NS →+ MW) (hΦ : Function.Surjective Φ) : (NS ⧸ Φ.ker) ≃+ MW :=
  QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ

/-- Definitional unfolding of `shiodaTateQuotientAddEquiv` via
`QuotientAddGroup.quotientKerEquivOfSurjective`. -/
theorem shiodaTateQuotientAddEquiv_def {NS MW : Type*} [AddCommGroup NS] [AddCommGroup MW]
    (Φ : NS →+ MW) (hΦ : Function.Surjective Φ) :
    shiodaTateQuotientAddEquiv Φ hΦ = QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ := rfl

/-- Evaluation of `shiodaTateQuotientAddEquiv` on a quotient class `[D]` recovers `Φ D`. -/
@[simp, grind =] theorem shiodaTateQuotientAddEquiv_apply_mk {NS MW : Type*} [AddCommGroup NS]
    [AddCommGroup MW] (Φ : NS →+ MW) (hΦ : Function.Surjective Φ) (D : NS) :
    shiodaTateQuotientAddEquiv Φ hΦ (QuotientAddGroup.mk D) = Φ D := rfl

/-- The inverse of `shiodaTateQuotientAddEquiv` maps `Φ D` back to the quotient class `[D]`. -/
@[simp, grind =] theorem shiodaTateQuotientAddEquiv_symm_apply {NS MW : Type*} [AddCommGroup NS]
    [AddCommGroup MW] (Φ : NS →+ MW) (hΦ : Function.Surjective Φ) (D : NS) :
    (shiodaTateQuotientAddEquiv Φ hΦ).symm (Φ D) = QuotientAddGroup.mk D :=
  (shiodaTateQuotientAddEquiv Φ hΦ).symm_apply_eq.mpr rfl

/-- Inverse Shioda--Tate equivalence: $\overline{\Phi}^{-1}(P) = [D] \iff P = \Phi(D)$. -/
theorem shiodaTateQuotientAddEquiv_symm_apply_eq_mk_iff {NS MW : Type*} [AddCommGroup NS]
    [AddCommGroup MW] (Φ : NS →+ MW) (hΦ : Function.Surjective Φ) (P : MW) (D : NS) :
    (shiodaTateQuotientAddEquiv Φ hΦ).symm P = QuotientAddGroup.mk D ↔ P = Φ D :=
  (shiodaTateQuotientAddEquiv Φ hΦ).symm_apply_eq

/-- Shioda--Tate rank additivity: for surjective $\Phi : \mathrm{NS} \to_+ \mathrm{MW}$ on finitely
generated $\mathrm{NS}$, $\mathrm{finrank}_{\mathbb{Z}}(\mathrm{NS}) =
\mathrm{finrank}_{\mathbb{Z}}(\ker \Phi) + \mathrm{finrank}_{\mathbb{Z}}(\mathrm{MW})$. -/
theorem finrank_int_eq_add_of_surjective {NS MW : Type*} [AddCommGroup NS] [AddCommGroup MW]
    [Module.Finite ℤ NS] (Φ : NS →+ MW) (hΦ : Function.Surjective Φ) :
    Module.finrank ℤ NS = Module.finrank ℤ Φ.ker + Module.finrank ℤ MW := by
  have : Module.Finite ℤ MW := Module.Finite.of_surjective Φ.toIntLinearMap hΦ
  have hsum := Submodule.finrank_quotient_add_finrank Φ.ker.toIntSubmodule
  have hker : Module.finrank ℤ Φ.ker.toIntSubmodule = Module.finrank ℤ Φ.ker := rfl
  have hquot : Module.finrank ℤ (NS ⧸ Φ.ker.toIntSubmodule) = Module.finrank ℤ MW :=
    (shiodaTateQuotientAddEquiv Φ hΦ).toIntLinearEquiv.finrank_eq
  omega

/-- Concrete rational elliptic surface configuration $[\mathrm{I}_3, \mathrm{I}_3, \mathrm{I}_3,
\mathrm{I}_2, \mathrm{I}_1]$ ($e = 12$, $r = 7$). -/
@[expose] def rationalSurfaceWitness : Multiset ReductionSymbol :=
  ([.I 3, .I 3, .I 3, .I 2, .I 1] : List ReductionSymbol)

/-- Definitional list presentation of `rationalSurfaceWitness`. -/
theorem rationalSurfaceWitness_def :
    rationalSurfaceWitness = ([.I 3, .I 3, .I 3, .I 2, .I 1] : List ReductionSymbol) := rfl

/-- The total Euler number of `rationalSurfaceWitness` is `12`. -/
@[grind =] theorem totalEulerNumber_rationalSurfaceWitness :
    totalEulerNumber rationalSurfaceWitness = 12 := by
  simp [rationalSurfaceWitness, totalEulerNumber]

/-- The total root-lattice rank of `rationalSurfaceWitness` is `7`. -/
@[grind =] theorem totalRootLatticeRank_rationalSurfaceWitness :
    totalRootLatticeRank rationalSurfaceWitness = 7 := by
  simp [rationalSurfaceWitness, totalRootLatticeRank]

/-- Concrete elliptic K3 surface configuration $[\mathrm{I}_1, \mathrm{I}_1, \mathrm{I}_1^*,
\mathrm{I}_1^*, \mathrm{I}_8]$ ($e = 24$, $r = 17$). -/
@[expose] def k3SurfaceWitness : Multiset ReductionSymbol :=
  ([.I 1, .I 1, .IStar 1, .IStar 1, .I 8] : List ReductionSymbol)

/-- Definitional list presentation of `k3SurfaceWitness`. -/
theorem k3SurfaceWitness_def :
    k3SurfaceWitness = ([.I 1, .I 1, .IStar 1, .IStar 1, .I 8] : List ReductionSymbol) := rfl

/-- The total Euler number of `k3SurfaceWitness` is `24`. -/
@[grind =] theorem totalEulerNumber_k3SurfaceWitness :
    totalEulerNumber k3SurfaceWitness = 24 := by simp [k3SurfaceWitness, totalEulerNumber]

/-- The total root-lattice rank of `k3SurfaceWitness` is `17`. -/
@[grind =] theorem totalRootLatticeRank_k3SurfaceWitness :
    totalRootLatticeRank k3SurfaceWitness = 17 := by simp [k3SurfaceWitness, totalRootLatticeRank]

/-- Non-vacuity witness for `IsSmooth`. -/
theorem exists_isSmooth : ∃ s : ReductionSymbol, IsSmooth s := ⟨.I 0, rfl⟩

/-- Non-tautology witness for `IsSmooth`. -/
theorem exists_not_isSmooth : ∃ s : ReductionSymbol, ¬ IsSmooth s := ⟨.I 1, by simp⟩

/-- Non-vacuity witness for `IsSingular`. -/
theorem exists_isSingular : ∃ s : ReductionSymbol, IsSingular s := ⟨.I 1, by simp⟩

/-- Non-tautology witness for `IsSingular`. -/
theorem exists_not_isSingular : ∃ s : ReductionSymbol, ¬ IsSingular s := ⟨.I 0, by simp⟩

/-- Non-vacuity witness for `IsMultiplicative`. -/
theorem exists_isMultiplicative : ∃ s : ReductionSymbol, IsMultiplicative s := ⟨.I 1, trivial⟩

/-- Non-tautology witness for `IsMultiplicative`. -/
theorem exists_not_isMultiplicative : ∃ s : ReductionSymbol, ¬ IsMultiplicative s := ⟨.I 0, id⟩

/-- Non-vacuity witness for `IsAdditive`. -/
theorem exists_isAdditive : ∃ s : ReductionSymbol, IsAdditive s := ⟨.II, trivial⟩

/-- Non-tautology witness for `IsAdditive`. -/
theorem exists_not_isAdditive : ∃ s : ReductionSymbol, ¬ IsAdditive s := ⟨.I 0, id⟩

/-- Non-vacuity witness for `IsNonReduced`. -/
theorem exists_isNonReduced : ∃ s : ReductionSymbol, IsNonReduced s := ⟨.IStar 0, trivial⟩

/-- Non-tautology witness for `IsNonReduced`. -/
theorem exists_not_isNonReduced : ∃ s : ReductionSymbol, ¬ IsNonReduced s := ⟨.I 0, id⟩

/-- Non-vacuity witness for `IsReduced`. -/
theorem exists_isReduced : ∃ s : ReductionSymbol, IsReduced s := ⟨.I 0, id⟩

/-- Non-tautology witness for `IsReduced`. -/
theorem exists_not_isReduced : ∃ s : ReductionSymbol, ¬ IsReduced s := ⟨.IStar 0, by simp⟩

/-- Non-vacuity witness for `IsReducible`. -/
theorem exists_isReducible : ∃ s : ReductionSymbol, IsReducible s := ⟨.I 2, by simp⟩

/-- Non-tautology witness for `IsReducible`. -/
theorem exists_not_isReducible : ∃ s : ReductionSymbol, ¬ IsReducible s := ⟨.I 1, by simp⟩

/-- Concrete witness that `.I 1` matches the valuation triple `(0, 0, 1)`. -/
private theorem matchesValuationTriple_I_one_witness :
    MatchesValuationTriple (.I 1) (0, 0, 1) := by simp

/-- Concrete witness that `.II` matches the valuation triple `(1, 1, 2)`. -/
private theorem matchesValuationTriple_II_witness :
    MatchesValuationTriple .II (1, 1, 2) := by simp

/-- Concrete witness that `.IStar 0` matches the valuation triple `(2, 3, 6)`. -/
private theorem matchesValuationTriple_IStar_zero_witness :
    MatchesValuationTriple (.IStar 0) (2, 3, 6) := by simp

/-- Concrete witness that `.IIIStar` matches the valuation triple `(3, 5, 9)`. -/
private theorem matchesValuationTriple_IIIStar_witness :
    MatchesValuationTriple .IIIStar (3, 5, 9) := by simp

/-- Non-vacuity witness for `MatchesValuationTriple`. -/
theorem exists_matchesValuationTriple :
    ∃ (s : ReductionSymbol) (v : ℕ × ℕ × ℕ), MatchesValuationTriple s v :=
  ⟨.I 1, (0, 0, 1), matchesValuationTriple_I_one_witness⟩

/-- Non-tautology witness for `MatchesValuationTriple`. -/
theorem exists_not_matchesValuationTriple :
    ∃ (s : ReductionSymbol) (v : ℕ × ℕ × ℕ), ¬ MatchesValuationTriple s v :=
  ⟨.I 0, (0, 0, 1), by simp⟩

/-- Concrete witness that `rationalSurfaceWitness` satisfies `IsRationalSurfaceConfig`. -/
theorem isRationalSurfaceConfig_rationalSurfaceWitness :
    IsRationalSurfaceConfig rationalSurfaceWitness := by
  simp [totalEulerNumber_rationalSurfaceWitness, totalRootLatticeRank_rationalSurfaceWitness]

/-- Concrete witness that `k3SurfaceWitness` does not satisfy `IsRationalSurfaceConfig`. -/
theorem not_isRationalSurfaceConfig_k3SurfaceWitness :
    ¬ IsRationalSurfaceConfig k3SurfaceWitness := by
  simp [totalEulerNumber_k3SurfaceWitness]

/-- Non-vacuity witness for `IsRationalSurfaceConfig`. -/
theorem exists_isRationalSurfaceConfig :
    ∃ fibres : Multiset ReductionSymbol, IsRationalSurfaceConfig fibres :=
  ⟨rationalSurfaceWitness, isRationalSurfaceConfig_rationalSurfaceWitness⟩

/-- Non-tautology witness for `IsRationalSurfaceConfig`. -/
theorem exists_not_isRationalSurfaceConfig :
    ∃ fibres : Multiset ReductionSymbol, ¬ IsRationalSurfaceConfig fibres :=
  ⟨k3SurfaceWitness, not_isRationalSurfaceConfig_k3SurfaceWitness⟩

/-- Concrete witness that `k3SurfaceWitness` satisfies `IsK3SurfaceConfig`. -/
theorem isK3SurfaceConfig_k3SurfaceWitness : IsK3SurfaceConfig k3SurfaceWitness := by
  simp [totalEulerNumber_k3SurfaceWitness, totalRootLatticeRank_k3SurfaceWitness]

/-- Concrete witness that `rationalSurfaceWitness` does not satisfy `IsK3SurfaceConfig`. -/
theorem not_isK3SurfaceConfig_rationalSurfaceWitness :
    ¬ IsK3SurfaceConfig rationalSurfaceWitness := by
  simp [totalEulerNumber_rationalSurfaceWitness]

/-- Non-vacuity witness for `IsK3SurfaceConfig`. -/
theorem exists_isK3SurfaceConfig :
    ∃ fibres : Multiset ReductionSymbol, IsK3SurfaceConfig fibres :=
  ⟨k3SurfaceWitness, isK3SurfaceConfig_k3SurfaceWitness⟩

/-- Non-tautology witness for `IsK3SurfaceConfig`. -/
theorem exists_not_isK3SurfaceConfig :
    ∃ fibres : Multiset ReductionSymbol, ¬ IsK3SurfaceConfig fibres :=
  ⟨rationalSurfaceWitness, not_isK3SurfaceConfig_rationalSurfaceWitness⟩

end ShiodaTateConfigurations

end PaperLib.ReductionSymbol

namespace PaperLib.AddCommGroup

/-- Rational Gram-determinant $\mathbb{Z}$-linear independence criterion for an additive
$\mathbb{Z}$-bilinear pairing $B : M \to_+ M \to_+ \mathbb{Q}$. -/
theorem linearIndependent_int_of_gram_det_ne_zero {M : Type*} [AddCommGroup M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : M →+ M →+ ℚ) (P : ι → M)
    (hdet : (Matrix.of fun i j : ι ↦ B (P i) (P j)).det ≠ 0) :
    LinearIndependent ℤ P := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  set G : Matrix ι ι ℚ := Matrix.of fun i j ↦ B (P i) (P j)
  have hvec : G.vecMul (fun i ↦ (c i : ℚ)) = 0 := by
    ext j; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, G, Matrix.of_apply]
    have hj : (B.flip (P j)) (∑ i : ι, c i • P i) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hj; simpa [zsmul_eq_mul] using hj
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
  have hinj := Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det G).mpr hunit)
  have hzero : (fun i : ι ↦ (c i : ℚ)) = 0 :=
    hinj (by dsimp only; rw [hvec, Matrix.zero_vecMul])
  intro i; exact Int.cast_eq_zero.mp (congrFun hzero i)

/-- Under `[Module.Finite ℤ M]`, a finite family with nonzero rational Gram determinant satisfies
`Fintype.card ι ≤ Module.finrank ℤ M`. -/
theorem card_le_finrank_int_of_gram_det_ne_zero {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : M →+ M →+ ℚ) (P : ι → M)
    (hdet : (Matrix.of fun i j : ι ↦ B (P i) (P j)).det ≠ 0) :
    Fintype.card ι ≤ Module.finrank ℤ M :=
  (linearIndependent_int_of_gram_det_ne_zero B P hdet).fintype_card_le_finrank

/-- Variant of `PaperLib.AddCommGroup.card_le_finrank_int_of_gram_det_ne_zero` assuming
`[AddGroup.FG M]`. -/
theorem card_le_finrank_int_of_gram_det_ne_zero_fg {M : Type*} [AddCommGroup M] [AddGroup.FG M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : M →+ M →+ ℚ) (P : ι → M)
    (hdet : (Matrix.of fun i j : ι ↦ B (P i) (P j)).det ≠ 0) :
    Fintype.card ι ≤ Module.finrank ℤ M := by
  have : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.mpr ‹_›
  exact card_le_finrank_int_of_gram_det_ne_zero B P hdet

end PaperLib.AddCommGroup

namespace PaperLib.WeierstrassCurve

open _root_.WeierstrassCurve

/-- Shioda--Tate Picard number $2 + \mathrm{finrank}_{\mathbb{Z}} W(F) +
\sum_{s \in \mathcal{F}} (m(s) - 1)$ of an elliptic surface with generic Weierstrass fibre `W`. -/
@[expose]
noncomputable def ellipticSurfacePicardNumber {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (fibres : Multiset TauCeti.ReductionSymbol) : ℕ :=
  PaperLib.ReductionSymbol.shiodaTatePicardNumber fibres (Module.finrank ℤ W.toAffine.Point)

/-- Definitional unfolding of `ellipticSurfacePicardNumber` via `shiodaTatePicardNumber`. -/
theorem ellipticSurfacePicardNumber_def {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (fibres : Multiset TauCeti.ReductionSymbol) :
    ellipticSurfacePicardNumber W fibres =
      PaperLib.ReductionSymbol.shiodaTatePicardNumber fibres (Module.finrank ℤ W.toAffine.Point) :=
  rfl

/-- Explicit sum formula for `ellipticSurfacePicardNumber`. -/
@[simp, grind =] theorem ellipticSurfacePicardNumber_eq {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (fibres : Multiset TauCeti.ReductionSymbol) :
    ellipticSurfacePicardNumber W fibres =
      2 + Module.finrank ℤ W.toAffine.Point +
        PaperLib.ReductionSymbol.totalRootLatticeRank fibres := rfl

/-- When `W.toAffine.Point` is finite, `ellipticSurfacePicardNumber W fibres` equals
`trivialLatticeRank fibres`. -/
theorem ellipticSurfacePicardNumber_of_finite {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [Finite W.toAffine.Point]
    (fibres : Multiset TauCeti.ReductionSymbol) :
    ellipticSurfacePicardNumber W fibres =
      PaperLib.ReductionSymbol.trivialLatticeRank fibres := by
  have h0 : Module.finrank ℤ W.toAffine.Point = 0 := by
    rw [Module.finrank_eq_zero_iff]; intro x
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℤ ↦ n • x)
    exact ⟨a - b, sub_ne_zero.mpr hab, by rw [sub_smul, heq, sub_self]⟩
  simp [h0]

/-- Given a surjective specialization homomorphism $\Phi : \mathrm{NS} \to_+ W(F)$ whose kernel has
$\mathbb{Z}$-rank `trivialLatticeRank fibres`, `Module.finrank ℤ NS` equals
`ellipticSurfacePicardNumber W fibres`. -/
theorem finrank_int_eq_ellipticSurfacePicardNumber {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (fibres : Multiset TauCeti.ReductionSymbol)
    {NS : Type*} [AddCommGroup NS] [Module.Finite ℤ NS]
    (Φ : NS →+ W.toAffine.Point) (hΦ : Function.Surjective Φ)
    (hker : Module.finrank ℤ Φ.ker = PaperLib.ReductionSymbol.trivialLatticeRank fibres) :
    Module.finrank ℤ NS = ellipticSurfacePicardNumber W fibres := by
  rw [PaperLib.ReductionSymbol.finrank_int_eq_add_of_surjective Φ hΦ, hker]
  simp only [ellipticSurfacePicardNumber_eq, PaperLib.ReductionSymbol.trivialLatticeRank_eq]
  omega

/-- Mordell--Weil rank lower bound from a nondegenerate rational Gram matrix under
`[Module.Finite ℤ W.toAffine.Point]`. -/
theorem card_le_finrank_point_of_gram_det_ne_zero {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [Module.Finite ℤ W.toAffine.Point]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : W.toAffine.Point →+ W.toAffine.Point →+ ℚ) (P : ι → W.toAffine.Point)
    (hdet : (Matrix.of fun i j : ι ↦ B (P i) (P j)).det ≠ 0) :
    Fintype.card ι ≤ Module.finrank ℤ W.toAffine.Point :=
  PaperLib.AddCommGroup.card_le_finrank_int_of_gram_det_ne_zero B P hdet

/-- Mordell--Weil rank lower bound from a nondegenerate rational Gram matrix under
`[AddGroup.FG W.toAffine.Point]`. -/
theorem card_le_finrank_point_of_gram_det_ne_zero_fg {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [AddGroup.FG W.toAffine.Point]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : W.toAffine.Point →+ W.toAffine.Point →+ ℚ) (P : ι → W.toAffine.Point)
    (hdet : (Matrix.of fun i j : ι ↦ B (P i) (P j)).det ≠ 0) :
    Fintype.card ι ≤ Module.finrank ℤ W.toAffine.Point :=
  PaperLib.AddCommGroup.card_le_finrank_int_of_gram_det_ne_zero_fg B P hdet

end PaperLib.WeierstrassCurve

end
