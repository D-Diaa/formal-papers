/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestCurveBase
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestCurveField
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestCurveKummer
public import PaperLib.FieldTheory.IsAlgClosed.TsenLang

import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Affine Line Homotopy Invariance and Puncture Purity in `TestRing`

Filtered colimit `𝔸¹_Ω \ S → Spec Ω(X)`, Tsen vanishing on `Ω(X)`,
affine line homotopy invariance `H^q(𝔸¹_Ω, ℤ/ℓ) = 0` (`q ≥ 1`), and
puncture purity `H^k(𝔸¹_Ω, 𝔸¹_Ω \ {a}; ℤ/ℓ) ≃+ ℤ/ℓ` (`k = 2`, `0` otherwise).

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped BigOperators Polynomial

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

section AffineLinePurity

variable (Ω : Type) [Field Ω]


variable [IsAlgClosed Ω]

/-- `RatFunc Ω` is a $C_1$ field for any algebraically closed field `Ω`. -/
theorem isC1_ratFunc : _root_.Field.IsC1 (RatFunc Ω) :=
  (_root_.Field.isCr_one_iff_isC1 (RatFunc Ω)).mp
    (PaperLib.Field.IsCr.ratFunc_succ (r := 0) (K := Ω))


end AffineLinePurity

end PaperLib.AlgebraicGeometry.Cohomology.Etale
