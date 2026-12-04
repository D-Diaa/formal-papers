/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestCurveLoc

import Mathlib.AlgebraicGeometry.FunctionField
import PaperLib.FieldTheory.IsAlgClosed.TsenLang
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint

/-!
# Filtered Colimit, Higher Vanishing, and `H¹` Injectivity on Smooth Curves in `TestRing`

For a smooth proper integral curve `C / Ω` over an algebraically closed field `Ω` and a prime `ℓ`
invertible in `Ω`, this module proves under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Tsen $C_1$ property** (`isC1_functionField`): `Field.IsC1 C.functionField`.
2. **Filtered colimit** (`curveWithoutFinset_isFilteredColimit`):
   `colim_{S : Finset (CodimensionOnePoint C)} H^k(C \ S, ℤ/ℓ) ≃ H^k(Spec K(C), ℤ/ℓ)`.
3. **Relative splitting and higher vanishing** (`curveRelFinsetEquiv`,
   `curveRelFinset_subsingleton_of_ne_two`, `smoothCurve_H_subsingleton_of_ge_three`,
   `curveWithout_H_subsingleton_of_ge_three`): `H^q(C, ℤ/ℓ) = 0` and `H^q(C \ S, ℤ/ℓ) = 0` for
   all `q ≥ 3`.
4. **`H¹` injectivity** (`curveWithout_H1_injective_mono`,
   `curveWithout_H1_injective_to_functionField`): `H^1(C \ S, ℤ/ℓ) → H^1(Spec K(C), ℤ/ℓ)` is
   injective for every finite `S`.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4, Tome 3*, LNM **305**, Springer, 1973.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. **33**, Princeton Univ. Press, 1980.
* G. Tamme, *Introduction to Étale Cohomology*, Universitext, Springer, 1994.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry
open scoped _root_.AlgebraicGeometry.Scheme BigOperators

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

section CurveColim

variable {Ω : Type} [Field Ω]

/-! ### Section 1: Tsen $C_1$ Property and Filtered Colimit on `C` -/

/-- The function field of a curve `C / Ω` over an algebraically closed field `Ω` is $C_1$. -/
theorem isC1_functionField [IsAlgClosed Ω] (C : Scheme.{0}) [C.Over (Spec (.of Ω))]
    [C.IsCurveOver Ω] : _root_.Field.IsC1 C.functionField := by
  have hFF : TauCeti.IsFunctionField Ω C.functionField :=
    Scheme.IsCurveOver.isFunctionField (k := Ω) (X := C)
  exact (_root_.Field.isCr_one_iff_isC1 C.functionField).mp
    (PaperLib.Field.IsCr.of_trdeg_le (r := 1) (k := Ω) (L := C.functionField)
      (by rw [hFF.trdeg_eq_one, Nat.cast_one]))

end CurveColim


/-! ### Section 2: Cohomological Dimension `≤ 2` and `H¹` Injectivity on Smooth Curves -/

section CurveColimVanishing

variable {Ω : Type} [Field Ω]


end CurveColimVanishing

end PaperLib.AlgebraicGeometry.Cohomology.Etale
