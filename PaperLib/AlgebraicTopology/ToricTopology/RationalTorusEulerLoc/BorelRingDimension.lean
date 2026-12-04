module

public import PaperLib.AlgebraicTopology.ToricTopology.RationalTorusEulerLoc.BorelTateLocalization
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.GlobalDimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmooth
import TauCeti.RingTheory.RegularLocalRing.GeometricallyRegular

/-!
# Regularity, Krull Dimension, and Global Dimension of Rational Torus Borel Rings

This module proves that for every compact torus `T^r` and closed subgroup `H ≤ T^r`, the rational
Borel ring `RationalBorelRing H` is a regular Noetherian ring of Krull dimension equal to `H.codim`,
and in particular `TauCeti.globalDimension.{v} (RationalBorelRing (⊥ : ClosedTorusSubgroup r)) ≤ r`
for every universe `v`.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.rationalBorelRing_isRegularRing`:
  `IsRegularRing (RationalBorelRing H)` for every closed subgroup `H ≤ T^r`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.ringKrullDim_rationalBorelRing`:
  `ringKrullDim (RationalBorelRing H) = H.codim`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.globalDimension_rationalBorelRing_bot_le`:
  `TauCeti.globalDimension.{v} (RationalBorelRing (⊥ : ClosedTorusSubgroup r)) ≤ r`.

## References

- J. P. C. Greenlees, *Rational torus-equivariant stable homotopy II: the algebra of the standard
  model*, J. Pure Appl. Algebra 216 (2012), 2541–2582.
-/

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

universe v

public section

/-- Every rational Borel ring `RationalBorelRing H` is a regular ring (via polynomial smoothness
over `ℚ` and `GeometricallyRegular`). -/
theorem rationalBorelRing_isRegularRing {r : ℕ} (H : ClosedTorusSubgroup r) :
    IsRegularRing (RationalBorelRing H) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card (Fin H.codim)) ℚ
      (MvPolynomial (Fin H.codim) ℚ) :=
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial ℚ (Fin H.codim)
  have : Algebra.Smooth ℚ (MvPolynomial (Fin H.codim) ℚ) := inferInstance
  have : TauCeti.Excellence.GeometricallyRegular ℚ (MvPolynomial (Fin H.codim) ℚ) :=
    TauCeti.Excellence.GeometricallyRegular.of_smooth
  have : TauCeti.Excellence.GeometricallyRegular ℚ (RationalBorelRing H) :=
    (rationalBorelRingEquivMvPolynomial H).symm.geometricallyRegular
  exact TauCeti.Excellence.GeometricallyRegular.isRegularRing (k := ℚ)

/-- The Krull dimension of `RationalBorelRing H` equals the codimension `H.codim`. -/
theorem ringKrullDim_rationalBorelRing {r : ℕ} (H : ClosedTorusSubgroup r) :
    ringKrullDim (RationalBorelRing H) = (H.codim : WithBot ℕ∞) := by
  have h1 : ringKrullDim (RationalBorelRing H) = ringKrullDim (MvPolynomial (Fin H.codim) ℚ) :=
    ringKrullDim_eq_of_ringEquiv (rationalBorelRingEquivMvPolynomial H).toRingEquiv
  rw [h1, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The top rational Borel ring `R_⊥ = H^*(BT^r; ℚ)` has global homological dimension at most
the torus rank `r`. -/
theorem globalDimension_rationalBorelRing_bot_le (r : ℕ) :
    TauCeti.globalDimension.{v} (RationalBorelRing (⊥ : ClosedTorusSubgroup r)) ≤
      (r : WithBot ℕ∞) := by
  have : IsRegularRing (RationalBorelRing (⊥ : ClosedTorusSubgroup r)) :=
    rationalBorelRing_isRegularRing ⊥
  exact TauCeti.IsRegularRing.globalDimension_le_ringKrullDim.trans_eq
    (by rw [ringKrullDim_rationalBorelRing, ClosedTorusSubgroup.codim_bot])

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
