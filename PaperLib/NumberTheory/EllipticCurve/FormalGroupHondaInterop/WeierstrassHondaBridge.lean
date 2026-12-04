/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.FormalGroup.Honda
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic

import PaperLib.RingTheory.FormalGroup.HondaRecurrence
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Inverse
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.WExpansion
import TauCeti.RingTheory.FormalGroup.BaseChange
import TauCeti.RingTheory.FormalGroup.Height.Basic
import TauCeti.RingTheory.FormalGroup.Height.Classification
import TauCeti.RingTheory.FormalGroup.NSMul.Basic
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.SelfConvolution

/-!
# Weierstrass Formal Group Expansions, Base Change, and Honda Formal Group Interoperability

This module bridges the formal group law of a Weierstrass curve (`WeierstrassCurve.formalGroup`,
`WeierstrassCurve.formalW`, `WeierstrassCurve.formalU`, and `WeierstrassCurve.formalInverseDenom`)
with Honda's canonical height-`h` `p`-typical formal group laws (`FormalGroup.hondaFormalGroup`):

1. **Low-degree Weierstrass `w`- and `u`-expansion coefficients
   (`PaperLib.NumberTheory.EllipticCurve.formalWCoeff_four` through
   `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_seven`,
   `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_leadingTerms_simp`,
   `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_short_eight`,
   `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_short_leadingTerms`,
   `PaperLib.NumberTheory.EllipticCurve.formalUCoeff_zero` through
   `PaperLib.NumberTheory.EllipticCurve.formalUCoeff_four`,
   `PaperLib.NumberTheory.EllipticCurve.coeff_formalInverseDenom_of_two_le`)**: explicit closed
   formulas for the leading coefficients of `w(z)` up to degree `7` in full generality, degree `8`
   when `a₁ = a₂ = 0` (for arbitrary `a₃, a₄, a₆`), and degree `9` in short Weierstrass form
   (`a₁ = a₂ = a₃ = 0`), where all five Weierstrass coefficients `a₁, a₂, a₃, a₄, a₆` appear
   explicitly, together with `u(z)` and `formalInverseDenom` expansions and power-series orders.
2. **Ring-homomorphism and algebra base-change invariance
   (`PaperLib.NumberTheory.EllipticCurve.weierstrassBaseChange_formalW_compat`,
   `PaperLib.NumberTheory.EllipticCurve.weierstrassBaseChange_honda_compat`)**: functoriality of
   `formalWCoeff`, `formalUCoeff`, `formalW`, `formalU`, `formalInverseDenom`, `formalInverse`,
   `wEquationRHS`, `formalGroup`, `nsmulSeries`, and `hasseInvariant` under ring homomorphisms,
   algebra base change, composition, and scalar towers, paired with
   `FormalGroup.map_hondaFormalGroup`.
3. **Finite-height and supersingular height-two Weierstrass–Honda comparison
   (`PaperLib.NumberTheory.EllipticCurve.weierstrass_height_eq_honda_tfae`,
   `PaperLib.NumberTheory.EllipticCurve.weierstrass_hasseInvariant_eq_honda_of_one_lt_height`,
   `PaperLib.NumberTheory.EllipticCurve.supersingularHeightTwo_profile_of_field`,
   `PaperLib.NumberTheory.EllipticCurve.supersingularHeightTwo_hondaComparison`)**: base-change
   permanence of formal-group height for Weierstrass curves, equivalence between height `h`,
   `[p]`-series order `p ^ h`, and formal group isomorphism to
   `FormalGroup.hondaFormalGroup p h K` over separably closed fields of characteristic `p`, Hasse
   invariant vanishing and Honda comparison for height `h > 1`, and the full supersingular
   height-two comparison package with Landweber height ideals.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_four`,
  `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_five`,
  `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_six`,
  `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_seven`,
  `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_leadingTerms_simp`: general `w`-expansion
  coefficients in degrees `4` through `7`.
* `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_short_four`,
  `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_short_five`,
  `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_short_six`,
  `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_short_seven`,
  `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_short_eight`,
  `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_short_nine`,
  `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_short_leadingTerms`: vanishing and closed-form
  `w` coefficients up to degree `9` when low-weight Weierstrass coefficients vanish.
* `PaperLib.NumberTheory.EllipticCurve.formalUCoeff_zero`,
  `PaperLib.NumberTheory.EllipticCurve.formalUCoeff_one`,
  `PaperLib.NumberTheory.EllipticCurve.formalUCoeff_two`,
  `PaperLib.NumberTheory.EllipticCurve.formalUCoeff_three`,
  `PaperLib.NumberTheory.EllipticCurve.formalUCoeff_four`,
  `PaperLib.NumberTheory.EllipticCurve.coeff_formalW_leadingTerms`,
  `PaperLib.NumberTheory.EllipticCurve.coeff_formalU_leadingTerms`,
  `PaperLib.NumberTheory.EllipticCurve.order_formalU`,
  `PaperLib.NumberTheory.EllipticCurve.order_formalW`: unit-series coefficients and exact
  power-series orders.
* `PaperLib.NumberTheory.EllipticCurve.coeff_formalInverseDenom_of_two_le`,
  `PaperLib.NumberTheory.EllipticCurve.coeff_zero_formalInverseDenom`,
  `PaperLib.NumberTheory.EllipticCurve.coeff_one_formalInverseDenom`,
  `PaperLib.NumberTheory.EllipticCurve.coeff_two_formalInverseDenom`,
  `PaperLib.NumberTheory.EllipticCurve.coeff_three_formalInverseDenom`,
  `PaperLib.NumberTheory.EllipticCurve.coeff_four_formalInverseDenom`: coefficients of
  `W.formalInverseDenom`.
* `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_map`,
  `PaperLib.NumberTheory.EllipticCurve.formalUCoeff_map`,
  `PaperLib.NumberTheory.EllipticCurve.formalU_map`,
  `PaperLib.NumberTheory.EllipticCurve.formalW_baseChange`,
  `PaperLib.NumberTheory.EllipticCurve.formalU_baseChange`,
  `PaperLib.NumberTheory.EllipticCurve.formalWCoeff_baseChange`,
  `PaperLib.NumberTheory.EllipticCurve.formalUCoeff_baseChange`,
  `PaperLib.NumberTheory.EllipticCurve.formalGroup_baseChange`,
  `PaperLib.NumberTheory.EllipticCurve.weierstrassBaseChange_formalW_compat`,
  `PaperLib.NumberTheory.EllipticCurve.formalInverseDenom_baseChange`,
  `PaperLib.NumberTheory.EllipticCurve.formalInverse_baseChange`,
  `PaperLib.NumberTheory.EllipticCurve.wEquationRHS_baseChange`,
  `PaperLib.NumberTheory.EllipticCurve.formalW_map_comp`,
  `PaperLib.NumberTheory.EllipticCurve.formalGroup_map_comp`,
  `PaperLib.NumberTheory.EllipticCurve.formalW_baseChange_tower`,
  `PaperLib.NumberTheory.EllipticCurve.formalGroup_baseChange_tower`,
  `PaperLib.NumberTheory.EllipticCurve.nsmulSeries_formalGroup_baseChange`,
  `PaperLib.NumberTheory.EllipticCurve.hasseInvariant_formalGroup_baseChange`,
  `PaperLib.NumberTheory.EllipticCurve.weierstrassBaseChange_honda_compat`: ring-homomorphism,
  algebra base-change, composition, and scalar-tower functoriality.
* `PaperLib.NumberTheory.EllipticCurve.weierstrass_height_baseChange`,
  `PaperLib.NumberTheory.EllipticCurve.weierstrass_height_eq_iff_order_nsmulSeries_eq`,
  `PaperLib.NumberTheory.EllipticCurve.weierstrass_height_eq_honda_tfae`,
  `PaperLib.NumberTheory.EllipticCurve.weierstrass_not_isOrdinary_of_one_lt_height`,
  `PaperLib.NumberTheory.EllipticCurve.weierstrass_hasseInvariant_eq_zero_of_one_lt_height`,
  `PaperLib.NumberTheory.EllipticCurve.weierstrass_hasseInvariant_eq_honda_of_one_lt_height`,
  `PaperLib.NumberTheory.EllipticCurve.supersingularHeightTwo_profile_of_field`,
  `PaperLib.NumberTheory.EllipticCurve.supersingularHeightTwo_hondaComparison`: finite-height
  Weierstrass–Honda comparison, Hasse-invariant vanishing, and supersingular height-two profile.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, Chapter IV, doi:10.1007/978-0-387-09494-6.
* T. Honda, *On the theory of commutative formal groups*, Journal of the Mathematical Society of
  Japan 22(2) (1970), 213--246, doi:10.2969/jmsj/02220213.
* M. Hazewinkel, *Formal Groups and Applications*, Pure and Applied Mathematics 78, Academic Press,
  1978, ISBN 0-12-335150-2; reprinted AMS Chelsea Publishing, 2012.
* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Annals of Mathematics
  81(2) (1965), 380--387.
* A. Fröhlich, *Formal Groups*, Lecture Notes in Mathematics 74, Springer, 1968.

## Tags

elliptic curve, Weierstrass curve, formal group, w-expansion, base change, Honda formal group,
height, Hasse invariant, supersingular
-/

public section

namespace PaperLib.NumberTheory.EllipticCurve

/-! ### Low-degree Weierstrass `w`- and `u`-expansion coefficients -/

section LowDegreeWeierstrass

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

private theorem selfConvTwo_formalWCoeff_of_lt {n : ℕ} (hn : n < 6) :
    PowerSeries.selfConvTwo W.formalWCoeff n = 0 :=
  PowerSeries.selfConvTwo_eq_zero (d := 3) (fun _ hk ↦ W.formalWCoeff_eq_zero_of_lt hk)
    (by omega)

private theorem selfConvThree_formalWCoeff_of_lt {n : ℕ} (hn : n < 9) :
    PowerSeries.selfConvThree W.formalWCoeff n = 0 :=
  PowerSeries.selfConvThree_eq_zero (d := 3) (fun _ hk ↦ W.formalWCoeff_eq_zero_of_lt hk)
    (by omega)

private theorem selfConvTwo_formalWCoeff_six :
    PowerSeries.selfConvTwo W.formalWCoeff 6 = 1 := by
  rw [PowerSeries.selfConvTwo_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  simp [W.formalWCoeff_zero, W.formalWCoeff_one, W.formalWCoeff_two, W.formalWCoeff_three]

/-- Degree-`4` coefficient of the Weierstrass `w`-expansion: `w₄ = a₁`. -/
@[scoped simp, scoped grind =]
theorem formalWCoeff_four : W.formalWCoeff 4 = W.a₁ := by
  rw [W.formalWCoeff_recurrence (by decide : 3 < 4)]
  simp only [show (4 : ℕ) - 1 = 3 by rfl, show (4 : ℕ) - 2 = 2 by rfl]
  rw [W.formalWCoeff_three, W.formalWCoeff_two,
    selfConvTwo_formalWCoeff_of_lt W (by decide : 4 < 6),
    selfConvTwo_formalWCoeff_of_lt W (by decide : 3 < 6),
    selfConvThree_formalWCoeff_of_lt W (by decide : 4 < 9)]
  ring

/-- Degree-`5` coefficient of the Weierstrass `w`-expansion: `w₅ = a₁ ^ 2 + a₂`. -/
@[scoped simp, scoped grind =]
theorem formalWCoeff_five : W.formalWCoeff 5 = W.a₁ ^ 2 + W.a₂ := by
  rw [W.formalWCoeff_recurrence (by decide : 3 < 5)]
  simp only [show (5 : ℕ) - 1 = 4 by rfl, show (5 : ℕ) - 2 = 3 by rfl]
  rw [formalWCoeff_four, W.formalWCoeff_three,
    selfConvTwo_formalWCoeff_of_lt W (by decide : 5 < 6),
    selfConvTwo_formalWCoeff_of_lt W (by decide : 4 < 6),
    selfConvThree_formalWCoeff_of_lt W (by decide : 5 < 9)]
  ring

/-- Degree-`6` coefficient of the Weierstrass `w`-expansion: `w₆ = a₁ ^ 3 + 2 * a₁ * a₂ + a₃`. -/
@[scoped simp, scoped grind =]
theorem formalWCoeff_six : W.formalWCoeff 6 = W.a₁ ^ 3 + 2 * W.a₁ * W.a₂ + W.a₃ := by
  rw [W.formalWCoeff_recurrence (by decide : 3 < 6)]
  simp only [show (6 : ℕ) - 1 = 5 by rfl, show (6 : ℕ) - 2 = 4 by rfl]
  rw [formalWCoeff_five, formalWCoeff_four,
    selfConvTwo_formalWCoeff_six,
    selfConvTwo_formalWCoeff_of_lt W (by decide : 5 < 6),
    selfConvThree_formalWCoeff_of_lt W (by decide : 6 < 9)]
  ring

private theorem selfConvTwo_formalWCoeff_seven :
    PowerSeries.selfConvTwo W.formalWCoeff 7 = 2 * W.a₁ := by
  rw [PowerSeries.selfConvTwo_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  simp only [show (7 : ℕ) - 0 = 7 by rfl, show (7 : ℕ) - 1 = 6 by rfl,
    show (7 : ℕ) - 2 = 5 by rfl, show (7 : ℕ) - 3 = 4 by rfl,
    show (7 : ℕ) - 4 = 3 by rfl, show (7 : ℕ) - 5 = 2 by rfl,
    show (7 : ℕ) - 6 = 1 by rfl, show (7 : ℕ) - 7 = 0 by rfl,
    W.formalWCoeff_zero, W.formalWCoeff_one, W.formalWCoeff_two, W.formalWCoeff_three,
    formalWCoeff_four]
  ring

/-- Degree-`7` coefficient of the Weierstrass `w`-expansion:
`w₇ = a₁ ^ 4 + 3 * a₁ ^ 2 * a₂ + 3 * a₁ * a₃ + a₂ ^ 2 + a₄`. -/
@[scoped simp, scoped grind =]
theorem formalWCoeff_seven :
    W.formalWCoeff 7 =
      W.a₁ ^ 4 + 3 * W.a₁ ^ 2 * W.a₂ + 3 * W.a₁ * W.a₃ + W.a₂ ^ 2 + W.a₄ := by
  rw [W.formalWCoeff_recurrence (by decide : 3 < 7)]
  simp only [show (7 : ℕ) - 1 = 6 by rfl, show (7 : ℕ) - 2 = 5 by rfl]
  rw [formalWCoeff_six, formalWCoeff_five,
    selfConvTwo_formalWCoeff_seven,
    selfConvTwo_formalWCoeff_six,
    selfConvThree_formalWCoeff_of_lt W (by decide : 7 < 9)]
  ring

/-- Bundled leading coefficients of `W.formalWCoeff` for degrees `0` through `7`. -/
theorem formalWCoeff_leadingTerms_simp :
    W.formalWCoeff 0 = 0 ∧
      W.formalWCoeff 1 = 0 ∧
      W.formalWCoeff 2 = 0 ∧
      W.formalWCoeff 3 = 1 ∧
      W.formalWCoeff 4 = W.a₁ ∧
      W.formalWCoeff 5 = W.a₁ ^ 2 + W.a₂ ∧
      W.formalWCoeff 6 = W.a₁ ^ 3 + 2 * W.a₁ * W.a₂ + W.a₃ ∧
      W.formalWCoeff 7 =
        W.a₁ ^ 4 + 3 * W.a₁ ^ 2 * W.a₂ + 3 * W.a₁ * W.a₃ + W.a₂ ^ 2 + W.a₄ :=
  ⟨W.formalWCoeff_zero, W.formalWCoeff_one, W.formalWCoeff_two, W.formalWCoeff_three,
    formalWCoeff_four W, formalWCoeff_five W, formalWCoeff_six W, formalWCoeff_seven W⟩

private theorem selfConvTwo_formalWCoeff_eight_short (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) :
    PowerSeries.selfConvTwo W.formalWCoeff 8 = 0 := by
  rw [PowerSeries.selfConvTwo_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  simp only [show (8 : ℕ) - 0 = 8 by rfl, show (8 : ℕ) - 1 = 7 by rfl,
    show (8 : ℕ) - 2 = 6 by rfl, show (8 : ℕ) - 3 = 5 by rfl,
    show (8 : ℕ) - 4 = 4 by rfl, show (8 : ℕ) - 5 = 3 by rfl,
    show (8 : ℕ) - 6 = 2 by rfl, show (8 : ℕ) - 7 = 1 by rfl,
    show (8 : ℕ) - 8 = 0 by rfl,
    W.formalWCoeff_zero, W.formalWCoeff_one, W.formalWCoeff_two, W.formalWCoeff_three,
    formalWCoeff_four, formalWCoeff_five, h₁, h₂]
  ring

private theorem selfConvThree_formalWCoeff_nine :
    PowerSeries.selfConvThree W.formalWCoeff 9 = 1 := by
  rw [PowerSeries.selfConvThree_def]
  have hterm : ∀ i ∈ Finset.range 10,
      (∑ j ∈ Finset.range (9 - i + 1),
        W.formalWCoeff i * W.formalWCoeff j * W.formalWCoeff (9 - i - j)) =
      if i = 3 then 1 else 0 := by
    intro i _hi
    by_cases hi3 : i < 3
    · simp only [W.formalWCoeff_eq_zero_of_lt hi3, zero_mul, Finset.sum_const_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm
    · by_cases hieq : i = 3
      · subst hieq
        simp only [↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        simp [W.formalWCoeff_zero, W.formalWCoeff_one, W.formalWCoeff_two, W.formalWCoeff_three]
      · have hi4 : 4 ≤ i := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hieq h).elim]
        refine Finset.sum_eq_zero fun j _hj ↦ ?_
        by_cases hj3 : j < 3
        · simp [W.formalWCoeff_eq_zero_of_lt hj3]
        · have hk3 : 9 - i - j < 3 := by omega
          simp [W.formalWCoeff_eq_zero_of_lt hk3]
  rw [Finset.sum_congr rfl hterm]
  simp

/-- Degree-`4` `w`-coefficient vanishes when `a₁ = 0`. -/
theorem formalWCoeff_short_four (h₁ : W.a₁ = 0) : W.formalWCoeff 4 = 0 := by
  rw [formalWCoeff_four, h₁]

/-- Degree-`5` `w`-coefficient vanishes when `a₁ = a₂ = 0`. -/
theorem formalWCoeff_short_five (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) : W.formalWCoeff 5 = 0 := by
  rw [formalWCoeff_five, h₁, h₂]
  ring

/-- Degree-`6` `w`-coefficient vanishes for a short Weierstrass curve (`a₁ = a₂ = a₃ = 0`). -/
theorem formalWCoeff_short_six (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    W.formalWCoeff 6 = 0 := by
  rw [formalWCoeff_six, h₁, h₂, h₃]
  ring

/-- Degree-`7` `w`-coefficient of a short Weierstrass curve equals `a₄`. -/
theorem formalWCoeff_short_seven (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    W.formalWCoeff 7 = W.a₄ := by
  rw [formalWCoeff_seven, h₁, h₂, h₃]
  ring

/-- Degree-`8` `w`-coefficient vanishes whenever `a₁ = a₂ = 0` (independent of `a₃`, `a₄`, `a₆`). -/
theorem formalWCoeff_short_eight (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) :
    W.formalWCoeff 8 = 0 := by
  rw [W.formalWCoeff_recurrence (by decide : 3 < 8)]
  simp only [show (8 : ℕ) - 1 = 7 by rfl]
  rw [h₁, h₂, selfConvTwo_formalWCoeff_eight_short W h₁ h₂,
    selfConvTwo_formalWCoeff_seven, h₁,
    selfConvThree_formalWCoeff_of_lt W (by decide : 8 < 9)]
  ring

/-- Degree-`9` `w`-coefficient of a short Weierstrass curve equals `a₆`. -/
theorem formalWCoeff_short_nine (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    W.formalWCoeff 9 = W.a₆ := by
  rw [W.formalWCoeff_recurrence (by decide : 3 < 9)]
  simp only [show (9 : ℕ) - 1 = 8 by rfl]
  rw [h₁, h₂, h₃, selfConvTwo_formalWCoeff_eight_short W h₁ h₂,
    selfConvThree_formalWCoeff_nine]
  ring

/-- Bundled leading `w`-expansion coefficients through degree `9` for a short Weierstrass curve
(`a₁ = a₂ = a₃ = 0`), exposing both `a₄` at degree `7` and `a₆` at degree `9`. -/
theorem formalWCoeff_short_leadingTerms (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    W.formalWCoeff 0 = 0 ∧
      W.formalWCoeff 1 = 0 ∧
      W.formalWCoeff 2 = 0 ∧
      W.formalWCoeff 3 = 1 ∧
      W.formalWCoeff 4 = 0 ∧
      W.formalWCoeff 5 = 0 ∧
      W.formalWCoeff 6 = 0 ∧
      W.formalWCoeff 7 = W.a₄ ∧
      W.formalWCoeff 8 = 0 ∧
      W.formalWCoeff 9 = W.a₆ :=
  ⟨W.formalWCoeff_zero, W.formalWCoeff_one, W.formalWCoeff_two, W.formalWCoeff_three,
    formalWCoeff_short_four W h₁, formalWCoeff_short_five W h₁ h₂,
    formalWCoeff_short_six W h₁ h₂ h₃, formalWCoeff_short_seven W h₁ h₂ h₃,
    formalWCoeff_short_eight W h₁ h₂, formalWCoeff_short_nine W h₁ h₂ h₃⟩

/-- Constant coefficient of the unit series `u(z)` is `1`. -/
@[scoped grind =]
theorem formalUCoeff_zero : W.formalUCoeff 0 = 1 := by
  rw [W.formalUCoeff_apply, W.formalWCoeff_three]

/-- Degree-`1` coefficient of `u(z)` is `a₁`. -/
@[scoped grind =]
theorem formalUCoeff_one : W.formalUCoeff 1 = W.a₁ := by
  rw [W.formalUCoeff_apply, formalWCoeff_four]

/-- Degree-`2` coefficient of `u(z)` is `a₁ ^ 2 + a₂`. -/
@[scoped grind =]
theorem formalUCoeff_two : W.formalUCoeff 2 = W.a₁ ^ 2 + W.a₂ := by
  rw [W.formalUCoeff_apply, formalWCoeff_five]

/-- Degree-`3` coefficient of `u(z)` is `a₁ ^ 3 + 2 * a₁ * a₂ + a₃`. -/
@[scoped grind =]
theorem formalUCoeff_three : W.formalUCoeff 3 = W.a₁ ^ 3 + 2 * W.a₁ * W.a₂ + W.a₃ := by
  rw [W.formalUCoeff_apply, formalWCoeff_six]

/-- Degree-`4` coefficient of `u(z)` is
`a₁ ^ 4 + 3 * a₁ ^ 2 * a₂ + 3 * a₁ * a₃ + a₂ ^ 2 + a₄`. -/
@[scoped grind =]
theorem formalUCoeff_four :
    W.formalUCoeff 4 =
      W.a₁ ^ 4 + 3 * W.a₁ ^ 2 * W.a₂ + 3 * W.a₁ * W.a₃ + W.a₂ ^ 2 + W.a₄ := by
  rw [W.formalUCoeff_apply, formalWCoeff_seven]

/-- Power-series coefficient form of the leading terms of `W.formalW` (degrees `3` through `7`). -/
theorem coeff_formalW_leadingTerms :
    PowerSeries.coeff 3 W.formalW = 1 ∧
      PowerSeries.coeff 4 W.formalW = W.a₁ ∧
      PowerSeries.coeff 5 W.formalW = W.a₁ ^ 2 + W.a₂ ∧
      PowerSeries.coeff 6 W.formalW = W.a₁ ^ 3 + 2 * W.a₁ * W.a₂ + W.a₃ ∧
      PowerSeries.coeff 7 W.formalW =
        W.a₁ ^ 4 + 3 * W.a₁ ^ 2 * W.a₂ + 3 * W.a₁ * W.a₃ + W.a₂ ^ 2 + W.a₄ := by
  simp only [W.coeff_formalW]
  exact ⟨W.formalWCoeff_three, formalWCoeff_four W, formalWCoeff_five W,
    formalWCoeff_six W, formalWCoeff_seven W⟩

/-- Power-series coefficient form of the leading terms of `W.formalU` (degrees `0` through `4`). -/
theorem coeff_formalU_leadingTerms :
    PowerSeries.coeff 0 W.formalU = 1 ∧
      PowerSeries.coeff 1 W.formalU = W.a₁ ∧
      PowerSeries.coeff 2 W.formalU = W.a₁ ^ 2 + W.a₂ ∧
      PowerSeries.coeff 3 W.formalU = W.a₁ ^ 3 + 2 * W.a₁ * W.a₂ + W.a₃ ∧
      PowerSeries.coeff 4 W.formalU =
        W.a₁ ^ 4 + 3 * W.a₁ ^ 2 * W.a₂ + 3 * W.a₁ * W.a₃ + W.a₂ ^ 2 + W.a₄ := by
  simp only [W.coeff_formalU]
  exact ⟨formalUCoeff_zero W, formalUCoeff_one W, formalUCoeff_two W,
    formalUCoeff_three W, formalUCoeff_four W⟩

/-- Over any nontrivial commutative ring, the unit part `W.formalU` has order `0`. -/
theorem order_formalU [Nontrivial R] : W.formalU.order = 0 := by
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, PowerSeries.order_eq_nat]
  refine ⟨?_, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  rw [W.coeff_formalU, formalUCoeff_zero]
  exact one_ne_zero

/-- Over any nontrivial commutative ring, the Weierstrass `w`-expansion `W.formalW` has exact
order `3`. -/
theorem order_formalW [Nontrivial R] : W.formalW.order = 3 := by
  rw [W.formalW_eq_X_pow_mul_formalU]
  exact PowerSeries.order_X_pow_mul_of_constantCoeff_ne_zero
    (by rw [W.constantCoeff_formalU]; exact one_ne_zero) 3

/-- For every `n ≥ 2`, the degree-`n` coefficient of `W.formalInverseDenom` is
`-(W.a₃ * W.formalWCoeff n)`. -/
theorem coeff_formalInverseDenom_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n W.formalInverseDenom = -(W.a₃ * W.formalWCoeff n) := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  rw [W.formalInverseDenom_def, map_sub, map_sub, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim), PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    ite_eq_right_iff.mpr (fun h ↦ (hn1 h).elim), mul_zero, sub_zero, zero_sub,
    PowerSeries.coeff_C_mul, W.coeff_formalW]

/-- Constant coefficient of `W.formalInverseDenom` is `1`. -/
@[scoped simp, scoped grind =]
theorem coeff_zero_formalInverseDenom : PowerSeries.coeff 0 W.formalInverseDenom = 1 := by
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using W.constantCoeff_formalInverseDenom

/-- Linear coefficient of `W.formalInverseDenom` is `-W.a₁`. -/
@[scoped simp, scoped grind =]
theorem coeff_one_formalInverseDenom : PowerSeries.coeff 1 W.formalInverseDenom = -W.a₁ := by
  rw [W.formalInverseDenom_def, map_sub, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, W.coeff_formalW,
    W.formalWCoeff_one]
  simp

/-- Quadratic coefficient of `W.formalInverseDenom` vanishes. -/
@[scoped simp, scoped grind =]
theorem coeff_two_formalInverseDenom : PowerSeries.coeff 2 W.formalInverseDenom = 0 := by
  rw [coeff_formalInverseDenom_of_two_le W (by decide : 2 ≤ 2), W.formalWCoeff_two, mul_zero,
    neg_zero]

/-- Cubic coefficient of `W.formalInverseDenom` is `-W.a₃`. -/
@[scoped simp, scoped grind =]
theorem coeff_three_formalInverseDenom : PowerSeries.coeff 3 W.formalInverseDenom = -W.a₃ := by
  rw [coeff_formalInverseDenom_of_two_le W (by decide : 2 ≤ 3), W.formalWCoeff_three, mul_one]

/-- Degree-`4` coefficient of `W.formalInverseDenom` is `-(W.a₃ * W.a₁)`. -/
@[scoped simp, scoped grind =]
theorem coeff_four_formalInverseDenom :
    PowerSeries.coeff 4 W.formalInverseDenom = -(W.a₃ * W.a₁) := by
  rw [coeff_formalInverseDenom_of_two_le W (by decide : 2 ≤ 4), formalWCoeff_four]

end LowDegreeWeierstrass

/-! ### Ring-homomorphism and algebra base-change invariance -/

section BaseChangeCompat

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- `formalWCoeff` commutes with ring homomorphisms `φ : R →+* S`. -/
@[scoped simp, scoped grind =]
theorem formalWCoeff_map (W : WeierstrassCurve R) (φ : R →+* S) (n : ℕ) :
    (W.map φ).formalWCoeff n = φ (W.formalWCoeff n) := by
  rw [← (W.map φ).coeff_formalW, W.map_formalW, PowerSeries.coeff_map, W.coeff_formalW]

/-- `formalUCoeff` commutes with ring homomorphisms `φ : R →+* S`. -/
@[scoped grind =]
theorem formalUCoeff_map (W : WeierstrassCurve R) (φ : R →+* S) (n : ℕ) :
    (W.map φ).formalUCoeff n = φ (W.formalUCoeff n) := by
  simp only [WeierstrassCurve.formalUCoeff_apply, formalWCoeff_map]

/-- `formalU` commutes with ring homomorphisms `φ : R →+* S`. -/
@[scoped simp, scoped grind =]
theorem formalU_map (W : WeierstrassCurve R) (φ : R →+* S) :
    (W.map φ).formalU = PowerSeries.map φ W.formalU := by
  ext n
  rw [(W.map φ).coeff_formalU, PowerSeries.coeff_map, W.coeff_formalU, formalUCoeff_map]

/-- `formalW` commutes with algebra base change `W.baseChange S`. -/
@[scoped simp, scoped grind =]
theorem formalW_baseChange [Algebra R S] (W : WeierstrassCurve R) :
    (W.baseChange S).formalW = PowerSeries.map (algebraMap R S) W.formalW :=
  W.map_formalW (algebraMap R S)

/-- `formalU` commutes with algebra base change `W.baseChange S`. -/
@[scoped simp, scoped grind =]
theorem formalU_baseChange [Algebra R S] (W : WeierstrassCurve R) :
    (W.baseChange S).formalU = PowerSeries.map (algebraMap R S) W.formalU :=
  formalU_map W (algebraMap R S)

/-- `formalWCoeff` commutes with algebra base change `W.baseChange S`. -/
@[scoped simp, scoped grind =]
theorem formalWCoeff_baseChange [Algebra R S] (W : WeierstrassCurve R) (n : ℕ) :
    (W.baseChange S).formalWCoeff n = algebraMap R S (W.formalWCoeff n) :=
  formalWCoeff_map W (algebraMap R S) n

/-- `formalUCoeff` commutes with algebra base change `W.baseChange S`. -/
@[scoped grind =]
theorem formalUCoeff_baseChange [Algebra R S] (W : WeierstrassCurve R) (n : ℕ) :
    (W.baseChange S).formalUCoeff n = algebraMap R S (W.formalUCoeff n) :=
  formalUCoeff_map W (algebraMap R S) n

/-- The formal group of `W.baseChange S` equals the base change of `W.formalGroup` along
`algebraMap R S`. -/
@[scoped simp, scoped grind =]
theorem formalGroup_baseChange [Algebra R S] (W : WeierstrassCurve R) :
    (W.baseChange S).formalGroup = W.formalGroup.map (algebraMap R S) :=
  W.map_formalGroup (algebraMap R S)

/-- Simultaneous base-change compatibility for `formalW`, `formalU`, `formalWCoeff`,
`formalUCoeff`, and `formalGroup` of a Weierstrass curve along `Algebra R S`. -/
theorem weierstrassBaseChange_formalW_compat [Algebra R S] (W : WeierstrassCurve R) :
    (W.baseChange S).formalW = PowerSeries.map (algebraMap R S) W.formalW ∧
      (W.baseChange S).formalU = PowerSeries.map (algebraMap R S) W.formalU ∧
      (∀ n : ℕ, (W.baseChange S).formalWCoeff n = algebraMap R S (W.formalWCoeff n)) ∧
      (∀ n : ℕ, (W.baseChange S).formalUCoeff n = algebraMap R S (W.formalUCoeff n)) ∧
      (W.baseChange S).formalGroup = W.formalGroup.map (algebraMap R S) :=
  ⟨formalW_baseChange W, formalU_baseChange W, formalWCoeff_baseChange W,
    formalUCoeff_baseChange W, formalGroup_baseChange W⟩

/-- `formalInverseDenom` commutes with algebra base change `W.baseChange S`. -/
@[scoped simp, scoped grind =]
theorem formalInverseDenom_baseChange [Algebra R S] (W : WeierstrassCurve R) :
    (W.baseChange S).formalInverseDenom = PowerSeries.map (algebraMap R S) W.formalInverseDenom :=
  W.map_formalInverseDenom (algebraMap R S)

/-- `formalInverse` commutes with algebra base change `W.baseChange S`. -/
@[scoped simp, scoped grind =]
theorem formalInverse_baseChange [Algebra R S] (W : WeierstrassCurve R) :
    (W.baseChange S).formalInverse = PowerSeries.map (algebraMap R S) W.formalInverse :=
  W.map_formalInverse (algebraMap R S)

/-- The Weierstrass functional equation RHS `wEquationRHS` commutes with algebra base change. -/
theorem wEquationRHS_baseChange [Algebra R S] (W : WeierstrassCurve R) (q v : PowerSeries R) :
    (W.baseChange S).wEquationRHS (PowerSeries.map (algebraMap R S) q)
        (PowerSeries.map (algebraMap R S) v) =
      PowerSeries.map (algebraMap R S) (W.wEquationRHS q v) :=
  W.map_wEquationRHS (algebraMap R S) q v

/-- Composition compatibility of `formalW` under ring homomorphisms `φ : R →+* S` and
`ψ : S →+* T`. -/
theorem formalW_map_comp (W : WeierstrassCurve R) (φ : R →+* S) (ψ : S →+* T) :
    (W.map (ψ.comp φ)).formalW = PowerSeries.map ψ ((W.map φ).formalW) := by
  rw [← W.map_map φ ψ, WeierstrassCurve.map_formalW]

/-- Composition compatibility of `formalGroup` under ring homomorphisms `φ : R →+* S` and
`ψ : S →+* T`. -/
theorem formalGroup_map_comp (W : WeierstrassCurve R) (φ : R →+* S) (ψ : S →+* T) :
    (W.map (ψ.comp φ)).formalGroup = ((W.map φ).formalGroup).map ψ := by
  rw [W.map_formalGroup, W.map_formalGroup, FormalGroup.map_comp]

/-- Scalar-tower compatibility of `formalW` along `IsScalarTower R S T`. -/
theorem formalW_baseChange_tower [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (W : WeierstrassCurve R) :
    ((W.baseChange S).baseChange T).formalW = (W.baseChange T).formalW := by
  have hW : (W.baseChange S).baseChange T = W.baseChange T := by
    simpa [WeierstrassCurve.baseChange, IsScalarTower.algebraMap_eq R S T] using
      (W.map_map (algebraMap R S) (algebraMap S T))
  rw [hW]

/-- Scalar-tower compatibility of `formalGroup` along `IsScalarTower R S T`. -/
theorem formalGroup_baseChange_tower [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (W : WeierstrassCurve R) :
    ((W.baseChange S).baseChange T).formalGroup = (W.baseChange T).formalGroup := by
  rw [formalGroup_baseChange, formalGroup_baseChange, formalGroup_baseChange,
    FormalGroup.map_comp, ← IsScalarTower.algebraMap_eq R S T]

/-- Multiplication-by-`n` series of `W.formalGroup` commutes with algebra base change. -/
@[scoped grind =]
theorem nsmulSeries_formalGroup_baseChange [Algebra R S] (W : WeierstrassCurve R) (n : ℕ) :
    (W.baseChange S).formalGroup.nsmulSeries n =
      PowerSeries.map (algebraMap R S) (W.formalGroup.nsmulSeries n) := by
  rw [formalGroup_baseChange, FormalGroup.map_nsmulSeries]

/-- Hasse invariant of `W.formalGroup` commutes with algebra base change. -/
@[scoped grind =]
theorem hasseInvariant_formalGroup_baseChange [Algebra R S] (W : WeierstrassCurve R) (p : ℕ) :
    (W.baseChange S).formalGroup.hasseInvariant p =
      algebraMap R S (W.formalGroup.hasseInvariant p) := by
  rw [formalGroup_baseChange, FormalGroup.hasseInvariant_map]

/-- Simultaneous algebra base-change compatibility for `W.formalGroup` and
`FormalGroup.hondaFormalGroup p h R`. -/
theorem weierstrassBaseChange_honda_compat [Algebra R S] (W : WeierstrassCurve R)
    (p : ℕ) [Fact p.Prime] (h : ℕ+) :
    (W.baseChange S).formalGroup = W.formalGroup.map (algebraMap R S) ∧
      (FormalGroup.hondaFormalGroup p h R).map (algebraMap R S) =
        FormalGroup.hondaFormalGroup p h S :=
  ⟨formalGroup_baseChange W, FormalGroup.map_hondaFormalGroup p h (algebraMap R S)⟩

end BaseChangeCompat

/-! ### Finite-height and supersingular height-two Weierstrass–Honda comparison -/

section HeightComparison

/-- Base-change invariance of the formal-group height of a Weierstrass curve along any field
extension `Algebra K L`. -/
@[scoped grind =]
theorem weierstrass_height_baseChange {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) (p : ℕ) :
    (W.baseChange L).formalGroup.height p = W.formalGroup.height p := by
  rw [formalGroup_baseChange, FormalGroup.height_map]

/-- Over a field of prime characteristic `p`, `W.formalGroup` has height `h` if and only if its
`[p]`-series has the same order as that of `FormalGroup.hondaFormalGroup p h K`. -/
theorem weierstrass_height_eq_iff_order_nsmulSeries_eq {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (W : WeierstrassCurve K) (h : ℕ+) :
    W.formalGroup.height p = (h : ℕ) ↔
      (W.formalGroup.nsmulSeries p).order =
        ((FormalGroup.hondaFormalGroup p h K).nsmulSeries p).order := by
  rw [FormalGroup.height_eq_natCast_iff,
    PaperLib.FormalGroup.order_nsmulSeries_hondaFormalGroup_charP p h]

/-- Over a separably closed field of prime characteristic `p`, four characterizations of height `h`
for `W.formalGroup` are equivalent: height equality, `[p]`-series order `p ^ h`, `[p]`-series order
matching `hondaFormalGroup p h K`, and existence of a formal group isomorphism to
`hondaFormalGroup p h K`. -/
theorem weierstrass_height_eq_honda_tfae {K : Type*} [Field K] [IsSepClosed K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (W : WeierstrassCurve K) (h : ℕ+) :
    [W.formalGroup.height p = (h : ℕ),
      (W.formalGroup.nsmulSeries p).order = (p ^ (h : ℕ) : ℕ),
      (W.formalGroup.nsmulSeries p).order =
        ((FormalGroup.hondaFormalGroup p h K).nsmulSeries p).order,
      Nonempty (TauCeti.FormalGroupIso W.formalGroup
        (FormalGroup.hondaFormalGroup p h K))].TFAE := by
  tfae_have 1 ↔ 2 := FormalGroup.height_eq_natCast_iff W.formalGroup
  tfae_have 1 ↔ 3 := weierstrass_height_eq_iff_order_nsmulSeries_eq W h
  tfae_have 1 ↔ 4 :=
    (FormalGroup.nonempty_formalGroupIso_hondaFormalGroup_iff W.formalGroup h).symm
  tfae_finish

/-- Any Weierstrass curve whose formal group has finite height `h > 1` is not `p`-ordinary. -/
theorem weierstrass_not_isOrdinary_of_one_lt_height {K : Type*} [Field K] {p : ℕ}
    [CharP K p] (W : WeierstrassCurve K) {h : ℕ+} (hh : 1 < h)
    (hW : W.formalGroup.height p = (h : ℕ)) :
    ¬ W.formalGroup.IsOrdinary p := by
  rw [FormalGroup.isOrdinary_iff_height_eq_one, hW]
  intro h1
  have hnat : (h : ℕ) = 1 := by exact_mod_cast h1
  have hgt : 1 < (h : ℕ) := hh
  omega

/-- Any Weierstrass curve whose formal group has finite height `h > 1` has vanishing Hasse
invariant. -/
theorem weierstrass_hasseInvariant_eq_zero_of_one_lt_height {K : Type*} [Field K] {p : ℕ}
    [CharP K p] (W : WeierstrassCurve K) {h : ℕ+} (hh : 1 < h)
    (hW : W.formalGroup.height p = (h : ℕ)) :
    W.formalGroup.hasseInvariant p = 0 := by
  have hnot : ¬ W.formalGroup.IsOrdinary p :=
    weierstrass_not_isOrdinary_of_one_lt_height W hh hW
  rwa [FormalGroup.isOrdinary_iff, isUnit_iff_ne_zero, not_not] at hnot

/-- Any Weierstrass curve over a field of prime characteristic `p` whose formal group has finite
height `h > 1` has the same Hasse invariant (`0`) as `FormalGroup.hondaFormalGroup p h K`. -/
theorem weierstrass_hasseInvariant_eq_honda_of_one_lt_height {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (W : WeierstrassCurve K) {h : ℕ+} (hh : 1 < h)
    (hW : W.formalGroup.height p = (h : ℕ)) :
    W.formalGroup.hasseInvariant p = (FormalGroup.hondaFormalGroup p h K).hasseInvariant p := by
  rw [weierstrass_hasseInvariant_eq_zero_of_one_lt_height W hh hW,
    FormalGroup.hasseInvariant_hondaFormalGroup,
    ite_eq_right_iff.mpr (fun h1 ↦ (ne_of_gt hh h1).elim)]

/-- Non-separably-closed supersingular height-two profile over any field `K` of prime
characteristic `p`: vanishing Hasse invariant, failure of ordinariness, exact `[p]`-series order
`p ^ 2` matching `hondaFormalGroup p 2 K`, nonvanishing degree-`p ^ 2` coefficient, and exact
Landweber height ideals at levels `2` and `3`. -/
theorem supersingularHeightTwo_profile_of_field {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (W : WeierstrassCurve K)
    (hW : W.formalGroup.height p = 2) :
    W.formalGroup.hasseInvariant p = 0 ∧
      ¬ W.formalGroup.IsOrdinary p ∧
      (W.formalGroup.nsmulSeries p).order =
        ((FormalGroup.hondaFormalGroup p 2 K).nsmulSeries p).order ∧
      (W.formalGroup.nsmulSeries p).order = (p ^ 2 : ℕ) ∧
      PowerSeries.coeff (p ^ 2) (W.formalGroup.nsmulSeries p) ≠ 0 ∧
      PowerSeries.coeff (p ^ 2) ((FormalGroup.hondaFormalGroup p 2 K).nsmulSeries p) = 1 ∧
      W.formalGroup.heightIdeal p 2 = ⊥ ∧
      (FormalGroup.hondaFormalGroup p 2 K).heightIdeal p 2 = ⊥ ∧
      (FormalGroup.hondaFormalGroup p 2 K).heightIdeal p 3 = ⊤ := by
  have hW2 : W.formalGroup.height p = ((2 : ℕ+) : ℕ) := by simpa using hW
  have hhasse : W.formalGroup.hasseInvariant p = 0 :=
    weierstrass_hasseInvariant_eq_zero_of_one_lt_height W (by decide : (1 : ℕ+) < 2) hW2
  have hnotOrd : ¬ W.formalGroup.IsOrdinary p :=
    weierstrass_not_isOrdinary_of_one_lt_height W (by decide : (1 : ℕ+) < 2) hW2
  have hordEq : (W.formalGroup.nsmulSeries p).order =
      ((FormalGroup.hondaFormalGroup p 2 K).nsmulSeries p).order :=
    (weierstrass_height_eq_iff_order_nsmulSeries_eq W 2).mp hW2
  have hordVal : (W.formalGroup.nsmulSeries p).order = (p ^ 2 : ℕ) :=
    (FormalGroup.height_eq_natCast_iff W.formalGroup).mp hW
  have hcoeffNe : PowerSeries.coeff (p ^ 2) (W.formalGroup.nsmulSeries p) ≠ 0 :=
    FormalGroup.coeff_nsmulSeries_ne_zero_of_height_eq W.formalGroup hW
  have hcoeffHonda :
      PowerSeries.coeff (p ^ 2) ((FormalGroup.hondaFormalGroup p 2 K).nsmulSeries p) = 1 :=
    PaperLib.FormalGroup.coeff_pow_nsmulSeries_hondaFormalGroup_charP p (2 : ℕ+)
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  have hidealW : W.formalGroup.heightIdeal p 2 = ⊥ := by
    rw [FormalGroup.heightIdeal_two W.formalGroup (Fact.out : p.Prime), hp0, hhasse]
    simp
  have hidealH2 : (FormalGroup.hondaFormalGroup p 2 K).heightIdeal p 2 = ⊥ := by
    rw [FormalGroup.heightIdeal_hondaFormalGroup_of_le p (2 : ℕ+) (by decide : 1 ≤ 2)
      (by decide : 2 ≤ ((2 : ℕ+) : ℕ)), hp0]
    simp
  have hidealH3 : (FormalGroup.hondaFormalGroup p 2 K).heightIdeal p 3 = ⊤ :=
    FormalGroup.heightIdeal_hondaFormalGroup_of_lt p (2 : ℕ+)
      (by decide : ((2 : ℕ+) : ℕ) < 3)
  exact ⟨hhasse, hnotOrd, hordEq, hordVal, hcoeffNe, hcoeffHonda, hidealW, hidealH2, hidealH3⟩

/-- **Supersingular height-two Weierstrass–Honda comparison**: over a separably closed field `K` of
prime characteristic `p`, any Weierstrass curve `W` with `W.formalGroup.height p = 2` has vanishing
Hasse invariant, is non-ordinary, matches the `[p]`-series order `p ^ 2` of
`FormalGroup.hondaFormalGroup p 2 K`, has nonzero degree-`p ^ 2` coefficient (versus `1` for the
Honda model), and is isomorphic as a formal group to `FormalGroup.hondaFormalGroup p 2 K`. -/
theorem supersingularHeightTwo_hondaComparison {K : Type*} [Field K] [IsSepClosed K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (W : WeierstrassCurve K)
    (hW : W.formalGroup.height p = 2) :
    W.formalGroup.hasseInvariant p = 0 ∧
      ¬ W.formalGroup.IsOrdinary p ∧
      (W.formalGroup.nsmulSeries p).order =
        ((FormalGroup.hondaFormalGroup p 2 K).nsmulSeries p).order ∧
      (W.formalGroup.nsmulSeries p).order = (p ^ 2 : ℕ) ∧
      PowerSeries.coeff (p ^ 2) (W.formalGroup.nsmulSeries p) ≠ 0 ∧
      PowerSeries.coeff (p ^ 2) ((FormalGroup.hondaFormalGroup p 2 K).nsmulSeries p) = 1 ∧
      Nonempty (TauCeti.FormalGroupIso W.formalGroup (FormalGroup.hondaFormalGroup p 2 K)) := by
  have hprof := supersingularHeightTwo_profile_of_field W hW
  have hiso :
      Nonempty (TauCeti.FormalGroupIso W.formalGroup (FormalGroup.hondaFormalGroup p 2 K)) :=
    (FormalGroup.nonempty_formalGroupIso_hondaFormalGroup_iff W.formalGroup (2 : ℕ+)).mpr
      (by simpa using hW)
  exact ⟨hprof.1, hprof.2.1, hprof.2.2.1, hprof.2.2.2.1, hprof.2.2.2.2.1, hprof.2.2.2.2.2.1, hiso⟩

-- Internal concrete sanity checks on integral and short Weierstrass curves over `ℤ`, `ℚ`, `ZMod 2`
example :
    let W : WeierstrassCurve ℤ := ⟨1, 2, 3, 5, 7⟩
    W.formalWCoeff 3 = 1 ∧
      W.formalWCoeff 4 = 1 ∧
      W.formalWCoeff 5 = 3 ∧
      W.formalWCoeff 6 = 8 ∧
      W.formalWCoeff 7 = 25 ∧
      (W.baseChange ℚ).formalWCoeff 7 = 25 ∧
      (W.baseChange (ZMod 2)).formalWCoeff 6 = 0 ∧
      (W.baseChange (ZMod 2)).formalWCoeff 7 = 1 := by
  intro W
  have h3 : W.formalWCoeff 3 = 1 := W.formalWCoeff_three
  have h4 : W.formalWCoeff 4 = 1 := formalWCoeff_four W
  have h5 : W.formalWCoeff 5 = 3 := by rw [formalWCoeff_five]; norm_num
  have h6 : W.formalWCoeff 6 = 8 := by rw [formalWCoeff_six]; norm_num
  have h7 : W.formalWCoeff 7 = 25 := by rw [formalWCoeff_seven]; norm_num
  refine ⟨h3, h4, h5, h6, h7, ?_, ?_, ?_⟩
  · rw [formalWCoeff_baseChange, h7]
    norm_num
  · rw [formalWCoeff_baseChange, h6]
    decide
  · rw [formalWCoeff_baseChange, h7]
    decide

example (a₃ a₄ a₆ : ℤ) :
    let W : WeierstrassCurve ℤ := ⟨0, 0, a₃, a₄, a₆⟩
    W.formalWCoeff 8 = 0 :=
  formalWCoeff_short_eight ⟨0, 0, a₃, a₄, a₆⟩ rfl rfl

example :
    let W : WeierstrassCurve ℤ := ⟨0, 0, 0, 5, 7⟩
    W.formalWCoeff 7 = 5 ∧
      W.formalWCoeff 8 = 0 ∧
      W.formalWCoeff 9 = 7 ∧
      (W.baseChange ℚ).formalWCoeff 7 = 5 ∧
      (W.baseChange ℚ).formalWCoeff 9 = 7 ∧
      (W.baseChange (ZMod 2)).formalWCoeff 7 = 1 ∧
      (W.baseChange (ZMod 2)).formalWCoeff 9 = 1 := by
  intro W
  have h₁ : W.a₁ = 0 := rfl
  have h₂ : W.a₂ = 0 := rfl
  have h₃ : W.a₃ = 0 := rfl
  have h7 : W.formalWCoeff 7 = 5 := formalWCoeff_short_seven _ h₁ h₂ h₃
  have h8 : W.formalWCoeff 8 = 0 := formalWCoeff_short_eight _ h₁ h₂
  have h9 : W.formalWCoeff 9 = 7 := formalWCoeff_short_nine _ h₁ h₂ h₃
  refine ⟨h7, h8, h9, ?_, ?_, ?_, ?_⟩
  · rw [formalWCoeff_baseChange, h7]
    norm_num
  · rw [formalWCoeff_baseChange, h9]
    norm_num
  · rw [formalWCoeff_baseChange, h7]
    decide
  · rw [formalWCoeff_baseChange, h9]
    decide

end HeightComparison

end PaperLib.NumberTheory.EllipticCurve
