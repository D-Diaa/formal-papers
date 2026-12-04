/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.LinearAlgebra.IntegralLattice.Unit
public import TauCeti.NumberTheory.IntegralLattice.LocalDensity.EulerProduct
public import TauCeti.NumberTheory.IntegralLattice.Mass

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.LinearAlgebra.BilinearForm.ValuationRing
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Classes
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Gram
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.NumberTheory.IntegralLattice.Dyadic.Unimodular
import TauCeti.NumberTheory.IntegralLattice.LocalDensity.ConwaySloane
import TauCeti.NumberTheory.IntegralLattice.LocalDensity.Diagonal
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Dyadic Unimodular Densities, Valuation-1 Local Densities, and Genus Mass

This module develops local-density and positive-definite genus-mass infrastructure for integral
lattices over `ℤ` and `ℤ_[p]`:

1. **Conway–Sloane dyadic unimodular inverse densities**: the octane invariant `dyadicOctane`, the
   normalized inverse dyadic unimodular local density `dyadicUnimodularInvDensity` (returning `0`
   for rank `< 3`, for Type II in odd rank, and for parity-incompatible octanes including even
   octanes in odd rank), case evaluations, and exact algebraic cancellation sums across
   complementary octane pairs.
2. **Odd-prime local densities for valuation-`1` determinants**: exact formulas and multiplicative
   `1 ± p^{-m}` bounds for `(α_p(A) / 2)⁻¹` when `p` is an odd prime and `v_p(det A) = 1`
   (in particular for integral lattices of prime determinant `det S = p`).
3. **Total positive definite proper class number and genus mass**: the finite sets
   `posDefDetClasses n m`, `posDefDetProperClasses n m`, and `posDefDetGenera n m`, the total
   proper class number `H⁺(n, m)` (`totalPosDefProperClassNumber n m`) and total genus mass
   `M(n, m)` (`totalPosDefGenusMass n m`), and their exact rank-`1` evaluations `H⁺(1, m) = 1`,
   `M(1, m) = 1 / 2`, and `H⁺(1, m) = 2 M(1, m)` for `m ≥ 1`.
4. **Rank-`1` sharpness of Siegel's mass formula**: exact evaluation of `(α_2((1)) / 2)⁻¹ = 1 / 2`
   and of the full Euler product `∏' p, (α_p((1)) / 2)⁻¹ = 1 / 2` for `I_1`, proving that
   `2 π^{-1/2} Γ(1/2)` times the Euler product equals `1 ≠ 1 / 2 = m(I_1)`.

All declarations live in `namespace PaperLib.NumberTheory.IntegralLattice` and are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.IntegralLattice.dyadicOctane`,
  `PaperLib.NumberTheory.IntegralLattice.dyadicUnimodularInvDensity`: Conway–Sloane octane
  invariant in `ZMod 8` and dyadic unimodular inverse normalized local density.
* `PaperLib.NumberTheory.IntegralLattice.posDefDetClasses`,
  `PaperLib.NumberTheory.IntegralLattice.posDefDetProperClasses`,
  `PaperLib.NumberTheory.IntegralLattice.totalPosDefProperClassNumber`,
  `PaperLib.NumberTheory.IntegralLattice.posDefDetGenera`,
  `PaperLib.NumberTheory.IntegralLattice.totalPosDefGenusMass`: positive definite isometry
  classes, proper classes, genera, total proper class number `H⁺(n, m)`, and genus mass `M(n, m)`.

## Main results

* `PaperLib.NumberTheory.IntegralLattice.dyadicUnimodularInvDensity_odd_add_pair`,
  `PaperLib.NumberTheory.IntegralLattice.dyadicUnimodularInvDensity_even_typeI_add_zero_four`,
  `PaperLib.NumberTheory.IntegralLattice.dyadicUnimodularInvDensity_even_typeI_add_two_six`,
  `PaperLib.NumberTheory.IntegralLattice.dyadicUnimodularInvDensity_even_typeI_add_typeII_zero`,
  `PaperLib.NumberTheory.IntegralLattice.dyadicUnimodularInvDensity_even_typeI_add_typeII_four`:
  dyadic unimodular inverse-density cancellation sums across complementary octane pairs.
* `PaperLib.NumberTheory.IntegralLattice.invHalfLocalDensity_valuation_det_eq_one_odd_rank`,
  `PaperLib.NumberTheory.IntegralLattice.invHalfLocalDensity_valuation_det_eq_one_odd_rank_full`,
  `PaperLib.NumberTheory.IntegralLattice.invHalfLocalDensity_valuation_det_eq_one_even_rank`,
  `PaperLib.NumberTheory.IntegralLattice.localDensity_prime_det_of_odd_odd_rank`,
  `PaperLib.NumberTheory.IntegralLattice.localDensity_prime_det_of_odd_even_rank`,
  `PaperLib.NumberTheory.IntegralLattice.localDensity_prime_det_of_odd_odd_rank_bounds`:
  odd-prime local densities for valuation-`1` and prime determinants.
* `PaperLib.NumberTheory.IntegralLattice.finite_posDefDetClasses`,
  `PaperLib.NumberTheory.IntegralLattice.finite_posDefDetProperClasses`,
  `PaperLib.NumberTheory.IntegralLattice.finite_posDefDetGenera`,
  `PaperLib.NumberTheory.IntegralLattice.totalPosDefProperClassNumber_one_one`,
  `PaperLib.NumberTheory.IntegralLattice.totalPosDefGenusMass_one_one`,
  `PaperLib.NumberTheory.IntegralLattice.totalPosDefProperClassNumber_one_one_eq_two_mul_genusMass`,
  `PaperLib.NumberTheory.IntegralLattice.totalPosDefProperClassNumber_one_of_pos`: finiteness
  and rank-`1` evaluation of `H⁺(1, m)` and `M(1, m)`.
* `PaperLib.NumberTheory.IntegralLattice.siegel_mass_formula_rank_one_counterexample`,
  `PaperLib.NumberTheory.IntegralLattice.hasProd_invHalfLocalDensity_unit_fin_one`,
  `PaperLib.NumberTheory.IntegralLattice.siegel_mass_formula_rank_one_tprod_ne`:
  rank-`1` Euler-product evaluation and sharpness counterexample for Siegel's mass formula.

## References

* J. H. Conway and N. J. A. Sloane, *Low-dimensional lattices. IV. The mass formula*,
  Proc. R. Soc. Lond. A **419** (1988), 259–285, `doi:10.1098/rspa.1988.0107`.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed.,
  Grundlehren Math. Wiss. **290**, Springer, New York, 1999, `doi:10.1007/978-1-4757-6568-7`.
* Y. Kitaoka, *Arithmetic of Quadratic Forms*, Cambridge University Press, 1993,
  `doi:10.1017/cbo9780511666155`.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Grundlehren Math. Wiss. **117**,
  Springer-Verlag, Berlin, 1973, `doi:10.1007/978-3-662-41922-9`.
* W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren Math. Wiss. **270**,
  Springer-Verlag, Berlin, 1985, `doi:10.1007/978-3-642-69971-9`.
* C. L. Siegel, *Über die analytische Theorie der quadratischen Formen*, Ann. of Math. **36**
  (1935), 527–606, `doi:10.2307/1968644`.
-/

public section

open Filter Module Topology TauCeti TauCeti.IntegralLattice

namespace PaperLib.NumberTheory.IntegralLattice

/-! ### Part 1a: Conway–Sloane dyadic unimodular local-density formula -/

/-- The Conway–Sloane octane value in `ZMod 8` attached to determinant residue `detMod8` and
oddity `oddityMod8` modulo `8`: `oddityMod8 + (if detMod8 ∈ {1, 7} then 0 else 4)`. -/
def dyadicOctane (detMod8 oddityMod8 : ZMod 8) : ZMod 8 :=
  oddityMod8 + if detMod8 = 1 ∨ detMod8 = 7 then 0 else 4

/-- Definitional unfolding of `dyadicOctane`. -/
theorem dyadicOctane_def (detMod8 oddityMod8 : ZMod 8) :
    dyadicOctane detMod8 oddityMod8 =
      oddityMod8 + if detMod8 = 1 ∨ detMod8 = 7 then 0 else 4 := (rfl)

/-- When `detMod8 = 1` or `detMod8 = 7`, the octane value equals the oddity. -/
theorem dyadicOctane_eq_self_of_eq_one_or_seven {detMod8 : ZMod 8}
    (hd : detMod8 = 1 ∨ detMod8 = 7) (oddityMod8 : ZMod 8) :
    dyadicOctane detMod8 oddityMod8 = oddityMod8 := by
  simp [dyadicOctane, hd]

/-- For Type II (`oddityMod8 = 0`), the octane value is `0` if `detMod8 ∈ {1, 7}` and `4` else. -/
@[simp] theorem dyadicOctane_zero (detMod8 : ZMod 8) :
    dyadicOctane detMod8 0 = if detMod8 = 1 ∨ detMod8 = 7 then 0 else 4 := by
  simp [dyadicOctane]

/-- The Conway–Sloane dyadic unimodular inverse normalized local density `(α_2 / 2)⁻¹` for rank
`n ≥ 3`, parity `isEven` (`false` for Type I, `true` for Type II), and octane value
`octaneMod8 : ZMod 8`. Returns `0` for rank `< 3` or parity-incompatible inputs (including Type II
or even octanes in odd rank, odd octanes in even Type I rank, and octanes outside `{0, 4}` in
even Type II rank). -/
noncomputable def dyadicUnimodularInvDensity (n : ℕ) (isEven : Bool) (octaneMod8 : ZMod 8) : ℝ :=
  if n < 3 then 0
  else if Odd n then
    if isEven then 0
    else
      let m := n / 2
      if octaneMod8 = 1 ∨ octaneMod8 = 7 then
        (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
          (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹
      else if octaneMod8 = 3 ∨ octaneMod8 = 5 then
        (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
          (1 + ((2 : ℝ) ^ m)⁻¹)⁻¹
      else 0
  else
    let m := n / 2
    if isEven then
      if octaneMod8 = 0 then
        ((2 : ℝ) ^ n)⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
          (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹
      else if octaneMod8 = 4 then
        ((2 : ℝ) ^ n)⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
          (1 + ((2 : ℝ) ^ m)⁻¹)⁻¹
      else 0
    else
      if octaneMod8 = 2 ∨ octaneMod8 = 6 then
        (4 : ℝ)⁻¹ * ∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹
      else if octaneMod8 = 0 then
        (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 2), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
          (1 - ((2 : ℝ) ^ (m - 1))⁻¹)⁻¹
      else if octaneMod8 = 4 then
        (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 2), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
          (1 + ((2 : ℝ) ^ (m - 1))⁻¹)⁻¹
      else 0

/-- Definitional unfolding of `dyadicUnimodularInvDensity`. -/
theorem dyadicUnimodularInvDensity_def (n : ℕ) (isEven : Bool) (octaneMod8 : ZMod 8) :
    dyadicUnimodularInvDensity n isEven octaneMod8 =
      if n < 3 then 0
      else if Odd n then
        if isEven then 0
        else
          let m := n / 2
          if octaneMod8 = 1 ∨ octaneMod8 = 7 then
            (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
              (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹
          else if octaneMod8 = 3 ∨ octaneMod8 = 5 then
            (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
              (1 + ((2 : ℝ) ^ m)⁻¹)⁻¹
          else 0
      else
        let m := n / 2
        if isEven then
          if octaneMod8 = 0 then
            ((2 : ℝ) ^ n)⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
              (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹
          else if octaneMod8 = 4 then
            ((2 : ℝ) ^ n)⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
              (1 + ((2 : ℝ) ^ m)⁻¹)⁻¹
          else 0
        else
          if octaneMod8 = 2 ∨ octaneMod8 = 6 then
            (4 : ℝ)⁻¹ * ∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹
          else if octaneMod8 = 0 then
            (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 2), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
              (1 - ((2 : ℝ) ^ (m - 1))⁻¹)⁻¹
          else if octaneMod8 = 4 then
            (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 2), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
              (1 + ((2 : ℝ) ^ (m - 1))⁻¹)⁻¹
          else 0 := by
  unfold dyadicUnimodularInvDensity; rfl

/-- Evaluation of `dyadicUnimodularInvDensity` for rank `n < 3`. -/
theorem dyadicUnimodularInvDensity_lt_three {n : ℕ} (hn : n < 3) (isEven : Bool)
    (octaneMod8 : ZMod 8) :
    dyadicUnimodularInvDensity n isEven octaneMod8 = 0 := by
  simp [dyadicUnimodularInvDensity, hn]

/-- Evaluation of `dyadicUnimodularInvDensity` in odd rank `2m + 1` (`m ≥ 1`), Type I. -/
theorem dyadicUnimodularInvDensity_odd {m : ℕ} (hm : 1 ≤ m) (octaneMod8 : ZMod 8) :
    dyadicUnimodularInvDensity (2 * m + 1) false octaneMod8 =
      if octaneMod8 = 1 ∨ octaneMod8 = 7 then
        (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
          (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹
      else if octaneMod8 = 3 ∨ octaneMod8 = 5 then
        (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
          (1 + ((2 : ℝ) ^ m)⁻¹)⁻¹
      else 0 := by
  simp [dyadicUnimodularInvDensity, show ¬ (2 * m + 1 < 3) by omega,
    show Odd (2 * m + 1) from ⟨m, rfl⟩, show (2 * m + 1) / 2 = m by omega]

/-- Evaluation in odd rank `2m + 1` (`m ≥ 1`), Type I, octane `1` or `7`. -/
theorem dyadicUnimodularInvDensity_odd_one_seven {m : ℕ} (hm : 1 ≤ m) {o : ZMod 8}
    (ho : o = 1 ∨ o = 7) :
    dyadicUnimodularInvDensity (2 * m + 1) false o =
      (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
        (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹ := by
  rw [dyadicUnimodularInvDensity_odd hm o, ite_eq_left ho]

/-- Evaluation in odd rank `2m + 1` (`m ≥ 1`), Type I, octane `3` or `5`. -/
theorem dyadicUnimodularInvDensity_odd_three_five {m : ℕ} (hm : 1 ≤ m) {o : ZMod 8}
    (ho : o = 3 ∨ o = 5) :
    dyadicUnimodularInvDensity (2 * m + 1) false o =
      (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
        (1 + ((2 : ℝ) ^ m)⁻¹)⁻¹ := by
  have hnot17 : ¬ (o = 1 ∨ o = 7) := by rcases ho with rfl | rfl <;> decide
  rw [dyadicUnimodularInvDensity_odd hm o, ite_eq_right hnot17, ite_eq_left ho]

/-- In odd rank `2m + 1`, `dyadicUnimodularInvDensity` vanishes on impossible even octanes
`0, 2, 4, 6`. -/
theorem dyadicUnimodularInvDensity_odd_even {m : ℕ} {o : ZMod 8}
    (ho : o = 0 ∨ o = 2 ∨ o = 4 ∨ o = 6) :
    dyadicUnimodularInvDensity (2 * m + 1) false o = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact dyadicUnimodularInvDensity_lt_three (by omega) false o
  · have hnot17 : ¬ (o = 1 ∨ o = 7) := by
      rcases ho with rfl | rfl | rfl | rfl <;> decide
    have hnot35 : ¬ (o = 3 ∨ o = 5) := by
      rcases ho with rfl | rfl | rfl | rfl <;> decide
    rw [dyadicUnimodularInvDensity_odd hm o, ite_eq_right hnot17, ite_eq_right hnot35]

/-- In odd rank `2m + 1`, `dyadicUnimodularInvDensity` vanishes for Type II (`isEven = true`). -/
theorem dyadicUnimodularInvDensity_odd_typeII (m : ℕ) (o : ZMod 8) :
    dyadicUnimodularInvDensity (2 * m + 1) true o = 0 := by
  by_cases hm : 2 * m + 1 < 3
  · exact dyadicUnimodularInvDensity_lt_three hm true o
  · simp [dyadicUnimodularInvDensity, hm, show Odd (2 * m + 1) from ⟨m, rfl⟩]

/-- Evaluation in even rank `2m` (`m ≥ 2`), Type I, octane `2` or `6`. -/
theorem dyadicUnimodularInvDensity_even_typeI_two_six {m : ℕ} (hm : 2 ≤ m) {o : ZMod 8}
    (ho : o = 2 ∨ o = 6) : dyadicUnimodularInvDensity (2 * m) false o =
      (4 : ℝ)⁻¹ * ∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹ := by
  simp [dyadicUnimodularInvDensity, show ¬ (2 * m < 3) by omega,
    Nat.not_odd_iff_even.mpr (even_two_mul m), show (2 * m) / 2 = m by omega, ho]

/-- Evaluation in even rank `2m` (`m ≥ 2`), Type I, octane `0`. -/
theorem dyadicUnimodularInvDensity_even_typeI_zero {m : ℕ} (hm : 2 ≤ m) :
    dyadicUnimodularInvDensity (2 * m) false 0 =
      (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 2), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
        (1 - ((2 : ℝ) ^ (m - 1))⁻¹)⁻¹ := by
  simp [dyadicUnimodularInvDensity, show ¬ (2 * m < 3) by omega,
    Nat.not_odd_iff_even.mpr (even_two_mul m), show (2 * m) / 2 = m by omega,
    show ¬ ((0 : ZMod 8) = 2 ∨ (0 : ZMod 8) = 6) by decide]

/-- Evaluation in even rank `2m` (`m ≥ 2`), Type I, octane `4`. -/
theorem dyadicUnimodularInvDensity_even_typeI_four {m : ℕ} (hm : 2 ≤ m) :
    dyadicUnimodularInvDensity (2 * m) false 4 =
      (4 : ℝ)⁻¹ * (∏ i ∈ Finset.range (m - 2), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
        (1 + ((2 : ℝ) ^ (m - 1))⁻¹)⁻¹ := by
  simp [dyadicUnimodularInvDensity, show ¬ (2 * m < 3) by omega,
    Nat.not_odd_iff_even.mpr (even_two_mul m), show (2 * m) / 2 = m by omega,
    show ¬ ((4 : ZMod 8) = 2 ∨ (4 : ZMod 8) = 6) by decide, show (4 : ZMod 8) ≠ 0 by decide]

/-- Evaluation in even rank `2m` (`m ≥ 2`), Type II, octane `0`. -/
theorem dyadicUnimodularInvDensity_even_typeII_zero {m : ℕ} (hm : 2 ≤ m) :
    dyadicUnimodularInvDensity (2 * m) true 0 = ((2 : ℝ) ^ (2 * m))⁻¹ *
      (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
      (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹ := by
  simp [dyadicUnimodularInvDensity, show ¬ (2 * m < 3) by omega,
    Nat.not_odd_iff_even.mpr (even_two_mul m), show (2 * m) / 2 = m by omega]

/-- Evaluation in even rank `2m` (`m ≥ 2`), Type II, octane `4`. -/
theorem dyadicUnimodularInvDensity_even_typeII_four {m : ℕ} (hm : 2 ≤ m) :
    dyadicUnimodularInvDensity (2 * m) true 4 = ((2 : ℝ) ^ (2 * m))⁻¹ *
      (∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
      (1 + ((2 : ℝ) ^ m)⁻¹)⁻¹ := by
  simp [dyadicUnimodularInvDensity, show ¬ (2 * m < 3) by omega,
    Nat.not_odd_iff_even.mpr (even_two_mul m), show (2 * m) / 2 = m by omega,
    show (4 : ZMod 8) ≠ 0 by decide]

private theorem inv_one_sub_add_inv_one_add {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (1 - x)⁻¹ + (1 + x)⁻¹ = 2 * (1 - x ^ 2)⁻¹ := by
  have h1 : 1 - x ≠ 0 := by linarith
  have h2 : 1 + x ≠ 0 := by linarith
  have h3 : 1 - x ^ 2 ≠ 0 := by nlinarith
  field_simp [h1, h2, h3]; ring

private theorem inv_one_sub_add_inv_one_add_pow_two {k : ℕ} (hk : 1 ≤ k) :
    (1 - ((2 : ℝ) ^ k)⁻¹)⁻¹ + (1 + ((2 : ℝ) ^ k)⁻¹)⁻¹ = 2 * (1 - ((2 : ℝ) ^ (2 * k))⁻¹)⁻¹ := by
  rw [← show (((2 : ℝ) ^ k)⁻¹) ^ 2 = ((2 : ℝ) ^ (2 * k))⁻¹ by rw [inv_pow, ← pow_mul, mul_comm]]
  exact inv_one_sub_add_inv_one_add (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega)))

/-- Algebraic cancellation sum for odd rank `n = 2m + 1` (`m ≥ 1`), across any opposite-sign pair
of odd octanes `o₁ ∈ {1, 7}` and `o₂ ∈ {3, 5}`. -/
theorem dyadicUnimodularInvDensity_odd_add_pair {m : ℕ} (hm : 1 ≤ m) {o₁ o₂ : ZMod 8}
    (ho₁ : o₁ = 1 ∨ o₁ = 7) (ho₂ : o₂ = 3 ∨ o₂ = 5) :
    dyadicUnimodularInvDensity (2 * m + 1) false o₁ +
      dyadicUnimodularInvDensity (2 * m + 1) false o₂ =
      (2 : ℝ)⁻¹ * ∏ i ∈ Finset.range m, (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹ := by
  rw [dyadicUnimodularInvDensity_odd_one_seven hm ho₁,
    dyadicUnimodularInvDensity_odd_three_five hm ho₂,
    ← mul_add, inv_one_sub_add_inv_one_add_pow_two hm]
  (conv_rhs => rw [← Nat.sub_add_cancel hm, Finset.prod_range_succ, Nat.sub_add_cancel hm]); ring

/-- Algebraic cancellation sum for even rank `n = 2m` (`m ≥ 2`), Type I octane pair `(0, 4)`. -/
theorem dyadicUnimodularInvDensity_even_typeI_add_zero_four {m : ℕ} (hm : 2 ≤ m) :
    dyadicUnimodularInvDensity (2 * m) false 0 + dyadicUnimodularInvDensity (2 * m) false 4 =
      (2 : ℝ)⁻¹ * ∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹ := by
  rw [dyadicUnimodularInvDensity_even_typeI_zero hm, dyadicUnimodularInvDensity_even_typeI_four hm,
    ← mul_add, inv_one_sub_add_inv_one_add_pow_two (by omega : 1 ≤ m - 1)]
  have hsub : m - 2 + 1 = m - 1 := by omega
  (conv_rhs => rw [← hsub, Finset.prod_range_succ, hsub]); ring

/-- Algebraic sum for even rank `n = 2m` (`m ≥ 2`), Type I octane pair `(2, 6)`. -/
theorem dyadicUnimodularInvDensity_even_typeI_add_two_six {m : ℕ} (hm : 2 ≤ m) :
    dyadicUnimodularInvDensity (2 * m) false 2 + dyadicUnimodularInvDensity (2 * m) false 6 =
      (2 : ℝ)⁻¹ * ∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹ := by
  rw [dyadicUnimodularInvDensity_even_typeI_two_six hm (Or.inl rfl),
    dyadicUnimodularInvDensity_even_typeI_two_six hm (Or.inr rfl)]; ring

/-- Combined Type I `(0, 4)` and Type II (`0`) dyadic density sum in even rank `2m` (`m ≥ 2`). -/
theorem dyadicUnimodularInvDensity_even_typeI_add_typeII_zero {m : ℕ} (hm : 2 ≤ m) :
    dyadicUnimodularInvDensity (2 * m) false 0 + dyadicUnimodularInvDensity (2 * m) false 4 +
      dyadicUnimodularInvDensity (2 * m) true 0 =
      ((2 : ℝ)⁻¹ + ((2 : ℝ) ^ (2 * m))⁻¹ * (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹) *
        ∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹ := by
  rw [dyadicUnimodularInvDensity_even_typeI_add_zero_four hm,
    dyadicUnimodularInvDensity_even_typeII_zero hm]; ring

/-- Combined Type I `(0, 4)` and Type II (`4`) dyadic density sum in even rank `2m` (`m ≥ 2`). -/
theorem dyadicUnimodularInvDensity_even_typeI_add_typeII_four {m : ℕ} (hm : 2 ≤ m) :
    dyadicUnimodularInvDensity (2 * m) false 0 + dyadicUnimodularInvDensity (2 * m) false 4 +
      dyadicUnimodularInvDensity (2 * m) true 4 =
      ((2 : ℝ)⁻¹ + ((2 : ℝ) ^ (2 * m))⁻¹ * (1 + ((2 : ℝ) ^ m)⁻¹)⁻¹) *
        ∏ i ∈ Finset.range (m - 1), (1 - ((2 : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹ := by
  rw [dyadicUnimodularInvDensity_even_typeI_add_zero_four hm,
    dyadicUnimodularInvDensity_even_typeII_four hm]; ring

/-! ### Part 1b: Odd-prime local density for valuation-`1` (prime) determinants -/

private theorem exists_unique_one_of_sum_eq_one {ι : Type*} [Fintype ι]
    {k : ι → ℕ} (hk : ∑ i, k i = 1) :
    ∃ i₀ : ι, k i₀ = 1 ∧ ∀ i, i ≠ i₀ → k i = 0 := by
  classical
  obtain ⟨i₀, -, hi₀⟩ : ∃ i₀ ∈ (Finset.univ : Finset ι), k i₀ ≠ 0 := by
    by_contra h; push Not at h; have := Finset.sum_eq_zero h; omega
  have hsplit := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
  refine ⟨i₀, by omega, fun i hi ↦ ?_⟩
  exact Finset.sum_eq_zero_iff.mp (by omega : ∑ j ∈ Finset.univ.erase i₀, k j = 0)
    i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

private theorem localDensity_diagonal_of_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hn : 2 ≤ n) (hcard : Fintype.card ι = n)
    (u : ι → ℤ_[p]ˣ) (k : ι → ℕ) (hsumk : ∑ i, k i = 1) :
    ∃ d₀ : ZMod p, d₀ ≠ 0 ∧
      (p : ℚ) ^ (∑ j ∈ Finset.range (Finset.univ.sup k),
          ((Finset.univ.filter fun i ↦ j < k i).card + 1).choose 2) *
        (∏ j ∈ Finset.univ.image k,
          (Matrix.diagonal fun i : {i : ι // k i = j} ↦ (u i : ℤ_[p])).localDensity) =
        2 * (p : ℚ) * (TauCeti.conwaySloaneStdMass p (n - 1) d₀)⁻¹ := by
  obtain ⟨i₀, hi₀, hrest⟩ := exists_unique_one_of_sum_eq_one hsumk
  have hsup : Finset.univ.sup k = 1 :=
    le_antisymm (Finset.sup_le fun i _ ↦ by
      by_cases hi : i = i₀ <;> simp [hi, hi₀, hrest]) (hi₀ ▸ Finset.le_sup (Finset.mem_univ i₀))
  have hpos_filter : (Finset.univ.filter fun i : ι ↦ 0 < k i) = {i₀} := by
    ext i; rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ by_contra fun hne ↦ by rw [hrest i hne] at h; omega,
      fun h ↦ ⟨Finset.mem_univ i, h ▸ hi₀ ▸ one_pos⟩⟩
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_ne (by rw [Finset.card_univ, hcard]; omega) i₀
  have himg : Finset.univ.image k = ({0, 1} : Finset ℕ) := by
    ext x; rw [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h.elim (fun hx ↦ hx ▸ ⟨j₀, Finset.mem_univ _, hrest j₀ hj₀⟩)
      (fun hx ↦ hx ▸ ⟨i₀, Finset.mem_univ _, hi₀⟩)⟩
    rintro ⟨i, -, rfl⟩
    by_cases hi : i = i₀
    · exact Or.inr (hi ▸ hi₀)
    · exact Or.inl (hrest i hi)
  have hcard1 : Fintype.card {i : ι // k i = 1} = 1 := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun i : ι ↦ k i = 1) = {i₀} by
      ext i; rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ by_contra fun hne ↦ by rw [hrest i hne] at h; omega,
        fun h ↦ ⟨Finset.mem_univ i, h ▸ hi₀⟩⟩, Finset.card_singleton]
  have hdet1 : IsUnit (Matrix.diagonal fun i : {i : ι // k i = 1} ↦ (u i : ℤ_[p])).det := by
    rw [Matrix.det_diagonal, ← Units.coe_prod]; exact Units.isUnit _
  have hstd1 := TauCeti.conwaySloaneStdMass_mul_localDensity hp (Matrix.diagonal_transpose _) hdet1
  rw [hcard1, show (1 : ℕ) = 2 * 0 + 1 by rfl, TauCeti.conwaySloaneStdMass_two_mul_add_one,
    Finset.range_zero, Finset.prod_empty, mul_one] at hstd1
  have hdens1 : (Matrix.diagonal fun i : {i : ι // k i = 1} ↦ (u i : ℤ_[p])).localDensity = 2 := by
    linarith [hstd1]
  have hcard0 : Fintype.card {i : ι // k i = 0} = n - 1 := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun i : ι ↦ k i = 0) =
      Finset.univ.erase i₀ by
        ext i; rw [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨_, h⟩ ↦ ⟨fun hEq ↦ by rw [hEq, hi₀] at h; omega, Finset.mem_univ i⟩,
          fun ⟨hne, _⟩ ↦ ⟨Finset.mem_univ i, hrest i hne⟩⟩,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
  let D₀ : Matrix {i : ι // k i = 0} {i : ι // k i = 0} ℤ_[p] :=
    Matrix.diagonal fun i ↦ (u i : ℤ_[p])
  have hdet0 : IsUnit D₀.det := by rw [Matrix.det_diagonal, ← Units.coe_prod]; exact Units.isUnit _
  have hstd0 := TauCeti.conwaySloaneStdMass_mul_localDensity hp (Matrix.diagonal_transpose _) hdet0
  rw [hcard0] at hstd0
  refine ⟨(D₀.map PadicInt.toZMod).det, by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (hdet0.map _).ne_zero, ?_⟩
  have hch : Nat.choose (1 + 1) 2 = 1 := by decide
  rw [hsup, Finset.range_one, Finset.sum_singleton, hpos_filter, Finset.card_singleton, hch,
    pow_one, himg, Finset.prod_pair (by decide : (0 : ℕ) ≠ 1), hdens1]
  change (p : ℚ) * (D₀.localDensity * 2) = _; rw [eq_inv_of_mul_eq_one_right hstd0]; ring

private theorem localDensity_valuation_det_eq_one_split {n p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℤ_[p]}
    (hA : A.IsSymm) (hdet : A.det ≠ 0) (hval : A.det.valuation = 1) :
    ∃ (d₀ : ZMod p), d₀ ≠ 0 ∧
      A.localDensity = 2 * (p : ℚ) * (TauCeti.conwaySloaneStdMass p (n - 1) d₀)⁻¹ := by
  let B := Matrix.toBilin (Pi.basisFun ℤ_[p] (Fin n)) A
  have hBsymm : B.IsSymm :=
    (Matrix.isSymm_toBilin_iff_isSymm (b := Pi.basisFun ℤ_[p] (Fin n))).mpr hA
  have htoMat : LinearMap.BilinForm.toMatrix (Pi.basisFun ℤ_[p] (Fin n)) B = A :=
    LinearMap.BilinForm.toMatrix_toBilin _ _
  obtain ⟨b, hb⟩ := hBsymm.exists_orthogonal_basis_of_isUnit_two (PadicInt.isUnit_two hp)
  have hcard : Fintype.card (Fin (Module.finrank ℤ_[p] (Fin n → ℤ_[p]))) = n := by
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin]
  have hdiag_ne (i : Fin (Module.finrank ℤ_[p] (Fin n → ℤ_[p]))) : B (b i) (b i) ≠ 0 := fun h0 ↦ by
    let e := b.indexEquiv (Pi.basisFun ℤ_[p] (Fin n))
    have hdetA : A.det = ((b.toMatrix ((Pi.basisFun ℤ_[p] (Fin n)).reindex e.symm)).det ^ 2) *
        (LinearMap.BilinForm.toMatrix b B).det := by
      rw [← htoMat, ← LinearMap.BilinForm.det_toMatrix_reindex (Pi.basisFun ℤ_[p] (Fin n)) e.symm,
        LinearMap.BilinForm.det_toMatrix_eq_det_sq_mul_det b]
    rw [hb.det_toMatrix, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero] at hdetA
    exact hdet hdetA
  have hu : ∀ i, B (b i) (b i) =
      (PadicInt.unitCoeff (hdiag_ne i) : ℤ_[p]) * (p : ℤ_[p]) ^ (B (b i) (b i)).valuation :=
    fun i ↦ PadicInt.unitCoeff_spec (hdiag_ne i)
  have hsumk : ∑ i, (B (b i) (b i)).valuation = 1 := by
    have h := LinearMap.BilinForm.valuation_det_toMatrix_of_iIsOrtho hb hu
      (Pi.basisFun ℤ_[p] (Fin n))
    rw [htoMat, hval] at h; exact h.symm
  obtain ⟨d₀, hd₀, hEq⟩ := localDensity_diagonal_of_sum_eq_one hp hn hcard
    (fun i ↦ PadicInt.unitCoeff (hdiag_ne i)) (fun i ↦ (B (b i) (b i)).valuation) hsumk
  have hloc := LinearMap.BilinForm.localDensity_toMatrix_of_iIsOrtho hp hb hu
    (Pi.basisFun ℤ_[p] (Fin n))
  rw [htoMat] at hloc; exact ⟨d₀, hd₀, hloc.trans hEq⟩

/-- Odd-prime inverse normalized local density `(α_p(A) / 2)⁻¹` for valuation-`1` determinant in
odd rank `2m + 1` (`m ≥ 1`). -/
theorem invHalfLocalDensity_valuation_det_eq_one_odd_rank {m p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hm : 1 ≤ m) {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ_[p]}
    (hA : A.IsSymm) (hdet : A.det ≠ 0) (hval : A.det.valuation = 1) :
    ∃ ε ∈ ({-1, 1} : Set ℝ), ((A.localDensity : ℝ) / 2)⁻¹ = (2 * (p : ℝ))⁻¹ *
      (∏ i ∈ Finset.range (m - 1), (1 - ((p : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
      (1 - ε * ((p : ℝ) ^ m)⁻¹)⁻¹ := by
  obtain ⟨d₀, hd₀, hloc⟩ := localDensity_valuation_det_eq_one_split hp (by omega) hA hdet hval
  have hsub : 2 * m + 1 - 1 = 2 * (m - 1) + 2 := by omega
  have hsub' : m - 1 + 1 = m := by omega
  rw [hsub, TauCeti.conwaySloaneStdMass_two_mul_add_two, hsub', inv_inv] at hloc
  have hqchi_mem : ((quadraticChar (ZMod p) ((-1) ^ m * d₀) : ℤ) : ℝ) ∈ ({-1, 1} : Set ℝ) := by
    rcases sq_eq_one_iff.mp <| quadraticChar_sq_one <|
        mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) hd₀ with h | h
    · right; rw [Set.mem_singleton_iff]; exact_mod_cast h
    · left; exact_mod_cast h
  refine ⟨_, hqchi_mem, ?_⟩
  have hlocR := congrArg (Rat.cast : ℚ → ℝ) hloc
  push_cast at hlocR; rw [hlocR]
  simp only [div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib]; ring

private theorem inv_one_sub_eps_mul {ε x : ℝ} (hε : ε ∈ ({-1, 1} : Set ℝ)) (hx0 : 0 < x)
    (hx1 : x < 1) : (1 - ε * x)⁻¹ = (1 - x ^ 2)⁻¹ * (1 + ε * x) := by
  have h1 : 1 - ε * x ≠ 0 := by rcases hε with rfl | rfl <;> linarith
  have h2 : 1 - x ^ 2 ≠ 0 := by nlinarith
  field_simp [h1, h2]; rcases hε with rfl | rfl <;> ring

/-- Factored form of `invHalfLocalDensity_valuation_det_eq_one_odd_rank` over `Finset.range m`. -/
theorem invHalfLocalDensity_valuation_det_eq_one_odd_rank_full {m p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hm : 1 ≤ m) {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ_[p]}
    (hA : A.IsSymm) (hdet : A.det ≠ 0) (hval : A.det.valuation = 1) :
    ∃ ε ∈ ({-1, 1} : Set ℝ), ((A.localDensity : ℝ) / 2)⁻¹ = (2 * (p : ℝ))⁻¹ *
      (∏ i ∈ Finset.range m, (1 - ((p : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
      (1 + ε * ((p : ℝ) ^ m)⁻¹) := by
  obtain ⟨ε, hε, hEq⟩ := invHalfLocalDensity_valuation_det_eq_one_odd_rank hp hm hA hdet hval
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hfac : (1 - ε * ((p : ℝ) ^ m)⁻¹)⁻¹ =
      (1 - ((p : ℝ) ^ (2 * m))⁻¹)⁻¹ * (1 + ε * ((p : ℝ) ^ m)⁻¹) := by
    rw [← show (((p : ℝ) ^ m)⁻¹) ^ 2 = ((p : ℝ) ^ (2 * m))⁻¹ by rw [inv_pow, ← pow_mul, mul_comm]]
    exact inv_one_sub_eps_mul hε (by positivity)
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp_gt (by omega)))
  refine ⟨ε, hε, ?_⟩
  rw [hEq, hfac]
  conv_rhs => rw [← Nat.sub_add_cancel hm, Finset.prod_range_succ, Nat.sub_add_cancel hm]
  ring

/-- Odd-prime inverse normalized local density `(α_p(A) / 2)⁻¹` for valuation-`1` determinant in
even rank `2m + 2`. -/
theorem invHalfLocalDensity_valuation_det_eq_one_even_rank {m p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {A : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℤ_[p]}
    (hA : A.IsSymm) (hdet : A.det ≠ 0) (hval : A.det.valuation = 1) :
    ((A.localDensity : ℝ) / 2)⁻¹ =
      (2 * (p : ℝ))⁻¹ * ∏ i ∈ Finset.range m, (1 - ((p : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹ := by
  obtain ⟨d₀, -, hloc⟩ := localDensity_valuation_det_eq_one_split hp (by omega) hA hdet hval
  rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega, TauCeti.conwaySloaneStdMass_two_mul_add_one,
    inv_inv] at hloc
  have hlocR := congrArg (Rat.cast : ℚ → ℝ) hloc
  push_cast at hlocR; rw [hlocR]
  simp only [div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib]; ring

private theorem det_map_padicInt_of_det_eq {n p q : ℕ} [Fact p.Prime]
    {S : Matrix (Fin n) (Fin n) ℤ} (hdet : S.det = (q : ℤ)) :
    (S.map (Int.castRingHom ℤ_[p])).det = (q : ℤ_[p]) := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet]; simp

/-- Odd-prime local density formula for prime determinant `p` in odd rank `2m + 1` (`m ≥ 1`). -/
theorem localDensity_prime_det_of_odd_odd_rank {m p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hm : 1 ≤ m) {S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ}
    (hS : S.IsSymm) (hdet : S.det = (p : ℤ)) :
    ∃ ε ∈ ({-1, 1} : Set ℝ), (((S.map (Int.castRingHom ℤ_[p])).localDensity : ℝ) / 2)⁻¹ =
      (2 * (p : ℝ))⁻¹ * (∏ i ∈ Finset.range (m - 1), (1 - ((p : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹) *
        (1 - ε * ((p : ℝ) ^ m)⁻¹)⁻¹ :=
  have hdetp := det_map_padicInt_of_det_eq (p := p) hdet
  invHalfLocalDensity_valuation_det_eq_one_odd_rank hp hm (hS.map _)
    (by rw [hdetp]; exact NeZero.ne _) (by rw [hdetp, PadicInt.valuation_p])

/-- Odd-prime local density formula for prime determinant `p` in even rank `2m + 2`. -/
theorem localDensity_prime_det_of_odd_even_rank {m p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℤ} (hS : S.IsSymm) (hdet : S.det = (p : ℤ)) :
    (((S.map (Int.castRingHom ℤ_[p])).localDensity : ℝ) / 2)⁻¹ =
      (2 * (p : ℝ))⁻¹ * ∏ i ∈ Finset.range m, (1 - ((p : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹ :=
  have hdetp := det_map_padicInt_of_det_eq (p := p) hdet
  invHalfLocalDensity_valuation_det_eq_one_even_rank hp (hS.map _)
    (by rw [hdetp]; exact NeZero.ne _) (by rw [hdetp, PadicInt.valuation_p])

/-- Multiplicative bounds (`1 ± p^{-m}`) for odd-rank prime-determinant local density. -/
theorem localDensity_prime_det_of_odd_odd_rank_bounds {m p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hm : 1 ≤ m) {S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ}
    (hS : S.IsSymm) (hdet : S.det = (p : ℤ)) :
    let base : ℝ := (2 * (p : ℝ))⁻¹ * ∏ i ∈ Finset.range m, (1 - ((p : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹
    base * (1 - ((p : ℝ) ^ m)⁻¹) ≤ (((S.map (Int.castRingHom ℤ_[p])).localDensity : ℝ) / 2)⁻¹ ∧
      (((S.map (Int.castRingHom ℤ_[p])).localDensity : ℝ) / 2)⁻¹ ≤
        base * (1 + ((p : ℝ) ^ m)⁻¹) := by
  have hdetp := det_map_padicInt_of_det_eq (p := p) hdet
  obtain ⟨ε, hε, hEq⟩ := invHalfLocalDensity_valuation_det_eq_one_odd_rank_full hp hm (hS.map _)
    (by rw [hdetp]; exact NeZero.ne _) (by rw [hdetp, PadicInt.valuation_p])
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hbase_nonneg : 0 ≤ (2 * (p : ℝ))⁻¹ *
      ∏ i ∈ Finset.range m, (1 - ((p : ℝ) ^ (2 * (i + 1)))⁻¹)⁻¹ :=
    mul_nonneg (by positivity) <| Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr <| by
      linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp_gt (by omega : 2 * (i + 1) ≠ 0))]
  rw [hEq]
  have hpm : (0 : ℝ) ≤ ((p : ℝ) ^ m)⁻¹ := by positivity
  rcases hε with rfl | rfl
  · exact ⟨le_of_eq (by ring), mul_le_mul_of_nonneg_left (by linarith) hbase_nonneg⟩
  · exact ⟨mul_le_mul_of_nonneg_left (by linarith) hbase_nonneg, le_of_eq (by ring)⟩

/-! ### Part 1c: Total positive definite proper class number and genus mass -/

/-- Isometry classes of positive definite integral lattices in `Fin n → ℚ` of determinant `m`. -/
def posDefDetClasses (n m : ℕ) : Set (IsometryQuotient (Fin n → ℚ)) :=
  {c | c.out.IsPosDef ∧ c.out.determinant = (m : ℤ)}

/-- Definitional characterization of `posDefDetClasses`. -/
theorem posDefDetClasses_def (n m : ℕ) :
    posDefDetClasses n m = {c | c.out.IsPosDef ∧ c.out.determinant = (m : ℤ)} := (rfl)

/-- Membership of `L.isometryClass` in `posDefDetClasses n m`. -/
theorem isometryClass_mem_posDefDetClasses_iff {n m : ℕ} {L : IntegralLattice (Fin n → ℚ)} :
    L.isometryClass ∈ posDefDetClasses n m ↔ L.IsPosDef ∧ L.determinant = (m : ℤ) := by
  obtain ⟨e⟩ := isometryClass_eq_isometryClass_iff.mp (isometryClass_out L.isometryClass)
  simp only [posDefDetClasses, Set.mem_ofPred_eq, e.isPosDef_iff, e.determinant_eq]

/-- Finiteness of `posDefDetClasses n m`. -/
theorem finite_posDefDetClasses (n m : ℕ) : (posDefDetClasses n m).Finite := by
  rw [← Set.finite_coe_iff]
  exact finite_of_pairwise_isEmpty_isometry (fun c : posDefDetClasses n m ↦ c.1.out)
    (n := n) (D := (m : ℤ)) (fun c ↦ c.2.1)
    (fun c ↦ by rw [c.1.out.finrank_carrier, Module.finrank_pi, Fintype.card_fin])
    (fun c ↦ c.2.2.le)
    (fun _ _ hne ↦ ⟨fun e ↦ hne (Subtype.ext (IsometryQuotient.eq_of_isometry_out e))⟩)

/-- Proper isometry classes of positive definite lattices in `Fin n → ℚ` of determinant `m`. -/
def posDefDetProperClasses (n m : ℕ) : Set (ProperIsometryQuotient (Fin n → ℚ)) :=
  {c | c.out.IsPosDef ∧ c.out.determinant = (m : ℤ)}

/-- Definitional characterization of `posDefDetProperClasses`. -/
theorem posDefDetProperClasses_def (n m : ℕ) :
    posDefDetProperClasses n m = {c | c.out.IsPosDef ∧ c.out.determinant = (m : ℤ)} := (rfl)

/-- Membership of `L.properIsometryClass` in `posDefDetProperClasses n m`. -/
theorem properIsometryClass_mem_posDefDetProperClasses_iff {n m : ℕ}
    {L : IntegralLattice (Fin n → ℚ)} :
    L.properIsometryClass ∈ posDefDetProperClasses n m ↔ L.IsPosDef ∧ L.determinant = (m : ℤ) := by
  obtain ⟨e, -⟩ := properIsometryClass_eq_properIsometryClass_iff.mp
    (properIsometryClass_out L.properIsometryClass)
  simp only [posDefDetProperClasses, Set.mem_ofPred_eq, e.isPosDef_iff, e.determinant_eq]

/-- `posDefDetProperClasses n m` is the preimage of `posDefDetClasses n m`. -/
theorem posDefDetProperClasses_eq_preimage (n m : ℕ) : posDefDetProperClasses n m =
    ProperIsometryQuotient.toIsometryQuotient ⁻¹' posDefDetClasses n m := by
  ext c; obtain ⟨L, rfl⟩ := properIsometryClass_surjective c
  simp [ProperIsometryQuotient.toIsometryQuotient_properIsometryClass,
    isometryClass_mem_posDefDetClasses_iff, properIsometryClass_mem_posDefDetProperClasses_iff]

/-- Finiteness of `posDefDetProperClasses n m`. -/
theorem finite_posDefDetProperClasses (n m : ℕ) : (posDefDetProperClasses n m).Finite := by
  rw [posDefDetProperClasses_eq_preimage]
  exact (finite_posDefDetClasses n m).preimage' fun c _ ↦ finite_preimage_toIsometryQuotient c

/-- Total proper class number `H⁺(n, m)` of positive definite lattices of rank `n` and det `m`. -/
noncomputable def totalPosDefProperClassNumber (n m : ℕ) : ℕ :=
  Nat.card (posDefDetProperClasses n m)

/-- Definitional equation for `totalPosDefProperClassNumber`. -/
theorem totalPosDefProperClassNumber_def (n m : ℕ) :
    totalPosDefProperClassNumber n m = Nat.card (posDefDetProperClasses n m) := (rfl)

/-- Genera (as class sets `L.genusClasses`) of positive definite lattices of rank `n`, det `m`. -/
def posDefDetGenera (n m : ℕ) : Set (Set (IsometryQuotient (Fin n → ℚ))) :=
  {G | ∃ L : IntegralLattice (Fin n → ℚ), L.IsPosDef ∧ L.determinant = (m : ℤ) ∧
    G = L.genusClasses}

/-- Definitional characterization of `posDefDetGenera`. -/
theorem posDefDetGenera_def (n m : ℕ) : posDefDetGenera n m =
    {G | ∃ L : IntegralLattice (Fin n → ℚ), L.IsPosDef ∧ L.determinant = (m : ℤ) ∧
      G = L.genusClasses} := (rfl)

/-- Finiteness of `posDefDetGenera n m`. -/
theorem finite_posDefDetGenera (n m : ℕ) : (posDefDetGenera n m).Finite := by
  refine ((finite_posDefDetClasses n m).image fun c ↦ c.out.genusClasses).subset ?_
  rintro G ⟨L, hpos, hdet, rfl⟩
  refine ⟨L.isometryClass, isometryClass_mem_posDefDetClasses_iff.mpr ⟨hpos, hdet⟩, ?_⟩
  obtain ⟨e⟩ := isometryClass_eq_isometryClass_iff.mp (isometryClass_out L.isometryClass)
  exact e.sameGenus.genusClasses_eq

/-- Total genus mass `M(n, m) = ∑_G m(G)` over positive definite genera of rank `n`, det `m`. -/
noncomputable def totalPosDefGenusMass (n m : ℕ) : ℚ :=
  ∑ᶠ G ∈ posDefDetGenera n m,
    have : Decidable G.Nonempty := Classical.dec _
    if h : G.Nonempty then h.some.out.mass else 0

/-- Definitional equation for `totalPosDefGenusMass`. -/
theorem totalPosDefGenusMass_def (n m : ℕ) : totalPosDefGenusMass n m =
    ∑ᶠ G ∈ posDefDetGenera n m,
      have : Decidable G.Nonempty := Classical.dec _
      if h : G.Nonempty then h.some.out.mass else 0 := (rfl)

private theorem genusMass_summand_eq {n : ℕ} (L : IntegralLattice (Fin n → ℚ)) :
    (have : Decidable L.genusClasses.Nonempty := Classical.dec _
      if h : L.genusClasses.Nonempty then h.some.out.mass else 0) = L.mass := by
  rw [dite_eq_left L.genusClasses_nonempty]
  exact (mem_genusClasses_iff.mp L.genusClasses_nonempty.some_mem).symm.mass_eq

private theorem finrank_unitLattice_fin (n : ℕ) : finrank ℤ (unitLattice (Fin n)) = n := by
  rw [(unitLattice (Fin n)).finrank_carrier, Module.finrank_pi, Fintype.card_fin]

private theorem nonempty_isometry_unitLattice_fin_one {L : IntegralLattice (Fin 1 → ℚ)}
    (hdet : L.determinant = 1) : Nonempty (L.Isometry (unitLattice (Fin 1))) := by
  have hrL : finrank ℤ L = 1 := by rw [L.finrank_carrier, Module.finrank_pi, Fintype.card_fin]
  exact nonempty_isometry_of_finrank_le_one (hrL.trans (finrank_unitLattice_fin 1).symm) hrL.le
    (by rw [hdet, unitLattice_determinant])

/-- In rank `1` and determinant `1`, the unique positive definite proper class is `I_1`. -/
theorem posDefDetProperClasses_one_one :
    posDefDetProperClasses 1 1 = {(unitLattice (Fin 1)).properIsometryClass} := by
  ext c; obtain ⟨L, rfl⟩ := properIsometryClass_surjective c
  rw [properIsometryClass_mem_posDefDetProperClasses_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hdet⟩; obtain ⟨e⟩ := nonempty_isometry_unitLattice_fin_one hdet
    have hmem : L.properIsometryClass ∈ (unitLattice (Fin 1)).genusProperClasses :=
      properIsometryClass_mem_genusProperClasses_iff.mpr e.sameGenus.symm
    rwa [genusProperClasses_eq_singleton_of_finrank_le_one (finrank_unitLattice_fin 1).le,
      Set.mem_singleton_iff] at hmem
  · intro h; obtain ⟨e, -⟩ := properIsometryClass_eq_properIsometryClass_iff.mp h
    exact ⟨e.isPosDef_iff.mpr (isPosDef_unitLattice (Fin 1)),
      by rw [e.determinant_eq, unitLattice_determinant]; rfl⟩

/-- In rank `1` and determinant `1`, the total positive definite proper class number is `1`. -/
theorem totalPosDefProperClassNumber_one_one : totalPosDefProperClassNumber 1 1 = 1 := by
  rw [totalPosDefProperClassNumber_def, posDefDetProperClasses_one_one, Nat.card_unique]

/-- In rank `1` and determinant `1`, the unique positive definite genus is that of `I_1`. -/
theorem posDefDetGenera_one_one : posDefDetGenera 1 1 = {(unitLattice (Fin 1)).genusClasses} := by
  ext G; rw [posDefDetGenera_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨L, _, hdet, hG⟩ ↦ ?_, fun h ↦ h ▸ ⟨unitLattice (Fin 1), isPosDef_unitLattice _,
    by rw [unitLattice_determinant]; rfl, rfl⟩⟩
  exact hG.trans (nonempty_isometry_unitLattice_fin_one hdet).some.sameGenus.genusClasses_eq

/-- In rank `1` and determinant `1`, the total positive definite genus mass is `1 / 2`. -/
theorem totalPosDefGenusMass_one_one : totalPosDefGenusMass 1 1 = 1 / 2 := by
  rw [totalPosDefGenusMass_def, posDefDetGenera_one_one, finsum_mem_singleton, genusMass_summand_eq,
    mass_eq_inv_two_of_finrank_eq_one (finrank_unitLattice_fin 1), one_div]

/-- Rank-`1` base case matching Kitaoka's odd-rank ratio `H⁺(1, 1) = 2 M(1, 1) = 1`. -/
theorem totalPosDefProperClassNumber_one_one_eq_two_mul_genusMass :
    totalPosDefProperClassNumber 1 1 = 1 ∧
      (totalPosDefProperClassNumber 1 1 : ℚ) = 2 * totalPosDefGenusMass 1 1 := by
  rw [totalPosDefProperClassNumber_one_one, totalPosDefGenusMass_one_one]; norm_num

private theorem rankOneLattice_isSymm (m : ℕ) :
    (Matrix.of fun _ _ : Fin 1 ↦ (m : ℤ)).IsSymm :=
  funext fun _ ↦ rfl

private noncomputable def rankOneLattice (m : ℕ) : IntegralLattice (Fin 1 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 1)) (Matrix.of fun _ _ ↦ (m : ℤ))
    (rankOneLattice_isSymm m)

private theorem finrank_rankOneLattice (m : ℕ) : finrank ℤ (rankOneLattice m) = 1 := by
  rw [(rankOneLattice m).finrank_carrier, Module.finrank_pi, Fintype.card_fin]

private theorem determinant_rankOneLattice (m : ℕ) :
    (rankOneLattice m).determinant = (m : ℤ) := by
  rw [rankOneLattice, determinant_ofGramMatrix, Matrix.det_unique]; rfl

private theorem isPosDef_rankOneLattice {m : ℕ} (hm : 0 < m) :
    (rankOneLattice m).IsPosDef := by
  rw [rankOneLattice, isPosDef_ofGramMatrix_iff, Matrix.posDef_fin_one_iff]
  simp [hm]

private theorem nonempty_isometry_rankOneLattice {m : ℕ} {L : IntegralLattice (Fin 1 → ℚ)}
    (hdet : L.determinant = (m : ℤ)) : Nonempty (L.Isometry (rankOneLattice m)) := by
  have hrL : finrank ℤ L = 1 := by
    rw [L.finrank_carrier, Module.finrank_pi, Fintype.card_fin]
  exact nonempty_isometry_of_finrank_le_one (hrL.trans (finrank_rankOneLattice m).symm) hrL.le
    (by rw [hdet, determinant_rankOneLattice])

private theorem posDefDetProperClasses_one_of_pos {m : ℕ} (hm : 0 < m) :
    posDefDetProperClasses 1 m = {(rankOneLattice m).properIsometryClass} := by
  ext c; obtain ⟨L, rfl⟩ := properIsometryClass_surjective c
  rw [properIsometryClass_mem_posDefDetProperClasses_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hdet⟩; obtain ⟨e⟩ := nonempty_isometry_rankOneLattice hdet
    have hmem : L.properIsometryClass ∈ (rankOneLattice m).genusProperClasses :=
      properIsometryClass_mem_genusProperClasses_iff.mpr e.sameGenus.symm
    rwa [genusProperClasses_eq_singleton_of_finrank_le_one (finrank_rankOneLattice m).le,
      Set.mem_singleton_iff] at hmem
  · intro h; obtain ⟨e, -⟩ := properIsometryClass_eq_properIsometryClass_iff.mp h
    exact ⟨e.isPosDef_iff.mpr (isPosDef_rankOneLattice hm),
      by rw [e.determinant_eq, determinant_rankOneLattice]⟩

private theorem posDefDetGenera_one_of_pos {m : ℕ} (hm : 0 < m) :
    posDefDetGenera 1 m = {(rankOneLattice m).genusClasses} := by
  ext G; rw [posDefDetGenera_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨L, _, hdet, hG⟩ ↦ ?_, fun h ↦ h ▸ ⟨rankOneLattice m, isPosDef_rankOneLattice hm,
    determinant_rankOneLattice m, rfl⟩⟩
  exact hG.trans (nonempty_isometry_rankOneLattice hdet).some.sameGenus.genusClasses_eq

/-- Rank-`1` evaluation for every determinant `m ≥ 1`: `H⁺(1, m) = 1`, `M(1, m) = 1 / 2`, and
`H⁺(1, m) = 2 M(1, m)`. -/
theorem totalPosDefProperClassNumber_one_of_pos {m : ℕ} (hm : 0 < m) :
    totalPosDefProperClassNumber 1 m = 1 ∧
      totalPosDefGenusMass 1 m = 1 / 2 ∧
      (totalPosDefProperClassNumber 1 m : ℚ) = 2 * totalPosDefGenusMass 1 m := by
  have hH : totalPosDefProperClassNumber 1 m = 1 := by
    rw [totalPosDefProperClassNumber_def, posDefDetProperClasses_one_of_pos hm, Nat.card_unique]
  have hM : totalPosDefGenusMass 1 m = 1 / 2 := by
    rw [totalPosDefGenusMass_def, posDefDetGenera_one_of_pos hm, finsum_mem_singleton,
      genusMass_summand_eq, mass_eq_inv_two_of_finrank_eq_one (finrank_rankOneLattice m), one_div]
  refine ⟨hH, hM, ?_⟩
  rw [hH, hM]; norm_num

/-! ### Part 1d: Sharpness counterexample for `n ≥ 2` in Siegel's mass formula -/

private theorem localDensity_unit_fin_one_two :
    (1 : Matrix (Fin 1) (Fin 1) ℤ_[2]).localDensity = 4 := by
  have hstab := Matrix.localDensityCount_div_pow_of_dvd (A := (1 : Matrix (Fin 1) (Fin 1) ℤ_[2]))
    Matrix.transpose_one (e := 1) (by rw [Matrix.det_one, mul_one, pow_one]; exact dvd_refl _)
    (r := 3) (by decide)
  rw [Fintype.card_fin, show (1 : ℕ).choose 2 = 0 by decide, mul_zero, pow_zero, div_one,
    Matrix.localDensityCount_def, Matrix.map_one _ (map_zero _) (map_one _)] at hstab
  let e : Matrix.isometryMatrices (1 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 3))) ≃
      {x : ZMod 8 // x * x = 1} :=
    { toFun := fun X ↦ ⟨X.1 0 0, by
        simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.mem_isometryMatrices.mp X.2) 0) 0⟩
      invFun := fun x ↦ ⟨Matrix.of fun _ _ ↦ x.1, Matrix.mem_isometryMatrices.mpr <| by
        ext i j; fin_cases i; fin_cases j; simpa [Matrix.mul_apply] using x.2⟩
      left_inv := fun X ↦ Subtype.ext <| by ext i j; fin_cases i; fin_cases j; rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← hstab, Nat.card_congr e, Nat.card_eq_fintype_card]; norm_cast

private theorem pi_rpow_mul_gamma_one_half :
    Real.pi ^ (-(1 * 2 : ℝ) / 4) * Real.Gamma (1 / 2) = 1 := by
  rw [Real.Gamma_one_half_eq, show -(1 * 2 : ℝ) / 4 = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)

/-- **Sharpness of `n ≥ 2` in Siegel's mass formula.** For `I_1`, the archimedean factor
`2 π^{-1/2} Γ(1/2) = 2` times `(α_2(I_1) / 2)⁻¹ = 1 / 2` equals `1 ≠ 1 / 2 = m(I_1)`. -/
theorem siegel_mass_formula_rank_one_counterexample :
    2 * Real.pi ^ (-(1 * 2 : ℝ) / 4) * Real.Gamma (1 / 2) *
        (((1 : Matrix (Fin 1) (Fin 1) ℤ_[2]).localDensity : ℝ) / 2)⁻¹ = 1 ∧
      (1 : ℝ) ≠ ((unitLattice (Fin 1)).mass : ℝ) ∧ ((unitLattice (Fin 1)).mass : ℝ) = 1 / 2 := by
  have hmass : ((unitLattice (Fin 1)).mass : ℝ) = 1 / 2 := by
    rw [mass_eq_inv_two_of_finrank_eq_one (finrank_unitLattice_fin 1)]; norm_num
  exact ⟨by rw [localDensity_unit_fin_one_two, mul_assoc 2, pi_rpow_mul_gamma_one_half]; norm_num,
    by rw [hmass]; norm_num, hmass⟩

private noncomputable def localDensityOrZero {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) : ℚ :=
  if hp : p.Prime then have : Fact p.Prime := ⟨hp⟩; (S.map (Int.castRingHom ℤ_[p])).localDensity
  else 0

private theorem tendsto_localDensityOrZero_of_det_ne_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : S.IsSymm) (hdet : S.det ≠ 0) (p : ℕ) [Fact p.Prime] :
    Tendsto (fun r ↦ ((S.map (Int.castRingHom ℤ_[p])).localDensityCount r : ℚ) /
        (p : ℚ) ^ (r * (Fintype.card (Fin n)).choose 2)) atTop (𝓝 (localDensityOrZero S p)) := by
  simp only [localDensityOrZero, dite_eq_left (Fact.out : p.Prime)]
  exact Matrix.tendsto_localDensityCount_div_of_det_ne_zero
    (by rw [← Matrix.transpose_map, hS.eq])
    (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact Int.cast_ne_zero.mpr hdet)

/-- For the rank-`1` unit Gram matrix `(1)`, the unordered Euler product of `(α_p((1)) / 2)⁻¹`
over all rational primes `p` converges to `1 / 2` (with odd-prime product `1` and dyadic factor
`(α_2((1)) / 2)⁻¹ = 1 / 2`). -/
theorem hasProd_invHalfLocalDensity_unit_fin_one :
    HasProd
      (fun p : Nat.Primes ↦
        have : Fact (p : ℕ).Prime := ⟨p.2⟩
        (((1 : Matrix (Fin 1) (Fin 1) ℤ_[p]).localDensity : ℝ) / 2)⁻¹)
      (1 / 2 : ℝ) := by
  let fR : Nat.Primes → ℝ := fun p ↦
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    (((1 : Matrix (Fin 1) (Fin 1) ℤ_[p]).localDensity : ℝ) / 2)⁻¹
  let fC : Nat.Primes → ℂ := fun p ↦ Complex.ofReal (fR p)
  have hgood := Matrix.hasProd_inv_half_localDensity_of_card_eq_one
    (A := (1 : Matrix (Fin 1) (Fin 1) ℤ)) (by simp) (Fintype.card_fin 1)
    (α := localDensityOrZero 1)
    (fun p _ _ ↦ tendsto_localDensityOrZero_of_det_ne_zero Matrix.isSymm_one (by simp) p)
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hcompl_iff (p : Nat.Primes) :
      p ∉ ({p2} : Finset Nat.Primes) ↔
        ¬ (p : ℕ) ∣ (2 * (1 : Matrix (Fin 1) (Fin 1) ℤ).det).natAbs := by
    rw [Matrix.det_one, mul_one, show (2 : ℤ).natAbs = 2 by decide, Finset.mem_singleton]
    refine ⟨fun hne hdvd ↦ ?_, fun hndvd h ↦ hndvd (by rw [h])⟩
    exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp hdvd))
  have hgood' :
      HasProd (fun p : {p : Nat.Primes // p ∉ ({p2} : Finset Nat.Primes)} ↦ fC p.1) 1 := by
    refine (((Equiv.subtypeEquivRight hcompl_iff).hasProd_iff
      (f := fun p :
          {p : Nat.Primes // ¬ (p : ℕ) ∣ (2 * (1 : Matrix (Fin 1) (Fin 1) ℤ).det).natAbs} ↦
        ((localDensityOrZero 1 p.1 : ℂ) / 2)⁻¹)).mpr hgood).congr_fun fun p ↦ ?_
    have : Fact (p.1 : ℕ).Prime := ⟨p.1.2⟩
    dsimp only [Function.comp_apply, Equiv.subtypeEquivRight_apply]
    simp only [fC, fR, localDensityOrZero, dite_eq_left p.1.2,
      Matrix.map_one _ (map_zero _) (map_one _)]
    push_cast; rfl
  have hfull := (({p2} : Finset Nat.Primes).hasProd fC).mul_compl hgood'
  rw [Finset.prod_singleton, mul_one] at hfull
  have hp2_val : fC p2 = Complex.ofReal (1 / 2 : ℝ) := by
    simp only [fC, fR, p2, localDensity_unit_fin_one_two]; norm_num
  rw [hp2_val] at hfull
  change Tendsto (fun s : Finset Nat.Primes ↦ ∏ p ∈ s, fR p) atTop (𝓝 (1 / 2 : ℝ))
  have hre : Tendsto (fun s : Finset Nat.Primes ↦ (∏ p ∈ s, fC p).re) atTop
      (𝓝 (Complex.ofReal (1 / 2 : ℝ)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hfull
  simpa only [fC, ← Complex.ofReal_prod, Complex.ofReal_re] using hre

/-- **Full Euler-product sharpness of `n ≥ 2` in Siegel's mass formula.** For `I_1`, the
archimedean prefactor `2 π^{-1/2} Γ(1/2)` times the convergent unordered Euler product
`∏' p, (α_p((1)) / 2)⁻¹` equals `1 ≠ 1 / 2 = m(I_1)`. -/
theorem siegel_mass_formula_rank_one_tprod_ne :
    2 * Real.pi ^ (-(1 * 2 : ℝ) / 4) * Real.Gamma (1 / 2) *
        (∏' p : Nat.Primes,
          have : Fact (p : ℕ).Prime := ⟨p.2⟩
          (((1 : Matrix (Fin 1) (Fin 1) ℤ_[p]).localDensity : ℝ) / 2)⁻¹) = 1 ∧
      2 * Real.pi ^ (-(1 * 2 : ℝ) / 4) * Real.Gamma (1 / 2) *
          (∏' p : Nat.Primes,
            have : Fact (p : ℕ).Prime := ⟨p.2⟩
            (((1 : Matrix (Fin 1) (Fin 1) ℤ_[p]).localDensity : ℝ) / 2)⁻¹) ≠
        ((unitLattice (Fin 1)).mass : ℝ) := by
  have htprod :
      (∏' p : Nat.Primes,
        have : Fact (p : ℕ).Prime := ⟨p.2⟩
        (((1 : Matrix (Fin 1) (Fin 1) ℤ_[p]).localDensity : ℝ) / 2)⁻¹) = 1 / 2 :=
    hasProd_invHalfLocalDensity_unit_fin_one.tprod_eq
  have hmass : ((unitLattice (Fin 1)).mass : ℝ) = 1 / 2 := by
    rw [mass_eq_inv_two_of_finrank_eq_one (finrank_unitLattice_fin 1)]; norm_num
  have hval :
      2 * Real.pi ^ (-(1 * 2 : ℝ) / 4) * Real.Gamma (1 / 2) *
          (∏' p : Nat.Primes,
            have : Fact (p : ℕ).Prime := ⟨p.2⟩
            (((1 : Matrix (Fin 1) (Fin 1) ℤ_[p]).localDensity : ℝ) / 2)⁻¹) = 1 := by
    rw [htprod, mul_assoc 2, pi_rpow_mul_gamma_one_half]; norm_num
  exact ⟨hval, by rw [hval, hmass]; norm_num⟩

end PaperLib.NumberTheory.IntegralLattice
