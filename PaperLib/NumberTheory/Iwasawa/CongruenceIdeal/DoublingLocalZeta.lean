/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# Doubling Local Zeta Polynomials, Power-Series Expansions, and Gindikin-Karpelevich Ratios

This module develops the unramified local algebraic and root-theoretic foundations of the
Piatetski-Shapiro-Rallis and Garrett-Shimura doubling method for `U(1, 1) × U(1, 1) ↪ U(2, 2)`
at split and inert primes:

1. **Unramified Satake parameters and degree-4 doubling / quadratic base-change Euler factors**:
   the carrier `HeckeSatakePair R` with trace `α + β`, determinant `α * β`, Weyl swap involution,
   character twist, quadratic base change `(α², β²)`, Newton power sums, the degree-2 Hecke
   polynomial `1 - (α + β) X + α β X²`, the split degree-4 doubling inverse Euler polynomial
   `(1 - α ψ₁ X)(1 - β ψ₁ X)(1 - α ψ₂ X)(1 - β ψ₂ X)`, the inert quadratic base-change inverse
   Euler polynomial `(1 - α² ψ X²)(1 - β² ψ X²)`, the quadratic sign bridge at `ψ_K(q) = -1`, and
   exact geometric inverse and logarithmic derivative expansions in `PowerSeries R`.
2. **Unramified Gindikin-Karpelevich Siegel-Klingen intertwining ratios on `U(2, 2)`**:
   the local intertwining numerators, denominators, and ratios at both split places (`GL₄(F_v)` of
   residue norm `q`) and inert places (quasi-split `U(2, 2)(F_v)` over an unramified quadratic
   extension `E_v / F_v` of residue norm `q²`), their exact derivation from rank-1 `A₃` and `C₂`
   root factors without sign fudge factors, the Siegel-to-Klingen stage decomposition, local
   abelian `L`-factor normalization, strict positivity (`> 1` and `> 0`) on ordered fields (`ℚ` and
   `ℝ`) for `q ≥ 2` and `s ≥ 2`, pole sharpness at `s = 1`, and exact rational evaluations for
   `q ∈ {2, 3, 5}` and classical weights `w ∈ {2, 3}`.

For ordinary `p`-stabilization on the `2`-dimensional `p`-old space, the Coates-Perrin-Riou /
Skinner-Urban modified local `p`-adic multiplier, `p`-adic unit non-vanishing over local rings and
`ℤ_[p]`, and concrete `ℤ_[5]` / `ℤ_[7]` modular witnesses and sharpness counterexamples, see
`PaperLib.NumberTheory.PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.OrdinaryLocalFactor`.

## Main declarations

* `Doubling.HeckeSatakePair`,
  `Doubling.heckePoly`,
  `Doubling.doublingInvEulerPoly`,
  `Doubling.inertInvEulerPoly`: unramified Satake pairs and split/inert
  degree-4 inverse Euler polynomials in `R[X]`.
* `Doubling.doublingEulerSeries`,
  `Doubling.doublingLogDerivSeries`,
  `Doubling.coeff_doublingLogDerivSeries`,
  `Doubling.inertEulerSeries`: formal power-series Euler inverses and
  logarithmic derivative expansion in `R⟦X⟧`.
* `Doubling.splitGKNum`, `Doubling.splitGKDen`,
  `Doubling.splitGKRatio`, `Doubling.inertGKNum`,
  `Doubling.inertGKDen`, `Doubling.inertGKRatio`,
  `Doubling.unitaryGKRatio`: unramified Gindikin-Karpelevich local factors on
  `U(2, 2)` at split and inert places.
* `Doubling.splitGKRatio_eq_gl4_product`,
  `Doubling.inertGKRatio_eq_c2_product`,
  `Doubling.unitaryGKRatio_eq_lFactor_ratio`,
  `Doubling.splitGKRatio_pos`,
  `Doubling.inertGKRatio_pos`: root-system derivations, `L`-value
  normalization, and critical-range positivity.

## References

* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for GL₂*, Invent. Math. **195** (2014),
  no. 1, 1-277, Section 9.
* X. Wan, *Iwasawa main conjecture for Hilbert modular forms*, Forum Math. Sigma **3** (2015), e18,
  1-95, Section 4.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics, vol. 93, Amer. Math. Soc., 1997.
-/

public section

open Polynomial
open scoped PowerSeries

namespace PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.Doubling

/-! ### Section 1: Unramified Hecke-Satake Pairs and Degree-4 Doubling Euler Factors -/

/-- An unramified local Hecke-Satake parameter pair `(α, β)` over a type `R`, representing the
Frobenius or Satake eigenvalues of an unramified local representation of `GL₂` or `U(1, 1)`. -/
structure HeckeSatakePair (R : Type*) where
  /-- First Satake root `α`. -/
  α : R
  /-- Second Satake root `β`. -/
  β : R

namespace HeckeSatakePair

/-- Extensionality for `HeckeSatakePair`. -/
theorem ext {R : Type*} {P Q : HeckeSatakePair R} (hα : P.α = Q.α) (hβ : P.β = Q.β) :
    P = Q := by
  cases P
  cases Q
  congr

/-- Weyl involution `(α, β) ↦ (β, α)` swapping the two Satake roots. -/
@[expose]
def swap {R : Type*} (P : HeckeSatakePair R) : HeckeSatakePair R :=
  ⟨P.β, P.α⟩

/-- The Weyl swap is an involution on `HeckeSatakePair R`. -/
theorem swap_swap {R : Type*} (P : HeckeSatakePair R) : P.swap.swap = P := by
  cases P
  rfl

/-- Hecke trace `α + β` of a Satake pair `P` (the `T_v`-eigenvalue `a_v`). -/
@[expose]
def heckeTr {R : Type*} [CommRing R] (P : HeckeSatakePair R) : R :=
  P.α + P.β

/-- Explicit unfolding formula `P.heckeTr = P.α + P.β`. -/
theorem heckeTr_def {R : Type*} [CommRing R] (P : HeckeSatakePair R) :
    P.heckeTr = P.α + P.β :=
  rfl

/-- Hecke determinant `α * β` of a Satake pair `P` (the central-character factor `d_v`). -/
@[expose]
def heckeDet {R : Type*} [CommRing R] (P : HeckeSatakePair R) : R :=
  P.α * P.β

/-- Explicit unfolding formula `P.heckeDet = P.α * P.β`. -/
theorem heckeDet_def {R : Type*} [CommRing R] (P : HeckeSatakePair R) :
    P.heckeDet = P.α * P.β :=
  rfl

attribute [scoped simp] heckeTr_def heckeDet_def

/-- Regularity discriminant `(α - β) ^ 2` of a Satake pair `P`. -/
@[expose]
def heckeDisc {R : Type*} [CommRing R] (P : HeckeSatakePair R) : R :=
  (P.α - P.β) ^ 2

/-- Character twist `(α, β) ↦ (α * ψ, β * ψ)` of a Satake pair by `ψ : R`. -/
@[expose]
def twist {R : Type*} [CommRing R] (P : HeckeSatakePair R) (ψ : R) : HeckeSatakePair R :=
  ⟨P.α * ψ, P.β * ψ⟩

/-- Unramified quadratic base-change Satake pair `(α ^ 2, β ^ 2)` at an inert prime. -/
@[expose]
def baseChangeSq {R : Type*} [CommRing R] (P : HeckeSatakePair R) : HeckeSatakePair R :=
  ⟨P.α ^ 2, P.β ^ 2⟩

/-- Functorial pushforward of `HeckeSatakePair` along a ring homomorphism `f : R →+* S`. -/
@[expose]
def map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : HeckeSatakePair R) :
    HeckeSatakePair S :=
  ⟨f P.α, f P.β⟩

/-- `n`-th Newton power sum `α ^ n + β ^ n` of the Satake roots of `P`. -/
@[expose]
def newtonPowerSum {R : Type*} [CommRing R] (P : HeckeSatakePair R) (n : ℕ) : R :=
  P.α ^ n + P.β ^ n

/-- Symmetry of the Hecke trace under `(α, β) ↦ (β, α)`. -/
theorem heckeTr_swap {R : Type*} [CommRing R] (P : HeckeSatakePair R) :
    P.swap.heckeTr = P.heckeTr :=
  add_comm P.β P.α

/-- Symmetry of the Hecke determinant under `(α, β) ↦ (β, α)`. -/
theorem heckeDet_swap {R : Type*} [CommRing R] (P : HeckeSatakePair R) :
    P.swap.heckeDet = P.heckeDet :=
  mul_comm P.β P.α

/-- Symmetry of the discriminant `(α - β) ^ 2` under `(α, β) ↦ (β, α)`. -/
theorem heckeDisc_swap {R : Type*} [CommRing R] (P : HeckeSatakePair R) :
    P.swap.heckeDisc = P.heckeDisc := by
  dsimp [swap, heckeDisc]
  ring

/-- Polynomial identity `heckeDisc = heckeTr ^ 2 - 4 * heckeDet`. -/
theorem heckeDisc_eq_tr_sq_sub_four_det {R : Type*} [CommRing R] (P : HeckeSatakePair R) :
    P.heckeDisc = P.heckeTr ^ 2 - 4 * P.heckeDet := by
  dsimp [heckeDisc, heckeTr, heckeDet]
  ring

/-- Trace and determinant formulas under character twisting by `ψ`. -/
theorem twist_tr_and_det {R : Type*} [CommRing R] (P : HeckeSatakePair R) (ψ : R) :
    (P.twist ψ).heckeTr = ψ * P.heckeTr ∧ (P.twist ψ).heckeDet = ψ ^ 2 * P.heckeDet := by
  dsimp [twist, heckeTr, heckeDet]
  exact ⟨by ring, by ring⟩

/-- Trace and determinant formulas for the quadratic base-change pair `(α ^ 2, β ^ 2)`. -/
theorem baseChangeSq_tr_and_det {R : Type*} [CommRing R] (P : HeckeSatakePair R) :
    P.baseChangeSq.heckeTr = P.heckeTr ^ 2 - 2 * P.heckeDet ∧
      P.baseChangeSq.heckeDet = P.heckeDet ^ 2 := by
  dsimp [baseChangeSq, heckeTr, heckeDet]
  exact ⟨by ring, by ring⟩

/-- Symmetry of `newtonPowerSum` under `(α, β) ↦ (β, α)`. -/
theorem newtonPowerSum_swap {R : Type*} [CommRing R] (P : HeckeSatakePair R) (n : ℕ) :
    P.swap.newtonPowerSum n = P.newtonPowerSum n :=
  add_comm (P.β ^ n) (P.α ^ n)

/-- Two-step Newton recurrence `S_{n+2} = tr(P) S_{n+1} - det(P) S_n` for Satake power sums. -/
theorem newtonPowerSum_add_two {R : Type*} [CommRing R] (P : HeckeSatakePair R) (n : ℕ) :
    P.newtonPowerSum (n + 2) =
      P.heckeTr * P.newtonPowerSum (n + 1) - P.heckeDet * P.newtonPowerSum n := by
  dsimp [newtonPowerSum, heckeTr, heckeDet]
  ring

end HeckeSatakePair

/-- Unramified degree-2 Hecke inverse Euler polynomial `1 - tr(P) X + det(P) X ^ 2` in `R[X]`. -/
@[expose]
noncomputable def heckePoly {R : Type*} [CommRing R] (P : HeckeSatakePair R) : R[X] :=
  1 - C P.heckeTr * X + C P.heckeDet * X ^ 2

/-- Linear Satake factorization `heckePoly P = (1 - α X)(1 - β X)` in `R[X]`. -/
theorem heckePoly_factor {R : Type*} [CommRing R] (P : HeckeSatakePair R) :
    heckePoly P = (1 - C P.α * X) * (1 - C P.β * X) := by
  dsimp [heckePoly, HeckeSatakePair.heckeTr, HeckeSatakePair.heckeDet]
  simp only [map_add, map_mul]
  ring

/-- Functional symmetry of `heckePoly` under `(α, β) ↦ (β, α)`. -/
theorem heckePoly_swap {R : Type*} [CommRing R] (P : HeckeSatakePair R) :
    heckePoly P.swap = heckePoly P := by
  rw [heckePoly_factor, heckePoly_factor]
  dsimp [HeckeSatakePair.swap]
  ring

/-- Scalar evaluation of `heckePoly P` at `x : R` in both trace-determinant and factored forms. -/
theorem eval_heckePoly {R : Type*} [CommRing R] (P : HeckeSatakePair R) (x : R) :
    (heckePoly P).eval x = 1 - P.heckeTr * x + P.heckeDet * x ^ 2 ∧
      (heckePoly P).eval x = (1 - P.α * x) * (1 - P.β * x) := by
  constructor
  · simp [heckePoly]
  · rw [heckePoly_factor]
    simp

/-- Degree-4 twisted Rankin-Selberg / doubling inverse Euler polynomial at a split prime
`v = w w̄` with local character values `(ψ₁, ψ₂ : R)`:
`(1 - α ψ₁ X)(1 - β ψ₁ X)(1 - α ψ₂ X)(1 - β ψ₂ X)` in `R[X]`. -/
@[expose]
noncomputable def doublingInvEulerPoly {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) : R[X] :=
  (1 - C (P.α * ψ₁) * X) * (1 - C (P.β * ψ₁) * X) *
    (1 - C (P.α * ψ₂) * X) * (1 - C (P.β * ψ₂) * X)

/-- Exact factorization of `doublingInvEulerPoly` as the product of the two twisted degree-2 Hecke
polynomials `heckePoly (P.twist ψ₁) * heckePoly (P.twist ψ₂)`. -/
theorem doublingInvEulerPoly_eq_mul_heckePoly {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) :
    doublingInvEulerPoly P ψ₁ ψ₂ = heckePoly (P.twist ψ₁) * heckePoly (P.twist ψ₂) := by
  rw [heckePoly_factor, heckePoly_factor]
  dsimp [doublingInvEulerPoly, HeckeSatakePair.twist]
  ring

/-- Scalar evaluation of `doublingInvEulerPoly P ψ₁ ψ₂` at `x : R`. -/
theorem eval_doublingInvEulerPoly {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ x : R) :
    (doublingInvEulerPoly P ψ₁ ψ₂).eval x =
      (1 - P.α * ψ₁ * x) * (1 - P.β * ψ₁ * x) *
        (1 - P.α * ψ₂ * x) * (1 - P.β * ψ₂ * x) := by
  simp [doublingInvEulerPoly]

/-- Functional symmetry of `doublingInvEulerPoly` under the Satake Weyl swap `(α, β) ↦ (β, α)`. -/
theorem doublingInvEulerPoly_swap_pair {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) :
    doublingInvEulerPoly P.swap ψ₁ ψ₂ = doublingInvEulerPoly P ψ₁ ψ₂ := by
  dsimp [doublingInvEulerPoly, HeckeSatakePair.swap]
  ring

/-- Functional symmetry of `doublingInvEulerPoly` under conjugate prime swap `(ψ₁, ψ₂) ↦ (ψ₂, ψ₁)`.
-/
theorem doublingInvEulerPoly_swap_chars {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) :
    doublingInvEulerPoly P ψ₂ ψ₁ = doublingInvEulerPoly P ψ₁ ψ₂ := by
  dsimp [doublingInvEulerPoly]
  ring

/-- Functoriality of `doublingInvEulerPoly` under a ring homomorphism `f : R →+* S`. -/
theorem map_doublingInvEulerPoly {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) :
    (doublingInvEulerPoly P ψ₁ ψ₂).map f =
      doublingInvEulerPoly (P.map f) (f ψ₁) (f ψ₂) := by
  simp [doublingInvEulerPoly, HeckeSatakePair.map]

/-- Constant and linear coefficients of `doublingInvEulerPoly P ψ₁ ψ₂` via evaluation and formal
differentiation at `0`. -/
theorem coeff_zero_and_one_doublingInvEulerPoly {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) :
    (doublingInvEulerPoly P ψ₁ ψ₂).coeff 0 = 1 ∧
      (doublingInvEulerPoly P ψ₁ ψ₂).coeff 1 = -(ψ₁ + ψ₂) * P.heckeTr := by
  have hc0 : (doublingInvEulerPoly P ψ₁ ψ₂).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_doublingInvEulerPoly]
    ring
  have hc1 :
      (doublingInvEulerPoly P ψ₁ ψ₂).coeff 1 = -(ψ₁ + ψ₂) * P.heckeTr := by
    have hderiv0 :
        (Polynomial.derivative (doublingInvEulerPoly P ψ₁ ψ₂)).coeff 0 =
          (doublingInvEulerPoly P ψ₁ ψ₂).coeff 1 := by
      rw [Polynomial.coeff_derivative]
      simp
    rw [← hderiv0, Polynomial.coeff_zero_eq_eval_zero]
    dsimp [doublingInvEulerPoly, HeckeSatakePair.heckeTr]
    simp [Polynomial.derivative_mul, Polynomial.derivative_sub]
    ring
  exact ⟨hc0, hc1⟩

/-- Degree bound `natDegree (doublingInvEulerPoly P ψ₁ ψ₂) ≤ 4`. -/
theorem natDegree_doublingInvEulerPoly_le {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) :
    (doublingInvEulerPoly P ψ₁ ψ₂).natDegree ≤ 4 := by
  have hlin : ∀ a : R, (1 - C a * X).natDegree ≤ 1 := by
    intro a
    refine (natDegree_sub_le 1 (C a * X)).trans ?_
    simp only [natDegree_one, zero_le, max_eq_right]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact natDegree_X_le
  dsimp [doublingInvEulerPoly]
  have h12 : ((1 - C (P.α * ψ₁) * X) * (1 - C (P.β * ψ₁) * X)).natDegree ≤ 2 :=
    natDegree_mul_le.trans (Nat.add_le_add (hlin _) (hlin _))
  have h123 :
      ((1 - C (P.α * ψ₁) * X) * (1 - C (P.β * ψ₁) * X) *
        (1 - C (P.α * ψ₂) * X)).natDegree ≤ 3 :=
    natDegree_mul_le.trans (Nat.add_le_add h12 (hlin _))
  exact natDegree_mul_le.trans (Nat.add_le_add h123 (hlin _))

/-- Quadratic base-change inverse Euler polynomial `(1 - α² ψ X²)(1 - β² ψ X²)` in `R[X]` at an
inert prime `v` (where `N_{K/ℚ}(v) = q²`, so the uniformizer Frobenius carries `X²`). -/
@[expose]
noncomputable def inertInvEulerPoly {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ : R) : R[X] :=
  (1 - C (P.α ^ 2 * ψ) * X ^ 2) * (1 - C (P.β ^ 2 * ψ) * X ^ 2)

/-- `inertInvEulerPoly P ψ` equals `heckePoly (P.baseChangeSq.twist ψ)` composed with `X ^ 2`. -/
theorem inertInvEulerPoly_eq_comp_sq {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ : R) :
    inertInvEulerPoly P ψ = (heckePoly (P.baseChangeSq.twist ψ)).comp (X ^ 2) := by
  rw [heckePoly_factor]
  dsimp [inertInvEulerPoly, HeckeSatakePair.baseChangeSq, HeckeSatakePair.twist]
  simp [sub_comp, mul_comp]

/-- Explicit trace-determinant expansion of `inertInvEulerPoly P ψ`:
`1 - (tr(P)² - 2 det(P)) ψ X² + det(P)² ψ² X⁴`. -/
theorem inertInvEulerPoly_expand {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ : R) :
    inertInvEulerPoly P ψ =
      1 - C ((P.heckeTr ^ 2 - 2 * P.heckeDet) * ψ) * X ^ 2 +
        C (P.heckeDet ^ 2 * ψ ^ 2) * X ^ 4 := by
  dsimp [inertInvEulerPoly, HeckeSatakePair.heckeTr, HeckeSatakePair.heckeDet]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- Functional symmetry of `inertInvEulerPoly` under `(α, β) ↦ (β, α)`. -/
theorem inertInvEulerPoly_swap {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ : R) :
    inertInvEulerPoly P.swap ψ = inertInvEulerPoly P ψ := by
  dsimp [inertInvEulerPoly, HeckeSatakePair.swap]
  ring

/-- **Quadratic Sign Bridge (`ψ_K(q) = -1`)**: for a character pulled back from `ℚ_v^×` via the
quadratic norm (`ψ_v = ψ ^ 2`), the inert base-change inverse Euler polynomial equals the degree-4
doubling polynomial twisted by `(ψ, -ψ)`:
`(1 - α² ψ² X²)(1 - β² ψ² X²) = (1 - α ψ X)(1 - β ψ X)(1 + α ψ X)(1 + β ψ X)`. -/
theorem inertInvEulerPoly_sq_eq_doubling_neg {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ : R) :
    inertInvEulerPoly P (ψ ^ 2) = doublingInvEulerPoly P ψ (-ψ) := by
  dsimp [inertInvEulerPoly, doublingInvEulerPoly]
  simp only [mul_neg, map_neg, map_mul, map_pow]
  ring

/-! ### Concrete Unramified Eisenstein Satake Realizations over `ℤ` -/

/-- Unramified weight-2 Eisenstein Satake pair `(1, q)` at a rational prime power `q`. -/
@[simps -isSimp, expose]
def eisensteinWeightTwoPair (q : ℤ) : HeckeSatakePair ℤ :=
  ⟨1, q⟩

/-- Unramified weight-3 Eisenstein Satake pair `(1, q ^ 2)` at a rational prime power `q`. -/
@[simps -isSimp, expose]
def eisensteinWeightThreePair (q : ℤ) : HeckeSatakePair ℤ :=
  ⟨1, q ^ 2⟩

attribute [scoped simp] eisensteinWeightTwoPair_α eisensteinWeightTwoPair_β
attribute [scoped simp] eisensteinWeightThreePair_α eisensteinWeightThreePair_β

/-- Explicit trace, determinant, and regular discriminant of `eisensteinWeightTwoPair` and
`eisensteinWeightThreePair` for `q ≥ 2`. -/
theorem eisensteinSatakePairs_invariants {q : ℤ} (hq : 2 ≤ q) :
    (eisensteinWeightTwoPair q).heckeTr = 1 + q ∧
      (eisensteinWeightTwoPair q).heckeDet = q ∧
      0 < (eisensteinWeightTwoPair q).heckeDisc ∧
      (eisensteinWeightThreePair q).heckeTr = 1 + q ^ 2 ∧
      (eisensteinWeightThreePair q).heckeDet = q ^ 2 ∧
      0 < (eisensteinWeightThreePair q).heckeDisc := by
  dsimp [eisensteinWeightTwoPair, eisensteinWeightThreePair, HeckeSatakePair.heckeTr,
    HeckeSatakePair.heckeDet, HeckeSatakePair.heckeDisc]
  have h1 : 0 < (1 - q) ^ 2 := by
    have hne : 1 - q ≠ 0 := by omega
    exact sq_pos_of_ne_zero hne
  have h2 : 0 < (1 - q ^ 2) ^ 2 := by
    have hq2 : 4 ≤ q ^ 2 := by nlinarith
    have hne : 1 - q ^ 2 ≠ 0 := by omega
    exact sq_pos_of_ne_zero hne
  exact ⟨rfl, one_mul q, h1, rfl, one_mul (q ^ 2), h2⟩

/-! ### Formal Power-Series Euler Expansions and Logarithmic Derivatives in `R⟦X⟧` -/

/-- Geometric formal power series `∑_{n ≥ 0} a ^ n X ^ n` inverting `1 - a X` in `R⟦X⟧`. -/
@[expose]
def linearEulerSeries {R : Type*} [CommRing R] (a : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ a ^ n

/-- Coefficient `n` of `linearEulerSeries a` is `a ^ n`. -/
theorem coeff_linearEulerSeries {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    PowerSeries.coeff n (linearEulerSeries a) = a ^ n :=
  PowerSeries.coeff_mk n (fun k ↦ a ^ k)

/-- Constant coefficient of `linearEulerSeries a` is `1`. -/
theorem constantCoeff_linearEulerSeries {R : Type*} [CommRing R] (a : R) :
    PowerSeries.constantCoeff (linearEulerSeries a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_linearEulerSeries, pow_zero]

/-- Exact right-inverse identity `linearEulerSeries a * (1 - C a * X) = 1` in `R⟦X⟧`. -/
theorem linearEulerSeries_mul_one_sub {R : Type*} [CommRing R] (a : R) :
    linearEulerSeries a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  rw [mul_comm]
  ext n
  cases n with
  | zero =>
    simp [linearEulerSeries]
  | succ n =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_linearEulerSeries, coeff_linearEulerSeries,
      pow_succ', sub_self]
    simp

/-- Exact left-inverse identity `(1 - C a * X) * linearEulerSeries a = 1` in `R⟦X⟧`. -/
theorem one_sub_mul_linearEulerSeries {R : Type*} [CommRing R] (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X) * linearEulerSeries a = 1 := by
  rw [mul_comm]
  exact linearEulerSeries_mul_one_sub a

/-- Degree-2 Hecke Euler formal power series `(1 - α X)⁻¹ (1 - β X)⁻¹` in `R⟦X⟧`. -/
@[expose]
noncomputable def heckeEulerSeries {R : Type*} [CommRing R] (P : HeckeSatakePair R) : R⟦X⟧ :=
  linearEulerSeries P.α * linearEulerSeries P.β

/-- Degree-4 doubling Euler formal power series
`(1 - α ψ₁ X)⁻¹ (1 - β ψ₁ X)⁻¹ (1 - α ψ₂ X)⁻¹ (1 - β ψ₂ X)⁻¹` in `R⟦X⟧`. -/
@[expose]
noncomputable def doublingEulerSeries {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) : R⟦X⟧ :=
  linearEulerSeries (P.α * ψ₁) * linearEulerSeries (P.β * ψ₁) *
    linearEulerSeries (P.α * ψ₂) * linearEulerSeries (P.β * ψ₂)

/-- Functional symmetry of `doublingEulerSeries` under `(α, β) ↦ (β, α)`. -/
theorem doublingEulerSeries_swap {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) :
    doublingEulerSeries P.swap ψ₁ ψ₂ = doublingEulerSeries P ψ₁ ψ₂ := by
  dsimp [doublingEulerSeries, HeckeSatakePair.swap]
  ring

private lemma coe_one_sub_C_mul_X {R : Type*} [CommRing R] (a : R) :
    (((1 - Polynomial.C a * Polynomial.X : R[X]) : R⟦X⟧)) =
      1 - PowerSeries.C a * PowerSeries.X := by
  simp [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]

/-- `heckeEulerSeries P` is the exact multiplicative inverse of `heckePoly P` in `R⟦X⟧`. -/
theorem heckeEulerSeries_mul_invPoly {R : Type*} [CommRing R] (P : HeckeSatakePair R) :
    heckeEulerSeries P * ((heckePoly P : R[X]) : R⟦X⟧) = 1 := by
  rw [heckePoly_factor, Polynomial.coe_mul, coe_one_sub_C_mul_X, coe_one_sub_C_mul_X]
  dsimp [heckeEulerSeries]
  calc
    linearEulerSeries P.α * linearEulerSeries P.β *
        ((1 - PowerSeries.C P.α * PowerSeries.X) * (1 - PowerSeries.C P.β * PowerSeries.X))
      = (linearEulerSeries P.α * (1 - PowerSeries.C P.α * PowerSeries.X)) *
          (linearEulerSeries P.β * (1 - PowerSeries.C P.β * PowerSeries.X)) := by ring
    _ = 1 * 1 := by rw [linearEulerSeries_mul_one_sub, linearEulerSeries_mul_one_sub]
    _ = 1 := one_mul 1

/-- `doublingEulerSeries P ψ₁ ψ₂` is the exact multiplicative inverse of `doublingInvEulerPoly` in
`R⟦X⟧`. -/
theorem doublingEulerSeries_mul_invPoly {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) :
    doublingEulerSeries P ψ₁ ψ₂ * ((doublingInvEulerPoly P ψ₁ ψ₂ : R[X]) : R⟦X⟧) = 1 := by
  rw [doublingInvEulerPoly_eq_mul_heckePoly, Polynomial.coe_mul]
  have hsplit :
      doublingEulerSeries P ψ₁ ψ₂ =
        heckeEulerSeries (P.twist ψ₁) * heckeEulerSeries (P.twist ψ₂) := by
    dsimp [doublingEulerSeries, heckeEulerSeries, HeckeSatakePair.twist]
    ring
  rw [hsplit]
  calc
    heckeEulerSeries (P.twist ψ₁) * heckeEulerSeries (P.twist ψ₂) *
        (((heckePoly (P.twist ψ₁) : R[X]) : R⟦X⟧) * ((heckePoly (P.twist ψ₂) : R[X]) : R⟦X⟧))
      = (heckeEulerSeries (P.twist ψ₁) * ((heckePoly (P.twist ψ₁) : R[X]) : R⟦X⟧)) *
          (heckeEulerSeries (P.twist ψ₂) * ((heckePoly (P.twist ψ₂) : R[X]) : R⟦X⟧)) := by ring
    _ = 1 * 1 := by rw [heckeEulerSeries_mul_invPoly, heckeEulerSeries_mul_invPoly]
    _ = 1 := one_mul 1

/-- Every twisted degree-4 doubling inverse Euler polynomial is a unit in `R⟦X⟧`. -/
theorem isUnit_doublingInvEulerSeries {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) :
    IsUnit ((doublingInvEulerPoly P ψ₁ ψ₂ : R[X]) : R⟦X⟧) := by
  refine IsUnit.of_mul_eq_one (doublingEulerSeries P ψ₁ ψ₂) ?_
  rw [mul_comm]
  exact doublingEulerSeries_mul_invPoly P ψ₁ ψ₂

/-- Formal logarithmic derivative `-H'(X) / H(X)` of the degree-4 doubling Euler factor in `R⟦X⟧`,
defined algebraically as `-derivative(doublingInvEulerPoly) * doublingEulerSeries`. -/
@[expose]
noncomputable def doublingLogDerivSeries {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) : R⟦X⟧ :=
  -PowerSeries.derivative ((doublingInvEulerPoly P ψ₁ ψ₂ : R[X]) : R⟦X⟧) *
    doublingEulerSeries P ψ₁ ψ₂

private lemma derivative_one_sub_C_mul_X {R : Type*} [CommRing R] (a : R) :
    PowerSeries.derivative (1 - PowerSeries.C a * PowerSeries.X) = -PowerSeries.C a := by
  rw [map_sub, PowerSeries.derivative_one, PowerSeries.derivative.leibniz]
  simp [PowerSeries.derivative_C, PowerSeries.derivative_X]

private lemma neg_deriv_four_factors {R : Type*} [CommRing R]
    {f₁ f₂ f₃ f₄ e₁ e₂ e₃ e₄ : R⟦X⟧}
    (h₁ : e₁ * f₁ = 1) (h₂ : e₂ * f₂ = 1) (h₃ : e₃ * f₃ = 1) (h₄ : e₄ * f₄ = 1) :
    -PowerSeries.derivative (f₁ * f₂ * f₃ * f₄) * (e₁ * e₂ * e₃ * e₄) =
      -PowerSeries.derivative f₁ * e₁ + -PowerSeries.derivative f₂ * e₂ +
        -PowerSeries.derivative f₃ * e₃ + -PowerSeries.derivative f₄ * e₄ := by
  rw [PowerSeries.derivative.leibniz, PowerSeries.derivative.leibniz (f₁ * f₂) f₃,
    PowerSeries.derivative.leibniz f₁ f₂]
  simp only [smul_eq_mul]
  calc
    -((f₁ * f₂ * f₃) * PowerSeries.derivative f₄ +
        f₄ * ((f₁ * f₂) * PowerSeries.derivative f₃ +
          f₃ * (f₁ * PowerSeries.derivative f₂ + f₂ * PowerSeries.derivative f₁))) *
        (e₁ * e₂ * e₃ * e₄)
      = -PowerSeries.derivative f₁ * e₁ * (e₂ * f₂) * (e₃ * f₃) * (e₄ * f₄) +
          -PowerSeries.derivative f₂ * e₂ * (e₁ * f₁) * (e₃ * f₃) * (e₄ * f₄) +
          -PowerSeries.derivative f₃ * e₃ * (e₁ * f₁) * (e₂ * f₂) * (e₄ * f₄) +
          -PowerSeries.derivative f₄ * e₄ * (e₁ * f₁) * (e₂ * f₂) * (e₃ * f₃) := by ring
    _ = -PowerSeries.derivative f₁ * e₁ + -PowerSeries.derivative f₂ * e₂ +
          -PowerSeries.derivative f₃ * e₃ + -PowerSeries.derivative f₄ * e₄ := by
        rw [h₁, h₂, h₃, h₄]
        ring

/-- Additive partial-fraction decomposition of `doublingLogDerivSeries` into four geometric series.
-/
theorem doublingLogDerivSeries_eq_sum_linear {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) :
    doublingLogDerivSeries P ψ₁ ψ₂ =
      PowerSeries.C (P.α * ψ₁) * linearEulerSeries (P.α * ψ₁) +
        PowerSeries.C (P.β * ψ₁) * linearEulerSeries (P.β * ψ₁) +
        PowerSeries.C (P.α * ψ₂) * linearEulerSeries (P.α * ψ₂) +
        PowerSeries.C (P.β * ψ₂) * linearEulerSeries (P.β * ψ₂) := by
  dsimp [doublingLogDerivSeries, doublingInvEulerPoly, doublingEulerSeries]
  simp only [Polynomial.coe_mul, coe_one_sub_C_mul_X]
  rw [neg_deriv_four_factors
    (linearEulerSeries_mul_one_sub (P.α * ψ₁))
    (linearEulerSeries_mul_one_sub (P.β * ψ₁))
    (linearEulerSeries_mul_one_sub (P.α * ψ₂))
    (linearEulerSeries_mul_one_sub (P.β * ψ₂))]
  simp only [derivative_one_sub_C_mul_X, neg_neg]

/-- **Logarithmic Derivative Power-Series Expansion**: the `n`-th coefficient of
`doublingLogDerivSeries P ψ₁ ψ₂` equals the factored Satake-character Newton power sum
`(α ^ (n + 1) + β ^ (n + 1)) * (ψ₁ ^ (n + 1) + ψ₂ ^ (n + 1))`. -/
theorem coeff_doublingLogDerivSeries {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) (n : ℕ) :
    PowerSeries.coeff n (doublingLogDerivSeries P ψ₁ ψ₂) =
      P.newtonPowerSum (n + 1) * (ψ₁ ^ (n + 1) + ψ₂ ^ (n + 1)) := by
  rw [doublingLogDerivSeries_eq_sum_linear]
  simp only [map_add, PowerSeries.coeff_C_mul, coeff_linearEulerSeries]
  dsimp [HeckeSatakePair.newtonPowerSum]
  ring

/-- Differential equation `L'(X) = L(X) * doublingLogDerivSeries(X)` satisfied by the degree-4
doubling Euler formal power series `L = doublingEulerSeries P ψ₁ ψ₂`. -/
theorem derivative_doublingEulerSeries {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) :
    PowerSeries.derivative (doublingEulerSeries P ψ₁ ψ₂) =
      doublingEulerSeries P ψ₁ ψ₂ * doublingLogDerivSeries P ψ₁ ψ₂ := by
  have hmul :
      doublingEulerSeries P ψ₁ ψ₂ * ((doublingInvEulerPoly P ψ₁ ψ₂ : R[X]) : R⟦X⟧) = 1 :=
    doublingEulerSeries_mul_invPoly P ψ₁ ψ₂
  have hderiv :
      PowerSeries.derivative
          (doublingEulerSeries P ψ₁ ψ₂ * ((doublingInvEulerPoly P ψ₁ ψ₂ : R[X]) : R⟦X⟧)) = 0 := by
    rw [hmul, PowerSeries.derivative_one]
  rw [PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul] at hderiv
  have hrel :
      ((doublingInvEulerPoly P ψ₁ ψ₂ : R[X]) : R⟦X⟧) *
          PowerSeries.derivative (doublingEulerSeries P ψ₁ ψ₂) =
        -(doublingEulerSeries P ψ₁ ψ₂ *
          PowerSeries.derivative ((doublingInvEulerPoly P ψ₁ ψ₂ : R[X]) : R⟦X⟧)) :=
    eq_neg_of_add_eq_zero_right hderiv
  calc
    PowerSeries.derivative (doublingEulerSeries P ψ₁ ψ₂)
      = (doublingEulerSeries P ψ₁ ψ₂ * ((doublingInvEulerPoly P ψ₁ ψ₂ : R[X]) : R⟦X⟧)) *
          PowerSeries.derivative (doublingEulerSeries P ψ₁ ψ₂) := by rw [hmul, one_mul]
    _ = doublingEulerSeries P ψ₁ ψ₂ *
          (((doublingInvEulerPoly P ψ₁ ψ₂ : R[X]) : R⟦X⟧) *
            PowerSeries.derivative (doublingEulerSeries P ψ₁ ψ₂)) := by ring
    _ = doublingEulerSeries P ψ₁ ψ₂ *
          (-(doublingEulerSeries P ψ₁ ψ₂ *
            PowerSeries.derivative ((doublingInvEulerPoly P ψ₁ ψ₂ : R[X]) : R⟦X⟧))) := by
        rw [hrel]
    _ = doublingEulerSeries P ψ₁ ψ₂ * doublingLogDerivSeries P ψ₁ ψ₂ := by
        dsimp [doublingLogDerivSeries]
        ring

/-- Functional symmetry of `doublingLogDerivSeries` under `(α, β) ↦ (β, α)`. -/
theorem doublingLogDerivSeries_swap {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ₁ ψ₂ : R) :
    doublingLogDerivSeries P.swap ψ₁ ψ₂ = doublingLogDerivSeries P ψ₁ ψ₂ := by
  dsimp [doublingLogDerivSeries]
  rw [doublingInvEulerPoly_swap_pair, doublingEulerSeries_swap]

/-- Even-degree geometric formal power series `∑_{m ≥ 0} b ^ m X ^ (2 m)` inverting `1 - b X²` in
`R⟦X⟧` at an inert quadratic prime. -/
@[expose]
def quadEulerSeries {R : Type*} [CommRing R] (b : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n % 2 = 0 then b ^ (n / 2) else 0

/-- Exact right-inverse identity `quadEulerSeries b * (1 - C b * X ^ 2) = 1` in `R⟦X⟧`. -/
theorem quadEulerSeries_mul_one_sub_sq {R : Type*} [CommRing R] (b : R) :
    quadEulerSeries b * (1 - PowerSeries.C b * PowerSeries.X ^ 2) = 1 := by
  rw [mul_comm]
  ext n
  cases n with
  | zero =>
    simp [quadEulerSeries, sq]
  | succ n =>
    cases n with
    | zero =>
      rw [sub_mul, one_mul, sq, mul_assoc, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul]
      simp [quadEulerSeries]
    | succ k =>
      rw [sub_mul, one_mul, sq, mul_assoc, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      dsimp [quadEulerSeries]
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hmod : (k + 2) % 2 = k % 2 := Nat.add_mod_right k 2
      have hdiv : (k + 2) / 2 = k / 2 + 1 :=
        Nat.add_div_right k (by omega : 0 < 2)
      rw [hmod, hdiv]
      by_cases hk : k % 2 = 0
      · simp [hk, pow_succ']
      · simp [hk]

/-- Inert quadratic base-change Euler formal power series `(1 - α² ψ X²)⁻¹ (1 - β² ψ X²)⁻¹` in
`R⟦X⟧`. -/
@[expose]
noncomputable def inertEulerSeries {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ : R) : R⟦X⟧ :=
  quadEulerSeries (P.α ^ 2 * ψ) * quadEulerSeries (P.β ^ 2 * ψ)

/-- `inertEulerSeries P ψ` is the exact multiplicative inverse of `inertInvEulerPoly P ψ` in
`R⟦X⟧`, and coincides with `doublingEulerSeries P ψ (-ψ)` when `ψ_v = ψ ^ 2`. -/
theorem inertEulerSeries_mul_invPoly_and_bridge {R : Type*} [CommRing R]
    (P : HeckeSatakePair R) (ψ : R) :
    inertEulerSeries P ψ * ((inertInvEulerPoly P ψ : R[X]) : R⟦X⟧) = 1 ∧
      inertEulerSeries P (ψ ^ 2) = doublingEulerSeries P ψ (-ψ) := by
  have hcoe : ∀ b : R,
      (((1 - Polynomial.C b * Polynomial.X ^ 2 : R[X]) : R⟦X⟧)) =
        1 - PowerSeries.C b * PowerSeries.X ^ 2 := by
    intro b
    simp [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
      Polynomial.coe_X]
  have hinv : inertEulerSeries P ψ * ((inertInvEulerPoly P ψ : R[X]) : R⟦X⟧) = 1 := by
    dsimp [inertEulerSeries, inertInvEulerPoly]
    rw [Polynomial.coe_mul, hcoe, hcoe]
    calc
      quadEulerSeries (P.α ^ 2 * ψ) * quadEulerSeries (P.β ^ 2 * ψ) *
          ((1 - PowerSeries.C (P.α ^ 2 * ψ) * PowerSeries.X ^ 2) *
            (1 - PowerSeries.C (P.β ^ 2 * ψ) * PowerSeries.X ^ 2))
        = (quadEulerSeries (P.α ^ 2 * ψ) *
            (1 - PowerSeries.C (P.α ^ 2 * ψ) * PowerSeries.X ^ 2)) *
          (quadEulerSeries (P.β ^ 2 * ψ) *
            (1 - PowerSeries.C (P.β ^ 2 * ψ) * PowerSeries.X ^ 2)) := by ring
      _ = 1 * 1 := by rw [quadEulerSeries_mul_one_sub_sq, quadEulerSeries_mul_one_sub_sq]
      _ = 1 := one_mul 1
  refine ⟨hinv, ?_⟩
  have hinv_sq :
      inertEulerSeries P (ψ ^ 2) * ((doublingInvEulerPoly P ψ (-ψ) : R[X]) : R⟦X⟧) = 1 := by
    rw [← inertInvEulerPoly_sq_eq_doubling_neg]
    dsimp [inertEulerSeries, inertInvEulerPoly]
    rw [Polynomial.coe_mul, hcoe, hcoe]
    calc
      quadEulerSeries (P.α ^ 2 * ψ ^ 2) * quadEulerSeries (P.β ^ 2 * ψ ^ 2) *
          ((1 - PowerSeries.C (P.α ^ 2 * ψ ^ 2) * PowerSeries.X ^ 2) *
            (1 - PowerSeries.C (P.β ^ 2 * ψ ^ 2) * PowerSeries.X ^ 2))
        = (quadEulerSeries (P.α ^ 2 * ψ ^ 2) *
            (1 - PowerSeries.C (P.α ^ 2 * ψ ^ 2) * PowerSeries.X ^ 2)) *
          (quadEulerSeries (P.β ^ 2 * ψ ^ 2) *
            (1 - PowerSeries.C (P.β ^ 2 * ψ ^ 2) * PowerSeries.X ^ 2)) := by ring
      _ = 1 * 1 := by rw [quadEulerSeries_mul_one_sub_sq, quadEulerSeries_mul_one_sub_sq]
      _ = 1 := one_mul 1
  calc
    inertEulerSeries P (ψ ^ 2)
      = inertEulerSeries P (ψ ^ 2) *
          (((doublingInvEulerPoly P ψ (-ψ) : R[X]) : R⟦X⟧) * doublingEulerSeries P ψ (-ψ)) := by
          rw [mul_comm _ (doublingEulerSeries P ψ (-ψ)), doublingEulerSeries_mul_invPoly, mul_one]
    _ = (inertEulerSeries P (ψ ^ 2) * ((doublingInvEulerPoly P ψ (-ψ) : R[X]) : R⟦X⟧)) *
          doublingEulerSeries P ψ (-ψ) := by ring
    _ = doublingEulerSeries P ψ (-ψ) := by rw [hinv_sq, one_mul]

/-! ### Section 2: Unramified Gindikin-Karpelevich Intertwining Ratios on `U(2, 2)` -/

/-- Rank-1 spherical Gindikin-Karpelevich root factor `(1 - q_root⁻¹ Z) / (1 - Z)` for a relative
root space over a residue field of cardinality `q_root`. -/
@[expose]
def rankOneGKFactor {K : Type*} [Field K] (q_root Z : K) : K :=
  (1 - q_root⁻¹ * Z) / (1 - Z)

/-- Unramified Gindikin-Karpelevich numerator `(1 - q⁻¹ X)(1 - q⁻² X)` on `U(2, 2)` at a split
place of residue norm `q` (`U(2, 2)(F_v) ≃ GL₄(F_v)`). -/
@[expose]
def splitGKNum {K : Type*} [Field K] (q X : K) : K :=
  (1 - q⁻¹ * X) * (1 - (q ^ 2)⁻¹ * X)

/-- Unramified Gindikin-Karpelevich denominator `(1 - X)(1 - q X)` on `U(2, 2)` at a split place
of residue norm `q`. -/
@[expose]
def splitGKDen {K : Type*} [Field K] (q X : K) : K :=
  (1 - X) * (1 - q * X)

/-- Unramified Gindikin-Karpelevich local intertwining ratio `splitGKNum q X / splitGKDen q X` on
`U(2, 2)` at a split place of residue norm `q`. -/
@[expose]
def splitGKRatio {K : Type*} [Field K] (q X : K) : K :=
  splitGKNum q X / splitGKDen q X

/-- Unramified Gindikin-Karpelevich numerator `(1 + q⁻¹ X)(1 - q⁻² X)` on `U(2, 2)` at an inert
place where `E_v / F_v` is quadratic unramified of residue norm `q²` (`η_{E/F}(ϖ_v) = -1`). -/
@[expose]
def inertGKNum {K : Type*} [Field K] (q X : K) : K :=
  (1 + q⁻¹ * X) * (1 - (q ^ 2)⁻¹ * X)

/-- Unramified Gindikin-Karpelevich denominator `(1 - q X)(1 + X)` on `U(2, 2)` at an inert place
of quadratic residue norm `q²`. -/
@[expose]
def inertGKDen {K : Type*} [Field K] (q X : K) : K :=
  (1 - q * X) * (1 + X)

/-- Unramified Gindikin-Karpelevich local intertwining ratio `inertGKNum q X / inertGKDen q X` on
`U(2, 2)` at an inert place of quadratic residue norm `q²`. -/
@[expose]
def inertGKRatio {K : Type*} [Field K] (q X : K) : K :=
  inertGKNum q X / inertGKDen q X

/-- Unified `U(2, 2)` Gindikin-Karpelevich numerator `(1 - η q⁻¹ X)(1 - q⁻² X)` parameterized by
the quadratic extension sign `η = η_{E/F}(ϖ_v) ∈ {+1, -1}`. -/
@[expose]
def unitaryGKNum {K : Type*} [Field K] (η q X : K) : K :=
  (1 - η * q⁻¹ * X) * (1 - (q ^ 2)⁻¹ * X)

/-- Unified `U(2, 2)` Gindikin-Karpelevich denominator `(1 - q X)(1 - η X)` parameterized by the
quadratic extension sign `η = η_{E/F}(ϖ_v) ∈ {+1, -1}`. -/
@[expose]
def unitaryGKDen {K : Type*} [Field K] (η q X : K) : K :=
  (1 - q * X) * (1 - η * X)

/-- Unified `U(2, 2)` Gindikin-Karpelevich local intertwining ratio
`unitaryGKNum η q X / unitaryGKDen η q X`. -/
@[expose]
def unitaryGKRatio {K : Type*} [Field K] (η q X : K) : K :=
  unitaryGKNum η q X / unitaryGKDen η q X

/-- Intermediate Siegel-to-Klingen Weyl-stage intertwining ratio
`(1 - η q⁻¹ X)(1 - q⁻² X) / ((1 - X)(1 - η X))` corresponding to the length-2 relative Weyl step
inverting `2 e₂` and `e₁ + e₂` before the final long-root reflection `s_{2 e₁}`. -/
@[expose]
def klingenStageGKRatio {K : Type*} [Field K] (η q X : K) : K :=
  unitaryGKNum η q X / ((1 - X) * (1 - η * X))

/-- Local abelian unramified Euler factor `(1 - ψ * q_pow)⁻¹`. -/
@[expose]
def localAbelianLFactor {K : Type*} [Field K] (ψ q_pow : K) : K :=
  (1 - ψ * q_pow)⁻¹

/-- Specializing `unitaryGKRatio` at `η = 1` recovers `splitGKRatio` identically. -/
theorem unitaryGKRatio_one_eq_split {K : Type*} [Field K] (q X : K) :
    unitaryGKRatio 1 q X = splitGKRatio q X := by
  dsimp [unitaryGKRatio, unitaryGKNum, unitaryGKDen, splitGKRatio, splitGKNum, splitGKDen]
  ring

/-- Specializing `unitaryGKRatio` at `η = -1` recovers `inertGKRatio` identically. -/
theorem unitaryGKRatio_neg_one_eq_inert {K : Type*} [Field K] (q X : K) :
    unitaryGKRatio (-1) q X = inertGKRatio q X := by
  dsimp [unitaryGKRatio, unitaryGKNum, unitaryGKDen, inertGKRatio, inertGKNum, inertGKDen]
  ring

/-- **Split `A₃` Root-System Derivation**: multiplying the four `GL₄(F_v)` rank-1 Gindikin-
Karpelevich factors across the Siegel unipotent radical roots `(X, q X, q⁻¹ X, X)` telescopes
directly to `splitGKRatio q X`. -/
theorem splitGKRatio_eq_gl4_product {K : Type*} [Field K] {q X : K} (hq : q ≠ 0)
    (hX : 1 - X ≠ 0) (hqiX : 1 - q⁻¹ * X ≠ 0) :
    rankOneGKFactor q X * rankOneGKFactor q (q * X) *
        rankOneGKFactor q (q⁻¹ * X) * rankOneGKFactor q X =
      splitGKRatio q X := by
  have hf2 : rankOneGKFactor q (q * X) = (1 - X) / (1 - q * X) := by
    dsimp [rankOneGKFactor]
    rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  have hf3 : rankOneGKFactor q (q⁻¹ * X) = (1 - (q ^ 2)⁻¹ * X) / (1 - q⁻¹ * X) := by
    dsimp [rankOneGKFactor]
    congr 1
    field_simp [hq]
  rw [hf2, hf3]
  dsimp [rankOneGKFactor, splitGKRatio, splitGKNum, splitGKDen]
  rw [div_mul_div_cancel₀ hX, mul_assoc, div_mul_div_cancel₀ hqiX, div_mul_div_comm,
    mul_comm (1 - q * X) (1 - X)]

/-- **Inert `C₂` Root-System Derivation (Zero Sign Fudge)**: multiplying the two `SU(1, 1)` long
root factors (`2 e₁` at `q X`, `2 e₂` at `q⁻¹ X`, residue size `q`) with the single
`Res_{E_v/F_v} SL₂` short root factor (`e₁ + e₂` at `X²`, quadratic residue size `q²`) telescopes
via `(1 - q⁻² X²) / (1 - X²) = (1 - q⁻¹ X)(1 + q⁻¹ X) / ((1 - X)(1 + X))` directly to
`inertGKRatio q X`. -/
theorem inertGKRatio_eq_c2_product {K : Type*} [Field K] {q X : K} (hq : q ≠ 0)
    (hX1 : 1 - X ≠ 0) (hqiX : 1 - q⁻¹ * X ≠ 0) :
    rankOneGKFactor q (q * X) * rankOneGKFactor q (q⁻¹ * X) *
        rankOneGKFactor (q ^ 2) (X ^ 2) =
      inertGKRatio q X := by
  have hf1 : rankOneGKFactor q (q * X) = (1 - X) / (1 - q * X) := by
    dsimp [rankOneGKFactor]
    rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  have hf2 : rankOneGKFactor q (q⁻¹ * X) = (1 - (q ^ 2)⁻¹ * X) / (1 - q⁻¹ * X) := by
    dsimp [rankOneGKFactor]
    congr 1
    field_simp [hq]
  have hf3 :
      rankOneGKFactor (q ^ 2) (X ^ 2) =
        ((1 - q⁻¹ * X) * (1 + q⁻¹ * X)) / ((1 - X) * (1 + X)) := by
    dsimp [rankOneGKFactor]
    congr 1
    · field_simp [hq]
      ring
    · ring
  rw [hf1, hf2, hf3, div_mul_div_comm, div_mul_div_comm]
  have hnum :
      (1 - X) * (1 - (q ^ 2)⁻¹ * X) * ((1 - q⁻¹ * X) * (1 + q⁻¹ * X)) =
        ((1 - X) * (1 - q⁻¹ * X)) * inertGKNum q X := by
    dsimp [inertGKNum]
    ring
  have hden :
      (1 - q * X) * (1 - q⁻¹ * X) * ((1 - X) * (1 + X)) =
        ((1 - X) * (1 - q⁻¹ * X)) * inertGKDen q X := by
    dsimp [inertGKDen]
    ring
  rw [hnum, hden, inertGKRatio, mul_div_mul_left _ _ (mul_ne_zero hX1 hqiX)]

/-- **Siegel-to-Klingen Stage Factorization**: the full `U(2, 2)` Gindikin-Karpelevich ratio
factors as the Siegel-to-Klingen stage ratio `klingenStageGKRatio η q X` times the rank-1 long-root
factor `rankOneGKFactor q (q * X) = (1 - X) / (1 - q X)`. -/
theorem unitaryGKRatio_eq_klingenStage_mul_longRoot {K : Type*} [Field K]
    {η q X : K} (hq : q ≠ 0) (hX : 1 - X ≠ 0) :
    unitaryGKRatio η q X = klingenStageGKRatio η q X * rankOneGKFactor q (q * X) := by
  dsimp [unitaryGKRatio, klingenStageGKRatio, rankOneGKFactor, unitaryGKDen]
  have hnum : 1 - q⁻¹ * (q * X) = 1 - X := by
    rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  rw [hnum, div_mul_div_comm]
  by_cases hηX : 1 - η * X = 0
  · simp [hηX]
  · by_cases hqX : 1 - q * X = 0
    · simp [hqX]
    · field_simp [hX, hηX, hqX]

/-- **Shimura / Skinner-Urban `L`-Value Normalization Identity**: at `X = ψ * q ^ (-s)` (`s : ℤ`),
`unitaryGKRatio η q X` equals the exact ratio of shifted local abelian `L`-factors
`(L_v(s - 1, ψ) L_v(s, η ψ)) / (L_v(s + 1, η ψ) L_v(s + 2, ψ))`. -/
theorem unitaryGKRatio_eq_lFactor_ratio {K : Type*} [Field K]
    {η q ψ : K} (s : ℤ) (hq : q ≠ 0)
    (hsm1 : 1 - ψ * q ^ (-(s - 1)) ≠ 0) (hs : 1 - η * ψ * q ^ (-s) ≠ 0)
    (hsp1 : 1 - η * ψ * q ^ (-(s + 1)) ≠ 0) (hsp2 : 1 - ψ * q ^ (-(s + 2)) ≠ 0) :
    unitaryGKRatio η q (ψ * q ^ (-s)) =
      (localAbelianLFactor ψ (q ^ (-(s - 1))) * localAbelianLFactor (η * ψ) (q ^ (-s))) /
        (localAbelianLFactor (η * ψ) (q ^ (-(s + 1))) *
          localAbelianLFactor ψ (q ^ (-(s + 2)))) := by
  have h1 : q * (ψ * q ^ (-s)) = ψ * q ^ (-(s - 1)) := by
    have hz : -(s - 1) = 1 + (-s) := by omega
    rw [hz, zpow_add₀ hq, zpow_one]
    ring
  have h2 : η * (ψ * q ^ (-s)) = η * ψ * q ^ (-s) := by ring
  have h3 : η * q⁻¹ * (ψ * q ^ (-s)) = η * ψ * q ^ (-(s + 1)) := by
    have hz : -(s + 1) = -1 + (-s) := by omega
    rw [hz, zpow_add₀ hq, zpow_neg_one]
    ring
  have h4 : (q ^ 2)⁻¹ * (ψ * q ^ (-s)) = ψ * q ^ (-(s + 2)) := by
    have hz : -(s + 2) = -2 + (-s) := by omega
    have hq2 : q ^ (-2 : ℤ) = (q ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
    rw [hz, zpow_add₀ hq, hq2]
    ring
  dsimp [unitaryGKRatio, unitaryGKNum, unitaryGKDen, localAbelianLFactor]
  rw [h1, h2, h3, h4]
  field_simp [hsm1, hs, hsp1, hsp2]

/-- **Sharpness at `s = 1`**: at `X = q⁻¹`, the factor `1 - q * X` vanishes, so both `splitGKDen`
and `inertGKDen` vanish identically for every nonzero `q`. -/
theorem gkDen_inv_eq_zero {K : Type*} [Field K] {q : K} (hq : q ≠ 0) :
    splitGKDen q q⁻¹ = 0 ∧ inertGKDen q q⁻¹ = 0 := by
  dsimp [splitGKDen, inertGKDen]
  rw [mul_inv_cancel₀ hq, sub_self, mul_zero, zero_mul]
  exact ⟨rfl, rfl⟩

private lemma mul_lt_one_of_pos_lt_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b : K} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : b < 1) :
    a * b < 1 := by
  calc
    a * b < a * 1 := mul_lt_mul_of_pos_left hb1 ha0
    _ = a := mul_one a
    _ < 1 := ha1

private lemma inv_pow_lt_one_of_two_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : K} (hq : 2 ≤ q) {m : ℕ} (hm : 1 ≤ m) :
    (q ^ m)⁻¹ < 1 := by
  have hq1 : (1 : K) < q := lt_of_lt_of_le one_lt_two hq
  have hqm1 : (1 : K) < q ^ m := one_lt_pow₀ hq1 (by omega)
  exact inv_lt_one_of_one_lt₀ hqm1

private lemma q_mul_inv_pow_lt_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : K} (hq : 2 ≤ q) {s : ℕ} (hs : 2 ≤ s) :
    q * (q ^ s)⁻¹ < 1 := by
  have hq0 : (0 : K) < q := lt_of_lt_of_le zero_lt_two hq
  have hsub : s = (s - 1) + 1 := by omega
  rw [hsub, pow_succ, mul_inv, ← mul_assoc, mul_comm q (q ^ (s - 1))⁻¹,
    mul_assoc, mul_inv_cancel₀ (ne_of_gt hq0), mul_one]
  exact inv_pow_lt_one_of_two_le hq (by omega)

/-- Strict positivity of `splitGKNum`, `splitGKDen`, and `splitGKRatio` (and non-vanishing of
`splitGKDen`) over any ordered field `K` for `2 ≤ q` and critical exponent `2 ≤ s` (`X = q ^ (-s)`).
-/
theorem splitGKRatio_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q : K} (hq : 2 ≤ q) {s : ℕ} (hs : 2 ≤ s) :
    0 < splitGKNum q ((q ^ s)⁻¹) ∧
      0 < splitGKDen q ((q ^ s)⁻¹) ∧
      splitGKDen q ((q ^ s)⁻¹) ≠ 0 ∧
      0 < splitGKRatio q ((q ^ s)⁻¹) := by
  have hq0 : (0 : K) < q := lt_of_lt_of_le zero_lt_two hq
  have hq1 : (1 : K) < q := lt_of_lt_of_le one_lt_two hq
  have hX_lt1 : (q ^ s)⁻¹ < 1 := inv_pow_lt_one_of_two_le hq (by omega)
  have hqX_lt1 : q * (q ^ s)⁻¹ < 1 := q_mul_inv_pow_lt_one hq hs
  have hqi_lt1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hq2i_lt1 : (q ^ 2)⁻¹ < 1 := inv_pow_lt_one_of_two_le hq (by omega)
  have hn1 : 0 < 1 - q⁻¹ * (q ^ s)⁻¹ := by
    have hlt : q⁻¹ * (q ^ s)⁻¹ < 1 :=
      mul_lt_one_of_pos_lt_one (inv_pos.mpr hq0) hqi_lt1 hX_lt1
    linarith
  have hn2 : 0 < 1 - (q ^ 2)⁻¹ * (q ^ s)⁻¹ := by
    have hlt : (q ^ 2)⁻¹ * (q ^ s)⁻¹ < 1 :=
      mul_lt_one_of_pos_lt_one (inv_pos.mpr (pow_pos hq0 2)) hq2i_lt1 hX_lt1
    linarith
  have hnum : 0 < splitGKNum q ((q ^ s)⁻¹) := mul_pos hn1 hn2
  have hden : 0 < splitGKDen q ((q ^ s)⁻¹) := mul_pos (by linarith) (by linarith)
  exact ⟨hnum, hden, ne_of_gt hden, div_pos hnum hden⟩

/-- Strict positivity of `inertGKNum`, `inertGKDen`, and `inertGKRatio` (and non-vanishing of
`inertGKDen`) over any ordered field `K` for `2 ≤ q` and critical exponent `2 ≤ s` (`X = q ^ (-s)`).
-/
theorem inertGKRatio_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q : K} (hq : 2 ≤ q) {s : ℕ} (hs : 2 ≤ s) :
    0 < inertGKNum q ((q ^ s)⁻¹) ∧
      0 < inertGKDen q ((q ^ s)⁻¹) ∧
      inertGKDen q ((q ^ s)⁻¹) ≠ 0 ∧
      0 < inertGKRatio q ((q ^ s)⁻¹) := by
  have hq0 : (0 : K) < q := lt_of_lt_of_le zero_lt_two hq
  have hX_pos : 0 < (q ^ s)⁻¹ := inv_pos.mpr (pow_pos hq0 s)
  have hX_lt1 : (q ^ s)⁻¹ < 1 := inv_pow_lt_one_of_two_le hq (by omega)
  have hqX_lt1 : q * (q ^ s)⁻¹ < 1 := q_mul_inv_pow_lt_one hq hs
  have hq2i_lt1 : (q ^ 2)⁻¹ < 1 := inv_pow_lt_one_of_two_le hq (by omega)
  have hn1 : 0 < 1 + q⁻¹ * (q ^ s)⁻¹ := by
    have hpos : 0 < q⁻¹ * (q ^ s)⁻¹ := mul_pos (inv_pos.mpr hq0) hX_pos
    linarith
  have hn2 : 0 < 1 - (q ^ 2)⁻¹ * (q ^ s)⁻¹ := by
    have hlt : (q ^ 2)⁻¹ * (q ^ s)⁻¹ < 1 :=
      mul_lt_one_of_pos_lt_one (inv_pos.mpr (pow_pos hq0 2)) hq2i_lt1 hX_lt1
    linarith
  have hnum : 0 < inertGKNum q ((q ^ s)⁻¹) := mul_pos hn1 hn2
  have hden : 0 < inertGKDen q ((q ^ s)⁻¹) := mul_pos (by linarith) (by linarith)
  exact ⟨hnum, hden, ne_of_gt hden, div_pos hnum hden⟩

/-- Strict lower bound `1 < splitGKRatio q ((q ^ s)⁻¹)` and `1 < inertGKRatio q ((q ^ s)⁻¹)` for
`2 ≤ q` and `2 ≤ s`. -/
theorem one_lt_gkRatios {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q : K} (hq : 2 ≤ q) {s : ℕ} (hs : 2 ≤ s) :
    1 < splitGKRatio q ((q ^ s)⁻¹) ∧ 1 < inertGKRatio q ((q ^ s)⁻¹) := by
  have hq0 : (0 : K) < q := lt_of_lt_of_le zero_lt_two hq
  have hq1 : (1 : K) < q := lt_of_lt_of_le one_lt_two hq
  have hX_pos : 0 < (q ^ s)⁻¹ := inv_pos.mpr (pow_pos hq0 s)
  have hX_lt1 : (q ^ s)⁻¹ < 1 := inv_pow_lt_one_of_two_le hq (by omega)
  have hqX_lt1 : q * (q ^ s)⁻¹ < 1 := q_mul_inv_pow_lt_one hq hs
  have hqi_lt1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hq2i_lt1 : (q ^ 2)⁻¹ < 1 := inv_pow_lt_one_of_two_le hq (by omega)
  have hs_den : 0 < splitGKDen q ((q ^ s)⁻¹) := (splitGKRatio_pos hq hs).2.1
  have hi_den : 0 < inertGKDen q ((q ^ s)⁻¹) := (inertGKRatio_pos hq hs).2.1
  constructor
  · rw [splitGKRatio, one_lt_div hs_den]
    have hf1 : 1 - (q ^ s)⁻¹ < 1 - q⁻¹ * (q ^ s)⁻¹ := by
      have hm : q⁻¹ * (q ^ s)⁻¹ < 1 * (q ^ s)⁻¹ := mul_lt_mul_of_pos_right hqi_lt1 hX_pos
      linarith
    have hf2 : 1 - q * (q ^ s)⁻¹ < 1 - (q ^ 2)⁻¹ * (q ^ s)⁻¹ := by
      have hm : (q ^ 2)⁻¹ * (q ^ s)⁻¹ < q * (q ^ s)⁻¹ :=
        mul_lt_mul_of_pos_right (lt_trans hq2i_lt1 hq1) hX_pos
      linarith
    exact mul_lt_mul'' hf1 hf2 (by linarith) (by linarith)
  · rw [inertGKRatio, one_lt_div hi_den]
    have hdiff :
        inertGKNum q ((q ^ s)⁻¹) - inertGKDen q ((q ^ s)⁻¹) =
          (q ^ s)⁻¹ * ((q - 1 + q⁻¹ - (q ^ 2)⁻¹) + (q - q⁻¹ * (q ^ 2)⁻¹) * (q ^ s)⁻¹) := by
      dsimp [inertGKNum, inertGKDen]
      field_simp [ne_of_gt hq0]
      ring
    have hqi0 : 0 < q⁻¹ := inv_pos.mpr hq0
    have h1 : 0 < q - 1 + q⁻¹ - (q ^ 2)⁻¹ := by linarith
    have h2 : 0 < q - q⁻¹ * (q ^ 2)⁻¹ := by
      have hp : q⁻¹ * (q ^ 2)⁻¹ < 1 :=
        mul_lt_one_of_pos_lt_one hqi0 hqi_lt1 hq2i_lt1
      linarith
    have hpos : 0 < inertGKNum q ((q ^ s)⁻¹) - inertGKDen q ((q ^ s)⁻¹) := by
      rw [hdiff]
      exact mul_pos hX_pos (add_pos h1 (mul_pos h2 hX_pos))
    linarith

/-- Positivity and non-vanishing specialized to `ℝ` for natural prime powers `2 ≤ q` and `2 ≤ s`. -/
theorem gkRatios_pos_real {q s : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ s) :
    0 < splitGKRatio (q : ℝ) (((q : ℝ) ^ s)⁻¹) ∧
      0 < inertGKRatio (q : ℝ) (((q : ℝ) ^ s)⁻¹) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  exact ⟨(splitGKRatio_pos hqR hs).2.2.2, (inertGKRatio_pos hqR hs).2.2.2⟩

/-- Positivity and non-vanishing specialized to `ℚ` for natural prime powers `2 ≤ q` and `2 ≤ s`. -/
theorem gkRatios_pos_rat {q s : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ s) :
    0 < splitGKRatio (q : ℚ) (((q : ℚ) ^ s)⁻¹) ∧
      0 < inertGKRatio (q : ℚ) (((q : ℚ) ^ s)⁻¹) := by
  have hqQ : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  exact ⟨(splitGKRatio_pos hqQ hs).2.2.2, (inertGKRatio_pos hqQ hs).2.2.2⟩

/-- Exact rational evaluations of `splitGKRatio` and `inertGKRatio` at `q = 2` for weights
`w = 2, 3`. -/
theorem gkRatios_eval_q2 :
    splitGKRatio (2 : ℚ) (((2 : ℚ) ^ 2)⁻¹) = 35 / 16 ∧
      inertGKRatio (2 : ℚ) (((2 : ℚ) ^ 2)⁻¹) = 27 / 16 ∧
      splitGKRatio (2 : ℚ) (((2 : ℚ) ^ 3)⁻¹) = 155 / 112 ∧
      inertGKRatio (2 : ℚ) (((2 : ℚ) ^ 3)⁻¹) = 527 / 432 := by
  dsimp [splitGKRatio, splitGKNum, splitGKDen, inertGKRatio, inertGKNum, inertGKDen]
  norm_num

/-- Exact rational evaluations of `splitGKRatio` and `inertGKRatio` at `q = 3` for weights
`w = 2, 3`. -/
theorem gkRatios_eval_q3 :
    splitGKRatio (3 : ℚ) (((3 : ℚ) ^ 2)⁻¹) = 130 / 81 ∧
      inertGKRatio (3 : ℚ) (((3 : ℚ) ^ 2)⁻¹) = 112 / 81 ∧
      splitGKRatio (3 : ℚ) (((3 : ℚ) ^ 3)⁻¹) = 1210 / 1053 ∧
      inertGKRatio (3 : ℚ) (((3 : ℚ) ^ 3)⁻¹) = 4961 / 4536 := by
  dsimp [splitGKRatio, splitGKNum, splitGKDen, inertGKRatio, inertGKNum, inertGKDen]
  norm_num

/-- Exact rational evaluations of `splitGKRatio` and `inertGKRatio` at `q = 5` for weights
`w = 2, 3`. -/
theorem gkRatios_eval_q5 :
    splitGKRatio (5 : ℚ) (((5 : ℚ) ^ 2)⁻¹) = 806 / 625 ∧
      inertGKRatio (5 : ℚ) (((5 : ℚ) ^ 2)⁻¹) = 756 / 625 ∧
      splitGKRatio (5 : ℚ) (((5 : ℚ) ^ 3)⁻¹) = 20306 / 19375 ∧
      inertGKRatio (5 : ℚ) (((5 : ℚ) ^ 3)⁻¹) = 244453 / 236250 := by
  dsimp [splitGKRatio, splitGKNum, splitGKDen, inertGKRatio, inertGKNum, inertGKDen]
  norm_num

end PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.Doubling
