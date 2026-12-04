/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.KudlaRapoportDegree

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Hermitian Representation Density Polynomials, Functional Equations, and Vanishing Orders

This module develops the algebraic and analytic theory of local Hermitian representation density
polynomials `α_p(L, T; X)` at split and inert primes, their functional equations under
`X ↦ q^(-n) X^(-1)` (and the normalized involution `X ↦ X^(-1)`), their vanishing orders and
first/second derivatives at the symmetry center, and their exact comparison with Kudla–Rapoport
intersection multiplicities (Kitaoka 1983, Kudla 1997, Kudla–Rapoport 2011, Li–Zhang 2022,
BHKRY 2020), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Scaled palindromic / anti-palindromic functional equations (`SatisfiesScaledFE`,
   `scaledDensityPoly`)**:
   Formulates the exact functional equation `(α x)^d P(α^(-2) x^(-1)) = ε P(x)` (`α > 0`,
   `ε ∈ {1, -1}`), specializing at `α = 1` to `x^d P(x^(-1)) = ε P(x)` and at `α = q^(n / 2)`
   (`scaledDensityPoly q n P`) to the weight-`n` involution `X ↦ q^(-n) X^(-1)`. Proves
   multiplicative closure, scaling transport, forced central vanishing `P(α^(-1)) = 0` when
   `ε = -1`, exact coherent logarithmic-derivative identity `2 α^(-1) P'(α^(-1)) = d P(α^(-1))`
   when `ε = 1`, exact order-`1` vanishing `P.rootMultiplicity α^(-1) = 1` when `ε = -1` and
   `P'(α^(-1)) ≠ 0`, and the second-derivative identity `α^(-1) P''(α^(-1)) = (d - 1) P'(α^(-1))`.
2. **Rank-`1` and rank-`2` split and inert local Hermitian density polynomials
   (`normRank1DensityPoly`, `rawRank1DensityPoly`, `splitRank2DensityPoly`,
   `inertRank2DensityPoly`)**:
   Constructs the normalized and raw Kitaoka / Kudla–Rapoport local representation density
   polynomials for unimodular Hermitian lattices at split (`ε = 1`) and inert (`ε = -1`) primes.
   Proves exact functional equations under both `X ↦ X^(-1)` and `X ↦ q^(-n) X^(-1)`, strict
   positivity and exact first derivatives at `X = 1` in the split and inert-even regimes, forced
   simple-zero vanishing (`rootMultiplicity 1 = 1`) and exact negative derivative
   `-P'(1) = ∑_{i=0}^a ((a + b - 2i + 1) / 2) q^i` in the inert-odd regime, and exact matching
   with `BhkryGreenHeight.krInertMult p k` at `(a, b) = (k, k + 1)` and `localSplitDensityPoly`.
3. **Analytic `s`-variable local Whittaker densities (`analyticLocalDensity`)**:
   Evaluates any density polynomial `P` along `X = q^(-s)` (`q > 0`), proving the analytic
   functional equation `W_p(-s) = ε q^(d s) W_p(s)`, exact central `s`-derivative
   `W'_p(0) = -log q · P'(1)`, and exact agreement with `deriv (localSiegelDensityFn p k) 0` at
   `(a, b) = (k, k + 1)`.

## Main definitions

* `SatisfiesScaledFE`: functional-equation predicate `(α x)^d P(α^(-2) x^(-1)) = ε P(x)`.
* `scaledDensityPoly`: `q`-shifted polynomial `P(q^(n / 2) X)` transforming under
  `X ↦ q^(-n) X^(-1)`.
* `normRank1DensityPoly`, `rawRank1DensityPoly`: normalized and raw rank-`1` local Hermitian
  representation density polynomials `α_p(L_n, t; X)`.
* `splitRank2DensityPoly`, `inertRank2DensityPoly`: normalized rank-`2` Kudla–Rapoport Hermitian
  representation density polynomials for `T = diag(p^a, p^b)` (`a ≤ b`).
* `analyticLocalDensity`: analytic local Whittaker density `s ↦ P.eval (q^(-s))`.

## Main results

* `satisfiesScaledFE_mul`, `satisfiesScaledFE_comp_scale`, `satisfiesScaledFE_scaledDensityPoly`,
  `eval_center_eq_zero_of_sign_neg`, `eval_deriv_center_of_sign_pos`,
  `rootMultiplicity_center_eq_one_of_deriv_ne_zero`, `eval_second_deriv_center_of_sign_neg`.
* `satisfiesScaledFE_normRank1DensityPoly`, `eval_one_rawRank1DensityPoly`,
  `satisfiesScaledFE_splitRank2DensityPoly`, `satisfiesScaledFE_inertRank2DensityPoly`,
  `eval_one_splitRank2DensityPoly`, `eval_one_deriv_splitRank2DensityPoly`,
  `eval_one_inertRank2DensityPoly_even`, `eval_one_inertRank2DensityPoly_odd`,
  `eval_one_deriv_inertRank2DensityPoly_odd`, `rootMultiplicity_one_inertRank2DensityPoly_odd`,
  `eval_one_deriv_inertRank2DensityPoly_succ`.
* `analyticLocalDensity_neg_eq`, `hasDerivAt_analyticLocalDensity_zero`,
  `deriv_analyticLocalDensity_zero`, `deriv_analyticLocalDensity_inertRank2_succ`.

## References

* Y. Kitaoka, *A note on local densities of quadratic forms*, Nagoya Math. J. **92** (1983),
  145–152.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* C. Li and W. Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer. Math.
  Soc. **35** (2022), no. 3, 705–797.

## Tags

local density, representation density polynomial, Whittaker function, functional equation,
Kudla-Rapoport, vanishing order, central derivative, unitary Shimura variety
-/

public noncomputable section

open Finset Polynomial
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.LocalWhittakerDensity

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

private lemma localSplitDensityPoly_eq_sum (a : ℕ) :
    localSplitDensityPoly a = ∑ j ∈ Finset.range (a + 1), Polynomial.X ^ j :=
  rfl

/-! ### 1. Scaled Functional Equations, Vanishing Order, and Central Derivatives -/

section FunctionalEquation

/-- Functional-equation predicate for a real polynomial `P : Polynomial ℝ` of symmetry degree
`d : ℕ`, scale `α > 0`, and sign `ε : ℤ`: for every nonzero `x : ℝ`,
`(α * x)^d * P(α^(-2) * x^(-1)) = ε * P(x)`.
At `α = 1` this is `x^d P(x^(-1)) = ε P(x)`; at `α = q^(n / 2)` this is the involution
`x ↦ q^(-n) x^(-1)` with symmetry center `x = q^(-n / 2)`. -/
@[expose]
def SatisfiesScaledFE (P : Polynomial ℝ) (d : ℕ) (α : ℝ) (ε : ℤ) : Prop :=
  ∀ x : ℝ, x ≠ 0 → (α * x) ^ d * P.eval (α ^ (-2 : ℤ) * x⁻¹) = (ε : ℝ) * P.eval x

/-- Characterization of `SatisfiesScaledFE`. -/
theorem satisfiesScaledFE_iff (P : Polynomial ℝ) (d : ℕ) (α : ℝ) (ε : ℤ) :
    SatisfiesScaledFE P d α ε ↔
      ∀ x : ℝ, x ≠ 0 → (α * x) ^ d * P.eval (α ^ (-2 : ℤ) * x⁻¹) = (ε : ℝ) * P.eval x :=
  Iff.rfl

/-- Constant polynomial `1` satisfies the degree-`0`, sign-`+1` functional equation for any `α`. -/
theorem satisfiesScaledFE_one (α : ℝ) : SatisfiesScaledFE (1 : Polynomial ℝ) 0 α 1 := by
  intro x _
  simp

/-- Multiplicative closure of `SatisfiesScaledFE`: degrees add and signs multiply. -/
theorem satisfiesScaledFE_mul {P Q : Polynomial ℝ} {d₁ d₂ : ℕ} {α : ℝ} {ε₁ ε₂ : ℤ}
    (hP : SatisfiesScaledFE P d₁ α ε₁) (hQ : SatisfiesScaledFE Q d₂ α ε₂) :
    SatisfiesScaledFE (P * Q) (d₁ + d₂) α (ε₁ * ε₂) := by
  intro x hx
  simp only [Polynomial.eval_mul, pow_add, Int.cast_mul]
  calc (α * x) ^ d₁ * (α * x) ^ d₂ *
        (P.eval (α ^ (-2 : ℤ) * x⁻¹) * Q.eval (α ^ (-2 : ℤ) * x⁻¹))
      = ((α * x) ^ d₁ * P.eval (α ^ (-2 : ℤ) * x⁻¹)) *
          ((α * x) ^ d₂ * Q.eval (α ^ (-2 : ℤ) * x⁻¹)) := by ring
    _ = ((ε₁ : ℝ) * P.eval x) * ((ε₂ : ℝ) * Q.eval x) := by rw [hP x hx, hQ x hx]
    _ = (ε₁ : ℝ) * (ε₂ : ℝ) * (P.eval x * Q.eval x) := by ring

/-- Scaling transport: composing a `1`-normalized polynomial `P` with `C α * X` (`α ≠ 0`)
transports `SatisfiesScaledFE P d 1 ε` to `SatisfiesScaledFE (P.comp (C α * X)) d α ε`. -/
theorem satisfiesScaledFE_comp_scale {P : Polynomial ℝ} {d : ℕ} {α : ℝ} (hα : α ≠ 0) {ε : ℤ}
    (hP : SatisfiesScaledFE P d 1 ε) :
    SatisfiesScaledFE (P.comp (Polynomial.C α * Polynomial.X)) d α ε := by
  intro x hx
  have hαx : α * x ≠ 0 := mul_ne_zero hα hx
  have hspec := hP (α * x) hαx
  simp only [one_mul, one_zpow] at hspec
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have harg : α * (α ^ (-2 : ℤ) * x⁻¹) = (α * x)⁻¹ := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq, mul_inv, mul_inv]
    field_simp [hα, hx]
  rw [harg]
  exact hspec

/-- Weight-`n` `q`-shifted representation density polynomial `P(q^(n / 2) X)`, whose functional
equation is governed by the exact involution `X ↦ q^(-n) X^(-1)`. -/
@[expose]
def scaledDensityPoly (q : ℝ) (n : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P.comp (Polynomial.C (q ^ ((n : ℝ) / 2)) * Polynomial.X)

/-- Evaluation formula for `scaledDensityPoly q n P`. -/
@[simp]
theorem eval_scaledDensityPoly (q : ℝ) (n : ℕ) (P : Polynomial ℝ) (x : ℝ) :
    (scaledDensityPoly q n P).eval x = P.eval (q ^ ((n : ℝ) / 2) * x) := by
  simp [scaledDensityPoly]

/-- At the symmetry center `x = q^(-(n / 2))`, `scaledDensityPoly q n P` evaluates to `P.eval 1`.
-/
theorem eval_center_scaledDensityPoly {q : ℝ} (hq : 0 < q) (n : ℕ) (P : Polynomial ℝ) :
    (scaledDensityPoly q n P).eval (q ^ (-((n : ℝ) / 2))) = P.eval 1 := by
  rw [eval_scaledDensityPoly, ← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero]

/-- **Exact `X ↦ q^(-n) X^(-1)` Functional Equation for `scaledDensityPoly q n P`**:
whenever `P` satisfies the normalized functional equation `SatisfiesScaledFE P d 1 ε` and `q > 0`,
`scaledDensityPoly q n P` satisfies
`(q^(n / 2) * x)^d * (scaledDensityPoly q n P).eval (q^(-(n : ℤ)) * x⁻¹) = ε * (...)`. -/
theorem satisfiesScaledFE_scaledDensityPoly {q : ℝ} (hq : 0 < q) (n : ℕ) {P : Polynomial ℝ}
    {d : ℕ} {ε : ℤ} (hP : SatisfiesScaledFE P d 1 ε) :
    SatisfiesScaledFE (scaledDensityPoly q n P) d (q ^ ((n : ℝ) / 2)) ε ∧
      ∀ x : ℝ, x ≠ 0 →
        (q ^ ((n : ℝ) / 2) * x) ^ d *
            (scaledDensityPoly q n P).eval ((q ^ (-(n : ℤ))) * x⁻¹) =
          (ε : ℝ) * (scaledDensityPoly q n P).eval x := by
  have hα_pos : 0 < q ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hq _
  have hfe : SatisfiesScaledFE (scaledDensityPoly q n P) d (q ^ ((n : ℝ) / 2)) ε :=
    satisfiesScaledFE_comp_scale hα_pos.ne' hP
  refine ⟨hfe, fun x hx ↦ ?_⟩
  have hsq : (q ^ ((n : ℝ) / 2)) ^ (-2 : ℤ) = q ^ (-(n : ℤ)) := by
    rw [← Real.rpow_intCast (q ^ ((n : ℝ) / 2)), ← Real.rpow_mul hq.le,
      ← Real.rpow_intCast q]
    congr 1
    push_cast
    ring
  simpa only [hsq] using hfe x hx

/-- **Forced Central Vanishing (`ε = -1`)**: if `P` satisfies `SatisfiesScaledFE P d α (-1)` with
`α ≠ 0`, then `P` vanishes at the symmetry center `α⁻¹`, so `(X - C α⁻¹) ∣ P`. -/
theorem eval_center_eq_zero_of_sign_neg {P : Polynomial ℝ} {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    (hP : SatisfiesScaledFE P d α (-1)) :
    P.eval α⁻¹ = 0 ∧ (Polynomial.X - Polynomial.C α⁻¹) ∣ P := by
  have hinv_ne : α⁻¹ ≠ 0 := inv_ne_zero hα
  have hspec := hP α⁻¹ hinv_ne
  have hmul : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
  have harg : α ^ (-2 : ℤ) * (α⁻¹)⁻¹ = α⁻¹ := by
    rw [inv_inv, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq, mul_inv]
    field_simp [hα]
  rw [hmul, one_pow, one_mul, harg, Int.cast_neg, Int.cast_one, neg_one_mul] at hspec
  have hzero : P.eval α⁻¹ = 0 := by linarith
  exact ⟨hzero, Polynomial.dvd_iff_isRoot.mpr hzero⟩

/-- Fundamental first-derivative identity for any polynomial satisfying `SatisfiesScaledFE`:
at the symmetry center `α⁻¹` (`α ≠ 0`), `(1 + ε) * α⁻¹ * P'(α⁻¹) = d * P(α⁻¹)`. -/
theorem eval_deriv_center_identity {P : Polynomial ℝ} {d : ℕ} {α : ℝ} (hα : α ≠ 0) {ε : ℤ}
    (hP : SatisfiesScaledFE P d α ε) :
    (1 + (ε : ℝ)) * α⁻¹ * P.derivative.eval α⁻¹ = (d : ℝ) * P.eval α⁻¹ := by
  have hinv_ne : α⁻¹ ≠ 0 := inv_ne_zero hα
  let lhs : ℝ → ℝ := fun x ↦ (α * x) ^ d * P.eval (α ^ (-2 : ℤ) * x⁻¹)
  let rhs : ℝ → ℝ := fun x ↦ (ε : ℝ) * P.eval x
  have harg_val : α ^ (-2 : ℤ) * (α⁻¹)⁻¹ = α⁻¹ := by
    rw [inv_inv, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq, mul_inv]
    field_simp [hα]
  have harg_deriv :
      HasDerivAt (fun x : ℝ ↦ α ^ (-2 : ℤ) * x⁻¹) (-(1 : ℝ)) α⁻¹ := by
    have hinv_d : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(α⁻¹ ^ 2)⁻¹) α⁻¹ := hasDerivAt_inv hinv_ne
    convert hinv_d.const_mul (α ^ (-2 : ℤ)) using 1
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, inv_pow, inv_inv]
    field_simp [hα]
  have hP_comp :
      HasDerivAt (fun x : ℝ ↦ P.eval (α ^ (-2 : ℤ) * x⁻¹))
        (P.derivative.eval α⁻¹ * -(1 : ℝ)) α⁻¹ := by
    have hPeval : HasDerivAt (fun y : ℝ ↦ P.eval y) (P.derivative.eval α⁻¹)
        (α ^ (-2 : ℤ) * (α⁻¹)⁻¹) := by
      rw [harg_val]
      exact P.hasDerivAt α⁻¹
    exact hPeval.comp α⁻¹ harg_deriv
  have hpow_d : HasDerivAt (fun x : ℝ ↦ (α * x) ^ d) ((d : ℝ) * α) α⁻¹ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ α * x) α α⁻¹ := by
      simpa using (hasDerivAt_id α⁻¹).const_mul α
    convert hlin.pow d using 1
    rw [mul_inv_cancel₀ hα, one_pow, mul_one]
  have hlhs_d :
      HasDerivAt lhs
        (((d : ℝ) * α) * P.eval α⁻¹ + (1 : ℝ) * (P.derivative.eval α⁻¹ * -(1 : ℝ))) α⁻¹ := by
    have hm := hpow_d.mul hP_comp
    rw [mul_inv_cancel₀ hα, one_pow, harg_val] at hm
    exact hm
  have hrhs_d : HasDerivAt rhs ((ε : ℝ) * P.derivative.eval α⁻¹) α⁻¹ :=
    (P.hasDerivAt α⁻¹).const_mul (ε : ℝ)
  have hev : lhs =ᶠ[nhds α⁻¹] rhs := by
    have hne_mem : {x : ℝ | x ≠ 0} ∈ nhds α⁻¹ := isOpen_ne.mem_nhds hinv_ne
    filter_upwards [hne_mem] with x hx
    exact hP x hx
  have hderiv_eq :
      ((d : ℝ) * α) * P.eval α⁻¹ + (1 : ℝ) * (P.derivative.eval α⁻¹ * -(1 : ℝ)) =
        (ε : ℝ) * P.derivative.eval α⁻¹ :=
    (hlhs_d.congr_of_eventuallyEq hev.symm).unique hrhs_d
  have hscaled := congrArg (fun t : ℝ ↦ α⁻¹ * t) hderiv_eq
  have hα_cancel : α⁻¹ * ((d : ℝ) * α * P.eval α⁻¹) = (d : ℝ) * P.eval α⁻¹ := by
    field_simp [hα]
  linarith [hscaled, hα_cancel]

/-- **Coherent (`ε = +1`) Exact Central First-Derivative Formula**:
whenever `SatisfiesScaledFE P d α 1` (`α ≠ 0`),
`2 * α⁻¹ * P'(α⁻¹) = d * P(α⁻¹)`. -/
theorem eval_deriv_center_of_sign_pos {P : Polynomial ℝ} {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    (hP : SatisfiesScaledFE P d α 1) :
    2 * α⁻¹ * P.derivative.eval α⁻¹ = (d : ℝ) * P.eval α⁻¹ := by
  have h := eval_deriv_center_identity hα hP
  norm_num at h
  linarith

/-- **Exact Order-`1` Vanishing Criterion (`ε = -1`)**:
if `SatisfiesScaledFE P d α (-1)` (`α ≠ 0`) and `P'(α⁻¹) ≠ 0`, then `P` has a simple root at
`α⁻¹`, i.e., `P.rootMultiplicity α⁻¹ = 1`. -/
theorem rootMultiplicity_center_eq_one_of_deriv_ne_zero {P : Polynomial ℝ} {d : ℕ} {α : ℝ}
    (hα : α ≠ 0) (hP : SatisfiesScaledFE P d α (-1))
    (hderiv : P.derivative.eval α⁻¹ ≠ 0) :
    P.rootMultiplicity α⁻¹ = 1 := by
  have hroot : P.IsRoot α⁻¹ := (eval_center_eq_zero_of_sign_neg hα hP).1
  have hPne : P ≠ 0 := by
    rintro rfl
    simp at hderiv
  have hge : 1 ≤ P.rootMultiplicity α⁻¹ :=
    (Polynomial.rootMultiplicity_pos hPne).mpr hroot
  have hle : P.rootMultiplicity α⁻¹ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hdvd2 : (Polynomial.X - Polynomial.C α⁻¹) ^ 2 ∣ P :=
      (Polynomial.le_rootMultiplicity_iff hPne).mp hgt
    rcases hdvd2 with ⟨Q, rfl⟩
    have hderiv_zero :
        ((Polynomial.X - Polynomial.C α⁻¹) ^ 2 * Q).derivative.eval α⁻¹ = 0 := by
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
    exact hderiv hderiv_zero
  omega

/-- **Exact Second-Derivative Identity for `ε = -1`**:
whenever `SatisfiesScaledFE P d α (-1)` (`α ≠ 0`),
`α⁻¹ * P''(α⁻¹) = (d - 1) * P'(α⁻¹)`. -/
theorem eval_second_deriv_center_of_sign_neg {P : Polynomial ℝ} {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    (hP : SatisfiesScaledFE P d α (-1)) :
    α⁻¹ * P.derivative.derivative.eval α⁻¹ = ((d : ℝ) - 1) * P.derivative.eval α⁻¹ := by
  have hinv_ne : α⁻¹ ≠ 0 := inv_ne_zero hα
  have hroot : P.eval α⁻¹ = 0 := (eval_center_eq_zero_of_sign_neg hα hP).1
  let lhs1 : ℝ → ℝ := fun x ↦
    (d : ℝ) * α * (α * x) ^ (d - 1) * P.eval (α ^ (-2 : ℤ) * x⁻¹) -
      (α * x) ^ d * α ^ (-2 : ℤ) * x⁻¹ ^ 2 * P.derivative.eval (α ^ (-2 : ℤ) * x⁻¹)
  let rhs1 : ℝ → ℝ := fun x ↦ -(P.derivative.eval x)
  have heq_deriv : ∀ x : ℝ, x ≠ 0 → lhs1 x = rhs1 x := by
    intro x hx
    have harg_d : HasDerivAt (fun y : ℝ ↦ α ^ (-2 : ℤ) * y⁻¹)
        (-(α ^ (-2 : ℤ) * x⁻¹ ^ 2)) x := by
      convert (hasDerivAt_inv hx).const_mul (α ^ (-2 : ℤ)) using 1
      ring
    have hPc : HasDerivAt (fun y : ℝ ↦ P.eval (α ^ (-2 : ℤ) * y⁻¹))
        (P.derivative.eval (α ^ (-2 : ℤ) * x⁻¹) * -(α ^ (-2 : ℤ) * x⁻¹ ^ 2)) x := by
      have hPe := P.hasDerivAt (α ^ (-2 : ℤ) * x⁻¹)
      exact hPe.comp x harg_d
    have hpow_d : HasDerivAt (fun y : ℝ ↦ (α * y) ^ d)
        ((d : ℝ) * (α * x) ^ (d - 1) * α) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ α * y) α x := by
        simpa using (hasDerivAt_id x).const_mul α
      exact hlin.pow d
    have hl : HasDerivAt (fun y : ℝ ↦ (α * y) ^ d * P.eval (α ^ (-2 : ℤ) * y⁻¹)) (lhs1 x) x := by
      convert hpow_d.mul hPc using 1
      dsimp only [lhs1]
      ring
    have hr : HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) * P.eval y) (rhs1 x) x := by
      convert (P.hasDerivAt x).const_mul (-1 : ℝ) using 1
      dsimp only [rhs1]
      ring
    have hev : (fun y : ℝ ↦ (α * y) ^ d * P.eval (α ^ (-2 : ℤ) * y⁻¹)) =ᶠ[nhds x]
        (fun y : ℝ ↦ (-1 : ℝ) * P.eval y) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      simpa using hP y hy
    exact (hl.congr_of_eventuallyEq hev.symm).unique hr
  have harg_val : α ^ (-2 : ℤ) * (α⁻¹)⁻¹ = α⁻¹ := by
    rw [inv_inv, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq, mul_inv]
    field_simp [hα]
  have harg_d0 : HasDerivAt (fun y : ℝ ↦ α ^ (-2 : ℤ) * y⁻¹) (-(1 : ℝ)) α⁻¹ := by
    convert (hasDerivAt_inv hinv_ne).const_mul (α ^ (-2 : ℤ)) using 1
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, inv_pow, inv_inv]
    field_simp [hα]
  have hP_comp0 :
      HasDerivAt (fun y : ℝ ↦ P.eval (α ^ (-2 : ℤ) * y⁻¹)) (-(P.derivative.eval α⁻¹)) α⁻¹ := by
    have hPe : HasDerivAt (fun z : ℝ ↦ P.eval z) (P.derivative.eval α⁻¹)
        (α ^ (-2 : ℤ) * (α⁻¹)⁻¹) := by
      rw [harg_val]
      exact P.hasDerivAt α⁻¹
    have hc := hPe.comp α⁻¹ harg_d0
    change HasDerivAt ((fun z : ℝ ↦ P.eval z) ∘ fun y : ℝ ↦ α ^ (-2 : ℤ) * y⁻¹) _ α⁻¹
    convert hc using 1
    ring
  have hP'_comp0 :
      HasDerivAt (fun y : ℝ ↦ P.derivative.eval (α ^ (-2 : ℤ) * y⁻¹))
        (-(P.derivative.derivative.eval α⁻¹)) α⁻¹ := by
    have hPe : HasDerivAt (fun z : ℝ ↦ P.derivative.eval z) (P.derivative.derivative.eval α⁻¹)
        (α ^ (-2 : ℤ) * (α⁻¹)⁻¹) := by
      rw [harg_val]
      exact P.derivative.hasDerivAt α⁻¹
    have hc := hPe.comp α⁻¹ harg_d0
    change HasDerivAt ((fun z : ℝ ↦ P.derivative.eval z) ∘ fun y : ℝ ↦ α ^ (-2 : ℤ) * y⁻¹) _ α⁻¹
    convert hc using 1
    ring
  have hterm1 :
      HasDerivAt (fun y : ℝ ↦ (d : ℝ) * α * (α * y) ^ (d - 1) * P.eval (α ^ (-2 : ℤ) * y⁻¹))
        (-((d : ℝ) * α * P.derivative.eval α⁻¹)) α⁻¹ := by
    have hfac : HasDerivAt (fun y : ℝ ↦ (d : ℝ) * α * (α * y) ^ (d - 1))
        ((d : ℝ) * α * (((d - 1 : ℕ) : ℝ) * (α * α⁻¹) ^ (d - 1 - 1) * α)) α⁻¹ := by
      have hlin : HasDerivAt (fun y : ℝ ↦ α * y) α α⁻¹ := by
        simpa using (hasDerivAt_id α⁻¹).const_mul α
      exact (hlin.pow (d - 1)).const_mul ((d : ℝ) * α)
    convert hfac.mul hP_comp0 using 1
    rw [mul_inv_cancel₀ hα, one_pow, mul_one, harg_val, hroot, mul_zero, zero_add]
    ring
  have hfac2 :
      HasDerivAt (fun y : ℝ ↦ (α * y) ^ d * α ^ (-2 : ℤ) * y⁻¹ ^ 2)
        (((d : ℝ) - 2) * α) α⁻¹ := by
    have hpow : HasDerivAt (fun y : ℝ ↦ (α * y) ^ d) ((d : ℝ) * α) α⁻¹ := by
      have hlin : HasDerivAt (fun y : ℝ ↦ α * y) α α⁻¹ := by
        simpa using (hasDerivAt_id α⁻¹).const_mul α
      convert hlin.pow d using 1
      rw [mul_inv_cancel₀ hα, one_pow, mul_one]
    have hinv2 : HasDerivAt (fun y : ℝ ↦ y⁻¹ ^ 2) (-(2 * α ^ 3)) α⁻¹ := by
      convert (hasDerivAt_inv hinv_ne).pow 2 using 1
      field_simp [hα]
      ring
    have hm := (hpow.mul_const (α ^ (-2 : ℤ))).mul hinv2
    convert hm using 1
    rw [mul_inv_cancel₀ hα, one_pow, one_mul, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl,
      zpow_natCast]
    field_simp [hα]
    ring
  have hterm2 :
      HasDerivAt (fun y : ℝ ↦
          (α * y) ^ d * α ^ (-2 : ℤ) * y⁻¹ ^ 2 * P.derivative.eval (α ^ (-2 : ℤ) * y⁻¹))
        ((((d : ℝ) - 2) * α) * P.derivative.eval α⁻¹ - P.derivative.derivative.eval α⁻¹) α⁻¹ := by
    convert hfac2.mul hP'_comp0 using 1
    have hval2 : (α * α⁻¹) ^ d * α ^ (-2 : ℤ) * (α⁻¹)⁻¹ ^ 2 = 1 := by
      rw [mul_inv_cancel₀ hα, one_pow, one_mul, inv_inv, zpow_neg,
        show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
      field_simp [hα]
    rw [harg_val, hval2]
    ring
  have hlhs1_d :
      HasDerivAt lhs1
        (-((d : ℝ) * α * P.derivative.eval α⁻¹) -
          ((((d : ℝ) - 2) * α) * P.derivative.eval α⁻¹ - P.derivative.derivative.eval α⁻¹))
        α⁻¹ :=
    hterm1.sub hterm2
  have hrhs1_d : HasDerivAt rhs1 (-(P.derivative.derivative.eval α⁻¹)) α⁻¹ :=
    (P.derivative.hasDerivAt α⁻¹).neg
  have hev1 : lhs1 =ᶠ[nhds α⁻¹] rhs1 := by
    filter_upwards [isOpen_ne.mem_nhds hinv_ne] with x hx
    exact heq_deriv x hx
  have huniq := (hlhs1_d.congr_of_eventuallyEq hev1.symm).unique hrhs1_d
  have h2 : P.derivative.derivative.eval α⁻¹ = ((d : ℝ) - 1) * α * P.derivative.eval α⁻¹ := by
    linarith
  calc α⁻¹ * P.derivative.derivative.eval α⁻¹
      = α⁻¹ * (((d : ℝ) - 1) * α * P.derivative.eval α⁻¹) := by rw [h2]
    _ = ((d : ℝ) - 1) * P.derivative.eval α⁻¹ := by field_simp [hα]

end FunctionalEquation

/-! ### 2. Local Rank-`1` and Rank-`2` Hermitian Representation Density Polynomials -/

section LocalDensityPolynomials

/-- Normalized rank-`1` local Hermitian representation density polynomial
`∑_{j=0}^a (ε X)^j` (`ε = 1` at split primes, `ε = -1` at inert primes). -/
@[expose]
def normRank1DensityPoly (ε : ℤ) (a : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (a + 1), (Polynomial.C (ε : ℝ) * Polynomial.X) ^ j

/-- Evaluation formula for `normRank1DensityPoly`. -/
@[simp]
theorem eval_normRank1DensityPoly (ε : ℤ) (a : ℕ) (x : ℝ) :
    (normRank1DensityPoly ε a).eval x = ∑ j ∈ Finset.range (a + 1), ((ε : ℝ) * x) ^ j := by
  rw [normRank1DensityPoly, eval_finset_sum_poly]
  simp

/-- At `ε = 1`, `normRank1DensityPoly 1 a` agrees with `BhkryGreenHeight.localSplitDensityPoly a`.
-/
theorem normRank1DensityPoly_one_eq_localSplitDensityPoly (a : ℕ) :
    normRank1DensityPoly 1 a = localSplitDensityPoly a := by
  rw [normRank1DensityPoly, localSplitDensityPoly_eq_sum]
  simp

/-- Exact functional equation of `normRank1DensityPoly ε a` for `ε ∈ {1, -1}`:
`x^a * P(x⁻¹) = ε^a * P(x)`. -/
theorem satisfiesScaledFE_normRank1DensityPoly {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (a : ℕ) :
    SatisfiesScaledFE (normRank1DensityPoly ε a) a 1 (ε ^ a) := by
  intro x hx
  simp only [one_mul, one_zpow, eval_normRank1DensityPoly, Int.cast_pow]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j ↦ (ε : ℝ) ^ a * ((ε : ℝ) * x) ^ j) (a + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : a + 1 - 1 - j = a - j := by omega
  rw [hsub, mul_pow, mul_pow, inv_pow]
  have hε2 : (ε : ℝ) ^ 2 = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hε_eq : (ε : ℝ) ^ a * (ε : ℝ) ^ (a - j) = (ε : ℝ) ^ j := by
    rw [← pow_add]
    have hexp : a + (a - j) = 2 * (a - j) + j := by omega
    rw [hexp, pow_add, pow_mul, hε2, one_pow, one_mul]
  have hx_eq : x ^ a * (x ^ j)⁻¹ = x ^ (a - j) := by
    have hexp : a = (a - j) + j := by omega
    conv_lhs => rw [hexp, pow_add]
    field_simp [pow_ne_zero j hx]
  calc x ^ a * ((ε : ℝ) ^ j * (x ^ j)⁻¹)
      = (ε : ℝ) ^ j * (x ^ a * (x ^ j)⁻¹) := by ring
    _ = (ε : ℝ) ^ a * (ε : ℝ) ^ (a - j) * x ^ (a - j) := by rw [hε_eq, hx_eq]
    _ = (ε : ℝ) ^ a * ((ε : ℝ) ^ (a - j) * x ^ (a - j)) := by ring

/-- Raw Kitaoka / Kudla–Rapoport rank-`1` local representation density polynomial
`α_p(L_n, t; X) = (1 - (ε q)^(-n) X) * ∑_{j=0}^a (ε^n q^(1 - n) X)^j` for a unimodular Hermitian
lattice `L_n` of rank `n` representing a scalar `t` of valuation `a` (`ε = 1` split, `ε = -1`
inert). -/
@[expose]
def rawRank1DensityPoly (ε : ℤ) (q : ℝ) (n a : ℕ) : Polynomial ℝ :=
  (1 - Polynomial.C (((ε : ℝ) * q)⁻¹ ^ n) * Polynomial.X) *
    ∑ j ∈ Finset.range (a + 1),
      (Polynomial.C ((ε : ℝ) ^ n * q ^ (1 - (n : ℤ))) * Polynomial.X) ^ j

/-- Evaluation formula for `rawRank1DensityPoly`. -/
@[simp]
theorem eval_rawRank1DensityPoly (ε : ℤ) (q : ℝ) (n a : ℕ) (x : ℝ) :
    (rawRank1DensityPoly ε q n a).eval x =
      (1 - ((ε : ℝ) * q)⁻¹ ^ n * x) *
        ∑ j ∈ Finset.range (a + 1), (((ε : ℝ) ^ n * q ^ (1 - (n : ℤ))) * x) ^ j := by
  rw [rawRank1DensityPoly, Polynomial.eval_mul, eval_finset_sum_poly]
  simp

/-- Evaluation of `rawRank1DensityPoly` at `X = 1` recovers the classical Kitaoka / Kudla–Rapoport
representation density `(1 - (ε q)^(-n)) * ∑_{j=0}^a (ε^n q^(1 - n))^j`. -/
theorem eval_one_rawRank1DensityPoly (ε : ℤ) (q : ℝ) (n a : ℕ) :
    (rawRank1DensityPoly ε q n a).eval 1 =
      (1 - ((ε : ℝ) * q)⁻¹ ^ n) *
        ∑ j ∈ Finset.range (a + 1), ((ε : ℝ) ^ n * q ^ (1 - (n : ℤ))) ^ j := by
  simp

/-- At rank `n = 1` and `ε = -1` (inert prime), `rawRank1DensityPoly (-1) q 1 a` vanishes at
`X = 1` iff `a` is odd, and equals `1 + q⁻¹` when `a` is even. -/
theorem eval_one_rawRank1DensityPoly_inert_rank1 (q : ℝ) (a : ℕ) :
    (rawRank1DensityPoly (-1) q 1 a).eval 1 =
      if Even a then 1 + q⁻¹ else 0 := by
  rw [eval_one_rawRank1DensityPoly]
  have hsum : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j = if Even k then 1 else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · obtain ⟨t, rfl⟩ := hk
        have hev0 : Even (t + t) := ⟨t, rfl⟩
        have hnot : ¬Even (t + t + 1) := by
          rintro ⟨u, hu⟩
          omega
        have hpow : (-1 : ℝ) ^ (t + t + 1) = -1 := by
          rw [← two_mul, pow_succ, pow_mul]
          norm_num
        simp [hev0, hnot, hpow]
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
        obtain ⟨t, rfl⟩ := hodd
        have hev : Even (2 * t + 1 + 1) := ⟨t + 1, by omega⟩
        have hpow : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by
          rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]
          norm_num
        simp [hk, hev, hpow]
  have hbase : ((-1 : ℤ) : ℝ) ^ (1 : ℕ) * q ^ (1 - ((1 : ℕ) : ℤ)) = -1 := by norm_num
  have hfac : (1 - (((-1 : ℤ) : ℝ) * q)⁻¹ ^ (1 : ℕ)) = 1 + q⁻¹ := by
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul, inv_neg, pow_one, sub_neg_eq_add]
  rw [hfac, hbase, hsum a]
  split_ifs <;> ring

/-- **Normalized Rank-`2` Split Local Hermitian Density Polynomial**
`W_p^split(a, b; X) = ∑_{i=0}^a (q X)^i ∑_{j=0}^{a + b - 2i} X^j` for a diagonal `2 × 2` Hermitian
matrix `T = diag(p^a, p^b)` (`a ≤ b`) at a split prime. -/
@[expose]
def splitRank2DensityPoly (q : ℝ) (a b : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (a + 1),
    (Polynomial.C q * Polynomial.X) ^ i *
      ∑ j ∈ Finset.range (a + b - 2 * i + 1), Polynomial.X ^ j

/-- **Normalized Rank-`2` Inert Local Hermitian Density Polynomial** (Kudla–Rapoport 2011)
`W_p^inert(a, b; X) = ∑_{i=0}^a (q X)^i ∑_{j=0}^{a + b - 2i} (-X)^j` for a diagonal `2 × 2`
Hermitian matrix `T = diag(p^a, p^b)` (`a ≤ b`) at an inert prime. -/
@[expose]
def inertRank2DensityPoly (q : ℝ) (a b : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (a + 1),
    (Polynomial.C q * Polynomial.X) ^ i *
      ∑ j ∈ Finset.range (a + b - 2 * i + 1), (-Polynomial.X) ^ j

/-- Evaluation formula for `splitRank2DensityPoly`. -/
@[simp]
theorem eval_splitRank2DensityPoly (q : ℝ) (a b : ℕ) (x : ℝ) :
    (splitRank2DensityPoly q a b).eval x =
      ∑ i ∈ Finset.range (a + 1),
        (q * x) ^ i * ∑ j ∈ Finset.range (a + b - 2 * i + 1), x ^ j := by
  rw [splitRank2DensityPoly, eval_finset_sum_poly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, eval_finset_sum_poly]
  simp

/-- Evaluation formula for `inertRank2DensityPoly`. -/
@[simp]
theorem eval_inertRank2DensityPoly (q : ℝ) (a b : ℕ) (x : ℝ) :
    (inertRank2DensityPoly q a b).eval x =
      ∑ i ∈ Finset.range (a + 1),
        (q * x) ^ i * ∑ j ∈ Finset.range (a + b - 2 * i + 1), (-x) ^ j := by
  rw [inertRank2DensityPoly, eval_finset_sum_poly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, eval_finset_sum_poly]
  simp

/-- At `a = 0`, `splitRank2DensityPoly q 0 b` reduces to `localSplitDensityPoly b`. -/
@[simp]
theorem splitRank2DensityPoly_zero_left (q : ℝ) (b : ℕ) :
    splitRank2DensityPoly q 0 b = localSplitDensityPoly b := by
  rw [splitRank2DensityPoly, localSplitDensityPoly_eq_sum]
  simp

/-- At `a = 0`, `inertRank2DensityPoly q 0 b` reduces to `normRank1DensityPoly (-1) b`. -/
@[simp]
theorem inertRank2DensityPoly_zero_left (q : ℝ) (b : ℕ) :
    inertRank2DensityPoly q 0 b = normRank1DensityPoly (-1) b := by
  ext n
  simp [inertRank2DensityPoly, normRank1DensityPoly]

/-- **Split Rank-`2` Functional Equation (`ε = +1`)**: for `a ≤ b`,
`x^(a + b) * W_p^split(a, b; x⁻¹) = W_p^split(a, b; x)`. -/
theorem satisfiesScaledFE_splitRank2DensityPoly (q : ℝ) {a b : ℕ} (hab : a ≤ b) :
    SatisfiesScaledFE (splitRank2DensityPoly q a b) (a + b) 1 1 := by
  intro x hx
  simp only [one_mul, one_zpow, Int.cast_one, eval_splitRank2DensityPoly]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h2i : 2 * i ≤ a + b := by omega
  have hinner := satisfiesScaledFE_normRank1DensityPoly (ε := 1) (Or.inl rfl) (a + b - 2 * i) x hx
  simp only [one_mul, one_zpow, one_pow, Int.cast_one, eval_normRank1DensityPoly] at hinner
  have hpow_x : x ^ (a + b) = x ^ i * x ^ i * x ^ (a + b - 2 * i) := by
    rw [← pow_add, ← pow_add, show i + i + (a + b - 2 * i) = a + b by omega]
  calc x ^ (a + b) * ((q * x⁻¹) ^ i * ∑ j ∈ Finset.range (a + b - 2 * i + 1), (x⁻¹) ^ j)
      = (q * x) ^ i * (x ^ (a + b - 2 * i) * ∑ j ∈ Finset.range (a + b - 2 * i + 1), (x⁻¹) ^ j)
          := by
        rw [hpow_x, mul_pow, mul_pow, inv_pow]
        field_simp [pow_ne_zero i hx]
    _ = (q * x) ^ i * ∑ j ∈ Finset.range (a + b - 2 * i + 1), x ^ j := by
        rw [hinner]

/-- **Inert Rank-`2` Functional Equation (`ε = (-1)^(a + b)`)**: for `a ≤ b`,
`x^(a + b) * W_p^inert(a, b; x⁻¹) = (-1)^(a + b) * W_p^inert(a, b; x)`. -/
theorem satisfiesScaledFE_inertRank2DensityPoly (q : ℝ) {a b : ℕ} (hab : a ≤ b) :
    SatisfiesScaledFE (inertRank2DensityPoly q a b) (a + b) 1 ((-1 : ℤ) ^ (a + b)) := by
  intro x hx
  simp only [one_mul, one_zpow, Int.cast_pow, Int.cast_neg, Int.cast_one,
    eval_inertRank2DensityPoly]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h2i : 2 * i ≤ a + b := by omega
  have hinner :=
    satisfiesScaledFE_normRank1DensityPoly (ε := -1) (Or.inr rfl) (a + b - 2 * i) x hx
  simp only [one_mul, one_zpow, Int.cast_pow, Int.cast_neg, Int.cast_one, neg_one_mul,
    eval_normRank1DensityPoly] at hinner
  have hsign : (-1 : ℝ) ^ (a + b - 2 * i) = (-1 : ℝ) ^ (a + b) := by
    have hsplit : a + b = (a + b - 2 * i) + 2 * i := by omega
    conv_rhs => rw [hsplit, pow_add, pow_mul]
    norm_num
  have hpow_x : x ^ (a + b) = x ^ i * x ^ i * x ^ (a + b - 2 * i) := by
    rw [← pow_add, ← pow_add, show i + i + (a + b - 2 * i) = a + b by omega]
  calc x ^ (a + b) * ((q * x⁻¹) ^ i * ∑ j ∈ Finset.range (a + b - 2 * i + 1), (-x⁻¹) ^ j)
      = (q * x) ^ i *
          (x ^ (a + b - 2 * i) * ∑ j ∈ Finset.range (a + b - 2 * i + 1), (-x⁻¹) ^ j) := by
        rw [hpow_x, mul_pow, mul_pow, inv_pow]
        field_simp [pow_ne_zero i hx]
    _ = (q * x) ^ i * ((-1 : ℝ) ^ (a + b - 2 * i) *
          ∑ j ∈ Finset.range (a + b - 2 * i + 1), (-x) ^ j) := by
        rw [hinner]
    _ = (-1 : ℝ) ^ (a + b) *
          ((q * x) ^ i * ∑ j ∈ Finset.range (a + b - 2 * i + 1), (-x) ^ j) := by
        rw [hsign]
        ring

/-- **Split Rank-`2` Central Value at `X = 1`**:
`W_p^split(a, b; 1) = ∑_{i=0}^a (a + b - 2i + 1) q^i`, strictly positive whenever `q ≥ 0`. -/
theorem eval_one_splitRank2DensityPoly (q : ℝ) (a b : ℕ) :
    (splitRank2DensityPoly q a b).eval 1 =
      ∑ i ∈ Finset.range (a + 1), ((a + b - 2 * i + 1 : ℕ) : ℝ) * q ^ i := by
  rw [eval_splitRank2DensityPoly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Strict positivity of `W_p^split(a, b; 1)` for all `q ≥ 0` and `a, b : ℕ`. -/
theorem eval_one_splitRank2DensityPoly_pos {q : ℝ} (hq : 0 ≤ q) (a b : ℕ) :
    0 < (splitRank2DensityPoly q a b).eval 1 := by
  rw [eval_one_splitRank2DensityPoly, Finset.sum_range_succ']
  have h0 : (0 : ℝ) < ((a + b - 2 * 0 + 1 : ℕ) : ℝ) * q ^ 0 := by
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, mul_one]
    positivity
  have hrest : 0 ≤ ∑ i ∈ Finset.range a, ((a + b - 2 * (i + 1) + 1 : ℕ) : ℝ) * q ^ (i + 1) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  linarith

/-- **Split Rank-`2` Exact First Derivative at `X = 1`**:
for `a ≤ b`, `(W_p^split)'(a, b; 1) = ((a + b) / 2) * W_p^split(a, b; 1)`. -/
theorem eval_one_deriv_splitRank2DensityPoly (q : ℝ) {a b : ℕ} (hab : a ≤ b) :
    (splitRank2DensityPoly q a b).derivative.eval 1 =
      ((a + b : ℕ) : ℝ) / 2 * (splitRank2DensityPoly q a b).eval 1 := by
  have h :=
    eval_deriv_center_of_sign_pos one_ne_zero (satisfiesScaledFE_splitRank2DensityPoly q hab)
  simp only [inv_one, mul_one] at h
  linarith

private lemma sum_neg_one_pow_even (t : ℕ) :
    ∑ j ∈ Finset.range (2 * t + 1), (-1 : ℝ) ^ j = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : (-1 : ℝ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hev : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]; norm_num
    rw [hodd, hev]
    ring

private lemma sum_neg_one_pow_odd (t : ℕ) :
    ∑ j ∈ Finset.range (2 * t + 1 + 1), (-1 : ℝ) ^ j = 0 := by
  rw [Finset.sum_range_succ, sum_neg_one_pow_even]
  have hodd : (-1 : ℝ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hodd]
  ring

private lemma sum_mul_neg_one_pow_odd (t : ℕ) :
    ∑ j ∈ Finset.range (2 * t + 1 + 1), (j : ℝ) * (-1 : ℝ) ^ j = -((t + 1 : ℕ) : ℝ) := by
  induction t with
  | zero => simp [Finset.sum_range_succ]
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hev : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * t + 1 + 1 + 1) = -1 := by
      rw [show 2 * t + 1 + 1 + 1 = 2 * (t + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hev, hodd]
    push_cast
    ring

/-- **Inert Rank-`2` Even Central Value at `X = 1`**:
when `a ≤ b` and `Even (a + b)`, `W_p^inert(a, b; 1) = ∑_{i=0}^a q^i`. -/
theorem eval_one_inertRank2DensityPoly_even (q : ℝ) {a b : ℕ} (hab : a ≤ b) (hev : Even (a + b)) :
    (inertRank2DensityPoly q a b).eval 1 = ∑ i ∈ Finset.range (a + 1), q ^ i := by
  obtain ⟨t, ht⟩ := hev
  rw [eval_inertRank2DensityPoly]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : a + b - 2 * i = 2 * (t - i) := by omega
  rw [mul_one, hsub, sum_neg_one_pow_even, mul_one]

/-- **Inert Rank-`2` Even First Derivative at `X = 1`**:
when `a ≤ b` and `Even (a + b)`, `(W_p^inert)'(a, b; 1) = ((a + b) / 2) * ∑_{i=0}^a q^i`. -/
theorem eval_one_deriv_inertRank2DensityPoly_even (q : ℝ) {a b : ℕ} (hab : a ≤ b)
    (hev : Even (a + b)) :
    (inertRank2DensityPoly q a b).derivative.eval 1 =
      ((a + b : ℕ) : ℝ) / 2 * ∑ i ∈ Finset.range (a + 1), q ^ i := by
  have hfe := satisfiesScaledFE_inertRank2DensityPoly q hab
  have hsign : (-1 : ℤ) ^ (a + b) = 1 := by
    obtain ⟨t, ht⟩ := hev
    rw [ht, ← two_mul, pow_mul]
    norm_num
  rw [hsign] at hfe
  have h := eval_deriv_center_of_sign_pos one_ne_zero hfe
  simp only [inv_one, mul_one] at h
  rw [eval_one_inertRank2DensityPoly_even q hab hev] at h
  linarith

/-- **Inert Rank-`2` Odd Forced Vanishing at `X = 1`**:
whenever `a ≤ b` and `Odd (a + b)`, `W_p^inert(a, b; 1) = 0`. -/
theorem eval_one_inertRank2DensityPoly_odd (q : ℝ) {a b : ℕ} (hab : a ≤ b) (hodd : Odd (a + b)) :
    (inertRank2DensityPoly q a b).eval 1 = 0 := by
  have hfe := satisfiesScaledFE_inertRank2DensityPoly q hab
  have hsign : (-1 : ℤ) ^ (a + b) = -1 := by
    obtain ⟨t, ht⟩ := hodd
    rw [ht, pow_succ, pow_mul]
    norm_num
  rw [hsign] at hfe
  simpa using (eval_center_eq_zero_of_sign_neg one_ne_zero hfe).1

/-- **Inert Rank-`2` Odd Exact First Derivative at `X = 1` (Kudla–Rapoport / Gross–Keating)**:
whenever `a ≤ b` and `Odd (a + b)`,
`(W_p^inert)'(a, b; 1) = -∑_{i=0}^a ((a + b - 2i + 1) / 2) * q^i`. -/
theorem eval_one_deriv_inertRank2DensityPoly_odd (q : ℝ) {a b : ℕ} (hab : a ≤ b)
    (hodd : Odd (a + b)) :
    (inertRank2DensityPoly q a b).derivative.eval 1 =
      -∑ i ∈ Finset.range (a + 1), (((a + b - 2 * i + 1 : ℕ) : ℝ) / 2) * q ^ i := by
  obtain ⟨t, ht⟩ := hodd
  unfold inertRank2DensityPoly
  rw [map_sum, eval_finset_sum_poly, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : a + b - 2 * i = 2 * (t - i) + 1 := by omega
  have hhalf : (((a + b - 2 * i + 1 : ℕ) : ℝ) / 2) = (((t - i) + 1 : ℕ) : ℝ) := by
    rw [hsub]
    push_cast
    ring
  rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
  have hinner_val :
      (∑ j ∈ Finset.range (a + b - 2 * i + 1), (-Polynomial.X : Polynomial ℝ) ^ j).eval 1 = 0 := by
    rw [eval_finset_sum_poly]
    simp only [Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, hsub]
    exact sum_neg_one_pow_odd (t - i)
  have hinner_deriv :
      (∑ j ∈ Finset.range (a + b - 2 * i + 1),
          (-Polynomial.X : Polynomial ℝ) ^ j).derivative.eval 1 =
        -(((t - i) + 1 : ℕ) : ℝ) := by
    rw [map_sum, eval_finset_sum_poly]
    have hterm : ∀ j ∈ Finset.range (a + b - 2 * i + 1),
        ((-Polynomial.X : Polynomial ℝ) ^ j).derivative.eval 1 = (j : ℝ) * (-1 : ℝ) ^ j :=
      fun j _ ↦ by
        cases j with
        | zero => simp
        | succ j =>
          rw [Polynomial.derivative_pow, Polynomial.derivative_neg, Polynomial.derivative_X]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one, Nat.add_sub_cancel]
          rw [pow_succ (-1 : ℝ) j]
          ring
    rw [Finset.sum_congr rfl hterm, hsub]
    exact sum_mul_neg_one_pow_odd (t - i)
  rw [hinner_val, mul_zero, zero_add, hinner_deriv, hhalf]
  simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_one]
  ring

/-- **Exact Simple-Root Vanishing Order (`ord_{X=1} = 1`)** for `inertRank2DensityPoly` when
`a ≤ b`, `Odd (a + b)`, and `q ≥ 0`. -/
theorem rootMultiplicity_one_inertRank2DensityPoly_odd {q : ℝ} (hq : 0 ≤ q) {a b : ℕ}
    (hab : a ≤ b) (hodd : Odd (a + b)) :
    (inertRank2DensityPoly q a b).rootMultiplicity 1 = 1 := by
  have hfe := satisfiesScaledFE_inertRank2DensityPoly q hab
  have hsign : (-1 : ℤ) ^ (a + b) = -1 := by
    obtain ⟨t, ht⟩ := hodd
    rw [ht, pow_succ, pow_mul]
    norm_num
  rw [hsign] at hfe
  have hderiv_neg : (inertRank2DensityPoly q a b).derivative.eval 1 < 0 := by
    rw [eval_one_deriv_inertRank2DensityPoly_odd q hab hodd, neg_lt_zero, Finset.sum_range_succ']
    have h0 : (0 : ℝ) < (((a + b - 2 * 0 + 1 : ℕ) : ℝ) / 2) * q ^ 0 := by
      simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, mul_one]
      positivity
    have hrest :
        0 ≤ ∑ i ∈ Finset.range a,
          (((a + b - 2 * (i + 1) + 1 : ℕ) : ℝ) / 2) * q ^ (i + 1) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    linarith
  simpa using rootMultiplicity_center_eq_one_of_deriv_ne_zero one_ne_zero hfe
    (by simpa using hderiv_neg.ne)

/-- **Exact Kudla–Rapoport Multiplicity Matching**: at `(a, b) = (k, k + 1)`, the negative first
derivative of `inertRank2DensityPoly (p : ℝ) k (k + 1)` at `X = 1` equals
`BhkryGreenHeight.krInertMult p k`. -/
theorem eval_one_deriv_inertRank2DensityPoly_succ (p k : ℕ) :
    -(inertRank2DensityPoly (p : ℝ) k (k + 1)).derivative.eval 1 = (krInertMult p k : ℝ) := by
  rw [eval_one_deriv_inertRank2DensityPoly_odd (p : ℝ) (Nat.le_succ k) ⟨k, by omega⟩, neg_neg]
  change ∑ i ∈ Finset.range (k + 1), (((k + (k + 1) - 2 * i + 1 : ℕ) : ℝ) / 2) * (p : ℝ) ^ i =
    ((∑ i ∈ Finset.range (k + 1), (k - i + 1) * p ^ i : ℕ) : ℝ)
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hnum : k + (k + 1) - 2 * i + 1 = 2 * (k - i + 1) := by omega
  rw [hnum]
  push_cast
  ring

end LocalDensityPolynomials

/-! ### 3. Analytic `s`-Variable Local Whittaker Densities -/

section AnalyticLocalDensity

/-- Analytic `s`-variable local Whittaker density `s ↦ P.eval (q^(-s))` obtained by substituting
`X = q^(-s)` into a local representation density polynomial `P`. -/
@[expose]
def analyticLocalDensity (q : ℝ) (P : Polynomial ℝ) (s : ℝ) : ℝ :=
  P.eval (q ^ (-s))

/-- Defining formula for `analyticLocalDensity`. -/
theorem analyticLocalDensity_def (q : ℝ) (P : Polynomial ℝ) (s : ℝ) :
    analyticLocalDensity q P s = P.eval (q ^ (-s)) :=
  rfl

/-- Evaluation of `analyticLocalDensity q P` at `s = 0` equals `P.eval 1`. -/
@[simp]
theorem analyticLocalDensity_zero (q : ℝ) (P : Polynomial ℝ) :
    analyticLocalDensity q P 0 = P.eval 1 := by
  simp [analyticLocalDensity]

/-- Constant polynomial `1` gives constant density `1`. -/
@[simp]
theorem analyticLocalDensity_one (q : ℝ) (s : ℝ) :
    analyticLocalDensity q 1 s = 1 := by
  simp [analyticLocalDensity]

/-- **Analytic `s ↦ -s` Functional Equation**: whenever `SatisfiesScaledFE P d 1 ε` and `q > 0`,
`analyticLocalDensity q P (-s) = ε * q^(d * s) * analyticLocalDensity q P s`. -/
theorem analyticLocalDensity_neg_eq {q : ℝ} (hq : 0 < q) {P : Polynomial ℝ} {d : ℕ} {ε : ℤ}
    (hP : SatisfiesScaledFE P d 1 ε) (s : ℝ) :
    analyticLocalDensity q P (-s) =
      (ε : ℝ) * q ^ ((d : ℝ) * s) * analyticLocalDensity q P s := by
  have hx_pos : 0 < q ^ (-s) := Real.rpow_pos_of_pos hq (-s)
  have hspec := hP (q ^ (-s)) hx_pos.ne'
  simp only [one_mul, one_zpow] at hspec
  have hinv : (q ^ (-s))⁻¹ = q ^ (- -s) := by
    rw [neg_neg, ← Real.rpow_neg hq.le, neg_neg]
  have hpow : (q ^ (-s)) ^ d = (q ^ ((d : ℝ) * s))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_neg hq.le]
    congr 1
    ring
  rw [analyticLocalDensity_def, analyticLocalDensity_def, ← hinv]
  rw [hpow] at hspec
  have hqds : q ^ ((d : ℝ) * s) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  calc P.eval (q ^ (-s))⁻¹
      = q ^ ((d : ℝ) * s) * ((q ^ ((d : ℝ) * s))⁻¹ * P.eval (q ^ (-s))⁻¹) := by
        field_simp [hqds]
    _ = q ^ ((d : ℝ) * s) * ((ε : ℝ) * P.eval (q ^ (-s))) := by rw [hspec]
    _ = (ε : ℝ) * q ^ ((d : ℝ) * s) * P.eval (q ^ (-s)) := by ring

/-- **Exact Analytic Central Derivative at `s = 0`**:
for every `q > 0` and every `P : Polynomial ℝ`,
`HasDerivAt (analyticLocalDensity q P) (-Real.log q * P.derivative.eval 1) 0`. -/
theorem hasDerivAt_analyticLocalDensity_zero {q : ℝ} (hq : 0 < q) (P : Polynomial ℝ) :
    HasDerivAt (analyticLocalDensity q P) (-Real.log q * P.derivative.eval 1) 0 := by
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
  have hexp : HasDerivAt (fun s : ℝ ↦ q ^ (-s)) (-Real.log q) 0 := by
    convert HasDerivAt.const_rpow hq hneg using 1
    simp
  have hPeval : HasDerivAt (fun x : ℝ ↦ P.eval x) (P.derivative.eval 1) (q ^ (-(0 : ℝ))) := by
    simpa using P.hasDerivAt 1
  have hc := hPeval.comp (0 : ℝ) hexp
  change HasDerivAt ((fun x : ℝ ↦ P.eval x) ∘ fun s : ℝ ↦ q ^ (-s)) _ 0
  convert hc using 1
  ring

/-- Derivative formula `deriv (analyticLocalDensity q P) 0 = -Real.log q * P.derivative.eval 1`. -/
theorem deriv_analyticLocalDensity_zero {q : ℝ} (hq : 0 < q) (P : Polynomial ℝ) :
    deriv (analyticLocalDensity q P) 0 = -Real.log q * P.derivative.eval 1 :=
  (hasDerivAt_analyticLocalDensity_zero hq P).deriv

/-- **Exact Bridge to `KudlaRapoportDegree.localSiegelDensityFn`**:
at `(a, b) = (k, k + 1)` and `p > 0`, the central `s`-derivative of
`analyticLocalDensity (p : ℝ) (inertRank2DensityPoly (p : ℝ) k (k + 1))` equals
`Real.log p * krInertMult p k = -deriv (localSiegelDensityFn p k) 0`. -/
theorem deriv_analyticLocalDensity_inertRank2_succ {p : ℕ} (hp : 0 < p) (k : ℕ) :
    deriv (analyticLocalDensity (p : ℝ) (inertRank2DensityPoly (p : ℝ) k (k + 1))) 0 =
        Real.log (p : ℝ) * (krInertMult p k : ℝ) ∧
      deriv (analyticLocalDensity (p : ℝ) (inertRank2DensityPoly (p : ℝ) k (k + 1))) 0 =
        -deriv (localSiegelDensityFn p k) 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h1 :
      deriv (analyticLocalDensity (p : ℝ) (inertRank2DensityPoly (p : ℝ) k (k + 1))) 0 =
        Real.log (p : ℝ) * (krInertMult p k : ℝ) := by
    rw [deriv_analyticLocalDensity_zero hp_pos,
      ← eval_one_deriv_inertRank2DensityPoly_succ p k]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, deriv_localSiegelDensityFn_zero hp k, neg_neg]

end AnalyticLocalDensity

/-! ### 4. Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness certifying:
1. Inert rank-`2` density at `q = 3`, `(a, b) = (1, 2)`: forced vanishing at `X = 1`, exact
   simple-root multiplicity `1`, negative derivative `5 = krInertMult 3 1`, analytic central
   `s`-derivative `5 * log 3`, and exact `X ↦ 3^(-2) X^(-1)` functional equation at `x = 1 / 2`.
2. Inert rank-`2` even density at `q = 3`, `(a, b) = (1, 1)`: central value `4`, first derivative
   `4`.
3. Split rank-`2` density at `q = 5`, `(a, b) = (1, 2)`: central value `14`, first derivative `21`.
-/
private example :
    (inertRank2DensityPoly 3 1 2).eval 1 = 0 ∧
      (inertRank2DensityPoly 3 1 2).rootMultiplicity 1 = 1 ∧
      -(inertRank2DensityPoly 3 1 2).derivative.eval 1 = 5 ∧
      deriv (analyticLocalDensity 3 (inertRank2DensityPoly 3 1 2)) 0 = 5 * Real.log 3 ∧
      ((3 : ℝ) ^ ((2 : ℝ) / 2) * (1 / 2 : ℝ)) ^ 3 *
          (scaledDensityPoly 3 2 (inertRank2DensityPoly 3 1 2)).eval
            ((3 : ℝ) ^ (-(2 : ℤ)) * (1 / 2 : ℝ)⁻¹) =
        -(scaledDensityPoly 3 2 (inertRank2DensityPoly 3 1 2)).eval (1 / 2 : ℝ) ∧
      (inertRank2DensityPoly 3 1 1).eval 1 = 4 ∧
      (inertRank2DensityPoly 3 1 1).derivative.eval 1 = 4 ∧
      (splitRank2DensityPoly 5 1 2).eval 1 = 14 ∧
      (splitRank2DensityPoly 5 1 2).derivative.eval 1 = 21 := by
  have h0 : (inertRank2DensityPoly 3 1 2).eval 1 = 0 :=
    eval_one_inertRank2DensityPoly_odd 3 (by decide) ⟨1, rfl⟩
  have hmult : (inertRank2DensityPoly 3 1 2).rootMultiplicity 1 = 1 :=
    rootMultiplicity_one_inertRank2DensityPoly_odd (by norm_num) (by decide) ⟨1, rfl⟩
  have hd : -(inertRank2DensityPoly 3 1 2).derivative.eval 1 = 5 := by
    have h := eval_one_deriv_inertRank2DensityPoly_succ 3 1
    have hkr : krInertMult 3 1 = 5 := by decide
    simpa [hkr] using h
  have han : deriv (analyticLocalDensity 3 (inertRank2DensityPoly 3 1 2)) 0 = 5 * Real.log 3 := by
    have h := (deriv_analyticLocalDensity_inertRank2_succ (p := 3) (by decide) 1).1
    have hkr : krInertMult 3 1 = 5 := by decide
    rw [hkr] at h
    simpa [mul_comm] using h
  have hfe :
      ((3 : ℝ) ^ ((2 : ℝ) / 2) * (1 / 2 : ℝ)) ^ 3 *
          (scaledDensityPoly 3 2 (inertRank2DensityPoly 3 1 2)).eval
            ((3 : ℝ) ^ (-(2 : ℤ)) * (1 / 2 : ℝ)⁻¹) =
        -(scaledDensityPoly 3 2 (inertRank2DensityPoly 3 1 2)).eval (1 / 2 : ℝ) := by
    have h := (satisfiesScaledFE_scaledDensityPoly (q := 3) (by norm_num) 2
      (satisfiesScaledFE_inertRank2DensityPoly 3 (by decide : 1 ≤ 2))).2 (1 / 2 : ℝ) (by norm_num)
    simpa using h
  have hev_val : (inertRank2DensityPoly 3 1 1).eval 1 = 4 := by
    rw [eval_one_inertRank2DensityPoly_even 3 le_rfl ⟨1, rfl⟩, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
  have hev_deriv : (inertRank2DensityPoly 3 1 1).derivative.eval 1 = 4 := by
    rw [eval_one_deriv_inertRank2DensityPoly_even 3 le_rfl ⟨1, rfl⟩, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
  have hsp_val : (splitRank2DensityPoly 5 1 2).eval 1 = 14 := by
    rw [eval_one_splitRank2DensityPoly, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hsp_deriv : (splitRank2DensityPoly 5 1 2).derivative.eval 1 = 21 := by
    rw [eval_one_deriv_splitRank2DensityPoly 5 (by decide), hsp_val]
    norm_num
  exact ⟨h0, hmult, hd, han, hfe, hev_val, hev_deriv, hsp_val, hsp_deriv⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.LocalWhittakerDensity
