/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.ArchimedeanGreenDecay
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.KudlaRapoportDegree
public import PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity.GreenFourierSeries
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.EisensteinFourierCoeff
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaZetaRegularize
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.LocalWhittakerDensity
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.QuadraticLogDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Incoherent Siegel–Eisenstein Central Derivative and Arithmetic Green Decomposition

Global local-to-global central derivative theory of incoherent Siegel–Eisenstein series on unitary
Shimura varieties (Kudla 1997, Kudla–Rapoport 2011, Bruinier–Yang 2009, BHKRY 2020):

1. **Factorized Global Coefficients & Incoherence (`nonArchWhittakerProd`,
   `globalEisensteinCoeff`, `incoherentPlaceSet`)**: finite Euler product, `s ↦ -s` functional
   equation, incoherent sign-product vanishing, and oddness of `#(incoherentPlaceSet S ε)`.
2. **Central & Logarithmic-Derivative Decomposition (`localWhittakerLogDeriv`,
   `archGammaWhittaker`)**: Leibniz formula at `s = 0`, coherent log-deriv splitting, Gamma
   derivative `-γ - log α`, single-place collapse, and two-place (`|Diff(T)| ≥ 2`) vanishing.
3. **Arithmetic Central Derivative & Green Tail (`incoherentEisensteinArithDeriv`)**: coherent
   log-deriv + Green decomposition, rank-`2` Kudla–Rapoport single-inert matching (`krInertMult`),
   `O(exp(-4π m y) / (4π m y))` remainder bounds, and `y → ∞` limits.
4. **Weight-`k = n + 1` Quadratic Local Whittaker & `v_p(m)` Laws (`quadCharSign`,
   `localWeightWhittakerPoly`)**: integer lift of `quadChar D hD` (`1 ≤ D`), polynomial bridge to
   `localUnitaryWhittaker`, and exact ramified/split/inert `E'_p(0, m)` formulas in `v_p(m)`.
5. **Central Derivative Series `E'_k(τ, 0; χ_{-D})` & `(L'/L)(0, χ_{-D})` Constant Terms
   (`incoherentEisensteinConstTerm`, `incoherentEisensteinDerivHolSeries`,
   `incoherentEisensteinDerivSeries`)**: unconditional `(L'/L)(-n, χ_{-D}^{n+1})` and weight-`1`
   `(L'/L)(0, χ_{-D})` / `(L'/L)(1, χ_{-D})` / `volConstC1` / `chowlaSelbergLogPeriod` laws,
   Siegel-free bounds, `q`-expansion, horizontal Fourier limits, `Diff(m)` trichotomy, `¬ MDiff`.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), no. 3, 631–681.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

incoherent Eisenstein series, central derivative, local Whittaker density, logarithmic derivative,
Kudla Green function, exponential integral, Kudla-Rapoport, unitary Shimura variety
-/

public noncomputable section

open Filter Finset ModularForm Polynomial Topology UpperHalfPlane
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.EisensteinFourierCoeff
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaZetaRegularize
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.LocalWhittakerDensity
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.QuadraticLogDeriv
open scoped BigOperators Manifold Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.IncoherentEisensteinDeriv

private lemma hasDerivAt_finset_prod_zero {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (W : ι → ℝ → ℝ) (W' : ι → ℝ) (hW : ∀ p ∈ S, HasDerivAt (W p) (W' p) 0) :
    HasDerivAt (fun s : ℝ ↦ ∏ p ∈ S, W p s)
      (∑ p ∈ S, W' p * ∏ q ∈ S.erase p, W q 0) 0 := by
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert a s ha ih =>
    rw [show (fun x : ℝ ↦ ∏ p ∈ insert a s, W p x) =
        fun x : ℝ ↦ W a x * ∏ p ∈ s, W p x from funext fun _ ↦ Finset.prod_insert ha]
    convert (hW a (Finset.mem_insert_self a s)).mul
      (ih fun p hp ↦ hW p (Finset.mem_insert_of_mem hp)) using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.erase_insert_of_ne (fun (h : a = p) ↦ ha (h ▸ hp)),
      Finset.prod_insert (by simp [ha])]
    ring

/-! ### 1. Factorized Global Eisenstein Coefficients and Incoherent Sign-Product Vanishing -/

section GlobalFactorizationAndIncoherence

/-- Finite non-archimedean Euler product of local Whittaker densities
`∏_{p ∈ S} analyticLocalDensity (p : ℝ) (P p) s`. -/
@[expose]
def nonArchWhittakerProd (S : Finset ℕ) (P : ℕ → Polynomial ℝ) (s : ℝ) : ℝ :=
  ∏ p ∈ S, analyticLocalDensity (p : ℝ) (P p) s

/-- Defining formula for `nonArchWhittakerProd`. -/
theorem nonArchWhittakerProd_def (S : Finset ℕ) (P : ℕ → Polynomial ℝ) (s : ℝ) :
    nonArchWhittakerProd S P s = ∏ p ∈ S, analyticLocalDensity (p : ℝ) (P p) s := rfl

/-- Empty place set gives the unit Euler product `1`. -/
@[simp] theorem nonArchWhittakerProd_empty (P : ℕ → Polynomial ℝ) (s : ℝ) :
    nonArchWhittakerProd ∅ P s = 1 := by simp [nonArchWhittakerProd]

/-- Evaluation at `s = 0` gives the product of polynomial values `∏_{p ∈ S} (P p).eval 1`. -/
@[simp] theorem nonArchWhittakerProd_zero (S : Finset ℕ) (P : ℕ → Polynomial ℝ) :
    nonArchWhittakerProd S P 0 = ∏ p ∈ S, (P p).eval 1 := by simp [nonArchWhittakerProd]

/-- Full factorized Siegel–Eisenstein Fourier coefficient
`E_T(s) = W_inf(s) * ∏_{p ∈ S} analyticLocalDensity (p : ℝ) (P p) s`. -/
@[expose]
def globalEisensteinCoeff (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (W_inf : ℝ → ℝ) (s : ℝ) : ℝ :=
  W_inf s * nonArchWhittakerProd S P s

/-- Defining formula for `globalEisensteinCoeff`. -/
theorem globalEisensteinCoeff_def (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (W_inf : ℝ → ℝ) (s : ℝ) :
    globalEisensteinCoeff S P W_inf s = W_inf s * nonArchWhittakerProd S P s := rfl

/-- Evaluation of `globalEisensteinCoeff` at `s = 0`. -/
@[simp] theorem globalEisensteinCoeff_zero (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (W_inf : ℝ → ℝ) :
    globalEisensteinCoeff S P W_inf 0 = W_inf 0 * ∏ p ∈ S, (P p).eval 1 := by
  simp [globalEisensteinCoeff]

/-- Empty non-archimedean support reduces `globalEisensteinCoeff` to `W_inf`. -/
@[simp] theorem globalEisensteinCoeff_empty (P : ℕ → Polynomial ℝ) (W_inf : ℝ → ℝ)
    (s : ℝ) : globalEisensteinCoeff ∅ P W_inf s = W_inf s := by simp [globalEisensteinCoeff]

/-- Finite set of incoherent (negative-sign) non-archimedean places `{p ∈ S | ε p = -1}`. -/
@[expose]
def incoherentPlaceSet (S : Finset ℕ) (ε : ℕ → ℤ) : Finset ℕ :=
  S.filter fun p ↦ ε p = -1

/-- Membership characterization of `incoherentPlaceSet`. -/
theorem mem_incoherentPlaceSet_iff (S : Finset ℕ) (ε : ℕ → ℤ) (p : ℕ) :
    p ∈ incoherentPlaceSet S ε ↔ p ∈ S ∧ ε p = -1 := Finset.mem_filter

/-- Empty support has empty incoherent place set. -/
@[simp] theorem incoherentPlaceSet_empty (ε : ℕ → ℤ) : incoherentPlaceSet ∅ ε = ∅ := by
  simp [incoherentPlaceSet]

/-- **Global Non-Archimedean Functional Equation (`s ↦ -s`)**:
whenever every place `p ∈ S` has `0 < p` and satisfies `SatisfiesScaledFE (P p) (d p) 1 (ε p)`,
`nonArchWhittakerProd S P (-s)` transforms by the product of local signs and conductors. -/
theorem nonArchWhittakerProd_neg_eq (S : Finset ℕ) (P : ℕ → Polynomial ℝ) (d : ℕ → ℕ)
    (ε : ℕ → ℤ) (hpos : ∀ p ∈ S, 0 < p)
    (hfe : ∀ p ∈ S, SatisfiesScaledFE (P p) (d p) 1 (ε p)) (s : ℝ) :
    nonArchWhittakerProd S P (-s) =
      (∏ p ∈ S, (ε p : ℝ)) * (∏ p ∈ S, (p : ℝ) ^ ((d p : ℝ) * s)) *
        nonArchWhittakerProd S P s := by
  rw [nonArchWhittakerProd_def, nonArchWhittakerProd_def, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp ↦
    analyticLocalDensity_neg_eq (by exact_mod_cast hpos p hp) (hfe p hp) s

/-- **Kudla Incoherent Sign-Product Global Vanishing Theorem**:
whenever `W_inf (-s) = ε_inf * exp(c_inf * s) * W_inf s`, every `p ∈ S` satisfies
`SatisfiesScaledFE (P p) (d p) 1 (ε p)`, and `ε_inf * ∏_{p ∈ S} ε_p = -1`, then
`globalEisensteinCoeff S P W_inf 0 = 0`. -/
theorem globalEisensteinCoeff_zero_of_incoherent_sign (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (W_inf : ℝ → ℝ) (d : ℕ → ℕ) (ε : ℕ → ℤ) (ε_inf : ℤ) (c_inf : ℝ)
    (hpos : ∀ p ∈ S, 0 < p) (hfe : ∀ p ∈ S, SatisfiesScaledFE (P p) (d p) 1 (ε p))
    (harch : ∀ s : ℝ, W_inf (-s) = (ε_inf : ℝ) * Real.exp (c_inf * s) * W_inf s)
    (hinc : (ε_inf : ℝ) * ∏ p ∈ S, (ε p : ℝ) = -1) :
    globalEisensteinCoeff S P W_inf 0 = 0 := by
  have harch0 : W_inf 0 = (ε_inf : ℝ) * W_inf 0 := by simpa using harch 0
  have hna0 : nonArchWhittakerProd S P 0 =
      (∏ p ∈ S, (ε p : ℝ)) * nonArchWhittakerProd S P 0 := by
    simpa using nonArchWhittakerProd_neg_eq S P d ε hpos hfe 0
  have hglob : globalEisensteinCoeff S P W_inf 0 =
      ((ε_inf : ℝ) * ∏ p ∈ S, (ε p : ℝ)) * globalEisensteinCoeff S P W_inf 0 := by
    rw [globalEisensteinCoeff_def]
    calc W_inf 0 * nonArchWhittakerProd S P 0
        = ((ε_inf : ℝ) * W_inf 0) * ((∏ p ∈ S, (ε p : ℝ)) *
            nonArchWhittakerProd S P 0) := by rw [← harch0, ← hna0]
      _ = ((ε_inf : ℝ) * ∏ p ∈ S, (ε p : ℝ)) *
            (W_inf 0 * nonArchWhittakerProd S P 0) := by ring
  rw [hinc, neg_one_mul] at hglob; linarith

/-- Parity characterization of a sign product over `S`: when `ε p ∈ {1, -1}` for all `p ∈ S`,
`∏_{p ∈ S} ε p = (-1) ^ #(incoherentPlaceSet S ε)`. -/
theorem prod_signs_eq_neg_one_pow_card (S : Finset ℕ) (ε : ℕ → ℤ)
    (hpm : ∀ p ∈ S, ε p = 1 ∨ ε p = -1) :
    (∏ p ∈ S, (ε p : ℝ)) = (-1 : ℝ) ^ (incoherentPlaceSet S ε).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih fun p hp ↦ hpm p (Finset.mem_insert_of_mem hp)]
    rcases hpm a (Finset.mem_insert_self a s) with ha1 | han1
    · have hfilt : incoherentPlaceSet (insert a s) ε = incoherentPlaceSet s ε := by
        simp only [incoherentPlaceSet, Finset.filter_insert, ha1,
          show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
      rw [hfilt, ha1, Int.cast_one, one_mul]
    · have hfilt : incoherentPlaceSet (insert a s) ε = insert a (incoherentPlaceSet s ε) := by
        simp only [incoherentPlaceSet, Finset.filter_insert, han1, ↓reduceIte]
      have hna : a ∉ incoherentPlaceSet s ε := fun h ↦ ha (Finset.mem_filter.mp h).1
      rw [hfilt, Finset.card_insert_of_notMem hna, han1, Int.cast_neg, Int.cast_one, pow_succ']

/-- Whenever `ε p ∈ {1, -1}` on `S` and `∏_{p ∈ S} ε p = -1`, the number of incoherent
places in `S` is odd. -/
theorem odd_card_incoherentPlaceSet_of_prod_neg_one (S : Finset ℕ) (ε : ℕ → ℤ)
    (hpm : ∀ p ∈ S, ε p = 1 ∨ ε p = -1) (hneg : (∏ p ∈ S, (ε p : ℝ)) = -1) :
    Odd (incoherentPlaceSet S ε).card := by
  rw [prod_signs_eq_neg_one_pow_card S ε hpm] at hneg
  by_contra hnot
  obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnot
  rw [ht, ← two_mul, pow_mul] at hneg; norm_num at hneg

/-- Whenever `ε p ∈ {1, -1}` on `S` and `∏_{p ∈ S} ε p = -1`, there exists at least one
incoherent place `p₀ ∈ S` with `ε p₀ = -1`. -/
theorem exists_mem_incoherentPlaceSet_of_prod_neg_one (S : Finset ℕ) (ε : ℕ → ℤ)
    (hpm : ∀ p ∈ S, ε p = 1 ∨ ε p = -1) (hneg : (∏ p ∈ S, (ε p : ℝ)) = -1) :
    ∃ p₀ ∈ S, ε p₀ = -1 := by
  have hodd := odd_card_incoherentPlaceSet_of_prod_neg_one S ε hpm hneg
  have ⟨p₀, hp₀⟩ : (incoherentPlaceSet S ε).Nonempty := Finset.nonempty_iff_ne_empty.mpr
    fun hemp ↦ by rw [hemp, Finset.card_empty] at hodd; exact Nat.not_odd_zero hodd
  exact ⟨p₀, (mem_incoherentPlaceSet_iff S ε p₀).mp hp₀⟩

end GlobalFactorizationAndIncoherence

/-! ### 2. Local-to-Global Central Derivative and Logarithmic-Derivative Decomposition -/

section CentralDerivativeDecomposition

/-- Local non-archimedean Whittaker logarithmic derivative `-log p * (P'(1) / P(1))` at a place
`p` with representation density polynomial `P`. -/
@[expose]
def localWhittakerLogDeriv (p : ℕ) (P : Polynomial ℝ) : ℝ :=
  -Real.log (p : ℝ) * (P.derivative.eval 1 / P.eval 1)

/-- Defining formula for `localWhittakerLogDeriv`. -/
theorem localWhittakerLogDeriv_def (p : ℕ) (P : Polynomial ℝ) :
    localWhittakerLogDeriv p P = -Real.log (p : ℝ) * (P.derivative.eval 1 / P.eval 1) := rfl

/-- Constant polynomial `1` has zero local Whittaker logarithmic derivative. -/
@[simp] theorem localWhittakerLogDeriv_one (p : ℕ) : localWhittakerLogDeriv p 1 = 0 := by
  simp [localWhittakerLogDeriv]

/-- Exact analytic identification `localWhittakerLogDeriv p P = W'_p(0) / W_p(0)` whenever
`0 < p` and `P.eval 1 ≠ 0`. -/
theorem localWhittakerLogDeriv_eq_deriv_div {p : ℕ} (hp : 0 < p) (P : Polynomial ℝ) :
    localWhittakerLogDeriv p P =
      deriv (analyticLocalDensity (p : ℝ) P) 0 / analyticLocalDensity (p : ℝ) P 0 := by
  rw [localWhittakerLogDeriv_def, deriv_analyticLocalDensity_zero (by exact_mod_cast hp),
    analyticLocalDensity_zero]; ring

/-- Exact `s = 0` derivative of the finite non-archimedean Euler product `nonArchWhittakerProd`. -/
theorem hasDerivAt_nonArchWhittakerProd_zero (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (hpos : ∀ p ∈ S, 0 < p) :
    HasDerivAt (nonArchWhittakerProd S P)
      (∑ p ∈ S, (-Real.log (p : ℝ) * (P p).derivative.eval 1) *
        ∏ q ∈ S.erase p, (P q).eval 1) 0 := by
  have h := hasDerivAt_finset_prod_zero S
    (fun p s ↦ analyticLocalDensity (p : ℝ) (P p) s)
    (fun p ↦ -Real.log (p : ℝ) * (P p).derivative.eval 1)
    fun p hp ↦ hasDerivAt_analyticLocalDensity_zero (by exact_mod_cast hpos p hp) (P p)
  change HasDerivAt (fun s : ℝ ↦ ∏ p ∈ S, analyticLocalDensity (p : ℝ) (P p) s) _ 0
  simpa only [analyticLocalDensity_zero] using h

/-- **Global Leibniz Central Derivative Formula**:
for any `S : Finset ℕ` (`∀ p ∈ S, 0 < p`), local density polynomials `P`, and archimedean
factor `W_inf` with derivative `w'` at `0`, `globalEisensteinCoeff S P W_inf` is differentiable
at `0` with exact archimedean + non-archimedean derivative decomposition. -/
theorem hasDerivAt_globalEisensteinCoeff_zero (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (W_inf : ℝ → ℝ) (w' : ℝ) (hpos : ∀ p ∈ S, 0 < p) (hW : HasDerivAt W_inf w' 0) :
    HasDerivAt (globalEisensteinCoeff S P W_inf)
      (w' * (∏ p ∈ S, (P p).eval 1) +
        W_inf 0 * ∑ p ∈ S, (-Real.log (p : ℝ) * (P p).derivative.eval 1) *
          ∏ q ∈ S.erase p, (P q).eval 1) 0 := by
  change HasDerivAt (fun s : ℝ ↦ W_inf s * nonArchWhittakerProd S P s) _ 0
  simpa only [nonArchWhittakerProd_zero] using
    hW.fun_mul (hasDerivAt_nonArchWhittakerProd_zero S P hpos)

/-- Exact `deriv` form of the global archimedean + non-archimedean central derivative formula. -/
theorem deriv_globalEisensteinCoeff_zero (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (W_inf : ℝ → ℝ) (hpos : ∀ p ∈ S, 0 < p) (hW : DifferentiableAt ℝ W_inf 0) :
    deriv (globalEisensteinCoeff S P W_inf) 0 =
      deriv W_inf 0 * (∏ p ∈ S, (P p).eval 1) +
        W_inf 0 * ∑ p ∈ S, (-Real.log (p : ℝ) * (P p).derivative.eval 1) *
          ∏ q ∈ S.erase p, (P q).eval 1 :=
  (hasDerivAt_globalEisensteinCoeff_zero S P W_inf (deriv W_inf 0) hpos hW.hasDerivAt).deriv

/-- **Global Logarithmic-Derivative Splitting**:
whenever `W_inf 0 ≠ 0` and `(P p).eval 1 ≠ 0` for all `p ∈ S`, the global logarithmic
derivative `E'_T(0) / E_T(0)` splits additively into the archimedean logarithmic derivative
plus the sum over `p ∈ S` of `localWhittakerLogDeriv p (P p)`. -/
theorem logDeriv_globalEisensteinCoeff_eq_arch_add_nonArch (S : Finset ℕ)
    (P : ℕ → Polynomial ℝ) (W_inf : ℝ → ℝ) (hpos : ∀ p ∈ S, 0 < p)
    (hW : DifferentiableAt ℝ W_inf 0) (hW0 : W_inf 0 ≠ 0)
    (hP0 : ∀ p ∈ S, (P p).eval 1 ≠ 0) :
    deriv (globalEisensteinCoeff S P W_inf) 0 / globalEisensteinCoeff S P W_inf 0 =
      deriv W_inf 0 / W_inf 0 + ∑ p ∈ S, localWhittakerLogDeriv p (P p) := by
  have hprod_ne : (∏ p ∈ S, (P p).eval 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP0
  rw [deriv_globalEisensteinCoeff_zero S P W_inf hpos hW, globalEisensteinCoeff_zero]
  have hterm :
      ∑ p ∈ S, (-Real.log (p : ℝ) * (P p).derivative.eval 1) *
          ∏ q ∈ S.erase p, (P q).eval 1 =
        (∏ p ∈ S, (P p).eval 1) * ∑ p ∈ S, localWhittakerLogDeriv p (P p) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [localWhittakerLogDeriv_def, ← Finset.mul_prod_erase S (fun q ↦ (P q).eval 1) hp]
    field_simp [hP0 p hp]
  rw [hterm]; field_simp [hW0, hprod_ne]

/-- Archimedean Gamma–exponential Whittaker factor `s ↦ Γ(s + 1) * α^(-s)` (`α > 0`), whose
central value is `1` and whose central derivative at `s = 0` equals Kudla's archimedean constant
`kudlaArchZetaConstTerm α = -γ - log α`. -/
@[expose]
def archGammaWhittaker (α : ℝ) (s : ℝ) : ℝ :=
  Real.Gamma (s + 1) * α ^ (-s)

/-- Evaluation of `archGammaWhittaker α` at `s = 0` equals `1`. -/
@[simp] theorem archGammaWhittaker_zero (α : ℝ) : archGammaWhittaker α 0 = 1 := by
  simp [archGammaWhittaker]

/-- Exact central derivative `HasDerivAt (archGammaWhittaker α) (kudlaArchZetaConstTerm α) 0` for
every `α > 0`. -/
theorem hasDerivAt_archGammaWhittaker_zero {α : ℝ} (hα : 0 < α) :
    HasDerivAt (archGammaWhittaker α) (kudlaArchZetaConstTerm α) 0 := by
  have hG01 : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) ((0 : ℝ) + 1) := by
    simpa only [zero_add] using Real.hasDerivAt_Gamma_one
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.Gamma (s + 1)) (-Real.eulerMascheroniConstant) 0 :=
    hG01.comp_add_const 0 1
  have hd2 : HasDerivAt (fun s : ℝ ↦ α ^ (-s)) (-Real.log α) 0 :=
    ((hasDerivAt_neg (0 : ℝ)).const_rpow hα).congr_deriv (by simp)
  refine (hd1.mul hd2).congr_deriv ?_
  rw [kudlaArchZetaConstTerm_def, zero_add, Real.Gamma_one, neg_zero, Real.rpow_zero]; ring

/-- Exact central derivative `deriv (archGammaWhittaker α) 0 = kudlaArchZetaConstTerm α`
for `α > 0`. -/
theorem deriv_archGammaWhittaker_zero {α : ℝ} (hα : 0 < α) :
    deriv (archGammaWhittaker α) 0 = kudlaArchZetaConstTerm α :=
  (hasDerivAt_archGammaWhittaker_zero hα).deriv

/-- **Kudla Single-Incoherent-Place Non-Archimedean Collapse**:
when a place `p₀ ∈ S` has vanishing local density `(P p₀).eval 1 = 0`, the archimedean
derivative vanishes and the global central derivative collapses to
`W_inf 0 * (-log p₀ * (P p₀).derivative.eval 1) * ∏_{q ∈ S.erase p₀} (P q).eval 1`. -/
theorem deriv_globalEisensteinCoeff_single_nonArch_zero (S : Finset ℕ)
    (P : ℕ → Polynomial ℝ) (W_inf : ℝ → ℝ) (hpos : ∀ p ∈ S, 0 < p)
    (hW : DifferentiableAt ℝ W_inf 0) {p₀ : ℕ} (hp₀ : p₀ ∈ S)
    (hz : (P p₀).eval 1 = 0) :
    deriv (globalEisensteinCoeff S P W_inf) 0 =
      W_inf 0 * (-Real.log (p₀ : ℝ) * (P p₀).derivative.eval 1) *
        ∏ q ∈ S.erase p₀, (P q).eval 1 := by
  rw [deriv_globalEisensteinCoeff_zero S P W_inf hpos hW, Finset.prod_eq_zero hp₀ hz, mul_zero,
    zero_add, Finset.sum_eq_single p₀ (fun p _ hne ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hp₀⟩) hz, mul_zero])
      (fun h ↦ absurd hp₀ h)]; ring

/-- **Archimedean-Incoherent Collapse**:
when the archimedean factor vanishes at `s = 0` (`W_inf 0 = 0`), the non-archimedean derivative
sum vanishes and `deriv (globalEisensteinCoeff S P W_inf) 0 = deriv W_inf 0 * ∏ (P p).eval 1`. -/
theorem deriv_globalEisensteinCoeff_arch_zero (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (W_inf : ℝ → ℝ) (hpos : ∀ p ∈ S, 0 < p) (hW : DifferentiableAt ℝ W_inf 0)
    (hz : W_inf 0 = 0) :
    deriv (globalEisensteinCoeff S P W_inf) 0 =
      deriv W_inf 0 * ∏ p ∈ S, (P p).eval 1 := by
  rw [deriv_globalEisensteinCoeff_zero S P W_inf hpos hW, hz, zero_mul, add_zero]

/-- **Two-Incoherent-Place Vanishing (`|Diff(T)| ≥ 2`, Non-Archimedean)**:
if two distinct non-archimedean places `p₁ ≠ p₂` in `S` both vanish at `X = 1`, then the
global central derivative vanishes identically. -/
theorem deriv_globalEisensteinCoeff_two_nonArch_zeros (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (W_inf : ℝ → ℝ) (hpos : ∀ p ∈ S, 0 < p) (hW : DifferentiableAt ℝ W_inf 0)
    {p₁ p₂ : ℕ} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hne : p₁ ≠ p₂)
    (hz₁ : (P p₁).eval 1 = 0) (hz₂ : (P p₂).eval 1 = 0) :
    deriv (globalEisensteinCoeff S P W_inf) 0 = 0 := by
  rw [deriv_globalEisensteinCoeff_single_nonArch_zero S P W_inf hpos hW hp₁ hz₁,
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hp₂⟩) hz₂, mul_zero]

/-- **Mixed Archimedean + Non-Archimedean Two-Place Vanishing**:
if both `W_inf 0 = 0` and `(P p₀).eval 1 = 0` for some `p₀ ∈ S`, then the global central
derivative vanishes identically. -/
theorem deriv_globalEisensteinCoeff_arch_and_nonArch_zero (S : Finset ℕ)
    (P : ℕ → Polynomial ℝ) (W_inf : ℝ → ℝ) (hpos : ∀ p ∈ S, 0 < p)
    (hW : DifferentiableAt ℝ W_inf 0) (harch : W_inf 0 = 0) {p₀ : ℕ} (hp₀ : p₀ ∈ S)
    (hfin : (P p₀).eval 1 = 0) :
    deriv (globalEisensteinCoeff S P W_inf) 0 = 0 := by
  rw [deriv_globalEisensteinCoeff_arch_zero S P W_inf hpos hW harch,
    Finset.prod_eq_zero hp₀ hfin, mul_zero]

end CentralDerivativeDecomposition

/-! ### 3. Full Arithmetic Central Derivative with Archimedean Kudla Green Contributions -/

section ArithmeticGreenDecomposition

/-- Full `(m, y)`-indexed arithmetic central derivative of an incoherent Siegel–Eisenstein
series, combining `deriv (globalEisensteinCoeff S P W_inf) 0` with
`archGreenCoeff * E₁(4π m y)`. -/
@[expose]
def incoherentEisensteinArithDeriv (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (W_inf : ℝ → ℝ) (archGreenCoeff : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  deriv (globalEisensteinCoeff S P W_inf) 0 +
    archGreenCoeff * expIntegralOne (4 * Real.pi * (m : ℝ) * y)

/-- Defining formula for `incoherentEisensteinArithDeriv`. -/
theorem incoherentEisensteinArithDeriv_def (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (W_inf : ℝ → ℝ) (archGreenCoeff : ℝ) (m : ℕ) (y : ℝ) :
    incoherentEisensteinArithDeriv S P W_inf archGreenCoeff m y =
      deriv (globalEisensteinCoeff S P W_inf) 0 +
        archGreenCoeff * expIntegralOne (4 * Real.pi * (m : ℝ) * y) := rfl

/-- Zero archimedean Green coefficient recovers `deriv (globalEisensteinCoeff S P W_inf) 0`. -/
@[simp] theorem incoherentEisensteinArithDeriv_zero_green (S : Finset ℕ)
    (P : ℕ → Polynomial ℝ) (W_inf : ℝ → ℝ) (m : ℕ) (y : ℝ) :
    incoherentEisensteinArithDeriv S P W_inf 0 m y =
      deriv (globalEisensteinCoeff S P W_inf) 0 := by simp [incoherentEisensteinArithDeriv]

/-- **Coherent Logarithmic-Derivative + Archimedean Green Decomposition**:
whenever `W_inf 0 ≠ 0` and `(P p).eval 1 ≠ 0` for all `p ∈ S`,
`incoherentEisensteinArithDeriv` decomposes into the global value times the sum of archimedean
and non-archimedean local logarithmic derivatives plus `c * E₁(4π m y)`. -/
theorem incoherentEisensteinArithDeriv_coherent_logDeriv_decomp (S : Finset ℕ)
    (P : ℕ → Polynomial ℝ) (W_inf : ℝ → ℝ) (archGreenCoeff : ℝ) (m : ℕ) (y : ℝ)
    (hpos : ∀ p ∈ S, 0 < p) (hW : DifferentiableAt ℝ W_inf 0)
    (hW0 : W_inf 0 ≠ 0) (hP0 : ∀ p ∈ S, (P p).eval 1 ≠ 0) :
    incoherentEisensteinArithDeriv S P W_inf archGreenCoeff m y =
      globalEisensteinCoeff S P W_inf 0 *
          (deriv W_inf 0 / W_inf 0 + ∑ p ∈ S, localWhittakerLogDeriv p (P p)) +
        archGreenCoeff * expIntegralOne (4 * Real.pi * (m : ℝ) * y) := by
  have hE0 : globalEisensteinCoeff S P W_inf 0 ≠ 0 := by
    rw [globalEisensteinCoeff_zero]; exact mul_ne_zero hW0 (Finset.prod_ne_zero_iff.mpr hP0)
  rw [incoherentEisensteinArithDeriv_def,
    ← logDeriv_globalEisensteinCoeff_eq_arch_add_nonArch S P W_inf hpos hW hW0 hP0,
    mul_div_cancel₀ _ hE0]

/-- **Archimedean Gamma–Kudla-Zeta + Non-Archimedean Log-Derivative + Green Decomposition**:
instantiates `W_inf = archGammaWhittaker (4 * π * m)` (`m ≥ 1`), exhibiting the explicit
Euler–Mascheroni constant `-γ - log(4π m)` alongside non-archimedean local logarithmic
derivatives and the archimedean Kudla Green term `c * E₁(4π m y)`. -/
theorem incoherentEisensteinArithDeriv_archGamma_decomp (S : Finset ℕ)
    (P : ℕ → Polynomial ℝ) (archGreenCoeff : ℝ) {m : ℕ} (hm : 1 ≤ m) (y : ℝ)
    (hpos : ∀ p ∈ S, 0 < p) (hP0 : ∀ p ∈ S, (P p).eval 1 ≠ 0) :
    incoherentEisensteinArithDeriv S P (archGammaWhittaker (4 * Real.pi * (m : ℝ)))
        archGreenCoeff m y =
      (∏ p ∈ S, (P p).eval 1) *
          (kudlaArchZetaConstTerm (4 * Real.pi * (m : ℝ)) +
            ∑ p ∈ S, localWhittakerLogDeriv p (P p)) +
        archGreenCoeff * expIntegralOne (4 * Real.pi * (m : ℝ) * y) := by
  have hα : 0 < 4 * Real.pi * (m : ℝ) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hm)
  simpa only [globalEisensteinCoeff_zero, archGammaWhittaker_zero, one_mul, div_one,
    deriv_archGammaWhittaker_zero hα] using
    incoherentEisensteinArithDeriv_coherent_logDeriv_decomp S P
      (archGammaWhittaker (4 * Real.pi * (m : ℝ))) archGreenCoeff m y hpos
      (hasDerivAt_archGammaWhittaker_zero hα).differentiableAt (by simp) hP0

/-- **Rank-`2` Single-Inert-Place Kudla–Rapoport Arithmetic Decomposition**:
when `p₀ ∈ S` carries `inertRank2DensityPoly (p₀ : ℝ) k (k + 1)`, the finite non-archimedean
part matches `W_inf 0 * (log p₀ * krInertMult p₀ k) * ∏_{q ∈ S.erase p₀} (P q).eval 1`,
plus the archimedean Kudla Green contribution `archGreenCoeff * E₁(4π m y)`. -/
theorem incoherentEisensteinArithDeriv_rank2_single_inert_succ (S : Finset ℕ)
    (P : ℕ → Polynomial ℝ) (W_inf : ℝ → ℝ) (archGreenCoeff : ℝ) (m : ℕ) (y : ℝ)
    (hpos : ∀ p ∈ S, 0 < p) (hW : DifferentiableAt ℝ W_inf 0)
    {p₀ : ℕ} (hp₀ : p₀ ∈ S) (k : ℕ)
    (hP₀ : P p₀ = inertRank2DensityPoly (p₀ : ℝ) k (k + 1)) :
    incoherentEisensteinArithDeriv S P W_inf archGreenCoeff m y =
      W_inf 0 * (Real.log (p₀ : ℝ) * (krInertMult p₀ k : ℝ)) *
          (∏ q ∈ S.erase p₀, (P q).eval 1) +
        archGreenCoeff * expIntegralOne (4 * Real.pi * (m : ℝ) * y) := by
  have hz : (P p₀).eval 1 = 0 := hP₀ ▸
    eval_one_inertRank2DensityPoly_odd (p₀ : ℝ) (Nat.le_succ k) ⟨k, by omega⟩
  rw [incoherentEisensteinArithDeriv_def,
    deriv_globalEisensteinCoeff_single_nonArch_zero S P W_inf hpos hW hp₀ hz,
    show -Real.log (p₀ : ℝ) * (P p₀).derivative.eval 1 =
      Real.log (p₀ : ℝ) * (krInertMult p₀ k : ℝ) by
      rw [hP₀, ← eval_one_deriv_inertRank2DensityPoly_succ p₀ k]; ring]

/-- **Quantitative Exponential-Integral Remainder Bound**: for `m ≥ 1` and `y > 0`, the gap
between `incoherentEisensteinArithDeriv` and the finite central derivative is bounded by
`|archGreenCoeff| * exp(-(4π m y)) / (4π m y)`. -/
theorem abs_incoherentEisensteinArithDeriv_sub_finite_le (S : Finset ℕ)
    (P : ℕ → Polynomial ℝ) (W_inf : ℝ → ℝ) (archGreenCoeff : ℝ)
    {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    |incoherentEisensteinArithDeriv S P W_inf archGreenCoeff m y -
        deriv (globalEisensteinCoeff S P W_inf) 0| ≤
      |archGreenCoeff| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y) := by
  have ht : 0 < 4 * Real.pi * (m : ℝ) * y :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hm)) hy
  rw [incoherentEisensteinArithDeriv_def, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (expIntegralOne_pos ht).le, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (expIntegralOne_sandwich ht).2 (abs_nonneg _)

/-- **Large-`y` Convergence to the Finite Non-Archimedean Central Derivative**:
for every `m ≥ 1`, `incoherentEisensteinArithDeriv S P W_inf archGreenCoeff m y` tends to
`deriv (globalEisensteinCoeff S P W_inf) 0` as `y → ∞`. -/
theorem tendsto_incoherentEisensteinArithDeriv (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (W_inf : ℝ → ℝ) (archGreenCoeff : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun y : ℝ ↦ incoherentEisensteinArithDeriv S P W_inf archGreenCoeff m y) atTop
      (𝓝 (deriv (globalEisensteinCoeff S P W_inf) 0)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hc : 0 < 4 * Real.pi * (m : ℝ) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hm)
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * (m : ℝ) * y))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)).congr
      fun y ↦ by dsimp; ring)
  have hup : Tendsto (fun y : ℝ ↦
      |archGreenCoeff| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y)) atTop (𝓝 0) := by
    have hmul := (hexp.mul (tendsto_inv_atTop_zero.comp
      (tendsto_id.const_mul_atTop hc))).const_mul |archGreenCoeff|
    rw [mul_zero, mul_zero] at hmul; exact hmul.congr fun y ↦ by dsimp; ring
  filter_upwards [(Metric.tendsto_nhds.mp hup) ε hε, eventually_gt_atTop (0 : ℝ)] with y hy hy0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hy
  rw [Real.dist_eq]
  exact lt_of_le_of_lt
    (abs_incoherentEisensteinArithDeriv_sub_finite_le S P W_inf archGreenCoeff hm hy0) hy

end ArithmeticGreenDecomposition

/-! ### 4. Weight-`k = n + 1` Quadratic Local Whittaker Coefficients and `v_p(m)` Log-Derivatives -/

section QuadraticLocalWhittakerDeriv

private lemma quadChar_floor_re_cast_ied (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    ((Int.floor (_root_.UnitaryShimura.quadChar D hD (n : ZMod D)).re : ℤ) : ℂ) =
      _root_.UnitaryShimura.quadChar D hD (n : ZMod D) := by
  rcases _root_.UnitaryShimura.quadChar_isQuadratic D hD (n : ZMod D) with h0 | h1 | hneg
  · rw [h0]; simp
  · rw [h1]; simp
  · rw [hneg, Complex.neg_re, Complex.one_re, show Int.floor (-1 : ℝ) = -1 by
      rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Int.floor_intCast]]; norm_num

/-- Canonical completely multiplicative integer lift `quadCharSign D hD : ℕ →* ℤ` of
`_root_.UnitaryShimura.quadChar D hD`. -/
@[expose]
def quadCharSign (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) : ℕ →* ℤ where
  toFun n := Int.floor (_root_.UnitaryShimura.quadChar D hD (n : ZMod D)).re
  map_one' := by
    have h1 : _root_.UnitaryShimura.quadChar D hD ((1 : ℕ) : ZMod D) = 1 := by simp
    rw [h1]; simp
  map_mul' a b := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul, quadChar_floor_re_cast_ied D hD a, quadChar_floor_re_cast_ied D hD b,
      quadChar_floor_re_cast_ied D hD (a * b), Nat.cast_mul, map_mul]

/-- Complex cast of `quadCharSign D hD n` recovers `_root_.UnitaryShimura.quadChar D hD n`. -/
@[simp] theorem quadCharSign_cast_complex (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (n : ℕ) :
    ((quadCharSign D hD n : ℤ) : ℂ) = _root_.UnitaryShimura.quadChar D hD (n : ZMod D) :=
  quadChar_floor_re_cast_ied D hD n

/-- Value trichotomy `quadCharSign D hD n ∈ {1, -1, 0}` for every `n : ℕ`. -/
theorem quadCharSign_trichotomy (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    quadCharSign D hD n = 1 ∨ quadCharSign D hD n = -1 ∨ quadCharSign D hD n = 0 := by
  have hc (z : ℤ) (h : _root_.UnitaryShimura.quadChar D hD (n : ZMod D) = z) :
      quadCharSign D hD n = z :=
    Int.cast_injective (α := ℂ) (by rw [quadCharSign_cast_complex, h])
  rcases _root_.UnitaryShimura.quadChar_isQuadratic D hD (n : ZMod D) with h0 | h1 | hneg
  · exact Or.inr (Or.inr (hc 0 (by simpa using h0)))
  · exact Or.inl (hc 1 (by simpa using h1))
  · exact Or.inr (Or.inl (hc (-1) (by simpa using hneg)))

/-- Prime-splitting characterization of `quadCharSign D hD` at ramified (`0`), split (`1`),
and inert (`-1`) primes `p`. -/
theorem quadCharSign_prime_eval (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hp : p.Prime) :
    (quadCharSign D hD p = 0 ↔ p ∣ D) ∧
      (quadCharSign D hD p = 1 ↔ _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1) ∧
      (quadCharSign D hD p = -1 ↔ _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1) := by
  have hcast (z : ℤ) : quadCharSign D hD p = z ↔
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = (z : ℂ) := by
    rw [← quadCharSign_cast_complex D hD p]
    exact ⟨fun h ↦ by rw [h], fun h ↦ Int.cast_injective (α := ℂ) h⟩
  refine ⟨?_, by simpa using hcast 1, by simpa using hcast (-1)⟩
  rw [← quadChar_prime_eq_zero_iff_dvd hD hp]; simpa using hcast 0

/-- Local weight-`k = n + 1` Whittaker representation polynomial attached to `quadCharSign D hD`
at prime `p` and valuation `e`: `∑_{j=0}^e χ_{-D}(p^j) (p^n)^j X^j ∈ ℝ[X]`. -/
@[expose]
def localWeightWhittakerPoly (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (n p e : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (e + 1),
    Polynomial.C ((quadCharSign D hD (p ^ j) : ℝ) * ((p : ℝ) ^ n) ^ j) * Polynomial.X ^ j

/-- Defining sum formula for `localWeightWhittakerPoly`. -/
theorem localWeightWhittakerPoly_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (n p e : ℕ) :
    localWeightWhittakerPoly D hD n p e =
      ∑ j ∈ Finset.range (e + 1),
        Polynomial.C ((quadCharSign D hD (p ^ j) : ℝ) * ((p : ℝ) ^ n) ^ j) * Polynomial.X ^ j :=
  rfl

/-- Exact analytic bridge: for every prime `p`, evaluating `localWeightWhittakerPoly D hD n p e`
at `X = p^(-s)` equals `localUnitaryWhittaker (quadCharSign D hD) n p e s` identically on `ℝ`. -/
theorem analyticLocalDensity_localWeightWhittakerPoly (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ)
    (s : ℝ) :
    analyticLocalDensity (p : ℝ) (localWeightWhittakerPoly D hD n p e) s =
      localUnitaryWhittaker (quadCharSign D hD) n p e s := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [analyticLocalDensity_def, localWeightWhittakerPoly_def, localUnitaryWhittaker_def,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) j, ← Real.rpow_mul hp_pos.le,
    show -s * (j : ℝ) = -((j : ℝ) * s) by ring]

/-- Global Euler-product bridge: for `m ≥ 1`, `nonArchWhittakerProd` over `m.primeFactors` of
`localWeightWhittakerPoly D hD n p (m.factorization p)` equals
`eisensteinDivisorWhittaker (quadCharSign D hD) n m s` identically on `ℝ`. -/
theorem nonArchWhittakerProd_localWeightWhittakerPoly (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    nonArchWhittakerProd m.primeFactors
        (fun p ↦ localWeightWhittakerPoly D hD n p (m.factorization p)) s =
      eisensteinDivisorWhittaker (quadCharSign D hD) n m s := by
  rw [nonArchWhittakerProd_def, eisensteinDivisorWhittaker_eq_prod _ n hm s]
  exact Finset.prod_congr rfl fun p hp ↦ analyticLocalDensity_localWeightWhittakerPoly D hD n
    (Nat.prime_of_mem_primeFactors hp) (m.factorization p) s

private lemma geom_and_weighted_sum_ied (q : ℝ) (e : ℕ) :
    (1 - q) * (∑ j ∈ Finset.range (e + 1), q ^ j) = 1 - q ^ (e + 1) ∧
      (1 - q) ^ 2 * (∑ j ∈ Finset.range (e + 1), (j : ℝ) * q ^ j) =
        q - ((e : ℝ) + 1) * q ^ (e + 1) + (e : ℝ) * q ^ (e + 2) := by
  induction e with
  | zero => simp
  | succ e ih =>
    refine ⟨by rw [Finset.sum_range_succ, mul_add, ih.1, pow_succ]; ring, ?_⟩
    rw [Finset.sum_range_succ, mul_add, ih.2]; push_cast
    rw [pow_succ q (e + 1), pow_succ q (e + 2)]; ring

private lemma localUnitaryWhittaker_geom_closed (χ : ℕ →* ℤ) (n : ℕ) {p : ℕ} (hp : 0 < p)
    (e : ℕ) {ε : ℤ} (hχ : χ p = ε) :
    let r : ℝ := (ε : ℝ) * (p : ℝ) ^ n
    localUnitaryWhittaker χ n p e 0 = ∑ j ∈ Finset.range (e + 1), r ^ j ∧
      deriv (localUnitaryWhittaker χ n p e) 0 =
        -Real.log (p : ℝ) * ∑ j ∈ Finset.range (e + 1), (j : ℝ) * r ^ j ∧
      (1 - r) * localUnitaryWhittaker χ n p e 0 = 1 - r ^ (e + 1) ∧
      (1 - r) ^ 2 * deriv (localUnitaryWhittaker χ n p e) 0 =
        -Real.log (p : ℝ) * (r - ((e : ℝ) + 1) * r ^ (e + 1) + (e : ℝ) * r ^ (e + 2)) := by
  set r : ℝ := (ε : ℝ) * (p : ℝ) ^ n
  have hv : localUnitaryWhittaker χ n p e 0 = ∑ j ∈ Finset.range (e + 1), r ^ j := by
    rw [localUnitaryWhittaker_eval_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_pow, hχ, Int.cast_pow, ← mul_pow]
  have hd : deriv (localUnitaryWhittaker χ n p e) 0 =
      -Real.log (p : ℝ) * ∑ j ∈ Finset.range (e + 1), (j : ℝ) * r ^ j := by
    rw [(hasDerivAt_localUnitaryWhittaker_zero χ n hp e).deriv]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      rw [map_pow, hχ, Int.cast_pow, mul_assoc, ← mul_pow])
  refine ⟨hv, hd, by rw [hv, (geom_and_weighted_sum_ied r e).1], ?_⟩
  rw [hd, ← mul_assoc, mul_comm ((1 - r) ^ 2), mul_assoc, (geom_and_weighted_sum_ied r e).2]

/-- **Ramified Prime Local Whittaker Derivative and Logarithmic-Derivative Law (`p ∣ D`)**:
for every `-D < 0` (`1 ≤ D`), ramified prime `p ∣ D`, weight `k = n + 1`, and `m ≥ 1`,
`W_p(s) = 1` identically on `ℝ`, so `E'_p(0, m) = 0` and `localWhittakerLogDeriv = 0`. -/
theorem localWeightWhittaker_ramified_deriv_and_logDeriv {D : ℕ} (hD1 : 1 ≤ D)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) {p m : ℕ} (hp : p.Prime)
    (hdvd : p ∣ D) (hm : 1 ≤ m) :
    let χ := quadCharSign D hD
    let e := m.factorization p
    (∀ s : ℝ, localUnitaryWhittaker χ n p e s = 1) ∧
      deriv (localUnitaryWhittaker χ n p e) 0 = 0 ∧
      localWhittakerLogDeriv p (localWeightWhittakerPoly D hD n p e) = 0 := by
  have _hD_nz : NeZero D := ⟨Nat.ne_of_gt hD1⟩; have _hm_nz : NeZero m := ⟨Nat.ne_of_gt hm⟩
  set χ := quadCharSign D hD; set e := m.factorization p
  have hχp : χ p = 0 := (quadCharSign_prime_eval D hD hp).1.mpr hdvd
  have hval (s : ℝ) : localUnitaryWhittaker χ n p e s = 1 := by
    rw [localUnitaryWhittaker_def, Finset.sum_eq_single 0 (fun j _ hj0 ↦ by
      rw [map_pow, hχp, zero_pow hj0, Int.cast_zero, zero_mul, zero_mul])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)]; simp
  have hder : deriv (localUnitaryWhittaker χ n p e) 0 = 0 := by
    rw [show localUnitaryWhittaker χ n p e = fun _ ↦ 1 from funext hval, deriv_const]
  refine ⟨hval, hder, ?_⟩
  rw [localWhittakerLogDeriv_eq_deriv_div hp.pos,
    show analyticLocalDensity (p : ℝ) (localWeightWhittakerPoly D hD n p e) =
      localUnitaryWhittaker χ n p e from
      funext (analyticLocalDensity_localWeightWhittakerPoly D hD n hp e), hder, zero_div]

/-- **Split Prime Local Whittaker Derivative and `v_p(m)` Logarithmic-Derivative Law**:
for every `-D < 0` (`1 ≤ D`), split prime `p` (`quadChar D hD p = 1`), and `m ≥ 1` with
`e = m.factorization p`, proves exact weight-`1` formulas (`W_p(0) = e + 1`,
`W'_p(0) = -(e (e + 1) / 2) log p`, `localWhittakerLogDeriv = -(e / 2) log p`) and higher-weight
(`1 ≤ n`) closed geometric formulas with `W_p(0) > 0` and strict negativity for `1 ≤ e`. -/
theorem localWeightWhittaker_split_deriv_and_logDeriv {D : ℕ} (hD1 : 1 ≤ D)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {p m : ℕ} (hp : p.Prime)
    (hsplit : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1) (hm : 1 ≤ m) :
    let χ := quadCharSign D hD
    let e := m.factorization p
    (localUnitaryWhittaker χ 0 p e 0 = (e : ℝ) + 1 ∧
      deriv (localUnitaryWhittaker χ 0 p e) 0 =
        -((e : ℝ) * ((e : ℝ) + 1) / 2) * Real.log (p : ℝ) ∧
      localWhittakerLogDeriv p (localWeightWhittakerPoly D hD 0 p e) =
        -((e : ℝ) / 2) * Real.log (p : ℝ)) ∧
    ∀ {n : ℕ}, 1 ≤ n →
      let q : ℝ := (p : ℝ) ^ n
      0 < localUnitaryWhittaker χ n p e 0 ∧
        (q - 1) * localUnitaryWhittaker χ n p e 0 = q ^ (e + 1) - 1 ∧
        (q - 1) ^ 2 * deriv (localUnitaryWhittaker χ n p e) 0 =
          -Real.log (p : ℝ) * ((e : ℝ) * q ^ (e + 2) - ((e : ℝ) + 1) * q ^ (e + 1) + q) ∧
        localWhittakerLogDeriv p (localWeightWhittakerPoly D hD n p e) =
          deriv (localUnitaryWhittaker χ n p e) 0 / localUnitaryWhittaker χ n p e 0 ∧
        (1 ≤ e → localWhittakerLogDeriv p (localWeightWhittakerPoly D hD n p e) < 0) := by
  have _hD_nz : NeZero D := ⟨Nat.ne_of_gt hD1⟩; have _hm_nz : NeZero m := ⟨Nat.ne_of_gt hm⟩
  set χ := quadCharSign D hD; set e := m.factorization p
  have hχp : χ p = 1 := (quadCharSign_prime_eval D hD hp).2.1.mpr hsplit
  have hfun (n : ℕ) : analyticLocalDensity (p : ℝ) (localWeightWhittakerPoly D hD n p e) =
      localUnitaryWhittaker χ n p e :=
    funext (analyticLocalDensity_localWeightWhittakerPoly D hD n hp e)
  have hw0 : localUnitaryWhittaker χ 0 p e 0 = (e : ℝ) + 1 := by
    rw [localUnitaryWhittaker_r0_split _ hχp]; push_cast; rfl
  have hd0 : deriv (localUnitaryWhittaker χ 0 p e) 0 =
      -((e : ℝ) * ((e : ℝ) + 1) / 2) * Real.log (p : ℝ) := by
    have hsum : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (j : ℝ) =
        (k : ℝ) * ((k : ℝ) + 1) / 2 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have h1 := (localUnitaryWhittaker_geom_closed χ 0 hp.pos e hχp).2.1
    simp only [Int.cast_one, pow_zero, mul_one, one_pow] at h1; rw [h1, hsum]; ring
  have hld0 : localWhittakerLogDeriv p (localWeightWhittakerPoly D hD 0 p e) =
      -((e : ℝ) / 2) * Real.log (p : ℝ) := by
    rw [localWhittakerLogDeriv_eq_deriv_div hp.pos, hfun 0, hd0, hw0]
    field_simp [(by positivity : (e : ℝ) + 1 ≠ 0)]
  refine ⟨⟨hw0, hd0, hld0⟩, fun {n} hn ↦ ?_⟩
  set q : ℝ := (p : ℝ) ^ n
  have hq2 : (2 : ℝ) ≤ q := (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p).trans
    (le_self_pow₀ (by exact_mod_cast hp.one_le) (by omega))
  have hg := localUnitaryWhittaker_geom_closed χ n hp.pos e hχp
  simp only [Int.cast_one, one_mul] at hg
  have hpos : 0 < localUnitaryWhittaker χ n p e 0 := by
    rw [hg.1]
    exact Finset.sum_pos (fun j _ ↦ pow_pos (by linarith) j)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hld_n : localWhittakerLogDeriv p (localWeightWhittakerPoly D hD n p e) =
      deriv (localUnitaryWhittaker χ n p e) 0 / localUnitaryWhittaker χ n p e 0 := by
    rw [localWhittakerLogDeriv_eq_deriv_div hp.pos, hfun n]
  refine ⟨hpos, by linarith [hg.2.2.1],
    by rw [show (q - 1) ^ 2 = (1 - q) ^ 2 by ring, hg.2.2.2]; ring, hld_n, fun he1 ↦ ?_⟩
  rw [hld_n]; refine div_neg_of_neg_of_pos ?_ hpos; rw [hg.2.1]
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hle := Finset.single_le_sum (f := fun j : ℕ ↦ (j : ℝ) * q ^ j)
    (fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (pow_nonneg (by linarith) j))
    (Finset.mem_range.mpr (by omega : 1 < e + 1))
  simp only [Nat.cast_one, pow_one, one_mul] at hle; nlinarith

/-- **Inert Prime Local Whittaker Derivative and `v_p(m)` Logarithmic-Derivative Law**:
for `-D < 0` (`1 ≤ D`), inert prime `p` (`quadChar D hD p = -1`), and `m ≥ 1` with
`e = v_p(m)`, proves weight-`1` odd/even laws (`W_p(0) = 0`, `W'_p(0) = (t+1) log p` for
`e = 2 t + 1`; `W_p(0) = 1`, `W'_p(0) = -t log p`, `localWhittakerLogDeriv = -(e/2) log p` for
`e = 2 t`) and general weight-`k = n + 1` alternating geometric formulas. -/
theorem localWeightWhittaker_inert_deriv_and_logDeriv {D : ℕ} (hD1 : 1 ≤ D)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {p m : ℕ} (hp : p.Prime)
    (hinert : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1) (hm : 1 ≤ m) :
    let χ := quadCharSign D hD
    let e := m.factorization p
    (∀ {t : ℕ}, e = 2 * t + 1 →
      localUnitaryWhittaker χ 0 p e 0 = 0 ∧
        deriv (localUnitaryWhittaker χ 0 p e) 0 = ((t + 1 : ℕ) : ℝ) * Real.log (p : ℝ) ∧
        0 < deriv (localUnitaryWhittaker χ 0 p e) 0) ∧
    (∀ {t : ℕ}, e = 2 * t →
      localUnitaryWhittaker χ 0 p e 0 = 1 ∧
        deriv (localUnitaryWhittaker χ 0 p e) 0 = -(t : ℝ) * Real.log (p : ℝ) ∧
        localWhittakerLogDeriv p (localWeightWhittakerPoly D hD 0 p e) =
          -((e : ℝ) / 2) * Real.log (p : ℝ)) ∧
    ∀ n : ℕ,
      let q : ℝ := (p : ℝ) ^ n
      (q + 1) * localUnitaryWhittaker χ n p e 0 = 1 - (-q) ^ (e + 1) ∧
        (q + 1) ^ 2 * deriv (localUnitaryWhittaker χ n p e) 0 =
          -Real.log (p : ℝ) * (-q - ((e : ℝ) + 1) * (-q) ^ (e + 1) +
            (e : ℝ) * (-q) ^ (e + 2)) := by
  have _hD_nz : NeZero D := ⟨Nat.ne_of_gt hD1⟩; have _hm_nz : NeZero m := ⟨Nat.ne_of_gt hm⟩
  set χ := quadCharSign D hD; set e := m.factorization p
  have hχp : χ p = -1 := (quadCharSign_prime_eval D hD hp).2.2.mpr hinert
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hall (n : ℕ) :
      let q : ℝ := (p : ℝ) ^ n
      (q + 1) * localUnitaryWhittaker χ n p e 0 = 1 - (-q) ^ (e + 1) ∧
        (q + 1) ^ 2 * deriv (localUnitaryWhittaker χ n p e) 0 =
          -Real.log (p : ℝ) * (-q - ((e : ℝ) + 1) * (-q) ^ (e + 1) +
            (e : ℝ) * (-q) ^ (e + 2)) := by
    have hg := localUnitaryWhittaker_geom_closed χ n hp.pos e hχp
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hg
    exact ⟨by rw [show (p : ℝ) ^ n + 1 = 1 - -((p : ℝ) ^ n) by ring, hg.2.2.1],
      by rw [show ((p : ℝ) ^ n + 1) ^ 2 = (1 - -((p : ℝ) ^ n)) ^ 2 by ring, hg.2.2.2]⟩
  refine ⟨fun {t} ht ↦ ?_, fun {t} ht ↦ ?_, hall⟩
  · have hwd : deriv (localUnitaryWhittaker χ 0 p e) 0 =
        ((t + 1 : ℕ) : ℝ) * Real.log (p : ℝ) :=
      ht ▸ deriv_localUnitaryWhittaker_r0_inert_odd _ hp.pos hχp t
    exact ⟨localUnitaryWhittaker_r0_inert_odd _ hχp ⟨t, ht⟩, hwd, by rw [hwd]; positivity⟩
  · have hw1 : localUnitaryWhittaker χ 0 p e 0 = 1 :=
      localUnitaryWhittaker_r0_inert_even _ hχp (ht ▸ even_two_mul t)
    have h0 := (hall 0).2; rw [pow_zero, ht] at h0
    rw [show (-1 : ℝ) ^ (2 * t + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
      show (-1 : ℝ) ^ (2 * t + 2) = 1 by
        rw [show 2 * t + 2 = 2 * (t + 1) by omega, pow_mul]; norm_num] at h0
    have hd_ev : deriv (localUnitaryWhittaker χ 0 p e) 0 = -(t : ℝ) * Real.log (p : ℝ) := by
      rw [ht]; push_cast at h0; linarith
    refine ⟨hw1, hd_ev, ?_⟩
    rw [localWhittakerLogDeriv_eq_deriv_div hp.pos,
      show analyticLocalDensity (p : ℝ) (localWeightWhittakerPoly D hD 0 p e) =
        localUnitaryWhittaker χ 0 p e from
        funext (analyticLocalDensity_localWeightWhittakerPoly D hD 0 hp e),
      hd_ev, hw1, div_one, ht]; push_cast; ring

/-- **Unified All-Prime `v_p(m)` Local Whittaker Trichotomy**:
for `-D < 0` (`1 ≤ D`), prime `p`, `m ≥ 1`, and weight `k = n + 1`, classifies `E'_p(0, m)`
across ramified, split, and inert primes. -/
theorem localWeightWhittaker_all_primes_trichotomy {D : ℕ} (hD1 : 1 ≤ D)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    let χ := quadCharSign D hD
    let e := m.factorization p
    (p ∣ D ∧ deriv (localUnitaryWhittaker χ n p e) 0 = 0 ∧
        localWhittakerLogDeriv p (localWeightWhittakerPoly D hD n p e) = 0) ∨
      (¬ p ∣ D ∧ χ p = 1 ∧
        localWhittakerLogDeriv p (localWeightWhittakerPoly D hD 0 p e) =
          -((e : ℝ) / 2) * Real.log (p : ℝ) ∧
        (1 ≤ n → localWhittakerLogDeriv p (localWeightWhittakerPoly D hD n p e) =
          deriv (localUnitaryWhittaker χ n p e) 0 / localUnitaryWhittaker χ n p e 0)) ∨
      (¬ p ∣ D ∧ χ p = -1 ∧
        (((p : ℝ) ^ n + 1) * localUnitaryWhittaker χ n p e 0 =
          1 - (-(p : ℝ) ^ n) ^ (e + 1)) ∧
        (Odd e → deriv (localUnitaryWhittaker χ 0 p e) 0 =
          (((e + 1) / 2 : ℕ) : ℝ) * Real.log (p : ℝ))) := by
  rcases quadChar_prime_trichotomy hD hp with hdvd | ⟨hndvd, hsplit⟩ | ⟨hndvd, hinert⟩
  · have hram := localWeightWhittaker_ramified_deriv_and_logDeriv hD1 hD n hp hdvd hm
    exact Or.inl ⟨hdvd, hram.2.1, hram.2.2⟩
  · have hsp := localWeightWhittaker_split_deriv_and_logDeriv hD1 hD hp hsplit hm
    exact Or.inr (Or.inl ⟨hndvd, (quadCharSign_prime_eval D hD hp).2.1.mpr hsplit,
      hsp.1.2.2, fun hn ↦ (hsp.2 hn).2.2.2.1⟩)
  · have hin := localWeightWhittaker_inert_deriv_and_logDeriv hD1 hD hp hinert hm
    refine Or.inr (Or.inr ⟨hndvd, (quadCharSign_prime_eval D hD hp).2.2.mpr hinert,
      (hin.2.2 n).1, fun ⟨t, ht⟩ ↦ ?_⟩)
    rw [(hin.1 ht).2.1, ht, show (2 * t + 1 + 1) / 2 = t + 1 by omega]

end QuadraticLocalWhittakerDeriv

/-! ### 5. Weight-`k = n + 1` Central Derivative `E'_k(τ, 0; χ_{-D})` and `(L'/L)(0, χ_{-D})` -/

section CentralEisensteinDerivSeries

/-- Weight-`k = n + 1` incoherent Siegel–Eisenstein central-derivative constant term
`-(1/2) * Re(logDeriv (volFactorA D hD (n + 1)) 0)`, connecting `E'_{n+1}(τ, 0; χ_{-D})` to
`(L'/L)(-n, χ_{-D}^{n+1})` and (at `n = 0`) to `L'(0, χ_{-D}) / L(0, χ_{-D})`. -/
@[expose]
def incoherentEisensteinConstTerm (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (n : ℕ) : ℝ :=
  -(1 / 2 : ℝ) * (logDeriv (_root_.UnitaryShimura.volFactorA D hD (n + 1)) 0).re

/-- **Unconditional Weight-`k = n + 1` Constant-Term `L'/L` Formula**:
for `-D < 0` (`1 ≤ D`) and `n : ℕ` (`k = n + 1`), evaluates `incoherentEisensteinConstTerm`
in terms of `Re((L'/L)(-n, χ_{-D}^{n+1}))`, `H_n - γ`, `log(4π / D)`, and `log D`. -/
theorem incoherentEisensteinConstTerm_eq_logDeriv_unitaryLFunc {D : ℕ} (hD1 : 1 ≤ D)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    incoherentEisensteinConstTerm D hD n =
      (logDeriv (_root_.UnitaryShimura.unitaryLFunc D hD (n + 1)) (-(n : ℂ))).re +
        (1 / 2 : ℝ) * ((harmonic n : ℝ) - Real.eulerMascheroniConstant) -
        (1 / 2 : ℝ) * Real.log (4 * Real.pi / (D : ℝ)) -
        (((-1 : ℝ) ^ (n + 1)) / 2) * Real.log (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  have hld := _root_.UnitaryShimura.logDeriv_volFactorA_zero D hD (k := n + 1) (Nat.succ_pos n)
  rw [Nat.cast_add, Nat.cast_one, show (1 : ℂ) - ((n : ℂ) + 1) = -(n : ℂ) by ring,
    ← Complex.digamma_def, Complex.digamma_nat_add_one n,
    show (4 * (Real.pi : ℂ) / (D : ℂ)) = ((4 * Real.pi / (D : ℝ) : ℝ) : ℂ) by
      push_cast; rfl,
    show (D : ℂ) = ((D : ℝ) : ℂ) by norm_cast,
    ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 4 * Real.pi / (D : ℝ)),
    ← Complex.ofReal_log hDpos.le] at hld
  have hre := congrArg Complex.re hld
  rw [show ((-1 : ℂ) ^ (n + 1)) = (((-1 : ℝ) ^ (n + 1) : ℝ) : ℂ) by push_cast; rfl,
    show (harmonic n : ℂ) = (((harmonic n : ℝ) : ℝ) : ℂ) by norm_cast] at hre
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, neg_zero] at hre
  rw [incoherentEisensteinConstTerm, hre]; ring

/-- **Unconditional Weight-`1` Constant-Term `L'(0, χ_{-D}) / L(0, χ_{-D})` Identity,
Chowla–Selberg / Colmez Matching, and Siegel-Free Effective Bound**:
relates `incoherentEisensteinConstTerm D hD 0` (`1 ≤ D`) unconditionally to
`Re((L'/L)(0, χ_{-D}))`, `-Re((L'/L)(1, χ_{-D}))`, `volConstC1`, `chowlaSelbergLogPeriod`,
and `effectiveQuadLogDerivBound D`. -/
theorem incoherentEisensteinConstTerm_weightOne_eq {D : ℕ} (hD1 : 1 ≤ D)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    incoherentEisensteinConstTerm D hD 0 =
        (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 0).re -
          (1 / 2 : ℝ) * Real.eulerMascheroniConstant -
          (1 / 2 : ℝ) * Real.log (4 * Real.pi) + Real.log (D : ℝ) ∧
      incoherentEisensteinConstTerm D hD 0 =
        -(logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re +
          (1 / 2 : ℝ) * Real.eulerMascheroniConstant + (1 / 2 : ℝ) * Real.log Real.pi ∧
      incoherentEisensteinConstTerm D hD 0 =
        -_root_.UnitaryShimura.volConstC1 D hD - (1 / 2 : ℝ) * Real.eulerMascheroniConstant -
          (1 / 2 : ℝ) * Real.log (4 * Real.pi) + (1 / 2 : ℝ) * Real.log (D : ℝ) ∧
      incoherentEisensteinConstTerm D hD 0 =
        chowlaSelbergLogPeriod D hD - (1 / 2 : ℝ) * Real.eulerMascheroniConstant -
          Real.log (2 * Real.sqrt Real.pi / Real.sqrt (D : ℝ)) ∧
      |incoherentEisensteinConstTerm D hD 0 -
          ((1 / 2 : ℝ) * Real.eulerMascheroniConstant + (1 / 2 : ℝ) * Real.log Real.pi)| ≤
        effectiveQuadLogDerivBound D := by
  intro _instNZ
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  have hπne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : incoherentEisensteinConstTerm D hD 0 =
      (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 0).re -
        (1 / 2 : ℝ) * Real.eulerMascheroniConstant -
        (1 / 2 : ℝ) * Real.log (4 * Real.pi) + Real.log (D : ℝ) := by
    have hgen := incoherentEisensteinConstTerm_eq_logDeriv_unitaryLFunc hD1 hD 0
    rw [show _root_.UnitaryShimura.unitaryLFunc D hD 1 =
        (_root_.UnitaryShimura.quadChar D hD).LFunction from
        funext (_root_.UnitaryShimura.unitaryLFunc_odd D hD odd_one),
      Nat.cast_zero, neg_zero, harmonic_zero, Rat.cast_zero, zero_sub,
      Real.log_div (by positivity) hDpos.ne'] at hgen; norm_num at hgen ⊢; linarith
  have h2 : incoherentEisensteinConstTerm D hD 0 =
      -(logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re +
        (1 / 2 : ℝ) * Real.eulerMascheroniConstant + (1 / 2 : ℝ) * Real.log Real.pi := by
    let L := (_root_.UnitaryShimura.quadChar D hD).LFunction
    have hΓ : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
      have hre := congrArg Complex.re h; simp at hre
      linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    have hLne : L 1 ≠ 0 := fun h ↦ by
      have hp := _root_.UnitaryShimura.quadChar_LFunction_pos D hD (x := 1) le_rfl
      have hre := congrArg Complex.re h; simp [L] at hp hre; linarith [hp.1]
    have hdL := DirichletCharacter.differentiable_LFunction
      (_root_.UnitaryShimura.quadChar_ne_one D hD) 1
    have hdG : DifferentiableAt ℂ (fun s ↦ Complex.Gamma (s + 1)) 0 :=
      DifferentiableAt.fun_comp' (0 : ℂ)
        (Complex.differentiableAt_Gamma _ (by simpa using hΓ)) (by fun_prop)
    have hdL2 : DifferentiableAt ℂ (fun s ↦ L (2 * s + 1)) 0 :=
      DifferentiableAt.fun_comp' (0 : ℂ) (by simpa [L] using hdL) (by fun_prop)
    have hdπ : DifferentiableAt ℂ (fun s : ℂ ↦ (Real.pi : ℂ) ^ (s + 1)) 0 :=
      (by fun_prop : DifferentiableAt ℂ (fun s : ℂ ↦ s + 1) 0).const_cpow (Or.inl hπne)
    have hDcp : (D : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    have hπcp : (Real.pi : ℂ) ^ ((0 : ℂ) + 1) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hπne)
    have hdir : logDeriv (_root_.UnitaryShimura.volFactorA D hD 1) 0 =
        Complex.digamma 1 + 2 * logDeriv L 1 - Complex.log Real.pi := by
      rw [show _root_.UnitaryShimura.volFactorA D hD 1 =
            fun s ↦ ((D : ℂ) ^ ((1 : ℂ) / 2) * Complex.Gamma (s + 1) * L (2 * s + 1)) /
              ((2 : ℂ) ^ (1 : ℕ) * (Real.pi : ℂ) ^ (s + 1)) from funext fun s ↦ by
            rw [_root_.UnitaryShimura.volFactorA_def,
              _root_.UnitaryShimura.unitaryLFunc_odd D hD odd_one]; simp [L],
        logDeriv_fun_div (f := fun s ↦ (D : ℂ) ^ ((1 : ℂ) / 2) * Complex.Gamma (s + 1) *
            L (2 * s + 1))
          (g := fun s ↦ (2 : ℂ) ^ (1 : ℕ) * (Real.pi : ℂ) ^ (s + 1)) 0
          (mul_ne_zero (mul_ne_zero hDcp (Complex.Gamma_ne_zero (by simpa using hΓ)))
            (by simpa using hLne))
          (mul_ne_zero (pow_ne_zero _ (by norm_num)) hπcp)
          (((differentiableAt_const _).mul hdG).mul hdL2) ((differentiableAt_const _).mul hdπ),
        logDeriv_fun_mul (f := fun s ↦ (D : ℂ) ^ ((1 : ℂ) / 2) * Complex.Gamma (s + 1))
          (g := fun s ↦ L (2 * s + 1)) 0
          (mul_ne_zero hDcp (Complex.Gamma_ne_zero (by simpa using hΓ))) (by simpa using hLne)
          ((differentiableAt_const _).mul hdG) hdL2,
        logDeriv_const_mul 0 _ hDcp, logDeriv_const_mul 0 _ (pow_ne_zero _ (by norm_num)),
        logDeriv_fun_comp (f := Complex.Gamma) (g := fun s : ℂ ↦ s + 1) (x := (0 : ℂ))
          (Complex.differentiableAt_Gamma _ (by simpa using hΓ)) (by fun_prop),
        (hasDerivAt_id' (0 : ℂ) |>.add_const (1 : ℂ)).deriv, mul_one, zero_add,
        logDeriv_fun_comp (f := L) (g := fun s : ℂ ↦ 2 * s + 1) (x := (0 : ℂ))
          (by simpa [L] using hdL) (by fun_prop),
        (((hasDerivAt_id' (0 : ℂ)).const_mul 2).add_const 1).deriv, mul_zero, zero_add,
        logDeriv_apply (f := fun s : ℂ ↦ (Real.pi : ℂ) ^ (s + 1)),
        (((hasDerivAt_id' (0 : ℂ)).add_const 1).const_cpow (Or.inl hπne)).deriv,
        ← Complex.digamma_def]
      field_simp [hπcp]
    have hre := congrArg Complex.re hdir
    rw [Complex.digamma_one, ← Complex.ofReal_log Real.pi_pos.le] at hre
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, zero_mul, sub_zero] at hre
    rw [incoherentEisensteinConstTerm, hre]; ring
  refine ⟨h1, h2, by rw [h1, _root_.UnitaryShimura.volConstC1_eq D hD]; ring,
    by rw [h2, chowlaSelbergLogPeriod_def D hD,
        Real.log_div (by positivity) (Real.sqrt_pos.mpr hDpos).ne',
        Real.log_div (by positivity) (Real.sqrt_pos.mpr hDpos).ne',
        Real.log_mul (by norm_num) Real.pi_ne_zero,
        Real.log_mul (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne',
        Real.log_sqrt Real.pi_pos.le]; ring, ?_⟩
  rw [h2, show -(logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re +
      (1 / 2 : ℝ) * Real.eulerMascheroniConstant + (1 / 2 : ℝ) * Real.log Real.pi -
      ((1 / 2 : ℝ) * Real.eulerMascheroniConstant + (1 / 2 : ℝ) * Real.log Real.pi) =
      -(logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re by ring, abs_neg]
  exact (norm_logDeriv_quadChar_one_le hD).2

/-- **Unconditional Weight-`2` Constant-Term Identity**: connects `incoherentEisensteinConstTerm`
at `k = 2` (`n = 1`) to `(ζ'/ζ)(-1)` and `volConstC0 D hD 2`. -/
theorem incoherentEisensteinConstTerm_weightTwo_eq {D : ℕ} (hD1 : 1 ≤ D)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    incoherentEisensteinConstTerm D hD 1 =
        (logDeriv riemannZeta (-1)).re + (1 / 2 : ℝ) * (1 - Real.eulerMascheroniConstant) -
          (1 / 2 : ℝ) * Real.log (4 * Real.pi) ∧
      incoherentEisensteinConstTerm D hD 0 + incoherentEisensteinConstTerm D hD 1 =
        (1 / 2 : ℝ) - (1 / 2 : ℝ) * _root_.UnitaryShimura.volConstC0 D hD 2 +
          (logDeriv riemannZeta (-1)).re := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  have hgen := incoherentEisensteinConstTerm_eq_logDeriv_unitaryLFunc hD1 hD 1
  rw [show _root_.UnitaryShimura.unitaryLFunc D hD 2 = riemannZeta from
      funext (_root_.UnitaryShimura.unitaryLFunc_even D hD even_two),
    Nat.cast_one, show (harmonic 1 : ℝ) = 1 by simp [harmonic],
    Real.log_div (by positivity) hDpos.ne'] at hgen
  refine ⟨by norm_num at hgen ⊢; linarith, ?_⟩
  have hsum := _root_.UnitaryShimura.logDeriv_volFactorA_one_add_two D hD
  rw [incoherentEisensteinConstTerm, incoherentEisensteinConstTerm]; linarith

private lemma abs_deriv_eisensteinDivisorWhittaker_le_pow (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n m : ℕ) :
    |deriv (eisensteinDivisorWhittaker (quadCharSign D hD) n m) 0| ≤ (m : ℝ) ^ (n + 2) := by
  rw [(hasDerivAt_eisensteinDivisorWhittaker_zero (quadCharSign D hD) n m).deriv, abs_neg]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (m : ℝ) ^ (n + 1)) fun d hd ↦ ?_).trans ?_)
    · have hd1 := Nat.pos_of_mem_divisors hd
      have hdm := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd)
      have hχ1 : |(quadCharSign D hD d : ℝ)| ≤ 1 := by
        rcases quadCharSign_trichotomy D hD d with h | h | h <;> rw [h] <;> norm_num
      have hlog : |Real.log (d : ℝ)| ≤ (m : ℝ) := by
        rw [abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hd1))]
        linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hd1),
          show (d : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hdm]
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ n), pow_succ]
      exact mul_le_mul ((mul_le_mul hχ1 (pow_le_pow_left₀ (Nat.cast_nonneg d)
        (Nat.cast_le.mpr hdm) n) (by positivity) zero_le_one).trans_eq (one_mul _))
        hlog (abs_nonneg _) (by positivity)
    · rw [Finset.sum_const, nsmul_eq_mul,
        show (m : ℝ) ^ (n + 2) = (m : ℝ) * (m : ℝ) ^ (n + 1) by rw [pow_succ']]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_le_card fun d hd ↦ Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
          (Nat.dvd_of_mem_divisors hd)⟩).trans (by simp)

private lemma qSeriesHol_analytic_ied {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    Function.Periodic (qSeriesHol a ∘ UpperHalfPlane.ofComplex) 1 ∧
      MDiff (qSeriesHol a) ∧ UpperHalfPlane.IsBoundedAtImInfty (qSeriesHol a) ∧
      ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 (qSeriesHol a)).coeff m = a m := by
  have hO : a =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ r)) :=
    Asymptotics.isBigO_iff.mpr ⟨max C 0, eventually_atTop.mpr ⟨1, fun m hm ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (ha m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩⟩
  have hsum (τ : ℍ) :
      HasSum (fun m : ℕ ↦ a m • Function.Periodic.qParam 1 τ ^ m) (qSeriesHol a τ) := by
    change HasSum _ (∑' m : ℕ, a m * Function.Periodic.qParam 1 τ ^ m)
    exact (((summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 r one_pos hO).summable
      τ.2).congr fun m ↦ by simp [iteratedDerivWithin_zero, Function.Periodic.qParam]).hasSum
  have hper : Function.Periodic (qSeriesHol a ∘ UpperHalfPlane.ofComplex) 1 := fun z ↦ by
    change qSeriesHol a (ofComplex (z + 1)) = qSeriesHol a (ofComplex z)
    by_cases hz : 0 < z.im
    · rw [ofComplex_apply_of_im_pos hz,
        ofComplex_apply_of_im_pos (show 0 < (z + 1).im by simpa using hz)]
      exact tsum_congr fun m ↦ by
        rw [show Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z by
          simp [Function.Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]]
    · rw [ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (show (z + 1).im ≤ 0 by simpa using not_lt.mp hz)]
  have hmd : MDiff (qSeriesHol a) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine ((summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 r one_pos
      hO).differentiableOn isOpen_upperHalfPlaneSet fun m _ _ ↦ by
        rw [show (a m • iteratedDerivWithin 0 (fun s ↦
          Complex.exp (2 * Real.pi * Complex.I * s / (1 : ℝ)) ^ m) upperHalfPlaneSet) =
          fun w : ℂ ↦ a m * Complex.exp (2 * Real.pi * Complex.I * w) ^ m from
          funext fun w ↦ by simp [iteratedDerivWithin_zero, smul_eq_mul]]; fun_prop).congr
      fun z hz ↦ by
        rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]
        exact tsum_congr fun m ↦ by simp [iteratedDerivWithin_zero, Function.Periodic.qParam]
  have hbdd := isBoundedAtImInfty_of_hasSum_qExpansion one_pos hsum
  have han := analyticAt_cuspFunction_zero one_pos hper hmd hbdd
  exact ⟨hper, hmd, hbdd, fun m ↦ by
    simpa [FormalMultilinearSeries.coeff_ofScalars] using congrArg
      (fun p ↦ FormalMultilinearSeries.coeff p m)
      ((hasFPowerSeriesOnBall_cuspFunction one_pos han
        (hasSum_qExpansion one_pos hper hmd hbdd)).hasFPowerSeriesAt.eq_formalMultilinearSeries
        (hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt)⟩

/-- Holomorphic part of the weight-`k = n + 1` incoherent Siegel–Eisenstein central derivative
`E'_{n+1}(τ, 0; χ_{-D})` on `ℍ`. -/
@[expose]
def incoherentEisensteinDerivHolSeries (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (n : ℕ) : ℍ → ℂ :=
  qSeriesHol fun m ↦
    if m = 0 then (incoherentEisensteinConstTerm D hD n : ℂ)
    else ((deriv (eisensteinDivisorWhittaker (quadCharSign D hD) n m) 0 : ℝ) : ℂ)

/-- Full non-holomorphic central derivative `E'_{n+1}(τ, 0; χ_{-D})` on `ℍ` of weight
`k = n + 1` and quadratic character `χ_{-D}`. -/
@[expose]
def incoherentEisensteinDerivSeries (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (n : ℕ) (archWeight : ℕ → ℝ) (τ : ℍ) : ℂ :=
  incoherentEisensteinDerivHolSeries D hD n τ -
    kudlaGreenFourierSeries (fun m ↦ (archWeight m : ℂ)) τ

/-- **Analyticity, `q`-Expansion, Horizontal Fourier Modes, and Non-Holomorphicity of
`E'_{n+1}(τ, 0; χ_{-D})`**: for `-D < 0` (`1 ≤ D`), weight `k = n + 1`, and polynomial-growth
archimedean weight `|archWeight m| ≤ C * m ^ r`, proves holomorphicity and `q`-expansion of the
holomorphic part, continuity, `i∞` limit, horizontal Fourier modes, and `¬ MDiff`. -/
theorem incoherentEisensteinDerivSeries_analytic_and_fourier {D : ℕ} (hD1 : 1 ≤ D)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) (archWeight : ℕ → ℝ)
    {C : ℝ} {r : ℕ} (harch : ∀ m ≥ 1, |archWeight m| ≤ C * (m : ℝ) ^ r) :
    let E_hol := incoherentEisensteinDerivHolSeries D hD n
    let E_full := incoherentEisensteinDerivSeries D hD n archWeight
    Function.Periodic (E_hol ∘ UpperHalfPlane.ofComplex) 1 ∧
      MDiff E_hol ∧ UpperHalfPlane.IsBoundedAtImInfty E_hol ∧
      (UpperHalfPlane.qExpansion 1 E_hol).coeff 0 = (incoherentEisensteinConstTerm D hD n : ℂ) ∧
      (∀ m ≥ 1, (UpperHalfPlane.qExpansion 1 E_hol).coeff m =
        ((deriv (eisensteinDivisorWhittaker (quadCharSign D hD) n m) 0 : ℝ) : ℂ)) ∧
      (∀ m ≥ 1, (UpperHalfPlane.qExpansion 1 E_hol).coeff m =
        ((deriv (nonArchWhittakerProd m.primeFactors
          (fun p ↦ localWeightWhittakerPoly D hD n p (m.factorization p))) 0 : ℝ) : ℂ)) ∧
      Continuous E_full ∧
      Tendsto E_full UpperHalfPlane.atImInfty
        (𝓝 (incoherentEisensteinConstTerm D hD n : ℂ)) ∧
      (∀ m ≥ 1, ∀ y > 0, horizFourierCoeff 1 E_full m y =
        ((deriv (eisensteinDivisorWhittaker (quadCharSign D hD) n m) 0 : ℝ) : ℂ) -
          (archWeight m : ℂ) * ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
            expIntegralOne (4 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ)) ∧
      (∀ m ≥ 1, Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 E_full m y) atTop
        (𝓝 ((deriv (eisensteinDivisorWhittaker (quadCharSign D hD) n m) 0 : ℝ) : ℂ))) ∧
      ((∃ m ≥ 1, archWeight m ≠ 0) → ¬ MDiff E_full) := by
  have _hD_nz : NeZero D := ⟨Nat.ne_of_gt hD1⟩
  have hpkg : Function.Periodic (incoherentEisensteinDerivHolSeries D hD n ∘
        UpperHalfPlane.ofComplex) 1 ∧
      MDiff (incoherentEisensteinDerivHolSeries D hD n) ∧
      UpperHalfPlane.IsBoundedAtImInfty (incoherentEisensteinDerivHolSeries D hD n) ∧
      ∀ m : ℕ, (UpperHalfPlane.qExpansion 1
          (incoherentEisensteinDerivHolSeries D hD n)).coeff m =
        if m = 0 then (incoherentEisensteinConstTerm D hD n : ℂ)
        else ((deriv (eisensteinDivisorWhittaker (quadCharSign D hD) n m) 0 : ℝ) : ℂ) :=
    qSeriesHol_analytic_ied (C := 1) (r := n + 2) fun m hm ↦ by
      simp only [Nat.ne_of_gt hm, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact abs_deriv_eisensteinDivisorWhittaker_le_pow D hD n m
  have haC : ∀ m ≥ 1, ‖(-(archWeight m) : ℂ)‖ ≤ C * (m : ℝ) ^ r := fun m hm ↦ by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact harch m hm
  have hfull : incoherentEisensteinDerivSeries D hD n archWeight =
      incoherentEisensteinDerivHolSeries D hD n +
        kudlaGreenFourierSeries (fun m ↦ (-(archWeight m) : ℂ)) := funext fun τ ↦ by
    have hneg : kudlaGreenFourierSeries (fun m ↦ (-(archWeight m) : ℂ)) τ =
        -kudlaGreenFourierSeries (fun m ↦ (archWeight m : ℂ)) τ := by
      simpa [Pi.smul_apply] using kudlaGreenFourierSeries_smul (-1 : ℂ)
        (fun m ↦ (archWeight m : ℂ)) τ
    change incoherentEisensteinDerivHolSeries D hD n τ - _ = _
    rw [Pi.add_apply, hneg, sub_eq_add_neg]
  have hc0 : (UpperHalfPlane.qExpansion 1 (incoherentEisensteinDerivHolSeries D hD n)).coeff 0 =
      (incoherentEisensteinConstTerm D hD n : ℂ) := by simpa using hpkg.2.2.2 0
  have hcm (m : ℕ) (hm : 1 ≤ m) :
      (UpperHalfPlane.qExpansion 1 (incoherentEisensteinDerivHolSeries D hD n)).coeff m =
        ((deriv (eisensteinDivisorWhittaker (quadCharSign D hD) n m) 0 : ℝ) : ℂ) := by
    simpa [Nat.ne_of_gt hm] using hpkg.2.2.2 m
  refine ⟨hpkg.1, hpkg.2.1, hpkg.2.2.1, hc0, hcm, fun m hm ↦ by
    rw [hcm m hm, show nonArchWhittakerProd m.primeFactors
        (fun p ↦ localWeightWhittakerPoly D hD n p (m.factorization p)) =
      eisensteinDivisorWhittaker (quadCharSign D hD) n m from
      funext (nonArchWhittakerProd_localWeightWhittakerPoly D hD n hm)],
    hfull ▸ hpkg.2.1.continuous.add (continuous_kudlaGreenFourierSeries haC),
    by rw [hfull]
       have ht := tendsto_atImInfty_add_kudlaGreenFourierSeries hpkg.1 hpkg.2.1 hpkg.2.2.1 haC
       rwa [hc0] at ht,
    fun m hm y hy ↦ by
      rw [hfull]
      have hf := horizFourierCoeff_add_kudlaGreenFourierSeries hpkg.1 hpkg.2.1 hpkg.2.2.1 haC hm hy
      rw [hcm m hm, neg_mul, ← sub_eq_add_neg] at hf; exact hf,
    fun m hm ↦ by
      rw [hfull]
      have ht := tendsto_horizFourierCoeff_add_kudlaGreenFourierSeries
        hpkg.1 hpkg.2.1 hpkg.2.2.1 haC hm
      rwa [hcm m hm] at ht,
    fun ⟨m, hm, hne⟩ ↦ hfull ▸ not_mdiff_add_kudlaGreenFourierSeries hpkg.2.1 haC
      ⟨m, hm, neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hne)⟩⟩

/-- **Weight-`1` `Diff(m)` Trichotomy and `(L'/L)(0, χ_{-D})` Constant-Term Certificate for
`E'_1(τ, 0; χ_{-D})`**: combines the `m = 0` `(L'/L)(0, χ_{-D})` constant term with singleton
`Diff(m) = {p₀}` evaluation and two-prime `|Diff(m)| ≥ 2` vanishing. -/
theorem incoherentEisensteinDerivSeries_weightOne_diff_trichotomy {D : ℕ} (hD1 : 1 ≤ D)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    let χ := quadCharSign D hD
    let E_hol := incoherentEisensteinDerivHolSeries D hD 0
    (UpperHalfPlane.qExpansion 1 E_hol).coeff 0 =
        (((logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 0).re -
          (1 / 2 : ℝ) * Real.eulerMascheroniConstant -
          (1 / 2 : ℝ) * Real.log (4 * Real.pi) + Real.log (D : ℝ) : ℝ) : ℂ) ∧
      (∀ {m p₀ t : ℕ}, 1 ≤ m → incoherentDiffSet χ m = {p₀} →
        m.factorization p₀ = 2 * t + 1 →
        (UpperHalfPlane.qExpansion 1 E_hol).coeff m =
          ((((t + 1 : ℕ) : ℝ) * Real.log (p₀ : ℝ) *
            ∏ q ∈ (m.primeFactors.erase p₀).filter (fun q ↦ χ q = 1),
              ((m.factorization q + 1 : ℕ) : ℝ) : ℝ) : ℂ)) ∧
      (∀ {m p₁ p₂ : ℕ}, 1 ≤ m → p₁ ∈ incoherentDiffSet χ m →
        p₂ ∈ incoherentDiffSet χ m → p₁ ≠ p₂ →
        (UpperHalfPlane.qExpansion 1 E_hol).coeff m = 0) := by
  intro _instNZ
  have hser := incoherentEisensteinDerivSeries_analytic_and_fourier hD1 hD 0 0 (C := 0) (r := 0)
    fun _ _ ↦ by simp
  refine ⟨by rw [hser.2.2.2.1, (incoherentEisensteinConstTerm_weightOne_eq hD1 hD).1],
    fun hm hdiff hval ↦ by
      rw [hser.2.2.2.2.1 _ hm, deriv_eisensteinDivisorWhittaker_r0_single_diff _
        (quadCharSign_trichotomy D hD) hm hdiff hval],
    fun hm hp₁ hp₂ hne ↦ by
      rw [hser.2.2.2.2.1 _ hm, deriv_eisensteinDivisorWhittaker_r0_two_diff _ hm hp₁ hp₂ hne,
        Complex.ofReal_zero]⟩

end CentralEisensteinDerivSeries

/-! ### 6. Closed Concrete Non-Vacuity Witnesses and Drop-One Sharpness Tests -/

section ConcreteWitnesses

/-- Concrete witness 1: rank-`2` single-inert collapse (`S = {3, 5}`, `10 log 3` + strict Green
increase), two-inert vanishing (`S = {3, 7}`), and coherent split log-derivative (`S = {5, 13}`). -/
private example :
    let P_inc : ℕ → Polynomial ℝ := fun p ↦
      if p = 3 then inertRank2DensityPoly 3 1 2 else splitRank2DensityPoly 5 0 1
    let P_two : ℕ → Polynomial ℝ := fun p ↦ inertRank2DensityPoly (p : ℝ) 0 1
    let P_coh : ℕ → Polynomial ℝ := fun p ↦ splitRank2DensityPoly (p : ℝ) 0 1
    globalEisensteinCoeff {3, 5} P_inc (fun _ ↦ 1) 0 = 0 ∧
      deriv (globalEisensteinCoeff {3, 5} P_inc (fun _ ↦ 1)) 0 = 10 * Real.log 3 ∧
      10 * Real.log 3 < incoherentEisensteinArithDeriv {3, 5} P_inc (fun _ ↦ 1) 1 1 1 ∧
      deriv (globalEisensteinCoeff {3, 7} P_two (fun _ ↦ 1)) 0 = 0 ∧
      deriv (globalEisensteinCoeff {5, 13} P_coh (archGammaWhittaker (4 * Real.pi))) 0 /
          globalEisensteinCoeff {5, 13} P_coh (archGammaWhittaker (4 * Real.pi)) 0 =
        kudlaArchZetaConstTerm (4 * Real.pi) -
          (1 / 2 : ℝ) * Real.log 5 - (1 / 2 : ℝ) * Real.log 13 := by
  let P_inc : ℕ → Polynomial ℝ := fun p ↦
    if p = 3 then inertRank2DensityPoly 3 1 2 else splitRank2DensityPoly 5 0 1
  let P_two : ℕ → Polynomial ℝ := fun p ↦ inertRank2DensityPoly (p : ℝ) 0 1
  let P_coh : ℕ → Polynomial ℝ := fun p ↦ splitRank2DensityPoly (p : ℝ) 0 1
  have hval0 : globalEisensteinCoeff {3, 5} P_inc (fun _ ↦ 1) 0 = 0 := by
    let d_inc : ℕ → ℕ := fun p ↦ if p = 3 then 3 else 1
    let ε_inc : ℕ → ℤ := fun p ↦ if p = 3 then -1 else 1
    refine globalEisensteinCoeff_zero_of_incoherent_sign {3, 5} P_inc (fun _ ↦ 1)
      d_inc ε_inc 1 0 (by decide) (fun p hp ↦ ?_) (fun _ ↦ by simp)
      (by rw [Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)]; norm_num [ε_inc])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simpa [P_inc, d_inc, ε_inc] using
        satisfiesScaledFE_inertRank2DensityPoly 3 (by decide : 1 ≤ 2)
    · simpa [P_inc, d_inc, ε_inc] using
        satisfiesScaledFE_splitRank2DensityPoly 5 (by decide : 0 ≤ 1)
  have hderiv35 : deriv (globalEisensteinCoeff {3, 5} P_inc (fun _ ↦ 1)) 0 = 10 * Real.log 3 := by
    have h := incoherentEisensteinArithDeriv_rank2_single_inert_succ {3, 5} P_inc (fun _ ↦ 1)
      0 1 1 (by decide) (differentiableAt_const (1 : ℝ))
      (by simp : (3 : ℕ) ∈ ({3, 5} : Finset ℕ)) 1 (by simp [P_inc])
    have her : ({3, 5} : Finset ℕ).erase 3 = {5} := by decide
    have hkr : krInertMult 3 1 = 5 := by decide
    have h5 : (P_inc 5).eval 1 = 2 := by
      have : P_inc 5 = splitRank2DensityPoly 5 0 1 := by simp [P_inc]
      rw [this, eval_one_splitRank2DensityPoly]; norm_num
    rw [incoherentEisensteinArithDeriv_zero_green, her, Finset.prod_singleton, hkr, h5] at h
    norm_num at h; linarith
  have hgreen : 10 * Real.log 3 <
      incoherentEisensteinArithDeriv {3, 5} P_inc (fun _ ↦ 1) 1 1 1 := by
    rw [incoherentEisensteinArithDeriv_def, hderiv35, one_mul]
    linarith [expIntegralOne_pos (by positivity : 0 < 4 * Real.pi * ((1 : ℕ) : ℝ) * 1)]
  have htwo : deriv (globalEisensteinCoeff {3, 7} P_two (fun _ ↦ 1)) 0 = 0 :=
    deriv_globalEisensteinCoeff_two_nonArch_zeros {3, 7} P_two (fun _ ↦ 1) (by decide)
      (differentiableAt_const (1 : ℝ)) (p₁ := 3) (p₂ := 7) (by simp) (by simp) (by decide)
      (eval_one_inertRank2DensityPoly_odd 3 (by decide) ⟨0, rfl⟩)
      (eval_one_inertRank2DensityPoly_odd 7 (by decide) ⟨0, rfl⟩)
  have hcoh :
      deriv (globalEisensteinCoeff {5, 13} P_coh (archGammaWhittaker (4 * Real.pi))) 0 /
          globalEisensteinCoeff {5, 13} P_coh (archGammaWhittaker (4 * Real.pi)) 0 =
        kudlaArchZetaConstTerm (4 * Real.pi) -
          (1 / 2 : ℝ) * Real.log 5 - (1 / 2 : ℝ) * Real.log 13 := by
    have hα : 0 < 4 * Real.pi := by positivity
    have hlog := logDeriv_globalEisensteinCoeff_eq_arch_add_nonArch {5, 13} P_coh
      (archGammaWhittaker (4 * Real.pi)) (by decide)
      (hasDerivAt_archGammaWhittaker_zero hα).differentiableAt (by simp)
      fun p _ ↦ (eval_one_splitRank2DensityPoly_pos (Nat.cast_nonneg p) 0 1).ne'
    have hloc (p : ℕ) :
        localWhittakerLogDeriv p (P_coh p) = -(1 / 2 : ℝ) * Real.log (p : ℝ) := by
      have hne := (eval_one_splitRank2DensityPoly_pos (Nat.cast_nonneg p) 0 1).ne'
      rw [localWhittakerLogDeriv_def, show P_coh p = splitRank2DensityPoly (p : ℝ) 0 1 from rfl,
        eval_one_deriv_splitRank2DensityPoly (p : ℝ) (by decide)]
      field_simp [hne]; norm_num
    rw [hlog, archGammaWhittaker_zero, div_one, deriv_archGammaWhittaker_zero hα,
      Finset.sum_pair (by decide : (5 : ℕ) ≠ 13), hloc 5, hloc 13]; ring
  exact ⟨hval0, hderiv35, hgreen, htwo, hcoh⟩

/-- Concrete witness 2 and drop-one sharpness test (`D = 3`, `ℚ(√-3)`): certifies ramified
(`p = 3`), split (`p = 7`), and inert (`p = 2`, odd `e = 1` vs even `e = 2` sharpness flip) local
Whittaker log-derivatives, `qExpansion` coeff at `m = 2`, Siegel-free constant-term bound, and
strict non-holomorphicity `¬ MDiff`. -/
private example :
    let hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
    localWhittakerLogDeriv 3 (localWeightWhittakerPoly 3 hD3 0 3 1) = 0 ∧
      localWhittakerLogDeriv 7 (localWeightWhittakerPoly 3 hD3 0 7 1) =
        -(1 / 2 : ℝ) * Real.log 7 ∧
      deriv (localUnitaryWhittaker (quadCharSign 3 hD3) 0 2 1) 0 = Real.log 2 ∧
      localWhittakerLogDeriv 2 (localWeightWhittakerPoly 3 hD3 0 2 2) = -Real.log 2 ∧
      localUnitaryWhittaker (quadCharSign 3 hD3) 0 2 2 0 ≠ 0 ∧
      deriv (localUnitaryWhittaker (quadCharSign 3 hD3) 0 2 2) 0 < 0 ∧
      ((UpperHalfPlane.qExpansion 1 (incoherentEisensteinDerivHolSeries 3 hD3 0)).coeff 2) =
        (Real.log 2 : ℂ) ∧
      |incoherentEisensteinConstTerm 3 hD3 0 -
          ((1 / 2 : ℝ) * Real.eulerMascheroniConstant + (1 / 2 : ℝ) * Real.log Real.pi)| ≤
        effectiveQuadLogDerivBound 3 ∧
      ¬ MDiff (incoherentEisensteinDerivSeries 3 hD3 0 (fun _ ↦ 1)) := by
  let hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
  have hram := localWeightWhittaker_ramified_deriv_and_logDeriv (by decide) hD3 0
    Nat.prime_three (dvd_refl 3) (m := 3) (by decide)
  have hsp := localWeightWhittaker_split_deriv_and_logDeriv (by decide) hD3
    (by decide : Nat.Prime 7) quadChar_three_split_at_seven.2 (m := 7) (by decide)
  have hin2 := localWeightWhittaker_inert_deriv_and_logDeriv (by decide) hD3
    Nat.prime_two quadChar_three_inert_at_two.2 (m := 2) (by decide)
  have hin4 := localWeightWhittaker_inert_deriv_and_logDeriv (by decide) hD3
    Nat.prime_two quadChar_three_inert_at_two.2 (m := 4) (by decide)
  have hf3 : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self Nat.prime_three
  have hf7 : (7 : ℕ).factorization 7 = 1 := Nat.Prime.factorization_self (by decide : Nat.Prime 7)
  have hf2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  have hf4 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]; simp
  have hser := incoherentEisensteinDerivSeries_analytic_and_fourier (by decide) hD3 0 (fun _ ↦ 1)
    (C := 1) (r := 0) fun _ _ ↦ by simp
  have hd2 : deriv (localUnitaryWhittaker (quadCharSign 3 hD3) 0 2 1) 0 = Real.log 2 := by
    have h := (hin2.1 (t := 0) hf2).2.1; rw [hf2] at h; simpa using h
  have h2_eq : deriv (eisensteinDivisorWhittaker (quadCharSign 3 hD3) 0 2) 0 = Real.log 2 := by
    have hfun : eisensteinDivisorWhittaker (quadCharSign 3 hD3) 0 (2 ^ 1) =
        localUnitaryWhittaker (quadCharSign 3 hD3) 0 2 1 :=
      funext fun s ↦ eisensteinDivisorWhittaker_prime_pow _ 0 Nat.prime_two 1 s
    rw [pow_one] at hfun; rw [hfun, hd2]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨by simpa [hf3] using hram.2.2, by simpa [hf7] using hsp.1.2.2, hd2,
    by have h := (hin4.2.1 (t := 1) hf4).2.2; rw [hf4] at h; norm_num at h; exact h,
    by have h := (hin4.2.1 (t := 1) hf4).1; rw [hf4] at h; rw [h]; exact one_ne_zero,
    by have h := (hin4.2.1 (t := 1) hf4).2.1; rw [hf4] at h; rw [h]; push_cast; linarith,
    by rw [hser.2.2.2.2.1 2 (by decide), h2_eq],
    (incoherentEisensteinConstTerm_weightOne_eq (by decide) hD3).2.2.2.2,
    hser.2.2.2.2.2.2.2.2.2.2 ⟨1, le_rfl, one_ne_zero⟩⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.IncoherentEisensteinDeriv
