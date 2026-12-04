/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.GrossZagierHeight.HeegnerHeightPair
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.NumberTheory.LSeries.Deriv

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gross–Zagier Rankin–Selberg L-Derivative Kernel and Height–Derivative Formula

This module develops the textbook Gross–Zagier (1986, Chapters IV–V) weight-2 Rankin–Selberg
L-series, holomorphic projection kernel coefficients, finite-rank Petersson spectral coordinate
extraction, nonvanishing criterion, and Kolyvagin rank-1 bridge, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weight-2 Rankin–Selberg L-series `L(f, χ, s)` and forced central vanishing**: Defines the
   imprimitive level-`N` quadratic L-series `levelKroneckerL D N s = L_N(s, χ_D)`, the Hadamard
   product series `rankinSelbergHadamard a r s = ∑_{n ≥ 1} a(n) r(n) n^{-s}`, the full weight-2
   Rankin–Selberg L-function `rankinSelbergL D N a r s = L_N(2s - 1, χ_D) * D(a, r, s)`,
   `heegnerRootNumber`, `HasFuncEqSign`, and the archimedean factor `rsGammaFactor`. Proves
   abscissa bounds, holomorphicity and termwise/product-rule differentiation via Mathlib's
   `LSeries`, that `HeegnerHypothesis D N` forces `heegnerRootNumber D N = -1`, central vanishing
   `L(1) = 0`, and `Λ'(1) = γ(1) L'(1)`.
2. **Holomorphic projection and kernel Fourier coefficients `c_m(D, A)` (Ch. IV, §§4–5)**:
   Defines `twistedKroneckerSum`, `gzArchProjectionTerm`, and `gzKernelCoeff`, proving the exact
   calculus identity `deriv (twistedKroneckerSum D m) 0 = -gzFiniteHeightTerm D m` for `(m, D) = 1`,
   the distinct ramified-prime derivative `deriv (twistedKroneckerSum D (p^v)) 0 = -(v/2) log p`
   for `χ_D(p) = 0`, the closed Legendre-`Q_0` formula `gzArchProjectionTerm D m n =
   log (1 + m |D| / n)`, the three-term Legendre recurrence `legendreQ_recurrence` for `s > 1`,
   and the finite-plus-archimedean decomposition of `gzKernelCoeff`.
3. **Finite-rank spectral carrier and Petersson orthogonality**: Over any real inner product space
   `V` with Petersson projection `peterssonProj` and bilinear height pairing
   `ntPair : W →ₗ[ℝ] W →ₗ[ℝ] ℝ`, proves orthogonality of distinct self-adjoint eigenvectors and
   isotypic height components, Pythagorean height decomposition, spectral expansion of
   `⟨y, T_m y⟩_NT`, and exact Petersson coordinate extraction.
4. **Finite-rank Petersson coordinate extraction for the Gross–Zagier formula and Kolyvagin
   rank-1 bridge**: Defines `gzConst D = u_K^2 √|D| / (8 π^2)` and `gzKernelVec`, and proves
   `gross_zagier_height_formula`, `gross_zagier_height_formula_of_coeff_match` (via a separating
   family of linear functionals `ℓ : κ → (V →ₗ[ℝ] ℝ)`), and
   `gross_zagier_height_formula_of_hecke_match` (from `⟨y, T_m y⟩_NT = ℓ_m(Φ_χ)`), making explicit
   that the kernel identity and constant `gzConst D` are assumed inputs while coordinate extraction
   and nonvanishing equivalence are deduced. Proves the coupled Kolyvagin–Gross–Zagier rank-1
   bridge (`HasDerivAt L (Lderiv : ℂ) 1`) yielding `L(1) = 0`, `deriv L 1 ≠ 0`,
   `¬ IsOfFinAddOrder y`, and `Module.rank ℤ M = 1`.
5. **Closed `0`-binder finite-dimensional `EuclideanSpace` spectral-carrier realizations**
   motivated by levels `11` and `37` (exercising `gross_zagier_height_formula`,
   `gross_zagier_height_formula_of_coeff_match`, and `kolyvagin_gross_zagier_rank_one_criterion` on
   the non-free torsion group `ℤ × ZMod 2`), a ramified-vs-inert comparison at `D = -4`, and `4`
   sharp counterexamples.

## References

* B. H. Gross and D. B. Zagier, *Heegner points and derivatives of L-series*, Invent. Math.
  **84** (1986), no. 2, 225–320.
* V. A. Kolyvagin, *Euler systems*, in *The Grothendieck Festschrift, Vol. II*, Progr. Math.
  **87**, Birkhäuser Boston (1990), 435–483.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of
  the Mathematical Society of Japan **11**, Princeton University Press (1971).

## Tags

Gross-Zagier formula, Rankin-Selberg L-function, central derivative, Heegner points,
holomorphic projection, Petersson inner product, Kolyvagin rank one, Shimura variety
-/

open Finset Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace PaperLib.NumberTheory.ShimuraVariety.GrossZagierHeight

public noncomputable section GrossZagierFormula

/-! ### 1. Weight-2 Rankin–Selberg L-Series `L(f, χ, s)` and Forced Central Vanishing -/

/-- Level-`N` Euler-removed Kronecker character sequence
`n ↦ if Nat.Coprime n N then χ_D(n) else 0`. -/
@[expose] def coprimeKroneckerCoeff (D : ℤ) (N n : ℕ) : ℂ :=
  if Nat.Coprime n N then (kroneckerChar D n : ℂ) else 0

/-- Imprimitive level-`N` quadratic Dirichlet L-series
`L_N(s, χ_D) = ∑_{n ≥ 1, (n, N) = 1} χ_D(n) n^{-s}` (Gross–Zagier 1986, Ch. I, §4). -/
@[expose] def levelKroneckerL (D : ℤ) (N : ℕ) (s : ℂ) : ℂ :=
  LSeries (coprimeKroneckerCoeff D N) s

/-- Abscissa bound `abscissaOfAbsConv (coprimeKroneckerCoeff D N) ≤ 1`. -/
theorem abscissaOfAbsConv_coprimeKronecker_le (D : ℤ) (N : ℕ) :
    LSeries.abscissaOfAbsConv (coprimeKroneckerCoeff D N) ≤ ((1 : ℝ) : EReal) := by
  have hbound : ∃ C : ℝ, ∀ n ≠ 0, ‖coprimeKroneckerCoeff D N n‖ ≤ C * (n : ℝ) ^ (0 : ℝ) := by
    refine ⟨1, fun n _ => ?_⟩
    unfold coprimeKroneckerCoeff
    split_ifs
    · simp only [Real.rpow_zero, mul_one, Complex.norm_intCast]
      exact_mod_cast abs_kroneckerChar_le_one D n
    · simp
  simpa using LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow hbound

/-- Holomorphicity and derivative of `s ↦ L_N(2s - 1, χ_D)` for `1 < s.re`. -/
theorem hasDerivAt_levelKroneckerL {D : ℤ} {N : ℕ} {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (fun z => levelKroneckerL D N (2 * z - 1))
      (-2 * LSeries (LSeries.logMul (coprimeKroneckerCoeff D N)) (2 * s - 1)) s := by
  have hre : (1 : ℝ) < (2 * s - 1).re := by simp; linarith
  have habs : LSeries.abscissaOfAbsConv (coprimeKroneckerCoeff D N) < ((2 * s - 1).re : EReal) :=
    (abscissaOfAbsConv_coprimeKronecker_le D N).trans_lt (EReal.coe_lt_coe_iff.mpr hre)
  have hg : HasDerivAt (fun z : ℂ => 2 * z - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul (2 : ℂ)).sub_const (1 : ℂ)
  refine ((LSeries_hasDerivAt habs).comp s hg).congr_deriv ?_
  ring

/-- Pointwise (Hadamard) product sequence `n ↦ a(n) * r(n)`. -/
@[expose] def rankinSelbergCoeff (a r : ℕ → ℂ) (n : ℕ) : ℂ := a n * r n

/-- Hadamard Dirichlet series `D(a, r, s) = ∑_{n ≥ 1} a(n) r(n) n^{-s}` defined via Mathlib's
`LSeries`. -/
@[expose] def rankinSelbergHadamard (a r : ℕ → ℂ) (s : ℂ) : ℂ :=
  LSeries (rankinSelbergCoeff a r) s

/-- Weight-2 Rankin–Selberg L-function (Gross–Zagier 1986, Ch. I §4, Ch. IV §1):
`L(f, χ, s) = L_N(2s - 1, χ_D) * ∑_{n ≥ 1} a_f(n) r_χ(n) n^{-s}`. -/
@[expose] def rankinSelbergL (D : ℤ) (N : ℕ) (a r : ℕ → ℂ) (s : ℂ) : ℂ :=
  levelKroneckerL D N (2 * s - 1) * rankinSelbergHadamard a r s

/-- Polynomial growth `‖a n‖ ≤ C₁ n^α` and `‖r n‖ ≤ C₂ n^β` bounds the abscissa of absolute
convergence of the Hadamard series `D(a, r, s)` by `α + β + 1`. -/
theorem abscissaOfAbsConv_rankinSelberg_le {a r : ℕ → ℂ} {C₁ C₂ α β : ℝ}
    (ha : ∀ n ≠ 0, ‖a n‖ ≤ C₁ * (n : ℝ) ^ α)
    (hr : ∀ n ≠ 0, ‖r n‖ ≤ C₂ * (n : ℝ) ^ β) :
    LSeries.abscissaOfAbsConv (rankinSelbergCoeff a r) ≤ ((α + β + 1 : ℝ) : EReal) := by
  have hC₁ : 0 ≤ C₁ := by simpa using (norm_nonneg (a 1)).trans (ha 1 one_ne_zero)
  have hbound : ∃ C : ℝ, ∀ n ≠ 0, ‖rankinSelbergCoeff a r n‖ ≤ C * (n : ℝ) ^ (α + β) := by
    refine ⟨C₁ * C₂, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    calc ‖rankinSelbergCoeff a r n‖ = ‖a n‖ * ‖r n‖ := norm_mul _ _
      _ ≤ (C₁ * (n : ℝ) ^ α) * (C₂ * (n : ℝ) ^ β) :=
          mul_le_mul (ha n hn) (hr n hn) (norm_nonneg _)
            (mul_nonneg hC₁ (Real.rpow_nonneg hn_pos.le α))
      _ = (C₁ * C₂) * ((n : ℝ) ^ α * (n : ℝ) ^ β) := by ring
      _ = (C₁ * C₂) * (n : ℝ) ^ (α + β) := by rw [← Real.rpow_add hn_pos]
  simpa [add_assoc] using LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow hbound

/-- Absolute convergence and termwise derivative of the Hadamard Dirichlet series
`rankinSelbergHadamard a r` for `α + β + 1 < s.re`. -/
theorem hasDerivAt_rankinSelbergHadamard {a r : ℕ → ℂ} {C₁ C₂ α β : ℝ} {s : ℂ}
    (ha : ∀ n ≠ 0, ‖a n‖ ≤ C₁ * (n : ℝ) ^ α)
    (hr : ∀ n ≠ 0, ‖r n‖ ≤ C₂ * (n : ℝ) ^ β)
    (hs : α + β + 1 < s.re) :
    HasDerivAt (rankinSelbergHadamard a r)
      (-LSeries (LSeries.logMul (rankinSelbergCoeff a r)) s) s := by
  have habs : LSeries.abscissaOfAbsConv (rankinSelbergCoeff a r) < (s.re : EReal) :=
    (abscissaOfAbsConv_rankinSelberg_le ha hr).trans_lt (EReal.coe_lt_coe_iff.mpr hs)
  exact LSeries_hasDerivAt habs

/-- Explicit derivative identity
`deriv (rankinSelbergHadamard a r) s = -LSeries (logMul (rankinSelbergCoeff a r)) s`. -/
theorem deriv_rankinSelbergHadamard {a r : ℕ → ℂ} {C₁ C₂ α β : ℝ} {s : ℂ}
    (ha : ∀ n ≠ 0, ‖a n‖ ≤ C₁ * (n : ℝ) ^ α)
    (hr : ∀ n ≠ 0, ‖r n‖ ≤ C₂ * (n : ℝ) ^ β)
    (hs : α + β + 1 < s.re) :
    deriv (rankinSelbergHadamard a r) s =
      -LSeries (LSeries.logMul (rankinSelbergCoeff a r)) s :=
  (hasDerivAt_rankinSelbergHadamard ha hr hs).deriv

/-- Holomorphicity and product-rule derivative of the full weight-2 Rankin–Selberg L-function
`rankinSelbergL D N a r s = L_N(2s - 1, χ_D) * D(a, r, s)` for `1 < s.re` and
`α + β + 1 < s.re`. -/
theorem hasDerivAt_rankinSelbergL {D : ℤ} {N : ℕ} {a r : ℕ → ℂ} {C₁ C₂ α β : ℝ} {s : ℂ}
    (ha : ∀ n ≠ 0, ‖a n‖ ≤ C₁ * (n : ℝ) ^ α)
    (hr : ∀ n ≠ 0, ‖r n‖ ≤ C₂ * (n : ℝ) ^ β)
    (hs1 : 1 < s.re) (hs : α + β + 1 < s.re) :
    HasDerivAt (rankinSelbergL D N a r)
      ((-2 * LSeries (LSeries.logMul (coprimeKroneckerCoeff D N)) (2 * s - 1)) *
          rankinSelbergHadamard a r s +
        levelKroneckerL D N (2 * s - 1) *
          (-LSeries (LSeries.logMul (rankinSelbergCoeff a r)) s)) s :=
  (hasDerivAt_levelKroneckerL (D := D) (N := N) hs1).mul
    (hasDerivAt_rankinSelbergHadamard ha hr hs)

/-- Explicit derivative identity for `rankinSelbergL D N a r` in the half-plane of absolute
convergence (`1 < s.re` and `α + β + 1 < s.re`). -/
theorem deriv_rankinSelbergL {D : ℤ} {N : ℕ} {a r : ℕ → ℂ} {C₁ C₂ α β : ℝ} {s : ℂ}
    (ha : ∀ n ≠ 0, ‖a n‖ ≤ C₁ * (n : ℝ) ^ α)
    (hr : ∀ n ≠ 0, ‖r n‖ ≤ C₂ * (n : ℝ) ^ β)
    (hs1 : 1 < s.re) (hs : α + β + 1 < s.re) :
    deriv (rankinSelbergL D N a r) s =
      (-2 * LSeries (LSeries.logMul (coprimeKroneckerCoeff D N)) (2 * s - 1)) *
          rankinSelbergHadamard a r s +
        levelKroneckerL D N (2 * s - 1) *
          (-LSeries (LSeries.logMul (rankinSelbergCoeff a r)) s) :=
  (hasDerivAt_rankinSelbergL ha hr hs1 hs).deriv

/-- Global root number `w(f, χ) = χ_D(-N) = sign(D) * χ_D(N)` for a weight-2 newform of level `N`
base-changed to a quadratic field of discriminant `D`. -/
@[expose] def heegnerRootNumber (D : ℤ) (N : ℕ) : ℤ :=
  (if D < 0 then -1 else 1) * kroneckerChar D N

/-- Under `HeegnerHypothesis D N`, the global root number is strictly `-1`. -/
theorem heegnerRootNumber_eq_neg_one {D : ℤ} {N : ℕ} (hH : HeegnerHypothesis D N) :
    heegnerRootNumber D N = -1 := by
  unfold heegnerRootNumber
  rw [hH.kroneckerChar_level, mul_one]
  simp [hH.1.1]

/-- Functional equation predicate `Λ(2 - s) = ε * Λ(s)` centered at `s = 1`. -/
@[expose] def HasFuncEqSign (Λ : ℂ → ℂ) (ε : ℂ) : Prop :=
  ∀ s : ℂ, Λ (2 - s) = ε * Λ s

/-- Functional equation sign `-1` forces central vanishing `Λ(1) = 0`. -/
theorem central_vanishing_of_neg_one_sign {Λ : ℂ → ℂ} (hfe : HasFuncEqSign Λ (-1)) :
    Λ 1 = 0 := by
  have h1 := hfe 1
  have hsub : (2 : ℂ) - 1 = 1 := by norm_num
  rw [hsub] at h1
  have h2 : (2 : ℂ) * Λ 1 = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Under `HeegnerHypothesis D N`, any completed Rankin–Selberg L-function with root number
`heegnerRootNumber D N` vanishes at the central point `s = 1`. -/
theorem central_vanishing_of_heegner {D : ℤ} {N : ℕ} {Λ : ℂ → ℂ}
    (hH : HeegnerHypothesis D N)
    (hfe : HasFuncEqSign Λ (heegnerRootNumber D N : ℂ)) :
    Λ 1 = 0 := by
  rw [heegnerRootNumber_eq_neg_one hH, Int.cast_neg, Int.cast_one] at hfe
  exact central_vanishing_of_neg_one_sign hfe

/-- Evenness of the derivative `deriv Λ (2 - s) = deriv Λ s` for a differentiable function
satisfying `Λ(2 - s) = -Λ(s)`. -/
theorem deriv_funcEq_symm_of_neg_one {Λ : ℂ → ℂ} (hdiff : Differentiable ℂ Λ)
    (hfe : HasFuncEqSign Λ (-1)) (s : ℂ) :
    deriv Λ (2 - s) = deriv Λ s := by
  have hl : HasDerivAt (fun z : ℂ => Λ (2 - z)) (-deriv Λ (2 - s)) s := by
    have hsub : HasDerivAt (fun z : ℂ => (2 : ℂ) - z) (-1) s :=
      (hasDerivAt_id s).const_sub (2 : ℂ)
    have hc := (hdiff (2 - s)).hasDerivAt.comp s hsub
    rw [Function.comp_def, mul_neg_one] at hc
    exact hc
  have hr : HasDerivAt (fun z : ℂ => (-1 : ℂ) * Λ z) (-deriv Λ s) s := by
    simpa using (hdiff s).hasDerivAt.const_mul (-1 : ℂ)
  have heq : (fun z : ℂ => Λ (2 - z)) = (fun z : ℂ => (-1 : ℂ) * Λ z) := funext hfe
  rw [heq] at hl
  exact neg_inj.mp (hl.unique hr)

/-- Standard weight-2 Rankin–Selberg archimedean completion factor
`γ(D, N, s) = (|D| N)^s (2π)^{-2s} Γ(s)^2`. -/
@[expose] def rsGammaFactor (D : ℤ) (N : ℕ) (s : ℂ) : ℂ :=
  (((|D| : ℝ) * (N : ℝ) : ℝ) : ℂ) ^ s * (2 * (Real.pi : ℂ)) ^ (-2 * s) * (Complex.Gamma s) ^ 2

/-- Closed value `rsGammaFactor D N 1 = |D| N / (4 π^2)`. -/
theorem rsGammaFactor_at_one (D : ℤ) (N : ℕ) :
    rsGammaFactor D N 1 = (((|D| : ℝ) * (N : ℝ) : ℝ) : ℂ) / (4 * (Real.pi : ℂ) ^ 2) := by
  unfold rsGammaFactor
  rw [Complex.cpow_one, Complex.Gamma_one, one_pow, mul_one, mul_one,
    show (-2 : ℂ) = (-((2 : ℕ) : ℂ)) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  have hpi : (2 * (Real.pi : ℂ)) ^ 2 = 4 * (Real.pi : ℂ) ^ 2 := by ring
  rw [hpi, div_eq_mul_inv]

/-- Nonvanishing of `rsGammaFactor D N 1` whenever `D ≠ 0` and `0 < N`. -/
theorem rsGammaFactor_at_one_ne_zero {D : ℤ} {N : ℕ} (hD : D ≠ 0) (hN : 0 < N) :
    rsGammaFactor D N 1 ≠ 0 := by
  rw [rsGammaFactor_at_one]
  have hnum : (((|D| : ℝ) * (N : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (|D| : ℝ) * (N : ℝ) := by
      have h1 : (0 : ℝ) < (|D| : ℝ) := by exact_mod_cast abs_pos.mpr hD
      have h2 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact mul_pos h1 h2
    exact_mod_cast hpos.ne'
  have hden : (4 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)
  exact div_ne_zero hnum hden

/-- Central vanishing and derivative transfer for a completed L-function `Λ(s) = γ(s) L(s)` with
sign `-1` and `γ(1) ≠ 0`: forces `L(1) = 0` and `Λ'(1) = γ(1) * L'(1)`. -/
theorem central_vanishing_and_deriv_completed {γ L : ℂ → ℂ}
    (hγ1 : γ 1 ≠ 0) (hγd : DifferentiableAt ℂ γ 1) (hLd : DifferentiableAt ℂ L 1)
    (hfe : HasFuncEqSign (fun s => γ s * L s) (-1)) :
    L 1 = 0 ∧ deriv (fun s => γ s * L s) 1 = γ 1 * deriv L 1 := by
  have hΛ1 : γ 1 * L 1 = 0 := central_vanishing_of_neg_one_sign hfe
  have hL1 : L 1 = 0 := (mul_eq_zero.mp hΛ1).resolve_left hγ1
  refine ⟨hL1, ?_⟩
  have hprod := (hγd.hasDerivAt.fun_mul hLd.hasDerivAt).deriv
  simpa [hL1] using hprod

/-! ### 2. Explicit Holomorphic Projection and Kernel Fourier Coefficients (Ch. IV, §§4–5) -/

/-- Symmetric `s`-twisted Kronecker divisor sum
`σ̃_s(D, m) = ∑_{d ∣ m} χ_D(d) (d / (m / d))^{s / 2}` (Gross–Zagier 1986, Ch. IV, §4). For
`m ≥ 1` coprime to `D` (`χ_D(p) ≠ 0` for all `p ∣ m`), its `s = 0` derivative equals
`-gzFiniteHeightTerm D m`; at a ramified prime `p` (`χ_D(p) = 0`), `σ̃_s(D, p^v) = p^{-vs/2}` has
derivative `-(v / 2) log p` for all `v : ℕ`. -/
@[expose] def twistedKroneckerSum (D : ℤ) (m : ℕ) (s : ℝ) : ℝ :=
  ∑ d ∈ m.divisors, (kroneckerChar D d : ℝ) * ((d : ℝ) / ((m / d : ℕ) : ℝ)) ^ (s / 2)

/-- Evaluation `twistedKroneckerSum D m 0 = kroneckerDivisorSum D m`. -/
@[simp] theorem twistedKroneckerSum_zero (D : ℤ) (m : ℕ) :
    twistedKroneckerSum D m 0 = (kroneckerDivisorSum D m : ℝ) := by
  simp [twistedKroneckerSum, kroneckerDivisorSum]

/-- Coprime multiplicativity of `twistedKroneckerSum D m s`. -/
theorem twistedKroneckerSum_mul_coprime (D : ℤ) {m n : ℕ} (hcop : Nat.Coprime m n) (s : ℝ) :
    twistedKroneckerSum D (m * n) s =
      twistedKroneckerSum D m s * twistedKroneckerSum D n s := by
  rcases eq_or_ne m 0 with rfl | hm; · simp [twistedKroneckerSum]
  rcases eq_or_ne n 0 with rfl | hn; · simp [twistedKroneckerSum]
  unfold twistedKroneckerSum
  rw [sum_divisors_mul_coprime (R := ℝ) hm hn hcop
    (fun d e => (kroneckerChar D d : ℝ) * ((d : ℝ) / (e : ℝ)) ^ (s / 2)), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : (0 : ℝ) ≤ (a : ℝ) / ((m / a : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ (b : ℝ) / ((n / b : ℕ) : ℝ) := by positivity
  rw [kroneckerChar_mul]; push_cast; rw [← div_mul_div_comm, Real.mul_rpow h1 h2]; ring

private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f f' : ι → ℝ → ℝ) (x : ℝ) (hf : ∀ i ∈ S, HasDerivAt (f i) (f' i x) x) :
    HasDerivAt (fun t => ∏ i ∈ S, f i t)
      (∑ i ∈ S, (∏ j ∈ S.erase i, f j x) * f' i x) x := by
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = (fun t => f a t * ∏ i ∈ s, f i t) := by
      ext t; exact Finset.prod_insert ha
    rw [hfun]; refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, mul_comm (f' a x)]
    congr 1; refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := by rintro rfl; exact ha hi
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]; ring

private theorem sum_range_neg_one_pow_mul_sub (v : ℕ) :
    ∑ j ∈ Finset.range (v + 1), ((-1 : ℝ) ^ j) * ((j : ℝ) - (v : ℝ) / 2) =
      if Odd v then -(((v : ℝ) + 1) / 2) else 0 := by
  have hpair : ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j) * (j : ℝ) =
        if Even k then (k : ℝ) / 2 else -(((k : ℝ) + 1) / 2)) ∧
      (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j = if Even k then 1 else 0) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : Even k
      · rcases hk with ⟨m, rfl⟩
        have hne : ¬ Even (m + m + 1) := by
          rw [← two_mul]; exact Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
        have hev : Even (m + m) := ⟨m, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [Finset.sum_range_succ, ih.1]
          simp only [hev, hne, ↓reduceIte]
          rw [show m + m = 2 * m by omega, pow_succ, pow_mul]; norm_num; ring
        · rw [Finset.sum_range_succ, ih.2]
          simp only [hev, hne, ↓reduceIte]
          rw [show m + m = 2 * m by omega, pow_succ, pow_mul]; norm_num
      · rcases Nat.not_even_iff_odd.mp hk with ⟨m, rfl⟩
        have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
        refine ⟨?_, ?_⟩
        · rw [Finset.sum_range_succ, ih.1]
          simp only [hev, hk, ↓reduceIte]
          rw [pow_succ, pow_succ, pow_mul]; norm_num; ring
        · rw [Finset.sum_range_succ, ih.2]
          simp only [hev, hk, ↓reduceIte]
          rw [pow_succ, pow_succ, pow_mul]; norm_num
  have hsplit : ∑ j ∈ Finset.range (v + 1), ((-1 : ℝ) ^ j) * ((j : ℝ) - (v : ℝ) / 2) =
      (∑ j ∈ Finset.range (v + 1), ((-1 : ℝ) ^ j) * (j : ℝ)) -
        ((v : ℝ) / 2) * ∑ j ∈ Finset.range (v + 1), (-1 : ℝ) ^ j := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit, (hpair v).1, (hpair v).2]
  by_cases hv : Even v
  · simp [hv, Nat.not_odd_iff_even.mpr hv]
  · simp [hv, Nat.not_even_iff_odd.mp hv]

private theorem hasDerivAt_twistedKroneckerSum_prime_pow (D : ℤ) {p : ℕ} (hp : p.Prime)
    (v : ℕ) (hcop : kroneckerChar D p ≠ 0) :
    HasDerivAt (twistedKroneckerSum D (p ^ v)) (-gzLocalMult D p (p ^ v)) 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hfun : twistedKroneckerSum D (p ^ v) = fun s : ℝ =>
      ∑ j ∈ Finset.range (v + 1),
        (kroneckerChar D p : ℝ) ^ j * ((p : ℝ) ^ (2 * (j : ℝ) - (v : ℝ))) ^ (s / 2) := by
    ext s; unfold twistedKroneckerSum; rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjv : j ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Function.Embedding.coeFn_mk, kroneckerChar_pow, Nat.pow_div hjv hp.pos]
    push_cast; congr 2
    rw [← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_natCast (p : ℝ) (v - j),
      ← Real.rpow_sub hp_pos, Nat.cast_sub hjv]
    congr 1; ring
  rw [hfun]
  have hterm : ∀ j ∈ Finset.range (v + 1),
      HasDerivAt
        (fun s : ℝ => (kroneckerChar D p : ℝ) ^ j * ((p : ℝ) ^ (2 * (j : ℝ) - (v : ℝ))) ^ (s / 2))
        ((kroneckerChar D p : ℝ) ^ j * (((j : ℝ) - (v : ℝ) / 2) * Real.log (p : ℝ))) (0 : ℝ) := by
    intro j _
    have hbase : 0 < (p : ℝ) ^ (2 * (j : ℝ) - (v : ℝ)) := Real.rpow_pos_of_pos hp_pos _
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).div_const 2
    refine ((h1.const_rpow hbase).const_mul ((kroneckerChar D p : ℝ) ^ j)).congr_deriv ?_
    rw [zero_div, Real.rpow_zero, Real.log_rpow hp_pos]; ring
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  have hvfac : (p ^ v).factorization p = v := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
  rcases kroneckerChar_mem D p with hin | hram | hsp
  · rw [hin]; simp only [Int.cast_neg, Int.cast_one]
    have hfac : ∑ j ∈ Finset.range (v + 1),
        (-1 : ℝ) ^ j * (((j : ℝ) - (v : ℝ) / 2) * Real.log (p : ℝ)) =
        (∑ j ∈ Finset.range (v + 1), (-1 : ℝ) ^ j * ((j : ℝ) - (v : ℝ) / 2)) * Real.log p := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac, sum_range_neg_one_pow_mul_sub]
    split_ifs with hodd
    · have hodd' : Odd ((p ^ v).factorization p) := by rwa [hvfac]
      rw [gzLocalMult_of_odd hp hin hodd', hvfac]; ring
    · have hev' : Even ((p ^ v).factorization p) := by
        rw [hvfac]; exact Nat.not_odd_iff_even.mp hodd
      rw [zero_mul, gzLocalMult_eq_zero_of_even hev', neg_zero]
  · exact absurd hram hcop
  · rw [hsp, gzLocalMult_eq_zero_of_split hsp, neg_zero]
    simp only [Int.cast_one, one_pow, one_mul, ← Finset.sum_mul]
    have hsumj : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), (j : ℝ)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hzero : ∑ j ∈ Finset.range (v + 1), ((j : ℝ) - (v : ℝ) / 2) = 0 := by
      rw [Finset.sum_sub_distrib, hsumj v, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [hzero, zero_mul]

/-- Ramified-prime closed form of `twistedKroneckerSum`: when `p` is prime and `χ_D(p) = 0`,
only the `d = 1` divisor contributes, giving `σ̃_s(D, p^v) = p^{-v s / 2}`. -/
theorem twistedKroneckerSum_prime_pow_ramified {D : ℤ} {p : ℕ} (hp : p.Prime)
    (hram : kroneckerChar D p = 0) (v : ℕ) (s : ℝ) :
    twistedKroneckerSum D (p ^ v) s = (p : ℝ) ^ (-(v : ℝ) * s / 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  unfold twistedKroneckerSum
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_eq_single 0]
  · simp only [Function.Embedding.coeFn_mk, pow_zero, kroneckerChar_one, Int.cast_one,
      one_mul, Nat.div_one, Nat.cast_one, Nat.cast_pow, one_div]
    rw [← Real.rpow_natCast (p : ℝ) v, ← Real.rpow_neg hp_pos.le, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  · intro j _ hj0
    simp only [Function.Embedding.coeFn_mk, kroneckerChar_pow, hram, zero_pow hj0,
      Int.cast_zero, zero_mul]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos v)) h0

/-- Exact ramified-prime derivative law: when `p` is prime and `χ_D(p) = 0`,
`deriv (twistedKroneckerSum D (p ^ v)) 0 = -(v / 2) * log p` for every `v : ℕ` (both even and
odd), contrasting with the inert-prime multiplicity `gzLocalMult`. -/
theorem deriv_twistedKroneckerSum_prime_pow_ramified_at_zero {D : ℤ} {p : ℕ} (hp : p.Prime)
    (hram : kroneckerChar D p = 0) (v : ℕ) :
    deriv (twistedKroneckerSum D (p ^ v)) 0 = -((v : ℝ) / 2) * Real.log p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hfun : twistedKroneckerSum D (p ^ v) = fun s : ℝ => (p : ℝ) ^ (-(v : ℝ) * s / 2) :=
    funext (twistedKroneckerSum_prime_pow_ramified hp hram v)
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => -(v : ℝ) * s / 2) (-(v : ℝ) / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(v : ℝ))).div_const 2
  rw [(h1.const_rpow hp_pos).deriv]; simp; ring

/-- Exact Gross–Zagier Ch. IV §4 calculus identity: for `m ≥ 1` coprime to `|D|`
(`χ_D(p) ≠ 0` for every prime `p ∣ m`),
`deriv (twistedKroneckerSum D m) 0 = -gzFiniteHeightTerm D m`. -/
theorem deriv_twistedKroneckerSum_at_zero {D : ℤ} {m : ℕ} (hm : 0 < m)
    (hcop : ∀ p ∈ m.primeFactors, kroneckerChar D p ≠ 0) :
    deriv (twistedKroneckerSum D m) 0 = -gzFiniteHeightTerm D m := by
  have hm0 : m ≠ 0 := hm.ne'
  have hprod_fn : twistedKroneckerSum D m = fun s : ℝ =>
      ∏ p ∈ m.primeFactors, twistedKroneckerSum D (p ^ (m.factorization p)) s := by
    ext s; exact mult_eq_prod_primeFactors (f := fun n => twistedKroneckerSum D n s)
      (by simp [twistedKroneckerSum]) (fun _ _ h => twistedKroneckerSum_mul_coprime D h s) hm0
  have hderiv := hasDerivAt_finset_prod m.primeFactors
    (fun p s => twistedKroneckerSum D (p ^ m.factorization p) s)
    (fun p _ => -gzLocalMult D p (p ^ m.factorization p)) 0
    (fun p hp => hasDerivAt_twistedKroneckerSum_prime_pow D (Nat.prime_of_mem_primeFactors hp)
      (m.factorization p) (hcop p hp))
  rw [← hprod_fn] at hderiv; rw [hderiv.deriv, gzFiniteHeightTerm_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [gzLocalIntersection_eq]
  have hp_pr := Nat.prime_of_mem_primeFactors hp; have hdvd := Nat.ordProj_dvd m p
  have hpow_ne : p ^ m.factorization p ≠ 0 := pow_ne_zero _ hp_pr.ne_zero
  have hmult_eq : gzLocalMult D p (p ^ m.factorization p) = gzLocalMult D p m :=
    gzLocalMult_eq_of_factorization_eq (by
      rw [Nat.factorization_pow, Finsupp.smul_apply, hp_pr.factorization_self,
        smul_eq_mul, mul_one])
  have hrest : (∏ q ∈ m.primeFactors.erase p, twistedKroneckerSum D (q ^ m.factorization q) 0) =
      (kroneckerDivisorSum D (m / p ^ m.factorization p) : ℝ) := by
    simp only [twistedKroneckerSum_zero]
    have hdiv_ne : m / p ^ m.factorization p ≠ 0 :=
      Nat.div_ne_zero_iff.mpr ⟨hpow_ne, Nat.le_of_dvd hm hdvd⟩
    rw [kroneckerDivisorSum_eq_prod_primeFactors D hdiv_ne]; push_cast
    have hpf : (m / p ^ m.factorization p).primeFactors = m.primeFactors.erase p := by
      ext q; rw [Nat.mem_primeFactors, Finset.mem_erase, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hqd, _⟩
        exact ⟨fun h => Nat.not_dvd_ordCompl hp_pr hm0 (h ▸ hqd), hq,
          hqd.trans (Nat.div_dvd_of_dvd hdvd), hm0⟩
      · rintro ⟨hqp, hq, hqm, _⟩
        exact ⟨hq, (((Nat.coprime_primes hq hp_pr).mpr hqp).pow_right _).dvd_of_dvd_mul_left
          (by rwa [Nat.mul_div_cancel' hdvd]), hdiv_ne⟩
    rw [hpf]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp := (Finset.mem_erase.mp hq).1
    have hfacq : (m / p ^ m.factorization p).factorization q = m.factorization q := by
      rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, Nat.factorization_pow, Finsupp.smul_apply,
        hp_pr.factorization, Finsupp.single_eq_of_ne hqp, smul_zero, Nat.sub_zero]
    rw [hfacq]
  rw [hmult_eq, hrest]; ring

/-- Archimedean Legendre-`Q_0` holomorphic projection kernel term
`2 Q_0(1 + 2 n / (m |D|))` (Gross–Zagier 1986, Ch. IV, eq. (4.12)). -/
@[expose] def gzArchProjectionTerm (D : ℤ) (m n : ℕ) : ℝ :=
  2 * legendreQ 1 (1 + 2 * (n : ℝ) / ((m : ℝ) * (|D| : ℝ)))

/-- Closed logarithmic evaluation `gzArchProjectionTerm D m n = log (1 + m |D| / n)` for
`D ≠ 0` and `m, n > 0`. -/
theorem gzArchProjectionTerm_eq_log {D : ℤ} {m n : ℕ} (hD : D ≠ 0) (hm : 0 < m) (hn : 0 < n) :
    gzArchProjectionTerm D m n = Real.log (1 + ((m : ℝ) * (|D| : ℝ)) / (n : ℝ)) := by
  have hDm : (0 : ℝ) < (m : ℝ) * (|D| : ℝ) :=
    mul_pos (by exact_mod_cast hm) (by exact_mod_cast abs_pos.mpr hD)
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht : 1 < 1 + 2 * (n : ℝ) / ((m : ℝ) * (|D| : ℝ)) := by
    linarith [div_pos (mul_pos two_pos hn') hDm]
  rw [gzArchProjectionTerm, legendreQ_one ht]
  have hratio :
      (1 + 2 * (n : ℝ) / ((m : ℝ) * (|D| : ℝ)) + 1) /
        (1 + 2 * (n : ℝ) / ((m : ℝ) * (|D| : ℝ)) - 1) =
        1 + ((m : ℝ) * (|D| : ℝ)) / (n : ℝ) := by
    have hsub : 1 + 2 * (n : ℝ) / ((m : ℝ) * (|D| : ℝ)) - 1 =
        2 * (n : ℝ) / ((m : ℝ) * (|D| : ℝ)) := by ring
    rw [hsub]; field_simp [hDm.ne', hn'.ne']; ring
  rw [hratio]; ring

/-- Strict positivity of `gzArchProjectionTerm D m n` for `D ≠ 0` and `m, n > 0`. -/
theorem gzArchProjectionTerm_pos {D : ℤ} {m n : ℕ} (hD : D ≠ 0) (hm : 0 < m) (hn : 0 < n) :
    0 < gzArchProjectionTerm D m n := by
  rw [gzArchProjectionTerm_eq_log hD hm hn]
  have hDm : (0 : ℝ) < (m : ℝ) * (|D| : ℝ) :=
    mul_pos (by exact_mod_cast hm) (by exact_mod_cast abs_pos.mpr hD)
  exact Real.log_pos (by linarith [div_pos hDm (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn)])

/-- Holomorphic projection kernel Fourier coefficient `c_m(D, A)` decomposing into the inert-prime
finite Gross–Zagier sum `gzFiniteHeightTerm D m` plus an archimedean Green term `archTerm m`. -/
@[expose] def gzKernelCoeff (D : ℤ) (archTerm : ℕ → ℝ) (m : ℕ) : ℝ :=
  gzFiniteHeightTerm D m + archTerm m

/-- Explicit finite-plus-archimedean decomposition of `gzKernelCoeff`:
`c_m(D, A) = (∑_{p ∣ m} I_D(p, m)) + A(m)`. -/
theorem gzKernelCoeff_decomp (D : ℤ) (archTerm : ℕ → ℝ) (m : ℕ) :
    gzKernelCoeff D archTerm m =
      (∑ p ∈ m.primeFactors, gzLocalIntersection D p m) + archTerm m := rfl

/-- When `m ≥ 1` is coprime to `|D|`, `gzKernelCoeff` equals `-σ̃_0'(D, m) + archTerm m`. -/
theorem gzKernelCoeff_eq_neg_deriv_add {D : ℤ} (archTerm : ℕ → ℝ) {m : ℕ} (hm : 0 < m)
    (hcop : ∀ p ∈ m.primeFactors, kroneckerChar D p ≠ 0) :
    gzKernelCoeff D archTerm m = -deriv (twistedKroneckerSum D m) 0 + archTerm m := by
  rw [gzKernelCoeff, deriv_twistedKroneckerSum_at_zero hm hcop, neg_neg]

/-- General three-term Legendre recurrence for all real `s > 1` and `t > 1`:
`s * legendreQ (s + 1) t = (2 * s - 1) * t * legendreQ s t - (s - 1) * legendreQ (s - 1) t`. -/
theorem legendreQ_recurrence {s t : ℝ} (hs : 1 < s) (ht : 1 < t) :
    s * legendreQ (s + 1) t =
      (2 * s - 1) * t * legendreQ s t - (s - 1) * legendreQ (s - 1) t := by
  set sq : ℝ := Real.sqrt (t ^ 2 - 1)
  have hsq_sq : sq ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr (by nlinarith)
  have hbase : ∀ u : ℝ, 0 < t + sq * Real.cosh u := fun u => by
    linarith [mul_nonneg hsq_pos.le (Real.cosh_pos u).le]
  let H : ℝ → ℝ := fun u => sq * Real.sinh u * (t + sq * Real.cosh u) ^ (-s)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt H
      ((1 - s) * (t + sq * Real.cosh u) ^ (-(s - 1)) +
        (2 * s - 1) * t * (t + sq * Real.cosh u) ^ (-s) -
        s * (t + sq * Real.cosh u) ^ (-(s + 1))) u := by
    intro u _; set A : ℝ := t + sq * Real.cosh u; have hA : 0 < A := hbase u
    have h1 := (Real.hasDerivAt_sinh u).const_mul sq
    have h2 := ((Real.hasDerivAt_cosh u).const_mul sq).const_add t
    refine (h1.mul (h2.rpow_const (p := -s) (Or.inl hA.ne'))).congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq u
    have hch : sq * Real.cosh u = A - t := by ring
    have hsq_sinh : (sq * Real.sinh u) ^ 2 = (A - t) ^ 2 - sq ^ 2 := by rw [← hch]; nlinarith
    have hp1 : A ^ (-(s - 1)) = A ^ (-s - 1) * A ^ 2 := by
      rw [← Real.rpow_natCast A 2, ← Real.rpow_add hA]; congr 1; ring
    have hp2 : A ^ (-(s + 1)) = A ^ (-s - 1) := by congr 1; ring
    have hp3 : A ^ (-s) = A ^ (-s - 1) * A := by
      rw [← Real.rpow_add_one hA.ne']; congr 1; ring
    rw [hp1, hp2, hp3]
    have hmul_id : (sq * Real.cosh u) * (A ^ (-s - 1) * A) +
        (sq * Real.sinh u) * (sq * Real.sinh u * (-s) * A ^ (-s - 1)) =
        A ^ (-s - 1) * ((A - t) * A - s * ((A - t) ^ 2 - sq ^ 2)) := by
      rw [hch, ← hsq_sinh]; ring
    rw [hmul_id, hsq_sq]; ring
  have htend : Tendsto H atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u => (sq / 2) * (sq / 2) ^ (-s) * Real.exp ((1 - s) * u))
      ?_ ?_
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with u hu
      have hA := hbase u
      have hsinh_le : Real.sinh u ≤ Real.exp u / 2 := by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-u)]
      have hcosh : Real.exp u / 2 ≤ Real.cosh u := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
      have hAle : (sq / 2) * Real.exp u ≤ t + sq * Real.cosh u := by
        rw [show (sq / 2) * Real.exp u = sq * (Real.exp u / 2) by ring]
        linarith [mul_le_mul_of_nonneg_left hcosh hsq_pos.le]
      have hpow : (t + sq * Real.cosh u) ^ (-s) ≤ (sq / 2) ^ (-s) * Real.exp ((-s) * u) := by
        calc (t + sq * Real.cosh u) ^ (-s)
            ≤ ((sq / 2) * Real.exp u) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos (div_pos hsq_pos two_pos) (Real.exp_pos u))
                hAle (by linarith)
          _ = (sq / 2) ^ (-s) * Real.exp ((-s) * u) := by
              rw [Real.mul_rpow (div_pos hsq_pos two_pos).le (Real.exp_pos u).le,
                ← Real.exp_mul, mul_comm u (-s)]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hsq_pos.le (Real.sinh_nonneg_iff.mpr hu))
        (Real.rpow_nonneg hA.le _))]
      calc sq * Real.sinh u * (t + sq * Real.cosh u) ^ (-s)
          ≤ (sq * (Real.exp u / 2)) * ((sq / 2) ^ (-s) * Real.exp ((-s) * u)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsinh_le hsq_pos.le) hpow
              (Real.rpow_nonneg hA.le _) (by positivity)
        _ = (sq / 2) * (sq / 2) ^ (-s) * Real.exp ((1 - s) * u) := by
            rw [show (1 - s) * u = u + (-s) * u by ring, Real.exp_add]; ring
    · simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : 1 - s < 0) tendsto_id)).const_mul
        ((sq / 2) * (sq / 2) ^ (-s))
  have hi1 : IntegrableOn (fun u => (1 - s) * (t + sq * Real.cosh u) ^ (-(s - 1))) (Ioi 0) :=
    (integrableOn_legendreQ_integrand (by linarith : 0 < s - 1) ht).const_mul (1 - s)
  have hi2 : IntegrableOn (fun u => (2 * s - 1) * t * (t + sq * Real.cosh u) ^ (-s)) (Ioi 0) :=
    (integrableOn_legendreQ_integrand (by linarith : 0 < s) ht).const_mul ((2 * s - 1) * t)
  have hi3 : IntegrableOn (fun u => s * (t + sq * Real.cosh u) ^ (-(s + 1))) (Ioi 0) :=
    (integrableOn_legendreQ_integrand (by linarith : 0 < s + 1) ht).const_mul s
  have hi12 : IntegrableOn (fun u => (1 - s) * (t + sq * Real.cosh u) ^ (-(s - 1)) +
      (2 * s - 1) * t * (t + sq * Real.cosh u) ^ (-s)) (Ioi 0) := hi1.add hi2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hi12.sub hi3) htend
  rw [show H 0 = 0 by simp [H], sub_zero, integral_sub hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hftc
  rw [legendreQ_eq_integral, legendreQ_eq_integral, legendreQ_eq_integral]; linarith

/-! ### 3. Finite-Rank Hecke-Eigenform Spectral Carrier and Petersson Orthogonality -/

/-- Petersson-normalized eigenform projection `⟨Φ, f_i⟩ / ⟨f_i, f_i⟩` on a real inner product
space `V`. -/
@[expose] def peterssonProj {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : ι → V) (Φ : V) (i : ι) : ℝ :=
  ⟪Φ, f i⟫_ℝ / ⟪f i, f i⟫_ℝ

/-- Orthogonality of eigenforms with distinct eigenvalues under a Petersson-self-adjoint Hecke
operator `T`. -/
theorem inner_eq_zero_of_selfAdjoint_eigen_ne {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (T : V →ₗ[ℝ] V)
    (hsa : ∀ g h : V, ⟪T g, h⟫_ℝ = ⟪g, T h⟫_ℝ)
    {f₁ f₂ : V} {μ₁ μ₂ : ℝ} (h₁ : T f₁ = μ₁ • f₁) (h₂ : T f₂ = μ₂ • f₂) (hne : μ₁ ≠ μ₂) :
    ⟪f₁, f₂⟫_ℝ = 0 := by
  have heq : μ₁ * ⟪f₁, f₂⟫_ℝ = μ₂ * ⟪f₁, f₂⟫_ℝ := by
    calc μ₁ * ⟪f₁, f₂⟫_ℝ = ⟪μ₁ • f₁, f₂⟫_ℝ := by rw [inner_smul_left]; simp
      _ = ⟪T f₁, f₂⟫_ℝ := by rw [h₁]
      _ = ⟪f₁, T f₂⟫_ℝ := hsa f₁ f₂
      _ = ⟪f₁, μ₂ • f₂⟫_ℝ := by rw [h₂]
      _ = μ₂ * ⟪f₁, f₂⟫_ℝ := by rw [inner_smul_right]
  have hmul : (μ₁ - μ₂) * ⟪f₁, f₂⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-- Orthogonality of Hecke-isotypic height components with distinct eigenvalues under a
height-self-adjoint operator `T_J`. -/
theorem ntPair_eq_zero_of_selfAdjoint_eigen_ne {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ntPair : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (T_J : W →ₗ[ℝ] W)
    (hsa : ∀ y₁ y₂ : W, ntPair (T_J y₁) y₂ = ntPair y₁ (T_J y₂))
    {y₁ y₂ : W} {μ₁ μ₂ : ℝ} (h₁ : T_J y₁ = μ₁ • y₁) (h₂ : T_J y₂ = μ₂ • y₂) (hne : μ₁ ≠ μ₂) :
    ntPair y₁ y₂ = 0 := by
  have heq : μ₁ * ntPair y₁ y₂ = μ₂ * ntPair y₁ y₂ := by
    calc μ₁ * ntPair y₁ y₂ = ntPair (μ₁ • y₁) y₂ := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      _ = ntPair (T_J y₁) y₂ := by rw [h₁]
      _ = ntPair y₁ (T_J y₂) := hsa y₁ y₂
      _ = ntPair y₁ (μ₂ • y₂) := by rw [h₂]
      _ = μ₂ * ntPair y₁ y₂ := by rw [map_smul, smul_eq_mul]
  exact (mul_eq_zero.mp (by linarith : (μ₁ - μ₂) * ntPair y₁ y₂ = 0)).resolve_left
    (sub_ne_zero.mpr hne)

/-- Pythagorean decomposition of the Néron–Tate height pairing across orthogonal Hecke isotypic
components `y = ∑ i, yComp i`. -/
theorem ntPair_sum_orthogonal {ι W : Type*} [Fintype ι]
    [AddCommGroup W] [Module ℝ W] (ntPair : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (yComp : ι → W)
    (horth : ∀ i j, i ≠ j → ntPair (yComp i) (yComp j) = 0) :
    ntPair (∑ i : ι, yComp i) (∑ j : ι, yComp j) = ∑ i : ι, ntPair (yComp i) (yComp i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · intro i _ hij; exact horth i j hij
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Spectral expansion of the `m`-th Hecke height coefficient
`⟨y, T_m y⟩_NT = ∑ i, a_i(m) ⟨y_i, y_i⟩_NT` across orthogonal Hecke eigencomponents. -/
theorem ntPair_hecke_spectral_expansion {ι W : Type*} [Fintype ι]
    [AddCommGroup W] [Module ℝ W] (ntPair : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (T_J : ℕ → W →ₗ[ℝ] W) (yComp : ι → W) (a : ι → ℕ → ℝ) (m : ℕ)
    (heig : ∀ i, T_J m (yComp i) = a i m • yComp i)
    (horth : ∀ i j, i ≠ j → ntPair (yComp i) (yComp j) = 0) :
    ntPair (∑ i : ι, yComp i) (T_J m (∑ j : ι, yComp j)) =
      ∑ i : ι, a i m * ntPair (yComp i) (yComp i) := by
  rw [map_sum (T_J m), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [heig j, map_smul, smul_eq_mul, map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · intro i _ hij; exact horth i j hij
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Exact Petersson projection coordinate extraction on an orthogonal eigenbasis `{f_i}`. -/
theorem peterssonProj_sum_eigenbasis {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (f : ι → V) (c : ι → ℝ)
    (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) (j : ι) (hnorm : ⟪f j, f j⟫_ℝ ≠ 0) :
    peterssonProj f (∑ i : ι, c i • f i) j = c j := by
  unfold peterssonProj
  rw [sum_inner, Finset.sum_eq_single j]
  · rw [inner_smul_left, RCLike.conj_to_real, mul_div_cancel_right₀ _ hnorm]
  · intro i _ hij; rw [inner_smul_left, RCLike.conj_to_real, horth i j hij, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Height extraction from kernel matching: for a bilinear pairing `ntPair`, if the height
generating vector `H = ∑ i, ⟨y_i, y_i⟩_NT • f_i` equals `Φ`, then
`⟨y_j, y_j⟩_NT = peterssonProj f Φ j`. -/
theorem height_eq_peterssonProj_of_kernel_match {ι V W : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup W] [Module ℝ W]
    (ntPair : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (f : ι → V) (yComp : ι → W) (Φ : V)
    (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0)
    (hmatch : (∑ i : ι, ntPair (yComp i) (yComp i) • f i) = Φ)
    (j : ι) (hnorm : ⟪f j, f j⟫_ℝ ≠ 0) :
    ntPair (yComp j) (yComp j) = peterssonProj f Φ j := by
  rw [← hmatch, peterssonProj_sum_eigenbasis f (fun i => ntPair (yComp i) (yComp i)) horth j hnorm]

/-! ### 4. Petersson Spectral Extraction for Gross–Zagier Heights and Kolyvagin Rank-1 Bridge -/

/-- Canonical Gross–Zagier prefactor `u_K^2 * √|D| / (8 π^2)`. -/
@[expose] def gzConst (D : ℤ) : ℝ :=
  ((quadHalfUnits D : ℝ) ^ 2 * Real.sqrt (|D| : ℝ)) / (8 * Real.pi ^ 2)

/-- Strict positivity `0 < gzConst D` for every nonzero discriminant `D ≠ 0`. -/
theorem gzConst_pos {D : ℤ} (hD : D ≠ 0) : 0 < gzConst D := by
  unfold gzConst
  have hu : (0 : ℝ) < (quadHalfUnits D : ℝ) := by exact_mod_cast quadHalfUnits_pos D
  have hsq : 0 < Real.sqrt (|D| : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast abs_pos.mpr hD)
  exact div_pos (mul_pos (pow_pos hu 2) hsq) (mul_pos (by norm_num) (pow_pos Real.pi_pos 2))

/-- Abstract Gross–Zagier spectral kernel vector on an orthogonal family `{f_i}` with scalar
central-derivative weights `Lderiv i`. -/
@[expose] def gzKernelVec {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (D : ℤ) (f : ι → V) (Lderiv : ι → ℝ) : V :=
  ∑ i : ι, (gzConst D * Lderiv i / ⟪f i, f i⟫_ℝ) • f i

/-- Petersson inner product of `gzKernelVec` with each orthogonal basis vector `f_j`:
`⟪Φ, f_j⟫ = gzConst D * Lderiv j`. -/
theorem inner_gzKernelVec_eigenform {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (D : ℤ) (f : ι → V) (Lderiv : ι → ℝ)
    (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) (j : ι) (hnorm : ⟪f j, f j⟫_ℝ ≠ 0) :
    ⟪gzKernelVec D f Lderiv, f j⟫_ℝ = gzConst D * Lderiv j := by
  unfold gzKernelVec
  rw [sum_inner, Finset.sum_eq_single j]
  · rw [inner_smul_left, RCLike.conj_to_real, div_mul_cancel₀ _ hnorm]
  · intro i _ hij; rw [inner_smul_left, RCLike.conj_to_real, horth i j hij, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Exact Gross–Zagier nonvanishing criterion**: under `D ≠ 0` and positive Petersson norm
`0 < pNorm`, the proportionality `hVal = (u_K^2 √|D| / (8 π^2 pNorm)) * Lderiv` implies
`Lderiv ≠ 0 ↔ hVal ≠ 0`, `0 < Lderiv ↔ 0 < hVal`, and `0 ≤ hVal → 0 ≤ Lderiv`. -/
theorem gross_zagier_nonvanishing_iff {D : ℤ} (hD : D ≠ 0) {pNorm hVal Lderiv : ℝ}
    (hpNorm : 0 < pNorm)
    (hgz : hVal = ((quadHalfUnits D : ℝ) ^ 2 * Real.sqrt (|D| : ℝ)) /
      (8 * Real.pi ^ 2 * pNorm) * Lderiv) :
    (Lderiv ≠ 0 ↔ hVal ≠ 0) ∧ (0 < Lderiv ↔ 0 < hVal) ∧ (0 ≤ hVal → 0 ≤ Lderiv) := by
  have hc : 0 < ((quadHalfUnits D : ℝ) ^ 2 * Real.sqrt (|D| : ℝ)) /
      (8 * Real.pi ^ 2 * pNorm) := by
    have h2 : ((quadHalfUnits D : ℝ) ^ 2 * Real.sqrt (|D| : ℝ)) /
        (8 * Real.pi ^ 2 * pNorm) = gzConst D / pNorm := by unfold gzConst; ring
    rw [h2]; exact div_pos (gzConst_pos hD) hpNorm
  refine ⟨?_, ?_, ?_⟩
  · rw [hgz]; constructor
    · intro hL; exact mul_ne_zero hc.ne' hL
    · intro hh hL; exact hh (by rw [hL, mul_zero])
  · rw [hgz]; constructor
    · intro hL; exact mul_pos hc hL
    · intro hh; exact (mul_pos_iff_of_pos_left hc).mp hh
  · rw [hgz]; intro hh
    exact (mul_nonneg_iff_of_pos_left hc).mp hh

/-- **Finite-rank Petersson spectral coordinate extraction for the Gross–Zagier height formula**:
*Assumes* an imaginary quadratic fundamental discriminant `D`, a finite orthogonal family `{f_i}`
in a real inner product space `V` with `0 < ⟪f_j, f_j⟫`, a bilinear height pairing
`ntPair : W →ₗ[ℝ] W →ₗ[ℝ] ℝ`, the spectral kernel identification
`H = ∑ i, ntPair (yComp i) (yComp i) • f i = Φ`, and the Rankin–Selberg inner-product relation
`⟪Φ, f_i⟫ = gzConst D * Lderiv i` (where the analytic constant `u_K^2 √|D| / (8 π^2)` and kernel
matching are inputs rather than derived from modular curves here).
*Deduces* the Gross–Zagier height–derivative identity
`ntPair (yComp j) (yComp j) = (u_K^2 √|D| / (8 π^2 ⟪f_j, f_j⟫)) * Lderiv j` together with the
nonvanishing equivalence `Lderiv j ≠ 0 ↔ ntPair (yComp j) (yComp j) ≠ 0`. -/
theorem gross_zagier_height_formula {ι V W : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup W] [Module ℝ W]
    {D : ℤ} (hD : ImaginaryQuadDiscr D) (ntPair : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (f : ι → V) (yComp : ι → W) (Φ : V) (Lderiv : ι → ℝ)
    (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0)
    (hmatch : (∑ i : ι, ntPair (yComp i) (yComp i) • f i) = Φ)
    (hkernel : ∀ i, ⟪Φ, f i⟫_ℝ = gzConst D * Lderiv i)
    (j : ι) (hnorm : 0 < ⟪f j, f j⟫_ℝ) :
    ntPair (yComp j) (yComp j) =
      ((quadHalfUnits D : ℝ) ^ 2 * Real.sqrt (|D| : ℝ)) /
        (8 * Real.pi ^ 2 * ⟪f j, f j⟫_ℝ) * Lderiv j ∧
      (Lderiv j ≠ 0 ↔ ntPair (yComp j) (yComp j) ≠ 0) := by
  have heq : ntPair (yComp j) (yComp j) =
      ((quadHalfUnits D : ℝ) ^ 2 * Real.sqrt (|D| : ℝ)) /
        (8 * Real.pi ^ 2 * ⟪f j, f j⟫_ℝ) * Lderiv j := by
    rw [height_eq_peterssonProj_of_kernel_match ntPair f yComp Φ horth hmatch j hnorm.ne']
    unfold peterssonProj
    rw [hkernel j, gzConst]
    ring
  exact ⟨heq, (gross_zagier_nonvanishing_iff hD.1.ne hnorm heq).1⟩

/-- **Separating-functional matching version of Gross–Zagier Petersson extraction**:
Given a family of linear functionals `ℓ : κ → (V →ₗ[ℝ] ℝ)` separating `Submodule.span ℝ (range f)`
(modeling Fourier-coefficient functionals `f ↦ a_k(f)` on a space of cusp forms), matching the
weighted sums `∑ i, ntPair (yComp i) (yComp i) * ℓ k (f i) = ℓ k (gzKernelVec D f Lderiv)` for all
`k : κ` forces the vector identity `H = gzKernelVec D f Lderiv` and hence yields the exact
Gross–Zagier height coordinate and nonvanishing equivalence for every `j`. -/
theorem gross_zagier_height_formula_of_coeff_match {ι κ V W : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup W] [Module ℝ W]
    {D : ℤ} (hD : ImaginaryQuadDiscr D) (ntPair : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (f : ι → V) (yComp : ι → W) (Lderiv : ι → ℝ)
    (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0)
    (hpos : ∀ i, 0 < ⟪f i, f i⟫_ℝ)
    (ℓ : κ → (V →ₗ[ℝ] ℝ))
    (hsep : ∀ v ∈ Submodule.span ℝ (Set.range f), (∀ k : κ, ℓ k v = 0) → v = 0)
    (hcoeff : ∀ k : κ,
      ∑ i : ι, ntPair (yComp i) (yComp i) * ℓ k (f i) =
        ∑ i : ι, (gzConst D * Lderiv i / ⟪f i, f i⟫_ℝ) * ℓ k (f i))
    (j : ι) :
    ntPair (yComp j) (yComp j) =
      ((quadHalfUnits D : ℝ) ^ 2 * Real.sqrt (|D| : ℝ)) /
        (8 * Real.pi ^ 2 * ⟪f j, f j⟫_ℝ) * Lderiv j ∧
      (Lderiv j ≠ 0 ↔ ntPair (yComp j) (yComp j) ≠ 0) := by
  have hmatch : (∑ i : ι, ntPair (yComp i) (yComp i) • f i) = gzKernelVec D f Lderiv := by
    set d := (∑ i : ι, ntPair (yComp i) (yComp i) • f i) - gzKernelVec D f Lderiv
    have hmem : d ∈ Submodule.span ℝ (Set.range f) :=
      Submodule.sub_mem _
        (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have hkill : ∀ k : κ, ℓ k d = 0 := fun k => by
      simp only [d, gzKernelVec, map_sub, map_sum, map_smul, smul_eq_mul, hcoeff k, sub_self]
    exact sub_eq_zero.mp (hsep d hmem hkill)
  exact gross_zagier_height_formula hD ntPair f yComp (gzKernelVec D f Lderiv) Lderiv horth hmatch
    (fun i => inner_gzKernelVec_eigenform D f Lderiv horth i (hpos i).ne') j (hpos j)

/-- **Hecke-height Fourier-coefficient matching version of Gross–Zagier Petersson extraction**:
Combining `ntPair_hecke_spectral_expansion` with `gross_zagier_height_formula_of_coeff_match`, if
orthogonal Hecke eigencomponents `y_i` satisfy `T_J m y_i = ℓ_m(f_i) • y_i` for a separating family
of Fourier-coefficient functionals `ℓ : ℕ → (V →ₗ[ℝ] ℝ)` and `⟨y, T_m y⟩_NT = ℓ_m(Φ_χ)` for every
`m : ℕ`, then the Gross–Zagier height identity and nonvanishing equivalence hold for every `j`. -/
theorem gross_zagier_height_formula_of_hecke_match {ι V W : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup W] [Module ℝ W]
    {D : ℤ} (hD : ImaginaryQuadDiscr D) (ntPair : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (T_J : ℕ → W →ₗ[ℝ] W) (f : ι → V) (yComp : ι → W) (Lderiv : ι → ℝ)
    (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0)
    (hpos : ∀ i, 0 < ⟪f i, f i⟫_ℝ)
    (ℓ : ℕ → (V →ₗ[ℝ] ℝ))
    (hsep : ∀ v ∈ Submodule.span ℝ (Set.range f), (∀ m : ℕ, ℓ m v = 0) → v = 0)
    (heig : ∀ m i, T_J m (yComp i) = ℓ m (f i) • yComp i)
    (hy_orth : ∀ i j, i ≠ j → ntPair (yComp i) (yComp j) = 0)
    (hhecke : ∀ m : ℕ,
      ntPair (∑ i : ι, yComp i) (T_J m (∑ j : ι, yComp j)) =
        ℓ m (gzKernelVec D f Lderiv))
    (j : ι) :
    ntPair (yComp j) (yComp j) =
      ((quadHalfUnits D : ℝ) ^ 2 * Real.sqrt (|D| : ℝ)) /
        (8 * Real.pi ^ 2 * ⟪f j, f j⟫_ℝ) * Lderiv j ∧
      (Lderiv j ≠ 0 ↔ ntPair (yComp j) (yComp j) ≠ 0) := by
  refine gross_zagier_height_formula_of_coeff_match hD ntPair f yComp Lderiv horth hpos ℓ hsep
    (fun m => ?_) j
  have hspec := ntPair_hecke_spectral_expansion ntPair T_J yComp (fun i k => ℓ k (f i)) m
    (heig m) hy_orth
  have hrhs : ℓ m (gzKernelVec D f Lderiv) =
      ∑ i : ι, (gzConst D * Lderiv i / ⟪f i, f i⟫_ℝ) * ℓ m (f i) := by
    simp only [gzKernelVec, map_sum, map_smul, smul_eq_mul]
  have hmul : ∑ i : ι, ntPair (yComp i) (yComp i) * ℓ m (f i) =
      ∑ i : ι, ℓ m (f i) * ntPair (yComp i) (yComp i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hmul, ← hspec, hhecke m, hrhs]

/-- Quadratic Néron–Tate height homogeneity forces any point of nonzero height to have infinite
order in the abelian group `M` (deriving `hNT 0 = 0` internally from `hquad 0 0`). -/
theorem not_isOfFinAddOrder_of_height_ne_zero {M : Type*} [AddCommGroup M]
    (hNT : M → ℝ)
    (hquad : ∀ (n : ℤ) (x : M), hNT (n • x) = (n : ℝ) ^ 2 * hNT x)
    {y : M} (hy : hNT y ≠ 0) :
    ¬ IsOfFinAddOrder y ∧ ∀ n : ℤ, n ≠ 0 → n • y ≠ 0 := by
  have h0 : hNT 0 = 0 := by simpa using hquad 0 0
  have hz : ∀ n : ℤ, n ≠ 0 → n • y ≠ 0 := by
    intro n hn hny
    have h1 : hNT (n • y) = 0 := by rw [hny, h0]
    rw [hquad n y] at h1
    have hn2 : ((n : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hn)
    exact hy ((mul_eq_zero.mp h1).resolve_left hn2)
  refine ⟨fun hfin => ?_, hz⟩
  rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin with ⟨k, hkpos, hky⟩
  have hk_z : (k : ℤ) • y = 0 := by simpa [natCast_zsmul] using hky
  exact hz (k : ℤ) (by exact_mod_cast hkpos.ne') hk_z

/-- Any point `y : M` of infinite order yields `1 ≤ Module.rank ℤ M`. -/
theorem one_le_rank_of_infinite_order {M : Type*} [AddCommGroup M] {y : M}
    (hinf : ∀ n : ℤ, n ≠ 0 → n • y ≠ 0) :
    (1 : Cardinal) ≤ Module.rank ℤ M := by
  rw [← Nat.cast_one, Module.le_rank_iff]
  refine ⟨fun _ : Fin 1 => y, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : g 0 • y = 0 := by simpa [Fin.sum_univ_one] using hg
  fin_cases i
  by_contra hne
  exact hinf (g 0) hne hsum

/-- Kolyvagin's torsion-quotient rank bound: if `M / ℤ y` is torsion (`∀ x, ∃ m ≠ 0, ∃ k,
m • x = k • y`), then `Module.rank ℤ M ≤ 1`. -/
theorem rank_le_one_of_torsion_quotient {M : Type*} [AddCommGroup M] {y : M}
    (hkol : ∀ x : M, ∃ m : ℤ, m ≠ 0 ∧ ∃ k : ℤ, m • x = k • y) :
    Module.rank ℤ M ≤ (1 : Cardinal) := by
  by_contra hgt
  have hge2 : ((2 : ℕ) : Cardinal) ≤ Module.rank ℤ M := by
    have hlt : (1 : Cardinal) < Module.rank ℤ M := lt_of_not_ge hgt
    by_cases hfin : Module.rank ℤ M < Cardinal.aleph0
    · rcases Cardinal.lt_aleph0.mp hfin with ⟨k, hk⟩
      rw [hk] at hlt ⊢
      have h1k : 1 < k := by exact_mod_cast hlt
      exact_mod_cast (show 2 ≤ k by omega)
    · exact ((Cardinal.lt_aleph0.mpr ⟨2, rfl⟩).le).trans (le_of_not_gt hfin)
  rcases Module.le_rank_iff.mp hge2 with ⟨v, hv⟩
  rcases hkol (v 0) with ⟨m₀, hm₀, k₀, hrel₀⟩
  rcases hkol (v 1) with ⟨m₁, hm₁, k₁, hrel₁⟩
  rw [Fintype.linearIndependent_iff] at hv
  by_cases hk₀ : k₀ = 0
  · subst hk₀; simp only [zero_smul] at hrel₀
    have h0 := hv (fun i : Fin 2 => if i = 0 then m₀ else 0) (by simp [hrel₀]) 0
    simp only [↓reduceIte] at h0; exact hm₀ h0
  · have hcomb : (m₀ * k₁) • v 0 + (-(m₁ * k₀)) • v 1 = 0 := by
      have h1 : (m₀ * k₁) • v 0 = (k₁ * k₀) • y := by
        rw [mul_comm m₀ k₁, mul_smul, hrel₀, ← mul_smul]
      have h2 : (m₁ * k₀) • v 1 = (k₁ * k₀) • y := by
        rw [mul_comm m₁ k₀, mul_smul, hrel₁, ← mul_smul, mul_comm k₀ k₁]
      rw [neg_smul, h1, h2, add_neg_cancel]
    have h1 := hv (fun i : Fin 2 => if i = 0 then m₀ * k₁ else -(m₁ * k₀))
      (by simpa [Fin.sum_univ_two] using hcomb) 1
    simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, neg_eq_zero] at h1
    exact mul_ne_zero hm₁ hk₀ h1

/-- **Exact Kolyvagin–Gross–Zagier Rank-1 Bridge**:
Combining `HeegnerHypothesis D N` with a sign-`-1` completed L-function `Λ = γ · L` (`γ(1) ≠ 0`),
the exact derivative coupling `HasDerivAt L (Lderiv : ℂ) 1` with `Lderiv ≠ 0`, a canonical
quadratic height `hNT` on an abelian group `M` satisfying the Gross–Zagier height–derivative
identity with `0 < pNorm`, and Kolyvagin's torsion-quotient hypothesis (`M / ℤ y` torsion) proves
unconditionally: `L(1) = 0`, `deriv L 1 = (Lderiv : ℂ)`, `deriv L 1 ≠ 0`, `¬ IsOfFinAddOrder y`,
and exact rank `Module.rank ℤ M = 1`. -/
theorem kolyvagin_gross_zagier_rank_one_criterion {D : ℤ} {N : ℕ}
    {γ L : ℂ → ℂ} {pNorm Lderiv : ℝ} {M : Type*} [AddCommGroup M]
    (hH : HeegnerHypothesis D N)
    (hγ1 : γ 1 ≠ 0)
    (hfe : HasFuncEqSign (fun s => γ s * L s) (heegnerRootNumber D N : ℂ))
    (hLderiv : HasDerivAt L (Lderiv : ℂ) 1)
    (hNT : M → ℝ)
    (hquad : ∀ (n : ℤ) (x : M), hNT (n • x) = (n : ℝ) ^ 2 * hNT x)
    (y : M) (hpNorm : 0 < pNorm)
    (hgz : hNT y = ((quadHalfUnits D : ℝ) ^ 2 * Real.sqrt (|D| : ℝ)) /
      (8 * Real.pi ^ 2 * pNorm) * Lderiv)
    (hL' : Lderiv ≠ 0)
    (hkol : ∀ x : M, ∃ m : ℤ, m ≠ 0 ∧ ∃ k : ℤ, m • x = k • y) :
    L 1 = 0 ∧ deriv L 1 = (Lderiv : ℂ) ∧ deriv L 1 ≠ 0 ∧
      ¬ IsOfFinAddOrder y ∧ Module.rank ℤ M = (1 : Cardinal) := by
  have hΛ1 : γ 1 * L 1 = 0 := central_vanishing_of_heegner hH hfe
  have hL1 : L 1 = 0 := (mul_eq_zero.mp hΛ1).resolve_left hγ1
  have hd_eq : deriv L 1 = (Lderiv : ℂ) := hLderiv.deriv
  have hd_ne : deriv L 1 ≠ 0 := by rw [hd_eq]; exact Complex.ofReal_ne_zero.mpr hL'
  have hy_ne : hNT y ≠ 0 :=
    (gross_zagier_nonvanishing_iff hH.1.1.ne hpNorm hgz).1.mp hL'
  have ⟨hfin, hinf⟩ := not_isOfFinAddOrder_of_height_ne_zero hNT hquad hy_ne
  exact ⟨hL1, hd_eq, hd_ne, hfin, le_antisymm (rank_le_one_of_torsion_quotient hkol)
    (one_le_rank_of_infinite_order hinf)⟩

/-! ### 5. Closed `0`-Binder Concrete Realizations and Finite-Dimensional Spectral Models -/

/-- Closed `0`-binder realization of `HeegnerHypothesis (-11) 37` and root number `-1`. -/
theorem realization_discr_neg11_level37 :
    ImaginaryQuadDiscr (-11) ∧ HeegnerHypothesis (-11) 37 ∧
      heegnerRootNumber (-11) 37 = -1 := by
  have hdisc : ImaginaryQuadDiscr (-11) :=
    ⟨by norm_num, isFundamentalDiscr_small_neg (by norm_num) (by decide)
      (fun _ h => by omega) (by norm_num) (by decide)⟩
  have hχ37 : kroneckerChar (-11) 37 = 1 :=
    kroneckerChar_odd_sq (k := 10) (by norm_num) (by omega) (by decide) (by decide)
  have hH : HeegnerHypothesis (-11) 37 := heegner_prime_level hdisc (by norm_num) hχ37
  exact ⟨hdisc, hH, heegnerRootNumber_eq_neg_one hH⟩

/-- Closed `0`-binder comparison of inert vs. ramified prime derivatives of `twistedKroneckerSum`
at `D = -4`: at the ramified prime `p = 2` (`χ_{-4}(2) = 0`), `gzLocalMult (-4) 2 2 = 0` and
`gzLocalMult (-4) 2 4 = 0`, whereas `deriv (twistedKroneckerSum (-4) 2) 0 = -(1/2) log 2` and
`deriv (twistedKroneckerSum (-4) 4) 0 = -log 2`; at the inert prime `p = 3` (`χ_{-4}(3) = -1`),
`deriv (twistedKroneckerSum (-4) 3) 0 = -log 3 = -gzFiniteHeightTerm (-4) 3`. -/
theorem realization_ramified_vs_inert_discr_neg4 :
    gzLocalMult (-4) 2 2 = 0 ∧
      gzLocalMult (-4) 2 4 = 0 ∧
      deriv (twistedKroneckerSum (-4) 2) 0 = -(1 / 2 : ℝ) * Real.log 2 ∧
      deriv (twistedKroneckerSum (-4) 4) 0 = -Real.log 2 ∧
      deriv (twistedKroneckerSum (-4) 3) 0 = -Real.log 3 := by
  have hχ2 : kroneckerChar (-4) 2 = 0 := by rw [kroneckerChar_prime _ Nat.prime_two]; rfl
  have hχ3 : kroneckerChar (-4) 3 = -1 := by
    rw [kroneckerChar_odd_two Nat.prime_three ⟨1, rfl⟩ (by decide)]; rfl
  have hd2 : deriv (twistedKroneckerSum (-4) 2) 0 = -(1 / 2 : ℝ) * Real.log 2 := by
    simpa [pow_one] using deriv_twistedKroneckerSum_prime_pow_ramified_at_zero Nat.prime_two hχ2 1
  have hd4 : deriv (twistedKroneckerSum (-4) 4) 0 = -Real.log 2 := by
    have h := deriv_twistedKroneckerSum_prime_pow_ramified_at_zero Nat.prime_two hχ2 2
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at h
    rw [h]; norm_num
  have hd3 : deriv (twistedKroneckerSum (-4) 3) 0 = -Real.log 3 := by
    have hcop : ∀ p ∈ (3 : ℕ).primeFactors, kroneckerChar (-4) p ≠ 0 := by
      intro p hp
      rw [Nat.prime_three.primeFactors, Finset.mem_singleton] at hp
      subst hp; omega
    rw [deriv_twistedKroneckerSum_at_zero (by norm_num) hcop, gzFiniteHeightTerm_eq_sum,
      Nat.prime_three.primeFactors, Finset.sum_singleton, gzLocalIntersection_eq,
      gzLocalMult_prime_self Nat.prime_three hχ3, Nat.prime_three.factorization_self,
      pow_one, Nat.div_self (by norm_num), kroneckerDivisorSum_one]
    norm_num
  exact ⟨gzLocalMult_eq_zero_of_ramified hχ2 2, gzLocalMult_eq_zero_of_ramified hχ2 4,
    hd2, hd4, hd3⟩

/-- Closed `0`-binder archimedean Legendre-`Q_0` projection kernel evaluations for
`D = -7, -8, -11`: `gzArchProjectionTerm (-7) 1 1 = 3 log 2`, `(-8) 1 1 = 2 log 3`, and
`(-11) 1 1 = log 12`. -/
theorem realization_arch_projection_kernel_neg7_neg8_neg11 :
    gzArchProjectionTerm (-7) 1 1 = 3 * Real.log 2 ∧
      gzArchProjectionTerm (-8) 1 1 = 2 * Real.log 3 ∧
      gzArchProjectionTerm (-11) 1 1 = Real.log 12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gzArchProjectionTerm_eq_log (by norm_num) one_pos one_pos]
    have h8 : (1 : ℝ) + ((1 : ℕ) : ℝ) * (|(-7 : ℤ)| : ℝ) / ((1 : ℕ) : ℝ) = (2 : ℝ) ^ 3 := by
      norm_num
    rw [h8, Real.log_pow]; push_cast; ring
  · rw [gzArchProjectionTerm_eq_log (by norm_num) one_pos one_pos]
    have h9 : (1 : ℝ) + ((1 : ℕ) : ℝ) * (|(-8 : ℤ)| : ℝ) / ((1 : ℕ) : ℝ) = (3 : ℝ) ^ 2 := by
      norm_num
    rw [h9, Real.log_pow]; push_cast; ring
  · rw [gzArchProjectionTerm_eq_log (by norm_num) one_pos one_pos]
    norm_num

/-- Closed `0`-binder 1-dimensional `EuclideanSpace ℝ (Fin 1)` spectral-carrier model motivated by
level `N = 11` and discriminants `D = -7, -8` (this is an abstract finite-dimensional model and
does not construct cusp forms on `X_0(11)`): verifies root numbers `-1`, archimedean completion
`rsGammaFactor (-7) 11 1 = 77 / (4 π^2)`, `deriv (twistedKroneckerSum (-7) 3) 0 = -log 3`,
directly exercises `gross_zagier_height_formula` with bilinear `ntPair`, and directly exercises
`kolyvagin_gross_zagier_rank_one_criterion` on the non-free torsion group `ℤ × ZMod 2`. -/
theorem realization_level11_discr_neg7_neg8 :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ => EuclideanSpace.single 0 (1 : ℝ)
    let ntPair : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
    let yComp : Fin 1 → ℝ := fun _ => Real.sqrt (Real.sqrt 7 / (8 * Real.pi ^ 2))
    let L : ℂ → ℂ := fun s => s - 1
    heegnerRootNumber (-7) 11 = -1 ∧
      heegnerRootNumber (-8) 11 = -1 ∧
      rsGammaFactor (-7) 11 1 = (77 : ℂ) / (4 * (Real.pi : ℂ) ^ 2) ∧
      deriv (twistedKroneckerSum (-7) 3) 0 = -Real.log 3 ∧
      ntPair (yComp 0) (yComp 0) =
        ((quadHalfUnits (-7) : ℝ) ^ 2 * Real.sqrt (|(-7 : ℤ)| : ℝ)) /
          (8 * Real.pi ^ 2 * ⟪f 0, f 0⟫_ℝ) * (1 : ℝ) ∧
      ntPair (yComp 0) (yComp 0) = Real.sqrt 7 / (8 * Real.pi ^ 2) ∧
      (L 1 = 0 ∧ deriv L 1 = 1 ∧ deriv L 1 ≠ 0 ∧
        ¬ IsOfFinAddOrder ((1, 0) : ℤ × ZMod 2) ∧
        Module.rank ℤ (ℤ × ZMod 2) = (1 : Cardinal)) := by
  dsimp only
  set f : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ => EuclideanSpace.single 0 (1 : ℝ)
  set ntPair : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
  set c7 : ℝ := Real.sqrt 7 / (8 * Real.pi ^ 2)
  set yComp : Fin 1 → ℝ := fun _ => Real.sqrt c7
  set L : ℂ → ℂ := fun s => s - 1
  have hdisc7 : ImaginaryQuadDiscr (-7) := realization_discr_neg7.1
  have hH7 : HeegnerHypothesis (-7) 11 := realization_discr_neg7.2.1
  have hH8 : HeegnerHypothesis (-8) 11 := realization_discr_neg8.2.1
  have hγ : rsGammaFactor (-7) 11 1 = (77 : ℂ) / (4 * (Real.pi : ℂ) ^ 2) := by
    rw [rsGammaFactor_at_one]; norm_num
  have hderiv3 : deriv (twistedKroneckerSum (-7) 3) 0 = -Real.log 3 := by
    have hχ3 : kroneckerChar (-7) 3 = -1 := by
      rw [kroneckerChar_odd_two Nat.prime_three ⟨1, rfl⟩ (by decide)]; rfl
    have hcop : ∀ p ∈ (3 : ℕ).primeFactors, kroneckerChar (-7) p ≠ 0 := by
      intro p hp
      rw [Nat.prime_three.primeFactors, Finset.mem_singleton] at hp
      subst hp; omega
    rw [deriv_twistedKroneckerSum_at_zero (by norm_num) hcop, realization_discr_neg7.2.2.2.2.2.2.1]
  have hn0 : ⟪f 0, f 0⟫_ℝ = 1 := by simp [f]
  have hc7_eq : gzConst (-7) = c7 := by
    unfold gzConst c7
    rw [quadHalfUnits_of_lt_neg_four (by norm_num : (-7 : ℤ) < -4)]
    norm_num
  have hc7_nonneg : 0 ≤ c7 := by rw [← hc7_eq]; exact (gzConst_pos (by norm_num)).le
  have hy_sq : ntPair (yComp 0) (yComp 0) = c7 := by
    simp only [ntPair, LinearMap.mul_apply', yComp, Real.mul_self_sqrt hc7_nonneg]
  have hmatch : (∑ i : Fin 1, ntPair (yComp i) (yComp i) • f i) =
      gzKernelVec (-7) f (fun _ => 1) := by
    rw [Fin.sum_univ_one, gzKernelVec, Fin.sum_univ_one, hy_sq, hc7_eq, hn0, mul_one, div_one]
  have hgz := gross_zagier_height_formula hdisc7 ntPair f yComp
    (gzKernelVec (-7) f (fun _ => 1)) (fun _ => 1)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) hmatch
    (fun i => inner_gzKernelVec_eigenform (-7) f (fun _ => 1)
      (fun a b hab => absurd (Subsingleton.elim a b) hab) i (by fin_cases i; rw [hn0]; norm_num))
    0 (by rw [hn0]; exact one_pos)
  have hht : ntPair (yComp 0) (yComp 0) = c7 := by
    have h1 := hgz.1
    rw [hn0, mul_one, mul_one, quadHalfUnits_of_lt_neg_four (by norm_num : (-7 : ℤ) < -4)] at h1
    simpa [c7] using h1
  have hLderiv : HasDerivAt L (1 : ℂ) 1 := (hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)
  have hfe : HasFuncEqSign (fun s => (1 : ℂ) * L s) (heegnerRootNumber (-7) 11 : ℂ) := by
    rw [heegnerRootNumber_eq_neg_one hH7]
    intro s; simp only [L]; push_cast; ring
  let hNT : ℤ × ZMod 2 → ℝ := fun p => gzConst (-7) * (p.1 : ℝ) ^ 2
  have hquad : ∀ (n : ℤ) (x : ℤ × ZMod 2), hNT (n • x) = (n : ℝ) ^ 2 * hNT x := fun n x => by
    simp only [hNT]
    have hfst : (n • x).1 = n * x.1 := by
      change n • x.1 = n * x.1; exact smul_eq_mul n x.1
    rw [hfst, Int.cast_mul]; ring
  have hgz_mw : hNT (1, 0) = ((quadHalfUnits (-7) : ℝ) ^ 2 * Real.sqrt (|(-7 : ℤ)| : ℝ)) /
      (8 * Real.pi ^ 2 * (1 : ℝ)) * (1 : ℝ) := by
    simp only [hNT, gzConst]; ring
  have hkol : ∀ x : ℤ × ZMod 2, ∃ m : ℤ, m ≠ 0 ∧ ∃ k : ℤ, m • x = k • ((1, 0) : ℤ × ZMod 2) :=
    fun x => ⟨2, by norm_num, 2 * x.1, by
      ext
      · change (2 : ℤ) • x.1 = (2 * x.1) • (1 : ℤ); simp
      · change (2 : ℤ) • x.2 = (2 * x.1) • (0 : ZMod 2)
        rw [smul_zero, zsmul_eq_mul]
        change (2 : ZMod 2) * x.2 = 0
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]⟩
  have hbridge := kolyvagin_gross_zagier_rank_one_criterion (γ := fun _ => (1 : ℂ)) (L := L)
    (pNorm := 1) (Lderiv := 1) hH7 one_ne_zero hfe hLderiv hNT hquad (1, 0) one_pos
    hgz_mw one_ne_zero hkol
  exact ⟨heegnerRootNumber_eq_neg_one hH7, heegnerRootNumber_eq_neg_one hH8,
    hγ, hderiv3, hgz.1, hht, hbridge⟩

/-- Closed `0`-binder 2-dimensional `EuclideanSpace ℝ (Fin 2)` spectral-carrier model motivated by
level `N = 37` and discriminants `D = -7, -11` (an abstract finite-dimensional model with diagonal
self-adjoint operator `T₂ = diag(-2, 0)` and non-diagonal separating Fourier-coefficient
functionals `ℓ_0(v) = v_0 + v_1`, `ℓ_1(v) = -2 v_0`; it does not construct cusp forms on
`X_0(37)`): directly exercises `gross_zagier_height_formula_of_coeff_match` (hence
`gross_zagier_height_formula`) and `kolyvagin_gross_zagier_rank_one_criterion` on `ℤ × ZMod 2`. -/
theorem realization_level37_two_eigenforms :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i (1 : ℝ)
    let T₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun v => WithLp.toLp 2 (fun i => if i = 0 then (-2 : ℝ) * v i else 0)
        map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c v => by ext i; fin_cases i <;> simp; ring }
    let ntPair : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
    let yComp : Fin 2 → ℝ := fun i =>
      if i = 0 then Real.sqrt (Real.sqrt 11 / (8 * Real.pi ^ 2)) else 0
    let L : ℂ → ℂ := fun s => s - 1
    heegnerRootNumber (-7) 37 = -1 ∧
      heegnerRootNumber (-11) 37 = -1 ∧
      T₂ (f 0) = (-2 : ℝ) • f 0 ∧
      T₂ (f 1) = (0 : ℝ) • f 1 ∧
      ⟪f 0, f 1⟫_ℝ = 0 ∧
      ntPair (yComp 0) (yComp 0) = Real.sqrt 11 / (8 * Real.pi ^ 2) ∧
      ntPair (yComp 1) (yComp 1) = 0 ∧
      (L 1 = 0 ∧ deriv L 1 = 1 ∧ deriv L 1 ≠ 0 ∧
        ¬ IsOfFinAddOrder ((1, 0) : ℤ × ZMod 2) ∧
        Module.rank ℤ (ℤ × ZMod 2) = (1 : Cardinal)) := by
  dsimp only
  set f : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i (1 : ℝ)
  set T₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 (fun i => if i = 0 then (-2 : ℝ) * v i else 0)
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp; ring }
  set ntPair : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
  set c11 : ℝ := Real.sqrt 11 / (8 * Real.pi ^ 2)
  set yComp : Fin 2 → ℝ := fun i => if i = 0 then Real.sqrt c11 else 0
  set Lderiv : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  set L : ℂ → ℂ := fun s => s - 1
  have hT0 : T₂ (f 0) = (-2 : ℝ) • f 0 := by ext i; fin_cases i <;> simp [T₂, f]
  have hT1 : T₂ (f 1) = (0 : ℝ) • f 1 := by ext i; fin_cases i <;> simp [T₂, f]
  have hsa : ∀ g h : EuclideanSpace ℝ (Fin 2), ⟪T₂ g, h⟫_ℝ = ⟪g, T₂ h⟫_ℝ := by
    intro g h
    simp only [PiLp.inner_apply, Fin.sum_univ_two, T₂, LinearMap.coe_mk, AddHom.coe_mk,
      RCLike.inner_apply, conj_trivial]
    norm_num; ring
  have horth01 : ⟪f 0, f 1⟫_ℝ = 0 :=
    inner_eq_zero_of_selfAdjoint_eigen_ne T₂ hsa hT0 hT1 (by norm_num)
  have horth : ∀ i j : Fin 2, i ≠ j → ⟪f i, f j⟫_ℝ = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact horth01
    · rw [real_inner_comm]; exact horth01
    · exact absurd rfl hij
  have hn0 : ⟪f 0, f 0⟫_ℝ = 1 := by simp [f]
  have hn1 : ⟪f 1, f 1⟫_ℝ = 1 := by simp [f]
  have hpos : ∀ i : Fin 2, 0 < ⟪f i, f i⟫_ℝ := fun i => by
    fin_cases i
    · change 0 < ⟪f 0, f 0⟫_ℝ; rw [hn0]; exact one_pos
    · change 0 < ⟪f 1, f 1⟫_ℝ; rw [hn1]; exact one_pos
  let ℓ : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) := fun k =>
    if k = 0 then
      { toFun := fun v => v 0 + v 1
        map_add' := fun u v => by simp; ring
        map_smul' := fun c v => by simp; ring }
    else
      { toFun := fun v => (-2 : ℝ) * v 0
        map_add' := fun u v => by simp; ring
        map_smul' := fun c v => by simp; ring }
  have hsep : ∀ v ∈ Submodule.span ℝ (Set.range f), (∀ k : Fin 2, ℓ k v = 0) → v = 0 := by
    intro v _ hk
    have h0 : v 0 + v 1 = 0 := by simpa [ℓ] using hk 0
    have h1 : (-2 : ℝ) * v 0 = 0 := by simpa [ℓ] using hk 1
    ext i; fin_cases i <;> simp <;> linarith
  have hc11_eq : gzConst (-11) = c11 := by
    unfold gzConst c11
    rw [quadHalfUnits_of_lt_neg_four (by norm_num : (-11 : ℤ) < -4)]
    norm_num
  have hc11_nonneg : 0 ≤ c11 := by rw [← hc11_eq]; exact (gzConst_pos (by norm_num)).le
  have hy0 : ntPair (yComp 0) (yComp 0) = c11 := by
    simp only [ntPair, LinearMap.mul_apply', yComp, ↓reduceIte, Real.mul_self_sqrt hc11_nonneg]
  have hy1 : ntPair (yComp 1) (yComp 1) = 0 := by
    simp only [ntPair, LinearMap.mul_apply', yComp, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      ↓reduceIte, mul_zero]
  have hcoeff : ∀ k : Fin 2,
      ∑ i : Fin 2, ntPair (yComp i) (yComp i) * ℓ k (f i) =
        ∑ i : Fin 2, (gzConst (-11) * Lderiv i / ⟪f i, f i⟫_ℝ) * ℓ k (f i) := fun k => by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hy0, hy1, hn0, hn1, hc11_eq]
    simp [Lderiv]
  have hgz0 := (gross_zagier_height_formula_of_coeff_match realization_discr_neg11_level37.1
    ntPair f yComp Lderiv horth hpos ℓ hsep hcoeff 0).1
  have hgz1 := (gross_zagier_height_formula_of_coeff_match realization_discr_neg11_level37.1
    ntPair f yComp Lderiv horth hpos ℓ hsep hcoeff 1).1
  have hht0 : ntPair (yComp 0) (yComp 0) = c11 := by
    rw [hn0, mul_one, show Lderiv 0 = 1 by rfl, mul_one,
      quadHalfUnits_of_lt_neg_four (by norm_num : (-11 : ℤ) < -4)] at hgz0
    simpa [c11] using hgz0
  have hht1 : ntPair (yComp 1) (yComp 1) = 0 := by
    rw [show Lderiv 1 = 0 by rfl, mul_zero] at hgz1; exact hgz1
  have hH11 : HeegnerHypothesis (-11) 37 := realization_discr_neg11_level37.2.1
  have hLderiv : HasDerivAt L (1 : ℂ) 1 := (hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)
  have hfe : HasFuncEqSign (fun s => (1 : ℂ) * L s) (heegnerRootNumber (-11) 37 : ℂ) := by
    rw [heegnerRootNumber_eq_neg_one hH11]
    intro s; simp only [L]; push_cast; ring
  let hNT : ℤ × ZMod 2 → ℝ := fun p => gzConst (-11) * (p.1 : ℝ) ^ 2
  have hquad : ∀ (n : ℤ) (x : ℤ × ZMod 2), hNT (n • x) = (n : ℝ) ^ 2 * hNT x := fun n x => by
    simp only [hNT]
    have hfst : (n • x).1 = n * x.1 := by
      change n • x.1 = n * x.1; exact smul_eq_mul n x.1
    rw [hfst, Int.cast_mul]; ring
  have hgz_mw : hNT (1, 0) = ((quadHalfUnits (-11) : ℝ) ^ 2 * Real.sqrt (|(-11 : ℤ)| : ℝ)) /
      (8 * Real.pi ^ 2 * (1 : ℝ)) * (1 : ℝ) := by
    simp only [hNT, gzConst]; ring
  have hkol : ∀ x : ℤ × ZMod 2, ∃ m : ℤ, m ≠ 0 ∧ ∃ k : ℤ, m • x = k • ((1, 0) : ℤ × ZMod 2) :=
    fun x => ⟨2, by norm_num, 2 * x.1, by
      ext
      · change (2 : ℤ) • x.1 = (2 * x.1) • (1 : ℤ); simp
      · change (2 : ℤ) • x.2 = (2 * x.1) • (0 : ZMod 2)
        rw [smul_zero, zsmul_eq_mul]
        change (2 : ZMod 2) * x.2 = 0
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]⟩
  have hbridge := kolyvagin_gross_zagier_rank_one_criterion (γ := fun _ => (1 : ℂ)) (L := L)
    (pNorm := 1) (Lderiv := 1) hH11 one_ne_zero hfe hLderiv hNT hquad (1, 0) one_pos
    hgz_mw one_ne_zero hkol
  exact ⟨heegnerRootNumber_eq_neg_one realization_discr_neg7.2.2.1,
    realization_discr_neg11_level37.2.2, hT0, hT1, horth01, hht0, hht1, hbridge⟩

/-- Closed `0`-binder 2-dimensional spectral-carrier realization directly exercising
`gross_zagier_height_formula_of_hecke_match` with orthogonal Hecke eigencomponents `yComp` on
`EuclideanSpace ℝ (Fin 2)` and separating Fourier-coefficient functionals `ℓ : ℕ → (V →ₗ[ℝ] ℝ)`. -/
theorem realization_hecke_match_dim2 :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i (1 : ℝ)
    let ntPair : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun u =>
          { toFun := fun v => ⟪u, v⟫_ℝ
            map_add' := fun v₁ v₂ => inner_add_right u v₁ v₂
            map_smul' := fun c v => inner_smul_right u v c }
        map_add' := fun u₁ u₂ => by ext v; exact inner_add_left u₁ u₂ v
        map_smul' := fun c u => by ext v; simp [inner_smul_left] }
    let c11 : ℝ := Real.sqrt 11 / (8 * Real.pi ^ 2)
    let yComp : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i =>
      if i = 0 then Real.sqrt c11 • f 0 else 0
    ntPair (yComp 0) (yComp 0) = c11 ∧ ntPair (yComp 1) (yComp 1) = 0 := by
  dsimp only
  set f : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i (1 : ℝ)
  set ntPair : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => ⟪u, v⟫_ℝ
          map_add' := fun v₁ v₂ => inner_add_right u v₁ v₂
          map_smul' := fun c v => inner_smul_right u v c }
      map_add' := fun u₁ u₂ => by ext v; exact inner_add_left u₁ u₂ v
      map_smul' := fun c u => by ext v; simp [inner_smul_left] }
  set c11 : ℝ := Real.sqrt 11 / (8 * Real.pi ^ 2)
  set yComp : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => if i = 0 then Real.sqrt c11 • f 0 else 0
  set Lderiv : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have hn : ∀ i : Fin 2, ⟪f i, f i⟫_ℝ = 1 := fun i => by simp [f]
  have horth : ∀ i j : Fin 2, i ≠ j → ⟪f i, f j⟫_ℝ = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [f, PiLp.inner_apply, RCLike.inner_apply] at hij ⊢
  let ℓ : ℕ → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) := fun m =>
    if m = 0 then
      { toFun := fun v => v 0 + v 1
        map_add' := fun u v => by simp; ring
        map_smul' := fun c v => by simp; ring }
    else
      { toFun := fun v => (-2 : ℝ) * v 0
        map_add' := fun u v => by simp; ring
        map_smul' := fun c v => by simp; ring }
  let T_J : ℕ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := fun m =>
    { toFun := fun v => WithLp.toLp 2 (fun i => ℓ m (f i) * v i)
      map_add' := fun u v => by ext i; simp [mul_add]
      map_smul' := fun c v => by ext i; simp; ring }
  have hsep : ∀ v ∈ Submodule.span ℝ (Set.range f), (∀ m : ℕ, ℓ m v = 0) → v = 0 := fun v _ hk => by
    have h0 : v 0 + v 1 = 0 := by simpa [ℓ] using hk 0
    have h1 : (-2 : ℝ) * v 0 = 0 := by simpa [ℓ] using hk 1
    ext i; fin_cases i <;> simp <;> linarith
  have heig : ∀ m i, T_J m (yComp i) = ℓ m (f i) • yComp i := fun m i => by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [T_J, yComp, f, mul_comm]
  have hy_orth : ∀ i j : Fin 2, i ≠ j → ntPair (yComp i) (yComp j) = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [ntPair, yComp, f] at hij ⊢
  have hc11_eq : gzConst (-11) = c11 := by
    unfold gzConst c11; rw [quadHalfUnits_of_lt_neg_four (by norm_num)]; norm_num
  have hy0 : ntPair (yComp 0) (yComp 0) = c11 := by
    simp only [ntPair, LinearMap.coe_mk, AddHom.coe_mk, yComp, ↓reduceIte, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hn 0, mul_one]
    exact Real.mul_self_sqrt (by rw [← hc11_eq]; exact (gzConst_pos (by norm_num)).le)
  have hhecke : ∀ m : ℕ, ntPair (∑ i : Fin 2, yComp i) (T_J m (∑ j : Fin 2, yComp j)) =
      ℓ m (gzKernelVec (-11) f Lderiv) := fun m => by
    rw [ntPair_hecke_spectral_expansion ntPair T_J yComp (fun i k => ℓ k (f i)) m (heig m) hy_orth,
      Fin.sum_univ_two, hy0, show ntPair (yComp 1) (yComp 1) = 0 by simp [ntPair, yComp]]
    simp only [gzKernelVec, Fin.sum_univ_two, Lderiv, hn, hc11_eq]
    simp; ring
  have h0 := (gross_zagier_height_formula_of_hecke_match realization_discr_neg11_level37.1 ntPair
    T_J f yComp Lderiv horth (fun i => by rw [hn i]; exact one_pos) ℓ hsep heig hy_orth hhecke 0).1
  have h1 := (gross_zagier_height_formula_of_hecke_match realization_discr_neg11_level37.1 ntPair
    T_J f yComp Lderiv horth (fun i => by rw [hn i]; exact one_pos) ℓ hsep heig hy_orth hhecke 1).1
  refine ⟨?_, ?_⟩
  · rw [hn 0, mul_one, show Lderiv 0 = 1 by rfl, mul_one,
      quadHalfUnits_of_lt_neg_four (by norm_num)] at h0
    rw [h0]; norm_num [c11]
  · rw [show Lderiv 1 = 0 by rfl, mul_zero] at h1; exact h1

/-! ### 6. Sharp `0`-Binder Counterexamples -/

/-- Sharp counterexample 1 (root number `+1` breaks forced central vanishing):
for `(D, N) = (-7, 3)`, `heegnerRootNumber (-7) 3 = 1`, and the entire function
`Λ(s) = (s - 1)^2 + 1` satisfies `Λ(2 - s) = (+1) * Λ(s)` yet `Λ(1) = 1 ≠ 0`. -/
theorem counterexample_root_number_plus_one :
    let Λ : ℂ → ℂ := fun s => (s - 1) ^ 2 + 1
    heegnerRootNumber (-7) 3 = 1 ∧
      HasFuncEqSign Λ (heegnerRootNumber (-7) 3 : ℂ) ∧
      Λ 1 ≠ 0 := by
  dsimp only
  have hχ3 : kroneckerChar (-7) 3 = -1 := by
    rw [kroneckerChar_odd_two Nat.prime_three ⟨1, rfl⟩ (by decide)]; rfl
  have hw : heegnerRootNumber (-7) 3 = 1 := by
    unfold heegnerRootNumber; rw [hχ3]; norm_num
  refine ⟨hw, fun s => ?_, by norm_num⟩
  rw [hw]; push_cast; ring

/-- Sharp counterexample 2 (non-eigenvector breaks spectral projection factorization):
on the 2-dimensional `EuclideanSpace ℝ (Fin 2)` spectral model with self-adjoint
`T₂ = diag(-2, 0)`, the sum `g = e_0 + e_1 = (1, 1)` satisfies `∀ c : ℝ, T₂ g ≠ c • g` and has
nonzero overlap with both basis eigenvectors `⟪g, e_0⟫ = 1 ≠ 0` and `⟪g, e_1⟫ = 1 ≠ 0`. -/
theorem counterexample_non_eigenform_breaks_factorization :
    let T₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun v => WithLp.toLp 2 (fun i => if i = 0 then (-2 : ℝ) * v i else 0)
        map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c v => by ext i; fin_cases i <;> simp; ring }
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    (∀ c : ℝ, T₂ g ≠ c • g) ∧
      ⟪g, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ ≠ 0 ∧
      ⟪g, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ ≠ 0 := by
  dsimp only
  refine ⟨fun c hc => ?_, ?_, ?_⟩
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hc
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hc
    norm_num at h0 h1; linarith
  · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

/-- Sharp counterexample 3 (zero Petersson norm breaks normalization and nonvanishing):
for `f = 0` (`⟪f, f⟫ = 0`), `peterssonProj` returns `0` even when `L'(1) = 1 ≠ 0`, breaking
both the Gross–Zagier height normalization and the equivalence `L'(1) ≠ 0 ↔ peterssonProj ≠ 0`. -/
theorem counterexample_zero_petersson_norm :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ => 0
    let Φ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    ⟪f 0, f 0⟫_ℝ = 0 ∧ peterssonProj f Φ 0 = 0 ∧
      peterssonProj f Φ 0 ≠ gzConst (-7) * (1 : ℝ) := by
  dsimp only
  refine ⟨by simp, by simp [peterssonProj], ?_⟩
  rw [show peterssonProj (fun _ : Fin 1 => (0 : EuclideanSpace ℝ (Fin 1)))
      (EuclideanSpace.single 0 (1 : ℝ)) 0 = 0 by simp [peterssonProj], mul_one]
  exact (gzConst_pos (by norm_num : (-7 : ℤ) ≠ 0)).ne

/-- Sharp counterexample 4 (order `≥ 3` central vanishing):
`Λ(s) = (s - 1)^3` satisfies `HasFuncEqSign Λ (-1)` and `Λ(1) = 0`, yet `deriv Λ 1 = 0`,
showing that root number `-1` forces central vanishing but does not force `L'(1) ≠ 0`. -/
theorem counterexample_higher_order_vanishing :
    let Λ : ℂ → ℂ := fun s => (s - 1) ^ 3
    HasFuncEqSign Λ (-1) ∧ Λ 1 = 0 ∧ deriv Λ 1 = 0 := by
  dsimp only
  refine ⟨fun s => by ring, by norm_num, ?_⟩
  have hd : HasDerivAt (fun s : ℂ => (s - 1) ^ 3) (3 * ((1 : ℂ) - 1) ^ 2 * 1) 1 := by
    have h1 : HasDerivAt (fun s : ℂ => s - (1 : ℂ)) 1 1 := (hasDerivAt_id (1 : ℂ)).sub_const 1
    simpa using h1.fun_pow 3
  rw [hd.deriv]; norm_num

end GrossZagierFormula

end PaperLib.NumberTheory.ShimuraVariety.GrossZagierHeight
