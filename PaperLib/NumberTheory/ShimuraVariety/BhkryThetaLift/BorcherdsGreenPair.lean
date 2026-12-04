/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift.HeckeGreenAction
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Regularized Borcherds–Kudla Archimedean Pairings and Horizontal Fourier–Green Theory

This module develops the archimedean Kudla–Green Fourier series on `ℍ`, horizontal Fourier-mode
extraction, strict non-holomorphicity via Cauchy–Riemann failure and Cauchy's rectangle theorem,
Borcherds regularized vertical Mellin pairings with exponential tail bounds and Kudla–Rapoport
finite-degree comparisons, and Hecke adjoint compatibility of the horizontal Fourier–Green
pairing, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Archimedean Kudla–Green series on `ℍ`**: Defines `kudlaGreenMode`, `kudlaGreenFiniteSum`,
   `kudlaGreenFn`, and `kudlaGreenSum`, proving absolute convergence, `1`-periodicity `τ + 1`,
   and continuity on `ℍ` via the Weierstrass M-test and strict antitonicity of `E₁`.
2. **Horizontal Fourier extraction and strict non-holomorphicity**: Proves Fourier orthogonality
   on `[0, 1]`, dominated-convergence extraction of `a m * E₁(4π m y)`, pointwise Cauchy–Riemann
   failure (`not_differentiableAt_kudlaGreenMode`), and global non-holomorphicity whenever any
   `a m ≠ 0` (`differentiableOn_kudlaGreenFn_iff`) via Cauchy's rectangle theorem.
3. **Borcherds regularized vertical pairing and KR comparisons**: Defines `borcherdsVerticalPair`,
   `borcherdsVerticalLimit`, and `borcherdsArithPair`, proving integrability on `(y₀, ∞)` for all
   `s : ℝ`, convergence as `Y → ∞`, explicit `exp (-(4π m Y))` tail bounds, Mellin `p^(1 - s)`
   scaling, and comparisons against `krSplitFiniteDegree` and `krInertFiniteDegree`.
4. **Hecke adjointness and self-adjointness**: Defines `weightedFourierGreenPair` and
   `horizontalGreenPair`, proving `⟨T_p^{prime} a, b⟩ = ⟨a, star (χ p) • T_p^{prime} b⟩` for
   unitary `|χ(p)| = 1` and exact self-adjointness for trivial nebentypus.
5. **Closed realizations and sharp counterexamples**: Records `0`-binder witnesses for `deltaOne`
   and primes `p = 2, 3, 5, 7`, plus sharp counterexamples for dropping exponential decay,
   polynomial growth, or the Petersson weight `m^(1 - k)`.

## Main definitions

* `kudlaGreenMode`, `kudlaGreenFiniteSum`, `kudlaGreenFn`, `kudlaGreenSum`, `horizontalFourierCoeff`
* `borcherdsVerticalPair`, `borcherdsVerticalLimit`, `borcherdsArithPair`
* `weightedFourierGreenPair`, `horizontalGreenPair`, `deltaOne`

## Main results

* `summable_kudlaGreenSum`, `kudlaGreenSum_vadd_one`, `continuous_kudlaGreenSum`
* `horizontalFourierCoeff_kudlaGreenFn`, `horizontalFourierCoeff_kudlaGreenSum`
* `not_differentiableAt_kudlaGreenMode`, `not_differentiableOn_kudlaGreenFn`,
  `differentiableOn_kudlaGreenFn_iff`
* `integrableOn_borcherdsVertical_integrand`, `tendsto_borcherdsVerticalPair`,
  `norm_borcherdsVerticalLimit_le_of_le_three`, `norm_borcherdsVerticalLimit_le`,
  `borcherdsVerticalLimit_mul_left`, `norm_borcherdsVerticalLimit_krSplit_le_krInert`
* `horizontalGreenPair_heckeOpPrime_left`, `horizontalGreenPair_heckeOpPrime_selfAdjoint`
* `not_differentiableOn_kudlaGreenFn_deltaOne`, `borcherdsVerticalLimit_lt_krFiniteDegree_primes`,
  `borcherdsVertical_counterexample_no_exp_decay`, `kudlaGreenMode_counterexample_superexp_growth`,
  `unweightedGreenPair_hecke_not_selfAdjoint`

## References

* R. E. Borcherds, *Automorphic forms with singularities on Grassmannians*, Invent. Math. **132**
  (1998), no. 3, 491–562.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.

## Tags

Borcherds lift, Kudla Green function, upper half-plane, Fourier expansion, non-holomorphicity,
Hecke self-adjointness, Shimura variety
-/

public noncomputable section

open Asymptotics Finset Filter MeasureTheory Set UpperHalfPlane
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open scoped ComplexConjugate Topology

namespace PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift

/-! ### 1. Archimedean Kudla–Green Series on `ℍ`: Convergence, Periodicity, Continuity -/

section KudlaGreenSeries

/-- Individual `m`-th archimedean Kudla–Green Fourier mode on `ℂ` (used on `{z : ℂ | 0 < z.im}`):
`a(m) * E₁(4π m Im z) * exp (2π i m Re z)`. -/
@[expose]
def kudlaGreenMode (a : ℕ → ℂ) (m : ℕ+) (z : ℂ) : ℂ :=
  a m * (archimedeanGreenTerm m z.im : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z.re : ℂ))

/-- Finite-mode truncation (modes `1 ≤ m ≤ N`) of the archimedean Kudla–Green series on `ℍ`. -/
@[expose]
def kudlaGreenFiniteSum (a : ℕ → ℂ) (N : ℕ) (τ : UpperHalfPlane) : ℂ :=
  ∑ m ∈ Finset.range N,
    a (m + 1) * (archimedeanGreenTerm (m + 1) τ.im : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ.re : ℂ))

/-- Vanishing of the empty finite-mode truncation `kudlaGreenFiniteSum a 0 τ = 0`. -/
@[simp] theorem kudlaGreenFiniteSum_zero (a : ℕ → ℂ) (τ : UpperHalfPlane) :
    kudlaGreenFiniteSum a 0 τ = 0 := by simp [kudlaGreenFiniteSum]

/-- Complex-plane archimedean Kudla–Green series `∑' m : ℕ+, kudlaGreenMode a m z`. -/
@[expose]
def kudlaGreenFn (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' m : ℕ+, kudlaGreenMode a m z

/-- Archimedean Kudla–Green series on the upper half-plane `ℍ`:
`kudlaGreenSum a τ := ∑' m : ℕ+, a m * E₁(4π m τ.im) * exp (2π i m τ.re)`. -/
@[expose]
def kudlaGreenSum (a : ℕ → ℂ) (τ : UpperHalfPlane) : ℂ :=
  ∑' m : ℕ+, a m * (archimedeanGreenTerm m τ.im : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (τ.re : ℂ))

/-- Definitional identification `kudlaGreenSum a τ = kudlaGreenFn a (τ : ℂ)`. -/
theorem kudlaGreenSum_eq_kudlaGreenFn (a : ℕ → ℂ) (τ : UpperHalfPlane) :
    kudlaGreenSum a τ = kudlaGreenFn a (τ : ℂ) :=
  rfl

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun m := m.1 - 1
  left_inv n := Nat.add_sub_cancel n 1
  right_inv m := Subtype.ext (Nat.sub_add_cancel m.2)

private theorem norm_cexp_two_pi_I_mul (m : ℕ) (x : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))‖ = 1 := by
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) =
        (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Exact modulus of a single Kudla–Green Fourier mode:
`‖kudlaGreenMode a m z‖ = ‖a m‖ * archimedeanGreenTerm m z.im`. -/
@[simp]
theorem norm_kudlaGreenMode (a : ℕ → ℂ) (m : ℕ+) (z : ℂ) :
    ‖kudlaGreenMode a m z‖ = ‖a m‖ * archimedeanGreenTerm m z.im := by
  unfold kudlaGreenMode
  rw [norm_mul, norm_mul, norm_cexp_two_pi_I_mul, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (archimedeanGreenTerm_nonneg _ _)]

/-- Absolute summability of the archimedean Kudla–Green modes for every `z` with `0 < z.im`
whenever `a` has polynomial growth `‖a m‖ ≤ C * m ^ r` (`m ≥ 1`). -/
theorem summable_norm_kudlaGreenMode {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ C * (m : ℝ) ^ r) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun m : ℕ+ ↦ ‖kudlaGreenMode a m z‖) := by
  have ha_real : ∀ m : ℕ, 1 ≤ m → |‖a m‖| ≤ C * (m : ℝ) ^ r := fun m hm ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact ha m hm
  rw [← natEquivPNat.summable_iff]
  have hcomp :
      (fun m : ℕ+ ↦ ‖kudlaGreenMode a m z‖) ∘ natEquivPNat =
        fun n : ℕ ↦ ‖a (n + 1)‖ * archimedeanGreenTerm (n + 1) z.im := by
    funext n
    exact norm_kudlaGreenMode a (natEquivPNat n) z
  rw [hcomp]
  exact summable_archimedeanGreenTail ha_real hz

/-- Summability of the archimedean Kudla–Green series on `{z : ℂ | 0 < z.im}` under polynomial
growth of `a`. -/
theorem summable_kudlaGreenFn {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ C * (m : ℝ) ^ r) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun m : ℕ+ ↦ kudlaGreenMode a m z) :=
  (summable_norm_kudlaGreenMode ha hz).of_norm

/-- Summability of `kudlaGreenSum a τ` at every point `τ ∈ ℍ` under polynomial growth of `a`. -/
theorem summable_kudlaGreenSum {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ C * (m : ℝ) ^ r) (τ : UpperHalfPlane) :
    Summable (fun m : ℕ+ ↦ a m * (archimedeanGreenTerm m τ.im : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (τ.re : ℂ))) :=
  summable_kudlaGreenFn ha τ.im_pos

/-- Convergence of the finite-mode truncations `kudlaGreenFiniteSum a N τ` to `kudlaGreenSum a τ`
as `N → ∞`. -/
theorem tendsto_kudlaGreenFiniteSum {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ C * (m : ℝ) ^ r) (τ : UpperHalfPlane) :
    Tendsto (fun N : ℕ ↦ kudlaGreenFiniteSum a N τ) atTop (𝓝 (kudlaGreenSum a τ)) := by
  have hsum : HasSum ((fun m : ℕ+ ↦ kudlaGreenMode a m (τ : ℂ)) ∘ natEquivPNat)
      (kudlaGreenSum a τ) := by
    rw [natEquivPNat.hasSum_iff]
    exact (summable_kudlaGreenSum ha τ).hasSum
  exact hsum.tendsto_sum_nat

/-- `1`-periodicity of each individual Kudla–Green mode: `z ↦ z + 1` leaves every mode invariant. -/
@[simp]
theorem kudlaGreenMode_add_one (a : ℕ → ℂ) (m : ℕ+) (z : ℂ) :
    kudlaGreenMode a m (z + 1) = kudlaGreenMode a m z := by
  unfold kudlaGreenMode
  have hre : (z + 1).re = z.re + 1 := by simp
  have him : (z + 1).im = z.im := by simp
  rw [hre, him]
  have hexp :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((z.re + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z.re : ℂ)) := by
    have hsplit :
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((z.re + 1 : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z.re : ℂ) +
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  rw [hexp]

/-- `1`-periodicity of `kudlaGreenFn`: `kudlaGreenFn a (z + 1) = kudlaGreenFn a z`. -/
@[simp]
theorem kudlaGreenFn_add_one (a : ℕ → ℂ) (z : ℂ) :
    kudlaGreenFn a (z + 1) = kudlaGreenFn a z := by
  unfold kudlaGreenFn
  exact tsum_congr fun m ↦ kudlaGreenMode_add_one a m z

/-- `1`-periodicity of `kudlaGreenSum` on `ℍ` under horizontal translation by `1`. -/
@[simp]
theorem kudlaGreenSum_vadd_one (a : ℕ → ℂ) (τ : UpperHalfPlane) :
    kudlaGreenSum a ((1 : ℝ) +ᵥ τ) = kudlaGreenSum a τ := by
  have hcoe : (((1 : ℝ) +ᵥ τ : UpperHalfPlane) : ℂ) = (τ : ℂ) + 1 := by
    simp [UpperHalfPlane.coe_vadd, add_comm]
  rw [kudlaGreenSum_eq_kudlaGreenFn, kudlaGreenSum_eq_kudlaGreenFn, hcoe, kudlaGreenFn_add_one]

/-- Continuity of `kudlaGreenFn a` on the upper half-plane `{z : ℂ | 0 < z.im}` via the
Weierstrass M-test and strict antitonicity of `E₁`. -/
theorem continuousOn_kudlaGreenFn {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    ContinuousOn (kudlaGreenFn a) {z : ℂ | 0 < z.im} := by
  have hmode_cont : ∀ m : ℕ+, ContinuousOn (kudlaGreenMode a m) {z : ℂ | 0 < z.im} := by
    intro m
    have hE1_cont : ContinuousOn (fun y : ℝ ↦ archimedeanGreenTerm m y) (Set.Ioi 0) :=
      fun y hy ↦ (hasDerivAt_archimedeanGreenTerm m.2 hy).continuousAt.continuousWithinAt
    have hterm_cont : ContinuousOn (fun z : ℂ ↦ (archimedeanGreenTerm m z.im : ℂ))
        {z : ℂ | 0 < z.im} :=
      Complex.continuous_ofReal.comp_continuousOn
        (hE1_cont.comp Complex.continuous_im.continuousOn (fun _ hz ↦ hz))
    have hexp_cont : Continuous (fun z : ℂ ↦
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z.re : ℂ))) := by fun_prop
    exact (continuousOn_const.mul hterm_cont).mul hexp_cont.continuousOn
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.im := hz₀
  set y₀ : ℝ := z₀.im / 2
  have hy₀ : 0 < y₀ := half_pos hz₀_pos
  let S : Set ℂ := {z : ℂ | y₀ < z.im}
  have hS_open : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hz₀_mem : z₀ ∈ S := show z₀.im / 2 < z₀.im by linarith
  have hS_sub : S ⊆ {z : ℂ | 0 < z.im} := fun _ hz ↦ lt_trans hy₀ hz
  have hu_sum : Summable (fun m : ℕ+ ↦ ‖a m‖ * archimedeanGreenTerm m y₀) := by
    have h := summable_norm_kudlaGreenMode ha (z := (y₀ : ℂ) * Complex.I) (by simpa using hy₀)
    refine h.congr fun m ↦ ?_
    simp
  have hbound : ∀ m : ℕ+, ∀ z ∈ S,
      ‖kudlaGreenMode a m z‖ ≤ ‖a m‖ * archimedeanGreenTerm m y₀ := by
    intro m z hz
    rw [norm_kudlaGreenMode]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.2
    have hc_pos : 0 < 4 * Real.pi * (m : ℝ) := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
    exact (expIntegralOne_lt_expIntegralOne (mul_pos hc_pos hy₀)
      (mul_lt_mul_of_pos_left hz hc_pos)).le
  have hcont_S : ContinuousOn (kudlaGreenFn a) S :=
    continuousOn_tsum (fun m ↦ (hmode_cont m).mono hS_sub) hu_sum hbound
  exact (hcont_S.continuousAt (hS_open.mem_nhds hz₀_mem)).continuousWithinAt

/-- Continuity of `kudlaGreenSum a : ℍ → ℂ` on the upper half-plane `ℍ`. -/
theorem continuous_kudlaGreenSum {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    Continuous (kudlaGreenSum a) :=
  (continuousOn_kudlaGreenFn ha).comp_continuous UpperHalfPlane.continuous_coe fun τ ↦ τ.im_pos

end KudlaGreenSeries

/-! ### 2. Horizontal Fourier Coefficient Extraction and Strict Non-Holomorphicity -/

section FourierExtractionAndNonHolomorphicity

/-- Horizontal `m`-th Fourier coefficient projection on `[0, 1]` at height `y`:
`∫ x in (0 : ℝ)..1, f (x + y * I) * exp (-2π i m x)`. -/
@[expose]
def horizontalFourierCoeff (f : ℂ → ℂ) (m : ℕ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    f ((x : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))

/-- Exact Fourier orthogonality on `[0, 1]`:
`∫ x in 0..1, exp (2π i (k - m) x) = if k = m then 1 else 0`. -/
theorem integral_cexp_two_pi_I_mul_sub (k m : ℕ) :
    (∫ x in (0 : ℝ)..1,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))) =
      if k = m then (1 : ℂ) else 0 := by
  by_cases hkm : k = m
  · subst hkm
    simp only [↓reduceIte]
    have h1 : ∀ x : ℝ,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))) = 1 := fun x ↦ by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp_rw [h1]
    simp
  · simp only [hkm, ↓reduceIte]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) - (m : ℂ))
    have hkm_c : (k : ℂ) - (m : ℂ) ≠ 0 := fun h0 ↦ hkm (Nat.cast_injective (sub_eq_zero.mp h0))
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) hkm_c
      exact_mod_cast Real.pi_ne_zero
    have hfun :
        (fun x : ℝ ↦
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))) =
          fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) := by
      funext x
      rw [← Complex.exp_add]
      congr 1
      dsimp [c]
      ring
    rw [hfun, _root_.integral_exp_mul_complex hc]
    have hexp_c : Complex.exp c = 1 := by
      have harg : c = (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp [hexp_c]

/-- Unified horizontal Fourier coefficient extraction for all `m : ℕ` (`m = 0` vanishes;
`m ≥ 1` extracts `a m * archimedeanGreenTerm m y`). -/
theorem horizontalFourierCoeff_kudlaGreenFn_nat {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ r) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    horizontalFourierCoeff (kudlaGreenFn a) m y =
      if m = 0 then 0 else a m * (archimedeanGreenTerm m y : ℂ) := by
  let F : ℕ+ → ℝ → ℂ := fun k x ↦
    kudlaGreenMode a k ((x : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))
  let bound : ℕ+ → ℝ → ℝ := fun k _ ↦ ‖a k‖ * archimedeanGreenTerm k y
  have hbound_sum : Summable (fun k : ℕ+ ↦ ‖a k‖ * archimedeanGreenTerm k y) := by
    have h := summable_norm_kudlaGreenMode ha (z := (y : ℂ) * Complex.I) (by simpa using hy)
    exact h.congr fun k ↦ by simp
  have hF_meas : ∀ k : ℕ+, AEStronglyMeasurable (F k) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    intro k
    have hcont : Continuous (F k) := by
      have heq :
          F k = fun x : ℝ ↦
            a k * (archimedeanGreenTerm k y : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))) := by
        funext x
        simp [F, kudlaGreenMode]
      rw [heq]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hF_bound : ∀ k : ℕ+, ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → ‖F k x‖ ≤ bound k x := by
    intro k
    refine ae_of_all _ fun x _ ↦ ?_
    have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    have hneg_norm :
        ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))‖ = 1 := by
      have harg :
          -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) =
            (((-(2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simp only [F, bound, norm_mul, norm_kudlaGreenMode, him, hneg_norm, mul_one, le_refl]
  have hlim :
      ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
        HasSum (fun k : ℕ+ ↦ F k x)
          (kudlaGreenFn a ((x : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))) :=
    ae_of_all _ fun x _ ↦ (summable_kudlaGreenFn ha (by simpa using hy)).hasSum.mul_right _
  have hbound_int : IntervalIntegrable (fun t : ℝ ↦ ∑' k : ℕ+, bound k t) volume 0 1 := by
    change IntervalIntegrable (fun _ : ℝ ↦ ∑' k : ℕ+, ‖a k‖ * archimedeanGreenTerm k y) volume 0 1
    exact intervalIntegrable_const
  have hhasSum :
      HasSum (fun k : ℕ+ ↦ ∫ x in (0 : ℝ)..1, F k x)
        (horizontalFourierCoeff (kudlaGreenFn a) m y) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas hF_bound
      (ae_of_all _ fun _ _ ↦ hbound_sum) hbound_int hlim
  have hterm :
      ∀ k : ℕ+, (∫ x in (0 : ℝ)..1, F k x) =
        if (k : ℕ) = m then a m * (archimedeanGreenTerm m y : ℂ) else 0 := by
    intro k
    have hrewrite :
        (fun x : ℝ ↦ F k x) = fun x : ℝ ↦
          (a k * (archimedeanGreenTerm k y : ℂ)) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))) := by
      funext x
      simp [F, kudlaGreenMode, mul_assoc]
    rw [hrewrite, intervalIntegral.integral_const_mul, integral_cexp_two_pi_I_mul_sub]
    by_cases hkm : (k : ℕ) = m
    · simp [hkm]
    · simp [hkm]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [↓reduceIte]
    have hzero : ∀ k : ℕ+, (∫ x in (0 : ℝ)..1, F k x) = 0 := fun k ↦ by rw [hterm k]; simp
    exact hhasSum.unique (by simp_rw [hzero]; exact hasSum_zero)
  · simp only [hm0, ↓reduceIte]
    let mp : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm0⟩
    have hterm' :
        (fun k : ℕ+ ↦ ∫ x in (0 : ℝ)..1, F k x) =
          fun k : ℕ+ ↦ if k = mp then a m * (archimedeanGreenTerm m y : ℂ) else 0 := by
      funext k
      rw [hterm k]
      by_cases hk : k = mp
      · subst hk
        rw [show (mp : ℕ) = m from rfl]
        simp
      · have hne : (k : ℕ) ≠ m := fun h ↦ hk (Subtype.ext h)
        simp [hk, hne]
    exact hhasSum.unique (by rw [hterm']; exact hasSum_ite_eq mp _)

/-- Exact horizontal Fourier coefficient extraction for `kudlaGreenFn a` at positive mode `m : ℕ+`
and height `y > 0`. -/
theorem horizontalFourierCoeff_kudlaGreenFn {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ r) (m : ℕ+) {y : ℝ} (hy : 0 < y) :
    horizontalFourierCoeff (kudlaGreenFn a) m y = a m * (archimedeanGreenTerm m y : ℂ) := by
  simpa [m.2.ne'] using horizontalFourierCoeff_kudlaGreenFn_nat ha m hy

/-- Vanishing of the zero-th horizontal Fourier mode of `kudlaGreenFn a` at every `y > 0`. -/
theorem horizontalFourierCoeff_kudlaGreenFn_zero {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ r) {y : ℝ} (hy : 0 < y) :
    horizontalFourierCoeff (kudlaGreenFn a) 0 y = 0 := by
  simpa using horizontalFourierCoeff_kudlaGreenFn_nat ha 0 hy

/-- Exact horizontal Fourier extraction phrased directly on `kudlaGreenSum a : ℍ → ℂ`. -/
theorem horizontalFourierCoeff_kudlaGreenSum {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ r) (m : ℕ+) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1,
      kudlaGreenSum a ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))) =
      a m * (archimedeanGreenTerm m y : ℂ) :=
  horizontalFourierCoeff_kudlaGreenFn ha m hy

/-- Horizontal partial derivative `∂_x` of a single Kudla–Green mode `kudlaGreenMode a m`. -/
theorem hasDerivAt_kudlaGreenMode_re (a : ℕ → ℂ) (m : ℕ+) (z : ℂ) :
    HasDerivAt (fun x : ℝ ↦ kudlaGreenMode a m ((x : ℂ) + (z.im : ℂ) * Complex.I))
      (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * kudlaGreenMode a m z) z.re := by
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
  have hfun :
      (fun x : ℝ ↦ kudlaGreenMode a m ((x : ℂ) + (z.im : ℂ) * Complex.I)) =
        fun x : ℝ ↦ (a m * (archimedeanGreenTerm m z.im : ℂ)) * Complex.exp (c * (x : ℂ)) := by
    funext x; simp [kudlaGreenMode, c]
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c z.re := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := z.re)).const_mul c
  have hmul :=
    ((Complex.hasDerivAt_exp (c * (z.re : ℂ))).comp z.re hlin).const_mul
      (a m * (archimedeanGreenTerm m z.im : ℂ))
  have hval :
      a m * (archimedeanGreenTerm m z.im : ℂ) * (Complex.exp (c * (z.re : ℂ)) * c) =
        c * kudlaGreenMode a m z := by unfold kudlaGreenMode; ring
  rw [hval] at hmul
  exact hmul

/-- Vertical partial derivative `∂_y` of a single Kudla–Green mode `kudlaGreenMode a m` at
`z` with `0 < z.im`. -/
theorem hasDerivAt_kudlaGreenMode_im (a : ℕ → ℂ) (m : ℕ+) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun y : ℝ ↦ kudlaGreenMode a m ((z.re : ℂ) + (y : ℂ) * Complex.I))
      (a m * ((-(Real.exp (-(4 * Real.pi * (m : ℝ) * z.im)) / z.im) : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z.re : ℂ))) z.im := by
  have hfun :
      (fun y : ℝ ↦ kudlaGreenMode a m ((z.re : ℂ) + (y : ℂ) * Complex.I)) =
        fun y : ℝ ↦
          (a m * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z.re : ℂ))) *
            (archimedeanGreenTerm m y : ℂ) := by
    funext y
    simp only [kudlaGreenMode, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring
  rw [hfun]
  have hmul := (hasDerivAt_archimedeanGreenTerm m.2 hz).ofReal_comp.const_mul
    (a m * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z.re : ℂ)))
  have hval :
      a m * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z.re : ℂ)) *
          (((-(Real.exp (-(4 * Real.pi * (m : ℝ) * z.im)) / z.im) : ℝ) : ℂ)) =
        a m * ((-(Real.exp (-(4 * Real.pi * (m : ℝ) * z.im)) / z.im) : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z.re : ℂ)) := by ring
  rw [← hval]
  exact hmul

/-- **Pointwise Cauchy–Riemann failure**: whenever `a m ≠ 0`, the `m`-th Kudla–Green mode
`kudlaGreenMode a m` fails to be complex-differentiable at EVERY point `z` with `0 < z.im`. -/
theorem not_differentiableAt_kudlaGreenMode {a : ℕ → ℂ} {m : ℕ+} (ham : a m ≠ 0) {z : ℂ}
    (hz : 0 < z.im) :
    ¬ DifferentiableAt ℂ (kudlaGreenMode a m) z := by
  intro hdiff
  set f' : ℂ := deriv (kudlaGreenMode a m) z
  have hf'_pt : HasFDerivAt (kudlaGreenMode a m)
      ((ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ)
      ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
    rw [Complex.re_add_im z]
    exact hdiff.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hpath_re : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * Complex.I) (1 : ℂ) z.re := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * Complex.I)
  have hpath_im : HasDerivAt (fun y : ℝ ↦ (z.re : ℂ) + (y : ℂ) * Complex.I) Complex.I z.im := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * Complex.I) Complex.I z.im := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I
    simpa using h1.const_add (z.re : ℂ)
  have hcomp_re :
      HasDerivAt (fun x : ℝ ↦ kudlaGreenMode a m ((x : ℂ) + (z.im : ℂ) * Complex.I)) f' z.re := by
    simpa [Function.comp_def] using (hf'_pt.comp z.re hpath_re.hasFDerivAt).hasDerivAt
  have hcomp_im :
      HasDerivAt (fun y : ℝ ↦ kudlaGreenMode a m ((z.re : ℂ) + (y : ℂ) * Complex.I))
        (Complex.I * f') z.im := by
    simpa [Function.comp_def] using (hf'_pt.comp z.im hpath_im.hasFDerivAt).hasDerivAt
  have heq_re := hcomp_re.unique (hasDerivAt_kudlaGreenMode_re a m z)
  have heq_im := hcomp_im.unique (hasDerivAt_kudlaGreenMode_im a m hz)
  rw [heq_re] at heq_im
  unfold kudlaGreenMode at heq_im
  have hfactor :
      a m * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z.re : ℂ)) ≠ 0 :=
    mul_ne_zero ham (Complex.exp_ne_zero _)
  have hcr :
      (((-(2 * Real.pi * (m : ℝ) * archimedeanGreenTerm m z.im) : ℝ) : ℂ)) =
        (((-(Real.exp (-(4 * Real.pi * (m : ℝ) * z.im)) / z.im) : ℝ) : ℂ)) := by
    apply mul_left_cancel₀ hfactor
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast at heq_im ⊢
    linear_combination
      -(2 * (Real.pi : ℂ) * (m : ℂ) * a m * (archimedeanGreenTerm m z.im : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z.re : ℂ))) * hI2 + heq_im
  have hreal :
      2 * Real.pi * (m : ℝ) * archimedeanGreenTerm m z.im =
        Real.exp (-(4 * Real.pi * (m : ℝ) * z.im)) / z.im := by
    linarith [Complex.ofReal_injective hcr]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.2
  have hle :
      2 * Real.pi * (m : ℝ) * archimedeanGreenTerm m z.im ≤
        (1 / 2 : ℝ) * (Real.exp (-(4 * Real.pi * (m : ℝ) * z.im)) / z.im) := by
    have hmul := mul_le_mul_of_nonneg_left (archimedeanGreenTerm_sandwich m.2 hz).2
      (by positivity : 0 ≤ 2 * Real.pi * (m : ℝ))
    have hsimp :
        2 * Real.pi * (m : ℝ) *
            (Real.exp (-(4 * Real.pi * (m : ℝ) * z.im)) / (4 * Real.pi * (m : ℝ) * z.im)) =
          (1 / 2 : ℝ) * (Real.exp (-(4 * Real.pi * (m : ℝ) * z.im)) / z.im) := by
      field_simp [Real.pi_ne_zero, hm_pos.ne', hz.ne']; ring
    exact hmul.trans_eq hsimp
  have hexp_pos : 0 < Real.exp (-(4 * Real.pi * (m : ℝ) * z.im)) / z.im := by positivity
  linarith

/-- **Global strict non-holomorphicity of `kudlaGreenFn a`**: whenever `a` has polynomial growth
and some mode `a m ≠ 0` (`m : ℕ+`), `kudlaGreenFn a` is NOT holomorphic on `{z : ℂ | 0 < z.im}`
(proved via Cauchy's rectangle theorem, `1`-periodicity, and Fourier mode extraction). -/
theorem not_differentiableOn_kudlaGreenFn {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ r) {m : ℕ+} (ham : a m ≠ 0) :
    ¬ DifferentiableOn ℂ (kudlaGreenFn a) {z : ℂ | 0 < z.im} := by
  intro hdiff
  let g : ℂ → ℂ := fun z ↦
    kudlaGreenFn a z * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z))
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.im} :=
    hdiff.mul ((differentiable_id.const_mul _).neg.cexp.differentiableOn)
  have hg_per : ∀ z : ℂ, g (z + 1) = g z := fun z ↦ by
    dsimp [g]; rw [kudlaGreenFn_add_one]
    have harg : -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z + 1)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z) +
          ((-(m : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.2
  set y₁ : ℝ := 1 / (4 * Real.pi * (m : ℝ))
  set y₂ : ℝ := 1 / (Real.pi * (m : ℝ))
  have hy₁ : 0 < y₁ := by positivity
  have hy₂ : 0 < y₂ := by positivity
  have hy_lt : y₁ < y₂ := by
    dsimp [y₁, y₂]; have hpi : 0 < Real.pi * (m : ℝ) := mul_pos Real.pi_pos hm_pos
    rw [div_lt_div_iff₀ (by linarith) hpi]; linarith
  let z₁ : ℂ := (0 : ℂ) + (y₁ : ℂ) * Complex.I
  let z₂ : ℂ := (1 : ℂ) + (y₂ : ℂ) * Complex.I
  have hrect_sub : uIcc z₁.re z₂.re ×ℂ uIcc z₁.im z₂.im ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦ by
    have him_mem : z.im ∈ uIcc y₁ y₂ := by simpa [z₁, z₂] using hz.2
    rw [Set.uIcc_of_le hy_lt.le] at him_mem; exact lt_of_lt_of_le hy₁ him_mem.1
  have hcauchy :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z₁ z₂ (hg_diff.mono hrect_sub)
  have hz_coords : z₁.re = 0 ∧ z₂.re = 1 ∧ z₁.im = y₁ ∧ z₂.im = y₂ := by simp [z₁, z₂]
  rw [hz_coords.1, hz_coords.2.1, hz_coords.2.2.1, hz_coords.2.2.2] at hcauchy
  have hverts :
      (∫ y : ℝ in y₁..y₂, g ((1 : ℝ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in y₁..y₂, g ((0 : ℝ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [show ((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I = ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I + 1 by
        push_cast; ring, hg_per]
  rw [hverts] at hcauchy
  have hhoriz :
      (∫ x : ℝ in (0 : ℝ)..1, g ((x : ℂ) + (y₁ : ℂ) * Complex.I)) =
        ∫ x : ℝ in (0 : ℝ)..1, g ((x : ℂ) + (y₂ : ℂ) * Complex.I) :=
    sub_eq_zero.mp (by simpa [sub_self, add_zero] using hcauchy)
  have heval : ∀ y : ℝ, 0 < y →
      (∫ x : ℝ in (0 : ℝ)..1, g ((x : ℂ) + (y : ℂ) * Complex.I)) =
        (Real.exp (2 * Real.pi * (m : ℝ) * y) : ℂ) * (a m * (archimedeanGreenTerm m y : ℂ)) := by
    intro y hy
    have hfun : (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * Complex.I)) = fun x : ℝ ↦
        (Real.exp (2 * Real.pi * (m : ℝ) * y) : ℂ) *
          (kudlaGreenFn a ((x : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))) := by
      funext x; dsimp [g]
      have harg : -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) =
          ((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ) +
            -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) := by
        push_cast; linear_combination -(2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ)) * Complex.I_mul_I
      rw [harg, Complex.exp_add, Complex.ofReal_exp]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    exact congrArg _ (horizontalFourierCoeff_kudlaGreenFn ha m hy)
  rw [heval y₁ hy₁, heval y₂ hy₂] at hhoriz
  have hreal_eq : Real.exp (2 * Real.pi * (m : ℝ) * y₁) * archimedeanGreenTerm m y₁ =
      Real.exp (2 * Real.pi * (m : ℝ) * y₂) * archimedeanGreenTerm m y₂ :=
    Complex.ofReal_injective (mul_left_cancel₀ ham (by
      rw [Complex.ofReal_mul, Complex.ofReal_mul]; linear_combination hhoriz))
  have harg1 : 4 * Real.pi * (m : ℝ) * y₁ = 1 := by
    dsimp [y₁]; field_simp [Real.pi_ne_zero, hm_pos.ne']
  have harg2 : 4 * Real.pi * (m : ℝ) * y₂ = 4 := by
    dsimp [y₂]; field_simp [Real.pi_ne_zero, hm_pos.ne']
  have hlow : Real.exp (-(1 / 2 : ℝ)) / 2 ≤
      Real.exp (2 * Real.pi * (m : ℝ) * y₁) * archimedeanGreenTerm m y₁ := by
    rw [archimedeanGreenTerm_eq, harg1, show 2 * Real.pi * (m : ℝ) * y₁ = 1 / 2 by linarith]
    have hmul := mul_le_mul_of_nonneg_left expIntegralOne_one_exp_bounds.1 (Real.exp_pos (1 / 2)).le
    have hsimp : Real.exp (1 / 2) * (Real.exp (-1) / 2) = Real.exp (-(1 / 2 : ℝ)) / 2 := by
      rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  have hup : Real.exp (2 * Real.pi * (m : ℝ) * y₂) * archimedeanGreenTerm m y₂ ≤
      Real.exp (-2) / 4 := by
    rw [archimedeanGreenTerm_eq, harg2, show 2 * Real.pi * (m : ℝ) * y₂ = 2 by linarith]
    have hmul := mul_le_mul_of_nonneg_left
      (expIntegralOne_le_exp_div (by norm_num : (0 : ℝ) < 4)) (Real.exp_pos 2).le
    have hsimp : Real.exp 2 * (Real.exp (-4) / 4) = Real.exp (-2) / 4 := by
      rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  have hgap : Real.exp (-2) / 4 < Real.exp (-(1 / 2 : ℝ)) / 2 := by
    have hexp_lt : Real.exp (-2) < Real.exp (-(1 / 2 : ℝ)) := Real.exp_lt_exp.mpr (by norm_num)
    linarith [Real.exp_pos (-(1 / 2 : ℝ))]
  linarith

/-- Sharp characterization of holomorphicity: for polynomially bounded `a`, `kudlaGreenFn a` is
holomorphic on `{z : ℂ | 0 < z.im}` if and only if every positive mode `a m` (`m : ℕ+`) vanishes. -/
theorem differentiableOn_kudlaGreenFn_iff {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ r) :
    DifferentiableOn ℂ (kudlaGreenFn a) {z : ℂ | 0 < z.im} ↔ ∀ m : ℕ+, a m = 0 := by
  constructor
  · intro hdiff m
    by_contra ham
    exact not_differentiableOn_kudlaGreenFn ha ham hdiff
  · intro hzero
    have hfn : kudlaGreenFn a = 0 := by
      funext z
      simp [kudlaGreenFn, kudlaGreenMode, hzero]
    rw [hfn]
    exact differentiableOn_const (0 : ℂ)

end FourierExtractionAndNonHolomorphicity

/-! ### 3. Borcherds Regularized Vertical Pairing, Tail Bounds, and KR Degree Comparisons -/

section BorcherdsVerticalPairing

/-- Truncated Borcherds–Kudla vertical Mellin pairing on `[y₀, Y]` at mode `m` and real spectral
parameter `s`: `∫ y in y₀..Y, a m * E₁(4π m y) * y ^ (s - 2)`. -/
@[expose]
def borcherdsVerticalPair (a : ℕ → ℂ) (m : ℕ) (s y₀ Y : ℝ) : ℂ :=
  ∫ y in y₀..Y, a m * ((archimedeanGreenTerm m y * y ^ (s - 2) : ℝ) : ℂ)

/-- Vanishing of the zero-width vertical pairing `borcherdsVerticalPair a m s y₀ y₀ = 0`. -/
@[simp] theorem borcherdsVerticalPair_self (a : ℕ → ℂ) (m : ℕ) (s y₀ : ℝ) :
    borcherdsVerticalPair a m s y₀ y₀ = 0 := by simp [borcherdsVerticalPair]

/-- Infinite-horizon Borcherds–Kudla vertical Mellin pairing on `(y₀, ∞)`:
`∫ y in Set.Ioi y₀, a m * E₁(4π m y) * y ^ (s - 2)`. -/
@[expose]
def borcherdsVerticalLimit (a : ℕ → ℂ) (m : ℕ) (s y₀ : ℝ) : ℂ :=
  ∫ y in Set.Ioi y₀, a m * ((archimedeanGreenTerm m y * y ^ (s - 2) : ℝ) : ℂ)

/-- Regularized Borcherds–Kudla arithmetic pairing combining `krFiniteDegree localMult m` with the
truncated vertical Mellin pairing `borcherdsVerticalPair a m s y₀ Y`. -/
@[expose]
def borcherdsArithPair (localMult : ℕ → ℕ → ℝ) (a : ℕ → ℂ) (m : ℕ) (s y₀ Y : ℝ) : ℂ :=
  (krFiniteDegree localMult m : ℂ) + borcherdsVerticalPair a m s y₀ Y

private theorem rpow_sub_two_div_self {y : ℝ} (hy : 0 < y) (s : ℝ) :
    y ^ (s - 2) / y = y ^ (s - 3) := by
  rw [show y ^ (s - 2) / y = y ^ (s - 2) / y ^ (1 : ℝ) by rw [Real.rpow_one],
    ← Real.rpow_sub hy]
  congr 1; ring

private theorem norm_borcherdsVerticalLimit_eq (a : ℕ → ℂ) (m : ℕ) (s : ℝ) {Y : ℝ} (hY : 0 < Y) :
    ‖borcherdsVerticalLimit a m s Y‖ =
      ‖a m‖ * ∫ y in Set.Ioi Y, archimedeanGreenTerm m y * y ^ (s - 2) := by
  have hreal_nn : 0 ≤ ∫ y in Set.Ioi Y, archimedeanGreenTerm m y * y ^ (s - 2) := by
    refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
    exact mul_nonneg (archimedeanGreenTerm_nonneg _ _) (Real.rpow_pos_of_pos (lt_trans hY hy) _).le
  unfold borcherdsVerticalLimit
  rw [integral_const_mul, integral_complex_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hreal_nn]

private theorem rpow_mul_exp_bound {m : ℕ} (hm : 1 ≤ m) (s : ℝ) {Y y : ℝ} (hY : 0 < Y)
    (hYy : Y ≤ y) (hcond : max 0 (s - 3) ≤ 2 * Real.pi * (m : ℝ) * Y) :
    archimedeanGreenTerm m y * y ^ (s - 2) ≤
      (Y ^ (s - 3) * Real.exp (-(2 * Real.pi * (m : ℝ) * Y)) / (4 * Real.pi * (m : ℝ))) *
        Real.exp ((-(2 * Real.pi * (m : ℝ))) * y) := by
  have hy : 0 < y := lt_of_lt_of_le hY hYy
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have h4pm : 0 < 4 * Real.pi * (m : ℝ) := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
  have hup := (archimedeanGreenTerm_sandwich hm hy).2
  set α : ℝ := max 0 (s - 3)
  have hratio_ge : 1 ≤ y / Y := (one_le_div hY).mpr hYy
  have hratio_le_exp : y / Y ≤ Real.exp ((y - Y) / Y) := by
    have h1 := Real.add_one_le_exp ((y - Y) / Y)
    have h2 : (y - Y) / Y + 1 = y / Y := by field_simp [hY.ne']; ring
    linarith
  have hrpow_ratio : (y / Y) ^ (s - 3) ≤ Real.exp (2 * Real.pi * (m : ℝ) * (y - Y)) := by
    have h1 : (y / Y) ^ (s - 3) ≤ (y / Y) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hratio_ge (le_max_right _ _)
    have h2 : (y / Y) ^ α ≤ (Real.exp ((y - Y) / Y)) ^ α :=
      Real.rpow_le_rpow (by positivity) hratio_le_exp (le_max_left _ _)
    have h3 : (Real.exp ((y - Y) / Y)) ^ α = Real.exp (α * ((y - Y) / Y)) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    have h4 : α * ((y - Y) / Y) ≤ 2 * Real.pi * (m : ℝ) * (y - Y) := by
      have hdiv : α / Y ≤ 2 * Real.pi * (m : ℝ) := (div_le_iff₀ hY).mpr hcond
      calc
        α * ((y - Y) / Y) = (α / Y) * (y - Y) := by ring
        _ ≤ 2 * Real.pi * (m : ℝ) * (y - Y) :=
          mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hYy)
    exact h1.trans (h2.trans (by rw [h3]; exact Real.exp_le_exp.mpr h4))
  have hy_split : y ^ (s - 2) / y = Y ^ (s - 3) * (y / Y) ^ (s - 3) := by
    rw [Real.div_rpow hy.le hY.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hY _).ne',
      rpow_sub_two_div_self hy s]
  calc
    archimedeanGreenTerm m y * y ^ (s - 2)
        ≤ (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y)) * y ^ (s - 2) :=
          mul_le_mul_of_nonneg_right hup (Real.rpow_pos_of_pos hy _).le
    _ = (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ))) *
          (y ^ (s - 2) / y) := by field_simp [h4pm.ne', hy.ne']
    _ = (Y ^ (s - 3) / (4 * Real.pi * (m : ℝ))) *
          (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) * (y / Y) ^ (s - 3)) := by
          rw [hy_split]
          ring
    _ ≤ (Y ^ (s - 3) / (4 * Real.pi * (m : ℝ))) *
          (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) *
            Real.exp (2 * Real.pi * (m : ℝ) * (y - Y))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow_ratio (Real.exp_pos _).le) (by positivity)
    _ = (Y ^ (s - 3) * Real.exp (-(2 * Real.pi * (m : ℝ) * Y)) / (4 * Real.pi * (m : ℝ))) *
          Real.exp ((-(2 * Real.pi * (m : ℝ))) * y) := by
          rw [← Real.exp_add,
            show -(4 * Real.pi * (m : ℝ) * y) + 2 * Real.pi * (m : ℝ) * (y - Y) =
              -(2 * Real.pi * (m : ℝ) * Y) + (-(2 * Real.pi * (m : ℝ))) * y by ring,
            Real.exp_add]
          ring

/-- Lebesgue integrability of the real Borcherds vertical kernel `y ↦ E₁(4π m y) * y ^ (s - 2)`
on `Set.Ioi y₀` for EVERY real `s : ℝ`, every `m ≥ 1`, and every `y₀ > 0`. -/
theorem integrableOn_borcherdsVertical_real {m : ℕ} (hm : 1 ≤ m) (s : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    IntegrableOn (fun y : ℝ ↦ archimedeanGreenTerm m y * y ^ (s - 2)) (Set.Ioi y₀) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have h2pm : 0 < 2 * Real.pi * (m : ℝ) := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
  set Y₁ : ℝ := max y₀ (max 0 (s - 3) / (2 * Real.pi * (m : ℝ)) + 1)
  have hy₀_le : y₀ ≤ Y₁ := le_max_left _ _
  have hY₁_pos : 0 < Y₁ := lt_of_lt_of_le hy₀ hy₀_le
  have hcond : max 0 (s - 3) ≤ 2 * Real.pi * (m : ℝ) * Y₁ := by
    have h1 : max 0 (s - 3) / (2 * Real.pi * (m : ℝ)) ≤ Y₁ :=
      le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)
    linarith [(div_le_iff₀ h2pm).mp h1]
  have hcont_E1 : ContinuousOn (fun y : ℝ ↦ archimedeanGreenTerm m y) (Set.Ioi 0) :=
    fun y hy ↦ (hasDerivAt_archimedeanGreenTerm hm hy).continuousAt.continuousWithinAt
  have hcont_rpow : ContinuousOn (fun y : ℝ ↦ y ^ (s - 2)) (Set.Ioi 0) :=
    fun y hy ↦ (Real.continuousAt_rpow_const y (s - 2) (Or.inl hy.ne')).continuousWithinAt
  have hcont_pos : ContinuousOn (fun y : ℝ ↦ archimedeanGreenTerm m y * y ^ (s - 2)) (Set.Ioi 0) :=
    hcont_E1.mul hcont_rpow
  have hint_ioc :
      IntegrableOn (fun y : ℝ ↦ archimedeanGreenTerm m y * y ^ (s - 2)) (Set.Ioc y₀ Y₁) := by
    have hsub : Set.Icc y₀ Y₁ ⊆ Set.Ioi 0 := fun _ hy ↦ lt_of_lt_of_le hy₀ hy.1
    exact ((hcont_pos.mono hsub).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_ioi :
      IntegrableOn (fun y : ℝ ↦ archimedeanGreenTerm m y * y ^ (s - 2)) (Set.Ioi Y₁) := by
    let C₀ : ℝ := Y₁ ^ (s - 3) * Real.exp (-(2 * Real.pi * (m : ℝ) * Y₁)) / (4 * Real.pi * (m : ℝ))
    have hdom : IntegrableOn (fun y : ℝ ↦ C₀ * Real.exp ((-(2 * Real.pi * (m : ℝ))) * y))
        (Set.Ioi Y₁) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h2pm) Y₁).const_mul C₀
    refine hdom.mono' ((hcont_pos.mono (fun _ hy ↦ lt_trans hY₁_pos hy)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := lt_trans hY₁_pos hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (archimedeanGreenTerm_nonneg _ _)
      (Real.rpow_pos_of_pos hy_pos _).le)]
    exact rpow_mul_exp_bound hm s hY₁_pos hy.le hcond
  have hunion : Set.Ioi y₀ = Set.Ioc y₀ Y₁ ∪ Set.Ioi Y₁ := (Set.Ioc_union_Ioi_eq_Ioi hy₀_le).symm
  rw [hunion]
  exact hint_ioc.union hint_ioi

/-- Lebesgue integrability of the complex Borcherds vertical integrand on `Set.Ioi y₀` for every
`s : ℝ`, `m ≥ 1`, and `y₀ > 0`. -/
theorem integrableOn_borcherdsVertical_integrand (a : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) (s : ℝ)
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    IntegrableOn (fun y : ℝ ↦ a m * ((archimedeanGreenTerm m y * y ^ (s - 2) : ℝ) : ℂ))
      (Set.Ioi y₀) :=
  (integrableOn_borcherdsVertical_real hm s hy₀).ofReal.const_mul (a m)

/-- Exact splitting identity `borcherdsVerticalPair a m s y₀ Y =
borcherdsVerticalLimit a m s y₀ - borcherdsVerticalLimit a m s Y` for `0 < y₀ ≤ Y`. -/
theorem borcherdsVerticalPair_eq_sub (a : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) {y₀ Y : ℝ}
    (hy₀ : 0 < y₀) (hY : y₀ ≤ Y) :
    borcherdsVerticalPair a m s y₀ Y =
      borcherdsVerticalLimit a m s y₀ - borcherdsVerticalLimit a m s Y := by
  have hY_pos : 0 < Y := lt_of_lt_of_le hy₀ hY
  have hint_y₀ := integrableOn_borcherdsVertical_integrand a hm s hy₀
  have hint_Y := integrableOn_borcherdsVertical_integrand a hm s hY_pos
  have hint_ioc :
      IntegrableOn (fun y : ℝ ↦ a m * ((archimedeanGreenTerm m y * y ^ (s - 2) : ℝ) : ℂ))
        (Set.Ioc y₀ Y) := hint_y₀.mono_set Set.Ioc_subset_Ioi_self
  unfold borcherdsVerticalPair borcherdsVerticalLimit
  rw [intervalIntegral.integral_of_le hY]
  have hunion : Set.Ioi y₀ = Set.Ioc y₀ Y ∪ Set.Ioi Y := (Set.Ioc_union_Ioi_eq_Ioi hY).symm
  rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ioc hint_Y]
  ring

/-- Sharp quantitative exponential tail bound for `borcherdsVerticalLimit` when `s ≤ 3` (including
canonical integer weights `s = 2` and `s = 3`):
`‖borcherdsVerticalLimit a m s Y‖ ≤ (‖a m‖ * Y^(s - 3) / (4π m)^2) * exp (-(4π m Y))`. -/
theorem norm_borcherdsVerticalLimit_le_of_le_three (a : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ≤ 3) {Y : ℝ} (hY : 0 < Y) :
    ‖borcherdsVerticalLimit a m s Y‖ ≤
      (‖a m‖ * Y ^ (s - 3) / (4 * Real.pi * (m : ℝ)) ^ 2) *
        Real.exp (-(4 * Real.pi * (m : ℝ) * Y)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have h4pm : 0 < 4 * Real.pi * (m : ℝ) := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
  have hdom : IntegrableOn (fun y : ℝ ↦
      (Y ^ (s - 3) / (4 * Real.pi * (m : ℝ))) * Real.exp ((-(4 * Real.pi * (m : ℝ))) * y))
      (Set.Ioi Y) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h4pm) Y).const_mul _
  have hreal_le :
      ∫ y in Set.Ioi Y, archimedeanGreenTerm m y * y ^ (s - 2) ≤
        (Y ^ (s - 3) / (4 * Real.pi * (m : ℝ)) ^ 2) * Real.exp (-(4 * Real.pi * (m : ℝ) * Y)) := by
    have hmono :
        ∫ y in Set.Ioi Y, archimedeanGreenTerm m y * y ^ (s - 2) ≤
          ∫ y in Set.Ioi Y, (Y ^ (s - 3) / (4 * Real.pi * (m : ℝ))) *
            Real.exp ((-(4 * Real.pi * (m : ℝ))) * y) := by
      refine setIntegral_mono_on (integrableOn_borcherdsVertical_real hm s hY) hdom
        measurableSet_Ioi fun y hy ↦ ?_
      have hy_pos : 0 < y := lt_trans hY hy
      have hrpow_le : y ^ (s - 3) ≤ Y ^ (s - 3) :=
        Real.rpow_le_rpow_of_nonpos hY hy.le (by linarith)
      calc
        archimedeanGreenTerm m y * y ^ (s - 2)
            ≤ (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y)) *
                y ^ (s - 2) := mul_le_mul_of_nonneg_right
                (archimedeanGreenTerm_sandwich hm hy_pos).2 (Real.rpow_pos_of_pos hy_pos _).le
        _ = (y ^ (s - 3) / (4 * Real.pi * (m : ℝ))) *
              Real.exp ((-(4 * Real.pi * (m : ℝ))) * y) := by
              rw [← rpow_sub_two_div_self hy_pos s, neg_mul]
              field_simp [h4pm.ne', hy_pos.ne']
        _ ≤ (Y ^ (s - 3) / (4 * Real.pi * (m : ℝ))) *
              Real.exp ((-(4 * Real.pi * (m : ℝ))) * y) := by gcongr
    have heval :
        ∫ y in Set.Ioi Y, (Y ^ (s - 3) / (4 * Real.pi * (m : ℝ))) *
            Real.exp ((-(4 * Real.pi * (m : ℝ))) * y) =
          (Y ^ (s - 3) / (4 * Real.pi * (m : ℝ)) ^ 2) *
            Real.exp (-(4 * Real.pi * (m : ℝ) * Y)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr h4pm) Y, neg_div_neg_eq,
        neg_mul]
      ring
    linarith
  rw [norm_borcherdsVerticalLimit_eq a m s hY]
  have hmul := mul_le_mul_of_nonneg_left hreal_le (norm_nonneg (a m))
  linarith [show ‖a m‖ * ((Y ^ (s - 3) / (4 * Real.pi * (m : ℝ)) ^ 2) *
      Real.exp (-(4 * Real.pi * (m : ℝ) * Y))) =
      (‖a m‖ * Y ^ (s - 3) / (4 * Real.pi * (m : ℝ)) ^ 2) *
        Real.exp (-(4 * Real.pi * (m : ℝ) * Y)) by ring]

/-- Universal quantitative exponential tail bound for `borcherdsVerticalLimit` valid for EVERY
real `s : ℝ` once `max 0 (s - 3) ≤ 2 * π * m * Y`:
`‖borcherdsVerticalLimit a m s Y‖ ≤ (‖a m‖ * Y^(s - 3) / (8 π^2 m^2)) * exp (-(4π m Y))`. -/
theorem norm_borcherdsVerticalLimit_le (a : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) {Y : ℝ}
    (hY : 0 < Y) (hcond : max 0 (s - 3) ≤ 2 * Real.pi * (m : ℝ) * Y) :
    ‖borcherdsVerticalLimit a m s Y‖ ≤
      (‖a m‖ * Y ^ (s - 3) / (8 * Real.pi ^ 2 * (m : ℝ) ^ 2)) *
        Real.exp (-(4 * Real.pi * (m : ℝ) * Y)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have h2pm : 0 < 2 * Real.pi * (m : ℝ) := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
  let C₀ : ℝ := Y ^ (s - 3) * Real.exp (-(2 * Real.pi * (m : ℝ) * Y)) / (4 * Real.pi * (m : ℝ))
  have hdom : IntegrableOn (fun y : ℝ ↦ C₀ * Real.exp ((-(2 * Real.pi * (m : ℝ))) * y))
      (Set.Ioi Y) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h2pm) Y).const_mul C₀
  have hreal_le :
      ∫ y in Set.Ioi Y, archimedeanGreenTerm m y * y ^ (s - 2) ≤
        (Y ^ (s - 3) / (8 * Real.pi ^ 2 * (m : ℝ) ^ 2)) *
          Real.exp (-(4 * Real.pi * (m : ℝ) * Y)) := by
    have hmono :
        ∫ y in Set.Ioi Y, archimedeanGreenTerm m y * y ^ (s - 2) ≤
          ∫ y in Set.Ioi Y, C₀ * Real.exp ((-(2 * Real.pi * (m : ℝ))) * y) :=
      setIntegral_mono_on (integrableOn_borcherdsVertical_real hm s hY) hdom
        measurableSet_Ioi fun _ hy ↦ rpow_mul_exp_bound hm s hY hy.le hcond
    have heval :
        ∫ y in Set.Ioi Y, C₀ * Real.exp ((-(2 * Real.pi * (m : ℝ))) * y) =
          (Y ^ (s - 3) / (8 * Real.pi ^ 2 * (m : ℝ) ^ 2)) *
            Real.exp (-(4 * Real.pi * (m : ℝ) * Y)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr h2pm) Y, neg_div_neg_eq,
        neg_mul]
      dsimp [C₀]
      have hexp2 :
          Real.exp (-(2 * Real.pi * (m : ℝ) * Y)) * Real.exp (-(2 * Real.pi * (m : ℝ) * Y)) =
            Real.exp (-(4 * Real.pi * (m : ℝ) * Y)) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (Y ^ (s - 3) / (8 * Real.pi ^ 2 * (m : ℝ) ^ 2)) * hexp2
    linarith
  rw [norm_borcherdsVerticalLimit_eq a m s hY]
  have hmul := mul_le_mul_of_nonneg_left hreal_le (norm_nonneg (a m))
  linarith [show ‖a m‖ * ((Y ^ (s - 3) / (8 * Real.pi ^ 2 * (m : ℝ) ^ 2)) *
      Real.exp (-(4 * Real.pi * (m : ℝ) * Y))) =
      (‖a m‖ * Y ^ (s - 3) / (8 * Real.pi ^ 2 * (m : ℝ) ^ 2)) *
        Real.exp (-(4 * Real.pi * (m : ℝ) * Y)) by ring]

/-- Quantitative truncation tail error bound for `borcherdsVerticalPair a m s y₀ Y`:
for `0 < y₀ ≤ Y` and `max 0 (s - 3) ≤ 2π m Y`,
`‖borcherdsVerticalLimit a m s y₀ - borcherdsVerticalPair a m s y₀ Y‖ ≤ C * exp (-(4π m Y))`. -/
theorem norm_borcherdsVerticalLimit_sub_pair_le (a : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) (s : ℝ)
    {y₀ Y : ℝ} (hy₀ : 0 < y₀) (hY : y₀ ≤ Y)
    (hcond : max 0 (s - 3) ≤ 2 * Real.pi * (m : ℝ) * Y) :
    ‖borcherdsVerticalLimit a m s y₀ - borcherdsVerticalPair a m s y₀ Y‖ ≤
      (‖a m‖ * Y ^ (s - 3) / (8 * Real.pi ^ 2 * (m : ℝ) ^ 2)) *
        Real.exp (-(4 * Real.pi * (m : ℝ) * Y)) := by
  rw [borcherdsVerticalPair_eq_sub a hm s hy₀ hY, sub_sub_cancel]
  exact norm_borcherdsVerticalLimit_le a hm s (lt_of_lt_of_le hy₀ hY) hcond

/-- Exponential vanishing `borcherdsVerticalLimit a m s Y → 0` as `Y → ∞` for every `s : ℝ` and
every `m ≥ 1`. -/
theorem tendsto_borcherdsVerticalLimit_zero (a : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    Tendsto (fun Y : ℝ ↦ borcherdsVerticalLimit a m s Y) atTop (𝓝 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have h2pm : 0 < 2 * Real.pi * (m : ℝ) := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
  have h4pm : 0 < 4 * Real.pi * (m : ℝ) := by linarith
  have hbase : Tendsto (fun Y : ℝ ↦
      (‖a m‖ * Y ^ (s - 3) / (8 * Real.pi ^ 2 * (m : ℝ) ^ 2)) *
        Real.exp (-(4 * Real.pi * (m : ℝ) * Y))) atTop (𝓝 0) := by
    set n : ℕ := Nat.ceil (max 0 (s - 3))
    have hpow_exp : Tendsto (fun Y : ℝ ↦ Y ^ n * Real.exp (-(4 * Real.pi * (m : ℝ) * Y)))
        atTop (𝓝 0) := by
      have hcomp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
        (tendsto_id.const_mul_atTop h4pm)).const_mul ((4 * Real.pi * (m : ℝ)) ^ n)⁻¹
      rw [mul_zero] at hcomp
      refine hcomp.congr' (Filter.Eventually.of_forall fun Y ↦ ?_)
      simp only [Function.comp_apply, id_eq, mul_pow]; field_simp [(pow_pos h4pm n).ne']
    have hnorm : Tendsto (fun Y : ℝ ↦ Y ^ (s - 3) * Real.exp (-(4 * Real.pi * (m : ℝ) * Y)))
        atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hpow_exp
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
        exact mul_nonneg (Real.rpow_pos_of_pos (by linarith) _).le (Real.exp_pos _).le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
        have hrpow : Y ^ (s - 3) ≤ Y ^ n := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hY (le_trans (le_max_right _ _) (Nat.le_ceil _))
        exact mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
    have hscaled := hnorm.const_mul (‖a m‖ / (8 * Real.pi ^ 2 * (m : ℝ) ^ 2))
    rw [mul_zero] at hscaled
    exact hscaled.congr' (Filter.Eventually.of_forall fun Y ↦ by ring)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbase
  filter_upwards [eventually_ge_atTop (max 1 (max 0 (s - 3) / (2 * Real.pi * (m : ℝ))))] with Y hY
  exact norm_borcherdsVerticalLimit_le a hm s
    (lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hY))
    (by linarith [(div_le_iff₀ h2pm).mp (le_trans (le_max_right _ _) hY)])

/-- Exact convergence of the truncated Borcherds vertical pairing
`borcherdsVerticalPair a m s y₀ Y → borcherdsVerticalLimit a m s y₀` as `Y → ∞`. -/
theorem tendsto_borcherdsVerticalPair (a : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) {y₀ : ℝ}
    (hy₀ : 0 < y₀) :
    Tendsto (fun Y : ℝ ↦ borcherdsVerticalPair a m s y₀ Y) atTop
      (𝓝 (borcherdsVerticalLimit a m s y₀)) := by
  have hsub := tendsto_const_nhds (x := borcherdsVerticalLimit a m s y₀) |>.sub
    (tendsto_borcherdsVerticalLimit_zero a hm s)
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop y₀] with Y hY
  exact (borcherdsVerticalPair_eq_sub a hm s hy₀ hY).symm

/-- Exact Mellin scaling law for the truncated Borcherds vertical pairing (`p ≥ 1`). -/
theorem borcherdsVerticalPair_mul_left {p : ℕ} (hp : 1 ≤ p) (m : ℕ) (s : ℝ) {y₀ Y : ℝ}
    (hy₀ : 0 < y₀) (hY : y₀ ≤ Y) :
    borcherdsVerticalPair (fun _ ↦ (1 : ℂ)) (p * m) s y₀ Y =
      (((p : ℝ) ^ (1 - s) : ℝ) : ℂ) *
        borcherdsVerticalPair (fun _ ↦ (1 : ℂ)) m s ((p : ℝ) * y₀) ((p : ℝ) * Y) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  unfold borcherdsVerticalPair
  simp only [one_mul, intervalIntegral.integral_ofReal]
  rw [← Complex.ofReal_mul]
  congr 1
  have hcomp :=
    intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ archimedeanGreenTerm m u * u ^ (s - 2)) (a := y₀) (b := Y) hp_pos.ne'
  rw [smul_eq_mul] at hcomp
  have hfactor :
      (p : ℝ) ^ (1 - s) * (∫ u in (p : ℝ) * y₀..(p : ℝ) * Y,
          archimedeanGreenTerm m u * u ^ (s - 2)) =
        (p : ℝ) ^ (2 - s) * (∫ y in y₀..Y,
          archimedeanGreenTerm m ((p : ℝ) * y) * ((p : ℝ) * y) ^ (s - 2)) := by
    rw [hcomp, ← mul_assoc]
    congr 1
    rw [show (2 - s : ℝ) = (1 - s) + 1 by ring, Real.rpow_add hp_pos, Real.rpow_one]
    field_simp [hp_pos.ne']
  rw [hfactor, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hY] at hy
  have hy_pos : 0 < y := lt_of_lt_of_le hy₀ hy.1
  rw [archimedeanGreenTerm_mul_left, Real.mul_rpow hp_pos.le hy_pos.le]
  have hcancel : (p : ℝ) ^ (2 - s) * (p : ℝ) ^ (s - 2) = 1 := by
    rw [← Real.rpow_add hp_pos, show (2 - s) + (s - 2) = 0 by ring, Real.rpow_zero]
  calc
    archimedeanGreenTerm m ((p : ℝ) * y) * y ^ (s - 2)
        = (p : ℝ) ^ (2 - s) * (p : ℝ) ^ (s - 2) *
            (archimedeanGreenTerm m ((p : ℝ) * y) * y ^ (s - 2)) := by rw [hcancel, one_mul]
    _ = (p : ℝ) ^ (2 - s) *
          (archimedeanGreenTerm m ((p : ℝ) * y) * ((p : ℝ) ^ (s - 2) * y ^ (s - 2))) := by ring

/-- Exact Mellin scaling law for the infinite-horizon Borcherds vertical pairing:
`borcherdsVerticalLimit 1 (p * m) s y₀ = p ^ (1 - s) * borcherdsVerticalLimit 1 m s (p * y₀)`. -/
theorem borcherdsVerticalLimit_mul_left {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (s : ℝ) {y₀ : ℝ}
    (hy₀ : 0 < y₀) :
    borcherdsVerticalLimit (fun _ ↦ (1 : ℂ)) (p * m) s y₀ =
      (((p : ℝ) ^ (1 - s) : ℝ) : ℂ) *
        borcherdsVerticalLimit (fun _ ↦ (1 : ℂ)) m s ((p : ℝ) * y₀) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  have hlim1 := tendsto_borcherdsVerticalPair (fun _ ↦ (1 : ℂ)) (Nat.mul_le_mul hp hm) s hy₀
  have hscale : Tendsto (fun Y : ℝ ↦ (p : ℝ) * Y) atTop atTop :=
    tendsto_id.const_mul_atTop hp_pos
  have hlim2 :=
    ((tendsto_borcherdsVerticalPair (fun _ ↦ (1 : ℂ)) hm s
      (mul_pos hp_pos hy₀)).comp hscale).const_mul (((p : ℝ) ^ (1 - s) : ℝ) : ℂ)
  have heq :
      (fun Y : ℝ ↦ borcherdsVerticalPair (fun _ ↦ (1 : ℂ)) (p * m) s y₀ Y) =ᶠ[atTop]
        fun Y : ℝ ↦ (((p : ℝ) ^ (1 - s) : ℝ) : ℂ) *
          borcherdsVerticalPair (fun _ ↦ (1 : ℂ)) m s ((p : ℝ) * y₀) ((p : ℝ) * Y) := by
    filter_upwards [eventually_ge_atTop y₀] with Y hY
    exact borcherdsVerticalPair_mul_left hp m s hy₀ hY
  exact tendsto_nhds_unique (hlim1.congr' heq) hlim2

/-- Exact comparison between split and inert KR-weighted Borcherds vertical pairings. -/
theorem norm_borcherdsVerticalLimit_krSplit_le_krInert {m : ℕ} (hm : 1 ≤ m) (s : ℝ) {y₀ : ℝ}
    (hy₀ : 0 < y₀) :
    ‖borcherdsVerticalLimit (fun n ↦ (krSplitFiniteDegree n : ℂ)) m s y₀‖ ≤
      ‖borcherdsVerticalLimit (fun n ↦ (krInertFiniteDegree n : ℂ)) m s y₀‖ := by
  have hreal_nn : 0 ≤ ∫ y in Set.Ioi y₀, archimedeanGreenTerm m y * y ^ (s - 2) := by
    refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
    exact mul_nonneg (archimedeanGreenTerm_nonneg _ _) (Real.rpow_pos_of_pos (lt_trans hy₀ hy) _).le
  have hsp_nn : 0 ≤ krSplitFiniteDegree m :=
    le_trans (Real.log_nonneg (by exact_mod_cast hm)) (log_le_krSplitFiniteDegree (by omega))
  have hin_nn : 0 ≤ krInertFiniteDegree m :=
    le_trans hsp_nn (krSplitFiniteDegree_le_krInertFiniteDegree m)
  rw [norm_borcherdsVerticalLimit_eq _ m s hy₀, norm_borcherdsVerticalLimit_eq _ m s hy₀,
    Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hsp_nn, Real.norm_of_nonneg hin_nn]
  exact mul_le_mul_of_nonneg_right (krSplitFiniteDegree_le_krInertFiniteDegree m) hreal_nn

/-- Explicit log-exponential comparison for the split KR-weighted Borcherds vertical pairing
when `s ≤ 3`, reusing `krSplitFiniteDegree_le_two_mul_log`. -/
theorem norm_borcherdsVerticalLimit_krSplit_le_two_mul_log {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ≤ 3) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ‖borcherdsVerticalLimit (fun n ↦ (krSplitFiniteDegree n : ℂ)) m s y₀‖ ≤
      (2 * Real.log (m : ℝ) * y₀ ^ (s - 3) / (4 * Real.pi * (m : ℝ)) ^ 2) *
        Real.exp (-(4 * Real.pi * (m : ℝ) * y₀)) := by
  have h1 := norm_borcherdsVerticalLimit_le_of_le_three
    (fun n ↦ (krSplitFiniteDegree n : ℂ)) hm hs hy₀
  have hsp_nn : 0 ≤ krSplitFiniteDegree m :=
    le_trans (Real.log_nonneg (by exact_mod_cast hm)) (log_le_krSplitFiniteDegree (by omega))
  have hnorm : ‖(krSplitFiniteDegree m : ℂ)‖ ≤ 2 * Real.log (m : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hsp_nn]
    exact krSplitFiniteDegree_le_two_mul_log (by omega)
  exact h1.trans (by gcongr)

/-- Exact archimedean-to-finite ratio comparison against `krInertFiniteDegree`,
`krSplitFiniteDegree`, and `Real.log m` for every `m ≥ 2`. -/
theorem borcherdsVerticalLimit_div_krInert_le_div_krSplit (a : ℕ → ℂ) {m : ℕ} (hm : 2 ≤ m)
    (s y₀ : ℝ) :
    ‖borcherdsVerticalLimit a m s y₀‖ / krInertFiniteDegree m ≤
        ‖borcherdsVerticalLimit a m s y₀‖ / krSplitFiniteDegree m ∧
      ‖borcherdsVerticalLimit a m s y₀‖ / krSplitFiniteDegree m ≤
        ‖borcherdsVerticalLimit a m s y₀‖ / Real.log (m : ℝ) := by
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hsp_ge : Real.log (m : ℝ) ≤ krSplitFiniteDegree m := log_le_krSplitFiniteDegree (by omega)
  have hsp_pos : 0 < krSplitFiniteDegree m := lt_of_lt_of_le hlog_pos hsp_ge
  exact ⟨div_le_div_of_nonneg_left (norm_nonneg _) hsp_pos
      (krSplitFiniteDegree_le_krInertFiniteDegree m),
    div_le_div_of_nonneg_left (norm_nonneg _) hlog_pos hsp_ge⟩

/-- Convergence of `borcherdsArithPair` to `(krFiniteDegree localMult m : ℂ) +
borcherdsVerticalLimit a m s y₀` as `Y → ∞`. -/
theorem tendsto_borcherdsArithPair_limit (localMult : ℕ → ℕ → ℝ) (a : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m)
    (s : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Tendsto (fun Y : ℝ ↦ borcherdsArithPair localMult a m s y₀ Y) atTop
      (𝓝 ((krFiniteDegree localMult m : ℂ) + borcherdsVerticalLimit a m s y₀)) :=
  tendsto_const_nhds.add (tendsto_borcherdsVerticalPair a hm s hy₀)

/-- Convergence of the infinite-horizon arithmetic pairing to the pure finite Kudla–Rapoport
degree `krFiniteDegree localMult m` as the cutoff `y₀ → ∞`. -/
theorem tendsto_borcherdsArithPair_finite (localMult : ℕ → ℕ → ℝ) (a : ℕ → ℂ) {m : ℕ}
    (hm : 1 ≤ m) (s : ℝ) :
    Tendsto (fun y₀ : ℝ ↦ (krFiniteDegree localMult m : ℂ) + borcherdsVerticalLimit a m s y₀)
      atTop (𝓝 (krFiniteDegree localMult m : ℂ)) := by
  simpa using tendsto_const_nhds.add (tendsto_borcherdsVerticalLimit_zero a hm s)

end BorcherdsVerticalPairing

/-! ### 4. Hecke Adjoint Compatibility and Self-Adjointness of the Horizontal Green Pairing -/

section HeckeAdjointness

/-- Weight-`k` Petersson-weighted Fourier–Green inner pairing of two coefficient sequences:
`⟨a, b⟩_k := ∑' m : ℕ+, m ^ (1 - k) * a m * star (b m)`. -/
@[expose]
def weightedFourierGreenPair (k : ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑' m : ℕ+, (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a m * star (b m)

/-- Weight-`k` horizontal Fourier–Green pairing at height `y > 0`, projecting `kudlaGreenFn a`
onto each horizontal mode via `horizontalFourierCoeff`:
`∑' m : ℕ+, (m^(1 - k) / E₁(4π m y)) * horizontalFourierCoeff (kudlaGreenFn a) m y * star (b m)`. -/
@[expose]
def horizontalGreenPair (k : ℕ) (a b : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑' m : ℕ+,
    ((((m : ℝ) ^ (1 - (k : ℝ)) / archimedeanGreenTerm m y : ℝ) : ℂ)) *
      horizontalFourierCoeff (kudlaGreenFn a) m y * star (b m)

/-- Height independence: for any polynomially bounded `a` and every `y > 0`,
`horizontalGreenPair k a b y = weightedFourierGreenPair k a b`. -/
theorem horizontalGreenPair_eq_weighted (k : ℕ) {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ r) (b : ℕ → ℂ) {y : ℝ} (hy : 0 < y) :
    horizontalGreenPair k a b y = weightedFourierGreenPair k a b := by
  unfold horizontalGreenPair weightedFourierGreenPair
  refine tsum_congr fun m ↦ ?_
  rw [horizontalFourierCoeff_kudlaGreenFn ha m hy]
  have hE_ne : (archimedeanGreenTerm m y : ℂ) ≠ 0 := by
    exact_mod_cast (archimedeanGreenTerm_pos m.2 hy).ne'
  push_cast
  field_simp [hE_ne]

/-- **Hecke adjoint compatibility on `weightedFourierGreenPair`**: for any `p ≥ 1`, weight `k ≥ 1`,
unitary nebentypus value `χ p * star (χ p) = 1`, and sequences `a, b : ℕ → ℂ` with summable
shifted pairings,
`⟨heckeOpPrime p k χ a, b⟩_k = ⟨a, fun n ↦ star (χ p) * heckeOpPrime p k χ b n⟩_k`. -/
theorem weightedFourierGreenPair_heckeOpPrime_left {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {χ : ℕ → ℂ} (hχ_unit : χ p * star (χ p) = 1) {a b : ℕ → ℂ}
    (hab₁ : Summable (fun m : ℕ+ ↦
      (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a (p * m) * star (b m)))
    (hab₂ : Summable (fun m : ℕ+ ↦
      (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a m * star (b (p * m)))) :
    weightedFourierGreenPair k (heckeOpPrime p k χ a) b =
      weightedFourierGreenPair k a (fun n ↦ star (χ p) * heckeOpPrime p k χ b n) := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hp_scale : ∀ m : ℕ+,
      ((((p * (m : ℕ) : ℕ) : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * ((p : ℂ) ^ (k - 1)) =
        (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) := by
    intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.2
    have hpow : ((p : ℂ) ^ (k - 1)) = (((p : ℝ) ^ ((k : ℝ) - 1) : ℝ) : ℂ) := by
      rw [← hk_cast, Real.rpow_natCast]
      push_cast
      rfl
    rw [hpow, ← Complex.ofReal_mul]
    congr 1
    rw [Nat.cast_mul, Real.mul_rpow hp_rpos.le hm_pos.le, mul_right_comm, ← Real.rpow_add hp_rpos,
      show (1 - (k : ℝ)) + ((k : ℝ) - 1) = 0 by ring, Real.rpow_zero, one_mul]
  let emb : ℕ+ → ℕ+ := fun m ↦ ⟨p * m.1, Nat.mul_pos hp_pos m.2⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (Nat.eq_of_mul_eq_mul_left hp_pos (congrArg Subtype.val h))
  have hmem_range : ∀ n : ℕ+, p ∣ (n : ℕ) → n ∈ Set.range emb := by
    intro n hpn
    rcases hpn with ⟨t, ht⟩
    have ht_pos : 0 < t := by
      by_contra ht0
      have ht' : t = 0 := by omega
      rw [ht', mul_zero] at ht
      exact n.2.ne' ht
    exact ⟨⟨t, ht_pos⟩, Subtype.ext ht.symm⟩
  let gL : ℕ+ → ℂ := fun m ↦
    (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) *
      (χ p * (p : ℂ) ^ (k - 1) * (if p ∣ (m : ℕ) then a ((m : ℕ) / p) else 0)) * star (b m)
  let gR : ℕ+ → ℂ := fun m ↦
    (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a m *
      star (star (χ p) * (χ p * (p : ℂ) ^ (k - 1) * (if p ∣ (m : ℕ) then b ((m : ℕ) / p) else 0)))
  have hgL_comp : ∀ m : ℕ+, gL (emb m) =
      χ p * ((((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a m * star (b (p * m))) := by
    intro m
    dsimp only [gL, emb]
    simp only [PNat.mk_coe, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hp_pos]
    have hsc := hp_scale m
    calc
      ((((p * (m : ℕ) : ℕ) : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) *
          (χ p * (p : ℂ) ^ (k - 1) * a m) * star (b (p * m))
          = χ p * (((((p * (m : ℕ) : ℕ) : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * (p : ℂ) ^ (k - 1)) *
              a m * star (b (p * m)) := by ring
      _ = χ p * ((((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a m * star (b (p * m))) := by
            rw [hsc]; ring
  have hgR_comp : ∀ m : ℕ+, gR (emb m) =
      (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a (p * m) * star (b m) := by
    intro m
    dsimp only [gR, emb]
    simp only [PNat.mk_coe, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hp_pos,
      star_mul', star_pow, Complex.star_def, Complex.conj_natCast, starRingEnd_self_apply]
    have hsc := hp_scale m
    have hunit : χ p * (starRingEnd ℂ) (χ p) = 1 := hχ_unit
    calc
      ((((p * (m : ℕ) : ℕ) : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a (p * m) *
          (χ p * ((starRingEnd ℂ) (χ p) * (p : ℂ) ^ (k - 1) * (starRingEnd ℂ) (b m)))
          = (χ p * (starRingEnd ℂ) (χ p)) *
              (((((p * (m : ℕ) : ℕ) : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * (p : ℂ) ^ (k - 1)) *
              a (p * m) * (starRingEnd ℂ) (b m) := by ring
      _ = (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a (p * m) * (starRingEnd ℂ) (b m) := by
            rw [hunit, hsc, one_mul]
  have hgL_supp : Function.support gL ⊆ Set.range emb := fun n hn ↦
    hmem_range n (by by_contra hnot; exact hn (by simp [gL, hnot]))
  have hgR_supp : Function.support gR ⊆ Set.range emb := fun n hn ↦
    hmem_range n (by by_contra hnot; exact hn (by simp [gR, hnot]))
  have hgL_sum : Summable gL := by
    rw [← hemb_inj.summable_iff (fun _ hx ↦ by by_contra hne; exact hx (hgL_supp hne))]
    exact (hab₂.mul_left (χ p)).congr fun m ↦ (hgL_comp m).symm
  have hgR_sum : Summable gR := by
    rw [← hemb_inj.summable_iff (fun _ hx ↦ by by_contra hne; exact hx (hgR_supp hne))]
    exact hab₁.congr fun m ↦ (hgR_comp m).symm
  have hgL_tsum : ∑' m : ℕ+, gL m =
      χ p * ∑' m : ℕ+, (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a m * star (b (p * m)) := by
    rw [← hemb_inj.tsum_eq hgL_supp]; simp_rw [hgL_comp]; exact tsum_mul_left
  have hgR_tsum : ∑' m : ℕ+, gR m =
      ∑' m : ℕ+, (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a (p * m) * star (b m) := by
    rw [← hemb_inj.tsum_eq hgR_supp]; simp_rw [hgR_comp]
  have hLHS_split :
      (fun m : ℕ+ ↦ (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * heckeOpPrime p k χ a m * star (b m)) =
        fun m : ℕ+ ↦ (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a (p * m) * star (b m) + gL m := by
    funext m; rw [heckeOpPrime_apply hk]; dsimp only [gL]; ring
  have hRHS_split :
      (fun m : ℕ+ ↦
        (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a m * star (star (χ p) * heckeOpPrime p k χ b m)) =
        fun m : ℕ+ ↦
          χ p * ((((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a m * star (b (p * m))) + gR m := by
    funext m
    rw [heckeOpPrime_apply hk]
    simp only [gR, mul_add, star_add, star_mul', star_star]
    ring
  unfold weightedFourierGreenPair
  rw [hLHS_split, hRHS_split, hab₁.tsum_add hgL_sum, (hab₂.mul_left (χ p)).tsum_add hgR_sum,
    tsum_mul_left, hgL_tsum, hgR_tsum, add_comm]

/-- **Exact Hecke self-adjointness on `weightedFourierGreenPair`** for trivial nebentypus `χ = 1`:
`⟨heckeOpPrime p k 1 a, b⟩_k = ⟨a, heckeOpPrime p k 1 b⟩_k`. -/
theorem weightedFourierGreenPair_heckeOpPrime_selfAdjoint {p : ℕ} (hp : 1 ≤ p) {k : ℕ}
    (hk : 1 ≤ k) {a b : ℕ → ℂ}
    (hab₁ : Summable (fun m : ℕ+ ↦
      (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a (p * m) * star (b m)))
    (hab₂ : Summable (fun m : ℕ+ ↦
      (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a m * star (b (p * m)))) :
    weightedFourierGreenPair k (heckeOpPrime p k (fun _ ↦ (1 : ℂ)) a) b =
      weightedFourierGreenPair k a (heckeOpPrime p k (fun _ ↦ (1 : ℂ)) b) := by
  simpa using weightedFourierGreenPair_heckeOpPrime_left hp hk (χ := fun _ ↦ (1 : ℂ)) (by simp)
    hab₁ hab₂

/-- **Hecke adjoint compatibility on the horizontal Fourier–Green pairing** at every height
`y > 0` for polynomially bounded `a` and unitary nebentypus `χ p * star (χ p) = 1`. -/
theorem horizontalGreenPair_heckeOpPrime_left {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {χ : ℕ → ℂ} (hχ_unit : χ p * star (χ p) = 1) {a b : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ r)
    (hab₁ : Summable (fun m : ℕ+ ↦
      (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a (p * m) * star (b m)))
    (hab₂ : Summable (fun m : ℕ+ ↦
      (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a m * star (b (p * m))))
    {y : ℝ} (hy : 0 < y) :
    horizontalGreenPair k (heckeOpPrime p k χ a) b y =
      horizontalGreenPair k a (fun n ↦ star (χ p) * heckeOpPrime p k χ b n) y := by
  rw [horizontalGreenPair_eq_weighted k (norm_heckeOpPrime_le hp hk χ a ha) b hy,
    horizontalGreenPair_eq_weighted k ha _ hy]
  exact weightedFourierGreenPair_heckeOpPrime_left hp hk hχ_unit hab₁ hab₂

/-- **Exact Hecke self-adjointness on the horizontal Fourier–Green pairing** at every height
`y > 0` for trivial nebentypus `χ = 1`. -/
theorem horizontalGreenPair_heckeOpPrime_selfAdjoint {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {a b : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ r)
    (hab₁ : Summable (fun m : ℕ+ ↦
      (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a (p * m) * star (b m)))
    (hab₂ : Summable (fun m : ℕ+ ↦
      (((m : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) * a m * star (b (p * m))))
    {y : ℝ} (hy : 0 < y) :
    horizontalGreenPair k (heckeOpPrime p k (fun _ ↦ (1 : ℂ)) a) b y =
      horizontalGreenPair k a (heckeOpPrime p k (fun _ ↦ (1 : ℂ)) b) y := by
  simpa using horizontalGreenPair_heckeOpPrime_left hp hk (χ := fun _ ↦ (1 : ℂ)) (by simp)
    ha hab₁ hab₂ hy

end HeckeAdjointness

/-! ### 5. Closed `0`-Binder Concrete Realizations and Sharp Counterexamples -/

section ConcreteAndCounterexamples

/-- Indicator coefficient sequence `δ₁` (`deltaOne 1 = 1`, `deltaOne n = 0` for `n ≠ 1`). -/
@[expose]
def deltaOne (n : ℕ) : ℂ :=
  if n = 1 then 1 else 0

/-- Evaluation `deltaOne 1 = 1`. -/
@[simp] theorem deltaOne_one : deltaOne 1 = 1 := by simp [deltaOne]

/-- Vanishing `deltaOne n = 0` for `n ≠ 1`. -/
@[simp] theorem deltaOne_of_ne {n : ℕ} (hn : n ≠ 1) : deltaOne n = 0 := by simp [deltaOne, hn]

private theorem norm_deltaOne_le : ∀ n : ℕ, 1 ≤ n → ‖deltaOne n‖ ≤ 1 * (n : ℝ) ^ (0 : ℕ) := by
  intro n _
  unfold deltaOne
  split_ifs <;> simp

/-- Closed evaluation of `kudlaGreenSum deltaOne τ` on `ℍ`. -/
theorem kudlaGreenSum_deltaOne (τ : UpperHalfPlane) :
    kudlaGreenSum deltaOne τ =
      (archimedeanGreenTerm 1 τ.im : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ.re : ℂ)) := by
  unfold kudlaGreenSum
  have hterm :
      (fun m : ℕ+ ↦ deltaOne m * (archimedeanGreenTerm m τ.im : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (τ.re : ℂ))) =
      fun m : ℕ+ ↦ if m = 1 then
        (archimedeanGreenTerm 1 τ.im : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ.re : ℂ))
      else 0 := by
    funext m
    by_cases hm1 : m = 1
    · subst hm1
      simp
    · have hne : (m : ℕ) ≠ 1 := fun h ↦ hm1 (Subtype.ext h)
      simp [hm1, hne]
  rw [hterm, tsum_ite_eq]

/-- Closed `0`-binder non-holomorphicity witness: `kudlaGreenFn deltaOne` is NOT holomorphic on
`{z : ℂ | 0 < z.im}` (with `a 1 = 1 ≠ 0`). -/
theorem not_differentiableOn_kudlaGreenFn_deltaOne :
    ¬ DifferentiableOn ℂ (kudlaGreenFn deltaOne) {z : ℂ | 0 < z.im} :=
  not_differentiableOn_kudlaGreenFn norm_deltaOne_le (m := 1) (by simp)

/-- Closed `0`-binder pointwise Cauchy–Riemann failure witness at `z = I` for `deltaOne`. -/
theorem not_differentiableAt_kudlaGreenMode_deltaOne_I :
    ¬ DifferentiableAt ℂ (kudlaGreenMode deltaOne 1) Complex.I :=
  not_differentiableAt_kudlaGreenMode (by simp) (by simp)

/-- Closed `0`-binder horizontal Fourier extraction and explicit rational bracket for `deltaOne`
at height `y = 1 / (4 * π)` (where `E₁(4π * 1 * y) = E₁(1) ∈ (9/50, 37/100)`). -/
theorem horizontalFourierCoeff_deltaOne_brackets :
    horizontalFourierCoeff (kudlaGreenFn deltaOne) 1 (1 / (4 * Real.pi)) =
        (expIntegralOne 1 : ℂ) ∧
      (9 / 50 : ℝ) < (horizontalFourierCoeff (kudlaGreenFn deltaOne) 1 (1 / (4 * Real.pi))).re ∧
      (horizontalFourierCoeff (kudlaGreenFn deltaOne) 1 (1 / (4 * Real.pi))).re < 37 / 100 := by
  have hy : 0 < 1 / (4 * Real.pi) := by positivity
  have harg : 4 * Real.pi * ((1 : ℕ) : ℝ) * (1 / (4 * Real.pi)) = 1 := by
    push_cast; field_simp [Real.pi_ne_zero]
  have heval : horizontalFourierCoeff (kudlaGreenFn deltaOne) 1 (1 / (4 * Real.pi)) =
      (expIntegralOne 1 : ℂ) := by
    have h := horizontalFourierCoeff_kudlaGreenFn norm_deltaOne_le (m := 1) hy
    rw [archimedeanGreenTerm_eq, show ((1 : ℕ+) : ℕ) = 1 from rfl, harg] at h
    simpa using h
  refine ⟨heval, ?_, ?_⟩
  · rw [heval, Complex.ofReal_re]; exact expIntegralOne_one_rat_bounds.1
  · rw [heval, Complex.ofReal_re]; exact expIntegralOne_one_rat_bounds.2

/-- Closed `0`-binder comparison of `borcherdsVerticalLimit` against `krSplitFiniteDegree` and
`krInertFiniteDegree` at explicit primes `p = 2, 3, 5, 7`, weight `s = 2`, cutoff `y₀ = 1`. -/
theorem borcherdsVerticalLimit_lt_krFiniteDegree_primes :
    (‖borcherdsVerticalLimit (fun _ ↦ (1 : ℂ)) 2 2 1‖ < krSplitFiniteDegree 2 ∧
        krSplitFiniteDegree 2 ≤ krInertFiniteDegree 2) ∧
      (‖borcherdsVerticalLimit (fun _ ↦ (1 : ℂ)) 3 2 1‖ < krSplitFiniteDegree 3 ∧
        krSplitFiniteDegree 3 ≤ krInertFiniteDegree 3) ∧
      (‖borcherdsVerticalLimit (fun _ ↦ (1 : ℂ)) 5 2 1‖ < krSplitFiniteDegree 5 ∧
        krSplitFiniteDegree 5 ≤ krInertFiniteDegree 5) ∧
      (‖borcherdsVerticalLimit (fun _ ↦ (1 : ℂ)) 7 2 1‖ < krSplitFiniteDegree 7 ∧
        krSplitFiniteDegree 7 ≤ krInertFiniteDegree 7) := by
  have hlog2 : (1 / 100 : ℝ) < Real.log 2 := by
    have hle := Real.exp_bound (x := (1 / 100 : ℝ)) (n := 2) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two] at hle
    rw [abs_le] at hle; norm_num at hle
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; linarith
  have hstep : ∀ p : ℕ, 2 ≤ p →
      ‖borcherdsVerticalLimit (fun _ ↦ (1 : ℂ)) p 2 1‖ < krSplitFiniteDegree p ∧
        krSplitFiniteDegree p ≤ krInertFiniteDegree p := by
    intro p hp
    refine ⟨?_, krSplitFiniteDegree_le_krInertFiniteDegree p⟩
    have hbd := norm_borcherdsVerticalLimit_le_of_le_three (fun _ ↦ (1 : ℂ))
      (m := p) (by omega) (s := 2) (by norm_num) (Y := 1) (by norm_num)
    simp only [norm_one, Real.one_rpow, mul_one] at hbd
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h4 : (24 : ℝ) < 4 * Real.pi * (p : ℝ) := by nlinarith
    have hden_gt : (100 : ℝ) < (4 * Real.pi * (p : ℝ)) ^ 2 := by nlinarith
    have hexp_lt1 : Real.exp (-(4 * Real.pi * (p : ℝ))) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have hbound_lt :
        (1 / (4 * Real.pi * (p : ℝ)) ^ 2) * Real.exp (-(4 * Real.pi * (p : ℝ))) < 1 / 100 :=
      (mul_lt_mul_of_pos_left hexp_lt1 (by positivity)).trans
        ((mul_one _).trans_lt (one_div_lt_one_div_of_lt (by norm_num) hden_gt))
    linarith [Real.log_le_log (by norm_num) hp_r, log_le_krSplitFiniteDegree (m := p) (by omega)]
  exact ⟨hstep 2 (by norm_num), hstep 3 (by norm_num), hstep 5 (by norm_num),
    hstep 7 (by norm_num)⟩

/-- Sharp counterexample: dropping the exponential decay factor `exp (-(4π m y))` from the
Borcherds vertical kernel (replacing `E₁(4π m y)` by `1 / y` at weight `s = 2`) breaks
integrability on `(1, ∞)`. -/
theorem borcherdsVertical_counterexample_no_exp_decay :
    ¬ IntegrableOn (fun y : ℝ ↦ (1 / y) * y ^ ((2 : ℝ) - 2)) (Set.Ioi (1 : ℝ)) := fun hint ↦
  not_integrableOn_Ioi_inv (hint.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi)

/-- Sharp counterexample: replacing polynomial growth of `a m` with super-exponential growth
`a m = exp (8π m)` breaks summability of the archimedean Kudla–Green modes at `y = 1`. -/
theorem kudlaGreenMode_counterexample_superexp_growth :
    ¬ Summable (fun m : ℕ+ ↦
      (Real.exp (8 * Real.pi * (m : ℝ)) : ℂ) * (archimedeanGreenTerm m 1 : ℂ)) := by
  intro hsum
  have htend : Tendsto (fun m : ℕ+ ↦
      ‖(Real.exp (8 * Real.pi * (m : ℝ)) : ℂ) * (archimedeanGreenTerm m 1 : ℂ)‖)
      cofinite (𝓝 0) := by simpa using hsum.tendsto_cofinite_zero.norm
  have hge1 : ∀ m : ℕ+,
      (1 : ℝ) ≤ ‖(Real.exp (8 * Real.pi * (m : ℝ)) : ℂ) * (archimedeanGreenTerm m 1 : ℂ)‖ := by
    intro m
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (archimedeanGreenTerm_nonneg _ _)]
    have hlow := (archimedeanGreenTerm_sandwich m.2 (by norm_num : (0 : ℝ) < 1)).1
    have hprod :
        Real.exp (8 * Real.pi * (m : ℝ)) *
            (Real.exp (-(4 * Real.pi * (m : ℝ) * 1)) / (4 * Real.pi * (m : ℝ) * 1 + 1)) =
          Real.exp (4 * Real.pi * (m : ℝ)) / (4 * Real.pi * (m : ℝ) + 1) := by
      rw [← mul_div_assoc, ← Real.exp_add]; congr 2 <;> ring
    have hden_pos : 0 < 4 * Real.pi * (m : ℝ) + 1 := by positivity
    have hdiv_ge := (one_le_div hden_pos).mpr (Real.add_one_le_exp (4 * Real.pi * (m : ℝ)))
    exact hdiv_ge.trans (hprod.symm.trans_le (mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le))
  have hfin : {m : ℕ+ |
      ¬ ‖(Real.exp (8 * Real.pi * (m : ℝ)) : ℂ) * (archimedeanGreenTerm m 1 : ℂ)‖ < 1}.Finite :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rcases (Set.infinite_univ.sdiff hfin).nonempty with ⟨m, _, hm_not⟩
  linarith [hge1 m, not_not.mp hm_not]

/-- Sharp counterexample: dropping the Petersson weight `m ^ (1 - k)` breaks Hecke self-adjointness
at `p = 2`, weight `k = 2` (`⟨T_2 δ₁, δ₂⟩_unweighted = 2 ≠ 1 = ⟨δ₁, T_2 δ₂⟩_unweighted`). -/
theorem unweightedGreenPair_hecke_not_selfAdjoint :
    let b : ℕ → ℂ := fun n ↦ if n = 2 then 1 else 0
    (∑' m : ℕ+, heckeOpPrime 2 2 (fun _ ↦ (1 : ℂ)) deltaOne m * star (b m)) ≠
      ∑' m : ℕ+, deltaOne m * star (heckeOpPrime 2 2 (fun _ ↦ (1 : ℂ)) b m) := by
  intro b
  let p2 : ℕ+ := ⟨2, by decide⟩
  have hL :
      (fun m : ℕ+ ↦ heckeOpPrime 2 2 (fun _ ↦ (1 : ℂ)) deltaOne m * star (b m)) =
        fun m : ℕ+ ↦ if m = p2 then (2 : ℂ) else 0 := by
    funext m
    by_cases hm2 : m = p2
    · subst hm2; rw [heckeOpPrime_apply (by norm_num)]; simp [p2, b]
    · have hne : (m : ℕ) ≠ 2 := fun h ↦ hm2 (Subtype.ext h)
      simp [hm2, b, hne]
  have hR :
      (fun m : ℕ+ ↦ deltaOne m * star (heckeOpPrime 2 2 (fun _ ↦ (1 : ℂ)) b m)) =
        fun m : ℕ+ ↦ if m = 1 then (1 : ℂ) else 0 := by
    funext m
    by_cases hm1 : m = 1
    · subst hm1; rw [heckeOpPrime_apply (by norm_num)]; simp [b]
    · have hne : (m : ℕ) ≠ 1 := fun h ↦ hm1 (Subtype.ext h)
      simp [hm1, hne]
  rw [hL, hR, tsum_ite_eq, tsum_ite_eq]; norm_num

end ConcreteAndCounterexamples

end PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift
