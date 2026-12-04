/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.SpecialFunctions.Airy
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.BesselI
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Cylindrical Bessel and Modified Bessel Series, Recurrence Ladders, and Jacobi–Anger Expansions

This module develops a unified public API for the cylindrical Bessel function of the first kind
$J_\nu(z)$ (`Analysis.CylindricalBesselLommel.besselJSeries`) and the modified Bessel function of
the first kind $I_\nu(z)$ (`Analysis.CylindricalBesselLommel.modifiedBesselISeries`) on $\mathbb{C}$
and $\mathbb{R}$, proved entirely under standard Lean axioms.

## Main Results

- **Series and Basic Properties**: regularized hypergeometric definitions, Frobenius power-series
  expansions (`hasSum_besselJSeries`, `hasSum_modifiedBesselISeries`), values at the origin, real
  traces, and integer-order parity/reflection identities.
- **Exact Wick Rotation**: the branch-exact relation
  $I_\nu(z) = e^{-i \pi \nu / 2} J_\nu(i z)$ for $\mathrm{Re}\, z > 0$
  (`modifiedBesselISeries_eq_cexp_mul_besselJSeries_of_re_pos`) and the global integer-order
  identity $i^n I_n(z) = J_n(i z)$ (`modifiedBesselISeries_int_eq_besselJSeries`).
- **Derivative Ladders and Three-Term Recurrences**: canonical ladders for $z^\nu J_\nu(z)$,
  $z^{-\nu} J_\nu(z)$, $z^\nu I_\nu(z)$, $z^{-\nu} I_\nu(z)$, the three-term recurrences, and
  derivative-difference formulas bundled in `besselJ_threeTerm_and_derivLadder`.
- **Generating Functions, Integral Representation, Addition Theorem, and Parseval Identity**:
  Laurent generating functions and Jacobi–Anger expansions for both $J_n$ and $I_n$, Bessel's
  cosine integral representation, Neumann's addition theorem
  $J_n(u + v) = \sum_{k \in \mathbb{Z}} J_k(u) J_{n - k}(v)$, and the real Parseval identity
  $J_0(x)^2 + 2 \sum_{n=1}^\infty J_n(x)^2 = 1$, bundled in
  `besselJ_integer_jacobiAnger_besselIntegral`.
-/

public section

namespace Analysis.CylindricalBesselLommel

open Complex Real Filter Topology MeasureTheory

/-! ### Definitions and Basic Series API -/

/-- The cylindrical Bessel function of the first kind $J_\nu(z)$ of complex order $\nu$ and
complex argument $z$, aliased transparently to `Complex.besselJ`. -/
noncomputable abbrev besselJSeries (ν z : ℂ) : ℂ := Complex.besselJ ν z

/-- The modified Bessel function of the first kind $I_\nu(z)$ of complex order $\nu$ and
complex argument $z$, aliased transparently to `Complex.besselI`. -/
noncomputable abbrev modifiedBesselISeries (ν z : ℂ) : ℂ := Complex.besselI ν z

/-- `besselJSeries` agrees with `Complex.besselJ`. -/
theorem besselJSeries_eq_besselJ (ν z : ℂ) : besselJSeries ν z = Complex.besselJ ν z := rfl

/-- `modifiedBesselISeries` agrees with `Complex.besselI`. -/
theorem modifiedBesselISeries_eq_besselI (ν z : ℂ) :
    modifiedBesselISeries ν z = Complex.besselI ν z := rfl

/-- Regularized hypergeometric representation of $J_\nu(z)$. -/
theorem besselJSeries_def (ν z : ℂ) :
    besselJSeries ν z = (z / 2) ^ ν * Complex.regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) := by
  rw [besselJSeries_eq_besselJ, Complex.besselJ_def]

/-- Regularized hypergeometric representation of $I_\nu(z)$. -/
theorem modifiedBesselISeries_def (ν z : ℂ) :
    modifiedBesselISeries ν z = (z / 2) ^ ν * Complex.regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) := by
  rw [modifiedBesselISeries_eq_besselI, Complex.besselI_def]

/-- Value of $J_\nu(0)$ for complex order $\nu$. -/
theorem besselJSeries_zero (ν : ℂ) : besselJSeries ν 0 = if ν = 0 then 1 else 0 := by
  rw [besselJSeries_eq_besselJ, Complex.besselJ_zero]

/-- Value of $I_\nu(0)$ for complex order $\nu$. -/
theorem modifiedBesselISeries_zero (ν : ℂ) :
    modifiedBesselISeries ν 0 = if ν = 0 then 1 else 0 := by
  rw [modifiedBesselISeries_eq_besselI, Complex.besselI_zero]

/-- Normalization $J_0(0) = 1$. -/
theorem besselJSeries_zero_zero : besselJSeries 0 0 = 1 := by
  rw [besselJSeries_zero]
  simp

/-- Normalization $I_0(0) = 1$. -/
theorem modifiedBesselISeries_zero_zero : modifiedBesselISeries 0 0 = 1 := by
  rw [modifiedBesselISeries_zero]
  simp

/-- Frobenius power-series expansion of $J_\nu(z)$ for arbitrary complex order $\nu$ and argument
$z$. -/
theorem hasSum_besselJSeries (ν z : ℂ) :
    HasSum
      (fun j : ℕ ↦
        (-1 : ℂ) ^ j * (z / 2) ^ (2 * (j : ℂ) + ν) /
          (j.factorial * Complex.Gamma (j + ν + 1)))
      (besselJSeries ν z) := by
  rw [besselJSeries_eq_besselJ]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Complex.besselJ_zero]
    split_ifs with hν
    · subst hν
      convert hasSum_ite_eq 0 (1 : ℂ) using 1
      ext j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · simp [hj.ne']
    · refine hasSum_zero.congr_fun fun j ↦ ?_
      rw [zero_div]
      by_cases h : 2 * (j : ℂ) + ν = 0
      · have hj : (j : ℂ) + ν + 1 = -((j - 1 : ℕ) : ℂ) := by
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact absurd (by simpa using h) hν
          · have hj1 : 1 ≤ j := hj
            push_cast [hj1]
            linear_combination h
        rw [hj, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
      · rw [Complex.zero_cpow h, mul_zero, zero_div]
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  rw [Complex.besselJ_def]
  refine ((Complex.hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp)
    (-(z / 2) ^ 2)).mul_left ((z / 2) ^ ν)).congr_fun fun j ↦ ?_
  have hcast : 2 * (j : ℂ) + ν = ν + ((2 * j : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.cpow_add _ _ hz2, Complex.cpow_natCast, pow_mul,
    show (-(z / 2) ^ 2) ^ j = (-1 : ℂ) ^ j * ((z / 2) ^ 2) ^ j by
      rw [show -(z / 2) ^ 2 = (-1 : ℂ) * (z / 2) ^ 2 by ring, mul_pow],
    Complex.regularizedHGFunCoeff_zero_singleton, show (j : ℂ) + ν + 1 = ν + 1 + j by ring]
  ring

/-- Power-series expansion of $J_n(z)$ for nonnegative integer order $n \in \mathbb{N}$. -/
theorem hasSum_besselJSeries_natCast (n : ℕ) (z : ℂ) :
    HasSum
      (fun j : ℕ ↦ (-1 : ℂ) ^ j * (z / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial))
      (besselJSeries n z) := by
  refine (hasSum_besselJSeries (n : ℂ) z).congr_fun fun j ↦ ?_
  have hcast : ((2 * j + n : ℕ) : ℂ) = 2 * (j : ℂ) + n := by
    push_cast
    ring
  have hgam : Complex.Gamma ((j : ℂ) + n + 1) = ((j + n).factorial : ℂ) := by
    rw [show (j : ℂ) + n + 1 = ((j + n : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  rw [← hcast, Complex.cpow_natCast, hgam]

/-- Frobenius power-series expansion of $I_\nu(z)$ for arbitrary complex order $\nu$ and argument
$z$. -/
theorem hasSum_modifiedBesselISeries (ν z : ℂ) :
    HasSum
      (fun j : ℕ ↦
        (z / 2) ^ (2 * (j : ℂ) + ν) / (j.factorial * Complex.Gamma (j + ν + 1)))
      (modifiedBesselISeries ν z) := by
  rw [modifiedBesselISeries_eq_besselI]
  exact Complex.hasSum_besselI ν z

/-- Power-series expansion of $I_n(z)$ for nonnegative integer order $n \in \mathbb{N}$. -/
theorem hasSum_modifiedBesselISeries_natCast (n : ℕ) (z : ℂ) :
    HasSum
      (fun j : ℕ ↦ (z / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial))
      (modifiedBesselISeries n z) := by
  rw [modifiedBesselISeries_eq_besselI]
  exact Complex.hasSum_besselI_natCast n z

/-- The real part of `besselJSeries` at real order and real argument equals `Real.besselJ`. -/
theorem besselJSeries_ofReal_re (ν x : ℝ) :
    (besselJSeries (ν : ℂ) (x : ℂ)).re = Real.besselJ ν x := by
  rw [besselJSeries_def, Real.besselJ_def]

/-- For `0 ≤ x`, `(Real.besselJ ν x : ℂ) = Complex.besselJ ν x`. -/
theorem ofReal_besselJ_of_nonneg (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (Real.besselJ ν x : ℂ) = Complex.besselJ ν x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · by_cases h : ν = 0 <;> simp [h, Complex.besselJ_zero]
  have hx2 : 0 ≤ x / 2 := by positivity
  have hF_im := Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 1) (-(x / 2) ^ 2)
  rw [Real.besselJ_eq_rpow_mul, Complex.besselJ_def, Complex.ofReal_mul, Complex.ofReal_cpow hx2]
  push_cast at hF_im ⊢
  congr 1
  exact Complex.ext rfl hF_im.symm

/-- For `n : ℤ` and every `x : ℝ`, `(Real.besselJ n x : ℂ) = Complex.besselJ n x`. -/
theorem ofReal_besselJ_intCast (n : ℤ) (x : ℝ) :
    (Real.besselJ n x : ℂ) = Complex.besselJ n x := by
  have hF_im := Complex.regularizedHGFun_zero_singleton_ofReal_im ((n : ℝ) + 1) (-(x / 2) ^ 2)
  have him : (Complex.besselJ (n : ℂ) (x : ℂ)).im = 0 := by
    rw [Complex.besselJ_def]
    dsimp only
    rw [Complex.cpow_intCast]
    have hzpow : (((x : ℂ) / 2) ^ n).im = 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_zpow]
      exact Complex.ofReal_im _
    push_cast at hF_im
    rw [Complex.mul_im, hF_im, hzpow, mul_zero, zero_mul, add_zero]
  have hre : (Complex.besselJ (n : ℂ) (x : ℂ)).re = Real.besselJ n x := by
    simpa [besselJSeries_eq_besselJ] using besselJSeries_ofReal_re (n : ℝ) x
  exact Complex.ext hre.symm him.symm

/-- The real part of `modifiedBesselISeries` at real order and real argument equals
`Real.besselI`. -/
theorem modifiedBesselISeries_ofReal_re (ν x : ℝ) :
    (modifiedBesselISeries (ν : ℂ) (x : ℂ)).re = Real.besselI ν x := by
  rw [modifiedBesselISeries_eq_besselI]
  exact Complex.besselI_ofReal_re ν x

/-! ### Integer-Order Parity and Reflection Identities -/

/-- Reflection in integer order: $J_{-n}(z) = (-1)^n J_n(z)$. -/
theorem besselJSeries_neg_int (n : ℤ) (z : ℂ) :
    besselJSeries (-n : ℤ) z = (-1 : ℂ) ^ n * besselJSeries n z := by
  simp [Complex.besselJ_neg_int]

/-- Parity in argument for integer order: $J_n(-z) = (-1)^n J_n(z)$. -/
theorem besselJSeries_int_neg (n : ℤ) (z : ℂ) :
    besselJSeries n (-z) = (-1 : ℂ) ^ n * besselJSeries n z := by
  rw [besselJSeries_eq_besselJ, besselJSeries_eq_besselJ]
  exact Complex.besselJ_int_neg n z

/-- Real integer-order reflection: $J_{-n}(x) = (-1)^n J_n(x)$. -/
theorem realBesselJ_neg_int (n : ℤ) (x : ℝ) :
    Real.besselJ ((-n : ℤ) : ℝ) x = (-1 : ℝ) ^ n * Real.besselJ (n : ℝ) x := by
  have h := congrArg Complex.re (Complex.besselJ_neg_int n (x : ℂ))
  have h1 : (Complex.besselJ (-(n : ℂ)) (x : ℂ)).re = Real.besselJ ((-n : ℤ) : ℝ) x := by
    simpa [besselJSeries_eq_besselJ] using besselJSeries_ofReal_re ((-n : ℤ) : ℝ) x
  rw [h1, ← ofReal_besselJ_intCast, show (-1 : ℂ) ^ n * (Real.besselJ n x : ℂ) =
    (((-1 : ℝ) ^ n * Real.besselJ n x : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re] at h
  exact h

/-- Real integer-order parity: $J_n(-x) = (-1)^n J_n(x)$. -/
theorem realBesselJ_int_neg (n : ℤ) (x : ℝ) :
    Real.besselJ (n : ℝ) (-x) = (-1 : ℝ) ^ n * Real.besselJ (n : ℝ) x := by
  have h := congrArg Complex.re (Complex.besselJ_int_neg n (x : ℂ))
  have h1 : (Complex.besselJ (n : ℂ) (-(x : ℂ))).re = Real.besselJ (n : ℝ) (-x) := by
    simpa [besselJSeries_eq_besselJ] using besselJSeries_ofReal_re (n : ℝ) (-x)
  rw [h1, ← ofReal_besselJ_intCast, show (-1 : ℂ) ^ n * (Real.besselJ n x : ℂ) =
    (((-1 : ℝ) ^ n * Real.besselJ n x : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re] at h
  exact h

/-- Reflection in integer order for modified Bessel functions: $I_{-n}(z) = I_n(z)$. -/
theorem modifiedBesselISeries_neg_int (n : ℤ) (z : ℂ) :
    modifiedBesselISeries (-n : ℤ) z = modifiedBesselISeries n z := by
  simp [Complex.besselI_neg_int]

/-- Parity in argument for integer-order modified Bessel functions:
$I_n(-z) = (-1)^n I_n(z)$. -/
theorem modifiedBesselISeries_int_neg (n : ℤ) (z : ℂ) :
    modifiedBesselISeries n (-z) = (-1 : ℂ) ^ n * modifiedBesselISeries n z := by
  rw [modifiedBesselISeries_eq_besselI, modifiedBesselISeries_eq_besselI]
  exact Complex.besselI_int_neg n z

/-! ### Exact Wick Rotation Between $I_\nu$ and $J_\nu$ -/

private lemma cpow_I_mul_of_re_pos (ν : ℂ) {w : ℂ} (hw : 0 < w.re) :
    (Complex.I * w) ^ ν = Complex.exp (Complex.I * Real.pi * ν / 2) * w ^ ν := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  have hIw0 : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw0
  have harg : |w.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have harg_lo : -(Real.pi / 2) < w.arg := (abs_lt.mp harg).1
  have harg_hi : w.arg < Real.pi / 2 := (abs_lt.mp harg).2
  have hlog : Complex.log (Complex.I * w) = Complex.log Complex.I + Complex.log w := by
    apply Complex.log_mul Complex.I_ne_zero hw0
    rw [Complex.arg_I]
    exact ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Complex.cpow_def_of_ne_zero hIw0, Complex.cpow_def_of_ne_zero hw0, hlog,
    Complex.log_I, add_mul, Complex.exp_add]
  congr 2
  ring

/-- Wick rotation in the right half-plane $\mathrm{Re}\, z > 0$:
$J_\nu(i z) = e^{i \pi \nu / 2} I_\nu(z)$. -/
theorem besselJSeries_I_mul_of_re_pos (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselJSeries ν (Complex.I * z) =
      Complex.exp (Complex.I * Real.pi * ν / 2) * modifiedBesselISeries ν z := by
  rw [besselJSeries_def, modifiedBesselISeries_def]
  have hw : 0 < (z / 2).re := by
    have h2 : (z / 2).re = z.re / 2 := by simp
    linarith
  have hmul : Complex.I * z / 2 = Complex.I * (z / 2) := by ring
  have hsq : -((Complex.I * z / 2) ^ 2) = (z / 2) ^ 2 := by
    linear_combination -(z / 2) ^ 2 * Complex.I_sq
  rw [hsq, hmul, cpow_I_mul_of_re_pos ν hw, mul_assoc]

/-- Inverse Wick rotation in the right half-plane $\mathrm{Re}\, z > 0$:
$I_\nu(z) = e^{-i \pi \nu / 2} J_\nu(i z)$. -/
theorem modifiedBesselISeries_eq_cexp_mul_besselJSeries_of_re_pos (ν : ℂ) {z : ℂ}
    (hz : 0 < z.re) :
    modifiedBesselISeries ν z =
      Complex.exp (-Complex.I * Real.pi * ν / 2) * besselJSeries ν (Complex.I * z) := by
  rw [besselJSeries_I_mul_of_re_pos ν hz, ← mul_assoc, ← Complex.exp_add]
  have h0 : -Complex.I * Real.pi * ν / 2 + Complex.I * Real.pi * ν / 2 = 0 := by ring
  rw [h0, Complex.exp_zero, one_mul]

/-- Wick rotation along the positive real axis $x > 0$:
$I_\nu(x) = e^{-i \pi \nu / 2} J_\nu(i x)$. -/
theorem modifiedBesselISeries_ofReal_pos (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    modifiedBesselISeries ν x =
      Complex.exp (-Complex.I * Real.pi * ν / 2) * besselJSeries ν (Complex.I * x) :=
  modifiedBesselISeries_eq_cexp_mul_besselJSeries_of_re_pos ν (by simpa using hx)

/-- Global Wick rotation for integer order $n \in \mathbb{Z}$ and arbitrary $z \in \mathbb{C}$:
$i^n I_n(z) = J_n(i z)$. -/
theorem modifiedBesselISeries_int_eq_besselJSeries (n : ℤ) (z : ℂ) :
    Complex.I ^ n * modifiedBesselISeries n z = besselJSeries n (Complex.I * z) := by
  rw [modifiedBesselISeries_def, besselJSeries_def]
  have hsq : -((Complex.I * z / 2) ^ 2) = (z / 2) ^ 2 := by
    linear_combination -(z / 2) ^ 2 * Complex.I_sq
  have hmul : Complex.I * z / 2 = Complex.I * (z / 2) := by ring
  rw [hsq, hmul, Complex.cpow_intCast, Complex.cpow_intCast, mul_zpow, mul_assoc]

/-- Global Wick rotation for integer order $n \in \mathbb{Z}$ in the form
$J_n(i z) = i^n I_n(z)$. -/
theorem besselJSeries_int_I_mul (n : ℤ) (z : ℂ) :
    besselJSeries n (Complex.I * z) = Complex.I ^ n * modifiedBesselISeries n z :=
  (modifiedBesselISeries_int_eq_besselJSeries n z).symm

/-! ### Derivative Ladders and Three-Term Recurrences -/

/-- Three-term recurrence for $J_\nu(z)$ away from the origin:
$J_{\nu - 1}(z) + J_{\nu + 1}(z) = \frac{2 \nu}{z} J_\nu(z)$. -/
theorem besselJSeries_sub_one_add_add_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJSeries (ν - 1) z + besselJSeries (ν + 1) z = (2 * ν / z) * besselJSeries ν z := by
  simp only [besselJSeries_eq_besselJ]
  have hrec := Complex.two_mul_self_mul_besselJ ν z
  field_simp [hz]
  linear_combination -hrec

/-- Real three-term recurrence $2 \nu J_\nu(x) = x J_{\nu - 1}(x) + x J_{\nu + 1}(x)$. -/
theorem realBesselJ_two_mul_self (ν x : ℝ) :
    2 * ν * Real.besselJ ν x = x * Real.besselJ (ν - 1) x + x * Real.besselJ (ν + 1) x := by
  have hc := congrArg Complex.re (Complex.two_mul_self_mul_besselJ (ν : ℂ) (x : ℂ))
  have h0 : (Complex.besselJ (ν : ℂ) (x : ℂ)).re = Real.besselJ ν x := by
    simpa [besselJSeries_eq_besselJ] using besselJSeries_ofReal_re ν x
  have hm : (Complex.besselJ ((ν : ℂ) - 1) (x : ℂ)).re = Real.besselJ (ν - 1) x := by
    simpa [besselJSeries_eq_besselJ] using besselJSeries_ofReal_re (ν - 1) x
  have hp : (Complex.besselJ ((ν : ℂ) + 1) (x : ℂ)).re = Real.besselJ (ν + 1) x := by
    simpa [besselJSeries_eq_besselJ] using besselJSeries_ofReal_re (ν + 1) x
  have hLHS : (2 * (ν : ℂ) * Complex.besselJ (ν : ℂ) (x : ℂ)).re = 2 * ν * Real.besselJ ν x := by
    rw [show (2 : ℂ) * (ν : ℂ) = ((2 * ν : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, h0]
  have hRHS : ((x : ℂ) * Complex.besselJ ((ν : ℂ) - 1) (x : ℂ) +
      (x : ℂ) * Complex.besselJ ((ν : ℂ) + 1) (x : ℂ)).re =
      x * Real.besselJ (ν - 1) x + x * Real.besselJ (ν + 1) x := by
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hm, hp]
  rw [hLHS, hRHS] at hc
  exact hc

/-- Derivative $J_\nu'(z) = \frac{\nu}{z} J_\nu(z) - J_{\nu + 1}(z)$ on `Complex.slitPlane`. -/
theorem hasDerivAt_besselJSeries (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (besselJSeries ν) (ν / z * besselJSeries ν z - besselJSeries (ν + 1) z) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  have hpow := ((hasDerivAt_id' z).div_const (2 : ℂ)).cpow_const (c := ν)
    (by simpa [Complex.slitPlane] using hz)
  have hq : HasDerivAt (fun w : ℂ ↦ -(w / 2) ^ 2) (-(z / 2)) z :=
    (((hasDerivAt_id' z).div_const 2).pow 2).neg.congr_deriv (by ring)
  have hF :=
    (Complex.hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) (-(z / 2) ^ 2)).comp z hq
  refine ((hpow.mul hF).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by rw [besselJSeries_def]; rfl)).congr_deriv ?_
  have hp1 : (z / 2) ^ (ν - 1) * (1 / 2) = z⁻¹ * (z / 2) ^ ν := by
    have h1 : (z / 2) ^ ν = (z / 2) ^ (ν - 1) * (z / 2) := by
      conv_lhs => rw [show ν = (ν - 1) + 1 by ring, Complex.cpow_add _ _ hz2, Complex.cpow_one]
    rw [h1]
    field_simp [hz0]
  have hp2 : (z / 2) ^ ν * (z / 2) = (z / 2) ^ (ν + 1) := by
    rw [Complex.cpow_add _ _ hz2, Complex.cpow_one]
  simp only [Function.comp_apply, one_div] at hp1 ⊢
  rw [besselJSeries_def, besselJSeries_def]
  linear_combination ν * Complex.regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) * hp1 -
    Complex.regularizedHGFun 0 {ν + 1 + 1} (-(z / 2) ^ 2) * hp2

/-- Symmetric derivative $J_\nu'(z) = (J_{\nu - 1}(z) - J_{\nu + 1}(z)) / 2$ on
`Complex.slitPlane`. -/
theorem hasDerivAt_besselJSeries_div (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (besselJSeries ν) ((besselJSeries (ν - 1) z - besselJSeries (ν + 1) z) / 2) z := by
  refine (hasDerivAt_besselJSeries ν hz).congr_deriv ?_
  have hrec := besselJSeries_sub_one_add_add_one ν (Complex.slitPlane_ne_zero hz)
  linear_combination -hrec / 2

/-- Real derivative $J_\nu'(x) = \frac{\nu}{x} J_\nu(x) - J_{\nu + 1}(x)$ for $x > 0$. -/
theorem hasDerivAt_realBesselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselJ ν) (ν / x * Real.besselJ ν x - Real.besselJ (ν + 1) x) x := by
  have hz : (x : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx))
  have hc := (hasDerivAt_besselJSeries (ν : ℂ) hz).comp_ofReal
  have hre : HasDerivAt (fun t : ℝ ↦ (besselJSeries (ν : ℂ) (t : ℂ)).re)
      (((ν : ℂ) / (x : ℂ) * besselJSeries (ν : ℂ) (x : ℂ) -
        besselJSeries ((ν : ℂ) + 1) (x : ℂ)).re) x := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  have hfun : (fun t : ℝ ↦ (besselJSeries (ν : ℂ) (t : ℂ)).re) = Real.besselJ ν :=
    funext (besselJSeries_ofReal_re ν)
  rw [hfun] at hre
  refine hre.congr_deriv ?_
  have h0 : (besselJSeries (ν : ℂ) (x : ℂ)) = (Real.besselJ ν x : ℂ) := by
    rw [besselJSeries_eq_besselJ, ofReal_besselJ_of_nonneg ν hx.le]
  have h1 : (besselJSeries ((ν : ℂ) + 1) (x : ℂ)) = (Real.besselJ (ν + 1) x : ℂ) := by
    rw [besselJSeries_eq_besselJ, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ofReal_besselJ_of_nonneg (ν + 1) hx.le]
  rw [h0, h1]
  have hcast : (ν : ℂ) / (x : ℂ) * (Real.besselJ ν x : ℂ) - (Real.besselJ (ν + 1) x : ℂ) =
      ((ν / x * Real.besselJ ν x - Real.besselJ (ν + 1) x : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Symmetric real derivative $J_\nu'(x) = (J_{\nu - 1}(x) - J_{\nu + 1}(x)) / 2$ for $x > 0$. -/
theorem hasDerivAt_realBesselJ_div (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselJ ν) ((Real.besselJ (ν - 1) x - Real.besselJ (ν + 1) x) / 2) x := by
  refine (hasDerivAt_realBesselJ ν hx).congr_deriv ?_
  have hrec := realBesselJ_two_mul_self ν x
  field_simp [hx.ne']
  linear_combination hrec

/-- Raising derivative ladder on the slit plane:
$\frac{d}{dz} (z^\nu J_\nu(z)) = z^\nu J_{\nu - 1}(z)$. -/
theorem hasDerivAt_cpow_mul_besselJSeries (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun w ↦ w ^ ν * besselJSeries ν w) (z ^ ν * besselJSeries (ν - 1) z) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ ν) (ν * z ^ (ν - 1)) z :=
    ((hasDerivAt_id' z).cpow_const hz).congr_deriv (mul_one _)
  have h2 := hasDerivAt_besselJSeries ν hz
  have hprod := h1.mul h2
  have hrec := besselJSeries_sub_one_add_add_one ν hz0
  have hcpow : z ^ (ν - 1) = z ^ ν / z := by
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one]
  convert hprod using 1
  rw [hcpow]
  linear_combination z ^ ν * hrec

/-- Lowering derivative ladder on the slit plane:
$\frac{d}{dz} (z^{-\nu} J_\nu(z)) = -z^{-\nu} J_{\nu + 1}(z)$. -/
theorem hasDerivAt_cpow_neg_mul_besselJSeries (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun w ↦ w ^ (-ν) * besselJSeries ν w)
      (-(z ^ (-ν) * besselJSeries (ν + 1) z)) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ (-ν)) ((-ν) * z ^ (-ν - 1)) z :=
    ((hasDerivAt_id' z).cpow_const hz).congr_deriv (mul_one _)
  have h2 := hasDerivAt_besselJSeries ν hz
  have hprod := h1.mul h2
  have hcpow : z ^ (-ν - 1) = z ^ (-ν) / z := by
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one]
  convert hprod using 1
  rw [hcpow]
  ring

/-- Derivative-difference formula on the slit plane:
$2 J_\nu'(z) = J_{\nu - 1}(z) - J_{\nu + 1}(z)$. -/
theorem two_mul_deriv_besselJSeries (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    2 * deriv (besselJSeries ν) z = besselJSeries (ν - 1) z - besselJSeries (ν + 1) z := by
  rw [(hasDerivAt_besselJSeries_div ν hz).deriv]
  ring

/-- Three-term recurrence for $I_\nu(z)$ away from the origin:
$I_{\nu - 1}(z) - I_{\nu + 1}(z) = \frac{2 \nu}{z} I_\nu(z)$. -/
theorem modifiedBesselISeries_sub_one_sub_add_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    modifiedBesselISeries (ν - 1) z - modifiedBesselISeries (ν + 1) z =
      (2 * ν / z) * modifiedBesselISeries ν z := by
  simp only [modifiedBesselISeries_eq_besselI]
  have hrec := Complex.two_mul_self_mul_besselI ν z
  field_simp [hz]
  linear_combination -hrec

/-- Raising derivative ladder for $I_\nu(z)$ on the slit plane:
$\frac{d}{dz} (z^\nu I_\nu(z)) = z^\nu I_{\nu - 1}(z)$. -/
theorem hasDerivAt_cpow_mul_modifiedBesselISeries (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun w ↦ w ^ ν * modifiedBesselISeries ν w)
      (z ^ ν * modifiedBesselISeries (ν - 1) z) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ ν) (ν * z ^ (ν - 1)) z :=
    ((hasDerivAt_id' z).cpow_const hz).congr_deriv (mul_one _)
  have h2 : HasDerivAt (modifiedBesselISeries ν)
      (modifiedBesselISeries (ν + 1) z + ν / z * modifiedBesselISeries ν z) z := by
    have hfun : modifiedBesselISeries ν = Complex.besselI ν :=
      funext (modifiedBesselISeries_eq_besselI ν)
    rw [hfun]
    simpa only [modifiedBesselISeries_eq_besselI] using Complex.hasDerivAt_besselI ν hz
  have hprod := h1.mul h2
  have hrec := modifiedBesselISeries_sub_one_sub_add_one ν hz0
  have hcpow : z ^ (ν - 1) = z ^ ν / z := by
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one]
  convert hprod using 1
  rw [hcpow]
  linear_combination z ^ ν * hrec

/-- Lowering derivative ladder for $I_\nu(z)$ on the slit plane:
$\frac{d}{dz} (z^{-\nu} I_\nu(z)) = z^{-\nu} I_{\nu + 1}(z)$. -/
theorem hasDerivAt_cpow_neg_mul_modifiedBesselISeries (ν : ℂ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun w ↦ w ^ (-ν) * modifiedBesselISeries ν w)
      (z ^ (-ν) * modifiedBesselISeries (ν + 1) z) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ (-ν)) ((-ν) * z ^ (-ν - 1)) z :=
    ((hasDerivAt_id' z).cpow_const hz).congr_deriv (mul_one _)
  have h2 : HasDerivAt (modifiedBesselISeries ν)
      (modifiedBesselISeries (ν + 1) z + ν / z * modifiedBesselISeries ν z) z := by
    have hfun : modifiedBesselISeries ν = Complex.besselI ν :=
      funext (modifiedBesselISeries_eq_besselI ν)
    rw [hfun]
    simpa only [modifiedBesselISeries_eq_besselI] using Complex.hasDerivAt_besselI ν hz
  have hprod := h1.mul h2
  have hcpow : z ^ (-ν - 1) = z ^ (-ν) / z := by
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one]
  convert hprod using 1
  rw [hcpow]
  ring

/-- Derivative-sum formula for $I_\nu(z)$ on the slit plane:
$2 I_\nu'(z) = I_{\nu - 1}(z) + I_{\nu + 1}(z)$. -/
theorem two_mul_deriv_modifiedBesselISeries (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    2 * deriv (modifiedBesselISeries ν) z =
      modifiedBesselISeries (ν - 1) z + modifiedBesselISeries (ν + 1) z := by
  have h : deriv (modifiedBesselISeries ν) z =
      (modifiedBesselISeries (ν - 1) z + modifiedBesselISeries (ν + 1) z) / 2 := by
    have hfun : modifiedBesselISeries ν = Complex.besselI ν :=
      funext (modifiedBesselISeries_eq_besselI ν)
    rw [hfun]
    simpa only [modifiedBesselISeries_eq_besselI] using Complex.deriv_besselI_eq_add_div ν hz
  rw [h]
  ring

/-- Combined three-term recurrence and derivative-ladder theorem for the cylindrical Bessel
function $J_\nu(z)$ on the slit plane. -/
theorem besselJ_threeTerm_and_derivLadder (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun w ↦ w ^ ν * besselJSeries ν w) (z ^ ν * besselJSeries (ν - 1) z) z ∧
    HasDerivAt (fun w ↦ w ^ (-ν) * besselJSeries ν w)
      (-(z ^ (-ν) * besselJSeries (ν + 1) z)) z ∧
    besselJSeries (ν - 1) z + besselJSeries (ν + 1) z = (2 * ν / z) * besselJSeries ν z ∧
    2 * deriv (besselJSeries ν) z = besselJSeries (ν - 1) z - besselJSeries (ν + 1) z :=
  ⟨hasDerivAt_cpow_mul_besselJSeries ν hz,
   hasDerivAt_cpow_neg_mul_besselJSeries ν hz,
   besselJSeries_sub_one_add_add_one ν (Complex.slitPlane_ne_zero hz),
   two_mul_deriv_besselJSeries ν hz⟩

/-! ### Generating Functions, Jacobi–Anger, Bessel's Integral, Addition, and Parseval -/

private lemma laurent_term_eq (z : ℂ) {t : ℂ} (ht : t ≠ 0) (k j : ℕ) :
    ((z * t / 2) ^ k / k.factorial) * ((-z / (2 * t)) ^ j / j.factorial) =
      ((-1 : ℂ) ^ j * (z / 2) ^ (k + j) / (k.factorial * j.factorial)) * t ^ ((k : ℤ) - j) := by
  have hpow : (z * t / 2) ^ k * (-z / (2 * t)) ^ j =
      (-1 : ℂ) ^ j * (z / 2) ^ (k + j) * t ^ ((k : ℤ) - j) := by
    rw [show z * t / 2 = (z / 2) * t by ring,
      show -z / (2 * t) = (-1 : ℂ) * (z / 2) * t⁻¹ by field_simp [ht],
      mul_pow, mul_pow, mul_pow, inv_pow, zpow_sub₀ ht, zpow_natCast, zpow_natCast, pow_add,
      div_eq_mul_inv]
    ring
  rw [div_mul_div_comm, hpow, mul_div_right_comm]

/-- Laurent generating function for integer-order cylindrical Bessel functions:
$\sum_{n \in \mathbb{Z}} J_n(z) t^n = \exp\!\left(\frac{z}{2}(t - t^{-1})\right)$ for $t \neq 0$. -/
theorem hasSum_besselJSeries_laurent (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun n : ℤ ↦ besselJSeries n z * t ^ n) (Complex.exp (z / 2 * (t - t⁻¹))) := by
  let a : ℕ → ℂ := fun k ↦ (z * t / 2) ^ k / k.factorial
  let b : ℕ → ℂ := fun j ↦ (-z / (2 * t)) ^ j / j.factorial
  have ha : HasSum a (Complex.exp (z * t / 2)) := by
    simpa [a, Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (z * t / 2)
  have hb : HasSum b (Complex.exp (-z / (2 * t))) := by
    simpa [b, Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (-z / (2 * t))
  have ha_norm : Summable fun k ↦ ‖a k‖ :=
    (Real.summable_pow_div_factorial ‖z * t / 2‖).congr fun k ↦ by simp [a, norm_pow]
  have hb_norm : Summable fun j ↦ ‖b j‖ :=
    (Real.summable_pow_div_factorial ‖-z / (2 * t)‖).congr fun j ↦ by simp [b, norm_pow]
  have hprod : HasSum (fun p : ℕ × ℕ ↦ a p.1 * b p.2) (Complex.exp (z / 2 * (t - t⁻¹))) := by
    convert ha.mul hb (summable_mul_of_summable_norm ha_norm hb_norm) using 1
    rw [← Complex.exp_add]
    congr 1
    field_simp [ht]
    ring
  let fib : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) - p.2
  have hsigma := (Equiv.sigmaFiberEquiv fib).hasSum_iff.mpr hprod
  refine hsigma.sigma fun n ↦ ?_
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg n
  rcases hm with rfl | rfl
  · let e : ℕ ≃ {p : ℕ × ℕ // fib p = (m : ℤ)} :=
      { toFun := fun j ↦ ⟨(j + m, j), by dsimp [fib]; omega⟩
        invFun := fun p ↦ p.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨k, j⟩, hkj⟩ ↦ Subtype.ext <| Prod.ext
          (by have hk : (k : ℤ) - j = m := hkj; dsimp; omega) rfl }
    rw [← e.hasSum_iff]
    refine ((hasSum_besselJSeries_natCast m z).mul_right (t ^ (m : ℤ))).congr_fun fun j ↦ ?_
    simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply]
    dsimp [e, a, b]
    rw [laurent_term_eq z ht, show j + m + j = 2 * j + m by omega,
      show ((j + m : ℕ) : ℤ) - j = m by omega, mul_comm ((j + m).factorial : ℂ)]
  · let e : ℕ ≃ {p : ℕ × ℕ // fib p = -(m : ℤ)} :=
      { toFun := fun j ↦ ⟨(j, j + m), by dsimp [fib]; omega⟩
        invFun := fun p ↦ p.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨k, j⟩, hkj⟩ ↦ Subtype.ext <| Prod.ext rfl
          (by have hk : (k : ℤ) - j = -m := hkj; dsimp; omega) }
    rw [← e.hasSum_iff, besselJSeries_neg_int (m : ℤ) z]
    refine (((hasSum_besselJSeries_natCast m z).mul_left ((-1 : ℂ) ^ (m : ℤ))).mul_right
      (t ^ (-(m : ℤ)))).congr_fun fun j ↦ ?_
    simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply]
    dsimp [e, a, b]
    rw [laurent_term_eq z ht]
    have hsign : (-1 : ℂ) ^ (m : ℤ) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ (j + m) := by
      rw [zpow_natCast, ← pow_add, add_comm]
    rw [show j + (j + m) = 2 * j + m by omega, show (j : ℤ) - (j + m : ℕ) = -(m : ℤ) by omega,
      ← mul_div_assoc, ← mul_assoc ((-1 : ℂ) ^ (m : ℤ)), hsign]

/-- Laurent generating function for integer-order modified Bessel functions:
$\sum_{n \in \mathbb{Z}} I_n(z) t^n = \exp\!\left(\frac{z}{2}(t + t^{-1})\right)$ for $t \neq 0$. -/
theorem hasSum_modifiedBesselISeries_laurent (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun n : ℤ ↦ modifiedBesselISeries n z * t ^ n)
      (Complex.exp (z / 2 * (t + t⁻¹))) := by
  have hnegI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have ht' : -Complex.I * t ≠ 0 := mul_ne_zero hnegI ht
  have h := hasSum_besselJSeries_laurent (Complex.I * z) ht'
  have hterm : (fun n : ℤ ↦ besselJSeries n (Complex.I * z) * (-Complex.I * t) ^ n) =
      (fun n : ℤ ↦ modifiedBesselISeries n z * t ^ n) := by
    funext n
    rw [besselJSeries_int_I_mul, mul_zpow]
    have hI : Complex.I ^ n * (-Complex.I) ^ n = 1 := by
      rw [← mul_zpow]
      have h1 : Complex.I * (-Complex.I) = 1 := by
        linear_combination -Complex.I_sq
      rw [h1, one_zpow]
    calc
      Complex.I ^ n * modifiedBesselISeries n z * ((-Complex.I) ^ n * t ^ n)
          = (Complex.I ^ n * (-Complex.I) ^ n) * (modifiedBesselISeries n z * t ^ n) := by ring
      _ = modifiedBesselISeries n z * t ^ n := by rw [hI, one_mul]
  have hval : Complex.I * z / 2 * (-Complex.I * t - (-Complex.I * t)⁻¹) =
      z / 2 * (t + t⁻¹) := by
    have hinv : (-Complex.I : ℂ)⁻¹ = Complex.I := by
      rw [inv_eq_iff_eq_inv, Complex.inv_I]
    rw [mul_inv, hinv]
    linear_combination z / 2 * (-t - t⁻¹) * Complex.I_sq
  rw [hterm, hval] at h
  exact h

/-- Jacobi–Anger expansion for cylindrical Bessel functions:
$\sum_{n \in \mathbb{Z}} J_n(z) e^{i n \theta} = e^{i z \sin \theta}$. -/
theorem hasSum_besselJSeries_jacobiAnger (z : ℂ) (θ : ℝ) :
    HasSum (fun n : ℤ ↦ besselJSeries n z * Complex.exp (Complex.I * n * θ))
      (Complex.exp (Complex.I * z * Real.sin θ)) := by
  have h := hasSum_besselJSeries_laurent z (Complex.exp_ne_zero (Complex.I * θ))
  have hexp : z / 2 * (Complex.exp (Complex.I * θ) - (Complex.exp (Complex.I * θ))⁻¹) =
      Complex.I * z * Real.sin θ := by
    rw [← Complex.exp_neg, Complex.ofReal_sin, Complex.sin,
      show -(Complex.I * (θ : ℂ)) = -(θ : ℂ) * Complex.I by ring,
      show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring]
    linear_combination z * (Complex.exp ((θ : ℂ) * Complex.I) -
      Complex.exp (-((θ : ℂ) * Complex.I))) / 2 * Complex.I_sq
  rw [hexp] at h
  refine h.congr_fun fun n ↦ ?_
  rw [← Complex.exp_int_mul]
  congr 2
  ring

/-- Jacobi–Anger expansion for modified Bessel functions:
$\sum_{n \in \mathbb{Z}} I_n(z) e^{i n \theta} = e^{z \cos \theta}$. -/
theorem hasSum_modifiedBesselISeries_jacobiAnger (z : ℂ) (θ : ℝ) :
    HasSum (fun n : ℤ ↦ modifiedBesselISeries n z * Complex.exp (Complex.I * n * θ))
      (Complex.exp (z * Real.cos θ)) := by
  have h := hasSum_modifiedBesselISeries_laurent z (Complex.exp_ne_zero (Complex.I * θ))
  have hterm :
      (fun n : ℤ ↦ modifiedBesselISeries n z * (Complex.exp (Complex.I * θ)) ^ n) =
      (fun n : ℤ ↦ modifiedBesselISeries n z * Complex.exp (Complex.I * n * θ)) := by
    funext n
    rw [← Complex.exp_int_mul]
    congr 2
    ring
  have hval : z / 2 * (Complex.exp (Complex.I * θ) + (Complex.exp (Complex.I * θ))⁻¹) =
      z * Real.cos θ := by
    rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    have h1 : (θ : ℂ) * Complex.I = Complex.I * θ := mul_comm _ _
    have h2 : -(θ : ℂ) * Complex.I = -(Complex.I * θ) := by ring
    rw [h1, h2]
    ring
  rw [hterm, hval] at h
  exact h

private lemma summable_norm_besselJSeries_int (u : ℂ) :
    Summable (fun k : ℤ ↦ ‖besselJSeries k u‖) := by
  have h2 : Summable (fun k : ℤ ↦ besselJSeries k u * (2 : ℂ) ^ k) :=
    (hasSum_besselJSeries_laurent u (by norm_num : (2 : ℂ) ≠ 0)).summable
  have hnat_summ : Summable (fun k : ℕ ↦ besselJSeries (k : ℤ) u * (2 : ℂ) ^ (k : ℤ)) :=
    h2.comp_injective Int.ofNat_injective
  have htend : Tendsto (fun k : ℕ ↦ besselJSeries (k : ℤ) u * (2 : ℂ) ^ (k : ℤ)) atTop (𝓝 0) :=
    hnat_summ.tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in atTop, ‖besselJSeries (k : ℤ) u * (2 : ℂ) ^ (k : ℤ)‖ ≤ 1 := by
    have h0 := (tendsto_norm_zero.comp htend).eventually (gt_mem_nhds zero_lt_one)
    exact h0.mono fun k hk ↦ le_of_lt hk
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hnat : Summable (fun k : ℕ ↦ ‖besselJSeries (k : ℤ) u‖) := by
    refine Summable.of_norm_bounded_eventually_nat hgeom (hev.mono fun k hk ↦ ?_)
    rw [norm_norm]
    have hpow : ‖(2 : ℂ) ^ (k : ℤ)‖ = (2 : ℝ) ^ k := by
      simp [zpow_natCast]
    rw [norm_mul, hpow] at hk
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc
      ‖besselJSeries (k : ℤ) u‖ =
          ‖besselJSeries (k : ℤ) u‖ * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
        rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
      _ ≤ 1 * (1 / 2 : ℝ) ^ k := by gcongr
      _ = (1 / 2 : ℝ) ^ k := one_mul _
  have hneg : Summable (fun k : ℕ ↦ ‖besselJSeries ((-(k : ℤ) : ℤ)) u‖) := by
    refine hnat.congr fun k ↦ ?_
    rw [besselJSeries_neg_int (k : ℤ) u, norm_mul, norm_zpow,
      norm_neg, norm_one, one_zpow, one_mul]
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hneg⟩

/-- Complex Bessel integral representation on $[-\pi, \pi]$ for integer orders:
$J_n(z) = \frac{1}{2\pi} \int_{-\pi}^\pi e^{i (z \sin \theta - n \theta)}\, d\theta$. -/
theorem besselJSeries_int_eq_integral (n : ℤ) (z : ℂ) :
    besselJSeries n z = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (z * Real.sin θ - n * θ)) := by
  have hdom : HasSum (fun m : ℤ ↦ ∫ θ in (-Real.pi)..Real.pi,
        besselJSeries m z * Complex.exp (((m - n : ℤ) : ℂ) * θ * Complex.I))
      (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (z * Real.sin θ - n * θ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ ‖besselJSeries m z‖) (fun m ↦ by fun_prop)
      (fun m ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ summable_norm_besselJSeries_int z)
      intervalIntegrable_const (ae_of_all _ fun θ _ ↦ ?_)
    · rw [norm_mul, show ((m - n : ℤ) : ℂ) * θ * Complex.I =
        (((m - n : ℤ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · convert (hasSum_besselJSeries_jacobiAnger z θ).mul_right
        (Complex.exp (-Complex.I * n * θ)) using 1
      · ext m
        symm
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      · rw [← Complex.exp_add]
        congr 1
        ring
  have heval (m : ℤ) : (∫ θ in (-Real.pi)..Real.pi,
      besselJSeries m z * Complex.exp (((m - n : ℤ) : ℂ) * θ * Complex.I)) =
      if m = n then 2 * (Real.pi : ℂ) * besselJSeries n z else 0 := by
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I]
    by_cases hmn : m = n
    · subst hmn
      simp
      ring
    · simp [hmn, sub_ne_zero.mpr hmn]
  simp_rw [heval] at hdom
  have hsingle := (hasSum_ite_eq n (2 * (Real.pi : ℂ) * besselJSeries n z)).unique hdom
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← hsingle, inv_mul_cancel_left₀ hpi]

/-- Bessel's cosine integral representation for integer orders:
$J_n(x) = \frac{1}{\pi} \int_0^\pi \cos(n \theta - x \sin \theta)\, d\theta$. -/
theorem besselJ_int_eq_pi_inv_integral_cos (n : ℤ) (x : ℝ) :
    Real.besselJ n x =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ - x * Real.sin θ) := by
  have hc := congrArg Complex.re (besselJSeries_int_eq_integral n (x : ℂ))
  have hre_lhs : (besselJSeries (n : ℂ) (x : ℂ)).re = Real.besselJ n x :=
    besselJSeries_ofReal_re (n : ℝ) x
  have hre_rhs : ((2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((x : ℂ) * Real.sin θ - n * θ))).re =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Real.cos (x * Real.sin θ - n * θ) := by
    have hinv : ((2 * (Real.pi : ℂ))⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
      ← intervalIntegral.intervalIntegral_re
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Complex.exp (Complex.I * ((x : ℂ) * Real.sin θ - n * θ))).intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have harg : Complex.I * ((x : ℂ) * Real.sin θ - n * θ) =
        ((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [RCLike.re_to_complex, harg, Complex.exp_ofReal_mul_I_re]
  rw [hre_lhs, hre_rhs] at hc
  let g : ℝ → ℝ := fun θ ↦ Real.cos (x * Real.sin θ - n * θ)
  have hsym : (∫ θ in (-Real.pi)..0, g θ) = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) g).symm
    rw [neg_zero] at h
    rw [h]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [g]
    rw [Real.sin_neg, show x * -Real.sin θ - (n : ℝ) * -θ = -(x * Real.sin θ - n * θ) by ring,
      Real.cos_neg]
  have hg_int (a b : ℝ) : IntervalIntegrable g volume a b :=
    (by fun_prop : Continuous g).intervalIntegrable a b
  have hsplit : (∫ θ in (-Real.pi)..Real.pi, g θ) = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-Real.pi) 0)
      (hg_int 0 Real.pi), hsym, two_mul]
  have hcos_eq : (∫ θ in (0 : ℝ)..Real.pi, g θ) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ - x * Real.sin θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [g]
    rw [← Real.cos_neg]
    congr 1
    ring
  rw [hc, hsplit, hcos_eq]
  field_simp [Real.pi_ne_zero]

/-- Neumann's addition theorem for integer-order cylindrical Bessel functions:
$\sum_{k \in \mathbb{Z}} J_k(u) J_{n - k}(v) = J_n(u + v)$ for all $n \in \mathbb{Z}$ and
$u, v \in \mathbb{C}$. -/
theorem hasSum_besselJSeries_neumann_addition (n : ℤ) (u v : ℂ) :
    HasSum (fun k : ℤ ↦ besselJSeries k u * besselJSeries (n - k) v)
      (besselJSeries n (u + v)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let F : ℤ → ℝ → ℂ := fun k θ ↦
    besselJSeries k u * Complex.exp (Complex.I * (v * Real.sin θ - ((n - k : ℤ) : ℂ) * θ))
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hF_cont : ∀ k : ℤ, Continuous (F k) := fun k ↦ by
    dsimp only [F]
    fun_prop
  have hF_int : ∀ k : ℤ, Integrable (F k) μ := fun k ↦
    (hF_cont k).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hbound : ∀ k : ℤ, ∀ θ : ℝ, ‖F k θ‖ ≤ ‖besselJSeries k u‖ * Real.exp |v.im| := by
    intro k θ
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (v * Real.sin θ - ((n - k : ℤ) : ℂ) * θ)).re =
        -(v.im * Real.sin θ) := by
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        Complex.sub_im, Complex.mul_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im, Complex.intCast_im]
      ring
    rw [hre]
    have hle : -(v.im * Real.sin θ) ≤ |v.im| := by
      calc
        -(v.im * Real.sin θ) ≤ |-(v.im * Real.sin θ)| := le_abs_self _
        _ = |v.im| * |Real.sin θ| := by rw [abs_neg, abs_mul]
        _ ≤ |v.im| * 1 := by gcongr; exact Real.abs_sin_le_one θ
        _ = |v.im| := mul_one _
    gcongr
  have hF_sum : Summable fun k : ℤ ↦ ∫ θ, ‖F k θ‖ ∂μ := by
    have hconst : Summable fun k : ℤ ↦
        (2 * Real.pi) * (‖besselJSeries k u‖ * Real.exp |v.im|) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (summable_norm_besselJSeries_int u).mul_left (2 * Real.pi * Real.exp |v.im|)
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun θ ↦ norm_nonneg _)
      (fun k ↦ ?_) hconst
    have hmeas : μ.real Set.univ = 2 * Real.pi := by
      dsimp only [μ]
      rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
      have h2 : Real.pi - -Real.pi = 2 * Real.pi := by ring
      rw [h2, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    calc
      ∫ θ, ‖F k θ‖ ∂μ ≤ ∫ _θ, ‖besselJSeries k u‖ * Real.exp |v.im| ∂μ := by
        refine integral_mono (hF_int k).norm (integrable_const _) (hbound k)
      _ = (2 * Real.pi) * (‖besselJSeries k u‖ * Real.exp |v.im|) := by
        rw [integral_const, smul_eq_mul, hmeas]
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpoint : ∀ θ : ℝ, ∑' k : ℤ, F k θ =
      Complex.exp (Complex.I * ((u + v) * Real.sin θ - (n : ℂ) * θ)) := by
    intro θ
    have hJA := (hasSum_besselJSeries_jacobiAnger u θ).mul_right
      (Complex.exp (Complex.I * (v * Real.sin θ - (n : ℂ) * θ)))
    have heq : (fun k : ℤ ↦ besselJSeries k u * Complex.exp (Complex.I * k * θ) *
        Complex.exp (Complex.I * (v * Real.sin θ - (n : ℂ) * θ))) = fun k ↦ F k θ := by
      funext k
      dsimp only [F]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [heq] at hJA
    rw [hJA.tsum_eq, ← Complex.exp_add]
    congr 1
    ring
  have hterm_int : ∀ k : ℤ,
      (2 * (Real.pi : ℂ))⁻¹ * ∫ θ, F k θ ∂μ =
        besselJSeries k u * besselJSeries (n - k) v := by
    intro k
    have hint : ∫ θ, F k θ ∂μ =
        besselJSeries k u *
          ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * (v * Real.sin θ - ((n - k : ℤ) : ℂ) * θ)) := by
      rw [intervalIntegral.integral_of_le hpi]
      exact integral_const_mul (besselJSeries k u) _
    have hbj : besselJSeries (n - k) v = (2 * (Real.pi : ℂ))⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (v * Real.sin θ - ((n - k : ℤ) : ℂ) * θ)) := by
      rw [← Int.cast_sub, besselJSeries_int_eq_integral (n - k) v]
    rw [hint, hbj]
    ring
  have htotal : (2 * (Real.pi : ℂ))⁻¹ * ∫ θ, (∑' k : ℤ, F k θ) ∂μ =
      besselJSeries n (u + v) := by
    have hcongr : ∫ θ, (∑' k : ℤ, F k θ) ∂μ =
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * ((u + v) * Real.sin θ - (n : ℂ) * θ)) := by
      rw [intervalIntegral.integral_of_le hpi]
      exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    rw [hcongr, besselJSeries_int_eq_integral n (u + v)]
  have hscaled := hsum_int.mul_left ((2 * (Real.pi : ℂ))⁻¹)
  simpa only [hterm_int, htotal] using hscaled

private lemma besselJ_neg_int_sq (k : ℤ) (x : ℝ) :
    Real.besselJ ((-k : ℤ) : ℝ) x ^ 2 = Real.besselJ (k : ℝ) x ^ 2 := by
  rw [realBesselJ_neg_int k x, mul_pow]
  have heven : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [sq, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
    norm_num
  rw [heven, one_mul]

private lemma hasSum_realBesselJ_sq (x : ℝ) :
    HasSum (fun k : ℤ ↦ Real.besselJ (k : ℝ) x ^ 2) 1 := by
  have h0 := hasSum_besselJSeries_neumann_addition 0 (x : ℂ) (-(x : ℂ))
  rw [add_neg_cancel] at h0
  have h00 : besselJSeries (0 : ℤ) 0 = 1 := by simpa using besselJSeries_zero_zero
  rw [h00] at h0
  have hre := Complex.hasSum_re h0
  rw [Complex.one_re] at hre
  refine hre.congr_fun fun k ↦ ?_
  have h1 : besselJSeries ((0 : ℤ) - k) (-(x : ℂ)) = besselJSeries k (x : ℂ) := by
    rw [Int.cast_zero, zero_sub, ← Int.cast_neg, besselJSeries_neg_int k,
      besselJSeries_int_neg k, ← mul_assoc, ← mul_zpow]
    have hm1 : (-1 : ℂ) * (-1 : ℂ) = 1 := by norm_num
    rw [hm1, one_zpow, one_mul]
  rw [h1, besselJSeries_eq_besselJ, ← ofReal_besselJ_intCast k x, ← Complex.ofReal_mul,
    Complex.ofReal_re, sq]

/-- Half-sum Parseval identity for real integer-order cylindrical Bessel functions:
$\sum_{n = 0}^\infty 2 J_{n + 1}(x)^2 = 1 - J_0(x)^2$. -/
theorem hasSum_two_mul_besselJ_succ_sq (x : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * Real.besselJ ((n + 1 : ℕ) : ℝ) x ^ 2)
      (1 - Real.besselJ 0 x ^ 2) := by
  let f : ℤ → ℝ := fun k ↦ Real.besselJ (k : ℝ) x ^ 2
  have hsq : HasSum f 1 := hasSum_realBesselJ_sq x
  have hnat_summ : Summable (fun n : ℕ ↦ f n) :=
    hsq.summable.comp_injective Int.ofNat_injective
  have hpos_summ : Summable (fun n : ℕ ↦ f ((n : ℤ) + 1)) := by
    have h := (summable_nat_add_iff 1).mpr hnat_summ
    refine h.congr fun n ↦ ?_
    dsimp only [f]
    push_cast
    rfl
  have hneg_eq : ∀ n : ℕ, f (-((n : ℤ) + 1)) = f ((n : ℤ) + 1) :=
    fun n ↦ besselJ_neg_int_sq ((n : ℤ) + 1) x
  have hneg_summ : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) :=
    hpos_summ.congr fun n ↦ (hneg_eq n).symm
  have hsplit := tsum_of_add_one_of_neg_add_one hpos_summ hneg_summ
  have h1 : (∑' k : ℤ, f k) = 1 := hsq.tsum_eq
  rw [hsplit, tsum_congr hneg_eq] at h1
  have hf_eq : (fun n : ℕ ↦ f ((n : ℤ) + 1)) =
      (fun n : ℕ ↦ Real.besselJ ((n + 1 : ℕ) : ℝ) x ^ 2) := by
    funext n
    dsimp only [f]
    push_cast
    rfl
  have hf0 : f 0 = Real.besselJ 0 x ^ 2 := by
    dsimp only [f]
    simp
  rw [hf_eq, hf0] at h1
  have hsucc_summ : Summable (fun n : ℕ ↦ Real.besselJ ((n + 1 : ℕ) : ℝ) x ^ 2) := by
    rwa [hf_eq] at hpos_summ
  have hval : 2 * ∑' n : ℕ, Real.besselJ ((n + 1 : ℕ) : ℝ) x ^ 2 =
      1 - Real.besselJ 0 x ^ 2 := by
    linarith
  rw [← hval]
  exact hsucc_summ.hasSum.mul_left 2

/-- Parseval identity for real integer-order cylindrical Bessel functions:
$J_0(x)^2 + 2 \sum_{n = 1}^\infty J_n(x)^2 = 1$. -/
theorem besselJ_real_parseval_sum (x : ℝ) :
    Real.besselJ 0 x ^ 2 + 2 * ∑' n : ℕ, Real.besselJ ((n + 1 : ℕ) : ℝ) x ^ 2 = 1 := by
  have h := (hasSum_two_mul_besselJ_succ_sq x).tsum_eq
  rw [tsum_mul_left] at h
  linarith

/-- Combined integer-order generating function, Jacobi–Anger expansion, Bessel cosine integral,
Neumann addition theorem, and real Parseval identity. -/
theorem besselJ_integer_jacobiAnger_besselIntegral (z u v : ℂ) {t : ℂ} (ht : t ≠ 0)
    (θ x : ℝ) (n : ℤ) :
    HasSum (fun k : ℤ ↦ besselJSeries k z * t ^ k) (Complex.exp (z / 2 * (t - t⁻¹))) ∧
    HasSum (fun k : ℤ ↦ besselJSeries k z * Complex.exp (Complex.I * k * θ))
      (Complex.exp (Complex.I * z * Real.sin θ)) ∧
    Real.besselJ n x =
      Real.pi⁻¹ * ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * φ - x * Real.sin φ) ∧
    HasSum (fun k : ℤ ↦ besselJSeries k u * besselJSeries (n - k) v)
      (besselJSeries n (u + v)) ∧
    Real.besselJ 0 x ^ 2 + 2 * ∑' m : ℕ, Real.besselJ ((m + 1 : ℕ) : ℝ) x ^ 2 = 1 :=
  ⟨hasSum_besselJSeries_laurent z ht,
   hasSum_besselJSeries_jacobiAnger z θ,
   besselJ_int_eq_pi_inv_integral_cos n x,
   hasSum_besselJSeries_neumann_addition n u v,
   besselJ_real_parseval_sum x⟩

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness at the origin: $J_0(0) = 1$ and $J_1(0) = 0$. -/
theorem besselJSeries_zero_zero_witness :
    besselJSeries 0 0 = 1 ∧ besselJSeries 1 0 = 0 := by
  constructor
  · exact besselJSeries_zero_zero
  · rw [besselJSeries_zero]
    simp

/-- Non-vacuity witness for modified Bessel positivity on the real axis:
$0 < \mathrm{Re}\, I_0(1)$ and $1 \le \mathrm{Re}\, I_0(1)$. -/
theorem modifiedBesselISeries_zero_pos_witness :
    0 < (modifiedBesselISeries 0 (1 : ℂ)).re ∧ 1 ≤ (modifiedBesselISeries 0 (1 : ℂ)).re := by
  have hre : (modifiedBesselISeries 0 (1 : ℂ)).re = Real.besselI 0 1 := by
    simpa using modifiedBesselISeries_ofReal_re 0 1
  rw [hre]
  exact ⟨Real.besselI_zero_left_pos 1, Real.one_le_besselI_zero_left 1⟩

/-- Concrete parity and reflection witness for $J_1$ and $J_{-1}$. -/
theorem besselJSeries_parity_one_witness (z : ℂ) :
    besselJSeries (-1 : ℤ) z = -besselJSeries 1 z ∧
    besselJSeries (1 : ℤ) (-z) = -besselJSeries 1 z := by
  constructor
  · simpa using besselJSeries_neg_int 1 z
  · simpa using besselJSeries_int_neg 1 z

/-- Concrete non-vacuity witness that the slit-plane hypothesis of
`besselJ_threeTerm_and_derivLadder` is inhabited at $z = 1$. -/
theorem besselJSeries_threeTerm_witness (ν : ℂ) :
    besselJSeries (ν - 1) 1 + besselJSeries (ν + 1) 1 = 2 * ν * besselJSeries ν 1 := by
  have h := (besselJ_threeTerm_and_derivLadder ν (z := 1)
    (Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)))).2.2.1
  simpa using h

end Analysis.CylindricalBesselLommel

end
