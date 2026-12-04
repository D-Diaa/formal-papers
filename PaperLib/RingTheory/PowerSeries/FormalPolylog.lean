/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.Operator
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Formal Integer-Weight Polylogarithms and the Euler Derivative

Given a commutative `ℚ`-algebra `A` and an integer weight `s : ℤ`, this module defines the formal
integer-weight polylogarithm `PowerSeries.formalPolylog A s = ∑_{n ≥ 1} n^(-s) X^n ∈ A⟦X⟧`,
establishes the Euler logarithmic derivative recursion `θ(Li_s(X)) = Li_{s - 1}(X)` (and
`θ^k(Li_s(X)) = Li_{s - k}(X)`), proves the closed forms `Li_1(X) = -log(1 - X)`,
`(1 - X) d/dX Li_1(X) = 1`, `(1 - X) Li_0(X) = X`, and `(1 - X)^2 Li_{-1}(X) = X`, and links
`formalPolylog ℂ s` on the open unit disk `‖w‖ < 1` to both `Complex.polylog s w` and
`TauCeti.Polylog.polylog`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PowerSeries.formalPolylog`: formal integer-weight polylogarithm
  `∑_{n ≥ 1} n^(-s) X^n ∈ A⟦X⟧`.

## Main results

* `PowerSeries.coeff_formalPolylog`, `PowerSeries.constantCoeff_formalPolylog`,
  `PowerSeries.map_formalPolylog`: coefficient formulas and base change along `ℚ`-algebra
  homomorphisms.
* `PowerSeries.eulerTheta_formalPolylog`, `PowerSeries.pow_eulerTheta_formalPolylog`,
  `PowerSeries.pow_two_eulerTheta_formalPolylog_three`,
  `PowerSeries.pow_eulerTheta_formalPolylog_one`: Euler derivative recursion
  `θ(Li_s(X)) = Li_{s - 1}(X)` and iterated weight shifts.
* `PowerSeries.formalPolylog_one_eq_neg_rescale_log`,
  `PowerSeries.formalPolylog_one_eq_neg_subst_log`,
  `PowerSeries.derivative_formalPolylog_one`,
  `PowerSeries.one_sub_X_mul_derivative_formalPolylog_one`,
  `PowerSeries.formalPolylog_zero_eq_X_mul_mk_one`,
  `PowerSeries.one_sub_X_mul_formalPolylog_zero`,
  `PowerSeries.one_sub_X_sq_mul_formalPolylog_neg_one`: logarithmic and rational closed-form
  identities.
* `PowerSeries.hasSum_coeff_formalPolylog_mul_pow`,
  `PowerSeries.tsum_coeff_formalPolylog_mul_pow`,
  `Complex.polylog_neg_nat_eq_tauCeti`,
  `PowerSeries.tsum_coeff_formalPolylog_mul_pow_neg_nat`: open unit-disk convergence to
  `Complex.polylog` and agreement with `TauCeti.Polylog.polylog` at nonpositive weights.
* `PowerSeries.formalPolylog_one_ne_zero`,
  `PowerSeries.formalPolylog_three_ne_formalPolylog_one`,
  `PowerSeries.tsum_coeff_formalPolylog_neg_one_half`: nontriviality, separation, and analytic
  evaluation benchmarks.

## References

* L. Lewin, *Polylogarithms and Associated Functions*, North-Holland Publishing Co., New York,
  1981.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
* M. Kaneko, *Poly-Bernoulli numbers*, J. Théor. Nombres Bordeaux **9** (1997), no. 1, 221–228,
  `doi:10.5802/jtnb.197`.

## Tags

formal power series, polylogarithm, Euler derivative, logarithmic series
-/

public section

open scoped PowerSeries

namespace PowerSeries

section FormalPolylog

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The formal polylogarithm of integer weight `s : ℤ` over a commutative `ℚ`-algebra `A`,
`Li_s(X) = ∑_{n ≥ 1} n^(-s) X^n ∈ A⟦X⟧`. -/
def formalPolylog (s : ℤ) : A⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else algebraMap ℚ A ((n : ℚ) ^ (-s))

variable {A}

/-- Definitional expansion of `PowerSeries.formalPolylog`. -/
theorem formalPolylog_def (s : ℤ) :
    formalPolylog A s = mk fun n ↦ if n = 0 then 0 else algebraMap ℚ A ((n : ℚ) ^ (-s)) := by
  rfl

/-- Coefficient formula for `PowerSeries.formalPolylog`: `0` at degree `0` and `(n : ℚ) ^ (-s)`
in `A` for `n ≠ 0`. -/
@[simp, grind =]
theorem coeff_formalPolylog (s : ℤ) (n : ℕ) :
    coeff n (formalPolylog A s) = if n = 0 then 0 else algebraMap ℚ A ((n : ℚ) ^ (-s)) :=
  coeff_mk _ _

/-- The constant coefficient of `formalPolylog A s` vanishes. -/
@[simp, grind =]
theorem constantCoeff_formalPolylog (s : ℤ) :
    constantCoeff (formalPolylog A s) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- The degree-`0` coefficient of `formalPolylog A s` vanishes. -/
@[grind =]
theorem coeff_zero_formalPolylog (s : ℤ) :
    coeff 0 (formalPolylog A s) = 0 := by
  simp

/-- The degree-`1` coefficient of `formalPolylog A s` equals `1`. -/
@[grind =]
theorem coeff_one_formalPolylog (s : ℤ) :
    coeff 1 (formalPolylog A s) = 1 := by
  simp

/-- Base change of formal polylogarithms along a ring homomorphism between `ℚ`-algebras. -/
@[simp]
theorem map_formalPolylog {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →+* B) (s : ℤ) :
    map f (formalPolylog A s) = formalPolylog B s := by
  ext n
  simp only [coeff_map, coeff_formalPolylog]
  split_ifs <;> simp [RingHom.map_rat_algebraMap]

/-- **Euler derivative recursion**: applying `PowerSeries.eulerTheta A` lowers the integer weight
of `formalPolylog A s` by `1`. -/
@[simp, grind =]
theorem eulerTheta_formalPolylog (s : ℤ) :
    eulerTheta A (formalPolylog A s) = formalPolylog A (s - 1) := by
  ext n
  rw [coeff_eulerTheta, coeff_formalPolylog, coeff_formalPolylog]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_rat : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [ite_eq_right hn, ite_eq_right hn, nsmul_eq_mul, ← map_natCast (algebraMap ℚ A),
      ← map_mul]
    congr 1
    rw [neg_sub, sub_eq_add_neg, zpow_add₀ hn_rat, zpow_one]

/-- Iterated Euler derivative recursion: `θ^k(Li_s(X)) = Li_{s - k}(X)` for all `s : ℤ` and
`k : ℕ`. -/
@[simp, grind =]
theorem pow_eulerTheta_formalPolylog (k : ℕ) (s : ℤ) :
    (eulerTheta A ^ k) (formalPolylog A s) = formalPolylog A (s - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, eulerTheta_formalPolylog]
    congr 1
    push_cast
    ring

/-- Twice applying the Euler derivative to `Li_3(X)` yields `Li_1(X)`. -/
theorem pow_two_eulerTheta_formalPolylog_three :
    (eulerTheta A ^ 2) (formalPolylog A 3) = formalPolylog A 1 := by
  rw [pow_eulerTheta_formalPolylog]
  norm_num

/-- Applying `θ^(2g - 2)` to `Li_1(X)` yields `Li_{3 - 2g}(X)` for `g ≥ 1`. -/
theorem pow_eulerTheta_formalPolylog_one {g : ℕ} (hg : 1 ≤ g) :
    (eulerTheta A ^ (2 * g - 2)) (formalPolylog A 1) = formalPolylog A (3 - 2 * (g : ℤ)) := by
  rw [pow_eulerTheta_formalPolylog]
  congr 1
  omega

/-- Closed form for weight `1` via `PowerSeries.rescale (-1)`: `Li_1(X) = -log(1 - X)`. -/
theorem formalPolylog_one_eq_neg_rescale_log :
    formalPolylog A 1 = -rescale (-1 : A) (log A) := by
  ext n
  rw [map_neg, coeff_rescale, coeff_formalPolylog, coeff_log]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, ite_eq_right hn, show (-1 : A) ^ n = algebraMap ℚ A ((-1 : ℚ) ^ n)
      by simp, zpow_neg, zpow_one, ← map_mul, ← map_neg]
    congr 1
    have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    calc
      (n : ℚ)⁻¹ = -((-1 : ℚ) * (n : ℚ)⁻¹) := by ring
      _ = -(((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + 1)) * (n : ℚ)⁻¹) := by rw [hsign]
      _ = -((-1 : ℚ) ^ n * ((-1 : ℚ) ^ (n + 1) / n)) := by ring

/-- Closed form for weight `1` as `-log(1 - X)`, realized via substitution of `-X` into
`PowerSeries.log A`. -/
theorem formalPolylog_one_eq_neg_subst_log :
    formalPolylog A 1 = -((log A).subst (-X)) := by
  simpa [rescale_eq_subst] using formalPolylog_one_eq_neg_rescale_log (A := A)

/-- The formal derivative of `Li_1(X)` is the geometric series `∑_{n ≥ 0} X^n`. -/
theorem derivative_formalPolylog_one :
    d⁄dX (formalPolylog A 1) = mk 1 := by
  ext n
  rw [coeff_derivative, coeff_formalPolylog, coeff_mk, ite_eq_right (Nat.succ_ne_zero n),
    Pi.one_apply, zpow_neg, zpow_one, Nat.cast_succ,
    show ((n : A) + 1) = algebraMap ℚ A ((n : ℚ) + 1) by simp, ← map_mul,
    inv_mul_cancel₀ (by positivity : ((n : ℚ) + 1) ≠ 0), map_one]

/-- Product identity `(1 - X) d/dX Li_1(X) = 1` in `A⟦X⟧`. -/
theorem one_sub_X_mul_derivative_formalPolylog_one :
    (1 - X) * d⁄dX (formalPolylog A 1) = 1 := by
  rw [derivative_formalPolylog_one, mul_comm, mk_one_mul_one_sub_eq_one]

/-- Closed form `Li_0(X) = X · (1 + X + X^2 + ⋯)` in `A⟦X⟧`. -/
theorem formalPolylog_zero_eq_X_mul_mk_one :
    formalPolylog A 0 = X * mk 1 := by
  rw [show (0 : ℤ) = 1 - 1 by norm_num, ← eulerTheta_formalPolylog, eulerTheta_def,
    derivative_formalPolylog_one]

/-- Rational closed form `(1 - X) Li_0(X) = X` in `A⟦X⟧`. -/
theorem one_sub_X_mul_formalPolylog_zero :
    (1 - X) * formalPolylog A 0 = X := by
  rw [formalPolylog_zero_eq_X_mul_mk_one, mul_left_comm, mul_comm (1 - X) (mk 1 : A⟦X⟧),
    mk_one_mul_one_sub_eq_one, mul_one]

/-- Rational closed form `(1 - X)^2 Li_{-1}(X) = X` in `A⟦X⟧`. -/
theorem one_sub_X_sq_mul_formalPolylog_neg_one :
    (1 - X) ^ 2 * formalPolylog A (-1) = X := by
  have hθ : eulerTheta A ((1 - X) * formalPolylog A 0) = eulerTheta A X :=
    congrArg (eulerTheta A) (one_sub_X_mul_formalPolylog_zero (A := A))
  rw [eulerTheta_mul, map_sub, eulerTheta_one, eulerTheta_X, zero_sub,
    eulerTheta_formalPolylog] at hθ
  norm_num at hθ
  linear_combination (1 - X) * hθ + X * one_sub_X_mul_formalPolylog_zero (A := A)

end FormalPolylog

end PowerSeries

namespace Complex

open scoped Topology

/-- For every nonpositive integer weight `-r` (`r : ℕ`) and every `w : ℂ` with `‖w‖ < 1`,
`Complex.polylog (-(r : ℤ)) w` agrees with `TauCeti.Polylog.polylog (-(r : ℤ)) w`. -/
theorem polylog_neg_nat_eq_tauCeti (r : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.polylog ((-(r : ℤ) : ℤ) : ℂ) w = TauCeti.Polylog.polylog (-(r : ℤ)) w := by
  induction r generalizing w with
  | zero => simpa using Complex.polylog_zero_weight_eq_tauCeti hw
  | succ r ih =>
    have hball : w ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hev : (fun z ↦ Complex.polylog ((-(r : ℤ) : ℤ) : ℂ) z) =ᶠ[𝓝 w]
        TauCeti.Polylog.polylog (-(r : ℤ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with z hz
      exact ih (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hstep : ((-(r : ℤ) : ℤ) : ℂ) - 1 = ((-((r + 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
      push_cast
      ring
    rw [← hstep, ← Complex.mul_deriv_polylog ((-(r : ℤ) : ℤ) : ℂ) hw, hev.deriv_eq,
      TauCeti.Polylog.polylog_neg_nat_succ]

end Complex

namespace PowerSeries

section ComplexUnitDisk

/-- On the open unit disk `‖w‖ < 1`, the power series `∑_{n ≥ 0} [X^n](Li_s(X)) w^n` sums to
`Complex.polylog s w` for every integer weight `s : ℤ`. -/
theorem hasSum_coeff_formalPolylog_mul_pow (s : ℤ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ coeff n (formalPolylog ℂ s) * w ^ n) (Complex.polylog s w) := by
  have hsucc := Complex.hasSum_polylog (s : ℂ) hw
  have hcong : (fun n : ℕ ↦ coeff (n + 1) (formalPolylog ℂ s) * w ^ (n + 1)) =
      fun n : ℕ ↦ w ^ (n + 1) / ((n + 1 : ℂ) ^ (s : ℂ)) := by
    ext n
    rw [coeff_formalPolylog, ite_eq_right (Nat.succ_ne_zero n)]
    have hcast : (algebraMap ℚ ℂ) (((n + 1 : ℕ) : ℚ) ^ (-s)) =
        (((n + 1 : ℕ) : ℂ) ^ (-s)) := by
      simp
    rw [hcast, ← Complex.cpow_intCast, Int.cast_neg, Complex.cpow_neg, mul_comm,
      ← div_eq_mul_inv]
    push_cast
    rfl
  have hshift : HasSum (fun n : ℕ ↦ coeff (n + 1) (formalPolylog ℂ s) * w ^ (n + 1))
      (Complex.polylog s w) := hcong ▸ hsucc
  have h0 : coeff 0 (formalPolylog ℂ s) * w ^ 0 = 0 := by simp
  simpa [h0] using (hasSum_nat_add_iff' 1).mp (by simpa [add_zero] using hshift)

/-- On the open unit disk `‖w‖ < 1`, the `tsum` of `formalPolylog ℂ s` evaluated at `w` equals
`Complex.polylog s w`. -/
theorem tsum_coeff_formalPolylog_mul_pow (s : ℤ) {w : ℂ} (hw : ‖w‖ < 1) :
    ∑' n : ℕ, coeff n (formalPolylog ℂ s) * w ^ n = Complex.polylog s w :=
  (hasSum_coeff_formalPolylog_mul_pow s hw).tsum_eq

/-- On the open unit disk `‖w‖ < 1`, evaluating `formalPolylog ℂ (-r)` (`r : ℕ`) recovers the
principal integer-weight polylogarithm `TauCeti.Polylog.polylog (-r) w`. -/
theorem tsum_coeff_formalPolylog_mul_pow_neg_nat (r : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    ∑' n : ℕ, coeff n (formalPolylog ℂ (-(r : ℤ))) * w ^ n =
      TauCeti.Polylog.polylog (-(r : ℤ)) w :=
  (tsum_coeff_formalPolylog_mul_pow (-(r : ℤ)) hw).trans
    (Complex.polylog_neg_nat_eq_tauCeti r hw)

end ComplexUnitDisk

section Witnesses

/-- Non-vacuity witness: over any nontrivial `ℚ`-algebra `A`, `Li_1(X) ≠ 0`. -/
theorem formalPolylog_one_ne_zero (A : Type*) [CommRing A] [Algebra ℚ A] [Nontrivial A] :
    formalPolylog A 1 ≠ 0 := fun h ↦ by
  have h1 := congrArg (coeff 1) h
  simp at h1

/-- Separation witness: over any nontrivial `ℚ`-algebra `A`, `Li_3(X) ≠ Li_1(X)` (distinguished at
degree `2`). -/
theorem formalPolylog_three_ne_formalPolylog_one (A : Type*) [CommRing A] [Algebra ℚ A]
    [Nontrivial A] :
    formalPolylog A 3 ≠ formalPolylog A 1 := fun h ↦ by
  have h2 := congrArg (coeff 2) h
  simp only [coeff_formalPolylog, OfNat.ofNat_ne_zero, ↓reduceIte] at h2
  have hq0 : (2 : ℚ) ^ (-3 : ℤ) = (2 : ℚ) ^ (-1 : ℤ) :=
    (algebraMap ℚ A).injective (by simpa using h2)
  norm_num at hq0

/-- Analytic benchmark witness: evaluating `formalPolylog ℂ (-1)` at `w = 1 / 2` yields `2`. -/
theorem tsum_coeff_formalPolylog_neg_one_half :
    ∑' n : ℕ, coeff n (formalPolylog ℂ (-1)) * (1 / 2 : ℂ) ^ n = 2 := by
  rw [tsum_coeff_formalPolylog_mul_pow (-1) (by norm_num)]
  simpa using Complex.polylog_neg_one_half

end Witnesses

end PowerSeries
