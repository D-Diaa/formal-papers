/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelFunction
public import Mathlib.NumberTheory.ModularForms.SlashActions

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Kronecker-Eisenstein Series and Transformation Laws

This module defines the weight-0 and weight-2 Kronecker-Eisenstein series `kroneckerEisenstein0`
and `kroneckerEisenstein2`, their smoothed variants `smoothedKroneckerEisenstein0` and
`smoothedKroneckerEisenstein2`, and their symmetric outer-index partial sums at `s = 0`; it
establishes absolute convergence for `0 < s.re`, exact `ℤ²`-periodicity, parity/vanishing, and
`SL(2, ℤ)` / congruence subgroup transformation laws.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein0`,
  `PaperLib.NumberTheory.ModularForms.smoothedKroneckerEisenstein0`: weight-0 Kronecker-Eisenstein
  series and its auxiliary-integer smoothed combination.
* `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein2`,
  `PaperLib.NumberTheory.ModularForms.smoothedKroneckerEisenstein2`: weight-2 Kronecker-Eisenstein
  series and its smoothed combination.
* `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein0Partial`,
  `PaperLib.NumberTheory.ModularForms.smoothedKroneckerEisenstein0Partial`,
  `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein2Partial`,
  `PaperLib.NumberTheory.ModularForms.smoothedKroneckerEisenstein2Partial`: symmetric outer-index
  partial sums at `s = 0`.

## Main results

* `PaperLib.NumberTheory.ModularForms.summable_kroneckerEisenstein0`,
  `PaperLib.NumberTheory.ModularForms.summable_kroneckerEisenstein2`: absolute summability for
  `0 < s.re`.
* `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein0_add_intCast`,
  `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein2_add_intCast`,
  `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein0Partial_add_intCast`,
  `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein2Partial_add_intCast`: exact
  `ℤ²`-periodicity.
* `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein0_smul`,
  `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein2_slash_SL`: `SL(2, ℤ)` transformation
  laws together with `Gamma`, `GammaUpper1`, `Gamma1`, and `GammaMN` invariance corollaries.

## References

* [A. Weil, *Elliptic Functions according to Eisenstein and Kronecker*][weil1976] (1976),
  Ergeb. Math. Grenzgeb. 88, Springer-Verlag.
* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [D. S. Kubert and S. Lang, *Modular Units*][kubert-lang1981] (1981), Grundlehren math. Wiss.
  244, Springer-Verlag.
-/

public section

noncomputable section

open Complex Filter Matrix
open UpperHalfPlane hiding I
open _root_.CongruenceSubgroup hiding Gamma
open scoped ComplexConjugate MatrixGroups ModularForm Real

namespace PaperLib.NumberTheory.ModularForms

/-! ### Weight-0 and Weight-2 Kronecker-Eisenstein Series -/

/-- The weight-0 Kronecker-Eisenstein series `E^*_0(r; τ, s)` attached to `r : Fin 2 → ℝ`,
`τ : ℍ`, and `s : ℂ`, normalized by `(Im τ)^{1+s} / (2π)`. -/
def kroneckerEisenstein0 (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ) : ℂ :=
  ((τ.im : ℂ) ^ (1 + s) / (2 * π)) *
    ∑' v : Fin 2 → ℤ, if v = 0 then 0 else
      cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) /
        ((‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ (2 * (1 + s))

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein0`. -/
theorem kroneckerEisenstein0_def (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ) :
    kroneckerEisenstein0 r τ s =
      ((τ.im : ℂ) ^ (1 + s) / (2 * π)) *
        ∑' v : Fin 2 → ℤ, if v = 0 then 0 else
          cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) /
            ((‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ (2 * (1 + s)) := by
  rw [kroneckerEisenstein0]

/-- The smoothed weight-0 Kronecker-Eisenstein series
`{}_c E^*_0(r; τ, s) := c² E^*_0(r; τ, s) - E^*_0(c r; τ, s)`. -/
def smoothedKroneckerEisenstein0 (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ) : ℂ :=
  (c.natAbs ^ 2 : ℂ) * kroneckerEisenstein0 r τ s - kroneckerEisenstein0 (c • r) τ s

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.smoothedKroneckerEisenstein0`. -/
theorem smoothedKroneckerEisenstein0_def (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ) :
    smoothedKroneckerEisenstein0 c r τ s =
      (c.natAbs ^ 2 : ℂ) * kroneckerEisenstein0 r τ s - kroneckerEisenstein0 (c • r) τ s := by
  rw [smoothedKroneckerEisenstein0]

/-- The weight-2 Kronecker-Eisenstein series `E^*_2(r; τ, s)` attached to `r : Fin 2 → ℝ`,
`τ : ℍ`, and `s : ℂ`. -/
def kroneckerEisenstein2 (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ) : ℂ :=
  ∑' v : Fin 2 → ℤ, if v = 0 then 0 else
    ((τ.im : ℂ) ^ s) * cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) /
      (((v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)) ^ 2 *
        ((‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ (2 * s))

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein2`. -/
theorem kroneckerEisenstein2_def (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ) :
    kroneckerEisenstein2 r τ s =
      ∑' v : Fin 2 → ℤ, if v = 0 then 0 else
        ((τ.im : ℂ) ^ s) * cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) /
          (((v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)) ^ 2 *
            ((‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ (2 * s)) := by
  rw [kroneckerEisenstein2]

/-- The smoothed weight-2 Kronecker-Eisenstein series
`{}_c E^*_2(r; τ, s) := c² E^*_2(r; τ, s) - E^*_2(c r; τ, s)`. -/
def smoothedKroneckerEisenstein2 (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ) : ℂ :=
  (c.natAbs ^ 2 : ℂ) * kroneckerEisenstein2 r τ s - kroneckerEisenstein2 (c • r) τ s

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.smoothedKroneckerEisenstein2`. -/
theorem smoothedKroneckerEisenstein2_def (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ) :
    smoothedKroneckerEisenstein2 c r τ s =
      (c.natAbs ^ 2 : ℂ) * kroneckerEisenstein2 r τ s - kroneckerEisenstein2 (c • r) τ s := by
  rw [smoothedKroneckerEisenstein2]

/-! ### Absolute Summability for `0 < s.re` -/

private lemma lattice_linear_ne_zero (τ : ℍ) {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    (v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ) ≠ 0 := by
  have hcast : (fun i : Fin 2 ↦ (v i : ℝ)) ≠ 0 := by
    intro h0
    apply hv
    ext i
    have hi : (v i : ℝ) = 0 := congrFun h0 i
    exact_mod_cast hi
  exact UpperHalfPlane.linear_ne_zero τ hcast

private lemma norm_exp_symplectic_pairing (v : Fin 2 → ℤ) (r : Fin 2 → ℝ) :
    ‖cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0))‖ = 1 := by
  have hreal : 2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0) =
      (((2 * π * ((v 0 : ℝ) * r 1 - (v 1 : ℝ) * r 0)) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hreal, Complex.norm_exp_ofReal_mul_I]

private lemma inv_rpow_norm_lattice_isBigO (τ : ℍ) {a : ℝ} (ha : 0 ≤ a) :
    (fun v : Fin 2 → ℤ ↦ if v = 0 then (0 : ℝ) else
      (‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ ^ a)⁻¹) =O[cofinite]
      fun v : Fin 2 → ℤ ↦ (‖v‖ ^ a)⁻¹ := by
  refine Asymptotics.IsBigO.of_bound (EisensteinSeries.r τ ^ (-a))
    (Filter.Eventually.of_forall fun v ↦ ?_)
  by_cases hv : v = 0
  · simp only [hv, ↓reduceIte, norm_zero, norm_inv,
      Real.norm_of_nonneg (Real.rpow_nonneg le_rfl _)]
    exact mul_nonneg (Real.rpow_nonneg (EisensteinSeries.r_pos τ).le _)
      (inv_nonneg.mpr (Real.rpow_nonneg le_rfl _))
  · simp only [hv, ↓reduceIte]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hrpos : 0 < EisensteinSeries.r τ := EisensteinSeries.r_pos τ
    have hle : EisensteinSeries.r τ * ‖v‖ ≤ ‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ :=
      EisensteinSeries.r_mul_max_le τ hv
    have hrpow : (EisensteinSeries.r τ * ‖v‖) ^ a ≤ ‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ ^ a :=
      Real.rpow_le_rpow (by positivity) hle ha
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ ^ a)⁻¹
        ≤ ((EisensteinSeries.r τ * ‖v‖) ^ a)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hrpos hvn) a) hrpow
      _ = (EisensteinSeries.r τ ^ a * ‖v‖ ^ a)⁻¹ := by
          rw [Real.mul_rpow hrpos.le hvn.le]
      _ = EisensteinSeries.r τ ^ (-a) * (‖v‖ ^ a)⁻¹ := by
          rw [Real.rpow_neg hrpos.le, mul_inv]

/-- Absolute summability of the weight-0 Kronecker-Eisenstein summands for `0 < s.re`. -/
theorem summable_kroneckerEisenstein0 (r : Fin 2 → ℝ) (τ : ℍ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun v : Fin 2 → ℤ ↦ if v = 0 then 0 else
      cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) /
        ((‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ (2 * (1 + s)) := by
  have ha : 2 < 2 + 2 * s.re := by linarith
  have hO : (fun v : Fin 2 → ℤ ↦ if v = 0 then (0 : ℂ) else
      cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) /
        ((‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ (2 * (1 + s))) =O[cofinite]
      fun v : Fin 2 → ℤ ↦ (‖v‖ ^ (2 + 2 * s.re))⁻¹ := by
    refine Asymptotics.IsBigO.of_norm_left ?_
    refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun v ↦ ?_)).trans
      (inv_rpow_norm_lattice_isBigO τ (by positivity : 0 ≤ 2 + 2 * s.re))
    by_cases hv : v = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte, norm_norm, norm_div, norm_exp_symplectic_pairing, norm_one]
      have hxpos : 0 < ‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ :=
        norm_pos_iff.mpr (lattice_linear_ne_zero τ hv)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      have hre : (2 * (1 + s)).re = 2 + 2 * s.re := by simp; ring
      rw [hre, div_eq_mul_inv, one_mul, one_mul, Real.norm_of_nonneg (by positivity)]
  exact EisensteinSeries.summable_of_isBigO_rpow_norm ha hO

/-- Norm summability of the weight-0 Kronecker-Eisenstein summands for `0 < s.re`. -/
theorem summable_norm_kroneckerEisenstein0 (r : Fin 2 → ℝ) (τ : ℍ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun v : Fin 2 → ℤ ↦ ‖if v = 0 then (0 : ℂ) else
      cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) /
        ((‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ (2 * (1 + s))‖ :=
  (summable_kroneckerEisenstein0 r τ hs).norm

/-- Absolute summability of the weight-2 Kronecker-Eisenstein summands for `0 < s.re`. -/
theorem summable_kroneckerEisenstein2 (r : Fin 2 → ℝ) (τ : ℍ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun v : Fin 2 → ℤ ↦ if v = 0 then 0 else
      ((τ.im : ℂ) ^ s) * cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) /
        (((v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)) ^ 2 *
          ((‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ (2 * s)) := by
  have ha : 2 < 2 + 2 * s.re := by linarith
  have hO : (fun v : Fin 2 → ℤ ↦ if v = 0 then (0 : ℂ) else
      ((τ.im : ℂ) ^ s) * cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) /
        (((v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)) ^ 2 *
          ((‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ (2 * s))) =O[cofinite]
      fun v : Fin 2 → ℤ ↦ (‖v‖ ^ (2 + 2 * s.re))⁻¹ := by
    refine Asymptotics.IsBigO.of_norm_left ?_
    refine (Asymptotics.IsBigO.of_bound ‖(τ.im : ℂ) ^ s‖
      (Filter.Eventually.of_forall fun v ↦ ?_)).trans
      (inv_rpow_norm_lattice_isBigO τ (by positivity : 0 ≤ 2 + 2 * s.re))
    by_cases hv : v = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte, norm_norm, norm_div, norm_mul, norm_pow,
        norm_exp_symplectic_pairing, mul_one]
      have hxpos : 0 < ‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ :=
        norm_pos_iff.mpr (lattice_linear_ne_zero τ hv)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      have hre : (2 * s).re = 2 * s.re := by simp
      rw [hre, ← Real.rpow_two ‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖,
        ← Real.rpow_add hxpos, div_eq_mul_inv, Real.norm_of_nonneg (by positivity)]
  exact EisensteinSeries.summable_of_isBigO_rpow_norm ha hO

/-- Norm summability of the weight-2 Kronecker-Eisenstein summands for `0 < s.re`. -/
theorem summable_norm_kroneckerEisenstein2 (r : Fin 2 → ℝ) (τ : ℍ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun v : Fin 2 → ℤ ↦ ‖if v = 0 then (0 : ℂ) else
      ((τ.im : ℂ) ^ s) * cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) /
        (((v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)) ^ 2 *
          ((‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ (2 * s))‖ :=
  (summable_kroneckerEisenstein2 r τ hs).norm

/-! ### `ℤ²`-Periodicity and `SL(2, ℤ)` / Congruence Transformation Laws -/

private lemma exp_symplectic_pairing_add_intCast (v t : Fin 2 → ℤ) (r : Fin 2 → ℝ) :
    cexp (2 * π * I * ((v 0 : ℂ) * ((r + fun i ↦ (t i : ℝ)) 1 : ℝ) -
      (v 1 : ℂ) * ((r + fun i ↦ (t i : ℝ)) 0 : ℝ))) =
      cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) := by
  have heq : 2 * π * I * ((v 0 : ℂ) * ((r + fun i ↦ (t i : ℝ)) 1 : ℝ) -
      (v 1 : ℂ) * ((r + fun i ↦ (t i : ℝ)) 0 : ℝ)) =
      2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0) +
        ((v 0 * t 1 - v 1 * t 0 : ℤ) : ℂ) * (2 * π * I) := by
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact `ℤ²`-periodicity of `kroneckerEisenstein0` for `0 < s.re`. -/
theorem kroneckerEisenstein0_add_intCast (r : Fin 2 → ℝ) (t : Fin 2 → ℤ) (τ : ℍ) (s : ℂ)
    (hs : 0 < s.re) :
    kroneckerEisenstein0 (r + fun i ↦ (t i : ℝ)) τ s = kroneckerEisenstein0 r τ s := by
  simp only [kroneckerEisenstein0_def]
  congr 1
  refine ((summable_kroneckerEisenstein0 r τ hs).hasSum.congr_fun fun v ↦ ?_).tsum_eq
  by_cases hv : v = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    congr 1
    exact exp_symplectic_pairing_add_intCast v t r

/-- Exact `ℤ²`-periodicity of `smoothedKroneckerEisenstein0` for `0 < s.re`. -/
theorem smoothedKroneckerEisenstein0_add_intCast (c : ℤ) (r : Fin 2 → ℝ) (t : Fin 2 → ℤ)
    (τ : ℍ) (s : ℂ) (hs : 0 < s.re) :
    smoothedKroneckerEisenstein0 c (r + fun i ↦ (t i : ℝ)) τ s =
      smoothedKroneckerEisenstein0 c r τ s := by
  have hcr : c • (r + fun i ↦ (t i : ℝ)) = c • r + fun i ↦ ((c * t i : ℤ) : ℝ) := by
    ext i
    simp [Pi.smul_apply, zsmul_eq_mul]
  rw [smoothedKroneckerEisenstein0_def, smoothedKroneckerEisenstein0_def,
    kroneckerEisenstein0_add_intCast _ _ _ _ hs, hcr,
    kroneckerEisenstein0_add_intCast _ _ _ _ hs]

/-- Exact `ℤ²`-periodicity of `kroneckerEisenstein2` for `0 < s.re`. -/
theorem kroneckerEisenstein2_add_intCast (r : Fin 2 → ℝ) (t : Fin 2 → ℤ) (τ : ℍ) (s : ℂ)
    (hs : 0 < s.re) :
    kroneckerEisenstein2 (r + fun i ↦ (t i : ℝ)) τ s = kroneckerEisenstein2 r τ s := by
  simp only [kroneckerEisenstein2_def]
  refine ((summable_kroneckerEisenstein2 r τ hs).hasSum.congr_fun fun v ↦ ?_).tsum_eq
  by_cases hv : v = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    congr 2
    exact exp_symplectic_pairing_add_intCast v t r

/-- Exact `ℤ²`-periodicity of `smoothedKroneckerEisenstein2` for `0 < s.re`. -/
theorem smoothedKroneckerEisenstein2_add_intCast (c : ℤ) (r : Fin 2 → ℝ) (t : Fin 2 → ℤ)
    (τ : ℍ) (s : ℂ) (hs : 0 < s.re) :
    smoothedKroneckerEisenstein2 c (r + fun i ↦ (t i : ℝ)) τ s =
      smoothedKroneckerEisenstein2 c r τ s := by
  have hcr : c • (r + fun i ↦ (t i : ℝ)) = c • r + fun i ↦ ((c * t i : ℤ) : ℝ) := by
    ext i
    simp [Pi.smul_apply, zsmul_eq_mul]
  rw [smoothedKroneckerEisenstein2_def, smoothedKroneckerEisenstein2_def,
    kroneckerEisenstein2_add_intCast _ _ _ _ hs, hcr,
    kroneckerEisenstein2_add_intCast _ _ _ _ hs]

/-- Evenness of `kroneckerEisenstein0` under `r ↦ -r` for `0 < s.re`. -/
@[simp] theorem kroneckerEisenstein0_neg (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ) (hs : 0 < s.re) :
    kroneckerEisenstein0 (-r) τ s = kroneckerEisenstein0 r τ s := by
  rw [kroneckerEisenstein0_def, kroneckerEisenstein0_def]
  congr 1
  rw [← ((Equiv.neg (Fin 2 → ℤ)).hasSum_iff.mpr
    (summable_kroneckerEisenstein0 (-r) τ hs).hasSum).tsum_eq]
  refine tsum_congr fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : (-v) ≠ 0 := neg_ne_zero.mpr hv
    simp only [Function.comp_apply, Equiv.neg_apply, hv, hvn, ↓reduceIte, Pi.neg_apply,
      Int.cast_neg, Complex.ofReal_neg]
    have hexp : (-(v 0 : ℂ) * -(r 1 : ℂ) - -(v 1 : ℂ) * -(r 0 : ℂ)) =
        (v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0 := by ring
    have hnorm : ‖-(v 0 : ℂ) * (τ : ℂ) + -(v 1 : ℂ)‖ = ‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ := by
      rw [show -(v 0 : ℂ) * (τ : ℂ) + -(v 1 : ℂ) = -((v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)) by ring,
        norm_neg]
    rw [hexp, hnorm]

/-- Vanishing of `smoothedKroneckerEisenstein0` at `c = 1` for `0 < s.re`. -/
@[simp] theorem smoothedKroneckerEisenstein0_one (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ)
    (_hs : 0 < s.re) :
    smoothedKroneckerEisenstein0 1 r τ s = 0 := by
  rw [smoothedKroneckerEisenstein0_def]
  simp

/-- Evenness of `smoothedKroneckerEisenstein0` in `c` for `0 < s.re`. -/
@[simp] theorem smoothedKroneckerEisenstein0_neg (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ)
    (hs : 0 < s.re) :
    smoothedKroneckerEisenstein0 (-c) r τ s = smoothedKroneckerEisenstein0 c r τ s := by
  have hcr : (-c) • r = -(c • r) := by ext i; simp [zsmul_eq_mul]
  rw [smoothedKroneckerEisenstein0_def, smoothedKroneckerEisenstein0_def, Int.natAbs_neg, hcr,
    kroneckerEisenstein0_neg _ _ _ hs]

/-- Evenness of `kroneckerEisenstein2` under `r ↦ -r` for `0 < s.re`. -/
@[simp] theorem kroneckerEisenstein2_neg (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ) (hs : 0 < s.re) :
    kroneckerEisenstein2 (-r) τ s = kroneckerEisenstein2 r τ s := by
  rw [kroneckerEisenstein2_def, kroneckerEisenstein2_def,
    ← ((Equiv.neg (Fin 2 → ℤ)).hasSum_iff.mpr
      (summable_kroneckerEisenstein2 (-r) τ hs).hasSum).tsum_eq]
  refine tsum_congr fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : (-v) ≠ 0 := neg_ne_zero.mpr hv
    simp only [Function.comp_apply, Equiv.neg_apply, hv, hvn, ↓reduceIte, Pi.neg_apply,
      Int.cast_neg, Complex.ofReal_neg]
    have hexp : (-(v 0 : ℂ) * -(r 1 : ℂ) - -(v 1 : ℂ) * -(r 0 : ℂ)) =
        (v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0 := by ring
    have hsq : (-(v 0 : ℂ) * (τ : ℂ) + -(v 1 : ℂ)) ^ 2 = ((v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)) ^ 2 := by
      ring
    have hnorm : ‖-(v 0 : ℂ) * (τ : ℂ) + -(v 1 : ℂ)‖ = ‖(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)‖ := by
      rw [show -(v 0 : ℂ) * (τ : ℂ) + -(v 1 : ℂ) = -((v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)) by ring,
        norm_neg]
    rw [hexp, hsq, hnorm]

/-- Vanishing of `smoothedKroneckerEisenstein2` at `c = 1` for `0 < s.re`. -/
@[simp] theorem smoothedKroneckerEisenstein2_one (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ)
    (_hs : 0 < s.re) :
    smoothedKroneckerEisenstein2 1 r τ s = 0 := by
  rw [smoothedKroneckerEisenstein2_def]
  simp

/-- Evenness of `smoothedKroneckerEisenstein2` in `c` for `0 < s.re`. -/
@[simp] theorem smoothedKroneckerEisenstein2_neg (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) (s : ℂ)
    (hs : 0 < s.re) :
    smoothedKroneckerEisenstein2 (-c) r τ s = smoothedKroneckerEisenstein2 c r τ s := by
  have hcr : (-c) • r = -(c • r) := by ext i; simp [zsmul_eq_mul]
  rw [smoothedKroneckerEisenstein2_def, smoothedKroneckerEisenstein2_def, Int.natAbs_neg, hcr,
    kroneckerEisenstein2_neg _ _ _ hs]

private def slVecMulEquiv (γ : SL(2, ℤ)) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)
  invFun w := w ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
  left_inv v := by
    have hmul : (γ : Matrix (Fin 2) (Fin 2) ℤ) *
        ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    change (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ*
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = v
    rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one]
  right_inv w := by
    have hmul : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    change (w ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ*
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = w
    rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one]

private lemma slVecMulEquiv_eq_zero_iff (γ : SL(2, ℤ)) (v : Fin 2 → ℤ) :
    slVecMulEquiv γ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h1 := congrArg (slVecMulEquiv γ).symm h
    rw [(slVecMulEquiv γ).symm_apply_apply] at h1
    simpa [slVecMulEquiv] using h1
  · rintro rfl
    simp [slVecMulEquiv]

private lemma slVecMul_symplectic_pairing (v : Fin 2 → ℤ) (r : Fin 2 → ℝ) (γ : SL(2, ℤ)) :
    ((slVecMulEquiv γ v) 0 : ℂ) *
        ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 1 : ℝ) -
      ((slVecMulEquiv γ v) 1 : ℂ) *
        ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 : ℝ) =
      (v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0 := by
  have hdet : ((γ 0 0 : ℤ) : ℂ) * (γ 1 1 : ℂ) - ((γ 0 1 : ℤ) : ℂ) * (γ 1 0 : ℂ) = 1 := by
    have h := congrArg (Int.cast (R := ℂ)) (Matrix.SpecialLinearGroup.det_coe γ)
    rw [Matrix.det_fin_two] at h
    simpa using h
  simp only [slVecMulEquiv, Equiv.coe_fn_mk, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply, Int.coe_castRingHom]
  push_cast
  linear_combination ((v 0 : ℂ) * (r 1 : ℂ) - (v 1 : ℂ) * (r 0 : ℂ)) * hdet

private lemma linear_sl_smul (v : Fin 2 → ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (v 0 : ℂ) * ((γ • τ : ℍ) : ℂ) + (v 1 : ℂ) =
      (((slVecMulEquiv γ v) 0 : ℂ) * (τ : ℂ) + ((slVecMulEquiv γ v) 1 : ℂ)) /
        UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) := by
  have hcoe := UpperHalfPlane.coe_specialLinearGroup_apply γ τ
  have hden_eq : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) =
      (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
    simp [ModularGroup.denom_apply]
  have hden0 : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
    rw [← hden_eq]
    exact UpperHalfPlane.denom_ne_zero _ τ
  rw [hcoe, hden_eq]
  simp only [algebraMap_int_eq, eq_intCast, slVecMulEquiv, Equiv.coe_fn_mk,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  rw [mul_div_assoc', div_add' _ _ _ hden0]
  congr 1
  ring

private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (w : ℂ) :
    ((a / b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w / (b : ℂ) ^ w := by
  have harg : (b : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hb.le]
    exact Real.pi_ne_zero.symm
  rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha (inv_nonneg.mpr hb.le),
    Complex.ofReal_inv, Complex.inv_cpow _ _ harg, div_eq_mul_inv]

private lemma im_smul_cpow (γ : SL(2, ℤ)) (τ : ℍ) (w : ℂ) :
    (((γ • τ).im : ℝ) : ℂ) ^ w =
      ((τ.im : ℂ) ^ w) /
        ((‖UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ)‖ : ℝ) : ℂ) ^ (2 * w) := by
  set D : ℂ := UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ)
  have hDnorm_pos : 0 < ‖D‖ := norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ τ)
  have him_smul : (γ • τ).im = τ.im / ‖D‖ ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  rw [him_smul, ofReal_div_cpow τ.im_pos.le (by positivity : 0 < ‖D‖ ^ 2) w]
  congr 1
  rw [Complex.ofReal_pow, TauCeti.ofReal_pow_cpow hDnorm_pos.le 2 w]
  simp [mul_comm]

private lemma norm_linear_sl_smul_cpow (v : Fin 2 → ℤ) (γ : SL(2, ℤ)) (τ : ℍ) (w : ℂ) :
    ((‖(v 0 : ℂ) * ((γ • τ : ℍ) : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ w =
      ((‖((slVecMulEquiv γ v) 0 : ℂ) * (τ : ℂ) + ((slVecMulEquiv γ v) 1 : ℂ)‖ : ℝ) : ℂ) ^ w /
        ((‖UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ)‖ : ℝ) : ℂ) ^ w := by
  set D : ℂ := UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ)
  have hDnorm_pos : 0 < ‖D‖ := norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ τ)
  have hnorm_v : ‖(v 0 : ℂ) * ((γ • τ : ℍ) : ℂ) + (v 1 : ℂ)‖ =
      ‖((slVecMulEquiv γ v) 0 : ℂ) * (τ : ℂ) + ((slVecMulEquiv γ v) 1 : ℂ)‖ / ‖D‖ := by
    rw [linear_sl_smul v γ τ, norm_div]
  rw [hnorm_v, ofReal_div_cpow (norm_nonneg _) hDnorm_pos w]

/-- `SL(2, ℤ)` equivariance of `kroneckerEisenstein0` for `0 < s.re`. -/
theorem kroneckerEisenstein0_smul (r : Fin 2 → ℝ) (γ : SL(2, ℤ)) (τ : ℍ) (s : ℂ)
    (hs : 0 < s.re) :
    kroneckerEisenstein0 r (γ • τ) s =
      kroneckerEisenstein0
        (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ s := by
  rw [kroneckerEisenstein0_def, kroneckerEisenstein0_def]
  set D : ℂ := UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ)
  have hDnorm_pos : 0 < ‖D‖ := norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ τ)
  have hDcpow_ne : ((‖D‖ : ℝ) : ℂ) ^ (2 * (1 + s)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hDnorm_pos.ne'))
  rw [im_smul_cpow γ τ (1 + s), div_div, mul_comm (((‖D‖ : ℝ) : ℂ) ^ (2 * (1 + s))) (2 * π),
    ← div_div, div_eq_mul_inv ((τ.im : ℂ) ^ (1 + s) / (2 * π)), mul_assoc, ← tsum_mul_left]
  congr 1
  rw [← ((slVecMulEquiv γ).symm.hasSum_iff.mpr
    ((summable_kroneckerEisenstein0 r (γ • τ) hs).mul_left
      (((‖D‖ : ℝ) : ℂ) ^ (2 * (1 + s)))⁻¹).hasSum).tsum_eq]
  refine tsum_congr fun w ↦ ?_
  dsimp only [Function.comp_apply]
  set v := (slVecMulEquiv γ).symm w
  have hwv : w = slVecMulEquiv γ v := ((slVecMulEquiv γ).apply_symm_apply w).symm
  by_cases hv : v = 0
  · have hw0 : w = 0 := by rw [hwv, slVecMulEquiv_eq_zero_iff, hv]
    simp [hv, hw0]
  · have hw0 : w ≠ 0 := by rw [hwv, ne_eq, slVecMulEquiv_eq_zero_iff]; exact hv
    simp only [hv, hw0, ↓reduceIte]
    have hden_cpow := norm_linear_sl_smul_cpow v γ τ (2 * (1 + s))
    rw [← hwv] at hden_cpow
    have hexp_eq := slVecMul_symplectic_pairing v r γ
    rw [← hwv] at hexp_eq
    have hexp' : cexp (2 * (π * I) * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) =
        cexp (2 * (π * I) * ((w 0 : ℂ) *
          (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 1 -
          (w 1 : ℂ) *
          (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) := by
      congr 2
      exact hexp_eq.symm
    simp only [mul_assoc] at hexp' ⊢
    rw [hden_cpow, hexp']
    dsimp only [D] at hDcpow_ne ⊢
    field_simp [hDcpow_ne]

/-- `SL(2, ℤ)` equivariance of `smoothedKroneckerEisenstein0` for `0 < s.re`. -/
theorem smoothedKroneckerEisenstein0_smul (c : ℤ) (r : Fin 2 → ℝ) (γ : SL(2, ℤ)) (τ : ℍ)
    (s : ℂ) (hs : 0 < s.re) :
    smoothedKroneckerEisenstein0 c r (γ • τ) s =
      smoothedKroneckerEisenstein0 c
        (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ s := by
  have hvec : (c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      c • (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) := by
    ext i
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, zsmul_eq_mul]
    ring
  rw [smoothedKroneckerEisenstein0_def, smoothedKroneckerEisenstein0_def,
    kroneckerEisenstein0_smul r γ τ s hs, kroneckerEisenstein0_smul (c • r) γ τ s hs, hvec]

/-- `SL(2, ℤ)` weight-2 slash equivariance of `kroneckerEisenstein2` for `0 < s.re`. -/
theorem kroneckerEisenstein2_slash_SL (r : Fin 2 → ℝ) (γ : SL(2, ℤ)) (s : ℂ)
    (hs : 0 < s.re) :
    (fun τ ↦ kroneckerEisenstein2 r τ s) ∣[(2 : ℤ)] γ =
      fun τ ↦ kroneckerEisenstein2
        (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ s := by
  ext τ
  rw [_root_.ModularForm.SL_slash_apply, kroneckerEisenstein2_def, kroneckerEisenstein2_def,
    ← tsum_mul_right]
  set D : ℂ := UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ)
  have hD0 : D ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  have hDnorm_pos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  have hDcpow_ne : ((‖D‖ : ℝ) : ℂ) ^ (2 * s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hDnorm_pos.ne'))
  rw [← ((slVecMulEquiv γ).symm.hasSum_iff.mpr
    ((summable_kroneckerEisenstein2 r (γ • τ) hs).mul_right (D ^ (-2 : ℤ))).hasSum).tsum_eq]
  refine tsum_congr fun w ↦ ?_
  dsimp only [Function.comp_apply]
  set v := (slVecMulEquiv γ).symm w
  have hwv : w = slVecMulEquiv γ v := ((slVecMulEquiv γ).apply_symm_apply w).symm
  by_cases hv : v = 0
  · have hw0 : w = 0 := by rw [hwv, slVecMulEquiv_eq_zero_iff, hv]
    simp [hv, hw0]
  · have hw0 : w ≠ 0 := by rw [hwv, ne_eq, slVecMulEquiv_eq_zero_iff]; exact hv
    simp only [hv, hw0, ↓reduceIte]
    have hv_eq := linear_sl_smul v γ τ
    have hden_cpow := norm_linear_sl_smul_cpow v γ τ (2 * s)
    have hexp_eq := slVecMul_symplectic_pairing v r γ
    rw [← hwv] at hv_eq hden_cpow hexp_eq
    have hexp' : cexp (2 * (π * I) * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) =
        cexp (2 * (π * I) * ((w 0 : ℂ) *
          (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 1 -
          (w 1 : ℂ) *
          (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) := by
      congr 2
      exact hexp_eq.symm
    simp only [mul_assoc] at hexp' ⊢
    rw [im_smul_cpow γ τ s, hden_cpow, hv_eq, div_pow, hexp', _root_.zpow_neg, zpow_two]
    dsimp only [D] at hD0 hDcpow_ne ⊢
    field_simp [hD0, hDcpow_ne]

/-- `SL(2, ℤ)` weight-2 slash equivariance of `smoothedKroneckerEisenstein2` for `0 < s.re`. -/
theorem smoothedKroneckerEisenstein2_slash_SL (c : ℤ) (r : Fin 2 → ℝ) (γ : SL(2, ℤ)) (s : ℂ)
    (hs : 0 < s.re) :
    (fun τ ↦ smoothedKroneckerEisenstein2 c r τ s) ∣[(2 : ℤ)] γ =
      fun τ ↦ smoothedKroneckerEisenstein2 c
        (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ s := by
  have hfun : (fun τ ↦ smoothedKroneckerEisenstein2 c r τ s) =
      (c.natAbs ^ 2 : ℂ) • (fun τ ↦ kroneckerEisenstein2 r τ s) -
        (fun τ ↦ kroneckerEisenstein2 (c • r) τ s) := by
    ext τ
    simp [smoothedKroneckerEisenstein2_def]
  have hvec : (c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      c • (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) := by
    ext i
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, zsmul_eq_mul]
    ring
  rw [hfun, SlashAction.sub_slash, _root_.ModularForm.SL_smul_slash,
    kroneckerEisenstein2_slash_SL _ _ _ hs, kroneckerEisenstein2_slash_SL _ _ _ hs, hvec]
  rfl

private lemma vecMul_div_eq_add_intCast_of_mem_Gamma {N : ℕ} [NeZero N] (a : Fin 2 → ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ _root_.CongruenceSubgroup.Gamma N) :
    ∃ t : Fin 2 → ℤ,
      (fun i ↦ (a i : ℝ) / N) ᵥ*
          (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        (fun i ↦ (a i : ℝ) / N) + fun i ↦ (t i : ℝ) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [_root_.CongruenceSubgroup.Gamma_mem] at hγ
  obtain ⟨s00, hs00⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 0 - 1) N).mp
    (by push_cast; rw [hγ.1, sub_self])
  obtain ⟨s01, hs01⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 1) N).mp hγ.2.1
  obtain ⟨s10, hs10⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp hγ.2.2.1
  obtain ⟨s11, hs11⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 1 - 1) N).mp
    (by push_cast; rw [hγ.2.2.2, sub_self])
  refine ⟨![a 0 * s00 + a 1 * s10, a 0 * s01 + a 1 * s11], ?_⟩
  ext i
  have h00' : (γ 0 0 : ℝ) = (N : ℝ) * s00 + 1 := by exact_mod_cast eq_add_of_sub_eq hs00
  have h01' : (γ 0 1 : ℝ) = (N : ℝ) * s01 := by exact_mod_cast hs01
  have h10' : (γ 1 0 : ℝ) = (N : ℝ) * s10 := by exact_mod_cast hs10
  have h11' : (γ 1 1 : ℝ) = (N : ℝ) * s11 + 1 := by exact_mod_cast eq_add_of_sub_eq hs11
  fin_cases i <;> dsimp <;>
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  · rw [h00', h10']; field_simp [hNr]; push_cast; ring
  · rw [h01', h11']; field_simp [hNr]; push_cast; ring

private lemma vecMul_left_eq_add_intCast_of_mem_GammaUpper1 {M : ℕ} [NeZero M] (a₀ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaUpper1 M) :
    ∃ t : Fin 2 → ℤ,
      ![(a₀ : ℝ) / M, 0] ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        ![(a₀ : ℝ) / M, 0] + fun i ↦ (t i : ℝ) := by
  have hup := mem_GammaUpper1_iff_dvd_upperRow.mp hγ
  obtain ⟨s0, hs0⟩ := hup.1
  obtain ⟨s1, hs1⟩ := hup.2
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  refine ⟨![a₀ * s0, a₀ * s1], ?_⟩
  ext i
  fin_cases i <;> dsimp
  · have hs0' : (γ 0 0 : ℝ) = (M : ℝ) * s0 + 1 := by exact_mod_cast eq_add_of_sub_eq hs0
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.map_apply]
    rw [hs0']; field_simp [hM]; push_cast; ring
  · have hs1' : (γ 0 1 : ℝ) = (M : ℝ) * s1 := by exact_mod_cast hs1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.map_apply]
    rw [hs1']; field_simp [hM]; push_cast; ring

private lemma vecMul_right_eq_add_intCast_of_mem_Gamma1 {N : ℕ} [NeZero N] (a₁ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ _root_.CongruenceSubgroup.Gamma1 N) :
    ∃ t : Fin 2 → ℤ,
      ![0, (a₁ : ℝ) / N] ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        ![0, (a₁ : ℝ) / N] + fun i ↦ (t i : ℝ) := by
  have hlo := (_root_.CongruenceSubgroup.mem_Gamma1_iff_dvd_lowerRow).mp hγ
  obtain ⟨s0, hs0⟩ := hlo.1
  obtain ⟨s1, hs1⟩ := hlo.2
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine ⟨![a₁ * s0, a₁ * s1], ?_⟩
  ext i
  fin_cases i <;> dsimp
  · have hs0' : (γ 1 0 : ℝ) = (N : ℝ) * s0 := by exact_mod_cast hs0
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.map_apply, zero_mul, zero_add]
    rw [hs0']; field_simp [hN]; push_cast; ring
  · have hs1' : (γ 1 1 : ℝ) = (N : ℝ) * s1 + 1 := by exact_mod_cast eq_add_of_sub_eq hs1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.map_apply, zero_mul, zero_add]
    rw [hs1']; field_simp [hN]; push_cast; ring

/-- `Γ(N)` invariance of `kroneckerEisenstein0` for `0 < s.re`. -/
theorem kroneckerEisenstein0_smul_of_mem_Gamma {N : ℕ} (a : Fin 2 → ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ _root_.CongruenceSubgroup.Gamma N) (τ : ℍ) (s : ℂ)
    (hs : 0 < s.re) :
    kroneckerEisenstein0 (fun i ↦ (a i : ℝ) / N) (γ • τ) s =
      kroneckerEisenstein0 (fun i ↦ (a i : ℝ) / N) τ s := by
  by_cases hN0 : N = 0
  · subst hN0; rw [_root_.CongruenceSubgroup.Gamma_zero_bot, Subgroup.mem_bot] at hγ; simp [hγ]
  · have : NeZero N := ⟨hN0⟩
    obtain ⟨t, ht⟩ := vecMul_div_eq_add_intCast_of_mem_Gamma a hγ
    rw [kroneckerEisenstein0_smul (hs := hs), ht, kroneckerEisenstein0_add_intCast (hs := hs)]

/-- `Γ(N)` invariance of `smoothedKroneckerEisenstein0` for `0 < s.re`. -/
theorem smoothedKroneckerEisenstein0_smul_of_mem_Gamma {N : ℕ} (c : ℤ) (a : Fin 2 → ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ _root_.CongruenceSubgroup.Gamma N) (τ : ℍ) (s : ℂ)
    (hs : 0 < s.re) :
    smoothedKroneckerEisenstein0 c (fun i ↦ (a i : ℝ) / N) (γ • τ) s =
      smoothedKroneckerEisenstein0 c (fun i ↦ (a i : ℝ) / N) τ s := by
  by_cases hN0 : N = 0
  · subst hN0; rw [_root_.CongruenceSubgroup.Gamma_zero_bot, Subgroup.mem_bot] at hγ; simp [hγ]
  · have : NeZero N := ⟨hN0⟩
    obtain ⟨t, ht⟩ := vecMul_div_eq_add_intCast_of_mem_Gamma a hγ
    rw [smoothedKroneckerEisenstein0_smul (hs := hs), ht,
      smoothedKroneckerEisenstein0_add_intCast (hs := hs)]

/-- `Γ¹(M)` invariance of `kroneckerEisenstein0` at `![a₀ / M, 0]` for `0 < s.re`. -/
theorem kroneckerEisenstein0_smul_of_mem_GammaUpper1 {M : ℕ} [NeZero M] (a₀ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaUpper1 M) (τ : ℍ) (s : ℂ) (hs : 0 < s.re) :
    kroneckerEisenstein0 ![(a₀ : ℝ) / M, 0] (γ • τ) s =
      kroneckerEisenstein0 ![(a₀ : ℝ) / M, 0] τ s := by
  obtain ⟨t, ht⟩ := vecMul_left_eq_add_intCast_of_mem_GammaUpper1 a₀ hγ
  rw [kroneckerEisenstein0_smul (hs := hs), ht, kroneckerEisenstein0_add_intCast (hs := hs)]

/-- `Γ¹(M)` invariance of `smoothedKroneckerEisenstein0` at `![a₀ / M, 0]` for `0 < s.re`. -/
theorem smoothedKroneckerEisenstein0_smul_of_mem_GammaUpper1 {M : ℕ} [NeZero M] (c a₀ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaUpper1 M) (τ : ℍ) (s : ℂ) (hs : 0 < s.re) :
    smoothedKroneckerEisenstein0 c ![(a₀ : ℝ) / M, 0] (γ • τ) s =
      smoothedKroneckerEisenstein0 c ![(a₀ : ℝ) / M, 0] τ s := by
  obtain ⟨t, ht⟩ := vecMul_left_eq_add_intCast_of_mem_GammaUpper1 a₀ hγ
  rw [smoothedKroneckerEisenstein0_smul (hs := hs), ht,
    smoothedKroneckerEisenstein0_add_intCast (hs := hs)]

/-- `Γ₁(N)` invariance of `kroneckerEisenstein0` at `![0, a₁ / N]` for `0 < s.re`. -/
theorem kroneckerEisenstein0_smul_of_mem_Gamma1 {N : ℕ} [NeZero N] (a₁ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ _root_.CongruenceSubgroup.Gamma1 N) (τ : ℍ) (s : ℂ)
    (hs : 0 < s.re) :
    kroneckerEisenstein0 ![0, (a₁ : ℝ) / N] (γ • τ) s =
      kroneckerEisenstein0 ![0, (a₁ : ℝ) / N] τ s := by
  obtain ⟨t, ht⟩ := vecMul_right_eq_add_intCast_of_mem_Gamma1 a₁ hγ
  rw [kroneckerEisenstein0_smul (hs := hs), ht, kroneckerEisenstein0_add_intCast (hs := hs)]

/-- `Γ₁(N)` invariance of `smoothedKroneckerEisenstein0` at `![0, a₁ / N]` for `0 < s.re`. -/
theorem smoothedKroneckerEisenstein0_smul_of_mem_Gamma1 {N : ℕ} [NeZero N] (c a₁ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ _root_.CongruenceSubgroup.Gamma1 N) (τ : ℍ) (s : ℂ)
    (hs : 0 < s.re) :
    smoothedKroneckerEisenstein0 c ![0, (a₁ : ℝ) / N] (γ • τ) s =
      smoothedKroneckerEisenstein0 c ![0, (a₁ : ℝ) / N] τ s := by
  obtain ⟨t, ht⟩ := vecMul_right_eq_add_intCast_of_mem_Gamma1 a₁ hγ
  rw [smoothedKroneckerEisenstein0_smul (hs := hs), ht,
    smoothedKroneckerEisenstein0_add_intCast (hs := hs)]

/-- `Γ(M, N)` invariance of `kroneckerEisenstein0` at `![a₀ / M, 0]` for `0 < s.re`. -/
theorem kroneckerEisenstein0_smul_of_mem_GammaMN_left {M N : ℕ} [NeZero M] (a₀ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaMN M N) (τ : ℍ) (s : ℂ) (hs : 0 < s.re) :
    kroneckerEisenstein0 ![(a₀ : ℝ) / M, 0] (γ • τ) s =
      kroneckerEisenstein0 ![(a₀ : ℝ) / M, 0] τ s :=
  kroneckerEisenstein0_smul_of_mem_GammaUpper1 a₀ (mem_GammaMN_iff.mp hγ).1 τ s hs

/-- `Γ(M, N)` invariance of `smoothedKroneckerEisenstein0` at `![a₀ / M, 0]` for `0 < s.re`. -/
theorem smoothedKroneckerEisenstein0_smul_of_mem_GammaMN_left {M N : ℕ} [NeZero M] (c a₀ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaMN M N) (τ : ℍ) (s : ℂ) (hs : 0 < s.re) :
    smoothedKroneckerEisenstein0 c ![(a₀ : ℝ) / M, 0] (γ • τ) s =
      smoothedKroneckerEisenstein0 c ![(a₀ : ℝ) / M, 0] τ s :=
  smoothedKroneckerEisenstein0_smul_of_mem_GammaUpper1 c a₀ (mem_GammaMN_iff.mp hγ).1 τ s hs

/-- `Γ(M, N)` invariance of `kroneckerEisenstein0` at `![0, a₁ / N]` for `0 < s.re`. -/
theorem kroneckerEisenstein0_smul_of_mem_GammaMN_right {M N : ℕ} [NeZero N] (a₁ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaMN M N) (τ : ℍ) (s : ℂ) (hs : 0 < s.re) :
    kroneckerEisenstein0 ![0, (a₁ : ℝ) / N] (γ • τ) s =
      kroneckerEisenstein0 ![0, (a₁ : ℝ) / N] τ s :=
  kroneckerEisenstein0_smul_of_mem_Gamma1 a₁ (mem_GammaMN_iff.mp hγ).2 τ s hs

/-- `Γ(M, N)` invariance of `smoothedKroneckerEisenstein0` at `![0, a₁ / N]` for `0 < s.re`. -/
theorem smoothedKroneckerEisenstein0_smul_of_mem_GammaMN_right {M N : ℕ} [NeZero N] (c a₁ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaMN M N) (τ : ℍ) (s : ℂ) (hs : 0 < s.re) :
    smoothedKroneckerEisenstein0 c ![0, (a₁ : ℝ) / N] (γ • τ) s =
      smoothedKroneckerEisenstein0 c ![0, (a₁ : ℝ) / N] τ s :=
  smoothedKroneckerEisenstein0_smul_of_mem_Gamma1 c a₁ (mem_GammaMN_iff.mp hγ).2 τ s hs

/-- `Γ(N)` weight-2 slash invariance of `kroneckerEisenstein2` for `0 < s.re`. -/
theorem kroneckerEisenstein2_slash_of_mem_Gamma {N : ℕ} (a : Fin 2 → ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ _root_.CongruenceSubgroup.Gamma N) (s : ℂ) (hs : 0 < s.re) :
    (fun τ ↦ kroneckerEisenstein2 (fun i ↦ (a i : ℝ) / N) τ s) ∣[(2 : ℤ)] γ =
      fun τ ↦ kroneckerEisenstein2 (fun i ↦ (a i : ℝ) / N) τ s := by
  by_cases hN0 : N = 0
  · subst hN0; rw [_root_.CongruenceSubgroup.Gamma_zero_bot, Subgroup.mem_bot] at hγ; subst hγ; simp
  · have : NeZero N := ⟨hN0⟩
    obtain ⟨t, ht⟩ := vecMul_div_eq_add_intCast_of_mem_Gamma a hγ
    rw [kroneckerEisenstein2_slash_SL (hs := hs), ht]
    ext τ; exact kroneckerEisenstein2_add_intCast _ t τ s hs

/-- `Γ(N)` weight-2 slash invariance of `smoothedKroneckerEisenstein2` for `0 < s.re`. -/
theorem smoothedKroneckerEisenstein2_slash_of_mem_Gamma {N : ℕ} (c : ℤ) (a : Fin 2 → ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ _root_.CongruenceSubgroup.Gamma N) (s : ℂ) (hs : 0 < s.re) :
    (fun τ ↦ smoothedKroneckerEisenstein2 c (fun i ↦ (a i : ℝ) / N) τ s) ∣[(2 : ℤ)] γ =
      fun τ ↦ smoothedKroneckerEisenstein2 c (fun i ↦ (a i : ℝ) / N) τ s := by
  by_cases hN0 : N = 0
  · subst hN0; rw [_root_.CongruenceSubgroup.Gamma_zero_bot, Subgroup.mem_bot] at hγ; subst hγ; simp
  · have : NeZero N := ⟨hN0⟩
    obtain ⟨t, ht⟩ := vecMul_div_eq_add_intCast_of_mem_Gamma a hγ
    rw [smoothedKroneckerEisenstein2_slash_SL (hs := hs), ht]
    ext τ; exact smoothedKroneckerEisenstein2_add_intCast c _ t τ s hs

/-- `Γ¹(M)` weight-2 slash invariance of `kroneckerEisenstein2` at `![a₀ / M, 0]` for
`0 < s.re`. -/
theorem kroneckerEisenstein2_slash_of_mem_GammaUpper1 {M : ℕ} [NeZero M] (a₀ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaUpper1 M) (s : ℂ) (hs : 0 < s.re) :
    (fun τ ↦ kroneckerEisenstein2 ![(a₀ : ℝ) / M, 0] τ s) ∣[(2 : ℤ)] γ =
      fun τ ↦ kroneckerEisenstein2 ![(a₀ : ℝ) / M, 0] τ s := by
  obtain ⟨t, ht⟩ := vecMul_left_eq_add_intCast_of_mem_GammaUpper1 a₀ hγ
  rw [kroneckerEisenstein2_slash_SL (hs := hs), ht]
  ext τ; exact kroneckerEisenstein2_add_intCast _ t τ s hs

/-- `Γ¹(M)` weight-2 slash invariance of `smoothedKroneckerEisenstein2` at `![a₀ / M, 0]` for
`0 < s.re`. -/
theorem smoothedKroneckerEisenstein2_slash_of_mem_GammaUpper1 {M : ℕ} [NeZero M] (c a₀ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaUpper1 M) (s : ℂ) (hs : 0 < s.re) :
    (fun τ ↦ smoothedKroneckerEisenstein2 c ![(a₀ : ℝ) / M, 0] τ s) ∣[(2 : ℤ)] γ =
      fun τ ↦ smoothedKroneckerEisenstein2 c ![(a₀ : ℝ) / M, 0] τ s := by
  obtain ⟨t, ht⟩ := vecMul_left_eq_add_intCast_of_mem_GammaUpper1 a₀ hγ
  rw [smoothedKroneckerEisenstein2_slash_SL (hs := hs), ht]
  ext τ; exact smoothedKroneckerEisenstein2_add_intCast c _ t τ s hs

/-- `Γ₁(N)` weight-2 slash invariance of `kroneckerEisenstein2` at `![0, a₁ / N]` for
`0 < s.re`. -/
theorem kroneckerEisenstein2_slash_of_mem_Gamma1 {N : ℕ} [NeZero N] (a₁ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ _root_.CongruenceSubgroup.Gamma1 N) (s : ℂ) (hs : 0 < s.re) :
    (fun τ ↦ kroneckerEisenstein2 ![0, (a₁ : ℝ) / N] τ s) ∣[(2 : ℤ)] γ =
      fun τ ↦ kroneckerEisenstein2 ![0, (a₁ : ℝ) / N] τ s := by
  obtain ⟨t, ht⟩ := vecMul_right_eq_add_intCast_of_mem_Gamma1 a₁ hγ
  rw [kroneckerEisenstein2_slash_SL (hs := hs), ht]
  ext τ; exact kroneckerEisenstein2_add_intCast _ t τ s hs

/-- `Γ₁(N)` weight-2 slash invariance of `smoothedKroneckerEisenstein2` at `![0, a₁ / N]` for
`0 < s.re`. -/
theorem smoothedKroneckerEisenstein2_slash_of_mem_Gamma1 {N : ℕ} [NeZero N] (c a₁ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ _root_.CongruenceSubgroup.Gamma1 N) (s : ℂ) (hs : 0 < s.re) :
    (fun τ ↦ smoothedKroneckerEisenstein2 c ![0, (a₁ : ℝ) / N] τ s) ∣[(2 : ℤ)] γ =
      fun τ ↦ smoothedKroneckerEisenstein2 c ![0, (a₁ : ℝ) / N] τ s := by
  obtain ⟨t, ht⟩ := vecMul_right_eq_add_intCast_of_mem_Gamma1 a₁ hγ
  rw [smoothedKroneckerEisenstein2_slash_SL (hs := hs), ht]
  ext τ; exact smoothedKroneckerEisenstein2_add_intCast c _ t τ s hs

/-- `Γ(M, N)` weight-2 slash invariance of `kroneckerEisenstein2` at `![a₀ / M, 0]` for
`0 < s.re`. -/
theorem kroneckerEisenstein2_slash_of_mem_GammaMN_left {M N : ℕ} [NeZero M] (a₀ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaMN M N) (s : ℂ) (hs : 0 < s.re) :
    (fun τ ↦ kroneckerEisenstein2 ![(a₀ : ℝ) / M, 0] τ s) ∣[(2 : ℤ)] γ =
      fun τ ↦ kroneckerEisenstein2 ![(a₀ : ℝ) / M, 0] τ s :=
  kroneckerEisenstein2_slash_of_mem_GammaUpper1 a₀ (mem_GammaMN_iff.mp hγ).1 s hs

/-- `Γ(M, N)` weight-2 slash invariance of `smoothedKroneckerEisenstein2` at `![a₀ / M, 0]` for
`0 < s.re`. -/
theorem smoothedKroneckerEisenstein2_slash_of_mem_GammaMN_left {M N : ℕ} [NeZero M] (c a₀ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaMN M N) (s : ℂ) (hs : 0 < s.re) :
    (fun τ ↦ smoothedKroneckerEisenstein2 c ![(a₀ : ℝ) / M, 0] τ s) ∣[(2 : ℤ)] γ =
      fun τ ↦ smoothedKroneckerEisenstein2 c ![(a₀ : ℝ) / M, 0] τ s :=
  smoothedKroneckerEisenstein2_slash_of_mem_GammaUpper1 c a₀ (mem_GammaMN_iff.mp hγ).1 s hs

/-- `Γ(M, N)` weight-2 slash invariance of `kroneckerEisenstein2` at `![0, a₁ / N]` for
`0 < s.re`. -/
theorem kroneckerEisenstein2_slash_of_mem_GammaMN_right {M N : ℕ} [NeZero N] (a₁ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaMN M N) (s : ℂ) (hs : 0 < s.re) :
    (fun τ ↦ kroneckerEisenstein2 ![0, (a₁ : ℝ) / N] τ s) ∣[(2 : ℤ)] γ =
      fun τ ↦ kroneckerEisenstein2 ![0, (a₁ : ℝ) / N] τ s :=
  kroneckerEisenstein2_slash_of_mem_Gamma1 a₁ (mem_GammaMN_iff.mp hγ).2 s hs

/-- `Γ(M, N)` weight-2 slash invariance of `smoothedKroneckerEisenstein2` at `![0, a₁ / N]` for
`0 < s.re`. -/
theorem smoothedKroneckerEisenstein2_slash_of_mem_GammaMN_right {M N : ℕ} [NeZero N] (c a₁ : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaMN M N) (s : ℂ) (hs : 0 < s.re) :
    (fun τ ↦ smoothedKroneckerEisenstein2 c ![0, (a₁ : ℝ) / N] τ s) ∣[(2 : ℤ)] γ =
      fun τ ↦ smoothedKroneckerEisenstein2 c ![0, (a₁ : ℝ) / N] τ s :=
  smoothedKroneckerEisenstein2_slash_of_mem_Gamma1 c a₁ (mem_GammaMN_iff.mp hγ).2 s hs

/-! ### Symmetric Outer-Index Partial Sums at `s = 0` -/

/-- Symmetric outer-index partial sum for `kroneckerEisenstein0` at `s = 0`. -/
def kroneckerEisenstein0Partial (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) : ℂ :=
  ((τ.im : ℂ) / (2 * π)) * ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
    ∑' n : ℤ, if m = 0 ∧ n = 0 then 0 else
      cexp (2 * π * I * ((m : ℂ) * r 1 - (n : ℂ) * r 0)) /
        ((‖(m : ℂ) * (τ : ℂ) + (n : ℂ)‖ : ℝ) : ℂ) ^ 2

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein0Partial`. -/
theorem kroneckerEisenstein0Partial_def (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) :
    kroneckerEisenstein0Partial r τ M =
      ((τ.im : ℂ) / (2 * π)) * ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        ∑' n : ℤ, if m = 0 ∧ n = 0 then 0 else
          cexp (2 * π * I * ((m : ℂ) * r 1 - (n : ℂ) * r 0)) /
            ((‖(m : ℂ) * (τ : ℂ) + (n : ℂ)‖ : ℝ) : ℂ) ^ 2 := by
  rw [kroneckerEisenstein0Partial]

/-- Symmetric outer-index partial sum for `smoothedKroneckerEisenstein0` at `s = 0`. -/
def smoothedKroneckerEisenstein0Partial (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) : ℂ :=
  (c.natAbs ^ 2 : ℂ) * kroneckerEisenstein0Partial r τ M -
    kroneckerEisenstein0Partial (c • r) τ M

/-- Unfolding lemma for
`PaperLib.NumberTheory.ModularForms.smoothedKroneckerEisenstein0Partial`. -/
theorem smoothedKroneckerEisenstein0Partial_def (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) :
    smoothedKroneckerEisenstein0Partial c r τ M =
      (c.natAbs ^ 2 : ℂ) * kroneckerEisenstein0Partial r τ M -
        kroneckerEisenstein0Partial (c • r) τ M := by
  rw [smoothedKroneckerEisenstein0Partial]

/-- Symmetric outer-index partial sum for `kroneckerEisenstein2` at `s = 0`. -/
def kroneckerEisenstein2Partial (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ∑' n : ℤ,
    if m = 0 ∧ n = 0 then 0 else
      cexp (2 * π * I * ((m : ℂ) * r 1 - (n : ℂ) * r 0)) /
        ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.kroneckerEisenstein2Partial`. -/
theorem kroneckerEisenstein2Partial_def (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) :
    kroneckerEisenstein2Partial r τ M =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ∑' n : ℤ,
        if m = 0 ∧ n = 0 then 0 else
          cexp (2 * π * I * ((m : ℂ) * r 1 - (n : ℂ) * r 0)) /
            ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2 := by
  rw [kroneckerEisenstein2Partial]

/-- Symmetric outer-index partial sum for `smoothedKroneckerEisenstein2` at `s = 0`. -/
def smoothedKroneckerEisenstein2Partial (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) : ℂ :=
  (c.natAbs ^ 2 : ℂ) * kroneckerEisenstein2Partial r τ M -
    kroneckerEisenstein2Partial (c • r) τ M

/-- Unfolding lemma for
`PaperLib.NumberTheory.ModularForms.smoothedKroneckerEisenstein2Partial`. -/
theorem smoothedKroneckerEisenstein2Partial_def (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) :
    smoothedKroneckerEisenstein2Partial c r τ M =
      (c.natAbs ^ 2 : ℂ) * kroneckerEisenstein2Partial r τ M -
        kroneckerEisenstein2Partial (c • r) τ M := by
  rw [smoothedKroneckerEisenstein2Partial]

/-- Exact `ℤ²`-periodicity of `kroneckerEisenstein0Partial`. -/
theorem kroneckerEisenstein0Partial_add_intCast (r : Fin 2 → ℝ) (t : Fin 2 → ℤ) (τ : ℍ)
    (M : ℕ) :
    kroneckerEisenstein0Partial (r + fun i ↦ (t i : ℝ)) τ M =
      kroneckerEisenstein0Partial r τ M := by
  simp only [kroneckerEisenstein0Partial_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ tsum_congr fun n ↦ ?_
  by_cases hmn : m = 0 ∧ n = 0
  · simp [hmn]
  · simp only [hmn, ↓reduceIte]
    congr 1
    simpa using exp_symplectic_pairing_add_intCast ![m, n] t r

/-- Exact `ℤ²`-periodicity of `smoothedKroneckerEisenstein0Partial`. -/
theorem smoothedKroneckerEisenstein0Partial_add_intCast (c : ℤ) (r : Fin 2 → ℝ) (t : Fin 2 → ℤ)
    (τ : ℍ) (M : ℕ) :
    smoothedKroneckerEisenstein0Partial c (r + fun i ↦ (t i : ℝ)) τ M =
      smoothedKroneckerEisenstein0Partial c r τ M := by
  have hcr : c • (r + fun i ↦ (t i : ℝ)) = c • r + fun i ↦ ((c * t i : ℤ) : ℝ) := by
    ext i; simp [Pi.smul_apply, zsmul_eq_mul]
  rw [smoothedKroneckerEisenstein0Partial_def, smoothedKroneckerEisenstein0Partial_def,
    kroneckerEisenstein0Partial_add_intCast, hcr, kroneckerEisenstein0Partial_add_intCast]

/-- Exact `ℤ²`-periodicity of `kroneckerEisenstein2Partial`. -/
theorem kroneckerEisenstein2Partial_add_intCast (r : Fin 2 → ℝ) (t : Fin 2 → ℤ) (τ : ℍ)
    (M : ℕ) :
    kroneckerEisenstein2Partial (r + fun i ↦ (t i : ℝ)) τ M =
      kroneckerEisenstein2Partial r τ M := by
  simp only [kroneckerEisenstein2Partial_def]
  refine Finset.sum_congr rfl fun m _ ↦ tsum_congr fun n ↦ ?_
  by_cases hmn : m = 0 ∧ n = 0
  · simp [hmn]
  · simp only [hmn, ↓reduceIte]
    congr 1
    simpa using exp_symplectic_pairing_add_intCast ![m, n] t r

/-- Exact `ℤ²`-periodicity of `smoothedKroneckerEisenstein2Partial`. -/
theorem smoothedKroneckerEisenstein2Partial_add_intCast (c : ℤ) (r : Fin 2 → ℝ) (t : Fin 2 → ℤ)
    (τ : ℍ) (M : ℕ) :
    smoothedKroneckerEisenstein2Partial c (r + fun i ↦ (t i : ℝ)) τ M =
      smoothedKroneckerEisenstein2Partial c r τ M := by
  have hcr : c • (r + fun i ↦ (t i : ℝ)) = c • r + fun i ↦ ((c * t i : ℤ) : ℝ) := by
    ext i; simp [Pi.smul_apply, zsmul_eq_mul]
  rw [smoothedKroneckerEisenstein2Partial_def, smoothedKroneckerEisenstein2Partial_def,
    kroneckerEisenstein2Partial_add_intCast, hcr, kroneckerEisenstein2Partial_add_intCast]

private lemma sum_Icc_tsum_neg_eq (M : ℕ) {f g : ℤ → ℤ → ℂ}
    (hfg : ∀ m n : ℤ, f (-m) (-n) = g m n) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ∑' n : ℤ, f m n =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ∑' n : ℤ, g m n := by
  refine Finset.sum_equiv (Equiv.neg ℤ)
    (fun m ↦ by simp only [Finset.mem_Icc, Equiv.neg_apply]; omega) fun m _ ↦ ?_
  simp only [Equiv.neg_apply]
  rw [← (Equiv.neg ℤ).tsum_eq (fun n ↦ g (-m) n)]
  exact tsum_congr fun n ↦ by simpa only [Equiv.neg_apply, neg_neg] using hfg (-m) (-n)

/-- Evenness of `kroneckerEisenstein0Partial` under `r ↦ -r`. -/
@[simp] theorem kroneckerEisenstein0Partial_neg (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) :
    kroneckerEisenstein0Partial (-r) τ M = kroneckerEisenstein0Partial r τ M := by
  rw [kroneckerEisenstein0Partial_def, kroneckerEisenstein0Partial_def]
  congr 1
  refine sum_Icc_tsum_neg_eq M fun m n ↦ ?_
  by_cases hmn : m = 0 ∧ n = 0
  · simp [hmn]
  · have hmn' : ¬ ((-m) = 0 ∧ (-n) = 0) := fun h ↦ hmn ⟨neg_eq_zero.mp h.1, neg_eq_zero.mp h.2⟩
    simp only [hmn, hmn', ↓reduceIte, Int.cast_neg, Pi.neg_apply, Complex.ofReal_neg]
    rw [show (-(m : ℂ) * -(r 1 : ℂ) - -(n : ℂ) * -(r 0 : ℂ)) = (m : ℂ) * r 1 - (n : ℂ) * r 0
        by ring,
      show ‖-(m : ℂ) * (τ : ℂ) + -(n : ℂ)‖ = ‖(m : ℂ) * (τ : ℂ) + (n : ℂ)‖ by
        rw [show -(m : ℂ) * (τ : ℂ) + -(n : ℂ) = -((m : ℂ) * (τ : ℂ) + (n : ℂ)) by ring,
          norm_neg]]

/-- Vanishing of `smoothedKroneckerEisenstein0Partial` at `c = 1`. -/
@[simp] theorem smoothedKroneckerEisenstein0Partial_one (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) :
    smoothedKroneckerEisenstein0Partial 1 r τ M = 0 := by
  rw [smoothedKroneckerEisenstein0Partial_def]; simp

/-- Evenness of `smoothedKroneckerEisenstein0Partial` in `c`. -/
@[simp] theorem smoothedKroneckerEisenstein0Partial_neg (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) :
    smoothedKroneckerEisenstein0Partial (-c) r τ M =
      smoothedKroneckerEisenstein0Partial c r τ M := by
  have hcr : (-c) • r = -(c • r) := by ext i; simp [zsmul_eq_mul]
  rw [smoothedKroneckerEisenstein0Partial_def, smoothedKroneckerEisenstein0Partial_def,
    Int.natAbs_neg, hcr, kroneckerEisenstein0Partial_neg]

/-- Evenness of `kroneckerEisenstein2Partial` under `r ↦ -r`. -/
@[simp] theorem kroneckerEisenstein2Partial_neg (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) :
    kroneckerEisenstein2Partial (-r) τ M = kroneckerEisenstein2Partial r τ M := by
  rw [kroneckerEisenstein2Partial_def, kroneckerEisenstein2Partial_def]
  refine sum_Icc_tsum_neg_eq M fun m n ↦ ?_
  by_cases hmn : m = 0 ∧ n = 0
  · simp [hmn]
  · have hmn' : ¬ ((-m) = 0 ∧ (-n) = 0) := fun h ↦ hmn ⟨neg_eq_zero.mp h.1, neg_eq_zero.mp h.2⟩
    simp only [hmn, hmn', ↓reduceIte, Int.cast_neg, Pi.neg_apply, Complex.ofReal_neg]
    rw [show (-(m : ℂ) * -(r 1 : ℂ) - -(n : ℂ) * -(r 0 : ℂ)) = (m : ℂ) * r 1 - (n : ℂ) * r 0
        by ring,
      show (-(m : ℂ) * (τ : ℂ) + -(n : ℂ)) ^ 2 = ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2 by ring]

/-- Vanishing of `smoothedKroneckerEisenstein2Partial` at `c = 1`. -/
@[simp] theorem smoothedKroneckerEisenstein2Partial_one (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) :
    smoothedKroneckerEisenstein2Partial 1 r τ M = 0 := by
  rw [smoothedKroneckerEisenstein2Partial_def]; simp

/-- Evenness of `smoothedKroneckerEisenstein2Partial` in `c`. -/
@[simp] theorem smoothedKroneckerEisenstein2Partial_neg (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) (M : ℕ) :
    smoothedKroneckerEisenstein2Partial (-c) r τ M =
      smoothedKroneckerEisenstein2Partial c r τ M := by
  have hcr : (-c) • r = -(c • r) := by ext i; simp [zsmul_eq_mul]
  rw [smoothedKroneckerEisenstein2Partial_def, smoothedKroneckerEisenstein2Partial_def,
    Int.natAbs_neg, hcr, kroneckerEisenstein2Partial_neg]

private theorem kroneckerEisenstein_nonvacuity_witness :
    let γ : SL(2, ℤ) := ⟨!![1, 5; 5, 26], by decide⟩
    let r : Fin 2 → ℝ := ![0, (1 : ℝ) / 5]
    γ ≠ 1 ∧ γ ∈ GammaMN 5 5 ∧ (-1 : SL(2, ℤ)) ∉ GammaMN 5 5 ∧
      Summable (fun v : Fin 2 → ℤ ↦ if v = 0 then 0 else
        cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) /
          ((‖(v 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^
            (2 * (1 + (1 : ℂ)))) ∧
      Summable (fun v : Fin 2 → ℤ ↦ if v = 0 then 0 else
        ((UpperHalfPlane.I.im : ℂ) ^ (1 : ℂ)) *
          cexp (2 * π * I * ((v 0 : ℂ) * r 1 - (v 1 : ℂ) * r 0)) /
          (((v 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (v 1 : ℂ)) ^ 2 *
            ((‖(v 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^
              (2 * (1 : ℂ)))) ∧
      smoothedKroneckerEisenstein0 7 r (γ • UpperHalfPlane.I) 1 =
        smoothedKroneckerEisenstein0 7 r UpperHalfPlane.I 1 ∧
      (fun τ ↦ smoothedKroneckerEisenstein2 7 r τ 1) ∣[(2 : ℤ)] γ =
        fun τ ↦ smoothedKroneckerEisenstein2 7 r τ 1 := by
  intro γ r
  have hs : (0 : ℝ) < (1 : ℂ).re := by simp
  have hγ_ne : γ ≠ 1 := by
    intro h
    have h10 := congrArg (fun M : SL(2, ℤ) ↦ M 1 0) h
    norm_num [γ] at h10
  have hγ_mem : γ ∈ GammaMN 5 5 := by
    rw [mem_GammaMN_iff, mem_GammaUpper1_iff, Gamma1_mem]
    refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩
  have hneg : (-1 : SL(2, ℤ)) ∉ GammaMN 5 5 := by
    intro h
    have h00 := (mem_GammaUpper1_iff.mp (mem_GammaMN_iff.mp h).1).1
    revert h00; decide
  refine ⟨hγ_ne, hγ_mem, hneg, summable_kroneckerEisenstein0 r UpperHalfPlane.I hs,
    summable_kroneckerEisenstein2 r UpperHalfPlane.I hs, ?_, ?_⟩
  · simpa [r] using smoothedKroneckerEisenstein0_smul_of_mem_GammaMN_right 7 1 hγ_mem
      UpperHalfPlane.I 1 hs
  · simpa [r] using smoothedKroneckerEisenstein2_slash_of_mem_GammaMN_right 7 1 hγ_mem 1 hs

end PaperLib.NumberTheory.ModularForms
