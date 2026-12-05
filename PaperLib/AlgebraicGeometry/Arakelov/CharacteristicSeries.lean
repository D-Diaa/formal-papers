/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries

import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating

/-!
# Inverse Todd Series, Equivariant Genus Calculus, and Cyclotomic Localization

Reusable characteristic power series, Gillet–Soulé genus identities, and cyclotomic localization
rings for Arakelov Riemann–Roch and arithmetic Lefschetz computations.

## Main declarations

- `PowerSeries.invTodd`, `PowerSeries.todd_mul_invTodd`, `PowerSeries.equivariantToddNegOne`,
  `PowerSeries.mu2_todd_inv_deg_le_two`.
- `AlgebraicGeometry.parityAltRatio`, `AlgebraicGeometry.sum_neg_one_pow_mul_log_sub`.
- `AlgebraicGeometry.gilletSouleRCoeff`, `AlgebraicGeometry.gilletSouleRSeries`,
  `AlgebraicGeometry.bottChernUnivToddSeries`, `AlgebraicGeometry.coeff_odd_series_mul_invTodd`,
  `AlgebraicGeometry.factorial_mul_coeff_bottChern_add_gilletSouleRSeries`.
- `AlgebraicGeometry.IsCyclotomicLocalized`, `AlgebraicGeometry.cyclotomicSubmonoid`,
  `AlgebraicGeometry.cyclotomicLocalizationLift`,
  `AlgebraicGeometry.nontrivial_adjoinRoot_cyclotomicLocalization`.
-/

@[expose] public section

open scoped Nat

namespace PowerSeries
variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The **inverse Todd formal power series** $\mathrm{Td}^{-1}(X) = (1 - e^{-X}) / X$. -/
noncomputable def invTodd : R⟦X⟧ :=
  mk fun k ↦ algebraMap ℚ R ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ))

/-- Definitional unfolding of `invTodd R` as a formal power series over `R`. -/
theorem invTodd_def :
    invTodd R = mk fun k ↦ algebraMap ℚ R ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ)) := rfl

/-- The `k`-th coefficient of `invTodd R` is $(-1)^k / (k + 1)!$ in `R`. -/
@[simp, grind =] theorem coeff_invTodd (k : ℕ) :
    coeff k (invTodd R) = algebraMap ℚ R ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ)) := coeff_mk _ _

/-- The constant term of `invTodd R` equals `1`. -/
@[simp, grind =] theorem constantCoeff_invTodd : constantCoeff (invTodd R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invTodd]; simp

/-- Degree-$1$ coefficient of `invTodd R` equals `-1 / 2`. -/
theorem coeff_one_invTodd : coeff 1 (invTodd R) = algebraMap ℚ R (-1 / 2) := by
  rw [coeff_invTodd]; norm_num [Nat.factorial]

/-- Degree-$2$ coefficient of `invTodd R` equals `1 / 6`. -/
theorem coeff_two_invTodd : coeff 2 (invTodd R) = algebraMap ℚ R (1 / 6) := by
  rw [coeff_invTodd]; norm_num [Nat.factorial]

/-- Degree-$3$ coefficient of `invTodd R` equals `-1 / 24`. -/
theorem coeff_three_invTodd : coeff 3 (invTodd R) = algebraMap ℚ R (-1 / 24) := by
  rw [coeff_invTodd]; norm_num [Nat.factorial]

/-- Degree-$4$ coefficient of `invTodd R` equals `1 / 120`. -/
theorem coeff_four_invTodd : coeff 4 (invTodd R) = algebraMap ℚ R (1 / 120) := by
  rw [coeff_invTodd]; norm_num [Nat.factorial]

/-- Functoriality of `invTodd` under `ℚ`-algebra homomorphisms. -/
theorem map_invTodd {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →ₐ[ℚ] S) :
    map (f : R →+* S) (invTodd R) = invTodd S := by ext k; simp

/-- Defining product identity `X * invTodd R = 1 - e^{-X}`. -/
theorem X_mul_invTodd : X * invTodd R = 1 - rescale (-1) (exp R) := by
  ext n; cases n with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_invTodd, map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero k),
      zero_sub, coeff_rescale, coeff_exp, ← map_one (algebraMap ℚ R), ← map_neg, ← map_pow,
      ← map_mul, ← map_neg]; congr 1; rw [pow_succ]; ring

/-- The Todd series and inverse Todd series are inverses: `Td(X) * Td⁻¹(X) = 1`. -/
theorem todd_mul_invTodd : bernoulli'PowerSeries R * invTodd R = 1 := X_mul_cancel <| by
  rw [mul_left_comm, X_mul_invTodd, TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg, mul_one]

/-- Left-inverse form `Td⁻¹(X) * Td(X) = 1`. -/
theorem invTodd_mul_todd : invTodd R * bernoulli'PowerSeries R = 1 := by
  rw [mul_comm, todd_mul_invTodd]

/-- Characterization of `invTodd R` by `X * f = 1 - e^{-X}`. -/
theorem eq_invTodd_iff {f : R⟦X⟧} : f = invTodd R ↔ X * f = 1 - rescale (-1) (exp R) :=
  ⟨fun h ↦ h ▸ X_mul_invTodd R, fun h ↦ X_mul_cancel (h.trans (X_mul_invTodd R).symm)⟩

/-- Characterization of `invTodd R` as the reciprocal of `bernoulli'PowerSeries R`. -/
theorem eq_invTodd_iff_mul_todd {f : R⟦X⟧} : f = invTodd R ↔ bernoulli'PowerSeries R * f = 1 :=
  ⟨fun h ↦ h ▸ todd_mul_invTodd R,
    fun h ↦ by simpa [← mul_assoc, invTodd_mul_todd] using congrArg (invTodd R * ·) h⟩

/-- `invTodd R` is a unit in `R⟦X⟧`. -/
theorem isUnit_invTodd : IsUnit (invTodd R) := IsUnit.of_mul_eq_one _ (invTodd_mul_todd R)

/-- `bernoulli'PowerSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_bernoulli'PowerSeries : IsUnit (bernoulli'PowerSeries R) :=
  IsUnit.of_mul_eq_one (invTodd R) (todd_mul_invTodd R)

/-- The **$\mu_2$-equivariant Todd power series** $\mathrm{Td}_{-1}(X) = (1 + e^{-X})^{-1}$. -/
noncomputable def equivariantToddNegOne : R⟦X⟧ :=
  mk fun k ↦ algebraMap ℚ R ((2 ^ (k + 1) - 1) * bernoulli' (k + 1) / ((k + 1).factorial : ℚ))

/-- Definitional unfolding of `equivariantToddNegOne R` as a formal power series over `R`. -/
theorem equivariantToddNegOne_def : equivariantToddNegOne R = mk fun k ↦
    algebraMap ℚ R ((2 ^ (k + 1) - 1) * bernoulli' (k + 1) / ((k + 1).factorial : ℚ)) := rfl

/-- The `k`-th coefficient of `equivariantToddNegOne R` is
$(2^{k + 1} - 1) B'_{k + 1} / (k + 1)!$ in `R`. -/
@[simp, grind =] theorem coeff_equivariantToddNegOne (k : ℕ) : coeff k (equivariantToddNegOne R) =
    algebraMap ℚ R ((2 ^ (k + 1) - 1) * bernoulli' (k + 1) / ((k + 1).factorial : ℚ)) :=
  coeff_mk _ _

/-- The constant term of `equivariantToddNegOne R` equals `1 / 2` in `R`. -/
@[simp, grind =] theorem constantCoeff_equivariantToddNegOne :
    constantCoeff (equivariantToddNegOne R) = algebraMap ℚ R (1 / 2) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_equivariantToddNegOne]; norm_num

/-- Degree-$1$ coefficient of `equivariantToddNegOne R` equals `1 / 4`. -/
theorem coeff_one_equivariantToddNegOne :
    coeff 1 (equivariantToddNegOne R) = algebraMap ℚ R (1 / 4) := by
  rw [coeff_equivariantToddNegOne]; norm_num [Nat.factorial, bernoulli'_two]

/-- Degree-$2$ coefficient of `equivariantToddNegOne R` vanishes. -/
theorem coeff_two_equivariantToddNegOne : coeff 2 (equivariantToddNegOne R) = 0 := by
  simp [coeff_equivariantToddNegOne, bernoulli'_three]

/-- Degree-$3$ coefficient of `equivariantToddNegOne R` equals `-1 / 48`. -/
theorem coeff_three_equivariantToddNegOne :
    coeff 3 (equivariantToddNegOne R) = algebraMap ℚ R (-1 / 48) := by
  rw [coeff_equivariantToddNegOne]; norm_num [Nat.factorial, bernoulli'_four]

/-- Multiplier identity `X * Td_{-1}(X) = Td(2X) - Td(X)`. -/
theorem X_mul_equivariantToddNegOne :
    X * equivariantToddNegOne R =
      rescale 2 (bernoulli'PowerSeries R) - bernoulli'PowerSeries R := by
  ext n; cases n with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_equivariantToddNegOne, map_sub, coeff_rescale,
      TauCeti.coeff_bernoulli'PowerSeries, ← map_ofNat (algebraMap ℚ R) 2, ← map_pow, ← map_mul,
      ← map_sub]; congr 1; ring

/-- `equivariantToddNegOne R` is the reciprocal of `1 + e^{-X}`. -/
theorem equivariantToddNegOne_mul_one_add_exp_neg :
    equivariantToddNegOne R * (1 + rescale (-1) (exp R)) = 1 := by
  have hTd := TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg R
  have hTd2 : rescale 2 (bernoulli'PowerSeries R) * (1 - rescale (-2 : R) (exp R)) = 2 * X := by
    simpa [rescale_X, map_ofNat, rescale_rescale, show (-1 : R) * 2 = -2 by ring] using
      congrArg (rescale (2 : R)) hTd
  have hsq : rescale (-2 : R) (exp R) = rescale (-1) (exp R) * rescale (-1) (exp R) := by
    rw [show (-2 : R) = 2 * (-1) by ring, rescale_exp_mul_self]
  have hmul : X * (equivariantToddNegOne R * (1 + rescale (-1) (exp R))) *
      (1 - rescale (-1) (exp R)) = X * (1 - rescale (-1) (exp R)) := by
    linear_combination (1 + rescale (-1) (exp R)) * (1 - rescale (-1) (exp R)) *
      X_mul_equivariantToddNegOne R + hTd2 + rescale 2 (bernoulli'PowerSeries R) * hsq -
      (1 + rescale (-1) (exp R)) * hTd
  refine X_mul_cancel (mul_X_cancel ?_)
  linear_combination bernoulli'PowerSeries R * hmul -
    (X * (equivariantToddNegOne R * (1 + rescale (-1) (exp R))) - X) * hTd

/-- Dual equivariant $\mu_2$-Todd identity `(1 + e^X)⁻¹ * (1 + e^X) = 1`. -/
theorem rescale_neg_one_equivariantToddNegOne_mul_one_add_exp :
    rescale (-1) (equivariantToddNegOne R) * (1 + exp R) = 1 := by
  simpa [map_mul, map_add, rescale_rescale] using
    congrArg (rescale (-1)) (equivariantToddNegOne_mul_one_add_exp_neg R)

/-- `equivariantToddNegOne R` is a unit in `R⟦X⟧`. -/
theorem isUnit_equivariantToddNegOne : IsUnit (equivariantToddNegOne R) :=
  IsUnit.of_mul_eq_one _ (equivariantToddNegOne_mul_one_add_exp_neg R)

variable {R}

/-- **Degree-$\le 2$ equivariant $\mu_2$-Todd inversion** when `c ^ 3 = 0`. -/
theorem mu2_todd_inv_deg_le_two {c : R} (hc : c ^ 3 = 0) :
    (1 + (1 / 2 : ℚ) • c + (1 / 4 : ℚ) • c ^ 2) * (1 - (1 / 2 : ℚ) • c) = 1 := by
  have h1 : algebraMap ℚ R (1 / 2) * algebraMap ℚ R (1 / 2) = algebraMap ℚ R (1 / 4) := by
    rw [← map_mul]; norm_num
  simp only [Algebra.smul_def]
  linear_combination -(c ^ 2) * h1 - (algebraMap ℚ R (1 / 4) * algebraMap ℚ R (1 / 2)) * hc

/-- Normalized degree-$\le 2$ equivariant $\mu_2$ denominator identity when `c ^ 3 = 0`. -/
theorem mu2_inv_one_add_exp_deg_le_two {c : R} (hc : c ^ 3 = 0) :
    ((2 : R) * (1 + (1 / 2 : ℚ) • c + (1 / 4 : ℚ) • c ^ 2)) *
      ((1 / 2 : ℚ) • (1 : R) - (1 / 4 : ℚ) • c) = 1 := by
  have h : (2 : R) * ((1 / 2 : ℚ) • (1 : R) - (1 / 4 : ℚ) • c) = 1 - (1 / 2 : ℚ) • c := by
    simp only [Algebra.smul_def, mul_one, mul_sub, ← mul_assoc]
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, ← map_mul]; norm_num
  rw [mul_comm (2 : R), mul_assoc, h, mu2_todd_inv_deg_le_two hc]

end PowerSeries

/-! ### Part 2: Parity Double-Factorial Ratio and Alternating Logarithm Sums -/

namespace AlgebraicGeometry

/-- The **parity alternating double-factorial ratio** $g‼ / (g - 1)‼ \in \mathbb{Q}_{>0}$. -/
def parityAltRatio (g : ℕ) : ℚ := (g‼ : ℚ) / ((g - 1)‼ : ℚ)

/-- Definitional unfolding of `parityAltRatio g` as $g‼ / (g - 1)‼$ in `ℚ`. -/
theorem parityAltRatio_def (g : ℕ) : parityAltRatio g = (g‼ : ℚ) / ((g - 1)‼ : ℚ) := rfl

/-- Evaluation of `parityAltRatio` at `0`: `parityAltRatio 0 = 1`. -/
@[simp, grind =] theorem parityAltRatio_zero : parityAltRatio 0 = 1 := by
  norm_num [parityAltRatio_def]

/-- Evaluation of `parityAltRatio` at `1`: `parityAltRatio 1 = 1`. -/
@[simp, grind =] theorem parityAltRatio_one : parityAltRatio 1 = 1 := by
  norm_num [parityAltRatio_def]

/-- Positivity of `parityAltRatio g` for every `g : ℕ`. -/
theorem parityAltRatio_pos (g : ℕ) : 0 < parityAltRatio g :=
  div_pos (Nat.cast_pos.mpr g.doubleFactorial_pos) (Nat.cast_pos.mpr (g - 1).doubleFactorial_pos)

/-- Nonvanishing of `parityAltRatio g` for every `g : ℕ`. -/
theorem parityAltRatio_ne_zero (g : ℕ) : parityAltRatio g ≠ 0 := (parityAltRatio_pos g).ne'

/-- One-step recurrence `parityAltRatio (g + 1) = (g + 1) / parityAltRatio g`. -/
theorem parityAltRatio_succ (g : ℕ) : parityAltRatio (g + 1) = (g + 1 : ℚ) / parityAltRatio g := by
  cases g with
  | zero => simp
  | succ m =>
    rw [parityAltRatio_def, parityAltRatio_def, Nat.add_sub_cancel, Nat.add_sub_cancel,
      Nat.doubleFactorial_add_two]; push_cast
    have : ((m + 1)‼ : ℚ) ≠ 0 ∧ (m‼ : ℚ) ≠ 0 := ⟨by positivity, by positivity⟩; field_simp; ring

/-- Two-step recurrence `parityAltRatio (g + 2) = ((g + 2) / (g + 1)) * parityAltRatio g`. -/
theorem parityAltRatio_add_two (g : ℕ) :
    parityAltRatio (g + 2) = ((g + 2 : ℚ) / (g + 1 : ℚ)) * parityAltRatio g := by
  rw [parityAltRatio_succ, parityAltRatio_succ]
  have : (parityAltRatio g : ℚ) ≠ 0 ∧ (g + 1 : ℚ) ≠ 0 := ⟨parityAltRatio_ne_zero g, by positivity⟩
  field_simp; push_cast; ring

/-- Evaluation of `parityAltRatio` at `2`: `parityAltRatio 2 = 2`. -/
@[simp] theorem parityAltRatio_two : parityAltRatio 2 = 2 := by
  rw [parityAltRatio_succ, parityAltRatio_one]; norm_num

/-- Evaluation of `parityAltRatio` at `3`: `parityAltRatio 3 = 3 / 2`. -/
@[simp] theorem parityAltRatio_three : parityAltRatio 3 = 3 / 2 := by
  rw [parityAltRatio_succ, parityAltRatio_two]; norm_num

/-- Evaluation of `parityAltRatio` at `4`: `parityAltRatio 4 = 8 / 3`. -/
@[simp] theorem parityAltRatio_four : parityAltRatio 4 = 8 / 3 := by
  rw [parityAltRatio_succ, parityAltRatio_three]; norm_num

/-- **Exact alternating logarithm identity**: $\sum_{k<g} (-1)^k \log(g-k) = \log(g‼/(g-1)‼)$. -/
theorem sum_neg_one_pow_mul_log_sub (g : ℕ) :
    ∑ k ∈ Finset.range g, (-1 : ℝ) ^ k * Real.log (g - k : ℝ) = Real.log (parityAltRatio g) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ', show (∑ k ∈ Finset.range g,
        (-1 : ℝ) ^ (k + 1) * Real.log (((g + 1 : ℕ) : ℝ) - (k + 1 : ℕ))) =
        -∑ k ∈ Finset.range g, (-1 : ℝ) ^ k * Real.log (g - k : ℝ) from by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', neg_mul, one_mul, neg_mul,
        show ((g + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = (g : ℝ) - (k : ℝ) by push_cast; ring],
      ih, parityAltRatio_succ, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
      Real.log_div (by positivity) (Rat.cast_ne_zero.mpr (parityAltRatio_ne_zero g))]
    simp; ring

/-! ### Part 3: Gillet–Soulé $R$-Genus and Bott–Chern Projective Integral Identities -/

private lemma algebraMap_rat_real (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl

/-- The $(2k + 1)$-th Taylor coefficient of the **Gillet–Soulé $R$-series**. -/
noncomputable def gilletSouleRCoeff (k : ℕ) : ℝ :=
  (2 * (deriv riemannZeta (-(2 * k + 1 : ℂ))).re +
    (riemannZeta (-(2 * k + 1 : ℂ))).re * (harmonic (2 * k + 1) : ℝ)) /
    ((2 * k + 1).factorial : ℝ)

/-- Definitional unfolding of the $(2k + 1)$-th Gillet–Soulé coefficient `gilletSouleRCoeff k`. -/
theorem gilletSouleRCoeff_def (k : ℕ) : gilletSouleRCoeff k =
    (2 * (deriv riemannZeta (-(2 * k + 1 : ℂ))).re +
      (riemannZeta (-(2 * k + 1 : ℂ))).re * (harmonic (2 * k + 1) : ℝ)) /
      ((2 * k + 1).factorial : ℝ) := rfl

/-- The **Gillet–Soulé $R$-genus formal power series** over `ℝ`. -/
noncomputable def gilletSouleRSeries : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ if Odd m then gilletSouleRCoeff (m / 2) else 0

/-- Definitional unfolding of `gilletSouleRSeries` as an odd formal power series over `ℝ`. -/
theorem gilletSouleRSeries_def : gilletSouleRSeries =
    PowerSeries.mk fun m ↦ if Odd m then gilletSouleRCoeff (m / 2) else 0 := rfl

/-- The `m`-th coefficient of `gilletSouleRSeries` is `gilletSouleRCoeff (m / 2)` for odd `m` and
`0` for even `m`. -/
@[simp, grind =] theorem coeff_gilletSouleRSeries (m : ℕ) :
    PowerSeries.coeff m gilletSouleRSeries = if Odd m then gilletSouleRCoeff (m / 2) else 0 :=
  PowerSeries.coeff_mk _ _

/-- The constant term of `gilletSouleRSeries` vanishes. -/
@[simp, grind =] theorem constantCoeff_gilletSouleRSeries :
    PowerSeries.constantCoeff gilletSouleRSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_gilletSouleRSeries]; simp

/-- Odd-degree coefficient evaluation of `gilletSouleRSeries`. -/
theorem coeff_two_mul_add_one_gilletSouleRSeries (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) gilletSouleRSeries = gilletSouleRCoeff k := by
  rw [coeff_gilletSouleRSeries]; simp [Nat.mul_add_div]

/-- Even-degree coefficients of `gilletSouleRSeries` vanish. -/
theorem coeff_gilletSouleRSeries_of_even {m : ℕ} (hm : Even m) :
    PowerSeries.coeff m gilletSouleRSeries = 0 := by
  rw [coeff_gilletSouleRSeries]; simp [Nat.not_odd_iff_even.mpr hm]

/-- The Gillet–Soulé $R$-series is odd: `R(-X) = -R(X)`. -/
theorem rescale_neg_one_gilletSouleRSeries :
    PowerSeries.rescale (-1) gilletSouleRSeries = -gilletSouleRSeries := by
  ext m; simp only [PowerSeries.coeff_rescale, map_neg, coeff_gilletSouleRSeries]
  split_ifs with hm <;> [rw [hm.neg_one_pow, neg_one_mul]; simp]

/-- The **universal Bott–Chern Todd series** on projective space. -/
noncomputable def bottChernUnivToddSeries (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.mk fun m ↦
    algebraMap ℚ R ((-1 : ℚ) ^ m * bernoulli (m + 1) * harmonic m / ((m + 1).factorial : ℚ))

/-- Definitional unfolding of `bottChernUnivToddSeries R` as a formal power series over `R`. -/
theorem bottChernUnivToddSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    bottChernUnivToddSeries R = PowerSeries.mk fun m ↦ algebraMap ℚ R
      ((-1 : ℚ) ^ m * bernoulli (m + 1) * harmonic m / ((m + 1).factorial : ℚ)) := rfl

/-- The `m`-th coefficient of `bottChernUnivToddSeries R` is
$(-1)^m B_{m + 1} H_m / (m + 1)!$ in `R`. -/
@[simp, grind =] theorem coeff_bottChernUnivToddSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (m : ℕ) : PowerSeries.coeff m (bottChernUnivToddSeries R) = algebraMap ℚ R
      ((-1 : ℚ) ^ m * bernoulli (m + 1) * harmonic m / ((m + 1).factorial : ℚ)) :=
  PowerSeries.coeff_mk _ _

/-- Even-degree coefficients of `bottChernUnivToddSeries R` vanish. -/
theorem coeff_bottChernUnivToddSeries_of_even {R : Type*} [CommRing R] [Algebra ℚ R]
    {m : ℕ} (hm : Even m) : PowerSeries.coeff m (bottChernUnivToddSeries R) = 0 := by
  rw [coeff_bottChernUnivToddSeries]
  rcases eq_or_ne m 0 with rfl | _
  · simp [harmonic_zero]
  · obtain ⟨k, rfl⟩ := hm
    simp [bernoulli_eq_zero_of_odd ⟨k, by omega⟩ (show 1 < k + k + 1 by omega)]

/-- The constant term of `bottChernUnivToddSeries R` vanishes. -/
@[simp, grind =] theorem constantCoeff_bottChernUnivToddSeries (R : Type*) [CommRing R]
    [Algebra ℚ R] : PowerSeries.constantCoeff (bottChernUnivToddSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_bottChernUnivToddSeries_of_even ⟨0, rfl⟩

/-- Real identification of odd coefficients of `bottChernUnivToddSeries ℝ` via `riemannZeta`. -/
theorem coeff_two_mul_add_one_bottChernUnivToddSeries_real (p : ℕ) :
    PowerSeries.coeff (2 * p + 1) (bottChernUnivToddSeries ℝ) =
      (riemannZeta (-(2 * p + 1 : ℂ))).re * (harmonic (2 * p + 1) : ℝ) /
        ((2 * p + 1).factorial : ℝ) := by
  have hzeta :
      (riemannZeta (-(2 * p + 1 : ℂ))).re = -(bernoulli (2 * p + 2) : ℝ) / (2 * p + 2) := by
    rw [show (-(2 * (p : ℂ) + 1)) = -1 - 2 * (p : ℂ) by ring]
    exact riemannZeta_neg_two_mul_sub_one_re p
  rw [coeff_bottChernUnivToddSeries, hzeta,
    show (-1 : ℚ) ^ (2 * p + 1) = -1 by rw [pow_add, pow_mul]; norm_num, algebraMap_rat_real]
  push_cast; rw [show (2 * p + 2 : ℕ) = (2 * p + 1) + 1 by omega, Nat.factorial_succ]; push_cast
  have : (2 * (p : ℝ) + 1 + 1) ≠ 0 ∧ ((2 * p + 1).factorial : ℝ) ≠ 0 :=
    ⟨by positivity, by positivity⟩; field_simp; ring

/-- Master coefficient formula for `invTodd R * f` when all even coefficients of `f` vanish. -/
theorem coeff_odd_series_mul_invTodd {R : Type*} [CommRing R] [Algebra ℚ R] {f : PowerSeries R}
    (hf : ∀ m : ℕ, Even m → PowerSeries.coeff m f = 0) (g : ℕ) :
    PowerSeries.coeff (g - 1) (PowerSeries.invTodd R * f) =
      (-1 : R) ^ g * ∑ k ∈ Finset.range (g / 2),
        algebraMap ℚ R (((g - 2 * k - 1).factorial : ℚ)⁻¹) * PowerSeries.coeff (2 * k + 1) f := by
  by_cases hg : g < 2
  · rw [show g - 1 = 0 by omega, show g / 2 = 0 by omega, Finset.range_zero, Finset.sum_empty,
      mul_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      show PowerSeries.constantCoeff f = 0 from by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hf 0 ⟨0, rfl⟩, mul_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ g)
    rw [show m + 2 - 1 = m + 1 from rfl, mul_comm (PowerSeries.invTodd R) f, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_filter_of_ne (p := Odd)
        fun x _ hx ↦ by_contra fun hne ↦ hx (by rw [hf x (Nat.not_odd_iff_even.mp hne), zero_mul]),
      Finset.mul_sum]; symm
    refine Finset.sum_bij (fun k _ ↦ 2 * k + 1)
      (fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), ⟨k, rfl⟩⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun x hx ↦ let ⟨hx1, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hx
        ⟨k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hx1; omega), hk.symm⟩)
      fun k hk ↦ ?_
    have := Finset.mem_range.mp hk
    rw [PowerSeries.coeff_invTodd, show m + 1 - (2 * k + 1) + 1 = m + 2 - 2 * k - 1 by omega,
      div_eq_mul_inv, map_mul, map_pow, map_neg, map_one,
      show (-1 : R) ^ (m + 2) = (-1 : R) ^ (m + 1 - (2 * k + 1)) from by
        rw [show m + 2 = (m + 1 - (2 * k + 1)) + 2 * (k + 1) by omega, pow_add, pow_mul]
        norm_num]; ring

private lemma factorial_mul_coeff_odd_series_mul_invTodd {f : PowerSeries ℝ}
    (hf : ∀ m : ℕ, Even m → PowerSeries.coeff m f = 0) {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) f = c k / ((2 * k + 1).factorial : ℝ)) (g : ℕ) :
    (g.factorial : ℝ) * PowerSeries.coeff (g - 1) (PowerSeries.invTodd ℝ * f) =
      (-1 : ℝ) ^ g * ∑ k ∈ Finset.range (g / 2), (Nat.choose g (2 * k + 1) : ℝ) * c k := by
  rw [coeff_odd_series_mul_invTodd hf g, mul_left_comm, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hj : 2 * k + 1 ≤ g := by have := Finset.mem_range.mp hk; omega
  have hcast : (Nat.choose g (2 * k + 1) : ℝ) = (g.factorial : ℝ) /
      (((2 * k + 1).factorial : ℝ) * ((g - (2 * k + 1)).factorial : ℝ)) := by
    rw [Nat.choose_eq_factorial_div_factorial hj,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hj) (by positivity), Nat.cast_mul]
  have : ((2 * k + 1).factorial : ℝ) ≠ 0 ∧ ((g - (2 * k + 1)).factorial : ℝ) ≠ 0 :=
    ⟨by positivity, by positivity⟩
  rw [hc k, algebraMap_rat_real, Rat.cast_inv, Rat.cast_natCast, hcast,
    show g - 2 * k - 1 = g - (2 * k + 1) by omega]; field_simp

/-- **Gillet–Soulé $R$-genus projective integral identity**. -/
theorem factorial_mul_coeff_neg_invTodd_mul_gilletSouleRSeries (g : ℕ) :
    (g.factorial : ℝ) * PowerSeries.coeff (g - 1) (-PowerSeries.invTodd ℝ * gilletSouleRSeries) =
      -(-1 : ℝ) ^ g * ∑ k ∈ Finset.range (g / 2), (Nat.choose g (2 * k + 1) : ℝ) *
        (2 * (deriv riemannZeta (-(2 * k + 1 : ℂ))).re +
          (riemannZeta (-(2 * k + 1 : ℂ))).re * (harmonic (2 * k + 1) : ℝ)) := by
  rw [neg_mul, map_neg, mul_neg, factorial_mul_coeff_odd_series_mul_invTodd
    (fun _ hm ↦ coeff_gilletSouleRSeries_of_even hm)
    (fun k ↦ by rw [coeff_two_mul_add_one_gilletSouleRSeries, gilletSouleRCoeff_def]) g]; ring

/-- **Bott–Chern universal sequence projective integral identity**. -/
theorem factorial_mul_coeff_invTodd_mul_bottChernUnivToddSeries (g : ℕ) :
    (g.factorial : ℝ) *
        PowerSeries.coeff (g - 1) (PowerSeries.invTodd ℝ * bottChernUnivToddSeries ℝ) =
      (-1 : ℝ) ^ g * ∑ p ∈ Finset.range (g / 2), (Nat.choose g (2 * p + 1) : ℝ) *
        ((riemannZeta (-(2 * p + 1 : ℂ))).re * (harmonic (2 * p + 1) : ℝ)) :=
  factorial_mul_coeff_odd_series_mul_invTodd (fun _ hm ↦ coeff_bottChernUnivToddSeries_of_even hm)
    coeff_two_mul_add_one_bottChernUnivToddSeries_real g

/-- **Combined Bott–Chern and Gillet–Soulé projective integral identity**. -/
theorem factorial_mul_coeff_bottChern_add_gilletSouleRSeries (g : ℕ) :
    -(g.factorial : ℝ) *
          PowerSeries.coeff (g - 1) (PowerSeries.invTodd ℝ * bottChernUnivToddSeries ℝ) +
        (g.factorial : ℝ) *
          PowerSeries.coeff (g - 1) (-PowerSeries.invTodd ℝ * gilletSouleRSeries) =
      -2 * (-1 : ℝ) ^ g * ∑ k ∈ Finset.range (g / 2), (Nat.choose g (2 * k + 1) : ℝ) *
        ((deriv riemannZeta (-(2 * k + 1 : ℂ))).re +
          (riemannZeta (-(2 * k + 1 : ℂ))).re * (harmonic (2 * k + 1) : ℝ)) := by
  rw [neg_mul, factorial_mul_coeff_invTodd_mul_bottChernUnivToddSeries g,
    factorial_mul_coeff_neg_invTodd_mul_gilletSouleRSeries g, ← neg_mul, ← mul_add,
    ← Finset.sum_add_distrib, show (-2 : ℝ) * (-1) ^ g = -(-1 : ℝ) ^ g * 2 by ring,
    mul_assoc (-(-1 : ℝ) ^ g) 2]
  conv_rhs => rw [Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Part 4: Cyclotomic Localization of Commutative Rings -/

/-- A commutative ring `R` is **cyclotomically localized** of order `n` at `t : R` if `t ^ n = 1`
and `1 - t ^ k` is a unit in `R` for every `0 < k < n`. -/
def IsCyclotomicLocalized (R : Type*) [CommRing R] (n : ℕ) (t : R) : Prop :=
  t ^ n = 1 ∧ ∀ k : ℕ, 0 < k → k < n → IsUnit (1 - t ^ k)

/-- Definitional equality unfolding `IsCyclotomicLocalized R n t`. -/
theorem isCyclotomicLocalized_def (R : Type*) [CommRing R] (n : ℕ) (t : R) :
    IsCyclotomicLocalized R n t = (t ^ n = 1 ∧ ∀ k : ℕ, 0 < k → k < n → IsUnit (1 - t ^ k)) := rfl

/-- Characterization of `IsCyclotomicLocalized R n t` as `t ^ n = 1` together with invertibility
of `1 - t ^ k` for all `0 < k < n`. -/
@[simp, grind =] theorem isCyclotomicLocalized_iff (R : Type*) [CommRing R] (n : ℕ) (t : R) :
    IsCyclotomicLocalized R n t ↔ t ^ n = 1 ∧ ∀ k : ℕ, 0 < k → k < n → IsUnit (1 - t ^ k) := Iff.rfl

section CyclotomicProps
variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} {t : R}

/-- Extraction of the root-of-unity relation `t ^ n = 1` from `IsCyclotomicLocalized R n t`. -/
theorem IsCyclotomicLocalized.pow_eq_one (ht : IsCyclotomicLocalized R n t) : t ^ n = 1 := ht.1

/-- Extraction of invertibility of `1 - t ^ k` for `0 < k < n`. -/
theorem IsCyclotomicLocalized.isUnit_one_sub_pow (ht : IsCyclotomicLocalized R n t) {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) : IsUnit (1 - t ^ k) := ht.2 k hk0 hkn

/-- Invertibility of `t ^ k - 1` for `0 < k < n`. -/
theorem IsCyclotomicLocalized.isUnit_pow_sub_one (ht : IsCyclotomicLocalized R n t) {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) : IsUnit (t ^ k - 1) := by
  rw [← IsUnit.neg_iff, neg_sub]; exact ht.isUnit_one_sub_pow hk0 hkn

/-- Whenever `0 < n`, `t` in a cyclotomically localized ring is itself a unit. -/
theorem IsCyclotomicLocalized.isUnit (ht : IsCyclotomicLocalized R n t) (hn : 0 < n) : IsUnit t :=
  IsUnit.of_mul_eq_one (t ^ (n - 1)) <| by rw [← pow_succ', Nat.sub_add_cancel hn, ht.pow_eq_one]

/-- For `n > 0`, `1 - t ^ k` is a unit whenever `¬ n ∣ k`. -/
theorem IsCyclotomicLocalized.isUnit_one_sub_pow_of_not_dvd (ht : IsCyclotomicLocalized R n t)
    (hn : 0 < n) {k : ℕ} (hk : ¬ n ∣ k) : IsUnit (1 - t ^ k) := by
  rw [show t ^ k = t ^ (k % n) from by
    conv_lhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, ht.pow_eq_one, one_pow, one_mul]]
  exact ht.isUnit_one_sub_pow (Nat.pos_of_ne_zero fun h ↦ hk (Nat.dvd_of_mod_eq_zero h))
    (Nat.mod_lt k hn)

/-- Ring homomorphisms preserve `IsCyclotomicLocalized`. -/
theorem IsCyclotomicLocalized.map (ht : IsCyclotomicLocalized R n t) (f : R →+* S) :
    IsCyclotomicLocalized S n (f t) :=
  ⟨by rw [← map_pow, ht.pow_eq_one, map_one], fun k hk0 hkn ↦ by
    rw [← map_pow, ← map_one f, ← map_sub]; exact (ht.isUnit_one_sub_pow hk0 hkn).map f⟩

/-- Ring isomorphisms reflect and preserve `IsCyclotomicLocalized`. -/
theorem RingEquiv.isCyclotomicLocalized_iff (e : R ≃+* S) (n : ℕ) (t : R) :
    IsCyclotomicLocalized S n (e t) ↔ IsCyclotomicLocalized R n t :=
  ⟨fun h ↦ by simpa using h.map (e.symm : S →+* R), fun h ↦ h.map (e : R →+* S)⟩

/-- **Nilpotent-perturbed cyclotomic denominator invertibility**: `1 - t ^ k - x` is a unit. -/
theorem IsCyclotomicLocalized.isUnit_one_sub_pow_sub (ht : IsCyclotomicLocalized R n t) {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) {x : R} (hx : IsNilpotent x) : IsUnit (1 - t ^ k - x) := by
  rw [sub_eq_add_neg]; exact hx.neg.isUnit_add_left_of_commute (ht.isUnit_one_sub_pow hk0 hkn)
    (Commute.all _ _)

/-- **Equivariant Koszul denominator invertibility**: `1 - t ^ k * (1 + x)` is a unit. -/
theorem IsCyclotomicLocalized.isUnit_one_sub_pow_mul_one_add (ht : IsCyclotomicLocalized R n t)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) {x : R} (hx : IsNilpotent x) :
    IsUnit (1 - t ^ k * (1 + x)) := by
  rw [show 1 - t ^ k * (1 + x) = 1 - t ^ k - t ^ k * x by ring]
  exact ht.isUnit_one_sub_pow_sub hk0 hkn ((Commute.all (t ^ k) x).isNilpotent_mul_left hx)

/-- **Split equivariant Thom class invertibility**. -/
theorem IsCyclotomicLocalized.isUnit_prod_one_sub_pow_mul_one_add {ι : Type*}
    (ht : IsCyclotomicLocalized R n t) (s : Finset ι) {k : ι → ℕ} {x : ι → R}
    (hk : ∀ i ∈ s, 0 < k i ∧ k i < n) (hx : ∀ i ∈ s, IsNilpotent (x i)) :
    IsUnit (∏ i ∈ s, (1 - t ^ k i * (1 + x i))) :=
  IsUnit.prod_iff.mpr fun i hi ↦ ht.isUnit_one_sub_pow_mul_one_add (hk i hi).1 (hk i hi).2 (hx i hi)

end CyclotomicProps

/-- Multiplicative submonoid generated by `{1 - t ^ k | 0 < k < n}`. -/
def cyclotomicSubmonoid (R : Type*) [CommRing R] (n : ℕ) (t : R) : Submonoid R :=
  Submonoid.closure ((fun k : ℕ ↦ 1 - t ^ k) '' Set.Ioo 0 n)

/-- Definitional unfolding of `cyclotomicSubmonoid R n t` as the submonoid generated by
`{1 - t ^ k | 0 < k < n}`. -/
theorem cyclotomicSubmonoid_def (R : Type*) [CommRing R] (n : ℕ) (t : R) :
    cyclotomicSubmonoid R n t = Submonoid.closure ((fun k : ℕ ↦ 1 - t ^ k) '' Set.Ioo 0 n) := rfl

/-- Membership of each generator `1 - t ^ k` (`0 < k < n`) in `cyclotomicSubmonoid R n t`. -/
theorem one_sub_pow_mem_cyclotomicSubmonoid {R : Type*} [CommRing R] (n : ℕ) (t : R) {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) : 1 - t ^ k ∈ cyclotomicSubmonoid R n t :=
  Submonoid.subset_closure ⟨k, ⟨hk0, hkn⟩, rfl⟩

/-- Localizing `t` with `t ^ n = 1` at `cyclotomicSubmonoid R n t` is cyclotomically localized. -/
theorem isCyclotomicLocalized_localization {R : Type*} [CommRing R] {n : ℕ} {t : R}
    (ht : t ^ n = 1) :
    IsCyclotomicLocalized (Localization (cyclotomicSubmonoid R n t)) n (algebraMap R _ t) :=
  ⟨by rw [← map_pow, ht, map_one], fun k hk0 hkn ↦ by
    rw [← map_pow, ← map_one (algebraMap R (Localization (cyclotomicSubmonoid R n t))), ← map_sub]
    exact IsLocalization.map_units _ ⟨1 - t ^ k, one_sub_pow_mem_cyclotomicSubmonoid n t hk0 hkn⟩⟩

/-- Universal ring homomorphism out of `Localization (cyclotomicSubmonoid R n t)`. -/
noncomputable def cyclotomicLocalizationLift {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    {t : R} (f : R →+* S) (hf : IsCyclotomicLocalized S n (f t)) :
    Localization (cyclotomicSubmonoid R n t) →+* S :=
  IsLocalization.lift (M := cyclotomicSubmonoid R n t) (g := f) fun ⟨_, hy⟩ ↦ by
    induction hy using Submonoid.closure_induction with
    | mem z hz => rcases hz with ⟨k, ⟨hk0, hkn⟩, rfl⟩
                  rw [map_sub, map_one, map_pow]; exact hf.isUnit_one_sub_pow hk0 hkn
    | one => simp
    | mul _ _ _ _ ha hb => rw [map_mul]; exact ha.mul hb

/-- Universal compatibility of `cyclotomicLocalizationLift f hf` with the localization map
`algebraMap R (Localization (cyclotomicSubmonoid R n t))`. -/
@[simp] theorem cyclotomicLocalizationLift_algebraMap {R S : Type*} [CommRing R] [CommRing S]
    {n : ℕ} {t : R} (f : R →+* S) (hf : IsCyclotomicLocalized S n (f t)) (r : R) :
    cyclotomicLocalizationLift f hf (algebraMap R _ r) = f r := IsLocalization.lift_eq _ r

/-- **Complex root-of-unity witness**: `exp (2 * π * I / n)` is cyclotomically localized. -/
theorem isCyclotomicLocalized_complex_exp {n : ℕ} (hn : 0 < n) :
    IsCyclotomicLocalized ℂ n (Complex.exp (2 * Real.pi * Complex.I / n)) := by
  refine ⟨by rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
      Complex.exp_two_pi_mul_I], fun k hk0 hkn ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦
    absurd ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn.ne').mp <| by
      rw [show (2 : ℂ) * Real.pi * Complex.I * k / n = k * (2 * Real.pi * Complex.I / n) by ring,
        Complex.exp_nat_mul, h.symm]) (Nat.not_dvd_of_pos_of_lt hk0 hkn))⟩

/-- **Universal $\mu_n$ cyclotomic localization** of $\mathbb{Z}[T]/(T^n - 1)$. -/
theorem isCyclotomicLocalized_adjoinRoot_localization (n : ℕ) :
    IsCyclotomicLocalized (Localization (cyclotomicSubmonoid
      (AdjoinRoot ((Polynomial.X : Polynomial ℤ) ^ n - 1)) n
      (AdjoinRoot.root ((Polynomial.X : Polynomial ℤ) ^ n - 1)))) n
      (algebraMap _ _ (AdjoinRoot.root ((Polynomial.X : Polynomial ℤ) ^ n - 1))) :=
  isCyclotomicLocalized_localization <| by
    have h := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial ℤ) ^ n - 1)
    rwa [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, sub_eq_zero] at h

/-- When `0 < n`, the universal localized representation ring is nontrivial. -/
theorem nontrivial_adjoinRoot_cyclotomicLocalization {n : ℕ} (hn : 0 < n) :
    Nontrivial (Localization (cyclotomicSubmonoid
      (AdjoinRoot ((Polynomial.X : Polynomial ℤ) ^ n - 1)) n
      (AdjoinRoot.root ((Polynomial.X : Polynomial ℤ) ^ n - 1)))) := by
  let f : Polynomial ℤ := Polynomial.X ^ n - 1
  have hroot : Polynomial.eval₂ (Int.castRingHom ℂ)
      (Complex.exp (2 * Real.pi * Complex.I / n)) f = 0 := by
    simp [f, (isCyclotomicLocalized_complex_exp hn).pow_eq_one]
  let hlift := AdjoinRoot.lift (Int.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / n))
    hroot
  have hloc : IsCyclotomicLocalized ℂ n (hlift (AdjoinRoot.root f)) := by
    simpa [hlift, AdjoinRoot.lift_root] using isCyclotomicLocalized_complex_exp hn
  exact (cyclotomicLocalizationLift hlift hloc).domain_nontrivial

/-- **Positive rational witness at order `2`**: `ℚ` is cyclotomically localized at `-1`. -/
theorem isCyclotomicLocalized_rat_two_neg_one : IsCyclotomicLocalized ℚ 2 (-1) :=
  ⟨by norm_num, fun k hk0 hkn ↦ by rw [(by omega : k = 1)]; norm_num⟩

/-- **Negative witness over `ℤ`**: `ℤ` is not cyclotomically localized of order `2` at `-1`. -/
theorem not_isCyclotomicLocalized_int_two_neg_one : ¬ IsCyclotomicLocalized ℤ 2 (-1) := by
  intro h
  have hu : IsUnit (2 : ℤ) := by simpa using h.isUnit_one_sub_pow (k := 1) (by omega) (by omega)
  rcases Int.isUnit_iff.mp hu with h2 | h2 <;> omega

/-- **Sharpness witness at `n = 0`**: `0 < n` is necessary in `IsCyclotomicLocalized.isUnit`. -/
theorem exists_isCyclotomicLocalized_zero_root : IsCyclotomicLocalized ℚ 0 0 :=
  ⟨pow_zero 0, fun _ hk0 hkn ↦ absurd (hk0.trans hkn) (lt_irrefl 0)⟩

end AlgebraicGeometry
