/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.GeometricGrid
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Fixed-Point Iteration and Global Convergence for Geometric Grid Stretching

This module develops the nonlinear fixed-point iteration analysis for determining the exact
stretching ratio `r* > 1` of a geometrically stretched one-dimensional grid of total length `L`
partitioned into `n` cells with initial cell width `dx`. All results are proved under standard
Lean axioms.

1. **Fixed-point map and derivative analysis**: the stretching fixed-point map
   `geomStretchMap L dx n r = ((L / dx) * (r - 1) + 1) ^ (1 / n)` and its derivative
   `geomStretchDeriv`, exact fixed-point equivalence `geomStretchMap_eq_self_iff`, strict
   monotonicity of the map and strict antitonicity of its derivative on `[1, ∞)`, and the
   closed-form derivative `g'(r*) = n⁻¹ ∑_{j=0}^{n-1} (r*⁻¹)^j ∈ (0, 1)` at `r*` versus
   `g'(1) = L / (n * dx) > 1` at `r = 1`.
2. **Global monotone convergence and sharpness**: monotone trapping on both `(1, r*)` and
   `(r*, ∞)`, global convergence `tendsto_iterate_geomStretchMap` from every initial guess
   `r₀ > 1`, quantitative geometric convergence rate on `[r*, ∞)`, and a concrete two-cell
   sharpness example at `(n, L, dx, r*) = (2, 3, 1, 2)` where `g'(11 / 10) > 1` yet the iterates
   still converge globally to `2`.

## Main definitions

* `NumericalAnalysis.geomStretchMap`: fixed-point map
  `r ↦ ((L / dx) * (r - 1) + 1) ^ ((n : ℝ)⁻¹)`.
* `NumericalAnalysis.geomStretchDeriv`: closed-form derivative
  `r ↦ (L / (n * dx)) * ((L / dx) * (r - 1) + 1) ^ ((n : ℝ)⁻¹ - 1)`.

## Main results

* `NumericalAnalysis.geomStretchMap_eq_self_iff`: fixed points `r > 1` coincide with solutions
  of `geomGridLength dx r n = L`.
* `NumericalAnalysis.hasDerivAt_geomStretchMap`, `NumericalAnalysis.strictMonoOn_geomStretchMap`,
  `NumericalAnalysis.strictAntiOn_geomStretchDeriv`: differentiability, strict monotonicity of
  the map, and strict antitonicity of its derivative on `[1, ∞)`.
* `NumericalAnalysis.geomStretchDeriv_fixedPoint`,
  `NumericalAnalysis.geomStretchDeriv_fixedPoint_lt_one`,
  `NumericalAnalysis.one_lt_geomStretchDeriv_one`: contraction `0 < g'(r*) < 1` at `r*` versus
  expansion `1 < g'(1)` at `r = 1`.
* `NumericalAnalysis.lt_geomStretchMap_of_lt`, `NumericalAnalysis.geomStretchMap_lt_of_gt`,
  `NumericalAnalysis.tendsto_iterate_geomStretchMap`: monotone trapping on `(1, r*)` and
  `(r*, ∞)` and global convergence from every initial guess `r₀ > 1`.
* `NumericalAnalysis.abs_geomStretchMap_sub_le_of_ge`,
  `NumericalAnalysis.abs_iterate_geomStretchMap_sub_le_of_ge`: quantitative geometric
  contraction rate on `[r*, ∞)`.

## References

* M. Vinokur, *On one-dimensional stretching functions for finite-difference calculations*,
  Journal of Computational Physics 50 (1983), 215–234, doi:10.1016/0021-9991(83)90065-7.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  doi:10.1007/978-0-387-21738-3.
* E. Süli and D. F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University Press,
  2003, doi:10.1017/cbo9780511801181.
-/

public section

open Filter Set
open scoped Topology

namespace NumericalAnalysis

/-! ### 1. Fixed-Point Map and Derivative Analysis -/

section FixedPointConvergence

/-- Fixed-point iteration map `g(r) = ((L / dx) * (r - 1) + 1) ^ (1 / n)` for computing the
geometric grid stretching ratio. -/
@[expose] noncomputable def geomStretchMap (L dx : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ((L / dx) * (r - 1) + 1) ^ ((n : ℝ)⁻¹)

/-- Definitional unfolding of `NumericalAnalysis.geomStretchMap`. -/
theorem geomStretchMap_def (L dx : ℝ) (n : ℕ) (r : ℝ) :
    geomStretchMap L dx n r = ((L / dx) * (r - 1) + 1) ^ ((n : ℝ)⁻¹) := rfl

/-- Closed-form derivative `g'(r) = (L / (n * dx)) * ((L / dx) * (r - 1) + 1) ^ (1 / n - 1)` of
`NumericalAnalysis.geomStretchMap`. -/
@[expose] noncomputable def geomStretchDeriv (L dx : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (L / ((n : ℝ) * dx)) * ((L / dx) * (r - 1) + 1) ^ ((n : ℝ)⁻¹ - 1)

/-- Definitional unfolding of `NumericalAnalysis.geomStretchDeriv`. -/
theorem geomStretchDeriv_def (L dx : ℝ) (n : ℕ) (r : ℝ) :
    geomStretchDeriv L dx n r =
      (L / ((n : ℝ) * dx)) * ((L / dx) * (r - 1) + 1) ^ ((n : ℝ)⁻¹ - 1) := rfl

/-- Value of the stretching fixed-point map at the trivial fixed point `r = 1`. -/
@[simp, grind =]
theorem geomStretchMap_one (L dx : ℝ) (n : ℕ) : geomStretchMap L dx n 1 = 1 := by
  simp [geomStretchMap_def]

/-- Value of the stretching map derivative at `r = 1`: `g'(1) = L / (n * dx)`. -/
@[simp, grind =]
theorem geomStretchDeriv_one (L dx : ℝ) (n : ℕ) :
    geomStretchDeriv L dx n 1 = L / ((n : ℝ) * dx) := by
  simp [geomStretchDeriv_def]

/-- Positivity of the affine argument `(L / dx) * (r - 1) + 1` for `0 < dx`, `0 < L`, `1 ≤ r`. -/
private lemma stretch_arg_pos {L dx r : ℝ} (hdx : 0 < dx) (hL : 0 < L) (hr : 1 ≤ r) :
    0 < (L / dx) * (r - 1) + 1 := by
  have h1 : 0 ≤ (L / dx) * (r - 1) := mul_nonneg (div_nonneg hL.le hdx.le) (sub_nonneg.mpr hr)
  linarith

/-- Equivalence between positive `n`-th root comparison and `n`-th power comparison for `1 ≤ n`. -/
private lemma rpow_inv_nat_eq_iff {u r : ℝ} {n : ℕ} (hn : 1 ≤ n) (hu : 0 < u) (hr : 0 < r) :
    u ^ ((n : ℝ)⁻¹) = r ↔ u = r ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro h
    have hpow : (u ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) = r ^ (n : ℝ) := congrArg (· ^ (n : ℝ)) h
    rwa [← Real.rpow_mul hu.le, inv_mul_cancel₀ hn0, Real.rpow_one, Real.rpow_natCast] at hpow
  · intro h
    rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_inv_cancel₀ hn0, Real.rpow_one]

/-- Fixed-point equivalence: for `1 ≤ n`, `0 < dx`, `0 < L`, and `1 < r`, `r` is a fixed point of
`geomStretchMap L dx n` if and only if `geomGridLength dx r n = L`. -/
theorem geomStretchMap_eq_self_iff {L dx r : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hdx : 0 < dx) (hL : 0 < L) (hr : 1 < r) :
    geomStretchMap L dx n r = r ↔ geomGridLength dx r n = L := by
  have hu : 0 < (L / dx) * (r - 1) + 1 := stretch_arg_pos hdx hL hr.le
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr)
  have hdx0 : dx ≠ 0 := ne_of_gt hdx
  rw [geomStretchMap_def, rpow_inv_nat_eq_iff hn hu (lt_trans zero_lt_one hr),
    geomGridLength_eq_div dx (ne_of_gt hr)]
  constructor
  · intro h
    have h2 : L / dx = (r ^ n - 1) / (r - 1) := (eq_div_iff hsub).mpr (by linarith)
    rw [← h2, mul_div_cancel₀ _ hdx0]
  · intro h
    have h1 : (r ^ n - 1) / (r - 1) = L / dx := by rw [← h, mul_div_cancel_left₀ _ hdx0]
    linarith [(div_eq_iff hsub).mp h1]

/-- Exact derivative of `geomStretchMap L dx n` at any `r ≥ 1` for `0 < dx` and `0 < L`. -/
theorem hasDerivAt_geomStretchMap {L dx r : ℝ} (n : ℕ)
    (hdx : 0 < dx) (hL : 0 < L) (hr : 1 ≤ r) :
    HasDerivAt (geomStretchMap L dx n) (geomStretchDeriv L dx n r) r := by
  have hu : (L / dx) * (r - 1) + 1 ≠ 0 := ne_of_gt (stretch_arg_pos hdx hL hr)
  have hlin : HasDerivAt (fun x ↦ (L / dx) * (x - 1) + 1) (L / dx) r := by
    simpa [mul_one] using (((hasDerivAt_id r).sub_const 1).const_mul (L / dx)).add_const 1
  have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ ((n : ℝ)⁻¹))
      ((n : ℝ)⁻¹ * ((L / dx) * (r - 1) + 1) ^ ((n : ℝ)⁻¹ - 1)) ((L / dx) * (r - 1) + 1) :=
    Real.hasDerivAt_rpow_const (Or.inl hu)
  have hcomp := hrpow.comp r hlin
  have hfun : (fun y : ℝ ↦ y ^ ((n : ℝ)⁻¹)) ∘ (fun x ↦ (L / dx) * (x - 1) + 1) =
      geomStretchMap L dx n := rfl
  have hderiv :
      (n : ℝ)⁻¹ * ((L / dx) * (r - 1) + 1) ^ ((n : ℝ)⁻¹ - 1) * (L / dx) =
        geomStretchDeriv L dx n r := by
    rw [geomStretchDeriv_def]; ring
  rwa [hfun, hderiv] at hcomp

/-- Strict monotonicity of `geomStretchMap L dx n` on `[1, ∞)` for `1 ≤ n`, `0 < dx`, `0 < L`. -/
theorem strictMonoOn_geomStretchMap {L dx : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hdx : 0 < dx) (hL : 0 < L) :
    StrictMonoOn (geomStretchMap L dx n) (Set.Ici 1) := by
  intro a ha b _ hab
  rw [geomStretchMap_def, geomStretchMap_def]
  have hpos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlt : (L / dx) * (a - 1) + 1 < (L / dx) * (b - 1) + 1 := by
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hab 1) (div_pos hL hdx)]
  exact Real.rpow_lt_rpow (stretch_arg_pos hdx hL ha).le hlt hpos

/-- Strict antitonicity of `geomStretchDeriv L dx n` on `[1, ∞)` for `2 ≤ n`, `0 < dx`,
`0 < L`. -/
theorem strictAntiOn_geomStretchDeriv {L dx : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hL : 0 < L) :
    StrictAntiOn (geomStretchDeriv L dx n) (Set.Ici 1) := by
  intro a ha b hb hab
  rw [geomStretchDeriv_def, geomStretchDeriv_def]
  have hua : 0 < (L / dx) * (a - 1) + 1 := stretch_arg_pos hdx hL ha
  have hub : 0 < (L / dx) * (b - 1) + 1 := stretch_arg_pos hdx hL hb
  have hlt : (L / dx) * (a - 1) + 1 < (L / dx) * (b - 1) + 1 := by
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hab 1) (div_pos hL hdx)]
  have hexp_pos : 0 < 1 - (n : ℝ)⁻¹ := by
    have hinv : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hn)
    linarith
  have hrpow_pos := Real.rpow_lt_rpow hua.le hlt hexp_pos
  have hrpow_neg :
      ((L / dx) * (b - 1) + 1) ^ ((n : ℝ)⁻¹ - 1) <
        ((L / dx) * (a - 1) + 1) ^ ((n : ℝ)⁻¹ - 1) := by
    have heqa : ((L / dx) * (a - 1) + 1) ^ ((n : ℝ)⁻¹ - 1) =
        (((L / dx) * (a - 1) + 1) ^ (1 - (n : ℝ)⁻¹))⁻¹ := by
      rw [← Real.rpow_neg hua.le]; congr 1; ring
    have heqb : ((L / dx) * (b - 1) + 1) ^ ((n : ℝ)⁻¹ - 1) =
        (((L / dx) * (b - 1) + 1) ^ (1 - (n : ℝ)⁻¹))⁻¹ := by
      rw [← Real.rpow_neg hub.le]; congr 1; ring
    rw [heqa, heqb]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hua _) hrpow_pos
  exact mul_lt_mul_of_pos_left hrpow_neg
    (div_pos hL (mul_pos (Nat.cast_pos.mpr (by omega)) hdx))

/-- Exact closed-form derivative at the fixed point `r* > 1`:
`geomStretchDeriv L dx n r* = n⁻¹ * ∑ j ∈ Finset.range n, (r*⁻¹) ^ j`. -/
theorem geomStretchDeriv_fixedPoint {L dx rStar : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hr : 1 < rStar) (hL : geomGridLength dx rStar n = L) :
    geomStretchDeriv L dx n rStar = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (rStar⁻¹) ^ j := by
  have hr0 : 0 < rStar := lt_trans zero_lt_one hr
  have hr_ne0 : rStar ≠ 0 := ne_of_gt hr0
  have hr_ne1 : rStar ≠ 1 := ne_of_gt hr
  have hinv_ne1 : rStar⁻¹ ≠ 1 := fun h ↦ hr_ne1 (inv_eq_one.mp h)
  have hdx0 : dx ≠ 0 := ne_of_gt hdx
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLdx : L / dx = (rStar ^ n - 1) / (rStar - 1) := by
    rw [← hL, geomGridLength_eq_div dx hr_ne1 n, mul_div_cancel_left₀ _ hdx0]
  have harg : (L / dx) * (rStar - 1) + 1 = rStar ^ n := by
    rw [hLdx, div_mul_cancel₀ _ (sub_ne_zero.mpr hr_ne1)]; ring
  have hrpow : (rStar ^ n) ^ ((n : ℝ)⁻¹ - 1) = rStar / rStar ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    have hexp : (n : ℝ) * ((n : ℝ)⁻¹ - 1) = 1 - (n : ℝ) := by
      rw [mul_sub, mul_inv_cancel₀ hn0, mul_one]
    rw [hexp, Real.rpow_sub hr0, Real.rpow_one, Real.rpow_natCast]
  rw [geomStretchDeriv_def, harg, hrpow, geom_sum_eq hinv_ne1]
  have hL_div : L / ((n : ℝ) * dx) = (n : ℝ)⁻¹ * (L / dx) := by field_simp
  rw [hL_div, hLdx, inv_pow]
  have hr_pow0 : rStar ^ n ≠ 0 := pow_ne_zero n hr_ne0
  have hsub1 : rStar - 1 ≠ 0 := sub_ne_zero.mpr hr_ne1
  have hsub2 : rStar⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hinv_ne1
  field_simp [hr_pow0, hsub1, hsub2]
  ring

/-- Contraction bound at the fixed point `r* > 1`: `0 < geomStretchDeriv L dx n r* < 1`
whenever `2 ≤ n`, `0 < dx`, and `geomGridLength dx r* n = L`. -/
theorem geomStretchDeriv_fixedPoint_lt_one {L dx rStar : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hr : 1 < rStar) (hL : geomGridLength dx rStar n = L) :
    0 < geomStretchDeriv L dx n rStar ∧ geomStretchDeriv L dx n rStar < 1 := by
  rw [geomStretchDeriv_fixedPoint hn hdx hr hL]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinv_pos : 0 < rStar⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hr)
  have hinv_lt1 : rStar⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  refine ⟨?_, ?_⟩
  · exact mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun j _ ↦ pow_pos hinv_pos j)
      (Finset.nonempty_range_iff.mpr (by omega)))
  · have hsum_lt : ∑ j ∈ Finset.range n, (rStar⁻¹) ^ j < (n : ℝ) := by
      rw [show (n : ℝ) = ∑ _j ∈ Finset.range n, (1 : ℝ) by simp]
      refine Finset.sum_lt_sum (fun j _ ↦ pow_le_one₀ hinv_pos.le hinv_lt1.le) ?_
      refine ⟨1, Finset.mem_range.mpr (by omega), by simpa using hinv_lt1⟩
    have hmul := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hn_pos)
    rwa [inv_mul_cancel₀ (ne_of_gt hn_pos)] at hmul

/-- Expansion at the trivial fixed point `r = 1`: whenever `1 ≤ n`, `0 < dx`, and `n * dx < L`,
`1 < geomStretchDeriv L dx n 1`, demonstrating that uniform global contractivity `|g'(r)| < 1`
fails near `r = 1`. -/
theorem one_lt_geomStretchDeriv_one {L dx : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hdx : 0 < dx) (hL : (n : ℝ) * dx < L) :
    1 < geomStretchDeriv L dx n 1 := by
  rw [geomStretchDeriv_one]
  exact (one_lt_div (mul_pos (Nat.cast_pos.mpr (by omega)) hdx)).mpr hL

/-! ### 2. Monotone Trapping, Global Convergence, and Sharpness Witness -/

/-- Helper: `L` is strictly positive whenever `L = geomGridLength dx r* n` with `1 ≤ n`,
`0 < dx`, and `1 < r*`. -/
private lemma length_pos_of_fixedPoint {L dx rStar : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hdx : 0 < dx) (hr : 1 < rStar) (hL : geomGridLength dx rStar n = L) :
    0 < L := by
  rw [← hL]
  exact geomGridLength_pos hdx (by linarith) hn

/-- Monotone trapping on `(1, r*)`: if `1 < r < r*`, then `r < geomStretchMap L dx n r < r*`. -/
theorem lt_geomStretchMap_of_lt {L dx rStar r : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hrStar : 1 < rStar)
    (hL : geomGridLength dx rStar n = L) (hr1 : 1 < r) (hrr : r < rStar) :
    r < geomStretchMap L dx n r ∧ geomStretchMap L dx n r < rStar := by
  have hn1 : 1 ≤ n := by omega
  have hLpos : 0 < L := length_pos_of_fixedPoint hn1 hdx hrStar hL
  have hfix : geomStretchMap L dx n rStar = rStar :=
    (geomStretchMap_eq_self_iff hn1 hdx hLpos hrStar).mpr hL
  refine ⟨?_, ?_⟩
  · have hsum_lt := strictMonoOn_geomRatioSum hn
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hrr
    have hlen_lt : geomGridLength dx r n < L := by
      rw [← hL, geomGridLength_def, geomGridLength_def]
      exact mul_lt_mul_of_pos_left hsum_lt hdx
    rw [geomGridLength_eq_div dx (ne_of_gt hr1)] at hlen_lt
    have hdiv_lt : (r ^ n - 1) / (r - 1) < L / dx := lt_of_mul_lt_mul_left
      (by simpa [mul_div_cancel₀ _ (ne_of_gt hdx)] using hlen_lt) hdx.le
    have hpow_lt : r ^ n < (L / dx) * (r - 1) + 1 := by
      linarith [(div_lt_iff₀ (sub_pos.mpr hr1)).mp hdiv_lt]
    have hr0 : 0 < r := lt_trans zero_lt_one hr1
    have hlt := Real.rpow_lt_rpow (pow_nonneg hr0.le n) hpow_lt
      (inv_pos.mpr (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hlt
  · rw [← hfix]
    exact strictMonoOn_geomStretchMap hn1 hdx hLpos
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hrr

/-- Monotone trapping on `(r*, ∞)`: if `r* < r`, then `r* < geomStretchMap L dx n r < r`. -/
theorem geomStretchMap_lt_of_gt {L dx rStar r : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hrStar : 1 < rStar)
    (hL : geomGridLength dx rStar n = L) (hrr : rStar < r) :
    rStar < geomStretchMap L dx n r ∧ geomStretchMap L dx n r < r := by
  have hn1 : 1 ≤ n := by omega
  have hLpos : 0 < L := length_pos_of_fixedPoint hn1 hdx hrStar hL
  have hr1 : 1 < r := lt_trans hrStar hrr
  have hfix : geomStretchMap L dx n rStar = rStar :=
    (geomStretchMap_eq_self_iff hn1 hdx hLpos hrStar).mpr hL
  refine ⟨?_, ?_⟩
  · rw [← hfix]
    exact strictMonoOn_geomStretchMap hn1 hdx hLpos
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hrr
  · have hsum_lt := strictMonoOn_geomRatioSum hn
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hrr
    have hlen_lt : L < geomGridLength dx r n := by
      rw [← hL, geomGridLength_def, geomGridLength_def]
      exact mul_lt_mul_of_pos_left hsum_lt hdx
    rw [geomGridLength_eq_div dx (ne_of_gt hr1)] at hlen_lt
    have hdiv_lt : L / dx < (r ^ n - 1) / (r - 1) := lt_of_mul_lt_mul_left
      (by simpa [mul_div_cancel₀ _ (ne_of_gt hdx)] using hlen_lt) hdx.le
    have hpow_lt : (L / dx) * (r - 1) + 1 < r ^ n := by
      linarith [(lt_div_iff₀ (sub_pos.mpr hr1)).mp hdiv_lt]
    have hr0 : 0 < r := lt_trans zero_lt_one hr1
    have hlt := Real.rpow_lt_rpow (stretch_arg_pos hdx hLpos hr1.le).le hpow_lt
      (inv_pos.mpr (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hlt

/-- Helper: any limit `a > 1` of the fixed-point iteration `g^[k] r₀` must equal `r*`. -/
private lemma eq_fixedPoint_of_tendsto {L dx rStar r₀ a : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hrStar : 1 < rStar)
    (hL : geomGridLength dx rStar n = L) (ha : 1 < a)
    (hlim : Filter.Tendsto (fun k ↦ (geomStretchMap L dx n)^[k] r₀) Filter.atTop (nhds a)) :
    a = rStar := by
  have hn1 : 1 ≤ n := by omega
  have hLpos : 0 < L := length_pos_of_fixedPoint hn1 hdx hrStar hL
  have hg_lim := (hasDerivAt_geomStretchMap n hdx hLpos ha.le).continuousAt.tendsto.comp hlim
  have hshift :
      Filter.Tendsto (fun k ↦ geomStretchMap L dx n ((geomStretchMap L dx n)^[k] r₀))
        Filter.atTop (nhds a) := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr hlim
    simpa only [Function.iterate_succ_apply'] using h
  have haL := (geomStretchMap_eq_self_iff hn1 hdx hLpos ha).mp (tendsto_nhds_unique hg_lim hshift)
  have hsum_eq : geomRatioSum n a = geomRatioSum n rStar := by
    have hlen : dx * geomRatioSum n a = dx * geomRatioSum n rStar := by
      rw [← geomGridLength_def, ← geomGridLength_def, haL, hL]
    exact mul_left_cancel₀ (ne_of_gt hdx) hlen
  exact (strictMonoOn_geomRatioSum hn).injOn
    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hsum_eq

/-- Global convergence of the fixed-point iteration `r_{k+1} = geomStretchMap L dx n r_k` to `r*`
from every initial guess `r₀ > 1`, without requiring global contractivity on `(1, ∞)`. -/
theorem tendsto_iterate_geomStretchMap {L dx rStar r₀ : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hrStar : 1 < rStar)
    (hL : geomGridLength dx rStar n = L) (hr₀ : 1 < r₀) :
    Filter.Tendsto (fun k ↦ (geomStretchMap L dx n)^[k] r₀) Filter.atTop (nhds rStar) := by
  have hn1 : 1 ≤ n := by omega
  have hLpos : 0 < L := length_pos_of_fixedPoint hn1 hdx hrStar hL
  set g := geomStretchMap L dx n
  rcases lt_trichotomy r₀ rStar with hlt | heq | hgt
  · -- Case 1: `1 < r₀ < r*`, iterates increase monotonically to `r*`
    have htrap : ∀ k : ℕ, 1 < g^[k] r₀ ∧ g^[k] r₀ < rStar := by
      intro k
      induction k with
      | zero => exact ⟨hr₀, hlt⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hstep := lt_geomStretchMap_of_lt hn hdx hrStar hL ih.1 ih.2
        exact ⟨lt_trans ih.1 hstep.1, hstep.2⟩
    have hmono : Monotone (fun k ↦ g^[k] r₀) := monotone_nat_of_le_succ fun k ↦ by
      rw [Function.iterate_succ_apply']
      exact (lt_geomStretchMap_of_lt hn hdx hrStar hL (htrap k).1 (htrap k).2).1.le
    have hbdd : BddAbove (Set.range fun k ↦ g^[k] r₀) :=
      ⟨rStar, by rintro _ ⟨k, rfl⟩; exact (htrap k).2.le⟩
    have hlim := tendsto_atTop_ciSup hmono hbdd
    have ha_gt : 1 < ⨆ k, g^[k] r₀ := lt_of_lt_of_le hr₀ (le_ciSup hbdd 0)
    rwa [eq_fixedPoint_of_tendsto hn hdx hrStar hL ha_gt hlim] at hlim
  · -- Case 2: `r₀ = r*`, iterates are constant
    have hfix : g rStar = rStar := (geomStretchMap_eq_self_iff hn1 hdx hLpos hrStar).mpr hL
    have hconst : (fun k ↦ g^[k] r₀) = fun _ ↦ rStar := by
      ext k; rw [heq]; exact Function.iterate_fixed hfix k
    rw [hconst]; exact tendsto_const_nhds
  · -- Case 3: `r* < r₀`, iterates decrease monotonically to `r*`
    have htrap : ∀ k : ℕ, rStar < g^[k] r₀ := by
      intro k
      induction k with
      | zero => exact hgt
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (geomStretchMap_lt_of_gt hn hdx hrStar hL ih).1
    have hanti : Antitone (fun k ↦ g^[k] r₀) := antitone_nat_of_succ_le fun k ↦ by
      rw [Function.iterate_succ_apply']
      exact (geomStretchMap_lt_of_gt hn hdx hrStar hL (htrap k)).2.le
    have hbdd : BddBelow (Set.range fun k ↦ g^[k] r₀) :=
      ⟨rStar, by rintro _ ⟨k, rfl⟩; exact (htrap k).le⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    have ha_gt : 1 < ⨅ k, g^[k] r₀ := lt_of_lt_of_le hrStar (le_ciInf fun k ↦ (htrap k).le)
    rwa [eq_fixedPoint_of_tendsto hn hdx hrStar hL ha_gt hlim] at hlim

/-- One-step contraction bound on `[r*, ∞)`: for `r* ≤ r`,
`|geomStretchMap L dx n r - r*| ≤ geomStretchDeriv L dx n r* * |r - r*|`. -/
theorem abs_geomStretchMap_sub_le_of_ge {L dx rStar r : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hrStar : 1 < rStar)
    (hL : geomGridLength dx rStar n = L) (hge : rStar ≤ r) :
    |geomStretchMap L dx n r - rStar| ≤ geomStretchDeriv L dx n rStar * |r - rStar| := by
  have hn1 : 1 ≤ n := by omega
  have hLpos : 0 < L := length_pos_of_fixedPoint hn1 hdx hrStar hL
  have hfix : geomStretchMap L dx n rStar = rStar :=
    (geomStretchMap_eq_self_iff hn1 hdx hLpos hrStar).mpr hL
  rcases eq_or_lt_of_le hge with rfl | hgt
  · simp [hfix]
  · have hcont : ContinuousOn (geomStretchMap L dx n) (Set.Icc rStar r) := fun x hx ↦
      (hasDerivAt_geomStretchMap n hdx hLpos (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo rStar r,
        HasDerivAt (geomStretchMap L dx n) (geomStretchDeriv L dx n x) x := fun x hx ↦
      hasDerivAt_geomStretchMap n hdx hLpos (by linarith [hx.1])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (geomStretchMap L dx n)
      (geomStretchDeriv L dx n) hgt hcont hdiff
    have hderiv_lt := strictAntiOn_geomStretchDeriv hn hdx hLpos
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith [hc.1])) hc.1
    have hgr_gt := (geomStretchMap_lt_of_gt hn hdx hrStar hL hgt).1
    have hsub_pos : 0 < r - rStar := sub_pos.mpr hgt
    have heq : geomStretchMap L dx n r - rStar = geomStretchDeriv L dx n c * (r - rStar) := by
      have h1 := (eq_div_iff (ne_of_gt hsub_pos)).mp hslope
      rw [hfix] at h1; linarith
    rw [abs_of_pos (sub_pos.mpr hgr_gt), abs_of_pos hsub_pos, heq]
    exact mul_le_mul_of_nonneg_right hderiv_lt.le hsub_pos.le

/-- Quantitative geometric convergence rate on `[r*, ∞)`: for every `r₀ ≥ r*` and every `k : ℕ`,
`|(geomStretchMap L dx n)^[k] r₀ - r*| ≤ (geomStretchDeriv L dx n r*) ^ k * |r₀ - r*|`. -/
theorem abs_iterate_geomStretchMap_sub_le_of_ge {L dx rStar r₀ : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hrStar : 1 < rStar)
    (hL : geomGridLength dx rStar n = L) (hge : rStar ≤ r₀) (k : ℕ) :
    |(geomStretchMap L dx n)^[k] r₀ - rStar| ≤
      (geomStretchDeriv L dx n rStar) ^ k * |r₀ - rStar| := by
  have hn1 : 1 ≤ n := by omega
  have hLpos : 0 < L := length_pos_of_fixedPoint hn1 hdx hrStar hL
  have hfix : geomStretchMap L dx n rStar = rStar :=
    (geomStretchMap_eq_self_iff hn1 hdx hLpos hrStar).mpr hL
  have hderiv_nonneg : 0 ≤ geomStretchDeriv L dx n rStar :=
    (geomStretchDeriv_fixedPoint_lt_one hn hdx hrStar hL).1.le
  have hge_iter : ∀ m : ℕ, rStar ≤ (geomStretchMap L dx n)^[m] r₀ := by
    intro m
    induction m with
    | zero => exact hge
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← hfix]
      exact (strictMonoOn_geomStretchMap hn1 hdx hLpos).monotoneOn
        (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) ih
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      |geomStretchMap L dx n ((geomStretchMap L dx n)^[k] r₀) - rStar|
          ≤ geomStretchDeriv L dx n rStar * |(geomStretchMap L dx n)^[k] r₀ - rStar| :=
            abs_geomStretchMap_sub_le_of_ge hn hdx hrStar hL (hge_iter k)
      _ ≤ geomStretchDeriv L dx n rStar *
            ((geomStretchDeriv L dx n rStar) ^ k * |r₀ - rStar|) :=
          mul_le_mul_of_nonneg_left ih hderiv_nonneg
      _ = (geomStretchDeriv L dx n rStar) ^ (k + 1) * |r₀ - rStar| := by
          rw [pow_succ']; ring

/-- Concrete two-cell witness: `geomGridLength 1 2 2 = 3`, so `r* = 2` is the exact stretching
ratio for `n = 2`, `L = 3`, `dx = 1`. -/
theorem geomGridLength_two_witness : geomGridLength 1 2 2 = 3 := by
  rw [geomGridLength_eq_div 1 (by norm_num : (2 : ℝ) ≠ 1) 2]
  norm_num

/-- At the concrete fixed point `(n, L, dx, r*) = (2, 3, 1, 2)`, the derivative equals
`geomStretchDeriv 3 1 2 2 = 3 / 4 < 1`. -/
theorem geomStretchDeriv_two_witness :
    geomStretchDeriv 3 1 2 2 = 3 / 4 ∧ geomStretchDeriv 3 1 2 2 < 1 := by
  have hval : geomStretchDeriv 3 1 2 2 = 3 / 4 := by
    rw [geomStretchDeriv_fixedPoint (by norm_num) (by norm_num) (by norm_num)
      geomGridLength_two_witness]
    norm_num [Finset.sum_range_succ]
  exact ⟨hval, by linarith⟩

/-- Sharpness witness for failure of global contractivity near `r = 1`: for `(n, L, dx) = (2, 3, 1)`
at `r = 11 / 10 > 1`, `1 < geomStretchDeriv 3 1 2 (11 / 10)`. -/
theorem one_lt_geomStretchDeriv_two_near_one :
    1 < geomStretchDeriv 3 1 2 (11 / 10) := by
  rw [geomStretchDeriv_def]
  have harg : (3 / 1 : ℝ) * (11 / 10 - 1) + 1 = 13 / 10 := by norm_num
  have hexp : ((2 : ℕ) : ℝ)⁻¹ - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [harg, hexp, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have hsqrt_pos : 0 < Real.sqrt (13 / 10) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt (13 / 10) < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcoeff : (3 : ℝ) / (((2 : ℕ) : ℝ) * 1) = 3 / 2 := by norm_num
  rw [hcoeff, ← div_eq_mul_inv, one_lt_div hsqrt_pos]
  exact hsqrt_lt

/-- Even starting at `r₀ = 11 / 10 > 1` where `geomStretchDeriv 3 1 2 (11 / 10) > 1`, the
fixed-point iteration for `(n, L, dx) = (2, 3, 1)` converges globally to `r* = 2`. -/
theorem tendsto_iterate_geomStretchMap_two_witness :
    Filter.Tendsto (fun k ↦ (geomStretchMap 3 1 2)^[k] (11 / 10)) Filter.atTop (nhds 2) :=
  tendsto_iterate_geomStretchMap (by norm_num) (by norm_num) (by norm_num)
    geomGridLength_two_witness (by norm_num)

end FixedPointConvergence

end NumericalAnalysis
