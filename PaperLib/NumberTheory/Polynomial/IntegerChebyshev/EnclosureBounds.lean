module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
public import PaperLib.NumberTheory.Polynomial.IntegerChebyshev.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Interval Enclosures, Calibration Upper Bounds, and the Hilbert–Gorshkov–Aparicio Lower Bound

This module establishes the general polynomial interval enclosure inequalities and concrete unit
interval bounds for the integer Chebyshev constant
`PaperLib.IntegerChebyshev.integerChebyshevConstant`:

1. **Monotone root-product and coefficient-discrepancy interval enclosures**: upper bounds on
   `‖R.eval (w : ℂ)‖` across `w ∈ Set.Icc (t - H) (t + H)` in terms of products of shifted root
   distances `‖(t : ℂ) - ρ‖ + H`, together with a triangle-inequality perturbation bound
   `PaperLib.IntegerChebyshev.coeffDiscrepancyBound` for approximate root factorizations on
   `Set.Icc (t - H) (t + H) ∩ Set.Icc (-r) r`.
2. **Single- and two-factor calibration upper bounds**: exact evaluation of the uniform norms of
   `X(1 - X)` and `X^2(1 - X)^2(2X - 1)` on `Set.Icc 0 1`, yielding
   `integerChebyshevConstant (Set.Icc 0 1) ≤ 1 / 2` and
   `integerChebyshevConstant (Set.Icc 0 1) ≤ (Real.sqrt 5)⁻¹`.
3. **Hilbert–Gorshkov–Aparicio endpoint lower bound**: the Blaschke–Joukowsky and maximum modulus
   principle proof that `(Real.sqrt 2 - 1) ^ n ≤ intPolySupNorm (Set.Icc 0 1) P` for every nonzero
   `P : ℤ[X]` of degree at most `n` (`1 ≤ n`), whence
   `Real.sqrt 2 - 1 ≤ integerChebyshevConstant (Set.Icc 0 1)`.

## Main declarations

* `PaperLib.IntegerChebyshev.norm_eval_prod_sub_le_of_mem_Icc`,
  `PaperLib.IntegerChebyshev.norm_eval_split_le_of_mem_Icc`,
  `PaperLib.IntegerChebyshev.norm_eval_complex_le_of_mem_Icc`,
  `PaperLib.IntegerChebyshev.abs_eval_real_le_of_mem_Icc`: monotone root-product interval
  enclosures for split, complex, and real polynomials on `Set.Icc (t - H) (t + H)`.
* `PaperLib.IntegerChebyshev.coeffDiscrepancyBound`,
  `PaperLib.IntegerChebyshev.norm_eval_sub_le_coeffDiscrepancyBound`,
  `PaperLib.IntegerChebyshev.norm_eval_le_approx_prod_add_coeffDiscrepancyBound`:
  coefficient-discrepancy perturbation bounds for approximate linear factorizations.
* `PaperLib.IntegerChebyshev.intPolySupNorm_unitInterval_quadFoldPoly`,
  `PaperLib.IntegerChebyshev.integerChebyshevConstant_unitInterval_le_one_half`: degree-`2` upper
  bound `t_ℤ([0, 1]) ≤ 1 / 2`.
* `PaperLib.IntegerChebyshev.degreeFiveAuxPoly`,
  `PaperLib.IntegerChebyshev.intPolySupNorm_unitInterval_degreeFiveAuxPoly`,
  `PaperLib.IntegerChebyshev.integerChebyshevConstant_unitInterval_le_inv_sqrt_five`: degree-`5`
  upper bound `t_ℤ([0, 1]) ≤ 1 / √5`.
* `PaperLib.IntegerChebyshev.sqrt_two_sub_one_pow_le_intPolySupNorm_unitInterval`,
  `PaperLib.IntegerChebyshev.sqrt_two_sub_one_le_integerChebyshevConstant_unitInterval`: the
  unconditional Hilbert–Gorshkov–Aparicio lower bound `√2 - 1 ≤ t_ℤ([0, 1])`.

## Formalization notes

None.
-/

public section

open scoped Polynomial

namespace PaperLib.IntegerChebyshev

/-! ### Monotone Root-Product & Coefficient-Discrepancy Interval Enclosures -/

private lemma multiset_prod_norm_sub_le (roots : Multiset ℂ) {t H w : ℝ} (hH : 0 ≤ H)
    (hw_dist : ‖(w : ℂ) - (t : ℂ)‖ ≤ H) :
    (roots.map (fun ρ ↦ ‖(w : ℂ) - ρ‖)).prod ≤
      (roots.map (fun ρ ↦ ‖(t : ℂ) - ρ‖ + H)).prod := by
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons ρ s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hρ : ‖(w : ℂ) - ρ‖ ≤ ‖(t : ℂ) - ρ‖ + H := by
      have htri : ‖(w : ℂ) - ρ‖ ≤ ‖(t : ℂ) - ρ‖ + ‖(w : ℂ) - (t : ℂ)‖ := by
        simpa [sub_add_sub_cancel'] using norm_add_le ((t : ℂ) - ρ) ((w : ℂ) - (t : ℂ))
      linarith
    have hs_nonneg : 0 ≤ (s.map (fun z ↦ ‖(w : ℂ) - z‖)).prod :=
      Multiset.prod_nonneg (by simp)
    exact mul_le_mul hρ ih hs_nonneg (add_nonneg (norm_nonneg _) hH)

private lemma complex_norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ ↦ ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z t ih => simp [ih]

/-- **Root-product interval enclosure**: for any `a : ℂ`, root multiset `roots : Multiset ℂ`,
midpoint `t : ℝ`, half-width `0 ≤ H`, and `w ∈ Set.Icc (t - H) (t + H)`, evaluating
`C a * ∏_{ρ ∈ roots} (X - C ρ)` at `(w : ℂ)` is bounded in modulus by
`‖a‖ * ∏_{ρ ∈ roots} (‖(t : ℂ) - ρ‖ + H)`. -/
theorem norm_eval_prod_sub_le_of_mem_Icc {a : ℂ} (roots : Multiset ℂ) {t H w : ℝ} (hH : 0 ≤ H)
    (hw : w ∈ Set.Icc (t - H) (t + H)) :
    ‖(Polynomial.C a * (roots.map (fun ρ ↦ Polynomial.X - Polynomial.C ρ)).prod).eval (w : ℂ)‖ ≤
      ‖a‖ * (roots.map (fun ρ ↦ ‖(t : ℂ) - ρ‖ + H)).prod := by
  have hw_dist : ‖(w : ℂ) - (t : ℂ)‖ ≤ H := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map,
    norm_mul, complex_norm_multiset_prod, Multiset.map_map]
  have heval_map :
      (roots.map ((fun z : ℂ ↦ ‖z‖) ∘ Polynomial.eval (w : ℂ) ∘
        fun ρ ↦ Polynomial.X - Polynomial.C ρ)) =
        roots.map (fun ρ ↦ ‖(w : ℂ) - ρ‖) := by
    refine Multiset.map_congr rfl fun ρ _ ↦ ?_
    simp
  rw [heval_map]
  exact mul_le_mul_of_nonneg_left (multiset_prod_norm_sub_le roots hH hw_dist) (norm_nonneg a)

/-- **Split complex polynomial interval enclosure**: if `R : ℂ[X]` splits and
`w ∈ Set.Icc (t - H) (t + H)` with `0 ≤ H`, then
`‖R.eval (w : ℂ)‖ ≤ ‖R.leadingCoeff‖ * (R.roots.map (fun ρ ↦ ‖(t : ℂ) - ρ‖ + H)).prod`. -/
theorem norm_eval_split_le_of_mem_Icc {R : ℂ[X]} (hR : R.Splits) {t H w : ℝ} (hH : 0 ≤ H)
    (hw : w ∈ Set.Icc (t - H) (t + H)) :
    ‖R.eval (w : ℂ)‖ ≤ ‖R.leadingCoeff‖ * (R.roots.map (fun ρ ↦ ‖(t : ℂ) - ρ‖ + H)).prod := by
  conv_lhs => rw [hR.eq_prod_roots]
  exact norm_eval_prod_sub_le_of_mem_Icc R.roots hH hw

/-- **Unconditional complex polynomial interval enclosure**: for every `R : ℂ[X]` and
`w ∈ Set.Icc (t - H) (t + H)` with `0 ≤ H`,
`‖R.eval (w : ℂ)‖ ≤ ‖R.leadingCoeff‖ * (R.roots.map (fun ρ ↦ ‖(t : ℂ) - ρ‖ + H)).prod`. -/
theorem norm_eval_complex_le_of_mem_Icc (R : ℂ[X]) {t H w : ℝ} (hH : 0 ≤ H)
    (hw : w ∈ Set.Icc (t - H) (t + H)) :
    ‖R.eval (w : ℂ)‖ ≤ ‖R.leadingCoeff‖ * (R.roots.map (fun ρ ↦ ‖(t : ℂ) - ρ‖ + H)).prod :=
  norm_eval_split_le_of_mem_Icc (IsAlgClosed.splits R) hH hw

/-- **Real polynomial interval enclosure via complex roots**: for every `R : ℝ[X]` and
`w ∈ Set.Icc (t - H) (t + H)` with `0 ≤ H`, `|R.eval w|` is bounded above by
`|R.leadingCoeff| * ((R.map (algebraMap ℝ ℂ)).roots.map (fun ρ ↦ ‖(t : ℂ) - ρ‖ + H)).prod`. -/
theorem abs_eval_real_le_of_mem_Icc (R : ℝ[X]) {t H w : ℝ} (hH : 0 ≤ H)
    (hw : w ∈ Set.Icc (t - H) (t + H)) :
    |R.eval w| ≤
      |R.leadingCoeff| *
        ((R.map (algebraMap ℝ ℂ)).roots.map (fun ρ ↦ ‖(t : ℂ) - ρ‖ + H)).prod := by
  set RC : ℂ[X] := R.map (algebraMap ℝ ℂ)
  have heval : RC.eval (w : ℂ) = ((R.eval w : ℝ) : ℂ) := by
    change (R.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ w) = algebraMap ℝ ℂ (R.eval w)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have hlc : RC.leadingCoeff = (R.leadingCoeff : ℂ) :=
    Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective R
  have hbound := norm_eval_complex_le_of_mem_Icc RC hH hw
  rwa [heval, hlc, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at hbound

/-- Radial `ℓ¹` coefficient-discrepancy bound `∑_{k=0}^N ‖R_k - Rtilde_k‖ r^k` between two complex
polynomials `R, Rtilde : ℂ[X]` at radius `r : ℝ`, where `N = max R.natDegree Rtilde.natDegree`. -/
noncomputable def coeffDiscrepancyBound (R Rtilde : ℂ[X]) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (max R.natDegree Rtilde.natDegree + 1),
    ‖R.coeff k - Rtilde.coeff k‖ * r ^ k

/-- Definitional unfolding of `PaperLib.IntegerChebyshev.coeffDiscrepancyBound`. -/
theorem coeffDiscrepancyBound_def (R Rtilde : ℂ[X]) (r : ℝ) :
    coeffDiscrepancyBound R Rtilde r =
      ∑ k ∈ Finset.range (max R.natDegree Rtilde.natDegree + 1),
        ‖R.coeff k - Rtilde.coeff k‖ * r ^ k := by
  rfl

/-- `coeffDiscrepancyBound R Rtilde r` is nonnegative whenever `0 ≤ r`. -/
theorem coeffDiscrepancyBound_nonneg (R Rtilde : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ coeffDiscrepancyBound R Rtilde r :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr k)

/-- For `0 ≤ r` and `‖z‖ ≤ r`, `‖R.eval z - Rtilde.eval z‖ ≤ coeffDiscrepancyBound R Rtilde r`. -/
theorem norm_eval_sub_le_coeffDiscrepancyBound (R Rtilde : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) {z : ℂ}
    (hz : ‖z‖ ≤ r) :
    ‖R.eval z - Rtilde.eval z‖ ≤ coeffDiscrepancyBound R Rtilde r := by
  rcases eq_or_ne R Rtilde with rfl | _
  · simpa using coeffDiscrepancyBound_nonneg R R hr
  · set N : ℕ := max R.natDegree Rtilde.natDegree
    have hdeg_lt : (R - Rtilde).natDegree < N + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_sub_le R Rtilde)
    have heval : R.eval z - Rtilde.eval z =
        ∑ k ∈ Finset.range (N + 1), (R.coeff k - Rtilde.coeff k) * z ^ k := by
      rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range' hdeg_lt]
      simp
    rw [heval, coeffDiscrepancyBound_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _)

/-- **Perturbed root-product interval enclosure**: for any `R : ℂ[X]`, approximate leading
coefficient `a : ℂ`, approximate root multiset `approxRoots : Multiset ℂ`, `0 ≤ H`, `0 ≤ r`, and
`w ∈ Set.Icc (t - H) (t + H)` with `|w| ≤ r`, `‖R.eval (w : ℂ)‖` is bounded by the root-product
bound of `C a * ∏ (X - C ρ)` plus its `coeffDiscrepancyBound` against `R` at radius `r`. -/
theorem norm_eval_le_approx_prod_add_coeffDiscrepancyBound (R : ℂ[X]) (a : ℂ)
    (approxRoots : Multiset ℂ) {t H r w : ℝ} (hH : 0 ≤ H) (hr : 0 ≤ r)
    (hw : w ∈ Set.Icc (t - H) (t + H)) (hwr : |w| ≤ r) :
    ‖R.eval (w : ℂ)‖ ≤
      ‖a‖ * (approxRoots.map (fun ρ ↦ ‖(t : ℂ) - ρ‖ + H)).prod +
        coeffDiscrepancyBound R
          (Polynomial.C a * (approxRoots.map (fun ρ ↦ Polynomial.X - Polynomial.C ρ)).prod) r := by
  set Rtilde : ℂ[X] :=
    Polynomial.C a * (approxRoots.map (fun ρ ↦ Polynomial.X - Polynomial.C ρ)).prod
  have hsplit : R.eval (w : ℂ) = Rtilde.eval (w : ℂ) + (R.eval (w : ℂ) - Rtilde.eval (w : ℂ)) := by
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_eval_prod_sub_le_of_mem_Icc approxRoots hH hw
  · exact norm_eval_sub_le_coeffDiscrepancyBound R Rtilde hr
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hwr)

/-! ### Single- and Two-Factor Calibration Upper Bounds -/

/-- The uniform supremum norm of `quadFoldPoly = X(1 - X)` on `[0, 1]` equals `1 / 4`. -/
theorem intPolySupNorm_unitInterval_quadFoldPoly :
    intPolySupNorm (Set.Icc 0 1) quadFoldPoly = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · refine intPolySupNorm_le (by norm_num) fun x hx ↦ ?_
    rw [eval_map_quadFoldPoly, abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
    nlinarith [sq_nonneg (x - 1 / 2)]
  · have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hle := abs_eval_le_intPolySupNorm isCompact_Icc quadFoldPoly hmem
    rw [eval_map_quadFoldPoly] at hle
    norm_num at hle
    exact hle

/-- The square root of `intPolySupNorm (Set.Icc 0 1) quadFoldPoly` equals `1 / 2`. -/
theorem rpow_half_intPolySupNorm_unitInterval_quadFoldPoly :
    (intPolySupNorm (Set.Icc 0 1) quadFoldPoly) ^ ((2 : ℝ)⁻¹) = 1 / 2 := by
  rw [intPolySupNorm_unitInterval_quadFoldPoly,
    show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- **Degree-`2` upper bound**: `integerChebyshevConstant (Set.Icc 0 1) ≤ 1 / 2`. -/
theorem integerChebyshevConstant_unitInterval_le_one_half :
    integerChebyshevConstant (Set.Icc 0 1) ≤ 1 / 2 := by
  have hne_zero : quadFoldPoly ≠ 0 := by
    intro h0
    have hlc := leadingCoeff_quadFoldPoly
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    norm_num at hlc
  rw [← rpow_half_intPolySupNorm_unitInterval_quadFoldPoly]
  exact integerChebyshevConstant_le_rpow_intPolySupNorm isCompact_Icc
    (Set.nonempty_Icc.mpr zero_le_one) hne_zero (n := 2) (by norm_num)
    (by rw [natDegree_quadFoldPoly])

/-- The auxiliary degree-`5` integer polynomial `P₂(X) = X^2 (1 - X)^2 (2X - 1) ∈ ℤ[X]`. -/
noncomputable def degreeFiveAuxPoly : ℤ[X] :=
  Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 * (2 * Polynomial.X - 1)

/-- Definitional unfolding of `PaperLib.IntegerChebyshev.degreeFiveAuxPoly`. -/
theorem degreeFiveAuxPoly_def :
    degreeFiveAuxPoly = Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 * (2 * Polynomial.X - 1) := by
  rfl

@[simp, grind =]
theorem natDegree_degreeFiveAuxPoly : degreeFiveAuxPoly.natDegree = 5 := by
  rw [degreeFiveAuxPoly_def]
  compute_degree!

/-- `degreeFiveAuxPoly` is nonzero in `ℤ[X]`. -/
theorem degreeFiveAuxPoly_ne_zero : degreeFiveAuxPoly ≠ 0 := by
  intro h0
  have hdeg := congrArg Polynomial.natDegree h0
  simp at hdeg

/-- The uniform supremum norm of `degreeFiveAuxPoly = X^2(1 - X)^2(2X - 1)` on `[0, 1]` equals
`(Real.sqrt 5)⁻¹ ^ 5`. -/
theorem intPolySupNorm_unitInterval_degreeFiveAuxPoly :
    intPolySupNorm (Set.Icc 0 1) degreeFiveAuxPoly = (Real.sqrt 5)⁻¹ ^ 5 := by
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrhs_nonneg : 0 ≤ (Real.sqrt 5)⁻¹ ^ 5 := by positivity
  have hrhs_sq : ((Real.sqrt 5)⁻¹ ^ 5) ^ 2 = (1 : ℝ) / 5 ^ 5 := by
    calc ((Real.sqrt 5)⁻¹ ^ 5) ^ 2
        = ((Real.sqrt 5)⁻¹ ^ 2) ^ 5 := pow_right_comm (Real.sqrt 5)⁻¹ 5 2
      _ = (Real.sqrt 5 ^ 2)⁻¹ ^ 5 := by rw [inv_pow]
      _ = (1 : ℝ) / 5 ^ 5 := by rw [hs5_sq]; norm_num
  have heval_P2 : ∀ x : ℝ, (degreeFiveAuxPoly.map (algebraMap ℤ ℝ)).eval x =
      x ^ 2 * (1 - x) ^ 2 * (2 * x - 1) := fun x ↦ by
    simp [degreeFiveAuxPoly_def]
  refine le_antisymm ?_ ?_
  · refine intPolySupNorm_le hrhs_nonneg fun x hx ↦ ?_
    rw [heval_P2]
    set w : ℝ := x * (1 - x) with hw_def
    have hw_nonneg : 0 ≤ w := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have hsq_eq : |x ^ 2 * (1 - x) ^ 2 * (2 * x - 1)| ^ 2 = w ^ 4 * (1 - 4 * w) := by
      rw [sq_abs, hw_def]
      ring
    have hamgm : w ^ 4 * (1 - 4 * w) ≤ (1 : ℝ) / 5 ^ 5 := by
      have hdiff : (1 : ℝ) / 5 ^ 5 - w ^ 4 * (1 - 4 * w) =
          (5 * w - 1) ^ 2 * (500 * w ^ 3 + 75 * w ^ 2 + 10 * w + 1) / 3125 := by
        ring
      have hpos : 0 ≤ (5 * w - 1) ^ 2 * (500 * w ^ 3 + 75 * w ^ 2 + 10 * w + 1) / 3125 := by
        positivity
      linarith [hdiff, hpos]
    have hsq_le : |x ^ 2 * (1 - x) ^ 2 * (2 * x - 1)| ^ 2 ≤ ((Real.sqrt 5)⁻¹ ^ 5) ^ 2 := by
      rwa [hsq_eq, hrhs_sq]
    exact nonneg_le_nonneg_of_sq_le_sq hrhs_nonneg (by rwa [← sq, ← sq])
  · set x₀ : ℝ := (5 - Real.sqrt 5) / 10 with hx₀_def
    have hs5_gt2 : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hs5_lt3 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hx₀_mem : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx₀_def], by linarith [hx₀_def]⟩
    have hle := abs_eval_le_intPolySupNorm isCompact_Icc degreeFiveAuxPoly hx₀_mem
    rw [heval_P2] at hle
    have hw₀ : x₀ * (1 - x₀) = 1 / 5 := by
      rw [hx₀_def]
      nlinarith [hs5_sq]
    have h2x₀ : 2 * x₀ - 1 = -(Real.sqrt 5)⁻¹ := by
      have hne : Real.sqrt 5 ≠ 0 := hs5_pos.ne'
      rw [hx₀_def]
      field_simp [hne]
      nlinarith [hs5_sq]
    have hval : x₀ ^ 2 * (1 - x₀) ^ 2 * (2 * x₀ - 1) = -((Real.sqrt 5)⁻¹ ^ 5) := by
      have hne : Real.sqrt 5 ≠ 0 := hs5_pos.ne'
      calc x₀ ^ 2 * (1 - x₀) ^ 2 * (2 * x₀ - 1)
          = (x₀ * (1 - x₀)) ^ 2 * (2 * x₀ - 1) := by ring
        _ = (1 / 5 : ℝ) ^ 2 * -(Real.sqrt 5)⁻¹ := by rw [hw₀, h2x₀]
        _ = -((Real.sqrt 5)⁻¹ ^ 5) := by
            field_simp [hne]
            nlinarith [hs5_sq]
    rwa [hval, abs_neg, abs_of_nonneg hrhs_nonneg] at hle

/-- The fifth root of `intPolySupNorm (Set.Icc 0 1) degreeFiveAuxPoly` equals `(Real.sqrt 5)⁻¹`. -/
theorem rpow_fifth_intPolySupNorm_unitInterval_degreeFiveAuxPoly :
    (intPolySupNorm (Set.Icc 0 1) degreeFiveAuxPoly) ^ ((5 : ℝ)⁻¹) = (Real.sqrt 5)⁻¹ := by
  have hnonneg : 0 ≤ (Real.sqrt 5)⁻¹ := by positivity
  rw [intPolySupNorm_unitInterval_degreeFiveAuxPoly, ← Real.rpow_natCast,
    ← Real.rpow_mul hnonneg]
  norm_num

/-- **Degree-`5` upper bound**: `integerChebyshevConstant (Set.Icc 0 1) ≤ (Real.sqrt 5)⁻¹`. -/
theorem integerChebyshevConstant_unitInterval_le_inv_sqrt_five :
    integerChebyshevConstant (Set.Icc 0 1) ≤ (Real.sqrt 5)⁻¹ := by
  rw [← rpow_fifth_intPolySupNorm_unitInterval_degreeFiveAuxPoly]
  exact integerChebyshevConstant_le_rpow_intPolySupNorm isCompact_Icc
    (Set.nonempty_Icc.mpr zero_le_one) degreeFiveAuxPoly_ne_zero (n := 5) (by norm_num)
    (by rw [natDegree_degreeFiveAuxPoly])

/-! ### Hilbert–Gorshkov–Aparicio Endpoint Lower Bound -/

private lemma exists_factor_zero_one_roots {P : ℤ[X]} (hP : P ≠ 0) :
    ∃ (a b : ℕ) (R : ℤ[X]),
      P = Polynomial.X ^ a * (Polynomial.X - 1) ^ b * R ∧
      R ≠ 0 ∧ R.eval 0 ≠ 0 ∧ R.eval 1 ≠ 0 ∧
      a + b + R.natDegree = P.natDegree := by
  suffices ∀ m : ℕ, ∀ Q : ℤ[X], Q.natDegree = m → Q ≠ 0 →
      ∃ (a b : ℕ) (R : ℤ[X]),
        Q = Polynomial.X ^ a * (Polynomial.X - 1) ^ b * R ∧
        R ≠ 0 ∧ R.eval 0 ≠ 0 ∧ R.eval 1 ≠ 0 ∧
        a + b + R.natDegree = m from
    this P.natDegree P rfl hP
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Q hQm hQ0
    by_cases h0 : Q.eval 0 = 0
    · have hdvd : Polynomial.X ∣ Q := by
        simpa using Polynomial.dvd_iff_isRoot (p := Q) (a := 0) |>.mpr h0
      obtain ⟨Q₁, rfl⟩ := hdvd
      have hQ₁0 : Q₁ ≠ 0 := right_ne_zero_of_mul hQ0
      have hdeg1 : (Polynomial.X * Q₁).natDegree = Q₁.natDegree + 1 :=
        Polynomial.natDegree_X_mul hQ₁0
      obtain ⟨a, b, R, hR_eq, hR0, hRe0, hRe1, hRdeg⟩ :=
        ih Q₁.natDegree (by omega) Q₁ rfl hQ₁0
      refine ⟨a + 1, b, R, ?_, hR0, hRe0, hRe1, by omega⟩
      rw [hR_eq, pow_succ']
      ring
    · by_cases h1 : Q.eval 1 = 0
      · have hdvd : Polynomial.X - 1 ∣ Q := by
          simpa using Polynomial.dvd_iff_isRoot (p := Q) (a := 1) |>.mpr h1
        obtain ⟨Q₁, rfl⟩ := hdvd
        have hQ₁0 : Q₁ ≠ 0 := right_ne_zero_of_mul hQ0
        have hmonic : (Polynomial.X - 1 : ℤ[X]).Monic := by
          simpa using Polynomial.monic_X_sub_C (1 : ℤ)
        have hdeg1 : ((Polynomial.X - 1) * Q₁).natDegree = 1 + Q₁.natDegree := by
          rw [Polynomial.natDegree_mul hmonic.ne_zero hQ₁0]
          have hdX1 : (Polynomial.X - 1 : ℤ[X]).natDegree = 1 := by
            simpa using Polynomial.natDegree_X_sub_C (1 : ℤ)
          rw [hdX1]
        obtain ⟨a, b, R, hR_eq, hR0, hRe0, hRe1, hRdeg⟩ :=
          ih Q₁.natDegree (by omega) Q₁ rfl hQ₁0
        refine ⟨a, b + 1, R, ?_, hR0, hRe0, hRe1, by omega⟩
        rw [hR_eq, pow_succ']
        ring
      · exact ⟨0, 0, Q, by simp, hQ0, h0, h1, by omega⟩

private noncomputable def joukowskyNum : ℝ[X] :=
  Polynomial.C (1 / 2) * Polynomial.X +
    Polynomial.C (1 / (4 * Real.sqrt 2)) * (Polynomial.X ^ 2 + 1)

private noncomputable def joukowskyLift (R : ℤ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (R.natDegree + 1),
    Polynomial.C (R.coeff k : ℝ) * Polynomial.X ^ (R.natDegree - k) * joukowskyNum ^ k

private noncomputable def blaschkeFactor1 : ℝ[X] :=
  (1 - Polynomial.C (-(Real.sqrt 2 - 1)) * Polynomial.X) *
    (Polynomial.C (1 / (4 * Real.sqrt 2)) *
      (Polynomial.X - Polynomial.C (-(Real.sqrt 2 + 1))))

private noncomputable def blaschkeFactor2 : ℝ[X] :=
  (1 - Polynomial.C (Real.sqrt 2 - 1) * Polynomial.X) *
    (Polynomial.C (1 / (4 * Real.sqrt 2)) *
      (Polynomial.X - Polynomial.C (Real.sqrt 2 + 1)))

private lemma norm_one_sub_real_mul_of_norm_eq_one (r : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - (r : ℂ) * z‖ = ‖z - (r : ℂ)‖ := by
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  have hfactor : (1 : ℂ) - (r : ℂ) * z = z * star (z - (r : ℂ)) := by
    rw [star_sub, Complex.star_def, Complex.conj_ofReal, mul_sub, ← Complex.star_def, hmul]
    ring
  rw [hfactor, norm_mul, hz, one_mul, norm_star]

private lemma joukowsky_unitCircle_identities {z : ℂ} (hz : ‖z‖ = 1) :
    let xz : ℝ := 1 / 2 + z.re / (2 * Real.sqrt 2)
    xz ∈ Set.Icc (0 : ℝ) 1 ∧
    (joukowskyNum.map (algebraMap ℝ ℂ)).eval z = z * (xz : ℂ) ∧
    ‖(blaschkeFactor1.map (algebraMap ℝ ℂ)).eval z‖ = |xz| ∧
    ‖(blaschkeFactor2.map (algebraMap ℝ ℂ)).eval z‖ = |xz - 1| := by
  intro xz
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_c_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hs2_sq
  have hs2_c_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs2_pos.ne'
  have hre_abs : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq hz
  have hxz_mem : xz ∈ Set.Icc (0 : ℝ) 1 := by
    have hdiv_le : |z.re / (2 * Real.sqrt 2)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos zero_lt_two hs2_pos),
        div_le_div_iff₀ (mul_pos zero_lt_two hs2_pos) zero_lt_two]
      linarith [hre_abs, hs2_gt1]
    have hdiv_bounds := abs_le.mp hdiv_le
    exact ⟨by dsimp [xz]; linarith [hdiv_bounds.1], by dsimp [xz]; linarith [hdiv_bounds.2]⟩
  have hmul_conj : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have hz_add_one : z ^ 2 + 1 = 2 * (z.re : ℂ) * z := by
    calc z ^ 2 + 1 = z ^ 2 + z * (starRingEnd ℂ) z := by rw [hmul_conj]
      _ = z * (z + (starRingEnd ℂ) z) := by ring
      _ = 2 * (z.re : ℂ) * z := by rw [Complex.add_conj]; push_cast; ring
  have hz_sq_eq : z ^ 2 = 2 * (z.re : ℂ) * z - 1 := eq_sub_of_add_eq hz_add_one
  have hjnum : (joukowskyNum.map (algebraMap ℝ ℂ)).eval z = z * (xz : ℂ) := by
    have heval : (joukowskyNum.map (algebraMap ℝ ℂ)).eval z =
        (1 / 2 : ℂ) * z + (1 / (4 * ((Real.sqrt 2 : ℝ) : ℂ))) * (z ^ 2 + 1) := by
      simp [joukowskyNum]
    rw [heval, hz_add_one]
    dsimp [xz]
    push_cast
    field_simp [hs2_c_ne]
    ring
  have h4s2_ne : (4 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hs2_c_ne
  have hb1 : ‖(blaschkeFactor1.map (algebraMap ℝ ℂ)).eval z‖ = |xz| := by
    have heval : (blaschkeFactor1.map (algebraMap ℝ ℂ)).eval z =
        (1 - ((-(Real.sqrt 2 - 1) : ℝ) : ℂ) * z) *
          ((1 / (4 * ((Real.sqrt 2 : ℝ) : ℂ))) *
            (z - ((-(Real.sqrt 2 + 1) : ℝ) : ℂ))) := by
      simp [blaschkeFactor1]
    rw [heval, norm_mul, norm_one_sub_real_mul_of_norm_eq_one _ hz, ← norm_mul]
    have hpoly : (z - ((-(Real.sqrt 2 - 1) : ℝ) : ℂ)) *
        ((1 / (4 * ((Real.sqrt 2 : ℝ) : ℂ))) * (z - ((-(Real.sqrt 2 + 1) : ℝ) : ℂ))) =
        z * (xz : ℂ) := by
      apply mul_left_cancel₀ h4s2_ne
      have hlhs : (4 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) *
          ((z - ((-(Real.sqrt 2 - 1) : ℝ) : ℂ)) *
            ((1 / (4 * ((Real.sqrt 2 : ℝ) : ℂ))) * (z - ((-(Real.sqrt 2 + 1) : ℝ) : ℂ)))) =
          z ^ 2 + 2 * ((Real.sqrt 2 : ℝ) : ℂ) * z +
            (1 + (((Real.sqrt 2 : ℝ) : ℂ) ^ 2 - 2)) := by
        push_cast
        field_simp [hs2_c_ne]
        ring
      have hrhs : (4 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * (z * (xz : ℂ)) =
          (2 * (z.re : ℂ) * z - 1) + 2 * ((Real.sqrt 2 : ℝ) : ℂ) * z + 1 := by
        dsimp [xz]
        push_cast
        field_simp [hs2_c_ne]
        ring
      rw [hlhs, hrhs, hz_sq_eq, hs2_c_sq]
      ring
    rw [hpoly, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hb2 : ‖(blaschkeFactor2.map (algebraMap ℝ ℂ)).eval z‖ = |xz - 1| := by
    have heval : (blaschkeFactor2.map (algebraMap ℝ ℂ)).eval z =
        (1 - ((Real.sqrt 2 - 1 : ℝ) : ℂ) * z) *
          ((1 / (4 * ((Real.sqrt 2 : ℝ) : ℂ))) *
            (z - ((Real.sqrt 2 + 1 : ℝ) : ℂ))) := by
      simp [blaschkeFactor2]
    rw [heval, norm_mul, norm_one_sub_real_mul_of_norm_eq_one _ hz, ← norm_mul]
    have hpoly : (z - ((Real.sqrt 2 - 1 : ℝ) : ℂ)) *
        ((1 / (4 * ((Real.sqrt 2 : ℝ) : ℂ))) * (z - ((Real.sqrt 2 + 1 : ℝ) : ℂ))) =
        z * ((xz - 1 : ℝ) : ℂ) := by
      apply mul_left_cancel₀ h4s2_ne
      have hlhs : (4 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) *
          ((z - ((Real.sqrt 2 - 1 : ℝ) : ℂ)) *
            ((1 / (4 * ((Real.sqrt 2 : ℝ) : ℂ))) * (z - ((Real.sqrt 2 + 1 : ℝ) : ℂ)))) =
          z ^ 2 - 2 * ((Real.sqrt 2 : ℝ) : ℂ) * z + (1 + (((Real.sqrt 2 : ℝ) : ℂ) ^ 2 - 2)) := by
        push_cast
        field_simp [hs2_c_ne]
        ring
      have hrhs : (4 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * (z * ((xz - 1 : ℝ) : ℂ)) =
          (2 * (z.re : ℂ) * z - 1) - 2 * ((Real.sqrt 2 : ℝ) : ℂ) * z + 1 := by
        dsimp [xz]
        push_cast
        field_simp [hs2_c_ne]
        ring
      rw [hlhs, hrhs, hz_sq_eq, hs2_c_sq]
      ring
    rw [hpoly, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨hxz_mem, hjnum, hb1, hb2⟩

private lemma eval_joukowskyLift_unitCircle (R : ℤ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    let xz : ℝ := 1 / 2 + z.re / (2 * Real.sqrt 2)
    ((joukowskyLift R).map (algebraMap ℝ ℂ)).eval z =
      z ^ R.natDegree * (((R.map (algebraMap ℤ ℝ)).eval xz : ℝ) : ℂ) := by
  intro xz
  obtain ⟨-, hjnum, -, -⟩ := joukowsky_unitCircle_identities hz
  change (Polynomial.evalRingHom z) ((joukowskyLift R).map (algebraMap ℝ ℂ)) =
    z ^ R.natDegree * _
  rw [joukowskyLift, Polynomial.map_sum, map_sum]
  have hterms : ∀ k ∈ Finset.range (R.natDegree + 1),
      (Polynomial.evalRingHom z)
        ((Polynomial.C (R.coeff k : ℝ) * Polynomial.X ^ (R.natDegree - k) * joukowskyNum ^ k).map
          (algebraMap ℝ ℂ)) =
      z ^ R.natDegree * ((R.coeff k : ℂ) * (xz : ℂ) ^ k) := by
    intro k hk
    have hkd : k ≤ R.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    change ((Polynomial.C (R.coeff k : ℝ) * Polynomial.X ^ (R.natDegree - k) *
      joukowskyNum ^ k).map (algebraMap ℝ ℂ)).eval z = _
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hjnum]
    calc (algebraMap ℝ ℂ (R.coeff k : ℝ)) * z ^ (R.natDegree - k) * (z * (xz : ℂ)) ^ k
        = (R.coeff k : ℂ) * (z ^ (R.natDegree - k) * z ^ k) * (xz : ℂ) ^ k := by
            rw [mul_pow]; simp; ring
      _ = z ^ R.natDegree * ((R.coeff k : ℂ) * (xz : ℂ) ^ k) := by
            rw [← pow_add, Nat.sub_add_cancel hkd]; ring
  rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum]
  congr 1
  have hR_deg : (R.map (algebraMap ℤ ℝ)).natDegree ≤ R.natDegree := Polynomial.natDegree_map_le
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR_deg)]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma blaschke_joukowsky_focus_values (R : ℤ[X]) :
    let η : ℝ := Real.sqrt 2 - 1
    let z₁ : ℝ := -η
    let z₂ : ℝ := η
    |blaschkeFactor1.eval z₁| * |blaschkeFactor1.eval z₂| = η ^ 2 ∧
    |blaschkeFactor2.eval z₁| * |blaschkeFactor2.eval z₂| = η ^ 2 ∧
    |(joukowskyLift R).eval z₁| = η ^ R.natDegree * |((R.eval 0 : ℤ) : ℝ)| ∧
    |(joukowskyLift R).eval z₂| = η ^ R.natDegree * |((R.eval 1 : ℤ) : ℝ)| := by
  intro η z₁ z₂
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hb1_z1 : blaschkeFactor1.eval z₁ = η / Real.sqrt 2 := by
    simp only [blaschkeFactor1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, z₁, η]
    field_simp [hs2_ne]
    nlinarith [hs2_sq]
  have hb1_z2 : blaschkeFactor1.eval z₂ = Real.sqrt 2 * η := by
    simp only [blaschkeFactor1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, z₂, η]
    field_simp [hs2_ne]
    nlinarith [hs2_sq]
  have hb2_z1 : blaschkeFactor2.eval z₁ = -(Real.sqrt 2 * η) := by
    simp only [blaschkeFactor2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, z₁, η]
    field_simp [hs2_ne]
    nlinarith [hs2_sq]
  have hb2_z2 : blaschkeFactor2.eval z₂ = -(η / Real.sqrt 2) := by
    simp only [blaschkeFactor2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, z₂, η]
    field_simp [hs2_ne]
    nlinarith [hs2_sq]
  have hj_z1 : joukowskyNum.eval z₁ = 0 := by
    simp only [joukowskyNum, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, z₁, η]
    field_simp [hs2_ne]
    nlinarith [hs2_sq]
  have hj_z2 : joukowskyNum.eval z₂ = z₂ := by
    simp only [joukowskyNum, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, z₂, η]
    field_simp [hs2_ne]
    nlinarith [hs2_sq]
  have hQ_z1 : (joukowskyLift R).eval z₁ = z₁ ^ R.natDegree * ((R.eval 0 : ℤ) : ℝ) := by
    change (Polynomial.evalRingHom z₁) (joukowskyLift R) = _
    rw [joukowskyLift, map_sum, Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range R.natDegree,
        (Polynomial.evalRingHom z₁)
          (Polynomial.C (R.coeff (k + 1) : ℝ) * Polynomial.X ^ (R.natDegree - (k + 1)) *
            joukowskyNum ^ (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      change (Polynomial.C (R.coeff (k + 1) : ℝ) * Polynomial.X ^ (R.natDegree - (k + 1)) *
        joukowskyNum ^ (k + 1)).eval z₁ = 0
      simp [hj_z1]
    rw [htail, zero_add]
    change (Polynomial.C (R.coeff 0 : ℝ) * Polynomial.X ^ (R.natDegree - 0) *
      joukowskyNum ^ 0).eval z₁ = _
    simp [Polynomial.coeff_zero_eq_eval_zero, mul_comm]
  have hQ_z2 : (joukowskyLift R).eval z₂ = z₂ ^ R.natDegree * ((R.eval 1 : ℤ) : ℝ) := by
    change (Polynomial.evalRingHom z₂) (joukowskyLift R) = _
    rw [joukowskyLift, map_sum]
    have hterms : ∀ k ∈ Finset.range (R.natDegree + 1),
        (Polynomial.evalRingHom z₂)
          (Polynomial.C (R.coeff k : ℝ) * Polynomial.X ^ (R.natDegree - k) *
            joukowskyNum ^ k) = z₂ ^ R.natDegree * (R.coeff k : ℝ) := by
      intro k hk
      have hkd : k ≤ R.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      change (Polynomial.C (R.coeff k : ℝ) * Polynomial.X ^ (R.natDegree - k) *
        joukowskyNum ^ k).eval z₂ = _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        hj_z2]
      calc (R.coeff k : ℝ) * z₂ ^ (R.natDegree - k) * z₂ ^ k
          = (R.coeff k : ℝ) * (z₂ ^ (R.natDegree - k) * z₂ ^ k) := by ring
        _ = z₂ ^ R.natDegree * (R.coeff k : ℝ) := by
            rw [← pow_add, Nat.sub_add_cancel hkd, mul_comm]
    rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum]
    congr 1
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb1_z1, hb1_z2, abs_of_pos (div_pos hη_pos hs2_pos),
      abs_of_pos (mul_pos hs2_pos hη_pos)]
    field_simp [hs2_ne]
  · rw [hb2_z1, hb2_z2, abs_neg, abs_neg, abs_of_pos (mul_pos hs2_pos hη_pos),
      abs_of_pos (div_pos hη_pos hs2_pos)]
    field_simp [hs2_ne]
  · rw [hQ_z1, abs_mul, abs_pow]
    have habs_z1 : |z₁| = η := by simp [z₁, abs_of_pos hη_pos]
    rw [habs_z1]
  · rw [hQ_z2, abs_mul, abs_pow, abs_of_pos hη_pos]

/-- **Hilbert–Gorshkov–Aparicio single-polynomial lower bound**: for every `1 ≤ n` and every
nonzero integer polynomial `P : ℤ[X]` with `P.natDegree ≤ n`,
`(Real.sqrt 2 - 1) ^ n ≤ intPolySupNorm (Set.Icc 0 1) P`. -/
theorem sqrt_two_sub_one_pow_le_intPolySupNorm_unitInterval {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]}
    (hP : P ≠ 0) (hdeg : P.natDegree ≤ n) :
    (Real.sqrt 2 - 1) ^ n ≤ intPolySupNorm (Set.Icc 0 1) P := by
  set η : ℝ := Real.sqrt 2 - 1 with hη_def
  have hs2_gt1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hη_pos : 0 < η := by linarith [hη_def]
  have hη_lt1 : η < 1 := by linarith [hη_def]
  rcases eq_or_ne P.natDegree 0 with hd0 | _
  · have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc_ne : P.coeff 0 ≠ 0 := fun hc0 ↦ hP (by rw [hP_eq, hc0, map_zero])
    have hc_ge1 : (1 : ℝ) ≤ |(P.coeff 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc_ne
    calc η ^ n ≤ 1 := (pow_lt_one₀ hη_pos.le hη_lt1 (by omega)).le
      _ ≤ intPolySupNorm (Set.Icc 0 1) P := by
          rwa [hP_eq, intPolySupNorm_C (Set.nonempty_Icc.mpr zero_le_one)]
  · obtain ⟨a, b, R, hP_fac, _, hRe0, hRe1, habd⟩ := exists_factor_zero_one_roots hP
    set F : ℝ[X] := blaschkeFactor1 ^ a * blaschkeFactor2 ^ b * joukowskyLift R
    set FC : ℂ[X] := F.map (algebraMap ℝ ℂ)
    set M : ℝ := intPolySupNorm (Set.Icc 0 1) P
    have hM_nonneg : 0 ≤ M := intPolySupNorm_nonneg isCompact_Icc P
    have hfrontier : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖FC.eval z‖ ≤ M := by
      intro z hz_fr
      rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hz_fr
      obtain ⟨hxz_mem, -, hb1, hb2⟩ := joukowsky_unitCircle_identities hz_fr
      set xz : ℝ := 1 / 2 + z.re / (2 * Real.sqrt 2)
      have hQ_unit : ((joukowskyLift R).map (algebraMap ℝ ℂ)).eval z =
          z ^ R.natDegree * (((R.map (algebraMap ℤ ℝ)).eval xz : ℝ) : ℂ) :=
        eval_joukowskyLift_unitCircle R hz_fr
      have hFC_eval : ‖FC.eval z‖ = |(P.map (algebraMap ℤ ℝ)).eval xz| := by
        simp only [FC, F, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
          Polynomial.eval_pow, norm_mul, norm_pow, hb1, hb2, hQ_unit, hz_fr, one_pow, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        rw [hP_fac]
        simp [abs_mul, abs_pow]
      rw [hFC_eval]
      exact abs_eval_le_intPolySupNorm isCompact_Icc P hxz_mem
    have hmmp : ∀ x : ℝ, |x| ≤ 1 → |F.eval x| ≤ M := by
      intro x hx
      have hx_cl : (x : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
        rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right,
          Complex.norm_real, Real.norm_eq_abs]
        exact hx
      have hle := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        FC.differentiable.diffContOnCl hfrontier hx_cl
      have heval_x : FC.eval (x : ℂ) = ((F.eval x : ℝ) : ℂ) := by
        change (F.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ x) = algebraMap ℝ ℂ (F.eval x)
        rw [Polynomial.eval_map, Polynomial.eval₂_hom]
      rwa [heval_x, Complex.norm_real, Real.norm_eq_abs] at hle
    have hz1_le : |-η| ≤ 1 := by rw [abs_neg, abs_of_pos hη_pos]; exact hη_lt1.le
    have hz2_le : |η| ≤ 1 := by rw [abs_of_pos hη_pos]; exact hη_lt1.le
    have hFz1 := hmmp (-η) hz1_le
    have hFz2 := hmmp η hz2_le
    obtain ⟨hb1_prod, hb2_prod, hQ_z1, hQ_z2⟩ := blaschke_joukowsky_focus_values R
    have hprod_F : |F.eval (-η)| * |F.eval η| =
        (η ^ P.natDegree) ^ 2 * (|((R.eval 0 : ℤ) : ℝ)| * |((R.eval 1 : ℤ) : ℝ)|) := by
      simp only [F, Polynomial.eval_mul, Polynomial.eval_pow, abs_mul, abs_pow]
      calc (|blaschkeFactor1.eval (-η)| ^ a * |blaschkeFactor2.eval (-η)| ^ b *
              |(joukowskyLift R).eval (-η)|) *
            (|blaschkeFactor1.eval η| ^ a * |blaschkeFactor2.eval η| ^ b *
              |(joukowskyLift R).eval η|)
          = (|blaschkeFactor1.eval (-η)| * |blaschkeFactor1.eval η|) ^ a *
              (|blaschkeFactor2.eval (-η)| * |blaschkeFactor2.eval η|) ^ b *
              (|(joukowskyLift R).eval (-η)| * |(joukowskyLift R).eval η|) := by
            rw [mul_pow, mul_pow]; ring
        _ = (η ^ 2) ^ a * (η ^ 2) ^ b *
              ((η ^ R.natDegree * |((R.eval 0 : ℤ) : ℝ)|) *
                (η ^ R.natDegree * |((R.eval 1 : ℤ) : ℝ)|)) := by
            rw [hb1_prod, hb2_prod, hQ_z1, hQ_z2]
        _ = (η ^ (a + b + R.natDegree)) ^ 2 *
              (|((R.eval 0 : ℤ) : ℝ)| * |((R.eval 1 : ℤ) : ℝ)|) := by
            rw [pow_add, pow_add, mul_pow, mul_pow, pow_right_comm η 2 a, pow_right_comm η 2 b]
            ring
        _ = (η ^ P.natDegree) ^ 2 *
              (|((R.eval 0 : ℤ) : ℝ)| * |((R.eval 1 : ℤ) : ℝ)|) := by rw [habd]
    have hR0_ge1 : (1 : ℝ) ≤ |((R.eval 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hRe0
    have hR1_ge1 : (1 : ℝ) ≤ |((R.eval 1 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hRe1
    have hR01_ge1 : (1 : ℝ) ≤ |((R.eval 0 : ℤ) : ℝ)| * |((R.eval 1 : ℤ) : ℝ)| := by nlinarith
    have hsq_le : (η ^ P.natDegree) ^ 2 ≤ M ^ 2 := by
      calc (η ^ P.natDegree) ^ 2
          = (η ^ P.natDegree) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (η ^ P.natDegree) ^ 2 * (|((R.eval 0 : ℤ) : ℝ)| * |((R.eval 1 : ℤ) : ℝ)|) :=
            mul_le_mul_of_nonneg_left hR01_ge1 (by positivity)
        _ = |F.eval (-η)| * |F.eval η| := hprod_F.symm
        _ ≤ M * M := mul_le_mul hFz1 hFz2 (abs_nonneg _) hM_nonneg
        _ = M ^ 2 := (sq M).symm
    have hdeg_le : η ^ P.natDegree ≤ M :=
      nonneg_le_nonneg_of_sq_le_sq hM_nonneg (by rwa [← sq, ← sq])
    exact (pow_le_pow_of_le_one hη_pos.le hη_lt1.le hdeg).trans hdeg_le

/-- **Hilbert–Gorshkov–Aparicio lower bound**:
`Real.sqrt 2 - 1 ≤ integerChebyshevConstant (Set.Icc 0 1)`. -/
theorem sqrt_two_sub_one_le_integerChebyshevConstant_unitInterval :
    Real.sqrt 2 - 1 ≤ integerChebyshevConstant (Set.Icc 0 1) := by
  have hs2_gt1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  refine le_integerChebyshevConstant_of_forall_poly isCompact_Icc
    (Set.nonempty_Icc.mpr zero_le_one) (by linarith)
    fun n hn P hP hdeg ↦ sqrt_two_sub_one_pow_le_intPolySupNorm_unitInterval hn hP hdeg

end PaperLib.IntegerChebyshev
end
