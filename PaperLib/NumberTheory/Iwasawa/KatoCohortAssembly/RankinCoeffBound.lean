/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly.RankinStripBound
public import TauCeti.NumberTheory.ModularForms.Newforms.Twist

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Convolution
import PaperLib.NumberTheory.Analytic.PerronMellin.EffectiveSmoothedPerron
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Rankin–Selberg Power-Saving Fourier Coefficient Bound via 5th-Order Smoothed Perron

Under strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module
proves the unconditional Rankin–Selberg power-saving Fourier
coefficient bound $\|a_n(f)\| \le C \, n^{k/2 - 1/8}$ for every cusp form
$f \in S_k(\Gamma_1(N), \chi)$ of weight $k \ge 2$ and every $n \ge 1$ (Rankin 1939; Selberg 1940):

1. **Rankin–Selberg Dirichlet convolution** (`rankinSquareUnitCoeff`, `rankinNormSqCoeff`,
   `rankinConvolutionCoeff`): realizes $R_f(s) = L(2s, 1_N) \sum_{n \ge 1} |a_n|^2 n^{-(s+k-1)}$
   on $\mathrm{Re}(s) > 1$ as the Dirichlet series of the nonnegative sequence
   $c(n) = (u_N \star v_f)(n) \ge |a_n|^2 n^{1 - k}$.
2. **5th-order Cesàro–Riesz smoothed Perron contour shift**: applies
   `NumberTheory.PerronMellin.cesaro_riesz_perron_exact` at order $5$ and abscissa $c = 2$, shifts
   the vertical contour to $\mathrm{Re}(s) = -1/2$ via
   `TauCeti.Contour.classicalResidueTheorem_nullHomologous` using the strip and left-edge bounds
   from `RankinStripBound`, picking up only the simple poles at $s = 1$ and $s = 0$ with
   remainder $O(x^{9/2})$.
3. **5th-order forward-difference Tauberian extraction**: applies the 5th forward difference with
   step $h = n^{3/4}$ to the 5th-order Riesz sum, obtaining $c(n) \le C n^{3/4}$ and hence
   $\|a_n(f)\| \le C' n^{k/2 - 1/8}$ for all $n \ge 1$
   (`rankin_cuspForm_qExpansion_coeff_bound`, `rankin_newform_qExpansion_coeff_bound`).

## Main declarations

* `rankinSquareUnitCoeff`
* `rankinNormSqCoeff`
* `rankinConvolutionCoeff`
* `rankin_cuspForm_qExpansion_coeff_bound`
* `rankin_newform_qExpansion_coeff_bound`
-/

public section
noncomputable section

open Complex CongruenceSubgroup Filter HeckeRing.GL2 MeasureTheory Set UpperHalfPlane
open Matrix.SpecialLinearGroup ModularForm PaperLib.ModularForm
open scoped BigOperators LSeries.notation MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly

/-! ### 1. Nonnegative Dirichlet Convolution Coefficients for $R_f(s)$ -/

section RankinConvolution

/-- Indicator of squares of positive integers coprime to $N$. -/
@[expose] def rankinSquareUnitCoeff (N m : ℕ) : ℝ :=
  if m ≠ 0 ∧ Nat.sqrt m ^ 2 = m ∧ Nat.Coprime (Nat.sqrt m) N then 1 else 0

/-- Normalized squared Fourier coefficients $\|a_n(f)\|^2 / n^{k-1}$ of a cusp form $f$. -/
@[expose] def rankinNormSqCoeff {N : ℕ} {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ‖(qExpansion 1 f).coeff n‖ ^ 2 / (n : ℝ) ^ ((k : ℤ) - 1)

/-- Nonnegative Rankin–Selberg convolution coefficient
$c_f(n) = \sum_{d^2 \mid n,\; \gcd(d, N) = 1} \|a_{n/d^2}(f)\|^2 / (n / d^2)^{k - 1}$. -/
@[expose] def rankinConvolutionCoeff {N : ℕ} {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (n : ℕ) : ℝ :=
  ∑ p ∈ n.divisorsAntidiagonal, rankinSquareUnitCoeff N p.1 * rankinNormSqCoeff f p.2

/-- Zero-index value of `rankinSquareUnitCoeff`. -/
@[simp]
theorem rankinSquareUnitCoeff_zero (N : ℕ) : rankinSquareUnitCoeff N 0 = 0 := by
  simp [rankinSquareUnitCoeff]

/-- Zero-index value of `rankinNormSqCoeff`. -/
@[simp]
theorem rankinNormSqCoeff_zero {N : ℕ} {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) : rankinNormSqCoeff f 0 = 0 := by
  simp [rankinNormSqCoeff]

/-- Zero-index value of `rankinConvolutionCoeff`. -/
@[simp]
theorem rankinConvolutionCoeff_zero {N : ℕ} {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) : rankinConvolutionCoeff f 0 = 0 := by
  simp [rankinConvolutionCoeff]

private lemma rankinSquareUnitCoeff_nonneg (N m : ℕ) : 0 ≤ rankinSquareUnitCoeff N m := by
  dsimp only [rankinSquareUnitCoeff]; split_ifs <;> norm_num

private lemma rankinNormSqCoeff_nonneg {N : ℕ} {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (n : ℕ) : 0 ≤ rankinNormSqCoeff f n := by
  dsimp only [rankinNormSqCoeff]
  split_ifs
  · exact le_rfl
  · positivity

private lemma rankinConvolutionCoeff_nonneg {N : ℕ} {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (n : ℕ) :
    0 ≤ rankinConvolutionCoeff f n :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (rankinSquareUnitCoeff_nonneg N _) (rankinNormSqCoeff_nonneg f _)

private lemma rankinNormSqCoeff_le_rankinConvolutionCoeff {N : ℕ} {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {n : ℕ} (hn : n ≠ 0) :
    rankinNormSqCoeff f n ≤ rankinConvolutionCoeff f n := by
  have hmem : (1, n) ∈ n.divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]; exact ⟨one_mul n, hn⟩
  have h1 : rankinSquareUnitCoeff N 1 = 1 := by
    simp [rankinSquareUnitCoeff]
  have hle := Finset.single_le_sum (f := fun p : ℕ × ℕ ↦
      rankinSquareUnitCoeff N p.1 * rankinNormSqCoeff f p.2)
    (fun _ _ ↦ mul_nonneg (rankinSquareUnitCoeff_nonneg N _) (rankinNormSqCoeff_nonneg f _)) hmem
  rwa [h1, one_mul] at hle

private lemma LSeriesSummable_rankinSquareUnitCoeff (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun m : ℕ ↦ (rankinSquareUnitCoeff N m : ℂ)) s := by
  refine Summable.of_norm_bounded (Real.summable_nat_rpow_inv.mpr hs) fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [LSeries.term_zero, norm_zero, Nat.cast_zero]
    exact inv_nonneg.mpr (Real.rpow_nonneg le_rfl _)
  · rw [LSeries.norm_term_eq, ite_eq_right hm, div_eq_mul_inv]
    have h1 : ‖(rankinSquareUnitCoeff N m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (rankinSquareUnitCoeff_nonneg N m)]
      dsimp only [rankinSquareUnitCoeff]; split_ifs <;> norm_num
    simpa using mul_le_mul_of_nonneg_right h1
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg m) _))

private lemma LSeries_rankinSquareUnitCoeff_eq (N : ℕ) {s : ℂ} (_hs : 1 < s.re) :
    LSeries (fun m : ℕ ↦ (rankinSquareUnitCoeff N m : ℂ)) s =
      LSeries (fun d : ℕ ↦ (1 : DirichletCharacter ℂ N) d) (2 * s) := by
  have h_eq : ∀ d : ℕ, LSeries.term (fun m : ℕ ↦ (rankinSquareUnitCoeff N m : ℂ)) s (d ^ 2) =
      LSeries.term (fun d : ℕ ↦ (1 : DirichletCharacter ℂ N) d) (2 * s) d := fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd
    · simp [LSeries.term_zero]
    · have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
      rw [LSeries.term_of_ne_zero hd2, LSeries.term_of_ne_zero hd]
      have hsqrt : Nat.sqrt (d ^ 2) = d := by rw [sq, Nat.sqrt_eq]
      have hcop_iff : IsUnit (d : ZMod N) ↔ Nat.Coprime d N := ZMod.isUnit_iff_coprime d N
      have hnum : (rankinSquareUnitCoeff N (d ^ 2) : ℂ) = (1 : DirichletCharacter ℂ N) d := by
        dsimp only [rankinSquareUnitCoeff]
        rw [hsqrt]
        by_cases hcop : Nat.Coprime d N
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hd2, rfl, hcop⟩ h, Complex.ofReal_one]
          exact (MulChar.one_apply (R := ZMod N) (hcop_iff.mpr hcop)).symm
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hcop, Complex.ofReal_zero]
          exact (MulChar.map_nonunit (1 : DirichletCharacter ℂ N) (mt hcop_iff.mp hcop)).symm
      have hden : ((d ^ 2 : ℕ) : ℂ) ^ s = (d : ℂ) ^ (2 * s) := by
        rw [Nat.cast_pow, sq, show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg d),
          ← Complex.cpow_add _ _ (by exact_mod_cast hd), ← two_mul]
      rw [hnum, hden]
  have hsupp : Function.support (LSeries.term (fun n : ℕ ↦ (rankinSquareUnitCoeff N n : ℂ)) s) ⊆
      Set.range (fun d : ℕ ↦ d ^ 2) := by
    intro m hm
    by_contra hnot
    apply hm
    rcases eq_or_ne m 0 with rfl | hm0
    · exact LSeries.term_zero _ _
    · rw [LSeries.term_of_ne_zero hm0]
      have hnsq : Nat.sqrt m ^ 2 ≠ m := fun h ↦ hnot ⟨Nat.sqrt m, h⟩
      simp [rankinSquareUnitCoeff, hnsq]
  rw [LSeries, LSeries, ← tsum_congr h_eq]
  exact ((Nat.pow_left_injective two_ne_zero).tsum_eq hsupp).symm

private lemma LSeries_term_rankinNormSqCoeff {N : ℕ} {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) (n : ℕ) :
    LSeries.term (fun m : ℕ ↦ (rankinNormSqCoeff f m : ℂ)) s n =
      LSeries.term (fun m : ℕ ↦ ((‖(qExpansion 1 f).coeff m‖ ^ 2 : ℝ) : ℂ))
        (s + (k : ℂ) - 1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    dsimp only [rankinNormSqCoeff]
    simp only [hn, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_zpow, Complex.ofReal_natCast,
      div_div]
    congr 1
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ hnC]
    congr 1; push_cast; ring

private lemma LSeriesSummable_rankinNormSqCoeff {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun m : ℕ ↦ (rankinNormSqCoeff f m : ℂ)) s := by
  change Summable (LSeries.term (fun m : ℕ ↦ (rankinNormSqCoeff f m : ℂ)) s)
  have hfun : LSeries.term (fun m : ℕ ↦ (rankinNormSqCoeff f m : ℂ)) s =
      LSeries.term (fun m : ℕ ↦ ((‖(qExpansion 1 f).coeff m‖ ^ 2 : ℝ) : ℂ))
        (s + (k : ℂ) - 1) :=
    funext (LSeries_term_rankinNormSqCoeff f s)
  rw [hfun]
  exact LSeriesSummable_norm_sq_qExpansion_coeff f (w := s + (k : ℂ) - 1)
    (by simp only [sub_re, add_re, natCast_re, one_re]; linarith)

private lemma LSeriesSummable_rankinConvolutionCoeff {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (rankinConvolutionCoeff f n : ℂ)) s := by
  have hconv : (fun n : ℕ ↦ (rankinConvolutionCoeff f n : ℂ)) =
      (fun m : ℕ ↦ (rankinSquareUnitCoeff N m : ℂ)) ⍟
        (fun n : ℕ ↦ (rankinNormSqCoeff f n : ℂ)) := by
    rw [LSeries.convolution_def]
    funext n
    simp [rankinConvolutionCoeff]
  rw [hconv]
  exact (LSeriesSummable_rankinSquareUnitCoeff N hs).convolution
    (LSeriesSummable_rankinNormSqCoeff f hs)

private lemma LSeries_rankinConvolutionCoeff_eq {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    {χ : (ZMod N)ˣ →* ℂˣ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (rankinConvolutionCoeff f n : ℂ)) s =
      rankinSelbergContinuation f s := by
  have hconv : (fun n : ℕ ↦ (rankinConvolutionCoeff f n : ℂ)) =
      (fun m : ℕ ↦ (rankinSquareUnitCoeff N m : ℂ)) ⍟
        (fun n : ℕ ↦ (rankinNormSqCoeff f n : ℂ)) := by
    rw [LSeries.convolution_def]
    funext n
    simp [rankinConvolutionCoeff]
  rw [hconv, LSeries_convolution' (LSeriesSummable_rankinSquareUnitCoeff N hs)
      (LSeriesSummable_rankinNormSqCoeff f hs),
    LSeries_rankinSquareUnitCoeff_eq N hs,
    show LSeries (fun n : ℕ ↦ (rankinNormSqCoeff f n : ℂ)) s = normSqCoeffLSeries f s from by
      rw [LSeries, normSqCoeffLSeries_def, LSeries]
      exact tsum_congr (LSeries_term_rankinNormSqCoeff f s),
    rankinSelbergContinuation_eq_LFunction_mul_normSqCoeffLSeries hk f hfχ hs,
    DirichletCharacter.LFunction_eq_LSeries _ (by
      simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith)]

end RankinConvolution

/-! ### 2. 5th-Order Smoothed Perron Contour Shift to $\mathrm{Re}(s) = -1/2$ -/

section ContourShift

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun w ↦ ∏ i ∈ insert a s, f i w) = fun w ↦ f a w * ∏ i ∈ s, f i w := by
      funext w; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def rankinRieszSum {N : ℕ} {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (x : ℝ) : ℝ :=
  ((Nat.factorial 5 : ℝ))⁻¹ *
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rankinConvolutionCoeff f n * (x - (n : ℝ)) ^ 5

private lemma exists_rankinRieszSum_asymp {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    {χ : (ZMod N)ˣ →* ℂˣ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ) :
    ∃ (A B₀ E : ℝ), 0 ≤ E ∧ ∀ x : ℝ, 0 < x →
      |rankinRieszSum f x - (A * x ^ 6 + B₀ * x ^ 5)| ≤ E * x ^ (9 / 2 : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨CL, hCL_pos, hCL_bd⟩ := exists_norm_rankinSelbergContinuation_neg_half_le hk f hfχ
  obtain ⟨BS, hBS_pos, hBS_bd⟩ := exists_norm_entireRankinSelbergReg_strip_le hk f hfχ
  let A : ℝ := (entireRankinSelbergReg f 1).re / 720
  let B₀ : ℝ := -(entireRankinSelbergReg f 0).re / 120
  let E : ℝ := (2 * Real.pi)⁻¹ * (64 * CL * ∫ t : ℝ, (1 + t ^ 2)⁻¹)
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    have _hint_nn : 0 ≤ ∫ t : ℝ, (1 + t ^ 2)⁻¹ :=
      MeasureTheory.integral_nonneg fun t ↦ by positivity
    positivity
  refine ⟨A, B₀, E, hE_nn, fun x hx ↦ ?_⟩
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  let Φ : ℂ → ℂ := fun s ↦
    entireRankinSelbergReg f s * (x : ℂ) ^ (s + 5) /
      ((s - 1) * ∏ j ∈ Finset.range 6, (s + (j : ℂ)))
  have hPerron : (rankinRieszSum f x : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, Φ ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    have hcr := NumberTheory.PerronMellin.cesaro_riesz_perron_exact (k := 5) (by omega) hx
      (by norm_num : (0 : ℝ) < 2)
      (LSeriesSummable_rankinConvolutionCoeff f (s := (2 : ℂ)) (by simp))
    have hcr_mul := congrArg (fun z : ℂ ↦ (x : ℂ) ^ 5 * z) hcr
    have hlhs : (x : ℂ) ^ 5 * (((Nat.factorial 5 : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (rankinConvolutionCoeff f n : ℂ) *
          ((1 - (n : ℝ) / x : ℝ) : ℂ) ^ 5) = (rankinRieszSum f x : ℂ) := by
      dsimp only [rankinRieszSum]
      push_cast
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_left_comm, ← mul_pow]
      congr 2
      field_simp [hxC]
    rw [hlhs, mul_left_comm, ← MeasureTheory.integral_const_mul] at hcr_mul
    refine hcr_mul.trans (congrArg _ (MeasureTheory.integral_congr_ae
      (Eventually.of_forall fun t ↦ ?_)))
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = 2 := by simp [s]
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_re; norm_num at hs_re
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs_re; norm_num at hs_re
    have hL : LSeries (fun n : ℕ ↦ (rankinConvolutionCoeff f n : ℂ)) s =
        entireRankinSelbergReg f s / (s - 1) := by
      rw [LSeries_rankinConvolutionCoeff_eq hk1 f hfχ (by linarith),
        entireRankinSelbergReg_eq_sub_one_mul f hs0 hs1,
        mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)]
    have hxp : (x : ℂ) ^ 5 * (x : ℂ) ^ s = (x : ℂ) ^ (s + 5) := by
      rw [mul_comm, ← Complex.cpow_natCast (x : ℂ) 5, ← Complex.cpow_add _ _ hxC]
      push_cast; rfl
    change (x : ℂ) ^ 5 * (LSeries (fun n : ℕ ↦ (rankinConvolutionCoeff f n : ℂ)) s *
        (x : ℂ) ^ s / ∏ j ∈ Finset.range 6, (s + (j : ℂ))) = Φ s
    dsimp only [Φ]
    rw [hL, show (x : ℂ) ^ 5 * (entireRankinSelbergReg f s / (s - 1) * (x : ℂ) ^ s /
        ∏ j ∈ Finset.range 6, (s + (j : ℂ))) =
        entireRankinSelbergReg f s * ((x : ℂ) ^ 5 * (x : ℂ) ^ s) /
          ((s - 1) * ∏ j ∈ Finset.range 6, (s + (j : ℂ))) by
          simp only [div_eq_mul_inv, mul_inv]; ring, hxp]
  let U : Set ℂ := {s : ℂ | -1 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have _hU_conv : Convex ℝ U := fun a ha b hb u v hu hv huv ↦ by
    simp only [U, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at ha hb ⊢
    rcases hu.eq_or_lt with rfl | hu_pos
    · rw [zero_add] at huv; subst huv; linarith
    · linarith [mul_lt_mul_of_pos_left ha hu_pos, mul_le_mul_of_nonneg_left hb.le hv]
  have hprod5_ne : ∀ s : ℂ, -1 < s.re →
      ∏ j ∈ Finset.range 5, (s + ((j + 1 : ℕ) : ℂ)) ≠ 0 := fun s hs ↦
    Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [add_re, natCast_re, zero_re] at hre
      push_cast at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have hprod6_split : ∀ s : ℂ,
      ∏ j ∈ Finset.range 6, (s + (j : ℂ)) =
        s * ∏ j ∈ Finset.range 5, (s + ((j + 1 : ℕ) : ℂ)) := fun s ↦ by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero, mul_comm]
  have hprod6_ne : ∀ s : ℂ, -1 < s.re → s ≠ 0 →
      ∏ j ∈ Finset.range 6, (s + (j : ℂ)) ≠ 0 := fun s hs hs0 ↦ by
    rw [hprod6_split]
    exact mul_ne_zero hs0 (hprod5_ne s hs)
  have hΦ_diff : DifferentiableOn ℂ Φ (U \ ({0, 1} : Finset ℂ)) := fun s hs ↦ by
    have hsU : -1 < s.re := hs.1
    have hs0 : s ≠ 0 := fun h ↦ hs.2 (by simp [h])
    have hs1 : s ≠ 1 := fun h ↦ hs.2 (by simp [h])
    have hnum : DifferentiableAt ℂ
        (fun w : ℂ ↦ entireRankinSelbergReg f w * (x : ℂ) ^ (w + 5)) s :=
      (differentiable_entireRankinSelbergReg f s).mul
        (DifferentiableAt.const_cpow (differentiableAt_id.add_const 5) (Or.inl hxC))
    have hden : DifferentiableAt ℂ
        (fun w : ℂ ↦ (w - 1) * ∏ j ∈ Finset.range 6, (w + (j : ℂ))) s :=
      (differentiableAt_id.sub_const 1).mul
        (differentiableAt_finset_prod (Finset.range 6) fun j _ ↦ differentiableAt_id.add_const _)
    exact (hnum.div hden (mul_ne_zero (sub_ne_zero.mpr hs1) (hprod6_ne s hsU hs0)))
      |>.differentiableWithinAt
  let H₁ : ℂ → ℂ := fun s ↦
    entireRankinSelbergReg f s * (x : ℂ) ^ (s + 5) / ∏ j ∈ Finset.range 6, (s + (j : ℂ))
  let H₀ : ℂ → ℂ := fun s ↦
    entireRankinSelbergReg f s * (x : ℂ) ^ (s + 5) /
      ((s - 1) * ∏ j ∈ Finset.range 5, (s + ((j + 1 : ℕ) : ℂ)))
  have hH₁_an : AnalyticAt ℂ H₁ 1 := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd : DifferentiableOn ℂ H₁ {s : ℂ | 0 < s.re} := fun s hs ↦ by
      have hsU : -1 < s.re := by linarith [show 0 < s.re from hs]
      have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
      exact (((differentiable_entireRankinSelbergReg f s).mul
        (DifferentiableAt.const_cpow (differentiableAt_id.add_const 5) (Or.inl hxC))).div
        (differentiableAt_finset_prod (Finset.range 6) fun j _ ↦ differentiableAt_id.add_const _)
        (hprod6_ne s hsU hs0)).differentiableWithinAt
    exact (hd.analyticOnNhd hopen) 1 (by simp)
  have hH₀_an : AnalyticAt ℂ H₀ 0 := by
    have hopen : IsOpen {s : ℂ | -1 < s.re ∧ s.re < 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hd : DifferentiableOn ℂ H₀ {s : ℂ | -1 < s.re ∧ s.re < 1} := fun s hs ↦ by
      have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
      exact (((differentiable_entireRankinSelbergReg f s).mul
        (DifferentiableAt.const_cpow (differentiableAt_id.add_const 5) (Or.inl hxC))).div
        (((differentiableAt_id (𝕜 := ℂ)).sub_const (1 : ℂ)).mul
          (differentiableAt_finset_prod (Finset.range 5) fun j _ ↦
            (differentiableAt_id (𝕜 := ℂ)).add_const (((j + 1 : ℕ) : ℂ))))
        (mul_ne_zero (sub_ne_zero.mpr hs1) (hprod5_ne s hs.1))).differentiableWithinAt
    exact (hd.analyticOnNhd hopen) 0 (by simp)
  have hΦ_mero1 : MeromorphicAt Φ 1 := by
    have hsub : AnalyticAt ℂ (fun s : ℂ ↦ s - 1) 1 :=
      (analyticAt_id (𝕜 := ℂ)).sub analyticAt_const
    refine (hH₁_an.meromorphicAt.mul hsub.meromorphicAt.inv).congr
      (Eventually.of_forall fun s ↦ by
        simp only [Φ, H₁, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv, mul_inv]
        ring)
  have hΦ_mero0 : MeromorphicAt Φ 0 := by
    have hid : AnalyticAt ℂ (fun s : ℂ ↦ s) 0 := analyticAt_id (𝕜 := ℂ)
    refine (hH₀_an.meromorphicAt.mul hid.meromorphicAt.inv).congr
      (Eventually.of_forall fun s ↦ by
        simp only [Φ, H₀, Pi.mul_apply, Pi.inv_apply, hprod6_split, div_eq_mul_inv, mul_inv]
        ring)
  have hres1 : TauCeti.Contour.residue Φ 1 = entireRankinSelbergReg f 1 * (x : ℂ) ^ 6 / 720 := by
    have hfg : Φ =ᶠ[𝓝[≠] (1 : ℂ)] fun s ↦ (s - 1) ^ (-1 : ℤ) • H₁ s := by
      filter_upwards [self_mem_nhdsWithin] with s _
      simp only [Φ, H₁, zpow_neg_one, smul_eq_mul, div_eq_mul_inv, mul_inv]; ring
    have h := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hH₁_an hfg
    rw [h]
    simp only [sub_self, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_zero, H₁]
    rw [show (1 : ℂ) + 5 = ((6 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    congr 1
    simp [Finset.prod_range_succ]; norm_num
  have hres0 : TauCeti.Contour.residue Φ 0 = -(entireRankinSelbergReg f 0 * (x : ℂ) ^ 5 / 120) := by
    have hfg : Φ =ᶠ[𝓝[≠] (0 : ℂ)] fun s ↦ (s - 0) ^ (-1 : ℤ) • H₀ s := by
      filter_upwards [self_mem_nhdsWithin] with s _
      simp only [Φ, H₀, sub_zero, zpow_neg_one, smul_eq_mul, hprod6_split, div_eq_mul_inv, mul_inv]
      ring
    have h := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hH₀_an hfg
    rw [h]
    simp only [sub_self, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_zero, H₀]
    rw [zero_add, show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
      show ((0 : ℂ) - 1) * ∏ j ∈ Finset.range 5, ((0 : ℂ) + ((j + 1 : ℕ) : ℂ)) = -(120 : ℂ) by
        simp [Finset.prod_range_succ]; norm_num, div_neg]
  have hleft_bd : ∀ t : ℝ, ‖Φ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      64 * CL * x ^ (9 / 2 : ℝ) * (1 + t ^ 2)⁻¹ := fun t ↦ by
    let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = -1 / 2 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_re; norm_num at hs_re
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs_re; norm_num at hs_re
    have hΦs : Φ s = rankinSelbergContinuation f s * (x : ℂ) ^ (s + 5) /
        ∏ j ∈ Finset.range 6, (s + (j : ℂ)) := by
      dsimp only [Φ]
      rw [entireRankinSelbergReg_eq_sub_one_mul f hs0 hs1]
      have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      field_simp [h1]
    have hprod_ge : (1 / 64 : ℝ) * (1 + t ^ 2) ^ 3 ≤
        ‖∏ j ∈ Finset.range 6, (s + (j : ℂ))‖ := by
      rw [norm_prod]
      have hfac : ∀ j ∈ Finset.range 6,
          Real.sqrt (1 / 4 * (1 + t ^ 2)) ≤ ‖s + (j : ℂ)‖ := fun j _ ↦ by
        rw [Real.sqrt_le_iff]
        refine ⟨norm_nonneg _, ?_⟩
        have hsq : ‖s + (j : ℂ)‖ ^ 2 = (-1 / 2 + (j : ℝ)) ^ 2 + t ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [hs_re, hs_im, sq]
        have hge : (1 / 4 : ℝ) ≤ (-1 / 2 + (j : ℝ)) ^ 2 := by
          rcases j with _ | j'
          · norm_num
          · have : (1 / 2 : ℝ) ≤ -1 / 2 + ((j' + 1 : ℕ) : ℝ) := by
              push_cast; linarith [Nat.cast_nonneg (α := ℝ) j']
            nlinarith
        rw [hsq]; nlinarith
      calc (1 / 64 : ℝ) * (1 + t ^ 2) ^ 3
          = (Real.sqrt (1 / 4 * (1 + t ^ 2))) ^ 6 := by
            rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (by positivity)]; ring
        _ = ∏ _j ∈ Finset.range 6, Real.sqrt (1 / 4 * (1 + t ^ 2)) := by simp
        _ ≤ ∏ j ∈ Finset.range 6, ‖s + (j : ℂ)‖ :=
            real_prod_le_prod (Finset.range 6) (fun _ _ ↦ Real.sqrt_nonneg _) hfac
    have hxp_n : ‖(x : ℂ) ^ (s + 5)‖ = x ^ (9 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,
        show (s + 5).re = 9 / 2 by simp [hs_re]; norm_num]
    rw [hΦs, norm_div, norm_mul, hxp_n]
    have hnum_le : ‖rankinSelbergContinuation f s‖ * x ^ (9 / 2 : ℝ) ≤
        CL * (1 + t ^ 2) ^ 2 * x ^ (9 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (hCL_bd t) (Real.rpow_nonneg hx.le _)
    have hden_pos : 0 < (1 / 64 : ℝ) * (1 + t ^ 2) ^ 3 := by positivity
    calc ‖rankinSelbergContinuation f s‖ * x ^ (9 / 2 : ℝ) /
          ‖∏ j ∈ Finset.range 6, (s + (j : ℂ))‖
        ≤ (CL * (1 + t ^ 2) ^ 2 * x ^ (9 / 2 : ℝ)) / ((1 / 64 : ℝ) * (1 + t ^ 2) ^ 3) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hprod_ge
      _ = 64 * CL * x ^ (9 / 2 : ℝ) * (1 + t ^ 2)⁻¹ := by
          have h1t : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
          field_simp [h1t]
  have hleft_int : Integrable (fun t : ℝ ↦ Φ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    refine (integrable_inv_one_add_sq.const_mul (64 * CL * x ^ (9 / 2 : ℝ))).mono' ?_
      (Eventually.of_forall fun t ↦ by simpa [mul_assoc] using hleft_bd t)
    have hcont : Continuous fun t : ℝ ↦ Φ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      refine ContinuousOn.comp_continuous (s := U \ ({0, 1} : Finset ℂ)) hΦ_diff.continuousOn
        (continuous_const.add (continuous_ofReal.mul continuous_const)) fun t ↦ ?_
      refine ⟨by simp [U]; norm_num, fun hm ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h <;> (have := congrArg Complex.re h; norm_num at this)
    exact hcont.aestronglyMeasurable
  have hright_int : Integrable (fun t : ℝ ↦ Φ ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hbd_R : ∀ t : ℝ, ‖Φ ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        BS * x ^ (7 : ℝ) * 2 ^ 5 * (1 + t ^ 2)⁻¹ := fun t ↦ by
      let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
      have hs_re : s.re = 2 := by simp [s]
      have hs_im : s.im = t := by simp [s]
      have hreg : ‖entireRankinSelbergReg f s‖ ≤ BS * (1 + |t|) ^ 5 := by
        simpa [hs_im] using hBS_bd s (by rw [hs_re]; norm_num) (by rw [hs_re])
      have hxp_n : ‖(x : ℂ) ^ (s + 5)‖ = x ^ (7 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,
          show (s + 5).re = 7 by simp [hs_re]; norm_num]
      have hfac_ge : ∀ a : ℝ, 1 ≤ a → Real.sqrt (1 + t ^ 2) ≤ ‖(a : ℂ) + (t : ℂ) * Complex.I‖ :=
        fun a ha ↦ by
          rw [Real.sqrt_le_iff]
          refine ⟨norm_nonneg _, ?_⟩
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [add_re, ofReal_re, mul_re, Complex.I_re, mul_zero, ofReal_im, Complex.I_im,
            mul_one, sub_zero, add_im, mul_im, zero_add]
          nlinarith
      have hs1_ge : Real.sqrt (1 + t ^ 2) ≤ ‖s - 1‖ := by
        have : s - 1 = ((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by simp [s]; ring
        rw [this]; exact hfac_ge 1 le_rfl
      have hprod_ge : (Real.sqrt (1 + t ^ 2)) ^ 6 ≤ ‖∏ j ∈ Finset.range 6, (s + (j : ℂ))‖ := by
        rw [norm_prod]
        calc (Real.sqrt (1 + t ^ 2)) ^ 6
            = ∏ _j ∈ Finset.range 6, Real.sqrt (1 + t ^ 2) := by simp
          _ ≤ ∏ j ∈ Finset.range 6, ‖s + (j : ℂ)‖ :=
              real_prod_le_prod (Finset.range 6) (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦ by
                have : s + (j : ℂ) = (((2 + (j : ℝ) : ℝ) : ℂ)) + (t : ℂ) * Complex.I := by
                  simp [s]; ring
                rw [this]; exact hfac_ge (2 + (j : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have hden_ge : (Real.sqrt (1 + t ^ 2)) ^ 7 ≤
          ‖(s - 1) * ∏ j ∈ Finset.range 6, (s + (j : ℂ))‖ := by
        rw [norm_mul, pow_succ']
        exact mul_le_mul hs1_ge hprod_ge (by positivity) (norm_nonneg _)
      have h1t_le : (1 + |t|) ^ 5 ≤ 2 ^ 5 * (Real.sqrt (1 + t ^ 2)) ^ 5 := by
        have h1 : 1 + |t| ≤ 2 * Real.sqrt (1 + t ^ 2) := by
          have hsq : (1 + |t|) ^ 2 ≤ (2 * Real.sqrt (1 + t ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
          nlinarith [abs_nonneg t, Real.sqrt_nonneg (1 + t ^ 2)]
        calc (1 + |t|) ^ 5 ≤ (2 * Real.sqrt (1 + t ^ 2)) ^ 5 :=
              pow_le_pow_left₀ (by positivity) h1 5
          _ = 2 ^ 5 * (Real.sqrt (1 + t ^ 2)) ^ 5 := mul_pow _ _ _
      dsimp only [Φ]
      rw [norm_div, norm_mul, hxp_n]
      have hden_pos : 0 < (Real.sqrt (1 + t ^ 2)) ^ 7 := by positivity
      calc ‖entireRankinSelbergReg f s‖ * x ^ (7 : ℝ) /
            ‖(s - 1) * ∏ j ∈ Finset.range 6, (s + (j : ℂ))‖
          ≤ (BS * (2 ^ 5 * (Real.sqrt (1 + t ^ 2)) ^ 5) * x ^ (7 : ℝ)) /
              (Real.sqrt (1 + t ^ 2)) ^ 7 :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right
                (hreg.trans (mul_le_mul_of_nonneg_left h1t_le hBS_pos.le))
                (Real.rpow_nonneg hx.le _))
              hden_pos hden_ge
        _ = BS * x ^ (7 : ℝ) * 2 ^ 5 * (1 + t ^ 2)⁻¹ := by
            have hsr : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hsq : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
            rw [show (Real.sqrt (1 + t ^ 2)) ^ 7 =
              (Real.sqrt (1 + t ^ 2)) ^ 5 * (Real.sqrt (1 + t ^ 2)) ^ 2 by ring, hsq]
            have h1t : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
            field_simp [hsr, h1t]
    refine (integrable_inv_one_add_sq.const_mul (BS * x ^ (7 : ℝ) * 2 ^ 5)).mono' ?_
      (Eventually.of_forall fun t ↦ by simpa [mul_assoc] using hbd_R t)
    have hcont : Continuous fun t : ℝ ↦ Φ ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      refine ContinuousOn.comp_continuous (s := U \ ({0, 1} : Finset ℂ)) hΦ_diff.continuousOn
        (continuous_const.add (continuous_ofReal.mul continuous_const)) fun t ↦ ?_
      refine ⟨by simp [U]; norm_num, fun hm ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h <;> (have := congrArg Complex.re h; norm_num at this)
    exact hcont.aestronglyMeasurable
  have hrect_eq : ∀ T : ℝ, 0 < T →
      (∫ u in (-1 / 2 : ℝ)..2, Φ ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ u in (-1 / 2 : ℝ)..2, Φ ((u : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-T)..T, Φ ((2 : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-T)..T, Φ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I *
        (entireRankinSelbergReg f 1 * (x : ℂ) ^ 6 / 720 -
          entireRankinSelbergReg f 0 * (x : ℂ) ^ 5 / 120) := by
    intro T hT
    set z : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    set w : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
    have hzre : z.re = -1 / 2 := by simp [z]
    have hzim : z.im = -T := by simp [z]
    have hwre : w.re = 2 := by simp [w]
    have hwim : w.im = T := by simp [w]
    have h0_mem : (0 : ℂ) ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im :=
      ⟨by simp [hzre, hwre]; norm_num, by simp [hzim, hwim, hT]⟩
    have h1_mem : (1 : ℂ) ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im :=
      ⟨by simp [hzre, hwre]; norm_num, by simp [hzim, hwim, hT]⟩
    have h0_not_fr : (0 : ℂ) ∉ frontier (Complex.Rectangle z w) := by
      have hint := h0_mem
      rw [← Complex.interior_rectangle (by linarith) (by linarith)] at hint
      exact Set.disjoint_left.1 disjoint_interior_frontier hint
    have h1_not_fr : (1 : ℂ) ∉ frontier (Complex.Rectangle z w) := by
      have hint := h1_mem
      rw [← Complex.interior_rectangle (by linarith) (by linarith)] at hint
      exact Set.disjoint_left.1 disjoint_interior_frontier hint
    have hrect_sub : Complex.Rectangle z w ⊆ U := fun s hs ↦ by
      have hre := hs.1
      rw [Set.uIcc_of_le (by linarith : z.re ≤ w.re)] at hre
      simp only [U, Set.mem_ofPred_eq]; linarith [hre.1, hzre]
    have hfr_sub : frontier (Complex.Rectangle z w) ⊆ Complex.Rectangle z w :=
      (isClosed_uIcc.reProdIm isClosed_uIcc).frontier_subset
    have hoff : ∀ t ∈ Set.uIcc (0 : ℝ) 4,
        Complex.rectBoundary z w t ∉ (({0, 1} : Finset ℂ) : Set ℂ) := fun t _ ht ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h
      · exact h0_not_fr (h ▸ Complex.rectBoundary_mem_frontier t)
      · exact h1_not_fr (h ▸ Complex.rectBoundary_mem_frontier t)
    have hcont_fr : ContinuousOn Φ (frontier (Complex.Rectangle z w)) :=
      (hΦ_diff.mono fun u hu ↦ ⟨hrect_sub (hfr_sub hu), by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact h0_not_fr hu
        · exact h1_not_fr hu⟩).continuousOn
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      hU_open hΦ_diff (fun u hu _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hΦ_mero0
        · exact hΦ_mero1)
      (Complex.isPiecewiseC1On_rectBoundary z w)
      (fun t _ ↦ hrect_sub (hfr_sub (Complex.rectBoundary_mem_frontier t)))
      (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four]) hoff
      (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
    rw [Complex.integral_rectBoundary hcont_fr] at hres
    simp only [hzre, hzim, hwre, hwim, Finset.sum_pair (zero_ne_one : (0 : ℂ) ≠ 1), smul_eq_mul,
      TauCeti.Contour.windingNumber_rectBoundary_eq_one h0_mem,
      TauCeti.Contour.windingNumber_rectBoundary_eq_one h1_mem, one_mul, hres0, hres1] at hres
    have hcast : (((2 : ℝ) : ℂ)) = (2 : ℂ) := by norm_num
    rw [hcast] at hres
    convert hres using 1
    ring
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ ↦
        ∫ u in (-1 / 2 : ℝ)..2, Φ ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    let Mx : ℝ := max (x ^ (9 / 2 : ℝ)) (x ^ (7 : ℝ))
    have hMx_pos : 0 < Mx := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) (le_max_left _ _)
    have hlim0 : Tendsto (fun T : ℝ ↦ (5 / 2 : ℝ) * (BS * 2 ^ 5 * Mx / T ^ 2)) atTop (𝓝 0) := by
      have hT2 : Tendsto (fun T : ℝ ↦ (T ^ 2 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h0 : Tendsto (fun T : ℝ ↦ (5 / 2 : ℝ) * (BS * 2 ^ 5 * Mx * (T ^ 2)⁻¹)) atTop (𝓝 0) := by
        simpa [mul_zero] using (hT2.const_mul (BS * 2 ^ 5 * Mx)).const_mul (5 / 2 : ℝ)
      exact h0.congr fun T ↦ by ring
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := BS * 2 ^ 5 * Mx / T ^ 2) fun u hu ↦ ?_).trans_eq (by
        rw [show |(2 : ℝ) - (-1 / 2)| = 5 / 2 by norm_num]; ring)
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 2)] at hu
    let s : ℂ := (u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I
    have hs_re : s.re = u := by simp [s]
    have hs_im : |s.im| = T := by
      have him : s.im = sgn * T := by simp [s]
      rw [him, abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
    have hreg : ‖entireRankinSelbergReg f s‖ ≤ BS * (2 * T) ^ 5 := by
      have h1 := hBS_bd s (by rw [hs_re]; linarith [hu.1]) (by rw [hs_re]; linarith [hu.2])
      rw [hs_im] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) 5) hBS_pos.le)
    have hxp_le : ‖(x : ℂ) ^ (s + 5)‖ ≤ Mx := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, show (s + 5).re = u + 5 by simp [hs_re]]
      rcases le_or_gt 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hu.2])).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith [hu.1])).trans
          (le_max_left _ _)
    have hden_ge : T ^ 7 ≤ ‖(s - 1) * ∏ j ∈ Finset.range 6, (s + (j : ℂ))‖ := by
      rw [norm_mul, norm_prod, pow_succ']
      have h1 : T ≤ ‖s - 1‖ := by
        calc T = |(s - 1).im| := by simpa using hs_im.symm
          _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
      have h6 : T ^ 6 ≤ ∏ j ∈ Finset.range 6, ‖s + (j : ℂ)‖ := by
        calc T ^ 6 = ∏ _j ∈ Finset.range 6, T := by simp
          _ ≤ ∏ j ∈ Finset.range 6, ‖s + (j : ℂ)‖ :=
              real_prod_le_prod (Finset.range 6) (fun _ _ ↦ hT_pos.le) fun j _ ↦ by
                calc T = |(s + (j : ℂ)).im| := by simpa using hs_im.symm
                  _ ≤ ‖s + (j : ℂ)‖ := Complex.abs_im_le_norm _
      exact mul_le_mul h1 h6 (by positivity) (norm_nonneg _)
    change ‖Φ s‖ ≤ _
    dsimp only [Φ]
    rw [norm_div, norm_mul]
    calc ‖entireRankinSelbergReg f s‖ * ‖(x : ℂ) ^ (s + 5)‖ /
          ‖(s - 1) * ∏ j ∈ Finset.range 6, (s + (j : ℂ))‖
        ≤ (BS * (2 * T) ^ 5 * Mx) / T ^ 7 :=
          div_le_div₀ (by positivity)
            (mul_le_mul hreg hxp_le (norm_nonneg _) (by positivity))
            (by positivity) hden_ge
      _ = BS * 2 ^ 5 * Mx / T ^ 2 := by
          rw [mul_pow]; field_simp [hT_pos.ne']
  have hlim_R := MeasureTheory.intervalIntegral_tendsto_integral
    hright_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_L := MeasureTheory.intervalIntegral_tendsto_integral
    hleft_int tendsto_neg_atTop_atBot tendsto_id
  have hbot0 : Tendsto (fun T : ℝ ↦
      ∫ u in (-1 / 2 : ℝ)..2, Φ ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa [neg_mul, one_mul] using hhoriz (-1) (by norm_num)
  have htop0 : Tendsto (fun T : ℝ ↦
      ∫ u in (-1 / 2 : ℝ)..2, Φ ((u : ℂ) + (T : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa [one_mul] using hhoriz 1 (by norm_num)
  have hres_lim := tendsto_nhds_unique
    (((hbot0.sub htop0).add (hlim_R.const_mul Complex.I)).sub (hlim_L.const_mul Complex.I))
    (tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
      simpa only [id_eq] using (hrect_eq T hT).symm))
  simp only [sub_self, zero_add] at hres_lim
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiff_C : (rankinRieszSum f x : ℂ) -
      (entireRankinSelbergReg f 1 * (x : ℂ) ^ 6 / 720 -
        entireRankinSelbergReg f 0 * (x : ℂ) ^ 5 / 120) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, Φ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    rw [hPerron]
    set IR : ℂ := ∫ t : ℝ, Φ ((2 : ℂ) + (t : ℂ) * Complex.I)
    set IL : ℂ := ∫ t : ℝ, Φ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    have hdiv := congrArg (fun z : ℂ ↦ z / (2 * (Real.pi : ℂ) * Complex.I)) hres_lim
    rw [mul_div_cancel_left₀ _ h2piI] at hdiv
    have hdiv' : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * IR - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * IL =
        entireRankinSelbergReg f 1 * (x : ℂ) ^ 6 / 720 -
          entireRankinSelbergReg f 0 * (x : ℂ) ^ 5 / 120 := by
      rw [← hdiv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      field_simp [h2pi, Complex.I_ne_zero]
    linear_combination hdiv'
  have hre_diff : rankinRieszSum f x - (A * x ^ 6 + B₀ * x ^ 5) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, Φ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by
    have hre := congrArg Complex.re hdiff_C
    rw [← hre]
    dsimp only [A, B₀]
    simp only [sub_re, ofReal_re, div_ofNat_re, mul_re, ← Complex.ofReal_pow, ofReal_im,
      mul_zero, sub_zero]
    ring
  rw [hre_diff]
  calc |(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, Φ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re|
      ≤ ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, Φ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
    _ = (2 * Real.pi)⁻¹ *
          ‖∫ t : ℝ, Φ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ (2 * Real.pi)⁻¹ *
          ∫ t : ℝ, ‖Φ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, (64 * CL * x ^ (9 / 2 : ℝ)) * (1 + t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (MeasureTheory.integral_mono hleft_int.norm
            (integrable_inv_one_add_sq.const_mul _) hleft_bd) (by positivity)
    _ = E * x ^ (9 / 2 : ℝ) := by
        rw [MeasureTheory.integral_const_mul]; dsimp only [E]; ring

end ContourShift

/-! ### 3. 5th-Order Forward-Difference Tauberian Extraction -/

section ForwardDifference

private def fwdDiff (h : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | m + 1, g => fun x ↦ fwdDiff h m g (x + h) - fwdDiff h m g x

private lemma fwdDiff_add (h : ℝ) (m : ℕ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    fwdDiff h m (fun y ↦ g₁ y + g₂ y) x = fwdDiff h m g₁ x + fwdDiff h m g₂ x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih]; ring

private lemma fwdDiff_sub (h : ℝ) (m : ℕ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    fwdDiff h m (fun y ↦ g₁ y - g₂ y) x = fwdDiff h m g₁ x - fwdDiff h m g₂ x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih]; ring

private lemma fwdDiff_const_mul (h : ℝ) (m : ℕ) (c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    fwdDiff h m (fun y ↦ c * g y) x = c * fwdDiff h m g x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih]; ring

private lemma fwdDiff_sum {ι : Type*} (s : Finset ι) (h : ℝ) (m : ℕ) (G : ι → ℝ → ℝ) (x : ℝ) :
    fwdDiff h m (fun y ↦ ∑ i ∈ s, G i y) x = ∑ i ∈ s, fwdDiff h m (G i) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih, Finset.sum_sub_distrib]

private lemma fwdDiff_shift (h : ℝ) (m : ℕ) (g : ℝ → ℝ) (a x : ℝ) :
    fwdDiff h m (fun y ↦ g (y - a)) x = fwdDiff h m g (x - a) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [fwdDiff, ih]
    rw [show x + h - a = (x - a) + h by ring]

private lemma fwdDiff_congr (h : ℝ) (m : ℕ) {g₁ g₂ : ℝ → ℝ} {x : ℝ} (hh : 0 ≤ h)
    (heq : ∀ y, x ≤ y → y ≤ x + (m : ℝ) * h → g₁ y = g₂ y) :
    fwdDiff h m g₁ x = fwdDiff h m g₂ x := by
  induction m generalizing x with
  | zero => exact heq x le_rfl (by simp)
  | succ m ih =>
    simp only [fwdDiff]
    have h1 := ih (x := x + h) fun y hy1 hy2 ↦ heq y (by linarith) (by push_cast; linarith)
    have h2 := ih (x := x) fun y hy1 hy2 ↦ heq y hy1 (by push_cast; linarith)
    rw [h1, h2]

private lemma abs_fwdDiff_le (h : ℝ) (m : ℕ) {g : ℝ → ℝ} {x M : ℝ} (hh : 0 ≤ h)
    (hbd : ∀ y, x ≤ y → y ≤ x + (m : ℝ) * h → |g y| ≤ M) :
    |fwdDiff h m g x| ≤ (2 : ℝ) ^ m * M := by
  induction m generalizing x with
  | zero => simpa [fwdDiff] using hbd x le_rfl (by simp)
  | succ m ih =>
    simp only [fwdDiff]
    have h1 := ih (x := x + h) fun y hy1 hy2 ↦ hbd y (by linarith) (by push_cast; linarith)
    have h2 := ih (x := x) fun y hy1 hy2 ↦ hbd y hy1 (by push_cast; linarith)
    calc |fwdDiff h m g (x + h) - fwdDiff h m g x|
        ≤ |fwdDiff h m g (x + h)| + |fwdDiff h m g x| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ m * M + (2 : ℝ) ^ m * M := add_le_add h1 h2
      _ = (2 : ℝ) ^ (m + 1) * M := by ring

private lemma fwdDiff_five_pow_five (h x : ℝ) :
    fwdDiff h 5 (fun y ↦ y ^ 5) x = 120 * h ^ 5 := by
  simp only [fwdDiff]; ring

private lemma fwdDiff_five_pow_six (h x : ℝ) :
    fwdDiff h 5 (fun y ↦ y ^ 6) x = 720 * h ^ 5 * (x + (5 / 2 : ℝ) * h) := by
  simp only [fwdDiff]; ring

private def truncPow (m : ℕ) (y : ℝ) : ℝ :=
  (max y 0) ^ m / (Nat.factorial m : ℝ)

private lemma continuous_truncPow (m : ℕ) : Continuous (truncPow m) := by
  unfold truncPow; fun_prop

private lemma hasDerivAt_truncPow_succ {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    HasDerivAt (truncPow (m + 1)) (truncPow m y) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hev : truncPow (m + 1) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hy] with u hu
      simp [truncPow, max_eq_right hu.le, zero_pow (Nat.succ_ne_zero m)]
    have hval : truncPow m y = 0 := by
      simp [truncPow, max_eq_right hy.le, zero_pow (by omega : m ≠ 0)]
    rw [hval]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
  · have hval : truncPow m 0 = 0 := by simp [truncPow, zero_pow (by omega : m ≠ 0)]
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| ^ m) (fun t ↦ ?_) ?_
    · rcases eq_or_ne t 0 with rfl | ht
      · simp [truncPow, zero_pow (Nat.succ_ne_zero m), zero_pow (by omega : m ≠ 0)]
      · simp only [zero_add, truncPow, max_self, zero_pow (Nat.succ_ne_zero m), zero_div,
          sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, abs_div, abs_pow,
          Nat.abs_cast]
        have hle : |max t 0| ≤ |t| := by
          rcases le_or_gt t 0 with h | h
          · simp [max_eq_right h]
          · simp [max_eq_left h.le]
        have hfac : (1 : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) := mod_cast Nat.factorial_pos (m + 1)
        calc |t|⁻¹ * (|max t 0| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
            ≤ |t|⁻¹ * (|t| ^ (m + 1) / 1) := by gcongr
          _ = |t| ^ m := by
              rw [div_one, pow_succ', ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
    · have hcont0 : ContinuousAt (fun t : ℝ ↦ |t| ^ m) 0 :=
        ((continuous_abs : Continuous fun t : ℝ ↦ |t|).pow m).continuousAt
      simpa [zero_pow (by omega : m ≠ 0)] using hcont0.tendsto.mono_left nhdsWithin_le_nhds
  · have hev : truncPow (m + 1) =ᶠ[𝓝 y] fun u ↦ u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
      filter_upwards [lt_mem_nhds hy] with u hu
      simp [truncPow, max_eq_left hu.le]
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
        (y ^ m / (Nat.factorial m : ℝ)) y := by
      convert (hasDerivAt_pow (m + 1) y).div_const (Nat.factorial (m + 1) : ℝ) using 1
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hmf]
    have hval : truncPow m y = y ^ m / (Nat.factorial m : ℝ) := by
      simp [truncPow, max_eq_left hy.le]
    rw [hval]
    exact hd.congr_of_eventuallyEq hev

private lemma fwdDiff_one_truncPow_succ {m : ℕ} (hm : 1 ≤ m) (h y : ℝ) :
    fwdDiff h 1 (truncPow (m + 1)) y = ∫ t in (0 : ℝ)..h, truncPow m (y + t) := by
  simp only [fwdDiff]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := y + h)
    (fun u _ ↦ hasDerivAt_truncPow_succ hm u) ((continuous_truncPow m).intervalIntegrable _ _)
  rw [← hftc, intervalIntegral.integral_comp_add_left (truncPow m) y, add_zero]

private lemma fwdDiff_integral_comm (h : ℝ) (k : ℕ) {G : ℝ → ℝ} (hG : Continuous G) (y : ℝ) :
    fwdDiff h k (fun z ↦ ∫ t in (0 : ℝ)..h, G (z + t)) y =
      ∫ t in (0 : ℝ)..h, fwdDiff h k G (y + t) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih]
    have hcont : Continuous fun z : ℝ ↦ fwdDiff h k G z := by
      clear ih
      induction k with
      | zero => exact hG
      | succ j ihj =>
        exact (ihj.comp (continuous_id.add continuous_const)).sub ihj
    exact (intervalIntegral.integral_sub
      ((hcont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      ((hcont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)).symm.trans
      (intervalIntegral.integral_congr fun t _ ↦ by
        simp only [Function.comp_apply, Pi.add_apply, id_eq]
        rw [show y + h + t = y + t + h by ring])

private lemma fwdDiff_comm_one (h : ℝ) (k : ℕ) (g : ℝ → ℝ) (y : ℝ) :
    fwdDiff h (k + 1) g y = fwdDiff h k (fwdDiff h 1 g) y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    change fwdDiff h (k + 1) g (y + h) - fwdDiff h (k + 1) g y =
      fwdDiff h k (fwdDiff h 1 g) (y + h) - fwdDiff h k (fwdDiff h 1 g) y
    rw [ih, ih]

private lemma fwdDiff_truncPow_props {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 0 ≤ h) :
    ∀ y : ℝ,
      0 ≤ fwdDiff h m (truncPow m) y ∧
      fwdDiff h m (truncPow m) y ≤ h ^ m ∧
      (0 ≤ y → fwdDiff h m (truncPow m) y = h ^ m) ∧
      (y + (m : ℝ) * h ≤ 0 → fwdDiff h m (truncPow m) y = 0) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction r with
  | zero =>
    intro y
    have hdef : fwdDiff h 1 (truncPow 1) y = max (y + h) 0 - max y 0 := by
      simp [fwdDiff, truncPow]
    rw [hdef, pow_one, Nat.cast_one, one_mul]
    refine ⟨?_, ?_, fun hy ↦ ?_, fun hyh ↦ ?_⟩
    · linarith [max_le_max_right (0 : ℝ) (by linarith : y ≤ y + h)]
    · rcases le_or_gt (y + h) 0 with h1 | h1
      · rw [max_eq_right h1, max_eq_right (by linarith)]; linarith
      · rw [max_eq_left h1.le]; linarith [le_max_left y 0]
    · rw [max_eq_left (by linarith), max_eq_left hy]; ring
    · rw [max_eq_right hyh, max_eq_right (by linarith)]; ring
  | succ r ih =>
    intro y
    have hm1 : 1 ≤ r + 1 := by omega
    have hstep : fwdDiff h (r + 2) (truncPow (r + 2)) y =
        ∫ t in (0 : ℝ)..h, fwdDiff h (r + 1) (truncPow (r + 1)) (y + t) := by
      rw [fwdDiff_comm_one]
      have heq : fwdDiff h 1 (truncPow (r + 2)) =
          fun z ↦ ∫ t in (0 : ℝ)..h, truncPow (r + 1) (z + t) :=
        funext fun z ↦ fwdDiff_one_truncPow_succ hm1 h z
      rw [heq, fwdDiff_integral_comm h (r + 1) (continuous_truncPow (r + 1)) y]
    have hcont_ih : Continuous fun t : ℝ ↦ fwdDiff h (r + 1) (truncPow (r + 1)) (y + t) := by
      have hG : Continuous (truncPow (r + 1)) := continuous_truncPow (r + 1)
      have hfd : ∀ k, Continuous fun z : ℝ ↦ fwdDiff h k (truncPow (r + 1)) z := fun k ↦ by
        induction k with
        | zero => exact hG
        | succ j ihj => exact (ihj.comp (continuous_id.add continuous_const)).sub ihj
      exact (hfd (r + 1)).comp (continuous_const.add continuous_id)
    rw [hstep]
    refine ⟨?_, ?_, fun hy ↦ ?_, fun hyh ↦ ?_⟩
    · exact intervalIntegral.integral_nonneg hh fun t _ ↦ (ih (y + t)).1
    · calc ∫ t in (0 : ℝ)..h, fwdDiff h (r + 1) (truncPow (r + 1)) (y + t)
          ≤ ∫ _t in (0 : ℝ)..h, h ^ (r + 1) :=
            intervalIntegral.integral_mono_on hh (hcont_ih.intervalIntegrable _ _)
              intervalIntegrable_const fun t _ ↦ (ih (y + t)).2.1
        _ = h ^ (r + 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    · have hcongr : ∫ t in (0 : ℝ)..h, fwdDiff h (r + 1) (truncPow (r + 1)) (y + t) =
          ∫ _t in (0 : ℝ)..h, h ^ (r + 1) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hh] at ht
          exact (ih (y + t)).2.2.1 (by linarith [ht.1])
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    · have hcongr : ∫ t in (0 : ℝ)..h, fwdDiff h (r + 1) (truncPow (r + 1)) (y + t) =
          ∫ _t in (0 : ℝ)..h, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hh] at ht
          refine (ih (y + t)).2.2.2 ?_
          push_cast at hyh ⊢
          linarith [ht.2]
      rw [hcongr, intervalIntegral.integral_zero]

private lemma rankinRieszSum_eq_truncPow_sum {N : ℕ} {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {y : ℝ} (hy : 0 < y) {M : ℕ}
    (hM : ⌊y⌋₊ ≤ M) :
    rankinRieszSum f y = ∑ n ∈ Finset.Icc 1 M, rankinConvolutionCoeff f n * truncPow 5 (y - n) := by
  dsimp only [rankinRieszSum]
  rw [Finset.mul_sum]
  symm
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hM) fun n hn hnot ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun n hn ↦ ?_)
  · simp only [Finset.mem_Icc] at hn hnot
    have hlt : y < (n : ℝ) := (Nat.floor_lt hy.le).mp (by omega)
    simp [truncPow, max_eq_right (by linarith : y - (n : ℝ) ≤ 0)]
  · simp only [Finset.mem_Icc] at hn
    have hle : (n : ℝ) ≤ y := (Nat.le_floor_iff hy.le).mp hn.2
    simp only [truncPow, max_eq_left (by linarith : 0 ≤ y - (n : ℝ))]
    ring

/-- **Rankin–Selberg Power-Saving Fourier Coefficient Bound for Cusp Forms**
(Rankin 1939; Selberg 1940): for every level $N \ge 1$, weight $k \ge 2$, nebentypus $\chi$,
and cusp form $f \in S_k(\Gamma_1(N), \chi)$, there exists $C > 0$ such that
$$\|(q\text{-}\mathrm{coeff}_n)(f)\| \le C \, n^{k/2 - 1/8}$$
for all $n \ge 1$. -/
theorem rankin_cuspForm_qExpansion_coeff_bound {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    {χ : (ZMod N)ˣ →* ℂˣ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(qExpansion 1 f).coeff n‖ ≤ C * (n : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) := by
  obtain ⟨A, B₀, E, hE_nn, hF_asymp⟩ := exists_rankinRieszSum_asymp hk f hfχ
  let S : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rankinConvolutionCoeff f n
  have hS_sandwich : ∀ x h : ℝ, 0 < x → 0 < h →
      h ^ 5 * S x ≤ fwdDiff h 5 (rankinRieszSum f) x ∧
        fwdDiff h 5 (rankinRieszSum f) x ≤ h ^ 5 * S (x + 5 * h) := fun x h hx hh ↦ by
    let M : ℕ := ⌊x + 5 * h⌋₊
    have hcongr : fwdDiff h 5 (rankinRieszSum f) x =
        fwdDiff h 5 (fun y ↦ ∑ n ∈ Finset.Icc 1 M,
          rankinConvolutionCoeff f n * truncPow 5 (y - n)) x :=
      fwdDiff_congr h 5 hh.le fun y hy1 hy2 ↦
        rankinRieszSum_eq_truncPow_sum f (lt_of_lt_of_le hx hy1)
          (Nat.floor_mono (by simpa using hy2))
    rw [hcongr, fwdDiff_sum]
    have hterm : ∀ n : ℕ, fwdDiff h 5 (fun y ↦ rankinConvolutionCoeff f n * truncPow 5 (y - n)) x =
        rankinConvolutionCoeff f n * fwdDiff h 5 (truncPow 5) (x - n) := fun n ↦ by
      rw [fwdDiff_const_mul, fwdDiff_shift]
    simp_rw [hterm]
    have hprops := fun n : ℕ ↦ fwdDiff_truncPow_props (m := 5) (by omega) hh.le (x - (n : ℝ))
    constructor
    · rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
        fun n _ _ ↦ mul_nonneg (rankinConvolutionCoeff_nonneg f n) (hprops n).1).trans'
        (le_of_eq (Finset.sum_congr rfl fun n hn ↦ ?_))
      rw [Finset.mem_Icc] at hn
      have hle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hn.2
      rw [(hprops n).2.2.1 (by linarith), mul_comm]
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      exact (mul_le_mul_of_nonneg_left (hprops n).2.1 (rankinConvolutionCoeff_nonneg f n)).trans_eq
        (mul_comm _ _)
  have hfd_asymp : ∀ x h : ℝ, 0 < x → 0 < h →
      |fwdDiff h 5 (rankinRieszSum f) x -
          (A * (720 * h ^ 5 * (x + (5 / 2 : ℝ) * h)) + B₀ * (120 * h ^ 5))| ≤
        32 * E * (x + 5 * h) ^ (9 / 2 : ℝ) := fun x h hx hh ↦ by
    have hpoly : fwdDiff h 5 (fun y ↦ A * y ^ 6 + B₀ * y ^ 5) x =
        A * (720 * h ^ 5 * (x + (5 / 2 : ℝ) * h)) + B₀ * (120 * h ^ 5) := by
      rw [fwdDiff_add, fwdDiff_const_mul, fwdDiff_const_mul,
        fwdDiff_five_pow_six, fwdDiff_five_pow_five]
    rw [← hpoly, ← fwdDiff_sub]
    have hbd := abs_fwdDiff_le h 5 (g := fun y ↦ rankinRieszSum f y - (A * y ^ 6 + B₀ * y ^ 5))
      (x := x) (M := E * (x + 5 * h) ^ (9 / 2 : ℝ)) hh.le fun y hy1 hy2 ↦ by
        have hy_pos : 0 < y := lt_of_lt_of_le hx hy1
        have hy_le : y ≤ x + 5 * h := by simpa using hy2
        exact (hF_asymp y hy_pos).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hy_pos.le hy_le (by norm_num)) hE_nn)
    simpa [show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num, mul_assoc] using hbd
  let K_tail : ℝ := 720 * |A| * 6 + 64 * E * (6 : ℝ) ^ (9 / 2 : ℝ)
  have hK_tail_nn : 0 ≤ K_tail := by positivity
  have hc_large : ∀ n : ℕ, 10000 ≤ n →
      rankinConvolutionCoeff f n ≤ K_tail * (n : ℝ) ^ (3 / 4 : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := mod_cast (by omega : 1 ≤ n)
    let h : ℝ := (n : ℝ) ^ (3 / 4 : ℝ)
    have hh_pos : 0 < h := Real.rpow_pos_of_pos hn_pos _
    have hh1 : 1 ≤ h := Real.one_le_rpow hn1 (by norm_num)
    have h10 : (10 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h10_4 : (10 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by
        have : (10000 : ℝ) ≤ (n : ℝ) := mod_cast hn
        norm_num at this ⊢; linarith
      calc (10 : ℝ) = ((10 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h10_4 (by norm_num)
    have h5h_le : 5 * h ≤ (n : ℝ) / 2 := by
      have hmul : h * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
        dsimp only [h]; rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith
    let x₀ : ℝ := (n : ℝ) - 1 - 5 * h
    have hx₀_pos : 0 < x₀ := by
      have _hn4 : (4 : ℝ) ≤ (n : ℝ) := mod_cast (by omega : 4 ≤ n)
      dsimp only [x₀]; linarith
    have hx₀_add : x₀ + 5 * h = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; dsimp only [x₀]; ring
    have hSn : h ^ 5 * S (n : ℝ) ≤
        A * (720 * h ^ 5 * ((n : ℝ) + (5 / 2 : ℝ) * h)) + B₀ * (120 * h ^ 5) +
          32 * E * ((n : ℝ) + 5 * h) ^ (9 / 2 : ℝ) := by
      have h1 := (hS_sandwich (n : ℝ) h hn_pos hh_pos).1
      have h2 := (abs_le.mp (hfd_asymp (n : ℝ) h hn_pos hh_pos)).2
      linarith
    have hSn1 : A * (720 * h ^ 5 * (x₀ + (5 / 2 : ℝ) * h)) + B₀ * (120 * h ^ 5) -
          32 * E * (x₀ + 5 * h) ^ (9 / 2 : ℝ) ≤ h ^ 5 * S ((n - 1 : ℕ) : ℝ) := by
      have h1 := (hS_sandwich x₀ h hx₀_pos hh_pos).2
      rw [hx₀_add] at h1
      have h2 := (abs_le.mp (hfd_asymp x₀ h hx₀_pos hh_pos)).1
      linarith
    have hdiff_S : S (n : ℝ) - S ((n - 1 : ℕ) : ℝ) = rankinConvolutionCoeff f n := by
      dsimp only [S]
      rw [Nat.floor_natCast, Nat.floor_natCast,
        show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) from by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
    have hsub : h ^ 5 * rankinConvolutionCoeff f n ≤
        A * (720 * h ^ 5 * (1 + 5 * h)) +
          32 * E * ((n : ℝ) + 5 * h) ^ (9 / 2 : ℝ) +
          32 * E * (x₀ + 5 * h) ^ (9 / 2 : ℝ) := by
      have hrew : h ^ 5 * rankinConvolutionCoeff f n = h ^ 5 * S (n : ℝ) -
          h ^ 5 * S ((n - 1 : ℕ) : ℝ) := by rw [← mul_sub, hdiff_S]
      rw [hrew]
      have _hlin : (A * (720 * h ^ 5 * ((n : ℝ) + (5 / 2 : ℝ) * h)) + B₀ * (120 * h ^ 5)) -
          (A * (720 * h ^ 5 * (x₀ + (5 / 2 : ℝ) * h)) + B₀ * (120 * h ^ 5)) =
          A * (720 * h ^ 5 * (1 + 5 * h)) := by dsimp only [x₀]; ring
      linarith
    have h6n1 : (n : ℝ) + 5 * h ≤ 6 * (n : ℝ) := by linarith
    have h6n2 : x₀ + 5 * h ≤ 6 * (n : ℝ) := by dsimp only [x₀]; linarith
    have hpow1 : ((n : ℝ) + 5 * h) ^ (9 / 2 : ℝ) ≤ (6 : ℝ) ^ (9 / 2 : ℝ) * (n : ℝ) ^ (9 / 2 : ℝ) :=
      (Real.rpow_le_rpow (by positivity) h6n1 (by norm_num)).trans_eq
        (Real.mul_rpow (by norm_num) hn_pos.le)
    have hpow2 : (x₀ + 5 * h) ^ (9 / 2 : ℝ) ≤ (6 : ℝ) ^ (9 / 2 : ℝ) * (n : ℝ) ^ (9 / 2 : ℝ) :=
      (Real.rpow_le_rpow (by positivity) h6n2 (by norm_num)).trans_eq
        (Real.mul_rpow (by norm_num) hn_pos.le)
    have hA_bd : A * (720 * h ^ 5 * (1 + 5 * h)) ≤ 720 * |A| * 6 * h ^ 6 := by
      have hle1 : A ≤ |A| := le_abs_self A
      have h15 : 1 + 5 * h ≤ 6 * h := by linarith
      calc A * (720 * h ^ 5 * (1 + 5 * h))
          ≤ |A| * (720 * h ^ 5 * (1 + 5 * h)) :=
            mul_le_mul_of_nonneg_right hle1 (by positivity)
        _ ≤ |A| * (720 * h ^ 5 * (6 * h)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h15 (by positivity)) (abs_nonneg A)
        _ = 720 * |A| * 6 * h ^ 6 := by ring
    have hdiv : (n : ℝ) ^ (9 / 2 : ℝ) / h ^ 5 = h := by
      dsimp only [h]
      rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 5, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_sub hn_pos]
      norm_num
    have h5pos : 0 < h ^ 5 := pow_pos hh_pos 5
    refine le_of_mul_le_mul_right ?_ h5pos
    calc rankinConvolutionCoeff f n * h ^ 5
        = h ^ 5 * rankinConvolutionCoeff f n := mul_comm _ _
      _ ≤ 720 * |A| * 6 * h ^ 6 + 64 * E * (6 : ℝ) ^ (9 / 2 : ℝ) * (n : ℝ) ^ (9 / 2 : ℝ) := by
          nlinarith [hsub, hA_bd, hpow1, hpow2]
      _ = K_tail * (n : ℝ) ^ (3 / 4 : ℝ) * h ^ 5 := by
          have h9 : (n : ℝ) ^ (9 / 2 : ℝ) = h * h ^ 5 :=
            (div_mul_cancel₀ _ h5pos.ne').symm.trans (by rw [hdiv])
          rw [h9]; dsimp only [K_tail, h]; ring
  let K_small : ℝ := (Finset.range 10000).sup' ⟨0, by simp⟩ fun m ↦ rankinConvolutionCoeff f m
  let K : ℝ := max K_tail K_small + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ max K_tail K_small := le_trans hK_tail_nn (le_max_left _ _)
    dsimp only [K]; linarith
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hc_le : rankinConvolutionCoeff f n ≤ K * (n : ℝ) ^ (3 / 4 : ℝ) := by
    by_cases hbig : 10000 ≤ n
    · exact (hc_large n hbig).trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _) (by dsimp only [K]; linarith)) (by positivity))
    · have hlt : n < 10000 := by omega
      have hle_s : rankinConvolutionCoeff f n ≤ K_small :=
        Finset.le_sup' (f := fun m ↦ rankinConvolutionCoeff f m) (Finset.mem_range.mpr hlt)
      have hr1 : 1 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      calc rankinConvolutionCoeff f n
          ≤ K_small * 1 := by linarith
        _ ≤ K * (n : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul (le_trans (le_max_right _ _) (by dsimp only [K]; linarith)) hr1
              zero_le_one hK_pos.le
  have hnsq := (rankinNormSqCoeff_le_rankinConvolutionCoeff f (by omega)).trans hc_le
  dsimp only [rankinNormSqCoeff] at hnsq
  rw [ite_eq_right (by omega : n ≠ 0),
    div_le_iff₀ (zpow_pos hn_pos ((k : ℤ) - 1))] at hnsq
  have hexp : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ ((k : ℤ) - 1) =
      ((n : ℝ) ^ ((k : ℝ) / 2 - 1 / 8)) ^ 2 := by
    rw [← Real.rpow_intCast (n : ℝ) ((k : ℤ) - 1), ← Real.rpow_add hn_pos,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
    congr 1; push_cast; ring
  have hsq : ‖(qExpansion 1 f).coeff n‖ ^ 2 ≤
      (Real.sqrt K * (n : ℝ) ^ ((k : ℝ) / 2 - 1 / 8)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK_pos.le, ← hexp]
    simpa [mul_assoc] using hnsq
  nlinarith [norm_nonneg ((qExpansion 1 f).coeff n),
    mul_nonneg (Real.sqrt_nonneg K) (Real.rpow_nonneg hn_pos.le ((k : ℝ) / 2 - 1 / 8))]

/-- **Rankin–Selberg Power-Saving Fourier Coefficient Bound for Cuspidal Newforms**:
specialization of `rankin_cuspForm_qExpansion_coeff_bound` to any `f : Newform N (k : ℤ)` of
weight $k \ge 2$. -/
theorem rankin_newform_qExpansion_coeff_bound {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    (f : Newform N (k : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(qExpansion 1 f.toCuspForm).coeff n‖ ≤ C * (n : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) :=
  rankin_cuspForm_qExpansion_coeff_bound hk f.toCuspForm f.mem_charSpace

end ForwardDifference

end PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly
