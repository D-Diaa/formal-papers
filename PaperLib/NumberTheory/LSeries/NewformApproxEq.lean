/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.NumberTheory.ExponentialSum.PlanarWeyl
public import TauCeti.Analysis.Complex.FiniteOrder
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
public import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ModularForms.Bounds
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSquareApprox
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.NumberTheory.LSeries.MellinGrowth
import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation

/-!
# Approximate Functional Equation and Gaussian Contour Shift for Holomorphic `GL(2)` Newforms

This module develops the analytically normalized Dirichlet series, Rankin–Selberg mean-value
estimates, functional-equation factor with Stirling bounds, finite-order growth, and
Gaussian-damped vertical contour-shift decompositions (sharp and $C^4$-smoothed) for
`f : HeckeRing.GL2.Newform N (k : ℤ)` (`1 ≤ k`), strictly under standard Lean axioms.

## Main definitions

* `PaperLib.LSeries.normCoeff`, `PaperLib.LSeries.newformAnalyticL`: analytically normalized Fourier
  coefficients $a_f(n) / n^{(k - 1)/2}$ and $L$-function $L(s + (k - 1)/2, f)$.
* `PaperLib.LSeries.headL`, `PaperLib.LSeries.tailL`, `PaperLib.LSeries.smoothHeadL`,
  `PaperLib.LSeries.smoothTailL`: sharp and $C^4$-smoothed truncations of `newformAnalyticL`.
* `PaperLib.LSeries.feFactor`, `PaperLib.LSeries.gaussKer`: functional-equation factor and
  Gaussian Mellin shift kernel $(2\pi)^{-1} M^w e^{w^2} / w$.

## Main results

* `PaperLib.LSeries.exists_rankin_selberg_sums`: Rankin–Selberg mean-square and partial-sum bounds.
* `PaperLib.LSeries.L_an_eq_feFactor_mul`, `PaperLib.LSeries.exists_norm_feFactor_le`,
  `PaperLib.LSeries.orderLE_L_an`: functional equation, vertical Stirling bound, and order `≤ 1`.
* `PaperLib.LSeries.vertical_shift_pole`, `PaperLib.LSeries.L_an_decomp_half`,
  `PaperLib.LSeries.L_an_smooth_decomp_half`: Gaussian contour shift and sharp/$C^4$-smoothed
  approximate functional equations on $\Re(s) = 1/2$.
* `PaperLib.LSeries.smoothHeadL_pow_two_eq_sum_dyadicShell`: exact dyadic shell decomposition of
  `smoothHeadL f (2 ^ J) z`.

## References

* H. S. A. Potter, *The mean values of certain Dirichlet series, I*,
  Proc. London Math. Soc. (2) **46** (1940), 467–482, DOI `10.1112/plms/s2-46.1.467`.
* A. Good, *The square mean of Dirichlet series associated with cusp forms*,
  Mathematika **29** (1982), 278–295, DOI `10.1112/s0025579300012377`.
* H. Iwaniec, *Topics in Classical Automorphic Forms*, GSM **17**, AMS (1997),
  DOI `10.1090/gsm/017`.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloq. Publ. **53** (2004),
  §5.2 & §14, DOI `10.1090/coll/053`.
-/

public section

open Complex Real MeasureTheory Filter Topology Set
open UpperHalfPlane hiding I
open scoped MatrixGroups

namespace PaperLib.LSeries

/-! ### Section 1: Normalized coefficients, Rankin–Selberg sums, and `newformAnalyticL` -/

/-- Norm of a positive natural number raised to a complex power. -/
lemma norm_nat_cpow_eq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

/-- Analytically normalized Fourier coefficient `a_f(n) / n ^ ((k - 1) / 2)` of a holomorphic
`GL(2)` newform `f` of weight `k`, equal to `0` at `n = 0`. -/
@[expose] noncomputable def normCoeff {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else (qExpansion 1 f.toCuspForm).coeff n / (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)

/-- Vanishing of `normCoeff f 0`. -/
@[simp] lemma normCoeff_zero {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) : normCoeff f 0 = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Explicit formula for `normCoeff f n` at positive indices `1 ≤ n`. -/
lemma normCoeff_of_pos {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    normCoeff f n = (qExpansion 1 f.toCuspForm).coeff n /
      (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  rw [normCoeff, ite_eq_right_iff.mpr (by omega)]

/-- In weight `k = 1`, `normCoeff f n` agrees with the `q`-expansion coefficient at `1 ≤ n`. -/
lemma normCoeff_of_weight_eq_one {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (1 : ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    normCoeff f n = (qExpansion 1 f.toCuspForm).coeff n := by rw [normCoeff_of_pos f hn]; norm_num

/-- A self-dual newform has `normCoeff f.conj n = normCoeff f n` for all `n`. -/
lemma normCoeff_conj_eq_of_isSelfDual {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hsd : f.IsSelfDual) (n : ℕ) :
    normCoeff f.conj n = normCoeff f n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hcoeff : (qExpansion 1 f.conj.toCuspForm).coeff n = (qExpansion 1 f.toCuspForm).coeff n := by
    rw [HeckeRing.GL2.Newform.toCuspForm_conj,
      CuspForm.qExpansion_conj one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) _ f.toCuspForm,
      PowerSeries.coeff_map]
    exact (HeckeRing.GL2.Newform.isSelfDual_iff_forall_conj_coeff_eq f).mp hsd n
  rw [normCoeff_of_pos f.conj (Nat.pos_of_ne_zero hn),
    normCoeff_of_pos f (Nat.pos_of_ne_zero hn), hcoeff]

/-- Analytically normalized `L`-function `L(s + (k - 1) / 2, f)` of a holomorphic `GL(2)`
cuspidal newform `f` of weight `k ≥ 1`. -/
@[expose] noncomputable def newformAnalyticL {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (s : ℂ) : ℂ :=
  ModularForm.L (by exact_mod_cast hk : (0 : ℤ) < (k : ℤ)) f.toCuspForm
    (s + ((k : ℂ) - 1) / 2)

/-- Sharp head truncation `∑_{1 ≤ n ≤ M} λ_f(n) n^{-z}` of `newformAnalyticL`. -/
@[expose] noncomputable def headL {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (M : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, normCoeff f n * (n : ℂ) ^ (-z)

/-- Sharp tail truncation `∑_{n > M} λ_f(n) n^{-z}` of `newformAnalyticL`. -/
@[expose] noncomputable def tailL {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (M : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if M < n then normCoeff f n * (n : ℂ) ^ (-z) else 0

/-- Smoothly truncated head sum of `newformAnalyticL` weighted by `1 - smoothRamp (n / M - 1)`. -/
@[expose] noncomputable def smoothHeadL {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (M : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (2 * M),
    (1 - PaperLib.ExponentialSum.smoothRamp ((n : ℝ) / M - 1)) * normCoeff f n * (n : ℂ) ^ (-z)

/-- Smoothly truncated tail series of `newformAnalyticL` weighted by `smoothRamp (n / M - 1)`. -/
@[expose] noncomputable def smoothTailL {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (M : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ,
    if M < n then
      PaperLib.ExponentialSum.smoothRamp ((n : ℝ) / M - 1) * normCoeff f n * (n : ℂ) ^ (-z)
    else 0

/-- Congruence of `smoothHeadL` under pointwise equality of `normCoeff`. -/
lemma smoothHeadL_eq_of_forall_normCoeff_eq {N : ℕ} [NeZero N] {k : ℕ}
    {f g : HeckeRing.GL2.Newform N (k : ℤ)} (h : ∀ n : ℕ, normCoeff f n = normCoeff g n)
    (M : ℕ) (z : ℂ) : smoothHeadL f M z = smoothHeadL g M z := by
  unfold smoothHeadL; exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]

/-- Congruence of `smoothTailL` under pointwise equality of `normCoeff`. -/
lemma smoothTailL_eq_of_forall_normCoeff_eq {N : ℕ} [NeZero N] {k : ℕ}
    {f g : HeckeRing.GL2.Newform N (k : ℤ)} (h : ∀ n : ℕ, normCoeff f n = normCoeff g n)
    (M : ℕ) (z : ℂ) : smoothTailL f M z = smoothTailL g M z := by
  unfold smoothTailL; exact tsum_congr fun n ↦ by simp_rw [h n]

/-- Entirety of the analytically normalized newform `L`-function `newformAnalyticL hk f`. -/
@[fun_prop] lemma differentiable_L_an {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) : Differentiable ℂ (newformAnalyticL hk f) :=
  (CuspForm.differentiable_L (by exact_mod_cast hk) f.toCuspForm).comp
    (differentiable_id.add_const _)

/-- Entirety of the sharp head Dirichlet polynomial `headL f M`. -/
@[fun_prop] lemma differentiable_headL {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (M : ℕ) : Differentiable ℂ (headL f M) := fun z ↦ by
  change DifferentiableAt ℂ
    (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 M, normCoeff f n * (n : ℂ) ^ (-w)) z
  refine DifferentiableAt.fun_sum fun n hn ↦ (differentiableAt_const _).mul ?_
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  exact differentiableAt_id.neg.const_cpow (Or.inl hn_ne)

/-- Entirety of the smoothly truncated head Dirichlet polynomial `smoothHeadL f M`. -/
@[fun_prop] lemma differentiable_smoothHeadL {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (M : ℕ) :
    Differentiable ℂ (smoothHeadL f M) := fun z ↦ by
  change DifferentiableAt ℂ
    (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 (2 * M),
      (1 - PaperLib.ExponentialSum.smoothRamp ((n : ℝ) / M - 1)) * normCoeff f n * (n : ℂ) ^ (-w))
    z
  refine DifferentiableAt.fun_sum fun n hn ↦ (differentiableAt_const _).mul ?_
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  exact differentiableAt_id.neg.const_cpow (Or.inl hn_ne)

/-- Squared norm of the analytically normalized coefficient `normCoeff f n` for `1 ≤ n`. -/
lemma norm_normCoeff_sq {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    ‖normCoeff f n‖ ^ 2 =
      ‖(qExpansion 1 f.toCuspForm).coeff n‖ ^ 2 * ((n : ℝ) ^ k)⁻¹ * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_pos : 0 < (n : ℝ) ^ (((k : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hn_pos _
  rw [normCoeff, ite_eq_right_iff.mpr (by omega), norm_div, Complex.norm_real,
    Real.norm_of_nonneg hden_pos.le, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _),
    ← Real.rpow_mul hn_pos.le,
    show (((k : ℝ) - 1) / 2) * (2 : ℕ) = (k : ℝ) - 1 by push_cast; ring,
    Real.rpow_sub hn_pos, Real.rpow_natCast, Real.rpow_one, div_div_eq_mul_div,
    div_eq_mul_inv, mul_comm _ (n : ℝ), mul_assoc, mul_comm (n : ℝ)]

/-- Rankin–Selberg mean-square and weighted partial-sum upper bounds for `normCoeff f`. -/
lemma exists_rankin_selberg_sums {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      (∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ^ 2 ≤ C * (M : ℝ)) ∧
      (∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C * (M : ℝ)) ∧
      (∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ^ 2 / (n : ℝ) ≤ C * (1 + Real.log M)) ∧
      (∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ^ 2 / Real.sqrt n ≤ C * Real.sqrt M) := by
  obtain ⟨C₀, hC₀⟩ :=
    CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods
    f.toCuspForm zero_lt_one (TauCeti.one_mem_strictPeriods_Gamma1_map N)
  set C₁ : ℝ := max C₀ 1 * (2 : ℝ) ^ (k + 1)
  have hC₁ : 0 < C₁ := by positivity
  have hblk : ∀ m : ℕ,
      ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖normCoeff f n‖ ^ 2 ≤ C₁ * (2 : ℝ) ^ m := fun m ↦ by
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsum_q : ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
        ‖(qExpansion 1 f.toCuspForm).coeff n‖ ^ 2 ≤ max C₀ 1 * ((2 : ℝ) ^ (m + 1)) ^ k :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hn ↦ Finset.mem_range.mpr
        (Finset.mem_Ico.mp hn).2) (fun _ _ _ ↦ sq_nonneg _)).trans ((hC₀ (2 ^ (m + 1))).trans (by
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (by positivity)))
    have hle : ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖normCoeff f n‖ ^ 2 ≤
        (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖(qExpansion 1 f.toCuspForm).coeff n‖ ^ 2) *
          ((((2 : ℝ) ^ m) ^ k)⁻¹ * (2 : ℝ) ^ (m + 1)) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [norm_normCoeff_sq f (le_trans (Nat.one_le_pow m 2 (by omega))
        (Finset.mem_Ico.mp hn).1), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (inv_anti₀ (pow_pos h2m k)
        (pow_le_pow_left₀ h2m.le (by exact_mod_cast (Finset.mem_Ico.mp hn).1) k))
        (by exact_mod_cast (Finset.mem_Ico.mp hn).2.le) (Nat.cast_nonneg n) (by positivity))
        (sq_nonneg _)
    refine (hle.trans (mul_le_mul_of_nonneg_right hsum_q (by positivity))).trans_eq ?_
    dsimp only [C₁]; rw [pow_succ (2 : ℝ) m, pow_succ (2 : ℝ) k, mul_pow]
    field_simp [pow_ne_zero k h2m.ne']
  have hdyad : ∀ (g : ℕ → ℝ) (B : ℕ), ∑ n ∈ Finset.Ico 1 (2 ^ B), g n =
      ∑ m ∈ Finset.range B, ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), g n := fun g B ↦ by
    induction B with
    | zero => simp
    | succ B ih => rw [← Finset.sum_Ico_consecutive g (Nat.one_le_pow B 2 (by omega))
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ B)), Finset.sum_range_succ, ih]
  refine ⟨6 * max C₁ 1, by positivity, fun M hM ↦ ?_⟩
  set K : ℕ := Nat.log 2 M + 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h2K_le : (2 : ℝ) ^ K ≤ 2 * (M : ℝ) := by
    have h2 : (2 : ℝ) ^ (Nat.log 2 M) ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    dsimp only [K]; rw [pow_succ]; linarith
  have hsub : Finset.Icc 1 M ⊆ Finset.Ico 1 (2 ^ K) := fun n hn ↦ Finset.mem_Ico.mpr
    ⟨(Finset.mem_Icc.mp hn).1,
      lt_of_le_of_lt (Finset.mem_Icc.mp hn).2 (Nat.lt_pow_succ_log_self (by norm_num) M)⟩
  have hsum_rpow : ∀ p : ℝ, 0 ≤ p → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ^ 2 / (n : ℝ) ^ p ≤
        C₁ * ∑ m ∈ Finset.range K, ((2 : ℝ) ^ m) ^ (1 - p) := fun p hp ↦ by
    rw [Finset.mul_sum]
    refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
      (hdyad _ K)).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h1 : ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖normCoeff f n‖ ^ 2 / (n : ℝ) ^ p ≤
        (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖normCoeff f n‖ ^ 2) / ((2 : ℝ) ^ m) ^ p := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum fun n hn ↦ div_le_div_of_nonneg_left
        (sq_nonneg _) (by positivity) (Real.rpow_le_rpow h2m.le
          (by exact_mod_cast (Finset.mem_Ico.mp hn).1) hp)
    exact (h1.trans (div_le_div_of_nonneg_right (hblk m) (by positivity))).trans_eq
      (by rw [mul_div_assoc, Real.rpow_sub h2m, Real.rpow_one])
  have hC_le : C₁ ≤ max C₁ 1 := le_max_left _ _
  have h1 : ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ^ 2 ≤ 2 * C₁ * (M : ℝ) := by
    have h0 := hsum_rpow 0 le_rfl
    simp only [Real.rpow_zero, div_one, sub_zero, Real.rpow_one,
      geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)] at h0; nlinarith
  have h2 : ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ 6 * max C₁ 1 * (M : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M) (fun _ ↦ (1 : ℝ))
      (fun n ↦ ‖normCoeff f n‖)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul, mul_one] at hcs
    exact le_of_sq_le_sq (hcs.trans ((mul_le_mul_of_nonneg_left h1 hM_pos.le).trans
      (by nlinarith [le_max_right C₁ 1, sq_nonneg (max C₁ 1 - 1), sq_nonneg (M : ℝ)])))
      (by positivity)
  have h3 : ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ^ 2 / (n : ℝ) ≤
      6 * max C₁ 1 * (1 + Real.log M) := by
    have h0 := hsum_rpow 1 zero_le_one
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at h0
    have h2' := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ Nat.log 2 M ≤ M)
    rw [Real.log_pow] at h2'
    have hlogK : (K : ℝ) ≤ 2 * (1 + Real.log M) := by
      dsimp only [K]; push_cast; nlinarith [Real.log_two_gt_d9,
        Nat.cast_nonneg (α := ℝ) (Nat.log 2 M)]
    nlinarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM)]
  have h4 : ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ^ 2 / Real.sqrt n ≤
      6 * max C₁ 1 * Real.sqrt M := by
    have h0 := hsum_rpow (1 / 2) (by norm_num)
    have hr2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have hsq_p : ∀ m : ℕ, Real.sqrt ((2 : ℝ) ^ m) = (Real.sqrt 2) ^ m := fun m ↦ by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ _),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
        mul_comm]
    simp_rw [← Real.sqrt_eq_rpow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, hsq_p] at h0
    have hnum : (Real.sqrt 2) ^ K ≤ Real.sqrt 2 * Real.sqrt M := by
      rw [← Real.sqrt_mul zero_le_two, ← hsq_p K]; exact Real.sqrt_le_sqrt h2K_le
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hgeom : ∑ m ∈ Finset.range K, (Real.sqrt 2) ^ m ≤ 4 * Real.sqrt M := by
      rw [geom_sum_eq hr2_gt.ne', div_eq_mul_inv, show (Real.sqrt 2 - 1)⁻¹ = Real.sqrt 2 + 1 by
        field_simp [sub_ne_zero.mpr hr2_gt.ne']; nlinarith [Real.sq_sqrt zero_le_two]]
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg (M : ℝ)]
    nlinarith [Real.sqrt_nonneg (M : ℝ)]
  exact ⟨by nlinarith, h2, h3, h4⟩

/-- Trivial upper bound for `headL f M z` in the right half-plane `0 ≤ z.re`. -/
lemma norm_headL_le_of_re_nonneg {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_rs : ℝ}
    (hsum1 : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C_rs * (M : ℝ))
    {M : ℕ} (hM : 1 ≤ M) {z : ℂ} (hz : 0 ≤ z.re) : ‖headL f M z‖ ≤ C_rs * (M : ℝ) :=
  (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [norm_mul, norm_nat_cpow_eq hn1, Complex.neg_re]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn1) (by linarith))).trans
    (hsum1 M hM)

/-- Trivial upper bound for `smoothHeadL f M z` in the right half-plane `0 ≤ z.re`. -/
lemma norm_smoothHeadL_le_of_re_nonneg {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_rs : ℝ}
    (hsum1 : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C_rs * (M : ℝ))
    {M : ℕ} (hM : 1 ≤ M) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖smoothHeadL f M z‖ ≤ 2 * C_rs * (M : ℝ) := by
  have h1 : ‖smoothHeadL f M z‖ ≤ ∑ n ∈ Finset.Icc 1 (2 * M), ‖normCoeff f n‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n hn ↦ by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [norm_mul, norm_mul, norm_nat_cpow_eq hn1, Complex.neg_re]
      have hwt : ‖(1 : ℂ) - (PaperLib.ExponentialSum.smoothRamp ((n : ℝ) / M - 1) : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (PaperLib.ExponentialSum.smoothRamp_le_one _))]
        linarith [PaperLib.ExponentialSum.smoothRamp_nonneg ((n : ℝ) / M - 1)]
      have hpow : (n : ℝ) ^ (-z.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn1) (by linarith)
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hpow).trans
        (mul_le_of_le_one_left (norm_nonneg _) hwt)
  exact h1.trans <| (hsum1 (2 * M) (by omega)).trans_eq (by push_cast; ring)

/-- Term-by-term identification between the normalized `L`-series and the shifted `q`-expansion
`L`-series. -/
lemma LSeries_term_normCoeff {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (s : ℂ) (n : ℕ) :
    LSeries.term (normCoeff f) s n =
      LSeries.term (fun m ↦ (qExpansion 1 f.toCuspForm).coeff m) (s + ((k : ℂ) - 1) / 2) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, normCoeff,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn, div_div,
      show (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = (n : ℂ) ^ (((k : ℂ) - 1) / 2) by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl,
      add_comm s, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]

/-- Absolute summability of the analytically normalized Dirichlet series for `1 < s.re`. -/
lemma summable_normCoeff_mul_cpow {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖normCoeff f n * (n : ℂ) ^ (-s)‖) := by
  have hsum := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm
    (s := s + ((k : ℂ) - 1) / 2)
    (by simp only [add_re, sub_re, natCast_re, one_re, div_ofNat_re, Int.cast_natCast]; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hsum
  refine (hsum.congr fun n ↦ (LSeries_term_normCoeff f s n).symm).norm.congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [normCoeff]
  · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_neg]

/-- Dirichlet-series representation of `newformAnalyticL hk f s` in the half-plane `1 < s.re`. -/
lemma L_an_eq_tsum_normCoeff {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {s : ℂ} (hs : 1 < s.re) :
    newformAnalyticL hk f s = ∑' n : ℕ, normCoeff f n * (n : ℂ) ^ (-s) := by
  have habs : LSeries.abscissaOfAbsConv (normCoeff f) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ by
      have hsum := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm
        (s := (y : ℂ) + ((k : ℂ) - 1) / 2) (by simp; linarith)
      rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hsum
      exact hsum.congr fun n ↦ (LSeries_term_normCoeff f y n).symm
  have hU1 : AnalyticOnNhd ℂ (LSeries (normCoeff f)) {z : ℂ | 1 < z.re} :=
    (LSeries_analyticOnNhd (normCoeff f)).mono fun z (hz : 1 < z.re) ↦
      habs.trans_lt (by exact_mod_cast hz)
  have hev : LSeries (normCoeff f) =ᶠ[𝓝 (2 : ℂ)] newformAnalyticL hk f :=
    Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)) fun z (hz : 3 / 2 < z.re) ↦ by
        have hL := CuspForm.LSeries_qExpansion_coeff_eq
          (by exact_mod_cast hk : (0 : ℤ) < (k : ℤ))
          f.toCuspForm (s := z + ((k : ℂ) - 1) / 2) (by simp; linarith)
        rw [CongruenceSubgroup.strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow,
          one_mul] at hL
        exact (tsum_congr (LSeries_term_normCoeff f z)).trans hL
  rw [← hU1.eqOn_of_preconnected_of_eventuallyEq
    ((Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_L_an hk f)).mono
      (subset_univ _)) (convex_halfSpace_re_gt 1).isPreconnected (by simp : (2 : ℂ) ∈ _) hev hs]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [normCoeff]
  · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_neg]

/-- Splitting of `newformAnalyticL hk f s` into sharp head and tail sums for `1 < s.re`. -/
lemma L_an_eq_headL_add_tailL {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (M : ℕ) {s : ℂ} (hs : 1 < s.re) :
    newformAnalyticL hk f s = headL f M s + tailL f M s := by
  rw [L_an_eq_tsum_normCoeff hk f hs,
    ← ((summable_normCoeff_mul_cpow f hs).of_norm).sum_add_tsum_compl (s := Finset.Icc 1 M)]
  congr 1; dsimp only [tailL]
  rw [tsum_subtype (Finset.Icc 1 M : Set ℕ)ᶜ (fun n : ℕ ↦ normCoeff f n * (n : ℂ) ^ (-s))]
  refine tsum_congr fun n ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp [normCoeff]
  · simp only [Set.indicator, show (n ∈ ((Finset.Icc 1 M : Set ℕ)ᶜ)) ↔ M < n by
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]; omega]

/-- Splitting of `newformAnalyticL hk f s` into smoothly truncated head and tail sums for
`1 ≤ M` and `1 < s.re`. -/
lemma L_an_eq_smoothHeadL_add_smoothTailL {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {M : ℕ} (hM : 1 ≤ M) {s : ℂ} (hs : 1 < s.re) :
    newformAnalyticL hk f s = smoothHeadL f M s + smoothTailL f M s := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set g : ℕ → ℂ := fun n ↦ if n ∈ Finset.Icc 1 (2 * M) then
    (1 - PaperLib.ExponentialSum.smoothRamp ((n : ℝ) / M - 1)) * normCoeff f n * (n : ℂ) ^ (-s)
    else 0
  set h : ℕ → ℂ := fun n ↦ if M < n then
    PaperLib.ExponentialSum.smoothRamp ((n : ℝ) / M - 1) * normCoeff f n * (n : ℂ) ^ (-s) else 0
  have hsum_g : Summable g := summable_of_ne_finset_zero (s := Finset.Icc 1 (2 * M)) fun n hn ↦ by
    simp only [g, hn, ↓reduceIte]
  have hsum_h : Summable h := ((summable_normCoeff_mul_cpow f hs).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ by
      dsimp only [h]; split_ifs
      · rw [mul_assoc, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (PaperLib.ExponentialSum.smoothRamp_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (PaperLib.ExponentialSum.smoothRamp_le_one _)
      · rw [norm_zero]; exact norm_nonneg _).of_norm
  have hhead : smoothHeadL f M s = ∑' n : ℕ, g n := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (2 * M)) (fun n hn ↦ by simp only [g, hn, ↓reduceIte])]
    exact Finset.sum_congr rfl fun n hn ↦ by simp only [g, hn, ↓reduceIte]
  rw [L_an_eq_tsum_normCoeff hk f hs, hhead, show smoothTailL f M s = ∑' n : ℕ, h n from rfl,
    ← hsum_g.tsum_add hsum_h]
  refine tsum_congr fun n ↦ ?_; dsimp only [g, h]
  by_cases hn0 : n = 0
  · subst hn0; simp [normCoeff]
  · by_cases hnM : n ≤ M
    · have hmem : n ∈ Finset.Icc 1 (2 * M) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle : (n : ℝ) / (M : ℝ) - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hMpos]; exact_mod_cast hnM
      simp only [hmem, show ¬ (M < n) by omega, ↓reduceIte, add_zero,
        PaperLib.ExponentialSum.smoothRamp_eq_zero_of_le hle, Complex.ofReal_zero, sub_zero,
        one_mul]
    · by_cases hn2M : n ≤ 2 * M
      · have hmem : n ∈ Finset.Icc 1 (2 * M) := Finset.mem_Icc.mpr ⟨by omega, hn2M⟩
        simp only [hmem, show M < n by omega, ↓reduceIte]; ring
      · have hge : 1 ≤ (n : ℝ) / (M : ℝ) - 1 := by
          rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hMpos]
          exact_mod_cast (show 2 * M ≤ n by omega)
        simp only [show n ∉ Finset.Icc 1 (2 * M) by simp only [Finset.mem_Icc]; omega,
          show M < n by omega, ↓reduceIte, zero_add,
          PaperLib.ExponentialSum.smoothRamp_eq_one_of_le hge, Complex.ofReal_one, one_mul]

/-- Exact dyadic shell decomposition of `smoothHeadL f (2 ^ J) z`. -/
theorem smoothHeadL_pow_two_eq_sum_dyadicShell {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (J : ℕ) (z : ℂ) :
    smoothHeadL f (2 ^ J) z =
      ∑ j ∈ Finset.range (J + 1),
        ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (J + 1)),
          (PaperLib.ExponentialSum.dyadicShell ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) *
            normCoeff f n * (n : ℂ) ^ (-z) := by
  rw [Finset.sum_comm]; dsimp only [smoothHeadL]
  rw [show 2 * 2 ^ J = 2 ^ (J + 1) by ring]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1
  have hsum := PaperLib.ExponentialSum.sum_dyadicShell_range J (n : ℝ) hn1
  simp_rw [← Finset.sum_mul]; congr 2
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Complex.ofReal_sum, hsum, Complex.ofReal_sub,
    Complex.ofReal_one]

/-- Uniform bound for `newformAnalyticL hk f s` in the half-plane `3 / 2 ≤ s.re`. -/
lemma norm_L_an_le_of_three_half_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖newformAnalyticL hk f s‖ ≤ ∑' n : ℕ, ‖normCoeff f n * (n : ℂ) ^ (-(3 / 2 : ℂ))‖ := by
  rw [L_an_eq_tsum_normCoeff hk f (by linarith)]
  have hsn := summable_normCoeff_mul_cpow f (s := (3 / 2 : ℂ)) (by norm_num)
  exact (norm_tsum_le_tsum_norm (summable_normCoeff_mul_cpow f (by linarith))).trans
    ((summable_normCoeff_mul_cpow f (by linarith)).tsum_le_tsum (fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [normCoeff]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        rw [norm_mul, norm_mul, norm_nat_cpow_eq hn1, norm_nat_cpow_eq hn1, Complex.neg_re]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          (Nat.one_le_cast.mpr hn1) (by norm_num; linarith)) (norm_nonneg _)) hsn)

/-- Uniform bound for `tailL f M z` on the vertical line `z.re = 3 / 2`. -/
lemma norm_tailL_three_half_le {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (M : ℕ) (z : ℂ) (hz : z.re = 3 / 2) :
    ‖tailL f M z‖ ≤ ∑' n : ℕ, ‖normCoeff f n * (n : ℂ) ^ (-(3 / 2 : ℂ))‖ := by
  have hsn := summable_normCoeff_mul_cpow f (s := (3 / 2 : ℂ)) (by norm_num)
  have hdom : ∀ n : ℕ, ‖if M < n then normCoeff f n * (n : ℂ) ^ (-z) else 0‖ ≤
      ‖normCoeff f n * (n : ℂ) ^ (-(3 / 2 : ℂ))‖ := fun n ↦ by
    split_ifs with hMn
    · rw [norm_mul, norm_mul, norm_nat_cpow_eq (by omega), norm_nat_cpow_eq (by omega),
        Complex.neg_re, hz]; norm_num
    · simp only [norm_zero, norm_nonneg]
  have ht := hsn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum hdom hsn)

/-- Signed-frequency Montgomery–Vaughan mean-value inequality for a finite Dirichlet sum. -/
lemma integral_norm_dirichletSum_sign_le (N : ℕ) (a : ℕ → ℂ) {ε T : ℝ}
    (hε : |ε| = 1) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((ε * t : ℝ) : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rw [show ∫ t in (-T)..T,
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((ε * t : ℝ) : ℂ) * I)‖ ^ 2 =
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 by
    rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
    · simp only [one_mul]
    · simp_rw [neg_one_mul, Complex.ofReal_neg, neg_neg]
      simpa only [neg_neg, Complex.ofReal_neg] using intervalIntegral.integral_comp_neg
        (a := -T) (b := T)
        (f := fun u : ℝ ↦ ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2)]
  exact RiemannZeta.integral_norm_dirichletSum_sq_le N a hT

/-- Mean-square upper bound for shifted vertical translates of `headL f M`. -/
lemma integral_norm_headL_shift_sq_le {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (M : ℕ) (σ ε v T : ℝ) (hε : |ε| = 1) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖headL f M ((σ : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ^ 2 / (n : ℝ) ^ (2 * σ) := by
  set a : ℕ → ℂ := fun n ↦ normCoeff f n * (n : ℂ) ^ (-((σ : ℂ) + ((ε * v : ℝ) : ℂ) * I))
  simp_rw [show ∀ t : ℝ, ‖headL f M ((σ : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 =
      ‖∑ n ∈ Finset.Icc 1 M, a n * (n : ℂ) ^ (-((ε * t : ℝ) : ℂ) * I)‖ ^ 2 from fun t ↦ by
    congr 2; exact Finset.sum_congr rfl fun n hn ↦ by
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      dsimp only [a]; rw [mul_assoc, ← Complex.cpow_add _ _ hn_ne]; congr 2; push_cast; ring]
  refine (integral_norm_dirichletSum_sign_le M a hε hT).trans_eq (congrArg _ <|
    Finset.sum_congr rfl fun n hn ↦ by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      dsimp only [a]; rw [norm_mul, norm_nat_cpow_eq hn1,
        show (-((σ : ℂ) + ((ε * v : ℝ) : ℂ) * I)).re = -σ by simp, mul_pow,
        ← Real.rpow_natCast ((n : ℝ) ^ (-σ)), ← Real.rpow_mul (Nat.cast_nonneg n),
        show -σ * (2 : ℕ) = -(2 * σ) by push_cast; ring, Real.rpow_neg (Nat.cast_nonneg n),
        div_eq_mul_inv])

/-- Mean-square upper bound `O(1 / M)` for shifted vertical translates of `tailL f M` on
`Re(s) = 3 / 2`. -/
lemma exists_integral_norm_tailL_shift_sq_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (ε v T : ℝ), 1 ≤ M → |ε| = 1 → 1 ≤ T → T ≤ M →
      ∫ t in (-T)..T, ‖tailL f M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C / (M : ℝ) := by
  obtain ⟨C_rs, hC_rs, hrs⟩ := exists_rankin_selberg_sums f
  set M54 : ℝ := ∑' n : ℕ, ‖normCoeff f n * (n : ℂ) ^ (-(5 / 4 : ℂ))‖
  refine ⟨1440 * C_rs + 4 * M54 ^ 2, by positivity, fun M ε v T hM hε hT hTM ↦ ?_⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set K : ℕ := 4 * Nat.log 2 M + 4
  set st : ℝ → ℂ := fun t ↦ (3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I
  have hst_cont : Continuous st := by fun_prop
  set D : ℕ → ℝ → ℂ := fun j t ↦ headL f (2 ^ (j + 1) * M) (st t) - headL f (2 ^ j * M) (st t)
  have hD_cont : ∀ j : ℕ, Continuous (D j) := fun j ↦
    ((differentiable_headL f _).continuous.comp hst_cont).sub
      ((differentiable_headL f _).continuous.comp hst_cont)
  have hmid_cont : Continuous (fun t : ℝ ↦ ∑ j ∈ Finset.range K, D j t) := by fun_prop
  have htail_cont : ∀ M' : ℕ, Continuous (fun t : ℝ ↦ tailL f M' (st t)) := fun M' ↦ by
    rw [show (fun t : ℝ ↦ tailL f M' (st t)) =
        fun t ↦ newformAnalyticL hk f (st t) - headL f M' (st t) from
      funext fun t ↦ by
        linear_combination -(L_an_eq_headL_add_tailL hk f M' (s := st t) (by simp [st]; norm_num))]
    exact ((differentiable_L_an hk f).continuous.comp hst_cont).sub
      ((differentiable_headL f M').continuous.comp hst_cont)
  have hD_eq : ∀ j t, D j t = ∑ n ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M),
      normCoeff f n * (n : ℂ) ^ (-st t) := fun j t ↦ by
    dsimp only [D, headL]
    have hle : 2 ^ j * M ≤ 2 ^ (j + 1) * M :=
      Nat.mul_le_mul_right M (Nat.pow_le_pow_right zero_lt_two (Nat.le_add_right j 1))
    rw [sub_eq_iff_eq_add', ← Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega)]
    exact Finset.sum_congr
      (by ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega) fun _ _ ↦ rfl
  have hDj_int : ∀ j : ℕ, ∫ t in (-T)..T, ‖D j t‖ ^ 2 ≤ 60 * C_rs / ((2 ^ j * M : ℕ) : ℝ) :=
    fun j ↦ by
      set Nj : ℕ := 2 ^ j * M
      have hNj_pos : (0 : ℝ) < Nj := Nat.cast_pos.mpr (Nat.mul_pos (by positivity) hM)
      have hTNj : T ≤ Nj := hTM.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left M (by positivity)))
      set aj : ℕ → ℂ := fun n ↦ if n ∈ Finset.Ioc Nj (2 * Nj) then
        normCoeff f n * (n : ℂ) ^ (-((3 / 2 : ℂ) + ((ε * v : ℝ) : ℂ) * I)) else 0
      have hsub : Finset.Ioc Nj (2 * Nj) ⊆ Finset.Icc 1 (2 * Nj) := fun n hn ↦
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
      simp_rw [show ∀ t : ℝ, ‖D j t‖ ^ 2 =
          ‖∑ n ∈ Finset.Icc 1 (2 * Nj), aj n * (n : ℂ) ^ (-((ε * t : ℝ) : ℂ) * I)‖ ^ 2 from
        fun t ↦ by
          congr 2; rw [hD_eq j t, show 2 ^ (j + 1) * M = 2 * Nj by dsimp only [Nj]; ring,
            ← Finset.sum_subset hsub (fun n _ hn ↦ by simp only [aj, hn, ↓reduceIte, zero_mul])]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hne : (n : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
          simp only [aj, hn, ↓reduceIte]; rw [mul_assoc, ← Complex.cpow_add _ _ hne]; congr 2
          dsimp only [st]; push_cast; ring]
      have hsum_aj : ∑ n ∈ Finset.Icc 1 (2 * Nj), ‖aj n‖ ^ 2 ≤
          C_rs * (2 * (Nj : ℝ)) / (Nj : ℝ) ^ 3 := by
        rw [← Finset.sum_subset hsub (fun n _ hn ↦ by
          simp only [aj, hn, ↓reduceIte, norm_zero, sq, mul_zero])]
        calc _ = ∑ n ∈ Finset.Ioc Nj (2 * Nj), ‖normCoeff f n‖ ^ 2 / (n : ℝ) ^ 3 :=
              Finset.sum_congr rfl fun n hn ↦ by
                have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
                simp only [aj, hn, ↓reduceIte, norm_mul, norm_nat_cpow_eq hn1, mul_pow]
                rw [show (-((3 / 2 : ℂ) + ((ε * v : ℝ) : ℂ) * I)).re = -(3 / 2 : ℝ) by norm_num,
                  ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n),
                  show -(3 / 2 : ℝ) * (2 : ℕ) = -3 by norm_num, Real.rpow_neg (Nat.cast_nonneg n),
                  Real.rpow_ofNat, div_eq_mul_inv]
          _ ≤ (∑ n ∈ Finset.Icc 1 (2 * Nj), ‖normCoeff f n‖ ^ 2) / (Nj : ℝ) ^ 3 := by
              rw [Finset.sum_div]; exact (Finset.sum_le_sum fun n hn ↦ div_le_div_of_nonneg_left
                (sq_nonneg _) (pow_pos hNj_pos 3) (pow_le_pow_left₀ hNj_pos.le
                  (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1.le) 3)).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
          _ ≤ C_rs * (2 * (Nj : ℝ)) / (Nj : ℝ) ^ 3 := by
              simpa only [Nat.cast_mul, Nat.cast_ofNat] using div_le_div_of_nonneg_right
                (hrs (2 * Nj) (Nat.mul_pos zero_lt_two (Nat.mul_pos (by positivity) hM))).1
                (by positivity)
      calc _ ≤ 10 * (T + ((2 * Nj : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 (2 * Nj), ‖aj n‖ ^ 2 :=
            integral_norm_dirichletSum_sign_le (2 * Nj) aj hε hT
        _ ≤ 10 * (3 * (Nj : ℝ)) * (C_rs * (2 * (Nj : ℝ)) / (Nj : ℝ) ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
              (by norm_num)) hsum_aj (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = 60 * C_rs / ((2 ^ j * M : ℕ) : ℝ) := by dsimp only [Nj]; field_simp [hNj_pos.ne']; ring
  have hsplit : ∀ t : ℝ, tailL f M (st t) =
      (∑ j ∈ Finset.range K, D j t) + tailL f (2 ^ K * M) (st t) := fun t ↦ by
    have htele : ∑ j ∈ Finset.range K, D j t = headL f (2 ^ K * M) (st t) - headL f M (st t) := by
      simpa only [D, pow_zero, one_mul] using
        Finset.sum_range_sub (fun j ↦ headL f (2 ^ j * M) (st t)) K
    have hsre : 1 < (st t).re := by simp [st]; norm_num
    linear_combination -(L_an_eq_headL_add_tailL hk f M hsre) +
      L_an_eq_headL_add_tailL hk f (2 ^ K * M) hsre - htele
  have hgeom : ∀ r : ℝ, 0 ≤ r → r < 1 → ∑ j ∈ Finset.range K, r ^ j ≤ (1 - r)⁻¹ :=
    fun r hr0 hr1 ↦ ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range K)
      fun _ _ ↦ by positivity).trans_eq (tsum_geometric_of_lt_one hr0 hr1)
  have hmid_pt : ∀ t : ℝ, ‖∑ j ∈ Finset.range K, D j t‖ ^ 2 ≤
      3 * ∑ j ∈ Finset.range K, (3 / 2 : ℝ) ^ j * ‖D j t‖ ^ 2 := fun t ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
      (fun j ↦ (Real.sqrt (2 / 3 : ℝ)) ^ j) (fun j ↦ (Real.sqrt (3 / 2 : ℝ)) ^ j * ‖D j t‖)
    have hsq : ∀ (a : ℝ) (j : ℕ), 0 ≤ a → ((Real.sqrt a) ^ j) ^ 2 = a ^ j := fun a j ha ↦ by
      rw [← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt ha]
    simp_rw [← mul_assoc, ← mul_pow, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
      show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.sqrt_one, one_pow, one_mul,
      hsq (2 / 3) _ (by norm_num), mul_pow, hsq (3 / 2) _ (by norm_num)] at hcs
    have h23 : ∑ j ∈ Finset.range K, (2 / 3 : ℝ) ^ j ≤ 3 := by
      simpa [show (1 - (2 / 3 : ℝ))⁻¹ =
        3 by norm_num] using hgeom (2 / 3) (by norm_num) (by norm_num)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_right h23 (Finset.sum_nonneg fun _ _ ↦ by positivity)))
  have hfar_pt : ∀ t : ℝ, ‖tailL f (2 ^ K * M) (st t)‖ ≤ M54 / (M : ℝ) := fun t ↦ by
    have hM4 : M ^ 4 ≤ 2 ^ K * M := by
      have h4 := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M).le 4
      rw [← pow_mul, show (Nat.log 2 M + 1) * 4 = K by dsimp only [K]; ring] at h4
      exact h4.trans (Nat.le_mul_of_pos_right _ hM)
    have hsn := summable_normCoeff_mul_cpow f (s := (5 / 4 : ℂ)) (by norm_num)
    have hdom : ∀ n : ℕ, ‖if 2 ^ K * M < n then normCoeff f n * (n : ℂ) ^ (-st t) else 0‖ ≤
        (M : ℝ)⁻¹ * ‖normCoeff f n * (n : ℂ) ^ (-(5 / 4 : ℂ))‖ := fun n ↦ by
      split_ifs with hn
      · have hn1 : 1 ≤ n := by omega
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        rw [norm_mul, norm_mul, norm_nat_cpow_eq hn1, norm_nat_cpow_eq hn1,
          show (-st t).re = -(3 / 2 : ℝ) by simp [st],
          show (-(5 / 4 : ℂ)).re = -(5 / 4 : ℝ) by norm_num, mul_left_comm,
          show -(3 / 2 : ℝ) = -(1 / 4 : ℝ) + -(5 / 4 : ℝ) by norm_num, Real.rpow_add hn_pos]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (norm_nonneg _)
        have h14 := Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast hM4.trans hn.le : (M : ℝ) ^ (4 : ℕ) ≤ n) (by norm_num : (0 : ℝ) ≤
            1 / 4)
        rw [← Real.rpow_natCast (M : ℝ), ← Real.rpow_mul hMpos.le,
          show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h14
        rw [Real.rpow_neg hn_pos.le]; exact inv_anti₀ hMpos h14
      · rw [norm_zero]; positivity
    have hsum_t := (hsn.mul_left (M : ℝ)⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
    rw [show M54 / (M : ℝ) = ∑' n : ℕ, (M : ℝ)⁻¹ * ‖normCoeff f n * (n : ℂ) ^ (-(5 / 4 : ℂ))‖ by
      dsimp only [M54]; rw [div_eq_inv_mul, tsum_mul_left]]
    exact (norm_tsum_le_tsum_norm hsum_t).trans (hsum_t.tsum_le_tsum hdom (hsn.mul_left _))
  have hmid_int : ∫ t in (-T)..T, ‖∑ j ∈ Finset.range K, D j t‖ ^ 2 ≤ 720 * C_rs / (M : ℝ) := by
    have h1 := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
      ((hmid_cont.norm.pow 2).intervalIntegrable (μ := volume) _ _)
      ((show Continuous (fun t : ℝ ↦ 3 * ∑ j ∈ Finset.range K, (3 / 2 : ℝ) ^ j * ‖D j t‖ ^ 2) by
        fun_prop).intervalIntegrable (μ := volume) _ _) fun t _ ↦ hmid_pt t
    have hint_sum : ∀ m : ℕ,
        ∫ t in (-T)..T, ∑ j ∈ Finset.range m, (3 / 2 : ℝ) ^ j * ‖D j t‖ ^ 2 =
        ∑ j ∈ Finset.range m, ∫ t in (-T)..T, (3 / 2 : ℝ) ^ j * ‖D j t‖ ^ 2 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]; rw [intervalIntegral.integral_add
          ((show Continuous _ by fun_prop).intervalIntegrable _ _)
          ((show Continuous _ by fun_prop).intervalIntegrable _ _), ih]
    rw [intervalIntegral.integral_const_mul, hint_sum] at h1
    have h34 : ∑ j ∈ Finset.range K, (3 / 4 : ℝ) ^ j ≤ 4 := by
      simpa [show (1 - (3 / 4 : ℝ))⁻¹ = 4 by norm_num] using
        hgeom (3 / 4) (by norm_num) (by norm_num)
    calc _ ≤ 3 * ∑ j ∈ Finset.range K, (60 * C_rs / (M : ℝ)) * (3 / 4 : ℝ) ^ j :=
          h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
            rw [intervalIntegral.integral_const_mul]
            exact (mul_le_mul_of_nonneg_left (hDj_int j) (by positivity)).trans_eq (by
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                show (3 / 4 : ℝ) ^ j = (3 / 2 : ℝ) ^ j / (2 : ℝ) ^ j by rw [← div_pow]; norm_num]
              ring)) (by norm_num))
      _ = 180 * C_rs / (M : ℝ) * ∑ j ∈ Finset.range K, (3 / 4 : ℝ) ^ j := by
        rw [← Finset.mul_sum]; ring
      _ ≤ 720 * C_rs / (M : ℝ) := (mul_le_mul_of_nonneg_left h34 (by positivity)).trans_eq (by ring)
  have hfar_int : ∫ t in (-T)..T, ‖tailL f (2 ^ K * M) (st t)‖ ^ 2 ≤ 2 * M54 ^ 2 / (M : ℝ) := by
    have h1 := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
      (((htail_cont (2 ^ K * M)).norm.pow 2).intervalIntegrable (μ := volume) _ _)
      (intervalIntegrable_const (μ := volume)) fun t _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hfar_pt t) 2
    rw [intervalIntegral.integral_const, smul_eq_mul, div_pow, show T - -T = 2 * T by ring,
      ← mul_div_assoc] at h1
    refine h1.trans ((div_le_div_iff₀ (by positivity) hMpos).mpr ?_)
    have := mul_le_mul_of_nonneg_left hTM (by positivity : 0 ≤ 2 * M54 ^ 2 * (M : ℝ)); nlinarith
  have hiA : IntervalIntegrable (fun t : ℝ ↦ 2 * ‖∑ j ∈ Finset.range K, D j t‖ ^ 2) volume (-T) T :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  have hiB : IntervalIntegrable (fun t : ℝ ↦ 2 * ‖tailL f (2 ^ K * M) (st t)‖ ^ 2) volume (-T) T :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  have hcomb := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
    (f := fun t : ℝ ↦ ‖tailL f M (st t)‖ ^ 2)
    (((htail_cont M).norm.pow 2).intervalIntegrable (μ := volume) _ _) (hiA.add hiB) fun t _ ↦ by
      rw [hsplit t]; have := norm_add_le (∑ j ∈ Finset.range K, D j t) (tailL f (2 ^ K * M) (st t))
      nlinarith [sq_nonneg (‖∑ j ∈ Finset.range K, D j t‖ - ‖tailL f (2 ^ K * M) (st t)‖),
        pow_le_pow_left₀ (norm_nonneg _) this 2]
  rw [intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hcomb
  calc _ ≤ 2 * (720 * C_rs / (M : ℝ)) + 2 * (2 * M54 ^ 2 / (M : ℝ)) := by linarith
    _ = (1440 * C_rs + 4 * M54 ^ 2) / (M : ℝ) := by ring

/-! ### Section 2: Functional equation, Stirling bounds, and vertical-strip growth -/

/-- Functional-equation factor relating `newformAnalyticL hk f` to `newformAnalyticL hk f.conj`. -/
@[expose] noncomputable def feFactor {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (s : ℂ) : ℂ :=
  (Complex.I ^ k * f.frickePseudoEigenvalue) * (N : ℂ) ^ ((1 / 2 : ℂ) - s) *
    (Complex.Gammaℂ (s + ((k : ℂ) - 1) / 2))⁻¹ * Complex.Gammaℂ (1 - s + ((k : ℂ) - 1) / 2)

/-- Nonvanishing of `Complex.Gammaℂ z` in the open right half-plane `0 < z.re`. -/
lemma gammaℂ_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.Gammaℂ z ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  have h2pi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi)))
    (Complex.Gamma_ne_zero_of_re_pos hz)

/-- Identity expressing `ModularForm.L` in terms of `ModularForm.Λ` and `(Complex.Gammaℂ z)⁻¹`. -/
lemma modularForm_L_eq_Λ_mul {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (g : CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) (k : ℤ))
    (z : ℂ) :
    ModularForm.L (by exact_mod_cast hk : (0 : ℤ) < (k : ℤ)) g z =
      ModularForm.Λ (by exact_mod_cast hk : (0 : ℤ) < (k : ℤ)) g z *
        (2 * (Complex.Gammaℂ z)⁻¹) := by
  rw [ModularForm.L, Function.update_eq_self_iff.mpr (by
    simp [(CuspFormClass.zero_at_infty g).valueAtInfty_eq_zero, Complex.Gammaℂ]), div_eq_mul_inv]

/-- Functional equation for `newformAnalyticL hk f` in the half-plane `s.re < 1`. -/
lemma L_an_eq_feFactor_mul {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {s : ℂ} (hs : s.re < 1) :
    newformAnalyticL hk f s = feFactor f s * newformAnalyticL hk f.conj (1 - s) := by
  have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set z : ℂ := s + ((k : ℂ) - 1) / 2
  set w : ℂ := 1 - s + ((k : ℂ) - 1) / 2
  have hw_re : 0 < w.re := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [w, add_re, sub_re, one_re, div_ofNat_re, natCast_re]; linarith
  have hGw : Complex.Gammaℂ w ≠ 0 := gammaℂ_ne_zero_of_re_pos hw_re
  have hfe := CuspForm.frickeCompletedL_functional_equation_gamma1 f.toCuspForm w
  rw [show ((k : ℤ) : ℂ) - w = z by dsimp only [z, w]; push_cast; ring,
    f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul, CuspForm.frickeCompletedL_smul,
    CuspForm.frickeCompletedL_eq_cpow_mul_Λ f.toCuspForm (N.toPNat (NeZero.pos N)) hk' z,
    CuspForm.frickeCompletedL_eq_cpow_mul_Λ f.conj.toCuspForm
      (N.toPNat (NeZero.pos N)) hk' w] at hfe
  simp only [Nat.toPNat, PNat.mk_coe, zpow_natCast] at hfe
  have hΛz : ModularForm.Λ hk' f.toCuspForm z =
      (Complex.I ^ k * f.frickePseudoEigenvalue) * (N : ℂ) ^ ((1 / 2 : ℂ) - s) *
        ModularForm.Λ hk' f.conj.toCuspForm w := by
    rw [show (N : ℂ) ^ ((1 / 2 : ℂ) - s) = (N : ℂ) ^ (w / 2) / (N : ℂ) ^ (z / 2) by
      rw [← Complex.cpow_sub _ _ hN_ne]; congr 1; dsimp only [z, w]; ring]
    have h1 := congrArg (· / (N : ℂ) ^ (z / 2)) hfe
    simp only [mul_div_cancel_left₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hN_ne))] at h1
    rw [h1]; ring
  have hΛw : 2 * ModularForm.Λ hk' f.conj.toCuspForm w =
      Complex.Gammaℂ w * newformAnalyticL hk f.conj (1 - s) := by
    rw [newformAnalyticL, modularForm_L_eq_Λ_mul hk f.conj.toCuspForm w]; field_simp [hGw]
  dsimp only [newformAnalyticL, feFactor]; rw [modularForm_L_eq_Λ_mul hk f.toCuspForm z, hΛz]
  change ((Complex.I ^ k * f.frickePseudoEigenvalue) * (N : ℂ) ^ ((1 / 2 : ℂ) - s) *
      ModularForm.Λ hk' f.conj.toCuspForm w) * (2 * (Complex.Gammaℂ z)⁻¹) = _
  calc _ = (Complex.I ^ k * f.frickePseudoEigenvalue) * (N : ℂ) ^ ((1 / 2 : ℂ) - s) *
          (Complex.Gammaℂ z)⁻¹ * (2 * ModularForm.Λ hk' f.conj.toCuspForm w) := by ring
    _ = _ := by rw [hΛw]; dsimp only [z, w, newformAnalyticL]; ring

/-- Entirety of the reciprocal complex Gamma factor `(Complex.Gammaℂ z)⁻¹`. -/
@[fun_prop]
lemma differentiable_inv_Gammaℂ : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gammaℂ z)⁻¹) := by
  have h2pi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [show (fun z : ℂ ↦ (Complex.Gammaℂ z)⁻¹) =
      fun z : ℂ ↦ (2 : ℂ)⁻¹ * (2 * (π : ℂ)) ^ z * (Complex.Gamma z)⁻¹ from funext fun z ↦ by
        rw [Complex.Gammaℂ_def, mul_inv, mul_inv, ← Complex.cpow_neg, neg_neg]]
  exact ((differentiable_const _).mul (differentiable_id.const_cpow (Or.inl h2pi))).mul
    Complex.differentiable_one_div_Gamma

/-- Holomorphy of `feFactor f` in the half-plane `s.re < 1`. -/
lemma differentiableOn_feFactor {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    DifferentiableOn ℂ (feFactor f) {s : ℂ | s.re < 1} := fun s hs ↦ by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2pi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hw_re : 0 < (1 - s + ((k : ℂ) - 1) / 2).re := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [add_re, sub_re, one_re, div_ofNat_re, natCast_re]; linarith [show s.re < 1 from hs]
  have hw_diff : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - z + ((k : ℂ) - 1) / 2) s :=
    ((differentiableAt_const 1).sub differentiableAt_id).add_const _
  have hG_at : DifferentiableAt ℂ Complex.Gamma (1 - s + ((k : ℂ) - 1) / 2) :=
    Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gammaℂ (1 - z + ((k : ℂ) - 1) / 2)) s := by
    rw [show (fun z : ℂ ↦ Complex.Gammaℂ (1 - z + ((k : ℂ) - 1) / 2)) =
        fun z : ℂ ↦ 2 * (2 * (π : ℂ)) ^ (-(1 - z + ((k : ℂ) - 1) / 2)) *
          Complex.Gamma (1 - z + ((k : ℂ) - 1) / 2) from funext fun _ ↦ Complex.Gammaℂ_def _]
    exact ((differentiableAt_const 2).mul (hw_diff.neg.const_cpow (Or.inl h2pi))).mul
      (hG_at.comp s hw_diff)
  exact ((((differentiableAt_const _).mul
    (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hN_ne))).mul
      (differentiable_inv_Gammaℂ.differentiableAt.comp s (differentiableAt_id.add_const _))).mul
        h3).differentiableWithinAt

/-- Unit modulus of the functional-equation factor on the critical line `Re(s) = 1 / 2`. -/
lemma norm_feFactor_half_eq_one {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (t : ℝ) :
    ‖feFactor f ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  set z : ℂ := s + ((k : ℂ) - 1) / 2
  have hGz_ne : Complex.Gammaℂ z ≠ 0 := gammaℂ_ne_zero_of_re_pos (by simp [z, s]; linarith)
  have hconj : 1 - s + ((k : ℂ) - 1) / 2 = starRingEnd ℂ z := by
    apply Complex.ext <;> simp [z, s, map_ofNat]; ring
  dsimp only [feFactor]
  change ‖(Complex.I ^ k * f.frickePseudoEigenvalue) * (N : ℂ) ^ ((1 / 2 : ℂ) - s) *
    (Complex.Gammaℂ z)⁻¹ * Complex.Gammaℂ (1 - s + ((k : ℂ) - 1) / 2)‖ = 1
  rw [hconj, Complex.Gammaℂ_conj, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, f.norm_frickePseudoEigenvalue, one_mul,
    norm_nat_cpow_eq (NeZero.pos N), show ((1 / 2 : ℂ) - s).re = 0 by simp [s], Real.rpow_zero,
    one_mul, norm_inv, RCLike.norm_conj, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hGz_ne)]

/-- Vertical-strip Stirling upper bound for `feFactor f` on `-1 / 2 ≤ Re(z) ≤ 3 / 4`. -/
lemma exists_norm_feFactor_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖feFactor f z‖ ≤ C * (1 + |z.im|) ^ (1 - 2 * z.re) := by
  set α : ℝ := ((k : ℝ) - 1) / 2
  obtain ⟨_, c₂, _, hc₂, hG_hi⟩ :=
    Complex.exists_vertical_strip_Gamma_bounds (1 / 4 + α) (3 / 2 + α)
  obtain ⟨c₁, _, hc₁, _, hG_lo⟩ :=
    Complex.exists_vertical_strip_Gamma_bounds (-1 / 2 + α) (3 / 4 + α)
  obtain ⟨M_cpt, hM_cpt⟩ :=
    ((isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 3 / 4)).reProdIm
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
        ((differentiableOn_feFactor hk f).continuousOn.mono fun z hz ↦ by
          change z.re < 1; linarith [(Complex.mem_reProdIm.mp hz).1.2])
  set C_N : ℝ := (N : ℝ) ^ (1 : ℝ) + (N : ℝ) ^ (-(1 / 4 : ℝ))
  set C_2pi : ℝ := (2 * π) ^ (1 / 2 : ℝ) + (2 * π) ^ (-2 : ℝ)
  set C_big : ℝ := C_N * C_2pi * (c₂ / c₁) * 2
  refine ⟨max (2 * max M_cpt 1) C_big, by positivity, fun z hz_lo hz_hi ↦ ?_⟩
  by_cases him : 1 ≤ |z.im|
  · set a₁ : ℝ := 1 - z.re + α; set a₂ : ℝ := z.re + α
    have hG1 : ‖Complex.Gamma (1 - z + ((k : ℂ) - 1) / 2)‖ ≤
        c₂ * |z.im| ^ (a₁ - 1 / 2) * Real.exp (-π * |z.im| / 2) := by
      rw [show 1 - z + ((k : ℂ) - 1) / 2 = (a₁ : ℂ) - (z.im : ℂ) * I by
          apply Complex.ext <;> simp [a₁, α], Complex.norm_Gamma_sub_mul_I]
      exact (hG_hi a₁ ⟨by linarith, by linarith⟩ z.im him).2
    have hG2 : c₁ * |z.im| ^ (a₂ - 1 / 2) * Real.exp (-π * |z.im| / 2) ≤
        ‖Complex.Gamma (z + ((k : ℂ) - 1) / 2)‖ := by
      rw [show z + ((k : ℂ) - 1) / 2 = (a₂ : ℂ) + (z.im : ℂ) * I by
          apply Complex.ext <;> simp [a₂, α]]
      exact (hG_lo a₂ ⟨by linarith, by linarith⟩ z.im him).1
    have hN_le : ‖(N : ℂ) ^ ((1 / 2 : ℂ) - z)‖ ≤ C_N := by
      rw [norm_nat_cpow_eq (NeZero.pos N), show ((1 / 2 : ℂ) - z).re = 1 / 2 - z.re by simp]
      exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (NeZero.pos N))
        (by linarith)).trans (le_add_of_nonneg_right (by positivity))
    have h2pi_eq : ‖(2 * (π : ℂ)) ^ (z + ((k : ℂ) - 1) / 2)‖ *
        ‖(2 * (π : ℂ)) ^ (-(1 - z + ((k : ℂ) - 1) / 2))‖ = (2 * π) ^ (2 * z.re - 1) := by
      rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), ← Real.rpow_add (by positivity)]
      congr 1; simp; ring
    have h2pi_le : (2 * π) ^ (2 * z.re - 1) ≤ C_2pi :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)).trans
        (le_add_of_nonneg_right (by positivity))
    have hpow_im : |z.im| ^ (1 - 2 * z.re) ≤ 2 * (1 + |z.im|) ^ (1 - 2 * z.re) := by
      rcases le_or_gt 0 (1 - 2 * z.re) with hnn | hneg
      · linarith [Real.rpow_le_rpow (abs_nonneg z.im) (by linarith : |z.im| ≤ 1 + |z.im|) hnn,
          Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |z.im|) (1 - 2 * z.re)]
      · have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + |z.im|) / 2)
          (by linarith : (1 + |z.im|) / 2 ≤ |z.im|) hneg.le
        rw [Real.div_rpow (by positivity) zero_le_two, div_eq_mul_inv,
          ← Real.rpow_neg zero_le_two] at hle
        exact hle.trans ((mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith)).trans_eq (Real.rpow_one 2)) (by positivity)).trans_eq (by ring))
    have hrat : ‖Complex.Gamma (1 - z + ((k : ℂ) - 1) / 2)‖ /
        ‖Complex.Gamma (z + ((k : ℂ) - 1) / 2)‖ ≤ (c₂ / c₁) * |z.im| ^ (1 - 2 * z.re) := by
      refine (div_le_div₀ (by positivity) hG1 (by positivity) hG2).trans_eq ?_
      rw [← show |z.im| ^ (a₁ - 1 / 2) / |z.im| ^ (a₂ - 1 / 2) = |z.im| ^ (1 - 2 * z.re) by
        rw [← Real.rpow_sub (by linarith)]; congr 1; dsimp only [a₁, a₂]; ring]
      field_simp [hc₁.ne', (Real.exp_pos _).ne']
    have hfe_norm : ‖feFactor f z‖ = ‖(N : ℂ) ^ ((1 / 2 : ℂ) - z)‖ * (2 * π) ^ (2 * z.re - 1) *
        (‖Complex.Gamma (1 - z + ((k : ℂ) - 1) / 2)‖ /
          ‖Complex.Gamma (z + ((k : ℂ) - 1) / 2)‖) := by
      dsimp only [feFactor]
      rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def, mul_inv, mul_inv, ← Complex.cpow_neg, neg_neg,
        norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
        Complex.norm_I, one_pow, one_mul, f.norm_frickePseudoEigenvalue, one_mul, norm_inv,
        norm_inv, Complex.norm_ofNat, ← h2pi_eq]; ring
    rw [hfe_norm]
    calc _ ≤ C_N * C_2pi * ((c₂ / c₁) * (2 * (1 + |z.im|) ^ (1 - 2 * z.re))) := by
          gcongr; exact hrat.trans (mul_le_mul_of_nonneg_left hpow_im (by positivity))
      _ = C_big * (1 + |z.im|) ^ (1 - 2 * z.re) := by dsimp only [C_big]; ring
      _ ≤ max (2 * max M_cpt 1) C_big * (1 + |z.im|) ^ (1 - 2 * z.re) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · push Not at him
    have hbd := (hM_cpt z (Complex.mem_reProdIm.mpr ⟨⟨hz_lo, hz_hi⟩, abs_le.mp him.le⟩)).trans
      (le_max_left M_cpt 1)
    have hpow_ge : (1 / 2 : ℝ) ≤ (1 + |z.im|) ^ (1 - 2 * z.re) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
        _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (1 + |z.im|) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        _ ≤ (1 + |z.im|) ^ (1 - 2 * z.re) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.im]) (by linarith)
    calc ‖feFactor f z‖ ≤ 2 * max M_cpt 1 * (1 / 2 : ℝ) := by linarith
      _ ≤ max (2 * max M_cpt 1) C_big * (1 + |z.im|) ^ (1 - 2 * z.re) :=
          mul_le_mul (le_max_left _ _) hpow_ge (by positivity) (by positivity)

/-- Uniform exponential decay of a modular form minus its value at infinity along `i u` for
`u > 1`. -/
lemma exists_exp_bound_on_Ioi_one_of_modularForm {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] {m : ℤ} {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ m] (g : F) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ u ∈ Ioi (1 : ℝ),
      ‖g (ofComplex (I * u)) - valueAtInfty g‖ ≤ C * Real.exp (-c * u ^ (1 : ℝ)) := by
  obtain ⟨c, hc, hbigO⟩ := ModularFormClass.exp_decay_sub_atImInfty' g
  have htend : Tendsto (fun u : ℝ ↦ ofComplex (I * u)) atTop atImInfty := by
    rw [atImInfty, tendsto_comap_iff]; refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu; simp [ofComplex_apply_of_im_pos, hu, ← coe_im]
  have hev : (fun u : ℝ ↦ Real.exp (-c * (ofComplex (I * u)).im)) =ᶠ[atTop]
      fun u : ℝ ↦ Real.exp (-c * u) := by
    filter_upwards [eventually_gt_atTop 0] with u hu
    simp [ofComplex_apply_of_im_pos, hu, ← coe_im]
  obtain ⟨C₀, hR⟩ := Asymptotics.isBigO_iff.mp <| (hbigO.comp_tendsto htend).trans hev.isBigO
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hR
  have hcont : ContinuousOn (fun u : ℝ ↦ g (ofComplex (I * u))) (Ioi 0) := by fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hcont.mono fun _ (hu : _ ∈ Icc (1 : ℝ) (max 1 R₀)) ↦ lt_of_lt_of_le zero_lt_one hu.1).sub
      continuousOn_const).norm.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  refine ⟨max 0 (max C₀ M), c, le_max_left _ _, hc, fun u (hu : 1 < u) ↦ ?_⟩
  rw [Real.rpow_one]
  by_cases huR : u ≤ max 1 R₀
  · have hbd := hM u ⟨hu.le, huR⟩; rw [Real.norm_eq_abs] at hbd
    have hleM := ((le_abs_self _).trans hbd).trans ((le_max_right C₀ M).trans (le_max_right 0 _))
    calc ‖g (ofComplex (I * u)) - valueAtInfty g‖
        = (‖g (ofComplex (I * u)) - valueAtInfty g‖ * Real.exp (c * u)) * Real.exp (-c * u) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
      _ ≤ max 0 (max C₀ M) * Real.exp (-c * u) :=
          mul_le_mul_of_nonneg_right hleM (Real.exp_pos _).le
  · have h1 := hR₀ u ((le_max_right 1 R₀).trans (le_of_not_ge huR))
    rw [Real.norm_eq_abs, Real.abs_exp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ M).trans (le_max_right 0 _)) (Real.exp_pos _).le)

/-- Order-at-most-one entire growth of `newformAnalyticL hk f`. -/
lemma orderLE_L_an {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) : TauCeti.OrderLE (newformAnalyticL hk f) 1 := by
  open ConjAct Pointwise in
  have : Subgroup.IsArithmetic
      (toConjAct (ModularGroup.S : GL (Fin 2) ℝ)⁻¹ •
        ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))) := by
    convert Subgroup.IsArithmetic.conj
      ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) ↑(ModularGroup.S⁻¹)
    simp only [map_inv]
    exact congrArg Inv.inv <| Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]
  have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  obtain ⟨C₁, c₁, hC₁, hc₁, hb₁⟩ := exists_exp_bound_on_Ioi_one_of_modularForm f.toCuspForm
  obtain ⟨C₂, c₂, hC₂, hc₂, hb₂⟩ :=
    exists_exp_bound_on_Ioi_one_of_modularForm (ModularForm.translate f.toCuspForm ModularGroup.S)
  let P := ModularForm.weakFEPair hk' f.toCuspForm
  have hstrong : IsStrongFEPair P := CuspForm.isStrongFEPair hk' f.toCuspForm
  have hord_Λ₀ : TauCeti.OrderLE P.Λ₀ 1 :=
    P.orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow hC₁ hc₁ zero_lt_one hC₂ hc₂ zero_lt_one hb₁ hb₂
  have hord_L : TauCeti.OrderLE (ModularForm.L hk' f.toCuspForm) 1 := by
    rw [show ModularForm.L hk' f.toCuspForm = fun s ↦ P.Λ₀ s * (2 * (Complex.Gammaℂ s)⁻¹) from
      funext fun s ↦ by
        rw [modularForm_L_eq_Λ_mul hk f.toCuspForm s]
        change P.Λ s * _ = P.Λ₀ s * _
        rw [WeakFEPair.Λ, hstrong.hf₀, hstrong.hg₀, smul_zero, smul_zero, sub_zero, sub_zero]]
    exact hord_Λ₀.mul ((TauCeti.orderLE_one_of_norm_le_exp_mul_log
      Complex.norm_inv_Gammaℂ_le_exp_mul_log).const_mul 2)
  rw [show newformAnalyticL hk f =
      fun s ↦ ModularForm.L hk' f.toCuspForm (1 * s + ((k : ℂ) - 1) / 2) by
    ext s; simp [newformAnalyticL]]
  exact hord_L.comp_mul_add 1 (((k : ℂ) - 1) / 2)

/-- Global `exp(‖z‖ ^ (3 / 2))` upper bound for `newformAnalyticL hk f`. -/
lemma exists_norm_L_an_exp_three_half_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖newformAnalyticL hk f z‖ ≤ C * Real.exp (‖z‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, hR₁⟩ := Asymptotics.isBigO_iff.mp
    ((orderLE_L_an hk f).isBigO (A' := (3 / 2 : ℝ)) (by norm_num))
  obtain ⟨R₁, -, hR₁⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hR₁
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
    (differentiable_L_an hk f).continuous.continuousOn
  refine ⟨max (max C₁ M₁) 1, by positivity, fun z ↦ ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R₁
  · exact ((hM₁ z hz).trans ((le_max_right C₁ M₁).trans (le_max_left _ 1))).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  · have h1 := hR₁ hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₁ M₁).trans (le_max_left _ 1)) (Real.exp_pos _).le)

/-- Absorption of `exp(B |y| ^ (3 / 2))` into a Gaussian factor `exp(-y ^ 2)`. -/
lemma exp_three_half_mul_exp_neg_sq {B : ℝ} (hB : 0 ≤ B) (y : ℝ) :
    Real.exp (B * |y| ^ (3 / 2 : ℝ)) * Real.exp (-(y ^ 2)) ≤
      Real.exp (8 * B ^ 4) * Real.exp (-(y ^ 2 / 2)) := by
  rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  by_cases hy : |y| ≤ (2 * B) ^ 2
  · have h1 := Real.rpow_le_rpow (abs_nonneg y) hy (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_natCast (2 * B), ← Real.rpow_mul (by linarith),
      show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h1
    have h2 : B * |y| ^ (3 / 2 : ℝ) ≤ 8 * B ^ 4 :=
      (mul_le_mul_of_nonneg_left h1 hB).trans_eq (by ring)
    nlinarith [sq_nonneg y]
  · push Not at hy
    have hypos : 0 < |y| := lt_of_le_of_lt (sq_nonneg _) hy
    have h1 : 2 * B ≤ |y| ^ (1 / 2 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hy.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast (2 * B), ← Real.rpow_mul (by linarith),
        show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at this
    have hsplit : |y| ^ (3 / 2 : ℝ) = |y| ^ (1 / 2 : ℝ) * |y| := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hypos, Real.rpow_one]
    have hle : B * |y| ^ (3 / 2 : ℝ) ≤ (|y| ^ (1 / 2 : ℝ) / 2) * (|y| ^ (1 / 2 : ℝ) * |y|) := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hsq : |y| ^ (1 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ) = |y| := by
      rw [← Real.rpow_add hypos]; norm_num
    have : (|y| ^ (1 / 2 : ℝ) / 2) * (|y| ^ (1 / 2 : ℝ) * |y|) = y ^ 2 / 2 := by
      calc _ = (|y| ^ (1 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ)) * |y| / 2 := by ring
        _ = |y| * |y| / 2 := by rw [hsq]
        _ = y ^ 2 / 2 := by rw [← sq, sq_abs]
    nlinarith [pow_nonneg hB 4]

/-- Elementary subadditivity inequality `(a + b) ^ (3 / 2) ≤ 4 a ^ (3 / 2) + 4 b ^ (3 / 2)`. -/
lemma rpow_three_half_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (3 / 2 : ℝ) ≤ 4 * a ^ (3 / 2 : ℝ) + 4 * b ^ (3 / 2 : ℝ) := by
  have h1 : (a + b) ^ (3 / 2 : ℝ) ≤ (2 * max a b) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith [le_max_left a b, le_max_right a b])
      (by norm_num)
  rw [Real.mul_rpow zero_le_two (by positivity)] at h1
  have h2p : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (3 / 2 : ℝ) ≤ 2)
    rw [Real.rpow_two] at this; linarith
  have hm : (max a b) ^ (3 / 2 : ℝ) ≤ a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) := by
    rcases le_total a b with hle | hle
    · rw [max_eq_right hle]; linarith [Real.rpow_nonneg ha (3 / 2 : ℝ)]
    · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hb (3 / 2 : ℝ)]
  exact h1.trans ((mul_le_mul h2p hm (by positivity) (by norm_num)).trans_eq (by ring))

/-! ### Section 3: Gaussian-damped contour shift and approximate functional equations -/

/-- Vertical contour shift of `H w / w` across the simple pole at `w = 0` between `Re(w) = b > 0`
and `Re(w) = a < 0` under Gaussian vertical decay. -/
lemma vertical_shift_pole {H : ℂ → ℂ} {a b C : ℝ}
    (ha : a < 0) (hb : 0 < b) (hC : 0 ≤ C)
    (hdiff : DifferentiableOn ℂ H {w : ℂ | a - 1 / 8 < w.re ∧ w.re < b + 1 / 8})
    (hbound : ∀ x y : ℝ, a ≤ x → x ≤ b →
      ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (-(y ^ 2 / 2))) :
    Integrable (fun y : ℝ ↦ H ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I)) ∧
    Integrable (fun y : ℝ ↦ H ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I)) ∧
    (1 / (2 * (π : ℂ))) * (∫ y : ℝ, H ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) * (∫ y : ℝ, H ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I)) =
      H 0 := by
  set F : ℂ → ℂ := fun w ↦ H w / w
  set U0 : Set ℂ := {w : ℂ | a - 1 / 8 < w.re ∧ w.re < b + 1 / 8}
  have hU0_open : IsOpen U0 := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have h0U0 : (0 : ℂ) ∈ U0 := by
    simp only [U0, Set.mem_ofPred_eq, Complex.zero_re]; exact ⟨by linarith, by linarith⟩
  set R : ℂ → ℂ := fun w ↦ if w = 0 then dslope H 0 0 else F w - H 0 * w⁻¹
  have hR_diff : DifferentiableOn ℂ R U0 := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0
      refine (((Complex.differentiableOn_dslope (hU0_open.mem_nhds h0U0)).mpr
        hdiff).differentiableAt (hU0_open.mem_nhds h0U0) |>.congr_of_eventuallyEq (by
          filter_upwards [hU0_open.mem_nhds h0U0] with z _
          by_cases hz0 : z = 0
          · subst hz0; simp [R]
          · simp only [R, F, hz0, ↓reduceIte]; rw [dslope_of_ne _ hz0, slope_def_field, sub_zero]
            field_simp [hz0])).differentiableWithinAt
    · exact (((((hdiff w hw).differentiableAt (hU0_open.mem_nhds hw)).div differentiableAt_id
        hw0).sub ((differentiableAt_const (H 0)).mul
        (differentiableAt_id.inv hw0))).congr_of_eventuallyEq (by
          filter_upwards [(hU0_open.inter isClosed_singleton.isOpen_compl).mem_nhds ⟨hw, hw0⟩]
            with z hz
          have hz0 : z ≠ 0 := hz.2
          dsimp only [R, F]; simp only [hz0, ↓reduceIte]; rfl)).differentiableWithinAt
  have hrect : ∀ U : ℝ, 1 ≤ U → RiemannZeta.rectInt F a b (-U) U = 2 * (π : ℂ) * I * H 0 :=
    fun U hU ↦ by
      have hne_eq : ∀ z : ℂ, z ≠ 0 → F z = R z + H 0 * (z - 0)⁻¹ := fun z hz ↦ by
        simp only [R, hz, ↓reduceIte, sub_zero]; ring
      have hcongr : RiemannZeta.rectInt F a b (-U) U =
          RiemannZeta.rectInt (fun z ↦ R z + H 0 * (z - 0)⁻¹) a b (-U) U :=
        RiemannZeta.rectInt_congr
          (fun x _ ↦ hne_eq _ fun h ↦ by have := congrArg Complex.im h; simp at this; linarith)
          (fun x _ ↦ hne_eq _ fun h ↦ by have := congrArg Complex.im h; simp at this; linarith)
          (fun y _ ↦ hne_eq _ fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
          (fun y _ ↦ hne_eq _ fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
      have hc_inv : ContinuousOn (fun z : ℂ ↦ H 0 * (z - 0)⁻¹)
          (Set.uIcc a b ×ℂ {-U, U} ∪ {a, b} ×ℂ Set.uIcc (-U) U) :=
        continuousOn_const.mul (RiemannZeta.continuousOn_rectEdges_inv_sub (p := (0 : ℂ))
          (by simp [ha.ne']) (by simp [hb.ne])
          (by intro h; simp at h; linarith) (by intro h; simp at h; linarith))
      have hR_cont : ContinuousOn R (Set.uIcc a b ×ℂ {-U, U} ∪ {a, b} ×ℂ Set.uIcc (-U) U) :=
        hR_diff.continuousOn.mono fun z hz ↦ by
          rw [Set.uIcc_of_le (by linarith : a ≤ b), Set.uIcc_of_le (by linarith : -U ≤ U)] at hz
          rcases hz with h | h
          · have hre := (Complex.mem_reProdIm.mp h).1
            exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
          · rcases (Complex.mem_reProdIm.mp h).1 with h1 | h1
            · exact ⟨by linarith, by linarith⟩
            · rw [Set.mem_singleton_iff] at h1; exact ⟨by linarith, by linarith⟩
      rw [hcongr, RiemannZeta.rectInt_add_continuous hR_cont hc_inv,
        RiemannZeta.rectInt_eq_zero_of_diff (by linarith) (by linarith) (hR_diff.mono fun z hz ↦ by
          have hre := (Complex.mem_reProdIm.mp hz).1
          exact ⟨by linarith [hre.1], by linarith [hre.2]⟩),
        zero_add, RiemannZeta.rectInt_const_mul, RiemannZeta.rectInt_inv_sub (by simp [ha])
          (by simp [hb]) (by simp; linarith) (by simp; linarith)]; ring
  have hF_vert : ∀ x : ℝ, a ≤ x → x ≤ b → x ≠ 0 →
      Integrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) := fun x hxa hxb hx0 ↦ by
    have hcont : Continuous (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hmem : (x : ℂ) + (y : ℂ) * I ∈ U0 := by
          have : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
          exact ⟨by linarith, by linarith⟩
        exact (ContinuousAt.comp (g := H) (f := fun v : ℝ ↦ (x : ℂ) + (v : ℂ) * I)
          ((hdiff _ hmem).differentiableAt (hU0_open.mem_nhds hmem)).continuousAt
          (by fun_prop)).div (by fun_prop) (fun h ↦ hx0 (by simpa using congrArg Complex.re h))
    have hgi : Integrable (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) := by
      simpa only [show ∀ y : ℝ, -(1 / 2 : ℝ) * y ^ 2 = -(y ^ 2 / 2) by intro y; ring] using
        integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    refine (hgi.const_mul (C / |x|)).mono' hcont.aestronglyMeasurable (Eventually.of_forall
      fun y ↦ by
        dsimp only [F]; rw [norm_div, div_mul_eq_mul_div]
        exact div_le_div₀ (by positivity) (hbound x y hxa hxb) (abs_pos.mpr hx0)
          (by simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * I)))
  have hint_b := hF_vert b (by linarith) le_rfl hb.ne'
  have hint_a := hF_vert a le_rfl (by linarith) ha.ne
  have hhoriz : ∀ ε : ℝ, |ε| = 1 → Tendsto
      (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + ((ε * U : ℝ) : ℂ) * I)) atTop (𝓝 0) :=
    fun ε hε ↦ by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have htail : Tendsto (fun U : ℝ ↦ ((b - a) * C) * Real.exp (-(U ^ 2 / 2))) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).atTop_div_const
            (by norm_num : (0 : ℝ) < 2)))).const_mul ((b - a) * C)
      refine squeeze_zero_norm' ?_ htail
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hεU : |ε * U| = U := by rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun x : ℝ ↦ F ((x : ℂ) + ((ε * U : ℝ) : ℂ) * I))
        (C := C * Real.exp (-(U ^ 2 / 2))) fun x hx ↦ by
          rw [Set.uIoc_of_le (by linarith : a ≤ b)] at hx
          change ‖H ((x : ℂ) + ((ε * U : ℝ) : ℂ) * I) / ((x : ℂ) + ((ε * U : ℝ) : ℂ) * I)‖ ≤ _
          rw [norm_div]
          have hden : 1 ≤ ‖(x : ℂ) + ((ε * U : ℝ) : ℂ) * I‖ := by
            have := Complex.abs_im_le_norm ((x : ℂ) + ((ε * U : ℝ) : ℂ) * I)
            simp only [add_im, ofReal_im, mul_im, ofReal_re, Complex.I_im, mul_one, Complex.I_re,
              mul_zero, add_zero, zero_add] at this; linarith
          refine (div_le_self (norm_nonneg _) hden).trans ?_
          have h := hbound x (ε * U) hx.1.le hx.2
          rwa [show (ε * U) ^ 2 = U ^ 2 by rw [← sq_abs (ε * U), hεU]] at h
      exact hbd.trans_eq (by rw [abs_of_nonneg (by linarith : 0 ≤ b - a)]; ring)
  have hlim : Tendsto (fun U : ℝ ↦ RiemannZeta.rectInt F a b (-U) U) atTop
      (𝓝 (I * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)))) := by
    have hbot : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by simpa [neg_one_mul] using hhoriz (-1) (by norm_num)
    have htop : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + (U : ℂ) * I))
        atTop (𝓝 0) := by simpa [one_mul] using hhoriz 1 (by norm_num)
    simpa only [RiemannZeta.rectInt_def, Complex.ofReal_neg, sub_zero, zero_add, id_eq] using
      ((hbot.sub htop).add ((intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot
        tendsto_id).const_mul I)).sub ((intervalIntegral_tendsto_integral hint_a
          tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  have hEq := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with _ hU; exact (hrect _ hU).symm)) hlim
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨hint_b, hint_a, mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) ?_⟩
  calc 2 * (π : ℂ) * I * ((1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)))
      = I * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) -
          I * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)) := by field_simp [hpi]
    _ = 2 * (π : ℂ) * I * H 0 := hEq.symm

/-- Gaussian-damped contour-shift kernel `(2π)⁻¹ * M ^ w * exp (w ^ 2) / w`. -/
@[expose] noncomputable def gaussKer (M : ℕ) (w : ℂ) : ℂ :=
  (1 / (2 * (π : ℂ))) * ((M : ℂ) ^ w * Complex.exp (w ^ 2) / w)

/-- Vertical Gaussian decay bound for `exp ((x + i y) ^ 2)` when `|x| ≤ 1`. -/
lemma norm_exp_sq_le {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    ‖Complex.exp (((x : ℂ) + (y : ℂ) * I) ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) := by
  rw [Complex.norm_exp, show (((x : ℂ) + (y : ℂ) * I) ^ 2).re = x ^ 2 + -(y ^ 2) by
    simp [sq, Complex.mul_re]; ring, Real.exp_add]
  have hx2 : x ^ 2 ≤ 1 := by
    have : x ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.mpr (by rw [abs_one]; exact hx); linarith
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx2) (Real.exp_pos _).le

/-- Pointwise upper bound for `gaussKer M (x + i y)` on vertical lines with `0 < |x| ≤ 1`. -/
lemma norm_gaussKer_le {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1) (y : ℝ) :
    ‖gaussKer M ((x : ℂ) + (y : ℂ) * I)‖ ≤
      Real.exp 1 * |x|⁻¹ * (M : ℝ) ^ x * Real.exp (-(y ^ 2)) := by
  have hpi : ‖(1 : ℂ) / (2 * (π : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)
  have hinv : (‖(x : ℂ) + (y : ℂ) * I‖)⁻¹ ≤ |x|⁻¹ :=
    inv_anti₀ (abs_pos.mpr hx0) (by simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * I))
  dsimp only [gaussKer]
  rw [norm_mul (1 / _), norm_div (_ * _), norm_mul ((M : ℂ) ^ _), norm_nat_cpow_eq hM,
    show ((x : ℂ) + (y : ℂ) * I).re = x by simp, div_eq_mul_inv ((M : ℝ) ^ x * _)]
  calc _ ≤ 1 * ((M : ℝ) ^ x * (Real.exp 1 * Real.exp (-(y ^ 2))) * |x|⁻¹) := by
        gcongr; exact norm_exp_sq_le hx1 y
    _ = Real.exp 1 * |x|⁻¹ * (M : ℝ) ^ x * Real.exp (-(y ^ 2)) := by ring

/-- Shared Gaussian-damped contour-shift decomposition on `Re(s) = 1 / 2` for an arbitrary
head/tail splitting of `newformAnalyticL hk f` and `newformAnalyticL hk f.conj`. -/
private lemma L_an_decomp_half_aux {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ))
    {H_f T_f H_fc T_fc : ℂ → ℂ} {B_f B_fc C_fe C_ord : ℝ}
    (hBf : 0 ≤ B_f) (hBfc : 0 ≤ B_fc) (hC_fe : 0 < C_fe) (hC_ord : 0 < C_ord)
    (hHf_diff : Differentiable ℂ H_f) (hHfc_diff : Differentiable ℂ H_fc)
    (hHf_bd : ∀ z : ℂ, 0 ≤ z.re → ‖H_f z‖ ≤ B_f)
    (hHfc_bd : ∀ z : ℂ, 0 ≤ z.re → ‖H_fc z‖ ≤ B_fc)
    (hsplit_f : ∀ z : ℂ, 1 < z.re → newformAnalyticL hk f z = H_f z + T_f z)
    (hsplit_fc : ∀ z : ℂ, 1 < z.re → newformAnalyticL hk f.conj z = H_fc z + T_fc z)
    (hfe_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖feFactor f z‖ ≤ C_fe * (1 + |z.im|) ^ (1 - 2 * z.re))
    (hord : ∀ z : ℂ, ‖newformAnalyticL hk f z‖ ≤ C_ord * Real.exp (‖z‖ ^ (3 / 2 : ℝ)))
    {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    newformAnalyticL hk f s = H_f s + feFactor f s * H_fc (1 - s) +
      (∫ y : ℝ, gaussKer M (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) *
        H_f (s + ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) +
      (∫ y : ℝ, gaussKer M (((1 : ℝ) : ℂ) + (y : ℂ) * I) *
        T_f (s + ((1 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (∫ y : ℝ, (gaussKer M (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          feFactor f (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
        H_fc (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) -
      (∫ y : ℝ, (gaussKer M (((-1 : ℝ) : ℂ) + (y : ℂ) * I) *
          feFactor f (s + ((-1 : ℝ) : ℂ) + (y : ℂ) * I)) *
        T_fc (1 - s - (((-1 : ℝ) : ℂ) + (y : ℂ) * I))) := by
  intro s
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set E : ℂ → ℂ := fun w ↦ (M : ℂ) ^ w * Complex.exp (w ^ 2)
  have hE_diff : Differentiable ℂ E := (differentiable_id.const_cpow (Or.inl hM_ne)).mul
    (Complex.differentiable_exp.comp (differentiable_id.pow 2))
  have hE_bd : ∀ x y : ℝ, |x| ≤ 1 →
      ‖E ((x : ℂ) + (y : ℂ) * I)‖ ≤ (M : ℝ) * Real.exp 1 * Real.exp (-(y ^ 2)) := fun x y hx ↦ by
    dsimp only [E]; rw [norm_mul, norm_nat_cpow_eq hM, show ((x : ℂ) + (y : ℂ) * I).re = x by simp]
    have hM1 : (M : ℝ) ^ x ≤ (M : ℝ) := (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr hM) (abs_le.mp hx).2).trans_eq (Real.rpow_one _)
    exact (mul_le_mul hM1 (norm_exp_sq_le hx y) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  set HL : ℂ → ℂ := fun w ↦ newformAnalyticL hk f (s + w) * E w
  set H₁ : ℂ → ℂ := fun w ↦ H_f (s + w) * E w
  set H₂ : ℂ → ℂ := fun w ↦ feFactor f (s + w) * H_fc (1 - s - w) * E w
  have hL_sh := vertical_shift_pole (H := HL) (a := -1) (b := 1)
    (C := C_ord * Real.exp (4 * (2 + |t|) ^ (3 / 2 : ℝ)) * (M : ℝ) * Real.exp 1 *
      Real.exp (8 * (4 : ℝ) ^ 4)) (by norm_num) (by norm_num) (by positivity)
    (((differentiable_L_an hk f).comp (differentiable_id.const_add s)).mul hE_diff).differentiableOn
    fun x y hxa hxb ↦ by
      dsimp only [HL]; rw [norm_mul]
      have hsw : ‖s + ((x : ℂ) + (y : ℂ) * I)‖ ≤ (2 + |t|) + |y| := by
        have := Complex.norm_le_abs_re_add_abs_im (s + ((x : ℂ) + (y : ℂ) * I))
        have hre : |(s + ((x : ℂ) + (y : ℂ) * I)).re| ≤ 2 := by
          rw [show (s + ((x : ℂ) + (y : ℂ) * I)).re = 1 / 2 + x by simp [s], abs_le]
          exact ⟨by linarith, by linarith⟩
        have him : |(s + ((x : ℂ) + (y : ℂ) * I)).im| ≤ |t| + |y| := by
          rw [show (s + ((x : ℂ) + (y : ℂ) * I)).im = t + y by simp [s]]; exact abs_add_le t y
        linarith
      have hL : ‖newformAnalyticL hk f (s + ((x : ℂ) + (y : ℂ) * I))‖ ≤ C_ord *
          Real.exp (4 * (2 + |t|) ^ (3 / 2 : ℝ)) * Real.exp (4 * |y| ^ (3 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        exact (hord _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          ((Real.rpow_le_rpow (norm_nonneg _) hsw (by norm_num)).trans
            (rpow_three_half_add_le (by positivity) (abs_nonneg y)))) hC_ord.le)
      calc _ ≤ (C_ord * Real.exp (4 * (2 + |t|) ^ (3 / 2 : ℝ)) *
                Real.exp (4 * |y| ^ (3 / 2 : ℝ))) *
              ((M : ℝ) * Real.exp 1 * Real.exp (-(y ^ 2))) :=
            mul_le_mul hL (hE_bd x y (abs_le.mpr ⟨hxa, hxb⟩)) (norm_nonneg _) (by positivity)
        _ = C_ord * Real.exp (4 * (2 + |t|) ^ (3 / 2 : ℝ)) * (M : ℝ) * Real.exp 1 *
              (Real.exp (4 * |y| ^ (3 / 2 : ℝ)) * Real.exp (-(y ^ 2))) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (exp_three_half_mul_exp_neg_sq (by norm_num) y)
            (by positivity)).trans_eq (by ring)
  have h1_sh := vertical_shift_pole (H := H₁) (a := -(1 / 2 : ℝ)) (b := 1)
    (C := B_f * (M : ℝ) * Real.exp 1) (by norm_num) (by norm_num) (by positivity)
    ((hHf_diff.comp (differentiable_id.const_add s)).mul hE_diff).differentiableOn
    fun x y hxa hxb ↦ by
      dsimp only [H₁]; rw [norm_mul]
      calc _ ≤ B_f * ((M : ℝ) * Real.exp 1 * Real.exp (-(y ^ 2))) :=
            mul_le_mul (hHf_bd _ (by simp [s]; linarith))
              (hE_bd x y (abs_le.mpr ⟨by linarith, hxb⟩)) (norm_nonneg _) (by positivity)
        _ = B_f * (M : ℝ) * Real.exp 1 * Real.exp (-(y ^ 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y]))
            (by positivity)
  have h2_sh := vertical_shift_pole (H := H₂) (a := -1) (b := 1 / 4)
    (C := C_fe * (1 + |t|) ^ 2 * B_fc * (M : ℝ) * Real.exp 1 * 4)
    (by norm_num) (by norm_num) (by positivity) (fun w hw ↦ by
      have hsw : s + w ∈ {z : ℂ | z.re < 1} := by
        simp only [Set.mem_ofPred_eq, s, add_re, div_ofNat_re, one_re, mul_re, ofReal_re,
          Complex.I_re, mul_zero, ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        linarith [hw.2]
      exact (((((differentiableOn_feFactor hk f _ hsw).differentiableAt
        ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hsw)).comp
        w (differentiableAt_id.const_add s)).mul (hHfc_diff.differentiableAt.comp
          w ((differentiableAt_const _).sub differentiableAt_id))).mul
            (hE_diff w)).differentiableWithinAt)
    fun x y hxa hxb ↦ by
      have hfe := hfe_bd (s + ((x : ℂ) +
        (y : ℂ) * I)) (by simp [s]; linarith) (by simp [s]; linarith)
      have hpow : (1 + |(s + ((x : ℂ) + (y : ℂ) * I)).im|) ^
          (1 - 2 * (s + ((x : ℂ) + (y : ℂ) * I)).re) ≤ (1 + |t|) ^ 2 * (1 + |y|) ^ 2 := by
        rw [show |(s + ((x : ℂ) + (y : ℂ) * I)).im| = |t + y| by simp [s],
          show (s + ((x : ℂ) + (y : ℂ) * I)).re = 1 / 2 + x by simp [s]]
        refine (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (t + y)])
          (by linarith : 1 - 2 * (1 / 2 + x) ≤ 2)).trans (by
            rw [Real.rpow_two, ← mul_pow]; exact pow_le_pow_left₀ (by positivity)
              (by nlinarith [abs_add_le t y, abs_nonneg t, abs_nonneg y]) 2)
      have hpoly0 : (1 + |y|) ^ 2 ≤ 4 * Real.exp (y ^ 2 / 2) := by
        nlinarith [Real.add_one_le_exp (y ^ 2 / 2), sq_nonneg (1 - |y|), sq_abs y]
      have hpoly : (1 + |y|) ^ 2 * Real.exp (-(y ^ 2)) ≤ 4 * Real.exp (-(y ^ 2 / 2)) :=
        (mul_le_mul_of_nonneg_right hpoly0 (Real.exp_pos _).le).trans_eq
          (by rw [mul_assoc, ← Real.exp_add]; ring_nf)
      dsimp only [H₂]; rw [norm_mul, norm_mul]
      calc _ ≤ (C_fe * ((1 + |t|) ^ 2 * (1 + |y|) ^ 2)) * B_fc *
              ((M : ℝ) * Real.exp 1 * Real.exp (-(y ^ 2))) :=
            mul_le_mul (mul_le_mul (hfe.trans (mul_le_mul_of_nonneg_left hpow hC_fe.le))
              (hHfc_bd _ (by simp [s]; linarith)) (norm_nonneg _) (by positivity))
              (hE_bd x y (abs_le.mpr ⟨hxa, by linarith⟩)) (norm_nonneg _) (by positivity)
        _ = C_fe * (1 + |t|) ^ 2 * B_fc * (M : ℝ) * Real.exp 1 *
              ((1 + |y|) ^ 2 * Real.exp (-(y ^ 2))) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq (by ring)
  have hsplit_b : (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, HL (((1 : ℝ) : ℂ) + (y : ℂ) * I) / (((1 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ (((1 : ℝ) : ℂ) + (y : ℂ) * I) / (((1 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ, gaussKer M (((1 : ℝ) : ℂ) + (y : ℂ) * I) *
        T_f (s + ((1 : ℝ) : ℂ) + (y : ℂ) * I) := by
    rw [← mul_sub, ← integral_sub hL_sh.1 h1_sh.1, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only [HL, H₁, E, gaussKer]; rw [hsplit_f _ (by simp [s]), add_assoc s]; ring)
  have hsplit_a : (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, HL (((-1 : ℝ) : ℂ) + (y : ℂ) * I) / (((-1 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ (((-1 : ℝ) : ℂ) + (y : ℂ) * I) / (((-1 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ, (gaussKer M (((-1 : ℝ) : ℂ) + (y : ℂ) * I) *
          feFactor f (s + ((-1 : ℝ) : ℂ) + (y : ℂ) * I)) *
        T_fc (1 - s - (((-1 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    rw [← mul_sub, ← integral_sub hL_sh.2.1 h2_sh.2.1, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only [HL, H₂, E, gaussKer]; set z : ℂ := s + (((-1 : ℝ) : ℂ) + (y : ℂ) * I)
      rw [L_an_eq_feFactor_mul hk f (by simp [z, s]; norm_num),
        hsplit_fc _ (by simp [z, s]; norm_num),
        show 1 - z = 1 - s - (((-1 : ℝ) : ℂ) + (y : ℂ) * I) by dsimp only [z]; ring,
        show z = s + ((-1 : ℝ) : ℂ) + (y : ℂ) * I by dsimp only [z]; ring]; ring)
  have h1_rew : (1 / (2 * (π : ℂ))) *
      (∫ y : ℝ, H₁ (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) /
        (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ, gaussKer M (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) *
        H_f (s + ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only [H₁, E, gaussKer]; rw [add_assoc s]; ring)
  have h2_rew : (1 / (2 * (π : ℂ))) *
      (∫ y : ℝ, H₂ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) / (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ, (gaussKer M (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          feFactor f (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
        H_fc (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only [H₂, E, gaussKer]; rw [add_assoc s]; ring)
  have hL_eq := hL_sh.2.2; simp only [HL, E, add_zero, Complex.cpow_zero, mul_one,
    zero_pow two_ne_zero, Complex.exp_zero] at hL_eq
  have h1_eq := h1_sh.2.2; simp only [H₁, E, add_zero, Complex.cpow_zero, mul_one,
    zero_pow two_ne_zero, Complex.exp_zero] at h1_eq
  have h2_eq := h2_sh.2.2; simp only [H₂, E, add_zero, sub_zero, Complex.cpow_zero, mul_one,
    zero_pow two_ne_zero, Complex.exp_zero] at h2_eq
  linear_combination -hL_eq + h1_eq + h2_eq + hsplit_b - hsplit_a + h1_rew - h2_rew

/-- Gaussian-damped sharp approximate functional equation of `newformAnalyticL hk f` on the
critical line `s = 1 / 2 + i t`. -/
theorem L_an_decomp_half {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_rs C_rs' C_fe C_ord : ℝ}
    (hC_rs : 0 < C_rs) (hC_rs' : 0 < C_rs') (hC_fe : 0 < C_fe) (hC_ord : 0 < C_ord)
    (hsum1 : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C_rs * (M : ℝ))
    (hsum1' : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f.conj n‖ ≤ C_rs' * (M : ℝ))
    (hfe_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖feFactor f z‖ ≤ C_fe * (1 + |z.im|) ^ (1 - 2 * z.re))
    (hord : ∀ z : ℂ, ‖newformAnalyticL hk f z‖ ≤ C_ord * Real.exp (‖z‖ ^ (3 / 2 : ℝ)))
    {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    newformAnalyticL hk f s = headL f M s + feFactor f s * headL f.conj M (1 - s) +
      (∫ y : ℝ, gaussKer M (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) *
        headL f M (s + ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) +
      (∫ y : ℝ, gaussKer M (((1 : ℝ) : ℂ) + (y : ℂ) * I) *
        tailL f M (s + ((1 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (∫ y : ℝ, (gaussKer M (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          feFactor f (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
        headL f.conj M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) -
      (∫ y : ℝ, (gaussKer M (((-1 : ℝ) : ℂ) + (y : ℂ) * I) *
          feFactor f (s + ((-1 : ℝ) : ℂ) + (y : ℂ) * I)) *
        tailL f.conj M (1 - s - (((-1 : ℝ) : ℂ) + (y : ℂ) * I))) :=
  L_an_decomp_half_aux hk f (B_f := C_rs * (M : ℝ)) (B_fc := C_rs' * (M : ℝ))
    (by positivity) (by positivity) hC_fe hC_ord
    (differentiable_headL f M) (differentiable_headL f.conj M)
    (fun _ hz ↦ norm_headL_le_of_re_nonneg f hsum1 hM hz)
    (fun _ hz ↦ norm_headL_le_of_re_nonneg f.conj hsum1' hM hz)
    (fun _ hz ↦ L_an_eq_headL_add_tailL hk f M hz)
    (fun _ hz ↦ L_an_eq_headL_add_tailL hk f.conj M hz)
    hfe_bd hord hM t

/-- Gaussian-damped $C^4$-smoothed approximate functional equation of `newformAnalyticL hk f` on
the critical line `s = 1 / 2 + i t`. -/
theorem L_an_smooth_decomp_half {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_rs C_rs' C_fe C_ord : ℝ}
    (hC_rs : 0 < C_rs) (hC_rs' : 0 < C_rs') (hC_fe : 0 < C_fe) (hC_ord : 0 < C_ord)
    (hsum1 : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C_rs * (M : ℝ))
    (hsum1' : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f.conj n‖ ≤ C_rs' * (M : ℝ))
    (hfe_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖feFactor f z‖ ≤ C_fe * (1 + |z.im|) ^ (1 - 2 * z.re))
    (hord : ∀ z : ℂ, ‖newformAnalyticL hk f z‖ ≤ C_ord * Real.exp (‖z‖ ^ (3 / 2 : ℝ)))
    {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    newformAnalyticL hk f s = smoothHeadL f M s + feFactor f s * smoothHeadL f.conj M (1 - s) +
      (∫ y : ℝ, gaussKer M (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) *
        smoothHeadL f M (s + ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) +
      (∫ y : ℝ, gaussKer M (((1 : ℝ) : ℂ) + (y : ℂ) * I) *
        smoothTailL f M (s + ((1 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (∫ y : ℝ, (gaussKer M (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          feFactor f (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
        smoothHeadL f.conj M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) -
      (∫ y : ℝ, (gaussKer M (((-1 : ℝ) : ℂ) + (y : ℂ) * I) *
          feFactor f (s + ((-1 : ℝ) : ℂ) + (y : ℂ) * I)) *
        smoothTailL f.conj M (1 - s - (((-1 : ℝ) : ℂ) + (y : ℂ) * I))) :=
  L_an_decomp_half_aux hk f (B_f := 2 * C_rs * (M : ℝ)) (B_fc := 2 * C_rs' * (M : ℝ))
    (by positivity) (by positivity) hC_fe hC_ord
    (differentiable_smoothHeadL f M) (differentiable_smoothHeadL f.conj M)
    (fun _ hz ↦ norm_smoothHeadL_le_of_re_nonneg f hsum1 hM hz)
    (fun _ hz ↦ norm_smoothHeadL_le_of_re_nonneg f.conj hsum1' hM hz)
    (fun _ hz ↦ L_an_eq_smoothHeadL_add_smoothTailL hk f hM hz)
    (fun _ hz ↦ L_an_eq_smoothHeadL_add_smoothTailL hk f.conj hM hz)
    hfe_bd hord hM t

/-- Joint continuity of `gaussKer M (x + i p.2)` on `ℝ × ℝ` for `x ≠ 0`. -/
lemma cont_gaussKer_snd {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : x ≠ 0) :
    Continuous (fun p : ℝ × ℝ ↦ gaussKer M ((x : ℂ) + (p.2 : ℂ) * I)) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_const.mul
    ((((Continuous.const_cpow (by fun_prop)
      (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).continuousAt).mul
      (by fun_prop)).div (by fun_prop) (fun h0 ↦ hx (by simpa using congrArg Complex.re h0)))

/-- Joint continuity of `feFactor f (σ + i p.1 + x + i p.2)` on `ℝ × ℝ` when `σ + x < 1`. -/
lemma cont_feFactor_shift {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {σ x : ℝ} (hx : σ + x < 1) :
    Continuous (fun p : ℝ × ℝ ↦
      feFactor f ((σ : ℂ) + (p.1 : ℂ) * I + (x : ℂ) + (p.2 : ℂ) * I)) :=
  continuous_iff_continuousAt.mpr fun _ ↦ ContinuousAt.comp (g := feFactor f)
    ((differentiableOn_feFactor hk f _ (by simp; linarith)).differentiableAt
      ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (by simp; linarith))).continuousAt (by fun_prop)

/-- Continuity of `tailL f M (w p)` along any continuous map `w` into `Re(s) > 1`. -/
lemma cont_tailL_shift {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (M : ℕ) {w : ℝ × ℝ → ℂ} (hw : Continuous w)
    (hre : ∀ p, 1 < (w p).re) : Continuous (fun p ↦ tailL f M (w p)) := by
  rw [show (fun p ↦ tailL f M (w p)) = fun p ↦ newformAnalyticL hk f (w p) - headL f M (w p) from
    funext fun p ↦ by linear_combination -(L_an_eq_headL_add_tailL hk f M (s := w p) (hre p))]
  exact ((differentiable_L_an hk f).continuous.comp hw).sub
    ((differentiable_headL f M).continuous.comp hw)

end PaperLib.LSeries
