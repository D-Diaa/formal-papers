/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.SymmetricContraction

import PaperLib.Analysis.SemigroupMultiplier.ContractionTransference
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Cowling's Imaginary-Power Theorem for Symmetric Contraction Semigroups

This module proves Cowling's imaginary-power theorem (Cowling 1983, Corollary 1; cf. Stein 1970,
Ch. IV, §6, Corollary 3) unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for symmetric contraction semigroups on $\sigma$-finite measure spaces:

1. **Gamma inverse bound**: `‖Complex.Gamma (1 - I * u)‖⁻¹ ≤ Real.exp ((π / 2) * |u|)` via
   Euler's reflection formula and `1 - e^{-2 y} ≤ 2 y`.
2. **Mellin summation-by-parts approximation**: defines `mellinApproxSymbol u δ N` as a finite
   combination of `semigroupSymbol ((k * δ : ℝ) : ℂ)` with `mellinTotalKernel u N` weights,
   establishes the uniform pointwise bound `‖mellinApproxSymbol u δ N lam‖ ≤ 1` (vanishing at
   `lam = 0`), and proves pointwise convergence on `[0, ∞)` to
   `Complex.Gamma (1 - I * u) * imaginaryPowerSymbol u lam` by Lebesgue dominated convergence.
3. **Intermediate `1 < q ≤ 2` bound**: transfers Coifman–Weiss transference
   (`eLpNorm_mellinTotalConv_contraction`) through strong $L^2$ convergence and Fatou's lemma.
4. **Riesz–Thorin & adjoint duality for full `1 < p < ∞`**: interpolates near `q → 1⁺` against
   the `p = 2` Hilbert contraction (`eLpNorm_spectralImaginaryPower_two_le`) for `1 < p < 2`, and
   passes to `2 < p` via `ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le` and
   `spectralImaginaryPower_adjoint`.

## Main declarations

* `MeasureTheory.cowling_imaginaryPower_lp`: Cowling's universal $L^p(\mu)$ imaginary-power bound
  for symmetric contraction semigroups on $\sigma$-finite measure spaces ($1 < p < \infty$,
  $\varepsilon > 0$), with a measure- and semigroup-independent constant $C(p, \varepsilon) > 1$.
* `MeasureTheory.cowling_imaginaryPower_lp_one`: standard specialization at $\varepsilon = 1$,
  giving exponential growth $\exp((\pi |1/p - 1/2| + 1) |u|)$.
* `MeasureTheory.cowling_imaginaryPower_lp_of_semigroup`: specialization to a fixed symmetric
  contraction semigroup on a $\sigma$-finite measure space.

## Source correspondence

* Literature:
  * M. G. Cowling, *Harmonic analysis on semigroups*, Ann. of Math. (2) **117** (1983), no. 2,
    267–283, Corollary 1 (p. 270).
  * E. M. Stein, *Topics in Harmonic Analysis Related to the Littlewood–Paley Theory*, Annals of
    Mathematics Studies, No. 63, Princeton University Press, 1970, Ch. IV, §6, Corollary 3
    (p. 121).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real BigOperators Topology ComplexConjugate
open Filter MeasureTheory Set TauCeti
open PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

universe v

/-! ### 1. Reciprocal Gamma Bound on `1 - i u` -/

private lemma norm_inv_Gamma_one_sub_I_mul_le (u : ℝ) :
    ‖Complex.Gamma (1 - Complex.I * (u : ℂ))‖⁻¹ ≤ Real.exp ((Real.pi / 2) * |u|) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  let z : ℂ := Complex.I * (u : ℂ)
  have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hu)
  have hconj_arg : starRingEnd ℂ (1 - z) = 1 + z := by
    simp only [z, map_sub, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hGamma_conj :
      starRingEnd ℂ (Complex.Gamma (1 - z)) = z * Complex.Gamma z := by
    rw [← Complex.Gamma_conj, hconj_arg, add_comm, Complex.Gamma_add_one z hz]
  have hrefl : Complex.Gamma z * Complex.Gamma (1 - z) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) :=
    Complex.Gamma_mul_Gamma_one_sub z
  have hsin_eq : Complex.sin ((Real.pi : ℂ) * z) =
      ((Real.exp (Real.pi * u) - Real.exp (-(Real.pi * u)) : ℝ) : ℂ) * Complex.I / 2 := by
    rw [Complex.sin]
    have h1 : -((Real.pi : ℂ) * z) * Complex.I = ((Real.pi * u : ℝ) : ℂ) := by
      dsimp [z]
      calc -((Real.pi : ℂ) * (Complex.I * (u : ℂ))) * Complex.I
          = -(Real.pi : ℂ) * (u : ℂ) * Complex.I ^ 2 := by ring
        _ = ((Real.pi * u : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have h2 : ((Real.pi : ℂ) * z) * Complex.I = ((-(Real.pi * u) : ℝ) : ℂ) := by
      dsimp [z]
      calc ((Real.pi : ℂ) * (Complex.I * (u : ℂ))) * Complex.I
          = (Real.pi : ℂ) * (u : ℂ) * Complex.I ^ 2 := by ring
        _ = ((-(Real.pi * u) : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub]
  have hdiff_ne : Real.exp (Real.pi * u) - Real.exp (-(Real.pi * u)) ≠ 0 := by
    intro heq
    have hexp := Real.exp_injective (sub_eq_zero.mp heq)
    have hpu : Real.pi * u = 0 := by linarith
    exact (mul_ne_zero Real.pi_pos.ne' hu) hpu
  have hdiffC_ne : ((Real.exp (Real.pi * u) - Real.exp (-(Real.pi * u)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hdiff_ne
  have hnorm_sqC : ((‖Complex.Gamma (1 - z)‖ ^ 2 : ℝ) : ℂ) =
      (((2 * Real.pi * u) /
        (Real.exp (Real.pi * u) - Real.exp (-(Real.pi * u))) : ℝ) : ℂ) := by
    have hmul := Complex.mul_conj (Complex.Gamma (1 - z))
    rw [Complex.normSq_eq_norm_sq] at hmul
    rw [← hmul, hGamma_conj]
    calc Complex.Gamma (1 - z) * (z * Complex.Gamma z)
        = z * (Complex.Gamma z * Complex.Gamma (1 - z)) := by ring
      _ = z * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by rw [hrefl]
      _ = (Complex.I * (u : ℂ)) * ((Real.pi : ℂ) /
            (((Real.exp (Real.pi * u) - Real.exp (-(Real.pi * u)) : ℝ) : ℂ) *
              Complex.I / 2)) := by rw [hsin_eq]
      _ = (((2 * Real.pi * u) /
            (Real.exp (Real.pi * u) - Real.exp (-(Real.pi * u))) : ℝ) : ℂ) := by
          push_cast
          field_simp [Complex.I_ne_zero, hdiffC_ne]
  have hnorm_sq : ‖Complex.Gamma (1 - z)‖ ^ 2 =
      (2 * Real.pi * u) / (Real.exp (Real.pi * u) - Real.exp (-(Real.pi * u))) :=
    Complex.ofReal_inj.mp hnorm_sqC
  set y : ℝ := Real.pi * |u|
  have hy_pos : 0 < y := mul_pos Real.pi_pos (abs_pos.mpr hu)
  have hinv_sq : (‖Complex.Gamma (1 - z)‖⁻¹) ^ 2 =
      (Real.exp y - Real.exp (-y)) / (2 * y) := by
    rw [inv_pow, hnorm_sq, inv_div]
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · have hy_eq : y = -(Real.pi * u) := by
        dsimp [y]; rw [abs_of_neg hneg]; ring
      rw [hy_eq, neg_neg]
      have hden : 2 * Real.pi * u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hu
      have hden' : 2 * -(Real.pi * u) ≠ 0 := by linarith
      field_simp [hden, hden']
      ring
    · have hy_eq : y = Real.pi * u := by dsimp [y]; rw [abs_of_pos hpos]
      rw [hy_eq]
      ring
  have hexp_bound : Real.exp y - Real.exp (-y) ≤ 2 * y * Real.exp y := by
    have h1 := Real.add_one_le_exp (-2 * y)
    have h2 : 1 - Real.exp (-2 * y) ≤ 2 * y := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos y).le
    have hlhs : (1 - Real.exp (-2 * y)) * Real.exp y = Real.exp y - Real.exp (-y) := by
      rw [sub_mul, one_mul, ← Real.exp_add]
      congr 1
      ring_nf
    rw [hlhs] at h3
    linarith
  have hdiv_bound : (‖Complex.Gamma (1 - z)‖⁻¹) ^ 2 ≤ (Real.exp ((Real.pi / 2) * |u|)) ^ 2 := by
    rw [hinv_sq, div_le_iff₀ (by positivity : 0 < 2 * y)]
    have hsq : (Real.exp ((Real.pi / 2) * |u|)) ^ 2 = Real.exp y := by
      rw [sq, ← Real.exp_add]
      congr 1
      dsimp [y]
      ring
    rw [hsq]
    linarith
  exact (sq_le_sq₀ (inv_nonneg.mpr (norm_nonneg _)) (Real.exp_pos _).le).mp hdiv_bound

/-! ### 2. Mellin Summation-by-Parts Approximation and Dominated Convergence -/

private lemma sum_mellinTotalKernel_mul_pow (u : ℝ) {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    (∑ k ∈ Finset.range (N + 1), mellinTotalKernel u N (k : ℤ) * z ^ k) =
      ∑ k ∈ Finset.range N,
        (mellinRamp ((k : ℝ) / N) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) *
          z ^ k * (1 - z) := by
  have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.mp hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let b : ℕ → ℂ := fun k ↦
    (mellinRamp ((k : ℝ) / N) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ))
  have hb0 : mellinTotalKernel u N (0 : ℤ) = b 0 := by
    dsimp [b]
    rw [mellinTotalKernel_zero]
    have hr0 : mellinRamp 0 = 1 := mellinRamp_eq_one_of_le (by norm_num)
    simp [hr0]
  have hbN : b N = 0 := by
    dsimp [b]
    rw [div_self hNpos.ne', mellinRamp_eq_zero_of_ge le_rfl, Complex.ofReal_zero, zero_mul]
  have hstep : ∀ k ∈ Finset.range N,
      mellinTotalKernel u N ((k + 1 : ℕ) : ℤ) = b (k + 1) - b k := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.mp hk
    have hk1_ge1 : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
    have hk1_leN : ((k + 1 : ℕ) : ℤ) ≤ N := by exact_mod_cast hkN
    rw [mellinTotalKernel_of_mem hk1_ge1 hk1_leN hN0]
    dsimp [b]
    push_cast
    rw [add_sub_cancel_right]
  rw [Finset.sum_range_succ', Nat.cast_zero, hb0]
  have hsplit :
      (∑ k ∈ Finset.range N, mellinTotalKernel u N ((k + 1 : ℕ) : ℤ) * z ^ (k + 1)) =
        (∑ k ∈ Finset.range N, b (k + 1) * z ^ (k + 1)) -
          ∑ k ∈ Finset.range N, b k * z ^ (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hstep k hk, sub_mul]
  rw [hsplit]
  have hhead : (∑ k ∈ Finset.range N, b (k + 1) * z ^ (k + 1)) + b 0 * z ^ 0 =
      ∑ k ∈ Finset.range N, b k * z ^ k := by
    calc (∑ k ∈ Finset.range N, b (k + 1) * z ^ (k + 1)) + b 0 * z ^ 0
        = ∑ k ∈ Finset.range (N + 1), b k * z ^ k :=
          (Finset.sum_range_succ' (fun k ↦ b k * z ^ k) N).symm
      _ = (∑ k ∈ Finset.range N, b k * z ^ k) + b N * z ^ N := Finset.sum_range_succ _ N
      _ = ∑ k ∈ Finset.range N, b k * z ^ k := by rw [hbN, zero_mul, add_zero]
  calc (∑ k ∈ Finset.range N, b (k + 1) * z ^ (k + 1)) -
          (∑ k ∈ Finset.range N, b k * z ^ (k + 1)) + b 0 * z ^ 0
      = ((∑ k ∈ Finset.range N, b (k + 1) * z ^ (k + 1)) + b 0 * z ^ 0) -
          ∑ k ∈ Finset.range N, b k * z ^ (k + 1) := by ring
    _ = (∑ k ∈ Finset.range N, b k * z ^ k) - ∑ k ∈ Finset.range N, b k * z ^ (k + 1) := by
        rw [hhead]
    _ = ∑ k ∈ Finset.range N, b k * z ^ k * (1 - z) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ]
        ring

private def mellinApproxSymbol (u δ : ℝ) (N : ℕ) : BoundedBorelFunction ℝ :=
  ((δ : ℂ) ^ (-Complex.I * (u : ℂ))) •
    ∑ k ∈ Finset.range (N + 1),
      mellinTotalKernel u N (k : ℤ) • semigroupSymbol ((k * δ : ℝ) : ℂ)

private def evalBorelHom (lam : ℝ) : BoundedBorelFunction ℝ →+ ℂ where
  toFun f := f lam
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma mellinApproxSymbol_apply (u δ : ℝ) (N : ℕ) (lam : ℝ) :
    mellinApproxSymbol u δ N lam =
      (δ : ℂ) ^ (-Complex.I * (u : ℂ)) *
        ∑ k ∈ Finset.range (N + 1),
          mellinTotalKernel u N (k : ℤ) * semigroupSymbol ((k * δ : ℝ) : ℂ) lam := by
  dsimp [mellinApproxSymbol]
  rw [BoundedBorelFunction.smul_apply]
  congr 1
  change evalBorelHom lam (∑ k ∈ Finset.range (N + 1), _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (mellinTotalKernel u N (k : ℤ) • semigroupSymbol ((k * δ : ℝ) : ℂ)) lam = _
  rw [BoundedBorelFunction.smul_apply]

private lemma mellinApproxSymbol_apply_of_nonneg (u : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    mellinApproxSymbol u δ N lam =
      (δ : ℂ) ^ (-Complex.I * (u : ℂ)) *
        ∑ k ∈ Finset.range N,
          (mellinRamp ((k : ℝ) / N) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) *
            (Real.exp (-δ * lam) : ℂ) ^ k * (1 - (Real.exp (-δ * lam) : ℂ)) := by
  rw [mellinApproxSymbol_apply]
  congr 1
  have hsum_eq :
      (∑ k ∈ Finset.range (N + 1),
        mellinTotalKernel u N (k : ℤ) * semigroupSymbol ((k * δ : ℝ) : ℂ) lam) =
        ∑ k ∈ Finset.range (N + 1),
          mellinTotalKernel u N (k : ℤ) * (Real.exp (-δ * lam) : ℂ) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkδ : 0 ≤ (((k : ℝ) * δ : ℝ) : ℂ).re := by
      simpa using mul_nonneg (Nat.cast_nonneg k) hδ
    rw [semigroupSymbol_apply_of_re_nonneg hkδ, ite_eq_left hlam, ← Complex.ofReal_pow,
      ← Real.exp_nat_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  rw [hsum_eq, sum_mellinTotalKernel_mul_pow u hN]

private lemma mellinApproxSymbol_zero (u : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {N : ℕ} (hN : 1 ≤ N) :
    mellinApproxSymbol u δ N 0 = 0 := by
  rw [mellinApproxSymbol_apply_of_nonneg u hδ hN le_rfl]
  simp

private lemma norm_mellinApproxSymbol_le_one (u : ℝ) {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N)
    (lam : ℝ) :
    ‖mellinApproxSymbol u δ N lam‖ ≤ 1 := by
  rcases lt_or_ge lam 0 with hneg | hnonneg
  · rw [mellinApproxSymbol_apply]
    have hsum0 :
        (∑ k ∈ Finset.range (N + 1),
          mellinTotalKernel u N (k : ℤ) * semigroupSymbol ((k * δ : ℝ) : ℂ) lam) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hkδ : 0 ≤ (((k : ℝ) * δ : ℝ) : ℂ).re := by
          simpa using mul_nonneg (Nat.cast_nonneg k) hδ.le
        rw [semigroupSymbol_apply_of_re_nonneg hkδ, ite_eq_right (not_le.mpr hneg), mul_zero]
    rw [hsum0, mul_zero, norm_zero]
    exact zero_le_one
  · rw [mellinApproxSymbol_apply_of_nonneg u hδ.le hN hnonneg, norm_mul]
    have hδ_norm : ‖(δ : ℂ) ^ (-Complex.I * (u : ℂ))‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hδ]
      simp
    rw [hδ_norm, one_mul]
    set r : ℝ := Real.exp (-δ * lam)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hterm_le : ∀ k ∈ Finset.range N,
        ‖(mellinRamp ((k : ℝ) / N) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) *
          (r : ℂ) ^ k * (1 - (r : ℂ))‖ ≤ r ^ k - r ^ (k + 1) := fun k _ ↦ by
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hcpow : ‖(((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ))‖ = 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hk1_pos]
        simp
      have hramp : ‖(mellinRamp ((k : ℝ) / N) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (mellinRamp_nonneg _)]
        exact mellinRamp_le_one _
      have h1r : ‖(1 - (r : ℂ))‖ = 1 - r := by
        rw [show (1 - (r : ℂ)) = ((1 - r : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hr_le)]
      have hrC : ‖(r : ℂ)‖ = r := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      rw [norm_mul, norm_mul, norm_mul, hcpow, mul_one, norm_pow, hrC, h1r]
      calc ‖(mellinRamp ((k : ℝ) / N) : ℂ)‖ * r ^ k * (1 - r)
          ≤ 1 * r ^ k * (1 - r) := by gcongr
        _ = r ^ k - r ^ (k + 1) := by rw [one_mul, pow_succ]; ring
    calc ‖∑ k ∈ Finset.range N, _‖
        ≤ ∑ k ∈ Finset.range N, ‖(mellinRamp ((k : ℝ) / N) : ℂ) *
            (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) *
            (r : ℂ) ^ k * (1 - (r : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (r ^ k - r ^ (k + 1)) := Finset.sum_le_sum hterm_le
      _ = r ^ 0 - r ^ N := Finset.sum_range_sub' (fun k ↦ r ^ k) N
      _ ≤ 1 := by rw [pow_zero]; linarith [pow_nonneg hr_pos.le N]

private lemma integral_mellinApproxSymbol_eq_mellinTotalConv {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (hE : IsNonnegProjValMeasure E)
    (u : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) (f : Lp ℂ 2 μ) :
    E.integral (mellinApproxSymbol u δ N) f =
      ((δ : ℂ) ^ (-Complex.I * (u : ℂ))) •
        ∑ k ∈ Finset.range (N + 1),
          mellinTotalKernel u N (k : ℤ) • ((semigroupOp E (δ : ℂ) ^ k) f) := by
  have hpow : ∀ k : ℕ, semigroupOp E ((k * δ : ℝ) : ℂ) = semigroupOp E (δ : ℂ) ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, pow_zero]
      exact semigroupOp_zero hE
    | succ k ih =>
      rw [pow_succ, ← ih, Nat.cast_succ, add_mul, one_mul, Complex.ofReal_add,
        semigroupOp_add E (by simpa using mul_nonneg (Nat.cast_nonneg k) hδ)
          (by simpa using hδ)]
      rfl
  dsimp [mellinApproxSymbol]
  rw [map_smul, map_sum, smul_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_apply, ← semigroupOp_def, hpow k]

private lemma tendsto_one_sub_exp_neg_div (h : ℕ → ℝ) (hh_pos : ∀ M, 0 < h M)
    (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun M ↦ (1 - Real.exp (-h M)) / h M) atTop (𝓝 1) := by
  have hlo : ∀ M, 1 / (1 + h M) ≤ (1 - Real.exp (-h M)) / h M := fun M ↦ by
    have ht := hh_pos M
    have h1p : 0 < 1 + h M := by linarith
    have hexp : 1 + h M ≤ Real.exp (h M) := by linarith [Real.add_one_le_exp (h M)]
    have hinv : Real.exp (-h M) ≤ (1 + h M)⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) h1p).mpr hexp
    rw [div_le_div_iff₀ h1p ht]
    have hmul : 1 - (1 + h M)⁻¹ ≤ 1 - Real.exp (-h M) := by linarith
    have hlhs : 1 * h M = (1 - (1 + h M)⁻¹) * (1 + h M) := by
      field_simp [h1p.ne']
      ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right hmul h1p.le
  have hhi : ∀ M, (1 - Real.exp (-h M)) / h M ≤ 1 := fun M ↦ by
    have ht := hh_pos M
    have hexp : 1 - h M ≤ Real.exp (-h M) := by linarith [Real.add_one_le_exp (-h M)]
    rw [div_le_one ht]
    linarith
  have ht_lo : Tendsto (fun M ↦ 1 / (1 + h M)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds.add hh_lim).inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
    simpa [one_div] using h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_lo tendsto_const_nhds hlo hhi

private lemma tendsto_mellinApproxSymbol (u : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun M : ℕ ↦
        mellinApproxSymbol u (1 / ((M : ℝ) + 1)) ((M + 1) ^ 2) lam) atTop
      (𝓝 (Complex.Gamma (1 - Complex.I * (u : ℂ)) * imaginaryPowerSymbol u lam)) := by
  let δM : ℕ → ℝ := fun M ↦ 1 / ((M : ℝ) + 1)
  let NM : ℕ → ℕ := fun M ↦ (M + 1) ^ 2
  have hδ_pos : ∀ M, 0 < δM M := fun M ↦ by dsimp [δM]; positivity
  have hN_ge1 : ∀ M, 1 ≤ NM M := fun M ↦ by
    dsimp [NM]
    exact Nat.one_le_pow 2 (M + 1) (Nat.succ_pos M)
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [imaginaryPowerSymbol_apply, lt_self_iff_false, ↓reduceIte, mul_zero]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun M ↦ ?_)
    exact (mellinApproxSymbol_zero u (hδ_pos M).le (hN_ge1 M)).symm
  let hM : ℕ → ℝ := fun M ↦ δM M * lam
  have hh_pos : ∀ M, 0 < hM M := fun M ↦ mul_pos (hδ_pos M) hlam_pos
  have hh_le : ∀ M, hM M ≤ lam := fun M ↦ by
    dsimp [hM, δM]
    have hδ1 : (1 : ℝ) / ((M : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc (1 / ((M : ℝ) + 1)) * lam ≤ 1 * lam := mul_le_mul_of_nonneg_right hδ1 hlam_pos.le
      _ = lam := one_mul _
  have hh_lim : Tendsto hM atTop (𝓝 0) := by
    have hδ_lim : Tendsto δM atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [hM] using hδ_lim.mul tendsto_const_nhds
  let c : ℕ → ℕ → ℂ := fun M k ↦
    (mellinRamp ((k : ℝ) / NM M) : ℂ) *
      ((((k : ℝ) + 1) * hM M : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) *
      (Real.exp (-((k : ℝ) * hM M)) : ℂ)
  let g : ℕ → ℝ → ℂ := fun M x ↦
    ∑ k ∈ Finset.range (NM M),
      (Ioc ((k : ℝ) * hM M) (((k : ℝ) + 1) * hM M)).indicator (fun _ ↦ c M k) x
  have h_integral_eq : ∀ M : ℕ,
      mellinApproxSymbol u (δM M) (NM M) lam =
        (lam : ℂ) ^ (Complex.I * (u : ℂ)) *
          (((1 - Real.exp (-(hM M))) / hM M : ℝ) : ℂ) *
          ∫ x in Ioi (0 : ℝ), g M x := fun M ↦ by
    have h_int_sum : (∫ x in Ioi (0 : ℝ), g M x) =
        ∑ k ∈ Finset.range (NM M), (hM M : ℂ) * c M k := by
      have hint_term : ∀ k ∈ Finset.range (NM M),
          Integrable (fun x ↦ (Ioc ((k : ℝ) * hM M) (((k : ℝ) + 1) * hM M)).indicator
            (fun _ ↦ c M k) x) (volume.restrict (Ioi (0 : ℝ))) := fun k _ ↦ by
        rw [integrable_indicator_iff measurableSet_Ioc]
        refine integrableOn_const (hs := ?_)
        exact (((Measure.restrict_apply measurableSet_Ioc).trans_le
          (measure_mono inter_subset_left)).trans_lt
            (measure_Ioc_lt_top (μ := volume) (a := (k : ℝ) * hM M)
              (b := ((k : ℝ) + 1) * hM M))).ne
      dsimp only [g]
      rw [MeasureTheory.integral_finsetSum _ hint_term]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : Ioc ((k : ℝ) * hM M) (((k : ℝ) + 1) * hM M) ⊆ Ioi (0 : ℝ) := by
        intro x hx
        have hk0 : 0 ≤ (k : ℝ) * hM M := mul_nonneg (Nat.cast_nonneg k) (hh_pos M).le
        exact hk0.trans_lt hx.1
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real_def,
        Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub, ← Measure.real_def,
        Real.volume_real_Ioc_of_le (by linarith [hh_pos M]),
        show ((k : ℝ) + 1) * hM M - (k : ℝ) * hM M = hM M by ring, Complex.real_smul]
    rw [h_int_sum, mellinApproxSymbol_apply_of_nonneg u (hδ_pos M).le (hN_ge1 M) hlam_pos.le,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    have hlam_pow : (lam : ℂ) ^ (Complex.I * (u : ℂ)) * (lam : ℂ) ^ (-Complex.I * (u : ℂ)) =
        1 := by
      rw [← Complex.cpow_add _ _ hlamC]
      simp
    have h1 : (hM M : ℂ) ^ (-Complex.I * (u : ℂ)) =
        (δM M : ℂ) ^ (-Complex.I * (u : ℂ)) * (lam : ℂ) ^ (-Complex.I * (u : ℂ)) := by
      dsimp [hM]
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (hδ_pos M).le hlam_pos.le]
    have h2 : ((((k : ℝ) + 1) * hM M : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) =
        (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) *
          (hM M : ℂ) ^ (-Complex.I * (u : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (hh_pos M).le]
    have h3 : (Real.exp (-δM M * lam) : ℂ) ^ k = (Real.exp (-((k : ℝ) * hM M)) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
      congr 2
      dsimp [hM]
      ring
    have h4 : (((1 - Real.exp (-(hM M))) / hM M : ℝ) : ℂ) * (hM M : ℂ) =
        1 - (Real.exp (-δM M * lam) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (hh_pos M).ne']
      dsimp [hM]
      rw [show -(δM M * lam) = -δM M * lam by ring]
      push_cast
      rfl
    dsimp only [c]
    rw [h2, h1, h3]
    calc (δM M : ℂ) ^ (-Complex.I * (u : ℂ)) * ((mellinRamp ((k : ℝ) / NM M) : ℂ) *
            (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) *
            (Real.exp (-((k : ℝ) * hM M)) : ℂ) * (1 - (Real.exp (-δM M * lam) : ℂ)))
        = ((lam : ℂ) ^ (Complex.I * (u : ℂ)) * (lam : ℂ) ^ (-Complex.I * (u : ℂ))) *
            (δM M : ℂ) ^ (-Complex.I * (u : ℂ)) * ((mellinRamp ((k : ℝ) / NM M) : ℂ) *
            (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) *
            (Real.exp (-((k : ℝ) * hM M)) : ℂ) * (1 - (Real.exp (-δM M * lam) : ℂ))) := by
          rw [hlam_pow, one_mul]
      _ = (lam : ℂ) ^ (Complex.I * (u : ℂ)) *
            (((1 - Real.exp (-(hM M))) / hM M : ℝ) : ℂ) * ((hM M : ℂ) *
              ((mellinRamp ((k : ℝ) / NM M) : ℂ) *
                ((((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) *
                  ((δM M : ℂ) ^ (-Complex.I * (u : ℂ)) * (lam : ℂ) ^ (-Complex.I * (u : ℂ)))) *
                (Real.exp (-((k : ℝ) * hM M)) : ℂ))) := by
          rw [← h4]
          ring
  have hg_meas : ∀ M : ℕ, AEStronglyMeasurable (g M) (volume.restrict (Ioi (0 : ℝ))) :=
    fun M ↦
      (Finset.measurable_sum _ fun _ _ ↦
        measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
  have hbound_int : Integrable (fun x : ℝ ↦ Real.exp lam * Real.exp (-x))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_exp_neg_Ioi 0).const_mul (Real.exp lam)
  have hg_bound : ∀ M : ℕ, ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖g M x‖ ≤ Real.exp lam * Real.exp (-x) := fun M ↦ Eventually.of_forall fun x ↦ by
    by_cases hex : ∃ k ∈ Finset.range (NM M),
        x ∈ Ioc ((k : ℝ) * hM M) (((k : ℝ) + 1) * hM M)
    · obtain ⟨k₀, hk₀_mem, hxk₀⟩ := hex
      have hsum_single : g M x = c M k₀ := by
        dsimp only [g]
        rw [Finset.sum_eq_single k₀]
        · exact indicator_of_mem hxk₀ _
        · intro k _ hkne
          have hdisj : x ∉ Ioc ((k : ℝ) * hM M) (((k : ℝ) + 1) * hM M) := fun hxk ↦ by
            rcases lt_or_gt_of_ne hkne with hlt | hgt
            · have hk1_le : ((k : ℝ) + 1) ≤ (k₀ : ℝ) := by exact_mod_cast hlt
              have hmul : ((k : ℝ) + 1) * hM M ≤ (k₀ : ℝ) * hM M :=
                mul_le_mul_of_nonneg_right hk1_le (hh_pos M).le
              linarith [hxk.2, hxk₀.1]
            · have hk1_le : ((k₀ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hgt
              have hmul : ((k₀ : ℝ) + 1) * hM M ≤ (k : ℝ) * hM M :=
                mul_le_mul_of_nonneg_right hk1_le (hh_pos M).le
              linarith [hxk₀.2, hxk.1]
          exact indicator_of_notMem hdisj _
        · intro hnot
          exact absurd hk₀_mem hnot
      rw [hsum_single]
      dsimp only [c]
      have hpos_kh : 0 < ((k₀ : ℝ) + 1) * hM M := mul_pos (by positivity) (hh_pos M)
      have hcpow_norm :
          ‖((((k₀ : ℝ) + 1) * hM M : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ))‖ = 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos_kh]
        simp
      have hramp_norm : ‖(mellinRamp ((k₀ : ℝ) / NM M) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (mellinRamp_nonneg _)]
        exact mellinRamp_le_one _
      have hexpC : ‖(Real.exp (-((k₀ : ℝ) * hM M)) : ℂ)‖ = Real.exp (-((k₀ : ℝ) * hM M)) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [norm_mul, norm_mul, hcpow_norm, mul_one, hexpC]
      have hexp_le : Real.exp (-((k₀ : ℝ) * hM M)) ≤ Real.exp lam * Real.exp (-x) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith [hxk₀.2, hh_le M]
      calc ‖(mellinRamp ((k₀ : ℝ) / NM M) : ℂ)‖ * Real.exp (-((k₀ : ℝ) * hM M))
          ≤ 1 * (Real.exp lam * Real.exp (-x)) :=
            mul_le_mul hramp_norm hexp_le (Real.exp_pos _).le zero_le_one
        _ = Real.exp lam * Real.exp (-x) := one_mul _
    · have hsum0 : g M x = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have hnot : x ∉ Ioc ((k : ℝ) * hM M) (((k : ℝ) + 1) * hM M) := fun hxk ↦
          hex ⟨k, hk, hxk⟩
        exact indicator_of_notMem hnot _
      rw [hsum0, norm_zero]
      positivity
  have hg_lim : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun M ↦ g M x) atTop
        (𝓝 ((Real.exp (-x) : ℂ) * (x : ℂ) ^ (-Complex.I * (u : ℂ)))) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    let M₀ : ℕ := Nat.ceil (2 * x / lam) + 1
    have h_ev : ∀ M ≥ M₀,
        g M x = ((((Nat.ceil (x / hM M) - 1 : ℕ) : ℝ) + 1) * hM M : ℂ) ^
            (-Complex.I * (u : ℂ)) *
          (Real.exp (-((Nat.ceil (x / hM M) - 1 : ℕ) * hM M)) : ℂ) := by
      intro M hM_ge
      let m : ℕ := Nat.ceil (x / hM M)
      have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (div_pos hx_pos (hh_pos M))
      let k₀ : ℕ := m - 1
      have hk₀_succ : (k₀ : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hm_pos
      have hk₀_mem_Ioc : x ∈ Ioc ((k₀ : ℝ) * hM M) (((k₀ : ℝ) + 1) * hM M) := by
        rw [hk₀_succ, mem_Ioc]
        refine ⟨?_, ?_⟩
        · have hk₀_lt : (k₀ : ℝ) < x / hM M := by
            have hk_lt_m : k₀ < m := Nat.sub_lt hm_pos zero_lt_one
            by_contra hle
            push Not at hle
            have hm_le : m ≤ k₀ := Nat.ceil_le.mpr hle
            omega
          exact (lt_div_iff₀ (hh_pos M)).mp hk₀_lt
        · exact (div_le_iff₀ (hh_pos M)).mp (Nat.le_ceil _)
      have h2k_le : 2 * (k₀ : ℝ) ≤ (NM M : ℝ) := by
        have hk₀_lt : (k₀ : ℝ) < x / hM M := by
          have hk_lt_m : k₀ < m := Nat.sub_lt hm_pos zero_lt_one
          by_contra hle
          push Not at hle
          exact absurd (Nat.ceil_le.mpr hle) (not_le_of_gt hk_lt_m)
        have hM_bound : 2 * x / lam < (M : ℝ) + 1 := by
          have hM_cast : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
          have hceil : 2 * x / lam ≤ (Nat.ceil (2 * x / lam) : ℝ) := Nat.le_ceil _
          dsimp [M₀] at hM_cast
          push_cast at hM_cast
          linarith
        have h1 : 2 * (k₀ : ℝ) < (2 * x / lam) * ((M : ℝ) + 1) := by
          have hx_eq : x / hM M = (x / lam) * ((M : ℝ) + 1) := by
            dsimp [hM, δM]
            field_simp [hlam_pos.ne']
          rw [hx_eq] at hk₀_lt
          linarith [show (2 * x / lam) * ((M : ℝ) + 1) = 2 * (x / lam * ((M : ℝ) + 1)) by ring]
        have h2 : (2 * x / lam) * ((M : ℝ) + 1) ≤ ((M : ℝ) + 1) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hM_bound.le (by positivity)
        have hNM_cast : (NM M : ℝ) = ((M : ℝ) + 1) ^ 2 := by
          dsimp [NM]; push_cast; rfl
        rw [hNM_cast]
        linarith
      have hk₀_lt_N : k₀ < NM M := by
        have hNM_pos : (0 : ℝ) < (NM M : ℝ) := by exact_mod_cast hN_ge1 M
        have : (k₀ : ℝ) < (NM M : ℝ) := by
          have : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
          linarith
        exact_mod_cast this
      have hk₀_mem_range : k₀ ∈ Finset.range (NM M) := Finset.mem_range.mpr hk₀_lt_N
      have hsum_single : g M x = c M k₀ := by
        dsimp only [g]
        rw [Finset.sum_eq_single k₀]
        · exact indicator_of_mem hk₀_mem_Ioc _
        · intro k _ hkne
          have hdisj : x ∉ Ioc ((k : ℝ) * hM M) (((k : ℝ) + 1) * hM M) := fun hxk ↦ by
            rcases lt_or_gt_of_ne hkne with hlt | hgt
            · have hk1_le : ((k : ℝ) + 1) ≤ (k₀ : ℝ) := by exact_mod_cast hlt
              have hmul : ((k : ℝ) + 1) * hM M ≤ (k₀ : ℝ) * hM M :=
                mul_le_mul_of_nonneg_right hk1_le (hh_pos M).le
              linarith [hxk.2, hk₀_mem_Ioc.1]
            · have hk1_le : ((k₀ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hgt
              have hmul : ((k₀ : ℝ) + 1) * hM M ≤ (k : ℝ) * hM M :=
                mul_le_mul_of_nonneg_right hk1_le (hh_pos M).le
              linarith [hk₀_mem_Ioc.2, hxk.1]
          exact indicator_of_notMem hdisj _
        · intro hnot
          exact absurd hk₀_mem_range hnot
      have hramp1 : mellinRamp ((k₀ : ℝ) / NM M) = 1 := by
        refine mellinRamp_eq_one_of_le ?_
        have hNpos : (0 : ℝ) < (NM M : ℝ) := by exact_mod_cast hN_ge1 M
        rw [div_le_div_iff₀ hNpos zero_lt_two]
        linarith
      rw [hsum_single]
      dsimp only [c, k₀, m]
      rw [hramp1, Complex.ofReal_one, one_mul]
      push_cast
      rfl
    let low : ℕ → ℝ := fun M ↦ ((Nat.ceil (x / hM M) - 1 : ℕ) : ℝ) * hM M
    let high : ℕ → ℝ := fun M ↦ (((Nat.ceil (x / hM M) - 1 : ℕ) : ℝ) + 1) * hM M
    have hlow_bounds : ∀ M, x - hM M ≤ low M ∧ low M ≤ x := fun M ↦ by
      let m : ℕ := Nat.ceil (x / hM M)
      have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (div_pos hx_pos (hh_pos M))
      have hk_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have := Nat.sub_add_cancel hm_pos
        have : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast this
        push_cast at this
        linarith
      have h_le : (m : ℝ) - 1 ≤ x / hM M := by
        by_contra hgt
        push Not at hgt
        have hm1 : x / hM M ≤ ((m - 1 : ℕ) : ℝ) := by rw [hk_cast]; linarith
        have : m ≤ m - 1 := Nat.ceil_le.mpr hm1
        omega
      dsimp [low]
      rw [hk_cast]
      refine ⟨?_, ?_⟩
      · have hx_le_mh : x ≤ (m : ℝ) * hM M := (div_le_iff₀ (hh_pos M)).mp (Nat.le_ceil _)
        linarith
      · exact (le_div_iff₀ (hh_pos M)).mp h_le
    have hhigh_bounds : ∀ M, x ≤ high M ∧ high M ≤ x + hM M := fun M ↦ by
      dsimp [high]
      rw [add_mul, one_mul]
      exact ⟨by linarith [(hlow_bounds M).1], by linarith [(hlow_bounds M).2]⟩
    have hlow_lim : Tendsto low atTop (𝓝 x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hh_lim)
        tendsto_const_nhds (fun M ↦ (hlow_bounds M).1) (fun M ↦ (hlow_bounds M).2)
    have hhigh_lim : Tendsto high atTop (𝓝 x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hh_lim)
        (fun M ↦ (hhigh_bounds M).1) (fun M ↦ (hhigh_bounds M).2)
    have hcpow_cont : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ (-Complex.I * (u : ℂ))) x :=
      Complex.continuousAt_ofReal_cpow_const x (-Complex.I * (u : ℂ)) (Or.inr hx_pos.ne')
    have hcpow_lim : Tendsto (fun M ↦ (high M : ℂ) ^ (-Complex.I * (u : ℂ))) atTop
        (𝓝 ((x : ℂ) ^ (-Complex.I * (u : ℂ)))) :=
      hcpow_cont.tendsto.comp hhigh_lim
    have hexp_lim : Tendsto (fun M ↦ (Real.exp (-low M) : ℂ)) atTop
        (𝓝 (Real.exp (-x) : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuous_exp.continuousAt.comp continuous_neg.continuousAt)).tendsto.comp hlow_lim
    refine (hexp_lim.mul hcpow_lim).congr' ?_
    filter_upwards [eventually_ge_atTop M₀] with M hM_ge
    rw [h_ev M hM_ge, mul_comm]
    dsimp [low, high]
    push_cast
    rfl
  have hint_lim : Tendsto (fun M ↦ ∫ x in Ioi (0 : ℝ), g M x) atTop
      (𝓝 (Complex.Gamma (1 - Complex.I * (u : ℂ)))) := by
    have hG := Complex.Gamma_eq_integral (s := 1 - Complex.I * (u : ℂ)) (by simp)
    rw [Complex.GammaIntegral] at hG
    have hsub : (1 - Complex.I * (u : ℂ)) - 1 = -Complex.I * (u : ℂ) := by ring
    rw [hsub] at hG
    rw [hG]
    exact tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ Real.exp lam * Real.exp (-x))
      hg_meas hbound_int hg_bound hg_lim
  have hpref_lim : Tendsto (fun M ↦ (lam : ℂ) ^ (Complex.I * (u : ℂ)) *
      (((1 - Real.exp (-(hM M))) / hM M : ℝ) : ℂ)) atTop
      (𝓝 ((lam : ℂ) ^ (Complex.I * (u : ℂ)) * 1)) :=
    tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_sub_exp_neg_div hM hh_pos hh_lim))
  have hlim := (hpref_lim.mul hint_lim).congr'
    (Eventually.of_forall fun M ↦ (h_integral_eq M).symm)
  rw [imaginaryPowerSymbol_apply, ite_eq_left hlam_pos, mul_comm (Complex.Gamma _)]
  simpa only [mul_one] using hlim

/-! ### 3. Intermediate `1 < q ≤ 2` Bound via Coifman–Weiss Transference -/

private lemma eLpNorm_spectralImaginaryPower_le_of_one_lt_le_two {α : Type v} [MeasurableSpace α]
    (μ : Measure α) (E : ProjValMeasure ℝ (Lp ℂ 2 μ))
    (hE : IsSymmetricContractionSemigroup μ E) {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (u : ℝ)
    (f : Lp ℂ 2 μ) :
    eLpNorm (spectralImaginaryPower E u f : α → ℂ) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (mellinTotalConvPolyConst q * (1 + |u|) ^ 4 *
        Real.exp ((Real.pi / 2) * |u|)) * eLpNorm (f : α → ℂ) (ENNReal.ofReal q) μ := by
  let δM : ℕ → ℝ := fun M ↦ 1 / ((M : ℝ) + 1)
  let NM : ℕ → ℕ := fun M ↦ (M + 1) ^ 2
  have hδ_pos : ∀ M, 0 < δM M := fun M ↦ by dsimp [δM]; positivity
  have hN_ge1 : ∀ M, 1 ≤ NM M := fun M ↦ Nat.one_le_pow 2 (M + 1) (Nat.succ_pos M)
  let γ : ℂ := Complex.Gamma (1 - Complex.I * (u : ℂ))
  have hγ_ne : γ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp)
  let F : ℕ → BoundedBorelFunction ℝ := fun M ↦ mellinApproxSymbol u (δM M) (NM M)
  have h_bound : ∀ᶠ M in atTop, ∀ᶠ lam in E.ae, ‖F M lam‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun M ↦ Eventually.of_forall fun lam ↦
      norm_mellinApproxSymbol_le_one u (hδ_pos M) (hN_ge1 M) lam
  have h_lim : ∀ᶠ lam in E.ae,
      Tendsto (fun M ↦ F M lam) atTop (𝓝 ((γ • imaginaryPowerSymbol u) lam)) := by
    filter_upwards [hE.nonneg.eventually_nonneg] with lam hlam
    simpa [BoundedBorelFunction.smul_apply, γ, F, δM, NM] using tendsto_mellinApproxSymbol u hlam
  have hL2_lim : Tendsto (fun M ↦ E.integral (F M) f) atTop
      (𝓝 (γ • spectralImaginaryPower E u f)) := by
    simpa only [map_smul, smul_apply, ← spectralImaginaryPower_def] using
      E.tendsto_integral_apply_filter_of_dominated_convergence h_bound h_lim f
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL2_lim).exists_seq_tendsto_ae
  have h_each : ∀ M : ℕ,
      eLpNorm (E.integral (F M) f : α → ℂ) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (mellinTotalConvConst q u) * eLpNorm (f : α → ℂ) (ENNReal.ofReal q) μ :=
    fun M ↦ by
      rw [show F M = mellinApproxSymbol u (δM M) (NM M) from rfl,
        integral_mellinApproxSymbol_eq_mellinTotalConv E hE.nonneg u (hδ_pos M).le (NM M) f,
        eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul]
      have hδ_enorm : ‖(δM M : ℂ) ^ (-Complex.I * (u : ℂ))‖ₑ = 1 := by
        rw [← ofReal_norm, Complex.norm_cpow_eq_rpow_re_of_pos (hδ_pos M)]
        simp
      rw [hδ_enorm, one_mul]
      exact eLpNorm_mellinTotalConv_contraction μ (semigroupOp E (δM M : ℂ))
        (fun g ↦ hE.eLpNorm_semigroupOp_le (hδ_pos M).le le_rfl g)
        (fun g ↦ hE.eLpNorm_semigroupOp_le (hδ_pos M).le le_top g)
        hq1 hq2
        (fun g ↦ hE.eLpNorm_semigroupOp_le (hδ_pos M).le (ENNReal.one_le_ofReal.mpr hq1.le) g)
        u (NM M) f
  have hfatou :
      eLpNorm ((γ • spectralImaginaryPower E u f : Lp ℂ 2 μ) : α → ℂ) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (mellinTotalConvConst q u) * eLpNorm (f : α → ℂ) (ENNReal.ofReal q) μ :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
      (Lp.aestronglyMeasurable _) hae).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ h_each (ns n)).frequently)
  rw [eLpNorm_congr_ae (Lp.coeFn_smul γ _), eLpNorm_const_smul] at hfatou
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ_ne
  have hγ_enorm_ne0 : ‖γ‖ₑ ≠ 0 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_pos.mpr hγ_pos).ne'
  have hγ_enorm_netop : ‖γ‖ₑ ≠ ⊤ := eNorm_ne_top
  have hmul : eLpNorm (spectralImaginaryPower E u f : α → ℂ) (ENNReal.ofReal q) μ ≤
      ‖γ‖ₑ⁻¹ * (ENNReal.ofReal (mellinTotalConvConst q u) *
        eLpNorm (f : α → ℂ) (ENNReal.ofReal q) μ) := by
    calc eLpNorm (spectralImaginaryPower E u f : α → ℂ) (ENNReal.ofReal q) μ
        = ‖γ‖ₑ⁻¹ * (‖γ‖ₑ *
            eLpNorm (spectralImaginaryPower E u f : α → ℂ) (ENNReal.ofReal q) μ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hγ_enorm_ne0 hγ_enorm_netop, one_mul]
      _ ≤ ‖γ‖ₑ⁻¹ * (ENNReal.ofReal (mellinTotalConvConst q u) *
            eLpNorm (f : α → ℂ) (ENNReal.ofReal q) μ) := by gcongr
  refine hmul.trans ?_
  rw [← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hγ_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _))]
  have hconst_le := mellinTotalConvConst_le hq1 hq2 u
  have hgam_le := norm_inv_Gamma_one_sub_I_mul_le u
  have hreal_le : ‖γ‖⁻¹ * mellinTotalConvConst q u ≤
      mellinTotalConvPolyConst q * (1 + |u|) ^ 4 * Real.exp ((Real.pi / 2) * |u|) :=
    calc ‖γ‖⁻¹ * mellinTotalConvConst q u
        ≤ Real.exp ((Real.pi / 2) * |u|) * (mellinTotalConvPolyConst q * (1 + |u|) ^ 4) :=
          mul_le_mul hgam_le hconst_le (zero_lt_one.trans_le (one_le_mellinTotalConvConst q u)).le
            (Real.exp_pos _).le
      _ = mellinTotalConvPolyConst q * (1 + |u|) ^ 4 * Real.exp ((Real.pi / 2) * |u|) := by ring
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hreal_le) (by positivity)

/-! ### 4. Riesz–Thorin Interpolation (`1 < p < 2`) and Adjoint Duality (`2 < p`) -/

private lemma one_le_mellinTotalConvPolyConst {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    1 ≤ mellinTotalConvPolyConst q := by
  have h := (one_le_mellinTotalConvConst q 0).trans (mellinTotalConvConst_le hq1 hq2 0)
  simpa using h

private lemma exists_simpleFunc_linearMap_eq_toLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ∃ U : SimpleFunc α ℂ →ₗ[ℂ] (α →ₘ[μ] ℂ),
      ∀ (s : SimpleFunc α ℂ) (hs : MemLp (s : α → ℂ) 2 μ),
        U s = (T (hs.toLp s) : α →ₘ[μ] ℂ) := by
  let S : Submodule ℂ (SimpleFunc α ℂ) :=
    { carrier := {s | MemLp (s : α → ℂ) 2 μ}
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := MemLp.zero
      smul_mem' := fun c _ hs ↦ hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (α →ₘ[μ] ℂ) :=
    { toFun := fun s ↦ (T (s.2.toLp s) : α →ₘ[μ] ℂ)
      map_add' := fun a b ↦ by
        have h : T ((a + b).2.toLp (↑(a + b) : SimpleFunc α ℂ)) =
            T (a.2.toLp a) + T (b.2.toLp b) := by
          rw [← map_add, ← MemLp.toLp_add]
          exact congrArg T (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 μ ↦ (u : α →ₘ[μ] ℂ)) h
      map_smul' := fun c a ↦ by
        have h : T ((c • a).2.toLp (↑(c • a) : SimpleFunc α ℂ)) = c • T (a.2.toLp a) := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg T (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 μ ↦ (u : α →ₘ[μ] ℂ)) h }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs ↦ LinearMap.congr_fun hU ⟨s, hs⟩⟩

private lemma one_add_abs_pow_four_le_exp (ε u : ℝ) (hε : 0 < ε) :
    (1 + |u|) ^ 4 ≤ (max 1 (8 / ε)) ^ 4 * Real.exp ((ε / 2) * |u|) := by
  let δ₀ : ℝ := ε / 8
  have hδ₀ : 0 < δ₀ := div_pos hε (by norm_num)
  let K₀ : ℝ := max 1 (8 / ε)
  have hK1 : 1 ≤ K₀ := le_max_left _ _
  have hKδ : 1 ≤ K₀ * δ₀ := by
    have h8 : 8 / ε ≤ K₀ := le_max_right _ _
    calc (1 : ℝ) = (8 / ε) * δ₀ := by dsimp [δ₀]; field_simp [hε.ne']
      _ ≤ K₀ * δ₀ := mul_le_mul_of_nonneg_right h8 hδ₀.le
  have hlin : 1 + |u| ≤ K₀ * Real.exp (δ₀ * |u|) := by
    calc 1 + |u| ≤ K₀ * 1 + (K₀ * δ₀) * |u| := by nlinarith [abs_nonneg u]
      _ = K₀ * (1 + δ₀ * |u|) := by ring
      _ ≤ K₀ * Real.exp (δ₀ * |u|) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (δ₀ * |u|)]) (by positivity)
  have hpow4 : (1 + |u|) ^ 4 ≤ (K₀ * Real.exp (δ₀ * |u|)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hlin 4
  have hexp4 : (K₀ * Real.exp (δ₀ * |u|)) ^ 4 = K₀ ^ 4 * Real.exp ((ε / 2) * |u|) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    dsimp [δ₀]
    ring
  exact hpow4.trans_eq hexp4

private lemma cowling_imaginaryPower_lp_lt_two {p ε : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hε : 0 < ε) :
    ∃ C : ℝ, 1 < C ∧
      ∀ {α : Type v} [MeasurableSpace α] (μ : Measure α)
        (E : ProjValMeasure ℝ (Lp ℂ 2 μ)),
        IsSymmetricContractionSemigroup μ E →
        ∀ (u : ℝ) (f : Lp ℂ 2 μ),
          eLpNorm (spectralImaginaryPower E u f : α → ℂ) (ENNReal.ofReal p) μ ≤
            ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u|)) *
              eLpNorm (f : α → ℂ) (ENNReal.ofReal p) μ := by
  let a : ℝ := Real.pi * (1 / p - 1 / 2)
  have ha_pos : 0 < a := by
    have : 0 < 1 / p - 1 / 2 := sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) hp2)
    exact mul_pos Real.pi_pos this
  let q_t : ℝ := 2 / (1 + a / (a + ε / 2))
  let q : ℝ := min ((1 + p) / 2) q_t
  have hqt_gt1 : 1 < q_t := by
    have hfrac : a / (a + ε / 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    dsimp [q_t]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hq1 : 1 < q := lt_min (by linarith) hqt_gt1
  have hq_lt_p : q < p := (min_le_left _ _).trans_lt (by linarith)
  have hq2 : q ≤ 2 := (hq_lt_p.trans hp2).le
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hq_le_qt : q ≤ q_t := min_le_right _ _
  have h_inv_q : a / (a + ε / 2) ≤ 2 / q - 1 := by
    have h1 : 1 + a / (a + ε / 2) = 2 / q_t := by
      dsimp [q_t]
      have hden : 1 + a / (a + ε / 2) ≠ 0 := by positivity
      field_simp [hden]
    have h2 : 2 / q_t ≤ 2 / q := div_le_div_of_nonneg_left zero_le_two hq_pos hq_le_qt
    linarith
  let θ : ℝ := (1 / q - 1 / p) / (1 / q - 1 / 2)
  have h_one_sub_q : 0 < 1 / q - 1 / 2 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (hq_lt_p.trans hp2))
  have h_q_sub_p : 0 < 1 / q - 1 / p :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) hq_lt_p)
  have h_p_sub_2 : 0 < 1 / p - 1 / 2 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) hp2)
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos h_q_sub_p h_one_sub_q, (div_lt_one h_one_sub_q).mpr (by linarith)⟩
  have h1mθ_eq : 1 - θ = (1 / p - 1 / 2) / (1 / q - 1 / 2) := by
    dsimp [θ]
    rw [one_sub_div h_one_sub_q.ne']
    congr 1
    ring
  have hrate : (1 - θ) * (Real.pi / 2) ≤ a + ε / 2 := by
    rw [h1mθ_eq]
    have hden_pos : 0 < 2 / q - 1 := by
      rw [lt_sub_iff_add_lt, zero_add]
      exact (one_lt_div hq_pos).mpr (hq_lt_p.trans hp2)
    have hlhs : (1 / p - 1 / 2) / (1 / q - 1 / 2) * (Real.pi / 2) = a / (2 / q - 1) := by
      dsimp [a]
      field_simp [h_one_sub_q.ne', hden_pos.ne', hq_pos.ne', hp_pos.ne']
    rw [hlhs, div_le_iff₀ hden_pos]
    have := mul_le_mul_of_nonneg_left h_inv_q (by positivity : 0 ≤ a + ε / 2)
    have hmul : (a + ε / 2) * (a / (a + ε / 2)) = a := mul_div_cancel₀ _ (by positivity)
    linarith
  have hp_inv_eq : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - θ) * (ENNReal.ofReal q)⁻¹ +
        ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    have h1mθ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_mem.2.le
    have hreal : 1 / p = (1 - θ) / q + θ / 2 := by
      have hmul : (1 - θ) * (1 / q - 1 / 2) = 1 / p - 1 / 2 := by
        rw [h1mθ_eq, div_mul_cancel₀ _ h_one_sub_q.ne']
      calc 1 / p = (1 / p - 1 / 2) + 1 / 2 := by ring
        _ = (1 - θ) * (1 / q - 1 / 2) + 1 / 2 := by rw [hmul]
        _ = (1 - θ) / q + θ / 2 := by ring
    rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num,
      ← ENNReal.ofReal_mul h1mθ_nn, ← ENNReal.ofReal_mul hθ_mem.1.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simpa [div_eq_mul_inv] using hreal
  let K₀ : ℝ := max 1 (8 / ε)
  let C : ℝ := max 2 (mellinTotalConvPolyConst q * K₀ ^ 4)
  have hC1 : 1 < C := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  refine ⟨C, hC1, fun {α} _ μ E hE u f ↦ ?_⟩
  have hT_bound : ∀ g : Lp ℂ 2 μ,
      eLpNorm (spectralImaginaryPower E u g : α → ℂ) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u|)) *
          eLpNorm (g : α → ℂ) (ENNReal.ofReal p) μ := fun g ↦ by
    by_cases hgp : MemLp (g : α → ℂ) (ENNReal.ofReal p) μ
    · let B : ℝ := mellinTotalConvPolyConst q * (1 + |u|) ^ 4 * Real.exp ((Real.pi / 2) * |u|)
      have hB_pos : 0 < B := by
        have := one_le_mellinTotalConvPolyConst hq1 hq2
        positivity
      let M₀ : ℝ≥0 := ⟨B, hB_pos.le⟩
      have hM₀_ne : M₀ ≠ 0 := NNReal.coe_ne_zero.mp (show (M₀ : ℝ) ≠ 0 from hB_pos.ne')
      let T := spectralImaginaryPower E u
      have hS_bound : ∀ (s : SimpleFunc α ℂ) (hs : MemLp (s : α → ℂ) 2 μ),
          eLpNorm (T (hs.toLp s) : α → ℂ) (ENNReal.ofReal p) μ ≤
            ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u|)) *
              eLpNorm (s : α → ℂ) (ENNReal.ofReal p) μ := by
        intro s hs
        obtain ⟨U, hU⟩ := exists_simpleFunc_linearMap_eq_toLp T
        have h_ep0 : ∀ s' : SimpleFunc α ℂ,
            eLpNorm (U s') (ENNReal.ofReal q) μ ≤ (M₀ : ℝ≥0∞) * eLpNorm s' (ENNReal.ofReal q) μ :=
          fun s' ↦ by
            by_cases hs' : MemLp (s' : α → ℂ) 2 μ
            · rw [hU s' hs']
              have hq_le := eLpNorm_spectralImaginaryPower_le_of_one_lt_le_two μ E hE hq1 hq2 u
                (hs'.toLp s')
              have hcoe : eLpNorm ((hs'.toLp s' : Lp ℂ 2 μ) : α → ℂ) (ENNReal.ofReal q) μ =
                  eLpNorm (s' : α → ℂ) (ENNReal.ofReal q) μ := eLpNorm_congr_ae hs'.coeFn_toLp
              rw [hcoe] at hq_le
              have hB_coe : ENNReal.ofReal B = (M₀ : ℝ≥0∞) := by
                change ENNReal.ofReal (M₀ : ℝ) = (M₀ : ℝ≥0∞)
                exact ENNReal.ofReal_coe_nnreal
              exact hq_le.trans_eq (by rw [← hB_coe])
            · have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
              rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp hq0 ENNReal.ofReal_ne_top hs',
                ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hM₀_ne)]
              exact le_top
        have h_ep1 : ∀ s' : SimpleFunc α ℂ,
            eLpNorm (U s') 2 μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm s' 2 μ := fun s' ↦ by
          by_cases hs' : MemLp (s' : α → ℂ) 2 μ
          · rw [hU s' hs', ENNReal.coe_one, one_mul]
            exact (eLpNorm_spectralImaginaryPower_two_le μ E u (hs'.toLp s')).trans_eq
              (eLpNorm_congr_ae hs'.coeFn_toLp)
          · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp two_ne_zero ENNReal.ofNat_ne_top hs',
              ENNReal.coe_one, one_mul]
            exact le_top
        have hrt := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top
          (ENNReal.one_le_ofReal.mpr hq1.le) one_le_two hθ_mem hp_inv_eq hp_inv_eq
          ENNReal.ofReal_ne_top h_ep0 h_ep1 s
        rw [hU s hs, NNReal.one_rpow, mul_one] at hrt
        have hM₀_bound : ((M₀ ^ (1 - θ) : ℝ≥0) : ℝ≥0∞) ≤
            ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u|)) := by
          rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpoly_ge1 : 1 ≤ mellinTotalConvPolyConst q * (1 + |u|) ^ 4 := by
            have hp1' := one_le_mellinTotalConvPolyConst hq1 hq2
            have hu1 : 1 ≤ (1 + |u|) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg u])
            exact one_le_mul_of_one_le_of_one_le hp1' hu1
          have hsplit_B : (M₀ : ℝ) ^ (1 - θ) =
              (mellinTotalConvPolyConst q * (1 + |u|) ^ 4) ^ (1 - θ) *
                (Real.exp ((Real.pi / 2) * |u|)) ^ (1 - θ) := by
            dsimp [M₀, B]
            exact Real.mul_rpow (by positivity) (Real.exp_pos _).le
          have hpoly_rpow : (mellinTotalConvPolyConst q * (1 + |u|) ^ 4) ^ (1 - θ) ≤
              mellinTotalConvPolyConst q * (1 + |u|) ^ 4 :=
            Real.rpow_le_self_of_one_le hpoly_ge1 (sub_le_self 1 hθ_mem.1.le)
          have hexp_rpow : (Real.exp ((Real.pi / 2) * |u|)) ^ (1 - θ) ≤
              Real.exp ((a + ε / 2) * |u|) := by
            rw [← Real.exp_mul]
            refine Real.exp_le_exp.mpr ?_
            calc ((Real.pi / 2) * |u|) * (1 - θ)
                = ((1 - θ) * (Real.pi / 2)) * |u| := by ring
              _ ≤ (a + ε / 2) * |u| := mul_le_mul_of_nonneg_right hrate (abs_nonneg u)
          have h4 := one_add_abs_pow_four_le_exp ε u hε
          have habs_p : |1 / p - 1 / 2| = 1 / p - 1 / 2 := abs_of_pos h_p_sub_2
          have hC_ge : mellinTotalConvPolyConst q * K₀ ^ 4 ≤ C := le_max_right _ _
          have hpoly_nn : 0 ≤ mellinTotalConvPolyConst q :=
            zero_le_one.trans (one_le_mellinTotalConvPolyConst hq1 hq2)
          rw [hsplit_B]
          calc (mellinTotalConvPolyConst q * (1 + |u|) ^ 4) ^ (1 - θ) *
                  (Real.exp ((Real.pi / 2) * |u|)) ^ (1 - θ)
              ≤ (mellinTotalConvPolyConst q * (1 + |u|) ^ 4) * Real.exp ((a + ε / 2) * |u|) :=
                mul_le_mul hpoly_rpow hexp_rpow (Real.rpow_nonneg (Real.exp_pos _).le _)
                  (by positivity)
            _ ≤ (mellinTotalConvPolyConst q * (K₀ ^ 4 * Real.exp ((ε / 2) * |u|))) *
                  Real.exp ((a + ε / 2) * |u|) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h4 hpoly_nn) (Real.exp_pos _).le
            _ = (mellinTotalConvPolyConst q * K₀ ^ 4) *
                  (Real.exp ((ε / 2) * |u|) * Real.exp ((a + ε / 2) * |u|)) := by ring
            _ ≤ C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u|) := by
                rw [← Real.exp_add, habs_p]
                have hexp_eq : (ε / 2) * |u| + (a + ε / 2) * |u| =
                    (Real.pi * (1 / p - 1 / 2) + ε) * |u| := by dsimp [a]; ring
                rw [hexp_eq]
                exact mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le
        exact hrt.trans (by gcongr)
      exact ContinuousLinearMap.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top T
        (ENNReal.one_le_ofReal.mpr hp1.le) ENNReal.ofReal_ne_top hS_bound g hgp
    · have htop : eLpNorm (g : α → ℂ) (ENNReal.ofReal p) μ = ⊤ := by
        by_contra hlt
        exact hgp (lt_top_iff_ne_top.mpr hlt)
      have hpos : ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u|)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (mul_pos (zero_lt_one.trans hC1) (Real.exp_pos _))).ne'
      rw [htop, ENNReal.mul_top hpos]
      exact le_top
  exact hT_bound f

/-! ### 5. Main Theorems (`1 < p < ∞`) -/

/-- **Cowling's imaginary-power theorem for symmetric contraction semigroups** (Cowling 1983,
*Ann. of Math.* (2) **117**, Corollary 1; cf. Stein 1970, Ch. IV, §6, Corollary 3): for every
$p \in (1, \infty)$ and $\varepsilon > 0$, there exists a universal constant
$C = C(p, \varepsilon) > 1$ such that for every $\sigma$-finite measure space $(\alpha, \mu)$,
every projection-valued measure `E : ProjValMeasure ℝ (Lp ℂ 2 μ)` generating a symmetric
contraction semigroup (`IsSymmetricContractionSemigroup μ E`), every $u \in \mathbb{R}$, and every
$f \in L^2(\mu)$,
$$\|A^{i u} f\|_{L^p(\mu)} \le C \exp\bigl((\pi |1/p - 1/2| + \varepsilon) |u|\bigr)
  \|f\|_{L^p(\mu)}.$$ -/
theorem cowling_imaginaryPower_lp {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 1 < C ∧
      ∀ {α : Type v} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
        (E : ProjValMeasure ℝ (Lp ℂ 2 μ)),
        IsSymmetricContractionSemigroup μ E →
        ∀ (u : ℝ) (f : Lp ℂ 2 μ),
          eLpNorm (spectralImaginaryPower E u f : α → ℂ) (ENNReal.ofReal p) μ ≤
            ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u|)) *
              eLpNorm (f : α → ℂ) (ENNReal.ofReal p) μ := by
  rcases lt_trichotomy p 2 with hp_lt | rfl | hp_gt
  · obtain ⟨C, hC1, hC⟩ := cowling_imaginaryPower_lp_lt_two.{v} hp hp_lt hε
    exact ⟨C, hC1, fun μ _ E hE u f ↦ hC μ E hE u f⟩
  · exact ⟨2, one_lt_two, fun μ _ E _ u f ↦ cowling_imaginaryPower_lp_two one_le_two hε.le μ E u f⟩
  · let p' : ℝ := p / (p - 1)
    have hp1' : 1 < p' := by
      dsimp [p']
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hp2' : p' < 2 := by
      dsimp [p']
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have habs_eq : |1 / p' - 1 / 2| = |1 / p - 1 / 2| := by
      have hsub : 1 / p' - 1 / 2 = -(1 / p - 1 / 2) := by
        dsimp [p']
        field_simp [(by linarith : p ≠ 0)]
        ring
      rw [hsub, abs_neg]
    obtain ⟨C, hC1, hC⟩ := cowling_imaginaryPower_lp_lt_two.{v} hp1' hp2' hε
    refine ⟨C, hC1, fun {α} _ μ _ E hE u f ↦ ?_⟩
    have hp_conj : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') := by
      refine ENNReal.HolderConjugate.of_toReal ?_
      rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      exact Real.HolderConjugate.conjExponent hp
    have hadj : ∀ g : Lp ℂ 2 μ,
        eLpNorm ((spectralImaginaryPower E u).adjoint g : α → ℂ) (ENNReal.ofReal p') μ ≤
          ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u|)) *
            eLpNorm (g : α → ℂ) (ENNReal.ofReal p') μ := fun g ↦ by
      rw [spectralImaginaryPower_adjoint E u]
      simpa only [habs_eq, abs_neg] using hC μ E hE (-u) g
    exact ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le (spectralImaginaryPower E u)
      (p := ENNReal.ofReal p) (p' := ENNReal.ofReal p') (q := ENNReal.ofReal p)
      (q' := ENNReal.ofReal p') ENNReal.ofReal_ne_top hadj f

/-- Specialization of `MeasureTheory.cowling_imaginaryPower_lp` at $\varepsilon = 1$, yielding a
universal constant $C(p) > 1$ with exponential growth $\exp((\pi |1/p - 1/2| + 1) |u|)$. -/
theorem cowling_imaginaryPower_lp_one {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 1 < C ∧
      ∀ {α : Type v} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
        (E : ProjValMeasure ℝ (Lp ℂ 2 μ)),
        IsSymmetricContractionSemigroup μ E →
        ∀ (u : ℝ) (f : Lp ℂ 2 μ),
          eLpNorm (spectralImaginaryPower E u f : α → ℂ) (ENNReal.ofReal p) μ ≤
            ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + 1) * |u|)) *
              eLpNorm (f : α → ℂ) (ENNReal.ofReal p) μ :=
  cowling_imaginaryPower_lp hp zero_lt_one

/-- Specialization of `MeasureTheory.cowling_imaginaryPower_lp` to a single symmetric contraction
semigroup on a $\sigma$-finite measure space. -/
theorem cowling_imaginaryPower_lp_of_semigroup {α : Type v} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (E : ProjValMeasure ℝ (Lp ℂ 2 μ))
    (hE : IsSymmetricContractionSemigroup μ E) {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 1 < C ∧
      ∀ (u : ℝ) (f : Lp ℂ 2 μ),
        eLpNorm (spectralImaginaryPower E u f : α → ℂ) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u|)) *
            eLpNorm (f : α → ℂ) (ENNReal.ofReal p) μ := by
  obtain ⟨C, hC1, hC⟩ := cowling_imaginaryPower_lp.{v} hp hε
  exact ⟨C, hC1, hC μ E hE⟩

end MeasureTheory
