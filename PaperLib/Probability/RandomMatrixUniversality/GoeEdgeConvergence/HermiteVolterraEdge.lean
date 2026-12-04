/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.StepFredholmDet

import all PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Soft-Edge Asymptotics of Hermite Volterra Integrals, GOE Coefficients, and Truncated Kernels

This module establishes the soft-edge scaling asymptotics and uniform tail bounds for the building
blocks of the finite-`N` GOE scalar Fredholm determinant at the GUE/GOE soft edge
`x_N(u) = √(2 N) + u / (√2 N^{1/6})`:

1. Wallis/Stirling asymptotics for the even Hermite total integrals `hermitePsiTotal (2 * m)` and
   the edge-rescaled rank-one GOE coefficient `hermiteGOECoeffEdge (2 * (m + 1)) → 1 / 2`.
2. Exact 1-step ladder identity, uniform exponential right-tail bound, and pointwise Airy limit for
   the shifted Hermite mode `rescaledHermiteFunc N (N - 2)`.
3. Affine change-of-variables identities, uniform half-line bounds, and dominated convergence of
   the edge-rescaled Volterra transforms `rescaledHermiteVolterra (2 * (m + 1)) k` to the Airy tail
   integral `airyTailIntegral v = ∫_v^∞ Ai(w) dw` (for `k = 2m + 1`) and `airyTailIntegral v - 1`
   (for `k = 2m`).
4. Continuity, pointwise convergence to `airyEdgeKernel`, and uniform row-exponential bounds for
   the edge-rescaled truncated Hermite kernel `rescaledHermiteSubKernel N` and `airyEdgeKernel`.

## Main declarations

* `ProbabilityTheory.airyTailIntegral`, `ProbabilityTheory.rescaledHermiteVolterra`,
  `ProbabilityTheory.hermiteGOECoeffEdge`, `ProbabilityTheory.rescaledHermiteSubKernel`:
  edge-rescaled Volterra transforms, rank-one GOE coefficient, truncated Hermite kernel, and the
  limiting Airy tail integral.
* `ProbabilityTheory.hermitePsiTotal_zero_sq`, `ProbabilityTheory.hermitePsiTotal_even_sq`,
  `ProbabilityTheory.tendsto_hermitePsiTotal_even`, `ProbabilityTheory.tendsto_hermiteGOECoeffEdge`,
  `ProbabilityTheory.exists_bound_hermiteGOECoeffEdge`: Wallis/Stirling asymptotics and uniform
  bounds for `hermitePsiTotal (2 * m)` and `hermiteGOECoeffEdge (2 * (m + 1))`.
* `ProbabilityTheory.rescaledHermiteFunc_sub_two_eq`,
  `ProbabilityTheory.exists_exp_bound_rescaledHermiteFunc_sub_two`,
  `ProbabilityTheory.tendsto_rescaledHermiteFunc_sub_two`: 1-step ladder identity, exponential tail
  bound, and pointwise Airy convergence for `rescaledHermiteFunc N (N - 2)`.
* `ProbabilityTheory.rescaledHermiteVolterra_eq_integral`,
  `ProbabilityTheory.rescaledHermiteVolterra_even_pred`,
  `ProbabilityTheory.rescaledHermiteVolterra_even_sub_two`,
  `ProbabilityTheory.abs_airyEdgeFunc_le_exp`, `ProbabilityTheory.integrableOn_airyEdgeFunc_Ioi`,
  `ProbabilityTheory.continuous_airyTailIntegral`,
  `ProbabilityTheory.exists_bound_airyTailIntegral`,
  `ProbabilityTheory.tendsto_rescaledHermiteVolterra_pred`,
  `ProbabilityTheory.tendsto_rescaledHermiteVolterra_sub_two`,
  `ProbabilityTheory.exists_bound_rescaledHermiteVolterra`: Airy tail regularity and uniform
  Volterra bounds and limits.
* `ProbabilityTheory.rescaledHermiteSubKernel_eq`,
  `ProbabilityTheory.continuous_rescaledHermiteSubKernel`,
  `ProbabilityTheory.continuous_rescaledHermiteVolterra`,
  `ProbabilityTheory.tendsto_rescaledHermiteSubKernel`,
  `ProbabilityTheory.exists_row_exp_bound_rescaledHermiteSubKernel`,
  `ProbabilityTheory.exists_row_exp_bound_airyEdgeKernel`: truncated kernel convergence and uniform
  row-exponential bounds.

## Source correspondence

Under standard Lean axioms, soft-edge Hermite Volterra and truncated kernel asymptotics for GOE
soft-edge convergence.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology

namespace ProbabilityTheory

/-! ### Core edge-rescaled definitions -/

/-- Tail integral `∫_v^∞ Ai(w) dw` of the Airy function `airyEdgeFunc`. -/
def airyTailIntegral (v : ℝ) : ℝ :=
  ∫ w in Set.Ioi v, airyEdgeFunc w

/-- Definitional expansion of `ProbabilityTheory.airyTailIntegral`. -/
theorem airyTailIntegral_def (v : ℝ) :
    airyTailIntegral v = ∫ w in Set.Ioi v, airyEdgeFunc w := by
  rfl

/-- Edge-rescaled Hermite Volterra transform `2^{1/4} N^{1/4} (E ψ_k)(x_N(v))`. -/
def rescaledHermiteVolterra (N k : ℕ) (v : ℝ) : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
    hermitePsiVolterra k (gueEdgeScale N v)

/-- Definitional expansion of `ProbabilityTheory.rescaledHermiteVolterra`. -/
theorem rescaledHermiteVolterra_def (N k : ℕ) (v : ℝ) :
    rescaledHermiteVolterra N k v =
      (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
        hermitePsiVolterra k (gueEdgeScale N v) := by
  rfl

@[simp, grind =]
theorem rescaledHermiteVolterra_zero (k : ℕ) (v : ℝ) :
    rescaledHermiteVolterra 0 k v = 0 := by
  rw [rescaledHermiteVolterra_def]
  simp

/-- Edge-rescaled GOE rank-one scalar coefficient `c_N / (2^{1/4} N^{1/4})`. -/
def hermiteGOECoeffEdge (N : ℕ) : ℝ :=
  hermiteGOECoeff N * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4))⁻¹

/-- Definitional expansion of `ProbabilityTheory.hermiteGOECoeffEdge`. -/
theorem hermiteGOECoeffEdge_def (N : ℕ) :
    hermiteGOECoeffEdge N =
      hermiteGOECoeff N * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
  rfl

@[simp, grind =]
theorem hermiteGOECoeffEdge_zero : hermiteGOECoeffEdge 0 = 0 := by
  rw [hermiteGOECoeffEdge_def, hermiteGOECoeff_zero, zero_mul]

@[simp, grind =]
theorem hermiteGOECoeffEdge_one : hermiteGOECoeffEdge 1 = 0 := by
  rw [hermiteGOECoeffEdge_def, hermiteGOECoeff_one, zero_mul]

/-- Edge-rescaled truncated Hermite kernel
`(√2 N^{1/6})⁻¹ K_{N - 1}(x_N(u), x_N(v))`. -/
def rescaledHermiteSubKernel (N : ℕ) (u v : ℝ) : ℝ :=
  (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
    hermiteSubKernel N (gueEdgeScale N u) (gueEdgeScale N v)

/-- Definitional expansion of `ProbabilityTheory.rescaledHermiteSubKernel`. -/
theorem rescaledHermiteSubKernel_def (N : ℕ) (u v : ℝ) :
    rescaledHermiteSubKernel N u v =
      (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
        hermiteSubKernel N (gueEdgeScale N u) (gueEdgeScale N v) := by
  rfl

@[simp, grind =]
theorem rescaledHermiteSubKernel_zero (u v : ℝ) : rescaledHermiteSubKernel 0 u v = 0 := by
  rw [rescaledHermiteSubKernel_def]
  simp

@[simp, grind =]
theorem rescaledHermiteSubKernel_one (u v : ℝ) : rescaledHermiteSubKernel 1 u v = 0 := by
  rw [rescaledHermiteSubKernel_def, hermiteSubKernel_eq_sum_range le_rfl]
  simp

/-- Symmetry of the edge-rescaled truncated Hermite kernel. -/
theorem rescaledHermiteSubKernel_symm (N : ℕ) (u v : ℝ) :
    rescaledHermiteSubKernel N u v = rescaledHermiteSubKernel N v u := by
  rw [rescaledHermiteSubKernel_def, rescaledHermiteSubKernel_def, hermiteSubKernel_def,
    hermiteSubKernel_def, hermiteKernel_symm, mul_comm (TauCeti.hermiteFunction (N - 1) _)]

/-! ### Private bridge helpers for `HermiteEdgeLimit` and elementary bounds -/

private lemma gueEdgeScale_eq (N : ℕ) (u : ℝ) :
    gueEdgeScale N u = Real.sqrt (2 * (N : ℝ)) + u / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) :=
  rfl

private lemma rescaledHermiteFunc_eq (N n : ℕ) (u : ℝ) :
    rescaledHermiteFunc N n u =
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
        TauCeti.hermiteFunction n (gueEdgeScale N u) :=
  rfl

private lemma rescaledHermiteKernel_eq (N : ℕ) (u v : ℝ) :
    rescaledHermiteKernel N u v =
      (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) *
        hermiteKernel N (gueEdgeScale N u) (gueEdgeScale N v) :=
  rfl

private lemma continuous_gueEdgeScale (N : ℕ) : Continuous (gueEdgeScale N) := by
  change Continuous (fun u : ℝ ↦
    Real.sqrt (2 * (N : ℝ)) + u / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)))
  fun_prop

private lemma continuous_rescaledHermiteFunc (N n : ℕ) :
    Continuous (rescaledHermiteFunc N n) := by
  change Continuous (fun u : ℝ ↦
    (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
      TauCeti.hermiteFunction n (gueEdgeScale N u))
  exact continuous_const.mul
    ((TauCeti.continuous_hermiteFunction n).comp (continuous_gueEdgeScale N))

private lemma exists_bound_of_tendsto {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    ∃ C > 0, ∀ m : ℕ, |f m| ≤ C := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  refine ⟨(|L| + 1) + ∑ k ∈ Finset.range M, |f k|, by positivity, fun m ↦ ?_⟩
  by_cases hm : m < M
  · have hle : |f m| ≤ ∑ k ∈ Finset.range M, |f k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (f k)) (Finset.mem_range.mpr hm)
    linarith [abs_nonneg L]
  · have hdist := hM m (Nat.le_of_not_lt hm)
    rw [Real.dist_eq] at hdist
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range M, |f k| :=
      Finset.sum_nonneg fun k _ ↦ abs_nonneg (f k)
    linarith [(abs_sub_abs_le_abs_sub (f m) L).trans hdist.le]

/-! ### Wallis / Stirling asymptotics for `hermitePsiTotal` and `hermiteGOECoeffEdge` -/

/-- Exact square of the zeroth Hermite total integral: `I_0^2 = 2 √π`. -/
theorem hermitePsiTotal_zero_sq : (hermitePsiTotal 0) ^ 2 = 2 * Real.sqrt Real.pi := by
  rw [hermitePsiTotal_def]
  have hfun : TauCeti.hermiteFunction 0 =
      fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) / Real.sqrt (Real.sqrt Real.pi) := by
    funext x
    rw [TauCeti.hermiteFunction_zero]
    congr 2
    ring
  rw [hfun, MeasureTheory.integral_div, integral_gaussian, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  field_simp [hsp.ne']
  nlinarith [Real.mul_self_sqrt hpi.le]

private lemma choose_two_mul_succ (m : ℕ) :
    (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have h1 : Nat.choose (2 * (m + 1)) (m + 1) * (m + 1).factorial * (m + 1).factorial =
      (2 * (m + 1)).factorial := by
    simpa [show 2 * (m + 1) - (m + 1) = m + 1 by omega] using
      Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
  have h2 : Nat.choose (2 * m) m * m.factorial * m.factorial = (2 * m).factorial := by
    simpa [show 2 * m - m = m by omega] using
      Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have hfac : (2 * (m + 1)).factorial = 2 * (m + 1) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hmul_pos : 0 < (m + 1) * m.factorial * m.factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_right hmul_pos ?_
  calc (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) * ((m + 1) * m.factorial * m.factorial)
      = Nat.choose (2 * (m + 1)) (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by
          ring
    _ = (2 * (m + 1)).factorial := by
          simpa only [Nat.factorial_succ] using h1
    _ = 2 * (m + 1) * (2 * m + 1) * (Nat.choose (2 * m) m * m.factorial * m.factorial) := by
          rw [hfac, h2]
    _ = 2 * (2 * m + 1) * Nat.choose (2 * m) m * ((m + 1) * m.factorial * m.factorial) := by
          ring

/-- Exact Wallis-product identity for the squares of even Hermite total integrals:
`I_{2m}^2 = (C(2m, m) / 4^m) * 2 √π`. -/
theorem hermitePsiTotal_even_sq (m : ℕ) :
    (hermitePsiTotal (2 * m)) ^ 2 =
      ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) * (2 * Real.sqrt Real.pi) := by
  induction m with
  | zero =>
      simp [hermitePsiTotal_zero_sq]
  | succ m ih =>
      have hrec := sqrt_succ_mul_hermitePsiTotal (2 * m + 1)
      have hidx1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      have hidx2 : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hidx1, hidx2] at hrec
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hrec
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
      have hstep : (hermitePsiTotal (2 * (m + 1))) ^ 2 =
          ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) * (hermitePsiTotal (2 * m)) ^ 2 := by
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        push_cast at hsq
        field_simp [hpos.ne']
        linarith
      have hchoose : ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) =
          ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) *
            ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) := by
        have hnat : (((m + 1) * Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) =
            ((2 * (2 * m + 1) * Nat.choose (2 * m) m : ℕ) : ℝ) :=
          congrArg (fun n : ℕ ↦ (n : ℝ)) (choose_two_mul_succ m)
        push_cast at hnat
        rw [pow_succ]
        have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h4, hm1]
        linarith
      rw [hstep, ih, hchoose]; ring

private lemma sqrt_mul_centralBinom_div_four_pow {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (m : ℝ) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) =
      Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := by positivity
  have hst_m_pos : 0 < Stirling.stirlingSeq m :=
    (Real.sqrt_pos.mpr Real.pi_pos).trans_le (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  have hfac (n : ℕ) (hn : 1 ≤ n) :
      (n.factorial : ℝ) =
        Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    rw [Stirling.stirlingSeq]
    have hden : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    field_simp [hden]
  have hchoose_nat : Nat.choose (2 * m) m * m.factorial * m.factorial = (2 * m).factorial := by
    simpa [show 2 * m - m = m by omega] using
      Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have hchoose_real : (Nat.choose (2 * m) m : ℝ) =
      ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2) := by
    have hc : ((Nat.choose (2 * m) m * m.factorial * m.factorial : ℕ) : ℝ) =
        ((2 * m).factorial : ℝ) := congrArg (fun n : ℕ ↦ (n : ℝ)) hchoose_nat
    push_cast at hc
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hmf]
    linarith
  rw [hchoose_real, hfac (2 * m) (by omega), hfac m hm]
  have hpow2m : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
      (4 : ℝ) ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_pow,
      show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by rw [pow_mul]; norm_num,
      mul_comm 2 m, pow_mul]
  have hsqrt4m : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, show (2 : ℝ) * (2 * (m : ℝ)) = 4 * (m : ℝ) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrt2m_sq : (Real.sqrt (2 * (m : ℝ))) ^ 2 = 2 * (m : ℝ) := Real.sq_sqrt (by positivity)
  rw [hpow2m, hsqrt4m, mul_pow, mul_pow, hsqrt2m_sq]
  have hpow_ne : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hst_m_pos.ne', hpow_ne, h4_ne, hm_pos.ne']
  rw [Real.sq_sqrt hm_pos.le]
  ring

private lemma tendsto_sqrt_mul_centralBinom_div_four_pow :
    Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m))
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hnum : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (2 * m)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp h2m
  have hden : Tendsto (fun m : ℕ ↦ (Stirling.stirlingSeq m) ^ 2) atTop (𝓝 Real.pi) := by
    simpa [Real.sq_sqrt Real.pi_pos.le] using Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
  have hdiv : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2)
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
    have h := hnum.div hden Real.pi_pos.ne'
    have hlim : Real.sqrt Real.pi / Real.pi = 1 / Real.sqrt Real.pi := by
      field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
    rwa [hlim] at h
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact (sqrt_mul_centralBinom_div_four_pow hm).symm

/-- Asymptotic limit of the edge-rescaled even Hermite total integrals:
`(2 (m + 1))^{1/4} I_{2m} → 2^{3/4}` as `m → ∞`. -/
theorem tendsto_hermitePsiTotal_even :
    Tendsto (fun m : ℕ ↦ ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * m))
      atTop (𝓝 ((2 : ℝ) ^ ((3 : ℝ) / 4))) := by
  have hratio : Tendsto (fun m : ℕ ↦ Real.sqrt ((m + 1 : ℕ) : ℝ) / Real.sqrt (m : ℝ))
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 + 1 / (m : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hsq : Tendsto (fun m : ℕ ↦ Real.sqrt (1 + 1 / (m : ℝ))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp hinv
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [← Real.sqrt_div (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]
    congr 1
    push_cast
    field_simp [hm_pos.ne']
  have hsq_lim : Tendsto (fun m : ℕ ↦
      (((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * m)) ^ 2)
      atTop (𝓝 (2 * Real.sqrt 2)) := by
    have hcomb := ((hratio.const_mul (Real.sqrt 2)).mul
      tendsto_sqrt_mul_centralBinom_div_four_pow).mul_const (2 * Real.sqrt Real.pi)
    have hlim : Real.sqrt 2 * 1 * (1 / Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) =
        2 * Real.sqrt 2 := by
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hsp]
    rw [hlim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hsm_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hpow_sq : (((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 =
        Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ)),
        show ((1 : ℝ) / 4) * (2 : ℕ) = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [mul_pow, hpow_sq, hermitePsiTotal_even_sq]
    field_simp [hsm_ne]
  have hsqrt_lim := (Real.continuous_sqrt.tendsto (2 * Real.sqrt 2)).comp hsq_lim
  have h2eq : Real.sqrt (2 * Real.sqrt 2) = (2 : ℝ) ^ ((3 : ℝ) / 4) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      show (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) by
        conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add h2pos]; norm_num,
      ← Real.rpow_mul h2pos.le]
    norm_num
  rw [h2eq] at hsqrt_lim
  refine hsqrt_lim.congr fun m ↦ ?_
  dsimp only [Function.comp_def]
  exact Real.sqrt_sq (mul_nonneg (by positivity) (hermitePsiTotal_even_pos m).le)

/-- Asymptotic limit of the edge-rescaled GOE rank-one scalar coefficient:
`hermiteGOECoeffEdge (2 * (m + 1)) → 1 / 2` as `m → ∞`. -/
theorem tendsto_hermiteGOECoeffEdge :
    Tendsto (fun m : ℕ ↦ hermiteGOECoeffEdge (2 * (m + 1))) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hratio_inner : Tendsto (fun m : ℕ ↦
      ((2 * m + 1 : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 - 1 / ((2 * (m + 1) : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h2m : Tendsto (fun m : ℕ ↦ ((2 * (m + 1) : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop h2m)
    refine hinv.congr fun m ↦ ?_
    have hne : ((2 * (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring
  have hsqrt_ratio : Tendsto (fun m : ℕ ↦
      Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hratio_inner
  have hprod := (((hsqrt_ratio.const_mul (1 / 2 : ℝ)).mul_const ((2 : ℝ) ^ ((3 : ℝ) / 4))⁻¹).mul
    tendsto_hermitePsiTotal_even)
  have hlim : 1 / 2 * 1 * ((2 : ℝ) ^ ((3 : ℝ) / 4))⁻¹ * (2 : ℝ) ^ ((3 : ℝ) / 4) = 1 / 2 := by
    have h2ne : (2 : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := by positivity
    field_simp [h2ne]
  rw [hlim] at hprod
  refine hprod.congr fun m ↦ ?_
  rw [hermiteGOECoeffEdge_def, hermiteGOECoeff_def]
  have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hsub2 : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [hsub1, hsub2]
  set N : ℝ := ((2 * (m + 1) : ℕ) : ℝ)
  have hN_pos : 0 < N := by positivity
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2split : (2 : ℝ) ^ ((3 : ℝ) / 4) = Real.sqrt 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h2pos]; norm_num
  have hNsplit : N ^ ((1 : ℝ) / 4) / Real.sqrt N = (N ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hN_pos, ← Real.rpow_neg hN_pos.le]; norm_num
  rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ)),
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ)), h2split]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have h2q : (2 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
  have hNq : N ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
  have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  calc 1 / 2 * (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt N) *
        (Real.sqrt 2 * (2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ *
        (N ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * m))
      = 1 / 2 * (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt 2) * hermitePsiTotal (2 * m) *
        ((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ * (N ^ ((1 : ℝ) / 4) / Real.sqrt N) := by
          field_simp [hs2, h2q, hsN]
    _ = 1 / 2 * (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt 2) * hermitePsiTotal (2 * m) *
        ((2 : ℝ) ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4))⁻¹ := by
          rw [hNsplit, mul_inv]; ring

/-- Uniform bound on `|hermiteGOECoeffEdge (2 * (m + 1))|` across all `m : ℕ`. -/
theorem exists_bound_hermiteGOECoeffEdge :
    ∃ C > 0, ∀ m : ℕ, |hermiteGOECoeffEdge (2 * (m + 1))| ≤ C :=
  exists_bound_of_tendsto tendsto_hermiteGOECoeffEdge

/-! ### 1-step ladder bound and limit for `rescaledHermiteFunc N (N - 2)` -/

/-- Exact 1-step ladder expression of `rescaledHermiteFunc N (N - 2) u` in terms of
`rescaledHermiteFunc N (N - 1) u` and `rescaledHermiteFunc N N u` for `2 ≤ N`. -/
theorem rescaledHermiteFunc_sub_two_eq {N : ℕ} (hN : 2 ≤ N) (u : ℝ) :
    rescaledHermiteFunc N (N - 2) u =
      Real.sqrt ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) *
          (2 * rescaledHermiteFunc N (N - 1) u - rescaledHermiteFunc N N u) +
        (u / ((N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt ((N - 1 : ℕ) : ℝ))) *
          rescaledHermiteFunc N (N - 1) u := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    have : 1 ≤ N - 1 := by omega
    positivity
  have hladder := TauCeti.mul_hermiteFunction (N - 1) (gueEdgeScale N u)
  have hidx1 : (N - 1) + 1 = N := by omega
  have hidx2 : (N - 1) - 1 = N - 2 := by omega
  have hcast1 : (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by
    exact_mod_cast hidx1
  rw [hidx1, hidx2, hcast1] at hladder
  set s : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12)
  set ψ₀ := TauCeti.hermiteFunction N (gueEdgeScale N u)
  set ψ₁ := TauCeti.hermiteFunction (N - 1) (gueEdgeScale N u)
  set ψ₂ := TauCeti.hermiteFunction (N - 2) (gueEdgeScale N u)
  have hpsi : Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * ψ₂ =
      gueEdgeScale N u * ψ₁ - Real.sqrt ((N : ℝ) / 2) * ψ₀ := by
    linarith
  rw [rescaledHermiteFunc_eq, rescaledHermiteFunc_eq, rescaledHermiteFunc_eq]
  change s * ψ₂ =
    Real.sqrt ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) * (2 * (s * ψ₁) - s * ψ₀) +
      (u / ((N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt ((N - 1 : ℕ) : ℝ))) * (s * ψ₁)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsN1 : Real.sqrt ((N - 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN1_pos).ne'
  have hN6 : (N : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := by positivity
  have hdiv_lhs : Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) =
      Real.sqrt ((N - 1 : ℕ) : ℝ) / Real.sqrt 2 := Real.sqrt_div hN1_pos.le 2
  have hdiv_N : Real.sqrt ((N : ℝ) / 2) = Real.sqrt (N : ℝ) / Real.sqrt 2 :=
    Real.sqrt_div hN_pos.le 2
  have hdiv_rat : Real.sqrt ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) =
      Real.sqrt (N : ℝ) / Real.sqrt ((N - 1 : ℕ) : ℝ) := Real.sqrt_div hN_pos.le _
  have h2N : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * Real.sqrt (N : ℝ) :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (N : ℝ)
  have hpsi_solve : ψ₂ =
      (Real.sqrt (N : ℝ) / Real.sqrt ((N - 1 : ℕ) : ℝ)) * (2 * ψ₁ - ψ₀) +
        (u / ((N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt ((N - 1 : ℕ) : ℝ))) * ψ₁ := by
    have hge : gueEdgeScale N u =
        Real.sqrt 2 * Real.sqrt (N : ℝ) + u / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) := by
      rw [gueEdgeScale_eq, h2N]
    rw [hge, hdiv_lhs, hdiv_N] at hpsi
    have hmul := congrArg (fun t : ℝ ↦ Real.sqrt 2 * t) hpsi
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hmul2 : Real.sqrt ((N - 1 : ℕ) : ℝ) * ψ₂ =
        (2 * Real.sqrt (N : ℝ) + u / (N : ℝ) ^ ((1 : ℝ) / 6)) * ψ₁ -
          Real.sqrt (N : ℝ) * ψ₀ := by
      have h1 : Real.sqrt 2 * (Real.sqrt ((N - 1 : ℕ) : ℝ) / Real.sqrt 2 * ψ₂) =
          Real.sqrt ((N - 1 : ℕ) : ℝ) * ψ₂ := by
        field_simp [hs2]
      have h2 : Real.sqrt 2 *
          ((Real.sqrt 2 * Real.sqrt (N : ℝ) + u / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) * ψ₁ -
            Real.sqrt (N : ℝ) / Real.sqrt 2 * ψ₀) =
          (2 * Real.sqrt (N : ℝ) + u / (N : ℝ) ^ ((1 : ℝ) / 6)) * ψ₁ -
            Real.sqrt (N : ℝ) * ψ₀ := by
        field_simp [hs2, hN6]
        linear_combination (ψ₁ * Real.sqrt (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6)) * hsq2
      linarith
    field_simp [hsN1, hN6] at hmul2 ⊢
    linarith
  rw [hpsi_solve, hdiv_rat]; ring

/-- Uniform exponential right-tail bound for the shifted mode `rescaledHermiteFunc N (N - 2) u`
for all `N ≥ N₀` (with `2 ≤ N₀`) and `u ≥ a`. -/
theorem exists_exp_bound_rescaledHermiteFunc_sub_two (a : ℝ) :
    ∃ C > 0, ∃ c > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ u ≥ a,
      |rescaledHermiteFunc N (N - 2) u| ≤ C * Real.exp (-c * u) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, N₁, hbd⟩ := exists_exp_bound_rescaledHermiteFunc a
  set K : ℝ := (6 + 2 / c₁) + (6 + |a|) * Real.exp (-(c₁ / 2) * a)
  have hK_pos : 0 < K := by positivity
  refine ⟨C₁ * K, by positivity, c₁ / 2, by positivity, max N₁ 2, le_max_right N₁ 2,
    fun N hN u hu ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left N₁ 2).trans hN
  have hN2 : 2 ≤ N := (le_max_right N₁ 2).trans hN
  have hN1_ge : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    have : 1 ≤ N - 1 := by omega
    exact_mod_cast this
  have hrat_le : Real.sqrt ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ≤ 2 := by
    have hdiv : (N : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      have hnat : N ≤ 4 * (N - 1) := by omega
      exact_mod_cast hnat
    exact (Real.sqrt_le_sqrt hdiv).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hden_ge : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt ((N - 1 : ℕ) : ℝ) :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
      (by simpa using Real.sqrt_le_sqrt hN1_ge)
  have hpsi1 := hbd N hN1 (N - 1) (Or.inr rfl) u hu
  have hpsi0 := hbd N hN1 N (Or.inl rfl) u hu
  have hstep1 : |rescaledHermiteFunc N (N - 2) u| ≤ (6 + |u|) * C₁ * Real.exp (-c₁ * u) := by
    rw [rescaledHermiteFunc_sub_two_eq hN2 u]
    have ht1 : |Real.sqrt ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) *
        (2 * rescaledHermiteFunc N (N - 1) u - rescaledHermiteFunc N N u)| ≤
        6 * C₁ * Real.exp (-c₁ * u) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hdiff : |2 * rescaledHermiteFunc N (N - 1) u - rescaledHermiteFunc N N u| ≤
          3 * C₁ * Real.exp (-c₁ * u) := by
        calc |2 * rescaledHermiteFunc N (N - 1) u - rescaledHermiteFunc N N u|
            ≤ |2 * rescaledHermiteFunc N (N - 1) u| + |rescaledHermiteFunc N N u| :=
              abs_sub _ _
          _ = 2 * |rescaledHermiteFunc N (N - 1) u| + |rescaledHermiteFunc N N u| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * (C₁ * Real.exp (-c₁ * u)) + C₁ * Real.exp (-c₁ * u) := by linarith
          _ = 3 * C₁ * Real.exp (-c₁ * u) := by ring
      calc Real.sqrt ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) *
            |2 * rescaledHermiteFunc N (N - 1) u - rescaledHermiteFunc N N u|
          ≤ 2 * (3 * C₁ * Real.exp (-c₁ * u)) :=
            mul_le_mul hrat_le hdiff (abs_nonneg _) (by norm_num)
        _ = 6 * C₁ * Real.exp (-c₁ * u) := by ring
    have ht2 : |(u / ((N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt ((N - 1 : ℕ) : ℝ))) *
        rescaledHermiteFunc N (N - 1) u| ≤ |u| * C₁ * Real.exp (-c₁ * u) := by
      rw [abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden_ge)]
      have hudiv : |u| / ((N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt ((N - 1 : ℕ) : ℝ)) ≤ |u| :=
        div_le_self (abs_nonneg u) hden_ge
      calc |u| / ((N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt ((N - 1 : ℕ) : ℝ)) *
            |rescaledHermiteFunc N (N - 1) u|
          ≤ |u| * (C₁ * Real.exp (-c₁ * u)) :=
            mul_le_mul hudiv hpsi1 (abs_nonneg _) (abs_nonneg u)
        _ = |u| * C₁ * Real.exp (-c₁ * u) := by ring
    linarith [abs_add_le
      (Real.sqrt ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) *
        (2 * rescaledHermiteFunc N (N - 1) u - rescaledHermiteFunc N N u))
      ((u / ((N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt ((N - 1 : ℕ) : ℝ))) *
        rescaledHermiteFunc N (N - 1) u)]
  have hpoly : (6 + |u|) * Real.exp (-(c₁ / 2) * u) ≤ K := by
    rcases le_total 0 u with hu0 | hu0
    · have hexp1 : Real.exp (-(c₁ / 2) * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have huexp : |u| * Real.exp (-(c₁ / 2) * u) ≤ 2 / c₁ := by
        rw [abs_of_nonneg hu0]
        have hlin : (c₁ / 2) * u ≤ Real.exp ((c₁ / 2) * u) := by
          linarith [Real.add_one_le_exp ((c₁ / 2) * u)]
        have hmul : (c₁ / 2) * (u * Real.exp (-(c₁ / 2) * u)) ≤ 1 := by
          rw [neg_mul, ← mul_assoc]
          calc ((c₁ / 2) * u) * Real.exp (-((c₁ / 2) * u))
              ≤ Real.exp ((c₁ / 2) * u) * Real.exp (-((c₁ / 2) * u)) :=
                mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hdiv := (le_div_iff₀' (by positivity : (0 : ℝ) < c₁ / 2)).mpr hmul
        rwa [show (1 : ℝ) / (c₁ / 2) = 2 / c₁ by field_simp [hc₁.ne']] at hdiv
      have hterm2_nonneg : 0 ≤ (6 + |a|) * Real.exp (-(c₁ / 2) * a) := by positivity
      dsimp only [K]
      nlinarith
    · have hu_abs : |u| ≤ |a| := by
        rw [abs_of_nonpos hu0, abs_of_nonpos (hu.trans hu0)]
        linarith
      have hexp_a : Real.exp (-(c₁ / 2) * u) ≤ Real.exp (-(c₁ / 2) * a) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hterm1_nonneg : 0 ≤ 6 + 2 / c₁ := by positivity
      have hle : (6 + |u|) * Real.exp (-(c₁ / 2) * u) ≤ (6 + |a|) * Real.exp (-(c₁ / 2) * a) :=
        mul_le_mul (by linarith) hexp_a (Real.exp_pos _).le (by positivity)
      dsimp only [K]
      linarith
  calc |rescaledHermiteFunc N (N - 2) u|
      ≤ (6 + |u|) * C₁ * Real.exp (-c₁ * u) := hstep1
    _ = C₁ * ((6 + |u|) * Real.exp (-(c₁ / 2) * u)) * Real.exp (-(c₁ / 2) * u) := by
        rw [show Real.exp (-c₁ * u) = Real.exp (-(c₁ / 2) * u) * Real.exp (-(c₁ / 2) * u) by
          rw [← Real.exp_add]; congr 1; ring]
        ring
    _ ≤ C₁ * K * Real.exp (-(c₁ / 2) * u) := by gcongr

/-- Pointwise convergence of the `(N - 2)`-nd edge-rescaled Hermite function to `airyEdgeFunc u`. -/
theorem tendsto_rescaledHermiteFunc_sub_two (u : ℝ) :
    Tendsto (fun N : ℕ ↦ rescaledHermiteFunc N (N - 2) u) atTop (𝓝 (airyEdgeFunc u)) := by
  have hrat_inv : Tendsto (fun N : ℕ ↦ 1 - 1 / (N : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hrat : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv := hrat_inv.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hN1_ne : ((N - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 ≤ N - 1 := by omega
      positivity
    rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one] at hN1_ne ⊢
    field_simp [hN_ne, hN1_ne]
  have hsqrt_rat : Tendsto (fun N : ℕ ↦ Real.sqrt ((N : ℝ) / ((N - 1 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hrat
  have hcomb : Tendsto (fun N : ℕ ↦
      2 * rescaledHermiteFunc N (N - 1) u - rescaledHermiteFunc N N u)
      atTop (𝓝 (airyEdgeFunc u)) := by
    have h := ((tendsto_rescaledHermiteFunc_pred u).const_mul 2).sub
      (tendsto_rescaledHermiteFunc_self u)
    rwa [show 2 * airyEdgeFunc u - airyEdgeFunc u = airyEdgeFunc u by ring] at h
  have hden_atTop : Tendsto (fun N : ℕ ↦
      (N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt ((N - 1 : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 6)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ ↦ Real.sqrt ((N - 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
    exact h1.atTop_mul_atTop₀ h2
  have hterm2 : Tendsto (fun N : ℕ ↦
      (u / ((N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt ((N - 1 : ℕ) : ℝ))) *
        rescaledHermiteFunc N (N - 1) u) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_const_nhds.div_atTop hden_atTop).mul (tendsto_rescaledHermiteFunc_pred u)
  have htotal := (hsqrt_rat.mul hcomb).add hterm2
  rw [one_mul, add_zero] at htotal
  refine htotal.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  exact (rescaledHermiteFunc_sub_two_eq hN u).symm

/-! ### Rescaled Volterra identities, Airy tail properties, and uniform bounds/limits -/

private lemma setIntegral_Ioi_comp_affine (f : ℝ → ℝ) (a : ℝ) {b : ℝ} (hb : 0 < b) (v : ℝ) :
    ∫ y in Set.Ioi (a + b * v), f y = b * ∫ w in Set.Ioi v, f (a + b * w) := by
  have hshift : ∫ y in Set.Ioi (a + b * v), f y = ∫ t in Set.Ioi (b * v), f (a + t) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (fun y ↦ (Set.Ioi (a + b * v)).indicator f y) a]
    congr 1
    funext t
    by_cases ht : b * v < t
    · have hat : a + b * v < a + t := by linarith
      rw [Set.indicator_of_mem hat, Set.indicator_of_mem ht]
    · have hat : ¬ a + b * v < a + t := by linarith
      rw [Set.indicator_of_notMem hat, Set.indicator_of_notMem ht]
  have hmul := integral_comp_mul_left_Ioi' (fun t ↦ f (a + t)) v hb
  rw [smul_eq_mul] at hmul
  rw [hshift, ← hmul]

/-- Exact affine change-of-variables identity for `rescaledHermiteVolterra N k v` (`1 ≤ N`). -/
theorem rescaledHermiteVolterra_eq_integral {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (v : ℝ) :
    rescaledHermiteVolterra N k v =
      (∫ w in Set.Ioi v, rescaledHermiteFunc N k w) -
        (1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal k) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2pos : (0 : ℝ) < 2 := by norm_num
  set σ : ℝ := (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹
  have hσ_pos : 0 < σ := by positivity
  have hscale (w : ℝ) : gueEdgeScale N w = Real.sqrt (2 * (N : ℝ)) + σ * w := by
    rw [gueEdgeScale_eq]; simp only [σ]; ring
  rw [rescaledHermiteVolterra_def, hermitePsiVolterra_eq_tail_sub_half_total, hscale v,
    setIntegral_Ioi_comp_affine (TauCeti.hermiteFunction k) (Real.sqrt (2 * (N : ℝ))) hσ_pos v]
  simp_rw [← hscale]
  have hconst : (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) * σ =
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) := by
    simp only [σ, Real.sqrt_eq_rpow]
    rw [mul_inv,
      show (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
          (((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * ((N : ℝ) ^ ((1 : ℝ) / 6))⁻¹) =
          ((2 : ℝ) ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((1 : ℝ) / 2)) *
            ((N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) ^ ((1 : ℝ) / 6)) by ring,
      ← Real.rpow_sub h2pos, ← Real.rpow_sub hN_pos]
    norm_num
  have hint :
      (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
          (σ * ∫ w in Set.Ioi v, TauCeti.hermiteFunction k (gueEdgeScale N w)) =
        ∫ w in Set.Ioi v, rescaledHermiteFunc N k w := by
    rw [← mul_assoc, hconst, ← MeasureTheory.integral_const_mul]
    simp_rw [rescaledHermiteFunc_eq]
  rw [mul_sub, hint]; ring

/-- For even `N = 2 * (m + 1)` and odd index `N - 1 = 2 * m + 1`, `rescaledHermiteVolterra` equals
the pure right-tail integral of `rescaledHermiteFunc`. -/
theorem rescaledHermiteVolterra_even_pred (m : ℕ) (v : ℝ) :
    rescaledHermiteVolterra (2 * (m + 1)) (2 * (m + 1) - 1) v =
      ∫ w in Set.Ioi v, rescaledHermiteFunc (2 * (m + 1)) (2 * (m + 1) - 1) w := by
  rw [rescaledHermiteVolterra_eq_integral (by omega : 1 ≤ 2 * (m + 1)),
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hermitePsiTotal_odd]
  ring

/-- For even `N = 2 * (m + 1)` and even index `N - 2 = 2 * m`, `rescaledHermiteVolterra` equals the
right-tail integral minus half the rescaled total integral. -/
theorem rescaledHermiteVolterra_even_sub_two (m : ℕ) (v : ℝ) :
    rescaledHermiteVolterra (2 * (m + 1)) (2 * (m + 1) - 2) v =
      (∫ w in Set.Ioi v, rescaledHermiteFunc (2 * (m + 1)) (2 * (m + 1) - 2) w) -
        (1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) *
          ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * m)) := by
  rw [rescaledHermiteVolterra_eq_integral (by omega : 1 ≤ 2 * (m + 1)),
    show 2 * (m + 1) - 2 = 2 * m by omega]

/-- Exponential right-tail decay of `airyEdgeFunc` on every half-line `[a, ∞)`. -/
theorem abs_airyEdgeFunc_le_exp (a : ℝ) :
    ∃ C > 0, ∃ c > 0, ∀ u ≥ a, |airyEdgeFunc u| ≤ C * Real.exp (-c * u) := by
  obtain ⟨C, hC, c, hc, N₀, hbd⟩ := exists_exp_bound_rescaledHermiteFunc a
  refine ⟨C, hC, c, hc, fun u hu ↦ ?_⟩
  have hlim : Tendsto (fun N : ℕ ↦ |rescaledHermiteFunc N N u|) atTop (𝓝 |airyEdgeFunc u|) :=
    (continuous_abs.tendsto _).comp (tendsto_rescaledHermiteFunc_self u)
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  exact hbd N hN N (Or.inl rfl) u hu

/-- `airyEdgeFunc` is integrable on every right ray `(v, ∞)`. -/
theorem integrableOn_airyEdgeFunc_Ioi (v : ℝ) :
    IntegrableOn airyEdgeFunc (Set.Ioi v) volume := by
  obtain ⟨C, hC, c, hc, hbd⟩ := abs_airyEdgeFunc_le_exp v
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) v).const_mul C)
    continuous_airyEdgeFunc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  simpa only [Real.norm_eq_abs] using hbd w hw.le

/-- Continuity of the Airy tail integral `v ↦ ∫_v^∞ Ai(w) dw` on `ℝ`. -/
theorem continuous_airyTailIntegral : Continuous airyTailIntegral := by
  have hfun : airyTailIntegral =
      fun v : ℝ ↦ airyTailIntegral 0 - ∫ w in (0 : ℝ)..v, airyEdgeFunc w := by
    funext v
    rw [airyTailIntegral_def, airyTailIntegral_def]
    rcases le_total 0 v with hv | hv
    · rw [intervalIntegral.integral_of_le hv]
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 v ∪ Set.Ioi v :=
        (Set.Ioc_union_Ioi_eq_Ioi hv).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) v) (Set.Ioi v) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
      have hadd :
          ∫ w in Set.Ioi (0 : ℝ), airyEdgeFunc w =
            (∫ w in Set.Ioc 0 v, airyEdgeFunc w) + ∫ w in Set.Ioi v, airyEdgeFunc w := by
        rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
          (continuous_airyEdgeFunc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (integrableOn_airyEdgeFunc_Ioi v)]
      linarith
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hv]
      have hunion : Set.Ioi v = Set.Ioc v 0 ∪ Set.Ioi (0 : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi hv).symm
      have hdisj : Disjoint (Set.Ioc v (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
      have hadd :
          ∫ w in Set.Ioi v, airyEdgeFunc w =
            (∫ w in Set.Ioc v 0, airyEdgeFunc w) + ∫ w in Set.Ioi (0 : ℝ), airyEdgeFunc w := by
        rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
          (continuous_airyEdgeFunc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (integrableOn_airyEdgeFunc_Ioi 0)]
      linarith
  rw [hfun]
  exact continuous_const.sub
    (intervalIntegral.continuous_primitive
      (fun a b ↦ continuous_airyEdgeFunc.intervalIntegrable a b) 0)

private lemma abs_setIntegral_Ioi_le_exp_bound {f : ℝ → ℝ} {a C c v : ℝ}
    (hf_cont : Continuous f) (hC : 0 < C) (hc : 0 < c) (hva : a ≤ v)
    (hbd : ∀ w ≥ a, |f w| ≤ C * Real.exp (-c * w)) :
    |∫ w in Set.Ioi v, f w| ≤ C * Real.exp (-c * a) / c := by
  have hint_rhs : IntegrableOn (fun w : ℝ ↦ C * Real.exp (-c * w)) (Set.Ioi v) volume :=
    (integrableOn_exp_mul_Ioi (a := -c) (by linarith) v).const_mul C
  have hint_abs : IntegrableOn (fun w : ℝ ↦ |f w|) (Set.Ioi v) volume :=
    Integrable.mono' hint_rhs hf_cont.abs.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Real.norm_eq_abs, abs_abs]
      exact hbd w (hva.trans hw.le))
  calc |∫ w in Set.Ioi v, f w|
      ≤ ∫ w in Set.Ioi v, |f w| := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ w in Set.Ioi v, C * Real.exp (-c * w) :=
        setIntegral_mono_on hint_abs hint_rhs measurableSet_Ioi fun w hw ↦
          hbd w (hva.trans hw.le)
    _ = C * ∫ w in Set.Ioi v, Real.exp (-c * w) := integral_const_mul C _
    _ = C * Real.exp (-c * v) / c := by
        rw [integral_exp_mul_Ioi (a := -c) (by linarith) v]
        field_simp [hc.ne']
    _ ≤ C * Real.exp (-c * a) / c := by
        refine div_le_div_of_nonneg_right ?_ hc.le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le

/-- Uniform bound on `|airyTailIntegral v|` for all `v ≥ a`. -/
theorem exists_bound_airyTailIntegral (a : ℝ) :
    ∃ C > 0, ∀ v ≥ a, |airyTailIntegral v| ≤ C := by
  obtain ⟨C₁, hC₁, c, hc, hbd⟩ := abs_airyEdgeFunc_le_exp a
  refine ⟨C₁ * Real.exp (-c * a) / c, by positivity, fun v hv ↦ ?_⟩
  rw [airyTailIntegral_def]
  exact abs_setIntegral_Ioi_le_exp_bound continuous_airyEdgeFunc hC₁ hc hv hbd

/-- Pointwise convergence of the odd-index rescaled Hermite Volterra transform to
`airyTailIntegral`: `rescaledHermiteVolterra (2 * (m + 1)) (2 * (m + 1) - 1) v →`
`airyTailIntegral v`. -/
theorem tendsto_rescaledHermiteVolterra_pred (v : ℝ) :
    Tendsto (fun m : ℕ ↦ rescaledHermiteVolterra (2 * (m + 1)) (2 * (m + 1) - 1) v)
      atTop (𝓝 (airyTailIntegral v)) := by
  obtain ⟨C, hC, c, hc, N₀, hbd⟩ := exists_exp_bound_rescaledHermiteFunc v
  rw [← tendsto_add_atTop_iff_nat N₀]
  have heq : (fun m : ℕ ↦
        rescaledHermiteVolterra (2 * (m + N₀ + 1)) (2 * (m + N₀ + 1) - 1) v) =
      fun m : ℕ ↦
        ∫ w in Set.Ioi v, rescaledHermiteFunc (2 * (m + N₀ + 1)) (2 * (m + N₀ + 1) - 1) w :=
    funext fun m ↦ rescaledHermiteVolterra_even_pred (m + N₀) v
  rw [heq, airyTailIntegral_def]
  refine tendsto_integral_of_dominated_convergence
    (bound := fun w : ℝ ↦ C * Real.exp (-c * w))
    (fun m ↦ (continuous_rescaledHermiteFunc _ _).aestronglyMeasurable)
    ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) v).const_mul C) ?_ ?_
  · intro m
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Real.norm_eq_abs]
    exact hbd (2 * (m + N₀ + 1)) (by omega) _ (Or.inr rfl) w hw.le
  · refine ae_of_all _ fun w ↦ ?_
    have hsub : Tendsto (fun m : ℕ ↦ 2 * (m + N₀ + 1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    exact (tendsto_rescaledHermiteFunc_pred w).comp hsub

/-- Pointwise convergence of the even-index rescaled Hermite Volterra transform:
`rescaledHermiteVolterra (2 * (m + 1)) (2 * (m + 1) - 2) v → airyTailIntegral v - 1`. -/
theorem tendsto_rescaledHermiteVolterra_sub_two (v : ℝ) :
    Tendsto (fun m : ℕ ↦ rescaledHermiteVolterra (2 * (m + 1)) (2 * (m + 1) - 2) v)
      atTop (𝓝 (airyTailIntegral v - 1)) := by
  obtain ⟨C, hC, c, hc, N₀, hN₀, hbd⟩ := exists_exp_bound_rescaledHermiteFunc_sub_two v
  have hint_lim : Tendsto (fun m : ℕ ↦
      ∫ w in Set.Ioi v, rescaledHermiteFunc (2 * (m + 1)) (2 * (m + 1) - 2) w)
      atTop (𝓝 (airyTailIntegral v)) := by
    rw [← tendsto_add_atTop_iff_nat N₀, airyTailIntegral_def]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun w : ℝ ↦ C * Real.exp (-c * w))
      (fun m ↦ (continuous_rescaledHermiteFunc _ _).aestronglyMeasurable)
      ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) v).const_mul C) ?_ ?_
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Real.norm_eq_abs]
      exact hbd (2 * (m + N₀ + 1)) (by omega) w hw.le
    · refine ae_of_all _ fun w ↦ ?_
      have hsub : Tendsto (fun m : ℕ ↦ 2 * (m + N₀ + 1)) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
      exact (tendsto_rescaledHermiteFunc_sub_two w).comp hsub
  have htot_lim : Tendsto (fun m : ℕ ↦
      (1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) *
        ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * m)))
      atTop (𝓝 1) := by
    have h := (tendsto_hermitePsiTotal_even.const_mul ((1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4)))
    have hlim : (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4) = 1 := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      rw [mul_assoc, ← Real.rpow_add h2pos]; norm_num
    rw [hlim] at h
    refine h.congr fun m ↦ by ring
  refine (hint_lim.sub htot_lim).congr fun m ↦ ?_
  exact (rescaledHermiteVolterra_even_sub_two m v).symm

/-- Uniform half-line bound for both even-index and odd-index rescaled Hermite Volterra transforms
across all `m : ℕ` and `v ≥ a`. -/
theorem exists_bound_rescaledHermiteVolterra (a : ℝ) :
    ∃ C > 0, ∀ m : ℕ, ∀ v ≥ a,
      |rescaledHermiteVolterra (2 * (m + 1)) (2 * (m + 1) - 1) v| ≤ C ∧
        |rescaledHermiteVolterra (2 * (m + 1)) (2 * (m + 1) - 2) v| ≤ C := by
  obtain ⟨C₁, hC₁, c₁, hc₁, N₁, hbd₁⟩ := exists_exp_bound_rescaledHermiteFunc a
  obtain ⟨C₂, hC₂, c₂, hc₂, N₂, _, hbd₂⟩ := exists_exp_bound_rescaledHermiteFunc_sub_two a
  obtain ⟨C₃, hC₃, hbd₃⟩ := exists_bound_of_tendsto tendsto_hermitePsiTotal_even
  let M : ℕ := max N₁ N₂
  let term : ℕ → ℝ := fun r ↦
    (2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (r + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
      ((1 / 2 : ℝ) * (∫ y : ℝ, |TauCeti.hermiteFunction (2 * (r + 1) - 1) y| ∂volume) +
        (1 / 2 : ℝ) * (∫ y : ℝ, |TauCeti.hermiteFunction (2 * (r + 1) - 2) y| ∂volume))
  let B_fin : ℝ := ∑ r ∈ Finset.range M, term r
  have hterm_nonneg : ∀ r : ℕ, 0 ≤ term r := fun r ↦ by
    have hi1 : 0 ≤ ∫ y : ℝ, |TauCeti.hermiteFunction (2 * (r + 1) - 1) y| ∂volume :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have hi2 : 0 ≤ ∫ y : ℝ, |TauCeti.hermiteFunction (2 * (r + 1) - 2) y| ∂volume :=
      integral_nonneg fun _ ↦ abs_nonneg _
    dsimp only [term]
    positivity
  have hB_fin_nonneg : 0 ≤ B_fin := Finset.sum_nonneg fun r _ ↦ hterm_nonneg r
  let B_tail : ℝ := max (C₁ * Real.exp (-c₁ * a) / c₁)
    (C₂ * Real.exp (-c₂ * a) / c₂ + (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) * C₃)
  have hB_tail_pos : 0 < B_tail :=
    lt_of_lt_of_le (by positivity : 0 < C₁ * Real.exp (-c₁ * a) / c₁) (le_max_left _ _)
  refine ⟨B_tail + B_fin, by linarith, fun m v hv ↦ ?_⟩
  by_cases hm : m < M
  · have hterm_le : term m ≤ B_fin :=
      Finset.single_le_sum (fun r _ ↦ hterm_nonneg r) (Finset.mem_range.mpr hm)
    have hpre_nonneg : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      positivity
    have hi1 : 0 ≤ ∫ y : ℝ, |TauCeti.hermiteFunction (2 * (m + 1) - 1) y| ∂volume :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have hi2 : 0 ≤ ∫ y : ℝ, |TauCeti.hermiteFunction (2 * (m + 1) - 2) y| ∂volume :=
      integral_nonneg fun _ ↦ abs_nonneg _
    constructor
    · rw [rescaledHermiteVolterra_def, abs_mul, abs_of_nonneg hpre_nonneg]
      have h1 := mul_le_mul_of_nonneg_left
        (abs_hermitePsiVolterra_le (2 * (m + 1) - 1) (gueEdgeScale (2 * (m + 1)) v)) hpre_nonneg
      dsimp only [term] at hterm_le
      nlinarith
    · rw [rescaledHermiteVolterra_def, abs_mul, abs_of_nonneg hpre_nonneg]
      have h2 := mul_le_mul_of_nonneg_left
        (abs_hermitePsiVolterra_le (2 * (m + 1) - 2) (gueEdgeScale (2 * (m + 1)) v)) hpre_nonneg
      dsimp only [term] at hterm_le
      nlinarith
  · have hm_ge : M ≤ m := Nat.le_of_not_lt hm
    have hN1_le : N₁ ≤ 2 * (m + 1) := by
      have : N₁ ≤ M := le_max_left N₁ N₂
      omega
    have hN2_le : N₂ ≤ 2 * (m + 1) := by
      have : N₂ ≤ M := le_max_right N₁ N₂
      omega
    constructor
    · rw [rescaledHermiteVolterra_even_pred]
      have h1 := abs_setIntegral_Ioi_le_exp_bound
        (continuous_rescaledHermiteFunc (2 * (m + 1)) (2 * (m + 1) - 1)) hC₁ hc₁ hv
        (fun w hw ↦ hbd₁ (2 * (m + 1)) hN1_le _ (Or.inr rfl) w hw)
      linarith [le_max_left (C₁ * Real.exp (-c₁ * a) / c₁)
        (C₂ * Real.exp (-c₂ * a) / c₂ + (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) * C₃)]
    · rw [rescaledHermiteVolterra_even_sub_two]
      have h1 := abs_setIntegral_Ioi_le_exp_bound
        (continuous_rescaledHermiteFunc (2 * (m + 1)) (2 * (m + 1) - 2)) hC₂ hc₂ hv
        (fun w hw ↦ hbd₂ (2 * (m + 1)) hN2_le w hw)
      have h2 : |(1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) *
          ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * m))| ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) * C₃ := by
        rw [show (1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) *
            ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * m)) =
            ((1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4)) *
              (((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * m)) by ring,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4))]
        exact mul_le_mul_of_nonneg_left (hbd₃ m) (by positivity)
      have htri := abs_sub
        (∫ w in Set.Ioi v, rescaledHermiteFunc (2 * (m + 1)) (2 * (m + 1) - 2) w)
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) *
          ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * m)))
      linarith [le_max_right (C₁ * Real.exp (-c₁ * a) / c₁)
        (C₂ * Real.exp (-c₂ * a) / c₂ + (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) * C₃)]

/-! ### Rescaled `hermiteSubKernel` identities, continuity, limits, and row-exponential bounds -/

/-- Exact rank-one decomposition of `rescaledHermiteSubKernel N` for `1 ≤ N`:
`K̃_{N-1}(u, v) = K̃_N(u, v) - N^{-1/3} ψ̃_{N-1}(u) ψ̃_{N-1}(v)`. -/
theorem rescaledHermiteSubKernel_eq {N : ℕ} (hN : 1 ≤ N) (u v : ℝ) :
    rescaledHermiteSubKernel N u v =
      rescaledHermiteKernel N u v -
        (N : ℝ) ^ (-(1 : ℝ) / 3) *
          rescaledHermiteFunc N (N - 1) u * rescaledHermiteFunc N (N - 1) v := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2pos : (0 : ℝ) < 2 := by norm_num
  rw [rescaledHermiteSubKernel_def, hermiteSubKernel_def, rescaledHermiteKernel_eq,
    rescaledHermiteFunc_eq, rescaledHermiteFunc_eq, mul_sub]
  rw [show (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) =
      (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ from one_div _]
  congr 1
  have hconst : (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ =
      (N : ℝ) ^ (-(1 : ℝ) / 3) *
        ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12)) *
        ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12)) := by
    rw [mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg h2pos.le, ← Real.rpow_neg hN_pos.le,
      show (N : ℝ) ^ (-(1 : ℝ) / 3) *
        ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12)) *
        ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12)) =
        ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ (-(1 : ℝ) / 4)) *
          (((N : ℝ) ^ (-(1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 12)) *
            (N : ℝ) ^ ((1 : ℝ) / 12)) by ring,
      ← Real.rpow_add h2pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    norm_num
  calc (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
        (TauCeti.hermiteFunction (N - 1) (gueEdgeScale N u) *
          TauCeti.hermiteFunction (N - 1) (gueEdgeScale N v))
      = (N : ℝ) ^ (-(1 : ℝ) / 3) *
          ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
            TauCeti.hermiteFunction (N - 1) (gueEdgeScale N u)) *
          ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
            TauCeti.hermiteFunction (N - 1) (gueEdgeScale N v)) := by
        rw [hconst]; ring

/-- Joint continuity of `rescaledHermiteSubKernel N` on `ℝ × ℝ`. -/
theorem continuous_rescaledHermiteSubKernel (N : ℕ) :
    Continuous (Function.uncurry (rescaledHermiteSubKernel N)) := by
  have hfun : Function.uncurry (rescaledHermiteSubKernel N) = fun p : ℝ × ℝ ↦
      (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
        ((∑ j ∈ Finset.range N,
            TauCeti.hermiteFunction j (gueEdgeScale N p.1) *
              TauCeti.hermiteFunction j (gueEdgeScale N p.2)) -
          TauCeti.hermiteFunction (N - 1) (gueEdgeScale N p.1) *
            TauCeti.hermiteFunction (N - 1) (gueEdgeScale N p.2)) := by
    funext p
    rw [Function.uncurry_apply_pair, rescaledHermiteSubKernel_def, hermiteSubKernel_def,
      hermiteKernel_def]
  rw [hfun]
  have h1 : Continuous (fun p : ℝ × ℝ ↦ gueEdgeScale N p.1) :=
    (continuous_gueEdgeScale N).comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ ↦ gueEdgeScale N p.2) :=
    (continuous_gueEdgeScale N).comp continuous_snd
  have hsum : Continuous (fun p : ℝ × ℝ ↦
      ∑ j ∈ Finset.range N,
        TauCeti.hermiteFunction j (gueEdgeScale N p.1) *
          TauCeti.hermiteFunction j (gueEdgeScale N p.2)) := by
    induction Finset.range N using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact Continuous.add
          (((TauCeti.continuous_hermiteFunction a).comp h1).mul
            ((TauCeti.continuous_hermiteFunction a).comp h2))
          ih
  exact continuous_const.mul (hsum.sub
    (((TauCeti.continuous_hermiteFunction (N - 1)).comp h1).mul
      ((TauCeti.continuous_hermiteFunction (N - 1)).comp h2)))

/-- Continuity of `rescaledHermiteVolterra N k` on `ℝ`. -/
theorem continuous_rescaledHermiteVolterra (N k : ℕ) :
    Continuous (rescaledHermiteVolterra N k) := by
  have hfun : rescaledHermiteVolterra N k = fun v : ℝ ↦
      (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
        hermitePsiVolterra k (gueEdgeScale N v) :=
    funext fun v ↦ rescaledHermiteVolterra_def N k v
  rw [hfun]
  exact continuous_const.mul
    ((continuous_hermitePsiVolterra k).comp (continuous_gueEdgeScale N))

/-- Pointwise convergence of the edge-rescaled truncated Hermite kernel to `airyEdgeKernel`. -/
theorem tendsto_rescaledHermiteSubKernel (u v : ℝ) :
    Tendsto (fun N : ℕ ↦ rescaledHermiteSubKernel N u v) atTop (𝓝 (airyEdgeKernel u v)) := by
  have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop
    refine h.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    congr 1; ring
  have hrank1 : Tendsto (fun N : ℕ ↦
      (N : ℝ) ^ (-(1 : ℝ) / 3) *
        rescaledHermiteFunc N (N - 1) u * rescaledHermiteFunc N (N - 1) v) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (hpow.mul (tendsto_rescaledHermiteFunc_pred u)).mul (tendsto_rescaledHermiteFunc_pred v)
  have hdiff := (tendsto_rescaledHermiteKernel u v).sub hrank1
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (rescaledHermiteSubKernel_eq hN u v).symm

/-- Uniform row-exponential bound for `rescaledHermiteSubKernel N u v` on `[a, ∞) × [a, ∞)` for
all `N ≥ N₀` (with `2 ≤ N₀`). -/
theorem exists_row_exp_bound_rescaledHermiteSubKernel (a : ℝ) :
    ∃ C > 0, ∃ c > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ u ≥ a, ∀ v ≥ a,
      |rescaledHermiteSubKernel N u v| ≤ C * Real.exp (-c * u) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, N₁, hbdK⟩ := exists_exp_bound_rescaledHermiteKernel_diag a
  obtain ⟨C₂, hC₂, c₂, hc₂, N₂, hbdψ⟩ := exists_exp_bound_rescaledHermiteFunc a
  set c : ℝ := min (c₁ / 2) c₂
  have hc : 0 < c := lt_min (by positivity) hc₂
  set A₁ : ℝ := C₁ * Real.exp (-(c₁ / 2) * a) * Real.exp (-(c₁ / 2 - c) * a)
  set A₂ : ℝ := C₂ ^ 2 * Real.exp (-c₂ * a) * Real.exp (-(c₂ - c) * a)
  refine ⟨A₁ + A₂, by positivity, c, hc, max (max N₁ N₂) 2, le_max_right _ 2,
    fun N hN u hu v hv ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left N₁ N₂).trans (le_max_left _ 2)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right N₁ N₂).trans (le_max_left _ 2)).trans hN
  have hN_ge1 : 1 ≤ N := (show 1 ≤ 2 by omega).trans ((le_max_right _ 2).trans hN)
  have hK_le : |rescaledHermiteKernel N u v| ≤ A₁ * Real.exp (-c * u) := by
    have hKu := hbdK N hN1 u hu
    have hKv := hbdK N hN1 v hv
    have hKv_a : rescaledHermiteKernel N v v ≤ C₁ * Real.exp (-c₁ * a) :=
      hKv.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC₁.le)
    have hprod_le : rescaledHermiteKernel N u u * rescaledHermiteKernel N v v ≤
        (C₁ * Real.exp (-(c₁ / 2) * a) * Real.exp (-(c₁ / 2) * u)) ^ 2 := by
      calc rescaledHermiteKernel N u u * rescaledHermiteKernel N v v
          ≤ (C₁ * Real.exp (-c₁ * u)) * (C₁ * Real.exp (-c₁ * a)) :=
            mul_le_mul hKu.2 hKv_a hKv.1 (by positivity)
        _ = (C₁ * Real.exp (-(c₁ / 2) * a) * Real.exp (-(c₁ / 2) * u)) ^ 2 := by
            rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
            have h1 : (2 : ℕ) * (-(c₁ / 2) * a) = -c₁ * a := by push_cast; ring
            have h2 : (2 : ℕ) * (-(c₁ / 2) * u) = -c₁ * u := by push_cast; ring
            rw [h1, h2]; ring
    have hcs : |rescaledHermiteKernel N u v| ≤
        C₁ * Real.exp (-(c₁ / 2) * a) * Real.exp (-(c₁ / 2) * u) :=
      (abs_rescaledHermiteKernel_le_sqrt N u v).trans
        ((Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by positivity)))
    have hexp_cmp :
        Real.exp (-(c₁ / 2) * u) ≤ Real.exp (-(c₁ / 2 - c) * a) * Real.exp (-c * u) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [min_le_left (c₁ / 2) c₂])
    calc |rescaledHermiteKernel N u v|
        ≤ C₁ * Real.exp (-(c₁ / 2) * a) * (Real.exp (-(c₁ / 2 - c) * a) * Real.exp (-c * u)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hexp_cmp (by positivity))
      _ = A₁ * Real.exp (-c * u) := by dsimp only [A₁]; ring
  have hrank1_le :
      |(N : ℝ) ^ (-(1 : ℝ) / 3) *
        rescaledHermiteFunc N (N - 1) u * rescaledHermiteFunc N (N - 1) v| ≤
      A₂ * Real.exp (-c * u) := by
    have hN_rpow_le : (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN_ge1) (by norm_num)
    have hψu := hbdψ N hN2 (N - 1) (Or.inr rfl) u hu
    have hψv : |rescaledHermiteFunc N (N - 1) v| ≤ C₂ * Real.exp (-c₂ * a) :=
      (hbdψ N hN2 (N - 1) (Or.inr rfl) v hv).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC₂.le)
    have hexp_cmp : Real.exp (-c₂ * u) ≤ Real.exp (-(c₂ - c) * a) * Real.exp (-c * u) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [min_le_right (c₁ / 2) c₂])
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    calc (N : ℝ) ^ (-(1 : ℝ) / 3) * |rescaledHermiteFunc N (N - 1) u| *
          |rescaledHermiteFunc N (N - 1) v|
        ≤ 1 * (C₂ * Real.exp (-c₂ * u)) * (C₂ * Real.exp (-c₂ * a)) :=
          mul_le_mul (mul_le_mul hN_rpow_le hψu (abs_nonneg _) zero_le_one) hψv
            (abs_nonneg _) (by positivity)
      _ = C₂ ^ 2 * Real.exp (-c₂ * a) * Real.exp (-c₂ * u) := by ring
      _ ≤ C₂ ^ 2 * Real.exp (-c₂ * a) * (Real.exp (-(c₂ - c) * a) * Real.exp (-c * u)) :=
          mul_le_mul_of_nonneg_left hexp_cmp (by positivity)
      _ = A₂ * Real.exp (-c * u) := by dsimp only [A₂]; ring
  rw [rescaledHermiteSubKernel_eq hN_ge1 u v]
  calc |rescaledHermiteKernel N u v -
        (N : ℝ) ^ (-(1 : ℝ) / 3) *
          rescaledHermiteFunc N (N - 1) u * rescaledHermiteFunc N (N - 1) v|
      ≤ |rescaledHermiteKernel N u v| +
        |(N : ℝ) ^ (-(1 : ℝ) / 3) *
          rescaledHermiteFunc N (N - 1) u * rescaledHermiteFunc N (N - 1) v| :=
        abs_sub _ _
    _ ≤ A₁ * Real.exp (-c * u) + A₂ * Real.exp (-c * u) := add_le_add hK_le hrank1_le
    _ = (A₁ + A₂) * Real.exp (-c * u) := by ring

/-- Uniform row-exponential bound for the Airy kernel `airyEdgeKernel u v` on `[a, ∞) × [a, ∞)`. -/
theorem exists_row_exp_bound_airyEdgeKernel (a : ℝ) :
    ∃ C > 0, ∃ c > 0, ∀ u ≥ a, ∀ v ≥ a,
      |airyEdgeKernel u v| ≤ C * Real.exp (-c * u) := by
  obtain ⟨C, hC, c, hc, N₀, _, hbd⟩ := exists_row_exp_bound_rescaledHermiteSubKernel a
  refine ⟨C, hC, c, hc, fun u hu v hv ↦ ?_⟩
  refine le_of_tendsto ((continuous_abs.tendsto _).comp (tendsto_rescaledHermiteSubKernel u v)) ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  exact hbd N hN u hu v hv

end ProbabilityTheory

