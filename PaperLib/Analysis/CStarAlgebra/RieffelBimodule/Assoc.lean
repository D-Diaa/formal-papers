/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.RieffelBimodule.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Rieffel–Li Heisenberg Bimodules: Rapid Decay and Smooth Algebra Operations

Part 2 of the Rieffel–Li Heisenberg pre-imprimitivity bimodule construction on
$\mathcal{S}(\mathbb{R}^p \times \mathbb{Z}^q, \mathbb{C})$:

1. **Rapid decay of inner product coefficients** (`rapid_rightInnerCoeff`,
   `rapid_leftInnerCoeff`): for every $f, g \in \mathcal{S}(\mathbb{R}^p \times \mathbb{Z}^q)$
   and every $d \in \mathbb{N}$, the lattice coefficients `rightInnerCoeff D f g l` and
   `leftInnerCoeff D f g l` decay faster than $(1 + |l|_1)^{-d}$.
2. **Smooth-algebra inner products and actions** (`rightSmoothInner`, `leftSmoothInner`,
   `rightSmoothAct`, `leftSmoothAct`): extending the Weyl actions `rightWeyl` / `leftWeyl`
   to the smooth subalgebras $\mathcal{A}_\gamma^\infty = \mathrm{SmoothTorus}\,n\,\gamma$ and
   $\mathcal{B}_{\gamma'}^\infty = \mathrm{SmoothTorus}\,n\,\gamma'$.

## Main declarations

- `CStarAlgebra.RieffelHeisenberg.rapid_rightInnerCoeff`,
  `CStarAlgebra.RieffelHeisenberg.rapid_leftInnerCoeff`: explicit rapid-decay bounds.
- `CStarAlgebra.RieffelHeisenberg.toFinLat`, `CStarAlgebra.RieffelHeisenberg.ofFinLat`:
  canonical conversion between `Fin (2 * p) ⊕ Fin q → ℤ` and `Fin n → ℤ`.
- `CStarAlgebra.RieffelHeisenberg.rightSmoothInner`, `leftSmoothInner`,
  `rightSmoothAct`, `leftSmoothAct`.
-/

@[expose] public section

open Complex MeasureTheory MulOpposite
open scoped CStarAlgebra ComplexOrder FourierTransform InnerProductSpace Matrix Real SchwartzMap
  Topology

namespace CStarAlgebra

namespace RieffelHeisenberg

/-! ### Section 1: Schwartz Matrix-Coefficient Decay on $\mathbb{R}^p$ -/

section RealMatrixDecay

/-- Pointwise bound on a Schwartz function `φ : 𝓢(RealSpace p, ℂ)` by its `(k, 0)` seminorm:
`(1 + ‖x‖)^k * ‖φ x‖ ≤ 2^k * (seminorm 0 0 φ + seminorm k 0 φ)`. -/
lemma one_add_norm_pow_mul_norm_le {p : ℕ} (k : ℕ) (φ : 𝓢(RealSpace p, ℂ)) (x : RealSpace p) :
    (1 + ‖x‖) ^ k * ‖φ x‖ ≤
      (2 : ℝ) ^ k * (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ k 0 φ) := by
  have h1 : (1 + ‖x‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by
    have hm : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
      have := le_max_left (1 : ℝ) ‖x‖; have := le_max_right (1 : ℝ) ‖x‖; linarith
    calc (1 + ‖x‖) ^ k ≤ (2 * max 1 ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) hm k
      _ = 2 ^ k * (max 1 ‖x‖) ^ k := mul_pow ..
      _ ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
          gcongr
          rcases le_total (1 : ℝ) ‖x‖ with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (by positivity)
  have hb0 : ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 φ x
  have hbk : ‖x‖ ^ k * ‖φ x‖ ≤ SchwartzMap.seminorm ℝ k 0 φ := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ k 0 φ x
  calc (1 + ‖x‖) ^ k * ‖φ x‖
      ≤ 2 ^ k * (1 + ‖x‖ ^ k) * ‖φ x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = 2 ^ k * (‖φ x‖ + ‖x‖ ^ k * ‖φ x‖) := by ring
    _ ≤ 2 ^ k * (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ k 0 φ) := by gcongr

/-- Integrability of `x ↦ (1 + ‖x‖)^(- (p + 1))` on `RealSpace p = EuclideanSpace ℝ (Fin p)`. -/
lemma integrable_inv_one_add_norm_pow (p : ℕ) :
    Integrable (fun x : RealSpace p ↦ ((1 + ‖x‖) ^ (p + 1))⁻¹)
      (volume : Measure (RealSpace p)) := by
  have hfin := integrable_one_add_norm (E := RealSpace p) (μ := (volume : Measure (RealSpace p)))
    (r := (p + 1 : ℝ)) (by rw [finrank_euclideanSpace_fin]; linarith)
  refine hfin.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [show -(p + 1 : ℝ) = -((p + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (by positivity),
    Real.rpow_natCast]

/-- Uniform $L^1$ integral bound for any Schwartz function `φ : 𝓢(RealSpace p, ℂ)` in terms of its
`(0, 0)` and `(p + 1, 0)` seminorms. -/
lemma integral_norm_schwartz_le {p : ℕ} (φ : 𝓢(RealSpace p, ℂ)) :
    ∫ x : RealSpace p, ‖φ x‖ ≤
      (2 : ℝ) ^ (p + 1) * (∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹) *
        (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ (p + 1) 0 φ) := by
  set M := (2 : ℝ) ^ (p + 1) *
    (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ (p + 1) 0 φ)
  have hpt : ∀ x : RealSpace p, ‖φ x‖ ≤ M * ((1 + ‖x‖) ^ (p + 1))⁻¹ := fun x ↦ by
    have hpos : (0 : ℝ) < (1 + ‖x‖) ^ (p + 1) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact one_add_norm_pow_mul_norm_le (p + 1) φ x
  have hint_lhs : Integrable (fun x : RealSpace p ↦ ‖φ x‖) := φ.integrable.norm
  have hint_rhs : Integrable (fun x : RealSpace p ↦ M * ((1 + ‖x‖) ^ (p + 1))⁻¹) :=
    (integrable_inv_one_add_norm_pow p).const_mul M
  calc ∫ x : RealSpace p, ‖φ x‖
      ≤ ∫ x : RealSpace p, M * ((1 + ‖x‖) ^ (p + 1))⁻¹ := integral_mono hint_lhs hint_rhs hpt
    _ = M * ∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹ := integral_const_mul ..
    _ = _ := by simp only [M]; ring

/-- Pointwise multiplication of `star φ` and `ψ` is again a Schwartz function. -/
noncomputable def conjSchwartz {p : ℕ} (φ : 𝓢(RealSpace p, ℂ)) : 𝓢(RealSpace p, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap φ

@[simp] lemma conjSchwartz_apply {p : ℕ} (φ : 𝓢(RealSpace p, ℂ)) (x : RealSpace p) :
    conjSchwartz φ x = star (φ x) := rfl

/-- Seminorm equality for `conjSchwartz`: complex conjugation is a real linear isometry. -/
lemma seminorm_conjSchwartz {p : ℕ} (k n : ℕ) (φ : 𝓢(RealSpace p, ℂ)) :
    SchwartzMap.seminorm ℝ k n (conjSchwartz φ) ≤ SchwartzMap.seminorm ℝ k n φ := by
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (apply_nonneg _ _) fun x ↦ ?_
  have hfun : (conjSchwartz φ : RealSpace p → ℂ) =
      Complex.conjCLE.toContinuousLinearMap ∘ (φ : RealSpace p → ℂ) := rfl
  rw [hfun, Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left
    (φ.smooth ⊤).contDiffAt (by simp)]
  have hnorm : ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
      (iteratedFDeriv ℝ n φ x)‖ ≤ ‖iteratedFDeriv ℝ n φ x‖ := by
    calc ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
            (iteratedFDeriv ℝ n φ x)‖
        ≤ ‖Complex.conjCLE.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ n φ x‖ :=
          Complex.conjCLE.toContinuousLinearMap.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ n φ x‖ := by
          gcongr
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
          simp
      _ = ‖iteratedFDeriv ℝ n φ x‖ := one_mul _
  calc ‖x‖ ^ k * ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
          (iteratedFDeriv ℝ n φ x)‖
      ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n φ x‖ := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ SchwartzMap.seminorm ℝ k n φ := SchwartzMap.le_seminorm ℝ k n φ x

/-- Pointwise product of two Schwartz functions `φ, ψ : 𝓢(RealSpace p, ℂ)`. -/
noncomputable def mulSchwartz {p : ℕ} (φ ψ : 𝓢(RealSpace p, ℂ)) : 𝓢(RealSpace p, ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) φ.hasTemperateGrowth ψ

@[simp] lemma mulSchwartz_apply {p : ℕ} (φ ψ : 𝓢(RealSpace p, ℂ)) (x : RealSpace p) :
    mulSchwartz φ ψ x = φ x * ψ x := by
  change SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) φ.hasTemperateGrowth ψ x = _
  rw [SchwartzMap.bilinLeftCLM_apply]
  exact mul_comm _ _

/-- Translation invariance of the weight-0 Schwartz seminorm:
`seminorm ℝ 0 n (translateSchwartz a ψ) ≤ seminorm ℝ 0 n ψ`. -/
lemma seminorm_zero_translateSchwartz_le {p : ℕ} (a : RealSpace p) (n : ℕ)
    (ψ : 𝓢(RealSpace p, ℂ)) :
    SchwartzMap.seminorm ℝ 0 n (translateSchwartz a ψ) ≤ SchwartzMap.seminorm ℝ 0 n ψ := by
  refine SchwartzMap.seminorm_le_bound ℝ 0 n _ (apply_nonneg _ _) fun x ↦ ?_
  have hderiv : iteratedFDeriv ℝ n (translateSchwartz a ψ) x =
      iteratedFDeriv ℝ n ψ (x - a) := by
    have hcomp : (translateSchwartz a ψ : RealSpace p → ℂ) =
        fun y ↦ ψ (y + (-a)) := funext fun y ↦ by simp [sub_eq_add_neg]
    rw [hcomp, iteratedFDeriv_comp_add_right n (-a) x, sub_eq_add_neg]
  simpa [hderiv] using SchwartzMap.le_seminorm ℝ 0 n ψ (x - a)

/-- Explicit Leibniz seminorm bound for `mulSchwartz φ ψ` placing the polynomial weight `‖x‖^k`
on the FIRST factor `φ` (so the second factor only enters through translation-invariant `0`-weight
seminorms). -/
lemma seminorm_mulSchwartz_le {p : ℕ} (k n : ℕ) (φ ψ : 𝓢(RealSpace p, ℂ)) :
    SchwartzMap.seminorm ℝ k n (mulSchwartz φ ψ) ≤
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * SchwartzMap.seminorm ℝ k j φ *
          SchwartzMap.seminorm ℝ 0 (n - j) ψ := by
  have hnn : 0 ≤ ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * SchwartzMap.seminorm ℝ k j φ *
        SchwartzMap.seminorm ℝ 0 (n - j) ψ :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  refine SchwartzMap.seminorm_le_bound ℝ k n _ hnn fun x ↦ ?_
  have hfun : (mulSchwartz φ ψ : RealSpace p → ℂ) = fun y ↦ φ y • ψ y :=
    funext fun y ↦ by rw [mulSchwartz_apply, smul_eq_mul]
  rw [hfun]
  have hleib := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (n := n)
    (φ.smooth ⊤) (ψ.smooth ⊤) x (by simp)
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ φ y • ψ y) x‖
      ≤ ‖x‖ ^ k * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j φ x‖ * ‖iteratedFDeriv ℝ (n - j) ψ x‖ :=
        mul_le_mul_of_nonneg_left hleib (by positivity)
    _ = ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (‖x‖ ^ k * ‖iteratedFDeriv ℝ j φ x‖) *
            ‖iteratedFDeriv ℝ (n - j) ψ x‖ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * SchwartzMap.seminorm ℝ k j φ *
            SchwartzMap.seminorm ℝ 0 (n - j) ψ :=
        Finset.sum_le_sum fun j _ ↦ by
          gcongr
          · exact SchwartzMap.le_seminorm ℝ k j φ x
          · simpa using SchwartzMap.le_seminorm ℝ 0 (n - j) ψ x

/-- **Spatial decay** of the matrix coefficient `∫ x, star (φ x) * e(⟪x, ξ⟫) * ψ (x - a)`:
for every `d : ℕ`, `(1 + ‖a‖)^d * ‖∫ x, star(φ x) * e(⟪x, ξ⟫) * ψ(x - a)‖` is bounded by a
universal constant times a finite product of Schwartz seminorms of `φ` and `ψ`. -/
lemma pow_one_add_norm_mul_matrixCoeff_le {p : ℕ} (d : ℕ) (a ξ : RealSpace p)
    (φ ψ : 𝓢(RealSpace p, ℂ)) :
    (1 + ‖a‖) ^ d *
        ‖∫ x : RealSpace p, star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖ ≤
      (2 : ℝ) ^ (d + p + 1) * (∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹) *
        (2 ^ (d + p + 1) *
          (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ (d + p + 1) 0 φ)) *
        (2 ^ d * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ d 0 ψ)) := by
  set Cφ := (2 : ℝ) ^ (d + p + 1) *
    (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ (d + p + 1) 0 φ)
  set Cψ := (2 : ℝ) ^ d * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ d 0 ψ)
  have hCφ : 0 ≤ Cφ := by positivity
  have hCψ : 0 ≤ Cψ := by positivity
  have hpt : ∀ x : RealSpace p,
      (1 + ‖a‖) ^ d * ‖star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖ ≤
        (2 : ℝ) ^ d * Cφ * Cψ * ((1 + ‖x‖) ^ (p + 1))⁻¹ := fun x ↦ by
    have htri : 1 + ‖a‖ ≤ (1 + ‖x‖) * (1 + ‖x - a‖) := by
      have ha : ‖a‖ ≤ ‖x‖ + ‖x - a‖ := by
        calc ‖a‖ = ‖x - (x - a)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - a‖ := norm_sub_le _ _
      nlinarith [norm_nonneg x, norm_nonneg (x - a)]
    have hpow : (1 + ‖a‖) ^ d ≤ (1 + ‖x‖) ^ d * (1 + ‖x - a‖) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri d
    have h1 : (1 + ‖x‖) ^ (d + p + 1) * ‖φ x‖ ≤ Cφ :=
      one_add_norm_pow_mul_norm_le (d + p + 1) φ x
    have h2 : (1 + ‖x - a‖) ^ d * ‖ψ (x - a)‖ ≤ Cψ :=
      one_add_norm_pow_mul_norm_le d ψ (x - a)
    have hnorm : ‖star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖ = ‖φ x‖ * ‖ψ (x - a)‖ := by
      rw [norm_mul, norm_mul, norm_star, norm_ePhase, one_mul]
    rw [hnorm]
    have hpos : (0 : ℝ) < (1 + ‖x‖) ^ (p + 1) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hsplit : (1 + ‖x‖) ^ (d + p + 1) = (1 + ‖x‖) ^ d * (1 + ‖x‖) ^ (p + 1) := by
      rw [show d + p + 1 = d + (p + 1) by omega, pow_add]
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    calc (1 + ‖a‖) ^ d * (‖φ x‖ * ‖ψ (x - a)‖) * (1 + ‖x‖) ^ (p + 1)
        ≤ (1 + ‖x‖) ^ d * (1 + ‖x - a‖) ^ d * (‖φ x‖ * ‖ψ (x - a)‖) * (1 + ‖x‖) ^ (p + 1) := by
          gcongr
      _ = ((1 + ‖x‖) ^ (d + p + 1) * ‖φ x‖) * ((1 + ‖x - a‖) ^ d * ‖ψ (x - a)‖) := by
          rw [hsplit]; ring
      _ ≤ Cφ * Cψ := mul_le_mul h1 h2 (by positivity) hCφ
      _ ≤ (2 : ℝ) ^ d * (Cφ * Cψ) := le_mul_of_one_le_left (by positivity) h2ge1
      _ = (2 : ℝ) ^ d * Cφ * Cψ := by ring
  have hint_prod : Integrable
      (fun x : RealSpace p ↦ star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))) := by
    have hEq : (fun x : RealSpace p ↦ star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))) =
        ⇑(mulSchwartz (conjSchwartz φ) (modulateSchwartz ξ (translateSchwartz a ψ))) :=
      funext fun x ↦ by simp
    rw [hEq]
    exact SchwartzMap.integrable _
  calc (1 + ‖a‖) ^ d * ‖∫ x : RealSpace p, star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖
      ≤ (1 + ‖a‖) ^ d * ∫ x : RealSpace p, ‖star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫ x : RealSpace p, (1 + ‖a‖) ^ d * ‖star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖ :=
        (integral_const_mul ..).symm
    _ ≤ ∫ x : RealSpace p, (2 : ℝ) ^ d * Cφ * Cψ * ((1 + ‖x‖) ^ (p + 1))⁻¹ :=
        integral_mono (hint_prod.norm.const_mul _)
          ((integrable_inv_one_add_norm_pow p).const_mul _) hpt
    _ = (2 : ℝ) ^ d * Cφ * Cψ * ∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹ :=
        integral_const_mul ..
    _ ≤ (2 : ℝ) ^ (d + p + 1) * (∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹) * Cφ * Cψ := by
        have hI : 0 ≤ ∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹ :=
          integral_nonneg fun _ ↦ by positivity
        have h2 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (d + p + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have : (2 : ℝ) ^ d * (Cφ * Cψ * ∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹) ≤
            (2 : ℝ) ^ (d + p + 1) * (Cφ * Cψ * ∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        linarith

/-- **Frequency decay** of the Fourier transform of a Schwartz function on `RealSpace p`:
for every `d : ℕ` and every `ξ : RealSpace p`,
`(1 + ‖ξ‖)^d * ‖∫ x, e(⟪x, ξ⟫) * h x‖` is bounded by a universal constant times a finite
supremum of Schwartz seminorms of `h`. -/
lemma exists_const_freq_decay {p : ℕ} (d : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (ξ : RealSpace p) (h : 𝓢(RealSpace p, ℂ)),
        (1 + ‖ξ‖) ^ d * ‖∫ x : RealSpace p, ePhase ⟪x, ξ⟫_ℝ * h x‖ ≤
          C * (s.sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)) h := by
  let F : 𝓢(RealSpace p, ℂ) →L[ℂ] 𝓢(RealSpace p, ℂ) := SchwartzMap.fourierTransformCLM ℂ
  have hcont0 : Continuous ((SchwartzMap.seminorm ℝ 0 0).comp (F.restrictScalars ℝ).toLinearMap) :=
    ((schwartz_withSeminorms ℝ (RealSpace p) ℂ).continuous_seminorm (0, 0)).comp F.continuous
  have hcontd : Continuous ((SchwartzMap.seminorm ℝ d 0).comp (F.restrictScalars ℝ).toLinearMap) :=
    ((schwartz_withSeminorms ℝ (RealSpace p) ℂ).continuous_seminorm (d, 0)).comp F.continuous
  obtain ⟨s₀, C₀, _, hC₀⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (RealSpace p) ℂ) _ hcont0
  obtain ⟨sd, Cd, _, hCd⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (RealSpace p) ℂ) _ hcontd
  refine ⟨s₀ ∪ sd, (2 : ℝ) ^ d * ((C₀ : ℝ) + (Cd : ℝ)), by positivity, fun ξ h ↦ ?_⟩
  have hfour : ∫ x : RealSpace p, ePhase ⟪x, ξ⟫_ℝ * h x = (F h) (-ξ) := by
    change ∫ x : RealSpace p, ePhase ⟪x, ξ⟫_ℝ * h x = 𝓕 (h : RealSpace p → ℂ) (-ξ)
    rw [Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_neg_right, neg_neg, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 1
    simp only [ePhase_eq_exp]
    congr 1; push_cast; ring
  rw [hfour]
  have h1 := one_add_norm_pow_mul_norm_le d (F h) (-ξ)
  rw [norm_neg] at h1
  have hb0 : SchwartzMap.seminorm ℝ 0 0 (F h) ≤
      (C₀ : ℝ) * ((s₀ ∪ sd).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)) h := by
    have hle := Seminorm.le_def.mp hC₀ h
    simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, smul_apply,
      NNReal.smul_def, smul_eq_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_left) h) C₀.coe_nonneg)
  have hbd : SchwartzMap.seminorm ℝ d 0 (F h) ≤
      (Cd : ℝ) * ((s₀ ∪ sd).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)) h := by
    have hle := Seminorm.le_def.mp hCd h
    simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, smul_apply,
      NNReal.smul_def, smul_eq_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_right) h) Cd.coe_nonneg)
  calc (1 + ‖ξ‖) ^ d * ‖F h (-ξ)‖
      ≤ (2 : ℝ) ^ d * (SchwartzMap.seminorm ℝ 0 0 (F h) + SchwartzMap.seminorm ℝ d 0 (F h)) := h1
    _ ≤ (2 : ℝ) ^ d * ((C₀ : ℝ) * ((s₀ ∪ sd).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)) h +
          (Cd : ℝ) * ((s₀ ∪ sd).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)) h) := by gcongr
    _ = (2 : ℝ) ^ d * ((C₀ : ℝ) + (Cd : ℝ)) *
          ((s₀ ∪ sd).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)) h := by ring

/-- **Joint phase-space rapid decay** on `RealSpace p`: for any `d : ℕ`, there exist `N : ℕ` and
`K ≥ 0` such that for all `a, ξ : RealSpace p` and `φ, ψ : 𝓢(RealSpace p, ℂ)`,
`(1 + ‖a‖ + ‖ξ‖)^d * ‖∫ x, star(φ x) * e(⟪x, ξ⟫) * ψ(x - a)‖ ≤ K * S_N(φ) * S_N(ψ)`,
where `S_N(φ) = ∑_{i, j ≤ N} seminorm i j φ`. -/
lemma exists_joint_matrixCoeff_bound {p : ℕ} (d : ℕ) :
    ∃ (N : ℕ) (K : ℝ), 0 ≤ K ∧
      ∀ (a ξ : RealSpace p) (φ ψ : 𝓢(RealSpace p, ℂ)),
        (1 + ‖a‖ + ‖ξ‖) ^ d *
            ‖∫ x : RealSpace p, star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖ ≤
          K * (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                SchwartzMap.seminorm ℝ i j φ) *
              (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                SchwartzMap.seminorm ℝ i j ψ) := by
  obtain ⟨s, C, hC, hfreq⟩ := exists_const_freq_decay (p := p) d
  let N : ℕ := max (d + p + 1) (s.sup (fun m ↦ max m.1 m.2))
  let I : ℝ := ∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  let K₁ : ℝ := (2 : ℝ) ^ (d + p + 1) * I * (2 : ℝ) ^ (d + p + 1) * (2 : ℝ) ^ d * 4
  let K₂ : ℝ := C * (2 : ℝ) ^ N
  refine ⟨N, (2 : ℝ) ^ d * (K₁ + K₂), by positivity, fun a ξ φ ψ ↦ ?_⟩
  set Sφ := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), SchwartzMap.seminorm ℝ i j φ
  set Sψ := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), SchwartzMap.seminorm ℝ i j ψ
  have hSφ : 0 ≤ Sφ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have hSψ : 0 ≤ Sψ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have hle_S : ∀ (f : 𝓢(RealSpace p, ℂ)) (i j : ℕ), i ≤ N → j ≤ N →
      SchwartzMap.seminorm ℝ i j f ≤
        ∑ i' ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (N + 1), SchwartzMap.seminorm ℝ i' j' f :=
    fun f i j hi hj ↦ by
      have hinner : SchwartzMap.seminorm ℝ i j f ≤
          ∑ j' ∈ Finset.range (N + 1), SchwartzMap.seminorm ℝ i j' f :=
        Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_range.mpr (by omega))
      exact hinner.trans (Finset.single_le_sum
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
        (Finset.mem_range.mpr (by omega)))
  -- Spatial bound `(1 + ‖a‖)^d * ‖I(a, ξ)‖ ≤ K₁ * Sφ * Sψ`
  have hsp : (1 + ‖a‖) ^ d *
      ‖∫ x : RealSpace p, star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖ ≤ K₁ * Sφ * Sψ := by
    have h0 := pow_one_add_norm_mul_matrixCoeff_le d a ξ φ ψ
    have hφ0 : SchwartzMap.seminorm ℝ 0 0 φ ≤ Sφ := hle_S φ 0 0 (Nat.zero_le N) (Nat.zero_le N)
    have hφd : SchwartzMap.seminorm ℝ (d + p + 1) 0 φ ≤ Sφ :=
      hle_S φ (d + p + 1) 0 (le_max_left _ _) (Nat.zero_le N)
    have hψ0 : SchwartzMap.seminorm ℝ 0 0 ψ ≤ Sψ := hle_S ψ 0 0 (Nat.zero_le N) (Nat.zero_le N)
    have hψd : SchwartzMap.seminorm ℝ d 0 ψ ≤ Sψ :=
      hle_S ψ d 0 (by omega) (Nat.zero_le N)
    calc (1 + ‖a‖) ^ d * ‖∫ x : RealSpace p, star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖
        ≤ (2 : ℝ) ^ (d + p + 1) * I *
            ((2 : ℝ) ^ (d + p + 1) * (2 * Sφ)) * ((2 : ℝ) ^ d * (2 * Sψ)) := by
          refine h0.trans ?_
          gcongr <;> linarith
      _ = K₁ * Sφ * Sψ := by simp only [K₁]; ring
  -- Frequency bound `(1 + ‖ξ‖)^d * ‖I(a, ξ)‖ ≤ K₂ * Sφ * Sψ`
  have hfr : (1 + ‖ξ‖) ^ d *
      ‖∫ x : RealSpace p, star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖ ≤ K₂ * Sφ * Sψ := by
    set h : 𝓢(RealSpace p, ℂ) := mulSchwartz (conjSchwartz φ) (translateSchwartz a ψ)
    have heq : (∫ x : RealSpace p, star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))) =
        ∫ x : RealSpace p, ePhase ⟪x, ξ⟫_ℝ * h x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [h, mulSchwartz_apply, conjSchwartz_apply, translateSchwartz_apply]; ring
    rw [heq]
    have hf := hfreq ξ h
    have hsup : (s.sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)) h ≤ (2 : ℝ) ^ N * Sφ * Sψ := by
      refine Seminorm.finset_sup_apply_le (by positivity) fun m hm ↦ ?_
      have hm1 : m.1 ≤ N :=
        (le_max_left m.1 m.2).trans ((Finset.le_sup (f := fun m' : ℕ × ℕ ↦ max m'.1 m'.2) hm).trans
          (le_max_right _ _))
      have hm2 : m.2 ≤ N :=
        (le_max_right m.1 m.2).trans ((Finset.le_sup (f := fun m' : ℕ × ℕ ↦ max m'.1 m'.2) hm).trans
          (le_max_right _ _))
      have hmul := seminorm_mulSchwartz_le m.1 m.2 (conjSchwartz φ) (translateSchwartz a ψ)
      have hsum_bd : ∑ j ∈ Finset.range (m.2 + 1),
            (m.2.choose j : ℝ) * SchwartzMap.seminorm ℝ m.1 j (conjSchwartz φ) *
              SchwartzMap.seminorm ℝ 0 (m.2 - j) (translateSchwartz a ψ) ≤
          (∑ j ∈ Finset.range (m.2 + 1), (m.2.choose j : ℝ)) * Sφ * Sψ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjle : j ≤ m.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : SchwartzMap.seminorm ℝ m.1 j (conjSchwartz φ) ≤ Sφ :=
          (seminorm_conjSchwartz m.1 j φ).trans (hle_S φ m.1 j hm1 (hjle.trans hm2))
        have h2 : SchwartzMap.seminorm ℝ 0 (m.2 - j) (translateSchwartz a ψ) ≤ Sψ :=
          (seminorm_zero_translateSchwartz_le a (m.2 - j) ψ).trans
            (hle_S ψ 0 (m.2 - j) (Nat.zero_le N) (Nat.sub_le m.2 j |>.trans hm2))
        gcongr
      have hbinom : (∑ j ∈ Finset.range (m.2 + 1), (m.2.choose j : ℝ)) = (2 : ℝ) ^ m.2 := by
        exact_mod_cast Nat.sum_range_choose m.2
      have hpow : (2 : ℝ) ^ m.2 ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hm2
      calc SchwartzMap.seminorm ℝ m.1 m.2 h
          ≤ (∑ j ∈ Finset.range (m.2 + 1), (m.2.choose j : ℝ)) * Sφ * Sψ := hmul.trans hsum_bd
        _ = (2 : ℝ) ^ m.2 * Sφ * Sψ := by rw [hbinom]
        _ ≤ (2 : ℝ) ^ N * Sφ * Sψ := by gcongr
    calc (1 + ‖ξ‖) ^ d * ‖∫ x : RealSpace p, ePhase ⟪x, ξ⟫_ℝ * h x‖
        ≤ C * ((2 : ℝ) ^ N * Sφ * Sψ) := hf.trans (mul_le_mul_of_nonneg_left hsup hC)
      _ = K₂ * Sφ * Sψ := by simp only [K₂]; ring
  -- Combine via `(1 + ‖a‖ + ‖ξ‖)^d ≤ 2^d * ((1 + ‖a‖)^d + (1 + ‖ξ‖)^d)`
  have hcomb : (1 + ‖a‖ + ‖ξ‖) ^ d ≤ (2 : ℝ) ^ d * ((1 + ‖a‖) ^ d + (1 + ‖ξ‖) ^ d) := by
    have hle : 1 + ‖a‖ + ‖ξ‖ ≤ 2 * max (1 + ‖a‖) (1 + ‖ξ‖) := by
      have := le_max_left (1 + ‖a‖) (1 + ‖ξ‖)
      have := le_max_right (1 + ‖a‖) (1 + ‖ξ‖)
      linarith [norm_nonneg a, norm_nonneg ξ]
    calc (1 + ‖a‖ + ‖ξ‖) ^ d ≤ (2 * max (1 + ‖a‖) (1 + ‖ξ‖)) ^ d :=
          pow_le_pow_left₀ (by positivity) hle d
      _ = 2 ^ d * (max (1 + ‖a‖) (1 + ‖ξ‖)) ^ d := mul_pow ..
      _ ≤ 2 ^ d * ((1 + ‖a‖) ^ d + (1 + ‖ξ‖) ^ d) := by
          gcongr
          rcases le_total (1 + ‖a‖) (1 + ‖ξ‖) with h | h
          · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
          · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  calc (1 + ‖a‖ + ‖ξ‖) ^ d * ‖∫ x : RealSpace p, star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖
      ≤ (2 : ℝ) ^ d * ((1 + ‖a‖) ^ d + (1 + ‖ξ‖) ^ d) *
          ‖∫ x : RealSpace p, star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖ :=
        mul_le_mul_of_nonneg_right hcomb (norm_nonneg _)
    _ = (2 : ℝ) ^ d * ((1 + ‖a‖) ^ d *
            ‖∫ x : RealSpace p, star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖ +
          (1 + ‖ξ‖) ^ d *
            ‖∫ x : RealSpace p, star (φ x) * (ePhase ⟪x, ξ⟫_ℝ * ψ (x - a))‖) := by ring
    _ ≤ (2 : ℝ) ^ d * (K₁ * Sφ * Sψ + K₂ * Sφ * Sψ) := by gcongr
    _ = (2 : ℝ) ^ d * (K₁ + K₂) * Sφ * Sψ := by ring

end RealMatrixDecay

/-! ### Section 2: Rapid Decay of Lattice Coefficients and Smooth Algebra Operations -/

section LatticeDecayAndActions

/-- Convert a block lattice vector `Fin (2 * p) ⊕ Fin q → ℤ` to `Fin n → ℤ` along `2p + q = n`. -/
def toFinLat {p q n : ℕ} (h : 2 * p + q = n) (l : Fin (2 * p) ⊕ Fin q → ℤ) : Fin n → ℤ :=
  l ∘ (blockFinEquiv h).symm

/-- Convert `Fin n → ℤ` to a block lattice vector `Fin (2 * p) ⊕ Fin q → ℤ` along `2p + q = n`. -/
def ofFinLat {p q n : ℕ} (h : 2 * p + q = n) (k : Fin n → ℤ) : Fin (2 * p) ⊕ Fin q → ℤ :=
  k ∘ blockFinEquiv h

@[simp] lemma ofFinLat_apply {p q n : ℕ} (h : 2 * p + q = n) (k : Fin n → ℤ)
    (i : Fin (2 * p) ⊕ Fin q) : ofFinLat h k i = k (blockFinEquiv h i) := rfl

@[simp] lemma ofFinLat_toFinLat {p q n : ℕ} (h : 2 * p + q = n)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) : ofFinLat h (toFinLat h l) = l := by
  ext i; simp [ofFinLat, toFinLat]

@[simp] lemma toFinLat_ofFinLat {p q n : ℕ} (h : 2 * p + q = n) (k : Fin n → ℤ) :
    toFinLat h (ofFinLat h k) = k := by
  ext i; simp [ofFinLat, toFinLat]

@[simp] lemma ofFinLat_zero {p q n : ℕ} (h : 2 * p + q = n) :
    ofFinLat h (0 : Fin n → ℤ) = 0 := rfl

@[simp] lemma ofFinLat_add {p q n : ℕ} (h : 2 * p + q = n) (k₁ k₂ : Fin n → ℤ) :
    ofFinLat h (k₁ + k₂) = ofFinLat h k₁ + ofFinLat h k₂ := rfl

@[simp] lemma ofFinLat_neg {p q n : ℕ} (h : 2 * p + q = n) (k : Fin n → ℤ) :
    ofFinLat h (-k) = -ofFinLat h k := rfl

@[simp] lemma ofFinLat_sub {p q n : ℕ} (h : 2 * p + q = n) (k₁ k₂ : Fin n → ℤ) :
    ofFinLat h (k₁ - k₂) = ofFinLat h k₁ - ofFinLat h k₂ := rfl

/-- $\ell^1$-length on the block lattice `Fin (2 * p) ⊕ Fin q → ℤ`. -/
def blockLatLen {p q : ℕ} (l : Fin (2 * p) ⊕ Fin q → ℤ) : ℕ :=
  (∑ i : Fin (2 * p), (l (Sum.inl i)).natAbs) + ∑ j : Fin q, (l (Sum.inr j)).natAbs

lemma blockLatLen_def {p q : ℕ} (l : Fin (2 * p) ⊕ Fin q → ℤ) :
    blockLatLen l =
      (∑ i : Fin (2 * p), (l (Sum.inl i)).natAbs) + ∑ j : Fin q, (l (Sum.inr j)).natAbs := rfl

lemma latLen_toFinLat {p q n : ℕ} (h : 2 * p + q = n) (l : Fin (2 * p) ⊕ Fin q → ℤ) :
    latLen (toFinLat h l) = blockLatLen l := by
  rw [latLen_def, blockLatLen, ← (blockFinEquiv h).sum_comp]
  simp [toFinLat, Fintype.sum_sum_type]

lemma blockLatLen_ofFinLat {p q n : ℕ} (h : 2 * p + q = n) (k : Fin n → ℤ) :
    blockLatLen (ofFinLat h k) = latLen k := by
  rw [← latLen_toFinLat h, toFinLat_ofFinLat]

lemma realSpace_norm_le_sum {p : ℕ} (v : RealSpace p) :
    ‖v‖ ≤ ∑ i : Fin p, |v i| := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin p, ‖v i‖ ^ 2 ≤ (∑ i : Fin p, |v i|) ^ 2 := by
    have hterm : ∀ i : Fin p, ‖v i‖ ^ 2 ≤ |v i| * ∑ j : Fin p, |v j| := fun i ↦ by
      rw [Real.norm_eq_abs, sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j : Fin p ↦ |v j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
    calc ∑ i : Fin p, ‖v i‖ ^ 2
        ≤ ∑ i : Fin p, |v i| * ∑ j : Fin p, |v j| := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin p, |v i|) * (∑ j : Fin p, |v j|) := (Finset.sum_mul ..).symm
      _ = (∑ i : Fin p, |v i|) ^ 2 := (sq _).symm
  exact (Real.sqrt_le_sqrt hsq).trans (by
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)])

/-- The real phase-space norm `‖projReal v‖ + ‖projDualReal v‖` controls the $\ell^1$ norm of the
first `2p` coordinates of `v` up to a constant. -/
lemma sum_natAbs_inl_le_of_invertible {p : ℕ} (M : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)
    (hM : M.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin (2 * p) → ℝ,
      ∑ i : Fin (2 * p), |x i| ≤
        C * (‖(EuclideanSpace.equiv (Fin p) ℝ).symm (fun i ↦ (M *ᵥ x) ⟨i.1, by omega⟩)‖ +
          ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (fun i ↦ (M *ᵥ x) ⟨p + i.1, by omega⟩)‖) := by
  let Minv := M⁻¹
  have hinv : Minv * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  let C : ℝ := 1 + ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |Minv i j|
  have hC : 0 < C := by
    have hnn : 0 ≤ ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |Minv i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨C, hC, fun x ↦ ?_⟩
  set y := M *ᵥ x
  set a : RealSpace p := (EuclideanSpace.equiv (Fin p) ℝ).symm (fun i ↦ y ⟨i.1, by omega⟩)
  set ξ : RealSpace p := (EuclideanSpace.equiv (Fin p) ℝ).symm (fun i ↦ y ⟨p + i.1, by omega⟩)
  have hy_le : ∀ j : Fin (2 * p), |y j| ≤ ‖a‖ + ‖ξ‖ := fun j ↦ by
    by_cases hj : j.1 < p
    · have hEq : y j = a ⟨j.1, hj⟩ := rfl
      rw [hEq]
      exact (PiLp.norm_apply_le a ⟨j.1, hj⟩).trans (le_add_of_nonneg_right (norm_nonneg ξ))
    · have hEq : y j = ξ ⟨j.1 - p, by omega⟩ := by
        change y j = y ⟨p + (j.1 - p), by omega⟩
        congr 1; ext; dsimp only; omega
      rw [hEq]
      exact (PiLp.norm_apply_le ξ ⟨j.1 - p, by omega⟩).trans
        (le_add_of_nonneg_left (norm_nonneg a))
  have hx : ∀ i : Fin (2 * p), x i = ∑ j : Fin (2 * p), Minv i j * y j := fun i ↦ by
    have h1 : (Minv *ᵥ y) i = x i := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    exact h1.symm
  calc ∑ i : Fin (2 * p), |x i|
      ≤ ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |Minv i j| * |y j| :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [hx i]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
    _ ≤ ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |Minv i j| * (‖a‖ + ‖ξ‖) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hy_le j) (abs_nonneg _)
    _ = (∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |Minv i j|) * (‖a‖ + ‖ξ‖) := by
        simp_rw [← Finset.sum_mul]
    _ ≤ C * (‖a‖ + ‖ξ‖) :=
        mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (by positivity)

/-- Uniform lattice-weight upper bound on `1 + blockLatLen l` in terms of `1 + ‖projReal v‖ +
‖projDualReal v‖` and `1 + latLen (l_inr)` for `v = D.embedT *ᵥ castLat l`. -/
lemma one_add_blockLatLen_le_embedT {p q : ℕ} (D : SymplecticFrame p q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l : Fin (2 * p) ⊕ Fin q → ℤ,
      (1 + (blockLatLen l : ℝ)) ≤
        C * (1 + ‖projReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖ +
              ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖) *
            (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := sum_natAbs_inl_le_of_invertible D.T₁₁ D.det_ne_zero
  refine ⟨max 1 C₀, le_max_left _ _, fun l ↦ ?_⟩
  let x : Fin (2 * p) → ℝ := fun i ↦ (l (Sum.inl i) : ℝ)
  have htop : ∀ r : Fin (2 * p),
      (D.embedT *ᵥ SymplecticFrame.castLat l) (Sum.inl r) = (D.T₁₁ *ᵥ x) r := fun r ↦ by
    simp only [SymplecticFrame.embedT_def, PaperLib.Matrix.symplecticPrimalEmbed_def,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      SymplecticFrame.castLat_apply, x]
  have hp1 : projReal (D.embedT *ᵥ SymplecticFrame.castLat l) =
      (EuclideanSpace.equiv (Fin p) ℝ).symm (fun i ↦ (D.T₁₁ *ᵥ x) ⟨i.1, by omega⟩) := by
    ext i; exact htop ⟨i.1, by omega⟩
  have hp2 : projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l) =
      (EuclideanSpace.equiv (Fin p) ℝ).symm (fun i ↦ (D.T₁₁ *ᵥ x) ⟨p + i.1, by omega⟩) := by
    ext i; exact htop ⟨p + i.1, by omega⟩
  have h1 : (∑ i : Fin (2 * p), ((l (Sum.inl i)).natAbs : ℝ)) ≤
      C₀ * (‖projReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖ +
        ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖) := by
    rw [hp1, hp2]
    have heq : (∑ i : Fin (2 * p), ((l (Sum.inl i)).natAbs : ℝ)) =
        ∑ i : Fin (2 * p), |x i| := Finset.sum_congr rfl fun i _ ↦ by
      simp [x, Int.cast_abs]
    rw [heq]; exact hbd x
  set A := ‖projReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖ +
    ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖
  set B := (latLen (fun j ↦ l (Sum.inr j)) : ℝ)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hM1 : 1 ≤ max 1 C₀ := le_max_left _ _
  have hMC : C₀ ≤ max 1 C₀ := le_max_right _ _
  have hblk : (blockLatLen l : ℝ) =
      (∑ i : Fin (2 * p), ((l (Sum.inl i)).natAbs : ℝ)) + B := by
    simp [blockLatLen, B, latLen_def]
  rw [hblk]
  have h1' : (∑ i : Fin (2 * p), ((l (Sum.inl i)).natAbs : ℝ)) ≤ max 1 C₀ * A :=
    h1.trans (mul_le_mul_of_nonneg_right hMC hA)
  have hMA : 1 ≤ max 1 C₀ * (1 + A) := by nlinarith
  have hprod : max 1 C₀ * (1 + A) + B ≤ max 1 C₀ * (1 + A) * (1 + B) := by nlinarith
  have hrew : 1 + ‖projReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖ +
      ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖ = 1 + A := by simp only [A]; ring
  rw [hrew]; nlinarith

/-- Uniform lattice-weight upper bound on `1 + blockLatLen l` for `v = D.embedS *ᵥ castLat l`.
Here `(S l)_1 = S₁₁ l₁ + S₁₂ l₂`, so `‖S₁₁ l₁‖ ≤ ‖(S l)_1‖ + ‖S₁₂‖ |l₂|_1`, which yields a
multiplicative bound `C * (1 + ‖projReal v‖ + ‖projDualReal v‖) * (1 + latLen l_inr)`. -/
lemma one_add_blockLatLen_le_embedS {p q : ℕ} (D : SymplecticFrame p q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l : Fin (2 * p) ⊕ Fin q → ℤ,
      (1 + (blockLatLen l : ℝ)) ≤
        C * (1 + ‖projReal (D.embedS *ᵥ SymplecticFrame.castLat l)‖ +
              ‖projDualReal (D.embedS *ᵥ SymplecticFrame.castLat l)‖) *
            (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ)) := by
  let S₁₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ :=
    -(PaperLib.Matrix.symplecticSplit ℝ p * (D.T₁₁ᵀ)⁻¹)
  let S₁₂ : Matrix (Fin (2 * p)) (Fin q) ℝ :=
    -PaperLib.Matrix.symplecticSplit ℝ p * (D.T₁₁ᵀ)⁻¹ * D.γ.toBlocks₂₁ᵀ
  have hS₁₁_det : S₁₁.det ≠ 0 := by
    simp only [S₁₁, Matrix.det_neg, Matrix.det_mul, PaperLib.Matrix.det_symplecticSplit, one_mul,
      Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv']
    have h1 : (-1 : ℝ) ^ Fintype.card (Fin (2 * p)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_ne_zero h1 (inv_ne_zero D.det_ne_zero)
  let S₁₁inv := S₁₁⁻¹
  have hinv : S₁₁inv * S₁₁ = 1 := Matrix.nonsing_inv_mul S₁₁ (isUnit_iff_ne_zero.mpr hS₁₁_det)
  let K₁ : ℝ := ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |S₁₁inv i j|
  let K₂ : ℝ := ∑ i : Fin (2 * p), ∑ k : Fin q, |(S₁₁inv * S₁₂) i k|
  let C : ℝ := 1 + K₁ + K₂
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hK₂ : 0 ≤ K₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C, by simp only [C]; linarith, fun l ↦ ?_⟩
  let x₁ : Fin (2 * p) → ℝ := fun i ↦ (l (Sum.inl i) : ℝ)
  let x₂ : Fin q → ℝ := fun j ↦ (l (Sum.inr j) : ℝ)
  set y := fun r : Fin (2 * p) ↦ (D.embedS *ᵥ SymplecticFrame.castLat l) (Sum.inl r)
  have hy_eq : y = S₁₁ *ᵥ x₁ + S₁₂ *ᵥ x₂ := by
    ext r
    simp only [y, SymplecticFrame.embedS_def, PaperLib.Matrix.symplecticDualEmbed_def, S₁₁, S₁₂,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, SymplecticFrame.castLat_apply, x₁, x₂, Pi.add_apply,
      Matrix.neg_mul]
  have hx₁ : x₁ = S₁₁inv *ᵥ y - (S₁₁inv * S₁₂) *ᵥ x₂ := by
    rw [hy_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, add_sub_cancel_right]
  set a := projReal (D.embedS *ᵥ SymplecticFrame.castLat l)
  set ξ := projDualReal (D.embedS *ᵥ SymplecticFrame.castLat l)
  have hy_le : ∀ j : Fin (2 * p), |y j| ≤ ‖a‖ + ‖ξ‖ := fun j ↦ by
    by_cases hj : j.1 < p
    · have hEq : y j = a ⟨j.1, hj⟩ := rfl
      rw [hEq]
      exact (PiLp.norm_apply_le a ⟨j.1, hj⟩).trans (le_add_of_nonneg_right (norm_nonneg ξ))
    · have hEq : y j = ξ ⟨j.1 - p, by omega⟩ := by
        change (D.embedS *ᵥ SymplecticFrame.castLat l) (Sum.inl j) =
          (D.embedS *ᵥ SymplecticFrame.castLat l) (Sum.inl ⟨p + (j.1 - p), by omega⟩)
        congr 2; ext; dsimp only; omega
      rw [hEq]
      exact (PiLp.norm_apply_le ξ ⟨j.1 - p, by omega⟩).trans
        (le_add_of_nonneg_left (norm_nonneg a))
  set B := (latLen (fun j ↦ l (Sum.inr j)) : ℝ)
  have hx₂_le : ∀ k : Fin q, |x₂ k| ≤ B := fun k ↦ by
    have hnat : (l (Sum.inr k)).natAbs ≤ latLen (fun j ↦ l (Sum.inr j)) :=
      natAbs_le_latLen (fun j ↦ l (Sum.inr j)) k
    have : |x₂ k| = ((l (Sum.inr k)).natAbs : ℝ) := by simp [x₂, Int.cast_abs]
    rw [this]; exact Nat.cast_le.mpr hnat
  have hx₁_sum : ∑ i : Fin (2 * p), |x₁ i| ≤ K₁ * (‖a‖ + ‖ξ‖) + K₂ * B := by
    calc ∑ i : Fin (2 * p), |x₁ i|
        = ∑ i : Fin (2 * p), |(S₁₁inv *ᵥ y) i - ((S₁₁inv * S₁₂) *ᵥ x₂) i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hx₁]; rfl
      _ ≤ ∑ i : Fin (2 * p), (|(S₁₁inv *ᵥ y) i| + |((S₁₁inv * S₁₂) *ᵥ x₂) i|) :=
          Finset.sum_le_sum fun i _ ↦ abs_sub _ _
      _ = (∑ i : Fin (2 * p), |(S₁₁inv *ᵥ y) i|) +
            ∑ i : Fin (2 * p), |((S₁₁inv * S₁₂) *ᵥ x₂) i| := Finset.sum_add_distrib
      _ ≤ K₁ * (‖a‖ + ‖ξ‖) + K₂ * B := by
          refine add_le_add ?_ ?_
          · calc ∑ i : Fin (2 * p), |(S₁₁inv *ᵥ y) i|
                ≤ ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |S₁₁inv i j| * |y j| :=
                  Finset.sum_le_sum fun i _ ↦ by
                    change |∑ j : Fin (2 * p), S₁₁inv i j * y j| ≤ _
                    exact (Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
              _ ≤ ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |S₁₁inv i j| * (‖a‖ + ‖ξ‖) :=
                  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                    mul_le_mul_of_nonneg_left (hy_le j) (abs_nonneg _)
              _ = K₁ * (‖a‖ + ‖ξ‖) := by simp_rw [← Finset.sum_mul, K₁]
          · calc ∑ i : Fin (2 * p), |((S₁₁inv * S₁₂) *ᵥ x₂) i|
                ≤ ∑ i : Fin (2 * p), ∑ k : Fin q, |(S₁₁inv * S₁₂) i k| * |x₂ k| :=
                  Finset.sum_le_sum fun i _ ↦ by
                    change |∑ k : Fin q, (S₁₁inv * S₁₂) i k * x₂ k| ≤ _
                    exact (Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun k _ ↦ by rw [abs_mul])
              _ ≤ ∑ i : Fin (2 * p), ∑ k : Fin q, |(S₁₁inv * S₁₂) i k| * B :=
                  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
                    mul_le_mul_of_nonneg_left (hx₂_le k) (abs_nonneg _)
              _ = K₂ * B := by simp_rw [← Finset.sum_mul, K₂]
  have hblk : (blockLatLen l : ℝ) = (∑ i : Fin (2 * p), |x₁ i|) + B := by
    simp only [blockLatLen, Nat.cast_add, Nat.cast_sum, B, latLen_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp [x₁, Int.cast_abs]
  rw [hblk]
  have hA : 0 ≤ ‖a‖ + ‖ξ‖ := by positivity
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hrew : 1 + ‖a‖ + ‖ξ‖ = 1 + (‖a‖ + ‖ξ‖) := by ring
  change 1 + ((∑ i : Fin (2 * p), |x₁ i|) + B) ≤ C * (1 + ‖a‖ + ‖ξ‖) * (1 + B)
  rw [hrew]; simp only [C]
  have h1 : 1 + (∑ i : Fin (2 * p), |x₁ i|) + B ≤
      (1 + K₁ + K₂) * (1 + (‖a‖ + ‖ξ‖) + B) := by nlinarith
  have h2 : 1 + (‖a‖ + ‖ξ‖) + B ≤ (1 + (‖a‖ + ‖ξ‖)) * (1 + B) := by nlinarith
  have hCnn : 0 ≤ 1 + K₁ + K₂ := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hCnn
  linarith

/-- Core rapid-decay bound for `l2Inner f (heisenbergOp a ξ m η g)`:
for any `d : ℕ`, there exists a constant `C(f, g, d) ≥ 0` (independent of `a, ξ, m, η`) such that
`(1 + ‖a‖ + ‖ξ‖)^d * (1 + latLen m)^d * ‖l2Inner f (heisenbergOp a ξ m η g)‖ ≤ C`. -/
lemma exists_bound_l2Inner_heisenbergOp {p q : ℕ} (d : ℕ) (f g : Space p q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a ξ : RealSpace p) (m : DiscSpace q) (η : Fin q → ℝ),
        (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d *
            ‖l2Inner f (heisenbergOp a ξ m η g)‖ ≤ C := by
  obtain ⟨N, K, hK, hmat⟩ := exists_joint_matrixCoeff_bound (p := p) d
  let S : 𝓢(RealSpace p, ℂ) → ℝ := fun φ ↦
    ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), SchwartzMap.seminorm ℝ i j φ
  have hS_nn : ∀ φ, 0 ≤ S φ := fun φ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have hrapid_S : ∀ (u : Space p q) (w : ℕ), ∃ M : ℝ, 0 ≤ M ∧ ∀ k : DiscSpace q,
      (1 + (latLen k : ℝ)) ^ w * S (u.slice k) ≤ M := fun u w ↦ by
    choose C_ij hC_ij using fun i j : ℕ ↦ u.rapid w i j
    let M : ℝ := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), max 0 (C_ij i j)
    refine ⟨M, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _, fun k ↦ ?_⟩
    simp only [S, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (hC_ij i j k).trans (le_max_right 0 _)
  obtain ⟨Mf, hMf, hf_bd⟩ := hrapid_S f (d + 2 * q)
  obtain ⟨Mg, hMg, hg_bd⟩ := hrapid_S g d
  have hsum_q : Summable fun k : DiscSpace q ↦ ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ :=
    summable_inv_one_add_latLen_pow q
  let Z : ℝ := ∑' k : DiscSpace q, ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹
  have hZ : 0 ≤ Z := tsum_nonneg fun _ ↦ by positivity
  refine ⟨K * Mf * Mg * Z, by positivity, fun a ξ m η ↦ ?_⟩
  let term : DiscSpace q → ℂ := fun k ↦
    ∫ x : RealSpace p, star (f.slice k x) * ((heisenbergOp a ξ m η g).slice k x)
  have hpt_term : ∀ k : DiscSpace q,
      (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d * ‖term k‖ ≤
        K * Mf * Mg * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ := fun k ↦ by
    have hnorm_eq : ‖term k‖ =
        ‖∫ x : RealSpace p, star (f.slice k x) * (ePhase ⟪x, ξ⟫_ℝ * g.slice (k - m) (x - a))‖ := by
      have hfactor : term k =
          ePhase (∑ j : Fin q, (k j : ℝ) * η j) *
            ∫ x : RealSpace p,
              star (f.slice k x) * (ePhase ⟪x, ξ⟫_ℝ * g.slice (k - m) (x - a)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change star (f.slice k x) * (heisenbergOp a ξ m η g).eval x k = _
        rw [heisenbergOp_eval, ePhase_add]
        change star (f.slice k x) * ((ePhase ⟪x, ξ⟫_ℝ * ePhase (∑ j : Fin q, (k j : ℝ) * η j)) *
          g.slice (k - m) (x - a)) = _
        ring
      rw [hfactor, norm_mul, norm_ePhase, one_mul]
    rw [hnorm_eq]
    have htri : 1 + (latLen m : ℝ) ≤ (1 + (latLen k : ℝ)) * (1 + (latLen (k - m) : ℝ)) := by
      have hm : m = k + (-(k - m)) := by ext j; simp
      have h1 := one_add_latLen_add_le k (-(k - m))
      rw [← hm, latLen_neg] at h1
      exact h1
    have hpow : (1 + (latLen m : ℝ)) ^ d ≤
        (1 + (latLen k : ℝ)) ^ d * (1 + (latLen (k - m) : ℝ)) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri d
    have hpos : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ (2 * q) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hsplit : (1 + (latLen k : ℝ)) ^ (d + 2 * q) =
        (1 + (latLen k : ℝ)) ^ d * (1 + (latLen k : ℝ)) ^ (2 * q) := pow_add ..
    have hmat_k : (1 + ‖a‖ + ‖ξ‖) ^ d *
        ‖∫ x : RealSpace p,
          star (f.slice k x) * (ePhase ⟪x, ξ⟫_ℝ * g.slice (k - m) (x - a))‖ ≤
        K * S (f.slice k) * S (g.slice (k - m)) :=
      hmat a ξ (f.slice k) (g.slice (k - m))
    calc (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d *
            ‖∫ x : RealSpace p, star (f.slice k x) *
              (ePhase ⟪x, ξ⟫_ℝ * g.slice (k - m) (x - a))‖ * (1 + (latLen k : ℝ)) ^ (2 * q)
        = (1 + (latLen m : ℝ)) ^ d * (1 + (latLen k : ℝ)) ^ (2 * q) *
            ((1 + ‖a‖ + ‖ξ‖) ^ d * ‖∫ x : RealSpace p, star (f.slice k x) *
              (ePhase ⟪x, ξ⟫_ℝ * g.slice (k - m) (x - a))‖) := by ring
      _ ≤ (1 + (latLen m : ℝ)) ^ d * (1 + (latLen k : ℝ)) ^ (2 * q) *
            (K * S (f.slice k) * S (g.slice (k - m))) :=
          mul_le_mul_of_nonneg_left hmat_k (by positivity)
      _ ≤ ((1 + (latLen k : ℝ)) ^ d * (1 + (latLen (k - m) : ℝ)) ^ d) *
            (1 + (latLen k : ℝ)) ^ (2 * q) * (K * S (f.slice k) * S (g.slice (k - m))) := by
          have hS1 := hS_nn (f.slice k); have hS2 := hS_nn (g.slice (k - m))
          gcongr
      _ = K * ((1 + (latLen k : ℝ)) ^ (d + 2 * q) * S (f.slice k)) *
            ((1 + (latLen (k - m) : ℝ)) ^ d * S (g.slice (k - m))) := by
          rw [hsplit]; ring
      _ ≤ K * Mf * Mg := by
          have hS1 := hS_nn (f.slice k); have hS2 := hS_nn (g.slice (k - m))
          gcongr
          · exact hf_bd k
          · exact hg_bd (k - m)
  have hwt_pos : (0 : ℝ) < (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d := by positivity
  have hterm_summable : Summable fun k : DiscSpace q ↦ ‖term k‖ := by
    refine (hsum_q.mul_left ((K * Mf * Mg) *
      ((1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d)⁻¹)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have h1 := hpt_term k
    have h2 : ‖term k‖ * ((1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d) ≤
        K * Mf * Mg * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ := by linarith
    have h3 : ‖term k‖ ≤ (K * Mf * Mg * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹) *
        ((1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hwt_pos]; exact h2
    calc ‖term k‖ ≤ (K * Mf * Mg * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹) *
            ((1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d)⁻¹ := h3
      _ = K * Mf * Mg * ((1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d)⁻¹ *
            ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ := by ring
  have hl2_eq : l2Inner f (heisenbergOp a ξ m η g) = ∑' k : DiscSpace q, term k := rfl
  rw [hl2_eq]
  calc (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d * ‖∑' k : DiscSpace q, term k‖
      ≤ (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d * ∑' k : DiscSpace q, ‖term k‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm_summable) hwt_pos.le
    _ = ∑' k : DiscSpace q, (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d * ‖term k‖ :=
        tsum_mul_left.symm
    _ ≤ ∑' k : DiscSpace q, K * Mf * Mg * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ :=
        (hterm_summable.mul_left _).tsum_le_tsum hpt_term (hsum_q.mul_left _)
    _ = K * Mf * Mg * Z := tsum_mul_left

/-- **Rapid decay of `rightInnerCoeff`**: for every `d : ℕ`, there exists `C ≥ 0` such that
`(1 + blockLatLen l)^d * ‖rightInnerCoeff D f g l‖ ≤ C` for all `l ∈ ℤ^{2p} × ℤ^q`. -/
theorem rapid_rightInnerCoeff {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q) (d : ℕ) :
    ∃ C : ℝ, ∀ l : Fin (2 * p) ⊕ Fin q → ℤ,
      (1 + (blockLatLen l : ℝ)) ^ d * ‖rightInnerCoeff D f g l‖ ≤ C := by
  obtain ⟨C₁, hC₁, hlat⟩ := one_add_blockLatLen_le_embedT D
  obtain ⟨C₂, hC₂, hbd⟩ := exists_bound_l2Inner_heisenbergOp d f g
  refine ⟨C₁ ^ d * C₂, fun l ↦ ?_⟩
  have hpow : (1 + (blockLatLen l : ℝ)) ^ d ≤
      C₁ ^ d * ((1 + ‖projReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖ +
          ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖) ^ d *
        (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ)) ^ d) := by
    calc (1 + (blockLatLen l : ℝ)) ^ d
        ≤ (C₁ * (1 + ‖projReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖ +
              ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖) *
            (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ))) ^ d :=
          pow_le_pow_left₀ (by positivity) (hlat l) d
      _ = _ := by rw [mul_pow, mul_pow, mul_assoc]
  have hnorm : ‖rightInnerCoeff D f g l‖ =
      ‖l2Inner f (heisenbergOp (projReal (D.embedT *ᵥ SymplecticFrame.castLat (-l)))
        (projDualReal (D.embedT *ᵥ SymplecticFrame.castLat (-l)))
        (fun j ↦ (-l) (Sum.inr j))
        (projDualDisc (D.embedT *ᵥ SymplecticFrame.castLat (-l))) g)‖ := by
    rw [rightInnerCoeff_def, rightWeyl_def]
    rw [l2Inner_smul_right, norm_mul, norm_ePhase, one_mul]
  have hneg_r : ‖projReal (D.embedT *ᵥ SymplecticFrame.castLat (-l))‖ =
      ‖projReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖ := by
    rw [SymplecticFrame.castLat_neg, Matrix.mulVec_neg, projReal_neg, norm_neg]
  have hneg_dr : ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat (-l))‖ =
      ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖ := by
    rw [SymplecticFrame.castLat_neg, Matrix.mulVec_neg, projDualReal_neg, norm_neg]
  have hneg_d : latLen (fun j ↦ (-l) (Sum.inr j)) = latLen (fun j ↦ l (Sum.inr j)) := by
    have : (fun j ↦ (-l) (Sum.inr j)) = -(fun j ↦ l (Sum.inr j)) := rfl
    rw [this, latLen_neg]
  calc (1 + (blockLatLen l : ℝ)) ^ d * ‖rightInnerCoeff D f g l‖
      ≤ C₁ ^ d * ((1 + ‖projReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖ +
          ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l)‖) ^ d *
          (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ)) ^ d) * ‖rightInnerCoeff D f g l‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = C₁ ^ d * ((1 + ‖projReal (D.embedT *ᵥ SymplecticFrame.castLat (-l))‖ +
          ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat (-l))‖) ^ d *
          (1 + (latLen (fun j ↦ (-l) (Sum.inr j)) : ℝ)) ^ d *
          ‖l2Inner f (heisenbergOp (projReal (D.embedT *ᵥ SymplecticFrame.castLat (-l)))
            (projDualReal (D.embedT *ᵥ SymplecticFrame.castLat (-l)))
            (fun j ↦ (-l) (Sum.inr j))
            (projDualDisc (D.embedT *ᵥ SymplecticFrame.castLat (-l))) g)‖) := by
        rw [hnorm, hneg_r, hneg_dr, hneg_d]; ring
    _ ≤ C₁ ^ d * C₂ := mul_le_mul_of_nonneg_left (hbd _ _ _ _) (by positivity)

/-- **Rapid decay of `leftInnerCoeff`**: for every `d : ℕ`, there exists `C ≥ 0` such that
`(1 + blockLatLen l)^d * ‖leftInnerCoeff D f g l‖ ≤ C` for all `l ∈ ℤ^{2p} × ℤ^q`. -/
theorem rapid_leftInnerCoeff {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q) (d : ℕ) :
    ∃ C : ℝ, ∀ l : Fin (2 * p) ⊕ Fin q → ℤ,
      (1 + (blockLatLen l : ℝ)) ^ d * ‖leftInnerCoeff D f g l‖ ≤ C := by
  obtain ⟨C₁, hC₁, hlat⟩ := one_add_blockLatLen_le_embedS D
  obtain ⟨C₂, hC₂, hbd⟩ := exists_bound_l2Inner_heisenbergOp d g f
  refine ⟨|D.T₁₁.det|⁻¹ * (C₁ ^ d * C₂), fun l ↦ ?_⟩
  have hpow : (1 + (blockLatLen l : ℝ)) ^ d ≤
      C₁ ^ d * ((1 + ‖projReal (D.embedS *ᵥ SymplecticFrame.castLat l)‖ +
          ‖projDualReal (D.embedS *ᵥ SymplecticFrame.castLat l)‖) ^ d *
        (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ)) ^ d) := by
    calc (1 + (blockLatLen l : ℝ)) ^ d
        ≤ (C₁ * (1 + ‖projReal (D.embedS *ᵥ SymplecticFrame.castLat l)‖ +
              ‖projDualReal (D.embedS *ᵥ SymplecticFrame.castLat l)‖) *
            (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ))) ^ d :=
          pow_le_pow_left₀ (by positivity) (hlat l) d
      _ = _ := by rw [mul_pow, mul_pow, mul_assoc]
  have hnorm : ‖leftInnerCoeff D f g l‖ =
      |D.T₁₁.det|⁻¹ *
        ‖l2Inner g (heisenbergOp (-projReal (D.embedS *ᵥ SymplecticFrame.castLat (-l)))
          (-projDualReal (D.embedS *ᵥ SymplecticFrame.castLat (-l)))
          (fun j ↦ -(-l) (Sum.inr j))
          (-projDualDisc (D.embedS *ᵥ SymplecticFrame.castLat (-l))) f)‖ := by
    rw [leftInnerCoeff_def, leftWeyl_def]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), l2Inner_smul_right, norm_mul, norm_ePhase,
      one_mul]
  have hneg_r : ‖-projReal (D.embedS *ᵥ SymplecticFrame.castLat (-l))‖ =
      ‖projReal (D.embedS *ᵥ SymplecticFrame.castLat l)‖ := by
    rw [SymplecticFrame.castLat_neg, Matrix.mulVec_neg, projReal_neg, neg_neg]
  have hneg_dr : ‖-projDualReal (D.embedS *ᵥ SymplecticFrame.castLat (-l))‖ =
      ‖projDualReal (D.embedS *ᵥ SymplecticFrame.castLat l)‖ := by
    rw [SymplecticFrame.castLat_neg, Matrix.mulVec_neg, projDualReal_neg, neg_neg]
  have hneg_d : latLen (fun j ↦ -(-l) (Sum.inr j)) = latLen (fun j ↦ l (Sum.inr j)) := by
    congr 1; ext j; simp
  calc (1 + (blockLatLen l : ℝ)) ^ d * ‖leftInnerCoeff D f g l‖
      ≤ C₁ ^ d * ((1 + ‖projReal (D.embedS *ᵥ SymplecticFrame.castLat l)‖ +
          ‖projDualReal (D.embedS *ᵥ SymplecticFrame.castLat l)‖) ^ d *
          (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ)) ^ d) * ‖leftInnerCoeff D f g l‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = |D.T₁₁.det|⁻¹ * (C₁ ^ d *
          ((1 + ‖-projReal (D.embedS *ᵥ SymplecticFrame.castLat (-l))‖ +
            ‖-projDualReal (D.embedS *ᵥ SymplecticFrame.castLat (-l))‖) ^ d *
          (1 + (latLen (fun j ↦ -(-l) (Sum.inr j)) : ℝ)) ^ d *
          ‖l2Inner g (heisenbergOp (-projReal (D.embedS *ᵥ SymplecticFrame.castLat (-l)))
            (-projDualReal (D.embedS *ᵥ SymplecticFrame.castLat (-l)))
            (fun j ↦ -(-l) (Sum.inr j))
            (-projDualDisc (D.embedS *ᵥ SymplecticFrame.castLat (-l))) f)‖)) := by
        rw [hnorm, hneg_r, hneg_dr, hneg_d]; ring
    _ ≤ |D.T₁₁.det|⁻¹ * (C₁ ^ d * C₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbd _ _ _ _) (by positivity))
          (by positivity)

/-- `Fin n`-indexed primal alternating matrix associated to `D` along `2p + q = n`. -/
def SymplecticFrame.γFin {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q) :
    Matrix (Fin n) (Fin n) ℝ := D.γ.submatrix (blockFinEquiv h).symm (blockFinEquiv h).symm

lemma SymplecticFrame.γFin_def {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q) :
    D.γFin h = D.γ.submatrix (blockFinEquiv h).symm (blockFinEquiv h).symm := rfl

/-- `Fin n`-indexed dual alternating matrix associated to `D` along `2p + q = n`. -/
noncomputable def SymplecticFrame.γDualFin {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) : Matrix (Fin n) (Fin n) ℝ :=
  D.γDual.submatrix (blockFinEquiv h).symm (blockFinEquiv h).symm

lemma SymplecticFrame.isAlt_γFin {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q) :
    (D.γFin h).IsAlternating := D.isAlt.submatrix _

lemma SymplecticFrame.isAlt_γDualFin {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q) :
    (D.γDualFin h).IsAlternating := D.isAlt_γDual.submatrix _

lemma skewForm_γFin {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q) (k₁ k₂ : Fin n → ℤ) :
    skewForm (D.γFin h) k₁ k₂ =
      dotProduct (SymplecticFrame.castLat (ofFinLat h k₁))
        (D.γ *ᵥ SymplecticFrame.castLat (ofFinLat h k₂)) := by
  rw [skewForm_eq_of_isAlternating (D.isAlt_γFin h)]
  simp only [dotProduct, Matrix.mulVec, SymplecticFrame.γFin, Matrix.submatrix_apply,
    SymplecticFrame.castLat_apply, ofFinLat, Function.comp_apply]
  rw [← (blockFinEquiv h).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (blockFinEquiv h).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by simp only [Equiv.symm_apply_apply]; ring

lemma skewForm_γDualFin {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (k₁ k₂ : Fin n → ℤ) :
    skewForm (D.γDualFin h) k₁ k₂ =
      dotProduct (SymplecticFrame.castLat (ofFinLat h k₁))
        (D.γDual *ᵥ SymplecticFrame.castLat (ofFinLat h k₂)) := by
  rw [skewForm_eq_of_isAlternating (D.isAlt_γDualFin h)]
  simp only [dotProduct, Matrix.mulVec, SymplecticFrame.γDualFin, Matrix.submatrix_apply,
    SymplecticFrame.castLat_apply, ofFinLat, Function.comp_apply]
  rw [← (blockFinEquiv h).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (blockFinEquiv h).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by simp only [Equiv.symm_apply_apply]; ring

lemma moyalPhase_γFin {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (k₁ k₂ : Fin n → ℤ) :
    moyalPhase (D.γFin h) k₁ k₂ =
      ePhase (dotProduct (SymplecticFrame.castLat (ofFinLat h k₁))
        (D.γ *ᵥ SymplecticFrame.castLat (ofFinLat h k₂)) / 2) := by
  rw [moyalPhase_def, skewForm_γFin, ePhase_eq_exp]; congr 1; push_cast; ring

lemma moyalPhase_γDualFin {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (k₁ k₂ : Fin n → ℤ) :
    moyalPhase (D.γDualFin h) k₁ k₂ =
      ePhase (dotProduct (SymplecticFrame.castLat (ofFinLat h k₁))
        (D.γDual *ᵥ SymplecticFrame.castLat (ofFinLat h k₂)) / 2) := by
  rw [moyalPhase_def, skewForm_γDualFin, ePhase_eq_exp]; congr 1; push_cast; ring

/-- Right inner product `⟨f, g⟩_{A^∞}` valued in `SmoothTorus n (D.γFin h)`. -/
noncomputable def rightSmoothInner {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g : Space p q) : SmoothTorus n (D.γFin h) :=
  SmoothTorus.ofBound (fun k ↦ rightInnerCoeff D f g (ofFinLat h k)) fun d ↦ by
    obtain ⟨C, hC⟩ := rapid_rightInnerCoeff D f g d
    refine ⟨C, fun k ↦ ?_⟩
    rw [← blockLatLen_ofFinLat h k]
    exact hC (ofFinLat h k)

/-- Left inner product `{}_{B^∞}⟨f, g⟩` valued in `SmoothTorus n (D.γDualFin h)`. -/
noncomputable def leftSmoothInner {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g : Space p q) : SmoothTorus n (D.γDualFin h) :=
  SmoothTorus.ofBound (fun k ↦ leftInnerCoeff D f g (ofFinLat h k)) fun d ↦ by
    obtain ⟨C, hC⟩ := rapid_leftInnerCoeff D f g d
    refine ⟨C, fun k ↦ ?_⟩
    rw [← blockLatLen_ofFinLat h k]
    exact hC (ofFinLat h k)

@[simp] lemma rightSmoothInner_coeff {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g : Space p q) (k : Fin n → ℤ) :
    (rightSmoothInner h D f g).coeff k = rightInnerCoeff D f g (ofFinLat h k) := rfl

@[simp] lemma leftSmoothInner_coeff {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g : Space p q) (k : Fin n → ℤ) :
    (leftSmoothInner h D f g).coeff k = leftInnerCoeff D f g (ofFinLat h k) := rfl

lemma seminorm_const_smul_le {p : ℕ} (a b : ℕ) (c : ℂ) (φ : 𝓢(RealSpace p, ℂ)) :
    SchwartzMap.seminorm ℝ a b (c • φ) ≤ ‖c‖ * SchwartzMap.seminorm ℝ a b φ := by
  refine SchwartzMap.seminorm_le_bound ℝ a b _ (by positivity) fun x ↦ ?_
  have hder : iteratedFDeriv ℝ b (⇑(c • φ)) x = c • iteratedFDeriv ℝ b (⇑φ) x :=
    iteratedFDeriv_const_smul_apply (R := ℂ) ((φ.smooth ⊤).of_le (by simp)).contDiffAt
  rw [hder, norm_smul, ← mul_assoc, mul_comm (‖x‖ ^ a), mul_assoc]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ a b φ x) (norm_nonneg c)

/-- Polynomial seminorm growth of `heisenbergOp a ξ m η f` in `a, ξ, m` (uniformly in `η`). -/
lemma exists_seminorm_heisenbergOp_bound {p q : ℕ} (a₀ b₀ : ℕ) :
    ∃ (C : ℝ), 0 ≤ C ∧
      ∀ (a ξ : RealSpace p) (m k : DiscSpace q) (η : Fin q → ℝ) (f : Space p q),
        SchwartzMap.seminorm ℝ a₀ b₀ ((heisenbergOp a ξ m η f).slice k) ≤
          C * (1 + ‖a‖) ^ a₀ * (1 + ‖ξ‖) ^ b₀ *
            ∑ j ∈ Finset.range (b₀ + 1),
              (SchwartzMap.seminorm ℝ a₀ j (f.slice (k - m)) +
                SchwartzMap.seminorm ℝ 0 j (f.slice (k - m))) := by
  let C : ℝ := (2 : ℝ) ^ a₀ * ((1 + 2 * Real.pi) ^ b₀ * (2 : ℝ) ^ b₀)
  refine ⟨C, by positivity, fun a ξ m k η f ↦ ?_⟩
  have hslice : (heisenbergOp a ξ m η f).slice k =
      ePhase (∑ j : Fin q, (k j : ℝ) * η j) •
        modulateSchwartz ξ (translateSchwartz a (f.slice (k - m))) := rfl
  rw [hslice]
  have h1 : SchwartzMap.seminorm ℝ a₀ b₀
      (ePhase (∑ j : Fin q, (k j : ℝ) * η j) •
        modulateSchwartz ξ (translateSchwartz a (f.slice (k - m)))) ≤
      SchwartzMap.seminorm ℝ a₀ b₀
        (modulateSchwartz ξ (translateSchwartz a (f.slice (k - m)))) := by
    have hsm := seminorm_const_smul_le a₀ b₀ (ePhase (∑ j : Fin q, (k j : ℝ) * η j))
      (modulateSchwartz ξ (translateSchwartz a (f.slice (k - m))))
    simpa [norm_ePhase] using hsm
  have h2 := seminorm_modulateSchwartz_le ξ a₀ b₀ (translateSchwartz a (f.slice (k - m)))
  have h2' : SchwartzMap.seminorm ℝ a₀ b₀
      (modulateSchwartz ξ (translateSchwartz a (f.slice (k - m)))) ≤
      ∑ j ∈ Finset.range (b₀ + 1),
        (b₀.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ (b₀ - j) *
          SchwartzMap.seminorm ℝ a₀ j (translateSchwartz a (f.slice (k - m))) := by
    refine h2.trans_eq ?_
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ b₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : b₀ + 1 - 1 - j = b₀ - j := by omega
    have hsub2 : b₀ - (b₀ - j) = j := Nat.sub_sub_self hjle
    rw [hsub1, hsub2, Nat.choose_symm hjle]
  have h3 : (∑ j ∈ Finset.range (b₀ + 1),
        (b₀.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ (b₀ - j) *
          SchwartzMap.seminorm ℝ a₀ j (translateSchwartz a (f.slice (k - m)))) ≤
      (2 : ℝ) ^ a₀ * (1 + ‖a‖) ^ a₀ * (1 + 2 * Real.pi) ^ b₀ * (1 + ‖ξ‖) ^ b₀ * (2 : ℝ) ^ b₀ *
        ∑ j ∈ Finset.range (b₀ + 1),
          (SchwartzMap.seminorm ℝ a₀ j (f.slice (k - m)) +
            SchwartzMap.seminorm ℝ 0 j (f.slice (k - m))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hch : (b₀.choose j : ℝ) ≤ (2 : ℝ) ^ b₀ := by
      have hnat : b₀.choose j ≤ ∑ r ∈ Finset.range (b₀ + 1), b₀.choose r :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
      rw [Nat.sum_range_choose] at hnat
      exact_mod_cast hnat
    have hxi : (2 * Real.pi * ‖ξ‖) ^ (b₀ - j) ≤ (1 + 2 * Real.pi) ^ b₀ * (1 + ‖ξ‖) ^ b₀ := by
      have h1' : 2 * Real.pi * ‖ξ‖ ≤ (1 + 2 * Real.pi) * (1 + ‖ξ‖) := by
        nlinarith [Real.pi_pos, norm_nonneg ξ]
      calc (2 * Real.pi * ‖ξ‖) ^ (b₀ - j)
          ≤ ((1 + 2 * Real.pi) * (1 + ‖ξ‖)) ^ (b₀ - j) :=
            pow_le_pow_left₀ (by positivity) h1' _
        _ ≤ ((1 + 2 * Real.pi) * (1 + ‖ξ‖)) ^ b₀ :=
            pow_le_pow_right₀ (by nlinarith [Real.pi_pos, norm_nonneg ξ]) (Nat.sub_le b₀ j)
        _ = (1 + 2 * Real.pi) ^ b₀ * (1 + ‖ξ‖) ^ b₀ := mul_pow ..
    have htr := seminorm_translateSchwartz_le a a₀ j (f.slice (k - m))
    calc (b₀.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ (b₀ - j) *
            SchwartzMap.seminorm ℝ a₀ j (translateSchwartz a (f.slice (k - m)))
        ≤ (2 : ℝ) ^ b₀ * ((1 + 2 * Real.pi) ^ b₀ * (1 + ‖ξ‖) ^ b₀) *
            ((2 : ℝ) ^ a₀ * (1 + ‖a‖) ^ a₀ *
              (SchwartzMap.seminorm ℝ a₀ j (f.slice (k - m)) +
                SchwartzMap.seminorm ℝ 0 j (f.slice (k - m)))) := by gcongr
      _ = (2 : ℝ) ^ a₀ * (1 + ‖a‖) ^ a₀ * (1 + 2 * Real.pi) ^ b₀ * (1 + ‖ξ‖) ^ b₀ *
            (2 : ℝ) ^ b₀ *
            (SchwartzMap.seminorm ℝ a₀ j (f.slice (k - m)) +
              SchwartzMap.seminorm ℝ 0 j (f.slice (k - m))) := by ring
  calc SchwartzMap.seminorm ℝ a₀ b₀ ((heisenbergOp a ξ m η f).slice k)
      ≤ SchwartzMap.seminorm ℝ a₀ b₀
          (modulateSchwartz ξ (translateSchwartz a (f.slice (k - m)))) := h1
    _ ≤ _ := h2'.trans h3
    _ = C * (1 + ‖a‖) ^ a₀ * (1 + ‖ξ‖) ^ b₀ *
          ∑ j ∈ Finset.range (b₀ + 1),
            (SchwartzMap.seminorm ℝ a₀ j (f.slice (k - m)) +
              SchwartzMap.seminorm ℝ 0 j (f.slice (k - m))) := by simp only [C]; ring

/-- Helper: given a rapidly decaying sequence `c : (Fin n → ℤ) → ℂ` and a family of functions
`φ : (Fin n → ℤ) → Space p q` with polynomial seminorm growth in `l`, the pointwise sum
`(x, m) ↦ ∑' l, c l * (φ l).eval x m` defines an element of `Space p q`. -/
lemma exists_space_tsum {p q n : ℕ}
    (c : (Fin n → ℤ) → ℂ)
    (hc : ∀ d : ℕ, Summable fun l : Fin n → ℤ ↦ (1 + (latLen l : ℝ)) ^ d * ‖c l‖)
    (φ : (Fin n → ℤ) → Space p q)
    (hφ : ∀ (d a b : ℕ), ∃ (r : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (l : Fin n → ℤ) (m : DiscSpace q),
      (1 + (latLen m : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b ((φ l).slice m) ≤
        K * (1 + (latLen l : ℝ)) ^ r) :
    ∃ F : Space p q, ∀ (x : RealSpace p) (m : DiscSpace q),
      F.eval x m = ∑' l : Fin n → ℤ, c l * (φ l).eval x m := by
  have hderiv_smul : ∀ (m : DiscSpace q) (b : ℕ) (l : Fin n → ℤ) (x : RealSpace p),
      iteratedFDeriv ℝ b (fun y ↦ c l * (φ l).slice m y) x =
        c l • iteratedFDeriv ℝ b (⇑((φ l).slice m)) x := fun m b l x ↦ by
    change iteratedFDeriv ℝ b (c l • ⇑((φ l).slice m)) x = _
    exact iteratedFDeriv_const_smul_apply (R := ℂ)
      ((((φ l).slice m).smooth ⊤).of_le (by simp)).contDiffAt
  have hderiv_bd : ∀ (m : DiscSpace q) (b : ℕ),
      ∃ v : (Fin n → ℤ) → ℝ, Summable v ∧
        ∀ (l : Fin n → ℤ) (x : RealSpace p),
          ‖iteratedFDeriv ℝ b (fun y ↦ c l * (φ l).slice m y) x‖ ≤ v l := fun m b ↦ by
    obtain ⟨r, K, hK, hbd⟩ := hφ 0 0 b
    refine ⟨fun l ↦ K * ((1 + (latLen l : ℝ)) ^ r * ‖c l‖), (hc r).mul_left K, fun l x ↦ ?_⟩
    rw [hderiv_smul m b l x, norm_smul]
    have hle1 : ‖iteratedFDeriv ℝ b (⇑((φ l).slice m)) x‖ ≤
        SchwartzMap.seminorm ℝ 0 b ((φ l).slice m) := by
      simpa using SchwartzMap.le_seminorm ℝ 0 b ((φ l).slice m) x
    have hle2 : SchwartzMap.seminorm ℝ 0 b ((φ l).slice m) ≤ K * (1 + (latLen l : ℝ)) ^ r := by
      simpa using hbd l m
    calc ‖c l‖ * ‖iteratedFDeriv ℝ b (⇑((φ l).slice m)) x‖
        ≤ ‖c l‖ * (K * (1 + (latLen l : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_left (hle1.trans hle2) (norm_nonneg _)
      _ = K * ((1 + (latLen l : ℝ)) ^ r * ‖c l‖) := by ring
  choose v hv_sum hv_bd using hderiv_bd
  have hsmooth_slice : ∀ m : DiscSpace q,
      ContDiff ℝ (⊤ : ℕ∞) (fun x : RealSpace p ↦ ∑' l : Fin n → ℤ, c l * (φ l).slice m x) :=
    fun m ↦ contDiff_tsum (v := v m)
      (fun l ↦ (((φ l).slice m).smooth ⊤).const_smul (c l))
      (fun b _ ↦ hv_sum m b)
      (fun b l x _ ↦ hv_bd m b l x)
  have hiter_slice : ∀ (m : DiscSpace q) (b : ℕ) (x : RealSpace p),
      iteratedFDeriv ℝ b (fun y : RealSpace p ↦ ∑' l : Fin n → ℤ, c l * (φ l).slice m y) x =
        ∑' l : Fin n → ℤ, iteratedFDeriv ℝ b (fun y ↦ c l * (φ l).slice m y) x :=
    fun m b x ↦ iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (v := v m)
      (fun l ↦ (((φ l).slice m).smooth ⊤).const_smul (c l))
      (fun b' _ ↦ hv_sum m b')
      (fun b' l y _ ↦ hv_bd m b' l y) le_top x
  have hdecay_slice : ∀ (d a b : ℕ), ∃ C : ℝ, ∀ (m : DiscSpace q) (x : RealSpace p),
      (1 + (latLen m : ℝ)) ^ d * (‖x‖ ^ a *
        ‖iteratedFDeriv ℝ b (fun y : RealSpace p ↦ ∑' l : Fin n → ℤ, c l * (φ l).slice m y) x‖) ≤
        C := fun d a b ↦ by
    obtain ⟨r, K, hK, hbd⟩ := hφ d a b
    let W : ℝ := ∑' l : Fin n → ℤ, (1 + (latLen l : ℝ)) ^ r * ‖c l‖
    refine ⟨K * W, fun m x ↦ ?_⟩
    rw [hiter_slice m b x]
    have hsumm : Summable fun l : Fin n → ℤ ↦
        ‖iteratedFDeriv ℝ b (fun y ↦ c l * (φ l).slice m y) x‖ :=
      (hv_sum m b).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ hv_bd m b l x)
    have hpt : ∀ l : Fin n → ℤ,
        (1 + (latLen m : ℝ)) ^ d * (‖x‖ ^ a *
          ‖iteratedFDeriv ℝ b (fun y ↦ c l * (φ l).slice m y) x‖) ≤
        K * ((1 + (latLen l : ℝ)) ^ r * ‖c l‖) := fun l ↦ by
      rw [hderiv_smul m b l x, norm_smul]
      calc (1 + (latLen m : ℝ)) ^ d *
            (‖x‖ ^ a * (‖c l‖ * ‖iteratedFDeriv ℝ b (⇑((φ l).slice m)) x‖))
          = ‖c l‖ * ((1 + (latLen m : ℝ)) ^ d *
              (‖x‖ ^ a * ‖iteratedFDeriv ℝ b (⇑((φ l).slice m)) x‖)) := by ring
        _ ≤ ‖c l‖ * ((1 + (latLen m : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b ((φ l).slice m)) := by
            gcongr; exact SchwartzMap.le_seminorm ℝ a b ((φ l).slice m) x
        _ ≤ ‖c l‖ * (K * (1 + (latLen l : ℝ)) ^ r) :=
            mul_le_mul_of_nonneg_left (hbd l m) (norm_nonneg _)
        _ = K * ((1 + (latLen l : ℝ)) ^ r * ‖c l‖) := by ring
    calc (1 + (latLen m : ℝ)) ^ d * (‖x‖ ^ a *
            ‖∑' l : Fin n → ℤ, iteratedFDeriv ℝ b (fun y ↦ c l * (φ l).slice m y) x‖)
        ≤ (1 + (latLen m : ℝ)) ^ d * (‖x‖ ^ a *
            ∑' l : Fin n → ℤ, ‖iteratedFDeriv ℝ b (fun y ↦ c l * (φ l).slice m y) x‖) := by
          gcongr; exact norm_tsum_le_tsum_norm hsumm
      _ = ∑' l : Fin n → ℤ, (1 + (latLen m : ℝ)) ^ d * (‖x‖ ^ a *
            ‖iteratedFDeriv ℝ b (fun y ↦ c l * (φ l).slice m y) x‖) := by
          rw [← tsum_mul_left, ← tsum_mul_left]
      _ ≤ ∑' l : Fin n → ℤ, K * ((1 + (latLen l : ℝ)) ^ r * ‖c l‖) :=
          ((hsumm.mul_left (‖x‖ ^ a)).mul_left ((1 + (latLen m : ℝ)) ^ d)).tsum_le_tsum hpt
            ((hc r).mul_left K)
      _ = K * W := tsum_mul_left
  let sliceF : DiscSpace q → 𝓢(RealSpace p, ℂ) := fun m ↦
    { toFun := fun x ↦ ∑' l : Fin n → ℤ, c l * (φ l).slice m x
      smooth' := hsmooth_slice m
      decay' := fun a b ↦ by
        obtain ⟨C, hC⟩ := hdecay_slice 0 a b
        exact ⟨C, fun x ↦ by simpa using hC m x⟩ }
  let F : Space p q :=
    { slice := sliceF
      rapid := fun d a b ↦ by
        obtain ⟨C, hC⟩ := hdecay_slice d a b
        refine ⟨max 0 C, fun m ↦ ?_⟩
        have hpos : (0 : ℝ) < (1 + (latLen m : ℝ)) ^ d := by positivity
        have hsem : SchwartzMap.seminorm ℝ a b (sliceF m) ≤ max 0 C / (1 + (latLen m : ℝ)) ^ d := by
          refine SchwartzMap.seminorm_le_bound ℝ a b _ (by positivity) fun x ↦ ?_
          rw [le_div_iff₀ hpos, mul_comm]
          exact (hC m x).trans (le_max_right 0 C)
        calc (1 + (latLen m : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b (sliceF m)
            ≤ (1 + (latLen m : ℝ)) ^ d * (max 0 C / (1 + (latLen m : ℝ)) ^ d) :=
              mul_le_mul_of_nonneg_left hsem hpos.le
          _ = max 0 C := mul_div_cancel₀ _ hpos.ne' }
  exact ⟨F, fun _ _ ↦ rfl⟩

/-- Polynomial seminorm growth of `rightWeyl D (ofFinLat h l) f` in `l`. -/
lemma rightWeyl_seminorm_poly_growth {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) (d a₀ b₀ : ℕ) :
    ∃ (r : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (l : Fin n → ℤ) (m : DiscSpace q),
      (1 + (latLen m : ℝ)) ^ d *
          SchwartzMap.seminorm ℝ a₀ b₀ ((rightWeyl D (ofFinLat h l) f).slice m) ≤
        K * (1 + (latLen l : ℝ)) ^ r := by
  obtain ⟨C, hC, hheis⟩ := exists_seminorm_heisenbergOp_bound (p := p) (q := q) a₀ b₀
  let MT : ℝ := 1 + ∑ r : Fin (2 * p) ⊕ Fin q ⊕ Fin q, ∑ c : Fin (2 * p) ⊕ Fin q, |D.embedT r c|
  have hMT_ge : 1 ≤ MT := by
    have hnn : 0 ≤ ∑ r, ∑ c, |D.embedT r c| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simp only [MT]; linarith
  have hnorm_v : ∀ l : Fin n → ℤ,
      ‖projReal (D.embedT *ᵥ SymplecticFrame.castLat (ofFinLat h l))‖ ≤
        (p : ℝ) * MT * (latLen l : ℝ) ∧
      ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat (ofFinLat h l))‖ ≤
        (p : ℝ) * MT * (latLen l : ℝ) := fun l ↦ by
    set v := D.embedT *ᵥ SymplecticFrame.castLat (ofFinLat h l)
    have hv_coord : ∀ r, |v r| ≤ MT * (latLen l : ℝ) := fun r ↦ by
      have h1 : |v r| ≤ ∑ c, |D.embedT r c| * |SymplecticFrame.castLat (ofFinLat h l) c| := by
        change |∑ c, D.embedT r c * SymplecticFrame.castLat (ofFinLat h l) c| ≤ _
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun c _ ↦ by rw [abs_mul])
      have h2 : ∀ c, |SymplecticFrame.castLat (ofFinLat h l) c| ≤ (latLen l : ℝ) := fun c ↦ by
        have : |SymplecticFrame.castLat (ofFinLat h l) c| =
          ((l (blockFinEquiv h c)).natAbs : ℝ) := by
          simp [SymplecticFrame.castLat_apply, ofFinLat, Int.cast_abs]
        rw [this]; exact Nat.cast_le.mpr (natAbs_le_latLen l (blockFinEquiv h c))
      calc |v r| ≤ ∑ c, |D.embedT r c| * (latLen l : ℝ) :=
            h1.trans (Finset.sum_le_sum fun c _ ↦
              mul_le_mul_of_nonneg_left (h2 c) (abs_nonneg _))
        _ = (∑ c, |D.embedT r c|) * (latLen l : ℝ) := (Finset.sum_mul ..).symm
        _ ≤ MT * (latLen l : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have hle : ∑ c, |D.embedT r c| ≤ ∑ r', ∑ c, |D.embedT r' c| :=
              Finset.single_le_sum
                (f := fun r' ↦ ∑ c, |D.embedT r' c|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ r)
            simp only [MT]; linarith
    constructor
    · refine (realSpace_norm_le_sum (projReal v)).trans ?_
      calc ∑ i : Fin p, |projReal v i| ≤ ∑ _i : Fin p, MT * (latLen l : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hv_coord _
        _ = (p : ℝ) * MT * (latLen l : ℝ) := by simp [mul_assoc]
    · refine (realSpace_norm_le_sum (projDualReal v)).trans ?_
      calc ∑ i : Fin p, |projDualReal v i| ≤ ∑ _i : Fin p, MT * (latLen l : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hv_coord _
        _ = (p : ℝ) * MT * (latLen l : ℝ) := by simp [mul_assoc]
  choose C_a hCa using fun j : ℕ ↦ f.rapid d a₀ j
  choose C_0 hC0 using fun j : ℕ ↦ f.rapid d 0 j
  let Mf : ℝ := ∑ j ∈ Finset.range (b₀ + 1), (max 0 (C_a j) + max 0 (C_0 j))
  have hMf : 0 ≤ Mf := Finset.sum_nonneg fun _ _ ↦ by positivity
  let Kbase : ℝ := (1 + (p : ℝ) * MT)
  refine ⟨d + a₀ + b₀, C * Kbase ^ (a₀ + b₀) * Mf, by positivity, fun l m ↦ ?_⟩
  set l' := ofFinLat h l
  set ml : DiscSpace q := fun j ↦ l' (Sum.inr j)
  have hml_le : (latLen ml : ℝ) ≤ (latLen l : ℝ) := by
    have : latLen ml ≤ blockLatLen l' := by simp [blockLatLen, latLen_def, ml]
    rw [blockLatLen_ofFinLat] at this
    exact_mod_cast this
  have htri : (1 + (latLen m : ℝ)) ^ d ≤
      (1 + (latLen (m - ml) : ℝ)) ^ d * (1 + (latLen l : ℝ)) ^ d := by
    have h1 : m = (m - ml) + ml := (sub_add_cancel m ml).symm
    have h2 := one_add_latLen_pow_add_le d (m - ml) ml
    rw [← h1] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity))
  have hrw_sem : SchwartzMap.seminorm ℝ a₀ b₀ ((rightWeyl D l' f).slice m) ≤
      SchwartzMap.seminorm ℝ a₀ b₀
        ((heisenbergOp (projReal (D.embedT *ᵥ SymplecticFrame.castLat l'))
          (projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l')) ml
          (projDualDisc (D.embedT *ᵥ SymplecticFrame.castLat l')) f).slice m) := by
    have hsm := seminorm_const_smul_le a₀ b₀
      (ePhase (-dotProduct (D.embedT *ᵥ SymplecticFrame.castLat l')
        (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
          (D.embedT *ᵥ SymplecticFrame.castLat l')) / 2))
      ((heisenbergOp (projReal (D.embedT *ᵥ SymplecticFrame.castLat l'))
        (projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l')) ml
        (projDualDisc (D.embedT *ᵥ SymplecticFrame.castLat l')) f).slice m)
    simpa [rightWeyl_def, norm_ePhase] using hsm
  have ha_le : 1 + ‖projReal (D.embedT *ᵥ SymplecticFrame.castLat l')‖ ≤ Kbase * (1 +
    (latLen l : ℝ)) := by
    have := (hnorm_v l).1
    have hnn : (0 : ℝ) ≤ latLen l := Nat.cast_nonneg _
    simp only [Kbase]; nlinarith
  have hxi_le : 1 + ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l')‖ ≤
      Kbase * (1 + (latLen l : ℝ)) := by
    have := (hnorm_v l).2
    have hnn : (0 : ℝ) ≤ latLen l := Nat.cast_nonneg _
    simp only [Kbase]; nlinarith
  have hsum_f : (1 + (latLen (m - ml) : ℝ)) ^ d *
      ∑ j ∈ Finset.range (b₀ + 1),
        (SchwartzMap.seminorm ℝ a₀ j (f.slice (m - ml)) +
          SchwartzMap.seminorm ℝ 0 j (f.slice (m - ml))) ≤ Mf := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_add]
    exact add_le_add ((hCa j (m - ml)).trans (le_max_right 0 _))
      ((hC0 j (m - ml)).trans (le_max_right 0 _))
  calc (1 + (latLen m : ℝ)) ^ d * SchwartzMap.seminorm ℝ a₀ b₀ ((rightWeyl D l' f).slice m)
      ≤ (1 + (latLen m : ℝ)) ^ d *
          (C * (1 + ‖projReal (D.embedT *ᵥ SymplecticFrame.castLat l')‖) ^ a₀ *
            (1 + ‖projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l')‖) ^ b₀ *
            ∑ j ∈ Finset.range (b₀ + 1),
              (SchwartzMap.seminorm ℝ a₀ j (f.slice (m - ml)) +
                SchwartzMap.seminorm ℝ 0 j (f.slice (m - ml)))) :=
        mul_le_mul_of_nonneg_left (hrw_sem.trans (hheis _ _ _ _ _ f)) (by positivity)
    _ ≤ (1 + (latLen (m - ml) : ℝ)) ^ d * (1 + (latLen l : ℝ)) ^ d *
          (C * (Kbase * (1 + (latLen l : ℝ))) ^ a₀ * (Kbase * (1 + (latLen l : ℝ))) ^ b₀ *
            ∑ j ∈ Finset.range (b₀ + 1),
              (SchwartzMap.seminorm ℝ a₀ j (f.slice (m - ml)) +
                SchwartzMap.seminorm ℝ 0 j (f.slice (m - ml)))) := by
        gcongr
    _ = C * Kbase ^ (a₀ + b₀) *
          ((1 + (latLen (m - ml) : ℝ)) ^ d *
            ∑ j ∈ Finset.range (b₀ + 1),
              (SchwartzMap.seminorm ℝ a₀ j (f.slice (m - ml)) +
                SchwartzMap.seminorm ℝ 0 j (f.slice (m - ml)))) *
          (1 + (latLen l : ℝ)) ^ (d + a₀ + b₀) := by
        rw [mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring
    _ ≤ C * Kbase ^ (a₀ + b₀) * Mf * (1 + (latLen l : ℝ)) ^ (d + a₀ + b₀) := by
        gcongr

/-- Polynomial seminorm growth of `leftWeyl D (ofFinLat h l) f` in `l`. -/
lemma leftWeyl_seminorm_poly_growth {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) (d a₀ b₀ : ℕ) :
    ∃ (r : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (l : Fin n → ℤ) (m : DiscSpace q),
      (1 + (latLen m : ℝ)) ^ d *
          SchwartzMap.seminorm ℝ a₀ b₀ ((leftWeyl D (ofFinLat h l) f).slice m) ≤
        K * (1 + (latLen l : ℝ)) ^ r := by
  obtain ⟨C, hC, hheis⟩ := exists_seminorm_heisenbergOp_bound (p := p) (q := q) a₀ b₀
  let MS : ℝ := 1 + ∑ r : Fin (2 * p) ⊕ Fin q ⊕ Fin q, ∑ c : Fin (2 * p) ⊕ Fin q, |D.embedS r c|
  have hMS_ge : 1 ≤ MS := by
    have hnn : 0 ≤ ∑ r, ∑ c, |D.embedS r c| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simp only [MS]; linarith
  have hnorm_v : ∀ l : Fin n → ℤ,
      ‖-projReal (D.embedS *ᵥ SymplecticFrame.castLat (ofFinLat h l))‖ ≤
        (p : ℝ) * MS * (latLen l : ℝ) ∧
      ‖-projDualReal (D.embedS *ᵥ SymplecticFrame.castLat (ofFinLat h l))‖ ≤
        (p : ℝ) * MS * (latLen l : ℝ) := fun l ↦ by
    rw [norm_neg, norm_neg]
    set v := D.embedS *ᵥ SymplecticFrame.castLat (ofFinLat h l)
    have hv_coord : ∀ r, |v r| ≤ MS * (latLen l : ℝ) := fun r ↦ by
      have h1 : |v r| ≤ ∑ c, |D.embedS r c| * |SymplecticFrame.castLat (ofFinLat h l) c| := by
        change |∑ c, D.embedS r c * SymplecticFrame.castLat (ofFinLat h l) c| ≤ _
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun c _ ↦ by rw [abs_mul])
      have h2 : ∀ c, |SymplecticFrame.castLat (ofFinLat h l) c| ≤ (latLen l : ℝ) := fun c ↦ by
        have : |SymplecticFrame.castLat (ofFinLat h l) c| =
          ((l (blockFinEquiv h c)).natAbs : ℝ) := by
          simp [SymplecticFrame.castLat_apply, ofFinLat, Int.cast_abs]
        rw [this]; exact Nat.cast_le.mpr (natAbs_le_latLen l (blockFinEquiv h c))
      calc |v r| ≤ ∑ c, |D.embedS r c| * (latLen l : ℝ) :=
            h1.trans (Finset.sum_le_sum fun c _ ↦
              mul_le_mul_of_nonneg_left (h2 c) (abs_nonneg _))
        _ = (∑ c, |D.embedS r c|) * (latLen l : ℝ) := (Finset.sum_mul ..).symm
        _ ≤ MS * (latLen l : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have hle : ∑ c, |D.embedS r c| ≤ ∑ r', ∑ c, |D.embedS r' c| :=
              Finset.single_le_sum
                (f := fun r' ↦ ∑ c, |D.embedS r' c|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ r)
            simp only [MS]; linarith
    constructor
    · refine (realSpace_norm_le_sum (projReal v)).trans ?_
      calc ∑ i : Fin p, |projReal v i| ≤ ∑ _i : Fin p, MS * (latLen l : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hv_coord _
        _ = (p : ℝ) * MS * (latLen l : ℝ) := by simp [mul_assoc]
    · refine (realSpace_norm_le_sum (projDualReal v)).trans ?_
      calc ∑ i : Fin p, |projDualReal v i| ≤ ∑ _i : Fin p, MS * (latLen l : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hv_coord _
        _ = (p : ℝ) * MS * (latLen l : ℝ) := by simp [mul_assoc]
  choose C_a hCa using fun j : ℕ ↦ f.rapid d a₀ j
  choose C_0 hC0 using fun j : ℕ ↦ f.rapid d 0 j
  let Mf : ℝ := ∑ j ∈ Finset.range (b₀ + 1), (max 0 (C_a j) + max 0 (C_0 j))
  have hMf : 0 ≤ Mf := Finset.sum_nonneg fun _ _ ↦ by positivity
  let Kbase : ℝ := (1 + (p : ℝ) * MS)
  refine ⟨d + a₀ + b₀, C * Kbase ^ (a₀ + b₀) * Mf, by positivity, fun l m ↦ ?_⟩
  set l' := ofFinLat h l
  set ml : DiscSpace q := fun j ↦ -l' (Sum.inr j)
  have hml_le : (latLen ml : ℝ) ≤ (latLen l : ℝ) := by
    have : latLen ml ≤ blockLatLen l' := by
      have heq : latLen ml = latLen (fun j ↦ l' (Sum.inr j)) := by
        have : ml = -(fun j ↦ l' (Sum.inr j)) := rfl
        rw [this, latLen_neg]
      rw [heq]; simp [blockLatLen, latLen_def]
    rw [blockLatLen_ofFinLat] at this
    exact_mod_cast this
  have htri : (1 + (latLen m : ℝ)) ^ d ≤
      (1 + (latLen (m - ml) : ℝ)) ^ d * (1 + (latLen l : ℝ)) ^ d := by
    have h1 : m = (m - ml) + ml := (sub_add_cancel m ml).symm
    have h2 := one_add_latLen_pow_add_le d (m - ml) ml
    rw [← h1] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity))
  have hlw_sem : SchwartzMap.seminorm ℝ a₀ b₀ ((leftWeyl D l' f).slice m) ≤
      SchwartzMap.seminorm ℝ a₀ b₀
        ((heisenbergOp (-projReal (D.embedS *ᵥ SymplecticFrame.castLat l'))
          (-projDualReal (D.embedS *ᵥ SymplecticFrame.castLat l')) ml
          (-projDualDisc (D.embedS *ᵥ SymplecticFrame.castLat l')) f).slice m) := by
    have hsm := seminorm_const_smul_le a₀ b₀
      (ePhase (-dotProduct (D.embedS *ᵥ SymplecticFrame.castLat l')
        (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
          (D.embedS *ᵥ SymplecticFrame.castLat l')) / 2))
      ((heisenbergOp (-projReal (D.embedS *ᵥ SymplecticFrame.castLat l'))
        (-projDualReal (D.embedS *ᵥ SymplecticFrame.castLat l')) ml
        (-projDualDisc (D.embedS *ᵥ SymplecticFrame.castLat l')) f).slice m)
    simpa [leftWeyl_def, norm_ePhase] using hsm
  have ha_le : 1 + ‖-projReal (D.embedS *ᵥ SymplecticFrame.castLat l')‖ ≤
      Kbase * (1 + (latLen l : ℝ)) := by
    have := (hnorm_v l).1
    have hnn : (0 : ℝ) ≤ latLen l := Nat.cast_nonneg _
    simp only [Kbase]; nlinarith
  have hxi_le : 1 + ‖-projDualReal (D.embedS *ᵥ SymplecticFrame.castLat l')‖ ≤
      Kbase * (1 + (latLen l : ℝ)) := by
    have := (hnorm_v l).2
    have hnn : (0 : ℝ) ≤ latLen l := Nat.cast_nonneg _
    simp only [Kbase]; nlinarith
  have hsum_f : (1 + (latLen (m - ml) : ℝ)) ^ d *
      ∑ j ∈ Finset.range (b₀ + 1),
        (SchwartzMap.seminorm ℝ a₀ j (f.slice (m - ml)) +
          SchwartzMap.seminorm ℝ 0 j (f.slice (m - ml))) ≤ Mf := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_add]
    exact add_le_add ((hCa j (m - ml)).trans (le_max_right 0 _))
      ((hC0 j (m - ml)).trans (le_max_right 0 _))
  calc (1 + (latLen m : ℝ)) ^ d * SchwartzMap.seminorm ℝ a₀ b₀ ((leftWeyl D l' f).slice m)
      ≤ (1 + (latLen m : ℝ)) ^ d *
          (C * (1 + ‖-projReal (D.embedS *ᵥ SymplecticFrame.castLat l')‖) ^ a₀ *
            (1 + ‖-projDualReal (D.embedS *ᵥ SymplecticFrame.castLat l')‖) ^ b₀ *
            ∑ j ∈ Finset.range (b₀ + 1),
              (SchwartzMap.seminorm ℝ a₀ j (f.slice (m - ml)) +
                SchwartzMap.seminorm ℝ 0 j (f.slice (m - ml)))) :=
        mul_le_mul_of_nonneg_left (hlw_sem.trans (hheis _ _ _ _ _ f)) (by positivity)
    _ ≤ (1 + (latLen (m - ml) : ℝ)) ^ d * (1 + (latLen l : ℝ)) ^ d *
          (C * (Kbase * (1 + (latLen l : ℝ))) ^ a₀ * (Kbase * (1 + (latLen l : ℝ))) ^ b₀ *
            ∑ j ∈ Finset.range (b₀ + 1),
              (SchwartzMap.seminorm ℝ a₀ j (f.slice (m - ml)) +
                SchwartzMap.seminorm ℝ 0 j (f.slice (m - ml)))) := by
        gcongr
    _ = C * Kbase ^ (a₀ + b₀) *
          ((1 + (latLen (m - ml) : ℝ)) ^ d *
            ∑ j ∈ Finset.range (b₀ + 1),
              (SchwartzMap.seminorm ℝ a₀ j (f.slice (m - ml)) +
                SchwartzMap.seminorm ℝ 0 j (f.slice (m - ml)))) *
          (1 + (latLen l : ℝ)) ^ (d + a₀ + b₀) := by
        rw [mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring
    _ ≤ C * Kbase ^ (a₀ + b₀) * Mf * (1 + (latLen l : ℝ)) ^ (d + a₀ + b₀) := by
        gcongr

/-- Right action of `a : SmoothTorus n (D.γFin h)` on `f : Space p q`:
`(rightSmoothAct h D f a)(x, m) = ∑' l, a.coeff l * (rightWeyl D (ofFinLat h l) f)(x, m)`. -/
noncomputable def rightSmoothAct {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) (a : SmoothTorus n (D.γFin h)) : Space p q :=
  (exists_space_tsum a.coeff a.summable_weight (fun l ↦ rightWeyl D (ofFinLat h l) f)
    (rightWeyl_seminorm_poly_growth h D f)).choose

lemma rightSmoothAct_eval {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) (a : SmoothTorus n (D.γFin h)) (x : RealSpace p) (m : DiscSpace q) :
    (rightSmoothAct h D f a).eval x m =
      ∑' l : Fin n → ℤ, a.coeff l * (rightWeyl D (ofFinLat h l) f).eval x m :=
  (exists_space_tsum a.coeff a.summable_weight (fun l ↦ rightWeyl D (ofFinLat h l) f)
    (rightWeyl_seminorm_poly_growth h D f)).choose_spec x m

/-- Left action of `b : SmoothTorus n (D.γDualFin h)` on `f : Space p q`:
`(leftSmoothAct h D b f)(x, m) = ∑' l, b.coeff l * (leftWeyl D (ofFinLat h l) f)(x, m)`. -/
noncomputable def leftSmoothAct {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (b : SmoothTorus n (D.γDualFin h)) (f : Space p q) : Space p q :=
  (exists_space_tsum b.coeff b.summable_weight (fun l ↦ leftWeyl D (ofFinLat h l) f)
    (leftWeyl_seminorm_poly_growth h D f)).choose

lemma leftSmoothAct_eval {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (b : SmoothTorus n (D.γDualFin h)) (f : Space p q) (x : RealSpace p) (m : DiscSpace q) :
    (leftSmoothAct h D b f).eval x m =
      ∑' l : Fin n → ℤ, b.coeff l * (leftWeyl D (ofFinLat h l) f).eval x m :=
  (exists_space_tsum b.coeff b.summable_weight (fun l ↦ leftWeyl D (ofFinLat h l) f)
    (leftWeyl_seminorm_poly_growth h D f)).choose_spec x m

end LatticeDecayAndActions

end RieffelHeisenberg

end CStarAlgebra
