/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SkewOrthogonalPfaffian
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

/-!
# Hermite Volterra Integrals, Tridiagonal Skew-Gram Inverse, and Vandermonde Factorization

This module develops the total and Volterra integrals of the normalized real Hermite functions
`TauCeti.hermiteFunction`, their exact derivative/Volterra two-step recurrences, the exact
even-dimensional (`N = 2 * (m + 1)`) skew-symmetric tridiagonal inverse of the Hermite skew-Gram
matrix `A_∞ = skewGram Set.univ (fun k : Fin N ↦ TauCeti.hermiteFunction k.val)`, and the
Hermite--Vandermonde determinant factorization for weighted Hermite matrices.

## Main declarations

* `ProbabilityTheory.hermitePsiTotal`, `ProbabilityTheory.hermitePsiTotal_odd`,
  `ProbabilityTheory.hermitePsiTotal_one`, `ProbabilityTheory.hermitePsiTotal_zero_pos`,
  `ProbabilityTheory.hermitePsiTotal_even_pos`: total integrals `I_k = ∫ ψ_k`, vanishing for odd
  `k`, and strict positivity for even `k`.
* `ProbabilityTheory.hermitePsiVolterra`,
  `ProbabilityTheory.hermitePsiVolterra_eq_tail_sub_half_total`,
  `ProbabilityTheory.hermitePsiVolterra_sub_eq_setIntegral_Ioc`,
  `ProbabilityTheory.abs_hermitePsiVolterra_le`,
  `ProbabilityTheory.continuous_hermitePsiVolterra`,
  `ProbabilityTheory.hasDerivAt_hermitePsiVolterra`,
  `ProbabilityTheory.integrable_hermiteFunction_mul_volterra`,
  `ProbabilityTheory.tendsto_hermitePsiVolterra_atTop`: the Volterra transform
  `(E ψ_k)(x) = (1 / 2) ∫ realSign (y - x) ψ_k(y) dy`, its tail and interval-difference identities,
  uniform bound, smoothness (`(E ψ_k)' = -ψ_k`), product integrability, and limit at `+∞`.
* `ProbabilityTheory.tendsto_hermiteFunction_atTop`,
  `ProbabilityTheory.tendsto_hermiteFunction_atBot`,
  `ProbabilityTheory.integral_Ioi_deriv_hermiteFunction`,
  `ProbabilityTheory.integral_Ioi_deriv_hermiteFunction_eq`,
  `ProbabilityTheory.integral_Ioc_deriv_hermiteFunction`,
  `ProbabilityTheory.integral_deriv_hermiteFunction`,
  `ProbabilityTheory.sqrt_succ_mul_hermitePsiTotal`,
  `ProbabilityTheory.sqrt_succ_mul_hermitePsiVolterra_sub`: vanishing at `±∞`, FTC identities for
  the Hermite derivative ladder, and exact two-step recurrences for `I_k` and `E ψ_k`.
* `ProbabilityTheory.hermiteTridiagInv`, `ProbabilityTheory.hermiteTridiagInv_apply`,
  `ProbabilityTheory.hermiteTridiagInv_transpose`,
  `ProbabilityTheory.hermiteTridiagInv_mulVec_apply`,
  `ProbabilityTheory.hermiteTridiagInv_mulVec_eq_zero`,
  `ProbabilityTheory.hermiteTridiagInv_mulVec_total`,
  `ProbabilityTheory.hermiteTridiagInv_mulVec_hermiteFunction_of_lt`,
  `ProbabilityTheory.hermiteTridiagInv_mulVec_hermiteFunction_last`,
  `ProbabilityTheory.hermiteTridiagInv_mulVec_volterra_of_lt`,
  `ProbabilityTheory.hermiteTridiagInv_mulVec_volterra_last`,
  `ProbabilityTheory.skewGram_hermiteFunction_univ_apply`,
  `ProbabilityTheory.skewGram_hermiteFunction_univ_mul_tridiagInv`,
  `ProbabilityTheory.hermiteTridiagInv_det_ne_zero`,
  `ProbabilityTheory.hermiteTridiagInv_det_pos`,
  `ProbabilityTheory.skewGram_hermiteFunction_univ_det_pos`: exact skew-symmetric tridiagonal
  inverse `J_N` satisfying `A_∞ * J_N = 1`, `J_N * A_∞ = 1`, and strict positivity of `det J_N`
  and `det A_∞` for even `N = 2 * (m + 1)`.
* `ProbabilityTheory.hermitePolyDetConst`, `ProbabilityTheory.hermitePolyDetConst_pos`,
  `ProbabilityTheory.hermitePolyDetConst_ne_zero`,
  `ProbabilityTheory.det_mul_hermiteFunction_eq`,
  `ProbabilityTheory.det_mul_hermiteFunction_mul_realSign_eq`: Hermite--Vandermonde determinant
  factorizations for weighted Hermite function matrices `w(x_j) ψ_i(x_j)`.

## Source correspondence

standard Lean axioms Hermite Volterra calculus, tridiagonal skew-Gram inverse, and Vandermonde
determinant
infrastructure for the finite-`N` GOE eigenvalue Pfaffian / scalar Fredholm determinant identity.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped Matrix Topology

namespace ProbabilityTheory

/-! ### Total integrals of Hermite functions -/

/-- Total integral `I_k = ∫_{-∞}^∞ ψ_k(x) dx` of the `k`-th normalized Hermite function. -/
def hermitePsiTotal (k : ℕ) : ℝ :=
  ∫ x : ℝ, TauCeti.hermiteFunction k x ∂volume

/-- Definitional expansion of `ProbabilityTheory.hermitePsiTotal`. -/
theorem hermitePsiTotal_def (k : ℕ) :
    hermitePsiTotal k = ∫ x : ℝ, TauCeti.hermiteFunction k x ∂volume := by
  rfl

/-- Odd Hermite functions have zero total integral over `ℝ`. -/
@[simp]
theorem hermitePsiTotal_odd (m : ℕ) : hermitePsiTotal (2 * m + 1) = 0 := by
  rw [hermitePsiTotal_def]
  have hneg :
      ∫ x : ℝ, TauCeti.hermiteFunction (2 * m + 1) (-x) ∂volume =
        ∫ x : ℝ, TauCeti.hermiteFunction (2 * m + 1) x ∂volume :=
    MeasureTheory.integral_neg_eq_self (TauCeti.hermiteFunction (2 * m + 1)) volume
  have hodd :
      ∫ x : ℝ, TauCeti.hermiteFunction (2 * m + 1) (-x) ∂volume =
        -(∫ x : ℝ, TauCeti.hermiteFunction (2 * m + 1) x ∂volume) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [TauCeti.hermiteFunction_neg]
    have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hpow, neg_one_mul]
  linarith

/-- The first Hermite function has zero total integral over `ℝ`. -/
@[simp]
theorem hermitePsiTotal_one : hermitePsiTotal 1 = 0 :=
  hermitePsiTotal_odd 0

/-- The zeroth Hermite function has strictly positive total integral over `ℝ`. -/
theorem hermitePsiTotal_zero_pos : 0 < hermitePsiTotal 0 := by
  rw [hermitePsiTotal_def]
  have hfun : TauCeti.hermiteFunction 0 =
      fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) / Real.sqrt (Real.sqrt Real.pi) := by
    funext x
    rw [TauCeti.hermiteFunction_zero]
    congr 2
    ring
  rw [hfun, MeasureTheory.integral_div, integral_gaussian]
  exact div_pos (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))

/-! ### Volterra integrals of Hermite functions -/

/-- Volterra integral `(E ψ_k)(x) = (1 / 2) ∫_{-∞}^∞ realSign(y - x) ψ_k(y) dy`. -/
def hermitePsiVolterra (k : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y : ℝ, realSign (y - x) * TauCeti.hermiteFunction k y ∂volume

/-- Definitional expansion of `ProbabilityTheory.hermitePsiVolterra`. -/
theorem hermitePsiVolterra_def (k : ℕ) (x : ℝ) :
    hermitePsiVolterra k x =
      (1 / 2 : ℝ) * ∫ y : ℝ, realSign (y - x) * TauCeti.hermiteFunction k y ∂volume := by
  rfl

private lemma integrable_realSign_sub_mul_hermiteFunction (k : ℕ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ realSign (y - x) * TauCeti.hermiteFunction k y) volume := by
  have hint := TauCeti.integrable_hermiteFunction k
  have hmeas : Measurable (fun y : ℝ ↦ realSign (y - x)) :=
    measurable_realSign.comp (measurable_id.sub measurable_const)
  refine hint.norm.mono' (hmeas.aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_right (abs_realSign_le_one (y - x))
    (abs_nonneg (TauCeti.hermiteFunction k y))

/-- Tail decomposition of the Hermite Volterra integral:
`(E ψ_k)(x) = ∫_x^∞ ψ_k(y) dy - (1 / 2) I_k`. -/
theorem hermitePsiVolterra_eq_tail_sub_half_total (k : ℕ) (x : ℝ) :
    hermitePsiVolterra k x =
      (∫ y in Set.Ioi x, TauCeti.hermiteFunction k y ∂volume) -
        (1 / 2 : ℝ) * hermitePsiTotal k := by
  rw [hermitePsiVolterra_def, hermitePsiTotal_def]
  have hint := TauCeti.integrable_hermiteFunction k
  have hint_sgn := integrable_realSign_sub_mul_hermiteFunction k x
  have hunion : (Set.univ : Set ℝ) = Set.Iic x ∪ Set.Ioi x := (Set.Iic_union_Ioi (a := x)).symm
  have hdisj : Disjoint (Set.Iic x) (Set.Ioi x) := Set.Iic_disjoint_Ioi le_rfl
  have hsplit_sgn :
      ∫ y : ℝ, realSign (y - x) * TauCeti.hermiteFunction k y ∂volume =
        (∫ y in Set.Iic x, realSign (y - x) * TauCeti.hermiteFunction k y ∂volume) +
          ∫ y in Set.Ioi x, realSign (y - x) * TauCeti.hermiteFunction k y ∂volume := by
    rw [← MeasureTheory.setIntegral_univ, hunion,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hint_sgn.integrableOn hint_sgn.integrableOn]
  have hleft :
      ∫ y in Set.Iic x, realSign (y - x) * TauCeti.hermiteFunction k y ∂volume =
        -(∫ y in Set.Iic x, TauCeti.hermiteFunction k y ∂volume) := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio, MeasureTheory.integral_Iic_eq_integral_Iio,
      ← MeasureTheory.integral_neg]
    refine setIntegral_congr_fun measurableSet_Iio fun y hy ↦ ?_
    rw [realSign_of_neg (sub_neg.mpr hy)]; ring
  have hright :
      ∫ y in Set.Ioi x, realSign (y - x) * TauCeti.hermiteFunction k y ∂volume =
        ∫ y in Set.Ioi x, TauCeti.hermiteFunction k y ∂volume := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [realSign_of_pos (sub_pos.mpr hy), one_mul]
  have hsplit_tot :
      ∫ y : ℝ, TauCeti.hermiteFunction k y ∂volume =
        (∫ y in Set.Iic x, TauCeti.hermiteFunction k y ∂volume) +
          ∫ y in Set.Ioi x, TauCeti.hermiteFunction k y ∂volume := by
    rw [← MeasureTheory.setIntegral_univ, hunion,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
  rw [hsplit_sgn, hleft, hright, hsplit_tot]; ring

/-- Difference of the Hermite Volterra integral across an ordered interval `u ≤ v`:
`(E ψ_k)(u) - (E ψ_k)(v) = ∫_{u < y ≤ v} ψ_k(y) dy`. -/
theorem hermitePsiVolterra_sub_eq_setIntegral_Ioc (k : ℕ) {u v : ℝ} (huv : u ≤ v) :
    hermitePsiVolterra k u - hermitePsiVolterra k v =
      ∫ y in Set.Ioc u v, TauCeti.hermiteFunction k y ∂volume := by
  rw [hermitePsiVolterra_eq_tail_sub_half_total, hermitePsiVolterra_eq_tail_sub_half_total]
  have hint := TauCeti.integrable_hermiteFunction k
  have hunion : Set.Ioi u = Set.Ioc u v ∪ Set.Ioi v := (Set.Ioc_union_Ioi_eq_Ioi huv).symm
  have hdisj : Disjoint (Set.Ioc u v) (Set.Ioi v) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
  have hadd :
      ∫ y in Set.Ioi u, TauCeti.hermiteFunction k y ∂volume =
        (∫ y in Set.Ioc u v, TauCeti.hermiteFunction k y ∂volume) +
          ∫ y in Set.Ioi v, TauCeti.hermiteFunction k y ∂volume := by
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  linarith

/-- Uniform bound `|(E ψ_k)(x)| ≤ (1 / 2) ∫ |ψ_k(y)| dy`. -/
theorem abs_hermitePsiVolterra_le (k : ℕ) (x : ℝ) :
    |hermitePsiVolterra k x| ≤
      (1 / 2 : ℝ) * ∫ y : ℝ, |TauCeti.hermiteFunction k y| ∂volume := by
  rw [hermitePsiVolterra_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  gcongr
  calc |∫ y : ℝ, realSign (y - x) * TauCeti.hermiteFunction k y ∂volume|
      ≤ ∫ y : ℝ, |realSign (y - x) * TauCeti.hermiteFunction k y| ∂volume :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ y : ℝ, |TauCeti.hermiteFunction k y| ∂volume := by
        have h1 : Integrable (fun y : ℝ ↦ |TauCeti.hermiteFunction k y|) volume :=
          (TauCeti.integrable_hermiteFunction k).abs
        have h2 : Integrable (fun y : ℝ ↦ |realSign (y - x) * TauCeti.hermiteFunction k y|)
            volume := (integrable_realSign_sub_mul_hermiteFunction k x).abs
        refine MeasureTheory.integral_mono h2 h1 fun y ↦ ?_
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_right (abs_realSign_le_one (y - x))
          (abs_nonneg (TauCeti.hermiteFunction k y))

private lemma hermitePsiVolterra_eq_const_sub_intervalIntegral (k : ℕ) (x : ℝ) :
    hermitePsiVolterra k x =
      ((∫ y in Set.Ioi (0 : ℝ), TauCeti.hermiteFunction k y ∂volume) -
          (1 / 2 : ℝ) * hermitePsiTotal k) -
        ∫ y in (0 : ℝ)..x, TauCeti.hermiteFunction k y := by
  rw [hermitePsiVolterra_eq_tail_sub_half_total]
  have hint := TauCeti.integrable_hermiteFunction k
  have htail :
      ∫ y in Set.Ioi x, TauCeti.hermiteFunction k y ∂volume =
        (∫ y in Set.Ioi (0 : ℝ), TauCeti.hermiteFunction k y ∂volume) -
          ∫ y in (0 : ℝ)..x, TauCeti.hermiteFunction k y := by
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx]
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 x ∪ Set.Ioi x :=
        (Set.Ioc_union_Ioi_eq_Ioi hx).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
      have hadd :
          ∫ y in Set.Ioi (0 : ℝ), TauCeti.hermiteFunction k y ∂volume =
            (∫ y in Set.Ioc 0 x, TauCeti.hermiteFunction k y ∂volume) +
              ∫ y in Set.Ioi x, TauCeti.hermiteFunction k y ∂volume := by
        rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
          hint.integrableOn hint.integrableOn]
      linarith
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
      have hunion : Set.Ioi x = Set.Ioc x 0 ∪ Set.Ioi (0 : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi hx).symm
      have hdisj : Disjoint (Set.Ioc x (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
      have hadd :
          ∫ y in Set.Ioi x, TauCeti.hermiteFunction k y ∂volume =
            (∫ y in Set.Ioc x 0, TauCeti.hermiteFunction k y ∂volume) +
              ∫ y in Set.Ioi (0 : ℝ), TauCeti.hermiteFunction k y ∂volume := by
        rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
          hint.integrableOn hint.integrableOn]
      linarith
  rw [htail]; ring

/-- Exact derivative of the Hermite Volterra integral: `(E ψ_k)'(x) = -ψ_k(x)`. -/
theorem hasDerivAt_hermitePsiVolterra (k : ℕ) (x : ℝ) :
    HasDerivAt (hermitePsiVolterra k) (-TauCeti.hermiteFunction k x) x := by
  let c : ℝ := (∫ y in Set.Ioi (0 : ℝ), TauCeti.hermiteFunction k y ∂volume) -
    (1 / 2 : ℝ) * hermitePsiTotal k
  have hfun : hermitePsiVolterra k =
      fun t : ℝ ↦ c - ∫ y in (0 : ℝ)..t, TauCeti.hermiteFunction k y := by
    funext t
    exact hermitePsiVolterra_eq_const_sub_intervalIntegral k t
  rw [hfun]
  have hprim :
      HasDerivAt (fun t : ℝ ↦ ∫ y in (0 : ℝ)..t, TauCeti.hermiteFunction k y)
        (TauCeti.hermiteFunction k x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((TauCeti.integrable_hermiteFunction k).intervalIntegrable)
      ((TauCeti.continuous_hermiteFunction k).stronglyMeasurableAtFilter volume (𝓝 x))
      (TauCeti.continuous_hermiteFunction k).continuousAt
  exact hprim.const_sub c

/-- Continuity of `hermitePsiVolterra k` on `ℝ`. -/
theorem continuous_hermitePsiVolterra (k : ℕ) : Continuous (hermitePsiVolterra k) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hermitePsiVolterra k x).continuousAt

/-- Product integrability of `ψ_i * (E ψ_j)` on `ℝ`. -/
theorem integrable_hermiteFunction_mul_volterra (i j : ℕ) :
    Integrable (fun x ↦ TauCeti.hermiteFunction i x * hermitePsiVolterra j x) volume := by
  let M : ℝ := (1 / 2 : ℝ) * ∫ y : ℝ, |TauCeti.hermiteFunction j y| ∂volume
  have hint_i := TauCeti.integrable_hermiteFunction i
  refine (hint_i.norm.const_mul M).mono' ?_ ?_
  · exact hint_i.aestronglyMeasurable.mul
      (continuous_hermitePsiVolterra j).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (abs_hermitePsiVolterra_le j x) (abs_nonneg _)

/-- Asymptotic limit of the Hermite Volterra integral at `+∞`:
`(E ψ_k)(x) → -(1 / 2) * I_k` as `x → +∞`. -/
theorem tendsto_hermitePsiVolterra_atTop (k : ℕ) :
    Tendsto (hermitePsiVolterra k) atTop (nhds (-(1 / 2 : ℝ) * hermitePsiTotal k)) := by
  have heq : hermitePsiVolterra k =
      fun x : ℝ ↦ (∫ y in Set.Ioi x, TauCeti.hermiteFunction k y ∂volume) -
        (1 / 2 : ℝ) * hermitePsiTotal k := by
    funext x
    exact hermitePsiVolterra_eq_tail_sub_half_total k x
  rw [heq]
  have htail :
      Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioi x, TauCeti.hermiteFunction k y ∂volume) atTop
        (nhds 0) := by
    have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (μ := volume) (TauCeti.integrable_hermiteFunction k).integrableOn tendsto_id
    have hrew : (fun x : ℝ ↦ ∫ y in Set.Ioi x, TauCeti.hermiteFunction k y ∂volume) =
        fun x : ℝ ↦ (∫ y in Set.Ioi (0 : ℝ), TauCeti.hermiteFunction k y ∂volume) -
          ∫ y in (0 : ℝ)..x, TauCeti.hermiteFunction k y := by
      funext x
      have h := hermitePsiVolterra_eq_const_sub_intervalIntegral k x
      rw [hermitePsiVolterra_eq_tail_sub_half_total] at h
      linarith
    rw [hrew]
    simpa [sub_self] using (tendsto_const_nhds (x := ∫ y in Set.Ioi (0 : ℝ),
      TauCeti.hermiteFunction k y ∂volume)).sub h1
  simpa [neg_mul] using htail.sub tendsto_const_nhds

/-- Every normalized Hermite function vanishes at `+∞`. -/
theorem tendsto_hermiteFunction_atTop (k : ℕ) :
    Tendsto (TauCeti.hermiteFunction k) atTop (nhds 0) := by
  rw [← TauCeti.coe_hermiteSchwartzMap k]
  exact (TauCeti.hermiteSchwartzMap k).tendsto_cocompact.mono_left atTop_le_cocompact

/-- Every normalized Hermite function vanishes at `-∞`. -/
theorem tendsto_hermiteFunction_atBot (k : ℕ) :
    Tendsto (TauCeti.hermiteFunction k) atBot (nhds 0) := by
  rw [← TauCeti.coe_hermiteSchwartzMap k]
  exact (TauCeti.hermiteSchwartzMap k).tendsto_cocompact.mono_left atBot_le_cocompact

/-! ### Derivative FTC and two-step recurrences -/

/-- Exact improper FTC for the Hermite derivative ladder on `(x, ∞)`:
`∫_x^∞ (√(k/2) ψ_{k-1} - √((k+1)/2) ψ_{k+1}) = -ψ_k(x)`. -/
theorem integral_Ioi_deriv_hermiteFunction (k : ℕ) (x : ℝ) :
    ∫ y in Set.Ioi x,
        (Real.sqrt ((k : ℝ) / 2) * TauCeti.hermiteFunction (k - 1) y -
          Real.sqrt (((k : ℝ) + 1) / 2) * TauCeti.hermiteFunction (k + 1) y) ∂volume =
      -TauCeti.hermiteFunction k x := by
  have hint :
      IntegrableOn
        (fun y : ℝ ↦ Real.sqrt ((k : ℝ) / 2) * TauCeti.hermiteFunction (k - 1) y -
          Real.sqrt (((k : ℝ) + 1) / 2) * TauCeti.hermiteFunction (k + 1) y)
        (Set.Ioi x) volume :=
    (((TauCeti.integrable_hermiteFunction (k - 1)).const_mul _).sub
      ((TauCeti.integrable_hermiteFunction (k + 1)).const_mul _)).integrableOn
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun y _ ↦ TauCeti.hasDerivAt_hermiteFunction k y) hint (tendsto_hermiteFunction_atTop k)
  linarith

/-- Improper FTC for `deriv (TauCeti.hermiteFunction k)` on `(u, ∞)`:
`∫_u^∞ ψ_k'(y) dy = -ψ_k(u)`. -/
theorem integral_Ioi_deriv_hermiteFunction_eq (k : ℕ) (u : ℝ) :
    ∫ y in Set.Ioi u, deriv (TauCeti.hermiteFunction k) y ∂volume =
      -TauCeti.hermiteFunction k u := by
  have hfun : deriv (TauCeti.hermiteFunction k) =
      fun y : ℝ ↦ Real.sqrt ((k : ℝ) / 2) * TauCeti.hermiteFunction (k - 1) y -
        Real.sqrt (((k : ℝ) + 1) / 2) * TauCeti.hermiteFunction (k + 1) y := by
    funext y
    exact TauCeti.deriv_hermiteFunction k y
  rw [hfun]
  exact integral_Ioi_deriv_hermiteFunction k u

/-- Finite-interval FTC for `deriv (TauCeti.hermiteFunction k)` on `(u, v]` (`u ≤ v`):
`∫_{u < y ≤ v} ψ_k'(y) dy = ψ_k(v) - ψ_k(u)`. -/
theorem integral_Ioc_deriv_hermiteFunction (k : ℕ) {u v : ℝ} (huv : u ≤ v) :
    ∫ y in Set.Ioc u v, deriv (TauCeti.hermiteFunction k) y ∂volume =
      TauCeti.hermiteFunction k v - TauCeti.hermiteFunction k u := by
  have hfun : deriv (TauCeti.hermiteFunction k) =
      fun y : ℝ ↦ Real.sqrt ((k : ℝ) / 2) * TauCeti.hermiteFunction (k - 1) y -
        Real.sqrt (((k : ℝ) + 1) / 2) * TauCeti.hermiteFunction (k + 1) y := by
    funext y
    exact TauCeti.deriv_hermiteFunction k y
  have hint : Integrable (deriv (TauCeti.hermiteFunction k)) volume := by
    rw [hfun]
    exact ((TauCeti.integrable_hermiteFunction (k - 1)).const_mul _).sub
      ((TauCeti.integrable_hermiteFunction (k + 1)).const_mul _)
  have hunion : Set.Ioi u = Set.Ioc u v ∪ Set.Ioi v := (Set.Ioc_union_Ioi_eq_Ioi huv).symm
  have hdisj : Disjoint (Set.Ioc u v) (Set.Ioi v) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
  have hadd :
      ∫ y in Set.Ioi u, deriv (TauCeti.hermiteFunction k) y ∂volume =
        (∫ y in Set.Ioc u v, deriv (TauCeti.hermiteFunction k) y ∂volume) +
          ∫ y in Set.Ioi v, deriv (TauCeti.hermiteFunction k) y ∂volume := by
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  rw [integral_Ioi_deriv_hermiteFunction_eq, integral_Ioi_deriv_hermiteFunction_eq] at hadd
  linarith

/-- Full-line integral of the Hermite derivative ladder vanishes:
`∫_{-∞}^∞ (√(k/2) ψ_{k-1} - √((k+1)/2) ψ_{k+1}) = 0`. -/
theorem integral_deriv_hermiteFunction (k : ℕ) :
    ∫ y : ℝ,
        (Real.sqrt ((k : ℝ) / 2) * TauCeti.hermiteFunction (k - 1) y -
          Real.sqrt (((k : ℝ) + 1) / 2) * TauCeti.hermiteFunction (k + 1) y) ∂volume = 0 := by
  have hint :
      Integrable
        (fun y : ℝ ↦ Real.sqrt ((k : ℝ) / 2) * TauCeti.hermiteFunction (k - 1) y -
          Real.sqrt (((k : ℝ) + 1) / 2) * TauCeti.hermiteFunction (k + 1) y) volume :=
    ((TauCeti.integrable_hermiteFunction (k - 1)).const_mul _).sub
      ((TauCeti.integrable_hermiteFunction (k + 1)).const_mul _)
  have hres := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (fun y ↦ TauCeti.hasDerivAt_hermiteFunction k y) hint
    (tendsto_hermiteFunction_atBot k) (tendsto_hermiteFunction_atTop k)
  linarith

/-- Two-step recurrence for Hermite total integrals:
`√((k + 1) / 2) I_{k + 1} = √(k / 2) I_{k - 1}`. -/
theorem sqrt_succ_mul_hermitePsiTotal (k : ℕ) :
    Real.sqrt (((k : ℝ) + 1) / 2) * hermitePsiTotal (k + 1) =
      Real.sqrt ((k : ℝ) / 2) * hermitePsiTotal (k - 1) := by
  have h0 := integral_deriv_hermiteFunction k
  have h1 := (TauCeti.integrable_hermiteFunction (k - 1)).const_mul (Real.sqrt ((k : ℝ) / 2))
  have h2 := (TauCeti.integrable_hermiteFunction (k + 1)).const_mul
    (Real.sqrt (((k : ℝ) + 1) / 2))
  rw [MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at h0
  rw [hermitePsiTotal_def, hermitePsiTotal_def]
  linarith

/-- Every even Hermite function has strictly positive total integral over `ℝ`. -/
theorem hermitePsiTotal_even_pos (m : ℕ) : 0 < hermitePsiTotal (2 * m) := by
  induction m with
  | zero => simpa using hermitePsiTotal_zero_pos
  | succ m ih =>
      have hrec := sqrt_succ_mul_hermitePsiTotal (2 * m + 1)
      have hidx1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      have hidx2 : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hidx1, hidx2] at hrec
      have hpos1 : 0 < Real.sqrt ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have hpos2 : 0 < Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have hprod : 0 < Real.sqrt ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) *
          hermitePsiTotal (2 * (m + 1)) := by
        rw [hrec]
        exact mul_pos hpos2 ih
      exact pos_of_mul_pos_right hprod hpos1.le

/-- Two-step recurrence for Hermite Volterra integrals:
`√((k + 1) / 2) (E ψ_{k + 1})(x) - √(k / 2) (E ψ_{k - 1})(x) = ψ_k(x)`. -/
theorem sqrt_succ_mul_hermitePsiVolterra_sub (k : ℕ) (x : ℝ) :
    Real.sqrt (((k : ℝ) + 1) / 2) * hermitePsiVolterra (k + 1) x -
        Real.sqrt ((k : ℝ) / 2) * hermitePsiVolterra (k - 1) x =
      TauCeti.hermiteFunction k x := by
  rw [hermitePsiVolterra_eq_tail_sub_half_total (k + 1) x,
    hermitePsiVolterra_eq_tail_sub_half_total (k - 1) x]
  have htot := sqrt_succ_mul_hermitePsiTotal k
  have hftc := integral_Ioi_deriv_hermiteFunction k x
  have h1 := ((TauCeti.integrable_hermiteFunction (k - 1)).const_mul
    (Real.sqrt ((k : ℝ) / 2))).integrableOn (s := Set.Ioi x)
  have h2 := ((TauCeti.integrable_hermiteFunction (k + 1)).const_mul
    (Real.sqrt (((k : ℝ) + 1) / 2))).integrableOn (s := Set.Ioi x)
  rw [MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hftc
  linarith

/-! ### Exact skew-symmetric tridiagonal inverse of the Hermite skew-Gram matrix -/

/-- Exact skew-symmetric tridiagonal inverse `J_N` of the Hermite skew-Gram matrix `A_∞`:
`(J_N)_{j, k} = -√((j + 1) / 2)` if `k = j + 1`, `+√(j / 2)` if `j = k + 1`, and `0`
otherwise. -/
def hermiteTridiagInv (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦
    if k.val = j.val + 1 then -Real.sqrt (((j.val : ℝ) + 1) / 2)
    else if j.val = k.val + 1 then Real.sqrt ((j.val : ℝ) / 2)
    else 0

/-- Definitional expansion of `ProbabilityTheory.hermiteTridiagInv`. -/
theorem hermiteTridiagInv_def (N : ℕ) :
    hermiteTridiagInv N = Matrix.of fun j k : Fin N ↦
      if k.val = j.val + 1 then -Real.sqrt (((j.val : ℝ) + 1) / 2)
      else if j.val = k.val + 1 then Real.sqrt ((j.val : ℝ) / 2)
      else 0 := by
  rfl

/-- Entry evaluation lemma for `ProbabilityTheory.hermiteTridiagInv`. -/
@[simp]
theorem hermiteTridiagInv_apply (N : ℕ) (j k : Fin N) :
    hermiteTridiagInv N j k =
      if k.val = j.val + 1 then -Real.sqrt (((j.val : ℝ) + 1) / 2)
      else if j.val = k.val + 1 then Real.sqrt ((j.val : ℝ) / 2)
      else 0 := by
  rfl

/-- `hermiteTridiagInv N` is skew-symmetric: `J_Nᵀ = -J_N`. -/
theorem hermiteTridiagInv_transpose (N : ℕ) :
    (hermiteTridiagInv N)ᵀ = -hermiteTridiagInv N := by
  ext j k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, hermiteTridiagInv_apply]
  by_cases h1 : j.val = k.val + 1
  · have h2 : k.val ≠ j.val + 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h h1).elim, h1]
    push_cast
    rfl
  · by_cases h2 : k.val = j.val + 1
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
        ite_eq_left_iff.mpr fun h ↦ (h h2).elim, h2, neg_neg]
      push_cast
      rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
        neg_zero]

/-- Explicit coordinate formula for `(hermiteTridiagInv N).mulVec v`. -/
theorem hermiteTridiagInv_mulVec_apply (N : ℕ) (v : Fin N → ℝ) (j : Fin N) :
    (hermiteTridiagInv N).mulVec v j =
      (if h : 0 < j.val then Real.sqrt ((j.val : ℝ) / 2) * v ⟨j.val - 1, by omega⟩ else 0) -
      (if h : j.val + 1 < N then
        Real.sqrt (((j.val : ℝ) + 1) / 2) * v ⟨j.val + 1, h⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      ∑ k : Fin N, hermiteTridiagInv N j k * v k =
        (∑ k : Fin N, if j.val = k.val + 1 then Real.sqrt ((j.val : ℝ) / 2) * v k else 0) -
        (∑ k : Fin N, if k.val = j.val + 1 then
          Real.sqrt (((j.val : ℝ) + 1) / 2) * v k else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hermiteTridiagInv_apply]
    split_ifs with h1 h2
    · omega
    · ring
    · ring
    · ring
  rw [hsum]
  congr 1
  · by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hj]
      · intro k _ hk
        have hne : j.val ≠ k.val + 1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : j.val ≠ k.val + 1 := by omega
      simp [hne]
  · by_cases hj : j.val + 1 < N
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
      · simp
      · intro k _ hk
        have hne : k.val ≠ j.val + 1 := fun h ↦ hk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.val ≠ j.val + 1 := by omega
      simp [hne]

private lemma sqrt_half_pos_ne_zero {n : ℕ} (hn : 0 < n) :
    Real.sqrt ((n : ℝ) / 2) ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma sqrt_succ_half_ne_zero (n : ℕ) :
    Real.sqrt (((n : ℝ) + 1) / 2) ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

/-- For even `N = 2 * (m + 1)`, `hermiteTridiagInv N` has trivial kernel:
`J_N *ᵥ v = 0 → v = 0`. -/
theorem hermiteTridiagInv_mulVec_eq_zero (m : ℕ) {v : Fin (2 * (m + 1)) → ℝ}
    (hv : (hermiteTridiagInv (2 * (m + 1))).mulVec v = 0) : v = 0 := by
  let N := 2 * (m + 1)
  have hodd : ∀ r : ℕ, ∀ hr : 2 * r + 1 < N, v ⟨2 * r + 1, hr⟩ = 0 := by
    intro r
    induction r with
    | zero =>
        intro hr
        have h0 := congr_fun hv ⟨0, by omega⟩
        rw [hermiteTridiagInv_mulVec_apply] at h0
        have hr' : 0 + 1 < 2 * (m + 1) := by omega
        simp only [Nat.not_lt_zero, hr', ↓reduceDIte, zero_sub, neg_eq_zero,
          Pi.zero_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_left (sqrt_succ_half_ne_zero 0)
    | succ r ih =>
        intro hr
        have hrow := congr_fun hv ⟨2 * r + 2, by omega⟩
        rw [hermiteTridiagInv_mulVec_apply] at hrow
        have hlt1 : 2 * r + 2 + 1 < 2 * (m + 1) := by dsimp [N] at hr; omega
        have hpos1 : 0 < 2 * r + 2 := by omega
        simp only [hpos1, hlt1, ↓reduceDIte, Pi.zero_apply] at hrow
        have hprev : v ⟨2 * r + 2 - 1, by omega⟩ = 0 := ih (by omega)
        rw [hprev, mul_zero, zero_sub, neg_eq_zero] at hrow
        have hres := (mul_eq_zero.mp hrow).resolve_left (sqrt_succ_half_ne_zero (2 * r + 2))
        have hidx : (⟨2 * r + 2 + 1, hlt1⟩ : Fin N) = ⟨2 * (r + 1) + 1, hr⟩ :=
          Fin.ext (show 2 * r + 2 + 1 = 2 * (r + 1) + 1 by omega)
        rwa [hidx] at hres
  have heven : ∀ r : ℕ, ∀ hr : 2 * r < N, v ⟨2 * r, hr⟩ = 0 := by
    intro r
    have hdown : ∀ k : ℕ, k ≤ m → v ⟨2 * (m - k), by omega⟩ = 0 := by
      intro k
      induction k with
      | zero =>
          intro _
          have hrow := congr_fun hv ⟨N - 1, by dsimp [N]; omega⟩
          rw [hermiteTridiagInv_mulVec_apply] at hrow
          have hnot : ¬ (N - 1 + 1 < 2 * (m + 1)) := by dsimp [N]; omega
          have hpos : 0 < N - 1 := by dsimp [N]; omega
          simp only [hpos, hnot, ↓reduceDIte, sub_zero, Pi.zero_apply] at hrow
          have hres := (mul_eq_zero.mp hrow).resolve_left
            (sqrt_half_pos_ne_zero (by dsimp [N]; omega))
          have hidx : (⟨N - 1 - 1, by dsimp [N]; omega⟩ : Fin N) =
              ⟨2 * (m - 0), by dsimp [N]; omega⟩ := Fin.ext (by dsimp [N]; omega)
          rwa [hidx] at hres
      | succ k ih =>
          intro hkm
          have hlt0 : 2 * (m - k) - 1 < 2 * (m + 1) := by omega
          have hrow := congr_fun hv ⟨2 * (m - k) - 1, hlt0⟩
          rw [hermiteTridiagInv_mulVec_apply] at hrow
          have hlt1 : 2 * (m - k) - 1 + 1 < 2 * (m + 1) := by omega
          have hpos1 : 0 < 2 * (m - k) - 1 := by omega
          simp only [hpos1, hlt1, ↓reduceDIte, Pi.zero_apply] at hrow
          have hnext : v ⟨2 * (m - k) - 1 + 1, hlt1⟩ = 0 := by
            have hidx : (⟨2 * (m - k) - 1 + 1, hlt1⟩ : Fin N) =
                ⟨2 * (m - k), by dsimp [N]; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]; exact ih (by omega)
          rw [hnext, mul_zero, sub_zero] at hrow
          have hres := (mul_eq_zero.mp hrow).resolve_left (sqrt_half_pos_ne_zero hpos1)
          have hidx : (⟨2 * (m - k) - 1 - 1, by omega⟩ : Fin N) =
              ⟨2 * (m - (k + 1)), by dsimp [N]; omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hidx] at hres
    intro hr
    have hrm : r ≤ m := by dsimp [N] at hr; omega
    have hres := hdown (m - r) (Nat.sub_le m r)
    have hidx : (⟨2 * (m - (m - r)), by dsimp [N]; omega⟩ : Fin N) = ⟨2 * r, hr⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at hres
  ext i
  simp only [Pi.zero_apply]
  rcases Nat.even_or_odd' i.val with ⟨r, hr | hr⟩
  · have hidx : i = ⟨2 * r, by omega⟩ := Fin.ext hr
    rw [hidx]; exact heven r (by omega)
  · have hidx : i = ⟨2 * r + 1, by omega⟩ := Fin.ext hr
    rw [hidx]; exact hodd r (by omega)

/-- Action of `hermiteTridiagInv N` on the vector of Hermite total integrals `I_k`: all entries
except the last vanish, and the last entry equals `√((N - 1) / 2) * I_{N - 2}`. -/
theorem hermiteTridiagInv_mulVec_total (m : ℕ) :
    let N := 2 * (m + 1)
    (hermiteTridiagInv N).mulVec (fun k : Fin N ↦ hermitePsiTotal k.val) =
      (Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * hermitePsiTotal (N - 2)) •
        Pi.single ⟨N - 1, by omega⟩ (1 : ℝ) := by
  intro N
  ext j
  rw [hermiteTridiagInv_mulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hj : j.val + 1 < N
  · have hne : j ≠ ⟨N - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hj, hne, ↓reduceDIte, ↓reduceIte, mul_zero]
    have hrec := sqrt_succ_mul_hermitePsiTotal j.val
    by_cases hj0 : 0 < j.val
    · simp only [hj0, ↓reduceDIte]
      linarith
    · have hjeq : j.val = 0 := by omega
      simp only [hj0, ↓reduceDIte, zero_sub, neg_eq_zero]
      rw [hjeq, Nat.cast_zero, zero_add, hermitePsiTotal_one, mul_zero]
  · have hjeq : j = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp [N]; omega)
    have hpos : 0 < N - 1 := by dsimp [N]; omega
    have hnot : ¬ (N - 1 + 1 < N) := by dsimp [N]; omega
    simp only [hjeq, hpos, hnot, ↓reduceDIte, ↓reduceIte, sub_zero, mul_one]
    have hsub : N - 1 - 1 = N - 2 := by omega
    rw [hsub]

/-- Action of `hermiteTridiagInv N` on the vector `k ↦ ψ_k(x)` at every non-terminal index
`j + 1 < N` reproduces the derivative `deriv (TauCeti.hermiteFunction j.val) x`. -/
theorem hermiteTridiagInv_mulVec_hermiteFunction_of_lt {N : ℕ} (j : Fin N) (hj : j.val + 1 < N)
    (x : ℝ) :
    (hermiteTridiagInv N).mulVec (fun k : Fin N ↦ TauCeti.hermiteFunction k.val x) j =
      deriv (TauCeti.hermiteFunction j.val) x := by
  rw [hermiteTridiagInv_mulVec_apply, TauCeti.deriv_hermiteFunction]
  simp only [hj, ↓reduceDIte]
  by_cases hj0 : 0 < j.val
  · simp only [hj0, ↓reduceDIte]
  · have hjeq : j.val = 0 := by omega
    simp only [hj0, ↓reduceDIte]
    simp only [hjeq, Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul]

private lemma hermiteTridiagInv_mulVec_last_eq {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) :
    (hermiteTridiagInv N).mulVec (fun k : Fin N ↦ f k.val) ⟨N - 1, by omega⟩ =
      Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * f (N - 2) := by
  rw [hermiteTridiagInv_mulVec_apply]
  have hnot : ¬ (N - 1 + 1 < N) := by omega
  simp only [hnot, ↓reduceDIte, sub_zero]
  by_cases hpos : 0 < N - 1
  · simp only [hpos, ↓reduceDIte]
    have hsub : N - 1 - 1 = N - 2 := by omega
    rw [hsub]
  · have hNeq : N - 1 = 0 := by omega
    rw [dite_eq_right fun h ↦ (hpos h).elim, hNeq, Nat.cast_zero, zero_div,
      Real.sqrt_zero, zero_mul]

/-- Action of `hermiteTridiagInv N` on the vector `k ↦ ψ_k(x)` at the terminal index `N - 1`
(for `1 ≤ N`) equals `√((N - 1) / 2) * ψ_{N - 2}(x)`. -/
theorem hermiteTridiagInv_mulVec_hermiteFunction_last {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    (hermiteTridiagInv N).mulVec (fun k : Fin N ↦ TauCeti.hermiteFunction k.val x)
        ⟨N - 1, by omega⟩ =
      Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (N - 2) x :=
  hermiteTridiagInv_mulVec_last_eq hN (fun k ↦ TauCeti.hermiteFunction k x)

/-- Action of `hermiteTridiagInv N` on the Volterra vector `k ↦ (E ψ_k)(x)` at every non-terminal
index `j + 1 < N` equals `-ψ_j(x)`. -/
theorem hermiteTridiagInv_mulVec_volterra_of_lt {N : ℕ} (j : Fin N) (hj : j.val + 1 < N)
    (x : ℝ) :
    (hermiteTridiagInv N).mulVec (fun k : Fin N ↦ hermitePsiVolterra k.val x) j =
      -TauCeti.hermiteFunction j.val x := by
  rw [hermiteTridiagInv_mulVec_apply]
  simp only [hj, ↓reduceDIte]
  have hrec := sqrt_succ_mul_hermitePsiVolterra_sub j.val x
  by_cases hj0 : 0 < j.val
  · simp only [hj0, ↓reduceDIte]
    linarith
  · have hjeq : j.val = 0 := by omega
    rw [dite_eq_right fun h ↦ (hj0 h).elim]
    simp only [hjeq, Nat.cast_zero]
    rw [hjeq, Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul, sub_zero] at hrec
    linarith

/-- Action of `hermiteTridiagInv N` on the Volterra vector `k ↦ (E ψ_k)(x)` at the terminal index
`N - 1` (for `1 ≤ N`) equals `√((N - 1) / 2) * (E ψ_{N - 2})(x)`. -/
theorem hermiteTridiagInv_mulVec_volterra_last {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    (hermiteTridiagInv N).mulVec (fun k : Fin N ↦ hermitePsiVolterra k.val x)
        ⟨N - 1, by omega⟩ =
      Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * hermitePsiVolterra (N - 2) x :=
  hermiteTridiagInv_mulVec_last_eq hN (fun k ↦ hermitePsiVolterra k x)

/-- Exact skew-Gram entry identity on `ℝ` in terms of `hermitePsiVolterra`. -/
theorem skewGram_hermiteFunction_univ_apply {N : ℕ} (i j : Fin N) :
    skewGram Set.univ (fun k : Fin N ↦ TauCeti.hermiteFunction k.val) i j =
      ∫ x : ℝ, TauCeti.hermiteFunction i.val x * hermitePsiVolterra j.val x ∂volume := by
  rw [skewGram_def, MeasureTheory.setIntegral_univ, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [MeasureTheory.setIntegral_univ, hermitePsiVolterra_def]
  have hpull :
      ∫ y : ℝ, realSign (y - x) * TauCeti.hermiteFunction i.val x *
          TauCeti.hermiteFunction j.val y ∂volume =
        TauCeti.hermiteFunction i.val x *
          ∫ y : ℝ, realSign (y - x) * TauCeti.hermiteFunction j.val y ∂volume := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [hpull]; ring

private lemma skewGram_hermiteFunction_univ_mul_tridiagInv_col_lt {N : ℕ} (i k : Fin N)
    (hk : k.val + 1 < N) :
    (skewGram Set.univ (fun r : Fin N ↦ TauCeti.hermiteFunction r.val) *
        hermiteTridiagInv N) i k =
      (1 : Matrix (Fin N) (Fin N) ℝ) i k := by
  let A := skewGram Set.univ (fun r : Fin N ↦ TauCeti.hermiteFunction r.val)
  let J := hermiteTridiagInv N
  have hJ_skew : Jᵀ = -J := hermiteTridiagInv_transpose N
  have hmul : (A * J) i k = -((J.mulVec (fun r ↦ A i r)) k) := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hskew_rk : J r k = -J k r := by
      have h := congrFun (congrFun hJ_skew k) r
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      exact h
    rw [hskew_rk]; ring
  rw [hmul, hermiteTridiagInv_mulVec_apply]
  simp only [hk, ↓reduceDIte, neg_sub]
  have h1 :
      Real.sqrt (((k.val : ℝ) + 1) / 2) * A i ⟨k.val + 1, hk⟩ =
        ∫ x : ℝ, TauCeti.hermiteFunction i.val x *
          (Real.sqrt (((k.val : ℝ) + 1) / 2) * hermitePsiVolterra (k.val + 1) x) ∂volume := by
    dsimp only [A]
    rw [skewGram_hermiteFunction_univ_apply, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have h2 :
      (if h : 0 < k.val then Real.sqrt ((k.val : ℝ) / 2) * A i ⟨k.val - 1, by omega⟩ else 0) =
        ∫ x : ℝ, TauCeti.hermiteFunction i.val x *
          (Real.sqrt ((k.val : ℝ) / 2) * hermitePsiVolterra (k.val - 1) x) ∂volume := by
    by_cases hk0 : 0 < k.val
    · simp only [hk0, ↓reduceDIte]
      dsimp only [A]
      rw [skewGram_hermiteFunction_univ_apply, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    · have hkeq : k.val = 0 := by omega
      simp only [hk0, ↓reduceDIte]
      simp only [hkeq, Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul, mul_zero,
        MeasureTheory.integral_zero]
  have hint1 :
      Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction i.val x *
        (Real.sqrt (((k.val : ℝ) + 1) / 2) * hermitePsiVolterra (k.val + 1) x)) volume := by
    have h := (integrable_hermiteFunction_mul_volterra i.val (k.val + 1)).const_mul
      (Real.sqrt (((k.val : ℝ) + 1) / 2))
    exact h.congr (Eventually.of_forall fun x ↦ by ring)
  have hint2 :
      Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction i.val x *
        (Real.sqrt ((k.val : ℝ) / 2) * hermitePsiVolterra (k.val - 1) x)) volume := by
    have h := (integrable_hermiteFunction_mul_volterra i.val (k.val - 1)).const_mul
      (Real.sqrt ((k.val : ℝ) / 2))
    exact h.congr (Eventually.of_forall fun x ↦ by ring)
  have hint_eq :
      Real.sqrt (((k.val : ℝ) + 1) / 2) * A i ⟨k.val + 1, hk⟩ -
          (if h : 0 < k.val then Real.sqrt ((k.val : ℝ) / 2) * A i ⟨k.val - 1, by omega⟩
            else 0) =
        ∫ x : ℝ,
          TauCeti.hermiteFunction i.val x * TauCeti.hermiteFunction k.val x ∂volume := by
    rw [h1, h2, ← MeasureTheory.integral_sub hint1 hint2]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hvr := sqrt_succ_mul_hermitePsiVolterra_sub k.val x
    calc TauCeti.hermiteFunction i.val x *
          (Real.sqrt (((k.val : ℝ) + 1) / 2) * hermitePsiVolterra (k.val + 1) x) -
        TauCeti.hermiteFunction i.val x *
          (Real.sqrt ((k.val : ℝ) / 2) * hermitePsiVolterra (k.val - 1) x)
        = TauCeti.hermiteFunction i.val x *
            (Real.sqrt (((k.val : ℝ) + 1) / 2) * hermitePsiVolterra (k.val + 1) x -
              Real.sqrt ((k.val : ℝ) / 2) * hermitePsiVolterra (k.val - 1) x) := by ring
      _ = TauCeti.hermiteFunction i.val x * TauCeti.hermiteFunction k.val x := by rw [hvr]
  rw [hint_eq, TauCeti.integral_hermiteFunction_mul_hermiteFunction, Matrix.one_apply]
  by_cases hik : i = k
  · simp [hik]
  · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    simp [hik, hne]

/-- **Exact tridiagonal inverse theorem**: for even `N = 2 * (m + 1)`, the Hermite skew-Gram
matrix `A_∞ = skewGram Set.univ (fun k : Fin N ↦ TauCeti.hermiteFunction k.val)` and
`J_N = hermiteTridiagInv N` are two-sided inverses: `A_∞ * J_N = 1` and `J_N * A_∞ = 1`. -/
theorem skewGram_hermiteFunction_univ_mul_tridiagInv (m : ℕ) :
    let N := 2 * (m + 1)
    let A := skewGram Set.univ (fun k : Fin N ↦ TauCeti.hermiteFunction k.val)
    let J := hermiteTridiagInv N
    A * J = 1 ∧ J * A = 1 := by
  intro N A J
  have hA_skew : Aᵀ = -A :=
    skewGram_transpose (fun k : Fin N ↦ (TauCeti.integrable_hermiteFunction k.val).integrableOn)
  have hJ_skew : Jᵀ = -J := hermiteTridiagInv_transpose N
  have hJA_eq_AJt : J * A = (A * J)ᵀ := by
    rw [Matrix.transpose_mul, hJ_skew, hA_skew, neg_mul_neg]
  have hAJ : A * J = 1 := by
    let lastIdx : Fin N := ⟨N - 1, by omega⟩
    let prevIdx : Fin N := ⟨N - 2, by omega⟩
    let eLast : Fin N → ℝ := Pi.single lastIdx 1
    let ePrev : Fin N → ℝ := Pi.single prevIdx 1
    let u : Fin N → ℝ := (A * J).mulVec eLast
    have hJeLast : J.mulVec eLast = (-Real.sqrt (((N - 1 : ℕ) : ℝ) / 2)) • ePrev := by
      ext j
      rw [hermiteTridiagInv_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hjp : j = prevIdx
      · subst hjp
        have hlt : prevIdx.val + 1 < N := by dsimp [prevIdx, N]; omega
        have hEq : (⟨prevIdx.val + 1, hlt⟩ : Fin N) = lastIdx :=
          Fin.ext (by dsimp [prevIdx, lastIdx, N]; omega)
        have hsingle1 : eLast ⟨prevIdx.val + 1, hlt⟩ = 1 := by rw [hEq]; simp [eLast]
        have hfirst :
            (if h : 0 < prevIdx.val then
              Real.sqrt ((prevIdx.val : ℝ) / 2) * eLast ⟨prevIdx.val - 1, by omega⟩
              else 0) = 0 := by
          split_ifs with hp
          · have hne : (⟨prevIdx.val - 1, by omega⟩ : Fin N) ≠ lastIdx := fun h ↦ by
              have := congrArg Fin.val h; dsimp [prevIdx, lastIdx, N] at this; omega
            simp [eLast, hne]
          · rfl
        have hval : ((prevIdx.val : ℝ) + 1) = ((N - 1 : ℕ) : ℝ) := by
          have hnat : prevIdx.val + 1 = N - 1 := by dsimp [prevIdx, N]; omega
          exact_mod_cast hnat
        simp only [hlt, ↓reduceDIte]
        rw [hfirst, hsingle1, mul_one, hval, zero_sub]
        simp [ePrev]
      · have hfirst :
            (if h : 0 < j.val then
              Real.sqrt ((j.val : ℝ) / 2) * eLast ⟨j.val - 1, by omega⟩ else 0) = 0 := by
          split_ifs with hp
          · have hne : (⟨j.val - 1, by omega⟩ : Fin N) ≠ lastIdx := fun h ↦ by
              have := congrArg Fin.val h; dsimp [lastIdx, N] at this; omega
            simp [eLast, hne]
          · rfl
        have hsecond :
            (if h : j.val + 1 < N then
              Real.sqrt (((j.val : ℝ) + 1) / 2) * eLast ⟨j.val + 1, h⟩ else 0) = 0 := by
          split_ifs with hlt
          · have hne : (⟨j.val + 1, hlt⟩ : Fin N) ≠ lastIdx := fun h ↦ hjp (Fin.ext (by
              have := congrArg Fin.val h; dsimp [prevIdx, lastIdx, N] at this ⊢; omega))
            simp [eLast, hne]
          · rfl
        rw [hfirst, hsecond, sub_zero]
        simp [ePrev, hjp]
    have hJA_ePrev : (J * A).mulVec ePrev = ePrev := by
      ext i
      have hcol_ePrev : (J * A).mulVec ePrev i = (J * A) i prevIdx := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single prevIdx]
        · simp [ePrev]
        · intro k _ hk; simp [ePrev, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol_ePrev]
      have hJA_col : (J * A) i prevIdx = (A * J) prevIdx i := by
        rw [hJA_eq_AJt, Matrix.transpose_apply]
      rw [hJA_col]
      by_cases hi : i.val + 1 < N
      · rw [skewGram_hermiteFunction_univ_mul_tridiagInv_col_lt prevIdx i hi, Matrix.one_apply]
        dsimp only [ePrev]
        rw [Pi.single_apply]
        by_cases hip : i = prevIdx
        · subst hip; simp
        · have hne : prevIdx ≠ i := fun h ↦ hip h.symm
          simp [hip, hne]
      · have hilast : i = lastIdx := Fin.ext (by dsimp [lastIdx, N]; omega)
        subst hilast
        have hne : lastIdx ≠ prevIdx := fun h ↦ by
          have := congrArg Fin.val h; dsimp [lastIdx, prevIdx, N] at this; omega
        rw [show ePrev lastIdx = 0 by simp [ePrev, hne]]
        rw [Matrix.mul_apply]
        have hdiag : A prevIdx prevIdx = 0 := by
          have h := congrFun (congrFun hA_skew prevIdx) prevIdx
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
          linarith
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hrp : r = prevIdx
        · subst hrp; rw [hdiag, zero_mul]
        · have hJr : J r lastIdx = 0 := by
            dsimp only [J]
            rw [hermiteTridiagInv_apply]
            have h1 : lastIdx.val ≠ r.val + 1 := fun h ↦ hrp (Fin.ext (by
              dsimp [prevIdx, lastIdx, N] at h ⊢; omega))
            have h2 : r.val ≠ lastIdx.val + 1 := by dsimp [lastIdx, N]; omega
            simp [h1, h2]
          rw [hJr, mul_zero]
    have hJu : J.mulVec (u - eLast) = 0 := by
      rw [Matrix.mulVec_sub]
      have h1 : J.mulVec u = (J * A).mulVec (J.mulVec eLast) := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [h1, hJeLast, Matrix.mulVec_smul, hJA_ePrev, sub_self]
    have hu : u = eLast := sub_eq_zero.mp (hermiteTridiagInv_mulVec_eq_zero m hJu)
    ext i k
    by_cases hk : k.val + 1 < N
    · exact skewGram_hermiteFunction_univ_mul_tridiagInv_col_lt i k hk
    · have hklast : k = lastIdx := Fin.ext (by dsimp [lastIdx, N]; omega)
      subst hklast
      have h1 := congr_fun hu i
      have hu_i : u i = (A * J) i lastIdx := by
        dsimp only [u]
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single lastIdx]
        · simp [eLast]
        · intro r _ hr; simp [eLast, hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hu_i] at h1
      rw [h1, Matrix.one_apply]
      simp [eLast, Pi.single_apply]
  exact ⟨hAJ, by rw [hJA_eq_AJt, hAJ, Matrix.transpose_one]⟩

/-- For even `N = 2 * (m + 1)`, `hermiteTridiagInv N` has nonzero determinant. -/
theorem hermiteTridiagInv_det_ne_zero (m : ℕ) :
    (hermiteTridiagInv (2 * (m + 1))).det ≠ 0 := by
  obtain ⟨_, hJA⟩ := skewGram_hermiteFunction_univ_mul_tridiagInv m
  have hdet := congrArg Matrix.det hJA
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

/-- For even `N = 2 * (m + 1)`, `hermiteTridiagInv N` has strictly positive determinant. -/
theorem hermiteTridiagInv_det_pos (m : ℕ) :
    0 < (hermiteTridiagInv (2 * (m + 1))).det := by
  have hsq := pfaffian_sq_eq_det (hermiteTridiagInv_transpose (2 * (m + 1)))
  have hnn : 0 ≤ (hermiteTridiagInv (2 * (m + 1))).det := hsq ▸ sq_nonneg _
  exact lt_of_le_of_ne hnn (hermiteTridiagInv_det_ne_zero m).symm

/-- For even `N = 2 * (m + 1)`, the Hermite skew-Gram matrix `A_∞` has strictly positive
determinant. -/
theorem skewGram_hermiteFunction_univ_det_pos (m : ℕ) :
    0 < (skewGram Set.univ
      (fun k : Fin (2 * (m + 1)) ↦ TauCeti.hermiteFunction k.val)).det := by
  obtain ⟨_, hJA⟩ := skewGram_hermiteFunction_univ_mul_tridiagInv m
  have hdet := congrArg Matrix.det hJA
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  have hpos : 0 < (hermiteTridiagInv (2 * (m + 1))).det *
      (skewGram Set.univ
        (fun k : Fin (2 * (m + 1)) ↦ TauCeti.hermiteFunction k.val)).det := by
    rw [hdet]; exact one_pos
  exact pos_of_mul_pos_right hpos (hermiteTridiagInv_det_pos m).le

/-! ### Hermite--Vandermonde determinant factorizations -/

/-- Exact positive normalization constant relating `det(w(x_j) ψ_i(x_j))` to the Vandermonde
determinant `∏_{i < j} (x_j - x_i)`. -/
def hermitePolyDetConst (N : ℕ) : ℝ :=
  ∏ k : Fin N, (Real.sqrt 2) ^ k.val / Real.sqrt ((k.val.factorial : ℝ) * Real.sqrt Real.pi)

/-- Definitional expansion of `ProbabilityTheory.hermitePolyDetConst`. -/
theorem hermitePolyDetConst_def (N : ℕ) :
    hermitePolyDetConst N =
      ∏ k : Fin N,
        (Real.sqrt 2) ^ k.val / Real.sqrt ((k.val.factorial : ℝ) * Real.sqrt Real.pi) := by
  rfl

/-- `hermitePolyDetConst N` is strictly positive for all `N`. -/
theorem hermitePolyDetConst_pos (N : ℕ) : 0 < hermitePolyDetConst N := by
  rw [hermitePolyDetConst_def]
  refine Finset.prod_pos fun k _ ↦ div_pos (by positivity) ?_
  exact TauCeti.sqrt_factorial_mul_sqrt_pi_pos k.val

/-- `hermitePolyDetConst N` is nonzero for all `N`. -/
theorem hermitePolyDetConst_ne_zero (N : ℕ) : hermitePolyDetConst N ≠ 0 :=
  (hermitePolyDetConst_pos N).ne'

private lemma det_vandermonde_smul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) :
    (Matrix.vandermonde (fun i : Fin N ↦ c * x i)).det =
      (∏ k : Fin N, c ^ k.val) * (Matrix.vandermonde x).det := by
  have hmat :
      Matrix.vandermonde (fun i : Fin N ↦ c * x i) =
        Matrix.vandermonde x * Matrix.diagonal (fun k : Fin N ↦ c ^ k.val) := by
    ext i k
    simp only [Matrix.vandermonde_apply, Matrix.mul_diagonal, mul_pow, mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

/-- Exact Hermite--Vandermonde determinant factorization for an arbitrary multiplicative weight
`w : ℝ → ℝ`: `det(w(x_j) ψ_i(x_j))` equals `hermitePolyDetConst N` times the weighted Gaussian
product and Vandermonde determinant `∏_{i < j} (x_j - x_i)`. -/
theorem det_mul_hermiteFunction_eq (N : ℕ) (w : ℝ → ℝ) (x : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N ↦ w (x j) * TauCeti.hermiteFunction i.val (x j)).det =
      hermitePolyDetConst N *
        (∏ j : Fin N, (w (x j) * Real.exp (-(x j ^ 2) / 2))) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  let y : Fin N → ℝ := fun j ↦ Real.sqrt 2 * x j
  let P : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ Polynomial.aeval (y j) (Polynomial.hermite i.val)
  let L : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i k ↦ ((Polynomial.hermite i.val).coeff k.val : ℝ)
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i k hik
    simp only [L, Matrix.of_apply]
    have hgt : (Polynomial.hermite i.val).natDegree < k.val := by
      rw [Polynomial.natDegree_hermite]; exact hik
    exact_mod_cast Polynomial.coeff_eq_zero_of_natDegree_lt hgt
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [L, Matrix.of_apply]
    exact_mod_cast Polynomial.coeff_hermite_self i.val
  have hP_eq : P = L * (Matrix.vandermonde y)ᵀ := by
    ext i j
    simp only [P, L, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply]
    rw [Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℝ) (n := N)
        (by rw [Polynomial.natDegree_hermite]; exact i.isLt),
      Fin.sum_univ_eq_sum_range (fun k ↦ ((Polynomial.hermite i.val).coeff k : ℝ) * y j ^ k)]
    refine Finset.sum_congr rfl fun k _ ↦ by simp only [eq_intCast]
  have hP_det :
      P.det = (∏ k : Fin N, (Real.sqrt 2) ^ k.val) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
    rw [hP_eq, Matrix.det_mul, hL_det, one_mul, Matrix.det_transpose,
      det_vandermonde_smul (Real.sqrt 2) x, Matrix.det_vandermonde]
  let Drow : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.diagonal fun i ↦ (Real.sqrt ((i.val.factorial : ℝ) * Real.sqrt Real.pi))⁻¹
  let Dcol : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.diagonal fun j ↦ w (x j) * Real.exp (-(x j ^ 2) / 2)
  have hmat :
      (Matrix.of fun i j : Fin N ↦ w (x j) * TauCeti.hermiteFunction i.val (x j)) =
        Drow * P * Dcol := by
    ext i j
    simp only [Matrix.of_apply, Drow, Dcol, P, Matrix.diagonal_mul, Matrix.mul_diagonal,
      TauCeti.hermiteFunction_def, y]
    rw [mul_comm (x j) (Real.sqrt 2), neg_div, div_eq_mul_inv]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hP_det,
    hermitePolyDetConst_def]
  have hconst :
      (∏ i : Fin N, (Real.sqrt ((i.val.factorial : ℝ) * Real.sqrt Real.pi))⁻¹) *
          (∏ k : Fin N, (Real.sqrt 2) ^ k.val) =
        ∏ k : Fin N,
          (Real.sqrt 2) ^ k.val / Real.sqrt ((k.val.factorial : ℝ) * Real.sqrt Real.pi) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ by rw [div_eq_mul_inv, mul_comm]
  calc (∏ i : Fin N, (Real.sqrt ((i.val.factorial : ℝ) * Real.sqrt Real.pi))⁻¹) *
          ((∏ k : Fin N, (Real.sqrt 2) ^ k.val) *
            ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
          (∏ j : Fin N, w (x j) * Real.exp (-(x j ^ 2) / 2))
      = ((∏ i : Fin N, (Real.sqrt ((i.val.factorial : ℝ) * Real.sqrt Real.pi))⁻¹) *
            (∏ k : Fin N, (Real.sqrt 2) ^ k.val)) *
          (∏ j : Fin N, w (x j) * Real.exp (-(x j ^ 2) / 2)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) := by ring
    _ = _ := by rw [hconst]

/-- Pointwise identity multiplying `det(w(x_j) ψ_i(x_j))` by the Vandermonde sign product
`∏_{i < j} realSign (x_j - x_i)`. -/
theorem det_mul_hermiteFunction_mul_realSign_eq (N : ℕ) (w : ℝ → ℝ) (x : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N ↦ w (x j) * TauCeti.hermiteFunction i.val (x j)).det *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) =
      hermitePolyDetConst N * (∏ j : Fin N, w (x j)) *
        Real.exp (-(∑ j : Fin N, x j ^ 2) / 2) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| := by
  rw [det_mul_hermiteFunction_eq]
  have hw_exp :
      (∏ j : Fin N, w (x j) * Real.exp (-(x j ^ 2) / 2)) =
        (∏ j : Fin N, w (x j)) * Real.exp (-(∑ j : Fin N, x j ^ 2) / 2) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 2
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have hprod :
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) =
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_comm, realSign_def]
    rcases lt_trichotomy (x j - x i) 0 with h | h | h
    · simp [h, not_lt.mpr h.le, abs_of_neg h]
    · simp [h]
    · simp [h, abs_of_pos h]
  rw [hw_exp]
  calc hermitePolyDetConst N *
          ((∏ j : Fin N, w (x j)) * Real.exp (-(∑ j : Fin N, x j ^ 2) / 2)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i))
      = hermitePolyDetConst N * (∏ j : Fin N, w (x j)) *
          Real.exp (-(∑ j : Fin N, x j ^ 2) / 2) *
          ((∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
            (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i))) := by ring
    _ = _ := by rw [hprod]

end ProbabilityTheory
