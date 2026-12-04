module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.NavierStokesBridge

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bourgain–Pavlović 3D Navier–Stokes Norm Inflation and Supercritical Kato Ill-Posedness

This module completes the unconditional proof of Bourgain–Pavlović Besov norm inflation for the
three-dimensional incompressible Navier–Stokes system and deduces supercritical
Kato ill-posedness (`\label{thm:uhc-ns-well-ill-posed}`(ii)):

1. **Simplified parameter-regime estimates**: in the regime `α₀ ∈ [0, 1]`, `γ ∈ [0, 1]`,
   `β ≥ 10`, `r ≥ 1`, we isolate the `(γ, r)`-dependent core `Q = α₀² γ r` from the `β^{-1}` /
   `β^{-1/2}` perturbation `A_err * (cβ + β⁻¹)` in `inflation_simplified_bounds`.
2. **Asymmetric parameter selection and unscaled inflation**: choosing `(α₀, γ, r, β)` sequentially
   so that `α₀` controls `‖a‖_{Ḃ^{-1,∞}_∞}`, `γ` suppresses non-driving `(1, 2)` cascades, `r`
   drives `U₂(1/2, 0)(x₀)` arbitrarily large while keeping `γ² r` tiny, and `β` crushes all
   `β^{-1}` and `β^{-1/2}` error terms, yields a Schwartz-class, divergence-free initial datum
   and a bounded, jointly continuous mild solution on `ℝ³ × (0, 1)`.
3. **Parabolic rescaling and supercritical Kato ill-posedness**: applying critical parabolic
   rescaling `criticalInitialRescale` / `criticalVelocityRescale` preserves Schwartz-class
   regularity and incompressibility while shrinking the blow-up time into `(0, ε)`, yielding
   `exists_mildNavierStokes_besov_normInflation` and `exists_mildNavierStokes_kato_illPosedness`.

## Main declarations

* `MeasureTheory.exists_mildNavierStokes_besov_normInflation`
* `MeasureTheory.exists_mildNavierStokes_kato_illPosedness`
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open PaperLib.Analysis.UpperHalfSpaceCarleson
open scoped Convolution ENNReal FourierTransform NNReal Pointwise Real RealInnerProductSpace
  SchwartzMap

namespace MeasureTheory

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section NormInflation

private lemma mul_le_one_of_le {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb1

private lemma abs_unweightedVelocity_le {β : ℝ} (hβ : 0 ≤ β) (W : WienerPath)
    (x : E3) (t : ℝ) (j : Fin 3) :
    |unweightedVelocity hβ W x t j| ≤ ‖W‖ :=
  (Complex.abs_re_le_norm _).trans ((norm_evalUnweightedFourierInvCLM_apply_le _ _ _ _).trans
    ((norm_le_pi_norm _ j).trans (ContinuousMap.norm_coe_le_norm W _)))

/-- Rescaling a Schwartz-class, divergence-free velocity field by `criticalInitialRescale c`
(`c ≠ 0`) preserves componentwise Schwartz-class regularity and pointwise divergence-freeness. -/
private lemma schwartz_and_divFree_criticalInitialRescale {c : ℝ} (hc : c ≠ 0)
    {a₀ : E3 → E3} (ha₀_sch : ∀ j, ∃ φ : 𝓢(E3, ℝ), (fun x ↦ a₀ x j) = φ)
    (ha₀_div : ∀ x, ∑ j : Fin 3, fderiv ℝ (fun y ↦ a₀ y j) x (EuclideanSpace.single j 1) = 0) :
    (∀ j, ∃ φ : 𝓢(E3, ℝ), (fun x ↦ criticalInitialRescale c a₀ x j) = φ) ∧
    (∀ x, ∑ j : Fin 3,
      fderiv ℝ (fun y ↦ criticalInitialRescale c a₀ y j) x (EuclideanSpace.single j 1) = 0) := by
  let g : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  refine ⟨fun j ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := ha₀_sch j
    refine ⟨c • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ g φ, ?_⟩
    ext x
    have hx : a₀ (c • x) j = φ (c • x) := congrFun hφ (c • x)
    simp only [criticalInitialRescale_apply, PiLp.smul_apply, smul_eq_mul, hx, smul_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    rfl
  · have hterm (j : Fin 3) :
        fderiv ℝ (fun y ↦ criticalInitialRescale c a₀ y j) x (EuclideanSpace.single j 1) =
          c ^ 2 * fderiv ℝ (fun y ↦ a₀ y j) (c • x) (EuclideanSpace.single j 1) := by
      obtain ⟨φ, hφ⟩ := ha₀_sch j
      have hd_inner : HasFDerivAt (fun y : E3 ↦ c • y) (ContinuousLinearMap.lsmul ℝ ℝ c) x :=
        (ContinuousLinearMap.lsmul ℝ ℝ c).hasFDerivAt
      have hd_outer : HasFDerivAt (fun y : E3 ↦ a₀ y j)
          (fderiv ℝ (fun y : E3 ↦ a₀ y j) (c • x)) (c • x) := by
        refine DifferentiableAt.hasFDerivAt ?_
        rw [hφ]; exact φ.differentiableAt
      have hd_comp : HasFDerivAt (fun y : E3 ↦ c • a₀ (c • y) j)
          (c • ((fderiv ℝ (fun y : E3 ↦ a₀ y j) (c • x)).comp
            (ContinuousLinearMap.lsmul ℝ ℝ c))) x :=
        (hd_outer.comp x hd_inner).const_smul c
      have hfn : (fun y : E3 ↦ criticalInitialRescale c a₀ y j) =
          fun y : E3 ↦ c • a₀ (c • y) j := by
        ext y; simp [criticalInitialRescale_apply]
      rw [hfn, hd_comp.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.lsmul_apply, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ha₀_div (c • x), mul_zero]

private lemma inflation_ht3_base {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 10 ≤ β) {r : ℕ} (hr : 1 ≤ r) :
    let K := gaussExpWeightConst
    let K₁ := gaussAbsExpWeightConst
    let Q := α₀ ^ 2 * γ * (r : ℝ)
    8 * Real.pi * α₀ ^ 2 * γ * K * (β⁻¹ * K₁ + 2 * γ * K) *
        (6 + 3 * β⁻¹ + 16 * β⁻¹ * (r : ℝ) + 32 * β⁻¹ ^ 2) ≤
      384 * K ^ 2 * (γ * Q) + 5280 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) * β⁻¹ := by
  intro K K₁ Q
  have hβ1 : 1 ≤ β := by linarith
  have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ1)
  have hβinv_nn : 0 ≤ β⁻¹ := by positivity
  have hK : 0 ≤ K := gaussExpWeightConst_pos.le
  have hK₁ : 0 ≤ K₁ := gaussAbsExpWeightConst_nonneg
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hα2γ : α₀ ^ 2 * γ ≤ Q := by
    dsimp only [Q]; exact le_mul_of_one_le_right (by positivity) hr1
  have hα2γ2 : α₀ ^ 2 * γ ^ 2 ≤ γ * Q := by
    have h := mul_le_mul_of_nonneg_left hα2γ hγ0
    linarith [show γ * (α₀ ^ 2 * γ) = α₀ ^ 2 * γ ^ 2 by ring]
  have hα2γ_1 : α₀ ^ 2 * γ ≤ 1 := by nlinarith
  have hK2_le_KK : K ^ 2 ≤ (K + K₁ + 1) ^ 2 := by nlinarith [sq_nonneg K, sq_nonneg K₁]
  have hKK1_le_KK : K * K₁ ≤ (K + K₁ + 1) ^ 2 := by nlinarith [sq_nonneg K, sq_nonneg K₁]
  have hβ_sq : β⁻¹ ^ 2 ≤ β⁻¹ := by simpa only [sq] using mul_le_of_le_one_left hβinv_nn hβinv
  have h6 : 6 + 3 * β⁻¹ + 16 * β⁻¹ * (r : ℝ) + 32 * β⁻¹ ^ 2 ≤
      6 + 51 * ((r : ℝ) + 1) * β⁻¹ := by
    have h1 : 16 * β⁻¹ * (r : ℝ) = 16 * (r : ℝ) * β⁻¹ := by ring
    have hrβ : 0 ≤ (r : ℝ) * β⁻¹ := by positivity
    linarith [hβ_sq, h1, hrβ]
  have hsub := mul_le_mul_of_nonneg_left h6
    (by positivity : 0 ≤ 8 * Real.pi * α₀ ^ 2 * γ * K * (β⁻¹ * K₁ + 2 * γ * K))
  have hp1 : 8 * Real.pi * α₀ ^ 2 * γ * K * (2 * γ * K) * 6 ≤ 384 * K ^ 2 * (γ * Q) := by
    calc 8 * Real.pi * α₀ ^ 2 * γ * K * (2 * γ * K) * 6
      _ = (96 * Real.pi) * (α₀ ^ 2 * γ ^ 2) * K ^ 2 := by ring
      _ ≤ 384 * (γ * Q) * K ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hα2γ2
            (by positivity) (by positivity)) (sq_nonneg K)
      _ = 384 * K ^ 2 * (γ * Q) := by ring
  have h55 : 6 + 51 * ((r : ℝ) + 1) * β⁻¹ ≤ 55 * ((r : ℝ) + 1) := by
    have hm := mul_le_of_le_one_right (by positivity : 0 ≤ 51 * ((r : ℝ) + 1)) hβinv
    linarith
  have hp2 : 8 * Real.pi * α₀ ^ 2 * γ * K * (β⁻¹ * K₁) * (6 + 51 * ((r : ℝ) + 1) * β⁻¹) ≤
      1760 * K * K₁ * ((r : ℝ) + 1) * β⁻¹ := by
    have hm1 := mul_le_mul_of_nonneg_left h55
      (by positivity : 0 ≤ 8 * Real.pi * α₀ ^ 2 * γ * K * (β⁻¹ * K₁))
    have h32 : 8 * Real.pi * (α₀ ^ 2 * γ) ≤ 32 := by
      have hm := mul_le_mul hpi4.le hα2γ_1 (by positivity) zero_le_four
      linarith
    calc 8 * Real.pi * α₀ ^ 2 * γ * K * (β⁻¹ * K₁) * (6 + 51 * ((r : ℝ) + 1) * β⁻¹)
      _ ≤ (8 * Real.pi * (α₀ ^ 2 * γ)) * (55 * K * K₁ * ((r : ℝ) + 1) * β⁻¹) := by linarith
      _ ≤ 32 * (55 * K * K₁ * ((r : ℝ) + 1) * β⁻¹) :=
          mul_le_mul_of_nonneg_right h32 (by positivity)
      _ = 1760 * K * K₁ * ((r : ℝ) + 1) * β⁻¹ := by ring
  have hp3 : 8 * Real.pi * α₀ ^ 2 * γ * K * (2 * γ * K) * (51 * ((r : ℝ) + 1) * β⁻¹) ≤
      3520 * K ^ 2 * ((r : ℝ) + 1) * β⁻¹ := by
    have h64 : 16 * Real.pi * (α₀ ^ 2 * γ) * γ ≤ 64 := by
      have h1 : (α₀ ^ 2 * γ) * γ ≤ 1 := mul_le_one_of_le hα2γ_1 hγ0 hγ1
      have hm := mul_le_mul hpi4.le h1 (by positivity) zero_le_four
      linarith
    calc 8 * Real.pi * α₀ ^ 2 * γ * K * (2 * γ * K) * (51 * ((r : ℝ) + 1) * β⁻¹)
      _ = (16 * Real.pi * (α₀ ^ 2 * γ) * γ) * (51 * K ^ 2 * ((r : ℝ) + 1) * β⁻¹) := by ring
      _ ≤ 64 * (51 * K ^ 2 * ((r : ℝ) + 1) * β⁻¹) :=
          mul_le_mul_of_nonneg_right h64 (by positivity)
      _ ≤ 3520 * K ^ 2 * ((r : ℝ) + 1) * β⁻¹ := by
          have : (0 : ℝ) ≤ K ^ 2 * ((r : ℝ) + 1) * β⁻¹ := by positivity
          linarith
  have hkk : 1760 * (K * K₁) + 3520 * K ^ 2 ≤ 5280 * (K + K₁ + 1) ^ 2 := by
    linarith [hKK1_le_KK, hK2_le_KK]
  have hm3 := mul_le_mul_of_nonneg_right hkk (by positivity : 0 ≤ ((r : ℝ) + 1) * β⁻¹)
  linarith

private lemma inflation_ht4_12 {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 10 ≤ β) {r : ℕ} (hr : 1 ≤ r) :
    let K := gaussExpWeightConst
    let K₁ := gaussAbsExpWeightConst
    let Q := α₀ ^ 2 * γ * (r : ℝ)
    let M₂ := α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4)
    (58 * α₀ * γ * K + 12 * α₀ * β⁻¹ * K₁) * M₂ ≤
      696 * K ^ 2 * (γ * Q) + 600 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) * β⁻¹ := by
  intro K K₁ Q M₂
  have hβ1 : 1 ≤ β := by linarith
  have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ1)
  have hβinv_nn : 0 ≤ β⁻¹ := by positivity
  have hK : 0 ≤ K := gaussExpWeightConst_pos.le
  have hK₁ : 0 ≤ K₁ := gaussAbsExpWeightConst_nonneg
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hr6 : 2 * (r : ℝ) + 4 ≤ 6 * (r : ℝ) := by linarith
  have hKK1_le_KK : K * K₁ ≤ (K + K₁ + 1) ^ 2 := by nlinarith [sq_nonneg K, sq_nonneg K₁]
  have hK12_le_KK : K₁ ^ 2 ≤ (K + K₁ + 1) ^ 2 := by nlinarith [sq_nonneg K, sq_nonneg K₁]
  have hM2_split : M₂ ≤ 12 * α₀ * γ * K * (r : ℝ) + 6 * K₁ * (r : ℝ) * β⁻¹ := by
    dsimp only [M₂]
    have h1 : α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4) ≤
        α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (6 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hr6 (by positivity)
    have h2 : α₀ * β⁻¹ * K₁ * (6 * (r : ℝ)) ≤ 1 * β⁻¹ * K₁ * (6 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hα₁ hβinv_nn) hK₁) (by positivity)
    linarith
  have hm := mul_le_mul_of_nonneg_left hM2_split
    (by positivity : 0 ≤ 58 * α₀ * γ * K + 12 * α₀ * β⁻¹ * K₁)
  have ha1 : (58 * α₀ * γ * K) * (12 * α₀ * γ * K * (r : ℝ)) = 696 * K ^ 2 * (γ * Q) := by
    dsimp only [Q]; ring
  have ha2 : (58 * α₀ * γ * K) * (6 * K₁ * (r : ℝ) * β⁻¹) ≤
      348 * (K * K₁) * (r : ℝ) * β⁻¹ := by
    have h1 : α₀ * γ ≤ 1 := mul_le_one_of_le hα₁ hγ0 hγ1
    calc (58 * α₀ * γ * K) * (6 * K₁ * (r : ℝ) * β⁻¹)
      _ = (α₀ * γ) * (348 * (K * K₁) * (r : ℝ) * β⁻¹) := by ring
      _ ≤ 1 * (348 * (K * K₁) * (r : ℝ) * β⁻¹) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 348 * (K * K₁) * (r : ℝ) * β⁻¹ := one_mul _
  have ha3 : (12 * α₀ * β⁻¹ * K₁) * (12 * α₀ * γ * K * (r : ℝ) + 6 * K₁ * (r : ℝ) * β⁻¹) ≤
      (144 * (K * K₁) + 72 * K₁ ^ 2) * (r : ℝ) * β⁻¹ := by
    have h1 : α₀ * (α₀ * γ) ≤ 1 :=
      mul_le_one_of_le hα₁ (mul_nonneg hα₀ hγ0) (mul_le_one_of_le hα₁ hγ0 hγ1)
    have hp1 : (12 * α₀ * β⁻¹ * K₁) * (12 * α₀ * γ * K * (r : ℝ)) ≤
        144 * (K * K₁) * (r : ℝ) * β⁻¹ := by
      calc (12 * α₀ * β⁻¹ * K₁) * (12 * α₀ * γ * K * (r : ℝ))
        _ = (α₀ * (α₀ * γ)) * (144 * (K * K₁) * (r : ℝ) * β⁻¹) := by ring
        _ ≤ 1 * (144 * (K * K₁) * (r : ℝ) * β⁻¹) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 144 * (K * K₁) * (r : ℝ) * β⁻¹ := one_mul _
    have hp2 : (12 * α₀ * β⁻¹ * K₁) * (6 * K₁ * (r : ℝ) * β⁻¹) ≤
        72 * K₁ ^ 2 * (r : ℝ) * β⁻¹ := by
      have h2 : α₀ * β⁻¹ ≤ 1 := mul_le_one_of_le hα₁ hβinv_nn hβinv
      calc (12 * α₀ * β⁻¹ * K₁) * (6 * K₁ * (r : ℝ) * β⁻¹)
        _ = (α₀ * β⁻¹) * (72 * K₁ ^ 2 * (r : ℝ) * β⁻¹) := by ring
        _ ≤ 1 * (72 * K₁ ^ 2 * (r : ℝ) * β⁻¹) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 72 * K₁ ^ 2 * (r : ℝ) * β⁻¹ := one_mul _
    linarith
  have hkk : (348 * (K * K₁) + 144 * (K * K₁) + 72 * K₁ ^ 2) * (r : ℝ) ≤
      600 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) := by
    have hk : 492 * (K * K₁) + 72 * K₁ ^ 2 ≤ 600 * (K + K₁ + 1) ^ 2 := by
      linarith [hKK1_le_KK, hK12_le_KK, sq_nonneg (K + K₁ + 1)]
    exact (by ring_nf : (348 * (K * K₁) + 144 * (K * K₁) + 72 * K₁ ^ 2) * (r : ℝ) =
      (492 * (K * K₁) + 72 * K₁ ^ 2) * (r : ℝ)).le.trans
      (mul_le_mul hk (by linarith) (by positivity) (by positivity))
  have hm2 := mul_le_mul_of_nonneg_right hkk hβinv_nn
  linarith

private abbrev inflM0 (α₀ : ℝ) (r : ℕ) : ℝ :=
  α₀ * gaussExpWeightConst * (3 * (4 : ℝ) ^ (r + 1) + 8)

private abbrev inflM12Hi (α₀ γ : ℝ) (r : ℕ) : ℝ :=
  α₀ * γ * gaussExpWeightConst * (3 * (4 : ℝ) ^ (r + 1) + 8) +
    (gaussAbsExpWeightConst + 2 * gaussExpWeightConst) * (6 * (r : ℝ))

private abbrev inflAErr (α₀ γ : ℝ) (r : ℕ) : ℝ :=
  16 * (inflM0 α₀ r + inflM12Hi α₀ γ r + 1) ^ 2 +
    25000 * (gaussExpWeightConst + gaussAbsExpWeightConst + 1) ^ 2 * ((r : ℝ) + 1)

private lemma inflM2_le_hi {α₀ γ β : ℝ} (hα₁ : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 1 ≤ β) {r : ℕ} (hr : 1 ≤ r) :
    α₀ * (β⁻¹ * gaussAbsExpWeightConst + 2 * γ * gaussExpWeightConst) * (2 * (r : ℝ) + 4) ≤
      (gaussAbsExpWeightConst + 2 * gaussExpWeightConst) * (6 * (r : ℝ)) := by
  have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
  have hK : 0 ≤ gaussExpWeightConst := gaussExpWeightConst_pos.le
  have hK₁ : 0 ≤ gaussAbsExpWeightConst := gaussAbsExpWeightConst_nonneg
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hr6 : 2 * (r : ℝ) + 4 ≤ 6 * (r : ℝ) := by linarith
  have h1 : α₀ * (β⁻¹ * gaussAbsExpWeightConst + 2 * γ * gaussExpWeightConst) ≤
      1 * (1 * gaussAbsExpWeightConst + 2 * 1 * gaussExpWeightConst) :=
    mul_le_mul hα₁ (add_le_add (mul_le_mul_of_nonneg_right hβinv hK₁)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ1 zero_le_two) hK))
      (by positivity) zero_le_one
  exact (mul_le_mul h1 hr6 (by positivity) (by positivity)).trans_eq (by ring)

private lemma inflParamBasics {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 10 ≤ β) {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ β ∧ β⁻¹ ≤ 1 ∧ 0 ≤ β⁻¹ ∧ 0 ≤ 4 * Real.sqrt (2 * Real.pi / β) ∧
      0 ≤ gaussExpWeightConst ∧ 0 ≤ gaussAbsExpWeightConst ∧
      (1 : ℝ) ≤ (r : ℝ) ∧ 2 * (r : ℝ) + 4 ≤ 6 * (r : ℝ) ∧ Real.pi < 4 ∧
      α₀ ^ 2 * γ ≤ 1 := by
  have hβ1 : 1 ≤ β := by linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  refine ⟨hβ1, inv_le_one_iff₀.mpr (Or.inr hβ1), by positivity, by positivity,
    gaussExpWeightConst_pos.le, gaussAbsExpWeightConst_nonneg, hr1, by linarith, Real.pi_lt_four,
    mul_le_one_of_le (by simpa only [sq] using mul_le_one_of_le hα₁ hα₀ hα₁) hγ0 hγ1⟩

private lemma inflM12_basics {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 10 ≤ β) {r : ℕ} (hr : 1 ≤ r) :
    let K := gaussExpWeightConst
    let K₁ := gaussAbsExpWeightConst
    let M₀ := inflM0 α₀ r
    let M₂ := α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4)
    let M₁₂ := α₀ * γ * K * (3 * (4 : ℝ) ^ (r + 1) + 8) + M₂
    let M₁₂_hi := inflM12Hi α₀ γ r
    M₁₂ ≤ M₁₂_hi ∧ 0 ≤ M₀ ∧ 0 ≤ M₁₂ ∧ 0 ≤ M₁₂_hi ∧ 0 < (K + K₁ + 1) ^ 2 ∧
      0 < (r : ℝ) + 1 ∧ K ^ 2 ≤ (K + K₁ + 1) ^ 2 ∧
      K ^ 2 ≤ (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) ∧ β⁻¹ ^ 2 ≤ β⁻¹ := by
  intro K K₁ M₀ M₂ M₁₂ M₁₂_hi
  obtain ⟨hβ1, hβinv, hβinv_nn, _, hK, hK₁, hr1, _, _, _⟩ :=
    inflParamBasics hα₀ hα₁ hγ0 hγ1 hβ hr
  have hM₂_le_hi : M₂ ≤ (K₁ + 2 * K) * (6 * (r : ℝ)) :=
    inflM2_le_hi hα₁ hγ0 hγ1 hβ1 hr
  have hKK1_pos : 0 < (K + K₁ + 1) ^ 2 := by positivity
  have hK2_le_KK : K ^ 2 ≤ (K + K₁ + 1) ^ 2 := by nlinarith [sq_nonneg K, sq_nonneg K₁]
  refine ⟨by dsimp only [M₁₂, M₁₂_hi, inflM12Hi]; linarith,
    by dsimp only [M₀, inflM0]; positivity, by dsimp only [M₁₂, M₂]; positivity,
    by dsimp only [M₁₂_hi, inflM12Hi]; positivity, hKK1_pos, by positivity, hK2_le_KK,
    hK2_le_KK.trans (le_mul_of_one_le_right hKK1_pos.le (by linarith)),
    by simpa only [sq] using mul_le_of_le_one_left hβinv_nn hβinv⟩

private lemma inflation_simplified_B0 {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 10 ≤ β) {r : ℕ} (hr : 1 ≤ r) (t : Set.Icc (0 : ℝ) 1) :
    let hβ0 : 0 < β := by linarith
    let U₁ := inflationLinearPath α₀ γ hβ0 r
    ‖weightedOseenBilinear hβ0.le U₁ U₁ t 0‖ ≤
      3500 * gaussExpWeightConst ^ 2 * (α₀ ^ 2 * γ * (r : ℝ)) +
        inflAErr α₀ γ r * (4 * Real.sqrt (2 * Real.pi / β) + β⁻¹) := by
  intro hβ0 U₁
  let K := gaussExpWeightConst
  let K₁ := gaussAbsExpWeightConst
  let M₀ := inflM0 α₀ r
  let M₁₂_hi := inflM12Hi α₀ γ r
  let cβ := 4 * Real.sqrt (2 * Real.pi / β)
  let Q := α₀ ^ 2 * γ * (r : ℝ)
  let A_err := inflAErr α₀ γ r
  obtain ⟨hβ1, hβinv, hβinv_nn, hcβ_nn, hK, hK₁, hr1, hr6, hpi4, hα2γ_1⟩ :=
    inflParamBasics hα₀ hα₁ hγ0 hγ1 hβ hr
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  set M₂ := α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4)
  set M₁₂ := α₀ * γ * K * (3 * (4 : ℝ) ^ (r + 1) + 8) + M₂
  obtain ⟨hM₁₂_le_hi, hM0_nn, hM12_nn, _, _, _, _, _, _⟩ :=
    inflM12_basics hα₀ hα₁ hγ0 hγ1 hβ hr
  have hM2_split : M₂ ≤ 12 * α₀ * γ * K * (r : ℝ) + 6 * K₁ * (r : ℝ) * β⁻¹ := by
    dsimp only [M₂]
    have h1 : α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4) ≤
        α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (6 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hr6 (by positivity)
    have h2 : α₀ * β⁻¹ * K₁ * (6 * (r : ℝ)) ≤ 1 * β⁻¹ * K₁ * (6 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hα₁ hβinv_nn) hK₁) (by positivity)
    linarith
  have hM₁₂_hi_nn : 0 ≤ M₁₂_hi := by dsimp only [M₁₂_hi]; positivity
  have hKK1_pos : 0 < (K + K₁ + 1) ^ 2 := by positivity
  have hr1_pos : 0 < (r : ℝ) + 1 := by positivity
  have hK2_le_KK : K ^ 2 ≤ (K + K₁ + 1) ^ 2 := by nlinarith [sq_nonneg K, sq_nonneg K₁]
  have hKK1_le_KK : K * K₁ ≤ (K + K₁ + 1) ^ 2 := by nlinarith [sq_nonneg K, sq_nonneg K₁]
  have hK2_r : K ^ 2 ≤ (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) :=
    hK2_le_KK.trans (le_mul_of_one_le_right hKK1_pos.le (by linarith))
  have hβ_sq : β⁻¹ ^ 2 ≤ β⁻¹ := by simpa only [sq] using mul_le_of_le_one_left hβinv_nn hβinv
  have ht3_base := inflation_ht3_base hα₀ hα₁ hγ0 hγ1 hβ hr
  have ht4_12 := inflation_ht4_12 hα₀ hα₁ hγ0 hγ1 hβ hr
  have hM_sq0 : 2 * (M₀ + M₁₂) * M₀ ≤ 16 * (M₀ + M₁₂_hi + 1) ^ 2 := by
    have h1 : M₀ + M₁₂ ≤ M₀ + M₁₂_hi + 1 := by linarith
    have h2 : M₀ ≤ M₀ + M₁₂_hi + 1 := by linarith
    have hp1 := mul_le_mul h1 h2 hM0_nn (by positivity)
    linarith [sq (M₀ + M₁₂_hi + 1), sq_nonneg (M₀ + M₁₂_hi + 1)]
  refine (norm_weightedOseenBilinear_inflationLinearPath_zero_le hα₀ hγ0 hβ1 r t).trans ?_
  have ht1 : 8 * Real.pi * α₀ ^ 2 * γ * K ^ 2 * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2) ≤
      576 * K ^ 2 * Q + 4096 * K ^ 2 * β⁻¹ := by
    have hp1 : 8 * Real.pi * α₀ ^ 2 * γ * K ^ 2 * (18 * (r : ℝ)) ≤ 576 * K ^ 2 * Q := by
      calc 8 * Real.pi * α₀ ^ 2 * γ * K ^ 2 * (18 * (r : ℝ))
        _ = Real.pi * (144 * K ^ 2 * Q) := by dsimp only [Q]; ring
        _ ≤ 4 * (144 * K ^ 2 * Q) := mul_le_mul_of_nonneg_right hpi4.le (by positivity)
        _ = 576 * K ^ 2 * Q := by ring
    have hp2 : 8 * Real.pi * α₀ ^ 2 * γ * K ^ 2 * (128 * β⁻¹ ^ 2) ≤ 4096 * K ^ 2 * β⁻¹ := by
      have h0 : Real.pi * (α₀ ^ 2 * γ) ≤ 4 :=
        (mul_le_of_le_one_right Real.pi_pos.le hα2γ_1).trans hpi4.le
      have h1 : Real.pi * (α₀ ^ 2 * γ) * β⁻¹ ^ 2 ≤ 4 * β⁻¹ :=
        mul_le_mul h0 hβ_sq (sq_nonneg _) zero_le_four
      have h2 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 1024) (sq_nonneg K))
      linarith
    linarith
  have ht2 : 8 * Real.pi * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2) ≤
      576 * K ^ 2 * Q + 4096 * K ^ 2 * β⁻¹ := by
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans ht1
    calc 8 * Real.pi * α₀ ^ 2 * γ ^ 2 * K ^ 2
      _ = γ * (8 * Real.pi * α₀ ^ 2 * γ * K ^ 2) := by ring
      _ ≤ 1 * (8 * Real.pi * α₀ ^ 2 * γ * K ^ 2) :=
          mul_le_mul_of_nonneg_right hγ1 (by positivity)
      _ = 8 * Real.pi * α₀ ^ 2 * γ * K ^ 2 := one_mul _
  have ht02 : 34 * α₀ * K * M₂ ≤
      408 * K ^ 2 * Q + 204 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) * β⁻¹ := by
    have hm := mul_le_mul_of_nonneg_left hM2_split (by positivity : 0 ≤ 34 * α₀ * K)
    have ha1 : (34 * α₀ * K) * (12 * α₀ * γ * K * (r : ℝ)) = 408 * K ^ 2 * Q := by
      dsimp only [Q]; ring
    have ha2 : (34 * α₀ * K) * (6 * K₁ * (r : ℝ) * β⁻¹) ≤
        204 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) * β⁻¹ := by
      have hk : α₀ * (K * K₁) * (r : ℝ) ≤ (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) :=
        (mul_le_mul (mul_le_of_le_one_left (mul_nonneg hK hK₁) hα₁ |>.trans hKK1_le_KK)
          (by linarith) (by positivity) hKK1_pos.le)
      calc (34 * α₀ * K) * (6 * K₁ * (r : ℝ) * β⁻¹)
        _ = 204 * (α₀ * (K * K₁) * (r : ℝ)) * β⁻¹ := by ring
        _ ≤ 204 * ((K + K₁ + 1) ^ 2 * ((r : ℝ) + 1)) * β⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) hβinv_nn
        _ = 204 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) * β⁻¹ := by ring
    linarith
  have hγQ_le : 1080 * K ^ 2 * (γ * Q) ≤ 1080 * K ^ 2 * Q :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hQ_nn hγ1) (by positivity)
  have hc2 : 4096 * K ^ 2 + 4096 * K ^ 2 +
      5280 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) +
      204 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) +
      600 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) ≤
      25000 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) := by
    linarith [hK2_r, mul_nonneg hKK1_pos.le hr1_pos.le]
  have hcomb : (2 * (M₀ + M₁₂) * M₀) * cβ +
      (4096 * K ^ 2 + 4096 * K ^ 2 + 5280 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) +
        204 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) + 600 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1)) * β⁻¹ ≤
      A_err * (cβ + β⁻¹) := by
    have hm1 := mul_le_mul_of_nonneg_right hM_sq0 hcβ_nn
    have hm2 := mul_le_mul_of_nonneg_right hc2 hβinv_nn
    have hn1 : 0 ≤ 16 * (M₀ + M₁₂_hi + 1) ^ 2 * β⁻¹ := by positivity
    have hn2 : 0 ≤ 25000 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) * cβ := by positivity
    dsimp only [A_err]; linarith
  have hQ_pos : 0 ≤ K ^ 2 * Q := by positivity
  linarith

private lemma inflation_simplified_B12 {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 10 ≤ β) {r : ℕ} (hr : 1 ≤ r) (t : Set.Icc (0 : ℝ) 1) :
    let hβ0 : 0 < β := by linarith
    let U₁ := inflationLinearPath α₀ γ hβ0 r
    ‖weightedOseenBilinear hβ0.le U₁ U₁ t 1‖ +
      ‖weightedOseenBilinear hβ0.le U₁ U₁ t 2‖ ≤
      3400 * gaussExpWeightConst ^ 2 * γ * (α₀ ^ 2 * γ * (r : ℝ)) +
        inflAErr α₀ γ r * (4 * Real.sqrt (2 * Real.pi / β) + β⁻¹) := by
  intro hβ0 U₁
  set K := gaussExpWeightConst
  set K₁ := gaussAbsExpWeightConst
  set M₀ := inflM0 α₀ r
  set M₁₂_hi := inflM12Hi α₀ γ r
  set cβ := 4 * Real.sqrt (2 * Real.pi / β)
  set Q := α₀ ^ 2 * γ * (r : ℝ)
  set A_err := inflAErr α₀ γ r
  obtain ⟨hβ1, hβinv, hβinv_nn, hcβ_nn, hK, hK₁, hr1, hr6, hpi4, hα2γ_1⟩ :=
    inflParamBasics hα₀ hα₁ hγ0 hγ1 hβ hr
  set M₂ := α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4)
  set M₁₂ := α₀ * γ * K * (3 * (4 : ℝ) ^ (r + 1) + 8) + M₂
  obtain ⟨hM₁₂_le_hi, hM0_nn, hM12_nn, hM₁₂_hi_nn, hKK1_pos, hr1_pos, hK2_le_KK, hK2_r, hβ_sq⟩ :=
    inflM12_basics hα₀ hα₁ hγ0 hγ1 hβ hr
  have ht3_base := inflation_ht3_base hα₀ hα₁ hγ0 hγ1 hβ hr
  have ht4_12 := inflation_ht4_12 hα₀ hα₁ hγ0 hγ1 hβ hr
  have hM_sq : 4 * ((M₀ + M₁₂) * M₀ + M₀ * M₁₂) ≤ 16 * (M₀ + M₁₂_hi + 1) ^ 2 := by
    have h1 : M₀ + M₁₂ ≤ M₀ + M₁₂_hi + 1 := by linarith
    have h2 : M₀ ≤ M₀ + M₁₂_hi + 1 := by linarith
    have h3 : M₁₂ ≤ M₀ + M₁₂_hi + 1 := by linarith
    have hp1 := mul_le_mul h1 h2 hM0_nn (by positivity)
    have hp2 := mul_le_mul h2 h3 hM12_nn (by positivity)
    linarith [sq (M₀ + M₁₂_hi + 1), sq_nonneg (M₀ + M₁₂_hi + 1)]
  refine (norm_weightedOseenBilinear_inflationLinearPath_one_add_two_le hα₀ hγ0 hβ1 r t).trans ?_
  have ht1 : 16 * Real.pi * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2) ≤
      1152 * K ^ 2 * (γ * Q) + 8192 * K ^ 2 * β⁻¹ := by
    have hp1 : 16 * Real.pi * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (18 * (r : ℝ)) ≤
        1152 * K ^ 2 * (γ * Q) := by
      calc 16 * Real.pi * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (18 * (r : ℝ))
        _ = Real.pi * (288 * K ^ 2 * (γ * Q)) := by dsimp only [Q]; ring
        _ ≤ 4 * (288 * K ^ 2 * (γ * Q)) := mul_le_mul_of_nonneg_right hpi4.le (by positivity)
        _ = 1152 * K ^ 2 * (γ * Q) := by ring
    have hp2 : 16 * Real.pi * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (128 * β⁻¹ ^ 2) ≤
        8192 * K ^ 2 * β⁻¹ := by
      have h2 : (α₀ ^ 2 * γ) * γ ≤ 1 := mul_le_one_of_le hα2γ_1 hγ0 hγ1
      have h0 : Real.pi * ((α₀ ^ 2 * γ) * γ) ≤ 4 :=
        (mul_le_of_le_one_right Real.pi_pos.le h2).trans hpi4.le
      have h1 : Real.pi * ((α₀ ^ 2 * γ) * γ) * β⁻¹ ^ 2 ≤ 4 * β⁻¹ :=
        mul_le_mul h0 hβ_sq (sq_nonneg _) zero_le_four
      have h3 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2048) (sq_nonneg K))
      linarith
    linarith
  have hc2 : 8192 * K ^ 2 + 2 * (5280 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1)) +
      2 * (600 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1)) ≤
      25000 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) := by
    linarith [hK2_r, mul_nonneg hKK1_pos.le hr1_pos.le]
  have hcomb : (4 * ((M₀ + M₁₂) * M₀ + M₀ * M₁₂)) * cβ +
      (8192 * K ^ 2 + 2 * (5280 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1)) +
        2 * (600 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1))) * β⁻¹ ≤
      A_err * (cβ + β⁻¹) := by
    have hm1 := mul_le_mul_of_nonneg_right hM_sq hcβ_nn
    have hm2 := mul_le_mul_of_nonneg_right hc2 hβinv_nn
    have hn1 : 0 ≤ 16 * (M₀ + M₁₂_hi + 1) ^ 2 * β⁻¹ := by positivity
    have hn2 : 0 ≤ 25000 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) * cβ := by positivity
    dsimp only [A_err]; linarith
  have hγQ_pos : 0 ≤ K ^ 2 * (γ * Q) := by positivity
  dsimp only [K, K₁, M₀, M₁₂, M₂, cβ, Q, A_err] at ht3_base ht4_12 ht1 hcomb hγQ_pos ⊢
  linarith [ht3_base, ht4_12, ht1, hcomb, hγQ_pos]

private lemma inflation_simplified_low {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 10 ≤ β) {r : ℕ} (hr : 1 ≤ r) :
    let hβ0 : 0 < β := by linarith
    let U₁ := inflationLinearPath α₀ γ hβ0 r
    let tHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let x₀ : E3 := EuclideanSpace.single 1 (1 / 8)
    (Real.exp (-9) / (12288000 * Real.pi ^ 2)) * (α₀ ^ 2 * γ * (r : ℝ)) -
      (900 * gaussExpWeightConst ^ 2 * γ * (α₀ ^ 2 * γ * (r : ℝ)) +
        616 * gaussExpWeightConst ^ 2 * γ +
        inflAErr α₀ γ r * (4 * Real.sqrt (2 * Real.pi / β) + β⁻¹)) ≤
      (evalUnweightedFourierInvCLM hβ0.le (tHalf.2.2.trans (by norm_num)) x₀
        (weightedOseenBilinear hβ0.le U₁ U₁ tHalf 0)).re := by
  intro hβ0 U₁ tHalf x₀
  set K := gaussExpWeightConst; set K₁ := gaussAbsExpWeightConst
  set M₀ := inflM0 α₀ r; set M₁₂_hi := inflM12Hi α₀ γ r
  set cβ := 4 * Real.sqrt (2 * Real.pi / β); set Q := α₀ ^ 2 * γ * (r : ℝ)
  set A_err := inflAErr α₀ γ r
  obtain ⟨hβ1, hβinv, hβinv_nn, hcβ_nn, hK, hK₁, hr1, hr6, hpi4, hα2γ_1⟩ :=
    inflParamBasics hα₀ hα₁ hγ0 hγ1 hβ hr
  set M₂ := α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4)
  set M₁₂ := α₀ * γ * K * (3 * (4 : ℝ) ^ (r + 1) + 8) + M₂
  obtain ⟨hM₁₂_le_hi, hM0_nn, _, hM₁₂_hi_nn, hKK1_pos, hr1_pos, hK2_le_KK, hK2_r, hβ_sq⟩ :=
    inflM12_basics hα₀ hα₁ hγ0 hγ1 hβ hr
  have hKK1_le_KK : K * K₁ ≤ (K + K₁ + 1) ^ 2 := by nlinarith [sq_nonneg K, sq_nonneg K₁]
  have h1_le_KK : (1 : ℝ) ≤ (K + K₁ + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ K + K₁ + 1 := by linarith
    nlinarith
  have ht4_12 := inflation_ht4_12 hα₀ hα₁ hγ0 hγ1 hβ hr
  have hM_sq0 : 2 * (M₀ + M₁₂) * M₀ ≤ 16 * (M₀ + M₁₂_hi + 1) ^ 2 := by
    have h1 : M₀ + M₁₂ ≤ M₀ + M₁₂_hi + 1 := by linarith
    have h2 : M₀ ≤ M₀ + M₁₂_hi + 1 := by linarith
    have hp1 := mul_le_mul h1 h2 hM0_nn (by positivity)
    linarith [sq (M₀ + M₁₂_hi + 1), sq_nonneg (M₀ + M₁₂_hi + 1)]
  have hlow := eval_weightedOseenBilinear_inflationLinearPath_half_lower hα₀ hγ0 hβ r
  have he1 : 4 * Real.pi * β⁻¹ * α₀ ^ 2 * γ * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2) ≤
      2336 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) * β⁻¹ := by
    have hp : 4 * Real.pi * (α₀ ^ 2 * γ) ≤ 16 := by
      have hm := mul_le_mul hpi4.le hα2γ_1 (by positivity) zero_le_four
      linarith
    have hrr : 18 * (r : ℝ) + 128 * β⁻¹ ^ 2 ≤ 146 * ((r : ℝ) + 1) := by linarith [hβ_sq]
    have h1 : (4 * Real.pi * (α₀ ^ 2 * γ)) * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2) ≤
        2336 * ((r : ℝ) + 1) :=
      (mul_le_mul hp hrr (by positivity) (by positivity)).trans_eq (by ring)
    have h3 : 2336 * ((r : ℝ) + 1) ≤ 2336 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) := by
      simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1_le_KK hr1_pos.le) (by positivity : (0 : ℝ) ≤ 2336)
    calc 4 * Real.pi * β⁻¹ * α₀ ^ 2 * γ * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2)
      _ = ((4 * Real.pi * (α₀ ^ 2 * γ)) * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2)) * β⁻¹ := by ring
      _ ≤ (2336 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1)) * β⁻¹ :=
          mul_le_mul_of_nonneg_right (h1.trans h3) hβinv_nn
  have he2 : 2 * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2 + 61) ≤
      158 * K ^ 2 * (γ * Q) + 256 * K ^ 2 * β⁻¹ := by
    have h1 : 18 * (r : ℝ) + 61 ≤ 79 * (r : ℝ) := by linarith
    have hm1 : 2 * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (18 * (r : ℝ) + 61) ≤
        158 * K ^ 2 * (γ * Q) :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by dsimp only [Q]; ring)
    have hm2 : 2 * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (128 * β⁻¹ ^ 2) ≤ 256 * K ^ 2 * β⁻¹ := by
      have h2 : ((α₀ ^ 2 * γ) * γ) * β⁻¹ ^ 2 ≤ 1 * β⁻¹ :=
        mul_le_mul (mul_le_one_of_le hα2γ_1 hγ0 hγ1) hβ_sq (sq_nonneg _) zero_le_one
      calc 2 * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (128 * β⁻¹ ^ 2)
        _ = 256 * K ^ 2 * (((α₀ ^ 2 * γ) * γ) * β⁻¹ ^ 2) := by ring
        _ ≤ 256 * K ^ 2 * (1 * β⁻¹) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 256 * K ^ 2 * β⁻¹ := by ring
    linarith
  have he3 : 154 * α₀ ^ 2 * (1 + γ) * K * (β⁻¹ * K₁ + 2 * γ * K) ≤
      616 * K ^ 2 * γ + 308 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) * β⁻¹ := by
    have h1g : 1 + γ ≤ 2 := by linarith
    have ha2 : α₀ ^ 2 ≤ 1 := by simpa only [sq] using mul_le_one_of_le hα₁ hα₀ hα₁
    have hm1 : 154 * α₀ ^ 2 * (1 + γ) * K * (2 * γ * K) ≤ 616 * K ^ 2 * γ := by
      have h1ga : (1 + γ) * α₀ ^ 2 ≤ 2 :=
        (mul_le_mul h1g ha2 (sq_nonneg _) zero_le_two).trans_eq (mul_one 2)
      calc 154 * α₀ ^ 2 * (1 + γ) * K * (2 * γ * K)
        _ = 308 * K ^ 2 * γ * ((1 + γ) * α₀ ^ 2) := by ring
        _ ≤ 308 * K ^ 2 * γ * 2 := mul_le_mul_of_nonneg_left h1ga (by positivity)
        _ = 616 * K ^ 2 * γ := by ring
    have hm2 : 154 * α₀ ^ 2 * (1 + γ) * K * (β⁻¹ * K₁) ≤
        308 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) * β⁻¹ := by
      have hk0 : α₀ ^ 2 * (1 + γ) ≤ 2 :=
        (mul_le_mul ha2 h1g (by positivity) zero_le_one).trans_eq (one_mul 2)
      have hk1 : K * K₁ ≤ (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) :=
        hKK1_le_KK.trans (le_mul_of_one_le_right hKK1_pos.le (by linarith))
      have hk := mul_le_mul hk0 hk1 (mul_nonneg hK hK₁) zero_le_two
      calc 154 * α₀ ^ 2 * (1 + γ) * K * (β⁻¹ * K₁)
        _ = 154 * ((α₀ ^ 2 * (1 + γ)) * (K * K₁)) * β⁻¹ := by ring
        _ ≤ 154 * (2 * ((K + K₁ + 1) ^ 2 * ((r : ℝ) + 1))) * β⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) hβinv_nn
        _ = 308 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) * β⁻¹ := by ring
    linarith
  have hc2 : 2336 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) + 256 * K ^ 2 +
      308 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) +
      600 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) ≤
      25000 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) := by
    linarith [hK2_r, mul_nonneg hKK1_pos.le hr1_pos.le]
  have hcomb : (2 * (M₀ + M₁₂) * M₀) * cβ +
      (2336 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) + 256 * K ^ 2 +
        308 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) + 600 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1)) * β⁻¹ ≤
      A_err * (cβ + β⁻¹) := by
    have hm1 := mul_le_mul_of_nonneg_right hM_sq0 hcβ_nn
    have hm2 := mul_le_mul_of_nonneg_right hc2 hβinv_nn
    have hn1 : 0 ≤ 16 * (M₀ + M₁₂_hi + 1) ^ 2 * β⁻¹ := by positivity
    have hn2 : 0 ≤ 25000 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) * cβ := by positivity
    dsimp only [A_err]; linarith
  have hγQ_pos : 0 ≤ K ^ 2 * (γ * Q) := by positivity
  dsimp only [K, K₁, M₀, M₁₂, M₂, cβ, Q, A_err] at ht4_12 hlow he1 he2 he3 hcomb hγQ_pos ⊢
  linarith [ht4_12, hlow, he1, he2, he3, hcomb, hγQ_pos]

/-- Simplified upper bounds on `B₀`, `B₁₂`, and the `t_* = 1 / 2` evaluation error in the regime
`α₀ ∈ [0, 1]`, `γ ∈ [0, 1]`, `β ≥ 10`, `r ≥ 1`, separating the `(γ, r)`-dependent core from the
`β^{-1}` / `β^{-1/2}` perturbation `A_err * (cβ + β⁻¹)`. -/
private lemma inflation_simplified_bounds {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 10 ≤ β) {r : ℕ} (hr : 1 ≤ r) :
    let hβ0 : 0 < β := by linarith
    let U₁ := inflationLinearPath α₀ γ hβ0 r
    let tHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let x₀ : E3 := EuclideanSpace.single 1 (1 / 8)
    let K := gaussExpWeightConst
    let K₁ := gaussAbsExpWeightConst
    let M₀ := α₀ * K * (3 * (4 : ℝ) ^ (r + 1) + 8)
    let M₁₂_hi := α₀ * γ * K * (3 * (4 : ℝ) ^ (r + 1) + 8) + (K₁ + 2 * K) * (6 * (r : ℝ))
    let cβ := 4 * Real.sqrt (2 * Real.pi / β)
    let Q := α₀ ^ 2 * γ * (r : ℝ)
    let A_err := 16 * (M₀ + M₁₂_hi + 1) ^ 2 + 25000 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1)
    (∀ t, ‖U₁ t 1‖ + ‖U₁ t 2‖ ≤ M₁₂_hi) ∧
    (∀ t, ‖weightedOseenBilinear hβ0.le U₁ U₁ t 0‖ ≤ 3500 * K ^ 2 * Q + A_err * (cβ + β⁻¹)) ∧
    (∀ t, ‖weightedOseenBilinear hβ0.le U₁ U₁ t 1‖ +
      ‖weightedOseenBilinear hβ0.le U₁ U₁ t 2‖ ≤ 3400 * K ^ 2 * γ * Q + A_err * (cβ + β⁻¹)) ∧
    ((Real.exp (-9) / (12288000 * Real.pi ^ 2)) * Q -
      (900 * K ^ 2 * γ * Q + 616 * K ^ 2 * γ + A_err * (cβ + β⁻¹)) ≤
      (evalUnweightedFourierInvCLM hβ0.le (tHalf.2.2.trans (by norm_num)) x₀
        (weightedOseenBilinear hβ0.le U₁ U₁ tHalf 0)).re) := by
  intro hβ0 U₁ tHalf x₀ K K₁ M₀ M₁₂_hi cβ Q A_err
  have hβ1 : 1 ≤ β := by linarith
  have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ1)
  have hK : 0 ≤ K := gaussExpWeightConst_pos.le
  have hK₁ : 0 ≤ K₁ := gaussAbsExpWeightConst_nonneg
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hr6 : 2 * (r : ℝ) + 4 ≤ 6 * (r : ℝ) := by linarith
  have hM₂_le_hi : α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4) ≤
      (K₁ + 2 * K) * (6 * (r : ℝ)) :=
    inflM2_le_hi hα₁ hγ0 hγ1 hβ1 hr
  exact ⟨fun t ↦ (norm_inflationLinearPath_one_add_two_le hα₀ hγ0 hβ1 r t).trans
      (by dsimp only [M₁₂_hi]; linarith),
    fun t ↦ inflation_simplified_B0 hα₀ hα₁ hγ0 hγ1 hβ hr t,
    fun t ↦ inflation_simplified_B12 hα₀ hα₁ hγ0 hγ1 hβ hr t,
    inflation_simplified_low hα₀ hα₁ hγ0 hγ1 hβ hr⟩

private lemma contraction_quad_bounds {M₀ M₁₂ R₀ ρ Λ cβ τ I₀ I₁₂ δ_I : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁₂ : 0 ≤ M₁₂) (hR₀ : 0 < R₀) (hρ : 0 < ρ) (hΛ1 : 1 ≤ Λ)
    (hcβ : 0 ≤ cβ) (hI₁₂ : I₁₂ ≤ δ_I) (hI₁₂_1 : I₁₂ ≤ 1 / 16) (hρ_1 : ρ ≤ 1 / 32)
    (hτ_16 : τ ≤ 1 / 16) (hδI_Lam : 64 * Λ * δ_I ≤ 1) (hρ_Lam : 64 * Λ * ρ ≤ 1)
    (hΛ_eq : Λ = 8 * (I₀ + 2 * R₀ + 2))
    (hcβ_quad : 16 * Λ * (M₀ + M₁₂ + R₀ + ρ + 1) ^ 2 * cβ ≤ τ) :
    (4 * cβ * ((M₀ + M₁₂) * R₀ + M₀ * ρ + (R₀ + ρ) * (M₀ + R₀) + R₀ * (M₁₂ + ρ)) ≤ τ) ∧
    (2 * cβ * ((M₀ + M₁₂) * R₀ + (R₀ + ρ) * (M₀ + R₀)) ≤ τ) ∧
    (2 * cβ * (2 * M₀ + 2 * R₀ + M₁₂ + ρ) + I₁₂ + 2 * ρ +
      Λ * (8 * cβ * (M₀ + R₀ + M₁₂ + ρ)) ≤ 1 / 2) ∧
    (2 * cβ * (M₀ + R₀) + I₀ + 2 * R₀ + 2 * I₁₂ + 4 * ρ +
      Λ * (8 * cβ * (M₀ + R₀) + 4 * (I₁₂ + 2 * ρ)) ≤ Λ / 2) := by
  set S := M₀ + M₁₂ + R₀ + ρ + 1
  have hS1 : 1 ≤ S := by dsimp only [S]; linarith
  have hS0 : 0 ≤ S := by linarith
  have hS_sq : S ≤ S ^ 2 := by simpa only [sq] using le_mul_of_one_le_left hS0 hS1
  have hΛ0 : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hΛ_aux : (M₀ + M₁₂) * R₀ + M₀ * ρ + (R₀ + ρ) * (M₀ + R₀) + R₀ * (M₁₂ + ρ) ≤
      4 * Λ * S ^ 2 := by
    have p1 : (M₀ + M₁₂) * R₀ ≤ S * S :=
      mul_le_mul (by dsimp only [S]; linarith) (by dsimp only [S]; linarith) hR₀.le hS0
    have p2 : M₀ * ρ ≤ S * S :=
      mul_le_mul (by dsimp only [S]; linarith) (by dsimp only [S]; linarith) hρ.le hS0
    have p3 : (R₀ + ρ) * (M₀ + R₀) ≤ S * S :=
      mul_le_mul (by dsimp only [S]; linarith) (by dsimp only [S]; linarith) (by linarith) hS0
    have p4 : R₀ * (M₁₂ + ρ) ≤ S * S :=
      mul_le_mul (by dsimp only [S]; linarith) (by dsimp only [S]; linarith) (by linarith) hS0
    have h4 : 4 * S ^ 2 ≤ 4 * Λ * S ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hΛ1 (sq_nonneg S)
      linarith
    linarith [sq S]
  have hself12 : 4 * cβ * ((M₀ + M₁₂) * R₀ + M₀ * ρ + (R₀ + ρ) * (M₀ + R₀) + R₀ * (M₁₂ + ρ)) ≤
      τ := by
    have hm := mul_le_mul_of_nonneg_left hΛ_aux (mul_nonneg zero_le_four hcβ)
    linarith [show 4 * cβ * (4 * Λ * S ^ 2) = 16 * Λ * S ^ 2 * cβ by ring]
  have hself0 : 2 * cβ * ((M₀ + M₁₂) * R₀ + (R₀ + ρ) * (M₀ + R₀)) ≤ τ := by
    have hnn1 : 0 ≤ M₀ * ρ + R₀ * (M₁₂ + ρ) := by positivity
    have hnn2 : 0 ≤ (M₀ + M₁₂) * R₀ + (R₀ + ρ) * (M₀ + R₀) := by positivity
    linarith [mul_nonneg hcβ hnn1, mul_nonneg hcβ hnn2, hself12]
  have hcon0 : 2 * cβ * (2 * M₀ + 2 * R₀ + M₁₂ + ρ) + I₁₂ + 2 * ρ +
      Λ * (8 * cβ * (M₀ + R₀ + M₁₂ + ρ)) ≤ 1 / 2 := by
    have h1 : 2 * M₀ + 2 * R₀ + M₁₂ + ρ ≤ 2 * S ^ 2 := by
      have : 2 * M₀ + 2 * R₀ + M₁₂ + ρ ≤ 2 * S := by dsimp only [S]; linarith
      linarith
    have h2 : M₀ + R₀ + M₁₂ + ρ ≤ S ^ 2 := by
      have : M₀ + R₀ + M₁₂ + ρ ≤ S := by dsimp only [S]; linarith
      linarith
    have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hcβ)
    have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Λ * (8 * cβ))
    have hm3 : 4 * S ^ 2 * cβ ≤ 4 * Λ * S ^ 2 * cβ := by
      have hm := mul_le_mul_of_nonneg_right hΛ1 (mul_nonneg (sq_nonneg S) hcβ)
      linarith
    linarith [hcβ_quad, hI₁₂_1, hρ_1, hτ_16]
  have hcon12 : 2 * cβ * (M₀ + R₀) + I₀ + 2 * R₀ + 2 * I₁₂ + 4 * ρ +
      Λ * (8 * cβ * (M₀ + R₀) + 4 * (I₁₂ + 2 * ρ)) ≤ Λ / 2 := by
    have h1 : M₀ + R₀ ≤ S ^ 2 := by
      have : M₀ + R₀ ≤ S := by dsimp only [S]; linarith
      linarith
    have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hcβ)
    have hm2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Λ * (8 * cβ))
    have hm3 : 2 * S ^ 2 * cβ ≤ 2 * Λ * S ^ 2 * cβ := by
      have hm := mul_le_mul_of_nonneg_right hΛ1 (mul_nonneg (sq_nonneg S) hcβ)
      linarith
    have hL2 : Λ * (4 * (I₁₂ + 2 * ρ)) ≤ (3 / 16) * Λ := by
      have hm := mul_le_mul_of_nonneg_left hI₁₂ hΛ0.le
      linarith [hδI_Lam, hρ_Lam]
    linarith [hcβ_quad, hτ_16, hΛ1, hΛ_eq, hI₁₂_1, hρ_1]
  exact ⟨hself12, hself0, hcon0, hcon12⟩

private lemma exists_inflation_params {η N : ℝ} (hη : 0 < η) (hN : 0 < N) :
    let K := gaussExpWeightConst
    let K₁ := gaussAbsExpWeightConst
    let c₀ := Real.exp (-9) / (12288000 * Real.pi ^ 2)
    ∃ (α₀ γ β R₀ ρ Λ δ_I τ : ℝ) (r : ℕ),
      0 < α₀ ∧ α₀ ≤ 1 ∧ 96 * α₀ ≤ η ∧
      0 < γ ∧ γ ≤ 1 ∧ 1 ≤ r ∧ 10 ≤ β ∧
      0 < R₀ ∧ 0 < ρ ∧ 1 ≤ Λ ∧ 0 < δ_I ∧ 0 < τ ∧
      ρ ≤ 1 / 32 ∧ δ_I ≤ 1 / 16 ∧ τ ≤ 1 / 16 ∧ τ ≤ ρ / 8 ∧ τ ≤ δ_I / 2 ∧
      Λ = 8 * (34 * α₀ * K + 2 * R₀ + 2) ∧
      (34 * α₀ * K + 2 * R₀ + 4) * ρ ≤ 1 / 8 ∧
      64 * Λ * ρ ≤ 1 ∧ R₀ * δ_I ≤ 1 / 16 ∧ 64 * Λ * δ_I ≤ 1 ∧
      58 * α₀ * γ * K ≤ δ_I / 2 ∧
      3500 * K ^ 2 * (α₀ ^ 2 * γ * (r : ℝ)) + 2 ≤ R₀ ∧
      3400 * K ^ 2 * γ * (α₀ ^ 2 * γ * (r : ℝ)) ≤ ρ / 4 ∧
      900 * K ^ 2 * γ * (α₀ ^ 2 * γ * (r : ℝ)) + 616 * K ^ 2 * γ ≤ 1 / 2 ∧
      2 * N + 11 * α₀ * K + 3 ≤ c₀ * (α₀ ^ 2 * γ * (r : ℝ)) ∧
      (let M₀ := α₀ * K * (3 * (4 : ℝ) ^ (r + 1) + 8)
       let M₁₂_hi := α₀ * γ * K * (3 * (4 : ℝ) ^ (r + 1) + 8) + (K₁ + 2 * K) * (6 * (r : ℝ))
       let A_err := 16 * (M₀ + M₁₂_hi + 1) ^ 2 + 25000 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1)
       let cβ := 4 * Real.sqrt (2 * Real.pi / β)
       12 * α₀ * β⁻¹ * K₁ ≤ τ ∧
       A_err * (cβ + β⁻¹) ≤ τ ∧
       16 * Λ * (M₀ + M₁₂_hi + R₀ + ρ + 1) ^ 2 * cβ ≤ τ) := by
  intro K K₁ c₀
  have hK_pos : 0 < K := gaussExpWeightConst_pos
  have hK₁_nn : 0 ≤ K₁ := gaussAbsExpWeightConst_nonneg
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  obtain ⟨α₀, hα₀_eq⟩ : ∃ x, x = min (η / 96) 1 := ⟨_, rfl⟩
  have hα₀_pos : 0 < α₀ := hα₀_eq ▸ lt_min (by positivity) zero_lt_one
  have hα₁ : α₀ ≤ 1 := hα₀_eq ▸ min_le_right _ _
  have h96α₀ : 96 * α₀ ≤ η := by
    have h : α₀ ≤ η / 96 := hα₀_eq ▸ min_le_left _ _
    linarith only [h]
  obtain ⟨M_t, hMt_eq⟩ : ∃ x, x = 2 * N + 11 * α₀ * K + 3 := ⟨_, rfl⟩
  have hMt_pos : 0 < M_t := hMt_eq ▸ by positivity
  obtain ⟨Q_max, hQmax_eq⟩ : ∃ x, x = M_t / c₀ + 1 := ⟨_, rfl⟩
  have hQmax_pos : 0 < Q_max := hQmax_eq ▸ by positivity
  have hQ1 : 1 ≤ Q_max := by rw [hQmax_eq]; linarith only [div_pos hMt_pos hc₀_pos]
  obtain ⟨I₀, hI₀_eq⟩ : ∃ x, x = 34 * α₀ * K := ⟨_, rfl⟩
  have hI₀_nn : 0 ≤ I₀ := hI₀_eq ▸ by positivity
  obtain ⟨R₀, hR₀_eq⟩ : ∃ x, x = 3500 * K ^ 2 * Q_max + 2 := ⟨_, rfl⟩
  have hR2 : 2 ≤ R₀ := by rw [hR₀_eq]; linarith only [show 0 ≤ 3500 * K ^ 2 * Q_max by positivity]
  have hR₀_pos : 0 < R₀ := by linarith only [hR2]
  obtain ⟨Λ, hΛ_eq⟩ : ∃ x, x = 8 * (I₀ + 2 * R₀ + 2) := ⟨_, rfl⟩
  have hΛ_ge1 : 1 ≤ Λ := by linarith only [hΛ_eq, hI₀_nn, hR₀_pos]
  have hΛ_pos : 0 < Λ := by linarith only [hΛ_ge1]
  obtain ⟨ρ, hρ_eq⟩ : ∃ x, x = min (1 / (8 * (I₀ + 2 * R₀ + 4))) (1 / (64 * Λ)) := ⟨_, rfl⟩
  have hρ_pos : 0 < ρ := hρ_eq ▸ lt_min (by positivity) (by positivity)
  have hρ_le1 : ρ ≤ 1 / 32 := by
    rw [hρ_eq]
    exact (min_le_left _ _).trans ((one_div_le_one_div (by positivity) (by positivity)).mpr
      (by linarith only [hI₀_nn, hR₀_pos]))
  have hρ_R0 : (I₀ + 2 * R₀ + 4) * ρ ≤ 1 / 8 := by
    have h : ρ ≤ 1 / (8 * (I₀ + 2 * R₀ + 4)) := hρ_eq ▸ min_le_left _ _
    have hm := mul_le_mul_of_nonneg_left h
      (show 0 ≤ I₀ + 2 * R₀ + 4 by linarith only [hI₀_nn, hR₀_pos])
    have heq : (I₀ + 2 * R₀ + 4) * (1 / (8 * (I₀ + 2 * R₀ + 4))) = 1 / 8 := by
      field_simp [(by linarith only [hI₀_nn, hR₀_pos] : 0 < I₀ + 2 * R₀ + 4).ne']
    linarith only [hm, heq]
  have hρ_Lam : 64 * Λ * ρ ≤ 1 := by
    have h : ρ ≤ 1 / (64 * Λ) := hρ_eq ▸ min_le_right _ _
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 64 * Λ by linarith only [hΛ_pos])
    have heq : (64 * Λ) * (1 / (64 * Λ)) = 1 := by field_simp [hΛ_pos.ne']
    linarith only [hm, heq]
  obtain ⟨δ_I, hδI_eq⟩ : ∃ x, x = min (1 / (16 * R₀)) (1 / (64 * Λ)) := ⟨_, rfl⟩
  have hδI_pos : 0 < δ_I := hδI_eq ▸ lt_min (by positivity) (by positivity)
  have hδI_le1 : δ_I ≤ 1 / 16 := by
    rw [hδI_eq]
    exact (min_le_left _ _).trans ((one_div_le_one_div (by positivity) (by positivity)).mpr
      (by linarith only [hR2]))
  have hδI_R0 : R₀ * δ_I ≤ 1 / 16 := by
    have h : δ_I ≤ 1 / (16 * R₀) := hδI_eq ▸ min_le_left _ _
    have hm := mul_le_mul_of_nonneg_left h hR₀_pos.le
    have heq : R₀ * (1 / (16 * R₀)) = 1 / 16 := by field_simp [hR₀_pos.ne']
    linarith only [hm, heq]
  have hδI_Lam : 64 * Λ * δ_I ≤ 1 := by
    have h : δ_I ≤ 1 / (64 * Λ) := hδI_eq ▸ min_le_right _ _
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 64 * Λ by linarith only [hΛ_pos])
    have heq : (64 * Λ) * (1 / (64 * Λ)) = 1 := by field_simp [hΛ_pos.ne']
    linarith only [hm, heq]
  obtain ⟨γ, hγ_eq⟩ : ∃ x, x = min (min 1 (δ_I / (116 * α₀ * K)))
      (min (ρ / (13600 * K ^ 2 * Q_max)) (1 / (4800 * K ^ 2 * Q_max))) := ⟨_, rfl⟩
  have hγ_pos : 0 < γ := hγ_eq ▸ lt_min (lt_min zero_lt_one (by positivity))
    (lt_min (by positivity) (by positivity))
  have hγ1 : γ ≤ 1 := hγ_eq ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hγ_I : 58 * α₀ * γ * K ≤ δ_I / 2 := by
    have h : γ ≤ δ_I / (116 * α₀ * K) := hγ_eq ▸ (min_le_left _ _).trans (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 58 * α₀ * K)
    have heq : (58 * α₀ * K) * (δ_I / (116 * α₀ * K)) = δ_I / 2 := by
      field_simp [hα₀_pos.ne', hK_pos.ne']; ring
    linarith only [hm, heq]
  have hγ_B12 : 3400 * K ^ 2 * γ * Q_max ≤ ρ / 4 := by
    have h : γ ≤ ρ / (13600 * K ^ 2 * Q_max) := hγ_eq ▸ (min_le_right _ _).trans (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3400 * K ^ 2 * Q_max)
    have heq : (3400 * K ^ 2 * Q_max) * (ρ / (13600 * K ^ 2 * Q_max)) = ρ / 4 := by
      field_simp [hK_pos.ne', hQmax_pos.ne']; ring
    linarith only [hm, heq, show 3400 * K ^ 2 * γ * Q_max = (3400 * K ^ 2 * Q_max) * γ by ring]
  have hγ_low : 900 * K ^ 2 * γ * Q_max + 616 * K ^ 2 * γ ≤ 1 / 2 := by
    have h : γ ≤ 1 / (4800 * K ^ 2 * Q_max) := hγ_eq ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hm1 : 900 * K ^ 2 * γ * Q_max ≤ 1 / 4 := by
      have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 900 * K ^ 2 * Q_max)
      have heq : (900 * K ^ 2 * Q_max) * (1 / (4800 * K ^ 2 * Q_max)) = 3 / 16 := by
        field_simp [hK_pos.ne', hQmax_pos.ne']; ring
      linarith only [hm, heq, show 900 * K ^ 2 * γ * Q_max = (900 * K ^ 2 * Q_max) * γ by ring]
    have hm2 : 616 * K ^ 2 * γ ≤ 1 / 4 := by
      have hle : 616 * K ^ 2 * γ ≤ 616 * K ^ 2 * γ * Q_max :=
        le_mul_of_one_le_right (by positivity) hQ1
      have hle2 : 616 * K ^ 2 * γ * Q_max ≤ 900 * K ^ 2 * γ * Q_max :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg K))
            hγ_pos.le) hQmax_pos.le
      linarith only [hle, hle2, hm1]
    linarith only [hm1, hm2]
  set r : ℕ := ⌊(M_t / c₀) / (α₀ ^ 2 * γ)⌋₊ + 1
  have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨Q, hQ_eq⟩ : ∃ x, x = α₀ ^ 2 * γ * (r : ℝ) := ⟨_, rfl⟩
  have hQ_ge : M_t / c₀ ≤ Q := by
    have hlt := (Nat.lt_floor_add_one ((M_t / c₀) / (α₀ ^ 2 * γ))).le
    have hm := mul_le_mul_of_nonneg_left hlt (by positivity : 0 ≤ α₀ ^ 2 * γ)
    have heq : (α₀ ^ 2 * γ) * ((M_t / c₀) / (α₀ ^ 2 * γ)) = M_t / c₀ :=
      mul_div_cancel₀ _ (by positivity)
    have hr_cast : (r : ℝ) = (⌊(M_t / c₀) / (α₀ ^ 2 * γ)⌋₊ : ℝ) + 1 := by
      dsimp only [r]; push_cast; rfl
    rw [hQ_eq, hr_cast]; linarith only [hm, heq]
  have hQ_le : Q ≤ Q_max := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ (M_t / c₀) / (α₀ ^ 2 * γ))
    have hm := mul_le_mul_of_nonneg_left hfl (by positivity : 0 ≤ α₀ ^ 2 * γ)
    have heq : (α₀ ^ 2 * γ) * ((M_t / c₀) / (α₀ ^ 2 * γ)) = M_t / c₀ :=
      mul_div_cancel₀ _ (by positivity)
    have ha2g : α₀ ^ 2 * γ ≤ 1 :=
      mul_le_one_of_le (by simpa only [sq] using mul_le_one_of_le hα₁ hα₀_pos.le hα₁) hγ_pos.le hγ1
    have hcast : (r : ℝ) = (⌊(M_t / c₀) / (α₀ ^ 2 * γ)⌋₊ : ℝ) + 1 := by
      dsimp only [r]; push_cast; rfl
    rw [hQ_eq, hQmax_eq, hcast, mul_add, mul_one]; linarith only [hm, heq, ha2g]
  have hc₀Q_ge : M_t ≤ c₀ * Q := by
    have hm := mul_le_mul_of_nonneg_left hQ_ge hc₀_pos.le
    rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at hm
  obtain ⟨τ, hτ_eq⟩ : ∃ x, x = min (min (1 / 16) (ρ / 8)) (δ_I / 2) := ⟨_, rfl⟩
  have hτ_pos : 0 < τ := hτ_eq ▸ lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hτ_16 : τ ≤ 1 / 16 := hτ_eq ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hτ_ρ8 : τ ≤ ρ / 8 := hτ_eq ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hτ_d : τ ≤ δ_I / 2 := hτ_eq ▸ min_le_right _ _
  obtain ⟨M₀, hM₀_eq⟩ : ∃ x, x = α₀ * K * (3 * (4 : ℝ) ^ (r + 1) + 8) := ⟨_, rfl⟩
  obtain ⟨M₁₂_hi, hM₁₂_eq⟩ : ∃ x,
      x = α₀ * γ * K * (3 * (4 : ℝ) ^ (r + 1) + 8) + (K₁ + 2 * K) * (6 * (r : ℝ)) := ⟨_, rfl⟩
  obtain ⟨A_err, hA_eq⟩ : ∃ x,
      x = 16 * (M₀ + M₁₂_hi + 1) ^ 2 + 25000 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1) := ⟨_, rfl⟩
  have hA_nn : 0 ≤ A_err := hA_eq ▸ by positivity
  have hL_nn : 0 ≤ 16 * Λ * (M₀ + M₁₂_hi + R₀ + ρ + 1) ^ 2 := by positivity
  have h12_nn : 0 ≤ 12 * α₀ * K₁ := by positivity
  obtain ⟨P_big, hP_eq⟩ : ∃ x,
      x = A_err + 16 * Λ * (M₀ + M₁₂_hi + R₀ + ρ + 1) ^ 2 + 12 * α₀ * K₁ + 1 := ⟨_, rfl⟩
  have hP_pos : 0 < P_big := by linarith only [hP_eq, hA_nn, hL_nn, h12_nn]
  obtain ⟨ε_β, hε_eq⟩ : ∃ x, x = τ / (2 * P_big) := ⟨_, rfl⟩
  have hε_pos : 0 < ε_β := hε_eq ▸ div_pos hτ_pos (mul_pos two_pos hP_pos)
  obtain ⟨β, hβ_eq⟩ : ∃ x, x = max 10 (max (1 / ε_β) (32 * Real.pi / ε_β ^ 2)) := ⟨_, rfl⟩
  have hβ10 : 10 ≤ β := hβ_eq ▸ le_max_left _ _
  have hβ0 : 0 < β := by linarith only [hβ10]
  have hβinv_le : β⁻¹ ≤ ε_β := by
    have h1 : 1 / ε_β ≤ β := hβ_eq ▸ (le_max_left _ _).trans (le_max_right _ _)
    rw [one_div] at h1
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hε_pos) h1
  obtain ⟨cβ, hcβ_eq⟩ : ∃ x, x = 4 * Real.sqrt (2 * Real.pi / β) := ⟨_, rfl⟩
  have hcβ_nn : 0 ≤ cβ := hcβ_eq ▸ mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hcβ_le : cβ ≤ ε_β := by
    have h1 : 32 * Real.pi / ε_β ^ 2 ≤ β := hβ_eq ▸ (le_max_right _ _).trans (le_max_right _ _)
    have hdiv : 2 * Real.pi / β ≤ (ε_β / 4) ^ 2 := by
      rw [div_le_iff₀ hβ0]
      have hm := (div_le_iff₀ (sq_pos_of_pos hε_pos)).mp h1
      linarith only [hm, show (ε_β / 4) ^ 2 * β = ε_β ^ 2 * β / 16 by ring]
    have hsq : Real.sqrt (2 * Real.pi / β) ≤ ε_β / 4 :=
      (Real.sqrt_le_iff).mpr ⟨div_nonneg hε_pos.le (by norm_num), hdiv⟩
    rw [hcβ_eq]; linarith only [hsq]
  have hP_small : P_big * (cβ + β⁻¹) ≤ τ := by
    have hsum : cβ + β⁻¹ ≤ 2 * ε_β := by linarith only [hcβ_le, hβinv_le]
    have hm := mul_le_mul_of_nonneg_left hsum hP_pos.le
    have heq : P_big * (2 * ε_β) = τ := by rw [hε_eq]; field_simp [hP_pos.ne']
    linarith only [hm, heq]
  have hBQ0 : 3500 * K ^ 2 * Q + 2 ≤ R₀ := by
    have hm := mul_le_mul_of_nonneg_left hQ_le (show (0 : ℝ) ≤ 3500 * K ^ 2 by positivity)
    linarith only [hm, hR₀_eq]
  have hBQ12 : 3400 * K ^ 2 * γ * Q ≤ ρ / 4 := by
    have hm := mul_le_mul_of_nonneg_left hQ_le (show (0 : ℝ) ≤ 3400 * K ^ 2 * γ by positivity)
    linarith only [hm, hγ_B12]
  have hBQlow : 900 * K ^ 2 * γ * Q + 616 * K ^ 2 * γ ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_left hQ_le (show (0 : ℝ) ≤ 900 * K ^ 2 * γ by positivity)
    linarith only [hm, hγ_low]
  refine ⟨α₀, γ, β, R₀, ρ, Λ, δ_I, τ, r,
    hα₀_pos, hα₁, h96α₀, hγ_pos, hγ1, hr1, hβ10,
    hR₀_pos, hρ_pos, hΛ_ge1, hδI_pos, hτ_pos,
    hρ_le1, hδI_le1, hτ_16, hτ_ρ8, hτ_d,
    hI₀_eq ▸ hΛ_eq, hI₀_eq ▸ hρ_R0, hρ_Lam, hδI_R0, hδI_Lam, hγ_I,
    hQ_eq ▸ hBQ0, hQ_eq ▸ hBQ12, hQ_eq ▸ hBQlow, hQ_eq ▸ hMt_eq ▸ hc₀Q_ge, ?_⟩
  dsimp only
  rw [← hM₀_eq, ← hM₁₂_eq, ← hA_eq, ← hcβ_eq]
  refine ⟨?_, ?_, ?_⟩
  · have hp1 : 12 * α₀ * K₁ ≤ P_big := by linarith only [hP_eq, hA_nn, hL_nn]
    have hp2 : β⁻¹ ≤ cβ + β⁻¹ := le_add_of_nonneg_left hcβ_nn
    exact ((by ring : 12 * α₀ * β⁻¹ * K₁ = (12 * α₀ * K₁) * β⁻¹).le.trans
      (mul_le_mul hp1 hp2 (inv_nonneg.mpr hβ0.le) hP_pos.le)).trans hP_small
  · have hp1 : A_err ≤ P_big := by linarith only [hP_eq, hL_nn, h12_nn]
    exact (mul_le_mul_of_nonneg_right hp1
      (add_nonneg hcβ_nn (inv_nonneg.mpr hβ0.le))).trans hP_small
  · have hp1 : 16 * Λ * (M₀ + M₁₂_hi + R₀ + ρ + 1) ^ 2 ≤ P_big := by
      linarith only [hP_eq, hA_nn, h12_nn]
    have hp2 : cβ ≤ cβ + β⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hβ0.le)
    exact (mul_le_mul hp1 hp2 hcβ_nn hP_pos.le).trans hP_small

/-- Unscaled norm-inflation construction on `(0, 1)`: for any `η > 0` and `N > 0`, there exist a
Schwartz-class, divergence-free initial velocity field `a : ℝ³ → ℝ³` with `‖a‖_{Ḃ^{-1, ∞}_∞} ≤ η`
and a bounded, jointly continuous mild Navier–Stokes solution `u` on `ℝ³ × (0, 1)` satisfying
`√(1 / 2) * |u x₀ (1 / 2) 0| ≥ N`. -/
private lemma exists_unscaled_besov_normInflation {η N : ℝ} (hη : 0 < η) (hN : 0 < N) :
    ∃ (a : E3 → E3) (u : E3 → ℝ → E3) (B : ℝ),
      0 ≤ B ∧
      (∀ j, ∃ φ : 𝓢(E3, ℝ), (fun x ↦ a x j) = φ) ∧
      (∀ x, ∑ j : Fin 3, fderiv ℝ (fun y ↦ a y j) x (EuclideanSpace.single j 1) = 0) ∧
      Continuous a ∧
      (∀ j, Continuous (Function.uncurry fun x t ↦ u x t j)) ∧
      (∀ x t j, |u x t j| ≤ B) ∧
      IsMildNavierStokesSolution 1 a u ∧
      vecHomBesovNegOneInftySeminorm a ≤ ENNReal.ofReal η ∧
      N ≤ Real.sqrt (1 / 2) * |u (EuclideanSpace.single 1 (1 / 8)) (1 / 2) 0| := by
  obtain ⟨α₀, γ, β, R₀, ρ, Λ, δ_I, τ, r,
    hα₀_pos, hα₁, h96α₀, hγ_pos, hγ1, hr1, hβ10,
    hR₀_pos, hρ_pos, hΛ_ge1, _hδI_pos, _hτ_pos,
    hρ_le1, hδI_le1, hτ_16, hτ_ρ8, hτ_d,
    hΛ_eq, hρ_R0, hρ_Lam, hδI_R0, hδI_Lam, hγ_I,
    hBQ0, hBQ12, hBQlow, hc₀Q_ge, h12_small, hA_small, hcβ_quad⟩ :=
    exists_inflation_params hη hN
  set K := gaussExpWeightConst
  set K₁ := gaussAbsExpWeightConst
  have hK_nn : 0 ≤ K := gaussExpWeightConst_pos.le
  have hK₁_nn : 0 ≤ K₁ := gaussAbsExpWeightConst_nonneg
  have hβ0 : 0 < β := by linarith only [hβ10]
  have hβ1 : 1 ≤ β := by linarith only [hβ10]
  set M₀ := α₀ * K * (3 * (4 : ℝ) ^ (r + 1) + 8)
  set M₁₂_hi := α₀ * γ * K * (3 * (4 : ℝ) ^ (r + 1) + 8) + (K₁ + 2 * K) * (6 * (r : ℝ))
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hM₁₂_nn : 0 ≤ M₁₂_hi := by dsimp only [M₁₂_hi]; positivity
  set cβ := 4 * Real.sqrt (2 * Real.pi / β)
  have hcβ_nn : 0 ≤ cβ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  set Q := α₀ ^ 2 * γ * (r : ℝ)
  set A_err := 16 * (M₀ + M₁₂_hi + 1) ^ 2 + 25000 * (K + K₁ + 1) ^ 2 * ((r : ℝ) + 1)
  set U₁ := inflationLinearPath α₀ γ hβ0 r
  obtain ⟨hM12, hB0_raw, hB12_raw, hlow⟩ :=
    inflation_simplified_bounds hα₀_pos.le hα₁ hγ_pos.le hγ1 hβ10 hr1
  set I₀ := 34 * α₀ * K
  set I₁₂ := 58 * α₀ * γ * K + 12 * α₀ * β⁻¹ * K₁
  have hI₁₂_le : I₁₂ ≤ δ_I := by
    have hI_eq : I₁₂ = 58 * α₀ * γ * K + 12 * α₀ * β⁻¹ * K₁ := rfl
    linarith only [hI_eq, hγ_I, h12_small, hτ_d]
  have hI₁₂_le1 : I₁₂ ≤ 1 / 16 := hI₁₂_le.trans hδI_le1
  set B₀ := 3500 * K ^ 2 * Q + A_err * (cβ + β⁻¹)
  set B₁₂ := 3400 * K ^ 2 * γ * Q + A_err * (cβ + β⁻¹)
  obtain ⟨hcβ_self12, hcβ_self0, hcon0, hcon12⟩ :=
    contraction_quad_bounds hM₀_nn hM₁₂_nn hR₀_pos hρ_pos hΛ_ge1 hcβ_nn hI₁₂_le hI₁₂_le1 hρ_le1
      hτ_16 hδI_Lam hρ_Lam hΛ_eq hcβ_quad
  have hrem0_core : (I₀ + 2 * I₁₂ + 2 * R₀ + 2 * ρ) * ρ + R₀ * I₁₂ ≤ 3 / 16 := by
    have h1 : I₀ + 2 * I₁₂ + 2 * R₀ + 2 * ρ ≤ I₀ + 2 * R₀ + 4 := by
      linarith only [hI₁₂_le1, hρ_le1]
    have hm1 := mul_le_mul_of_nonneg_right h1 hρ_pos.le
    have hm2 : R₀ * I₁₂ ≤ R₀ * δ_I := mul_le_mul_of_nonneg_left hI₁₂_le hR₀_pos.le
    linarith only [hm1, hm2, hρ_R0, hδI_R0]
  have hself0 : B₀ + 2 * cβ * ((M₀ + M₁₂_hi) * R₀ + (R₀ + ρ) * (M₀ + R₀)) +
      (I₀ + 2 * I₁₂ + 2 * R₀ + 2 * ρ) * ρ + R₀ * I₁₂ ≤ R₀ := by
    have hB0_eq : B₀ = 3500 * K ^ 2 * Q + A_err * (cβ + β⁻¹) := rfl
    linarith only [hB0_eq, hBQ0, hA_small, hcβ_self0, hrem0_core, hτ_16]
  have hself12 : B₁₂ + 4 * cβ * ((M₀ + M₁₂_hi) * R₀ + M₀ * ρ + (R₀ + ρ) * (M₀ + R₀) +
      R₀ * (M₁₂_hi + ρ)) + 4 * (I₁₂ + ρ) * ρ ≤ ρ := by
    have h4 : 4 * (I₁₂ + ρ) * ρ ≤ (3 / 8) * ρ := by
      have hi : 4 * (I₁₂ + ρ) ≤ 3 / 8 := by linarith only [hI₁₂_le1, hρ_le1]
      exact mul_le_mul_of_nonneg_right hi hρ_pos.le
    have hB12_eq : B₁₂ = 3400 * K ^ 2 * γ * Q + A_err * (cβ + β⁻¹) := rfl
    linarith only [hB12_eq, hBQ12, hA_small, hcβ_self12, h4, hτ_ρ8, hρ_pos]
  -- Extract the fixed point `Y` and construct the physical-space mild solution `u`.
  obtain ⟨Y, hY_herm, _hY0, _hY12, hY_fix, hY_rem⟩ :=
    exists_fixedPoint_weightedOseen hβ0 (isHermitianPath_inflationLinearPath α₀ γ hβ0 r)
      hR₀_pos.le hρ_pos.le hΛ_ge1
      (norm_inflationLinearPath_zero_le hα₀_pos.le hγ_pos.le hβ1 r)
      hM12
      (integral_rpow_half_norm_inflationLinearPath_zero_le hα₀_pos.le hγ_pos.le hβ1 r)
      (integral_rpow_half_norm_inflationLinearPath_one_add_two_le hα₀_pos.le hγ_pos.le hβ1 r)
      hB0_raw hB12_raw hself0 hself12 hcon0 hcon12
  set a := inflationDataVec α₀ γ hβ0 r
  set u := unweightedVelocity hβ0.le (U₁ + Y)
  refine ⟨a, u, ‖U₁ + Y‖, norm_nonneg _,
    fun j ↦ ⟨inflationDataSchwartz α₀ γ hβ0 r j, rfl⟩,
    inflationDataVec_div_eq_zero α₀ γ hβ0 r,
    continuous_inflationDataVec α₀ γ hβ0 r,
    continuous_uncurry_unweightedVelocity_coord hβ0.le (U₁ + Y),
    abs_unweightedVelocity_le hβ0.le (U₁ + Y),
    isMildNavierStokesSolution_unweightedVelocity hβ0 r hY_herm hY_fix, ?_, ?_⟩
  · exact (vecHomBesovNegOneInftySeminorm_inflationDataVec_le hα₀_pos.le hγ_pos.le hγ1 hβ1 r
      ).trans (ENNReal.ofReal_le_ofReal h96α₀)
  · set tHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    set x₀ : E3 := EuclideanSpace.single 1 (1 / 8)
    have hcl : clamp01Icc (1 / 2 : ℝ) = tHalf :=
      Subtype.ext (clamp01_eq_of_mem ⟨by norm_num, by norm_num⟩)
    set L := evalUnweightedFourierInvCLM hβ0.le (tHalf.2.2.trans (by norm_num)) x₀
    have hu_val : u x₀ (1 / 2) 0 =
        (L (U₁ tHalf 0)).re + (L (weightedOseenBilinear hβ0.le U₁ U₁ tHalf 0)).re +
          (L (Y tHalf 0 - weightedOseenBilinear hβ0.le U₁ U₁ tHalf 0)).re := by
      simp only [u, unweightedVelocity_apply, hcl]
      change (L (U₁ tHalf 0 + Y tHalf 0)).re = _
      rw [show U₁ tHalf 0 + Y tHalf 0 = U₁ tHalf 0 + weightedOseenBilinear hβ0.le U₁ U₁ tHalf 0 +
          (Y tHalf 0 - weightedOseenBilinear hβ0.le U₁ U₁ tHalf 0) by abel,
        map_add, map_add, Complex.add_re, Complex.add_re]
    have hL_U1 : -(11 * α₀ * K) ≤ (L (U₁ tHalf 0)).re := by
      have hab : |(L (U₁ tHalf 0)).re| ≤ 11 * α₀ * K :=
        (Complex.abs_re_le_norm _).trans ((norm_evalUnweightedFourierInvCLM_apply_le _ _ _ _).trans
          (norm_inflationLinearPath_half_zero_le hα₀_pos.le hβ1 r))
      linarith only [(abs_le.mp hab).1]
    have hL_rem : -(1 / 4 : ℝ) ≤
        (L (Y tHalf 0 - weightedOseenBilinear hβ0.le U₁ U₁ tHalf 0)).re := by
      have hab : |(L (Y tHalf 0 - weightedOseenBilinear hβ0.le U₁ U₁ tHalf 0)).re| ≤ 1 / 4 := by
        refine (Complex.abs_re_le_norm _).trans ((norm_evalUnweightedFourierInvCLM_apply_le
          _ _ _ _).trans ((hY_rem tHalf).trans ?_))
        linarith only [hcβ_self0, hrem0_core, hτ_16]
      linarith only [(abs_le.mp hab).1]
    have hL_U2 : 2 * N + 11 * α₀ * K + 3 - 9 / 16 ≤
        (L (weightedOseenBilinear hβ0.le U₁ U₁ tHalf 0)).re := by
      have hlow' : (Real.exp (-9) / (12288000 * Real.pi ^ 2)) * Q -
          (900 * K ^ 2 * γ * Q + 616 * K ^ 2 * γ + A_err * (cβ + β⁻¹)) ≤
          (L (weightedOseenBilinear hβ0.le U₁ U₁ tHalf 0)).re := hlow
      have hQ_eq : Q = α₀ ^ 2 * γ * (r : ℝ) := rfl
      linarith only [hlow', hQ_eq ▸ hc₀Q_ge, hQ_eq ▸ hBQlow, hA_small, hτ_16]
    have hu_ge : 2 * N ≤ u x₀ (1 / 2) 0 := by
      rw [hu_val]
      linarith only [hL_U1, hL_rem, hL_U2]
    have habs_ge : 2 * N ≤ |u x₀ (1 / 2) 0| := hu_ge.trans (le_abs_self _)
    have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    calc N = (1 / 2 : ℝ) * (2 * N) := by ring
      _ ≤ Real.sqrt (1 / 2) * |u x₀ (1 / 2) 0| :=
          mul_le_mul hsqrt_ge habs_ge (by positivity) (Real.sqrt_nonneg _)

/-- **Bourgain–Pavlović 3D Navier–Stokes norm inflation in `Ḃ^{-1, ∞}_∞`**
(`\label{thm:uhc-ns-well-ill-posed}`(ii)): for every `ε > 0`, there exist a short time horizon
`T₀ ∈ (0, ε)`, a Schwartz-class divergence-free initial velocity field `a : ℝ³ → ℝ³` with
`‖a‖_{Ḃ^{-1, ∞}_∞} ≤ ε`, and a bounded, jointly continuous (hence jointly measurable) mild
Navier–Stokes solution `u` on `ℝ³ × (0, T₀)` whose weighted `L^∞` norm on `(0, T₀)` satisfies
`sup_{x, 0 < t < T₀} √t |u(x, t)_0| ≥ ε⁻¹` while remaining finite (`< ⊤`). -/
theorem exists_mildNavierStokes_besov_normInflation {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (T₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < T₀ ∧ T₀ < ε ∧
      (∀ j, ∃ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ), (fun x ↦ a x j) = φ) ∧
      (∀ x, ∑ j : Fin 3,
        fderiv ℝ (fun y ↦ a y j) x (EuclideanSpace.single j (1 : ℝ)) = 0) ∧
      AEStronglyMeasurable a volume ∧
      (∀ j, AEStronglyMeasurable (Function.uncurry fun x t ↦ u x t j)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) ∧
      IsMildNavierStokesSolution (ENNReal.ofReal T₀) a u ∧
      vecHomBesovNegOneInftySeminorm a ≤ ENNReal.ofReal ε ∧
      ENNReal.ofReal ε⁻¹ ≤ ⨆ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (_ : 0 < t) (_ : t < T₀),
        ENNReal.ofReal (Real.sqrt t * |u x t 0|) ∧
      (∀ j, (⨆ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (_ : 0 < t)
        (_ : ENNReal.ofReal t < ENNReal.ofReal T₀),
          ENNReal.ofReal (Real.sqrt t * |u x t j|)) < ⊤) := by
  obtain ⟨a₀, u₀, B, hB_nn, ha₀_sch, ha₀_div, _ha₀_cont, hu₀_cont, hu₀_bdd,
      hu₀_mild, ha₀_besov, hu₀_large⟩ :=
    exists_unscaled_besov_normInflation hε (inv_pos.mpr hε)
  set c : ℝ := Real.sqrt (2 / ε) + 1
  have hc : 0 < c := by positivity
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  set T₀ : ℝ := 1 / c ^ 2
  have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; positivity
  have hT₀_lt : T₀ < ε := by
    have hc_gt : Real.sqrt (2 / ε) < c := by dsimp only [c]; linarith
    have hc2_gt : 2 / ε < c ^ 2 := by
      have hsq := pow_lt_pow_left₀ hc_gt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h1 : 1 / c ^ 2 < ε / 2 := by
      rw [div_lt_div_iff₀ hc2 zero_lt_two]
      have hm := (div_lt_iff₀ hε).mp hc2_gt
      linarith
    dsimp only [T₀]; linarith
  have hT_eq : (1 : ℝ≥0∞) / ENNReal.ofReal (c ^ 2) = ENNReal.ofReal T₀ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hc2]
  set a := criticalInitialRescale c a₀
  set u := criticalVelocityRescale c u₀
  obtain ⟨ha_sch, ha_div⟩ := schwartz_and_divFree_criticalInitialRescale hc.ne' ha₀_sch ha₀_div
  have ha_cont : Continuous a := by
    change Continuous fun x : E3 ↦ c • a₀ (c • x)
    fun_prop
  have hu_cont (j : Fin 3) : Continuous (Function.uncurry fun x t ↦ u x t j) := by
    have hmap : Continuous (fun p : E3 × ℝ ↦ (c • p.1, c ^ 2 * p.2)) := by fun_prop
    have hcomp : Continuous (fun p : E3 × ℝ ↦ c * (Function.uncurry fun x t ↦ u₀ x t j)
        (c • p.1, c ^ 2 * p.2)) := continuous_const.mul ((hu₀_cont j).comp hmap)
    exact hcomp.congr fun ⟨x, t⟩ ↦ by simp [u, criticalVelocityRescale_apply, Function.uncurry]
  refine ⟨a, T₀, u, hT₀_pos, hT₀_lt, ha_sch, ha_div, ha_cont.aestronglyMeasurable,
    fun j ↦ (hu_cont j).aestronglyMeasurable, ?_, ?_, ?_, ?_⟩
  · rw [← hT_eq]
    exact (isMildNavierStokesSolution_criticalRescale_iff hc).mpr hu₀_mild
  · rw [vecHomBesovNegOneInftySeminorm_criticalInitialRescale hc]
    exact ha₀_besov
  · set x₁ : E3 := c⁻¹ • EuclideanSpace.single 1 (1 / 8)
    set t₁ : ℝ := (1 / 2) / c ^ 2
    have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; positivity
    have ht₁_lt : t₁ < T₀ := by dsimp only [t₁, T₀]; exact div_lt_div_of_pos_right (by norm_num) hc2
    have hval : Real.sqrt t₁ * |u x₁ t₁ 0| =
        Real.sqrt (1 / 2) * |u₀ (EuclideanSpace.single 1 (1 / 8)) (1 / 2) 0| := by
      simp only [u, criticalVelocityRescale_apply, PiLp.smul_apply, smul_eq_mul, x₁, t₁,
        smul_inv_smul₀ hc.ne', mul_div_cancel₀ _ hc2.ne']
      rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hc.le, abs_mul, abs_of_pos hc]
      field_simp [hc.ne']
    refine (ENNReal.ofReal_le_ofReal hu₀_large).trans ?_
    rw [← hval]
    exact le_iSup₂_of_le x₁ t₁ (le_iSup₂_of_le ht₁_pos ht₁_lt le_rfl)
  · intro j
    have hle : (⨆ (x : E3) (t : ℝ) (_ : 0 < t) (_ : ENNReal.ofReal t < ENNReal.ofReal T₀),
        ENNReal.ofReal (Real.sqrt t * |u x t j|)) ≤
        ENNReal.ofReal (Real.sqrt T₀ * (c * B)) := by
      refine iSup₂_le fun x t ↦ iSup₂_le fun ht htT₀ ↦ ENNReal.ofReal_le_ofReal ?_
      have ht_lt : t < T₀ := (ENNReal.ofReal_lt_ofReal_iff hT₀_pos).mp htT₀
      have h1 : Real.sqrt t ≤ Real.sqrt T₀ := Real.sqrt_le_sqrt ht_lt.le
      have h2 : |u x t j| ≤ c * B := by
        simp only [u, criticalVelocityRescale_apply, PiLp.smul_apply, smul_eq_mul,
          abs_mul, abs_of_pos hc]
        exact mul_le_mul_of_nonneg_left (hu₀_bdd _ _ j) hc.le
      exact mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
    exact hle.trans_lt ENNReal.ofReal_lt_top

/-- **Supercritical Kato ill-posedness of 3D incompressible Navier–Stokes for `α > 0`**
(`\label{thm:uhc-ns-well-ill-posed}`(ii)): for every `α > 0` (in particular every `α ∈ (0, 1)`) and
every `ε > 0`, there exist a time `T₀ ∈ (0, ε)`, a Schwartz-class divergence-free initial velocity
field `a : ℝ³ → ℝ³` with `vecHeatCarlesonInitialSeminorm α ⊤ a ≤ ENNReal.ofReal ε`, and a jointly
measurable mild Navier–Stokes solution `u` on `ℝ³ × (0, T₀)` belonging to `X_{3 + 2α, T₀}`
(`vecKatoSolutionSeminorm α (ENNReal.ofReal T₀) u < ⊤`) and obeying
`ENNReal.ofReal ε⁻¹ ≤ vecKatoSolutionSeminorm α (ENNReal.ofReal T₀) u`. -/
theorem exists_mildNavierStokes_kato_illPosedness {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (T₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < T₀ ∧ T₀ < ε ∧
      (∀ j, ∃ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ), (fun x ↦ a x j) = φ) ∧
      (∀ x, ∑ j : Fin 3,
        fderiv ℝ (fun y ↦ a y j) x (EuclideanSpace.single j (1 : ℝ)) = 0) ∧
      AEStronglyMeasurable a volume ∧
      (∀ j, AEStronglyMeasurable (Function.uncurry fun x t ↦ u x t j)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) ∧
      IsMildNavierStokesSolution (ENNReal.ofReal T₀) a u ∧
      vecHeatCarlesonInitialSeminorm α ⊤ a ≤ ENNReal.ofReal ε ∧
      vecKatoSolutionSeminorm α (ENNReal.ofReal T₀) u < ⊤ ∧
      ENNReal.ofReal ε⁻¹ ≤ vecKatoSolutionSeminorm α (ENNReal.ofReal T₀) u := by
  set C_emb : ℝ := Real.sqrt (volume.real (ball (0 : E3) 1) / α) + 1
  have hC_pos : 0 < C_emb := by positivity
  have hsq_nn := Real.sqrt_nonneg (volume.real (ball (0 : E3) 1) / α)
  have hC_ge1 : 1 ≤ C_emb := by dsimp only [C_emb]; linarith
  set η : ℝ := ε / C_emb
  have hη_pos : 0 < η := div_pos hε hC_pos
  have hη_le_ε : η ≤ ε := div_le_self hε.le hC_ge1
  obtain ⟨a, T₀, u, hT₀_pos, hT₀_lt_η, ha_sch, ha_div, ha_meas, hu_meas, hu_mild,
      ha_besov, hu_sup, hu_fin⟩ :=
    exists_mildNavierStokes_besov_normInflation hη_pos
  refine ⟨a, T₀, u, hT₀_pos, hT₀_lt_η.trans_le hη_le_ε, ha_sch, ha_div, ha_meas, hu_meas,
    hu_mild, ?_, ?_, ?_⟩
  · calc vecHeatCarlesonInitialSeminorm α ⊤ a
      _ ≤ ENNReal.ofReal (Real.sqrt (volume.real (ball (0 : E3) 1) / α)) *
            vecHomBesovNegOneInftySeminorm a :=
          vecHeatCarlesonInitialSeminorm_le_vecHomBesovNegOneInftySeminorm hα ⊤ a
      _ ≤ ENNReal.ofReal C_emb * ENNReal.ofReal η :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by dsimp only [C_emb]; linarith)) ha_besov
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul hC_pos.le, mul_div_cancel₀ _ hC_pos.ne']
  · refine (vecKatoSolutionSeminorm_le_of_iSup_sqrt hα (ENNReal.ofReal T₀) u).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.mpr fun j _ ↦ hu_fin j)
  · have hε_inv_le : ENNReal.ofReal ε⁻¹ ≤ ENNReal.ofReal η⁻¹ :=
      ENNReal.ofReal_le_ofReal ((inv_le_inv₀ hε hη_pos).mpr hη_le_ε)
    refine (hε_inv_le.trans hu_sup).trans ?_
    refine iSup₂_le fun x t ↦ iSup₂_le fun ht htT₀ ↦ ?_
    have ht_enn : ENNReal.ofReal t < ENNReal.ofReal T₀ :=
      (ENNReal.ofReal_lt_ofReal_iff hT₀_pos).mpr htT₀
    have h0_le : katoSolutionSeminorm α (ENNReal.ofReal T₀) (fun y s ↦ u y s 0) ≤
        vecKatoSolutionSeminorm α (ENNReal.ofReal T₀) u := by
      rw [vecKatoSolutionSeminorm_def]
      exact Finset.single_le_sum
        (f := fun j : Fin 3 ↦ katoSolutionSeminorm α (ENNReal.ofReal T₀) (fun y s ↦ u y s j))
        (fun _ _ ↦ bot_le) (Finset.mem_univ (0 : Fin 3))
    exact (le_katoSolutionSeminorm_sup x ht ht_enn).trans h0_le

end NormInflation

end MeasureTheory
