module

public import PaperLib.Analysis.PDE.BiharmonicVirialFunctional

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Localized Virial Derivative and Regularized Strong IBNLS Virial Identity

This module defines the localized virial derivative expression `virialDerivRHS` on `H^{2}(E, ℂ)`,
its `(ε, δ)`-regularization `virialDerivRHSReg`, and the smooth `(ε, δ)`-regularized solution
predicate `IsSmoothRegIBNLSSolution`, and proves the regularized strong virial identity
`virial_identity_of_strong` and its interval-integral form under standard Lean axioms.

## Main declarations

* `BiharmonicSchrodinger.virialDerivRHS`, `BiharmonicSchrodinger.virialDerivRHS_def`,
  `BiharmonicSchrodinger.virialDerivRHS_zero`
* `BiharmonicSchrodinger.virialDerivRHSReg`, `BiharmonicSchrodinger.virialDerivRHSReg_def`
* `BiharmonicSchrodinger.IsSmoothRegIBNLSSolution`,
  `BiharmonicSchrodinger.isSmoothRegIBNLSSolution_def`
* `BiharmonicSchrodinger.virial_identity_of_strong`,
  `BiharmonicSchrodinger.virial_intervalIntegral_of_strong`,
  `BiharmonicSchrodinger.intervalIntegrable_virialDerivRHSReg_of_strong`
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter Function InnerProductSpace MeasureTheory Metric Module PaperLib.Analysis.PDE
  PaperLib.Analysis.Sobolev Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal Gradient Laplacian Real RealInnerProductSpace
  Topology

section VirialDerivSection

/-- Right-hand side of the localized virial derivative identity on
`H^{2}(EuclideanSpace ℝ (Fin N), ℂ)`. -/
def virialDerivRHS (N : ℕ) (b : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) : ℝ :=
  -4 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
      Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) *
        sobolevH2Partial (EuclideanSpace.single j 1) u x *
        starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) u x)).re +
  (∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value u x‖ ^ 2) +
  8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
      Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) *
        sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) u x *
        starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) u x)).re -
  2 * (∫ x, Δ (Δ φ) x * ∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2) -
  ((8 - 2 * b) / ((N : ℝ) - b)) *
    (∫ x, Δ φ x * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp N b)) -
  ((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b)) *
    (∫ x, (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) *
      (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp N b))

/-- Definitional unfolding of `BiharmonicSchrodinger.virialDerivRHS`. -/
theorem virialDerivRHS_def (N : ℕ) (b : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) :
    virialDerivRHS N b φ u =
      -4 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
          Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            sobolevH2Partial (EuclideanSpace.single j 1) u x *
            starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) u x)).re +
      (∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value u x‖ ^ 2) +
      8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
          Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) u x *
            starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) u x)).re -
      2 * (∫ x, Δ (Δ φ) x * ∑ j : Fin N,
          ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2) -
      ((8 - 2 * b) / ((N : ℝ) - b)) *
        (∫ x, Δ φ x * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp N b)) -
      ((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b)) *
        (∫ x, (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) *
          (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp N b)) := by
  rw [virialDerivRHS]

/-- `virialDerivRHS` vanishes at `0` for `5 ≤ N` and `b ≤ 4`. -/
@[simp]
theorem virialDerivRHS_zero {N : ℕ} (hN : 5 ≤ N) {b : ℝ} (hb4 : b ≤ 4)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) : virialDerivRHS N b φ 0 = 0 := by
  have hp_pos : 0 < rellichSobolevExp N b := rellichSobolevExp_pos hN hb4
  have hval0 : (sobolevH2Value (0 : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) :
      EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume] fun _ ↦ 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℂ 2 volume
  have hpart0 : ∀ j : Fin N, (sobolevH2Partial (EuclideanSpace.single j 1)
      (0 : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume]
      fun _ ↦ 0 := fun j ↦ by
    rw [map_zero]; exact Lp.coeFn_zero ℂ 2 volume
  have hsec0 : ∀ i j : Fin N, (sobolevH2SecondPartial (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) (0 : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) :
      EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume] fun _ ↦ 0 := fun i j ↦ by
    rw [map_zero]; exact Lp.coeFn_zero ℂ 2 volume
  have h1 : ∀ j k : Fin N, (∫ x : EuclideanSpace ℝ (Fin N),
      Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) *
        sobolevH2Partial (EuclideanSpace.single j 1) (0 : H^{2}(_, ℂ)) x *
        starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) (0 : H^{2}(_, ℂ)) x)) = 0 :=
    fun j k ↦ by
      have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦
          Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            sobolevH2Partial (EuclideanSpace.single j 1) (0 : H^{2}(_, ℂ)) x *
            starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) (0 : H^{2}(_, ℂ)) x))
          =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hpart0 j] with x hx
        rw [hx, mul_zero, zero_mul]
      rw [integral_congr_ae hae, integral_zero]
  have h2 : ∫ x : EuclideanSpace ℝ (Fin N),
      Δ (Δ (Δ φ)) x * ‖sobolevH2Value (0 : H^{2}(_, ℂ)) x‖ ^ 2 = 0 := by
    have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦
        Δ (Δ (Δ φ)) x * ‖sobolevH2Value (0 : H^{2}(_, ℂ)) x‖ ^ 2) =ᵐ[volume]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hval0] with x hx
      rw [hx, norm_zero, sq, mul_zero, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  have h3 : ∀ i j k : Fin N, (∫ x : EuclideanSpace ℝ (Fin N),
      Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) *
        sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
          (0 : H^{2}(_, ℂ)) x *
        starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) (0 : H^{2}(_, ℂ)) x)) = 0 := fun i j k ↦ by
    have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦
        Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) *
          sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
            (0 : H^{2}(_, ℂ)) x *
          starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) (0 : H^{2}(_, ℂ)) x)) =ᵐ[volume]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [hsec0 i k] with x hx
      rw [hx, mul_zero, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  have h4 : ∫ x : EuclideanSpace ℝ (Fin N),
      Δ (Δ φ) x * ∑ j : Fin N,
        ‖sobolevH2Partial (EuclideanSpace.single j 1) (0 : H^{2}(_, ℂ)) x‖ ^ 2 = 0 := by
    have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦
        Δ (Δ φ) x * ∑ j : Fin N,
          ‖sobolevH2Partial (EuclideanSpace.single j 1) (0 : H^{2}(_, ℂ)) x‖ ^ 2) =ᵐ[volume]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_all_iff.2 hpart0] with x hx
      have hs : ∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1)
          (0 : H^{2}(_, ℂ)) x‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hx j, norm_zero, sq, mul_zero]
      rw [hs, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  have h5 : ∫ x : EuclideanSpace ℝ (Fin N),
      Δ φ x * (‖x‖ ^ (-b) * ‖sobolevH2Value (0 : H^{2}(_, ℂ)) x‖ ^ rellichSobolevExp N b) =
      0 := by
    have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦
        Δ φ x * (‖x‖ ^ (-b) * ‖sobolevH2Value (0 : H^{2}(_, ℂ)) x‖ ^ rellichSobolevExp N b))
        =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hval0] with x hx
      rw [hx, norm_zero, Real.zero_rpow hp_pos.ne', mul_zero, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  have h6 : ∫ x : EuclideanSpace ℝ (Fin N),
      (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) *
        (‖x‖ ^ (-b) * ‖sobolevH2Value (0 : H^{2}(_, ℂ)) x‖ ^ rellichSobolevExp N b) = 0 := by
    have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦
        (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) *
          (‖x‖ ^ (-b) * ‖sobolevH2Value (0 : H^{2}(_, ℂ)) x‖ ^ rellichSobolevExp N b))
        =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hval0] with x hx
      rw [hx, norm_zero, Real.zero_rpow hp_pos.ne', mul_zero, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  rw [virialDerivRHS_def]
  simp_rw [h1, h3]
  rw [h2, h4, h5, h6]
  simp

/-- Regularized `(ε, δ)` version of the localized virial derivative right-hand side on
`H^{2}(EuclideanSpace ℝ (Fin N), ℂ)`. -/
def virialDerivRHSReg (N : ℕ) (b ε δ : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) : ℝ :=
  -4 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
      Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) *
        sobolevH2Partial (EuclideanSpace.single j 1) u x *
        starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) u x)).re +
  (∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value u x‖ ^ 2) +
  8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
      Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) *
        sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) u x *
        starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) u x)).re -
  2 * (∫ x, Δ (Δ φ) x * ∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2) +
  2 * (∫ x, Δ φ x * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
    ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
      ((‖sobolevH2Value u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
        (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) -
     (‖sobolevH2Value u x‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) *
       ‖sobolevH2Value u x‖ ^ 2)) +
  2 * (∫ x, (-b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ) *
    ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
      ((‖sobolevH2Value u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
        (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)))))

/-- Definitional unfolding of `BiharmonicSchrodinger.virialDerivRHSReg`. -/
theorem virialDerivRHSReg_def (N : ℕ) (b ε δ : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) :
    virialDerivRHSReg N b ε δ φ u =
      -4 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
          Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            sobolevH2Partial (EuclideanSpace.single j 1) u x *
            starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) u x)).re +
      (∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value u x‖ ^ 2) +
      8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
          Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) u x *
            starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) u x)).re -
      2 * (∫ x, Δ (Δ φ) x * ∑ j : Fin N,
          ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2) +
      2 * (∫ x, Δ φ x * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
        ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
          ((‖sobolevH2Value u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
            (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) -
         (‖sobolevH2Value u x‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) *
           ‖sobolevH2Value u x‖ ^ 2)) +
      2 * (∫ x, (-b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ) *
        ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
          ((‖sobolevH2Value u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
            (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))))) := by
  rw [virialDerivRHSReg]

end VirialDerivSection

section StrongRegularizedVirial

/-- Smooth `(ε, δ)`-regularized solution predicate on `[0, T]` for
`i ∂_t U + Δ² U = (‖x‖² + ε²)^{-b/2} (|U|² + δ²)^{(4-b)/(N-4)} U`. -/
def IsSmoothRegIBNLSSolution (N : ℕ) (b ε δ T : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ContDiff ℝ 5 U ∧
    (∀ t : ℝ, t ∈ Set.Icc 0 T → MemLp (fun x ↦ U (t, x)) 2 volume) ∧
    (∀ t : ℝ, t ∈ Set.Icc 0 T → MemLp (Δ (fun x ↦ U (t, x))) 2 volume) ∧
    (∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : EuclideanSpace ℝ (Fin N),
      Complex.I * deriv (fun τ ↦ U (τ, x)) t + Δ (Δ (fun y ↦ U (t, y))) x =
        Complex.ofReal ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          ((‖U (t, x)‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)))) * U (t, x))

/-- Definitional unfolding of `BiharmonicSchrodinger.IsSmoothRegIBNLSSolution`. -/
theorem isSmoothRegIBNLSSolution_def (N : ℕ) (b ε δ T : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ) :
    IsSmoothRegIBNLSSolution N b ε δ T U ↔
      ContDiff ℝ 5 U ∧
        (∀ t : ℝ, t ∈ Set.Icc 0 T → MemLp (fun x ↦ U (t, x)) 2 volume) ∧
        (∀ t : ℝ, t ∈ Set.Icc 0 T → MemLp (Δ (fun x ↦ U (t, x))) 2 volume) ∧
        (∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : EuclideanSpace ℝ (Fin N),
          Complex.I * deriv (fun τ ↦ U (τ, x)) t + Δ (Δ (fun y ↦ U (t, y))) x =
            Complex.ofReal ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
              ((‖U (t, x)‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)))) * U (t, x)) := by
  rw [IsSmoothRegIBNLSSolution]

/-- A smooth `(ε, δ)`-regularized solution is `C^5` on space-time. -/
theorem IsSmoothRegIBNLSSolution.contDiff {N : ℕ} {b ε δ T : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} (hU : IsSmoothRegIBNLSSolution N b ε δ T U) :
    ContDiff ℝ 5 U :=
  ((isSmoothRegIBNLSSolution_def N b ε δ T U).1 hU).1

/-- Each time slice `t ∈ [0, T]` of a smooth regularized solution belongs to `L²`. -/
theorem IsSmoothRegIBNLSSolution.memLp {N : ℕ} {b ε δ T : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} (hU : IsSmoothRegIBNLSSolution N b ε δ T U)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) : MemLp (fun x ↦ U (t, x)) 2 volume :=
  ((isSmoothRegIBNLSSolution_def N b ε δ T U).1 hU).2.1 t ht

/-- Each time slice `t ∈ [0, T]` of a smooth regularized solution has `L²` Laplacian. -/
theorem IsSmoothRegIBNLSSolution.memLp_laplacian {N : ℕ} {b ε δ T : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} (hU : IsSmoothRegIBNLSSolution N b ε δ T U)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) : MemLp (Δ (fun x ↦ U (t, x))) 2 volume :=
  ((isSmoothRegIBNLSSolution_def N b ε δ T U).1 hU).2.2.1 t ht

/-- Pointwise `(ε, δ)`-regularized biharmonic NLS equation on `[0, T] × ℝ^N`. -/
theorem IsSmoothRegIBNLSSolution.pde {N : ℕ} {b ε δ T : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} (hU : IsSmoothRegIBNLSSolution N b ε δ T U)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin N)) :
    Complex.I * deriv (fun τ ↦ U (τ, x)) t + Δ (Δ (fun y ↦ U (t, y))) x =
      Complex.ofReal ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
        ((‖U (t, x)‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)))) * U (t, x) :=
  ((isSmoothRegIBNLSSolution_def N b ε δ T U).1 hU).2.2.2 t ht x

private lemma continuous_finset_sum {ι α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    have hsum : (fun x ↦ ∑ k ∈ insert i s, f k x) =
        fun x ↦ f i x + ∑ k ∈ s, f k x := by
      funext x; exact Finset.sum_insert his
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma hasCompactSupport_finset_sum {ι α M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x : α ↦ ∑ i ∈ (∅ : Finset ι), f i x) = (0 : α → M) := by
      funext x; simp
    rw [h0]
    exact HasCompactSupport.zero
  | @insert i s his ih =>
    have hsum : (fun x ↦ ∑ k ∈ insert i s, f k x) =
        fun x ↦ f i x + ∑ k ∈ s, f k x := by
      funext x; exact Finset.sum_insert his
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma morawetzAction_const_smul {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (c : ℂ) {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : ContDiff ℝ 1 u)
    (x : EuclideanSpace ℝ (Fin N)) :
    morawetzAction N φ (fun y ↦ c * u y) x = c * morawetzAction N φ u x := by
  have hfd : ∀ y, fderiv ℝ (fun z ↦ c * u z) y = c • fderiv ℝ u y := fun y ↦
    ((hu.differentiable one_ne_zero y).hasFDerivAt.const_mul c).fderiv
  rw [morawetzAction_apply, morawetzAction_apply, mul_add, mul_left_comm c 2]
  congr 1
  · rw [← mul_assoc]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfd x, smul_apply, smul_eq_mul]
    ring
  · ring

private lemma virial_time_deriv_polarization {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport (∇ φ))
    {u v : EuclideanSpace ℝ (Fin N) → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    -2 * (∫ x, ((∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          fderiv ℝ v x (EuclideanSpace.single j 1)) * starRingEnd ℂ (u x) +
        (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          fderiv ℝ u x (EuclideanSpace.single j 1)) * starRingEnd ℂ (v x))).im =
      -2 * (∫ x, starRingEnd ℂ (Complex.I * v x) * morawetzAction N φ u x).re := by
  have hφ_cd : ∀ j : Fin N, ContDiff ℝ 1 (partialDeriv j φ) := fun j ↦
    ContDiff.partialDeriv hφ (m := 1) (by norm_num) j
  have hφ_cs : ∀ j : Fin N, HasCompactSupport (partialDeriv j φ) :=
    hasCompactSupport_partialDeriv_of_gradient hsupp
  have hint_mix : ∀ a b : EuclideanSpace ℝ (Fin N) → ℂ, ContDiff ℝ 1 a → ContDiff ℝ 1 b →
      Integrable (fun x ↦ (∑ j : Fin N,
        Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          fderiv ℝ a x (EuclideanSpace.single j 1)) * starRingEnd ℂ (b x)) volume :=
    fun a b ha hb ↦ by
      have hcont : Continuous (fun x ↦ (∑ j : Fin N,
          Complex.ofReal (partialDeriv j φ x) * partialDeriv j a x) *
          starRingEnd ℂ (b x)) :=
        (continuous_finset_sum Finset.univ fun j _ ↦
          (Complex.continuous_ofReal.comp (hφ_cd j).continuous).mul
            (ContDiff.partialDeriv ha (m := 0) (by norm_num) j).continuous).mul
          (Complex.conjCLE.continuous.comp hb.continuous)
      have hcs : HasCompactSupport (fun x ↦ (∑ j : Fin N,
          Complex.ofReal (partialDeriv j φ x) * partialDeriv j a x) *
          starRingEnd ℂ (b x)) :=
        ((hasCompactSupport_finset_sum Finset.univ fun j _ ↦
          (hφ_cs j).comp_left Complex.ofReal_zero |>.mul_right)).mul_right
      simpa only [partialDeriv_apply] using hcont.integrable_of_hasCompactSupport hcs
  have hint_mor : ∀ a b : EuclideanSpace ℝ (Fin N) → ℂ, ContDiff ℝ 1 a → ContDiff ℝ 1 b →
      Integrable (fun x ↦ starRingEnd ℂ (a x) * (Complex.I * morawetzAction N φ b x)) volume :=
    fun a b ha hb ↦ by
      have hDu : Continuous (morawetzAction N φ b) := by
        rw [morawetzAction_def]
        exact (continuous_const.mul (continuous_finset_sum Finset.univ fun j _ ↦
          (Complex.continuous_ofReal.comp (hφ_cd j).continuous).mul
            (ContDiff.partialDeriv hb (m := 0) (by norm_num) j).continuous)).add
          ((Complex.continuous_ofReal.comp (hφ.laplacian (m := 0) (by norm_num)).continuous).mul
            hb.continuous)
      have hcont :
          Continuous (fun x ↦ starRingEnd ℂ (a x) * (Complex.I * morawetzAction N φ b x)) :=
        (Complex.conjCLE.continuous.comp ha.continuous).mul (continuous_const.mul hDu)
      exact hcont.integrable_of_hasCompactSupport
        ((hasCompactSupport_morawetzAction hsupp b).mul_left).mul_left
  have hadd_uv : ContDiff ℝ 1 (fun x ↦ u x + v x) := hu.add hv
  have hQ : smoothVirial N φ (fun x ↦ u x + v x) - smoothVirial N φ u - smoothVirial N φ v =
      -2 * (∫ x, ((∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          fderiv ℝ v x (EuclideanSpace.single j 1)) * starRingEnd ℂ (u x) +
        (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          fderiv ℝ u x (EuclideanSpace.single j 1)) * starRingEnd ℂ (v x))).im := by
    have hae_sum : (fun x ↦ (∑ j : Fin N,
        Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          fderiv ℝ (fun y ↦ u y + v y) x (EuclideanSpace.single j 1)) *
        starRingEnd ℂ (u x + v x)) = fun x ↦
        ((∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
            fderiv ℝ u x (EuclideanSpace.single j 1)) * starRingEnd ℂ (u x) +
         (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
            fderiv ℝ v x (EuclideanSpace.single j 1)) * starRingEnd ℂ (v x)) +
        ((∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
            fderiv ℝ v x (EuclideanSpace.single j 1)) * starRingEnd ℂ (u x) +
         (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
            fderiv ℝ u x (EuclideanSpace.single j 1)) * starRingEnd ℂ (v x)) := by
      ext x
      have hfd : fderiv ℝ (fun y ↦ u y + v y) x = fderiv ℝ u x + fderiv ℝ v x :=
        fderiv_add (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)
      simp_rw [hfd, add_apply, mul_add, Finset.sum_add_distrib, map_add]
      ring
    have hi : ∫ x, (∑ j : Fin N,
        Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          fderiv ℝ (fun y ↦ u y + v y) x (EuclideanSpace.single j 1)) *
        starRingEnd ℂ (u x + v x) =
        ((∫ x, (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
            fderiv ℝ u x (EuclideanSpace.single j 1)) * starRingEnd ℂ (u x)) +
         ∫ x, (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
            fderiv ℝ v x (EuclideanSpace.single j 1)) * starRingEnd ℂ (v x)) +
        ∫ x, ((∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
            fderiv ℝ v x (EuclideanSpace.single j 1)) * starRingEnd ℂ (u x) +
         (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
            fderiv ℝ u x (EuclideanSpace.single j 1)) * starRingEnd ℂ (v x)) := by
      rw [hae_sum, integral_add ((hint_mix u u hu hu).fun_add (hint_mix v v hv hv))
        ((hint_mix v u hv hu).fun_add (hint_mix u v hu hv)),
        integral_add (hint_mix u u hu hu) (hint_mix v v hv hv)]
    have him := congrArg Complex.im hi
    simp only [Complex.add_im] at him
    simp only [smoothVirial_apply]
    linarith
  have hM : smoothVirial N φ (fun x ↦ u x + v x) - smoothVirial N φ u - smoothVirial N φ v =
      (∫ x, starRingEnd ℂ (u x) * (Complex.I * morawetzAction N φ v x)).re +
      (∫ x, starRingEnd ℂ (v x) * (Complex.I * morawetzAction N φ u x)).re := by
    rw [smoothVirial_eq_neg_re_morawetzAction hφ hsupp hadd_uv,
      smoothVirial_eq_neg_re_morawetzAction hφ hsupp hu,
      smoothVirial_eq_neg_re_morawetzAction hφ hsupp hv]
    have hae_mor : (fun x ↦ starRingEnd ℂ (u x + v x) *
        (Complex.I * morawetzAction N φ (fun y ↦ u y + v y) x)) = fun x ↦
        (starRingEnd ℂ (u x) * (Complex.I * morawetzAction N φ u x) +
         starRingEnd ℂ (v x) * (Complex.I * morawetzAction N φ v x)) +
        (starRingEnd ℂ (u x) * (Complex.I * morawetzAction N φ v x) +
         starRingEnd ℂ (v x) * (Complex.I * morawetzAction N φ u x)) := by
      ext x
      have hfd : fderiv ℝ (fun y ↦ u y + v y) x = fderiv ℝ u x + fderiv ℝ v x :=
        fderiv_add (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)
      have hmor : morawetzAction N φ (fun y ↦ u y + v y) x =
          morawetzAction N φ u x + morawetzAction N φ v x := by
        simp only [morawetzAction_apply, hfd, add_apply, mul_add, Finset.sum_add_distrib]
        ring
      rw [hmor, map_add]; ring
    rw [hae_mor, integral_add ((hint_mor u u hu hu).fun_add (hint_mor v v hv hv))
        ((hint_mor u v hu hv).fun_add (hint_mor v u hv hu)),
      integral_add (hint_mor u u hu hu) (hint_mor v v hv hv),
      integral_add (hint_mor u v hu hv) (hint_mor v u hv hu)]
    simp only [Complex.add_re]
    ring
  have hskew_re : (∫ x, starRingEnd ℂ (u x) * (Complex.I * morawetzAction N φ v x)).re =
      - (∫ x, starRingEnd ℂ (Complex.I * v x) * morawetzAction N φ u x).re := by
    have hadd0 := integral_conj_mul_morawetzAction_add hφ hsupp hu
      ((contDiff_const (c := Complex.I)).mul hv)
    have heq1 : (fun x ↦ starRingEnd ℂ (u x) * morawetzAction N φ (fun y ↦ Complex.I * v y) x) =
        fun x ↦ starRingEnd ℂ (u x) * (Complex.I * morawetzAction N φ v x) := by
      ext x; rw [morawetzAction_const_smul φ Complex.I hv x]
    have hconj2 : ∫ x, starRingEnd ℂ (morawetzAction N φ u x) * (Complex.I * v x) =
        starRingEnd ℂ (∫ x, starRingEnd ℂ (Complex.I * v x) * morawetzAction N φ u x) := by
      rw [← integral_conj]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [heq1, hconj2] at hadd0
    have hre := congrArg Complex.re hadd0
    rw [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
    linarith
  have hterm2 : (∫ x, starRingEnd ℂ (v x) * (Complex.I * morawetzAction N φ u x)).re =
      - (∫ x, starRingEnd ℂ (Complex.I * v x) * morawetzAction N φ u x).re := by
    have heq : ∫ x, starRingEnd ℂ (v x) * (Complex.I * morawetzAction N φ u x) =
        - ∫ x, starRingEnd ℂ (Complex.I * v x) * morawetzAction N φ u x := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [map_mul, Complex.conj_I]
      ring
    rw [heq, Complex.neg_re]
  rw [← hQ, hM, hskew_re, hterm2]
  linarith

private lemma hasDerivAt_spatial_fderiv_of_contDiff2 {N : ℕ}
    {U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} (hU : ContDiff ℝ 2 U) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun τ ↦ fderiv ℝ (fun y ↦ U (τ, y)) x v)
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ U (s, y)) t) x v) t := by
  let g_sp : ℝ × EuclideanSpace ℝ (Fin N) → ℂ := fun p ↦ fderiv ℝ U p (0, v)
  let g_tm : ℝ × EuclideanSpace ℝ (Fin N) → ℂ := fun p ↦ fderiv ℝ U p (1, 0)
  have hg_sp_eq : ∀ τ y, g_sp (τ, y) = fderiv ℝ (fun z ↦ U (τ, z)) y v := fun τ y ↦ by
    have hd : HasFDerivAt (fun z ↦ U (τ, z))
        ((fderiv ℝ U (τ, y)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N)))) y :=
      (hU.differentiable (by norm_num) (τ, y)).hasFDerivAt.comp y
        ((hasFDerivAt_const τ y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
    change g_sp (τ, y) = _
    rw [hd.fderiv]
    rfl
  have hg_tm_eq : ∀ τ y, g_tm (τ, y) = deriv (fun s ↦ U (s, y)) τ := fun τ y ↦ by
    have hf : HasFDerivAt (fun s : ℝ ↦ U (s, y))
        ((fderiv ℝ U (τ, y)).comp (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin N)))) τ :=
      (hU.differentiable (by norm_num) (τ, y)).hasFDerivAt.comp τ
        ((hasFDerivAt_id (𝕜 := ℝ) τ).prodMk (hasFDerivAt_const y τ))
    have hd : HasDerivAt (fun s ↦ U (s, y)) (fderiv ℝ U (τ, y) (1, 0)) τ := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
        hf.hasDerivAt
    exact hd.deriv.symm
  have hU_fd : DifferentiableAt ℝ (fderiv ℝ U) (t, x) :=
    (hU.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (t, x)
  have hsp_deriv : HasDerivAt (fun τ ↦ g_sp (τ, x))
      (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) (0, v)) t := by
    have hL := hU_fd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), v) (t, x))
    have hc :=
      (hL.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t))).hasDerivAt
    change HasDerivAt ((fun p ↦ fderiv ℝ U p (0, v)) ∘ (fun τ ↦ (id τ, x)))
      (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) (0, v)) t
    refine hc.congr_deriv ?_
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply]
  have htm_fderiv : fderiv ℝ (fun y ↦ g_tm (t, y)) x v =
      fderiv ℝ (fderiv ℝ U) (t, x) (0, v) (1, 0) := by
    have hL := hU_fd.hasFDerivAt.clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))) (t, x))
    have hc := hL.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    change fderiv ℝ ((fun p ↦ fderiv ℝ U p (1, 0)) ∘ (fun y ↦ (t, id y))) x v = _
    change fderiv ℝ ((fun p ↦ fderiv ℝ U p (1, 0)) ∘ Prod.mk t) x v = _
    rw [hc.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply]
  have hsymm : fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) (0, v) =
      fderiv ℝ (fderiv ℝ U) (t, x) (0, v) (1, 0) :=
    (hU.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, v)
  have heq_sp : (fun τ ↦ fderiv ℝ (fun y ↦ U (τ, y)) x v) = fun τ ↦ g_sp (τ, x) :=
    funext fun τ ↦ (hg_sp_eq τ x).symm
  have heq_tm : fderiv ℝ (fun y ↦ deriv (fun s ↦ U (s, y)) t) x v =
      fderiv ℝ (fun y ↦ g_tm (t, y)) x v :=
    congrArg (fun f ↦ fderiv ℝ f x v) (funext fun y ↦ (hg_tm_eq t y).symm)
  rw [heq_sp, heq_tm, htm_fderiv, ← hsymm]
  exact hsp_deriv

private def spatialHessianTerm {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ) (t : ℝ) : ℂ :=
  ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
    Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1)) *
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ U (t, z)) y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single i 1) *
      starRingEnd ℂ (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ U (t, z)) y
        (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1))

private def smoothVirialDerivRHSReg (N : ℕ) (b ε δ : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ) (t : ℝ) : ℝ :=
  -4 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
      Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) *
        fderiv ℝ (fun y ↦ U (t, y)) x (EuclideanSpace.single j 1) *
        starRingEnd ℂ (fderiv ℝ (fun y ↦ U (t, y)) x (EuclideanSpace.single k 1))).re +
  (∫ x, Δ (Δ (Δ φ)) x * ‖U (t, x)‖ ^ 2) +
  8 * (spatialHessianTerm φ U t).re -
  2 * (∫ x, Δ (Δ φ) x * ∑ j : Fin N,
      ‖fderiv ℝ (fun y ↦ U (t, y)) x (EuclideanSpace.single j 1)‖ ^ 2) +
  2 * (∫ x, Δ φ x * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
    ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
      ((‖U (t, x)‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
        (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) -
     (‖U (t, x)‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) * ‖U (t, x)‖ ^ 2)) +
  2 * (∫ x, (-b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ) *
    ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
      ((‖U (t, x)‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
        (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)))))

private lemma smoothVirialDerivRHSReg_eq {N : ℕ} {b ε δ T : ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} (hU : IsSmoothRegIBNLSSolution N b ε δ T U)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    smoothVirialDerivRHSReg N b ε δ φ U t =
      virialDerivRHSReg N b ε δ φ (ofContDiffMemLpH2
        (((hU.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) :
          ContDiff ℝ 2 (fun x ↦ U (t, x))))
        (hU.memLp t ht) (hU.memLp_laplacian t ht)) := by
  let hu_cd2 : ContDiff ℝ 2 (fun x ↦ U (t, x)) :=
    (hU.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  let u_reg : H^{2}(EuclideanSpace ℝ (Fin N), ℂ) :=
    ofContDiffMemLpH2 hu_cd2 (hU.memLp t ht) (hU.memLp_laplacian t ht)
  have hval_ae :=
    sobolevH2Value_ofContDiffMemLpH2_ae hu_cd2 (hU.memLp t ht) (hU.memLp_laplacian t ht)
  have hpart_ae : ∀ j : Fin N,
      (sobolevH2Partial (EuclideanSpace.single j 1) u_reg : EuclideanSpace ℝ (Fin N) → ℂ)
        =ᵐ[volume] fun x ↦ fderiv ℝ (fun y ↦ U (t, y)) x (EuclideanSpace.single j 1) :=
    fun j ↦ sobolevH2Partial_ofContDiffMemLpH2_ae _ hu_cd2 (hU.memLp t ht) (hU.memLp_laplacian t ht)
  have hsec_ae : ∀ i j : Fin N,
      (sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u_reg :
          EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume]
        fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ U (t, z)) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) :=
    fun i j ↦ sobolevH2SecondPartial_ofContDiffMemLpH2_ae _ _ hu_cd2 (hU.memLp t ht)
      (hU.memLp_laplacian t ht)
  have ht1 : (∑ j : Fin N, ∑ k : Fin N, ∫ x,
      Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) *
        fderiv ℝ (fun y ↦ U (t, y)) x (EuclideanSpace.single j 1) *
        starRingEnd ℂ (fderiv ℝ (fun y ↦ U (t, y)) x (EuclideanSpace.single k 1))) =
      ∑ j : Fin N, ∑ k : Fin N, ∫ x,
        Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) *
          sobolevH2Partial (EuclideanSpace.single j 1) u_reg x *
          starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) u_reg x) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (by
      filter_upwards [hpart_ae j, hpart_ae k] with x hj hk
      rw [hj, hk])
  have ht2 : (∫ x, Δ (Δ (Δ φ)) x * ‖U (t, x)‖ ^ 2) =
      ∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value u_reg x‖ ^ 2 :=
    integral_congr_ae (by
      filter_upwards [hval_ae] with x hx
      have hx' : sobolevH2Value u_reg x = U (t, x) := hx
      rw [hx'])
  have ht3 : spatialHessianTerm φ U t =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
        Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) *
          sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) u_reg x *
          starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) u_reg x) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      integral_congr_ae (by
        filter_upwards [hsec_ae i k, hsec_ae i j] with x hik hij
        rw [hik, hij])
  have ht4 : (∫ x, Δ (Δ φ) x * ∑ j : Fin N,
      ‖fderiv ℝ (fun y ↦ U (t, y)) x (EuclideanSpace.single j 1)‖ ^ 2) =
      ∫ x, Δ (Δ φ) x * ∑ j : Fin N,
        ‖sobolevH2Partial (EuclideanSpace.single j 1) u_reg x‖ ^ 2 :=
    integral_congr_ae (by
      filter_upwards [ae_all_iff.2 hpart_ae] with x hx
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [hx j])
  have ht5 : (∫ x, Δ φ x * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
      ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
        ((‖U (t, x)‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
          (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) -
       (‖U (t, x)‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) * ‖U (t, x)‖ ^ 2)) =
      ∫ x, Δ φ x * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
        ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
          ((‖sobolevH2Value u_reg x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
            (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) -
         (‖sobolevH2Value u_reg x‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) *
           ‖sobolevH2Value u_reg x‖ ^ 2) :=
    integral_congr_ae (by
      filter_upwards [hval_ae] with x hx
      have hx' : sobolevH2Value u_reg x = U (t, x) := hx
      rw [hx'])
  have ht6 : (∫ x, (-b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ) *
      ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
        ((‖U (t, x)‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
          (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))))) =
      ∫ x, (-b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ) *
        ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
          ((‖sobolevH2Value u_reg x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
            (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)))) :=
    integral_congr_ae (by
      filter_upwards [hval_ae] with x hx
      have hx' : sobolevH2Value u_reg x = U (t, x) := hx
      rw [hx'])
  change _ = virialDerivRHSReg N b ε δ φ u_reg
  rw [smoothVirialDerivRHSReg, virialDerivRHSReg_def, ht1, ht2, ht3, ht4, ht5, ht6]

/-- **Regularized strong virial identity**: for `N ≥ 5`, `b < 4`, `0 < ε`, `0 < δ`,
`C^6` weight `φ` with compactly supported gradient, and a smooth `(ε, δ)`-regularized solution `U`
on `[0, T]`, `τ ↦ smoothVirial N φ (fun x ↦ U (τ, x))` is differentiable at every `t ∈ [0, T]` with
derivative equal to `virialDerivRHSReg` on the corresponding `H^{2}` slice. -/
theorem virial_identity_of_strong {N : ℕ} (hN : 5 ≤ N) {b ε δ T : ℝ}
    (hb4 : b < 4) (hε : 0 < ε) (hδ : 0 < δ)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ))
    {U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} (hU : IsSmoothRegIBNLSSolution N b ε δ T U)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun τ ↦ smoothVirial N φ (fun x ↦ U (τ, x)))
      (virialDerivRHSReg N b ε δ φ (ofContDiffMemLpH2
        (((hU.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) :
          ContDiff ℝ 2 (fun x ↦ U (t, x))))
        (hU.memLp t ht) (hU.memLp_laplacian t ht))) t := by
  have hN_sub : (0 : ℝ) < (N : ℝ) - 4 := by
    have : (5 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN_b : (0 : ℝ) < (N : ℝ) - b := by linarith
  have hU2 : ContDiff ℝ 2 U := hU.contDiff.of_le (by norm_num)
  have hU_slice : ∀ τ : ℝ, ContDiff ℝ 4 (fun x ↦ U (τ, x)) := fun τ ↦
    (hU.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have hUt_slice : ∀ τ : ℝ, ContDiff ℝ 1 (fun x ↦ deriv (fun s ↦ U (s, x)) τ) := fun τ ↦ by
    have heq : (fun x ↦ deriv (fun s ↦ U (s, x)) τ) = fun x ↦ fderiv ℝ U (τ, x) (1, 0) := by
      ext x
      have hf : HasFDerivAt (fun s : ℝ ↦ U (s, x))
          ((fderiv ℝ U (τ, x)).comp (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin N)))) τ :=
        (hU.contDiff.differentiable (by norm_num) (τ, x)).hasFDerivAt.comp τ
          ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const x τ))
      have hd : HasDerivAt (fun s ↦ U (s, x)) (fderiv ℝ U (τ, x) (1, 0)) τ := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
          hf.hasDerivAt
      exact hd.deriv
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℂ (1, 0)).contDiff.comp
      ((hU2.fderiv_right (m := 1) le_rfl).comp (contDiff_const.prodMk contDiff_id)))
  let F : ℝ → EuclideanSpace ℝ (Fin N) → ℂ := fun τ x ↦
    (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
      fderiv ℝ (fun y ↦ U (τ, y)) x (EuclideanSpace.single j 1)) * starRingEnd ℂ (U (τ, x))
  let F' : ℝ → EuclideanSpace ℝ (Fin N) → ℂ := fun τ x ↦
    (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
      fderiv ℝ (fun y ↦ deriv (fun s ↦ U (s, y)) τ) x (EuclideanSpace.single j 1)) *
        starRingEnd ℂ (U (τ, x)) +
    (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
      fderiv ℝ (fun y ↦ U (τ, y)) x (EuclideanSpace.single j 1)) *
        starRingEnd ℂ (deriv (fun s ↦ U (s, x)) τ)
  have hF_supp : ∀ τ, HasCompactSupport (F τ) := fun τ ↦
    (hasCompactSupport_finset_sum Finset.univ fun j _ ↦
      ((hasCompactSupport_partialDeriv_of_gradient hsupp j).comp_left Complex.ofReal_zero
        ).mul_right).mul_right
  have hF_zero : ∀ τ, ∀ x ∉ tsupport (∇ φ), F τ x = 0 := fun τ x hx ↦ by
    have hfd0 : fderiv ℝ φ x = 0 :=
      TauCeti.gradient_eq_zero_iff.1 (image_eq_zero_of_notMem_tsupport hx)
    simp [F, hfd0]
  have hF'_zero : ∀ τ, ∀ x ∉ tsupport (∇ φ), F' τ x = 0 := fun τ x hx ↦ by
    have hfd0 : fderiv ℝ φ x = 0 :=
      TauCeti.gradient_eq_zero_iff.1 (image_eq_zero_of_notMem_tsupport hx)
    simp [F', hfd0]
  have hF_cont : ∀ τ, Continuous (F τ) := fun τ ↦ by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    exact (continuous_finset_sum Finset.univ fun j _ ↦
      (Complex.continuous_ofReal.comp ((hφ1.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).mul
        (((hU_slice τ).of_le (by norm_num)).continuous_fderiv one_ne_zero |>.clm_apply
          continuous_const)).mul (Complex.conjCLE.continuous.comp (hU_slice τ).continuous)
  have hF'_joint_cont : Continuous (Function.uncurry F') := by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hU_fd_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ U p) :=
      hU2.continuous_fderiv (by norm_num)
    have hU_snd_cont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (fderiv ℝ U) p) :=
      (hU2.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    have htm_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun s ↦ U (s, p.2)) p.1) =
        fun p ↦ fderiv ℝ U p (1, 0) := by
      ext p
      have hf : HasFDerivAt (fun s : ℝ ↦ U (s, p.2))
          ((fderiv ℝ U p).comp (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin N)))) p.1 :=
        (hU.contDiff.differentiable (by norm_num) p).hasFDerivAt.comp p.1
          ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
      have hd : HasDerivAt (fun s ↦ U (s, p.2)) (fderiv ℝ U p (1, 0)) p.1 := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
          hf.hasDerivAt
      exact hd.deriv
    have hsp_eq : ∀ j : Fin N,
        (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
          fderiv ℝ (fun y ↦ U (p.1, y)) p.2 (EuclideanSpace.single j 1)) =
        fun p ↦ fderiv ℝ U p (0, EuclideanSpace.single j 1) := fun j ↦ by
      ext p
      have hf : HasFDerivAt (fun y ↦ U (p.1, y))
          ((fderiv ℝ U p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N)))) p.2 :=
        (hU.contDiff.differentiable (by norm_num) p).hasFDerivAt.comp p.2
          ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
      rw [hf.fderiv]
      rfl
    have hmix_eq : ∀ j : Fin N,
        (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
          fderiv ℝ (fun y ↦ deriv (fun s ↦ U (s, y)) p.1) p.2 (EuclideanSpace.single j 1)) =
        fun p ↦ fderiv ℝ (fderiv ℝ U) p (0, EuclideanSpace.single j 1) (1, 0) := fun j ↦ by
      ext p
      have hfd_U : DifferentiableAt ℝ (fderiv ℝ U) p :=
        (hU2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p
      have hL := hfd_U.hasFDerivAt.clm_apply
        (hasFDerivAt_const ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))) p)
      have hg := hL.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
      have hev : (fun y ↦ deriv (fun s ↦ U (s, y)) p.1) =
          (fun p' ↦ fderiv ℝ U p' (1, 0)) ∘ (fun y ↦ (p.1, id y)) :=
        funext fun y ↦ congrFun htm_eq (p.1, y)
      rw [hev, hg.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply]
    have heq_F' : Function.uncurry F' = fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ p.2 (EuclideanSpace.single j 1)) *
          fderiv ℝ (fderiv ℝ U) p (0, EuclideanSpace.single j 1) (1, 0)) *
            starRingEnd ℂ (U p) +
        (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ p.2 (EuclideanSpace.single j 1)) *
          fderiv ℝ U p (0, EuclideanSpace.single j 1)) *
            starRingEnd ℂ (fderiv ℝ U p (1, 0)) := by
      ext ⟨τ, x⟩
      simp only [Function.uncurry_apply_pair, F']
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [congrFun (hmix_eq j) (τ, x)]
      · congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by rw [congrFun (hsp_eq j) (τ, x)]
        · rw [congrFun htm_eq (τ, x)]
    rw [heq_F']
    have htm_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ U p (1, 0)) :=
      hU_fd_cont.clm_apply continuous_const
    have hsp_c : ∀ j : Fin N, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ U p (0, EuclideanSpace.single j 1)) := fun j ↦
      hU_fd_cont.clm_apply continuous_const
    have hmix_c : ∀ j : Fin N, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fderiv ℝ U) p (0, EuclideanSpace.single j 1) (1, 0)) := fun j ↦
      (hU_snd_cont.clm_apply continuous_const).clm_apply continuous_const
    have hφ_c : ∀ j : Fin N, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ φ p.2 (EuclideanSpace.single j 1)) := fun j ↦
      ((hφ1.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply continuous_const
    exact ((continuous_finset_sum Finset.univ fun j _ ↦
        (Complex.continuous_ofReal.comp (hφ_c j)).mul (hmix_c j)).mul
      (Complex.conjCLE.continuous.comp hU2.continuous)).add
      ((continuous_finset_sum Finset.univ fun j _ ↦
        (Complex.continuous_ofReal.comp (hφ_c j)).mul (hsp_c j)).mul
      (Complex.conjCLE.continuous.comp htm_c))
  have hcpt_prod : IsCompact (closedBall t 1 ×ˢ tsupport (∇ φ)) :=
    (isCompact_closedBall t 1).prod hsupp.isCompact
  have hB : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ ball t 1, ∀ x : EuclideanSpace ℝ (Fin N), ‖F' τ x‖ ≤ M := by
    by_cases hne : (closedBall t 1 ×ˢ tsupport (∇ φ)).Nonempty
    · obtain ⟨M, hM⟩ := hcpt_prod.bddAbove_image hF'_joint_cont.norm.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun τ hτ x ↦ ?_⟩
      by_cases hx : x ∈ tsupport (∇ φ)
      · exact (hM ⟨(τ, x), ⟨ball_subset_closedBall hτ, hx⟩, rfl⟩).trans (le_max_left _ _)
      · rw [hF'_zero τ x hx, norm_zero]
        exact le_max_right _ _
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hts_emp : tsupport (∇ φ) = ∅ := by
        by_contra hne_s
        exact False.elim (by
          have : (closedBall t 1 ×ˢ tsupport (∇ φ)).Nonempty :=
            ⟨(t, (Set.nonempty_iff_ne_empty.2 hne_s).some), mem_closedBall_self zero_le_one,
              (Set.nonempty_iff_ne_empty.2 hne_s).some_mem⟩
          rw [hne] at this; exact Set.not_nonempty_empty this)
      refine ⟨0, le_rfl, fun τ _ x ↦ ?_⟩
      rw [hF'_zero τ x (by rw [hts_emp]; exact Set.notMem_empty x), norm_zero]
  obtain ⟨M, hM0, hM⟩ := hB
  let bound : EuclideanSpace ℝ (Fin N) → ℝ := (tsupport (∇ φ)).indicator (fun _ ↦ M)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hsupp.isCompact.measure_lt_top.ne eNorm_ne_top).integrable_indicator
      hsupp.isCompact.measurableSet
  have hbound_le : ∀ᵐ x ∂volume, ∀ τ ∈ ball t 1, ‖F' τ x‖ ≤ bound x := .of_forall fun x τ hτ ↦ by
    by_cases hx : x ∈ tsupport (∇ φ)
    · simpa only [bound, indicator_of_mem hx] using hM τ hτ x
    · simp only [hF'_zero τ x hx, norm_zero, bound, indicator_of_notMem hx, le_refl]
  have hdiff : ∀ᵐ x ∂volume, ∀ τ ∈ ball t 1, HasDerivAt (fun s ↦ F s x) (F' τ x) τ :=
    .of_forall fun x τ _ ↦ by
      have hU_dt : HasDerivAt (fun s ↦ U (s, x)) (deriv (fun s ↦ U (s, x)) τ) τ := by
        have hf : HasFDerivAt (fun s : ℝ ↦ U (s, x))
            ((fderiv ℝ U (τ, x)).comp (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin N))))
            τ :=
          (hU.contDiff.differentiable (by norm_num) (τ, x)).hasFDerivAt.comp τ
            ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const x τ))
        exact (show DifferentiableAt ℝ (fun s ↦ U (s, x)) τ from ⟨_, hf⟩).hasDerivAt
      have hconj_dt : HasDerivAt (fun s ↦ starRingEnd ℂ (U (s, x)))
          (starRingEnd ℂ (deriv (fun s ↦ U (s, x)) τ)) τ :=
        (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt τ hU_dt).congr_deriv rfl
      have hsum_dt : HasDerivAt (fun s ↦ ∑ j : Fin N,
          Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
            fderiv ℝ (fun y ↦ U (s, y)) x (EuclideanSpace.single j 1))
          (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
            fderiv ℝ (fun y ↦ deriv (fun z ↦ U (z, y)) τ) x (EuclideanSpace.single j 1)) τ :=
        HasDerivAt.fun_sum fun j _ ↦
          (hasDerivAt_spatial_fderiv_of_contDiff2 hU2 τ x (EuclideanSpace.single j 1)).const_mul _
      exact hsum_dt.mul hconj_dt
  have hint_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t one_pos)
    (.of_forall fun τ ↦ (hF_cont τ).aestronglyMeasurable)
    ((hF_cont t).integrable_of_hasCompactSupport (hF_supp t))
    ((hF'_joint_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hbound_le hbound_int hdiff
  have hvir_deriv : HasDerivAt (fun τ ↦ smoothVirial N φ (fun x ↦ U (τ, x)))
      (-2 * (∫ x, F' t x).im) t := by
    have him : HasDerivAt (fun τ ↦ (∫ x, F τ x).im) ((∫ x, F' t x).im) t :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hint_deriv.2).congr_deriv rfl
    simpa only [smoothVirial_apply, F] using him.const_mul (-2)
  have hre_deriv : -2 * (∫ x, F' t x).im =
      -2 * (∫ x, starRingEnd ℂ (Complex.I * deriv (fun s ↦ U (s, x)) t) *
        morawetzAction N φ (fun y ↦ U (t, y)) x).re :=
    virial_time_deriv_polarization (hφ.of_le (by norm_num)) hsupp
      ((hU_slice t).of_le (by norm_num)) (hUt_slice t)
  have hsplit_eq : (fun x : EuclideanSpace ℝ (Fin N) ↦
      starRingEnd ℂ (Complex.I * deriv (fun s ↦ U (s, x)) t) *
        morawetzAction N φ (fun y ↦ U (t, y)) x) = fun x ↦
      -(starRingEnd ℂ (Δ (Δ (fun y ↦ U (t, y))) x) * morawetzAction N φ (fun y ↦ U (t, y)) x) +
      Complex.ofReal ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          ((‖U (t, x)‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)))) *
        starRingEnd ℂ (U (t, x)) * morawetzAction N φ (fun y ↦ U (t, y)) x := by
    ext x
    have hpde := eq_sub_of_add_eq (hU.pde t ht x)
    rw [hpde, map_sub, sub_mul, map_mul, Complex.conj_ofReal]
    ring
  let Wε : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2)
  let q : ℝ := (4 - b) / ((N : ℝ) - 4)
  let gδ : ℝ → ℝ := fun s ↦ (max s 0 + δ ^ 2) ^ q
  let Gδ : ℝ → ℝ := fun s ↦
    (((N : ℝ) - 4) / ((N : ℝ) - b)) *
      ((max s 0 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
        (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) +
    (δ ^ 2) ^ q * min s 0
  have hWε_cd : ContDiff ℝ 1 Wε := by
    have hpos : ∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 + ε ^ 2 ≠ 0 := fun x ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne'
    have hbase : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 + ε ^ 2) :=
      (contDiff_norm_sq ℝ).add contDiff_const
    exact contDiff_iff_contDiffAt.2 fun x ↦ hbase.contDiffAt.rpow_const_of_ne (hpos x)
  have hgδ_cont : Continuous gδ :=
    ((continuous_id.max continuous_const).add continuous_const).rpow_const fun s ↦
      Or.inl (add_pos_of_nonneg_of_pos (le_max_right _ _) (sq_pos_of_pos hδ)).ne'
  have hGδ_deriv : ∀ s : ℝ, HasDerivAt Gδ (gδ s) s := fun s ↦ by
    have hq1 : q + 1 = ((N : ℝ) - b) / ((N : ℝ) - 4) := by
      dsimp only [q]; field_simp [hN_sub.ne']; ring
    have hinv : (((N : ℝ) - 4) / ((N : ℝ) - b)) * (((N : ℝ) - b) / ((N : ℝ) - 4)) = 1 := by
      field_simp [hN_sub.ne', hN_b.ne']
    have has_ge (x : ℝ) (hx : 0 ≤ x) :
        HasDerivWithinAt Gδ (gδ x) (Set.Ici 0) x := by
      have hpos : x + δ ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos hx (sq_pos_of_pos hδ)).ne'
      have hd1 : HasDerivAt (fun y : ℝ ↦ (((N : ℝ) - 4) / ((N : ℝ) - b)) *
          ((y + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
            (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))))
          ((x + δ ^ 2) ^ q) x := by
        have ha : HasDerivAt (fun y : ℝ ↦ y + δ ^ 2) 1 x :=
          (hasDerivAt_id' x).add_const (δ ^ 2)
        have hr := ha.rpow_const (p := (((N : ℝ) - b) / ((N : ℝ) - 4))) (Or.inl hpos)
        have hsub : HasDerivAt (fun y : ℝ ↦
            (y + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
              (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)))
            (1 * (((N : ℝ) - b) / ((N : ℝ) - 4)) *
              (x + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4) - 1)) x :=
          hr.sub_const ((δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)))
        have hmul := hsub.const_mul (((N : ℝ) - 4) / ((N : ℝ) - b))
        refine hmul.congr_deriv ?_
        simp only [one_mul]
        rw [← mul_assoc, hinv, one_mul, show (((N : ℝ) - b) / ((N : ℝ) - 4) - 1) = q by
          rw [← hq1]; ring]
      have hd1' : HasDerivAt (fun y : ℝ ↦ (((N : ℝ) - 4) / ((N : ℝ) - b)) *
          ((y + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
            (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)))) (gδ x) x :=
        hd1.congr_deriv (by dsimp only [gδ]; rw [max_eq_left hx])
      refine (hd1'.hasDerivWithinAt (s := Set.Ici 0)).congr
        (fun y (hy : y ∈ Set.Ici 0) ↦ ?_) ?_
      · simp only [Set.mem_Ici] at hy
        dsimp only [Gδ]
        rw [max_eq_left hy, min_eq_right hy, mul_zero, add_zero]
      · dsimp only [Gδ]
        rw [max_eq_left hx, min_eq_right hx, mul_zero, add_zero]
    have has_le (x : ℝ) (hx : x ≤ 0) :
        HasDerivWithinAt Gδ (gδ x) (Set.Iic 0) x := by
      have hd0 : HasDerivAt (fun y : ℝ ↦ (δ ^ 2) ^ q * y) (gδ x) x := by
        refine ((hasDerivAt_id' x).const_mul ((δ ^ 2) ^ q)).congr_deriv ?_
        dsimp only [gδ]
        rw [mul_one, max_eq_right hx, zero_add]
      refine (hd0.hasDerivWithinAt (s := Set.Iic 0)).congr
        (fun y (hy : y ∈ Set.Iic 0) ↦ ?_) ?_
      · simp only [Set.mem_Iic] at hy
        dsimp only [Gδ]
        rw [max_eq_right hy, min_eq_left hy, zero_add, sub_self, mul_zero, zero_add]
      · dsimp only [Gδ]
        rw [max_eq_right hx, min_eq_left hx, zero_add, sub_self, mul_zero, zero_add]
    rcases lt_trichotomy s 0 with hs_lt | rfl | hs_gt
    · exact (has_le s hs_lt.le).hasDerivAt (Iic_mem_nhds hs_lt)
    · rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ)), hasDerivWithinAt_iff_tendsto,
        nhdsWithin_union, Filter.tendsto_sup]
      exact ⟨hasDerivWithinAt_iff_tendsto.1 (has_le 0 le_rfl),
        hasDerivWithinAt_iff_tendsto.1 (has_ge 0 le_rfl)⟩
    · exact (has_ge s hs_gt.le).hasDerivAt (Ici_mem_nhds hs_gt)
  have hcomm := biharmonic_morawetz_commutator_re_eq hφ hsupp (hU_slice t)
  have hinhom := inhomogeneous_morawetz_re_eq (hφ.of_le (by norm_num)) hsupp hWε_cd hgδ_cont
    hGδ_deriv ((hU_slice t).of_le (by norm_num))
  have hint_m1 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      -(starRingEnd ℂ (Δ (Δ (fun y ↦ U (t, y))) x) *
        morawetzAction N φ (fun y ↦ U (t, y)) x)) volume := by
    have hc : Continuous (fun x ↦ -(starRingEnd ℂ (Δ (Δ (fun y ↦ U (t, y))) x) *
        morawetzAction N φ (fun y ↦ U (t, y)) x)) :=
      ((Complex.conjCLE.continuous.comp
        ((ContDiff.biharmonic (hU_slice t) (m := 0) (by norm_num)).continuous)).mul (by
          rw [morawetzAction_def]
          have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
          exact (continuous_const.mul (continuous_finset_sum Finset.univ fun j _ ↦
            (Complex.continuous_ofReal.comp ((hφ1.continuous_fderiv one_ne_zero).clm_apply
              continuous_const)).mul
              (((hU_slice t).of_le (by norm_num)).continuous_fderiv one_ne_zero |>.clm_apply
                continuous_const))).add
            ((Complex.continuous_ofReal.comp ((hφ.laplacian (m := 0) (by norm_num)).continuous)).mul
              (hU_slice t).continuous))).neg
    exact hc.integrable_of_hasCompactSupport
      ((hasCompactSupport_morawetzAction hsupp _).mul_left).neg
  have hint_m2 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      Complex.ofReal (Wε x * gδ (‖U (t, x)‖ ^ 2)) *
        starRingEnd ℂ (U (t, x)) * morawetzAction N φ (fun y ↦ U (t, y)) x) volume := by
    have hc : Continuous (fun x ↦
        Complex.ofReal (Wε x * gδ (‖U (t, x)‖ ^ 2)) *
          starRingEnd ℂ (U (t, x)) * morawetzAction N φ (fun y ↦ U (t, y)) x) :=
      ((Complex.continuous_ofReal.comp (hWε_cd.continuous.mul
        (hgδ_cont.comp ((hU_slice t).continuous.norm.pow 2)))).mul
        (Complex.conjCLE.continuous.comp (hU_slice t).continuous)).mul
        (by
          rw [morawetzAction_def]
          have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
          exact (continuous_const.mul (continuous_finset_sum Finset.univ fun j _ ↦
            (Complex.continuous_ofReal.comp ((hφ1.continuous_fderiv one_ne_zero).clm_apply
              continuous_const)).mul
              (((hU_slice t).of_le (by norm_num)).continuous_fderiv one_ne_zero |>.clm_apply
                continuous_const))).add
            ((Complex.continuous_ofReal.comp ((hφ.laplacian (m := 0) (by norm_num)).continuous)).mul
              (hU_slice t).continuous))
    exact hc.integrable_of_hasCompactSupport (hasCompactSupport_morawetzAction hsupp _).mul_left
  have hsplit_int : -2 * (∫ x, starRingEnd ℂ (Complex.I * deriv (fun s ↦ U (s, x)) t) *
      morawetzAction N φ (fun y ↦ U (t, y)) x).re =
      2 * (∫ x, starRingEnd ℂ (Δ (Δ (fun y ↦ U (t, y))) x) *
        morawetzAction N φ (fun y ↦ U (t, y)) x).re +
      (-2 * (∫ x, Complex.ofReal (Wε x * gδ (‖U (t, x)‖ ^ 2)) *
        starRingEnd ℂ (U (t, x)) * morawetzAction N φ (fun y ↦ U (t, y)) x).re) := by
    have heq_w : (fun x ↦ starRingEnd ℂ (Complex.I * deriv (fun s ↦ U (s, x)) t) *
        morawetzAction N φ (fun y ↦ U (t, y)) x) = fun x ↦
        -(starRingEnd ℂ (Δ (Δ (fun y ↦ U (t, y))) x) *
          morawetzAction N φ (fun y ↦ U (t, y)) x) +
        Complex.ofReal (Wε x * gδ (‖U (t, x)‖ ^ 2)) *
          starRingEnd ℂ (U (t, x)) * morawetzAction N φ (fun y ↦ U (t, y)) x := by
      ext x
      rw [congrFun hsplit_eq x]
      simp only [Wε, gδ, q, max_eq_left (sq_nonneg ‖U (t, x)‖)]
    rw [heq_w, integral_add hint_m1 hint_m2, integral_neg, Complex.add_re, Complex.neg_re]
    ring
  have hWε_fd : ∀ x (j : Fin N),
      fderiv ℝ Wε x (EuclideanSpace.single j 1) =
        -b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * x j := fun x j ↦ by
    have hpos : ‖x‖ ^ 2 + ε ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne'
    have hfd_n2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2 + ε ^ 2)
        (2 • innerSL ℝ x) x := by
      simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2)
    have hfd_w : HasFDerivAt Wε
        (((-b / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1)) • (2 • innerSL ℝ x)) x :=
      hfd_n2.rpow_const (Or.inl hpos)
    rw [hfd_w.fderiv, smul_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul,
      starRingEnd_apply, star_trivial]
    ring
  have hgrad_Wε : ∀ x,
      (∑ j : Fin N, fderiv ℝ φ x (EuclideanSpace.single j 1) *
          fderiv ℝ Wε x (EuclideanSpace.single j 1)) =
        -b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ := fun x ↦ by
    have hdot : ∑ j : Fin N, fderiv ℝ φ x (EuclideanSpace.single j 1) * x j = ⟪∇ φ x, x⟫_ℝ := by
      have h1 : ∀ j : Fin N, fderiv ℝ φ x (EuclideanSpace.single j 1) = ∇ φ x j := fun j ↦ by
        rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul,
          starRingEnd_apply, star_trivial]
      simp_rw [h1]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (∇ φ x).ofLp j * x.ofLp j = ⟪(∇ φ x).ofLp j, x.ofLp j⟫_ℝ
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    calc ∑ j : Fin N, fderiv ℝ φ x (EuclideanSpace.single j 1) *
            fderiv ℝ Wε x (EuclideanSpace.single j 1)
        = ∑ j : Fin N, (-b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1)) *
            (fderiv ℝ φ x (EuclideanSpace.single j 1) * x j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hWε_fd x j]; ring
      _ = (-b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1)) *
            ∑ j : Fin N, fderiv ℝ φ x (EuclideanSpace.single j 1) * x j := by
          rw [← Finset.mul_sum]
      _ = -b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ := by rw [hdot]
  have h_eq_smooth : 2 * (∫ x, starRingEnd ℂ (Δ (Δ (fun y ↦ U (t, y))) x) *
        morawetzAction N φ (fun y ↦ U (t, y)) x).re +
      (-2 * (∫ x, Complex.ofReal (Wε x * gδ (‖U (t, x)‖ ^ 2)) *
        starRingEnd ℂ (U (t, x)) * morawetzAction N φ (fun y ↦ U (t, y)) x).re) =
      smoothVirialDerivRHSReg N b ε δ φ U t := by
    have ht5_s : (∫ x, Δ φ x * Wε x * (Gδ (‖U (t, x)‖ ^ 2) -
          gδ (‖U (t, x)‖ ^ 2) * ‖U (t, x)‖ ^ 2)) =
        ∫ x, Δ φ x * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
            ((‖U (t, x)‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
              (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) -
           (‖U (t, x)‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) * ‖U (t, x)‖ ^ 2) :=
      integral_congr_ae (.of_forall fun x ↦ by
        simp only [Wε, Gδ, gδ, q, max_eq_left (sq_nonneg _), min_eq_right (sq_nonneg _),
          mul_zero, add_zero])
    have ht6_s : (∫ x, (∑ j : Fin N, fderiv ℝ φ x (EuclideanSpace.single j 1) *
          fderiv ℝ Wε x (EuclideanSpace.single j 1)) * Gδ (‖U (t, x)‖ ^ 2)) =
        ∫ x, (-b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ) *
          ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
            ((‖U (t, x)‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
              (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)))) :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only
        rw [hgrad_Wε x]
        simp only [Gδ, q, max_eq_left (sq_nonneg _), min_eq_right (sq_nonneg _),
          mul_zero, add_zero])
    rw [hcomm, hinhom, smoothVirialDerivRHSReg, spatialHessianTerm, ht5_s, ht6_s]
    ring
  rw [hre_deriv, hsplit_int, h_eq_smooth, smoothVirialDerivRHSReg_eq hU ht] at hvir_deriv
  exact hvir_deriv

private lemma notMem_tsupport_grad_fderiv_eventuallyEq_zero {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ tsupport (∇ φ)) : fderiv ℝ φ =ᶠ[𝓝 x] 0 := by
  have hmem : (tsupport (∇ φ))ᶜ ∈ 𝓝 x := (isClosed_tsupport _).isOpen_compl.mem_nhds hx
  refine Filter.eventually_of_mem hmem fun y hy ↦ ?_
  exact TauCeti.gradient_eq_zero_iff.1 (image_eq_zero_of_notMem_tsupport hy)

private lemma laplacian_eventuallyEq_zero_of_fderiv {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin N) → F} {x : EuclideanSpace ℝ (Fin N)}
    (hf : fderiv ℝ f =ᶠ[𝓝 x] 0) : Δ f =ᶠ[𝓝 x] 0 := by
  filter_upwards [eventually_eventuallyEq_nhds.2 hf] with y hy
  simp [TauCeti.laplacian_eq_traceL, hy.fderiv_eq]

private lemma fderiv_eventuallyEq_zero_of_eventuallyEq_zero {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin N) → F}
    {x : EuclideanSpace ℝ (Fin N)} (hf : f =ᶠ[𝓝 x] 0) : fderiv ℝ f =ᶠ[𝓝 x] 0 := by
  filter_upwards [eventually_eventuallyEq_nhds.2 hf] with y hy
  rw [hy.fderiv_eq, fderiv_zero]

private lemma continuous_integral_of_continuous_tsupport_grad {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hsupp : HasCompactSupport (∇ φ)) {g : ℝ → EuclideanSpace ℝ (Fin N) → F}
    (hg_cont : Continuous (Function.uncurry g))
    (hg_zero : ∀ t : ℝ, ∀ x ∉ tsupport (∇ φ), g t x = 0) :
    Continuous (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin N), g t x) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hcpt : IsCompact (closedBall t₀ 1 ×ˢ tsupport (∇ φ)) :=
    (isCompact_closedBall t₀ 1).prod hsupp.isCompact
  have hB : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ ball t₀ 1, ∀ x : EuclideanSpace ℝ (Fin N), ‖g τ x‖ ≤ M := by
    by_cases hne : (closedBall t₀ 1 ×ˢ tsupport (∇ φ)).Nonempty
    · obtain ⟨M, hM⟩ := hcpt.bddAbove_image hg_cont.norm.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun τ hτ x ↦ ?_⟩
      by_cases hx : x ∈ tsupport (∇ φ)
      · exact (hM ⟨(τ, x), ⟨ball_subset_closedBall hτ, hx⟩, rfl⟩).trans (le_max_left _ _)
      · rw [hg_zero τ x hx, norm_zero]
        exact le_max_right _ _
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hts_emp : tsupport (∇ φ) = ∅ := by
        by_contra hne_s
        exact False.elim (by
          have : (closedBall t₀ 1 ×ˢ tsupport (∇ φ)).Nonempty :=
            ⟨(t₀, (Set.nonempty_iff_ne_empty.2 hne_s).some), mem_closedBall_self zero_le_one,
              (Set.nonempty_iff_ne_empty.2 hne_s).some_mem⟩
          rw [hne] at this; exact Set.not_nonempty_empty this)
      refine ⟨0, le_rfl, fun τ _ x ↦ ?_⟩
      rw [hg_zero τ x (by rw [hts_emp]; exact Set.notMem_empty x), norm_zero]
  obtain ⟨M, hM0, hM⟩ := hB
  let bound : EuclideanSpace ℝ (Fin N) → ℝ := (tsupport (∇ φ)).indicator (fun _ ↦ M)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hsupp.isCompact.measure_lt_top.ne eNorm_ne_top).integrable_indicator
      hsupp.isCompact.measurableSet
  refine continuousAt_of_dominated (F := g) (bound := bound)
    (.of_forall fun τ ↦ (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ hbound_int ?_
  · refine Filter.eventually_of_mem (ball_mem_nhds t₀ one_pos) fun τ hτ ↦ .of_forall fun x ↦ ?_
    by_cases hx : x ∈ tsupport (∇ φ)
    · simpa only [bound, indicator_of_mem hx] using hM τ hτ x
    · simp only [hg_zero τ x hx, norm_zero, bound, indicator_of_notMem hx, le_refl]
  · refine .of_forall fun x ↦ ?_
    exact (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousAt

private lemma continuous_smoothVirialDerivRHSReg {N : ℕ} {b ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ))
    {U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} (hU : ContDiff ℝ 5 U) :
    Continuous (smoothVirialDerivRHSReg N b ε δ φ U) := by
  have hU2 : ContDiff ℝ 2 U := hU.of_le (by norm_num)
  have hU_cont : Continuous U := hU2.continuous
  have hU_fd_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ U p) :=
    hU2.continuous_fderiv (by norm_num)
  have hU_snd_cont : Continuous
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (fderiv ℝ U) p) :=
    (hU2.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hsp_eq : ∀ (j : Fin N) (p : ℝ × EuclideanSpace ℝ (Fin N)),
      fderiv ℝ (fun y ↦ U (p.1, y)) p.2 (EuclideanSpace.single j 1) =
        fderiv ℝ U p (0, EuclideanSpace.single j 1) := fun j p ↦ by
    have hf : HasFDerivAt (fun y ↦ U (p.1, y))
        ((fderiv ℝ U p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N)))) p.2 :=
      (hU.differentiable (by norm_num) p).hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
    rw [hf.fderiv]
    rfl
  have hsec_eq : ∀ (i j : Fin N) (p : ℝ × EuclideanSpace ℝ (Fin N)),
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ U (p.1, z)) y (EuclideanSpace.single j 1)) p.2
          (EuclideanSpace.single i 1) =
        fderiv ℝ (fderiv ℝ U) p (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single j 1) :=
    fun i j p ↦ by
      have hfd_U : DifferentiableAt ℝ (fderiv ℝ U) p :=
        (hU2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p
      have hev : (fun y ↦ fderiv ℝ (fun z ↦ U (p.1, z)) y (EuclideanSpace.single j 1)) =
          (fun p' ↦ fderiv ℝ U p' (0, EuclideanSpace.single j 1)) ∘ (fun y ↦ (p.1, id y)) :=
        funext fun y ↦ hsp_eq j (p.1, y)
      have hL := hfd_U.hasFDerivAt.clm_apply
        (hasFDerivAt_const ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) p)
      have hg := hL.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
      rw [hev, hg.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply]
  have hsp_c : ∀ j : Fin N, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      fderiv ℝ (fun y ↦ U (p.1, y)) p.2 (EuclideanSpace.single j 1)) := fun j ↦ by
    simp_rw [hsp_eq j]
    exact hU_fd_cont.clm_apply continuous_const
  have hsec_c : ∀ i j : Fin N, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ U (p.1, z)) y (EuclideanSpace.single j 1)) p.2
        (EuclideanSpace.single i 1)) := fun i j ↦ by
    simp_rw [hsec_eq i j]
    exact (hU_snd_cont.clm_apply continuous_const).clm_apply continuous_const
  have hΔ_cd4 : ContDiff ℝ 4 (Δ φ) := hφ.laplacian (m := 4) (by norm_num)
  have hΔ2_cd2 : ContDiff ℝ 2 (Δ (Δ φ)) := hΔ_cd4.laplacian (m := 2) (by norm_num)
  have hΔ3_c : Continuous (Δ (Δ (Δ φ))) :=
    (hΔ2_cd2.laplacian (m := 0) (by norm_num)).continuous
  have hf2_c : ∀ j k : Fin N, Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) :=
    fun j k ↦
      (((hφ.of_le (by norm_num)).fderiv_right (m := 1) le_rfl).continuous_fderiv
        one_ne_zero |>.clm_apply continuous_const).clm_apply continuous_const
  have hf2Δ_c : ∀ j k : Fin N, Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦
      fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) :=
    fun j k ↦
      (((hΔ_cd4.of_le (by norm_num)).fderiv_right (m := 1) le_rfl).continuous_fderiv
        one_ne_zero |>.clm_apply continuous_const).clm_apply continuous_const
  have hgrad_c : Continuous (∇ φ) := by
    have heq : ∇ φ = fun x ↦ (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ φ x) := rfl
    rw [heq]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      ((hφ.of_le (by norm_num)).continuous_fderiv one_ne_zero)
  have hzero_all : ∀ x ∉ tsupport (∇ φ),
      ∇ φ x = 0 ∧ Δ φ x = 0 ∧ Δ (Δ φ) x = 0 ∧ Δ (Δ (Δ φ)) x = 0 ∧
        fderiv ℝ (fderiv ℝ φ) x = 0 ∧ fderiv ℝ (fderiv ℝ (Δ φ)) x = 0 := by
    intro x hx
    have hf1 := notMem_tsupport_grad_fderiv_eventuallyEq_zero hx
    have hΔ1 : Δ φ =ᶠ[𝓝 x] 0 := laplacian_eventuallyEq_zero_of_fderiv hf1
    have hfΔ : fderiv ℝ (Δ φ) =ᶠ[𝓝 x] 0 := fderiv_eventuallyEq_zero_of_eventuallyEq_zero hΔ1
    have hΔ2 : Δ (Δ φ) =ᶠ[𝓝 x] 0 := laplacian_eventuallyEq_zero_of_fderiv hfΔ
    have hfΔ2 : fderiv ℝ (Δ (Δ φ)) =ᶠ[𝓝 x] 0 :=
      fderiv_eventuallyEq_zero_of_eventuallyEq_zero hΔ2
    have hΔ3 : Δ (Δ (Δ φ)) =ᶠ[𝓝 x] 0 := laplacian_eventuallyEq_zero_of_fderiv hfΔ2
    refine ⟨image_eq_zero_of_notMem_tsupport hx, hΔ1.eq_of_nhds, hΔ2.eq_of_nhds, hΔ3.eq_of_nhds,
      ?_, ?_⟩
    · rw [hf1.fderiv_eq, fderiv_zero, Pi.zero_apply]
    · rw [hfΔ.fderiv_eq, fderiv_zero, Pi.zero_apply]
  have ht1 : Continuous (fun t : ℝ ↦ ∑ j : Fin N, ∑ k : Fin N, ∫ x,
      Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) *
        fderiv ℝ (fun y ↦ U (t, y)) x (EuclideanSpace.single j 1) *
        starRingEnd ℂ (fderiv ℝ (fun y ↦ U (t, y)) x (EuclideanSpace.single k 1))) := by
    refine continuous_finset_sum Finset.univ fun j _ ↦ continuous_finset_sum Finset.univ
      fun k _ ↦ continuous_integral_of_continuous_tsupport_grad hsupp ?_ fun t x hx ↦ ?_
    · exact ((Complex.continuous_ofReal.comp ((hf2Δ_c j k).comp continuous_snd)).mul
        (hsp_c j)).mul (Complex.conjCLE.continuous.comp (hsp_c k))
    · simp [(hzero_all x hx).2.2.2.2.2]
  have ht2 : Continuous (fun t : ℝ ↦ ∫ x, Δ (Δ (Δ φ)) x * ‖U (t, x)‖ ^ 2) :=
    continuous_integral_of_continuous_tsupport_grad hsupp
      ((hΔ3_c.comp continuous_snd).mul (hU_cont.norm.pow 2))
      fun _ x hx ↦ by simp [(hzero_all x hx).2.2.2.1]
  have ht3 : Continuous (fun t : ℝ ↦ spatialHessianTerm φ U t) := by
    unfold spatialHessianTerm
    refine continuous_finset_sum Finset.univ fun i _ ↦ continuous_finset_sum Finset.univ
      fun j _ ↦ continuous_finset_sum Finset.univ fun k _ ↦
        continuous_integral_of_continuous_tsupport_grad hsupp ?_ fun t x hx ↦ ?_
    · exact ((Complex.continuous_ofReal.comp ((hf2_c j k).comp continuous_snd)).mul
        (hsec_c i k)).mul (Complex.conjCLE.continuous.comp (hsec_c i j))
    · simp [(hzero_all x hx).2.2.2.2.1]
  have ht4 : Continuous (fun t : ℝ ↦ ∫ x, Δ (Δ φ) x * ∑ j : Fin N,
      ‖fderiv ℝ (fun y ↦ U (t, y)) x (EuclideanSpace.single j 1)‖ ^ 2) :=
    continuous_integral_of_continuous_tsupport_grad hsupp
      ((hΔ2_cd2.continuous.comp continuous_snd).mul
        (continuous_finset_sum Finset.univ fun j _ ↦ (hsp_c j).norm.pow 2))
      fun _ x hx ↦ by simp [(hzero_all x hx).2.2.1]
  have hδ_pos : ∀ p : ℝ × EuclideanSpace ℝ (Fin N), ‖U p‖ ^ 2 + δ ^ 2 ≠ 0 := fun _ ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ)).ne'
  have hε_pos : ∀ p : ℝ × EuclideanSpace ℝ (Fin N), ‖p.2‖ ^ 2 + ε ^ 2 ≠ 0 := fun _ ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne'
  have hUδ_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
        ((‖U p‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
          (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) -
       (‖U p‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) * ‖U p‖ ^ 2)) :=
    (continuous_const.mul ((((hU_cont.norm.pow 2).add continuous_const).rpow_const
        fun p ↦ Or.inl (hδ_pos p)).sub continuous_const)).sub
      ((((hU_cont.norm.pow 2).add continuous_const).rpow_const
        fun p ↦ Or.inl (hδ_pos p)).mul (hU_cont.norm.pow 2))
  have hUGδ_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
        ((‖U p‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
          (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))))) :=
    continuous_const.mul ((((hU_cont.norm.pow 2).add continuous_const).rpow_const
      fun p ↦ Or.inl (hδ_pos p)).sub continuous_const)
  have ht5 : Continuous (fun t : ℝ ↦ ∫ x, Δ φ x * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
      ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
        ((‖U (t, x)‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
          (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) -
       (‖U (t, x)‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) * ‖U (t, x)‖ ^ 2)) :=
    continuous_integral_of_continuous_tsupport_grad hsupp
      ((((hΔ_cd4.continuous.comp continuous_snd).mul
        ((((continuous_snd.norm.pow 2).add continuous_const).rpow_const
          fun p ↦ Or.inl (hε_pos p))))).mul hUδ_c)
      fun _ x hx ↦ by simp [(hzero_all x hx).2.1]
  have ht6 : Continuous (fun t : ℝ ↦
      ∫ x, (-b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ) *
        ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
          ((‖U (t, x)‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
            (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))))) :=
    continuous_integral_of_continuous_tsupport_grad hsupp
      (((continuous_const.mul (((continuous_snd.norm.pow 2).add continuous_const).rpow_const
        fun p ↦ Or.inl (hε_pos p))).mul
        ((hgrad_c.comp continuous_snd).inner continuous_snd)).mul hUGδ_c)
      fun _ x hx ↦ by simp [(hzero_all x hx).1]
  exact (((((continuous_const.mul (Complex.continuous_re.comp ht1)).add ht2).add
    (continuous_const.mul (Complex.continuous_re.comp ht3))).sub
    (continuous_const.mul ht4)).add (continuous_const.mul ht5)).add (continuous_const.mul ht6)

/-- Interval-integral form of the regularized strong virial identity on `[0, τ] ⊆ [0, T]`,
expressed in terms of `virialFunctional` and `virialDerivRHSReg`. -/
theorem virial_intervalIntegral_of_strong {N : ℕ} (hN : 5 ≤ N) {b ε δ T : ℝ}
    (hb4 : b < 4) (hε : 0 < ε) (hδ : 0 < δ)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ))
    {U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} (hU : IsSmoothRegIBNLSSolution N b ε δ T U)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (g : ℝ → ℝ)
    (hg : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 τ),
      g t = virialDerivRHSReg N b ε δ φ (ofContDiffMemLpH2
        (((hU.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) :
          ContDiff ℝ 2 (fun x ↦ U (t, x))))
        (hU.memLp t ⟨ht.1, ht.2.trans hτT⟩) (hU.memLp_laplacian t ⟨ht.1, ht.2.trans hτT⟩))) :
    virialFunctional N φ (ofContDiffMemLpH2
        (((hU.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) :
          ContDiff ℝ 2 (fun x ↦ U (τ, x))))
        (hU.memLp τ ⟨hτ0, hτT⟩) (hU.memLp_laplacian τ ⟨hτ0, hτT⟩)) -
      virialFunctional N φ (ofContDiffMemLpH2
        (((hU.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) :
          ContDiff ℝ 2 (fun x ↦ U (0, x))))
        (hU.memLp 0 ⟨le_rfl, hτ0.trans hτT⟩) (hU.memLp_laplacian 0 ⟨le_rfl, hτ0.trans hτT⟩)) =
      ∫ t in (0 : ℝ)..τ, g t := by
  have hderiv : ∀ t ∈ Set.uIcc 0 τ,
      HasDerivAt (fun s ↦ smoothVirial N φ (fun x ↦ U (s, x)))
        (smoothVirialDerivRHSReg N b ε δ φ U t) t := by
    intro t ht
    rw [Set.uIcc_of_le hτ0] at ht
    have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans hτT⟩
    rw [smoothVirialDerivRHSReg_eq hU htT]
    exact virial_identity_of_strong hN hb4 hε hδ hφ hsupp hU htT
  have hint : IntervalIntegrable (smoothVirialDerivRHSReg N b ε δ φ U) volume 0 τ :=
    (continuous_smoothVirialDerivRHSReg hε hδ hφ hsupp hU.contDiff).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hcongr : ∫ t in (0 : ℝ)..τ, g t =
      ∫ t in (0 : ℝ)..τ, smoothVirialDerivRHSReg N b ε δ φ U t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hτ0] at ht
    rw [hg t ht, smoothVirialDerivRHSReg_eq hU ⟨ht.1, ht.2.trans hτT⟩]
  have hcdτ : ContDiff ℝ 2 (fun x ↦ U (τ, x)) :=
    (hU.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have hcd0 : ContDiff ℝ 2 (fun x ↦ U (0, x)) :=
    (hU.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  rw [hcongr, hftc,
    virialFunctional_ofContDiffMemLpH2 φ hcdτ (hU.memLp τ ⟨hτ0, hτT⟩)
      (hU.memLp_laplacian τ ⟨hτ0, hτT⟩),
    virialFunctional_ofContDiffMemLpH2 φ hcd0 (hU.memLp 0 ⟨le_rfl, hτ0.trans hτT⟩)
      (hU.memLp_laplacian 0 ⟨le_rfl, hτ0.trans hτT⟩)]

/-- Interval integrability of the regularized localized virial derivative along `[0, τ] ⊆ [0, T]`
for any smooth `(ε, δ)`-regularized solution `U`. -/
theorem intervalIntegrable_virialDerivRHSReg_of_strong {N : ℕ} {b ε δ T : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ))
    {U : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} (hU : IsSmoothRegIBNLSSolution N b ε δ T U)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (g : ℝ → ℝ)
    (hg : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 τ),
      g t = virialDerivRHSReg N b ε δ φ (ofContDiffMemLpH2
        (((hU.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) :
          ContDiff ℝ 2 (fun x ↦ U (t, x))))
        (hU.memLp t ⟨ht.1, ht.2.trans hτT⟩) (hU.memLp_laplacian t ⟨ht.1, ht.2.trans hτT⟩))) :
    IntervalIntegrable g volume 0 τ := by
  have hint : IntervalIntegrable (smoothVirialDerivRHSReg N b ε δ φ U) volume 0 τ :=
    (continuous_smoothVirialDerivRHSReg hε hδ hφ hsupp hU.contDiff).intervalIntegrable 0 τ
  refine hint.congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le hτ0] at ht
  have ht_cc : t ∈ Set.Icc 0 τ := ⟨ht.1.le, ht.2⟩
  rw [hg t ht_cc, smoothVirialDerivRHSReg_eq hU ⟨ht_cc.1, ht_cc.2.trans hτT⟩]

end StrongRegularizedVirial

end BiharmonicSchrodinger
