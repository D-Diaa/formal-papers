/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.BrownianMotion.Integrated
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrated Wiener Process Kernels, Derivative Stacks, and Spatiotemporal Kronecker Kernels

This module develops the covariance kernel theory for $\nu$-fold integrated Wiener processes
($\nu \in \mathbb{N}$), their full $(\nu + 1)$-component derivative state-space vectors, and
separable spatiotemporal products over arbitrary spatial index sets:

1. **$\nu$-fold integrated Wiener kernel (`ProbabilityTheory.iwpKernel`)**:
   defines the Volterra-type integral kernel
   `iwpKernel ν s t = ∫ τ in (0 : ℝ)..min s t, ((s - τ)^ν / ν!) * ((t - τ)^ν / ν!)`
   for `s, t : ℝ≥0`, establishes symmetry and boundary vanishing, evaluates
   `iwpKernel 0 s t = min s t`,
   `iwpKernel ν t t = t ^ (2 * ν + 1) / ((2 * ν + 1) * (ν!) ^ 2)`, and the cubic spline kernel
   `iwpKernel 1 s t = min(s, t)^2 * (3 max(s, t) - min(s, t)) / 6`, and bridges `iwpKernel 1` to
   `IsBrownianReal.covariance_integratedBrownian`.
2. **Full $(\nu + 1)$-derivative stack kernel (`ProbabilityTheory.iwpDerivativeKernel`)**:
   defines the joint covariance kernel on `ℝ≥0 × Fin (ν + 1)` coupling derivative orders
   `p, q : Fin (ν + 1)` via `ν - p` and `ν - q`, proves positive-semidefiniteness
   (`isCovarianceKernel_iwpDerivativeKernel`) via an explicit truncated-power feature representation
   on `[0, T]`, deduces `isCovarianceKernel_iwpKernel`, and realizes the canonical centered Gaussian
   state-space process via `ProbabilityTheory.gaussianProcessLaw`.
3. **Separable spatiotemporal covariance kernels and Kronecker factorization**:
   defines `ProbabilityTheory.spatiotemporalKernel` on `T × S`, proves positive-semidefiniteness via
   Kronecker products of principal Gram matrices (`isCovarianceKernel_spatiotemporalKernel`),
   specializes `gaussianProcessLaw` to spatiotemporal and integrated-Wiener processes, and proves
   that the grid matrix `ProbabilityTheory.spatiotemporalDiffusion` factors as
   `spatialGramMatrix K_T t ⊗ₖ spatialGramMatrix K_S x` and is symmetric and positive semidefinite.
4. **Non-degenerate witness (`ProbabilityTheory.exists_spatiotemporal_iwp_kernel_witness`)**:
   instantiates the full integrated Wiener, derivative-stack, and Kronecker spatiotemporal package
   explicitly at `ν = 1` with `K_S x y = x * y`.

## Main declarations

* `ProbabilityTheory.iwpKernel`, `ProbabilityTheory.iwpKernel_def`,
  `ProbabilityTheory.iwpKernel_apply`, `ProbabilityTheory.iwpKernel_symm`,
  `ProbabilityTheory.iwpKernel_zero_left`, `ProbabilityTheory.iwpKernel_zero_right`,
  `ProbabilityTheory.iwpKernel_zero_eq`, `ProbabilityTheory.iwpKernel_self`,
  `ProbabilityTheory.iwpKernel_one_eq`,
  `ProbabilityTheory.iwpKernel_one_eq_covariance_integratedBrownian`,
  `ProbabilityTheory.isCovarianceKernel_iwpKernel`.
* `ProbabilityTheory.iwpDerivativeKernel`, `ProbabilityTheory.iwpDerivativeKernel_def`,
  `ProbabilityTheory.iwpDerivativeKernel_apply`, `ProbabilityTheory.iwpDerivativeKernel_symm`,
  `ProbabilityTheory.iwpDerivativeKernel_zero_order`,
  `ProbabilityTheory.isCovarianceKernel_iwpDerivativeKernel`,
  `ProbabilityTheory.iwpDerivativeKernel_gaussianProcessLaw_spec`.
* `ProbabilityTheory.spatiotemporalKernel`, `ProbabilityTheory.spatiotemporalKernel_def`,
  `ProbabilityTheory.spatiotemporalKernel_apply`, `ProbabilityTheory.spatiotemporalKernel_symm`,
  `ProbabilityTheory.isCovarianceKernel_spatiotemporalKernel`,
  `ProbabilityTheory.spatiotemporalKernel_gaussianProcessLaw_spec`,
  `ProbabilityTheory.spatiotemporal_iwp_gaussianProcessLaw_spec`.
* `ProbabilityTheory.spatialGramMatrix`, `ProbabilityTheory.spatialGramMatrix_def`,
  `ProbabilityTheory.spatialGramMatrix_apply`, `ProbabilityTheory.spatialGramMatrix_isSymm`,
  `ProbabilityTheory.spatialGramMatrix_posSemidef`.
* `ProbabilityTheory.spatiotemporalDiffusion`, `ProbabilityTheory.spatiotemporalDiffusion_def`,
  `ProbabilityTheory.spatiotemporalDiffusion_apply`,
  `ProbabilityTheory.spatiotemporalKernel_grid_eq_kronecker`,
  `ProbabilityTheory.spatiotemporalDiffusion_isSymm`,
  `ProbabilityTheory.spatiotemporalDiffusion_posSemidef`.
* `ProbabilityTheory.exists_spatiotemporal_iwp_kernel_witness`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped Kronecker NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### $\nu$-fold integrated Wiener covariance kernel -/

section IWPKernel

/-- The **$\nu$-fold integrated Wiener covariance kernel** on `ℝ≥0`, defined for `ν : ℕ` and
times `s, t : ℝ≥0` by the Volterra inner product
`∫ τ in (0 : ℝ)..min (s : ℝ) t, (((s : ℝ) - τ) ^ ν / ν!) * (((t : ℝ) - τ) ^ ν / ν!)`. -/
def iwpKernel (ν : ℕ) (s t : ℝ≥0) : ℝ :=
  ∫ τ in (0 : ℝ)..min (s : ℝ) (t : ℝ),
    (((s : ℝ) - τ) ^ ν / (ν.factorial : ℝ)) * (((t : ℝ) - τ) ^ ν / (ν.factorial : ℝ))

/-- Definitional expansion of `iwpKernel`. -/
theorem iwpKernel_def (ν : ℕ) :
    iwpKernel ν = fun s t : ℝ≥0 ↦
      ∫ τ in (0 : ℝ)..min (s : ℝ) (t : ℝ),
        (((s : ℝ) - τ) ^ ν / (ν.factorial : ℝ)) * (((t : ℝ) - τ) ^ ν / (ν.factorial : ℝ)) :=
  rfl

/-- Pointwise evaluation of `iwpKernel`. -/
@[grind =]
theorem iwpKernel_apply (ν : ℕ) (s t : ℝ≥0) :
    iwpKernel ν s t =
      ∫ τ in (0 : ℝ)..min (s : ℝ) (t : ℝ),
        (((s : ℝ) - τ) ^ ν / (ν.factorial : ℝ)) * (((t : ℝ) - τ) ^ ν / (ν.factorial : ℝ)) :=
  rfl

/-- Symmetry of `iwpKernel`: `iwpKernel ν s t = iwpKernel ν t s`. -/
theorem iwpKernel_symm (ν : ℕ) (s t : ℝ≥0) : iwpKernel ν s t = iwpKernel ν t s := by
  simp only [iwpKernel_apply, min_comm (s : ℝ) (t : ℝ), mul_comm]

/-- Left boundary vanishing: `iwpKernel ν 0 t = 0`. -/
@[simp]
theorem iwpKernel_zero_left (ν : ℕ) (t : ℝ≥0) : iwpKernel ν 0 t = 0 := by
  simp [iwpKernel_apply]

/-- Right boundary vanishing: `iwpKernel ν s 0 = 0`. -/
@[simp]
theorem iwpKernel_zero_right (ν : ℕ) (s : ℝ≥0) : iwpKernel ν s 0 = 0 := by
  rw [iwpKernel_symm, iwpKernel_zero_left]

/-- For `ν = 0`, `iwpKernel 0` reduces to the standard Brownian covariance kernel `min s t`. -/
@[simp]
theorem iwpKernel_zero_eq (s t : ℝ≥0) : iwpKernel 0 s t = min (s : ℝ) (t : ℝ) := by
  simp [iwpKernel_apply]

/-- Closed-form diagonal variance of the $\nu$-fold integrated Wiener kernel:
`iwpKernel ν t t = t ^ (2 * ν + 1) / ((2 * ν + 1) * (ν!) ^ 2)`. -/
theorem iwpKernel_self (ν : ℕ) (t : ℝ≥0) :
    iwpKernel ν t t =
      (t : ℝ) ^ (2 * ν + 1) / (((2 * ν + 1 : ℕ) : ℝ) * (ν.factorial : ℝ) ^ 2) := by
  rw [iwpKernel_apply, min_self]
  have hsub :
      (∫ τ in (0 : ℝ)..(t : ℝ),
          (((t : ℝ) - τ) ^ ν / (ν.factorial : ℝ)) * (((t : ℝ) - τ) ^ ν / (ν.factorial : ℝ))) =
        ∫ u in (0 : ℝ)..(t : ℝ), (u ^ (2 * ν)) / (ν.factorial : ℝ) ^ 2 := by
    have hcomp :=
      intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ (u ^ ν / (ν.factorial : ℝ)) * (u ^ ν / (ν.factorial : ℝ)))
        (t : ℝ) (a := (0 : ℝ)) (b := (t : ℝ))
    simp only [sub_self, sub_zero] at hcomp
    rw [hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [div_mul_div_comm, ← pow_add, two_mul, ← pow_two]
  rw [hsub, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero (2 * ν)),
    sub_zero, div_div]
  push_cast
  ring

/-- Exact cubic spline formula for `iwpKernel 1`:
`iwpKernel 1 s t = min(s, t)^2 * (3 * max(s, t) - min(s, t)) / 6`. -/
theorem iwpKernel_one_eq (s t : ℝ≥0) :
    iwpKernel 1 s t = (min (s : ℝ) t) ^ 2 * (3 * max (s : ℝ) t - min (s : ℝ) t) / 6 := by
  wlog hst : s ≤ t generalizing s t
  · rw [iwpKernel_symm, min_comm (s : ℝ) t, max_comm (s : ℝ) t]
    exact this t s (le_of_not_ge hst)
  have hstR : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  rw [iwpKernel_apply, min_eq_left hstR, max_eq_right hstR]
  have hsimp :
      (∫ τ in (0 : ℝ)..(s : ℝ),
          (((s : ℝ) - τ) ^ 1 / (Nat.factorial 1 : ℝ)) *
            (((t : ℝ) - τ) ^ 1 / (Nat.factorial 1 : ℝ))) =
        ∫ τ in (0 : ℝ)..(s : ℝ), ((s : ℝ) - τ) * ((t : ℝ) - τ) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp
  rw [hsimp]
  have hsub :=
    intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u * (((t : ℝ) - s) + u)) (s : ℝ) (a := (0 : ℝ)) (b := (s : ℝ))
  simp only [sub_self, sub_zero] at hsub
  have heq_sub :
      (∫ τ in (0 : ℝ)..(s : ℝ), ((s : ℝ) - τ) * ((t : ℝ) - τ)) =
        ∫ u in (0 : ℝ)..(s : ℝ), u * (((t : ℝ) - s) + u) := by
    rw [← hsub]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    ring
  rw [heq_sub]
  have heq_poly :
      (∫ u in (0 : ℝ)..(s : ℝ), u * (((t : ℝ) - s) + u)) =
        ∫ u in (0 : ℝ)..(s : ℝ), (((t : ℝ) - s) * u + u ^ 2) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  rw [heq_poly,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  ring

/-- **Bridge to integrated Brownian motion**: for any Brownian motion `B` under `P`, `iwpKernel 1`
equals the covariance kernel of `integratedBrownian B`. -/
theorem iwpKernel_one_eq_covariance_integratedBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    iwpKernel 1 s t = cov[integratedBrownian B s, integratedBrownian B t; P] := by
  rw [iwpKernel_one_eq, hB.covariance_integratedBrownian]

end IWPKernel

/-! ### Full $(\nu + 1)$-derivative stack IWP kernel and positive-semidefiniteness -/

section IWPDerivativeKernel

/-- The **$(\nu + 1)$-derivative stack IWP covariance kernel** on `ℝ≥0 × Fin (ν + 1)`, coupling
derivative orders `p, q : Fin (ν + 1)` of the $\nu$-fold integrated Wiener process via
`∫ τ in (0 : ℝ)..min s t, ((s - τ)^(ν - p) / (ν - p)!) * ((t - τ)^(ν - q) / (ν - q)!)`. -/
def iwpDerivativeKernel (ν : ℕ) (a b : ℝ≥0 × Fin (ν + 1)) : ℝ :=
  ∫ τ in (0 : ℝ)..min (a.1 : ℝ) (b.1 : ℝ),
    (((a.1 : ℝ) - τ) ^ (ν - (a.2 : ℕ)) / ((ν - (a.2 : ℕ)).factorial : ℝ)) *
      (((b.1 : ℝ) - τ) ^ (ν - (b.2 : ℕ)) / ((ν - (b.2 : ℕ)).factorial : ℝ))

/-- Definitional expansion of `iwpDerivativeKernel`. -/
theorem iwpDerivativeKernel_def (ν : ℕ) :
    iwpDerivativeKernel ν = fun a b : ℝ≥0 × Fin (ν + 1) ↦
      ∫ τ in (0 : ℝ)..min (a.1 : ℝ) (b.1 : ℝ),
        (((a.1 : ℝ) - τ) ^ (ν - (a.2 : ℕ)) / ((ν - (a.2 : ℕ)).factorial : ℝ)) *
          (((b.1 : ℝ) - τ) ^ (ν - (b.2 : ℕ)) / ((ν - (b.2 : ℕ)).factorial : ℝ)) :=
  rfl

/-- Pointwise evaluation of `iwpDerivativeKernel`. -/
@[grind =]
theorem iwpDerivativeKernel_apply (ν : ℕ) (a b : ℝ≥0 × Fin (ν + 1)) :
    iwpDerivativeKernel ν a b =
      ∫ τ in (0 : ℝ)..min (a.1 : ℝ) (b.1 : ℝ),
        (((a.1 : ℝ) - τ) ^ (ν - (a.2 : ℕ)) / ((ν - (a.2 : ℕ)).factorial : ℝ)) *
          (((b.1 : ℝ) - τ) ^ (ν - (b.2 : ℕ)) / ((ν - (b.2 : ℕ)).factorial : ℝ)) :=
  rfl

/-- Symmetry of `iwpDerivativeKernel`. -/
theorem iwpDerivativeKernel_symm (ν : ℕ) (a b : ℝ≥0 × Fin (ν + 1)) :
    iwpDerivativeKernel ν a b = iwpDerivativeKernel ν b a := by
  simp only [iwpDerivativeKernel_apply, min_comm (a.1 : ℝ) (b.1 : ℝ), mul_comm]

/-- Evaluating `iwpDerivativeKernel` at derivative order `0` recovers `iwpKernel`. -/
@[simp]
theorem iwpDerivativeKernel_zero_order (ν : ℕ) (s t : ℝ≥0) :
    iwpDerivativeKernel ν (s, 0) (t, 0) = iwpKernel ν s t := by
  simp [iwpDerivativeKernel_apply, iwpKernel_apply]

/-- Truncated Volterra power feature map on `ℝ≥0 × Fin (ν + 1)`. -/
private def iwpDerivativeFeature (ν : ℕ) (a : ℝ≥0 × Fin (ν + 1)) (τ : ℝ) : ℝ :=
  if τ ≤ (a.1 : ℝ) then
    ((a.1 : ℝ) - τ) ^ (ν - (a.2 : ℕ)) / ((ν - (a.2 : ℕ)).factorial : ℝ)
  else 0

private lemma measurable_iwpDerivativeFeature (ν : ℕ) (a : ℝ≥0 × Fin (ν + 1)) :
    Measurable (iwpDerivativeFeature ν a) :=
  Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

private lemma iwpDerivativeFeature_intervalIntegrable_mul (ν : ℕ)
    (a b : ℝ≥0 × Fin (ν + 1)) (T : ℝ≥0) :
    IntervalIntegrable (fun τ ↦ iwpDerivativeFeature ν a τ * iwpDerivativeFeature ν b τ)
      volume (0 : ℝ) (T : ℝ) := by
  have hmeas : AEStronglyMeasurable
      (fun τ ↦ iwpDerivativeFeature ν a τ * iwpDerivativeFeature ν b τ)
      (volume.restrict (uIoc (0 : ℝ) T)) :=
    ((measurable_iwpDerivativeFeature ν a).mul
      (measurable_iwpDerivativeFeature ν b)).aestronglyMeasurable
  let C : ℝ :=
    ((max (a.1 : ℝ) T) ^ (ν - (a.2 : ℕ)) / ((ν - (a.2 : ℕ)).factorial : ℝ)) *
      ((max (b.1 : ℝ) T) ^ (ν - (b.2 : ℕ)) / ((ν - (b.2 : ℕ)).factorial : ℝ))
  refine (intervalIntegrable_const (c := C)).mono_fun' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
  rw [uIoc_of_le (NNReal.coe_nonneg T)] at hτ
  have hbd (x : ℝ≥0 × Fin (ν + 1)) :
      |iwpDerivativeFeature ν x τ| ≤
        (max (x.1 : ℝ) T) ^ (ν - (x.2 : ℕ)) / ((ν - (x.2 : ℕ)).factorial : ℝ) := by
    by_cases hx : τ ≤ (x.1 : ℝ)
    · simp only [iwpDerivativeFeature, hx, ↓reduceIte]
      have h0 : 0 ≤ (x.1 : ℝ) - τ := sub_nonneg.mpr hx
      have hle : (x.1 : ℝ) - τ ≤ max (x.1 : ℝ) T := by
        have hτ0 : 0 ≤ τ := hτ.1.le
        exact (sub_le_self _ hτ0).trans (le_max_left _ _)
      rw [abs_of_nonneg (div_nonneg (pow_nonneg h0 _) (Nat.cast_nonneg _))]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hle _) (Nat.cast_nonneg _)
    · simp only [iwpDerivativeFeature, hx, ↓reduceIte, abs_zero]
      exact div_nonneg (pow_nonneg (le_trans (NNReal.coe_nonneg T) (le_max_right _ _)) _)
        (Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hbd a) (hbd b) (abs_nonneg _)
    (div_nonneg (pow_nonneg (le_trans (NNReal.coe_nonneg T) (le_max_right _ _)) (ν - (a.2 : ℕ)))
      (Nat.cast_nonneg _))

private lemma integral_iwpDerivativeFeature_mul_eq (ν : ℕ) (a b : ℝ≥0 × Fin (ν + 1))
    {T : ℝ≥0} (ha : a.1 ≤ T) (_hb : b.1 ≤ T) :
    (∫ τ in (0 : ℝ)..(T : ℝ), iwpDerivativeFeature ν a τ * iwpDerivativeFeature ν b τ) =
      iwpDerivativeKernel ν a b := by
  let m : ℝ := min (a.1 : ℝ) (b.1 : ℝ)
  have hm0 : 0 ≤ m := le_min (NNReal.coe_nonneg a.1) (NNReal.coe_nonneg b.1)
  have hmT : m ≤ (T : ℝ) := (min_le_left _ _).trans (NNReal.coe_le_coe.mpr ha)
  have hint := iwpDerivativeFeature_intervalIntegrable_mul ν a b T
  have hint1 : IntervalIntegrable
      (fun τ ↦ iwpDerivativeFeature ν a τ * iwpDerivativeFeature ν b τ) volume 0 m :=
    hint.mono_set (uIcc_subset_uIcc_left
      (by rw [uIcc_of_le (NNReal.coe_nonneg T)]; exact ⟨hm0, hmT⟩))
  have hint2 : IntervalIntegrable
      (fun τ ↦ iwpDerivativeFeature ν a τ * iwpDerivativeFeature ν b τ) volume m T :=
    hint.mono_set (uIcc_subset_uIcc_right
      (by rw [uIcc_of_le (NNReal.coe_nonneg T)]; exact ⟨hm0, hmT⟩))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 :
      (∫ τ in (0 : ℝ)..m, iwpDerivativeFeature ν a τ * iwpDerivativeFeature ν b τ) =
        iwpDerivativeKernel ν a b := by
    rw [iwpDerivativeKernel_apply]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hm0] at hτ
    have hτa : τ ≤ (a.1 : ℝ) := hτ.2.trans (min_le_left _ _)
    have hτb : τ ≤ (b.1 : ℝ) := hτ.2.trans (min_le_right _ _)
    simp [iwpDerivativeFeature, hτa, hτb]
  have h2 :
      (∫ τ in m..(T : ℝ), iwpDerivativeFeature ν a τ * iwpDerivativeFeature ν b τ) = 0 := by
    rw [intervalIntegral.integral_of_le hmT]
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    rcases le_or_gt (a.1 : ℝ) (b.1 : ℝ) with hab | hba
    · have hnot : ¬ τ ≤ (a.1 : ℝ) := by linarith [min_eq_left hab, hτ.1]
      simp [iwpDerivativeFeature, hnot]
    · have hnot : ¬ τ ≤ (b.1 : ℝ) := by linarith [min_eq_right hba.le, hτ.1]
      simp [iwpDerivativeFeature, hnot]
  rw [h1, h2, add_zero]

/-- **Positive-semidefiniteness of the $(\nu + 1)$-derivative stack IWP kernel**:
`iwpDerivativeKernel ν` is a valid covariance kernel on `ℝ≥0 × Fin (ν + 1)` for all `ν : ℕ`. -/
theorem isCovarianceKernel_iwpDerivativeKernel (ν : ℕ) :
    IsCovarianceKernel (iwpDerivativeKernel ν) := by
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by
      simpa using (iwpDerivativeKernel_symm ν i j).symm) fun c ↦ ?_
  let T : ℝ≥0 := I.sup Prod.fst
  have hT (i : I) : i.1.1 ≤ T := Finset.le_sup i.2
  have hint_pair (i j : I) :
      IntervalIntegrable
        (fun τ ↦ (c i * iwpDerivativeFeature ν i.1 τ) * (c j * iwpDerivativeFeature ν j.1 τ))
        volume (0 : ℝ) (T : ℝ) := by
    have h := (iwpDerivativeFeature_intervalIntegrable_mul ν i.1 j.1 T).const_mul (c i * c j)
    refine h.congr fun τ _ ↦ ?_
    ring
  have hsum_int :
      (∫ τ in (0 : ℝ)..(T : ℝ), (∑ i : I, c i * iwpDerivativeFeature ν i.1 τ) ^ 2) =
        star c ⬝ᵥ ((Matrix.of fun i j : I ↦ iwpDerivativeKernel ν i j) *ᵥ c) := by
    have hsq :
        (fun τ ↦ (∑ i : I, c i * iwpDerivativeFeature ν i.1 τ) ^ 2) =
          fun τ ↦ ∑ i : I, ∑ j : I,
            (c i * iwpDerivativeFeature ν i.1 τ) * (c j * iwpDerivativeFeature ν j.1 τ) := by
      ext τ
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hsq]
    have houter :
        (∫ τ in (0 : ℝ)..(T : ℝ), ∑ i : I, ∑ j : I,
            (c i * iwpDerivativeFeature ν i.1 τ) * (c j * iwpDerivativeFeature ν j.1 τ)) =
          ∑ i : I, ∫ τ in (0 : ℝ)..(T : ℝ), ∑ j : I,
            (c i * iwpDerivativeFeature ν i.1 τ) * (c j * iwpDerivativeFeature ν j.1 τ) :=
      intervalIntegral.integral_finsetSum fun i _ ↦
        (IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_pair i j).congr fun τ _ ↦ by
          simp only [Finset.sum_apply]
    rw [houter]
    have hinner (i : I) :
        (∫ τ in (0 : ℝ)..(T : ℝ), ∑ j : I,
            (c i * iwpDerivativeFeature ν i.1 τ) * (c j * iwpDerivativeFeature ν j.1 τ)) =
          ∑ j : I, ∫ τ in (0 : ℝ)..(T : ℝ),
            (c i * iwpDerivativeFeature ν i.1 τ) * (c j * iwpDerivativeFeature ν j.1 τ) :=
      intervalIntegral.integral_finsetSum fun j _ ↦ hint_pair i j
    simp_rw [hinner]
    have hterm (i j : I) :
        (∫ τ in (0 : ℝ)..(T : ℝ),
            (c i * iwpDerivativeFeature ν i.1 τ) * (c j * iwpDerivativeFeature ν j.1 τ)) =
          c i * (iwpDerivativeKernel ν i j * c j) := by
      have heq :
          (fun τ ↦ (c i * iwpDerivativeFeature ν i.1 τ) * (c j * iwpDerivativeFeature ν j.1 τ)) =
            fun τ ↦ (c i * c j) * (iwpDerivativeFeature ν i.1 τ * iwpDerivativeFeature ν j.1 τ)
              := by
        ext τ; ring
      rw [heq, intervalIntegral.integral_const_mul,
        integral_iwpDerivativeFeature_mul_eq ν i.1 j.1 (hT i) (hT j)]
      ring
    simp_rw [hterm]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
  rw [← hsum_int]
  exact intervalIntegral.integral_nonneg (NNReal.coe_nonneg T) fun τ _ ↦ sq_nonneg _

/-- **Positive-semidefiniteness of the $\nu$-fold IWP kernel**: `iwpKernel ν` is a covariance
kernel on `ℝ≥0` for every `ν : ℕ`. -/
theorem isCovarianceKernel_iwpKernel (ν : ℕ) : IsCovarianceKernel (iwpKernel ν) := by
  have heq : iwpKernel ν = fun s t : ℝ≥0 ↦ iwpDerivativeKernel ν (s, 0) (t, 0) := by
    ext s t
    exact (iwpDerivativeKernel_zero_order ν s t).symm
  rw [heq]
  exact (isCovarianceKernel_iwpDerivativeKernel ν).comp fun t : ℝ≥0 ↦ (t, (0 : Fin (ν + 1)))

/-- **Canonical Gaussian state-space realization for `iwpDerivativeKernel`**: under
`gaussianProcessLaw 0 (iwpDerivativeKernel ν)`, the coordinate process on `ℝ≥0 × Fin (ν + 1)` is a
centered Gaussian process whose covariance is `iwpDerivativeKernel ν`, and whose order-`0`
marginal has covariance `iwpKernel ν`. -/
theorem iwpDerivativeKernel_gaussianProcessLaw_spec (ν : ℕ) :
    let P := gaussianProcessLaw 0 (iwpDerivativeKernel ν)
      (isCovarianceKernel_iwpDerivativeKernel ν)
    IsGaussianProcess (fun a (ω : (ℝ≥0 × Fin (ν + 1)) → ℝ) ↦ ω a) P ∧
      (∀ a, ∫ ω, ω a ∂P = 0) ∧
      (∀ a b, cov[fun ω ↦ ω a, fun ω ↦ ω b; P] = iwpDerivativeKernel ν a b) ∧
      (∀ s t : ℝ≥0, cov[fun ω ↦ ω (s, 0), fun ω ↦ ω (t, 0); P] = iwpKernel ν s t) := by
  intro P
  refine ⟨isGaussianProcess_eval_gaussianProcessLaw _ _ _,
    fun a ↦ by simp [P],
    fun a b ↦ by simp [P],
    fun s t ↦ by simp [P]⟩

end IWPDerivativeKernel

/-! ### Separable spatiotemporal covariance kernels and Kronecker factorization -/

section SpatiotemporalKernel

/-- **Separable spatiotemporal covariance kernel** on `T × S`, given by the product
`K_T p.1 q.1 * K_S p.2 q.2`. -/
def spatiotemporalKernel {T S : Type*} (K_T : T → T → ℝ) (K_S : S → S → ℝ)
    (p q : T × S) : ℝ :=
  K_T p.1 q.1 * K_S p.2 q.2

/-- Definitional expansion of `spatiotemporalKernel`. -/
theorem spatiotemporalKernel_def {T S : Type*} (K_T : T → T → ℝ) (K_S : S → S → ℝ) :
    spatiotemporalKernel K_T K_S = fun p q : T × S ↦ K_T p.1 q.1 * K_S p.2 q.2 :=
  rfl

/-- Pointwise evaluation of `spatiotemporalKernel`. -/
@[simp, grind =]
theorem spatiotemporalKernel_apply {T S : Type*} (K_T : T → T → ℝ) (K_S : S → S → ℝ)
    (p q : T × S) : spatiotemporalKernel K_T K_S p q = K_T p.1 q.1 * K_S p.2 q.2 :=
  rfl

/-- Symmetry of `spatiotemporalKernel` from symmetry of its temporal and spatial factors. -/
theorem spatiotemporalKernel_symm {T S : Type*} {K_T : T → T → ℝ} {K_S : S → S → ℝ}
    (hT : ∀ s t, K_T s t = K_T t s) (hS : ∀ x y, K_S x y = K_S y x) (p q : T × S) :
    spatiotemporalKernel K_T K_S p q = spatiotemporalKernel K_T K_S q p := by
  simp only [spatiotemporalKernel_apply, hT p.1 q.1, hS p.2 q.2]

/-- **Positive-semidefiniteness of separable spatiotemporal kernels**: if `K_T` and `K_S` are
covariance kernels, then `spatiotemporalKernel K_T K_S` is a covariance kernel on `T × S`. -/
theorem isCovarianceKernel_spatiotemporalKernel {T S : Type*} {K_T : T → T → ℝ} {K_S : S → S → ℝ}
    (hT : IsCovarianceKernel K_T) (hS : IsCovarianceKernel K_S) :
    IsCovarianceKernel (spatiotemporalKernel K_T K_S) := by
  classical
  intro I
  let I_T : Finset T := I.image Prod.fst
  let I_S : Finset S := I.image Prod.snd
  let A : Matrix I_T I_T ℝ := Matrix.of fun t₁ t₂ : I_T ↦ K_T t₁ t₂
  let B : Matrix I_S I_S ℝ := Matrix.of fun x₁ x₂ : I_S ↦ K_S x₁ x₂
  have hAB : (A ⊗ₖ B).PosSemidef := (hT I_T).kronecker (hS I_S)
  let f : I → I_T × I_S :=
    fun p ↦ (⟨p.1.1, Finset.mem_image_of_mem Prod.fst p.2⟩,
      ⟨p.1.2, Finset.mem_image_of_mem Prod.snd p.2⟩)
  have heq : (Matrix.of fun p q : I ↦ spatiotemporalKernel K_T K_S p q) =
    (A ⊗ₖ B).submatrix f f := by
    ext p q
    simp [A, B, f, Matrix.kroneckerMap_apply]
  exact heq ▸ hAB.submatrix f

/-- **Canonical Gaussian process realization for a separable spatiotemporal kernel**: realizes the
canonical Gaussian process on `(T × S) → ℝ` with mean `m` and covariance
`spatiotemporalKernel K_T K_S`. -/
theorem spatiotemporalKernel_gaussianProcessLaw_spec {T S : Type*} (m : T × S → ℝ)
    {K_T : T → T → ℝ} {K_S : S → S → ℝ}
    (hT : IsCovarianceKernel K_T) (hS : IsCovarianceKernel K_S) :
    let P := gaussianProcessLaw m (spatiotemporalKernel K_T K_S)
      (isCovarianceKernel_spatiotemporalKernel hT hS)
    IsGaussianProcess (fun p (ω : (T × S) → ℝ) ↦ ω p) P ∧
      (∀ p, ∫ ω, ω p ∂P = m p) ∧
      (∀ p q, cov[fun ω ↦ ω p, fun ω ↦ ω q; P] = K_T p.1 q.1 * K_S p.2 q.2) := by
  intro P
  refine ⟨isGaussianProcess_eval_gaussianProcessLaw _ _ _,
    fun p ↦ by simp [P],
    fun p q ↦ by simp [P]⟩

/-- **Canonical spatiotemporal IWP state-space Gaussian process realization**: couples the full
$(\nu + 1)$-derivative IWP stack kernel `iwpDerivativeKernel ν` with any spatial covariance kernel
`K_S` on `(ℝ≥0 × Fin (ν + 1)) × S`. -/
theorem spatiotemporal_iwp_gaussianProcessLaw_spec {S : Type*} (ν : ℕ) {K_S : S → S → ℝ}
    (hS : IsCovarianceKernel K_S) :
    let P := gaussianProcessLaw 0 (spatiotemporalKernel (iwpDerivativeKernel ν) K_S)
      (isCovarianceKernel_spatiotemporalKernel (isCovarianceKernel_iwpDerivativeKernel ν) hS)
    IsGaussianProcess (fun p (ω : ((ℝ≥0 × Fin (ν + 1)) × S) → ℝ) ↦ ω p) P ∧
      (∀ p, ∫ ω, ω p ∂P = 0) ∧
      (∀ s p x t q y,
        cov[fun ω ↦ ω ((s, p), x), fun ω ↦ ω ((t, q), y); P] =
          iwpDerivativeKernel ν (s, p) (t, q) * K_S x y) ∧
      (∀ s x t y,
        cov[fun ω ↦ ω ((s, 0), x), fun ω ↦ ω ((t, 0), y); P] =
          iwpKernel ν s t * K_S x y) := by
  intro P
  refine ⟨isGaussianProcess_eval_gaussianProcessLaw _ _ _,
    fun p ↦ by simp [P],
    fun s p x t q y ↦ by simp [P],
    fun s x t y ↦ by simp [P]⟩

/-- The **Gram matrix** of a kernel `K_S : S → S → ℝ` evaluated on a finite or indexed spatial
point configuration `x : ι → S`. -/
def spatialGramMatrix {S ι : Type*} (K_S : S → S → ℝ) (x : ι → S) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ K_S (x i) (x j)

/-- Definitional expansion of `spatialGramMatrix`. -/
theorem spatialGramMatrix_def {S ι : Type*} (K_S : S → S → ℝ) (x : ι → S) :
    spatialGramMatrix K_S x = Matrix.of fun i j ↦ K_S (x i) (x j) :=
  rfl

/-- Entrywise evaluation of `spatialGramMatrix`. -/
@[simp, grind =]
theorem spatialGramMatrix_apply {S ι : Type*} (K_S : S → S → ℝ) (x : ι → S) (i j : ι) :
    spatialGramMatrix K_S x i j = K_S (x i) (x j) :=
  rfl

/-- Symmetry of `spatialGramMatrix` whenever the underlying kernel is symmetric. -/
theorem spatialGramMatrix_isSymm {S ι : Type*} {K_S : S → S → ℝ}
    (hS : ∀ a b, K_S a b = K_S b a) (x : ι → S) : (spatialGramMatrix K_S x).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, hS (x j) (x i)]

/-- **Positive-semidefiniteness of `spatialGramMatrix`**: for any covariance kernel `K_S` and any
spatial configuration `x : ι → S` indexed by a finite type `ι`, `spatialGramMatrix K_S x` is
positive semidefinite. -/
theorem spatialGramMatrix_posSemidef {S ι : Type*} [Finite ι] {K_S : S → S → ℝ}
    (hS : IsCovarianceKernel K_S) (x : ι → S) : (spatialGramMatrix K_S x).PosSemidef := by
  have := Fintype.ofFinite ι
  have hM := (hS.comp x) (Finset.univ : Finset ι)
  have heq : spatialGramMatrix K_S x =
      (Matrix.of fun i j : (Finset.univ : Finset ι) ↦ K_S (x i) (x j)).submatrix
        (fun i : ι ↦ ⟨i, Finset.mem_univ i⟩) (fun i : ι ↦ ⟨i, Finset.mem_univ i⟩) := by
    ext i j
    simp
  exact heq ▸ hM.submatrix _

/-- The **spatiotemporal diffusion / covariance matrix** obtained by evaluating a separable
spatiotemporal kernel `spatiotemporalKernel K_T K_S` on a product grid `(t : ι → T) × (x : κ → S)`.
-/
def spatiotemporalDiffusion {T S ι κ : Type*} (K_T : T → T → ℝ) (K_S : S → S → ℝ)
    (t : ι → T) (x : κ → S) : Matrix (ι × κ) (ι × κ) ℝ :=
  Matrix.of fun p q ↦ spatiotemporalKernel K_T K_S (t p.1, x p.2) (t q.1, x q.2)

/-- Definitional expansion of `spatiotemporalDiffusion`. -/
theorem spatiotemporalDiffusion_def {T S ι κ : Type*} (K_T : T → T → ℝ) (K_S : S → S → ℝ)
    (t : ι → T) (x : κ → S) :
    spatiotemporalDiffusion K_T K_S t x =
      Matrix.of fun p q ↦ spatiotemporalKernel K_T K_S (t p.1, x p.2) (t q.1, x q.2) :=
  rfl

/-- Entrywise evaluation of `spatiotemporalDiffusion`. -/
@[simp, grind =]
theorem spatiotemporalDiffusion_apply {T S ι κ : Type*} (K_T : T → T → ℝ) (K_S : S → S → ℝ)
    (t : ι → T) (x : κ → S) (p q : ι × κ) :
    spatiotemporalDiffusion K_T K_S t x p q = K_T (t p.1) (t q.1) * K_S (x p.2) (x q.2) :=
  rfl

/-- **Kronecker product factorization on product grids**: `spatiotemporalDiffusion K_T K_S t x`
equals the Kronecker product `spatialGramMatrix K_T t ⊗ₖ spatialGramMatrix K_S x`. -/
theorem spatiotemporalKernel_grid_eq_kronecker {T S ι κ : Type*} (K_T : T → T → ℝ)
    (K_S : S → S → ℝ) (t : ι → T) (x : κ → S) :
    spatiotemporalDiffusion K_T K_S t x =
      spatialGramMatrix K_T t ⊗ₖ spatialGramMatrix K_S x := by
  ext p q
  simp [Matrix.kroneckerMap_apply]

/-- Symmetry of `spatiotemporalDiffusion` from symmetry of `K_T` and `K_S`. -/
theorem spatiotemporalDiffusion_isSymm {T S ι κ : Type*} {K_T : T → T → ℝ} {K_S : S → S → ℝ}
    (hT : ∀ s₁ s₂, K_T s₁ s₂ = K_T s₂ s₁) (hS : ∀ x₁ x₂, K_S x₁ x₂ = K_S x₂ x₁)
    (t : ι → T) (x : κ → S) :
    (spatiotemporalDiffusion K_T K_S t x).IsSymm := by
  ext p q
  simp [Matrix.transpose_apply, hT (t q.1) (t p.1), hS (x q.2) (x p.2)]

/-- **Positive-semidefiniteness of `spatiotemporalDiffusion`**: for any covariance kernels `K_T`
and `K_S` and finite grids `t : ι → T`, `x : κ → S`, `spatiotemporalDiffusion K_T K_S t x` is
positive semidefinite. -/
theorem spatiotemporalDiffusion_posSemidef {T S ι κ : Type*} [Finite ι] [Finite κ]
    {K_T : T → T → ℝ} {K_S : S → S → ℝ}
    (hT : IsCovarianceKernel K_T) (hS : IsCovarianceKernel K_S) (t : ι → T) (x : κ → S) :
    (spatiotemporalDiffusion K_T K_S t x).PosSemidef := by
  rw [spatiotemporalKernel_grid_eq_kronecker]
  exact (spatialGramMatrix_posSemidef hT t).kronecker (spatialGramMatrix_posSemidef hS x)

end SpatiotemporalKernel

/-! ### Non-degenerate witness -/

section Witness

/-- **Non-degenerate witness for integrated Wiener and spatiotemporal Kronecker kernels**:
exhibits `ν = 1` with spatial linear kernel `K_S x y = x * y` on `ℝ`, verifying nonzero
off-diagonal covariance (`5 / 6` and `5 / 3`), covariance-kernel validity, Kronecker grid
factorization, positive semidefiniteness, and canonical centered Gaussian process realization. -/
theorem exists_spatiotemporal_iwp_kernel_witness :
    let K_S : ℝ → ℝ → ℝ := fun x y ↦ x * y
    let t : Fin 2 → ℝ≥0 := ![1, 2]
    let x : Fin 2 → ℝ := ![1, 2]
    IsCovarianceKernel (iwpKernel 1) ∧
      IsCovarianceKernel (iwpDerivativeKernel 1) ∧
      IsCovarianceKernel (spatiotemporalKernel (iwpKernel 1) K_S) ∧
      iwpKernel 1 1 2 = 5 / 6 ∧
      spatiotemporalKernel (iwpKernel 1) K_S (1, 1) (2, 2) = 5 / 3 ∧
      spatiotemporalDiffusion (iwpKernel 1) K_S t x =
        spatialGramMatrix (iwpKernel 1) t ⊗ₖ spatialGramMatrix K_S x ∧
      (spatiotemporalDiffusion (iwpKernel 1) K_S t x).PosSemidef ∧
      ∃ (P : Measure (((ℝ≥0 × Fin 2) × ℝ) → ℝ)) (_ : IsProbabilityMeasure P),
        IsGaussianProcess (fun p (ω : ((ℝ≥0 × Fin 2) × ℝ) → ℝ) ↦ ω p) P ∧
          cov[fun ω ↦ ω ((1, 0), 1), fun ω ↦ ω ((2, 0), 2); P] = 5 / 3 := by
  intro K_S t x
  have hS : IsCovarianceKernel K_S := by
    have heq : K_S = fun a b : ℝ ↦ ⟪a, b⟫ := by
      ext a b
      simp [K_S, mul_comm]
    rw [heq]
    exact isCovarianceKernel_inner (fun y : ℝ ↦ y)
  have h12 : iwpKernel 1 1 2 = 5 / 6 := by
    rw [iwpKernel_one_eq]
    norm_num
  have hst12 : spatiotemporalKernel (iwpKernel 1) K_S (1, 1) (2, 2) = 5 / 3 := by
    simp only [spatiotemporalKernel_apply, K_S, h12]
    norm_num
  obtain ⟨_, _, _, hcov0⟩ := spatiotemporal_iwp_gaussianProcessLaw_spec 1 hS
  refine ⟨isCovarianceKernel_iwpKernel 1, isCovarianceKernel_iwpDerivativeKernel 1,
    isCovarianceKernel_spatiotemporalKernel (isCovarianceKernel_iwpKernel 1) hS,
    h12, hst12,
    spatiotemporalKernel_grid_eq_kronecker (iwpKernel 1) K_S t x,
    spatiotemporalDiffusion_posSemidef (isCovarianceKernel_iwpKernel 1) hS t x,
    gaussianProcessLaw 0 (spatiotemporalKernel (iwpDerivativeKernel 1) K_S)
      (isCovarianceKernel_spatiotemporalKernel (isCovarianceKernel_iwpDerivativeKernel 1) hS),
    inferInstance, isGaussianProcess_eval_gaussianProcessLaw _ _ _, ?_⟩
  rw [hcov0 1 1 2 2, h12]
  simp [K_S]
  norm_num

end Witness

end ProbabilityTheory
