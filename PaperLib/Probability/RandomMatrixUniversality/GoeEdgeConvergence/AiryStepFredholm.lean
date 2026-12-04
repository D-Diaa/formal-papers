/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeConvergence.DyadicLagrange
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeConvergence.HermiteVolterraEdge

import all PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit

/-!
# Soft-Edge GOE Step-Weight Fredholm Determinants and Airy Limits

This module transfers the finite-`N` (`N = 2 * (m + 1)`) GOE step-weight scalar Fredholm
determinant identity of `GoeEigenvaluePfaffian.StepFredholmDet` to soft-edge Airy coordinates
`λ_i ↦ N^{2/3} (λ_i - 2)`, proves parameter-independent row-exponential bounds and small-weight
tightness estimates, and establishes convergence of GOE step-weight generating functions to their
Airy Fredholm determinant limits together with shrinking-interval continuity.

## Main declarations

* `ProbabilityTheory.goeEdgeEig`, `ProbabilityTheory.continuous_goeEdgeEig`,
  `ProbabilityTheory.measurable_goeEdgeEig`, `ProbabilityTheory.gueEdgeScale_goeEdgeEig`:
  soft-edge rescaled GOE eigenvalues and affine bridge to Hermite coordinates.
* `ProbabilityTheory.goeAirySubKernelDiff`, `ProbabilityTheory.goeAirySubVolterraDiff`,
  `ProbabilityTheory.goeAiryStepQKernel`, `ProbabilityTheory.goeAiryStepLeftVec`,
  `ProbabilityTheory.goeAiryStepRightVec`, `ProbabilityTheory.goeAiryStepLastMoment`,
  `ProbabilityTheory.goeAiryStepPKernel`: edge-rescaled finite-`N` GOE step kernels and vectors.
* `ProbabilityTheory.airyStepSubKernelDiff`, `ProbabilityTheory.airyStepVolterraDiff`,
  `ProbabilityTheory.airyStepQKernel`, `ProbabilityTheory.airyStepLeftVec`,
  `ProbabilityTheory.airyStepRightVec`, `ProbabilityTheory.airyStepLastMoment`,
  `ProbabilityTheory.airyStepPKernel`, `ProbabilityTheory.goeAiryStepLimit`: limiting Airy step
  kernels and scalar step-weight limit.
* `ProbabilityTheory.goeStepFunc_edgeScale`, `ProbabilityTheory.goeStepQKernel_edgeScale`,
  `ProbabilityTheory.goeStepLastMoment_edgeScale`, `ProbabilityTheory.goeStepPKernel_edgeScale`,
  `ProbabilityTheory.integral_goe_edge_stepWeight_sq_eq_fredholmDet`,
  `ProbabilityTheory.integral_goe_edge_stepWeight_mem_Icc`: exact affine rescaling and finite-`N`
  soft-edge expectation-square Fredholm determinant identity.
* `ProbabilityTheory.exists_row_exp_bound_goeAiryStep`,
  `ProbabilityTheory.exists_one_sub_integral_goe_edge_stepWeight_le`,
  `ProbabilityTheory.exists_row_exp_bound_airyStep`: uniform parameter-independent row-exponential
  bounds and small-weight tightness inequality.
* `ProbabilityTheory.tendsto_goeAiryStepQKernel`,
  `ProbabilityTheory.tendsto_goeAiryStepLastMoment`,
  `ProbabilityTheory.tendsto_goeAiryStepPKernel`,
  `ProbabilityTheory.tendsto_integral_goe_edge_stepWeight`,
  `ProbabilityTheory.tendsto_goeAiryStepLimit_singleton_shrink`: soft-edge convergence of GOE
  step-weight expectations to `goeAiryStepLimit` and shrinking-interval continuity.

## Source correspondence

Under standard Lean axioms, soft-edge transfer, uniform Fredholm determinant domination, and Airy
step-weight
convergence for the Gaussian Orthogonal Ensemble.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set TauCeti.Probability Topology

namespace ProbabilityTheory

/-! ### Soft-edge GOE eigenvalues and affine coordinate bridge -/

/-- Soft-edge rescaled `i`-th eigenvalue `N^{2/3} (λ_i - 2)` of the `N × N` GOE matrix. -/
def goeEdgeEig (N : ℕ) (g : Fin N × Fin N → ℝ) (i : Fin N) : ℝ :=
  (N : ℝ) ^ ((2 : ℝ) / 3) *
    ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
      (finCongr (Fintype.card_fin N).symm i) - 2)

/-- Definitional expansion of `ProbabilityTheory.goeEdgeEig`. -/
theorem goeEdgeEig_def (N : ℕ) (g : Fin N × Fin N → ℝ) (i : Fin N) :
    goeEdgeEig N g i = (N : ℝ) ^ ((2 : ℝ) / 3) *
      ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
        (finCongr (Fintype.card_fin N).symm i) - 2) := by rfl

/-- Continuity of the `i`-th soft-edge rescaled GOE eigenvalue. -/
theorem continuous_goeEdgeEig (N : ℕ) (i : Fin N) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ goeEdgeEig N g i) := by
  have hcont_ge : Continuous (gaussianEnsemble 1 N) := by
    rw [show gaussianEnsemble 1 N = fun g ↦ ((Real.sqrt N)⁻¹ : ℝ) • unscaledGoeMatrix N g from
      funext (gaussianEnsemble_one_eq_smul_unscaled N)]
    exact (continuous_const (y := ((Real.sqrt N)⁻¹ : ℝ))).smul (continuous_unscaledGoeMatrix N)
  simp_rw [goeEdgeEig_def]
  exact continuous_const.mul (((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
    (Continuous.subtype_mk (f := gaussianEnsemble 1 N) hcont_ge
      (isHermitian_gaussianEnsemble 1 N)))).sub continuous_const)

/-- Measurability of the `i`-th soft-edge rescaled GOE eigenvalue. -/
theorem measurable_goeEdgeEig (N : ℕ) (i : Fin N) :
    Measurable (fun g : Fin N × Fin N → ℝ ↦ goeEdgeEig N g i) :=
  (continuous_goeEdgeEig N i).measurable

private lemma gueEdgeScale_eq (N : ℕ) (u : ℝ) :
    gueEdgeScale N u =
      Real.sqrt (2 * (N : ℝ)) + u / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) := rfl

private lemma rescaledHermiteFunc_eq (N n : ℕ) (u : ℝ) :
    rescaledHermiteFunc N n u =
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
        TauCeti.hermiteFunction n (gueEdgeScale N u) := rfl

private lemma continuous_rescaledHermiteFunc (N n : ℕ) :
    Continuous (rescaledHermiteFunc N n) := by
  have hg : Continuous (gueEdgeScale N) := by rw [funext (gueEdgeScale_eq N)]; fun_prop
  rw [funext (rescaledHermiteFunc_eq N n)]
  exact continuous_const.mul ((TauCeti.continuous_hermiteFunction n).comp hg)

private lemma strictMono_gueEdgeScale {N : ℕ} (hN : 1 ≤ N) : StrictMono (gueEdgeScale N) := by
  intro u v huv
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [gueEdgeScale_eq, gueEdgeScale_eq]
  linarith [div_lt_div_of_pos_right huv (by positivity : 0 < Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))]

/-- Applying `gueEdgeScale N` to `goeEdgeEig N g i` recovers `√(N / 2) * μ_i` for `1 ≤ N`. -/
theorem gueEdgeScale_goeEdgeEig {N : ℕ} (hN : 1 ≤ N) (g : Fin N × Fin N → ℝ) (i : Fin N) :
    gueEdgeScale N (goeEdgeEig N g i) =
      Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := by positivity
  set lam := (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
    (finCongr (Fintype.card_fin N).symm i)
  have hrpow : (N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (N : ℝ) = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]; norm_num
  have h1 : Real.sqrt 2 * Real.sqrt ((N : ℝ) / 2) = Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_mul two_pos.le, mul_div_cancel₀ _ two_ne_zero]
  have h2 : Real.sqrt 2 * Real.sqrt (2 * (N : ℝ)) = 2 * Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_mul two_pos.le, ← mul_assoc,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * 2),
      show Real.sqrt (2 * 2) = 2 by rw [← sq, Real.sqrt_sq two_pos.le]]
  have haff : (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) *
      (Real.sqrt ((N : ℝ) / 2) * lam - Real.sqrt (2 * (N : ℝ))) =
      (N : ℝ) ^ ((2 : ℝ) / 3) * (lam - 2) := by
    calc _ = (N : ℝ) ^ ((1 : ℝ) / 6) * (Real.sqrt 2 * Real.sqrt ((N : ℝ) / 2)) * lam -
          (N : ℝ) ^ ((1 : ℝ) / 6) * (Real.sqrt 2 * Real.sqrt (2 * (N : ℝ))) := by ring
      _ = _ := by rw [h1, h2]; linear_combination lam * hrpow - 2 * hrpow
  rw [gueEdgeScale_eq, goeEdgeEig_def, ← haff, mul_div_cancel_left₀ _ hden]; ring

/-! ### Edge-rescaled GOE step kernels and Airy limits -/

/-- Step-endpoint difference of `rescaledHermiteSubKernel N x ·` across `goeStepSet u v`. -/
def goeAirySubKernelDiff (N : ℕ) (x u : ℝ) (v : Option ℝ) : ℝ :=
  match v with
  | some v₀ =>
      if u ≤ v₀ then rescaledHermiteSubKernel N x v₀ - rescaledHermiteSubKernel N x u else 0
  | none => -rescaledHermiteSubKernel N x u

/-- Definitional expansion of `ProbabilityTheory.goeAirySubKernelDiff`. -/
theorem goeAirySubKernelDiff_def (N : ℕ) (x u : ℝ) (v : Option ℝ) :
    goeAirySubKernelDiff N x u v = match v with
      | some v₀ =>
          if u ≤ v₀ then rescaledHermiteSubKernel N x v₀ - rescaledHermiteSubKernel N x u else 0
      | none => -rescaledHermiteSubKernel N x u := by rfl

@[simp, grind =] theorem goeAirySubKernelDiff_some (N : ℕ) (x u v₀ : ℝ) :
    goeAirySubKernelDiff N x u (some v₀) =
      if u ≤ v₀ then rescaledHermiteSubKernel N x v₀ - rescaledHermiteSubKernel N x u else 0 := by
  rfl

@[simp, grind =] theorem goeAirySubKernelDiff_none (N : ℕ) (x u : ℝ) :
    goeAirySubKernelDiff N x u none = -rescaledHermiteSubKernel N x u := by rfl

/-- Step-endpoint difference of `rescaledHermiteVolterra N (N - 2)` across `goeStepSet u v`. -/
def goeAirySubVolterraDiff (N : ℕ) (u : ℝ) (v : Option ℝ) : ℝ :=
  match v with
  | some v₀ =>
      if u ≤ v₀ then rescaledHermiteVolterra N (N - 2) u - rescaledHermiteVolterra N (N - 2) v₀
      else 0
  | none => rescaledHermiteVolterra N (N - 2) u +
      (1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (N - 2))

/-- Definitional expansion of `ProbabilityTheory.goeAirySubVolterraDiff`. -/
theorem goeAirySubVolterraDiff_def (N : ℕ) (u : ℝ) (v : Option ℝ) :
    goeAirySubVolterraDiff N u v = match v with
      | some v₀ =>
          if u ≤ v₀ then rescaledHermiteVolterra N (N - 2) u - rescaledHermiteVolterra N (N - 2) v₀
          else 0
      | none => rescaledHermiteVolterra N (N - 2) u +
          (1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
            hermitePsiTotal (N - 2)) := by rfl

@[simp, grind =] theorem goeAirySubVolterraDiff_some (N : ℕ) (u v₀ : ℝ) :
    goeAirySubVolterraDiff N u (some v₀) =
      if u ≤ v₀ then rescaledHermiteVolterra N (N - 2) u - rescaledHermiteVolterra N (N - 2) v₀
      else 0 := by rfl

@[simp, grind =] theorem goeAirySubVolterraDiff_none (N : ℕ) (u : ℝ) :
    goeAirySubVolterraDiff N u none = rescaledHermiteVolterra N (N - 2) u +
      (1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
        hermitePsiTotal (N - 2)) := by rfl

/-- Edge-rescaled primary finite-`N` GOE step-weight Fredholm kernel. -/
def goeAiryStepQKernel (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (x y : ℝ) : ℝ :=
  goeStepFunc γ u v y * (rescaledHermiteSubKernel N x y -
      (1 / 2 : ℝ) * Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ)) *
        rescaledHermiteFunc N (N - 1) x * rescaledHermiteVolterra N (N - 2) y) +
    (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
      if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
        γ r * ((rescaledHermiteSubKernel N x (goeClipEnd y (v r)) -
            rescaledHermiteSubKernel N x (u r)) +
          (1 / 2 : ℝ) * Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ)) *
            rescaledHermiteFunc N (N - 1) x *
            (rescaledHermiteVolterra N (N - 2) (u r) -
              rescaledHermiteVolterra N (N - 2) (goeClipEnd y (v r))))
      else 0

/-- Definitional expansion of `ProbabilityTheory.goeAiryStepQKernel`. -/
theorem goeAiryStepQKernel_def (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (x y : ℝ) :
    goeAiryStepQKernel N γ u v x y = goeStepFunc γ u v y * (rescaledHermiteSubKernel N x y -
        (1 / 2 : ℝ) * Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ)) *
          rescaledHermiteFunc N (N - 1) x * rescaledHermiteVolterra N (N - 2) y) +
      (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
        if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
          γ r * ((rescaledHermiteSubKernel N x (goeClipEnd y (v r)) -
              rescaledHermiteSubKernel N x (u r)) +
            (1 / 2 : ℝ) * Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ)) *
              rescaledHermiteFunc N (N - 1) x *
              (rescaledHermiteVolterra N (N - 2) (u r) -
                rescaledHermiteVolterra N (N - 2) (goeClipEnd y (v r))))
        else 0 := by rfl

/-- Edge-rescaled left rank-one factor in the finite-`N` GOE step-weight Fredholm kernel. -/
def goeAiryStepLeftVec (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (x : ℝ) : ℝ :=
  ∑ r : Fin p, γ r * ((-goeAirySubKernelDiff N x (u r) (v r)) -
    (1 / 2 : ℝ) * Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ)) *
      rescaledHermiteFunc N (N - 1) x * goeAirySubVolterraDiff N (u r) (v r))

/-- Definitional expansion of `ProbabilityTheory.goeAiryStepLeftVec`. -/
theorem goeAiryStepLeftVec_def (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (x : ℝ) :
    goeAiryStepLeftVec N γ u v x = ∑ r : Fin p, γ r * ((-goeAirySubKernelDiff N x (u r) (v r)) -
      (1 / 2 : ℝ) * Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ)) *
        rescaledHermiteFunc N (N - 1) x * goeAirySubVolterraDiff N (u r) (v r)) := by rfl

/-- Edge-rescaled right rank-one factor in the finite-`N` GOE step-weight Fredholm kernel. -/
def goeAiryStepRightVec (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (y : ℝ) : ℝ :=
  goeStepFunc γ u v y * rescaledHermiteVolterra N (N - 1) y -
    (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
      if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
        γ r * (rescaledHermiteVolterra N (N - 1) (u r) -
          rescaledHermiteVolterra N (N - 1) (goeClipEnd y (v r)))
      else 0

/-- Definitional expansion of `ProbabilityTheory.goeAiryStepRightVec`. -/
theorem goeAiryStepRightVec_def (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (y : ℝ) :
    goeAiryStepRightVec N γ u v y = goeStepFunc γ u v y * rescaledHermiteVolterra N (N - 1) y -
      (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
        if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
          γ r * (rescaledHermiteVolterra N (N - 1) (u r) -
            rescaledHermiteVolterra N (N - 1) (goeClipEnd y (v r)))
        else 0 := by rfl

/-- Edge-rescaled terminal Hermite step moment. -/
def goeAiryStepLastMoment (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) : ℝ :=
  ∑ r : Fin p, γ r * match v r with
    | some v₀ =>
        if u r ≤ v₀ then rescaledHermiteVolterra N (N - 1) (u r) -
          rescaledHermiteVolterra N (N - 1) v₀ else 0
    | none => rescaledHermiteVolterra N (N - 1) (u r)

/-- Definitional expansion of `ProbabilityTheory.goeAiryStepLastMoment`. -/
theorem goeAiryStepLastMoment_def (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) :
    goeAiryStepLastMoment N γ u v = ∑ r : Fin p, γ r * match v r with
      | some v₀ =>
          if u r ≤ v₀ then rescaledHermiteVolterra N (N - 1) (u r) -
            rescaledHermiteVolterra N (N - 1) v₀ else 0
      | none => rescaledHermiteVolterra N (N - 1) (u r) := by rfl

/-- Edge-rescaled rank-one-shifted finite-`N` GOE step-weight Fredholm kernel. -/
def goeAiryStepPKernel (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (x y : ℝ) : ℝ :=
  goeAiryStepQKernel N γ u v x y +
    hermiteGOECoeffEdge N * goeAiryStepLeftVec N γ u v x * goeAiryStepRightVec N γ u v y

/-- Definitional expansion of `ProbabilityTheory.goeAiryStepPKernel`. -/
theorem goeAiryStepPKernel_def (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (x y : ℝ) :
    goeAiryStepPKernel N γ u v x y = goeAiryStepQKernel N γ u v x y +
      hermiteGOECoeffEdge N * goeAiryStepLeftVec N γ u v x * goeAiryStepRightVec N γ u v y := by
  rfl

/-- Step-endpoint difference of `airyEdgeKernel x ·` across `goeStepSet u v`. -/
def airyStepSubKernelDiff (x u : ℝ) (v : Option ℝ) : ℝ :=
  match v with
  | some v₀ => if u ≤ v₀ then airyEdgeKernel x v₀ - airyEdgeKernel x u else 0
  | none => -airyEdgeKernel x u

/-- Definitional expansion of `ProbabilityTheory.airyStepSubKernelDiff`. -/
theorem airyStepSubKernelDiff_def (x u : ℝ) (v : Option ℝ) :
    airyStepSubKernelDiff x u v = match v with
      | some v₀ => if u ≤ v₀ then airyEdgeKernel x v₀ - airyEdgeKernel x u else 0
      | none => -airyEdgeKernel x u := by rfl

@[simp, grind =] theorem airyStepSubKernelDiff_some (x u v₀ : ℝ) :
    airyStepSubKernelDiff x u (some v₀) =
      if u ≤ v₀ then airyEdgeKernel x v₀ - airyEdgeKernel x u else 0 := by rfl

@[simp, grind =] theorem airyStepSubKernelDiff_none (x u : ℝ) :
    airyStepSubKernelDiff x u none = -airyEdgeKernel x u := by rfl

/-- Step-endpoint difference of `airyTailIntegral` across `goeStepSet u v`. -/
def airyStepVolterraDiff (u : ℝ) (v : Option ℝ) : ℝ :=
  match v with
  | some v₀ => if u ≤ v₀ then airyTailIntegral u - airyTailIntegral v₀ else 0
  | none => airyTailIntegral u

/-- Definitional expansion of `ProbabilityTheory.airyStepVolterraDiff`. -/
theorem airyStepVolterraDiff_def (u : ℝ) (v : Option ℝ) :
    airyStepVolterraDiff u v = match v with
      | some v₀ => if u ≤ v₀ then airyTailIntegral u - airyTailIntegral v₀ else 0
      | none => airyTailIntegral u := by rfl

@[simp, grind =] theorem airyStepVolterraDiff_some (u v₀ : ℝ) :
    airyStepVolterraDiff u (some v₀) =
      if u ≤ v₀ then airyTailIntegral u - airyTailIntegral v₀ else 0 := by rfl

@[simp, grind =] theorem airyStepVolterraDiff_none (u : ℝ) :
    airyStepVolterraDiff u none = airyTailIntegral u := by rfl

/-- Limiting Airy primary step-weight Fredholm kernel. -/
def airyStepQKernel {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (x y : ℝ) : ℝ :=
  goeStepFunc γ u v y *
      (airyEdgeKernel x y - (1 / 2 : ℝ) * airyEdgeFunc x * (airyTailIntegral y - 1)) +
    (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
      if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
        γ r * ((airyEdgeKernel x (goeClipEnd y (v r)) - airyEdgeKernel x (u r)) +
          (1 / 2 : ℝ) * airyEdgeFunc x *
            (airyTailIntegral (u r) - airyTailIntegral (goeClipEnd y (v r))))
      else 0

/-- Definitional expansion of `ProbabilityTheory.airyStepQKernel`. -/
theorem airyStepQKernel_def {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (x y : ℝ) :
    airyStepQKernel γ u v x y = goeStepFunc γ u v y *
        (airyEdgeKernel x y - (1 / 2 : ℝ) * airyEdgeFunc x * (airyTailIntegral y - 1)) +
      (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
        if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
          γ r * ((airyEdgeKernel x (goeClipEnd y (v r)) - airyEdgeKernel x (u r)) +
            (1 / 2 : ℝ) * airyEdgeFunc x *
              (airyTailIntegral (u r) - airyTailIntegral (goeClipEnd y (v r))))
        else 0 := by rfl

/-- Limiting Airy left rank-one factor in the shifted step-weight Fredholm kernel. -/
def airyStepLeftVec {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) (x : ℝ) : ℝ :=
  ∑ r : Fin p, γ r * ((-airyStepSubKernelDiff x (u r) (v r)) -
    (1 / 2 : ℝ) * airyEdgeFunc x * airyStepVolterraDiff (u r) (v r))

/-- Definitional expansion of `ProbabilityTheory.airyStepLeftVec`. -/
theorem airyStepLeftVec_def {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (x : ℝ) :
    airyStepLeftVec γ u v x = ∑ r : Fin p, γ r * ((-airyStepSubKernelDiff x (u r) (v r)) -
      (1 / 2 : ℝ) * airyEdgeFunc x * airyStepVolterraDiff (u r) (v r)) := by rfl

/-- Limiting Airy right rank-one factor in the shifted step-weight Fredholm kernel. -/
def airyStepRightVec {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) (y : ℝ) : ℝ :=
  goeStepFunc γ u v y * airyTailIntegral y -
    (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
      if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
        γ r * (airyTailIntegral (u r) - airyTailIntegral (goeClipEnd y (v r)))
      else 0

/-- Definitional expansion of `ProbabilityTheory.airyStepRightVec`. -/
theorem airyStepRightVec_def {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (y : ℝ) :
    airyStepRightVec γ u v y = goeStepFunc γ u v y * airyTailIntegral y -
      (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
        if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
          γ r * (airyTailIntegral (u r) - airyTailIntegral (goeClipEnd y (v r)))
        else 0 := by rfl

/-- Limiting Airy terminal step moment. -/
def airyStepLastMoment {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) : ℝ :=
  ∑ r : Fin p, γ r * match v r with
    | some v₀ => if u r ≤ v₀ then airyTailIntegral (u r) - airyTailIntegral v₀ else 0
    | none => airyTailIntegral (u r)

/-- Definitional expansion of `ProbabilityTheory.airyStepLastMoment`. -/
theorem airyStepLastMoment_def {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) :
    airyStepLastMoment γ u v = ∑ r : Fin p, γ r * match v r with
      | some v₀ => if u r ≤ v₀ then airyTailIntegral (u r) - airyTailIntegral v₀ else 0
      | none => airyTailIntegral (u r) := by rfl

/-- Limiting Airy rank-one-shifted step-weight Fredholm kernel. -/
def airyStepPKernel {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (x y : ℝ) : ℝ :=
  airyStepQKernel γ u v x y +
    (1 / 2 : ℝ) * airyStepLeftVec γ u v x * airyStepRightVec γ u v y

/-- Definitional expansion of `ProbabilityTheory.airyStepPKernel`. -/
theorem airyStepPKernel_def {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (x y : ℝ) :
    airyStepPKernel γ u v x y = airyStepQKernel γ u v x y +
      (1 / 2 : ℝ) * airyStepLeftVec γ u v x * airyStepRightVec γ u v y := by rfl

/-- Limiting GOE Airy step-weight generating function on `(a, ∞)`. -/
def goeAiryStepLimit {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (a : ℝ) : ℝ :=
  Real.sqrt (max 0
    ((-(1 / 2 : ℝ) * airyStepLastMoment γ u v) * bbpFredDet (airyStepQKernel γ u v) a +
      bbpFredDet (airyStepPKernel γ u v) a))

/-- Definitional expansion of `ProbabilityTheory.goeAiryStepLimit`. -/
theorem goeAiryStepLimit_def {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (a : ℝ) :
    goeAiryStepLimit γ u v a = Real.sqrt (max 0
      ((-(1 / 2 : ℝ) * airyStepLastMoment γ u v) * bbpFredDet (airyStepQKernel γ u v) a +
        bbpFredDet (airyStepPKernel γ u v) a)) := by rfl

/-! ### Exact affine rescaling and finite-`N` soft-edge Fredholm determinant identity -/

private lemma gueEdgeScale_mem_goeStepSet_iff {N : ℕ} (hN : 1 ≤ N) (u : ℝ) (v : Option ℝ)
    (y : ℝ) :
    gueEdgeScale N y ∈ goeStepSet (gueEdgeScale N u) (v.map (gueEdgeScale N)) ↔
      y ∈ goeStepSet u v := by
  have hm := strictMono_gueEdgeScale hN
  cases v <;> simp [hm.lt_iff_lt, hm.le_iff_le]

private lemma goeClipEnd_edgeScale {N : ℕ} (hN : 1 ≤ N) (y : ℝ) (v : Option ℝ) :
    goeClipEnd (gueEdgeScale N y) (v.map (gueEdgeScale N)) =
      gueEdgeScale N (goeClipEnd y v) := by
  cases v <;> simp [(strictMono_gueEdgeScale hN).monotone.map_min]

private lemma option_all_le_edgeScale {N : ℕ} (hN : 1 ≤ N) (u : ℝ) (v : Option ℝ) :
    (v.map (gueEdgeScale N)).all (fun v₀ ↦ decide (gueEdgeScale N u ≤ v₀)) =
      v.all (fun v₀ ↦ decide (u ≤ v₀)) := by
  cases v <;> simp [(strictMono_gueEdgeScale hN).le_iff_le]

/-- Exact invariance of `goeStepFunc` under the soft-edge affine rescaling `gueEdgeScale N`. -/
theorem goeStepFunc_edgeScale {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (γ : Fin p → ℝ)
    (u : Fin p → ℝ) (v : Fin p → Option ℝ) (y : ℝ) :
    goeStepFunc γ (fun r ↦ gueEdgeScale N (u r)) (fun r ↦ (v r).map (gueEdgeScale N))
        (gueEdgeScale N y) =
      goeStepFunc γ u v y := by
  rw [goeStepFunc_def, goeStepFunc_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hy : y ∈ goeStepSet (u r) (v r)
  · simp [Set.indicator_of_mem ((gueEdgeScale_mem_goeStepSet_iff hN (u r) (v r) y).mpr hy),
      Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem (mt (gueEdgeScale_mem_goeStepSet_iff hN (u r) (v r) y).mp hy),
      Set.indicator_of_notMem hy]

private lemma inv_alpha_mul_sqrt_psi_eq {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
        (Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) *
          TauCeti.hermiteFunction (N - 1) (gueEdgeScale N x)) =
      (1 / 2 : ℝ) * Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ)) *
        rescaledHermiteFunc N (N - 1) x *
        ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [rescaledHermiteFunc_eq, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
  have hpow2 : (2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add two_pos]; norm_num
  have hpowN : (N : ℝ) ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (N : ℝ) =
      ((N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos,
      ← Real.rpow_neg hN_pos.le]; norm_num
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  calc (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
        (Real.sqrt ((N - 1 : ℕ) : ℝ) / Real.sqrt 2 *
          TauCeti.hermiteFunction (N - 1) (gueEdgeScale N x))
      = (1 / (Real.sqrt 2 * Real.sqrt 2)) * Real.sqrt ((N - 1 : ℕ) : ℝ) *
          ((N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
          TauCeti.hermiteFunction (N - 1) (gueEdgeScale N x) := by rw [mul_inv]; ring
    _ = (1 / 2 : ℝ) * Real.sqrt ((N - 1 : ℕ) : ℝ) *
          ((N : ℝ) ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (N : ℝ)) *
          ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4)) *
          TauCeti.hermiteFunction (N - 1) (gueEdgeScale N x) := by
        rw [hs2, hpowN, hpow2, mul_one]
    _ = _ := by ring

private lemma inv_alpha_mul_sqrt_psi_volterra {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
        (Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) *
          TauCeti.hermiteFunction (N - 1) (gueEdgeScale N x) *
          hermitePsiVolterra (N - 2) (gueEdgeScale N y)) =
      (1 / 2 : ℝ) * Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ)) *
        rescaledHermiteFunc N (N - 1) x * rescaledHermiteVolterra N (N - 2) y := by
  rw [← mul_assoc, inv_alpha_mul_sqrt_psi_eq hN x, rescaledHermiteVolterra_def]; ring

/-- Exact affine rescaling of `goeStepQKernel` into `goeAiryStepQKernel` for `1 ≤ N`. -/
theorem goeStepQKernel_edgeScale {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (γ : Fin p → ℝ)
    (u : Fin p → ℝ) (v : Fin p → Option ℝ) (x y : ℝ) :
    (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
        goeStepQKernel N γ (fun r ↦ gueEdgeScale N (u r)) (fun r ↦ (v r).map (gueEdgeScale N))
          (gueEdgeScale N x) (gueEdgeScale N y) =
      goeAiryStepQKernel N γ u v x y := by
  have hm := strictMono_gueEdgeScale hN
  rw [goeStepQKernel_def, goeAiryStepQKernel_def, goeStepFunc_edgeScale hN, mul_add]
  congr 1
  · rw [mul_left_comm, mul_sub, ← rescaledHermiteSubKernel_def, inv_alpha_mul_sqrt_psi_volterra hN]
  · rw [mul_left_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [hm.lt_iff_lt, option_all_le_edgeScale hN]
    split_ifs
    · rw [goeClipEnd_edgeScale hN, mul_left_comm, mul_add, mul_sub,
        ← rescaledHermiteSubKernel_def, ← rescaledHermiteSubKernel_def, mul_sub, mul_sub,
        inv_alpha_mul_sqrt_psi_volterra hN, inv_alpha_mul_sqrt_psi_volterra hN]; ring
    · simp

/-- Exact affine rescaling of `hermiteGOECoeff * goeStepLastMoment` for `1 ≤ N`. -/
theorem goeStepLastMoment_edgeScale {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (γ : Fin p → ℝ)
    (u : Fin p → ℝ) (v : Fin p → Option ℝ) :
    hermiteGOECoeff N * goeStepLastMoment N γ (fun r ↦ gueEdgeScale N (u r))
        (fun r ↦ (v r).map (gueEdgeScale N)) =
      hermiteGOECoeffEdge N * goeAiryStepLastMoment N γ u v := by
  have hm := strictMono_gueEdgeScale hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc_ne : (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
  have hmom : ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) *
      goeStepLastMoment N γ (fun r ↦ gueEdgeScale N (u r))
        (fun r ↦ (v r).map (gueEdgeScale N)) = goeAiryStepLastMoment N γ u v := by
    rw [goeStepLastMoment_def, goeAiryStepLastMoment_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_left_comm]; congr 1
    cases hvr : v r with
    | some v₀ =>
        simp only [Option.map_some, hm.le_iff_le]
        split_ifs
        · rw [mul_sub, ← rescaledHermiteVolterra_def, ← rescaledHermiteVolterra_def]
        · ring
    | none => simp only [Option.map_none]; exact (rescaledHermiteVolterra_def N (N - 1) (u r)).symm
  rw [hermiteGOECoeffEdge_def, ← hmom, mul_assoc, inv_mul_cancel_left₀ hc_ne]

/-- Exact affine rescaling of `goeStepPKernel` into `goeAiryStepPKernel` for `1 ≤ N`. -/
theorem goeStepPKernel_edgeScale {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (γ : Fin p → ℝ)
    (u : Fin p → ℝ) (v : Fin p → Option ℝ) (x y : ℝ) :
    (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
        goeStepPKernel N γ (fun r ↦ gueEdgeScale N (u r)) (fun r ↦ (v r).map (gueEdgeScale N))
          (gueEdgeScale N x) (gueEdgeScale N y) =
      goeAiryStepPKernel N γ u v x y := by
  have hm := strictMono_gueEdgeScale hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc_ne : (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
  have hleft : (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
      goeStepLeftVec N γ (fun r ↦ gueEdgeScale N (u r))
        (fun r ↦ (v r).map (gueEdgeScale N)) (gueEdgeScale N x) =
      goeAiryStepLeftVec N γ u v x := by
    rw [goeStepLeftVec_def, goeAiryStepLeftVec_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_left_comm, mul_sub]
    have hkd : (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
        (-goeStepSubKernelDiff N (gueEdgeScale N x) (gueEdgeScale N (u r))
          ((v r).map (gueEdgeScale N))) = -goeAirySubKernelDiff N x (u r) (v r) := by
      cases hvr : v r with
      | some v₀ =>
          simp only [Option.map_some, goeStepSubKernelDiff_some, goeAirySubKernelDiff_some,
            hm.le_iff_le]
          split_ifs
          · rw [mul_neg, mul_sub, ← rescaledHermiteSubKernel_def, ← rescaledHermiteSubKernel_def]
          · simp
      | none =>
          simp only [Option.map_none, goeStepSubKernelDiff_none, goeAirySubKernelDiff_none,
            neg_neg, ← rescaledHermiteSubKernel_def]
    have hvd : ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) *
        goeStepVolterraDiff (N - 2) (gueEdgeScale N (u r)) ((v r).map (gueEdgeScale N)) =
        goeAirySubVolterraDiff N (u r) (v r) := by
      cases hvr : v r with
      | some v₀ =>
          simp only [Option.map_some, goeStepVolterraDiff_some, goeAirySubVolterraDiff_some,
            hm.le_iff_le]
          split_ifs
          · rw [mul_sub, ← rescaledHermiteVolterra_def, ← rescaledHermiteVolterra_def]
          · ring
      | none =>
          simp only [Option.map_none, goeStepVolterraDiff_none, goeAirySubVolterraDiff_none]
          rw [mul_add, ← rescaledHermiteVolterra_def]; ring
    rw [hkd, ← mul_assoc, inv_alpha_mul_sqrt_psi_eq hN x, mul_assoc, hvd]
  have hright : ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) *
      goeStepRightVec N γ (fun r ↦ gueEdgeScale N (u r))
        (fun r ↦ (v r).map (gueEdgeScale N)) (gueEdgeScale N y) =
      goeAiryStepRightVec N γ u v y := by
    rw [goeStepRightVec_def, goeAiryStepRightVec_def, goeStepFunc_edgeScale hN, mul_sub]
    congr 1
    · rw [mul_left_comm, ← rescaledHermiteVolterra_def]
    · rw [mul_left_comm, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [hm.lt_iff_lt, option_all_le_edgeScale hN]
      split_ifs
      · rw [goeClipEnd_edgeScale hN, mul_left_comm, mul_sub,
          ← rescaledHermiteVolterra_def, ← rescaledHermiteVolterra_def]
      · ring
  rw [goeStepPKernel_def, goeAiryStepPKernel_def, mul_add, goeStepQKernel_edgeScale hN]
  congr 1
  rw [hermiteGOECoeffEdge_def, ← hleft, ← hright]
  have hid : hermiteGOECoeff N * (((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4))⁻¹ *
      ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4))) = hermiteGOECoeff N := by
    rw [inv_mul_cancel₀ hc_ne, mul_one]
  linear_combination (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
    goeStepLeftVec N γ (fun r ↦ gueEdgeScale N (u r)) (fun r ↦ (v r).map (gueEdgeScale N))
      (gueEdgeScale N x) *
    goeStepRightVec N γ (fun r ↦ gueEdgeScale N (u r)) (fun r ↦ (v r).map (gueEdgeScale N))
      (gueEdgeScale N y) * hid.symm

/-- **Exact finite-`N` soft-edge GOE step-weight expectation-square Fredholm determinant identity**:
for even `N = 2 * (m + 1)` and any finite step function supported in `(a, ∞)`, the squared GOE
expectation of `∏ i, (1 - goeStepFunc γ u v (goeEdgeEig N g i))` equals the explicit rank-one
combination of `bbpFredDet (goeAiryStepQKernel N γ u v) a` and
`bbpFredDet (goeAiryStepPKernel N γ u v) a`. -/
theorem integral_goe_edge_stepWeight_sq_eq_fredholmDet (m : ℕ) (a : ℝ) {p : ℕ}
    (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) (hu : ∀ r : Fin p, a ≤ u r) :
    let N := 2 * (m + 1)
    (∫ g, (∏ i : Fin N, (1 - goeStepFunc γ u v (goeEdgeEig N g i)))
        ∂(gaussianMatrixMeasure N)) ^ 2 =
      (-hermiteGOECoeffEdge N * goeAiryStepLastMoment N γ u v) *
          bbpFredDet (goeAiryStepQKernel N γ u v) a +
        bbpFredDet (goeAiryStepPKernel N γ u v) a := by
  intro N
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hα : 0 < Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  let uH : Fin p → ℝ := fun r ↦ gueEdgeScale N (u r)
  let vH : Fin p → Option ℝ := fun r ↦ (v r).map (gueEdgeScale N)
  have hmain := integral_goe_stepWeight_sq_eq_fredholmDet m (gueEdgeScale N a) γ uH vH
    (fun r ↦ (strictMono_gueEdgeScale hN).monotone (hu r))
  dsimp only at hmain
  have hint_eq :
      (∫ g, (∏ i : Fin N, (1 - goeStepFunc γ uH vH (Real.sqrt ((N : ℝ) / 2) *
          (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm i)))) ∂(gaussianMatrixMeasure N)) =
      ∫ g, (∏ i : Fin N, (1 - goeStepFunc γ u v (goeEdgeEig N g i)))
        ∂(gaussianMatrixMeasure N) :=
    MeasureTheory.integral_congr_ae <| Eventually.of_forall fun g ↦ Finset.prod_congr rfl fun i _ ↦
      by rw [← gueEdgeScale_goeEdgeEig hN g i, goeStepFunc_edgeScale hN]
  have hscale_Q : bbpFredDet (goeStepQKernel N γ uH vH) (gueEdgeScale N a) =
      bbpFredDet (goeAiryStepQKernel N γ u v) a := by
    rw [gueEdgeScale_eq, bbpFredDet_affine_scale hα _ a]
    congr 1; funext x y; rw [← gueEdgeScale_eq, ← gueEdgeScale_eq]
    exact goeStepQKernel_edgeScale hN γ u v x y
  have hscale_P : bbpFredDet (goeStepPKernel N γ uH vH) (gueEdgeScale N a) =
      bbpFredDet (goeAiryStepPKernel N γ u v) a := by
    rw [gueEdgeScale_eq, bbpFredDet_affine_scale hα _ a]
    congr 1; funext x y; rw [← gueEdgeScale_eq, ← gueEdgeScale_eq]
    exact goeStepPKernel_edgeScale hN γ u v x y
  rw [hint_eq, hscale_Q, hscale_P, show -hermiteGOECoeff N * goeStepLastMoment N γ uH vH =
      -(hermiteGOECoeff N * goeStepLastMoment N γ uH vH) by ring,
    goeStepLastMoment_edgeScale hN γ u v] at hmain
  simpa only [neg_mul] using hmain

/-- Integrability of the soft-edge GOE step-weight product under `gaussianMatrixMeasure N`. -/
theorem integrable_goe_edge_stepWeight (N : ℕ) {p : ℕ} {γ : Fin p → ℝ} {u : Fin p → ℝ}
    {v : Fin p → Option ℝ}
    (hdisj : Pairwise (fun r s ↦ Disjoint (goeStepSet (u r) (v r)) (goeStepSet (u s) (v s))))
    (hγ : ∀ r, γ r ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦
      ∏ i : Fin N, (1 - goeStepFunc γ u v (goeEdgeEig N g i))) (gaussianMatrixMeasure N) := by
  have hmeas : Measurable (fun g : Fin N × Fin N → ℝ ↦
      ∏ i : Fin N, (1 - goeStepFunc γ u v (goeEdgeEig N g i))) :=
    Finset.measurable_prod _ fun i _ ↦
      (measurable_const.sub (measurable_goeStepFunc γ u v)).comp (measurable_goeEdgeEig N i)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
    abs_one_sub_goeStepFunc_le_one hdisj hγ (goeEdgeEig N g i)).trans_eq Finset.prod_const_one

/-- Nonnegativity and unit upper bound for the soft-edge GOE step-weight expectation when the step
intervals are pairwise disjoint and `γ r ∈ [0, 1)`. -/
theorem integral_goe_edge_stepWeight_mem_Icc (N : ℕ) {p : ℕ} {γ : Fin p → ℝ} {u : Fin p → ℝ}
    {v : Fin p → Option ℝ}
    (hdisj : Pairwise (fun r s ↦ Disjoint (goeStepSet (u r) (v r)) (goeStepSet (u s) (v s))))
    (hγ : ∀ r, γ r ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ ∫ g, (∏ i : Fin N, (1 - goeStepFunc γ u v (goeEdgeEig N g i)))
          ∂(gaussianMatrixMeasure N) ∧
      ∫ g, (∏ i : Fin N, (1 - goeStepFunc γ u v (goeEdgeEig N g i)))
          ∂(gaussianMatrixMeasure N) ≤ 1 := by
  have hpt0 (g : Fin N × Fin N → ℝ) :
      0 ≤ ∏ i : Fin N, (1 - goeStepFunc γ u v (goeEdgeEig N g i)) :=
    Finset.prod_nonneg fun i _ ↦
      sub_nonneg.mpr (goeStepFunc_mem_Ico hdisj hγ (goeEdgeEig N g i)).2.le
  have hpt1 (g : Fin N × Fin N → ℝ) :
      ∏ i : Fin N, (1 - goeStepFunc γ u v (goeEdgeEig N g i)) ≤ 1 :=
    (Finset.prod_le_prod₀
      (fun i _ ↦ sub_nonneg.mpr (goeStepFunc_mem_Ico hdisj hγ (goeEdgeEig N g i)).2.le)
      (fun i _ ↦ by linarith [(goeStepFunc_mem_Ico hdisj hγ (goeEdgeEig N g i)).1])).trans_eq
      Finset.prod_const_one
  refine ⟨MeasureTheory.integral_nonneg hpt0, ?_⟩
  calc ∫ g, (∏ i : Fin N, (1 - goeStepFunc γ u v (goeEdgeEig N g i)))
          ∂(gaussianMatrixMeasure N)
      ≤ ∫ _g, (1 : ℝ) ∂(gaussianMatrixMeasure N) :=
        MeasureTheory.integral_mono (integrable_goe_edge_stepWeight N hdisj hγ)
          (integrable_const (1 : ℝ)) hpt1
    _ = 1 := by simp

/-! ### Measurability of finite-`N` and limiting Airy step kernels -/

/-- Joint Borel measurability of `airyEdgeKernel` on `ℝ × ℝ`. -/
theorem measurable_airyEdgeKernel : Measurable (Function.uncurry airyEdgeKernel) :=
  continuous_airyEdgeKernel.measurable

private lemma continuous_goeClipEnd (v : Option ℝ) : Continuous (fun y : ℝ ↦ goeClipEnd y v) := by
  cases v with
  | some v₀ => rw [funext fun y ↦ goeClipEnd_some y v₀]; exact continuous_id.min continuous_const
  | none => rw [funext fun y ↦ goeClipEnd_none y]; exact continuous_id

private lemma measurableSet_stepClipCond (u : ℝ) (v : Option ℝ) :
    MeasurableSet {p : ℝ × ℝ | u < p.2 ∧ v.all (fun v₀ ↦ decide (u ≤ v₀)) = true} := by
  by_cases hv : v.all (fun v₀ ↦ decide (u ≤ v₀)) = true
  · simp only [hv, and_true]; exact measurableSet_lt measurable_const measurable_snd
  · rw [show {p : ℝ × ℝ | u < p.2 ∧ v.all (fun v₀ ↦ decide (u ≤ v₀)) = true} = ∅ from by
      ext p; simp [hv]]
    exact MeasurableSet.empty

private lemma measurableSet_stepClipCond_1d (u : ℝ) (v : Option ℝ) :
    MeasurableSet {y : ℝ | u < y ∧ v.all (fun v₀ ↦ decide (u ≤ v₀)) = true} := by
  by_cases hv : v.all (fun v₀ ↦ decide (u ≤ v₀)) = true
  · simp only [hv, and_true]; exact measurableSet_Ioi
  · rw [show {y : ℝ | u < y ∧ v.all (fun v₀ ↦ decide (u ≤ v₀)) = true} = ∅ from by
      ext y; simp [hv]]
    exact MeasurableSet.empty

private lemma measurable_stepKernel_template {K : ℝ → ℝ → ℝ} {ψ V : ℝ → ℝ}
    (hK : Measurable (Function.uncurry K)) (hψ : Measurable ψ) (hV : Measurable V)
    {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) (c : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦
      goeStepFunc γ u v q.2 * (K q.1 q.2 - c * ψ q.1 * V q.2) +
        (1 - goeStepFunc γ u v q.2) * ∑ r : Fin p,
          if u r < q.2 ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
            γ r * ((K q.1 (goeClipEnd q.2 (v r)) - K q.1 (u r)) +
              c * ψ q.1 * (V (u r) - V (goeClipEnd q.2 (v r))))
          else 0) := by
  have hφ : Measurable (fun q : ℝ × ℝ ↦ goeStepFunc γ u v q.2) :=
    (measurable_goeStepFunc γ u v).comp measurable_snd
  have hψ1 : Measurable (fun q : ℝ × ℝ ↦ ψ q.1) := hψ.comp measurable_fst
  refine (hφ.mul (hK.sub ((measurable_const.mul hψ1).mul (hV.comp measurable_snd)))).add
    ((measurable_const.sub hφ).mul (Finset.measurable_sum _ fun r _ ↦ ?_))
  have hclip : Measurable (fun q : ℝ × ℝ ↦ goeClipEnd q.2 (v r)) :=
    (continuous_goeClipEnd (v r)).measurable.comp measurable_snd
  exact (measurable_const.mul (((hK.comp (measurable_fst.prodMk hclip)).sub
    (hK.comp (measurable_fst.prodMk measurable_const))).add
      ((measurable_const.mul hψ1).mul (measurable_const.sub (hV.comp hclip))))).ite
    (measurableSet_stepClipCond (u r) (v r)) measurable_const

private lemma measurable_stepRightVec_template {V : ℝ → ℝ} (hV : Measurable V)
    {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) :
    Measurable (fun y : ℝ ↦ goeStepFunc γ u v y * V y - (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
      if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
        γ r * (V (u r) - V (goeClipEnd y (v r))) else 0) := by
  have hφ := measurable_goeStepFunc γ u v
  refine (hφ.mul hV).sub ((measurable_const.sub hφ).mul (Finset.measurable_sum _ fun r _ ↦ ?_))
  exact (measurable_const.mul (measurable_const.sub
    (hV.comp (continuous_goeClipEnd (v r)).measurable))).ite
    (measurableSet_stepClipCond_1d (u r) (v r)) measurable_const

private lemma measurable_subKernelDiff_template {K : ℝ → ℝ → ℝ}
    (hK : Measurable (Function.uncurry K)) (u : ℝ) (v : Option ℝ) :
    Measurable (fun x : ℝ ↦ match v with
      | some v₀ => if u ≤ v₀ then K x v₀ - K x u else 0
      | none => -K x u) := by
  cases v with
  | some v₀ =>
      dsimp only; split_ifs
      · exact (hK.comp (measurable_id.prodMk measurable_const)).sub
          (hK.comp (measurable_id.prodMk measurable_const))
      · exact measurable_const
  | none => exact (hK.comp (measurable_id.prodMk measurable_const)).neg

/-- Joint Borel measurability of `goeAiryStepQKernel N γ u v`. -/
theorem measurable_goeAiryStepQKernel (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) : Measurable (Function.uncurry (goeAiryStepQKernel N γ u v)) := by
  change Measurable (fun q : ℝ × ℝ ↦ goeAiryStepQKernel N γ u v q.1 q.2)
  simp_rw [goeAiryStepQKernel_def]
  exact measurable_stepKernel_template (continuous_rescaledHermiteSubKernel N).measurable
    (continuous_rescaledHermiteFunc N (N - 1)).measurable
    (continuous_rescaledHermiteVolterra N (N - 2)).measurable γ u v _

/-- Joint Borel measurability of `goeAiryStepPKernel N γ u v`. -/
theorem measurable_goeAiryStepPKernel (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) : Measurable (Function.uncurry (goeAiryStepPKernel N γ u v)) := by
  have hL : Measurable (goeAiryStepLeftVec N γ u v) := by
    rw [funext (goeAiryStepLeftVec_def N γ u v)]
    refine Finset.measurable_sum _ fun r _ ↦ measurable_const.mul ?_
    have hkd : Measurable (fun x : ℝ ↦ goeAirySubKernelDiff N x (u r) (v r)) := by
      rw [funext fun x ↦ goeAirySubKernelDiff_def N x (u r) (v r)]
      exact measurable_subKernelDiff_template (continuous_rescaledHermiteSubKernel N).measurable _ _
    exact hkd.neg.sub ((measurable_const.mul
      (continuous_rescaledHermiteFunc N (N - 1)).measurable).mul measurable_const)
  have hR : Measurable (goeAiryStepRightVec N γ u v) := by
    rw [funext (goeAiryStepRightVec_def N γ u v)]
    exact measurable_stepRightVec_template
      (continuous_rescaledHermiteVolterra N (N - 1)).measurable γ u v
  change Measurable (fun q : ℝ × ℝ ↦ goeAiryStepPKernel N γ u v q.1 q.2)
  simp_rw [goeAiryStepPKernel_def]
  exact (measurable_goeAiryStepQKernel N γ u v).add
    ((measurable_const.mul (hL.comp measurable_fst)).mul (hR.comp measurable_snd))

/-- Joint Borel measurability of `airyStepQKernel γ u v`. -/
theorem measurable_airyStepQKernel {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) : Measurable (Function.uncurry (airyStepQKernel γ u v)) := by
  change Measurable (fun q : ℝ × ℝ ↦ airyStepQKernel γ u v q.1 q.2)
  simp_rw [airyStepQKernel_def,
    ← sub_sub_sub_cancel_right (airyTailIntegral (u _)) (airyTailIntegral (goeClipEnd _ (v _))) 1]
  exact measurable_stepKernel_template measurable_airyEdgeKernel continuous_airyEdgeFunc.measurable
    (continuous_airyTailIntegral.sub continuous_const).measurable γ u v _

/-- Joint Borel measurability of `airyStepPKernel γ u v`. -/
theorem measurable_airyStepPKernel {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) : Measurable (Function.uncurry (airyStepPKernel γ u v)) := by
  have hL : Measurable (airyStepLeftVec γ u v) := by
    rw [funext (airyStepLeftVec_def γ u v)]
    refine Finset.measurable_sum _ fun r _ ↦ measurable_const.mul ?_
    have hkd : Measurable (fun x : ℝ ↦ airyStepSubKernelDiff x (u r) (v r)) := by
      rw [funext fun x ↦ airyStepSubKernelDiff_def x (u r) (v r)]
      exact measurable_subKernelDiff_template measurable_airyEdgeKernel _ _
    exact hkd.neg.sub ((measurable_const.mul continuous_airyEdgeFunc.measurable).mul
      measurable_const)
  have hR : Measurable (airyStepRightVec γ u v) := by
    rw [funext (airyStepRightVec_def γ u v)]
    exact measurable_stepRightVec_template continuous_airyTailIntegral.measurable γ u v
  change Measurable (fun q : ℝ × ℝ ↦ airyStepPKernel γ u v q.1 q.2)
  simp_rw [airyStepPKernel_def]
  exact (measurable_airyStepQKernel γ u v).add
    ((measurable_const.mul (hL.comp measurable_fst)).mul (hR.comp measurable_snd))

/-! ### Uniform parameter-independent row-exponential bounds and tightness -/

private lemma le_goeClipEnd_of_cond {a u y : ℝ} {v : Option ℝ} (hau : a ≤ u)
    (hcond : u < y ∧ v.all (fun v₀ ↦ decide (u ≤ v₀)) = true) : a ≤ goeClipEnd y v := by
  cases v with
  | some v₀ =>
      simp only [Option.all_some, decide_eq_true_eq] at hcond
      rw [goeClipEnd_some]; exact le_min (hau.trans hcond.1.le) (hau.trans hcond.2)
  | none => rw [goeClipEnd_none]; exact hau.trans hcond.1.le

private lemma exists_bound_of_tendsto_nat {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    ∃ C > 0, ∀ m : ℕ, |f m| ≤ C := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  refine ⟨(|L| + 1) + ∑ k ∈ Finset.range M, |f k|, by positivity, fun m ↦ ?_⟩
  by_cases hm : m < M
  · have hle := Finset.single_le_sum (fun k _ ↦ abs_nonneg (f k)) (Finset.mem_range.mpr hm)
    linarith [abs_nonneg L]
  · have hdist := hM m (Nat.le_of_not_lt hm); rw [Real.dist_eq] at hdist
    have hsum : 0 ≤ ∑ k ∈ Finset.range M, |f k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [(abs_sub_abs_le_abs_sub (f m) L).trans hdist.le]

private lemma exp_shift_bound {C c c' a x : ℝ} (hC : 0 ≤ C) (hc : c ≤ c') (hax : a ≤ x) :
    C * Real.exp (-c' * x) ≤ (C * Real.exp (-(c' - c) * a)) * Real.exp (-c * x) := by
  have hexp : Real.exp (-c' * x) ≤ Real.exp (-(c' - c) * a) * Real.exp (-c * x) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc C * Real.exp (-c' * x) ≤ C * (Real.exp (-(c' - c) * a) * Real.exp (-c * x)) :=
        mul_le_mul_of_nonneg_left hexp hC
    _ = (C * Real.exp (-(c' - c) * a)) * Real.exp (-c * x) := by ring

private lemma abs_goeStepFunc_le_mul_eta {p : ℕ} {η : ℝ} {γ : Fin p → ℝ} (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (hγ : ∀ r, |γ r| ≤ η) (y : ℝ) :
    |goeStepFunc γ u v y| ≤ (p : ℝ) * η :=
  (abs_goeStepFunc_le γ u v y).trans ((Finset.sum_le_sum fun r _ ↦ hγ r).trans_eq (by simp))

private lemma abs_one_sub_goeStepFunc_le {p : ℕ} {η : ℝ} {γ : Fin p → ℝ} (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (hη1 : η ≤ 1) (hγ : ∀ r, |γ r| ≤ η) (y : ℝ) :
    |1 - goeStepFunc γ u v y| ≤ 1 + (p : ℝ) := by
  have h1 := abs_sub (1 : ℝ) (goeStepFunc γ u v y)
  have h2 := abs_goeStepFunc_le_mul_eta u v hγ y
  have h3 : (p : ℝ) * η ≤ (p : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg p) hη1
  rw [abs_one] at h1; linarith

private lemma abs_stepQ_template_le {p : ℕ} {a s BK Bψ CV E η x y : ℝ}
    {K : ℝ → ℝ → ℝ} {ψ V : ℝ → ℝ} {γ : Fin p → ℝ} {u : Fin p → ℝ} {v : Fin p → Option ℝ}
    (hBK : 0 ≤ BK) (hBψ : 0 ≤ Bψ) (hCV : 0 ≤ CV) (hE : 0 ≤ E) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (hγ : ∀ r, |γ r| ≤ η) (hu : ∀ r, a ≤ u r) (hy : a ≤ y)
    (hK : ∀ z ≥ a, |K x z| ≤ BK * E) (hψ : |ψ x| ≤ Bψ * E) (hV : ∀ z ≥ a, |V z| ≤ CV) :
    |goeStepFunc γ u v y * (K x y - s * ψ x * V y) + (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
        if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
          γ r * ((K x (goeClipEnd y (v r)) - K x (u r)) +
            s * ψ x * (V (u r) - V (goeClipEnd y (v r)))) else 0| ≤
      η * ((p : ℝ) * (BK + Bψ * CV) + (1 + (p : ℝ)) * (p : ℝ) * (2 * BK + Bψ * CV)) * E := by
  have hφ := abs_goeStepFunc_le_mul_eta u v hγ y
  have h1mφ := abs_one_sub_goeStepFunc_le u v hη1 hγ y
  have hsψ : s * |ψ x| ≤ (1 / 2 : ℝ) * (Bψ * E) :=
    mul_le_mul hs1 hψ (abs_nonneg _) (by norm_num)
  have ht1 : |goeStepFunc γ u v y * (K x y - s * ψ x * V y)| ≤
      η * ((p : ℝ) * (BK + Bψ * CV)) * E := by
    rw [abs_mul]
    have h2 : |s * ψ x * V y| ≤ Bψ * CV * E := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs0]
      have h12 : s * |ψ x| ≤ 1 * (Bψ * E) :=
        mul_le_mul (by linarith) hψ (abs_nonneg _) zero_le_one
      exact (mul_le_mul h12 (hV y hy) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hin : |K x y - s * ψ x * V y| ≤ (BK + Bψ * CV) * E := by
      linarith [abs_sub (K x y) (s * ψ x * V y), hK y hy]
    calc |goeStepFunc γ u v y| * |K x y - s * ψ x * V y|
        ≤ ((p : ℝ) * η) * ((BK + Bψ * CV) * E) := mul_le_mul hφ hin (abs_nonneg _) (by positivity)
      _ = η * ((p : ℝ) * (BK + Bψ * CV)) * E := by ring
  have hsum : |∑ r : Fin p, if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
      γ r * ((K x (goeClipEnd y (v r)) - K x (u r)) +
        s * ψ x * (V (u r) - V (goeClipEnd y (v r)))) else 0| ≤
      (p : ℝ) * (η * (2 * BK + Bψ * CV) * E) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin p, _ ≤ ∑ _r : Fin p, (η * (2 * BK + Bψ * CV) * E) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          split_ifs with hcond
          · have hcl := le_goeClipEnd_of_cond (hu r) hcond
            rw [abs_mul]
            have hA : |K x (goeClipEnd y (v r)) - K x (u r)| ≤ 2 * BK * E := by
              linarith [abs_sub (K x (goeClipEnd y (v r))) (K x (u r)), hK _ hcl, hK _ (hu r)]
            have hVd : |V (u r) - V (goeClipEnd y (v r))| ≤ 2 * CV := by
              linarith [abs_sub (V (u r)) (V (goeClipEnd y (v r))), hV _ (hu r), hV _ hcl]
            have hB : |s * ψ x * (V (u r) - V (goeClipEnd y (v r)))| ≤ Bψ * CV * E := by
              rw [abs_mul, abs_mul, abs_of_nonneg hs0]
              exact (mul_le_mul hsψ hVd (abs_nonneg _) (by positivity)).trans_eq (by ring)
            have htot : |(K x (goeClipEnd y (v r)) - K x (u r)) +
                s * ψ x * (V (u r) - V (goeClipEnd y (v r)))| ≤ (2 * BK + Bψ * CV) * E := by
              linarith [abs_add_le (K x (goeClipEnd y (v r)) - K x (u r))
                (s * ψ x * (V (u r) - V (goeClipEnd y (v r))))]
            exact (mul_le_mul (hγ r) htot (abs_nonneg _) hη0).trans_eq (by ring)
          · rw [abs_zero]; positivity
      _ = (p : ℝ) * (η * (2 * BK + Bψ * CV) * E) := by simp
  have ht2 : |(1 - goeStepFunc γ u v y) * ∑ r : Fin p,
      if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
        γ r * ((K x (goeClipEnd y (v r)) - K x (u r)) +
          s * ψ x * (V (u r) - V (goeClipEnd y (v r)))) else 0| ≤
      η * ((1 + (p : ℝ)) * (p : ℝ) * (2 * BK + Bψ * CV)) * E := by
    rw [abs_mul]
    exact (mul_le_mul h1mφ hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  linarith [abs_add_le (goeStepFunc γ u v y * (K x y - s * ψ x * V y))
    ((1 - goeStepFunc γ u v y) * ∑ r : Fin p,
      if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
        γ r * ((K x (goeClipEnd y (v r)) - K x (u r)) +
          s * ψ x * (V (u r) - V (goeClipEnd y (v r)))) else 0)]

private lemma abs_stepRight_template_le {p : ℕ} {a CV η y : ℝ} {V : ℝ → ℝ}
    {γ : Fin p → ℝ} {u : Fin p → ℝ} {v : Fin p → Option ℝ}
    (hCV : 0 ≤ CV) (hη1 : η ≤ 1) (hγ : ∀ r, |γ r| ≤ η) (hu : ∀ r, a ≤ u r)
    (hV : ∀ z ≥ a, |V z| ≤ CV) (hy : a ≤ y) :
    |goeStepFunc γ u v y * V y - (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
        if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
          γ r * (V (u r) - V (goeClipEnd y (v r))) else 0| ≤
      (p : ℝ) * CV + (1 + (p : ℝ)) * (p : ℝ) * (2 * CV) := by
  have hφ1 : |goeStepFunc γ u v y| ≤ (p : ℝ) :=
    (abs_goeStepFunc_le_mul_eta u v hγ y).trans
      ((mul_le_of_le_one_right (Nat.cast_nonneg p) hη1).trans_eq (by ring))
  have h1mφ := abs_one_sub_goeStepFunc_le u v hη1 hγ y
  have ht1 : |goeStepFunc γ u v y * V y| ≤ (p : ℝ) * CV := by
    rw [abs_mul]; exact mul_le_mul hφ1 (hV y hy) (abs_nonneg _) (Nat.cast_nonneg p)
  have hsum : |∑ r : Fin p, if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
      γ r * (V (u r) - V (goeClipEnd y (v r))) else 0| ≤ (p : ℝ) * (2 * CV) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin p, _ ≤ ∑ _r : Fin p, (2 * CV) := Finset.sum_le_sum fun r _ ↦ by
          split_ifs with hcond
          · have hcl := le_goeClipEnd_of_cond (hu r) hcond; rw [abs_mul]
            have hVd : |V (u r) - V (goeClipEnd y (v r))| ≤ 2 * CV := by
              linarith [abs_sub (V (u r)) (V (goeClipEnd y (v r))), hV _ (hu r), hV _ hcl]
            simpa only [one_mul] using
              mul_le_mul ((hγ r).trans hη1) hVd (abs_nonneg _) zero_le_one
          · rw [abs_zero]; positivity
      _ = (p : ℝ) * (2 * CV) := by simp
  have ht2 : |(1 - goeStepFunc γ u v y) * ∑ r : Fin p,
      if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
        γ r * (V (u r) - V (goeClipEnd y (v r))) else 0| ≤
      (1 + (p : ℝ)) * (p : ℝ) * (2 * CV) := by
    rw [abs_mul]
    exact (mul_le_mul h1mφ hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  linarith [abs_sub (goeStepFunc γ u v y * V y) ((1 - goeStepFunc γ u v y) * ∑ r : Fin p,
    if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
      γ r * (V (u r) - V (goeClipEnd y (v r))) else 0)]

/-- **Uniform parameter-independent row-exponential bounds** for the edge-rescaled finite-`N` GOE
step kernels and terminal moment on `[a, ∞)²`: the constants `C, c, M₀` depend solely on `a` and
`p`, uniformly over all `η ∈ [0, 1]`, `|γ r| ≤ η`, `a ≤ u r`, and `v`. -/
theorem exists_row_exp_bound_goeAiryStep (a : ℝ) (p : ℕ) :
    ∃ C > 0, ∃ c > 0, ∃ M₀ : ℕ,
      ∀ m ≥ M₀, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        ∀ (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ),
          (∀ r, |γ r| ≤ η) → (∀ r, a ≤ u r) →
          (∀ x ≥ a, ∀ y ≥ a,
            |goeAiryStepQKernel (2 * (m + 1)) γ u v x y| ≤ η * C * Real.exp (-c * x) ∧
            |goeAiryStepPKernel (2 * (m + 1)) γ u v x y| ≤ η * C * Real.exp (-c * x)) ∧
          |hermiteGOECoeffEdge (2 * (m + 1)) *
            goeAiryStepLastMoment (2 * (m + 1)) γ u v| ≤ η * C := by
  obtain ⟨CK, hCK, cK, hcK, NK, _, hbdK⟩ := exists_row_exp_bound_rescaledHermiteSubKernel a
  obtain ⟨Cψ, hCψ, cψ, hcψ, Nψ, hbdψ⟩ := exists_exp_bound_rescaledHermiteFunc a
  obtain ⟨CV, hCV, hbdV⟩ := exists_bound_rescaledHermiteVolterra a
  obtain ⟨Ctot, hCtot, hbdTot⟩ := exists_bound_of_tendsto_nat tendsto_hermitePsiTotal_even
  obtain ⟨Cc, hCc, hbdCc⟩ := exists_bound_hermiteGOECoeffEdge
  set c : ℝ := min cK cψ
  have hc : 0 < c := lt_min hcK hcψ
  set BK : ℝ := CK * Real.exp (-(cK - c) * a)
  set Bψ : ℝ := Cψ * Real.exp (-(cψ - c) * a)
  set Ctot' : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) * Ctot
  have hBK : 0 < BK := by positivity
  have hBψ : 0 < Bψ := by positivity
  have hCtot' : 0 < Ctot' := by positivity
  set Qbd : ℝ := (p : ℝ) * (BK + Bψ * CV) + (1 + (p : ℝ)) * (p : ℝ) * (2 * BK + Bψ * CV)
  set Lbd : ℝ := (p : ℝ) * (2 * BK + Bψ * (2 * CV + Ctot'))
  set Rbd : ℝ := (p : ℝ) * CV + (1 + (p : ℝ)) * (p : ℝ) * (2 * CV)
  set C : ℝ := max (Qbd + Cc * Lbd * Rbd + 1) (Cc * (p : ℝ) * (2 * CV) + 1)
  have hQbd_nn : 0 ≤ Qbd := by positivity
  have hLbd_nn : 0 ≤ Lbd := by positivity
  have hRbd_nn : 0 ≤ Rbd := by positivity
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), c, hc, max NK Nψ,
    fun m hm η hη γ u v hγ hu ↦ ?_⟩
  have hη0 : 0 ≤ η := hη.1
  have hη1 : η ≤ 1 := hη.2
  set N := 2 * (m + 1)
  have hNK : NK ≤ N := by dsimp [N]; have := le_max_left NK Nψ; omega
  have hNψ : Nψ ≤ N := by dsimp [N]; have := le_max_right NK Nψ; omega
  set sN : ℝ := (1 / 2 : ℝ) * Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ))
  have hsN0 : 0 ≤ sN := by positivity
  have hsN1 : sN ≤ 1 / 2 := by
    have hrt : Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ≤ 1 :=
      (Real.sqrt_le_sqrt (div_le_one_of_le₀ (by exact_mod_cast (Nat.sub_le N 1))
        (Nat.cast_nonneg N))).trans_eq Real.sqrt_one
    dsimp only [sN]; linarith
  have hK_le : ∀ x ≥ a, ∀ z ≥ a, |rescaledHermiteSubKernel N x z| ≤ BK * Real.exp (-c * x) :=
    fun x hx z hz ↦ (hbdK N hNK x hx z hz).trans (exp_shift_bound hCK.le (min_le_left _ _) hx)
  have hψ_le : ∀ x ≥ a, |rescaledHermiteFunc N (N - 1) x| ≤ Bψ * Real.exp (-c * x) := fun x hx ↦
    (hbdψ N hNψ (N - 1) (Or.inr rfl) x hx).trans (exp_shift_bound hCψ.le (min_le_right _ _) hx)
  have hQ_bound : ∀ x ≥ a, ∀ y ≥ a,
      |goeAiryStepQKernel N γ u v x y| ≤ η * Qbd * Real.exp (-c * x) := fun x hx y hy ↦ by
    rw [goeAiryStepQKernel_def]
    exact abs_stepQ_template_le hBK.le hBψ.le hCV.le (Real.exp_pos _).le hη0 hη1 hsN0 hsN1
      hγ hu hy (hK_le x hx) (hψ_le x hx) (fun z hz ↦ (hbdV m z hz).2)
  have hL_bound : ∀ x ≥ a, |goeAiryStepLeftVec N γ u v x| ≤ η * Lbd * Real.exp (-c * x) := by
    intro x hx; rw [goeAiryStepLeftVec_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin p, _ ≤
          ∑ _r : Fin p, (η * (2 * BK + Bψ * (2 * CV + Ctot')) * Real.exp (-c * x)) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_; rw [abs_mul]
          have hkd : |goeAirySubKernelDiff N x (u r) (v r)| ≤ 2 * BK * Real.exp (-c * x) := by
            cases hvr : v r with
            | some v₀ =>
                simp only [goeAirySubKernelDiff_some]; split_ifs with huv
                · linarith [abs_sub (rescaledHermiteSubKernel N x v₀)
                    (rescaledHermiteSubKernel N x (u r)),
                    hK_le x hx v₀ ((hu r).trans huv), hK_le x hx (u r) (hu r)]
                · rw [abs_zero]; positivity
            | none =>
                simp only [goeAirySubKernelDiff_none, abs_neg]
                linarith [hK_le x hx (u r) (hu r), mul_nonneg hBK.le (Real.exp_pos (-c * x)).le]
          have hvd : |goeAirySubVolterraDiff N (u r) (v r)| ≤ 2 * CV + Ctot' := by
            cases hvr : v r with
            | some v₀ =>
                simp only [goeAirySubVolterraDiff_some]; split_ifs with huv
                · linarith [abs_sub (rescaledHermiteVolterra N (N - 2) (u r))
                    (rescaledHermiteVolterra N (N - 2) v₀),
                    (hbdV m (u r) (hu r)).2, (hbdV m v₀ ((hu r).trans huv)).2]
                · rw [abs_zero]; positivity
            | none =>
                simp only [goeAirySubVolterraDiff_none]
                have h2 : |(1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
                    hermitePsiTotal (N - 2))| ≤ Ctot' := by
                  rw [show N - 2 = 2 * m by dsimp [N]; omega,
                    show (1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
                      hermitePsiTotal (2 * m)) = ((1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4)) *
                      (((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * m)) by
                      dsimp [N]; ring, abs_mul,
                    abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4))]
                  exact mul_le_mul_of_nonneg_left (hbdTot m) (by positivity)
                linarith [abs_add_le (rescaledHermiteVolterra N (N - 2) (u r))
                  ((1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
                    hermitePsiTotal (N - 2))), (hbdV m (u r) (hu r)).2]
          have h2 : |sN * rescaledHermiteFunc N (N - 1) x * goeAirySubVolterraDiff N (u r) (v r)| ≤
              Bψ * (2 * CV + Ctot') * Real.exp (-c * x) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hsN0]
            exact (mul_le_mul (mul_le_mul (by linarith) (hψ_le x hx) (abs_nonneg _) zero_le_one)
              hvd (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have htot : |(-goeAirySubKernelDiff N x (u r) (v r)) -
              sN * rescaledHermiteFunc N (N - 1) x * goeAirySubVolterraDiff N (u r) (v r)| ≤
              (2 * BK + Bψ * (2 * CV + Ctot')) * Real.exp (-c * x) := by
            have := abs_sub (-goeAirySubKernelDiff N x (u r) (v r))
              (sN * rescaledHermiteFunc N (N - 1) x * goeAirySubVolterraDiff N (u r) (v r))
            rw [abs_neg] at this; linarith
          exact (mul_le_mul (hγ r) htot (abs_nonneg _) hη0).trans_eq (by ring)
      _ = η * Lbd * Real.exp (-c * x) := by simp [Lbd]; ring
  have hR_bound : ∀ y ≥ a, |goeAiryStepRightVec N γ u v y| ≤ Rbd := fun y hy ↦ by
    rw [goeAiryStepRightVec_def]
    exact abs_stepRight_template_le hCV.le hη1 hγ hu (fun z hz ↦ (hbdV m z hz).1) hy
  refine ⟨fun x hx y hy ↦ ⟨?_, ?_⟩, ?_⟩
  · have hpos : 0 ≤ Cc * Lbd * Rbd := by positivity
    have hQC : Qbd ≤ C := le_trans (by linarith) (le_max_left _ _)
    exact (hQ_bound x hx y hy).trans (by gcongr)
  · rw [goeAiryStepPKernel_def]
    have hP2 : |hermiteGOECoeffEdge N * goeAiryStepLeftVec N γ u v x *
        goeAiryStepRightVec N γ u v y| ≤ η * (Cc * Lbd * Rbd) * Real.exp (-c * x) := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul (hbdCc m) (hL_bound x hx) (abs_nonneg _) hCc.le)
        (hR_bound y hy) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hPC : Qbd + Cc * Lbd * Rbd ≤ C := le_trans (by linarith) (le_max_left _ _)
    calc |goeAiryStepQKernel N γ u v x y +
          hermiteGOECoeffEdge N * goeAiryStepLeftVec N γ u v x *
            goeAiryStepRightVec N γ u v y|
        ≤ |goeAiryStepQKernel N γ u v x y| +
          |hermiteGOECoeffEdge N * goeAiryStepLeftVec N γ u v x *
            goeAiryStepRightVec N γ u v y| := abs_add_le _ _
      _ ≤ η * (Qbd + Cc * Lbd * Rbd) * Real.exp (-c * x) := by linarith [hQ_bound x hx y hy]
      _ ≤ η * C * Real.exp (-c * x) := by gcongr
  · rw [abs_mul, goeAiryStepLastMoment_def]
    have hmom : |∑ r : Fin p, γ r * (match v r with
        | some v₀ => if u r ≤ v₀ then rescaledHermiteVolterra N (N - 1) (u r) -
            rescaledHermiteVolterra N (N - 1) v₀ else 0
        | none => rescaledHermiteVolterra N (N - 1) (u r))| ≤ η * ((p : ℝ) * (2 * CV)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r : Fin p, _ ≤ ∑ _r : Fin p, (η * (2 * CV)) := Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul]; refine mul_le_mul (hγ r) ?_ (abs_nonneg _) hη0
            cases hvr : v r with
            | some v₀ =>
                dsimp only; split_ifs with huv
                · linarith [abs_sub (rescaledHermiteVolterra N (N - 1) (u r))
                    (rescaledHermiteVolterra N (N - 1) v₀),
                    (hbdV m (u r) (hu r)).1, (hbdV m v₀ ((hu r).trans huv)).1]
                · rw [abs_zero]; positivity
            | none => linarith [(hbdV m (u r) (hu r)).1]
        _ = η * ((p : ℝ) * (2 * CV)) := by simp; ring
    have hMC : Cc * (p : ℝ) * (2 * CV) ≤ C := le_trans (by linarith) (le_max_right _ _)
    calc |hermiteGOECoeffEdge N| * _ ≤ Cc * (η * ((p : ℝ) * (2 * CV))) :=
          mul_le_mul (hbdCc m) hmom (abs_nonneg _) hCc.le
      _ = η * (Cc * (p : ℝ) * (2 * CV)) := by ring
      _ ≤ η * C := by gcongr

/-- **Uniform small-weight tightness bound** for soft-edge GOE step-weight expectations:
when `0 ≤ γ r ≤ η ≤ 1` on pairwise disjoint intervals in `(a, ∞)`, the expectation defect
`1 - E[∏_i (1 - φ(goeEdgeEig N g i))]` is bounded uniformly by `η * K` for all `m ≥ M₀`. -/
theorem exists_one_sub_integral_goe_edge_stepWeight_le (a : ℝ) (p : ℕ) :
    ∃ K > 0, ∃ M₀ : ℕ,
      ∀ m ≥ M₀, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        ∀ (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ),
          Pairwise (fun r s ↦ Disjoint (goeStepSet (u r) (v r)) (goeStepSet (u s) (v s))) →
          (∀ r, γ r ∈ Set.Ico (0 : ℝ) 1) → (∀ r, γ r ≤ η) → (∀ r, a ≤ u r) →
          1 - ∫ g, (∏ i : Fin (2 * (m + 1)),
            (1 - goeStepFunc γ u v (goeEdgeEig (2 * (m + 1)) g i)))
              ∂(gaussianMatrixMeasure (2 * (m + 1))) ≤ η * K := by
  obtain ⟨C, hC, c, hc, M₀, hbd⟩ := exists_row_exp_bound_goeAiryStep a p
  let H : ℝ := ∑' k : ℕ,
    (k : ℝ) ^ ((k : ℝ) / 2) * (C * Real.exp (-c * a) / c) ^ k / (k.factorial : ℝ)
  have hH_nn : 0 ≤ H := tsum_nonneg fun k ↦ by positivity
  refine ⟨C * (H + 1) + H + 1, by positivity, M₀,
    fun m hm η hη γ u v hdisj hγ hγη hu ↦ ?_⟩
  set N := 2 * (m + 1)
  obtain ⟨hQP, hmom⟩ := hbd m hm η hη γ u v
    (fun r ↦ by rw [abs_of_nonneg (hγ r).1]; exact hγη r) hu
  set E := ∫ g, (∏ i : Fin N, (1 - goeStepFunc γ u v (goeEdgeEig N g i)))
    ∂(gaussianMatrixMeasure N)
  obtain ⟨hE0, hE1⟩ := integral_goe_edge_stepWeight_mem_Icc N hdisj hγ
  have hsq := integral_goe_edge_stepWeight_sq_eq_fredholmDet m a γ u v hu
  have hQsub : |bbpFredDet (goeAiryStepQKernel N γ u v) a - 1| ≤ η * H :=
    abs_bbpFredDet_sub_one_le_of_small_bound (measurable_goeAiryStepQKernel N γ u v) hc hC.le
      hη.1 hη.2 (fun x hx y hy ↦ (hQP x hx.le y hy.le).1)
  have hPsub : |bbpFredDet (goeAiryStepPKernel N γ u v) a - 1| ≤ η * H :=
    abs_bbpFredDet_sub_one_le_of_small_bound (measurable_goeAiryStepPKernel N γ u v) hc hC.le
      hη.1 hη.2 (fun x hx y hy ↦ (hQP x hx.le y hy.le).2)
  have hQabs : |bbpFredDet (goeAiryStepQKernel N γ u v) a| ≤ H + 1 := by
    have h1 := abs_sub_abs_le_abs_sub (bbpFredDet (goeAiryStepQKernel N γ u v) a) 1
    rw [abs_one] at h1; linarith [mul_le_of_le_one_left hH_nn hη.2]
  have ht1 : |(-hermiteGOECoeffEdge N * goeAiryStepLastMoment N γ u v) *
      bbpFredDet (goeAiryStepQKernel N γ u v) a| ≤ (η * C) * (H + 1) := by
    rw [abs_mul, show -hermiteGOECoeffEdge N * goeAiryStepLastMoment N γ u v =
      -(hermiteGOECoeffEdge N * goeAiryStepLastMoment N γ u v) by ring, abs_neg]
    exact mul_le_mul hmom hQabs (abs_nonneg _) (mul_nonneg hη.1 hC.le)
  have hdiff : |E ^ 2 - 1| ≤ η * (C * (H + 1) + H) := by
    dsimp only [N] at hsq
    rw [show E ^ 2 - 1 = (-hermiteGOECoeffEdge N * goeAiryStepLastMoment N γ u v) *
        bbpFredDet (goeAiryStepQKernel N γ u v) a +
        (bbpFredDet (goeAiryStepPKernel N γ u v) a - 1) by linarith]
    linarith [abs_add_le ((-hermiteGOECoeffEdge N * goeAiryStepLastMoment N γ u v) *
      bbpFredDet (goeAiryStepQKernel N γ u v) a) (bbpFredDet (goeAiryStepPKernel N γ u v) a - 1)]
  have h1mE : 1 - E ≤ |E ^ 2 - 1| := by
    have : 1 - E ≤ 1 - E ^ 2 := by nlinarith
    linarith [neg_le_abs (E ^ 2 - 1)]
  nlinarith [hη.1]

/-! ### Pointwise convergence, GOE step-weight Airy limit, and shrinking-interval continuity -/

private lemma tendsto_even_atTop : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩

private lemma tendsto_half_sqrt_ratio :
    Tendsto (fun m : ℕ ↦
      (1 / 2 : ℝ) * Real.sqrt (((2 * (m + 1) - 1 : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have h2m : Tendsto (fun m : ℕ ↦ ((2 * (m + 1) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_even_atTop
  have hrat : Tendsto (fun m : ℕ ↦
      ((2 * (m + 1) - 1 : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 - 1 / ((2 * (m + 1) : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop h2m)
    refine hinv.congr' ?_
    filter_upwards with m
    have hne : ((2 * (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1)), Nat.cast_one, sub_div, div_self hne]
  simpa only [Function.comp_def, Real.sqrt_one, mul_one] using
    ((Real.continuous_sqrt.tendsto 1).comp hrat).const_mul (1 / 2 : ℝ)

/-- Pointwise convergence of `goeAiryStepQKernel (2 * (m + 1))` to `airyStepQKernel`. -/
theorem tendsto_goeAiryStepQKernel {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (x y : ℝ) :
    Tendsto (fun m : ℕ ↦ goeAiryStepQKernel (2 * (m + 1)) γ u v x y)
      atTop (𝓝 (airyStepQKernel γ u v x y)) := by
  simp_rw [goeAiryStepQKernel_def]; rw [airyStepQKernel_def]
  have hK (z : ℝ) := (tendsto_rescaledHermiteSubKernel x z).comp tendsto_even_atTop
  have hψ := (tendsto_rescaledHermiteFunc_pred x).comp tendsto_even_atTop
  refine (((hK y).sub ((tendsto_half_sqrt_ratio.mul hψ).mul
    (tendsto_rescaledHermiteVolterra_sub_two y))).const_mul _).add
      (Tendsto.const_mul _ (tendsto_finsetSum Finset.univ fun r _ ↦ ?_))
  split_ifs
  · have hVd : Tendsto (fun m : ℕ ↦
        rescaledHermiteVolterra (2 * (m + 1)) (2 * (m + 1) - 2) (u r) -
          rescaledHermiteVolterra (2 * (m + 1)) (2 * (m + 1) - 2) (goeClipEnd y (v r)))
        atTop (𝓝 (airyTailIntegral (u r) - airyTailIntegral (goeClipEnd y (v r)))) := by
      simpa only [sub_sub_sub_cancel_right] using
        (tendsto_rescaledHermiteVolterra_sub_two (u r)).sub
          (tendsto_rescaledHermiteVolterra_sub_two (goeClipEnd y (v r)))
    exact (((hK _).sub (hK _)).add ((tendsto_half_sqrt_ratio.mul hψ).mul hVd)).const_mul _
  · exact tendsto_const_nhds

/-- Pointwise convergence of `goeAiryStepLastMoment (2 * (m + 1))` to `airyStepLastMoment`. -/
theorem tendsto_goeAiryStepLastMoment {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) :
    Tendsto (fun m : ℕ ↦ goeAiryStepLastMoment (2 * (m + 1)) γ u v)
      atTop (𝓝 (airyStepLastMoment γ u v)) := by
  simp_rw [goeAiryStepLastMoment_def]; rw [airyStepLastMoment_def]
  refine tendsto_finsetSum Finset.univ fun r _ ↦ Tendsto.const_mul _ ?_
  cases hvr : v r with
  | some v₀ =>
      dsimp only; split_ifs
      · exact (tendsto_rescaledHermiteVolterra_pred (u r)).sub
          (tendsto_rescaledHermiteVolterra_pred v₀)
      · exact tendsto_const_nhds
  | none => exact tendsto_rescaledHermiteVolterra_pred (u r)

/-- Pointwise convergence of `goeAiryStepPKernel (2 * (m + 1))` to `airyStepPKernel`. -/
theorem tendsto_goeAiryStepPKernel {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (x y : ℝ) :
    Tendsto (fun m : ℕ ↦ goeAiryStepPKernel (2 * (m + 1)) γ u v x y)
      atTop (𝓝 (airyStepPKernel γ u v x y)) := by
  simp_rw [goeAiryStepPKernel_def]; rw [airyStepPKernel_def]
  have hK (z : ℝ) := (tendsto_rescaledHermiteSubKernel x z).comp tendsto_even_atTop
  have hψ := (tendsto_rescaledHermiteFunc_pred x).comp tendsto_even_atTop
  have htot : Tendsto (fun m : ℕ ↦
      (1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) *
        ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * (m + 1) - 2)))
      atTop (𝓝 (1 : ℝ)) := by
    have h := tendsto_hermitePsiTotal_even.const_mul ((1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4))
    rw [show (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4) = 1 by
      rw [mul_assoc, ← Real.rpow_add two_pos]; norm_num] at h
    exact h.congr fun m ↦ by rw [show 2 * (m + 1) - 2 = 2 * m by omega]; ring
  have hL : Tendsto (fun m : ℕ ↦ goeAiryStepLeftVec (2 * (m + 1)) γ u v x)
      atTop (𝓝 (airyStepLeftVec γ u v x)) := by
    simp_rw [goeAiryStepLeftVec_def]; rw [airyStepLeftVec_def]
    refine tendsto_finsetSum Finset.univ fun r _ ↦ Tendsto.const_mul _ ?_
    have hkd : Tendsto (fun m : ℕ ↦ goeAirySubKernelDiff (2 * (m + 1)) x (u r) (v r))
        atTop (𝓝 (airyStepSubKernelDiff x (u r) (v r))) := by
      cases hvr : v r with
      | some v₀ =>
          simp only [goeAirySubKernelDiff_some, airyStepSubKernelDiff_some]; split_ifs
          · exact (hK v₀).sub (hK (u r))
          · exact tendsto_const_nhds
      | none =>
          simp only [goeAirySubKernelDiff_none, airyStepSubKernelDiff_none]
          exact (hK (u r)).neg
    have hvd : Tendsto (fun m : ℕ ↦ goeAirySubVolterraDiff (2 * (m + 1)) (u r) (v r))
        atTop (𝓝 (airyStepVolterraDiff (u r) (v r))) := by
      cases hvr : v r with
      | some v₀ =>
          simp only [goeAirySubVolterraDiff_some, airyStepVolterraDiff_some]; split_ifs
          · simpa only [sub_sub_sub_cancel_right] using
              (tendsto_rescaledHermiteVolterra_sub_two (u r)).sub
                (tendsto_rescaledHermiteVolterra_sub_two v₀)
          · exact tendsto_const_nhds
      | none =>
          simp only [goeAirySubVolterraDiff_none, airyStepVolterraDiff_none]
          simpa only [sub_add_cancel] using (tendsto_rescaledHermiteVolterra_sub_two (u r)).add htot
    exact hkd.neg.sub ((tendsto_half_sqrt_ratio.mul hψ).mul hvd)
  have hR : Tendsto (fun m : ℕ ↦ goeAiryStepRightVec (2 * (m + 1)) γ u v y)
      atTop (𝓝 (airyStepRightVec γ u v y)) := by
    simp_rw [goeAiryStepRightVec_def]; rw [airyStepRightVec_def]
    refine ((tendsto_rescaledHermiteVolterra_pred y).const_mul _).sub
      (Tendsto.const_mul _ (tendsto_finsetSum Finset.univ fun r _ ↦ ?_))
    split_ifs
    · exact ((tendsto_rescaledHermiteVolterra_pred (u r)).sub
        (tendsto_rescaledHermiteVolterra_pred (goeClipEnd y (v r)))).const_mul _
    · exact tendsto_const_nhds
  exact (tendsto_goeAiryStepQKernel γ u v x y).add ((tendsto_hermiteGOECoeffEdge.mul hL).mul hR)

/-- Uniform parameter-independent row-exponential bounds for the limiting Airy step kernels
`airyStepQKernel` and `airyStepPKernel` on `[a, ∞)²`. -/
theorem exists_row_exp_bound_airyStep (a : ℝ) (p : ℕ) :
    ∃ C > 0, ∃ c > 0,
      ∀ η ∈ Set.Icc (0 : ℝ) 1,
        ∀ (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ),
          (∀ r, |γ r| ≤ η) → (∀ r, a ≤ u r) →
          ∀ x ≥ a, ∀ y ≥ a,
            |airyStepQKernel γ u v x y| ≤ η * C * Real.exp (-c * x) ∧
            |airyStepPKernel γ u v x y| ≤ η * C * Real.exp (-c * x) := by
  obtain ⟨C, hC, c, hc, M₀, hbd⟩ := exists_row_exp_bound_goeAiryStep a p
  refine ⟨C, hC, c, hc, fun η hη γ u v hγ hu x hx y hy ↦ ⟨?_, ?_⟩⟩
  · refine le_of_tendsto
      ((continuous_abs.tendsto _).comp (tendsto_goeAiryStepQKernel γ u v x y)) ?_
    filter_upwards [Filter.eventually_ge_atTop M₀] with m hm
    exact ((hbd m hm η hη γ u v hγ hu).1 x hx y hy).1
  · refine le_of_tendsto
      ((continuous_abs.tendsto _).comp (tendsto_goeAiryStepPKernel γ u v x y)) ?_
    filter_upwards [Filter.eventually_ge_atTop M₀] with m hm
    exact ((hbd m hm η hη γ u v hγ hu).1 x hx y hy).2

/-- **Soft-edge GOE step-weight generating function convergence**: for pairwise disjoint step
intervals in `(a, ∞)` with weights `γ r ∈ [0, 1)`, the even-`N` GOE soft-edge step-weight
expectations converge to `goeAiryStepLimit γ u v a`. -/
theorem tendsto_integral_goe_edge_stepWeight (a : ℝ) {p : ℕ}
    (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (hdisj : Pairwise (fun r s ↦ Disjoint (goeStepSet (u r) (v r)) (goeStepSet (u s) (v s))))
    (hγ : ∀ r, γ r ∈ Set.Ico (0 : ℝ) 1) (hu : ∀ r : Fin p, a ≤ u r) :
    Tendsto (fun m : ℕ ↦
      ∫ g, (∏ i : Fin (2 * (m + 1)),
        (1 - goeStepFunc γ u v (goeEdgeEig (2 * (m + 1)) g i)))
          ∂(gaussianMatrixMeasure (2 * (m + 1))))
      atTop (𝓝 (goeAiryStepLimit γ u v a)) := by
  obtain ⟨C, hC, c, hc, M₀, hbd⟩ := exists_row_exp_bound_goeAiryStep a p
  have hγ1 : ∀ r, |γ r| ≤ (1 : ℝ) := fun r ↦ by rw [abs_of_nonneg (hγ r).1]; exact (hγ r).2.le
  have hQ_lim : Tendsto (fun m : ℕ ↦ bbpFredDet (goeAiryStepQKernel (2 * (m + 1)) γ u v) a)
      atTop (𝓝 (bbpFredDet (airyStepQKernel γ u v) a)) := by
    refine tendsto_fredholmDet_of_row_exp_bound hc hC.le
      (fun m ↦ measurable_goeAiryStepQKernel (2 * (m + 1)) γ u v) ?_
      (fun x _ y _ ↦ tendsto_goeAiryStepQKernel γ u v x y)
    filter_upwards [Filter.eventually_ge_atTop M₀] with m hm x hx y hy
    simpa only [one_mul] using ((hbd m hm 1 ⟨zero_le_one, le_rfl⟩ γ u v hγ1 hu).1 x hx.le y hy.le).1
  have hP_lim : Tendsto (fun m : ℕ ↦ bbpFredDet (goeAiryStepPKernel (2 * (m + 1)) γ u v) a)
      atTop (𝓝 (bbpFredDet (airyStepPKernel γ u v) a)) := by
    refine tendsto_fredholmDet_of_row_exp_bound hc hC.le
      (fun m ↦ measurable_goeAiryStepPKernel (2 * (m + 1)) γ u v) ?_
      (fun x _ y _ ↦ tendsto_goeAiryStepPKernel γ u v x y)
    filter_upwards [Filter.eventually_ge_atTop M₀] with m hm x hx y hy
    simpa only [one_mul] using ((hbd m hm 1 ⟨zero_le_one, le_rfl⟩ γ u v hγ1 hu).1 x hx.le y hy.le).2
  set E : ℕ → ℝ := fun m ↦ ∫ g, (∏ i : Fin (2 * (m + 1)),
    (1 - goeStepFunc γ u v (goeEdgeEig (2 * (m + 1)) g i))) ∂(gaussianMatrixMeasure (2 * (m + 1)))
  set Lsq : ℝ := (-(1 / 2 : ℝ) * airyStepLastMoment γ u v) * bbpFredDet (airyStepQKernel γ u v) a +
    bbpFredDet (airyStepPKernel γ u v) a
  have hsq_lim : Tendsto (fun m : ℕ ↦ (E m) ^ 2) atTop (𝓝 Lsq) :=
    (((tendsto_hermiteGOECoeffEdge.neg.mul (tendsto_goeAiryStepLastMoment γ u v)).mul
      hQ_lim).add hP_lim).congr fun m ↦
      (integral_goe_edge_stepWeight_sq_eq_fredholmDet m a γ u v hu).symm
  have hLsq_nn : 0 ≤ Lsq := ge_of_tendsto' hsq_lim fun m ↦ sq_nonneg (E m)
  rw [goeAiryStepLimit_def, max_eq_right hLsq_nn]
  exact ((Real.continuous_sqrt.tendsto Lsq).comp hsq_lim).congr fun m ↦
    Real.sqrt_sq (integral_goe_edge_stepWeight_mem_Icc (2 * (m + 1)) hdisj hγ).1

/-- The Fredholm determinant of the identically zero kernel equals `1`. -/
@[simp]
theorem bbpFredDet_zero (a : ℝ) : bbpFredDet (fun _ _ : ℝ ↦ (0 : ℝ)) a = 1 := by
  rw [bbpFredDet_def, tsum_eq_single 0]
  · simp
  · intro k hk
    have hdet : ∀ _x : Fin k → ℝ, (Matrix.of fun _ _ : Fin k ↦ (0 : ℝ)).det = 0 := fun _ ↦
      Matrix.det_eq_zero_of_row_eq_zero ⟨0, Nat.pos_of_ne_zero hk⟩ fun _ ↦ rfl
    have h0 : bbpFredholmT (fun _ _ : ℝ ↦ (0 : ℝ)) a k = 0 := by
      rw [bbp_fhTerm_def, MeasureTheory.integral_congr_ae (Eventually.of_forall hdet),
        integral_zero]
    rw [h0, mul_zero]

/-- Empty-step sanity check: for `p = 0`, `goeAiryStepLimit γ u v a = 1`. -/
@[simp]
theorem goeAiryStepLimit_zero_card (γ : Fin 0 → ℝ) (u : Fin 0 → ℝ) (v : Fin 0 → Option ℝ)
    (a : ℝ) : goeAiryStepLimit γ u v a = 1 := by
  have hQ : airyStepQKernel γ u v = fun _ _ ↦ 0 := by funext x y; simp [airyStepQKernel_def]
  have hP : airyStepPKernel γ u v = fun _ _ ↦ 0 := by
    funext x y; simp [airyStepPKernel_def, airyStepQKernel_def, airyStepLeftVec_def]
  have hM : airyStepLastMoment γ u v = 0 := by simp [airyStepLastMoment_def]
  rw [goeAiryStepLimit_def, hQ, hP, hM, bbpFredDet_zero]; norm_num

private lemma tendsto_bbpFredDet_avoid_zero {a c C c₀ : ℝ} (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    {K : ℕ → ℝ → ℝ → ℝ} (hmeas : ∀ j, Measurable (Function.uncurry (K j)))
    (hbd : ∀ j, ∀ x > a, ∀ y > a, |K j x y| ≤ C * Real.exp (-c₀ * x))
    (hpw : ∀ x y, y ≠ c → Tendsto (fun j ↦ K j x y) atTop (𝓝 0)) :
    Tendsto (fun j ↦ bbpFredDet (K j) a) atTop (𝓝 1) := by
  let K' : ℕ → ℝ → ℝ → ℝ := fun j x y ↦ if y = c then 0 else K j x y
  have hmeas_eq : MeasurableSet {q : ℝ × ℝ | q.2 = c} :=
    measurableSet_eq_fun measurable_snd measurable_const
  simp_rw [show ∀ j, bbpFredDet (K j) a = bbpFredDet (K' j) a from fun j ↦
    bbpFredDet_congr_ae_avoid (c := c) fun x _ y _ hy ↦ by simp [K', hy]]
  rw [← bbpFredDet_zero a]
  refine tendsto_fredholmDet_of_row_exp_bound hc₀ hC
    (fun j ↦ measurable_const.ite hmeas_eq (hmeas j))
    (Eventually.of_forall fun j x hx y hy ↦ ?_) (fun x _ y _ ↦ ?_)
  · dsimp only [K']; split_ifs
    · rw [abs_zero]; positivity
    · exact hbd j x hx y hy
  · by_cases hy : y = c
    · simp [K', hy]
    · exact (hpw x y hy).congr fun j ↦ by simp [K', hy]

/-- **Shrinking-interval continuity of `goeAiryStepLimit`**: for a single interval `(u_j, v_j]`
in `(a, ∞)` shrinking to a point `c` (`u_j → c`, `v_j → c`, `a ≤ u_j ≤ v_j`) with weight
`|γ₀| ≤ 1`, the limiting Airy step-weight generating function converges to `1`. -/
theorem tendsto_goeAiryStepLimit_singleton_shrink (a c γ₀ : ℝ) (hγ₀ : |γ₀| ≤ 1)
    {u_j v_j : ℕ → ℝ} (hu_lim : Tendsto u_j atTop (𝓝 c)) (hv_lim : Tendsto v_j atTop (𝓝 c))
    (ha : ∀ j, a ≤ u_j j) (huv : ∀ j, u_j j ≤ v_j j) :
    Tendsto (fun j : ℕ ↦
      goeAiryStepLimit (fun _ : Fin 1 ↦ γ₀) (fun _ ↦ u_j j) (fun _ ↦ some (v_j j)) a)
      atTop (𝓝 1) := by
  obtain ⟨C, hC, c₀, hc₀, hbd⟩ := exists_row_exp_bound_airyStep a 1
  let γ : Fin 1 → ℝ := fun _ ↦ γ₀
  let Q : ℕ → ℝ → ℝ → ℝ := fun j ↦ airyStepQKernel γ (fun _ ↦ u_j j) (fun _ ↦ some (v_j j))
  let P : ℕ → ℝ → ℝ → ℝ := fun j ↦ airyStepPKernel γ (fun _ ↦ u_j j) (fun _ ↦ some (v_j j))
  have hK_cont (x : ℝ) : Continuous (fun z : ℝ ↦ airyEdgeKernel x z) :=
    continuous_airyEdgeKernel.comp (continuous_const.prodMk continuous_id)
  have hKd_lim (x : ℝ) :
      Tendsto (fun j ↦ airyEdgeKernel x (v_j j) - airyEdgeKernel x (u_j j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      ((hK_cont x).continuousAt.tendsto.comp hv_lim).sub
        ((hK_cont x).continuousAt.tendsto.comp hu_lim)
  have hVd_lim :
      Tendsto (fun j ↦ airyTailIntegral (u_j j) - airyTailIntegral (v_j j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (continuous_airyTailIntegral.continuousAt.tendsto.comp hu_lim).sub
        (continuous_airyTailIntegral.continuousAt.tendsto.comp hv_lim)
  have hφ_of_notMem (j : ℕ) {y : ℝ} (hnm : y ∉ Set.Ioc (u_j j) (v_j j)) :
      goeStepFunc γ (fun _ ↦ u_j j) (fun _ ↦ some (v_j j)) y = 0 := by
    rw [goeStepFunc_def, Fin.sum_univ_one]; simp [Set.indicator_of_notMem hnm]
  have hL_lim (x : ℝ) :
      Tendsto (fun j ↦ airyStepLeftVec γ (fun _ ↦ u_j j) (fun _ ↦ some (v_j j)) x) atTop (𝓝 0) :=
    (show Tendsto (fun j ↦ γ₀ * (-(airyEdgeKernel x (v_j j) - airyEdgeKernel x (u_j j)) -
        (1 / 2 : ℝ) * airyEdgeFunc x * (airyTailIntegral (u_j j) - airyTailIntegral (v_j j))))
        atTop (𝓝 0) by simpa using ((hKd_lim x).neg.sub (hVd_lim.const_mul _)).const_mul γ₀).congr
      fun j ↦ by simp [airyStepLeftVec_def, γ, huv j]
  have hQR_pw (x y : ℝ) (hy : y ≠ c) : Tendsto (fun j ↦ Q j x y) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ airyStepRightVec γ (fun _ ↦ u_j j) (fun _ ↦ some (v_j j)) y)
        atTop (𝓝 0) := by
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hev : ∀ᶠ j in atTop, y < u_j j := hu_lim.eventually (Ioi_mem_nhds hlt)
      refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩ <;>
      · filter_upwards [hev] with j hj
        have hnot : ¬ (u_j j < y) := not_lt.mpr hj.le
        have hφ := hφ_of_notMem j (fun h : y ∈ Set.Ioc (u_j j) (v_j j) ↦ hnot h.1)
        simp [Q, airyStepQKernel_def, airyStepRightVec_def, hφ, hnot]
    · have hev_u : ∀ᶠ j in atTop, u_j j < y := hu_lim.eventually (Iio_mem_nhds hgt)
      have hev_v : ∀ᶠ j in atTop, v_j j < y := hv_lim.eventually (Iio_mem_nhds hgt)
      refine ⟨?_, ?_⟩
      · refine (show Tendsto (fun j ↦ γ₀ * ((airyEdgeKernel x (v_j j) - airyEdgeKernel x (u_j j)) +
            (1 / 2 : ℝ) * airyEdgeFunc x *
              (airyTailIntegral (u_j j) - airyTailIntegral (v_j j)))) atTop (𝓝 0) by
            simpa using ((hKd_lim x).add (hVd_lim.const_mul _)).const_mul γ₀).congr' ?_
        filter_upwards [hev_u, hev_v] with j hju hjv
        have hφ := hφ_of_notMem j (fun h : y ∈ Set.Ioc (u_j j) (v_j j) ↦ not_le_of_gt hjv h.2)
        simp [Q, airyStepQKernel_def, γ, hφ, hju, huv j, min_eq_right hjv.le]
      · refine (show Tendsto (fun j ↦
            -(γ₀ * (airyTailIntegral (u_j j) - airyTailIntegral (v_j j)))) atTop (𝓝 0) by
            simpa using (hVd_lim.const_mul γ₀).neg).congr' ?_
        filter_upwards [hev_u, hev_v] with j hju hjv
        have hφ := hφ_of_notMem j (fun h : y ∈ Set.Ioc (u_j j) (v_j j) ↦ not_le_of_gt hjv h.2)
        simp [airyStepRightVec_def, γ, hφ, hju, huv j, min_eq_right hjv.le]
  have hQ_det : Tendsto (fun j ↦ bbpFredDet (Q j) a) atTop (𝓝 1) :=
    tendsto_bbpFredDet_avoid_zero hc₀ hC.le (fun j ↦ measurable_airyStepQKernel γ _ _)
      (fun j x hx y hy ↦ by simpa only [one_mul] using
        (hbd 1 ⟨zero_le_one, le_rfl⟩ γ _ _ (fun _ ↦ hγ₀) (fun _ ↦ ha j) x hx.le y hy.le).1)
      (fun x y hy ↦ (hQR_pw x y hy).1)
  have hP_det : Tendsto (fun j ↦ bbpFredDet (P j) a) atTop (𝓝 1) :=
    tendsto_bbpFredDet_avoid_zero hc₀ hC.le (fun j ↦ measurable_airyStepPKernel γ _ _)
      (fun j x hx y hy ↦ by simpa only [one_mul] using
        (hbd 1 ⟨zero_le_one, le_rfl⟩ γ _ _ (fun _ ↦ hγ₀) (fun _ ↦ ha j) x hx.le y hy.le).2)
      fun x y hy ↦ (show Tendsto (fun j ↦ Q j x y +
          (1 / 2 : ℝ) * airyStepLeftVec γ (fun _ ↦ u_j j) (fun _ ↦ some (v_j j)) x *
            airyStepRightVec γ (fun _ ↦ u_j j) (fun _ ↦ some (v_j j)) y) atTop (𝓝 0) by
        simpa using (hQR_pw x y hy).1.add
          (((hL_lim x).const_mul (1 / 2 : ℝ)).mul (hQR_pw x y hy).2)).congr fun j ↦ by
        simp [P, Q, airyStepPKernel_def]
  have hM_lim : Tendsto (fun j ↦ airyStepLastMoment γ (fun _ ↦ u_j j) (fun _ ↦ some (v_j j)))
      atTop (𝓝 0) :=
    (show Tendsto (fun j ↦ γ₀ * (airyTailIntegral (u_j j) - airyTailIntegral (v_j j)))
        atTop (𝓝 0) by simpa using hVd_lim.const_mul γ₀).congr fun j ↦ by
      simp [airyStepLastMoment_def, γ, huv j]
  have harg : Tendsto (fun j ↦
      (-(1 / 2 : ℝ) * airyStepLastMoment γ (fun _ ↦ u_j j) (fun _ ↦ some (v_j j))) *
        bbpFredDet (Q j) a + bbpFredDet (P j) a) atTop (𝓝 1) := by
    simpa using ((hM_lim.const_mul (-(1 / 2 : ℝ))).mul hQ_det).add hP_det
  have hcont : Continuous (fun t : ℝ ↦ Real.sqrt (max 0 t)) :=
    Real.continuous_sqrt.comp (continuous_const.max continuous_id)
  simpa only [Function.comp_def, max_eq_right zero_le_one, Real.sqrt_one, goeAiryStepLimit_def,
    γ, Q, P] using (hcont.tendsto 1).comp harg

end ProbabilityTheory
