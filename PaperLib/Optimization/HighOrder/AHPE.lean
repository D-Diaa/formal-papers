/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Accelerated Hybrid Proximal Extragradient Framework and High-Order Oracle Queries

General smooth convex optimization accuracy, $p$-th order oracle evaluation, proximal-regularized
objectives, and the Monteiro–Svaiter Accelerated Hybrid Proximal Extragradient (A-HPE) framework
together with the modified A-HPE distance bound on arbitrary real normed and inner product spaces
under standard Lean axioms.

## Main declarations

* Global optimality, bounded distance, $\varepsilon$-accuracy, and $p$-th order oracle queries:
  `PaperLib.Optimization.IsGlobalMinimizer`,
  `PaperLib.Optimization.isGlobalMinimizer_iff_isMinOn_univ`,
  `PaperLib.Optimization.HasMinimumValue`, `PaperLib.Optimization.HasBoundedSolutionDist`,
  `PaperLib.Optimization.IsEpsilonAccurate`, `PaperLib.Optimization.HighOrderOracleCall`,
  `PaperLib.Optimization.evalHighOrderOracle`.
* Proximal regularization, strong convexity, existence/uniqueness, and stopping reduction:
  `PaperLib.Optimization.proxRegObj`, `PaperLib.Optimization.proxRegGrad`,
  `PaperLib.Optimization.hasFDerivAt_proxRegObj`, `PaperLib.Optimization.SatisfiesAHPEProxCond`,
  `PaperLib.Optimization.IsProxRegStationary`, `PaperLib.Optimization.strongConvexOn_proxRegObj`,
  `PaperLib.Optimization.proxRegObj_strong_convex`,
  `PaperLib.Optimization.proxRegGrad_strong_monotone`,
  `PaperLib.Optimization.proxRegStationary_unique`,
  `PaperLib.Optimization.norm_sub_le_mul_norm_proxRegGrad`,
  `PaperLib.Optimization.existsUnique_isProxRegStationary`, `PaperLib.Optimization.ahpeStopConst`,
  `PaperLib.Optimization.stopping_condition_distance_reduction`,
  `PaperLib.Optimization.satisfiesAHPEProxCond_of_norm_proxRegGrad_sub_le_zero`,
  `PaperLib.Optimization.norm_sub_proxStationary_le_one_add_mul`.
* Monteiro–Svaiter A-HPE framework and modified Lyapunov analysis:
  `PaperLib.Optimization.ahpePrevBeta`, `PaperLib.Optimization.IsAHPEParameterSeq`,
  `PaperLib.Optimization.IsAHPEIterateSeq`, `PaperLib.Optimization.norm_ahpeGradStep_sub_sq`,
  `PaperLib.Optimization.ahpe_inner_decomp`, `PaperLib.Optimization.ahpe_convexity_step`,
  `PaperLib.Optimization.ahpe_parallelogram_step`, `PaperLib.Optimization.ahpe_one_step_lyapunov`,
  `PaperLib.Optimization.ahpe_modified_one_step_lyapunov`,
  `PaperLib.Optimization.ahpe_telescoping_bound`, `PaperLib.Optimization.ahpe_thm`,
  `PaperLib.Optimization.ahpe_modified_telescoping_bound`,
  `PaperLib.Optimization.ahpe_thm_modified`,
  `PaperLib.Optimization.ahpe_thm_modified_of_hasBoundedSolutionDist`.
-/

public section

open Finset Set
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Global minimizers and ε-accuracy -/

section BasicOptimality

variable {E : Type*}

/-- A point `xStar : E` is a global minimizer of `f : E → ℝ` if `f xStar ≤ f x` for all `x : E`. -/
@[expose] def IsGlobalMinimizer (f : E → ℝ) (xStar : E) : Prop := ∀ x : E, f xStar ≤ f x

lemma isGlobalMinimizer_iff (f : E → ℝ) (xStar : E) :
    IsGlobalMinimizer f xStar ↔ ∀ x : E, f xStar ≤ f x := Iff.rfl

/-- Bridge between `IsGlobalMinimizer` and Mathlib's `IsMinOn f Set.univ xStar`. -/
theorem isGlobalMinimizer_iff_isMinOn_univ (f : E → ℝ) (xStar : E) :
    IsGlobalMinimizer f xStar ↔ IsMinOn f univ xStar :=
  ⟨fun h x _ ↦ h x, fun h x ↦ h (mem_univ x)⟩

/-- A function `f : E → ℝ` attains minimum value `fStar` if some global minimizer has value
`fStar`. -/
def HasMinimumValue (f : E → ℝ) (fStar : ℝ) : Prop :=
  ∃ xStar : E, IsGlobalMinimizer f xStar ∧ f xStar = fStar

lemma hasMinimumValue_iff (f : E → ℝ) (fStar : ℝ) :
    HasMinimumValue f fStar ↔ ∃ xStar : E, IsGlobalMinimizer f xStar ∧ f xStar = fStar := Iff.rfl

lemma HasMinimumValue.le {f : E → ℝ} {fStar : ℝ} (h : HasMinimumValue f fStar) (x : E) :
    fStar ≤ f x := by obtain ⟨xStar, hmin, rfl⟩ := h; exact hmin x

lemma HasMinimumValue.unique {f : E → ℝ} {f₁ f₂ : ℝ} (h₁ : HasMinimumValue f f₁)
    (h₂ : HasMinimumValue f f₂) : f₁ = f₂ := by
  obtain ⟨x₁, hmin₁, rfl⟩ := h₁; obtain ⟨x₂, hmin₂, rfl⟩ := h₂
  exact le_antisymm (hmin₁ x₂) (hmin₂ x₁)

/-- A point `xHat : E` is an `ε`-accurate solution for `(f, fStar)` if `0 < ε` and
`f xHat - fStar ≤ ε`. -/
def IsEpsilonAccurate (f : E → ℝ) (fStar ε : ℝ) (xHat : E) : Prop :=
  0 < ε ∧ f xHat - fStar ≤ ε

lemma isEpsilonAccurate_iff (f : E → ℝ) (fStar ε : ℝ) (xHat : E) :
    IsEpsilonAccurate f fStar ε xHat ↔ 0 < ε ∧ f xHat - fStar ≤ ε := Iff.rfl

lemma IsEpsilonAccurate.eps_pos {f : E → ℝ} {fStar ε : ℝ} {xHat : E}
    (h : IsEpsilonAccurate f fStar ε xHat) : 0 < ε := h.1

lemma IsEpsilonAccurate.sub_le {f : E → ℝ} {fStar ε : ℝ} {xHat : E}
    (h : IsEpsilonAccurate f fStar ε xHat) : f xHat - fStar ≤ ε := h.2

lemma IsEpsilonAccurate.mono {f : E → ℝ} {fStar ε₁ ε₂ : ℝ} {xHat : E}
    (h : IsEpsilonAccurate f fStar ε₁ xHat) (hε : ε₁ ≤ ε₂) :
    IsEpsilonAccurate f fStar ε₂ xHat := ⟨lt_of_lt_of_le h.1 hε, h.2.trans hε⟩

end BasicOptimality

/-! ### Bounded solution distance, p-th order oracle calls, and proximal-regularized predicates -/

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Bounded solution distance: `0 < R`, `xStar` globally minimizes `f`, and `‖x₀ - xStar‖ ≤ R`. -/
def HasBoundedSolutionDist (f : E → ℝ) (x₀ xStar : E) (R : ℝ) : Prop :=
  0 < R ∧ IsGlobalMinimizer f xStar ∧ ‖x₀ - xStar‖ ≤ R

lemma hasBoundedSolutionDist_iff (f : E → ℝ) (x₀ xStar : E) (R : ℝ) :
    HasBoundedSolutionDist f x₀ xStar R ↔
      0 < R ∧ IsGlobalMinimizer f xStar ∧ ‖x₀ - xStar‖ ≤ R := Iff.rfl

lemma HasBoundedSolutionDist.R_pos {f : E → ℝ} {x₀ xStar : E} {R : ℝ}
    (h : HasBoundedSolutionDist f x₀ xStar R) : 0 < R := h.1

lemma HasBoundedSolutionDist.isGlobalMinimizer {f : E → ℝ} {x₀ xStar : E} {R : ℝ}
    (h : HasBoundedSolutionDist f x₀ xStar R) : IsGlobalMinimizer f xStar := h.2.1

lemma HasBoundedSolutionDist.norm_sub_le {f : E → ℝ} {x₀ xStar : E} {R : ℝ}
    (h : HasBoundedSolutionDist f x₀ xStar R) : ‖x₀ - xStar‖ ≤ R := h.2.2

lemma HasBoundedSolutionDist.norm_sub_sq_le {f : E → ℝ} {x₀ xStar : E} {R : ℝ}
    (h : HasBoundedSolutionDist f x₀ xStar R) : ‖x₀ - xStar‖ ^ 2 ≤ R ^ 2 := by
  nlinarith [h.norm_sub_le, norm_nonneg (x₀ - xStar), h.R_pos]

/-- Proximal-regularized objective `A_lam(x; z) = f(x) + (1 / (2 * lam)) * ‖x - z‖ ^ 2`. -/
noncomputable def proxRegObj (f : E → ℝ) (lam : ℝ) (z x : E) : ℝ :=
  f x + (1 / (2 * lam)) * ‖x - z‖ ^ 2

lemma proxRegObj_def (f : E → ℝ) (lam : ℝ) (z x : E) :
    proxRegObj f lam z x = f x + (1 / (2 * lam)) * ‖x - z‖ ^ 2 := by rfl

@[simp, grind =] lemma proxRegObj_self (f : E → ℝ) (lam : ℝ) (z : E) :
    proxRegObj f lam z z = f z := by simp [proxRegObj]

private lemma norm_sub_le_add_norm_sub (z x xStar : E) :
    ‖z - xStar‖ ≤ ‖x - z‖ + ‖x - xStar‖ := by
  have heq : z - xStar = -(x - z) + (x - xStar) := by abel
  calc ‖z - xStar‖ = ‖-(x - z) + (x - xStar)‖ := by rw [heq]
    _ ≤ ‖-(x - z)‖ + ‖x - xStar‖ := norm_add_le _ _
    _ = ‖x - z‖ + ‖x - xStar‖ := by rw [norm_neg]

end NormedAddCommGroup

/-- Result of a single `p`-th order oracle query on a real normed space `E`: function value and
iterated Fréchet derivatives of orders `1, ..., p`. -/
@[ext]
structure HighOrderOracleCall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) where
  /-- Function value returned by the oracle. -/
  val : ℝ
  /-- Continuous multilinear derivatives of orders `1, ..., p`. -/
  derivs : (i : Fin p) → ContinuousMultilinearMap ℝ (fun _ : Fin (i.1 + 1) ↦ E) ℝ

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate the `p`-th order oracle of `f : E → ℝ` at `x : E` via `iteratedFDeriv`. -/
noncomputable def evalHighOrderOracle (f : E → ℝ) (p : ℕ) (x : E) : HighOrderOracleCall E p where
  val := f x
  derivs i := iteratedFDeriv ℝ (i.1 + 1) f x

@[simp, grind =] lemma evalHighOrderOracle_val (f : E → ℝ) (p : ℕ) (x : E) :
    (evalHighOrderOracle f p x).val = f x := by rfl

@[simp, grind =] lemma evalHighOrderOracle_derivs (f : E → ℝ) (p : ℕ) (x : E) (i : Fin p) :
    (evalHighOrderOracle f p x).derivs i = iteratedFDeriv ℝ (i.1 + 1) f x := by rfl

/-- Gradient of the proximal-regularized objective: `grad_f(x) + lam⁻¹ • (x - z)`. -/
noncomputable def proxRegGrad (grad_f : E → E) (lam : ℝ) (z x : E) : E :=
  grad_f x + lam⁻¹ • (x - z)

lemma proxRegGrad_def (grad_f : E → E) (lam : ℝ) (z x : E) :
    proxRegGrad grad_f lam z x = grad_f x + lam⁻¹ • (x - z) := by rfl

@[simp, grind =] lemma proxRegGrad_self (grad_f : E → E) (lam : ℝ) (z : E) :
    proxRegGrad grad_f lam z z = grad_f z := by simp [proxRegGrad]

/-- A-HPE relative proximal error condition:
`‖grad_f(x) + lam⁻¹ • (x - z)‖ ≤ σ * lam⁻¹ * ‖x - z‖`. -/
def SatisfiesAHPEProxCond (grad_f : E → E) (lam σ : ℝ) (z x : E) : Prop :=
  ‖proxRegGrad grad_f lam z x‖ ≤ σ * lam⁻¹ * ‖x - z‖

lemma satisfiesAHPEProxCond_iff (grad_f : E → E) (lam σ : ℝ) (z x : E) :
    SatisfiesAHPEProxCond grad_f lam σ z x ↔
      ‖proxRegGrad grad_f lam z x‖ ≤ σ * lam⁻¹ * ‖x - z‖ := Iff.rfl

lemma satisfiesAHPEProxCond_iff_norm_add_le (grad_f : E → E) (lam σ : ℝ) (z x : E) :
    SatisfiesAHPEProxCond grad_f lam σ z x ↔
      ‖grad_f x + lam⁻¹ • (x - z)‖ ≤ σ * lam⁻¹ * ‖x - z‖ := Iff.rfl

/-- Stationarity predicate for the proximal-regularized objective:
`proxRegGrad grad_f lam z xStar = 0`. -/
def IsProxRegStationary (grad_f : E → E) (lam : ℝ) (z xStar : E) : Prop :=
  proxRegGrad grad_f lam z xStar = 0

lemma isProxRegStationary_iff (grad_f : E → E) (lam : ℝ) (z xStar : E) :
    IsProxRegStationary grad_f lam z xStar ↔ proxRegGrad grad_f lam z xStar = 0 := Iff.rfl

end NormedSpace

section StopConst

/-- Stopping constant `c(σ) = (1 + σ⁻¹)⁻¹` converting proximal-minimizer distance bounds into the
A-HPE relative proximal error condition. -/
noncomputable def ahpeStopConst (σ : ℝ) : ℝ := (1 + σ⁻¹)⁻¹

lemma ahpeStopConst_def (σ : ℝ) : ahpeStopConst σ = (1 + σ⁻¹)⁻¹ := by rfl

lemma ahpeStopConst_eq_div {σ : ℝ} (hσ : 0 < σ) : ahpeStopConst σ = σ / (1 + σ) := by
  rw [ahpeStopConst_def]; have : 1 + σ ≠ 0 := by linarith
  have : σ ≠ 0 := hσ.ne'; field_simp; ring

lemma ahpeStopConst_pos {σ : ℝ} (hσ : 0 < σ) : 0 < ahpeStopConst σ := by
  rw [ahpeStopConst_eq_div hσ]; positivity

lemma ahpeStopConst_lt_one {σ : ℝ} (hσ : 0 < σ) : ahpeStopConst σ < 1 := by
  rw [ahpeStopConst_eq_div hσ, div_lt_one (by linarith)]; linarith

lemma one_sub_ahpeStopConst_eq {σ : ℝ} (hσ : 0 < σ) : 1 - ahpeStopConst σ = 1 / (1 + σ) := by
  rw [ahpeStopConst_eq_div hσ]; have : 1 + σ ≠ 0 := by linarith
  field_simp; ring

lemma one_sub_ahpeStopConst_pos {σ : ℝ} (hσ : 0 < σ) : 0 < 1 - ahpeStopConst σ := by
  rw [one_sub_ahpeStopConst_eq hσ]; positivity

lemma ahpeStopConst_div_one_sub_eq {σ : ℝ} (hσ : 0 < σ) :
    ahpeStopConst σ / (1 - ahpeStopConst σ) = σ := by
  rw [one_sub_ahpeStopConst_eq hσ, ahpeStopConst_eq_div hσ]
  have : 1 + σ ≠ 0 := by linarith
  field_simp

lemma one_div_inv_ahpeStopConst_sub_one_eq {σ : ℝ} (hσ : 0 < σ) :
    1 / ((ahpeStopConst σ)⁻¹ - 1) = σ := by
  rw [ahpeStopConst_def, inv_inv]; have : σ ≠ 0 := hσ.ne'
  field_simp; ring

end StopConst

/-! ### Proximal-regularized objective geometry on real inner product spaces -/

section ProxRegInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of `proxRegObj f lam z` at `x`: if `f` has Fréchet derivative
`innerSL ℝ (grad_f x)` at `x`, then `proxRegObj f lam z` has Fréchet derivative
`innerSL ℝ (proxRegGrad grad_f lam z x)` at `x`. -/
theorem hasFDerivAt_proxRegObj {f : E → ℝ} {grad_f : E → E} {lam : ℝ} {z x : E}
    (hf : HasFDerivAt f (innerSL ℝ (grad_f x)) x) :
    HasFDerivAt (proxRegObj f lam z) (innerSL ℝ (proxRegGrad grad_f lam z x)) x := by
  have hsq : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y - z‖ ^ 2) (innerSL ℝ (x - z)) x := by
    have hcomp := (hasFDerivAt_half_norm_sq (x - z)).comp x ((hasFDerivAt_id x).sub_const z)
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hcomp
  have hquad : HasFDerivAt (fun y : E ↦ (1 / (2 * lam)) * ‖y - z‖ ^ 2)
      (lam⁻¹ • innerSL ℝ (x - z)) x := by
    have heq : (fun y : E ↦ (1 / (2 * lam)) * ‖y - z‖ ^ 2) =
        fun y : E ↦ lam⁻¹ * ((1 / 2 : ℝ) * ‖y - z‖ ^ 2) := by ext y; ring
    rw [heq]; exact hsq.const_smul lam⁻¹
  have hsum := hf.add hquad
  have hlin : innerSL ℝ (grad_f x) + lam⁻¹ • innerSL ℝ (x - z) =
      innerSL ℝ (proxRegGrad grad_f lam z x) := by ext v; simp [proxRegGrad_def]
  rw [hlin] at hsum; exact hsum

/-- **Strong convexity of `proxRegObj`**: if `f` is convex on `Set.univ` and `0 < lam`, then
`proxRegObj f lam z` is `lam⁻¹`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_proxRegObj {f : E → ℝ} {lam : ℝ} (hf : ConvexOn ℝ univ f)
    (hlam : 0 < lam) (z : E) : StrongConvexOn univ lam⁻¹ (proxRegObj f lam z) := by
  rw [strongConvexOn_iff_convex]
  have hdecomp : (fun x : E ↦ proxRegObj f lam z x - lam⁻¹ / 2 * ‖x‖ ^ 2) =
      fun x : E ↦ f x + (-lam⁻¹ * ⟪x, z⟫_ℝ + lam⁻¹ / 2 * ‖z‖ ^ 2) := by
    ext x; rw [proxRegObj_def, norm_sub_sq_real]; have : lam ≠ 0 := hlam.ne'; field_simp; ring
  rw [hdecomp]
  have hlin : ConvexOn ℝ univ (fun x : E ↦ -lam⁻¹ * ⟪x, z⟫_ℝ) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]; linarith⟩
  exact hf.add (hlin.add (convexOn_const _ convex_univ))

/-- First-order quadratic lower bound for `proxRegObj f lam z` under first-order convexity of
`(f, grad_f)` and `0 < lam`. -/
theorem proxRegObj_strong_convex {f : E → ℝ} {grad_f : E → E} {lam : ℝ} (z : E)
    (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v) (hlam : 0 < lam) (u v : E) :
    proxRegObj f lam z u + ⟪proxRegGrad grad_f lam z u, v - u⟫_ℝ +
        (1 / (2 * lam)) * ‖v - u‖ ^ 2 ≤ proxRegObj f lam z v := by
  have hbase := hf_conv u v
  have hnorm : ‖v - z‖ ^ 2 = ‖u - z‖ ^ 2 + 2 * ⟪u - z, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
    rw [show v - z = (u - z) + (v - u) by abel, norm_add_sq_real]
  rw [proxRegObj_def, proxRegObj_def, proxRegGrad_def, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, hnorm]
  have : lam ≠ 0 := hlam.ne'
  have : (1 / (2 * lam)) * (2 * ⟪u - z, v - u⟫_ℝ) = lam⁻¹ * ⟪u - z, v - u⟫_ℝ := by field_simp
  linarith

/-- Strong monotonicity of `proxRegGrad grad_f lam z` under first-order convexity and `0 < lam`. -/
theorem proxRegGrad_strong_monotone {f : E → ℝ} {grad_f : E → E} {lam : ℝ} (z : E)
    (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v) (hlam : 0 < lam) (u v : E) :
    lam⁻¹ * ‖u - v‖ ^ 2 ≤
      ⟪proxRegGrad grad_f lam z u - proxRegGrad grad_f lam z v, u - v⟫_ℝ := by
  have h1 := proxRegObj_strong_convex z hf_conv hlam u v
  have h2 := proxRegObj_strong_convex z hf_conv hlam v u
  rw [show v - u = -(u - v) by abel, norm_neg, inner_neg_right] at h1
  have hinner : ⟪proxRegGrad grad_f lam z u - proxRegGrad grad_f lam z v, u - v⟫_ℝ =
      ⟪proxRegGrad grad_f lam z u, u - v⟫_ℝ - ⟪proxRegGrad grad_f lam z v, u - v⟫_ℝ :=
    inner_sub_left _ _ _
  have : lam ≠ 0 := hlam.ne'
  have : 1 / (2 * lam) + 1 / (2 * lam) = lam⁻¹ := by field_simp; ring
  nlinarith

/-- Quadratic growth of `proxRegObj f lam z` around a stationary point `xStar`. -/
theorem proxRegObj_add_quad_le_of_proxRegGrad_eq_zero {f : E → ℝ} {grad_f : E → E} {lam : ℝ}
    {z xStar : E} (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hlam : 0 < lam) (hmin : IsProxRegStationary grad_f lam z xStar) (x : E) :
    proxRegObj f lam z xStar + (1 / (2 * lam)) * ‖x - xStar‖ ^ 2 ≤ proxRegObj f lam z x := by
  have h := proxRegObj_strong_convex z hf_conv hlam xStar x
  rwa [(isProxRegStationary_iff _ _ _ _).mp hmin, inner_zero_left, add_zero] at h

/-- Any stationary point of `proxRegGrad grad_f lam z` minimizes `proxRegObj f lam z`. -/
theorem proxRegObj_le_of_proxRegGrad_eq_zero {f : E → ℝ} {grad_f : E → E} {lam : ℝ}
    {z xStar : E} (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hlam : 0 < lam) (hmin : IsProxRegStationary grad_f lam z xStar) (x : E) :
    proxRegObj f lam z xStar ≤ proxRegObj f lam z x := by
  have := proxRegObj_add_quad_le_of_proxRegGrad_eq_zero hf_conv hlam hmin x
  have : 0 ≤ (1 / (2 * lam)) * ‖x - xStar‖ ^ 2 := by positivity
  linarith

/-- A stationary point of `proxRegGrad grad_f lam z` globally minimizes `proxRegObj f lam z`. -/
theorem isGlobalMinimizer_proxRegObj_of_proxRegGrad_eq_zero {f : E → ℝ} {grad_f : E → E}
    {lam : ℝ} {z xStar : E} (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hlam : 0 < lam) (hmin : IsProxRegStationary grad_f lam z xStar) :
    IsGlobalMinimizer (proxRegObj f lam z) xStar :=
  fun x ↦ proxRegObj_le_of_proxRegGrad_eq_zero hf_conv hlam hmin x

/-- Uniqueness of stationary points of `proxRegGrad grad_f lam z` when `0 < lam`. -/
theorem proxRegStationary_unique {f : E → ℝ} {grad_f : E → E} {lam : ℝ} {z x₁ x₂ : E}
    (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v) (hlam : 0 < lam)
    (h₁ : IsProxRegStationary grad_f lam z x₁) (h₂ : IsProxRegStationary grad_f lam z x₂) :
    x₁ = x₂ := by
  have hmono := proxRegGrad_strong_monotone z hf_conv hlam x₁ x₂
  rw [(isProxRegStationary_iff _ _ _ _).mp h₁, (isProxRegStationary_iff _ _ _ _).mp h₂,
    sub_self, inner_zero_left] at hmono
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmono (inv_pos.mpr hlam)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₁ - x₂)]))

/-- Gradient error bound for the proximal-regularized objective:
`‖x - xStar‖ ≤ lam * ‖proxRegGrad grad_f lam z x‖`. -/
theorem norm_sub_le_mul_norm_proxRegGrad {f : E → ℝ} {grad_f : E → E} {lam : ℝ} {z xStar : E}
    (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v) (hlam : 0 < lam)
    (hmin : IsProxRegStationary grad_f lam z xStar) (x : E) :
    ‖x - xStar‖ ≤ lam * ‖proxRegGrad grad_f lam z x‖ := by
  have hmono := proxRegGrad_strong_monotone z hf_conv hlam x xStar
  rw [(isProxRegStationary_iff _ _ _ _).mp hmin, sub_zero] at hmono
  have hcs : lam⁻¹ * ‖x - xStar‖ ^ 2 ≤ ‖proxRegGrad grad_f lam z x‖ * ‖x - xStar‖ :=
    hmono.trans (real_inner_le_norm _ _)
  by_cases hx : ‖x - xStar‖ = 0
  · rw [hx]; positivity
  · have hpos : 0 < ‖x - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hmul : lam⁻¹ * ‖x - xStar‖ ≤ ‖proxRegGrad grad_f lam z x‖ :=
      le_of_mul_le_mul_right (by nlinarith) hpos
    have hscaled := mul_le_mul_of_nonneg_left hmul hlam.le
    rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at hscaled

/-- **Existence and uniqueness of the proximal-regularized minimizer** on any finite-dimensional
real inner product space: if `f : E → ℝ` is convex on `Set.univ` with gradient `grad_f` everywhere
and `0 < lam`, then for every anchor `z : E` there exists a unique `xStar : E` satisfying both
`IsProxRegStationary grad_f lam z xStar` and `IsGlobalMinimizer (proxRegObj f lam z) xStar`. -/
theorem existsUnique_isProxRegStationary [FiniteDimensional ℝ E] {f : E → ℝ} {grad_f : E → E}
    {lam : ℝ} (hf : ConvexOn ℝ univ f)
    (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (grad_f x)) x) (hlam : 0 < lam) (z : E) :
    ∃! xStar : E, IsProxRegStationary grad_f lam z xStar ∧
      IsGlobalMinimizer (proxRegObj f lam z) xStar := by
  have hsc : StrongConvexOn univ lam⁻¹ (proxRegObj f lam z) := strongConvexOn_proxRegObj hf hlam z
  have hconv : ConvexOn ℝ univ (proxRegObj f lam z) := hsc.convexOn (fun _ ↦ by positivity)
  have hAgrad : ∀ x : E, HasGradientAt (proxRegObj f lam z) (proxRegGrad grad_f lam z x) x :=
    fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_proxRegObj (hgrad x))
  obtain ⟨xStar, hmin, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn (inv_pos.mpr hlam) hsc
  have hstat : IsProxRegStationary grad_f lam z xStar :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn hconv hAgrad xStar).mp hmin
  refine ⟨xStar, ⟨hstat, (isGlobalMinimizer_iff_isMinOn_univ _ _).mpr hmin⟩, ?_⟩
  rintro y ⟨_, hymin⟩; exact huniq y ((isGlobalMinimizer_iff_isMinOn_univ _ _).mp hymin)

/-- Distance-reduction inequality connecting the gradient norm at `x` and `‖z - xStar‖` to the
A-HPE relative proximal error residual. -/
theorem stopping_condition_distance_reduction {f : E → ℝ} {grad_f : E → E} {lam σ : ℝ}
    {z xStar : E} (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hlam : 0 < lam) (hσ : 0 < σ) (hmin : IsProxRegStationary grad_f lam z xStar) (x : E) :
    (1 - ahpeStopConst σ) * ‖proxRegGrad grad_f lam z x‖ -
        ahpeStopConst σ * lam⁻¹ * ‖x - z‖ ≤
      ‖proxRegGrad grad_f lam z x‖ - ahpeStopConst σ * lam⁻¹ * ‖z - xStar‖ := by
  have hscaled : lam⁻¹ * ‖x - xStar‖ ≤ ‖proxRegGrad grad_f lam z x‖ := by
    have hmul := mul_le_mul_of_nonneg_left
      (norm_sub_le_mul_norm_proxRegGrad hf_conv hlam hmin x) (inv_nonneg.mpr hlam.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hmul
  have h1 : lam⁻¹ * ‖z - xStar‖ ≤ lam⁻¹ * ‖x - z‖ + ‖proxRegGrad grad_f lam z x‖ := by
    have := mul_le_mul_of_nonneg_left (norm_sub_le_add_norm_sub z x xStar) (inv_nonneg.mpr hlam.le)
    linarith
  have := mul_le_mul_of_nonneg_left h1 (ahpeStopConst_pos hσ).le; linarith

/-- Sufficient criterion for `SatisfiesAHPEProxCond` via `ahpeStopConst σ` and `‖z - xStar‖`. -/
theorem satisfiesAHPEProxCond_of_norm_proxRegGrad_sub_le_zero {f : E → ℝ} {grad_f : E → E}
    {lam σ : ℝ} {z xStar : E} (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hlam : 0 < lam) (hσ : 0 < σ) (hmin : IsProxRegStationary grad_f lam z xStar) {x : E}
    (hle : ‖proxRegGrad grad_f lam z x‖ - ahpeStopConst σ * lam⁻¹ * ‖z - xStar‖ ≤ 0) :
    SatisfiesAHPEProxCond grad_f lam σ z x := by
  have hred := stopping_condition_distance_reduction hf_conv hlam hσ hmin x
  have hdiv : ‖proxRegGrad grad_f lam z x‖ ≤
      (ahpeStopConst σ / (1 - ahpeStopConst σ)) * lam⁻¹ * ‖x - z‖ := by
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (one_sub_ahpeStopConst_pos hσ)]; linarith
  rwa [ahpeStopConst_div_one_sub_eq hσ] at hdiv

/-- Distance transfer from an A-HPE inexact proximal step `x` to the exact proximal stationary
point `xStar`: `‖z - xStar‖ ≤ (1 + σ) * ‖x - z‖`. -/
theorem norm_sub_proxStationary_le_one_add_mul {f : E → ℝ} {grad_f : E → E} {lam σ : ℝ}
    {z xStar : E} (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hlam : 0 < lam) (hmin : IsProxRegStationary grad_f lam z xStar) {x : E}
    (hprox : SatisfiesAHPEProxCond grad_f lam σ z x) : ‖z - xStar‖ ≤ (1 + σ) * ‖x - z‖ := by
  have htri := norm_sub_le_add_norm_sub z x xStar
  have herr := norm_sub_le_mul_norm_proxRegGrad hf_conv hlam hmin x
  have hscaled : lam * ‖proxRegGrad grad_f lam z x‖ ≤ σ * ‖x - z‖ := by
    have hmul := mul_le_mul_of_nonneg_left ((satisfiesAHPEProxCond_iff _ _ _ _ _).mp hprox) hlam.le
    have hsimp : lam * (σ * lam⁻¹ * ‖x - z‖) = σ * ‖x - z‖ := by have := hlam.ne'; field_simp
    rwa [hsimp] at hmul
  linarith

end ProxRegInnerProduct

/-! ### Monteiro–Svaiter A-HPE parameter and iterate sequences -/

section AHPEFramework

/-- Previous cumulative weight `β_{k-1}` with the convention `β_{-1} = 0`. -/
def ahpePrevBeta (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => β k

@[simp, grind =] lemma ahpePrevBeta_zero (β : ℕ → ℝ) : ahpePrevBeta β 0 = 0 := by rfl

@[simp, grind =] lemma ahpePrevBeta_succ (β : ℕ → ℝ) (k : ℕ) :
    ahpePrevBeta β (k + 1) = β k := by rfl

/-- Parameter recurrence of the Monteiro–Svaiter A-HPE framework: `β 0 = η 0`, `0 < η k`,
`β k + η (k + 1) = β (k + 1)`, `α k = η k / β k`, and `β k * lam k = (η k) ^ 2`. -/
structure IsAHPEParameterSeq (α η β lam : ℕ → ℝ) : Prop where
  /-- Initial cumulative weight `β 0 = η 0`. -/
  beta_zero : β 0 = η 0
  /-- Positivity of the step weights `η k`. -/
  eta_pos : ∀ k : ℕ, 0 < η k
  /-- Cumulative weight recurrence `β k + η (k + 1) = β (k + 1)`. -/
  beta_add_eta_succ : ∀ k : ℕ, β k + η (k + 1) = β (k + 1)
  /-- Coupling ratio `α k = η k / β k`. -/
  alpha_eq : ∀ k : ℕ, α k = η k / β k
  /-- Stepsize relation `β k * lam k = (η k) ^ 2`. -/
  beta_mul_lam : ∀ k : ℕ, β k * lam k = (η k) ^ 2

namespace IsAHPEParameterSeq

variable {α η β lam : ℕ → ℝ}

lemma beta_pos (h : IsAHPEParameterSeq α η β lam) (k : ℕ) : 0 < β k := by
  induction k with
  | zero => rw [h.beta_zero]; exact h.eta_pos 0
  | succ k ih => rw [← h.beta_add_eta_succ k]; exact add_pos ih (h.eta_pos (k + 1))

lemma lam_pos (h : IsAHPEParameterSeq α η β lam) (k : ℕ) : 0 < lam k := by
  have hmul : 0 < β k * lam k := by rw [h.beta_mul_lam k]; exact sq_pos_of_pos (h.eta_pos k)
  exact (mul_pos_iff_of_pos_left (h.beta_pos k)).mp hmul

lemma alpha_pos (h : IsAHPEParameterSeq α η β lam) (k : ℕ) : 0 < α k := by
  rw [h.alpha_eq k]; exact div_pos (h.eta_pos k) (h.beta_pos k)

lemma alpha_le_one (h : IsAHPEParameterSeq α η β lam) (k : ℕ) : α k ≤ 1 := by
  rw [h.alpha_eq k, div_le_one (h.beta_pos k)]
  cases k with
  | zero => rw [h.beta_zero]
  | succ k => linarith [h.beta_pos k, h.beta_add_eta_succ k]

lemma ahpePrevBeta_add_eta (h : IsAHPEParameterSeq α η β lam) (k : ℕ) :
    ahpePrevBeta β k + η k = β k := by
  cases k with | zero => simp [h.beta_zero] | succ j => exact h.beta_add_eta_succ j

lemma ahpePrevBeta_nonneg (h : IsAHPEParameterSeq α η β lam) (k : ℕ) :
    0 ≤ ahpePrevBeta β k := by
  cases k with | zero => simp | succ j => exact (h.beta_pos j).le

lemma eta_mul_inv_alpha (h : IsAHPEParameterSeq α η β lam) (k : ℕ) :
    η k * (α k)⁻¹ = β k := by
  rw [h.alpha_eq k]; have := (h.eta_pos k).ne'; have := (h.beta_pos k).ne'; field_simp

lemma inv_eta_mul_inv_alpha (h : IsAHPEParameterSeq α η β lam) (k : ℕ) :
    (η k)⁻¹ * (α k)⁻¹ = (lam k)⁻¹ := by
  rw [h.alpha_eq k]; have := (h.eta_pos k).ne'; have := (h.beta_pos k).ne'
  have := (h.lam_pos k).ne'; have := h.beta_mul_lam k; field_simp; linarith

lemma eta_sq_mul_inv_lam_sq (h : IsAHPEParameterSeq α η β lam) (k : ℕ) :
    (η k) ^ 2 * (lam k)⁻¹ ^ 2 = (α k)⁻¹ ^ 2 := by
  have hη : η k ≠ 0 := (h.eta_pos k).ne'
  calc (η k) ^ 2 * (lam k)⁻¹ ^ 2 = (η k * (lam k)⁻¹) ^ 2 := by ring
    _ = (η k * ((η k)⁻¹ * (α k)⁻¹)) ^ 2 := by rw [h.inv_eta_mul_inv_alpha k]
    _ = (α k)⁻¹ ^ 2 := by field_simp

end IsAHPEParameterSeq

section Iterates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterate recurrence of the Monteiro–Svaiter A-HPE framework over `k ∈ ℕ`:
`xf 0 = x 0`, `xg k = α k • x k + (1 - α k) • xf k`, `SatisfiesAHPEProxCond` at
`(xg k, xf (k + 1))`, and `x (k + 1) = x k - η k • grad_f (xf (k + 1))`. -/
structure IsAHPEIterateSeq (grad_f : E → E) (σ : ℝ) (α η lam : ℕ → ℝ) (x xf xg : ℕ → E) :
    Prop where
  /-- Initialization `xf 0 = x 0`. -/
  xf_zero : xf 0 = x 0
  /-- Extragradient coupling `xg k = α k • x k + (1 - α k) • xf k`. -/
  xg_eq : ∀ k : ℕ, xg k = α k • x k + (1 - α k) • xf k
  /-- Relative proximal error condition at each step `k`. -/
  prox_cond : ∀ k : ℕ, SatisfiesAHPEProxCond grad_f (lam k) σ (xg k) (xf (k + 1))
  /-- Gradient step update `x (k + 1) = x k - η k • grad_f (xf (k + 1))`. -/
  x_succ : ∀ k : ℕ, x (k + 1) = x k - η k • grad_f (xf (k + 1))

namespace IsAHPEIterateSeq

variable {grad_f : E → E} {σ : ℝ} {α η lam : ℕ → ℝ} {x xf xg : ℕ → E}

/-- Express `x k` in terms of `xg k` and `xf k` when `α k ≠ 0`. -/
lemma xk_eq_inv_alpha_xg_sub (h : IsAHPEIterateSeq grad_f σ α η lam x xf xg) {k : ℕ}
    (hα : α k ≠ 0) : x k = (α k)⁻¹ • xg k - ((α k)⁻¹ * (1 - α k)) • xf k := by
  have h1 : (α k)⁻¹ • xg k = x k + ((α k)⁻¹ * (1 - α k)) • xf k := by
    rw [h.xg_eq k, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]
  rw [h1, add_sub_cancel_right]

end IsAHPEIterateSeq

end Iterates

/-! ### Lyapunov chain and telescoping A-HPE bounds -/

private lemma ahpe_sum_lyapunov {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (β : ℕ → ℝ)
    (x xf : ℕ → E) (xStar : E) (c : ℝ) (d : ℕ → ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hstep : ∀ k : ℕ, ‖x (k + 1) - xStar‖ ^ 2 + 2 * β k * (f (xf (k + 1)) - f xStar) + c * d k ≤
      ‖x k - xStar‖ ^ 2 + 2 * ahpePrevBeta β k * (f (xf k) - f xStar)) :
    ‖x K - xStar‖ ^ 2 + 2 * β (K - 1) * (f (xf K) - f xStar) +
        c * ∑ k ∈ Finset.range K, d k ≤ ‖x 0 - xStar‖ ^ 2 := by
  let Φ : ℕ → ℝ := fun k ↦ ‖x k - xStar‖ ^ 2 + 2 * ahpePrevBeta β k * (f (xf k) - f xStar)
  have hsum : ∑ k ∈ Finset.range K, ((Φ (k + 1) - Φ k) + c * d k) ≤
      ∑ _k ∈ Finset.range K, (0 : ℝ) :=
    Finset.sum_le_sum fun k _ ↦ by dsimp [Φ]; rw [ahpePrevBeta_succ]; linarith [hstep k]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub Φ K, ← Finset.mul_sum,
    Finset.sum_const_zero] at hsum
  cases K with
  | zero => omega
  | succ m =>
    dsimp [Φ] at hsum
    simp only [ahpePrevBeta_zero, ahpePrevBeta_succ, mul_zero, zero_mul, add_zero,
      Nat.add_sub_cancel] at hsum ⊢
    linarith

section AHPELyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Norm-squared expansion of a single gradient step `x - η • g` around `xStar`. -/
theorem norm_ahpeGradStep_sub_sq (x xStar g : E) (η : ℝ) :
    ‖(x - η • g) - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * η * ⟪g, x - xStar⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
  rw [show (x - η • g) - xStar = (x - xStar) - η • g by abel, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right, real_inner_comm (x - xStar) g]; ring

/-- Inner-product decomposition for the A-HPE coupling `xg = α • x + (1 - α) • xf` with
`α = η / β`. -/
theorem ahpe_inner_decomp {α η β : ℝ} (hη : 0 < η) (hβ : 0 < β) (hα : α = η / β)
    {x xf xg xfNext xStar g : E} (hxg : xg = α • x + (1 - α) • xf) :
    -2 * η * ⟪g, x - xStar⟫_ℝ = 2 * (β - η) * ⟪g, xf - xfNext⟫_ℝ +
        2 * η * ⟪g, xStar - xfNext⟫_ℝ - 2 * β * ⟪g, xg - xfNext⟫_ℝ := by
  have hβ0 : β ≠ 0 := hβ.ne'
  have hβ_xg : β • xg = η • x + (β - η) • xf := by
    rw [hxg, smul_add, smul_smul, smul_smul, hα,
      show β * (η / β) = η by field_simp, show β * (1 - η / β) = β - η by field_simp]
  have hcomb : η • (x - xStar) =
      β • (xg - xfNext) - (β - η) • (xf - xfNext) - η • (xStar - xfNext) := by
    have hzero : (-β + (β - η) + η) • xfNext = 0 := by
      rw [show -β + (β - η) + η = 0 by ring, zero_smul]
    calc η • (x - xStar) = η • x - η • xStar := smul_sub _ _ _
      _ = (β • xg - (β - η) • xf) - η • xStar := by rw [hβ_xg, add_sub_cancel_right]
      _ = (β • xg - β • xfNext) - ((β - η) • xf - (β - η) • xfNext) -
            (η • xStar - η • xfNext) := by
          have hadd : (β • xg - β • xfNext) - ((β - η) • xf - (β - η) • xfNext) -
              (η • xStar - η • xfNext) =
            (β • xg - (β - η) • xf) - η • xStar + (-β + (β - η) + η) • xfNext := by
            rw [add_smul, add_smul, neg_smul]; abel
          rw [hadd, hzero, add_zero]
      _ = β • (xg - xfNext) - (β - η) • (xf - xfNext) - η • (xStar - xfNext) := by
          rw [smul_sub, smul_sub, smul_sub]
  have hinner : η * ⟪g, x - xStar⟫_ℝ =
      β * ⟪g, xg - xfNext⟫_ℝ - (β - η) * ⟪g, xf - xfNext⟫_ℝ - η * ⟪g, xStar - xfNext⟫_ℝ := by
    rw [← inner_smul_right, hcomb]; simp only [inner_sub_right, inner_smul_right]
  linarith

/-- Convexity step in the A-HPE Lyapunov derivation, keeping the exact factor `2` on the
telescoping objective-gap terms `2 * β_k * (f(x_f^{k+1}) - f(x*))` and
`2 * β_{k-1} * (f(x_f^k) - f(x*))`. -/
theorem ahpe_convexity_step {f : E → ℝ} {grad_f : E → E} {βPrev η β : ℝ}
    {xf xfNext xStar : E} (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hβPrev : 0 ≤ βPrev) (hη : 0 < η) (hβ_eq : βPrev + η = β) :
    2 * (β - η) * ⟪grad_f xfNext, xf - xfNext⟫_ℝ + 2 * η * ⟪grad_f xfNext, xStar - xfNext⟫_ℝ ≤
      -2 * β * (f xfNext - f xStar) + 2 * βPrev * (f xf - f xStar) := by
  have hm1 := mul_le_mul_of_nonneg_left
    (show ⟪grad_f xfNext, xf - xfNext⟫_ℝ ≤ f xf - f xfNext by linarith [hf_conv xfNext xf])
    (show 0 ≤ 2 * βPrev by linarith)
  have hm2 := mul_le_mul_of_nonneg_left
    (show ⟪grad_f xfNext, xStar - xfNext⟫_ℝ ≤ f xStar - f xfNext by linarith [hf_conv xfNext xStar])
    (show 0 ≤ 2 * η by linarith)
  have halg : 2 * βPrev * (f xf - f xfNext) + 2 * η * (f xStar - f xfNext) =
      -2 * β * (f xfNext - f xStar) + 2 * βPrev * (f xf - f xStar) := by rw [← hβ_eq]; ring
  rw [show β - η = βPrev by linarith]; linarith

/-- Parallelogram completion identity converting `-2 * β * ⟪g, xg - xfNext⟫ + η^2 * ‖g‖^2` into
the squared proximal residual minus `α⁻¹^2 * ‖xfNext - xg‖^2`. -/
theorem ahpe_parallelogram_step {α η β lam : ℝ} (hη : 0 < η) (hβ : 0 < β) (hlam : 0 < lam)
    (hα : α = η / β) (hbl : β * lam = η ^ 2) (g xg xfNext : E) :
    -2 * β * ⟪g, xg - xfNext⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 =
      η ^ 2 * ‖g + lam⁻¹ • (xfNext - xg)‖ ^ 2 - α⁻¹ ^ 2 * ‖xfNext - xg‖ ^ 2 := by
  have hη0 : η ≠ 0 := hη.ne'; have hβ0 : β ≠ 0 := hβ.ne'; have hlam0 : lam ≠ 0 := hlam.ne'
  rw [show xg - xfNext = -(xfNext - xg) by abel, inner_neg_right, norm_add_sq_real, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_pow, inner_smul_right]
  have hcoef1 : η ^ 2 * (2 * (lam⁻¹ * ⟪g, xfNext - xg⟫_ℝ)) = 2 * β * ⟪g, xfNext - xg⟫_ℝ := by
    have hdiv : η ^ 2 * lam⁻¹ = β := by field_simp; linarith
    calc η ^ 2 * (2 * (lam⁻¹ * ⟪g, xfNext - xg⟫_ℝ)) =
          2 * (η ^ 2 * lam⁻¹) * ⟪g, xfNext - xg⟫_ℝ := by ring
      _ = 2 * β * ⟪g, xfNext - xg⟫_ℝ := by rw [hdiv]
  have hcoef2 : η ^ 2 * (lam⁻¹) ^ 2 = α⁻¹ ^ 2 := by
    rw [hα, show η ^ 2 * (lam⁻¹) ^ 2 = (β / η) ^ 2 by field_simp; nlinarith]; field_simp
  nlinarith

/-- **One-step A-HPE Lyapunov inequality** with exact factor `2` on the objective gap terms:
`‖x_{k+1} - x*‖^2 + 2 β_k (f(xf_{k+1}) - f(x*)) + (1 - σ^2) α_k⁻¹^2 ‖xf_{k+1} - xg_k‖^2`
`≤ ‖x_k - x*‖^2 + 2 β_{k-1} (f(xf_k) - f(x*))`. -/
theorem ahpe_one_step_lyapunov {f : E → ℝ} {grad_f : E → E} {σ : ℝ} {α η β lam : ℕ → ℝ}
    {x xf xg : ℕ → E} (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hparam : IsAHPEParameterSeq α η β lam) (hiter : IsAHPEIterateSeq grad_f σ α η lam x xf xg)
    (xStar : E) (k : ℕ) :
    ‖x (k + 1) - xStar‖ ^ 2 + 2 * β k * (f (xf (k + 1)) - f xStar) +
        (1 - σ ^ 2) * (α k)⁻¹ ^ 2 * ‖xf (k + 1) - xg k‖ ^ 2 ≤
      ‖x k - xStar‖ ^ 2 + 2 * ahpePrevBeta β k * (f (xf k) - f xStar) := by
  have hexp := norm_ahpeGradStep_sub_sq (x k) xStar (grad_f (xf (k + 1))) (η k)
  rw [← hiter.x_succ k] at hexp
  have hdecomp := ahpe_inner_decomp (hparam.eta_pos k) (hparam.beta_pos k) (hparam.alpha_eq k)
    (xfNext := xf (k + 1)) (xStar := xStar) (g := grad_f (xf (k + 1))) (hiter.xg_eq k)
  have hconv := ahpe_convexity_step hf_conv (hparam.ahpePrevBeta_nonneg k) (hparam.eta_pos k)
    (hparam.ahpePrevBeta_add_eta k) (xf := xf k) (xfNext := xf (k + 1)) (xStar := xStar)
  have hpara := ahpe_parallelogram_step (hparam.eta_pos k) (hparam.beta_pos k)
    (hparam.lam_pos k) (hparam.alpha_eq k) (hparam.beta_mul_lam k)
    (grad_f (xf (k + 1))) (xg k) (xf (k + 1))
  have hprox : ‖grad_f (xf (k + 1)) + (lam k)⁻¹ • (xf (k + 1) - xg k)‖ ≤
      σ * (lam k)⁻¹ * ‖xf (k + 1) - xg k‖ :=
    (satisfiesAHPEProxCond_iff_norm_add_le _ _ _ _ _).mp (hiter.prox_cond k)
  have hprox_sq : ‖grad_f (xf (k + 1)) + (lam k)⁻¹ • (xf (k + 1) - xg k)‖ ^ 2 ≤
      σ ^ 2 * (lam k)⁻¹ ^ 2 * ‖xf (k + 1) - xg k‖ ^ 2 := by
    have : 0 ≤ ‖grad_f (xf (k + 1)) + (lam k)⁻¹ • (xf (k + 1) - xg k)‖ := norm_nonneg _
    nlinarith
  have hscaled : (η k) ^ 2 * ‖grad_f (xf (k + 1)) + (lam k)⁻¹ • (xf (k + 1) - xg k)‖ ^ 2 ≤
      σ ^ 2 * (α k)⁻¹ ^ 2 * ‖xf (k + 1) - xg k‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hprox_sq (sq_nonneg (η k))
    have hrew : (η k) ^ 2 * (σ ^ 2 * (lam k)⁻¹ ^ 2 * ‖xf (k + 1) - xg k‖ ^ 2) =
        σ ^ 2 * ((η k) ^ 2 * (lam k)⁻¹ ^ 2) * ‖xf (k + 1) - xg k‖ ^ 2 := by ring
    rwa [hrew, hparam.eta_sq_mul_inv_lam_sq k] at hmul
  linarith

/-- **Modified one-step A-HPE Lyapunov inequality** replacing `‖xf (k + 1) - xg k‖^2` with the
exact proximal stationary point distance `‖xg k - xStarProx‖^2`. -/
theorem ahpe_modified_one_step_lyapunov {f : E → ℝ} {grad_f : E → E} {σ : ℝ}
    {α η β lam : ℕ → ℝ} {x xf xg : ℕ → E}
    (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hparam : IsAHPEParameterSeq α η β lam) (hiter : IsAHPEIterateSeq grad_f σ α η lam x xf xg)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (xStar : E) {xStarProx : E} {k : ℕ}
    (hprox_min : IsProxRegStationary grad_f (lam k) (xg k) xStarProx) :
    ‖x (k + 1) - xStar‖ ^ 2 + 2 * β k * (f (xf (k + 1)) - f xStar) +
        ((1 - σ) / (1 + σ)) * (α k)⁻¹ ^ 2 * ‖xg k - xStarProx‖ ^ 2 ≤
      ‖x k - xStar‖ ^ 2 + 2 * ahpePrevBeta β k * (f (xf k) - f xStar) := by
  have hbase := ahpe_one_step_lyapunov hf_conv hparam hiter xStar k
  have hdist := norm_sub_proxStationary_le_one_add_mul hf_conv (hparam.lam_pos k) hprox_min
    (hiter.prox_cond k)
  have hdist_sq : ‖xg k - xStarProx‖ ^ 2 ≤ (1 + σ) ^ 2 * ‖xf (k + 1) - xg k‖ ^ 2 := by
    have : 0 ≤ ‖xg k - xStarProx‖ := norm_nonneg _; nlinarith
  have h1σ : 0 < 1 + σ := by linarith
  have hratio : ((1 - σ) / (1 + σ)) * ‖xg k - xStarProx‖ ^ 2 ≤
      (1 - σ ^ 2) * ‖xf (k + 1) - xg k‖ ^ 2 := by
    have hfac : 0 ≤ (1 - σ) / (1 + σ) := div_nonneg (by linarith) h1σ.le
    have hmul := mul_le_mul_of_nonneg_left hdist_sq hfac
    have hsimp : ((1 - σ) / (1 + σ)) * ((1 + σ) ^ 2 * ‖xf (k + 1) - xg k‖ ^ 2) =
        (1 - σ ^ 2) * ‖xf (k + 1) - xg k‖ ^ 2 := by have := h1σ.ne'; field_simp; ring
    rwa [hsimp] at hmul
  have := mul_le_mul_of_nonneg_left hratio (sq_nonneg (α k)⁻¹)
  linarith

/-- Telescoping form of the standard Monteiro–Svaiter A-HPE Lyapunov inequality for `1 ≤ K`. -/
theorem ahpe_telescoping_bound {f : E → ℝ} {grad_f : E → E} {σ : ℝ} {α η β lam : ℕ → ℝ}
    {x xf xg : ℕ → E} (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hparam : IsAHPEParameterSeq α η β lam) (hiter : IsAHPEIterateSeq grad_f σ α η lam x xf xg)
    (xStar : E) {K : ℕ} (hK : 1 ≤ K) :
    ‖x K - xStar‖ ^ 2 + 2 * β (K - 1) * (f (xf K) - f xStar) +
        (1 - σ ^ 2) * ∑ k ∈ Finset.range K, (α k)⁻¹ ^ 2 * ‖xf (k + 1) - xg k‖ ^ 2 ≤
      ‖x 0 - xStar‖ ^ 2 :=
  ahpe_sum_lyapunov f β x xf xStar (1 - σ ^ 2) (fun k ↦ (α k)⁻¹ ^ 2 * ‖xf (k + 1) - xg k‖ ^ 2)
    K hK fun k ↦ by linarith [ahpe_one_step_lyapunov hf_conv hparam hiter xStar k]

/-- **Monteiro–Svaiter A-HPE convergence theorem**: for `1 ≤ K` and `‖x 0 - xStar‖ ≤ R`,
`2 * β (K - 1) * (f (xf K) - f xStar) +`
`(1 - σ^2) * ∑ k ∈ range K, (α k)⁻¹^2 * ‖xf (k + 1) - xg k‖^2 ≤ R^2`. -/
theorem ahpe_thm {f : E → ℝ} {grad_f : E → E} {σ R : ℝ} {α η β lam : ℕ → ℝ} {x xf xg : ℕ → E}
    (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hparam : IsAHPEParameterSeq α η β lam) (hiter : IsAHPEIterateSeq grad_f σ α η lam x xf xg)
    {xStar : E} (hR : ‖x 0 - xStar‖ ≤ R) (hRpos : 0 ≤ R) {K : ℕ} (hK : 1 ≤ K) :
    2 * β (K - 1) * (f (xf K) - f xStar) +
        (1 - σ ^ 2) * ∑ k ∈ Finset.range K, (α k)⁻¹ ^ 2 * ‖xf (k + 1) - xg k‖ ^ 2 ≤ R ^ 2 := by
  have htel := ahpe_telescoping_bound hf_conv hparam hiter xStar hK
  have : ‖x 0 - xStar‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x 0 - xStar)]
  have : 0 ≤ ‖x K - xStar‖ ^ 2 := sq_nonneg _; linarith

/-- Telescoping form of the modified A-HPE Lyapunov inequality for `1 ≤ K`. -/
theorem ahpe_modified_telescoping_bound {f : E → ℝ} {grad_f : E → E} {σ : ℝ}
    {α η β lam : ℕ → ℝ} {x xf xg xStarProx : ℕ → E}
    (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hparam : IsAHPEParameterSeq α η β lam) (hiter : IsAHPEIterateSeq grad_f σ α η lam x xf xg)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hprox_min : ∀ k : ℕ, IsProxRegStationary grad_f (lam k) (xg k) (xStarProx k))
    (xStar : E) {K : ℕ} (hK : 1 ≤ K) :
    ‖x K - xStar‖ ^ 2 + 2 * β (K - 1) * (f (xf K) - f xStar) +
        ((1 - σ) / (1 + σ)) * ∑ k ∈ Finset.range K, (α k)⁻¹ ^ 2 * ‖xg k - xStarProx k‖ ^ 2 ≤
      ‖x 0 - xStar‖ ^ 2 :=
  ahpe_sum_lyapunov f β x xf xStar ((1 - σ) / (1 + σ))
    (fun k ↦ (α k)⁻¹ ^ 2 * ‖xg k - xStarProx k‖ ^ 2) K hK fun k ↦ by
      linarith [ahpe_modified_one_step_lyapunov hf_conv hparam hiter hσ0 hσ1 xStar (hprox_min k)]

/-- **Modified A-HPE convergence theorem**: for `1 ≤ K`, `0 ≤ σ ≤ 1`, and `‖x 0 - xStar‖ ≤ R`,
`2 * β (K - 1) * (f (xf K) - f xStar) +`
`((1 - σ) / (1 + σ)) * ∑ k ∈ range K, (α k)⁻¹^2 * ‖xg k - xStarProx k‖^2 ≤ R^2`. -/
theorem ahpe_thm_modified {f : E → ℝ} {grad_f : E → E} {σ R : ℝ} {α η β lam : ℕ → ℝ}
    {x xf xg xStarProx : ℕ → E} (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hparam : IsAHPEParameterSeq α η β lam) (hiter : IsAHPEIterateSeq grad_f σ α η lam x xf xg)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hprox_min : ∀ k : ℕ, IsProxRegStationary grad_f (lam k) (xg k) (xStarProx k))
    {xStar : E} (hR : ‖x 0 - xStar‖ ≤ R) (hRpos : 0 ≤ R) {K : ℕ} (hK : 1 ≤ K) :
    2 * β (K - 1) * (f (xf K) - f xStar) +
        ((1 - σ) / (1 + σ)) * ∑ k ∈ Finset.range K, (α k)⁻¹ ^ 2 * ‖xg k - xStarProx k‖ ^ 2 ≤
      R ^ 2 := by
  have htel := ahpe_modified_telescoping_bound hf_conv hparam hiter hσ0 hσ1 hprox_min xStar hK
  have : ‖x 0 - xStar‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x 0 - xStar)]
  have : 0 ≤ ‖x K - xStar‖ ^ 2 := sq_nonneg _; linarith

/-- Variant of `ahpe_thm_modified` packaged directly with `HasBoundedSolutionDist`. -/
theorem ahpe_thm_modified_of_hasBoundedSolutionDist {f : E → ℝ} {grad_f : E → E} {σ R : ℝ}
    {α η β lam : ℕ → ℝ} {x xf xg xStarProx : ℕ → E}
    (hf_conv : ∀ u v : E, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v)
    (hparam : IsAHPEParameterSeq α η β lam) (hiter : IsAHPEIterateSeq grad_f σ α η lam x xf xg)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hprox_min : ∀ k : ℕ, IsProxRegStationary grad_f (lam k) (xg k) (xStarProx k))
    {xStar : E} (hdist : HasBoundedSolutionDist f (x 0) xStar R) {K : ℕ} (hK : 1 ≤ K) :
    2 * β (K - 1) * (f (xf K) - f xStar) +
        ((1 - σ) / (1 + σ)) * ∑ k ∈ Finset.range K, (α k)⁻¹ ^ 2 * ‖xg k - xStarProx k‖ ^ 2 ≤
      R ^ 2 :=
  ahpe_thm_modified hf_conv hparam hiter hσ0 hσ1 hprox_min hdist.norm_sub_le hdist.R_pos.le hK

end AHPELyapunov

end AHPEFramework

/-! ### Joint non-vacuity check -/

example :
    ∃ (f : ℝ → ℝ) (grad_f : ℝ → ℝ) (σ R : ℝ) (α η β lam : ℕ → ℝ)
      (x xf xg xStarProx : ℕ → ℝ) (xStar : ℝ),
      0 < σ ∧ σ < 1 ∧ x 0 ≠ xStar ∧
        IsAHPEParameterSeq α η β lam ∧
        IsAHPEIterateSeq grad_f σ α η lam x xf xg ∧
        (∀ k : ℕ, IsProxRegStationary grad_f (lam k) (xg k) (xStarProx k)) ∧
        HasBoundedSolutionDist f (x 0) xStar R ∧
        ∀ K : ℕ, 1 ≤ K →
          2 * β (K - 1) * (f (xf K) - f xStar) +
            ((1 - σ) / (1 + σ)) *
              ∑ k ∈ Finset.range K, (α k)⁻¹ ^ 2 * ‖xg k - xStarProx k‖ ^ 2 ≤ R ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
  let grad_f : ℝ → ℝ := fun t ↦ t
  let σ : ℝ := 1 / 2
  let R : ℝ := 1
  let η : ℕ → ℝ := fun _ ↦ 1
  let β : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let α : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let lam : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let state : ℕ → ℝ × ℝ := Nat.rec (1, 1) fun k prev ↦
    let xg_k := α k * prev.fst + (1 - α k) * prev.snd
    let xf_next := (((k : ℝ) + 1) / ((k : ℝ) + 2)) * xg_k
    (prev.fst - η k * grad_f xf_next, xf_next)
  let x : ℕ → ℝ := fun k ↦ (state k).fst
  let xf : ℕ → ℝ := fun k ↦ (state k).snd
  let xg : ℕ → ℝ := fun k ↦ α k • x k + (1 - α k) • xf k
  let xStarProx : ℕ → ℝ := fun k ↦ xf (k + 1)
  have hf_conv : ∀ u v : ℝ, f u + ⟪grad_f u, v - u⟫_ℝ ≤ f v := fun u v ↦ by
    simp only [f, grad_f, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (v - u)]
  have hparam : IsAHPEParameterSeq α η β lam := by
    refine ⟨by norm_num [β, η], fun _ ↦ zero_lt_one, fun k ↦ by dsimp [β, η]; push_cast; ring,
      fun k ↦ by simp [α, β, η], fun k ↦ ?_⟩
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp [β, lam, η]; rw [mul_inv_cancel₀ hpos.ne', one_pow]
  have hprox_min : ∀ k : ℕ, IsProxRegStationary grad_f (lam k) (xg k) (xStarProx k) := by
    intro k
    rw [isProxRegStationary_iff, proxRegGrad_def]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    change ((((k : ℝ) + 1) / ((k : ℝ) + 2)) * xg k) +
        (((k : ℝ) + 1)⁻¹)⁻¹ * ((((k : ℝ) + 1) / ((k : ℝ) + 2)) * xg k - xg k) = 0
    rw [inv_inv]; field_simp; ring
  have hiter : IsAHPEIterateSeq grad_f σ α η lam x xf xg := by
    refine ⟨rfl, fun _ ↦ rfl, fun k ↦ ?_, fun _ ↦ rfl⟩
    rw [satisfiesAHPEProxCond_iff,
      show proxRegGrad grad_f (lam k) (xg k) (xf (k + 1)) = 0 from
        (isProxRegStationary_iff _ _ _ _).mp (hprox_min k),
      norm_zero]
    have hσ0 : (0 : ℝ) ≤ σ := by norm_num [σ]
    have hlam0 := (hparam.lam_pos k).le
    positivity
  have hdist : HasBoundedSolutionDist f (x 0) 0 R :=
    ⟨zero_lt_one, fun u ↦ by simp only [f]; norm_num; positivity, by simp [x, state, R]⟩
  exact ⟨f, grad_f, σ, R, α, η, β, lam, x, xf, xg, xStarProx, 0,
    by norm_num [σ], by norm_num [σ], by simp [x, state], hparam, hiter, hprox_min, hdist,
    fun K hK ↦ ahpe_thm_modified_of_hasBoundedSolutionDist hf_conv hparam hiter
      (by norm_num [σ]) (by norm_num [σ]) hprox_min hdist hK⟩

end PaperLib.Optimization
