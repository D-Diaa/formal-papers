module

public import PaperLib.Analysis.Spectral.SteepestDescentWeylCore.FokasItsKitaev
public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Airy Model Riemann--Hilbert Parametrix, Small-Norm Stability, and Soft-Edge Universality

Rotated Airy solutions, constant Wronskians, the four-sector $2 \times 2$ Airy model
Riemann--Hilbert matrix $\Psi_{\mathrm{Ai}}$, Banach-space small-norm Neumann inversion,
local Airy parametrix conjugation of the Fokas--Its--Kitaev kernel, and locally uniform
convergence of soft-edge rescaled correlation kernels to the Dyson Airy kernel, proved
unconditionally under standard Lean axioms.

## Main declarations
* `airyOmega`, `airyOmega_cube`, `airyOmega_ne_one`, `airyOmega_sub_sq`.
* `airySol₀`, `airySol₁`, `airySol₂`, `differentiable_airySol₀`, `differentiable_airySol₁`,
  `differentiable_airySol₂`, `deriv_airySol₁`, `deriv_airySol₂`, `deriv_deriv_airySol₀`,
  `deriv_deriv_airySol₁`, `deriv_deriv_airySol₂`,
  `airySol₀_add_airySol₁_add_airySol₂_eq_zero`,
  `deriv_airySol₀_add_deriv_airySol₁_add_deriv_airySol₂_eq_zero`,
  `airyWronskian_airySol₀_airySol₂`.
* `airyPsiI`, `airyPsiII`, `airyPsiIII`, `airyPsiIV`, `differentiable_airyPsiI`,
  `differentiable_airyPsiII`, `differentiable_airyPsiIII`, `differentiable_airyPsiIV`,
  `det_airyPsiI`, `det_airyPsiII`, `det_airyPsiIII`, `det_airyPsiIV`,
  `airyPsiIV_inv_mul_airyPsiI`, `airyPsiII_inv_mul_airyPsiI`,
  `airyPsiIII_inv_mul_airyPsiII`, `airyPsiIV_inv_mul_airyPsiIII`,
  `airyPsiI_inv_mul_entry10`, `airyPsiI_inv_mul_div_eq_airyKernel`,
  `airyPsiIV_inv_mul_entry10`.
* `exists_smallNorm_neumann_solution`, `tendsto_smallNorm_neumann_solution_one`.
* `localAiryParametrix`, `det_localAiryParametrix`, `weightedKernel_eq_airyParametrix_ratio`,
  `tendstoUniformlyOn_softEdge_airyKernel_of_parametrix`,
  `tendstoUniformlyOn_re_softEdge_airyKernel_of_parametrix`.
* `airyParametrix_softEdge_witness`, `not_det_one_misnormalized_airyPsi_witness`.
-/

public section
noncomputable section

open Complex Filter Finset Matrix ProbabilityTheory Set Topology
open scoped BigOperators Matrix Topology

namespace RiemannHilbert

/-! ### Part 1: Rotated Airy Solutions and Exact Constant Wronskians -/

/-- The primitive cube root of unity `ω = exp (2πi / 3)`. -/
def airyOmega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

/-- Definitional unfolding of `RiemannHilbert.airyOmega`. -/
theorem airyOmega_def :
    airyOmega = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) := by rfl

/-- The cube of `airyOmega` equals `1`. -/
@[simp] theorem airyOmega_cube : airyOmega ^ 3 = 1 := by
  rw [airyOmega_def, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 3) =
      2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma airyOmega_eq_cos_add_sin :
    airyOmega = (-(1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [airyOmega_def]
  have harg : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsub : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [hsub, Real.cos_pi_sub, Real.cos_pi_div_three, Real.sin_pi_sub, Real.sin_pi_div_three]
  push_cast; ring

/-- `airyOmega` is not equal to `1`. -/
theorem airyOmega_ne_one : airyOmega ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [airyOmega_eq_cos_add_sin] at hre
  simp at hre
  norm_num at hre

/-- The difference `ω - ω^2` equals `√3 * I`. -/
theorem airyOmega_sub_sq : airyOmega - airyOmega ^ 2 = (Real.sqrt 3 : ℂ) * Complex.I := by
  rw [airyOmega_eq_cos_add_sin]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  push_cast
  ring_nf
  rw [Complex.I_sq, hsq]
  ring

/-- The unrotated Airy solution `y₀(ζ) = Ai(ζ)`. -/
def airySol₀ (ζ : ℂ) : ℂ := TauCeti.airyAi ζ

/-- The rotated Airy solution `y₁(ζ) = ω * Ai(ω * ζ)`. -/
def airySol₁ (ζ : ℂ) : ℂ := airyOmega * TauCeti.airyAi (airyOmega * ζ)

/-- The doubly rotated Airy solution `y₂(ζ) = ω^2 * Ai(ω^2 * ζ)`. -/
def airySol₂ (ζ : ℂ) : ℂ := airyOmega ^ 2 * TauCeti.airyAi (airyOmega ^ 2 * ζ)

/-- Definitional unfolding of `RiemannHilbert.airySol₀`. -/
theorem airySol₀_def : airySol₀ = fun ζ ↦ TauCeti.airyAi ζ := by rfl

/-- Pointwise evaluation of `RiemannHilbert.airySol₀`. -/
@[simp, grind =] theorem airySol₀_apply (ζ : ℂ) : airySol₀ ζ = TauCeti.airyAi ζ := by rfl

/-- Definitional unfolding of `RiemannHilbert.airySol₁`. -/
theorem airySol₁_def : airySol₁ = fun ζ ↦ airyOmega * TauCeti.airyAi (airyOmega * ζ) := by rfl

/-- Pointwise evaluation of `RiemannHilbert.airySol₁`. -/
@[simp, grind =] theorem airySol₁_apply (ζ : ℂ) :
    airySol₁ ζ = airyOmega * TauCeti.airyAi (airyOmega * ζ) := by rfl

/-- Definitional unfolding of `RiemannHilbert.airySol₂`. -/
theorem airySol₂_def :
    airySol₂ = fun ζ ↦ airyOmega ^ 2 * TauCeti.airyAi (airyOmega ^ 2 * ζ) := by rfl

/-- Pointwise evaluation of `RiemannHilbert.airySol₂`. -/
@[simp, grind =] theorem airySol₂_apply (ζ : ℂ) :
    airySol₂ ζ = airyOmega ^ 2 * TauCeti.airyAi (airyOmega ^ 2 * ζ) := by rfl

/-- `airySol₀` is entire. -/
theorem differentiable_airySol₀ : Differentiable ℂ airySol₀ := by
  simpa [airySol₀_def] using TauCeti.differentiable_airyAi

/-- `airySol₁` is entire. -/
theorem differentiable_airySol₁ : Differentiable ℂ airySol₁ := by
  rw [airySol₁_def]
  exact (TauCeti.differentiable_airyAi.comp (differentiable_id.const_mul airyOmega)).const_mul _

/-- `airySol₂` is entire. -/
theorem differentiable_airySol₂ : Differentiable ℂ airySol₂ := by
  rw [airySol₂_def]
  exact (TauCeti.differentiable_airyAi.comp
    (differentiable_id.const_mul (airyOmega ^ 2))).const_mul _

private lemma hasDerivAt_airySol₁ (ζ : ℂ) :
    HasDerivAt airySol₁ (airyOmega ^ 2 * deriv TauCeti.airyAi (airyOmega * ζ)) ζ := by
  have h1 : HasDerivAt (fun w : ℂ ↦ airyOmega * w) airyOmega ζ := by
    simpa using (hasDerivAt_id ζ).const_mul airyOmega
  have h2 : HasDerivAt TauCeti.airyAi (deriv TauCeti.airyAi (airyOmega * ζ)) (airyOmega * ζ) :=
    (TauCeti.differentiable_airyAi (airyOmega * ζ)).hasDerivAt
  have h3 : HasDerivAt airySol₁ (airyOmega * (deriv TauCeti.airyAi (airyOmega * ζ) * airyOmega))
      ζ := by
    simpa [airySol₁_def, Function.comp_def] using (h2.comp ζ h1).const_mul airyOmega
  convert h3 using 1; ring

private lemma hasDerivAt_airySol₂ (ζ : ℂ) :
    HasDerivAt airySol₂ (airyOmega * deriv TauCeti.airyAi (airyOmega ^ 2 * ζ)) ζ := by
  have h1 : HasDerivAt (fun w : ℂ ↦ airyOmega ^ 2 * w) (airyOmega ^ 2) ζ := by
    simpa using (hasDerivAt_id ζ).const_mul (airyOmega ^ 2)
  have h2 : HasDerivAt TauCeti.airyAi
      (deriv TauCeti.airyAi (airyOmega ^ 2 * ζ)) (airyOmega ^ 2 * ζ) :=
    (TauCeti.differentiable_airyAi (airyOmega ^ 2 * ζ)).hasDerivAt
  have h3 : HasDerivAt airySol₂
      (airyOmega ^ 2 * (deriv TauCeti.airyAi (airyOmega ^ 2 * ζ) * airyOmega ^ 2)) ζ := by
    simpa [airySol₂_def, Function.comp_def] using (h2.comp ζ h1).const_mul (airyOmega ^ 2)
  convert h3 using 1
  calc airyOmega * deriv TauCeti.airyAi (airyOmega ^ 2 * ζ)
      = (airyOmega ^ 3) * (airyOmega * deriv TauCeti.airyAi (airyOmega ^ 2 * ζ)) := by
          rw [airyOmega_cube, one_mul]
    _ = airyOmega ^ 2 * (deriv TauCeti.airyAi (airyOmega ^ 2 * ζ) * airyOmega ^ 2) := by ring

/-- Derivative formula for `airySol₁`. -/
theorem deriv_airySol₁ (ζ : ℂ) :
    deriv airySol₁ ζ = airyOmega ^ 2 * deriv TauCeti.airyAi (airyOmega * ζ) :=
  (hasDerivAt_airySol₁ ζ).deriv

/-- Derivative formula for `airySol₂`. -/
theorem deriv_airySol₂ (ζ : ℂ) :
    deriv airySol₂ ζ = airyOmega * deriv TauCeti.airyAi (airyOmega ^ 2 * ζ) :=
  (hasDerivAt_airySol₂ ζ).deriv

private lemma differentiable_deriv_airySol₀ : Differentiable ℂ (deriv airySol₀) := by
  simpa [airySol₀_def] using ProbabilityTheory.differentiable_deriv_airyAi

private lemma differentiable_deriv_airySol₁ : Differentiable ℂ (deriv airySol₁) := by
  rw [show deriv airySol₁ = fun ζ ↦ airyOmega ^ 2 * deriv TauCeti.airyAi (airyOmega * ζ) from
    funext deriv_airySol₁]
  exact (ProbabilityTheory.differentiable_deriv_airyAi.comp
    (differentiable_id.const_mul airyOmega)).const_mul _

private lemma differentiable_deriv_airySol₂ : Differentiable ℂ (deriv airySol₂) := by
  rw [show deriv airySol₂ = fun ζ ↦ airyOmega * deriv TauCeti.airyAi (airyOmega ^ 2 * ζ) from
    funext deriv_airySol₂]
  exact (ProbabilityTheory.differentiable_deriv_airyAi.comp
    (differentiable_id.const_mul (airyOmega ^ 2))).const_mul _

/-- `airySol₀` satisfies the Airy differential equation `y''(ζ) = ζ * y(ζ)`. -/
theorem deriv_deriv_airySol₀ (ζ : ℂ) : deriv (deriv airySol₀) ζ = ζ * airySol₀ ζ := by
  simpa [airySol₀_def] using TauCeti.deriv_deriv_airyAi ζ

/-- `airySol₁` satisfies the Airy differential equation `y''(ζ) = ζ * y(ζ)`. -/
theorem deriv_deriv_airySol₁ (ζ : ℂ) : deriv (deriv airySol₁) ζ = ζ * airySol₁ ζ := by
  have h1 : HasDerivAt (fun w : ℂ ↦ airyOmega * w) airyOmega ζ := by
    simpa using (hasDerivAt_id ζ).const_mul airyOmega
  have h2 : HasDerivAt (deriv TauCeti.airyAi)
      (deriv (deriv TauCeti.airyAi) (airyOmega * ζ)) (airyOmega * ζ) :=
    (ProbabilityTheory.differentiable_deriv_airyAi (airyOmega * ζ)).hasDerivAt
  have h3 : HasDerivAt (deriv airySol₁)
      (airyOmega ^ 2 * (deriv (deriv TauCeti.airyAi) (airyOmega * ζ) * airyOmega)) ζ := by
    have hf : deriv airySol₁ = fun w ↦ airyOmega ^ 2 * deriv TauCeti.airyAi (airyOmega * w) :=
      funext deriv_airySol₁
    simpa [hf, Function.comp_def] using (h2.comp ζ h1).const_mul (airyOmega ^ 2)
  rw [h3.deriv, TauCeti.deriv_deriv_airyAi, airySol₁_apply]
  calc airyOmega ^ 2 * (airyOmega * ζ * TauCeti.airyAi (airyOmega * ζ) * airyOmega)
      = (airyOmega ^ 3) * (ζ * (airyOmega * TauCeti.airyAi (airyOmega * ζ))) := by ring
    _ = ζ * (airyOmega * TauCeti.airyAi (airyOmega * ζ)) := by rw [airyOmega_cube, one_mul]

/-- `airySol₂` satisfies the Airy differential equation `y''(ζ) = ζ * y(ζ)`. -/
theorem deriv_deriv_airySol₂ (ζ : ℂ) : deriv (deriv airySol₂) ζ = ζ * airySol₂ ζ := by
  have h1 : HasDerivAt (fun w : ℂ ↦ airyOmega ^ 2 * w) (airyOmega ^ 2) ζ := by
    simpa using (hasDerivAt_id ζ).const_mul (airyOmega ^ 2)
  have h2 : HasDerivAt (deriv TauCeti.airyAi)
      (deriv (deriv TauCeti.airyAi) (airyOmega ^ 2 * ζ)) (airyOmega ^ 2 * ζ) :=
    (ProbabilityTheory.differentiable_deriv_airyAi (airyOmega ^ 2 * ζ)).hasDerivAt
  have h3 : HasDerivAt (deriv airySol₂)
      (airyOmega * (deriv (deriv TauCeti.airyAi) (airyOmega ^ 2 * ζ) * airyOmega ^ 2)) ζ := by
    have hf : deriv airySol₂ = fun w ↦ airyOmega * deriv TauCeti.airyAi (airyOmega ^ 2 * w) :=
      funext deriv_airySol₂
    simpa [hf, Function.comp_def] using (h2.comp ζ h1).const_mul airyOmega
  rw [h3.deriv, TauCeti.deriv_deriv_airyAi, airySol₂_apply]
  calc airyOmega * (airyOmega ^ 2 * ζ * TauCeti.airyAi (airyOmega ^ 2 * ζ) * airyOmega ^ 2)
      = (airyOmega ^ 3) * (ζ * (airyOmega ^ 2 * TauCeti.airyAi (airyOmega ^ 2 * ζ))) := by ring
    _ = ζ * (airyOmega ^ 2 * TauCeti.airyAi (airyOmega ^ 2 * ζ)) := by rw [airyOmega_cube, one_mul]

/-- Cyclic linear relation `y₀(ζ) + y₁(ζ) + y₂(ζ) = 0`. -/
theorem airySol₀_add_airySol₁_add_airySol₂_eq_zero (ζ : ℂ) :
    airySol₀ ζ + airySol₁ ζ + airySol₂ ζ = 0 := by
  simpa [airySol₀_apply, airySol₁_apply, airySol₂_apply] using
    TauCeti.airyAi_add_mul_airyAi_add_sq_mul_airyAi airyOmega_cube airyOmega_ne_one ζ

/-- Differentiated cyclic relation `y₀'(ζ) + y₁'(ζ) + y₂'(ζ) = 0`. -/
theorem deriv_airySol₀_add_deriv_airySol₁_add_deriv_airySol₂_eq_zero (ζ : ℂ) :
    deriv airySol₀ ζ + deriv airySol₁ ζ + deriv airySol₂ ζ = 0 := by
  have hsum : (fun w ↦ airySol₀ w + airySol₁ w + airySol₂ w) = fun _ ↦ (0 : ℂ) :=
    funext airySol₀_add_airySol₁_add_airySol₂_eq_zero
  have hd : HasDerivAt (fun w ↦ airySol₀ w + airySol₁ w + airySol₂ w)
      (deriv airySol₀ ζ + deriv airySol₁ ζ + deriv airySol₂ ζ) ζ :=
    ((differentiable_airySol₀ ζ).hasDerivAt.add (differentiable_airySol₁ ζ).hasDerivAt).add
      (differentiable_airySol₂ ζ).hasDerivAt
  rw [hsum] at hd
  exact hd.unique (hasDerivAt_const ζ (0 : ℂ))

private lemma real_airyAi_zero_mul_deriv_airyAi_zero :
    Real.airyAi 0 * deriv Real.airyAi 0 = -(Real.sqrt 3) / (6 * Real.pi) := by
  rw [Real.airyAi_zero, Real.deriv_airyAi_zero]
  have hpow : (3 : ℝ) ^ (-2 / 3 : ℝ) * (3 : ℝ) ^ (-1 / 3 : ℝ) = (3 : ℝ)⁻¹ := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      show (-2 / 3 : ℝ) + (-1 / 3 : ℝ) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  have hgam : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
    have h1 := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring, show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring,
      Real.sin_pi_div_three] at h1
    rw [h1]; field_simp
  have hcalc : (3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3) *
      (-(3 : ℝ) ^ (-1 / 3 : ℝ) / Real.Gamma (1 / 3)) =
      -((3 : ℝ) ^ (-2 / 3 : ℝ) * (3 : ℝ) ^ (-1 / 3 : ℝ)) /
        (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by ring
  rw [hcalc, hpow, hgam]
  have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

private lemma complex_airyAi_zero_mul_deriv_airyAi_zero :
    TauCeti.airyAi 0 * deriv TauCeti.airyAi 0 = -(Real.sqrt 3 : ℂ) / (6 * (Real.pi : ℂ)) := by
  have ha : TauCeti.airyAi 0 = (((3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3) : ℝ) : ℂ) := by
    rw [TauCeti.airyAi_zero, Complex.ofReal_div,
      show (3 : ℂ) ^ (-2 / 3 : ℂ) = (((3 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]; norm_num,
      show Complex.Gamma (2 / 3 : ℂ) = (Real.Gamma (2 / 3 : ℝ) : ℂ) by
        rw [← Complex.Gamma_ofReal]; norm_num]
  have hd : deriv TauCeti.airyAi 0 =
      ((-(3 : ℝ) ^ (-1 / 3 : ℝ) / Real.Gamma (1 / 3) : ℝ) : ℂ) := by
    rw [TauCeti.deriv_airyAi_zero,
      show (3 : ℂ) ^ (-1 / 3 : ℂ) = (((3 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]; norm_num,
      show Complex.Gamma (1 / 3 : ℂ) = (Real.Gamma (1 / 3 : ℝ) : ℂ) by
        rw [← Complex.Gamma_ofReal]; norm_num]
    push_cast; ring
  rw [ha, hd, ← Real.airyAi_zero, ← Real.deriv_airyAi_zero, ← Complex.ofReal_mul,
    real_airyAi_zero_mul_deriv_airyAi_zero]
  push_cast; ring

/-- Exact constant Wronskian `W(y₀, y₂)(ζ) = -(2π)⁻¹ * I`. -/
theorem airyWronskian_airySol₀_airySol₂ (ζ : ℂ) :
    ProbabilityTheory.airyWronskian airySol₀ airySol₂ ζ =
      -(2 * (Real.pi : ℂ))⁻¹ * Complex.I := by
  rw [ProbabilityTheory.airyWronskian_eq_at_zero
    differentiable_airySol₀ differentiable_deriv_airySol₀
    differentiable_airySol₂ differentiable_deriv_airySol₂
    deriv_deriv_airySol₀ deriv_deriv_airySol₂ ζ,
    ProbabilityTheory.airyWronskian_def, airySol₀_apply, airySol₂_apply, deriv_airySol₂,
    show deriv airySol₀ 0 = deriv TauCeti.airyAi 0 by simp [airySol₀_def], mul_zero]
  have hfac : TauCeti.airyAi 0 * (airyOmega * deriv TauCeti.airyAi 0) -
      deriv TauCeti.airyAi 0 * (airyOmega ^ 2 * TauCeti.airyAi 0) =
      (airyOmega - airyOmega ^ 2) * (TauCeti.airyAi 0 * deriv TauCeti.airyAi 0) := by ring
  rw [hfac, airyOmega_sub_sq, complex_airyAi_zero_mul_deriv_airyAi_zero]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring_nf
  rw [hsq]
  ring

/-! ### Part 2: Four-Sector `2 × 2` Airy Model Riemann--Hilbert Matrix -/

/-- Sector I Airy model Riemann--Hilbert matrix. -/
def airyPsiI (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
    !![airySol₀ ζ, -airySol₂ ζ; -Complex.I * deriv airySol₀ ζ, Complex.I * deriv airySol₂ ζ]

/-- Sector II Airy model Riemann--Hilbert matrix. -/
def airyPsiII (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
    !![-airySol₁ ζ, -airySol₂ ζ; Complex.I * deriv airySol₁ ζ, Complex.I * deriv airySol₂ ζ]

/-- Sector III Airy model Riemann--Hilbert matrix. -/
def airyPsiIII (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
    !![-airySol₂ ζ, airySol₁ ζ; Complex.I * deriv airySol₂ ζ, -Complex.I * deriv airySol₁ ζ]

/-- Sector IV Airy model Riemann--Hilbert matrix. -/
def airyPsiIV (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
    !![airySol₀ ζ, airySol₁ ζ; -Complex.I * deriv airySol₀ ζ, -Complex.I * deriv airySol₁ ζ]

/-- Definitional unfolding of `RiemannHilbert.airyPsiI`. -/
theorem airyPsiI_def (ζ : ℂ) :
    airyPsiI ζ = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
      !![airySol₀ ζ, -airySol₂ ζ;
        -Complex.I * deriv airySol₀ ζ, Complex.I * deriv airySol₂ ζ] := by rfl

/-- Definitional unfolding of `RiemannHilbert.airyPsiII`. -/
theorem airyPsiII_def (ζ : ℂ) :
    airyPsiII ζ = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
      !![-airySol₁ ζ, -airySol₂ ζ;
        Complex.I * deriv airySol₁ ζ, Complex.I * deriv airySol₂ ζ] := by rfl

/-- Definitional unfolding of `RiemannHilbert.airyPsiIII`. -/
theorem airyPsiIII_def (ζ : ℂ) :
    airyPsiIII ζ = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
      !![-airySol₂ ζ, airySol₁ ζ;
        Complex.I * deriv airySol₂ ζ, -Complex.I * deriv airySol₁ ζ] := by rfl

/-- Definitional unfolding of `RiemannHilbert.airyPsiIV`. -/
theorem airyPsiIV_def (ζ : ℂ) :
    airyPsiIV ζ = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
      !![airySol₀ ζ, airySol₁ ζ;
        -Complex.I * deriv airySol₀ ζ, -Complex.I * deriv airySol₁ ζ] := by rfl

/-- Every entry of `airyPsiI` is entire. -/
theorem differentiable_airyPsiI (i j : Fin 2) :
    Differentiable ℂ (fun ζ ↦ airyPsiI ζ i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [airyPsiI_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  · exact differentiable_airySol₀.const_mul _
  · exact differentiable_airySol₂.neg.const_mul _
  · exact (differentiable_deriv_airySol₀.const_mul _).const_mul _
  · exact (differentiable_deriv_airySol₂.const_mul _).const_mul _

/-- Every entry of `airyPsiII` is entire. -/
theorem differentiable_airyPsiII (i j : Fin 2) :
    Differentiable ℂ (fun ζ ↦ airyPsiII ζ i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [airyPsiII_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  · exact differentiable_airySol₁.neg.const_mul _
  · exact differentiable_airySol₂.neg.const_mul _
  · exact (differentiable_deriv_airySol₁.const_mul _).const_mul _
  · exact (differentiable_deriv_airySol₂.const_mul _).const_mul _

/-- Every entry of `airyPsiIII` is entire. -/
theorem differentiable_airyPsiIII (i j : Fin 2) :
    Differentiable ℂ (fun ζ ↦ airyPsiIII ζ i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [airyPsiIII_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  · exact differentiable_airySol₂.neg.const_mul _
  · exact differentiable_airySol₁.const_mul _
  · exact (differentiable_deriv_airySol₂.const_mul _).const_mul _
  · exact (differentiable_deriv_airySol₁.const_mul _).const_mul _

/-- Every entry of `airyPsiIV` is entire. -/
theorem differentiable_airyPsiIV (i j : Fin 2) :
    Differentiable ℂ (fun ζ ↦ airyPsiIV ζ i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [airyPsiIV_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  · exact differentiable_airySol₀.const_mul _
  · exact differentiable_airySol₁.const_mul _
  · exact (differentiable_deriv_airySol₀.const_mul _).const_mul _
  · exact (differentiable_deriv_airySol₁.const_mul _).const_mul _

private lemma sqrt_two_pi_sq :
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  push_cast; rfl

/-- `airyPsiI` has unit determinant everywhere in `ℂ`. -/
@[simp] theorem det_airyPsiI (ζ : ℂ) : (airyPsiI ζ).det = 1 := by
  rw [airyPsiI_def, Matrix.det_smul, Fintype.card_fin, sqrt_two_pi_sq, Matrix.det_fin_two_of]
  have hw := airyWronskian_airySol₀_airySol₂ ζ
  rw [ProbabilityTheory.airyWronskian_def] at hw
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  calc 2 * (Real.pi : ℂ) *
        (airySol₀ ζ * (Complex.I * deriv airySol₂ ζ) -
          -airySol₂ ζ * (-Complex.I * deriv airySol₀ ζ))
      = 2 * (Real.pi : ℂ) * Complex.I *
          (airySol₀ ζ * deriv airySol₂ ζ - deriv airySol₀ ζ * airySol₂ ζ) := by ring
    _ = 2 * (Real.pi : ℂ) * Complex.I * (-(2 * (Real.pi : ℂ))⁻¹ * Complex.I) := by rw [hw]
    _ = -((2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ))⁻¹) * Complex.I ^ 2 := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hpi, Complex.I_sq]; ring

private lemma airyPsiIV_mul_jumpI (ζ : ℂ) :
    airyPsiIV ζ * !![(1 : ℂ), 1; 0, 1] = airyPsiI ζ := by
  have hc := airySol₀_add_airySol₁_add_airySol₂_eq_zero ζ
  have hdc := deriv_airySol₀_add_deriv_airySol₁_add_deriv_airySol₂_eq_zero ζ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [airyPsiIV_def, airyPsiI_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  · ring
  · linear_combination ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * hc
  · ring
  · linear_combination -((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I * hdc

private lemma airyPsiII_mul_jumpI (ζ : ℂ) :
    airyPsiII ζ * !![(1 : ℂ), 0; 1, 1] = airyPsiI ζ := by
  have hc := airySol₀_add_airySol₁_add_airySol₂_eq_zero ζ
  have hdc := deriv_airySol₀_add_deriv_airySol₁_add_deriv_airySol₂_eq_zero ζ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [airyPsiII_def, airyPsiI_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  · linear_combination -((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * hc
  · ring
  · linear_combination ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I * hdc
  · ring

private lemma airyPsiIII_mul_jumpII (ζ : ℂ) :
    airyPsiIII ζ * !![(0 : ℂ), 1; -1, 0] = airyPsiII ζ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [airyPsiIII_def, airyPsiII_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma airyPsiIV_mul_jumpIII (ζ : ℂ) :
    airyPsiIV ζ * !![(1 : ℂ), 0; 1, 1] = airyPsiIII ζ := by
  have hc := airySol₀_add_airySol₁_add_airySol₂_eq_zero ζ
  have hdc := deriv_airySol₀_add_deriv_airySol₁_add_deriv_airySol₂_eq_zero ζ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [airyPsiIV_def, airyPsiIII_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  · linear_combination ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * hc
  · ring
  · linear_combination -((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I * hdc
  · ring

/-- `airyPsiIV` has unit determinant everywhere in `ℂ`. -/
@[simp] theorem det_airyPsiIV (ζ : ℂ) : (airyPsiIV ζ).det = 1 := by
  have h := congrArg Matrix.det (airyPsiIV_mul_jumpI ζ)
  rw [Matrix.det_mul, det_airyPsiI, Matrix.det_fin_two_of] at h; simpa using h

/-- `airyPsiII` has unit determinant everywhere in `ℂ`. -/
@[simp] theorem det_airyPsiII (ζ : ℂ) : (airyPsiII ζ).det = 1 := by
  have h := congrArg Matrix.det (airyPsiII_mul_jumpI ζ)
  rw [Matrix.det_mul, det_airyPsiI, Matrix.det_fin_two_of] at h; simpa using h

/-- `airyPsiIII` has unit determinant everywhere in `ℂ`. -/
@[simp] theorem det_airyPsiIII (ζ : ℂ) : (airyPsiIII ζ).det = 1 := by
  have h := congrArg Matrix.det (airyPsiIII_mul_jumpII ζ)
  rw [Matrix.det_mul, det_airyPsiII, Matrix.det_fin_two_of] at h; simpa using h

private lemma inv_mul_eq_of_det_one {A B J : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : A.det = 1) (hmul : A * J = B) : A⁻¹ * B = J := by
  have hunit : IsUnit A.det := by rw [hdet]; exact isUnit_one
  rw [← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

private lemma inv_eq_of_det_one {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : A.det = 1) (hmul : A * B = 1) : A⁻¹ = B := by
  simpa using inv_mul_eq_of_det_one hdet hmul

/-- Exact Stokes jump relation between sectors IV and I on the positive real axis. -/
theorem airyPsiIV_inv_mul_airyPsiI (ζ : ℂ) :
    (airyPsiIV ζ)⁻¹ * airyPsiI ζ = !![(1 : ℂ), 1; 0, 1] :=
  inv_mul_eq_of_det_one (det_airyPsiIV ζ) (airyPsiIV_mul_jumpI ζ)

/-- Exact Stokes jump relation between sectors II and I on `arg ζ = 2π/3`. -/
theorem airyPsiII_inv_mul_airyPsiI (ζ : ℂ) :
    (airyPsiII ζ)⁻¹ * airyPsiI ζ = !![(1 : ℂ), 0; 1, 1] :=
  inv_mul_eq_of_det_one (det_airyPsiII ζ) (airyPsiII_mul_jumpI ζ)

/-- Exact Stokes jump relation between sectors III and II on the negative real axis. -/
theorem airyPsiIII_inv_mul_airyPsiII (ζ : ℂ) :
    (airyPsiIII ζ)⁻¹ * airyPsiII ζ = !![(0 : ℂ), 1; -1, 0] :=
  inv_mul_eq_of_det_one (det_airyPsiIII ζ) (airyPsiIII_mul_jumpII ζ)

/-- Exact Stokes jump relation between sectors IV and III on `arg ζ = -2π/3`. -/
theorem airyPsiIV_inv_mul_airyPsiIII (ζ : ℂ) :
    (airyPsiIV ζ)⁻¹ * airyPsiIII ζ = !![(1 : ℂ), 0; 1, 1] :=
  inv_mul_eq_of_det_one (det_airyPsiIV ζ) (airyPsiIV_mul_jumpIII ζ)

private lemma inv_mul_entry10_of_det_one {A B : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det = 1) :
    (A⁻¹ * B) 1 0 = A 0 0 * B 1 0 - A 1 0 * B 0 0 := by
  rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.adjugate_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Exact recovery of the Dyson Airy kernel from the `(1, 0)` entry of `Ψ_I(v)⁻¹ * Ψ_I(u)`. -/
theorem airyPsiI_inv_mul_entry10 (u v : ℂ) :
    ((airyPsiI v)⁻¹ * airyPsiI u) 1 0 =
      2 * (Real.pi : ℂ) * Complex.I * (u - v) * ProbabilityTheory.airyKernel u v := by
  rw [inv_mul_entry10_of_det_one (det_airyPsiI v)]
  simp only [airyPsiI_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, airySol₀_apply,
    show ∀ z : ℂ, deriv airySol₀ z = deriv TauCeti.airyAi z from fun z ↦ by simp [airySol₀_def]]
  have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) := by rw [← sq, sqrt_two_pi_sq]
  have hker := ProbabilityTheory.sub_mul_airyKernel u v
  calc ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * TauCeti.airyAi v *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I * deriv TauCeti.airyAi u)) -
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I * deriv TauCeti.airyAi v) *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * TauCeti.airyAi u)
      = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
          Complex.I * (TauCeti.airyAi u * deriv TauCeti.airyAi v -
            deriv TauCeti.airyAi u * TauCeti.airyAi v) := by ring
    _ = 2 * (Real.pi : ℂ) * Complex.I * ((u - v) * ProbabilityTheory.airyKernel u v) := by
        rw [hsq, ← hker]
    _ = 2 * (Real.pi : ℂ) * Complex.I * (u - v) * ProbabilityTheory.airyKernel u v := by ring

/-- Division form of `airyPsiI_inv_mul_entry10` for distinct points `u ≠ v`. -/
theorem airyPsiI_inv_mul_div_eq_airyKernel {u v : ℂ} (huv : u ≠ v) :
    ((airyPsiI v)⁻¹ * airyPsiI u) 1 0 / (2 * (Real.pi : ℂ) * Complex.I * (u - v)) =
      ProbabilityTheory.airyKernel u v := by
  rw [airyPsiI_inv_mul_entry10]
  have hne : 2 * (Real.pi : ℂ) * Complex.I * (u - v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (sub_ne_zero.mpr huv)
  exact mul_div_cancel_left₀ _ hne

/-- Exact recovery of the Dyson Airy kernel from the `(1, 0)` entry of `Ψ_IV(v)⁻¹ * Ψ_IV(u)`. -/
theorem airyPsiIV_inv_mul_entry10 (u v : ℂ) :
    ((airyPsiIV v)⁻¹ * airyPsiIV u) 1 0 =
      2 * (Real.pi : ℂ) * Complex.I * (u - v) * ProbabilityTheory.airyKernel u v := by
  rw [inv_mul_entry10_of_det_one (det_airyPsiIV v)]
  have h00 : ∀ z : ℂ, airyPsiIV z 0 0 = airyPsiI z 0 0 := fun z ↦ by
    simp [airyPsiIV_def, airyPsiI_def]
  have h10 : ∀ z : ℂ, airyPsiIV z 1 0 = airyPsiI z 1 0 := fun z ↦ by
    simp [airyPsiIV_def, airyPsiI_def]
  rw [h00, h10, h00, h10, ← inv_mul_entry10_of_det_one (det_airyPsiI v)]
  exact airyPsiI_inv_mul_entry10 u v

/-! ### Part 3: Banach-Space Small-Norm Riemann--Hilbert Neumann Inversion -/

/-- For a bounded linear operator `T` on a complex Banach space with `‖T‖ < 1`, there exists a
unique two-sided inverse `S` of `1 - T`, satisfying `‖S - 1‖ ≤ ‖T‖ / (1 - ‖T‖)`. -/
theorem exists_smallNorm_neumann_solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : ‖T‖ < 1) :
    ∃! S : E →L[ℂ] E,
      (1 - T).comp S = 1 ∧ S.comp (1 - T) = 1 ∧ ‖S - 1‖ ≤ ‖T‖ / (1 - ‖T‖) := by
  have hnorm_le : ∀ n : ℕ, ‖T ^ (n + 1)‖ ≤ ‖T‖ ^ (n + 1) := fun n ↦
    norm_pow_le' T (Nat.succ_pos n)
  have hgeom_summable : Summable (fun n : ℕ ↦ ‖T‖ ^ (n + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one (norm_nonneg T) hT).mul_left ‖T‖
  have hnorm_summable : Summable (fun n : ℕ ↦ ‖T ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hgeom_summable
  have hT_summable : Summable (fun n : ℕ ↦ T ^ (n + 1)) := hnorm_summable.of_norm
  set R : E →L[ℂ] E := ∑' n : ℕ, T ^ (n + 1)
  set S : E →L[ℂ] E := 1 + R
  have hgeom_tsum : ∑' n : ℕ, ‖T‖ ^ (n + 1) = ‖T‖ / (1 - ‖T‖) := by
    calc ∑' n : ℕ, ‖T‖ ^ (n + 1) = ∑' n : ℕ, ‖T‖ * ‖T‖ ^ n := by
            congr 1; ext n; rw [pow_succ']
      _ = ‖T‖ * ∑' n : ℕ, ‖T‖ ^ n := tsum_mul_left
      _ = ‖T‖ / (1 - ‖T‖) := by
            rw [tsum_geometric_of_lt_one (norm_nonneg T) hT, div_eq_mul_inv]
  have hR_bound : ‖R‖ ≤ ‖T‖ / (1 - ‖T‖) := by
    calc ‖R‖ ≤ ∑' n : ℕ, ‖T ^ (n + 1)‖ := norm_tsum_le_tsum_norm hnorm_summable
      _ ≤ ∑' n : ℕ, ‖T‖ ^ (n + 1) := hnorm_summable.tsum_le_tsum hnorm_le hgeom_summable
      _ = ‖T‖ / (1 - ‖T‖) := hgeom_tsum
  have hshift : R = T + ∑' n : ℕ, T ^ (n + 2) := by
    simpa [R, pow_one] using hT_summable.tsum_eq_zero_add
  have hTR : T * S = R := by
    have h1 : HasSum (fun n : ℕ ↦ T ^ (n + 2)) (T * R) :=
      (hT_summable.hasSum.mul_left T).congr_fun fun n ↦ pow_succ' T (n + 1)
    rw [mul_add, mul_one, ← h1.tsum_eq, ← hshift]
  have hST : S * T = R := by
    have h1 : HasSum (fun n : ℕ ↦ T ^ (n + 2)) (R * T) :=
      (hT_summable.hasSum.mul_right T).congr_fun fun n ↦ pow_succ T (n + 1)
    rw [add_mul, one_mul, ← h1.tsum_eq, ← hshift]
  have hleft : (1 - T).comp S = 1 := by
    change (1 - T) * S = 1; rw [sub_mul, one_mul, hTR]; simp [S]
  have hright : S.comp (1 - T) = 1 := by
    change S * (1 - T) = 1; rw [mul_sub, mul_one, hST]; simp [S]
  refine ⟨S, ⟨hleft, hright, by simpa [S] using hR_bound⟩, ?_⟩
  rintro S' ⟨hS'l, -, -⟩
  change (1 - T) * S' = 1 at hS'l
  change S * (1 - T) = 1 at hright
  calc S' = 1 * S' := (one_mul S').symm
    _ = (S * (1 - T)) * S' := by rw [hright]
    _ = S * ((1 - T) * S') := mul_assoc S (1 - T) S'
    _ = S := by rw [hS'l, mul_one]

/-- If `‖T n‖ → 0` and `(1 - T n) ∘ S n = 1` eventually, then `S n → 1` in operator norm. -/
theorem tendsto_smallNorm_neumann_solution_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T S : ℕ → (E →L[ℂ] E)}
    (hT : Tendsto (fun n ↦ ‖T n‖) atTop (𝓝 0))
    (hS : ∀ᶠ n in atTop, (1 - T n).comp (S n) = 1) :
    Tendsto S atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlt : ∀ᶠ n in atTop, ‖T n‖ < 1 :=
    hT.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hle : ∀ᶠ n in atTop, ‖S n - 1‖ ≤ ‖T n‖ / (1 - ‖T n‖) := by
    filter_upwards [hlt, hS] with n hn hSn
    obtain ⟨U, ⟨_, hUr, hUbound⟩, _⟩ := exists_smallNorm_neumann_solution hn
    change (1 - T n) * S n = 1 at hSn
    change U * (1 - T n) = 1 at hUr
    have heq : S n = U := by
      calc S n = 1 * S n := (one_mul _).symm
        _ = (U * (1 - T n)) * S n := by rw [hUr]
        _ = U * ((1 - T n) * S n) := mul_assoc _ _ _
        _ = U := by rw [hSn, mul_one]
    rw [heq]; exact hUbound
  have hrhs : Tendsto (fun n ↦ ‖T n‖ / (1 - ‖T n‖)) atTop (𝓝 0) := by
    have hden : Tendsto (fun n ↦ 1 - ‖T n‖) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hT
    convert hT.div hden one_ne_zero using 1
    simp
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle hrhs

/-! ### Part 4: Local Airy Parametrix and Soft-Edge Airy-Kernel Universality -/

/-- Local Airy parametrix `P(z) = E(z) * Ψ_I(n^{2/3} f(z)) * diag(e^{-n φ(z)}, e^{n φ(z)})`. -/
def localAiryParametrix (E : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (f φ : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  E z * airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * f z) *
    Matrix.diagonal ![Complex.exp (-(n : ℂ) * φ z), Complex.exp ((n : ℂ) * φ z)]

/-- Definitional unfolding of `RiemannHilbert.localAiryParametrix`. -/
theorem localAiryParametrix_def (E : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (f φ : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    localAiryParametrix E f φ n z =
      E z * airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * f z) *
        Matrix.diagonal ![Complex.exp (-(n : ℂ) * φ z), Complex.exp ((n : ℂ) * φ z)] := by rfl

/-- The local Airy parametrix has determinant `1` whenever the analytic prefactor `E` does. -/
theorem det_localAiryParametrix {E : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {f φ : ℂ → ℂ} {n : ℕ} {z : ℂ}
    (hE : (E z).det = 1) : (localAiryParametrix E f φ n z).det = 1 := by
  rw [localAiryParametrix_def, Matrix.det_mul, Matrix.det_mul, hE, det_airyPsiI, one_mul, one_mul,
    Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Complex.exp_add]; simp

private lemma det_diagonal_exp_pair (a : ℂ) :
    (Matrix.diagonal ![Complex.exp a, Complex.exp (-a)]).det = 1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma inv_diagonal_exp_pair (a : ℂ) :
    (Matrix.diagonal ![Complex.exp a, Complex.exp (-a)])⁻¹ =
      Matrix.diagonal ![Complex.exp (-a), Complex.exp a] := by
  refine inv_eq_of_det_one (det_diagonal_exp_pair a) ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal, ← Complex.exp_add]

/-- Exact weighted kernel identity under local Airy parametrix conjugation: the equilibrium
Lagrange multiplier `ℓ` and external potential `V` factors cancel identically. -/
theorem weightedKernel_eq_airyParametrix_ratio
    {Y M : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {V : ℝ → ℝ} {ℓ : ℝ} {ζ : ℝ → ℂ} {n : ℕ} {x y : ℝ}
    (hMy : (M (y : ℂ)).det = 1)
    (hYx : Y (x : ℂ) =
      Matrix.diagonal ![Complex.exp ((n : ℂ) * (ℓ : ℂ) / 2),
        Complex.exp (-(n : ℂ) * (ℓ : ℂ) / 2)] * M (x : ℂ) * airyPsiI (ζ x) *
      Matrix.diagonal ![Complex.exp ((n : ℂ) * (V x : ℂ) / 2),
        Complex.exp (-(n : ℂ) * (V x : ℂ) / 2)])
    (hYy : Y (y : ℂ) =
      Matrix.diagonal ![Complex.exp ((n : ℂ) * (ℓ : ℂ) / 2),
        Complex.exp (-(n : ℂ) * (ℓ : ℂ) / 2)] * M (y : ℂ) * airyPsiI (ζ y) *
      Matrix.diagonal ![Complex.exp ((n : ℂ) * (V y : ℂ) / 2),
        Complex.exp (-(n : ℂ) * (V y : ℂ) / 2)]) :
    ((Real.exp (-(n : ℝ) * (V x + V y) / 2) : ℝ) : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ *
        (Y (y : ℂ) 0 0 * Y (x : ℂ) 1 0 - Y (y : ℂ) 1 0 * Y (x : ℂ) 0 0) =
      (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ *
        ((airyPsiI (ζ y))⁻¹ * ((M (y : ℂ))⁻¹ * M (x : ℂ)) * airyPsiI (ζ x)) 1 0 := by
  set Dℓ := Matrix.diagonal ![Complex.exp ((n : ℂ) * (ℓ : ℂ) / 2),
    Complex.exp (-((n : ℂ) * (ℓ : ℂ) / 2))]
  set DVx := Matrix.diagonal ![Complex.exp ((n : ℂ) * (V x : ℂ) / 2),
    Complex.exp (-((n : ℂ) * (V x : ℂ) / 2))]
  set DVy := Matrix.diagonal ![Complex.exp ((n : ℂ) * (V y : ℂ) / 2),
    Complex.exp (-((n : ℂ) * (V y : ℂ) / 2))]
  have hdiag : ∀ a b : ℂ, Matrix.diagonal ![Complex.exp (a * b / 2),
      Complex.exp (-a * b / 2)] =
      Matrix.diagonal ![Complex.exp (a * b / 2), Complex.exp (-(a * b / 2))] := fun a b ↦ by
    congr 1; ext i; fin_cases i <;> simp [neg_div]
  rw [hdiag, hdiag] at hYx hYy
  have hdetYy : (Y (y : ℂ)).det = 1 := by
    rw [hYy, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_diagonal_exp_pair, hMy,
      det_airyPsiI, det_diagonal_exp_pair]; ring
  rw [← inv_mul_entry10_of_det_one hdetYy]
  set Q := (airyPsiI (ζ y))⁻¹ * ((M (y : ℂ))⁻¹ * M (x : ℂ)) * airyPsiI (ζ x)
  have hprod : (Y (y : ℂ))⁻¹ * Y (x : ℂ) = DVy⁻¹ * Q * DVx := by
    refine inv_mul_eq_of_det_one hdetYy ?_
    have hMy_inv : M (y : ℂ) * (M (y : ℂ))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (by rw [hMy]; exact isUnit_one)
    have hPsi_inv : airyPsiI (ζ y) * (airyPsiI (ζ y))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (by rw [det_airyPsiI]; exact isUnit_one)
    have hDVy_inv : DVy * DVy⁻¹ = 1 :=
      Matrix.mul_nonsing_inv DVy (by rw [det_diagonal_exp_pair]; exact isUnit_one)
    rw [hYy, hYx]
    simp only [Q, Matrix.mul_assoc]
    calc Dℓ * (M (y : ℂ) * (airyPsiI (ζ y) * (DVy * (DVy⁻¹ *
            ((airyPsiI (ζ y))⁻¹ * ((M (y : ℂ))⁻¹ * (M (x : ℂ) * (airyPsiI (ζ x) * DVx))))))))
        = Dℓ * (M (y : ℂ) * (airyPsiI (ζ y) * ((DVy * DVy⁻¹) *
            ((airyPsiI (ζ y))⁻¹ * ((M (y : ℂ))⁻¹ * (M (x : ℂ) * (airyPsiI (ζ x) * DVx))))))) := by
            simp only [Matrix.mul_assoc]
      _ = Dℓ * (M (y : ℂ) * ((airyPsiI (ζ y) * (airyPsiI (ζ y))⁻¹) *
            ((M (y : ℂ))⁻¹ * (M (x : ℂ) * (airyPsiI (ζ x) * DVx))))) := by
            rw [hDVy_inv, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Dℓ * ((M (y : ℂ) * (M (y : ℂ))⁻¹) * (M (x : ℂ) * (airyPsiI (ζ x) * DVx))) := by
            rw [hPsi_inv, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Dℓ * (M (x : ℂ) * (airyPsiI (ζ x) * DVx)) := by rw [hMy_inv, Matrix.one_mul]
  rw [hprod]
  have hentry : (DVy⁻¹ * Q * DVx) 1 0 =
      Complex.exp ((n : ℂ) * (V y : ℂ) / 2) * Q 1 0 * Complex.exp ((n : ℂ) * (V x : ℂ) / 2) := by
    rw [inv_diagonal_exp_pair]
    simp [DVx, Matrix.mul_apply, Matrix.diagonal]
  rw [hentry]
  have hexp : ((Real.exp (-(n : ℝ) * (V x + V y) / 2) : ℝ) : ℂ) *
      (Complex.exp ((n : ℂ) * (V y : ℂ) / 2) * Complex.exp ((n : ℂ) * (V x : ℂ) / 2)) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      show ((-(n : ℝ) * (V x + V y) / 2 : ℝ) : ℂ) +
        ((n : ℂ) * (V y : ℂ) / 2 + (n : ℂ) * (V x : ℂ) / 2) = 0 by push_cast; ring,
      Complex.exp_zero]
  calc ((Real.exp (-(n : ℝ) * (V x + V y) / 2) : ℝ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ *
          (Complex.exp ((n : ℂ) * (V y : ℂ) / 2) * Q 1 0 *
            Complex.exp ((n : ℂ) * (V x : ℂ) / 2))
      = (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ * Q 1 0 *
          (((Real.exp (-(n : ℝ) * (V x + V y) / 2) : ℝ) : ℂ) *
            (Complex.exp ((n : ℂ) * (V y : ℂ) / 2) *
              Complex.exp ((n : ℂ) * (V x : ℂ) / 2))) := by ring
    _ = (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ * Q 1 0 := by
          rw [hexp, mul_one]

private lemma tendsto_rpow_two_thirds_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (2 : ℝ) / 3)).comp tendsto_natCast_atTop_atTop

private lemma continuous_airyPsiI_entry (i j : Fin 2) :
    Continuous (fun ζ : ℂ ↦ airyPsiI ζ i j) :=
  (differentiable_airyPsiI i j).continuous

private lemma continuous_airyPsiI_inv_entry (i j : Fin 2) :
    Continuous (fun ζ : ℂ ↦ (airyPsiI ζ)⁻¹ i j) := by
  have heq : (fun ζ : ℂ ↦ (airyPsiI ζ)⁻¹ i j) = fun ζ : ℂ ↦ (airyPsiI ζ).adjugate i j := by
    ext ζ; rw [Matrix.inv_def, det_airyPsiI, Ring.inverse_one, one_smul]
  rw [heq]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
  · exact continuous_airyPsiI_entry 1 1
  · exact (continuous_airyPsiI_entry 0 1).neg
  · exact (continuous_airyPsiI_entry 1 0).neg
  · exact continuous_airyPsiI_entry 0 0

private lemma exists_airyPsiI_bound_on_closedBall (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, ∀ i j : Fin 2,
      ‖airyPsiI ζ i j‖ ≤ B ∧ ‖(airyPsiI ζ)⁻¹ i j‖ ≤ B := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  choose C1 hC1 using fun i j : Fin 2 ↦
    hcomp.exists_bound_of_continuousOn (continuous_airyPsiI_entry i j).continuousOn
  choose C2 hC2 using fun i j : Fin 2 ↦
    hcomp.exists_bound_of_continuousOn (continuous_airyPsiI_inv_entry i j).continuousOn
  let M : Fin 2 → Fin 2 → ℝ := fun i j ↦ |C1 i j| + |C2 i j|
  let B : ℝ := 1 + M 0 0 + M 0 1 + M 1 0 + M 1 1
  have hMnn : ∀ i j, 0 ≤ M i j := fun i j ↦ by positivity
  refine ⟨B, by linarith [hMnn 0 0, hMnn 0 1, hMnn 1 0, hMnn 1 1], fun ζ hζ i j ↦ ?_⟩
  have h1 := hC1 i j ζ hζ
  have h2 := hC2 i j ζ hζ
  have hle : M i j ≤ B - 1 := by
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, B] <;>
      linarith [hMnn 0 0, hMnn 0 1, hMnn 1 0, hMnn 1 1]
  have habs1 := le_abs_self (C1 i j)
  have habs2 := le_abs_self (C2 i j)
  exact ⟨by linarith [abs_nonneg (C2 i j)], by linarith [abs_nonneg (C1 i j)]⟩

private lemma mem_closure_offDiag_of_mem_square {R : ℝ} (hR : 1 ≤ R) {p : ℝ × ℝ}
    (hp : p ∈ Metric.closedBall (0 : ℝ) R ×ˢ Metric.closedBall (0 : ℝ) R) :
    p ∈ closure {q : ℝ × ℝ |
      q ∈ Metric.closedBall (0 : ℝ) R ×ˢ Metric.closedBall (0 : ℝ) R ∧ q.1 ≠ q.2} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases hp with ⟨hp1, hp2⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hp1 hp2
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη_le : η ≤ 1 / 2 := min_le_right _ _
  have hη_lt : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  by_cases hne : p.1 ≠ p.2
  · exact ⟨p, ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp1,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hp2⟩, hne⟩, by simpa using hε⟩
  · push Not at hne
    by_cases hle0 : p.1 ≤ 0
    · refine ⟨(p.1 + η, p.2), ⟨⟨?_, ?_⟩, by linarith⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        have := abs_le.mp hp1; constructor <;> linarith
      · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hp2
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq,
          show p.1 - (p.1 + η) = -η by ring, abs_neg, abs_of_pos hη_pos, sub_self, abs_zero,
          max_eq_left hη_pos.le]; exact hη_lt
    · push Not at hle0
      refine ⟨(p.1 - η, p.2), ⟨⟨?_, ?_⟩, by linarith⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        have := abs_le.mp hp1; constructor <;> linarith
      · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hp2
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq,
          show p.1 - (p.1 - η) = η by ring, abs_of_pos hη_pos, sub_self, abs_zero,
          max_eq_left hη_pos.le]; exact hη_lt

/-- Locally uniform soft-edge Airy-kernel universality on every compact subset of `ℝ × ℝ`
(including the diagonal `u = v`): if a continuous kernel family `K n` matches the local Airy
parametrix formula off the diagonal near a soft edge `xPlus` with strictly differentiable
conformal coordinate `f` (`f xPlus = 0`, `f'(xPlus) = c > 0`) and locally Lipschitz matrix
prefactors `M n`, then the `c * n^{2/3}`-rescaled kernels converge uniformly on every compact
set to `ProbabilityTheory.airyKernel`. -/
theorem tendstoUniformlyOn_softEdge_airyKernel_of_parametrix
    {xPlus c δ L : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf0 : f xPlus = 0) (hfd : HasStrictDerivAt f c xPlus)
    {M : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {K : ℕ → ℝ → ℝ → ℂ} (hK_cont : ∀ n, Continuous (Function.uncurry (K n)))
    (hM_lip : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball xPlus δ, ∀ y ∈ Metric.ball xPlus δ,
      ∀ i j : Fin 2, ‖((M n y)⁻¹ * M n x - 1) i j‖ ≤ L * |x - y|)
    (hK_eq : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball xPlus δ, ∀ y ∈ Metric.ball xPlus δ, x ≠ y →
      K n x y = (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ *
        ((airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f y : ℂ)))⁻¹ *
          ((M n y)⁻¹ * M n x) *
          airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f x : ℂ))) 1 0)
    {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    TendstoUniformlyOn
      (fun (n : ℕ) (p : ℝ × ℝ) ↦
        (((c * (n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ : ℝ) : ℂ) *
          K n (xPlus + p.1 / (c * (n : ℝ) ^ ((2 : ℝ) / 3)))
            (xPlus + p.2 / (c * (n : ℝ) ^ ((2 : ℝ) / 3))))
      (fun p : ℝ × ℝ ↦ ProbabilityTheory.airyKernel (p.1 : ℂ) (p.2 : ℂ))
      atTop S := by
  obtain ⟨R₀, hR₀⟩ := hS.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let Sq : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ) R ×ˢ Metric.closedBall (0 : ℝ) R
  have hS_sub : S ⊆ Sq := fun p hp ↦ by
    have hbp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R₀ := hR₀ hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hbp
    refine ⟨?_, ?_⟩ <;> rw [Metric.mem_closedBall, dist_zero_right] <;>
      exact le_trans (by first | exact le_max_left _ _ | exact le_max_right _ _)
        (le_trans hbp (le_max_left _ _))
  let s : ℕ → ℝ := fun n ↦ c * (n : ℝ) ^ ((2 : ℝ) / 3)
  have hs_top : Tendsto s atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_rpow_two_thirds_atTop
  have hs_pos : ∀ᶠ n in atTop, 0 < s n := hs_top.eventually (Ioi_mem_atTop 0)
  obtain ⟨B, hB_pos, hB⟩ := exists_airyPsiI_bound_on_closedBall (2 * R)
  have hcomp_ker : IsCompact (Metric.closedBall (0 : ℂ) (2 * R) ×ˢ
      Metric.closedBall (0 : ℂ) (2 * R)) :=
    (isCompact_closedBall 0 (2 * R)).prod (isCompact_closedBall 0 (2 * R))
  obtain ⟨Mker, hMker⟩ := hcomp_ker.exists_bound_of_continuousOn
    ProbabilityTheory.continuous_uncurry_airyKernel.continuousOn
  set Mker' : ℝ := max Mker 1
  have hMker'_pos : 0 < Mker' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMker_le : ∀ w₁ w₂ : ℂ, w₁ ∈ Metric.closedBall (0 : ℂ) (2 * R) →
      w₂ ∈ Metric.closedBall (0 : ℂ) (2 * R) →
      ‖ProbabilityTheory.airyKernel w₁ w₂‖ ≤ Mker' := fun w₁ w₂ h1 h2 ↦
    le_trans (hMker (w₁, w₂) ⟨h1, h2⟩) (le_max_left _ _)
  refine (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_).mono hS_sub
  have huc := hcomp_ker.uniformContinuousOn_of_continuous
    ProbabilityTheory.continuous_uncurry_airyKernel.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ, hρ_pos, hρ⟩ := huc (ε / 4) (by linarith)
  let η : ℝ := min (c / 2) (min (c * (ε / (4 * Mker'))) (c * (ρ / (2 * R))))
  have hη_pos : 0 < η := lt_min (half_pos hc) (lt_min (by positivity) (by positivity))
  have hstrict := hfd.isLittleO.bound hη_pos
  rw [Metric.eventually_nhds_iff] at hstrict
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hstrict
  let δ₀ : ℝ := min δ δ₁
  have hδ₀_pos : 0 < δ₀ := lt_min hδ hδ₁_pos
  have hsmall_x : ∀ᶠ n in atTop, R / s n < δ₀ :=
    (tendsto_const_nhds.div_atTop hs_top).eventually (Iio_mem_nhds hδ₀_pos)
  have hsmall_err : ∀ᶠ n in atTop, (4 * B ^ 2 * L) / (2 * Real.pi * s n) < ε / 4 :=
    (tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi) hs_top)).eventually
      (Iio_mem_nhds (by linarith))
  filter_upwards [hs_pos, hM_lip, hK_eq, hsmall_x, hsmall_err] with n hsn hlip hkeq hRx herr
  have hsn_ne : s n ≠ 0 := ne_of_gt hsn
  have hpow_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show (n : ℝ) ^ ((2 : ℝ) / 3) = s n / c by simp [s, hc.ne']]; positivity
  have hOffDiag : ∀ p ∈ Sq, p.1 ≠ p.2 →
      ‖(((s n)⁻¹ : ℝ) : ℂ) * K n (xPlus + p.1 / s n) (xPlus + p.2 / s n) -
        ProbabilityTheory.airyKernel (p.1 : ℂ) (p.2 : ℂ)‖ ≤ 3 * ε / 4 := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩ huv
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu hv
    set x := xPlus + u / s n
    set y := xPlus + v / s n
    have hball₀ : ∀ t : ℝ, |t| ≤ R → xPlus + t / s n ∈ Metric.ball xPlus δ₀ := fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, show xPlus + t / s n - xPlus = t / s n by ring,
        abs_div, abs_of_pos hsn]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right ht hsn.le) hRx
    have hx_ball₀ : x ∈ Metric.ball xPlus δ₀ := hball₀ u hu
    have hy_ball₀ : y ∈ Metric.ball xPlus δ₀ := hball₀ v hv
    have hx_ball : x ∈ Metric.ball xPlus δ := Metric.ball_subset_ball (min_le_left _ _) hx_ball₀
    have hy_ball : y ∈ Metric.ball xPlus δ := Metric.ball_subset_ball (min_le_left _ _) hy_ball₀
    have hx_ball₁ : x ∈ Metric.ball xPlus δ₁ := Metric.ball_subset_ball (min_le_right _ _) hx_ball₀
    have hy_ball₁ : y ∈ Metric.ball xPlus δ₁ := Metric.ball_subset_ball (min_le_right _ _) hy_ball₀
    have hxy_sub : x - y = (u - v) / s n := by simp [x, y]; ring
    have hxy_ne : x ≠ y := fun h ↦ by
      have h0 : x - y = 0 := sub_eq_zero.mpr h
      rw [hxy_sub, div_eq_zero_iff] at h0
      exact huv (sub_eq_zero.mp (h0.resolve_right hsn_ne))
    have hsd : ∀ a ∈ Metric.ball xPlus δ₁, ∀ b ∈ Metric.ball xPlus δ₁,
        |f a - f b - c * (a - b)| ≤ η * |a - b| := fun a ha b hb ↦ by
      have hab : dist (a, b) (xPlus, xPlus) < δ₁ := by rw [Prod.dist_eq]; exact max_lt ha hb
      simpa [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        mul_comm] using hδ₁ hab
    have hζ_diff : ∀ t : ℝ, xPlus + t / s n ∈ Metric.ball xPlus δ₁ →
        |(n : ℝ) ^ ((2 : ℝ) / 3) * f (xPlus + t / s n) - t| ≤ (η / c) * |t| := fun t ht ↦ by
      have h1 := hsd _ ht xPlus (Metric.mem_ball_self hδ₁_pos)
      rw [hf0, sub_zero, show xPlus + t / s n - xPlus = t / s n by ring,
        abs_div, abs_of_pos hsn] at h1
      have h2 : (n : ℝ) ^ ((2 : ℝ) / 3) * f (xPlus + t / s n) - t =
          (n : ℝ) ^ ((2 : ℝ) / 3) * (f (xPlus + t / s n) - c * (t / s n)) := by
        simp only [s]; field_simp [hc.ne', hpow_pos.ne']
      rw [h2, abs_mul, abs_of_pos hpow_pos]
      calc (n : ℝ) ^ ((2 : ℝ) / 3) * |f (xPlus + t / s n) - c * (t / s n)|
          ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * (η * (|t| / s n)) :=
            mul_le_mul_of_nonneg_left h1 hpow_pos.le
        _ = (η / c) * |t| := by simp only [s]; field_simp [hc.ne', hpow_pos.ne']
    set ζu : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3) * f x
    set ζv : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3) * f y
    have hζu_diff : |ζu - u| ≤ (η / c) * |u| := hζ_diff u hx_ball₁
    have hζv_diff : |ζv - v| ≤ (η / c) * |v| := hζ_diff v hy_ball₁
    have hη_half : η / c ≤ 1 / 2 := by
      rw [div_le_iff₀ hc]; linarith [min_le_left (c / 2)
        (min (c * (ε / (4 * Mker'))) (c * (ρ / (2 * R))))]
    have hmem2R : ∀ t w : ℝ, |t| ≤ R → |w - t| ≤ (η / c) * |t| →
        (w : ℂ) ∈ Metric.closedBall (0 : ℂ) (2 * R) := fun t w ht hwt ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |w| ≤ |t| + |w - t| := by simpa [sub_add_cancel] using abs_add_le t (w - t)
      have h2 : |w - t| ≤ (1 / 2) * R :=
        le_trans hwt (mul_le_mul hη_half ht (abs_nonneg _) (by norm_num))
      linarith
    have hζu_mem := hmem2R u ζu hu hζu_diff
    have hζv_mem := hmem2R v ζv hv hζv_diff
    have hu_mem : (u : ℂ) ∈ Metric.closedBall (0 : ℂ) (2 * R) := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hv_mem : (v : ℂ) ∈ Metric.closedBall (0 : ℂ) (2 * R) := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
    set Δ : Matrix (Fin 2) (Fin 2) ℂ := (M n y)⁻¹ * M n x - 1
    have hK_split : (((s n)⁻¹ : ℝ) : ℂ) * K n x y =
        (((ζu - ζv) / (u - v) : ℝ) : ℂ) * ProbabilityTheory.airyKernel (ζu : ℂ) (ζv : ℂ) +
        (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) - (v : ℂ)))⁻¹ *
          ((airyPsiI (ζv : ℂ))⁻¹ * Δ * airyPsiI (ζu : ℂ)) 1 0 := by
      rw [hkeq x hx_ball y hy_ball hxy_ne]
      have hscale : (((s n)⁻¹ : ℝ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ =
          (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) - (v : ℂ)))⁻¹ := by
        have hxyC : (x : ℂ) - (y : ℂ) = ((u : ℂ) - (v : ℂ)) / (s n : ℂ) := by
          have := congrArg Complex.ofReal hxy_sub; push_cast at this; exact this
        rw [hxyC, Complex.ofReal_inv]; field_simp [Complex.ofReal_ne_zero.mpr hsn_ne]
      rw [← mul_assoc, hscale, show (M n y)⁻¹ * M n x = 1 + Δ by simp [Δ],
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.add_apply, mul_add,
        show (((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f x : ℂ) = (ζu : ℂ) by simp [ζu],
        show (((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f y : ℂ) = (ζv : ℂ) by simp [ζv],
        airyPsiI_inv_mul_entry10]
      congr 1
      have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have huvC : (u : ℂ) - (v : ℂ) ≠ 0 := fun h0 ↦
        huv (Complex.ofReal_injective (sub_eq_zero.mp h0))
      push_cast; field_simp [hpiI, huvC]
    have hpiece1 : ‖(((ζu - ζv) / (u - v) - 1 : ℝ) : ℂ) *
        ProbabilityTheory.airyKernel (ζu : ℂ) (ζv : ℂ)‖ ≤ ε / 4 := by
      have hratio : |((ζu - ζv) / (u - v)) - 1| ≤ ε / (4 * Mker') := by
        have h1 := hsd x hx_ball₁ y hy_ball₁
        have h2 : (ζu - ζv) / (u - v) - 1 = (f x - f y - c * (x - y)) / (c * (x - y)) := by
          simp only [ζu, ζv, hxy_sub, s]; field_simp [hc.ne', hpow_pos.ne', sub_ne_zero.mpr huv]
        rw [h2, abs_div, abs_mul, abs_of_pos hc]
        have hxy_abs : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy_ne)
        have h3 : |f x - f y - c * (x - y)| / (c * |x - y|) ≤ η / c := by
          rw [div_le_div_iff₀ (mul_pos hc hxy_abs) hc]; nlinarith
        have h4 : η / c ≤ ε / (4 * Mker') := by
          rw [div_le_iff₀ hc]
          linarith [le_trans (min_le_right (c / 2) _)
            (min_le_left (c * (ε / (4 * Mker'))) (c * (ρ / (2 * R))))]
        exact le_trans h3 h4
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |((ζu - ζv) / (u - v)) - 1| * ‖ProbabilityTheory.airyKernel (ζu : ℂ) (ζv : ℂ)‖
          ≤ (ε / (4 * Mker')) * Mker' :=
            mul_le_mul hratio (hMker_le _ _ hζu_mem hζv_mem) (norm_nonneg _) (by positivity)
        _ = ε / 4 := by field_simp [hMker'_pos.ne']
    have hpiece2 : ‖ProbabilityTheory.airyKernel (ζu : ℂ) (ζv : ℂ) -
        ProbabilityTheory.airyKernel (u : ℂ) (v : ℂ)‖ ≤ ε / 4 := by
      have hηρ : η / c ≤ ρ / (2 * R) := by
        rw [div_le_iff₀ hc]
        linarith [le_trans (min_le_right (c / 2) _)
          (min_le_right (c * (ε / (4 * Mker'))) (c * (ρ / (2 * R))))]
      have hdist1 : ∀ t w : ℝ, |t| ≤ R → |w - t| ≤ (η / c) * |t| →
          dist (w : ℂ) (t : ℂ) < ρ := fun t w ht hwt ↦ by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        calc |w - t| ≤ (η / c) * |t| := hwt
          _ ≤ (ρ / (2 * R)) * R := mul_le_mul hηρ ht (abs_nonneg _) (by positivity)
          _ = ρ / 2 := by field_simp [hR_pos.ne']
          _ < ρ := half_lt_self hρ_pos
      have hdist : dist ((ζu : ℂ), (ζv : ℂ)) ((u : ℂ), (v : ℂ)) < ρ := by
        rw [Prod.dist_eq]
        exact max_lt (hdist1 u ζu hu hζu_diff) (hdist1 v ζv hv hζv_diff)
      simpa [dist_eq_norm] using (hρ ((ζu : ℂ), (ζv : ℂ)) ⟨hζu_mem, hζv_mem⟩
        ((u : ℂ), (v : ℂ)) ⟨hu_mem, hv_mem⟩ hdist).le
    have hpiece3 : ‖(2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) - (v : ℂ)))⁻¹ *
        ((airyPsiI (ζv : ℂ))⁻¹ * Δ * airyPsiI (ζu : ℂ)) 1 0‖ ≤ ε / 4 := by
      have hentry_le : ‖((airyPsiI (ζv : ℂ))⁻¹ * Δ * airyPsiI (ζu : ℂ)) 1 0‖ ≤
          4 * B ^ 2 * (L * |x - y|) := by
        have hexp : ((airyPsiI (ζv : ℂ))⁻¹ * Δ * airyPsiI (ζu : ℂ)) 1 0 =
            ∑ b : Fin 2, ∑ a : Fin 2,
              (airyPsiI (ζv : ℂ))⁻¹ 1 a * Δ a b * airyPsiI (ζu : ℂ) b 0 := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [hexp]
        have hterm : ∀ b a : Fin 2,
            ‖(airyPsiI (ζv : ℂ))⁻¹ 1 a * Δ a b * airyPsiI (ζu : ℂ) b 0‖ ≤
              B ^ 2 * (L * |x - y|) := fun b a ↦ by
          rw [norm_mul, norm_mul]
          calc ‖(airyPsiI (ζv : ℂ))⁻¹ 1 a‖ * ‖Δ a b‖ * ‖airyPsiI (ζu : ℂ) b 0‖
              ≤ B * (L * |x - y|) * B :=
                mul_le_mul (mul_le_mul (hB _ hζv_mem 1 a).2 (hlip x hx_ball y hy_ball a b)
                  (norm_nonneg _) hB_pos.le) (hB _ hζu_mem b 0).1 (norm_nonneg _) (by positivity)
            _ = B ^ 2 * (L * |x - y|) := by ring
        calc ‖∑ b : Fin 2, ∑ a : Fin 2,
                (airyPsiI (ζv : ℂ))⁻¹ 1 a * Δ a b * airyPsiI (ζu : ℂ) b 0‖
            ≤ ∑ b : Fin 2, ∑ a : Fin 2,
                ‖(airyPsiI (ζv : ℂ))⁻¹ 1 a * Δ a b * airyPsiI (ζu : ℂ) b 0‖ :=
              le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ ↦ norm_sum_le _ _)
          _ ≤ ∑ _b : Fin 2, ∑ _a : Fin 2, B ^ 2 * (L * |x - y|) :=
              Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ hterm b a
          _ = 4 * B ^ 2 * (L * |x - y|) := by simp; ring
      have hden : ‖2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) - (v : ℂ))‖ =
          2 * Real.pi * |u - v| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      rw [norm_mul, norm_inv, hden]
      rw [hxy_sub, abs_div, abs_of_pos hsn] at hentry_le
      have huv_pos : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr huv)
      calc (2 * Real.pi * |u - v|)⁻¹ *
              ‖((airyPsiI (ζv : ℂ))⁻¹ * Δ * airyPsiI (ζu : ℂ)) 1 0‖
          ≤ (2 * Real.pi * |u - v|)⁻¹ * (4 * B ^ 2 * (L * (|u - v| / s n))) :=
            mul_le_mul_of_nonneg_left hentry_le (by positivity)
        _ = (4 * B ^ 2 * L) / (2 * Real.pi * s n) := by
            field_simp [Real.pi_ne_zero, huv_pos.ne', hsn_ne]
        _ ≤ ε / 4 := herr.le
    rw [hK_split]
    have hdecomp :
        (((ζu - ζv) / (u - v) : ℝ) : ℂ) * ProbabilityTheory.airyKernel (ζu : ℂ) (ζv : ℂ) +
            (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) - (v : ℂ)))⁻¹ *
              ((airyPsiI (ζv : ℂ))⁻¹ * Δ * airyPsiI (ζu : ℂ)) 1 0 -
          ProbabilityTheory.airyKernel (u : ℂ) (v : ℂ) =
        (((ζu - ζv) / (u - v) - 1 : ℝ) : ℂ) * ProbabilityTheory.airyKernel (ζu : ℂ) (ζv : ℂ) +
          (ProbabilityTheory.airyKernel (ζu : ℂ) (ζv : ℂ) -
            ProbabilityTheory.airyKernel (u : ℂ) (v : ℂ)) +
          (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) - (v : ℂ)))⁻¹ *
            ((airyPsiI (ζv : ℂ))⁻¹ * Δ * airyPsiI (ζu : ℂ)) 1 0 := by push_cast; ring
    rw [hdecomp]
    have htri2 := norm_add_le
      ((((ζu - ζv) / (u - v) - 1 : ℝ) : ℂ) * ProbabilityTheory.airyKernel (ζu : ℂ) (ζv : ℂ))
      (ProbabilityTheory.airyKernel (ζu : ℂ) (ζv : ℂ) -
        ProbabilityTheory.airyKernel (u : ℂ) (v : ℂ))
    linarith [norm_add_le
      ((((ζu - ζv) / (u - v) - 1 : ℝ) : ℂ) * ProbabilityTheory.airyKernel (ζu : ℂ) (ζv : ℂ) +
        (ProbabilityTheory.airyKernel (ζu : ℂ) (ζv : ℂ) -
          ProbabilityTheory.airyKernel (u : ℂ) (v : ℂ)))
      ((2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) - (v : ℂ)))⁻¹ *
        ((airyPsiI (ζv : ℂ))⁻¹ * Δ * airyPsiI (ζu : ℂ)) 1 0)]
  intro p hp
  have hcont_g : Continuous (fun q : ℝ × ℝ ↦
      ‖(((s n)⁻¹ : ℝ) : ℂ) * K n (xPlus + q.1 / s n) (xPlus + q.2 / s n) -
        ProbabilityTheory.airyKernel (q.1 : ℂ) (q.2 : ℂ)‖) :=
    ((continuous_const.mul ((hK_cont n).comp (Continuous.prodMk
      (continuous_const.add (continuous_fst.div_const (s n)))
      (continuous_const.add (continuous_snd.div_const (s n)))))).sub
      (ProbabilityTheory.continuous_uncurry_airyKernel.comp
        (Continuous.prodMk (Complex.continuous_ofReal.comp continuous_fst)
          (Complex.continuous_ofReal.comp continuous_snd)))).norm
  have hclosed : IsClosed {q : ℝ × ℝ |
      ‖(((s n)⁻¹ : ℝ) : ℂ) * K n (xPlus + q.1 / s n) (xPlus + q.2 / s n) -
        ProbabilityTheory.airyKernel (q.1 : ℂ) (q.2 : ℂ)‖ ≤ 3 * ε / 4} :=
    isClosed_le hcont_g continuous_const
  have hp_le : ‖(((s n)⁻¹ : ℝ) : ℂ) * K n (xPlus + p.1 / s n) (xPlus + p.2 / s n) -
      ProbabilityTheory.airyKernel (p.1 : ℂ) (p.2 : ℂ)‖ ≤ 3 * ε / 4 :=
    closure_minimal (s := {q : ℝ × ℝ | q ∈ Sq ∧ q.1 ≠ q.2})
      (fun q hq ↦ hOffDiag q hq.1 hq.2) hclosed (mem_closure_offDiag_of_mem_square hR1 hp)
  dsimp only [s] at hp_le
  rw [dist_comm, dist_eq_norm]
  linarith

/-- Real-part corollary of `tendstoUniformlyOn_softEdge_airyKernel_of_parametrix`. -/
theorem tendstoUniformlyOn_re_softEdge_airyKernel_of_parametrix
    {xPlus c δ L : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf0 : f xPlus = 0) (hfd : HasStrictDerivAt f c xPlus)
    {M : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {K : ℕ → ℝ → ℝ → ℂ} (hK_cont : ∀ n, Continuous (Function.uncurry (K n)))
    (hM_lip : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball xPlus δ, ∀ y ∈ Metric.ball xPlus δ,
      ∀ i j : Fin 2, ‖((M n y)⁻¹ * M n x - 1) i j‖ ≤ L * |x - y|)
    (hK_eq : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball xPlus δ, ∀ y ∈ Metric.ball xPlus δ, x ≠ y →
      K n x y = (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ *
        ((airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f y : ℂ)))⁻¹ *
          ((M n y)⁻¹ * M n x) *
          airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f x : ℂ))) 1 0)
    {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    TendstoUniformlyOn
      (fun (n : ℕ) (p : ℝ × ℝ) ↦
        ((((c * (n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ : ℝ) : ℂ) *
          K n (xPlus + p.1 / (c * (n : ℝ) ^ ((2 : ℝ) / 3)))
            (xPlus + p.2 / (c * (n : ℝ) ^ ((2 : ℝ) / 3)))).re)
      (fun p : ℝ × ℝ ↦ (ProbabilityTheory.airyKernel (p.1 : ℂ) (p.2 : ℂ)).re)
      atTop S := by
  have hC := tendstoUniformlyOn_softEdge_airyKernel_of_parametrix
    hc hδ hL hf0 hfd hK_cont hM_lip hK_eq hS
  rw [Metric.tendstoUniformlyOn_iff] at hC ⊢
  intro ε hε
  filter_upwards [hC ε hε] with n hn p hp
  have hle : dist (ProbabilityTheory.airyKernel (p.1 : ℂ) (p.2 : ℂ)).re
      ((((c * (n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ : ℝ) : ℂ) *
        K n (xPlus + p.1 / (c * (n : ℝ) ^ ((2 : ℝ) / 3)))
          (xPlus + p.2 / (c * (n : ℝ) ^ ((2 : ℝ) / 3)))).re ≤
      dist (ProbabilityTheory.airyKernel (p.1 : ℂ) (p.2 : ℂ))
        ((((c * (n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ : ℝ) : ℂ) *
          K n (xPlus + p.1 / (c * (n : ℝ) ^ ((2 : ℝ) / 3)))
            (xPlus + p.2 / (c * (n : ℝ) ^ ((2 : ℝ) / 3)))) := by
    rw [Real.dist_eq, Complex.dist_eq, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  exact lt_of_le_of_lt hle (hn p hp)

/-! ### Part 5: Non-Degenerate Soft-Edge Witness and Sharpness -/

/-- Non-degenerate soft-edge universality witness with `xPlus = 2`, `f(x) = x - 2`, and
nontrivial `O(n⁻¹)` unimodular prefactor `M_n(x) = !![1, (n + 1)⁻¹ * x; 0, 1]`, yielding
locally uniform convergence to `ProbabilityTheory.airyKernel` and positivity at `(0, 0)`. -/
theorem airyParametrix_softEdge_witness :
    let f : ℝ → ℝ := fun x ↦ x - 2
    let M : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun n x ↦ !![(1 : ℂ), ((n + 1 : ℂ)⁻¹) * (x : ℂ); 0, 1]
    let K : ℕ → ℝ → ℝ → ℂ := fun n x y ↦
      (((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) *
          ProbabilityTheory.airyKernel
            ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f x : ℂ))
            ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f y : ℂ)) +
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((n + 1 : ℂ)⁻¹) *
          (airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f y : ℂ)))⁻¹ 1 0 *
          airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f x : ℂ)) 1 0
    (∀ n x, (M n x).det = 1) ∧
    (∀ S : Set (ℝ × ℝ), IsCompact S →
      TendstoUniformlyOn
        (fun (n : ℕ) (p : ℝ × ℝ) ↦
          ((((1 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ : ℝ) : ℂ) *
            K n (2 + p.1 / ((1 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)))
              (2 + p.2 / ((1 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3))))
        (fun p : ℝ × ℝ ↦ ProbabilityTheory.airyKernel (p.1 : ℂ) (p.2 : ℂ))
        atTop S) ∧
    0 < (ProbabilityTheory.airyKernel 0 0).re := by
  intro f M K
  have hMdet : ∀ n x, (M n x).det = 1 := fun n x ↦ by simp [M, Matrix.det_fin_two_of]
  have hMinv : ∀ n y, (M n y)⁻¹ = !![(1 : ℂ), -(((n + 1 : ℂ)⁻¹) * (y : ℂ)); 0, 1] := fun n y ↦ by
    refine inv_eq_of_det_one (hMdet n y) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
  have hMprod : ∀ n x y, (M n y)⁻¹ * M n x =
      !![(1 : ℂ), ((n + 1 : ℂ)⁻¹) * ((x : ℂ) - (y : ℂ)); 0, 1] := fun n x y ↦ by
    rw [hMinv n y]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      ring
  refine ⟨hMdet, fun S hS ↦ ?_, ProbabilityTheory.re_airyKernel_diag_pos_of_nonpos le_rfl⟩
  have hf0 : f 2 = 0 := by simp [f]
  have hfd : HasStrictDerivAt f 1 2 := (hasStrictDerivAt_id (2 : ℝ)).sub_const (2 : ℝ)
  have hK_cont : ∀ n, Continuous (Function.uncurry (K n)) := fun n ↦ by
    have hζ1 : Continuous (fun p : ℝ × ℝ ↦
        (((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f p.1 : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const))
    have hζ2 : Continuous (fun p : ℝ × ℝ ↦
        (((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f p.2 : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const))
    exact (continuous_const.mul
        (ProbabilityTheory.continuous_uncurry_airyKernel.comp (hζ1.prodMk hζ2))).add
      ((continuous_const.mul ((continuous_airyPsiI_inv_entry 1 0).comp hζ2)).mul
        ((continuous_airyPsiI_entry 1 0).comp hζ1))
  have hM_lip : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball (2 : ℝ) 1, ∀ y ∈ Metric.ball (2 : ℝ) 1,
      ∀ i j : Fin 2, ‖((M n y)⁻¹ * M n x - 1) i j‖ ≤ 1 * |x - y| :=
    Eventually.of_forall fun n x _ y _ i j ↦ by
      rw [hMprod n x y]
      fin_cases i <;> fin_cases j
      · simp
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.one_apply_ne, Fin.zero_ne_one, ne_eq, not_false_eq_true, sub_zero,
          norm_mul, norm_inv, one_mul]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hge : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
          rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [inv_le_one_of_one_le₀ hge, abs_nonneg (x - y)]
      · simp
      · simp
  have hK_eq : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball (2 : ℝ) 1, ∀ y ∈ Metric.ball (2 : ℝ) 1,
      x ≠ y → K n x y = (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ *
        ((airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f y : ℂ)))⁻¹ *
          ((M n y)⁻¹ * M n x) *
          airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f x : ℂ))) 1 0 :=
    Eventually.of_forall fun n x _ y _ hxy ↦ by
      have hsplit : (M n y)⁻¹ * M n x =
          1 + !![(0 : ℂ), ((n + 1 : ℂ)⁻¹) * ((x : ℂ) - (y : ℂ)); 0, 0] := by
        rw [hMprod n x y]; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hsplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.add_apply, mul_add]
      have hxyC : (x : ℂ) - (y : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ hxy (Complex.ofReal_injective h))
      have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [airyPsiI_inv_mul_entry10,
          show (((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f x : ℂ) -
              (((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f y : ℂ) =
              (((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * ((x : ℂ) - (y : ℂ)) by
            simp only [f]; push_cast; ring]
        field_simp [hpiI, hxyC]
      · have hentry :
            ((airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f y : ℂ)))⁻¹ *
              !![(0 : ℂ), ((n + 1 : ℂ)⁻¹) * ((x : ℂ) - (y : ℂ)); 0, 0] *
              airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f x : ℂ))) 1 0 =
            (airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f y : ℂ)))⁻¹ 1 0 *
              (((n + 1 : ℂ)⁻¹) * ((x : ℂ) - (y : ℂ))) *
              airyPsiI ((((n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (f x : ℂ)) 1 0 := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hentry]; field_simp [hxyC, hpiI]
  exact tendstoUniformlyOn_softEdge_airyKernel_of_parametrix
    zero_lt_one zero_lt_one zero_le_one hf0 hfd hK_cont hM_lip hK_eq hS

/-- Sharpness witness: omitting the `√(2π)` normalization factor from `airyPsiI` breaks
unimodularity (`det ≠ 1`). -/
theorem not_det_one_misnormalized_airyPsi_witness :
    (!![airySol₀ 0, -airySol₂ 0;
      -Complex.I * deriv airySol₀ 0, Complex.I * deriv airySol₂ 0] :
        Matrix (Fin 2) (Fin 2) ℂ).det ≠ 1 := by
  rw [Matrix.det_fin_two_of]
  have hw := airyWronskian_airySol₀_airySol₂ 0
  rw [ProbabilityTheory.airyWronskian_def] at hw
  have hval : airySol₀ 0 * (Complex.I * deriv airySol₂ 0) -
      -airySol₂ 0 * (-Complex.I * deriv airySol₀ 0) = (2 * (Real.pi : ℂ))⁻¹ := by
    calc airySol₀ 0 * (Complex.I * deriv airySol₂ 0) -
          -airySol₂ 0 * (-Complex.I * deriv airySol₀ 0)
        = Complex.I * (airySol₀ 0 * deriv airySol₂ 0 - deriv airySol₀ 0 * airySol₂ 0) := by ring
      _ = Complex.I * (-(2 * (Real.pi : ℂ))⁻¹ * Complex.I) := by rw [hw]
      _ = -(Complex.I ^ 2) * (2 * (Real.pi : ℂ))⁻¹ := by ring
      _ = (2 * (Real.pi : ℂ))⁻¹ := by rw [Complex.I_sq]; ring
  rw [hval]
  intro h1
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h2 : 2 * (Real.pi : ℂ) = 1 := by
    calc 2 * (Real.pi : ℂ) = 2 * (Real.pi : ℂ) * 1 := (mul_one _).symm
      _ = 2 * (Real.pi : ℂ) * (2 * (Real.pi : ℂ))⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ hpi_ne
  have hre := congrArg Complex.re h2
  simp at hre
  linarith [Real.two_le_pi]

end RiemannHilbert
end
end
