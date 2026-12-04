/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.PorousMedium.Pressure
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Growing Cauchy Seminorms, Existence Horizon, and Scaled Pressure for the Porous Medium Equation

Standard Lean axioms coordinate calculus helpers, Bénilan–Crandall–Pierre (BCP) growth seminorms,
maximal
existence horizon `bcpTime`, scaled pressure `scaledPressure m u = m u^(m - 1)`, quadratic-growth
seminorm bounds, and superquadratic blowup counterexamples for the Cauchy problem of the
slow-diffusion porous medium equation `u_t = Δ(u^m)` (`m > 1`) on `ℝ^d`.

## Main declarations

- Coordinate calculus on `EuclideanSpace ℝ (Fin d)`: `PorousMedium.pDeriv`,
  `PorousMedium.gradNormSq`, `PorousMedium.hessFrobSq`, `PorousMedium.pDeriv_norm_sub_sq`,
  `PorousMedium.hessianMatrix_norm_sub_sq`, `PorousMedium.laplacian_norm_sub_sq`.
- Bénilan–Crandall–Pierre growth seminorms and maximal existence interval:
  `PorousMedium.bcpExponent`, `PorousMedium.bcpNorm`, `PorousMedium.bcpLimNorm`,
  `PorousMedium.InBCPClass`, `PorousMedium.bcpTime`, `PorousMedium.bcpInterval`,
  `PorousMedium.bcpNorm_lt_top_of_memLp_top`, `PorousMedium.InBCPClass.of_memLp_top`,
  `PorousMedium.bcpTime_pos`, `PorousMedium.bcpTime_eq_top_of_memLp_top`.
- Scaled pressure `v = m u^(m - 1)` and quadratic-growth bounds:
  `PorousMedium.scaledPressure`, `PorousMedium.scaledDensity`,
  `PorousMedium.bcpNorm_le_of_pressure_quadratic_growth`,
  `PorousMedium.inBCPClass_of_pressure_quadratic_growth`,
  `PorousMedium.bcpLimNorm_pos_of_quadratic_lower_bound`,
  `PorousMedium.bcpTime_lt_top_of_quadratic_lower_bound`.
- Sharpness counterexamples (under standard Lean axioms):
  `PorousMedium.not_inBCPClass_neg_one`,
  `PorousMedium.bcpNorm_eq_top_of_superquadratic_pressure`,
  `PorousMedium.not_inBCPClass_superquadratic_pressure`.
-/

@[expose] public section

open Filter Laplacian MeasureTheory Metric Real Set
open TauCeti.PDE (hessianMatrix hessianMatrix_def hessianMatrix_apply hessianMatrix_const
  hessianMatrix_add hessianMatrix_smul hessianMatrix_neg hessianMatrix_isSymm
  sum_diag_hessianMatrix_eq_laplacian trace_hessianMatrix_eq_laplacian)
open scoped ContDiff ENNReal Matrix NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Coordinate Calculus and Frobenius Norm on `EuclideanSpace ℝ (Fin d)` -/

section CoordinateCalculus

variable {d : ℕ}

/-- Coordinate partial derivative `∂_i f(x) = Df(x)(e_i)` on `EuclideanSpace ℝ (Fin d)`. -/
def pDeriv (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem pDeriv_def (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

@[simp]
theorem pDeriv_const (i : Fin d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pDeriv i (fun _ ↦ c) x = 0 := by
  simp [pDeriv_def]

/-- The `i`-th partial derivative agrees with the `i`-th coordinate of `gradient f x`. -/
theorem pDeriv_eq_gradient_apply (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pDeriv i f x = (gradient f x).ofLp i := by
  rw [pDeriv_def, ← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-- The `i`-th partial derivative equals the inner product with `e_i`. -/
theorem pDeriv_eq_inner_gradient (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pDeriv i f x = inner ℝ (gradient f x) (EuclideanSpace.single i 1) := by
  rw [pDeriv_def, inner_gradient_left]

/-- Local congruence for coordinate partial derivatives. -/
theorem pDeriv_congr_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (h : f =ᶠ[𝓝 x] g) :
    pDeriv i f x = pDeriv i g x := by
  rw [pDeriv_def, pDeriv_def, h.fderiv_eq]

/-- Partial derivative of a sum of differentiable functions. -/
theorem pDeriv_add {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pDeriv i (fun y ↦ f y + g y) x = pDeriv i f x + pDeriv i g x := by
  rw [pDeriv_def, pDeriv_def, pDeriv_def, fderiv_fun_add hf hg, add_apply]

/-- Partial derivative of a difference of differentiable functions. -/
theorem pDeriv_sub {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pDeriv i (fun y ↦ f y - g y) x = pDeriv i f x - pDeriv i g x := by
  rw [pDeriv_def, pDeriv_def, pDeriv_def, fderiv_fun_sub hf hg, sub_apply]

/-- Partial derivative of a scalar multiple of a differentiable function. -/
theorem pDeriv_const_mul {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    pDeriv i (fun y ↦ c * f y) x = c * pDeriv i f x := by
  rw [pDeriv_def, pDeriv_def, fderiv_const_mul hf, smul_apply, smul_eq_mul]

/-- Partial derivative of a negation. -/
theorem pDeriv_neg (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pDeriv i (fun y ↦ -f y) x = -pDeriv i f x := by
  rw [pDeriv_def, pDeriv_def, fderiv_fun_neg, neg_apply]

/-- Product rule for coordinate partial derivatives. -/
theorem pDeriv_mul {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pDeriv i (fun y ↦ f y * g y) x = pDeriv i f x * g x + f x * pDeriv i g x := by
  rw [pDeriv_def, pDeriv_def, pDeriv_def, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Evaluating a Hessian entry as the `i`-th partial derivative of `pDeriv j f`. -/
theorem hessianMatrix_eq_pDeriv_pDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i j : Fin d) :
    hessianMatrix f x i j = pDeriv i (fun y ↦ pDeriv j f y) x := by
  rw [hessianMatrix_apply, pDeriv_def]
  have hclm : HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1))
      ((fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single j 1)) x := by
    have h := hf.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j 1) x)
    exact h.congr_fderiv (by ext v; simp)
  have heq : (fun y ↦ pDeriv j f y) = fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) := rfl
  rw [heq, hclm.fderiv]
  rfl

/-- Local congruence for the Hessian matrix. -/
theorem hessianMatrix_congr_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) :
    hessianMatrix f x = hessianMatrix g x := by
  ext i j
  rw [hessianMatrix_apply, hessianMatrix_apply]
  have hfd : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
  rw [hfd.fderiv_eq]

/-- Squared Euclidean norm of the gradient `|∇ f(x)|² = ∑_i (∂_i f(x))²`. -/
def gradNormSq (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (pDeriv i f x) ^ 2

theorem gradNormSq_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradNormSq f x = ∑ i : Fin d, (pDeriv i f x) ^ 2 := rfl

@[simp]
theorem gradNormSq_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradNormSq (fun _ ↦ c) x = 0 := by
  simp [gradNormSq_def]

/-- Squared gradient norm is always nonnegative. -/
theorem gradNormSq_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gradNormSq f x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Local congruence for `gradNormSq`. -/
theorem gradNormSq_congr_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) :
    gradNormSq f x = gradNormSq g x := by
  rw [gradNormSq_def, gradNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pDeriv_congr_of_eventuallyEq i h]

/-- `gradNormSq f x` coincides with `‖gradient f x‖ ^ 2`. -/
theorem gradNormSq_eq_norm_gradient_sq (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradNormSq f x = ‖gradient f x‖ ^ 2 := by
  rw [gradNormSq_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pDeriv_eq_gradient_apply, Real.norm_eq_abs, sq_abs]

/-- Squared Frobenius norm `|D² f(x)|_F² = ∑_{i, j} (∂_i ∂_j f(x))²` of the Hessian matrix. -/
def hessFrobSq (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (hessianMatrix f x i j) ^ 2

theorem hessFrobSq_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessFrobSq f x = ∑ i : Fin d, ∑ j : Fin d, (hessianMatrix f x i j) ^ 2 := rfl

@[simp]
theorem hessFrobSq_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessFrobSq (fun _ ↦ c) x = 0 := by
  simp [hessFrobSq_def]

/-- Nonnegativity of `hessFrobSq`. -/
theorem hessFrobSq_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ hessFrobSq f x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma hasFDerivAt_norm_sub_sq (b x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - b‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - b)) x := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - b‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (x - b)).comp (ContinuousLinearMap.id ℝ _)) x := by
    simpa [Function.comp_def] using ((hasFDerivAt_id x).sub_const b).norm_sq
  exact h.congr_fderiv (by ext v; simp [two_smul])

/-- Explicit partial derivative of the shifted squared Euclidean norm `x ↦ ‖x - b‖²`. -/
theorem pDeriv_norm_sub_sq (i : Fin d) (b x : EuclideanSpace ℝ (Fin d)) :
    pDeriv i (fun y ↦ ‖y - b‖ ^ 2) x = 2 * (x.ofLp i - b.ofLp i) := by
  rw [pDeriv_def, (hasFDerivAt_norm_sub_sq b x).fderiv]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]

/-- Explicit Hessian matrix of the shifted squared Euclidean norm `x ↦ ‖x - b‖²`. -/
theorem hessianMatrix_norm_sub_sq (b x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (fun y ↦ ‖y - b‖ ^ 2) x = (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - b‖ ^ 2) =
      fun y ↦ (2 : ℝ) • innerSL ℝ (y - b) := by
    ext y v
    rw [(hasFDerivAt_norm_sub_sq b y).fderiv]
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • innerSL ℝ (y - b))
      ((2 : ℝ) • (innerSL ℝ (E := EuclideanSpace ℝ (Fin d)))) x := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - b)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const b
    have hcomp := (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt.comp x hsub
    have hsmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • innerSL ℝ (y - b))
        ((2 : ℝ) • ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).comp
          (ContinuousLinearMap.id ℝ _))) x :=
      hcomp.const_smul (2 : ℝ)
    exact hsmul.congr_fderiv (by ext u v; simp)
  ext i j
  rw [hessianMatrix_apply, hfd, h2.fderiv]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_apply]
  change 2 * inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
    2 * if i = j then 1 else 0
  rw [EuclideanSpace.inner_single_right]
  simp [PiLp.single_apply, eq_comm]

/-- Laplacian of the shifted squared Euclidean norm `x ↦ ‖x - b‖²` equals `2 d`. -/
theorem laplacian_norm_sub_sq (b x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ ‖y - b‖ ^ 2) x = 2 * (d : ℝ) := by
  rw [← sum_diag_hessianMatrix_eq_laplacian, hessianMatrix_norm_sub_sq]
  simp [mul_comm]

end CoordinateCalculus

/-! ### 2. Bénilan–Crandall–Pierre Seminorms, Existence Horizon, and Scaled Pressure -/

section BCPSpaceAndPressure

/-- Bénilan–Crandall–Pierre scaling exponent `γ = d + 2 / (m - 1)`. -/
def bcpExponent (d : ℕ) (m : ℝ) : ℝ := (d : ℝ) + 2 / (m - 1)

theorem bcpExponent_def (d : ℕ) (m : ℝ) : bcpExponent d m = (d : ℝ) + 2 / (m - 1) := rfl

/-- The BCP exponent `d + 2 / (m - 1)` is positive for `m > 1`. -/
theorem bcpExponent_pos (d : ℕ) {m : ℝ} (hm : 1 < m) : 0 < bcpExponent d m := by
  rw [bcpExponent_def]
  have h1 : 0 < 2 / (m - 1) := div_pos two_pos (sub_pos.mpr hm)
  positivity

/-- Bénilan–Crandall–Pierre growth seminorm
`‖u₀‖_r = sup_{R > r} R^{-γ} ∫_{|x| ≤ R} |u₀(x)| dx`. -/
def bcpNorm (d : ℕ) (m r : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (R : ℝ) (_ : r < R),
    ENNReal.ofReal (R ^ (-(bcpExponent d m))) *
      ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |u₀ x|

theorem bcpNorm_def (d : ℕ) (m r : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    bcpNorm d m r u₀ = ⨆ (R : ℝ) (_ : r < R),
      ENNReal.ofReal (R ^ (-(bcpExponent d m))) *
        ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |u₀ x| := rfl

/-- The BCP seminorm `r ↦ ‖u₀‖_r` is antitone (nonincreasing) in `r`. -/
theorem antitone_bcpNorm (d : ℕ) (m : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Antitone (fun r ↦ bcpNorm d m r u₀) := by
  intro r₁ r₂ hr
  dsimp only
  rw [bcpNorm_def, bcpNorm_def]
  exact iSup₂_le fun R hR ↦ le_iSup₂_of_le R (lt_of_le_of_lt hr hR) le_rfl

/-- Almost-everywhere monotonicity of `bcpNorm` in `|u₀|`. -/
theorem bcpNorm_mono_ae {d : ℕ} {m r : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hle : ∀ᵐ x ∂volume, |u₁ x| ≤ |u₂ x|) :
    bcpNorm d m r u₁ ≤ bcpNorm d m r u₂ := by
  rw [bcpNorm_def, bcpNorm_def]
  refine iSup₂_le fun R hR ↦ le_iSup₂_of_le R hR ?_
  exact mul_le_mul_right (setLIntegral_mono_ae' Metric.isClosed_closedBall.measurableSet
    (hle.mono fun x hx _ ↦ ENNReal.ofReal_le_ofReal hx)) _

/-- Pointwise monotonicity of `bcpNorm` in `|u₀|`. -/
theorem bcpNorm_mono {d : ℕ} {m r : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hle : ∀ x, |u₁ x| ≤ |u₂ x|) :
    bcpNorm d m r u₁ ≤ bcpNorm d m r u₂ :=
  bcpNorm_mono_ae (ae_of_all _ hle)

/-- Asymptotic BCP seminorm `lim_{r → ∞} ‖u₀‖_r = inf_{r ≥ 1} ‖u₀‖_r`. -/
def bcpLimNorm (d : ℕ) (m : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : 1 ≤ r), bcpNorm d m r u₀

theorem bcpLimNorm_def (d : ℕ) (m : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    bcpLimNorm d m u₀ = ⨅ (r : ℝ) (_ : 1 ≤ r), bcpNorm d m r u₀ := rfl

/-- For every `r ≥ 1`, `bcpLimNorm d m u₀ ≤ bcpNorm d m r u₀`. -/
theorem bcpLimNorm_le_bcpNorm (d : ℕ) (m : ℝ) {r : ℝ} (hr : 1 ≤ r)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    bcpLimNorm d m u₀ ≤ bcpNorm d m r u₀ :=
  iInf₂_le r hr

/-- Since `r ↦ ‖u₀‖_r` is antitone, it converges to `bcpLimNorm d m u₀` as `r → ∞`. -/
theorem tendsto_bcpNorm_atTop (d : ℕ) (m : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Tendsto (fun r ↦ bcpNorm d m r u₀) atTop (𝓝 (bcpLimNorm d m u₀)) := by
  have hanti : Antitone (fun r ↦ bcpNorm d m r u₀) := antitone_bcpNorm d m u₀
  have heq : bcpLimNorm d m u₀ = ⨅ r : ℝ, bcpNorm d m r u₀ := by
    rw [bcpLimNorm_def]
    refine le_antisymm (le_iInf fun r ↦ ?_) (iInf_le_iff.mpr fun a ha ↦ ?_)
    · exact (iInf₂_le (max r 1) (le_max_right r 1)).trans (hanti (le_max_left r 1))
    · exact le_iInf₂ fun r _ ↦ ha r
  rw [heq]
  exact tendsto_atTop_iInf hanti

/-- Bénilan–Crandall–Pierre initial data space
`X = {u₀ ∈ L¹_loc(ℝ^d) : u₀ ≥ 0 and ∃ r ≥ 1, ‖u₀‖_r < ∞}`. -/
def InBCPClass (d : ℕ) (m : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyIntegrable u₀ volume ∧ (∀ x, 0 ≤ u₀ x) ∧ ∃ r ≥ 1, bcpNorm d m r u₀ < ⊤

theorem inBCPClass_def (d : ℕ) (m : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    InBCPClass d m u₀ =
      (LocallyIntegrable u₀ volume ∧ (∀ x, 0 ≤ u₀ x) ∧ ∃ r ≥ 1, bcpNorm d m r u₀ < ⊤) := rfl

@[simp, grind =]
theorem inBCPClass_iff {d : ℕ} {m : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} :
    InBCPClass d m u₀ ↔
      LocallyIntegrable u₀ volume ∧ (∀ x, 0 ≤ u₀ x) ∧ ∃ r ≥ 1, bcpNorm d m r u₀ < ⊤ := Iff.rfl

/-- Every datum in the BCP class has finite asymptotic seminorm `bcpLimNorm`. -/
theorem InBCPClass.bcpLimNorm_lt_top {d : ℕ} {m : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : InBCPClass d m u₀) : bcpLimNorm d m u₀ < ⊤ := by
  obtain ⟨_, _, r, hr, hfin⟩ := hu
  exact lt_of_le_of_lt (bcpLimNorm_le_bcpNorm d m hr u₀) hfin

/-- Volume of the closed Euclidean ball of radius `R ≥ 0` in `ℝ^d` is bounded by `R^d * ω_d`
for all `d : ℕ` (including `d = 0`). -/
private lemma volume_closedBall_le_rpow_mul {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≤
      ENNReal.ofReal (R ^ d * ((Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) := by
  let volBall : ℝ := (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  by_cases hd0 : d = 0
  · subst hd0
    have hle : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) R) ≤ 1 := by
      calc volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) R)
          ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) :=
            measure_mono (Set.subset_univ _)
        _ = 1 := by
          rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
            MeasurableSet.univ.nullMeasurableSet]
          have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ ↦ Set.univ := by
            ext x; simp
          rw [Set.preimage_univ, hpi, MeasureTheory.volume_pi_pi]
          simp
    have hvol1 : volBall = 1 := by dsimp only [volBall]; simp [Real.Gamma_one]
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (R ^ 0 * volBall) := by
      rw [hvol1, pow_zero, one_mul, ENNReal.ofReal_one]
    exact hle.trans_eq h1
  · have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd0)
    rw [EuclideanSpace.volume_closedBall (ι := Fin d) 0 R, Fintype.card_fin,
      ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (pow_nonneg hR d)]

/-- Every `L^∞(ℝ^d)` function `u` (`m > 1`) has finite BCP seminorm `bcpNorm d m r u < ⊤` for every
`r > 0`, and its asymptotic BCP seminorm vanishes (`bcpLimNorm d m u = 0`). -/
theorem bcpNorm_lt_top_of_memLp_top {d : ℕ} {m r : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 1 < m) (hr : 0 < r) (hLp : MemLp u ⊤ volume) :
    bcpNorm d m r u < ⊤ ∧ bcpLimNorm d m u = 0 := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have htop : eLpNorm u ⊤ volume < ⊤ := hLp.eLpNorm_lt_top
  set M : ℝ≥0∞ := eLpNorm u ⊤ volume
  have hae : ∀ᵐ x ∂volume, ENNReal.ofReal |u x| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume)] with x hx
    calc ENNReal.ofReal |u x| = ‖u x‖ₑ := (Real.eNorm_eq_ofReal_abs (u x)).symm
      _ ≤ eLpNormEssSup u volume := hx
      _ = M := (eLpNorm_exponent_top hLp.aestronglyMeasurable).symm
  let volBall : ℝ := (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hvol_pos : 0 < volBall :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))
  have hbound : ∀ r' > 0, bcpNorm d m r' u ≤
      M * ENNReal.ofReal (volBall * r' ^ (-(2 / (m - 1)))) := by
    intro r' hr'
    rw [bcpNorm_def]
    refine iSup₂_le fun R hR ↦ ?_
    have hR0 : 0 < R := lt_trans hr' hR
    have hint : ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |u x| ≤
        M * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
      calc ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |u x|
          ≤ ∫⁻ _ in Metric.closedBall 0 R, M :=
            setLIntegral_mono_ae' Metric.isClosed_closedBall.measurableSet
              (hae.mono fun x hx _ ↦ hx)
        _ = M * volume (Metric.closedBall 0 R) := setLIntegral_const _ M
    have hvol := volume_closedBall_le_rpow_mul (d := d) hR0.le
    have hexp : R ^ (-(bcpExponent d m)) * (R ^ d * volBall) =
        volBall * R ^ (-(2 / (m - 1))) := by
      rw [← Real.rpow_natCast R d, ← mul_assoc, ← Real.rpow_add hR0, bcpExponent_def]
      have hsum : -((d : ℝ) + 2 / (m - 1)) + (d : ℝ) = -(2 / (m - 1)) := by ring
      rw [hsum, mul_comm]
    have hrpow_le : R ^ (-(2 / (m - 1))) ≤ r' ^ (-(2 / (m - 1))) :=
      Real.rpow_le_rpow_of_nonpos hr' hR.le (neg_nonpos.mpr (div_nonneg zero_le_two hm1.le))
    calc ENNReal.ofReal (R ^ (-(bcpExponent d m))) *
          ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |u x|
        ≤ ENNReal.ofReal (R ^ (-(bcpExponent d m))) *
            (M * ENNReal.ofReal (R ^ d * volBall)) := by
          gcongr; exact hint.trans (by gcongr)
      _ = M * (ENNReal.ofReal (R ^ (-(bcpExponent d m))) *
            ENNReal.ofReal (R ^ d * volBall)) := by ring
      _ = M * ENNReal.ofReal (volBall * R ^ (-(2 / (m - 1)))) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR0.le _), hexp]
      _ ≤ M * ENNReal.ofReal (volBall * r' ^ (-(2 / (m - 1)))) := by
          gcongr
  refine ⟨lt_of_le_of_lt (hbound r hr) (ENNReal.mul_lt_top htop ENNReal.ofReal_lt_top), ?_⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  by_cases hM0 : M = 0
  · refine (bcpLimNorm_le_bcpNorm d m le_rfl u).trans ?_
    exact (hbound 1 one_pos).trans (by simp [hM0])
  · have hM_real_pos : 0 < M.toReal := ENNReal.toReal_pos hM0 htop.ne
    have hε_real_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let target : ℝ := (ε : ℝ) / (M.toReal * volBall)
    have ht_pos : 0 < target := div_pos hε_real_pos (mul_pos hM_real_pos hvol_pos)
    let r₁ : ℝ := max 1 ((target⁻¹) ^ ((m - 1) / 2))
    have hr₁_ge : 1 ≤ r₁ := le_max_left _ _
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le one_pos hr₁_ge
    have hr₁_pow : r₁ ^ (-(2 / (m - 1))) ≤ target := by
      have hge : (target⁻¹) ^ ((m - 1) / 2) ≤ r₁ := le_max_right _ _
      calc r₁ ^ (-(2 / (m - 1)))
          ≤ ((target⁻¹) ^ ((m - 1) / 2)) ^ (-(2 / (m - 1))) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (inv_pos.mpr ht_pos) _) hge
              (neg_nonpos.mpr (div_nonneg zero_le_two hm1.le))
        _ = (target⁻¹) ^ (-1 : ℝ) := by
            rw [← Real.rpow_mul (inv_nonneg.mpr ht_pos.le)]
            congr 1; field_simp [hm1.ne']
        _ = target := by rw [Real.rpow_neg_one, inv_inv]
    calc bcpLimNorm d m u
        ≤ bcpNorm d m r₁ u := bcpLimNorm_le_bcpNorm d m hr₁_ge u
      _ ≤ M * ENNReal.ofReal (volBall * r₁ ^ (-(2 / (m - 1)))) := hbound r₁ hr₁_pos
      _ ≤ M * ENNReal.ofReal (volBall * target) := by gcongr
      _ = ENNReal.ofReal M.toReal * ENNReal.ofReal ((ε : ℝ) / M.toReal) := by
          rw [ENNReal.ofReal_toReal htop.ne]
          congr 2
          dsimp only [target]
          field_simp [hvol_pos.ne', hM_real_pos.ne']
      _ = ENNReal.ofReal (ε : ℝ) := by
          rw [← ENNReal.ofReal_mul hM_real_pos.le, mul_div_cancel₀ _ hM_real_pos.ne']
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- Every nonnegative `L^∞(ℝ^d)` function (`m > 1`) belongs to `InBCPClass d m`. -/
theorem InBCPClass.of_memLp_top {d : ℕ} {m : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 1 < m) (hnonneg : ∀ x, 0 ≤ u x) (hLp : MemLp u ⊤ volume) :
    InBCPClass d m u :=
  ⟨hLp.locallyIntegrable le_top, hnonneg, 1, le_rfl, (bcpNorm_lt_top_of_memLp_top hm one_pos hLp).1⟩

/-- BCP maximal existence horizon `T(u₀) = c₁ / (lim_{r → ∞} ‖u₀‖_r)^(m - 1)` in `ℝ≥0∞`. -/
def bcpTime (c₁ : ℝ) (d : ℕ) (m : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal c₁ / (bcpLimNorm d m u₀) ^ (m - 1)

theorem bcpTime_def (c₁ : ℝ) (d : ℕ) (m : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    bcpTime c₁ d m u₀ = ENNReal.ofReal c₁ / (bcpLimNorm d m u₀) ^ (m - 1) := rfl

/-- Canonical real time interval `{t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_opt}` associated to an
extended-real existence horizon `T_opt : ℝ≥0∞` (equals `[0, ∞)` when `T_opt = ⊤` and `[0, T)` when
`T_opt = ENNReal.ofReal T` with `0 < T < ∞`). -/
def bcpInterval (T_opt : ℝ≥0∞) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_opt}

theorem bcpInterval_def (T_opt : ℝ≥0∞) :
    bcpInterval T_opt = {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_opt} := rfl

@[simp, grind =]
theorem mem_bcpInterval {T_opt : ℝ≥0∞} {t : ℝ} :
    t ∈ bcpInterval T_opt ↔ 0 ≤ t ∧ ENNReal.ofReal t < T_opt := Iff.rfl

@[simp]
theorem bcpInterval_top : bcpInterval ⊤ = Set.Ici 0 := by
  ext t; simp [bcpInterval_def, ENNReal.ofReal_lt_top]

@[simp]
theorem bcpInterval_ofReal {T : ℝ} (hT : 0 < T) :
    bcpInterval (ENNReal.ofReal T) = Set.Ico 0 T := by
  ext t
  simp only [bcpInterval_def, mem_ofPred, Set.mem_Ico, and_congr_right_iff]
  intro _
  exact ENNReal.ofReal_lt_ofReal_iff hT

/-- For `c₁ > 0`, `m > 1`, and `u₀ ∈ X`, the BCP existence time `bcpTime c₁ d m u₀` is positive. -/
theorem bcpTime_pos {c₁ : ℝ} {d : ℕ} {m : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc₁ : 0 < c₁) (hm : 1 < m) (hu : InBCPClass d m u₀) :
    0 < bcpTime c₁ d m u₀ := by
  rw [bcpTime_def, ENNReal.div_pos_iff]
  refine ⟨(ENNReal.ofReal_pos.mpr hc₁).ne', ?_⟩
  exact (ENNReal.rpow_lt_top_of_nonneg (sub_pos.mpr hm).le hu.bcpLimNorm_lt_top.ne).ne

/-- For bounded nonnegative initial data (`MemLp u₀ ⊤ volume`), `bcpTime c₁ d m u₀ = ⊤` whenever
`c₁ > 0` and `m > 1`. -/
theorem bcpTime_eq_top_of_memLp_top {c₁ : ℝ} {d : ℕ} {m : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc₁ : 0 < c₁) (hm : 1 < m) (hLp : MemLp u₀ ⊤ volume) :
    bcpTime c₁ d m u₀ = ⊤ := by
  rw [bcpTime_def, (bcpNorm_lt_top_of_memLp_top hm one_pos hLp).2,
    ENNReal.zero_rpow_of_pos (sub_pos.mpr hm), ENNReal.div_zero (ENNReal.ofReal_pos.mpr hc₁).ne']

/-- Scaled porous-medium pressure `v = m u^(m - 1)` (`(m - 1)` times Aronson–Bénilan pressure
`pmePressure m u`). -/
def scaledPressure (m u : ℝ) : ℝ := m * u ^ (m - 1)

theorem scaledPressure_def (m u : ℝ) : scaledPressure m u = m * u ^ (m - 1) := rfl

@[simp]
theorem scaledPressure_zero {m : ℝ} (hm : 1 < m) : scaledPressure m 0 = 0 := by
  rw [scaledPressure_def, Real.zero_rpow (sub_pos.mpr hm).ne', mul_zero]

@[simp]
theorem scaledPressure_one (m : ℝ) : scaledPressure m 1 = m := by
  rw [scaledPressure_def, Real.one_rpow, mul_one]

/-- Exact bridge between `scaledPressure` and `pmePressure`. -/
theorem scaledPressure_eq_mul_pmePressure {m u : ℝ} (hm : 1 < m) :
    scaledPressure m u = (m - 1) * pmePressure m u := by
  rw [scaledPressure_def, mul_pmePressure hm]

/-- Nonnegativity of `scaledPressure` for `m > 1` and `u ≥ 0`. -/
theorem scaledPressure_nonneg {m u : ℝ} (hm : 1 < m) (hu : 0 ≤ u) : 0 ≤ scaledPressure m u :=
  mul_nonneg (by linarith) (Real.rpow_nonneg hu _)

/-- Strict positivity of `scaledPressure` for `m > 1` and `u > 0`. -/
theorem scaledPressure_pos {m u : ℝ} (hm : 1 < m) (hu : 0 < u) : 0 < scaledPressure m u :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos hu _)

/-- Positivity characterization of `scaledPressure` for `m > 1` and `u ≥ 0`. -/
theorem scaledPressure_pos_iff {m u : ℝ} (hm : 1 < m) (hu : 0 ≤ u) :
    0 < scaledPressure m u ↔ 0 < u :=
  ⟨fun h ↦ hu.lt_or_eq.resolve_right fun h0 ↦ by simp [← h0, scaledPressure_zero hm] at h,
    scaledPressure_pos hm⟩

/-- Inverse density recovery `u = (v / m)^(1 / (m - 1))` for `scaledPressure`. -/
def scaledDensity (m v : ℝ) : ℝ := (v / m) ^ (1 / (m - 1))

theorem scaledDensity_def (m v : ℝ) : scaledDensity m v = (v / m) ^ (1 / (m - 1)) := rfl

@[simp]
theorem scaledDensity_zero {m : ℝ} (hm : 1 < m) : scaledDensity m 0 = 0 := by
  rw [scaledDensity_def, zero_div, Real.zero_rpow (one_div_ne_zero (sub_pos.mpr hm).ne')]

/-- Exact bridge between `scaledDensity` and `pmeDensity`. -/
theorem scaledDensity_eq_pmeDensity_div {m v : ℝ} (hm : 1 < m) :
    scaledDensity m v = pmeDensity m (v / (m - 1)) := by
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  rw [scaledDensity_def, pmeDensity_def]
  congr 1
  field_simp [hm1, (by linarith : m ≠ 0)]

/-- Nonnegativity of `scaledDensity` for `m > 1` and `v ≥ 0`. -/
theorem scaledDensity_nonneg {m v : ℝ} (hm : 1 < m) (hv : 0 ≤ v) : 0 ≤ scaledDensity m v :=
  Real.rpow_nonneg (div_nonneg hv (by linarith)) _

/-- Strict positivity of `scaledDensity` for `m > 1` and `v > 0`. -/
theorem scaledDensity_pos {m v : ℝ} (hm : 1 < m) (hv : 0 < v) : 0 < scaledDensity m v :=
  Real.rpow_pos_of_pos (div_pos hv (by linarith)) _

/-- Positivity characterization of `scaledDensity` for `m > 1` and `v ≥ 0`. -/
theorem scaledDensity_pos_iff {m v : ℝ} (hm : 1 < m) (hv : 0 ≤ v) :
    0 < scaledDensity m v ↔ 0 < v :=
  ⟨fun h ↦ hv.lt_or_eq.resolve_right fun h0 ↦ by simp [← h0, scaledDensity_zero hm] at h,
    scaledDensity_pos hm⟩

/-- Monotonicity of `scaledDensity m` on `[0, ∞)` for `m > 1`. -/
theorem scaledDensity_le_scaledDensity {m v₁ v₂ : ℝ} (hm : 1 < m) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    scaledDensity m v₁ ≤ scaledDensity m v₂ ↔ v₁ ≤ v₂ := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  rw [scaledDensity_eq_pmeDensity_div hm, scaledDensity_eq_pmeDensity_div hm,
    (strictMonoOn_pmeDensity hm).le_iff_le (div_nonneg hv₁ hm1.le) (div_nonneg hv₂ hm1.le),
    div_le_div_iff_of_pos_right hm1]

/-- Left inverse identity `scaledDensity m (scaledPressure m u) = u` (`m > 1`, `u ≥ 0`). -/
theorem scaledDensity_scaledPressure {m u : ℝ} (hm : 1 < m) (hu : 0 ≤ u) :
    scaledDensity m (scaledPressure m u) = u := by
  rw [scaledDensity_eq_pmeDensity_div hm, scaledPressure_eq_mul_pmePressure hm,
    mul_div_cancel_left₀ _ (sub_pos.mpr hm).ne', pmeDensity_pmePressure hm hu]

/-- Right inverse identity `scaledPressure m (scaledDensity m v) = v` (`m > 1`, `v ≥ 0`). -/
theorem scaledPressure_scaledDensity {m v : ℝ} (hm : 1 < m) (hv : 0 ≤ v) :
    scaledPressure m (scaledDensity m v) = v := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  rw [scaledPressure_eq_mul_pmePressure hm, scaledDensity_eq_pmeDensity_div hm,
    pmePressure_pmeDensity hm (div_nonneg hv hm1.le), mul_div_cancel₀ _ hm1.ne']

/-- Any nonnegative pressure `v₀ : ℝ^d → ℝ` (`m > 1`) with quadratic growth
`v₀(x) ≤ C (‖x‖² + 1)` induces an initial density `scaledDensity m ∘ v₀` with bounded BCP
seminorm `bcpNorm d m 1`. -/
theorem bcpNorm_le_of_pressure_quadratic_growth {d : ℕ} {m C : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 1 < m) (hC : 0 ≤ C) (hnonneg : ∀ x, 0 ≤ v₀ x)
    (hgrowth : ∀ x, v₀ x ≤ C * (‖x‖ ^ 2 + 1)) :
    bcpNorm d m 1 (fun x ↦ scaledDensity m (v₀ x)) ≤
      ENNReal.ofReal ((2 * C / m) ^ (1 / (m - 1)) *
        ((Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm_pos : 0 < m := by linarith
  rw [bcpNorm_def]
  simp_rw [fun x ↦ abs_of_nonneg (scaledDensity_nonneg hm (hnonneg x))]
  let volBall : ℝ := (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  let M_dens : ℝ := (2 * C / m) ^ (1 / (m - 1))
  refine iSup₂_le fun R (hR : 1 < R) ↦ ?_
  have hR0 : 0 < R := by linarith
  have hpt : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      scaledDensity m (v₀ x) ≤ M_dens * R ^ (2 / (m - 1)) := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
    have hR1 : 1 ≤ R ^ 2 := by nlinarith
    have hv_le : v₀ x / m ≤ (2 * C / m) * R ^ 2 := by
      have hv_ub : v₀ x ≤ 2 * C * R ^ 2 := by
        nlinarith [hgrowth x, mul_le_mul_of_nonneg_left hx2 hC, mul_le_mul_of_nonneg_left hR1 hC]
      exact (div_le_div_of_nonneg_right hv_ub hm_pos.le).trans_eq (by ring)
    rw [scaledDensity_def]
    calc (v₀ x / m) ^ (1 / (m - 1))
        ≤ ((2 * C / m) * R ^ 2) ^ (1 / (m - 1)) :=
          Real.rpow_le_rpow (div_nonneg (hnonneg x) hm_pos.le) hv_le (one_div_nonneg.mpr hm1.le)
      _ = M_dens * (R ^ 2) ^ (1 / (m - 1)) := Real.mul_rpow (by positivity) (sq_nonneg R)
      _ = M_dens * R ^ (2 / (m - 1)) := by
          congr 1; rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le]; ring_nf
  have hint : ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ENNReal.ofReal (scaledDensity m (v₀ x)) ≤
      ENNReal.ofReal (M_dens * R ^ (2 / (m - 1))) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
    calc ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ENNReal.ofReal (scaledDensity m (v₀ x))
        ≤ ∫⁻ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ENNReal.ofReal (M_dens * R ^ (2 / (m - 1))) :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal (hpt x hx))
      _ = _ := setLIntegral_const _ _
  have hvol := volume_closedBall_le_rpow_mul (d := d) hR0.le
  have hexp_cancel : R ^ (-(bcpExponent d m)) * (R ^ (2 / (m - 1)) * R ^ d) = 1 := by
    rw [← Real.rpow_natCast R d, ← Real.rpow_add hR0, ← Real.rpow_add hR0, bcpExponent_def]
    have hsum : -((d : ℝ) + 2 / (m - 1)) + (2 / (m - 1) + (d : ℝ)) = 0 := by ring
    rw [hsum, Real.rpow_zero]
  calc ENNReal.ofReal (R ^ (-(bcpExponent d m))) *
        ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ENNReal.ofReal (scaledDensity m (v₀ x))
      ≤ ENNReal.ofReal (R ^ (-(bcpExponent d m))) *
          (ENNReal.ofReal (M_dens * R ^ (2 / (m - 1))) * ENNReal.ofReal (R ^ d * volBall)) := by
        gcongr; exact hint.trans (by gcongr)
    _ = ENNReal.ofReal (R ^ (-(bcpExponent d m)) *
          ((M_dens * R ^ (2 / (m - 1))) * (R ^ d * volBall))) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hR0.le _)]
    _ = ENNReal.ofReal (M_dens * volBall) := by
        congr 1
        calc R ^ (-(bcpExponent d m)) * ((M_dens * R ^ (2 / (m - 1))) * (R ^ d * volBall))
            = M_dens * volBall * (R ^ (-(bcpExponent d m)) * (R ^ (2 / (m - 1)) * R ^ d)) := by
              ring
          _ = M_dens * volBall := by rw [hexp_cancel, mul_one]

/-- Any continuous nonnegative pressure `v₀ : ℝ^d → ℝ` (`m > 1`) with quadratic growth
`v₀(x) ≤ C (‖x‖² + 1)` induces an initial density `scaledDensity m ∘ v₀` in `InBCPClass d m`. -/
theorem inBCPClass_of_pressure_quadratic_growth {d : ℕ} {m C : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 1 < m) (hC : 0 ≤ C) (hcont : Continuous v₀) (hnonneg : ∀ x, 0 ≤ v₀ x)
    (hgrowth : ∀ x, v₀ x ≤ C * (‖x‖ ^ 2 + 1)) :
    InBCPClass d m (fun x ↦ scaledDensity m (v₀ x)) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hu_cont : Continuous (fun x ↦ scaledDensity m (v₀ x)) := by
    have heq : (fun x ↦ scaledDensity m (v₀ x)) = fun x ↦ (v₀ x / m) ^ (1 / (m - 1)) := by
      ext x; rw [scaledDensity_def]
    rw [heq]
    exact (hcont.div_const m).rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hm1.le)
  refine ⟨hu_cont.locallyIntegrable, fun x ↦ scaledDensity_nonneg hm (hnonneg x), 1, le_rfl, ?_⟩
  exact lt_of_le_of_lt (bcpNorm_le_of_pressure_quadratic_growth hm hC hnonneg hgrowth)
    ENNReal.ofReal_lt_top

/-- In positive dimension `[NeZero d]`, if `v₀(x) > c (‖x‖² + 1)` with `c > 0`, then the
recovered density `scaledDensity m ∘ v₀` has strictly positive asymptotic BCP seminorm. -/
theorem bcpLimNorm_pos_of_quadratic_lower_bound {d : ℕ} [NeZero d] {m c : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hm : 1 < m) (hc : 0 < c)
    (hlb : ∀ x, c * (‖x‖ ^ 2 + 1) < v₀ x) :
    0 < bcpLimNorm d m (fun x ↦ scaledDensity m (v₀ x)) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm_pos : 0 < m := by linarith
  let ballVolConst : ℝ := (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hball_pos : 0 < ballVolConst := div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
    (Real.Gamma_pos_of_pos (by positivity))
  have h2d_gt : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (NeZero.ne d)
  have hann_frac_pos : 0 < 1 - (1 / (2 : ℝ)) ^ d := by
    rw [one_div, inv_pow]
    linarith [inv_lt_one_of_one_lt₀ h2d_gt]
  let K₀ : ℝ := (c / (4 * m)) ^ (1 / (m - 1)) * (ballVolConst * (1 - (1 / (2 : ℝ)) ^ d))
  have hK₀_pos : 0 < K₀ :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (mul_pos hball_pos hann_frac_pos)
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hK₀_pos) ?_
  rw [bcpLimNorm_def]
  refine le_iInf₂ fun r _ ↦ ?_
  rw [bcpNorm_def]
  let R : ℝ := max r 0 + 1
  have hR_gt : r < R := by linarith [le_max_left r 0]
  have hR0 : 0 < R := by linarith [le_max_right r 0]
  refine le_iSup₂_of_le R hR_gt ?_
  let A : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R / 2)
  have hA_sub : A ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := Set.sdiff_subset
  have hA_meas : MeasurableSet A :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hpt : ∀ x ∈ A, (c / (4 * m)) ^ (1 / (m - 1)) * R ^ (2 / (m - 1)) ≤
      |scaledDensity m (v₀ x)| := by
    intro x hx
    have hx_ge : R / 2 < ‖x‖ := by
      have hnot : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R / 2) := hx.2
      simpa [Metric.mem_closedBall, dist_zero_right] using hnot
    have hvx : (c / 4) * R ^ 2 ≤ v₀ x := by
      have h1 := hlb x
      have h2 : (R / 2) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      nlinarith [sq_nonneg R, mul_le_mul_of_nonneg_left h2 hc.le]
    have hdiv : (c / (4 * m)) * R ^ 2 ≤ v₀ x / m :=
      (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hvx hm_pos.le)
    have hrpow : ((c / (4 * m)) * R ^ 2) ^ (1 / (m - 1)) ≤ (v₀ x / m) ^ (1 / (m - 1)) :=
      Real.rpow_le_rpow (by positivity) hdiv (one_div_nonneg.mpr hm1.le)
    have hvx_nonneg : 0 ≤ v₀ x / m :=
      le_trans (mul_nonneg (div_nonneg hc.le (by positivity)) (sq_nonneg R)) hdiv
    rw [scaledDensity_def, abs_of_nonneg (Real.rpow_nonneg hvx_nonneg _)]
    calc (c / (4 * m)) ^ (1 / (m - 1)) * R ^ (2 / (m - 1))
        = (c / (4 * m)) ^ (1 / (m - 1)) * (R ^ 2) ^ (1 / (m - 1)) := by
          congr 1; rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le]; ring_nf
      _ = ((c / (4 * m)) * R ^ 2) ^ (1 / (m - 1)) :=
          (Real.mul_rpow (by positivity) (sq_nonneg R)).symm
      _ ≤ (v₀ x / m) ^ (1 / (m - 1)) := hrpow
  have hvolA : volume A = ENNReal.ofReal (R ^ d * (ballVolConst * (1 - (1 / (2 : ℝ)) ^ d))) := by
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R / 2) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
      Metric.closedBall_subset_closedBall (by linarith)
    have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R / 2)) ≠ ⊤ :=
      MeasureTheory.measure_closedBall_lt_top.ne
    rw [measure_sdiff hsub Metric.isClosed_closedBall.nullMeasurableSet hfin,
      EuclideanSpace.volume_closedBall (ι := Fin d) 0 R,
      EuclideanSpace.volume_closedBall (ι := Fin d) 0 (R / 2), Fintype.card_fin,
      ← ENNReal.ofReal_pow hR0.le, ← ENNReal.ofReal_pow (by linarith : 0 ≤ R / 2),
      ← ENNReal.ofReal_mul (pow_nonneg hR0.le d),
      ← ENNReal.ofReal_mul (pow_nonneg (by linarith : 0 ≤ R / 2) d)]
    have h2 : 0 ≤ (R / 2) ^ d * ballVolConst :=
      mul_nonneg (pow_nonneg (by linarith) d) hball_pos.le
    rw [← ENNReal.ofReal_sub _ h2]
    congr 1
    change R ^ d * ballVolConst - (R / 2) ^ d * ballVolConst =
      R ^ d * (ballVolConst * (1 - (1 / (2 : ℝ)) ^ d))
    have hpow : (R / 2) ^ d = R ^ d * (1 / (2 : ℝ)) ^ d := by
      rw [div_eq_mul_inv, mul_pow, one_div]
    rw [hpow]; ring
  have hint : ENNReal.ofReal ((c / (4 * m)) ^ (1 / (m - 1)) * R ^ (2 / (m - 1))) * volume A ≤
      ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ENNReal.ofReal |scaledDensity m (v₀ x)| := by
    calc ENNReal.ofReal ((c / (4 * m)) ^ (1 / (m - 1)) * R ^ (2 / (m - 1))) * volume A
        = ∫⁻ _ in A,
            ENNReal.ofReal ((c / (4 * m)) ^ (1 / (m - 1)) * R ^ (2 / (m - 1))) :=
          (setLIntegral_const A _).symm
      _ ≤ ∫⁻ x in A, ENNReal.ofReal |scaledDensity m (v₀ x)| :=
          setLIntegral_mono_ae' hA_meas (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal (hpt x hx))
      _ ≤ ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ENNReal.ofReal |scaledDensity m (v₀ x)| :=
          lintegral_mono_set hA_sub
  have hexp_cancel : R ^ (-(bcpExponent d m)) * (R ^ (2 / (m - 1)) * R ^ d) = 1 := by
    rw [← Real.rpow_natCast R d, ← Real.rpow_add hR0, ← Real.rpow_add hR0, bcpExponent_def]
    have hsum : -((d : ℝ) + 2 / (m - 1)) + (2 / (m - 1) + (d : ℝ)) = 0 := by ring
    rw [hsum, Real.rpow_zero]
  calc ENNReal.ofReal K₀
      = ENNReal.ofReal (R ^ (-(bcpExponent d m)) *
          (((c / (4 * m)) ^ (1 / (m - 1)) * R ^ (2 / (m - 1))) *
            (R ^ d * (ballVolConst * (1 - (1 / (2 : ℝ)) ^ d))))) := by
          congr 1
          calc K₀ = K₀ * 1 := (mul_one K₀).symm
            _ = K₀ * (R ^ (-(bcpExponent d m)) * (R ^ (2 / (m - 1)) * R ^ d)) := by
                rw [hexp_cancel]
            _ = _ := by dsimp only [K₀]; ring
    _ = ENNReal.ofReal (R ^ (-(bcpExponent d m))) *
          (ENNReal.ofReal ((c / (4 * m)) ^ (1 / (m - 1)) * R ^ (2 / (m - 1))) * volume A) := by
          rw [hvolA, ENNReal.ofReal_mul (Real.rpow_nonneg hR0.le _),
            ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (R ^ (-(bcpExponent d m))) *
          ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ENNReal.ofReal |scaledDensity m (v₀ x)| := by gcongr

/-- In positive dimension `[NeZero d]`, if `v₀(x) > c (‖x‖² + 1)` (`c > 0`, `m > 1`), then the
BCP maximal existence time `bcpTime c₁ d m (scaledDensity m ∘ v₀)` is finite. -/
theorem bcpTime_lt_top_of_quadratic_lower_bound {c₁ : ℝ} {d : ℕ} [NeZero d] {m c : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hm : 1 < m) (hc : 0 < c)
    (hlb : ∀ x, c * (‖x‖ ^ 2 + 1) < v₀ x) :
    bcpTime c₁ d m (fun x ↦ scaledDensity m (v₀ x)) < ⊤ := by
  rw [bcpTime_def]
  have hpos : 0 < bcpLimNorm d m (fun x ↦ scaledDensity m (v₀ x)) :=
    bcpLimNorm_pos_of_quadratic_lower_bound hm hc hlb
  have hden_pos : 0 < (bcpLimNorm d m (fun x ↦ scaledDensity m (v₀ x))) ^ (m - 1) :=
    ENNReal.rpow_pos_of_nonneg hpos (sub_pos.mpr hm).le
  exact ENNReal.div_lt_top ENNReal.ofReal_ne_top hden_pos.ne'

/-! ### 3. Sharpness Counterexamples (under standard Lean axioms) for `InBCPClass` -/

/-- A negative constant function fails `InBCPClass` in any dimension `d`. -/
theorem not_inBCPClass_neg_one (d : ℕ) (m : ℝ) :
    ¬ InBCPClass d m (fun _ : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ)) := by
  rintro ⟨_, hnonneg, _⟩
  linarith [hnonneg 0]

/-- **Sharpness of quadratic pressure growth**: in positive dimension `[NeZero d]` (`m > 1`), the
quartic smooth positive pressure `v₀(x) = (‖x‖² + 1)²` violates the quadratic growth threshold of
Bénilan–Crandall–Pierre: its recovered density has infinite BCP seminorm `bcpNorm d m r = ⊤` for
every `r : ℝ`. -/
theorem bcpNorm_eq_top_of_superquadratic_pressure {d : ℕ} [NeZero d] {m : ℝ} (hm : 1 < m)
    (r : ℝ) :
    bcpNorm d m r (fun x : EuclideanSpace ℝ (Fin d) ↦ scaledDensity m ((‖x‖ ^ 2 + 1) ^ 2)) = ⊤ := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm_pos : 0 < m := by linarith
  let ballVolConst : ℝ := (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hball_pos : 0 < ballVolConst := div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
    (Real.Gamma_pos_of_pos (by positivity))
  have h2d_gt : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (NeZero.ne d)
  have hann_frac_pos : 0 < 1 - (1 / (2 : ℝ)) ^ d := by
    rw [one_div, inv_pow]
    linarith [inv_lt_one_of_one_lt₀ h2d_gt]
  let c₀ : ℝ := (1 / (16 * m)) ^ (1 / (m - 1)) * (ballVolConst * (1 - (1 / (2 : ℝ)) ^ d))
  have hc₀_pos : 0 < c₀ :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (mul_pos hball_pos hann_frac_pos)
  refine ENNReal.eq_top_of_forall_nnreal_le fun B ↦ ?_
  let M_real : ℝ := max 1 ((B : ℝ) / c₀ + 1)
  have hM_pos : 0 < M_real := lt_of_lt_of_le one_pos (le_max_left _ _)
  let R : ℝ := max (max r 1 + 1) (M_real ^ ((m - 1) / 2))
  have hR_gt : r < R := lt_of_lt_of_le (by linarith [le_max_left r 1]) (le_max_left _ _)
  have hR_ge1 : 1 ≤ R := le_trans (by linarith [le_max_right r 1]) (le_max_left _ _)
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR_ge1
  have hR_pow : M_real ≤ R ^ (2 / (m - 1)) := by
    have hge : M_real ^ ((m - 1) / 2) ≤ R := le_max_right _ _
    calc M_real = (M_real ^ ((m - 1) / 2)) ^ (2 / (m - 1)) := by
          rw [← Real.rpow_mul hM_pos.le]
          have hexp : (m - 1) / 2 * (2 / (m - 1)) = 1 := by field_simp [hm1.ne']
          rw [hexp, Real.rpow_one]
      _ ≤ R ^ (2 / (m - 1)) := Real.rpow_le_rpow (by positivity) hge (div_nonneg zero_le_two hm1.le)
  let A : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R / 2)
  have hA_sub : A ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := Set.sdiff_subset
  have hA_meas : MeasurableSet A :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hpt : ∀ x ∈ A, (1 / (16 * m)) ^ (1 / (m - 1)) * R ^ (4 / (m - 1)) ≤
      |scaledDensity m ((‖x‖ ^ 2 + 1) ^ 2)| := by
    intro x hx
    have hx_ge : R / 2 < ‖x‖ := by
      have hnot : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R / 2) := hx.2
      simpa [Metric.mem_closedBall, dist_zero_right] using hnot
    have hx2 : R ^ 2 / 4 ≤ ‖x‖ ^ 2 + 1 := by nlinarith [norm_nonneg x]
    have hvx : R ^ 4 / 16 ≤ (‖x‖ ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg R]
    have hdiv : (1 / (16 * m)) * R ^ 4 ≤ (‖x‖ ^ 2 + 1) ^ 2 / m :=
      (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hvx hm_pos.le)
    have hrpow : ((1 / (16 * m)) * R ^ 4) ^ (1 / (m - 1)) ≤
        ((‖x‖ ^ 2 + 1) ^ 2 / m) ^ (1 / (m - 1)) :=
      Real.rpow_le_rpow (by positivity) hdiv (one_div_nonneg.mpr hm1.le)
    rw [scaledDensity_def, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc (1 / (16 * m)) ^ (1 / (m - 1)) * R ^ (4 / (m - 1))
        = (1 / (16 * m)) ^ (1 / (m - 1)) * (R ^ 4) ^ (1 / (m - 1)) := by
          congr 1; rw [← Real.rpow_natCast R 4, ← Real.rpow_mul hR0.le]; ring_nf
      _ = ((1 / (16 * m)) * R ^ 4) ^ (1 / (m - 1)) :=
          (Real.mul_rpow (by positivity) (by positivity)).symm
      _ ≤ ((‖x‖ ^ 2 + 1) ^ 2 / m) ^ (1 / (m - 1)) := hrpow
  have hvolA : volume A = ENNReal.ofReal (R ^ d * (ballVolConst * (1 - (1 / (2 : ℝ)) ^ d))) := by
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R / 2) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
      Metric.closedBall_subset_closedBall (by linarith)
    have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R / 2)) ≠ ⊤ :=
      MeasureTheory.measure_closedBall_lt_top.ne
    rw [measure_sdiff hsub Metric.isClosed_closedBall.nullMeasurableSet hfin,
      EuclideanSpace.volume_closedBall (ι := Fin d) 0 R,
      EuclideanSpace.volume_closedBall (ι := Fin d) 0 (R / 2), Fintype.card_fin,
      ← ENNReal.ofReal_pow hR0.le, ← ENNReal.ofReal_pow (by linarith : 0 ≤ R / 2),
      ← ENNReal.ofReal_mul (pow_nonneg hR0.le d),
      ← ENNReal.ofReal_mul (pow_nonneg (by linarith : 0 ≤ R / 2) d)]
    have h2 : 0 ≤ (R / 2) ^ d * ballVolConst :=
      mul_nonneg (pow_nonneg (by linarith) d) hball_pos.le
    rw [← ENNReal.ofReal_sub _ h2]
    congr 1
    change R ^ d * ballVolConst - (R / 2) ^ d * ballVolConst =
      R ^ d * (ballVolConst * (1 - (1 / (2 : ℝ)) ^ d))
    have hpow : (R / 2) ^ d = R ^ d * (1 / (2 : ℝ)) ^ d := by
      rw [div_eq_mul_inv, mul_pow, one_div]
    rw [hpow]; ring
  have hint : ENNReal.ofReal ((1 / (16 * m)) ^ (1 / (m - 1)) * R ^ (4 / (m - 1))) * volume A ≤
      ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ENNReal.ofReal |scaledDensity m ((‖x‖ ^ 2 + 1) ^ 2)| := by
    calc ENNReal.ofReal ((1 / (16 * m)) ^ (1 / (m - 1)) * R ^ (4 / (m - 1))) * volume A
        = ∫⁻ _ in A, ENNReal.ofReal ((1 / (16 * m)) ^ (1 / (m - 1)) * R ^ (4 / (m - 1))) :=
          (setLIntegral_const A _).symm
      _ ≤ ∫⁻ x in A, ENNReal.ofReal |scaledDensity m ((‖x‖ ^ 2 + 1) ^ 2)| :=
          setLIntegral_mono_ae' hA_meas (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal (hpt x hx))
      _ ≤ ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ENNReal.ofReal |scaledDensity m ((‖x‖ ^ 2 + 1) ^ 2)| :=
          lintegral_mono_set hA_sub
  have hexp_rem : R ^ (-(bcpExponent d m)) * (R ^ (4 / (m - 1)) * R ^ d) = R ^ (2 / (m - 1)) := by
    rw [← Real.rpow_natCast R d, ← Real.rpow_add hR0, ← Real.rpow_add hR0, bcpExponent_def]
    have hsum : -((d : ℝ) + 2 / (m - 1)) + (4 / (m - 1) + (d : ℝ)) = 2 / (m - 1) := by ring
    rw [hsum]
  have hB_le : (B : ℝ) ≤ c₀ * R ^ (2 / (m - 1)) := by
    have hM_gt : (B : ℝ) / c₀ < M_real :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have h1 : (B : ℝ) < c₀ * M_real := (div_lt_iff₀' hc₀_pos).mp hM_gt
    exact (lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hR_pow hc₀_pos.le)).le
  calc (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (c₀ * R ^ (2 / (m - 1))) := ENNReal.ofReal_le_ofReal hB_le
    _ = ENNReal.ofReal (R ^ (-(bcpExponent d m)) *
          (((1 / (16 * m)) ^ (1 / (m - 1)) * R ^ (4 / (m - 1))) *
            (R ^ d * (ballVolConst * (1 - (1 / (2 : ℝ)) ^ d))))) := by
        congr 1
        calc c₀ * R ^ (2 / (m - 1))
            = c₀ * (R ^ (-(bcpExponent d m)) * (R ^ (4 / (m - 1)) * R ^ d)) := by rw [hexp_rem]
          _ = _ := by dsimp only [c₀]; ring
    _ = ENNReal.ofReal (R ^ (-(bcpExponent d m))) *
          (ENNReal.ofReal ((1 / (16 * m)) ^ (1 / (m - 1)) * R ^ (4 / (m - 1))) * volume A) := by
        rw [hvolA, ENNReal.ofReal_mul (Real.rpow_nonneg hR0.le _),
          ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (R ^ (-(bcpExponent d m))) *
          ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ENNReal.ofReal |scaledDensity m ((‖x‖ ^ 2 + 1) ^ 2)| := by gcongr
    _ ≤ bcpNorm d m r (fun x ↦ scaledDensity m ((‖x‖ ^ 2 + 1) ^ 2)) := by
        rw [bcpNorm_def]; exact le_iSup₂_of_le R hR_gt le_rfl

/-- Consequently, in positive dimension `[NeZero d]` (`m > 1`), the smooth strictly positive
superquadratic pressure `v₀(x) = (‖x‖² + 1)²` fails `InBCPClass d m (scaledDensity m ∘ v₀)`. -/
theorem not_inBCPClass_superquadratic_pressure {d : ℕ} [NeZero d] {m : ℝ} (hm : 1 < m) :
    ¬ InBCPClass d m (fun x : EuclideanSpace ℝ (Fin d) ↦ scaledDensity m ((‖x‖ ^ 2 + 1) ^ 2)) := by
  rintro ⟨_, _, r, _, hlt⟩
  rw [bcpNorm_eq_top_of_superquadratic_pressure hm r] at hlt
  exact lt_irrefl _ hlt

end BCPSpaceAndPressure

end PorousMedium
