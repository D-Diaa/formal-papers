module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovGenerator
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Overdamped Langevin Operators, Gibbs Densities, and Weighted Integration by Parts

This module formalizes the forward Fokker--Planck operator, the overdamped Langevin infinitesimal
generator and its negative, and the unnormalized Boltzmann--Gibbs invariant density on
`EuclideanSpace ℝ (Fin d)` (`Euc(d)`), together with coordinate divergence calculus, the
Kolmogorov backward operator identification, stationarity of the Gibbs density, pointwise Lagrange
identities, the compact-support Euclidean divergence theorem, $L^2$-adjointness, the weighted
$L^2(\pi)$ Dirichlet form, spectral orthogonality and positivity for weighted $H^1(\pi)$
eigenfunctions, and concrete one-dimensional non-vacuity and sign-sharpness witnesses.

## Main declarations

* `PaperLib.ProbabilityTheory.langevinFokkerPlanckOp` (`_def`, `_apply`, `_neg_vol`, `_zero_right`,
  `_add_right`, `_smul_right`): forward Fokker--Planck operator `div (ρ • ∇V) + (σ^2 / 2) * Δρ`.
* `PaperLib.ProbabilityTheory.langevinGen`, `PaperLib.ProbabilityTheory.langevinNegGen`: overdamped
  Langevin generator `-⟪∇V, ∇u⟫ + (σ^2 / 2) * Δu` and its negative, with linearity and sign API.
* `PaperLib.ProbabilityTheory.gibbsDensityRV`: unnormalized Boltzmann--Gibbs density
  `exp (-2 * V x / σ^2)` with positivity, `ContDiff` preservation, and explicit gradient formula.
* `PaperLib.ProbabilityTheory.fderivDivergence_zero`,
  `PaperLib.ProbabilityTheory.fderivDivergence_const`,
  `PaperLib.ProbabilityTheory.fderivDivergence_add`,
  `PaperLib.ProbabilityTheory.fderivDivergence_sub`,
  `PaperLib.ProbabilityTheory.fderivDivergence_smul_const`,
  `PaperLib.ProbabilityTheory.fderivDivergence_scalar_smul`,
  `PaperLib.ProbabilityTheory.fderivDivergence_gradient_eq_laplacian`,
  `PaperLib.ProbabilityTheory.kolmogorovOperator_overdamped_eq_langevinGen`,
  `PaperLib.ProbabilityTheory.neg_kolmogorovOperator_overdamped_eq_langevinNegGen`: divergence
  calculus and bridge to `kolmogorovOperator`.
* `PaperLib.ProbabilityTheory.gradient_gibbsDensityRV_add_drift`,
  `PaperLib.ProbabilityTheory.langevinFokkerPlanckOp_gibbsDensityRV_eq_zero`,
  `PaperLib.ProbabilityTheory.gibbsDensityRV_mul_langevinNegGen_eq`,
  `PaperLib.ProbabilityTheory.mul_langevinFokkerPlanckOp_sub_mul_langevinGen_eq`: Gibbs stationarity
  and pointwise Lagrange identities.
* `PaperLib.ProbabilityTheory.integral_fderivDivergence_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_mul_langevinFokkerPlanckOp_sub_mul_langevinGen_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_mul_langevinFokkerPlanckOp_eq`,
  `PaperLib.ProbabilityTheory.integral_mul_langevinNegGen_mul_gibbs_eq`,
  `PaperLib.ProbabilityTheory.integral_langevinNegGen_mul_mul_gibbs_eq`,
  `PaperLib.ProbabilityTheory.integral_self_mul_langevinNegGen_mul_gibbs_nonneg`,
  `PaperLib.ProbabilityTheory.integral_mul_gibbs_eq_zero_of_langevinNegGen_eq_smul`,
  `PaperLib.ProbabilityTheory.nonneg_of_langevinNegGen_eq_smul`,
  `PaperLib.ProbabilityTheory.pos_of_langevinNegGen_eq_smul`: global integration by parts,
  Dirichlet form, and eigenfunction spectral properties.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Gradient InnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Coordinate divergence calculus and Laplacian bridge -/

section DivergenceCalculus

variable {d : ℕ}

private lemma contDiffAt_gradient {u : Euc(d) → ℝ} {x : Euc(d)} (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (gradient u) x :=
  (InnerProductSpace.toDual ℝ Euc(d)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
    x (hu.fderiv_right (m := 1) (by norm_num))

private lemma differentiableAt_gradient {u : Euc(d) → ℝ} {x : Euc(d)} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (gradient u) x :=
  (contDiffAt_gradient hu).differentiableAt one_ne_zero

private lemma contDiff_gradient {u : Euc(d) → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (gradient u) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_gradient (hu.contDiffAt (x := x))

private lemma gradient_coord_eq_fderiv (u : Euc(d) → ℝ) (y : Euc(d)) (j : Fin d) :
    gradient u y j = fderiv ℝ u y (EuclideanSpace.single j 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial]

private lemma differentiableAt_coord {F : Euc(d) → Euc(d)} {x : Euc(d)}
    (hF : DifferentiableAt ℝ F x) (j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ F y j) x :=
  (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).differentiableAt.comp x hF

/-- The coordinate divergence of the zero vector field vanishes everywhere. -/
@[simp] theorem fderivDivergence_zero (x : Euc(d)) :
    MeasureTheory.fderivDivergence (0 : Euc(d) → Euc(d)) x = 0 := by
  simp [MeasureTheory.fderivDivergence_apply]

/-- The coordinate divergence of any constant vector field vanishes everywhere. -/
@[simp] theorem fderivDivergence_const (c : Euc(d)) (x : Euc(d)) :
    MeasureTheory.fderivDivergence (fun _ ↦ c) x = 0 := by
  simp [MeasureTheory.fderivDivergence_apply]

/-- Additivity of `MeasureTheory.fderivDivergence` at a point of differentiability. -/
theorem fderivDivergence_add {F G : Euc(d) → Euc(d)} {x : Euc(d)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    MeasureTheory.fderivDivergence (fun y ↦ F y + G y) x =
      MeasureTheory.fderivDivergence F x + MeasureTheory.fderivDivergence G x := by
  rw [MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply,
    MeasureTheory.fderivDivergence_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y : Euc(d) ↦ (F y + G y) j) = (fun y ↦ F y j) + (fun y ↦ G y j) := rfl
  rw [hfun, fderiv_add (differentiableAt_coord hF j) (differentiableAt_coord hG j), add_apply]

/-- Subtraction formula for `MeasureTheory.fderivDivergence` at a point of differentiability. -/
theorem fderivDivergence_sub {F G : Euc(d) → Euc(d)} {x : Euc(d)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    MeasureTheory.fderivDivergence (fun y ↦ F y - G y) x =
      MeasureTheory.fderivDivergence F x - MeasureTheory.fderivDivergence G x := by
  rw [MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply,
    MeasureTheory.fderivDivergence_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y : Euc(d) ↦ (F y - G y) j) = (fun y ↦ F y j) - (fun y ↦ G y j) := rfl
  rw [hfun, fderiv_sub (differentiableAt_coord hF j) (differentiableAt_coord hG j), sub_apply]

/-- Constant scalar-multiplication homogeneity of `MeasureTheory.fderivDivergence`. -/
theorem fderivDivergence_smul_const (c : ℝ) {F : Euc(d) → Euc(d)} {x : Euc(d)}
    (hF : DifferentiableAt ℝ F x) :
    MeasureTheory.fderivDivergence (fun y ↦ c • F y) x =
      c * MeasureTheory.fderivDivergence F x := by
  rw [MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y : Euc(d) ↦ (c • F y) j) = c • (fun y ↦ F y j) := rfl
  rw [hfun, fderiv_const_smul (differentiableAt_coord hF j) c, smul_apply, smul_eq_mul]

/-- Product rule for the coordinate divergence of a scalar-valued function times a vector field:
`div(φ • F)(x) = ⟪∇φ(x), F(x)⟫ + φ(x) * div(F)(x)`. -/
theorem fderivDivergence_scalar_smul {φ : Euc(d) → ℝ} {F : Euc(d) → Euc(d)} {x : Euc(d)}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    MeasureTheory.fderivDivergence (fun y ↦ φ y • F y) x =
      @inner ℝ _ _ (gradient φ x) (F x) + φ x * MeasureTheory.fderivDivergence F x := by
  rw [MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply]
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ (φ y • F y) j) x (EuclideanSpace.single j 1) =
        gradient φ x j * F x j +
          φ x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := fun j ↦ by
    have hfun : (fun y : Euc(d) ↦ (φ y • F y) j) = fun y ↦ φ y * F y j := rfl
    rw [hfun, (hφ.hasFDerivAt.fun_mul (differentiableAt_coord hF j).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← gradient_coord_eq_fderiv]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1; rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- For every `u` that is `C²` at `x`, the coordinate divergence of `gradient u` equals the
Euclidean Laplacian `Laplacian.laplacian u x`. -/
theorem fderivDivergence_gradient_eq_laplacian {u : Euc(d) → ℝ} {x : Euc(d)}
    (hu : ContDiffAt ℝ 2 u x) :
    MeasureTheory.fderivDivergence (gradient u) x = Laplacian.laplacian u x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [MeasureTheory.fderivDivergence_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let ev : (Euc(d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  have hcoord : (fun y ↦ gradient u y j) = ev ∘ fderiv ℝ u := by
    funext y
    change gradient u y j = fderiv ℝ u y (EuclideanSpace.single j 1)
    rw [← toDual_gradient (𝕜 := ℝ) (F := Euc(d)), InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
  rw [hcoord, (ev.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  rfl

end DivergenceCalculus

/-! ### 2. Fokker--Planck operator, Langevin generator, and Gibbs density -/

section Operators

variable {d : ℕ}

/-- Forward Fokker--Planck differential operator on `EuclideanSpace ℝ (Fin d)`:
`(ℒ_{V,σ} ρ)(x) = div(ρ • ∇V)(x) + (σ^2 / 2) * Δρ(x)`. -/
def langevinFokkerPlanckOp (V : Euc(d) → ℝ) (σ : ℝ) (ρ : Euc(d) → ℝ) (x : Euc(d)) : ℝ :=
  MeasureTheory.fderivDivergence (fun y ↦ ρ y • gradient V y) x +
    (σ ^ 2 / 2) * Laplacian.laplacian ρ x

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.langevinFokkerPlanckOp`. -/
theorem langevinFokkerPlanckOp_def (V : Euc(d) → ℝ) (σ : ℝ) (ρ : Euc(d) → ℝ) :
    langevinFokkerPlanckOp V σ ρ = fun x ↦
      MeasureTheory.fderivDivergence (fun y ↦ ρ y • gradient V y) x +
        (σ ^ 2 / 2) * Laplacian.laplacian ρ x := by ext x; rw [langevinFokkerPlanckOp]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.langevinFokkerPlanckOp`. -/
@[grind =]
theorem langevinFokkerPlanckOp_apply (V : Euc(d) → ℝ) (σ : ℝ) (ρ : Euc(d) → ℝ) (x : Euc(d)) :
    langevinFokkerPlanckOp V σ ρ x =
      MeasureTheory.fderivDivergence (fun y ↦ ρ y • gradient V y) x +
        (σ ^ 2 / 2) * Laplacian.laplacian ρ x := by rw [langevinFokkerPlanckOp]

/-- Invariance of `langevinFokkerPlanckOp` under negating the volatility `σ`. -/
theorem langevinFokkerPlanckOp_neg_vol (V : Euc(d) → ℝ) (σ : ℝ) (ρ : Euc(d) → ℝ) (x : Euc(d)) :
    langevinFokkerPlanckOp V (-σ) ρ x = langevinFokkerPlanckOp V σ ρ x := by
  simp only [langevinFokkerPlanckOp_apply, neg_sq]

/-- `langevinFokkerPlanckOp` vanishes on the zero density. -/
theorem langevinFokkerPlanckOp_zero_right (V : Euc(d) → ℝ) (σ : ℝ) (x : Euc(d)) :
    langevinFokkerPlanckOp V σ 0 x = 0 := by
  have hlap : Laplacian.laplacian (0 : Euc(d) → ℝ) x = 0 := by
    rw [show (0 : Euc(d) → ℝ) = fun _ ↦ 0 from rfl, InnerProductSpace.laplacian_const]; rfl
  simp [langevinFokkerPlanckOp_apply, hlap]

/-- Additivity of `langevinFokkerPlanckOp` in the density argument. -/
theorem langevinFokkerPlanckOp_add_right (V : Euc(d) → ℝ) (σ : ℝ) {ρ₁ ρ₂ : Euc(d) → ℝ}
    {x : Euc(d)} (hV : DifferentiableAt ℝ (gradient V) x)
    (h₁ : ContDiffAt ℝ 2 ρ₁ x) (h₂ : ContDiffAt ℝ 2 ρ₂ x) :
    langevinFokkerPlanckOp V σ (ρ₁ + ρ₂) x =
      langevinFokkerPlanckOp V σ ρ₁ x + langevinFokkerPlanckOp V σ ρ₂ x := by
  have hd₁ : DifferentiableAt ℝ (fun y ↦ ρ₁ y • gradient V y) x :=
    (h₁.differentiableAt (by norm_num)).smul hV
  have hd₂ : DifferentiableAt ℝ (fun y ↦ ρ₂ y • gradient V y) x :=
    (h₂.differentiableAt (by norm_num)).smul hV
  have hsum : (fun y ↦ (ρ₁ + ρ₂) y • gradient V y) =
      fun y ↦ ρ₁ y • gradient V y + ρ₂ y • gradient V y := by funext y; simp [add_smul]
  simp only [langevinFokkerPlanckOp_apply, hsum, fderivDivergence_add hd₁ hd₂,
    h₁.laplacian_add h₂]
  ring

/-- Scalar-multiplication homogeneity of `langevinFokkerPlanckOp` in the density argument. -/
theorem langevinFokkerPlanckOp_smul_right (V : Euc(d) → ℝ) (σ c : ℝ) {ρ : Euc(d) → ℝ}
    {x : Euc(d)} (hV : DifferentiableAt ℝ (gradient V) x) (hρ : ContDiffAt ℝ 2 ρ x) :
    langevinFokkerPlanckOp V σ (c • ρ) x = c * langevinFokkerPlanckOp V σ ρ x := by
  have hd : DifferentiableAt ℝ (fun y ↦ ρ y • gradient V y) x :=
    (hρ.differentiableAt (by norm_num)).smul hV
  have hsmul : (fun y ↦ (c • ρ) y • gradient V y) = fun y ↦ c • (ρ y • gradient V y) := by
    funext y; simp [smul_smul]
  simp only [langevinFokkerPlanckOp_apply, hsmul, fderivDivergence_smul_const c hd,
    InnerProductSpace.laplacian_smul c hρ, smul_eq_mul]; ring

/-- Overdamped Langevin infinitesimal generator:
`(ℒ^+_{V,σ} u)(x) = -⟪∇V(x), ∇u(x)⟫ + (σ^2 / 2) * Δu(x)`. -/
def langevinGen (V : Euc(d) → ℝ) (σ : ℝ) (u : Euc(d) → ℝ) (x : Euc(d)) : ℝ :=
  -@inner ℝ _ _ (gradient V x) (gradient u x) + (σ ^ 2 / 2) * Laplacian.laplacian u x

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.langevinGen`. -/
theorem langevinGen_def (V : Euc(d) → ℝ) (σ : ℝ) (u : Euc(d) → ℝ) :
    langevinGen V σ u = fun x ↦ -@inner ℝ _ _ (gradient V x) (gradient u x) +
      (σ ^ 2 / 2) * Laplacian.laplacian u x := by ext x; rw [langevinGen]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.langevinGen`. -/
@[grind =]
theorem langevinGen_apply (V : Euc(d) → ℝ) (σ : ℝ) (u : Euc(d) → ℝ) (x : Euc(d)) :
    langevinGen V σ u x = -@inner ℝ _ _ (gradient V x) (gradient u x) +
      (σ ^ 2 / 2) * Laplacian.laplacian u x := by rw [langevinGen]

/-- `langevinGen` vanishes on constant observables. -/
theorem langevinGen_const (V : Euc(d) → ℝ) (σ c : ℝ) (x : Euc(d)) :
    langevinGen V σ (fun _ ↦ c) x = 0 := by
  simp [langevinGen_apply, InnerProductSpace.laplacian_const]

/-- Invariance of `langevinGen` under negating the volatility `σ`. -/
theorem langevinGen_neg_vol (V : Euc(d) → ℝ) (σ : ℝ) (u : Euc(d) → ℝ) (x : Euc(d)) :
    langevinGen V (-σ) u x = langevinGen V σ u x := by simp only [langevinGen_apply, neg_sq]

/-- Additivity of `langevinGen` in the observable argument. -/
theorem langevinGen_add_right (V : Euc(d) → ℝ) (σ : ℝ) {u₁ u₂ : Euc(d) → ℝ} {x : Euc(d)}
    (h₁ : ContDiffAt ℝ 2 u₁ x) (h₂ : ContDiffAt ℝ 2 u₂ x) :
    langevinGen V σ (u₁ + u₂) x = langevinGen V σ u₁ x + langevinGen V σ u₂ x := by
  have hg : gradient (u₁ + u₂) x = gradient u₁ x + gradient u₂ x := by
    simp only [gradient, fderiv_add (h₁.differentiableAt (by norm_num))
      (h₂.differentiableAt (by norm_num)), map_add]
  simp only [langevinGen_apply, hg, inner_add_right, h₁.laplacian_add h₂]; ring

/-- Scalar-multiplication homogeneity of `langevinGen` in the observable argument. -/
theorem langevinGen_smul_right (V : Euc(d) → ℝ) (σ c : ℝ) {u : Euc(d) → ℝ} {x : Euc(d)}
    (hu : ContDiffAt ℝ 2 u x) : langevinGen V σ (c • u) x = c * langevinGen V σ u x := by
  have hg : gradient (c • u) x = c • gradient u x := by
    simp only [gradient, fderiv_const_smul (hu.differentiableAt (by norm_num)) c, map_smul]
  simp only [langevinGen_apply, hg, inner_smul_right,
    InnerProductSpace.laplacian_smul c hu, smul_eq_mul]; ring

/-- Negative overdamped Langevin generator `(ℒ*_{V,σ} u)(x) = -(ℒ^+_{V,σ} u)(x)`. -/
def langevinNegGen (V : Euc(d) → ℝ) (σ : ℝ) (u : Euc(d) → ℝ) (x : Euc(d)) : ℝ :=
  -langevinGen V σ u x

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.langevinNegGen`. -/
theorem langevinNegGen_def (V : Euc(d) → ℝ) (σ : ℝ) (u : Euc(d) → ℝ) :
    langevinNegGen V σ u = fun x ↦ -langevinGen V σ u x := by ext x; rw [langevinNegGen]

/-- Characterization of `langevinNegGen` in terms of `langevinGen`. -/
theorem langevinNegGen_eq_neg_langevinGen (V : Euc(d) → ℝ) (σ : ℝ) (u : Euc(d) → ℝ)
    (x : Euc(d)) : langevinNegGen V σ u x = -langevinGen V σ u x := by rw [langevinNegGen]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.langevinNegGen`. -/
@[grind =]
theorem langevinNegGen_apply (V : Euc(d) → ℝ) (σ : ℝ) (u : Euc(d) → ℝ) (x : Euc(d)) :
    langevinNegGen V σ u x =
      @inner ℝ _ _ (gradient V x) (gradient u x) - (σ ^ 2 / 2) * Laplacian.laplacian u x := by
  rw [langevinNegGen_eq_neg_langevinGen, langevinGen_apply]; ring

/-- `langevinNegGen` vanishes on constant observables. -/
theorem langevinNegGen_const (V : Euc(d) → ℝ) (σ c : ℝ) (x : Euc(d)) :
    langevinNegGen V σ (fun _ ↦ c) x = 0 := by
  rw [langevinNegGen_eq_neg_langevinGen, langevinGen_const, neg_zero]

/-- Invariance of `langevinNegGen` under negating the volatility `σ`. -/
theorem langevinNegGen_neg_vol (V : Euc(d) → ℝ) (σ : ℝ) (u : Euc(d) → ℝ) (x : Euc(d)) :
    langevinNegGen V (-σ) u x = langevinNegGen V σ u x := by
  simp only [langevinNegGen_eq_neg_langevinGen, langevinGen_neg_vol]

/-- Additivity of `langevinNegGen` in the observable argument. -/
theorem langevinNegGen_add_right (V : Euc(d) → ℝ) (σ : ℝ) {u₁ u₂ : Euc(d) → ℝ} {x : Euc(d)}
    (h₁ : ContDiffAt ℝ 2 u₁ x) (h₂ : ContDiffAt ℝ 2 u₂ x) :
    langevinNegGen V σ (u₁ + u₂) x = langevinNegGen V σ u₁ x + langevinNegGen V σ u₂ x := by
  simp only [langevinNegGen_eq_neg_langevinGen, langevinGen_add_right V σ h₁ h₂]; ring

/-- Scalar-multiplication homogeneity of `langevinNegGen` in the observable argument. -/
theorem langevinNegGen_smul_right (V : Euc(d) → ℝ) (σ c : ℝ) {u : Euc(d) → ℝ} {x : Euc(d)}
    (hu : ContDiffAt ℝ 2 u x) : langevinNegGen V σ (c • u) x = c * langevinNegGen V σ u x := by
  simp only [langevinNegGen_eq_neg_langevinGen, langevinGen_smul_right V σ c hu]; ring

/-- Unnormalized Boltzmann--Gibbs density `π_{V,σ}(x) = exp(-2 * V(x) / σ^2)`. -/
def gibbsDensityRV (V : Euc(d) → ℝ) (σ : ℝ) (x : Euc(d)) : ℝ := Real.exp (-2 * V x / σ ^ 2)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.gibbsDensityRV`. -/
theorem gibbsDensityRV_def (V : Euc(d) → ℝ) (σ : ℝ) :
    gibbsDensityRV V σ = fun x ↦ Real.exp (-2 * V x / σ ^ 2) := by ext x; rw [gibbsDensityRV]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.gibbsDensityRV`. -/
@[grind =]
theorem gibbsDensityRV_apply (V : Euc(d) → ℝ) (σ : ℝ) (x : Euc(d)) :
    gibbsDensityRV V σ x = Real.exp (-2 * V x / σ ^ 2) := by rw [gibbsDensityRV]

/-- Positivity of `gibbsDensityRV`. -/
theorem gibbsDensityRV_pos (V : Euc(d) → ℝ) (σ : ℝ) (x : Euc(d)) :
    0 < gibbsDensityRV V σ x := Real.exp_pos _

/-- Nonvanishing of `gibbsDensityRV`. -/
theorem gibbsDensityRV_ne_zero (V : Euc(d) → ℝ) (σ : ℝ) (x : Euc(d)) :
    gibbsDensityRV V σ x ≠ 0 := (gibbsDensityRV_pos V σ x).ne'

/-- Invariance of `gibbsDensityRV` under negating the volatility `σ`. -/
theorem gibbsDensityRV_neg_vol (V : Euc(d) → ℝ) (σ : ℝ) (x : Euc(d)) :
    gibbsDensityRV V (-σ) x = gibbsDensityRV V σ x := by simp only [gibbsDensityRV_apply, neg_sq]

/-- Smoothness preservation of `gibbsDensityRV`: if `V` is `C^n`, so is `gibbsDensityRV V σ`. -/
theorem contDiff_gibbsDensityRV {n : WithTop ℕ∞} {V : Euc(d) → ℝ} (σ : ℝ)
    (hV : ContDiff ℝ n V) : ContDiff ℝ n (gibbsDensityRV V σ) :=
  ((contDiff_const.mul hV).div_const (σ ^ 2)).exp

/-- Gradient of the Boltzmann--Gibbs density: `∇π(x) = (-2 / σ^2 * π(x)) • ∇V(x)`. -/
theorem gradient_gibbsDensityRV {V : Euc(d) → ℝ} (σ : ℝ) {x : Euc(d)}
    (hV : DifferentiableAt ℝ V x) (_hσ : σ ≠ 0) :
    gradient (gibbsDensityRV V σ) x = (-2 / σ ^ 2 * gibbsDensityRV V σ x) • gradient V x := by
  have hfun : gibbsDensityRV V σ = fun y ↦ Real.exp ((-2 / σ ^ 2) * V y) := by
    funext y; simp only [gibbsDensityRV_apply]; ring_nf
  have hd : HasFDerivAt (gibbsDensityRV V σ)
      (gibbsDensityRV V σ x • ((-2 / σ ^ 2) • fderiv ℝ V x)) x := by
    rw [hfun]
    simpa [gibbsDensityRV_apply, mul_div_right_comm] using
      (hV.hasFDerivAt.const_mul (-2 / σ ^ 2)).exp
  rw [gradient, hd.fderiv, map_smul, map_smul, smul_smul, mul_comm, ← gradient]

/-- Identification of `langevinGen` with `kolmogorovOperator` for diffusion matrix
`(σ^2 / 2) • 1` and drift `-∇V`. -/
theorem kolmogorovOperator_overdamped_eq_langevinGen (V : Euc(d) → ℝ) (σ : ℝ)
    (u : Euc(d) → ℝ) (x : Euc(d)) (_hu : ContDiffAt ℝ 2 u x) :
    kolmogorovOperator ((σ ^ 2 / 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun y ↦ -gradient V y) 0 x (u x) (gradient u x)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ u) 0 x) = langevinGen V σ u x := by
  rw [kolmogorovOperator_apply, langevinGen_apply, inner_neg_right, real_inner_comm]
  congr 1
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin d) ℝ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : ∑ j : Fin d, ((σ ^ 2 / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j *
      TauCeti.PDE.spatialHessianMatrix (fun _ ↦ u) 0 x i j =
      (σ ^ 2 / 2) * TauCeti.PDE.spatialHessianMatrix (fun _ ↦ u) 0 x i i := by
    simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [hrow, TauCeti.PDE.spatialHessianMatrix_apply, iteratedFDeriv_two_apply,
    EuclideanSpace.basisFun_apply]
  rfl

/-- Identification of `-kolmogorovOperator` with `langevinNegGen`. -/
theorem neg_kolmogorovOperator_overdamped_eq_langevinNegGen (V : Euc(d) → ℝ) (σ : ℝ)
    (u : Euc(d) → ℝ) (x : Euc(d)) (hu : ContDiffAt ℝ 2 u x) :
    -kolmogorovOperator ((σ ^ 2 / 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun y ↦ -gradient V y) 0 x (u x) (gradient u x)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ u) 0 x) = langevinNegGen V σ u x := by
  rw [kolmogorovOperator_overdamped_eq_langevinGen V σ u x hu, langevinNegGen_eq_neg_langevinGen]

end Operators

/-! ### 3. Gibbs stationarity, Lagrange identities, divergence theorem, and Dirichlet form -/

section StationarityAndIBP

variable {d : ℕ}

/-- Detailed balance flux cancellation: `π(x) • ∇V(x) + (σ^2 / 2) • ∇π(x) = 0`. -/
theorem gradient_gibbsDensityRV_add_drift {V : Euc(d) → ℝ} {σ : ℝ} {x : Euc(d)}
    (hV : DifferentiableAt ℝ V x) (hσ : σ ≠ 0) :
    gibbsDensityRV V σ x • gradient V x + (σ ^ 2 / 2) • gradient (gibbsDensityRV V σ) x = 0 := by
  rw [gradient_gibbsDensityRV σ hV hσ, smul_smul, ← add_smul]
  have hcoeff : gibbsDensityRV V σ x + (σ ^ 2 / 2) * (-2 / σ ^ 2 * gibbsDensityRV V σ x) = 0 := by
    field_simp; ring
  rw [hcoeff, zero_smul]

/-- Stationarity of `gibbsDensityRV`: `langevinFokkerPlanckOp V σ (gibbsDensityRV V σ) x = 0`. -/
theorem langevinFokkerPlanckOp_gibbsDensityRV_eq_zero {V : Euc(d) → ℝ} {σ : ℝ}
    (hV : ContDiff ℝ 2 V) (hσ : σ ≠ 0) (x : Euc(d)) :
    langevinFokkerPlanckOp V σ (gibbsDensityRV V σ) x = 0 := by
  let π := gibbsDensityRV V σ
  have hπ : ContDiff ℝ 2 π := contDiff_gibbsDensityRV σ hV
  have hdrift : DifferentiableAt ℝ (fun y ↦ π y • gradient V y) x :=
    ((hπ.differentiable (by norm_num) x)).smul (differentiableAt_gradient hV.contDiffAt)
  have hgrad : DifferentiableAt ℝ (gradient π) x := differentiableAt_gradient hπ.contDiffAt
  have hzero : (fun y ↦ π y • gradient V y + (σ ^ 2 / 2) • gradient π y) = 0 := funext fun y ↦
    gradient_gibbsDensityRV_add_drift (hV.differentiable (by norm_num) y) hσ
  have hsm : DifferentiableAt ℝ (fun y ↦ (σ ^ 2 / 2) • gradient π y) x :=
    hgrad.const_smul (σ ^ 2 / 2)
  rw [langevinFokkerPlanckOp_apply, ← fderivDivergence_gradient_eq_laplacian hπ.contDiffAt,
    ← fderivDivergence_smul_const (σ ^ 2 / 2) hgrad, ← fderivDivergence_add hdrift hsm, hzero,
    fderivDivergence_zero]

/-- Pointwise weighted Lagrange identity for `langevinNegGen`:
`π(x) * u(x) * (ℒ* v)(x) = (σ^2 / 2) * π(x) * ⟪∇u(x), ∇v(x)⟫ - div((σ^2 / 2) * π * u • ∇v)(x)`. -/
theorem gibbsDensityRV_mul_langevinNegGen_eq {V u v : Euc(d) → ℝ} {σ : ℝ}
    (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hσ : σ ≠ 0)
    (x : Euc(d)) :
    gibbsDensityRV V σ x * u x * langevinNegGen V σ v x =
      (σ ^ 2 / 2) * gibbsDensityRV V σ x * @inner ℝ _ _ (gradient u x) (gradient v x) -
        MeasureTheory.fderivDivergence
          (fun y ↦ ((σ ^ 2 / 2) * gibbsDensityRV V σ y * u y) • gradient v y) x := by
  let π := gibbsDensityRV V σ
  let φ : Euc(d) → ℝ := fun y ↦ (σ ^ 2 / 2) * π y * u y
  have hπ_d : DifferentiableAt ℝ π x :=
    (contDiff_gibbsDensityRV σ hV).differentiable (by norm_num) x
  have hu_d : DifferentiableAt ℝ u x := hu.differentiable (by norm_num) x
  have hφ_d : DifferentiableAt ℝ φ x := (hπ_d.const_mul (σ ^ 2 / 2)).mul hu_d
  have hgrad_φ : gradient φ x =
      -(π x * u x) • gradient V x + ((σ ^ 2 / 2) * π x) • gradient u x := by
    have hfun : φ = fun y ↦ (σ ^ 2 / 2) * (π y * u y) := funext fun y ↦ by simp [φ, mul_assoc]
    have hfd : HasFDerivAt φ ((σ ^ 2 / 2) • (π x • fderiv ℝ u x + u x • fderiv ℝ π x)) x := by
      rw [hfun]; exact (hπ_d.hasFDerivAt.fun_mul hu_d.hasFDerivAt).const_mul (σ ^ 2 / 2)
    have hg : gradient φ x = (σ ^ 2 / 2) • (π x • gradient u x + u x • gradient π x) := by
      rw [gradient, hfd.fderiv, map_smul, map_add, map_smul, map_smul]; rfl
    have hbal : (σ ^ 2 / 2) • gradient π x = -(π x • gradient V x) :=
      eq_neg_of_add_eq_zero_right
        (gradient_gibbsDensityRV_add_drift (hV.differentiable (by norm_num) x) hσ)
    rw [hg, smul_add, smul_smul, smul_smul, mul_comm (σ ^ 2 / 2) (u x),
      ← smul_smul (u x) (σ ^ 2 / 2) (gradient π x), hbal, smul_neg, smul_smul,
      mul_comm (u x) (π x), ← smul_smul, add_comm, neg_smul]
  rw [fderivDivergence_scalar_smul hφ_d (differentiableAt_gradient hv.contDiffAt),
    fderivDivergence_gradient_eq_laplacian hv.contDiffAt,
    hgrad_φ, inner_add_left, inner_smul_left, inner_smul_left, langevinNegGen_apply]
  dsimp only [φ, π]; simp only [starRingEnd_apply, star_trivial]; ring

/-- Pointwise $L^2$ Lagrange identity pairing `langevinFokkerPlanckOp` and `langevinGen`:
`u(x) * (ℒ ρ)(x) - ρ(x) * (ℒ^+ u)(x) = div(ρ u ∇V + (σ^2 / 2)(u ∇ρ - ρ ∇u))(x)`. -/
theorem mul_langevinFokkerPlanckOp_sub_mul_langevinGen_eq {V u ρ : Euc(d) → ℝ} (σ : ℝ)
    (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 2 u) (hρ : ContDiff ℝ 2 ρ) (x : Euc(d)) :
    u x * langevinFokkerPlanckOp V σ ρ x - ρ x * langevinGen V σ u x =
      MeasureTheory.fderivDivergence
        (fun y ↦ (ρ y * u y) • gradient V y +
          (σ ^ 2 / 2) • (u y • gradient ρ y - ρ y • gradient u y)) x := by
  have hu_d : DifferentiableAt ℝ u x := hu.differentiable (by norm_num) x
  have hρ_d : DifferentiableAt ℝ ρ x := hρ.differentiable (by norm_num) x
  have hgV_d : DifferentiableAt ℝ (gradient V) x := differentiableAt_gradient hV.contDiffAt
  have hgu_d : DifferentiableAt ℝ (gradient u) x := differentiableAt_gradient hu.contDiffAt
  have hgρ_d : DifferentiableAt ℝ (gradient ρ) x := differentiableAt_gradient hρ.contDiffAt
  have h1_d : DifferentiableAt ℝ (fun y ↦ ρ y • gradient V y) x := hρ_d.smul hgV_d
  have h2_d : DifferentiableAt ℝ (fun y ↦ (ρ y * u y) • gradient V y) x :=
    (hρ_d.mul hu_d).smul hgV_d
  have h3_d : DifferentiableAt ℝ (fun y ↦ u y • gradient ρ y) x := hu_d.smul hgρ_d
  have h4_d : DifferentiableAt ℝ (fun y ↦ ρ y • gradient u y) x := hρ_d.smul hgu_d
  have h34_d : DifferentiableAt ℝ (fun y ↦ u y • gradient ρ y - ρ y • gradient u y) x :=
    h3_d.sub h4_d
  have h5_d :
      DifferentiableAt ℝ (fun y ↦ (σ ^ 2 / 2) • (u y • gradient ρ y - ρ y • gradient u y)) x :=
    h34_d.const_smul (σ ^ 2 / 2)
  have hsplit1 : (fun y : Euc(d) ↦ (ρ y * u y) • gradient V y) =
      fun y ↦ u y • (ρ y • gradient V y) := funext fun y ↦ by rw [mul_comm, smul_smul]
  rw [fderivDivergence_add h2_d h5_d,
    fderivDivergence_smul_const (σ ^ 2 / 2) h34_d, fderivDivergence_sub h3_d h4_d, hsplit1,
    fderivDivergence_scalar_smul hu_d h1_d, fderivDivergence_scalar_smul hu_d hgρ_d,
    fderivDivergence_scalar_smul hρ_d hgu_d, fderivDivergence_gradient_eq_laplacian hρ.contDiffAt,
    fderivDivergence_gradient_eq_laplacian hu.contDiffAt, inner_smul_right,
    real_inner_comm (gradient V x) (gradient u x),
    real_inner_comm (gradient u x) (gradient ρ x), langevinFokkerPlanckOp_apply,
    langevinGen_apply]
  ring

/-- Global Euclidean divergence theorem on `Euc(d)`: for every globally `C¹`, compactly supported
vector field `F : Euc(d) → Euc(d)`, `div F` is Lebesgue-integrable on `Euc(d)` with integral `0`.
-/
theorem integral_fderivDivergence_eq_zero {F : Euc(d) → Euc(d)}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (MeasureTheory.fderivDivergence F) ∧
      (∫ x : Euc(d), MeasureTheory.fderivDivergence F x) = 0 := by
  cases d with
  | zero =>
    rw [show MeasureTheory.fderivDivergence F = 0 from funext fun x ↦ by
      simp [MeasureTheory.fderivDivergence_apply]]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | succ n =>
    let e : Euc(n + 1) ≃L[ℝ] (Fin (n + 1) → ℝ) := EuclideanSpace.equiv (Fin (n + 1)) ℝ
    let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦ e (F (e.symm u))
    have hf : ContDiff ℝ 1 f := e.contDiff.comp (hF.comp e.symm.contDiff)
    have hfc : HasCompactSupport f :=
      (hc.comp_left (map_zero e)).comp_homeomorph e.toHomeomorph.symm
    obtain ⟨hfi, hfz⟩ := MeasureTheory.integral_divergence_eq_zero hf hfc
    have hdiv_eq : ∀ u : Fin (n + 1) → ℝ,
        (∑ j : Fin (n + 1), fderiv ℝ f u (Pi.single j 1) j) =
          MeasureTheory.fderivDivergence F (e.symm u) := fun u ↦ by
      rw [MeasureTheory.fderivDivergence_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let pj : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      let qj : Euc(n + 1) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hproj : HasFDerivAt (pj ∘ f) (pj.comp (fderiv ℝ f u)) u :=
        pj.hasFDerivAt.comp u (hf.differentiable one_ne_zero u).hasFDerivAt
      have hchain : HasFDerivAt (pj ∘ f)
          ((fderiv ℝ (qj ∘ F) (e.symm u)).comp e.symm.toContinuousLinearMap) u :=
        ((qj.contDiff.comp hF).differentiable one_ne_zero (e.symm u)).hasFDerivAt.comp u
          e.symm.hasFDerivAt
      have happ := DFunLike.congr_fun (hproj.unique hchain) (Pi.single j 1)
      have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext k; simp [e]
      simpa [pj, qj, Function.comp_def, ContinuousLinearMap.comp_apply, hsingle] using happ
    let me : (Fin (n + 1) → ℝ) ≃ᵐ Euc(n + 1) := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    have hmp : MeasurePreserving me volume volume := PiLp.volume_preserving_toLp (Fin (n + 1))
    have hme_eq : ∀ u : Fin (n + 1) → ℝ, me u = e.symm u := fun _ ↦ rfl
    refine ⟨?_, ?_⟩
    · rw [← hmp.integrable_comp_emb me.measurableEmbedding]
      exact hfi.congr (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, hme_eq, hdiv_eq])
    · rw [← hmp.integral_comp me.measurableEmbedding]
      simpa only [Function.comp_def, hme_eq, ← hdiv_eq] using hfz

private lemma hasCompactSupport_of_notMem {α : Type*} [Zero α] {φ : Euc(d) → ℝ} {g : Euc(d) → α}
    (hc : HasCompactSupport φ) (h0 : ∀ x, x ∉ tsupport φ → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact hc fun x hx ↦ by
    by_contra hnt; exact hx (h0 x hnt)

private lemma eq_zero_of_notMem_tsupport_helpers {φ : Euc(d) → ℝ} {x : Euc(d)}
    (hx : x ∉ tsupport φ) : φ x = 0 ∧ gradient φ x = 0 ∧ Laplacian.laplacian φ x = 0 := by
  have hnb : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hlap_z : Laplacian.laplacian (0 : Euc(d) → ℝ) x = 0 := by
    rw [show (0 : Euc(d) → ℝ) = fun _ ↦ 0 from rfl, InnerProductSpace.laplacian_const]; rfl
  exact ⟨hnb.eq_of_nhds, by rw [gradient, hnb.fderiv_eq]; simp,
    (InnerProductSpace.laplacian_congr_nhds hnb).eq_of_nhds.trans hlap_z⟩

private lemma continuous_laplacian {u : Euc(d) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (Laplacian.laplacian u) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc(d)) ℝ
      ![EuclideanSpace.basisFun (Fin d) ℝ i,
        EuclideanSpace.basisFun (Fin d) ℝ i]).continuous.comp
      (hu.continuous_iteratedFDeriv (by norm_num))

private lemma continuous_fderivDivergence {F : Euc(d) → Euc(d)} (hF : ContDiff ℝ 1 F) :
    Continuous (MeasureTheory.fderivDivergence F) := by
  rw [MeasureTheory.fderivDivergence_def]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    (((EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).contDiff.comp hF).continuous_fderiv
      one_ne_zero).clm_apply continuous_const

private lemma continuous_langevinGen {V u : Euc(d) → ℝ} (σ : ℝ)
    (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 2 u) : Continuous (langevinGen V σ u) := by
  rw [langevinGen_def]
  exact ((contDiff_gradient hV).continuous.inner (𝕜 := ℝ)
    (contDiff_gradient hu).continuous).neg.add (continuous_const.mul (continuous_laplacian hu))

private lemma hasCompactSupport_langevinFokkerPlanckOp_of {V ρ : Euc(d) → ℝ} (σ : ℝ)
    (hc : HasCompactSupport ρ) : HasCompactSupport (langevinFokkerPlanckOp V σ ρ) :=
  hasCompactSupport_of_notMem hc fun x hnt ↦ by
    have hnb : (fun y ↦ ρ y • gradient V y) =ᶠ[𝓝 x] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hnt).mono fun y hy ↦ by simp [hy]
    have hdiv0 : MeasureTheory.fderivDivergence (fun y ↦ ρ y • gradient V y) x = 0 := by
      rw [MeasureTheory.fderivDivergence_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnb_j : (fun y ↦ (ρ y • gradient V y) j) =ᶠ[𝓝 x] 0 :=
        hnb.mono fun y hy ↦ by simp [hy]
      rw [hnb_j.fderiv_eq]; simp
    simp [langevinFokkerPlanckOp_apply, hdiv0, (eq_zero_of_notMem_tsupport_helpers hnt).2.2]

private lemma hasCompactSupport_langevinGen_of {V u : Euc(d) → ℝ} (σ : ℝ)
    (hc : HasCompactSupport u) : HasCompactSupport (langevinGen V σ u) :=
  hasCompactSupport_of_notMem hc fun x hnt ↦ by
    simp [langevinGen_apply, (eq_zero_of_notMem_tsupport_helpers hnt).2]

private lemma hasCompactSupport_langevinNegGen_of {V u : Euc(d) → ℝ} (σ : ℝ)
    (hc : HasCompactSupport u) : HasCompactSupport (langevinNegGen V σ u) :=
  hasCompactSupport_of_notMem hc fun x hnt ↦ by
    simp [langevinNegGen_apply, (eq_zero_of_notMem_tsupport_helpers hnt).2]

/-- Global $L^2$ Lagrange-identity integration assuming compact support of the flux field
`ρ u ∇V + (σ^2 / 2)(u ∇ρ - ρ ∇u)`. -/
theorem integral_mul_langevinFokkerPlanckOp_sub_mul_langevinGen_eq_zero {V u ρ : Euc(d) → ℝ}
    (σ : ℝ) (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 2 u) (hρ : ContDiff ℝ 2 ρ)
    (hc : HasCompactSupport (fun y ↦ (ρ y * u y) • gradient V y +
      (σ ^ 2 / 2) • (u y • gradient ρ y - ρ y • gradient u y))) :
    Integrable (fun x ↦ u x * langevinFokkerPlanckOp V σ ρ x - ρ x * langevinGen V σ u x) ∧
      (∫ x : Euc(d), u x * langevinFokkerPlanckOp V σ ρ x - ρ x * langevinGen V σ u x) = 0 := by
  let J : Euc(d) → Euc(d) := fun y ↦ (ρ y * u y) • gradient V y +
    (σ ^ 2 / 2) • (u y • gradient ρ y - ρ y • gradient u y)
  have hJ_c1 : ContDiff ℝ 1 J :=
    (((hρ.of_le one_le_two).mul (hu.of_le one_le_two)).smul (contDiff_gradient hV)).add
      ((((hu.of_le one_le_two).smul (contDiff_gradient hρ)).sub
        ((hρ.of_le one_le_two).smul (contDiff_gradient hu))).const_smul (σ ^ 2 / 2))
  rw [show (fun x ↦ u x * langevinFokkerPlanckOp V σ ρ x - ρ x * langevinGen V σ u x) =
      MeasureTheory.fderivDivergence J from
    funext (mul_langevinFokkerPlanckOp_sub_mul_langevinGen_eq σ hV hu hρ)]
  exact integral_fderivDivergence_eq_zero hJ_c1 hc

/-- Global $L^2$ adjointness between `langevinFokkerPlanckOp` and `langevinGen` whenever either
`u` or `ρ` has compact support: `∫ u * ℒρ = ∫ ℒ^+u * ρ`. -/
theorem integral_mul_langevinFokkerPlanckOp_eq {V u ρ : Euc(d) → ℝ} (σ : ℝ)
    (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 2 u) (hρ : ContDiff ℝ 2 ρ)
    (hc : HasCompactSupport u ∨ HasCompactSupport ρ) :
    (∫ x : Euc(d), u x * langevinFokkerPlanckOp V σ ρ x) =
      ∫ x : Euc(d), langevinGen V σ u x * ρ x := by
  have hc_flux : HasCompactSupport (fun y ↦ (ρ y * u y) • gradient V y +
      (σ ^ 2 / 2) • (u y • gradient ρ y - ρ y • gradient u y)) :=
    hc.elim
      (fun hcu ↦ hasCompactSupport_of_notMem hcu fun x hnt ↦ by
        obtain ⟨h0, hgrad0, _⟩ := eq_zero_of_notMem_tsupport_helpers hnt; simp [h0, hgrad0])
      (fun hcρ ↦ hasCompactSupport_of_notMem hcρ fun x hnt ↦ by
        obtain ⟨h0, hgrad0, _⟩ := eq_zero_of_notMem_tsupport_helpers hnt; simp [h0, hgrad0])
  have hsub0 :=
    (integral_mul_langevinFokkerPlanckOp_sub_mul_langevinGen_eq_zero σ hV hu hρ hc_flux).2
  have hc_fp : Continuous (langevinFokkerPlanckOp V σ ρ) := by
    rw [langevinFokkerPlanckOp_def]
    exact (continuous_fderivDivergence ((hρ.of_le one_le_two).smul (contDiff_gradient hV))).add
      (continuous_const.mul (continuous_laplacian hρ))
  have hi_lhs : Integrable (fun x ↦ u x * langevinFokkerPlanckOp V σ ρ x) :=
    (hu.continuous.mul hc_fp).integrable_of_hasCompactSupport
      (hc.elim (fun h ↦ h.mul_right) fun h ↦
        (hasCompactSupport_langevinFokkerPlanckOp_of σ h).mul_left)
  have hi_rhs : Integrable (fun x ↦ ρ x * langevinGen V σ u x) :=
    (hρ.continuous.mul (continuous_langevinGen σ hV hu)).integrable_of_hasCompactSupport
      (hc.elim (fun h ↦ (hasCompactSupport_langevinGen_of σ h).mul_left) fun h ↦ h.mul_right)
  rw [MeasureTheory.integral_sub hi_lhs hi_rhs, sub_eq_zero] at hsub0
  rw [hsub0]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

private lemma hasCompactSupport_grad_inner_gibbs {V u v : Euc(d) → ℝ} (σ : ℝ)
    (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    HasCompactSupport
      (fun x ↦ @inner ℝ _ _ (gradient u x) (gradient v x) * gibbsDensityRV V σ x) :=
  hc.elim
    (fun hcu ↦ hasCompactSupport_of_notMem hcu fun x hnt ↦ by
      simp [(eq_zero_of_notMem_tsupport_helpers hnt).2.1])
    (fun hcv ↦ hasCompactSupport_of_notMem hcv fun x hnt ↦ by
      simp [(eq_zero_of_notMem_tsupport_helpers hnt).2.1])

/-- Global weighted $L^2(\pi)$ Dirichlet form identity:
`∫ u(x) * (ℒ* v)(x) * π(x) dx = (σ^2 / 2) * ∫ ⟪∇u(x), ∇v(x)⟫ * π(x) dx`
whenever `u` or `v` has compact support. -/
theorem integral_mul_langevinNegGen_mul_gibbs_eq {V u v : Euc(d) → ℝ} {σ : ℝ}
    (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hσ : σ ≠ 0)
    (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    (∫ x : Euc(d), u x * langevinNegGen V σ v x * gibbsDensityRV V σ x) =
      (σ ^ 2 / 2) *
        ∫ x : Euc(d), @inner ℝ _ _ (gradient u x) (gradient v x) * gibbsDensityRV V σ x := by
  let π := gibbsDensityRV V σ
  let J : Euc(d) → Euc(d) := fun y ↦ ((σ ^ 2 / 2) * π y * u y) • gradient v y
  have hπ := contDiff_gibbsDensityRV σ hV
  have hJ_c1 : ContDiff ℝ 1 J :=
    (((contDiff_const.mul (hπ.of_le one_le_two)).mul (hu.of_le one_le_two)).smul
      (contDiff_gradient hv))
  have hc_J : HasCompactSupport J := hc.elim
    (fun hcu ↦ hasCompactSupport_of_notMem hcu fun x hnt ↦ by
      simp [J, (eq_zero_of_notMem_tsupport_helpers hnt).1])
    (fun hcv ↦ hasCompactSupport_of_notMem hcv fun x hnt ↦ by
      simp [J, (eq_zero_of_notMem_tsupport_helpers hnt).2.1])
  have hdiv_zero := (integral_fderivDivergence_eq_zero hJ_c1 hc_J).2
  have hi_lhs : Integrable (fun x ↦ u x * langevinNegGen V σ v x * π x) :=
    ((hu.continuous.mul (continuous_langevinGen σ hV hv).neg).mul
      hπ.continuous).integrable_of_hasCompactSupport
      (hc.elim (fun h ↦ h.mul_right.mul_right)
        fun h ↦ (hasCompactSupport_langevinNegGen_of σ h).mul_left.mul_right)
  have hi_rhs : Integrable
      (fun x ↦ (σ ^ 2 / 2) * (@inner ℝ _ _ (gradient u x) (gradient v x) * π x)) :=
    ((((contDiff_gradient hu).continuous.inner (𝕜 := ℝ)
      (contDiff_gradient hv).continuous).mul hπ.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_grad_inner_gibbs σ hc)).const_mul (σ ^ 2 / 2)
  have hpt : (fun x : Euc(d) ↦ MeasureTheory.fderivDivergence J x) =
      fun x ↦ (σ ^ 2 / 2) * (@inner ℝ _ _ (gradient u x) (gradient v x) * π x) -
        u x * langevinNegGen V σ v x * π x := funext fun x ↦ by
    have hid := gibbsDensityRV_mul_langevinNegGen_eq hV hu hv hσ x; dsimp only [J, π]; linarith
  rw [hpt, MeasureTheory.integral_sub hi_rhs hi_lhs, sub_eq_zero] at hdiv_zero
  rw [← hdiv_zero, MeasureTheory.integral_const_mul]

/-- Symmetry of `langevinNegGen` in the weighted $L^2(\pi)$ inner product:
`∫ (ℒ* u)(x) * v(x) * π(x) dx = ∫ u(x) * (ℒ* v)(x) * π(x) dx`. -/
theorem integral_langevinNegGen_mul_mul_gibbs_eq {V u v : Euc(d) → ℝ} {σ : ℝ}
    (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hσ : σ ≠ 0)
    (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    (∫ x : Euc(d), langevinNegGen V σ u x * v x * gibbsDensityRV V σ x) =
      ∫ x : Euc(d), u x * langevinNegGen V σ v x * gibbsDensityRV V σ x := by
  rw [show (∫ x : Euc(d), langevinNegGen V σ u x * v x * gibbsDensityRV V σ x) =
        ∫ x : Euc(d), v x * langevinNegGen V σ u x * gibbsDensityRV V σ x from
      integral_congr_ae (ae_of_all _ fun x ↦ by ring),
    integral_mul_langevinNegGen_mul_gibbs_eq hV hv hu hσ hc.symm,
    integral_mul_langevinNegGen_mul_gibbs_eq hV hu hv hσ hc]
  congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_comm])

/-- Nonnegativity of the weighted $L^2(\pi)$ Dirichlet form for compactly supported $C^2$
functions: `0 ≤ ∫ u(x) * (ℒ* u)(x) * π(x) dx`. -/
theorem integral_self_mul_langevinNegGen_mul_gibbs_nonneg {V u : Euc(d) → ℝ} {σ : ℝ}
    (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 2 u) (hσ : σ ≠ 0) (hc : HasCompactSupport u) :
    0 ≤ ∫ x : Euc(d), u x * langevinNegGen V σ u x * gibbsDensityRV V σ x := by
  rw [integral_mul_langevinNegGen_mul_gibbs_eq hV hu hu hσ (Or.inl hc)]
  exact mul_nonneg (by positivity)
    (integral_nonneg fun x ↦ mul_nonneg real_inner_self_nonneg (gibbsDensityRV_pos V σ x).le)

private lemma integral_mul_langevinNegGen_mul_gibbs_eq_of_integrable {V u v : Euc(d) → ℝ}
    {σ : ℝ} (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hσ : σ ≠ 0)
    (hint_op : Integrable (fun x ↦ u x * langevinNegGen V σ v x * gibbsDensityRV V σ x))
    (hint_grad : Integrable (fun x ↦
      @inner ℝ _ _ (gradient u x) (gradient v x) * gibbsDensityRV V σ x))
    (hint_cut : Integrable (fun x ↦ |u x| * ‖gradient v x‖ * gibbsDensityRV V σ x)) :
    (∫ x : Euc(d), u x * langevinNegGen V σ v x * gibbsDensityRV V σ x) =
      (σ ^ 2 / 2) *
        ∫ x : Euc(d), @inner ℝ _ _ (gradient u x) (gradient v x) * gibbsDensityRV V σ x := by
  let π := gibbsDensityRV V σ
  let χ : ContDiffBump (0 : Euc(d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χn : ℕ → Euc(d) → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x)
  have hχn_c2 (n : ℕ) : ContDiff ℝ 2 (χn n) :=
    (χ.contDiff (n := 2)).comp ((((n : ℝ) + 1)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Euc(d))).contDiff
  have hχn_supp (n : ℕ) : HasCompactSupport (χn n) :=
    χ.hasCompactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero (((n : ℝ) + 1)⁻¹) (inv_ne_zero (by positivity)))
  have hχ_grad_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Euc(d), ‖gradient (χ : Euc(d) → ℝ) y‖ ≤ C := by
    have hg_cont : Continuous (gradient (χ : Euc(d) → ℝ)) :=
      (contDiff_gradient (χ.contDiff (n := 2))).continuous
    obtain ⟨C₀, hC₀⟩ := χ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      hg_cont.continuousOn
    refine ⟨max C₀ 0, le_max_right _ _, fun y ↦ ?_⟩
    by_cases hy : y ∈ tsupport (χ : Euc(d) → ℝ)
    · exact (hC₀ y hy).trans (le_max_left _ _)
    · rw [(eq_zero_of_notMem_tsupport_helpers hy).2.1, norm_zero]
      exact le_max_right _ _
  obtain ⟨C, hC_nn, hC⟩ := hχ_grad_bd
  have hgrad_χn (n : ℕ) (x : Euc(d)) : ‖gradient (χn n) x‖ ≤ C / ((n : ℝ) + 1) := by
    have hmap : HasFDerivAt (fun y : Euc(d) ↦ (((n : ℝ) + 1)⁻¹ : ℝ) • y)
        ((((n : ℝ) + 1)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Euc(d))) x :=
      (hasFDerivAt_id x).const_smul (((n : ℝ) + 1)⁻¹ : ℝ)
    have hcomp := (((χ.contDiff (n := 2)).differentiable (by norm_num)
      ((((n : ℝ) + 1)⁻¹ : ℝ) • x)).hasFDerivAt).comp x hmap
    have hfd : fderiv ℝ (χn n) x =
        (((n : ℝ) + 1)⁻¹ : ℝ) • fderiv ℝ (χ : Euc(d) → ℝ) ((((n : ℝ) + 1)⁻¹ : ℝ) • x) := by
      change fderiv ℝ ((χ : Euc(d) → ℝ) ∘ fun y : Euc(d) ↦ (((n : ℝ) + 1)⁻¹ : ℝ) • y) x = _
      rw [hcomp.fderiv]; ext w; simp
    have hgr : gradient (χn n) x =
        (((n : ℝ) + 1)⁻¹ : ℝ) • gradient (χ : Euc(d) → ℝ) ((((n : ℝ) + 1)⁻¹ : ℝ) • x) := by
      simp [gradient, hfd]
    rw [hgr, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hC _) (by positivity)).trans_eq (by ring)
  have hcut_eq (n : ℕ) :
      (∫ x : Euc(d), χn n x * (u x * langevinNegGen V σ v x * π x)) =
        (σ ^ 2 / 2) * ∫ x : Euc(d),
          (χn n x * (@inner ℝ _ _ (gradient u x) (gradient v x) * π x) +
            u x * @inner ℝ _ _ (gradient (χn n) x) (gradient v x) * π x) := by
    have heq := integral_mul_langevinNegGen_mul_gibbs_eq hV ((hχn_c2 n).mul hu) hv hσ
      (Or.inl ((hχn_supp n).mul_right))
    have hgrad_mul (x : Euc(d)) :
        gradient (fun y ↦ χn n y * u y) x = χn n x • gradient u x + u x • gradient (χn n) x := by
      have hfd := fderiv_mul ((hχn_c2 n).differentiable (by norm_num) x)
        (hu.differentiable (by norm_num) x)
      change (InnerProductSpace.toDual ℝ (Euc(d))).symm (fderiv ℝ (χn n * u) x) = _
      rw [hfd]
      simp [gradient]
    rw [show (fun x : Euc(d) ↦ χn n x * (u x * langevinNegGen V σ v x * π x)) =
        fun x ↦ (χn n x * u x) * langevinNegGen V σ v x * π x from funext fun x ↦ by ring,
      heq]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hgrad_mul x, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have hχn_lim (x : Euc(d)) : Tendsto (fun n : ℕ ↦ χn n x) atTop (𝓝 1) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    symm
    refine χ.one_of_mem_closedBall ?_
    simp only [Metric.mem_closedBall, dist_zero_right, χ, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)]
    rw [inv_mul_le_iff₀ (by positivity)]
    have hxn : ‖x‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    linarith
  have hcont_g : Continuous (gradient v) := (contDiff_gradient hv).continuous
  have hcont_u : Continuous (gradient u) := (contDiff_gradient hu).continuous
  have hπ_cont : Continuous π := (contDiff_gibbsDensityRV σ hV).continuous
  have hlhs : Tendsto (fun n : ℕ ↦
      ∫ x : Euc(d), χn n x * (u x * langevinNegGen V σ v x * π x)) atTop
      (𝓝 (∫ x : Euc(d), u x * langevinNegGen V σ v x * π x)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x ↦ ‖u x * langevinNegGen V σ v x * π x‖) ?_ hint_op.norm ?_ ?_
    · intro n
      exact (((hχn_c2 n).continuous.mul ((hu.continuous.mul
        (continuous_langevinGen σ hV hv).neg).mul hπ_cont))).aestronglyMeasurable
    · refine fun n ↦ ae_of_all _ fun x ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    · refine ae_of_all _ fun x ↦ ?_
      simpa using (hχn_lim x).mul_const (u x * langevinNegGen V σ v x * π x)
  have hrhs : Tendsto (fun n : ℕ ↦ (σ ^ 2 / 2) * ∫ x : Euc(d),
      (χn n x * (@inner ℝ _ _ (gradient u x) (gradient v x) * π x) +
        u x * @inner ℝ _ _ (gradient (χn n) x) (gradient v x) * π x)) atTop
      (𝓝 ((σ ^ 2 / 2) * ∫ x : Euc(d), @inner ℝ _ _ (gradient u x) (gradient v x) * π x)) := by
    refine Tendsto.const_mul (σ ^ 2 / 2) ?_
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x ↦ ‖@inner ℝ _ _ (gradient u x) (gradient v x) * π x‖ +
        C * (|u x| * ‖gradient v x‖ * π x))
      ?_ (hint_grad.norm.add (hint_cut.const_mul C)) ?_ ?_
    · intro n
      have hmeas_g : Continuous (fun x ↦
          χn n x * (@inner ℝ _ _ (gradient u x) (gradient v x) * π x) +
            u x * @inner ℝ _ _ (gradient (χn n) x) (gradient v x) * π x) :=
        ((hχn_c2 n).continuous.mul ((hcont_u.inner (𝕜 := ℝ) hcont_g).mul hπ_cont)).add
          ((hu.continuous.mul ((contDiff_gradient (hχn_c2 n)).continuous.inner
            (𝕜 := ℝ) hcont_g)).mul hπ_cont)
      exact hmeas_g.aestronglyMeasurable
    · refine fun n ↦ ae_of_all _ fun x ↦ ?_
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
      · have hcs : |@inner ℝ _ _ (gradient (χn n) x) (gradient v x)| ≤
            ‖gradient (χn n) x‖ * ‖gradient v x‖ := abs_real_inner_le_norm _ _
        have hstep1 : ‖u x * @inner ℝ _ _ (gradient (χn n) x) (gradient v x) * π x‖ =
            |u x| * |@inner ℝ _ _ (gradient (χn n) x) (gradient v x)| * π x := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gibbsDensityRV_pos V σ x)]
        have hdiv_le : C / ((n : ℝ) + 1) ≤ C :=
          div_le_self hC_nn (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hinner_bd : |@inner ℝ _ _ (gradient (χn n) x) (gradient v x)| ≤
            C * ‖gradient v x‖ :=
          hcs.trans (mul_le_mul_of_nonneg_right ((hgrad_χn n x).trans hdiv_le) (norm_nonneg _))
        rw [hstep1]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinner_bd (abs_nonneg _))
          (gibbsDensityRV_pos V σ x).le).trans_eq (by ring)
    · refine ae_of_all _ fun x ↦ ?_
      have ht1 : Tendsto (fun n : ℕ ↦
          χn n x * (@inner ℝ _ _ (gradient u x) (gradient v x) * π x)) atTop
          (𝓝 (@inner ℝ _ _ (gradient u x) (gradient v x) * π x)) := by
        simpa using (hχn_lim x).mul_const (@inner ℝ _ _ (gradient u x) (gradient v x) * π x)
      have ht2 : Tendsto (fun n : ℕ ↦
          u x * @inner ℝ _ _ (gradient (χn n) x) (gradient v x) * π x) atTop (𝓝 0) := by
        have hzero : Tendsto (fun n : ℕ ↦
            (C * (|u x| * ‖gradient v x‖ * π x)) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine squeeze_zero_norm (fun n ↦ ?_) hzero
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gibbsDensityRV_pos V σ x)]
        have hcs := abs_real_inner_le_norm (gradient (χn n) x) (gradient v x)
        have hinner_bd : |@inner ℝ _ _ (gradient (χn n) x) (gradient v x)| ≤
            (C / ((n : ℝ) + 1)) * ‖gradient v x‖ :=
          hcs.trans (mul_le_mul_of_nonneg_right (hgrad_χn n x) (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinner_bd (abs_nonneg _))
          (gibbsDensityRV_pos V σ x).le).trans_eq (by ring)
      simpa using ht1.add ht2
  exact tendsto_nhds_unique (hlhs.congr' (.of_forall fun n ↦ hcut_eq n)) hrhs

/-- Orthogonality of $W^{1,1}(\pi)$ eigenfunctions with nonzero eigenvalue to `gibbsDensityRV`:
if `ℒ* f = ε • f`, `ε ≠ 0`, and both `f * π` and `‖∇f‖ * π` are integrable, then
`∫ f(x) * π(x) dx = 0`. -/
theorem integral_mul_gibbs_eq_zero_of_langevinNegGen_eq_smul {V f : Euc(d) → ℝ} {σ ε : ℝ}
    (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 2 f) (hσ : σ ≠ 0)
    (hf_int : Integrable (fun x ↦ f x * gibbsDensityRV V σ x))
    (hgrad_int : Integrable (fun x ↦ ‖gradient f x‖ * gibbsDensityRV V σ x))
    (heig : ∀ x, langevinNegGen V σ f x = ε * f x) (hε : ε ≠ 0) :
    (∫ x : Euc(d), f x * gibbsDensityRV V σ x) = 0 := by
  have h1 : ContDiff ℝ 2 (fun _ : Euc(d) ↦ (1 : ℝ)) := contDiff_const
  have hint_op : Integrable (fun x ↦
      (1 : ℝ) * langevinNegGen V σ f x * gibbsDensityRV V σ x) := by
    have hfun : (fun x : Euc(d) ↦ (1 : ℝ) * langevinNegGen V σ f x * gibbsDensityRV V σ x) =
        fun x ↦ ε * (f x * gibbsDensityRV V σ x) :=
      funext fun x ↦ by rw [one_mul, heig x, mul_assoc]
    rw [hfun]
    exact hf_int.const_mul ε
  have hint_grad : Integrable (fun x ↦
      @inner ℝ _ _ (gradient (fun _ : Euc(d) ↦ (1 : ℝ)) x) (gradient f x) *
        gibbsDensityRV V σ x) := by
    simp [gradient_fun_const']
  have hid := integral_mul_langevinNegGen_mul_gibbs_eq_of_integrable hV h1 hf hσ hint_op
    hint_grad (by simpa using hgrad_int)
  have hrhs : (∫ x : Euc(d),
      @inner ℝ _ _ (gradient (fun _ : Euc(d) ↦ (1 : ℝ)) x) (gradient f x) *
        gibbsDensityRV V σ x) = 0 := by simp [gradient_fun_const']
  rw [show (∫ x : Euc(d), (1 : ℝ) * langevinNegGen V σ f x * gibbsDensityRV V σ x) =
        ε * ∫ x : Euc(d), f x * gibbsDensityRV V σ x from by
      rw [← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [one_mul, heig x, mul_assoc]),
    hrhs, mul_zero] at hid
  exact (mul_eq_zero.mp hid).resolve_left hε

private lemma integrable_abs_mul_norm_grad_gibbs_of_l2 {V f : Euc(d) → ℝ} (σ : ℝ)
    (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 2 f)
    (hf_l2 : Integrable (fun x ↦ (f x * f x) * gibbsDensityRV V σ x))
    (hgrad_l2 : Integrable (fun x ↦ ‖gradient f x‖ ^ 2 * gibbsDensityRV V σ x)) :
    Integrable (fun x ↦ |f x| * ‖gradient f x‖ * gibbsDensityRV V σ x) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ |f x| * ‖gradient f x‖ * gibbsDensityRV V σ x) :=
    ((hf.continuous.abs.mul (contDiff_gradient hf).continuous.norm).mul
      (contDiff_gibbsDensityRV σ hV).continuous).aestronglyMeasurable
  refine ((hf_l2.add hgrad_l2).const_mul (1 / 2 : ℝ)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hπ : 0 ≤ gibbsDensityRV V σ x := (gibbsDensityRV_pos V σ x).le
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hπ)]
  have h0 : |f x| * ‖gradient f x‖ ≤ (1 / 2 : ℝ) * (f x * f x + ‖gradient f x‖ ^ 2) := by
    nlinarith [sq_nonneg (|f x| - ‖gradient f x‖), sq_abs (f x)]
  dsimp only [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_right h0 hπ).trans_eq (by ring)

private lemma integral_sq_mul_gibbs_pos {V f : Euc(d) → ℝ} (σ : ℝ)
    (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 2 f)
    (hf_l2 : Integrable (fun x ↦ (f x * f x) * gibbsDensityRV V σ x))
    (hf0 : ∃ x, f x ≠ 0) : 0 < ∫ x : Euc(d), (f x * f x) * gibbsDensityRV V σ x := by
  obtain ⟨x₀, hx₀⟩ := hf0
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
    ((hf.continuous.mul hf.continuous).mul (contDiff_gibbsDensityRV σ hV).continuous)
    hf_l2
    (fun x ↦ mul_nonneg (mul_self_nonneg (f x)) (gibbsDensityRV_pos V σ x).le)
    (ne_of_gt (mul_pos (mul_self_pos.mpr hx₀) (gibbsDensityRV_pos V σ x₀)))

/-- Nonnegativity of eigenvalues for nonzero $H^1(\pi)$ eigenfunctions of `langevinNegGen`:
if `ℒ* f = ε • f`, `f ∈ H^1(\pi)`, and `∃ x, f x ≠ 0`, then `0 ≤ ε`. -/
theorem nonneg_of_langevinNegGen_eq_smul {V f : Euc(d) → ℝ} {σ ε : ℝ}
    (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 2 f) (hσ : σ ≠ 0)
    (hf_l2 : Integrable (fun x ↦ (f x * f x) * gibbsDensityRV V σ x))
    (hgrad_l2 : Integrable (fun x ↦ ‖gradient f x‖ ^ 2 * gibbsDensityRV V σ x))
    (heig : ∀ x, langevinNegGen V σ f x = ε * f x) (hf0 : ∃ x, f x ≠ 0) : 0 ≤ ε := by
  have hint_op : Integrable (fun x ↦ f x * langevinNegGen V σ f x * gibbsDensityRV V σ x) := by
    have hfun : (fun x : Euc(d) ↦ f x * langevinNegGen V σ f x * gibbsDensityRV V σ x) =
        fun x ↦ ε * ((f x * f x) * gibbsDensityRV V σ x) :=
      funext fun x ↦ by rw [heig x]; ring
    rw [hfun]
    exact hf_l2.const_mul ε
  have hint_grad : Integrable (fun x ↦
      @inner ℝ _ _ (gradient f x) (gradient f x) * gibbsDensityRV V σ x) := by
    simpa [real_inner_self_eq_norm_sq] using hgrad_l2
  have hid := integral_mul_langevinNegGen_mul_gibbs_eq_of_integrable hV hf hf hσ hint_op
    hint_grad (integrable_abs_mul_norm_grad_gibbs_of_l2 σ hV hf hf_l2 hgrad_l2)
  have hnn : 0 ≤ ε * ∫ x : Euc(d), (f x * f x) * gibbsDensityRV V σ x := by
    rw [← MeasureTheory.integral_const_mul,
      show (fun x : Euc(d) ↦ ε * ((f x * f x) * gibbsDensityRV V σ x)) =
        fun x ↦ f x * langevinNegGen V σ f x * gibbsDensityRV V σ x from
        funext fun x ↦ by rw [heig x]; ring, hid]
    exact mul_nonneg (by positivity)
      (integral_nonneg fun x ↦ mul_nonneg real_inner_self_nonneg (gibbsDensityRV_pos V σ x).le)
  exact nonneg_of_mul_nonneg_left hnn (integral_sq_mul_gibbs_pos σ hV hf hf_l2 hf0)

/-- Strict positivity of eigenvalues for non-constant $H^1(\pi)$ eigenfunctions of
`langevinNegGen`: if `ℒ* f = ε • f`, `f ∈ H^1(\pi)`, and `∃ x y, f x ≠ f y`, then `0 < ε`. -/
theorem pos_of_langevinNegGen_eq_smul {V f : Euc(d) → ℝ} {σ ε : ℝ}
    (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 2 f) (hσ : σ ≠ 0)
    (hf_l2 : Integrable (fun x ↦ (f x * f x) * gibbsDensityRV V σ x))
    (hgrad_l2 : Integrable (fun x ↦ ‖gradient f x‖ ^ 2 * gibbsDensityRV V σ x))
    (heig : ∀ x, langevinNegGen V σ f x = ε * f x) (hnonconst : ∃ x y, f x ≠ f y) : 0 < ε := by
  obtain ⟨x₁, x₂, hx₁₂⟩ := hnonconst
  have hf0 : ∃ x, f x ≠ 0 := by
    by_cases hx₁ : f x₁ = 0
    · exact ⟨x₂, fun hx₂ ↦ hx₁₂ (hx₁.trans hx₂.symm)⟩
    · exact ⟨x₁, hx₁⟩
  have hgrad_ne : ∃ y : Euc(d), gradient f y ≠ 0 := by
    by_contra! hgrad0
    have hfd0 : ∀ y : Euc(d), fderiv ℝ f y = 0 := fun y ↦ by
      rw [← toDual_gradient (𝕜 := ℝ) (F := Euc(d)), hgrad0 y, map_zero]
    exact hx₁₂ (is_const_of_fderiv_eq_zero (hf.differentiable (by norm_num)) hfd0 x₁ x₂)
  obtain ⟨y₀, hy₀⟩ := hgrad_ne
  have hint_grad : Integrable (fun x ↦
      @inner ℝ _ _ (gradient f x) (gradient f x) * gibbsDensityRV V σ x) := by
    simpa [real_inner_self_eq_norm_sq] using hgrad_l2
  have hdir_pos : 0 < ∫ x : Euc(d),
      @inner ℝ _ _ (gradient f x) (gradient f x) * gibbsDensityRV V σ x :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
      (((contDiff_gradient hf).continuous.inner (𝕜 := ℝ)
        (contDiff_gradient hf).continuous).mul (contDiff_gibbsDensityRV σ hV).continuous)
      hint_grad
      (fun x ↦ mul_nonneg real_inner_self_nonneg (gibbsDensityRV_pos V σ x).le)
      (ne_of_gt (mul_pos (real_inner_self_pos.mpr hy₀) (gibbsDensityRV_pos V σ y₀)))
  have hint_op : Integrable (fun x ↦ f x * langevinNegGen V σ f x * gibbsDensityRV V σ x) := by
    have hfun : (fun x : Euc(d) ↦ f x * langevinNegGen V σ f x * gibbsDensityRV V σ x) =
        fun x ↦ ε * ((f x * f x) * gibbsDensityRV V σ x) :=
      funext fun x ↦ by rw [heig x]; ring
    rw [hfun]
    exact hf_l2.const_mul ε
  have hprod_pos : 0 < ε * ∫ x : Euc(d), (f x * f x) * gibbsDensityRV V σ x := by
    rw [← MeasureTheory.integral_const_mul,
      show (fun x : Euc(d) ↦ ε * ((f x * f x) * gibbsDensityRV V σ x)) =
        fun x ↦ f x * langevinNegGen V σ f x * gibbsDensityRV V σ x from
        funext fun x ↦ by rw [heig x]; ring,
      integral_mul_langevinNegGen_mul_gibbs_eq_of_integrable hV hf hf hσ hint_op hint_grad
        (integrable_abs_mul_norm_grad_gibbs_of_l2 σ hV hf hf_l2 hgrad_l2)]
    exact mul_pos (by positivity) hdir_pos
  exact pos_of_mul_pos_left hprod_pos (integral_sq_mul_gibbs_pos σ hV hf hf_l2 hf0).le

end StationarityAndIBP

/-! ### 4. Concrete non-vacuity and sign-sharpness witnesses -/

section Witnesses

private lemma gradient_half_norm_sq {d : ℕ} (x : Euc(d)) :
    gradient (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) x = x := by
  have hfd : fderiv ℝ (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) x =
      InnerProductSpace.toDual ℝ (Euc(d)) x := by
    rw [show (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) = fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 from
      funext fun y ↦ by ring]
    ext v; rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv]; simp
  rw [gradient, hfd, LinearIsometryEquiv.symm_apply_apply]

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` for `V(x) = ‖x‖^2 / 2` and
`σ = 1`: `V` is `C²`, `gibbsDensityRV V 1` is stationary for `langevinFokkerPlanckOp V 1`, takes
value `1` at `0` and `exp (-1)` at `e₀`, constant density `1` is non-stationary at `0`, and
`langevinNegGen V 1 (fun x ↦ x 0) e₀ = 1`. -/
private theorem harmonicPotential_langevinFokkerPlanckOp_gibbs_witness :
    let V : Euc(1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let e₀ : Euc(1) := EuclideanSpace.single 0 1
    ContDiff ℝ 2 V ∧ (∀ x, langevinFokkerPlanckOp V 1 (gibbsDensityRV V 1) x = 0) ∧
      gibbsDensityRV V 1 0 = 1 ∧ gibbsDensityRV V 1 e₀ = Real.exp (-1) ∧
      gibbsDensityRV V 1 e₀ ≠ 1 ∧ langevinFokkerPlanckOp V 1 (fun _ ↦ 1) 0 = 1 ∧
      langevinNegGen V 1 (fun x ↦ x 0) e₀ = 1 := by
  dsimp only
  let V : Euc(1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let e₀ : Euc(1) := EuclideanSpace.single 0 1
  have hV : ContDiff ℝ 2 V := (contDiff_norm_sq ℝ).div_const 2
  have hgV : gradient V = fun y ↦ y := funext gradient_half_norm_sq
  have hgibbs_e0 : gibbsDensityRV V 1 e₀ = Real.exp (-1) := by
    simp [gibbsDensityRV_apply, V, e₀, PiLp.norm_single]
  have hconst_fp : langevinFokkerPlanckOp V 1 (fun _ ↦ 1) 0 = 1 := by
    rw [langevinFokkerPlanckOp_apply,
      show (fun y : Euc(1) ↦ (1 : ℝ) • gradient V y) = fun y ↦ y from
        funext fun y ↦ by simp [hgV],
      MeasureTheory.fderivDivergence_id, InnerProductSpace.laplacian_const]
    norm_num
  have hgen_lin : langevinNegGen V 1 (fun x ↦ x 0) e₀ = 1 := by
    let p₀ : Euc(1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hlin_c2 : ContDiff ℝ 2 (fun x : Euc(1) ↦ x 0) := p₀.contDiff
    have hgrad_lin : ∀ y : Euc(1), gradient (fun x : Euc(1) ↦ x 0) y = e₀ := fun y ↦ by
      rw [gradient, show fderiv ℝ (fun x : Euc(1) ↦ x 0) y = p₀ from p₀.fderiv]
      apply (InnerProductSpace.toDual ℝ (Euc(1))).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      ext z; simp [p₀, e₀, EuclideanSpace.inner_single_left]
    have hlap_lin : Laplacian.laplacian (fun x : Euc(1) ↦ x 0) e₀ = 0 := by
      rw [← fderivDivergence_gradient_eq_laplacian hlin_c2.contDiffAt, funext hgrad_lin,
        fderivDivergence_const]
    rw [langevinNegGen_apply, hgV, hgrad_lin, hlap_lin]; simp [e₀]
  refine ⟨hV, langevinFokkerPlanckOp_gibbsDensityRV_eq_zero hV one_ne_zero,
    by simp [gibbsDensityRV_apply],
    hgibbs_e0, by rw [hgibbs_e0]; exact ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num)),
    hconst_fp, hgen_lin⟩

/-- Sign-sharpness witness for `langevinFokkerPlanckOp`: on `V(x) = ‖x‖^2 / 2` in dimension `1`
with `σ = 1`, flipping `+div` to `-div` breaks Gibbs stationarity at `0` (yielding `-2 ≠ 0`). -/
private theorem harmonicPotential_fokkerPlanck_sign_sharpness_witness :
    let V : Euc(1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    (-MeasureTheory.fderivDivergence (fun y ↦ gibbsDensityRV V 1 y • gradient V y) 0 +
      ((1 : ℝ) ^ 2 / 2) * Laplacian.laplacian (gibbsDensityRV V 1) 0 = -2) := by
  dsimp only
  let V : Euc(1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hV : ContDiff ℝ 2 V := (contDiff_norm_sq ℝ).div_const 2
  have hstat := langevinFokkerPlanckOp_gibbsDensityRV_eq_zero hV one_ne_zero 0
  rw [langevinFokkerPlanckOp_apply] at hstat
  have hdiv :
      MeasureTheory.fderivDivergence (fun y ↦ gibbsDensityRV V 1 y • gradient V y) 0 = 1 := by
    rw [fderivDivergence_scalar_smul
        ((contDiff_gibbsDensityRV 1 hV).differentiable (by norm_num) 0)
        (differentiableAt_gradient hV.contDiffAt), funext gradient_half_norm_sq]
    simp [V, gibbsDensityRV_apply]
  linarith

/-- Non-vacuity witness for weighted $H^1(\pi)$ eigenfunction spectral theorems: on `Euc(1)` with
`V(x) = ‖x‖^2 / 2`, `σ = 1`, and `f(x) = x 0`, `f` is a non-constant `H^1(π)` eigenfunction with
eigenvalue `ε = 1 > 0` and zero Gibbs expectation `∫ x, f x * π x = 0`. -/
private theorem harmonicPotential_eigenfunction_witness :
    let V : Euc(1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let f : Euc(1) → ℝ := fun x ↦ x 0
    (∀ x, langevinNegGen V 1 f x = (1 : ℝ) * f x) ∧
      (∫ x : Euc(1), f x * gibbsDensityRV V 1 x) = 0 ∧
      0 < (1 : ℝ) := by
  dsimp only
  let V : Euc(1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let f : Euc(1) → ℝ := fun x ↦ x 0
  let e₀ : Euc(1) := EuclideanSpace.single 0 1
  let p₀ : Euc(1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hV : ContDiff ℝ 2 V := (contDiff_norm_sq ℝ).div_const 2
  have hf : ContDiff ℝ 2 f := p₀.contDiff
  have hgV : gradient V = fun y ↦ y := funext gradient_half_norm_sq
  have hgrad_f : ∀ y : Euc(1), gradient f y = e₀ := fun y ↦ by
    rw [gradient, show fderiv ℝ f y = p₀ from p₀.fderiv]
    apply (InnerProductSpace.toDual ℝ (Euc(1))).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext z; simp [p₀, e₀, EuclideanSpace.inner_single_left]
  have hlap_f : ∀ y : Euc(1), Laplacian.laplacian f y = 0 := fun y ↦ by
    rw [← fderivDivergence_gradient_eq_laplacian hf.contDiffAt, funext hgrad_f,
      fderivDivergence_const]
  have heig : ∀ x, langevinNegGen V 1 f x = (1 : ℝ) * f x := fun x ↦ by
    rw [langevinNegGen_apply, hgV, hgrad_f, hlap_f]
    simp [f, e₀, EuclideanSpace.inner_single_right]
  let me : (Fin 1 → ℝ) ≃ᵐ Euc(1) := MeasurableEquiv.toLp 2 (Fin 1 → ℝ)
  let fu : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let me_real : ℝ ≃ᵐ Euc(1) := fu.symm.trans me
  have hmp : MeasurePreserving me_real volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hme_coord (t : ℝ) : me_real t 0 = t := rfl
  have hme_norm (t : ℝ) : ‖me_real t‖ ^ 2 = t ^ 2 := by
    have hsingle : me_real t = EuclideanSpace.single (0 : Fin 1) t := by
      ext i; fin_cases i; rfl
    rw [hsingle, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  have hg_int : Integrable (fun x : Euc(1) ↦ gibbsDensityRV V 1 x) := by
    rw [← hmp.integrable_comp_emb me_real.measurableEmbedding]
    have hfun : ((fun x : Euc(1) ↦ gibbsDensityRV V 1 x) ∘ me_real) =
        fun t : ℝ ↦ Real.exp (-t ^ 2) :=
      funext fun t ↦ by
        dsimp only [Function.comp_apply, V]
        rw [gibbsDensityRV_apply, hme_norm t]
        ring_nf
    rw [hfun]
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have hhalf_int : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hf_int : Integrable (fun x : Euc(1) ↦ f x * gibbsDensityRV V 1 x) := by
    rw [← hmp.integrable_comp_emb me_real.measurableEmbedding]
    refine hhalf_int.mono'
      (((hf.continuous.mul (contDiff_gibbsDensityRV 1 hV).continuous).measurable.comp
        me_real.measurable).aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
    have hgibbs_eq : gibbsDensityRV V 1 (me_real t) = Real.exp (-t ^ 2) := by
      rw [gibbsDensityRV_apply]; dsimp only [V]; rw [hme_norm t]; ring_nf
    have hcoord_le : |t| ≤ Real.exp (t ^ 2 / 2) := by
      have h1 : 2 * |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
      linarith [Real.add_one_le_exp (t ^ 2 / 2)]
    dsimp only [Function.comp_apply, f]
    rw [hme_coord t, hgibbs_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |t| * Real.exp (-t ^ 2) ≤ Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2) :=
          mul_le_mul_of_nonneg_right hcoord_le (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hf_l2 : Integrable (fun x : Euc(1) ↦ (f x * f x) * gibbsDensityRV V 1 x) := by
    rw [← hmp.integrable_comp_emb me_real.measurableEmbedding]
    refine (hhalf_int.const_mul 2).mono'
      ((((hf.continuous.mul hf.continuous).mul
        (contDiff_gibbsDensityRV 1 hV).continuous).measurable.comp
        me_real.measurable).aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
    have hgibbs_eq : gibbsDensityRV V 1 (me_real t) = Real.exp (-t ^ 2) := by
      rw [gibbsDensityRV_apply]; dsimp only [V]; rw [hme_norm t]; ring_nf
    have hsq_le : t * t ≤ 2 * Real.exp (t ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (t ^ 2 / 2)]
    dsimp only [Function.comp_apply, f]
    rw [hme_coord t, hgibbs_eq, Real.norm_of_nonneg
      (mul_nonneg (mul_self_nonneg t) (Real.exp_pos _).le)]
    calc (t * t) * Real.exp (-t ^ 2) ≤ (2 * Real.exp (t ^ 2 / 2)) * Real.exp (-t ^ 2) :=
          mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hgrad_int : Integrable (fun x : Euc(1) ↦ ‖gradient f x‖ * gibbsDensityRV V 1 x) := by
    simpa [hgrad_f, e₀, PiLp.norm_single] using hg_int
  have hgrad_l2 : Integrable (fun x : Euc(1) ↦ ‖gradient f x‖ ^ 2 * gibbsDensityRV V 1 x) := by
    simpa [hgrad_f, e₀, PiLp.norm_single] using hg_int
  have hnonconst : ∃ x y : Euc(1), f x ≠ f y :=
    ⟨0, e₀, by simp [f, e₀]⟩
  exact ⟨heig,
    integral_mul_gibbs_eq_zero_of_langevinNegGen_eq_smul hV hf one_ne_zero hf_int hgrad_int
      heig one_ne_zero,
    pos_of_langevinNegGen_eq_smul hV hf one_ne_zero hf_l2 hgrad_l2 heig hnonconst⟩

end Witnesses

end PaperLib.ProbabilityTheory

end
