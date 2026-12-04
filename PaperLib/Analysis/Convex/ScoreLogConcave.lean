/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.LogConcave
public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import PaperLib.Probability.ReversibleDiffusion.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Strong

/-!
# Score Functions, Log-Density Hessians, Strong Log-Concavity, and Score Error Conditions

This module develops foundational Euclidean calculus and convexity theory for score functions
$\nabla \log p$ and log-density Hessians $\nabla^2 \log p$ of probability densities on
`EuclideanSpace ℝ (Fin d)`, together with canonical bridges to `TauCeti.LogConcave`,
`Convex.LogConcaveOn`, and `MeasureTheory.logConcaveMeasure`, Lipschitz score, strong monotonicity,
Hessian Loewner bounds, $L^q$ and exponential-moment score error conditions, and a canonical
isotropic multivariate Gaussian witness. All results use only standard Lean axioms.

## Main declarations

* `StrongConvexOn.add_convexOn_univ`, `StrongConvexOn.add_quadratic_linearMap`: preservation of
  strong convexity under addition of globally convex functions and quadratic linear-measurement
  penalties.
* `MeasureTheory.scoreFunction`, `MeasureTheory.eucHessianMatrix`,
  `MeasureTheory.logDensityHessian`: score vector $\nabla \log p$, Euclidean Hessian matrix
  $\nabla^2 f$, and log-density Hessian $\nabla^2 \log p$, with scaling and exponential-potential
  identities.
* `MeasureTheory.IsStronglyLogConcaveDensity`: strongly log-concave probability densities,
  identification with `MeasureTheory.logConcaveDensity` and `MeasureTheory.logConcaveMeasure`,
  probability-measure certification, unique global mode, vanishing score at the mode, monotonicity
  in the strong log-concavity parameter, and exact equivalences and coercions onto the canonical
  carriers `TauCeti.LogConcave` and `Convex.LogConcaveOn`.
* `MeasureTheory.HasLipschitzScoreOn`, `MeasureTheory.HasLipschitzScore`,
  `MeasureTheory.IsStronglyMonotoneNegScoreOn`, `MeasureTheory.HasLogHessianBoundsOn`:
  Lipschitz score regularity, strong monotonicity of $-\nabla \log p$ (derived from strong
  convexity of $-\log p$), and two-sided Loewner bounds on $\nabla^2 \log p$.
* `MeasureTheory.HasLpScoreError`, `MeasureTheory.HasLpScoreError.two_of_four`,
  `MeasureTheory.HasMGFScoreError`: $L^q$ and exponential-moment score approximation conditions,
  including the $L^4 \implies L^2$ implication on probability spaces.
* `MeasureTheory.scoreFunction_isotropicGaussian`,
  `MeasureTheory.isStronglyLogConcaveDensity_isotropicGaussian`,
  `MeasureTheory.hasLipschitzScore_isotropicGaussian`,
  `MeasureTheory.logDensityHessian_isotropicGaussian`,
  `MeasureTheory.hasLogHessianBoundsOn_isotropicGaussian`,
  `MeasureTheory.logConcave_isotropicGaussian`, `MeasureTheory.logConcaveOn_isotropicGaussian`:
  canonical isotropic Gaussian witness across score, Hessian, and log-concavity carriers.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Strong Convexity Preservation under Convex and Quadratic Additions -/

namespace StrongConvexOn

/-- Adding a globally convex function preserves `α`-strong convexity on any set `s`. -/
theorem add_convexOn_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {α : ℝ} {V g : E → ℝ}
    (hV : StrongConvexOn s α V) (hg : ConvexOn ℝ Set.univ g) :
    StrongConvexOn s α (fun x ↦ V x + g x) := by
  refine ⟨hV.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hV.2 hx hy ha hb hab
  have h2 := hg.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

private lemma convexOn_univ_norm_sq_sub_linearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) (y : F) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x ↦ ‖y - L x‖ ^ 2 * c) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : y - L (a • x₁ + b • x₂) = a • (y - L x₁) + b • (y - L x₂) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    have hy : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
    nth_rw 1 [← hy]
    abel
  have hnorm : ‖y - L (a • x₁ + b • x₂)‖ ≤ a * ‖y - L x₁‖ + b * ‖y - L x₂‖ := by
    rw [hlin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖y - L (a • x₁ + b • x₂)‖ ^ 2 ≤
      a * ‖y - L x₁‖ ^ 2 + b * ‖y - L x₂‖ ^ 2 := by
    have h1 : ‖y - L (a • x₁ + b • x₂)‖ ^ 2 ≤ (a * ‖y - L x₁‖ + b * ‖y - L x₂‖) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hnorm
    have h2 : (a * ‖y - L x₁‖ + b * ‖y - L x₂‖) ^ 2 ≤
        a * ‖y - L x₁‖ ^ 2 + b * ‖y - L x₂‖ ^ 2 := by
      have hid : a * ‖y - L x₁‖ ^ 2 + b * ‖y - L x₂‖ ^ 2 -
          (a * ‖y - L x₁‖ + b * ‖y - L x₂‖) ^ 2 =
          a * b * (‖y - L x₁‖ - ‖y - L x₂‖) ^ 2 := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        ring
      have hnn : 0 ≤ a * b * (‖y - L x₁‖ - ‖y - L x₂‖) ^ 2 := by positivity
      linarith
    exact h1.trans h2
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hsq hc]

/-- Adding a quadratic linear-measurement penalty `x ↦ ‖y - A x‖ ^ 2 / (2 * η ^ 2)` (with `η ≠ 0`)
preserves `α`-strong convexity on any set `s`. -/
theorem add_quadratic_linearMap {m d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : StrongConvexOn s α V)
    (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hη : η ≠ 0) :
    StrongConvexOn s α
      (fun x ↦ V x + ‖y - Matrix.toEuclideanLin A x‖ ^ 2 / (2 * η ^ 2)) := by
  have hden : 0 < 2 * η ^ 2 := by positivity
  have hg : ConvexOn ℝ Set.univ
      (fun x ↦ ‖y - Matrix.toEuclideanLin A x‖ ^ 2 / (2 * η ^ 2)) := by
    simpa [div_eq_mul_inv] using
      convexOn_univ_norm_sq_sub_linearMap (Matrix.toEuclideanLin A) y (inv_pos.mpr hden).le
  exact hV.add_convexOn_univ hg

end StrongConvexOn

namespace MeasureTheory

/-! ### 2. Score Function and Log-Density Hessian -/

section ScoreAndHessian

variable {d : ℕ}

/-- The score function $\nabla \log p(x)$ of a function $p : \mathbb{R}^d \to \mathbb{R}$. -/
def scoreFunction (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ProbabilityTheory.eucGrad (fun y ↦ Real.log (p y)) x

/-- Definitional unfolding of `MeasureTheory.scoreFunction`. -/
theorem scoreFunction_def (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    scoreFunction p = fun x ↦ ProbabilityTheory.eucGrad (fun y ↦ Real.log (p y)) x := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.scoreFunction`. -/
@[simp, grind =]
theorem scoreFunction_apply (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scoreFunction p x = ProbabilityTheory.eucGrad (fun y ↦ Real.log (p y)) x := by
  rfl

/-- At a point where `p` is differentiable and strictly positive, the score equals
`(p x)⁻¹ • ∇p(x)`. -/
theorem scoreFunction_eq_inv_smul_eucGrad {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p x) (hpos : 0 < p x) :
    scoreFunction p x = (p x)⁻¹ • ProbabilityTheory.eucGrad p x := by
  rw [scoreFunction_apply,
    ProbabilityTheory.eucGrad_comp_scalar (Real.differentiableAt_log hpos.ne') hp,
    Real.deriv_log]

private lemma eucGrad_const_add (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.eucGrad (fun y ↦ c + f y) x = ProbabilityTheory.eucGrad f x := by
  rw [ProbabilityTheory.eucGrad_def, ProbabilityTheory.eucGrad_def]
  simp only [fderiv_const_add]

private lemma eucGrad_neg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.eucGrad (fun y ↦ -f y) x = -ProbabilityTheory.eucGrad f x := by
  rw [ProbabilityTheory.eucGrad_def, ProbabilityTheory.eucGrad_def]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ (-f) x) = _
  rw [fderiv_neg, map_neg]

/-- Multiplying a strictly positive density by a positive constant leaves its score invariant. -/
theorem scoreFunction_const_mul {p : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hc : 0 < c) (hp : ∀ y, 0 < p y) (x : EuclideanSpace ℝ (Fin d)) :
    scoreFunction (fun y ↦ c * p y) x = scoreFunction p x := by
  have heq : (fun y ↦ Real.log (c * p y)) = fun y ↦ Real.log c + Real.log (p y) := by
    ext y
    exact Real.log_mul hc.ne' (hp y).ne'
  rw [scoreFunction_apply, scoreFunction_apply, heq, eucGrad_const_add]

/-- The score of an unnormalized Boltzmann density `y ↦ exp (-V y)` equals `-∇V`. -/
theorem scoreFunction_exp_neg (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scoreFunction (fun y ↦ Real.exp (-V y)) x = -ProbabilityTheory.eucGrad V x := by
  have heq : (fun y ↦ Real.log (Real.exp (-V y))) = fun y ↦ -V y := by
    ext y
    exact Real.log_exp (-V y)
  rw [scoreFunction_apply, heq, eucGrad_neg]

/-- The Euclidean Hessian matrix $(\partial_i \partial_j f(x))_{i,j}$ of a scalar function
$f : \mathbb{R}^d \to \mathbb{R}$. -/
def eucHessianMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ProbabilityTheory.eucHessian i j f x

/-- Definitional unfolding of `MeasureTheory.eucHessianMatrix`. -/
theorem eucHessianMatrix_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucHessianMatrix f = fun x ↦ Matrix.of fun i j ↦ ProbabilityTheory.eucHessian i j f x := by
  rfl

/-- Entrywise evaluation of `MeasureTheory.eucHessianMatrix`. -/
@[simp, grind =]
theorem eucHessianMatrix_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    eucHessianMatrix f x i j = ProbabilityTheory.eucHessian i j f x := by
  rfl

/-- Adding a constant to a function does not change its Euclidean Hessian matrix. -/
theorem eucHessianMatrix_const_add (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucHessianMatrix (fun y ↦ c + f y) x = eucHessianMatrix f x := by
  ext i j
  have hpj : ProbabilityTheory.eucPartial j (fun y ↦ c + f y) =
      ProbabilityTheory.eucPartial j f := by
    ext y
    simp only [ProbabilityTheory.eucPartial_apply, fderiv_const_add]
  simp only [eucHessianMatrix_apply, ProbabilityTheory.eucHessian_apply, hpj]

/-- The log-density Hessian matrix $\nabla^2 \log p(x)$ of $p : \mathbb{R}^d \to \mathbb{R}$. -/
def logDensityHessian (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  eucHessianMatrix (fun y ↦ Real.log (p y)) x

/-- Definitional unfolding of `MeasureTheory.logDensityHessian`. -/
theorem logDensityHessian_def (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    logDensityHessian p = fun x ↦ eucHessianMatrix (fun y ↦ Real.log (p y)) x := by
  rfl

/-- Entrywise evaluation of `MeasureTheory.logDensityHessian`. -/
@[simp, grind =]
theorem logDensityHessian_apply (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    logDensityHessian p x i j =
      ProbabilityTheory.eucHessian i j (fun y ↦ Real.log (p y)) x := by
  rfl

/-- Multiplying a strictly positive density by a positive constant leaves its log-density
Hessian invariant. -/
theorem logDensityHessian_const_mul {p : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hc : 0 < c) (hp : ∀ y, 0 < p y) (x : EuclideanSpace ℝ (Fin d)) :
    logDensityHessian (fun y ↦ c * p y) x = logDensityHessian p x := by
  have heq : (fun y ↦ Real.log (c * p y)) = fun y ↦ Real.log c + Real.log (p y) := by
    ext y
    exact Real.log_mul hc.ne' (hp y).ne'
  rw [logDensityHessian_def, logDensityHessian_def]
  dsimp only
  rw [heq, eucHessianMatrix_const_add]

end ScoreAndHessian

/-! ### 3. Strongly Log-Concave Densities, Lipschitz Score, Monotonicity, and Hessian Bounds -/

section StrongLogConcave

variable {d : ℕ}

/-- A probability density `p` on `EuclideanSpace ℝ (Fin d)` is `α`-strongly log-concave if it is
everywhere strictly positive, integrates to `1` against Lebesgue measure, and its negative
log-density `x ↦ -Real.log (p x)` is `α`-strongly convex on `Set.univ`. -/
def IsStronglyLogConcaveDensity (α : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, 0 < p x) ∧ Integrable p volume ∧ (∫ x, p x = 1) ∧
    StrongConvexOn Set.univ α (fun x ↦ -Real.log (p x))

/-- Definitional unfolding of `MeasureTheory.IsStronglyLogConcaveDensity`. -/
theorem isStronglyLogConcaveDensity_def (α : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyLogConcaveDensity α p =
      ((∀ x, 0 < p x) ∧ Integrable p volume ∧ (∫ x, p x = 1) ∧
        StrongConvexOn Set.univ α (fun x ↦ -Real.log (p x))) := by
  rfl

/-- Characterization of `MeasureTheory.IsStronglyLogConcaveDensity`. -/
@[simp]
theorem isStronglyLogConcaveDensity_iff {α : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyLogConcaveDensity α p ↔
      (∀ x, 0 < p x) ∧ Integrable p volume ∧ (∫ x, p x = 1) ∧
        StrongConvexOn Set.univ α (fun x ↦ -Real.log (p x)) := by
  rfl

/-- A strongly log-concave density is strictly positive everywhere. -/
theorem IsStronglyLogConcaveDensity.pos {α : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsStronglyLogConcaveDensity α p) (x : EuclideanSpace ℝ (Fin d)) :
    0 < p x :=
  hp.1 x

/-- A strongly log-concave density is integrable with respect to Lebesgue measure. -/
theorem IsStronglyLogConcaveDensity.integrable {α : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsStronglyLogConcaveDensity α p) :
    Integrable p volume :=
  hp.2.1

/-- A strongly log-concave density integrates to `1` against Lebesgue measure. -/
theorem IsStronglyLogConcaveDensity.integral_eq_one {α : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsStronglyLogConcaveDensity α p) :
    ∫ x, p x = 1 :=
  hp.2.2.1

/-- The negative log-density of an `α`-strongly log-concave density is `α`-strongly convex. -/
theorem IsStronglyLogConcaveDensity.strongConvexOn_neg_log {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsStronglyLogConcaveDensity α p) :
    StrongConvexOn Set.univ α (fun x ↦ -Real.log (p x)) :=
  hp.2.2.2

/-- Every strongly log-concave density coincides with `MeasureTheory.logConcaveDensity` of its
negative log-density potential. -/
theorem IsStronglyLogConcaveDensity.eq_logConcaveDensity {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsStronglyLogConcaveDensity α p) :
    p = logConcaveDensity (fun x ↦ -Real.log (p x)) := by
  have hexp : (fun x ↦ Real.exp (-(-Real.log (p x)))) = p := by
    ext x
    rw [neg_neg, Real.exp_log (hp.pos x)]
  ext x
  rw [logConcaveDensity_apply, logConcavePartition_def, hexp, hp.integral_eq_one, inv_one, one_mul,
    neg_neg, Real.exp_log (hp.pos x)]

/-- The measure `volume.withDensity (fun x ↦ ENNReal.ofReal (p x))` induced by a strongly
log-concave density `p` is a probability measure. -/
theorem IsStronglyLogConcaveDensity.isProbabilityMeasure_withDensity {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsStronglyLogConcaveDensity α p) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp.integrable (ae_of_all _ fun x ↦ (hp.pos x).le),
    hp.integral_eq_one, ENNReal.ofReal_one]

/-- Every `α`-strongly log-concave density with `0 < α` attains a unique global maximum (mode). -/
theorem IsStronglyLogConcaveDensity.existsUnique_mode {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hα : 0 < α) (hp : IsStronglyLogConcaveDensity α p) :
    ∃! θ : EuclideanSpace ℝ (Fin d), IsMaxOn p Set.univ θ := by
  have hiff : ∀ θ : EuclideanSpace ℝ (Fin d),
      IsMaxOn p Set.univ θ ↔ IsMinOn (fun x ↦ -Real.log (p x)) Set.univ θ := fun θ ↦ by
    constructor
    · intro hmax x _
      have hle : p x ≤ p θ := hmax (mem_univ x)
      exact neg_le_neg (Real.log_le_log (hp.pos x) hle)
    · intro hmin x _
      have hle : -Real.log (p θ) ≤ -Real.log (p x) := hmin (mem_univ x)
      exact (Real.log_le_log_iff (hp.pos x) (hp.pos θ)).mp (neg_le_neg_iff.mp hle)
  simpa only [hiff] using hp.strongConvexOn_neg_log.existsUnique_isMinOn_univ hα

/-- At any global mode where a strongly log-concave density `p` is differentiable, the score
vanishes. -/
theorem IsStronglyLogConcaveDensity.score_mode_eq_zero {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsStronglyLogConcaveDensity α p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : IsMaxOn p Set.univ θ)
    (hdiff : DifferentiableAt ℝ p θ) :
    scoreFunction p θ = 0 := by
  rw [scoreFunction_eq_inv_smul_eucGrad hdiff (hp.pos θ), ProbabilityTheory.eucGrad_def]
  have hfderiv : fderiv ℝ p θ = 0 := (hθ.isLocalMax Filter.univ_mem).fderiv_eq_zero
  simp [hfderiv]

private lemma strongConvexOn_neg_log_iff_concaveOn_log_add_sq_norm {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    StrongConvexOn Set.univ α (fun x ↦ -Real.log (p x)) ↔
      ConcaveOn ℝ Set.univ (fun x ↦ Real.log (p x) + (α / 2) * ‖x‖ ^ 2) := by
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
  have hneg : (fun x ↦ -Real.log (p x) - (α / 2) * ‖x‖ ^ 2) =
      -(fun x ↦ Real.log (p x) + (α / 2) * ‖x‖ ^ 2) := by
    ext x
    simp only [Pi.neg_apply]
    ring
  rw [hneg]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Characterization of `α`-strong log-concavity of a density `p` in terms of `TauCeti.LogConcave`
applied to the quadratically tilted density `x ↦ ENNReal.ofReal (p x * exp ((α / 2) * ‖x‖ ^ 2))`. -/
theorem isStronglyLogConcaveDensity_iff_logConcave {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyLogConcaveDensity α p ↔
      (∀ x, 0 < p x) ∧ Integrable p volume ∧ (∫ x, p x = 1) ∧
        TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (p x * Real.exp ((α / 2) * ‖x‖ ^ 2))) := by
  rw [isStronglyLogConcaveDensity_iff]
  refine and_congr_right fun hpos ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hexp : (fun x ↦ ENNReal.ofReal (p x * Real.exp ((α / 2) * ‖x‖ ^ 2))) =
      fun x ↦ ENNReal.ofReal (Real.exp (Real.log (p x) + (α / 2) * ‖x‖ ^ 2)) := by
    ext x
    rw [Real.exp_add, Real.exp_log (hpos x)]
  rw [hexp, TauCeti.logConcave_ofReal_exp_iff,
    strongConvexOn_neg_log_iff_concaveOn_log_add_sq_norm]

/-- Characterization of `0`-strong log-concavity of a density `p` via `TauCeti.LogConcave`. -/
theorem isStronglyLogConcaveDensity_zero_iff_logConcave
    {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyLogConcaveDensity 0 p ↔
      (∀ x, 0 < p x) ∧ Integrable p volume ∧ (∫ x, p x = 1) ∧
        TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (p x)) := by
  simpa using isStronglyLogConcaveDensity_iff_logConcave (α := 0) (p := p)

/-- Characterization of `α`-strong log-concavity of a density `p` in terms of `Convex.LogConcaveOn`
applied to the quadratically tilted density `x ↦ p x * exp ((α / 2) * ‖x‖ ^ 2)`. -/
theorem isStronglyLogConcaveDensity_iff_logConcaveOn {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyLogConcaveDensity α p ↔
      Integrable p volume ∧ (∫ x, p x = 1) ∧
        Convex.LogConcaveOn Set.univ (fun x ↦ p x * Real.exp ((α / 2) * ‖x‖ ^ 2)) := by
  rw [isStronglyLogConcaveDensity_iff]
  constructor
  · rintro ⟨hpos, hint, hInt, hsc⟩
    refine ⟨hint, hInt, ?_⟩
    have hpos' : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        0 < p x * Real.exp ((α / 2) * ‖x‖ ^ 2) :=
      fun x _ ↦ mul_pos (hpos x) (Real.exp_pos _)
    rw [Convex.logConcaveOn_iff_concaveOn_log hpos']
    have hlog : (fun x ↦ Real.log (p x * Real.exp ((α / 2) * ‖x‖ ^ 2))) =
        fun x ↦ Real.log (p x) + (α / 2) * ‖x‖ ^ 2 := by
      ext x
      rw [Real.log_mul (hpos x).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hlog]
    exact strongConvexOn_neg_log_iff_concaveOn_log_add_sq_norm.mp hsc
  · rintro ⟨hint, hInt, hlc⟩
    have hpos : ∀ x, 0 < p x := fun x ↦
      pos_of_mul_pos_left (hlc.pos (mem_univ x)) (Real.exp_pos _).le
    refine ⟨hpos, hint, hInt, ?_⟩
    have hlog : (fun x ↦ Real.log (p x) + (α / 2) * ‖x‖ ^ 2) =
        fun x ↦ Real.log (p x * Real.exp ((α / 2) * ‖x‖ ^ 2)) := by
      ext x
      rw [Real.log_mul (hpos x).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [strongConvexOn_neg_log_iff_concaveOn_log_add_sq_norm, hlog]
    exact hlc.concaveOn_log

/-- Characterization of `0`-strong log-concavity of a density `p` via `Convex.LogConcaveOn`. -/
theorem isStronglyLogConcaveDensity_zero_iff_logConcaveOn
    {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyLogConcaveDensity 0 p ↔
      Integrable p volume ∧ (∫ x, p x = 1) ∧ Convex.LogConcaveOn Set.univ p := by
  simpa using isStronglyLogConcaveDensity_iff_logConcaveOn (α := 0) (p := p)

/-- Monotonicity of `IsStronglyLogConcaveDensity` in the strong log-concavity parameter:
if `p` is `α₂`-strongly log-concave and `α₁ ≤ α₂`, then `p` is `α₁`-strongly log-concave. -/
theorem IsStronglyLogConcaveDensity.mono {α₁ α₂ : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsStronglyLogConcaveDensity α₂ p) (hα : α₁ ≤ α₂) :
    IsStronglyLogConcaveDensity α₁ p := by
  refine ⟨hp.pos, hp.integrable, hp.integral_eq_one, convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h2 := hp.strongConvexOn_neg_log.2 hx hy ha hb hab
  have hmul : α₁ / 2 * a * b * ‖x - y‖ ^ 2 ≤ α₂ / 2 * a * b * ‖x - y‖ ^ 2 := by
    have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
    nlinarith
  linarith

/-- Every `α`-strongly log-concave density has a `TauCeti.LogConcave` quadratic tilt
`x ↦ ENNReal.ofReal (p x * exp ((α / 2) * ‖x‖ ^ 2))`. -/
theorem IsStronglyLogConcaveDensity.logConcave_mul_exp_sq_norm {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsStronglyLogConcaveDensity α p) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (p x * Real.exp ((α / 2) * ‖x‖ ^ 2))) :=
  (isStronglyLogConcaveDensity_iff_logConcave.mp hp).2.2.2

/-- Every `α`-strongly log-concave density with `0 ≤ α` is `TauCeti.LogConcave`. -/
theorem IsStronglyLogConcaveDensity.logConcave {α : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : 0 ≤ α) (hp : IsStronglyLogConcaveDensity α p) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (p x)) :=
  (isStronglyLogConcaveDensity_zero_iff_logConcave.mp (hp.mono hα)).2.2.2

/-- Every `α`-strongly log-concave density with `0 ≤ α` satisfies `Convex.LogConcaveOn Set.univ`. -/
theorem IsStronglyLogConcaveDensity.logConcaveOn {α : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : 0 ≤ α) (hp : IsStronglyLogConcaveDensity α p) :
    Convex.LogConcaveOn Set.univ p :=
  (isStronglyLogConcaveDensity_zero_iff_logConcaveOn.mp (hp.mono hα)).2.2

/-- Every `α`-strongly log-concave density with `0 ≤ α` has a concave log-density on `Set.univ`. -/
theorem IsStronglyLogConcaveDensity.concaveOn_log {α : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : 0 ≤ α) (hp : IsStronglyLogConcaveDensity α p) :
    ConcaveOn ℝ Set.univ (fun x ↦ Real.log (p x)) :=
  (hp.logConcaveOn hα).concaveOn_log

/-- The probability measure with density `p` coincides with `MeasureTheory.logConcaveMeasure` of
the negative log-density potential `x ↦ -Real.log (p x)`. -/
theorem IsStronglyLogConcaveDensity.eq_logConcaveMeasure {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsStronglyLogConcaveDensity α p) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) =
      logConcaveMeasure (fun x ↦ -Real.log (p x)) := by
  rw [logConcaveMeasure_def, ← hp.eq_logConcaveDensity]

/-- The score function of `p` is `L`-Lipschitz on a set `S`. -/
def HasLipschitzScoreOn (L : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ‖scoreFunction p x - scoreFunction p y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `MeasureTheory.HasLipschitzScoreOn`. -/
theorem hasLipschitzScoreOn_def (L : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasLipschitzScoreOn L S p =
      (∀ x ∈ S, ∀ y ∈ S, ‖scoreFunction p x - scoreFunction p y‖ ≤ L * ‖x - y‖) := by
  rfl

/-- Characterization of `MeasureTheory.HasLipschitzScoreOn`. -/
@[simp]
theorem hasLipschitzScoreOn_iff {L : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasLipschitzScoreOn L S p ↔
      ∀ x ∈ S, ∀ y ∈ S, ‖scoreFunction p x - scoreFunction p y‖ ≤ L * ‖x - y‖ := by
  rfl

/-- The score function of `p` is globally `L`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
def HasLipschitzScore (L : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  HasLipschitzScoreOn L Set.univ p

/-- Definitional unfolding of `MeasureTheory.HasLipschitzScore`. -/
theorem hasLipschitzScore_def (L : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasLipschitzScore L p = HasLipschitzScoreOn L Set.univ p := by
  rfl

/-- Characterization of `MeasureTheory.HasLipschitzScore`. -/
@[simp]
theorem hasLipschitzScore_iff {L : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasLipschitzScore L p ↔
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖scoreFunction p x - scoreFunction p y‖ ≤ L * ‖x - y‖ := by
  simp [HasLipschitzScore, HasLipschitzScoreOn]

/-- Restricting a Lipschitz score condition to a subset `T ⊆ S`. -/
theorem HasLipschitzScoreOn.mono {L : ℝ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (h : HasLipschitzScoreOn L S p) (hTS : T ⊆ S) :
    HasLipschitzScoreOn L T p :=
  fun x hx y hy ↦ h x (hTS hx) y (hTS hy)

/-- A globally `L`-Lipschitz score is `L`-Lipschitz on every subset `S`. -/
theorem HasLipschitzScore.hasLipschitzScoreOn {L : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasLipschitzScore L p) (S : Set (EuclideanSpace ℝ (Fin d))) :
    HasLipschitzScoreOn L S p :=
  HasLipschitzScoreOn.mono h (subset_univ S)

/-- Linear score growth away from a stationary point (mode) under `HasLipschitzScoreOn`. -/
theorem HasLipschitzScoreOn.norm_le_of_mode {L : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (h : HasLipschitzScoreOn L S p)
    {θ x : EuclideanSpace ℝ (Fin d)} (hθ0 : scoreFunction p θ = 0) (hθ : θ ∈ S) (hx : x ∈ S) :
    ‖scoreFunction p x‖ ≤ L * ‖x - θ‖ := by
  have h1 := h x hx θ hθ
  rw [hθ0, sub_zero] at h1
  exact h1

/-- The negative score `-∇ log p` is `α`-strongly monotone on a set `S`:
`α * ‖x - y‖ ^ 2 ≤ ⟪∇ log p(y) - ∇ log p(x), x - y⟫` for all `x, y ∈ S`. -/
def IsStronglyMonotoneNegScoreOn (α : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, α * ‖x - y‖ ^ 2 ≤ ⟪scoreFunction p y - scoreFunction p x, x - y⟫

/-- Definitional unfolding of `MeasureTheory.IsStronglyMonotoneNegScoreOn`. -/
theorem isStronglyMonotoneNegScoreOn_def (α : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyMonotoneNegScoreOn α S p =
      (∀ x ∈ S, ∀ y ∈ S, α * ‖x - y‖ ^ 2 ≤ ⟪scoreFunction p y - scoreFunction p x, x - y⟫) := by
  rfl

/-- Characterization of `MeasureTheory.IsStronglyMonotoneNegScoreOn`. -/
@[simp]
theorem isStronglyMonotoneNegScoreOn_iff {α : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyMonotoneNegScoreOn α S p ↔
      ∀ x ∈ S, ∀ y ∈ S, α * ‖x - y‖ ^ 2 ≤ ⟪scoreFunction p y - scoreFunction p x, x - y⟫ := by
  rfl

/-- Restricting strong monotonicity of the negative score to a subset `T ⊆ S`. -/
theorem IsStronglyMonotoneNegScoreOn.mono {α : ℝ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsStronglyMonotoneNegScoreOn α S p) (hTS : T ⊆ S) :
    IsStronglyMonotoneNegScoreOn α T p :=
  fun x hx y hy ↦ h x (hTS hx) y (hTS hy)

/-- If the negative log-density `V = fun x ↦ -Real.log (p x)` is `α`-strongly convex on `S` and
differentiable at every point of `S`, then `-∇ log p` is `α`-strongly monotone on `S`. -/
theorem isStronglyMonotoneNegScoreOn_of_strongConvexOn {α : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : StrongConvexOn S α (fun x ↦ -Real.log (p x)))
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ (fun y ↦ -Real.log (p y)) x) :
    IsStronglyMonotoneNegScoreOn α S p := by
  intro x hx y hy
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -Real.log (p z)
  have hxy := hV.add_add_le_of_hasFDerivWithinAt hx hy (hdiff x hx).hasFDerivAt.hasFDerivWithinAt
  have hyx := hV.add_add_le_of_hasFDerivWithinAt hy hx (hdiff y hy).hasFDerivAt.hasFDerivWithinAt
  have hnorm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  rw [hnorm] at hxy
  have hfx : fderiv ℝ V x (y - x) = ⟪scoreFunction p x, x - y⟫ := by
    rw [← ProbabilityTheory.inner_eucGrad]
    have hgx : ProbabilityTheory.eucGrad V x = -scoreFunction p x := by
      dsimp only [V]
      rw [eucGrad_neg, scoreFunction_apply]
    rw [hgx, inner_neg_left, ← inner_neg_right, neg_sub]
  have hfy : fderiv ℝ V y (x - y) = -⟪scoreFunction p y, x - y⟫ := by
    rw [← ProbabilityTheory.inner_eucGrad]
    have hgy : ProbabilityTheory.eucGrad V y = -scoreFunction p y := by
      dsimp only [V]
      rw [eucGrad_neg, scoreFunction_apply]
    rw [hgy, inner_neg_left]
  rw [hfx] at hxy
  rw [hfy] at hyx
  rw [inner_sub_left]
  linarith

/-- Two-sided Loewner bounds `-l • I ≼ ∇² log p(x) ≼ u • I` on a set `S`, expressed as
positive semidefiniteness of `logDensityHessian p x + l • 1` and
`u • 1 - logDensityHessian p x`. -/
def HasLogHessianBoundsOn (l u : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ S,
    (logDensityHessian p x + l • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      (u • (1 : Matrix (Fin d) (Fin d) ℝ) - logDensityHessian p x).PosSemidef

/-- Definitional unfolding of `MeasureTheory.HasLogHessianBoundsOn`. -/
theorem hasLogHessianBoundsOn_def (l u : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasLogHessianBoundsOn l u S p =
      (∀ x ∈ S,
        (logDensityHessian p x + l • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
          (u • (1 : Matrix (Fin d) (Fin d) ℝ) - logDensityHessian p x).PosSemidef) := by
  rfl

/-- Characterization of `MeasureTheory.HasLogHessianBoundsOn`. -/
@[simp]
theorem hasLogHessianBoundsOn_iff {l u : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasLogHessianBoundsOn l u S p ↔
      ∀ x ∈ S,
        (logDensityHessian p x + l • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
          (u • (1 : Matrix (Fin d) (Fin d) ℝ) - logDensityHessian p x).PosSemidef := by
  rfl

/-- Restricting log-density Hessian Loewner bounds to a subset `T ⊆ S`. -/
theorem HasLogHessianBoundsOn.mono {l u : ℝ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (h : HasLogHessianBoundsOn l u S p) (hTS : T ⊆ S) :
    HasLogHessianBoundsOn l u T p :=
  fun x hx ↦ h x (hTS hx)

/-- Weakening log-density Hessian Loewner bounds: if `-l • I ≼ H ≼ u • I` and `l ≤ l'`,
`u ≤ u'`, then `-l' • I ≼ H ≼ u' • I`. -/
theorem HasLogHessianBoundsOn.weaken {l u l' u' : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (h : HasLogHessianBoundsOn l u S p)
    (hl : l ≤ l') (hu : u ≤ u') :
    HasLogHessianBoundsOn l' u' S p := by
  intro x hx
  rcases h x hx with ⟨hlx, hux⟩
  constructor
  · have heq : logDensityHessian p x + l' • (1 : Matrix (Fin d) (Fin d) ℝ) =
        (logDensityHessian p x + l • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          (l' - l) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [sub_smul]
      abel
    rw [heq]
    exact hlx.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hl))
  · have heq : u' • (1 : Matrix (Fin d) (Fin d) ℝ) - logDensityHessian p x =
        (u • (1 : Matrix (Fin d) (Fin d) ℝ) - logDensityHessian p x) +
          (u' - u) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [sub_smul]
      abel
    rw [heq]
    exact hux.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hu))

end StrongLogConcave

/-! ### 4. Score Approximation Error Conditions ($L^q$ and Exponential Moment) -/

section ScoreError

variable {d : ℕ}

/-- An estimator `sHat` approximates a score `s` in `L^q(μ)` with accuracy `ε ≥ 0` if
`0 ≤ ε`, `x ↦ ‖sHat x - s x‖ ^ q` is `μ`-integrable, and its integral is at most `ε ^ q`. -/
def HasLpScoreError (q : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ Integrable (fun x ↦ ‖sHat x - s x‖ ^ q) μ ∧ ∫ x, ‖sHat x - s x‖ ^ q ∂μ ≤ ε ^ q

/-- Definitional unfolding of `MeasureTheory.HasLpScoreError`. -/
theorem hasLpScoreError_def (q : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    HasLpScoreError q μ s sHat ε =
      (0 ≤ ε ∧ Integrable (fun x ↦ ‖sHat x - s x‖ ^ q) μ ∧
        ∫ x, ‖sHat x - s x‖ ^ q ∂μ ≤ ε ^ q) := by
  rfl

/-- Characterization of `MeasureTheory.HasLpScoreError`. -/
@[simp]
theorem hasLpScoreError_iff {q : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ε : ℝ} :
    HasLpScoreError q μ s sHat ε ↔
      0 ≤ ε ∧ Integrable (fun x ↦ ‖sHat x - s x‖ ^ q) μ ∧
        ∫ x, ‖sHat x - s x‖ ^ q ∂μ ≤ ε ^ q := by
  rfl

/-- The exact score `s` satisfies `HasLpScoreError q μ s s ε` for every `0 < q` and `0 ≤ ε`. -/
theorem hasLpScoreError_self {q : ℝ} (hq : 0 < q) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε) :
    HasLpScoreError q μ s s ε := by
  have hzero : (fun x ↦ ‖s x - s x‖ ^ q) = fun _ ↦ (0 : ℝ) := by
    ext x
    simp [Real.zero_rpow hq.ne']
  rw [hasLpScoreError_iff, hzero]
  exact ⟨hε, integrable_zero _ _ μ, by simp [Real.rpow_nonneg hε q]⟩

/-- Increasing the error tolerance `ε₁ ≤ ε₂` preserves `HasLpScoreError` when `0 ≤ q`. -/
theorem hasLpScoreError_mono {q : ℝ} (hq : 0 ≤ q) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ε₁ ε₂ : ℝ}
    (hle : ε₁ ≤ ε₂) (h : HasLpScoreError q μ s sHat ε₁) :
    HasLpScoreError q μ s sHat ε₂ :=
  ⟨h.1.trans hle, h.2.1, h.2.2.trans (Real.rpow_le_rpow h.1 hle hq)⟩

/-- On a probability space, an `L^4` score error bound implies the corresponding `L^2` score
error bound with the same tolerance `ε`. -/
theorem HasLpScoreError.two_of_four {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ]
    {s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (h4 : HasLpScoreError 4 μ s sHat ε) :
    HasLpScoreError 2 μ s sHat ε := by
  have hε : 0 ≤ ε := h4.1
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖sHat x - s x‖ ^ (2 : ℝ)
  have hf_sq : ∀ x, (f x) ^ 2 = ‖sHat x - s x‖ ^ (4 : ℝ) := fun x ↦ by
    dsimp only [f]
    rw [← Real.rpow_natCast (‖sHat x - s x‖ ^ (2 : ℝ)) 2,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hf_eq_sqrt : f = fun x ↦ (‖sHat x - s x‖ ^ (4 : ℝ)) ^ ((1 : ℝ) / 2) := by
    ext x
    dsimp only [f]
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hf_meas : AEStronglyMeasurable f μ := by
    rw [hf_eq_sqrt]
    exact (continuous_id.rpow_const fun _ ↦
      Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp_aestronglyMeasurable
      h4.2.1.aestronglyMeasurable
  have hf_int : Integrable f μ := by
    refine ((integrable_const (1 : ℝ)).add h4.2.1).mono' hf_meas (ae_of_all _ fun x ↦ ?_)
    have hf_nn : 0 ≤ f x := Real.rpow_nonneg (norm_nonneg _) 2
    rw [Real.norm_of_nonneg hf_nn]
    change f x ≤ 1 + ‖sHat x - s x‖ ^ (4 : ℝ)
    rw [← hf_sq x]
    nlinarith [sq_nonneg (f x - 1)]
  refine ⟨hε, hf_int, ?_⟩
  let m : ℝ := ∫ x, f x ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) 2
  have hexp : ∀ x, (f x - m) ^ 2 = ‖sHat x - s x‖ ^ (4 : ℝ) - 2 * m * f x + m ^ 2 := fun x ↦ by
    rw [← hf_sq x]
    ring
  have hvar_nn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have h1 : Integrable (fun x ↦ ‖sHat x - s x‖ ^ (4 : ℝ) - 2 * m * f x) μ :=
    h4.2.1.sub (hf_int.const_mul (2 * m))
  have hvar_eq : ∫ x, (f x - m) ^ 2 ∂μ = (∫ x, ‖sHat x - s x‖ ^ (4 : ℝ) ∂μ) - m ^ 2 := by
    simp_rw [hexp]
    rw [integral_add h1 (integrable_const (m ^ 2)),
      integral_sub h4.2.1 (hf_int.const_mul (2 * m)),
      integral_const_mul, integral_const]
    have hμ1 : μ.real Set.univ = 1 := by simp [Measure.real, measure_univ]
    rw [smul_eq_mul, hμ1, one_mul]
    change (∫ x, ‖sHat x - s x‖ ^ (4 : ℝ) ∂μ) - 2 * m * m + m ^ 2 = _
    ring
  have hm_sq : m ^ 2 ≤ ε ^ (4 : ℝ) := by
    have hle1 : m ^ 2 ≤ ∫ x, ‖sHat x - s x‖ ^ (4 : ℝ) ∂μ := by linarith
    exact hle1.trans h4.2.2
  have hε4 : ε ^ (4 : ℝ) = (ε ^ (2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (ε ^ (2 : ℝ)) 2, ← Real.rpow_mul hε]
    norm_num
  rw [hε4] at hm_sq
  have hε2_nn : 0 ≤ ε ^ (2 : ℝ) := Real.rpow_nonneg hε 2
  change m ≤ ε ^ (2 : ℝ)
  exact (sq_le_sq₀ hm_nn hε2_nn).mp hm_sq

/-- An estimator `sHat` satisfies an exponential-moment (MGF) score error condition with scale
`ε > 0` under `μ` if `x ↦ exp (‖sHat x - s x‖ ^ 2 / ε ^ 2)` is `μ`-integrable. -/
def HasMGFScoreError (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Prop :=
  0 < ε ∧ Integrable (fun x ↦ Real.exp (‖sHat x - s x‖ ^ 2 / ε ^ 2)) μ

/-- Definitional unfolding of `MeasureTheory.HasMGFScoreError`. -/
theorem hasMGFScoreError_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    HasMGFScoreError μ s sHat ε =
      (0 < ε ∧ Integrable (fun x ↦ Real.exp (‖sHat x - s x‖ ^ 2 / ε ^ 2)) μ) := by
  rfl

/-- Characterization of `MeasureTheory.HasMGFScoreError`. -/
@[simp]
theorem hasMGFScoreError_iff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ε : ℝ} :
    HasMGFScoreError μ s sHat ε ↔
      0 < ε ∧ Integrable (fun x ↦ Real.exp (‖sHat x - s x‖ ^ 2 / ε ^ 2)) μ := by
  rfl

/-- On a finite measure space, the exact score `s` satisfies `HasMGFScoreError μ s s ε` for every
`0 < ε`. -/
theorem hasMGFScoreError_self (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    HasMGFScoreError μ s s ε := by
  refine ⟨hε, ?_⟩
  have hone : (fun x ↦ Real.exp (‖s x - s x‖ ^ 2 / ε ^ 2)) = fun _ ↦ (1 : ℝ) := by
    ext x
    simp
  rw [hone]
  exact integrable_const 1

/-- Enlarging the scale parameter `ε₁ ≤ ε₂` preserves `HasMGFScoreError`. -/
theorem HasMGFScoreError.mono {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ε₁ ε₂ : ℝ}
    (h : HasMGFScoreError μ s sHat ε₁) (hle : ε₁ ≤ ε₂) :
    HasMGFScoreError μ s sHat ε₂ := by
  have hε₂ : 0 < ε₂ := h.1.trans_le hle
  refine ⟨hε₂, ?_⟩
  have hcomp : (fun x ↦ Real.exp (‖sHat x - s x‖ ^ 2 / ε₂ ^ 2)) =
      fun x ↦ (Real.exp (‖sHat x - s x‖ ^ 2 / ε₁ ^ 2)) ^ (ε₁ ^ 2 / ε₂ ^ 2) := by
    ext x
    rw [← Real.exp_mul]
    congr 1
    have hε₁_ne : ε₁ ≠ 0 := h.1.ne'
    field_simp
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.exp (‖sHat x - s x‖ ^ 2 / ε₂ ^ 2)) μ := by
    rw [hcomp]
    have hcont : Continuous (fun t : ℝ ↦ t ^ (ε₁ ^ 2 / ε₂ ^ 2)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (div_nonneg (sq_nonneg _) (sq_nonneg _))
    exact hcont.comp_aestronglyMeasurable h.2.aestronglyMeasurable
  refine h.2.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos h.1)
    (sq_le_sq₀ h.1.le hε₂.le |>.mpr hle)

end ScoreError

/-! ### 5. Canonical Multivariate Isotropic Gaussian Witness -/

section IsotropicGaussian

variable {d : ℕ}

private lemma isotropicCov_posDef {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hσ)

private lemma isotropicCov_inv {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
    mul_inv_cancel₀ (sq_pos_of_pos hσ).ne', one_smul]

private lemma log_isotropicGaussian (μ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ
        (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) x) =
        C - (2 * σ ^ 2)⁻¹ * ‖x - μ‖ ^ 2 := by
  let S : Matrix (Fin d) (Fin d) ℝ := σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hdet : 0 < S.det := (isotropicCov_posDef (d := d) hσ).det_pos
  let A : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hA : 0 < A := by
    dsimp only [A]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hdet _)
  refine ⟨Real.log A, fun x ↦ ?_⟩
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  change Real.log (A * Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2)) = _
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hinv : S⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := isotropicCov_inv hσ
  have hlin : S⁻¹.toEuclideanLin (x - μ) = (σ ^ 2)⁻¹ • (x - μ) := by
    rw [hinv, map_smul, LinearMap.smul_apply]
    congr 1
    ext i
    simp [Matrix.toEuclideanLin]
  rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

private lemma hasFDerivAt_neg_half_inv_sq_norm_sub (μ : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -(2 * σ ^ 2)⁻¹ * ‖y - μ‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (-(σ ^ 2)⁻¹ • (x - μ))) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - μ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const μ
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - μ‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (x - μ)) x := by
    have h := hsub.inner ℝ hsub
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y - μ, y - μ⟫) =
        fun y ↦ ‖y - μ‖ ^ 2 := by
      ext y
      exact real_inner_self_eq_norm_sq (y - μ)
    rw [heq] at h
    convert h using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, FunLike.coe_smul, Pi.smul_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    rw [real_inner_comm v (x - μ)]
    ring
  have hcomp := hinner.const_mul (-(2 * σ ^ 2)⁻¹)
  convert hcomp using 1
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, inner_smul_left, conj_trivial]
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  field_simp

/-- The score function of the isotropic Gaussian density $\mathcal{N}(\mu, \sigma^2 I_d)$ is
$x \mapsto -\sigma^{-2}(x - \mu)$. -/
theorem scoreFunction_isotropicGaussian (μ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scoreFunction
      (TauCeti.Probability.multivariateGaussianPDFReal μ (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
      x = -(σ ^ 2)⁻¹ • (x - μ) := by
  obtain ⟨C, hC⟩ := log_isotropicGaussian μ hσ
  have heq : (fun y ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ
      (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) y)) =
      fun y ↦ C + (-(2 * σ ^ 2)⁻¹ * ‖y - μ‖ ^ 2) := by
    ext y
    rw [hC y]
    ring
  rw [scoreFunction_apply, heq, eucGrad_const_add, ProbabilityTheory.eucGrad_def]
  dsimp only
  rw [(hasFDerivAt_neg_half_inv_sq_norm_sub μ hσ x).fderiv]
  simp

/-- The isotropic Gaussian density $\mathcal{N}(\mu, \sigma^2 I_d)$ is $\sigma^{-2}$-strongly
log-concave. -/
theorem isStronglyLogConcaveDensity_isotropicGaussian (μ : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    IsStronglyLogConcaveDensity (σ ^ 2)⁻¹
      (TauCeti.Probability.multivariateGaussianPDFReal μ
        (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  let S : Matrix (Fin d) (Fin d) ℝ := σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal μ S
  have hS : S.PosDef := isotropicCov_posDef hσ
  have hpos : ∀ x, 0 < g x := fun x ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos μ x
  have hlint : ∫⁻ x, ENNReal.ofReal (g x) ∂volume = 1 := by
    have hmeas := TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ
    have h1 : (ProbabilityTheory.multivariateGaussian μ S) Set.univ = 1 := measure_univ
    rw [hmeas, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    simpa [TauCeti.Probability.multivariateGaussianPDF_def, g] using h1
  have hint : Integrable g volume := by
    refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (hpos x).le), hlint]
    exact ENNReal.one_lt_top
  have hInt : ∫ x, g x = 1 := by
    have h := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (hpos x).le)
      hint.aestronglyMeasurable
    rw [h, hlint, ENNReal.toReal_one]
  have hsc : StrongConvexOn Set.univ (σ ^ 2)⁻¹ (fun x ↦ -Real.log (g x)) := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    obtain ⟨C, hC⟩ := log_isotropicGaussian μ hσ
    have haff : (fun x ↦ -Real.log (g x) - (σ ^ 2)⁻¹ / 2 * ‖x‖ ^ 2) =
        fun x ↦ -(σ ^ 2)⁻¹ * ⟪x, μ⟫ + ((2 * σ ^ 2)⁻¹ * ‖μ‖ ^ 2 - C) := by
      ext x
      have hlog := hC x
      change -Real.log (g x) - (σ ^ 2)⁻¹ / 2 * ‖x‖ ^ 2 = _
      rw [hlog, norm_sub_sq_real]
      have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
      field_simp
      ring
    rw [haff]
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [inner_add_left, inner_smul_left, conj_trivial, smul_eq_mul]
    have hlin : (a + b) * ((2 * σ ^ 2)⁻¹ * ‖μ‖ ^ 2 - C) = (2 * σ ^ 2)⁻¹ * ‖μ‖ ^ 2 - C := by
      rw [hab, one_mul]
    linarith
  exact ⟨hpos, hint, hInt, hsc⟩

/-- The isotropic Gaussian density $\mathcal{N}(\mu, \sigma^2 I_d)$ has $\sigma^{-2}$-Lipschitz
score. -/
theorem hasLipschitzScore_isotropicGaussian (μ : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    HasLipschitzScore (σ ^ 2)⁻¹
      (TauCeti.Probability.multivariateGaussianPDFReal μ
        (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  rw [hasLipschitzScore_iff]
  intro x y
  rw [scoreFunction_isotropicGaussian μ hσ x, scoreFunction_isotropicGaussian μ hσ y]
  have hsub : -(σ ^ 2)⁻¹ • (x - μ) - -(σ ^ 2)⁻¹ • (y - μ) = -(σ ^ 2)⁻¹ • (x - y) := by
    rw [← smul_sub]
    congr 1
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσ))]

/-- The log-density Hessian of the isotropic Gaussian $\mathcal{N}(\mu, \sigma^2 I_d)$ is
identically $-\sigma^{-2} I_d$. -/
theorem logDensityHessian_isotropicGaussian (μ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    logDensityHessian
      (TauCeti.Probability.multivariateGaussianPDFReal μ (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
      x = -(σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let g := TauCeti.Probability.multivariateGaussianPDFReal μ
    (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
  ext i j
  rw [logDensityHessian_apply, ProbabilityTheory.eucHessian_apply]
  have hpj : ProbabilityTheory.eucPartial j (fun y ↦ Real.log (g y)) =
      fun y ↦ -(σ ^ 2)⁻¹ * (y j) + (σ ^ 2)⁻¹ * (μ j) := by
    ext y
    rw [← ProbabilityTheory.eucGrad_coord, ← scoreFunction_apply,
      scoreFunction_isotropicGaussian μ hσ y]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [hpj, ProbabilityTheory.eucPartial_apply]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (-(σ ^ 2)⁻¹) • EuclideanSpace.proj j
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -(σ ^ 2)⁻¹ * y j + (σ ^ 2)⁻¹ * μ j)
      L x := by
    simpa [L] using L.hasFDerivAt.add_const ((σ ^ 2)⁻¹ * μ j)
  rw [hfd.fderiv]
  change (-(σ ^ 2)⁻¹) * (EuclideanSpace.single i (1 : ℝ) j) =
    (-(σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

/-- The isotropic Gaussian $\mathcal{N}(\mu, \sigma^2 I_d)$ satisfies tight two-sided log-density
Hessian Loewner bounds with $l = \sigma^{-2}$ and $u = -\sigma^{-2}$. -/
theorem hasLogHessianBoundsOn_isotropicGaussian (μ : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    HasLogHessianBoundsOn (σ ^ 2)⁻¹ (-(σ ^ 2)⁻¹) Set.univ
      (TauCeti.Probability.multivariateGaussianPDFReal μ
        (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  intro x _
  rw [logDensityHessian_isotropicGaussian μ hσ x]
  constructor
  · have h0 : -(σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
      rw [neg_smul, neg_add_cancel]
    rw [h0]
    exact Matrix.PosSemidef.zero
  · have h0 : -(σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) -
        -(σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := sub_self _
    rw [h0]
    exact Matrix.PosSemidef.zero

/-- The isotropic Gaussian density $\mathcal{N}(\mu, \sigma^2 I_d)$ is `TauCeti.LogConcave`. -/
theorem logConcave_isotropicGaussian (μ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) :
    TauCeti.LogConcave
      (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ
        (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) x)) :=
  (isStronglyLogConcaveDensity_isotropicGaussian μ hσ).logConcave (inv_nonneg.mpr (sq_nonneg σ))

/-- The isotropic Gaussian density $\mathcal{N}(\mu, \sigma^2 I_d)$ satisfies
`Convex.LogConcaveOn Set.univ`. -/
theorem logConcaveOn_isotropicGaussian (μ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) :
    Convex.LogConcaveOn Set.univ
      (TauCeti.Probability.multivariateGaussianPDFReal μ
        (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
  (isStronglyLogConcaveDensity_isotropicGaussian μ hσ).logConcaveOn (inv_nonneg.mpr (sq_nonneg σ))

end IsotropicGaussian

end MeasureTheory
