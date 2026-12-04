/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.GibbsWeighted
public import PaperLib.Analysis.Matrix.LoewnerElliptic
public import PaperLib.Probability.Diffusion.MartingaleProblem

/-!
# Overdamped Langevin Dynamics on the Flat Torus

Reversible overdamped Langevin diffusions with space-dependent symmetric positive-semidefinite
diffusion matrices on the unit flat torus $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$:

1. **Drift and infinitesimal generator**: drift vector field, infinitesimal generator, and
   martingale-problem characterization over smooth test functions $C^\infty(\mathbb{T}^d)$.
2. **Gibbs-weighted Dirichlet energy, Rayleigh quotient, and spectral gap**: nonnegativity,
   scaling, additivity, Loewner monotonicity, and strict positivity for constant positive scalar
   diffusions via `UnitAddTorus.gibbs_poincare_inequality`.
3. **Weighted $L^p_V$ normalization and admissible diffusion sets**: weighted $L^p_V$ functional
   and norm, uniformly elliptic diffusion classes, pointwise weighted norm bounds, and
   integrability of the Dirichlet and weighted $L^p_V$ integrands.

## Main definitions

* `PaperLib.ProbabilityTheory.torusLangevinDrift`,
  `PaperLib.ProbabilityTheory.torusLangevinGenerator`,
  `PaperLib.ProbabilityTheory.IsTorusLangevinMartingaleSolution`: reversible overdamped Langevin
  drift, infinitesimal generator, and smooth martingale-problem formulation on $\mathbb{T}^d$.
* `PaperLib.ProbabilityTheory.torusDirichletEnergy`,
  `PaperLib.ProbabilityTheory.torusRayleighQuotient`,
  `PaperLib.ProbabilityTheory.torusLangevinSpectralGap`: Gibbs-weighted Dirichlet form,
  Rayleigh quotient, and variational spectral gap.
* `PaperLib.ProbabilityTheory.torusWeightedLpFunctional`,
  `PaperLib.ProbabilityTheory.torusWeightedLpNorm`,
  `PaperLib.ProbabilityTheory.torusEllipticDiffusionSet`,
  `PaperLib.ProbabilityTheory.torusAdmissibleDiffusionSet`: weighted $L^p_V$ functional and norm,
  weighted uniformly elliptic diffusion set, and $L^p_V$-ball admissible diffusion set.

## Main results

* `PaperLib.ProbabilityTheory.torusDirichletEnergy_nonneg`,
  `PaperLib.ProbabilityTheory.torusDirichletEnergy_mono`,
  `PaperLib.ProbabilityTheory.torusDirichletEnergy_const_scalar`: nonnegativity, a.e. Loewner
  monotonicity, and scalar-diffusion evaluation of the Gibbs-weighted Dirichlet energy.
* `PaperLib.ProbabilityTheory.torusLangevinSpectralGap_nonneg`,
  `PaperLib.ProbabilityTheory.torusLangevinSpectralGap_le_rayleigh`,
  `PaperLib.ProbabilityTheory.le_torusLangevinSpectralGap`,
  `PaperLib.ProbabilityTheory.torusLangevinSpectralGap_smul`,
  `PaperLib.ProbabilityTheory.torusLangevinSpectralGap_mono`,
  `PaperLib.ProbabilityTheory.torusLangevinSpectralGap_pos_const`: nonnegativity, variational
  upper and lower bounds, positive homogeneity, Loewner monotonicity, and strict positivity for
  constant positive scalar diffusions.
* `PaperLib.ProbabilityTheory.torusWeightedLpNorm_rpow_eq`,
  `PaperLib.ProbabilityTheory.torusWeightedLpNorm_smul_diff`,
  `PaperLib.ProbabilityTheory.torusWeightedLpNorm_mono`,
  `PaperLib.ProbabilityTheory.torusWeightedLpNorm_le_iff`,
  `PaperLib.ProbabilityTheory.torusEllipticDiffusionSet_ae_norm_mul_exp_neg_le`,
  `PaperLib.ProbabilityTheory.torusDirichletEnergy_integrable_of_mem_elliptic`,
  `PaperLib.ProbabilityTheory.torusWeightedLpFunctional_integrable_of_mem_elliptic`:
  weighted $L^p_V$ power identity, scaling, Loewner monotonicity, arbitrary-radius ball
  characterization, a.e. weighted norm bound for $b > 0$, and integrability of the Dirichlet and
  weighted $L^p_V$ integrands.

## References

* Grigorios A. Pavliotis, *Stochastic Processes and Applications*, Springer, 2014,
  DOI: 10.1007/978-1-4939-1323-7.
* Elton P. Hsu, *Stochastic Analysis on Manifolds*, American Mathematical Society, 2002,
  DOI: 10.1090/gsm/038.
* Dominique Bakry and Michel Émery, *Diffusions hypercontractives*, Séminaire de Probabilités
  XIX, Springer, 1985, DOI: 10.1007/bfb0075847.
* Vladimir I. Bogachev, Nicolai V. Krylov, Michael Röckner, and Stanislav V. Shaposhnikov,
  *Fokker–Planck–Kolmogorov Equations*, American Mathematical Society, 2015,
  DOI: 10.1090/surv/207.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff Matrix NNReal Pointwise

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ## Section 1: Drift, Infinitesimal Generator, and Martingale Problem -/

/-- Drift vector field $b(q) = -\mathcal{D}(q) \nabla V(q) + \mathrm{div}\,\mathcal{D}(q)$
for reversible overdamped Langevin dynamics on the unit flat torus $\mathbb{T}^d$. -/
def torusLangevinDrift {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(WithLp.toLp 2 (D q *ᵥ (UnitAddTorus.torusGrad V q).ofLp)) +
    UnitAddTorus.torusMatrixDiv D q

/-- Pointwise evaluation of `torusLangevinDrift`. -/
theorem torusLangevinDrift_apply {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : UnitAddTorus (Fin d)) :
    torusLangevinDrift V D q =
      -(WithLp.toLp 2 (D q *ᵥ (UnitAddTorus.torusGrad V q).ofLp)) +
        UnitAddTorus.torusMatrixDiv D q := by rfl

/-- Scaling the diffusion matrix field by a constant scalar scales `torusLangevinDrift`. -/
theorem torusLangevinDrift_smul_diff {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (t : ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) (q : UnitAddTorus (Fin d)) :
    torusLangevinDrift V (t • D) q = t • torusLangevinDrift V D q := by
  ext i
  simp only [torusLangevinDrift_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, UnitAddTorus.torusMatrixDiv_apply,
    Matrix.smul_apply]
  have hdiv :
      (∑ j : Fin d, UnitAddTorus.torusSliceDeriv j (fun p ↦ t * D p j i) q) =
        t * ∑ j : Fin d, UnitAddTorus.torusSliceDeriv j (fun p ↦ D p j i) q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ UnitAddTorus.torusSliceDeriv_smul j t (fun p ↦ D p j i) q
  rw [hdiv]
  ring

/-- For a constant diffusion matrix, the divergence term in `torusLangevinDrift` vanishes. -/
theorem torusLangevinDrift_const_matrix {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (q : UnitAddTorus (Fin d)) :
    torusLangevinDrift V (fun _ ↦ M) q =
      -(WithLp.toLp 2 (M *ᵥ (UnitAddTorus.torusGrad V q).ofLp)) := by
  rw [torusLangevinDrift_apply, UnitAddTorus.torusMatrixDiv_const, add_zero]

/-- Infinitesimal generator
$\mathcal{L}_{\mathcal{D}} \varphi(q) = b(q) \cdot \nabla \varphi(q) +
\mathcal{D}(q) : \nabla^2 \varphi(q)$ of overdamped Langevin dynamics on $\mathbb{T}^d$. -/
def torusLangevinGenerator {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d)) : ℝ :=
  (torusLangevinDrift V D q).ofLp ⬝ᵥ (UnitAddTorus.torusGrad φ q).ofLp +
    Matrix.doubleContract (D q) (UnitAddTorus.torusHessian φ q)

/-- Pointwise evaluation of `torusLangevinGenerator`. -/
theorem torusLangevinGenerator_apply {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d)) :
    torusLangevinGenerator V D φ q =
      (torusLangevinDrift V D q).ofLp ⬝ᵥ (UnitAddTorus.torusGrad φ q).ofLp +
        Matrix.doubleContract (D q) (UnitAddTorus.torusHessian φ q) := by rfl

/-- The Langevin generator annihilates constant test functions. -/
@[simp]
theorem torusLangevinGenerator_const_fun {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (q : UnitAddTorus (Fin d)) :
    torusLangevinGenerator V D (fun _ ↦ c) q = 0 := by
  rw [torusLangevinGenerator_apply, UnitAddTorus.torusGrad_const, UnitAddTorus.torusHessian_const,
    Matrix.doubleContract_zero_right]
  simp

/-- Scaling the diffusion matrix field by a constant scalar scales `torusLangevinGenerator`. -/
theorem torusLangevinGenerator_smul_diff {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (t : ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d)) :
    torusLangevinGenerator V (t • D) φ q = t * torusLangevinGenerator V D φ q := by
  rw [torusLangevinGenerator_apply, torusLangevinGenerator_apply, torusLangevinDrift_smul_diff,
    Pi.smul_apply, Matrix.doubleContract_smul_left]
  simp only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Simplified formula for `torusLangevinGenerator` with a spatially constant diffusion matrix. -/
theorem torusLangevinGenerator_const_matrix {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (φ : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d)) :
    torusLangevinGenerator V (fun _ ↦ M) φ q =
      -((M *ᵥ (UnitAddTorus.torusGrad V q).ofLp) ⬝ᵥ (UnitAddTorus.torusGrad φ q).ofLp) +
        Matrix.doubleContract M (UnitAddTorus.torusHessian φ q) := by
  rw [torusLangevinGenerator_apply, torusLangevinDrift_const_matrix]
  simp

/-- Martingale-problem characterization for overdamped Langevin dynamics on $\mathbb{T}^d$ with
smooth test functions $C^\infty(\mathbb{T}^d)$. -/
def IsTorusLangevinMartingaleSolution {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → UnitAddTorus (Fin d)) (P : Measure Ω) : Prop :=
  IsMartingaleProblemSolution (torusLangevinGenerator V D)
    {φ | UnitAddTorus.IsTorusContDiff (∞ : WithTop ℕ∞) φ} ℱ X P

/-- Equivalence unfolding `IsTorusLangevinMartingaleSolution` to `IsMartingaleProblemSolution`. -/
theorem isTorusLangevinMartingaleSolution_iff {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → UnitAddTorus (Fin d)) (P : Measure Ω) :
    IsTorusLangevinMartingaleSolution V D ℱ X P ↔
      IsMartingaleProblemSolution (torusLangevinGenerator V D)
        {φ | UnitAddTorus.IsTorusContDiff (∞ : WithTop ℕ∞) φ} ℱ X P := by rfl

/-! ## Section 2: Gibbs-Weighted Dirichlet Energy, Rayleigh Quotient, and Spectral Gap -/

/-- Gibbs-weighted Dirichlet energy
$\mathcal{E}_{\mathcal{D}}(u) = \int_{\mathbb{T}^d}
\langle \nabla u(q), \mathcal{D}(q) \nabla u(q) \rangle \, \mu(q) \, dq$
for $u \in H^1(\mathbb{T}^d)$. -/
@[expose] def torusDirichletEnergy {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : UnitAddTorus.PeriodicSobolev d 1 1) : ℝ :=
  ∫ q, ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
    UnitAddTorus.gibbsDensity V q

/-- The Gibbs-weighted Dirichlet energy vanishes for the zero diffusion field. -/
@[simp]
theorem torusDirichletEnergy_zero_diff {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (u : UnitAddTorus.PeriodicSobolev d 1 1) :
    torusDirichletEnergy V 0 u = 0 := by
  dsimp only [torusDirichletEnergy]
  simp

/-- The Gibbs-weighted Dirichlet energy is nonnegative for a.e. positive-semidefinite diffusion
matrices and continuous potential $V$. -/
theorem torusDirichletEnergy_nonneg {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    {D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ᵐ q, (D q).PosSemidef) (u : UnitAddTorus.PeriodicSobolev d 1 1) :
    0 ≤ torusDirichletEnergy V D u := by
  dsimp only [torusDirichletEnergy]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  filter_upwards [hD] with q hq
  have hquad : 0 ≤ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp) := by
    simpa [star_trivial] using
      hq.dotProduct_mulVec_nonneg (UnitAddTorus.periodicGradL2 d 1 u q).ofLp
  exact mul_nonneg hquad (UnitAddTorus.gibbsDensity_pos hV q).le

/-- Scaling the diffusion matrix field by a constant scalar scales `torusDirichletEnergy`. -/
theorem torusDirichletEnergy_smul_diff {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (t : ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : UnitAddTorus.PeriodicSobolev d 1 1) :
    torusDirichletEnergy V (t • D) u = t * torusDirichletEnergy V D u := by
  dsimp only [torusDirichletEnergy]
  rw [← MeasureTheory.integral_const_mul]
  congr 1; ext q
  simp only [Pi.smul_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- Scaling the Sobolev function $u$ scales `torusDirichletEnergy` quadratically. -/
theorem torusDirichletEnergy_smul_fun {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (u : UnitAddTorus.PeriodicSobolev d 1 1) :
    torusDirichletEnergy V D (c • u) = c ^ 2 * torusDirichletEnergy V D u := by
  dsimp only [torusDirichletEnergy]
  rw [← MeasureTheory.integral_const_mul]
  have hgrad : (UnitAddTorus.periodicGradL2 d 1 (c • u) :
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      fun q ↦ c • UnitAddTorus.periodicGradL2 d 1 u q := by
    rw [map_smul, ← UnitAddTorus.periodicBoxMeasure_one d]
    exact MeasureTheory.Lp.coeFn_smul c (UnitAddTorus.periodicGradL2 d 1 u)
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hgrad] with q hq
  rw [hq]
  simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The Gibbs-weighted Dirichlet energy vanishes on the zero Sobolev function. -/
@[simp]
theorem torusDirichletEnergy_zero_fun {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    torusDirichletEnergy V D 0 = 0 := by
  simpa using torusDirichletEnergy_smul_fun V D 0 0

/-- Additivity of `torusDirichletEnergy` in the diffusion matrix field under integrability. -/
theorem torusDirichletEnergy_add_diff {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    {D₁ D₂ : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : UnitAddTorus.PeriodicSobolev d 1 1}
    (h₁ : Integrable (fun q ↦ ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D₁ q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
      UnitAddTorus.gibbsDensity V q) volume)
    (h₂ : Integrable (fun q ↦ ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D₂ q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
      UnitAddTorus.gibbsDensity V q) volume) :
    torusDirichletEnergy V (D₁ + D₂) u =
      torusDirichletEnergy V D₁ u + torusDirichletEnergy V D₂ u := by
  dsimp only [torusDirichletEnergy]
  rw [← MeasureTheory.integral_add h₁ h₂]
  congr 1; ext q
  simp only [Pi.add_apply, Matrix.add_mulVec, dotProduct_add, add_mul]

/-- Monotonicity of `torusDirichletEnergy` with respect to the a.e. Loewner order on diffusion
matrices. -/
theorem torusDirichletEnergy_mono {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    {D₁ D₂ : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ᵐ q, (D₂ q - D₁ q).PosSemidef)
    {u : UnitAddTorus.PeriodicSobolev d 1 1}
    (h₁ : Integrable (fun q ↦ ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D₁ q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
      UnitAddTorus.gibbsDensity V q) volume)
    (h₂ : Integrable (fun q ↦ ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D₂ q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
      UnitAddTorus.gibbsDensity V q) volume) :
    torusDirichletEnergy V D₁ u ≤ torusDirichletEnergy V D₂ u := by
  dsimp only [torusDirichletEnergy]
  refine MeasureTheory.integral_mono_ae h₁ h₂ ?_
  filter_upwards [hD] with q hq
  have hdiff : 0 ≤ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      ((D₂ q - D₁ q) *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp) := by
    simpa [star_trivial] using
      hq.dotProduct_mulVec_nonneg (UnitAddTorus.periodicGradL2 d 1 u q).ofLp
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hdiff
  exact mul_le_mul_of_nonneg_right hdiff (UnitAddTorus.gibbsDensity_pos hV q).le

/-- For a constant scalar diffusion $c I_d$, `torusDirichletEnergy` equals $c$ times the
Gibbs-weighted squared $L^2$-norm of the weak gradient. -/
theorem torusDirichletEnergy_const_scalar {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (c : ℝ)
    (u : UnitAddTorus.PeriodicSobolev d 1 1) :
    torusDirichletEnergy V (fun _ ↦ c • (1 : Matrix (Fin d) (Fin d) ℝ)) u =
      c * ∫ q, ‖UnitAddTorus.periodicGradL2 d 1 u q‖ ^ 2 * UnitAddTorus.gibbsDensity V q := by
  dsimp only [torusDirichletEnergy]
  rw [← MeasureTheory.integral_const_mul]
  congr 1; ext q
  have hnorm : (UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (UnitAddTorus.periodicGradL2 d 1 u q).ofLp = ‖UnitAddTorus.periodicGradL2 d 1 u q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm]
  ring

/-- Gibbs-weighted Rayleigh quotient
$\mathcal{R}_{\mathcal{D}}(u) = \mathcal{E}_{\mathcal{D}}(u) / \|u\|_{L^2(\mu)}^2$. -/
@[expose] def torusRayleighQuotient {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : UnitAddTorus.PeriodicSobolev d 1 1) : ℝ :=
  torusDirichletEnergy V D u / UnitAddTorus.gibbsL2NormSq V u

/-- The Rayleigh quotient vanishes for the zero diffusion field. -/
@[simp]
theorem torusRayleighQuotient_zero_diff {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (u : UnitAddTorus.PeriodicSobolev d 1 1) :
    torusRayleighQuotient V 0 u = 0 := by
  dsimp only [torusRayleighQuotient]
  rw [torusDirichletEnergy_zero_diff, zero_div]

/-- The Rayleigh quotient is nonnegative for a.e. positive-semidefinite diffusion matrices and
continuous potential $V$. -/
theorem torusRayleighQuotient_nonneg {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    {D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ᵐ q, (D q).PosSemidef) (u : UnitAddTorus.PeriodicSobolev d 1 1) :
    0 ≤ torusRayleighQuotient V D u :=
  div_nonneg (torusDirichletEnergy_nonneg hV hD u) (UnitAddTorus.gibbsL2NormSq_nonneg hV u)

/-- Scaling the diffusion matrix field by a constant scalar scales `torusRayleighQuotient`. -/
theorem torusRayleighQuotient_smul_diff {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (t : ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : UnitAddTorus.PeriodicSobolev d 1 1) :
    torusRayleighQuotient V (t • D) u = t * torusRayleighQuotient V D u := by
  dsimp only [torusRayleighQuotient]
  rw [torusDirichletEnergy_smul_diff, mul_div_assoc]

/-- The Rayleigh quotient is invariant under nonzero scalar rescaling of $u$. -/
theorem torusRayleighQuotient_smul_fun {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : c ≠ 0)
    (u : UnitAddTorus.PeriodicSobolev d 1 1) :
    torusRayleighQuotient V D (c • u) = torusRayleighQuotient V D u := by
  dsimp only [torusRayleighQuotient]
  rw [torusDirichletEnergy_smul_fun, UnitAddTorus.gibbsL2NormSq_smul,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Additivity of `torusRayleighQuotient` in the diffusion matrix field under integrability. -/
theorem torusRayleighQuotient_add_diff {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    {D₁ D₂ : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : UnitAddTorus.PeriodicSobolev d 1 1}
    (h₁ : Integrable (fun q ↦ ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D₁ q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
      UnitAddTorus.gibbsDensity V q) volume)
    (h₂ : Integrable (fun q ↦ ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D₂ q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
      UnitAddTorus.gibbsDensity V q) volume) :
    torusRayleighQuotient V (D₁ + D₂) u =
      torusRayleighQuotient V D₁ u + torusRayleighQuotient V D₂ u := by
  dsimp only [torusRayleighQuotient]
  rw [torusDirichletEnergy_add_diff V h₁ h₂, add_div]

/-- Monotonicity of `torusRayleighQuotient` with respect to the a.e. Loewner order on diffusion
matrices. -/
theorem torusRayleighQuotient_mono {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    {D₁ D₂ : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ᵐ q, (D₂ q - D₁ q).PosSemidef)
    {u : UnitAddTorus.PeriodicSobolev d 1 1}
    (h₁ : Integrable (fun q ↦ ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D₁ q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
      UnitAddTorus.gibbsDensity V q) volume)
    (h₂ : Integrable (fun q ↦ ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D₂ q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
      UnitAddTorus.gibbsDensity V q) volume) :
    torusRayleighQuotient V D₁ u ≤ torusRayleighQuotient V D₂ u := by
  dsimp only [torusRayleighQuotient]
  exact div_le_div_of_nonneg_right (torusDirichletEnergy_mono hV hD h₁ h₂)
    (UnitAddTorus.gibbsL2NormSq_nonneg hV u)

/-- Spectral gap $\Lambda(\mathcal{D})$ of the reversible overdamped Langevin generator on
$\mathbb{T}^d$, defined as the infimum of the Rayleigh quotient over nonzero Gibbs-zero-mean
$H^1(\mathbb{T}^d)$ functions. -/
@[expose] def torusLangevinSpectralGap {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf { r : ℝ | ∃ u : UnitAddTorus.PeriodicSobolev d 1 1,
    u ∈ UnitAddTorus.gibbsZeroMeanSubspace V ∧ u ≠ 0 ∧ r = torusRayleighQuotient V D u }

/-- The spectral gap is nonnegative for a.e. positive-semidefinite diffusion matrices and
continuous potential $V$. -/
theorem torusLangevinSpectralGap_nonneg {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    {D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ᵐ q, (D q).PosSemidef) :
    0 ≤ torusLangevinSpectralGap V D := by
  dsimp only [torusLangevinSpectralGap]
  exact Real.sInf_nonneg fun _ ⟨u, _, _, hr⟩ ↦ hr ▸ torusRayleighQuotient_nonneg hV hD u

/-- Variational upper bound: the spectral gap is bounded above by the Rayleigh quotient of any
nonzero Gibbs-zero-mean $H^1(\mathbb{T}^d)$ function. -/
theorem torusLangevinSpectralGap_le_rayleigh {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : Continuous V) {D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ᵐ q, (D q).PosSemidef) {u : UnitAddTorus.PeriodicSobolev d 1 1}
    (hu : u ∈ UnitAddTorus.gibbsZeroMeanSubspace V) (hne : u ≠ 0) :
    torusLangevinSpectralGap V D ≤ torusRayleighQuotient V D u := by
  dsimp only [torusLangevinSpectralGap]
  refine csInf_le ⟨0, fun _ ⟨v, _, _, hr⟩ ↦ hr ▸ torusRayleighQuotient_nonneg hV hD v⟩
    ⟨u, hu, hne, rfl⟩

/-- Variational lower bound: if `gibbsZeroMeanSubspace V` contains a nonzero element and `r` bounds
every Rayleigh quotient from below on nonzero Gibbs-zero-mean functions, then
`r ≤ torusLangevinSpectralGap V D`. -/
theorem le_torusLangevinSpectralGap {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    {D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ} {r : ℝ}
    (hne : ∃ u : UnitAddTorus.PeriodicSobolev d 1 1,
      u ∈ UnitAddTorus.gibbsZeroMeanSubspace V ∧ u ≠ 0)
    (hr : ∀ u : UnitAddTorus.PeriodicSobolev d 1 1,
      u ∈ UnitAddTorus.gibbsZeroMeanSubspace V → u ≠ 0 → r ≤ torusRayleighQuotient V D u) :
    r ≤ torusLangevinSpectralGap V D := by
  obtain ⟨u₀, hu₀, hu₀ne⟩ := hne
  dsimp only [torusLangevinSpectralGap]
  exact le_csInf ⟨torusRayleighQuotient V D u₀, u₀, hu₀, hu₀ne, rfl⟩
    fun _ ⟨u, hu, hune, h⟩ ↦ h ▸ hr u hu hune

/-- Positive homogeneity of the spectral gap: $\Lambda(t \mathcal{D}) = t \Lambda(\mathcal{D})$ for
$t \ge 0$. -/
theorem torusLangevinSpectralGap_smul {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    torusLangevinSpectralGap V (t • D) = t * torusLangevinSpectralGap V D := by
  dsimp only [torusLangevinSpectralGap]
  have hset :
      { r : ℝ | ∃ u : UnitAddTorus.PeriodicSobolev d 1 1,
          u ∈ UnitAddTorus.gibbsZeroMeanSubspace V ∧ u ≠ 0 ∧
            r = torusRayleighQuotient V (t • D) u } =
        t • { r : ℝ | ∃ u : UnitAddTorus.PeriodicSobolev d 1 1,
          u ∈ UnitAddTorus.gibbsZeroMeanSubspace V ∧ u ≠ 0 ∧
            r = torusRayleighQuotient V D u } := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨u, hu, hne, hr⟩ ↦ ⟨torusRayleighQuotient V D u, ⟨u, hu, hne, rfl⟩,
        by rw [hr, torusRayleighQuotient_smul_diff]⟩,
      fun ⟨_, ⟨u, hu, hne, hs⟩, hr⟩ ↦
        ⟨u, hu, hne, by rw [← hr, hs, torusRayleighQuotient_smul_diff]⟩⟩
  rw [hset, Real.sInf_smul_of_nonneg ht]; rfl

/-- The spectral gap vanishes for the zero diffusion field. -/
@[simp]
theorem torusLangevinSpectralGap_zero_diff {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) :
    torusLangevinSpectralGap V (0 : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simpa using torusLangevinSpectralGap_smul V (le_refl 0)
    (0 : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- Loewner monotonicity of the spectral gap under a.e. Loewner comparison and integrability of the
Dirichlet integrands. -/
theorem torusLangevinSpectralGap_mono {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    {D₁ D₂ : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD₁ : ∀ᵐ q, (D₁ q).PosSemidef) (hD : ∀ᵐ q, (D₂ q - D₁ q).PosSemidef)
    (hInt₁ : ∀ u : UnitAddTorus.PeriodicSobolev d 1 1,
      u ∈ UnitAddTorus.gibbsZeroMeanSubspace V →
        Integrable (fun q ↦ ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
          (D₁ q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
          UnitAddTorus.gibbsDensity V q) volume)
    (hInt₂ : ∀ u : UnitAddTorus.PeriodicSobolev d 1 1,
      u ∈ UnitAddTorus.gibbsZeroMeanSubspace V →
        Integrable (fun q ↦ ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
          (D₂ q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
          UnitAddTorus.gibbsDensity V q) volume) :
    torusLangevinSpectralGap V D₁ ≤ torusLangevinSpectralGap V D₂ := by
  by_cases hne : ∃ u : UnitAddTorus.PeriodicSobolev d 1 1,
      u ∈ UnitAddTorus.gibbsZeroMeanSubspace V ∧ u ≠ 0
  · refine le_torusLangevinSpectralGap hne fun u hu hune ↦ ?_
    exact (torusLangevinSpectralGap_le_rayleigh hV hD₁ hu hune).trans
      (torusRayleighQuotient_mono hV hD (hInt₁ u hu) (hInt₂ u hu))
  · have hemp : ∀ D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ,
        { r : ℝ | ∃ u : UnitAddTorus.PeriodicSobolev d 1 1,
          u ∈ UnitAddTorus.gibbsZeroMeanSubspace V ∧ u ≠ 0 ∧
            r = torusRayleighQuotient V D u } = ∅ := fun D ↦ by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨u, hu, hune, _⟩ ↦ hne ⟨u, hu, hune⟩
    dsimp only [torusLangevinSpectralGap]
    rw [hemp D₁, hemp D₂]

/-- Strictly positive constant scalar diffusion $c I_d$ ($c > 0$) has strictly positive spectral
gap on $\mathbb{T}^d$ ($d > 0$) for any continuous potential $V$, via the Gibbs Poincaré
inequality. -/
theorem torusLangevinSpectralGap_pos_const {d : ℕ} (hd : 0 < d)
    {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V) {c : ℝ} (hc : 0 < c) :
    0 < torusLangevinSpectralGap V (fun _ ↦ c • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨C, hCpos, hPoin⟩ := UnitAddTorus.gibbs_poincare_inequality hV
  refine lt_of_lt_of_le (div_pos hc hCpos) ?_
  refine le_torusLangevinSpectralGap
    (UnitAddTorus.exists_nonzero_mem_gibbsZeroMeanSubspace hd hV) fun u hu hune ↦ ?_
  dsimp only [torusRayleighQuotient]
  have hL2pos : 0 < UnitAddTorus.gibbsL2NormSq V u :=
    UnitAddTorus.gibbsL2NormSq_pos_of_ne_zero hV hune
  rw [le_div_iff₀ hL2pos, torusDirichletEnergy_const_scalar, div_mul_eq_mul_div,
    div_le_iff₀ hCpos]
  have hP := hPoin u hu
  nlinarith

/-! ## Section 3: Weighted $L^p_V$ Normalization and Admissible Diffusion Sets -/

/-- Weighted $L^p_V$ integral functional
$\Phi_p(\mathcal{D}) = \int_{\mathbb{T}^d} \|\mathcal{D}(q)\|^p e^{-p V(q)} \, dq$. -/
@[expose] def torusWeightedLpFunctional {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    (V : UnitAddTorus (Fin d) → ℝ) (p : ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ q, (N (D q)) ^ p * Real.exp (-p * V q)

/-- The weighted $L^p_V$ integral functional is always nonnegative. -/
theorem torusWeightedLpFunctional_nonneg {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    (V : UnitAddTorus (Fin d) → ℝ) (p : ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ torusWeightedLpFunctional N V p D := by
  dsimp only [torusWeightedLpFunctional]
  exact MeasureTheory.integral_nonneg fun q ↦
    mul_nonneg (Real.rpow_nonneg (N.nonneg (D q)) p) (Real.exp_pos _).le

/-- For $p > 0$, the weighted $L^p_V$ integral functional vanishes on the zero diffusion field. -/
theorem torusWeightedLpFunctional_zero {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    (V : UnitAddTorus (Fin d) → ℝ) {p : ℝ} (hp : 0 < p) :
    torusWeightedLpFunctional N V p 0 = 0 := by
  dsimp only [torusWeightedLpFunctional]
  simp [N.zero, Real.zero_rpow hp.ne']

/-- Scaling the diffusion matrix field by a constant scalar $t$ scales `torusWeightedLpFunctional`
by $|t|^p$. -/
theorem torusWeightedLpFunctional_smul_diff {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    (V : UnitAddTorus (Fin d) → ℝ) (p t : ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    torusWeightedLpFunctional N V p (t • D) = |t| ^ p * torusWeightedLpFunctional N V p D := by
  dsimp only [torusWeightedLpFunctional]
  rw [← MeasureTheory.integral_const_mul]
  congr 1; ext q
  rw [Pi.smul_apply, N.smul, Real.mul_rpow (abs_nonneg t) (N.nonneg (D q)), mul_assoc]

/-- Loewner monotonicity of `torusWeightedLpFunctional` for $p \ge 0$ under integrability. -/
theorem torusWeightedLpFunctional_mono {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    {V : UnitAddTorus (Fin d) → ℝ} {p : ℝ} (hp : 0 ≤ p)
    {D₁ D₂ : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD₁ : ∀ᵐ q, (D₁ q).PosSemidef) (hD : ∀ᵐ q, (D₂ q - D₁ q).PosSemidef)
    (h₁ : Integrable (fun q ↦ (N (D₁ q)) ^ p * Real.exp (-p * V q)) volume)
    (h₂ : Integrable (fun q ↦ (N (D₂ q)) ^ p * Real.exp (-p * V q)) volume) :
    torusWeightedLpFunctional N V p D₁ ≤ torusWeightedLpFunctional N V p D₂ := by
  dsimp only [torusWeightedLpFunctional]
  refine MeasureTheory.integral_mono_ae h₁ h₂ ?_
  filter_upwards [hD₁, hD] with q hq₁ hq
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (N.nonneg _) (N.mono_loewner hq₁ hq) hp) (Real.exp_pos _).le

/-- Weighted $L^p_V$ norm $\Phi_p(\mathcal{D})^{1/p}$. -/
@[expose] def torusWeightedLpNorm {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    (V : UnitAddTorus (Fin d) → ℝ) (p : ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (torusWeightedLpFunctional N V p D) ^ (1 / p)

/-- The weighted $L^p_V$ norm is always nonnegative. -/
theorem torusWeightedLpNorm_nonneg {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    (V : UnitAddTorus (Fin d) → ℝ) (p : ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ torusWeightedLpNorm N V p D :=
  Real.rpow_nonneg (torusWeightedLpFunctional_nonneg N V p D) (1 / p)

/-- For $p > 0$, raising `torusWeightedLpNorm` to the power $p$ recovers
`torusWeightedLpFunctional`. -/
theorem torusWeightedLpNorm_rpow_eq {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    (V : UnitAddTorus (Fin d) → ℝ) {p : ℝ} (hp : 0 < p)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    (torusWeightedLpNorm N V p D) ^ p = torusWeightedLpFunctional N V p D := by
  dsimp only [torusWeightedLpNorm]
  rw [← Real.rpow_mul (torusWeightedLpFunctional_nonneg N V p D), one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- For $p > 0$, the weighted $L^p_V$ norm vanishes on the zero diffusion field. -/
theorem torusWeightedLpNorm_zero {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    (V : UnitAddTorus (Fin d) → ℝ) {p : ℝ} (hp : 0 < p) :
    torusWeightedLpNorm N V p 0 = 0 := by
  dsimp only [torusWeightedLpNorm]
  rw [torusWeightedLpFunctional_zero N V hp, Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- For $p > 0$, `torusWeightedLpNorm` is absolutely homogeneous in the diffusion matrix field. -/
theorem torusWeightedLpNorm_smul_diff {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    (V : UnitAddTorus (Fin d) → ℝ) {p : ℝ} (hp : 0 < p) (t : ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    torusWeightedLpNorm N V p (t • D) = |t| * torusWeightedLpNorm N V p D := by
  dsimp only [torusWeightedLpNorm]
  rw [torusWeightedLpFunctional_smul_diff,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg t) p) (torusWeightedLpFunctional_nonneg N V p D),
    ← Real.rpow_mul (abs_nonneg t), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Loewner monotonicity of `torusWeightedLpNorm` for $p > 0$ under integrability. -/
theorem torusWeightedLpNorm_mono {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    {V : UnitAddTorus (Fin d) → ℝ} {p : ℝ} (hp : 0 < p)
    {D₁ D₂ : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD₁ : ∀ᵐ q, (D₁ q).PosSemidef) (hD : ∀ᵐ q, (D₂ q - D₁ q).PosSemidef)
    (h₁ : Integrable (fun q ↦ (N (D₁ q)) ^ p * Real.exp (-p * V q)) volume)
    (h₂ : Integrable (fun q ↦ (N (D₂ q)) ^ p * Real.exp (-p * V q)) volume) :
    torusWeightedLpNorm N V p D₁ ≤ torusWeightedLpNorm N V p D₂ := by
  dsimp only [torusWeightedLpNorm]
  exact Real.rpow_le_rpow (torusWeightedLpFunctional_nonneg N V p D₁)
    (torusWeightedLpFunctional_mono N hp.le hD₁ hD h₁ h₂) (div_pos one_pos hp).le

/-- For $p > 0$ and $R \ge 0$, the radius-$R$ ball condition on `torusWeightedLpNorm` is
equivalent to `torusWeightedLpFunctional ≤ R ^ p`. -/
theorem torusWeightedLpNorm_le_iff {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    (V : UnitAddTorus (Fin d) → ℝ) {p : ℝ} (hp : 0 < p) (R : ℝ) (hR : 0 ≤ R)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    torusWeightedLpNorm N V p D ≤ R ↔ torusWeightedLpFunctional N V p D ≤ R ^ p := by
  constructor
  · intro h
    have hpow := Real.rpow_le_rpow (torusWeightedLpNorm_nonneg N V p D) h hp.le
    rwa [torusWeightedLpNorm_rpow_eq N V hp D] at hpow
  · intro h
    dsimp only [torusWeightedLpNorm]
    have hpow := Real.rpow_le_rpow (torusWeightedLpFunctional_nonneg N V p D) h
      (div_pos one_pos hp).le
    rwa [← Real.rpow_mul hR, mul_one_div_cancel hp.ne', Real.rpow_one] at hpow

/-- Weighted $L^\infty_V(\mathbb{T}^d, \mathcal{M}_{a,b})$ space of measurable diffusion matrix
fields with a.e. elliptic weighted values $e^{-V(q)} \mathcal{D}(q) \in \mathcal{M}_{a,b}$. -/
def torusEllipticDiffusionSet {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (a b : ℝ) :
    Set (UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
  { D | AEStronglyMeasurable D volume ∧
    ∀ᵐ q, Real.exp (-V q) • D q ∈ Matrix.EllipticMatrixSet (Fin d) a b }

/-- Membership characterization for `torusEllipticDiffusionSet`. -/
theorem mem_torusEllipticDiffusionSet_iff {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} {a b : ℝ}
    {D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ} :
    D ∈ torusEllipticDiffusionSet V a b ↔
      AEStronglyMeasurable D volume ∧
      ∀ᵐ q, Real.exp (-V q) • D q ∈ Matrix.EllipticMatrixSet (Fin d) a b := by rfl

/-- Admissible diffusion set $\mathfrak{D}_{p, R}^{a,b}$ of weighted $L^\infty_V$ elliptic
diffusion fields satisfying the weighted $L^p_V$ radius-$R$ ball constraint. -/
def torusAdmissibleDiffusionSet {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d))
    (V : UnitAddTorus (Fin d) → ℝ) (p a b R : ℝ) :
    Set (UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
  { D | D ∈ torusEllipticDiffusionSet V a b ∧ torusWeightedLpNorm N V p D ≤ R }

/-- Membership characterization for `torusAdmissibleDiffusionSet`. -/
theorem mem_torusAdmissibleDiffusionSet_iff {d : ℕ} {N : Matrix.LoewnerMonotoneNorm (Fin d)}
    {V : UnitAddTorus (Fin d) → ℝ} {p a b R : ℝ}
    {D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ} :
    D ∈ torusAdmissibleDiffusionSet N V p a b R ↔
      D ∈ torusEllipticDiffusionSet V a b ∧ torusWeightedLpNorm N V p D ≤ R := by rfl

/-- Every diffusion field in `torusEllipticDiffusionSet` is a.e. positive semidefinite. -/
theorem torusEllipticDiffusionSet_ae_posSemidef {d : ℕ}
    {V : UnitAddTorus (Fin d) → ℝ} {a b : ℝ}
    {D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD : D ∈ torusEllipticDiffusionSet V a b) :
    ∀ᵐ q, (D q).PosSemidef := by
  filter_upwards [(mem_torusEllipticDiffusionSet_iff.mp hD).2] with q hq
  have hscaled : (Real.exp (V q) • (Real.exp (-V q) • D q)).PosSemidef :=
    (Matrix.mem_ellipticMatrixSet_iff.mp hq).1.smul (Real.exp_pos (V q)).le
  rwa [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at hscaled

/-- For $b > 0$, every diffusion field in `torusEllipticDiffusionSet V a b` satisfies the a.e.
weighted norm bound $N(\mathcal{D}(q)) e^{-V(q)} \le b^{-1} N(I_d)$. -/
theorem torusEllipticDiffusionSet_ae_norm_mul_exp_neg_le {d : ℕ}
    (N : Matrix.LoewnerMonotoneNorm (Fin d)) {V : UnitAddTorus (Fin d) → ℝ} {a b : ℝ}
    (hb : 0 < b) {D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD : D ∈ torusEllipticDiffusionSet V a b) :
    ∀ᵐ q, N (D q) * Real.exp (-V q) ≤ b⁻¹ * N 1 := by
  filter_upwards [(mem_torusEllipticDiffusionSet_iff.mp hD).2] with q hq
  obtain ⟨hpsd, hbounds⟩ := (Matrix.mem_ellipticMatrixSet_pos_right_iff hb).mp hq
  have hdiff_psd :
      (b⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - Real.exp (-V q) • D q).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · have h1 : (b⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
        (Matrix.PosSemidef.one.smul (inv_nonneg.mpr hb.le)).isHermitian
      exact h1.sub hpsd.isHermitian
    · let ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      have hhi := (hbounds ξ).2
      have hnorm : ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      have hquad : x ⬝ᵥ ((b⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) -
          Real.exp (-V q) • D q) *ᵥ x) =
          b⁻¹ * ‖ξ‖ ^ 2 - ξ.ofLp ⬝ᵥ ((Real.exp (-V q) • D q) *ᵥ ξ.ofLp) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul, show x = ξ.ofLp from rfl, hnorm]
      simpa [star_trivial, hquad, sub_nonneg] using hhi
  have hmono := N.mono_loewner hpsd hdiff_psd
  rw [N.smul, N.smul, abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hb), mul_comm] at hmono
  exact hmono

/-- Every Loewner-monotone norm on real `d × d` matrices is continuous. -/
private theorem continuous_loewnerMonotoneNorm {d : ℕ} (N : Matrix.LoewnerMonotoneNorm (Fin d)) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ N M) := by
  have hsub : ∀ (s : Finset (Fin d)) (f : Fin d → Matrix (Fin d) (Fin d) ℝ),
      N (∑ k ∈ s, f k) ≤ ∑ k ∈ s, N (f k) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [N.zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (N.add_le _ _).trans (by gcongr)
  have hbound : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      N M ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j| * N (Matrix.single i j (1 : ℝ)) := fun M ↦ by
    have hdecomp : M = ∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ) := by
      ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    calc
      N M = N (∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ)) := by rw [← hdecomp]
      _ ≤ ∑ i : Fin d, N (∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ)) := hsub _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, N (M i j • Matrix.single i j (1 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hsub _ _
      _ = ∑ i : Fin d, ∑ j : Fin d, |M i j| * N (Matrix.single i j (1 : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ N.smul _ _
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hcont_rhs : Continuous (fun B : Matrix (Fin d) (Fin d) ℝ ↦
      ∑ i : Fin d, ∑ j : Fin d, |B i j - A i j| * N (Matrix.single i j (1 : ℝ))) := by fun_prop
  have htendsto : Tendsto (fun B : Matrix (Fin d) (Fin d) ℝ ↦
      ∑ i : Fin d, ∑ j : Fin d, |B i j - A i j| * N (Matrix.single i j (1 : ℝ))) (𝓝 A) (𝓝 0) := by
    have h0 : (∑ i : Fin d, ∑ j : Fin d, |A i j - A i j| * N (Matrix.single i j (1 : ℝ))) = 0 := by
      simp
    simpa [h0] using (hcont_rhs.continuousAt (x := A)).tendsto
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun B ↦ ?_) htendsto
  rw [Real.norm_eq_abs]
  exact (N.abs_sub_le B A).trans (hbound (B - A))

/-- For every diffusion field in `torusEllipticDiffusionSet V a b` with $b > 0$ and continuous
potential $V$, the Gibbs-weighted Dirichlet integrand is integrable for all
$u \in H^1(\mathbb{T}^d)$. -/
theorem torusDirichletEnergy_integrable_of_mem_elliptic {d : ℕ}
    {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V) {a b : ℝ} (hb : 0 < b)
    {D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD : D ∈ torusEllipticDiffusionSet V a b) (u : UnitAddTorus.PeriodicSobolev d 1 1) :
    Integrable (fun q ↦ ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
      UnitAddTorus.gibbsDensity V q) volume := by
  have hDmeas : AEStronglyMeasurable D volume := (mem_torusEllipticDiffusionSet_iff.mp hD).1
  have hEll := (mem_torusEllipticDiffusionSet_iff.mp hD).2
  have hgradMem : MemLp (UnitAddTorus.periodicGradL2 d 1 u) 2 volume := by
    rw [← UnitAddTorus.periodicBoxMeasure_one d]
    exact MeasureTheory.Lp.memLp (UnitAddTorus.periodicGradL2 d 1 u)
  have hquadCont : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.2.ofLp ⬝ᵥ (p.1 *ᵥ p.2.ofLp)) := by
    unfold dotProduct Matrix.mulVec; fun_prop
  have hmeas : AEStronglyMeasurable (fun q ↦ ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
      UnitAddTorus.gibbsDensity V q) volume :=
    (hquadCont.comp_aestronglyMeasurable (hDmeas.prodMk hgradMem.aestronglyMeasurable)).mul
      (UnitAddTorus.continuous_gibbsDensity hV).aestronglyMeasurable
  have hZpos := UnitAddTorus.gibbsPartitionFunc_pos hV
  have hdom : Integrable (fun q ↦
      ((UnitAddTorus.gibbsPartitionFunc V)⁻¹ * b⁻¹) *
        ‖UnitAddTorus.periodicGradL2 d 1 u q‖ ^ 2) volume :=
    hgradMem.norm.integrable_sq.const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [hEll] with q hq
  obtain ⟨hpsd, hbounds⟩ := (Matrix.mem_ellipticMatrixSet_pos_right_iff hb).mp hq
  have hquad_nn : 0 ≤ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      ((Real.exp (-V q) • D q) *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp) := by
    simpa [star_trivial] using
      hpsd.dotProduct_mulVec_nonneg (UnitAddTorus.periodicGradL2 d 1 u q).ofLp
  have hhi := (hbounds (UnitAddTorus.periodicGradL2 d 1 u q)).2
  have hrew : ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
      (D q *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) *
      UnitAddTorus.gibbsDensity V q =
      (UnitAddTorus.gibbsPartitionFunc V)⁻¹ *
        ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
          ((Real.exp (-V q) • D q) *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp)) := by
    rw [UnitAddTorus.gibbsDensity_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  rw [hrew, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hZpos.le) hquad_nn)]
  calc
    (UnitAddTorus.gibbsPartitionFunc V)⁻¹ *
        ((UnitAddTorus.periodicGradL2 d 1 u q).ofLp ⬝ᵥ
          ((Real.exp (-V q) • D q) *ᵥ (UnitAddTorus.periodicGradL2 d 1 u q).ofLp))
      ≤ (UnitAddTorus.gibbsPartitionFunc V)⁻¹ *
          (b⁻¹ * ‖UnitAddTorus.periodicGradL2 d 1 u q‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hZpos.le)
    _ = ((UnitAddTorus.gibbsPartitionFunc V)⁻¹ * b⁻¹) *
          ‖UnitAddTorus.periodicGradL2 d 1 u q‖ ^ 2 := by ring

/-- For every diffusion field in `torusEllipticDiffusionSet V a b` with $b > 0$, continuous
potential $V$, and exponent $p \ge 0$, the weighted $L^p_V$ integrand is integrable. -/
theorem torusWeightedLpFunctional_integrable_of_mem_elliptic {d : ℕ}
    (N : Matrix.LoewnerMonotoneNorm (Fin d)) {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    {p a b : ℝ} (hp : 0 ≤ p) (hb : 0 < b)
    {D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD : D ∈ torusEllipticDiffusionSet V a b) :
    Integrable (fun q ↦ (N (D q)) ^ p * Real.exp (-p * V q)) volume := by
  have hDmeas : AEStronglyMeasurable D volume := (mem_torusEllipticDiffusionSet_iff.mp hD).1
  have hC := torusEllipticDiffusionSet_ae_norm_mul_exp_neg_le N hb hD
  have hNmeas : AEStronglyMeasurable (fun q ↦ N (D q)) volume :=
    (continuous_loewnerMonotoneNorm N).comp_aestronglyMeasurable hDmeas
  have hmeas : AEStronglyMeasurable (fun q ↦ (N (D q)) ^ p * Real.exp (-p * V q)) volume :=
    ((Real.continuous_rpow_const hp).comp_aestronglyMeasurable hNmeas).mul
      (Real.continuous_exp.comp (continuous_const.mul hV)).aestronglyMeasurable
  refine (integrable_const ((b⁻¹ * N 1) ^ p)).mono' hmeas ?_
  filter_upwards [hC] with q hCq
  have hnonneg : 0 ≤ (N (D q)) ^ p * Real.exp (-p * V q) :=
    mul_nonneg (Real.rpow_nonneg (N.nonneg _) p) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hrew : (N (D q)) ^ p * Real.exp (-p * V q) = (N (D q) * Real.exp (-V q)) ^ p := by
    rw [Real.mul_rpow (N.nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
  rw [hrew]
  exact Real.rpow_le_rpow (mul_nonneg (N.nonneg _) (Real.exp_pos _).le) hCq hp

end PaperLib.ProbabilityTheory
