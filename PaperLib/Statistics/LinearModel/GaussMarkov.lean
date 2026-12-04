/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Positivity

/-!
# Stochastic Gauss–Markov Linear Models, Aitken Generalized Least Squares, and BLUE Optimality

Stochastic Gauss–Markov linear model theory for a real design matrix `X : Matrix ι κ ℝ`, unknown
parameter vector `β : κ → ℝ`, and random disturbance vector `u : Ω₀ → ι → ℝ` on a probability space
`(Ω₀, P)` with mean zero, finite second moments, and second-moment matrix
`errMomentMatrix P u = σSq • Ω`.

This module bridges coordinatewise second moments and covariances to `TauCeti.covMatrix` on
pushforward Euclidean laws, establishes almost-sure orthogonal vanishing along `ker Ω` and Rao's
almost-sure column-space support `X *ᵥ β + u ω ∈ range X.mulVecLin ⊔ range Ω.mulVecLin` under
possibly singular positive-semidefinite dispersion, develops Aitken's generalized least-squares
estimator `glsEstimate X Ω y` together with orthogonal spectral whitening to
`ProbabilityTheory.multipleOlsEstimate` and Best Linear/Affine Unbiased Estimator (BLUE/BAUE)
optimality in the Loewner partial order, and provides a universal finite Rademacher realization of
`IsGaussMarkovError`.

All proofs use only standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.errMomentMatrix`: second-moment matrix
  `(s, t) ↦ ∫ ω, u ω s * u ω t ∂P` of a random vector.
* `PaperLib.ProbabilityTheory.IsGaussMarkovError`: stochastic Gauss–Markov disturbance
  specification requiring coordinatewise `L²(P)` integrability, zero mean, and
  `errMomentMatrix P u = σSq • Ω`.
* `PaperLib.ProbabilityTheory.estimatorMean`, `PaperLib.ProbabilityTheory.estimatorCov`:
  coordinatewise expectation vector and covariance matrix of a random vector estimator.
* `PaperLib.ProbabilityTheory.glsMatrix`, `PaperLib.ProbabilityTheory.glsEstimate`: GLS precision
  Gram matrix `Xᵀ * Ω⁻¹ * X` and Aitken's generalized least-squares estimator
  `(Xᵀ * Ω⁻¹ * X)⁻¹ *ᵥ ((Xᵀ * Ω⁻¹) *ᵥ y)`.

## Main results

* `PaperLib.ProbabilityTheory.estimatorCov_eq_covMatrix_map`,
  `PaperLib.ProbabilityTheory.IsGaussMarkovError.covMatrix_map_eq`,
  `PaperLib.ProbabilityTheory.IsGaussMarkovError.posSemidef_smul`,
  `PaperLib.ProbabilityTheory.IsGaussMarkovError.posSemidef_of_pos`: exact bridge to
  `TauCeti.covMatrix` and positive semidefiniteness of the dispersion matrix.
* `PaperLib.ProbabilityTheory.estimatorMean_affine`,
  `PaperLib.ProbabilityTheory.estimatorCov_affine`,
  `PaperLib.ProbabilityTheory.isUnbiased_affine_subspace_iff`,
  `PaperLib.ProbabilityTheory.isUnbiased_linear_iff`,
  `PaperLib.ProbabilityTheory.isUnbiased_affine_univ_iff`: affine estimator mean and covariance
  formulas and algebraic characterizations of linear and affine unbiasedness.
* `PaperLib.ProbabilityTheory.integral_dotProduct_sq_of_isGaussMarkovError`,
  `PaperLib.ProbabilityTheory.ae_vec_dotProduct_eq_zero_of_mulVec_eq_zero`,
  `PaperLib.ProbabilityTheory.ae_transpose_mulVec_eq_zero_of_mul_eq_zero`,
  `PaperLib.ProbabilityTheory.ae_transpose_mulVec_response_eq`,
  `PaperLib.ProbabilityTheory.ae_mem_span_col_of_isGaussMarkovError`,
  `PaperLib.ProbabilityTheory.ae_response_mem_sup_range_of_isGaussMarkovError`,
  `PaperLib.ProbabilityTheory.range_mulVecLin_eq_top_of_isUnit`: almost-sure orthogonal vanishing
  along `ker Ω`, deterministic implicit linear relations, and Rao's almost-sure column-space
  support.
* `PaperLib.ProbabilityTheory.posDef_glsMatrix`, `PaperLib.ProbabilityTheory.isUnit_glsMatrix`,
  `PaperLib.ProbabilityTheory.glsEstimate_eq_multipleOlsEstimate_whitened`: positive definiteness
  under full column rank and spectral whitening equivalence with `multipleOlsEstimate`.
* `PaperLib.ProbabilityTheory.estimatorMean_glsEstimate`,
  `PaperLib.ProbabilityTheory.estimatorCov_glsEstimate`,
  `PaperLib.ProbabilityTheory.estimatorCov_affine_eq_glsEstimate_add`,
  `PaperLib.ProbabilityTheory.aitken_gauss_markov_blue_posSemidef`,
  `PaperLib.ProbabilityTheory.aitken_gauss_markov_blue`,
  `PaperLib.ProbabilityTheory.aitken_gauss_markov_blue_eq_iff`: unbiasedness, covariance
  `σSq • C⁻¹`, Loewner-order BLUE/BAUE optimality among all affine unbiased estimators, and strict
  gain uniqueness when `0 < σSq`.
* `PaperLib.ProbabilityTheory.exists_isGaussMarkovError`: universal finite probability-space
  realization via Rademacher hypercube coordinates for arbitrary `0 ≤ σSq` and `Ω.PosSemidef`.

This module also includes an unnamed concrete `Fin 3 × Fin 2` example illustrating strict
heteroskedastic Loewner-order and coordinate-variance dominance of Aitken GLS over OLS.

## References

* A. C. Aitken, *IV.—On Least Squares and Linear Combination of Observations*, Proceedings of the
  Royal Society of Edinburgh, 1936, `doi:10.1017/s0370164600014346`.
* C. R. Rao, *Linear Statistical Inference and its Applications*, Wiley, 1973,
  `doi:10.1002/9780470316436`.
* W. Kruskal, *When are Gauss-Markov and Least Squares Estimators Identical? A Coordinate-Free
  Approach*, The Annals of Mathematical Statistics, 1968, `doi:10.1214/aoms/1177698505`.
* D. A. Harville, *Extension of the Gauss-Markov Theorem to Include the Estimation of Random
  Effects*, The Annals of Statistics, 1976, `doi:10.1214/aos/1176343414`.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Stochastic Gauss–Markov Error Vector and Estimator Moment API -/

section ErrorAndEstimatorDefs

variable {Ω₀ ι κ : Type*} [MeasurableSpace Ω₀]

/-- Second-moment matrix $M_u(s, t) = \int_{\Omega_0} u(\omega)_s u(\omega)_t \, dP(\omega)$
of a random vector `u : Ω₀ → ι → ℝ` with respect to a measure `P`. -/
@[expose] noncomputable def errMomentMatrix (P : Measure Ω₀) (u : Ω₀ → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun s t ↦ ∫ ω, u ω s * u ω t ∂P

lemma errMomentMatrix_def (P : Measure Ω₀) (u : Ω₀ → ι → ℝ) :
    errMomentMatrix P u = Matrix.of fun s t ↦ ∫ ω, u ω s * u ω t ∂P := rfl

@[simp, grind =]
lemma errMomentMatrix_apply (P : Measure Ω₀) (u : Ω₀ → ι → ℝ) (s t : ι) :
    errMomentMatrix P u s t = ∫ ω, u ω s * u ω t ∂P := rfl

/-- The error second-moment matrix `errMomentMatrix P u` is symmetric. -/
theorem isSymm_errMomentMatrix (P : Measure Ω₀) (u : Ω₀ → ι → ℝ) :
    (errMomentMatrix P u).IsSymm := by
  ext s t
  simp only [Matrix.transpose_apply, errMomentMatrix_apply]
  congr with ω
  ring

@[simp, grind =]
lemma errMomentMatrix_transpose (P : Measure Ω₀) (u : Ω₀ → ι → ℝ) :
    (errMomentMatrix P u)ᵀ = errMomentMatrix P u :=
  isSymm_errMomentMatrix P u

/-- Stochastic Gauss–Markov error specification: every coordinate `u · i` belongs to `L²(P)` with
expectation zero, and the second-moment matrix `errMomentMatrix P u` equals `σSq • Ω`. -/
structure IsGaussMarkovError (P : Measure Ω₀) (u : Ω₀ → ι → ℝ)
    (σSq : ℝ) (Ω : Matrix ι ι ℝ) : Prop where
  /-- Coordinatewise square-integrability `u · i ∈ L²(P)`. -/
  memLp : ∀ i : ι, MemLp (fun ω ↦ u ω i) 2 P
  /-- Coordinatewise zero expectation `∫ ω, u ω i ∂P = 0`. -/
  mean_zero : ∀ i : ι, ∫ ω, u ω i ∂P = 0
  /-- Second-moment dispersion identity `errMomentMatrix P u = σSq • Ω`. -/
  moment_eq : errMomentMatrix P u = σSq • Ω

lemma isGaussMarkovError_def (P : Measure Ω₀) (u : Ω₀ → ι → ℝ)
    (σSq : ℝ) (Ω : Matrix ι ι ℝ) :
    IsGaussMarkovError P u σSq Ω ↔
      (∀ i : ι, MemLp (fun ω ↦ u ω i) 2 P) ∧
      (∀ i : ι, ∫ ω, u ω i ∂P = 0) ∧
      errMomentMatrix P u = σSq • Ω :=
  ⟨fun h ↦ ⟨h.memLp, h.mean_zero, h.moment_eq⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

@[grind =]
lemma isGaussMarkovError_iff {P : Measure Ω₀} {u : Ω₀ → ι → ℝ}
    {σSq : ℝ} {Ω : Matrix ι ι ℝ} :
    IsGaussMarkovError P u σSq Ω ↔
      (∀ i : ι, MemLp (fun ω ↦ u ω i) 2 P) ∧
      (∀ i : ι, ∫ ω, u ω i ∂P = 0) ∧
      errMomentMatrix P u = σSq • Ω :=
  isGaussMarkovError_def P u σSq Ω

/-- Coordinatewise expectation vector
$\mathbb{E}[\hat{\theta}]_k = \int_{\Omega_0} \hat{\theta}_k(\omega)\,dP(\omega)$
of a random vector estimator `est : Ω₀ → κ → ℝ`. -/
@[expose] noncomputable def estimatorMean (P : Measure Ω₀) (est : Ω₀ → κ → ℝ) : κ → ℝ :=
  fun k ↦ ∫ ω, est ω k ∂P

lemma estimatorMean_def (P : Measure Ω₀) (est : Ω₀ → κ → ℝ) :
    estimatorMean P est = fun k ↦ ∫ ω, est ω k ∂P := rfl

@[simp, grind =]
lemma estimatorMean_apply (P : Measure Ω₀) (est : Ω₀ → κ → ℝ) (k : κ) :
    estimatorMean P est k = ∫ ω, est ω k ∂P := rfl

/-- Coordinatewise covariance matrix
$\mathrm{Cov}(\hat{\theta})_{j k} = \mathrm{cov}[\hat{\theta}_j, \hat{\theta}_k; P]$
of a random vector estimator `est : Ω₀ → κ → ℝ`. -/
@[expose] noncomputable def estimatorCov (P : Measure Ω₀) (est : Ω₀ → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun j k ↦ cov[fun ω ↦ est ω j, fun ω ↦ est ω k; P]

lemma estimatorCov_def (P : Measure Ω₀) (est : Ω₀ → κ → ℝ) :
    estimatorCov P est = Matrix.of fun j k ↦ cov[fun ω ↦ est ω j, fun ω ↦ est ω k; P] := rfl

@[simp, grind =]
lemma estimatorCov_apply (P : Measure Ω₀) (est : Ω₀ → κ → ℝ) (j k : κ) :
    estimatorCov P est j k = cov[fun ω ↦ est ω j, fun ω ↦ est ω k; P] := rfl

/-- The estimator covariance matrix `estimatorCov P est` is symmetric. -/
theorem isSymm_estimatorCov (P : Measure Ω₀) (est : Ω₀ → κ → ℝ) :
    (estimatorCov P est).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, estimatorCov_apply]
  exact covariance_comm _ _

@[simp, grind =]
lemma estimatorCov_transpose (P : Measure Ω₀) (est : Ω₀ → κ → ℝ) :
    (estimatorCov P est)ᵀ = estimatorCov P est :=
  isSymm_estimatorCov P est

/-- A Gauss–Markov error vector has zero expectation vector `estimatorMean P u = 0`. -/
theorem IsGaussMarkovError.estimatorMean_eq_zero {P : Measure Ω₀} {u : Ω₀ → ι → ℝ}
    {σSq : ℝ} {Ω : Matrix ι ι ℝ} (hGM : IsGaussMarkovError P u σSq Ω) :
    estimatorMean P u = 0 := by
  ext i
  exact hGM.mean_zero i

/-- Under a probability measure `P`, the coordinatewise covariance matrix of a Gauss–Markov error
vector equals `σSq • Ω`. -/
theorem IsGaussMarkovError.estimatorCov_eq {P : Measure Ω₀} [IsProbabilityMeasure P]
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ} (hGM : IsGaussMarkovError P u σSq Ω) :
    estimatorCov P u = σSq • Ω := by
  ext s t
  rw [estimatorCov_apply, covariance_eq_sub (hGM.memLp s) (hGM.memLp t),
    hGM.mean_zero s, hGM.mean_zero t, mul_zero, sub_zero]
  change errMomentMatrix P u s t = (σSq • Ω) s t
  rw [hGM.moment_eq]

end ErrorAndEstimatorDefs

/-! ### Pushforward Covariance Bridge, Affine Moments, and Unbiasedness -/

section CovarianceBridgeAndAffineMoments

variable {Ω₀ ι κ ν : Type*} [MeasurableSpace Ω₀]

/-- Bridge to `TauCeti.covMatrix`: for any random vector `est : Ω₀ → κ → ℝ` over a finite index
type `κ` with square-integrable coordinates, `estimatorCov P est` equals the Euclidean covariance
matrix `TauCeti.covMatrix` of the pushforward law `P.map (fun ω ↦ WithLp.toLp 2 (est ω))`. -/
theorem estimatorCov_eq_covMatrix_map [Finite κ] {P : Measure Ω₀} {est : Ω₀ → κ → ℝ}
    (hest : ∀ k : κ, MemLp (fun ω ↦ est ω k) 2 P) :
    estimatorCov P est = TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (est ω))) := by
  cases nonempty_fintype κ
  have hZ : AEMeasurable (fun ω ↦ WithLp.toLp 2 (est ω)) P :=
    (MemLp.of_eval_piLp hest).aestronglyMeasurable.aemeasurable
  ext j k
  rw [estimatorCov_apply, TauCeti.covMatrix_apply]
  exact (covariance_map_fun
    ((EuclideanSpace.proj j).continuous.measurable.aestronglyMeasurable)
    ((EuclideanSpace.proj k).continuous.measurable.aestronglyMeasurable) hZ).symm

/-- Exact bridge from `IsGaussMarkovError` to `TauCeti.covMatrix`: under a probability measure `P`
on a finite observation index type `ι`, the pushforward Euclidean covariance matrix of `u` equals
`σSq • Ω`. -/
theorem IsGaussMarkovError.covMatrix_map_eq [Finite ι] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) :
    TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (u ω))) = σSq • Ω := by
  rw [← estimatorCov_eq_covMatrix_map hGM.memLp, hGM.estimatorCov_eq]

/-- Under a probability measure `P` and `IsGaussMarkovError P u σSq Ω`, the dispersion matrix
`σSq • Ω` is positive semidefinite. -/
theorem IsGaussMarkovError.posSemidef_smul [Finite ι] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) :
    (σSq • Ω).PosSemidef := by
  cases nonempty_fintype ι
  have huLp : MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) 2 P := MemLp.of_eval_piLp hGM.memLp
  have hmap : MemLp id 2 (P.map (fun ω ↦ WithLp.toLp 2 (u ω))) :=
    (memLp_map_measure_iff aestronglyMeasurable_id huLp.aestronglyMeasurable.aemeasurable).mpr huLp
  rw [← hGM.covMatrix_map_eq]
  exact TauCeti.posSemidef_covMatrix _ hmap

/-- Under a probability measure `P`, `IsGaussMarkovError P u σSq Ω`, and `0 < σSq`, the structure
matrix `Ω` is positive semidefinite. -/
theorem IsGaussMarkovError.posSemidef_of_pos [Finite ι] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (hσ : 0 < σSq) :
    Ω.PosSemidef := by
  have hsmul : σSq⁻¹ • (σSq • Ω) = Ω := inv_smul_smul₀ hσ.ne' Ω
  rw [← hsmul]
  exact hGM.posSemidef_smul.smul (inv_nonneg.mpr hσ.le)

section AffineMoments

variable [Fintype ι] [Fintype κ] {P : Measure Ω₀} [IsProbabilityMeasure P]

/-- Every coordinate of an affine estimator `ω ↦ L *ᵥ (X *ᵥ β + u ω) + l` belongs to `L²(P)`
whenever `u` satisfies `IsGaussMarkovError P u σSq Ω`. -/
theorem memLp_affine_of_isGaussMarkovError {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (X : Matrix ι κ ℝ) (β : κ → ℝ)
    (L : Matrix ν ι ℝ) (l : ν → ℝ) (j : ν) :
    MemLp (fun ω ↦ (L *ᵥ (X *ᵥ β + u ω) + l) j) 2 P := by
  have hdecomp : (fun ω ↦ (L *ᵥ (X *ᵥ β + u ω) + l) j) =
      fun ω ↦ ((L *ᵥ (X *ᵥ β)) j + l j) + ∑ s : ι, L j s * u ω s := by
    ext ω
    simp only [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec, dotProduct]
    ring
  rw [hdecomp]
  exact (memLp_const _).add
    (memLp_finsetSum Finset.univ fun s _ ↦ (hGM.memLp s).const_mul (L j s))

/-- Expectation of an affine estimator: under `IsGaussMarkovError P u σSq Ω`,
`estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω) + l) = L *ᵥ (X *ᵥ β) + l`. -/
theorem estimatorMean_affine {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (X : Matrix ι κ ℝ) (β : κ → ℝ)
    (L : Matrix ν ι ℝ) (l : ν → ℝ) :
    estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω) + l) = L *ᵥ (X *ᵥ β) + l := by
  ext j
  rw [estimatorMean_apply]
  have hdecomp : (fun ω ↦ (L *ᵥ (X *ᵥ β + u ω) + l) j) =
      fun ω ↦ ((L *ᵥ (X *ᵥ β)) j + l j) + ∑ s : ι, L j s * u ω s := by
    ext ω
    simp only [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec, dotProduct]
    ring
  have hterm_int (s : ι) : Integrable (fun ω ↦ L j s * u ω s) P :=
    ((hGM.memLp s).const_mul (L j s)).integrable one_le_two
  rw [hdecomp, integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun s _ ↦
    hterm_int s), integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ fun s _ ↦ hterm_int s]
  have hzero : (∑ s : ι, ∫ ω, L j s * u ω s ∂P) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [integral_const_mul, hGM.mean_zero s, mul_zero]
  rw [hzero, add_zero, Pi.add_apply]

/-- Expectation of a linear estimator: under `IsGaussMarkovError P u σSq Ω`,
`estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω)) = L *ᵥ (X *ᵥ β)`. -/
theorem estimatorMean_linear {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (X : Matrix ι κ ℝ) (β : κ → ℝ) (L : Matrix ν ι ℝ) :
    estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω)) = L *ᵥ (X *ᵥ β) := by
  simpa using estimatorMean_affine hGM X β L 0

/-- Covariance matrix of an affine estimator: under `IsGaussMarkovError P u σSq Ω`,
`estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω) + l) = σSq • (L * Ω * Lᵀ)` independently of `β`
and `l`. -/
theorem estimatorCov_affine {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (X : Matrix ι κ ℝ) (β : κ → ℝ)
    (L : Matrix ν ι ℝ) (l : ν → ℝ) :
    estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω) + l) = σSq • (L * Ω * Lᵀ) := by
  ext j k
  rw [estimatorCov_apply]
  have hdecomp (m : ν) : (fun ω ↦ (L *ᵥ (X *ᵥ β + u ω) + l) m) =
      fun ω ↦ ((L *ᵥ (X *ᵥ β)) m + l m) + ∑ s : ι, L m s * u ω s := by
    ext ω
    simp only [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec, dotProduct]
    ring
  have hsumLp (m : ν) : MemLp (fun ω ↦ ∑ s : ι, L m s * u ω s) 2 P :=
    memLp_finsetSum Finset.univ fun s _ ↦ (hGM.memLp s).const_mul (L m s)
  rw [hdecomp j, hdecomp k,
    covariance_const_add_left ((hsumLp j).integrable one_le_two),
    covariance_const_add_right ((hsumLp k).integrable one_le_two),
    covariance_fun_sum_fun_sum (fun s ↦ (hGM.memLp s).const_mul (L j s))
      (fun t ↦ (hGM.memLp t).const_mul (L k t))]
  have hcov := hGM.estimatorCov_eq
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hst : cov[fun ω ↦ u ω s, fun ω ↦ u ω t; P] = σSq * Ω s t := by
    simpa [estimatorCov_apply] using congrFun (congrFun hcov s) t
  rw [covariance_const_mul_left, covariance_const_mul_right, hst]
  ring

/-- Covariance matrix of a linear estimator: under `IsGaussMarkovError P u σSq Ω`,
`estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω)) = σSq • (L * Ω * Lᵀ)`. -/
theorem estimatorCov_linear {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (X : Matrix ι κ ℝ) (β : κ → ℝ) (L : Matrix ν ι ℝ) :
    estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω)) = σSq • (L * Ω * Lᵀ) := by
  simpa using estimatorCov_affine hGM X β L 0

/-- Characterization of affine unbiasedness on an arbitrary parameter subset `B : Set (κ → ℝ)`. -/
theorem isUnbiased_affine_set_iff {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (X : Matrix ι κ ℝ)
    (L : Matrix κ ι ℝ) (l : κ → ℝ) (B : Set (κ → ℝ)) :
    (∀ β ∈ B, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω) + l) = β) ↔
      ∀ β ∈ B, L *ᵥ (X *ᵥ β) + l = β := by
  simp_rw [estimatorMean_affine hGM X _ L l]

/-- Characterization of affine unbiasedness on an affine subspace `{β* + N *ᵥ c | c : ν → ℝ}`:
`L *ᵥ (X *ᵥ β + u ω) + l` is unbiased across all `β = βStar + N *ᵥ c` if and only if
`L * X * N = N` and `l = βStar - L *ᵥ (X *ᵥ βStar)`. -/
theorem isUnbiased_affine_subspace_iff [Fintype ν] {u : Ω₀ → ι → ℝ}
    {σSq : ℝ} {Ω : Matrix ι ι ℝ} (hGM : IsGaussMarkovError P u σSq Ω)
    (X : Matrix ι κ ℝ) (N : Matrix κ ν ℝ) (βStar : κ → ℝ)
    (L : Matrix κ ι ℝ) (l : κ → ℝ) :
    (∀ c : ν → ℝ,
        estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ (βStar + N *ᵥ c) + u ω) + l) =
          βStar + N *ᵥ c) ↔
      L * X * N = N ∧ l = βStar - L *ᵥ (X *ᵥ βStar) := by
  classical
  simp_rw [estimatorMean_affine hGM X _ L l]
  refine ⟨fun h ↦ ?_, fun ⟨hLXN, hl⟩ c ↦ ?_⟩
  · have h0 : L *ᵥ (X *ᵥ βStar) + l = βStar := by simpa using h 0
    have hl : l = βStar - L *ᵥ (X *ᵥ βStar) := eq_sub_of_add_eq' h0
    have hmul : ∀ c : ν → ℝ, (L * X * N) *ᵥ c = N *ᵥ c := fun c ↦ by
      have hc := h c
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hl] at hc
      have hlin : L *ᵥ (X *ᵥ (N *ᵥ c)) = N *ᵥ c := by
        ext j
        have hj := congrFun hc j
        simp only [Pi.add_apply, Pi.sub_apply] at hj
        linarith
      simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hlin
    refine ⟨?_, hl⟩
    ext j r
    simpa [Matrix.mulVec_single, mul_one] using congrFun (hmul (Pi.single r 1)) j
  · have hmul : L *ᵥ (X *ᵥ (N *ᵥ c)) = N *ᵥ c := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLXN]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hmul, hl]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

/-- Full-space affine unbiasedness characterization:
`(∀ β, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω) + l) = β) ↔ L * X = 1 ∧ l = 0`. -/
theorem isUnbiased_affine_univ_iff [DecidableEq κ] {u : Ω₀ → ι → ℝ}
    {σSq : ℝ} {Ω : Matrix ι ι ℝ} (hGM : IsGaussMarkovError P u σSq Ω)
    (X : Matrix ι κ ℝ) (L : Matrix κ ι ℝ) (l : κ → ℝ) :
    (∀ β : κ → ℝ, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω) + l) = β) ↔
      L * X = 1 ∧ l = 0 := by
  simpa using isUnbiased_affine_subspace_iff hGM X (1 : Matrix κ κ ℝ) 0 L l

/-- Full-space linear unbiasedness characterization:
`(∀ β, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω)) = β) ↔ L * X = 1`. -/
theorem isUnbiased_linear_iff [DecidableEq κ] {u : Ω₀ → ι → ℝ}
    {σSq : ℝ} {Ω : Matrix ι ι ℝ} (hGM : IsGaussMarkovError P u σSq Ω)
    (X : Matrix ι κ ℝ) (L : Matrix κ ι ℝ) :
    (∀ β : κ → ℝ, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω)) = β) ↔ L * X = 1 := by
  simpa using isUnbiased_affine_univ_iff hGM X L 0

end AffineMoments

end CovarianceBridgeAndAffineMoments

/-! ### Almost-Sure Vanishing Along `ker Ω` and Rao's Column-Space Support -/

section AlmostSureSupport

variable {Ω₀ ι κ α : Type*} [MeasurableSpace Ω₀] [Fintype ι]

/-- Second moment of a linear functional `a ⬝ᵥ u ω`: under `IsGaussMarkovError P u σSq Ω`,
`∫ ω, (a ⬝ᵥ u ω) ^ 2 ∂P = σSq * (a ⬝ᵥ (Ω *ᵥ a))`. -/
theorem integral_dotProduct_sq_of_isGaussMarkovError {P : Measure Ω₀}
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (a : ι → ℝ) :
    ∫ ω, (a ⬝ᵥ u ω) ^ 2 ∂P = σSq * (a ⬝ᵥ (Ω *ᵥ a)) := by
  have hexp (ω : Ω₀) :
      (a ⬝ᵥ u ω) ^ 2 = ∑ s : ι, ∑ t : ι, (a s * a t) * (u ω s * u ω t) := by
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hint (s t : ι) : Integrable (fun ω ↦ (a s * a t) * (u ω s * u ω t)) P :=
    ((hGM.memLp s).integrable_mul (hGM.memLp t)).const_mul (a s * a t)
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun s _ ↦
    integrable_finsetSum Finset.univ fun t _ ↦ hint s t]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun t _ ↦ hint s t]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hst : ∫ ω, u ω s * u ω t ∂P = σSq * Ω s t := by
    change errMomentMatrix P u s t = σSq * Ω s t
    rw [hGM.moment_eq, Matrix.smul_apply, smul_eq_mul]
  rw [integral_const_mul, hst]
  ring

/-- Almost-sure vanishing along any vector in `ker Ω`: if `Ω *ᵥ a = 0`, then
`∀ᵐ ω ∂P, a ⬝ᵥ u ω = 0`. -/
theorem ae_vec_dotProduct_eq_zero_of_mulVec_eq_zero {P : Measure Ω₀}
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) {a : ι → ℝ} (ha : Ω *ᵥ a = 0) :
    ∀ᵐ ω ∂P, a ⬝ᵥ u ω = 0 := by
  have hint_lin : MemLp (fun ω ↦ a ⬝ᵥ u ω) 2 P := by
    simpa [dotProduct] using
      memLp_finsetSum Finset.univ fun s _ ↦ (hGM.memLp s).const_mul (a s)
  have hint_sq : Integrable (fun ω ↦ (a ⬝ᵥ u ω) ^ 2) P := hint_lin.integrable_sq
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ (a ⬝ᵥ u ω) ^ 2 :=
    Filter.Eventually.of_forall fun ω ↦ sq_nonneg _
  have hint_zero : ∫ ω, (a ⬝ᵥ u ω) ^ 2 ∂P = 0 := by
    rw [integral_dotProduct_sq_of_isGaussMarkovError hGM a, ha, dotProduct_zero, mul_zero]
  have hae_sq : (fun ω ↦ (a ⬝ᵥ u ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_sq).mp hint_zero
  filter_upwards [hae_sq] with ω hω
  exact sq_eq_zero_iff.mp hω

/-- Almost-sure orthogonal vanishing for any matrix `A : Matrix ι α ℝ` over a countable (in
particular finite) index type `α` satisfying `Ω * A = 0`: `∀ᵐ ω ∂P, Aᵀ *ᵥ u ω = 0`. -/
theorem ae_transpose_mulVec_eq_zero_of_mul_eq_zero [Countable α] {P : Measure Ω₀}
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) {A : Matrix ι α ℝ} (hA : Ω * A = 0) :
    ∀ᵐ ω ∂P, Aᵀ *ᵥ u ω = 0 := by
  have hcol (r : α) : ∀ᵐ ω ∂P, (fun i ↦ A i r) ⬝ᵥ u ω = 0 := by
    refine ae_vec_dotProduct_eq_zero_of_mulVec_eq_zero hGM ?_
    ext i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hA i) r
  rw [← ae_all_iff] at hcol
  filter_upwards [hcol] with ω hω
  ext r
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hω r

/-- Deterministic implicit linear restrictions under singular dispersion: when `Ω * A = 0`,
`Aᵀ *ᵥ (X *ᵥ β + u ω) = Aᵀ *ᵥ (X *ᵥ β)` for `P`-almost every `ω`. -/
theorem ae_transpose_mulVec_response_eq [Countable α] [Fintype κ] {P : Measure Ω₀}
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (X : Matrix ι κ ℝ) (β : κ → ℝ)
    {A : Matrix ι α ℝ} (hA : Ω * A = 0) :
    ∀ᵐ ω ∂P, Aᵀ *ᵥ (X *ᵥ β + u ω) = Aᵀ *ᵥ (X *ᵥ β) := by
  filter_upwards [ae_transpose_mulVec_eq_zero_of_mul_eq_zero hGM hA] with ω hω
  rw [Matrix.mulVec_add, hω, add_zero]

/-- Almost-sure support of a Gauss–Markov error vector in the column space of a symmetric (for
instance positive-semidefinite) structure matrix `Ω`: `∀ᵐ ω ∂P, u ω ∈ range Ω.mulVecLin`. -/
theorem ae_mem_span_col_of_isGaussMarkovError {P : Measure Ω₀}
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (hΩ : Ω.IsSymm) :
    ∀ᵐ ω ∂P, u ω ∈ LinearMap.range Ω.mulVecLin := by
  let K : Submodule ℝ (ι → ℝ) := LinearMap.ker Ω.mulVecLin
  let b := Module.finBasis ℝ K
  have hb_ae : ∀ q, ∀ᵐ ω ∂P, (b q : ι → ℝ) ⬝ᵥ u ω = 0 := fun q ↦
    ae_vec_dotProduct_eq_zero_of_mulVec_eq_zero hGM (b q).2
  rw [← ae_all_iff] at hb_ae
  filter_upwards [hb_ae] with ω hω
  have hker_orth : ∀ v ∈ K, v ⬝ᵥ u ω = 0 := by
    intro v hv
    let vK : K := ⟨v, hv⟩
    have hv_sum : v = ∑ q, b.repr vK q • (b q : ι → ℝ) := by
      have hsub := (b.sum_repr vK).symm
      exact (congrArg Subtype.val hsub).trans (Submodule.coe_sum K _ _)
    rw [hv_sum, sum_dotProduct]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [smul_dotProduct, hω q, smul_zero]
  let S_eucl : Submodule ℝ (EuclideanSpace ℝ ι) :=
    (LinearMap.range Ω.mulVecLin).map (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap
  have hcomplete : S_eucl.HasOrthogonalProjection := inferInstance
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (u ω)
  let p : EuclideanSpace ℝ ι := S_eucl.starProjection x
  let w : EuclideanSpace ℝ ι := x - p
  have hw_orth : w ∈ S_euclᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hw_ker : WithLp.ofLp w ∈ K := by
    change Ω *ᵥ WithLp.ofLp w = 0
    have hdot : ∀ z : ι → ℝ, z ⬝ᵥ (Ω *ᵥ WithLp.ofLp w) = 0 := by
      intro z
      have hz_mem : WithLp.toLp 2 (Ω *ᵥ z) ∈ S_eucl :=
        ⟨Ω *ᵥ z, ⟨z, rfl⟩, rfl⟩
      have hinner : ⟪w, WithLp.toLp 2 (Ω *ᵥ z)⟫ = 0 :=
        (Submodule.mem_orthogonal' S_eucl w).mp hw_orth _ hz_mem
      have hsym : (Ω *ᵥ z) ⬝ᵥ WithLp.ofLp w = z ⬝ᵥ (Ω *ᵥ WithLp.ofLp w) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩ.eq, dotProduct_comm]
      calc
        z ⬝ᵥ (Ω *ᵥ WithLp.ofLp w) = (Ω *ᵥ z) ⬝ᵥ WithLp.ofLp w := hsym.symm
        _ = ⟪w, WithLp.toLp 2 (Ω *ᵥ z)⟫ := by
          simp [PiLp.inner_apply, dotProduct]
        _ = 0 := hinner
    have hself := hdot (Ω *ᵥ WithLp.ofLp w)
    exact dotProduct_self_eq_zero.mp hself
  have hw_u : WithLp.ofLp w ⬝ᵥ u ω = 0 := hker_orth (WithLp.ofLp w) hw_ker
  have hw_p : ⟪w, p⟫ = 0 :=
    (Submodule.mem_orthogonal' S_eucl w).mp hw_orth p (Submodule.starProjection_apply_mem S_eucl x)
  have hw_norm : ⟪w, w⟫ = 0 := by
    have hxp : x = p + w := (add_sub_cancel p x).symm
    have hwx : ⟪w, x⟫ = 0 := by
      simpa [x, PiLp.inner_apply, dotProduct, mul_comm] using hw_u
    calc
      ⟪w, w⟫ = ⟪w, x⟫ - ⟪w, p⟫ := by rw [hxp, inner_add_right, add_sub_cancel_left]
      _ = 0 := by rw [hwx, hw_p, sub_zero]
  have hw_zero : w = 0 := inner_self_eq_zero.mp hw_norm
  have hx_eq : x = p := sub_eq_zero.mp hw_zero
  obtain ⟨s, hs_range, hs_eq⟩ := Submodule.starProjection_apply_mem S_eucl x
  have hu_eq : u ω = s := by
    have hlp : WithLp.toLp 2 s = x := by rw [hx_eq]; exact hs_eq
    exact congrArg WithLp.ofLp hlp.symm
  rwa [hu_eq]

/-- Rao's column-space support theorem: when `Ω` is positive semidefinite, the response
`X *ᵥ β + u ω` belongs almost surely to `range X.mulVecLin ⊔ range Ω.mulVecLin`. -/
theorem ae_response_mem_sup_range_of_isGaussMarkovError [Fintype κ] {P : Measure Ω₀}
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (hΩ : Ω.PosSemidef)
    (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    ∀ᵐ ω ∂P,
      X *ᵥ β + u ω ∈ LinearMap.range X.mulVecLin ⊔ LinearMap.range Ω.mulVecLin := by
  filter_upwards [ae_mem_span_col_of_isGaussMarkovError hGM hΩ.isHermitian.isSymm] with ω hω
  exact Submodule.add_mem_sup ⟨β, rfl⟩ hω

/-- Nonsingular dispersion spans the entire observation space: if `IsUnit Ω`, then
`LinearMap.range Ω.mulVecLin = ⊤`. -/
theorem range_mulVecLin_eq_top_of_isUnit [DecidableEq ι] {Ω : Matrix ι ι ℝ} (hΩ : IsUnit Ω) :
    LinearMap.range Ω.mulVecLin = ⊤ := by
  rw [eq_top_iff]
  intro y _
  refine ⟨Ω⁻¹ *ᵥ y, ?_⟩
  change Ω *ᵥ (Ω⁻¹ *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ω.isUnit_iff_isUnit_det.mp hΩ),
    Matrix.one_mulVec]

end AlmostSureSupport

/-! ### Aitken Generalized Least Squares, Spectral Whitening, and BLUE Optimality -/

section AitkenGLSDefs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Precision Gram matrix $C(X, \Omega) = X^{\mathsf{T}} \Omega^{-1} X \in
\mathbb{R}^{\kappa \times \kappa}$ associated with design matrix `X` and dispersion structure
`Ω`. -/
@[expose] noncomputable def glsMatrix (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  Xᵀ * Ω⁻¹ * X

lemma glsMatrix_def (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) :
    glsMatrix X Ω = Xᵀ * Ω⁻¹ * X := rfl

@[simp, grind =]
lemma glsMatrix_apply (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (j k : κ) :
    glsMatrix X Ω j k = ((Xᵀ * Ω⁻¹) * X) j k := rfl

@[simp, grind =]
lemma glsMatrix_transpose (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) :
    (glsMatrix X Ω)ᵀ = glsMatrix X Ωᵀ := by
  rw [glsMatrix_def, glsMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

/-- Whenever `Ω` is symmetric, `glsMatrix X Ω` is symmetric. -/
theorem isSymm_glsMatrix (X : Matrix ι κ ℝ) {Ω : Matrix ι ι ℝ} (hΩ : Ω.IsSymm) :
    (glsMatrix X Ω).IsSymm := by
  rw [Matrix.IsSymm, glsMatrix_transpose, hΩ.eq]

/-- At unit dispersion `Ω = 1`, `glsMatrix X 1` reduces to `gramMatrix X = Xᵀ * X`. -/
@[simp, grind =]
theorem glsMatrix_one (X : Matrix ι κ ℝ) :
    glsMatrix X (1 : Matrix ι ι ℝ) = gramMatrix X := by
  rw [glsMatrix_def, inv_one, Matrix.mul_one, gramMatrix_def]

/-- Aitken's generalized least-squares (GLS) estimator
$\hat{\beta}_{\mathrm{GLS}}(X, \Omega, y) =
(X^{\mathsf{T}} \Omega^{-1} X)^{-1} X^{\mathsf{T}} \Omega^{-1} y$. -/
@[expose] noncomputable def glsEstimate [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (y : ι → ℝ) : κ → ℝ :=
  (glsMatrix X Ω)⁻¹ *ᵥ ((Xᵀ * Ω⁻¹) *ᵥ y)

lemma glsEstimate_def [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (y : ι → ℝ) :
    glsEstimate X Ω y = (glsMatrix X Ω)⁻¹ *ᵥ ((Xᵀ * Ω⁻¹) *ᵥ y) := rfl

@[simp, grind =]
lemma glsEstimate_apply [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (y : ι → ℝ) (j : κ) :
    glsEstimate X Ω y j = ((glsMatrix X Ω)⁻¹ *ᵥ ((Xᵀ * Ω⁻¹) *ᵥ y)) j := rfl

/-- At unit dispersion `Ω = 1`, Aitken's GLS estimator reduces to `multipleOlsEstimate X y`. -/
@[simp, grind =]
theorem glsEstimate_one_eq_multipleOlsEstimate [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    glsEstimate X (1 : Matrix ι ι ℝ) y = multipleOlsEstimate X y := by
  rw [glsEstimate_def, glsMatrix_one, inv_one, Matrix.mul_one, multipleOlsEstimate_def]

end AitkenGLSDefs

/-- Spectral whitening identity for the precision Gram matrix: if `FStar * FStarᵀ = 1`,
`∀ i, 0 < lamStar i`, and `Ω = FStar * diagonal lamStar * FStarᵀ`, then the OLS Gram matrix of the
whitened design `XStar = diagonal ((√lamStar)⁻¹) * FStarᵀ * X` equals `glsMatrix X Ω`. -/
theorem gramMatrix_whitened_eq_glsMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι κ ℝ) {Ω FStar : Matrix ι ι ℝ}
    {lamStar : ι → ℝ} (hF : FStar * FStarᵀ = 1) (hlam : ∀ i, 0 < lamStar i)
    (hΩ_eq : Ω = FStar * Matrix.diagonal lamStar * FStarᵀ) :
    gramMatrix (Matrix.diagonal (fun i ↦ (Real.sqrt (lamStar i))⁻¹) * FStarᵀ * X) =
      glsMatrix X Ω := by
  have hFtF : FStarᵀ * FStar = 1 := mul_eq_one_comm.mp hF
  set dInvSqrt : ι → ℝ := fun i ↦ (Real.sqrt (lamStar i))⁻¹
  set dInv : ι → ℝ := fun i ↦ (lamStar i)⁻¹
  have hd_sq : Matrix.diagonal dInvSqrt * Matrix.diagonal dInvSqrt = Matrix.diagonal dInv := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rw [← mul_inv, Real.mul_self_sqrt (hlam i).le]
  have hd_mul : Matrix.diagonal lamStar * Matrix.diagonal dInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (α := ℝ) (n := ι) using 2
    ext i
    exact mul_inv_cancel₀ (hlam i).ne'
  have hΩ_mul : Ω * (FStar * Matrix.diagonal dInv * FStarᵀ) = 1 := by
    calc
      Ω * (FStar * Matrix.diagonal dInv * FStarᵀ)
        = FStar * (Matrix.diagonal lamStar * ((FStarᵀ * FStar) *
            (Matrix.diagonal dInv * FStarᵀ))) := by
          rw [hΩ_eq]
          simp only [Matrix.mul_assoc]
      _ = FStar * ((Matrix.diagonal lamStar * Matrix.diagonal dInv) * FStarᵀ) := by
          rw [hFtF, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hd_mul, Matrix.one_mul, hF]
  have hΩ_inv : Ω⁻¹ = FStar * Matrix.diagonal dInv * FStarᵀ :=
    Matrix.inv_eq_right_inv hΩ_mul
  rw [gramMatrix_def, glsMatrix_def, hΩ_inv]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc
    Xᵀ * (FStar * Matrix.diagonal dInvSqrt) * (Matrix.diagonal dInvSqrt * FStarᵀ * X)
      = Xᵀ * (FStar * ((Matrix.diagonal dInvSqrt * Matrix.diagonal dInvSqrt) *
          (FStarᵀ * X))) := by
        simp only [Matrix.mul_assoc]
    _ = Xᵀ * (FStar * Matrix.diagonal dInv * FStarᵀ) * X := by
        rw [hd_sq]
        simp only [Matrix.mul_assoc]

/-- Positive semidefiniteness of `glsMatrix X Ω` whenever `Ω` is positive semidefinite. -/
theorem posSemidef_glsMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι κ ℝ) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosSemidef) :
    (glsMatrix X Ω).PosSemidef := by
  simpa [glsMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΩ.inv.conjTranspose_mul_mul_same X

section AitkenGLSProperties

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Positive definiteness of `glsMatrix X Ω` whenever `Ω` is positive definite and `X` has full
column rank (`Function.Injective X.mulVec`). -/
theorem posDef_glsMatrix {X : Matrix ι κ ℝ} {Ω : Matrix ι ι ℝ}
    (hΩ : Ω.PosDef) (hX : Function.Injective X.mulVec) :
    (glsMatrix X Ω).PosDef := by
  simpa [glsMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΩ.inv.conjTranspose_mul_mul_same hX

/-- Nonsingularity of `glsMatrix X Ω` whenever `Ω.PosDef` and `Function.Injective X.mulVec`. -/
theorem isUnit_glsMatrix [DecidableEq κ] {X : Matrix ι κ ℝ} {Ω : Matrix ι ι ℝ}
    (hΩ : Ω.PosDef) (hX : Function.Injective X.mulVec) :
    IsUnit (glsMatrix X Ω) :=
  (posDef_glsMatrix hΩ hX).isUnit

section DecidableKappa

variable [DecidableEq κ]

/-- Additivity of `glsEstimate X Ω` in the response vector `y`. -/
theorem glsEstimate_add (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (y₁ y₂ : ι → ℝ) :
    glsEstimate X Ω (y₁ + y₂) = glsEstimate X Ω y₁ + glsEstimate X Ω y₂ := by
  rw [glsEstimate_def, glsEstimate_def, glsEstimate_def, Matrix.mulVec_add, Matrix.mulVec_add]

/-- Scalar homogeneity of `glsEstimate X Ω` in the response vector `y`. -/
theorem glsEstimate_smul (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (c : ℝ) (y : ι → ℝ) :
    glsEstimate X Ω (c • y) = c • glsEstimate X Ω y := by
  rw [glsEstimate_def, glsEstimate_def, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Exact noiseless parameter recovery for Aitken GLS under `Ω.PosDef` and full column rank of
`X`: `glsEstimate X Ω (X *ᵥ β) = β`. -/
theorem glsEstimate_mulVec {X : Matrix ι κ ℝ} {Ω : Matrix ι ι ℝ}
    (hΩ : Ω.PosDef) (hX : Function.Injective X.mulVec) (β : κ → ℝ) :
    glsEstimate X Ω (X *ᵥ β) = β := by
  have hC : IsUnit (glsMatrix X Ω).det :=
    (glsMatrix X Ω).isUnit_iff_isUnit_det.mp (isUnit_glsMatrix hΩ hX)
  rw [glsEstimate_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    ← glsMatrix_def, Matrix.nonsing_inv_mul _ hC, Matrix.one_mulVec]

/-- Linear-noise decomposition for Aitken GLS: under `Ω.PosDef` and `Function.Injective X.mulVec`,
`glsEstimate X Ω (X *ᵥ β + u) = β + glsEstimate X Ω u`. -/
theorem glsEstimate_mulVec_add {X : Matrix ι κ ℝ} {Ω : Matrix ι ι ℝ}
    (hΩ : Ω.PosDef) (hX : Function.Injective X.mulVec) (β : κ → ℝ) (u : ι → ℝ) :
    glsEstimate X Ω (X *ᵥ β + u) = β + glsEstimate X Ω u := by
  rw [glsEstimate_add, glsEstimate_mulVec hΩ hX β]

/-- Spectral whitening reduction of Aitken GLS to ordinary least squares: if `FStar * FStarᵀ = 1`,
`∀ i, 0 < lamStar i`, and `Ω = FStar * diagonal lamStar * FStarᵀ`, then `glsEstimate X Ω y`
coincides with `multipleOlsEstimate XStar yStar` for whitened `XStar` and `yStar`. -/
theorem glsEstimate_eq_multipleOlsEstimate_whitened (X : Matrix ι κ ℝ) {Ω FStar : Matrix ι ι ℝ}
    {lamStar : ι → ℝ} (hF : FStar * FStarᵀ = 1) (hlam : ∀ i, 0 < lamStar i)
    (hΩ_eq : Ω = FStar * Matrix.diagonal lamStar * FStarᵀ) (y : ι → ℝ) :
    let dInvSqrt : ι → ℝ := fun i ↦ (Real.sqrt (lamStar i))⁻¹
    let XStar : Matrix ι κ ℝ := Matrix.diagonal dInvSqrt * FStarᵀ * X
    let yStar : ι → ℝ := Matrix.diagonal dInvSqrt *ᵥ (FStarᵀ *ᵥ y)
    glsEstimate X Ω y = multipleOlsEstimate XStar yStar := by
  intro dInvSqrt XStar yStar
  have hFtF : FStarᵀ * FStar = 1 := mul_eq_one_comm.mp hF
  set dInv : ι → ℝ := fun i ↦ (lamStar i)⁻¹
  have hd_sq : Matrix.diagonal dInvSqrt * Matrix.diagonal dInvSqrt = Matrix.diagonal dInv := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rw [← mul_inv, Real.mul_self_sqrt (hlam i).le]
  have hd_mul : Matrix.diagonal lamStar * Matrix.diagonal dInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (α := ℝ) (n := ι) using 2
    ext i
    exact mul_inv_cancel₀ (hlam i).ne'
  have hΩ_mul : Ω * (FStar * Matrix.diagonal dInv * FStarᵀ) = 1 := by
    calc
      Ω * (FStar * Matrix.diagonal dInv * FStarᵀ)
        = FStar * (Matrix.diagonal lamStar * ((FStarᵀ * FStar) *
            (Matrix.diagonal dInv * FStarᵀ))) := by
          rw [hΩ_eq]
          simp only [Matrix.mul_assoc]
      _ = FStar * ((Matrix.diagonal lamStar * Matrix.diagonal dInv) * FStarᵀ) := by
          rw [hFtF, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hd_mul, Matrix.one_mul, hF]
  have hΩ_inv : Ω⁻¹ = FStar * Matrix.diagonal dInv * FStarᵀ :=
    Matrix.inv_eq_right_inv hΩ_mul
  have hgram : gramMatrix XStar = glsMatrix X Ω :=
    gramMatrix_whitened_eq_glsMatrix X hF hlam hΩ_eq
  have hrhs : XStarᵀ *ᵥ yStar = (Xᵀ * Ω⁻¹) *ᵥ y := by
    dsimp [XStar, yStar]
    rw [hΩ_inv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    calc
      Xᵀ * (FStar * Matrix.diagonal dInvSqrt) * Matrix.diagonal dInvSqrt * FStarᵀ
        = Xᵀ * (FStar * ((Matrix.diagonal dInvSqrt * Matrix.diagonal dInvSqrt) * FStarᵀ)) := by
          simp only [Matrix.mul_assoc]
      _ = Xᵀ * (FStar * Matrix.diagonal dInv * FStarᵀ) := by
          rw [hd_sq]
          simp only [Matrix.mul_assoc]
  rw [multipleOlsEstimate_def, hgram, hrhs, glsEstimate_def]

end DecidableKappa

end AitkenGLSProperties

/-! ### Stochastic Aitken–Gauss–Markov BLUE / BAUE Theorem -/

section StochasticAitkenBLUE

variable {Ω₀ ι κ : Type*} [MeasurableSpace Ω₀] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

private lemma glsGain_mul_design {X : Matrix ι κ ℝ} {Ω : Matrix ι ι ℝ}
    (hΩ : Ω.PosDef) (hX : Function.Injective X.mulVec) :
    ((glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹) * X = 1 := by
  have hC : IsUnit (glsMatrix X Ω).det :=
    (glsMatrix X Ω).isUnit_iff_isUnit_det.mp (isUnit_glsMatrix hΩ hX)
  calc
    ((glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹) * X
      = (glsMatrix X Ω)⁻¹ * (Xᵀ * (Ω⁻¹ * X)) := by simp only [Matrix.mul_assoc]
    _ = (glsMatrix X Ω)⁻¹ * glsMatrix X Ω := by rw [glsMatrix_def, Matrix.mul_assoc]
    _ = 1 := Matrix.nonsing_inv_mul _ hC

private lemma glsGain_mul_disp_mul_transpose {X : Matrix ι κ ℝ} {Ω : Matrix ι ι ℝ}
    (hΩ : Ω.PosDef) (hX : Function.Injective X.mulVec) :
    ((glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹) * Ω * ((glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹)ᵀ =
      (glsMatrix X Ω)⁻¹ := by
  have hΩ_det : IsUnit Ω.det := Ω.isUnit_iff_isUnit_det.mp hΩ.isUnit
  have hC_det : IsUnit (glsMatrix X Ω).det :=
    (glsMatrix X Ω).isUnit_iff_isUnit_det.mp (isUnit_glsMatrix hΩ hX)
  have hΩ_symm : Ωᵀ = Ω := hΩ.isHermitian.isSymm
  have hC_symm : (glsMatrix X Ω)ᵀ = glsMatrix X Ω := isSymm_glsMatrix X hΩ.isHermitian.isSymm
  have hLΩ : ((glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹) * Ω = (glsMatrix X Ω)⁻¹ * Xᵀ := by
    rw [Matrix.mul_assoc ((glsMatrix X Ω)⁻¹ * Xᵀ) Ω⁻¹ Ω, Matrix.nonsing_inv_mul _ hΩ_det,
      Matrix.mul_one]
  rw [hLΩ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_nonsing_inv, hΩ_symm, hC_symm]
  calc
    (glsMatrix X Ω)⁻¹ * Xᵀ * (Ω⁻¹ * (X * (glsMatrix X Ω)⁻¹))
      = (glsMatrix X Ω)⁻¹ * (Xᵀ * (Ω⁻¹ * X)) * (glsMatrix X Ω)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = ((glsMatrix X Ω)⁻¹ * glsMatrix X Ω) * (glsMatrix X Ω)⁻¹ := by
        rw [glsMatrix_def, Matrix.mul_assoc Xᵀ Ω⁻¹ X, Matrix.mul_assoc]
    _ = (glsMatrix X Ω)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hC_det, Matrix.one_mul]

/-- Unbiasedness of Aitken's GLS estimator: under `[IsProbabilityMeasure P]`,
`IsGaussMarkovError P u σSq Ω`, `Ω.PosDef`, and `Function.Injective X.mulVec`,
`estimatorMean P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) = β`. -/
theorem estimatorMean_glsEstimate {P : Measure Ω₀} [IsProbabilityMeasure P]
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (hΩ : Ω.PosDef)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (β : κ → ℝ) :
    estimatorMean P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) = β := by
  have heq : (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) =
      fun ω ↦ ((glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹) *ᵥ (X *ᵥ β + u ω) := by
    ext ω j
    rw [glsEstimate_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [heq, estimatorMean_linear hGM X β _, Matrix.mulVec_mulVec, glsGain_mul_design hΩ hX,
    Matrix.one_mulVec]

/-- Exact covariance matrix of Aitken's GLS estimator: under `[IsProbabilityMeasure P]`,
`IsGaussMarkovError P u σSq Ω`, `Ω.PosDef`, and `Function.Injective X.mulVec`,
`estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) = σSq • (glsMatrix X Ω)⁻¹`. -/
theorem estimatorCov_glsEstimate {P : Measure Ω₀} [IsProbabilityMeasure P]
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (hΩ : Ω.PosDef)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (β : κ → ℝ) :
    estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) = σSq • (glsMatrix X Ω)⁻¹ := by
  have heq : (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) =
      fun ω ↦ ((glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹) *ᵥ (X *ᵥ β + u ω) := by
    ext ω j
    rw [glsEstimate_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [heq, estimatorCov_linear hGM X β _, glsGain_mul_disp_mul_transpose hΩ hX]

/-- Exact orthogonal covariance decomposition for any affine unbiased estimator: writing
`D = L - (glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹`, the covariance of `L *ᵥ (X *ᵥ β + u ω) + l` decomposes
into `estimatorCov P (glsEstimate ...) + σSq • (D * Ω * Dᵀ)`. -/
theorem estimatorCov_affine_eq_glsEstimate_add {P : Measure Ω₀} [IsProbabilityMeasure P]
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (hΩ : Ω.PosDef)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {L : Matrix κ ι ℝ} {l : κ → ℝ}
    (hunb : ∀ β' : κ → ℝ, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β' + u ω) + l) = β')
    (β : κ → ℝ) :
    let Lgls : Matrix κ ι ℝ := (glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹
    let D : Matrix κ ι ℝ := L - Lgls
    estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω) + l) =
      estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) + σSq • (D * Ω * Dᵀ) := by
  intro Lgls D
  obtain ⟨hLX, -⟩ := (isUnbiased_affine_univ_iff hGM X L l).mp hunb
  have hLglsX : Lgls * X = 1 := glsGain_mul_design hΩ hX
  have hDX : D * X = 0 := by
    dsimp [D]
    rw [Matrix.sub_mul, hLX, hLglsX, sub_self]
  have hΩ_det : IsUnit Ω.det := Ω.isUnit_iff_isUnit_det.mp hΩ.isUnit
  have hΩ_symm : Ωᵀ = Ω := hΩ.isHermitian.isSymm
  have hLglsΩ : Lgls * Ω = (glsMatrix X Ω)⁻¹ * Xᵀ := by
    dsimp [Lgls]
    rw [Matrix.mul_assoc ((glsMatrix X Ω)⁻¹ * Xᵀ) Ω⁻¹ Ω, Matrix.nonsing_inv_mul _ hΩ_det,
      Matrix.mul_one]
  have hcross₁ : Lgls * Ω * Dᵀ = 0 := by
    rw [hLglsΩ, Matrix.mul_assoc, ← Matrix.transpose_mul D X, hDX, Matrix.transpose_zero,
      Matrix.mul_zero]
  have hcross₂ : D * Ω * Lglsᵀ = 0 := by
    have htr := congrArg Matrix.transpose hcross₁
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose, hΩ_symm, Matrix.mul_assoc] using htr
  have hL_eq : L = Lgls + D := (add_sub_cancel Lgls L).symm
  have hquad : L * Ω * Lᵀ = (glsMatrix X Ω)⁻¹ + D * Ω * Dᵀ := by
    calc
      L * Ω * Lᵀ
        = (Lgls + D) * Ω * (Lglsᵀ + Dᵀ) := by rw [hL_eq, Matrix.transpose_add]
      _ = Lgls * Ω * Lglsᵀ + D * Ω * Lglsᵀ + (Lgls * Ω * Dᵀ + D * Ω * Dᵀ) := by
          simp only [Matrix.add_mul, Matrix.mul_add]
      _ = (glsMatrix X Ω)⁻¹ + D * Ω * Dᵀ := by
          rw [glsGain_mul_disp_mul_transpose hΩ hX, hcross₁, hcross₂, add_zero, zero_add]
  rw [estimatorCov_affine hGM X β L l, estimatorCov_glsEstimate hGM hΩ hX β, hquad, smul_add]

/-- Aitken–Gauss–Markov BLUE/BAUE optimality (positive-semidefinite difference form): for every
affine estimator `L *ᵥ y + l` that is unbiased across all `β : κ → ℝ`, the covariance excess over
`glsEstimate X Ω` is positive semidefinite. -/
theorem aitken_gauss_markov_blue_posSemidef {P : Measure Ω₀} [IsProbabilityMeasure P]
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (hσ : 0 ≤ σSq) (hΩ : Ω.PosDef)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {L : Matrix κ ι ℝ} {l : κ → ℝ}
    (hunb : ∀ β' : κ → ℝ, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β' + u ω) + l) = β')
    (β : κ → ℝ) :
    (estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω) + l) -
      estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω))).PosSemidef := by
  rw [estimatorCov_affine_eq_glsEstimate_add hGM hΩ hX hunb β, add_sub_cancel_left]
  have hDΩDt : ((L - ((glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹)) * Ω *
      (L - ((glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹))ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΩ.posSemidef.mul_mul_conjTranspose_same (L - ((glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹))
  exact hDΩDt.smul hσ

/-- Aitken–Gauss–Markov BLUE/BAUE optimality in the Loewner partial order: for every affine
estimator `L *ᵥ y + l` that is unbiased across all `β : κ → ℝ`,
`estimatorCov P (glsEstimate X Ω ...) ≤ estimatorCov P (L *ᵥ ... + l)`. -/
theorem aitken_gauss_markov_blue {P : Measure Ω₀} [IsProbabilityMeasure P]
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (hσ : 0 ≤ σSq) (hΩ : Ω.PosDef)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {L : Matrix κ ι ℝ} {l : κ → ℝ}
    (hunb : ∀ β' : κ → ℝ, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β' + u ω) + l) = β')
    (β : κ → ℝ) :
    estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) ≤
      estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω) + l) :=
  Matrix.le_iff.mpr (aitken_gauss_markov_blue_posSemidef hGM hσ hΩ hX hunb β)

/-- Strict uniqueness of the Aitken–Gauss–Markov optimal affine unbiased estimator when `0 < σSq`:
an affine estimator `(L, l)` is unbiased across all `β : κ → ℝ` and attains the minimum covariance
`estimatorCov P (glsEstimate X Ω ...)` if and only if `L = (glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹` and
`l = 0`. -/
theorem aitken_gauss_markov_blue_eq_iff {P : Measure Ω₀} [IsProbabilityMeasure P]
    {u : Ω₀ → ι → ℝ} {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq Ω) (hσ : 0 < σSq) (hΩ : Ω.PosDef)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (L : Matrix κ ι ℝ) (l : κ → ℝ) (β : κ → ℝ) :
    ((∀ β' : κ → ℝ, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ β' + u ω) + l) = β') ∧
      estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω) + l) =
        estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω))) ↔
      L = (glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹ ∧ l = 0 := by
  refine ⟨fun ⟨hunb, hcov⟩ ↦ ?_, fun ⟨hL, hl⟩ ↦ ?_⟩
  · obtain ⟨-, hl⟩ := (isUnbiased_affine_univ_iff hGM X L l).mp hunb
    set Lgls : Matrix κ ι ℝ := (glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹
    set D : Matrix κ ι ℝ := L - Lgls
    have hcov_decomp := estimatorCov_affine_eq_glsEstimate_add hGM hΩ hX hunb β
    rw [hcov] at hcov_decomp
    have hsmul_zero : σSq • (D * Ω * Dᵀ) = 0 := by
      have hsub := sub_eq_zero.mpr hcov_decomp.symm
      rwa [add_sub_cancel_left] at hsub
    have hDΩDt : D * Ω * Dᵀ = 0 := (smul_eq_zero.mp hsmul_zero).resolve_left hσ.ne'
    have hD_zero : D = 0 := by
      ext j s
      have hjj : (D * Ω * Dᵀ) j j = 0 := by rw [hDΩDt, Matrix.zero_apply]
      let dj : ι → ℝ := fun i ↦ D j i
      have hquad : star dj ⬝ᵥ (Ω *ᵥ dj) = 0 := by
        calc
          star dj ⬝ᵥ (Ω *ᵥ dj)
            = ∑ u : ι, ∑ t : ι, D j u * Ω u t * D j t := by
                simp only [dj, star, dotProduct, Matrix.mulVec, Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
                ring
          _ = ∑ t : ι, ∑ u : ι, (D j u * Ω u t) * D j t := Finset.sum_comm
          _ = (D * Ω * Dᵀ) j j := by
                simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          _ = 0 := hjj
      have hdj_zero : dj = 0 := by
        by_contra hne
        exact (hΩ.dotProduct_mulVec_pos hne).ne' hquad
      exact congrFun hdj_zero s
    exact ⟨sub_eq_zero.mp hD_zero, hl⟩
  · subst hL hl
    have heq (β' : κ → ℝ) :
        (fun ω ↦ ((glsMatrix X Ω)⁻¹ * Xᵀ * Ω⁻¹) *ᵥ (X *ᵥ β' + u ω) + (0 : κ → ℝ)) =
          fun ω ↦ glsEstimate X Ω (X *ᵥ β' + u ω) := by
      ext ω j
      rw [Pi.add_apply, Pi.zero_apply, add_zero, glsEstimate_def, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    exact ⟨fun β' ↦ by rw [heq β']; exact estimatorMean_glsEstimate hGM hΩ hX β',
      by rw [heq β]⟩

end StochasticAitkenBLUE

/-! ### Universal Rademacher Realization and Strict Heteroskedastic Dominance Witness -/

section RealizationAndWitnesses

private def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma rademacherSign_sq (b : Bool) :
    rademacherSign b * rademacherSign b = 1 := by
  cases b <;> simp [rademacherSign]

private lemma rademacherSign_not (b : Bool) :
    rademacherSign (!b) = -rademacherSign b := by
  cases b <;> simp [rademacherSign]

private lemma sum_rademacherSign_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    (∑ ω : ι → Bool, rademacherSign (ω j)) = 0 := by
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun ω i ↦ if i = j then !ω i else ω i
      invFun := fun ω i ↦ if i = j then !ω i else ω i
      left_inv := fun ω ↦ by
        ext i
        by_cases h : i = j <;> simp [h]
      right_inv := fun ω ↦ by
        ext i
        by_cases h : i = j <;> simp [h] }
  have hsum := Equiv.sum_comp flip (fun ω : ι → Bool ↦ rademacherSign (ω j))
  simp only [flip, Equiv.coe_fn_mk, ↓reduceIte, rademacherSign_not, Finset.sum_neg_distrib] at hsum
  linarith

private lemma sum_rademacherSign_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (j k : ι) :
    (∑ ω : ι → Bool, rademacherSign (ω j) * rademacherSign (ω k)) =
      if j = k then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  split_ifs with hjk
  · subst hjk
    simp [rademacherSign_sq]
  · let flip : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun ω i ↦ if i = j then !ω i else ω i
        invFun := fun ω i ↦ if i = j then !ω i else ω i
        left_inv := fun ω ↦ by
          ext i
          by_cases h : i = j <;> simp [h]
        right_inv := fun ω ↦ by
          ext i
          by_cases h : i = j <;> simp [h] }
    have hsum := Equiv.sum_comp flip
      (fun ω : ι → Bool ↦ rademacherSign (ω j) * rademacherSign (ω k))
    have hkj : k ≠ j := Ne.symm hjk
    simp only [flip, Equiv.coe_fn_mk, ↓reduceIte, hkj, rademacherSign_not, neg_mul,
      Finset.sum_neg_distrib] at hsum
    linarith

universe u in
/-- Universal probability-space realization of `IsGaussMarkovError`: for any finite index type `ι`,
nonnegative variance scale `0 ≤ σSq`, and positive-semidefinite structure matrix `Ω.PosSemidef`,
there exist a measurable space `(Ω₀, instMeas)`, a probability measure `P`, and a random vector
`u : Ω₀ → ι → ℝ` satisfying `IsGaussMarkovError P u σSq Ω`. -/
theorem exists_isGaussMarkovError {ι : Type u} [Finite ι] {σSq : ℝ} {Ω : Matrix ι ι ℝ}
    (hσ : 0 ≤ σSq) (hΩ : Ω.PosSemidef) :
    ∃ (Ω₀ : Type u) (instMeas : MeasurableSpace Ω₀) (P : @Measure Ω₀ instMeas)
      (_ : @IsProbabilityMeasure Ω₀ instMeas P) (u : Ω₀ → ι → ℝ),
      @IsGaussMarkovError Ω₀ ι instMeas P u σSq Ω := by
  classical
  cases nonempty_fintype ι
  let M : Matrix ι ι ℝ := σSq • Ω
  have hM : M.PosSemidef := hΩ.smul hσ
  let B : Matrix ι ι ℝ := CFC.sqrt M
  have hB_nonneg : 0 ≤ B := CFC.sqrt_nonneg M
  have hB_symm : Bᵀ = B := hB_nonneg.posSemidef.isHermitian.isSymm
  have hBBt : B * Bᵀ = σSq • Ω := by
    rw [hB_symm, ← sq, CFC.sq_sqrt M hM.nonneg]
  let Ω₀ := ι → Bool
  let N : ℕ := Fintype.card Ω₀
  have hN_pos : (0 : ℝ) < N := by
    dsimp [N, Ω₀]
    positivity
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let c : ℝ≥0∞ := ((N : ℝ≥0∞))⁻¹
  let P : Measure Ω₀ := c • Measure.count
  have hcount_univ : (Measure.count : Measure Ω₀) Set.univ = N := by
    rw [Measure.count_univ, ENat.card_eq_coe_fintype_card]
    rfl
  have hN_enn_ne_zero : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN_enn_ne_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    change c * (Measure.count : Measure Ω₀) Set.univ = 1
    rw [hcount_univ]
    exact ENNReal.inv_mul_cancel hN_enn_ne_zero hN_enn_ne_top
  have hint_eq : ∀ f : Ω₀ → ℝ, (∫ ω, f ω ∂P) = (N : ℝ)⁻¹ * ∑ ω : Ω₀, f ω := by
    intro f
    rw [integral_smul_measure, integral_count]
    simp only [c, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  let ε : Ω₀ → ι → ℝ := fun ω k ↦ rademacherSign (ω k)
  let u : Ω₀ → ι → ℝ := fun ω ↦ B *ᵥ ε ω
  refine ⟨Ω₀, inferInstance, P, hP_prob, u, ?_⟩
  refine ⟨fun i ↦ MemLp.of_discrete, fun i ↦ ?_, ?_⟩
  · rw [hint_eq]
    have hsum : (∑ ω : Ω₀, u ω i) = ∑ k : ι, B i k * ∑ ω : Ω₀, rademacherSign (ω k) := by
      simp only [u, ε, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_comm
    have hzero : (∑ k : ι, B i k * ∑ ω : Ω₀, rademacherSign (ω k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [sum_rademacherSign_eq_zero k, mul_zero]
    rw [hsum, hzero, mul_zero]
  · ext s t
    rw [errMomentMatrix_apply, hint_eq]
    have hsum :
        (∑ ω : Ω₀, u ω s * u ω t) =
          ∑ j : ι, ∑ k : ι,
            B s j * B t k * ∑ ω : Ω₀, rademacherSign (ω j) * rademacherSign (ω k) := by
      calc
        (∑ ω : Ω₀, u ω s * u ω t)
          = ∑ ω : Ω₀, ∑ j : ι, ∑ k : ι,
              B s j * B t k * (rademacherSign (ω j) * rademacherSign (ω k)) := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            simp only [u, ε, Matrix.mulVec, dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
        _ = ∑ j : ι, ∑ k : ι,
              ∑ ω : Ω₀, B s j * B t k * (rademacherSign (ω j) * rademacherSign (ω k)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ j : ι, ∑ k : ι,
              B s j * B t k * ∑ ω : Ω₀, rademacherSign (ω j) * rademacherSign (ω k) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.mul_sum]
    have hdiag :
        (∑ j : ι, ∑ k : ι,
            B s j * B t k * ∑ ω : Ω₀, rademacherSign (ω j) * rademacherSign (ω k)) =
          (∑ j : ι, B s j * B t j) * (N : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner :
          (∑ k : ι, B s j * B t k * ∑ ω : Ω₀, rademacherSign (ω j) * rademacherSign (ω k)) =
            ∑ k : ι, if j = k then B s j * B t k * (N : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sum_rademacherSign_mul j k]
        split_ifs <;> simp [N, Ω₀]
      rw [hinner, Finset.sum_ite_eq Finset.univ j (fun k ↦ B s j * B t k * (N : ℝ))]
      simp
    have hcancel : (N : ℝ)⁻¹ * ((∑ j : ι, B s j * B t j) * (N : ℝ)) = (B * Bᵀ) s t := by
      calc
        (N : ℝ)⁻¹ * ((∑ j : ι, B s j * B t j) * (N : ℝ))
          = (∑ j : ι, B s j * B t j) * ((N : ℝ)⁻¹ * (N : ℝ)) := by ring
        _ = ∑ j : ι, B s j * B t j := by rw [inv_mul_cancel₀ hN_ne, mul_one]
        _ = (B * Bᵀ) s t := by simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hsum, hdiag, hcancel, hBBt]

/- Concrete heteroskedastic `Fin 3 × Fin 2` example: for `X = [[1, 0], [1, 1], [0, 1]]` and
`Ω = diagonal ![1, 4, 1]`, both `glsEstimate X Ω` and `multipleOlsEstimate X` are unbiased under
any `IsGaussMarkovError P u σSq Ω` (`0 < σSq`), `glsEstimate` achieves covariance matrix
`σSq • [[5/6, -1/6], [-1/6, 5/6]]` strictly below the OLS covariance `σSq • 1` in the Loewner
partial order, and every coordinate variance is strictly smaller (`5/6 * σSq < σSq`). -/
example
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {u : Ω₀ → Fin 3 → ℝ} {σSq : ℝ}
    (hGM : IsGaussMarkovError P u σSq (Matrix.diagonal ![1, 4, 1]))
    (hσ : 0 < σSq) (β : Fin 2 → ℝ) :
    let X : Matrix (Fin 3) (Fin 2) ℝ := designMatrixTwo ![1, 1, 0] ![0, 1, 1]
    let Ω : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 4, 1]
    Ω.PosDef ∧
      Function.Injective X.mulVec ∧
      estimatorMean P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) = β ∧
      estimatorMean P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β + u ω)) = β ∧
      estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β + u ω)) =
        σSq • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) 0 0 = (5 / 6 : ℝ) * σSq ∧
      estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) 1 1 = (5 / 6 : ℝ) * σSq ∧
      estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) ≤
        estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β + u ω)) ∧
      estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) ≠
        estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β + u ω)) ∧
      (∀ j : Fin 2,
        estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) j j <
          estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β + u ω)) j j) := by
  intro X Ω
  have hΩ : Ω.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hdet_two : gramDetTwo (![1, 1, 0] : Fin 3 → ℝ) ![0, 1, 1] = 3 := by
    rw [gramDetTwo_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
  have hgram_det : IsUnit (gramMatrix X).det := by
    rw [det_gramMatrix_designMatrixTwo, hdet_two, isUnit_iff_ne_zero]
    norm_num
  have hX : Function.Injective X.mulVec :=
    (isUnit_det_gramMatrix_iff_injective X).mp hgram_det
  have hols_eq (β' : Fin 2 → ℝ) :
      (fun ω ↦ multipleOlsEstimate X (X *ᵥ β' + u ω)) =
        fun ω ↦ ((gramMatrix X)⁻¹ * Xᵀ) *ᵥ (X *ᵥ β' + u ω) := by
    ext ω j
    rw [multipleOlsEstimate_def, Matrix.mulVec_mulVec]
  have hLols_X : ((gramMatrix X)⁻¹ * Xᵀ) * X = 1 := by
    rw [Matrix.mul_assoc, ← gramMatrix_def, Matrix.nonsing_inv_mul _ hgram_det]
  have hols_unb (β' : Fin 2 → ℝ) :
      estimatorMean P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β' + u ω)) = β' := by
    rw [hols_eq β', estimatorMean_linear hGM X β' _, Matrix.mulVec_mulVec, hLols_X,
      Matrix.one_mulVec]
  have hgram_inv : (gramMatrix X)⁻¹ =
      Matrix.of fun j k : Fin 2 ↦ if j = k then (2 / 3 : ℝ) else (-1 / 3 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [X, gramMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;>
      norm_num
  have hols_cov :
      estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β + u ω)) =
        σSq • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hols_eq β, estimatorCov_linear hGM X β _]
    congr 1
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [X, hgram_inv, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_three, Fin.sum_univ_two] <;>
      norm_num
  have hΩ_inv : Ω⁻¹ = Matrix.diagonal ![1, (1 / 4 : ℝ), 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext s t
    fin_cases s <;> fin_cases t <;>
      simp [Ω, Matrix.mul_apply, Matrix.diagonal_apply]
  have hC_inv : (glsMatrix X Ω)⁻¹ =
      Matrix.of fun j k : Fin 2 ↦ if j = k then (5 / 6 : ℝ) else (-1 / 6 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [X, glsMatrix_def, hΩ_inv, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;>
      norm_num
  have hgls_cov := estimatorCov_glsEstimate hGM hΩ hX β
  have hgls_00 :
      estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) 0 0 = (5 / 6 : ℝ) * σSq := by
    rw [hgls_cov, hC_inv]
    simp [Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hgls_11 :
      estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) 1 1 = (5 / 6 : ℝ) * σSq := by
    rw [hgls_cov, hC_inv]
    simp [Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hle : estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) ≤
      estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β + u ω)) := by
    have hunb_aff : ∀ β' : Fin 2 → ℝ,
        estimatorMean P (fun ω ↦ ((gramMatrix X)⁻¹ * Xᵀ) *ᵥ (X *ᵥ β' + u ω) + 0) = β' := by
      intro β'
      simpa [← hols_eq β'] using hols_unb β'
    simpa [← hols_eq β] using aitken_gauss_markov_blue hGM hσ.le hΩ hX hunb_aff β
  have hdiag_lt : ∀ j : Fin 2,
      estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) j j <
        estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β + u ω)) j j := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [hgls_00, hols_cov]
      simp only [Fin.isValue, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith
    · rw [hgls_11, hols_cov]
      simp only [Fin.isValue, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith
  have hne : estimatorCov P (fun ω ↦ glsEstimate X Ω (X *ᵥ β + u ω)) ≠
      estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β + u ω)) := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    exact (hdiag_lt 0).ne h00
  exact ⟨hΩ, hX, estimatorMean_glsEstimate hGM hΩ hX β, hols_unb β, hols_cov,
    hgls_00, hgls_11, hle, hne, hdiag_lt⟩

end RealizationAndWitnesses

end PaperLib.ProbabilityTheory
