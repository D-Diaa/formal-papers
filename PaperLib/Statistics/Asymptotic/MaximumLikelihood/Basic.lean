module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Parametric Log-Likelihood, Score, Fisher Matrix, and Cramér–Lehmann Regularity

Foundational definitions and regularity API for finite-dimensional parametric maximum likelihood
estimation on `EuclideanSpace ℝ ι`:

1. **Sample log-likelihood, score vector, Hessian matrix, and Fisher information**:
   `ProbabilityTheory.singleLogLik`, `ProbabilityTheory.iidLogLik`,
   `ProbabilityTheory.singleScoreVec`, `ProbabilityTheory.singleHessianMat`,
   `ProbabilityTheory.iidScoreVec`, `ProbabilityTheory.iidHessianMat`,
   `ProbabilityTheory.parametricDensityMeasure`, and `ProbabilityTheory.densityFisherMatrix`.
2. **Cramér–Lehmann regularity**: `ProbabilityTheory.IsCramerRegularDensity` packages common
   measurable support `S`, positive normalized densities on open `U ∋ θ₀`, $C^2$ log-likelihoods
   on `U`, measurable scores and Hessians, centered $L^2(P₀)$ score, Bartlett identity with
   `I₀.PosDef`, and a local integrable Lipschitz Hessian envelope, together with basic probability,
   support, and coercivity consequences.
3. **Second-order Taylor bounds**: uniform quadratic expansions for `singleScoreVec`,
   `singleLogLik`, and `iidLogLik` under local Lipschitz Hessian control.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Sample Log-Likelihood, Score Vector, Hessian Matrix, and Fisher Information -/

section LogLikDefs

variable {𝒳 ι : Type*}

/-- Single-observation log-likelihood `Real.log (f x θ)`. -/
def singleLogLik (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (x : 𝒳) (θ : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (f x θ)

theorem singleLogLik_def (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (x : 𝒳) :
    singleLogLik f x = fun θ ↦ Real.log (f x θ) := by rfl

@[simp, grind =] theorem singleLogLik_apply (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (x : 𝒳)
    (θ : EuclideanSpace ℝ ι) : singleLogLik f x θ = Real.log (f x θ) := by rfl

/-- Finite-sample log-likelihood `∑ i : Fin m, singleLogLik f (x i) θ`. -/
def iidLogLik (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) {m : ℕ} (x : Fin m → 𝒳)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : Fin m, singleLogLik f (x i) θ

theorem iidLogLik_def (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) {m : ℕ} (x : Fin m → 𝒳) :
    iidLogLik f x = fun θ ↦ ∑ i : Fin m, singleLogLik f (x i) θ := by rfl

@[simp, grind =] theorem iidLogLik_apply (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) {m : ℕ}
    (x : Fin m → 𝒳) (θ : EuclideanSpace ℝ ι) :
    iidLogLik f x θ = ∑ i : Fin m, singleLogLik f (x i) θ := by rfl

/-- When `0 < f (x i) θ` for every `i`, `Real.exp (iidLogLik f x θ) = ∏ i, f (x i) θ`. -/
theorem exp_iidLogLik_eq_prod {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {m : ℕ} {x : Fin m → 𝒳}
    {θ : EuclideanSpace ℝ ι} (hpos : ∀ i : Fin m, 0 < f (x i) θ) :
    Real.exp (iidLogLik f x θ) = ∏ i : Fin m, f (x i) θ := by
  rw [iidLogLik_apply, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hpos i)

end LogLikDefs

section ScoreAndHessianDefs

variable {𝒳 ι : Type*} [DecidableEq ι]

/-- Single-observation score vector in `EuclideanSpace ℝ ι`. -/
def singleScoreVec (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (x : 𝒳) (θ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun k ↦ fderiv ℝ (singleLogLik f x) θ (EuclideanSpace.single k 1)

theorem singleScoreVec_def (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (x : 𝒳) (θ : EuclideanSpace ℝ ι) :
    singleScoreVec f x θ =
      WithLp.toLp 2 fun k ↦ fderiv ℝ (singleLogLik f x) θ (EuclideanSpace.single k 1) := by rfl

@[simp, grind =] theorem singleScoreVec_ofLp (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (x : 𝒳)
    (θ : EuclideanSpace ℝ ι) (k : ι) :
    (singleScoreVec f x θ).ofLp k =
      fderiv ℝ (singleLogLik f x) θ (EuclideanSpace.single k 1) := by rfl

/-- Single-observation log-likelihood Hessian matrix in `Matrix ι ι ℝ`. -/
def singleHessianMat (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (x : 𝒳) (θ : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ := Matrix.of fun k j ↦
  fderiv ℝ (fun η ↦ (singleScoreVec f x η).ofLp j) θ (EuclideanSpace.single k 1)

theorem singleHessianMat_def (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (x : 𝒳) (θ : EuclideanSpace ℝ ι) :
    singleHessianMat f x θ = Matrix.of fun k j ↦
      fderiv ℝ (fun η ↦ (singleScoreVec f x η).ofLp j) θ (EuclideanSpace.single k 1) := by rfl

@[simp, grind =] theorem singleHessianMat_apply (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (x : 𝒳)
    (θ : EuclideanSpace ℝ ι) (k j : ι) :
    singleHessianMat f x θ k j =
      fderiv ℝ (fun η ↦ (singleScoreVec f x η).ofLp j) θ (EuclideanSpace.single k 1) := by rfl

/-- Finite-sample score vector in `EuclideanSpace ℝ ι`. -/
def iidScoreVec (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) {m : ℕ} (x : Fin m → 𝒳)
    (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun k ↦ fderiv ℝ (iidLogLik f x) θ (EuclideanSpace.single k 1)

theorem iidScoreVec_def (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) {m : ℕ} (x : Fin m → 𝒳)
    (θ : EuclideanSpace ℝ ι) : iidScoreVec f x θ =
      WithLp.toLp 2 fun k ↦ fderiv ℝ (iidLogLik f x) θ (EuclideanSpace.single k 1) := by rfl

@[simp, grind =] theorem iidScoreVec_ofLp (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) {m : ℕ}
    (x : Fin m → 𝒳) (θ : EuclideanSpace ℝ ι) (k : ι) :
    (iidScoreVec f x θ).ofLp k = fderiv ℝ (iidLogLik f x) θ (EuclideanSpace.single k 1) := by rfl

/-- Finite-sample log-likelihood Hessian matrix in `Matrix ι ι ℝ`. -/
def iidHessianMat (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) {m : ℕ} (x : Fin m → 𝒳)
    (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ := Matrix.of fun k j ↦
  fderiv ℝ (fun η ↦ (iidScoreVec f x η).ofLp j) θ (EuclideanSpace.single k 1)

theorem iidHessianMat_def (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) {m : ℕ} (x : Fin m → 𝒳)
    (θ : EuclideanSpace ℝ ι) : iidHessianMat f x θ = Matrix.of fun k j ↦
      fderiv ℝ (fun η ↦ (iidScoreVec f x η).ofLp j) θ (EuclideanSpace.single k 1) := by rfl

@[simp, grind =] theorem iidHessianMat_apply (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) {m : ℕ}
    (x : Fin m → 𝒳) (θ : EuclideanSpace ℝ ι) (k j : ι) :
    iidHessianMat f x θ k j =
      fderiv ℝ (fun η ↦ (iidScoreVec f x η).ofLp j) θ (EuclideanSpace.single k 1) := by rfl

end ScoreAndHessianDefs

section ScoreFirstOrder

variable {𝒳 ι : Type*} [Finite ι] [DecidableEq ι]

/-- Sum decomposition of `iidScoreVec` when each `singleLogLik` is differentiable at `θ`. -/
theorem iidScoreVec_eq_sum {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {m : ℕ} {x : Fin m → 𝒳}
    {θ : EuclideanSpace ℝ ι} (hdiff : ∀ i : Fin m, DifferentiableAt ℝ (singleLogLik f (x i)) θ) :
    iidScoreVec f x θ = ∑ i : Fin m, singleScoreVec f (x i) θ := by
  let _ : Fintype ι := Fintype.ofFinite ι; ext k
  simp [iidScoreVec_ofLp, iidLogLik_def f x ▸ fderiv_fun_sum fun i _ ↦ hdiff i]

/-- At any unconstrained local maximum `θ` of `iidLogLik f x`, `iidScoreVec f x θ = 0`. -/
theorem iidScoreVec_eq_zero_of_isLocalMax {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {m : ℕ}
    {x : Fin m → 𝒳} {θ : EuclideanSpace ℝ ι} (hmax : IsLocalMax (iidLogLik f x) θ) :
    iidScoreVec f x θ = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι; ext k; simp [hmax.fderiv_eq_zero]

/-- Quotient formula for `(singleScoreVec f x θ).ofLp j`. -/
theorem singleScoreVec_ofLp_eq_div {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {x : 𝒳}
    {θ : EuclideanSpace ℝ ι} (hpos : 0 < f x θ) (hdiff : DifferentiableAt ℝ (f x) θ) (j : ι) :
    (singleScoreVec f x θ).ofLp j = fderiv ℝ (f x) θ (EuclideanSpace.single j 1) / f x θ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [singleScoreVec_ofLp, singleLogLik_def, (hdiff.hasFDerivAt.log hpos.ne').fderiv,
    smul_apply, smul_eq_mul, inv_mul_eq_div]

end ScoreFirstOrder

section ScoreSecondOrderAndInner

variable {𝒳 ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma clm_apply_eq_sum_single (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (v : EuclideanSpace ℝ ι) :
    L v = ∑ k : ι, v.ofLp k * L (EuclideanSpace.single k 1) := by
  have hv : v = ∑ k : ι, v.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]; simp [map_sum, map_smul]

/-- Inner product of `singleScoreVec f x θ` with `v` equals `fderiv ℝ (singleLogLik f x) θ v`. -/
theorem inner_singleScoreVec_eq_fderiv (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (x : 𝒳)
    (θ v : EuclideanSpace ℝ ι) :
    ⟪singleScoreVec f x θ, v⟫ = fderiv ℝ (singleLogLik f x) θ v := by
  rw [clm_apply_eq_sum_single]; simp [PiLp.inner_apply]

/-- Inner product of `iidScoreVec f x θ` with `v` equals `fderiv ℝ (iidLogLik f x) θ v`. -/
theorem inner_iidScoreVec_eq_fderiv (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) {m : ℕ} (x : Fin m → 𝒳)
    (θ v : EuclideanSpace ℝ ι) :
    ⟪iidScoreVec f x θ, v⟫ = fderiv ℝ (iidLogLik f x) θ v := by
  rw [clm_apply_eq_sum_single]; simp [PiLp.inner_apply]

/-- Sum decomposition of `iidHessianMat` when each `singleLogLik f (x i)` is $C^2$ at `θ`. -/
theorem iidHessianMat_eq_sum {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {m : ℕ} {x : Fin m → 𝒳}
    {θ : EuclideanSpace ℝ ι} (hc2 : ∀ i : Fin m, ContDiffAt ℝ 2 (singleLogLik f (x i)) θ) :
    iidHessianMat f x θ = ∑ i : Fin m, singleHessianMat f (x i) θ := by
  ext k j
  have hev : (fun η ↦ (iidScoreVec f x η).ofLp j) =ᶠ[𝓝 θ]
      fun η ↦ ∑ i : Fin m, fderiv ℝ (singleLogLik f (x i)) η (EuclideanSpace.single j 1) :=
    (eventually_all.mpr fun i ↦ ((hc2 i).eventually (by decide)).mono fun _ h ↦
      h.differentiableAt (by decide)).mono fun _ h ↦ by simp [iidScoreVec_eq_sum h]
  rw [iidHessianMat_apply, hev.fderiv_eq, fderiv_fun_sum fun i _ ↦
    ((hc2 i).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).differentiableAt]
  simp [Matrix.sum_apply, singleScoreVec_ofLp]

/-- Quotient formula for `singleHessianMat f x θ k j` when `0 < f x θ` and `ContDiffAt ℝ 2`. -/
theorem singleHessianMat_apply_eq_sub {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {x : 𝒳}
    {θ : EuclideanSpace ℝ ι} (hpos : 0 < f x θ) (hc2 : ContDiffAt ℝ 2 (f x) θ) (k j : ι) :
    singleHessianMat f x θ k j =
      fderiv ℝ (fun η ↦ fderiv ℝ (f x) η (EuclideanSpace.single j 1)) θ
          (EuclideanSpace.single k 1) / f x θ -
        (fderiv ℝ (f x) θ (EuclideanSpace.single k 1) / f x θ) *
          (fderiv ℝ (f x) θ (EuclideanSpace.single j 1) / f x θ) := by
  have hmul : HasFDerivAt (fun η ↦ fderiv ℝ (f x) η (EuclideanSpace.single j 1) *
      (f x η)⁻¹) _ θ :=
    ((hc2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).differentiableAt.hasFDerivAt
      ).mul ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt θ
      (hc2.differentiableAt (by decide)).hasFDerivAt)
  have hev : (fun η ↦ (singleScoreVec f x η).ofLp j) =ᶠ[𝓝 θ]
      fun η ↦ fderiv ℝ (f x) η (EuclideanSpace.single j 1) * (f x η)⁻¹ := by
    filter_upwards [hc2.continuousAt.eventually (lt_mem_nhds hpos),
      (hc2.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)] with η hp hd
    rw [singleScoreVec_ofLp_eq_div hp hd j, div_eq_mul_inv]
  rw [singleHessianMat_apply, hev.fderiv_eq, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; have hne := hpos.ne'; field_simp [hne]; ring

end ScoreSecondOrderAndInner

section DensityAndFisher

variable {𝒳 ι : Type*} [MeasurableSpace 𝒳]

/-- Measure `ν.withDensity (fun x ↦ ENNReal.ofReal (f x θ))` induced by parametric density `f`. -/
def parametricDensityMeasure (ν : Measure 𝒳) (f : 𝒳 → EuclideanSpace ℝ ι → ℝ)
    (θ : EuclideanSpace ℝ ι) : Measure 𝒳 :=
  ν.withDensity fun x ↦ ENNReal.ofReal (f x θ)

theorem parametricDensityMeasure_def (ν : Measure 𝒳) (f : 𝒳 → EuclideanSpace ℝ ι → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    parametricDensityMeasure ν f θ = ν.withDensity fun x ↦ ENNReal.ofReal (f x θ) := by rfl

section FisherMatrix

variable [DecidableEq ι]

/-- Fisher matrix `∫ x, (score k) * (score j) ∂(parametricDensityMeasure ν f θ)`. -/
def densityFisherMatrix (ν : Measure 𝒳) (f : 𝒳 → EuclideanSpace ℝ ι → ℝ)
    (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ := Matrix.of fun k j ↦
  ∫ x, (singleScoreVec f x θ).ofLp k * (singleScoreVec f x θ).ofLp j
    ∂(parametricDensityMeasure ν f θ)

theorem densityFisherMatrix_def (ν : Measure 𝒳) (f : 𝒳 → EuclideanSpace ℝ ι → ℝ)
    (θ : EuclideanSpace ℝ ι) : densityFisherMatrix ν f θ = Matrix.of fun k j ↦ ∫ x,
      (singleScoreVec f x θ).ofLp k * (singleScoreVec f x θ).ofLp j
        ∂(parametricDensityMeasure ν f θ) := by rfl

@[simp, grind =] theorem densityFisherMatrix_apply (ν : Measure 𝒳)
    (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) (k j : ι) :
    densityFisherMatrix ν f θ k j = ∫ x, (singleScoreVec f x θ).ofLp k *
      (singleScoreVec f x θ).ofLp j ∂(parametricDensityMeasure ν f θ) := by rfl

/-- The Fisher information matrix `densityFisherMatrix ν f θ` is symmetric. -/
theorem isSymm_densityFisherMatrix (ν : Measure 𝒳) (f : 𝒳 → EuclideanSpace ℝ ι → ℝ)
    (θ : EuclideanSpace ℝ ι) : (densityFisherMatrix ν f θ).IsSymm := by
  ext k j; simp only [Matrix.transpose_apply, densityFisherMatrix_apply, mul_comm]

end FisherMatrix

end DensityAndFisher

/-! ### 2. Cramér–Lehmann Regularity Conditions and Consequences -/

section CramerRegularity

variable {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι] [DecidableEq ι]

/-- **Cramér–Lehmann regularity** of `f` w.r.t. `ν` on open `U ∋ θ₀` and measurable `S`: positive
normalized densities on `S`, $C^2$ log-likelihoods on `U`, measurable scores/Hessians, centered
$L^2(P₀)$ score, Bartlett identity with `I₀.PosDef`, and local integrable Lipschitz Hessian. -/
def IsCramerRegularDensity (ν : Measure 𝒳) (U : Set (EuclideanSpace ℝ ι)) (S : Set 𝒳)
    (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (θ₀ : EuclideanSpace ℝ ι) : Prop :=
  IsOpen U ∧ θ₀ ∈ U ∧ MeasurableSet S ∧ (∀ θ ∈ U, Measurable (fun x ↦ f x θ) ∧
    (∀ x ∈ S, 0 < f x θ) ∧ (∀ x ∉ S, f x θ = 0) ∧ ∫ x, f x θ ∂ν = 1) ∧
    (∀ x ∈ S, ContDiffOn ℝ 2 (singleLogLik f x) U) ∧ (∀ θ ∈ U,
      (∀ k : ι, Measurable (fun x ↦ (singleScoreVec f x θ).ofLp k)) ∧
      (∀ k j : ι, Measurable (fun x ↦ singleHessianMat f x θ k j))) ∧
    (∀ k : ι, MemLp (fun x ↦ (singleScoreVec f x θ₀).ofLp k) 2 (parametricDensityMeasure ν f θ₀) ∧
      ∫ x, (singleScoreVec f x θ₀).ofLp k ∂(parametricDensityMeasure ν f θ₀) = 0) ∧
    ((∀ k j : ι, Integrable (fun x ↦ singleHessianMat f x θ₀ k j)
      (parametricDensityMeasure ν f θ₀) ∧ densityFisherMatrix ν f θ₀ k j =
        -∫ x, singleHessianMat f x θ₀ k j ∂(parametricDensityMeasure ν f θ₀)) ∧
      (densityFisherMatrix ν f θ₀).PosDef) ∧
    (∃ r₀ > 0, Metric.closedBall θ₀ r₀ ⊆ U ∧ ∃ M : 𝒳 → ℝ, Measurable M ∧
      Integrable M (parametricDensityMeasure ν f θ₀) ∧ (∀ x, 0 ≤ M x) ∧ ∀ x ∈ S,
      ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ k j : ι,
        |singleHessianMat f x θ k j - singleHessianMat f x θ₀ k j| ≤ M x * ‖θ - θ₀‖)

theorem isCramerRegularDensity_def (ν : Measure 𝒳) (U : Set (EuclideanSpace ℝ ι)) (S : Set 𝒳)
    (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (θ₀ : EuclideanSpace ℝ ι) :
    IsCramerRegularDensity ν U S f θ₀ ↔ IsOpen U ∧ θ₀ ∈ U ∧ MeasurableSet S ∧
      (∀ θ ∈ U, Measurable (fun x ↦ f x θ) ∧ (∀ x ∈ S, 0 < f x θ) ∧ (∀ x ∉ S, f x θ = 0) ∧
        ∫ x, f x θ ∂ν = 1) ∧ (∀ x ∈ S, ContDiffOn ℝ 2 (singleLogLik f x) U) ∧ (∀ θ ∈ U,
        (∀ k : ι, Measurable (fun x ↦ (singleScoreVec f x θ).ofLp k)) ∧
        (∀ k j : ι, Measurable (fun x ↦ singleHessianMat f x θ k j))) ∧
      (∀ k : ι, MemLp (fun x ↦ (singleScoreVec f x θ₀).ofLp k) 2 (parametricDensityMeasure ν f θ₀)
        ∧ ∫ x, (singleScoreVec f x θ₀).ofLp k ∂(parametricDensityMeasure ν f θ₀) = 0) ∧
      ((∀ k j : ι, Integrable (fun x ↦ singleHessianMat f x θ₀ k j)
        (parametricDensityMeasure ν f θ₀) ∧ densityFisherMatrix ν f θ₀ k j =
          -∫ x, singleHessianMat f x θ₀ k j ∂(parametricDensityMeasure ν f θ₀)) ∧
        (densityFisherMatrix ν f θ₀).PosDef) ∧
      (∃ r₀ > 0, Metric.closedBall θ₀ r₀ ⊆ U ∧ ∃ M : 𝒳 → ℝ, Measurable M ∧
        Integrable M (parametricDensityMeasure ν f θ₀) ∧ (∀ x, 0 ≤ M x) ∧ ∀ x ∈ S,
        ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ k j : ι,
          |singleHessianMat f x θ k j - singleHessianMat f x θ₀ k j| ≤ M x * ‖θ - θ₀‖) := Iff.rfl

@[simp, grind =] theorem isCramerRegularDensity_iff {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} :
    IsCramerRegularDensity ν U S f θ₀ ↔ IsOpen U ∧ θ₀ ∈ U ∧ MeasurableSet S ∧
      (∀ θ ∈ U, Measurable (fun x ↦ f x θ) ∧ (∀ x ∈ S, 0 < f x θ) ∧ (∀ x ∉ S, f x θ = 0) ∧
        ∫ x, f x θ ∂ν = 1) ∧ (∀ x ∈ S, ContDiffOn ℝ 2 (singleLogLik f x) U) ∧ (∀ θ ∈ U,
        (∀ k : ι, Measurable (fun x ↦ (singleScoreVec f x θ).ofLp k)) ∧
        (∀ k j : ι, Measurable (fun x ↦ singleHessianMat f x θ k j))) ∧
      (∀ k : ι, MemLp (fun x ↦ (singleScoreVec f x θ₀).ofLp k) 2 (parametricDensityMeasure ν f θ₀)
        ∧ ∫ x, (singleScoreVec f x θ₀).ofLp k ∂(parametricDensityMeasure ν f θ₀) = 0) ∧
      ((∀ k j : ι, Integrable (fun x ↦ singleHessianMat f x θ₀ k j)
        (parametricDensityMeasure ν f θ₀) ∧ densityFisherMatrix ν f θ₀ k j =
          -∫ x, singleHessianMat f x θ₀ k j ∂(parametricDensityMeasure ν f θ₀)) ∧
        (densityFisherMatrix ν f θ₀).PosDef) ∧
      (∃ r₀ > 0, Metric.closedBall θ₀ r₀ ⊆ U ∧ ∃ M : 𝒳 → ℝ, Measurable M ∧
        Integrable M (parametricDensityMeasure ν f θ₀) ∧ (∀ x, 0 ≤ M x) ∧ ∀ x ∈ S,
        ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ k j : ι,
          |singleHessianMat f x θ k j - singleHessianMat f x θ₀ k j| ≤ M x * ‖θ - θ₀‖) := Iff.rfl

/-- Under `IsCramerRegularDensity`, the Fisher matrix at `θ₀` is positive definite. -/
theorem IsCramerRegularDensity.posDef_densityFisherMatrix {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀) :
    (densityFisherMatrix ν f θ₀).PosDef := hreg.2.2.2.2.2.2.2.1.2

/-- Under `IsCramerRegularDensity`, `parametricDensityMeasure ν f θ` is a probability measure for
every `θ ∈ U`. -/
theorem IsCramerRegularDensity.isProbabilityMeasure_parametricDensityMeasure {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ θ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀) (hθ : θ ∈ U) :
    IsProbabilityMeasure (parametricDensityMeasure ν f θ) := by
  obtain ⟨_, hpos, hzero, hint_eq⟩ := hreg.2.2.2.1 θ hθ
  have hnn : ∀ x, 0 ≤ f x θ :=
    fun x ↦ Classical.byCases (p := x ∈ S) (fun h ↦ (hpos x h).le) fun h ↦ (hzero x h).ge
  have hint : Integrable (fun x ↦ f x θ) ν := by
    by_contra hnot; rw [integral_undef hnot] at hint_eq; norm_num at hint_eq
  exact ⟨by rw [parametricDensityMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
    hint_eq, ENNReal.ofReal_one]⟩

/-- Under `IsCramerRegularDensity`, `parametricDensityMeasure ν f θ` assigns `0` to `Sᶜ`. -/
theorem IsCramerRegularDensity.parametricDensityMeasure_compl_eq_zero {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ θ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀) (hθ : θ ∈ U) :
    parametricDensityMeasure ν f θ Sᶜ = 0 := by
  rw [parametricDensityMeasure_def, withDensity_apply _ hreg.2.2.1.compl,
    setLIntegral_congr_fun hreg.2.2.1.compl fun x hx ↦ by
      rw [(hreg.2.2.2.1 θ hθ).2.2.1 x hx, ENNReal.ofReal_zero], lintegral_zero]

/-- Under `IsCramerRegularDensity`, almost every point under `parametricDensityMeasure ν f θ`
lies in `S`. -/
theorem IsCramerRegularDensity.ae_mem_support {ν : Measure 𝒳} {U : Set (EuclideanSpace ℝ ι)}
    {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {θ₀ θ : EuclideanSpace ℝ ι}
    (hreg : IsCramerRegularDensity ν U S f θ₀) (hθ : θ ∈ U) :
    ∀ᵐ x ∂(parametricDensityMeasure ν f θ), x ∈ S :=
  ae_iff.mpr (hreg.parametricDensityMeasure_compl_eq_zero hθ)

/-- Under `IsCramerRegularDensity`, all observations in a sequence with common law
`parametricDensityMeasure ν f θ₀` lie in `S` almost surely. -/
theorem IsCramerRegularDensity.ae_forall_mem_support_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure 𝒳} {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳}
    {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {θ₀ : EuclideanSpace ℝ ι}
    (hreg : IsCramerRegularDensity ν U S f θ₀) {X : ℕ → Ω → 𝒳}
    (hlaw : ∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, X n ω ∈ S :=
  ae_all_iff.mpr fun n ↦ ae_iff.mpr <| show P (X n ⁻¹' Sᶜ) = 0 by
    rw [← Measure.map_apply_of_aemeasurable (hlaw n).aemeasurable hreg.2.2.1.compl,
      (hlaw n).map_eq]
    exact hreg.parametricDensityMeasure_compl_eq_zero hreg.2.1

/-- Under `IsCramerRegularDensity`, the event `{ω | ∃ n, X n ω ∉ S}` is `P`-null. -/
theorem IsCramerRegularDensity.null_exists_not_mem_support {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure 𝒳} {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳}
    {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {θ₀ : EuclideanSpace ℝ ι}
    (hreg : IsCramerRegularDensity ν U S f θ₀) {X : ℕ → Ω → 𝒳}
    (hlaw : ∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P) :
    P {ω | ∃ n, X n ω ∉ S} = 0 := by
  simpa only [not_forall] using ae_iff.mp (hreg.ae_forall_mem_support_of_hasLaw hlaw)

/-- Under `IsCramerRegularDensity`, the score covariance matrix equals `densityFisherMatrix`. -/
theorem IsCramerRegularDensity.covariance_singleScoreVec_eq_densityFisherMatrix {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀) (k j : ι) :
    cov[fun x ↦ (singleScoreVec f x θ₀).ofLp k, fun x ↦ (singleScoreVec f x θ₀).ofLp j;
      parametricDensityMeasure ν f θ₀] = densityFisherMatrix ν f θ₀ k j := by
  have := hreg.isProbabilityMeasure_parametricDensityMeasure hreg.2.1
  have hk := hreg.2.2.2.2.2.2.1 k; have hj := hreg.2.2.2.2.2.2.1 j
  rw [covariance_eq_sub hk.1 hj.1, hk.2, hj.2, zero_mul, sub_zero]; rfl

/-- Under `IsCramerRegularDensity`, the Fisher information matrix `I₀` at `θ₀` satisfies uniform
quadratic and operator norm coercivity bounds `lam * ‖d‖ ^ 2 ≤ ⟪d, I₀ d⟫` and
`lam * ‖v‖ ≤ ‖I₀ v‖` for some `lam > 0`. -/
theorem IsCramerRegularDensity.exists_pos_mul_norm_le_fisher {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀) :
    ∃ lam > 0, (∀ d : EuclideanSpace ℝ ι,
        lam * ‖d‖ ^ 2 ≤ ⟪d, (densityFisherMatrix ν f θ₀).toEuclideanLin d⟫) ∧
      ∀ v : EuclideanSpace ℝ ι, lam * ‖v‖ ≤ ‖(densityFisherMatrix ν f θ₀).toEuclideanLin v‖ := by
  let I₀ := densityFisherMatrix ν f θ₀
  have hpos : I₀.PosDef := hreg.posDef_densityFisherMatrix
  have hlam : ∃ lam > 0, ∀ d : EuclideanSpace ℝ ι, lam * ‖d‖ ^ 2 ≤ ⟪d, I₀.toEuclideanLin d⟫ := by
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
    · exact ⟨1, zero_lt_one, fun d ↦ by simp [Subsingleton.elim d 0]⟩
    · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn
        ⟨EuclideanSpace.single i₀ 1, by simp⟩ (Continuous.inner (𝕜 := ℝ) continuous_id
          (Matrix.toEuclideanCLM (𝕜 := ℝ) I₀).continuous).continuousOn
      have hdot : ⟪u₀, I₀.toEuclideanLin u₀⟫ = star u₀.ofLp ⬝ᵥ I₀.mulVec u₀.ofLp := by
        simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
      refine ⟨⟪u₀, I₀.toEuclideanLin u₀⟫, hdot ▸ hpos.dotProduct_mulVec_pos fun h ↦ by
        simp [WithLp.ofLp_injective 2 h] at hu₀_mem, fun d ↦ ?_⟩
      rcases eq_or_ne d 0 with rfl | hd; · simp
      have hne2 : ‖d‖ ≠ 0 := (norm_pos_iff.mpr hd).ne'
      have hmin : ⟪u₀, I₀.toEuclideanLin u₀⟫ ≤ ⟪‖d‖⁻¹ • d, I₀.toEuclideanLin (‖d‖⁻¹ • d)⟫ :=
        hu₀_min (by simp [norm_smul, inv_mul_cancel₀ hne2] : ‖d‖⁻¹ • d ∈ _)
      rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hmin
      exact (mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖d‖)).trans_eq (by field_simp [hne2])
  obtain ⟨lam, hlam_pos, hlam_le⟩ := hlam; refine ⟨lam, hlam_pos, hlam_le, fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv; · simp
  have : 0 < ‖v‖ := norm_pos_iff.mpr hv; nlinarith [(hlam_le v).trans (real_inner_le_norm v _)]

end CramerRegularity

/-! ### 3. Second-Order Taylor Bounds under Local Lipschitz Hessian -/

section TaylorBounds

variable {𝒳 ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma abs_ofLp_le_norm (v : EuclideanSpace ℝ ι) (k : ι) : |v.ofLp k| ≤ ‖v‖ :=
  Real.norm_eq_abs (v.ofLp k) ▸ PiLp.norm_apply_le v k

omit [DecidableEq ι] in
private lemma mem_closedBall_line {θ₀ d : EuclideanSpace ℝ ι} {r₀ t : ℝ} (hd : ‖d‖ ≤ r₀)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : θ₀ + t • d ∈ Metric.closedBall θ₀ r₀ := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg d) ht.2).trans hd

/-- First-order Taylor remainder bound for `singleScoreVec` under local Lipschitz control on
`singleHessianMat`. -/
theorem abs_singleScoreVec_taylor_le {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {θ₀ d : EuclideanSpace ℝ ι} {r₀ M : ℝ} (hsub : Metric.closedBall θ₀ r₀ ⊆ U)
    {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {x : 𝒳} (hc2 : ContDiffOn ℝ 2 (singleLogLik f x) U)
    (hM0 : 0 ≤ M) (hd : ‖d‖ ≤ r₀)
    (hlip : ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ k j : ι,
      |singleHessianMat f x θ k j - singleHessianMat f x θ₀ k j| ≤ M * ‖θ - θ₀‖) (j : ι) :
    |(singleScoreVec f x (θ₀ + d)).ofLp j - (singleScoreVec f x θ₀).ofLp j -
      ∑ k : ι, singleHessianMat f x θ₀ k j * d.ofLp k| ≤ (Fintype.card ι : ℝ) * M * ‖d‖ ^ 2 := by
  let c₀ := ∑ k : ι, singleHessianMat f x θ₀ k j * d.ofLp k
  simpa [c₀, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := (Fintype.card ι : ℝ) * M * ‖d‖ ^ 2)
    (f := fun t : ℝ ↦ (singleScoreVec f x (θ₀ + t • d)).ofLp j -
      (singleScoreVec f x θ₀).ofLp j - t * c₀)
    (f' := fun t ↦ ∑ k : ι,
      (singleHessianMat f x (θ₀ + t • d) k j - singleHessianMat f x θ₀ k j) * d.ofLp k)
    (fun t ht ↦ by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ θ₀ + s • d) t
        (((hc2.contDiffAt (hU.mem_nhds
          (hsub (mem_closedBall_line hd ht)))).hasFDerivAt_fderiv_apply
          le_rfl (EuclideanSpace.single j 1)).differentiableAt.hasFDerivAt)
        (by simpa using ((hasDerivAt_id t).smul_const d).const_add θ₀)
      rw [clm_apply_eq_sum_single] at hc
      refine ((hc.sub_const _).sub (by simpa using (hasDerivAt_id t).mul_const c₀)
        ).hasDerivWithinAt.congr_deriv ?_
      simp only [c₀, singleHessianMat_apply, singleScoreVec_ofLp, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun t ht ↦ by
      have htd : ‖(θ₀ + t • d) - θ₀‖ ≤ ‖d‖ := by
        simpa [norm_smul, Real.norm_of_nonneg ht.1] using
          mul_le_of_le_one_left (norm_nonneg d) ht.2
      rw [Real.norm_eq_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (M * ‖d‖ ^ 2)
        fun k _ ↦ by
          rw [abs_mul, sq, ← mul_assoc]; exact mul_le_mul ((hlip _ (mem_closedBall_line hd ht) k j
            ).trans (mul_le_mul_of_nonneg_left htd hM0)) (abs_ofLp_le_norm d k) (abs_nonneg _)
            (by positivity)).trans_eq (by simp [mul_assoc])))
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- Second-order Taylor remainder bound for `singleLogLik` under local Lipschitz control on
`singleHessianMat`. -/
theorem abs_singleLogLik_taylor_le {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {θ₀ d : EuclideanSpace ℝ ι} {r₀ M : ℝ} (hsub : Metric.closedBall θ₀ r₀ ⊆ U)
    {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {x : 𝒳} (hc2 : ContDiffOn ℝ 2 (singleLogLik f x) U)
    (hM0 : 0 ≤ M) (hd : ‖d‖ ≤ r₀)
    (hlip : ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ k j : ι,
      |singleHessianMat f x θ k j - singleHessianMat f x θ₀ k j| ≤ M * ‖θ - θ₀‖) :
    |singleLogLik f x (θ₀ + d) - singleLogLik f x θ₀ - ⟪singleScoreVec f x θ₀, d⟫ -
      (1 / 2) * ∑ k : ι, ∑ j : ι, singleHessianMat f x θ₀ k j * d.ofLp k * d.ofLp j| ≤
      (Fintype.card ι : ℝ) ^ 2 * M * ‖d‖ ^ 3 := by
  let Q := ∑ k : ι, ∑ j : ι, singleHessianMat f x θ₀ k j * d.ofLp k * d.ofLp j
  let φ' : ℝ → ℝ := fun t ↦ ∑ j : ι, d.ofLp j * ((singleScoreVec f x (θ₀ + t • d)).ofLp j -
    (singleScoreVec f x θ₀).ofLp j - ∑ k : ι, singleHessianMat f x θ₀ k j * (t • d).ofLp k)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := (Fintype.card ι : ℝ) ^ 2 * M * ‖d‖ ^ 3)
    (f := fun t : ℝ ↦ singleLogLik f x (θ₀ + t • d) - singleLogLik f x θ₀ -
      t * ⟪singleScoreVec f x θ₀, d⟫ - (t ^ 2 / 2) * Q) (f' := φ')
    (fun t ht ↦ by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ θ₀ + s • d) t
        ((hc2.contDiffAt (hU.mem_nhds (hsub (mem_closedBall_line hd ht)))).differentiableAt
          (by decide)).hasFDerivAt (by simpa using ((hasDerivAt_id t).smul_const d).const_add θ₀)
      rw [← inner_singleScoreVec_eq_fderiv] at hc
      have heq : ⟪singleScoreVec f x (θ₀ + t • d), d⟫ - ⟪singleScoreVec f x θ₀, d⟫ -
          t * Q = φ' t := by
        have hQ : t * Q = ∑ j : ι, d.ofLp j * ∑ k : ι,
            singleHessianMat f x θ₀ k j * (t * d.ofLp k) := by
          dsimp only [Q]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hQ, φ', PiLp.smul_apply,
          smul_eq_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact heq ▸ (((hc.sub_const _).sub (by simpa using (hasDerivAt_id t).mul_const _)).sub
        (by simpa [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using
          ((hasDerivAt_pow 2 t).div_const 2).mul_const Q)).hasDerivWithinAt)
    (fun t ht ↦ by
      have htd : ‖t • d‖ ≤ ‖d‖ := by
        simpa [norm_smul, Real.norm_of_nonneg ht.1] using
          mul_le_of_le_one_left (norm_nonneg d) ht.2
      rw [Real.norm_eq_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
        (‖d‖ * ((Fintype.card ι : ℝ) * M * ‖d‖ ^ 2)) fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul (abs_ofLp_le_norm d j) ((abs_singleScoreVec_taylor_le hU
            hsub hc2 hM0 (htd.trans hd) hlip j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (norm_nonneg _) htd 2) (by positivity))) (abs_nonneg _) (norm_nonneg d)).trans_eq
          (by simp; ring)))
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  norm_num [Q, Real.norm_eq_abs] at hmvt; exact hmvt

/-- Uniform quadratic expansion remainder bound for `iidLogLik` around `θ₀`. -/
theorem abs_iidLogLik_sub_quad_le {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {θ₀ d : EuclideanSpace ℝ ι} {r₀ δH : ℝ} (hsub : Metric.closedBall θ₀ r₀ ⊆ U)
    {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {m : ℕ} (hm1 : 1 ≤ m) {xm : Fin m → 𝒳}
    (hc2 : ∀ i : Fin m, ContDiffOn ℝ 2 (singleLogLik f (xm i)) U) {M : 𝒳 → ℝ}
    (hM0 : ∀ i, 0 ≤ M (xm i)) (hd : ‖d‖ ≤ r₀)
    (hlip : ∀ i, ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ k j : ι,
      |singleHessianMat f (xm i) θ k j - singleHessianMat f (xm i) θ₀ k j| ≤ M (xm i) * ‖θ - θ₀‖)
    {I₀ : Matrix ι ι ℝ} (hI₀_symm : I₀.IsSymm) (hδH : 0 ≤ δH)
    (hH : ∀ k j : ι, |(∑ i : Fin m, singleHessianMat f (xm i) θ₀ k j) / (m : ℝ) + I₀ k j| ≤ δH) :
    |iidLogLik f xm (θ₀ + d) - iidLogLik f xm θ₀ - ⟪∑ i : Fin m, singleScoreVec f (xm i) θ₀, d⟫ +
        (1 / 2) * (m : ℝ) * ⟪d, I₀.toEuclideanLin d⟫| ≤
      (1 / 2) * (m : ℝ) * (Fintype.card ι : ℝ) ^ 2 * δH * ‖d‖ ^ 2 +
        (∑ i : Fin m, M (xm i)) * (Fintype.card ι : ℝ) ^ 2 * ‖d‖ ^ 3 := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1 : (0 : ℝ) < m).ne'
  let H₀ := ∑ i, ∑ k : ι, ∑ j : ι, singleHessianMat f (xm i) θ₀ k j * d.ofLp k * d.ofLp j
  let L₁ := iidLogLik f xm (θ₀ + d) - iidLogLik f xm θ₀ - ⟪∑ i, singleScoreVec f (xm i) θ₀, d⟫
  have h1 : |L₁ - (1 / 2) * H₀| ≤ (∑ i : Fin m, M (xm i)) * (Fintype.card ι : ℝ) ^ 2 * ‖d‖ ^ 3 :=
    by rw [show L₁ - (1 / 2) * H₀ = ∑ i : Fin m, (singleLogLik f (xm i) (θ₀ + d) -
          singleLogLik f (xm i) θ₀ - ⟪singleScoreVec f (xm i) θ₀, d⟫ - (1 / 2) *
          ∑ k : ι, ∑ j : ι, singleHessianMat f (xm i) θ₀ k j * d.ofLp k * d.ofLp j) by
          simp only [L₁, iidLogLik_apply, H₀, sum_inner, Finset.mul_sum,
            ← Finset.sum_sub_distrib]]
       exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
         abs_singleLogLik_taylor_le hU hsub (hc2 i) (hM0 i) hd (hlip i)).trans_eq <| by
           rw [← Finset.sum_mul, ← Finset.mul_sum]; ring)
  have h2 : |(1 / 2) * H₀ + (1 / 2) * (m : ℝ) * ⟪d, I₀.toEuclideanLin d⟫| ≤
      (1 / 2) * (m : ℝ) * (Fintype.card ι : ℝ) ^ 2 * δH * ‖d‖ ^ 2 := by
    rw [show (1 / 2) * H₀ + (1 / 2) * (m : ℝ) * ⟪d, I₀.toEuclideanLin d⟫ = (1 / 2) * (m : ℝ) *
        ∑ k : ι, ∑ j : ι, ((∑ i : Fin m, singleHessianMat f (xm i) θ₀ k j) / (m : ℝ) + I₀ k j) *
          d.ofLp k * d.ofLp j by
      have hI : ⟪d, I₀.toEuclideanLin d⟫ = ∑ k : ι, ∑ j : ι, I₀ k j * d.ofLp k * d.ofLp j := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [show I₀ k j = I₀ j k from congrFun (congrFun hI₀_symm j) k]; ring
      have hH₀ : H₀ = ∑ k : ι, ∑ j : ι,
          (∑ i : Fin m, singleHessianMat f (xm i) θ₀ k j) * d.ofLp k * d.ofLp j := by
        dsimp only [H₀]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; simp [Finset.sum_mul, mul_assoc]
      rw [hH₀, hI, mul_assoc (1 / 2 : ℝ) (m : ℝ), ← mul_add, mul_assoc (1 / 2 : ℝ) (m : ℝ)]
      refine congrArg ((1 / 2 : ℝ) * ·) ?_; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by field_simp [hm_ne]]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum : |∑ k : ι, ∑ j : ι, ((∑ i : Fin m, singleHessianMat f (xm i) θ₀ k j) / (m : ℝ) +
        I₀ k j) * d.ofLp k * d.ofLp j| ≤ (Fintype.card ι : ℝ) ^ 2 * δH * ‖d‖ ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
        ((Fintype.card ι : ℝ) * (δH * ‖d‖ ^ 2)) fun k _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (δH * ‖d‖ ^ 2) fun j _ ↦ by
          rw [abs_mul, abs_mul, mul_assoc, sq]; exact mul_le_mul (hH k j) (mul_le_mul
            (abs_ofLp_le_norm d k) (abs_ofLp_le_norm d j) (abs_nonneg _) (norm_nonneg d))
            (by positivity) hδH).trans_eq (by simp))).trans_eq (by simp [sq, mul_assoc]))
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  change |L₁ + (1 / 2) * (m : ℝ) * ⟪d, I₀.toEuclideanLin d⟫| ≤ _
  linarith [show |L₁ + (1 / 2) * (m : ℝ) * ⟪d, I₀.toEuclideanLin d⟫| ≤ |L₁ - (1 / 2) * H₀| +
    |(1 / 2) * H₀ + (1 / 2) * (m : ℝ) * ⟪d, I₀.toEuclideanLin d⟫| from
    (congrArg abs (by ring)).trans_le (abs_add_le _ _)]

end TaylorBounds

end ProbabilityTheory

end
