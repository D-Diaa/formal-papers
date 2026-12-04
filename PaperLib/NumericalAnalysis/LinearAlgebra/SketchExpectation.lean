module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Bochner Measure-Theoretic Randomized Matrix Sketch Moments

For general probability and finite measure spaces `(Ω, μ)` and measurable random sketching matrices
`S : Ω → Matrix m q ℝ` whose individual draws `S ω` may be rank-deficient or annihilate a target
matrix `M : Matrix m n ℝ`, this module develops the Bochner expectation calculus for randomized
sketch moments:

1. **Positive-definite sketch second-moment predicate and zero-testing exactness
   (`Matrix.HasPosDefSketchSecondMoment`)**: integrability and positive definiteness of
   `∫ ω, S ω * (S ω)ᵀ ∂μ`, bridges from finitely supported `PMF`s and `Matrix.IsSketchLaw`,
   principal-submatrix inheritance, quadratic expectation identity, almost-everywhere zero-testing
   exactness `(∀ᵐ ω ∂μ, (S ω)ᵀ *ᵥ y = 0) ↔ y = 0`, deterministic range-residual equivalence, and
   strict positivity of active sketch set measures for nonzero vectors and matrices.
2. **Normalized sketch moment `H̄` and system-scaled sketch moment `H(M)`
   (`Matrix.normalizedSketchMoment`, `Matrix.systemSketchMoment`)**: spectral-norm and Loewner
   `0 ≤ · ≤ 1` bounds, unconditional integrability, positive definiteness, and spectral bounds
   `0 < λ_min(H̄) ≤ λ_max(H̄) ≤ 1` for `H̄`; quadratic expectation identity for `H(M)^{1/2} M`,
   compressed quadratic lower bound without `H(M).PosDef`, unconditional kernel and rank
   invariance, surrogate smallest-positive-singular-value lower bound, and a sharp almost-everywhere
   non-annihilation criterion for `H(M).PosDef`.
3. **Orthogonal-kernel attainment, pushforward equivariance, and projector-compressed sketch
   comparison**: attainment of `Matrix.minPosSingularValue` on `(ker A)ᗮ`, subspace comparison for
   `minPosSingularValue`, and pushforward / orthogonal-projector comparison showing
   `σ_min⁺(H(A)^{1/2} A) ≤ σ_min⁺(H(M)^{1/2} M)` under `μ = μ̃.map T` and
   `(S ∘ T)ᵀ * M = S̃ᵀ * (A * P)` whenever `A * P ≠ 0` and `ker A ≤ ker (A * P)`.
4. **Concrete `[Nontrivial]` witnesses on `Fin 2`**: positive, negative, and sharpness witnesses
   exhibiting `HasPosDefSketchSecondMoment μ S` with `M ≠ 0` and non-`PosDef` `H(M)` preserving
   `ker (H(M)^{1/2} M) = ker M` and `0 < (H(M)^{1/2} M).minPosSingularValue`.

## Main declarations

- `Matrix.HasPosDefSketchSecondMoment`, `Matrix.HasPosDefSketchSecondMoment.of_pmf_support_finite`,
  `Matrix.HasPosDefSketchSecondMoment.of_isSketchLaw`,
  `Matrix.HasPosDefSketchSecondMoment.submatrix`.
- `Matrix.transpose_mul_self_transpose_mulVec_eq_zero_iff`,
  `Matrix.HasPosDefSketchSecondMoment.integral_norm_sq_transpose_mulVec`,
  `Matrix.HasPosDefSketchSecondMoment.transpose_mulVec_ae_eq_zero_iff`,
  `Matrix.HasPosDefSketchSecondMoment.measure_transpose_mulVec_ne_zero_pos`,
  `Matrix.HasPosDefSketchSecondMoment.measure_transpose_mul_ne_zero_pos`.
- `Matrix.normalizedSketchMoment`, `Matrix.systemSketchMoment`,
  `Matrix.integrable_normalizedSketchIntegrand`, `Matrix.posSemidef_normalizedSketchMoment`,
  `Matrix.normalizedSketchMoment_le_one`,
  `Matrix.HasPosDefSketchSecondMoment.posDef_normalizedSketchMoment`,
  `Matrix.HasPosDefSketchSecondMoment.minEigenvalue_normalizedSketchMoment_pos`,
  `Matrix.maxEigenvalue_normalizedSketchMoment_le_one`.
- `Matrix.integrable_systemSketchIntegrand_of_finite_range`, `Matrix.posSemidef_systemSketchMoment`,
  `Matrix.norm_sqrt_systemSketchMoment_mul_sq`,
  `Matrix.minEigenvalue_normalizedSketchMoment_div_norm_sq_mul_le`,
  `Matrix.HasPosDefSketchSecondMoment.ker_sqrt_systemSketchMoment_mul`,
  `Matrix.HasPosDefSketchSecondMoment.rank_sqrt_systemSketchMoment_mul`,
  `Matrix.HasPosDefSketchSecondMoment.sqrt_systemSketchMoment_mul_ne_zero_iff`,
  `Matrix.HasPosDefSketchSecondMoment.sq_minPosSingularValue_sqrt_systemSketchMoment_ge`,
  `Matrix.HasPosDefSketchSecondMoment.posDef_systemSketchMoment`.
- `Matrix.exists_unit_mem_orthogonal_ker_norm_eq_minPosSingularValue`,
  `Matrix.minPosSingularValue_le_of_ker_le_of_norm_le`,
  `Matrix.HasPosDefSketchSecondMoment.minPosSingularValue_sqrt_systemSketch_le_of_map`,
  `Matrix.HasPosDefSketchSecondMoment.minPosSingularValue_sqrt_systemSketch_le_mul_proj`.
- `Matrix.exists_hasPosDefSketchSecondMoment_systemSketchMoment_not_posDef_fin_two`,
  `Matrix.exists_hasPosDefSketchSecondMoment_systemSketchMoment_posDef_fin_two`,
  `Matrix.not_hasPosDefSketchSecondMoment_zero_fin_two`.
-/

public section

namespace Matrix

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

/-! ### Internal Bochner-integral, measurability, and quadratic-form helpers -/

private noncomputable def quadFormCLM {m : Type*} [Fintype m] (y : m → ℝ) :
    Matrix m m ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ y ⬝ᵥ (X *ᵥ y)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private noncomputable def transposeCLM {m : Type*} [Fintype m] :
    Matrix m m ℝ →L[ℝ] Matrix m m ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c X ↦ Matrix.transpose_smul c X }

private lemma integral_quadForm {Ω m : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m]
    {μ : Measure Ω} {F : Ω → Matrix m m ℝ} (hF : Integrable F μ) (y : m → ℝ) :
    y ⬝ᵥ ((∫ ω, F ω ∂μ) *ᵥ y) = ∫ ω, y ⬝ᵥ (F ω *ᵥ y) ∂μ :=
  ((quadFormCLM y).integral_comp_comm hF).symm

private lemma integrable_quadForm {Ω m : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m]
    {μ : Measure Ω} {F : Ω → Matrix m m ℝ} (hF : Integrable F μ) (y : m → ℝ) :
    Integrable (fun ω ↦ y ⬝ᵥ (F ω *ᵥ y)) μ :=
  (quadFormCLM y).integrable_comp hF

private lemma posSemidef_smul_mul_transpose {m q : Type*} [Finite m] [Fintype q] {c : ℝ}
    (hc : 0 ≤ c) (A : Matrix m q ℝ) : (c • (A * Aᵀ)).PosSemidef := by
  have hSS : (A * Aᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A
  exact hSS.smul hc

private lemma posSemidef_integral_of_ae {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    [DecidableEq m] {μ : Measure Ω} {F : Ω → Matrix m m ℝ}
    (hpsd : ∀ᵐ ω ∂μ, (F ω).PosSemidef) : (∫ ω, F ω ∂μ).PosSemidef := by
  by_cases hInt : Integrable F μ
  · have hsymm : (∫ ω, F ω ∂μ).IsSymm := by
      have hT : (∫ ω, F ω ∂μ)ᵀ = ∫ ω, (F ω)ᵀ ∂μ := (transposeCLM.integral_comp_comm hInt).symm
      rw [Matrix.IsSymm, hT]
      exact integral_congr_ae (hpsd.mono fun _ hω ↦ hω.isHermitian.isSymm)
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun y ↦ ?_
    rw [star_trivial, integral_quadForm hInt y]
    refine integral_nonneg_of_ae (hpsd.mono fun ω hω ↦ ?_)
    change (0 : ℝ) ≤ y ⬝ᵥ (F ω *ᵥ y)
    simpa only [star_trivial] using hω.dotProduct_mulVec_nonneg y
  · rw [integral_undef hInt]; exact PosSemidef.zero

private lemma quadForm_mul_transpose_eq_norm_sq {m q : Type*} [Fintype m] [DecidableEq m]
    [Fintype q] (A : Matrix m q ℝ) (y : EuclideanSpace ℝ m) :
    y.ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ y.ofLp) = ‖(Aᵀ).toEuclideanLin y‖ ^ 2 := by
  classical
  have h1 : (Aᵀ)ᴴ * (1 : Matrix q q ℝ) * Aᵀ = A * Aᵀ := by
    simp [conjTranspose_eq_transpose_of_trivial]
  have hq := (Aᵀ).inner_toEuclideanLin_toEuclideanLin 1 y
  rw [h1, toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq] at hq
  rw [hq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma l2_opNorm_mul_transpose_self {m q : Type*} [Fintype m] [DecidableEq m]
    [Fintype q] [DecidableEq q] (A : Matrix m q ℝ) : ‖A * Aᵀ‖ = ‖A‖ ^ 2 := by
  have h1 : A * Aᵀ = (Aᵀ)ᴴ * Aᵀ := by simp [conjTranspose_eq_transpose_of_trivial]
  rw [h1, l2_opNorm_conjTranspose_mul_self, ← conjTranspose_eq_transpose_of_trivial,
    l2_opNorm_conjTranspose, sq]

private lemma div_norm_sq_toEuclideanLin_le {q n : Type*} [Fintype q] [Fintype n] [DecidableEq n]
    (B : Matrix q n ℝ) (v : EuclideanSpace ℝ n) :
    ‖B.toEuclideanLin v‖ ^ 2 / ‖B‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rcases eq_or_ne ‖B‖ 0 with h0 | hne
  · simp [h0]
  · rw [div_le_iff₀ (sq_pos_of_ne_zero hne), mul_comm (‖v‖ ^ 2), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.l2_opNorm_mulVec v) 2

private lemma measurable_normalizedSketchMap {m q : Type*} [Fintype m] [Fintype q] [DecidableEq q] :
    Measurable (fun A : Matrix m q ℝ ↦ (‖A‖ ^ 2)⁻¹ • (A * Aᵀ)) :=
  ((continuous_norm.measurable.pow_const 2).inv).smul
    (continuous_id.matrix_mul continuous_id.matrix_transpose).measurable

private lemma measurable_systemSketchMap {m n q : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype q] (M : Matrix m n ℝ) :
    Measurable (fun A : Matrix m q ℝ ↦ (‖Aᵀ * M‖ ^ 2)⁻¹ • (A * Aᵀ)) :=
  (((continuous_norm.comp (continuous_id.matrix_transpose.matrix_mul continuous_const)).measurable
    |>.pow_const 2).inv).smul (continuous_id.matrix_mul continuous_id.matrix_transpose).measurable

private lemma measurable_div_norm_sq_transpose_mul {m n q : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype q] (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    Measurable (fun A : Matrix m q ℝ ↦ ‖(Aᵀ * M).toEuclideanLin v‖ ^ 2 / ‖Aᵀ * M‖ ^ 2) := by
  have hM : Continuous (fun A : Matrix m q ℝ ↦ Aᵀ * M) :=
    continuous_id.matrix_transpose.matrix_mul continuous_const
  let L : Matrix q n ℝ →ₗ[ℝ] EuclideanSpace ℝ q :=
    { toFun := fun B ↦ B.toEuclideanLin v
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  exact ((continuous_norm.comp (L.toContinuousLinearMap.continuous.comp hM)).measurable.pow_const 2)
    |>.div ((continuous_norm.comp hM).measurable.pow_const 2)

/-! ### Positive-definite sketch second-moment assumption and zero-testing exactness -/

section SketchSecondMoment

variable {Ω m q : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m] [Fintype q]

/-- A random sketching matrix `S : Ω → Matrix m q ℝ` on `(Ω, μ)` has a *positive-definite second
moment* if `S` is a.e. strongly measurable, `ω ↦ S ω * (S ω)ᵀ` is Bochner integrable, and
`∫ ω, S ω * (S ω)ᵀ ∂μ` is positive definite. -/
structure HasPosDefSketchSecondMoment (μ : Measure Ω) (S : Ω → Matrix m q ℝ) : Prop where
  /-- The random sketching matrix `S` is a.e. strongly measurable with respect to `μ`. -/
  aestronglyMeasurable : AEStronglyMeasurable S μ
  /-- The outer-product matrix `ω ↦ S ω * (S ω)ᵀ` is Bochner integrable under `μ`. -/
  integrable_mul_transpose : Integrable (fun ω ↦ S ω * (S ω)ᵀ) μ
  /-- The second-moment matrix `∫ ω, S ω * (S ω)ᵀ ∂μ` is positive definite. -/
  posDef_secondMoment : (∫ ω, S ω * (S ω)ᵀ ∂μ).PosDef

/-- Definitional expansion of `Matrix.HasPosDefSketchSecondMoment`. -/
theorem hasPosDefSketchSecondMoment_def (μ : Measure Ω) (S : Ω → Matrix m q ℝ) :
    HasPosDefSketchSecondMoment μ S ↔
      AEStronglyMeasurable S μ ∧ Integrable (fun ω ↦ S ω * (S ω)ᵀ) μ ∧
      (∫ ω, S ω * (S ω)ᵀ ∂μ).PosDef :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Characterization of `Matrix.HasPosDefSketchSecondMoment` by measurability, integrability,
and positive definiteness of the second moment. -/
@[simp]
theorem hasPosDefSketchSecondMoment_iff {μ : Measure Ω} {S : Ω → Matrix m q ℝ} :
    HasPosDefSketchSecondMoment μ S ↔
      AEStronglyMeasurable S μ ∧ Integrable (fun ω ↦ S ω * (S ω)ᵀ) μ ∧
      (∫ ω, S ω * (S ω)ᵀ ∂μ).PosDef :=
  hasPosDefSketchSecondMoment_def μ S

/-- A finitely supported `PMF` on `Matrix m q ℝ` with positive-definite weighted second-moment sum
induces `HasPosDefSketchSecondMoment D.toMeasure id`. -/
theorem HasPosDefSketchSecondMoment.of_pmf_support_finite {D : PMF (Matrix m q ℝ)}
    (hfin : D.support.Finite)
    (hpd : (∑ S ∈ hfin.toFinset, (D S).toReal • (S * Sᵀ)).PosDef) :
    HasPosDefSketchSecondMoment D.toMeasure id where
  aestronglyMeasurable := by classical exact measurable_id.aestronglyMeasurable
  integrable_mul_transpose := D.integrable_toMeasure_of_support_finite hfin _
  posDef_secondMoment := by
    change (∫ S : Matrix m q ℝ, S * Sᵀ ∂D.toMeasure).PosDef
    rwa [D.integral_toMeasure_eq_sum_of_support_finite hfin (fun S : Matrix m q ℝ ↦ S * Sᵀ)]

/-- Every admissible finite-support sketch law `A.IsSketchLaw D` satisfies
`HasPosDefSketchSecondMoment D.toMeasure id`. -/
theorem HasPosDefSketchSecondMoment.of_isSketchLaw [DecidableEq q] {n : Type*} {A : Matrix m n ℝ}
    {D : PMF (Matrix m q ℝ)} (hD : A.IsSketchLaw D) :
    HasPosDefSketchSecondMoment D.toMeasure id :=
  HasPosDefSketchSecondMoment.of_pmf_support_finite hD.support_finite hD.posDef_weighted_sum

/-- If `m` is nonempty and `S` has positive-definite sketch second moment, then `q` is nonempty. -/
theorem HasPosDefSketchSecondMoment.nonempty_col [Nonempty m] {μ : Measure Ω}
    {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S) : Nonempty q := by
  by_contra hq
  have : IsEmpty q := not_nonempty_iff.mp hq
  have hzero : (fun ω ↦ S ω * (S ω)ᵀ) = fun _ ↦ 0 := by ext ω i j; simp [Matrix.mul_apply]
  have hpd := hS.posDef_secondMoment
  rw [hzero, integral_zero] at hpd
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hdiag : (0 : ℝ) < (0 : Matrix m m ℝ) i₀ i₀ := hpd.diag_pos
  simp at hdiag

/-- Extracting a subset of rows along an injection `f : m' → m` preserves
`HasPosDefSketchSecondMoment`. -/
theorem HasPosDefSketchSecondMoment.submatrix {m' : Type*} [Fintype m'] [DecidableEq m']
    {μ : Measure Ω} {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S)
    {f : m' → m} (hf : Function.Injective f) :
    HasPosDefSketchSecondMoment μ (fun ω ↦ (S ω).submatrix f id) := by
  classical
  let Lrow : Matrix m q ℝ →L[ℝ] Matrix m' q ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X.submatrix f id
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp }
  let Lsq : Matrix m m ℝ →L[ℝ] Matrix m' m' ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X.submatrix f f
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp }
  have hprod : (fun ω ↦ (S ω).submatrix f id * ((S ω).submatrix f id)ᵀ) =
      fun ω ↦ Lsq (S ω * (S ω)ᵀ) := by ext ω i j; simp [Lsq, Matrix.mul_apply]
  refine ⟨Lrow.continuous.comp_aestronglyMeasurable hS.aestronglyMeasurable, ?_, ?_⟩
  · rw [hprod]; exact Lsq.integrable_comp hS.integrable_mul_transpose
  · rw [hprod, Lsq.integral_comp_comm hS.integrable_mul_transpose]
    exact hS.posDef_secondMoment.submatrix hf

/-- Under `HasPosDefSketchSecondMoment μ S`, `ω ↦ ‖((S ω)ᵀ).toEuclideanLin y‖ ^ 2` is Bochner
integrable for every `y : EuclideanSpace ℝ m`. -/
theorem HasPosDefSketchSecondMoment.integrable_norm_sq_transpose_mulVec {μ : Measure Ω}
    {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S) (y : EuclideanSpace ℝ m) :
    Integrable (fun ω ↦ ‖((S ω)ᵀ).toEuclideanLin y‖ ^ 2) μ := by
  rw [show (fun ω ↦ ‖((S ω)ᵀ).toEuclideanLin y‖ ^ 2) =
      fun ω ↦ y.ofLp ⬝ᵥ ((S ω * (S ω)ᵀ) *ᵥ y.ofLp) from
    funext fun ω ↦ (quadForm_mul_transpose_eq_norm_sq (S ω) y).symm]
  exact integrable_quadForm hS.integrable_mul_transpose y.ofLp

/-- **Second-moment quadratic expectation identity**: under `HasPosDefSketchSecondMoment μ S`,
`∫ ω, ‖((S ω)ᵀ).toEuclideanLin y‖ ^ 2 ∂μ = y.ofLp ⬝ᵥ ((∫ ω, S ω * (S ω)ᵀ ∂μ) *ᵥ y.ofLp)`. -/
theorem HasPosDefSketchSecondMoment.integral_norm_sq_transpose_mulVec {μ : Measure Ω}
    {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S) (y : EuclideanSpace ℝ m) :
    ∫ ω, ‖((S ω)ᵀ).toEuclideanLin y‖ ^ 2 ∂μ =
      y.ofLp ⬝ᵥ ((∫ ω, S ω * (S ω)ᵀ ∂μ) *ᵥ y.ofLp) := by
  rw [show (fun ω ↦ ‖((S ω)ᵀ).toEuclideanLin y‖ ^ 2) =
      fun ω ↦ y.ofLp ⬝ᵥ ((S ω * (S ω)ᵀ) *ᵥ y.ofLp) from
    funext fun ω ↦ (quadForm_mul_transpose_eq_norm_sq (S ω) y).symm,
    integral_quadForm hS.integrable_mul_transpose y.ofLp]

/-- **Almost-everywhere zero-testing exactness**: under `HasPosDefSketchSecondMoment μ S`,
`(S ω)ᵀ *ᵥ y = 0` for `μ`-a.e. `ω` if and only if `y = 0`. -/
theorem HasPosDefSketchSecondMoment.transpose_mulVec_ae_eq_zero_iff {μ : Measure Ω}
    {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S) (y : m → ℝ) :
    (∀ᵐ ω ∂μ, (S ω)ᵀ *ᵥ y = 0) ↔ y = 0 := by
  constructor
  · intro hae
    by_contra hy
    set ye : EuclideanSpace ℝ m := WithLp.toLp 2 y
    have hzero : ∫ ω, ‖((S ω)ᵀ).toEuclideanLin ye‖ ^ 2 ∂μ = 0 := by
      have hae0 : (fun ω ↦ ‖((S ω)ᵀ).toEuclideanLin ye‖ ^ 2) =ᵐ[μ] fun _ ↦ 0 :=
        hae.mono fun ω hω ↦ by
          have hlin : ((S ω)ᵀ).toEuclideanLin ye = 0 :=
            WithLp.ofLp_injective 2 (by simpa [ye] using hω)
          simp [hlin]
      rw [integral_congr_ae hae0, integral_zero]
    rw [hS.integral_norm_sq_transpose_mulVec ye] at hzero
    have hpos : (0 : ℝ) < y ⬝ᵥ ((∫ ω, S ω * (S ω)ᵀ ∂μ) *ᵥ y) := by
      simpa only [star_trivial] using hS.posDef_secondMoment.dotProduct_mulVec_pos hy
    exact hpos.ne' hzero
  · rintro rfl; exact Filter.Eventually.of_forall fun _ ↦ Matrix.mulVec_zero _

/-- Euclidean-space form of almost-everywhere zero-testing exactness:
`(∀ᵐ ω ∂μ, ((S ω)ᵀ).toEuclideanLin y = 0) ↔ y = 0`. -/
theorem HasPosDefSketchSecondMoment.toEuclideanLin_transpose_ae_eq_zero_iff {μ : Measure Ω}
    {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S) (y : EuclideanSpace ℝ m) :
    (∀ᵐ ω ∂μ, ((S ω)ᵀ).toEuclideanLin y = 0) ↔ y = 0 := by
  have heq : (∀ᵐ ω ∂μ, ((S ω)ᵀ).toEuclideanLin y = 0) ↔ ∀ᵐ ω ∂μ, (S ω)ᵀ *ᵥ y.ofLp = 0 :=
    ⟨fun h ↦ h.mono fun _ hω ↦ by simpa using congr_arg WithLp.ofLp hω,
      fun h ↦ h.mono fun _ hω ↦ WithLp.ofLp_injective 2 (by simpa using hω)⟩
  rw [heq, hS.transpose_mulVec_ae_eq_zero_iff y.ofLp]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ by simp [h]⟩

/-- **Active sketch set positive measure (vectors)**: under `HasPosDefSketchSecondMoment μ S`,
every nonzero `y : m → ℝ` has `0 < μ {ω | (S ω)ᵀ *ᵥ y ≠ 0}`. -/
theorem HasPosDefSketchSecondMoment.measure_transpose_mulVec_ne_zero_pos {μ : Measure Ω}
    {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S) {y : m → ℝ} (hy : y ≠ 0) :
    0 < μ {ω | (S ω)ᵀ *ᵥ y ≠ 0} := by
  by_contra hle
  have hae : ∀ᵐ ω ∂μ, (S ω)ᵀ *ᵥ y = 0 := by
    rw [ae_iff]; simpa only [not_not] using nonpos_iff_eq_zero.mp (not_lt.mp hle)
  exact hy ((hS.transpose_mulVec_ae_eq_zero_iff y).mp hae)

/-- Under `HasPosDefSketchSecondMoment μ S`, every nonzero `y : m → ℝ` admits some realization `ω`
with `(S ω)ᵀ *ᵥ y ≠ 0`. -/
theorem HasPosDefSketchSecondMoment.exists_transpose_mulVec_ne_zero {μ : Measure Ω}
    {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S) {y : m → ℝ} (hy : y ≠ 0) :
    ∃ ω, (S ω)ᵀ *ᵥ y ≠ 0 := by
  by_contra hemp
  have heq : {ω | (S ω)ᵀ *ᵥ y ≠ 0} = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
  have hpos := hS.measure_transpose_mulVec_ne_zero_pos hy
  simp [heq] at hpos

/-- **Active sketch set positive measure (matrices)**: under `HasPosDefSketchSecondMoment μ S`,
every nonzero matrix `M : Matrix m n ℝ` has `0 < μ {ω | (S ω)ᵀ * M ≠ 0}`. -/
theorem HasPosDefSketchSecondMoment.measure_transpose_mul_ne_zero_pos {n : Type*} {μ : Measure Ω}
    {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S) {M : Matrix m n ℝ} (hM : M ≠ 0) :
    0 < μ {ω | (S ω)ᵀ * M ≠ 0} := by
  have hex : ∃ i j, M i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hM (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  let y : m → ℝ := fun i ↦ M i j₀
  have hsub : {ω | (S ω)ᵀ *ᵥ y ≠ 0} ⊆ {ω | (S ω)ᵀ * M ≠ 0} := fun ω hω hzero ↦ hω <| by
    ext k
    have hk : ((S ω)ᵀ * M) k j₀ = 0 := by simp [hzero]
    simpa [y, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hk
  exact (hS.measure_transpose_mulVec_ne_zero_pos (fun h0 ↦ hij (congr_fun h0 i₀))).trans_le
    (measure_mono hsub)

/-- Under `HasPosDefSketchSecondMoment μ S`, every nonzero matrix `M : Matrix m n ℝ` admits some
realization `ω` with `(S ω)ᵀ * M ≠ 0`. -/
theorem HasPosDefSketchSecondMoment.exists_transpose_mul_ne_zero {n : Type*} {μ : Measure Ω}
    {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S) {M : Matrix m n ℝ} (hM : M ≠ 0) :
    ∃ ω, (S ω)ᵀ * M ≠ 0 := by
  by_contra hemp
  have heq : {ω | (S ω)ᵀ * M ≠ 0} = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
  have hpos := hS.measure_transpose_mul_ne_zero_pos hM
  simp [heq] at hpos

private lemma posDef_weighted_outer_integral {μ : Measure Ω} {S : Ω → Matrix m q ℝ}
    (hS : HasPosDefSketchSecondMoment μ S) {w : Ω → ℝ} (hw_nonneg : ∀ ω, 0 ≤ w ω)
    (hInt : Integrable (fun ω ↦ w ω • (S ω * (S ω)ᵀ)) μ)
    (hw_pos : ∀ᵐ ω ∂μ, S ω ≠ 0 → 0 < w ω) :
    (∫ ω, w ω • (S ω * (S ω)ᵀ) ∂μ).PosDef := by
  have hpsd : (∫ ω, w ω • (S ω * (S ω)ᵀ) ∂μ).PosSemidef :=
    posSemidef_integral_of_ae (Filter.Eventually.of_forall fun ω ↦
      posSemidef_smul_mul_transpose (hw_nonneg ω) (S ω))
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun y hy ↦ ?_
  rw [star_trivial, integral_quadForm hInt y]
  set g : Ω → ℝ := fun ω ↦ y ⬝ᵥ ((w ω • (S ω * (S ω)ᵀ)) *ᵥ y)
  have hg_nonneg : 0 ≤ g := fun ω ↦ by
    change (0 : ℝ) ≤ y ⬝ᵥ ((w ω • (S ω * (S ω)ᵀ)) *ᵥ y)
    simpa only [star_trivial] using
      (posSemidef_smul_mul_transpose (hw_nonneg ω) (S ω)).dotProduct_mulVec_nonneg y
  refine lt_of_le_of_ne (integral_nonneg hg_nonneg) fun hzero ↦ ?_
  have hae0 : g =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nonneg (integrable_quadForm hInt y)).mp hzero.symm
  have hae_vec : ∀ᵐ ω ∂μ, (S ω)ᵀ *ᵥ y = 0 := by
    filter_upwards [hae0, hw_pos] with ω hω hwp
    by_contra hne
    have hS_ne : S ω ≠ 0 := fun hS0 ↦ hne (by simp [hS0])
    set ye : EuclideanSpace ℝ m := WithLp.toLp 2 y
    have hlin_ne : ((S ω)ᵀ).toEuclideanLin ye ≠ 0 := fun h0 ↦
      hne (by simpa [ye] using congr_arg WithLp.ofLp h0)
    have hquad : g ω = w ω * ‖((S ω)ᵀ).toEuclideanLin ye‖ ^ 2 := by
      simp only [g, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [quadForm_mul_transpose_eq_norm_sq (S ω) ye]
    exact (hquad ▸ mul_pos (hwp hS_ne) (pow_pos (norm_pos_iff.mpr hlin_ne) 2)).ne' hω
  exact hy ((hS.transpose_mulVec_ae_eq_zero_iff y).mp hae_vec)

end SketchSecondMoment

/-- **Deterministic range-residual equivalence**: for `M : Matrix m n ℝ`, `S : Matrix m q ℝ`, and
`u : n → ℝ`, `Mᵀ *ᵥ (S *ᵥ (Sᵀ *ᵥ (M *ᵥ u))) = 0 ↔ Sᵀ *ᵥ (M *ᵥ u) = 0`. -/
theorem transpose_mul_self_transpose_mulVec_eq_zero_iff {m n q : Type*} [Fintype m] [Fintype n]
    [Fintype q] (M : Matrix m n ℝ) (S : Matrix m q ℝ) (u : n → ℝ) :
    Mᵀ *ᵥ (S *ᵥ (Sᵀ *ᵥ (M *ᵥ u))) = 0 ↔ Sᵀ *ᵥ (M *ᵥ u) = 0 := by
  constructor
  · intro h
    have hdot : (Sᵀ *ᵥ (M *ᵥ u)) ⬝ᵥ (Sᵀ *ᵥ (M *ᵥ u)) = 0 := by
      calc (Sᵀ *ᵥ (M *ᵥ u)) ⬝ᵥ (Sᵀ *ᵥ (M *ᵥ u))
          = ((M *ᵥ u) ᵥ* S) ⬝ᵥ (Sᵀ *ᵥ (M *ᵥ u)) := by rw [Matrix.mulVec_transpose]
        _ = (M *ᵥ u) ⬝ᵥ (S *ᵥ (Sᵀ *ᵥ (M *ᵥ u))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = (u ᵥ* Mᵀ) ⬝ᵥ (S *ᵥ (Sᵀ *ᵥ (M *ᵥ u))) := by rw [← Matrix.vecMul_transpose]
        _ = u ⬝ᵥ (Mᵀ *ᵥ (S *ᵥ (Sᵀ *ᵥ (M *ᵥ u)))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = 0 := by rw [h, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot
  · intro h; simp [h]

/-! ### Normalized sketch moment `H̄` and system-scaled sketch moment `H(M)` -/

section NormalizedMoment

variable {Ω m q : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m] [Fintype q] [DecidableEq q]

/-- The *normalized sketch moment operator*
$\bar{H} = \int_\Omega \|S(\omega)\|_2^{-2} S(\omega) S(\omega)^\top \, d\mu(\omega)$
(with totalized `0⁻¹ • 0 = 0`). -/
noncomputable def normalizedSketchMoment (μ : Measure Ω) (S : Ω → Matrix m q ℝ) : Matrix m m ℝ :=
  ∫ ω, (‖S ω‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ) ∂μ

/-- Definitional expansion of `Matrix.normalizedSketchMoment`. -/
theorem normalizedSketchMoment_def (μ : Measure Ω) (S : Ω → Matrix m q ℝ) :
    normalizedSketchMoment μ S = ∫ ω, (‖S ω‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ) ∂μ := by rfl

/-- Pointwise spectral-norm bound: `‖(‖A‖ ^ 2)⁻¹ • (A * Aᵀ)‖ ≤ 1` for every `A : Matrix m q ℝ`. -/
theorem norm_inv_sq_smul_mul_transpose_le_one (A : Matrix m q ℝ) :
    ‖(‖A‖ ^ 2)⁻¹ • (A * Aᵀ)‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), l2_opNorm_mul_transpose_self]
  rcases eq_or_ne ‖A‖ 0 with h0 | hne
  · simp [h0]
  · simp [inv_mul_cancel₀ (pow_ne_zero 2 hne)]

/-- Pointwise Loewner upper bound: `(‖A‖ ^ 2)⁻¹ • (A * Aᵀ) ≤ 1` for every `A : Matrix m q ℝ`. -/
theorem inv_sq_smul_mul_transpose_le_one (A : Matrix m q ℝ) :
    (‖A‖ ^ 2)⁻¹ • (A * Aᵀ) ≤ 1 := by
  have hpsdA := posSemidef_smul_mul_transpose (inv_nonneg.mpr (sq_nonneg ‖A‖)) A
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one.sub hpsdA.isHermitian) fun y ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
  set ye : EuclideanSpace ℝ m := WithLp.toLp 2 y
  have hyy : y ⬝ᵥ y = ‖ye‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hyy, show y ⬝ᵥ ((A * Aᵀ) *ᵥ y) = ‖(Aᵀ).toEuclideanLin ye‖ ^ 2 from
    quadForm_mul_transpose_eq_norm_sq A ye]
  rcases eq_or_ne ‖A‖ 0 with h0 | hne
  · simp [h0]
  · rw [← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_ne_zero hne), mul_comm (‖ye‖ ^ 2), ← mul_pow]
    have hAT : ‖Aᵀ‖ = ‖A‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    exact pow_le_pow_left₀ (norm_nonneg _) (hAT ▸ (Aᵀ).l2_opNorm_mulVec ye) 2

/-- On any finite measure space, `(‖S ω‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)` is unconditionally Bochner
integrable whenever `AEStronglyMeasurable S μ`. -/
theorem integrable_normalizedSketchIntegrand {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → Matrix m q ℝ} (hS : AEStronglyMeasurable S μ) :
    Integrable (fun ω ↦ (‖S ω‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) μ :=
  (integrable_const (1 : ℝ)).mono'
    (measurable_normalizedSketchMap.comp_aemeasurable hS.aemeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ norm_inv_sq_smul_mul_transpose_le_one (S ω))

/-- `normalizedSketchMoment μ S` is unconditionally positive semidefinite. -/
theorem posSemidef_normalizedSketchMoment (μ : Measure Ω) (S : Ω → Matrix m q ℝ) :
    (normalizedSketchMoment μ S).PosSemidef :=
  posSemidef_integral_of_ae (Filter.Eventually.of_forall fun ω ↦
    posSemidef_smul_mul_transpose (inv_nonneg.mpr (sq_nonneg ‖S ω‖)) (S ω))

/-- `normalizedSketchMoment μ S` is unconditionally symmetric. -/
theorem isSymm_normalizedSketchMoment (μ : Measure Ω) (S : Ω → Matrix m q ℝ) :
    (normalizedSketchMoment μ S).IsSymm :=
  isHermitian_iff_isSymm.mp (posSemidef_normalizedSketchMoment μ S).isHermitian

/-- On any probability space `(Ω, μ)`, `normalizedSketchMoment μ S ≤ 1` in the Loewner order. -/
theorem normalizedSketchMoment_le_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Matrix m q ℝ) : normalizedSketchMoment μ S ≤ 1 := by
  by_cases hInt : Integrable (fun ω ↦ (‖S ω‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) μ
  · rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_one.sub (posSemidef_normalizedSketchMoment μ S).isHermitian) fun y ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
      normalizedSketchMoment_def, integral_quadForm hInt y, sub_nonneg]
    have hle : ∀ ω, y ⬝ᵥ (((‖S ω‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) *ᵥ y) ≤ y ⬝ᵥ y := fun ω ↦ by
      have h2 := PosSemidef.dotProduct_mulVec_nonneg (inv_sq_smul_mul_transpose_le_one (S ω)) y
      rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, sub_nonneg] at h2
    calc ∫ ω, y ⬝ᵥ (((‖S ω‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) *ᵥ y) ∂μ
        ≤ ∫ _ω, (y ⬝ᵥ y) ∂μ :=
          integral_mono (integrable_quadForm hInt y) (integrable_const _) hle
      _ = y ⬝ᵥ y := by simp
  · rw [normalizedSketchMoment_def, integral_undef hInt]; exact PosSemidef.one.nonneg

/-- **Positive definiteness of `normalizedSketchMoment`**: on any finite measure space `(Ω, μ)`,
if `HasPosDefSketchSecondMoment μ S`, then `(normalizedSketchMoment μ S).PosDef`. -/
theorem HasPosDefSketchSecondMoment.posDef_normalizedSketchMoment {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S) :
    (normalizedSketchMoment μ S).PosDef :=
  posDef_weighted_outer_integral hS (fun ω ↦ inv_nonneg.mpr (sq_nonneg ‖S ω‖))
    (integrable_normalizedSketchIntegrand hS.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ hne ↦ inv_pos.mpr (pow_pos (norm_pos_iff.mpr hne) 2))

/-- Under `[IsFiniteMeasure μ]`, `[Nonempty m]`, and `HasPosDefSketchSecondMoment μ S`,
`0 < λ_min(normalizedSketchMoment μ S)`. -/
theorem HasPosDefSketchSecondMoment.minEigenvalue_normalizedSketchMoment_pos [Nonempty m]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Matrix m q ℝ}
    (hS : HasPosDefSketchSecondMoment μ S) :
    0 < (isSymm_normalizedSketchMoment μ S).minEigenvalue :=
  hS.posDef_normalizedSketchMoment.isSymm_minEigenvalue_pos

/-- On any probability space with `[Nonempty m]`, `λ_max(normalizedSketchMoment μ S) ≤ 1`. -/
theorem maxEigenvalue_normalizedSketchMoment_le_one [Nonempty m] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Ω → Matrix m q ℝ) :
    (isSymm_normalizedSketchMoment μ S).maxEigenvalue ≤ 1 := by
  refine (isSymm_normalizedSketchMoment μ S).maxEigenvalue_le_of_forall_le_dotProduct fun y ↦ ?_
  have h2 := PosSemidef.dotProduct_mulVec_nonneg (normalizedSketchMoment_le_one μ S) y
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, sub_nonneg] at h2
  simpa only [one_mul] using h2

/-- On any probability space with `[Nonempty m]`, `λ_min(normalizedSketchMoment μ S) ≤ 1`. -/
theorem minEigenvalue_normalizedSketchMoment_le_one [Nonempty m] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Ω → Matrix m q ℝ) :
    (isSymm_normalizedSketchMoment μ S).minEigenvalue ≤ 1 :=
  (isSymm_normalizedSketchMoment μ S).minEigenvalue_le_maxEigenvalue.trans
    (maxEigenvalue_normalizedSketchMoment_le_one μ S)

end NormalizedMoment

section SystemMoment

variable {Ω m n q : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype q]

/-- The *system-scaled sketch moment operator*
$H(M) = \int_\Omega \|S(\omega)^\top M\|_2^{-2} S(\omega) S(\omega)^\top \, d\mu(\omega)$
(with totalized `0⁻¹ • 0 = 0`). -/
noncomputable def systemSketchMoment (μ : Measure Ω) (S : Ω → Matrix m q ℝ) (M : Matrix m n ℝ) :
    Matrix m m ℝ :=
  ∫ ω, (‖(S ω)ᵀ * M‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ) ∂μ

/-- Definitional expansion of `Matrix.systemSketchMoment`. -/
theorem systemSketchMoment_def (μ : Measure Ω) (S : Ω → Matrix m q ℝ) (M : Matrix m n ℝ) :
    systemSketchMoment μ S M = ∫ ω, (‖(S ω)ᵀ * M‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ) ∂μ := by rfl

/-- Automatic Bochner integrability of the `systemSketchMoment` integrand whenever `S` has finite
range on a finite measure space. -/
theorem integrable_systemSketchIntegrand_of_finite_range {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → Matrix m q ℝ} (hS : AEStronglyMeasurable S μ) (hfin : (Set.range S).Finite)
    (M : Matrix m n ℝ) :
    Integrable (fun ω ↦ (‖(S ω)ᵀ * M‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) μ := by
  classical
  let f : Matrix m q ℝ → ℝ := fun A ↦ ‖(‖Aᵀ * M‖ ^ 2)⁻¹ • (A * Aᵀ)‖
  obtain ⟨C, hC⟩ := (hfin.image f).bddAbove
  refine (integrable_const C).mono'
    ((measurable_systemSketchMap M).comp_aemeasurable hS.aemeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ hC ⟨S ω, ⟨ω, rfl⟩, rfl⟩)

/-- `systemSketchMoment μ S M` is unconditionally positive semidefinite. -/
theorem posSemidef_systemSketchMoment (μ : Measure Ω) (S : Ω → Matrix m q ℝ) (M : Matrix m n ℝ) :
    (systemSketchMoment μ S M).PosSemidef :=
  posSemidef_integral_of_ae (Filter.Eventually.of_forall fun ω ↦
    posSemidef_smul_mul_transpose (inv_nonneg.mpr (sq_nonneg ‖(S ω)ᵀ * M‖)) (S ω))

/-- `systemSketchMoment μ S M` is unconditionally symmetric. -/
theorem isSymm_systemSketchMoment (μ : Measure Ω) (S : Ω → Matrix m q ℝ) (M : Matrix m n ℝ) :
    (systemSketchMoment μ S M).IsSymm :=
  isHermitian_iff_isSymm.mp (posSemidef_systemSketchMoment μ S M).isHermitian

/-- **Quadratic expectation identity for `CFC.sqrt (systemSketchMoment μ S M) * M`**:
`‖(H(M)^{1/2} M) v‖ ^ 2 = ∫ ω, ‖((S ω)ᵀ * M) v‖ ^ 2 / ‖(S ω)ᵀ * M‖ ^ 2 ∂μ`. -/
theorem norm_sqrt_systemSketchMoment_mul_sq {μ : Measure Ω} {S : Ω → Matrix m q ℝ}
    {M : Matrix m n ℝ}
    (hInt : Integrable (fun ω ↦ (‖(S ω)ᵀ * M‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) μ)
    (v : EuclideanSpace ℝ n) :
    ‖(CFC.sqrt (systemSketchMoment μ S M) * M).toEuclideanLin v‖ ^ 2 =
      ∫ ω, ‖((S ω)ᵀ * M).toEuclideanLin v‖ ^ 2 / ‖(S ω)ᵀ * M‖ ^ 2 ∂μ := by
  set H := systemSketchMoment μ S M
  set R := CFC.sqrt H
  set y : EuclideanSpace ℝ m := M.toEuclideanLin v
  have hRR : Rᴴ * R = H := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self H (posSemidef_systemSketchMoment μ S M).nonneg
  have hRM : (R * M).toEuclideanLin v = R.toEuclideanLin y :=
    WithLp.ofLp_injective 2 (by simp [y, Matrix.mulVec_mulVec])
  have hquad : ‖(R * M).toEuclideanLin v‖ ^ 2 = y.ofLp ⬝ᵥ (H *ᵥ y.ofLp) := by
    rw [hRM, ← real_inner_self_eq_norm_sq]
    have hq := R.inner_toEuclideanLin_toEuclideanLin 1 y
    rw [toLpLin_one, LinearMap.id_apply, Matrix.mul_one, hRR] at hq
    rw [hq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  rw [hquad, show H = ∫ ω, (‖(S ω)ᵀ * M‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ) ∂μ from rfl,
    integral_quadForm hInt y.ofLp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadForm_mul_transpose_eq_norm_sq (S ω) y]
  have hSM : ((S ω)ᵀ).toEuclideanLin y = ((S ω)ᵀ * M).toEuclideanLin v :=
    WithLp.ofLp_injective 2 (by simp [y, Matrix.mulVec_mulVec])
  rw [hSM, div_eq_inv_mul]

/-- **Compressed quadratic lower bound (without `H(M).PosDef`)**: for every
`v : EuclideanSpace ℝ n`,
`((isSymm_normalizedSketchMoment μ S).minEigenvalue / ‖M‖ ^ 2) * ‖M v‖ ^ 2 ≤
  ‖(H(M)^{1/2} M) v‖ ^ 2`. -/
theorem minEigenvalue_normalizedSketchMoment_div_norm_sq_mul_le [DecidableEq q] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → Matrix m q ℝ} (hS : AEStronglyMeasurable S μ)
    {M : Matrix m n ℝ}
    (hInt : Integrable (fun ω ↦ (‖(S ω)ᵀ * M‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) μ)
    (v : EuclideanSpace ℝ n) :
    ((isSymm_normalizedSketchMoment μ S).minEigenvalue / ‖M‖ ^ 2) * ‖M.toEuclideanLin v‖ ^ 2 ≤
      ‖(CFC.sqrt (systemSketchMoment μ S M) * M).toEuclideanLin v‖ ^ 2 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hMnorm_pos : 0 < ‖M‖ ^ 2 := pow_pos (norm_pos_iff.mpr hM) 2
    set y : EuclideanSpace ℝ m := M.toEuclideanLin v
    have hnorm_Int := integrable_normalizedSketchIntegrand hS
    have hSM : ∀ ω, ((S ω)ᵀ).toEuclideanLin y = ((S ω)ᵀ * M).toEuclideanLin v := fun ω ↦
      WithLp.ofLp_injective 2 (by simp [y, Matrix.mulVec_mulVec])
    have hRHS_int :
        Integrable (fun ω ↦ ‖((S ω)ᵀ * M).toEuclideanLin v‖ ^ 2 / ‖(S ω)ᵀ * M‖ ^ 2) μ := by
      have heq : (fun ω ↦ ‖((S ω)ᵀ * M).toEuclideanLin v‖ ^ 2 / ‖(S ω)ᵀ * M‖ ^ 2) =
          fun ω ↦ y.ofLp ⬝ᵥ (((‖(S ω)ᵀ * M‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) *ᵥ y.ofLp) := by
        ext ω
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          quadForm_mul_transpose_eq_norm_sq (S ω) y, hSM ω, div_eq_inv_mul]
      rw [heq]; exact integrable_quadForm hInt y.ofLp
    have hpt : ∀ ω, (‖M‖ ^ 2)⁻¹ * (y.ofLp ⬝ᵥ (((‖S ω‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) *ᵥ y.ofLp)) ≤
        ‖((S ω)ᵀ * M).toEuclideanLin v‖ ^ 2 / ‖(S ω)ᵀ * M‖ ^ 2 := fun ω ↦ by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        quadForm_mul_transpose_eq_norm_sq (S ω) y, hSM ω]
      rcases eq_or_ne ((S ω)ᵀ * M) 0 with h0 | hne
      · simp [h0]
      · have hST : ‖(S ω)ᵀ‖ = ‖S ω‖ := by
          rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
        have hden_le : ‖(S ω)ᵀ * M‖ ^ 2 ≤ ‖S ω‖ ^ 2 * ‖M‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (hST ▸ l2_opNorm_mul (S ω)ᵀ M) 2).trans_eq (by ring)
        have hinv : (‖M‖ ^ 2)⁻¹ * (‖S ω‖ ^ 2)⁻¹ ≤ (‖(S ω)ᵀ * M‖ ^ 2)⁻¹ := by
          rw [← mul_inv, mul_comm (‖M‖ ^ 2)]
          exact inv_anti₀ (pow_pos (norm_pos_iff.mpr hne) 2) hden_le
        rw [← mul_assoc, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
    have hray : (isSymm_normalizedSketchMoment μ S).minEigenvalue * ‖y‖ ^ 2 ≤
        y.ofLp ⬝ᵥ (normalizedSketchMoment μ S *ᵥ y.ofLp) := by
      have hyy : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [← hyy]
      exact (isSymm_normalizedSketchMoment μ S).minEigenvalue_mul_dotProduct_le y.ofLp
    calc ((isSymm_normalizedSketchMoment μ S).minEigenvalue / ‖M‖ ^ 2) * ‖y‖ ^ 2
        = (‖M‖ ^ 2)⁻¹ * ((isSymm_normalizedSketchMoment μ S).minEigenvalue * ‖y‖ ^ 2) := by ring
      _ ≤ (‖M‖ ^ 2)⁻¹ * (y.ofLp ⬝ᵥ (normalizedSketchMoment μ S *ᵥ y.ofLp)) :=
          mul_le_mul_of_nonneg_left hray (inv_nonneg.mpr hMnorm_pos.le)
      _ = ∫ ω, (‖M‖ ^ 2)⁻¹ * (y.ofLp ⬝ᵥ (((‖S ω‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) *ᵥ y.ofLp)) ∂μ := by
          rw [normalizedSketchMoment_def, integral_quadForm hnorm_Int y.ofLp, ← integral_const_mul]
      _ ≤ ∫ ω, ‖((S ω)ᵀ * M).toEuclideanLin v‖ ^ 2 / ‖(S ω)ᵀ * M‖ ^ 2 ∂μ :=
          integral_mono ((integrable_quadForm hnorm_Int y.ofLp).const_mul _) hRHS_int hpt
      _ = ‖(CFC.sqrt (systemSketchMoment μ S M) * M).toEuclideanLin v‖ ^ 2 :=
          (norm_sqrt_systemSketchMoment_mul_sq hInt v).symm

/-- **Unconditional kernel invariance**: `ker (H(M)^{1/2} M) = ker M` without `H(M).PosDef`. -/
theorem HasPosDefSketchSecondMoment.ker_sqrt_systemSketchMoment_mul {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S)
    {M : Matrix m n ℝ}
    (hInt : Integrable (fun ω ↦ (‖(S ω)ᵀ * M‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) μ) :
    LinearMap.ker (CFC.sqrt (systemSketchMoment μ S M) * M).toEuclideanLin =
      LinearMap.ker M.toEuclideanLin := by
  classical
  ext v
  simp only [LinearMap.mem_ker]
  constructor
  · intro hv
    rcases eq_or_ne M 0 with rfl | hM
    · simp
    · have : Nonempty m := by
        by_contra hemp; have : IsEmpty m := not_nonempty_iff.mp hemp
        exact hM (Subsingleton.elim _ _)
      have hc_pos : 0 < (isSymm_normalizedSketchMoment μ S).minEigenvalue / ‖M‖ ^ 2 :=
        div_pos hS.minEigenvalue_normalizedSketchMoment_pos (pow_pos (norm_pos_iff.mpr hM) 2)
      have hle := minEigenvalue_normalizedSketchMoment_div_norm_sq_mul_le hS.aestronglyMeasurable
        hInt v
      rw [hv, norm_zero, zero_pow two_ne_zero] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (nonpos_of_mul_nonpos_right hle hc_pos) (sq_nonneg _)))
  · intro hv
    have hcomp : (CFC.sqrt (systemSketchMoment μ S M) * M).toEuclideanLin v =
        (CFC.sqrt (systemSketchMoment μ S M)).toEuclideanLin (M.toEuclideanLin v) :=
      WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
    rw [hcomp, hv, map_zero]

/-- **Unconditional rank invariance**: `(CFC.sqrt (systemSketchMoment μ S M) * M).rank = M.rank`. -/
theorem HasPosDefSketchSecondMoment.rank_sqrt_systemSketchMoment_mul {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S)
    {M : Matrix m n ℝ}
    (hInt : Integrable (fun ω ↦ (‖(S ω)ᵀ * M‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) μ) :
    (CFC.sqrt (systemSketchMoment μ S M) * M).rank = M.rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (CFC.sqrt (systemSketchMoment μ S M) * M).toEuclideanLin
  have h2 := LinearMap.finrank_range_add_finrank_ker M.toEuclideanLin
  rw [hS.ker_sqrt_systemSketchMoment_mul hInt] at h1
  rw [rank_eq_finrank_range_toEuclideanLin, rank_eq_finrank_range_toEuclideanLin]
  omega

/-- `CFC.sqrt (systemSketchMoment μ S M) * M ≠ 0 ↔ M ≠ 0`. -/
theorem HasPosDefSketchSecondMoment.sqrt_systemSketchMoment_mul_ne_zero_iff {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S)
    {M : Matrix m n ℝ}
    (hInt : Integrable (fun ω ↦ (‖(S ω)ᵀ * M‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) μ) :
    CFC.sqrt (systemSketchMoment μ S M) * M ≠ 0 ↔ M ≠ 0 := by
  refine not_iff_not.mpr ?_
  rw [← Matrix.toEuclideanLin.map_eq_zero_iff, ← Matrix.toEuclideanLin.map_eq_zero_iff,
    ← LinearMap.ker_eq_top, ← LinearMap.ker_eq_top, hS.ker_sqrt_systemSketchMoment_mul hInt]

/-- **Surrogate smallest-positive-singular-value lower bound**:
`((isSymm_normalizedSketchMoment μ S).minEigenvalue / ‖M‖ ^ 2) * M.minPosSingularValue ^ 2 ≤
  (CFC.sqrt (systemSketchMoment μ S M) * M).minPosSingularValue ^ 2`. -/
theorem HasPosDefSketchSecondMoment.sq_minPosSingularValue_sqrt_systemSketchMoment_ge
    [DecidableEq q] {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Matrix m q ℝ}
    (hS : HasPosDefSketchSecondMoment μ S) {M : Matrix m n ℝ}
    (hInt : Integrable (fun ω ↦ (‖(S ω)ᵀ * M‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) μ) :
    ((isSymm_normalizedSketchMoment μ S).minEigenvalue / ‖M‖ ^ 2) * M.minPosSingularValue ^ 2 ≤
      (CFC.sqrt (systemSketchMoment μ S M) * M).minPosSingularValue ^ 2 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have : Nonempty m := by
      by_contra hemp; have : IsEmpty m := not_nonempty_iff.mp hemp
      exact hM (Subsingleton.elim _ _)
    let c2 : ℝ := (isSymm_normalizedSketchMoment μ S).minEigenvalue / ‖M‖ ^ 2
    have hc2_pos : 0 < c2 :=
      div_pos hS.minEigenvalue_normalizedSketchMoment_pos (pow_pos (norm_pos_iff.mpr hM) 2)
    let c : ℝ := Real.sqrt c2
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hc2_pos
    have hc_sq : c ^ 2 = c2 := Real.sq_sqrt hc2_pos.le
    have hnorm_le : ∀ v : EuclideanSpace ℝ n,
        ‖M.toEuclideanLin v‖ ≤
          c⁻¹ * ‖(CFC.sqrt (systemSketchMoment μ S M) * M).toEuclideanLin v‖ := fun v ↦ by
      rw [le_inv_mul_iff₀ hc_pos]
      have hsq : c2 * ‖M.toEuclideanLin v‖ ^ 2 ≤
          ‖(CFC.sqrt (systemSketchMoment μ S M) * M).toEuclideanLin v‖ ^ 2 :=
        minEigenvalue_normalizedSketchMoment_div_norm_sq_mul_le hS.aestronglyMeasurable hInt v
      rw [← hc_sq, ← mul_pow] at hsq
      exact (pow_le_pow_iff_left₀ (mul_nonneg hc_pos.le (norm_nonneg _))
        (norm_nonneg _) two_ne_zero).mp hsq
    have hmul : c * M.minPosSingularValue ≤
        (CFC.sqrt (systemSketchMoment μ S M) * M).minPosSingularValue := by
      rw [minPosSingularValue_def, minPosSingularValue_def,
        hS.rank_sqrt_systemSketchMoment_mul hInt]
      exact (le_inv_mul_iff₀ hc_pos).mp
        (LinearMap.singularValues_le_mul_of_norm_apply_le hnorm_le (M.rank - 1))
    calc c2 * M.minPosSingularValue ^ 2
        = (c * M.minPosSingularValue) ^ 2 := by rw [mul_pow, hc_sq]
      _ ≤ (CFC.sqrt (systemSketchMoment μ S M) * M).minPosSingularValue ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hc_pos.le M.minPosSingularValue_nonneg) hmul 2

/-- **Sharp positive-definiteness criterion for `systemSketchMoment`**: if
`HasPosDefSketchSecondMoment μ S`, the integrand is Bochner integrable, and almost every nonzero
sketch realization satisfies `(S ω)ᵀ * M ≠ 0`, then `(systemSketchMoment μ S M).PosDef`. -/
theorem HasPosDefSketchSecondMoment.posDef_systemSketchMoment {μ : Measure Ω}
    {S : Ω → Matrix m q ℝ} (hS : HasPosDefSketchSecondMoment μ S) {M : Matrix m n ℝ}
    (hInt : Integrable (fun ω ↦ (‖(S ω)ᵀ * M‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) μ)
    (hactive : ∀ᵐ ω ∂μ, S ω ≠ 0 → (S ω)ᵀ * M ≠ 0) :
    (systemSketchMoment μ S M).PosDef :=
  posDef_weighted_outer_integral hS (fun ω ↦ inv_nonneg.mpr (sq_nonneg ‖(S ω)ᵀ * M‖)) hInt
    (hactive.mono fun _ hact hne ↦ inv_pos.mpr (pow_pos (norm_pos_iff.mpr (hact hne)) 2))

end SystemMoment

/-! ### Orthogonal-kernel attainment and projector/pushforward sketch comparison -/

section SubspaceAndPushforwardComparison

/-- **Orthogonal-kernel attainment of `Matrix.minPosSingularValue`**: every nonzero matrix
`B : Matrix m n 𝕜` admits a unit vector `v ∈ (LinearMap.ker B.toEuclideanLin)ᗮ` with
`‖B.toEuclideanLin v‖ = B.minPosSingularValue`. -/
theorem exists_unit_mem_orthogonal_ker_norm_eq_minPosSingularValue {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {B : Matrix m n 𝕜} (hB : B ≠ 0) :
    ∃ v : EuclideanSpace 𝕜 n,
      ‖v‖ = 1 ∧ v ∈ (LinearMap.ker B.toEuclideanLin)ᗮ ∧
        ‖B.toEuclideanLin v‖ = B.minPosSingularValue := by
  have hrank_pos : 0 < B.rank := by
    rw [Nat.pos_iff_ne_zero, ne_eq, B.rank_eq_finrank_range_toEuclideanLin,
      Submodule.finrank_eq_zero, LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff]
    exact hB
  have hrank_le : B.rank ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) :=
    B.rank_eq_finrank_range_toEuclideanLin ▸ B.toEuclideanLin.finrank_range_le
  let k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) := ⟨B.rank - 1, by omega⟩
  let v : EuclideanSpace 𝕜 n := B.toEuclideanLin.rightSingularBasis k
  have hv_orth : v ∈ (LinearMap.ker B.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hσ_pos : 0 < B.toEuclideanLin.singularValues k := by
      simpa only [k, ← minPosSingularValue_def] using minPosSingularValue_pos_iff.mpr hB
    have hzero : ⟪w, (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) v⟫_𝕜 = 0 := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.mem_ker.mp hw,
        inner_zero_left]
    rw [B.toEuclideanLin.adjoint_comp_self_rightSingularBasis k, inner_smul_right] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast pow_ne_zero 2 hσ_pos.ne')
  exact ⟨v, B.toEuclideanLin.rightSingularBasis.norm_eq_one k, hv_orth,
    by rw [minPosSingularValue_def]; exact B.toEuclideanLin.norm_apply_rightSingularBasis k⟩

/-- **Subspace comparison for `Matrix.minPosSingularValue`**: if `B ≠ 0`, `ker A ≤ ker B`, and
`‖A x‖ ≤ ‖B x‖` for all `x ∈ (ker B)ᗮ`, then `A.minPosSingularValue ≤ B.minPosSingularValue`. -/
theorem minPosSingularValue_le_of_ker_le_of_norm_le {m₁ m₂ n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq n]
    {A : Matrix m₁ n 𝕜} {B : Matrix m₂ n 𝕜} (hB : B ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ≤ LinearMap.ker B.toEuclideanLin)
    (hle : ∀ x ∈ (LinearMap.ker B.toEuclideanLin)ᗮ,
      ‖A.toEuclideanLin x‖ ≤ ‖B.toEuclideanLin x‖) :
    A.minPosSingularValue ≤ B.minPosSingularValue := by
  obtain ⟨v, hv1, hv_orth, hv_eq⟩ :=
    exists_unit_mem_orthogonal_ker_norm_eq_minPosSingularValue hB
  calc A.minPosSingularValue
      = A.minPosSingularValue * ‖v‖ := by rw [hv1, mul_one]
    _ ≤ ‖A.toEuclideanLin v‖ :=
        A.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker
          (Submodule.orthogonal_le hker hv_orth)
    _ ≤ ‖B.toEuclideanLin v‖ := hle v hv_orth
    _ = B.minPosSingularValue := hv_eq

private lemma norm_sq_proj_eq_inner {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hP_symm : P.IsSymm) (hP_idem : P * P = P) (x : EuclideanSpace ℝ n) :
    ‖P.toEuclideanLin x‖ ^ 2 = ⟪x, P.toEuclideanLin x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  have hPP : Pᴴ * 1 * P = P := by
    rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, hP_symm.eq, hP_idem]
  simpa only [toLpLin_one, LinearMap.id_apply, hPP] using P.inner_toEuclideanLin_toEuclideanLin 1 x

private lemma l2_opNorm_le_one_of_isSymm_idempotent {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP_symm : P.IsSymm) (hP_idem : P * P = P) : ‖P‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; change ‖P.toEuclideanLin x‖ ≤ ‖x‖
  have hcs : ‖P.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ * ‖P.toEuclideanLin x‖ :=
    (norm_sq_proj_eq_inner hP_symm hP_idem x).le.trans (real_inner_le_norm x (P.toEuclideanLin x))
  rcases eq_or_ne ‖P.toEuclideanLin x‖ 0 with h0 | hne
  · rw [h0]; exact norm_nonneg x
  · rw [sq] at hcs
    exact le_of_mul_le_mul_right hcs (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))

private lemma toEuclideanLin_proj_eq_self_of_mem_orthogonal_ker {m n : Type*}
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {P : Matrix n n ℝ}
    (hP_symm : P.IsSymm) (hP_idem : P * P = P)
    {x : EuclideanSpace ℝ n} (hx : x ∈ (LinearMap.ker (A * P).toEuclideanLin)ᗮ) :
    P.toEuclideanLin x = x := by
  have hsub_ker : x - P.toEuclideanLin x ∈ LinearMap.ker (A * P).toEuclideanLin := by
    rw [LinearMap.mem_ker]
    apply WithLp.ofLp_injective 2
    change (A * P) *ᵥ (x.ofLp - P *ᵥ x.ofLp) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc, hP_idem, sub_self]
  have horth := (Submodule.mem_orthogonal _ _).mp hx _ hsub_ker
  have hinner_eq : ⟪x, P.toEuclideanLin x⟫_ℝ = ‖x‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at horth; linarith
  have hdiff : ‖x - P.toEuclideanLin x‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_sq_proj_eq_inner hP_symm hP_idem x, hinner_eq]; ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))).symm

variable {Ω₁ Ω₂ m₁ m₂ n q : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
  [Fintype n] [DecidableEq n] [Fintype q]

/-- **Pushforward and orthogonal-projector sketch comparison**: under
`HasPosDefSketchSecondMoment μ₁ S₁`, pushforward `μ₁.map T`, symmetric idempotent `P` with
`A * P ≠ 0` and `ker A ≤ ker (A * P)`, and `(S₂ (T ω))ᵀ * M = (S₁ ω)ᵀ * (A * P)`,
`(CFC.sqrt (systemSketchMoment μ₁ S₁ A) * A).minPosSingularValue ≤
  (CFC.sqrt (systemSketchMoment (μ₁.map T) S₂ M) * M).minPosSingularValue`. -/
theorem HasPosDefSketchSecondMoment.minPosSingularValue_sqrt_systemSketch_le_of_map
    {μ₁ : Measure Ω₁} [IsFiniteMeasure μ₁] {S₁ : Ω₁ → Matrix m₁ q ℝ}
    (hS₁ : HasPosDefSketchSecondMoment μ₁ S₁)
    {T : Ω₁ → Ω₂} (hT : AEMeasurable T μ₁)
    {S₂ : Ω₂ → Matrix m₂ q ℝ} (hS₂ : AEStronglyMeasurable S₂ (μ₁.map T))
    {A : Matrix m₁ n ℝ} {P : Matrix n n ℝ} (hP_symm : P.IsSymm) (hP_idem : P * P = P)
    (hAP : A * P ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ≤ LinearMap.ker (A * P).toEuclideanLin)
    {M : Matrix m₂ n ℝ} (hmatch : ∀ ω, (S₂ (T ω))ᵀ * M = (S₁ ω)ᵀ * (A * P))
    (hIntA : Integrable (fun ω ↦ (‖(S₁ ω)ᵀ * A‖ ^ 2)⁻¹ • (S₁ ω * (S₁ ω)ᵀ)) μ₁)
    (hIntM : Integrable (fun ω ↦ (‖(S₂ ω)ᵀ * M‖ ^ 2)⁻¹ • (S₂ ω * (S₂ ω)ᵀ)) (μ₁.map T)) :
    (CFC.sqrt (systemSketchMoment μ₁ S₁ A) * A).minPosSingularValue ≤
      (CFC.sqrt (systemSketchMoment (μ₁.map T) S₂ M) * M).minPosSingularValue := by
  classical
  set HA := CFC.sqrt (systemSketchMoment μ₁ S₁ A) * A
  set HM := CFC.sqrt (systemSketchMoment (μ₁.map T) S₂ M) * M
  have hnorm_HM : ∀ v : EuclideanSpace ℝ n,
      ‖HM.toEuclideanLin v‖ ^ 2 =
        ∫ ω, ‖((S₁ ω)ᵀ * (A * P)).toEuclideanLin v‖ ^ 2 / ‖(S₁ ω)ᵀ * (A * P)‖ ^ 2 ∂μ₁ := fun v ↦ by
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ ‖((S₂ ω)ᵀ * M).toEuclideanLin v‖ ^ 2 / ‖(S₂ ω)ᵀ * M‖ ^ 2) (μ₁.map T) :=
      ((measurable_div_norm_sq_transpose_mul M v).comp_aemeasurable
        hS₂.aemeasurable).aestronglyMeasurable
    rw [norm_sqrt_systemSketchMoment_mul_sq hIntM v, integral_map hT hmeas]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [hmatch ω])
  have hInt_ratio : ∀ (B : Matrix m₁ n ℝ) (v : EuclideanSpace ℝ n),
      Integrable (fun ω ↦ ‖((S₁ ω)ᵀ * B).toEuclideanLin v‖ ^ 2 / ‖(S₁ ω)ᵀ * B‖ ^ 2) μ₁ :=
    fun B v ↦ (integrable_const (‖v‖ ^ 2)).mono'
      ((measurable_div_norm_sq_transpose_mul B v).comp_aemeasurable
        hS₁.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact div_norm_sq_toEuclideanLin_le ((S₁ ω)ᵀ * B) v)
  have hker_HM : LinearMap.ker HM.toEuclideanLin = LinearMap.ker (A * P).toEuclideanLin := by
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro hv
      have h0 : ∫ ω, ‖((S₁ ω)ᵀ * (A * P)).toEuclideanLin v‖ ^ 2 /
          ‖(S₁ ω)ᵀ * (A * P)‖ ^ 2 ∂μ₁ = 0 := by
        rw [← hnorm_HM v, hv, norm_zero, zero_pow two_ne_zero]
      have hae0 := (integral_eq_zero_iff_of_nonneg
        (fun ω ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (hInt_ratio (A * P) v)).mp h0
      have hae_vec : ∀ᵐ ω ∂μ₁, (S₁ ω)ᵀ *ᵥ ((A * P) *ᵥ v.ofLp) = 0 := by
        filter_upwards [hae0] with ω hω
        by_contra hne
        have hlin_ne : ((S₁ ω)ᵀ * (A * P)).toEuclideanLin v ≠ 0 := fun hlin0 ↦
          hne (by simpa [Matrix.mulVec_mulVec] using congr_arg WithLp.ofLp hlin0)
        have hmat_ne : (S₁ ω)ᵀ * (A * P) ≠ 0 := fun hmat0 ↦ hlin_ne (by simp [hmat0])
        exact (div_pos (pow_pos (norm_pos_iff.mpr hlin_ne) 2)
          (pow_pos (norm_pos_iff.mpr hmat_ne) 2)).ne' hω
      exact WithLp.ofLp_injective 2
        (by simpa using (hS₁.transpose_mulVec_ae_eq_zero_iff ((A * P) *ᵥ v.ofLp)).mp hae_vec)
    · intro hv
      have h0 : ‖HM.toEuclideanLin v‖ ^ 2 = 0 := by
        rw [hnorm_HM v]
        have hfun : (fun ω ↦ ‖((S₁ ω)ᵀ * (A * P)).toEuclideanLin v‖ ^ 2 /
            ‖(S₁ ω)ᵀ * (A * P)‖ ^ 2) = fun _ ↦ 0 := by
          ext ω
          have hv0 : (A * P) *ᵥ v.ofLp = 0 := by simpa using congr_arg WithLp.ofLp hv
          have hlin : ((S₁ ω)ᵀ * (A * P)).toEuclideanLin v = 0 :=
            WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec, hv0])
          rw [hlin, norm_zero, zero_pow two_ne_zero, zero_div]
        rw [hfun, integral_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hHM_ne : HM ≠ 0 := fun h0 ↦ hAP <| by
    rw [← Matrix.toEuclideanLin.map_eq_zero_iff, ← LinearMap.ker_eq_top, ← hker_HM, h0]; simp
  have hker_le : LinearMap.ker HA.toEuclideanLin ≤ LinearMap.ker HM.toEuclideanLin := by
    rw [hS₁.ker_sqrt_systemSketchMoment_mul hIntA, hker_HM]; exact hker
  refine minPosSingularValue_le_of_ker_le_of_norm_le hHM_ne hker_le fun x hx ↦ ?_
  have hPx := toEuclideanLin_proj_eq_self_of_mem_orthogonal_ker hP_symm hP_idem (hker_HM ▸ hx)
  have hP_norm := l2_opNorm_le_one_of_isSymm_idempotent hP_symm hP_idem
  have hsq_le : ‖HA.toEuclideanLin x‖ ^ 2 ≤ ‖HM.toEuclideanLin x‖ ^ 2 := by
    rw [norm_sqrt_systemSketchMoment_mul_sq hIntA x, hnorm_HM x]
    refine integral_mono (hInt_ratio A x) (hInt_ratio (A * P) x) fun ω ↦ ?_
    have hnum_eq : ((S₁ ω)ᵀ * (A * P)).toEuclideanLin x = ((S₁ ω)ᵀ * A).toEuclideanLin x := by
      have hPx' : P *ᵥ x.ofLp = x.ofLp := by simpa using congr_arg WithLp.ofLp hPx
      exact WithLp.ofLp_injective 2 (by simp [hPx'])
    rw [hnum_eq]
    rcases eq_or_ne ((S₁ ω)ᵀ * (A * P)) 0 with h0 | hne
    · have hx0 : ((S₁ ω)ᵀ * A).toEuclideanLin x = 0 := by
        rw [← hnum_eq, h0, map_zero, LinearMap.zero_apply]
      rw [hx0, norm_zero, zero_pow two_ne_zero, zero_div, zero_div]
    · have hle1 : ‖(S₁ ω)ᵀ * (A * P)‖ ≤ ‖(S₁ ω)ᵀ * A‖ := by
        rw [← Matrix.mul_assoc]
        exact (l2_opNorm_mul ((S₁ ω)ᵀ * A) P).trans (mul_le_of_le_one_right (norm_nonneg _) hP_norm)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (norm_pos_iff.mpr hne) 2)
        (pow_le_pow_left₀ (norm_nonneg _) hle1 2)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq_le

/-- **Same-space orthogonal-projector sketch comparison**: specialization of
`minPosSingularValue_sqrt_systemSketch_le_of_map` to `T = id` and `M = A * P`. -/
theorem HasPosDefSketchSecondMoment.minPosSingularValue_sqrt_systemSketch_le_mul_proj
    {μ : Measure Ω₁} [IsFiniteMeasure μ] {S : Ω₁ → Matrix m₁ q ℝ}
    (hS : HasPosDefSketchSecondMoment μ S)
    {A : Matrix m₁ n ℝ} {P : Matrix n n ℝ} (hP_symm : P.IsSymm) (hP_idem : P * P = P)
    (hAP : A * P ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ≤ LinearMap.ker (A * P).toEuclideanLin)
    (hIntA : Integrable (fun ω ↦ (‖(S ω)ᵀ * A‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) μ)
    (hIntAP : Integrable (fun ω ↦ (‖(S ω)ᵀ * (A * P)‖ ^ 2)⁻¹ • (S ω * (S ω)ᵀ)) μ) :
    (CFC.sqrt (systemSketchMoment μ S A) * A).minPosSingularValue ≤
      (CFC.sqrt (systemSketchMoment μ S (A * P)) * (A * P)).minPosSingularValue := by
  have h := hS.minPosSingularValue_sqrt_systemSketch_le_of_map aemeasurable_id
    (by simpa only [Measure.map_id] using hS.aestronglyMeasurable) hP_symm hP_idem hAP hker
    (fun _ ↦ rfl) hIntA (by simpa only [Measure.map_id] using hIntAP)
  simpa only [Measure.map_id] using h

end SubspaceAndPushforwardComparison

/-! ### Concrete `[Nontrivial]` witnesses on `Fin 2` -/

section FinTwoWitnesses

private noncomputable def uniformFinTwoPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ENNReal)⁻¹)
    (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)

private def coordSketchFinTwo : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![1, 0], ![0, 0]]
  | 1 => Matrix.of ![![0, 0], ![0, 1]]

private lemma coordSketchFinTwo_mul_transpose (i : Fin 2) :
    coordSketchFinTwo i * (coordSketchFinTwo i)ᵀ = coordSketchFinTwo i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [coordSketchFinTwo, Matrix.mul_apply, Fin.sum_univ_two]

private lemma uniformFinTwo_hasPosDefSketchSecondMoment :
    HasPosDefSketchSecondMoment uniformFinTwoPMF.toMeasure coordSketchFinTwo := by
  have hfin : uniformFinTwoPMF.support.Finite := Set.toFinite _
  have htoFin : hfin.toFinset = Finset.univ := by ext i; simp [uniformFinTwoPMF]
  have hsum : (∫ ω, coordSketchFinTwo ω * (coordSketchFinTwo ω)ᵀ ∂uniformFinTwoPMF.toMeasure) =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [uniformFinTwoPMF.integral_toMeasure_eq_sum_of_support_finite hfin, htoFin, Fin.sum_univ_two,
      coordSketchFinTwo_mul_transpose 0, coordSketchFinTwo_mul_transpose 1]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [uniformFinTwoPMF, coordSketchFinTwo]
  refine ⟨(measurable_of_finite coordSketchFinTwo).aestronglyMeasurable,
    uniformFinTwoPMF.integrable_toMeasure_of_support_finite hfin _, ?_⟩
  rw [hsum]; exact PosDef.one.smul (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)

/-- Concrete `[Nontrivial]` sharpness witness on `Fin 2`: `HasPosDefSketchSecondMoment μ S` holds
with `M ≠ 0` and `(normalizedSketchMoment μ S).PosDef`, yet `systemSketchMoment μ S M` is only
positive semidefinite (not positive definite), while preserving
`ker (CFC.sqrt (systemSketchMoment μ S M) * M) = ker M` and
`0 < (CFC.sqrt (systemSketchMoment μ S M) * M).minPosSingularValue`. -/
theorem exists_hasPosDefSketchSecondMoment_systemSketchMoment_not_posDef_fin_two :
    ∃ (μ : Measure (Fin 2)) (S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ HasPosDefSketchSecondMoment μ S ∧ M ≠ 0 ∧
        (normalizedSketchMoment μ S).PosDef ∧
        (systemSketchMoment μ S M).PosSemidef ∧ ¬ (systemSketchMoment μ S M).PosDef ∧
        LinearMap.ker (CFC.sqrt (systemSketchMoment μ S M) * M).toEuclideanLin =
          LinearMap.ker M.toEuclideanLin ∧
        0 < (CFC.sqrt (systemSketchMoment μ S M) * M).minPosSingularValue := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := coordSketchFinTwo 0
  have hS := uniformFinTwo_hasPosDefSketchSecondMoment
  have hM : M ≠ 0 := fun h0 ↦ by
    have h00 : M 0 0 = 0 := by simp [h0]
    simp [M, coordSketchFinTwo] at h00
  have hInt := integrable_systemSketchIntegrand_of_finite_range hS.aestronglyMeasurable
    (Set.finite_range _) M
  have h1M : (coordSketchFinTwo 1)ᵀ * M = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [M, coordSketchFinTwo, Matrix.mul_apply, Fin.sum_univ_two]
  have hnot_pd : ¬ (systemSketchMoment uniformFinTwoPMF.toMeasure coordSketchFinTwo M).PosDef := by
    intro hpd
    have hdiag : 0 < systemSketchMoment uniformFinTwoPMF.toMeasure coordSketchFinTwo M 1 1 :=
      hpd.diag_pos
    have hfin : uniformFinTwoPMF.support.Finite := Set.toFinite _
    have htoFin : hfin.toFinset = Finset.univ := by ext i; simp [uniformFinTwoPMF]
    have heval : systemSketchMoment uniformFinTwoPMF.toMeasure coordSketchFinTwo M 1 1 = 0 := by
      rw [systemSketchMoment_def, uniformFinTwoPMF.integral_toMeasure_eq_sum_of_support_finite hfin,
        htoFin, Fin.sum_univ_two, coordSketchFinTwo_mul_transpose 0,
        coordSketchFinTwo_mul_transpose 1, h1M]
      simp [coordSketchFinTwo]
    linarith
  refine ⟨uniformFinTwoPMF.toMeasure, coordSketchFinTwo, M, inferInstance, hS, hM,
    hS.posDef_normalizedSketchMoment, posSemidef_systemSketchMoment _ _ _, hnot_pd,
    hS.ker_sqrt_systemSketchMoment_mul hInt,
    minPosSingularValue_pos_iff.mpr ((hS.sqrt_systemSketchMoment_mul_ne_zero_iff hInt).mpr hM)⟩

/-- Concrete `[Nontrivial]` positive witness on `Fin 2` where `HasPosDefSketchSecondMoment μ S`
and `(systemSketchMoment μ S M).PosDef` both hold. -/
theorem exists_hasPosDefSketchSecondMoment_systemSketchMoment_posDef_fin_two :
    ∃ (μ : Measure (Fin 2)) (S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ HasPosDefSketchSecondMoment μ S ∧
        (systemSketchMoment μ S M).PosDef := by
  have hS := uniformFinTwo_hasPosDefSketchSecondMoment
  have hInt := integrable_systemSketchIntegrand_of_finite_range hS.aestronglyMeasurable
    (Set.finite_range _) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hact : ∀ᵐ ω ∂uniformFinTwoPMF.toMeasure,
      coordSketchFinTwo ω ≠ 0 → (coordSketchFinTwo ω)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 :=
    Filter.Eventually.of_forall fun _ hne h0 ↦ by
      rw [Matrix.mul_one] at h0
      exact hne (by simpa using congr_arg Matrix.transpose h0)
  exact ⟨uniformFinTwoPMF.toMeasure, coordSketchFinTwo, 1, inferInstance, hS,
    hS.posDef_systemSketchMoment hInt hact⟩

/-- Concrete `[Nontrivial]` negative witness on `Fin 2`: the constant zero sketching matrix fails
`HasPosDefSketchSecondMoment` under every measure `μ : Measure (Fin 2)`. -/
theorem not_hasPosDefSketchSecondMoment_zero_fin_two (μ : Measure (Fin 2)) :
    ¬ HasPosDefSketchSecondMoment μ (fun _ : Fin 2 ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro hS
  have hpd := hS.posDef_secondMoment
  simp only [Matrix.zero_mul, integral_zero] at hpd
  have hdiag : (0 : ℝ) < (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := hpd.diag_pos
  simp at hdiag

end FinTwoWitnesses

end Matrix
