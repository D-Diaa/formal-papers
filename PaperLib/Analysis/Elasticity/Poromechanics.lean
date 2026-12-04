module

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Continuum Poromechanics: Tensor Divergence, Anisotropic Biot–Skempton Theory, and Return Mapping

Dimension-generic continuum poromechanics infrastructure over finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι` and matrix spaces `Matrix ι ι ℝ` equipped with `Matrix.Norms.Frobenius` and
`Matrix.infinitesimalStrain`:

1. Symmetric–skew Frobenius orthogonality, Euclidean vector divergence (`Elasticity.vectorDiv`),
   row-wise second-order tensor divergence (`Elasticity.tensorDiv`), the pointwise divergence
   product rule, and Bochner set-integral integration-by-parts identities.
2. Anisotropic Biot–Skempton linear poroelasticity (`Elasticity.IsAnisotropicBiot`), constitutive
   equivalence between Biot stress–strain and Skempton strain–fluid-content formulations,
   frozen-pressure stiffness and stress identities, and `[Nontrivial]` `Fin 3` witnesses.
3. Elastoplastic Karush–Kuhn–Tucker complementarity (`Elasticity.IsKuhnTuckerPlastic`), strict
   plastic complementarity (`Elasticity.IsStrictPlasticComplementarity`) with neutral-loading
   separation, two-branch return mapping (`Elasticity.returnMapStress`,
   `Elasticity.returnMapMultiplier`), and witnesses on `ℝ` and `Matrix (Fin 3) (Fin 3) ℝ`.

## Main declarations

- `Elasticity.frobenius_inner_symm_skew`, `Elasticity.frobenius_inner_eq_infinitesimalStrain`,
  `Elasticity.vectorDiv`, `Elasticity.vectorDiv_eq_sum_fderiv`, `Elasticity.tensorDiv`,
  `Elasticity.vectorDiv_toEuclideanLin_transpose`, `Elasticity.vectorDiv_toEuclideanLin_of_isSymm`,
  `Elasticity.vectorDiv_toEuclideanLin_eq_infinitesimalStrain`,
  `Elasticity.integral_tensorDiv_inner_eq_transpose`, `Elasticity.integral_tensorDiv_inner_eq`,
  `Elasticity.integral_tensorDiv_inner_eq_infinitesimalStrain`.
- `Elasticity.IsAnisotropicBiot`, `Elasticity.isAnisotropicBiot_iff`,
  `Elasticity.IsAnisotropicBiot.compliance_nonneg`,
  `Elasticity.IsAnisotropicBiot.compliance_eq_zero_iff`,
  `Elasticity.IsAnisotropicBiot.stiffness_selfAdjoint`,
  `Elasticity.poroelasticStress`, `Elasticity.invPoroelasticStrain`, `Elasticity.skemptonStrain`,
  `Elasticity.fluidContentBiot`, `Elasticity.fluidContentSkempton`,
  `Elasticity.poroelasticStress_eq_iff_invPoroelasticStrain`,
  `Elasticity.invPoroelasticStrain_eq_skemptonStrain`,
  `Elasticity.poroelasticStress_eq_iff_skemptonStrain`,
  `Elasticity.frobenius_inner_biot_compliance`,
  `Elasticity.fluidContentBiot_eq_fluidContentSkempton`,
  `Elasticity.fluidContentBiot_eq_fluidContentSkempton_of_stress`,
  `Elasticity.stiffness_skempton_eq_biot`, `Elasticity.poroelasticStress_skemptonStrain`,
  `Elasticity.frozenPressure_skempton_stiffness_eq`,
  `Elasticity.frozenPressure_skempton_stress_eq`,
  `Elasticity.exists_isAnisotropicBiot_fin_three`,
  `Elasticity.exists_not_isAnisotropicBiot_fin_three`.
- `Elasticity.IsKuhnTuckerPlastic`, `Elasticity.IsStrictPlasticComplementarity`,
  `Elasticity.isStrictPlasticComplementarity_of_iff`,
  `Elasticity.IsStrictPlasticComplementarity.toKuhnTucker`,
  `Elasticity.isKuhnTuckerPlastic_zero_zero`,
  `Elasticity.not_isStrictPlasticComplementarity_zero_zero`,
  `Elasticity.returnMapStress`, `Elasticity.returnMapMultiplier`,
  `Elasticity.yield_returnMapStress_nonpos`, `Elasticity.isKuhnTuckerPlastic_returnMap`,
  `Elasticity.isStrictPlasticComplementarity_returnMap`,
  `Elasticity.returnMapMultiplier_smul_eq_zero_of_yield_nonpos`,
  `Elasticity.frobenius_inner_returnMap_eq_zero_of_yield_nonpos`,
  `Elasticity.exists_returnMap_real_witness`, `Elasticity.exists_not_isKuhnTuckerPlastic_real`,
  `Elasticity.exists_returnMap_matrix_fin_three_witness`.
-/

public section

namespace Elasticity

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Symmetric–Skew Frobenius Orthogonality and Tensor Divergence Calculus -/

section FrobeniusSymmSkew

variable {ι : Type*} [Fintype ι]

private lemma frobenius_inner_smul_left_real (r : ℝ) (A B : Matrix ι ι ℝ) :
    ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_smul_left, RCLike.conj_to_real]

private lemma frobenius_inner_smul_right_real (r : ℝ) (A B : Matrix ι ι ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left_real, real_inner_comm]

/-- Every symmetric real matrix is Frobenius-orthogonal to every skew-symmetric real matrix. -/
theorem frobenius_inner_symm_skew {S A : Matrix ι ι ℝ} (hS : S.IsSymm) (hA : Aᵀ = -A) :
    ⟪S, A⟫_ℝ = 0 := by
  rw [frobenius_real_inner_eq_sum_mul]
  have hneg :
      ∑ i : ι, ∑ j : ι, S i j * A i j = -(∑ i : ι, ∑ j : ι, S i j * A i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hAij : A j i = -A i j := by
      simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) j
    rw [hS.apply i j, hAij]; ring
  linarith

/-- Pairing a symmetric real matrix `S` with an arbitrary square matrix `H` depends only on the
infinitesimal strain part `Matrix.infinitesimalStrain H`. -/
theorem frobenius_inner_eq_infinitesimalStrain {S H : Matrix ι ι ℝ} (hS : S.IsSymm) :
    ⟪S, H⟫_ℝ = ⟪S, Matrix.infinitesimalStrain H⟫_ℝ := by
  conv_lhs => rw [← Matrix.infinitesimalStrain_add_infinitesimalRotation H]
  rw [inner_add_right, frobenius_inner_symm_skew hS (Matrix.transpose_infinitesimalRotation H),
    add_zero]

end FrobeniusSymmSkew

section TensorDivergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_single_apply (A : Matrix ι ι ℝ) (i j : ι) :
    A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) i = A i j := by
  change (A.mulVec (EuclideanSpace.single j (1 : ℝ))) i = A i j
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro k _ hkj; simp [EuclideanSpace.single, hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma deformationMatrix_apply_eq_fderiv
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hv : DifferentiableAt ℝ v x) (i j : ι) :
    Matrix.deformationMatrix v x i j =
      fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j (1 : ℝ)) := by
  have hproj : HasFDerivAt (fun y ↦ v y i)
      ((EuclideanSpace.proj i).comp (fderiv ℝ v x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hv.hasFDerivAt
  rw [hproj.fderiv, ContinuousLinearMap.comp_apply]
  change Matrix.deformationMatrix v x i j = (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))) i
  rw [← Matrix.deformationMatrix_mulVec, toEuclideanLin_single_apply]

/-- The Euclidean vector divergence `tr(∇v(x))` of a vector field
`v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` at `x`. -/
noncomputable def vectorDiv
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  (Matrix.deformationMatrix v x).trace

theorem vectorDiv_def
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    vectorDiv v x = (Matrix.deformationMatrix v x).trace := by rfl

/-- For a differentiable vector field `v` at `x`, `vectorDiv v x` equals the sum of its diagonal
directional derivatives along the standard Euclidean basis. -/
theorem vectorDiv_eq_sum_fderiv
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hv : DifferentiableAt ℝ v x) :
    vectorDiv v x = ∑ i : ι, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [vectorDiv_def, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ deformationMatrix_apply_eq_fderiv hv i i

/-- Row-wise divergence of a matrix-valued tensor field
`σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ` at `x`, with `i`-th component
`∑ j, ∂_j (σ_{i j})(x)`. -/
noncomputable def tensorDiv
    (σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ ∑ j : ι, fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j (1 : ℝ)))

theorem tensorDiv_def
    (σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    tensorDiv σ x =
      WithLp.toLp 2
        (fun i ↦ ∑ j : ι, fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j (1 : ℝ))) := by
  rfl

@[simp, grind =]
theorem tensorDiv_apply
    (σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    tensorDiv σ x i =
      ∑ j : ι, fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j (1 : ℝ)) := by rfl

private lemma hasFDerivAt_toEuclideanLin_transpose_apply
    {σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {q : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x) (hq : DifferentiableAt ℝ q x) (j : ι) :
    HasFDerivAt (fun y ↦ ((σ y)ᵀ.toEuclideanLin (q y)) j)
      (∑ i : ι,
        (σ x i j • fderiv ℝ (fun y ↦ q y i) x + q x i • fderiv ℝ (fun y ↦ σ y i j) x)) x := by
  have hfun : (fun y ↦ ((σ y)ᵀ.toEuclideanLin (q y)) j) = fun y ↦ ∑ i : ι, σ y i j * q y i := by
    funext y
    change ((σ y)ᵀ.mulVec (q y)) j = ∑ i : ι, σ y i j * q y i
    simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hqi : DifferentiableAt ℝ (fun y ↦ q y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hq.hasFDerivAt).differentiableAt
  simpa only [add_comm] using (hσ i j).hasFDerivAt.fun_mul hqi.hasFDerivAt

private lemma differentiableAt_toEuclideanLin_transpose
    {σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {q : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x) (hq : DifferentiableAt ℝ q x) :
    DifferentiableAt ℝ (fun y ↦ (σ y)ᵀ.toEuclideanLin (q y)) x := by
  have hpi : DifferentiableAt ℝ (fun y (j : ι) ↦ ((σ y)ᵀ.toEuclideanLin (q y)) j) x :=
    differentiableAt_pi.mpr fun j ↦
      (hasFDerivAt_toEuclideanLin_transpose_apply hσ hq j).differentiableAt
  exact (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp x hpi

/-- Pointwise divergence product rule for a general differentiable tensor field `σ` and vector
field `q`: `div(σᵀ q) = ⟪div σ, q⟫ + ⟪σ, ∇q⟫`. -/
theorem vectorDiv_toEuclideanLin_transpose
    {σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {q : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x) (hq : DifferentiableAt ℝ q x) :
    vectorDiv (fun y ↦ (σ y)ᵀ.toEuclideanLin (q y)) x =
      ⟪tensorDiv σ x, q x⟫_ℝ + ⟪σ x, Matrix.deformationMatrix q x⟫_ℝ := by
  rw [vectorDiv_eq_sum_fderiv (differentiableAt_toEuclideanLin_transpose hσ hq)]
  have hterm : ∀ j : ι,
      fderiv ℝ (fun y ↦ ((σ y)ᵀ.toEuclideanLin (q y)) j) x (EuclideanSpace.single j (1 : ℝ)) =
        ∑ i : ι,
          (fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j (1 : ℝ)) * q x i +
            σ x i j * Matrix.deformationMatrix q x i j) := by
    intro j
    rw [(hasFDerivAt_toEuclideanLin_transpose_apply hσ hq j).fderiv, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← deformationMatrix_apply_eq_fderiv hq i j]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, tensorDiv_apply, mul_comm, Finset.sum_mul]
  · rw [frobenius_real_inner_eq_sum_mul, Finset.sum_comm]

/-- Pointwise divergence product rule for a symmetric differentiable tensor field `σ` and vector
field `q`: `div(σ q) = ⟪div σ, q⟫ + ⟪σ, ∇q⟫`. -/
theorem vectorDiv_toEuclideanLin_of_isSymm
    {σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {q : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x) (hq : DifferentiableAt ℝ q x)
    (hσ_symm : ∀ y, (σ y).IsSymm) :
    vectorDiv (fun y ↦ (σ y).toEuclideanLin (q y)) x =
      ⟪tensorDiv σ x, q x⟫_ℝ + ⟪σ x, Matrix.deformationMatrix q x⟫_ℝ := by
  have hfun : (fun y ↦ (σ y).toEuclideanLin (q y)) = fun y ↦ (σ y)ᵀ.toEuclideanLin (q y) :=
    funext fun y ↦ by rw [(hσ_symm y).eq]
  rw [hfun]
  exact vectorDiv_toEuclideanLin_transpose hσ hq

/-- Pointwise divergence product rule for a symmetric differentiable tensor field `σ` and vector
field `q` in infinitesimal strain form: `div(σ q) = ⟪div σ, q⟫ + ⟪σ, ε(∇q)⟫`. -/
theorem vectorDiv_toEuclideanLin_eq_infinitesimalStrain
    {σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {q : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x) (hq : DifferentiableAt ℝ q x)
    (hσ_symm : ∀ y, (σ y).IsSymm) :
    vectorDiv (fun y ↦ (σ y).toEuclideanLin (q y)) x =
      ⟪tensorDiv σ x, q x⟫_ℝ +
        ⟪σ x, Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)⟫_ℝ := by
  rw [vectorDiv_toEuclideanLin_of_isSymm hσ hq hσ_symm,
    frobenius_inner_eq_infinitesimalStrain (hσ_symm x)]

/-- Bochner set-integral divergence identity for a general tensor field `σ` and vector field `q`
over a measurable set `Ω`:
`∫_Ω ⟪div σ, q⟫ = ∫_Ω div(σᵀ q) - ∫_Ω ⟪σ, ∇q⟫`. -/
theorem integral_tensorDiv_inner_eq_transpose
    {σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {q : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {Ω : Set (EuclideanSpace ℝ ι)} {μ : Measure (EuclideanSpace ℝ ι)}
    (hΩ : MeasurableSet Ω)
    (hσ : ∀ x ∈ Ω, ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hq : ∀ x ∈ Ω, DifferentiableAt ℝ q x)
    (h_div : IntegrableOn (fun x ↦ ⟪tensorDiv σ x, q x⟫_ℝ) Ω μ)
    (h_pair : IntegrableOn (fun x ↦ ⟪σ x, Matrix.deformationMatrix q x⟫_ℝ) Ω μ) :
    ∫ x in Ω, ⟪tensorDiv σ x, q x⟫_ℝ ∂μ =
      (∫ x in Ω, vectorDiv (fun y ↦ (σ y)ᵀ.toEuclideanLin (q y)) x ∂μ) -
        ∫ x in Ω, ⟪σ x, Matrix.deformationMatrix q x⟫_ℝ ∂μ := by
  have hcongr :
      ∫ x in Ω, vectorDiv (fun y ↦ (σ y)ᵀ.toEuclideanLin (q y)) x ∂μ =
        ∫ x in Ω, (⟪tensorDiv σ x, q x⟫_ℝ + ⟪σ x, Matrix.deformationMatrix q x⟫_ℝ) ∂μ :=
    setIntegral_congr_fun hΩ fun x hx ↦
      vectorDiv_toEuclideanLin_transpose (hσ x hx) (hq x hx)
  rw [hcongr, integral_add h_div h_pair]
  ring

/-- Bochner set-integral divergence identity for a symmetric tensor field `σ` and vector field `q`
over a measurable set `Ω`:
`∫_Ω ⟪div σ, q⟫ = ∫_Ω div(σ q) - ∫_Ω ⟪σ, ∇q⟫`. -/
theorem integral_tensorDiv_inner_eq
    {σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {q : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {Ω : Set (EuclideanSpace ℝ ι)} {μ : Measure (EuclideanSpace ℝ ι)}
    (hΩ : MeasurableSet Ω)
    (hσ : ∀ x ∈ Ω, ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hq : ∀ x ∈ Ω, DifferentiableAt ℝ q x)
    (hσ_symm : ∀ y, (σ y).IsSymm)
    (h_div : IntegrableOn (fun x ↦ ⟪tensorDiv σ x, q x⟫_ℝ) Ω μ)
    (h_pair : IntegrableOn (fun x ↦ ⟪σ x, Matrix.deformationMatrix q x⟫_ℝ) Ω μ) :
    ∫ x in Ω, ⟪tensorDiv σ x, q x⟫_ℝ ∂μ =
      (∫ x in Ω, vectorDiv (fun y ↦ (σ y).toEuclideanLin (q y)) x ∂μ) -
        ∫ x in Ω, ⟪σ x, Matrix.deformationMatrix q x⟫_ℝ ∂μ := by
  have hfun : (fun y ↦ (σ y).toEuclideanLin (q y)) = fun y ↦ (σ y)ᵀ.toEuclideanLin (q y) :=
    funext fun y ↦ by rw [(hσ_symm y).eq]
  rw [hfun]
  exact integral_tensorDiv_inner_eq_transpose hΩ hσ hq h_div h_pair

/-- Bochner set-integral divergence identity for a symmetric tensor field `σ` and vector field `q`
in infinitesimal strain form:
`∫_Ω ⟪div σ, q⟫ = ∫_Ω div(σ q) - ∫_Ω ⟪σ, ε(∇q)⟫`. -/
theorem integral_tensorDiv_inner_eq_infinitesimalStrain
    {σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {q : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {Ω : Set (EuclideanSpace ℝ ι)} {μ : Measure (EuclideanSpace ℝ ι)}
    (hΩ : MeasurableSet Ω)
    (hσ : ∀ x ∈ Ω, ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hq : ∀ x ∈ Ω, DifferentiableAt ℝ q x)
    (hσ_symm : ∀ y, (σ y).IsSymm)
    (h_div : IntegrableOn (fun x ↦ ⟪tensorDiv σ x, q x⟫_ℝ) Ω μ)
    (h_pair :
      IntegrableOn (fun x ↦ ⟪σ x, Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)⟫_ℝ)
        Ω μ) :
    ∫ x in Ω, ⟪tensorDiv σ x, q x⟫_ℝ ∂μ =
      (∫ x in Ω, vectorDiv (fun y ↦ (σ y).toEuclideanLin (q y)) x ∂μ) -
        ∫ x in Ω, ⟪σ x, Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)⟫_ℝ ∂μ := by
  have heq :
      (fun x ↦ ⟪σ x, Matrix.deformationMatrix q x⟫_ℝ) =
        fun x ↦ ⟪σ x, Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)⟫_ℝ :=
    funext fun x ↦ frobenius_inner_eq_infinitesimalStrain (hσ_symm x)
  rw [← heq] at h_pair ⊢
  exact integral_tensorDiv_inner_eq hΩ hσ hq hσ_symm h_div h_pair

end TensorDivergence

/-! ### 2. Dimension-Generic Anisotropic Biot–Skempton Poroelasticity -/

section PoroelasticStress

variable {ι : Type*}

/-- Biot poroelastic total stress `D εe - p • α` from elastic strain `εe` and pore pressure `p`. -/
def poroelasticStress
    (D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ) (α εe : Matrix ι ι ℝ) (p : ℝ) : Matrix ι ι ℝ :=
  D εe - p • α

theorem poroelasticStress_def
    (D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ) (α εe : Matrix ι ι ℝ) (p : ℝ) :
    poroelasticStress D α εe p = D εe - p • α := by rfl

@[simp, grind =]
theorem poroelasticStress_apply
    (D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ) (α εe : Matrix ι ι ℝ) (p : ℝ) (i j : ι) :
    poroelasticStress D α εe p i j = D εe i j - p * α i j := by rfl

/-- Inverted Biot elastic strain `D.symm (σ + p • α)` from total stress `σ` and pore pressure
`p`. -/
def invPoroelasticStrain
    (D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ) (α σ : Matrix ι ι ℝ) (p : ℝ) : Matrix ι ι ℝ :=
  D.symm (σ + p • α)

theorem invPoroelasticStrain_def
    (D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ) (α σ : Matrix ι ι ℝ) (p : ℝ) :
    invPoroelasticStrain D α σ p = D.symm (σ + p • α) := by rfl

@[simp, grind =]
theorem invPoroelasticStrain_apply
    (D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ) (α σ : Matrix ι ι ℝ) (p : ℝ) (i j : ι) :
    invPoroelasticStrain D α σ p i j = D.symm (σ + p • α) i j := by rfl

/-- Unconditional equivalence between the Biot stress law `D εe - p • α = σ` and the inverted
strain law `εe = D.symm (σ + p • α)`. -/
theorem poroelasticStress_eq_iff_invPoroelasticStrain
    (D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ) (α εe σ : Matrix ι ι ℝ) (p : ℝ) :
    poroelasticStress D α εe p = σ ↔ εe = invPoroelasticStrain D α σ p := by
  rw [poroelasticStress_def, invPoroelasticStrain_def, sub_eq_iff_eq_add]
  exact ⟨fun h ↦ by rw [← h, LinearEquiv.symm_apply_apply],
    fun h ↦ by rw [h, LinearEquiv.apply_symm_apply]⟩

end PoroelasticStress

section AnisotropicBiot

variable {ι : Type*} [Fintype ι]

/-- Anisotropic Biot–Skempton linear poroelasticity constitutive relations tying an invertible
drained elastic stiffness `D`, Biot effective-stress tensor `α`, Skempton tensor `B`, Biot modulus
`M > 0`, and unconstrained storage / Hooke constant `C > 0`. -/
class IsAnisotropicBiot
    (D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ) (α B : Matrix ι ι ℝ) (M C : ℝ) : Prop where
  /-- Positivity of the Biot modulus `M`. -/
  biotModulus_pos : 0 < M
  /-- Positivity of the unconstrained storage / Hooke constant `C`. -/
  hookeConst_pos : 0 < C
  /-- Major symmetry (Frobenius self-adjointness) of the drained compliance `D.symm`. -/
  compliance_selfAdjoint : ∀ σ τ : Matrix ι ι ℝ, ⟪D.symm σ, τ⟫_ℝ = ⟪σ, D.symm τ⟫_ℝ
  /-- Positive definiteness of the drained compliance `D.symm`. -/
  compliance_pos : ∀ σ : Matrix ι ι ℝ, σ ≠ 0 → 0 < ⟪σ, D.symm σ⟫_ℝ
  /-- Compliance–Biot–Skempton coupling relation `D⁻¹ α = (C / d) B`. -/
  compliance_biot : D.symm α = (C / Fintype.card ι) • B
  /-- Unconstrained storage compatibility `M⁻¹ + (C / d) ⟪α, B⟫ = C`. -/
  storage_eq : M⁻¹ + (C / Fintype.card ι) * ⟪α, B⟫_ℝ = C

/-- Unfolding characterization of `Elasticity.IsAnisotropicBiot`. -/
theorem isAnisotropicBiot_iff
    {D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ} {α B : Matrix ι ι ℝ} {M C : ℝ} :
    IsAnisotropicBiot D α B M C ↔
      0 < M ∧ 0 < C ∧
        (∀ σ τ : Matrix ι ι ℝ, ⟪D.symm σ, τ⟫_ℝ = ⟪σ, D.symm τ⟫_ℝ) ∧
        (∀ σ : Matrix ι ι ℝ, σ ≠ 0 → 0 < ⟪σ, D.symm σ⟫_ℝ) ∧
        D.symm α = (C / Fintype.card ι) • B ∧
        M⁻¹ + (C / Fintype.card ι) * ⟪α, B⟫_ℝ = C :=
  ⟨fun h ↦ ⟨h.biotModulus_pos, h.hookeConst_pos, h.compliance_selfAdjoint, h.compliance_pos,
      h.compliance_biot, h.storage_eq⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsAnisotropicBiot

variable {D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ} {α B : Matrix ι ι ℝ} {M C : ℝ}

/-- The drained compliance quadratic form `⟪σ, D.symm σ⟫` is nonnegative. -/
theorem compliance_nonneg (h : IsAnisotropicBiot D α B M C) (σ : Matrix ι ι ℝ) :
    0 ≤ ⟪σ, D.symm σ⟫_ℝ := by
  by_cases hσ : σ = 0
  · subst hσ; simp
  · exact (h.compliance_pos σ hσ).le

/-- The drained compliance quadratic form vanishes iff `σ = 0`. -/
theorem compliance_eq_zero_iff (h : IsAnisotropicBiot D α B M C) (σ : Matrix ι ι ℝ) :
    ⟪σ, D.symm σ⟫_ℝ = 0 ↔ σ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hσ ↦ by subst hσ; simp⟩
  by_contra hne
  exact (ne_of_gt (h.compliance_pos σ hne)) h0

/-- The drained stiffness `D` is Frobenius self-adjoint. -/
theorem stiffness_selfAdjoint (h : IsAnisotropicBiot D α B M C) (ε₁ ε₂ : Matrix ι ι ℝ) :
    ⟪D ε₁, ε₂⟫_ℝ = ⟪ε₁, D ε₂⟫_ℝ := by
  have hsa := h.compliance_selfAdjoint (D ε₁) (D ε₂)
  simpa only [LinearEquiv.symm_apply_apply] using hsa.symm

end IsAnisotropicBiot

/-- Skempton elastic strain `D.symm σ + ((C / d) * p) • B` from total stress `σ` and pore pressure
`p`. -/
noncomputable def skemptonStrain
    (D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (C : ℝ)
    (σ : Matrix ι ι ℝ) (p : ℝ) : Matrix ι ι ℝ :=
  D.symm σ + ((C / Fintype.card ι) * p) • B

theorem skemptonStrain_def
    (D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (C : ℝ)
    (σ : Matrix ι ι ℝ) (p : ℝ) :
    skemptonStrain D B C σ p = D.symm σ + ((C / Fintype.card ι) * p) • B := by rfl

@[simp, grind =]
theorem skemptonStrain_apply
    (D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (C : ℝ)
    (σ : Matrix ι ι ℝ) (p : ℝ) (i j : ι) :
    skemptonStrain D B C σ p i j = D.symm σ i j + (C / Fintype.card ι) * p * B i j := by rfl

/-- Biot fluid-content increment `M⁻¹ * p + ⟪α, εe⟫ + φp` in terms of elastic strain `εe`, pore
pressure `p`, and plastic porosity `φp`. -/
noncomputable def fluidContentBiot
    (α : Matrix ι ι ℝ) (M p : ℝ) (εe : Matrix ι ι ℝ) (φp : ℝ) : ℝ :=
  M⁻¹ * p + ⟪α, εe⟫_ℝ + φp

theorem fluidContentBiot_def (α : Matrix ι ι ℝ) (M p : ℝ) (εe : Matrix ι ι ℝ) (φp : ℝ) :
    fluidContentBiot α M p εe φp = M⁻¹ * p + ⟪α, εe⟫_ℝ + φp := by rfl

/-- Skempton fluid-content increment `C * p + (C / d) * ⟪B, σ⟫ + φp` in terms of total stress `σ`,
pore pressure `p`, and plastic porosity `φp`. -/
noncomputable def fluidContentSkempton
    (B : Matrix ι ι ℝ) (C p : ℝ) (σ : Matrix ι ι ℝ) (φp : ℝ) : ℝ :=
  C * p + (C / Fintype.card ι) * ⟪B, σ⟫_ℝ + φp

theorem fluidContentSkempton_def (B : Matrix ι ι ℝ) (C p : ℝ) (σ : Matrix ι ι ℝ) (φp : ℝ) :
    fluidContentSkempton B C p σ φp = C * p + (C / Fintype.card ι) * ⟪B, σ⟫_ℝ + φp := by rfl

/-- Under `IsAnisotropicBiot`, the inverted Biot strain coincides with the Skempton strain. -/
theorem invPoroelasticStrain_eq_skemptonStrain
    {D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ} {α B : Matrix ι ι ℝ} {M C : ℝ}
    [h : IsAnisotropicBiot D α B M C] (σ : Matrix ι ι ℝ) (p : ℝ) :
    invPoroelasticStrain D α σ p = skemptonStrain D B C σ p := by
  rw [invPoroelasticStrain_def, skemptonStrain_def, map_add, map_smul, h.compliance_biot,
    smul_smul, mul_comm]

/-- Under `IsAnisotropicBiot`, the Biot stress law `D εe - p • α = σ` holds iff `εe` equals the
Skempton strain `skemptonStrain D B C σ p`. -/
theorem poroelasticStress_eq_iff_skemptonStrain
    {D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ} {α B : Matrix ι ι ℝ} {M C : ℝ}
    [IsAnisotropicBiot D α B M C] (εe σ : Matrix ι ι ℝ) (p : ℝ) :
    poroelasticStress D α εe p = σ ↔ εe = skemptonStrain D B C σ p := by
  rw [poroelasticStress_eq_iff_invPoroelasticStrain,
    invPoroelasticStrain_eq_skemptonStrain (B := B) (M := M) (C := C)]

/-- Frobenius pairing identity `⟪α, D.symm σ⟫ = (C / d) * ⟪B, σ⟫` under `IsAnisotropicBiot`. -/
theorem frobenius_inner_biot_compliance
    {D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ} {α B : Matrix ι ι ℝ} {M C : ℝ}
    [h : IsAnisotropicBiot D α B M C] (σ : Matrix ι ι ℝ) :
    ⟪α, D.symm σ⟫_ℝ = (C / Fintype.card ι) * ⟪B, σ⟫_ℝ := by
  rw [← h.compliance_selfAdjoint α σ, h.compliance_biot, frobenius_inner_smul_left_real]

/-- Under `IsAnisotropicBiot`, evaluating the Biot fluid content at the Skempton strain yields the
Skempton fluid content. -/
theorem fluidContentBiot_eq_fluidContentSkempton
    {D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ} {α B : Matrix ι ι ℝ} {M C : ℝ}
    [h : IsAnisotropicBiot D α B M C] (σ : Matrix ι ι ℝ) (p φp : ℝ) :
    fluidContentBiot α M p (skemptonStrain D B C σ p) φp =
      fluidContentSkempton B C p σ φp := by
  rw [fluidContentBiot_def, fluidContentSkempton_def, skemptonStrain_def, inner_add_right,
    frobenius_inner_smul_right_real,
    frobenius_inner_biot_compliance (D := D) (B := B) (M := M) (C := C) σ]
  calc M⁻¹ * p + ((C / Fintype.card ι) * ⟪B, σ⟫_ℝ + ((C / Fintype.card ι) * p) * ⟪α, B⟫_ℝ) + φp
      = (M⁻¹ + (C / Fintype.card ι) * ⟪α, B⟫_ℝ) * p + (C / Fintype.card ι) * ⟪B, σ⟫_ℝ + φp := by
        ring
    _ = C * p + (C / Fintype.card ι) * ⟪B, σ⟫_ℝ + φp := by rw [h.storage_eq]

/-- Under `IsAnisotropicBiot`, whenever `poroelasticStress D α εe p = σ`, the Biot and Skempton
fluid contents coincide. -/
theorem fluidContentBiot_eq_fluidContentSkempton_of_stress
    {D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ} {α B : Matrix ι ι ℝ} {M C : ℝ}
    [IsAnisotropicBiot D α B M C] {εe σ : Matrix ι ι ℝ} {p : ℝ}
    (hσ : poroelasticStress D α εe p = σ) (φp : ℝ) :
    fluidContentBiot α M p εe φp = fluidContentSkempton B C p σ φp := by
  rw [(poroelasticStress_eq_iff_skemptonStrain (D := D) (B := B) (M := M) (C := C) εe σ p).mp hσ]
  exact fluidContentBiot_eq_fluidContentSkempton (D := D) σ p φp

/-- Under `IsAnisotropicBiot`, applying the drained stiffness `D` to the scaled Skempton tensor
`(C / d) • B` recovers the Biot effective-stress tensor `α`. -/
theorem stiffness_skempton_eq_biot
    {D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ} {α B : Matrix ι ι ℝ} {M C : ℝ}
    [h : IsAnisotropicBiot D α B M C] :
    D ((C / Fintype.card ι) • B) = α := by
  rw [← h.compliance_biot, LinearEquiv.apply_symm_apply]

/-- Under `IsAnisotropicBiot`, evaluating `poroelasticStress` on `skemptonStrain` recovers `σ`. -/
theorem poroelasticStress_skemptonStrain
    {D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ} {α B : Matrix ι ι ℝ} {M C : ℝ}
    [IsAnisotropicBiot D α B M C] (σ : Matrix ι ι ℝ) (p : ℝ) :
    poroelasticStress D α (skemptonStrain D B C σ p) p = σ :=
  (poroelasticStress_eq_iff_skemptonStrain (D := D) (α := α) (B := B) (M := M) (C := C)
    (skemptonStrain D B C σ p) σ p).mpr rfl

/-- At frozen pore pressure `p`, the drained stiffness `D` maps the Skempton strain increment
`skemptonStrain D B C σ₁ p - skemptonStrain D B C σ₂ p` to the stress increment `σ₁ - σ₂`. -/
theorem frozenPressure_skempton_stiffness_eq
    (D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (C : ℝ)
    (σ₁ σ₂ : Matrix ι ι ℝ) (p : ℝ) :
    D (skemptonStrain D B C σ₁ p - skemptonStrain D B C σ₂ p) = σ₁ - σ₂ := by
  rw [skemptonStrain_def, skemptonStrain_def, add_sub_add_right_eq_sub, ← map_sub,
    LinearEquiv.apply_symm_apply]

/-- Under `IsAnisotropicBiot`, at frozen pore pressure `p`, the Biot poroelastic stress equals the
drained stiffness `D` applied to the Skempton pressure-shifted strain
`εe - ((C / d) * p) • B`. -/
theorem frozenPressure_skempton_stress_eq
    {D : Matrix ι ι ℝ ≃ₗ[ℝ] Matrix ι ι ℝ} {α B : Matrix ι ι ℝ} {M C : ℝ}
    [IsAnisotropicBiot D α B M C] (εe : Matrix ι ι ℝ) (p : ℝ) :
    poroelasticStress D α εe p = D (εe - ((C / Fintype.card ι) * p) • B) := by
  rw [poroelasticStress_def, map_sub, mul_comm, mul_smul, map_smul,
    stiffness_skempton_eq_biot (D := D) (α := α) (B := B) (M := M) (C := C)]

end AnisotropicBiot

section AnisotropicBiotWitnesses

/-- Non-vacuity witness on `Fin 3`: `D = id`, `α = (1/2) I`, `B = I`, `M = 4/3`, `C = 3/2`
satisfies `Elasticity.IsAnisotropicBiot`. -/
theorem exists_isAnisotropicBiot_fin_three :
    ∃ (D : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
      (α B : Matrix (Fin 3) (Fin 3) ℝ) (M C : ℝ),
      IsAnisotropicBiot D α B M C := by
  refine ⟨LinearEquiv.refl ℝ (Matrix (Fin 3) (Fin 3) ℝ), (1 / 2 : ℝ) • 1, 1, 4 / 3, 3 / 2, ?_⟩
  refine ⟨by norm_num, by norm_num, fun _ _ ↦ rfl, fun σ hσ ↦ real_inner_self_pos.mpr hσ, ?_, ?_⟩
  · simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply, Fintype.card_fin, Nat.cast_ofNat]
    congr 1; norm_num
  · have h11 : ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), (1 : Matrix (Fin 3) (Fin 3) ℝ)⟫_ℝ = 3 := by
      rw [frobenius_real_inner_eq_sum_mul]
      simp [Fin.sum_univ_three]
      norm_num
    rw [frobenius_inner_smul_left_real, h11, Fintype.card_fin]
    norm_num

/-- Non-tautology witness on `Fin 3`: setting `M = 0` violates `Elasticity.IsAnisotropicBiot`. -/
theorem exists_not_isAnisotropicBiot_fin_three :
    ∃ (D : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
      (α B : Matrix (Fin 3) (Fin 3) ℝ) (M C : ℝ),
      ¬ IsAnisotropicBiot D α B M C := by
  refine ⟨LinearEquiv.refl ℝ (Matrix (Fin 3) (Fin 3) ℝ), (1 / 2 : ℝ) • 1, 1, 0, 3 / 2, fun h ↦ ?_⟩
  exact lt_irrefl (0 : ℝ) h.biotModulus_pos

end AnisotropicBiotWitnesses

/-! ### 3. Elastoplastic KKT Complementarity and Two-Branch Return Mapping -/

section PlasticComplementarity

/-- Elastoplastic Karush–Kuhn–Tucker complementarity conditions for a plastic multiplier `γ` and
yield function value `Φ`: `γ ≥ 0`, `Φ ≤ 0`, and `γ * Φ = 0`. -/
def IsKuhnTuckerPlastic (γ Φ : ℝ) : Prop :=
  0 ≤ γ ∧ Φ ≤ 0 ∧ γ * Φ = 0

@[simp, grind =]
theorem isKuhnTuckerPlastic_iff (γ Φ : ℝ) :
    IsKuhnTuckerPlastic γ Φ ↔ 0 ≤ γ ∧ Φ ≤ 0 ∧ γ * Φ = 0 := by rfl

/-- Strict elastoplastic complementarity ruling out neutral loading `(γ, Φ) = (0, 0)`:
`0 ≤ γ`, `γ * Φ = 0`, `0 < γ ↔ Φ = 0`, and `γ = 0 ↔ Φ < 0`. -/
def IsStrictPlasticComplementarity (γ Φ : ℝ) : Prop :=
  0 ≤ γ ∧ γ * Φ = 0 ∧ (0 < γ ↔ Φ = 0) ∧ (γ = 0 ↔ Φ < 0)

@[simp, grind =]
theorem isStrictPlasticComplementarity_iff (γ Φ : ℝ) :
    IsStrictPlasticComplementarity γ Φ ↔
      0 ≤ γ ∧ γ * Φ = 0 ∧ (0 < γ ↔ Φ = 0) ∧ (γ = 0 ↔ Φ < 0) := by rfl

/-- Sufficient characterization of strict plastic complementarity from `0 ≤ γ`, `Φ ≤ 0`, and
`0 < γ ↔ Φ = 0`. -/
theorem isStrictPlasticComplementarity_of_iff {γ Φ : ℝ}
    (hγ : 0 ≤ γ) (hΦ : Φ ≤ 0) (hiff : 0 < γ ↔ Φ = 0) :
    IsStrictPlasticComplementarity γ Φ := by
  refine ⟨hγ, ?_, hiff, ?_⟩
  · rcases hγ.eq_or_lt with rfl | hpos
    · simp
    · rw [hiff.mp hpos, mul_zero]
  · refine ⟨fun h0 ↦ lt_of_le_of_ne hΦ fun hΦ0 ↦ ?_, fun hneg ↦ ?_⟩
    · linarith [hiff.mpr hΦ0]
    · exact le_antisymm (not_lt.mp fun hpos ↦ (ne_of_lt hneg) (hiff.mp hpos)) hγ

/-- Strict plastic complementarity implies Karush–Kuhn–Tucker complementarity. -/
theorem IsStrictPlasticComplementarity.toKuhnTucker {γ Φ : ℝ}
    (h : IsStrictPlasticComplementarity γ Φ) : IsKuhnTuckerPlastic γ Φ := by
  refine ⟨h.1, ?_, h.2.1⟩
  rcases h.1.eq_or_lt with h0 | hpos
  · exact (h.2.2.2.mp h0.symm).le
  · exact (h.2.2.1.mp hpos).le

/-- Neutral loading `(γ, Φ) = (0, 0)` satisfies Karush–Kuhn–Tucker complementarity. -/
theorem isKuhnTuckerPlastic_zero_zero : IsKuhnTuckerPlastic 0 0 := by
  simp

/-- Neutral loading `(γ, Φ) = (0, 0)` does not satisfy strict plastic complementarity. -/
theorem not_isStrictPlasticComplementarity_zero_zero :
    ¬ IsStrictPlasticComplementarity 0 0 := fun h ↦ lt_irrefl (0 : ℝ) (h.2.2.2.mp rfl)

end PlasticComplementarity

section ReturnMapping

variable {S : Type*}

/-- Two-branch elastoplastic return-mapping stress update: keeps `σ_trial` when `Φ σ_trial ≤ 0`
(elastic step) and returns `σ_ret` when `0 < Φ σ_trial` (plastic correction). -/
noncomputable def returnMapStress (Φ : S → ℝ) (σ_trial σ_ret : S) : S := by
  classical exact if Φ σ_trial ≤ 0 then σ_trial else σ_ret

theorem returnMapStress_def (Φ : S → ℝ) (σ_trial σ_ret : S) :
    returnMapStress Φ σ_trial σ_ret = by
      classical exact if Φ σ_trial ≤ 0 then σ_trial else σ_ret := by rfl

@[simp]
theorem returnMapStress_of_nonpos {Φ : S → ℝ} {σ_trial σ_ret : S} (h : Φ σ_trial ≤ 0) :
    returnMapStress Φ σ_trial σ_ret = σ_trial := by
  classical simp [returnMapStress_def, h]

@[simp]
theorem returnMapStress_of_pos {Φ : S → ℝ} {σ_trial σ_ret : S} (h : 0 < Φ σ_trial) :
    returnMapStress Φ σ_trial σ_ret = σ_ret := by
  classical simp [returnMapStress_def, not_le.mpr h]

/-- Two-branch elastoplastic return-mapping plastic multiplier: `0` when `Φ σ_trial ≤ 0` (elastic
step) and `γ_ret` when `0 < Φ σ_trial` (plastic correction). -/
noncomputable def returnMapMultiplier (Φ : S → ℝ) (σ_trial : S) (γ_ret : ℝ) : ℝ := by
  classical exact if Φ σ_trial ≤ 0 then 0 else γ_ret

theorem returnMapMultiplier_def (Φ : S → ℝ) (σ_trial : S) (γ_ret : ℝ) :
    returnMapMultiplier Φ σ_trial γ_ret = by
      classical exact if Φ σ_trial ≤ 0 then 0 else γ_ret := by rfl

@[simp]
theorem returnMapMultiplier_of_nonpos {Φ : S → ℝ} {σ_trial : S} {γ_ret : ℝ} (h : Φ σ_trial ≤ 0) :
    returnMapMultiplier Φ σ_trial γ_ret = 0 := by
  classical simp [returnMapMultiplier_def, h]

@[simp]
theorem returnMapMultiplier_of_pos {Φ : S → ℝ} {σ_trial : S} {γ_ret : ℝ} (h : 0 < Φ σ_trial) :
    returnMapMultiplier Φ σ_trial γ_ret = γ_ret := by
  classical simp [returnMapMultiplier_def, not_le.mpr h]

/-- The return-mapped stress is plastically admissible (`Φ ≤ 0`) whenever the plastic branch
returns an admissible stress. -/
theorem yield_returnMapStress_nonpos {Φ : S → ℝ} {σ_trial σ_ret : S}
    (h_ret : 0 < Φ σ_trial → Φ σ_ret ≤ 0) :
    Φ (returnMapStress Φ σ_trial σ_ret) ≤ 0 := by
  by_cases h : Φ σ_trial ≤ 0
  · simp [h]
  · have hpos : 0 < Φ σ_trial := lt_of_not_ge h
    simpa [hpos] using h_ret hpos

/-- The two-branch return mapping satisfies Karush–Kuhn–Tucker complementarity whenever the plastic
branch yields `0 ≤ γ_ret` and `Φ σ_ret = 0`. -/
theorem isKuhnTuckerPlastic_returnMap {Φ : S → ℝ} {σ_trial σ_ret : S} {γ_ret : ℝ}
    (hγ : 0 < Φ σ_trial → 0 ≤ γ_ret) (hΦ : 0 < Φ σ_trial → Φ σ_ret = 0) :
    IsKuhnTuckerPlastic (returnMapMultiplier Φ σ_trial γ_ret)
      (Φ (returnMapStress Φ σ_trial σ_ret)) := by
  by_cases h : Φ σ_trial ≤ 0
  · simp [h]
  · have hpos : 0 < Φ σ_trial := lt_of_not_ge h
    simp [hpos, hγ hpos, hΦ hpos]

/-- Away from neutral loading (`Φ σ_trial ≠ 0`), the two-branch return mapping satisfies strict
plastic complementarity whenever the plastic branch yields `0 < γ_ret` and `Φ σ_ret = 0`. -/
theorem isStrictPlasticComplementarity_returnMap {Φ : S → ℝ} {σ_trial σ_ret : S} {γ_ret : ℝ}
    (hne : Φ σ_trial ≠ 0) (hγ : 0 < Φ σ_trial → 0 < γ_ret) (hΦ : 0 < Φ σ_trial → Φ σ_ret = 0) :
    IsStrictPlasticComplementarity (returnMapMultiplier Φ σ_trial γ_ret)
      (Φ (returnMapStress Φ σ_trial σ_ret)) := by
  by_cases h : Φ σ_trial ≤ 0
  · have hlt : Φ σ_trial < 0 := lt_of_le_of_ne h hne
    simp [h, hlt, ne_of_lt hlt]
  · have hpos : 0 < Φ σ_trial := lt_of_not_ge h
    have hγ' := hγ hpos
    have hΦ' := hΦ hpos
    simp [hpos, hγ'.le, hγ', hΦ', ne_of_gt hγ']

/-- In the elastic branch `Φ σ_trial ≤ 0`, scaling any flow direction by `returnMapMultiplier`
vanishes. -/
theorem returnMapMultiplier_smul_eq_zero_of_yield_nonpos [AddCommMonoid S] [Module ℝ S]
    {Φ : S → ℝ} {σ_trial : S} {γ_ret : ℝ} (v : S) (h : Φ σ_trial ≤ 0) :
    returnMapMultiplier Φ σ_trial γ_ret • v = 0 := by
  rw [returnMapMultiplier_of_nonpos h, zero_smul]

/-- In the elastic branch `Φ σ_trial ≤ 0`, the Frobenius inner product against a scaled matrix
flow direction vanishes (zero plastic dissipation). -/
theorem frobenius_inner_returnMap_eq_zero_of_yield_nonpos {ι : Type*} [Fintype ι]
    {Φ : Matrix ι ι ℝ → ℝ} {σ_trial : Matrix ι ι ℝ} {γ_ret : ℝ}
    (A B : Matrix ι ι ℝ) (h : Φ σ_trial ≤ 0) :
    ⟪A, returnMapMultiplier Φ σ_trial γ_ret • B⟫_ℝ = 0 := by
  rw [returnMapMultiplier_smul_eq_zero_of_yield_nonpos B h, inner_zero_right]

end ReturnMapping

section ReturnMappingWitnesses

/-- Positive witness on `ℝ`: strict plastic complementarity holds in both elastic (`Φ σ_el < 0`)
and plastic (`0 < Φ σ_pl`) branches for the 1D yield function `Φ(σ) = σ - 1`. -/
theorem exists_returnMap_real_witness :
    ∃ (Φ : ℝ → ℝ) (σ_el σ_pl σ_ret γ_ret : ℝ),
      Φ σ_el < 0 ∧ 0 < Φ σ_pl ∧
      IsStrictPlasticComplementarity (returnMapMultiplier Φ σ_el γ_ret)
        (Φ (returnMapStress Φ σ_el σ_ret)) ∧
      IsStrictPlasticComplementarity (returnMapMultiplier Φ σ_pl γ_ret)
        (Φ (returnMapStress Φ σ_pl σ_ret)) := by
  refine ⟨fun σ ↦ σ - 1, 0, 2, 1, 1, by norm_num, by norm_num, ?_, ?_⟩
  · exact isStrictPlasticComplementarity_returnMap (by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num)
  · exact isStrictPlasticComplementarity_returnMap (by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num)

/-- Negative witness on `ℝ`: `(γ, Φ) = (1, 1)` fails `Elasticity.IsKuhnTuckerPlastic`. -/
theorem exists_not_isKuhnTuckerPlastic_real :
    ∃ γ Φ : ℝ, ¬ IsKuhnTuckerPlastic γ Φ :=
  ⟨1, 1, fun h ↦ by linarith [h.2.1]⟩

/-- Positive and negative return-mapping witnesses on `Matrix (Fin 3) (Fin 3) ℝ` with hydrostatic
yield function `Φ(σ) = tr(σ) - 1`. -/
theorem exists_returnMap_matrix_fin_three_witness :
    ∃ (Φ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (σ_el σ_pl σ_ret : Matrix (Fin 3) (Fin 3) ℝ)
      (γ_ret : ℝ),
      Φ σ_el < 0 ∧ 0 < Φ σ_pl ∧
      IsStrictPlasticComplementarity (returnMapMultiplier Φ σ_el γ_ret)
        (Φ (returnMapStress Φ σ_el σ_ret)) ∧
      IsStrictPlasticComplementarity (returnMapMultiplier Φ σ_pl γ_ret)
        (Φ (returnMapStress Φ σ_pl σ_ret)) ∧
      ¬ IsKuhnTuckerPlastic γ_ret (Φ σ_pl) := by
  refine ⟨fun σ ↦ σ.trace - 1, 0, 1, (1 / 3 : ℝ) • 1, 1, by simp, by simp, ?_, ?_, ?_⟩
  · exact isStrictPlasticComplementarity_returnMap
      (by simp) (fun _ ↦ by norm_num) (fun _ ↦ by simp)
  · exact isStrictPlasticComplementarity_returnMap
      (by simp; norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by simp)
  · intro h
    have htr : ((1 : Matrix (Fin 3) (Fin 3) ℝ).trace - 1) ≤ 0 := h.2.1
    simp at htr

end ReturnMappingWitnesses

end Elasticity
