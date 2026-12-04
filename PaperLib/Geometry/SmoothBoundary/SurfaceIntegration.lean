module

public import PaperLib.Analysis.Matrix.ParameterSeparableGradient.Basic
public import PaperLib.Geometry.SmoothBoundary.TangentialOperators
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Tangential Matrix Operators and Closed-Surface Integration by Parts

This module develops tangential matrix differential operators and closed-surface integration by
parts on compact smooth-boundary domains `Ω ⊆ ℝⁿ` (`n ≥ 2`, `IsCompactSmoothDomain Ω`) under
standard Lean axioms:

1. **Product rules for `boundaryTangentialDiv`**: scalar-vector product rule
   `boundaryTangentialDiv_smul` and matrix-vector Frobenius product rule
   `boundaryTangentialDiv_transpose_mulVec`.
2. **Tangential matrix gradient (`tangentialMatrixGrad`)**: `[∇_∂Ω u]_{ij} = ∂^Γ_j u_i`, matrix
   action via `Matrix.toEuclideanLin`, projection factorization `gradMatrix u x * (I - ν ⊗ ν)`,
   intrinsic boundary invariance, continuity, and integrability.
3. **Surface matrix divergence (`surfaceMatrixDiv`)**: row-wise tangential divergence of a matrix
   field, algebraic linearity, scalar-matrix and rank-one product rules, intrinsic boundary
   invariance, continuity, and integrability.
4. **Tangential divergence of `∇_∂Ω ψ ⊗ ∇_∂Ω ψ` (`surfaceGradOuterDiv`)**: extension-independent
   formulation along `∂Ω`, agreement with `surfaceMatrixDiv` of any local normal-projected
   extension, normal component `-⟨S ∇_∂Ω ψ, ∇_∂Ω ψ⟩`, half-squared-norm gradient formula,
   intrinsic invariance, continuity, and integrability.
5. **Closed-surface integration by parts**: `C¹`-regularity upgrade of the surface divergence
   theorem via compactly supported smooth cutoffs and test-function mollification, Green's
   surface identity for `surfaceLaplacian`, scalar and Frobenius matrix integration by parts,
   integration by parts for `surfaceGradOuterDiv`, and a round-sphere evaluation on
   `closedBall 0 1`.

## Main declarations

* `SmoothBoundary.boundaryTangentialDiv_smul`,
  `SmoothBoundary.boundaryTangentialDiv_transpose_mulVec`
* `SmoothBoundary.tangentialMatrixGrad`, `SmoothBoundary.tangentialMatrixGrad_mulVec`,
  `SmoothBoundary.tangentialMatrixGrad_eq_gradMatrix_mul`,
  `SmoothBoundary.tangentialMatrixGrad_eq_of_eqOn_frontier`,
  `SmoothBoundary.continuousOn_tangentialMatrixGrad`,
  `SmoothBoundary.integrable_tangentialMatrixGrad`
* `SmoothBoundary.surfaceMatrixDiv`, `SmoothBoundary.surfaceMatrixDiv_smul_fun`,
  `SmoothBoundary.surfaceMatrixDiv_vecMulVec`,
  `SmoothBoundary.surfaceMatrixDiv_eq_of_eqOn_frontier`,
  `SmoothBoundary.continuousOn_surfaceMatrixDiv`,
  `SmoothBoundary.integrable_surfaceMatrixDiv`
* `SmoothBoundary.surfaceGradOuterDiv`,
  `SmoothBoundary.surfaceGradOuterDiv_eq_surfaceMatrixDiv_extension`,
  `SmoothBoundary.inner_surfaceGradOuterDiv_outwardUnitNormal`,
  `SmoothBoundary.surfaceGradOuterDiv_eq_tangentialGrad_half_sq`,
  `SmoothBoundary.surfaceGradOuterDiv_eq_of_eqOn_frontier`,
  `SmoothBoundary.continuousOn_surfaceGradOuterDiv`,
  `SmoothBoundary.integrable_surfaceGradOuterDiv`
* `SmoothBoundary.integrable_boundaryTangentialDiv_of_contDiffOn`,
  `SmoothBoundary.integral_boundaryTangentialDiv_eq_of_contDiffOn`,
  `SmoothBoundary.integral_tangentialGrad_mul_eq_neg_surfaceLaplacian`,
  `SmoothBoundary.integral_tangentialGrad_inner_eq_neg_div`,
  `SmoothBoundary.integral_inner_surfaceMatrixDiv_eq_neg_frobenius`,
  `SmoothBoundary.integral_inner_surfaceGradOuterDiv_eq_neg`
* `SmoothBoundary.inner_surfaceGradOuterDiv_outwardUnitNormal_coord_closedBall`
-/

public section

noncomputable section

namespace SmoothBoundary

open Filter MeasureTheory Metric Module Set TestFunction TopologicalSpace Topology
open PaperLib.Analysis.PDE TauCeti.PDE
open scoped ContDiff Distributions Gradient InnerProductSpace Manifold Matrix
open scoped Matrix.Norms.Frobenius

/-! ### Auxiliary Euclidean, Matrix, Cutoff, and Measure Helpers -/

section AuxHelpers

variable {n : ℕ}

private theorem fderiv_coord_apply
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (i : Fin n)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ F y i) x v = fderiv ℝ F x v i := by
  change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i : _ →L[ℝ] ℝ) ∘ F) x v = _
  rw [((EuclideanSpace.proj (𝕜 := ℝ) i : _ →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt).fderiv]
  rfl

private theorem euclid_inner_eq_sum (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, u i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private theorem sum_coord_smul_single (v : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) = v := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

private theorem euclid_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  change (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ i ∈ s, f i) = _
  rw [map_sum]; rfl

private theorem isCompact_frontier_of_compactSmooth
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) :
    IsCompact (frontier Ω) :=
  hΩ.isCompact.of_isClosed_subset isClosed_frontier hΩ.frontier_subset

private theorem isFiniteMeasure_surface_interior (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) :
    IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
  isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior

private theorem contDiffAt_spatialGrad {m k : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ k f x) (hm : m + 1 ≤ k) :
    ContDiffAt ℝ m (spatialGrad f) x := by
  have hEq : spatialGrad f =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap) ∘
        fderiv ℝ f := funext fun y ↦ spatialGrad_eq_gradient f y
  rw [hEq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp x
    (hf.fderiv_right hm)

private theorem contDiffOn_spatialGrad_of_open {m k : WithTop ℕ∞}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ k f W) (hm : m + 1 ≤ k) :
    ContDiffOn ℝ m (spatialGrad f) W :=
  fun _ hx ↦ (contDiffAt_spatialGrad (hf.contDiffAt (hW.mem_nhds hx)) hm).contDiffWithinAt

private theorem fderiv_spatialGrad_inner_symm {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ x)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (spatialGrad ψ) x u, v⟫_ℝ = ⟪fderiv ℝ (spatialGrad ψ) x v, u⟫_ℝ := by
  let dualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    |>.toContinuousLinearEquiv.toContinuousLinearMap
  have hsg : spatialGrad ψ = dualInv ∘ fderiv ℝ ψ := funext fun y ↦ spatialGrad_eq_gradient ψ y
  have hfd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hcomp : fderiv ℝ (spatialGrad ψ) x = dualInv.comp (fderiv ℝ (fderiv ℝ ψ) x) := by
    rw [hsg]; exact (dualInv.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
  have heval : ∀ w₁ w₂, ⟪fderiv ℝ (spatialGrad ψ) x w₁, w₂⟫_ℝ = fderiv ℝ (fderiv ℝ ψ) x w₁ w₂ :=
    fun w₁ w₂ ↦ by rw [hcomp]; simp [dualInv]
  rw [heval u v, heval v u]
  exact IsSymmSndFDerivAt.eq (hψ.isSymmSndFDerivAt (by simp)) u v

private def matrixRowCLM (n : ℕ) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ M i j
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl } 1
    (fun M ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul]
      calc ∑ j : Fin n, ‖M i j‖ ^ 2
          = ∑ j : Fin n, M i j * M i j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
        _ ≤ ∑ k : Fin n, ∑ j : Fin n, M k j * M k j :=
            Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
              (Finset.mem_univ i))

private def entriesToMatrixCLM (n : ℕ) :
    (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.mkContinuous (Matrix.ofLinearEquiv ℝ).toLinearMap (n : ℝ) (fun A ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, mul_pow]
    have hbd : ∀ i j : Fin n, A i j * A i j ≤ ‖A‖ ^ 2 := fun i j ↦ by
      rw [← sq]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)) 2
    calc ∑ i : Fin n, ∑ j : Fin n, A i j * A i j
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖A‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hbd i j
      _ = (n : ℝ) ^ 2 * ‖A‖ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)

private theorem integrable_of_continuousOn_frontier {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : ContinuousOn f (frontier Ω)) :
    Integrable f (surfaceMeasure (interior Ω)) := by
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surface_interior hn hΩ
  obtain ⟨C, hC⟩ := (isCompact_frontier_of_compactSmooth hΩ).exists_bound_of_continuousOn hf
  have haesm : AEStronglyMeasurable f (surfaceMeasure (interior Ω)) := by
    rw [surfaceMeasure_def]
    exact (hΩ.frontier_interior.symm ▸ hf).aestronglyMeasurable isClosed_frontier.measurableSet
  refine (integrable_const C).mono' haesm ?_
  filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
  exact hC x (hΩ.frontier_interior ▸ hx)

private theorem integrable_matrix_of_continuousOn_frontier (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M (frontier Ω)) :
    Integrable M (surfaceMeasure (interior Ω)) := by
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surface_interior hn hΩ
  obtain ⟨C, hC⟩ := (isCompact_frontier_of_compactSmooth hΩ).exists_bound_of_continuousOn hM
  have hM_int : ContinuousOn (fun x i j ↦ M x i j) (frontier (interior Ω)) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply_apply i j).comp_continuousOn (hΩ.frontier_interior.symm ▸ hM)
  have haesm : AEStronglyMeasurable M (surfaceMeasure (interior Ω)) := by
    rw [surfaceMeasure_def]
    have hcomp : M = (entriesToMatrixCLM n) ∘ fun x i j ↦ M x i j :=
      funext fun _ ↦ by ext _ _; rfl
    rw [hcomp]
    exact (entriesToMatrixCLM n).continuous.comp_aestronglyMeasurable
      (hM_int.aestronglyMeasurable isClosed_frontier.measurableSet)
  refine (integrable_const C).mono' haesm ?_
  filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
  exact hC x (hΩ.frontier_interior ▸ hx)

private theorem integrable_boundaryMeanCurvature_mul_inner_of_continuousOn (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContinuousOn X (frontier Ω)) :
    Integrable (fun x ↦ boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
      (surfaceMeasure (interior Ω)) := by
  have hc : ContinuousOn (fun x ↦ ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ) (frontier Ω) :=
    hX.inner (hΩ.continuousOn_boundaryOutwardUnitNormal hn)
  obtain ⟨C, hC⟩ := (isCompact_frontier_of_compactSmooth hΩ).exists_bound_of_continuousOn hc
  have haesm : AEStronglyMeasurable
      (fun x ↦ boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
      (surfaceMeasure (interior Ω)) := by
    refine (integrable_boundaryMeanCurvature hn hΩ).aestronglyMeasurable.mul ?_
    rw [surfaceMeasure_def]
    exact (hΩ.frontier_interior.symm ▸ hc).aestronglyMeasurable isClosed_frontier.measurableSet
  refine (((integrable_boundaryMeanCurvature hn hΩ).norm.mul_const (max C 0)).mono' haesm ?_)
  filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hC x (hΩ.frontier_interior ▸ hx)).trans (le_max_left C 0))
    (abs_nonneg _)

private theorem exists_contDiffOn_cutoff_eqOn_frontier {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {k : ℕ∞} {u : EuclideanSpace ℝ (Fin n) → F} (hu : ContDiffOn ℝ k u W) :
    ∃ uCut : EuclideanSpace ℝ (Fin n) → F,
      ContDiff ℝ k uCut ∧ HasCompactSupport uCut ∧ ∀ x ∈ frontier Ω, uCut =ᶠ[𝓝 x] u := by
  obtain ⟨χ, hχ_cmd, hχ_eq1, hχ_supp, hχ_W, _⟩ :=
    (isCompact_frontier_of_compactSmooth hΩ).exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) hW hsub
  have hχ_cd : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp hχ_cmd
  let uCut : EuclideanSpace ℝ (Fin n) → F := fun x ↦ χ x • u x
  have huCut_cd : ContDiff ℝ k uCut := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxW : x ∈ W
    · exact ((hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).smul
        (hu.contDiffAt (hW.mem_nhds hxW))
    · have hev : uCut =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h ↦ hxW (hχ_W h)]
          with y hy
        simp [uCut, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨uCut, huCut_cd, HasCompactSupport.of_support_subset_isCompact hχ_supp fun y hy ↦
    subset_tsupport χ fun h0 ↦ hy (by simp [uCut, h0]), fun x hx ↦ ?_⟩
  filter_upwards [mem_nhdsSet_iff_forall.mp hχ_eq1 x hx] with y hy
  simp [uCut, hy]

private theorem boundaryTangentialDiv_sum {ι : Type*} (s : Finset ι)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {X : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ∀ i ∈ s, DifferentiableAt ℝ (X i) x) :
    boundaryTangentialDiv Ω (fun y ↦ ∑ i ∈ s, X i y) x =
      ∑ i ∈ s, boundaryTangentialDiv Ω (X i) x := by
  simp_rw [boundaryTangentialDiv_apply]
  rw [divVec_sum s hX, fderiv_fun_sum hX, sum_apply, inner_sum, Finset.sum_sub_distrib]

private theorem boundaryTangentialDiv_congr_nhds (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {X₁ X₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (h : X₁ =ᶠ[𝓝 x] X₂) :
    boundaryTangentialDiv Ω X₁ x = boundaryTangentialDiv Ω X₂ x := by
  rw [boundaryTangentialDiv_apply, boundaryTangentialDiv_apply,
    divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
    divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ), h.fderiv_eq]

private theorem vecMulVec_toEuclideanLin (a b v : EuclideanSpace ℝ (Fin n)) :
    (Matrix.vecMulVec a b).toEuclideanLin v = ⟪b, v⟫_ℝ • a := by
  ext i
  rw [Matrix.toLpLin_apply]
  change ((Matrix.vecMulVec a b).mulVec v.ofLp) i = ⟪b, v⟫_ℝ * a i
  rw [Matrix.mulVec_apply_eq_sum, euclid_inner_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.vecMulVec_apply]; ring

private theorem differentiableAt_vecMulVec {x : EuclideanSpace ℝ (Fin n)}
    {v w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    DifferentiableAt ℝ (fun y ↦ Matrix.vecMulVec (v y) (w y)) x := by
  have hcomp : (fun y ↦ Matrix.vecMulVec (v y) (w y)) =
      (entriesToMatrixCLM n) ∘ fun y i j ↦ v y i * w y j := funext fun y ↦ by ext i j; rfl
  rw [hcomp]
  exact (entriesToMatrixCLM n).differentiableAt.comp x
    (differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hw))

private theorem contDiffOn_vecMulVec {W : Set (EuclideanSpace ℝ (Fin n))} {k : WithTop ℕ∞}
    {v w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffOn ℝ k v W) (hw : ContDiffOn ℝ k w W) :
    ContDiffOn ℝ k (fun y ↦ Matrix.vecMulVec (v y) (w y)) W := by
  have hcomp : (fun y ↦ Matrix.vecMulVec (v y) (w y)) =
      (entriesToMatrixCLM n) ∘ fun y i j ↦ v y i * w y j := funext fun y ↦ by ext i j; rfl
  rw [hcomp]
  exact (entriesToMatrixCLM n).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hw))

private theorem transpose_toEuclideanLin_eq_sum (M : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    Mᵀ.toEuclideanLin w = ∑ i : Fin n, w i • matrixRowCLM n i M := by
  ext j
  rw [Matrix.toLpLin_apply, euclid_sum_apply]
  change (Mᵀ.mulVec w.ofLp) j = ∑ i : Fin n, (w i • matrixRowCLM n i M) j
  rw [Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change M i j * w i = w i * M i j; ring

private theorem contDiffOn_transpose_toEuclideanLin {W : Set (EuclideanSpace ℝ (Fin n))}
    {k : WithTop ℕ∞} {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hM : ContDiffOn ℝ k M W) (hw : ContDiffOn ℝ k w W) :
    ContDiffOn ℝ k (fun y ↦ (M y)ᵀ.toEuclideanLin (w y)) W := by
  rw [show (fun y ↦ (M y)ᵀ.toEuclideanLin (w y)) =
      fun y ↦ ∑ i : Fin n, w y i • matrixRowCLM n i (M y) from
    funext fun y ↦ transpose_toEuclideanLin_eq_sum (M y) (w y)]
  exact ContDiffOn.sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hw).smul
      ((matrixRowCLM n i).contDiff.comp_contDiffOn hM)

private theorem exists_normalProjGradExtension (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ 2 ψ W) :
    ∃ N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ∞ N ∧
      (∀ x ∈ frontier (interior Ω), N x = boundaryOutwardUnitNormal Ω x) ∧
      (∀ x, IsOutwardNormalExtensionAt Ω N x) ∧
      ContDiffOn ℝ 1 (fun y ↦ spatialGrad ψ y - ⟪N y, spatialGrad ψ y⟫_ℝ • N y) W := by
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
    exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
  have hsg_cd : ContDiffOn ℝ 1 (spatialGrad ψ) W :=
    contDiffOn_spatialGrad_of_open hW hψ (m := 1) (by norm_num)
  have hw_cd : ContDiffOn ℝ 1
      (fun y ↦ spatialGrad ψ y - ⟪N y, spatialGrad ψ y⟫_ℝ • N y) W :=
    hsg_cd.sub (((hN_cd.of_le (by simp)).contDiffOn.inner ℝ hsg_cd).smul
      (hN_cd.of_le (by simp)).contDiffOn)
  exact ⟨N, hN_cd, hN_eq, fun x ↦ (isOutwardNormalExtensionAt_iff _ _ _).mpr
    ⟨(hN_cd.differentiable (by simp)) x, Filter.Eventually.of_forall hN_eq⟩, hw_cd⟩

private theorem fderiv_normalProjGrad {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hψ : ContDiffAt ℝ 2 ψ x) (hN : DifferentiableAt ℝ N x) (u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ spatialGrad ψ y - ⟪N y, spatialGrad ψ y⟫_ℝ • N y) x u =
      fderiv ℝ (spatialGrad ψ) x u -
        (⟪fderiv ℝ N x u, spatialGrad ψ x⟫_ℝ + ⟪N x, fderiv ℝ (spatialGrad ψ) x u⟫_ℝ) • N x -
        ⟪N x, spatialGrad ψ x⟫_ℝ • fderiv ℝ N x u := by
  have hsg : DifferentiableAt ℝ (spatialGrad ψ) x :=
    (contDiffAt_spatialGrad hψ (m := 1) (by norm_num)).differentiableAt (by simp)
  have hinn : HasFDerivAt (fun y ↦ ⟪N y, spatialGrad ψ y⟫_ℝ)
      ((innerSL ℝ (N x)).comp (fderiv ℝ (spatialGrad ψ) x) +
        (innerSL ℝ (spatialGrad ψ x)).comp (fderiv ℝ N x)) x := by
    convert hN.hasFDerivAt.inner ℝ hsg.hasFDerivAt using 1
    ext z; simp [real_inner_comm]
  have hfd := (hsg.hasFDerivAt.sub (hinn.smul hN.hasFDerivAt)).fderiv
  rw [show (fun y ↦ spatialGrad ψ y - ⟪N y, spatialGrad ψ y⟫_ℝ • N y) =
      spatialGrad ψ - (fun y ↦ ⟪N y, spatialGrad ψ y⟫_ℝ) • N from rfl, hfd]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply]
  rw [real_inner_comm ((fderiv ℝ N x) u) (spatialGrad ψ x)]
  module

end AuxHelpers

/-! ### Scalar-Vector Product Rule for `boundaryTangentialDiv` -/

section ProductRuleScalar

variable {n : ℕ}

/-- Product rule for `boundaryTangentialDiv` with a scalar multiplier:
`div_∂Ω (f • X) = ⟨∇_∂Ω f, X⟩ + f * div_∂Ω X`. -/
theorem boundaryTangentialDiv_smul (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hX : DifferentiableAt ℝ X x) :
    boundaryTangentialDiv Ω (fun y ↦ f y • X y) x =
      ⟪tangentialGrad Ω f x, X x⟫_ℝ + f x * boundaryTangentialDiv Ω X x := by
  set ν := boundaryOutwardUnitNormal Ω x
  have hfd : fderiv ℝ (fun y ↦ f y • X y) x ν =
      ⟪spatialGrad f x, ν⟫_ℝ • X x + f x • fderiv ℝ X x ν := by
    have h1 := (hf.hasFDerivAt.smul hX.hasFDerivAt).fderiv
    change fderiv ℝ (f • X) x ν = _
    rw [h1, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ← inner_gradient_left, ← spatialGrad_eq_gradient, add_comm]
  rw [boundaryTangentialDiv_apply, boundaryTangentialDiv_apply, divVec_smul_fun hf hX,
    ← spatialGrad_eq_gradient, hfd, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, tangentialGrad_eq_sub_normalDeriv, inner_sub_left,
    real_inner_smul_left, real_inner_comm (spatialGrad f x) ν]
  ring

end ProductRuleScalar

/-! ### Tangential Matrix Gradient (`∇_∂Ω u`) -/

section TangentialMatrixGrad

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Tangential Jacobian matrix `(tangentialMatrixGrad Ω u x) i j = ∂^Γ_j u_i(x)` of a vector
field `u : ℝⁿ → ℝⁿ` along `∂Ω` at `x`. -/
def tangentialMatrixGrad (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ boundaryTangentialDeriv Ω (fun y ↦ u y i) x (EuclideanSpace.single j 1)

theorem tangentialMatrixGrad_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentialMatrixGrad Ω u x =
      Matrix.of fun i j ↦
        boundaryTangentialDeriv Ω (fun y ↦ u y i) x (EuclideanSpace.single j 1) := by
  rw [tangentialMatrixGrad]

@[simp, grind =]
theorem tangentialMatrixGrad_apply (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    tangentialMatrixGrad Ω u x i j =
      boundaryTangentialDeriv Ω (fun y ↦ u y i) x (EuclideanSpace.single j 1) := by
  rw [tangentialMatrixGrad_def, Matrix.of_apply]

@[simp]
theorem tangentialMatrixGrad_interior (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentialMatrixGrad (interior Ω) u x = tangentialMatrixGrad Ω u x := by
  ext i j
  rw [tangentialMatrixGrad_apply, tangentialMatrixGrad_apply, boundaryTangentialDeriv_interior]

@[simp]
theorem tangentialMatrixGrad_zero (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentialMatrixGrad Ω (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 0 := by
  ext i j
  rw [tangentialMatrixGrad_apply]
  change boundaryTangentialDeriv Ω (fun _ ↦ (0 : ℝ)) x (EuclideanSpace.single j 1) = 0; simp

@[simp]
theorem tangentialMatrixGrad_const (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (c x : EuclideanSpace ℝ (Fin n)) :
    tangentialMatrixGrad Ω (fun _ ↦ c) x = 0 := by
  ext i j; simp [tangentialMatrixGrad_apply]

/-- Matrix-vector action of `tangentialMatrixGrad Ω u x` recovers `boundaryTangentialDeriv Ω u x`
at differentiability points of `u`. -/
theorem tangentialMatrixGrad_mulVec (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x)
    (v : EuclideanSpace ℝ (Fin n)) :
    (tangentialMatrixGrad Ω u x).toEuclideanLin v = boundaryTangentialDeriv Ω u x v := by
  ext i
  rw [Matrix.toLpLin_apply]
  change ((tangentialMatrixGrad Ω u x).mulVec v.ofLp) i = boundaryTangentialDeriv Ω u x v i
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [tangentialMatrixGrad_apply, boundaryTangentialDeriv_apply, fderiv_coord_apply hu i]
  have hlin : ∑ j : Fin n,
      fderiv ℝ u x (boundaryTangentialProj Ω x (EuclideanSpace.single j 1)) i * v j =
      fderiv ℝ u x (boundaryTangentialProj Ω x (∑ j : Fin n, v j • EuclideanSpace.single j 1))
        i := by
    rw [map_sum, map_sum, euclid_sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rw [hlin, sum_coord_smul_single]

/-- Right-projection factorization `∇_∂Ω u = (D u) (I - ν_out ⊗ ν_out)`. -/
theorem tangentialMatrixGrad_eq_gradMatrix_mul (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentialMatrixGrad Ω u x = gradMatrix u x *
      (1 - Matrix.vecMulVec (boundaryOutwardUnitNormal Ω x) (boundaryOutwardUnitNormal Ω x)) := by
  set ν := boundaryOutwardUnitNormal Ω x
  ext i j
  rw [tangentialMatrixGrad_apply, boundaryTangentialDeriv_apply, boundaryTangentialProj_apply,
    Matrix.mul_apply]
  have hfd_ν : fderiv ℝ (fun y ↦ u y i) x ν =
      ∑ k : Fin n, ν k * fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single k 1) := by
    conv_lhs => rw [← sum_coord_smul_single ν, map_sum]
    simp [map_smul, smul_eq_mul]
  have hinner : ⟪ν, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ν j := by
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [hinner, map_sub, map_smul, smul_eq_mul]
  change fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) -
      ν j * fderiv ℝ (fun y ↦ u y i) x ν = _
  rw [hfd_ν]
  simp_rw [Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, gradMatrix_apply,
    partialDeriv_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Intrinsic boundary invariance of `tangentialMatrixGrad`**: two vector fields
differentiable at `x ∈ frontier (interior Ω)` agreeing along `frontier (interior Ω)` near `x`
have equal tangential matrix gradients at `x`. -/
theorem tangentialMatrixGrad_eq_of_eqOn_frontier (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω))
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h₁ : DifferentiableAt ℝ u₁ x) (h₂ : DifferentiableAt ℝ u₂ x)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → u₁ y = u₂ y) :
    tangentialMatrixGrad Ω u₁ x = tangentialMatrixGrad Ω u₂ x := by
  ext i j
  rw [tangentialMatrixGrad_apply, tangentialMatrixGrad_apply]
  refine DFunLike.congr_fun (boundaryTangentialDeriv_eq_of_eqOn_frontier hn hΩ hx
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x h₁)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x h₂) ?_)
    (EuclideanSpace.single j 1)
  filter_upwards [heq] with y hy hmem
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (hy hmem)

theorem continuousOn_tangentialMatrixGrad (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : ContDiffOn ℝ 1 u W) :
    ContinuousOn (tangentialMatrixGrad Ω u) (frontier Ω) := by
  have hν : ContinuousOn (boundaryOutwardUnitNormal Ω) (frontier Ω) :=
    hΩ.continuousOn_boundaryOutwardUnitNormal hn
  have hmat : ContinuousOn (fun x ↦ entriesToMatrixCLM n fun i j ↦
      tangentialMatrixGrad Ω u x i j) (frontier Ω) := by
    refine (entriesToMatrixCLM n).continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_)
    have hui : ContDiffOn ℝ 1 (fun y ↦ u y i) W :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hu
    have hfd : ContinuousOn (fderiv ℝ (fun y ↦ u y i)) (frontier Ω) :=
      (hui.continuousOn_fderiv_of_isOpen hW le_rfl).mono hsub
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
    have hp : ContinuousOn (fun x ↦ boundaryTangentialProj Ω x ej) (frontier Ω) :=
      ((continuousOn_const : ContinuousOn (fun _ ↦ ej) _).sub
        ((hν.inner (𝕜 := ℝ) (continuousOn_const : ContinuousOn (fun _ ↦ ej) _)).smul hν)).congr
        fun x _ ↦ by simp [boundaryTangentialProj_apply]
    refine (hfd.clm_apply hp).congr fun x _ ↦ ?_
    rw [tangentialMatrixGrad_apply, boundaryTangentialDeriv_apply]
  exact hmat.congr fun x _ ↦ by ext i j; rfl

theorem integrable_tangentialMatrixGrad (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : ContDiffOn ℝ 1 u W) :
    Integrable (tangentialMatrixGrad Ω u) (surfaceMeasure (interior Ω)) :=
  integrable_matrix_of_continuousOn_frontier hn hΩ
    (continuousOn_tangentialMatrixGrad hn hΩ hW hsub hu)

end TangentialMatrixGrad

/-! ### Surface Matrix Divergence (`div_∂Ω M`) -/

section SurfaceMatrixDiv

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Row-wise tangential divergence `(surfaceMatrixDiv Ω M x) i = div_∂Ω (y ↦ M y i ·) x` of a
matrix field `M : ℝⁿ → Matrix (Fin n) (Fin n) ℝ` along `∂Ω`. -/
def surfaceMatrixDiv (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
    boundaryTangentialDiv Ω (fun y ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ M y i j) x

theorem surfaceMatrixDiv_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    surfaceMatrixDiv Ω M x = (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
      boundaryTangentialDiv Ω (fun y ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ M y i j) x := by
  rw [surfaceMatrixDiv]

@[simp, grind =]
theorem surfaceMatrixDiv_apply (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    surfaceMatrixDiv Ω M x i =
      boundaryTangentialDiv Ω (fun y ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ M y i j) x := by
  rw [surfaceMatrixDiv_def]; rfl

@[simp]
theorem surfaceMatrixDiv_interior (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    surfaceMatrixDiv (interior Ω) M x = surfaceMatrixDiv Ω M x := by
  ext i; rw [surfaceMatrixDiv_apply, surfaceMatrixDiv_apply, boundaryTangentialDiv_interior]

@[simp]
theorem surfaceMatrixDiv_zero (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    surfaceMatrixDiv Ω (0 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) x = 0 := by
  ext i
  rw [surfaceMatrixDiv_apply]
  change boundaryTangentialDiv Ω (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 0
  rw [boundaryTangentialDiv_zero]

@[simp]
theorem surfaceMatrixDiv_const (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    surfaceMatrixDiv Ω (fun _ ↦ A) x = 0 := by
  ext i; rw [surfaceMatrixDiv_apply, boundaryTangentialDiv_const]; rfl

theorem surfaceMatrixDiv_neg (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    surfaceMatrixDiv Ω (fun y ↦ -M y) x = -surfaceMatrixDiv Ω M x := by
  ext i
  have hrow : (fun y ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ (-M y) i j) =
      fun y ↦ -((WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ M y i j) :=
    funext fun y ↦ by ext j; rfl
  rw [surfaceMatrixDiv_apply, hrow, PiLp.neg_apply, surfaceMatrixDiv_apply]
  exact boundaryTangentialDiv_neg Ω _ x

theorem surfaceMatrixDiv_add (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {M₁ M₂ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h₁ : DifferentiableAt ℝ M₁ x)
    (h₂ : DifferentiableAt ℝ M₂ x) :
    surfaceMatrixDiv Ω (fun y ↦ M₁ y + M₂ y) x =
      surfaceMatrixDiv Ω M₁ x + surfaceMatrixDiv Ω M₂ x := by
  ext i
  have hrow : (fun y ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ (M₁ y + M₂ y) i j) =
      fun y ↦ matrixRowCLM n i (M₁ y) + matrixRowCLM n i (M₂ y) :=
    funext fun y ↦ by ext j; rfl
  rw [surfaceMatrixDiv_apply, hrow, PiLp.add_apply, surfaceMatrixDiv_apply,
    surfaceMatrixDiv_apply]
  exact boundaryTangentialDiv_add Ω ((matrixRowCLM n i).differentiableAt.comp x h₁)
    ((matrixRowCLM n i).differentiableAt.comp x h₂)

theorem surfaceMatrixDiv_const_smul (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hM : DifferentiableAt ℝ M x) :
    surfaceMatrixDiv Ω (fun y ↦ c • M y) x = c • surfaceMatrixDiv Ω M x := by
  ext i
  have hrow : (fun y ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ (c • M y) i j) =
      fun y ↦ c • matrixRowCLM n i (M y) := funext fun y ↦ by ext j; rfl
  rw [surfaceMatrixDiv_apply, hrow, PiLp.smul_apply, smul_eq_mul, surfaceMatrixDiv_apply]
  exact boundaryTangentialDiv_smul_const Ω c ((matrixRowCLM n i).differentiableAt.comp x hM)

/-- Product rule for `surfaceMatrixDiv` of a scalar times a matrix field:
`div_∂Ω (f • M) = M (∇_∂Ω f) + f • div_∂Ω M`. -/
theorem surfaceMatrixDiv_smul_fun (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hM : DifferentiableAt ℝ M x) :
    surfaceMatrixDiv Ω (fun y ↦ f y • M y) x =
      (M x).toEuclideanLin (tangentialGrad Ω f x) + f x • surfaceMatrixDiv Ω M x := by
  ext i
  have hr : DifferentiableAt ℝ (fun y ↦ matrixRowCLM n i (M y)) x :=
    (matrixRowCLM n i).differentiableAt.comp x hM
  have hrow : (fun y ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ (f y • M y) i j) =
      fun y ↦ f y • matrixRowCLM n i (M y) := funext fun y ↦ by ext j; rfl
  rw [surfaceMatrixDiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.toLpLin_apply, surfaceMatrixDiv_apply, hrow, boundaryTangentialDiv_smul Ω hf hr,
    euclid_inner_eq_sum]
  change (∑ j : Fin n, tangentialGrad Ω f x j * M x i j) +
      f x * boundaryTangentialDiv Ω (fun y ↦ matrixRowCLM n i (M y)) x =
    (M x).mulVec (tangentialGrad Ω f x).ofLp i +
      f x * boundaryTangentialDiv Ω (fun y ↦ matrixRowCLM n i (M y)) x
  rw [Matrix.mulVec_apply_eq_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Product rule for `surfaceMatrixDiv` of a rank-one outer product:
`div_∂Ω (v ⊗ w) = (∇_∂Ω v) w + (div_∂Ω w) • v`. -/
theorem surfaceMatrixDiv_vecMulVec (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {v w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    surfaceMatrixDiv Ω (fun y ↦ Matrix.vecMulVec (v y) (w y)) x =
      (tangentialMatrixGrad Ω v x).toEuclideanLin (w x) +
        boundaryTangentialDiv Ω w x • v x := by
  ext i
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv
  have hrow : (fun y ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦
      Matrix.vecMulVec (v y) (w y) i j) = fun y ↦ v y i • w y :=
    funext fun y ↦ by ext j; exact Matrix.vecMulVec_apply _ _ i j
  rw [surfaceMatrixDiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.toLpLin_apply, hrow, boundaryTangentialDiv_smul Ω hvi hw]
  change ⟪tangentialGrad Ω (fun y ↦ v y i) x, w x⟫_ℝ + v x i * boundaryTangentialDiv Ω w x =
    ((tangentialMatrixGrad Ω v x).mulVec (w x).ofLp) i + boundaryTangentialDiv Ω w x * v x i
  rw [euclid_inner_eq_sum, Matrix.mulVec_apply_eq_sum, mul_comm (v x i)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : tangentialGrad Ω (fun y ↦ v y i) x j =
      ⟪tangentialGrad Ω (fun y ↦ v y i) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [h1, inner_tangentialGrad_eq_boundaryTangentialDeriv Ω hvi, tangentialMatrixGrad_apply,
    mul_comm]

/-- **Intrinsic boundary invariance of `surfaceMatrixDiv`**: two matrix fields differentiable at
`x ∈ frontier (interior Ω)` agreeing along `frontier (interior Ω)` near `x` have equal surface
matrix divergences at `x`. -/
theorem surfaceMatrixDiv_eq_of_eqOn_frontier (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω))
    {M₁ M₂ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (h₁ : DifferentiableAt ℝ M₁ x) (h₂ : DifferentiableAt ℝ M₂ x)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → M₁ y = M₂ y) :
    surfaceMatrixDiv Ω M₁ x = surfaceMatrixDiv Ω M₂ x := by
  ext i
  rw [surfaceMatrixDiv_apply, surfaceMatrixDiv_apply]
  refine boundaryTangentialDiv_eq_of_eqOn_frontier hn hΩ hx
    ((matrixRowCLM n i).differentiableAt.comp x h₁)
    ((matrixRowCLM n i).differentiableAt.comp x h₂) ?_
  filter_upwards [heq] with y hy hmem; rw [hy hmem]

theorem continuousOn_surfaceMatrixDiv (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hM : ContDiffOn ℝ 1 M W) :
    ContinuousOn (surfaceMatrixDiv Ω M) (frontier Ω) := by
  have hν : ContinuousOn (boundaryOutwardUnitNormal Ω) (frontier Ω) :=
    hΩ.continuousOn_boundaryOutwardUnitNormal hn
  have hvec : ContinuousOn (fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦
      surfaceMatrixDiv Ω M x i) (frontier Ω) := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ ?_)
    have hfd : ContinuousOn (fderiv ℝ (fun y ↦ matrixRowCLM n i (M y))) (frontier Ω) :=
      (((matrixRowCLM n i).contDiff.comp_contDiffOn hM).continuousOn_fderiv_of_isOpen
        hW le_rfl).mono hsub
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hdiv : ContinuousOn (fun x ↦ divVec (fun y ↦ matrixRowCLM n i (M y)) x) (frontier Ω) :=
      (continuousOn_finsetSum Finset.univ fun j _ ↦
        (hfd.clm_apply (continuousOn_const : ContinuousOn (fun _ ↦ b j) _)).inner (𝕜 := ℝ)
          (continuousOn_const : ContinuousOn (fun _ ↦ b j) _)).congr fun x _ ↦
        divVec_eq_sum_orthonormalBasis b (fun y ↦ matrixRowCLM n i (M y)) x
    refine (hdiv.sub (hν.inner (𝕜 := ℝ) (hfd.clm_apply hν))).congr fun x _ ↦ ?_
    rw [surfaceMatrixDiv_apply, boundaryTangentialDiv_apply]; rfl
  exact hvec.congr fun x _ ↦ by ext i; rfl

theorem integrable_surfaceMatrixDiv (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hM : ContDiffOn ℝ 1 M W) :
    Integrable (surfaceMatrixDiv Ω M) (surfaceMeasure (interior Ω)) :=
  integrable_of_continuousOn_frontier hn hΩ (continuousOn_surfaceMatrixDiv hn hΩ hW hsub hM)

end SurfaceMatrixDiv

/-! ### Matrix-Vector Product Rule for `boundaryTangentialDiv` -/

section ProductRuleMatrix

variable {n : ℕ}

/-- Frobenius-duality product rule for `boundaryTangentialDiv`:
`div_∂Ω (Mᵀ w) = ⟨∇_∂Ω w, M⟩_F + ⟨div_∂Ω M, w⟩`. -/
theorem boundaryTangentialDiv_transpose_mulVec (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hM : DifferentiableAt ℝ M x)
    (hw : DifferentiableAt ℝ w x) :
    boundaryTangentialDiv Ω (fun y ↦ (M y)ᵀ.toEuclideanLin (w y)) x =
      ⟪tangentialMatrixGrad Ω w x, M x⟫_ℝ + ⟪surfaceMatrixDiv Ω M x, w x⟫_ℝ := by
  have hsum : (fun y ↦ (M y)ᵀ.toEuclideanLin (w y)) =
      fun y ↦ ∑ i : Fin n, w y i • matrixRowCLM n i (M y) :=
    funext fun y ↦ transpose_toEuclideanLin_eq_sum (M y) (w y)
  have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (fun y ↦ w y i • matrixRowCLM n i (M y)) x := fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hw).smul
      ((matrixRowCLM n i).differentiableAt.comp x hM)
  rw [hsum, boundaryTangentialDiv_sum Finset.univ Ω hdiff]
  have hterm : ∀ i : Fin n,
      boundaryTangentialDiv Ω (fun y ↦ w y i • matrixRowCLM n i (M y)) x =
        (∑ j : Fin n, tangentialMatrixGrad Ω w x i j * M x i j) +
          surfaceMatrixDiv Ω M x i * w x i := fun i ↦ by
    have hwi : DifferentiableAt ℝ (fun y ↦ w y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hw
    have hri : DifferentiableAt ℝ (fun y ↦ matrixRowCLM n i (M y)) x :=
      (matrixRowCLM n i).differentiableAt.comp x hM
    rw [boundaryTangentialDiv_smul Ω hwi hri, euclid_inner_eq_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : tangentialGrad Ω (fun y ↦ w y i) x j =
          ⟪tangentialGrad Ω (fun y ↦ w y i) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      rw [h1, inner_tangentialGrad_eq_boundaryTangentialDeriv Ω hwi, tangentialMatrixGrad_apply]
      rfl
    · rw [surfaceMatrixDiv_apply, mul_comm]; rfl
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Matrix.frobenius_real_inner_eq_sum_mul, euclid_inner_eq_sum]

end ProductRuleMatrix

/-! ### Surface Divergence of `∇_∂Ω ψ ⊗ ∇_∂Ω ψ` (`surfaceGradOuterDiv`) -/

section SurfaceGradOuterDiv

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Intrinsic, extension-independent tangential divergence of the rank-one tensor
`∇_∂Ω ψ ⊗ ∇_∂Ω ψ` along `∂Ω`:
`P_∂Ω(D(∇ψ) ∇_∂Ω ψ) - ⟨ν_out, ∇ψ⟩ S(∇_∂Ω ψ) - ⟨S(∇_∂Ω ψ), ∇_∂Ω ψ⟩ ν_out + (Δ_∂Ω ψ) ∇_∂Ω ψ`. -/
def surfaceGradOuterDiv (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let v := tangentialGrad Ω ψ x
  let ν := boundaryOutwardUnitNormal Ω x
  boundaryTangentialProj Ω x (fderiv ℝ (spatialGrad ψ) x v) -
    ⟪ν, spatialGrad ψ x⟫_ℝ • boundaryShapeOperator Ω x v -
    ⟪boundaryShapeOperator Ω x v, v⟫_ℝ • ν +
    surfaceLaplacian Ω ψ x • v

theorem surfaceGradOuterDiv_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    surfaceGradOuterDiv Ω ψ x =
      boundaryTangentialProj Ω x (fderiv ℝ (spatialGrad ψ) x (tangentialGrad Ω ψ x)) -
        ⟪boundaryOutwardUnitNormal Ω x, spatialGrad ψ x⟫_ℝ •
          boundaryShapeOperator Ω x (tangentialGrad Ω ψ x) -
        ⟪boundaryShapeOperator Ω x (tangentialGrad Ω ψ x), tangentialGrad Ω ψ x⟫_ℝ •
          boundaryOutwardUnitNormal Ω x +
        surfaceLaplacian Ω ψ x • tangentialGrad Ω ψ x := by
  rw [surfaceGradOuterDiv]

@[simp, grind =]
theorem surfaceGradOuterDiv_apply (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    surfaceGradOuterDiv Ω ψ x =
      boundaryTangentialProj Ω x (fderiv ℝ (spatialGrad ψ) x (tangentialGrad Ω ψ x)) -
        ⟪boundaryOutwardUnitNormal Ω x, spatialGrad ψ x⟫_ℝ •
          boundaryShapeOperator Ω x (tangentialGrad Ω ψ x) -
        ⟪boundaryShapeOperator Ω x (tangentialGrad Ω ψ x), tangentialGrad Ω ψ x⟫_ℝ •
          boundaryOutwardUnitNormal Ω x +
        surfaceLaplacian Ω ψ x • tangentialGrad Ω ψ x :=
  surfaceGradOuterDiv_def Ω ψ x

@[simp]
theorem surfaceGradOuterDiv_interior (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    surfaceGradOuterDiv (interior Ω) ψ = surfaceGradOuterDiv Ω ψ := by
  ext x i; simp [surfaceGradOuterDiv_apply]

/-- `surfaceGradOuterDiv Ω ψ x` equals `surfaceMatrixDiv Ω (y ↦ w y ⊗ w y) x` for any
differentiable local outward-normal extension `N` and `w y = ∇ψ y - ⟨N y, ∇ψ y⟩ N y`. -/
theorem surfaceGradOuterDiv_eq_surfaceMatrixDiv_extension (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hN : IsOutwardNormalExtensionAt Ω N x) :
    surfaceGradOuterDiv Ω ψ x =
      surfaceMatrixDiv Ω
        (fun y ↦ Matrix.vecMulVec
          (spatialGrad ψ y - ⟪N y, spatialGrad ψ y⟫_ℝ • N y)
          (spatialGrad ψ y - ⟪N y, spatialGrad ψ y⟫_ℝ • N y)) x := by
  set ν := boundaryOutwardUnitNormal Ω x
  set v := tangentialGrad Ω ψ x
  set S := boundaryShapeOperator Ω x
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ spatialGrad ψ y - ⟪N y, spatialGrad ψ y⟫_ℝ • N y
  have hN_diff : DifferentiableAt ℝ N x := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN).1
  have hNx : N x = ν := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN).2.self_of_nhds hx
  have hsg_diff : DifferentiableAt ℝ (spatialGrad ψ) x :=
    (contDiffAt_spatialGrad hψ (m := 1) (by norm_num)).differentiableAt (by simp)
  have hw_diff : DifferentiableAt ℝ w x :=
    hsg_diff.sub ((hN_diff.inner ℝ hsg_diff).smul hN_diff)
  have hwx : w x = v := by simp only [w, hNx, tangentialGrad_eq_sub_normalDeriv, v, ν]
  have hS_eq : fderiv ℝ N x v = S v := by
    dsimp only [S]
    rw [boundaryShapeOperator_eq_of_extension hn hΩ hx hN, boundaryTangentialDeriv_apply,
      boundaryTangentialProj_tangentialGrad hn hΩ]
  have hS_sg : ⟪S v, spatialGrad ψ x⟫_ℝ = ⟪S v, v⟫_ℝ := by
    conv_lhs => rw [spatialGrad_eq_tangentialGrad_add_normal Ω ψ x]
    rw [inner_add_right, real_inner_smul_right,
      inner_boundaryShapeOperator_boundaryOutwardUnitNormal, mul_zero, add_zero]
  have hM_eq : (fun y ↦ Matrix.vecMulVec (w y) (w y)) =
      fun y ↦ Matrix.vecMulVec
        ((spatialGrad ψ y).ofLp - ⟪N y, spatialGrad ψ y⟫_ℝ • (N y).ofLp)
        ((spatialGrad ψ y).ofLp - ⟪N y, spatialGrad ψ y⟫_ℝ • (N y).ofLp) :=
    funext fun y ↦ by ext i j; rfl
  rw [← hM_eq, surfaceMatrixDiv_vecMulVec Ω hw_diff hw_diff,
    tangentialMatrixGrad_mulVec Ω hw_diff, boundaryTangentialDeriv_apply, hwx,
    boundaryTangentialProj_tangentialGrad hn hΩ, fderiv_normalProjGrad hψ hN_diff v, hNx, hS_eq,
    hS_sg, ← surfaceLaplacian_eq_boundaryTangentialDiv_extension hn hΩ hx hψ hN,
    surfaceGradOuterDiv_apply, boundaryTangentialProj_apply]
  module

/-- Normal component of `surfaceGradOuterDiv Ω ψ x`:
`⟨surfaceGradOuterDiv Ω ψ x, ν_out⟩ = -⟨S (∇_∂Ω ψ), ∇_∂Ω ψ⟩`. -/
theorem inner_surfaceGradOuterDiv_outwardUnitNormal (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (interior Ω)) :
    ⟪surfaceGradOuterDiv Ω ψ x, boundaryOutwardUnitNormal Ω x⟫_ℝ =
      -⟪boundaryShapeOperator Ω x (tangentialGrad Ω ψ x), tangentialGrad Ω ψ x⟫_ℝ := by
  have hν : ‖boundaryOutwardUnitNormal Ω x‖ = 1 := norm_boundaryOutwardUnitNormal hn hΩ hx
  rw [surfaceGradOuterDiv_apply, inner_add_left, inner_sub_left, inner_sub_left,
    inner_boundaryTangentialProj_boundaryOutwardUnitNormal hn hΩ hx, real_inner_smul_left,
    inner_boundaryShapeOperator_boundaryOutwardUnitNormal, mul_zero, sub_zero, zero_sub,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
    real_inner_smul_left, inner_tangentialGrad_outwardUnitNormal hn hΩ ψ hx, mul_zero, add_zero]

/-- Gradient-of-energy identity for `surfaceGradOuterDiv`:
`surfaceGradOuterDiv Ω ψ x = ∇_∂Ω (‖w‖² / 2) + (Δ_∂Ω ψ) ∇_∂Ω ψ - ⟨S ∇_∂Ω ψ, ∇_∂Ω ψ⟩ ν_out`. -/
theorem surfaceGradOuterDiv_eq_tangentialGrad_half_sq (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hN : IsOutwardNormalExtensionAt Ω N x) :
    surfaceGradOuterDiv Ω ψ x =
      tangentialGrad Ω
        (fun y ↦ (1 / 2 : ℝ) *
          ‖spatialGrad ψ y - ⟪N y, spatialGrad ψ y⟫_ℝ • N y‖ ^ 2) x +
        surfaceLaplacian Ω ψ x • tangentialGrad Ω ψ x -
        ⟪boundaryShapeOperator Ω x (tangentialGrad Ω ψ x), tangentialGrad Ω ψ x⟫_ℝ •
          boundaryOutwardUnitNormal Ω x := by
  set ν := boundaryOutwardUnitNormal Ω x
  set v := tangentialGrad Ω ψ x
  set S := boundaryShapeOperator Ω x
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ spatialGrad ψ y - ⟪N y, spatialGrad ψ y⟫_ℝ • N y
  have hN_diff : DifferentiableAt ℝ N x := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN).1
  have hNx : N x = ν := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN).2.self_of_nhds hx
  have hsg_diff : DifferentiableAt ℝ (spatialGrad ψ) x :=
    (contDiffAt_spatialGrad hψ (m := 1) (by norm_num)).differentiableAt (by simp)
  have hw_diff : DifferentiableAt ℝ w x :=
    hsg_diff.sub ((hN_diff.inner ℝ hsg_diff).smul hN_diff)
  have hwx : w x = v := by simp only [w, hNx, tangentialGrad_eq_sub_normalDeriv, v, ν]
  have hhalf_diff : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖w y‖ ^ 2) x :=
    (hw_diff.norm_sq ℝ).const_mul (1 / 2 : ℝ)
  have hgrad_half : tangentialGrad Ω (fun y ↦ (1 / 2 : ℝ) * ‖w y‖ ^ 2) x =
      boundaryTangentialProj Ω x (fderiv ℝ (spatialGrad ψ) x v) -
        ⟪ν, spatialGrad ψ x⟫_ℝ • S v := by
    refine ext_inner_right ℝ fun z ↦ ?_
    have hfd_norm : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖w y‖ ^ 2)
        ((innerSL ℝ (w x)).comp (fderiv ℝ w x)) x := by
      refine ((hw_diff.hasFDerivAt.norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext u
      simp [smul_apply]
    have hvν : ⟪v, ν⟫_ℝ = 0 := inner_tangentialGrad_outwardUnitNormal hn hΩ ψ hx
    have hSz : fderiv ℝ N x (boundaryTangentialProj Ω x z) = S z := by
      dsimp only [S]
      rw [boundaryShapeOperator_eq_of_extension hn hΩ hx hN, boundaryTangentialDeriv_apply]
    rw [inner_tangentialGrad_eq_boundaryTangentialDeriv Ω hhalf_diff z,
      boundaryTangentialDeriv_apply, hfd_norm.fderiv, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, hwx, fderiv_normalProjGrad hψ hN_diff, hNx, hSz, inner_sub_right,
      inner_sub_right, real_inner_smul_right, hvν, mul_zero, sub_zero, real_inner_smul_right,
      real_inner_comm (fderiv ℝ (spatialGrad ψ) x (boundaryTangentialProj Ω x z)) v,
      fderiv_spatialGrad_inner_symm hψ _ v, inner_sub_left, real_inner_smul_left,
      inner_boundaryTangentialProj_left, inner_boundaryShapeOperator_left]
  rw [hgrad_half, surfaceGradOuterDiv_apply]
  module

/-- **Intrinsic boundary invariance of `surfaceGradOuterDiv`**: two `C²` scalar functions at
`x ∈ frontier (interior Ω)` agreeing along `frontier (interior Ω)` near `x` have equal
`surfaceGradOuterDiv` at `x`. -/
theorem surfaceGradOuterDiv_eq_of_eqOn_frontier (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : ContDiffAt ℝ 2 ψ₁ x) (h₂ : ContDiffAt ℝ 2 ψ₂ x)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → ψ₁ y = ψ₂ y) :
    surfaceGradOuterDiv Ω ψ₁ x = surfaceGradOuterDiv Ω ψ₂ x := by
  obtain ⟨N, hN⟩ := exists_isOutwardNormalExtensionAt hn hΩ (x := x)
  rw [surfaceGradOuterDiv_eq_surfaceMatrixDiv_extension hn hΩ hx h₁ hN,
    surfaceGradOuterDiv_eq_surfaceMatrixDiv_extension hn hΩ hx h₂ hN]
  have hN_diff : DifferentiableAt ℝ N x := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN).1
  have hN_eq := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN).2
  have hw_diff : ∀ {ψ}, ContDiffAt ℝ 2 ψ x → DifferentiableAt ℝ
      (fun y ↦ spatialGrad ψ y - ⟪N y, spatialGrad ψ y⟫_ℝ • N y) x := fun hψ ↦
    ((contDiffAt_spatialGrad hψ (m := 1) (by norm_num)).differentiableAt (by simp)).sub
      ((hN_diff.inner ℝ ((contDiffAt_spatialGrad hψ (m := 1) (by norm_num)).differentiableAt
        (by simp))).smul hN_diff)
  refine surfaceMatrixDiv_eq_of_eqOn_frontier hn hΩ hx
    (differentiableAt_vecMulVec (hw_diff h₁) (hw_diff h₁))
    (differentiableAt_vecMulVec (hw_diff h₂) (hw_diff h₂)) ?_
  have hψ1_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ₁ y :=
    (h₁.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hψ2_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ₂ y :=
    (h₂.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  filter_upwards [eventually_eventually_nhds.mpr heq, hψ1_ev, hψ2_ev, hN_eq] with
      y hy_eq hy₁ hy₂ hyN hy_fr
  have htg : tangentialGrad Ω ψ₁ y = tangentialGrad Ω ψ₂ y :=
    tangentialGrad_eq_of_eqOn_frontier hn hΩ hy_fr hy₁ hy₂ hy_eq
  have hw_eq : spatialGrad ψ₁ y - ⟪N y, spatialGrad ψ₁ y⟫_ℝ • N y =
      spatialGrad ψ₂ y - ⟪N y, spatialGrad ψ₂ y⟫_ℝ • N y := by
    rw [hyN hy_fr, ← tangentialGrad_eq_sub_normalDeriv, ← tangentialGrad_eq_sub_normalDeriv, htg]
  ext i j
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i * v j) hw_eq

theorem continuousOn_surfaceGradOuterDiv (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ 2 ψ W) :
    ContinuousOn (surfaceGradOuterDiv Ω ψ) (frontier Ω) := by
  obtain ⟨N, _, _, hN_ext, hw_cd⟩ := exists_normalProjGradExtension hn hΩ hW hψ
  refine (continuousOn_surfaceMatrixDiv hn hΩ hW hsub (contDiffOn_vecMulVec hw_cd hw_cd)).congr
    fun x hx ↦ ?_
  rw [surfaceGradOuterDiv_eq_surfaceMatrixDiv_extension hn hΩ.isSmoothBoundedDomain_interior
    (hΩ.frontier_interior.symm ▸ hx) (hψ.contDiffAt (hW.mem_nhds (hsub hx))) (hN_ext x)]
  congr 1

theorem integrable_surfaceGradOuterDiv (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ 2 ψ W) :
    Integrable (surfaceGradOuterDiv Ω ψ) (surfaceMeasure (interior Ω)) :=
  integrable_of_continuousOn_frontier hn hΩ (continuousOn_surfaceGradOuterDiv hn hΩ hW hsub hψ)

end SurfaceGradOuterDiv

/-! ### Closed-Surface Integration by Parts (`C¹` Divergence Upgrade and Identities) -/

section ClosedSurfaceIBP

variable {n : ℕ}

/-- **Integrability of `boundaryTangentialDiv`** for vector fields `C¹` on an open neighborhood
of `frontier Ω`. -/
theorem integrable_boundaryTangentialDiv_of_contDiffOn (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ 1 X W) :
    Integrable (boundaryTangentialDiv Ω X) (surfaceMeasure (interior Ω)) := by
  obtain ⟨XCut, hXCut_cd, _, hXCut_eq⟩ :=
    exists_contDiffOn_cutoff_eqOn_frontier hΩ hW hsub hX
  refine (integrable_boundaryTangentialDiv hn hΩ hXCut_cd).congr ?_
  filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
  exact boundaryTangentialDiv_congr_nhds Ω (hXCut_eq x (hΩ.frontier_interior ▸ hx))

/-- **Surface Divergence Theorem for `C¹` Vector Fields** on an open neighborhood of `frontier Ω`:
cuts off `X` to global compactly supported `C¹`, mollifies via
`ContDiff.exists_testFunction_dist_le_and_dist_fderiv_le`, applies
`integral_boundaryTangentialDiv_eq`, and passes to the limit on `surfaceMeasure (interior Ω)`. -/
theorem integral_boundaryTangentialDiv_eq_of_contDiffOn (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ 1 X W) :
    ∫ x, boundaryTangentialDiv Ω X x ∂surfaceMeasure (interior Ω) =
      ∫ x, boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ
        ∂surfaceMeasure (interior Ω) := by
  set μ := surfaceMeasure (interior Ω)
  have : IsFiniteMeasure μ := isFiniteMeasure_surface_interior hn hΩ
  obtain ⟨XCut, hXCut_cd, hXCut_supp, hXCut_eq⟩ :=
    exists_contDiffOn_cutoff_eqOn_frontier hΩ hW hsub hX
  have hae_div : boundaryTangentialDiv Ω X =ᵐ[μ] boundaryTangentialDiv Ω XCut := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    exact (boundaryTangentialDiv_congr_nhds Ω (hXCut_eq x (hΩ.frontier_interior ▸ hx))).symm
  have hae_rhs :
      (fun x ↦ boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ) =ᵐ[μ]
        fun x ↦ boundaryMeanCurvature Ω x * ⟪XCut x, boundaryOutwardUnitNormal Ω x⟫_ℝ := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [(hXCut_eq x (hΩ.frontier_interior ▸ hx)).self_of_nhds]
  rw [integral_congr_ae hae_div, integral_congr_ae hae_rhs]
  set L := ∫ x, boundaryTangentialDiv Ω XCut x ∂μ
  set R := ∫ x, boundaryMeanCurvature Ω x * ⟪XCut x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂μ
  set K := ((n : ℝ) + 1) * μ.real univ + ∫ x, ‖boundaryMeanCurvature Ω x‖ ∂μ
  have hK_nn : 0 ≤ K :=
    add_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
      (integral_nonneg fun _ ↦ norm_nonneg _)
  have hbound : ∀ ε : ℝ, 0 < ε → |L - R| ≤ K * ε := fun ε hε ↦ by
    have hsub_top : cthickening (1 : ℝ) (tsupport XCut) ⊆
        (⊤ : Opens (EuclideanSpace ℝ (Fin n))) := subset_univ _
    obtain ⟨φ, _, hφ_approx⟩ := hXCut_cd.exists_testFunction_dist_le_and_dist_fderiv_le
      hXCut_supp Subset.rfl one_pos hsub_top hε
    let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := φ
    have hΦ_eq : ∫ x, boundaryTangentialDiv Ω Φ x ∂μ =
        ∫ x, boundaryMeanCurvature Ω x * ⟪Φ x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂μ :=
      integral_boundaryTangentialDiv_eq hn hΩ (φ.contDiff.of_le (by simp))
    have hInt_Xdiv := integrable_boundaryTangentialDiv hn hΩ hXCut_cd
    have hInt_Φdiv := integrable_boundaryTangentialDiv hn hΩ (φ.contDiff.of_le (by simp))
    have hInt_Xrhs := integrable_boundaryMeanCurvature_mul_inner_of_continuousOn hn hΩ
      hXCut_cd.continuous.continuousOn
    have hInt_Φrhs := integrable_boundaryMeanCurvature_mul_inner_of_continuousOn hn hΩ
      (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 Φ).continuous.continuousOn
    have hpt1 : ∀ x ∈ frontier (interior Ω),
        ‖boundaryTangentialDiv Ω XCut x - boundaryTangentialDiv Ω Φ x‖ ≤
          ((n : ℝ) + 1) * ε := fun x hx ↦ by
      set ν := boundaryOutwardUnitNormal Ω x
      have hν : ‖ν‖ = 1 := norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx
      have hfd_le : ‖fderiv ℝ XCut x - fderiv ℝ Φ x‖ ≤ ε := by
        simpa only [dist_comm, dist_eq_norm] using (hφ_approx x).2
      let b := EuclideanSpace.basisFun (Fin n) ℝ
      have hdiv_le : |divVec XCut x - divVec Φ x| ≤ (n : ℝ) * ε := by
        rw [divVec_eq_sum_orthonormalBasis b, divVec_eq_sum_orthonormalBasis b,
          ← Finset.sum_sub_distrib]
        calc |∑ i : Fin n, (⟪fderiv ℝ XCut x (b i), b i⟫_ℝ - ⟪fderiv ℝ Φ x (b i), b i⟫_ℝ)|
            ≤ ∑ i : Fin n, |⟪(fderiv ℝ XCut x - fderiv ℝ Φ x) (b i), b i⟫_ℝ| := by
              simp_rw [← inner_sub_left]; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum fun i _ ↦ by
              have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
              calc |⟪(fderiv ℝ XCut x - fderiv ℝ Φ x) (b i), b i⟫_ℝ|
                  = ‖⟪(fderiv ℝ XCut x - fderiv ℝ Φ x) (b i), b i⟫_ℝ‖ :=
                    (Real.norm_eq_abs _).symm
                _ ≤ ‖(fderiv ℝ XCut x - fderiv ℝ Φ x) (b i)‖ * ‖b i‖ := norm_inner_le_norm _ _
                _ ≤ (‖fderiv ℝ XCut x - fderiv ℝ Φ x‖ * ‖b i‖) * ‖b i‖ :=
                    mul_le_mul_of_nonneg_right ((fderiv ℝ XCut x - fderiv ℝ Φ x).le_opNorm _)
                      (norm_nonneg _)
                _ ≤ ε := by rw [hbi, mul_one, mul_one]; exact hfd_le
          _ = (n : ℝ) * ε := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hnorm_le : |⟪ν, fderiv ℝ XCut x ν⟫_ℝ - ⟪ν, fderiv ℝ Φ x ν⟫_ℝ| ≤ ε := by
        rw [← inner_sub_right]
        calc ‖⟪ν, (fderiv ℝ XCut x - fderiv ℝ Φ x) ν⟫_ℝ‖
            ≤ ‖ν‖ * ‖(fderiv ℝ XCut x - fderiv ℝ Φ x) ν‖ := norm_inner_le_norm _ _
          _ ≤ ‖ν‖ * (‖fderiv ℝ XCut x - fderiv ℝ Φ x‖ * ‖ν‖) :=
              mul_le_mul_of_nonneg_left ((fderiv ℝ XCut x - fderiv ℝ Φ x).le_opNorm ν)
                (norm_nonneg _)
          _ ≤ ε := by rw [hν, mul_one, one_mul]; exact hfd_le
      rw [boundaryTangentialDiv_apply, boundaryTangentialDiv_apply, Real.norm_eq_abs]
      calc |(divVec XCut x - ⟪ν, fderiv ℝ XCut x ν⟫_ℝ) -
            (divVec Φ x - ⟪ν, fderiv ℝ Φ x ν⟫_ℝ)|
          = |(divVec XCut x - divVec Φ x) -
              (⟪ν, fderiv ℝ XCut x ν⟫_ℝ - ⟪ν, fderiv ℝ Φ x ν⟫_ℝ)| := by ring_nf
        _ ≤ |divVec XCut x - divVec Φ x| + |⟪ν, fderiv ℝ XCut x ν⟫_ℝ - ⟪ν, fderiv ℝ Φ x ν⟫_ℝ| :=
            abs_sub _ _
        _ ≤ (n : ℝ) * ε + ε := add_le_add hdiv_le hnorm_le
        _ = ((n : ℝ) + 1) * ε := by ring
    have hdiff1 :
        |L - ∫ x, boundaryTangentialDiv Ω Φ x ∂μ| ≤ ((n : ℝ) + 1) * ε * μ.real univ := by
      rw [← integral_sub hInt_Xdiv hInt_Φdiv, ← Real.norm_eq_abs]
      calc ‖∫ x, (boundaryTangentialDiv Ω XCut x - boundaryTangentialDiv Ω Φ x) ∂μ‖
          ≤ ∫ x, ‖boundaryTangentialDiv Ω XCut x - boundaryTangentialDiv Ω Φ x‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, ((n : ℝ) + 1) * ε ∂μ := by
            refine integral_mono_ae (hInt_Xdiv.sub hInt_Φdiv).norm (integrable_const _) ?_
            filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
            exact hpt1 x hx
        _ = ((n : ℝ) + 1) * ε * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
    have hdiff2 :
        |∫ x, boundaryMeanCurvature Ω x * ⟪Φ x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂μ - R| ≤
          (∫ x, ‖boundaryMeanCurvature Ω x‖ ∂μ) * ε := by
      rw [← integral_sub hInt_Φrhs hInt_Xrhs, ← Real.norm_eq_abs]
      calc ‖∫ x, (boundaryMeanCurvature Ω x * ⟪Φ x, boundaryOutwardUnitNormal Ω x⟫_ℝ -
              boundaryMeanCurvature Ω x * ⟪XCut x, boundaryOutwardUnitNormal Ω x⟫_ℝ) ∂μ‖
          ≤ ∫ x, ‖boundaryMeanCurvature Ω x * ⟪Φ x, boundaryOutwardUnitNormal Ω x⟫_ℝ -
              boundaryMeanCurvature Ω x * ⟪XCut x, boundaryOutwardUnitNormal Ω x⟫_ℝ‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖boundaryMeanCurvature Ω x‖ * ε ∂μ := by
            refine integral_mono_ae (hInt_Φrhs.sub hInt_Xrhs).norm
              ((integrable_boundaryMeanCurvature hn hΩ).norm.mul_const ε) ?_
            filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
            have hν := norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx
            have hval : ‖Φ x - XCut x‖ ≤ ε := by
              simpa only [dist_eq_norm] using (hφ_approx x).1
            rw [← mul_sub, ← inner_sub_left, norm_mul]
            exact mul_le_mul_of_nonneg_left
              ((norm_inner_le_norm _ _).trans
                ((mul_le_mul hval hν.le (norm_nonneg _) hε.le).trans_eq (mul_one ε)))
              (norm_nonneg _)
        _ = (∫ x, ‖boundaryMeanCurvature Ω x‖ ∂μ) * ε := integral_mul_const _ _
    calc |L - R|
        = |(L - ∫ x, boundaryTangentialDiv Ω Φ x ∂μ) +
            (∫ x, boundaryMeanCurvature Ω x * ⟪Φ x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂μ -
              R)| := by rw [hΦ_eq]; ring_nf
      _ ≤ |L - ∫ x, boundaryTangentialDiv Ω Φ x ∂μ| +
            |∫ x, boundaryMeanCurvature Ω x * ⟪Φ x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂μ - R| :=
          abs_add_le _ _
      _ ≤ ((n : ℝ) + 1) * ε * μ.real univ + (∫ x, ‖boundaryMeanCurvature Ω x‖ ∂μ) * ε :=
          add_le_add hdiff1 hdiff2
      _ = K * ε := by simp only [K]; ring
  by_contra hne
  have hpos : 0 < |L - R| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hle := hbound (|L - R| / (2 * (K + 1))) (by positivity)
  have hdiv : K / (2 * (K + 1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hlt : K * (|L - R| / (2 * (K + 1))) < |L - R| := by
    calc K * (|L - R| / (2 * (K + 1))) = (K / (2 * (K + 1))) * |L - R| := by ring
      _ < (1 / 2 : ℝ) * |L - R| := mul_lt_mul_of_pos_right hdiv hpos
      _ < |L - R| := by linarith
  linarith

/-- **Closed-surface Green's first identity** on a compact smooth-boundary domain:
`∫ φ Δ_∂Ω ψ dσ = -∫ ⟨∇_∂Ω φ, ∇_∂Ω ψ⟩ dσ` for `φ ∈ C¹(W)`, `ψ ∈ C²(W)` on open `W ⊇ ∂Ω`. -/
theorem integral_tangentialGrad_mul_eq_neg_surfaceLaplacian (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 1 φ W)
    (hψ : ContDiffOn ℝ 2 ψ W) :
    ∫ x, φ x * surfaceLaplacian Ω ψ x ∂surfaceMeasure (interior Ω) =
      -∫ x, ⟪tangentialGrad Ω φ x, tangentialGrad Ω ψ x⟫_ℝ ∂surfaceMeasure (interior Ω) := by
  obtain ⟨N, _, hN_eq, hN_ext, hw_cd⟩ := exists_normalProjGradExtension hn hΩ hW hψ
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ spatialGrad ψ y - ⟪N y, spatialGrad ψ y⟫_ℝ • N y
  change ContDiffOn ℝ 1 w W at hw_cd
  have hX_cd : ContDiffOn ℝ 1 (fun y ↦ φ y • w y) W := hφ.smul hw_cd
  have hdiv := integral_boundaryTangentialDiv_eq_of_contDiffOn hn hΩ hW hsub hX_cd
  have hae_rhs :
      (fun x ↦ boundaryMeanCurvature Ω x *
        ⟪φ x • w x, boundaryOutwardUnitNormal Ω x⟫_ℝ) =ᵐ[surfaceMeasure (interior Ω)]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    have hwx : w x = tangentialGrad Ω ψ x := by
      simp only [w, hN_eq x hx, tangentialGrad_eq_sub_normalDeriv]
    rw [real_inner_smul_left, hwx,
      inner_tangentialGrad_outwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior ψ hx,
      mul_zero, mul_zero]
  have hae_lhs :
      boundaryTangentialDiv Ω (fun y ↦ φ y • w y) =ᵐ[surfaceMeasure (interior Ω)]
        fun x ↦ ⟪tangentialGrad Ω φ x, tangentialGrad Ω ψ x⟫_ℝ +
          φ x * surfaceLaplacian Ω ψ x := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    have hxW : x ∈ W := hsub (hΩ.frontier_interior ▸ hx)
    have hφx : DifferentiableAt ℝ φ x :=
      (hφ.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)
    have hwx_diff : DifferentiableAt ℝ w x :=
      (hw_cd.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)
    have hwx : w x = tangentialGrad Ω ψ x := by
      simp only [w, hN_eq x hx, tangentialGrad_eq_sub_normalDeriv]
    rw [boundaryTangentialDiv_smul Ω hφx hwx_diff, hwx,
      ← surfaceLaplacian_eq_boundaryTangentialDiv_extension hn hΩ.isSmoothBoundedDomain_interior
        hx (hψ.contDiffAt (hW.mem_nhds hxW)) (hN_ext x)]
  have hInt1 : Integrable (fun x ↦ ⟪tangentialGrad Ω φ x, tangentialGrad Ω ψ x⟫_ℝ)
      (surfaceMeasure (interior Ω)) :=
    integrable_of_continuousOn_frontier hn hΩ
      ((continuousOn_tangentialGrad hn hΩ hW hsub hφ).inner
        (continuousOn_tangentialGrad hn hΩ hW hsub (hψ.of_le (by norm_num))))
  have hInt2 : Integrable (fun x ↦ φ x * surfaceLaplacian Ω ψ x)
      (surfaceMeasure (interior Ω)) :=
    integrable_of_continuousOn_frontier hn hΩ
      ((hφ.continuousOn.mono hsub).mul (continuousOn_surfaceLaplacian hn hΩ hW hsub hψ))
  rw [integral_congr_ae hae_lhs, integral_add hInt1 hInt2, integral_congr_ae hae_rhs,
    integral_zero] at hdiv
  linarith

/-- **Closed-surface scalar-vector integration by parts**:
`∫ ⟨∇_∂Ω f, X⟩ dσ = -∫ f div_∂Ω X dσ + ∫ H f ⟨X, ν_out⟩ dσ` for `f, X ∈ C¹(W)` on open
`W ⊇ ∂Ω`. -/
theorem integral_tangentialGrad_inner_eq_neg_div (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f W)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ 1 X W) :
    ∫ x, ⟪tangentialGrad Ω f x, X x⟫_ℝ ∂surfaceMeasure (interior Ω) =
      -∫ x, f x * boundaryTangentialDiv Ω X x ∂surfaceMeasure (interior Ω) +
        ∫ x, boundaryMeanCurvature Ω x * f x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ
          ∂surfaceMeasure (interior Ω) := by
  have hY_cd : ContDiffOn ℝ 1 (fun y ↦ f y • X y) W := hf.smul hX
  have hdiv := integral_boundaryTangentialDiv_eq_of_contDiffOn hn hΩ hW hsub hY_cd
  have hae_lhs :
      boundaryTangentialDiv Ω (fun y ↦ f y • X y) =ᵐ[surfaceMeasure (interior Ω)]
        fun x ↦ ⟪tangentialGrad Ω f x, X x⟫_ℝ + f x * boundaryTangentialDiv Ω X x := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    have hxW : x ∈ W := hsub (hΩ.frontier_interior ▸ hx)
    exact boundaryTangentialDiv_smul Ω
      ((hf.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp))
      ((hX.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp))
  have hae_rhs :
      (fun x ↦ boundaryMeanCurvature Ω x * ⟪f x • X x, boundaryOutwardUnitNormal Ω x⟫_ℝ) =ᵐ[
          surfaceMeasure (interior Ω)]
        fun x ↦ boundaryMeanCurvature Ω x * f x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ :=
    Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_smul_left, mul_assoc]
  have hInt1 : Integrable (fun x ↦ ⟪tangentialGrad Ω f x, X x⟫_ℝ)
      (surfaceMeasure (interior Ω)) :=
    integrable_of_continuousOn_frontier hn hΩ
      ((continuousOn_tangentialGrad hn hΩ hW hsub hf).inner (hX.continuousOn.mono hsub))
  have hInt2 : Integrable (fun x ↦ f x * boundaryTangentialDiv Ω X x)
      (surfaceMeasure (interior Ω)) := by
    have hX_int := integrable_boundaryTangentialDiv_of_contDiffOn hn hΩ hW hsub hX
    obtain ⟨C, hC⟩ := (isCompact_frontier_of_compactSmooth hΩ).exists_bound_of_continuousOn
      (hf.continuousOn.mono hsub)
    have hf_ae : AEStronglyMeasurable f (surfaceMeasure (interior Ω)) := by
      rw [surfaceMeasure_def]
      exact (hΩ.frontier_interior.symm ▸ hf.continuousOn.mono hsub).aestronglyMeasurable
        isClosed_frontier.measurableSet
    refine (hX_int.norm.mul_const (max C 0)).mono' (hf_ae.mul hX_int.aestronglyMeasurable) ?_
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [norm_mul, Real.norm_eq_abs, mul_comm |f x|]
    exact mul_le_mul_of_nonneg_left
      ((hC x (hΩ.frontier_interior ▸ hx)).trans (le_max_left C 0)) (abs_nonneg _)
  rw [integral_congr_ae hae_lhs, integral_add hInt1 hInt2, integral_congr_ae hae_rhs] at hdiv
  linarith

/-- **Closed-surface Frobenius matrix integration by parts**:
`∫ ⟨div_∂Ω M, w⟩ dσ = -∫ ⟨M, ∇_∂Ω w⟩_F dσ + ∫ H ⟨M ν_out, w⟩ dσ` for `M, w ∈ C¹(W)` on open
`W ⊇ ∂Ω`. -/
theorem integral_inner_surfaceMatrixDiv_eq_neg_frobenius (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hM : ContDiffOn ℝ 1 M W)
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hw : ContDiffOn ℝ 1 w W) :
    ∫ x, ⟪surfaceMatrixDiv Ω M x, w x⟫_ℝ ∂surfaceMeasure (interior Ω) =
      -∫ x, ⟪M x, tangentialMatrixGrad Ω w x⟫_ℝ ∂surfaceMeasure (interior Ω) +
        ∫ x, boundaryMeanCurvature Ω x *
          ⟪(M x).toEuclideanLin (boundaryOutwardUnitNormal Ω x), w x⟫_ℝ
            ∂surfaceMeasure (interior Ω) := by
  have hdiv := integral_boundaryTangentialDiv_eq_of_contDiffOn hn hΩ hW hsub
    (contDiffOn_transpose_toEuclideanLin hM hw)
  have hae_lhs :
      boundaryTangentialDiv Ω (fun y ↦ (M y)ᵀ.toEuclideanLin (w y)) =ᵐ[
          surfaceMeasure (interior Ω)]
        fun x ↦ ⟪M x, tangentialMatrixGrad Ω w x⟫_ℝ + ⟪surfaceMatrixDiv Ω M x, w x⟫_ℝ := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    have hxW : x ∈ W := hsub (hΩ.frontier_interior ▸ hx)
    rw [boundaryTangentialDiv_transpose_mulVec Ω
      ((hM.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp))
      ((hw.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)), real_inner_comm]
  have hae_rhs :
      (fun x ↦ boundaryMeanCurvature Ω x *
        ⟪(M x)ᵀ.toEuclideanLin (w x), boundaryOutwardUnitNormal Ω x⟫_ℝ) =ᵐ[
          surfaceMeasure (interior Ω)]
        fun x ↦ boundaryMeanCurvature Ω x *
          ⟪(M x).toEuclideanLin (boundaryOutwardUnitNormal Ω x), w x⟫_ℝ :=
    Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial (M x),
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
        real_inner_comm]
  have hInt1 : Integrable (fun x ↦ ⟪M x, tangentialMatrixGrad Ω w x⟫_ℝ)
      (surfaceMeasure (interior Ω)) := by
    rw [show (fun x ↦ ⟪M x, tangentialMatrixGrad Ω w x⟫_ℝ) =
        fun x ↦ ∑ i : Fin n, ∑ j : Fin n, M x i j * tangentialMatrixGrad Ω w x i j from
      funext fun x ↦ Matrix.frobenius_real_inner_eq_sum_mul _ _]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_of_continuousOn_frontier hn hΩ
        (((continuous_apply_apply i j).comp_continuousOn (hM.continuousOn.mono hsub)).mul
          ((continuous_apply_apply i j).comp_continuousOn
            (continuousOn_tangentialMatrixGrad hn hΩ hW hsub hw)))
  have hInt2 : Integrable (fun x ↦ ⟪surfaceMatrixDiv Ω M x, w x⟫_ℝ)
      (surfaceMeasure (interior Ω)) :=
    integrable_of_continuousOn_frontier hn hΩ
      ((continuousOn_surfaceMatrixDiv hn hΩ hW hsub hM).inner (hw.continuousOn.mono hsub))
  rw [integral_congr_ae hae_lhs, integral_add hInt1 hInt2, integral_congr_ae hae_rhs] at hdiv
  linarith

/-- **Closed-surface integration by parts for `surfaceGradOuterDiv`**:
`∫ ⟨surfaceGradOuterDiv Ω ψ, u⟩ dσ = -∫ ⟨∇_∂Ω ψ ⊗ ∇_∂Ω ψ, ∇_∂Ω u⟩_F dσ` for `ψ ∈ C²(W)`,
`u ∈ C¹(W)` on open `W ⊇ ∂Ω`. -/
theorem integral_inner_surfaceGradOuterDiv_eq_neg (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ 2 ψ W)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : ContDiffOn ℝ 1 u W) :
    ∫ x, ⟪surfaceGradOuterDiv Ω ψ x, u x⟫_ℝ ∂surfaceMeasure (interior Ω) =
      -∫ x, ⟪Matrix.vecMulVec (tangentialGrad Ω ψ x) (tangentialGrad Ω ψ x),
          tangentialMatrixGrad Ω u x⟫_ℝ ∂surfaceMeasure (interior Ω) := by
  obtain ⟨N, _, hN_eq, hN_ext, hw_cd⟩ := exists_normalProjGradExtension hn hΩ hW hψ
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ spatialGrad ψ y - ⟪N y, spatialGrad ψ y⟫_ℝ • N y
  change ContDiffOn ℝ 1 w W at hw_cd
  have hM_cd : ContDiffOn ℝ 1 (fun y ↦ Matrix.vecMulVec (w y) (w y)) W :=
    contDiffOn_vecMulVec hw_cd hw_cd
  have hibp := integral_inner_surfaceMatrixDiv_eq_neg_frobenius hn hΩ hW hsub hM_cd hu
  have hae_lhs :
      (fun x ↦ ⟪surfaceMatrixDiv Ω (fun y ↦ Matrix.vecMulVec (w y) (w y)) x, u x⟫_ℝ) =ᵐ[
          surfaceMeasure (interior Ω)]
        fun x ↦ ⟪surfaceGradOuterDiv Ω ψ x, u x⟫_ℝ := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    have hxW : x ∈ W := hsub (hΩ.frontier_interior ▸ hx)
    have hM_eq : (fun y ↦ Matrix.vecMulVec (w y) (w y)) =
        fun y ↦ Matrix.vecMulVec
          ((spatialGrad ψ y).ofLp - ⟪N y, spatialGrad ψ y⟫_ℝ • (N y).ofLp)
          ((spatialGrad ψ y).ofLp - ⟪N y, spatialGrad ψ y⟫_ℝ • (N y).ofLp) :=
      funext fun y ↦ by ext i j; rfl
    rw [hM_eq, ← surfaceGradOuterDiv_eq_surfaceMatrixDiv_extension hn
      hΩ.isSmoothBoundedDomain_interior hx (hψ.contDiffAt (hW.mem_nhds hxW)) (hN_ext x)]
  have hae_rhs1 :
      (fun x ↦ ⟪Matrix.vecMulVec (w x) (w x), tangentialMatrixGrad Ω u x⟫_ℝ) =ᵐ[
          surfaceMeasure (interior Ω)]
        fun x ↦ ⟪Matrix.vecMulVec (tangentialGrad Ω ψ x) (tangentialGrad Ω ψ x),
          tangentialMatrixGrad Ω u x⟫_ℝ := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    have hwx : w x = tangentialGrad Ω ψ x := by
      simp only [w, hN_eq x hx, tangentialGrad_eq_sub_normalDeriv]
    rw [hwx]
  have hae_rhs2 :
      (fun x ↦ boundaryMeanCurvature Ω x *
        ⟪(Matrix.vecMulVec (w x) (w x)).toEuclideanLin (boundaryOutwardUnitNormal Ω x),
          u x⟫_ℝ) =ᵐ[surfaceMeasure (interior Ω)]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    have hwx : w x = tangentialGrad Ω ψ x := by
      simp only [w, hN_eq x hx, tangentialGrad_eq_sub_normalDeriv]
    rw [vecMulVec_toEuclideanLin, hwx,
      inner_tangentialGrad_outwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior ψ hx,
      zero_smul, inner_zero_left, mul_zero]
  rw [integral_congr_ae hae_lhs, integral_congr_ae hae_rhs1, integral_congr_ae hae_rhs2,
    integral_zero, add_zero] at hibp
  exact hibp

end ClosedSurfaceIBP

/-! ### Explicit Round-Sphere Witness -/

section RoundSphereWitness

variable {n : ℕ}

/-- On the unit sphere `sphere 0 1 ⊆ ℝⁿ` (`n ≥ 2`), the normal component of
`surfaceGradOuterDiv (closedBall 0 1) (z ↦ z i)` equals `-(1 - x_i²)`. -/
theorem inner_surfaceGradOuterDiv_outwardUnitNormal_coord_closedBall (hn : 2 ≤ n) (i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ⟪surfaceGradOuterDiv (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (fun z ↦ z i) x,
        boundaryOutwardUnitNormal (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) x⟫_ℝ =
      -(1 - x i ^ 2) := by
  have hΩ := isCompactSmoothDomain_closedBall (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one
  have hxfr : x ∈ frontier (interior (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    rw [hΩ.frontier_interior, frontier_closedBall_eq_sphere (by omega) 0 zero_lt_one]
    exact hx
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hxe : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = x i := by
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  have hex : ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x i := by
    rw [real_inner_comm, hxe]
  have hee : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 1 := by
    simp
  rw [inner_surfaceGradOuterDiv_outwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior
      (fun z ↦ z i) hxfr,
    boundaryShapeOperator_closedBall hn 0 zero_lt_one hx,
    smul_apply, inv_one, one_smul,
    boundaryTangentialProj_tangentialGrad hn hΩ.isSmoothBoundedDomain_interior,
    tangentialGrad_coord_closedBall hn i hx, inner_sub_left, inner_sub_right, inner_sub_right,
    hee, real_inner_smul_right, hex, real_inner_smul_left, hxe,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hx_norm, one_pow, mul_one]
  ring

end RoundSphereWitness

end SmoothBoundary

end
