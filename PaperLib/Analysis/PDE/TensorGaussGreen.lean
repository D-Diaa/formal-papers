module

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
public import PaperLib.Analysis.PDE.FracturedDarcy
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Tensor Gauss--Green Identities, Parametric Integral Calculus, and Tangential Frames

Reusable Euclidean continuum-mechanics and PDE infrastructure on `EuclideanSpace ℝ (Fin d)`
under standard Lean axioms, extending `PaperLib.Analysis.PDE.Biharmonic`,
`PaperLib.Analysis.PDE.FracturedDarcy`, `PaperLib.Analysis.PDE.IncompressibleFluid`,
`PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen`, and
`TauCeti.Analysis.Matrix.Frobenius`:

1. **Matrix Frobenius contractions and rank-one tangential projection tensors**:
   transpose adjointness `PDE.frobenius_real_inner_transpose_left`, symmetric strain reduction
   `PDE.frobenius_real_inner_symm_eq_infinitesimalStrain` and
   `PDE.frobenius_inner_symm_gradMatrix_eq_symmGrad`, tangential projection tensor
   `PDE.tangentialProjMatrix` ($I - n \otimes n$ via `Matrix.vecMulVec`), and the extrinsic
   surface-divergence identity `PDE.frobenius_inner_tangentialProjMatrix_gradMatrix`.
2. **Scalar, vector, and matrix Gauss--Green identities on `IsGaussGreenBoundaryDomain`**:
   `PDE.green_first_identity_gaussGreen`, `PDE.green_second_identity_gaussGreen`,
   `PDE.integral_inner_divMatrix_add_frobenius_gaussGreen`,
   `PDE.integral_inner_divMatrix_add_symmGrad_gaussGreen`,
   `PDE.convective_skew_gaussGreen`, and `PDE.convective_orthogonal_of_div_zero_normal_zero`.
3. **Parametric differentiation under volume and boundary integrals**:
   `PDE.hasDerivAt_setIntegral_of_continuousOn_deriv`,
   `PDE.hasDerivAt_boundaryIntegral_of_continuousOn_deriv`,
   `PDE.hasDerivAt_half_setIntegral_sq`,
   `PDE.hasDerivAt_half_setIntegral_norm_sq`, and
   `PDE.hasDerivAt_half_setIntegral_grad_norm_sq`.
4. **Tangential frame equivalence and unit-disk witnesses**:
   `PDE.forall_orth_inner_eq_iff_orthonormalBasis` together with concrete `ball 0 1 ⊆ ℝ²`
   verification and boundary-term separation witnesses on
   `PaperLib.MeasureTheory.ballGaussGreenBundle`.

## Main declarations

* `PDE.frobenius_real_inner_transpose_left`,
  `PDE.frobenius_real_inner_symm_eq_infinitesimalStrain`,
  `PDE.frobenius_inner_symm_gradMatrix_eq_symmGrad`,
  `PDE.isSymm_vecMulVec_self`, `PDE.tangentialProjMatrix`,
  `PDE.tangentialProjMatrix_toEuclideanLin`,
  `PDE.frobenius_inner_tangentialProjMatrix_gradMatrix`.
* `PDE.green_first_identity_gaussGreen`, `PDE.green_second_identity_gaussGreen`,
  `PDE.integral_inner_divMatrix_add_frobenius_gaussGreen`,
  `PDE.integral_inner_divMatrix_add_symmGrad_gaussGreen`,
  `PDE.convective_skew_gaussGreen`, `PDE.convective_orthogonal_of_div_zero_normal_zero`.
* `PDE.hasDerivAt_setIntegral_of_continuousOn_deriv`,
  `PDE.hasDerivAt_boundaryIntegral_of_continuousOn_deriv`,
  `PDE.hasDerivAt_half_setIntegral_sq`,
  `PDE.hasDerivAt_half_setIntegral_norm_sq`,
  `PDE.hasDerivAt_half_setIntegral_grad_norm_sq`.
* `PDE.forall_orth_inner_eq_iff_orthonormalBasis`,
  `PDE.green_first_identity_unitDisk_witness`,
  `PDE.not_green_first_identity_without_boundary_unitDisk`.
-/

@[expose] public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.Analysis.PDE Set
  TauCeti.PDE Topology
open scoped ContDiff ENNReal Gradient Matrix Matrix.Norms.Frobenius RealInnerProductSpace Topology

/-! ### 1. Matrix Frobenius Contractions and Rank-One Projection Tensors -/

section MatrixPolymorphic

/-- Transpose adjointness of the real Frobenius inner product: `⟪Aᵀ, B⟫_ℝ = ⟪A, Bᵀ⟫_ℝ`. -/
theorem frobenius_real_inner_transpose_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (B : Matrix m n ℝ) :
    ⟪Aᵀ, B⟫_ℝ = ⟪A, Bᵀ⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.transpose_apply]

/-- Contraction of a symmetric matrix `A` with `B` in the Frobenius inner product equals
contraction with the symmetric part `Matrix.infinitesimalStrain B = (1 / 2) • (B + Bᵀ)`. -/
theorem frobenius_real_inner_symm_eq_infinitesimalStrain {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (B : Matrix n n ℝ) :
    ⟪A, B⟫_ℝ = ⟪A, Matrix.infinitesimalStrain B⟫_ℝ := by
  have hT : ⟪A, Bᵀ⟫_ℝ = ⟪A, B⟫_ℝ := by
    rw [← frobenius_real_inner_transpose_left, hA.eq]
  rw [Matrix.infinitesimalStrain_def, real_inner_comm ((1 / 2 : ℝ) • (B + Bᵀ)) A,
    Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm A (B + Bᵀ), inner_add_right, hT]
  ring

/-- The rank-one outer product matrix `Matrix.vecMulVec u u` of a real vector with itself is
symmetric. -/
theorem isSymm_vecMulVec_self {n : Type*} (u : n → ℝ) :
    (Matrix.vecMulVec u u).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]

end MatrixPolymorphic

section MatrixTensorCalculus

variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Vec" => EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
local notation "Sca" => EuclideanSpace ℝ (Fin d) → ℝ

/-- Contraction of a symmetric matrix `A` with `gradMatrix v x` in the Frobenius inner product
equals contraction with the symmetrized gradient `symmGrad v x`. -/
theorem frobenius_inner_symm_gradMatrix_eq_symmGrad {A : Mat} (hA : A.IsSymm) (v : Vec) (x : Euc) :
    ⟪A, gradMatrix v x⟫_ℝ = ⟪A, symmGrad v x⟫_ℝ :=
  frobenius_real_inner_symm_eq_infinitesimalStrain hA (gradMatrix v x)

/-- Tangential projection tensor `I - n ⊗ n` associated with a vector `n ∈ ℝ^d`, built from the
identity matrix and `Matrix.vecMulVec`. -/
def tangentialProjMatrix (n : Euc) : Mat :=
  (1 : Mat) - Matrix.vecMulVec n n

theorem tangentialProjMatrix_def (n : Euc) :
    tangentialProjMatrix n = (1 : Mat) - Matrix.vecMulVec n n := rfl

@[simp, grind =]
theorem tangentialProjMatrix_apply (n : Euc) (i j : Fin d) :
    tangentialProjMatrix n i j = (1 : Mat) i j - n i * n j := rfl

/-- The tangential projection tensor `tangentialProjMatrix n` is symmetric. -/
theorem isSymm_tangentialProjMatrix (n : Euc) : (tangentialProjMatrix n).IsSymm :=
  Matrix.isSymm_one.sub (isSymm_vecMulVec_self n)

/-- Action of `tangentialProjMatrix n` as a Euclidean linear map coincides with
`TauCeti.PDE.tangentialProj n`. -/
theorem tangentialProjMatrix_toEuclideanLin (n v : Euc) :
    (tangentialProjMatrix n).toEuclideanLin v = tangentialProj n v := by
  ext i
  change ((tangentialProjMatrix n) *ᵥ WithLp.ofLp v) i = v i - ⟪n, v⟫_ℝ * n i
  rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [tangentialProjMatrix_apply, sub_mul, Finset.sum_sub_distrib, dotProduct,
    star_trivial]
  have h1 : (∑ j : Fin d, (1 : Mat) i j * v j) = v i := by
    simp [Matrix.one_apply]
  have hsum : (∑ j : Fin d, n i * n j * v j) = (∑ j : Fin d, v j * n j) * n i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, hsum]

private lemma euc_eq_sum_single (w : Euc) :
    w = ∑ j : Fin d, w j • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  change w k = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
    (∑ j : Fin d, w j • EuclideanSpace.single j (1 : ℝ))) k
  rw [map_sum, Finset.sum_apply]
  have hterm : ∀ j : Fin d,
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) (w j • EuclideanSpace.single j (1 : ℝ))) k =
        if j = k then w j else 0 := fun j ↦ by
    change w j * Pi.single (M := fun _ : Fin d ↦ ℝ) j (1 : ℝ) k = _
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  simp [hterm]

private lemma contDiffOn_euc_of_coord {n : WithTop ℕ∞} {f : Vec} {s : Set Euc}
    (hf : ∀ i : Fin d, ContDiffOn ℝ n (fun x ↦ f x i) s) :
    ContDiffOn ℝ n f s := by
  rw [show f = fun x ↦ ∑ i : Fin d, f x i • EuclideanSpace.single i (1 : ℝ) from
    funext fun x ↦ euc_eq_sum_single (f x)]
  exact ContDiffOn.sum fun i _ ↦ (hf i).smul contDiffOn_const

/-- Frobenius contraction `⟪I - n ⊗ n, ∇v(x)⟫_ℝ` equals the extrinsic tangential divergence
`tangentialDiv (fun _ ↦ n) v x = spatialDiv v x - ⟪Dv(x) n, n⟫_ℝ`. -/
theorem frobenius_inner_tangentialProjMatrix_gradMatrix (n : Euc) {v : Vec} {x : Euc}
    (hv : DifferentiableAt ℝ v x) :
    ⟪tangentialProjMatrix n, gradMatrix v x⟫_ℝ =
      tangentialDiv (fun _ ↦ n) v x := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, tangentialDiv_apply]
  have hone : (∑ i : Fin d, ∑ j : Fin d, (1 : Mat) i j * gradMatrix v x i j) =
      spatialDiv v x := by
    rw [spatialDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.one_apply, gradMatrix_apply]
  have houter : (∑ i : Fin d, ∑ j : Fin d, (n i * n j) * gradMatrix v x i j) =
      ⟪fderiv ℝ v x n, n⟫_ℝ := by
    conv_rhs => rw [euc_eq_sum_single n, map_sum, ← euc_eq_sum_single n]
    rw [sum_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradMatrix_apply, partialDeriv_proj j i hv, partialDeriv_apply]
    ring
  simp_rw [tangentialProjMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hone, houter]

end MatrixTensorCalculus

/-! ### 2. Scalar, Vector, and Matrix Gauss--Green Identities -/

section GaussGreenIdentities

variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Vec" => EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
local notation "Sca" => EuclideanSpace ℝ (Fin d) → ℝ

private lemma integral_mul_fderivDivergence_add_inner_gradient
    {Ω : Set Euc} {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    {f : Sca} (hf : ContDiff ℝ 1 f) {V : Vec} (hV : ContDiff ℝ 1 V) :
    ∫ x in Ω, (f x * fderivDivergence V x + ⟪∇ f x, V x⟫_ℝ) =
      ∫ y in frontier Ω, f y * ⟪V y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
  have hgg := ((isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 (fun y ↦ f y • V y)
    (hf.smul hV)).2.2
  have hdiv_eq : fderivDivergence (fun y ↦ f y • V y) =
      fun x ↦ f x * fderivDivergence V x + ⟪∇ f x, V x⟫_ℝ := by
    ext x
    have hfd := hf.differentiable one_ne_zero x
    have hVd := hV.differentiable one_ne_zero x
    have hterm : ∀ j : Fin d, fderiv ℝ (fun y ↦ f y * V y j) x (EuclideanSpace.single j 1) =
        f x * fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1) +
          fderiv ℝ f x (EuclideanSpace.single j 1) * V x j := fun j ↦ by
      let pj : Euc →L[ℝ] ℝ := EuclideanSpace.proj j
      have hVj : DifferentiableAt ℝ (fun y ↦ V y j) x := pj.differentiableAt.comp x hVd
      rw [(hfd.hasFDerivAt.fun_mul hVj.hasFDerivAt).fderiv]; simp; ring
    have hgrad_inner : ∑ j : Fin d, fderiv ℝ f x (EuclideanSpace.single j 1) * V x j =
        ⟪∇ f x, V x⟫_ℝ := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
      have hVx : V x = ∑ j : Fin d, V x j • EuclideanSpace.single j (1 : ℝ) := by
        ext k
        change V x k = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
          (∑ j : Fin d, V x j • EuclideanSpace.single j (1 : ℝ))) k
        rw [map_sum, Finset.sum_apply]
        have h1 : ∀ j : Fin d,
            (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) (V x j • EuclideanSpace.single j (1 : ℝ))) k =
              if j = k then V x j else 0 := fun j ↦ by
          change V x j * Pi.single (M := fun _ : Fin d ↦ ℝ) j (1 : ℝ) k = _
          by_cases hj : j = k
          · subst hj; simp
          · simp [hj]
        simp [h1]
      conv_rhs => rw [hVx, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
      ← Finset.mul_sum, hgrad_inner]
  rw [hdiv_eq] at hgg
  simpa only [real_inner_smul_left] using hgg

/-- **Green's first identity** on a bounded open Gauss--Green boundary domain `(Ω, D)`:
`∫ x in Ω, ⟪∇u x, ∇v x⟫_ℝ + ∫ x in Ω, u x * Δ v x =
  ∫ y in frontier Ω, u y * ⟪∇v y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure`. -/
theorem green_first_identity_gaussGreen
    {Ω U : Set Euc} {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u v : Sca} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 2 v U) :
    (∫ x in Ω, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) + (∫ x in Ω, u x * Δ v x) =
      ∫ y in frontier Ω, u y * ⟪spatialGrad v y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨χ, hχ_smooth, _, hχ_one, _, hχ_supp⟩ := hK.exists_contDiff_cutoff hU hsub
  let uExt : Sca := fun x ↦ χ x • u x
  let gradVExt : Vec := fun x ↦ χ x • spatialGrad v x
  have huExt_cd : ContDiff ℝ 1 uExt :=
    hu.contDiff_smul_of_tsupport_subset hU (hχ_smooth.of_le (by simp)).contDiffOn hχ_supp
  have hgradV_cd : ContDiffOn ℝ 1 (spatialGrad v) U := by
    intro x hx
    have hx_at := hv.contDiffAt (hU.mem_nhds hx)
    have hEq : spatialGrad v =
        ((InnerProductSpace.toDual ℝ Euc).symm.toContinuousLinearMap) ∘ fderiv ℝ v :=
      funext fun y ↦ spatialGrad_eq_gradient v y
    rw [hEq]
    exact ((InnerProductSpace.toDual ℝ Euc).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
      x (hx_at.fderiv_right (by norm_num))).contDiffWithinAt
  have hgradVExt_cd : ContDiff ℝ 1 gradVExt :=
    hgradV_cd.contDiff_smul_of_tsupport_subset hU (hχ_smooth.of_le (by simp)).contDiffOn hχ_supp
  have hgg := integral_mul_fderivDivergence_add_inner_gradient hD huExt_cd hgradVExt_cd
  have hcl_eq : ∀ x ∈ closure Ω, uExt x = u x ∧ gradVExt x = spatialGrad v x ∧
      spatialGrad uExt x = spatialGrad u x ∧ fderivDivergence gradVExt x = Δ v x := by
    intro x hx
    have hnhds : gradVExt =ᶠ[𝓝 x] spatialGrad v := by
      filter_upwards [mem_interior_iff_mem_nhds.mp (hχ_one hx)] with y (hy : χ y = 1)
      simp [gradVExt, hy]
    have hnhds_u : uExt =ᶠ[𝓝 x] u := by
      filter_upwards [mem_interior_iff_mem_nhds.mp (hχ_one hx)] with y (hy : χ y = 1)
      simp [uExt, hy]
    refine ⟨hnhds_u.self_of_nhds, hnhds.self_of_nhds, ?_, ?_⟩
    · ext i; simp only [spatialGrad_apply, partialDeriv_apply, hnhds_u.fderiv_eq]
    · have hxU : x ∈ U := hsub hx
      have hdiv_eq : fderivDivergence gradVExt x = spatialDiv gradVExt x := by
        rw [fderivDivergence_apply, spatialDiv_apply]
        rfl
      rw [hdiv_eq, spatialDiv_apply]
      have hpt : ∀ i : Fin d, partialDeriv i (fun y ↦ gradVExt y i) x =
          partialDeriv i (fun y ↦ spatialGrad v y i) x := fun i ↦ by
        simp only [partialDeriv_apply]
        have hcomp : (fun y ↦ gradVExt y i) =ᶠ[𝓝 x] (fun y ↦ spatialGrad v y i) :=
          hnhds.mono fun y hy ↦ by simp [hy]
        rw [hcomp.fderiv_eq]
      simp_rw [hpt, ← spatialDiv_apply, spatialDiv_spatialGrad (hv.contDiffAt (hU.mem_nhds hxU))]
  have hint1 : IntegrableOn (fun x ↦ ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) Ω volume := by
    have hgradU_cont : ContinuousOn (spatialGrad u) (closure Ω) := by
      intro x hx
      have hfd_cont : ContinuousAt (fderiv ℝ u) x :=
        (hu.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds (hsub hx))
      have hEq : spatialGrad u =
          ((InnerProductSpace.toDual ℝ Euc).symm.toContinuousLinearMap) ∘ fderiv ℝ u :=
        funext fun y ↦ spatialGrad_eq_gradient u y
      rw [hEq]
      exact ((InnerProductSpace.toDual ℝ Euc).symm.toContinuousLinearMap.continuous.continuousAt
        |>.comp hfd_cont).continuousWithinAt
    exact (hgradU_cont.inner (hgradV_cd.continuousOn.mono hsub)).integrableOn_compact hK
      |>.mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ u x * Δ v x) Ω volume := by
    have hΔ_cont : ContinuousOn (Δ v) (closure Ω) := by
      have hsum_cd : ContDiffOn ℝ 0 (fun y ↦ ∑ i : Fin d, partialDeriv i (partialDeriv i v) y) U :=
        ContDiffOn.sum fun i _ ↦
          ContDiffOn.partialDeriv (ContDiffOn.partialDeriv hv hU (m := 1) (by norm_num) i)
            hU (m := 0) le_rfl i
      intro x hx
      have hxU : x ∈ U := hsub hx
      have hEq : Δ v =ᶠ[𝓝 x] fun y ↦ ∑ i : Fin d, partialDeriv i (partialDeriv i v) y := by
        filter_upwards [hU.mem_nhds hxU] with y hy
        exact laplacian_eq_sum_partialDeriv_of_contDiffAt (hv.contDiffAt (hU.mem_nhds hy))
      exact ((hsum_cd.continuousOn.continuousAt (hU.mem_nhds hxU)).congr
        hEq.symm).continuousWithinAt
    exact ((hu.continuousOn.mono hsub).mul hΔ_cont).integrableOn_compact hK
      |>.mono_set subset_closure
  have hlhs : ∫ x in Ω, (uExt x * fderivDivergence gradVExt x +
      ⟪∇ uExt x, gradVExt x⟫_ℝ) =
      (∫ x in Ω, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) + (∫ x in Ω, u x * Δ v x) := by
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := hcl_eq x (subset_closure hx)
    rw [h1, h2, ← spatialGrad_eq_gradient, h3, h4, add_comm]
  have hrhs : ∫ y in frontier Ω, uExt y * ⟪gradVExt y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure =
      ∫ y in frontier Ω, u y * ⟪spatialGrad v y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
    obtain ⟨h1, h2, _, _⟩ := hcl_eq y (frontier_subset_closure hy)
    rw [h1, h2]
  rwa [hlhs, hrhs] at hgg

/-- **Green's second identity** on a bounded open Gauss--Green boundary domain `(Ω, D)`:
`∫ x in Ω, u x * Δ v x - ∫ x in Ω, v x * Δ u x =
  ∫ y in frontier Ω, u y * ⟪∇v y, ν y⟫_ℝ - ∫ y in frontier Ω, v y * ⟪∇u y, ν y⟫_ℝ`. -/
theorem green_second_identity_gaussGreen
    {Ω U : Set Euc} {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u v : Sca} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    (∫ x in Ω, u x * Δ v x) - (∫ x in Ω, v x * Δ u x) =
      (∫ y in frontier Ω, u y * ⟪spatialGrad v y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure) -
        (∫ y in frontier Ω, v y * ⟪spatialGrad u y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure) := by
  have h1 := green_first_identity_gaussGreen hD hΩ_open hΩ_bdd hU hsub (hu.of_le (by norm_num)) hv
  have h2 := green_first_identity_gaussGreen hD hΩ_open hΩ_bdd hU hsub (hv.of_le (by norm_num)) hu
  have hsymm : (∫ x in Ω, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) =
      ∫ x in Ω, ⟪spatialGrad v x, spatialGrad u x⟫_ℝ :=
    setIntegral_congr_fun hΩ_open.measurableSet fun _ _ ↦ real_inner_comm _ _
  linarith

/-- **Matrix-divergence Gauss--Green identity** on a bounded open Gauss--Green domain `(Ω, D)`:
for any `C¹` matrix field `M : ℝ^d → ℝ^{d×d}` and `C¹` vector field `v : ℝ^d → ℝ^d` on
`U ⊇ closure Ω`,
`∫ x in Ω, ⟪divMatrix M x, v x⟫_ℝ + ∫ x in Ω, ⟪M x, gradMatrix v x⟫_ℝ =
  ∫ y in frontier Ω, ⟪(M y).toEuclideanLin (D.outwardNormal y), v y⟫_ℝ ∂D.boundaryMeasure`. -/
theorem integral_inner_divMatrix_add_frobenius_gaussGreen
    {Ω U : Set Euc} {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {M : Euc → Mat} (hM : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ M x i j) U)
    {v : Vec} (hv : ContDiffOn ℝ 1 v U) :
    (∫ x in Ω, ⟪divMatrix M x, v x⟫_ℝ) + (∫ x in Ω, ⟪M x, gradMatrix v x⟫_ℝ) =
      ∫ y in frontier Ω,
        ⟪(M y).toEuclideanLin (D.outwardNormal y), v y⟫_ℝ ∂D.boundaryMeasure := by
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨χ, hχ_smooth, _, hχ_one, _, hχ_supp⟩ := hK.exists_contDiff_cutoff hU hsub
  let F : Vec := fun x ↦ χ x • ((M x)ᵀ.toEuclideanLin (v x))
  have hF_loc : ContDiffOn ℝ 1 (fun x ↦ (M x)ᵀ.toEuclideanLin (v x)) U := by
    refine contDiffOn_euc_of_coord fun j ↦ ?_
    have hcomp : (fun x ↦ (M x)ᵀ.toEuclideanLin (v x) j) =
        fun x ↦ ∑ i : Fin d, M x i j * v x i := by
      funext x
      change ((M x)ᵀ *ᵥ WithLp.ofLp (v x)) j = _
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hcomp]
    exact ContDiffOn.sum fun i _ ↦
      (hM i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hv
        (mapsTo_univ _ _))
  have hF_cd : ContDiff ℝ 1 F :=
    hF_loc.contDiff_smul_of_tsupport_subset hU (hχ_smooth.of_le (by simp)).contDiffOn hχ_supp
  have hgg := ((isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 F hF_cd).2.2
  have hcl_eq : ∀ x ∈ closure Ω, F x = (M x)ᵀ.toEuclideanLin (v x) ∧
      fderivDivergence F x = ⟪divMatrix M x, v x⟫_ℝ + ⟪M x, gradMatrix v x⟫_ℝ := by
    intro x hx
    have hnhds : F =ᶠ[𝓝 x] fun y ↦ (M y)ᵀ.toEuclideanLin (v y) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp (hχ_one hx)] with y (hy : χ y = 1)
      simp [F, hy]
    refine ⟨hnhds.self_of_nhds, ?_⟩
    have hdiv_eq : fderivDivergence F x = spatialDiv F x := by
      rw [fderivDivergence_apply, spatialDiv_apply]
      rfl
    rw [hdiv_eq, spatialDiv_apply]
    have hxU : x ∈ U := hsub hx
    have hMd : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x := fun i j ↦
      ((hM i j).contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hvd : DifferentiableAt ℝ v x :=
      (hv.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hvid : ∀ i, DifferentiableAt ℝ (fun y ↦ v y i) x := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hvd
    have hterm : ∀ j : Fin d, partialDeriv j (fun y ↦ F y j) x =
        ∑ i : Fin d, (partialDeriv j (fun y ↦ M y i j) x * v x i +
          M x i j * partialDeriv j (fun y ↦ v y i) x) := by
      intro j
      have hcomp : (fun y ↦ F y j) =ᶠ[𝓝 x] fun y ↦ ∑ i : Fin d, M y i j * v y i := by
        filter_upwards [hnhds] with y hy
        rw [hy]
        change ((M y)ᵀ *ᵥ WithLp.ofLp (v y)) j = _
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      have hprod : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ M y i j * v y i) x := fun i ↦
        (hMd i j).mul (hvid i)
      rw [partialDeriv_congr_nhds j hcomp, partialDeriv_sum Finset.univ j fun i _ ↦ hprod i]
      exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_fun_mul j (hMd i j) (hvid i)
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    have h1 : (∑ i : Fin d, ∑ j : Fin d, partialDeriv j (fun y ↦ M y i j) x * v x i) =
        ⟪divMatrix M x, v x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, divMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, mul_comm]
    have h2 : (∑ j : Fin d, ∑ i : Fin d, M x i j * partialDeriv j (fun y ↦ v y i) x) =
        ⟪M x, gradMatrix v x⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      rfl
    rw [h1, h2]
  have hint1 : IntegrableOn (fun x ↦ ⟪divMatrix M x, v x⟫_ℝ) Ω volume := by
    have hdivM_cd : ContDiffOn ℝ 0 (divMatrix M) U := by
      refine contDiffOn_euc_of_coord fun i ↦ ?_
      have hcoord : (fun x ↦ divMatrix M x i) =
          fun x ↦ ∑ j : Fin d, partialDeriv j (fun y ↦ M y i j) x := by
        funext x; rw [divMatrix_apply]
      rw [hcoord]
      exact ContDiffOn.sum fun j _ ↦ ContDiffOn.partialDeriv (hM i j) hU (m := 0) le_rfl j
    exact ((hdivM_cd.continuousOn.mono hsub).inner (hv.continuousOn.mono hsub)).integrableOn_compact
      hK |>.mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ ⟪M x, gradMatrix v x⟫_ℝ) Ω volume := by
    have hfrob_cd : ContDiffOn ℝ 0 (fun x ↦ ⟪M x, gradMatrix v x⟫_ℝ) U := by
      have hEq : (fun x ↦ ⟪M x, gradMatrix v x⟫_ℝ) =
          fun x ↦ ∑ i : Fin d, ∑ j : Fin d, M x i j * gradMatrix v x i j := by
        funext x; exact Matrix.frobenius_real_inner_eq_sum_mul _ _
      rw [hEq]
      exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
        ((hM i j).of_le (by norm_num)).mul
          (ContDiffOn.partialDeriv
            ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hv (mapsTo_univ _ _))
            hU (m := 0) le_rfl j)
    exact (hfrob_cd.continuousOn.mono hsub).integrableOn_compact hK |>.mono_set subset_closure
  have hlhs : ∫ x in Ω, fderivDivergence F x =
      (∫ x in Ω, ⟪divMatrix M x, v x⟫_ℝ) + (∫ x in Ω, ⟪M x, gradMatrix v x⟫_ℝ) := by
    rw [← integral_add hint1 hint2]
    exact setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ (hcl_eq x (subset_closure hx)).2
  have hrhs : ∫ y in frontier Ω, ⟪F y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure =
      ∫ y in frontier Ω, ⟪(M y).toEuclideanLin (D.outwardNormal y), v y⟫_ℝ ∂D.boundaryMeasure := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
    rw [(hcl_eq y (frontier_subset_closure hy)).1]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    have h1 : ∀ u w : Euc, ∀ A : Mat,
        (∑ j : Fin d, u j * (A.toEuclideanLin w) j) =
          ∑ j : Fin d, ∑ i : Fin d, u j * (A j i * w i) := fun u w A ↦
      Finset.sum_congr rfl fun j _ ↦ by
        change u j * ((A *ᵥ WithLp.ofLp w) j) = _
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [h1 (D.outwardNormal y) (v y) (M y)ᵀ, h1 (v y) (D.outwardNormal y) (M y), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.transpose_apply]
    ring
  rwa [hlhs, hrhs] at hgg

/-- Symmetric stress tensor Gauss--Green identity: when `M x` is symmetric on `Ω`,
`⟪M x, gradMatrix v x⟫_ℝ` reduces to `⟪M x, symmGrad v x⟫_ℝ`. -/
theorem integral_inner_divMatrix_add_symmGrad_gaussGreen
    {Ω U : Set Euc} {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {M : Euc → Mat} (hM : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ M x i j) U)
    (hMsymm : ∀ x ∈ Ω, (M x).IsSymm)
    {v : Vec} (hv : ContDiffOn ℝ 1 v U) :
    (∫ x in Ω, ⟪divMatrix M x, v x⟫_ℝ) + (∫ x in Ω, ⟪M x, symmGrad v x⟫_ℝ) =
      ∫ y in frontier Ω,
        ⟪(M y).toEuclideanLin (D.outwardNormal y), v y⟫_ℝ ∂D.boundaryMeasure := by
  have hgg := integral_inner_divMatrix_add_frobenius_gaussGreen hD hΩ_open hΩ_bdd hU hsub hM hv
  have hcongr : ∫ x in Ω, ⟪M x, gradMatrix v x⟫_ℝ =
      ∫ x in Ω, ⟪M x, symmGrad v x⟫_ℝ :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦
      frobenius_inner_symm_gradMatrix_eq_symmGrad (hMsymm x hx) v x
  rwa [hcongr] at hgg

/-- **Convective trilinear integration-by-parts identity** on `(Ω, D)`:
`∫ x in Ω, ⟪directionalConvection u v x, v x⟫_ℝ + (1 / 2) * ∫ x in Ω, ‖v x‖ ^ 2 * spatialDiv u x =
  (1 / 2) * ∫ y in frontier Ω, ‖v y‖ ^ 2 * ⟪u y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure`. -/
theorem convective_skew_gaussGreen
    {Ω U : Set Euc} {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u v : Vec} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U) :
    (∫ x in Ω, ⟪directionalConvection u v x, v x⟫_ℝ) +
        (1 / 2 : ℝ) * (∫ x in Ω, ‖v x‖ ^ 2 * spatialDiv u x) =
      (1 / 2 : ℝ) * ∫ y in frontier Ω,
        ‖v y‖ ^ 2 * ⟪u y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨χ, hχ_smooth, _, hχ_one, _, hχ_supp⟩ := hK.exists_contDiff_cutoff hU hsub
  let uExt : Vec := fun x ↦ χ x • u x
  let fExt : Sca := fun x ↦ (1 / 2 : ℝ) * ‖χ x • v x‖ ^ 2
  have huExt_cd : ContDiff ℝ 1 uExt :=
    hu.contDiff_smul_of_tsupport_subset hU (hχ_smooth.of_le (by simp)).contDiffOn hχ_supp
  have hvExt_cd : ContDiff ℝ 1 (fun x ↦ χ x • v x) :=
    hv.contDiff_smul_of_tsupport_subset hU (hχ_smooth.of_le (by simp)).contDiffOn hχ_supp
  have hfExt_cd : ContDiff ℝ 1 fExt :=
    contDiff_const.mul (hvExt_cd.norm_sq ℝ)
  have hgg := integral_mul_fderivDivergence_add_inner_gradient hD hfExt_cd huExt_cd
  have hcl_eq : ∀ x ∈ closure Ω, fExt x = (1 / 2 : ℝ) * ‖v x‖ ^ 2 ∧ uExt x = u x ∧
      fderivDivergence uExt x = spatialDiv u x ∧
      ⟪∇ fExt x, uExt x⟫_ℝ = ⟪directionalConvection u v x, v x⟫_ℝ := by
    intro x hx
    have hnhds_u : uExt =ᶠ[𝓝 x] u := by
      filter_upwards [mem_interior_iff_mem_nhds.mp (hχ_one hx)] with y (hy : χ y = 1)
      simp [uExt, hy]
    have hnhds_f : fExt =ᶠ[𝓝 x] fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2 := by
      filter_upwards [mem_interior_iff_mem_nhds.mp (hχ_one hx)] with y (hy : χ y = 1)
      simp [fExt, hy]
    refine ⟨hnhds_f.self_of_nhds, hnhds_u.self_of_nhds, ?_, ?_⟩
    · have hdiv_eq : fderivDivergence uExt x = spatialDiv uExt x := by
        rw [fderivDivergence_apply, spatialDiv_apply]
        rfl
      rw [hdiv_eq, spatialDiv_apply, spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (fun y ↦ uExt y i) =ᶠ[𝓝 x] fun y ↦ u y i :=
        hnhds_u.mono fun y hy ↦ by simp [hy]
      exact partialDeriv_congr_nhds i hi
    · have hvd : DifferentiableAt ℝ v x :=
        (hv.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt one_ne_zero
      have hfd_norm : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2)
          (((1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ (v x))).comp (fderiv ℝ v x)) x :=
        ((hasStrictFDerivAt_norm_sq (v x)).hasFDerivAt.const_mul (1 / 2 : ℝ)).comp x hvd.hasFDerivAt
      have hfd_f : fderiv ℝ fExt x =
          ((1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ (v x))).comp (fderiv ℝ v x) := by
        rw [hnhds_f.fderiv_eq, hfd_norm.fderiv]
      rw [inner_gradient_left, hfd_f, hnhds_u.self_of_nhds]
      change (1 / 2 : ℝ) * ((2 : ℕ) • innerSL ℝ (v x) (fderiv ℝ v x (u x))) = _
      rw [innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
        directionalConvection_apply, real_inner_comm (v x)]
      ring
  have hint1 : IntegrableOn (fun x ↦ ⟪directionalConvection u v x, v x⟫_ℝ) Ω volume := by
    have hconv_cont : ContinuousOn (fun x ↦ directionalConvection u v x) (closure Ω) := by
      intro x hx
      have hvd := (hv.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
        (hU.mem_nhds (hsub hx))
      have hud := hu.continuousOn.continuousAt (hU.mem_nhds (hsub hx))
      exact (hvd.clm_apply hud).continuousWithinAt
    exact (hconv_cont.inner (hv.continuousOn.mono hsub)).integrableOn_compact hK
      |>.mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * (‖v x‖ ^ 2 * spatialDiv u x)) Ω volume := by
    have hdiv_cd : ContDiffOn ℝ 0 (spatialDiv u) U := by
      have hEq : spatialDiv u = fun x ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x := rfl
      rw [hEq]
      exact ContDiffOn.sum fun i _ ↦
        ContDiffOn.partialDeriv
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hu (mapsTo_univ _ _))
          hU (m := 0) le_rfl i
    exact (continuousOn_const.mul
      (((hv.continuousOn.mono hsub).norm.pow 2).mul
        (hdiv_cd.continuousOn.mono hsub))).integrableOn_compact hK
      |>.mono_set subset_closure
  have hlhs : ∫ x in Ω, (fExt x * fderivDivergence uExt x + ⟪∇ fExt x, uExt x⟫_ℝ) =
      (∫ x in Ω, ⟪directionalConvection u v x, v x⟫_ℝ) +
        (1 / 2 : ℝ) * (∫ x in Ω, ‖v x‖ ^ 2 * spatialDiv u x) := by
    rw [← integral_const_mul, ← integral_add hint1 hint2]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    obtain ⟨h1, _, h3, h4⟩ := hcl_eq x (subset_closure hx)
    rw [h1, h3, h4]
    ring
  have hrhs : ∫ y in frontier Ω, fExt y * ⟪uExt y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure =
      (1 / 2 : ℝ) * ∫ y in frontier Ω,
        ‖v y‖ ^ 2 * ⟪u y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
    obtain ⟨h1, h2, _, _⟩ := hcl_eq y (frontier_subset_closure hy)
    rw [h1, h2]
    ring
  rwa [hlhs, hrhs] at hgg

/-- **Skew-symmetry of convection for divergence-free tangent velocity**: if `spatialDiv u = 0` on
`Ω` and `⟪u, D.outwardNormal⟫_ℝ = 0` on `frontier Ω`, then
`∫ x in Ω, ⟪directionalConvection u v x, v x⟫_ℝ = 0`. -/
theorem convective_orthogonal_of_div_zero_normal_zero
    {Ω U : Set Euc} {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u v : Vec} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    (hdiv : ∀ x ∈ Ω, spatialDiv u x = 0)
    (hbdy : ∀ y ∈ frontier Ω, ⟪u y, D.outwardNormal y⟫_ℝ = 0) :
    ∫ x in Ω, ⟪directionalConvection u v x, v x⟫_ℝ = 0 := by
  have hskew := convective_skew_gaussGreen hD hΩ_open hΩ_bdd hU hsub hu hv
  have hbulk0 : ∫ x in Ω, ‖v x‖ ^ 2 * spatialDiv u x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hdiv x hx, mul_zero]
  have hbd0 : ∫ y in frontier Ω, ‖v y‖ ^ 2 * ⟪u y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hbdy y hy, mul_zero]
  linarith

end GaussGreenIdentities

/-! ### 3. Parametric Differentiation Under Volume and Boundary Integrals -/

section ParametricIntegralCalculus

variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

private theorem hasDerivAt_integral_of_continuousOn_deriv_compact
    {s K U : Set Euc} (hs_meas : MeasurableSet s) (hsK : s ⊆ K) (hK : IsCompact K)
    (hsub : K ⊆ U) {μ : Measure Euc} [IsFiniteMeasure (μ.restrict s)]
    {I : Set ℝ} (hI : IsOpen I) {F F' : ℝ → Euc → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (I ×ˢ U))
    (hF_deriv : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s ↦ F s x) (F' t x) t)
    (hF'_cont : ContinuousOn (Function.uncurry F') (I ×ˢ U))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ ∫ x in s, F t x ∂μ) (∫ x in s, F' t₀ x ∂μ) t₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht₀)
  have hcb_sub : closedBall t₀ (r / 2) ⊆ I :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hcpt_prod : IsCompact (closedBall t₀ (r / 2) ×ˢ K) :=
    (isCompact_closedBall t₀ (r / 2)).prod hK
  have hprod_sub : closedBall t₀ (r / 2) ×ˢ K ⊆ I ×ˢ U :=
    Set.prod_mono hcb_sub hsub
  obtain ⟨M, hM⟩ := hcpt_prod.exists_bound_of_continuousOn (hF'_cont.mono hprod_sub)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (μ.restrict s) := by
    filter_upwards [ball_mem_nhds t₀ (by linarith : 0 < r / 2)] with t ht
    have htI : t ∈ I := hcb_sub (ball_subset_closedBall ht)
    have hcont_s : ContinuousOn (F t) s :=
      hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦
        ⟨htI, hsub (hsK hx)⟩
    exact hcont_s.aestronglyMeasurable hs_meas
  have hF_int : Integrable (F t₀) (μ.restrict s) := by
    have hcontK : ContinuousOn (F t₀) K :=
      hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht₀, hsub hx⟩
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcontK
    refine Integrable.of_bound hF_meas.self_of_nhds (max M₀ 0) ?_
    filter_upwards [ae_restrict_mem hs_meas] with x hx
    exact (hM₀ x (hsK hx)).trans (le_max_left _ _)
  have hF'_meas : AEStronglyMeasurable (F' t₀) (μ.restrict s) := by
    have hcont_s : ContinuousOn (F' t₀) s :=
      hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦
        ⟨ht₀, hsub (hsK hx)⟩
    exact hcont_s.aestronglyMeasurable hs_meas
  have hbound : ∀ᵐ x ∂(μ.restrict s), ∀ t ∈ ball t₀ (r / 2), ‖F' t x‖ ≤ max M 0 := by
    filter_upwards [ae_restrict_mem hs_meas] with x hx t ht
    exact (hM (t, x) ⟨ball_subset_closedBall ht, hsK hx⟩).trans (le_max_left _ _)
  have hdiff : ∀ᵐ x ∂(μ.restrict s),
      ∀ t ∈ ball t₀ (r / 2), HasDerivAt (fun u ↦ F u x) (F' t x) t := by
    filter_upwards [ae_restrict_mem hs_meas] with x hx t ht
    exact hF_deriv t (hcb_sub (ball_subset_closedBall ht)) x (hsub (hsK hx))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds t₀ (by linarith : 0 < r / 2)) hF_meas hF_int hF'_meas hbound
    (integrable_const (max M 0)) hdiff).2

/-- **Parametric Leibniz differentiation under volume integrals** on a bounded open domain
`Ω ⊆ ℝ^d` (`closure Ω ⊆ U`). -/
theorem hasDerivAt_setIntegral_of_continuousOn_deriv
    {Ω U : Set Euc} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hsub : closure Ω ⊆ U) {I : Set ℝ} (hI : IsOpen I)
    {F F' : ℝ → Euc → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (I ×ˢ U))
    (hF_deriv : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s ↦ F s x) (F' t x) t)
    (hF'_cont : ContinuousOn (Function.uncurry F') (I ×ˢ U))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ ∫ x in Ω, F t x) (∫ x in Ω, F' t₀ x) t₀ := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simp [hΩ_bdd.measure_lt_top]⟩
  exact hasDerivAt_integral_of_continuousOn_deriv_compact hΩ_open.measurableSet subset_closure
    hΩ_bdd.isCompact_closure hsub hI hF_cont hF_deriv hF'_cont ht₀

/-- **Parametric Leibniz differentiation under boundary surface integrals** on any bounded
Gauss--Green domain `(Ω, D)` (`closure Ω ⊆ U`). -/
theorem hasDerivAt_boundaryIntegral_of_continuousOn_deriv
    {Ω U : Set Euc} {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    (hΩ_bdd : Bornology.IsBounded Ω) (hsub : closure Ω ⊆ U)
    {I : Set ℝ} (hI : IsOpen I) {G G' : ℝ → Euc → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (I ×ˢ U))
    (hG_deriv : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s ↦ G s x) (G' t x) t)
    (hG'_cont : ContinuousOn (Function.uncurry G') (I ×ˢ U))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ ∫ y in frontier Ω, G t y ∂D.boundaryMeasure)
      (∫ y in frontier Ω, G' t₀ y ∂D.boundaryMeasure) t₀ := by
  have hfin : IsFiniteMeasure D.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.1
  have : IsFiniteMeasure (D.boundaryMeasure.restrict (frontier Ω)) :=
    ⟨(Measure.restrict_apply_le _ _).trans_lt (measure_lt_top D.boundaryMeasure _)⟩
  exact hasDerivAt_integral_of_continuousOn_deriv_compact isClosed_frontier.measurableSet
    frontier_subset_closure hΩ_bdd.isCompact_closure hsub hI hG_cont hG_deriv hG'_cont ht₀

/-- **Time derivative of quadratic scalar energy**:
`d/dt (1/2 ∫_Ω f(t, x)^2 dx) = ∫_Ω f(t, x) * ∂_t f(t, x) dx`. -/
theorem hasDerivAt_half_setIntegral_sq
    {Ω U : Set Euc} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U) {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → Euc → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ U))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∫ x in Ω, f t x ^ 2)
      (∫ x in Ω, f t₀ x * deriv (fun s ↦ f s x) t₀) t₀ := by
  let ft : ℝ → Euc → ℝ := fun t x ↦ fderiv ℝ (Function.uncurry f) (t, x) (1, 0)
  have hIU : IsOpen (I ×ˢ U) := hI.prod hU
  have hft_deriv : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s ↦ f s x) (ft t x) t := by
    intro t ht x hx
    have hfd := (hf.contDiffAt (hIU.mem_nhds (⟨ht, hx⟩ : (t, x) ∈ I ×ˢ U))).differentiableAt
      one_ne_zero
    have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ Euc) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
    exact (hfd.hasFDerivAt.comp t hinl).hasDerivAt
  have hft_eq : ∀ t ∈ I, ∀ x ∈ U,
      deriv (fun s ↦ f s x) t = ft t x := fun t ht x hx ↦
    (hft_deriv t ht x hx).deriv
  have hft_cont : ContinuousOn (Function.uncurry ft) (I ×ˢ U) := fun p hp ↦
    (((hf.continuousOn_fderiv_of_isOpen hIU le_rfl).continuousAt
      (hIU.mem_nhds hp)).clm_apply continuousAt_const).continuousWithinAt
  have hsq_deriv : ∀ t ∈ I, ∀ x ∈ U,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * f s x ^ 2) (f t x * ft t x) t := by
    intro t ht x hx
    convert (((hft_deriv t ht x hx).fun_pow 2).const_mul (1 / 2 : ℝ)) using 1
    ring
  have hF_cont : ContinuousOn (Function.uncurry fun t x ↦ (1 / 2 : ℝ) * f t x ^ 2) (I ×ˢ U) :=
    continuousOn_const.mul (hf.continuousOn.pow 2)
  have hF'_cont : ContinuousOn (Function.uncurry fun t x ↦ f t x * ft t x) (I ×ˢ U) :=
    hf.continuousOn.mul hft_cont
  have h := hasDerivAt_setIntegral_of_continuousOn_deriv hΩ_open hΩ_bdd hsub hI
    hF_cont hsq_deriv hF'_cont ht₀
  have hrhs : (∫ x in Ω, f t₀ x * ft t₀ x) =
      ∫ x in Ω, f t₀ x * deriv (fun s ↦ f s x) t₀ := by
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    rw [hft_eq t₀ ht₀ x (hsub (subset_closure hx))]
  rw [hrhs] at h
  simpa only [integral_const_mul] using h

/-- **Time derivative of vector kinetic energy**:
`d/dt (1/2 ∫_Ω ‖u(t, x)‖^2 dx) = ∫_Ω ⟪∂_t u(t, x), u(t, x)⟫_ℝ dx`. -/
theorem hasDerivAt_half_setIntegral_norm_sq
    {Ω U : Set Euc} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U) {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → Euc → Euc} (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ U))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∫ x in Ω, ‖u t x‖ ^ 2)
      (∫ x in Ω, ⟪deriv (fun s ↦ u s x) t₀, u t₀ x⟫_ℝ) t₀ := by
  let ut : ℝ → Euc → Euc := fun t x ↦ fderiv ℝ (Function.uncurry u) (t, x) (1, 0)
  have hIU : IsOpen (I ×ˢ U) := hI.prod hU
  have hut_deriv : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s ↦ u s x) (ut t x) t := by
    intro t ht x hx
    have hfd := (hu.contDiffAt (hIU.mem_nhds (⟨ht, hx⟩ : (t, x) ∈ I ×ˢ U))).differentiableAt
      one_ne_zero
    have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ Euc) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
    exact (hfd.hasFDerivAt.comp t hinl).hasDerivAt
  have hut_eq : ∀ t ∈ I, ∀ x ∈ U,
      deriv (fun s ↦ u s x) t = ut t x := fun t ht x hx ↦
    (hut_deriv t ht x hx).deriv
  have hut_cont : ContinuousOn (Function.uncurry ut) (I ×ˢ U) := fun p hp ↦
    (((hu.continuousOn_fderiv_of_isOpen hIU le_rfl).continuousAt
      (hIU.mem_nhds hp)).clm_apply continuousAt_const).continuousWithinAt
  have hnorm_deriv : ∀ t ∈ I, ∀ x ∈ U,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖u s x‖ ^ 2) ⟪ut t x, u t x⟫_ℝ t := by
    intro t ht x hx
    have hd := ((hasStrictFDerivAt_norm_sq (u t x)).hasFDerivAt.const_mul
      (1 / 2 : ℝ)).comp_hasDerivAt t (hut_deriv t ht x hx)
    have hval : ((1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ (u t x))) (ut t x) = ⟪ut t x, u t x⟫_ℝ := by
      change (1 / 2 : ℝ) * ((2 : ℕ) • innerSL ℝ (u t x) (ut t x)) = ⟪ut t x, u t x⟫_ℝ
      rw [innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, real_inner_comm (u t x)]
      ring
    exact hval ▸ hd
  have hF_cont : ContinuousOn (Function.uncurry fun t x ↦ (1 / 2 : ℝ) * ‖u t x‖ ^ 2)
      (I ×ˢ U) :=
    continuousOn_const.mul (hu.continuousOn.norm.pow 2)
  have hF'_cont : ContinuousOn (Function.uncurry fun t x ↦ ⟪ut t x, u t x⟫_ℝ) (I ×ˢ U) :=
    hut_cont.inner hu.continuousOn
  have h := hasDerivAt_setIntegral_of_continuousOn_deriv hΩ_open hΩ_bdd hsub hI
    hF_cont hnorm_deriv hF'_cont ht₀
  have hrhs : (∫ x in Ω, ⟪ut t₀ x, u t₀ x⟫_ℝ) =
      ∫ x in Ω, ⟪deriv (fun s ↦ u s x) t₀, u t₀ x⟫_ℝ := by
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    rw [hut_eq t₀ ht₀ x (hsub (subset_closure hx))]
  rw [hrhs] at h
  simpa only [integral_const_mul] using h

/-- **Time derivative of Dirichlet gradient energy**:
`d/dt (1/2 ∫_Ω ‖∇φ(t, x)‖^2 dx) = ∫_Ω ⟪∇φ(t, x), ∇(∂_t φ)(t, x)⟫_ℝ dx` for jointly `C²` fields
`φ`. -/
theorem hasDerivAt_half_setIntegral_grad_norm_sq
    {Ω U : Set Euc} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U) {I : Set ℝ} (hI : IsOpen I)
    {φ : ℝ → Euc → ℝ} (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (I ×ˢ U))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∫ x in Ω, ‖spatialGrad (φ t) x‖ ^ 2)
      (∫ x in Ω, ⟪spatialGrad (φ t₀) x,
        spatialGrad (fun y ↦ deriv (fun s ↦ φ s y) t₀) x⟫_ℝ) t₀ := by
  let Φ : ℝ × Euc → ℝ := Function.uncurry φ
  have hIU : IsOpen (I ×ˢ U) := hI.prod hU
  have hpi : ∀ t ∈ I, ∀ x ∈ U, ∀ i : Fin d,
      partialDeriv i (φ t) x = fderiv ℝ Φ (t, x) (0, EuclideanSpace.single i 1) := by
    intro t ht x hx i
    have hfd := (hφ.contDiffAt (hIU.mem_nhds (⟨ht, hx⟩ : (t, x) ∈ I ×ˢ U))).differentiableAt
      (by norm_num)
    have hinr : HasFDerivAt (fun y : Euc ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ Euc) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hfd_t : HasFDerivAt (φ t)
        ((fderiv ℝ Φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Euc)) x :=
      hfd.hasFDerivAt.comp x hinr
    rw [partialDeriv_apply, hfd_t.fderiv]
    rfl
  have hpt : ∀ t ∈ I, ∀ x ∈ U,
      deriv (fun s ↦ φ s x) t = fderiv ℝ Φ (t, x) (1, 0) := by
    intro t ht x hx
    have hfd := (hφ.contDiffAt (hIU.mem_nhds (⟨ht, hx⟩ : (t, x) ∈ I ×ˢ U))).differentiableAt
      (by norm_num)
    have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ Euc) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
    exact (hfd.hasFDerivAt.comp t hinl).hasDerivAt.deriv
  have hcomm : ∀ t ∈ I, ∀ x ∈ U, ∀ i : Fin d,
      HasDerivAt (fun s ↦ partialDeriv i (φ s) x)
        (partialDeriv i (fun y ↦ deriv (fun s ↦ φ s y) t) x) t := by
    intro t ht x hx i
    have hcd2 : ContDiffAt ℝ 2 Φ (t, x) :=
      hφ.contDiffAt (hIU.mem_nhds (⟨ht, hx⟩ : (t, x) ∈ I ×ˢ U))
    have hfd2 : DifferentiableAt ℝ (fderiv ℝ Φ) (t, x) :=
      (hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsymm : fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0) (0, EuclideanSpace.single i 1) =
        fderiv ℝ (fderiv ℝ Φ) (t, x) (0, EuclideanSpace.single i 1) (1, 0) :=
      (hcd2.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, EuclideanSpace.single i 1)
    have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ Euc) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
    have hdt_pi : HasDerivAt (fun s ↦ fderiv ℝ Φ (s, x) (0, EuclideanSpace.single i 1))
        (fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0) (0, EuclideanSpace.single i 1)) t := by
      let ev := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))
      change HasDerivAt (fun s ↦ ev (fderiv ℝ Φ (s, x)))
        (ev (fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0))) t
      exact (ev.hasFDerivAt.comp t (hfd2.hasFDerivAt.comp t hinl)).hasDerivAt
    have hinr : HasFDerivAt (fun y : Euc ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ Euc) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hdi_pt : HasFDerivAt (fun y ↦ fderiv ℝ Φ (t, y) (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Euc))).comp
          ((fderiv ℝ (fderiv ℝ Φ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Euc))) x := by
      let ev := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Euc))
      change HasFDerivAt (fun y ↦ ev (fderiv ℝ Φ (t, y)))
        ((ev.comp (fderiv ℝ (fderiv ℝ Φ) (t, x))).comp (ContinuousLinearMap.inr ℝ ℝ Euc)) x
      exact ev.hasFDerivAt.comp x (hfd2.hasFDerivAt.comp x hinr)
    have hpi_ev : (fun y ↦ deriv (fun s ↦ φ s y) t) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ Φ (t, y) (1, 0) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hpt t ht y hy
    have hdi_val : partialDeriv i (fun y ↦ deriv (fun s ↦ φ s y) t) x =
        fderiv ℝ (fderiv ℝ Φ) (t, x) (0, EuclideanSpace.single i 1) (1, 0) := by
      rw [partialDeriv_congr_nhds i hpi_ev, partialDeriv_apply, hdi_pt.fderiv]
      rfl
    have hds_ev : (fun s ↦ partialDeriv i (φ s) x) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ Φ (s, x) (0, EuclideanSpace.single i 1) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact hpi s hs x hx i
    rw [hdi_val, ← hsymm]
    exact hdt_pi.congr_of_eventuallyEq hds_ev
  have hgrad_deriv : ∀ t ∈ I, ∀ x ∈ U,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖spatialGrad (φ s) x‖ ^ 2)
        ⟪spatialGrad (φ t) x, spatialGrad (fun y ↦ deriv (fun s ↦ φ s y) t) x⟫_ℝ t := by
    intro t ht x hx
    have hnorm_eq : ∀ s : ℝ, (1 / 2 : ℝ) * ‖spatialGrad (φ s) x‖ ^ 2 =
        ∑ i : Fin d, (1 / 2 : ℝ) * partialDeriv i (φ s) x ^ 2 := by
      intro s
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [spatialGrad_apply, Real.norm_eq_abs, sq_abs]
    have hsum_d : HasDerivAt (fun s ↦ ∑ i : Fin d, (1 / 2 : ℝ) * partialDeriv i (φ s) x ^ 2)
        (∑ i : Fin d, partialDeriv i (φ t) x *
          partialDeriv i (fun y ↦ deriv (fun s ↦ φ s y) t) x) t := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      convert (((hcomm t ht x hx i).fun_pow 2).const_mul (1 / 2 : ℝ)) using 1
      ring
    simp_rw [← hnorm_eq] at hsum_d
    have hval : (∑ i : Fin d, partialDeriv i (φ t) x *
          partialDeriv i (fun y ↦ deriv (fun s ↦ φ s y) t) x) =
        ⟪spatialGrad (φ t) x, spatialGrad (fun y ↦ deriv (fun s ↦ φ s y) t) x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, spatialGrad_apply, mul_comm]
    rwa [hval] at hsum_d
  have hsmul : ∀ (f : ℝ × Euc → ℝ) (c : Euc),
      ContDiffOn ℝ 0 f (I ×ˢ U) → ContDiffOn ℝ 0 (fun p ↦ f p • c) (I ×ˢ U) :=
    fun f c hf ↦ hf.smul contDiffOn_const
  have hEq_euc : ∀ w : Euc, w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := fun w ↦ by
    ext k
    change w k = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
      (∑ j : Fin d, w j • EuclideanSpace.single j (1 : ℝ))) k
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ j : Fin d,
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) (w j • EuclideanSpace.single j (1 : ℝ))) k =
          if j = k then w j else 0 := fun j ↦ by
      change w j * Pi.single (M := fun _ : Fin d ↦ ℝ) j (1 : ℝ) k = _
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    simp [hterm]
  have hgrad_cont : ContinuousOn (fun p : ℝ × Euc ↦ spatialGrad (φ p.1) p.2) (I ×ˢ U) := by
    have hEq : (fun p : ℝ × Euc ↦ spatialGrad (φ p.1) p.2) =
        fun p : ℝ × Euc ↦
          ∑ i : Fin d, partialDeriv i (φ p.1) p.2 • EuclideanSpace.single i (1 : ℝ) :=
      funext fun p ↦ hEq_euc _
    rw [hEq]
    refine ContDiffOn.continuousOn (ContDiffOn.sum fun i _ ↦
      hsmul (fun p ↦ partialDeriv i (φ p.1) p.2) (EuclideanSpace.single i (1 : ℝ)) fun p hp ↦ ?_)
    let ev := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))
    have hfd_cont : ContDiffAt ℝ 0 (fun q : ℝ × Euc ↦ ev (fderiv ℝ Φ q)) p :=
      ev.contDiff.contDiffAt.comp p
        ((hφ.contDiffAt (hIU.mem_nhds hp)).fderiv_right (m := 0) (by norm_num))
    refine hfd_cont.contDiffWithinAt.congr_of_eventuallyEq ?_ (hpi p.1 hp.1 p.2 hp.2 i)
    filter_upwards [nhdsWithin_le_nhds (hIU.mem_nhds hp)] with q hq
    exact hpi q.1 hq.1 q.2 hq.2 i
  have hgrad_dt_cont : ContinuousOn
      (fun p : ℝ × Euc ↦ spatialGrad (fun y ↦ deriv (fun s ↦ φ s y) p.1) p.2) (I ×ˢ U) := by
    have hEq : (fun p : ℝ × Euc ↦ spatialGrad (fun y ↦ deriv (fun s ↦ φ s y) p.1) p.2) =
        fun p : ℝ × Euc ↦
          ∑ i : Fin d,
            partialDeriv i (fun y ↦ deriv (fun s ↦ φ s y) p.1) p.2 •
              EuclideanSpace.single i (1 : ℝ) :=
      funext fun p ↦ hEq_euc _
    rw [hEq]
    refine ContDiffOn.continuousOn (ContDiffOn.sum fun i _ ↦
      hsmul (fun p ↦ partialDeriv i (fun y ↦ deriv (fun s ↦ φ s y) p.1) p.2)
        (EuclideanSpace.single i (1 : ℝ)) fun p hp ↦ ?_)
    let ev₁ := ContinuousLinearMap.apply ℝ ((ℝ × Euc) →L[ℝ] ℝ)
      ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))
    let ev₂ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Euc))
    have hev2 : ContDiffAt ℝ 0 (fun q : ℝ × Euc ↦ ev₂ (ev₁ (fderiv ℝ (fderiv ℝ Φ) q))) p :=
      ev₂.contDiff.contDiffAt.comp p (ev₁.contDiff.contDiffAt.comp p
        (((hφ.contDiffAt (hIU.mem_nhds hp)).fderiv_right (m := 1)
          (by norm_num)).fderiv_right (m := 0) le_rfl))
    have heq_on : ∀ q ∈ I ×ˢ U,
        partialDeriv i (fun y ↦ deriv (fun s ↦ φ s y) q.1) q.2 =
          ev₂ (ev₁ (fderiv ℝ (fderiv ℝ Φ) q)) := by
      intro q hq
      have hfd2 : DifferentiableAt ℝ (fderiv ℝ Φ) q :=
        ((hφ.contDiffAt (hIU.mem_nhds hq)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt (by norm_num)
      have hinr : HasFDerivAt (fun y : Euc ↦ (q.1, y)) (ContinuousLinearMap.inr ℝ ℝ Euc) q.2 :=
        (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
      have hdi_pt : HasFDerivAt (fun y ↦ fderiv ℝ Φ (q.1, y) (1, 0))
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Euc))).comp
            ((fderiv ℝ (fderiv ℝ Φ) q).comp (ContinuousLinearMap.inr ℝ ℝ Euc))) q.2 := by
        let ev := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Euc))
        change HasFDerivAt (fun y ↦ ev (fderiv ℝ Φ (q.1, y)))
          ((ev.comp (fderiv ℝ (fderiv ℝ Φ) q)).comp (ContinuousLinearMap.inr ℝ ℝ Euc)) q.2
        exact ev.hasFDerivAt.comp q.2 (hfd2.hasFDerivAt.comp q.2 hinr)
      have hpi_ev : (fun y ↦ deriv (fun s ↦ φ s y) q.1) =ᶠ[𝓝 q.2]
          fun y ↦ fderiv ℝ Φ (q.1, y) (1, 0) := by
        filter_upwards [hU.mem_nhds hq.2] with y hy
        exact hpt q.1 hq.1 y hy
      rw [partialDeriv_congr_nhds i hpi_ev, partialDeriv_apply, hdi_pt.fderiv]
      rfl
    refine hev2.contDiffWithinAt.congr_of_eventuallyEq ?_ (heq_on p hp)
    filter_upwards [nhdsWithin_le_nhds (hIU.mem_nhds hp)] with q hq
    exact heq_on q hq
  have hF_cont : ContinuousOn
      (Function.uncurry fun t x ↦ (1 / 2 : ℝ) * ‖spatialGrad (φ t) x‖ ^ 2) (I ×ˢ U) :=
    continuousOn_const.mul (hgrad_cont.norm.pow 2)
  have hF'_cont : ContinuousOn
      (Function.uncurry fun t x ↦
        ⟪spatialGrad (φ t) x, spatialGrad (fun y ↦ deriv (fun s ↦ φ s y) t) x⟫_ℝ) (I ×ˢ U) :=
    hgrad_cont.inner hgrad_dt_cont
  have h := hasDerivAt_setIntegral_of_continuousOn_deriv hΩ_open hΩ_bdd hsub hI
    hF_cont hgrad_deriv hF'_cont ht₀
  simpa only [integral_const_mul] using h

end ParametricIntegralCalculus

/-! ### 4. Tangential Frame Equivalence and Unit-Disk Witnesses -/

section TangentialFrameAndWitnesses

/-- **Tangential frame equivalence**: in any real inner product space `E`, for any normal vector
`ν : E` and any indexed family `τ : ι → E` spanning `(ℝ ∙ ν)ᗮ`, a linear functional
`L : E →ₗ[ℝ] ℝ` vanishes on every vector orthogonal to `ν` (`⟪w, ν⟫_ℝ = 0`) if and only if
`L (τ i) = 0` for every `i : ι`. -/
theorem forall_orth_inner_eq_iff_orthonormalBasis
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : E} (τ : ι → E) (hspan : Submodule.span ℝ (Set.range τ) = (ℝ ∙ ν)ᗮ)
    (L : E →ₗ[ℝ] ℝ) :
    (∀ w : E, ⟪w, ν⟫_ℝ = 0 → L w = 0) ↔ (∀ i : ι, L (τ i) = 0) := by
  have horth : ∀ i : ι, ⟪τ i, ν⟫_ℝ = 0 := by
    intro i
    have hmem : τ i ∈ (ℝ ∙ ν)ᗮ := hspan ▸ Submodule.subset_span (Set.mem_range_self i)
    rwa [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
  refine ⟨fun h i ↦ h (τ i) (horth i), fun h w hw ↦ ?_⟩
  have hw_mem : w ∈ Submodule.span ℝ (Set.range τ) := by
    rw [hspan, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hw
  clear hw
  induction hw_mem using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact h i
  | zero => exact map_zero L
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, smul_eq_mul, hx, mul_zero]

/-- Positive witness on `ball 0 1 ⊆ ℝ²` (`PaperLib.MeasureTheory.ballGaussGreenBundle 2 0 1`):
Green's first identity holds for `u(x) = x₀` and `v(x) = ‖x‖^2` with radial unit outward
normal. -/
theorem green_first_identity_unitDisk_witness :
    let Ω := ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    let D := PaperLib.MeasureTheory.ballGaussGreenBundle 2 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    (∫ x in Ω, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) + (∫ x in Ω, u x * Δ v x) =
      ∫ y in frontier Ω, u y * ⟪spatialGrad v y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure :=
  green_first_identity_gaussGreen
    (PaperLib.MeasureTheory.isGaussGreenBoundaryDomain_ball (by norm_num) 0 one_pos)
    isOpen_ball isBounded_ball isOpen_univ (subset_univ _)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
    ((contDiff_norm_sq ℝ : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)).contDiffOn)

/-- Separation witness on `ball 0 1 ⊆ ℝ²`: for `u(x) = 1` and `v(x) = ‖x‖^2`,
`∫_Ω u Δv dx = 4 |Ω| > 0`, demonstrating that omitting the boundary flux integral violates Green's
first identity. -/
theorem not_green_first_identity_without_boundary_unitDisk :
    let Ω := ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    (∫ x in Ω, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) + (∫ x in Ω, u x * Δ v x) ≠ 0 := by
  intro Ω u v
  have hgrad0 : ∀ x, spatialGrad u x = 0 := fun x ↦ by
    ext i; simp [u, spatialGrad_apply]
  have hΔ4 : ∀ x, Δ v x = 4 := fun x ↦ by
    rw [TauCeti.laplacian_norm_sq x, finrank_euclideanSpace_fin]
    norm_num
  have h1 : (∫ x in Ω, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [hgrad0 x]
  have h2 : (∫ x in Ω, u x * Δ v x) = 4 * volume.real Ω := by
    simp_rw [u, one_mul, hΔ4, setIntegral_const, smul_eq_mul, mul_comm (volume.real Ω)]
  have hvol : 0 < volume.real Ω := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2))
      one_pos).ne' isBounded_ball.measure_lt_top.ne
  linarith

end TangentialFrameAndWitnesses

end PDE
