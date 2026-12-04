/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Kahler.Submanifold.ExtrinsicRicci

import PaperLib.Geometry.Riemannian.CodimOneGauss
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Riemannian.Adjoint
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Real Hypersurfaces in Kähler Manifolds and Complex Space Forms

Foundational pointwise, smooth-local, and Codazzi theory for codimension-one isometric immersions
`φ : M → N` (real hypersurfaces) into Kähler manifolds and complex space forms `(N, h, J_N, c)`:

1. **Reeb vector field and almost contact / tangential Kähler identities**:
   `PaperLib.KahlerSubmanifold.reebVector` (`ξ = -t ν`), unit-length and `dφ_x ξ = -J_N ν`
   identities, `P ξ = 0`, `P² X = -X + ⟪X, ξ⟫ • ξ`, and `‖P‖²_HS = n - 1` when
   `finrank ℝ E_N = finrank ℝ E_M + 1`.
2. **Hypersurface extrinsic Ricci, Ricci–Gauss, and scalar–Gauss identities**:
   `II(u, w) = ⟪A_ν u, w⟫ • ν`, `n • H = (tr A_ν) • ν`, `n² ‖H‖² = (tr A_ν)²`, `‖h‖² = tr(A_ν²)`,
   `Q_h = (tr A_ν) A_ν - A_ν²`, and the hypersurface Ricci–Gauss / scalar–Gauss identities in a
   complex space form.
3. **Smooth local unit normal, covariant derivative of `ξ`, and hypersurface Codazzi**:
   existence of `C^∞` local unit normal fields extending any unit normal vector, smoothness of
   `ξ` and `A_ν`, vanishing normal derivative `∇^⊥ ν = 0`, Weingarten identity
   `∇̃_u ν = -dφ(A_ν u)`, `∇_u ξ = P(A_ν u)`, and the complex-space-form Codazzi equation
   `⟪(∇_X A) Y - (∇_Y A) X, Z⟫ = (c / 4)(⟪X, ξ⟫ ⟪P Y, Z⟫ - ⟪Y, ξ⟫ ⟪P X, Z⟫ - 2 ⟪P X, Y⟫ ⟪Z, ξ⟫)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.KahlerSubmanifold.reebVector`, `PaperLib.KahlerSubmanifold.reebVector_def`,
  `PaperLib.KahlerSubmanifold.reebVector_eq_neg_normalTangentialKahlerOp`,
  `PaperLib.KahlerSubmanifold.norm_reebVector`, `PaperLib.KahlerSubmanifold.mfderiv_reebVector`,
  `PaperLib.KahlerSubmanifold.inner_reebVector_eq_inner_normalKahlerOp`,
  `PaperLib.KahlerSubmanifold.normalKahlerOp_eq_inner_reebVector_smul`,
  `PaperLib.KahlerSubmanifold.tangentialKahlerOp_reebVector`,
  `PaperLib.KahlerSubmanifold.tangentialKahlerOp_sq_unitNormal`,
  `PaperLib.KahlerSubmanifold.tangentialKahlerSqNorm_unitNormal`.
- `PaperLib.KahlerSubmanifold.manifoldSecondFundamentalForm_eq_inner_shapeOperator_smul`,
  `PaperLib.KahlerSubmanifold.meanCurvatureVector_eq_trace_shapeOperator_smul`,
  `PaperLib.KahlerSubmanifold.sq_norm_meanCurvatureVector_eq_trace_shapeOperator`,
  `PaperLib.KahlerSubmanifold.secondFundamentalFormNormSq_eq_trace_shapeOperator_sq`,
  `PaperLib.KahlerSubmanifold.extrinsicRicciOp_eq_shapeOperator_hypersurface`,
  `PaperLib.KahlerSubmanifold.ricciTensor_eq_of_isComplexSpaceForm_unitNormal`,
  `PaperLib.KahlerSubmanifold.scalarCurvature_eq_of_isComplexSpaceForm_unitNormal`.
- `PaperLib.KahlerSubmanifold.exists_contMDiff_unitNormal_around`,
  `PaperLib.KahlerSubmanifold.contMDiffOn_reebVector`,
  `PaperLib.KahlerSubmanifold.contMDiffOn_immersionShapeOperator`,
  `PaperLib.KahlerSubmanifold.normalCovDeriv_unitNormal_eq_zero`,
  `PaperLib.KahlerSubmanifold.pullbackCovDeriv_unitNormal_eq_neg_mfderiv_shapeOperator`,
  `PaperLib.KahlerSubmanifold.leviCivitaConnection_reebVector_eq_tangentialKahlerOp_shapeOperator`,
  `PaperLib.KahlerSubmanifold.inner_hom_shapeOperator_sub_eq_kahlerModelCurvature`.
-/

public section

open Bundle FiberBundle Function Manifold Module Set TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open TauCeti hiding meanCurvatureVector meanCurvatureVector_def
open CovariantDerivative hiding manifoldSecondFundamentalForm
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace PaperLib.KahlerSubmanifold

/-! ### 1. Reeb vector field and almost contact tangential identities -/

section ReebVector

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- The **characteristic (Reeb) tangent vector** `ξ := -t_x(ν) ∈ T_x M` associated to a normal
vector `ν ∈ T_{φ x} N`. For a codimension-one isometric immersion with unit normal `ν`, `ξ` is the
unique tangent vector satisfying `dφ_x(ξ) = -J_N(φ x) ν`. -/
def reebVector (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M)
    (ν : TangentSpace I_N (φ x)) : TangentSpace I_M x :=
  -normalTangentialKahlerOp I_M J_N φ x ν

variable {I_M}

/-- Definitional expansion of `reebVector`. -/
theorem reebVector_def (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M)
    (ν : TangentSpace I_N (φ x)) :
    reebVector I_M J_N φ x ν = -normalTangentialKahlerOp I_M J_N φ x ν := by
  rw [reebVector]

/-- Equality with `-normalTangentialKahlerOp`. -/
theorem reebVector_eq_neg_normalTangentialKahlerOp (J_N : SmoothAlmostComplexStructure I_N N)
    (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x)) :
    reebVector I_M J_N φ x ν = -normalTangentialKahlerOp I_M J_N φ x ν := by
  rw [reebVector]

/-- For a codimension-one isometric immersion with unit normal `ν`, `dφ_x(ξ) = -J_N(φ x) ν`. -/
theorem mfderiv_reebVector {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    mfderiv I_M I_N φ x (reebVector I_M J_N φ x ν) = -J_N (φ x) ν := by
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  have hdim : Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1 :=
    (finrank_orthogonal_range_mfderiv_eq_one_iff hφ x).mpr hcodim
  have hf_eq : normalEndoKahlerOp I_M J_N φ x ν = 0 := by
    rw [eq_inner_smul_of_finrank_orthogonal_eq_one hdim hν_mem hν_norm
      (normalEndoKahlerOp_mem_orthogonal J_N φ x ν), normalEndoKahlerOp_apply]
    dsimp only
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hν_mem, hJN.inner_apply_self, zero_smul]
  have hJ := J_apply_eq_mfderiv_normalTangential_add_normalEndo J_N hφ x hν_mem
  rw [hf_eq, add_zero] at hJ
  rw [reebVector_def, map_neg, hJ]

/-- For a codimension-one isometric immersion with unit normal `ν`, `‖ξ‖ = 1`. -/
theorem norm_reebVector {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    ‖reebVector I_M J_N φ x ν‖ = 1 := by
  rw [← hφ.norm_mfderiv x, mfderiv_reebVector hJN hcodim hφ x hν_mem hν_norm, norm_neg,
    hJN.norm_apply, hν_norm]

/-- Dual pairing `⟪X, ξ⟫ = ⟪F_x X, ν⟫` for any normal vector `ν`. -/
theorem inner_reebVector_eq_inner_normalKahlerOp {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) (X : TangentSpace I_M x)
    (ν : TangentSpace I_N (φ x)) :
    inner ℝ X (reebVector I_M J_N φ x ν) = inner ℝ (normalKahlerOp I_M J_N φ x X) ν := by
  rw [reebVector_def, inner_neg_right, inner_normalKahlerOp_eq_neg_inner_normalTangential hJN]

/-- Normal component formula `F_x X = ⟪X, ξ⟫ • ν` for a codimension-one unit normal `ν`. -/
theorem normalKahlerOp_eq_inner_reebVector_smul {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (X : TangentSpace I_M x) :
    normalKahlerOp I_M J_N φ x X = inner ℝ X (reebVector I_M J_N φ x ν) • ν := by
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  have hdim : Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1 :=
    (finrank_orthogonal_range_mfderiv_eq_one_iff hφ x).mpr hcodim
  rw [inner_reebVector_eq_inner_normalKahlerOp hJN φ x X ν]
  exact eq_inner_smul_of_finrank_orthogonal_eq_one hdim hν_mem hν_norm
    (normalKahlerOp_mem_orthogonal J_N φ x X)

/-- Almost-contact quadratic identity `P_x² X = -X + ⟪X, ξ⟫ • ξ`. -/
theorem tangentialKahlerOp_sq_unitNormal {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (X : TangentSpace I_M x) :
    tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X) =
      -X + inner ℝ X (reebVector I_M J_N φ x ν) • reebVector I_M J_N φ x ν := by
  have hid := tangentialKahlerOp_sq_add_normalTangential_normalKahler J_N hφ x X
  rw [normalKahlerOp_eq_inner_reebVector_smul hJN hcodim hφ x hν_mem hν_norm X, map_smul,
    show normalTangentialKahlerOp I_M J_N φ x ν = -reebVector I_M J_N φ x ν from by
      rw [reebVector_def, neg_neg],
    smul_neg, ← sub_eq_add_neg] at hid
  exact eq_add_of_sub_eq hid

/-- Kernel property `P_x ξ = 0` for the Reeb vector of a codimension-one unit normal `ν`. -/
theorem tangentialKahlerOp_reebVector {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    tangentialKahlerOp I_M J_N φ x (reebVector I_M J_N φ x ν) = 0 := by
  rw [← tangentialKahlerOp_sq_eq_zero_iff hJN φ x]
  rw [tangentialKahlerOp_sq_unitNormal hJN hcodim hφ x hν_mem hν_norm]
  rw [real_inner_self_eq_norm_sq, norm_reebVector hJN hcodim hφ x hν_mem hν_norm, one_pow,
    one_smul, neg_add_cancel]

/-- Squared Hilbert–Schmidt norm `‖P_x‖² = n - 1` for a codimension-one isometric immersion. -/
theorem tangentialKahlerSqNorm_unitNormal {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    tangentialKahlerSqNorm I_M J_N φ x = (Module.finrank ℝ E_M : ℝ) - 1 := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  have htr := trace_tangentialKahlerOp_sq (I_M := I_M) hJN φ x
  rw [LinearMap.trace_eq_sum_inner _ b] at htr
  have hsum :
      ∑ i, inner ℝ (b i) (((tangentialKahlerOp I_M J_N φ x).comp
          (tangentialKahlerOp I_M J_N φ x) : TangentSpace I_M x →L[ℝ] TangentSpace I_M x)
            (b i)) =
        -((Module.finrank ℝ E_M : ℝ) - 1) := by
    have hterm (i) :
        inner ℝ (b i) (((tangentialKahlerOp I_M J_N φ x).comp
            (tangentialKahlerOp I_M J_N φ x) : TangentSpace I_M x →L[ℝ] TangentSpace I_M x)
              (b i)) =
          -inner ℝ (b i) (b i) + (inner ℝ (reebVector I_M J_N φ x ν) (b i)) ^ 2 := by
      rw [ContinuousLinearMap.comp_apply,
        tangentialKahlerOp_sq_unitNormal hJN hcodim hφ x hν_mem hν_norm (b i), inner_add_right,
        inner_neg_right, real_inner_smul_right,
        real_inner_comm (b i) (reebVector I_M J_N φ x ν), sq]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have h1 : ∑ i, inner ℝ (b i) (b i) = (Module.finrank ℝ E_M : ℝ) := by
      simp only [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin,
        TauCeti.finrank_tangentSpace (I := I_M) x]
    have h2 : ∑ i, (inner ℝ (reebVector I_M J_N φ x ν) (b i)) ^ 2 = 1 := by
      have hs := b.sum_inner_mul_inner (reebVector I_M J_N φ x ν) (reebVector I_M J_N φ x ν)
      rw [real_inner_self_eq_norm_sq, norm_reebVector hJN hcodim hφ x hν_mem hν_norm, one_pow] at hs
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hs
      rw [sq, real_inner_comm (b i)]
    rw [h1, h2]
    ring
  simp_rw [ContinuousLinearMap.coe_coe] at htr
  rw [hsum] at htr
  linarith

end ReebVector

/-! ### 2. Hypersurface second fundamental form, extrinsic Ricci, and Gauss equations -/

section HypersurfaceExtrinsic

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [I_N.Boundaryless] [T2Space N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

omit [I_N.Boundaryless] [T2Space N] in
/-- For a codimension-one isometric immersion with unit normal `ν`, the second fundamental form is
`II(u, w) = ⟪A_ν u, w⟫ • ν`. -/
theorem manifoldSecondFundamentalForm_eq_inner_shapeOperator_smul
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} {r : ℕ∞ω} (hr : 2 ≤ r) (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (u w : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u w =
      inner ℝ (immersionShapeOperator I_M I_N φ x ν u) w • ν := by
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  have hdim : Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1 :=
    (finrank_orthogonal_range_mfderiv_eq_one_iff hφ x).mpr hcodim
  have hφ2 : ContMDiffAt I_M I_N 2 φ x := (hφ.of_le hr).contMDiff.contMDiffAt
  rw [inner_immersionShapeOperator_apply hφ2 ν u w]
  exact eq_inner_smul_of_finrank_orthogonal_eq_one hdim hν_mem hν_norm
    (manifoldSecondFundamentalForm_mem_orthogonal φ x u w)

omit [T2Space N] in
/-- For a codimension-one isometric immersion with unit normal `ν`,
`n • H = (tr A_ν) • ν`. -/
theorem meanCurvatureVector_eq_trace_shapeOperator_smul
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} {r : ℕ∞ω} (hr : 2 ≤ r) (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    (Module.finrank ℝ E_M : ℝ) • meanCurvatureVector I_M I_N φ x =
      LinearMap.trace ℝ (TangentSpace I_M x) (immersionShapeOperator I_M I_N φ x ν) • ν := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  have hφ2 := hφ.of_le hr
  have hsum :
      (Module.finrank ℝ E_M : ℝ) • meanCurvatureVector I_M I_N φ x =
        ∑ i, manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i) := by
    rw [meanCurvatureVector_def, ← tensionField_eq_sum_secondFundamentalForm hφ2 x b]
    by_cases hn : Module.finrank ℝ E_M = 0
    · have : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I_M x))) := by
        rw [TauCeti.finrank_tangentSpace (I := I_M) x, hn]; infer_instance
      rw [tensionField_eq_sum_secondFundamentalForm hφ2 x b]
      simp [hn]
    · rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]
  rw [hsum]
  simp_rw [manifoldSecondFundamentalForm_eq_inner_shapeOperator_smul hcodim hr hφ x hν_mem hν_norm,
    ← Finset.sum_smul, LinearMap.trace_eq_sum_inner _ b, real_inner_comm _ (b _)]

omit [T2Space N] in
/-- For a codimension-one isometric immersion with unit normal `ν`,
`n² ‖H‖² = (tr A_ν)²`. -/
theorem sq_norm_meanCurvatureVector_eq_trace_shapeOperator
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} {r : ℕ∞ω} (hr : 2 ≤ r) (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    (Module.finrank ℝ E_M : ℝ) ^ 2 * ‖meanCurvatureVector I_M I_N φ x‖ ^ 2 =
      (LinearMap.trace ℝ (TangentSpace I_M x) (immersionShapeOperator I_M I_N φ x ν)) ^ 2 := by
  have h := congrArg (fun w ↦ ‖w‖ ^ 2)
    (meanCurvatureVector_eq_trace_shapeOperator_smul hcodim hr hφ x hν_mem hν_norm)
  rw [norm_smul, norm_smul, Real.norm_natCast, Real.norm_eq_abs, hν_norm, mul_one, mul_pow,
    sq_abs] at h
  exact h

omit [I_N.Boundaryless] [T2Space N] in
/-- For a codimension-one isometric immersion with unit normal `ν`,
`‖h‖² = tr(A_ν²)`. -/
theorem secondFundamentalFormNormSq_eq_trace_shapeOperator_sq
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} {r : ℕ∞ω} (hr : 2 ≤ r) (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    secondFundamentalFormNormSq I_M I_N φ x =
      LinearMap.trace ℝ (TangentSpace I_M x)
        (immersionShapeOperator I_M I_N φ x ν ∘ₗ immersionShapeOperator I_M I_N φ x ν) := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  have hφ2x : ContMDiffAt I_M I_N 2 φ x := (hφ.of_le hr).contMDiff.contMDiffAt
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  rw [secondFundamentalFormNormSq_eq_sum_orthonormalBasis I_M I_N hφ2x b,
    LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum :
      ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ x (b i) (b j)‖ ^ 2 =
        ‖immersionShapeOperator I_M I_N φ x ν (b i)‖ ^ 2 := by
    have hterm (j) :
        ‖manifoldSecondFundamentalForm I_M I_N φ x (b i) (b j)‖ ^ 2 =
          (inner ℝ (immersionShapeOperator I_M I_N φ x ν (b i)) (b j)) ^ 2 := by
      rw [manifoldSecondFundamentalForm_eq_inner_shapeOperator_smul hcodim hr hφ x hν_mem hν_norm,
        norm_smul, Real.norm_eq_abs, hν_norm, mul_one, sq_abs]
    have hs := b.sum_inner_mul_inner (immersionShapeOperator I_M I_N φ x ν (b i))
      (immersionShapeOperator I_M I_N φ x ν (b i))
    rw [real_inner_self_eq_norm_sq] at hs
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hs
    rw [hterm j, sq, real_inner_comm (b j)]
  rw [hsum, LinearMap.comp_apply, ← real_inner_self_eq_norm_sq,
    inner_immersionShapeOperator_comm hφ2x ν (b i) (immersionShapeOperator I_M I_N φ x ν (b i))]

omit [T2Space N] in
/-- **Hypersurface extrinsic Ricci formula**: `Q_h X = (tr A_ν) • A_ν X - A_ν (A_ν X)`. -/
theorem extrinsicRicciOp_eq_shapeOperator_hypersurface
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} {r : ℕ∞ω} (hr : 2 ≤ r) (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (X : TangentSpace I_M x) :
    extrinsicRicciOp I_M I_N φ x X =
      LinearMap.trace ℝ (TangentSpace I_M x) (immersionShapeOperator I_M I_N φ x ν) •
          immersionShapeOperator I_M I_N φ x ν X -
        immersionShapeOperator I_M I_N φ x ν (immersionShapeOperator I_M I_N φ x ν X) := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  have hφ2x : ContMDiffAt I_M I_N 2 φ x := (hφ.of_le hr).contMDiff.contMDiffAt
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  let A := immersionShapeOperator I_M I_N φ x ν
  rw [extrinsicRicciOp_eq_shapeOperator hφ2x b X]
  have hH_term :
      (Module.finrank ℝ E_M : ℝ) •
          immersionShapeOperator I_M I_N φ x (meanCurvatureVector I_M I_N φ x) X =
        LinearMap.trace ℝ (TangentSpace I_M x) A • A X := by
    have hsm := congrArg (fun w ↦ immersionShapeOperator I_M I_N φ x w X)
      (meanCurvatureVector_eq_trace_shapeOperator_smul hcodim hr hφ x hν_mem hν_norm)
    rw [immersionShapeOperator_smul, immersionShapeOperator_smul] at hsm
    exact hsm
  have hII_term :
      ∑ i, immersionShapeOperator I_M I_N φ x
          (manifoldSecondFundamentalForm I_M I_N φ x X (b i)) (b i) =
        A (A X) := by
    have hterm (i) :
        immersionShapeOperator I_M I_N φ x
            (manifoldSecondFundamentalForm I_M I_N φ x X (b i)) (b i) =
          A (inner ℝ (b i) (A X) • b i) := by
      rw [manifoldSecondFundamentalForm_eq_inner_shapeOperator_smul hcodim hr hφ x hν_mem hν_norm,
        immersionShapeOperator_smul, LinearMap.smul_apply, A.map_smul, real_inner_comm (b i)]
    simp_rw [hterm]
    rw [← map_sum, b.sum_repr' (A X)]
  rw [hH_term, hII_term]

/-- **Hypersurface Ricci–Gauss identity** in a complex space form `(N, J_N, c)`:
`Ric(X, Y) = (c / 4)((n + 2) ⟪X, Y⟫ - 3 ⟪X, ξ⟫ ⟪Y, ξ⟫) + (tr A_ν) ⟪A_ν X, Y⟫ - ⟪A_ν² X, Y⟫`. -/
theorem ricciTensor_eq_of_isComplexSpaceForm_unitNormal
    {J_N : SmoothAlmostComplexStructure I_N N} {c : ℝ}
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 3 φ) (hN : IsComplexSpaceForm J_N c) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (X Y : TangentSpace I_M x) :
    (leviCivitaConnection I_M M).ricciTensor x X Y =
      (c / 4) * (((Module.finrank ℝ E_M : ℝ) + 2) * inner ℝ X Y -
          3 * inner ℝ X (reebVector I_M J_N φ x ν) * inner ℝ Y (reebVector I_M J_N φ x ν)) +
        LinearMap.trace ℝ (TangentSpace I_M x) (immersionShapeOperator I_M I_N φ x ν) *
          inner ℝ (immersionShapeOperator I_M I_N φ x ν X) Y -
        inner ℝ (immersionShapeOperator I_M I_N φ x ν (immersionShapeOperator I_M I_N φ x ν X))
          Y := by
  have h2 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  rw [ricciTensor_eq_of_isComplexSpaceForm hφ hN x X Y,
    tangentialKahlerOp_sq_unitNormal hN.1.1 hcodim hφ x hν_mem hν_norm X,
    extrinsicRicciOp_eq_shapeOperator_hypersurface hcodim h2 hφ x hν_mem hν_norm X,
    inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_comm (reebVector _ _ _ _ _),
    inner_sub_left, real_inner_smul_left]
  rw [real_inner_comm (reebVector I_M J_N φ x ν) Y]
  ring

/-- **Hypersurface scalar–Gauss identity** in a complex space form `(N, J_N, c)`:
`Scal = ((n - 1)(n + 3)) c / 4 + (tr A_ν)² - tr(A_ν²)`. -/
theorem scalarCurvature_eq_of_isComplexSpaceForm_unitNormal
    {J_N : SmoothAlmostComplexStructure I_N N} {c : ℝ}
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 3 φ) (hN : IsComplexSpaceForm J_N c) (x : M)
    {ν : TangentSpace I_N (φ x)} (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    (leviCivitaConnection I_M M).scalarCurvature x =
      ((Module.finrank ℝ E_M : ℝ) - 1) * ((Module.finrank ℝ E_M : ℝ) + 3) * c / 4 +
        (LinearMap.trace ℝ (TangentSpace I_M x) (immersionShapeOperator I_M I_N φ x ν)) ^ 2 -
        LinearMap.trace ℝ (TangentSpace I_M x)
          (immersionShapeOperator I_M I_N φ x ν ∘ₗ immersionShapeOperator I_M I_N φ x ν) := by
  have h2 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  rw [scalarCurvature_eq_of_isComplexSpaceForm hφ hN x,
    tangentialKahlerSqNorm_unitNormal hN.1.1 hcodim hφ x hν_mem hν_norm,
    sq_norm_meanCurvatureVector_eq_trace_shapeOperator hcodim h2 hφ x hν_mem hν_norm,
    secondFundamentalFormNormSq_eq_trace_shapeOperator_sq hcodim h2 hφ x hν_mem hν_norm]
  ring

end HypersurfaceExtrinsic

/-! ### 3. Smooth local unit normal, covariant derivative of `ξ`, and Codazzi -/

section LocalUnitNormalAndCodazzi

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [I_N.Boundaryless] [T2Space N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

omit [FiniteDimensional ℝ E_M] [I_M.Boundaryless] [T2Space M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [FiniteDimensional ℝ E_N] [I_N.Boundaryless] [T2Space N] in
private lemma contMDiffOn_pullback_inner {φ : C^∞⟮I_M, M; I_N, N⟯} {U : Set M}
    {s₁ s₂ : Π y : M, TangentSpace I_N (φ y)}
    (hs₁ : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (s₁ y))
      U)
    (hs₂ : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (s₂ y))
      U) :
    ContMDiffOn I_M 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (s₁ y) (s₂ y)) U :=
  ContMDiffOn.inner_bundle (IB := I_N) (n := ∞) (F := E_N) (E := fun y : N ↦ TangentSpace I_N y)
    ((Bundle.Pullback.contMDiff_lift φ φ.contMDiff).comp_contMDiffOn hs₁)
    ((Bundle.Pullback.contMDiff_lift φ φ.contMDiff).comp_contMDiffOn hs₂)

omit [I_M.Boundaryless] [FiniteDimensional ℝ E_N] [I_N.Boundaryless] [T2Space N] in
/-- Around any point `x₀ : M`, every unit normal vector `ν₀ ∈ (range dφ_{x₀})ᗮ` extends to a
`C^∞` local unit normal field `ν` on an open neighborhood `W` of `x₀`. -/
theorem exists_contMDiff_unitNormal_around
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ) (x₀ : M)
    {ν₀ : TangentSpace I_N (φ x₀)}
    (hν₀_mem : ν₀ ∈ (LinearMap.range (mfderiv I_M I_N φ x₀).toLinearMap)ᗮ)
    (hν₀_norm : ‖ν₀‖ = 1) :
    ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧
      ∃ ν : Π y : M, TangentSpace I_N (φ y),
        ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
          (fun y ↦ TotalSpace.mk' E_N
            (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W ∧
        ν x₀ = ν₀ ∧
        ∀ y ∈ W, ‖ν y‖ = 1 ∧ ν y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M φ
  obtain ⟨U₀, hU₀, hx₀U₀, u, hu_frame, hu_orth⟩ :=
    exists_isLocalFrameOn_orthonormal (I := I_M) (n := ∞) (F := E_M)
      (V := fun y : M ↦ TangentSpace I_M y) x₀
  obtain ⟨w₀, hw₀_sm, hw₀_eq⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_N
    (V := ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _))) ∞
    (x := x₀) (ν₀ : ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x₀)
  let w₀' : Π y : M, TangentSpace I_N (φ y) := fun y ↦ w₀ y
  have hw₀'_eq : w₀' x₀ = ν₀ := hw₀_eq
  let dφu : Fin (Module.finrank ℝ E_M) → Π y : M, TangentSpace I_N (φ y) :=
    fun i y ↦ mfderiv I_M I_N φ y (u i y)
  have hdφu (i) : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (dφu i y)) U₀ := by
    intro y hy
    have hyU₀ := hU₀.mem_nhds hy
    have hui : ContMDiffAt I_M I_M.tangent ∞ (fun z ↦ TotalSpace.mk' E_M z (u i z)) y :=
      (hu_frame.contMDiffOn i y hy).contMDiffAt hyU₀
    have htan : ContMDiffAt I_M I_N.tangent ∞
        (fun z ↦ TotalSpace.mk' E_N (φ z) (dφu i z)) y :=
      (φ.contMDiff.contMDiff_tangentMap le_rfl).contMDiffAt.comp y hui
    exact ((Bundle.Pullback.contMDiffAt_iff (E := TangentSpace I_N) (f := φ)
      (φ.contMDiff.contMDiffAt (x := y))).mpr ⟨contMDiffAt_id, htan⟩).contMDiffWithinAt
  let p : Π y : M, TangentSpace I_N (φ y) :=
    fun y ↦ w₀' y - ∑ i, inner ℝ (dφu i y) (w₀' y) • dφu i y
  have hp_sm : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (p y)) U₀ := by
    refine hw₀_sm.contMDiffOn.sub_section ?_
    refine ContMDiffOn.sum_section fun i _ ↦ ?_
    exact (contMDiffOn_pullback_inner (hdφu i) hw₀_sm.contMDiffOn).smul_section (hdφu i)
  have hinner_sm : ContMDiffOn I_M 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (p y) (p y)) U₀ :=
    contMDiffOn_pullback_inner hp_sm hp_sm
  have hp_x₀ : p x₀ = ν₀ := by
    have hcoeff (i) : inner ℝ (dφu i x₀) (w₀' x₀) = 0 := by
      dsimp only [dφu]
      rw [hw₀'_eq]
      exact Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range_self (mfderiv I_M I_N φ x₀).toLinearMap (u i x₀)) hν₀_mem
    dsimp only [p]
    simp_rw [hcoeff, zero_smul, Finset.sum_const_zero, sub_zero, hw₀'_eq]
  have hpos_x₀ : 0 < inner ℝ (p x₀) (p x₀) := by
    rw [hp_x₀, real_inner_self_eq_norm_sq, hν₀_norm, one_pow]
    norm_num
  have hcont_in : ContinuousAt (fun y ↦ inner ℝ (p y) (p y)) x₀ :=
    hinner_sm.continuousOn.continuousAt (hU₀.mem_nhds hx₀U₀)
  have hW_mem : (U₀ ∩ {y | 0 < inner ℝ (p y) (p y)}) ∈ 𝓝 x₀ :=
    Filter.inter_mem (hU₀.mem_nhds hx₀U₀) (hcont_in.preimage_mem_nhds (Ioi_mem_nhds hpos_x₀))
  obtain ⟨W, hW_sub, hW_open, hx₀W⟩ := mem_nhds_iff.mp hW_mem
  have hW_U₀ : W ⊆ U₀ := hW_sub.trans Set.inter_subset_left
  have hpos_W : ∀ y ∈ W, 0 < inner ℝ (p y) (p y) := fun y hy ↦ (hW_sub hy).2
  let ν : Π y : M, TangentSpace I_N (φ y) := fun y ↦ (Real.sqrt (inner ℝ (p y) (p y)))⁻¹ • p y
  have hnorm_sm : ContMDiffOn I_M 𝓘(ℝ) ∞ (fun y ↦ Real.sqrt (inner ℝ (p y) (p y))) W := by
    intro y hy
    have hi := ((hinner_sm.mono hW_U₀) y hy).contMDiffAt (hW_open.mem_nhds hy)
    exact ((Real.contDiffAt_sqrt (hpos_W y hy).ne').comp_contMDiffAt (I := I_M)
      (f := fun z ↦ inner ℝ (p z) (p z)) hi).contMDiffWithinAt
  have hinv_sm : ContMDiffOn I_M 𝓘(ℝ) ∞ (fun y ↦ (Real.sqrt (inner ℝ (p y) (p y)))⁻¹) W :=
    hnorm_sm.inv₀ fun y hy ↦ (Real.sqrt_pos.mpr (hpos_W y hy)).ne'
  have hν_sm : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W :=
    hinv_sm.smul_section (hp_sm.mono hW_U₀)
  refine ⟨W, hW_open, hx₀W, ν, hν_sm, ?_, fun y hy ↦ ⟨?_, ?_⟩⟩
  · dsimp only [ν]
    rw [hp_x₀, real_inner_self_eq_norm_sq, hν₀_norm]
    norm_num
  · have hsqrt_pos : 0 < Real.sqrt (inner ℝ (p y) (p y)) := Real.sqrt_pos.mpr (hpos_W y hy)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsqrt_pos,
      ← Real.sqrt_sq (norm_nonneg (p y)), ← real_inner_self_eq_norm_sq,
      inv_mul_cancel₀ hsqrt_pos.ne']
  · refine Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    let _ : FiniteDimensional ℝ (TangentSpace I_M y) :=
      VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) y
    have hyU₀ : y ∈ U₀ := hW_U₀ hy
    let by_orth := OrthonormalBasis.mk (hu_orth y hyU₀) (hu_frame.generating hyU₀)
    have hby (j) : by_orth j = u j y := by
      simp [by_orth]
    have hz : z = ∑ j, inner ℝ (by_orth j) z • u j y := by
      simpa only [hby] using (by_orth.sum_repr' z).symm
    rw [hz, map_sum, sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_left]
    suffices h0 : inner ℝ (dφu j y) (p y) = 0 from mul_eq_zero_of_right _ h0
    simp only [p, inner_sub_right, inner_sum, real_inner_smul_right]
    have horth_j (i) : inner ℝ (dφu j y) (dφu i y) = if i = j then (1 : ℝ) else 0 := by
      dsimp only [dφu]
      rw [hφ.inner_mfderiv y]
      have ho := orthonormal_iff_ite.mp (hu_orth y hyU₀) j i
      simpa [eq_comm] using ho
    simp_rw [horth_j]
    simp

omit [I_M.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [FiniteDimensional ℝ E_N] [I_N.Boundaryless] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)] in
private lemma exists_bump_pullback_extension (φ : C^∞⟮I_M, M; I_N, N⟯)
    {W : Set M} (hW : IsOpen W) {x₀ : M} (hx₀ : x₀ ∈ W)
    {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W) :
    ∃ ν_glob : Π y : M, TangentSpace I_N (φ y),
      ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
        (fun y ↦ TotalSpace.mk' E_N
          (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν_glob y)) ∧
      ∀ᶠ y in 𝓝 x₀, y ∈ W ∧ ν_glob y = ν y := by
  classical
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_N ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M φ
  obtain ⟨ρ, hρ_supp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I_M) (hW.mem_nhds hx₀)).mem_iff.mp
      (hW.mem_nhds hx₀)
  let ν_glob : Π y : M, TangentSpace I_N (φ y) := fun y ↦ if y ∈ W then ρ y • ν y else 0
  refine ⟨ν_glob, ?_, ?_⟩
  · have hsm : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
        (fun y ↦ TotalSpace.mk' E_N
          (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ρ y • ν y)) :=
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hW hρ_supp hν
    refine hsm.congr fun y ↦ ?_
    apply congrArg (TotalSpace.mk' E_N
      (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y)
    by_cases hy : y ∈ W
    · simp only [ν_glob, hy, ↓reduceIte]; rfl
    · have h0 : ρ y = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hy (hρ_supp h))).self_of_nhds
      simp only [ν_glob, hy, ↓reduceIte, h0, zero_smul]; rfl
  · filter_upwards [ρ.eventuallyEq_one, hW.mem_nhds hx₀] with y h1 hy
    have h1' : ρ y = 1 := h1
    exact ⟨hy, by simp only [ν_glob, hy, ↓reduceIte, h1', one_smul]⟩

omit [I_M.Boundaryless] [I_N.Boundaryless] [T2Space N] in
/-- Smoothness of the Reeb vector field `ξ(y) = reebVector I_M J_N φ y (ν y)` on an open set `W`
along a `C^∞` normal field `ν`. -/
theorem contMDiffOn_reebVector
    {J_N : SmoothAlmostComplexStructure I_N N} (φ : C^∞⟮I_M, M; I_N, N⟯)
    {W : Set M} (hW : IsOpen W) {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W)
    (hν_mem : ∀ y ∈ W, ν y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ) :
    CMDiff[W] ∞ (T% (fun y ↦ reebVector I_M J_N φ y (ν y))) := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : IsManifold I_N 1 N := inferInstance
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M φ
  intro x₀ hx₀
  obtain ⟨ν_glob, hν_glob, hnhds⟩ := exists_bump_pullback_extension φ hW hx₀ hν
  let s : Π y : M, TangentSpace I_N (φ y) := fun y ↦ J_N (φ y) (ν_glob y)
  have hs_lift : ContMDiff I_M (I_N.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N (φ y) (ν_glob y)) :=
    (Bundle.Pullback.contMDiff_lift φ φ.contMDiff).comp hν_glob
  have hJs : ContMDiff I_M (I_N.prod 𝓘(ℝ, E_N)) ∞ (fun y ↦ TotalSpace.mk' E_N (φ y) (s y)) :=
    (J_N.toEndomorphism.contMDiff.comp φ.contMDiff).clm_bundle_apply hs_lift
  have hadj : CMDiff ∞ (T% (fun y ↦ (mfderiv I_M I_N φ y).adjoint (s y))) :=
    ContMDiff.mfderiv_adjoint_apply
      (by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using φ.contMDiff) hJs
  have hneg : CMDiff ∞ (T% (fun y ↦ -(mfderiv I_M I_N φ y).adjoint (s y))) := hadj.neg_section
  have hev : (fun y ↦ TotalSpace.mk' E_M y (-(mfderiv I_M I_N φ y).adjoint (s y))) =ᶠ[𝓝 x₀]
      fun y ↦ TotalSpace.mk' E_M y (reebVector I_M J_N φ y (ν y)) := by
    filter_upwards [hnhds] with y ⟨hy, hνeq⟩
    apply congrArg (TotalSpace.mk' E_M y)
    have _ : FiniteDimensional ℝ (TangentSpace I_N (φ y)) :=
      VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ y)
    rw [reebVector_def, normalTangentialKahlerOp_apply]
    dsimp only
    rw [Submodule.starProjection_eq_self_iff.mpr (hν_mem y hy)]
    simp [s, hνeq]
  exact ((hneg x₀).congr_of_eventuallyEq hev.symm).contMDiffWithinAt

omit [I_N.Boundaryless] [T2Space N] in
/-- Smoothness of the shape operator endomorphism field `y ↦ A_{ν(y)} ∈ End(T_y M)` on an open
set `W` along a `C^∞` normal field `ν`. -/
theorem contMDiffOn_immersionShapeOperator
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {W : Set M} (hW : IsOpen W) {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W) :
    ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y
        ((immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap)) W := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  intro x₀ hx₀
  obtain ⟨ν_glob, hν_glob, hnhds⟩ := exists_bump_pullback_extension φ hW hx₀ hν
  let A_glob : Π y : M, TangentSpace I_M y →L[ℝ] TangentSpace I_M y :=
    fun y ↦ (immersionShapeOperator I_M I_N φ y (ν_glob y)).toContinuousLinearMap
  have hA_glob : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (A_glob y)) := by
    rw [TauCeti.Manifold.contMDiff_hom_iff]
    intro X hX
    exact contMDiffOn_univ.mp
      (contMDiffOn_immersionShapeOperator_apply hφ isOpen_univ hν_glob.contMDiffOn hX.contMDiffOn)
  have hev :
      (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
          (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (A_glob y)) =ᶠ[𝓝 x₀]
        fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
          (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y
          ((immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap) := by
    filter_upwards [hnhds] with y ⟨_, hνeq⟩
    simp [A_glob, hνeq]
  exact ((hA_glob x₀).congr_of_eventuallyEq hev.symm).contMDiffWithinAt

omit [I_N.Boundaryless] [T2Space N] in
/-- The normal covariant derivative of a local unit normal field vanishes: `∇^⊥_u ν = 0`. -/
theorem normalCovDeriv_unitNormal_eq_zero
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {W : Set M} (hW : IsOpen W) {x : M} (hx : x ∈ W)
    {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W)
    (hν_mem : ∀ y ∈ W, ν y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (hν_norm : ∀ y ∈ W, ‖ν y‖ = 1) (u : TangentSpace I_M x) :
    normalCovDeriv I_M I_N φ ν x u = 0 := by
  have : ContMDiffVectorBundle ∞ E_N ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M φ
  have : IsContMDiffRiemannianBundle I_M 1 E_N
      ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) := by
    have : IsContMDiffRiemannianBundle I_M ∞ E_N
        ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) := inferInstance
    exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hν_md : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) x :=
    ((hν x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hmet := (isMetricCompatible_leviCivitaConnection I_N).pullback φ
    (φ.contMDiff.mdifferentiable (by simp))
  have hdv :
      mvfderiv I_M (fun y ↦ inner ℝ (ν y) (ν y)) x u =
        inner ℝ (pullbackCovDeriv I_M I_N φ ν x u) (ν x) +
          inner ℝ (ν x) (pullbackCovDeriv I_M I_N φ ν x u) := by
    have hm := hmet.mvfderiv_inner_eq (fun _ ↦ u) hν_md hν_md
    rw [pullbackCovDeriv_def]
    exact hm
  have hconst : (fun y ↦ inner ℝ (ν y) (ν y)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    rw [real_inner_self_eq_norm_sq, hν_norm y hy, one_pow]
  rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply] at hdv
  have hcomm := real_inner_comm (ν x) (pullbackCovDeriv I_M I_N φ ν x u)
  have hinner_pb : inner ℝ (pullbackCovDeriv I_M I_N φ ν x u) (ν x) = 0 := by linarith
  have hwein := pullback_leviCivitaConnection_normal_eq_weingarten hφ hν_md
    (Filter.eventually_of_mem (hW.mem_nhds hx) hν_mem) u
  have htan : inner ℝ (mfderiv I_M I_N φ x (immersionShapeOperator I_M I_N φ x (ν x) u)) (ν x) =
      0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) (hν_mem x hx)
  rw [hwein, inner_add_left, inner_neg_left, htan, neg_zero, zero_add] at hinner_pb
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  have hdim : Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1 :=
    (finrank_orthogonal_range_mfderiv_eq_one_iff hφ x).mpr hcodim
  rw [eq_inner_smul_of_finrank_orthogonal_eq_one hdim (hν_mem x hx) (hν_norm x hx)
      (normalCovDeriv_mem_orthogonal φ ν x u), hinner_pb, zero_smul]

omit [I_N.Boundaryless] [T2Space N] in
/-- Weingarten formula for a local unit normal field: `∇̃_u ν = -dφ_x (A_ν u)`. -/
theorem pullbackCovDeriv_unitNormal_eq_neg_mfderiv_shapeOperator
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {W : Set M} (hW : IsOpen W) {x : M} (hx : x ∈ W)
    {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W)
    (hν_mem : ∀ y ∈ W, ν y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (hν_norm : ∀ y ∈ W, ‖ν y‖ = 1) (u : TangentSpace I_M x) :
    pullbackCovDeriv I_M I_N φ ν x u =
      -mfderiv I_M I_N φ x (immersionShapeOperator I_M I_N φ x (ν x) u) := by
  have hν_md : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) x :=
    ((hν x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [pullback_leviCivitaConnection_normal_eq_weingarten hφ hν_md
      (Filter.eventually_of_mem (hW.mem_nhds hx) hν_mem) u,
    normalCovDeriv_unitNormal_eq_zero hcodim hφ hW hx hν hν_mem hν_norm u, add_zero]

omit [FiniteDimensional ℝ E_M] [I_M.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [I_N.Boundaryless] [T2Space N] in
private lemma pullback_leviCivitaConnection_apply_J_local
    {J_N : SmoothAlmostComplexStructure I_N N} (hJN : J_N.IsKahlerStructure)
    (fc : C^∞⟮I_M, M; I_N, N⟯)
    {S : Π y : M, ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y}
    {x : M} (hS : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (S y)) x)
    (u : TangentSpace I_M x) :
    (((leviCivitaConnection I_N N).pullback I_M fc)
        (fun y ↦ (J_N (fc y) (S y) : ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y)) x u :
          TangentSpace I_N (fc x)) =
      J_N (fc x) (((leviCivitaConnection I_N N).pullback I_M fc) S x u) := by
  have : IsManifold I_M 1 M := inferInstance
  have : IsManifold I_N 1 N := inferInstance
  have : IsManifold I_N (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_N (∞ + 1) N := by simpa using ‹IsManifold I_N ∞ N›
  have : ContMDiffVectorBundle 1 E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M fc
  have hφ_sm := fc.contMDiff
  let e_N := trivializationAt E_N (TangentSpace I_N : N → Type _) (fc x)
  let b_N := Module.finBasis ℝ E_N
  have hxN : fc x ∈ e_N.baseSet := FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) _
  let Jpb : Π y : M, ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y →L[ℝ]
      ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun y ↦ J_N.toEndomorphism (fc y)
  have hJN_pb : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N →L[ℝ] E_N)) ∞
      (fun y ↦ TotalSpace.mk' (E_N →L[ℝ] E_N)
        (E := fun y : M ↦ ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y →L[ℝ]
          ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y) y (Jpb y)) := by
    rw [Bundle.Pullback.contMDiff_hom_section_iff fc hφ_sm]
    exact J_N.toEndomorphism.contMDiff.comp hφ_sm
  have hJN_md := (hJN_pb x).mdifferentiableAt (by simp)
  let cov := (leviCivitaConnection I_N N).pullback I_M fc
  let cov_N := leviCivitaConnection I_N N
  have hhom_eq : cov.hom cov Jpb x u = 0 := by
    have hfr (j : Fin (Module.finrank ℝ E_N)) : MDiffAt (T% (e_N.localFrame b_N j)) (fc x) :=
      ((e_N.contMDiffOn_localFrame_baseSet 1 b_N j).mdifferentiableOn one_ne_zero).mdifferentiableAt
        (e_N.open_baseSet.mem_nhds hxN)
    let fr_pb (j : Fin (Module.finrank ℝ E_N)) :
        Π y : M, ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
      fun y ↦ e_N.localFrame b_N j (fc y)
    have hfr_pb (j : Fin (Module.finrank ℝ E_N)) :
        MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
          (fun y ↦ TotalSpace.mk' E_N (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
            (fr_pb j y)) x := by
      rw [mdifferentiableAt_section (IB := I_M) (F := E_N) (s := fr_pb j)]
      exact ((mdifferentiableAt_section (IB := I_N) (F := E_N)
        (s := e_N.localFrame b_N j)).mp (hfr j)).comp x (hφ_sm.mdifferentiable (by simp) x)
    have hJfr (j : Fin (Module.finrank ℝ E_N)) :
        MDiffAt (T% (fun z ↦ J_N z (e_N.localFrame b_N j z))) (fc x) :=
      J_N.mdifferentiableAt_apply (hfr j)
    ext w
    have hw : w = ∑ j, b_N.repr (e_N.continuousLinearMapAt ℝ (fc x)
        (w : TangentSpace I_N (fc x))) j • fr_pb j x :=
      b_N.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e_N) hxN
        (w : TangentSpace I_N (fc x))
    conv_lhs => rw [hw, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul]
    have hj_hom := hom_apply cov cov hJN_md (hfr_pb j) u
    have h1 : (cov (fun y ↦ Jpb y (fr_pb j y)) x u : TangentSpace I_N (fc x)) =
        cov_N (fun z ↦ J_N z (e_N.localFrame b_N j z)) (fc x) (mfderiv I_M I_N fc x u) :=
      pullback_comp_apply cov_N fc (hφ_sm.mdifferentiable (by simp) x) (hJfr j) u
    have h2 : (cov (fr_pb j) x u : TangentSpace I_N (fc x)) =
        cov_N (e_N.localFrame b_N j) (fc x) (mfderiv I_M I_N fc x u) :=
      pullback_comp_apply cov_N fc (hφ_sm.mdifferentiable (by simp) x) (hfr j) u
    have hjN := hJN.leviCivita_hom_eq_zero (fc x) (mfderiv I_M I_N fc x u)
      (e_N.localFrame b_N j (fc x))
    rw [cov_N.hom_apply cov_N (J_N.toEndomorphism.contMDiff.mdifferentiableAt (x := fc x) (by simp))
      (hfr j) (mfderiv I_M I_N fc x u)] at hjN
    rw [hj_hom]
    have hsub' : cov (fun y ↦ Jpb y (fr_pb j y)) x u - Jpb x (cov (fr_pb j) x u) = 0 := by
      have hsub : cov_N (fun z ↦ J_N z (e_N.localFrame b_N j z)) (fc x) (mfderiv I_M I_N fc x u) -
          J_N.toEndomorphism (fc x) (cov_N (e_N.localFrame b_N j) (fc x) (mfderiv I_M I_N fc x u)) =
          0 := hjN
      have h1' : cov (fun y ↦ Jpb y (fr_pb j y)) x u =
          (cov_N (fun z ↦ J_N z (e_N.localFrame b_N j z)) (fc x) (mfderiv I_M I_N fc x u) :
            ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x) := h1
      have h2' : cov (fr_pb j) x u =
          (cov_N (e_N.localFrame b_N j) (fc x) (mfderiv I_M I_N fc x u) :
            ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x) := h2
      rw [h1', h2']
      exact hsub
    rw [hsub', smul_zero]
  have hhomW := hom_apply cov cov hJN_md hS u
  rw [hhom_eq, zero_apply] at hhomW
  exact (sub_eq_zero.mp hhomW.symm)

omit [I_N.Boundaryless] [T2Space N] in
/-- Covariant derivative of the Reeb vector field: `∇_u ξ = P(A_ν u)`. -/
theorem leviCivitaConnection_reebVector_eq_tangentialKahlerOp_shapeOperator
    {J_N : SmoothAlmostComplexStructure I_N N} (hJN : J_N.IsKahlerStructure)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {W : Set M} (hW : IsOpen W) {x : M} (hx : x ∈ W)
    {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W)
    (hν_mem : ∀ y ∈ W, ν y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (hν_norm : ∀ y ∈ W, ‖ν y‖ = 1) (u : TangentSpace I_M x) :
    leviCivitaConnection I_M M (fun y ↦ reebVector I_M J_N φ y (ν y)) x u =
      tangentialKahlerOp I_M J_N φ x (immersionShapeOperator I_M I_N φ x (ν x) u) := by
  have : ContMDiffVectorBundle ∞ E_N ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M φ
  let ξ : Π y : M, TangentSpace I_M y := fun y ↦ reebVector I_M J_N φ y (ν y)
  have hξ_sm : CMDiff[W] ∞ (T% ξ) := contMDiffOn_reebVector (J_N := J_N) φ hW hν hν_mem
  have hξ_md : MDiffAt (T% ξ) x :=
    ((hξ_sm x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hν_md : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) x :=
    ((hν x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hgauss := pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
    (φ := φ) (hφ.of_le (by simp)) hξ_md u
  let dφξ : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun y ↦ mfderiv I_M I_N φ y (ξ y)
  let ν' : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y := ν
  let Jν : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun y ↦ J_N (φ y) (ν' y)
  have hev_dφξ : dφξ =ᶠ[𝓝 x] fun y ↦ -Jν y := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact mfderiv_reebVector hJN.1 hcodim hφ y (hν_mem y hy) (hν_norm y hy)
  let covPb := (leviCivitaConnection I_N N).pullback I_M φ
  have hmd1 : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (dφξ y)) x := by
    have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
    have htan : MDifferentiableAt I_M I_N.tangent
        (fun y ↦ TotalSpace.mk' E_N (φ y) (mfderiv I_M I_N φ y (ξ y))) x :=
      ((φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).mdifferentiableAt (by simp)).comp x
        hξ_md
    rw [mdifferentiableAt_section (IB := I_M) (F := E_N) (s := dφξ)]
    exact (mdifferentiableAt_totalSpace _ _ |>.mp htan).2
  have hJν_sm : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (Jν y)) W := by
    have hJpb : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N →L[ℝ] E_N)) ∞
        (fun y ↦ TotalSpace.mk' (E_N →L[ℝ] E_N)
          (E := fun z : M ↦ ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) z →L[ℝ]
            ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) z) y
          (J_N.toEndomorphism (φ y))) := by
      rw [Bundle.Pullback.contMDiff_hom_section_iff φ φ.contMDiff]
      exact J_N.toEndomorphism.contMDiff.comp φ.contMDiff
    exact hJpb.contMDiffOn.clm_bundle_apply
      (E₁ := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _))
      (E₂ := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) hν
  have hJν_md : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (Jν y)) x :=
    ((hJν_sm x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hneg_Jν_md : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        ((-Jν) y)) x :=
    ((hJν_sm.neg_section x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcongr := covPb.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hmd1 hneg_Jν_md
    Filter.univ_mem hev_dφξ
  have hneg_Jν : covPb (-Jν) x = -covPb Jν x := covPb.isCovariantDerivativeOnUniv.neg hJν_md
  have hpbJ := pullback_leviCivitaConnection_apply_J_local hJN φ hν_md u
  have hwein := pullbackCovDeriv_unitNormal_eq_neg_mfderiv_shapeOperator hcodim hφ hW hx hν hν_mem
    hν_norm u
  have hpb_eq : (pullbackCovDeriv I_M I_N φ (fun y ↦ mfderiv I_M I_N φ y (ξ y)) x u :
        TangentSpace I_N (φ x)) =
      J_N (φ x) (mfderiv I_M I_N φ x (immersionShapeOperator I_M I_N φ x (ν x) u)) := by
    rw [pullbackCovDeriv_def]
    change (covPb dφξ x u : TangentSpace I_N (φ x)) = _
    rw [hcongr, hneg_Jν, neg_apply]
    change -(covPb Jν x u : TangentSpace I_N (φ x)) = _
    rw [hpbJ]
    rw [pullbackCovDeriv_def] at hwein
    change -(J_N.toEndomorphism (φ x) (covPb ν x u)) = _
    rw [hwein, map_neg, neg_neg]
  rw [hgauss] at hpb_eq
  refine ext_inner_right ℝ fun w ↦ ?_
  have h1 := congrArg (fun z ↦ inner ℝ z (mfderiv I_M I_N φ x w)) hpb_eq
  rw [inner_add_left, inner_manifoldSecondFundamentalForm_mfderiv_eq_zero, add_zero,
    hφ.inner_mfderiv x, ← inner_tangentialKahlerOp_left J_N φ x] at h1
  exact h1

omit [I_N.Boundaryless] [T2Space N] in
private lemma inner_covDerivSecondFundamentalForm_unitNormal
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {W : Set M} (hW : IsOpen W) {x : M} (hx : x ∈ W)
    {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W)
    (hν_mem : ∀ y ∈ W, ν y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (hν_norm : ∀ y ∈ W, ‖ν y‖ = 1)
    {X Y Z : Π y : M, TangentSpace I_M y}
    (hY : CMDiff[W] ∞ (T% Y)) (hZ : CMDiff[W] ∞ (T% Z)) :
    inner ℝ (covDerivSecondFundamentalForm I_M I_N φ X Y Z x) (ν x) =
      inner ℝ (((leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M)
        (fun y ↦ (immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap) x (X x))
          (Y x)) (Z x) := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M φ
  have : IsContMDiffRiemannianBundle I_M 1 E_N
      ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) := by
    have : IsContMDiffRiemannianBundle I_M ∞ E_N
        ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) := inferInstance
    exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hφ2x : ContMDiffAt I_M I_N 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
  have hII_sm := contMDiffOn_manifoldSecondFundamentalForm_apply hφ hW hY hZ
  have hII_md : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (Z y))) x :=
    ((hII_sm x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hν_md : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y))
      x :=
    ((hν x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hmetN := (isMetricCompatible_leviCivitaConnection I_N).pullback φ
    (φ.contMDiff.mdifferentiable (by simp))
  have hmN :
      mvfderiv I_M (fun y ↦ inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (Z y)) (ν y))
          x (X x) =
        inner ℝ (pullbackCovDeriv I_M I_N φ
            (fun y ↦ manifoldSecondFundamentalForm I_M I_N φ y (Y y) (Z y)) x (X x)) (ν x) +
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (Z x))
            (pullbackCovDeriv I_M I_N φ ν x (X x)) := by
    have hm := hmetN.mvfderiv_inner_eq X hII_md hν_md
    rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
    exact hm
  have hmN' :
      mvfderiv I_M (fun y ↦ inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (Z y)) (ν y))
          x (X x) =
        inner ℝ (normalCovDeriv I_M I_N φ
            (fun y ↦ manifoldSecondFundamentalForm I_M I_N φ y (Y y) (Z y)) x (X x)) (ν x) := by
    have hpbII := pullback_leviCivitaConnection_normal_eq_weingarten hφ hII_md
      (Filter.Eventually.of_forall fun y ↦ manifoldSecondFundamentalForm_mem_orthogonal φ y _ _)
      (X x)
    have hpbν := pullback_leviCivitaConnection_normal_eq_weingarten hφ hν_md
      (Filter.eventually_of_mem (hW.mem_nhds hx) hν_mem) (X x)
    have htan1 :
        inner ℝ (mfderiv I_M I_N φ x (immersionShapeOperator I_M I_N φ x
            (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (Z x)) (X x))) (ν x) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) (hν_mem x hx)
    have htan2 :
        inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (Z x))
            (mfderiv I_M I_N φ x (immersionShapeOperator I_M I_N φ x (ν x) (X x))) = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _)
        (manifoldSecondFundamentalForm_mem_orthogonal φ x _ _)
    have hndν := normalCovDeriv_unitNormal_eq_zero hcodim hφ hW hx hν hν_mem hν_norm (X x)
    rw [hpbII, hpbν, hndν, add_zero, inner_add_left, inner_neg_left, htan1, neg_zero, zero_add,
      inner_neg_right, htan2, neg_zero, add_zero] at hmN
    exact hmN
  let A_op : Π y : M, TangentSpace I_M y →L[ℝ] TangentSpace I_M y :=
    fun y ↦ (immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap
  have hA_sm := contMDiffOn_immersionShapeOperator hφ hW hν
  have hAY_sm := hA_sm.clm_bundle_apply hY
  have hA_md := ((hA_sm x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hY_md := ((hY x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hZ_md := ((hZ x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hAY_md := ((hAY_sm x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hmM := (isMetricCompatible_leviCivitaConnection I_M).mvfderiv_inner_eq X hAY_md hZ_md
  have hfun_eq :
      (fun y ↦ inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (Z y)) (ν y)) =
        fun y ↦ inner ℝ (A_op y (Y y)) (Z y) := by
    funext y
    exact (inner_immersionShapeOperator_apply (φ.contMDiff.contMDiffAt.of_le (by simp)) (ν y)
      (Y y) (Z y)).symm
  rw [hfun_eq, hmM] at hmN'
  rw [(leviCivitaConnection I_M M).hom_apply (leviCivitaConnection I_M M) hA_md hY_md (X x),
    inner_sub_left]
  rw [covDerivSecondFundamentalForm_def, inner_sub_left, inner_sub_left,
    ← inner_immersionShapeOperator_apply hφ2x (ν x) (leviCivitaConnection I_M M Y x (X x)) (Z x),
    ← inner_immersionShapeOperator_apply hφ2x (ν x) (Y x) (leviCivitaConnection I_M M Z x (X x))]
  dsimp only [A_op, LinearMap.coe_toContinuousLinearMap'] at hmN' ⊢
  linarith [hmN']

omit [I_N.Boundaryless] in
/-- **Hypersurface Codazzi equation** in a complex space form `(N, J_N, c)`:
`⟪(∇_X A) Y - (∇_Y A) X, Z⟫ = (c / 4)(⟪X, ξ⟫ ⟪P Y, Z⟫ - ⟪Y, ξ⟫ ⟪P X, Z⟫ - 2 ⟪P X, Y⟫ ⟪Z, ξ⟫)`. -/
theorem inner_hom_shapeOperator_sub_eq_kahlerModelCurvature
    {J_N : SmoothAlmostComplexStructure I_N N} {c : ℝ}
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    (hN : IsComplexSpaceForm J_N c)
    {W : Set M} (hW : IsOpen W) {x : M} (hx : x ∈ W)
    {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W)
    (hν_mem : ∀ y ∈ W, ν y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (hν_norm : ∀ y ∈ W, ‖ν y‖ = 1)
    {X Y Z : Π y : M, TangentSpace I_M y}
    (hX : CMDiff[W] ∞ (T% X)) (hY : CMDiff[W] ∞ (T% Y)) (hZ : CMDiff[W] ∞ (T% Z)) :
    inner ℝ (((leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M)
          (fun y ↦ (immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap) x (X x))
            (Y x) -
        ((leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M)
          (fun y ↦ (immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap) x (Y x))
            (X x)) (Z x) =
      (c / 4) * (inner ℝ (X x) (reebVector I_M J_N φ x (ν x)) *
            inner ℝ (tangentialKahlerOp I_M J_N φ x (Y x)) (Z x) -
          inner ℝ (Y x) (reebVector I_M J_N φ x (ν x)) *
            inner ℝ (tangentialKahlerOp I_M J_N φ x (X x)) (Z x) -
          2 * inner ℝ (tangentialKahlerOp I_M J_N φ x (X x)) (Y x) *
            inner ℝ (Z x) (reebVector I_M J_N φ x (ν x))) := by
  have hcod := inner_curvatureTensor_eq_inner_codazzi hφ hW hx hX hY hZ (hν_mem x hx)
  rw [inner_sub_left,
    ← inner_covDerivSecondFundamentalForm_unitNormal hcodim hφ hW hx hν hν_mem hν_norm hY hZ,
    ← inner_covDerivSecondFundamentalForm_unitNormal hcodim hφ hW hx hν hν_mem hν_norm hX hZ,
    ← inner_sub_left, ← hcod, hN.curvatureTensor_eq (φ x)]
  simp only [kahlerModelCurvatureTensor_def,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, real_inner_smul_left,
    inner_sub_left, inner_add_left]
  have htan (u : TangentSpace I_M x) :
      inner ℝ (mfderiv I_M I_N φ x u) (ν x) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) (hν_mem x hx)
  have hJ (u : TangentSpace I_M x) :
      inner ℝ (J_N (φ x) (mfderiv I_M I_N φ x u)) (ν x) =
        inner ℝ u (reebVector I_M J_N φ x (ν x)) := by
    rw [hN.1.1.inner_apply_left, ← inner_neg_right,
      ← mfderiv_reebVector hN.1.1 hcodim hφ x (hν_mem x hx) (hν_norm x hx),
      hφ.inner_mfderiv x]
  rw [htan (X x), htan (Y x), hJ (X x), hJ (Y x), hJ (Z x),
    hφ.inner_mfderiv x (Y x) (Z x), hφ.inner_mfderiv x (X x) (Z x),
    ← inner_tangentialKahlerOp_left J_N φ x (Y x) (Z x),
    ← inner_tangentialKahlerOp_left J_N φ x (X x) (Z x),
    ← inner_tangentialKahlerOp_left J_N φ x (X x) (Y x)]
  ring

end LocalUnitNormalAndCodazzi

end PaperLib.KahlerSubmanifold
