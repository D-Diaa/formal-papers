/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.LegendrianSphere
public import PaperLib.Geometry.Kahler.Submanifold.TangentialOperator
public import PaperLib.Optimization.Nonconvex.RiemannianNewton.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Extrinsic Ricci Operator, Hessian Endomorphism, and Submanifold Ricci–Gauss Equations

Pointwise and bundle-smooth theory for the extrinsic Ricci operator, relative nullity, Hessian
endomorphism, and Ricci/scalar Gauss equations of smooth isometric immersions into Kähler
manifolds and complex space forms:

1. **Relative nullity and extrinsic Ricci operator**:
   `PaperLib.KahlerSubmanifold.relativeNullity` (`𝒩_x(h) = {u ∈ T_x M : ∀ v, II(u, v) = 0}`),
   `PaperLib.KahlerSubmanifold.extrinsicRicciOp` (`Q_h`, characterized by
   `⟪Q_h X, Y⟫ = n ⟪H, II(X, Y)⟫ - ∑ i, ⟪II(X, e_i), II(Y, e_i)⟫`), basis independence,
   self-adjointness, `tr Q_h = n² ‖H‖² - ‖h‖²`, minimal nonpositivity, and shape-operator
   identity `Q_h X = n A_H X - ∑ i, A_{II(X, e_i)} e_i`.
2. **Hessian endomorphism and covariant endomorphism derivative**:
   `PaperLib.Optimization.RiemannianNewton.mhessianOp` (`S_f X = ∇_X grad f`), self-adjointness,
   `tr S_f = Δ f`, smoothness, vanishing for constant functions, Ricci identity
   `R(u, v) grad f = (∇_u S_f) v - (∇_v S_f) u`, and parallel identity for scalar multiples
   of `id`.
3. **Smoothness of extrinsic invariants and parallel second fundamental form**:
   `C^∞` smoothness of `meanCurvatureVector`, `secondFundamentalFormNormSq`, and `extrinsicRicciOp`,
   together with `∇^⊥ II = 0 ⟹ ∇ Q_h = 0`.
4. **Ricci–Gauss and scalar–Gauss identities in complex space forms**:
   `Ric(X, Y) = (c / 4)((n - 1) ⟪X, Y⟫ - 3 ⟪P² X, Y⟫) + ⟪Q_h X, Y⟫` and
   `Scal = c n (n - 1) / 4 + (3c / 4) ‖P‖² + n² ‖H‖² - ‖h‖²` for every smooth isometric immersion
   into a complex space form `(N, J_N, c)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.KahlerSubmanifold.relativeNullity`,
  `PaperLib.KahlerSubmanifold.mem_relativeNullity_iff`,
  `PaperLib.KahlerSubmanifold.mem_relativeNullity_iff_sum_norm_sq`,
  `PaperLib.KahlerSubmanifold.notMem_relativeNullity_iff_pos_sum_norm_sq`.
- `PaperLib.KahlerSubmanifold.extrinsicRicciOp`,
  `PaperLib.KahlerSubmanifold.inner_extrinsicRicciOp_eq_sum`,
  `PaperLib.KahlerSubmanifold.isSelfAdjoint_extrinsicRicciOp`,
  `PaperLib.KahlerSubmanifold.trace_extrinsicRicciOp`,
  `PaperLib.KahlerSubmanifold.inner_extrinsicRicciOp_self_nonpos_of_minimal`,
  `PaperLib.KahlerSubmanifold.extrinsicRicciOp_eq_shapeOperator`.
- `PaperLib.KahlerSubmanifold.isSelfAdjoint_mhessianOp`,
  `PaperLib.KahlerSubmanifold.trace_mhessianOp_eq_laplaceBeltrami`,
  `PaperLib.KahlerSubmanifold.contMDiff_mhessianOp`, `PaperLib.KahlerSubmanifold.mhessianOp_const`,
  `PaperLib.KahlerSubmanifold.hom_leviCivitaConnection_mhessianOp_eq_secondCovariantDerivative`,
  `PaperLib.KahlerSubmanifold.curvatureTensor_mgradient_eq_sub_hom_mhessianOp`.
- `PaperLib.KahlerSubmanifold.contMDiff_meanCurvatureVector`,
  `PaperLib.KahlerSubmanifold.contMDiff_secondFundamentalFormNormSq`,
  `PaperLib.KahlerSubmanifold.contMDiff_extrinsicRicciOp`,
  `PaperLib.KahlerSubmanifold.
    hom_leviCivitaConnection_extrinsicRicciOp_eq_zero_of_covDeriv_sff_eq_zero`.
- `PaperLib.KahlerSubmanifold.ricciTensor_eq_of_isComplexSpaceForm`,
  `PaperLib.KahlerSubmanifold.scalarCurvature_eq_of_isComplexSpaceForm`.
-/

public section

open Bundle FiberBundle Function Manifold Module PaperLib.Optimization.RiemannianNewton Set
open PaperLib.Geometry.Riemannian
open TauCeti.Manifold
open TauCeti hiding meanCurvatureVector meanCurvatureVector_def
open CovariantDerivative hiding manifoldSecondFundamentalForm
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace PaperLib.KahlerSubmanifold

/-! ### 1. Relative nullity and extrinsic Ricci operator -/

section NullityAndExtrinsicRicci

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- The **relative nullity subspace** `𝒩_x(h)` of a `C²` immersion `φ : M → N` at `x : M`:
`{u ∈ T_x M | ∀ v, II_φ(x)(u, v) = 0}` (junk-guarded to `⊥` if `φ` is not `C²` at `x`). -/
def relativeNullity (φ : M → N) (x : M) : Submodule ℝ (TangentSpace I_M x) := by
  classical
  exact if hφ : ContMDiffAt I_M I_N 2 φ x then
    LinearMap.ker (manifoldSecondFundamentalFormBilin I_M I_N hφ)
  else ⊥

private lemma sum_bilin_eq_canonical {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [AddCommGroup W] [Module ℝ W] (B : U →ₗ[ℝ] U →ₗ[ℝ] W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ U) :
    ∑ i, B (b i) (b i) =
      TensorProduct.lift.equiv (.id ℝ) U U W B (InnerProductSpace.canonicalCovariantTensor U) := by
  rw [InnerProductSpace.canonicalCovariantTensor_eq_sum _ b, map_sum]
  simp only [TensorProduct.lift.equiv_apply]

private lemma sum_inner_sff_orthonormalBasis {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ (TangentSpace I_M x))
    (b₂ : OrthonormalBasis ι₂ ℝ (TangentSpace I_M x)) (X Y : TangentSpace I_M x) :
    ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x X (b₁ i))
        (manifoldSecondFundamentalForm I_M I_N φ x Y (b₁ i)) =
      ∑ j, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x X (b₂ j))
        (manifoldSecondFundamentalForm I_M I_N φ x Y (b₂ j)) := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let M_map : TangentSpace I_M x →ₗ[ℝ] TangentSpace I_M x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun u v ↦ inner ℝ (manifoldSecondFundamentalFormBilin I_M I_N hφ X u)
        (manifoldSecondFundamentalFormBilin I_M I_N hφ Y v))
      (fun u₁ u₂ v ↦ by simp only [map_add, inner_add_left])
      (fun r u v ↦ by simp [real_inner_smul_left])
      (fun u v₁ v₂ ↦ by simp only [map_add, inner_add_right])
      (fun r u v ↦ by simp [real_inner_smul_right])
  simpa only [M_map, LinearMap.mk₂_apply, manifoldSecondFundamentalFormBilin_apply] using
    (sum_bilin_eq_canonical M_map b₁).trans (sum_bilin_eq_canonical M_map b₂).symm

private def extrinsicRicciOpAux {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) :
    TangentSpace I_M x →L[ℝ] TangentSpace I_M x :=
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  let B := manifoldSecondFundamentalFormBilin I_M I_N hφ
  let H := meanCurvatureVector I_M I_N φ x
  let L : TangentSpace I_M x →ₗ[ℝ] TangentSpace I_M x :=
    { toFun := fun X ↦ (InnerProductSpace.toDual ℝ (TangentSpace I_M x)).symm
        ((LinearMap.mk₂ ℝ
          (fun X Y ↦ (Module.finrank ℝ E_M : ℝ) * inner ℝ H (B X Y) -
            ∑ i, inner ℝ (B X (b i)) (B Y (b i)))
          (fun X₁ X₂ Y ↦ by
            simp only [map_add, LinearMap.add_apply, inner_add_right, inner_add_left,
              Finset.sum_add_distrib]
            ring)
          (fun r X Y ↦ by
            simp only [map_smul, LinearMap.smul_apply, real_inner_smul_right, real_inner_smul_left,
              ← Finset.mul_sum]
            ring)
          (fun X Y₁ Y₂ ↦ by
            simp only [map_add, LinearMap.add_apply, inner_add_right, Finset.sum_add_distrib]
            ring)
          (fun r X Y ↦ by
            simp only [map_smul, LinearMap.smul_apply, real_inner_smul_right, ← Finset.mul_sum]
            ring) X).toContinuousLinearMap)
      map_add' := fun X₁ X₂ ↦ by
        apply (InnerProductSpace.toDual ℝ (TangentSpace I_M x)).injective
        ext Y
        simp only [map_add, add_apply,
          LinearIsometryEquiv.apply_symm_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.mk₂_apply]
      map_smul' := fun r X ↦ by
        apply (InnerProductSpace.toDual ℝ (TangentSpace I_M x)).injective
        ext Y
        simp only [map_smul, smul_apply, smul_eq_mul, RingHom.id_apply,
          LinearIsometryEquiv.apply_symm_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.mk₂_apply] }
  L.toContinuousLinearMap

/-- The **extrinsic Ricci endomorphism** `Q_h : T_x M →L[ℝ] T_x M`, characterized by
`⟪Q_h X, Y⟫ = n ⟪H, II(X, Y)⟫ - ∑ i, ⟪II(X, e_i), II(Y, e_i)⟫` when `φ` is `C²` at `x`
(and `0` otherwise). -/
def extrinsicRicciOp (φ : M → N) (x : M) : TangentSpace I_M x →L[ℝ] TangentSpace I_M x := by
  classical
  exact if hφ : ContMDiffAt I_M I_N 2 φ x then extrinsicRicciOpAux I_M I_N hφ else 0

variable {I_M I_N}

/-- Junk-value guard: `relativeNullity` equals `⊥` if `φ` is not `C²` at `x`. -/
@[simp] theorem relativeNullity_of_not_contMDiffAt {φ : M → N} {x : M}
    (hφ : ¬ ContMDiffAt I_M I_N 2 φ x) :
    relativeNullity I_M I_N φ x = ⊥ := by
  classical simp [relativeNullity, hφ]

/-- Membership characterization of `relativeNullity`: `u ∈ 𝒩_x(h) ↔ ∀ v, II_φ(x)(u, v) = 0`. -/
theorem mem_relativeNullity_iff {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {u : TangentSpace I_M x} :
    u ∈ relativeNullity I_M I_N φ x ↔
      ∀ v : TangentSpace I_M x, manifoldSecondFundamentalForm I_M I_N φ x u v = 0 := by
  classical
  simp only [relativeNullity, hφ, ↓reduceDIte, LinearMap.mem_ker]
  constructor
  · intro hu v
    simpa only [manifoldSecondFundamentalFormBilin_apply, LinearMap.zero_apply] using
      DFunLike.congr_fun hu v
  · intro hv
    ext v
    simp only [manifoldSecondFundamentalFormBilin_apply, LinearMap.zero_apply]
    exact hv v

/-- Orthonormal-basis norm characterization of `relativeNullity`:
`u ∈ 𝒩_x(h) ↔ ∑ i, ‖II_φ(x)(u, b i)‖² = 0`. -/
theorem mem_relativeNullity_iff_sum_norm_sq {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I_M x))
    {u : TangentSpace I_M x} :
    u ∈ relativeNullity I_M I_N φ x ↔
      ∑ i, ‖manifoldSecondFundamentalForm I_M I_N φ x u (b i)‖ ^ 2 = 0 := by
  rw [mem_relativeNullity_iff hφ]
  constructor
  · intro hu
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hu (b i), norm_zero, zero_pow two_ne_zero]
  · intro hsum v
    have hi : ∀ i, manifoldSecondFundamentalForm I_M I_N φ x u (b i) = 0 := fun i ↦ by
      have hsq : ‖manifoldSecondFundamentalForm I_M I_N φ x u (b i)‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [← b.sum_repr' v]
    have hbilin :
        manifoldSecondFundamentalForm I_M I_N φ x u (∑ i, ⟪b i, v⟫ • b i) =
          ∑ i, ⟪b i, v⟫ • manifoldSecondFundamentalForm I_M I_N φ x u (b i) := by
      simp only [← manifoldSecondFundamentalFormBilin_apply hφ, map_sum, map_smul]
    rw [hbilin]
    simp [hi]

/-- Strict positivity equivalence for non-membership in `relativeNullity`. -/
theorem notMem_relativeNullity_iff_pos_sum_norm_sq {φ : M → N} {x : M}
    (hφ : ContMDiffAt I_M I_N 2 φ x) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x)) {u : TangentSpace I_M x} :
    u ∉ relativeNullity I_M I_N φ x ↔
      0 < ∑ i, ‖manifoldSecondFundamentalForm I_M I_N φ x u (b i)‖ ^ 2 := by
  rw [mem_relativeNullity_iff_sum_norm_sq hφ b]
  have hnn : 0 ≤ ∑ i, ‖manifoldSecondFundamentalForm I_M I_N φ x u (b i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne), fun hpos heq ↦ by linarith⟩

/-- If `II_φ(x) = 0`, then `relativeNullity` is the entire tangent space `⊤`. -/
theorem relativeNullity_eq_top_of_sff_eq_zero {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (hsff : ∀ u v : TangentSpace I_M x, manifoldSecondFundamentalForm I_M I_N φ x u v = 0) :
    relativeNullity I_M I_N φ x = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ (mem_relativeNullity_iff hφ).mpr (hsff u)

/-- Junk-value guard: `extrinsicRicciOp` vanishes if `φ` is not `C²` at `x`. -/
@[simp] theorem extrinsicRicciOp_of_not_contMDiffAt {φ : M → N} {x : M}
    (hφ : ¬ ContMDiffAt I_M I_N 2 φ x) :
    extrinsicRicciOp I_M I_N φ x = 0 := by
  classical simp [extrinsicRicciOp, hφ]

/-- Orthonormal-basis inner-product characterization of `extrinsicRicciOp`:
`⟪Q_h X, Y⟫ = n ⟪H, II(X, Y)⟫ - ∑ i, ⟪II(X, b i), II(Y, b i)⟫`. -/
theorem inner_extrinsicRicciOp_eq_sum {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I_M x))
    (X Y : TangentSpace I_M x) :
    inner ℝ (extrinsicRicciOp I_M I_N φ x X) Y =
      (Module.finrank ℝ E_M : ℝ) *
          inner ℝ (meanCurvatureVector I_M I_N φ x)
            (manifoldSecondFundamentalForm I_M I_N φ x X Y) -
        ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x X (b i))
          (manifoldSecondFundamentalForm I_M I_N φ x Y (b i)) := by
  classical
  have heq : extrinsicRicciOp I_M I_N φ x = extrinsicRicciOpAux I_M I_N hφ := by
    simp [extrinsicRicciOp, hφ]
  rw [heq]
  dsimp only [extrinsicRicciOpAux, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.mk₂_apply,
    manifoldSecondFundamentalFormBilin_apply]
  rw [sum_inner_sff_orthonormalBasis I_M I_N hφ (stdOrthonormalBasis ℝ (TangentSpace I_M x)) b X Y]

/-- Symmetry of `extrinsicRicciOp`: `⟪Q_h X, Y⟫ = ⟪X, Q_h Y⟫`. -/
theorem inner_extrinsicRicciOp_comm {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (X Y : TangentSpace I_M x) :
    inner ℝ (extrinsicRicciOp I_M I_N φ x X) Y =
      inner ℝ X (extrinsicRicciOp I_M I_N φ x Y) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  rw [inner_extrinsicRicciOp_eq_sum hφ b X Y, real_inner_comm _ X,
    inner_extrinsicRicciOp_eq_sum hφ b Y X, manifoldSecondFundamentalForm_symm hφ Y X]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]

/-- Self-adjointness of `extrinsicRicciOp`. -/
theorem isSelfAdjoint_extrinsicRicciOp {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) :
    let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
      VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
    let _ : CompleteSpace (TangentSpace I_M x) :=
      FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
    IsSelfAdjoint (extrinsicRicciOp I_M I_N φ x) := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let _ : CompleteSpace (TangentSpace I_M x) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact inner_extrinsicRicciOp_comm hφ

/-- Trace formula `tr(Q_h) = n² ‖H‖² - ‖h‖²` along a `C²` isometric immersion. -/
theorem trace_extrinsicRicciOp [I_N.Boundaryless] {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N 2 φ) (x : M) :
    LinearMap.trace ℝ (TangentSpace I_M x) (extrinsicRicciOp I_M I_N φ x).toLinearMap =
      (Module.finrank ℝ E_M : ℝ) ^ 2 * ‖meanCurvatureVector I_M I_N φ x‖ ^ 2 -
        secondFundamentalFormNormSq I_M I_N φ x := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  have hφ2x : ContMDiffAt I_M I_N 2 φ x := hφ.contMDiff.contMDiffAt
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  rw [LinearMap.trace_eq_sum_inner _ b,
    secondFundamentalFormNormSq_eq_sum_orthonormalBasis I_M I_N hφ2x b]
  simp_rw [real_inner_comm _ (b _), ContinuousLinearMap.coe_coe,
    inner_extrinsicRicciOp_eq_sum hφ2x b, Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum,
    real_inner_self_eq_norm_sq]
  have hsum_eq :
      ∑ j, manifoldSecondFundamentalForm I_M I_N φ x (b j) (b j) =
        (Module.finrank ℝ E_M : ℝ) • meanCurvatureVector I_M I_N φ x := by
    rw [← tensionField_eq_sum_secondFundamentalForm hφ x b, meanCurvatureVector_def]
    by_cases hn : Module.finrank ℝ E_M = 0
    · have : IsEmpty (Fin (Module.finrank ℝ E_M)) := by rw [hn]; infer_instance
      rw [tensionField_eq_sum_secondFundamentalForm hφ x b]
      simp [hn]
    · have hnR : (Module.finrank ℝ E_M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [smul_smul, mul_inv_cancel₀ hnR, one_smul]
  rw [hsum_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- On a totally geodesic point (`II(x) = 0`), `extrinsicRicciOp` vanishes. -/
theorem extrinsicRicciOp_eq_zero_of_sff_eq_zero {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N 2 φ) {x : M}
    (hsff : ∀ u v : TangentSpace I_M x, manifoldSecondFundamentalForm I_M I_N φ x u v = 0) :
    extrinsicRicciOp I_M I_N φ x = 0 := by
  ext X
  refine ext_inner_right ℝ fun Y ↦ ?_
  rw [inner_extrinsicRicciOp_eq_sum hφ.contMDiff.contMDiffAt
    (stdOrthonormalBasis ℝ (TangentSpace I_M x)) X Y, hsff X Y]
  simp [hsff]

/-- Minimal identity: if `H(x) = 0`, then `⟪Q_h X, X⟫ = -∑ i, ‖II(X, b i)‖²`. -/
theorem inner_extrinsicRicciOp_self_eq_neg_sum_of_minimal {φ : M → N} {x : M}
    (hφ : ContMDiffAt I_M I_N 2 φ x) (hH : meanCurvatureVector I_M I_N φ x = 0)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I_M x))
    (X : TangentSpace I_M x) :
    inner ℝ (extrinsicRicciOp I_M I_N φ x X) X =
      -∑ i, ‖manifoldSecondFundamentalForm I_M I_N φ x X (b i)‖ ^ 2 := by
  rw [inner_extrinsicRicciOp_eq_sum hφ b X X, hH, inner_zero_left, mul_zero, zero_sub]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Minimal nonpositivity: if `H(x) = 0`, then `⟪Q_h X, X⟫ ≤ 0`. -/
theorem inner_extrinsicRicciOp_self_nonpos_of_minimal {φ : M → N} {x : M}
    (hφ : ContMDiffAt I_M I_N 2 φ x) (hH : meanCurvatureVector I_M I_N φ x = 0)
    (X : TangentSpace I_M x) :
    inner ℝ (extrinsicRicciOp I_M I_N φ x X) X ≤ 0 := by
  rw [inner_extrinsicRicciOp_self_eq_neg_sum_of_minimal hφ hH
    (stdOrthonormalBasis ℝ (TangentSpace I_M x)) X]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Shape-operator expression for `extrinsicRicciOp`:
`Q_h X = n • A_H X - ∑ i, A_{II(X, b i)} (b i)`. -/
theorem extrinsicRicciOp_eq_shapeOperator {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I_M x))
    (X : TangentSpace I_M x) :
    extrinsicRicciOp I_M I_N φ x X =
      (Module.finrank ℝ E_M : ℝ) •
          immersionShapeOperator I_M I_N φ x (meanCurvatureVector I_M I_N φ x) X -
        ∑ i, immersionShapeOperator I_M I_N φ x
          (manifoldSecondFundamentalForm I_M I_N φ x X (b i)) (b i) := by
  refine ext_inner_right ℝ fun Y ↦ ?_
  rw [inner_extrinsicRicciOp_eq_sum hφ b X Y, inner_sub_left, real_inner_smul_left,
    sum_inner, inner_immersionShapeOperator_apply hφ,
    real_inner_comm (manifoldSecondFundamentalForm I_M I_N φ x X Y)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_immersionShapeOperator_apply hφ, manifoldSecondFundamentalForm_symm hφ (b i) Y,
    real_inner_comm]

end NullityAndExtrinsicRicci

/-! ### 2. Hessian endomorphism and Ricci identity for `S_f` -/

section HessianEndomorphism

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]

/-- Self-adjointness of `S_f` (`mhessianOp`) for `C²` functions. -/
theorem isSelfAdjoint_mhessianOp {f : M → ℝ} {x : M} (hf : ContMDiffAt I_M 𝓘(ℝ) 2 f x) :
    let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
      VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
    let _ : CompleteSpace (TangentSpace I_M x) :=
      FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
    IsSelfAdjoint (mhessianOp I_M f x) := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let _ : CompleteSpace (TangentSpace I_M x) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact inner_mhessianOp_symm hf

/-- Trace identity `tr(S_f) = Δ f`. -/
theorem trace_mhessianOp_eq_laplaceBeltrami (f : M → ℝ) (x : M) :
    LinearMap.trace ℝ (TangentSpace I_M x) (mhessianOp I_M f x).toLinearMap =
      laplaceBeltrami I_M f x := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  rw [LinearMap.trace_eq_sum_inner _ b, laplaceBeltrami_eq_sum_hessian I_M f x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, ContinuousLinearMap.coe_coe, inner_mhessianOp]

/-- Smoothness of `S_f ∈ Γ(End(TM))` for `f ∈ C^∞(M)`. -/
theorem contMDiff_mhessianOp {f : M → ℝ} (hf : ContMDiff I_M 𝓘(ℝ) ∞ f) :
    ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun y ↦ TangentSpace I_M y →L[ℝ] TangentSpace I_M y) x (mhessianOp I_M f x)) := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have hg : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M)) (∞ + 1)
      (fun y ↦ TotalSpace.mk' E_M y (mgradient I_M f y)) := by
    simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using contMDiff_mgradient hf
  have hcov := contMDiffCovariantDerivativeOn_leviCivitaConnection (I := I_M) (M := M)
    (n := ∞) (m := ∞) (k := ∞) isOpen_univ (by simp) (by simp)
  exact (contMDiffOn_univ.mp (hcov.contMDiff hg.contMDiffOn)).congr fun x ↦ by
    rw [mhessianOp_def]

/-- `mhessianOp` vanishes identically for constant functions. -/
@[simp] theorem mhessianOp_const (c : ℝ) (x : M) : mhessianOp I_M (fun _ : M ↦ c) x = 0 := by
  rw [mhessianOp_def, TauCeti.Manifold.mgradient_const (I := I_M) (M := M) c]
  exact (leviCivitaConnection I_M M).isCovariantDerivativeOnUniv.zero

/-- Bridge between the induced Hom connection applied to `mhessianOp` and the second covariant
derivative of `grad f`: `((∇_u S_f) v) = (∇² grad f)(u, v)`. -/
theorem hom_leviCivitaConnection_mhessianOp_eq_secondCovariantDerivative [T2Space M]
    {f : M → ℝ} (hf : ContMDiff I_M 𝓘(ℝ) ∞ f) (x : M) (u v : TangentSpace I_M x) :
    ((leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M)
        (mhessianOp I_M f) x u) v =
      (leviCivitaConnection I_M M).secondCovariantDerivative (leviCivitaConnection I_M M)
        (mgradient I_M f) x u v := by
  have : IsManifold I_M 1 M := inferInstance
  have : IsManifold I_M (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 1 E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  let cov := leviCivitaConnection I_M M
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ v
  have hSf_md := (contMDiff_mhessianOp hf).mdifferentiable (by simp) x
  have hG : CMDiff ∞ (T% (mgradient I_M f)) := contMDiff_mgradient hf
  have hY_md : MDiffAt (T% Y) x := hY.mdifferentiable (by simp) x
  rw [cov.hom_apply cov hSf_md hY_md u,
    cov.secondCovariantDerivative_apply cov hG x hY u]
  simp_rw [mhessianOp_def, cov]

/-- **Ricci identity for the Hessian endomorphism**:
`R(u, v) grad f = (∇_u S_f) v - (∇_v S_f) u`. -/
theorem curvatureTensor_mgradient_eq_sub_hom_mhessianOp [T2Space M]
    {f : M → ℝ} (hf : ContMDiff I_M 𝓘(ℝ) ∞ f) (x : M) (u v : TangentSpace I_M x) :
    (leviCivitaConnection I_M M).curvatureTensor x u v (mgradient I_M f x) =
      ((leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) (mhessianOp I_M f) x u) v -
        ((leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M)
          (mhessianOp I_M f) x v) u := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  let cov := leviCivitaConnection I_M M
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I_M)
  have hG : CMDiff ∞ (T% (mgradient I_M f)) := contMDiff_mgradient hf
  rw [hom_leviCivitaConnection_mhessianOp_eq_secondCovariantDerivative hf x u v,
    hom_leviCivitaConnection_mhessianOp_eq_secondCovariantDerivative hf x v u]
  exact (cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hG x u v).symm

private lemma cov_const_smul
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V]
    (cov : CovariantDerivative IB F V)
    (c : ℝ) {σ : Π y : B, V y} {x : B} (hσ : MDiffAt (T% σ) x) :
    cov (c • σ) x = c • cov σ x := by
  have h := cov.isCovariantDerivativeOnUniv.leibniz hσ (mdifferentiableAt_const (c := c))
  ext u
  have hu := congrArg (fun L ↦ L u) h
  rw [show (fun _ : B ↦ c) • σ = c • σ from rfl] at hu
  simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
    zero_apply, zero_smul, add_zero] using hu

/-- Constant scalar multiples of the identity endomorphism are parallel for `cov.hom cov`. -/
theorem hom_leviCivitaConnection_smul_id [T2Space M] (a : ℝ) (x : M) :
    (leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M)
        (fun y ↦ a • ContinuousLinearMap.id ℝ (TangentSpace I_M y)) x = 0 := by
  have : IsManifold I_M 1 M := inferInstance
  have : IsManifold I_M (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  let cov := leviCivitaConnection I_M M
  ext v u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ u
  let A : Π y : M, TangentSpace I_M y →L[ℝ] TangentSpace I_M y :=
    fun y ↦ a • ContinuousLinearMap.id ℝ (TangentSpace I_M y)
  by_cases hA : MDiffAt (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun z ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (A y)) x
  · rw [zero_apply, zero_apply, cov.hom_apply cov hA (hY.mdifferentiable (by simp) x) v]
    have h1 : (fun y ↦ A y (Y y)) = a • Y := rfl
    rw [h1, cov_const_smul cov a (hY.mdifferentiable (by simp) x)]
    simp [A]
  · rw [CovariantDerivative.hom_eq_zero_of_not_mdifferentiableAt cov cov hA, zero_apply,
      zero_apply]

/-- Additivity of `(leviCivitaConnection I_M M).hom` on differentiable endomorphism fields. -/
theorem hom_leviCivitaConnection_add {A B : Π y : M, TangentSpace I_M y →L[ℝ] TangentSpace I_M y}
    {x : M}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun z ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (A y)) x)
    (hB : MDiffAt (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun z ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (B y)) x) :
    (leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) (A + B) x =
      (leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) A x +
        (leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) B x := by
  have : IsManifold I_M (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  exact ((leviCivitaConnection I_M M).hom
    (leviCivitaConnection I_M M)).isCovariantDerivativeOnUniv.add hA hB

/-- Scalar homogeneity of `(leviCivitaConnection I_M M).hom` on differentiable
endomorphism fields. -/
theorem hom_leviCivitaConnection_const_smul (c : ℝ)
    {A : Π y : M, TangentSpace I_M y →L[ℝ] TangentSpace I_M y} {x : M}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun z ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (A y)) x) :
    (leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) (c • A) x =
      c • (leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) A x := by
  have : IsManifold I_M (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  exact cov_const_smul ((leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M)) c hA

/-- Subtraction law of `(leviCivitaConnection I_M M).hom` on differentiable endomorphism fields. -/
theorem hom_leviCivitaConnection_sub {A B : Π y : M, TangentSpace I_M y →L[ℝ] TangentSpace I_M y}
    {x : M}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun z ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (A y)) x)
    (hB : MDiffAt (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun z ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (B y)) x) :
    (leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) (A - B) x =
      (leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) A x -
        (leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) B x := by
  have : IsManifold I_M (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  exact ((leviCivitaConnection I_M M).hom
    (leviCivitaConnection I_M M)).isCovariantDerivativeOnUniv.sub hA hB

end HessianEndomorphism

/-! ### 3. Smoothness of extrinsic invariants and parallel second fundamental form -/

section SmoothExtrinsicAndParallel

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [I_N.Boundaryless]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

omit [FiniteDimensional ℝ E_M] [I_M.Boundaryless] [T2Space M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [FiniteDimensional ℝ E_N] [I_N.Boundaryless] in
private lemma contMDiffOn_inner_pullback_sff (φ : C^∞⟮I_M, M; I_N, N⟯) {U : Set M}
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

omit [I_M.Boundaryless] [T2Space M] in
/-- Smoothness of the mean curvature vector field `H ∈ Γ(φ* TN)`. -/
theorem contMDiff_meanCurvatureVector {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    {φ : K} (hφ : ContMDiff I_M I_N ∞ φ) :
    ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x
        (meanCurvatureVector I_M I_N φ x)) := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  let fc : C^∞⟮I_M, M; I_N, N⟯ := ⟨φ, hφ⟩
  have : ContMDiffVectorBundle ∞ E_N ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M fc
  refine ((contMDiff_tensionField φ hφ).const_smul_section
    (a := (Module.finrank ℝ E_M : ℝ)⁻¹)).congr fun x ↦ ?_
  apply congrArg (TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x)
  change meanCurvatureVector I_M I_N φ x =
    (Module.finrank ℝ E_M : ℝ)⁻¹ • tensionField I_M I_N φ x
  rw [meanCurvatureVector_def]

private lemma contMDiffOn_sum {ι : Type*} {s : Finset ι}
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {f : ι → B → ℝ} {U : Set B}
    (hf : ∀ i ∈ s, ContMDiffOn IB 𝓘(ℝ) ∞ (f i) U) :
    ContMDiffOn IB 𝓘(ℝ) ∞ (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffOn_const (c := (0 : ℝ))
  | @insert a s ha ih =>
    have hadd : ContMDiffOn IB 𝓘(ℝ) ∞ (fun x ↦ f a x + ∑ i ∈ s, f i x) U :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr fun x _ ↦ by simp only [Finset.sum_insert ha]

omit [I_N.Boundaryless] in
/-- Smoothness of `‖h‖² ∈ C^∞(M)` for a `C^∞` isometric immersion. -/
theorem contMDiff_secondFundamentalFormNormSq {φ : C^∞⟮I_M, M; I_N, N⟯}
    (hφ : IsIsometricImmersion I_M I_N ∞ φ) :
    ContMDiff I_M 𝓘(ℝ) ∞ (secondFundamentalFormNormSq I_M I_N φ) := by
  classical
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  intro x₀
  let eM := trivializationAt E_M (TangentSpace I_M : M → Type _) x₀
  let bM := Module.finBasis ℝ E_M
  let E_frame : Fin (Module.finrank ℝ E_M) → Π y : M, TangentSpace I_M y :=
    fun i y ↦ if hy : y ∈ eM.baseSet then eM.orthonormalBasis bM ⟨y, hy⟩ i else 0
  have hE (i) : CMDiff[eM.baseSet] ∞ (T% (E_frame i)) := eM.contMDiffOn_orthonormalBasis bM i
  have hsum_smooth : ContMDiffOn I_M 𝓘(ℝ) ∞
      (fun y ↦ ∑ i, ∑ j, inner ℝ
        (manifoldSecondFundamentalForm I_M I_N φ y (E_frame i y) (E_frame j y))
        (manifoldSecondFundamentalForm I_M I_N φ y (E_frame i y) (E_frame j y)))
      eM.baseSet := by
    refine contMDiffOn_sum fun i _ ↦ contMDiffOn_sum fun j _ ↦ ?_
    have hII := contMDiffOn_manifoldSecondFundamentalForm_apply hφ eM.open_baseSet (hE i) (hE j)
    exact contMDiffOn_inner_pullback_sff φ hII hII
  refine (hsum_smooth.contMDiffAt
    (eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))).congr_of_eventuallyEq
      ?_
  filter_upwards [eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)] with y
    hy
  let b := eM.orthonormalBasis bM ⟨y, hy⟩
  rw [secondFundamentalFormNormSq_eq_sum_orthonormalBasis I_M I_N
    (φ.contMDiff.contMDiffAt.of_le (by simp)) b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hEi : E_frame i y = b i := by simp only [E_frame, hy, ↓reduceDIte, b]
  have hEj : E_frame j y = b j := by simp only [E_frame, hy, ↓reduceDIte, b]
  rw [hEi, hEj, real_inner_self_eq_norm_sq]

/-- Smoothness of the extrinsic Ricci endomorphism field `Q_h ∈ Γ(End(TM))`. -/
theorem contMDiff_extrinsicRicciOp {φ : C^∞⟮I_M, M; I_N, N⟯}
    (hφ : IsIsometricImmersion I_M I_N ∞ φ) :
    ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun y ↦ TangentSpace I_M y →L[ℝ] TangentSpace I_M y) x
        (extrinsicRicciOp I_M I_N φ x)) := by
  classical
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro X hX x₀
  let eM := trivializationAt E_M (TangentSpace I_M : M → Type _) x₀
  let bM := Module.finBasis ℝ E_M
  let E_frame : Fin (Module.finrank ℝ E_M) → Π y : M, TangentSpace I_M y :=
    fun i y ↦ if hy : y ∈ eM.baseSet then eM.orthonormalBasis bM ⟨y, hy⟩ i else 0
  have hE (i) : CMDiff[eM.baseSet] ∞ (T% (E_frame i)) := eM.contMDiffOn_orthonormalBasis bM i
  have hH : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (meanCurvatureVector I_M I_N φ y)) eM.baseSet :=
    (contMDiff_meanCurvatureVector φ.contMDiff).contMDiffOn
  have hcoeff (j : Fin (Module.finrank ℝ E_M)) : ContMDiffOn I_M 𝓘(ℝ) ∞
      (fun y ↦ (Module.finrank ℝ E_M : ℝ) * inner ℝ (meanCurvatureVector I_M I_N φ y)
          (manifoldSecondFundamentalForm I_M I_N φ y (X y) (E_frame j y)) -
        ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y (X y) (E_frame i y))
          (manifoldSecondFundamentalForm I_M I_N φ y (E_frame j y) (E_frame i y)))
      eM.baseSet := by
    have h1 := (contMDiffOn_const (c := (Module.finrank ℝ E_M : ℝ))).mul
      (contMDiffOn_inner_pullback_sff φ hH
        (contMDiffOn_manifoldSecondFundamentalForm_apply hφ eM.open_baseSet hX.contMDiffOn (hE j)))
    have h2 : ContMDiffOn I_M 𝓘(ℝ) ∞ (fun y ↦ ∑ i, inner ℝ
        (manifoldSecondFundamentalForm I_M I_N φ y (X y) (E_frame i y))
        (manifoldSecondFundamentalForm I_M I_N φ y (E_frame j y) (E_frame i y))) eM.baseSet := by
      refine contMDiffOn_sum fun i _ ↦ ?_
      exact contMDiffOn_inner_pullback_sff φ
        (contMDiffOn_manifoldSecondFundamentalForm_apply hφ eM.open_baseSet hX.contMDiffOn (hE i))
        (contMDiffOn_manifoldSecondFundamentalForm_apply hφ eM.open_baseSet (hE j) (hE i))
    exact h1.sub h2
  have hsum_sec : CMDiff[eM.baseSet] ∞
      (T% (fun y ↦ ∑ j, ((Module.finrank ℝ E_M : ℝ) * inner ℝ (meanCurvatureVector I_M I_N φ y)
          (manifoldSecondFundamentalForm I_M I_N φ y (X y) (E_frame j y)) -
        ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y (X y) (E_frame i y))
          (manifoldSecondFundamentalForm I_M I_N φ y (E_frame j y) (E_frame i y))) •
        E_frame j y)) :=
    ContMDiffOn.sum_section fun j _ ↦ (hcoeff j).smul_section (hE j)
  refine (hsum_sec.contMDiffAt
    (eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))).congr_of_eventuallyEq
      ?_
  filter_upwards [eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)] with y
    hy
  apply congrArg (TotalSpace.mk' E_M (E := TangentSpace I_M) y)
  let b := eM.orthonormalBasis bM ⟨y, hy⟩
  rw [(b.sum_repr' (extrinsicRicciOp I_M I_N φ y (X y))).symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hEj : E_frame j y = b j := by simp only [E_frame, hy, ↓reduceDIte, b]
  rw [hEj, real_inner_comm (extrinsicRicciOp I_M I_N φ y (X y)) (b j),
    inner_extrinsicRicciOp_eq_sum (φ.contMDiff.contMDiffAt.of_le (by simp)) b (X y) (b j)]
  congr 1
  simp only [E_frame, hy, ↓reduceDIte, b]

omit [I_N.Boundaryless] in
private lemma mvfderiv_inner_pullback_normal {φ : C^∞⟮I_M, M; I_N, N⟯}
    (hφ : IsIsometricImmersion I_M I_N ∞ φ) {x : M}
    {S₁ S₂ : Π y : M, TangentSpace I_N (φ y)}
    (hS₁ : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (S₁ y)))
    (hS₂ : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (S₂ y)))
    (hS₁_n : ∀ᶠ y in 𝓝 x, S₁ y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (hS₂_n : ∀ᶠ y in 𝓝 x, S₂ y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (u : TangentSpace I_M x) :
    mvfderiv I_M (fun y ↦ inner ℝ (S₁ y) (S₂ y)) x u =
      inner ℝ (normalCovDeriv I_M I_N φ S₁ x u) (S₂ x) +
        inner ℝ (S₁ x) (normalCovDeriv I_M I_N φ S₂ x u) := by
  have : IsContMDiffRiemannianBundle I_M 1 E_N
      ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) := by
    have : ContMDiffVectorBundle ∞ E_N ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
      ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M φ
    have : IsContMDiffRiemannianBundle I_M ∞ E_N
        ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) :=
      inferInstance
    exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmet := (isMetricCompatible_leviCivitaConnection I_N).pullback φ
    (φ.contMDiff.mdifferentiable (by simp))
  have hm := hmet.mvfderiv_inner_eq (fun _ ↦ u) (hS₁.mdifferentiable (by simp) x)
    (hS₂.mdifferentiable (by simp) x)
  have hm' : mvfderiv I_M (fun y ↦ inner ℝ (S₁ y) (S₂ y)) x u =
      inner ℝ (pullbackCovDeriv I_M I_N φ S₁ x u) (S₂ x) +
        inner ℝ (S₁ x) (pullbackCovDeriv I_M I_N φ S₂ x u) := by
    rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
    exact hm
  rw [hm',
    pullback_leviCivitaConnection_normal_eq_weingarten hφ (hS₁.mdifferentiable (by simp) x)
      hS₁_n u,
    pullback_leviCivitaConnection_normal_eq_weingarten hφ (hS₂.mdifferentiable (by simp) x)
      hS₂_n u,
    inner_add_left, inner_neg_left, inner_add_right, inner_neg_right]
  have h1 : inner ℝ (mfderiv I_M I_N φ x (immersionShapeOperator I_M I_N φ x (S₁ x) u)) (S₂ x) =
      0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hS₂_n.self_of_nhds
  have h2 : inner ℝ (S₁ x) (mfderiv I_M I_N φ x (immersionShapeOperator I_M I_N φ x (S₂ x) u)) =
      0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hS₁_n.self_of_nhds
  rw [h1, h2]
  ring

/-- **Parallel second fundamental form implies parallel extrinsic Ricci operator**:
if `∇^⊥ II = 0` at `x`, then `(∇ Q_h)_x = 0`. -/
theorem hom_leviCivitaConnection_extrinsicRicciOp_eq_zero_of_covDeriv_sff_eq_zero
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ) {x : M}
    (hpar : ∀ (X Y Z : Π y : M, TangentSpace I_M y),
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) →
        covDerivSecondFundamentalForm I_M I_N φ X Y Z x = 0) :
    (leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M)
        (extrinsicRicciOp I_M I_N φ) x = 0 := by
  classical
  have : IsManifold I_M 1 M := inferInstance
  have : IsManifold I_M (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 1 E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M φ
  let covM := leviCivitaConnection I_M M
  have hQ_smooth := contMDiff_extrinsicRicciOp hφ
  ext u v
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [zero_apply, zero_apply, inner_zero_left]
  obtain ⟨U, hU_s, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ u
  obtain ⟨Y, hY_s, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ v
  obtain ⟨Z, hZ_s, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ w
  let eM := trivializationAt E_M (TangentSpace I_M : M → Type _) x
  have hx_base : x ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨ρ, hρ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I_M)
    (eM.open_baseSet.mem_nhds hx_base)).mem_iff.mp (eM.open_baseSet.mem_nhds hx_base)
  let bM := Module.finBasis ℝ E_M
  let E_loc : Fin (Module.finrank ℝ E_M) → Π y : M, TangentSpace I_M y :=
    fun i y ↦ if hy : y ∈ eM.baseSet then eM.orthonormalBasis bM ⟨y, hy⟩ i else 0
  let E_glob : Fin (Module.finrank ℝ E_M) → Π y : M, TangentSpace I_M y :=
    fun i ↦ (ρ : M → ℝ) • E_loc i
  have hE_glob (i) : CMDiff ∞ (T% (E_glob i)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport eM.open_baseSet hρ
      (eM.contMDiffOn_orthonormalBasis bM i)
  have hnhds_basis : ∀ᶠ y in 𝓝 x, ρ y = 1 ∧ y ∈ eM.baseSet :=
    ρ.eventuallyEq_one.and (eM.open_baseSet.mem_nhds hx_base)
  have hE_val (i) {y : M} (h1 : ρ y = 1) (hy : y ∈ eM.baseSet) :
      E_glob i y = eM.orthonormalBasis bM ⟨y, hy⟩ i := by
    dsimp only [E_glob, E_loc]
    rw [Pi.smul_apply', h1, one_smul]
    split_ifs
    rfl
  have hII_glob (A B : Π y : M, TangentSpace I_M y) (hA : CMDiff ∞ (T% A))
      (hB : CMDiff ∞ (T% B)) :
      ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
        (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
          (manifoldSecondFundamentalForm I_M I_N φ y (A y) (B y))) :=
    contMDiffOn_univ.mp (contMDiffOn_manifoldSecondFundamentalForm_apply hφ isOpen_univ
      hA.contMDiffOn hB.contMDiffOn)
  have hpar_apply (A B : Π y : M, TangentSpace I_M y) (hA : CMDiff ∞ (T% A))
      (hB : CMDiff ∞ (T% B)) :
      normalCovDeriv I_M I_N φ
          (fun y ↦ manifoldSecondFundamentalForm I_M I_N φ y (A y) (B y)) x (U x) =
        manifoldSecondFundamentalForm I_M I_N φ x (covM A x (U x)) (B x) +
          manifoldSecondFundamentalForm I_M I_N φ x (A x) (covM B x (U x)) := by
    have h0 := hpar U A B hU_s hA hB
    rw [covDerivSecondFundamentalForm_def] at h0
    exact sub_eq_zero.mp (by rw [← h0]; abel)
  -- Coefficients `c i j = ⟪∇_u E_i, E_j⟫` satisfy `c i j + c j i = 0`.
  let c : Fin (Module.finrank ℝ E_M) → Fin (Module.finrank ℝ E_M) → ℝ :=
    fun i j ↦ inner ℝ (covM (E_glob i) x (U x)) (E_glob j x)
  have hc_skew (i j) : c i j + c j i = 0 := by
    have hconst : (fun y ↦ inner ℝ (E_glob i y) (E_glob j y)) =ᶠ[𝓝 x]
        fun _ ↦ if i = j then (1 : ℝ) else 0 := by
      filter_upwards [hnhds_basis] with y ⟨h1, hy⟩
      rw [hE_val i h1 hy, hE_val j h1 hy]
      exact orthonormal_iff_ite.mp (eM.orthonormalBasis bM ⟨y, hy⟩).orthonormal i j
    have hdv := ((isMetricCompatible_leviCivitaConnection I_M).mvfderiv_inner_eq U
      ((hE_glob i).mdifferentiable (by simp) x) ((hE_glob j).mdifferentiable (by simp) x)).symm
    rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply] at hdv
    dsimp only [c, covM]
    rw [real_inner_comm (E_glob i x)]
    simpa only [real_inner_comm (E_glob j x)] using hdv
  have hc_expand (i) : covM (E_glob i) x (U x) = ∑ j, c i j • E_glob j x := by
    have h1 := hnhds_basis.self_of_nhds
    let bx := eM.orthonormalBasis bM ⟨x, h1.2⟩
    have hEq (k) : E_glob k x = bx k := hE_val k h1.1 h1.2
    conv_lhs => rw [← bx.sum_repr' (covM (E_glob i) x (U x))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c]
    rw [hEq, real_inner_comm]
  -- Show `∇^⊥_u H = 0`.
  have hH_smooth := contMDiff_meanCurvatureVector φ.contMDiff
  have hH_ev : meanCurvatureVector I_M I_N φ =ᶠ[𝓝 x]
      fun y ↦ (Module.finrank ℝ E_M : ℝ)⁻¹ •
        ∑ i, manifoldSecondFundamentalForm I_M I_N φ y (E_glob i y) (E_glob i y) := by
    filter_upwards [hnhds_basis] with y ⟨h1, hy⟩
    let by_orth := eM.orthonormalBasis bM ⟨y, hy⟩
    have hEy (i) : E_glob i y = by_orth i := hE_val i h1 hy
    simp_rw [hEy]
    rw [meanCurvatureVector_def, tensionField_eq_sum_secondFundamentalForm (hφ.of_le (by simp)) y
      by_orth]
  have hH_norm_cov : normalCovDeriv I_M I_N φ (meanCurvatureVector I_M I_N φ) x (U x) = 0 := by
    let S_sum : Π y : M, TangentSpace I_N (φ y) := fun y ↦ (Module.finrank ℝ E_M : ℝ)⁻¹ •
      ∑ i, manifoldSecondFundamentalForm I_M I_N φ y (E_glob i y) (E_glob i y)
    have hS_sum : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
        (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
          (S_sum y)) :=
      (ContMDiff.sum_section fun i _ ↦
        hII_glob (E_glob i) (E_glob i) (hE_glob i) (hE_glob i)).const_smul_section
    let covPb := (leviCivitaConnection I_N N).pullback I_M φ
    have hcov_eq : covPb (meanCurvatureVector I_M I_N φ) x = covPb S_sum x :=
      covPb.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hH_smooth.mdifferentiable (by simp) x) (hS_sum.mdifferentiable (by simp) x)
        Filter.univ_mem hH_ev
    have hnc_eq : normalCovDeriv I_M I_N φ (meanCurvatureVector I_M I_N φ) x (U x) =
        normalCovDeriv I_M I_N φ S_sum x (U x) := by
      dsimp only [covPb] at hcov_eq
      simp only [normalCovDeriv_def, pullbackCovDeriv_def, hcov_eq]
    rw [hnc_eq]
    have hnc_sum : normalCovDeriv I_M I_N φ S_sum x (U x) =
        (Module.finrank ℝ E_M : ℝ)⁻¹ • ∑ i, normalCovDeriv I_M I_N φ
          (fun y ↦ manifoldSecondFundamentalForm I_M I_N φ y (E_glob i y) (E_glob i y))
            x (U x) := by
      let g : Fin (Module.finrank ℝ E_M) →
          Π y : M, ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
        fun i y ↦ manifoldSecondFundamentalForm I_M I_N φ y (E_glob i y) (E_glob i y)
      let S_inner : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
        fun y ↦ ∑ i, g i y
      have hg (i) : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
          (fun y ↦ TotalSpace.mk' E_N
            (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (g i y)) :=
        hII_glob (E_glob i) (E_glob i) (hE_glob i) (hE_glob i)
      have hS_inner : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
          (fun y ↦ TotalSpace.mk' E_N
            (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (S_inner y)) :=
        ContMDiff.sum_section (s := Finset.univ) fun i _ ↦ hg i
      have hsc := cov_const_smul covPb (Module.finrank ℝ E_M : ℝ)⁻¹
        (hS_inner.mdifferentiable (by simp) x)
      have hsum_d : covPb S_inner x = ∑ i, covPb (g i) x := by
        have hind : ∀ s : Finset (Fin (Module.finrank ℝ E_M)),
            covPb (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, covPb (g i) x := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            exact covPb.isCovariantDerivativeOnUniv.zero
          | @insert a s ha ih =>
            have hs1 : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
                (fun y ↦ TotalSpace.mk' E_N
                  (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (g a y)) x :=
              (hg a).mdifferentiable (by simp) x
            have hs2 : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
                (fun y ↦ TotalSpace.mk' E_N
                  (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (∑ i ∈ s, g i y)) x :=
              MDifferentiableAt.sum_section fun i _ ↦ (hg i).mdifferentiable (by simp) x
            have heq : (fun y ↦ ∑ i ∈ insert a s, g i y) = g a + fun y ↦ ∑ i ∈ s, g i y :=
              funext fun y ↦ Finset.sum_insert ha
            rw [heq, covPb.isCovariantDerivativeOnUniv.add hs1 hs2, ih, Finset.sum_insert ha]
        exact hind Finset.univ
      let v : Fin (Module.finrank ℝ E_M) → TangentSpace I_N (φ x) := fun i ↦ covPb (g i) x (U x)
      have hraw' : (covPb S_sum x (U x) : TangentSpace I_N (φ x)) =
          (Module.finrank ℝ E_M : ℝ)⁻¹ • ∑ i, v i := by
        change covPb ((Module.finrank ℝ E_M : ℝ)⁻¹ • S_inner) x (U x) =
          (Module.finrank ℝ E_M : ℝ)⁻¹ • ∑ i, covPb (g i) x (U x)
        rw [hsc, smul_apply, hsum_d, sum_apply]
      simp only [normalCovDeriv_def, pullbackCovDeriv_def]
      change (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
          (covPb S_sum x (U x) : TangentSpace I_N (φ x)) =
        (Module.finrank ℝ E_M : ℝ)⁻¹ • ∑ i,
          (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection (v i)
      rw [hraw', map_smul, map_sum]
    rw [hnc_sum]
    suffices h0 : ∑ i, normalCovDeriv I_M I_N φ
        (fun y ↦ manifoldSecondFundamentalForm I_M I_N φ y (E_glob i y) (E_glob i y)) x (U x) =
        0 by
      rw [h0, smul_zero]
    simp_rw [fun i ↦ hpar_apply (E_glob i) (E_glob i) (hE_glob i) (hE_glob i)]
    have hφ2x : ContMDiffAt I_M I_N 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
    have hsym_sum :
        ∑ i, (manifoldSecondFundamentalForm I_M I_N φ x (covM (E_glob i) x (U x)) (E_glob i x) +
            manifoldSecondFundamentalForm I_M I_N φ x (E_glob i x) (covM (E_glob i) x (U x))) =
          (2 : ℝ) • ∑ i, ∑ j, c i j •
            manifoldSecondFundamentalForm I_M I_N φ x (E_glob j x) (E_glob i x) := by
      have h1 : ∀ i, manifoldSecondFundamentalForm I_M I_N φ x (covM (E_glob i) x (U x))
            (E_glob i x) +
          manifoldSecondFundamentalForm I_M I_N φ x (E_glob i x) (covM (E_glob i) x (U x)) =
          (2 : ℝ) • ∑ j, c i j •
            manifoldSecondFundamentalForm I_M I_N φ x (E_glob j x) (E_glob i x) := by
        intro i
        rw [manifoldSecondFundamentalForm_symm hφ2x (E_glob i x), hc_expand i, ← two_smul ℝ]
        simp_rw [← manifoldSecondFundamentalFormBilin_apply hφ2x]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          manifoldSecondFundamentalFormBilin_apply]
      simp_rw [h1, ← Finset.smul_sum]
    rw [hsym_sum]
    suffices hdbl : ∑ i, ∑ j, c i j •
        manifoldSecondFundamentalForm I_M I_N φ x (E_glob j x) (E_glob i x) = 0 by
      rw [hdbl, smul_zero]
    have hneg : ∑ i, ∑ j, c i j •
        manifoldSecondFundamentalForm I_M I_N φ x (E_glob j x) (E_glob i x) =
        -∑ i, ∑ j, c i j •
          manifoldSecondFundamentalForm I_M I_N φ x (E_glob j x) (E_glob i x) := by
      conv_lhs =>
        rw [Finset.sum_comm]
        arg 2; ext j; arg 2; ext i
        rw [show c i j = -c j i from eq_neg_of_add_eq_zero_left (hc_skew i j), neg_smul,
          manifoldSecondFundamentalForm_symm hφ2x (E_glob j x) (E_glob i x)]
      simp only [Finset.sum_neg_distrib]
    refine (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp ?_
    rw [two_smul]
    conv_lhs => arg 1; rw [hneg]
    exact neg_add_cancel _
  -- Compare two evaluations of `u ⟪Q Y, Z⟫`.
  have hQ_Y_sm : CMDiff ∞ (T% (fun y ↦ extrinsicRicciOp I_M I_N φ y (Y y))) :=
    hQ_smooth.clm_bundle_apply hY_s
  have hlhs : mvfderiv I_M (fun y ↦ inner ℝ (extrinsicRicciOp I_M I_N φ y (Y y)) (Z y)) x (U x) =
      inner ℝ (((covM.hom covM (extrinsicRicciOp I_M I_N φ) x (U x)) (Y x))) (Z x) +
        inner ℝ (extrinsicRicciOp I_M I_N φ x (covM Y x (U x))) (Z x) +
        inner ℝ (extrinsicRicciOp I_M I_N φ x (Y x)) (covM Z x (U x)) := by
    have hm := (isMetricCompatible_leviCivitaConnection I_M).mvfderiv_inner_eq U
      (hQ_Y_sm.mdifferentiable (by simp) x) (hZ_s.mdifferentiable (by simp) x)
    dsimp only at hm
    dsimp only [covM]
    rw [hm, (leviCivitaConnection I_M M).hom_apply (leviCivitaConnection I_M M)
      (hQ_smooth.mdifferentiable (by simp) x) (hY_s.mdifferentiable (by simp) x) (U x),
      inner_sub_left]
    ring
  have hrhs_ev : (fun y ↦ inner ℝ (extrinsicRicciOp I_M I_N φ y (Y y)) (Z y)) =ᶠ[𝓝 x]
      fun y ↦ (Module.finrank ℝ E_M : ℝ) * inner ℝ (meanCurvatureVector I_M I_N φ y)
          (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (Z y)) -
        ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (E_glob i y))
          (manifoldSecondFundamentalForm I_M I_N φ y (Z y) (E_glob i y)) := by
    filter_upwards [hnhds_basis] with y ⟨h1, hy⟩
    let by_orth := eM.orthonormalBasis bM ⟨y, hy⟩
    have hEy (i) : E_glob i y = by_orth i := hE_val i h1 hy
    simp_rw [hEy]
    exact inner_extrinsicRicciOp_eq_sum
      (φ.contMDiff.contMDiffAt.of_le (by simp)) by_orth (Y y) (Z y)
  have hr_deriv : mvfderiv I_M
      (fun y ↦ (Module.finrank ℝ E_M : ℝ) * inner ℝ (meanCurvatureVector I_M I_N φ y)
          (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (Z y)) -
        ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (E_glob i y))
          (manifoldSecondFundamentalForm I_M I_N φ y (Z y) (E_glob i y))) x (U x) =
      inner ℝ (extrinsicRicciOp I_M I_N φ x (covM Y x (U x))) (Z x) +
        inner ℝ (extrinsicRicciOp I_M I_N φ x (Y x)) (covM Z x (U x)) := by
    have hII_YZ := hII_glob Y Z hY_s hZ_s
    have hII_YE (i) := hII_glob Y (E_glob i) hY_s (hE_glob i)
    have hII_ZE (i) := hII_glob Z (E_glob i) hZ_s (hE_glob i)
    have hS1 : ContMDiff I_M 𝓘(ℝ) ∞
        (fun y ↦ (Module.finrank ℝ E_M : ℝ) * inner ℝ (meanCurvatureVector I_M I_N φ y)
          (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (Z y))) :=
      contMDiff_const.mul (contMDiffOn_univ.mp (contMDiffOn_inner_pullback_sff φ
        hH_smooth.contMDiffOn hII_YZ.contMDiffOn))
    have hS2_term (i) : ContMDiff I_M 𝓘(ℝ) ∞
        (fun y ↦ inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (E_glob i y))
          (manifoldSecondFundamentalForm I_M I_N φ y (Z y) (E_glob i y))) :=
      contMDiffOn_univ.mp (contMDiffOn_inner_pullback_sff φ
        (hII_YE i).contMDiffOn (hII_ZE i).contMDiffOn)
    have hS2 : ContMDiff I_M 𝓘(ℝ) ∞
        (fun y ↦ ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (E_glob i y))
          (manifoldSecondFundamentalForm I_M I_N φ y (Z y) (E_glob i y))) :=
      ContMDiff.sum fun i _ ↦ hS2_term i
    rw [mvfderiv_fun_sub (hS1.mdifferentiable (by simp) x) (hS2.mdifferentiable (by simp) x),
      sub_apply]
    have hm1 : mvfderiv I_M
        (fun y ↦ (Module.finrank ℝ E_M : ℝ) * inner ℝ (meanCurvatureVector I_M I_N φ y)
          (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (Z y))) x (U x) =
        (Module.finrank ℝ E_M : ℝ) *
          (inner ℝ (meanCurvatureVector I_M I_N φ x)
              (manifoldSecondFundamentalForm I_M I_N φ x (covM Y x (U x)) (Z x)) +
            inner ℝ (meanCurvatureVector I_M I_N φ x)
              (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (covM Z x (U x)))) := by
      have hi1 := contMDiffOn_univ.mp (contMDiffOn_inner_pullback_sff φ
        hH_smooth.contMDiffOn hII_YZ.contMDiffOn)
      have hsm :
          (fun y ↦ (Module.finrank ℝ E_M : ℝ) * inner ℝ (meanCurvatureVector I_M I_N φ y)
            (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (Z y))) =
            fun y ↦ (Module.finrank ℝ E_M : ℝ) • inner ℝ (meanCurvatureVector I_M I_N φ y)
              (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (Z y)) := rfl
      rw [hsm, mvfderiv_const_smul (hi1.mdifferentiable (by simp) x) (Module.finrank ℝ E_M : ℝ),
        smul_apply, smul_eq_mul,
        mvfderiv_inner_pullback_normal hφ hH_smooth hII_YZ
          (Filter.Eventually.of_forall fun y ↦ by
            rw [meanCurvatureVector_def]
            exact Submodule.smul_mem _ _ (tensionField_mem_orthogonal (hφ.of_le (by simp)) y))
          (Filter.Eventually.of_forall fun y ↦ manifoldSecondFundamentalForm_mem_orthogonal φ y _ _)
          (U x),
        hH_norm_cov, inner_zero_left, zero_add, hpar_apply Y Z hY_s hZ_s, inner_add_right]
    have hm2 : mvfderiv I_M
        (fun y ↦ ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (E_glob i y))
          (manifoldSecondFundamentalForm I_M I_N φ y (Z y) (E_glob i y))) x (U x) =
        ∑ i, (inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (covM Y x (U x)) (E_glob i x))
            (manifoldSecondFundamentalForm I_M I_N φ x (Z x) (E_glob i x)) +
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (E_glob i x))
            (manifoldSecondFundamentalForm I_M I_N φ x (covM Z x (U x)) (E_glob i x))) := by
      rw [mvfderiv_fun_sum fun i _ ↦ (hS2_term i).mdifferentiable (by simp) x, sum_apply]
      have hterm (i) : mvfderiv I_M
          (fun y ↦ inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y (Y y) (E_glob i y))
            (manifoldSecondFundamentalForm I_M I_N φ y (Z y) (E_glob i y))) x (U x) =
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (covM Y x (U x)) (E_glob i x))
            (manifoldSecondFundamentalForm I_M I_N φ x (Z x) (E_glob i x)) +
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (E_glob i x))
            (manifoldSecondFundamentalForm I_M I_N φ x (covM Z x (U x)) (E_glob i x)) +
          (inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (covM (E_glob i) x (U x)))
            (manifoldSecondFundamentalForm I_M I_N φ x (Z x) (E_glob i x)) +
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (E_glob i x))
            (manifoldSecondFundamentalForm I_M I_N φ x (Z x) (covM (E_glob i) x (U x)))) := by
        rw [mvfderiv_inner_pullback_normal hφ (hII_YE i) (hII_ZE i)
          (Filter.Eventually.of_forall fun y ↦ manifoldSecondFundamentalForm_mem_orthogonal φ y _ _)
          (Filter.Eventually.of_forall fun y ↦ manifoldSecondFundamentalForm_mem_orthogonal φ y _ _)
          (U x),
          hpar_apply Y (E_glob i) hY_s (hE_glob i),
          hpar_apply Z (E_glob i) hZ_s (hE_glob i), inner_add_left, inner_add_right]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      suffices hcancel : ∑ i,
          (inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (covM (E_glob i) x (U x)))
            (manifoldSecondFundamentalForm I_M I_N φ x (Z x) (E_glob i x)) +
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (E_glob i x))
            (manifoldSecondFundamentalForm I_M I_N φ x (Z x) (covM (E_glob i) x (U x)))) = 0 by
        rw [add_eq_left, ← Finset.sum_add_distrib]
        exact hcancel
      have hφ2x : ContMDiffAt I_M I_N 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
      have hexp : ∀ i,
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (covM (E_glob i) x (U x)))
            (manifoldSecondFundamentalForm I_M I_N φ x (Z x) (E_glob i x)) +
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (E_glob i x))
            (manifoldSecondFundamentalForm I_M I_N φ x (Z x) (covM (E_glob i) x (U x))) =
          ∑ j, (c i j * inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (E_glob j x))
              (manifoldSecondFundamentalForm I_M I_N φ x (Z x) (E_glob i x)) +
            c i j * inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (E_glob i x))
              (manifoldSecondFundamentalForm I_M I_N φ x (Z x) (E_glob j x))) := by
        intro i
        rw [hc_expand i]
        have hbil (A : TangentSpace I_M x) :
            manifoldSecondFundamentalForm I_M I_N φ x A (∑ j, c i j • E_glob j x) =
              ∑ j, c i j • manifoldSecondFundamentalForm I_M I_N φ x A (E_glob j x) := by
          simp_rw [← manifoldSecondFundamentalFormBilin_apply hφ2x]
          simp only [map_sum, map_smul, manifoldSecondFundamentalFormBilin_apply]
        rw [hbil (Y x), hbil (Z x), sum_inner, inner_sum]
        simp only [real_inner_smul_left, real_inner_smul_right, ← Finset.sum_add_distrib]
      simp_rw [hexp, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j ↦ c i j * inner ℝ
          (manifoldSecondFundamentalForm I_M I_N φ x (Y x) (E_glob i x))
          (manifoldSecondFundamentalForm I_M I_N φ x (Z x) (E_glob j x)))]
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [show c j i = -c i j from eq_neg_of_add_eq_zero_right (hc_skew i j)]
      ring
    rw [hm1, hm2]
    have h1 := hnhds_basis.self_of_nhds
    let bx := eM.orthonormalBasis bM ⟨x, h1.2⟩
    have hEx (i) : E_glob i x = bx i := hE_val i h1.1 h1.2
    simp_rw [hEx]
    rw [inner_extrinsicRicciOp_eq_sum (φ.contMDiff.contMDiffAt.of_le (by simp)) bx (covM Y x (U x))
        (Z x),
      inner_extrinsicRicciOp_eq_sum (φ.contMDiff.contMDiffAt.of_le (by simp)) bx (Y x)
        (covM Z x (U x)),
      Finset.sum_add_distrib]
    ring
  rw [hrhs_ev.mvfderiv_eq] at hlhs
  rw [hr_deriv] at hlhs
  linarith

end SmoothExtrinsicAndParallel

/-! ### 4. Ricci–Gauss and scalar–Gauss identities in complex space forms -/

section SpaceFormRicciScalar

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

/-- **Ricci–Gauss identity** for any `C³` isometric immersion `φ : M → N` into a complex space
form `(N, J_N, c)`:
`Ric(X, Y) = (c / 4)((n - 1) ⟪X, Y⟫ - 3 ⟪P² X, Y⟫) + ⟪Q_h X, Y⟫`. -/
theorem ricciTensor_eq_of_isComplexSpaceForm
    {J_N : SmoothAlmostComplexStructure I_N N} {c : ℝ} {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N 3 φ) (hN : IsComplexSpaceForm J_N c)
    (x : M) (X Y : TangentSpace I_M x) :
    (leviCivitaConnection I_M M).ricciTensor x X Y =
      (c / 4) * (((Module.finrank ℝ E_M : ℝ) - 1) * inner ℝ X Y -
          3 * inner ℝ (tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X)) Y) +
        inner ℝ (extrinsicRicciOp I_M I_N φ x X) Y := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  have hφ2 : IsIsometricImmersion I_M I_N 2 φ := hφ.of_le (by norm_num)
  have hφ2x : ContMDiffAt I_M I_N 2 φ x := hφ2.contMDiff.contMDiffAt
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I_M x))) : ℝ) =
      (Module.finrank ℝ E_M : ℝ) := by
    rw [Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I_M) x]
  rw [(leviCivitaConnection I_M M).ricciTensor_eq_sum_inner x b X Y]
  have hterm (i) :
      inner ℝ (b i) ((leviCivitaConnection I_M M).curvatureTensor x (b i) X Y) =
        inner ℝ (kahlerModelCurvatureTensor c (J_N.almostComplexStructureAt (φ x))
            (mfderiv I_M I_N φ x (b i)) (mfderiv I_M I_N φ x X) (mfderiv I_M I_N φ x Y))
          (mfderiv I_M I_N φ x (b i)) +
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x X Y)
            (manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i)) -
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (b i) Y)
            (manifoldSecondFundamentalForm I_M I_N φ x X (b i)) := by
    rw [real_inner_comm _ (b i),
      inner_curvatureTensor_eq_ambient_add_secondFundamentalForm hφ x (b i) X Y (b i),
      hN.curvatureTensor_eq (φ x)]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum_H :
      ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x X Y)
          (manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i)) =
        (Module.finrank ℝ E_M : ℝ) *
          inner ℝ (meanCurvatureVector I_M I_N φ x)
            (manifoldSecondFundamentalForm I_M I_N φ x X Y) := by
    rw [← inner_sum, ← tensionField_eq_sum_secondFundamentalForm hφ2 x b, meanCurvatureVector_def,
      real_inner_comm]
    by_cases hn : Module.finrank ℝ E_M = 0
    · have h0 : tensionField I_M I_N φ x = 0 := by
        rw [tensionField_eq_sum_secondFundamentalForm hφ2 x b]
        have : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I_M x))) := by
          rw [TauCeti.finrank_tangentSpace (I := I_M) x, hn]; infer_instance
        exact Finset.sum_eq_zero fun i _ ↦ (IsEmpty.false i).elim
      simp [hn, h0]
    · rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]
  have hsum_sff :
      ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (b i) Y)
          (manifoldSecondFundamentalForm I_M I_N φ x X (b i)) =
        ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x X (b i))
          (manifoldSecondFundamentalForm I_M I_N φ x Y (b i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [manifoldSecondFundamentalForm_symm hφ2x (b i) Y, real_inner_comm]
  have hP_dot (u v : TangentSpace I_M x) :
      ∑ i, ⟪tangentialKahlerOp I_M J_N φ x u, b i⟫ * ⟪b i, tangentialKahlerOp I_M J_N φ x v⟫ =
        inner ℝ (tangentialKahlerOp I_M J_N φ x u) (tangentialKahlerOp I_M J_N φ x v) := by
    have h := congrArg (inner ℝ (tangentialKahlerOp I_M J_N φ x u))
      (b.sum_repr' (tangentialKahlerOp I_M J_N φ x v))
    rw [inner_sum] at h
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_smul_right, mul_comm]).trans h
  have hamb :
      ∑ i, inner ℝ (kahlerModelCurvatureTensor c (J_N.almostComplexStructureAt (φ x))
          (mfderiv I_M I_N φ x (b i)) (mfderiv I_M I_N φ x X) (mfderiv I_M I_N φ x Y))
          (mfderiv I_M I_N φ x (b i)) =
        (c / 4) * (((Module.finrank ℝ E_M : ℝ) - 1) * inner ℝ X Y -
          3 * inner ℝ (tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X)) Y) := by
    have hL (i) :
        inner ℝ (kahlerModelCurvatureTensor c (J_N.almostComplexStructureAt (φ x))
            (mfderiv I_M I_N φ x (b i)) (mfderiv I_M I_N φ x X) (mfderiv I_M I_N φ x Y))
            (mfderiv I_M I_N φ x (b i)) =
          (c / 4) * (inner ℝ X Y * inner ℝ (b i) (b i) -
            inner ℝ (b i) Y * inner ℝ X (b i) +
            inner ℝ (J_N (φ x) (mfderiv I_M I_N φ x X)) (mfderiv I_M I_N φ x Y) * 0 -
            (-inner ℝ (b i) (tangentialKahlerOp I_M J_N φ x Y)) *
              inner ℝ (tangentialKahlerOp I_M J_N φ x X) (b i) -
            2 * (-inner ℝ (b i) (tangentialKahlerOp I_M J_N φ x X)) *
              inner ℝ (tangentialKahlerOp I_M J_N φ x Y) (b i)) := by
      simp only [kahlerModelCurvatureTensor_def,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply, real_inner_smul_left,
        inner_sub_left, inner_add_left]
      rw [hφ.inner_mfderiv x X Y, hφ.inner_mfderiv x (b i) (b i),
        hφ.inner_mfderiv x (b i) Y, hφ.inner_mfderiv x X (b i),
        hN.1.1.inner_apply_self (φ x) (mfderiv I_M I_N φ x (b i)),
        hN.1.1.inner_apply_left (φ x) (mfderiv I_M I_N φ x (b i)) (mfderiv I_M I_N φ x Y),
        hN.1.1.inner_apply_left (φ x) (mfderiv I_M I_N φ x (b i)) (mfderiv I_M I_N φ x X),
        ← inner_tangentialKahlerOp_right J_N φ x (b i) Y,
        ← inner_tangentialKahlerOp_right J_N φ x (b i) X,
        ← inner_tangentialKahlerOp_left J_N φ x X (b i),
        ← inner_tangentialKahlerOp_left J_N φ x Y (b i)]
    simp_rw [hL, ← Finset.mul_sum, mul_zero, add_zero]
    congr 1
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
    have h1 : ∑ i, inner ℝ (b i) (b i) = (Module.finrank ℝ E_M : ℝ) := by
      simp only [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    have h2 : ∑ i, inner ℝ (b i) Y * inner ℝ X (b i) = inner ℝ X Y := by
      have h := congrArg (inner ℝ X) (b.sum_repr' Y)
      rw [inner_sum] at h
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, mul_comm]).trans h
    have h3 : ∑ i, (-inner ℝ (b i) (tangentialKahlerOp I_M J_N φ x Y)) *
        inner ℝ (tangentialKahlerOp I_M J_N φ x X) (b i) =
        -inner ℝ (tangentialKahlerOp I_M J_N φ x X) (tangentialKahlerOp I_M J_N φ x Y) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, mul_comm (inner ℝ (b _) _)]
      exact congrArg Neg.neg (hP_dot X Y)
    have h4 : ∑ i, (-inner ℝ (b i) (tangentialKahlerOp I_M J_N φ x X)) *
        inner ℝ (tangentialKahlerOp I_M J_N φ x Y) (b i) =
        -inner ℝ (tangentialKahlerOp I_M J_N φ x X) (tangentialKahlerOp I_M J_N φ x Y) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib]
      refine congrArg Neg.neg ((Finset.sum_congr rfl fun i _ ↦ ?_).trans (hP_dot X Y))
      rw [real_inner_comm (b i), real_inner_comm _ (b i)]
    rw [h1, h2, h3, h4, inner_tangentialKahlerOp_sq hN.1.1 φ x X Y]
    ring
  rw [hamb, hsum_H, hsum_sff, add_sub_assoc, ← inner_extrinsicRicciOp_eq_sum hφ2x b X Y]

/-- **Scalar–Gauss identity** for any `C³` isometric immersion `φ : M → N` into a complex space
form `(N, J_N, c)`:
`Scal = c n (n - 1) / 4 + (3c / 4) ‖P‖² + n² ‖H‖² - ‖h‖²`. -/
theorem scalarCurvature_eq_of_isComplexSpaceForm
    {J_N : SmoothAlmostComplexStructure I_N N} {c : ℝ} {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N 3 φ) (hN : IsComplexSpaceForm J_N c) (x : M) :
    (leviCivitaConnection I_M M).scalarCurvature x =
      c * (Module.finrank ℝ E_M : ℝ) * ((Module.finrank ℝ E_M : ℝ) - 1) / 4 +
        3 * c / 4 * tangentialKahlerSqNorm I_M J_N φ x +
        (Module.finrank ℝ E_M : ℝ) ^ 2 * ‖meanCurvatureVector I_M I_N φ x‖ ^ 2 -
        secondFundamentalFormNormSq I_M I_N φ x := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  have hφ2 : IsIsometricImmersion I_M I_N 2 φ := hφ.of_le (by norm_num)
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  rw [(leviCivitaConnection I_M M).scalarCurvature_eq_sum x b]
  simp_rw [ricciTensor_eq_of_isComplexSpaceForm hφ hN x (b _) (b _), Finset.sum_add_distrib]
  have hP :
      ∑ i, (c / 4) * (((Module.finrank ℝ E_M : ℝ) - 1) * inner ℝ (b i) (b i) -
          3 * inner ℝ (tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x (b i)))
            (b i)) =
        c * (Module.finrank ℝ E_M : ℝ) * ((Module.finrank ℝ E_M : ℝ) - 1) / 4 +
          3 * c / 4 * tangentialKahlerSqNorm I_M J_N φ x := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ i, inner ℝ (b i) (b i) = (Module.finrank ℝ E_M : ℝ) := by
      simp only [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin,
        TauCeti.finrank_tangentSpace (I := I_M) x]
    have h2 :
        ∑ i, inner ℝ (tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x (b i)))
            (b i) =
          -tangentialKahlerSqNorm I_M J_N φ x := by
      have htr := trace_tangentialKahlerOp_sq (I_M := I_M) hN.1.1 φ x
      rw [LinearMap.trace_eq_sum_inner _ b] at htr
      simp_rw [real_inner_comm _ (b _), ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply] at htr
      exact htr
    rw [h1, h2]
    ring
  have hQ :
      ∑ i, inner ℝ (extrinsicRicciOp I_M I_N φ x (b i)) (b i) =
        (Module.finrank ℝ E_M : ℝ) ^ 2 * ‖meanCurvatureVector I_M I_N φ x‖ ^ 2 -
          secondFundamentalFormNormSq I_M I_N φ x := by
    have htr := trace_extrinsicRicciOp hφ2 x
    rw [LinearMap.trace_eq_sum_inner _ b] at htr
    simp_rw [real_inner_comm _ (b _), ContinuousLinearMap.coe_coe] at htr
    exact htr
  rw [hP, hQ]
  ring

end SpaceFormRicciScalar

end PaperLib.KahlerSubmanifold
