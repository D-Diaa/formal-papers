module

public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.MinimalEllipsoid.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real

import PaperLib.Geometry.AffineIsoperimetric.BlaschkeSantalo
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Basic Theory of Full-Dimensional Ellipsoids, John Ellipsoids, and Löwner Ellipsoids

Canonical symmetric-positive-definite representation of full-dimensional ellipsoids in
`EuclideanSpace ℝ (Fin n)`, strict log-determinant concavity on symmetric positive definite
operators, and basic theory of maximal-volume inscribed (John) ellipsoids and minimal-volume
circumscribed (Löwner) ellipsoids of convex bodies.

## Main declarations

- **Full-dimensional ellipsoids**: `ConvexBody.Ellipsoid`, `ConvexBody.Ellipsoid.toSet`,
  `ConvexBody.Ellipsoid.linearEquiv`, `ConvexBody.Ellipsoid.affineEquiv`,
  `ConvexBody.Ellipsoid.toConvexBody`, `ConvexBody.Ellipsoid.unitBall`,
  `ConvexBody.Ellipsoid.ball`, `ConvexBody.Ellipsoid.det_pos`,
  `ConvexBody.Ellipsoid.volume_toSet`, `ConvexBody.Ellipsoid.volumeReal_toSet`,
  `ConvexBody.Ellipsoid.isEllipsoid_toSet`, `ConvexBody.Ellipsoid.ofAffineEquiv`,
  `ConvexBody.Ellipsoid.toSet_injective`, `ConvexBody.Ellipsoid.toConvexBody_injective`,
  `ConvexBody.Ellipsoid.mapAffine`, `ConvexBody.Ellipsoid.neg`, `ConvexBody.Ellipsoid.polar`,
  `ConvexBody.Ellipsoid.toConvexBody_polar`, `ConvexBody.Ellipsoid.polar_polar`,
  `ConvexBody.Ellipsoid.volumeReal_mul_volumeReal_polar`.
- **Strict log-det concavity**: `ConvexBody.Ellipsoid.log_det_midpoint_ge`,
  `ConvexBody.Ellipsoid.log_det_midpoint_gt`.
- **Affine maps of convex bodies**: `ConvexBody.mapAffine`, `ConvexBody.coe_mapAffine`,
  `ConvexBody.mem_mapAffine_iff`.
- **John and Löwner ellipsoids**: `ConvexBody.IsJohnEllipsoid`,
  `ConvexBody.IsLownerEllipsoid`, `ConvexBody.isJohnEllipsoid_iff_convex_isJohnEllipsoid`,
  `ConvexBody.isLownerEllipsoid_iff_convex_isMinimalEllipsoid`,
  `ConvexBody.exists_isJohnEllipsoid`, `ConvexBody.IsJohnEllipsoid.unique`,
  `ConvexBody.existsUnique_isJohnEllipsoid`, `ConvexBody.exists_isLownerEllipsoid`,
  `ConvexBody.IsLownerEllipsoid.unique`, `ConvexBody.existsUnique_isLownerEllipsoid`,
  `ConvexBody.isJohnEllipsoid_mapAffine_iff`, `ConvexBody.IsJohnEllipsoid.mapAffine`,
  `ConvexBody.isLownerEllipsoid_mapAffine_iff`, `ConvexBody.IsLownerEllipsoid.mapAffine`,
  `ConvexBody.IsJohnEllipsoid.center_eq_zero_of_isOriginSymmetric`,
  `ConvexBody.IsLownerEllipsoid.center_eq_zero_of_isOriginSymmetric`,
  `ConvexBody.isJohnEllipsoid_iff_isLownerEllipsoid_polarBody`,
  `ConvexBody.isLownerEllipsoid_iff_isJohnEllipsoid_polarBody`.
- **Witnesses and non-examples**: `ConvexBody.isJohnEllipsoid_unitBall`,
  `ConvexBody.isLownerEllipsoid_unitBall`, `ConvexBody.Ellipsoid.isJohnEllipsoid_self`,
  `ConvexBody.Ellipsoid.isLownerEllipsoid_self`, `ConvexBody.Ellipsoid.diagTwoThree`,
  `ConvexBody.Ellipsoid.det_diagTwoThree`, `ConvexBody.isJohnEllipsoid_diagTwoThree`,
  `ConvexBody.isLownerEllipsoid_diagTwoThree`,
  `ConvexBody.not_isJohnEllipsoid_closedBall_two_unitBall`.

All results are proved under standard Lean axioms.
-/

public section

open InnerProductSpace MeasureTheory Metric Module Set
open scoped InnerProductSpace Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Private spectral helpers for symmetric positive definite operators -/

section SpectralHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem spd_injective {A : E →ₗ[ℝ] E} (hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ) :
    Function.Injective A := by
  refine (injective_iff_map_eq_zero A).2 fun x hx ↦ ?_
  by_contra hne
  have hpos := hA_pos x hne
  rw [hx, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

private noncomputable def spdDiagOp {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)
    (μ : Fin m → ℝ) : E →ₗ[ℝ] E :=
  ∑ i, μ i • ((rankOne ℝ (b i) (b i) : E →L[ℝ] E) : E →ₗ[ℝ] E)

private theorem spdDiagOp_apply_basis {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)
    (μ : Fin m → ℝ) (j : Fin m) : spdDiagOp b μ (b j) = μ j • b j := by
  simp only [spdDiagOp, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    rankOne_apply]
  rw [Finset.sum_eq_single j]
  · simp [b.orthonormal.1 j]
  · intro i _ hij; simp [b.orthonormal.2 hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private theorem spdDiagOp_isSymmetric {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)
    (μ : Fin m → ℝ) : (spdDiagOp b μ).IsSymmetric := by
  refine LinearMap.isSymmetric_sum _ fun i _ x y ↦ ?_
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, rankOne_apply,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm (b i) x]
  ring

private theorem spdDiagOp_posDef {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)
    (μ : Fin m → ℝ) (hμ : ∀ i, 0 < μ i) :
    ∀ x : E, x ≠ 0 → 0 < ⟪x, spdDiagOp b μ x⟫_ℝ := by
  intro x hx
  have hinner : ⟪x, spdDiagOp b μ x⟫_ℝ = ∑ i, μ i * ⟪b i, x⟫_ℝ ^ 2 := by
    simp only [spdDiagOp, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      rankOne_apply, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm x (b i)]; ring
  rw [hinner]
  have hne : ∃ i, ⟪b i, x⟫_ℝ ≠ 0 := by
    by_contra hall; push Not at hall; apply hx
    exact (b.sum_repr' x).symm.trans (Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_smul])
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hμ i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hμ i₀) (sq_pos_of_ne_zero hi₀)⟩

variable [FiniteDimensional ℝ E]

private noncomputable def spdLinearEquiv {A : E →ₗ[ℝ] E}
    (hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofInjectiveEndo A (spd_injective hA_pos)

private theorem spd_symm_isSymmetric {A : E →ₗ[ℝ] E} (hA_symm : A.IsSymmetric)
    (hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ) :
    (spdLinearEquiv hA_pos).symm.toLinearMap.IsSymmetric := by
  intro x y
  set e := spdLinearEquiv hA_pos
  have he : ∀ z, A (e.symm z) = z := fun z ↦ e.apply_symm_apply z
  calc ⟪e.symm x, y⟫_ℝ = ⟪e.symm x, A (e.symm y)⟫_ℝ := by rw [he y]
    _ = ⟪A (e.symm x), e.symm y⟫_ℝ := (hA_symm (e.symm x) (e.symm y)).symm
    _ = ⟪x, e.symm y⟫_ℝ := by rw [he x]

private theorem spd_symm_posDef {A : E →ₗ[ℝ] E} (hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ) :
    ∀ x : E, x ≠ 0 → 0 < ⟪x, (spdLinearEquiv hA_pos).symm.toLinearMap x⟫_ℝ := by
  intro x hx
  set e := spdLinearEquiv hA_pos
  have hy : e.symm x ≠ 0 := fun h0 ↦ hx (by simpa [e] using congrArg e h0)
  have hpos := hA_pos (e.symm x) hy
  have he : A (e.symm x) = x := e.apply_symm_apply x
  rwa [he, real_inner_comm] at hpos

private theorem spd_eigenvalue_pos {A : E →ₗ[ℝ] E} (hA_symm : A.IsSymmetric)
    (hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ) (i : Fin (finrank ℝ E)) :
    0 < hA_symm.eigenvalues rfl i := by
  set b := hA_symm.eigenvectorBasis rfl
  have hne : (b i : E) ≠ 0 := fun h0 ↦ by
    have hnorm := b.orthonormal.1 i; rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hpos := hA_pos (b i) hne
  have hAb : A (b i) = hA_symm.eigenvalues rfl i • b i := hA_symm.apply_eigenvectorBasis rfl i
  rwa [hAb, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    at hpos

private theorem spd_det_eq_prod_eigenvalues {A : E →ₗ[ℝ] E} (hA_symm : A.IsSymmetric) :
    LinearMap.det A = ∏ i, hA_symm.eigenvalues rfl i := by
  set b := hA_symm.eigenvectorBasis rfl
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis A =
      Matrix.diagonal (hA_symm.eigenvalues rfl) := by
    ext i j
    have hAb : A (b j) = hA_symm.eigenvalues rfl j • b j := hA_symm.apply_eigenvectorBasis rfl j
    by_cases hij : i = j
    · subst hij; simp [LinearMap.toMatrix_apply, hAb]
    · simp [hij, LinearMap.toMatrix_apply, hAb]
  rw [hmat, Matrix.det_diagonal]

private theorem spd_det_pos {A : E →ₗ[ℝ] E} (hA_symm : A.IsSymmetric)
    (hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ) : 0 < LinearMap.det A := by
  rw [spd_det_eq_prod_eigenvalues hA_symm]
  exact Finset.prod_pos fun i _ ↦ spd_eigenvalue_pos hA_symm hA_pos i

private noncomputable def spdSqrt {A : E →ₗ[ℝ] E} (hA_symm : A.IsSymmetric) : E →ₗ[ℝ] E :=
  spdDiagOp (hA_symm.eigenvectorBasis rfl) (fun i ↦ √(hA_symm.eigenvalues rfl i))

private theorem spdSqrt_isSymmetric {A : E →ₗ[ℝ] E} (hA_symm : A.IsSymmetric) :
    (spdSqrt hA_symm).IsSymmetric := spdDiagOp_isSymmetric _ _

private theorem spdSqrt_posDef {A : E →ₗ[ℝ] E} (hA_symm : A.IsSymmetric)
    (hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ) :
    ∀ x : E, x ≠ 0 → 0 < ⟪x, spdSqrt hA_symm x⟫_ℝ :=
  spdDiagOp_posDef _ _ fun i ↦ Real.sqrt_pos.2 (spd_eigenvalue_pos hA_symm hA_pos i)

private theorem spdSqrt_comp_self {A : E →ₗ[ℝ] E} (hA_symm : A.IsSymmetric)
    (hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ) : spdSqrt hA_symm ∘ₗ spdSqrt hA_symm = A := by
  refine (hA_symm.eigenvectorBasis rfl).toBasis.ext fun j ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, OrthonormalBasis.coe_toBasis]
  rw [spdSqrt, spdDiagOp_apply_basis, map_smul, spdDiagOp_apply_basis, smul_smul,
    Real.mul_self_sqrt (spd_eigenvalue_pos hA_symm hA_pos j).le,
    hA_symm.apply_eigenvectorBasis rfl j]
  rfl

private theorem spd_eq_of_sq_eq {P₁ P₂ : E →ₗ[ℝ] E}
    (hP₁_symm : P₁.IsSymmetric) (hP₁_pos : ∀ x ≠ 0, 0 < ⟪x, P₁ x⟫_ℝ)
    (hP₂_symm : P₂.IsSymmetric) (hP₂_pos : ∀ x ≠ 0, 0 < ⟪x, P₂ x⟫_ℝ)
    (hsq : P₁ ∘ₗ P₁ = P₂ ∘ₗ P₂) : P₁ = P₂ := by
  set b := hP₂_symm.eigenvectorBasis rfl
  set μ := hP₂_symm.eigenvalues rfl
  set c := hP₁_symm.eigenvectorBasis rfl
  set ν := hP₁_symm.eigenvalues rfl
  refine b.toBasis.ext fun i ↦ c.repr.injective ?_
  ext j
  have hbi : P₂ (b i) = μ i • b i := hP₂_symm.apply_eigenvectorBasis rfl i
  have hcj : P₁ (c j) = ν j • c j := hP₁_symm.apply_eigenvectorBasis rfl j
  have hμi : 0 < μ i := spd_eigenvalue_pos hP₂_symm hP₂_pos i
  have hνj : 0 < ν j := spd_eigenvalue_pos hP₁_symm hP₁_pos j
  have heq_sq : ⟪c j, (P₁ ∘ₗ P₁) (b i)⟫_ℝ = ⟪c j, (P₂ ∘ₗ P₂) (b i)⟫_ℝ := by rw [hsq]
  have hlhs : ⟪c j, (P₁ ∘ₗ P₁) (b i)⟫_ℝ = ν j ^ 2 * ⟪c j, b i⟫_ℝ := by
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [← hP₁_symm (c j) (P₁ (b i)), hcj, inner_smul_left, RCLike.conj_to_real,
      ← hP₁_symm (c j) (b i), hcj, inner_smul_left, RCLike.conj_to_real]; ring
  have hrhs : ⟪c j, (P₂ ∘ₗ P₂) (b i)⟫_ℝ = μ i ^ 2 * ⟪c j, b i⟫_ℝ := by
    simp only [LinearMap.coe_comp, Function.comp_apply, hbi, map_smul, inner_smul_right]; ring
  rw [hlhs, hrhs] at heq_sq
  have hprod : (ν j - μ i) * (ν j + μ i) * ⟪c j, b i⟫_ℝ = 0 := by nlinarith
  have hlin : (ν j - μ i) * ⟪c j, b i⟫_ℝ = 0 := by
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp h1 with hsub | hsum
      · simp [hsub]
      · linarith
    · simp [h2]
  simp only [OrthonormalBasis.coe_toBasis, c.repr_apply_apply]
  rw [← hP₁_symm (c j) (b i), hcj, inner_smul_left, RCLike.conj_to_real, hbi, inner_smul_right]
  linarith

private theorem linearMap_det_adjoint (T : E →ₗ[ℝ] E) :
    LinearMap.det T.adjoint = LinearMap.det T := by
  let b := stdOrthonormalBasis ℝ E
  rw [← LinearMap.det_toMatrix b.toBasis T.adjoint, ← LinearMap.det_toMatrix b.toBasis T]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis T.adjoint =
      (LinearMap.toMatrix b.toBasis b.toBasis T)ᵀ := by
    ext i j
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_toBasis]
    rw [T.adjoint_inner_right, real_inner_comm]
  rw [hmat, Matrix.det_transpose]

private theorem comp_adjoint_isSymmetric (T : E ≃ₗ[ℝ] E) :
    (T.toLinearMap ∘ₗ T.toLinearMap.adjoint).IsSymmetric := fun x y ↦ by
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [← T.toLinearMap.adjoint_inner_right, T.toLinearMap.adjoint_inner_left]

private theorem comp_adjoint_posDef (T : E ≃ₗ[ℝ] E) :
    ∀ x ≠ 0, 0 < ⟪x, (T.toLinearMap ∘ₗ T.toLinearMap.adjoint) x⟫_ℝ := by
  have hadj_inj : Function.Injective T.toLinearMap.adjoint := fun x y hxy ↦ by
    have hsub : T.toLinearMap.adjoint (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    refine sub_eq_zero.1 ?_
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    have h0 : ⟪T.toLinearMap.adjoint (x - y), T.symm (x - y)⟫_ℝ = 0 := by
      rw [hsub, inner_zero_left]
    rwa [T.toLinearMap.adjoint_inner_left,
      show T.toLinearMap (T.symm (x - y)) = x - y from T.apply_symm_apply _] at h0
  intro x hx
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [← T.toLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (by simpa using hadj_inj.ne hx)

private theorem image_closedBall_eq_of_spd_sq {T P : E →ₗ[ℝ] E}
    (hP_symm : P.IsSymmetric) (hP_pos : ∀ x ≠ 0, 0 < ⟪x, P x⟫_ℝ)
    (hsq : P ∘ₗ P = T ∘ₗ T.adjoint) :
    T '' Metric.closedBall (0 : E) 1 = P '' Metric.closedBall (0 : E) 1 := by
  set Peq := spdLinearEquiv hP_pos
  set Pinv : E →ₗ[ℝ] E := Peq.symm.toLinearMap
  have hP_Pinv : ∀ y, P (Pinv y) = y := fun y ↦ Peq.apply_symm_apply y
  have hPinv_symm : Pinv.IsSymmetric := spd_symm_isSymmetric hP_symm hP_pos
  let U : E →ₗ[ℝ] E := T.adjoint ∘ₗ Pinv
  have hU_norm (y : E) : ‖U y‖ = ‖y‖ := by
    have hsq' : ‖U y‖ ^ 2 = ‖y‖ ^ 2 := by
      calc ‖U y‖ ^ 2 = ⟪T.adjoint (Pinv y), T.adjoint (Pinv y)⟫_ℝ := by
            rw [real_inner_self_eq_norm_sq]; rfl
        _ = ⟪Pinv y, (T ∘ₗ T.adjoint) (Pinv y)⟫_ℝ := by
            rw [real_inner_comm, T.adjoint_inner_right, real_inner_comm]; rfl
        _ = ⟪Pinv y, P (P (Pinv y))⟫_ℝ := by
            have := LinearMap.congr_fun hsq (Pinv y)
            simpa using congrArg (fun z ↦ ⟪Pinv y, z⟫_ℝ) this.symm
        _ = ⟪Pinv y, P y⟫_ℝ := by rw [hP_Pinv y]
        _ = ⟪P (Pinv y), y⟫_ℝ := (hP_symm (Pinv y) y).symm
        _ = ⟪y, y⟫_ℝ := by rw [hP_Pinv y]
        _ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq'
  have hU_inj : Function.Injective U :=
    (injective_iff_map_eq_zero U).2 fun y hy ↦ by
      have h := hU_norm y; rw [hy, norm_zero] at h; exact norm_eq_zero.1 h.symm
  let Uiso : E ≃ₗᵢ[ℝ] E := { LinearEquiv.ofInjectiveEndo U hU_inj with norm_map' := hU_norm }
  let V : E ≃ₗᵢ[ℝ] E := Uiso.symm
  have hV_eq (x : E) : V x = Pinv (T x) := by
    refine ext_inner_right ℝ fun y ↦ ?_
    calc ⟪V x, y⟫_ℝ = ⟪x, V.symm y⟫_ℝ := V.inner_map_eq_flip x y
      _ = ⟪x, T.adjoint (Pinv y)⟫_ℝ := rfl
      _ = ⟪T x, Pinv y⟫_ℝ := T.adjoint_inner_right x (Pinv y)
      _ = ⟪Pinv (T x), y⟫_ℝ := (hPinv_symm (T x) y).symm
  have hTV (x : E) : T x = P (V x) := by rw [hV_eq, hP_Pinv]
  have hV_ball : V '' Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : E) 1 := by
    ext y
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hy ↦ ⟨V.symm y, ?_, V.apply_symm_apply y⟩⟩
    · rw [← hzy, mem_closedBall_zero_iff, V.norm_map]; exact mem_closedBall_zero_iff.1 hz
    · simpa [V.symm.norm_map] using hy
  have hT_comp : T '' Metric.closedBall (0 : E) 1 = (P ∘ V) '' Metric.closedBall (0 : E) 1 := by
    congr 1; exact funext hTV
  rw [hT_comp, image_comp, hV_ball]

end SpectralHelpers

/-! ### Full-dimensional ellipsoids (`ConvexBody.Ellipsoid`) -/

section EllipsoidDefs

/-- A full-dimensional ellipsoid in `EuclideanSpace ℝ (Fin n)`, canonically parameterized by its
center and its unique symmetric positive definite linear map sending the unit ball onto the
centered ellipsoid. -/
@[ext]
structure Ellipsoid (n : ℕ) where
  /-- The center of the ellipsoid. -/
  center : EuclideanSpace ℝ (Fin n)
  /-- The symmetric positive definite shaping operator. -/
  linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)
  /-- Symmetry of the shaping operator with respect to the Euclidean inner product. -/
  isSymmetric : linear.IsSymmetric
  /-- Positive definiteness of the shaping operator. -/
  posDef : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < ⟪x, linear x⟫_ℝ

variable {n : ℕ}

/-- The underlying set of a full-dimensional ellipsoid: the image of the closed unit ball under
`x ↦ ℰ.center + ℰ.linear x`. -/
noncomputable def Ellipsoid.toSet (ℰ : Ellipsoid n) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun x ↦ ℰ.center + ℰ.linear x) '' Metric.closedBall 0 1

/-- Definitional equality for `ConvexBody.Ellipsoid.toSet`. -/
theorem Ellipsoid.toSet_def (ℰ : Ellipsoid n) :
    ℰ.toSet = (fun x ↦ ℰ.center + ℰ.linear x) '' Metric.closedBall 0 1 := by rfl

/-- Membership characterization for `ConvexBody.Ellipsoid.toSet`. -/
theorem Ellipsoid.mem_toSet_iff {ℰ : Ellipsoid n} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ ℰ.toSet ↔ ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ℰ.center + ℰ.linear x = y := by rfl

/-- The linear equivalence associated to the symmetric positive definite operator `ℰ.linear`. -/
noncomputable def Ellipsoid.linearEquiv (ℰ : Ellipsoid n) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  spdLinearEquiv ℰ.posDef

@[simp]
theorem Ellipsoid.coe_linearEquiv (ℰ : Ellipsoid n) :
    (ℰ.linearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = ℰ.linear := by
  rfl

@[simp]
theorem Ellipsoid.linearEquiv_apply (ℰ : Ellipsoid n) (x : EuclideanSpace ℝ (Fin n)) :
    ℰ.linearEquiv x = ℰ.linear x := by rfl

/-- The affine equivalence `x ↦ ℰ.linear x + ℰ.center` mapping the unit ball onto `ℰ.toSet`. -/
noncomputable def Ellipsoid.affineEquiv (ℰ : Ellipsoid n) :
    EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ℰ.linearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) ℰ.center)

@[simp]
theorem Ellipsoid.affineEquiv_apply (ℰ : Ellipsoid n) (x : EuclideanSpace ℝ (Fin n)) :
    ℰ.affineEquiv x = ℰ.center + ℰ.linear x := by
  simp [Ellipsoid.affineEquiv]

@[simp]
theorem Ellipsoid.affineEquiv_linear (ℰ : Ellipsoid n) :
    ℰ.affineEquiv.linear = ℰ.linearEquiv :=
  LinearEquiv.ext fun x ↦ by
    change (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) ℰ.center).linear
      (ℰ.linearEquiv.toAffineEquiv.linear x) = ℰ.linearEquiv x
    simp; rfl

theorem Ellipsoid.affineEquiv_image_closedBall (ℰ : Ellipsoid n) :
    ℰ.affineEquiv '' Metric.closedBall 0 1 = ℰ.toSet := by
  rw [Ellipsoid.toSet_def]
  exact congrArg (· '' Metric.closedBall 0 1) (funext ℰ.affineEquiv_apply)

/-- Every `Ellipsoid n` has underlying set satisfying `Convex.IsEllipsoid`. -/
theorem Ellipsoid.isEllipsoid_toSet (ℰ : Ellipsoid n) : Convex.IsEllipsoid ℰ.toSet :=
  Convex.isEllipsoid_iff.2 ⟨ℰ.affineEquiv, ℰ.affineEquiv_image_closedBall.symm⟩

/-- View a full-dimensional ellipsoid as a `ConvexBody`. -/
noncomputable def Ellipsoid.toConvexBody (ℰ : Ellipsoid n) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  ⟨ℰ.toSet, ℰ.isEllipsoid_toSet.convex, ℰ.isEllipsoid_toSet.isConvexBody.isCompact,
    ℰ.isEllipsoid_toSet.nonempty⟩

/-- Definitional equality for `ConvexBody.Ellipsoid.toConvexBody`. -/
theorem Ellipsoid.toConvexBody_def (ℰ : Ellipsoid n) :
    ℰ.toConvexBody = ⟨ℰ.toSet, ℰ.isEllipsoid_toSet.convex,
      ℰ.isEllipsoid_toSet.isConvexBody.isCompact, ℰ.isEllipsoid_toSet.nonempty⟩ := by rfl

/-- The underlying set of `ℰ.toConvexBody` is `ℰ.toSet`. -/
@[simp, grind =]
theorem Ellipsoid.coe_toConvexBody (ℰ : Ellipsoid n) :
    (ℰ.toConvexBody : Set (EuclideanSpace ℝ (Fin n))) = ℰ.toSet := by rfl

/-- Membership characterization for `ℰ.toConvexBody`. -/
@[simp, grind =]
theorem Ellipsoid.mem_toConvexBody_iff {ℰ : Ellipsoid n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ℰ.toConvexBody ↔ x ∈ ℰ.toSet := by rfl

/-- The closed Euclidean unit ball as an `Ellipsoid n`. -/
def Ellipsoid.unitBall (n : ℕ) : Ellipsoid n where
  center := 0
  linear := LinearMap.id
  isSymmetric := fun _ _ ↦ rfl
  posDef := fun x hx ↦ by
    simp only [LinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx)

@[simp]
theorem Ellipsoid.center_unitBall (n : ℕ) : (Ellipsoid.unitBall n).center = 0 := by rfl

@[simp]
theorem Ellipsoid.linear_unitBall (n : ℕ) : (Ellipsoid.unitBall n).linear = LinearMap.id := by rfl

@[simp]
theorem Ellipsoid.toSet_unitBall (n : ℕ) :
    (Ellipsoid.unitBall n).toSet = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  simp [Ellipsoid.toSet_def]

@[simp]
theorem Ellipsoid.toConvexBody_unitBall (n : ℕ) :
    (Ellipsoid.unitBall n).toConvexBody =
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one := by
  ext x; simp [coe_closedBall]

/-- The closed Euclidean ball of center `c` and positive radius `r` as an `Ellipsoid n`. -/
def Ellipsoid.ball (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) : Ellipsoid n where
  center := c
  linear := r • LinearMap.id
  isSymmetric := fun x y ↦ by simp [inner_smul_left, inner_smul_right]
  posDef := fun x hx ↦ by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact mul_pos hr (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx))

@[simp]
theorem Ellipsoid.center_ball (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (Ellipsoid.ball c hr).center = c := by rfl

@[simp]
theorem Ellipsoid.linear_ball (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (Ellipsoid.ball c hr).linear = r • LinearMap.id := by rfl

@[simp]
theorem Ellipsoid.toSet_ball (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (Ellipsoid.ball c hr).toSet = Metric.closedBall c r := by
  ext y
  simp only [Ellipsoid.mem_toSet_iff, Ellipsoid.center_ball, Ellipsoid.linear_ball,
    LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    nlinarith
  · intro hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    refine ⟨r⁻¹ • (y - c), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
        inv_mul_le_one₀ hr]
      exact hy
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- The determinant of the shaping operator of an ellipsoid is strictly positive. -/
theorem Ellipsoid.det_pos (ℰ : Ellipsoid n) : 0 < LinearMap.det ℰ.linear :=
  spd_det_pos ℰ.isSymmetric ℰ.posDef

/-- The Lebesgue volume of an ellipsoid equals `det(ℰ.linear)` times the unit-ball volume. -/
theorem Ellipsoid.volume_toSet (ℰ : Ellipsoid n) :
    volume ℰ.toSet = ENNReal.ofReal (LinearMap.det ℰ.linear) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have htrans : ℰ.toSet = (fun z ↦ ℰ.center + z) '' (ℰ.linear '' Metric.closedBall 0 1) := by
    rw [Ellipsoid.toSet_def, ← image_comp]; rfl
  rw [htrans]
  have hadd : volume ((fun z ↦ ℰ.center + z) '' (ℰ.linear '' Metric.closedBall 0 1)) =
      volume (ℰ.linear '' Metric.closedBall 0 1) := by
    rw [image_add_left]
    exact measure_preimage_add volume (-ℰ.center) _
  rw [hadd, Measure.addHaar_image_linearMap volume ℰ.linear, abs_of_pos ℰ.det_pos]

/-- The real-valued Lebesgue volume of an ellipsoid equals `det(ℰ.linear)` times the real-valued
unit-ball volume. -/
theorem Ellipsoid.volumeReal_toSet (ℰ : Ellipsoid n) :
    volume.real ℰ.toSet = LinearMap.det ℰ.linear *
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  simp only [Measure.real, Ellipsoid.volume_toSet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ℰ.det_pos.le]

/-- Canonical polar-decomposition representation of the image of the closed unit ball under an
affine equivalence as a full-dimensional ellipsoid. -/
noncomputable def Ellipsoid.ofAffineEquiv
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) : Ellipsoid n where
  center := e 0
  linear := spdSqrt (comp_adjoint_isSymmetric e.linear)
  isSymmetric := spdSqrt_isSymmetric (comp_adjoint_isSymmetric e.linear)
  posDef := spdSqrt_posDef (comp_adjoint_isSymmetric e.linear) (comp_adjoint_posDef e.linear)

/-- The center of `Ellipsoid.ofAffineEquiv e` is `e 0`. -/
@[simp]
theorem Ellipsoid.center_ofAffineEquiv
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Ellipsoid.ofAffineEquiv e).center = e 0 := by rfl

/-- The underlying set of `Ellipsoid.ofAffineEquiv e` equals `e '' Metric.closedBall 0 1`. -/
@[simp]
theorem Ellipsoid.toSet_ofAffineEquiv
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Ellipsoid.ofAffineEquiv e).toSet = e '' Metric.closedBall 0 1 := by
  have hP_sq : (Ellipsoid.ofAffineEquiv e).linear ∘ₗ (Ellipsoid.ofAffineEquiv e).linear =
      e.linear.toLinearMap ∘ₗ e.linear.toLinearMap.adjoint :=
    spdSqrt_comp_self (comp_adjoint_isSymmetric e.linear) (comp_adjoint_posDef e.linear)
  have himg : e.linear.toLinearMap '' Metric.closedBall 0 1 =
      (Ellipsoid.ofAffineEquiv e).linear '' Metric.closedBall 0 1 :=
    image_closedBall_eq_of_spd_sq (Ellipsoid.ofAffineEquiv e).isSymmetric
      (Ellipsoid.ofAffineEquiv e).posDef hP_sq
  have he_eq : ∀ x, e 0 + e.linear.toLinearMap x = e x := fun x ↦ by
    have h := e.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h
    rw [add_comm]
    exact h.symm
  calc (Ellipsoid.ofAffineEquiv e).toSet
      = (fun z ↦ e 0 + z) '' ((Ellipsoid.ofAffineEquiv e).linear '' Metric.closedBall 0 1) := by
          rw [Ellipsoid.toSet_def, ← image_comp]; rfl
    _ = (fun z ↦ e 0 + z) '' (e.linear.toLinearMap '' Metric.closedBall 0 1) := by rw [himg]
    _ = e '' Metric.closedBall 0 1 := by
          rw [← image_comp]; congr 1; exact funext he_eq

/-- The determinant of the shaping operator of `Ellipsoid.ofAffineEquiv e` is `|det e.linear|`. -/
theorem Ellipsoid.det_linear_ofAffineEquiv
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det (Ellipsoid.ofAffineEquiv e).linear = |LinearMap.det e.linear.toLinearMap| := by
  have hP_sq : (Ellipsoid.ofAffineEquiv e).linear ∘ₗ (Ellipsoid.ofAffineEquiv e).linear =
      e.linear.toLinearMap ∘ₗ e.linear.toLinearMap.adjoint :=
    spdSqrt_comp_self (comp_adjoint_isSymmetric e.linear) (comp_adjoint_posDef e.linear)
  have hdet_sq : (LinearMap.det (Ellipsoid.ofAffineEquiv e).linear) ^ 2 =
      |LinearMap.det e.linear.toLinearMap| ^ 2 := by
    rw [sq, ← LinearMap.det_comp, hP_sq, LinearMap.det_comp, linearMap_det_adjoint, sq_abs, sq]
  exact (sq_eq_sq₀ (Ellipsoid.ofAffineEquiv e).det_pos.le (abs_nonneg _)).1 hdet_sq

/-- Two full-dimensional ellipsoids with the same underlying set are equal. -/
theorem Ellipsoid.toSet_injective : Function.Injective (Ellipsoid.toSet (n := n)) := by
  intro ℰ₁ ℰ₂ hEq
  have hEq' : (fun x ↦ ℰ₁.linearEquiv x + ℰ₁.center) '' Metric.closedBall 0 1 =
      (fun x ↦ ℰ₂.linearEquiv x + ℰ₂.center) '' Metric.closedBall 0 1 := by
    have h1 : (fun x ↦ ℰ₁.linearEquiv x + ℰ₁.center) = (fun x ↦ ℰ₁.center + ℰ₁.linear x) :=
      funext fun x ↦ add_comm _ _
    have h2 : (fun x ↦ ℰ₂.linearEquiv x + ℰ₂.center) = (fun x ↦ ℰ₂.center + ℰ₂.linear x) :=
      funext fun x ↦ add_comm _ _
    rw [h1, h2]; exact hEq
  have hc : ℰ₁.center = ℰ₂.center := Convex.IsEllipsoid.center_unique hEq'
  have hlin_img : ℰ₁.linear '' Metric.closedBall 0 1 = ℰ₂.linear '' Metric.closedBall 0 1 := by
    ext z
    have hmem := Set.ext_iff.1 hEq (ℰ₁.center + z)
    simp only [Ellipsoid.mem_toSet_iff, ← hc, add_right_inj] at hmem
    exact hmem
  have hinv_symm (ℰ : Ellipsoid n) : ℰ.linearEquiv.symm.toLinearMap.IsSymmetric :=
    spd_symm_isSymmetric ℰ.isSymmetric ℰ.posDef
  have hquad (ℰ : Ellipsoid n) :
      ℰ.linear '' Metric.closedBall 0 1 =
        {y : EuclideanSpace ℝ (Fin n) |
          ⟪y, (ℰ.linearEquiv.symm.toLinearMap ∘ₗ ℰ.linearEquiv.symm.toLinearMap) y⟫_ℝ ≤ 1} := by
    ext y
    have hsymm := hinv_symm ℰ
    change (∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ℰ.linear x = y) ↔
      ⟪y, ℰ.linearEquiv.symm.toLinearMap (ℰ.linearEquiv.symm.toLinearMap y)⟫_ℝ ≤ 1
    rw [← hsymm y (ℰ.linearEquiv.symm.toLinearMap y), real_inner_self_eq_norm_sq,
      show ‖ℰ.linearEquiv.symm.toLinearMap y‖ ^ 2 ≤ 1 ↔ ‖ℰ.linearEquiv.symm y‖ ≤ 1 from by
        change ‖ℰ.linearEquiv.symm y‖ ^ 2 ≤ 1 ↔ ‖ℰ.linearEquiv.symm y‖ ≤ 1
        constructor <;> intro h <;> nlinarith [norm_nonneg (ℰ.linearEquiv.symm y)]]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxx : ℰ.linearEquiv.symm (ℰ.linear x) = x := ℰ.linearEquiv.symm_apply_apply x
      rw [hxx]; exact mem_closedBall_zero_iff.1 hx
    · intro hy
      exact ⟨ℰ.linearEquiv.symm y, mem_closedBall_zero_iff.2 hy, ℰ.linearEquiv.apply_symm_apply y⟩
  have hP_symm (ℰ : Ellipsoid n) :
      (ℰ.linearEquiv.symm.toLinearMap ∘ₗ ℰ.linearEquiv.symm.toLinearMap).IsSymmetric := by
    intro x y
    have hs := hinv_symm ℰ
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [hs (ℰ.linearEquiv.symm.toLinearMap x) y, ← hs x (ℰ.linearEquiv.symm.toLinearMap y)]
  have hP_pos (ℰ : Ellipsoid n) :
      ∀ x ≠ 0, 0 < ⟪x, (ℰ.linearEquiv.symm.toLinearMap ∘ₗ
        ℰ.linearEquiv.symm.toLinearMap) x⟫_ℝ := by
    intro x hx
    have hs := hinv_symm ℰ
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [← hs x (ℰ.linearEquiv.symm.toLinearMap x), real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 fun h0 ↦
      hx (by simpa using congrArg ℰ.linearEquiv h0))
  rw [hquad ℰ₁, hquad ℰ₂] at hlin_img
  have hsq : ℰ₁.linearEquiv.symm.toLinearMap ∘ₗ ℰ₁.linearEquiv.symm.toLinearMap =
      ℰ₂.linearEquiv.symm.toLinearMap ∘ₗ ℰ₂.linearEquiv.symm.toLinearMap :=
    Convex.eq_of_setOf_inner_le_one_eq (hP_symm ℰ₁) (hP_pos ℰ₁) (hP_symm ℰ₂) (hP_pos ℰ₂) hlin_img
  have hinv_eq : ℰ₁.linearEquiv.symm.toLinearMap = ℰ₂.linearEquiv.symm.toLinearMap :=
    spd_eq_of_sq_eq (hinv_symm ℰ₁) (spd_symm_posDef ℰ₁.posDef)
      (hinv_symm ℰ₂) (spd_symm_posDef ℰ₂.posDef) hsq
  have hlin_eq : ℰ₁.linear = ℰ₂.linear := LinearMap.ext fun x ↦ by
    have h := LinearMap.congr_fun hinv_eq (ℰ₂.linear x)
    simp only [LinearEquiv.coe_coe] at h
    rw [show ℰ₂.linearEquiv.symm (ℰ₂.linear x) = x from ℰ₂.linearEquiv.symm_apply_apply x] at h
    have h2 := congrArg ℰ₁.linearEquiv h
    simpa using h2.symm
  exact Ellipsoid.ext hc hlin_eq

/-- Two full-dimensional ellipsoids with the same `ConvexBody` are equal. -/
theorem Ellipsoid.toConvexBody_injective :
    Function.Injective (Ellipsoid.toConvexBody (n := n)) := fun _ _ h ↦
  Ellipsoid.toSet_injective (congrArg (fun K : ConvexBody (EuclideanSpace ℝ (Fin n)) ↦
    (K : Set (EuclideanSpace ℝ (Fin n)))) h)

/-- The affine image of a full-dimensional ellipsoid under an affine equivalence `e`. -/
noncomputable def Ellipsoid.mapAffine
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) (ℰ : Ellipsoid n) :
    Ellipsoid n :=
  Ellipsoid.ofAffineEquiv (ℰ.affineEquiv.trans e)

/-- The underlying set of `ℰ.mapAffine e` is `e '' ℰ.toSet`. -/
@[simp]
theorem Ellipsoid.toSet_mapAffine
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) (ℰ : Ellipsoid n) :
    (ℰ.mapAffine e).toSet = e '' ℰ.toSet := by
  rw [Ellipsoid.mapAffine, Ellipsoid.toSet_ofAffineEquiv, ← ℰ.affineEquiv_image_closedBall,
    ← image_comp]; rfl

/-- Mapping an ellipsoid by the identity affine equivalence leaves it unchanged. -/
@[simp]
theorem Ellipsoid.mapAffine_id (ℰ : Ellipsoid n) :
    ℰ.mapAffine (AffineEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) = ℰ :=
  Ellipsoid.toSet_injective (by simp)

/-- Functoriality of `Ellipsoid.mapAffine` under composition of affine equivalences. -/
theorem Ellipsoid.mapAffine_trans
    (e₁ e₂ : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) (ℰ : Ellipsoid n) :
    (ℰ.mapAffine e₁).mapAffine e₂ = ℰ.mapAffine (e₁.trans e₂) :=
  Ellipsoid.toSet_injective (by simp [image_image])

/-- Determinant scaling law for `Ellipsoid.mapAffine`. -/
theorem Ellipsoid.det_linear_mapAffine
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) (ℰ : Ellipsoid n) :
    LinearMap.det (ℰ.mapAffine e).linear =
      |LinearMap.det e.linear.toLinearMap| * LinearMap.det ℰ.linear := by
  rw [Ellipsoid.mapAffine, Ellipsoid.det_linear_ofAffineEquiv]
  have hlin : (ℰ.affineEquiv.trans e).linear.toLinearMap = e.linear.toLinearMap ∘ₗ ℰ.linear :=
    LinearMap.ext fun x ↦ by
      change e.linear (ℰ.affineEquiv.linear x) = e.linear (ℰ.linear x)
      rw [ℰ.affineEquiv_linear]; rfl
  rw [hlin, LinearMap.det_comp, abs_mul, abs_of_pos ℰ.det_pos]

/-- Central reflection of an ellipsoid through the origin. -/
def Ellipsoid.neg (ℰ : Ellipsoid n) : Ellipsoid n where
  center := -ℰ.center
  linear := ℰ.linear
  isSymmetric := ℰ.isSymmetric
  posDef := ℰ.posDef

@[simp]
theorem Ellipsoid.center_neg (ℰ : Ellipsoid n) : ℰ.neg.center = -ℰ.center := by rfl

@[simp]
theorem Ellipsoid.linear_neg (ℰ : Ellipsoid n) : ℰ.neg.linear = ℰ.linear := by rfl

/-- The underlying set of `ℰ.neg` is `-ℰ.toSet`. -/
@[simp]
theorem Ellipsoid.toSet_neg (ℰ : Ellipsoid n) : ℰ.neg.toSet = -ℰ.toSet := by
  ext y
  simp only [Ellipsoid.mem_toSet_iff, Ellipsoid.center_neg, Ellipsoid.linear_neg,
    Set.mem_neg, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩; refine ⟨-x, by simpa using hx, ?_⟩; rw [map_neg]; abel
  · rintro ⟨x, hx, hxy⟩; refine ⟨-x, by simpa using hx, ?_⟩
    rw [map_neg, ← neg_eq_iff_eq_neg.2 hxy]; abel

/-- The center of an ellipsoid lies in the interior of its underlying set. -/
theorem Ellipsoid.center_mem_interior (ℰ : Ellipsoid n) : ℰ.center ∈ interior ℰ.toSet := by
  rw [← ℰ.affineEquiv_image_closedBall]
  have hopen : IsOpenMap ℰ.affineEquiv :=
    (AffineEquiv.toContinuousAffineEquiv ℰ.affineEquiv).toHomeomorph.isOpenMap
  have hmem : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (Metric.closedBall 0 1) := by
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]
    exact Metric.mem_ball_self zero_lt_one
  have h0 : ℰ.affineEquiv 0 = ℰ.center := by simp
  rw [← h0]
  exact hopen.image_interior_subset _ ⟨0, hmem, rfl⟩

/-- An origin-centered ellipsoid contains the origin in the interior of its convex body. -/
theorem Ellipsoid.zero_mem_interior_toConvexBody (ℰ : Ellipsoid n) (hc : ℰ.center = 0) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (ℰ.toConvexBody : Set (EuclideanSpace ℝ (Fin n))) := by
  simpa [hc] using ℰ.center_mem_interior

/-- The polar ellipsoid of an origin-centered ellipsoid: `center = 0` and
`linear = ℰ.linearEquiv.symm`. -/
@[expose] noncomputable def Ellipsoid.polar (ℰ : Ellipsoid n) (_hc : ℰ.center = 0) :
    Ellipsoid n where
  center := 0
  linear := ℰ.linearEquiv.symm.toLinearMap
  isSymmetric := fun x y ↦ by
    have he : ∀ z, ℰ.linear (ℰ.linearEquiv.symm z) = z := fun z ↦ by
      rw [← Ellipsoid.linearEquiv_apply, ℰ.linearEquiv.apply_symm_apply]
    calc ⟪ℰ.linearEquiv.symm x, y⟫_ℝ
        = ⟪ℰ.linearEquiv.symm x, ℰ.linear (ℰ.linearEquiv.symm y)⟫_ℝ := by rw [he y]
      _ = ⟪ℰ.linear (ℰ.linearEquiv.symm x), ℰ.linearEquiv.symm y⟫_ℝ :=
            (ℰ.isSymmetric _ _).symm
      _ = ⟪x, ℰ.linearEquiv.symm y⟫_ℝ := by rw [he x]
  posDef := fun x hx ↦ by
    have hy : ℰ.linearEquiv.symm x ≠ 0 := fun h0 ↦ hx (by simpa using congrArg ℰ.linearEquiv h0)
    have hpos := ℰ.posDef (ℰ.linearEquiv.symm x) hy
    have he : ℰ.linear (ℰ.linearEquiv.symm x) = x := by
      rw [← Ellipsoid.linearEquiv_apply, ℰ.linearEquiv.apply_symm_apply]
    rwa [he, real_inner_comm] at hpos

@[simp]
theorem Ellipsoid.center_polar (ℰ : Ellipsoid n) (hc : ℰ.center = 0) :
    (ℰ.polar hc).center = 0 := rfl

@[simp]
theorem Ellipsoid.linear_polar (ℰ : Ellipsoid n) (hc : ℰ.center = 0) :
    (ℰ.polar hc).linear = ℰ.linearEquiv.symm.toLinearMap := rfl

/-- The convex body of `ℰ.polar hc` coincides with the polar convex body of `ℰ.toConvexBody`. -/
theorem Ellipsoid.toConvexBody_polar (ℰ : Ellipsoid n) (hc : ℰ.center = 0) :
    (ℰ.polar hc).toConvexBody =
      ℰ.toConvexBody.polarBody (ℰ.zero_mem_interior_toConvexBody hc) := by
  ext y
  rw [Ellipsoid.coe_toConvexBody, coe_polarBody, InnerProductSpace.mem_oneSidedPolar,
    Ellipsoid.mem_toSet_iff]
  simp only [Ellipsoid.center_polar, Ellipsoid.linear_polar, zero_add]
  have hleft : (∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ℰ.linearEquiv.symm.toLinearMap x = y) ↔ ‖ℰ.linear y‖ ≤ 1 := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h : ℰ.linear (ℰ.linearEquiv.symm.toLinearMap x) = x := by
        change ℰ.linear (ℰ.linearEquiv.symm x) = x
        rw [← Ellipsoid.linearEquiv_apply, ℰ.linearEquiv.apply_symm_apply]
      rw [h]; exact mem_closedBall_zero_iff.1 hx
    · intro hy
      exact ⟨ℰ.linear y, mem_closedBall_zero_iff.2 hy, ℰ.linearEquiv.symm_apply_apply y⟩
  have hright : (∀ x ∈ (ℰ.toConvexBody : Set (EuclideanSpace ℝ (Fin n))), ⟪x, y⟫_ℝ ≤ 1) ↔
      ‖ℰ.linear y‖ ≤ 1 := by
    have h1 : (∀ x ∈ (ℰ.toConvexBody : Set (EuclideanSpace ℝ (Fin n))), ⟪x, y⟫_ℝ ≤ 1) ↔
        ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪u, ℰ.linear y⟫_ℝ ≤ 1 := by
      simp only [Ellipsoid.coe_toConvexBody, Ellipsoid.mem_toSet_iff, hc, zero_add]
      constructor
      · intro h u hu; rw [← ℰ.isSymmetric u y]; exact h (ℰ.linear u) ⟨u, hu, rfl⟩
      · rintro h x ⟨u, hu, rfl⟩; rw [ℰ.isSymmetric u y]; exact h u hu
    rw [h1, ← InnerProductSpace.mem_oneSidedPolar,
      InnerProductSpace.oneSidedPolar_closedBall zero_lt_one, inv_one, mem_closedBall_zero_iff]
  rw [hleft, hright]

/-- Polarity on origin-centered ellipsoids is an involution. -/
@[simp]
theorem Ellipsoid.polar_polar (ℰ : Ellipsoid n) (hc : ℰ.center = 0) :
    (ℰ.polar hc).polar rfl = ℰ := by
  apply Ellipsoid.ext
  · exact hc.symm
  · refine LinearMap.ext fun x ↦ ?_
    change (ℰ.polar hc).linearEquiv.symm x = ℰ.linear x
    have h : (ℰ.polar hc).linearEquiv (ℰ.linear x) = x := by
      rw [Ellipsoid.linearEquiv_apply, Ellipsoid.linear_polar]
      exact ℰ.linearEquiv.symm_apply_apply x
    have h2 := congrArg (ℰ.polar hc).linearEquiv.symm h
    rw [(ℰ.polar hc).linearEquiv.symm_apply_apply] at h2
    exact h2.symm

/-- Exact Mahler volume identity for an origin-centered ellipsoid and its polar. -/
theorem Ellipsoid.volumeReal_mul_volumeReal_polar (ℰ : Ellipsoid n) (hc : ℰ.center = 0) :
    volume.real ℰ.toSet * volume.real (ℰ.polar hc).toSet =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 := by
  rw [Ellipsoid.volumeReal_toSet, Ellipsoid.volumeReal_toSet, Ellipsoid.linear_polar]
  have hdet : LinearMap.det ℰ.linear * LinearMap.det ℰ.linearEquiv.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : ℰ.linear ∘ₗ ℰ.linearEquiv.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ ℰ.linearEquiv.apply_symm_apply x
    rw [hcomp, LinearMap.det_id]
  calc LinearMap.det ℰ.linear * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
        (LinearMap.det ℰ.linearEquiv.symm.toLinearMap *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
      = (LinearMap.det ℰ.linear * LinearMap.det ℰ.linearEquiv.symm.toLinearMap) *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 := by ring
    _ = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 := by
          rw [hdet, one_mul]

end EllipsoidDefs

/-! ### Strict log-determinant concavity on symmetric positive definite operators -/

section LogDetConcavity

variable {n : ℕ}

private theorem log_midpoint_scalar_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ Real.log ((1 + t) / 2) - Real.log t / 2 := by
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  rw [← Real.log_sqrt ht.le, ← Real.log_div (by positivity) hst.ne']
  apply Real.log_nonneg
  rw [le_div_iff₀ hst, one_mul]
  nlinarith [sq_nonneg (√t - 1), Real.sq_sqrt ht.le]

private theorem log_midpoint_scalar_pos {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) :
    0 < Real.log ((1 + t) / 2) - Real.log t / 2 := by
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hst_ne : √t ≠ 1 := fun h1 ↦ hne (by
    have := congrArg (fun u : ℝ ↦ u ^ 2) h1; rwa [Real.sq_sqrt ht.le, one_pow] at this)
  rw [← Real.log_sqrt ht.le, ← Real.log_div (by positivity) hst.ne']
  apply Real.log_pos
  rw [lt_div_iff₀ hst, one_mul]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hst_ne), Real.sq_sqrt ht.le]

private theorem log_det_midpoint_diff_eq
    {A B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA_symm : A.IsSymmetric) (hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ)
    (hB_symm : B.IsSymmetric) (hB_pos : ∀ x ≠ 0, 0 < ⟪x, B x⟫_ℝ) :
    ∃ (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (hC_symm : C.IsSymmetric),
      (∀ x ≠ 0, 0 < ⟪x, C x⟫_ℝ) ∧
      (C = LinearMap.id → A = B) ∧
      Real.log (LinearMap.det ((1 / 2 : ℝ) • (A + B))) -
          (Real.log (LinearMap.det A) + Real.log (LinearMap.det B)) / 2 =
        ∑ i, (Real.log ((1 + hC_symm.eigenvalues rfl i) / 2) -
          Real.log (hC_symm.eigenvalues rfl i) / 2) := by
  set S := spdSqrt hA_symm
  have hS_symm : S.IsSymmetric := spdSqrt_isSymmetric hA_symm
  have hS_pos : ∀ x ≠ 0, 0 < ⟪x, S x⟫_ℝ := spdSqrt_posDef hA_symm hA_pos
  have hS_sq : S ∘ₗ S = A := spdSqrt_comp_self hA_symm hA_pos
  set Seq := spdLinearEquiv hS_pos
  set Sinv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Seq.symm.toLinearMap
  have hSinv_symm : Sinv.IsSymmetric := spd_symm_isSymmetric hS_symm hS_pos
  have hS_Sinv : S ∘ₗ Sinv = LinearMap.id := LinearMap.ext fun x ↦ Seq.apply_symm_apply x
  have hSinv_S : Sinv ∘ₗ S = LinearMap.id := LinearMap.ext fun x ↦ Seq.symm_apply_apply x
  let C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Sinv ∘ₗ B ∘ₗ Sinv
  have hC_symm : C.IsSymmetric := fun x y ↦ by
    simp only [C, LinearMap.coe_comp, Function.comp_apply]
    rw [hSinv_symm (B (Sinv x)) y, hB_symm (Sinv x) (Sinv y), ← hSinv_symm x (B (Sinv y))]
  have hC_pos : ∀ x ≠ 0, 0 < ⟪x, C x⟫_ℝ := fun x hx ↦ by
    simp only [C, LinearMap.coe_comp, Function.comp_apply]
    rw [← hSinv_symm x (B (Sinv x))]
    exact hB_pos (Sinv x) fun h0 ↦ hx (by simpa [Sinv, Seq] using congrArg Seq h0)
  have hSCS : S ∘ₗ C ∘ₗ S = B := by
    calc S ∘ₗ (Sinv ∘ₗ B ∘ₗ Sinv) ∘ₗ S = (S ∘ₗ Sinv) ∘ₗ B ∘ₗ (Sinv ∘ₗ S) := rfl
      _ = B := by rw [hS_Sinv, hSinv_S]; rfl
  have hCid : C = LinearMap.id → A = B := fun hC ↦ by rw [← hS_sq, ← hSCS, hC]; rfl
  have hM_eq : (1 / 2 : ℝ) • (A + B) = S ∘ₗ ((1 / 2 : ℝ) • (LinearMap.id + C)) ∘ₗ S := by
    rw [← hS_sq, ← hSCS]; exact LinearMap.ext fun x ↦ by simp [map_smul, map_add]
  have hA_det : 0 < LinearMap.det A := spd_det_pos hA_symm hA_pos
  have hS_det_sq : LinearMap.det S * LinearMap.det S = LinearMap.det A := by
    rw [← LinearMap.det_comp, hS_sq]
  have hC_det_pos : 0 < LinearMap.det C := spd_det_pos hC_symm hC_pos
  have hB_det : LinearMap.det B = LinearMap.det A * LinearMap.det C := by
    rw [← hSCS, LinearMap.det_comp, LinearMap.det_comp]
    calc LinearMap.det S * (LinearMap.det C * LinearMap.det S)
        = (LinearMap.det S * LinearMap.det S) * LinearMap.det C := by ring
      _ = LinearMap.det A * LinearMap.det C := by rw [hS_det_sq]
  set M := (1 / 2 : ℝ) • (LinearMap.id + C)
  have hM_det_eq : LinearMap.det M = ∏ i, ((1 + hC_symm.eigenvalues rfl i) / 2) := by
    set b := hC_symm.eigenvectorBasis rfl
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis M =
        Matrix.diagonal (fun i ↦ (1 + hC_symm.eigenvalues rfl i) / 2) := by
      ext i j
      have hMb : M (b j) = ((1 + hC_symm.eigenvalues rfl j) / 2) • b j := by
        simp only [M, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
        rw [show C (b j) = hC_symm.eigenvalues rfl j • b j from
          hC_symm.apply_eigenvectorBasis rfl j]
        calc (1 / 2 : ℝ) • (b j + hC_symm.eigenvalues rfl j • b j)
            = (1 / 2 : ℝ) • ((1 + hC_symm.eigenvalues rfl j) • b j) := by rw [add_smul, one_smul]
          _ = ((1 + hC_symm.eigenvalues rfl j) / 2) • b j := by rw [smul_smul]; ring_nf
      by_cases hij : i = j
      · subst hij; simp [LinearMap.toMatrix_apply, hMb]
      · simp [hij, LinearMap.toMatrix_apply, hMb]
    rw [hmat, Matrix.det_diagonal]
  have hM_det_pos : 0 < LinearMap.det M := by
    rw [hM_det_eq]
    exact Finset.prod_pos fun i _ ↦ by linarith [spd_eigenvalue_pos hC_symm hC_pos i]
  have hAB_det : LinearMap.det ((1 / 2 : ℝ) • (A + B)) = LinearMap.det A * LinearMap.det M := by
    rw [hM_eq, LinearMap.det_comp, LinearMap.det_comp]
    calc LinearMap.det S * (LinearMap.det M * LinearMap.det S)
        = (LinearMap.det S * LinearMap.det S) * LinearMap.det M := by ring
      _ = LinearMap.det A * LinearMap.det M := by rw [hS_det_sq]
  refine ⟨C, hC_symm, hC_pos, hCid, ?_⟩
  rw [hAB_det, hB_det, Real.log_mul hA_det.ne' hM_det_pos.ne',
    Real.log_mul hA_det.ne' hC_det_pos.ne', hM_det_eq,
    Real.log_prod fun i _ ↦ by linarith [spd_eigenvalue_pos hC_symm hC_pos i],
    spd_det_eq_prod_eigenvalues hC_symm,
    Real.log_prod fun i _ ↦ (spd_eigenvalue_pos hC_symm hC_pos i).ne',
    Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

/-- Midpoint concavity of `log det` on symmetric positive definite linear operators. -/
theorem Ellipsoid.log_det_midpoint_ge
    {A B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA_symm : A.IsSymmetric) (hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ)
    (hB_symm : B.IsSymmetric) (hB_pos : ∀ x ≠ 0, 0 < ⟪x, B x⟫_ℝ) :
    (Real.log (LinearMap.det A) + Real.log (LinearMap.det B)) / 2 ≤
      Real.log (LinearMap.det ((1 / 2 : ℝ) • (A + B))) := by
  obtain ⟨C, hC_symm, hC_pos, _, hdiff⟩ := log_det_midpoint_diff_eq hA_symm hA_pos hB_symm hB_pos
  have hnonneg : 0 ≤ Real.log (LinearMap.det ((1 / 2 : ℝ) • (A + B))) -
      (Real.log (LinearMap.det A) + Real.log (LinearMap.det B)) / 2 := by
    rw [hdiff]
    exact Finset.sum_nonneg fun i _ ↦
      log_midpoint_scalar_nonneg (spd_eigenvalue_pos hC_symm hC_pos i)
  linarith

/-- Strict midpoint concavity of `log det` on distinct symmetric positive definite operators. -/
theorem Ellipsoid.log_det_midpoint_gt
    {A B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA_symm : A.IsSymmetric) (hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ)
    (hB_symm : B.IsSymmetric) (hB_pos : ∀ x ≠ 0, 0 < ⟪x, B x⟫_ℝ)
    (hAB : A ≠ B) :
    (Real.log (LinearMap.det A) + Real.log (LinearMap.det B)) / 2 <
      Real.log (LinearMap.det ((1 / 2 : ℝ) • (A + B))) := by
  obtain ⟨C, hC_symm, hC_pos, hCid, hdiff⟩ := log_det_midpoint_diff_eq hA_symm hA_pos hB_symm hB_pos
  have hne_one : ∃ i, hC_symm.eigenvalues rfl i ≠ 1 := by
    by_contra hall; push Not at hall; apply hAB; apply hCid
    refine (hC_symm.eigenvectorBasis rfl).toBasis.ext fun i ↦ ?_
    simp [hC_symm.apply_eigenvectorBasis rfl i, hall i]
  obtain ⟨i₀, hi₀⟩ := hne_one
  have hpos : 0 < Real.log (LinearMap.det ((1 / 2 : ℝ) • (A + B))) -
      (Real.log (LinearMap.det A) + Real.log (LinearMap.det B)) / 2 := by
    rw [hdiff]
    exact Finset.sum_pos'
      (fun i _ ↦ log_midpoint_scalar_nonneg (spd_eigenvalue_pos hC_symm hC_pos i))
      ⟨i₀, Finset.mem_univ i₀,
        log_midpoint_scalar_pos (spd_eigenvalue_pos hC_symm hC_pos i₀) hi₀⟩
  linarith

end LogDetConcavity

/-! ### Affine images of convex bodies -/

section MapAffine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The image of a convex body under an affine equivalence on a finite-dimensional real normed
space. -/
noncomputable def mapAffine (e : E ≃ᵃ[ℝ] F) (K : ConvexBody E) : ConvexBody F where
  carrier := e '' (K : Set E)
  convex' := K.convex.affine_image e.toAffineMap
  isCompact' := K.isCompact.image e.toAffineMap.continuous_of_finiteDimensional
  nonempty' := K.nonempty.image e

/-- Definitional equality for `ConvexBody.mapAffine`. -/
theorem mapAffine_def (e : E ≃ᵃ[ℝ] F) (K : ConvexBody E) :
    K.mapAffine e = ⟨e '' (K : Set E), K.convex.affine_image e.toAffineMap,
      K.isCompact.image e.toAffineMap.continuous_of_finiteDimensional,
      K.nonempty.image e⟩ := by rfl

/-- The underlying set of `K.mapAffine e` is `e '' (K : Set E)`. -/
@[simp, grind =]
theorem coe_mapAffine (e : E ≃ᵃ[ℝ] F) (K : ConvexBody E) :
    (K.mapAffine e : Set F) = e '' (K : Set E) := by rfl

/-- Membership characterization for `K.mapAffine e`. -/
@[simp, grind =]
theorem mem_mapAffine_iff {e : E ≃ᵃ[ℝ] F} {K : ConvexBody E} {y : F} :
    y ∈ K.mapAffine e ↔ ∃ x ∈ K, e x = y := by rfl

@[simp]
theorem mapAffine_id (K : ConvexBody E) : K.mapAffine (AffineEquiv.refl ℝ E) = K := by
  ext x; simp

theorem mapAffine_trans {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ F] (e₁ : E ≃ᵃ[ℝ] F) (e₂ : F ≃ᵃ[ℝ] G) (K : ConvexBody E) :
    (K.mapAffine e₁).mapAffine e₂ = K.mapAffine (e₁.trans e₂) := by
  ext x; simp [image_image]

end MapAffine

/-! ### John and Löwner ellipsoids of convex bodies -/

section JohnLowner

variable {n : ℕ}

/-- `ℰ` is a John ellipsoid (maximal-volume inscribed ellipsoid) of the convex body `K`. -/
def IsJohnEllipsoid (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (ℰ : Ellipsoid n) : Prop :=
  ℰ.toConvexBody ≤ K ∧
    ∀ ℰ' : Ellipsoid n, ℰ'.toConvexBody ≤ K → volume.real ℰ'.toSet ≤ volume.real ℰ.toSet

/-- Definitional equality for `ConvexBody.IsJohnEllipsoid`. -/
theorem isJohnEllipsoid_def (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (ℰ : Ellipsoid n) :
    K.IsJohnEllipsoid ℰ = (ℰ.toConvexBody ≤ K ∧
      ∀ ℰ' : Ellipsoid n, ℰ'.toConvexBody ≤ K → volume.real ℰ'.toSet ≤ volume.real ℰ.toSet) := by
  rfl

/-- Characterization of `ConvexBody.IsJohnEllipsoid`. -/
@[simp, grind =]
theorem isJohnEllipsoid_iff {K : ConvexBody (EuclideanSpace ℝ (Fin n))} {ℰ : Ellipsoid n} :
    K.IsJohnEllipsoid ℰ ↔ ℰ.toConvexBody ≤ K ∧
      ∀ ℰ' : Ellipsoid n, ℰ'.toConvexBody ≤ K → volume.real ℰ'.toSet ≤ volume.real ℰ.toSet := by
  rfl

/-- `ℰ` is a Löwner ellipsoid (minimal-volume circumscribed ellipsoid) of the convex body `K`. -/
def IsLownerEllipsoid (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (ℰ : Ellipsoid n) : Prop :=
  K ≤ ℰ.toConvexBody ∧
    ∀ ℰ' : Ellipsoid n, K ≤ ℰ'.toConvexBody → volume.real ℰ.toSet ≤ volume.real ℰ'.toSet

/-- Definitional equality for `ConvexBody.IsLownerEllipsoid`. -/
theorem isLownerEllipsoid_def (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (ℰ : Ellipsoid n) :
    K.IsLownerEllipsoid ℰ = (K ≤ ℰ.toConvexBody ∧
      ∀ ℰ' : Ellipsoid n, K ≤ ℰ'.toConvexBody → volume.real ℰ.toSet ≤ volume.real ℰ'.toSet) := by
  rfl

/-- Characterization of `ConvexBody.IsLownerEllipsoid`. -/
@[simp, grind =]
theorem isLownerEllipsoid_iff {K : ConvexBody (EuclideanSpace ℝ (Fin n))} {ℰ : Ellipsoid n} :
    K.IsLownerEllipsoid ℰ ↔ K ≤ ℰ.toConvexBody ∧
      ∀ ℰ' : Ellipsoid n, K ≤ ℰ'.toConvexBody → volume.real ℰ.toSet ≤ volume.real ℰ'.toSet := by
  rfl

/-- Bridge between `ConvexBody.IsJohnEllipsoid` and the set-level `Convex.IsJohnEllipsoid`. -/
theorem isJohnEllipsoid_iff_convex_isJohnEllipsoid
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (ℰ : Ellipsoid n) :
    K.IsJohnEllipsoid ℰ ↔ Convex.IsJohnEllipsoid (K : Set (EuclideanSpace ℝ (Fin n))) ℰ.toSet := by
  rw [Convex.isJohnEllipsoid_iff_maximal_volume volume (K : Set _) ℰ.toSet, isJohnEllipsoid_iff]
  constructor
  · rintro ⟨hsub, hmax⟩
    refine ⟨ℰ.isEllipsoid_toSet, hsub, fun S' hS' hS'sub ↦ ?_⟩
    obtain ⟨e, rfl⟩ := Convex.isEllipsoid_iff.1 hS'
    have hle : (Ellipsoid.ofAffineEquiv e).toConvexBody ≤ K := by
      intro x hx; exact hS'sub (by simpa using hx)
    simpa using hmax (Ellipsoid.ofAffineEquiv e) hle
  · rintro ⟨_, hsub, hmax⟩
    exact ⟨hsub, fun ℰ' hℰ' ↦ hmax ℰ'.toSet ℰ'.isEllipsoid_toSet hℰ'⟩

/-- Bridge between `ConvexBody.IsLownerEllipsoid` and the set-level
`PaperLib.Convex.IsMinimalEllipsoid`. -/
theorem isLownerEllipsoid_iff_convex_isMinimalEllipsoid
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (ℰ : Ellipsoid n) :
    K.IsLownerEllipsoid ℰ ↔
      PaperLib.Convex.IsMinimalEllipsoid (K : Set (EuclideanSpace ℝ (Fin n))) ℰ.toSet := by
  rw [PaperLib.Convex.isMinimalEllipsoid_iff_minimal_volume volume (K : Set _) ℰ.toSet,
    isLownerEllipsoid_iff]
  constructor
  · rintro ⟨hsub, hmin⟩
    refine ⟨ℰ.isEllipsoid_toSet, hsub, fun S' hS' hS'sub ↦ ?_⟩
    obtain ⟨e, rfl⟩ := Convex.isEllipsoid_iff.1 hS'
    have hle : K ≤ (Ellipsoid.ofAffineEquiv e).toConvexBody := by
      intro x hx; simpa using hS'sub hx
    simpa using hmin (Ellipsoid.ofAffineEquiv e) hle
  · rintro ⟨_, hsub, hmin⟩
    exact ⟨hsub, fun ℰ' hℰ' ↦ hmin ℰ'.toSet ℰ'.isEllipsoid_toSet hℰ'⟩

/-- Every convex body with nonempty interior admits a John ellipsoid. -/
theorem exists_isJohnEllipsoid (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    ∃ ℰ : Ellipsoid n, K.IsJohnEllipsoid ℰ := by
  obtain ⟨S, hS⟩ := Convex.exists_isJohnEllipsoid K.isCompact hK
  obtain ⟨e, rfl⟩ := Convex.isEllipsoid_iff.1 hS.isEllipsoid
  exact ⟨Ellipsoid.ofAffineEquiv e,
    (isJohnEllipsoid_iff_convex_isJohnEllipsoid K _).2 (by simpa using hS)⟩

/-- Uniqueness of the John ellipsoid of a convex body. -/
theorem IsJohnEllipsoid.unique {K : ConvexBody (EuclideanSpace ℝ (Fin n))} {ℰ₁ ℰ₂ : Ellipsoid n}
    (h₁ : K.IsJohnEllipsoid ℰ₁) (h₂ : K.IsJohnEllipsoid ℰ₂) : ℰ₁ = ℰ₂ := by
  rw [isJohnEllipsoid_iff_convex_isJohnEllipsoid] at h₁ h₂
  exact Ellipsoid.toSet_injective (h₁.eq_of_isJohnEllipsoid K.convex h₂)

/-- Every convex body with nonempty interior admits a unique John ellipsoid. -/
theorem existsUnique_isJohnEllipsoid (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    ∃! ℰ : Ellipsoid n, K.IsJohnEllipsoid ℰ := by
  obtain ⟨ℰ, hℰ⟩ := exists_isJohnEllipsoid K hK
  exact ⟨ℰ, hℰ, fun ℰ' hℰ' ↦ hℰ'.unique hℰ⟩

/-- Every convex body with nonempty interior admits a Löwner ellipsoid. -/
theorem exists_isLownerEllipsoid (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    ∃ ℰ : Ellipsoid n, K.IsLownerEllipsoid ℰ := by
  obtain ⟨S, hS⟩ := PaperLib.Convex.exists_isMinimalEllipsoid_of_isCompact K.isCompact hK
  obtain ⟨e, rfl⟩ := Convex.isEllipsoid_iff.1 hS.isEllipsoid
  exact ⟨Ellipsoid.ofAffineEquiv e,
    (isLownerEllipsoid_iff_convex_isMinimalEllipsoid K _).2 (by simpa using hS)⟩

/-- Uniqueness of the Löwner ellipsoid of a convex body. -/
theorem IsLownerEllipsoid.unique {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {ℰ₁ ℰ₂ : Ellipsoid n} (h₁ : K.IsLownerEllipsoid ℰ₁) (h₂ : K.IsLownerEllipsoid ℰ₂) :
    ℰ₁ = ℰ₂ := by
  rw [isLownerEllipsoid_iff_convex_isMinimalEllipsoid] at h₁ h₂
  exact Ellipsoid.toSet_injective (h₁.eq_of_isMinimalEllipsoid h₂)

/-- Every convex body with nonempty interior admits a unique Löwner ellipsoid. -/
theorem existsUnique_isLownerEllipsoid (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    ∃! ℰ : Ellipsoid n, K.IsLownerEllipsoid ℰ := by
  obtain ⟨ℰ, hℰ⟩ := exists_isLownerEllipsoid K hK
  exact ⟨ℰ, hℰ, fun ℰ' hℰ' ↦ hℰ'.unique hℰ⟩

/-- Affine equivariance of John ellipsoids. -/
theorem isJohnEllipsoid_mapAffine_iff
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (ℰ : Ellipsoid n) :
    (K.mapAffine e).IsJohnEllipsoid (ℰ.mapAffine e) ↔ K.IsJohnEllipsoid ℰ := by
  rw [isJohnEllipsoid_iff_convex_isJohnEllipsoid, isJohnEllipsoid_iff_convex_isJohnEllipsoid,
    coe_mapAffine, Ellipsoid.toSet_mapAffine, Convex.isJohnEllipsoid_image_affineEquiv_iff]

/-- Forward affine equivariance of John ellipsoids. -/
theorem IsJohnEllipsoid.mapAffine
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} {ℰ : Ellipsoid n}
    (h : K.IsJohnEllipsoid ℰ)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (K.mapAffine e).IsJohnEllipsoid (ℰ.mapAffine e) :=
  (isJohnEllipsoid_mapAffine_iff e K ℰ).2 h

/-- Affine equivariance of Löwner ellipsoids. -/
theorem isLownerEllipsoid_mapAffine_iff
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (ℰ : Ellipsoid n) :
    (K.mapAffine e).IsLownerEllipsoid (ℰ.mapAffine e) ↔ K.IsLownerEllipsoid ℰ := by
  rw [isLownerEllipsoid_iff_convex_isMinimalEllipsoid,
    isLownerEllipsoid_iff_convex_isMinimalEllipsoid,
    coe_mapAffine, Ellipsoid.toSet_mapAffine,
    PaperLib.Convex.isMinimalEllipsoid_image_affineEquiv_iff]

/-- Forward affine equivariance of Löwner ellipsoids. -/
theorem IsLownerEllipsoid.mapAffine
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} {ℰ : Ellipsoid n}
    (h : K.IsLownerEllipsoid ℰ)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (K.mapAffine e).IsLownerEllipsoid (ℰ.mapAffine e) :=
  (isLownerEllipsoid_mapAffine_iff e K ℰ).2 h

private def negAffineEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toAffineEquiv
    { toFun := fun x ↦ -x
      invFun := fun x ↦ -x
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add
      map_smul' := fun r x ↦ (smul_neg r x).symm }

private theorem mapAffine_negAffineEquiv_of_isOriginSymmetric
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hSym : K.IsOriginSymmetric) :
    K.mapAffine (negAffineEquiv n) = K := by
  ext x
  change (∃ y ∈ K, -y = x) ↔ x ∈ K
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hSym.neg_mem hy, fun hx ↦ ⟨-x, hSym.neg_mem hx, neg_neg x⟩⟩

private theorem ellipsoid_mapAffine_negAffineEquiv (ℰ : Ellipsoid n) :
    ℰ.mapAffine (negAffineEquiv n) = ℰ.neg := by
  apply Ellipsoid.toSet_injective
  rw [Ellipsoid.toSet_mapAffine, Ellipsoid.toSet_neg]
  ext x
  change (∃ y ∈ ℰ.toSet, -y = x) ↔ -x ∈ ℰ.toSet
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, neg_neg], fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩

private theorem eq_zero_of_eq_neg {x : EuclideanSpace ℝ (Fin n)} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel x
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The John ellipsoid of an origin-symmetric convex body is centered at the origin. -/
theorem IsJohnEllipsoid.center_eq_zero_of_isOriginSymmetric
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} {ℰ : Ellipsoid n}
    (hSym : K.IsOriginSymmetric) (hJ : K.IsJohnEllipsoid ℰ) : ℰ.center = 0 := by
  have hneg : K.IsJohnEllipsoid ℰ.neg := by
    have h := hJ.mapAffine (negAffineEquiv n)
    rwa [mapAffine_negAffineEquiv_of_isOriginSymmetric hSym,
      ellipsoid_mapAffine_negAffineEquiv] at h
  exact eq_zero_of_eq_neg (congrArg Ellipsoid.center (hJ.unique hneg))

/-- The Löwner ellipsoid of an origin-symmetric convex body is centered at the origin. -/
theorem IsLownerEllipsoid.center_eq_zero_of_isOriginSymmetric
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} {ℰ : Ellipsoid n}
    (hSym : K.IsOriginSymmetric) (hL : K.IsLownerEllipsoid ℰ) : ℰ.center = 0 := by
  have hneg : K.IsLownerEllipsoid ℰ.neg := by
    have h := hL.mapAffine (negAffineEquiv n)
    rwa [mapAffine_negAffineEquiv_of_isOriginSymmetric hSym,
      ellipsoid_mapAffine_negAffineEquiv] at h
  exact eq_zero_of_eq_neg (congrArg Ellipsoid.center (hL.unique hneg))

private theorem isLownerEllipsoid_polar_of_isJohnEllipsoid
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hSym : K.IsOriginSymmetric)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    {ℰ : Ellipsoid n} (hc : ℰ.center = 0) (hJ : K.IsJohnEllipsoid ℰ) :
    (K.polarBody h0).IsLownerEllipsoid (ℰ.polar hc) := by
  have hsub_polar : K.polarBody h0 ≤ (ℰ.polar hc).toConvexBody := by
    rw [Ellipsoid.toConvexBody_polar]
    exact (polarBody_le_polarBody_iff h0 (ℰ.zero_mem_interior_toConvexBody hc)).2 hJ.1
  have h0_polar := K.zero_mem_interior_polarBody h0
  obtain ⟨ℱ, hℱ⟩ := exists_isLownerEllipsoid (K.polarBody h0) ⟨0, h0_polar⟩
  have hℱ0 : ℱ.center = 0 := hℱ.center_eq_zero_of_isOriginSymmetric (hSym.polarBody h0)
  have hle₁ : volume.real ℱ.toSet ≤ volume.real (ℰ.polar hc).toSet := hℱ.2 _ hsub_polar
  have hℱ_polar_sub : (ℱ.polar hℱ0).toConvexBody ≤ K := by
    rw [Ellipsoid.toConvexBody_polar, ← K.polarBody_polarBody h0]
    exact (polarBody_le_polarBody_iff (ℱ.zero_mem_interior_toConvexBody hℱ0) h0_polar).2 hℱ.1
  have hle₂ : volume.real (ℱ.polar hℱ0).toSet ≤ volume.real ℰ.toSet := hJ.2 _ hℱ_polar_sub
  have hprod_eq : volume.real ℰ.toSet * volume.real (ℰ.polar hc).toSet =
      volume.real ℱ.toSet * volume.real (ℱ.polar hℱ0).toSet := by
    rw [ℰ.volumeReal_mul_volumeReal_polar hc, ℱ.volumeReal_mul_volumeReal_polar hℱ0]
  have hℱ_pos : 0 < volume.real ℱ.toSet := ℱ.isEllipsoid_toSet.measureReal_pos volume
  have hℱp_pos : 0 < volume.real (ℱ.polar hℱ0).toSet :=
    (ℱ.polar hℱ0).isEllipsoid_toSet.measureReal_pos volume
  have hℰ_pos : 0 < volume.real ℰ.toSet := ℰ.isEllipsoid_toSet.measureReal_pos volume
  have hvol_eq : volume.real (ℰ.polar hc).toSet = volume.real ℱ.toSet := by nlinarith
  exact ⟨hsub_polar, fun ℱ' hℱ' ↦ hvol_eq.le.trans (hℱ.2 ℱ' hℱ')⟩

private theorem isJohnEllipsoid_polar_of_isLownerEllipsoid
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hSym : K.IsOriginSymmetric)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    {ℰ : Ellipsoid n} (hc : ℰ.center = 0) (hL : K.IsLownerEllipsoid ℰ) :
    (K.polarBody h0).IsJohnEllipsoid (ℰ.polar hc) := by
  have hsub_polar : (ℰ.polar hc).toConvexBody ≤ K.polarBody h0 := by
    rw [Ellipsoid.toConvexBody_polar]
    exact (polarBody_le_polarBody_iff (ℰ.zero_mem_interior_toConvexBody hc) h0).2 hL.1
  have h0_polar := K.zero_mem_interior_polarBody h0
  obtain ⟨ℱ, hℱ⟩ := exists_isJohnEllipsoid (K.polarBody h0) ⟨0, h0_polar⟩
  have hℱ0 : ℱ.center = 0 := hℱ.center_eq_zero_of_isOriginSymmetric (hSym.polarBody h0)
  have hle₁ : volume.real (ℰ.polar hc).toSet ≤ volume.real ℱ.toSet := hℱ.2 _ hsub_polar
  have hK_sub_ℱp : K ≤ (ℱ.polar hℱ0).toConvexBody := by
    rw [Ellipsoid.toConvexBody_polar, ← K.polarBody_polarBody h0]
    exact (polarBody_le_polarBody_iff h0_polar (ℱ.zero_mem_interior_toConvexBody hℱ0)).2 hℱ.1
  have hle₂ : volume.real ℰ.toSet ≤ volume.real (ℱ.polar hℱ0).toSet := hL.2 _ hK_sub_ℱp
  have hprod_eq : volume.real ℰ.toSet * volume.real (ℰ.polar hc).toSet =
      volume.real ℱ.toSet * volume.real (ℱ.polar hℱ0).toSet := by
    rw [ℰ.volumeReal_mul_volumeReal_polar hc, ℱ.volumeReal_mul_volumeReal_polar hℱ0]
  have hℱ_pos : 0 < volume.real ℱ.toSet := ℱ.isEllipsoid_toSet.measureReal_pos volume
  have hℱp_pos : 0 < volume.real (ℱ.polar hℱ0).toSet :=
    (ℱ.polar hℱ0).isEllipsoid_toSet.measureReal_pos volume
  have hℰ_pos : 0 < volume.real ℰ.toSet := ℰ.isEllipsoid_toSet.measureReal_pos volume
  have hvol_eq : volume.real (ℰ.polar hc).toSet = volume.real ℱ.toSet := by nlinarith
  exact ⟨hsub_polar, fun ℱ' hℱ' ↦ (hℱ.2 ℱ' hℱ').trans hvol_eq.ge⟩

/-- Polarity duality between John and Löwner ellipsoids of origin-symmetric convex bodies: `ℰ` is
the John ellipsoid of `K` if and only if `ℰ°` is the Löwner ellipsoid of `K°`. -/
theorem isJohnEllipsoid_iff_isLownerEllipsoid_polarBody
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hSym : K.IsOriginSymmetric)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    {ℰ : Ellipsoid n} (hc : ℰ.center = 0) :
    K.IsJohnEllipsoid ℰ ↔ (K.polarBody h0).IsLownerEllipsoid (ℰ.polar hc) := by
  refine ⟨isLownerEllipsoid_polar_of_isJohnEllipsoid hSym h0 hc, fun hL ↦ ?_⟩
  have h := isJohnEllipsoid_polar_of_isLownerEllipsoid (hSym.polarBody h0)
    (K.zero_mem_interior_polarBody h0) rfl hL
  rwa [K.polarBody_polarBody h0, ℰ.polar_polar hc] at h

/-- Dual polarity equivalence: `ℰ` is the Löwner ellipsoid of `K` if and only if `ℰ°` is the
John ellipsoid of `K°`. -/
theorem isLownerEllipsoid_iff_isJohnEllipsoid_polarBody
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hSym : K.IsOriginSymmetric)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    {ℰ : Ellipsoid n} (hc : ℰ.center = 0) :
    K.IsLownerEllipsoid ℰ ↔ (K.polarBody h0).IsJohnEllipsoid (ℰ.polar hc) := by
  refine ⟨isJohnEllipsoid_polar_of_isLownerEllipsoid hSym h0 hc, fun hJ ↦ ?_⟩
  have h := isLownerEllipsoid_polar_of_isJohnEllipsoid (hSym.polarBody h0)
    (K.zero_mem_interior_polarBody h0) rfl hJ
  rwa [K.polarBody_polarBody h0, ℰ.polar_polar hc] at h

end JohnLowner

/-! ### Non-vacuity witnesses and negative examples -/

section Witnesses

/-- Positive witness: the closed unit ball is its own John ellipsoid. -/
theorem isJohnEllipsoid_unitBall (n : ℕ) :
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one).IsJohnEllipsoid
      (Ellipsoid.unitBall n) := by
  rw [isJohnEllipsoid_iff_convex_isJohnEllipsoid, coe_closedBall, Ellipsoid.toSet_unitBall]
  exact Convex.isJohnEllipsoid_closedBall_one

/-- Positive witness: the closed unit ball is its own Löwner ellipsoid. -/
theorem isLownerEllipsoid_unitBall (n : ℕ) :
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one).IsLownerEllipsoid
      (Ellipsoid.unitBall n) := by
  rw [isLownerEllipsoid_iff_convex_isMinimalEllipsoid, coe_closedBall, Ellipsoid.toSet_unitBall]
  exact PaperLib.Convex.isMinimalEllipsoid_closedBall_one

/-- Every full-dimensional ellipsoid is its own John ellipsoid. -/
theorem Ellipsoid.isJohnEllipsoid_self {n : ℕ} (ℰ : Ellipsoid n) :
    ℰ.toConvexBody.IsJohnEllipsoid ℰ := by
  have h := (isJohnEllipsoid_unitBall n).mapAffine ℰ.affineEquiv
  have hK : (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one).mapAffine ℰ.affineEquiv =
      ℰ.toConvexBody := by
    apply SetLike.coe_injective
    rw [coe_mapAffine, coe_closedBall, Ellipsoid.coe_toConvexBody,
      ℰ.affineEquiv_image_closedBall]
  have hE : (Ellipsoid.unitBall n).mapAffine ℰ.affineEquiv = ℰ :=
    Ellipsoid.toSet_injective (by
      rw [Ellipsoid.toSet_mapAffine, Ellipsoid.toSet_unitBall, ℰ.affineEquiv_image_closedBall])
  rwa [hK, hE] at h

/-- Every full-dimensional ellipsoid is its own Löwner ellipsoid. -/
theorem Ellipsoid.isLownerEllipsoid_self {n : ℕ} (ℰ : Ellipsoid n) :
    ℰ.toConvexBody.IsLownerEllipsoid ℰ := by
  have h := (isLownerEllipsoid_unitBall n).mapAffine ℰ.affineEquiv
  have hK : (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one).mapAffine ℰ.affineEquiv =
      ℰ.toConvexBody := by
    apply SetLike.coe_injective
    rw [coe_mapAffine, coe_closedBall, Ellipsoid.coe_toConvexBody,
      ℰ.affineEquiv_image_closedBall]
  have hE : (Ellipsoid.unitBall n).mapAffine ℰ.affineEquiv = ℰ :=
    Ellipsoid.toSet_injective (by
      rw [Ellipsoid.toSet_mapAffine, Ellipsoid.toSet_unitBall, ℰ.affineEquiv_image_closedBall])
  rwa [hK, hE] at h

private def diagTwoThreeLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![2 * x 0, 3 * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- Concrete non-ball diagonal ellipsoid in `ℝ²` centered at `(1, -1)` with semi-axes `2` and
`3`. -/
def Ellipsoid.diagTwoThree : Ellipsoid 2 where
  center := WithLp.toLp 2 ![1, -1]
  linear := diagTwoThreeLin
  isSymmetric := fun x y ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, diagTwoThreeLin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  posDef := fun x hx ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, diagTwoThreeLin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
    · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1]

/-- The shaping determinant of `Ellipsoid.diagTwoThree` equals `6`. -/
theorem Ellipsoid.det_diagTwoThree : LinearMap.det Ellipsoid.diagTwoThree.linear = 6 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b Ellipsoid.diagTwoThree.linear =
      Matrix.diagonal ![2, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, LinearMap.toMatrix_apply, Ellipsoid.diagTwoThree, diagTwoThreeLin]
  rw [hmat, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_two]

/-- Positive non-ball witness: `Ellipsoid.diagTwoThree` is its own John ellipsoid. -/
theorem isJohnEllipsoid_diagTwoThree :
    Ellipsoid.diagTwoThree.toConvexBody.IsJohnEllipsoid Ellipsoid.diagTwoThree :=
  Ellipsoid.diagTwoThree.isJohnEllipsoid_self

/-- Positive non-ball witness: `Ellipsoid.diagTwoThree` is its own Löwner ellipsoid. -/
theorem isLownerEllipsoid_diagTwoThree :
    Ellipsoid.diagTwoThree.toConvexBody.IsLownerEllipsoid Ellipsoid.diagTwoThree :=
  Ellipsoid.diagTwoThree.isLownerEllipsoid_self

/-- Negative witness: the unit ball is not a John ellipsoid of the ball of radius `2` in `ℝ²`. -/
theorem not_isJohnEllipsoid_closedBall_two_unitBall :
    ¬ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ (by norm_num : (0 : ℝ) ≤ 2)).IsJohnEllipsoid
      (Ellipsoid.unitBall 2) := by
  intro hJ
  have h2pos : (0 : ℝ) < 2 := by norm_num
  let ℰ₂ : Ellipsoid 2 := Ellipsoid.ball (0 : EuclideanSpace ℝ (Fin 2)) h2pos
  have hsub : ℰ₂.toConvexBody ≤
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ (by norm_num : (0 : ℝ) ≤ 2) := fun x hx ↦ by
    simpa [ℰ₂, coe_closedBall] using hx
  have hle : volume.real ℰ₂.toSet ≤ volume.real (Ellipsoid.unitBall 2).toSet := hJ.2 ℰ₂ hsub
  rw [Ellipsoid.volumeReal_toSet, Ellipsoid.volumeReal_toSet] at hle
  have hdet₂ : LinearMap.det ℰ₂.linear = 4 := by
    simp only [ℰ₂, Ellipsoid.linear_ball, LinearMap.det_smul, LinearMap.det_id, mul_one,
      finrank_euclideanSpace_fin]
    norm_num
  have hdet₁ : LinearMap.det (Ellipsoid.unitBall 2).linear = 1 := by
    simp [Ellipsoid.linear_unitBall]
  have hvol_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Convex.isEllipsoid_closedBall_one.measureReal_pos volume
  rw [hdet₂, hdet₁] at hle
  linarith

end Witnesses

end ConvexBody
