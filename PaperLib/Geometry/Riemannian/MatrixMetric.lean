/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import Mathlib.Algebra.Order.Star.Real
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import PaperLib.Analysis.Calculus.GlobalInverse.HadamardLevy
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Matrix-Valued Riemannian Metrics on Euclidean Space

This module constructs `C^m` (in particular `C^∞`) Riemannian metrics on
`EuclideanSpace ℝ (Fin n)` from symmetric positive-definite matrix-valued fields
`g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ`, equips
`TauCeti.WithMetric (matrixRiemannianMetric ...)` with its induced Riemannian metric space
structure, and establishes:

* **Metric equivalence, completeness, and Hopf–Rinow**: under a uniform lower ellipticity bound
  `c_min * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, g x i j * v i * v j` (`0 < c_min`), the Riemannian distance
  dominates `√c_min * ‖x - y‖`, making `WithMetric (matrixRiemannianMetric ...)` proper and
  complete with `expDomain = Set.univ` and all-time maximal geodesics; under a uniform upper bound
  `≤ c_max * ‖v‖ ^ 2`, the Riemannian distance is at most `√c_max * ‖x - y‖`.
* **Coordinate gradient and inverse-matrix formulas**: for `A x = (g x)⁻¹`, the entries of `A` are
  `C^m`, and `mgradient` on `WithMetric (matrixRiemannianMetric ...)` satisfies
  `(∇_g f)_i = ∑ j, (g x)⁻¹ i j * ∂_j f`, `⟪∇_g f, ∇_g h⟫_g = ∑ i, ∑ j, (g x)⁻¹ i j * ∂_i f * ∂_j h`
  and `‖∇_g f‖_g ^ 2 = ∑ i, ∑ j, (g x)⁻¹ i j * ∂_i f * ∂_j f`.
* **Pullback-isometry and global diffeomorphism criterion**: if `Ψ : E_n → E_n` is `C^∞` and
  `JΨ(x) * (g x)⁻¹ * JΨ(x)ᵀ = 1` (equivalently `⟨∇_g Ψ_i, ∇_g Ψ_j⟩_g = δ_{ij}`), then `fderiv ℝ Ψ x`
  is everywhere invertible and pulls back the standard Euclidean metric to `g`; if moreover
  `Ψ x = x` outside a ball, `Ψ` is proper and hence a global `C^∞` diffeomorphism.

## Main declarations

* `TauCeti.Manifold.matrixBilinearForm`, `TauCeti.Manifold.matrixBilinearForm_def`,
  `TauCeti.Manifold.matrixBilinearForm_apply`,
  `TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin`: continuous bilinear form on
  `EuclideanSpace ℝ (Fin n)` represented by an `n × n` real matrix.
* `TauCeti.Manifold.matrix_posDef_iff_isSymm_and_sum_pos`,
  `TauCeti.Manifold.matrix_posDef_iff_isSymm_and_inner_pos`,
  `TauCeti.Manifold.contDiff_matrix_inv_entry`: `Matrix.PosDef` characterizations and `C^m`
  regularity of `(g x)⁻¹`.
* `TauCeti.Manifold.matrixRiemannianMetric`, `TauCeti.Manifold.matrixRiemannianMetric_def`,
  `TauCeti.Manifold.matrixRiemannianMetric_inner`,
  `TauCeti.Manifold.matrixRiemannianMetric_inner_eq_inner_toEuclideanLin`,
  `TauCeti.Manifold.matrixRiemannianMetric_const_one`: `C^m` Riemannian metric from a
  positive-definite matrix field.
* `TauCeti.Manifold.instMetricSpaceWithMetricMatrixRiemannianMetric`,
  `TauCeti.Manifold.dist_matrixRiemannianMetric_le`,
  `TauCeti.Manifold.dist_matrixRiemannianMetric_ge`,
  `TauCeti.Manifold.properSpace_withMetric_matrixRiemannianMetric`,
  `TauCeti.Manifold.completeSpace_withMetric_matrixRiemannianMetric`,
  `TauCeti.Manifold.expDomain_withMetric_matrixRiemannianMetric_eq_univ`,
  `TauCeti.Manifold.isGeodesicallyCompleteAt_withMetric_matrixRiemannianMetric`,
  `TauCeti.Manifold.geodesicInterval_withMetric_matrixRiemannianMetric_eq_univ`: metric equivalence,
  properness, completeness, and Hopf–Rinow geodesic completeness.
* `TauCeti.Manifold.mgradient_withMetric_matrixRiemannianMetric_coord`,
  `TauCeti.Manifold.inner_mgradient_withMetric_matrixRiemannianMetric`,
  `TauCeti.Manifold.norm_sq_mgradient_withMetric_matrixRiemannianMetric`: inverse-matrix coordinate
  formulas for `mgradient`.
* `TauCeti.Manifold.fderiv_isInvertible_and_inner_eq_of_inverse_matrix_jacobian`,
  `TauCeti.Manifold.pullback_riemannianMetricVectorSpace_eq_matrixRiemannianMetric`,
  `TauCeti.Manifold.isProperMap_of_eq_id_outside_ball`, `TauCeti.Manifold.toManifoldDiffeomorph`,
  `TauCeti.Manifold.isContDiffDiffeomorph_of_inverse_matrix_jacobian`,
  `TauCeti.Manifold.exists_diffeomorph_of_inverse_matrix_jacobian`,
  `TauCeti.Manifold.isContDiffDiffeomorph_of_orthonormal_mgradient`: pullback-isometry and
  Hadamard–Lévy global diffeomorphism criteria.
-/

public section
noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace TauCeti.Manifold

/-! ### Matrix Bilinear Forms and Smooth Matrix Inverses -/
section MatrixBilinearForm

variable {n : ℕ}

/-- The continuous bilinear form on `EuclideanSpace ℝ (Fin n)` associated with a real `n × n`
matrix `M`, given by `(v, w) ↦ ∑ i, ∑ j, M i j * v i * w j`. -/
def matrixBilinearForm (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, M i j • (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j)

/-- Definitional unfolding of `matrixBilinearForm`. -/
theorem matrixBilinearForm_def (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixBilinearForm M =
      ∑ i : Fin n, ∑ j : Fin n,
        M i j • (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j) := by
  rw [matrixBilinearForm]

/-- Coordinate evaluation of `matrixBilinearForm`. -/
@[simp, grind =]
theorem matrixBilinearForm_apply (M : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    matrixBilinearForm M v w = ∑ i : Fin n, ∑ j : Fin n, M i j * v i * w j := by
  rw [matrixBilinearForm_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `matrixBilinearForm M v w` equals the Euclidean inner product `⟪v, M w⟫`. -/
theorem matrixBilinearForm_eq_inner_toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    matrixBilinearForm M v w = inner ℝ v (Matrix.toEuclideanLin M w) := by
  rw [matrixBilinearForm_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (Matrix.toEuclideanLin M w) i = ∑ j : Fin n, M i j * w j := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [RCLike.inner_apply, conj_trivial, hcoord, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `matrixBilinearForm M` when `M` is symmetric. -/
theorem matrixBilinearForm_symm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (v w : EuclideanSpace ℝ (Fin n)) :
    matrixBilinearForm M v w = matrixBilinearForm M w v := by
  simp only [matrixBilinearForm_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := congrFun (congrFun hM i) j
  rw [hij]; ring

/-- Characterization of `Matrix.PosDef` on real `n × n` matrices via symmetry and strict positivity
of the coordinate quadratic form `∑ i, ∑ j, M i j * v i * v j` on `EuclideanSpace ℝ (Fin n)`. -/
theorem matrix_posDef_iff_isSymm_and_sum_pos (M : Matrix (Fin n) (Fin n) ℝ) :
    M.PosDef ↔
      M.IsSymm ∧ ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
        0 < ∑ i : Fin n, ∑ j : Fin n, M i j * v i * v j := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hH, hpos⟩ ↦ ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hH, fun v hv ↦ ?_⟩,
    fun ⟨hS, hpos⟩ ↦ ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hS, fun x hx ↦ ?_⟩⟩
  · have hv' : (v.ofLp : Fin n → ℝ) ≠ 0 := fun h0 ↦ hv (by ext i; exact congrFun h0 i)
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      using hpos hv'
  · let v : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm x
    have hv : v ≠ 0 := fun h0 ↦ hx (funext fun i ↦ congrArg (fun u : EuclideanSpace ℝ _ ↦ u i) h0)
    simpa [v, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      using hpos v hv

/-- Characterization of `Matrix.PosDef` on real `n × n` matrices via symmetry and strict positivity
of `⟪v, Matrix.toEuclideanLin M v⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
theorem matrix_posDef_iff_isSymm_and_inner_pos (M : Matrix (Fin n) (Fin n) ℝ) :
    M.PosDef ↔
      M.IsSymm ∧ ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
        0 < inner ℝ v (Matrix.toEuclideanLin M v) := by
  rw [matrix_posDef_iff_isSymm_and_sum_pos]
  exact and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ by
    rw [← matrixBilinearForm_eq_inner_toEuclideanLin, matrixBilinearForm_apply]

/-- Smoothness (`C^m`) of `x ↦ matrixBilinearForm (g x)` from entrywise `C^m` regularity of `g`. -/
theorem contDiff_matrixBilinearForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {g : E → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j)) :
    ContDiff ℝ m (fun x ↦ matrixBilinearForm (g x)) := by
  simpa [matrixBilinearForm_def] using
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hg i j).smul contDiff_const

/-- Entrywise `C^m` regularity of the matrix inverse `x ↦ (g x)⁻¹` for a matrix-valued map with
`C^m` entries and everywhere nonvanishing determinant. -/
theorem contDiff_matrix_inv_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {g : E → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j))
    (hdet : ∀ x, (g x).det ≠ 0) (i j : Fin n) :
    ContDiff ℝ m (fun x ↦ (g x)⁻¹ i j) := by
  have hupd : ∀ k l, ContDiff ℝ m (fun x ↦ (g x).updateRow j (Pi.single i (1 : ℝ)) k l) :=
    fun k l ↦ by
      by_cases hk : k = j
      · subst hk; simpa [Matrix.updateRow_self] using contDiff_const
      · simpa [Matrix.updateRow_ne hk] using hg k l
  have hadj : ContDiff ℝ m (fun x ↦ (g x).adjugate i j) := by
    simpa [Matrix.adjugate_apply] using ContDiff.matrix_det hupd
  simpa [Matrix.inv_def, smul_eq_mul] using ((ContDiff.matrix_det hg).inv hdet).mul hadj

end MatrixBilinearForm

/-! ### Matrix-Valued Riemannian Metric on `EuclideanSpace ℝ (Fin n)` -/

section MatrixMetricDef

variable {n : ℕ} {m : ℕ∞ω}

/-- The `C^m` Riemannian metric on `EuclideanSpace ℝ (Fin n)` defined by a matrix-valued field
`g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ` with `C^m` entries and positive-definite
values `g x` at every point `x`. -/
def matrixRiemannianMetric
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j))
    (hg_pos : ∀ x, (g x).PosDef) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) where
  inner x := (matrixBilinearForm (g x)).bilinearComp
    (NormedSpace.fromTangentSpace x).toContinuousLinearMap
    (NormedSpace.fromTangentSpace x).toContinuousLinearMap
  symm x _ _ := matrixBilinearForm_symm (hg_pos x).isHermitian _ _
  pos x v hv := by
    simpa only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
      matrixBilinearForm_apply] using
      ((matrix_posDef_iff_isSymm_and_sum_pos (g x)).1 (hg_pos x)).2 _ (by simpa using hv)
  isVonNBounded x := by
    have hE : Bornology.IsVonNBounded ℝ
        {v : EuclideanSpace ℝ (Fin n) | matrixBilinearForm (g x) v v < 1} :=
      (matrixBilinearForm (g x)).isVonNBounded_setOf_lt_one_of_pos fun v hv ↦ by
        simpa only [matrixBilinearForm_apply] using
          ((matrix_posDef_iff_isSymm_and_sum_pos (g x)).1 (hg_pos x)).2 v hv
    refine (hE.image (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap).subset ?_
    exact fun v hv ↦ ⟨NormedSpace.fromTangentSpace x v, by simpa using hv, by simp⟩
  contMDiff x := by
    rw [contMDiffAt_section_iff]
    refine (contDiff_matrixBilinearForm hg_smooth).contDiffAt.contMDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
    ext v w; dsimp only
    rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := x) (x := y) (by simp)]
    have hcc (z : EuclideanSpace ℝ (Fin n)) :
        tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x y y z = z :=
      tangentCoordChange_self (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (x := y) (by simp)
    rw [hcc v, hcc w]; rfl

/-- Definitional unfolding of the fiberwise bilinear form of `matrixRiemannianMetric`. -/
theorem matrixRiemannianMetric_def
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j))
    (hg_pos : ∀ x, (g x).PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    (matrixRiemannianMetric g hg_smooth hg_pos).inner x =
      (matrixBilinearForm (g x)).bilinearComp
        (NormedSpace.fromTangentSpace x).toContinuousLinearMap
        (NormedSpace.fromTangentSpace x).toContinuousLinearMap := by
  rw [matrixRiemannianMetric]

/-- Coordinate inner-product formula for `matrixRiemannianMetric`. -/
@[simp, grind =]
theorem matrixRiemannianMetric_inner
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j))
    (hg_pos : ∀ x, (g x).PosDef) (x : EuclideanSpace ℝ (Fin n))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    (matrixRiemannianMetric g hg_smooth hg_pos).inner x v w =
      ∑ i : Fin n, ∑ j : Fin n,
        g x i j * (NormedSpace.fromTangentSpace x v) i * (NormedSpace.fromTangentSpace x w) j := by
  rw [matrixRiemannianMetric_def]; exact matrixBilinearForm_apply (g x) _ _

/-- Evaluation of `matrixRiemannianMetric` in terms of `Matrix.toEuclideanLin`. -/
theorem matrixRiemannianMetric_inner_eq_inner_toEuclideanLin
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j))
    (hg_pos : ∀ x, (g x).PosDef) (x : EuclideanSpace ℝ (Fin n))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    (matrixRiemannianMetric g hg_smooth hg_pos).inner x v w =
      inner ℝ (NormedSpace.fromTangentSpace x v)
        (Matrix.toEuclideanLin (g x) (NormedSpace.fromTangentSpace x w)) := by
  rw [matrixRiemannianMetric_def]; exact matrixBilinearForm_eq_inner_toEuclideanLin (g x) _ _

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
  ext i; simp [Matrix.toEuclideanLin]

/-- The constant identity matrix field `x ↦ 1` yields the standard Euclidean Riemannian metric on
`EuclideanSpace ℝ (Fin n)`. -/
theorem matrixRiemannianMetric_const_one :
    matrixRiemannianMetric (m := m)
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one) =
      (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE le_top := by
  ext x v w
  rw [matrixRiemannianMetric_inner_eq_inner_toEuclideanLin, ContMDiffRiemannianMetric.ofLE_inner,
    toEuclideanLin_one_apply]; rfl

end MatrixMetricDef

/-! ### `WithMetric` Carrier, Metric Equivalence, Completeness, and Hopf–Rinow -/

section MetricEquivalenceAndHopfRinow

variable {n : ℕ} {m : ℕ∞ω}
  {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j)}
  {hg_pos : ∀ x, (g x).PosDef}

/-- `WithMetric (matrixRiemannianMetric ...)` is regular (`RegularSpace`). -/
instance instRegularSpaceWithMetricMatrixRiemannianMetric :
    RegularSpace (WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) :=
  (WithMetric.homeomorph (matrixRiemannianMetric g hg_smooth hg_pos)).isInducing.regularSpace

/-- `WithMetric (matrixRiemannianMetric ...)` is `T₀`. -/
instance instT0SpaceWithMetricMatrixRiemannianMetric :
    T0Space (WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) :=
  (WithMetric.homeomorph (matrixRiemannianMetric g hg_smooth hg_pos)).isEmbedding.t0Space

/-- `WithMetric (matrixRiemannianMetric ...)` is connected. -/
instance instConnectedSpaceWithMetricMatrixRiemannianMetric :
    ConnectedSpace (WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) :=
  (WithMetric.homeomorph (matrixRiemannianMetric g hg_smooth hg_pos)).symm.surjective.connectedSpace
    (WithMetric.homeomorph (matrixRiemannianMetric g hg_smooth hg_pos)).symm.continuous

/-- The Riemannian metric space structure on `WithMetric (matrixRiemannianMetric ...)`, induced by
`TauCeti.MetricSpace.ofRiemannianMetric` and sharing the manifold topology definitionally. -/
@[reducible]
instance instMetricSpaceWithMetricMatrixRiemannianMetric :
    MetricSpace (WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) _

/-- `WithMetric (matrixRiemannianMetric ...)` equipped with its induced Riemannian metric space
structure satisfies `IsRiemannianManifold`. -/
instance instIsRiemannianManifoldWithMetricMatrixRiemannianMetric :
    IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) := inferInstance

private lemma fromTangentSpace_mfderiv_ofWithMetric
    (p : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p) :
    NormedSpace.fromTangentSpace p.ofWithMetric
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          WithMetric.ofWithMetric p v) =
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p v := by
  rw [WithMetric.mfderiv_ofWithMetric_apply]; rfl

/-- Fiberwise Riemannian inner product on `WithMetric (matrixRiemannianMetric ...)` read through
`tangentSpaceCastModel`. -/
theorem inner_withMetric_matrixRiemannianMetric
    (p : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p) :
    inner ℝ v w =
      ∑ i : Fin n, ∑ j : Fin n,
        g p.ofWithMetric i j *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p v) i *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p w) j := by
  rw [WithMetric.inner_def, matrixRiemannianMetric_inner,
    fromTangentSpace_mfderiv_ofWithMetric, fromTangentSpace_mfderiv_ofWithMetric]

/-- Squared Riemannian norm on `WithMetric (matrixRiemannianMetric ...)` read through
`tangentSpaceCastModel`. -/
theorem norm_sq_withMetric_matrixRiemannianMetric
    (p : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p) :
    ‖v‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        g p.ofWithMetric i j *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p v) i *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p v) j := by
  rw [← real_inner_self_eq_norm_sq, inner_withMetric_matrixRiemannianMetric]

private lemma mfderivWithin_ofWithMetric_eq
    (γ : ℝ → WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) (s : Set ℝ) (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ s t 1) =
      fderivWithin ℝ (WithMetric.ofWithMetric ∘ γ) s t 1 := by
  let gM := matrixRiemannianMetric g hg_smooth hg_pos
  have hcomp : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) t γ =
      WithMetric.ofWithMetric ∘ γ := funext fun _ ↦ by simp [writtenInExtChartAt]
  have hset : (extChartAt 𝓘(ℝ, ℝ) t).symm ⁻¹' s ∩ range 𝓘(ℝ, ℝ) = s := by simp [extChartAt]
  by_cases h : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ s t
  · simp only [mfderivWithin, h, ↓reduceIte, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rw [hcomp, hset]; rfl
  · have h' : ¬ DifferentiableWithinAt ℝ (WithMetric.ofWithMetric ∘ γ) s t := fun hd ↦ h <| by
      rw [mdifferentiableWithinAt_iff]
      have hcont : ContinuousWithinAt γ s t := by
        simpa [Function.comp_def, WithMetric.toWithMetric_ofWithMetric] using
          (WithMetric.continuous_toWithMetric (g := gM)).continuousAt.comp_continuousWithinAt
            hd.continuousWithinAt
      refine ⟨hcont, ?_⟩
      change DifferentiableWithinAt ℝ (writtenInExtChartAt _ _ t γ) _ _
      rwa [hcomp, hset]
    rw [mfderivWithin_zero_of_not_mdifferentiableWithinAt h,
      fderivWithin_zero_of_not_differentiableWithinAt h']
    simp

/-- Upper metric equivalence bound: if `∑ i, ∑ j, g x i j * v i * v j ≤ c_max * ‖v‖ ^ 2`
uniformly with `0 ≤ c_max`, then the Riemannian distance on
`WithMetric (matrixRiemannianMetric ...)` is bounded above by `√c_max * ‖x - y‖`. -/
theorem dist_matrixRiemannianMetric_le {c_max : ℝ} (hc_max : 0 ≤ c_max)
    (h_high : ∀ x v : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, ∑ j : Fin n, g x i j * v i * v j ≤ c_max * ‖v‖ ^ 2)
    (x y : EuclideanSpace ℝ (Fin n)) :
    dist (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x)
        (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) y) ≤
      Real.sqrt c_max * ‖x - y‖ := by
  let gM := matrixRiemannianMetric g hg_smooth hg_pos
  have hed : edist (WithMetric.toWithMetric gM x) (WithMetric.toWithMetric gM y) ≤
      ENNReal.ofReal (Real.sqrt c_max * ‖y - x‖) := by
    refine TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (f := WithMetric.toWithMetric gM)
      (fun z _ ↦ WithMetric.contMDiff_toWithMetric.contMDiffAt) fun z _ ↦ ?_
    let w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z :=
      (NormedSpace.fromTangentSpace z).symm (y - x)
    have hcast : tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (WithMetric.toWithMetric gM z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (WithMetric.toWithMetric gM) z w) = y - x := by
      rw [WithMetric.mfderiv_toWithMetric_apply]
      exact (NormedSpace.fromTangentSpace z).apply_symm_apply (y - x)
    have hsq : ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (WithMetric.toWithMetric gM) z w‖ ^ 2 ≤ (Real.sqrt c_max * ‖y - x‖) ^ 2 := by
      rw [norm_sq_withMetric_matrixRiemannianMetric, hcast, mul_pow, Real.sq_sqrt hc_max]
      exact h_high z (y - x)
    have hnn : 0 ≤ Real.sqrt c_max * ‖y - x‖ := by positivity
    change ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (WithMetric.toWithMetric gM) z w‖ ≤ Real.sqrt c_max * ‖y - x‖
    nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (WithMetric.toWithMetric gM) z w)]
  rw [dist_edist, norm_sub_rev x y]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans
    (ENNReal.toReal_ofReal (by positivity)).le

/-- Lower metric equivalence bound: if `c_min * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, g x i j * v i * v j`
uniformly with `0 ≤ c_min`, then the Riemannian distance on
`WithMetric (matrixRiemannianMetric ...)` is bounded below by `√c_min * ‖x - y‖`. -/
theorem dist_matrixRiemannianMetric_ge {c_min : ℝ} (hc_min : 0 ≤ c_min)
    (h_low : ∀ x v : EuclideanSpace ℝ (Fin n),
      c_min * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, g x i j * v i * v j)
    (x y : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt c_min * ‖x - y‖ ≤
      dist (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x)
        (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) y) := by
  let gM := matrixRiemannianMetric g hg_smooth hg_pos
  have hed : ENNReal.ofReal (Real.sqrt c_min * ‖x - y‖) ≤
      edist (WithMetric.toWithMetric gM x) (WithMetric.toWithMetric gM y) := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))]
    refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    let e : ℝ → EuclideanSpace ℝ (Fin n) := WithMetric.ofWithMetric ∘ γ
    have he : ContDiffOn ℝ 1 e (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.1 (WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγ)
    have hcont_d := he.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hFTC : ∫ t in (0 : ℝ)..1, derivWithin e (Icc 0 1) t = e 1 - e 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one he.continuousOn
        (fun t ht ↦ ((he.differentiableOn one_ne_zero t
          (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (hcont_d.intervalIntegrable_of_Icc zero_le_one)
    have hnorm_le : ‖x - y‖ ≤ ∫ t in (0 : ℝ)..1, ‖derivWithin e (Icc 0 1) t‖ := by
      have hxy : e 1 - e 0 = y - x := by simp [e, hγ0, hγ1]
      rw [norm_sub_rev, ← hxy, ← hFTC]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hint_Ioc : IntegrableOn (fun t ↦ Real.sqrt c_min * ‖derivWithin e (Icc 0 1) t‖)
        (Ioc 0 1) volume :=
      (hcont_d.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
    have hmul_le : ENNReal.ofReal (Real.sqrt c_min * ‖x - y‖) ≤
        ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt c_min * ‖derivWithin e (Icc 0 1) t‖) := by
      have hsc : Real.sqrt c_min * ‖x - y‖ ≤
          ∫ t in (0 : ℝ)..1, Real.sqrt c_min * ‖derivWithin e (Icc 0 1) t‖ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg c_min)
      refine (ENNReal.ofReal_le_ofReal hsc).trans ?_
      rw [intervalIntegral.integral_of_le zero_le_one,
        ofReal_integral_eq_lintegral_ofReal hint_Ioc
          (ae_of_all _ fun _ ↦ mul_nonneg (Real.sqrt_nonneg c_min) (norm_nonneg _)),
        restrict_Ioc_eq_restrict_Icc]
    rw [pathELength_eq_lintegral_mfderivWithin_Icc]
    refine hmul_le.trans (setLIntegral_mono' measurableSet_Icc fun t _ ↦ ?_)
    rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    set v := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ (Icc 0 1) t 1
    have hsq : (Real.sqrt c_min * ‖derivWithin e (Icc 0 1) t‖) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_sq_withMetric_matrixRiemannianMetric, mul_pow, Real.sq_sqrt hc_min,
        mfderivWithin_ofWithMetric_eq, fderivWithin_derivWithin]
      exact h_low (γ t).ofWithMetric (derivWithin e (Icc 0 1) t)
    have hnn : 0 ≤ Real.sqrt c_min * ‖derivWithin e (Icc 0 1) t‖ := by positivity
    nlinarith [norm_nonneg v]
  rw [dist_edist]
  exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
    (ENNReal.toReal_mono (edist_ne_top _ _) hed)

/-- Under a uniform positive lower ellipticity bound `0 < c_min`,
`WithMetric (matrixRiemannianMetric ...)` is a proper metric space. -/
theorem properSpace_withMetric_matrixRiemannianMetric {c_min : ℝ} (hc_min : 0 < c_min)
    (h_low : ∀ x v : EuclideanSpace ℝ (Fin n),
      c_min * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, g x i j * v i * v j) :
    ProperSpace (WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) := by
  let gM := matrixRiemannianMetric g hg_smooth hg_pos
  refine ⟨fun p r ↦ ?_⟩
  have hK : IsCompact ((WithMetric.homeomorph gM) ⁻¹'
      Metric.closedBall p.ofWithMetric (r / Real.sqrt c_min)) :=
    (WithMetric.homeomorph gM).isCompact_preimage.2 (isCompact_closedBall _ _)
  refine hK.of_isClosed_subset Metric.isClosed_closedBall fun q hq ↦ ?_
  have hge := dist_matrixRiemannianMetric_ge (hg_smooth := hg_smooth) (hg_pos := hg_pos)
    hc_min.le h_low q.ofWithMetric p.ofWithMetric
  simp only [WithMetric.toWithMetric_ofWithMetric] at hge
  rw [Set.mem_preimage, WithMetric.coe_homeomorph, Metric.mem_closedBall, dist_eq_norm,
    le_div_iff₀ (Real.sqrt_pos.2 hc_min), mul_comm]
  exact hge.trans (Metric.mem_closedBall.1 hq)

/-- Under a uniform positive lower ellipticity bound `0 < c_min`,
`WithMetric (matrixRiemannianMetric ...)` is a complete metric space. -/
theorem completeSpace_withMetric_matrixRiemannianMetric {c_min : ℝ} (hc_min : 0 < c_min)
    (h_low : ∀ x v : EuclideanSpace ℝ (Fin n),
      c_min * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, g x i j * v i * v j) :
    CompleteSpace (WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) :=
  have := properSpace_withMetric_matrixRiemannianMetric (hg_smooth := hg_smooth)
    (hg_pos := hg_pos) hc_min h_low
  complete_of_proper

/-- Hopf–Rinow consequence: for a smooth (`C^∞`) matrix metric with a uniform positive lower
ellipticity bound `0 < c_min`, the exponential map domain at every point is `Set.univ`. -/
theorem expDomain_withMetric_matrixRiemannianMetric_eq_univ
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {hg_smooth : ∀ i j, ContDiff ℝ ∞ (fun x ↦ g x i j)}
    {hg_pos : ∀ x, (g x).PosDef} {c_min : ℝ} (hc_min : 0 < c_min)
    (h_low : ∀ x v : EuclideanSpace ℝ (Fin n),
      c_min * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, g x i j * v i * v j)
    (p : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) :
    expDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) p = univ :=
  ((tfae_expDomain_eq_univ (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p).out 2 1).1
    (properSpace_withMetric_matrixRiemannianMetric hc_min h_low)

/-- Hopf–Rinow consequence: for a smooth (`C^∞`) matrix metric with a uniform positive lower
ellipticity bound `0 < c_min`, every maximal geodesic leaving `p` is defined for all time. -/
theorem isGeodesicallyCompleteAt_withMetric_matrixRiemannianMetric
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {hg_smooth : ∀ i j, ContDiff ℝ ∞ (fun x ↦ g x i j)}
    {hg_pos : ∀ x, (g x).PosDef} {c_min : ℝ} (hc_min : 0 < c_min)
    (h_low : ∀ x v : EuclideanSpace ℝ (Fin n),
      c_min * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, g x i j * v i * v j)
    (p : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) :
    IsGeodesicallyCompleteAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) p :=
  expDomain_eq_univ_iff.1 (expDomain_withMetric_matrixRiemannianMetric_eq_univ hc_min h_low p)

/-- Hopf–Rinow consequence: for a smooth (`C^∞`) matrix metric with a uniform positive lower
ellipticity bound `0 < c_min`, every maximal geodesic interval is `Set.univ`. -/
theorem geodesicInterval_withMetric_matrixRiemannianMetric_eq_univ
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {hg_smooth : ∀ i j, ContDiff ℝ ∞ (fun x ↦ g x i j)}
    {hg_pos : ∀ x, (g x).PosDef} {c_min : ℝ} (hc_min : 0 < c_min)
    (h_low : ∀ x v : EuclideanSpace ℝ (Fin n),
      c_min * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, g x i j * v i * v j)
    (p : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p) :
    geodesicInterval 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) p v = univ := by
  rw [geodesicInterval_eq_preimage_expDomain,
    expDomain_withMetric_matrixRiemannianMetric_eq_univ hc_min h_low p, preimage_univ]

end MetricEquivalenceAndHopfRinow

/-! ### Coordinate Gradient and Inverse-Matrix Formulas -/

section CoordinateGradient

variable {n : ℕ} {m : ℕ∞ω}
  {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j)}
  {hg_pos : ∀ x, (g x).PosDef}

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k; simp [EuclideanSpace.single, Pi.single_apply]

/-- Coordinate formula for the Riemannian gradient `mgradient` on
`WithMetric (matrixRiemannianMetric ...)` in terms of the inverse metric matrix `(g x)⁻¹`. -/
theorem mgradient_withMetric_matrixRiemannianMetric_coord
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x)
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (f ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x))) i =
      ∑ j : Fin n, (g x)⁻¹ i j * fderiv ℝ f x (EuclideanSpace.single j 1) := by
  let p := WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x
  let vE := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p
    (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f ∘ WithMetric.ofWithMetric) p)
  have hmul : ∀ k : Fin n, (g x *ᵥ vE.ofLp) k = fderiv ℝ f x (EuclideanSpace.single k 1) := by
    intro k
    let wk := (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).symm
      (EuclideanSpace.single k 1)
    have hinner := inner_mgradient (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (f := f ∘ WithMetric.ofWithMetric) (x := p) wk
    rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      fromTangentSpace_mfderiv_ofWithMetric, inner_withMetric_matrixRiemannianMetric,
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).apply_symm_apply] at hinner
    have hsym : (g x).IsSymm := (hg_pos x).isHermitian
    have hsum : (∑ a : Fin n, ∑ b : Fin n, g x a b * vE a * (EuclideanSpace.single k (1 : ℝ)) b) =
        (g x *ᵥ vE.ofLp) k := by
      simp only [EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hka : g x a k = g x k a := congrFun (congrFun hsym k) a
      rw [hka]
    exact hsum.symm.trans hinner
  have hdet : IsUnit (g x).det := (Matrix.isUnit_iff_isUnit_det (g x)).1 (hg_pos x).isUnit
  have hvec : (g x)⁻¹ *ᵥ (g x *ᵥ vE.ofLp) = vE.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [← congrFun hvec i]
  change ∑ j : Fin n, (g x)⁻¹ i j * (g x *ᵥ vE.ofLp) j = _
  simp_rw [hmul]

/-- Riemannian inner product of the gradients of two functions on
`WithMetric (matrixRiemannianMetric ...)` in terms of the inverse metric matrix `(g x)⁻¹`. -/
theorem inner_mgradient_withMetric_matrixRiemannianMetric
    (f h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x))
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (h ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x)) =
      ∑ i : Fin n, ∑ j : Fin n,
        (g x)⁻¹ i j *
          fderiv ℝ f x (EuclideanSpace.single i 1) *
          fderiv ℝ h x (EuclideanSpace.single j 1) := by
  let p := WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x
  let wE := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p
    (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (h ∘ WithMetric.ofWithMetric) p)
  rw [inner_mgradient, WithMetric.mvfderiv_comp_ofWithMetric_apply, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    fromTangentSpace_mfderiv_ofWithMetric]
  change fderiv ℝ f x wE = _
  conv_lhs => rw [euclideanSpace_eq_sum_single wE]
  rw [map_sum]; simp only [map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show wE i = _ from mgradient_withMetric_matrixRiemannianMetric_coord h x i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Squared Riemannian norm of the gradient of a function on
`WithMetric (matrixRiemannianMetric ...)` in terms of the inverse metric matrix `(g x)⁻¹`. -/
theorem norm_sq_mgradient_withMetric_matrixRiemannianMetric
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x)‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        (g x)⁻¹ i j *
          fderiv ℝ f x (EuclideanSpace.single i 1) *
          fderiv ℝ f x (EuclideanSpace.single j 1) := by
  rw [← real_inner_self_eq_norm_sq, inner_mgradient_withMetric_matrixRiemannianMetric]

end CoordinateGradient

/-! ### Pullback-Isometry and Global Diffeomorphism Criterion -/

section PullbackDiffeomorphism

variable {n : ℕ}

private def jacobianMatrix (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i a ↦ fderiv ℝ (fun y ↦ Ψ y i) x (EuclideanSpace.single a 1)

private lemma fderiv_apply_eq_jacobianMatrix_mulVec
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hΨ : DifferentiableAt ℝ Ψ x) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ Ψ x v) i = (jacobianMatrix Ψ x *ᵥ v.ofLp) i := by
  have hproj : HasFDerivAt (fun y ↦ Ψ y i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ Ψ x)) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hΨ.hasFDerivAt
  rw [show (fderiv ℝ Ψ x v) i = fderiv ℝ (fun y ↦ Ψ y i) x v from hproj.fderiv.symm ▸ rfl]
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum]; simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, jacobianMatrix,
    Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- If `Ψ : E_n → E_n` is differentiable everywhere and its Jacobian satisfies
`JΨ(x) * (g x)⁻¹ * JΨ(x)ᵀ = 1` for a positive-definite matrix `g x`, then `fderiv ℝ Ψ x` is
invertible and pulls back the Euclidean inner product to `g x`. -/
theorem fderiv_isInvertible_and_inner_eq_of_inverse_matrix_jacobian
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg_pos : ∀ x, (g x).PosDef)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : ∀ x, DifferentiableAt ℝ Ψ x)
    (h_orth : ∀ (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      ∑ a : Fin n, ∑ b : Fin n,
        (g x)⁻¹ a b *
          fderiv ℝ (fun y ↦ Ψ y i) x (EuclideanSpace.single a 1) *
          fderiv ℝ (fun y ↦ Ψ y j) x (EuclideanSpace.single b 1) =
        if i = j then 1 else 0) :
    (∀ x, (fderiv ℝ Ψ x).IsInvertible) ∧
      ∀ (x v w : EuclideanSpace ℝ (Fin n)),
        inner ℝ (fderiv ℝ Ψ x v) (fderiv ℝ Ψ x w) =
          ∑ i : Fin n, ∑ j : Fin n, g x i j * v i * w j := by
  have h_jtj : ∀ x, (jacobianMatrix Ψ x)ᵀ * jacobianMatrix Ψ x = g x := fun x ↦ by
    let J := jacobianMatrix Ψ x
    have hJAJt : J * ((g x)⁻¹ * Jᵀ) = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, J, jacobianMatrix,
        Matrix.of_apply, ← h_orth x i j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hAJtJ : ((g x)⁻¹ * Jᵀ) * J = 1 := by
      rw [← Matrix.inv_eq_right_inv hJAJt,
        Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hJAJt)]
    have hdet : IsUnit (g x).det := (Matrix.isUnit_iff_isUnit_det (g x)).1 (hg_pos x).isUnit
    calc
      Jᵀ * J = (g x * (g x)⁻¹) * (Jᵀ * J) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      _ = g x * (((g x)⁻¹ * Jᵀ) * J) := by simp only [Matrix.mul_assoc]
      _ = g x := by rw [hAJtJ, Matrix.mul_one]
  have hinner : ∀ (x v w : EuclideanSpace ℝ (Fin n)),
      inner ℝ (fderiv ℝ Ψ x v) (fderiv ℝ Ψ x w) =
        ∑ i : Fin n, ∑ j : Fin n, g x i j * v i * w j := fun x v w ↦ by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    have hrew : ∑ k : Fin n, (fderiv ℝ Ψ x w) k * (fderiv ℝ Ψ x v) k =
        ∑ k : Fin n, (jacobianMatrix Ψ x *ᵥ w.ofLp) k * (jacobianMatrix Ψ x *ᵥ v.ofLp) k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [fderiv_apply_eq_jacobianMatrix_mulVec (hΨ x) w k,
          fderiv_apply_eq_jacobianMatrix_mulVec (hΨ x) v k]
    rw [hrew, ← h_jtj x]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    trans ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        jacobianMatrix Ψ x k i * jacobianMatrix Ψ x k j * v i * w j
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_mul, Finset.sum_mul]
  refine ⟨fun x ↦ ?_, hinner⟩
  have hinj : Injective (fderiv ℝ Ψ x) := (injective_iff_map_eq_zero _).2 fun v hv ↦ by
    by_contra hv0
    have h0 : inner ℝ (fderiv ℝ Ψ x v) (fderiv ℝ Ψ x v) = 0 := by rw [hv, inner_zero_left]
    linarith [hinner x v v, ((matrix_posDef_iff_isSymm_and_sum_pos (g x)).1 (hg_pos x)).2 v hv0]
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ Ψ x).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv, by ext v; rfl⟩

/-- Pullback-metric form of `fderiv_isInvertible_and_inner_eq_of_inverse_matrix_jacobian`:
pulling back the standard Euclidean metric `riemannianMetricVectorSpace` along `Ψ` recovers
`matrixRiemannianMetric g hg_smooth hg_pos`. -/
theorem pullback_riemannianMetricVectorSpace_eq_matrixRiemannianMetric
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg_smooth : ∀ i j, ContDiff ℝ ∞ (fun x ↦ g x i j))
    (hg_pos : ∀ x, (g x).PosDef)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : ContDiff ℝ ∞ Ψ)
    (h_orth : ∀ (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      ∑ a : Fin n, ∑ b : Fin n,
        (g x)⁻¹ a b *
          fderiv ℝ (fun y ↦ Ψ y i) x (EuclideanSpace.single a 1) *
          fderiv ℝ (fun y ↦ Ψ y j) x (EuclideanSpace.single b 1) =
        if i = j then 1 else 0) :
    let hinj : ∀ x, Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Ψ x) := fun x ↦ by
      rw [mfderiv_eq_fderiv]
      obtain ⟨e, he⟩ := (fderiv_isInvertible_and_inner_eq_of_inverse_matrix_jacobian hg_pos
        (hΨ.differentiable (by simp)) h_orth).1 x
      exact he ▸ e.injective
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE le_top).pullback Ψ
        (hΨ.contMDiff.of_le (by simp)) hinj =
      matrixRiemannianMetric g hg_smooth hg_pos := by
  ext x v w
  rw [ContMDiffRiemannianMetric.pullback_inner, ContMDiffRiemannianMetric.ofLE_inner,
    matrixRiemannianMetric_inner, mfderiv_eq_fderiv]
  exact (fderiv_isInvertible_and_inner_eq_of_inverse_matrix_jacobian hg_pos
    (hΨ.differentiable (by simp)) h_orth).2 x
    (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w)

/-- Any continuous self-map of a finite-dimensional real normed space that coincides with the
identity outside a ball of radius `R` is a proper map. -/
theorem isProperMap_of_eq_id_outside_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ψ : E → E} (hΨ : Continuous Ψ)
    (h_id : ∃ R : ℝ, ∀ x : E, R < ‖x‖ → Ψ x = x) :
    IsProperMap Ψ := by
  rw [isProperMap_iff_preimage_isBounded_of_finiteDimensional ℝ hΨ]
  obtain ⟨R, hR⟩ := h_id
  intro B hB
  obtain ⟨M, hM⟩ := hB.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := max R M)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hle : ‖x‖ ≤ R
  · exact hle.trans (le_max_left R M)
  · push Not at hle
    have hxM : ‖x‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM (by simpa [hR x hle] using hx)
    exact hxM.trans (le_max_right R M)

/-- Promote `IsContDiffDiffeomorph ℝ m f` between real normed spaces to a bundled manifold
diffeomorphism `E ≃ₘ^m⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F` with underlying function `f`. -/
def toManifoldDiffeomorph {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ∞ω} {f : E → F}
    (hf : IsContDiffDiffeomorph ℝ m f) :
    E ≃ₘ^m⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F where
  toEquiv := hf.toContDiffDiffeomorph.toHomeomorph.toEquiv
  contMDiff_toFun := hf.toContDiffDiffeomorph.contDiff.contMDiff
  contMDiff_invFun := hf.toContDiffDiffeomorph.contDiff_symm.contMDiff

/-- Coercing `toManifoldDiffeomorph hf` to a function recovers `f`. -/
@[simp, grind =]
theorem coe_toManifoldDiffeomorph {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ∞ω} {f : E → F}
    (hf : IsContDiffDiffeomorph ℝ m f) :
    ⇑(toManifoldDiffeomorph hf) = f := by
  rfl

/-- Global `C^∞` diffeomorphism criterion from `g`-orthonormal coordinate gradients and compactly
supported deviation from the identity (`Ψ x = x` for `‖x‖ > R`). -/
theorem isContDiffDiffeomorph_of_inverse_matrix_jacobian
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg_pos : ∀ x, (g x).PosDef)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : ContDiff ℝ ∞ Ψ)
    (h_orth : ∀ (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      ∑ a : Fin n, ∑ b : Fin n,
        (g x)⁻¹ a b *
          fderiv ℝ (fun y ↦ Ψ y i) x (EuclideanSpace.single a 1) *
          fderiv ℝ (fun y ↦ Ψ y j) x (EuclideanSpace.single b 1) =
        if i = j then 1 else 0)
    (h_id : ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), R < ‖x‖ → Ψ x = x) :
    IsContDiffDiffeomorph ℝ ∞ Ψ :=
  (isContDiffDiffeomorph_iff_isProperMap_of_finiteDimensional (by simp) hΨ
    (fderiv_isInvertible_and_inner_eq_of_inverse_matrix_jacobian hg_pos
      (hΨ.differentiable (by simp)) h_orth).1).2
    (isProperMap_of_eq_id_outside_ball hΨ.continuous h_id)

/-- Bundled manifold `Diffeomorph` form of `isContDiffDiffeomorph_of_inverse_matrix_jacobian`. -/
theorem exists_diffeomorph_of_inverse_matrix_jacobian
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg_pos : ∀ x, (g x).PosDef)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : ContDiff ℝ ∞ Ψ)
    (h_orth : ∀ (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      ∑ a : Fin n, ∑ b : Fin n,
        (g x)⁻¹ a b *
          fderiv ℝ (fun y ↦ Ψ y i) x (EuclideanSpace.single a 1) *
          fderiv ℝ (fun y ↦ Ψ y j) x (EuclideanSpace.single b 1) =
        if i = j then 1 else 0)
    (h_id : ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), R < ‖x‖ → Ψ x = x) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
      ⇑e = Ψ :=
  ⟨toManifoldDiffeomorph (isContDiffDiffeomorph_of_inverse_matrix_jacobian hg_pos hΨ h_orth h_id),
    rfl⟩

/-- Intrinsic `mgradient` formulation of the global diffeomorphism criterion: if the Riemannian
gradients of the coordinate functions of `Ψ` on `WithMetric (matrixRiemannianMetric ...)` are
everywhere orthonormal and `Ψ = id` outside a ball, then `Ψ` is a global `C^∞` diffeomorphism. -/
theorem isContDiffDiffeomorph_of_orthonormal_mgradient
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg_smooth : ∀ i j, ContDiff ℝ ∞ (fun x ↦ g x i j))
    (hg_pos : ∀ x, (g x).PosDef)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : ContDiff ℝ ∞ Ψ)
    (h_orth : ∀ (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      inner ℝ
          (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            ((fun y ↦ Ψ y i) ∘ WithMetric.ofWithMetric)
            (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x))
          (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            ((fun y ↦ Ψ y j) ∘ WithMetric.ofWithMetric)
            (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x)) =
        if i = j then 1 else 0)
    (h_id : ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), R < ‖x‖ → Ψ x = x) :
    IsContDiffDiffeomorph ℝ ∞ Ψ := by
  refine isContDiffDiffeomorph_of_inverse_matrix_jacobian hg_pos hΨ (fun x i j ↦ ?_) h_id
  simpa only [inner_mgradient_withMetric_matrixRiemannianMetric] using h_orth x i j

end PullbackDiffeomorphism

/-! ### Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

/-- Positive witness on `ℝ³`: the constant identity matrix metric recovers the exact Euclidean
distance `‖x - y‖` and has everywhere-defined exponential map. -/
theorem dist_matrixRiemannianMetric_const_one_fin_three (x y : EuclideanSpace ℝ (Fin 3)) :
    let gM := matrixRiemannianMetric (n := 3) (m := ∞)
      (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one)
    dist (WithMetric.toWithMetric gM x) (WithMetric.toWithMetric gM y) = ‖x - y‖ ∧
      expDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (WithMetric gM) (WithMetric.toWithMetric gM x) =
        univ := by
  have hsum (z v : EuclideanSpace ℝ (Fin 3)) :
      ∑ i : Fin 3, ∑ j : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * v i * v j = 1 * ‖v‖ ^ 2 := by
    rw [← matrixBilinearForm_apply, matrixBilinearForm_eq_inner_toEuclideanLin,
      toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, one_mul]
  have hle := dist_matrixRiemannianMetric_le (n := 3) (m := ∞)
    (g := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) (hg_smooth := fun _ _ ↦ contDiff_const)
    (hg_pos := fun _ ↦ Matrix.PosDef.one) (c_max := 1) zero_le_one (fun z v ↦ (hsum z v).le) x y
  have hge := dist_matrixRiemannianMetric_ge (n := 3) (m := ∞)
    (g := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) (hg_smooth := fun _ _ ↦ contDiff_const)
    (hg_pos := fun _ ↦ Matrix.PosDef.one) (c_min := 1) zero_le_one (fun z v ↦ (hsum z v).ge) x y
  simp only [Real.sqrt_one, one_mul] at hle hge
  exact ⟨le_antisymm hle hge, expDomain_withMetric_matrixRiemannianMetric_eq_univ (c_min := 1)
    zero_lt_one (fun z v ↦ (hsum z v).ge) _⟩

/-- Positive witness on `ℝ³`: the scaled constant metric `g = 2 • 1` scales distances by `√2` and
is geodesically complete with `expDomain = Set.univ`. -/
theorem dist_matrixRiemannianMetric_two_smul_one_fin_three (x y : EuclideanSpace ℝ (Fin 3)) :
    let gM := matrixRiemannianMetric (n := 3) (m := ∞)
      (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one.smul (by norm_num))
    dist (WithMetric.toWithMetric gM x) (WithMetric.toWithMetric gM y) =
        Real.sqrt 2 * ‖x - y‖ ∧
      expDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (WithMetric gM) (WithMetric.toWithMetric gM x) =
        univ := by
  have hsum (z v : EuclideanSpace ℝ (Fin 3)) :
      ∑ i : Fin 3, ∑ j : Fin 3, ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j * v i * v j =
        2 * ‖v‖ ^ 2 := by
    rw [← matrixBilinearForm_apply, matrixBilinearForm_eq_inner_toEuclideanLin, map_smul,
      LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  have hle := dist_matrixRiemannianMetric_le (n := 3) (m := ∞)
    (g := fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (hg_smooth := fun _ _ ↦ contDiff_const)
    (hg_pos := fun _ ↦ Matrix.PosDef.one.smul (by norm_num)) (c_max := 2) (by norm_num)
    (fun z v ↦ (hsum z v).le) x y
  have hge := dist_matrixRiemannianMetric_ge (n := 3) (m := ∞)
    (g := fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (hg_smooth := fun _ _ ↦ contDiff_const)
    (hg_pos := fun _ ↦ Matrix.PosDef.one.smul (by norm_num)) (c_min := 2) (by norm_num)
    (fun z v ↦ (hsum z v).ge) x y
  exact ⟨le_antisymm hle hge, expDomain_withMetric_matrixRiemannianMetric_eq_univ (c_min := 2)
    (by norm_num) (fun z v ↦ (hsum z v).ge) _⟩

/-- Negative witness on `ℝ³`: the diagonal matrix `diag(1, -1, 1)` is symmetric yet not positive
definite. -/
theorem not_posDef_indefinite_diag_fin_three :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 1]
    M.IsSymm ∧ ¬ M.PosDef := by
  refine ⟨Matrix.isSymm_diagonal _, fun hpos ↦ ?_⟩
  have h1 := ((matrix_posDef_iff_isSymm_and_sum_pos _).1 hpos).2
    (EuclideanSpace.single (1 : Fin 3) 1) (by simp)
  simp [EuclideanSpace.single] at h1; norm_num at h1

/-- Negative witness on `ℝ³`: a skew-symmetric perturbation of the identity has strictly positive
quadratic form `∑ i, ∑ j, M i j * v i * v j = ‖v‖ ^ 2 > 0` for all `v ≠ 0`, yet fails symmetry and
hence is not `Matrix.PosDef`. -/
theorem not_posDef_skew_perturbed_id_fin_three :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = j then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    (∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 →
        0 < ∑ i : Fin 3, ∑ j : Fin 3, M i j * v i * v j) ∧
      ¬ M.IsSymm ∧ ¬ M.PosDef := by
  intro M
  have hquad (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) :
      0 < ∑ i : Fin 3, ∑ j : Fin 3, M i j * v i * v j := by
    have hnorm_eq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]; ring
    have hsum_eq : ∑ i : Fin 3, ∑ j : Fin 3, M i j * v i * v j = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      simp only [M, Matrix.of_apply, Fin.sum_univ_three]; norm_num; ring
    linarith [show 0 < ‖v‖ ^ 2 by positivity]
  have hnsymm : ¬ M.IsSymm := fun hsym ↦ by
    have h01 := congrFun (congrFun hsym 0) 1
    simp [M] at h01; norm_num at h01
  exact ⟨hquad, hnsymm, fun hpos ↦ hnsymm ((matrix_posDef_iff_isSymm_and_sum_pos M).1 hpos).1⟩

end Witnesses

end TauCeti.Manifold

end

end
