module

public import PaperLib.Geometry.Sphere.LinearIsometry
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Spherical Simplices: Gram Matrix, Spectral Realization, Polar Duality, and Congruence Rigidity

Intrinsic geometry of `n`-simplices on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`
(`n : ℕ`): vertex and Gram matrices, positive-definite spectral realization, outward duals and
face normals, involutive polar duality in all dimensions, dihedral angles, tetrahedral (`n = 3`)
complementary-edge angles, `O(n + 1)` congruence rigidity, and canonical witnesses.

## Main declarations
- **Coordinates & Gram matrix**: `sphericalVertexMatrix`, `IsNondegenerateSphericalSimplex`,
  `sphericalEdgeLength`, `sphericalGramMatrix`, `sphericalGramMatrix_eq_mul_transpose`,
  `det_sphericalGramMatrix`, `isNondegenerateSphericalSimplex_iff_det_pos`.
- **Spectral realization**: `posSemidef_sphericalGramMatrix`, `posDef_sphericalGramMatrix_iff`,
  `exists_sphericalSimplex_of_posDef_unitDiag`.
- **Polar duality & dihedral angles**: `sphericalDualVec`, `sphericalFaceNormal`,
  `polarSphericalSimplex`, `polarSphericalSimplex_invol`, `sphericalFaceGramMatrix`,
  `sphericalFaceGramMatrix_eq_cofactor_div`, `sphericalGramMatrix_eq_cofactor_faceGramMatrix`,
  `sphericalDihedralAngle`, `sphericalEdgeLength_polarSphericalSimplex`.
- **Tetrahedra & rigidity**: `sphericalFourCompl`, `sphericalEdgeDihedralAngle`,
  `existsUnique_linearIsometryEquiv_of_sphericalGramMatrix_eq`,
  `exists_linearIsometryEquiv_iff_sphericalGramMatrix_eq`,
  `sphericalFaceGramMatrix_eq_iff_sphericalGramMatrix_eq`,
  `sphericalEdgeDihedralAngle_eq_iff_sphericalGramMatrix_eq`.
- **Witnesses**: `orthogonalSphericalSimplex`, `acuteRationalTetrahedron`,
  `not_isNondegenerateSphericalSimplex_const`.
-/

public section
open Metric Matrix Set WithLp Unitary
open scoped RealInnerProductSpace
namespace InnerProductGeometry

/-! ### 1. Vertex coordinate matrix, nondegeneracy, edge lengths, and Gram matrix -/
private lemma norm_coe_unitSphere {m : ℕ} (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2

private lemma coe_unitSphere_ne_zero {m : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) : x.1 ≠ 0 := by
  intro h; have hn := norm_coe_unitSphere x; rw [h, norm_zero] at hn; exact zero_ne_one hn

section VertexAndGram
variable {n : ℕ} (v : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
/-- Coordinate matrix whose `i`-th row consists of the Euclidean coordinates of `(v i).1`. -/
def sphericalVertexMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j ↦ (v i).1.ofLp j

theorem sphericalVertexMatrix_def : sphericalVertexMatrix v = fun i j ↦ (v i).1.ofLp j := by rfl

@[simp, grind =] theorem sphericalVertexMatrix_apply (i j : Fin (n + 1)) :
    sphericalVertexMatrix v i j = (v i).1.ofLp j := by rfl

theorem sphericalVertexMatrix_comp_perm (σ : Equiv.Perm (Fin (n + 1))) :
    sphericalVertexMatrix (v ∘ σ) = (sphericalVertexMatrix v).submatrix σ id := by ext i j; simp

theorem det_sphericalVertexMatrix_comp_perm (σ : Equiv.Perm (Fin (n + 1))) :
    (sphericalVertexMatrix (v ∘ σ)).det = (Equiv.Perm.sign σ : ℝ) * (sphericalVertexMatrix v).det :=
  by rw [sphericalVertexMatrix_comp_perm, det_permute]

/-- A spherical `n`-simplex `v` on `S^n` is **nondegenerate** if `v` is `ℝ`-linearly independent. -/
def IsNondegenerateSphericalSimplex : Prop := LinearIndependent ℝ (fun i ↦ (v i).1)

theorem isNondegenerateSphericalSimplex_def :
    IsNondegenerateSphericalSimplex v = LinearIndependent ℝ (fun i ↦ (v i).1) := by rfl

section NondegenerateImplicit
variable {v}
@[grind =] theorem isNondegenerateSphericalSimplex_iff :
    IsNondegenerateSphericalSimplex v ↔ LinearIndependent ℝ (fun i ↦ (v i).1) := Iff.rfl

/-- A spherical `n`-simplex is nondegenerate if and only if `(sphericalVertexMatrix v).det ≠ 0`. -/
theorem isNondegenerateSphericalSimplex_iff_det_ne_zero :
    IsNondegenerateSphericalSimplex v ↔ (sphericalVertexMatrix v).det ≠ 0 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)
  rw [isNondegenerateSphericalSimplex_iff,
    ← LinearMap.linearIndependent_iff e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective),
    show (e.toLinearMap ∘ fun i ↦ (v i).1) = (sphericalVertexMatrix v).row from rfl,
    Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem IsNondegenerateSphericalSimplex.det_ne_zero (hv : IsNondegenerateSphericalSimplex v) :
    (sphericalVertexMatrix v).det ≠ 0 := isNondegenerateSphericalSimplex_iff_det_ne_zero.mp hv

/-- Distinct vertex indices of a nondegenerate spherical simplex map to distinct points on `S^n`. -/
theorem IsNondegenerateSphericalSimplex.injective (hv : IsNondegenerateSphericalSimplex v) :
    Function.Injective v := fun _ _ h ↦ LinearIndependent.injective hv (congrArg Subtype.val h)

/-- Permuting vertices preserves `IsNondegenerateSphericalSimplex`. -/
theorem isNondegenerateSphericalSimplex_comp_perm (σ : Equiv.Perm (Fin (n + 1))) :
    IsNondegenerateSphericalSimplex (v ∘ σ) ↔ IsNondegenerateSphericalSimplex v := by
  rw [isNondegenerateSphericalSimplex_iff_det_ne_zero,
    isNondegenerateSphericalSimplex_iff_det_ne_zero, det_sphericalVertexMatrix_comp_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
end NondegenerateImplicit

/-- Intrinsic geodesic edge length `angle (v i).1 (v j).1 ∈ [0, π]` between vertices `i` and `j`. -/
noncomputable def sphericalEdgeLength (i j : Fin (n + 1)) : ℝ := angle (v i).1 (v j).1

theorem sphericalEdgeLength_def (i j : Fin (n + 1)) :
    sphericalEdgeLength v i j = angle (v i).1 (v j).1 := by rfl

@[simp, grind =] theorem sphericalEdgeLength_self (i : Fin (n + 1)) :
    sphericalEdgeLength v i i = 0 :=
  by rw [sphericalEdgeLength_def, angle_self (coe_unitSphere_ne_zero (v i))]

theorem sphericalEdgeLength_comm (i j : Fin (n + 1)) :
    sphericalEdgeLength v i j = sphericalEdgeLength v j i := angle_comm _ _

theorem sphericalEdgeLength_nonneg (i j : Fin (n + 1)) : 0 ≤ sphericalEdgeLength v i j :=
  angle_nonneg _ _

theorem sphericalEdgeLength_le_pi (i j : Fin (n + 1)) : sphericalEdgeLength v i j ≤ Real.pi :=
  angle_le_pi _ _

theorem sphericalEdgeLength_comp_perm (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    sphericalEdgeLength (v ∘ σ) i j = sphericalEdgeLength v (σ i) (σ j) := by rfl

section EdgeImplicit
variable {v}
private lemma not_smul_eq_of_isNondegenerate (hv : IsNondegenerateSphericalSimplex v)
    {i j : Fin (n + 1)} (hij : i ≠ j) (r : ℝ) : (v j).1 ≠ r • (v i).1 := fun hcol ↦ by
  let g : Fin (n + 1) → ℝ := fun k ↦ (if k = j then 1 else 0) - (if k = i then r else 0)
  have hsum : ∑ k : Fin (n + 1), g k • (v k).1 = 0 := by
    simp only [g, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, one_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcol, sub_self]
  have hj := Fintype.linearIndependent_iff.mp hv g hsum j; simp [g, hij.symm] at hj

/-- Distinct vertices of a nondegenerate spherical simplex have edge length strictly in `(0, π)`. -/
theorem sphericalEdgeLength_mem_Ioo (hv : IsNondegenerateSphericalSimplex v)
    {i j : Fin (n + 1)} (hij : i ≠ j) : sphericalEdgeLength v i j ∈ Ioo 0 Real.pi := by
  refine ⟨lt_of_le_of_ne (sphericalEdgeLength_nonneg v i j) fun h0 ↦ ?_,
    lt_of_le_of_ne (sphericalEdgeLength_le_pi v i j) fun hpi ↦ ?_⟩
  · rw [sphericalEdgeLength_def] at h0; obtain ⟨_, r, _, hr⟩ := angle_eq_zero_iff.mp h0.symm
    exact not_smul_eq_of_isNondegenerate hv hij r hr
  · rw [sphericalEdgeLength_def] at hpi; obtain ⟨_, r, _, hr⟩ := angle_eq_pi_iff.mp hpi
    exact not_smul_eq_of_isNondegenerate hv hij r hr

/-- For distinct vertices of a nondegenerate simplex, `0 < sin (sphericalEdgeLength v i j)`. -/
theorem sin_sphericalEdgeLength_pos (hv : IsNondegenerateSphericalSimplex v)
    {i j : Fin (n + 1)} (hij : i ≠ j) : 0 < Real.sin (sphericalEdgeLength v i j) := by
  obtain ⟨h0, hpi⟩ := sphericalEdgeLength_mem_Ioo hv hij; exact Real.sin_pos_of_pos_of_lt_pi h0 hpi
end EdgeImplicit

/-- The symmetric **Gram matrix** `(cos (sphericalEdgeLength v i j))` of a spherical `n`-simplex. -/
noncomputable def sphericalGramMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦ Real.cos (sphericalEdgeLength v i j)

theorem sphericalGramMatrix_def :
    sphericalGramMatrix v = fun i j ↦ Real.cos (sphericalEdgeLength v i j) := by rfl

@[simp, grind =] theorem sphericalGramMatrix_apply (i j : Fin (n + 1)) :
    sphericalGramMatrix v i j = Real.cos (sphericalEdgeLength v i j) := by rfl

/-- Each entry of `sphericalGramMatrix v` equals the ambient inner product `⟪(v i).1, (v j).1⟫`. -/
theorem sphericalGramMatrix_eq_inner (i j : Fin (n + 1)) :
    sphericalGramMatrix v i j = ⟪(v i).1, (v j).1⟫ := by
  rw [sphericalGramMatrix_apply, sphericalEdgeLength_def, cos_angle,
    norm_coe_unitSphere (v i), norm_coe_unitSphere (v j), mul_one, div_one]

@[grind =] theorem sphericalGramMatrix_diag (i : Fin (n + 1)) : sphericalGramMatrix v i i = 1 := by
  rw [sphericalGramMatrix_apply, sphericalEdgeLength_self, Real.cos_zero]

theorem isSymm_sphericalGramMatrix : (sphericalGramMatrix v).IsSymm := by
  ext i j; rw [transpose_apply, sphericalGramMatrix_apply, sphericalGramMatrix_apply,
    sphericalEdgeLength_comm]

theorem sphericalGramMatrix_comp_perm (σ : Equiv.Perm (Fin (n + 1))) :
    sphericalGramMatrix (v ∘ σ) = (sphericalGramMatrix v).submatrix σ σ := by
  ext i j; simp [submatrix_apply, sphericalEdgeLength_comp_perm]

/-- **Gram factorization**: `sphericalGramMatrix v = V * Vᵀ` for `V = sphericalVertexMatrix v`. -/
theorem sphericalGramMatrix_eq_mul_transpose :
    sphericalGramMatrix v = sphericalVertexMatrix v * (sphericalVertexMatrix v)ᵀ := by
  ext i j; rw [sphericalGramMatrix_eq_inner, PiLp.inner_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- Determinant identity: `(sphericalGramMatrix v).det = (sphericalVertexMatrix v).det ^ 2`. -/
theorem det_sphericalGramMatrix :
    (sphericalGramMatrix v).det = (sphericalVertexMatrix v).det ^ 2 := by
  rw [sphericalGramMatrix_eq_mul_transpose, det_mul, det_transpose, sq]

/-- The determinant of `sphericalGramMatrix v` is always nonnegative. -/
theorem det_sphericalGramMatrix_nonneg : 0 ≤ (sphericalGramMatrix v).det := by
  rw [det_sphericalGramMatrix]; exact sq_nonneg _

/-- A spherical `n`-simplex is nondegenerate if and only if `0 < (sphericalGramMatrix v).det`. -/
theorem isNondegenerateSphericalSimplex_iff_det_pos
    {v : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    IsNondegenerateSphericalSimplex v ↔ 0 < (sphericalGramMatrix v).det := by
  rw [isNondegenerateSphericalSimplex_iff_det_ne_zero, det_sphericalGramMatrix, sq_pos_iff]
end VertexAndGram

section OrthogonalGramInvariance
variable {n : ℕ} (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  (v : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
@[simp] theorem isNondegenerateSphericalSimplex_unitSphereEquiv :
    IsNondegenerateSphericalSimplex (fun i ↦ e.unitSphereEquiv (v i)) ↔
      IsNondegenerateSphericalSimplex v := by
  simp only [isNondegenerateSphericalSimplex_iff, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  exact ⟨fun h ↦ h.of_comp e.toLinearEquiv.toLinearMap,
    fun h ↦ h.map' e.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)⟩

/-- Orthogonal transformations `e.sphereEquiv 1` preserve `IsNondegenerateSphericalSimplex`. -/
theorem isNondegenerateSphericalSimplex_sphereEquiv :
    IsNondegenerateSphericalSimplex (fun i ↦ e.sphereEquiv 1 (v i)) ↔
      IsNondegenerateSphericalSimplex v := by simp

@[simp] theorem sphericalEdgeLength_unitSphereEquiv (i j : Fin (n + 1)) :
    sphericalEdgeLength (fun k ↦ e.unitSphereEquiv (v k)) i j = sphericalEdgeLength v i j := by
  rw [sphericalEdgeLength_def, sphericalEdgeLength_def,
    LinearIsometryEquiv.coe_unitSphereEquiv_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  exact e.toLinearIsometry.angle_map (v i).1 (v j).1

/-- Orthogonal transformations `e.sphereEquiv 1` preserve all spherical edge lengths. -/
theorem sphericalEdgeLength_sphereEquiv (i j : Fin (n + 1)) :
    sphericalEdgeLength (fun k ↦ e.sphereEquiv 1 (v k)) i j = sphericalEdgeLength v i j := by simp

@[simp] theorem sphericalGramMatrix_unitSphereEquiv :
    sphericalGramMatrix (fun k ↦ e.unitSphereEquiv (v k)) = sphericalGramMatrix v := by ext; simp

/-- Orthogonal transformations `e.sphereEquiv 1` preserve `sphericalGramMatrix`. -/
theorem sphericalGramMatrix_sphereEquiv :
    sphericalGramMatrix (fun k ↦ e.sphereEquiv 1 (v k)) = sphericalGramMatrix v := by simp
end OrthogonalGramInvariance

/-- For `n = 3`, `sphericalGramMatrix v` equals `Matrix.unitDiagSymm4` on its off-diagonals. -/
theorem sphericalGramMatrix_eq_unitDiagSymm4
    (v : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphericalGramMatrix v = Matrix.unitDiagSymm4 (sphericalGramMatrix v 0 1)
      (sphericalGramMatrix v 0 2) (sphericalGramMatrix v 0 3) (sphericalGramMatrix v 1 2)
      (sphericalGramMatrix v 1 3) (sphericalGramMatrix v 2 3) :=
  Matrix.eq_unitDiagSymm4_of_isSymm (isSymm_sphericalGramMatrix v) (sphericalGramMatrix_diag v)

/-! ### 2. Positive-definite characterization and spectral realization on `S^n` -/
section PosDefRealization
/-- Every spherical Gram matrix is positive semidefinite. -/
theorem posSemidef_sphericalGramMatrix {n : ℕ}
    (v : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphericalGramMatrix v).PosSemidef := by
  rw [sphericalGramMatrix_eq_mul_transpose, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose (sphericalVertexMatrix v)

/-- **Positive-definite characterization** of `IsNondegenerateSphericalSimplex`. -/
theorem posDef_sphericalGramMatrix_iff {n : ℕ}
    {v : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    IsNondegenerateSphericalSimplex v ↔ (sphericalGramMatrix v).PosDef := by
  rw [isNondegenerateSphericalSimplex_iff_det_ne_zero,
    (posSemidef_sphericalGramMatrix v).posDef_iff_det_ne_zero, det_sphericalGramMatrix,
    pow_ne_zero_iff two_ne_zero]

/-- **Spectral realization on `S^n`**: every positive-definite `(n + 1) × (n + 1)` real matrix `G`
with unit diagonal is the Gram matrix of a positively oriented nondegenerate spherical simplex. -/
theorem exists_sphericalSimplex_of_posDef_unitDiag {n : ℕ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.PosDef) (hdiag : ∀ i, G i i = 1) :
    ∃ v : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      IsNondegenerateSphericalSimplex v ∧ 0 < (sphericalVertexMatrix v).det ∧
        sphericalGramMatrix v = G := by
  have hH : G.IsHermitian := hG.isHermitian
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := hH.eigenvectorUnitary
  let d : Fin (n + 1) → ℝ := fun i ↦ Real.sqrt (hH.eigenvalues i)
  have hd_sq (i : Fin (n + 1)) : d i * d i = hH.eigenvalues i :=
    Real.mul_self_sqrt (hG.eigenvalues_pos i).le
  let V₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := U * diagonal d
  have hV₀_gram : V₀ * V₀ᵀ = G := by
    have hspec := hH.spectral_theorem
    rw [conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hspec
    calc V₀ * V₀ᵀ = U * (diagonal d * diagonal d) * Uᵀ := by
            simp only [V₀, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = U * diagonal hH.eigenvalues * Uᵀ := by
            rw [diagonal_mul_diagonal]
            exact congrArg (fun M ↦ U * M * Uᵀ) (congrArg diagonal (funext hd_sq))
      _ = G := hspec.symm
  have hV₀_det_ne : V₀.det ≠ 0 := fun h0 ↦ by
    have hdetG := hG.det_pos
    rw [← hV₀_gram, det_mul, det_transpose, h0, zero_mul] at hdetG; exact lt_irrefl 0 hdetG
  let J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    diagonal (Fin.cons (-1 : ℝ) (fun _ : Fin n ↦ (1 : ℝ)))
  have hJ_symm : Jᵀ = J := diagonal_transpose _
  have hJ_sq : J * J = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; refine Fin.cases ?_ ?_ i <;> simp
  have hJ_det : J.det = -1 := by rw [det_diagonal, Fin.prod_univ_succ]; simp
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := if 0 < V₀.det then V₀ else V₀ * J
  have hV_gram : V * Vᵀ = G := by
    dsimp only [V]; split_ifs
    · exact hV₀_gram
    · rw [transpose_mul, hJ_symm, Matrix.mul_assoc, ← Matrix.mul_assoc J, hJ_sq,
        Matrix.one_mul, hV₀_gram]
  have hV_det : 0 < V.det := by
    dsimp only [V]; split_ifs with hpos
    · exact hpos
    · rw [det_mul, hJ_det]; linarith [lt_of_le_of_ne (not_lt.mp hpos) hV₀_det_ne]
  have hv_mem (i : Fin (n + 1)) :
      toLp 2 (fun j ↦ V i j) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖toLp 2 (fun j ↦ V i j)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      have hii := congrFun (congrFun hV_gram i) i; rw [hdiag i, Matrix.mul_apply] at hii
      exact (Finset.sum_congr rfl fun j _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial, transpose_apply]).trans hii
    nlinarith [norm_nonneg (toLp 2 (fun j ↦ V i j))]
  let v : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun i ↦ ⟨toLp 2 (fun j ↦ V i j), hv_mem i⟩
  have hVm : sphericalVertexMatrix v = V := rfl
  refine ⟨v, isNondegenerateSphericalSimplex_iff_det_ne_zero.mpr (hVm ▸ hV_det.ne'),
    hVm ▸ hV_det, ?_⟩
  rw [sphericalGramMatrix_eq_mul_transpose, hVm, hV_gram]
end PosDefRealization

/-! ### 3. Outward dual vectors, unit face normals, polar simplex, and dihedral angles -/
section DualNormalsAndPolar
variable {n : ℕ} (v : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
/-- The `i`-th **outward dual vector** of `v`, given by minus column `i` of
`(sphericalVertexMatrix v)⁻¹` (`⟪sphericalDualVec v i, (v j).1⟫ = -δᵢⱼ` when nondegenerate). -/
noncomputable def sphericalDualVec (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun k ↦ -((sphericalVertexMatrix v)⁻¹ k i))

theorem sphericalDualVec_def (i : Fin (n + 1)) :
    sphericalDualVec v i = WithLp.toLp 2 (fun k ↦ -((sphericalVertexMatrix v)⁻¹ k i)) := by rfl

private lemma inv_sphericalGramMatrix_eq_cofactor_div (i j : Fin (n + 1)) :
    (sphericalGramMatrix v)⁻¹ i j =
      (sphericalGramMatrix v).det⁻¹ * (sphericalGramMatrix v).cofactor i j := by
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    ← Matrix.cofactor_eq_adjugate_of_isSymm (isSymm_sphericalGramMatrix v)]
section DualImplicit
variable {v}
theorem sphericalDualVec_eq_zero_of_not_isNondegenerate (hv : ¬ IsNondegenerateSphericalSimplex v)
    (i : Fin (n + 1)) : sphericalDualVec v i = 0 := by
  have hinv : (sphericalVertexMatrix v)⁻¹ = 0 := by
    rw [inv_def, not_ne_iff.mp (mt isNondegenerateSphericalSimplex_iff_det_ne_zero.mpr hv),
      Ring.inverse_zero, zero_smul]
  ext k; simp [sphericalDualVec_def, hinv]

/-- Pairing `sphericalDualVec v i` with vertex `(v j).1` yields `-δᵢⱼ` when `v` is nondegenerate. -/
theorem inner_sphericalDualVec_vertex (hv : IsNondegenerateSphericalSimplex v) (i j : Fin (n + 1)) :
    ⟪sphericalDualVec v i, (v j).1⟫ = -(if i = j then (1 : ℝ) else 0) := by
  have hmul : (sphericalVertexMatrix v * (sphericalVertexMatrix v)⁻¹) j i =
      if i = j then (1 : ℝ) else 0 := by
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv.det_ne_zero), Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [sphericalDualVec_def, PiLp.inner_apply, ← hmul, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [sphericalVertexMatrix_apply, mul_comm]

private lemma inner_sphericalDualVec_vertex_self (hv : IsNondegenerateSphericalSimplex v)
    (i : Fin (n + 1)) : ⟪sphericalDualVec v i, (v i).1⟫ = -1 := by
  rw [inner_sphericalDualVec_vertex hv]; simp

private lemma inner_sphericalDualVec_vertex_of_ne (hv : IsNondegenerateSphericalSimplex v)
    {i j : Fin (n + 1)} (hij : j ≠ i) : ⟪sphericalDualVec v i, (v j).1⟫ = 0 := by
  rw [inner_sphericalDualVec_vertex hv]; simp [hij.symm]

/-- **Uniqueness of outward dual vectors**: `⟪u, (v j).1⟫ = -δᵢⱼ` determines `sphericalDualVec`. -/
theorem sphericalDualVec_eq_of_inner (hv : IsNondegenerateSphericalSimplex v) {i : Fin (n + 1)}
    {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : ∀ j : Fin (n + 1), ⟪u, (v j).1⟫ = -(if i = j then (1 : ℝ) else 0)) :
    u = sphericalDualVec v i := by
  have hzero : sphericalVertexMatrix v *ᵥ (u - sphericalDualVec v i).ofLp = 0 := by
    ext j; have hdiff : ⟪u - sphericalDualVec v i, (v j).1⟫ = 0 := by
      rw [inner_sub_left, hu j, inner_sphericalDualVec_vertex hv i j, sub_self]
    rw [PiLp.inner_apply] at hdiff
    simpa [mulVec, dotProduct, sphericalVertexMatrix_apply, mul_comm] using hdiff
  have h1 := congrArg ((sphericalVertexMatrix v)⁻¹ *ᵥ ·) hzero
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hv.det_ne_zero),
    one_mulVec, mulVec_zero] at h1
  exact (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).injective (sub_eq_zero.mp h1)

/-- Factorization of `(sphericalGramMatrix v)⁻¹` as `V⁻¹ᵀ * V⁻¹` for a nondegenerate simplex. -/
theorem inv_sphericalGramMatrix_eq (hv : IsNondegenerateSphericalSimplex v) :
    (sphericalGramMatrix v)⁻¹ = (sphericalVertexMatrix v)⁻¹ᵀ * (sphericalVertexMatrix v)⁻¹ := by
  have hU : IsUnit (sphericalVertexMatrix v).det := isUnit_iff_ne_zero.mpr hv.det_ne_zero
  refine inv_eq_right_inv ?_; rw [sphericalGramMatrix_eq_mul_transpose]
  calc sphericalVertexMatrix v * (sphericalVertexMatrix v)ᵀ *
          ((sphericalVertexMatrix v)⁻¹ᵀ * (sphericalVertexMatrix v)⁻¹)
      = sphericalVertexMatrix v * ((sphericalVertexMatrix v)ᵀ * (sphericalVertexMatrix v)⁻¹ᵀ) *
          (sphericalVertexMatrix v)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = sphericalVertexMatrix v * (sphericalVertexMatrix v)⁻¹ := by
        rw [← transpose_mul, nonsing_inv_mul _ hU, transpose_one, Matrix.mul_one]
    _ = 1 := mul_nonsing_inv _ hU

/-- Inner products of outward dual vectors equal entries of `(sphericalGramMatrix v)⁻¹`. -/
theorem inner_sphericalDualVec_self (hv : IsNondegenerateSphericalSimplex v) (i j : Fin (n + 1)) :
    ⟪sphericalDualVec v i, sphericalDualVec v j⟫ = (sphericalGramMatrix v)⁻¹ i j := by
  rw [sphericalDualVec_def, sphericalDualVec_def, PiLp.inner_apply,
    inv_sphericalGramMatrix_eq hv, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [transpose_apply, mul_comm]

/-- Every outward dual vector of a nondegenerate spherical simplex has strictly positive norm. -/
theorem norm_sphericalDualVec_pos (hv : IsNondegenerateSphericalSimplex v) (i : Fin (n + 1)) :
    0 < ‖sphericalDualVec v i‖ := norm_pos_iff.mpr fun h0 ↦ by
  have h := inner_sphericalDualVec_vertex_self hv i; rw [h0, inner_zero_left] at h; norm_num at h

/-- Diagonal entries of `(sphericalGramMatrix v)⁻¹` are strictly positive when nondegenerate. -/
theorem inv_sphericalGramMatrix_diag_pos (hv : IsNondegenerateSphericalSimplex v)
    (i : Fin (n + 1)) : 0 < (sphericalGramMatrix v)⁻¹ i i := by
  rw [← inner_sphericalDualVec_self hv i i, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_sphericalDualVec_pos hv i)

/-- Diagonal cofactors of `sphericalGramMatrix v` are strictly positive in all dimensions `n`. -/
theorem cofactor_sphericalGramMatrix_diag_pos (hv : IsNondegenerateSphericalSimplex v)
    (i : Fin (n + 1)) : 0 < (sphericalGramMatrix v).cofactor i i := by
  have hdet := isNondegenerateSphericalSimplex_iff_det_pos.mp hv
  have hmul := mul_pos hdet (inv_sphericalGramMatrix_diag_pos hv i)
  rwa [inv_sphericalGramMatrix_eq_cofactor_div, ← mul_assoc,
    mul_inv_cancel₀ hdet.ne', one_mul] at hmul
end DualImplicit
theorem sphericalDualVec_comp_perm (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    sphericalDualVec (v ∘ σ) i = sphericalDualVec v (σ i) := by
  by_cases hv : IsNondegenerateSphericalSimplex v
  · refine (sphericalDualVec_eq_of_inner
      ((isNondegenerateSphericalSimplex_comp_perm σ).mpr hv) fun j ↦ ?_).symm
    change ⟪sphericalDualVec v (σ i), (v (σ j)).1⟫ = _
    rw [inner_sphericalDualVec_vertex hv (σ i) (σ j)]; simp [σ.injective.eq_iff]
  · rw [sphericalDualVec_eq_zero_of_not_isNondegenerate
        (mt (isNondegenerateSphericalSimplex_comp_perm σ).mp hv),
      sphericalDualVec_eq_zero_of_not_isNondegenerate hv]

/-- The `i`-th **outward unit face normal** of `v`, normalizing `sphericalDualVec v i`. -/
noncomputable def sphericalFaceNormal (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ‖sphericalDualVec v i‖⁻¹ • sphericalDualVec v i

theorem sphericalFaceNormal_def (i : Fin (n + 1)) :
    sphericalFaceNormal v i = ‖sphericalDualVec v i‖⁻¹ • sphericalDualVec v i := by rfl

theorem sphericalFaceNormal_comp_perm (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    sphericalFaceNormal (v ∘ σ) i = sphericalFaceNormal v (σ i) := by
  rw [sphericalFaceNormal_def, sphericalFaceNormal_def, sphericalDualVec_comp_perm]

/-- The symmetric **face Gram matrix** `(⟪sphericalFaceNormal v i, sphericalFaceNormal v j⟫)`. -/
noncomputable def sphericalFaceGramMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦ ⟪sphericalFaceNormal v i, sphericalFaceNormal v j⟫

theorem sphericalFaceGramMatrix_def :
    sphericalFaceGramMatrix v = fun i j ↦ ⟪sphericalFaceNormal v i, sphericalFaceNormal v j⟫ :=
  by rfl

@[simp, grind =] theorem sphericalFaceGramMatrix_apply (i j : Fin (n + 1)) :
    sphericalFaceGramMatrix v i j = ⟪sphericalFaceNormal v i, sphericalFaceNormal v j⟫ := by rfl

theorem isSymm_sphericalFaceGramMatrix : (sphericalFaceGramMatrix v).IsSymm := by
  ext i j; rw [transpose_apply, sphericalFaceGramMatrix_apply, sphericalFaceGramMatrix_apply,
    real_inner_comm]

theorem sphericalFaceGramMatrix_comp_perm (σ : Equiv.Perm (Fin (n + 1))) :
    sphericalFaceGramMatrix (v ∘ σ) = (sphericalFaceGramMatrix v).submatrix σ σ := by
  ext i j; rw [sphericalFaceGramMatrix_apply, submatrix_apply, sphericalFaceGramMatrix_apply,
    sphericalFaceNormal_comp_perm, sphericalFaceNormal_comp_perm]
section FaceAndPolarImplicit
variable {v}
private lemma sphericalFaceNormal_eq_zero_of_not_isNondegenerate
    (hv : ¬ IsNondegenerateSphericalSimplex v) (i : Fin (n + 1)) : sphericalFaceNormal v i = 0 := by
  rw [sphericalFaceNormal_def, sphericalDualVec_eq_zero_of_not_isNondegenerate hv, smul_zero]

/-- Every outward face normal of a nondegenerate spherical simplex has unit norm. -/
theorem norm_sphericalFaceNormal (hv : IsNondegenerateSphericalSimplex v) (i : Fin (n + 1)) :
    ‖sphericalFaceNormal v i‖ = 1 := by
  rw [sphericalFaceNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_sphericalDualVec_pos hv i).ne']

/-- `sphericalFaceNormal v i` is orthogonal to every vertex `(v j).1` with `j ≠ i`. -/
theorem inner_sphericalFaceNormal_vertex_eq_zero (hv : IsNondegenerateSphericalSimplex v)
    {i j : Fin (n + 1)} (hij : j ≠ i) : ⟪sphericalFaceNormal v i, (v j).1⟫ = 0 := by
  rw [sphericalFaceNormal_def, real_inner_smul_left,
    inner_sphericalDualVec_vertex_of_ne hv hij, mul_zero]

/-- `sphericalFaceNormal v i` points strictly outward from the opposite vertex `(v i).1`. -/
theorem inner_sphericalFaceNormal_vertex_neg (hv : IsNondegenerateSphericalSimplex v)
    (i : Fin (n + 1)) : ⟪sphericalFaceNormal v i, (v i).1⟫ < 0 := by
  rw [sphericalFaceNormal_def, real_inner_smul_left, inner_sphericalDualVec_vertex_self hv i,
    mul_neg_one, neg_lt_zero, inv_pos]; exact norm_sphericalDualVec_pos hv i

/-- **Uniqueness of outward unit face normals** of a nondegenerate spherical simplex. -/
theorem sphericalFaceNormal_eq_of_unit_orthogonal (hv : IsNondegenerateSphericalSimplex v)
    {i : Fin (n + 1)} {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : ‖w‖ = 1)
    (horth : ∀ j : Fin (n + 1), j ≠ i → ⟪w, (v j).1⟫ = 0)
    (hneg : ⟪w, (v i).1⟫ < 0) : w = sphericalFaceNormal v i := by
  set c : ℝ := -⟪w, (v i).1⟫; have hc : 0 < c := neg_pos.mpr hneg
  have hdual : c⁻¹ • w = sphericalDualVec v i := sphericalDualVec_eq_of_inner hv fun j ↦ by
    rw [real_inner_smul_left]; by_cases hji : i = j
    · subst hji; simp [show ⟪w, (v i).1⟫ = -c by linarith, hc.ne']
    · simp [hji, horth j (Ne.symm hji)]
  have hw_eq : w = c • sphericalDualVec v i := by
    rw [← hdual, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hnorm : c * ‖sphericalDualVec v i‖ = 1 := by
    have h1 := hw; rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h1; exact h1
  rw [hw_eq, eq_inv_of_mul_eq_one_left hnorm, sphericalFaceNormal_def]

/-- The **polar spherical simplex** `v*` on `S^n` of a nondegenerate spherical `n`-simplex `v`. -/
noncomputable def polarSphericalSimplex (hv : IsNondegenerateSphericalSimplex v) :
    Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  fun i ↦ ⟨sphericalFaceNormal v i, mem_sphere_zero_iff_norm.mpr (norm_sphericalFaceNormal hv i)⟩

theorem polarSphericalSimplex_def (hv : IsNondegenerateSphericalSimplex v) :
    polarSphericalSimplex hv = fun i ↦ ⟨sphericalFaceNormal v i,
      mem_sphere_zero_iff_norm.mpr (norm_sphericalFaceNormal hv i)⟩ := by rfl

@[simp, grind =] theorem coe_polarSphericalSimplex_apply (hv : IsNondegenerateSphericalSimplex v)
    (i : Fin (n + 1)) :
    (polarSphericalSimplex hv i : EuclideanSpace ℝ (Fin (n + 1))) = sphericalFaceNormal v i :=
  by rfl

/-- The polar simplex `polarSphericalSimplex hv` is itself nondegenerate. -/
theorem isNondegenerateSphericalSimplex_polar (hv : IsNondegenerateSphericalSimplex v) :
    IsNondegenerateSphericalSimplex (polarSphericalSimplex hv) := by
  rw [isNondegenerateSphericalSimplex_iff, Fintype.linearIndependent_iff]; intro g hg k
  have hinner : ⟪∑ i : Fin (n + 1), g i • (polarSphericalSimplex hv i).1, (v k).1⟫ = 0 := by
    rw [hg, inner_zero_left]
  rw [sum_inner, Fintype.sum_eq_single k (fun i hik ↦ by
    rw [coe_polarSphericalSimplex_apply, real_inner_smul_left,
      inner_sphericalFaceNormal_vertex_eq_zero hv hik.symm, mul_zero]),
    coe_polarSphericalSimplex_apply, real_inner_smul_left] at hinner
  exact (mul_eq_zero.mp hinner).resolve_right (inner_sphericalFaceNormal_vertex_neg hv k).ne

/-- **Involutive polar duality**: taking the polar spherical simplex twice recovers `v`. -/
theorem polarSphericalSimplex_invol (hv : IsNondegenerateSphericalSimplex v) :
    polarSphericalSimplex (isNondegenerateSphericalSimplex_polar hv) = v := by
  funext i; apply Subtype.ext; rw [coe_polarSphericalSimplex_apply]
  refine (sphericalFaceNormal_eq_of_unit_orthogonal (isNondegenerateSphericalSimplex_polar hv)
    (norm_coe_unitSphere (v i)) (fun j hji ↦ ?_) ?_).symm
  · rw [coe_polarSphericalSimplex_apply, real_inner_comm]
    exact inner_sphericalFaceNormal_vertex_eq_zero hv hji.symm
  · rw [coe_polarSphericalSimplex_apply, real_inner_comm]
    exact inner_sphericalFaceNormal_vertex_neg hv i

private lemma sphericalFaceGramMatrix_eq_zero_of_not_isNondegenerate
    (hv : ¬ IsNondegenerateSphericalSimplex v) : sphericalFaceGramMatrix v = 0 := by
  ext i j; rw [sphericalFaceGramMatrix_apply, sphericalFaceNormal_eq_zero_of_not_isNondegenerate hv,
    inner_zero_left, Matrix.zero_apply]

theorem sphericalFaceGramMatrix_diag (hv : IsNondegenerateSphericalSimplex v) (i : Fin (n + 1)) :
    sphericalFaceGramMatrix v i i = 1 := by
  rw [sphericalFaceGramMatrix_apply, real_inner_self_eq_norm_sq, norm_sphericalFaceNormal hv i,
    one_pow]

/-- The face Gram matrix of `v` equals the vertex Gram matrix of `polarSphericalSimplex hv`. -/
theorem sphericalFaceGramMatrix_eq_polar (hv : IsNondegenerateSphericalSimplex v) :
    sphericalFaceGramMatrix v = sphericalGramMatrix (polarSphericalSimplex hv) := by
  ext i j; rw [sphericalFaceGramMatrix_apply, sphericalGramMatrix_eq_inner,
    coe_polarSphericalSimplex_apply, coe_polarSphericalSimplex_apply]

/-- For a nondegenerate spherical simplex `v`, `sphericalFaceGramMatrix v` is positive definite. -/
theorem posDef_sphericalFaceGramMatrix (hv : IsNondegenerateSphericalSimplex v) :
    (sphericalFaceGramMatrix v).PosDef :=
  (sphericalFaceGramMatrix_eq_polar hv).symm ▸
    posDef_sphericalGramMatrix_iff.mp (isNondegenerateSphericalSimplex_polar hv)

/-- **Cofactor formula for `sphericalFaceGramMatrix`** in arbitrary dimension `n`. -/
theorem sphericalFaceGramMatrix_eq_cofactor_div (hv : IsNondegenerateSphericalSimplex v)
    (i j : Fin (n + 1)) :
    sphericalFaceGramMatrix v i j = (sphericalGramMatrix v).cofactor i j /
      Real.sqrt ((sphericalGramMatrix v).cofactor i i * (sphericalGramMatrix v).cofactor j j) := by
  have hdet := isNondegenerateSphericalSimplex_iff_det_pos.mp hv
  have hci := cofactor_sphericalGramMatrix_diag_pos hv i
  have hcj := cofactor_sphericalGramMatrix_diag_pos hv j
  have hnorm_eq (a : Fin (n + 1)) : ‖sphericalDualVec v a‖ =
      Real.sqrt ((sphericalGramMatrix v).det⁻¹ * (sphericalGramMatrix v).cofactor a a) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      inner_sphericalDualVec_self hv a a, inv_sphericalGramMatrix_eq_cofactor_div]
  rw [sphericalFaceGramMatrix_apply, sphericalFaceNormal_def, sphericalFaceNormal_def,
    real_inner_smul_left, real_inner_smul_right, inner_sphericalDualVec_self hv i j,
    inv_sphericalGramMatrix_eq_cofactor_div, hnorm_eq i, hnorm_eq j,
    Real.sqrt_mul (inv_nonneg.mpr hdet.le), Real.sqrt_mul (inv_nonneg.mpr hdet.le),
    Real.sqrt_mul hci.le, Real.sqrt_inv]
  have hd_pos : 0 < Real.sqrt (sphericalGramMatrix v).det := Real.sqrt_pos.mpr hdet
  field_simp [hd_pos.ne', hdet.ne', (Real.sqrt_pos.mpr hci).ne', (Real.sqrt_pos.mpr hcj).ne']
  rw [Real.sq_sqrt hdet.le]

/-- Off-diagonal entries of `sphericalFaceGramMatrix v` have `|·| < 1` when `v` is nondegenerate. -/
theorem abs_sphericalFaceGramMatrix_lt_one (hv : IsNondegenerateSphericalSimplex v)
    {i j : Fin (n + 1)} (hij : i ≠ j) : |sphericalFaceGramMatrix v i j| < 1 := by
  rw [sphericalFaceGramMatrix_eq_polar hv, sphericalGramMatrix_apply, abs_lt]
  have hsin := sin_sphericalEdgeLength_pos (isNondegenerateSphericalSimplex_polar hv) hij
  have hcs := Real.cos_sq_add_sin_sq (sphericalEdgeLength (polarSphericalSimplex hv) i j)
  exact ⟨by nlinarith [sq_pos_of_pos hsin], by nlinarith [sq_pos_of_pos hsin]⟩

/-- **Polar Gram recovery in all dimensions `n`** from cofactors of `sphericalFaceGramMatrix`. -/
theorem sphericalGramMatrix_eq_cofactor_faceGramMatrix (hv : IsNondegenerateSphericalSimplex v)
    (i j : Fin (n + 1)) :
    sphericalGramMatrix v i j = (sphericalFaceGramMatrix v).cofactor i j /
      Real.sqrt ((sphericalFaceGramMatrix v).cofactor i i *
        (sphericalFaceGramMatrix v).cofactor j j) := by
  have hpol :=
    sphericalFaceGramMatrix_eq_cofactor_div (isNondegenerateSphericalSimplex_polar hv) i j
  rwa [sphericalFaceGramMatrix_eq_polar (isNondegenerateSphericalSimplex_polar hv),
    polarSphericalSimplex_invol hv, ← sphericalFaceGramMatrix_eq_polar hv] at hpol
end FaceAndPolarImplicit

/-- Every entry of `sphericalFaceGramMatrix v` has absolute value at most `1` unconditionally. -/
theorem abs_sphericalFaceGramMatrix_le_one (i j : Fin (n + 1)) :
    |sphericalFaceGramMatrix v i j| ≤ 1 := by
  by_cases hv : IsNondegenerateSphericalSimplex v
  · by_cases hij : i = j
    · subst hij; rw [sphericalFaceGramMatrix_diag hv]; simp
    · exact (abs_sphericalFaceGramMatrix_lt_one hv hij).le
  · rw [sphericalFaceGramMatrix_eq_zero_of_not_isNondegenerate hv]; simp

/-- Internal **spherical dihedral angle** `arccos (-sphericalFaceGramMatrix v i j) ∈ [0, π]`. -/
noncomputable def sphericalDihedralAngle (i j : Fin (n + 1)) : ℝ :=
  Real.arccos (-sphericalFaceGramMatrix v i j)

theorem sphericalDihedralAngle_def (i j : Fin (n + 1)) :
    sphericalDihedralAngle v i j = Real.arccos (-sphericalFaceGramMatrix v i j) := by rfl

theorem sphericalDihedralAngle_comm (i j : Fin (n + 1)) :
    sphericalDihedralAngle v i j = sphericalDihedralAngle v j i := by
  rw [sphericalDihedralAngle_def, sphericalDihedralAngle_def,
    (isSymm_sphericalFaceGramMatrix v).apply j i]

theorem sphericalDihedralAngle_comp_perm (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    sphericalDihedralAngle (v ∘ σ) i j = sphericalDihedralAngle v (σ i) (σ j) := by
  rw [sphericalDihedralAngle_def, sphericalDihedralAngle_def,
    sphericalFaceGramMatrix_comp_perm, submatrix_apply]

/-- `cos (sphericalDihedralAngle v i j) = -⟪sphericalFaceNormal v i, sphericalFaceNormal v j⟫`. -/
theorem cos_sphericalDihedralAngle (i j : Fin (n + 1)) :
    Real.cos (sphericalDihedralAngle v i j) =
      -⟪sphericalFaceNormal v i, sphericalFaceNormal v j⟫ := by
  have habs := abs_le.mp (abs_sphericalFaceGramMatrix_le_one v i j)
  rw [sphericalDihedralAngle_def, Real.cos_arccos (by linarith) (by linarith),
    sphericalFaceGramMatrix_apply]

section DihedralImplicit
variable {v}
/-- Distinct facets of a nondegenerate spherical simplex meet at a dihedral angle in `(0, π)`. -/
theorem sphericalDihedralAngle_mem_Ioo (hv : IsNondegenerateSphericalSimplex v)
    {i j : Fin (n + 1)} (hij : i ≠ j) : sphericalDihedralAngle v i j ∈ Ioo 0 Real.pi := by
  have habs := abs_lt.mp (abs_sphericalFaceGramMatrix_lt_one hv hij)
  exact ⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩

/-- For distinct facets of a nondegenerate simplex, `0 < sin (sphericalDihedralAngle v i j)`. -/
theorem sin_sphericalDihedralAngle_pos (hv : IsNondegenerateSphericalSimplex v)
    {i j : Fin (n + 1)} (hij : i ≠ j) : 0 < Real.sin (sphericalDihedralAngle v i j) :=
  Real.sin_pos_of_pos_of_lt_pi (sphericalDihedralAngle_mem_Ioo hv hij).1
    (sphericalDihedralAngle_mem_Ioo hv hij).2

/-- Explicit cofactor formula for `cos (sphericalDihedralAngle v i j)` in arbitrary dimension. -/
theorem cos_sphericalDihedralAngle_eq_neg_cofactor_div (hv : IsNondegenerateSphericalSimplex v)
    (i j : Fin (n + 1)) :
    Real.cos (sphericalDihedralAngle v i j) = -(sphericalGramMatrix v).cofactor i j /
      Real.sqrt ((sphericalGramMatrix v).cofactor i i * (sphericalGramMatrix v).cofactor j j) := by
  rw [cos_sphericalDihedralAngle, ← sphericalFaceGramMatrix_apply,
    sphericalFaceGramMatrix_eq_cofactor_div hv, neg_div]

/-- **Polar edge-dihedral supplementarity**: edge lengths of `polarSphericalSimplex hv` equal
`π - sphericalDihedralAngle v i j`. -/
theorem sphericalEdgeLength_polarSphericalSimplex (hv : IsNondegenerateSphericalSimplex v)
    (i j : Fin (n + 1)) :
    sphericalEdgeLength (polarSphericalSimplex hv) i j = Real.pi - sphericalDihedralAngle v i j :=
  by rw [sphericalEdgeLength_def, angle, coe_polarSphericalSimplex_apply,
       coe_polarSphericalSimplex_apply, norm_sphericalFaceNormal hv i,
       norm_sphericalFaceNormal hv j, mul_one, div_one, ← sphericalFaceGramMatrix_apply,
       sphericalDihedralAngle_def, Real.arccos_neg]; ring
end DihedralImplicit
end DualNormalsAndPolar

section OrthogonalDualInvariance
variable {n : ℕ} (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  (v : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
/-- Equivariance of `sphericalDualVec` under orthogonal transformations `e.sphereEquiv 1`. -/
theorem sphericalDualVec_sphereEquiv (i : Fin (n + 1)) :
    sphericalDualVec (fun k ↦ e.sphereEquiv 1 (v k)) i = e (sphericalDualVec v i) := by
  by_cases hv : IsNondegenerateSphericalSimplex v
  · refine (sphericalDualVec_eq_of_inner
      ((isNondegenerateSphericalSimplex_sphereEquiv e v).mpr hv) fun j ↦ ?_).symm
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, e.inner_map_map,
      inner_sphericalDualVec_vertex hv i j]
  · rw [sphericalDualVec_eq_zero_of_not_isNondegenerate
        (mt (isNondegenerateSphericalSimplex_sphereEquiv e v).mp hv),
      sphericalDualVec_eq_zero_of_not_isNondegenerate hv, map_zero]

/-- Equivariance of `sphericalFaceNormal` under orthogonal transformations `e.sphereEquiv 1`. -/
theorem sphericalFaceNormal_sphereEquiv (i : Fin (n + 1)) :
    sphericalFaceNormal (fun k ↦ e.sphereEquiv 1 (v k)) i = e (sphericalFaceNormal v i) := by
  rw [sphericalFaceNormal_def, sphericalFaceNormal_def, sphericalDualVec_sphereEquiv,
    e.norm_map, map_smul]

theorem sphericalFaceGramMatrix_sphereEquiv :
    sphericalFaceGramMatrix (fun k ↦ e.sphereEquiv 1 (v k)) = sphericalFaceGramMatrix v := by
  ext i j; rw [sphericalFaceGramMatrix_apply, sphericalFaceGramMatrix_apply,
    sphericalFaceNormal_sphereEquiv, sphericalFaceNormal_sphereEquiv, e.inner_map_map]

@[simp] theorem sphericalFaceGramMatrix_unitSphereEquiv :
    sphericalFaceGramMatrix (fun k ↦ e.unitSphereEquiv (v k)) = sphericalFaceGramMatrix v := by
  simpa only [LinearIsometryEquiv.sphereEquiv_one] using sphericalFaceGramMatrix_sphereEquiv e v

theorem sphericalDihedralAngle_sphereEquiv (i j : Fin (n + 1)) :
    sphericalDihedralAngle (fun k ↦ e.sphereEquiv 1 (v k)) i j = sphericalDihedralAngle v i j := by
  rw [sphericalDihedralAngle_def, sphericalDihedralAngle_def, sphericalFaceGramMatrix_sphereEquiv]

@[simp] theorem sphericalDihedralAngle_unitSphereEquiv (i j : Fin (n + 1)) :
    sphericalDihedralAngle (fun k ↦ e.unitSphereEquiv (v k)) i j =
      sphericalDihedralAngle v i j := by
  simpa only [LinearIsometryEquiv.sphereEquiv_one] using sphericalDihedralAngle_sphereEquiv e v i j
end OrthogonalDualInvariance

/-! ### 4. Tetrahedral (`n = 3`) complementary-edge angles and `O(n + 1)` congruence rigidity -/
section TetrahedralAndRigidity
/-- Ordered complementary index pair `(a, b)` (`a < b`) of distinct `i, j : Fin 4` satisfying
`{i, j, a, b} = Finset.univ`; evaluates to `(0, 0)` on the diagonal `i = j`. -/
def sphericalFourCompl (i j : Fin 4) : Fin 4 × Fin 4 := match i, j with
  | 0, 1 | 1, 0 => (2, 3) | 0, 2 | 2, 0 => (1, 3) | 0, 3 | 3, 0 => (1, 2)
  | 1, 2 | 2, 1 => (0, 3) | 1, 3 | 3, 1 => (0, 2) | 2, 3 | 3, 2 => (0, 1)
  | _, _ => (0, 0)

@[simp, grind =] theorem sphericalFourCompl_zero_one : sphericalFourCompl 0 1 = (2, 3) := by rfl

@[simp, grind =] theorem sphericalFourCompl_zero_two : sphericalFourCompl 0 2 = (1, 3) := by rfl

@[simp, grind =] theorem sphericalFourCompl_zero_three : sphericalFourCompl 0 3 = (1, 2) := by rfl

@[simp, grind =] theorem sphericalFourCompl_one_two : sphericalFourCompl 1 2 = (0, 3) := by rfl

@[simp, grind =] theorem sphericalFourCompl_one_three : sphericalFourCompl 1 3 = (0, 2) := by rfl

@[simp, grind =] theorem sphericalFourCompl_two_three : sphericalFourCompl 2 3 = (0, 1) := by rfl

theorem sphericalFourCompl_comm (i j : Fin 4) : sphericalFourCompl i j = sphericalFourCompl j i :=
  by fin_cases i <;> fin_cases j <;> rfl

theorem sphericalFourCompl_lt {i j : Fin 4} (hij : i ≠ j) :
    (sphericalFourCompl i j).1 < (sphericalFourCompl i j).2 := by
  fin_cases i <;> fin_cases j <;> simp_all [sphericalFourCompl]

theorem sphericalFourCompl_fst_ne_snd {i j : Fin 4} (hij : i ≠ j) :
    (sphericalFourCompl i j).1 ≠ (sphericalFourCompl i j).2 := (sphericalFourCompl_lt hij).ne

theorem sphericalFourCompl_ne_left {i j : Fin 4} (hij : i ≠ j) :
    (sphericalFourCompl i j).1 ≠ i ∧ (sphericalFourCompl i j).1 ≠ j := by
  fin_cases i <;> fin_cases j <;> simp_all [sphericalFourCompl]

theorem sphericalFourCompl_ne_right {i j : Fin 4} (hij : i ≠ j) :
    (sphericalFourCompl i j).2 ≠ i ∧ (sphericalFourCompl i j).2 ≠ j := by
  fin_cases i <;> fin_cases j <;> simp_all [sphericalFourCompl]

/-- Involution law of `sphericalFourCompl` on distinct indices `i ≠ j`. -/
theorem sphericalFourCompl_invol {i j : Fin 4} (hij : i ≠ j) :
    sphericalFourCompl (sphericalFourCompl i j).1 (sphericalFourCompl i j).2 =
      (min i j, max i j) := by fin_cases i <;> fin_cases j <;> simp_all [sphericalFourCompl]

/-- Membership characterization of `sphericalFourCompl i j` for `i ≠ j`. -/
theorem mem_sphericalFourCompl_iff {i j k : Fin 4} (hij : i ≠ j) :
    (k = (sphericalFourCompl i j).1 ∨ k = (sphericalFourCompl i j).2) ↔ k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [sphericalFourCompl]

/-- Applying `σ` maps the unordered complementary pair of `{i, j}` to that of `{σ i, σ j}`. -/
theorem sphericalFourCompl_map_perm (σ : Equiv.Perm (Fin 4)) {i j : Fin 4} (hij : i ≠ j) :
    ((sphericalFourCompl (σ i) (σ j)).1 = σ (sphericalFourCompl i j).1 ∧
        (sphericalFourCompl (σ i) (σ j)).2 = σ (sphericalFourCompl i j).2) ∨
      ((sphericalFourCompl (σ i) (σ j)).1 = σ (sphericalFourCompl i j).2 ∧
        (sphericalFourCompl (σ i) (σ j)).2 = σ (sphericalFourCompl i j).1) := by
  have hσij := σ.injective.ne hij; have hne := σ.injective.ne (sphericalFourCompl_fst_ne_snd hij)
  have h1 := sphericalFourCompl_ne_left hij; have h2 := sphericalFourCompl_ne_right hij
  rcases (mem_sphericalFourCompl_iff hσij).mpr ⟨σ.injective.ne h1.1, σ.injective.ne h1.2⟩ with
      ha | ha <;>
    rcases (mem_sphericalFourCompl_iff hσij).mpr ⟨σ.injective.ne h2.1, σ.injective.ne h2.2⟩ with
      hb | hb
  · exact (hne (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha.symm, hb.symm⟩
  · exact Or.inr ⟨hb.symm, ha.symm⟩
  · exact (hne (ha.trans hb.symm)).elim

section EdgeDihedral
variable (v : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
/-- The internal **dihedral angle along edge `{i, j}`** of a spherical tetrahedron `v` on `S^3`. -/
noncomputable def sphericalEdgeDihedralAngle (i j : Fin 4) : ℝ :=
  sphericalDihedralAngle v (sphericalFourCompl i j).1 (sphericalFourCompl i j).2

theorem sphericalEdgeDihedralAngle_def (i j : Fin 4) :
    sphericalEdgeDihedralAngle v i j =
      sphericalDihedralAngle v (sphericalFourCompl i j).1 (sphericalFourCompl i j).2 := by rfl

theorem sphericalEdgeDihedralAngle_comm (i j : Fin 4) :
    sphericalEdgeDihedralAngle v i j = sphericalEdgeDihedralAngle v j i := by
  rw [sphericalEdgeDihedralAngle_def, sphericalEdgeDihedralAngle_def, sphericalFourCompl_comm]

theorem sphericalEdgeDihedralAngle_comp_perm (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    sphericalEdgeDihedralAngle (v ∘ σ) i j = sphericalEdgeDihedralAngle v (σ i) (σ j) := by
  rw [sphericalEdgeDihedralAngle_def, sphericalEdgeDihedralAngle_def,
    sphericalDihedralAngle_comp_perm]
  by_cases hij : i = j
  · subst hij; have hdiag (k : Fin 4) : sphericalFourCompl k k = (0, 0) := by fin_cases k <;> rfl
    rw [hdiag i, hdiag (σ i)]; by_cases hv : IsNondegenerateSphericalSimplex v
    · rw [sphericalDihedralAngle_def, sphericalDihedralAngle_def,
        sphericalFaceGramMatrix_diag hv, sphericalFaceGramMatrix_diag hv]
    · rw [sphericalDihedralAngle_def, sphericalDihedralAngle_def,
        sphericalFaceGramMatrix_eq_zero_of_not_isNondegenerate hv]; simp
  · rcases sphericalFourCompl_map_perm σ hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
    · rw [← h1, ← h2, sphericalDihedralAngle_comm]

/-- Cosine of `sphericalEdgeDihedralAngle v i j` in terms of the complementary face normals. -/
theorem cos_sphericalEdgeDihedralAngle (i j : Fin 4) :
    Real.cos (sphericalEdgeDihedralAngle v i j) =
      -⟪sphericalFaceNormal v (sphericalFourCompl i j).1,
        sphericalFaceNormal v (sphericalFourCompl i j).2⟫ := cos_sphericalDihedralAngle v _ _
variable {v}
/-- For `i ≠ j` of a nondegenerate tetrahedron, `sphericalEdgeDihedralAngle v i j ∈ (0, π)`. -/
theorem sphericalEdgeDihedralAngle_mem_Ioo (hv : IsNondegenerateSphericalSimplex v)
    {i j : Fin 4} (hij : i ≠ j) : sphericalEdgeDihedralAngle v i j ∈ Ioo 0 Real.pi :=
  sphericalDihedralAngle_mem_Ioo hv (sphericalFourCompl_fst_ne_snd hij)

/-- For `i ≠ j` of a nondegenerate tetrahedron, `0 < sin (sphericalEdgeDihedralAngle v i j)`. -/
theorem sin_sphericalEdgeDihedralAngle_pos (hv : IsNondegenerateSphericalSimplex v)
    {i j : Fin 4} (hij : i ≠ j) : 0 < Real.sin (sphericalEdgeDihedralAngle v i j) :=
  sin_sphericalDihedralAngle_pos hv (sphericalFourCompl_fst_ne_snd hij)

/-- Explicit cofactor formula for `cos (sphericalEdgeDihedralAngle v i j)` on `S^3`. -/
theorem cos_sphericalEdgeDihedralAngle_eq_neg_cofactor_div
    (hv : IsNondegenerateSphericalSimplex v) (i j : Fin 4) :
    Real.cos (sphericalEdgeDihedralAngle v i j) =
      -(sphericalGramMatrix v).cofactor (sphericalFourCompl i j).1 (sphericalFourCompl i j).2 /
        Real.sqrt ((sphericalGramMatrix v).cofactor (sphericalFourCompl i j).1
            (sphericalFourCompl i j).1 *
          (sphericalGramMatrix v).cofactor (sphericalFourCompl i j).2
            (sphericalFourCompl i j).2) :=
  cos_sphericalDihedralAngle_eq_neg_cofactor_div hv _ _
end EdgeDihedral
theorem sphericalEdgeDihedralAngle_sphereEquiv
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (v : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i j : Fin 4) :
    sphericalEdgeDihedralAngle (fun k ↦ e.sphereEquiv 1 (v k)) i j =
      sphericalEdgeDihedralAngle v i j := by
  rw [sphericalEdgeDihedralAngle_def, sphericalEdgeDihedralAngle_def,
    sphericalDihedralAngle_sphereEquiv]

@[simp] theorem sphericalEdgeDihedralAngle_unitSphereEquiv
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (v : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i j : Fin 4) :
    sphericalEdgeDihedralAngle (fun k ↦ e.unitSphereEquiv (v k)) i j =
      sphericalEdgeDihedralAngle v i j := by
  simpa only [LinearIsometryEquiv.sphereEquiv_one] using
    sphericalEdgeDihedralAngle_sphereEquiv e v i j
section RigidityGeneral
variable {n : ℕ} {v w : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
/-- **Orthogonal congruence rigidity (`O(n + 1)`)**: if `v` is nondegenerate and
`sphericalGramMatrix v = sphericalGramMatrix w`, there exists a unique linear isometric equivalence
of `EuclideanSpace ℝ (Fin (n + 1))` carrying `v` to `w` vertexwise. -/
theorem existsUnique_linearIsometryEquiv_of_sphericalGramMatrix_eq
    (hv : IsNondegenerateSphericalSimplex v) (hG : sphericalGramMatrix v = sphericalGramMatrix w) :
    ∃! e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ∀ i, e.sphereEquiv 1 (v i) = w i := by
  have hw : IsNondegenerateSphericalSimplex w := isNondegenerateSphericalSimplex_iff_det_pos.mpr
    (hG ▸ isNondegenerateSphericalSimplex_iff_det_pos.mp hv)
  have hcard : Fintype.card (Fin (n + 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  let b := basisOfLinearIndependentOfCardEqFinrank hv hcard
  let b' := basisOfLinearIndependentOfCardEqFinrank hw hcard
  have hb (i : Fin (n + 1)) : b i = (v i).1 :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hv hcard) i
  have hb' (i : Fin (n + 1)) : b' i = (w i).1 :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hw hcard) i
  let L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    b.equiv b' (Equiv.refl _)
  have hinner_basis (i j : Fin (n + 1)) : ⟪b' i, b' j⟫ = ⟪b i, b j⟫ := by
    rw [hb i, hb j, hb' i, hb' j, ← sphericalGramMatrix_eq_inner,
      ← sphericalGramMatrix_eq_inner, hG]
  have hnorm (x : EuclideanSpace ℝ (Fin (n + 1))) : ‖L x‖ = ‖x‖ := by
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      conv_lhs => rw [← b.sum_repr x]
      conv_rhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hLi : L (b i) = b' i := by simp [L]
      have hLj : L (b j) = b' j := by simp [L]
      rw [hLi, hLj, hinner_basis j i]
    nlinarith [norm_nonneg (L x), norm_nonneg x]
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { L with norm_map' := hnorm }
  have he (i : Fin (n + 1)) : e.sphereEquiv 1 (v i) = w i := by
    apply Subtype.ext; rw [LinearIsometryEquiv.coe_sphereEquiv_apply]
    change L (v i).1 = (w i).1; rw [← hb i, ← hb' i]; simp [L]
  refine ⟨e, he, fun e' he' ↦ ?_⟩
  have hlin : e'.toLinearEquiv.toLinearMap = e.toLinearEquiv.toLinearMap := b.ext fun i ↦ by
    rw [hb i]; change e' (v i).1 = e (v i).1
    rw [← LinearIsometryEquiv.coe_sphereEquiv_apply e' 1 (v i),
      ← LinearIsometryEquiv.coe_sphereEquiv_apply e 1 (v i), he' i, he i]
  exact LinearIsometryEquiv.ext fun x ↦ DFunLike.congr_fun hlin x

/-- Two spherical `n`-simplices, the first nondegenerate, are `O(n + 1)`-congruent iff they have
equal Gram matrices. -/
theorem exists_linearIsometryEquiv_iff_sphericalGramMatrix_eq
    (hv : IsNondegenerateSphericalSimplex v) :
    (∃ e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ∀ i, e.sphereEquiv 1 (v i) = w i) ↔ sphericalGramMatrix v = sphericalGramMatrix w :=
  ⟨fun ⟨e, hmap⟩ ↦ by
      rw [← (funext hmap : (fun i ↦ e.sphereEquiv 1 (v i)) = w), sphericalGramMatrix_sphereEquiv],
    fun hG ↦ let ⟨e, he, _⟩ := existsUnique_linearIsometryEquiv_of_sphericalGramMatrix_eq hv hG
      ⟨e, he⟩⟩

/-- **Polar Gram rigidity in all dimensions `n`**: nondegenerate spherical `n`-simplices have equal
face Gram matrices iff they have equal vertex Gram matrices. -/
theorem sphericalFaceGramMatrix_eq_iff_sphericalGramMatrix_eq
    (hv : IsNondegenerateSphericalSimplex v) (hw : IsNondegenerateSphericalSimplex w) :
    sphericalFaceGramMatrix v = sphericalFaceGramMatrix w ↔
      sphericalGramMatrix v = sphericalGramMatrix w :=
  ⟨fun hF ↦ by ext i j; rw [sphericalGramMatrix_eq_cofactor_faceGramMatrix hv,
      sphericalGramMatrix_eq_cofactor_faceGramMatrix hw, hF],
    fun hG ↦ by ext i j; rw [sphericalFaceGramMatrix_eq_cofactor_div hv,
      sphericalFaceGramMatrix_eq_cofactor_div hw, hG]⟩
end RigidityGeneral

/-- **Dihedral-angle rigidity of spherical tetrahedra (`n = 3`)**: nondegenerate spherical
tetrahedra on `S^3` have equal edge dihedral angles iff they have equal Gram matrices. -/
theorem sphericalEdgeDihedralAngle_eq_iff_sphericalGramMatrix_eq
    {v w : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hv : IsNondegenerateSphericalSimplex v) (hw : IsNondegenerateSphericalSimplex w) :
    (∀ i j : Fin 4, i ≠ j →
      sphericalEdgeDihedralAngle v i j = sphericalEdgeDihedralAngle w i j) ↔
      sphericalGramMatrix v = sphericalGramMatrix w := by
  rw [← sphericalFaceGramMatrix_eq_iff_sphericalGramMatrix_eq hv hw]
  refine ⟨fun hθ ↦ ?_, fun hF i j _ ↦ by
    rw [sphericalEdgeDihedralAngle_def, sphericalEdgeDihedralAngle_def,
      sphericalDihedralAngle_def, sphericalDihedralAngle_def, hF]⟩
  ext a b; by_cases hab : a = b
  · subst hab; rw [sphericalFaceGramMatrix_diag hv, sphericalFaceGramMatrix_diag hw]
  · set i := (sphericalFourCompl a b).1; set j := (sphericalFourCompl a b).2
    have hcos := congrArg Real.cos (hθ i j (sphericalFourCompl_fst_ne_snd hab))
    rw [cos_sphericalEdgeDihedralAngle, cos_sphericalEdgeDihedralAngle, neg_inj,
      ← sphericalFaceGramMatrix_apply, ← sphericalFaceGramMatrix_apply,
      sphericalFourCompl_invol hab] at hcos
    rcases le_total a b with hle | hle
    · simpa [min_eq_left hle, max_eq_right hle] using hcos
    · rw [(isSymm_sphericalFaceGramMatrix v).apply b a,
        (isSymm_sphericalFaceGramMatrix w).apply b a]
      simpa [min_eq_right hle, max_eq_left hle] using hcos
end TetrahedralAndRigidity

/-! ### 5. Canonical positive and negative witnesses -/
section Witnesses
private lemma orthogonalSphericalSimplex_mem (n : ℕ) (i : Fin (n + 1)) :
    EuclideanSpace.single i (1 : ℝ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.single, PiLp.norm_single, norm_one]

/-- Canonical right-angled **orthogonal spherical `n`-simplex** (`EuclideanSpace.single i 1`). -/
noncomputable def orthogonalSphericalSimplex (n : ℕ) :
    Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  fun i ↦ ⟨EuclideanSpace.single i 1, orthogonalSphericalSimplex_mem n i⟩

@[simp, grind =] theorem coe_orthogonalSphericalSimplex_apply (n : ℕ) (i : Fin (n + 1)) :
    (orthogonalSphericalSimplex n i : EuclideanSpace ℝ (Fin (n + 1))) =
      EuclideanSpace.single i 1 := by rfl

theorem sphericalVertexMatrix_orthogonalSphericalSimplex (n : ℕ) :
    sphericalVertexMatrix (orthogonalSphericalSimplex n) = 1 := by
  ext i j; simp [sphericalVertexMatrix_apply, EuclideanSpace.single, Matrix.one_apply, eq_comm]

/-- `orthogonalSphericalSimplex n` is nondegenerate in every dimension `n`. -/
theorem isNondegenerateSphericalSimplex_orthogonalSphericalSimplex (n : ℕ) :
    IsNondegenerateSphericalSimplex (orthogonalSphericalSimplex n) := by
  rw [isNondegenerateSphericalSimplex_iff_det_ne_zero,
    sphericalVertexMatrix_orthogonalSphericalSimplex, det_one]; exact one_ne_zero

/-- The Gram matrix of `orthogonalSphericalSimplex n` is the identity matrix `1`. -/
theorem sphericalGramMatrix_orthogonalSphericalSimplex (n : ℕ) :
    sphericalGramMatrix (orthogonalSphericalSimplex n) = 1 := by
  rw [sphericalGramMatrix_eq_mul_transpose, sphericalVertexMatrix_orthogonalSphericalSimplex,
    transpose_one, one_mul]

/-- The face Gram matrix of `orthogonalSphericalSimplex n` is the identity matrix `1`. -/
theorem sphericalFaceGramMatrix_orthogonalSphericalSimplex (n : ℕ) :
    sphericalFaceGramMatrix (orthogonalSphericalSimplex n) = 1 := by
  ext i j; rw [sphericalFaceGramMatrix_eq_cofactor_div
      (isNondegenerateSphericalSimplex_orthogonalSphericalSimplex n),
    sphericalGramMatrix_orthogonalSphericalSimplex, Matrix.cofactor_one,
    Matrix.one_apply_eq i, Matrix.one_apply_eq j, mul_one, Real.sqrt_one, div_one]

/-- Distinct facets of `orthogonalSphericalSimplex n` meet at dihedral angle `π / 2`. -/
theorem sphericalDihedralAngle_orthogonalSphericalSimplex {n : ℕ} {i j : Fin (n + 1)}
    (hij : i ≠ j) : sphericalDihedralAngle (orthogonalSphericalSimplex n) i j = Real.pi / 2 := by
  rw [sphericalDihedralAngle_def, sphericalFaceGramMatrix_orthogonalSphericalSimplex,
    Matrix.one_apply_ne hij, neg_zero, Real.arccos_zero]

private noncomputable def acuteRationalCoords : Fin 4 → Fin 4 → ℝ
  | 0 => ![1, 0, 0, 0] | 1 => ![3 / 5, 4 / 5, 0, 0]
  | 2 => ![3 / 5, 16 / 25, 12 / 25, 0] | 3 => ![3 / 5, 16 / 25, 36 / 125, 48 / 125]

private lemma acuteRationalCoords_mem (i : Fin 4) :
    WithLp.toLp 2 (acuteRationalCoords i) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖WithLp.toLp 2 (acuteRationalCoords i)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
    fin_cases i <;> simp [acuteRationalCoords] <;> norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 (acuteRationalCoords i))]

/-- Canonical strictly acute non-orthogonal rational spherical tetrahedron on `S^3`. -/
noncomputable def acuteRationalTetrahedron :
    Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  fun i ↦ ⟨WithLp.toLp 2 (acuteRationalCoords i), acuteRationalCoords_mem i⟩

theorem coe_acuteRationalTetrahedron :
    (acuteRationalTetrahedron 0).1 = WithLp.toLp 2 ![1, 0, 0, 0] ∧
      (acuteRationalTetrahedron 1).1 = WithLp.toLp 2 ![3 / 5, 4 / 5, 0, 0] ∧
      (acuteRationalTetrahedron 2).1 = WithLp.toLp 2 ![3 / 5, 16 / 25, 12 / 25, 0] ∧
      (acuteRationalTetrahedron 3).1 = WithLp.toLp 2 ![3 / 5, 16 / 25, 36 / 125, 48 / 125] :=
  by exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact determinant `2304 / 15625` of `sphericalVertexMatrix acuteRationalTetrahedron`. -/
theorem det_sphericalVertexMatrix_acuteRationalTetrahedron :
    (sphericalVertexMatrix acuteRationalTetrahedron).det = 2304 / 15625 := by
  have hup : ((sphericalVertexMatrix acuteRationalTetrahedron)ᵀ).BlockTriangular id := by
    intro i j hij; change sphericalVertexMatrix acuteRationalTetrahedron j i = 0
    fin_cases i <;> fin_cases j <;>
      simp_all [sphericalVertexMatrix_apply, acuteRationalTetrahedron, acuteRationalCoords]
  rw [← det_transpose, Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_four]
  simp only [transpose_apply, sphericalVertexMatrix_apply, acuteRationalTetrahedron,
    acuteRationalCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- `acuteRationalTetrahedron` is a nondegenerate spherical tetrahedron on `S^3`. -/
theorem isNondegenerateSphericalSimplex_acuteRationalTetrahedron :
    IsNondegenerateSphericalSimplex acuteRationalTetrahedron := by
  rw [isNondegenerateSphericalSimplex_iff_det_ne_zero,
    det_sphericalVertexMatrix_acuteRationalTetrahedron]; norm_num

/-- Exact Gram determinant `(2304 / 15625) ^ 2` of `acuteRationalTetrahedron`. -/
theorem det_sphericalGramMatrix_acuteRationalTetrahedron :
    (sphericalGramMatrix acuteRationalTetrahedron).det = (2304 / 15625 : ℝ) ^ 2 := by
  rw [det_sphericalGramMatrix, det_sphericalVertexMatrix_acuteRationalTetrahedron]

/-- Every off-diagonal Gram entry of `acuteRationalTetrahedron` lies strictly in `(0, 1)`. -/
theorem sphericalGramMatrix_acuteRationalTetrahedron_mem_Ioo :
    ∀ i j : Fin 4, i ≠ j → 0 < sphericalGramMatrix acuteRationalTetrahedron i j ∧
      sphericalGramMatrix acuteRationalTetrahedron i j < 1 := by
  intro i j hij; rw [sphericalGramMatrix_eq_inner, PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp_all [acuteRationalTetrahedron, acuteRationalCoords] <;> norm_num

/-- Negative witness: for `1 ≤ n`, any constant vertex tuple `fun _ ↦ p` on `S^n` is degenerate. -/
theorem not_isNondegenerateSphericalSimplex_const {n : ℕ} (hn : 1 ≤ n)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ¬ IsNondegenerateSphericalSimplex (fun _ : Fin (n + 1) ↦ p) := fun hv ↦
  (show (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ by simp) (hv.injective rfl)
end Witnesses
end InnerProductGeometry
