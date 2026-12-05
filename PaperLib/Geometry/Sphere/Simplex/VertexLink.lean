module

public import PaperLib.Geometry.Sphere.Simplex.Basic
public import PaperLib.Geometry.Sphere.Simplex.PolarTriangle

/-!
# Half-Space Cone Characterization, Vertex Links, and Tetrahedral Gram Determinant

Closed spherical simplex cone hulls via outward unit face normals on `S^n`, orientation-preserving
`SO(n + 1)` / `SO(4)` north-pole alignment and face-to-edge normal reduction, intrinsic unit-tangent
vertex links of spherical tetrahedra on `S^3`, the vertex-link dihedral identity (`Γ = E`), the
Schur-complement Gram determinant factorization, and the Freidel–Louapre square-root formula.

## Main declarations
- **Half-space cone hull**: `eq_neg_sum_inner_sphericalDualVec_smul`,
  `mem_closedSphericalSimplexHull_iff_inner_sphericalFaceNormal_nonpos`,
  `exists_pos_sum_smul_iff_inner_sphericalFaceNormal_neg`, `isCompact_closedSphericalSimplexHull`.
- **North-pole alignment**: `euclideanCons`, `exists_specialOrthogonal_sphereEquiv_eq_zero`,
  `northPoleLinkSimplex`, `sphericalFaceNormal_eq_euclideanCons_northPoleLinkSimplex`.
- **Intrinsic vertex link**: `sphericalInitialTangent`, `inner_sphericalInitialTangent`,
  `sphericalVertexLinkGram`, `sphericalGramMatrix_northPoleLinkSimplex`.
- **Dihedral identity & Freidel–Louapre**: `sphericalDihedralAngle_fin3_one_two`,
  `isSphericalTriangleSides_vertexLink`, `sphericalTriangleAngle_vertexLink_eq_edgeDihedralAngle`,
  `isSphericalTriangleAngles_edgeDihedralAngles`,
  `det_sphericalGramMatrix_eq_sin_sq_mul_vertexLinkGram`,
  `sqrt_det_sphericalGramMatrix_eq_freidel_louapre`.
- **Benchmarks**: `mem_closedSphericalSimplexHull_orthogonalSphericalSimplex_iff`,
  `northPoleLinkSimplex_orthogonalSphericalSimplex`,
  `cos_sphericalEdgeDihedralAngle_acuteRationalTetrahedron_zero_one`.
-/

public section
open Matrix Metric Real Set WithLp
open scoped RealInnerProductSpace
namespace InnerProductGeometry

private lemma norm_coe_sphere_one {m : ℕ} (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2

/-! ### 1. Half-space characterization of the closed spherical simplex cone hull -/
section HullFaceNormal
variable {n : ℕ} {v : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}

private lemma norm_sphericalDualVec_mul_inner_faceNormal (hv : IsNondegenerateSphericalSimplex v)
    (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    ‖sphericalDualVec v i‖ * ⟪y, sphericalFaceNormal v i⟫ = ⟪y, sphericalDualVec v i⟫ := by
  rw [sphericalFaceNormal_def, real_inner_smul_right, ← mul_assoc,
    mul_inv_cancel₀ (norm_sphericalDualVec_pos hv i).ne', one_mul]

/-- **Uniqueness of dual-basis coordinates** `t i = -⟪y, sphericalDualVec v i⟫`. -/
theorem eq_neg_inner_sphericalDualVec_of_eq_sum_smul (hv : IsNondegenerateSphericalSimplex v)
    {y : EuclideanSpace ℝ (Fin (n + 1))} {t : Fin (n + 1) → ℝ}
    (hy : y = ∑ i : Fin (n + 1), t i • (v i).1) (i : Fin (n + 1)) :
    t i = -⟪y, sphericalDualVec v i⟫ := by
  have hpair : ⟪y, sphericalDualVec v i⟫ = -t i := by
    rw [hy, sum_inner, Fintype.sum_eq_single i (fun j hji ↦ by
      rw [real_inner_smul_left, real_inner_comm, inner_sphericalDualVec_vertex hv i j]
      simp [hji.symm]), real_inner_smul_left, real_inner_comm, inner_sphericalDualVec_vertex hv i i]
    simp
  linarith

/-- Coordinate expansion `y = -∑ i, ⟪y, sphericalDualVec v i⟫ • (v i).1` for nondegenerate `v`. -/
theorem eq_neg_sum_inner_sphericalDualVec_smul (hv : IsNondegenerateSphericalSimplex v)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    y = -∑ i : Fin (n + 1), ⟪y, sphericalDualVec v i⟫ • (v i).1 := by
  have hli := isNondegenerateSphericalSimplex_iff.mp hv
  have hcard : Fintype.card (Fin (n + 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb (i : Fin (n + 1)) : b i = (v i).1 :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have hy : y = ∑ i : Fin (n + 1), (b.repr y i) • (v i).1 := by simpa [hb] using (b.sum_repr y).symm
  have ht := eq_neg_inner_sphericalDualVec_of_eq_sum_smul hv hy
  conv_lhs => rw [hy]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [ht i]]; simp [neg_smul, Finset.sum_neg_distrib]

/-- Expansion of `y ∈ EuclideanSpace ℝ (Fin (n + 1))` in terms of `sphericalFaceNormal v i`. -/
theorem eq_neg_sum_norm_mul_inner_sphericalFaceNormal_smul (hv : IsNondegenerateSphericalSimplex v)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : y = -∑ i : Fin (n + 1),
      (‖sphericalDualVec v i‖ * ⟪y, sphericalFaceNormal v i⟫) • (v i).1 := by
  conv_lhs => rw [eq_neg_sum_inner_sphericalDualVec_smul hv y]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦
    congrArg (· • (v i).1) (norm_sphericalDualVec_mul_inner_faceNormal hv y i).symm

/-- **Half-space characterization of the simplicial cone** `cone(v)` via `sphericalFaceNormal`. -/
theorem exists_nonneg_sum_smul_iff_inner_sphericalFaceNormal_nonpos
    (hv : IsNondegenerateSphericalSimplex v) {y : EuclideanSpace ℝ (Fin (n + 1))} :
    (∃ t : Fin (n + 1) → ℝ, (∀ i, 0 ≤ t i) ∧ y = ∑ i, t i • (v i).1) ↔
      ∀ i : Fin (n + 1), ⟪y, sphericalFaceNormal v i⟫ ≤ 0 := by
  refine ⟨fun ⟨t, ht, hy⟩ i ↦ ?_, fun h ↦
    ⟨fun i ↦ -(‖sphericalDualVec v i‖ * ⟪y, sphericalFaceNormal v i⟫), fun i ↦ ?_, ?_⟩⟩
  · have hti := eq_neg_inner_sphericalDualVec_of_eq_sum_smul hv hy i
    rw [← norm_sphericalDualVec_mul_inner_faceNormal hv y i] at hti
    exact nonpos_of_mul_nonpos_right (by linarith [ht i]) (norm_sphericalDualVec_pos hv i)
  · linarith [mul_nonpos_of_nonneg_of_nonpos (norm_sphericalDualVec_pos hv i).le (h i)]
  · simpa only [neg_smul, Finset.sum_neg_distrib] using
      eq_neg_sum_norm_mul_inner_sphericalFaceNormal_smul hv y

/-- **Half-space characterization of `closedSphericalSimplexHull`** via `sphericalFaceNormal`. -/
theorem mem_closedSphericalSimplexHull_iff_inner_sphericalFaceNormal_nonpos
    (hv : IsNondegenerateSphericalSimplex v)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    x ∈ closedSphericalSimplexHull v ↔ ∀ i : Fin (n + 1), ⟪x.1, sphericalFaceNormal v i⟫ ≤ 0 := by
  rw [mem_closedSphericalSimplexHull_iff,
    exists_nonneg_sum_smul_iff_inner_sphericalFaceNormal_nonpos hv]

/-- **Strict half-space characterization** of positive vertex combinations on `S^n`. -/
theorem exists_pos_sum_smul_iff_inner_sphericalFaceNormal_neg
    (hv : IsNondegenerateSphericalSimplex v)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    (∃ t : Fin (n + 1) → ℝ, (∀ i, 0 < t i) ∧ x.1 = ∑ i, t i • (v i).1) ↔
      ∀ i : Fin (n + 1), ⟪x.1, sphericalFaceNormal v i⟫ < 0 := by
  refine ⟨fun ⟨t, ht, hx⟩ i ↦ ?_, fun h ↦
    ⟨fun i ↦ -(‖sphericalDualVec v i‖ * ⟪x.1, sphericalFaceNormal v i⟫), fun i ↦ ?_, ?_⟩⟩
  · have hti := eq_neg_inner_sphericalDualVec_of_eq_sum_smul hv hx i
    rw [← norm_sphericalDualVec_mul_inner_faceNormal hv x.1 i] at hti
    exact neg_of_mul_neg_right (by linarith [ht i]) (norm_sphericalDualVec_pos hv i).le
  · linarith [mul_neg_of_pos_of_neg (norm_sphericalDualVec_pos hv i) (h i)]
  · simpa only [neg_smul, Finset.sum_neg_distrib] using
      eq_neg_sum_norm_mul_inner_sphericalFaceNormal_smul hv x.1

/-- For any nondegenerate spherical `n`-simplex `v`, `closedSphericalSimplexHull v` is compact. -/
theorem isCompact_closedSphericalSimplexHull (hv : IsNondegenerateSphericalSimplex v) :
    IsCompact (closedSphericalSimplexHull v) := by
  have hcomp : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have heq : closedSphericalSimplexHull v =
      ⋂ i : Fin (n + 1), {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
        ⟪x.1, sphericalFaceNormal v i⟫ ≤ 0} := by
    ext x; simp [mem_closedSphericalSimplexHull_iff_inner_sphericalFaceNormal_nonpos hv]
  rw [heq]; exact (isClosed_iInter fun i ↦
    isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const).isCompact
end HullFaceNormal

/-! ### 2. Orientation-preserving `SO(n + 1)` / `SO(4)` north-pole alignment and normal reduction -/
section NorthPoleAlignment
/-- Prepends a head scalar `c : ℝ` at index `0` to `y : EuclideanSpace ℝ (Fin n)`. -/
def euclideanCons {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Fin.cons c y.ofLp)

theorem euclideanCons_def {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    euclideanCons c y = WithLp.toLp 2 (Fin.cons c y.ofLp) := by rfl

@[simp, grind =] theorem ofLp_euclideanCons {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (euclideanCons c y).ofLp = Fin.cons c y.ofLp := by rfl

theorem euclideanCons_zero {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (euclideanCons c y).ofLp 0 = c := by rfl

theorem euclideanCons_succ {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (euclideanCons c y).ofLp i.succ = y.ofLp i := by rfl

/-- `euclideanCons 1 0` equals the north-pole vertex `(orthogonalSphericalSimplex n 0).1`. -/
theorem euclideanCons_one_zero {n : ℕ} :
    euclideanCons (1 : ℝ) (0 : EuclideanSpace ℝ (Fin n)) = (orthogonalSphericalSimplex n 0).1 := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [EuclideanSpace.single]

/-- Inner product of two `euclideanCons` vectors splits into head and tail parts. -/
theorem inner_euclideanCons {n : ℕ} (c₁ c₂ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪euclideanCons c₁ y₁, euclideanCons c₂ y₂⟫ = c₁ * c₂ + ⟪y₁, y₂⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]; simp [mul_comm]

/-- Squared Euclidean norm of `euclideanCons c y` equals `c ^ 2 + ‖y‖ ^ 2`. -/
theorem norm_sq_euclideanCons {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖euclideanCons c y‖ ^ 2 = c ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanCons, real_inner_self_eq_norm_sq]; ring

private lemma eq_euclideanCons_ofLp_zero_tail {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x = euclideanCons (x.ofLp 0) (WithLp.toLp 2 (Fin.tail x.ofLp)) := by
  ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma det_linearIsometryEquiv_eq_det_orthogonal {n : ℕ}
    (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    LinearMap.det R.toLinearEquiv.toLinearMap =
      (sphericalVertexMatrix (fun k ↦ R.sphereEquiv 1 (orthogonalSphericalSimplex n k))).det := by
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b R.toLinearEquiv.toLinearMap,
    ← det_transpose (sphericalVertexMatrix _)]
  congr 1; ext i j
  simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

private lemma det_linearIsometryEquiv_eq_one_or_neg_one {n : ℕ}
    (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∨
      LinearMap.det R.toLinearEquiv.toLinearMap = -1 := by
  refine sq_eq_one_iff.mp ?_
  rw [det_linearIsometryEquiv_eq_det_orthogonal R, ← det_sphericalGramMatrix,
    sphericalGramMatrix_sphereEquiv, sphericalGramMatrix_orthogonalSphericalSimplex, det_one]

/-- Transforming `v` by `R.sphereEquiv 1` multiplies `(sphericalVertexMatrix v).det` by `det R`. -/
theorem det_sphericalVertexMatrix_sphereEquiv {n : ℕ}
    (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (v : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphericalVertexMatrix (fun i ↦ R.sphereEquiv 1 (v i))).det =
      (sphericalVertexMatrix v).det * LinearMap.det R.toLinearEquiv.toLinearMap := by
  rw [det_linearIsometryEquiv_eq_det_orthogonal R, ← det_mul]; congr 1; ext i j
  have hexp : (v i).1 = ∑ k : Fin (n + 1), ((v i).1.ofLp k) • EuclideanSpace.single k (1 : ℝ) := by
    ext m; simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
  have hmap : R (v i).1 =
      ∑ k : Fin (n + 1), ((v i).1.ofLp k) • R (EuclideanSpace.single k (1 : ℝ)) := by
    conv_lhs => rw [hexp]
    simp [map_sum, map_smul]
  simp [sphericalVertexMatrix_apply, Matrix.mul_apply, hmap]

private noncomputable def coordReflOne {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun x := WithLp.toLp 2 (fun i ↦ if i = ⟨1, by omega⟩ then -x.ofLp i else x.ofLp i)
  map_add' x y := by ext i; dsimp; split_ifs <;> ring
  map_smul' c x := by ext i; dsimp; split_ifs <;> simp
  invFun x := WithLp.toLp 2 (fun i ↦ if i = ⟨1, by omega⟩ then -x.ofLp i else x.ofLp i)
  left_inv x := by ext i; dsimp; split_ifs <;> simp
  right_inv x := by ext i; dsimp; split_ifs <;> simp
  norm_map' x := by
    dsimp; set y : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (fun i ↦ if i = ⟨1, by omega⟩ then -x.ofLp i else x.ofLp i)
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [y]; split_ifs <;> simp
    nlinarith [norm_nonneg y, norm_nonneg x]

private lemma det_coordReflOne {n : ℕ} (hn : 1 ≤ n) :
    LinearMap.det (coordReflOne hn).toLinearEquiv.toLinearMap = -1 := by
  rw [det_linearIsometryEquiv_eq_det_orthogonal]
  have hdiag : sphericalVertexMatrix
      (fun k ↦ (coordReflOne hn).sphereEquiv 1 (orthogonalSphericalSimplex n k)) =
      Matrix.diagonal (fun k : Fin (n + 1) ↦ if k = ⟨1, by omega⟩ then (-1 : ℝ) else 1) := by
    ext i j; by_cases hij : i = j <;> simp [coordReflOne, EuclideanSpace.single, hij, eq_comm]
  rw [hdiag, det_diagonal]; simp [Finset.prod_ite_eq']

private lemma coordReflOne_sphereEquiv_zero {n : ℕ} (hn : 1 ≤ n) :
    (coordReflOne hn).sphereEquiv 1 (orthogonalSphericalSimplex n 0) =
      orthogonalSphericalSimplex n 0 := by
  apply Subtype.ext; ext i
  have h01 : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  by_cases hi : i = ⟨1, by omega⟩ <;> simp [coordReflOne, EuclideanSpace.single, hi, Ne.symm h01]

/-- **Transitivity of `SO(n + 1)` to the north pole** for `1 ≤ n`. -/
theorem exists_specialOrthogonal_sphereEquiv_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧
        R.sphereEquiv 1 p = orthogonalSphericalSimplex n 0 := by
  obtain ⟨R₀, hR₀⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ)
    p.2 (orthogonalSphericalSimplex n 0).2
  have hp₀ : R₀.sphereEquiv 1 p = orthogonalSphericalSimplex n 0 := Subtype.ext (by simpa using hR₀)
  rcases det_linearIsometryEquiv_eq_one_or_neg_one R₀ with hdet | hdet
  · exact ⟨R₀, hdet, hp₀⟩
  · refine ⟨R₀.trans (coordReflOne hn), ?_, ?_⟩
    · change LinearMap.det
        ((coordReflOne hn).toLinearEquiv.toLinearMap.comp R₀.toLinearEquiv.toLinearMap) = 1
      rw [LinearMap.det_comp, det_coordReflOne hn, hdet]; ring
    · rw [LinearIsometryEquiv.sphereEquiv_trans, Equiv.trans_apply, hp₀,
        coordReflOne_sphereEquiv_zero hn]

/-- **North-pole alignment in `SO(4)`**: any `p ∈ S^3` maps to `orthogonalSphericalSimplex 3 0`. -/
theorem exists_specialOrthogonal_fin4_sphereEquiv_eq_zero
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧
        R.sphereEquiv 1 p = orthogonalSphericalSimplex 3 0 :=
  exists_specialOrthogonal_sphereEquiv_eq_zero (by decide) p

section Fin4NorthPole
variable {v : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
private lemma map_vertex_zero_eq_euclideanCons
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) :
    R (v 0).1 = euclideanCons 1 0 := by
  have h := congrArg Subtype.val hR0
  rwa [LinearIsometryEquiv.coe_sphereEquiv_apply, ← euclideanCons_one_zero] at h

private lemma ofLp_zero_map_vertex_succ
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) (k : Fin 3) :
    (R (v k.succ).1).ofLp 0 = Real.cos (sphericalEdgeLength v 0 k.succ) := by
  have hinner : ⟪R (v 0).1, R (v k.succ).1⟫ = (R (v k.succ).1).ofLp 0 := by
    rw [map_vertex_zero_eq_euclideanCons hR0, eq_euclideanCons_ofLp_zero_tail (R (v k.succ).1),
      inner_euclideanCons]; simp
  rw [← hinner, R.inner_map_map, ← sphericalGramMatrix_eq_inner, sphericalGramMatrix_apply]

/-- Rescaling the equatorial tail of `R (v k.succ).1` by `(sin l_{0,k+1})⁻¹` gives a unit vector. -/
theorem northPoleLinkSimplex_mem (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) (k : Fin 3) :
    (Real.sin (sphericalEdgeLength v 0 k.succ))⁻¹ •
        WithLp.toLp 2 (Fin.tail (R (v k.succ).1).ofLp) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  set y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Fin.tail (R (v k.succ).1).ofLp)
  have hsin := sin_sphericalEdgeLength_pos hv (Fin.succ_ne_zero k).symm
  have hnorm_R : ‖R (v k.succ).1‖ ^ 2 = 1 := by
    rw [R.norm_map, norm_coe_sphere_one (v k.succ), one_pow]
  rw [eq_euclideanCons_ofLp_zero_tail (R (v k.succ).1), norm_sq_euclideanCons,
    ofLp_zero_map_vertex_succ hR0 k] at hnorm_R
  have hy_sq : ‖y‖ ^ 2 = Real.sin (sphericalEdgeLength v 0 k.succ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (sphericalEdgeLength v 0 k.succ)]
  have hy_norm : ‖y‖ = Real.sin (sphericalEdgeLength v 0 k.succ) := by
    nlinarith [norm_nonneg y, hsin]
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin, hy_norm,
    inv_mul_cancel₀ hsin.ne']

/-- Equatorial `S^2` **north-pole link simplex** associated to `v` and `R` with `R v_0 = e_0`. -/
noncomputable def northPoleLinkSimplex (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) :
    Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  fun k ↦ ⟨(Real.sin (sphericalEdgeLength v 0 k.succ))⁻¹ •
      WithLp.toLp 2 (Fin.tail (R (v k.succ).1).ofLp), northPoleLinkSimplex_mem hv hR0 k⟩

theorem northPoleLinkSimplex_def (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) :
    northPoleLinkSimplex hv hR0 = fun k ↦ ⟨(Real.sin (sphericalEdgeLength v 0 k.succ))⁻¹ •
      WithLp.toLp 2 (Fin.tail (R (v k.succ).1).ofLp), northPoleLinkSimplex_mem hv hR0 k⟩ := by rfl

@[simp, grind =] theorem coe_northPoleLinkSimplex_apply (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) (k : Fin 3) :
    (northPoleLinkSimplex hv hR0 k : EuclideanSpace ℝ (Fin 3)) =
      (Real.sin (sphericalEdgeLength v 0 k.succ))⁻¹ •
        WithLp.toLp 2 (Fin.tail (R (v k.succ).1).ofLp) := by rfl

/-- Polar coordinate decomposition `R (v k.succ).1 = (cos l_{0,k+1}, sin l_{0,k+1} • u_k)`. -/
theorem map_vertex_succ_eq_euclideanCons_northPoleLinkSimplex
    (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) (k : Fin 3) :
    R (v k.succ).1 = euclideanCons (Real.cos (sphericalEdgeLength v 0 k.succ))
      (Real.sin (sphericalEdgeLength v 0 k.succ) • (northPoleLinkSimplex hv hR0 k).1) := by
  have hsin := (sin_sphericalEdgeLength_pos hv (Fin.succ_ne_zero k).symm).ne'
  rw [coe_northPoleLinkSimplex_apply, smul_inv_smul₀ hsin, ← ofLp_zero_map_vertex_succ hR0 k]
  exact eq_euclideanCons_ofLp_zero_tail (R (v k.succ).1)

/-- **Existence and uniqueness of north-pole link vertices** `northPoleLinkSimplex hv hR0`. -/
theorem existsUnique_northPole_linkVertices (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) :
    ∃! u : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ k : Fin 3, R (v k.succ).1 = euclideanCons (Real.cos (sphericalEdgeLength v 0 k.succ))
        (Real.sin (sphericalEdgeLength v 0 k.succ) • (u k).1) := by
  refine ⟨northPoleLinkSimplex hv hR0, map_vertex_succ_eq_euclideanCons_northPoleLinkSimplex hv hR0,
    fun u hu ↦ funext fun k ↦ Subtype.ext ?_⟩
  have hsin := (sin_sphericalEdgeLength_pos hv (Fin.succ_ne_zero k).symm).ne'
  have heq := (hu k).symm.trans (map_vertex_succ_eq_euclideanCons_northPoleLinkSimplex hv hR0 k)
  have hsmul : Real.sin (sphericalEdgeLength v 0 k.succ) • (u k).1 =
      Real.sin (sphericalEdgeLength v 0 k.succ) • (northPoleLinkSimplex hv hR0 k).1 := by
    ext i; simpa [euclideanCons_succ] using
      congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp i.succ) heq
  exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) hsin hsmul

/-- **North-pole vertex matrix determinant factorization** along row `0`. -/
theorem det_sphericalVertexMatrix_northPole (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) :
    (sphericalVertexMatrix (fun i ↦ R.sphereEquiv 1 (v i))).det =
      (∏ k : Fin 3, Real.sin (sphericalEdgeLength v 0 k.succ)) *
        (sphericalVertexMatrix (northPoleLinkSimplex hv hR0)).det := by
  let M := sphericalVertexMatrix (fun i ↦ R.sphereEquiv 1 (v i))
  have hM00 : M 0 0 = 1 := by
    dsimp only [M]; rw [sphericalVertexMatrix_apply, LinearIsometryEquiv.coe_sphereEquiv_apply,
      map_vertex_zero_eq_euclideanCons hR0, euclideanCons_zero]
  have hM0s (j : Fin 3) : M 0 j.succ = 0 := by
    dsimp only [M]; rw [sphericalVertexMatrix_apply, LinearIsometryEquiv.coe_sphereEquiv_apply,
      map_vertex_zero_eq_euclideanCons hR0, euclideanCons_succ]; rfl
  have hsub : M.submatrix Fin.succ Fin.succ =
      Matrix.diagonal (fun k : Fin 3 ↦ Real.sin (sphericalEdgeLength v 0 k.succ)) *
        sphericalVertexMatrix (northPoleLinkSimplex hv hR0) := by
    ext k j; dsimp only [M]
    rw [submatrix_apply, sphericalVertexMatrix_apply, LinearIsometryEquiv.coe_sphereEquiv_apply,
      map_vertex_succ_eq_euclideanCons_northPoleLinkSimplex hv hR0 k, euclideanCons_succ,
      Matrix.diagonal_mul, PiLp.smul_apply, smul_eq_mul, sphericalVertexMatrix_apply]
  change M.det = _; rw [Matrix.det_succ_row_zero M, Fin.sum_univ_succ]
  simp [hM00, hM0s, Fin.succAbove_zero, hsub, det_mul, det_diagonal]

/-- For `R ∈ SO(4)` (`det R = 1`) with `R v_0 = e_0`, `det V(v) = (∏ sin l_{0,k+1}) * det V(u)`. -/
theorem det_sphericalVertexMatrix_eq_prod_sin_mul_northPole (hv : IsNondegenerateSphericalSimplex v)
    (hR_det : LinearMap.det R.toLinearEquiv.toLinearMap = 1)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) : (sphericalVertexMatrix v).det =
      (∏ k : Fin 3, Real.sin (sphericalEdgeLength v 0 k.succ)) *
        (sphericalVertexMatrix (northPoleLinkSimplex hv hR0)).det := by
  have h := det_sphericalVertexMatrix_northPole hv hR0
  rwa [det_sphericalVertexMatrix_sphereEquiv, hR_det, mul_one] at h

/-- The equatorial `S^2` north-pole link simplex `northPoleLinkSimplex hv hR0` is nondegenerate. -/
theorem isNondegenerateSphericalSimplex_northPoleLinkSimplex
    (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) :
    IsNondegenerateSphericalSimplex (northPoleLinkSimplex hv hR0) := by
  rw [isNondegenerateSphericalSimplex_iff_det_ne_zero]; intro hzero
  have hRv := (isNondegenerateSphericalSimplex_sphereEquiv R v).mpr hv
  have hdet := det_sphericalVertexMatrix_northPole hv hR0
  rw [hzero, mul_zero] at hdet; exact hRv.det_ne_zero hdet

/-- **Face-to-edge normal reduction**: `R (sphericalFaceNormal v k.succ) = (0, a_k)` on `S^3`. -/
theorem sphericalFaceNormal_eq_euclideanCons_northPoleLinkSimplex
    (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) (k : Fin 3) :
    R (sphericalFaceNormal v k.succ) =
      euclideanCons 0 (sphericalFaceNormal (northPoleLinkSimplex hv hR0) k) := by
  let u := northPoleLinkSimplex hv hR0
  have hu := isNondegenerateSphericalSimplex_northPoleLinkSimplex hv hR0
  have hRv := (isNondegenerateSphericalSimplex_sphereEquiv R v).mpr hv
  set z : EuclideanSpace ℝ (Fin 4) := euclideanCons 0 (sphericalFaceNormal u k)
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by rw [norm_sq_euclideanCons, norm_sphericalFaceNormal hu k]; ring
    nlinarith [norm_nonneg z]
  have hz_orth : ∀ j : Fin 4, j ≠ k.succ → ⟪z, (R.sphereEquiv 1 (v j)).1⟫ = 0 := by
    intro j; refine Fin.cases ?_ ?_ j
    · intro _; rw [LinearIsometryEquiv.coe_sphereEquiv_apply, map_vertex_zero_eq_euclideanCons hR0,
        inner_euclideanCons, inner_zero_right]; ring
    · intro m hm; have hmk : m ≠ k := fun h ↦ hm (congrArg Fin.succ h)
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply,
        map_vertex_succ_eq_euclideanCons_northPoleLinkSimplex hv hR0 m, inner_euclideanCons,
        real_inner_smul_right, inner_sphericalFaceNormal_vertex_eq_zero hu hmk]; ring
  have hz_neg : ⟪z, (R.sphereEquiv 1 (v k.succ)).1⟫ < 0 := by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply,
      map_vertex_succ_eq_euclideanCons_northPoleLinkSimplex hv hR0 k, inner_euclideanCons,
      real_inner_smul_right, zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg (sin_sphericalEdgeLength_pos hv (Fin.succ_ne_zero k).symm)
      (inner_sphericalFaceNormal_vertex_neg hu k)
  rw [← sphericalFaceNormal_sphereEquiv R v k.succ]
  exact (sphericalFaceNormal_eq_of_unit_orthogonal hRv hz_norm hz_orth hz_neg).symm
end Fin4NorthPole
end NorthPoleAlignment

/-! ### 3. Intrinsic unit-tangent vertex link of a spherical tetrahedron -/
section VertexLink
variable (v : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
/-- The **initial unit tangent vector** at `v i` toward `v j` on `S^3 ⊂ ℝ^4`. -/
noncomputable def sphericalInitialTangent (i j : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  ‖(v j).1 - ⟪(v i).1, (v j).1⟫ • (v i).1‖⁻¹ • ((v j).1 - ⟪(v i).1, (v j).1⟫ • (v i).1)

theorem sphericalInitialTangent_def (i j : Fin 4) : sphericalInitialTangent v i j =
    ‖(v j).1 - ⟪(v i).1, (v j).1⟫ • (v i).1‖⁻¹ • ((v j).1 - ⟪(v i).1, (v j).1⟫ • (v i).1) := by rfl

/-- `sphericalInitialTangent v i j` lies in the tangent hyperplane `((v i).1)⊥`. -/
@[simp, grind =] theorem inner_sphericalInitialTangent_vertex_self (i j : Fin 4) :
    ⟪sphericalInitialTangent v i j, (v i).1⟫ = 0 := by
  rw [sphericalInitialTangent_def, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_coe_sphere_one (v i), one_pow, mul_one,
    real_inner_comm (v i).1 (v j).1, sub_self, mul_zero]

/-- The `3 × 3` **vertex-link cosine Gram matrix** of `v` at vertex `i` with link `(j, k, m)`. -/
noncomputable def sphericalVertexLinkGram (i j k m : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  triangleGramMatrix (sphericalAngle (v k) (v i) (v m))
    (sphericalAngle (v j) (v i) (v m)) (sphericalAngle (v j) (v i) (v k))

theorem sphericalVertexLinkGram_def (i j k m : Fin 4) :
    sphericalVertexLinkGram v i j k m = triangleGramMatrix (sphericalAngle (v k) (v i) (v m))
      (sphericalAngle (v j) (v i) (v m)) (sphericalAngle (v j) (v i) (v k)) := by rfl

@[simp, grind =] theorem sphericalVertexLinkGram_zero_zero (i j k m : Fin 4) :
    sphericalVertexLinkGram v i j k m 0 0 = 1 := by rfl

@[simp, grind =] theorem sphericalVertexLinkGram_zero_one (i j k m : Fin 4) :
    sphericalVertexLinkGram v i j k m 0 1 = Real.cos (sphericalAngle (v j) (v i) (v k)) := by rfl

@[simp, grind =] theorem sphericalVertexLinkGram_zero_two (i j k m : Fin 4) :
    sphericalVertexLinkGram v i j k m 0 2 = Real.cos (sphericalAngle (v j) (v i) (v m)) := by rfl

@[simp, grind =] theorem sphericalVertexLinkGram_one_zero (i j k m : Fin 4) :
    sphericalVertexLinkGram v i j k m 1 0 = Real.cos (sphericalAngle (v j) (v i) (v k)) := by rfl

@[simp, grind =] theorem sphericalVertexLinkGram_one_one (i j k m : Fin 4) :
    sphericalVertexLinkGram v i j k m 1 1 = 1 := by rfl

@[simp, grind =] theorem sphericalVertexLinkGram_one_two (i j k m : Fin 4) :
    sphericalVertexLinkGram v i j k m 1 2 = Real.cos (sphericalAngle (v k) (v i) (v m)) := by rfl

@[simp, grind =] theorem sphericalVertexLinkGram_two_zero (i j k m : Fin 4) :
    sphericalVertexLinkGram v i j k m 2 0 = Real.cos (sphericalAngle (v j) (v i) (v m)) := by rfl

@[simp, grind =] theorem sphericalVertexLinkGram_two_one (i j k m : Fin 4) :
    sphericalVertexLinkGram v i j k m 2 1 = Real.cos (sphericalAngle (v k) (v i) (v m)) := by rfl

@[simp, grind =] theorem sphericalVertexLinkGram_two_two (i j k m : Fin 4) :
    sphericalVertexLinkGram v i j k m 2 2 = 1 := by rfl

/-- `sphericalVertexLinkGram v i j k m` is a symmetric `3 × 3` matrix. -/
theorem isSymm_sphericalVertexLinkGram (i j k m : Fin 4) :
    (sphericalVertexLinkGram v i j k m).IsSymm := isSymm_triangleGramMatrix _ _ _

section VertexLinkImplicit
variable {v}
private lemma norm_sub_proj_eq_sin (hv : IsNondegenerateSphericalSimplex v) {i j : Fin 4}
    (hij : i ≠ j) :
    ‖(v j).1 - ⟪(v i).1, (v j).1⟫ • (v i).1‖ = Real.sin (sphericalEdgeLength v i j) := by
  have hsin := sin_sphericalEdgeLength_pos hv hij
  have hinner : ⟪(v i).1, (v j).1⟫ = Real.cos (sphericalEdgeLength v i j) := by
    rw [← sphericalGramMatrix_eq_inner, sphericalGramMatrix_apply]
  have hsq : ‖(v j).1 - ⟪(v i).1, (v j).1⟫ • (v i).1‖ ^ 2 =
      Real.sin (sphericalEdgeLength v i j) ^ 2 := by
    rw [norm_sub_sq_real, norm_coe_sphere_one (v j), norm_smul, Real.norm_eq_abs,
      norm_coe_sphere_one (v i), mul_one, sq_abs, inner_smul_right,
      real_inner_comm (v i).1 (v j).1, hinner]
    linarith [Real.sin_sq_add_cos_sq (sphericalEdgeLength v i j)]
  nlinarith [norm_nonneg ((v j).1 - ⟪(v i).1, (v j).1⟫ • (v i).1), hsin]

/-- For `i ≠ j` of a nondegenerate spherical tetrahedron, `‖sphericalInitialTangent v i j‖ = 1`. -/
theorem norm_sphericalInitialTangent (hv : IsNondegenerateSphericalSimplex v) {i j : Fin 4}
    (hij : i ≠ j) : ‖sphericalInitialTangent v i j‖ = 1 := by
  have hpos : 0 < ‖(v j).1 - ⟪(v i).1, (v j).1⟫ • (v i).1‖ := by
    rw [norm_sub_proj_eq_sin hv hij]; exact sin_sphericalEdgeLength_pos hv hij
  rw [sphericalInitialTangent_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ hpos.ne']

/-- Edge-length formula `(sin l_{ij})⁻¹ • ((v j).1 - cos l_{ij} • (v i).1)` for initial tangents. -/
theorem sphericalInitialTangent_eq_inv_sin_smul (hv : IsNondegenerateSphericalSimplex v)
    {i j : Fin 4} (hij : i ≠ j) : sphericalInitialTangent v i j =
      (Real.sin (sphericalEdgeLength v i j))⁻¹ •
        ((v j).1 - Real.cos (sphericalEdgeLength v i j) • (v i).1) := by
  rw [sphericalInitialTangent_def, norm_sub_proj_eq_sin hv hij, ← sphericalGramMatrix_eq_inner,
    sphericalGramMatrix_apply]

/-- Quotient formula for the inner product of initial unit tangents in terms of edge lengths. -/
theorem inner_sphericalInitialTangent_eq_div (hv : IsNondegenerateSphericalSimplex v)
    {i r s : Fin 4} (hr : r ≠ i) (hs : s ≠ i) :
    ⟪sphericalInitialTangent v i r, sphericalInitialTangent v i s⟫ =
      (Real.cos (sphericalEdgeLength v r s) -
          Real.cos (sphericalEdgeLength v i r) * Real.cos (sphericalEdgeLength v i s)) /
        (Real.sin (sphericalEdgeLength v i r) * Real.sin (sphericalEdgeLength v i s)) := by
  rw [sphericalInitialTangent_eq_inv_sin_smul hv hr.symm,
    sphericalInitialTangent_eq_inv_sin_smul hv hs.symm,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_coe_sphere_one (v i), one_pow]
  have hcos (a b : Fin 4) : ⟪(v a).1, (v b).1⟫ = Real.cos (sphericalEdgeLength v a b) := by
    rw [← sphericalGramMatrix_eq_inner, sphericalGramMatrix_apply]
  rw [hcos r s, real_inner_comm (v i).1 (v r).1, hcos i r, hcos i s]; ring

/-- Inner product of two initial unit tangents at `i` equals `1` on the diagonal and `cos ∠` off. -/
theorem inner_sphericalInitialTangent (hv : IsNondegenerateSphericalSimplex v) {i r s : Fin 4}
    (hr : r ≠ i) (hs : s ≠ i) : ⟪sphericalInitialTangent v i r, sphericalInitialTangent v i s⟫ =
      if r = s then 1 else Real.cos (sphericalAngle (v r) (v i) (v s)) := by
  split_ifs with hrs
  · subst hrs; rw [real_inner_self_eq_norm_sq, norm_sphericalInitialTangent hv hr.symm, one_pow]
  · rw [sphericalAngle_def, cos_angle, sphericalInitialTangent_def, sphericalInitialTangent_def,
      real_inner_smul_left, real_inner_smul_right]; ring

/-- Spherical law of cosines quotient formula for `cos (sphericalAngle (v r) (v i) (v s))`. -/
theorem cos_sphericalAngle_eq_div (hv : IsNondegenerateSphericalSimplex v) {i r s : Fin 4}
    (hr : r ≠ i) (hs : s ≠ i) (hrs : r ≠ s) : Real.cos (sphericalAngle (v r) (v i) (v s)) =
      (Real.cos (sphericalEdgeLength v r s) -
          Real.cos (sphericalEdgeLength v i r) * Real.cos (sphericalEdgeLength v i s)) /
        (Real.sin (sphericalEdgeLength v i r) * Real.sin (sphericalEdgeLength v i s)) := by
  have h := inner_sphericalInitialTangent hv hr hs; simp only [hrs, ↓reduceIte] at h
  rw [inner_sphericalInitialTangent_eq_div hv hr hs] at h; exact h.symm

/-- For pairwise distinct `(i, j, k, m)`, `sphericalVertexLinkGram v i j k m` equals the `3 × 3`
Euclidean inner-product Gram matrix of the three initial unit tangents at `v i`. -/
theorem sphericalVertexLinkGram_eq_inner (hv : IsNondegenerateSphericalSimplex v) {i j k m : Fin 4}
    (hdist : Function.Injective ![i, j, k, m]) : sphericalVertexLinkGram v i j k m =
      fun r s : Fin 3 ↦ ⟪![sphericalInitialTangent v i j, sphericalInitialTangent v i k,
          sphericalInitialTangent v i m] r,
        ![sphericalInitialTangent v i j, sphericalInitialTangent v i k,
          sphericalInitialTangent v i m] s⟫ := by
  have hji : j ≠ i := hdist.ne (by decide : (1 : Fin 4) ≠ 0)
  have hki : k ≠ i := hdist.ne (by decide : (2 : Fin 4) ≠ 0)
  have hmi : m ≠ i := hdist.ne (by decide : (3 : Fin 4) ≠ 0)
  have hjk : j ≠ k := hdist.ne (by decide : (1 : Fin 4) ≠ 2)
  have hjm : j ≠ m := hdist.ne (by decide : (1 : Fin 4) ≠ 3)
  have hkm : k ≠ m := hdist.ne (by decide : (2 : Fin 4) ≠ 3)
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [inner_sphericalInitialTangent hv, norm_sphericalInitialTangent hv hji.symm,
      norm_sphericalInitialTangent hv hki.symm, norm_sphericalInitialTangent hv hmi.symm,
      hji, hki, hmi, hjk, hjk.symm, hjm, hjm.symm, hkm, hkm.symm,
      sphericalAngle_comm (v k) (v i) (v j), sphericalAngle_comm (v m) (v i) (v j),
      sphericalAngle_comm (v m) (v i) (v k)]

/-- Under north-pole alignment, `R` maps `sphericalInitialTangent v 0 k.succ` to `(0, u_k)`. -/
theorem map_sphericalInitialTangent_eq_euclideanCons_northPoleLinkSimplex
    {R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) (k : Fin 3) :
    R (sphericalInitialTangent v 0 k.succ) =
      euclideanCons 0 (northPoleLinkSimplex hv hR0 k).1 := by
  have hsin := (sin_sphericalEdgeLength_pos hv (Fin.succ_ne_zero k).symm).ne'
  rw [sphericalInitialTangent_eq_inv_sin_smul hv (Fin.succ_ne_zero k).symm, map_smul, map_sub,
    map_smul, map_vertex_succ_eq_euclideanCons_northPoleLinkSimplex hv hR0 k,
    map_vertex_zero_eq_euclideanCons hR0]
  ext m; refine Fin.cases ?_ ?_ m <;> simp [mul_inv_cancel_left₀ hsin]

/-- The Gram matrix of `northPoleLinkSimplex hv hR0` equals `sphericalVertexLinkGram v 0 1 2 3`. -/
theorem sphericalGramMatrix_northPoleLinkSimplex
    {R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) :
    sphericalGramMatrix (northPoleLinkSimplex hv hR0) = sphericalVertexLinkGram v 0 1 2 3 := by
  rw [sphericalVertexLinkGram_eq_inner hv (by decide : Function.Injective ![(0 : Fin 4), 1, 2, 3])]
  ext r s
  have hvec (t : Fin 3) : ![sphericalInitialTangent v 0 1, sphericalInitialTangent v 0 2,
      sphericalInitialTangent v 0 3] t = sphericalInitialTangent v 0 t.succ := by
    fin_cases t <;> rfl
  rw [sphericalGramMatrix_eq_inner, hvec r, hvec s, ← R.inner_map_map,
    map_sphericalInitialTangent_eq_euclideanCons_northPoleLinkSimplex hv hR0 r,
    map_sphericalInitialTangent_eq_euclideanCons_northPoleLinkSimplex hv hR0 s,
    inner_euclideanCons, zero_mul, zero_add]

/-- Off-diagonal edge lengths of `northPoleLinkSimplex hv hR0` equal face angles at `v 0`. -/
theorem sphericalEdgeLength_northPoleLinkSimplex
    {R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) {r s : Fin 3} (hrs : r ≠ s) :
    sphericalEdgeLength (northPoleLinkSimplex hv hR0) r s =
      sphericalAngle (v r.succ) (v 0) (v s.succ) := by
  have hang : sphericalAngle (v r.succ) (v 0) (v s.succ) ∈ Icc 0 Real.pi := by
    rw [sphericalAngle_def]; exact ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  refine Real.injOn_cos ⟨sphericalEdgeLength_nonneg _ r s, sphericalEdgeLength_le_pi _ r s⟩ hang ?_
  rw [← sphericalGramMatrix_apply, sphericalGramMatrix_northPoleLinkSimplex hv hR0]
  fin_cases r <;> fin_cases s <;>
    simp_all [sphericalAngle_comm (v 2) (v 0) (v 1), sphericalAngle_comm (v 3) (v 0) (v 1),
      sphericalAngle_comm (v 3) (v 0) (v 2)]
end VertexLinkImplicit
end VertexLink

/-! ### 4. Vertex-link dihedral angle identity, Schur complement, and Freidel–Louapre formula -/
section DihedralAndFreidelLouapre
private lemma linearIndependent_cycle3_vec {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : E} (h : LinearIndependent ℝ ![a, b, c]) : LinearIndependent ℝ ![b, c, a] := by
  convert h.comp ![1, 2, 0] (by decide) using 1; ext i; fin_cases i <;> rfl

/-- **Dihedral-to-vertex-angle bridge on `S^2`**: for any nondegenerate spherical `2`-simplex `u`
on `S^2`, `sphericalDihedralAngle u 1 2` equals `sphericalAngle (u 1) (u 0) (u 2)`. -/
theorem sphericalDihedralAngle_fin3_one_two
    {u : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hu : IsNondegenerateSphericalSimplex u) :
    sphericalDihedralAngle u 1 2 = sphericalAngle (u 1) (u 0) (u 2) := by
  have hli : LinearIndependent ℝ ![(u 0).1, (u 1).1, (u 2).1] := by
    convert isNondegenerateSphericalSimplex_iff.mp hu using 1; ext i; fin_cases i <;> rfl
  have hs := IsSphericalTriangleSides.of_linearIndependent hli
  have hsb : 0 < Real.sin (angle (u 2).1 (u 0).1) := by
    rw [← sphericalEdgeLength_def]; exact sin_sphericalEdgeLength_pos hu (by decide)
  have hsc : 0 < Real.sin (angle (u 0).1 (u 1).1) := by
    rw [← sphericalEdgeLength_def]; exact sin_sphericalEdgeLength_pos hu (by decide)
  have hs10 : (1 : Fin 3).succAbove 0 = 0 := rfl; have hs11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have hs20 : (2 : Fin 3).succAbove 0 = 0 := rfl; have hs21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  have hc11 : (sphericalGramMatrix u).cofactor 1 1 = Real.sin (angle (u 2).1 (u 0).1) ^ 2 := by
    rw [Matrix.cofactor_eq_sign_mul_minor_det, Matrix.det_fin_two]
    simp only [Fin.val_one, submatrix_apply, hs10, hs11, sphericalGramMatrix_diag,
      sphericalGramMatrix_apply, sphericalEdgeLength_def, angle_comm (u 0).1 (u 2).1]
    linear_combination -Real.sin_sq_add_cos_sq (angle (u 2).1 (u 0).1)
  have hc22 : (sphericalGramMatrix u).cofactor 2 2 = Real.sin (angle (u 0).1 (u 1).1) ^ 2 := by
    rw [Matrix.cofactor_eq_sign_mul_minor_det, Matrix.det_fin_two]
    simp only [Fin.val_two, submatrix_apply, hs20, hs21, sphericalGramMatrix_diag,
      sphericalGramMatrix_apply, sphericalEdgeLength_def, angle_comm (u 1).1 (u 0).1]
    linear_combination -Real.sin_sq_add_cos_sq (angle (u 0).1 (u 1).1)
  have hc12 : (sphericalGramMatrix u).cofactor 1 2 = -(Real.cos (angle (u 1).1 (u 2).1) -
      Real.cos (angle (u 2).1 (u 0).1) * Real.cos (angle (u 0).1 (u 1).1)) := by
    rw [Matrix.cofactor_eq_sign_mul_minor_det, Matrix.det_fin_two]
    simp only [Fin.val_one, Fin.val_two, submatrix_apply, hs10, hs11, hs20, hs21,
      sphericalGramMatrix_diag, sphericalGramMatrix_apply, sphericalEdgeLength_def,
      angle_comm (u 2).1 (u 1).1]; ring
  have hdihed := sphericalDihedralAngle_mem_Ioo hu (by decide : (1 : Fin 3) ≠ 2)
  have hang : sphericalAngle (u 1) (u 0) (u 2) ∈ Icc 0 Real.pi := by
    rw [sphericalAngle_def]; exact ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  refine Real.injOn_cos ⟨hdihed.1.le, hdihed.2.le⟩ hang ?_
  rw [cos_sphericalDihedralAngle_eq_neg_cofactor_div hu 1 2, hc11, hc22, hc12, neg_neg,
    show Real.sin (angle (u 2).1 (u 0).1) ^ 2 * Real.sin (angle (u 0).1 (u 1).1) ^ 2 =
      (Real.sin (angle (u 2).1 (u 0).1) * Real.sin (angle (u 0).1 (u 1).1)) ^ 2 by ring,
    Real.sqrt_sq (mul_pos hsb hsc).le,
    sphericalAngle_eq_sphericalTriangleAngle (linearIndependent_cycle3_vec hli),
    cos_sphericalTriangleAngle hs.cycle]

private noncomputable def permOfInjective4 {i j k m : Fin 4}
    (hdist : Function.Injective ![i, j, k, m]) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![i, j, k, m] (Finite.injective_iff_bijective.mp hdist)

private lemma det_sphericalGramMatrix_comp_perm {n : ℕ}
    (w : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (sphericalGramMatrix (w ∘ σ)).det = (sphericalGramMatrix w).det := by
  rw [det_sphericalGramMatrix, det_sphericalVertexMatrix_comp_perm, mul_pow,
    ← det_sphericalGramMatrix]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma injective_perm_link_ikmj {i j k m : Fin 4}
    (hdist : Function.Injective ![i, j, k, m]) : Function.Injective ![i, k, m, j] := by
  have h : ![i, k, m, j] = ![i, j, k, m] ∘ ![(0 : Fin 4), 2, 3, 1] := by ext r; fin_cases r <;> rfl
  rw [h]; exact hdist.comp (by decide)

private lemma injective_perm_link_imjk {i j k m : Fin 4}
    (hdist : Function.Injective ![i, j, k, m]) : Function.Injective ![i, m, j, k] := by
  have h : ![i, m, j, k] = ![i, j, k, m] ∘ ![(0 : Fin 4), 3, 1, 2] := by ext r; fin_cases r <;> rfl
  rw [h]; exact hdist.comp (by decide)

section TetrahedralLink
variable {v : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
/-- Any three pairwise distinct vertices of nondegenerate `v` are `ℝ`-linearly independent. -/
theorem linearIndependent_three_of_isNondegenerateSphericalSimplex
    (hv : IsNondegenerateSphericalSimplex v) {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : LinearIndependent ℝ ![(v i).1, (v j).1, (v k).1] := by
  have hinj : Function.Injective ![i, j, k] := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [hij.symm, hik.symm, hjk.symm]
  convert (isNondegenerateSphericalSimplex_iff.mp hv).comp ![i, j, k] hinj using 1
  ext r; fin_cases r <;> rfl

/-- Any three pairwise distinct vertices of nondegenerate `v` have admissible face side lengths. -/
theorem isSphericalTriangleSides_face (hv : IsNondegenerateSphericalSimplex v) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : IsSphericalTriangleSides
      (sphericalEdgeLength v j k) (sphericalEdgeLength v k i) (sphericalEdgeLength v i j) := by
  rw [sphericalEdgeLength_def, sphericalEdgeLength_def, sphericalEdgeLength_def]
  exact IsSphericalTriangleSides.of_linearIndependent
    (linearIndependent_three_of_isNondegenerateSphericalSimplex hv hij hik hjk)

/-- Any three pairwise distinct vertices of nondegenerate `v` have admissible face angles. -/
theorem isSphericalTriangleAngles_face (hv : IsNondegenerateSphericalSimplex v) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : IsSphericalTriangleAngles
      (sphericalAngle (v j) (v i) (v k)) (sphericalAngle (v k) (v j) (v i))
      (sphericalAngle (v i) (v k) (v j)) := by
  have hli := linearIndependent_three_of_isNondegenerateSphericalSimplex hv hij hik hjk
  rw [sphericalAngle_eq_sphericalTriangleAngle (linearIndependent_cycle3_vec hli),
    sphericalAngle_eq_sphericalTriangleAngle
      (linearIndependent_cycle3_vec (linearIndependent_cycle3_vec hli)),
    sphericalAngle_eq_sphericalTriangleAngle hli]
  exact (IsSphericalTriangleSides.of_linearIndependent hli).angles

/-- Under north-pole alignment, the link angle at `u 0` equals `sphericalEdgeDihedralAngle`. -/
theorem sphericalAngle_northPoleLinkSimplex_eq_edgeDihedralAngle
    {R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hv : IsNondegenerateSphericalSimplex v)
    (hR0 : R.sphereEquiv 1 (v 0) = orthogonalSphericalSimplex 3 0) :
    sphericalAngle (northPoleLinkSimplex hv hR0 1) (northPoleLinkSimplex hv hR0 0)
        (northPoleLinkSimplex hv hR0 2) = sphericalEdgeDihedralAngle v 0 1 := by
  let u := northPoleLinkSimplex hv hR0
  have hu := isNondegenerateSphericalSimplex_northPoleLinkSimplex hv hR0
  rw [← sphericalDihedralAngle_fin3_one_two hu]
  have h1 := sphericalDihedralAngle_mem_Ioo hu (by decide : (1 : Fin 3) ≠ 2)
  have h2 := sphericalEdgeDihedralAngle_mem_Ioo hv (by decide : (0 : Fin 4) ≠ 1)
  refine Real.injOn_cos ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ ?_
  rw [cos_sphericalDihedralAngle, cos_sphericalEdgeDihedralAngle, sphericalFourCompl_zero_one]
  have hw2 : R (sphericalFaceNormal v 2) = euclideanCons 0 (sphericalFaceNormal u 1) :=
    sphericalFaceNormal_eq_euclideanCons_northPoleLinkSimplex hv hR0 1
  have hw3 : R (sphericalFaceNormal v 3) = euclideanCons 0 (sphericalFaceNormal u 2) :=
    sphericalFaceNormal_eq_euclideanCons_northPoleLinkSimplex hv hR0 2
  rw [← R.inner_map_map, hw2, hw3, inner_euclideanCons, zero_mul, zero_add]

/-- **Schur-complement Gram determinant factorization at vertex `0`** (`(0, 1, 2, 3)`). -/
theorem det_sphericalGramMatrix_eq_sin_sq_mul_vertexLinkGram_zero
    (hv : IsNondegenerateSphericalSimplex v) : (sphericalGramMatrix v).det =
      Real.sin (sphericalEdgeLength v 0 1) ^ 2 * Real.sin (sphericalEdgeLength v 0 2) ^ 2 *
        Real.sin (sphericalEdgeLength v 0 3) ^ 2 * (sphericalVertexLinkGram v 0 1 2 3).det := by
  obtain ⟨R, _, hR0⟩ := exists_specialOrthogonal_fin4_sphereEquiv_eq_zero (v 0)
  have hprod : ∏ k : Fin 3, Real.sin (sphericalEdgeLength v 0 k.succ) =
      Real.sin (sphericalEdgeLength v 0 1) * Real.sin (sphericalEdgeLength v 0 2) *
        Real.sin (sphericalEdgeLength v 0 3) := by rw [Fin.prod_univ_three]; rfl
  rw [← sphericalGramMatrix_sphereEquiv R v, det_sphericalGramMatrix,
    det_sphericalVertexMatrix_northPole hv hR0, mul_pow, ← det_sphericalGramMatrix,
    sphericalGramMatrix_northPoleLinkSimplex hv hR0, hprod]; ring

/-- **Schur-complement Gram determinant factorization** for any permutation `(i, j, k, m)`. -/
theorem det_sphericalGramMatrix_eq_sin_sq_mul_vertexLinkGram
    (hv : IsNondegenerateSphericalSimplex v) {i j k m : Fin 4}
    (hdist : Function.Injective ![i, j, k, m]) : (sphericalGramMatrix v).det =
      Real.sin (sphericalEdgeLength v i j) ^ 2 * Real.sin (sphericalEdgeLength v i k) ^ 2 *
        Real.sin (sphericalEdgeLength v i m) ^ 2 * (sphericalVertexLinkGram v i j k m).det := by
  set σ := permOfInjective4 hdist
  have hzero := det_sphericalGramMatrix_eq_sin_sq_mul_vertexLinkGram_zero
    ((isNondegenerateSphericalSimplex_comp_perm σ).mpr hv)
  rw [det_sphericalGramMatrix_comp_perm v σ, sphericalEdgeLength_comp_perm,
    sphericalEdgeLength_comp_perm, sphericalEdgeLength_comp_perm] at hzero
  exact hzero

private lemma sin_edgeLengths_incident_pos (hv : IsNondegenerateSphericalSimplex v)
    {i j k m : Fin 4} (hdist : Function.Injective ![i, j, k, m]) :
    0 < Real.sin (sphericalEdgeLength v i j) ∧ 0 < Real.sin (sphericalEdgeLength v i k) ∧
      0 < Real.sin (sphericalEdgeLength v i m) :=
  ⟨sin_sphericalEdgeLength_pos hv (hdist.ne (by decide : (0 : Fin 4) ≠ 1)),
    sin_sphericalEdgeLength_pos hv (hdist.ne (by decide : (0 : Fin 4) ≠ 2)),
    sin_sphericalEdgeLength_pos hv (hdist.ne (by decide : (0 : Fin 4) ≠ 3))⟩

/-- For pairwise distinct `(i, j, k, m)` of nondegenerate `v`, `0 < det (G(Lk(v_i)))`. -/
theorem det_sphericalVertexLinkGram_pos (hv : IsNondegenerateSphericalSimplex v) {i j k m : Fin 4}
    (hdist : Function.Injective ![i, j, k, m]) : 0 < (sphericalVertexLinkGram v i j k m).det := by
  obtain ⟨hs1, hs2, hs3⟩ := sin_edgeLengths_incident_pos hv hdist
  have hdet := isNondegenerateSphericalSimplex_iff_det_pos.mp hv
  rw [det_sphericalGramMatrix_eq_sin_sq_mul_vertexLinkGram hv hdist] at hdet
  exact pos_of_mul_pos_right hdet (by positivity)

private lemma northPole_link_sides_and_angle_zero (hv : IsNondegenerateSphericalSimplex v) :
    IsSphericalTriangleSides (sphericalAngle (v 2) (v 0) (v 3))
      (sphericalAngle (v 1) (v 0) (v 3)) (sphericalAngle (v 1) (v 0) (v 2)) ∧
    sphericalTriangleAngle (sphericalAngle (v 1) (v 0) (v 3))
        (sphericalAngle (v 1) (v 0) (v 2)) (sphericalAngle (v 2) (v 0) (v 3)) =
      sphericalEdgeDihedralAngle v 0 1 := by
  obtain ⟨R, _, hR0⟩ := exists_specialOrthogonal_fin4_sphereEquiv_eq_zero (v 0)
  let u := northPoleLinkSimplex hv hR0
  have hli : LinearIndependent ℝ ![(u 0).1, (u 1).1, (u 2).1] := by
    convert isNondegenerateSphericalSimplex_iff.mp
      (isNondegenerateSphericalSimplex_northPoleLinkSimplex hv hR0) using 1
    ext r; fin_cases r <;> rfl
  have hs := IsSphericalTriangleSides.of_linearIndependent hli
  have hang := sphericalAngle_eq_sphericalTriangleAngle (linearIndependent_cycle3_vec hli)
  have he12 := sphericalEdgeLength_northPoleLinkSimplex hv hR0 (by decide : (1 : Fin 3) ≠ 2)
  have he02 := sphericalEdgeLength_northPoleLinkSimplex hv hR0 (by decide : (0 : Fin 3) ≠ 2)
  have he01 := sphericalEdgeLength_northPoleLinkSimplex hv hR0 (by decide : (0 : Fin 3) ≠ 1)
  rw [sphericalEdgeLength_def, angle_comm (u 0).1 (u 2).1] at he02
  rw [sphericalEdgeLength_def] at he12 he01; rw [he12, he02, he01] at hs
  rw [he02, he01, he12, sphericalAngle_northPoleLinkSimplex_eq_edgeDihedralAngle hv hR0] at hang
  exact ⟨hs, hang.symm⟩

/-- **Admissibility of vertex-link side lengths** for pairwise distinct `(i, j, k, m)`. -/
theorem isSphericalTriangleSides_vertexLink (hv : IsNondegenerateSphericalSimplex v)
    {i j k m : Fin 4} (hdist : Function.Injective ![i, j, k, m]) :
    IsSphericalTriangleSides (sphericalAngle (v k) (v i) (v m))
      (sphericalAngle (v j) (v i) (v m)) (sphericalAngle (v j) (v i) (v k)) :=
  (northPole_link_sides_and_angle_zero
    ((isNondegenerateSphericalSimplex_comp_perm (permOfInjective4 hdist)).mpr hv)).1

/-- **Vertex-link dihedral angle identity at vertex `0`** (`(0, 1, 2, 3)`). -/
theorem sphericalTriangleAngle_vertexLink_eq_edgeDihedralAngle_zero
    (hv : IsNondegenerateSphericalSimplex v) :
    sphericalTriangleAngle (sphericalAngle (v 1) (v 0) (v 3))
        (sphericalAngle (v 1) (v 0) (v 2)) (sphericalAngle (v 2) (v 0) (v 3)) =
      sphericalEdgeDihedralAngle v 0 1 := (northPole_link_sides_and_angle_zero hv).2

/-- **Vertex-link dihedral angle identity (`Γ = E`)** for any pairwise distinct `(i, j, k, m)`. -/
theorem sphericalTriangleAngle_vertexLink_eq_edgeDihedralAngle
    (hv : IsNondegenerateSphericalSimplex v) {i j k m : Fin 4}
    (hdist : Function.Injective ![i, j, k, m]) :
    sphericalTriangleAngle (sphericalAngle (v j) (v i) (v m))
        (sphericalAngle (v j) (v i) (v k)) (sphericalAngle (v k) (v i) (v m)) =
      sphericalEdgeDihedralAngle v i j := by
  set σ := permOfInjective4 hdist
  have hzero := sphericalTriangleAngle_vertexLink_eq_edgeDihedralAngle_zero
    ((isNondegenerateSphericalSimplex_comp_perm σ).mpr hv)
  rw [sphericalEdgeDihedralAngle_comp_perm] at hzero; exact hzero

private lemma edgeDihedralAngles_eq_vertexLinkAngles (hv : IsNondegenerateSphericalSimplex v)
    {i j k m : Fin 4} (hdist : Function.Injective ![i, j, k, m]) :
    sphericalTriangleAngle (sphericalAngle (v j) (v i) (v m))
        (sphericalAngle (v j) (v i) (v k)) (sphericalAngle (v k) (v i) (v m)) =
      sphericalEdgeDihedralAngle v i j ∧
    sphericalTriangleAngle (sphericalAngle (v j) (v i) (v k))
        (sphericalAngle (v k) (v i) (v m)) (sphericalAngle (v j) (v i) (v m)) =
      sphericalEdgeDihedralAngle v i k ∧
    sphericalTriangleAngle (sphericalAngle (v k) (v i) (v m))
        (sphericalAngle (v j) (v i) (v m)) (sphericalAngle (v j) (v i) (v k)) =
      sphericalEdgeDihedralAngle v i m := by
  have hij := sphericalTriangleAngle_vertexLink_eq_edgeDihedralAngle hv hdist
  have hik := sphericalTriangleAngle_vertexLink_eq_edgeDihedralAngle hv
    (injective_perm_link_ikmj hdist)
  have him := sphericalTriangleAngle_vertexLink_eq_edgeDihedralAngle hv
    (injective_perm_link_imjk hdist)
  rw [sphericalAngle_comm (v k) (v i) (v j), sphericalAngle_comm (v m) (v i) (v j)] at hik
  rw [sphericalAngle_comm (v m) (v i) (v k), sphericalAngle_comm (v m) (v i) (v j)] at him
  exact ⟨hij, hik, him⟩

/-- **Admissibility of incident tetrahedral edge dihedral angles** at vertex `i`. -/
theorem isSphericalTriangleAngles_edgeDihedralAngles (hv : IsNondegenerateSphericalSimplex v)
    {i j k m : Fin 4} (hdist : Function.Injective ![i, j, k, m]) :
    IsSphericalTriangleAngles (sphericalEdgeDihedralAngle v i j)
      (sphericalEdgeDihedralAngle v i k) (sphericalEdgeDihedralAngle v i m) := by
  obtain ⟨hij, hik, him⟩ := edgeDihedralAngles_eq_vertexLinkAngles hv hdist
  rw [← hij, ← hik, ← him]; exact (isSphericalTriangleSides_vertexLink hv hdist).angles

/-- **Dual cosine-law recovery of face angles from incident edge dihedral angles** at vertex `i`. -/
theorem sphericalAngle_eq_sphericalTriangleSide_edgeDihedralAngles
    (hv : IsNondegenerateSphericalSimplex v) {i j k m : Fin 4}
    (hdist : Function.Injective ![i, j, k, m]) : sphericalAngle (v k) (v i) (v m) =
      sphericalTriangleSide (sphericalEdgeDihedralAngle v i j)
        (sphericalEdgeDihedralAngle v i k) (sphericalEdgeDihedralAngle v i m) := by
  obtain ⟨hij, hik, him⟩ := edgeDihedralAngles_eq_vertexLinkAngles hv hdist
  rw [← hij, ← hik, ← him]
  exact (sphericalTriangleSide_of_isSphericalTriangleSides
    (isSphericalTriangleSides_vertexLink hv hdist)).1.symm

/-- **Freidel–Louapre Gram determinant square-root formula** for any permutation `(i, j, k, m)`. -/
theorem sqrt_det_sphericalGramMatrix_eq_freidel_louapre (hv : IsNondegenerateSphericalSimplex v)
    {i j k m : Fin 4} (hdist : Function.Injective ![i, j, k, m]) :
    Real.sqrt (sphericalGramMatrix v).det =
      Real.sin (sphericalEdgeLength v i j) * Real.sin (sphericalEdgeLength v i k) *
        Real.sin (sphericalEdgeLength v i m) * Real.sin (sphericalAngle (v j) (v i) (v k)) *
        Real.sin (sphericalAngle (v j) (v i) (v m)) *
        Real.sin (sphericalEdgeDihedralAngle v i j) := by
  obtain ⟨hs1, hs2, hs3⟩ := sin_edgeLengths_incident_pos hv hdist
  have hs_link := isSphericalTriangleSides_vertexLink hv hdist
  have hprod_nonneg : 0 ≤ Real.sin (sphericalEdgeLength v i j) *
      Real.sin (sphericalEdgeLength v i k) * Real.sin (sphericalEdgeLength v i m) := by positivity
  rw [det_sphericalGramMatrix_eq_sin_sq_mul_vertexLinkGram hv hdist,
    show Real.sin (sphericalEdgeLength v i j) ^ 2 * Real.sin (sphericalEdgeLength v i k) ^ 2 *
        Real.sin (sphericalEdgeLength v i m) ^ 2 =
      (Real.sin (sphericalEdgeLength v i j) * Real.sin (sphericalEdgeLength v i k) *
        Real.sin (sphericalEdgeLength v i m)) ^ 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hprod_nonneg, sphericalVertexLinkGram_def,
    sqrt_det_triangleGramMatrix_eq hs_link,
    sphericalTriangleAngle_vertexLink_eq_edgeDihedralAngle hv hdist]
  ring

/-- **Freidel–Louapre Gram determinant square-root formula at vertex `0`** (`(0, 1, 2, 3)`). -/
theorem sqrt_det_sphericalGramMatrix_eq_freidel_louapre_zero
    (hv : IsNondegenerateSphericalSimplex v) : Real.sqrt (sphericalGramMatrix v).det =
      Real.sin (sphericalEdgeLength v 0 1) * Real.sin (sphericalEdgeLength v 0 2) *
        Real.sin (sphericalEdgeLength v 0 3) * Real.sin (sphericalAngle (v 1) (v 0) (v 2)) *
        Real.sin (sphericalAngle (v 1) (v 0) (v 3)) *
        Real.sin (sphericalEdgeDihedralAngle v 0 1) :=
  sqrt_det_sphericalGramMatrix_eq_freidel_louapre hv (by decide)
end TetrahedralLink
end DihedralAndFreidelLouapre

/-! ### 5. Concrete benchmarks on `orthogonalSphericalSimplex` and `acuteRationalTetrahedron` -/
section Benchmarks
/-- The cone hull of `orthogonalSphericalSimplex n` is the closed nonnegative orthant of `S^n`. -/
theorem mem_closedSphericalSimplexHull_orthogonalSphericalSimplex_iff {n : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    x ∈ closedSphericalSimplexHull (orthogonalSphericalSimplex n) ↔
      ∀ i : Fin (n + 1), 0 ≤ x.1.ofLp i := by
  have hv := isNondegenerateSphericalSimplex_orthogonalSphericalSimplex n
  have hw (i : Fin (n + 1)) :
      sphericalFaceNormal (orthogonalSphericalSimplex n) i = -EuclideanSpace.single i (1 : ℝ) := by
    refine (sphericalFaceNormal_eq_of_unit_orthogonal hv ?_ (fun j hji ↦ ?_) ?_).symm
    · rw [norm_neg, EuclideanSpace.single, PiLp.norm_single, norm_one]
    · rw [inner_neg_left, PiLp.inner_apply]; simp [EuclideanSpace.single, hji.symm]
    · rw [inner_neg_left, PiLp.inner_apply]; simp [EuclideanSpace.single]
  rw [mem_closedSphericalSimplexHull_iff_inner_sphericalFaceNormal_nonpos hv]
  refine forall_congr' fun i ↦ ?_
  rw [hw i, inner_neg_right, PiLp.inner_apply]; simp [EuclideanSpace.single]

/-- North-pole vertex link of `orthogonalSphericalSimplex 3` is `orthogonalSphericalSimplex 2`. -/
theorem northPoleLinkSimplex_orthogonalSphericalSimplex :
    northPoleLinkSimplex (R := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)))
      (isNondegenerateSphericalSimplex_orthogonalSphericalSimplex 3) (by simp) =
      orthogonalSphericalSimplex 2 := by
  have hcos (k : Fin 3) :
      Real.cos (sphericalEdgeLength (orthogonalSphericalSimplex 3) 0 k.succ) = 0 := by
    rw [← sphericalGramMatrix_apply, sphericalGramMatrix_orthogonalSphericalSimplex,
      Matrix.one_apply_ne (Fin.succ_ne_zero k).symm]
  have hsin (k : Fin 3) :
      Real.sin (sphericalEdgeLength (orthogonalSphericalSimplex 3) 0 k.succ) = 1 := by
    have hpos := sin_sphericalEdgeLength_pos
      (isNondegenerateSphericalSimplex_orthogonalSphericalSimplex 3) (Fin.succ_ne_zero k).symm
    have hsq := Real.sin_sq_add_cos_sq (sphericalEdgeLength (orthogonalSphericalSimplex 3) 0 k.succ)
    rw [hcos k] at hsq; nlinarith
  funext k; apply Subtype.ext; ext i
  rw [coe_northPoleLinkSimplex_apply, coe_orthogonalSphericalSimplex_apply, hsin k, inv_one,
    one_smul]
  fin_cases k <;> fin_cases i <;> simp [EuclideanSpace.single, Fin.tail]

private lemma sin_edgeLength_acuteRational_zero :
    Real.sin (sphericalEdgeLength acuteRationalTetrahedron 0 1) = 4 / 5 ∧
    Real.sin (sphericalEdgeLength acuteRationalTetrahedron 0 2) = 4 / 5 ∧
    Real.sin (sphericalEdgeLength acuteRationalTetrahedron 0 3) = 4 / 5 := by
  obtain ⟨hc0, hc1, hc2, hc3⟩ := coe_acuteRationalTetrahedron
  have hv := isNondegenerateSphericalSimplex_acuteRationalTetrahedron
  have haux {j : Fin 4} (hne : (0 : Fin 4) ≠ j)
      (hc : ⟪(acuteRationalTetrahedron 0).1, (acuteRationalTetrahedron j).1⟫ = 3 / 5) :
      Real.sin (sphericalEdgeLength acuteRationalTetrahedron 0 j) = 4 / 5 := by
    have hpos := sin_sphericalEdgeLength_pos hv hne
    have hsq := Real.sin_sq_add_cos_sq (sphericalEdgeLength acuteRationalTetrahedron 0 j)
    rw [← sphericalGramMatrix_apply, sphericalGramMatrix_eq_inner, hc] at hsq; nlinarith
  refine ⟨haux (by decide) ?_, haux (by decide) ?_, haux (by decide) ?_⟩ <;>
    simp [hc0, hc1, hc2, hc3, PiLp.inner_apply, Fin.sum_univ_four]

/-- Exact Gram determinant `(36 / 125) ^ 2` of the vertex link of `acuteRationalTetrahedron`. -/
theorem det_sphericalVertexLinkGram_acuteRationalTetrahedron :
    (sphericalVertexLinkGram acuteRationalTetrahedron 0 1 2 3).det = (36 / 125 : ℝ) ^ 2 := by
  obtain ⟨hs1, hs2, hs3⟩ := sin_edgeLength_acuteRational_zero
  have hschur := det_sphericalGramMatrix_eq_sin_sq_mul_vertexLinkGram_zero
    isNondegenerateSphericalSimplex_acuteRationalTetrahedron
  rw [det_sphericalGramMatrix_acuteRationalTetrahedron, hs1, hs2, hs3] at hschur; linarith

/-- Exact rational dihedral cosine `3 / 5` along edge `{0, 1}` of `acuteRationalTetrahedron`. -/
theorem cos_sphericalEdgeDihedralAngle_acuteRationalTetrahedron_zero_one :
    Real.cos (sphericalEdgeDihedralAngle acuteRationalTetrahedron 0 1) = 3 / 5 := by
  obtain ⟨hc0, hc1, hc2, hc3⟩ := coe_acuteRationalTetrahedron
  obtain ⟨hs1, hs2, hs3⟩ := sin_edgeLength_acuteRational_zero
  have hv := isNondegenerateSphericalSimplex_acuteRationalTetrahedron
  have hs := isSphericalTriangleSides_vertexLink hv
    (by decide : Function.Injective ![(0 : Fin 4), 1, 2, 3])
  have hce (i j : Fin 4) : Real.cos (sphericalEdgeLength acuteRationalTetrahedron i j) =
      ⟪(acuteRationalTetrahedron i).1, (acuteRationalTetrahedron j).1⟫ := by
    rw [← sphericalGramMatrix_apply, sphericalGramMatrix_eq_inner]
  have hα : Real.cos (sphericalAngle (acuteRationalTetrahedron 1)
      (acuteRationalTetrahedron 0) (acuteRationalTetrahedron 2)) = 4 / 5 := by
    rw [cos_sphericalAngle_eq_div hv (by decide) (by decide) (by decide), hs1, hs2,
      hce, hce, hce, hc0, hc1, hc2]; simp [PiLp.inner_apply, Fin.sum_univ_four]; norm_num
  have hβ : Real.cos (sphericalAngle (acuteRationalTetrahedron 1)
      (acuteRationalTetrahedron 0) (acuteRationalTetrahedron 3)) = 4 / 5 := by
    rw [cos_sphericalAngle_eq_div hv (by decide) (by decide) (by decide), hs1, hs3,
      hce, hce, hce, hc0, hc1, hc3]; simp [PiLp.inner_apply, Fin.sum_univ_four]; norm_num
  have hγ : Real.cos (sphericalAngle (acuteRationalTetrahedron 2)
      (acuteRationalTetrahedron 0) (acuteRationalTetrahedron 3)) = 107 / 125 := by
    rw [cos_sphericalAngle_eq_div hv (by decide) (by decide) (by decide), hs2, hs3,
      hce, hce, hce, hc0, hc2, hc3]; simp [PiLp.inner_apply, Fin.sum_univ_four]; norm_num
  have hsin_face {j : Fin 4} (h0j : (0 : Fin 4) ≠ j) (h1j : (1 : Fin 4) ≠ j)
      (hc : Real.cos (sphericalAngle (acuteRationalTetrahedron 1)
        (acuteRationalTetrahedron 0) (acuteRationalTetrahedron j)) = 4 / 5) :
      Real.sin (sphericalAngle (acuteRationalTetrahedron 1)
        (acuteRationalTetrahedron 0) (acuteRationalTetrahedron j)) = 3 / 5 := by
    have hpos := sin_sphericalAngle_pos_of_linearIndependent
      (linearIndependent_three_of_isNondegenerateSphericalSimplex hv (by decide) h0j h1j)
    have hsq := Real.sin_sq_add_cos_sq (sphericalAngle (acuteRationalTetrahedron 1)
      (acuteRationalTetrahedron 0) (acuteRationalTetrahedron j))
    rw [hc] at hsq; nlinarith
  rw [← sphericalTriangleAngle_vertexLink_eq_edgeDihedralAngle_zero hv,
    cos_sphericalTriangleAngle hs.cycle, hα, hβ, hγ,
    hsin_face (by decide) (by decide) hα, hsin_face (by decide) (by decide) hβ]; norm_num
end Benchmarks
end InnerProductGeometry
