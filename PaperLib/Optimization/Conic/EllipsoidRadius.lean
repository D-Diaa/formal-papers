/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Conic.SProcedure

/-!
# Euclidean Radius and Metric Ball Inclusions for Quadratic Ellipsoids

For a nonempty finite index type `n` and a positive-definite shape matrix `Q : Matrix n n ℝ`, this
module establishes the exact Euclidean radius (maximal distance from the center `c`) and sharp
inscribed/circumscribed metric-ball inclusions for the quadratic ellipsoid
`Matrix.quadraticEllipsoid c Q = {y | ⟪y - c, Q⁻¹.toEuclideanLin (y - c)⟫_ℝ ≤ 1}`, all proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Pointwise radial upper bound and attainment**: every `y ∈ Matrix.quadraticEllipsoid c Q`
   satisfies `dist c y ≤ √(hQ.isHermitian.maxEigenvalue)` (equivalently
   `‖y - c‖ ≤ √(hQ.isHermitian.maxEigenvalue)`), and this bound is attained on the boundary of
   `Matrix.quadraticEllipsoid c Q` along a unit dominant eigenvector of `Q`.
2. **Supremal Euclidean radius and strict square-root separation**: the set of distances
   `(dist c ·) '' Matrix.quadraticEllipsoid c Q` is nonempty and bounded above with exact supremum
   `sSup ((dist c ·) '' Matrix.quadraticEllipsoid c Q) = √(hQ.isHermitian.maxEigenvalue) > 0`;
   moreover, whenever `1 < hQ.isHermitian.maxEigenvalue`, this radius is strictly smaller than
   `hQ.isHermitian.maxEigenvalue` (`√λ_max(Q) < λ_max(Q)`), whereas for `0 < λ_max(Q) < 1` one has
   `λ_max(Q) < √λ_max(Q)`.
3. **Inscribed and circumscribed closed Euclidean balls**:
   `Metric.closedBall c √(hQ.isHermitian.minEigenvalue) ⊆ Matrix.quadraticEllipsoid c Q` and
   `Matrix.quadraticEllipsoid c Q ⊆ Metric.closedBall c √(hQ.isHermitian.maxEigenvalue)`, both
   inclusions being sharp at unit eigenvectors of `λ_min(Q)` and `λ_max(Q)`.
4. **Concrete `Fin 2` non-vacuity and strict separation witnesses**: an off-origin axis-aligned
   ellipsoid `Q = Matrix.diagonal ![4, 9]` centered at `(1, 2)` with `λ_min(Q) = 4`, `λ_max(Q) = 9`,
   and radius `3 < 9`, together with a coupled off-diagonal ellipsoid
   `Q = Matrix.of ![![5, 2], ![2, 5]]` with `λ_min(Q) = 3`, `λ_max(Q) = 7`, and radius `√7 < 7`.

## Main results

- `Matrix.PosDef.maxEigenvalue_pos_of_isHermitian`, `Matrix.PosDef.sqrt_maxEigenvalue_pos`,
  `Matrix.PosDef.sqrt_minEigenvalue_pos`: strict positivity of `λ_max(Q)`, `√λ_max(Q)`, and
  `√λ_min(Q)` for positive-definite Hermitian matrices on a nonempty finite index type.
- `Matrix.quadraticEllipsoid_nonempty`: `(Matrix.quadraticEllipsoid c Q).Nonempty`.
- `Matrix.norm_sub_le_sqrt_maxEigenvalue_of_mem_quadraticEllipsoid`,
  `Matrix.mem_quadraticEllipsoid_dist_le_sqrt_maxEigenvalue`,
  `Matrix.mem_quadraticEllipsoid_dist_symm_le_sqrt_maxEigenvalue`: radial upper bounds
  `‖y - c‖ ≤ √(hQ.isHermitian.maxEigenvalue)`, `dist c y ≤ √(hQ.isHermitian.maxEigenvalue)`, and
  `dist y c ≤ √(hQ.isHermitian.maxEigenvalue)`.
- `Matrix.bddAbove_dist_image_quadraticEllipsoid`: boundedness above of
  `(dist c ·) '' Matrix.quadraticEllipsoid c Q`.
- `Matrix.exists_mem_quadraticEllipsoid_boundary_dist_eq_sqrt_maxEigenvalue`,
  `Matrix.exists_mem_quadraticEllipsoid_dist_eq_sqrt_maxEigenvalue`,
  `Matrix.isGreatest_dist_image_quadraticEllipsoid`: boundary attainment of the maximal Euclidean
  distance `√(hQ.isHermitian.maxEigenvalue)` and `IsGreatest` characterization of the distance
  image.
- `Matrix.sSup_dist_quadraticEllipsoid_eq_sqrt_maxEigenvalue`,
  `Matrix.sSup_dist_quadraticEllipsoid_pos`: exact supremum formula
  `sSup ((dist c ·) '' Matrix.quadraticEllipsoid c Q) = √(hQ.isHermitian.maxEigenvalue)` and its
  strict positivity.
- `Matrix.quadraticEllipsoid_subset_closedBall_sqrt_maxEigenvalue`,
  `Matrix.closedBall_sqrt_minEigenvalue_subset_quadraticEllipsoid`,
  `Matrix.exists_mem_quadraticEllipsoid_boundary_dist_eq_sqrt_minEigenvalue`: sharp circumscribed
  and inscribed Euclidean closed-ball inclusions and minor-axis boundary attainment.
- `Matrix.sqrt_maxEigenvalue_lt_maxEigenvalue_of_one_lt`,
  `Matrix.sSup_dist_quadraticEllipsoid_lt_maxEigenvalue_of_one_lt`,
  `Matrix.maxEigenvalue_lt_sSup_dist_quadraticEllipsoid_of_lt_one`: strict separation between the
  true Euclidean radius `√λ_max(Q)` and the unsquared spectral quantity `λ_max(Q)` away from `1`.
- `Matrix.quadraticEllipsoid_radius_diagonal_witness_fin_two`,
  `Matrix.quadraticEllipsoid_radius_offDiagonal_witness_fin_two`: concrete `Fin 2` witnesses.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`, ISBN `978-0-521-83378-3`.
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, 2nd ed., Algorithms and Combinatorics, Vol. 2, Springer-Verlag, Berlin, 1993,
  `doi:10.1007/978-3-642-78240-4`.

## Tags

quadratic ellipsoid, Euclidean radius, extreme eigenvalues, inscribed ball, circumscribed ball
-/

public section

noncomputable section

open Set
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### Positivity of Extreme Eigenvalues and Their Square Roots -/

section EigenvaluePositivity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]

/-- For a positive-definite Hermitian matrix `Q` on a nonempty finite index type, its largest
eigenvalue `hQ.isHermitian.maxEigenvalue` is strictly positive. -/
theorem PosDef.maxEigenvalue_pos_of_isHermitian {Q : Matrix n n 𝕜} (hQ : Q.PosDef) :
    0 < hQ.isHermitian.maxEigenvalue :=
  hQ.minEigenvalue_pos.trans_le hQ.isHermitian.minEigenvalue_le_maxEigenvalue

/-- For a positive-definite Hermitian matrix `Q` on a nonempty finite index type,
`√(hQ.isHermitian.maxEigenvalue)` is strictly positive. -/
theorem PosDef.sqrt_maxEigenvalue_pos {Q : Matrix n n 𝕜} (hQ : Q.PosDef) :
    0 < Real.sqrt hQ.isHermitian.maxEigenvalue :=
  Real.sqrt_pos.mpr hQ.maxEigenvalue_pos_of_isHermitian

/-- For a positive-definite Hermitian matrix `Q` on a nonempty finite index type,
`√(hQ.isHermitian.minEigenvalue)` is strictly positive. -/
theorem PosDef.sqrt_minEigenvalue_pos {Q : Matrix n n 𝕜} (hQ : Q.PosDef) :
    0 < Real.sqrt hQ.isHermitian.minEigenvalue :=
  Real.sqrt_pos.mpr hQ.minEigenvalue_pos

end EigenvaluePositivity

/-! ### Euclidean Radius, Attainment, and Closed-Ball Inclusions for `Matrix.quadraticEllipsoid` -/

section EllipsoidRadius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every quadratic ellipsoid `Matrix.quadraticEllipsoid c Q` is nonempty (it contains `c`). -/
theorem quadraticEllipsoid_nonempty (c : EuclideanSpace ℝ n) (Q : Matrix n n ℝ) :
    (quadraticEllipsoid c Q).Nonempty :=
  ⟨c, center_mem_quadraticEllipsoid c Q⟩

private lemma exists_unit_eigenvector_of_mem_range_eigenvalues {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {μ : ℝ} (hμ : μ ∈ Set.range hQ.isHermitian.eigenvalues) :
    0 < μ ∧ ∃ v : EuclideanSpace ℝ n, ‖v‖ = 1 ∧ Q⁻¹.toEuclideanLin v = μ⁻¹ • v := by
  obtain ⟨i, rfl⟩ := hμ
  have hpos : 0 < hQ.isHermitian.eigenvalues i := hQ.eigenvalues_pos i
  refine ⟨hpos, hQ.isHermitian.eigenvectorBasis i,
    hQ.isHermitian.eigenvectorBasis.norm_eq_one i, ?_⟩
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have heig : Q *ᵥ (hQ.isHermitian.eigenvectorBasis i).ofLp =
      hQ.isHermitian.eigenvalues i • (hQ.isHermitian.eigenvectorBasis i).ofLp :=
    hQ.isHermitian.mulVec_eigenvectorBasis i
  apply WithLp.ofLp_injective 2
  change Q⁻¹ *ᵥ (hQ.isHermitian.eigenvectorBasis i).ofLp =
    (hQ.isHermitian.eigenvalues i)⁻¹ • (hQ.isHermitian.eigenvectorBasis i).ofLp
  calc Q⁻¹ *ᵥ (hQ.isHermitian.eigenvectorBasis i).ofLp
      = (hQ.isHermitian.eigenvalues i)⁻¹ •
          (hQ.isHermitian.eigenvalues i • (Q⁻¹ *ᵥ (hQ.isHermitian.eigenvectorBasis i).ofLp)) := by
          rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    _ = (hQ.isHermitian.eigenvalues i)⁻¹ •
          (Q⁻¹ *ᵥ (Q *ᵥ (hQ.isHermitian.eigenvectorBasis i).ofLp)) := by
          rw [heig, mulVec_smul]
    _ = (hQ.isHermitian.eigenvalues i)⁻¹ • (hQ.isHermitian.eigenvectorBasis i).ofLp := by
          rw [mulVec_mulVec, nonsing_inv_mul Q hdet, one_mulVec]

private lemma exists_mem_quadraticEllipsoid_boundary_dist_eq_sqrt_of_mem_range_eigenvalues
    (c : EuclideanSpace ℝ n) {Q : Matrix n n ℝ} (hQ : Q.PosDef) {μ : ℝ}
    (hμ : μ ∈ Set.range hQ.isHermitian.eigenvalues) :
    ∃ y ∈ quadraticEllipsoid c Q,
      ⟪y - c, Q⁻¹.toEuclideanLin (y - c)⟫_ℝ = 1 ∧ dist c y = Real.sqrt μ := by
  obtain ⟨hpos, v, hv_norm, hv_inv⟩ := exists_unit_eigenvector_of_mem_range_eigenvalues hQ hμ
  set r : ℝ := Real.sqrt μ
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hquad : ⟪(c + r • v) - c, Q⁻¹.toEuclideanLin ((c + r • v) - c)⟫_ℝ = 1 := by
    rw [add_sub_cancel_left, map_smul, hv_inv, smul_smul, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hv_norm]
    have hr_sq : r * (r * μ⁻¹) = 1 := by
      calc r * (r * μ⁻¹)
          = (r * r) * μ⁻¹ := by ring
        _ = μ * μ⁻¹ := by rw [Real.mul_self_sqrt hpos.le]
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    simp only [conj_trivial, one_pow, mul_one]
    exact hr_sq
  refine ⟨c + r • v, mem_quadraticEllipsoid_iff.mpr hquad.le, hquad, ?_⟩
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_nonneg,
    hv_norm, mul_one]

variable [Nonempty n]

/-- Every point `y` in `Matrix.quadraticEllipsoid c Q` for positive-definite `Q` satisfies
`‖y - c‖ ≤ √(hQ.isHermitian.maxEigenvalue)`. -/
theorem norm_sub_le_sqrt_maxEigenvalue_of_mem_quadraticEllipsoid {c y : EuclideanSpace ℝ n}
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) (hy : y ∈ quadraticEllipsoid c Q) :
    ‖y - c‖ ≤ Real.sqrt hQ.isHermitian.maxEigenvalue := by
  have hmax : 0 < hQ.isHermitian.maxEigenvalue := hQ.maxEigenvalue_pos_of_isHermitian
  have hlow : ‖Q‖⁻¹ * ‖y - c‖ ^ 2 ≤ ⟪y - c, Q⁻¹.toEuclideanLin (y - c)⟫_ℝ := by
    simpa only [RCLike.re_to_real] using (hQ.inv_quadratic_bounds (y - c)).1
  rw [hQ.posSemidef.l2_opNorm_eq_maxEigenvalue] at hlow
  have hmem : ⟪y - c, Q⁻¹.toEuclideanLin (y - c)⟫_ℝ ≤ 1 := mem_quadraticEllipsoid_iff.mp hy
  have hinv_le : hQ.isHermitian.maxEigenvalue⁻¹ * ‖y - c‖ ^ 2 ≤ 1 := hlow.trans hmem
  have hsq : ‖y - c‖ ^ 2 ≤ hQ.isHermitian.maxEigenvalue := by
    have hmul := mul_le_mul_of_nonneg_left hinv_le hmax.le
    rwa [← mul_assoc, mul_inv_cancel₀ hmax.ne', one_mul, mul_one] at hmul
  exact Real.le_sqrt_of_sq_le hsq

/-- **Euclidean radial upper bound for `Matrix.quadraticEllipsoid`**: for positive-definite `Q`,
every `y ∈ Matrix.quadraticEllipsoid c Q` satisfies
`dist c y ≤ √(hQ.isHermitian.maxEigenvalue)`. -/
theorem mem_quadraticEllipsoid_dist_le_sqrt_maxEigenvalue {c y : EuclideanSpace ℝ n}
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) (hy : y ∈ quadraticEllipsoid c Q) :
    dist c y ≤ Real.sqrt hQ.isHermitian.maxEigenvalue := by
  rw [dist_comm, dist_eq_norm]
  exact norm_sub_le_sqrt_maxEigenvalue_of_mem_quadraticEllipsoid hQ hy

/-- Symmetric-distance variant of `Matrix.mem_quadraticEllipsoid_dist_le_sqrt_maxEigenvalue`:
`dist y c ≤ √(hQ.isHermitian.maxEigenvalue)` for all `y ∈ Matrix.quadraticEllipsoid c Q`. -/
theorem mem_quadraticEllipsoid_dist_symm_le_sqrt_maxEigenvalue {c y : EuclideanSpace ℝ n}
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) (hy : y ∈ quadraticEllipsoid c Q) :
    dist y c ≤ Real.sqrt hQ.isHermitian.maxEigenvalue := by
  rw [dist_eq_norm]
  exact norm_sub_le_sqrt_maxEigenvalue_of_mem_quadraticEllipsoid hQ hy

/-- For positive-definite `Q`, the image of `Matrix.quadraticEllipsoid c Q` under `dist c` is
bounded above in `ℝ`. -/
theorem bddAbove_dist_image_quadraticEllipsoid (c : EuclideanSpace ℝ n) {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) : BddAbove ((dist c ·) '' quadraticEllipsoid c Q) :=
  ⟨Real.sqrt hQ.isHermitian.maxEigenvalue, by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_quadraticEllipsoid_dist_le_sqrt_maxEigenvalue hQ hy⟩

/-- **Boundary attainment of the Euclidean ellipsoid radius**: for positive-definite `Q`, there
exists `y ∈ Matrix.quadraticEllipsoid c Q` on the ellipsoid boundary
(`⟪y - c, Q⁻¹.toEuclideanLin (y - c)⟫_ℝ = 1`) with
`dist c y = √(hQ.isHermitian.maxEigenvalue)`. -/
theorem exists_mem_quadraticEllipsoid_boundary_dist_eq_sqrt_maxEigenvalue
    (c : EuclideanSpace ℝ n) {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ y ∈ quadraticEllipsoid c Q,
      ⟪y - c, Q⁻¹.toEuclideanLin (y - c)⟫_ℝ = 1 ∧
        dist c y = Real.sqrt hQ.isHermitian.maxEigenvalue :=
  exists_mem_quadraticEllipsoid_boundary_dist_eq_sqrt_of_mem_range_eigenvalues c hQ
    hQ.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1

/-- **Attainment of the Euclidean ellipsoid radius**: for positive-definite `Q`, there exists
`y ∈ Matrix.quadraticEllipsoid c Q` with `dist c y = √(hQ.isHermitian.maxEigenvalue)`. -/
theorem exists_mem_quadraticEllipsoid_dist_eq_sqrt_maxEigenvalue (c : EuclideanSpace ℝ n)
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ y ∈ quadraticEllipsoid c Q, dist c y = Real.sqrt hQ.isHermitian.maxEigenvalue := by
  obtain ⟨y, hy, -, hdist⟩ := exists_mem_quadraticEllipsoid_boundary_dist_eq_sqrt_maxEigenvalue c hQ
  exact ⟨y, hy, hdist⟩

/-- `√(hQ.isHermitian.maxEigenvalue)` is the greatest element of the Euclidean distance image
`(dist c ·) '' Matrix.quadraticEllipsoid c Q`. -/
theorem isGreatest_dist_image_quadraticEllipsoid (c : EuclideanSpace ℝ n) {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) :
    IsGreatest ((dist c ·) '' quadraticEllipsoid c Q)
      (Real.sqrt hQ.isHermitian.maxEigenvalue) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hdist⟩ := exists_mem_quadraticEllipsoid_dist_eq_sqrt_maxEigenvalue c hQ
    exact ⟨y, hy, hdist⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact mem_quadraticEllipsoid_dist_le_sqrt_maxEigenvalue hQ hy

/-- **Exact Euclidean radius of `Matrix.quadraticEllipsoid`**: for positive-definite `Q` on a
nonempty finite index type,
`sSup ((dist c ·) '' Matrix.quadraticEllipsoid c Q) = √(hQ.isHermitian.maxEigenvalue)`. -/
theorem sSup_dist_quadraticEllipsoid_eq_sqrt_maxEigenvalue (c : EuclideanSpace ℝ n)
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    sSup ((dist c ·) '' quadraticEllipsoid c Q) = Real.sqrt hQ.isHermitian.maxEigenvalue :=
  (isGreatest_dist_image_quadraticEllipsoid c hQ).csSup_eq

/-- For positive-definite `Q` on a nonempty finite index type, the Euclidean radius
`sSup ((dist c ·) '' Matrix.quadraticEllipsoid c Q)` is strictly positive. -/
theorem sSup_dist_quadraticEllipsoid_pos (c : EuclideanSpace ℝ n) {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) : 0 < sSup ((dist c ·) '' quadraticEllipsoid c Q) := by
  rw [sSup_dist_quadraticEllipsoid_eq_sqrt_maxEigenvalue c hQ]
  exact hQ.sqrt_maxEigenvalue_pos

/-- **Circumscribed Euclidean ball**: for positive-definite `Q`,
`Matrix.quadraticEllipsoid c Q ⊆ Metric.closedBall c √(hQ.isHermitian.maxEigenvalue)`. -/
theorem quadraticEllipsoid_subset_closedBall_sqrt_maxEigenvalue (c : EuclideanSpace ℝ n)
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    quadraticEllipsoid c Q ⊆ Metric.closedBall c (Real.sqrt hQ.isHermitian.maxEigenvalue) := by
  intro y hy
  rw [Metric.mem_closedBall]
  exact mem_quadraticEllipsoid_dist_symm_le_sqrt_maxEigenvalue hQ hy

/-- **Inscribed Euclidean ball**: for positive-definite `Q`,
`Metric.closedBall c √(hQ.isHermitian.minEigenvalue) ⊆ Matrix.quadraticEllipsoid c Q`. -/
theorem closedBall_sqrt_minEigenvalue_subset_quadraticEllipsoid (c : EuclideanSpace ℝ n)
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    Metric.closedBall c (Real.sqrt hQ.isHermitian.minEigenvalue) ⊆ quadraticEllipsoid c Q := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  rw [mem_quadraticEllipsoid_iff]
  have hmin : 0 < hQ.isHermitian.minEigenvalue := hQ.minEigenvalue_pos
  have hup : ⟪y - c, Q⁻¹.toEuclideanLin (y - c)⟫_ℝ ≤
      hQ.isHermitian.minEigenvalue⁻¹ * ‖y - c‖ ^ 2 := by
    simpa only [RCLike.re_to_real] using (hQ.inv_quadratic_bounds (y - c)).2
  have hsq : ‖y - c‖ ^ 2 ≤ hQ.isHermitian.minEigenvalue := by
    calc ‖y - c‖ ^ 2
        ≤ (Real.sqrt hQ.isHermitian.minEigenvalue) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hy 2
      _ = hQ.isHermitian.minEigenvalue := Real.sq_sqrt hmin.le
  refine hup.trans ?_
  calc hQ.isHermitian.minEigenvalue⁻¹ * ‖y - c‖ ^ 2
      ≤ hQ.isHermitian.minEigenvalue⁻¹ * hQ.isHermitian.minEigenvalue :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hmin.le)
    _ = 1 := inv_mul_cancel₀ hmin.ne'

/-- **Minor-axis sharpness of the inscribed Euclidean ball**: there exists a boundary point `y` of
`Matrix.quadraticEllipsoid c Q` (`⟪y - c, Q⁻¹.toEuclideanLin (y - c)⟫_ℝ = 1`) at Euclidean distance
`dist c y = √(hQ.isHermitian.minEigenvalue)` from the center `c`. -/
theorem exists_mem_quadraticEllipsoid_boundary_dist_eq_sqrt_minEigenvalue
    (c : EuclideanSpace ℝ n) {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ y ∈ quadraticEllipsoid c Q,
      ⟪y - c, Q⁻¹.toEuclideanLin (y - c)⟫_ℝ = 1 ∧
        dist c y = Real.sqrt hQ.isHermitian.minEigenvalue :=
  exists_mem_quadraticEllipsoid_boundary_dist_eq_sqrt_of_mem_range_eigenvalues c hQ
    hQ.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1

/-- If `1 < hQ.isHermitian.maxEigenvalue`, then
`√(hQ.isHermitian.maxEigenvalue) < hQ.isHermitian.maxEigenvalue`. -/
theorem sqrt_maxEigenvalue_lt_maxEigenvalue_of_one_lt {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (hgt : 1 < hQ.isHermitian.maxEigenvalue) :
    Real.sqrt hQ.isHermitian.maxEigenvalue < hQ.isHermitian.maxEigenvalue := by
  have hs_pos : 0 < Real.sqrt hQ.isHermitian.maxEigenvalue := hQ.sqrt_maxEigenvalue_pos
  have h1s : 1 < Real.sqrt hQ.isHermitian.maxEigenvalue := by
    rwa [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff zero_le_one]
  calc Real.sqrt hQ.isHermitian.maxEigenvalue
      = 1 * Real.sqrt hQ.isHermitian.maxEigenvalue := (one_mul _).symm
    _ < Real.sqrt hQ.isHermitian.maxEigenvalue * Real.sqrt hQ.isHermitian.maxEigenvalue :=
        mul_lt_mul_of_pos_right h1s hs_pos
    _ = hQ.isHermitian.maxEigenvalue := Real.mul_self_sqrt hQ.maxEigenvalue_pos_of_isHermitian.le

/-- **Strict separation above unit scale**: whenever `1 < hQ.isHermitian.maxEigenvalue`, the
Euclidean ellipsoid radius `sSup ((dist c ·) '' Matrix.quadraticEllipsoid c Q)` is strictly smaller
than `hQ.isHermitian.maxEigenvalue`. -/
theorem sSup_dist_quadraticEllipsoid_lt_maxEigenvalue_of_one_lt (c : EuclideanSpace ℝ n)
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) (hgt : 1 < hQ.isHermitian.maxEigenvalue) :
    sSup ((dist c ·) '' quadraticEllipsoid c Q) < hQ.isHermitian.maxEigenvalue := by
  rw [sSup_dist_quadraticEllipsoid_eq_sqrt_maxEigenvalue c hQ]
  exact sqrt_maxEigenvalue_lt_maxEigenvalue_of_one_lt hQ hgt

/-- **Strict separation below unit scale**: whenever `hQ.isHermitian.maxEigenvalue < 1` (for
positive-definite `Q`), `hQ.isHermitian.maxEigenvalue` is strictly smaller than the Euclidean
ellipsoid radius `sSup ((dist c ·) '' Matrix.quadraticEllipsoid c Q)`. -/
theorem maxEigenvalue_lt_sSup_dist_quadraticEllipsoid_of_lt_one (c : EuclideanSpace ℝ n)
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) (hlt : hQ.isHermitian.maxEigenvalue < 1) :
    hQ.isHermitian.maxEigenvalue < sSup ((dist c ·) '' quadraticEllipsoid c Q) := by
  rw [sSup_dist_quadraticEllipsoid_eq_sqrt_maxEigenvalue c hQ]
  have hs_pos : 0 < Real.sqrt hQ.isHermitian.maxEigenvalue := hQ.sqrt_maxEigenvalue_pos
  have hs1 : Real.sqrt hQ.isHermitian.maxEigenvalue < 1 := by
    rwa [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff hQ.maxEigenvalue_pos_of_isHermitian.le]
  calc hQ.isHermitian.maxEigenvalue
      = Real.sqrt hQ.isHermitian.maxEigenvalue * Real.sqrt hQ.isHermitian.maxEigenvalue :=
        (Real.mul_self_sqrt hQ.maxEigenvalue_pos_of_isHermitian.le).symm
    _ < 1 * Real.sqrt hQ.isHermitian.maxEigenvalue := mul_lt_mul_of_pos_right hs1 hs_pos
    _ = Real.sqrt hQ.isHermitian.maxEigenvalue := one_mul _

end EllipsoidRadius

/-! ### Non-Vacuity and Strict Separation Witnesses on `Fin 2` -/

section Witnesses

/-- **Axis-aligned `Fin 2` witness with off-origin center**: for `Q = Matrix.diagonal ![4, 9]` and
`c = WithLp.toLp 2 ![1, 2]`, `Q` is positive definite with `minEigenvalue = 4` and
`maxEigenvalue = 9`, and `Matrix.quadraticEllipsoid c Q` has exact Euclidean radius `3 < 9` and is
sandwiched between `Metric.closedBall c 2` and `Metric.closedBall c 3`. -/
theorem quadraticEllipsoid_radius_diagonal_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    ∃ hQ : Q.PosDef,
      hQ.isHermitian.minEigenvalue = 4 ∧
      hQ.isHermitian.maxEigenvalue = 9 ∧
      sSup ((dist c ·) '' quadraticEllipsoid c Q) = 3 ∧
      (3 : ℝ) < 9 ∧
      sSup ((dist c ·) '' quadraticEllipsoid c Q) < hQ.isHermitian.maxEigenvalue ∧
      Metric.closedBall c 2 ⊆ quadraticEllipsoid c Q ∧
      quadraticEllipsoid c Q ⊆ Metric.closedBall c 3 := by
  dsimp only
  set Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
  set c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hQ : Q.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have htr : Q.trace = 13 := by simp [Q]; norm_num
  have hdet : Q.det = 36 := by simp [Q]; norm_num
  have hdisc : (RCLike.re Q.trace) ^ 2 - 4 * RCLike.re Q.det = (5 : ℝ) ^ 2 := by
    simp only [RCLike.re_to_real, htr, hdet]; norm_num
  have hmin : hQ.isHermitian.minEigenvalue = 4 := by
    rw [hQ.isHermitian.minEigenvalue_fin_two, hdisc, Real.sqrt_sq (by norm_num)]
    simp only [RCLike.re_to_real, htr]; norm_num
  have hmax : hQ.isHermitian.maxEigenvalue = 9 := by
    rw [hQ.isHermitian.maxEigenvalue_fin_two, hdisc, Real.sqrt_sq (by norm_num)]
    simp only [RCLike.re_to_real, htr]; norm_num
  have hsup : sSup ((dist c ·) '' quadraticEllipsoid c Q) = 3 := by
    rw [sSup_dist_quadraticEllipsoid_eq_sqrt_maxEigenvalue c hQ, hmax]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt4 : Real.sqrt hQ.isHermitian.minEigenvalue = 2 := by
    rw [hmin, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt9 : Real.sqrt hQ.isHermitian.maxEigenvalue = 3 := by
    rw [hmax, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hQ, hmin, hmax, hsup, by norm_num, ?_, ?_, ?_⟩
  · exact sSup_dist_quadraticEllipsoid_lt_maxEigenvalue_of_one_lt c hQ (by linarith)
  · simpa only [hsqrt4] using closedBall_sqrt_minEigenvalue_subset_quadraticEllipsoid c hQ
  · simpa only [hsqrt9] using quadraticEllipsoid_subset_closedBall_sqrt_maxEigenvalue c hQ

/-- **Coupled off-diagonal `Fin 2` witness**: for `Q = Matrix.of ![![5, 2], ![2, 5]]`, `Q` is
positive definite with `minEigenvalue = 3` and `maxEigenvalue = 7`, and
`Matrix.quadraticEllipsoid 0 Q` has exact Euclidean radius `√7 < 7` and is sandwiched between
`Metric.closedBall 0 √3` and `Metric.closedBall 0 √7`. -/
theorem quadraticEllipsoid_radius_offDiagonal_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 2], ![2, 5]]
    ∃ hQ : Q.PosDef,
      hQ.isHermitian.minEigenvalue = 3 ∧
      hQ.isHermitian.maxEigenvalue = 7 ∧
      sSup ((dist (0 : EuclideanSpace ℝ (Fin 2)) ·) '' quadraticEllipsoid 0 Q) = Real.sqrt 7 ∧
      Real.sqrt 7 < 7 ∧
      sSup ((dist (0 : EuclideanSpace ℝ (Fin 2)) ·) '' quadraticEllipsoid 0 Q) <
        hQ.isHermitian.maxEigenvalue ∧
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 3) ⊆ quadraticEllipsoid 0 Q ∧
      quadraticEllipsoid 0 Q ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 7) := by
  dsimp only
  set Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 2], ![2, 5]]
  have hSymm : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hHerm : Q.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
  have htr : Q.trace = 10 := by simp [Q, trace_fin_two]; norm_num
  have hdet : Q.det = 21 := by simp [Q, det_fin_two]; norm_num
  have hQ : Q.PosDef := hHerm.posDef_fin_two_iff_trace_pos_and_det_pos.mpr
    (by rw [htr, hdet]; norm_num)
  have hdisc : (RCLike.re Q.trace) ^ 2 - 4 * RCLike.re Q.det = (4 : ℝ) ^ 2 := by
    simp only [RCLike.re_to_real, htr, hdet]; norm_num
  have hmin : hQ.isHermitian.minEigenvalue = 3 := by
    rw [hQ.isHermitian.minEigenvalue_fin_two, hdisc, Real.sqrt_sq (by norm_num)]
    simp only [RCLike.re_to_real, htr]; norm_num
  have hmax : hQ.isHermitian.maxEigenvalue = 7 := by
    rw [hQ.isHermitian.maxEigenvalue_fin_two, hdisc, Real.sqrt_sq (by norm_num)]
    simp only [RCLike.re_to_real, htr]; norm_num
  have hsup : sSup ((dist (0 : EuclideanSpace ℝ (Fin 2)) ·) '' quadraticEllipsoid 0 Q) =
      Real.sqrt 7 := by
    rw [sSup_dist_quadraticEllipsoid_eq_sqrt_maxEigenvalue 0 hQ, hmax]
  have hlt : sSup ((dist (0 : EuclideanSpace ℝ (Fin 2)) ·) '' quadraticEllipsoid 0 Q) <
      hQ.isHermitian.maxEigenvalue :=
    sSup_dist_quadraticEllipsoid_lt_maxEigenvalue_of_one_lt 0 hQ (by linarith)
  refine ⟨hQ, hmin, hmax, hsup, ?_, hlt, ?_, ?_⟩
  · simpa only [hsup, hmax] using hlt
  · simpa only [hmin] using closedBall_sqrt_minEigenvalue_subset_quadraticEllipsoid 0 hQ
  · simpa only [hmax] using quadraticEllipsoid_subset_closedBall_sqrt_maxEigenvalue 0 hQ

end Witnesses

end Matrix
