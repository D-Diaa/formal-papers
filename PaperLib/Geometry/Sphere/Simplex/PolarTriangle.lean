module

public import PaperLib.Geometry.Sphere.LinearIsometry
public import PaperLib.Geometry.Sphere.TriangleScaling

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Closed Spherical Cone Hulls, Polar Triangle Duality, and Opposite-Parameter Derivatives

This module develops closed spherical simplex cone hulls on unit spheres of real inner product
spaces together with polar duality, $3 \times 3$ cosine Gram determinants, and opposite-parameter
variational formulas (Wigner reciprocity) for spherical triangles:

- **Closed spherical simplex cone hulls**: `InnerProductGeometry.closedSphericalSimplexHull` for a
  finite vertex family `v : Fin k → Metric.sphere (0 : E) 1`, vertex membership, nonemptiness,
  reindexing invariance, equivariance under linear isometric equivalences `E ≃ₗᵢ[ℝ] F`, and
  explicit `Fin 3` (triangle) and `Fin 4` (tetrahedron) coordinate characterizations.
- **Spherical law of sines and $3 \times 3$ cosine Gram matrix**: strict sine positivity
  (`InnerProductGeometry.sin_sphericalAngle_pos_of_linearIndependent`),
  the geometric and side-parameterized spherical laws of sines
  (`InnerProductGeometry.spherical_law_of_sines`,
  `InnerProductGeometry.sin_div_sin_sphericalTriangleAngle`), and the $3 \times 3$ length Gram
  matrix `InnerProductGeometry.triangleGramMatrix` with determinant identity
  $\sqrt{\det G} = \sin A \sin b \sin c$.
- **Admissible spherical angle triples and polar triangle duality**: the angle admissibility
  predicate `InnerProductGeometry.IsSphericalTriangleAngles`, the dual cosine-law side function
  `InnerProductGeometry.sphericalTriangleSide`, polar involution with
  `InnerProductGeometry.IsSphericalTriangleSides` and
  `InnerProductGeometry.sphericalTriangleAngle`, mutual inverse bijections between admissible side
  and angle triples, $S^2$ realizability of admissible angle triples, and openness of both
  admissible domains in $\mathbb{R}^3$.
- **Opposite-parameter derivatives and triangle Wigner reciprocity**: explicit `HasDerivAt` and
  `deriv` formulas for $\partial A / \partial a$ and $\partial a / \partial A$ with adjacent
  parameters held fixed, and equality of both derivatives with $\sin a / \sqrt{\det G}$
  (`InnerProductGeometry.hasDerivAt_sphericalTriangle_wigner_reciprocity`,
  `InnerProductGeometry.deriv_sphericalTriangle_wigner_reciprocity`).

## Main declarations

- `InnerProductGeometry.closedSphericalSimplexHull`, `image_sphereEquiv_closedSphericalSimplexHull`,
  `mem_closedSphericalSimplexHull_fin3_iff`, `mem_closedSphericalSimplexHull_fin4_iff`: closed
  spherical cone hulls and orthogonal equivariance.
- `InnerProductGeometry.sin_sphericalAngle_pos_of_linearIndependent`, `spherical_law_of_sines`,
  `sin_div_sin_sphericalTriangleAngle`, `triangleGramMatrix`, `det_triangleGramMatrix`,
  `det_triangleGramMatrix_eq_sin_sq`, `det_triangleGramMatrix_pos`,
  `sqrt_det_triangleGramMatrix_eq`, `sqrt_det_triangleGramMatrix_sphere`: spherical law of sines
  and $3 \times 3$ cosine Gram determinant.
- `InnerProductGeometry.IsSphericalTriangleAngles`, `isSphericalTriangleAngles_iff_sides`,
  `sphericalTriangleSide`, `sphericalTriangleSide_eq_pi_sub`, `cos_sphericalTriangleSide`,
  `angle_eq_sphericalTriangleSide`: admissible angle triples and dual cosine law.
- `InnerProductGeometry.IsSphericalTriangleSides.angles`,
  `sphericalTriangleSide_of_isSphericalTriangleSides`, `IsSphericalTriangleAngles.sides`,
  `sphericalTriangleAngle_of_isSphericalTriangleAngles`,
  `isSphericalTriangleAngles_iff_exists_sphere_triangle`, `isOpen_isSphericalTriangleSides`,
  `isOpen_isSphericalTriangleAngles`: polar duality, realizability, and openness.
- `InnerProductGeometry.hasDerivAt_sphericalTriangleAngle_opp`,
  `deriv_sphericalTriangleAngle_opp`, `hasDerivAt_sphericalTriangleSide_opp`,
  `deriv_sphericalTriangleSide_opp`, `hasDerivAt_sphericalTriangle_wigner_reciprocity`,
  `deriv_sphericalTriangle_wigner_reciprocity`: opposite-parameter derivatives and triangle Wigner
  reciprocity.
- `InnerProductGeometry.isSphericalTriangleAngles_pi_div_two`, `sphericalTriangleSide_pi_div_two`,
  `not_isSphericalTriangleAngles_pi_div_three`: octant evaluation and angle-sum threshold.
-/

public section

open Matrix Metric Real Set
open scoped RealInnerProductSpace

namespace InnerProductGeometry

/-! ### 1. Closed spherical simplex cone hulls -/

/-- The **closed spherical simplex hull** of `k` vertices `v : Fin k → Metric.sphere (0 : E) 1` on
the unit sphere of a real inner product space `E`, consisting of all unit vectors expressible in `E`
as nonnegative linear combinations `∑ i, t i • (v i).1` of the vertices. -/
@[expose]
def closedSphericalSimplexHull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (v : Fin k → Metric.sphere (0 : E) 1) : Set (Metric.sphere (0 : E) 1) :=
  {x | ∃ t : Fin k → ℝ, (∀ i, 0 ≤ t i) ∧ x.1 = ∑ i, t i • (v i).1}

/-- Definitional unfolding of `InnerProductGeometry.closedSphericalSimplexHull`. -/
theorem closedSphericalSimplexHull_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (v : Fin k → Metric.sphere (0 : E) 1) :
    closedSphericalSimplexHull v =
      {x | ∃ t : Fin k → ℝ, (∀ i, 0 ≤ t i) ∧ x.1 = ∑ i, t i • (v i).1} := rfl

/-- Membership characterization for `InnerProductGeometry.closedSphericalSimplexHull`. -/
theorem mem_closedSphericalSimplexHull_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {v : Fin k → Metric.sphere (0 : E) 1}
    {x : Metric.sphere (0 : E) 1} :
    x ∈ closedSphericalSimplexHull v ↔
      ∃ t : Fin k → ℝ, (∀ i, 0 ≤ t i) ∧ x.1 = ∑ i, t i • (v i).1 := Iff.rfl

/-- Every vertex `v i` lies in `closedSphericalSimplexHull v`. -/
theorem vertex_mem_closedSphericalSimplexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (v : Fin k → Metric.sphere (0 : E) 1) (i : Fin k) :
    v i ∈ closedSphericalSimplexHull v := by
  refine ⟨Pi.single i 1, fun j ↦ ?_, ?_⟩
  · by_cases h : j = i <;> simp [h]
  · simp [Pi.single_apply]

/-- When `k ≠ 0` (`[NeZero k]`), `closedSphericalSimplexHull v` is nonempty. -/
theorem closedSphericalSimplexHull_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} [NeZero k] (v : Fin k → Metric.sphere (0 : E) 1) :
    (closedSphericalSimplexHull v).Nonempty :=
  ⟨v 0, vertex_mem_closedSphericalSimplexHull v 0⟩

/-- Reindexing the vertex tuple along an equivalence `e : Fin m ≃ Fin k` preserves
`closedSphericalSimplexHull`. -/
theorem closedSphericalSimplexHull_comp_equiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m k : ℕ} (v : Fin k → Metric.sphere (0 : E) 1)
    (e : Fin m ≃ Fin k) :
    closedSphericalSimplexHull (v ∘ e) = closedSphericalSimplexHull v := by
  ext x
  simp only [mem_closedSphericalSimplexHull_iff, Function.comp_apply]
  refine ⟨fun ⟨t, ht, hx⟩ ↦ ⟨t ∘ e.symm, fun j ↦ ht (e.symm j), ?_⟩,
    fun ⟨t, ht, hx⟩ ↦ ⟨t ∘ e, fun i ↦ ht (e i), ?_⟩⟩
  · rw [hx, ← e.sum_comp]
    simp
  · rw [hx, ← e.sum_comp]
    rfl

/-- Every linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F` maps `closedSphericalSimplexHull v` onto
`closedSphericalSimplexHull (e.sphereEquiv 1 ∘ v)` via `e.sphereEquiv 1`. -/
theorem image_sphereEquiv_closedSphericalSimplexHull {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {k : ℕ} (e : E ≃ₗᵢ[ℝ] F) (v : Fin k → Metric.sphere (0 : E) 1) :
    e.sphereEquiv 1 '' closedSphericalSimplexHull v =
      closedSphericalSimplexHull (e.sphereEquiv 1 ∘ v) := by
  ext y
  simp only [Set.mem_image, mem_closedSphericalSimplexHull_iff, Function.comp_apply,
    LinearIsometryEquiv.coe_sphereEquiv_apply]
  constructor
  · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    simp [hx, map_sum, map_smul]
  · rintro ⟨t, ht, hy⟩
    refine ⟨e.symm.sphereEquiv 1 y, ⟨t, ht, ?_⟩, Subtype.ext (by simp)⟩
    have h := congrArg e.symm hy
    simpa [map_sum, map_smul] using h

/-- Explicit three-vertex coordinate characterization of `closedSphericalSimplexHull` for spherical
triangles (`k = 3`). -/
theorem mem_closedSphericalSimplexHull_fin3_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : Fin 3 → Metric.sphere (0 : E) 1}
    {x : Metric.sphere (0 : E) 1} :
    x ∈ closedSphericalSimplexHull v ↔
      ∃ t₀ ≥ (0 : ℝ), ∃ t₁ ≥ (0 : ℝ), ∃ t₂ ≥ (0 : ℝ),
        x.1 = t₀ • (v 0).1 + t₁ • (v 1).1 + t₂ • (v 2).1 := by
  rw [mem_closedSphericalSimplexHull_iff]
  constructor
  · rintro ⟨t, ht, hx⟩
    exact ⟨t 0, ht 0, t 1, ht 1, t 2, ht 2, by simpa [Fin.sum_univ_three] using hx⟩
  · rintro ⟨t₀, ht₀, t₁, ht₁, t₂, ht₂, hx⟩
    refine ⟨![t₀, t₁, t₂], fun i ↦ ?_, by simpa [Fin.sum_univ_three] using hx⟩
    fin_cases i <;> assumption

/-- Explicit four-vertex coordinate characterization of `closedSphericalSimplexHull` for spherical
tetrahedra (`k = 4`). -/
theorem mem_closedSphericalSimplexHull_fin4_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : Fin 4 → Metric.sphere (0 : E) 1}
    {x : Metric.sphere (0 : E) 1} :
    x ∈ closedSphericalSimplexHull v ↔
      ∃ t₀ ≥ (0 : ℝ), ∃ t₁ ≥ (0 : ℝ), ∃ t₂ ≥ (0 : ℝ), ∃ t₃ ≥ (0 : ℝ),
        x.1 = t₀ • (v 0).1 + t₁ • (v 1).1 + t₂ • (v 2).1 + t₃ • (v 3).1 := by
  rw [mem_closedSphericalSimplexHull_iff]
  constructor
  · rintro ⟨t, ht, hx⟩
    exact ⟨t 0, ht 0, t 1, ht 1, t 2, ht 2, t 3, ht 3, by simpa [Fin.sum_univ_four] using hx⟩
  · rintro ⟨t₀, ht₀, t₁, ht₁, t₂, ht₂, t₃, ht₃, hx⟩
    refine ⟨![t₀, t₁, t₂, t₃], fun i ↦ ?_, by simpa [Fin.sum_univ_four] using hx⟩
    fin_cases i <;> assumption

/-! ### 2. Spherical law of sines and $3 \times 3$ cosine Gram determinant -/

private lemma linearIndependent_perm3_cycle {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v w : E} (h : LinearIndependent ℝ ![u, v, w]) : LinearIndependent ℝ ![v, w, u] := by
  convert h.comp ![1, 2, 0] (by decide) using 1
  ext i; fin_cases i <;> rfl

private lemma sin_sides_pos {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    0 < sin a ∧ 0 < sin b ∧ 0 < sin c := by
  obtain ⟨ha₀, hb₀, hc₀, hab, hbc, hca, hsum⟩ := h
  exact ⟨sin_pos_of_pos_of_lt_pi ha₀ (by linarith), sin_pos_of_pos_of_lt_pi hb₀ (by linarith),
    sin_pos_of_pos_of_lt_pi hc₀ (by linarith)⟩

private lemma sin_sphericalTriangleAngle_pos {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    0 < sin (sphericalTriangleAngle a b c) :=
  sin_pos_of_pos_of_lt_pi (sphericalTriangleAngle_pos h) (sphericalTriangleAngle_lt_pi h)

/-- For any three linearly independent vertices `A, B, C` on the unit sphere
`Metric.sphere (0 : E) 1` of a real inner product space `E`, `Real.sin (sphericalAngle B A C)` is
strictly positive. -/
theorem sin_sphericalAngle_pos_of_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B C : Metric.sphere (0 : E) 1}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) :
    0 < Real.sin (sphericalAngle B A C) := by
  have hli' : LinearIndependent ℝ ![B.1, C.1, A.1] := linearIndependent_perm3_cycle hli
  rw [sphericalAngle_eq_sphericalTriangleAngle hli']
  exact sin_sphericalTriangleAngle_pos (IsSphericalTriangleSides.of_linearIndependent hli')

/-- The $3 \times 3$ unit-diagonal **cosine Gram matrix** associated to geodesic side lengths
`(a, b, c)` opposite vertices `(0, 1, 2)`:
$$\begin{pmatrix} 1 & \cos c & \cos b \\ \cos c & 1 & \cos a \\ \cos b & \cos a & 1 \end{pmatrix}.$$
-/
@[expose]
noncomputable def triangleGramMatrix (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, Real.cos c, Real.cos b],
    ![Real.cos c, 1, Real.cos a],
    ![Real.cos b, Real.cos a, 1]]

/-- Definitional unfolding of `InnerProductGeometry.triangleGramMatrix`. -/
theorem triangleGramMatrix_def (a b c : ℝ) :
    triangleGramMatrix a b c =
      Matrix.of ![![1, Real.cos c, Real.cos b],
        ![Real.cos c, 1, Real.cos a],
        ![Real.cos b, Real.cos a, 1]] := rfl

@[simp, grind =]
theorem triangleGramMatrix_zero_zero (a b c : ℝ) : triangleGramMatrix a b c 0 0 = 1 := rfl

@[simp, grind =]
theorem triangleGramMatrix_zero_one (a b c : ℝ) : triangleGramMatrix a b c 0 1 = cos c := rfl

@[simp, grind =]
theorem triangleGramMatrix_zero_two (a b c : ℝ) : triangleGramMatrix a b c 0 2 = cos b := rfl

@[simp, grind =]
theorem triangleGramMatrix_one_zero (a b c : ℝ) : triangleGramMatrix a b c 1 0 = cos c := rfl

@[simp, grind =]
theorem triangleGramMatrix_one_one (a b c : ℝ) : triangleGramMatrix a b c 1 1 = 1 := rfl

@[simp, grind =]
theorem triangleGramMatrix_one_two (a b c : ℝ) : triangleGramMatrix a b c 1 2 = cos a := rfl

@[simp, grind =]
theorem triangleGramMatrix_two_zero (a b c : ℝ) : triangleGramMatrix a b c 2 0 = cos b := rfl

@[simp, grind =]
theorem triangleGramMatrix_two_one (a b c : ℝ) : triangleGramMatrix a b c 2 1 = cos a := rfl

@[simp, grind =]
theorem triangleGramMatrix_two_two (a b c : ℝ) : triangleGramMatrix a b c 2 2 = 1 := rfl

/-- The $3 \times 3$ cosine Gram matrix `triangleGramMatrix a b c` is symmetric. -/
theorem isSymm_triangleGramMatrix (a b c : ℝ) : (triangleGramMatrix a b c).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit polynomial expansion of the determinant of `triangleGramMatrix a b c`. -/
theorem det_triangleGramMatrix (a b c : ℝ) :
    (triangleGramMatrix a b c).det =
      1 + 2 * Real.cos a * Real.cos b * Real.cos c -
        Real.cos a ^ 2 - Real.cos b ^ 2 - Real.cos c ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [triangleGramMatrix_zero_zero, triangleGramMatrix_zero_one,
    triangleGramMatrix_zero_two, triangleGramMatrix_one_zero, triangleGramMatrix_one_one,
    triangleGramMatrix_one_two, triangleGramMatrix_two_zero, triangleGramMatrix_two_one,
    triangleGramMatrix_two_two]
  ring

/-- For any admissible spherical side triple `(a, b, c)`, the cosine Gram determinant factors as
`sin (sphericalTriangleAngle b c a) ^ 2 * sin b ^ 2 * sin c ^ 2`. -/
theorem det_triangleGramMatrix_eq_sin_sq {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    (triangleGramMatrix a b c).det =
      Real.sin (sphericalTriangleAngle b c a) ^ 2 * Real.sin b ^ 2 * Real.sin c ^ 2 := by
  obtain ⟨_, hsb, hsc⟩ := sin_sides_pos h
  have hcosA := cos_sphericalTriangleAngle h.cycle
  have hprod : sin b * sin c * cos (sphericalTriangleAngle b c a) = cos a - cos b * cos c := by
    rw [hcosA]
    field_simp [(mul_pos hsb hsc).ne']
  rw [det_triangleGramMatrix]
  linear_combination
    -(1 - cos c ^ 2) * sin_sq_add_cos_sq b -
      sin b ^ 2 * sin_sq_add_cos_sq c -
      sin b ^ 2 * sin c ^ 2 * sin_sq_add_cos_sq (sphericalTriangleAngle b c a) +
      (cos a - cos b * cos c + sin b * sin c * cos (sphericalTriangleAngle b c a)) * hprod

/-- For any admissible spherical side triple `(a, b, c)`, `(triangleGramMatrix a b c).det` is
strictly positive. -/
theorem det_triangleGramMatrix_pos {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    0 < (triangleGramMatrix a b c).det := by
  obtain ⟨_, hsb, hsc⟩ := sin_sides_pos h
  have hsA := sin_sphericalTriangleAngle_pos h.cycle
  rw [det_triangleGramMatrix_eq_sin_sq h]
  positivity

/-- **Square-root Gram determinant identity** for admissible spherical side triples:
`√(det G) = sin (sphericalTriangleAngle b c a) * sin b * sin c`. -/
theorem sqrt_det_triangleGramMatrix_eq {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    Real.sqrt (triangleGramMatrix a b c).det =
      Real.sin (sphericalTriangleAngle b c a) * Real.sin b * Real.sin c := by
  obtain ⟨_, hsb, hsc⟩ := sin_sides_pos h
  have hsA := sin_sphericalTriangleAngle_pos h.cycle
  have hsq : (triangleGramMatrix a b c).det =
      (sin (sphericalTriangleAngle b c a) * sin b * sin c) ^ 2 := by
    rw [det_triangleGramMatrix_eq_sin_sq h]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- **Spherical law of sines** for admissible spherical triangle side triples `(a, b, c)` and
their opposite angles `(sphericalTriangleAngle b c a, sphericalTriangleAngle c a b,
sphericalTriangleAngle a b c)`. -/
theorem sin_div_sin_sphericalTriangleAngle {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    Real.sin a / Real.sin (sphericalTriangleAngle b c a) =
      Real.sin b / Real.sin (sphericalTriangleAngle c a b) ∧
    Real.sin a / Real.sin (sphericalTriangleAngle b c a) =
      Real.sin c / Real.sin (sphericalTriangleAngle a b c) := by
  obtain ⟨hsa, hsb, hsc⟩ := sin_sides_pos h
  have hsA := sin_sphericalTriangleAngle_pos h.cycle
  have hsB := sin_sphericalTriangleAngle_pos h.cycle.cycle
  have hsC := sin_sphericalTriangleAngle_pos h
  have hdet_bca : (triangleGramMatrix b c a).det = (triangleGramMatrix a b c).det := by
    rw [det_triangleGramMatrix, det_triangleGramMatrix]; ring
  have hdet_cab : (triangleGramMatrix c a b).det = (triangleGramMatrix a b c).det := by
    rw [det_triangleGramMatrix, det_triangleGramMatrix]; ring
  have hA := sqrt_det_triangleGramMatrix_eq h
  have hB := sqrt_det_triangleGramMatrix_eq h.cycle
  have hC := sqrt_det_triangleGramMatrix_eq h.cycle.cycle
  rw [hdet_bca] at hB
  rw [hdet_cab] at hC
  have hAB : sin (sphericalTriangleAngle b c a) * sin b * sin c =
      sin (sphericalTriangleAngle c a b) * sin c * sin a := hA.symm.trans hB
  have hAC : sin (sphericalTriangleAngle b c a) * sin b * sin c =
      sin (sphericalTriangleAngle a b c) * sin a * sin b := hA.symm.trans hC
  refine ⟨?_, ?_⟩
  · rw [div_eq_div_iff hsA.ne' hsB.ne']
    exact mul_right_cancel₀ hsc.ne' (by linear_combination -hAB)
  · rw [div_eq_div_iff hsA.ne' hsC.ne']
    exact mul_right_cancel₀ hsb.ne' (by linear_combination -hAC)

/-- **Spherical law of sines**: for any linearly independent unit vectors
`A, B, C : Metric.sphere (0 : E) 1` in a real inner product space `E`, the ratios of side sines to
opposite angle sines coincide across all three vertices. -/
theorem spherical_law_of_sines {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C : Metric.sphere (0 : E) 1} (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) :
    Real.sin (angle B.1 C.1) / Real.sin (sphericalAngle B A C) =
      Real.sin (angle C.1 A.1) / Real.sin (sphericalAngle C B A) ∧
    Real.sin (angle B.1 C.1) / Real.sin (sphericalAngle B A C) =
      Real.sin (angle A.1 B.1) / Real.sin (sphericalAngle A C B) := by
  have hs := IsSphericalTriangleSides.of_linearIndependent hli
  have hA := sphericalAngle_eq_sphericalTriangleAngle (linearIndependent_perm3_cycle hli)
  have hB := sphericalAngle_eq_sphericalTriangleAngle
    (linearIndependent_perm3_cycle (linearIndependent_perm3_cycle hli))
  have hC := sphericalAngle_eq_sphericalTriangleAngle hli
  rw [hA, hB, hC]
  exact sin_div_sin_sphericalTriangleAngle hs

/-- On `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, the square root of the side-cosine Gram
determinant of any three unit vectors equals `|EuclideanSpace.tripleProd v₀.1 v₁.1 v₂.1|`. -/
theorem sqrt_det_triangleGramMatrix_eq_abs_tripleProd
    (v₀ v₁ v₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Real.sqrt (triangleGramMatrix (angle v₁.1 v₂.1) (angle v₂.1 v₀.1) (angle v₀.1 v₁.1)).det =
      |EuclideanSpace.tripleProd v₀.1 v₁.1 v₂.1| := by
  have hnorm : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖u.1‖ = 1 :=
    fun u ↦ mem_sphere_zero_iff_norm.mp u.2
  have hinner : ∀ u w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⟪u.1, w.1⟫ = cos (angle u.1 w.1) := fun u w ↦ by
    rw [cos_angle, hnorm u, hnorm w, one_mul, div_one]
  have hsq : (triangleGramMatrix (angle v₁.1 v₂.1) (angle v₂.1 v₀.1) (angle v₀.1 v₁.1)).det =
      EuclideanSpace.tripleProd v₀.1 v₁.1 v₂.1 ^ 2 := by
    rw [det_triangleGramMatrix,
      EuclideanSpace.tripleProd_sq_of_norm_one (hnorm v₀) (hnorm v₁) (hnorm v₂),
      hinner v₁ v₂, hinner v₂ v₀, hinner v₀ v₁]
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- **Square-root Gram determinant identity on the unit sphere**: for linearly independent unit
vectors `v₀, v₁, v₂ : Metric.sphere (0 : E) 1` in a real inner product space `E`,
`√(det G) = sin (sphericalAngle v₁ v₀ v₂) * sin (angle v₂.1 v₀.1) * sin (angle v₀.1 v₁.1)`. -/
theorem sqrt_det_triangleGramMatrix_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v₀ v₁ v₂ : Metric.sphere (0 : E) 1}
    (hli : LinearIndependent ℝ ![v₀.1, v₁.1, v₂.1]) :
    Real.sqrt (triangleGramMatrix (angle v₁.1 v₂.1) (angle v₂.1 v₀.1) (angle v₀.1 v₁.1)).det =
      Real.sin (sphericalAngle v₁ v₀ v₂) * Real.sin (angle v₂.1 v₀.1) *
        Real.sin (angle v₀.1 v₁.1) := by
  rw [sqrt_det_triangleGramMatrix_eq (IsSphericalTriangleSides.of_linearIndependent hli),
    sphericalAngle_eq_sphericalTriangleAngle (linearIndependent_perm3_cycle hli)]

/-! ### 3. Admissible spherical triangle angle triples and polar triangle duality -/

/-- Predicate characterizing triples `(A, B, C)` of real numbers that occur as the interior angles
of a nondegenerate spherical triangle on the unit sphere: each angle lies in `(0, π)`, the angle
sum strictly exceeds `π` (positive spherical excess), and each pair satisfies the colunar bound
`A + B < π + C` (and cyclic permutations). -/
@[expose]
def IsSphericalTriangleAngles (A B C : ℝ) : Prop :=
  0 < A ∧ A < Real.pi ∧ 0 < B ∧ B < Real.pi ∧ 0 < C ∧ C < Real.pi ∧
    Real.pi < A + B + C ∧ A + B < Real.pi + C ∧ B + C < Real.pi + A ∧ C + A < Real.pi + B

/-- Definitional unfolding of `InnerProductGeometry.IsSphericalTriangleAngles`. -/
theorem isSphericalTriangleAngles_def (A B C : ℝ) :
    IsSphericalTriangleAngles A B C =
      (0 < A ∧ A < Real.pi ∧ 0 < B ∧ B < Real.pi ∧ 0 < C ∧ C < Real.pi ∧
        Real.pi < A + B + C ∧ A + B < Real.pi + C ∧ B + C < Real.pi + A ∧
        C + A < Real.pi + B) := rfl

/-- Characterization of `InnerProductGeometry.IsSphericalTriangleAngles`. -/
theorem isSphericalTriangleAngles_iff {A B C : ℝ} :
    IsSphericalTriangleAngles A B C ↔
      0 < A ∧ A < Real.pi ∧ 0 < B ∧ B < Real.pi ∧ 0 < C ∧ C < Real.pi ∧
        Real.pi < A + B + C ∧ A + B < Real.pi + C ∧ B + C < Real.pi + A ∧
        C + A < Real.pi + B := Iff.rfl

/-- Swapping the first two angles preserves `IsSphericalTriangleAngles`. -/
theorem IsSphericalTriangleAngles.symm_ab {A B C : ℝ} (h : IsSphericalTriangleAngles A B C) :
    IsSphericalTriangleAngles B A C := by
  obtain ⟨hA₀, hA₁, hB₀, hB₁, hC₀, hC₁, hsum, hab, hbc, hca⟩ := h
  exact ⟨hB₀, hB₁, hA₀, hA₁, hC₀, hC₁, by linarith, by linarith, by linarith, by linarith⟩

/-- Swapping the last two angles preserves `IsSphericalTriangleAngles`. -/
theorem IsSphericalTriangleAngles.symm_bc {A B C : ℝ} (h : IsSphericalTriangleAngles A B C) :
    IsSphericalTriangleAngles A C B := by
  obtain ⟨hA₀, hA₁, hB₀, hB₁, hC₀, hC₁, hsum, hab, hbc, hca⟩ := h
  exact ⟨hA₀, hA₁, hC₀, hC₁, hB₀, hB₁, by linarith, by linarith, by linarith, by linarith⟩

/-- Cyclic permutation `(A, B, C) ↦ (B, C, A)` preserves `IsSphericalTriangleAngles`. -/
theorem IsSphericalTriangleAngles.cycle {A B C : ℝ} (h : IsSphericalTriangleAngles A B C) :
    IsSphericalTriangleAngles B C A := by
  obtain ⟨hA₀, hA₁, hB₀, hB₁, hC₀, hC₁, hsum, hab, hbc, hca⟩ := h
  exact ⟨hB₀, hB₁, hC₀, hC₁, hA₀, hA₁, by linarith, hbc, hca, hab⟩

/-- **Polar supplement equivalence**: `(A, B, C)` is an admissible spherical angle triple if and
only if `(π - A, π - B, π - C)` is an admissible spherical side triple. -/
theorem isSphericalTriangleAngles_iff_sides {A B C : ℝ} :
    IsSphericalTriangleAngles A B C ↔
      IsSphericalTriangleSides (Real.pi - A) (Real.pi - B) (Real.pi - C) := by
  rw [isSphericalTriangleAngles_iff, isSphericalTriangleSides_iff]
  constructor
  · rintro ⟨hA₀, hA₁, hB₀, hB₁, hC₀, hC₁, hsum, hab, hbc, hca⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  · rintro ⟨ha, hb, hc, hab, hbc, hca, hsum⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

/-- The intrinsic **spherical triangle side** opposite interior angle `A` in a spherical triangle
with interior angles `(A, B, C)` on the unit sphere, given by the dual spherical law of cosines. -/
@[expose]
noncomputable def sphericalTriangleSide (A B C : ℝ) : ℝ :=
  Real.arccos ((Real.cos A + Real.cos B * Real.cos C) / (Real.sin B * Real.sin C))

/-- Definitional unfolding of `InnerProductGeometry.sphericalTriangleSide`. -/
theorem sphericalTriangleSide_def (A B C : ℝ) :
    sphericalTriangleSide A B C =
      Real.arccos ((Real.cos A + Real.cos B * Real.cos C) / (Real.sin B * Real.sin C)) := rfl

/-- Symmetry of `sphericalTriangleSide` in its two adjacent angles `(B, C)`. -/
theorem sphericalTriangleSide_comm (A B C : ℝ) :
    sphericalTriangleSide A C B = sphericalTriangleSide A B C := by
  rw [sphericalTriangleSide_def, sphericalTriangleSide_def, mul_comm (cos C) (cos B),
    mul_comm (sin C) (sin B)]

private lemma dual_cos_quotient_bounds {A B C : ℝ} (h : IsSphericalTriangleAngles A B C) :
    let q := (cos A + cos B * cos C) / (sin B * sin C)
    q = -cos (sphericalTriangleAngle (π - B) (π - C) (π - A)) ∧ -1 < q ∧ q < 1 := by
  intro q
  have hs : IsSphericalTriangleSides (π - B) (π - C) (π - A) :=
    (isSphericalTriangleAngles_iff_sides.mp h).cycle
  have hθ₀ := sphericalTriangleAngle_pos hs
  have hθ₁ := sphericalTriangleAngle_lt_pi hs
  have hcosθ : cos (sphericalTriangleAngle (π - B) (π - C) (π - A)) = -q := by
    rw [cos_sphericalTriangleAngle hs, cos_pi_sub, cos_pi_sub, cos_pi_sub, sin_pi_sub, sin_pi_sub]
    dsimp [q]
    ring
  have hq : q = -cos (sphericalTriangleAngle (π - B) (π - C) (π - A)) := by linarith
  have hc_gt : -1 < cos (sphericalTriangleAngle (π - B) (π - C) (π - A)) := by
    simpa using strictAntiOn_cos ⟨hθ₀.le, hθ₁.le⟩ ⟨pi_pos.le, le_rfl⟩ hθ₁
  have hc_lt : cos (sphericalTriangleAngle (π - B) (π - C) (π - A)) < 1 := by
    simpa using strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hθ₀.le, hθ₁.le⟩ hθ₀
  exact ⟨hq, by linarith, by linarith⟩

/-- Every geodesic side determined by an admissible spherical angle triple is strictly positive. -/
theorem sphericalTriangleSide_pos {A B C : ℝ} (h : IsSphericalTriangleAngles A B C) :
    0 < sphericalTriangleSide A B C :=
  arccos_pos.mpr (dual_cos_quotient_bounds h).2.2

/-- Every geodesic side determined by an admissible spherical angle triple is strictly less than
`π`. -/
theorem sphericalTriangleSide_lt_pi {A B C : ℝ} (h : IsSphericalTriangleAngles A B C) :
    sphericalTriangleSide A B C < Real.pi :=
  arccos_lt_pi.mpr (dual_cos_quotient_bounds h).2.1

/-- **Dual spherical law of cosines** for `sphericalTriangleSide`. -/
theorem cos_sphericalTriangleSide {A B C : ℝ} (h : IsSphericalTriangleAngles A B C) :
    Real.cos (sphericalTriangleSide A B C) =
      (Real.cos A + Real.cos B * Real.cos C) / (Real.sin B * Real.sin C) := by
  obtain ⟨_, h1, h2⟩ := dual_cos_quotient_bounds h
  exact cos_arccos h1.le h2.le

/-- **Polar supplement formula** expressing `sphericalTriangleSide A B C` as the supplement of the
opposite angle of the polar side triple `(π - B, π - C, π - A)`. -/
theorem sphericalTriangleSide_eq_pi_sub {A B C : ℝ} (h : IsSphericalTriangleAngles A B C) :
    sphericalTriangleSide A B C =
      Real.pi - sphericalTriangleAngle (Real.pi - B) (Real.pi - C) (Real.pi - A) := by
  have hs : IsSphericalTriangleSides (π - B) (π - C) (π - A) :=
    (isSphericalTriangleAngles_iff_sides.mp h).cycle
  have hθ₀ := sphericalTriangleAngle_pos hs
  have hθ₁ := sphericalTriangleAngle_lt_pi hs
  obtain ⟨hq, _, _⟩ := dual_cos_quotient_bounds h
  refine injOn_cos ⟨(sphericalTriangleSide_pos h).le, (sphericalTriangleSide_lt_pi h).le⟩
    ⟨by linarith, by linarith⟩ ?_
  rw [cos_sphericalTriangleSide h, cos_pi_sub, hq]

/-- On the unit sphere `Metric.sphere (0 : E) 1` of any real inner product space `E`, the geodesic
side length `angle v₁.1 v₂.1` of a linearly independent vertex triple `(v₀, v₁, v₂)` equals
`sphericalTriangleSide` applied to the three intrinsic spherical angles. -/
theorem angle_eq_sphericalTriangleSide {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v₀ v₁ v₂ : Metric.sphere (0 : E) 1} (hli : LinearIndependent ℝ ![v₀.1, v₁.1, v₂.1]) :
    angle v₁.1 v₂.1 =
      sphericalTriangleSide (sphericalAngle v₁ v₀ v₂) (sphericalAngle v₂ v₁ v₀)
        (sphericalAngle v₀ v₂ v₁) := by
  have hsB : 0 < sin (sphericalAngle v₂ v₁ v₀) :=
    sin_sphericalAngle_pos_of_linearIndependent (linearIndependent_perm3_cycle hli)
  have hsC : 0 < sin (sphericalAngle v₀ v₂ v₁) :=
    sin_sphericalAngle_pos_of_linearIndependent
      (linearIndependent_perm3_cycle (linearIndependent_perm3_cycle hli))
  have hlaw := (spherical_law_of_cosines v₀.1 v₁.1 v₂.1
    (mem_sphere_zero_iff_norm.mp v₀.2) (mem_sphere_zero_iff_norm.mp v₁.2)
    (mem_sphere_zero_iff_norm.mp v₂.2) hli
    (angle v₁.1 v₂.1) (angle v₀.1 v₂.1) (angle v₀.1 v₁.1)
    (sphericalAngle v₁ v₀ v₂) (sphericalAngle v₂ v₁ v₀) (sphericalAngle v₀ v₂ v₁)
    rfl rfl rfl (sphericalAngle_def v₁ v₀ v₂)
    (by rw [sphericalAngle_comm, sphericalAngle_def])
    (sphericalAngle_def v₀ v₂ v₁)).2.2.2.1
  have hquot : (cos (sphericalAngle v₁ v₀ v₂) +
      cos (sphericalAngle v₂ v₁ v₀) * cos (sphericalAngle v₀ v₂ v₁)) /
      (sin (sphericalAngle v₂ v₁ v₀) * sin (sphericalAngle v₀ v₂ v₁)) =
      cos (angle v₁.1 v₂.1) := by
    rw [div_eq_iff (mul_pos hsB hsC).ne']
    linarith
  rw [sphericalTriangleSide_def, hquot, arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)]

private lemma linearIndependent_neg_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v w : E} (h : LinearIndependent ℝ ![u, v, w]) : LinearIndependent ℝ ![-u, v, w] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg i
  have hg' : ∑ j : Fin 3, (![-g 0, g 1, g 2] j) • (![u, v, w] j) = 0 := by
    simpa [Fin.sum_univ_three, neg_smul, smul_neg] using hg
  fin_cases i
  · exact neg_eq_zero.mp (h _ hg' 0)
  · exact h _ hg' 1
  · exact h _ hg' 2

private lemma sum_sphericalTriangleAngle_lt_pi_add {a b c : ℝ}
    (h : IsSphericalTriangleSides a b c) :
    sphericalTriangleAngle c a b + sphericalTriangleAngle a b c <
      π + sphericalTriangleAngle b c a := by
  obtain ⟨v₀, v₁, v₂, _, hli, ha, hb, hc⟩ := h.exists_sphere_triangle
  have hA : sphericalAngle v₁ v₀ v₂ = sphericalTriangleAngle b c a := by
    rw [sphericalAngle_eq_sphericalTriangleAngle (linearIndependent_perm3_cycle hli), ha, hb, hc]
  have hB : sphericalAngle v₂ v₁ v₀ = sphericalTriangleAngle c a b := by
    rw [sphericalAngle_eq_sphericalTriangleAngle
      (linearIndependent_perm3_cycle (linearIndependent_perm3_cycle hli)), ha, hb, hc]
  have hC : sphericalAngle v₀ v₂ v₁ = sphericalTriangleAngle a b c := by
    rw [sphericalAngle_eq_sphericalTriangleAngle hli, ha, hb, hc]
  have hli_neg : LinearIndependent ℝ ![(-v₀).1, v₁.1, v₂.1] := linearIndependent_neg_zero hli
  have hexcess := sphericalExcess_pos hli_neg
  have hang0 : sphericalAngle v₁ (-v₀) v₂ = sphericalAngle v₁ v₀ v₂ := by
    simp [sphericalAngle_def, neg_smul, smul_neg]
  have hang1 : sphericalAngle v₂ v₁ (-v₀) = π - sphericalAngle v₂ v₁ v₀ := by
    rw [sphericalAngle_def, sphericalAngle_def]
    have heq : (-v₀).1 - ⟪v₁.1, (-v₀).1⟫ • v₁.1 = -(v₀.1 - ⟪v₁.1, v₀.1⟫ • v₁.1) := by
      simp [sub_eq_add_neg, add_comm]
    rw [heq, angle_neg_right]
  have hang2 : sphericalAngle (-v₀) v₂ v₁ = π - sphericalAngle v₀ v₂ v₁ := by
    rw [sphericalAngle_def, sphericalAngle_def]
    have heq : (-v₀).1 - ⟪v₂.1, (-v₀).1⟫ • v₂.1 = -(v₀.1 - ⟪v₂.1, v₀.1⟫ • v₂.1) := by
      simp [sub_eq_add_neg, add_comm]
    rw [heq, angle_neg_left]
  rw [sphericalExcess_def, hang0, hang1, hang2, hA, hB, hC] at hexcess
  linarith

/-- Every admissible spherical side triple `(a, b, c)` determines an admissible spherical angle
triple `(sphericalTriangleAngle b c a, sphericalTriangleAngle c a b, sphericalTriangleAngle a b c)`.
-/
theorem IsSphericalTriangleSides.angles {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    IsSphericalTriangleAngles (sphericalTriangleAngle b c a) (sphericalTriangleAngle c a b)
      (sphericalTriangleAngle a b c) := by
  obtain ⟨v₀, v₁, v₂, _, hli, ha, hb, hc⟩ := h.exists_sphere_triangle
  have hA : sphericalAngle v₁ v₀ v₂ = sphericalTriangleAngle b c a := by
    rw [sphericalAngle_eq_sphericalTriangleAngle (linearIndependent_perm3_cycle hli), ha, hb, hc]
  have hB : sphericalAngle v₂ v₁ v₀ = sphericalTriangleAngle c a b := by
    rw [sphericalAngle_eq_sphericalTriangleAngle
      (linearIndependent_perm3_cycle (linearIndependent_perm3_cycle hli)), ha, hb, hc]
  have hC : sphericalAngle v₀ v₂ v₁ = sphericalTriangleAngle a b c := by
    rw [sphericalAngle_eq_sphericalTriangleAngle hli, ha, hb, hc]
  have hexcess := sphericalExcess_pos hli
  rw [sphericalExcess_def, hA, hB, hC] at hexcess
  exact ⟨sphericalTriangleAngle_pos h.cycle, sphericalTriangleAngle_lt_pi h.cycle,
    sphericalTriangleAngle_pos h.cycle.cycle, sphericalTriangleAngle_lt_pi h.cycle.cycle,
    sphericalTriangleAngle_pos h, sphericalTriangleAngle_lt_pi h,
    by linarith,
    sum_sphericalTriangleAngle_lt_pi_add h.cycle.cycle,
    sum_sphericalTriangleAngle_lt_pi_add h,
    sum_sphericalTriangleAngle_lt_pi_add h.cycle⟩

/-- **Left-inverse law of spherical side-angle duality**: applying `sphericalTriangleSide` to the
three interior angles of an admissible side triple `(a, b, c)` recovers all three sides `(a, b, c)`.
-/
theorem sphericalTriangleSide_of_isSphericalTriangleSides {a b c : ℝ}
    (h : IsSphericalTriangleSides a b c) :
    sphericalTriangleSide (sphericalTriangleAngle b c a) (sphericalTriangleAngle c a b)
      (sphericalTriangleAngle a b c) = a ∧
    sphericalTriangleSide (sphericalTriangleAngle c a b) (sphericalTriangleAngle a b c)
      (sphericalTriangleAngle b c a) = b ∧
    sphericalTriangleSide (sphericalTriangleAngle a b c) (sphericalTriangleAngle b c a)
      (sphericalTriangleAngle c a b) = c := by
  have hrec : ∀ {x y z : ℝ}, IsSphericalTriangleSides x y z →
      sphericalTriangleSide (sphericalTriangleAngle y z x) (sphericalTriangleAngle z x y)
        (sphericalTriangleAngle x y z) = x := by
    intro x y z hxyz
    obtain ⟨v₀, v₁, v₂, _, hli, hx, hy, hz⟩ := hxyz.exists_sphere_triangle
    have hA : sphericalAngle v₁ v₀ v₂ = sphericalTriangleAngle y z x := by
      rw [sphericalAngle_eq_sphericalTriangleAngle (linearIndependent_perm3_cycle hli), hx, hy, hz]
    have hB : sphericalAngle v₂ v₁ v₀ = sphericalTriangleAngle z x y := by
      rw [sphericalAngle_eq_sphericalTriangleAngle
        (linearIndependent_perm3_cycle (linearIndependent_perm3_cycle hli)), hx, hy, hz]
    have hC : sphericalAngle v₀ v₂ v₁ = sphericalTriangleAngle x y z := by
      rw [sphericalAngle_eq_sphericalTriangleAngle hli, hx, hy, hz]
    have hside := angle_eq_sphericalTriangleSide hli
    rw [hx, hA, hB, hC] at hside
    exact hside.symm
  exact ⟨hrec h, hrec h.cycle, hrec h.cycle.cycle⟩

/-- Every admissible spherical angle triple `(A, B, C)` determines an admissible spherical side
triple `(sphericalTriangleSide A B C, sphericalTriangleSide B C A, sphericalTriangleSide C A B)`.
-/
theorem IsSphericalTriangleAngles.sides {A B C : ℝ} (h : IsSphericalTriangleAngles A B C) :
    IsSphericalTriangleSides (sphericalTriangleSide A B C) (sphericalTriangleSide B C A)
      (sphericalTriangleSide C A B) := by
  have hs' : IsSphericalTriangleSides (π - A) (π - B) (π - C) :=
    isSphericalTriangleAngles_iff_sides.mp h
  rw [sphericalTriangleSide_eq_pi_sub h, sphericalTriangleSide_eq_pi_sub h.cycle,
    sphericalTriangleSide_eq_pi_sub h.cycle.cycle]
  exact isSphericalTriangleAngles_iff_sides.mp hs'.angles

/-- **Right-inverse law of spherical side-angle duality**: the interior angles of the spherical
triangle with side lengths `(sphericalTriangleSide A B C, sphericalTriangleSide B C A,
sphericalTriangleSide C A B)` recover `(A, B, C)`. -/
theorem sphericalTriangleAngle_of_isSphericalTriangleAngles {A B C : ℝ}
    (h : IsSphericalTriangleAngles A B C) :
    sphericalTriangleAngle (sphericalTriangleSide B C A) (sphericalTriangleSide C A B)
      (sphericalTriangleSide A B C) = A ∧
    sphericalTriangleAngle (sphericalTriangleSide C A B) (sphericalTriangleSide A B C)
      (sphericalTriangleSide B C A) = B ∧
    sphericalTriangleAngle (sphericalTriangleSide A B C) (sphericalTriangleSide B C A)
      (sphericalTriangleSide C A B) = C := by
  have hrec : ∀ {X Y Z : ℝ}, IsSphericalTriangleAngles X Y Z →
      sphericalTriangleAngle (sphericalTriangleSide Y Z X) (sphericalTriangleSide Z X Y)
        (sphericalTriangleSide X Y Z) = X := by
    intro X Y Z hXYZ
    have hs' : IsSphericalTriangleSides (π - X) (π - Y) (π - Z) :=
      isSphericalTriangleAngles_iff_sides.mp hXYZ
    have h1 := (sphericalTriangleSide_of_isSphericalTriangleSides hs').1
    rw [sphericalTriangleSide_eq_pi_sub hs'.angles] at h1
    rw [sphericalTriangleSide_eq_pi_sub hXYZ.cycle,
      sphericalTriangleSide_eq_pi_sub hXYZ.cycle.cycle,
      sphericalTriangleSide_eq_pi_sub hXYZ]
    linarith
  exact ⟨hrec h, hrec h.cycle, hrec h.cycle.cycle⟩

/-- **Necessary and sufficient interior-angle characterization of spherical triangles on $S^2$.** -/
theorem isSphericalTriangleAngles_iff_exists_sphere_triangle {A B C : ℝ} :
    IsSphericalTriangleAngles A B C ↔
      ∃ v₀ v₁ v₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        LinearIndependent ℝ ![v₀.1, v₁.1, v₂.1] ∧
        sphericalAngle v₁ v₀ v₂ = A ∧
        sphericalAngle v₂ v₁ v₀ = B ∧
        sphericalAngle v₀ v₂ v₁ = C := by
  constructor
  · intro h
    obtain ⟨v₀, v₁, v₂, _, hli, ha, hb, hc⟩ := h.sides.exists_sphere_triangle
    obtain ⟨hA, hB, hC⟩ := sphericalTriangleAngle_of_isSphericalTriangleAngles h
    refine ⟨v₀, v₁, v₂, hli, ?_, ?_, ?_⟩
    · rw [sphericalAngle_eq_sphericalTriangleAngle (linearIndependent_perm3_cycle hli),
        ha, hb, hc, hA]
    · rw [sphericalAngle_eq_sphericalTriangleAngle
        (linearIndependent_perm3_cycle (linearIndependent_perm3_cycle hli)), ha, hb, hc, hB]
    · rw [sphericalAngle_eq_sphericalTriangleAngle hli, ha, hb, hc, hC]
  · rintro ⟨v₀, v₁, v₂, hli, rfl, rfl, rfl⟩
    have hs := IsSphericalTriangleSides.of_linearIndependent hli
    rw [sphericalAngle_eq_sphericalTriangleAngle (linearIndependent_perm3_cycle hli),
      sphericalAngle_eq_sphericalTriangleAngle
        (linearIndependent_perm3_cycle (linearIndependent_perm3_cycle hli)),
      sphericalAngle_eq_sphericalTriangleAngle hli]
    exact hs.angles

/-- The set of admissible spherical triangle side triples in `ℝ × ℝ × ℝ` is open. -/
theorem isOpen_isSphericalTriangleSides :
    IsOpen {p : ℝ × ℝ × ℝ | IsSphericalTriangleSides p.1 p.2.1 p.2.2} := by
  have hp1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
  have hp2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hp3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
  simp only [isSphericalTriangleSides_iff, Set.ofPred_and]
  exact (isOpen_lt continuous_const hp1).inter
    ((isOpen_lt continuous_const hp2).inter
      ((isOpen_lt continuous_const hp3).inter
        ((isOpen_lt hp3 (hp1.add hp2)).inter
          ((isOpen_lt hp1 (hp2.add hp3)).inter
            ((isOpen_lt hp2 (hp3.add hp1)).inter
              (isOpen_lt ((hp1.add hp2).add hp3) continuous_const))))))

/-- The set of admissible spherical triangle angle triples in `ℝ × ℝ × ℝ` is open. -/
theorem isOpen_isSphericalTriangleAngles :
    IsOpen {p : ℝ × ℝ × ℝ | IsSphericalTriangleAngles p.1 p.2.1 p.2.2} := by
  have hp1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
  have hp2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hp3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
  simp only [isSphericalTriangleAngles_iff, Set.ofPred_and]
  exact (isOpen_lt continuous_const hp1).inter
    ((isOpen_lt hp1 continuous_const).inter
      ((isOpen_lt continuous_const hp2).inter
        ((isOpen_lt hp2 continuous_const).inter
          ((isOpen_lt continuous_const hp3).inter
            ((isOpen_lt hp3 continuous_const).inter
              ((isOpen_lt continuous_const ((hp1.add hp2).add hp3)).inter
                ((isOpen_lt (hp1.add hp2) (continuous_const.add hp3)).inter
                  ((isOpen_lt (hp2.add hp3) (continuous_const.add hp1)).inter
                    (isOpen_lt (hp3.add hp1) (continuous_const.add hp2))))))))))

/-! ### 4. Opposite-parameter derivatives and spherical triangle Wigner reciprocity -/

private lemma ne_neg_one_and_ne_one_of_eq_cos {q θ : ℝ} (hq : q = cos θ) (hsin : 0 < sin θ) :
    q ≠ -1 ∧ q ≠ 1 ∧ √(1 - q ^ 2) = sin θ := by
  have hsq := sin_sq_add_cos_sq θ
  refine ⟨fun h ↦ by rw [← hq, h] at hsq; nlinarith [hsin],
    fun h ↦ by rw [← hq, h] at hsq; nlinarith [hsin], ?_⟩
  rw [hq, show 1 - cos θ ^ 2 = sin θ ^ 2 by linarith, Real.sqrt_sq hsin.le]

/-- **Opposite-side derivative (`HasDerivAt`) of a spherical triangle angle**: holding adjacent
sides `b, c` fixed, the derivative of `x ↦ sphericalTriangleAngle b c x` at `a` equals
`sin a / (sin (sphericalTriangleAngle b c a) * sin b * sin c)`. -/
theorem hasDerivAt_sphericalTriangleAngle_opp {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    HasDerivAt (fun x ↦ sphericalTriangleAngle b c x)
      (Real.sin a / (Real.sin (sphericalTriangleAngle b c a) * Real.sin b * Real.sin c)) a := by
  obtain ⟨_, hsb, hsc⟩ := sin_sides_pos h
  have hsbc : sin b * sin c ≠ 0 := (mul_pos hsb hsc).ne'
  have hsA : 0 < sin (sphericalTriangleAngle b c a) := sin_sphericalTriangleAngle_pos h.cycle
  obtain ⟨hq_m1, hq_p1, hsqrt⟩ :=
    ne_neg_one_and_ne_one_of_eq_cos (cos_sphericalTriangleAngle h.cycle).symm hsA
  have hq : HasDerivAt (fun x ↦ (cos x - cos b * cos c) / (sin b * sin c))
      (-sin a / (sin b * sin c)) a :=
    ((hasDerivAt_cos a).sub_const (cos b * cos c)).div_const (sin b * sin c)
  have hcomp := (Real.hasDerivAt_arccos hq_m1 hq_p1).comp a hq
  simp only [Function.comp_def, ← sphericalTriangleAngle_def] at hcomp
  refine hcomp.congr_deriv ?_
  rw [hsqrt]
  field_simp [hsA.ne', hsbc]

/-- **Opposite-side `deriv` formula** for `x ↦ sphericalTriangleAngle b c x` at `a`. -/
theorem deriv_sphericalTriangleAngle_opp {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    deriv (fun x ↦ sphericalTriangleAngle b c x) a =
      Real.sin a / (Real.sin (sphericalTriangleAngle b c a) * Real.sin b * Real.sin c) :=
  (hasDerivAt_sphericalTriangleAngle_opp h).deriv

/-- **Opposite-angle derivative (`HasDerivAt`) of a spherical triangle side**: holding adjacent
angles `B, C` fixed, the derivative of `x ↦ sphericalTriangleSide x B C` at `A` equals
`sin A / (sin (sphericalTriangleSide A B C) * sin B * sin C)`. -/
theorem hasDerivAt_sphericalTriangleSide_opp {A B C : ℝ} (h : IsSphericalTriangleAngles A B C) :
    HasDerivAt (fun x ↦ sphericalTriangleSide x B C)
      (Real.sin A / (Real.sin (sphericalTriangleSide A B C) * Real.sin B * Real.sin C)) A := by
  have hsB : 0 < sin B := sin_pos_of_pos_of_lt_pi h.2.2.1 h.2.2.2.1
  have hsC : 0 < sin C := sin_pos_of_pos_of_lt_pi h.2.2.2.2.1 h.2.2.2.2.2.1
  have hsBC : sin B * sin C ≠ 0 := (mul_pos hsB hsC).ne'
  have hsa : 0 < sin (sphericalTriangleSide A B C) :=
    sin_pos_of_pos_of_lt_pi (sphericalTriangleSide_pos h) (sphericalTriangleSide_lt_pi h)
  obtain ⟨hq_m1, hq_p1, hsqrt⟩ :=
    ne_neg_one_and_ne_one_of_eq_cos (cos_sphericalTriangleSide h).symm hsa
  have hq : HasDerivAt (fun x ↦ (cos x + cos B * cos C) / (sin B * sin C))
      (-sin A / (sin B * sin C)) A :=
    ((hasDerivAt_cos A).add_const (cos B * cos C)).div_const (sin B * sin C)
  have hcomp := (Real.hasDerivAt_arccos hq_m1 hq_p1).comp A hq
  simp only [Function.comp_def, ← sphericalTriangleSide_def] at hcomp
  refine hcomp.congr_deriv ?_
  rw [hsqrt]
  field_simp [hsa.ne', hsBC]

/-- **Opposite-angle `deriv` formula** for `x ↦ sphericalTriangleSide x B C` at `A`. -/
theorem deriv_sphericalTriangleSide_opp {A B C : ℝ} (h : IsSphericalTriangleAngles A B C) :
    deriv (fun x ↦ sphericalTriangleSide x B C) A =
      Real.sin A / (Real.sin (sphericalTriangleSide A B C) * Real.sin B * Real.sin C) :=
  (hasDerivAt_sphericalTriangleSide_opp h).deriv

/-- **Wigner reciprocity (`HasDerivAt`) for spherical triangles**: for any admissible side triple
`(a, b, c)` with opposite interior angles `(A, B, C)`, both the Wigner derivative
`∂A / ∂a` (fixing `b, c`) and the inverse Wigner derivative `∂a / ∂A` (fixing `B, C`) equal
`sin a / √(det (triangleGramMatrix a b c))`. -/
theorem hasDerivAt_sphericalTriangle_wigner_reciprocity {a b c : ℝ}
    (h : IsSphericalTriangleSides a b c) :
    let A := sphericalTriangleAngle b c a
    let B := sphericalTriangleAngle c a b
    let C := sphericalTriangleAngle a b c
    HasDerivAt (fun x ↦ sphericalTriangleAngle b c x)
      (Real.sin a / Real.sqrt (triangleGramMatrix a b c).det) a ∧
    HasDerivAt (fun x ↦ sphericalTriangleSide x B C)
      (Real.sin a / Real.sqrt (triangleGramMatrix a b c).det) A := by
  intro A B C
  obtain ⟨hsa, hsb, hsc⟩ := sin_sides_pos h
  have hsA : 0 < sin A := sin_sphericalTriangleAngle_pos h.cycle
  have hsB : 0 < sin B := sin_sphericalTriangleAngle_pos h.cycle.cycle
  have hsC : 0 < sin C := sin_sphericalTriangleAngle_pos h
  have hsqrt := sqrt_det_triangleGramMatrix_eq h
  obtain ⟨hlawB, hlawC⟩ := sin_div_sin_sphericalTriangleAngle h
  have hAB : sin a * sin B = sin b * sin A := (div_eq_div_iff hsA.ne' hsB.ne').mp hlawB
  have hAC : sin a * sin C = sin c * sin A := (div_eq_div_iff hsA.ne' hsC.ne').mp hlawC
  refine ⟨?_, ?_⟩
  · refine (hasDerivAt_sphericalTriangleAngle_opp h).congr_deriv ?_
    rw [hsqrt]
  · refine (hasDerivAt_sphericalTriangleSide_opp h.angles).congr_deriv ?_
    rw [(sphericalTriangleSide_of_isSphericalTriangleSides h).1, hsqrt]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc sin A * (sin A * sin b * sin c)
        = (sin b * sin A) * (sin c * sin A) := by ring
      _ = (sin a * sin B) * (sin a * sin C) := by rw [← hAB, ← hAC]
      _ = sin a * (sin a * sin B * sin C) := by ring

/-- **Wigner reciprocity (`deriv`) for spherical triangles**: both `deriv (fun x ↦
sphericalTriangleAngle b c x) a` and `deriv (fun x ↦ sphericalTriangleSide x B C) A` equal
`sin a / √(det (triangleGramMatrix a b c))`. -/
theorem deriv_sphericalTriangle_wigner_reciprocity {a b c : ℝ}
    (h : IsSphericalTriangleSides a b c) :
    let A := sphericalTriangleAngle b c a
    let B := sphericalTriangleAngle c a b
    let C := sphericalTriangleAngle a b c
    deriv (fun x ↦ sphericalTriangleAngle b c x) a =
      Real.sin a / Real.sqrt (triangleGramMatrix a b c).det ∧
    deriv (fun x ↦ sphericalTriangleSide x B C) A =
      Real.sin a / Real.sqrt (triangleGramMatrix a b c).det := by
  obtain ⟨h1, h2⟩ := hasDerivAt_sphericalTriangle_wigner_reciprocity h
  exact ⟨h1.deriv, h2.deriv⟩

/-! ### 5. Special values and boundary sharpness -/

/-- The right-angled octant triple `(π / 2, π / 2, π / 2)` satisfies
`IsSphericalTriangleAngles`. -/
theorem isSphericalTriangleAngles_pi_div_two :
    IsSphericalTriangleAngles (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) := by
  rw [isSphericalTriangleAngles_iff]
  refine ⟨by positivity, ?_, by positivity, ?_, by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [pi_pos]

@[simp, grind =]
theorem sphericalTriangleSide_pi_div_two :
    sphericalTriangleSide (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) = Real.pi / 2 := by
  rw [sphericalTriangleSide_def, cos_pi_div_two, sin_pi_div_two]
  norm_num

/-- `(π / 3, π / 3, π / 3)` (whose sum equals `π`, having zero spherical excess) fails
`IsSphericalTriangleAngles`, in contrast to `isSphericalTriangleSides_pi_div_three`. -/
theorem not_isSphericalTriangleAngles_pi_div_three :
    ¬ IsSphericalTriangleAngles (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
  rw [isSphericalTriangleAngles_iff]
  rintro ⟨_, _, _, _, _, _, hsum, _, _, _⟩
  linarith

end InnerProductGeometry
