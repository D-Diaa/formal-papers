module

public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Point Cayley–Menger Matrices, Squared-Distance Loci, and Euclidean Trilateration

This module develops the metric and Euclidean affine theory of bordered Cayley–Menger matrices on
arbitrary point tuples, augmented squared-distance Cayley–Menger matrices and multivariate locus
polynomials, constant-offset determinant shifts, canonical squared-distance offset decompositions
relative to spanning simplices, exact algebraic squared-distance locus characterizations, and
Euclidean trilateration uniqueness, together with planar and three-dimensional non-vacuity and
sharpness witnesses.

## Main declarations

- `Affine.Simplex.cayleyMengerPointMatrix`, `Affine.Simplex.cayleyMengerPointMatrix_simplex`,
  `Affine.Simplex.det_cayleyMengerPointMatrix_eq_gram`,
  `Affine.Simplex.det_cayleyMengerPointMatrix_ne_zero_iff_affineIndependent`,
  `Affine.Simplex.det_cayleyMengerPointMatrix_eq_zero_of_finrank_lt`.
- `Affine.Simplex.cayleyMengerDistanceMatrix`, `Affine.Simplex.cayleyMengerDetWithDistances`,
  `Affine.Simplex.cayleyMengerMvPolyMatrix`, `Affine.Simplex.cayleyMengerMvPoly`,
  `Affine.Simplex.eval_cayleyMengerMvPoly`,
  `Affine.Simplex.cayleyMengerDistanceMatrix_dist_eq_pointMatrix`.
- `Affine.Simplex.cayleyMengerDetWithDistances_dist_eq_zero`,
  `Affine.Simplex.cayleyMengerDetWithDistances_add_const`,
  `Affine.Simplex.finiteDimensional_of_affineSpan_eq_top`,
  `Affine.Simplex.finrank_eq_of_affineSpan_eq_top`,
  `Affine.Simplex.affineSpan_eq_top_of_finrank_eq`,
  `Affine.Simplex.existsUnique_eq_dist_sq_add_const`,
  `Affine.Simplex.existsUnique_eq_dist_sq_add_const_of_finrank_eq`,
  `Affine.Simplex.distSqOffset`.
- `Affine.Simplex.cayleyMengerDetWithDistances_eq_neg_two_mul`,
  `Affine.Simplex.cayleyMengerDetWithDistances_eq_zero_iff`,
  `Affine.Simplex.existsUnique_eq_dist_sq_of_cayleyMengerDetWithDistances_eq_zero`,
  `Affine.Simplex.eq_of_dist_eq_of_spanning`, `Affine.Simplex.eq_of_dist_eq_of_finrank_eq`.
- `Affine.Simplex.cayleyMengerDet_stdEuclideanSimplex`,
  `Affine.Simplex.stdEuclideanSimplex_two_realizable_det_eq_zero`,
  `Affine.Simplex.stdEuclideanSimplex_two_offset_det_eq_eight`,
  `Affine.Simplex.stdEuclideanSimplex_three_realizable_det_eq_zero`,
  `Affine.Simplex.stdEuclideanSimplex_three_offset_det_eq_neg_sixteen`,
  `Affine.Simplex.exists_simplex_realizable_det_ne_zero_of_not_spanning`,
  `Affine.Simplex.exists_collinear_points_two_det_eq_zero_not_realizable`.
-/

open scoped Matrix RealInnerProductSpace

public section

namespace Affine.Simplex

/-! ### 1. Bordered Cayley–Menger matrices for arbitrary point tuples -/

section PointMatrixMetric

variable {P P₂ : Type*} [MetricSpace P] [MetricSpace P₂]

/-- The bordered `(m + 1) × (m + 1)` Cayley–Menger matrix of an arbitrary `m`-tuple of points
`pts : Fin m → P` in a metric space, with squared inter-point distances `dist (pts i) (pts j) ^ 2`
on the leading `m × m` block, `1` along the bordering row and column, and `0` in the bottom-right
corner. -/
@[expose] noncomputable def cayleyMengerPointMatrix {m : ℕ} (pts : Fin m → P) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases 0 (fun _ ↦ 1) j)
      (fun i' ↦ Fin.lastCases 1 (fun j' ↦ dist (pts i') (pts j') ^ 2) j)
      i

/-- Definitional unfolding of `Affine.Simplex.cayleyMengerPointMatrix`. -/
theorem cayleyMengerPointMatrix_def {m : ℕ} (pts : Fin m → P) :
    cayleyMengerPointMatrix pts =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases 0 (fun _ ↦ 1) j)
          (fun i' ↦ Fin.lastCases 1 (fun j' ↦ dist (pts i') (pts j') ^ 2) j)
          i := rfl

@[simp, grind =]
theorem cayleyMengerPointMatrix_castSucc_castSucc {m : ℕ} (pts : Fin m → P) (i j : Fin m) :
    cayleyMengerPointMatrix pts i.castSucc j.castSucc = dist (pts i) (pts j) ^ 2 := by
  simp [cayleyMengerPointMatrix]

@[simp, grind =]
theorem cayleyMengerPointMatrix_castSucc_last {m : ℕ} (pts : Fin m → P) (i : Fin m) :
    cayleyMengerPointMatrix pts i.castSucc (Fin.last m) = 1 := by
  simp [cayleyMengerPointMatrix]

@[simp, grind =]
theorem cayleyMengerPointMatrix_last_castSucc {m : ℕ} (pts : Fin m → P) (j : Fin m) :
    cayleyMengerPointMatrix pts (Fin.last m) j.castSucc = 1 := by
  simp [cayleyMengerPointMatrix]

@[simp, grind =]
theorem cayleyMengerPointMatrix_last_last {m : ℕ} (pts : Fin m → P) :
    cayleyMengerPointMatrix pts (Fin.last m) (Fin.last m) = 0 := by
  simp [cayleyMengerPointMatrix]

/-- Every diagonal point entry of `cayleyMengerPointMatrix` vanishes. -/
@[grind =]
theorem cayleyMengerPointMatrix_castSucc_self {m : ℕ} (pts : Fin m → P) (i : Fin m) :
    cayleyMengerPointMatrix pts i.castSucc i.castSucc = 0 := by
  simp

/-- The point-tuple Cayley–Menger matrix of any tuple in a metric space is symmetric. -/
theorem isSymm_cayleyMengerPointMatrix {m : ℕ} (pts : Fin m → P) :
    (cayleyMengerPointMatrix pts).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simp [dist_comm]

/-- Metric isometries preserve `cayleyMengerPointMatrix`. -/
theorem cayleyMengerPointMatrix_comp_isometry {m : ℕ} (pts : Fin m → P) {f : P → P₂}
    (hf : Isometry f) :
    cayleyMengerPointMatrix (f ∘ pts) = cayleyMengerPointMatrix pts := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simp [hf.dist_eq]

end PointMatrixMetric

section PointMatrixEuclidean

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable {V₂ P₂ : Type*}
variable [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

/-- Affine isometries preserve `cayleyMengerPointMatrix`. -/
@[simp]
theorem cayleyMengerPointMatrix_comp_affineIsometry {m : ℕ} (pts : Fin m → P)
    (f : P →ᵃⁱ[ℝ] P₂) :
    cayleyMengerPointMatrix (f ∘ pts) = cayleyMengerPointMatrix pts :=
  cayleyMengerPointMatrix_comp_isometry pts f.isometry

/-- On the vertex tuple `s.points` of an `n`-simplex `s`, `cayleyMengerPointMatrix` agrees with
`s.cayleyMengerMatrix`. -/
@[simp, grind =]
theorem cayleyMengerPointMatrix_simplex {n : ℕ} (s : Affine.Simplex ℝ P n) :
    cayleyMengerPointMatrix s.points = s.cayleyMengerMatrix := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

/-- On the vertex tuple `s.points` of an `n`-simplex `s`, the determinant of
`cayleyMengerPointMatrix s.points` equals `s.cayleyMengerDet`. -/
@[grind =]
theorem det_cayleyMengerPointMatrix_simplex {n : ℕ} (s : Affine.Simplex ℝ P n) :
    (cayleyMengerPointMatrix s.points).det = s.cayleyMengerDet := by
  rw [cayleyMengerPointMatrix_simplex, cayleyMengerDet_def]

/-- Equivalence splitting `Fin (k + 2)` into the two boundary indices `{0, last}` and the `k`
interior point indices `{1, ..., k}`. -/
private def splitPointBoundaryEquiv (k : ℕ) : Fin 2 ⊕ Fin k ≃ Fin (k + 2) where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => Fin.last (k + 1)
    | Sum.inr i => i.succ.castSucc
  invFun :=
    Fin.lastCases (Sum.inl 1) (Fin.cases (Sum.inl 0) (fun i ↦ Sum.inr i))
  left_inv x := by
    rcases x with a | i
    · fin_cases a
      · change Fin.lastCases (Sum.inl 1) (Fin.cases (Sum.inl 0) Sum.inr)
          (Fin.castSucc (0 : Fin (k + 1))) = Sum.inl 0
        rw [Fin.lastCases_castSucc, Fin.cases_zero]
      · simp
    · dsimp only
      rw [Fin.lastCases_castSucc, Fin.cases_succ]
  right_inv x := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · dsimp only
        rw [Fin.lastCases_castSucc, Fin.cases_zero]
        exact Fin.castSucc_zero.symm
      · dsimp only
        rw [Fin.lastCases_castSucc, Fin.cases_succ]

/-- **Unconditional Cayley–Menger–Gram identity for point tuples.** For any `(k + 1)`-tuple of
points `pts : Fin (k + 1) → P` in a Euclidean affine space (without requiring affine independence),
the determinant of `cayleyMengerPointMatrix pts` equals `(-1)^(k + 1) * 2^k` times the Gram
determinant of the displacements `pts i.succ -ᵥ pts 0`. -/
theorem det_cayleyMengerPointMatrix_eq_gram {k : ℕ} (pts : Fin (k + 1) → P) :
    (cayleyMengerPointMatrix pts).det =
      (-1 : ℝ) ^ (k + 1) * 2 ^ k *
        (Matrix.gram ℝ (fun i : Fin k ↦ pts i.succ -ᵥ pts 0)).det := by
  let v : Fin k → V := fun i ↦ pts i.succ -ᵥ pts 0
  let r : Fin k → ℝ := fun i ↦ ‖v i‖ ^ 2
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then 0 else 1
  let R : Matrix (Fin 2) (Fin k) ℝ := Matrix.of fun a j ↦ if a = 0 then r j else 1
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ r i + r j - 2 * ⟪v i, v j⟫
  have hAA : A * A = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [A]
  let _ : Invertible A := ⟨A, hAA, hAA⟩
  have hinvA : ⅟A = A := rfl
  have hdetA : A.det = -1 := by
    rw [Matrix.det_fin_two]
    simp [A]
  have hsub :
      (cayleyMengerPointMatrix pts).submatrix
        (splitPointBoundaryEquiv k) (splitPointBoundaryEquiv k) =
        Matrix.fromBlocks A R Rᵀ D := by
    ext x y
    rcases x with a | i <;> rcases y with b | j
    · fin_cases a <;> fin_cases b
      · exact cayleyMengerPointMatrix_castSucc_self pts 0
      · exact cayleyMengerPointMatrix_castSucc_last pts 0
      · exact cayleyMengerPointMatrix_last_castSucc pts 0
      · exact cayleyMengerPointMatrix_last_last pts
    · fin_cases a
      · change cayleyMengerPointMatrix pts (0 : Fin (k + 1)).castSucc j.succ.castSucc = r j
        rw [cayleyMengerPointMatrix_castSucc_castSucc, dist_comm, dist_eq_norm_vsub V]
      · exact cayleyMengerPointMatrix_last_castSucc pts j.succ
    · fin_cases b
      · change cayleyMengerPointMatrix pts i.succ.castSucc (0 : Fin (k + 1)).castSucc = r i
        rw [cayleyMengerPointMatrix_castSucc_castSucc, dist_eq_norm_vsub V]
      · exact cayleyMengerPointMatrix_castSucc_last pts i.succ
    · change cayleyMengerPointMatrix pts i.succ.castSucc j.succ.castSucc =
        r i + r j - 2 * ⟪v i, v j⟫
      rw [cayleyMengerPointMatrix_castSucc_castSucc, dist_eq_norm_vsub V]
      have hvsub : pts i.succ -ᵥ pts j.succ = v i - v j := by simp [v]
      rw [hvsub, norm_sub_sq_real]
      dsimp [r]
      ring
  have hschur : D - Rᵀ * ⅟A * R = (-2 : ℝ) • Matrix.gram ℝ v := by
    ext i j
    rw [hinvA]
    simp [Matrix.mul_apply, Fin.sum_univ_two, D, R, A, Function.swap]
    ring
  rw [← Matrix.det_submatrix_equiv_self (splitPointBoundaryEquiv k) (cayleyMengerPointMatrix pts),
    hsub, Matrix.det_fromBlocks₁₁, hdetA, hschur, Matrix.det_smul, Fintype.card_fin]
  have hpow : (-1 : ℝ) * (-2 : ℝ) ^ k = (-1 : ℝ) ^ (k + 1) * 2 ^ k := by
    rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow, pow_succ']
    ring
  rw [← mul_assoc, hpow]

private lemma affineIndependent_iff_linearIndependent_succ_vsub_zero {k : ℕ}
    (pts : Fin (k + 1) → P) :
    AffineIndependent ℝ pts ↔ LinearIndependent ℝ (fun i : Fin k ↦ pts i.succ -ᵥ pts 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0]
  have heq : (fun i : Fin k ↦ pts i.succ -ᵥ pts 0) =
      (fun i : { j : Fin (k + 1) // j ≠ 0 } ↦ pts i -ᵥ pts 0) ∘ finSuccAboveEquiv 0 := by
    ext i
    simp [finSuccAboveEquiv_apply]
  rw [heq, linearIndependent_equiv]

/-- For any `(k + 1)`-tuple `pts : Fin (k + 1) → P` in a Euclidean affine space, the determinant of
`cayleyMengerPointMatrix pts` is nonzero if and only if `pts` is affinely independent over `ℝ`. -/
theorem det_cayleyMengerPointMatrix_ne_zero_iff_affineIndependent {k : ℕ}
    (pts : Fin (k + 1) → P) :
    (cayleyMengerPointMatrix pts).det ≠ 0 ↔ AffineIndependent ℝ pts := by
  rw [det_cayleyMengerPointMatrix_eq_gram, affineIndependent_iff_linearIndependent_succ_vsub_zero]
  have hc : (-1 : ℝ) ^ (k + 1) * 2 ^ k ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ two_ne_zero)
  rw [mul_ne_zero_iff_left hc, Matrix.det_gram_ne_zero_iff_linearIndependent]

/-- For any `(k + 1)`-tuple `pts : Fin (k + 1) → P` in a Euclidean affine space, the determinant of
`cayleyMengerPointMatrix pts` vanishes if and only if `pts` is not affinely independent over
`ℝ`. -/
theorem det_cayleyMengerPointMatrix_eq_zero_iff_not_affineIndependent {k : ℕ}
    (pts : Fin (k + 1) → P) :
    (cayleyMengerPointMatrix pts).det = 0 ↔ ¬ AffineIndependent ℝ pts := by
  simp [← det_cayleyMengerPointMatrix_ne_zero_iff_affineIndependent]

/-- **Cayley–Menger rank vanishing bound.** If `V` is finite-dimensional over `ℝ` with
`Module.finrank ℝ V < k`, then for every `(k + 1)`-tuple `pts : Fin (k + 1) → P`,
`(cayleyMengerPointMatrix pts).det = 0`. -/
theorem det_cayleyMengerPointMatrix_eq_zero_of_finrank_lt [FiniteDimensional ℝ V] {k : ℕ}
    (hdim : Module.finrank ℝ V < k) (pts : Fin (k + 1) → P) :
    (cayleyMengerPointMatrix pts).det = 0 := by
  rw [det_cayleyMengerPointMatrix_eq_zero_iff_not_affineIndependent,
    affineIndependent_iff_linearIndependent_succ_vsub_zero]
  intro hli
  have hle : k ≤ Module.finrank ℝ V := by
    simpa using hli.fintype_card_le_finrank
  omega

end PointMatrixEuclidean

/-! ### 2. Augmented squared-distance Cayley–Menger matrices and locus polynomials -/

section DistanceMatrixMetric

variable {P P₂ : Type*} [MetricSpace P] [MetricSpace P₂]

/-- The `(n + 3) × (n + 3)` augmented squared-distance Cayley–Menger matrix associated with anchor
points `pts : Fin (n + 1) → P` and candidate squared distances `u : Fin (n + 1) → ℝ`, having `(0,0)`
entry `0`, query row and column entries `u j` at `j.succ.castSucc`, interior block
`dist (pts i) (pts j) ^ 2`, bordering row and column `Fin.last (n + 2)` equal to `1`, and `(last,
last)` entry `0`. -/
@[expose] noncomputable def cayleyMengerDistanceMatrix {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
  Matrix.of fun r c ↦
    Fin.lastCases
      (Fin.lastCases 0 (fun _ ↦ 1) c)
      (Fin.cases
        (Fin.lastCases 1 (Fin.cases 0 u) c)
        (fun i ↦ Fin.lastCases 1 (Fin.cases (u i) (fun j ↦ dist (pts i) (pts j) ^ 2)) c))
      r

/-- Definitional unfolding of `Affine.Simplex.cayleyMengerDistanceMatrix`. -/
theorem cayleyMengerDistanceMatrix_def {n : ℕ} (pts : Fin (n + 1) → P) (u : Fin (n + 1) → ℝ) :
    cayleyMengerDistanceMatrix pts u =
      Matrix.of fun r c ↦
        Fin.lastCases
          (Fin.lastCases 0 (fun _ ↦ 1) c)
          (Fin.cases
            (Fin.lastCases 1 (Fin.cases 0 u) c)
            (fun i ↦ Fin.lastCases 1 (Fin.cases (u i) (fun j ↦ dist (pts i) (pts j) ^ 2)) c))
          r := rfl

@[simp, grind =]
theorem cayleyMengerDistanceMatrix_zero_zero {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) :
    cayleyMengerDistanceMatrix pts u 0 0 = 0 := by
  rw [cayleyMengerDistanceMatrix_def, Matrix.of_apply, ← Fin.castSucc_zero,
    Fin.lastCases_castSucc, Fin.cases_zero, Fin.lastCases_castSucc, Fin.cases_zero]

@[simp, grind =]
theorem cayleyMengerDistanceMatrix_zero_castSucc_succ {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    cayleyMengerDistanceMatrix pts u 0 j.castSucc.succ = u j := by
  rw [← Fin.castSucc_succ, cayleyMengerDistanceMatrix_def, Matrix.of_apply, ← Fin.castSucc_zero,
    Fin.lastCases_castSucc, Fin.cases_zero, Fin.lastCases_castSucc, Fin.cases_succ]

/-- The `(0, j.succ.castSucc)` entry of `cayleyMengerDistanceMatrix pts u` equals `u j`. -/
@[grind =]
theorem cayleyMengerDistanceMatrix_zero_succ_castSucc {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    cayleyMengerDistanceMatrix pts u 0 j.succ.castSucc = u j := by
  simp

@[simp, grind =]
theorem cayleyMengerDistanceMatrix_zero_last {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) :
    cayleyMengerDistanceMatrix pts u 0 (Fin.last (n + 2)) = 1 := by
  rw [cayleyMengerDistanceMatrix_def, Matrix.of_apply, ← Fin.castSucc_zero,
    Fin.lastCases_castSucc, Fin.cases_zero, Fin.lastCases_last]

@[simp, grind =]
theorem cayleyMengerDistanceMatrix_castSucc_succ_zero {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    cayleyMengerDistanceMatrix pts u i.castSucc.succ 0 = u i := by
  rw [← Fin.castSucc_succ, cayleyMengerDistanceMatrix_def, Matrix.of_apply, ← Fin.castSucc_zero,
    Fin.lastCases_castSucc, Fin.cases_succ, Fin.lastCases_castSucc, Fin.cases_zero]

/-- The `(i.succ.castSucc, 0)` entry of `cayleyMengerDistanceMatrix pts u` equals `u i`. -/
@[grind =]
theorem cayleyMengerDistanceMatrix_succ_castSucc_zero {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    cayleyMengerDistanceMatrix pts u i.succ.castSucc 0 = u i := by
  simp

@[simp, grind =]
theorem cayleyMengerDistanceMatrix_castSucc_succ_castSucc_succ {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    cayleyMengerDistanceMatrix pts u i.castSucc.succ j.castSucc.succ =
      dist (pts i) (pts j) ^ 2 := by
  rw [← Fin.castSucc_succ, ← Fin.castSucc_succ, cayleyMengerDistanceMatrix_def, Matrix.of_apply,
    Fin.lastCases_castSucc, Fin.cases_succ, Fin.lastCases_castSucc, Fin.cases_succ]

/-- The `(i.succ.castSucc, j.succ.castSucc)` entry of `cayleyMengerDistanceMatrix pts u` equals
`dist (pts i) (pts j) ^ 2`. -/
@[grind =]
theorem cayleyMengerDistanceMatrix_succ_castSucc_succ_castSucc {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    cayleyMengerDistanceMatrix pts u i.succ.castSucc j.succ.castSucc =
      dist (pts i) (pts j) ^ 2 := by
  simp

@[simp, grind =]
theorem cayleyMengerDistanceMatrix_castSucc_succ_last {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    cayleyMengerDistanceMatrix pts u i.castSucc.succ (Fin.last (n + 2)) = 1 := by
  rw [← Fin.castSucc_succ, cayleyMengerDistanceMatrix_def, Matrix.of_apply,
    Fin.lastCases_castSucc, Fin.cases_succ, Fin.lastCases_last]

/-- The `(i.succ.castSucc, last)` entry of `cayleyMengerDistanceMatrix pts u` equals `1`. -/
@[grind =]
theorem cayleyMengerDistanceMatrix_succ_castSucc_last {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    cayleyMengerDistanceMatrix pts u i.succ.castSucc (Fin.last (n + 2)) = 1 := by
  simp

@[simp, grind =]
theorem cayleyMengerDistanceMatrix_last_zero {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) :
    cayleyMengerDistanceMatrix pts u (Fin.last (n + 2)) 0 = 1 := by
  rw [cayleyMengerDistanceMatrix_def, Matrix.of_apply, Fin.lastCases_last, ← Fin.castSucc_zero,
    Fin.lastCases_castSucc]

@[simp, grind =]
theorem cayleyMengerDistanceMatrix_last_castSucc_succ {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    cayleyMengerDistanceMatrix pts u (Fin.last (n + 2)) j.castSucc.succ = 1 := by
  rw [← Fin.castSucc_succ, cayleyMengerDistanceMatrix_def, Matrix.of_apply, Fin.lastCases_last,
    Fin.lastCases_castSucc]

/-- The `(last, j.succ.castSucc)` entry of `cayleyMengerDistanceMatrix pts u` equals `1`. -/
@[grind =]
theorem cayleyMengerDistanceMatrix_last_succ_castSucc {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    cayleyMengerDistanceMatrix pts u (Fin.last (n + 2)) j.succ.castSucc = 1 := by
  simp

@[simp, grind =]
theorem cayleyMengerDistanceMatrix_last_last {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) :
    cayleyMengerDistanceMatrix pts u (Fin.last (n + 2)) (Fin.last (n + 2)) = 0 := by
  rw [cayleyMengerDistanceMatrix_def, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_last]

/-- Every bordering column entry above the bottom-right corner of `cayleyMengerDistanceMatrix`
equals `1`. -/
theorem cayleyMengerDistanceMatrix_castSucc_last {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (r : Fin (n + 2)) :
    cayleyMengerDistanceMatrix pts u r.castSucc (Fin.last (n + 2)) = 1 := by
  refine Fin.cases ?_ (fun i ↦ ?_) r <;> simp

/-- Every bordering row entry to the left of the bottom-right corner of
`cayleyMengerDistanceMatrix` equals `1`. -/
theorem cayleyMengerDistanceMatrix_last_castSucc {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (c : Fin (n + 2)) :
    cayleyMengerDistanceMatrix pts u (Fin.last (n + 2)) c.castSucc = 1 := by
  refine Fin.cases ?_ (fun j ↦ ?_) c <;> simp

/-- The augmented squared-distance Cayley–Menger matrix is symmetric. -/
theorem isSymm_cayleyMengerDistanceMatrix {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) :
    (cayleyMengerDistanceMatrix pts u).IsSymm := by
  ext r c
  rw [Matrix.transpose_apply]
  refine Fin.lastCases ?_ (Fin.cases ?_ (fun i ↦ ?_)) r <;>
    refine Fin.lastCases ?_ (Fin.cases ?_ (fun j ↦ ?_)) c
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [dist_comm]

/-- Deleting row `0` and column `0` from `cayleyMengerDistanceMatrix pts u` yields
`cayleyMengerPointMatrix pts`. -/
@[simp, grind =]
theorem submatrix_succ_cayleyMengerDistanceMatrix {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) :
    (cayleyMengerDistanceMatrix pts u).submatrix Fin.succ Fin.succ =
      cayleyMengerPointMatrix pts := by
  ext a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;> simp

/-- Evaluating `cayleyMengerDistanceMatrix` at the realized squared distances
`fun j ↦ dist x (pts j) ^ 2` of a point `x : P` recovers the `(n + 3) × (n + 3)` point-tuple
Cayley–Menger matrix of `Fin.cons x pts`. -/
theorem cayleyMengerDistanceMatrix_dist_eq_pointMatrix {n : ℕ} (pts : Fin (n + 1) → P) (x : P) :
    cayleyMengerDistanceMatrix pts (fun j ↦ dist x (pts j) ^ 2) =
      cayleyMengerPointMatrix (Fin.cons x pts) := by
  ext r c
  rw [cayleyMengerDistanceMatrix_def, cayleyMengerPointMatrix_def,
    Matrix.of_apply, Matrix.of_apply]
  refine Fin.lastCases ?_ (Fin.cases ?_ (fun i ↦ ?_)) r <;>
    refine Fin.lastCases ?_ (Fin.cases ?_ (fun j ↦ ?_)) c <;>
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ,
      Fin.cons_zero, Fin.cons_succ, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, dist_comm]

/-- Metric isometries preserve `cayleyMengerDistanceMatrix`. -/
theorem cayleyMengerDistanceMatrix_comp_isometry {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) {f : P → P₂} (hf : Isometry f) :
    cayleyMengerDistanceMatrix (f ∘ pts) u = cayleyMengerDistanceMatrix pts u := by
  ext r c
  refine Fin.lastCases ?_ (Fin.cases ?_ (fun i ↦ ?_)) r <;>
    refine Fin.lastCases ?_ (Fin.cases ?_ (fun j ↦ ?_)) c
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [hf.dist_eq]

/-- The augmented Cayley–Menger determinant `det (cayleyMengerDistanceMatrix pts u)` of an
`(n + 1)`-tuple of anchor points `pts` evaluated at candidate squared distances `u`. -/
@[expose] noncomputable def cayleyMengerDetWithDistances {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) : ℝ :=
  (cayleyMengerDistanceMatrix pts u).det

/-- Definitional unfolding of `Affine.Simplex.cayleyMengerDetWithDistances`. -/
theorem cayleyMengerDetWithDistances_def {n : ℕ} (pts : Fin (n + 1) → P) (u : Fin (n + 1) → ℝ) :
    cayleyMengerDetWithDistances pts u = (cayleyMengerDistanceMatrix pts u).det := rfl

/-- Metric isometries preserve `cayleyMengerDetWithDistances`. -/
theorem cayleyMengerDetWithDistances_comp_isometry {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) {f : P → P₂} (hf : Isometry f) :
    cayleyMengerDetWithDistances (f ∘ pts) u = cayleyMengerDetWithDistances pts u := by
  rw [cayleyMengerDetWithDistances_def, cayleyMengerDetWithDistances_def,
    cayleyMengerDistanceMatrix_comp_isometry pts u hf]

/-- The `(n + 3) × (n + 3)` bordered Cayley–Menger matrix over `MvPolynomial (Fin (n + 1)) ℝ`
with indeterminates `X j` in the query row and column `0` and constant squared inter-point
distances `C (dist (pts i) (pts j) ^ 2)` on the interior block. -/
@[expose] noncomputable def cayleyMengerMvPolyMatrix {n : ℕ} (pts : Fin (n + 1) → P) :
    Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial (Fin (n + 1)) ℝ) :=
  Matrix.of fun r c ↦
    Fin.lastCases
      (Fin.lastCases 0 (fun _ ↦ 1) c)
      (Fin.cases
        (Fin.lastCases 1 (Fin.cases 0 MvPolynomial.X) c)
        (fun i ↦ Fin.lastCases 1
          (Fin.cases (MvPolynomial.X i) (fun j ↦ MvPolynomial.C (dist (pts i) (pts j) ^ 2))) c))
      r

/-- Definitional unfolding of `Affine.Simplex.cayleyMengerMvPolyMatrix`. -/
theorem cayleyMengerMvPolyMatrix_def {n : ℕ} (pts : Fin (n + 1) → P) :
    cayleyMengerMvPolyMatrix pts =
      Matrix.of fun r c ↦
        Fin.lastCases
          (Fin.lastCases 0 (fun _ ↦ 1) c)
          (Fin.cases
            (Fin.lastCases 1 (Fin.cases 0 MvPolynomial.X) c)
            (fun i ↦ Fin.lastCases 1
              (Fin.cases (MvPolynomial.X i)
                (fun j ↦ MvPolynomial.C (dist (pts i) (pts j) ^ 2))) c))
          r := rfl

@[simp, grind =]
theorem map_eval_cayleyMengerMvPolyMatrix {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) :
    (cayleyMengerMvPolyMatrix pts).map (MvPolynomial.eval u) =
      cayleyMengerDistanceMatrix pts u := by
  ext r c
  rw [Matrix.map_apply, cayleyMengerMvPolyMatrix_def, cayleyMengerDistanceMatrix_def,
    Matrix.of_apply, Matrix.of_apply]
  refine Fin.lastCases ?_ (Fin.cases ?_ (fun i ↦ ?_)) r <;>
    refine Fin.lastCases ?_ (Fin.cases ?_ (fun j ↦ ?_)) c <;>
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ,
      map_zero, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C]

/-- The multivariate Cayley–Menger locus polynomial in `MvPolynomial (Fin (n + 1)) ℝ` whose
evaluation at `u : Fin (n + 1) → ℝ` equals `cayleyMengerDetWithDistances pts u`. -/
@[expose] noncomputable def cayleyMengerMvPoly {n : ℕ} (pts : Fin (n + 1) → P) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  (cayleyMengerMvPolyMatrix pts).det

/-- Definitional unfolding of `Affine.Simplex.cayleyMengerMvPoly`. -/
theorem cayleyMengerMvPoly_def {n : ℕ} (pts : Fin (n + 1) → P) :
    cayleyMengerMvPoly pts = (cayleyMengerMvPolyMatrix pts).det := rfl

/-- Evaluating `cayleyMengerMvPoly pts` at `u : Fin (n + 1) → ℝ` yields
`cayleyMengerDetWithDistances pts u`. -/
@[simp, grind =]
theorem eval_cayleyMengerMvPoly {n : ℕ} (pts : Fin (n + 1) → P) (u : Fin (n + 1) → ℝ) :
    MvPolynomial.eval u (cayleyMengerMvPoly pts) = cayleyMengerDetWithDistances pts u := by
  rw [cayleyMengerMvPoly_def, RingHom.map_det, RingHom.mapMatrix_apply,
    map_eval_cayleyMengerMvPolyMatrix, cayleyMengerDetWithDistances_def]

/-- Metric isometries preserve `cayleyMengerMvPoly`. -/
theorem cayleyMengerMvPoly_comp_isometry {n : ℕ} (pts : Fin (n + 1) → P) {f : P → P₂}
    (hf : Isometry f) :
    cayleyMengerMvPoly (f ∘ pts) = cayleyMengerMvPoly pts := by
  rw [cayleyMengerMvPoly_def, cayleyMengerMvPoly_def]
  congr 1
  ext r c
  rw [cayleyMengerMvPolyMatrix_def, cayleyMengerMvPolyMatrix_def, Matrix.of_apply, Matrix.of_apply]
  refine Fin.lastCases ?_ (Fin.cases ?_ (fun i ↦ ?_)) r <;>
    refine Fin.lastCases ?_ (Fin.cases ?_ (fun j ↦ ?_)) c <;>
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ,
      Function.comp_apply, hf.dist_eq]

/-- **Constant-offset shift identity for `cayleyMengerDetWithDistances`.** In any metric space `P`,
shifting every candidate squared distance `u j` by a constant `c : ℝ` shifts
`cayleyMengerDetWithDistances pts u` by `-2 * c * (cayleyMengerPointMatrix pts).det`. -/
theorem cayleyMengerDetWithDistances_add_const {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (c : ℝ) :
    cayleyMengerDetWithDistances pts (fun j ↦ u j + c) =
      cayleyMengerDetWithDistances pts u - 2 * c * (cayleyMengerPointMatrix pts).det := by
  let E : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
    Matrix.of fun a b ↦
      (if a = b then 1 else 0) - if a = 0 ∧ b = Fin.last (n + 2) then c else 0
  have hE_tri : E.IsUpperTriangular := by
    intro a b hab
    have hlt : b < a := hab
    have hne : a ≠ b := ne_of_gt hlt
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le b) hlt)
    simp [E, hne, ha0]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE_tri]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    have h0last : (0 : Fin (n + 3)) ≠ Fin.last (n + 2) := by simp [Fin.ext_iff]
    by_cases ha : a = 0
    · subst ha
      simp [E, h0last]
    · simp [E, ha]
  have hE_row0 (w : Fin (n + 3) → ℝ) :
      ∑ b, E 0 b * w b = w 0 - c * w (Fin.last (n + 2)) := by
    have hE0 (b : Fin (n + 3)) :
        E 0 b = (if b = 0 then 1 else 0) - (if b = Fin.last (n + 2) then c else 0) := by
      simp [E, eq_comm (a := (0 : Fin (n + 3)))]
    simp_rw [hE0, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    simp
  have hE_succ (k : Fin (n + 2)) (w : Fin (n + 3) → ℝ) :
      ∑ b, E k.succ b * w b = w k.succ := by
    have hEk (b : Fin (n + 3)) : E k.succ b = if b = k.succ then 1 else 0 := by
      by_cases hb : b = k.succ
      · subst hb
        simp [E]
      · have hne : k.succ ≠ b := Ne.symm hb
        simp [E, hb, hne]
    simp [hEk]
  let M₁ := cayleyMengerDistanceMatrix pts (fun j ↦ u j + c)
  let M₀ := cayleyMengerDistanceMatrix pts u
  let N := E * M₁ * Eᵀ
  have hN_det : N.det = M₁.det := by
    simp [N, Matrix.det_mul, Matrix.det_transpose, hE_det]
  have hEM₁_zero (b : Fin (n + 3)) :
      (E * M₁) 0 b = M₁ 0 b - c * M₁ (Fin.last (n + 2)) b := by
    simpa [Matrix.mul_apply] using hE_row0 (fun q ↦ M₁ q b)
  have hEM₁_succ (k : Fin (n + 2)) (b : Fin (n + 3)) :
      (E * M₁) k.succ b = M₁ k.succ b := by
    simpa [Matrix.mul_apply] using hE_succ k (fun q ↦ M₁ q b)
  have hN_apply (a b : Fin (n + 3)) : N a b = ∑ q, E b q * (E * M₁) a q := by
    simp only [N, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hN_00 : N 0 0 = -2 * c := by
    rw [hN_apply, hE_row0, hEM₁_zero, hEM₁_zero]
    simp [M₁]
    ring
  have hN_0_succ (l : Fin (n + 2)) : N 0 l.succ = M₀ 0 l.succ := by
    rw [hN_apply, hE_succ, hEM₁_zero]
    refine Fin.lastCases ?_ (fun j ↦ ?_) l <;> simp [M₁, M₀]
  have hN_succ_row (k : Fin (n + 2)) (b : Fin (n + 3)) : N k.succ b = M₀ k.succ b := by
    rw [hN_apply]
    refine Fin.cases ?_ (fun l ↦ ?_) b
    · rw [hE_row0, hEM₁_succ, hEM₁_succ]
      refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [M₁, M₀]
    · rw [hE_succ, hEM₁_succ]
      refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> refine Fin.lastCases ?_ (fun j ↦ ?_) l <;>
        simp [M₁, M₀]
  have hsub_eq (b : Fin (n + 3)) :
      N.submatrix Fin.succ (Fin.succAbove b) = M₀.submatrix Fin.succ (Fin.succAbove b) := by
    ext k l
    exact hN_succ_row k (b.succAbove l)
  have hN_exp :
      N.det = N 0 0 * (N.submatrix Fin.succ (Fin.succAbove 0)).det +
        ∑ l : Fin (n + 2), (-1 : ℝ) ^ (l.succ : ℕ) * N 0 l.succ *
          (N.submatrix Fin.succ l.succ.succAbove).det := by
    rw [Matrix.det_succ_row_zero N, Fin.sum_univ_succ]
    simp
  have hM₀_exp :
      M₀.det =
        ∑ l : Fin (n + 2), (-1 : ℝ) ^ (l.succ : ℕ) * M₀ 0 l.succ *
          (M₀.submatrix Fin.succ l.succ.succAbove).det := by
    rw [Matrix.det_succ_row_zero M₀, Fin.sum_univ_succ]
    simp [M₀]
  have htail :
      (∑ l : Fin (n + 2), (-1 : ℝ) ^ (l.succ : ℕ) * N 0 l.succ *
          (N.submatrix Fin.succ l.succ.succAbove).det) =
        ∑ l : Fin (n + 2), (-1 : ℝ) ^ (l.succ : ℕ) * M₀ 0 l.succ *
          (M₀.submatrix Fin.succ l.succ.succAbove).det := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hN_0_succ l, hsub_eq l.succ]
  have hsub0 : M₀.submatrix Fin.succ (Fin.succAbove 0) = cayleyMengerPointMatrix pts := by
    rw [Fin.succAbove_zero]
    exact submatrix_succ_cayleyMengerDistanceMatrix pts u
  rw [cayleyMengerDetWithDistances_def, cayleyMengerDetWithDistances_def, ← hN_det,
    hN_exp, hM₀_exp, htail, hsub_eq 0, hsub0, hN_00]
  ring

end DistanceMatrixMetric

section DistanceMatrixEuclidean

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable {V₂ P₂ : Type*}
variable [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

/-- Affine isometries preserve `cayleyMengerDistanceMatrix`. -/
@[simp]
theorem cayleyMengerDistanceMatrix_comp_affineIsometry {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (f : P →ᵃⁱ[ℝ] P₂) :
    cayleyMengerDistanceMatrix (f ∘ pts) u = cayleyMengerDistanceMatrix pts u :=
  cayleyMengerDistanceMatrix_comp_isometry pts u f.isometry

/-- Affine isometries preserve `cayleyMengerDetWithDistances`. -/
@[simp]
theorem cayleyMengerDetWithDistances_comp_affineIsometry {n : ℕ} (pts : Fin (n + 1) → P)
    (u : Fin (n + 1) → ℝ) (f : P →ᵃⁱ[ℝ] P₂) :
    cayleyMengerDetWithDistances (f ∘ pts) u = cayleyMengerDetWithDistances pts u :=
  cayleyMengerDetWithDistances_comp_isometry pts u f.isometry

/-- Mapping a simplex by an affine isometry preserves `cayleyMengerDetWithDistances` on its
vertices. -/
theorem cayleyMengerDetWithDistances_simplex_map {n : ℕ} (s : Affine.Simplex ℝ P n)
    (u : Fin (n + 1) → ℝ) (f : P →ᵃⁱ[ℝ] P₂) :
    cayleyMengerDetWithDistances (s.map f.toAffineMap f.injective).points u =
      cayleyMengerDetWithDistances s.points u :=
  cayleyMengerDetWithDistances_comp_affineIsometry s.points u f

/-- Affine isometries preserve `cayleyMengerMvPoly`. -/
@[simp]
theorem cayleyMengerMvPoly_comp_affineIsometry {n : ℕ} (pts : Fin (n + 1) → P)
    (f : P →ᵃⁱ[ℝ] P₂) :
    cayleyMengerMvPoly (f ∘ pts) = cayleyMengerMvPoly pts :=
  cayleyMengerMvPoly_comp_isometry pts f.isometry

/-- On the vertices of a simplex `s`, shifting `u` by a constant `c` shifts
`cayleyMengerDetWithDistances s.points u` by `-2 * c * s.cayleyMengerDet`. -/
theorem cayleyMengerDetWithDistances_simplex_add_const {n : ℕ} (s : Affine.Simplex ℝ P n)
    (u : Fin (n + 1) → ℝ) (c : ℝ) :
    cayleyMengerDetWithDistances s.points (fun j ↦ u j + c) =
      cayleyMengerDetWithDistances s.points u - 2 * c * s.cayleyMengerDet := by
  rw [cayleyMengerDetWithDistances_add_const, det_cayleyMengerPointMatrix_simplex]

/-- **Realized squared-distance vanishing identity.** If `V` is finite-dimensional over `ℝ` with
`Module.finrank ℝ V ≤ n`, then for every `(n + 1)`-tuple `pts : Fin (n + 1) → P` and every point
`x : P`, `cayleyMengerDetWithDistances pts (fun j ↦ dist x (pts j) ^ 2) = 0`. -/
theorem cayleyMengerDetWithDistances_dist_eq_zero [FiniteDimensional ℝ V] {n : ℕ}
    (hdim : Module.finrank ℝ V ≤ n) (pts : Fin (n + 1) → P) (x : P) :
    cayleyMengerDetWithDistances pts (fun j ↦ dist x (pts j) ^ 2) = 0 := by
  rw [cayleyMengerDetWithDistances_def, cayleyMengerDistanceMatrix_dist_eq_pointMatrix]
  exact det_cayleyMengerPointMatrix_eq_zero_of_finrank_lt (Nat.lt_succ_of_le hdim)
    (Fin.cons x pts)

/-- If `V` is finite-dimensional over `ℝ` with `Module.finrank ℝ V ≤ n` and `u` equals the squared
distance profile from some `x : P` to `pts`, then `cayleyMengerDetWithDistances pts u = 0`. -/
theorem cayleyMengerDetWithDistances_eq_zero_of_eq_dist_sq [FiniteDimensional ℝ V] {n : ℕ}
    (hdim : Module.finrank ℝ V ≤ n) {pts : Fin (n + 1) → P} {u : Fin (n + 1) → ℝ} {x : P}
    (hu : ∀ j, u j = dist x (pts j) ^ 2) :
    cayleyMengerDetWithDistances pts u = 0 := by
  rw [funext hu]
  exact cayleyMengerDetWithDistances_dist_eq_zero hdim pts x

end DistanceMatrixEuclidean

/-! ### 3. Spanning simplices, offset decomposition, squared-distance locus, and trilateration -/

section LocusAndTrilateration

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Construct the canonical `Module.Basis (Fin n) ℝ V` of edge vectors
`s.points i.succ -ᵥ s.points 0` from a spanning `n`-simplex `s` in `P`. -/
private noncomputable def edgeBasisOfSpanning {n : ℕ} (s : Affine.Simplex ℝ P n)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) : Module.Basis (Fin n) ℝ V := by
  have hv_li : LinearIndependent ℝ (fun i : Fin n ↦ s.points i.succ -ᵥ s.points 0) :=
    (affineIndependent_iff_linearIndependent_succ_vsub_zero s.points).mp s.independent
  have hv_span : Submodule.span ℝ (Set.range (fun i : Fin n ↦ s.points i.succ -ᵥ s.points 0)) =
      ⊤ := by
    have : Nonempty P := ⟨s.points 0⟩
    rw [s.span_edgeVecs_eq_vectorSpan, ← direction_affineSpan, hspan,
      AffineSubspace.direction_top]
  exact Module.Basis.mk hv_li hv_span.ge

/-- If an `n`-simplex `s` spans `P`, then the underlying vector space `V` is finite-dimensional
over `ℝ`. -/
theorem finiteDimensional_of_affineSpan_eq_top {n : ℕ} (s : Affine.Simplex ℝ P n)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) : FiniteDimensional ℝ V :=
  Module.Finite.of_basis (edgeBasisOfSpanning s hspan)

/-- If an `n`-simplex `s` spans `P`, then `Module.finrank ℝ V = n`. -/
theorem finrank_eq_of_affineSpan_eq_top {n : ℕ} (s : Affine.Simplex ℝ P n)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) : Module.finrank ℝ V = n := by
  rw [Module.finrank_eq_card_basis (edgeBasisOfSpanning s hspan), Fintype.card_fin]

/-- In a finite-dimensional Euclidean affine space `P` with `Module.finrank ℝ V = n`, every
`n`-simplex `s` spans `P` (`affineSpan ℝ (Set.range s.points) = ⊤`). -/
theorem affineSpan_eq_top_of_finrank_eq [FiniteDimensional ℝ V] {n : ℕ}
    (s : Affine.Simplex ℝ P n) (hdim : Module.finrank ℝ V = n) :
    affineSpan ℝ (Set.range s.points) = ⊤ := by
  have hdir : (affineSpan ℝ (Set.range s.points)).direction = ⊤ := by
    rw [direction_affineSpan]
    exact s.independent.vectorSpan_eq_top_of_card_eq_finrank_add_one
      (by rw [Fintype.card_fin, hdim])
  rw [eq_top_iff]
  intro x _
  have hmem0 : s.points 0 ∈ affineSpan ℝ (Set.range s.points) :=
    subset_affineSpan ℝ _ ⟨0, rfl⟩
  have hv : x -ᵥ s.points 0 ∈ (affineSpan ℝ (Set.range s.points)).direction := by
    rw [hdir]
    trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction hv hmem0

private lemma eq_dist_sq_add_const_iff {n : ℕ} (s : Affine.Simplex ℝ P n)
    (u : Fin (n + 1) → ℝ) (x : P) (c : ℝ) :
    (∀ j : Fin (n + 1), u j = dist x (s.points j) ^ 2 + c) ↔
      c = u 0 - ‖x -ᵥ s.points 0‖ ^ 2 ∧
        ∀ i : Fin n,
          ⟪x -ᵥ s.points 0, s.points i.succ -ᵥ s.points 0⟫ =
            (u 0 + ‖s.points i.succ -ᵥ s.points 0‖ ^ 2 - u i.succ) / 2 := by
  let w : V := x -ᵥ s.points 0
  let v : Fin n → V := fun i ↦ s.points i.succ -ᵥ s.points 0
  have hd0 : dist x (s.points 0) ^ 2 = ‖w‖ ^ 2 := by
    rw [dist_eq_norm_vsub V]
  have hdi (i : Fin n) : dist x (s.points i.succ) ^ 2 = ‖w - v i‖ ^ 2 := by
    rw [dist_eq_norm_vsub V]
    have hsub : x -ᵥ s.points i.succ = w - v i := by simp [w, v]
    rw [hsub]
  rw [Fin.forall_fin_succ]
  refine ⟨fun ⟨h0, hsucc⟩ ↦ ?_, fun ⟨hc, hinner⟩ ↦ ?_⟩
  · have hc : c = u 0 - ‖w‖ ^ 2 := by linarith [h0, hd0]
    refine ⟨hc, fun i ↦ ?_⟩
    have hi := hsucc i
    rw [hdi i, norm_sub_sq_real, hc] at hi
    linarith
  · refine ⟨by linarith [hc, hd0], fun i ↦ ?_⟩
    have hi := hinner i
    rw [hdi i, norm_sub_sq_real, hc]
    linarith

/-- **Unique squared-distance offset decomposition.** If an `n`-simplex `s` spans `P`
(`affineSpan ℝ (Set.range s.points) = ⊤`), then for every `u : Fin (n + 1) → ℝ` there exists a
unique pair `p : P × ℝ` such that `∀ j, u j = dist p.1 (s.points j) ^ 2 + p.2`. -/
theorem existsUnique_eq_dist_sq_add_const {n : ℕ} (s : Affine.Simplex ℝ P n)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) (u : Fin (n + 1) → ℝ) :
    ∃! p : P × ℝ, ∀ j, u j = dist p.1 (s.points j) ^ 2 + p.2 := by
  let b : Module.Basis (Fin n) ℝ V := edgeBasisOfSpanning s hspan
  have hb (i : Fin n) : b i = s.points i.succ -ᵥ s.points 0 := by
    simp [b, edgeBasisOfSpanning]
  let Φ : V →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w i ↦ ⟪w, b i⟫
      map_add' := fun w₁ w₂ ↦ by ext i; exact inner_add_left w₁ w₂ (b i)
      map_smul' := fun r w ↦ by ext i; exact real_inner_smul_left w (b i) r }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw_zero (i : Fin n) : ⟪w, b i⟫ = 0 := congr_fun hw i
    have hnorm : ⟪w, w⟫ = 0 := by
      have hrepr : ⟪∑ i, b.repr w i • b i, w⟫ = ⟪w, w⟫ :=
        congrArg (fun u ↦ ⟪u, w⟫) (b.sum_repr w)
      rw [← hrepr, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm w (b i), hw_zero i, mul_zero]
    exact inner_self_eq_zero.mp hnorm
  have hΦ_surj : Function.Surjective Φ := by
    let ψ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Φ.comp b.equivFun.symm.toLinearMap
    have hψ_inj : Function.Injective ψ := hΦ_inj.comp b.equivFun.symm.injective
    have hψ_surj : Function.Surjective ψ := LinearMap.injective_iff_surjective.mp hψ_inj
    intro y
    obtain ⟨α, hα⟩ := hψ_surj y
    exact ⟨b.equivFun.symm α, hα⟩
  have hΦ_bij : Function.Bijective Φ := ⟨hΦ_inj, hΦ_surj⟩
  let rhs : Fin n → ℝ := fun i ↦ (u 0 + ‖s.points i.succ -ᵥ s.points 0‖ ^ 2 - u i.succ) / 2
  obtain ⟨w₀, hw₀, hw₀_uniq⟩ := hΦ_bij.existsUnique rhs
  refine ⟨(w₀ +ᵥ s.points 0, u 0 - ‖w₀‖ ^ 2), ?_, ?_⟩
  · dsimp only
    rw [eq_dist_sq_add_const_iff]
    simp only [vadd_vsub, true_and]
    intro i
    simpa [Φ, hb] using congr_fun hw₀ i
  · rintro ⟨x, c⟩ hxc
    rw [eq_dist_sq_add_const_iff] at hxc
    rcases hxc with ⟨hc, hinner⟩
    have hw_eq : x -ᵥ s.points 0 = w₀ := by
      refine hw₀_uniq (x -ᵥ s.points 0) ?_
      ext i
      simpa [Φ, hb] using hinner i
    have hx_eq : x = w₀ +ᵥ s.points 0 := by
      rw [← hw_eq, vsub_vadd]
    subst hx_eq
    rw [vadd_vsub] at hc
    exact Prod.ext rfl hc

/-- Finite-dimensional specialization of `existsUnique_eq_dist_sq_add_const`: if `V` is
finite-dimensional over `ℝ` with `Module.finrank ℝ V = n`, then for every `n`-simplex `s` in `P`
and every `u : Fin (n + 1) → ℝ`, there exists a unique `p : P × ℝ` satisfying
`∀ j, u j = dist p.1 (s.points j) ^ 2 + p.2`. -/
theorem existsUnique_eq_dist_sq_add_const_of_finrank_eq [FiniteDimensional ℝ V] {n : ℕ}
    (s : Affine.Simplex ℝ P n) (hdim : Module.finrank ℝ V = n) (u : Fin (n + 1) → ℝ) :
    ∃! p : P × ℝ, ∀ j, u j = dist p.1 (s.points j) ^ 2 + p.2 :=
  s.existsUnique_eq_dist_sq_add_const (s.affineSpan_eq_top_of_finrank_eq hdim) u

/-- The unique pair `(x, c) : P × ℝ` decomposing `u : Fin (n + 1) → ℝ` as
`u j = dist x (s.points j) ^ 2 + c` relative to a spanning `n`-simplex `s`. -/
noncomputable def distSqOffset {n : ℕ} (s : Affine.Simplex ℝ P n)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) (u : Fin (n + 1) → ℝ) : P × ℝ :=
  (s.existsUnique_eq_dist_sq_add_const hspan u).choose

/-- Defining property of `Affine.Simplex.distSqOffset`. -/
theorem distSqOffset_spec {n : ℕ} (s : Affine.Simplex ℝ P n)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    u j = dist (s.distSqOffset hspan u).1 (s.points j) ^ 2 + (s.distSqOffset hspan u).2 :=
  (s.existsUnique_eq_dist_sq_add_const hspan u).choose_spec.1 j

/-- Uniqueness characterization of `Affine.Simplex.distSqOffset`. -/
theorem distSqOffset_unique {n : ℕ} (s : Affine.Simplex ℝ P n)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) {u : Fin (n + 1) → ℝ} {p : P × ℝ}
    (hp : ∀ j, u j = dist p.1 (s.points j) ^ 2 + p.2) :
    p = s.distSqOffset hspan u :=
  (s.existsUnique_eq_dist_sq_add_const hspan u).choose_spec.2 p hp

/-- **Cayley–Menger exact offset formula.** For a spanning `n`-simplex `s` in `P`, if `(x, c)`
satisfies `∀ j, u j = dist x (s.points j) ^ 2 + c`, then
`cayleyMengerDetWithDistances s.points u = -2 * c * s.cayleyMengerDet`. -/
theorem cayleyMengerDetWithDistances_eq_neg_two_mul {n : ℕ} (s : Affine.Simplex ℝ P n)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) {u : Fin (n + 1) → ℝ} {x : P} {c : ℝ}
    (hu : ∀ j, u j = dist x (s.points j) ^ 2 + c) :
    cayleyMengerDetWithDistances s.points u = -2 * c * s.cayleyMengerDet := by
  have : FiniteDimensional ℝ V := s.finiteDimensional_of_affineSpan_eq_top hspan
  have hdim : Module.finrank ℝ V ≤ n := (s.finrank_eq_of_affineSpan_eq_top hspan).le
  rw [funext hu, cayleyMengerDetWithDistances_simplex_add_const,
    cayleyMengerDetWithDistances_dist_eq_zero hdim]
  ring

/-- Finite-dimensional specialization of `cayleyMengerDetWithDistances_eq_neg_two_mul` under
`Module.finrank ℝ V = n`. -/
theorem cayleyMengerDetWithDistances_eq_neg_two_mul_of_finrank_eq [FiniteDimensional ℝ V] {n : ℕ}
    (s : Affine.Simplex ℝ P n) (hdim : Module.finrank ℝ V = n) {u : Fin (n + 1) → ℝ} {x : P}
    {c : ℝ} (hu : ∀ j, u j = dist x (s.points j) ^ 2 + c) :
    cayleyMengerDetWithDistances s.points u = -2 * c * s.cayleyMengerDet :=
  s.cayleyMengerDetWithDistances_eq_neg_two_mul (s.affineSpan_eq_top_of_finrank_eq hdim) hu

/-- `cayleyMengerDetWithDistances s.points u` expressed directly in terms of the canonical offset
scalar `(s.distSqOffset hspan u).2`. -/
theorem cayleyMengerDetWithDistances_eq_neg_two_mul_distSqOffset {n : ℕ}
    (s : Affine.Simplex ℝ P n) (hspan : affineSpan ℝ (Set.range s.points) = ⊤)
    (u : Fin (n + 1) → ℝ) :
    cayleyMengerDetWithDistances s.points u =
      -2 * (s.distSqOffset hspan u).2 * s.cayleyMengerDet :=
  s.cayleyMengerDetWithDistances_eq_neg_two_mul hspan (s.distSqOffset_spec hspan u)

/-- **Main Cayley–Menger squared-distance locus theorem.** For any spanning `n`-simplex `s` in `P`
and any vector `u : Fin (n + 1) → ℝ`, `cayleyMengerDetWithDistances s.points u = 0` holds if and
only if there exists `x : P` whose squared distances to the vertices of `s` equal `u`. -/
theorem cayleyMengerDetWithDistances_eq_zero_iff {n : ℕ} (s : Affine.Simplex ℝ P n)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) (u : Fin (n + 1) → ℝ) :
    cayleyMengerDetWithDistances s.points u = 0 ↔
      ∃ x : P, ∀ j, u j = dist x (s.points j) ^ 2 := by
  refine ⟨fun hdet ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨⟨x, c⟩, hu, -⟩ := s.existsUnique_eq_dist_sq_add_const hspan u
    have hmul := s.cayleyMengerDetWithDistances_eq_neg_two_mul hspan hu
    rw [hdet] at hmul
    have hc0 : c = 0 := by
      have hne : s.cayleyMengerDet ≠ 0 := s.cayleyMengerDet_ne_zero
      have h1 : (-2 * c) * s.cayleyMengerDet = 0 := hmul.symm
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · exact absurd h2 hne
    refine ⟨x, fun j ↦ ?_⟩
    simpa [hc0] using hu j
  · have hx0 : ∀ j, u j = dist x (s.points j) ^ 2 + 0 := fun j ↦ by simp [hx j]
    rw [s.cayleyMengerDetWithDistances_eq_neg_two_mul hspan hx0]
    ring

/-- Finite-dimensional specialization of `cayleyMengerDetWithDistances_eq_zero_iff` under
`Module.finrank ℝ V = n`. -/
theorem cayleyMengerDetWithDistances_eq_zero_iff_of_finrank_eq [FiniteDimensional ℝ V] {n : ℕ}
    (s : Affine.Simplex ℝ P n) (hdim : Module.finrank ℝ V = n) (u : Fin (n + 1) → ℝ) :
    cayleyMengerDetWithDistances s.points u = 0 ↔
      ∃ x : P, ∀ j, u j = dist x (s.points j) ^ 2 :=
  s.cayleyMengerDetWithDistances_eq_zero_iff (s.affineSpan_eq_top_of_finrank_eq hdim) u

/-- **Euclidean trilateration uniqueness from squared distances.** If an `n`-simplex `s` spans `P`
and `x, y : P` have equal squared distances to every vertex of `s`, then `x = y`. -/
theorem eq_of_dist_sq_eq_of_spanning {n : ℕ} (s : Affine.Simplex ℝ P n)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) {x y : P}
    (h : ∀ j, dist x (s.points j) ^ 2 = dist y (s.points j) ^ 2) : x = y := by
  let u : Fin (n + 1) → ℝ := fun j ↦ dist y (s.points j) ^ 2
  have hx : (fun p : P × ℝ ↦ ∀ j, u j = dist p.1 (s.points j) ^ 2 + p.2) (x, 0) :=
    fun j ↦ by simp [u, h j]
  have hy : (fun p : P × ℝ ↦ ∀ j, u j = dist p.1 (s.points j) ^ 2 + p.2) (y, 0) :=
    fun j ↦ by simp [u]
  exact congrArg Prod.fst ((s.existsUnique_eq_dist_sq_add_const hspan u).unique hx hy)

/-- **Euclidean trilateration uniqueness.** If an `n`-simplex `s` spans `P` and `x, y : P` have
equal distances to every vertex of `s`, then `x = y`. -/
theorem eq_of_dist_eq_of_spanning {n : ℕ} (s : Affine.Simplex ℝ P n)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) {x y : P}
    (h : ∀ j, dist x (s.points j) = dist y (s.points j)) : x = y :=
  s.eq_of_dist_sq_eq_of_spanning hspan (fun j ↦ by rw [h j])

/-- Finite-dimensional specialization of `eq_of_dist_eq_of_spanning`: if `Module.finrank ℝ V = n`
and `x, y : P` have equal distances to every vertex of an `n`-simplex `s`, then `x = y`. -/
theorem eq_of_dist_eq_of_finrank_eq [FiniteDimensional ℝ V] {n : ℕ} (s : Affine.Simplex ℝ P n)
    (hdim : Module.finrank ℝ V = n) {x y : P}
    (h : ∀ j, dist x (s.points j) = dist y (s.points j)) : x = y :=
  s.eq_of_dist_eq_of_spanning (s.affineSpan_eq_top_of_finrank_eq hdim) h

/-- **Unique point recovery on the Cayley–Menger locus.** If an `n`-simplex `s` spans `P` and
`cayleyMengerDetWithDistances s.points u = 0`, then there exists a unique `x : P` such that
`∀ j, u j = dist x (s.points j) ^ 2`. -/
theorem existsUnique_eq_dist_sq_of_cayleyMengerDetWithDistances_eq_zero {n : ℕ}
    (s : Affine.Simplex ℝ P n) (hspan : affineSpan ℝ (Set.range s.points) = ⊤)
    {u : Fin (n + 1) → ℝ} (hdet : cayleyMengerDetWithDistances s.points u = 0) :
    ∃! x : P, ∀ j, u j = dist x (s.points j) ^ 2 := by
  obtain ⟨x, hx⟩ := (s.cayleyMengerDetWithDistances_eq_zero_iff hspan u).mp hdet
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  exact s.eq_of_dist_sq_eq_of_spanning hspan (fun j ↦ by rw [← hy j, ← hx j])

/-- Finite-dimensional specialization of
`existsUnique_eq_dist_sq_of_cayleyMengerDetWithDistances_eq_zero` under
`Module.finrank ℝ V = n`. -/
theorem existsUnique_eq_dist_sq_of_cayleyMengerDetWithDistances_eq_zero_of_finrank_eq
    [FiniteDimensional ℝ V] {n : ℕ} (s : Affine.Simplex ℝ P n) (hdim : Module.finrank ℝ V = n)
    {u : Fin (n + 1) → ℝ} (hdet : cayleyMengerDetWithDistances s.points u = 0) :
    ∃! x : P, ∀ j, u j = dist x (s.points j) ^ 2 :=
  s.existsUnique_eq_dist_sq_of_cayleyMengerDetWithDistances_eq_zero
    (s.affineSpan_eq_top_of_finrank_eq hdim) hdet

end LocusAndTrilateration

end Affine.Simplex

end

@[expose] public section

namespace Affine.Simplex

/-! ### 4. Concrete non-vacuity and sharpness witnesses in `ℝ²` and `ℝ³` -/

section LocusWitnesses

/-- For every `n : ℕ`, the canonical Euclidean `n`-simplex `stdEuclideanSimplex n` spans
`EuclideanSpace ℝ (Fin n)`. -/
theorem affineSpan_stdEuclideanSimplex (n : ℕ) :
    affineSpan ℝ (Set.range (stdEuclideanSimplex n).points) = ⊤ :=
  (stdEuclideanSimplex n).affineSpan_eq_top_of_finrank_eq (finrank_euclideanSpace_fin (𝕜 := ℝ))

/-- For every `n : ℕ`, the Cayley–Menger determinant of `stdEuclideanSimplex n` equals
`(-1)^(n + 1) * 2^n`. -/
theorem cayleyMengerDet_stdEuclideanSimplex (n : ℕ) :
    (stdEuclideanSimplex n).cayleyMengerDet = (-1 : ℝ) ^ (n + 1) * 2 ^ n := by
  have hgram :
      Matrix.gram ℝ (fun i : Fin n ↦
        (stdEuclideanSimplex n).points i.succ -ᵥ (stdEuclideanSimplex n).points 0) = 1 := by
    ext i j
    simp [Matrix.gram_apply, Matrix.one_apply, stdEuclideanSimplex_points_succ,
      stdEuclideanSimplex_points_zero, EuclideanSpace.inner_single_left, PiLp.single_apply]
  rw [cayleyMengerDet_eq_gram, hgram, Matrix.det_one, mul_one]

/-- The Cayley–Menger determinant of the standard right triangle `stdEuclideanSimplex 2` in `ℝ²`
equals `-4`. -/
theorem cayleyMengerDet_stdEuclideanSimplex_two :
    (stdEuclideanSimplex 2).cayleyMengerDet = -4 := by
  rw [cayleyMengerDet_stdEuclideanSimplex]
  norm_num

private lemma dist_sq_allOnes_stdEuclideanSimplex_two (j : Fin 3) :
    dist (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
      ((stdEuclideanSimplex 2).points j) ^ 2 = (![2, 1, 1] : Fin 3 → ℝ) j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [stdEuclideanSimplex_points_zero, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
      vsub_eq_sub, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
    simp
    norm_num
  · rw [stdEuclideanSimplex_points_succ, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
      vsub_eq_sub, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
    fin_cases i <;> simp

/-- Planar realizable witness: on `stdEuclideanSimplex 2` in `EuclideanSpace ℝ (Fin 2)`, the
squared-distance vector `![2, 1, 1]` (realized by `(1, 1)`) lies on the Cayley–Menger zero locus. -/
theorem stdEuclideanSimplex_two_realizable_det_eq_zero :
    cayleyMengerDetWithDistances (stdEuclideanSimplex 2).points (![2, 1, 1] : Fin 3 → ℝ) = 0 := by
  rw [cayleyMengerDetWithDistances_eq_zero_iff (stdEuclideanSimplex 2)
    (affineSpan_stdEuclideanSimplex 2)]
  exact ⟨EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ),
    fun j ↦ (dist_sq_allOnes_stdEuclideanSimplex_two j).symm⟩

/-- Planar unique recovery witness: on `stdEuclideanSimplex 2`, there exists a unique point in
`EuclideanSpace ℝ (Fin 2)` with squared distances `![2, 1, 1]` to `(0,0), (1,0), (0,1)`. -/
theorem stdEuclideanSimplex_two_existsUnique_realizable :
    ∃! x : EuclideanSpace ℝ (Fin 2),
      ∀ j : Fin 3, (![2, 1, 1] : Fin 3 → ℝ) j = dist x ((stdEuclideanSimplex 2).points j) ^ 2 :=
  (stdEuclideanSimplex 2).existsUnique_eq_dist_sq_of_cayleyMengerDetWithDistances_eq_zero
    (affineSpan_stdEuclideanSimplex 2) stdEuclideanSimplex_two_realizable_det_eq_zero

/-- Planar offset witness: shifting `![2, 1, 1]` by `c = 1` gives `![3, 2, 2]`, whose augmented
Cayley–Menger determinant on `stdEuclideanSimplex 2` equals `8 ≠ 0`. -/
theorem stdEuclideanSimplex_two_offset_det_eq_eight :
    cayleyMengerDetWithDistances (stdEuclideanSimplex 2).points (![3, 2, 2] : Fin 3 → ℝ) = 8 := by
  have hu : ∀ j : Fin 3,
      (![3, 2, 2] : Fin 3 → ℝ) j =
        dist (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
          ((stdEuclideanSimplex 2).points j) ^ 2 + 1 := by
    intro j
    rw [dist_sq_allOnes_stdEuclideanSimplex_two]
    fin_cases j <;> norm_num
  rw [(stdEuclideanSimplex 2).cayleyMengerDetWithDistances_eq_neg_two_mul
    (affineSpan_stdEuclideanSimplex 2) hu, cayleyMengerDet_stdEuclideanSimplex_two]
  norm_num

/-- Planar non-realizability witness: no point in `EuclideanSpace ℝ (Fin 2)` has squared distances
`![3, 2, 2]` to the vertices of `stdEuclideanSimplex 2`. -/
theorem stdEuclideanSimplex_two_offset_not_exists_realizable :
    ¬ ∃ x : EuclideanSpace ℝ (Fin 2),
      ∀ j : Fin 3, (![3, 2, 2] : Fin 3 → ℝ) j = dist x ((stdEuclideanSimplex 2).points j) ^ 2 := by
  rw [← (stdEuclideanSimplex 2).cayleyMengerDetWithDistances_eq_zero_iff
    (affineSpan_stdEuclideanSimplex 2), stdEuclideanSimplex_two_offset_det_eq_eight]
  norm_num

private lemma dist_sq_allOnes_stdEuclideanSimplex_three (j : Fin 4) :
    dist (∑ i : Fin 3, EuclideanSpace.single i (1 : ℝ))
      ((stdEuclideanSimplex 3).points j) ^ 2 = (![3, 2, 2, 2] : Fin 4 → ℝ) j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [stdEuclideanSimplex_points_zero, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 3)),
      vsub_eq_sub, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_three]
    simp [Fin.sum_univ_three]
    norm_num
  · rw [stdEuclideanSimplex_points_succ, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 3)),
      vsub_eq_sub, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_three]
    fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

/-- Three-dimensional realizable witness: on `stdEuclideanSimplex 3` in `EuclideanSpace ℝ (Fin 3)`,
the squared-distance vector `![3, 2, 2, 2]` (realized by `(1, 1, 1)`) lies on the Cayley–Menger
zero locus. -/
theorem stdEuclideanSimplex_three_realizable_det_eq_zero :
    cayleyMengerDetWithDistances (stdEuclideanSimplex 3).points
      (![3, 2, 2, 2] : Fin 4 → ℝ) = 0 := by
  rw [cayleyMengerDetWithDistances_eq_zero_iff (stdEuclideanSimplex 3)
    (affineSpan_stdEuclideanSimplex 3)]
  exact ⟨∑ i : Fin 3, EuclideanSpace.single i (1 : ℝ),
    fun j ↦ (dist_sq_allOnes_stdEuclideanSimplex_three j).symm⟩

/-- Three-dimensional unique recovery witness: on `stdEuclideanSimplex 3`, there exists a unique
point in `EuclideanSpace ℝ (Fin 3)` with squared distances `![3, 2, 2, 2]` to the four vertices. -/
theorem stdEuclideanSimplex_three_existsUnique_realizable :
    ∃! x : EuclideanSpace ℝ (Fin 3),
      ∀ j : Fin 4,
        (![3, 2, 2, 2] : Fin 4 → ℝ) j = dist x ((stdEuclideanSimplex 3).points j) ^ 2 :=
  (stdEuclideanSimplex 3).existsUnique_eq_dist_sq_of_cayleyMengerDetWithDistances_eq_zero
    (affineSpan_stdEuclideanSimplex 3) stdEuclideanSimplex_three_realizable_det_eq_zero

/-- Three-dimensional offset witness: shifting `![3, 2, 2, 2]` by `c = 1` gives `![4, 3, 3, 3]`,
whose augmented Cayley–Menger determinant on `stdEuclideanSimplex 3` equals `-16 ≠ 0`. -/
theorem stdEuclideanSimplex_three_offset_det_eq_neg_sixteen :
    cayleyMengerDetWithDistances (stdEuclideanSimplex 3).points
      (![4, 3, 3, 3] : Fin 4 → ℝ) = -16 := by
  have hu : ∀ j : Fin 4,
      (![4, 3, 3, 3] : Fin 4 → ℝ) j =
        dist (∑ i : Fin 3, EuclideanSpace.single i (1 : ℝ))
          ((stdEuclideanSimplex 3).points j) ^ 2 + 1 := by
    intro j
    rw [dist_sq_allOnes_stdEuclideanSimplex_three]
    fin_cases j <;> norm_num
  rw [(stdEuclideanSimplex 3).cayleyMengerDetWithDistances_eq_neg_two_mul
    (affineSpan_stdEuclideanSimplex 3) hu, cayleyMengerDet_stdEuclideanSimplex]
  norm_num

/-- Three-dimensional non-realizability witness: no point in `EuclideanSpace ℝ (Fin 3)` has squared
distances `![4, 3, 3, 3]` to the vertices of `stdEuclideanSimplex 3`. -/
theorem stdEuclideanSimplex_three_offset_not_exists_realizable :
    ¬ ∃ x : EuclideanSpace ℝ (Fin 3),
      ∀ j : Fin 4,
        (![4, 3, 3, 3] : Fin 4 → ℝ) j = dist x ((stdEuclideanSimplex 3).points j) ^ 2 := by
  rw [← (stdEuclideanSimplex 3).cayleyMengerDetWithDistances_eq_zero_iff
    (affineSpan_stdEuclideanSimplex 3), stdEuclideanSimplex_three_offset_det_eq_neg_sixteen]
  norm_num

/-- Isometric linear embedding `(x₀, x₁) ↦ (x₀, x₁, 0)` of `EuclideanSpace ℝ (Fin 2)` into
`EuclideanSpace ℝ (Fin 3)`. -/
private noncomputable def embedPlaneR2ToR3 :
    EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometry.toAffineIsometry
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, v 1, 0]
      map_add' := fun v w ↦ by
        ext k
        fin_cases k <;> simp
      map_smul' := fun r v ↦ by
        ext k
        fin_cases k <;> simp
      norm_map' := fun v ↦ by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three] }

/-- Sharpness witness for the spanning / dimension hypothesis (`dim V = 3 > 2 = n`): in
`EuclideanSpace ℝ (Fin 3)`, there exists a nondegenerate `2`-simplex `s` and a vector
`u : Fin 3 → ℝ` that IS realized as `u j = dist x (s.points j) ^ 2` by a point `x ∈ ℝ³`, yet
`cayleyMengerDetWithDistances s.points u ≠ 0`. -/
theorem exists_simplex_realizable_det_ne_zero_of_not_spanning :
    ∃ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 2) (u : Fin 3 → ℝ),
      (∃ x : EuclideanSpace ℝ (Fin 3), ∀ j, u j = dist x (s.points j) ^ 2) ∧
        cayleyMengerDetWithDistances s.points u ≠ 0 := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 2 :=
    (stdEuclideanSimplex 2).map embedPlaneR2ToR3.toAffineMap embedPlaneR2ToR3.injective
  refine ⟨s, ![3, 2, 2], ⟨∑ i : Fin 3, EuclideanSpace.single i (1 : ℝ), fun j ↦ ?_⟩, ?_⟩
  · have hpt : s.points j = (stdEuclideanSimplex 3).points j.castSucc := by
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · ext k
        change embedPlaneR2ToR3 ((stdEuclideanSimplex 2).points 0) k =
          (stdEuclideanSimplex 3).points 0 k
        fin_cases k <;> simp [embedPlaneR2ToR3, stdEuclideanSimplex_points_zero]
      · ext k
        change embedPlaneR2ToR3 ((stdEuclideanSimplex 2).points i.succ) k =
          (stdEuclideanSimplex 3).points i.castSucc.succ k
        rw [stdEuclideanSimplex_points_succ, stdEuclideanSimplex_points_succ]
        fin_cases i <;> fin_cases k <;> simp [embedPlaneR2ToR3]
    rw [hpt, dist_sq_allOnes_stdEuclideanSimplex_three]
    fin_cases j <;> rfl
  · rw [cayleyMengerDetWithDistances_simplex_map, stdEuclideanSimplex_two_offset_det_eq_eight]
    norm_num

/-- Sharpness of trilateration uniqueness without spanning: in `EuclideanSpace ℝ (Fin 3)`, there
exists a nondegenerate `2`-simplex `s` and two distinct points `x ≠ y` at equal distances from all
three vertices of `s`. -/
theorem exists_simplex_dist_eq_ne_of_not_spanning :
    ∃ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 2)
      (x y : EuclideanSpace ℝ (Fin 3)),
      x ≠ y ∧ ∀ j : Fin 3, dist x (s.points j) = dist y (s.points j) := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 2 :=
    (stdEuclideanSimplex 2).map embedPlaneR2ToR3.toAffineMap embedPlaneR2ToR3.injective
  refine ⟨s, EuclideanSpace.single 2 (1 : ℝ), EuclideanSpace.single 2 (-1 : ℝ), ?_, fun j ↦ ?_⟩
  · intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp at h2
    linarith
  · rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 3)),
      dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 3)), vsub_eq_sub, vsub_eq_sub,
      EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hs2 : s.points j 2 = 0 := rfl
    simp [hs2]

/-- Three collinear points `(0, 0), (1, 0), (2, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def collinearPointsTwo : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun j ↦ EuclideanSpace.single 0 (j : ℝ)

/-- Definitional unfolding of `Affine.Simplex.collinearPointsTwo`. -/
theorem collinearPointsTwo_def :
    collinearPointsTwo = fun j : Fin 3 ↦ EuclideanSpace.single 0 (j : ℝ) := rfl

@[simp, grind =]
theorem collinearPointsTwo_apply (j : Fin 3) :
    collinearPointsTwo j = EuclideanSpace.single 0 (j : ℝ) := rfl

/-- The tuple `collinearPointsTwo` in `EuclideanSpace ℝ (Fin 2)` is not affinely independent. -/
theorem not_affineIndependent_collinearPointsTwo :
    ¬ AffineIndependent ℝ collinearPointsTwo := by
  rw [affineIndependent_iff_linearIndependent_succ_vsub_zero]
  intro hli
  have hrel :
      (-2 : ℝ) • (collinearPointsTwo (0 : Fin 2).succ -ᵥ collinearPointsTwo 0) +
        (1 : ℝ) • (collinearPointsTwo (1 : Fin 2).succ -ᵥ collinearPointsTwo 0) = 0 := by
    ext k
    fin_cases k <;> simp [collinearPointsTwo]
  have hzero := Fintype.linearIndependent_iff.mp hli ![-2, 1] (by
    rw [Fin.sum_univ_two]
    exact hrel) 1
  norm_num at hzero

/-- Sharpness witness for affine independence in `EuclideanSpace ℝ (Fin 2)` (`dim ℝ² = 2 = n`): the
collinear `3`-tuple `collinearPointsTwo` and the strictly positive vector `u = ![15, 8, 3]` satisfy
`cayleyMengerDetWithDistances collinearPointsTwo u = 0`, yet no point in `ℝ²` realizes `u` as
squared distances to `collinearPointsTwo`. -/
theorem exists_collinear_points_two_det_eq_zero_not_realizable :
    ∃ (pts : Fin 3 → EuclideanSpace ℝ (Fin 2)) (u : Fin 3 → ℝ),
      ¬ AffineIndependent ℝ pts ∧
        (∀ j, 0 < u j) ∧
        cayleyMengerDetWithDistances pts u = 0 ∧
        ¬ ∃ x : EuclideanSpace ℝ (Fin 2), ∀ j, u j = dist x (pts j) ^ 2 := by
  refine ⟨collinearPointsTwo, ![15, 8, 3], not_affineIndependent_collinearPointsTwo,
    fun j ↦ by fin_cases j <;> norm_num, ?_, ?_⟩
  · have hdet_pts : (cayleyMengerPointMatrix collinearPointsTwo).det = 0 :=
      (det_cayleyMengerPointMatrix_eq_zero_iff_not_affineIndependent collinearPointsTwo).mpr
        not_affineIndependent_collinearPointsTwo
    let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (4 : ℝ)
    have hu_shift :
        (![15, 8, 3] : Fin 3 → ℝ) = fun j ↦ dist z (collinearPointsTwo j) ^ 2 + (-1) := by
      ext j
      rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), vsub_eq_sub, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
      fin_cases j <;> simp [z, collinearPointsTwo] <;> norm_num
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤ 2 := by
      rw [finrank_euclideanSpace_fin]
    rw [hu_shift, cayleyMengerDetWithDistances_add_const,
      cayleyMengerDetWithDistances_dist_eq_zero hdim collinearPointsTwo z, hdet_pts]
    ring
  · rintro ⟨x, hx⟩
    have hx0 := hx 0
    have hx1 := hx 1
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), vsub_eq_sub, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two] at hx0 hx1
    simp [collinearPointsTwo] at hx0 hx1
    have hsq_nonneg : 0 ≤ x 1 ^ 2 := sq_nonneg (x 1)
    nlinarith

/-- Collinear anchor points in `EuclideanSpace ℝ (Fin 2)` also fail trilateration uniqueness:
`(0, 1)` and `(0, -1)` are distinct points in `ℝ²` at equal distances from `(0, 0), (1, 0),
(2, 0)`. -/
theorem exists_collinear_points_two_dist_eq_ne :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ≠ y ∧ ∀ j : Fin 3, dist x (collinearPointsTwo j) = dist y (collinearPointsTwo j) := by
  refine ⟨EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 1 (-1 : ℝ), ?_, fun j ↦ ?_⟩
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp at h1
    linarith
  · rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
      dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), vsub_eq_sub, vsub_eq_sub,
      EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [collinearPointsTwo]

end LocusWitnesses

end Affine.Simplex
