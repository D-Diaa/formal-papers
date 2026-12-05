module

public import PaperLib.Geometry.Hyperbolic.Simplex.Volume

import PaperLib.Geometry.Hyperbolic.Simplex.Schlafli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sforza's 1907 Integral Volume Formula for Compact Hyperbolic Tetrahedra

This module proves Sforza's 1907 integral volume formula for every nondegenerate compact hyperbolic
tetrahedron `v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))` by integrating the 3D hyperbolic
Schläfli differential volume formula (`hasDerivAt_projSimplexVolume_single_angle_two_three`) along
the one-parameter face-Gram deformation `sforzaAngleMatrix (faceGramMatrix v) t` up to flat
degeneration (`det G(t₀) = 0`), then applying the opposite-pair involution `oppPairSwapPerm` for
the complementary `(0, 1)`-entry / `(2, 3)`-cofactor form varying `edgeDihedralAngle v 2 3`.

## Main declarations

* `sforzaAngleMatrix`, `sforzaDegenerationCos`, `sforzaDegenerationAngle`,
  `cos_sforzaDegenerationAngle`, `dihedralAngle_lt_sforzaDegenerationAngle`,
  `sforzaDegenerationAngle_lt_pi`, `det_sforzaAngleMatrix_degenerationAngle`,
  `det_sforzaAngleMatrix_neg`: `(2, 3)` face-Gram deformation and flat degeneration root.
* `cofactor_sforzaAngleMatrix_diag_pos`, `cofactor_sforzaAngleMatrix_zero_one_gt`,
  `cofactor_sforzaAngleMatrix_pos`: cofactor positivity across the deformation interval.
* `sforzaIntegrand`, `sforzaIntegrand_zero`, `continuousOn_sforzaIntegrand`,
  `simplexVolume_eq_sforza_face34`: Sforza's integral formula varying `dihedralAngle v 2 3`.
* `oppPairSwapPerm`, `sforzaEdge34Matrix`, `sforzaEdge34Integrand`,
  `sforzaEdge34DegenerationAngle`, `det_sforzaEdge34Matrix_degenerationAngle`,
  `simplexVolume_eq_sforza_edge34`: complementary formula varying `edgeDihedralAngle v 2 3`.
* `dihedralAngle_orthogonalSimplex_three_two_three`,
  `sforzaDegenerationCos_orthogonalSimplex_three`,
  `cos_sforzaDegenerationAngle_orthogonalSimplex_three`,
  `sforzaDegenerationAngle_orthogonalSimplex_three`,
  `sforzaEdge34DegenerationAngle_orthogonalSimplex_three`,
  `simplexVolume_orthogonalSimplex_three_eq_sforza`,
  `sforza_integral_orthogonalSimplex_three_pos`: concrete witnesses on `orthogonalSimplex 3`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace TauCeti.Hyperboloid

/-! ### 1. Sforza `(2, 3)` deformation matrix and degeneration angle -/

section SforzaMatrix

variable (G : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ)

/-- Symmetric unit-diagonal `4 × 4` matrix obtained from `G` by replacing the `(2, 3)` and
`(3, 2)` entries with `-Real.cos t` while keeping the remaining upper-triangular entries of `G`. -/
noncomputable def sforzaAngleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.unitDiagSymm4 (G 0 1) (G 0 2) (G 0 3) (G 1 2) (G 1 3) (-Real.cos t)

/-- Definitional equation for `sforzaAngleMatrix`. -/
theorem sforzaAngleMatrix_def : sforzaAngleMatrix G t =
    Matrix.unitDiagSymm4 (G 0 1) (G 0 2) (G 0 3) (G 1 2) (G 1 3) (-Real.cos t) := by rfl

/-- `sforzaAngleMatrix G t` is symmetric. -/
theorem isSymm_sforzaAngleMatrix : (sforzaAngleMatrix G t).IsSymm := Matrix.isSymm_unitDiagSymm4 ..

@[simp, grind =] theorem sforzaAngleMatrix_diag (i : Fin 4) : sforzaAngleMatrix G t i i = 1 := by
  fin_cases i <;> rfl

@[simp, grind =] theorem sforzaAngleMatrix_zero_one : sforzaAngleMatrix G t 0 1 = G 0 1 := by rfl

@[simp, grind =] theorem sforzaAngleMatrix_one_zero : sforzaAngleMatrix G t 1 0 = G 0 1 := by rfl

@[simp, grind =] theorem sforzaAngleMatrix_zero_two : sforzaAngleMatrix G t 0 2 = G 0 2 := by rfl

@[simp, grind =] theorem sforzaAngleMatrix_two_zero : sforzaAngleMatrix G t 2 0 = G 0 2 := by rfl

@[simp, grind =] theorem sforzaAngleMatrix_zero_three : sforzaAngleMatrix G t 0 3 = G 0 3 := by rfl

@[simp, grind =] theorem sforzaAngleMatrix_three_zero : sforzaAngleMatrix G t 3 0 = G 0 3 := by rfl

@[simp, grind =] theorem sforzaAngleMatrix_one_two : sforzaAngleMatrix G t 1 2 = G 1 2 := by rfl

@[simp, grind =] theorem sforzaAngleMatrix_two_one : sforzaAngleMatrix G t 2 1 = G 1 2 := by rfl

@[simp, grind =] theorem sforzaAngleMatrix_one_three : sforzaAngleMatrix G t 1 3 = G 1 3 := by rfl

@[simp, grind =] theorem sforzaAngleMatrix_three_one : sforzaAngleMatrix G t 3 1 = G 1 3 := by rfl

@[simp, grind =] theorem sforzaAngleMatrix_two_three :
    sforzaAngleMatrix G t 2 3 = -Real.cos t := by rfl

@[simp, grind =] theorem sforzaAngleMatrix_three_two :
    sforzaAngleMatrix G t 3 2 = -Real.cos t := by rfl

/-- Cosine of the flat degeneration angle along the `(2, 3)` face-angle deformation of `G`:
`(√(c_{22} c_{33}) - R) / (1 - G_{01}^2)`, where
`R = G_{02} G_{03} + G_{12} G_{13} - G_{01} G_{02} G_{13} - G_{01} G_{03} G_{12}`. -/
noncomputable def sforzaDegenerationCos : ℝ :=
  (Real.sqrt (G.cofactor 2 2 * G.cofactor 3 3) -
    (G 0 2 * G 0 3 + G 1 2 * G 1 3 -
      G 0 1 * G 0 2 * G 1 3 - G 0 1 * G 0 3 * G 1 2)) / (1 - G 0 1 ^ 2)

/-- Definitional equation for `sforzaDegenerationCos`. -/
theorem sforzaDegenerationCos_def : sforzaDegenerationCos G =
    (Real.sqrt (G.cofactor 2 2 * G.cofactor 3 3) -
      (G 0 2 * G 0 3 + G 1 2 * G 1 3 -
        G 0 1 * G 0 2 * G 1 3 - G 0 1 * G 0 3 * G 1 2)) / (1 - G 0 1 ^ 2) := by rfl

private lemma cofactor_sforzaAngleMatrix_two_three :
    (sforzaAngleMatrix G t).cofactor 2 3 = (1 - G 0 1 ^ 2) * Real.cos t +
      (G 0 2 * G 0 3 + G 1 2 * G 1 3 - G 0 1 * G 0 2 * G 1 3 - G 0 1 * G 0 3 * G 1 2) := by
  rw [sforzaAngleMatrix_def, Matrix.cofactor_unitDiagSymm4_two_three]; ring

end SforzaMatrix

section SforzaRoot

variable {v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))}

/-- Evaluating `sforzaAngleMatrix (faceGramMatrix v)` at `dihedralAngle v 2 3` recovers
`faceGramMatrix v`. -/
theorem sforzaAngleMatrix_faceGramMatrix_self (hv : IsNondegenerateSimplex v) :
    sforzaAngleMatrix (faceGramMatrix v) (dihedralAngle v 2 3) = faceGramMatrix v := by
  rw [sforzaAngleMatrix_def, cos_dihedralAngle v (by decide : 2 ≤ 3) 2 3, neg_neg,
    ← faceGramMatrix_eq_unitDiagSymm4 hv]

/-- The flat degeneration angle `arccos (sforzaDegenerationCos (faceGramMatrix v))` of a hyperbolic
tetrahedron `v` along the `(2, 3)` face-Gram deformation. -/
noncomputable def sforzaDegenerationAngle
    (v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  Real.arccos (sforzaDegenerationCos (faceGramMatrix v))

/-- Definitional equation for `sforzaDegenerationAngle`. -/
theorem sforzaDegenerationAngle_def (v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))) :
    sforzaDegenerationAngle v = Real.arccos (sforzaDegenerationCos (faceGramMatrix v)) := by rfl

private lemma cofactor_sforzaAngleMatrix_two_two (hv : IsNondegenerateSimplex v) (t : ℝ) :
    (sforzaAngleMatrix (faceGramMatrix v) t).cofactor 2 2 = (faceGramMatrix v).cofactor 2 2 := by
  conv_rhs => rw [faceGramMatrix_eq_unitDiagSymm4 hv]
  rw [sforzaAngleMatrix_def, Matrix.cofactor_unitDiagSymm4_two_two,
    Matrix.cofactor_unitDiagSymm4_two_two]

private lemma cofactor_sforzaAngleMatrix_three_three (hv : IsNondegenerateSimplex v) (t : ℝ) :
    (sforzaAngleMatrix (faceGramMatrix v) t).cofactor 3 3 = (faceGramMatrix v).cofactor 3 3 := by
  conv_rhs => rw [faceGramMatrix_eq_unitDiagSymm4 hv]
  rw [sforzaAngleMatrix_def, Matrix.cofactor_unitDiagSymm4_three_three,
    Matrix.cofactor_unitDiagSymm4_three_three]

private lemma one_sub_faceGramMatrix_sq_pos (hv : IsNondegenerateSimplex v) {i j : Fin 4}
    (hij : i ≠ j) : 0 < 1 - faceGramMatrix v i j ^ 2 := by
  have := abs_lt.mp (abs_faceGramMatrix_lt_one (by decide : 2 ≤ 3) hv hij); nlinarith

private lemma one_sub_sforzaAngleMatrix_sq_pos (hv : IsNondegenerateSimplex v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) Real.pi) {a b : Fin 4} (hab : a ≠ b) :
    0 < 1 - sforzaAngleMatrix (faceGramMatrix v) t a b ^ 2 := by
  have hsc : 1 - (-Real.cos t) ^ 2 = Real.sin t ^ 2 := by
    linear_combination -Real.sin_sq_add_cos_sq t
  have hsin := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  match a, b with
  | 2, 3 => rw [sforzaAngleMatrix_two_three, hsc]; exact hsin
  | 3, 2 => rw [sforzaAngleMatrix_three_two, hsc]; exact hsin
  | 0, 1 | 1, 0 => exact one_sub_faceGramMatrix_sq_pos hv (by decide : (0 : Fin 4) ≠ 1)
  | 0, 2 | 2, 0 => exact one_sub_faceGramMatrix_sq_pos hv (by decide : (0 : Fin 4) ≠ 2)
  | 0, 3 | 3, 0 => exact one_sub_faceGramMatrix_sq_pos hv (by decide : (0 : Fin 4) ≠ 3)
  | 1, 2 | 2, 1 => exact one_sub_faceGramMatrix_sq_pos hv (by decide : (1 : Fin 4) ≠ 2)
  | 1, 3 | 3, 1 => exact one_sub_faceGramMatrix_sq_pos hv (by decide : (1 : Fin 4) ≠ 3)
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hab

/-- For a nondegenerate hyperbolic tetrahedron `v`, `sforzaDegenerationCos (faceGramMatrix v)` lies
strictly in `(-1, cos (dihedralAngle v 2 3))`. -/
theorem sforzaDegenerationCos_mem_Ioo (hv : IsNondegenerateSimplex v) :
    sforzaDegenerationCos (faceGramMatrix v) ∈
      Set.Ioo (-1 : ℝ) (Real.cos (dihedralAngle v 2 3)) := by
  set G0 := faceGramMatrix v
  have h1 := one_sub_faceGramMatrix_sq_pos hv (by decide : (0 : Fin 4) ≠ 1)
  have hc22 := cofactor_faceGramMatrix_pos hv 2 2; have hc33 := cofactor_faceGramMatrix_pos hv 3 3
  have hc23 := cofactor_faceGramMatrix_pos hv 2 3; have hdet := det_faceGramMatrix_neg hv
  have hjac := Matrix.jacobi_unitDiagSymm4_two_three (G0 0 1) (G0 0 2) (G0 0 3) (G0 1 2) (G0 1 3)
    (G0 2 3)
  dsimp only at hjac; rw [← faceGramMatrix_eq_unitDiagSymm4 hv] at hjac
  have hsqrt_lt : Real.sqrt (G0.cofactor 2 2 * G0.cofactor 3 3) < G0.cofactor 2 3 := by
    refine lt_of_pow_lt_pow_left₀ 2 hc23.le ?_; rw [Real.sq_sqrt (mul_pos hc22 hc33).le]; nlinarith
  have hpi : G0.cofactor 2 2 + G0.cofactor 3 3 +
      2 * (sforzaAngleMatrix G0 Real.pi).cofactor 2 3 ≤ 0 := by
    have hsum : G0.cofactor 2 2 + G0.cofactor 3 3 +
        2 * (sforzaAngleMatrix G0 Real.pi).cofactor 2 3 =
        -((G0 0 2 - G0 0 3 - G0 0 1 * (G0 1 2 - G0 1 3)) ^ 2 +
          (1 - G0 0 1 ^ 2) * (G0 1 2 - G0 1 3) ^ 2) := by
      rw [← cofactor_sforzaAngleMatrix_two_two hv Real.pi,
        ← cofactor_sforzaAngleMatrix_three_three hv Real.pi, sforzaAngleMatrix_def,
        Matrix.cofactor_unitDiagSymm4_two_two, Matrix.cofactor_unitDiagSymm4_three_three,
        Matrix.cofactor_unitDiagSymm4_two_three, Real.cos_pi]; ring
    nlinarith [sq_nonneg (G0 0 2 - G0 0 3 - G0 0 1 * (G0 1 2 - G0 1 3)),
      sq_nonneg (G0 1 2 - G0 1 3)]
  have hc23_self := cofactor_sforzaAngleMatrix_two_three G0 (dihedralAngle v 2 3)
  rw [sforzaAngleMatrix_faceGramMatrix_self hv] at hc23_self
  rw [cofactor_sforzaAngleMatrix_two_three, Real.cos_pi] at hpi
  rw [Set.mem_Ioo, sforzaDegenerationCos_def, lt_div_iff₀ h1, div_lt_iff₀ h1]
  have := Real.sqrt_pos.mpr (mul_pos hc22 hc33)
  exact ⟨by linarith, by linarith⟩

/-- Cosine of `sforzaDegenerationAngle v` for a nondegenerate hyperbolic tetrahedron `v`. -/
theorem cos_sforzaDegenerationAngle (hv : IsNondegenerateSimplex v) :
    Real.cos (sforzaDegenerationAngle v) = sforzaDegenerationCos (faceGramMatrix v) := by
  have hmem := sforzaDegenerationCos_mem_Ioo hv
  rw [sforzaDegenerationAngle_def, Real.cos_arccos hmem.1.le (hmem.2.le.trans (Real.cos_le_one _))]

/-- `dihedralAngle v 2 3` is strictly less than `sforzaDegenerationAngle v`. -/
theorem dihedralAngle_lt_sforzaDegenerationAngle (hv : IsNondegenerateSimplex v) :
    dihedralAngle v 2 3 < sforzaDegenerationAngle v := by
  have hmem := sforzaDegenerationCos_mem_Ioo hv
  have hθ := dihedralAngle_mem_Ioo (by decide : 2 ≤ 3) hv (by decide : (2 : Fin 4) ≠ 3)
  rw [sforzaDegenerationAngle_def, ← Real.arccos_cos hθ.1.le hθ.2.le]
  exact Real.arccos_lt_arccos hmem.1.le hmem.2 (Real.cos_le_one _)

/-- `sforzaDegenerationAngle v` is strictly less than `π`. -/
theorem sforzaDegenerationAngle_lt_pi (hv : IsNondegenerateSimplex v) :
    sforzaDegenerationAngle v < Real.pi :=
  Real.arccos_lt_pi.mpr (sforzaDegenerationCos_mem_Ioo hv).1

private lemma cofactor_sforzaAngleMatrix_two_three_degenerationAngle
    (hv : IsNondegenerateSimplex v) :
    (sforzaAngleMatrix (faceGramMatrix v) (sforzaDegenerationAngle v)).cofactor 2 3 =
      Real.sqrt ((faceGramMatrix v).cofactor 2 2 * (faceGramMatrix v).cofactor 3 3) := by
  rw [cofactor_sforzaAngleMatrix_two_three, cos_sforzaDegenerationAngle hv,
    sforzaDegenerationCos_def, mul_div_cancel₀ _ (one_sub_faceGramMatrix_sq_pos hv (by decide)).ne']
  ring

/-- The `(2, 3)` Sforza deformation matrix is singular at `t = sforzaDegenerationAngle v`. -/
theorem det_sforzaAngleMatrix_degenerationAngle (hv : IsNondegenerateSimplex v) :
    (sforzaAngleMatrix (faceGramMatrix v) (sforzaDegenerationAngle v)).det = 0 := by
  set G0 := faceGramMatrix v
  have hjac := Matrix.jacobi_unitDiagSymm4_two_three (G0 0 1) (G0 0 2) (G0 0 3) (G0 1 2) (G0 1 3)
    (-Real.cos (sforzaDegenerationAngle v))
  dsimp only at hjac
  rw [← sforzaAngleMatrix_def, cofactor_sforzaAngleMatrix_two_two hv,
    cofactor_sforzaAngleMatrix_three_three hv,
    cofactor_sforzaAngleMatrix_two_three_degenerationAngle hv,
    Real.sq_sqrt (mul_pos (cofactor_faceGramMatrix_pos hv 2 2)
      (cofactor_faceGramMatrix_pos hv 3 3)).le, sub_self] at hjac
  exact (mul_eq_zero.mp hjac.symm).resolve_right (one_sub_faceGramMatrix_sq_pos hv (by decide)).ne'

/-- On `Ico (dihedralAngle v 2 3) (sforzaDegenerationAngle v)`, the determinant of
`sforzaAngleMatrix (faceGramMatrix v) t` is strictly negative. -/
theorem det_sforzaAngleMatrix_neg (hv : IsNondegenerateSimplex v)
    {t : ℝ} (ht : t ∈ Set.Ico (dihedralAngle v 2 3) (sforzaDegenerationAngle v)) :
    (sforzaAngleMatrix (faceGramMatrix v) t).det < 0 := by
  set G0 := faceGramMatrix v
  have h1 := one_sub_faceGramMatrix_sq_pos hv (by decide : (0 : Fin 4) ≠ 1)
  have hθ := dihedralAngle_mem_Ioo (by decide : 2 ≤ 3) hv (by decide : (2 : Fin 4) ≠ 3)
  have ht₀ := sforzaDegenerationAngle_lt_pi hv
  have hc23_gt : Real.sqrt (G0.cofactor 2 2 * G0.cofactor 3 3) <
      (sforzaAngleMatrix G0 t).cofactor 2 3 := by
    have hcos := Real.strictAntiOn_cos ⟨le_trans hθ.1.le ht.1, le_trans ht.2.le ht₀.le⟩
      ⟨le_trans hθ.1.le (le_trans ht.1 ht.2.le), ht₀.le⟩ ht.2
    rw [← cofactor_sforzaAngleMatrix_two_three_degenerationAngle hv,
      cofactor_sforzaAngleMatrix_two_three, cofactor_sforzaAngleMatrix_two_three]; nlinarith
  have hjac := Matrix.jacobi_unitDiagSymm4_two_three (G0 0 1) (G0 0 2) (G0 0 3) (G0 1 2) (G0 1 3)
    (-Real.cos t)
  dsimp only at hjac
  rw [← sforzaAngleMatrix_def, cofactor_sforzaAngleMatrix_two_two hv,
    cofactor_sforzaAngleMatrix_three_three hv] at hjac
  have hsq := pow_lt_pow_left₀ hc23_gt (Real.sqrt_nonneg _) two_ne_zero
  rw [Real.sq_sqrt (mul_pos (cofactor_faceGramMatrix_pos hv 2 2)
    (cofactor_faceGramMatrix_pos hv 3 3)).le] at hsq; nlinarith

end SforzaRoot

/-! ### 2. Cofactor positivity across the deformation interval -/

section CofactorPositivity

private lemma differentiable_cofactor_sforzaAngleMatrix (G0 : Matrix (Fin 4) (Fin 4) ℝ)
    (i j : Fin 4) : Differentiable ℝ (fun t : ℝ ↦ (sforzaAngleMatrix G0 t).cofactor i j) := by
  have hentry (a b : Fin 4) : Differentiable ℝ (fun t : ℝ ↦ sforzaAngleMatrix G0 t a b) := by
    fin_cases a <;> fin_cases b <;> simp
  simp only [Matrix.cofactor_eq_sign_mul_minor_det, Matrix.det_fin_three, Matrix.submatrix_apply]
  fun_prop

private lemma continuous_cofactor_sforzaAngleMatrix (G0 : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    Continuous (fun t : ℝ ↦ (sforzaAngleMatrix G0 t).cofactor i j) :=
  (differentiable_cofactor_sforzaAngleMatrix G0 i j).continuous

private lemma continuous_det_sforzaAngleMatrix (G0 : Matrix (Fin 4) (Fin 4) ℝ) :
    Continuous (fun t : ℝ ↦ (sforzaAngleMatrix G0 t).det) := by
  simp only [sforzaAngleMatrix_def, Matrix.det_unitDiagSymm4]; fun_prop

variable {v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))}

private lemma cofactor_sforzaAngleMatrix_zero_zero_degenerationAngle_pos
    (hv : IsNondegenerateSimplex v) :
    0 < (sforzaAngleMatrix (faceGramMatrix v) (sforzaDegenerationAngle v)).cofactor 0 0 := by
  set G0 := faceGramMatrix v; set θ := dihedralAngle v 2 3; set t₀ := sforzaDegenerationAngle v
  set G := sforzaAngleMatrix G0 t₀; set x₁ := -Real.cos θ; set x₂ := -Real.cos t₀
  have hθ := dihedralAngle_mem_Ioo (by decide : 2 ≤ 3) hv (by decide : (2 : Fin 4) ≠ 3)
  have hlt := dihedralAngle_lt_sforzaDegenerationAngle hv
  have hx_lt : x₁ < x₂ := by
    linarith [Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩
      ⟨le_trans hθ.1.le hlt.le, (sforzaDegenerationAngle_lt_pi hv).le⟩ hlt]
  have hc33 := cofactor_faceGramMatrix_pos hv 3 3
  have hjac := Matrix.jacobi_unitDiagSymm4_zero_three (G0 0 1) (G0 0 2) (G0 0 3) (G0 1 2)
    (G0 1 3) x₂
  dsimp only at hjac
  rw [← sforzaAngleMatrix_def, cofactor_sforzaAngleMatrix_three_three hv,
    det_sforzaAngleMatrix_degenerationAngle hv, zero_mul] at hjac
  refine lt_of_le_of_ne (by nlinarith [sq_nonneg (G.cofactor 0 3)]) fun h0 ↦ ?_
  have hc03 : G.cofactor 0 3 = 0 := by
    rw [← h0, zero_mul, zero_sub, neg_eq_zero] at hjac; exact sq_eq_zero_iff.mp hjac
  have hrel : (G0 0 2 - G0 0 1 * G0 1 2) * G.cofactor 0 3 + (1 - G0 1 2 ^ 2) * G.cofactor 2 3 =
      (G0 1 2 * G0 1 3 - x₂) * G.cofactor 3 3 := by
    dsimp only [G]; rw [sforzaAngleMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_three,
      Matrix.cofactor_unitDiagSymm4_two_three, Matrix.cofactor_unitDiagSymm4_three_three]; ring
  rw [hc03, mul_zero, zero_add, cofactor_sforzaAngleMatrix_three_three hv,
    cofactor_sforzaAngleMatrix_two_three_degenerationAngle hv] at hrel
  have hslope : 0 < G0 1 2 * G0 1 3 - x₂ := by
    nlinarith [one_sub_faceGramMatrix_sq_pos hv (by decide : (1 : Fin 4) ≠ 2),
      Real.sqrt_pos.mpr (mul_pos (cofactor_faceGramMatrix_pos hv 2 2) hc33)]
  have hexp : G0.cofactor 0 0 =
      G.cofactor 0 0 + 2 * (G0 1 2 * G0 1 3 - x₂) * (x₁ - x₂) - (x₁ - x₂) ^ 2 := by
    dsimp only [G0, G]
    conv_lhs => rw [← sforzaAngleMatrix_faceGramMatrix_self hv]
    rw [sforzaAngleMatrix_def, sforzaAngleMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_zero,
      Matrix.cofactor_unitDiagSymm4_zero_zero]; dsimp only [x₁, x₂, θ]; ring
  nlinarith [cofactor_faceGramMatrix_pos hv 0 0, sq_nonneg (x₁ - x₂)]

private lemma cofactor_sforzaAngleMatrix_one_one_degenerationAngle_pos
    (hv : IsNondegenerateSimplex v) :
    0 < (sforzaAngleMatrix (faceGramMatrix v) (sforzaDegenerationAngle v)).cofactor 1 1 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have ⟨hσ0, hσ1, hσ2, hσ3⟩ : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3 := by decide
  have hsub (G : Matrix (Fin 4) (Fin 4) ℝ) (hS : G.IsSymm) (t : ℝ) :
      sforzaAngleMatrix (G.submatrix σ σ) t = (sforzaAngleMatrix G t).submatrix σ σ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, hσ0, hσ1, hσ2, hσ3, hS.apply 0 1]
  have hang : sforzaDegenerationAngle (v ∘ σ) = sforzaDegenerationAngle v := by
    rw [sforzaDegenerationAngle_def, sforzaDegenerationAngle_def, sforzaDegenerationCos_def,
      sforzaDegenerationCos_def, faceGramMatrix_comp_perm, Matrix.cofactor_submatrix_equiv_self]
    simp only [Matrix.submatrix_apply, hσ0, hσ1, hσ2, hσ3, (isSymm_faceGramMatrix v).apply 0 1]
    congr 1; ring
  have h0 := cofactor_sforzaAngleMatrix_zero_zero_degenerationAngle_pos
    ((isNondegenerateSimplex_comp_perm σ).mpr hv)
  rwa [hang, faceGramMatrix_comp_perm, hsub _ (isSymm_faceGramMatrix v),
    Matrix.cofactor_submatrix_equiv_self, Matrix.submatrix_apply, hσ0] at h0

private lemma concave_quad_pos {a b x₁ x x₂ : ℝ} (h1 : x₁ ≤ x) (h2 : x ≤ x₂) (hlt : x₁ < x₂)
    (hp1 : 0 < a - x₁ ^ 2 + b * x₁) (hp2 : 0 < a - x₂ ^ 2 + b * x₂) :
    0 < a - x ^ 2 + b * x := by
  have hd : 0 < x₂ - x₁ := sub_pos.mpr hlt
  have hcomb : (x₂ - x₁) * (a - x ^ 2 + b * x) = (x₂ - x) * (a - x₁ ^ 2 + b * x₁) +
      (x - x₁) * (a - x₂ ^ 2 + b * x₂) + (x₂ - x₁) * (x - x₁) * (x₂ - x) := by ring
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · exact hp1
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2) hp1.le, mul_pos (sub_pos.mpr h1') hp2,
      mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr h1)) (sub_nonneg.mpr h2)]

/-- All four diagonal cofactors of `sforzaAngleMatrix (faceGramMatrix v) t` are strictly positive
across the entire closed deformation interval `[dihedralAngle v 2 3, sforzaDegenerationAngle v]`. -/
theorem cofactor_sforzaAngleMatrix_diag_pos (hv : IsNondegenerateSimplex v)
    {t : ℝ} (ht : t ∈ Set.Icc (dihedralAngle v 2 3) (sforzaDegenerationAngle v)) (i : Fin 4) :
    0 < (sforzaAngleMatrix (faceGramMatrix v) t).cofactor i i := by
  set θ := dihedralAngle v 2 3; set t₀ := sforzaDegenerationAngle v
  have hθ := dihedralAngle_mem_Ioo (by decide : 2 ≤ 3) hv (by decide : (2 : Fin 4) ≠ 3)
  have hlt := dihedralAngle_lt_sforzaDegenerationAngle hv
  have ht₀ := sforzaDegenerationAngle_lt_pi hv; have hca := Real.strictAntiOn_cos.antitoneOn
  have hm : θ ∈ Set.Icc 0 Real.pi ∧ t ∈ Set.Icc 0 Real.pi ∧ t₀ ∈ Set.Icc 0 Real.pi :=
    ⟨⟨hθ.1.le, hθ.2.le⟩, ⟨hθ.1.le.trans ht.1, ht.2.trans ht₀.le⟩, ⟨hθ.1.le.trans hlt.le, ht₀.le⟩⟩
  have hx1 : -Real.cos θ ≤ -Real.cos t := by linarith [hca hm.1 hm.2.1 ht.1]
  have hx2 : -Real.cos t ≤ -Real.cos t₀ := by linarith [hca hm.2.1 hm.2.2 ht.2]
  have hxlt : -Real.cos θ < -Real.cos t₀ := by linarith [Real.strictAntiOn_cos hm.1 hm.2.2 hlt]
  match i with
  | 0 =>
    have hs := sforzaAngleMatrix_faceGramMatrix_self hv ▸ cofactor_faceGramMatrix_pos hv 0 0
    have he := cofactor_sforzaAngleMatrix_zero_zero_degenerationAngle_pos hv
    rw [sforzaAngleMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_zero] at hs he ⊢
    exact concave_quad_pos hx1 hx2 hxlt hs he
  | 1 =>
    have hs := sforzaAngleMatrix_faceGramMatrix_self hv ▸ cofactor_faceGramMatrix_pos hv 1 1
    have he := cofactor_sforzaAngleMatrix_one_one_degenerationAngle_pos hv
    rw [sforzaAngleMatrix_def, Matrix.cofactor_unitDiagSymm4_one_one] at hs he ⊢
    exact concave_quad_pos hx1 hx2 hxlt hs he
  | 2 => rw [cofactor_sforzaAngleMatrix_two_two hv]; exact cofactor_faceGramMatrix_pos hv 2 2
  | 3 => rw [cofactor_sforzaAngleMatrix_three_three hv]; exact cofactor_faceGramMatrix_pos hv 3 3

private lemma pos_on_Icc_of_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn f (Set.Icc a b))
    (ha : 0 < f a) (hne : ∀ t ∈ Set.Icc a b, f t ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 < f t := by
  by_contra hle; push Not at hle
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht.1
    (hcont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨(lt_of_le_of_ne hle (hne t ht)).le, ha.le⟩
  exact hne c ⟨hc.1, le_trans hc.2 ht.2⟩ hfc

/-- Across the closed deformation interval `[dihedralAngle v 2 3, sforzaDegenerationAngle v]`, the
complementary `(0, 1)`-cofactor strictly dominates `√(-det G(t)) * sin t ≥ 0`. -/
theorem cofactor_sforzaAngleMatrix_zero_one_gt (hv : IsNondegenerateSimplex v)
    {t : ℝ} (ht : t ∈ Set.Icc (dihedralAngle v 2 3) (sforzaDegenerationAngle v)) :
    Real.sqrt (-(sforzaAngleMatrix (faceGramMatrix v) t).det) * Real.sin t <
      (sforzaAngleMatrix (faceGramMatrix v) t).cofactor 0 1 := by
  set G0 := faceGramMatrix v
  have hdet_nonpos (s) (hs : s ∈ Set.Icc (dihedralAngle v 2 3) (sforzaDegenerationAngle v)) :
      (sforzaAngleMatrix G0 s).det ≤ 0 := (eq_or_lt_of_le hs.2).elim
    (fun h ↦ by rw [h, det_sforzaAngleMatrix_degenerationAngle hv])
    fun h ↦ (det_sforzaAngleMatrix_neg hv ⟨hs.1, h⟩).le
  have hsq_gt (s) (hs : s ∈ Set.Icc (dihedralAngle v 2 3) (sforzaDegenerationAngle v)) :
      (-(sforzaAngleMatrix G0 s).det) * Real.sin s ^ 2 <
        (sforzaAngleMatrix G0 s).cofactor 0 1 ^ 2 := by
    have hjac := Matrix.jacobi_unitDiagSymm4_zero_one (G0 0 1) (G0 0 2) (G0 0 3) (G0 1 2) (G0 1 3)
      (-Real.cos s)
    dsimp only at hjac
    rw [← sforzaAngleMatrix_def, show 1 - (-Real.cos s) ^ 2 = Real.sin s ^ 2 by
      linear_combination -Real.sin_sq_add_cos_sq s] at hjac
    nlinarith [cofactor_sforzaAngleMatrix_diag_pos hv hs 0,
      cofactor_sforzaAngleMatrix_diag_pos hv hs 1]
  have hc01_pos : 0 < (sforzaAngleMatrix G0 t).cofactor 0 1 :=
    pos_on_Icc_of_ne_zero (continuous_cofactor_sforzaAngleMatrix G0 0 1).continuousOn
      (by rw [sforzaAngleMatrix_faceGramMatrix_self hv]; exact cofactor_faceGramMatrix_pos hv 0 1)
      (fun s hs h0 ↦ by have hgt := hsq_gt s hs; rw [h0] at hgt
                        nlinarith [hdet_nonpos s hs, sq_nonneg (Real.sin s)]) ht
  refine lt_of_pow_lt_pow_left₀ 2 hc01_pos.le ?_
  rw [mul_pow, Real.sq_sqrt (neg_nonneg.mpr (hdet_nonpos t ht))]; exact hsq_gt t ht

/-- On the half-open interval `Ico (dihedralAngle v 2 3) (sforzaDegenerationAngle v)`, every entry
of the cofactor matrix `(sforzaAngleMatrix (faceGramMatrix v) t).cofactor` is strictly positive. -/
theorem cofactor_sforzaAngleMatrix_pos (hv : IsNondegenerateSimplex v)
    {t : ℝ} (ht : t ∈ Set.Ico (dihedralAngle v 2 3) (sforzaDegenerationAngle v)) (i j : Fin 4) :
    0 < (sforzaAngleMatrix (faceGramMatrix v) t).cofactor i j := by
  by_cases hij : i = j
  · subst hij; exact cofactor_sforzaAngleMatrix_diag_pos hv ⟨ht.1, ht.2.le⟩ i
  · set G0 := faceGramMatrix v
    have hθ := dihedralAngle_mem_Ioo (by decide : 2 ≤ 3) hv (by decide : (2 : Fin 4) ≠ 3)
    have hne1 := finFourCompl_ne_left hij; have hne2 := finFourCompl_ne_right hij
    refine pos_on_Icc_of_ne_zero (continuous_cofactor_sforzaAngleMatrix G0 i j).continuousOn
      (by rw [sforzaAngleMatrix_faceGramMatrix_self hv]; exact cofactor_faceGramMatrix_pos hv i j)
      (fun s hs h0 ↦ ?_) ⟨ht.1, le_rfl⟩
    have hs' : s ∈ Set.Ico (dihedralAngle v 2 3) (sforzaDegenerationAngle v) :=
      ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hjac := jacobi_cofactor_pair_eq (isSymm_sforzaAngleMatrix G0 s)
      (sforzaAngleMatrix_diag G0 s) hij (finFourCompl_fst_ne_snd hij) hne1.1 hne1.2 hne2.1 hne2.2
    rw [h0] at hjac
    nlinarith [mul_pos (cofactor_sforzaAngleMatrix_diag_pos hv ⟨hs'.1, hs'.2.le⟩ i)
        (cofactor_sforzaAngleMatrix_diag_pos hv ⟨hs'.1, hs'.2.le⟩ j),
      mul_neg_of_neg_of_pos (det_sforzaAngleMatrix_neg hv hs') (one_sub_sforzaAngleMatrix_sq_pos hv
        ⟨lt_of_lt_of_le hθ.1 hs'.1, lt_trans hs'.2 (sforzaDegenerationAngle_lt_pi hv)⟩
        (finFourCompl_fst_ne_snd hij))]

end CofactorPositivity

/-! ### 3. Sforza integrand and continuity -/

section SforzaIntegrand

/-- Sforza's integrand for the `(2, 3)` face-angle deformation of `G`:
`(1 / 4) * log ((c_{01}(t) - √(-det G(t)) * sin t) / (c_{01}(t) + √(-det G(t)) * sin t))`,
using the complementary `(0, 1)`-cofactor of `G(t) = sforzaAngleMatrix G t`. -/
noncomputable def sforzaIntegrand (G : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.log
    (((sforzaAngleMatrix G t).cofactor 0 1 -
        Real.sqrt (-(sforzaAngleMatrix G t).det) * Real.sin t) /
      ((sforzaAngleMatrix G t).cofactor 0 1 +
        Real.sqrt (-(sforzaAngleMatrix G t).det) * Real.sin t))

/-- Definitional equation for `sforzaIntegrand`. -/
theorem sforzaIntegrand_def (G : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) :
    sforzaIntegrand G t = (1 / 4 : ℝ) * Real.log
      (((sforzaAngleMatrix G t).cofactor 0 1 -
          Real.sqrt (-(sforzaAngleMatrix G t).det) * Real.sin t) /
        ((sforzaAngleMatrix G t).cofactor 0 1 +
          Real.sqrt (-(sforzaAngleMatrix G t).det) * Real.sin t)) := by rfl

@[simp, grind =] theorem sforzaIntegrand_zero (G : Matrix (Fin 4) (Fin 4) ℝ) :
    sforzaIntegrand G 0 = 0 := by simp [sforzaIntegrand_def]

/-- `sforzaIntegrand (faceGramMatrix v)` is continuous on the closed deformation interval
`[dihedralAngle v 2 3, sforzaDegenerationAngle v]`. -/
theorem continuousOn_sforzaIntegrand
    {v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))} (hv : IsNondegenerateSimplex v) :
    ContinuousOn (sforzaIntegrand (faceGramMatrix v))
      (Set.Icc (dihedralAngle v 2 3) (sforzaDegenerationAngle v)) := by
  set G0 := faceGramMatrix v
  have hθ := dihedralAngle_mem_Ioo (by decide : 2 ≤ 3) hv (by decide : (2 : Fin 4) ≠ 3)
  have hc01 := continuous_cofactor_sforzaAngleMatrix G0 0 1
  have hrad : Continuous (fun t ↦ Real.sqrt (-(sforzaAngleMatrix G0 t).det) * Real.sin t) :=
    (Real.continuous_sqrt.comp (continuous_det_sforzaAngleMatrix G0).neg).mul Real.continuous_sin
  have hbounds (t) (ht : t ∈ Set.Icc (dihedralAngle v 2 3) (sforzaDegenerationAngle v)) :
      0 < (sforzaAngleMatrix G0 t).cofactor 0 1 - Real.sqrt (-(sforzaAngleMatrix G0 t).det) *
          Real.sin t ∧
      0 < (sforzaAngleMatrix G0 t).cofactor 0 1 + Real.sqrt (-(sforzaAngleMatrix G0 t).det) *
          Real.sin t := by
    have hgt := cofactor_sforzaAngleMatrix_zero_one_gt hv ht
    have hnn := mul_nonneg (Real.sqrt_nonneg (-(sforzaAngleMatrix G0 t).det))
      (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hθ.1 ht.1)
        (lt_of_le_of_lt ht.2 (sforzaDegenerationAngle_lt_pi hv))).le
    exact ⟨by linarith, by linarith⟩
  refine (continuousOn_const.mul <| ContinuousOn.log
    ((hc01.continuousOn.sub hrad.continuousOn).div (hc01.continuousOn.add hrad.continuousOn)
      fun t ht ↦ (hbounds t ht).2.ne')
    fun t ht ↦ (div_pos (hbounds t ht).1 (hbounds t ht).2).ne').congr fun t _ ↦
      sforzaIntegrand_def G0 t

end SforzaIntegrand

/-! ### 4. Polar edge family, Schläfli derivative, degeneration limit, and Sforza's theorem -/

section SforzaProof

private noncomputable def polarEdgeMatrix (G : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦ G.cofactor i j / Real.sqrt (G.cofactor i i * G.cofactor j j)

private lemma isSymm_polarEdgeMatrix {G : Matrix (Fin 4) (Fin 4) ℝ} (hS : G.IsSymm) :
    (polarEdgeMatrix G).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, polarEdgeMatrix, hS.cofactor_apply j i, mul_comm]

private lemma polarEdgeMatrix_diag {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : ∀ i : Fin 4, 0 < G.cofactor i i) (i : Fin 4) : polarEdgeMatrix G i i = 1 := by
  simp only [polarEdgeMatrix, Real.sqrt_mul_self (hC i).le, div_self (hC i).ne']

private lemma polarEdgeMatrix_eq_diag_mul {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : ∀ i : Fin 4, 0 < G.cofactor i i) :
    polarEdgeMatrix G = Matrix.diagonal (fun i ↦ (Real.sqrt (G.cofactor i i))⁻¹) * G.cofactor *
      Matrix.diagonal (fun i ↦ (Real.sqrt (G.cofactor i i))⁻¹) := by
  ext i j; simp only [polarEdgeMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Real.sqrt_mul (hC i).le, div_eq_mul_inv, mul_inv]; ring

private lemma det_polarEdgeMatrix {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : ∀ i : Fin 4, 0 < G.cofactor i i) :
    (polarEdgeMatrix G).det =
      G.det ^ 3 / (G.cofactor 0 0 * G.cofactor 1 1 * G.cofactor 2 2 * G.cofactor 3 3) := by
  rw [polarEdgeMatrix_eq_diag_mul hC, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_cofactor, Fintype.card_fin]
  norm_num only; rw [Fin.prod_univ_four]
  have hsq (i : Fin 4) : (Real.sqrt (G.cofactor i i))⁻¹ ^ 2 = (G.cofactor i i)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (hC i).le]
  calc _ = G.det ^ 3 * ((Real.sqrt (G.cofactor 0 0))⁻¹ ^ 2 * (Real.sqrt (G.cofactor 1 1))⁻¹ ^ 2 *
        (Real.sqrt (G.cofactor 2 2))⁻¹ ^ 2 * (Real.sqrt (G.cofactor 3 3))⁻¹ ^ 2) := by ring
    _ = _ := by rw [hsq 0, hsq 1, hsq 2, hsq 3]; field_simp [(hC 0).ne', (hC 1).ne', (hC 2).ne',
        (hC 3).ne']

private lemma cofactor_polarEdgeMatrix {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hS : G.IsSymm) (hDet : G.det ≠ 0) (hC : ∀ i : Fin 4, 0 < G.cofactor i i) (i j : Fin 4) :
    (polarEdgeMatrix G).cofactor i j =
      (G.det ^ 2 / (G.cofactor 0 0 * G.cofactor 1 1 * G.cofactor 2 2 * G.cofactor 3 3)) *
        Real.sqrt (G.cofactor i i) * Real.sqrt (G.cofactor j j) * G i j := by
  set D := Matrix.diagonal (fun k : Fin 4 ↦ (Real.sqrt (G.cofactor k k))⁻¹)
  set Dinv := Matrix.diagonal (fun k : Fin 4 ↦ Real.sqrt (G.cofactor k k))
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext k; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hC k)).ne'
  have hdetE_ne : (polarEdgeMatrix G).det ≠ 0 := by
    rw [det_polarEdgeMatrix hC]; exact div_ne_zero (pow_ne_zero 3 hDet)
      (mul_pos (mul_pos (mul_pos (hC 0) (hC 1)) (hC 2)) (hC 3)).ne'
  have hEinv : (polarEdgeMatrix G)⁻¹ = (G.det)⁻¹ • (Dinv * G * Dinv) := by
    refine Matrix.inv_eq_right_inv ?_
    have hG : G.cofactor * G = G.det • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      rw [Matrix.cofactor_eq_adjugate_of_isSymm hS, Matrix.adjugate_mul]
    rw [polarEdgeMatrix_eq_diag_mul hC, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D Dinv, hDD, Matrix.one_mul, ← Matrix.mul_assoc G.cofactor G, hG,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hDD, smul_smul, inv_mul_cancel₀ hDet,
      one_smul]
  have hcofE : (polarEdgeMatrix G).cofactor = (polarEdgeMatrix G).det • (polarEdgeMatrix G)⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdetE_ne, one_smul,
      Matrix.cofactor_eq_adjugate_of_isSymm (isSymm_polarEdgeMatrix hS)]
  rw [hcofE, hEinv, det_polarEdgeMatrix hC, smul_smul, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  field_simp [hDet, (hC 0).ne', (hC 1).ne', (hC 2).ne', (hC 3).ne']

private lemma matrixFaceAngle_polarEdgeMatrix {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hS : G.IsSymm) (hDiag : ∀ i : Fin 4, G i i = 1) (hDet : G.det ≠ 0)
    (hC : ∀ i : Fin 4, 0 < G.cofactor i i) (i j : Fin 4) :
    matrixFaceAngle (polarEdgeMatrix G) i j = Real.arccos (-G i j) := by
  set κ := G.det ^ 2 / (G.cofactor 0 0 * G.cofactor 1 1 * G.cofactor 2 2 * G.cofactor 3 3)
  have hκ : 0 < κ := div_pos (sq_pos_of_ne_zero hDet)
    (mul_pos (mul_pos (mul_pos (hC 0) (hC 1)) (hC 2)) (hC 3))
  have hsi := Real.sqrt_pos.mpr (hC i); have hsj := Real.sqrt_pos.mpr (hC j)
  rw [matrixFaceAngle_def, cofactor_polarEdgeMatrix hS hDet hC i j,
    cofactor_polarEdgeMatrix hS hDet hC i i, cofactor_polarEdgeMatrix hS hDet hC j j,
    hDiag i, hDiag j, mul_one, mul_one,
    show (κ * Real.sqrt (G.cofactor i i) * Real.sqrt (G.cofactor i i)) *
        (κ * Real.sqrt (G.cofactor j j) * Real.sqrt (G.cofactor j j)) =
        (κ * Real.sqrt (G.cofactor i i) * Real.sqrt (G.cofactor j j)) ^ 2 by ring,
    Real.sqrt_sq (mul_pos (mul_pos hκ hsi) hsj).le]
  congr 1; field_simp [hκ.ne', hsi.ne', hsj.ne']; dsimp only [κ]; ring

variable {v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))}

private lemma one_lt_polarEdgeMatrix_sforzaAngleMatrix (hv : IsNondegenerateSimplex v)
    {t : ℝ} (ht : t ∈ Set.Ico (dihedralAngle v 2 3) (sforzaDegenerationAngle v))
    {i j : Fin 4} (hij : i ≠ j) :
    1 < polarEdgeMatrix (sforzaAngleMatrix (faceGramMatrix v) t) i j := by
  set G0 := faceGramMatrix v; set G := sforzaAngleMatrix G0 t
  have hθ := dihedralAngle_mem_Ioo (by decide : 2 ≤ 3) hv (by decide : (2 : Fin 4) ≠ 3)
  have hprod := mul_pos (cofactor_sforzaAngleMatrix_diag_pos hv ⟨ht.1, ht.2.le⟩ i)
    (cofactor_sforzaAngleMatrix_diag_pos hv ⟨ht.1, ht.2.le⟩ j)
  have hjac := jacobi_cofactor_pair_eq (isSymm_sforzaAngleMatrix G0 t)
    (sforzaAngleMatrix_diag G0 t) hij (finFourCompl_fst_ne_snd hij)
    (finFourCompl_ne_left hij).1 (finFourCompl_ne_left hij).2
    (finFourCompl_ne_right hij).1 (finFourCompl_ne_right hij).2
  have hsq : G.cofactor i i * G.cofactor j j < G.cofactor i j ^ 2 := by
    nlinarith [mul_neg_of_neg_of_pos (det_sforzaAngleMatrix_neg hv ht)
      (one_sub_sforzaAngleMatrix_sq_pos hv
        ⟨lt_of_lt_of_le hθ.1 ht.1, lt_trans ht.2 (sforzaDegenerationAngle_lt_pi hv)⟩
        (finFourCompl_fst_ne_snd hij))]
  rw [polarEdgeMatrix, one_lt_div (Real.sqrt_pos.mpr hprod)]
  refine lt_of_pow_lt_pow_left₀ 2 (cofactor_sforzaAngleMatrix_pos hv ht i j).le ?_
  rwa [Real.sq_sqrt hprod.le]

private lemma one_le_polarEdgeMatrix_sforzaAngleMatrix (hv : IsNondegenerateSimplex v)
    {t : ℝ} (ht : t ∈ Set.Ico (dihedralAngle v 2 3) (sforzaDegenerationAngle v)) (i j : Fin 4) :
    1 ≤ polarEdgeMatrix (sforzaAngleMatrix (faceGramMatrix v) t) i j :=
  (eq_or_ne i j).elim (fun h ↦ h ▸ (polarEdgeMatrix_diag (fun k ↦
      cofactor_sforzaAngleMatrix_diag_pos hv ⟨ht.1, ht.2.le⟩ k) i).ge)
    fun h ↦ (one_lt_polarEdgeMatrix_sforzaAngleMatrix hv ht h).le

private lemma neg_half_arcosh_polarEdge_eq_sforzaIntegrand (hv : IsNondegenerateSimplex v)
    {t : ℝ} (ht : t ∈ Set.Ico (dihedralAngle v 2 3) (sforzaDegenerationAngle v)) :
    -(1 / 2 : ℝ) * Real.arcosh (polarEdgeMatrix (sforzaAngleMatrix (faceGramMatrix v) t) 0 1) =
      sforzaIntegrand (faceGramMatrix v) t := by
  set G0 := faceGramMatrix v; set G := sforzaAngleMatrix G0 t
  set x := polarEdgeMatrix G 0 1; set A := G.cofactor 0 1; set B := Real.sqrt (-G.det) * Real.sin t
  have hθ := dihedralAngle_mem_Ioo (by decide : 2 ≤ 3) hv (by decide : (2 : Fin 4) ≠ 3)
  have hdet_neg := det_sforzaAngleMatrix_neg hv ht
  have hprod := mul_pos (cofactor_sforzaAngleMatrix_diag_pos hv ⟨ht.1, ht.2.le⟩ 0)
    (cofactor_sforzaAngleMatrix_diag_pos hv ⟨ht.1, ht.2.le⟩ 1)
  have hAB : B < A := cofactor_sforzaAngleMatrix_zero_one_gt hv ⟨ht.1, ht.2.le⟩
  have hB_pos : 0 < B := mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hdet_neg))
    (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hθ.1 ht.1)
      (lt_trans ht.2 (sforzaDegenerationAngle_lt_pi hv)))
  have hjac : G.cofactor 0 0 * G.cofactor 1 1 = A ^ 2 - B ^ 2 := by
    have h := Matrix.jacobi_unitDiagSymm4_zero_one (G0 0 1) (G0 0 2) (G0 0 3) (G0 1 2) (G0 1 3)
      (-Real.cos t)
    dsimp only at h
    rw [← sforzaAngleMatrix_def, show 1 - (-Real.cos t) ^ 2 = Real.sin t ^ 2 by
      linear_combination -Real.sin_sq_add_cos_sq t] at h
    have hBsq : B ^ 2 = (-G.det) * Real.sin t ^ 2 := by
      dsimp only [B]; rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hdet_neg).le]
    dsimp only [A]; linarith
  have hsq_eq : (x + Real.sqrt (x ^ 2 - 1)) ^ 2 = (A + B) / (A - B) := by
    have hrad : Real.sqrt (x ^ 2 - 1) = B / Real.sqrt (G.cofactor 0 0 * G.cofactor 1 1) := by
      rw [show x ^ 2 - 1 = B ^ 2 / (G.cofactor 0 0 * G.cofactor 1 1) by
          dsimp only [x, polarEdgeMatrix]; rw [div_pow, Real.sq_sqrt hprod.le, hjac]
          change A ^ 2 / (A ^ 2 - B ^ 2) - 1 = B ^ 2 / (A ^ 2 - B ^ 2)
          field_simp [show A ^ 2 - B ^ 2 ≠ 0 by linarith]; ring,
        Real.sqrt_div (sq_nonneg B), Real.sqrt_sq hB_pos.le]
    rw [hrad]; dsimp only [x, polarEdgeMatrix]; rw [← add_div, div_pow, Real.sq_sqrt hprod.le, hjac]
    change (A + B) ^ 2 / (A ^ 2 - B ^ 2) = (A + B) / (A - B)
    field_simp [(sub_pos.mpr hAB).ne', (by linarith : 0 < A + B).ne',
      show A ^ 2 - B ^ 2 ≠ 0 by linarith]; ring
  have hlog_sq : 2 * Real.arcosh x = -Real.log ((A - B) / (A + B)) := by
    rw [← Real.log_inv, inv_div, ← hsq_eq, Real.log_pow,
      ← Real.exp_arcosh (one_lt_polarEdgeMatrix_sforzaAngleMatrix hv ht (by decide)).le,
      Real.log_exp]; ring
  rw [sforzaIntegrand_def]
  change -(1 / 2 : ℝ) * Real.arcosh x = (1 / 4 : ℝ) * Real.log ((A - B) / (A + B)); linarith

private lemma hasDerivAt_projSimplexVolume_polarEdge (hv : IsNondegenerateSimplex v)
    {t : ℝ} (ht : t ∈ Set.Ico (dihedralAngle v 2 3) (sforzaDegenerationAngle v)) :
    HasDerivAt
      (fun s ↦ projSimplexVolume (polarEdgeMatrix (sforzaAngleMatrix (faceGramMatrix v) s)))
      (sforzaIntegrand (faceGramMatrix v) t) t := by
  set G0 := faceGramMatrix v
  set E : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ polarEdgeMatrix (sforzaAngleMatrix G0 s)
  have hθ := dihedralAngle_mem_Ioo (by decide : 2 ≤ 3) hv (by decide : (2 : Fin 4) ≠ 3)
  have hdet_neg := det_sforzaAngleMatrix_neg hv ht
  have hC (i : Fin 4) := cofactor_sforzaAngleMatrix_diag_pos hv ⟨ht.1, ht.2.le⟩ i
  have hCprod := mul_pos (mul_pos (mul_pos (hC 0) (hC 1)) (hC 2)) (hC 3)
  have hDiffE (i j : Fin 4) : DifferentiableAt ℝ (fun s ↦ E s i j) t :=
    (differentiable_cofactor_sforzaAngleMatrix G0 i j t).div
      (((differentiable_cofactor_sforzaAngleMatrix G0 i i t).mul
        (differentiable_cofactor_sforzaAngleMatrix G0 j j t)).sqrt (mul_pos (hC i) (hC j)).ne')
      (Real.sqrt_pos.mpr (mul_pos (hC i) (hC j))).ne'
  let dE : Matrix (Fin 4) (Fin 4) ℝ := fun i j ↦ deriv (fun s ↦ E s i j) t
  have hDetE : (E t).det < 0 := by
    rw [det_polarEdgeMatrix hC]
    exact div_neg_of_neg_of_pos (Odd.pow_neg (by decide) hdet_neg) hCprod
  have hCofE (i : Fin 4) : 0 < (E t).cofactor i i := by
    rw [cofactor_polarEdgeMatrix (isSymm_sforzaAngleMatrix G0 t) hdet_neg.ne hC i i,
      sforzaAngleMatrix_diag G0 t i, mul_one]
    exact mul_pos (mul_pos (div_pos (sq_pos_of_ne_zero hdet_neg.ne) hCprod)
      (Real.sqrt_pos.mpr (hC i))) (Real.sqrt_pos.mpr (hC i))
  have hEvGood : ∀ᶠ s in 𝓝 t, (sforzaAngleMatrix G0 s).det ≠ 0 ∧
      (∀ i : Fin 4, 0 < (sforzaAngleMatrix G0 s).cofactor i i) ∧ s ∈ Set.Ioo (0 : ℝ) Real.pi := by
    have h2 (i : Fin 4) := (continuous_cofactor_sforzaAngleMatrix G0 i i).continuousAt.eventually
      (Ioi_mem_nhds (hC i))
    filter_upwards [(continuous_det_sforzaAngleMatrix G0).continuousAt.eventually_ne hdet_neg.ne,
      h2 0, h2 1, h2 2, h2 3, Ioo_mem_nhds (lt_of_lt_of_le hθ.1 ht.1)
        (lt_trans ht.2 (sforzaDegenerationAngle_lt_pi hv))] with s hs1 hc0 hc1 hc2 hc3 hs3
    exact ⟨hs1, fun i ↦ by fin_cases i <;> assumption, hs3⟩
  have hConst (i j : Fin 4) (h : ∀ s, sforzaAngleMatrix G0 s i j = G0 i j) :
      HasDerivAt (fun s ↦ matrixFaceAngle (E s) i j) 0 t :=
    (hasDerivAt_const t (Real.arccos (-G0 i j))).congr_of_eventuallyEq <| by
      filter_upwards [hEvGood] with s ⟨hd, hCs, _⟩
      rw [matrixFaceAngle_polarEdgeMatrix (isSymm_sforzaAngleMatrix G0 s)
        (sforzaAngleMatrix_diag G0 s) hd hCs, h s]
  refine (hasDerivAt_projSimplexVolume_single_angle_two_three (E := E) (dE := dE) (s₀ := t) (r := 1)
    (isSymm_polarEdgeMatrix (isSymm_sforzaAngleMatrix G0 t))
    (by ext i j; exact congrFun (congrArg deriv (funext fun s ↦ (isSymm_polarEdgeMatrix
      (isSymm_sforzaAngleMatrix G0 s)).apply i j)) t)
    (polarEdgeMatrix_diag hC) (fun i j ↦ (hDiffE i j).hasDerivAt) hDetE hCofE
    (fun i j hij ↦ one_lt_polarEdgeMatrix_sforzaAngleMatrix hv ht hij)
    (hConst 0 1 (fun _ ↦ rfl)) (hConst 0 2 (fun _ ↦ rfl)) (hConst 0 3 (fun _ ↦ rfl))
    (hConst 1 2 (fun _ ↦ rfl)) (hConst 1 3 (fun _ ↦ rfl))
    ((hasDerivAt_id t).congr_of_eventuallyEq <| by
      filter_upwards [hEvGood] with s ⟨hd, hCs, hs⟩
      rw [matrixFaceAngle_polarEdgeMatrix (isSymm_sforzaAngleMatrix G0 s)
        (sforzaAngleMatrix_diag G0 s) hd hCs, sforzaAngleMatrix_two_three, neg_neg,
        Real.arccos_cos hs.1.le hs.2.le, id_eq])).congr_deriv ?_
  rw [mul_one]; exact neg_half_arcosh_polarEdge_eq_sforzaIntegrand hv ht

private lemma tendsto_projSimplexVolume_polarEdge_degeneration (hv : IsNondegenerateSimplex v) :
    Tendsto
      (fun s ↦ projSimplexVolume (polarEdgeMatrix (sforzaAngleMatrix (faceGramMatrix v) s)))
      (𝓝[<] (sforzaDegenerationAngle v)) (𝓝 0) := by
  set G0 := faceGramMatrix v; set t₀ := sforzaDegenerationAngle v
  let B : ℝ → ℝ := fun s ↦ Real.sqrt |(sforzaAngleMatrix G0 s).det ^ 3 /
    ((sforzaAngleMatrix G0 s).cofactor 0 0 * (sforzaAngleMatrix G0 s).cofactor 1 1 *
      (sforzaAngleMatrix G0 s).cofactor 2 2 * (sforzaAngleMatrix G0 s).cofactor 3 3)| /
    ((3 : ℕ).factorial : ℝ)
  have hlt := dihedralAngle_lt_sforzaDegenerationAngle hv
  have hIco : Set.Ico (dihedralAngle v 2 3) t₀ ∈ 𝓝[<] t₀ := Ico_mem_nhdsLT hlt
  have hC (i : Fin 4) := cofactor_sforzaAngleMatrix_diag_pos hv ⟨hlt.le, le_rfl⟩ i
  have hB_cont : ContinuousAt B t₀ := by
    have hc := continuous_cofactor_sforzaAngleMatrix G0
    have hd := continuous_det_sforzaAngleMatrix G0
    have hden := (mul_pos (mul_pos (mul_pos (hC 0) (hC 1)) (hC 2)) (hC 3)).ne'
    fun_prop (disch := exact hden)
  have hB_zero : B t₀ = 0 := by
    simp only [B, G0, t₀, det_sforzaAngleMatrix_degenerationAngle hv, zero_pow (by decide : 3 ≠ 0),
      zero_div, abs_zero, Real.sqrt_zero]
  refine squeeze_zero' (g := B) ?_ ?_ (hB_zero ▸ hB_cont.tendsto.mono_left nhdsWithin_le_nhds)
  · filter_upwards [hIco] with s hs
    exact projSimplexVolume_nonneg fun _ hu ↦ le_trans zero_le_one
      (one_le_simplexQuadForm (one_le_polarEdgeMatrix_sforzaAngleMatrix hv hs) hu)
  · filter_upwards [hIco] with s hs
    have hle := projSimplexVolume_le_sqrt_abs_det_div_factorial
      (one_le_polarEdgeMatrix_sforzaAngleMatrix hv hs)
    rwa [det_polarEdgeMatrix (fun k ↦ cofactor_sforzaAngleMatrix_diag_pos hv ⟨hs.1, hs.2.le⟩ k)]
      at hle

/-- **Sforza's 1907 Integral Volume Formula (Face-Angle `(2, 3)` Form)**: for every nondegenerate
compact hyperbolic tetrahedron `v` in `hyperboloid (EuclideanSpace ℝ (Fin 3))`,
`simplexVolume v = ∫ t in sforzaDegenerationAngle v..dihedralAngle v 2 3,
  sforzaIntegrand (faceGramMatrix v) t`,
where the integrand uses the complementary `(0, 1)`-cofactor of the `(2, 3)`-deformed face Gram
matrix. -/
theorem simplexVolume_eq_sforza_face34 (hv : IsNondegenerateSimplex v) :
    simplexVolume v =
      ∫ t in sforzaDegenerationAngle v..dihedralAngle v 2 3,
        sforzaIntegrand (faceGramMatrix v) t := by
  have hlt := dihedralAngle_lt_sforzaDegenerationAngle hv
  have hF_θ : projSimplexVolume (polarEdgeMatrix (sforzaAngleMatrix (faceGramMatrix v)
      (dihedralAngle v 2 3))) = simplexVolume v := by
    rw [sforzaAngleMatrix_faceGramMatrix_self hv, simplexVolume_eq_projSimplexVolume hv]
    congr 1; ext i j; exact (edgeMatrix_eq_cofactor_faceGramMatrix hv i j).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt
    (fun t ht ↦ hasDerivAt_projSimplexVolume_polarEdge hv ⟨ht.1.le, ht.2⟩)
    ((continuousOn_sforzaIntegrand hv).intervalIntegrable_of_Icc hlt.le)
    ((hasDerivAt_projSimplexVolume_polarEdge hv ⟨le_rfl, hlt⟩).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
    (tendsto_projSimplexVolume_polarEdge_degeneration hv)
  rw [intervalIntegral.integral_symm, hftc, hF_θ]; ring

end SforzaProof

/-! ### 5. Complementary `(0, 1)`-entry / `(2, 3)`-cofactor Sforza formula -/

section SforzaEdge34

/-- The involution `(0 2)(1 3) ∈ Equiv.Perm (Fin 4)` exchanging the complementary vertex pairs
`{0, 1}` and `{2, 3}`. -/
def oppPairSwapPerm : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

/-- Definitional equation for `oppPairSwapPerm`. -/
theorem oppPairSwapPerm_def : oppPairSwapPerm = Equiv.swap 0 2 * Equiv.swap 1 3 := by rfl

@[simp, grind =] theorem oppPairSwapPerm_zero : oppPairSwapPerm 0 = 2 := by rfl

@[simp, grind =] theorem oppPairSwapPerm_one : oppPairSwapPerm 1 = 3 := by rfl

@[simp, grind =] theorem oppPairSwapPerm_two : oppPairSwapPerm 2 = 0 := by rfl

@[simp, grind =] theorem oppPairSwapPerm_three : oppPairSwapPerm 3 = 1 := by rfl

@[simp, grind =] theorem oppPairSwapPerm_symm : oppPairSwapPerm.symm = oppPairSwapPerm := by
  ext i; fin_cases i <;> rfl

section Edge34Matrix
variable (G : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ)

/-- Symmetric unit-diagonal `4 × 4` matrix obtained from `G` by replacing the `(0, 1)` and
`(1, 0)` entries with `-Real.cos t` (varying the dihedral angle along edge `{2, 3}` when
`G = faceGramMatrix v`). -/
noncomputable def sforzaEdge34Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.unitDiagSymm4 (-Real.cos t) (G 0 2) (G 0 3) (G 1 2) (G 1 3) (G 2 3)

/-- Definitional equation for `sforzaEdge34Matrix`. -/
theorem sforzaEdge34Matrix_def : sforzaEdge34Matrix G t =
    Matrix.unitDiagSymm4 (-Real.cos t) (G 0 2) (G 0 3) (G 1 2) (G 1 3) (G 2 3) := by rfl

/-- `sforzaEdge34Matrix G t` is symmetric. -/
theorem isSymm_sforzaEdge34Matrix : (sforzaEdge34Matrix G t).IsSymm :=
  Matrix.isSymm_unitDiagSymm4 ..

@[simp, grind =] theorem sforzaEdge34Matrix_diag (i : Fin 4) : sforzaEdge34Matrix G t i i = 1 := by
  fin_cases i <;> rfl

@[simp, grind =] theorem sforzaEdge34Matrix_zero_one :
    sforzaEdge34Matrix G t 0 1 = -Real.cos t := by rfl

@[simp, grind =] theorem sforzaEdge34Matrix_one_zero :
    sforzaEdge34Matrix G t 1 0 = -Real.cos t := by rfl

@[simp, grind =] theorem sforzaEdge34Matrix_zero_two : sforzaEdge34Matrix G t 0 2 = G 0 2 := by rfl

@[simp, grind =] theorem sforzaEdge34Matrix_two_zero : sforzaEdge34Matrix G t 2 0 = G 0 2 := by rfl

@[simp, grind =] theorem sforzaEdge34Matrix_zero_three :
    sforzaEdge34Matrix G t 0 3 = G 0 3 := by rfl

@[simp, grind =] theorem sforzaEdge34Matrix_three_zero :
    sforzaEdge34Matrix G t 3 0 = G 0 3 := by rfl

@[simp, grind =] theorem sforzaEdge34Matrix_one_two : sforzaEdge34Matrix G t 1 2 = G 1 2 := by rfl

@[simp, grind =] theorem sforzaEdge34Matrix_two_one : sforzaEdge34Matrix G t 2 1 = G 1 2 := by rfl

@[simp, grind =] theorem sforzaEdge34Matrix_one_three :
    sforzaEdge34Matrix G t 1 3 = G 1 3 := by rfl

@[simp, grind =] theorem sforzaEdge34Matrix_three_one :
    sforzaEdge34Matrix G t 3 1 = G 1 3 := by rfl

@[simp, grind =] theorem sforzaEdge34Matrix_two_three :
    sforzaEdge34Matrix G t 2 3 = G 2 3 := by rfl

@[simp, grind =] theorem sforzaEdge34Matrix_three_two :
    sforzaEdge34Matrix G t 3 2 = G 2 3 := by rfl

/-- Complementary Sforza integrand varying the `(0, 1)` entry of `G` via `sforzaEdge34Matrix` and
taking its complementary `(2, 3)`-cofactor. -/
noncomputable def sforzaEdge34Integrand : ℝ :=
  (1 / 4 : ℝ) * Real.log
    (((sforzaEdge34Matrix G t).cofactor 2 3 -
        Real.sqrt (-(sforzaEdge34Matrix G t).det) * Real.sin t) /
      ((sforzaEdge34Matrix G t).cofactor 2 3 +
        Real.sqrt (-(sforzaEdge34Matrix G t).det) * Real.sin t))

/-- Definitional equation for `sforzaEdge34Integrand`. -/
theorem sforzaEdge34Integrand_def : sforzaEdge34Integrand G t =
    (1 / 4 : ℝ) * Real.log
      (((sforzaEdge34Matrix G t).cofactor 2 3 -
          Real.sqrt (-(sforzaEdge34Matrix G t).det) * Real.sin t) /
        ((sforzaEdge34Matrix G t).cofactor 2 3 +
          Real.sqrt (-(sforzaEdge34Matrix G t).det) * Real.sin t)) := by rfl

@[simp, grind =] theorem sforzaEdge34Integrand_zero : sforzaEdge34Integrand G 0 = 0 := by
  simp [sforzaEdge34Integrand_def]

end Edge34Matrix

section Edge34Theorems
variable (v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)))

/-- Flat degeneration dihedral angle along edge `{2, 3}` of a hyperbolic tetrahedron `v`, defined
as `sforzaDegenerationAngle (v ∘ oppPairSwapPerm)`. -/
noncomputable def sforzaEdge34DegenerationAngle : ℝ :=
  sforzaDegenerationAngle (v ∘ oppPairSwapPerm)

/-- Definitional equation for `sforzaEdge34DegenerationAngle`. -/
theorem sforzaEdge34DegenerationAngle_def :
    sforzaEdge34DegenerationAngle v = sforzaDegenerationAngle (v ∘ oppPairSwapPerm) := by rfl

private lemma sforzaAngleMatrix_submatrix_oppPairSwap {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hS : G.IsSymm) (t : ℝ) :
    sforzaAngleMatrix (G.submatrix oppPairSwapPerm oppPairSwapPerm) t =
      (sforzaEdge34Matrix G t).submatrix oppPairSwapPerm oppPairSwapPerm := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, hS.apply 0 2, hS.apply 0 3, hS.apply 1 2, hS.apply 1 3]

private lemma dihedralAngle_comp_oppPairSwap :
    dihedralAngle (v ∘ oppPairSwapPerm) 2 3 = edgeDihedralAngle v 2 3 := by
  rw [dihedralAngle_comp_perm, oppPairSwapPerm_two, oppPairSwapPerm_three,
    edgeDihedralAngle_def, finFourCompl_two_three]

private lemma sforzaIntegrand_comp_oppPairSwap :
    sforzaIntegrand (faceGramMatrix (v ∘ oppPairSwapPerm)) =
      sforzaEdge34Integrand (faceGramMatrix v) := funext fun t ↦ by
  rw [faceGramMatrix_comp_perm, sforzaIntegrand_def, sforzaEdge34Integrand_def,
    sforzaAngleMatrix_submatrix_oppPairSwap (isSymm_faceGramMatrix v),
    Matrix.det_submatrix_equiv_self oppPairSwapPerm,
    Matrix.cofactor_submatrix_equiv_self oppPairSwapPerm, Matrix.submatrix_apply,
    oppPairSwapPerm_zero, oppPairSwapPerm_one]

variable {v}

/-- Evaluating `sforzaEdge34Matrix (faceGramMatrix v)` at `edgeDihedralAngle v 2 3` recovers
`faceGramMatrix v`. -/
theorem sforzaEdge34Matrix_faceGramMatrix_self (hv : IsNondegenerateSimplex v) :
    sforzaEdge34Matrix (faceGramMatrix v) (edgeDihedralAngle v 2 3) = faceGramMatrix v := by
  rw [sforzaEdge34Matrix_def, edgeDihedralAngle_def, finFourCompl_two_three,
    cos_dihedralAngle v (by decide : 2 ≤ 3) 0 1, neg_neg, ← faceGramMatrix_eq_unitDiagSymm4 hv]

/-- `edgeDihedralAngle v 2 3` is strictly less than `sforzaEdge34DegenerationAngle v`. -/
theorem edgeDihedralAngle_lt_sforzaEdge34DegenerationAngle (hv : IsNondegenerateSimplex v) :
    edgeDihedralAngle v 2 3 < sforzaEdge34DegenerationAngle v := by
  rw [← dihedralAngle_comp_oppPairSwap, sforzaEdge34DegenerationAngle_def]
  exact dihedralAngle_lt_sforzaDegenerationAngle
    ((isNondegenerateSimplex_comp_perm oppPairSwapPerm).mpr hv)

/-- `sforzaEdge34DegenerationAngle v` is strictly less than `π`. -/
theorem sforzaEdge34DegenerationAngle_lt_pi (hv : IsNondegenerateSimplex v) :
    sforzaEdge34DegenerationAngle v < Real.pi :=
  sforzaDegenerationAngle_lt_pi ((isNondegenerateSimplex_comp_perm oppPairSwapPerm).mpr hv)

/-- The `(0, 1)`-deformed face Gram matrix `sforzaEdge34Matrix (faceGramMatrix v)` is singular at
`sforzaEdge34DegenerationAngle v`. -/
theorem det_sforzaEdge34Matrix_degenerationAngle (hv : IsNondegenerateSimplex v) :
    (sforzaEdge34Matrix (faceGramMatrix v) (sforzaEdge34DegenerationAngle v)).det = 0 := by
  have h0 := det_sforzaAngleMatrix_degenerationAngle
    ((isNondegenerateSimplex_comp_perm oppPairSwapPerm).mpr hv)
  rwa [faceGramMatrix_comp_perm, sforzaAngleMatrix_submatrix_oppPairSwap (isSymm_faceGramMatrix v),
    Matrix.det_submatrix_equiv_self oppPairSwapPerm] at h0

/-- `sforzaEdge34Integrand (faceGramMatrix v)` is continuous on
`[edgeDihedralAngle v 2 3, sforzaEdge34DegenerationAngle v]`. -/
theorem continuousOn_sforzaEdge34Integrand (hv : IsNondegenerateSimplex v) :
    ContinuousOn (sforzaEdge34Integrand (faceGramMatrix v))
      (Set.Icc (edgeDihedralAngle v 2 3) (sforzaEdge34DegenerationAngle v)) := by
  rw [← sforzaIntegrand_comp_oppPairSwap, ← dihedralAngle_comp_oppPairSwap,
    sforzaEdge34DegenerationAngle_def]
  exact continuousOn_sforzaIntegrand ((isNondegenerateSimplex_comp_perm oppPairSwapPerm).mpr hv)

/-- **Sforza's 1907 Integral Volume Formula (Edge-Angle `{2, 3}` Form)**: for every nondegenerate
compact hyperbolic tetrahedron `v` in `hyperboloid (EuclideanSpace ℝ (Fin 3))`,
`simplexVolume v = ∫ t in sforzaEdge34DegenerationAngle v..edgeDihedralAngle v 2 3,
  sforzaEdge34Integrand (faceGramMatrix v) t`,
varying the `(0, 1)` entry of `faceGramMatrix v` and taking its complementary `(2, 3)`-cofactor. -/
theorem simplexVolume_eq_sforza_edge34 (hv : IsNondegenerateSimplex v) :
    simplexVolume v =
      ∫ t in sforzaEdge34DegenerationAngle v..edgeDihedralAngle v 2 3,
        sforzaEdge34Integrand (faceGramMatrix v) t := by
  have hs := simplexVolume_eq_sforza_face34
    ((isNondegenerateSimplex_comp_perm oppPairSwapPerm).mpr hv)
  rwa [simplexVolume_comp_perm, dihedralAngle_comp_oppPairSwap, sforzaIntegrand_comp_oppPairSwap,
    ← sforzaEdge34DegenerationAngle_def] at hs

end Edge34Theorems
end SforzaEdge34

/-! ### 6. Concrete witnesses on `orthogonalSimplex 3` -/

section Witnesses

/-- Faces `2` and `3` of `orthogonalSimplex 3` meet orthogonally (`dihedralAngle = π / 2`). -/
theorem dihedralAngle_orthogonalSimplex_three_two_three :
    dihedralAngle (orthogonalSimplex 3) 2 3 = Real.pi / 2 := by
  rw [dihedralAngle_def, faceGramMatrix_orthogonalSimplex_three, Matrix.unitDiagSymm4_two_three,
    neg_zero, Real.arccos_zero]

/-- Exact degeneration cosine `-9 / 41` of `orthogonalSimplex 3` along the `(2, 3)` face-Gram
deformation. -/
theorem sforzaDegenerationCos_orthogonalSimplex_three :
    sforzaDegenerationCos (faceGramMatrix (orthogonalSimplex 3)) = -(9 / 41 : ℝ) := by
  simp only [sforzaDegenerationCos_def, faceGramMatrix_orthogonalSimplex_three,
    Matrix.cofactor_unitDiagSymm4_two_two, Matrix.cofactor_unitDiagSymm4_three_three,
    Matrix.unitDiagSymm4_zero_one, Matrix.unitDiagSymm4_zero_two, Matrix.unitDiagSymm4_zero_three,
    Matrix.unitDiagSymm4_one_two, Matrix.unitDiagSymm4_one_three, neg_sq, neg_mul_neg,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 25 / 66),
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 25 / 66), mul_zero, sub_zero, add_zero]
  rw [show (1 - 25 / 66 - 25 / 66 - (0 : ℝ) ^ 2) * (1 - 25 / 66 - 25 / 66 - 0 ^ 2) =
      (8 / 33) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Exact cosine `-9 / 41` of the `(2, 3)` degeneration angle of `orthogonalSimplex 3`. -/
theorem cos_sforzaDegenerationAngle_orthogonalSimplex_three :
    Real.cos (sforzaDegenerationAngle (orthogonalSimplex 3)) = -(9 / 41 : ℝ) := by
  rw [cos_sforzaDegenerationAngle (isNondegenerateSimplex_orthogonalSimplex 3),
    sforzaDegenerationCos_orthogonalSimplex_three]

/-- Exact degeneration angle `arccos (-9 / 41)` of `orthogonalSimplex 3` along the `(2, 3)`
face-Gram deformation. -/
theorem sforzaDegenerationAngle_orthogonalSimplex_three :
    sforzaDegenerationAngle (orthogonalSimplex 3) = Real.arccos (-(9 / 41 : ℝ)) := by
  rw [sforzaDegenerationAngle_def, sforzaDegenerationCos_orthogonalSimplex_three]

/-- Exact edge-`{2, 3}` degeneration angle `arccos (√(8 / 33))` of `orthogonalSimplex 3`. -/
theorem sforzaEdge34DegenerationAngle_orthogonalSimplex_three :
    sforzaEdge34DegenerationAngle (orthogonalSimplex 3) = Real.arccos (Real.sqrt (8 / 33 : ℝ)) := by
  rw [sforzaEdge34DegenerationAngle_def, sforzaDegenerationAngle_def, faceGramMatrix_comp_perm,
    faceGramMatrix_orthogonalSimplex_three,
    show (Matrix.unitDiagSymm4 (-Real.sqrt (25 / 66)) (-Real.sqrt (25 / 66))
        (-Real.sqrt (25 / 66)) 0 0 0).submatrix oppPairSwapPerm oppPairSwapPerm =
      Matrix.unitDiagSymm4 0 (-Real.sqrt (25 / 66)) 0 (-Real.sqrt (25 / 66)) 0
        (-Real.sqrt (25 / 66)) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix_apply]]
  simp only [sforzaDegenerationCos_def, Matrix.cofactor_unitDiagSymm4_two_two,
    Matrix.cofactor_unitDiagSymm4_three_three, Matrix.unitDiagSymm4_zero_one,
    Matrix.unitDiagSymm4_zero_two, Matrix.unitDiagSymm4_zero_three, Matrix.unitDiagSymm4_one_two,
    Matrix.unitDiagSymm4_one_three]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; congr 1; norm_num

/-- Concrete Sforza integral identity for the canonical right-corner tetrahedron
`orthogonalSimplex 3`. -/
theorem simplexVolume_orthogonalSimplex_three_eq_sforza :
    simplexVolume (orthogonalSimplex 3) =
      ∫ t in Real.arccos (-(9 / 41 : ℝ))..(Real.pi / 2),
        sforzaIntegrand (faceGramMatrix (orthogonalSimplex 3)) t := by
  rw [← sforzaDegenerationAngle_orthogonalSimplex_three,
    ← dihedralAngle_orthogonalSimplex_three_two_three]
  exact simplexVolume_eq_sforza_face34 (isNondegenerateSimplex_orthogonalSimplex 3)

/-- Non-vacuity witness: the Sforza volume integral of `orthogonalSimplex 3` is strictly
positive. -/
theorem sforza_integral_orthogonalSimplex_three_pos :
    0 < ∫ t in Real.arccos (-(9 / 41 : ℝ))..(Real.pi / 2),
      sforzaIntegrand (faceGramMatrix (orthogonalSimplex 3)) t := by
  rw [← simplexVolume_orthogonalSimplex_three_eq_sforza]
  exact simplexVolume_orthogonalSimplex_pos 3

end Witnesses

end TauCeti.Hyperboloid
