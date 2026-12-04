module

public import PaperLib.Geometry.Euclidean.SimplexBarycentric
public import PaperLib.Geometry.Euclidean.SimplexBarycentricDistance
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter

import Mathlib.Geometry.Euclidean.Incenter.Basic
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tetrahedral Radius, Volume, and Circumcenter Formulas

This module establishes edge-length formulas for the volume, inradius, circumcenter barycentric
coordinates, and circumradius of an arbitrary nondegenerate tetrahedron, culminating in Crelle's
formula, building on `PaperLib.Geometry.Euclidean.SimplexBarycentricDistance`.

## Main declarations

- Cayley–Menger polynomial invariants, volume, and inradius:
  - `Affine.Simplex.tetEdgeSqHalfSum`, `Affine.Simplex.tetOppEdgeSqProdHalfSum`,
    `Affine.Simplex.tetOppEdgeProdHalfSum`, `Affine.Simplex.tetT1`, `Affine.Simplex.tetT2`,
    `Affine.Simplex.tetT3`, `Affine.Simplex.tetVolumePoly`, `Affine.Simplex.tetCrelleNum`.
  - `Affine.Simplex.tetVolumePoly_eq_thirtySix_mul_volume_sq`,
    `Affine.Simplex.volume_eq_one_sixth_sqrt_tetVolumePoly`,
    `Affine.Simplex.inradius_sq_eq_tetVolumePoly_div_four_mul_surfaceArea_sq`,
    `Affine.Simplex.inradius_eq_sqrt_six_div_twelve_mul_of_regular`.
- Circumcenter barycentric weights, circumradius formulas, and Crelle's formula:
  - `Affine.Simplex.tetCircumWeightA`, `Affine.Simplex.tetCircumWeightB`,
    `Affine.Simplex.tetCircumWeightC`, `Affine.Simplex.tetCircumWeightD`,
    `Affine.Simplex.tetCircumWeightSum`.
  - `Affine.Simplex.barycentricCoord_circumcenter_eq_weight_div`,
    `Affine.Simplex.circumradius_sq_eq_crelle`,
    `Affine.Simplex.circumradius_sq_eq_vertex_zero`,
    `Affine.Simplex.circumradius_sq_eq_bilinear_barycentric`,
    `Affine.Simplex.circumradius_sq_eq_bilinear_weights`,
    `Affine.Simplex.circumradius_sq_eq_quadratic_barycentric`,
    `Affine.Simplex.circumradius_sq_eq_quadratic_weights`,
    `Affine.Simplex.circumradius_sq_eq_centroid_barycentric`,
    `Affine.Simplex.circumradius_sq_eq_centroid_weights`,
    `Affine.Simplex.circumradius_sq_eq_centroid_avg_barycentric`,
    `Affine.Simplex.circumradius_sq_eq_centroid_avg_weights`,
    `Affine.Simplex.crelle_formula`.
- Concrete examples on `EuclideanGeometry.regularTetrahedron` and
  `EuclideanGeometry.orthogonalCornerTetrahedron`.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Affine.Simplex

open PaperLib.Affine.Simplex

/-! ### 1. Tetrahedron Cayley–Menger invariants, volume, and inradius -/

section TetrahedronInvariants

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Half of the sum of squared edge lengths of a tetrahedron:
$\Delta_2 = \frac{1}{2}(AB^2 + AC^2 + AD^2 + BC^2 + CD^2 + BD^2)$. -/
def tetEdgeSqHalfSum (s : Affine.Simplex ℝ P 3) : ℝ :=
  (1 / 2 : ℝ) *
    (dist (s.points 0) (s.points 1) ^ 2 + dist (s.points 0) (s.points 2) ^ 2 +
      dist (s.points 0) (s.points 3) ^ 2 + dist (s.points 1) (s.points 2) ^ 2 +
      dist (s.points 2) (s.points 3) ^ 2 + dist (s.points 1) (s.points 3) ^ 2)

/-- Definitional unfolding of `Affine.Simplex.tetEdgeSqHalfSum`. -/
theorem tetEdgeSqHalfSum_def (s : Affine.Simplex ℝ P 3) :
    s.tetEdgeSqHalfSum =
      (1 / 2 : ℝ) *
        (dist (s.points 0) (s.points 1) ^ 2 + dist (s.points 0) (s.points 2) ^ 2 +
          dist (s.points 0) (s.points 3) ^ 2 + dist (s.points 1) (s.points 2) ^ 2 +
          dist (s.points 2) (s.points 3) ^ 2 + dist (s.points 1) (s.points 3) ^ 2) := by
  rfl

/-- Half of the sum of products of squared opposite edge lengths:
$q_2 = \frac{1}{2}(AB^2 CD^2 + BC^2 AD^2 + AC^2 BD^2)$. -/
def tetOppEdgeSqProdHalfSum (s : Affine.Simplex ℝ P 3) : ℝ :=
  (1 / 2 : ℝ) *
    (dist (s.points 0) (s.points 1) ^ 2 * dist (s.points 2) (s.points 3) ^ 2 +
      dist (s.points 1) (s.points 2) ^ 2 * dist (s.points 0) (s.points 3) ^ 2 +
      dist (s.points 0) (s.points 2) ^ 2 * dist (s.points 1) (s.points 3) ^ 2)

/-- Definitional unfolding of `Affine.Simplex.tetOppEdgeSqProdHalfSum`. -/
theorem tetOppEdgeSqProdHalfSum_def (s : Affine.Simplex ℝ P 3) :
    s.tetOppEdgeSqProdHalfSum =
      (1 / 2 : ℝ) *
        (dist (s.points 0) (s.points 1) ^ 2 * dist (s.points 2) (s.points 3) ^ 2 +
          dist (s.points 1) (s.points 2) ^ 2 * dist (s.points 0) (s.points 3) ^ 2 +
          dist (s.points 0) (s.points 2) ^ 2 * dist (s.points 1) (s.points 3) ^ 2) := by
  rfl

/-- Half of the sum of products of opposite edge lengths:
$q = \frac{1}{2}(AB\cdot CD + BC\cdot AD + AC\cdot BD)$. -/
def tetOppEdgeProdHalfSum (s : Affine.Simplex ℝ P 3) : ℝ :=
  (1 / 2 : ℝ) *
    (dist (s.points 0) (s.points 1) * dist (s.points 2) (s.points 3) +
      dist (s.points 1) (s.points 2) * dist (s.points 0) (s.points 3) +
      dist (s.points 0) (s.points 2) * dist (s.points 1) (s.points 3))

/-- Definitional unfolding of `Affine.Simplex.tetOppEdgeProdHalfSum`. -/
theorem tetOppEdgeProdHalfSum_def (s : Affine.Simplex ℝ P 3) :
    s.tetOppEdgeProdHalfSum =
      (1 / 2 : ℝ) *
        (dist (s.points 0) (s.points 1) * dist (s.points 2) (s.points 3) +
          dist (s.points 1) (s.points 2) * dist (s.points 0) (s.points 3) +
          dist (s.points 0) (s.points 2) * dist (s.points 1) (s.points 3)) := by
  rfl

/-- First volume polynomial term $t_1 = q_2 \Delta_2$. -/
def tetT1 (s : Affine.Simplex ℝ P 3) : ℝ :=
  s.tetOppEdgeSqProdHalfSum * s.tetEdgeSqHalfSum

/-- Definitional unfolding of `Affine.Simplex.tetT1`. -/
theorem tetT1_def (s : Affine.Simplex ℝ P 3) :
    s.tetT1 = s.tetOppEdgeSqProdHalfSum * s.tetEdgeSqHalfSum := by
  rfl

/-- Second volume polynomial term $t_2$: half the sum of $e_1^2 e_2^2 (e_1^2 + e_2^2)$ over the
three opposite edge pairs. -/
def tetT2 (s : Affine.Simplex ℝ P 3) : ℝ :=
  (1 / 2 : ℝ) *
    (dist (s.points 0) (s.points 1) ^ 2 * dist (s.points 2) (s.points 3) ^ 2 *
        (dist (s.points 0) (s.points 1) ^ 2 + dist (s.points 2) (s.points 3) ^ 2) +
      dist (s.points 1) (s.points 2) ^ 2 * dist (s.points 0) (s.points 3) ^ 2 *
        (dist (s.points 1) (s.points 2) ^ 2 + dist (s.points 0) (s.points 3) ^ 2) +
      dist (s.points 0) (s.points 2) ^ 2 * dist (s.points 1) (s.points 3) ^ 2 *
        (dist (s.points 0) (s.points 2) ^ 2 + dist (s.points 1) (s.points 3) ^ 2))

/-- Definitional unfolding of `Affine.Simplex.tetT2`. -/
theorem tetT2_def (s : Affine.Simplex ℝ P 3) :
    s.tetT2 =
      (1 / 2 : ℝ) *
        (dist (s.points 0) (s.points 1) ^ 2 * dist (s.points 2) (s.points 3) ^ 2 *
            (dist (s.points 0) (s.points 1) ^ 2 + dist (s.points 2) (s.points 3) ^ 2) +
          dist (s.points 1) (s.points 2) ^ 2 * dist (s.points 0) (s.points 3) ^ 2 *
            (dist (s.points 1) (s.points 2) ^ 2 + dist (s.points 0) (s.points 3) ^ 2) +
          dist (s.points 0) (s.points 2) ^ 2 * dist (s.points 1) (s.points 3) ^ 2 *
            (dist (s.points 0) (s.points 2) ^ 2 + dist (s.points 1) (s.points 3) ^ 2)) := by
  rfl

/-- Third volume polynomial term $t_3$: one-quarter of the sum of squared edge-length triple
products over the four triangular faces. -/
def tetT3 (s : Affine.Simplex ℝ P 3) : ℝ :=
  (1 / 4 : ℝ) *
    (dist (s.points 0) (s.points 1) ^ 2 * dist (s.points 1) (s.points 2) ^ 2 *
        dist (s.points 0) (s.points 2) ^ 2 +
      dist (s.points 1) (s.points 2) ^ 2 * dist (s.points 2) (s.points 3) ^ 2 *
        dist (s.points 1) (s.points 3) ^ 2 +
      dist (s.points 2) (s.points 3) ^ 2 * dist (s.points 0) (s.points 3) ^ 2 *
        dist (s.points 0) (s.points 2) ^ 2 +
      dist (s.points 0) (s.points 3) ^ 2 * dist (s.points 0) (s.points 1) ^ 2 *
        dist (s.points 1) (s.points 3) ^ 2)

/-- Definitional unfolding of `Affine.Simplex.tetT3`. -/
theorem tetT3_def (s : Affine.Simplex ℝ P 3) :
    s.tetT3 =
      (1 / 4 : ℝ) *
        (dist (s.points 0) (s.points 1) ^ 2 * dist (s.points 1) (s.points 2) ^ 2 *
            dist (s.points 0) (s.points 2) ^ 2 +
          dist (s.points 1) (s.points 2) ^ 2 * dist (s.points 2) (s.points 3) ^ 2 *
            dist (s.points 1) (s.points 3) ^ 2 +
          dist (s.points 2) (s.points 3) ^ 2 * dist (s.points 0) (s.points 3) ^ 2 *
            dist (s.points 0) (s.points 2) ^ 2 +
          dist (s.points 0) (s.points 3) ^ 2 * dist (s.points 0) (s.points 1) ^ 2 *
            dist (s.points 1) (s.points 3) ^ 2) := by
  rfl

/-- The tetrahedral volume polynomial $t_1 - t_2 - t_3$, equal to $36 V^2$. -/
def tetVolumePoly (s : Affine.Simplex ℝ P 3) : ℝ :=
  s.tetT1 - s.tetT2 - s.tetT3

/-- Definitional unfolding of `Affine.Simplex.tetVolumePoly`. -/
theorem tetVolumePoly_def (s : Affine.Simplex ℝ P 3) :
    s.tetVolumePoly = s.tetT1 - s.tetT2 - s.tetT3 := by
  rfl

/-- The Crelle numerator $q(q - AB\cdot CD)(q - BC\cdot AD)(q - AC\cdot BD)$. -/
def tetCrelleNum (s : Affine.Simplex ℝ P 3) : ℝ :=
  s.tetOppEdgeProdHalfSum *
    (s.tetOppEdgeProdHalfSum - dist (s.points 0) (s.points 1) * dist (s.points 2) (s.points 3)) *
    (s.tetOppEdgeProdHalfSum - dist (s.points 1) (s.points 2) * dist (s.points 0) (s.points 3)) *
    (s.tetOppEdgeProdHalfSum - dist (s.points 0) (s.points 2) * dist (s.points 1) (s.points 3))

/-- Definitional unfolding of `Affine.Simplex.tetCrelleNum`. -/
theorem tetCrelleNum_def (s : Affine.Simplex ℝ P 3) :
    s.tetCrelleNum =
      s.tetOppEdgeProdHalfSum *
        (s.tetOppEdgeProdHalfSum -
          dist (s.points 0) (s.points 1) * dist (s.points 2) (s.points 3)) *
        (s.tetOppEdgeProdHalfSum -
          dist (s.points 1) (s.points 2) * dist (s.points 0) (s.points 3)) *
        (s.tetOppEdgeProdHalfSum -
          dist (s.points 0) (s.points 2) * dist (s.points 1) (s.points 3)) := by
  rfl

private lemma cayleyMenger5_det_eq (a b c d e f : ℝ) :
    (Matrix.of ![![0, a, b, c, 1], ![a, 0, d, e, 1], ![b, d, 0, f, 1], ![c, e, f, 0, 1],
      ![1, 1, 1, 1, 0]] : Matrix (Fin 5) (Fin 5) ℝ).det =
      8 * ((1 / 2 : ℝ) * (a * f + d * c + b * e) *
            ((1 / 2 : ℝ) * (a + b + c + d + f + e)) -
          (1 / 2 : ℝ) * (a * f * (a + f) + d * c * (d + c) + b * e * (b + e)) -
          (1 / 4 : ℝ) * (a * d * b + d * f * e + f * c * b + c * a * e)) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_five, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num
  ring

private lemma cayleyMengerMatrix_three_eq (s : Affine.Simplex ℝ P 3) :
    s.cayleyMengerMatrix =
      Matrix.of
        ![![0, dist (s.points 0) (s.points 1) ^ 2, dist (s.points 0) (s.points 2) ^ 2,
            dist (s.points 0) (s.points 3) ^ 2, 1],
          ![dist (s.points 0) (s.points 1) ^ 2, 0, dist (s.points 1) (s.points 2) ^ 2,
            dist (s.points 1) (s.points 3) ^ 2, 1],
          ![dist (s.points 0) (s.points 2) ^ 2, dist (s.points 1) (s.points 2) ^ 2, 0,
            dist (s.points 2) (s.points 3) ^ 2, 1],
          ![dist (s.points 0) (s.points 3) ^ 2, dist (s.points 1) (s.points 3) ^ 2,
            dist (s.points 2) (s.points 3) ^ 2, 0, 1],
          ![1, 1, 1, 1, 0]] := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · rw [cayleyMengerMatrix_last_last]; rfl
  · rw [cayleyMengerMatrix_last_castSucc]; fin_cases j' <;> rfl
  · rw [cayleyMengerMatrix_castSucc_last]; fin_cases i' <;> rfl
  · rw [cayleyMengerMatrix_castSucc_castSucc]
    fin_cases i' <;> fin_cases j' <;>
      first | exact congrArg (· ^ 2) (dist_comm _ _) | simp

/-- The 5×5 Cayley–Menger determinant of a tetrahedron equals $8 (t_1 - t_2 - t_3)$. -/
theorem cayleyMengerDet_three_eq_eight_mul_tetVolumePoly (s : Affine.Simplex ℝ P 3) :
    s.cayleyMengerDet = 8 * s.tetVolumePoly := by
  rw [cayleyMengerDet_def, s.cayleyMengerMatrix_three_eq, cayleyMenger5_det_eq,
    tetVolumePoly_def, tetT1_def, tetOppEdgeSqProdHalfSum_def, tetEdgeSqHalfSum_def,
    tetT2_def, tetT3_def]

/-- The tetrahedral volume polynomial satisfies $t_1 - t_2 - t_3 = 36 V^2$. -/
theorem tetVolumePoly_eq_thirtySix_mul_volume_sq (s : Affine.Simplex ℝ P 3) :
    s.tetVolumePoly = 36 * s.volume ^ 2 := by
  have h1 := s.cayleyMengerDet_three
  have h2 := s.cayleyMengerDet_three_eq_eight_mul_tetVolumePoly
  linarith

/-- The tetrahedral volume polynomial $t_1 - t_2 - t_3$ is strictly positive for any
nondegenerate tetrahedron. -/
theorem tetVolumePoly_pos (s : Affine.Simplex ℝ P 3) : 0 < s.tetVolumePoly := by
  have h1 := s.cayleyMengerDet_three_pos
  have h2 := s.cayleyMengerDet_three_eq_eight_mul_tetVolumePoly
  linarith

/-- Volume formula of a tetrahedron in terms of its six edge lengths:
$V = \frac{1}{6}\sqrt{t_1 - t_2 - t_3}$. -/
theorem volume_eq_one_sixth_sqrt_tetVolumePoly (s : Affine.Simplex ℝ P 3) :
    s.volume = (1 / 6 : ℝ) * Real.sqrt s.tetVolumePoly := by
  rw [s.tetVolumePoly_eq_thirtySix_mul_volume_sq]
  have hvol : 0 ≤ s.volume := s.volume_pos.le
  have hsq : 36 * s.volume ^ 2 = (6 * s.volume) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]
  ring

/-- Squared inradius formula of a tetrahedron in terms of its six edge lengths and total
surface area $S = \sum_i \mathrm{vol}(F_i)$:
$r^2 = \frac{1}{4 S^2}(t_1 - t_2 - t_3)$. -/
theorem inradius_sq_eq_tetVolumePoly_div_four_mul_surfaceArea_sq (s : Affine.Simplex ℝ P 3) :
    s.inradius ^ 2 =
      s.tetVolumePoly / (4 * (∑ i : Fin 4, (s.faceOpposite i).volume) ^ 2) := by
  rw [s.inradius_eq_three_mul_volume_div_sum_faceVolume, s.tetVolumePoly_eq_thirtySix_mul_volume_sq]
  have hS : ∑ i : Fin 4, (s.faceOpposite i).volume ≠ 0 := by
    have hpos : 0 < ∑ i : Fin 4, (s.faceOpposite i).volume :=
      Finset.sum_pos (fun i _ ↦ (s.faceOpposite i).volume_pos) Finset.univ_nonempty
    exact hpos.ne'
  field_simp [hS]
  ring

private lemma equilateral_triangle_volume_eq {t : Affine.Triangle ℝ P} {a : ℝ} (ha : 0 < a)
    (hreg : ∀ i j : Fin 3, i ≠ j → dist (t.points i) (t.points j) = a) :
    t.volume = (Real.sqrt 3 / 4) * a ^ 2 := by
  have hcm := t.cayleyMengerDet_two
  have hmat : t.cayleyMengerMatrix =
      Matrix.of ![![0, a ^ 2, a ^ 2, 1], ![a ^ 2, 0, a ^ 2, 1], ![a ^ 2, a ^ 2, 0, 1],
        ![1, 1, 1, 0]] := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [cayleyMengerMatrix_last_last]; rfl
    · rw [cayleyMengerMatrix_last_castSucc]; fin_cases j' <;> rfl
    · rw [cayleyMengerMatrix_castSucc_last]; fin_cases i' <;> rfl
    · rw [cayleyMengerMatrix_castSucc_castSucc]
      fin_cases i' <;> fin_cases j' <;> simp [hreg]
  have hdet : t.cayleyMengerDet = -3 * a ^ 4 := by
    rw [cayleyMengerDet_def, hmat]
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Fin.succAbove,
      Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    norm_num
    ring
  have hvol_sq : t.volume ^ 2 = ((Real.sqrt 3 / 4) * a ^ 2) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    rw [mul_pow, div_pow, h3]
    linarith
  exact (sq_eq_sq₀ t.volume_pos.le (by positivity)).mp hvol_sq

/-- A regular tetrahedron of edge length $a > 0$ has inradius $\frac{\sqrt{6}}{12} a$. -/
theorem inradius_eq_sqrt_six_div_twelve_mul_of_regular (s : Affine.Simplex ℝ P 3) {a : ℝ}
    (ha : 0 < a) (hreg : ∀ i j : Fin 4, i ≠ j → dist (s.points i) (s.points j) = a) :
    s.inradius = (Real.sqrt 6 / 12) * a := by
  have hface : ∀ i : Fin 4, (s.faceOpposite i).volume = (Real.sqrt 3 / 4) * a ^ 2 := by
    intro i
    refine equilateral_triangle_volume_eq ha fun u v huv ↦ ?_
    simp only [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    exact hreg _ _ (Fin.succAbove_right_injective.ne huv)
  have hS : ∑ i : Fin 4, (s.faceOpposite i).volume = Real.sqrt 3 * a ^ 2 := by
    simp only [hface, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hpoly : s.tetVolumePoly = (1 / 2 : ℝ) * a ^ 6 := by
    rw [tetVolumePoly_def, tetT1_def, tetOppEdgeSqProdHalfSum_def, tetEdgeSqHalfSum_def,
      tetT2_def, tetT3_def,
      hreg 0 1 (by decide), hreg 0 2 (by decide), hreg 0 3 (by decide),
      hreg 1 2 (by decide), hreg 1 3 (by decide), hreg 2 3 (by decide)]
    ring
  have hr2 := s.inradius_sq_eq_tetVolumePoly_div_four_mul_surfaceArea_sq
  rw [hpoly, hS] at hr2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by positivity)
  have hsq : s.inradius ^ 2 = ((Real.sqrt 6 / 12) * a) ^ 2 := by
    rw [hr2, mul_pow, mul_pow, div_pow, h3, h6]
    have ha0 : a ≠ 0 := ha.ne'
    field_simp [ha0]
    ring
  exact (sq_eq_sq₀ s.inradius_pos.le (by positivity)).mp hsq

end TetrahedronInvariants

/-! ### 2. Circumcenter weights, circumradius formulas, and Crelle's formula -/

section CircumcenterAndCrelle

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Half of the sum of squared edge lengths of the face opposite vertex `0` ($BCD$). -/
def tetFaceEdgeSqHalfSumA (s : Affine.Simplex ℝ P 3) : ℝ :=
  (1 / 2 : ℝ) *
    (dist (s.points 1) (s.points 2) ^ 2 + dist (s.points 2) (s.points 3) ^ 2 +
      dist (s.points 1) (s.points 3) ^ 2)

/-- Definitional unfolding of `Affine.Simplex.tetFaceEdgeSqHalfSumA`. -/
theorem tetFaceEdgeSqHalfSumA_def (s : Affine.Simplex ℝ P 3) :
    s.tetFaceEdgeSqHalfSumA =
      (1 / 2 : ℝ) *
        (dist (s.points 1) (s.points 2) ^ 2 + dist (s.points 2) (s.points 3) ^ 2 +
          dist (s.points 1) (s.points 3) ^ 2) := by
  rfl

/-- Half of the sum of squared edge lengths of the face opposite vertex `1` ($CDA$). -/
def tetFaceEdgeSqHalfSumB (s : Affine.Simplex ℝ P 3) : ℝ :=
  (1 / 2 : ℝ) *
    (dist (s.points 2) (s.points 3) ^ 2 + dist (s.points 0) (s.points 3) ^ 2 +
      dist (s.points 0) (s.points 2) ^ 2)

/-- Definitional unfolding of `Affine.Simplex.tetFaceEdgeSqHalfSumB`. -/
theorem tetFaceEdgeSqHalfSumB_def (s : Affine.Simplex ℝ P 3) :
    s.tetFaceEdgeSqHalfSumB =
      (1 / 2 : ℝ) *
        (dist (s.points 2) (s.points 3) ^ 2 + dist (s.points 0) (s.points 3) ^ 2 +
          dist (s.points 0) (s.points 2) ^ 2) := by
  rfl

/-- Half of the sum of squared edge lengths of the face opposite vertex `2` ($DAB$). -/
def tetFaceEdgeSqHalfSumC (s : Affine.Simplex ℝ P 3) : ℝ :=
  (1 / 2 : ℝ) *
    (dist (s.points 0) (s.points 3) ^ 2 + dist (s.points 0) (s.points 1) ^ 2 +
      dist (s.points 1) (s.points 3) ^ 2)

/-- Definitional unfolding of `Affine.Simplex.tetFaceEdgeSqHalfSumC`. -/
theorem tetFaceEdgeSqHalfSumC_def (s : Affine.Simplex ℝ P 3) :
    s.tetFaceEdgeSqHalfSumC =
      (1 / 2 : ℝ) *
        (dist (s.points 0) (s.points 3) ^ 2 + dist (s.points 0) (s.points 1) ^ 2 +
          dist (s.points 1) (s.points 3) ^ 2) := by
  rfl

/-- Half of the sum of squared edge lengths of the face opposite vertex `3` ($ABC$). -/
def tetFaceEdgeSqHalfSumD (s : Affine.Simplex ℝ P 3) : ℝ :=
  (1 / 2 : ℝ) *
    (dist (s.points 0) (s.points 1) ^ 2 + dist (s.points 1) (s.points 2) ^ 2 +
      dist (s.points 0) (s.points 2) ^ 2)

/-- Definitional unfolding of `Affine.Simplex.tetFaceEdgeSqHalfSumD`. -/
theorem tetFaceEdgeSqHalfSumD_def (s : Affine.Simplex ℝ P 3) :
    s.tetFaceEdgeSqHalfSumD =
      (1 / 2 : ℝ) *
        (dist (s.points 0) (s.points 1) ^ 2 + dist (s.points 1) (s.points 2) ^ 2 +
          dist (s.points 0) (s.points 2) ^ 2) := by
  rfl

/-- Unnormalized circumcenter barycentric weight $U_A$ at vertex `0`. -/
def tetCircumWeightA (s : Affine.Simplex ℝ P 3) : ℝ :=
  (s.tetFaceEdgeSqHalfSumA - dist (s.points 1) (s.points 2) ^ 2) *
      dist (s.points 1) (s.points 2) ^ 2 * dist (s.points 0) (s.points 3) ^ 2 +
    (s.tetFaceEdgeSqHalfSumA - dist (s.points 2) (s.points 3) ^ 2) *
      dist (s.points 2) (s.points 3) ^ 2 * dist (s.points 0) (s.points 1) ^ 2 +
    (s.tetFaceEdgeSqHalfSumA - dist (s.points 1) (s.points 3) ^ 2) *
      dist (s.points 1) (s.points 3) ^ 2 * dist (s.points 0) (s.points 2) ^ 2 -
    dist (s.points 1) (s.points 2) ^ 2 * dist (s.points 2) (s.points 3) ^ 2 *
      dist (s.points 1) (s.points 3) ^ 2

/-- Definitional unfolding of `Affine.Simplex.tetCircumWeightA`. -/
theorem tetCircumWeightA_def (s : Affine.Simplex ℝ P 3) :
    s.tetCircumWeightA =
      (s.tetFaceEdgeSqHalfSumA - dist (s.points 1) (s.points 2) ^ 2) *
          dist (s.points 1) (s.points 2) ^ 2 * dist (s.points 0) (s.points 3) ^ 2 +
        (s.tetFaceEdgeSqHalfSumA - dist (s.points 2) (s.points 3) ^ 2) *
          dist (s.points 2) (s.points 3) ^ 2 * dist (s.points 0) (s.points 1) ^ 2 +
        (s.tetFaceEdgeSqHalfSumA - dist (s.points 1) (s.points 3) ^ 2) *
          dist (s.points 1) (s.points 3) ^ 2 * dist (s.points 0) (s.points 2) ^ 2 -
        dist (s.points 1) (s.points 2) ^ 2 * dist (s.points 2) (s.points 3) ^ 2 *
          dist (s.points 1) (s.points 3) ^ 2 := by
  rfl

/-- Unnormalized circumcenter barycentric weight $U_B$ at vertex `1`. -/
def tetCircumWeightB (s : Affine.Simplex ℝ P 3) : ℝ :=
  (s.tetFaceEdgeSqHalfSumB - dist (s.points 2) (s.points 3) ^ 2) *
      dist (s.points 2) (s.points 3) ^ 2 * dist (s.points 0) (s.points 1) ^ 2 +
    (s.tetFaceEdgeSqHalfSumB - dist (s.points 0) (s.points 3) ^ 2) *
      dist (s.points 0) (s.points 3) ^ 2 * dist (s.points 1) (s.points 2) ^ 2 +
    (s.tetFaceEdgeSqHalfSumB - dist (s.points 0) (s.points 2) ^ 2) *
      dist (s.points 0) (s.points 2) ^ 2 * dist (s.points 1) (s.points 3) ^ 2 -
    dist (s.points 2) (s.points 3) ^ 2 * dist (s.points 0) (s.points 3) ^ 2 *
      dist (s.points 0) (s.points 2) ^ 2

/-- Definitional unfolding of `Affine.Simplex.tetCircumWeightB`. -/
theorem tetCircumWeightB_def (s : Affine.Simplex ℝ P 3) :
    s.tetCircumWeightB =
      (s.tetFaceEdgeSqHalfSumB - dist (s.points 2) (s.points 3) ^ 2) *
          dist (s.points 2) (s.points 3) ^ 2 * dist (s.points 0) (s.points 1) ^ 2 +
        (s.tetFaceEdgeSqHalfSumB - dist (s.points 0) (s.points 3) ^ 2) *
          dist (s.points 0) (s.points 3) ^ 2 * dist (s.points 1) (s.points 2) ^ 2 +
        (s.tetFaceEdgeSqHalfSumB - dist (s.points 0) (s.points 2) ^ 2) *
          dist (s.points 0) (s.points 2) ^ 2 * dist (s.points 1) (s.points 3) ^ 2 -
        dist (s.points 2) (s.points 3) ^ 2 * dist (s.points 0) (s.points 3) ^ 2 *
          dist (s.points 0) (s.points 2) ^ 2 := by
  rfl

/-- Unnormalized circumcenter barycentric weight $U_C$ at vertex `2`. -/
def tetCircumWeightC (s : Affine.Simplex ℝ P 3) : ℝ :=
  (s.tetFaceEdgeSqHalfSumC - dist (s.points 0) (s.points 3) ^ 2) *
      dist (s.points 0) (s.points 3) ^ 2 * dist (s.points 1) (s.points 2) ^ 2 +
    (s.tetFaceEdgeSqHalfSumC - dist (s.points 0) (s.points 1) ^ 2) *
      dist (s.points 0) (s.points 1) ^ 2 * dist (s.points 2) (s.points 3) ^ 2 +
    (s.tetFaceEdgeSqHalfSumC - dist (s.points 1) (s.points 3) ^ 2) *
      dist (s.points 1) (s.points 3) ^ 2 * dist (s.points 0) (s.points 2) ^ 2 -
    dist (s.points 0) (s.points 3) ^ 2 * dist (s.points 0) (s.points 1) ^ 2 *
      dist (s.points 1) (s.points 3) ^ 2

/-- Definitional unfolding of `Affine.Simplex.tetCircumWeightC`. -/
theorem tetCircumWeightC_def (s : Affine.Simplex ℝ P 3) :
    s.tetCircumWeightC =
      (s.tetFaceEdgeSqHalfSumC - dist (s.points 0) (s.points 3) ^ 2) *
          dist (s.points 0) (s.points 3) ^ 2 * dist (s.points 1) (s.points 2) ^ 2 +
        (s.tetFaceEdgeSqHalfSumC - dist (s.points 0) (s.points 1) ^ 2) *
          dist (s.points 0) (s.points 1) ^ 2 * dist (s.points 2) (s.points 3) ^ 2 +
        (s.tetFaceEdgeSqHalfSumC - dist (s.points 1) (s.points 3) ^ 2) *
          dist (s.points 1) (s.points 3) ^ 2 * dist (s.points 0) (s.points 2) ^ 2 -
        dist (s.points 0) (s.points 3) ^ 2 * dist (s.points 0) (s.points 1) ^ 2 *
          dist (s.points 1) (s.points 3) ^ 2 := by
  rfl

/-- Unnormalized circumcenter barycentric weight $U_D$ at vertex `3`. -/
def tetCircumWeightD (s : Affine.Simplex ℝ P 3) : ℝ :=
  (s.tetFaceEdgeSqHalfSumD - dist (s.points 0) (s.points 1) ^ 2) *
      dist (s.points 0) (s.points 1) ^ 2 * dist (s.points 2) (s.points 3) ^ 2 +
    (s.tetFaceEdgeSqHalfSumD - dist (s.points 1) (s.points 2) ^ 2) *
      dist (s.points 1) (s.points 2) ^ 2 * dist (s.points 0) (s.points 3) ^ 2 +
    (s.tetFaceEdgeSqHalfSumD - dist (s.points 0) (s.points 2) ^ 2) *
      dist (s.points 0) (s.points 2) ^ 2 * dist (s.points 1) (s.points 3) ^ 2 -
    dist (s.points 0) (s.points 1) ^ 2 * dist (s.points 1) (s.points 2) ^ 2 *
      dist (s.points 0) (s.points 2) ^ 2

/-- Definitional unfolding of `Affine.Simplex.tetCircumWeightD`. -/
theorem tetCircumWeightD_def (s : Affine.Simplex ℝ P 3) :
    s.tetCircumWeightD =
      (s.tetFaceEdgeSqHalfSumD - dist (s.points 0) (s.points 1) ^ 2) *
          dist (s.points 0) (s.points 1) ^ 2 * dist (s.points 2) (s.points 3) ^ 2 +
        (s.tetFaceEdgeSqHalfSumD - dist (s.points 1) (s.points 2) ^ 2) *
          dist (s.points 1) (s.points 2) ^ 2 * dist (s.points 0) (s.points 3) ^ 2 +
        (s.tetFaceEdgeSqHalfSumD - dist (s.points 0) (s.points 2) ^ 2) *
          dist (s.points 0) (s.points 2) ^ 2 * dist (s.points 1) (s.points 3) ^ 2 -
        dist (s.points 0) (s.points 1) ^ 2 * dist (s.points 1) (s.points 2) ^ 2 *
          dist (s.points 0) (s.points 2) ^ 2 := by
  rfl

/-- Total circumcenter weight $U = U_A + U_B + U_C + U_D$. -/
def tetCircumWeightSum (s : Affine.Simplex ℝ P 3) : ℝ :=
  s.tetCircumWeightA + s.tetCircumWeightB + s.tetCircumWeightC + s.tetCircumWeightD

/-- Definitional unfolding of `Affine.Simplex.tetCircumWeightSum`. -/
theorem tetCircumWeightSum_def (s : Affine.Simplex ℝ P 3) :
    s.tetCircumWeightSum =
      s.tetCircumWeightA + s.tetCircumWeightB + s.tetCircumWeightC + s.tetCircumWeightD := by
  rfl

private lemma poly_weightSum_eq_four_mul_vol (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) :
    let dA := (1 / 2 : ℝ) * (bc2 + cd2 + bd2)
    let dB := (1 / 2 : ℝ) * (cd2 + ad2 + ac2)
    let dC := (1 / 2 : ℝ) * (ad2 + ab2 + bd2)
    let dD := (1 / 2 : ℝ) * (ab2 + bc2 + ac2)
    let uA := (dA - bc2) * bc2 * ad2 + (dA - cd2) * cd2 * ab2 +
      (dA - bd2) * bd2 * ac2 - bc2 * cd2 * bd2
    let uB := (dB - cd2) * cd2 * ab2 + (dB - ad2) * ad2 * bc2 +
      (dB - ac2) * ac2 * bd2 - cd2 * ad2 * ac2
    let uC := (dC - ad2) * ad2 * bc2 + (dC - ab2) * ab2 * cd2 +
      (dC - bd2) * bd2 * ac2 - ad2 * ab2 * bd2
    let uD := (dD - ab2) * ab2 * cd2 + (dD - bc2) * bc2 * ad2 +
      (dD - ac2) * ac2 * bd2 - ab2 * bc2 * ac2
    let vol := (1 / 2 : ℝ) * (ab2 * cd2 + bc2 * ad2 + ac2 * bd2) *
        ((1 / 2 : ℝ) * (ab2 + ac2 + ad2 + bc2 + cd2 + bd2)) -
      (1 / 2 : ℝ) * (ab2 * cd2 * (ab2 + cd2) + bc2 * ad2 * (bc2 + ad2) +
        ac2 * bd2 * (ac2 + bd2)) -
      (1 / 4 : ℝ) * (ab2 * bc2 * ac2 + bc2 * cd2 * bd2 + cd2 * ad2 * ac2 + ad2 * ab2 * bd2)
    uA + uB + uC + uD = 4 * vol := by
  dsimp only
  ring

/-- The sum of unnormalized circumcenter weights satisfies $U = 4 (t_1 - t_2 - t_3)$. -/
theorem tetCircumWeightSum_eq_four_mul_tetVolumePoly (s : Affine.Simplex ℝ P 3) :
    s.tetCircumWeightSum = 4 * s.tetVolumePoly := by
  rw [tetCircumWeightSum_def, tetCircumWeightA_def, tetCircumWeightB_def, tetCircumWeightC_def,
    tetCircumWeightD_def, tetFaceEdgeSqHalfSumA_def, tetFaceEdgeSqHalfSumB_def,
    tetFaceEdgeSqHalfSumC_def, tetFaceEdgeSqHalfSumD_def, tetVolumePoly_def, tetT1_def,
    tetOppEdgeSqProdHalfSum_def, tetEdgeSqHalfSum_def, tetT2_def, tetT3_def]
  exact poly_weightSum_eq_four_mul_vol _ _ _ _ _ _

/-- The sum of unnormalized circumcenter weights $U$ is strictly positive. -/
theorem tetCircumWeightSum_pos (s : Affine.Simplex ℝ P 3) : 0 < s.tetCircumWeightSum := by
  rw [s.tetCircumWeightSum_eq_four_mul_tetVolumePoly]
  linarith [s.tetVolumePoly_pos]

/-- The sum of unnormalized circumcenter weights $U$ is nonzero. -/
theorem tetCircumWeightSum_ne_zero (s : Affine.Simplex ℝ P 3) : s.tetCircumWeightSum ≠ 0 :=
  s.tetCircumWeightSum_pos.ne'

private lemma poly_crelleNum_eq (ab ac ad bc bd cd : ℝ) :
    let q := (1 / 2 : ℝ) * (ab * cd + bc * ad + ac * bd)
    q * (q - ab * cd) * (q - bc * ad) * (q - ac * bd) =
      -(1 / 16 : ℝ) *
        ((ab ^ 2 * cd ^ 2) ^ 2 + (bc ^ 2 * ad ^ 2) ^ 2 + (ac ^ 2 * bd ^ 2) ^ 2 -
          2 * (ab ^ 2 * cd ^ 2) * (bc ^ 2 * ad ^ 2) -
          2 * (ab ^ 2 * cd ^ 2) * (ac ^ 2 * bd ^ 2) -
          2 * (bc ^ 2 * ad ^ 2) * (ac ^ 2 * bd ^ 2)) := by
  dsimp only
  ring

private lemma poly_vertex_zero_dist_num_eq (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) :
    let dA := (1 / 2 : ℝ) * (bc2 + cd2 + bd2)
    let dB := (1 / 2 : ℝ) * (cd2 + ad2 + ac2)
    let dC := (1 / 2 : ℝ) * (ad2 + ab2 + bd2)
    let dD := (1 / 2 : ℝ) * (ab2 + bc2 + ac2)
    let uA := (dA - bc2) * bc2 * ad2 + (dA - cd2) * cd2 * ab2 +
      (dA - bd2) * bd2 * ac2 - bc2 * cd2 * bd2
    let uB := (dB - cd2) * cd2 * ab2 + (dB - ad2) * ad2 * bc2 +
      (dB - ac2) * ac2 * bd2 - cd2 * ad2 * ac2
    let uC := (dC - ad2) * ad2 * bc2 + (dC - ab2) * ab2 * cd2 +
      (dC - bd2) * bd2 * ac2 - ad2 * ab2 * bd2
    let uD := (dD - ab2) * ab2 * cd2 + (dD - bc2) * bc2 * ad2 +
      (dD - ac2) * ac2 * bd2 - ab2 * bc2 * ac2
    let u := uA + uB + uC + uD
    let vol := (1 / 2 : ℝ) * (ab2 * cd2 + bc2 * ad2 + ac2 * bd2) *
        ((1 / 2 : ℝ) * (ab2 + ac2 + ad2 + bc2 + cd2 + bd2)) -
      (1 / 2 : ℝ) * (ab2 * cd2 * (ab2 + cd2) + bc2 * ad2 * (bc2 + ad2) +
        ac2 * bd2 * (ac2 + bd2)) -
      (1 / 4 : ℝ) * (ab2 * bc2 * ac2 + bc2 * cd2 * bd2 + cd2 * ad2 * ac2 + ad2 * ab2 * bd2)
    let crelle := -(1 / 16 : ℝ) *
      ((ab2 * cd2) ^ 2 + (bc2 * ad2) ^ 2 + (ac2 * bd2) ^ 2 -
        2 * (ab2 * cd2) * (bc2 * ad2) -
        2 * (ab2 * cd2) * (ac2 * bd2) -
        2 * (bc2 * ad2) * (ac2 * bd2))
    (u - uA) * (uB * ab2 + uC * ac2 + uD * ad2) -
        uB * uC * bc2 - uC * uD * cd2 - uD * uB * bd2 =
      16 * crelle * vol := by
  dsimp only
  ring

private def tetCircumWeights (s : Affine.Simplex ℝ P 3) : Fin 4 → ℝ :=
  ![s.tetCircumWeightA / s.tetCircumWeightSum,
    s.tetCircumWeightB / s.tetCircumWeightSum,
    s.tetCircumWeightC / s.tetCircumWeightSum,
    s.tetCircumWeightD / s.tetCircumWeightSum]

private lemma tetCircumWeights_zero (s : Affine.Simplex ℝ P 3) :
    s.tetCircumWeights 0 = s.tetCircumWeightA / s.tetCircumWeightSum := rfl

private lemma tetCircumWeights_one (s : Affine.Simplex ℝ P 3) :
    s.tetCircumWeights 1 = s.tetCircumWeightB / s.tetCircumWeightSum := rfl

private lemma tetCircumWeights_two (s : Affine.Simplex ℝ P 3) :
    s.tetCircumWeights 2 = s.tetCircumWeightC / s.tetCircumWeightSum := rfl

private lemma tetCircumWeights_three (s : Affine.Simplex ℝ P 3) :
    s.tetCircumWeights 3 = s.tetCircumWeightD / s.tetCircumWeightSum := rfl

private lemma sum_tetCircumWeights (s : Affine.Simplex ℝ P 3) :
    ∑ i : Fin 4, s.tetCircumWeights i = 1 := by
  rw [Fin.sum_univ_four, tetCircumWeights_zero, tetCircumWeights_one, tetCircumWeights_two,
    tetCircumWeights_three, ← add_div, ← add_div, ← add_div, ← tetCircumWeightSum_def,
    div_self s.tetCircumWeightSum_ne_zero]

private lemma tetCircum_dist_ratio {u u0 u1 u2 u3 e01 e02 e03 e12 e23 e13 vol crelle : ℝ}
    (hu : u ≠ 0) (hvol : vol ≠ 0) (hu_eq : u = 4 * vol)
    (hnum : (u - u0) * (u1 * e01 + u2 * e02 + u3 * e03) -
      u1 * u2 * e12 - u2 * u3 * e23 - u3 * u1 * e13 = 16 * crelle * vol) :
    (1 - u0 / u) * (u1 / u * e01 + u2 / u * e02 + u3 / u * e03) -
      u1 / u * (u2 / u) * e12 - u2 / u * (u3 / u) * e23 - u3 / u * (u1 / u) * e13 =
      crelle / vol := by
  have hlhs :
      (1 - u0 / u) * (u1 / u * e01 + u2 / u * e02 + u3 / u * e03) -
        u1 / u * (u2 / u) * e12 - u2 / u * (u3 / u) * e23 - u3 / u * (u1 / u) * e13 =
      ((u - u0) * (u1 * e01 + u2 * e02 + u3 * e03) -
        u1 * u2 * e12 - u2 * u3 * e23 - u3 * u1 * e13) / u ^ 2 := by
    field_simp [hu]
  rw [hlhs, hnum, hu_eq]
  field_simp [hvol]
  ring

private def cmUA (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) : ℝ :=
  let dA := (1 / 2 : ℝ) * (bc2 + cd2 + bd2)
  (dA - bc2) * bc2 * ad2 + (dA - cd2) * cd2 * ab2 + (dA - bd2) * bd2 * ac2 - bc2 * cd2 * bd2

private def cmUB (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) : ℝ :=
  let dB := (1 / 2 : ℝ) * (cd2 + ad2 + ac2)
  (dB - cd2) * cd2 * ab2 + (dB - ad2) * ad2 * bc2 + (dB - ac2) * ac2 * bd2 - cd2 * ad2 * ac2

private def cmUC (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) : ℝ :=
  let dC := (1 / 2 : ℝ) * (ad2 + ab2 + bd2)
  (dC - ad2) * ad2 * bc2 + (dC - ab2) * ab2 * cd2 + (dC - bd2) * bd2 * ac2 - ad2 * ab2 * bd2

private def cmUD (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) : ℝ :=
  let dD := (1 / 2 : ℝ) * (ab2 + bc2 + ac2)
  (dD - ab2) * ab2 * cd2 + (dD - bc2) * bc2 * ad2 + (dD - ac2) * ac2 * bd2 - ab2 * bc2 * ac2

private def cmVol (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ab2 * cd2 + bc2 * ad2 + ac2 * bd2) *
      ((1 / 2 : ℝ) * (ab2 + ac2 + ad2 + bc2 + cd2 + bd2)) -
    (1 / 2 : ℝ) * (ab2 * cd2 * (ab2 + cd2) + bc2 * ad2 * (bc2 + ad2) +
      ac2 * bd2 * (ac2 + bd2)) -
    (1 / 4 : ℝ) * (ab2 * bc2 * ac2 + bc2 * cd2 * bd2 + cd2 * ad2 * ac2 + ad2 * ab2 * bd2)

private def cmCrelle (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) : ℝ :=
  -(1 / 16 : ℝ) *
    ((ab2 * cd2) ^ 2 + (bc2 * ad2) ^ 2 + (ac2 * bd2) ^ 2 -
      2 * (ab2 * cd2) * (bc2 * ad2) -
      2 * (ab2 * cd2) * (ac2 * bd2) -
      2 * (bc2 * ad2) * (ac2 * bd2))

private lemma cm_cycle (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) :
    cmUA bc2 bd2 ab2 cd2 ac2 ad2 = cmUB ab2 ac2 ad2 bc2 bd2 cd2 ∧
    cmUB bc2 bd2 ab2 cd2 ac2 ad2 = cmUC ab2 ac2 ad2 bc2 bd2 cd2 ∧
    cmUC bc2 bd2 ab2 cd2 ac2 ad2 = cmUD ab2 ac2 ad2 bc2 bd2 cd2 ∧
    cmUD bc2 bd2 ab2 cd2 ac2 ad2 = cmUA ab2 ac2 ad2 bc2 bd2 cd2 ∧
    cmVol bc2 bd2 ab2 cd2 ac2 ad2 = cmVol ab2 ac2 ad2 bc2 bd2 cd2 ∧
    cmCrelle bc2 bd2 ab2 cd2 ac2 ad2 = cmCrelle ab2 ac2 ad2 bc2 bd2 cd2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cmUA, cmUB, cmUC, cmUD, cmVol, cmCrelle] <;> ring

private lemma cm_num_zero (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) :
    (cmUA ab2 ac2 ad2 bc2 bd2 cd2 + cmUB ab2 ac2 ad2 bc2 bd2 cd2 +
        cmUC ab2 ac2 ad2 bc2 bd2 cd2 + cmUD ab2 ac2 ad2 bc2 bd2 cd2 -
        cmUA ab2 ac2 ad2 bc2 bd2 cd2) *
      (cmUB ab2 ac2 ad2 bc2 bd2 cd2 * ab2 + cmUC ab2 ac2 ad2 bc2 bd2 cd2 * ac2 +
        cmUD ab2 ac2 ad2 bc2 bd2 cd2 * ad2) -
      cmUB ab2 ac2 ad2 bc2 bd2 cd2 * cmUC ab2 ac2 ad2 bc2 bd2 cd2 * bc2 -
      cmUC ab2 ac2 ad2 bc2 bd2 cd2 * cmUD ab2 ac2 ad2 bc2 bd2 cd2 * cd2 -
      cmUD ab2 ac2 ad2 bc2 bd2 cd2 * cmUB ab2 ac2 ad2 bc2 bd2 cd2 * bd2 =
    16 * cmCrelle ab2 ac2 ad2 bc2 bd2 cd2 * cmVol ab2 ac2 ad2 bc2 bd2 cd2 :=
  poly_vertex_zero_dist_num_eq ab2 ac2 ad2 bc2 bd2 cd2

private lemma cm_num_one (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) :
    (cmUA ab2 ac2 ad2 bc2 bd2 cd2 + cmUB ab2 ac2 ad2 bc2 bd2 cd2 +
        cmUC ab2 ac2 ad2 bc2 bd2 cd2 + cmUD ab2 ac2 ad2 bc2 bd2 cd2 -
        cmUB ab2 ac2 ad2 bc2 bd2 cd2) *
      (cmUC ab2 ac2 ad2 bc2 bd2 cd2 * bc2 + cmUD ab2 ac2 ad2 bc2 bd2 cd2 * bd2 +
        cmUA ab2 ac2 ad2 bc2 bd2 cd2 * ab2) -
      cmUC ab2 ac2 ad2 bc2 bd2 cd2 * cmUD ab2 ac2 ad2 bc2 bd2 cd2 * cd2 -
      cmUD ab2 ac2 ad2 bc2 bd2 cd2 * cmUA ab2 ac2 ad2 bc2 bd2 cd2 * ad2 -
      cmUA ab2 ac2 ad2 bc2 bd2 cd2 * cmUC ab2 ac2 ad2 bc2 bd2 cd2 * ac2 =
    16 * cmCrelle ab2 ac2 ad2 bc2 bd2 cd2 * cmVol ab2 ac2 ad2 bc2 bd2 cd2 := by
  have h := cm_num_zero bc2 bd2 ab2 cd2 ac2 ad2
  obtain ⟨hA, hB, hC, hD, hV, hCr⟩ := cm_cycle ab2 ac2 ad2 bc2 bd2 cd2
  rw [hA, hB, hC, hD, hV, hCr] at h
  linarith

private lemma cm_num_two (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) :
    (cmUA ab2 ac2 ad2 bc2 bd2 cd2 + cmUB ab2 ac2 ad2 bc2 bd2 cd2 +
        cmUC ab2 ac2 ad2 bc2 bd2 cd2 + cmUD ab2 ac2 ad2 bc2 bd2 cd2 -
        cmUC ab2 ac2 ad2 bc2 bd2 cd2) *
      (cmUD ab2 ac2 ad2 bc2 bd2 cd2 * cd2 + cmUA ab2 ac2 ad2 bc2 bd2 cd2 * ac2 +
        cmUB ab2 ac2 ad2 bc2 bd2 cd2 * bc2) -
      cmUD ab2 ac2 ad2 bc2 bd2 cd2 * cmUA ab2 ac2 ad2 bc2 bd2 cd2 * ad2 -
      cmUA ab2 ac2 ad2 bc2 bd2 cd2 * cmUB ab2 ac2 ad2 bc2 bd2 cd2 * ab2 -
      cmUB ab2 ac2 ad2 bc2 bd2 cd2 * cmUD ab2 ac2 ad2 bc2 bd2 cd2 * bd2 =
    16 * cmCrelle ab2 ac2 ad2 bc2 bd2 cd2 * cmVol ab2 ac2 ad2 bc2 bd2 cd2 := by
  have h := cm_num_one bc2 bd2 ab2 cd2 ac2 ad2
  obtain ⟨hA, hB, hC, hD, hV, hCr⟩ := cm_cycle ab2 ac2 ad2 bc2 bd2 cd2
  rw [hA, hB, hC, hD, hV, hCr] at h
  linarith

private lemma cm_num_three (ab2 ac2 ad2 bc2 bd2 cd2 : ℝ) :
    (cmUA ab2 ac2 ad2 bc2 bd2 cd2 + cmUB ab2 ac2 ad2 bc2 bd2 cd2 +
        cmUC ab2 ac2 ad2 bc2 bd2 cd2 + cmUD ab2 ac2 ad2 bc2 bd2 cd2 -
        cmUD ab2 ac2 ad2 bc2 bd2 cd2) *
      (cmUA ab2 ac2 ad2 bc2 bd2 cd2 * ad2 + cmUB ab2 ac2 ad2 bc2 bd2 cd2 * bd2 +
        cmUC ab2 ac2 ad2 bc2 bd2 cd2 * cd2) -
      cmUA ab2 ac2 ad2 bc2 bd2 cd2 * cmUB ab2 ac2 ad2 bc2 bd2 cd2 * ab2 -
      cmUB ab2 ac2 ad2 bc2 bd2 cd2 * cmUC ab2 ac2 ad2 bc2 bd2 cd2 * bc2 -
      cmUC ab2 ac2 ad2 bc2 bd2 cd2 * cmUA ab2 ac2 ad2 bc2 bd2 cd2 * ac2 =
    16 * cmCrelle ab2 ac2 ad2 bc2 bd2 cd2 * cmVol ab2 ac2 ad2 bc2 bd2 cd2 := by
  have h := cm_num_two bc2 bd2 ab2 cd2 ac2 ad2
  obtain ⟨hA, hB, hC, hD, hV, hCr⟩ := cm_cycle ab2 ac2 ad2 bc2 bd2 cd2
  rw [hA, hB, hC, hD, hV, hCr] at h
  linarith

private lemma tetCircumcenterCandidate_dist_sq (s : Affine.Simplex ℝ P 3) :
    let Q' : P := Finset.univ.affineCombination ℝ s.points s.tetCircumWeights
    Q' ∈ affineSpan ℝ (Set.range s.points) ∧
      ∀ k : Fin 4, dist (s.points k) Q' ^ 2 = s.tetCrelleNum / s.tetVolumePoly := by
  intro Q'
  have hU : s.tetCircumWeightSum ≠ 0 := s.tetCircumWeightSum_ne_zero
  have hvol : s.tetVolumePoly ≠ 0 := s.tetVolumePoly_pos.ne'
  have hwsum : ∑ i : Fin 4, s.tetCircumWeights i = 1 := s.sum_tetCircumWeights
  have hQ'_mem : Q' ∈ affineSpan ℝ (Set.range s.points) :=
    affineCombination_mem_affineSpan hwsum _
  have hQ'_bary : barycentricCoord s Q' = s.tetCircumWeights :=
    barycentricCoord_affineCombination s hwsum
  have hcrelle : s.tetCrelleNum =
      cmCrelle (dist (s.points 0) (s.points 1) ^ 2) (dist (s.points 0) (s.points 2) ^ 2)
        (dist (s.points 0) (s.points 3) ^ 2) (dist (s.points 1) (s.points 2) ^ 2)
        (dist (s.points 1) (s.points 3) ^ 2) (dist (s.points 2) (s.points 3) ^ 2) := by
    rw [tetCrelleNum_def, tetOppEdgeProdHalfSum_def, cmCrelle]
    exact poly_crelleNum_eq _ _ _ _ _ _
  have hU_eq : s.tetCircumWeightSum = 4 * s.tetVolumePoly :=
    s.tetCircumWeightSum_eq_four_mul_tetVolumePoly
  have hVol_eq : s.tetVolumePoly =
      cmVol (dist (s.points 0) (s.points 1) ^ 2) (dist (s.points 0) (s.points 2) ^ 2)
        (dist (s.points 0) (s.points 3) ^ 2) (dist (s.points 1) (s.points 2) ^ 2)
        (dist (s.points 1) (s.points 3) ^ 2) (dist (s.points 2) (s.points 3) ^ 2) := by
    rw [tetVolumePoly_def, tetT1_def, tetOppEdgeSqProdHalfSum_def, tetEdgeSqHalfSum_def,
      tetT2_def, tetT3_def, cmVol]
  have hUA_eq : s.tetCircumWeightA =
      cmUA (dist (s.points 0) (s.points 1) ^ 2) (dist (s.points 0) (s.points 2) ^ 2)
        (dist (s.points 0) (s.points 3) ^ 2) (dist (s.points 1) (s.points 2) ^ 2)
        (dist (s.points 1) (s.points 3) ^ 2) (dist (s.points 2) (s.points 3) ^ 2) := by
    rw [tetCircumWeightA_def, tetFaceEdgeSqHalfSumA_def, cmUA]
  have hUB_eq : s.tetCircumWeightB =
      cmUB (dist (s.points 0) (s.points 1) ^ 2) (dist (s.points 0) (s.points 2) ^ 2)
        (dist (s.points 0) (s.points 3) ^ 2) (dist (s.points 1) (s.points 2) ^ 2)
        (dist (s.points 1) (s.points 3) ^ 2) (dist (s.points 2) (s.points 3) ^ 2) := by
    rw [tetCircumWeightB_def, tetFaceEdgeSqHalfSumB_def, cmUB]
  have hUC_eq : s.tetCircumWeightC =
      cmUC (dist (s.points 0) (s.points 1) ^ 2) (dist (s.points 0) (s.points 2) ^ 2)
        (dist (s.points 0) (s.points 3) ^ 2) (dist (s.points 1) (s.points 2) ^ 2)
        (dist (s.points 1) (s.points 3) ^ 2) (dist (s.points 2) (s.points 3) ^ 2) := by
    rw [tetCircumWeightC_def, tetFaceEdgeSqHalfSumC_def, cmUC]
  have hUD_eq : s.tetCircumWeightD =
      cmUD (dist (s.points 0) (s.points 1) ^ 2) (dist (s.points 0) (s.points 2) ^ 2)
        (dist (s.points 0) (s.points 3) ^ 2) (dist (s.points 1) (s.points 2) ^ 2)
        (dist (s.points 1) (s.points 3) ^ 2) (dist (s.points 2) (s.points 3) ^ 2) := by
    rw [tetCircumWeightD_def, tetFaceEdgeSqHalfSumD_def, cmUD]
  refine ⟨hQ'_mem, fun k ↦ ?_⟩
  match k with
  | 0 =>
    rw [s.tet_dist_vertex_zero_sq hQ'_mem, hQ'_bary, tetCircumWeights_zero, tetCircumWeights_one,
      tetCircumWeights_two, tetCircumWeights_three]
    refine tetCircum_dist_ratio hU hvol hU_eq ?_
    rw [tetCircumWeightSum_def, hUA_eq, hUB_eq, hUC_eq, hUD_eq, hcrelle, hVol_eq]
    exact cm_num_zero _ _ _ _ _ _
  | 1 =>
    rw [s.tet_dist_vertex_one_sq hQ'_mem, hQ'_bary, tetCircumWeights_zero, tetCircumWeights_one,
      tetCircumWeights_two, tetCircumWeights_three]
    refine tetCircum_dist_ratio hU hvol hU_eq ?_
    rw [tetCircumWeightSum_def, hUA_eq, hUB_eq, hUC_eq, hUD_eq, hcrelle, hVol_eq]
    exact cm_num_one _ _ _ _ _ _
  | 2 =>
    rw [s.tet_dist_vertex_two_sq hQ'_mem, hQ'_bary, tetCircumWeights_zero, tetCircumWeights_one,
      tetCircumWeights_two, tetCircumWeights_three]
    refine tetCircum_dist_ratio hU hvol hU_eq ?_
    rw [tetCircumWeightSum_def, hUA_eq, hUB_eq, hUC_eq, hUD_eq, hcrelle, hVol_eq]
    exact cm_num_two _ _ _ _ _ _
  | 3 =>
    rw [s.tet_dist_vertex_three_sq hQ'_mem, hQ'_bary, tetCircumWeights_zero, tetCircumWeights_one,
      tetCircumWeights_two, tetCircumWeights_three]
    refine tetCircum_dist_ratio hU hvol hU_eq ?_
    rw [tetCircumWeightSum_def, hUA_eq, hUB_eq, hUC_eq, hUD_eq, hcrelle, hVol_eq]
    exact cm_num_three _ _ _ _ _ _

/-- The barycentric coordinates of the circumcenter of a tetrahedron are
$\beta_i^Q = U_i / U$ for $i = 0, 1, 2, 3$. -/
theorem barycentricCoord_circumcenter_eq_weight_div (s : Affine.Simplex ℝ P 3) :
    barycentricCoord s s.circumcenter =
      ![s.tetCircumWeightA / s.tetCircumWeightSum,
        s.tetCircumWeightB / s.tetCircumWeightSum,
        s.tetCircumWeightC / s.tetCircumWeightSum,
        s.tetCircumWeightD / s.tetCircumWeightSum] := by
  let Q' : P := Finset.univ.affineCombination ℝ s.points s.tetCircumWeights
  obtain ⟨hQ'_mem, hdist_sq⟩ := s.tetCircumcenterCandidate_dist_sq
  have hnonneg : 0 ≤ s.tetCrelleNum / s.tetVolumePoly := by
    rw [← hdist_sq 0]
    positivity
  let r : ℝ := Real.sqrt (s.tetCrelleNum / s.tetVolumePoly)
  have hr : ∀ k : Fin 4, dist (s.points k) Q' = r := by
    intro k
    refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp ?_
    rw [hdist_sq k, Real.sq_sqrt hnonneg]
  have hQ'_eq : Q' = s.circumcenter := s.eq_circumcenter_of_dist_eq hQ'_mem hr
  rw [← hQ'_eq]
  exact barycentricCoord_affineCombination s s.sum_tetCircumWeights

/-- Coordinate `0` ($A$) of the circumcenter of a tetrahedron equals $U_A / U$. -/
@[simp]
theorem barycentricCoord_circumcenter_zero (s : Affine.Simplex ℝ P 3) :
    barycentricCoord s s.circumcenter 0 = s.tetCircumWeightA / s.tetCircumWeightSum := by
  rw [s.barycentricCoord_circumcenter_eq_weight_div]
  rfl

/-- Coordinate `1` ($B$) of the circumcenter of a tetrahedron equals $U_B / U$. -/
@[simp]
theorem barycentricCoord_circumcenter_one (s : Affine.Simplex ℝ P 3) :
    barycentricCoord s s.circumcenter 1 = s.tetCircumWeightB / s.tetCircumWeightSum := by
  rw [s.barycentricCoord_circumcenter_eq_weight_div]
  rfl

/-- Coordinate `2` ($C$) of the circumcenter of a tetrahedron equals $U_C / U$. -/
@[simp]
theorem barycentricCoord_circumcenter_two (s : Affine.Simplex ℝ P 3) :
    barycentricCoord s s.circumcenter 2 = s.tetCircumWeightC / s.tetCircumWeightSum := by
  rw [s.barycentricCoord_circumcenter_eq_weight_div]
  rfl

/-- Coordinate `3` ($D$) of the circumcenter of a tetrahedron equals $U_D / U$. -/
@[simp]
theorem barycentricCoord_circumcenter_three (s : Affine.Simplex ℝ P 3) :
    barycentricCoord s s.circumcenter 3 = s.tetCircumWeightD / s.tetCircumWeightSum := by
  rw [s.barycentricCoord_circumcenter_eq_weight_div]
  rfl

/-- Edge-length formula for the squared circumradius of a tetrahedron:
$R^2 = \frac{q(q - AB\cdot CD)(q - BC\cdot AD)(q - AC\cdot BD)}{t_1 - t_2 - t_3}$. -/
theorem circumradius_sq_eq_crelle (s : Affine.Simplex ℝ P 3) :
    s.circumradius ^ 2 = s.tetCrelleNum / s.tetVolumePoly := by
  let Q' : P := Finset.univ.affineCombination ℝ s.points s.tetCircumWeights
  obtain ⟨hQ'_mem, hdist_sq⟩ := s.tetCircumcenterCandidate_dist_sq
  have hnonneg : 0 ≤ s.tetCrelleNum / s.tetVolumePoly := by
    rw [← hdist_sq 0]
    positivity
  let r : ℝ := Real.sqrt (s.tetCrelleNum / s.tetVolumePoly)
  have hr : ∀ k : Fin 4, dist (s.points k) Q' = r := by
    intro k
    refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp ?_
    rw [hdist_sq k, Real.sq_sqrt hnonneg]
  have hr_eq : r = s.circumradius := s.eq_circumradius_of_dist_eq hQ'_mem hr
  rw [← hr_eq, Real.sq_sqrt hnonneg]

/-- The Crelle numerator $q(q - AB\cdot CD)(q - BC\cdot AD)(q - AC\cdot BD)$ is strictly
positive for any nondegenerate tetrahedron. -/
theorem tetCrelleNum_pos (s : Affine.Simplex ℝ P 3) : 0 < s.tetCrelleNum := by
  have hR : 0 < s.circumradius ^ 2 := sq_pos_of_pos s.circumradius_pos
  have hV : 0 < s.tetVolumePoly := s.tetVolumePoly_pos
  have hcr := s.circumradius_sq_eq_crelle
  have hmul : s.circumradius ^ 2 * s.tetVolumePoly = s.tetCrelleNum := by
    rw [hcr, div_mul_cancel₀ _ hV.ne']
  rw [← hmul]
  exact mul_pos hR hV

/-- Crelle's formula relating volume, circumradius, and opposite edge-length products:
$36 V^2 R^2 = q(q - AB\cdot CD)(q - BC\cdot AD)(q - AC\cdot BD)$. -/
theorem crelle_formula (s : Affine.Simplex ℝ P 3) :
    36 * s.volume ^ 2 * s.circumradius ^ 2 = s.tetCrelleNum := by
  rw [← s.tetVolumePoly_eq_thirtySix_mul_volume_sq, s.circumradius_sq_eq_crelle,
    mul_div_cancel₀ _ s.tetVolumePoly_pos.ne']

/-- Vertex-based circumradius formula from vertex `0` ($A$). -/
theorem circumradius_sq_eq_vertex_zero (s : Affine.Simplex ℝ P 3) :
    s.circumradius ^ 2 =
      (1 - barycentricCoord s s.circumcenter 0) *
          (barycentricCoord s s.circumcenter 1 * dist (s.points 0) (s.points 1) ^ 2 +
            barycentricCoord s s.circumcenter 2 * dist (s.points 0) (s.points 2) ^ 2 +
            barycentricCoord s s.circumcenter 3 * dist (s.points 0) (s.points 3) ^ 2) -
        barycentricCoord s s.circumcenter 1 * barycentricCoord s s.circumcenter 2 *
          dist (s.points 1) (s.points 2) ^ 2 -
        barycentricCoord s s.circumcenter 2 * barycentricCoord s s.circumcenter 3 *
          dist (s.points 2) (s.points 3) ^ 2 -
        barycentricCoord s s.circumcenter 3 * barycentricCoord s s.circumcenter 1 *
          dist (s.points 1) (s.points 3) ^ 2 := by
  rw [← s.dist_circumcenter_eq_circumradius 0]
  exact s.tet_dist_vertex_zero_sq s.circumcenter_mem_affineSpan

/-- Vertex-based circumradius formula from vertex `1` ($B$). -/
theorem circumradius_sq_eq_vertex_one (s : Affine.Simplex ℝ P 3) :
    s.circumradius ^ 2 =
      (1 - barycentricCoord s s.circumcenter 1) *
          (barycentricCoord s s.circumcenter 2 * dist (s.points 1) (s.points 2) ^ 2 +
            barycentricCoord s s.circumcenter 3 * dist (s.points 1) (s.points 3) ^ 2 +
            barycentricCoord s s.circumcenter 0 * dist (s.points 0) (s.points 1) ^ 2) -
        barycentricCoord s s.circumcenter 2 * barycentricCoord s s.circumcenter 3 *
          dist (s.points 2) (s.points 3) ^ 2 -
        barycentricCoord s s.circumcenter 3 * barycentricCoord s s.circumcenter 0 *
          dist (s.points 0) (s.points 3) ^ 2 -
        barycentricCoord s s.circumcenter 0 * barycentricCoord s s.circumcenter 2 *
          dist (s.points 0) (s.points 2) ^ 2 := by
  rw [← s.dist_circumcenter_eq_circumradius 1]
  exact s.tet_dist_vertex_one_sq s.circumcenter_mem_affineSpan

/-- Vertex-based circumradius formula from vertex `2` ($C$). -/
theorem circumradius_sq_eq_vertex_two (s : Affine.Simplex ℝ P 3) :
    s.circumradius ^ 2 =
      (1 - barycentricCoord s s.circumcenter 2) *
          (barycentricCoord s s.circumcenter 3 * dist (s.points 2) (s.points 3) ^ 2 +
            barycentricCoord s s.circumcenter 0 * dist (s.points 0) (s.points 2) ^ 2 +
            barycentricCoord s s.circumcenter 1 * dist (s.points 1) (s.points 2) ^ 2) -
        barycentricCoord s s.circumcenter 3 * barycentricCoord s s.circumcenter 0 *
          dist (s.points 0) (s.points 3) ^ 2 -
        barycentricCoord s s.circumcenter 0 * barycentricCoord s s.circumcenter 1 *
          dist (s.points 0) (s.points 1) ^ 2 -
        barycentricCoord s s.circumcenter 1 * barycentricCoord s s.circumcenter 3 *
          dist (s.points 1) (s.points 3) ^ 2 := by
  rw [← s.dist_circumcenter_eq_circumradius 2]
  exact s.tet_dist_vertex_two_sq s.circumcenter_mem_affineSpan

/-- Vertex-based circumradius formula from vertex `3` ($D$). -/
theorem circumradius_sq_eq_vertex_three (s : Affine.Simplex ℝ P 3) :
    s.circumradius ^ 2 =
      (1 - barycentricCoord s s.circumcenter 3) *
          (barycentricCoord s s.circumcenter 0 * dist (s.points 0) (s.points 3) ^ 2 +
            barycentricCoord s s.circumcenter 1 * dist (s.points 1) (s.points 3) ^ 2 +
            barycentricCoord s s.circumcenter 2 * dist (s.points 2) (s.points 3) ^ 2) -
        barycentricCoord s s.circumcenter 0 * barycentricCoord s s.circumcenter 1 *
          dist (s.points 0) (s.points 1) ^ 2 -
        barycentricCoord s s.circumcenter 1 * barycentricCoord s s.circumcenter 2 *
          dist (s.points 1) (s.points 2) ^ 2 -
        barycentricCoord s s.circumcenter 2 * barycentricCoord s s.circumcenter 0 *
          dist (s.points 0) (s.points 2) ^ 2 := by
  rw [← s.dist_circumcenter_eq_circumradius 3]
  exact s.tet_dist_vertex_three_sq s.circumcenter_mem_affineSpan

/-- General bilinear barycentric formula for the squared circumradius of a tetrahedron using
an arbitrary point `p` in its affine span. -/
theorem circumradius_sq_eq_bilinear_barycentric (s : Affine.Simplex ℝ P 3) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    s.circumradius ^ 2 =
      (barycentricCoord s p 0 * barycentricCoord s s.circumcenter 1 +
          barycentricCoord s s.circumcenter 0 * barycentricCoord s p 1 -
          barycentricCoord s s.circumcenter 0 * barycentricCoord s s.circumcenter 1) *
        dist (s.points 0) (s.points 1) ^ 2 +
      (barycentricCoord s p 0 * barycentricCoord s s.circumcenter 2 +
          barycentricCoord s s.circumcenter 0 * barycentricCoord s p 2 -
          barycentricCoord s s.circumcenter 0 * barycentricCoord s s.circumcenter 2) *
        dist (s.points 0) (s.points 2) ^ 2 +
      (barycentricCoord s p 0 * barycentricCoord s s.circumcenter 3 +
          barycentricCoord s s.circumcenter 0 * barycentricCoord s p 3 -
          barycentricCoord s s.circumcenter 0 * barycentricCoord s s.circumcenter 3) *
        dist (s.points 0) (s.points 3) ^ 2 +
      (barycentricCoord s p 1 * barycentricCoord s s.circumcenter 2 +
          barycentricCoord s s.circumcenter 1 * barycentricCoord s p 2 -
          barycentricCoord s s.circumcenter 1 * barycentricCoord s s.circumcenter 2) *
        dist (s.points 1) (s.points 2) ^ 2 +
      (barycentricCoord s p 2 * barycentricCoord s s.circumcenter 3 +
          barycentricCoord s s.circumcenter 2 * barycentricCoord s p 3 -
          barycentricCoord s s.circumcenter 2 * barycentricCoord s s.circumcenter 3) *
        dist (s.points 2) (s.points 3) ^ 2 +
      (barycentricCoord s s.circumcenter 3 * barycentricCoord s p 1 +
          barycentricCoord s p 3 * barycentricCoord s s.circumcenter 1 -
          barycentricCoord s s.circumcenter 3 * barycentricCoord s s.circumcenter 1) *
        dist (s.points 1) (s.points 3) ^ 2 := by
  have h1 := s.tet_dist_circumcenter_sq_eq_circumradius_sq_sub hp
  have h2 := s.tet_dist_sq_eq_neg_sum_barycentricCoord_sub hp s.circumcenter_mem_affineSpan
  rw [dist_comm p s.circumcenter] at h2
  linarith

/-- General bilinear formula for the squared circumradius expressed via the unnormalized
circumcenter weights $U_A, U_B, U_C, U_D$ and $U$:
$R^2 = \frac{1}{U^2} \sum_{i < j} (U (\beta_j^p U_i + \beta_i^p U_j) - U_i U_j) d_{ij}^2$. -/
theorem circumradius_sq_eq_bilinear_weights (s : Affine.Simplex ℝ P 3) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    s.circumradius ^ 2 =
      (1 / s.tetCircumWeightSum ^ 2) *
        ((s.tetCircumWeightSum *
            (barycentricCoord s p 1 * s.tetCircumWeightA +
              barycentricCoord s p 0 * s.tetCircumWeightB) -
            s.tetCircumWeightA * s.tetCircumWeightB) * dist (s.points 0) (s.points 1) ^ 2 +
          (s.tetCircumWeightSum *
            (barycentricCoord s p 2 * s.tetCircumWeightA +
              barycentricCoord s p 0 * s.tetCircumWeightC) -
            s.tetCircumWeightA * s.tetCircumWeightC) * dist (s.points 0) (s.points 2) ^ 2 +
          (s.tetCircumWeightSum *
            (barycentricCoord s p 3 * s.tetCircumWeightA +
              barycentricCoord s p 0 * s.tetCircumWeightD) -
            s.tetCircumWeightA * s.tetCircumWeightD) * dist (s.points 0) (s.points 3) ^ 2 +
          (s.tetCircumWeightSum *
            (barycentricCoord s p 2 * s.tetCircumWeightB +
              barycentricCoord s p 1 * s.tetCircumWeightC) -
            s.tetCircumWeightB * s.tetCircumWeightC) * dist (s.points 1) (s.points 2) ^ 2 +
          (s.tetCircumWeightSum *
            (barycentricCoord s p 3 * s.tetCircumWeightC +
              barycentricCoord s p 2 * s.tetCircumWeightD) -
            s.tetCircumWeightC * s.tetCircumWeightD) * dist (s.points 2) (s.points 3) ^ 2 +
          (s.tetCircumWeightSum *
            (barycentricCoord s p 3 * s.tetCircumWeightB +
              barycentricCoord s p 1 * s.tetCircumWeightD) -
            s.tetCircumWeightD * s.tetCircumWeightB) * dist (s.points 1) (s.points 3) ^ 2) := by
  have h := s.circumradius_sq_eq_bilinear_barycentric hp
  rw [s.barycentricCoord_circumcenter_zero, s.barycentricCoord_circumcenter_one,
    s.barycentricCoord_circumcenter_two, s.barycentricCoord_circumcenter_three] at h
  have hU : s.tetCircumWeightSum ≠ 0 := s.tetCircumWeightSum_ne_zero
  rw [h]
  field_simp [hU]
  ring

/-- Quadratic circumcenter-coordinate formula for the squared circumradius. -/
theorem circumradius_sq_eq_quadratic_barycentric (s : Affine.Simplex ℝ P 3) :
    s.circumradius ^ 2 =
      barycentricCoord s s.circumcenter 0 * barycentricCoord s s.circumcenter 1 *
          dist (s.points 0) (s.points 1) ^ 2 +
        barycentricCoord s s.circumcenter 0 * barycentricCoord s s.circumcenter 2 *
          dist (s.points 0) (s.points 2) ^ 2 +
        barycentricCoord s s.circumcenter 0 * barycentricCoord s s.circumcenter 3 *
          dist (s.points 0) (s.points 3) ^ 2 +
        barycentricCoord s s.circumcenter 1 * barycentricCoord s s.circumcenter 2 *
          dist (s.points 1) (s.points 2) ^ 2 +
        barycentricCoord s s.circumcenter 2 * barycentricCoord s s.circumcenter 3 *
          dist (s.points 2) (s.points 3) ^ 2 +
        barycentricCoord s s.circumcenter 3 * barycentricCoord s s.circumcenter 1 *
          dist (s.points 1) (s.points 3) ^ 2 := by
  have h := s.circumradius_sq_eq_bilinear_barycentric s.circumcenter_mem_affineSpan
  linarith

/-- Quadratic weight formula for the squared circumradius in terms of $U_A, U_B, U_C, U_D, U$. -/
theorem circumradius_sq_eq_quadratic_weights (s : Affine.Simplex ℝ P 3) :
    s.circumradius ^ 2 =
      (1 / s.tetCircumWeightSum ^ 2) *
        (s.tetCircumWeightA * s.tetCircumWeightB * dist (s.points 0) (s.points 1) ^ 2 +
          s.tetCircumWeightA * s.tetCircumWeightC * dist (s.points 0) (s.points 2) ^ 2 +
          s.tetCircumWeightA * s.tetCircumWeightD * dist (s.points 0) (s.points 3) ^ 2 +
          s.tetCircumWeightB * s.tetCircumWeightC * dist (s.points 1) (s.points 2) ^ 2 +
          s.tetCircumWeightC * s.tetCircumWeightD * dist (s.points 2) (s.points 3) ^ 2 +
          s.tetCircumWeightD * s.tetCircumWeightB * dist (s.points 1) (s.points 3) ^ 2) := by
  have h := s.circumradius_sq_eq_quadratic_barycentric
  rw [s.barycentricCoord_circumcenter_zero, s.barycentricCoord_circumcenter_one,
    s.barycentricCoord_circumcenter_two, s.barycentricCoord_circumcenter_three] at h
  have hU : s.tetCircumWeightSum ≠ 0 := s.tetCircumWeightSum_ne_zero
  rw [h]
  field_simp [hU]

/-- Centroid-specialized barycentric formula for the squared circumradius. -/
theorem circumradius_sq_eq_centroid_barycentric (s : Affine.Simplex ℝ P 3) :
    s.circumradius ^ 2 =
      (1 / 4 : ℝ) *
        ((barycentricCoord s s.circumcenter 0 + barycentricCoord s s.circumcenter 1 -
            4 * barycentricCoord s s.circumcenter 0 * barycentricCoord s s.circumcenter 1) *
          dist (s.points 0) (s.points 1) ^ 2 +
        (barycentricCoord s s.circumcenter 0 + barycentricCoord s s.circumcenter 2 -
            4 * barycentricCoord s s.circumcenter 0 * barycentricCoord s s.circumcenter 2) *
          dist (s.points 0) (s.points 2) ^ 2 +
        (barycentricCoord s s.circumcenter 0 + barycentricCoord s s.circumcenter 3 -
            4 * barycentricCoord s s.circumcenter 0 * barycentricCoord s s.circumcenter 3) *
          dist (s.points 0) (s.points 3) ^ 2 +
        (barycentricCoord s s.circumcenter 1 + barycentricCoord s s.circumcenter 2 -
            4 * barycentricCoord s s.circumcenter 1 * barycentricCoord s s.circumcenter 2) *
          dist (s.points 1) (s.points 2) ^ 2 +
        (barycentricCoord s s.circumcenter 2 + barycentricCoord s s.circumcenter 3 -
            4 * barycentricCoord s s.circumcenter 2 * barycentricCoord s s.circumcenter 3) *
          dist (s.points 2) (s.points 3) ^ 2 +
        (barycentricCoord s s.circumcenter 3 + barycentricCoord s s.circumcenter 1 -
            4 * barycentricCoord s s.circumcenter 3 * barycentricCoord s s.circumcenter 1) *
          dist (s.points 1) (s.points 3) ^ 2) := by
  have hcent : s.centroid ∈ affineSpan ℝ (Set.range s.points) := by
    rw [Affine.Simplex.centroid]
    exact centroid_mem_affineSpan_of_card_eq_add_one ℝ s.points (Fintype.card_fin 4)
  have h := s.circumradius_sq_eq_bilinear_barycentric hcent
  simp only [barycentricCoord_centroid_apply] at h
  norm_num at h
  rw [s.barycentricCoord_circumcenter_zero, s.barycentricCoord_circumcenter_one,
    s.barycentricCoord_circumcenter_two, s.barycentricCoord_circumcenter_three]
  linarith

/-- Centroid-specialized weight formula for the squared circumradius. -/
theorem circumradius_sq_eq_centroid_weights (s : Affine.Simplex ℝ P 3) :
    s.circumradius ^ 2 =
      (1 / (4 * s.tetCircumWeightSum ^ 2)) *
        ((s.tetCircumWeightSum * (s.tetCircumWeightA + s.tetCircumWeightB) -
            4 * s.tetCircumWeightA * s.tetCircumWeightB) * dist (s.points 0) (s.points 1) ^ 2 +
          (s.tetCircumWeightSum * (s.tetCircumWeightA + s.tetCircumWeightC) -
            4 * s.tetCircumWeightA * s.tetCircumWeightC) * dist (s.points 0) (s.points 2) ^ 2 +
          (s.tetCircumWeightSum * (s.tetCircumWeightA + s.tetCircumWeightD) -
            4 * s.tetCircumWeightA * s.tetCircumWeightD) * dist (s.points 0) (s.points 3) ^ 2 +
          (s.tetCircumWeightSum * (s.tetCircumWeightB + s.tetCircumWeightC) -
            4 * s.tetCircumWeightB * s.tetCircumWeightC) * dist (s.points 1) (s.points 2) ^ 2 +
          (s.tetCircumWeightSum * (s.tetCircumWeightC + s.tetCircumWeightD) -
            4 * s.tetCircumWeightC * s.tetCircumWeightD) * dist (s.points 2) (s.points 3) ^ 2 +
          (s.tetCircumWeightSum * (s.tetCircumWeightD + s.tetCircumWeightB) -
            4 * s.tetCircumWeightD * s.tetCircumWeightB) * dist (s.points 1) (s.points 3) ^ 2) := by
  have h := s.circumradius_sq_eq_centroid_barycentric
  rw [s.barycentricCoord_circumcenter_zero, s.barycentricCoord_circumcenter_one,
    s.barycentricCoord_circumcenter_two, s.barycentricCoord_circumcenter_three] at h
  have hU : s.tetCircumWeightSum ≠ 0 := s.tetCircumWeightSum_ne_zero
  rw [h]
  field_simp [hU]

/-- Linear circumcenter-coordinate formula for the squared circumradius obtained by averaging
the centroid and quadratic formulas. -/
theorem circumradius_sq_eq_centroid_avg_barycentric (s : Affine.Simplex ℝ P 3) :
    s.circumradius ^ 2 =
      (1 / 8 : ℝ) *
        ((barycentricCoord s s.circumcenter 0 + barycentricCoord s s.circumcenter 1) *
            dist (s.points 0) (s.points 1) ^ 2 +
          (barycentricCoord s s.circumcenter 0 + barycentricCoord s s.circumcenter 2) *
            dist (s.points 0) (s.points 2) ^ 2 +
          (barycentricCoord s s.circumcenter 0 + barycentricCoord s s.circumcenter 3) *
            dist (s.points 0) (s.points 3) ^ 2 +
          (barycentricCoord s s.circumcenter 1 + barycentricCoord s s.circumcenter 2) *
            dist (s.points 1) (s.points 2) ^ 2 +
          (barycentricCoord s s.circumcenter 2 + barycentricCoord s s.circumcenter 3) *
            dist (s.points 2) (s.points 3) ^ 2 +
          (barycentricCoord s s.circumcenter 3 + barycentricCoord s s.circumcenter 1) *
            dist (s.points 1) (s.points 3) ^ 2) := by
  have h1 := s.circumradius_sq_eq_centroid_barycentric
  have h2 := s.circumradius_sq_eq_quadratic_barycentric
  linarith

/-- Linear weight formula for the squared circumradius in terms of $U_A, U_B, U_C, U_D, U$. -/
theorem circumradius_sq_eq_centroid_avg_weights (s : Affine.Simplex ℝ P 3) :
    s.circumradius ^ 2 =
      (1 / (8 * s.tetCircumWeightSum)) *
        ((s.tetCircumWeightA + s.tetCircumWeightB) * dist (s.points 0) (s.points 1) ^ 2 +
          (s.tetCircumWeightA + s.tetCircumWeightC) * dist (s.points 0) (s.points 2) ^ 2 +
          (s.tetCircumWeightA + s.tetCircumWeightD) * dist (s.points 0) (s.points 3) ^ 2 +
          (s.tetCircumWeightB + s.tetCircumWeightC) * dist (s.points 1) (s.points 2) ^ 2 +
          (s.tetCircumWeightC + s.tetCircumWeightD) * dist (s.points 2) (s.points 3) ^ 2 +
          (s.tetCircumWeightD + s.tetCircumWeightB) * dist (s.points 1) (s.points 3) ^ 2) := by
  have h := s.circumradius_sq_eq_centroid_avg_barycentric
  rw [s.barycentricCoord_circumcenter_zero, s.barycentricCoord_circumcenter_one,
    s.barycentricCoord_circumcenter_two, s.barycentricCoord_circumcenter_three] at h
  have hU : s.tetCircumWeightSum ≠ 0 := s.tetCircumWeightSum_ne_zero
  rw [h]
  field_simp [hU]

end CircumcenterAndCrelle

/-! ### 3. Concrete nondegenerate witnesses -/

section Witnesses

private lemma dist_sq_euclidean3 (a b : Fin 3 → ℝ) :
    dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ^ 2 =
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

private lemma dist_regularTetrahedron_sq {i j : Fin 4} (hij : i ≠ j) :
    dist (EuclideanGeometry.regularTetrahedron.points i)
        (EuclideanGeometry.regularTetrahedron.points j) ^ 2 = 8 := by
  fin_cases i <;> fin_cases j
  all_goals try exact (hij rfl).elim
  all_goals
    change dist (WithLp.toLp 2 _) (WithLp.toLp 2 _) ^ 2 = 8
    rw [dist_sq_euclidean3]
    norm_num

/-- Every edge of `EuclideanGeometry.regularTetrahedron` has length $2\sqrt{2}$. -/
theorem dist_regularTetrahedron_eq_two_mul_sqrt_two {i j : Fin 4} (hij : i ≠ j) :
    dist (EuclideanGeometry.regularTetrahedron.points i)
        (EuclideanGeometry.regularTetrahedron.points j) = 2 * Real.sqrt 2 := by
  have hsq : dist (EuclideanGeometry.regularTetrahedron.points i)
      (EuclideanGeometry.regularTetrahedron.points j) ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
    rw [dist_regularTetrahedron_sq hij, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

/-- The volume polynomial of `EuclideanGeometry.regularTetrahedron` equals $256$. -/
theorem tetVolumePoly_regularTetrahedron :
    EuclideanGeometry.regularTetrahedron.tetVolumePoly = 256 := by
  rw [tetVolumePoly_eq_thirtySix_mul_volume_sq, EuclideanGeometry.volume_regularTetrahedron]
  norm_num

/-- The circumradius of `EuclideanGeometry.regularTetrahedron` equals $\sqrt{3}$. -/
theorem circumradius_regularTetrahedron :
    EuclideanGeometry.regularTetrahedron.circumradius = Real.sqrt 3 := by
  have hcr := EuclideanGeometry.regularTetrahedron.circumradius_sq_eq_crelle
  have hnum : EuclideanGeometry.regularTetrahedron.tetCrelleNum = 768 := by
    rw [tetCrelleNum_def, tetOppEdgeProdHalfSum_def,
      dist_regularTetrahedron_eq_two_mul_sqrt_two (by decide),
      dist_regularTetrahedron_eq_two_mul_sqrt_two (by decide),
      dist_regularTetrahedron_eq_two_mul_sqrt_two (by decide),
      dist_regularTetrahedron_eq_two_mul_sqrt_two (by decide),
      dist_regularTetrahedron_eq_two_mul_sqrt_two (by decide),
      dist_regularTetrahedron_eq_two_mul_sqrt_two (by decide)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    have h4 : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by nlinarith [h2]
    rw [h4]
    norm_num
  rw [hnum, tetVolumePoly_regularTetrahedron] at hcr
  have hsq : EuclideanGeometry.regularTetrahedron.circumradius ^ 2 = Real.sqrt 3 ^ 2 := by
    rw [hcr, Real.sq_sqrt (by positivity)]
    norm_num
  exact (sq_eq_sq₀ EuclideanGeometry.regularTetrahedron.circumradius_nonneg
    (Real.sqrt_nonneg _)).mp hsq

private lemma dist_orthogonalCorner_01 :
    dist (EuclideanGeometry.orthogonalCornerTetrahedron.points 0)
        (EuclideanGeometry.orthogonalCornerTetrahedron.points 1) = 1 := by
  have hsq : dist (EuclideanGeometry.orthogonalCornerTetrahedron.points 0)
      (EuclideanGeometry.orthogonalCornerTetrahedron.points 1) ^ 2 = 1 ^ 2 := by
    change dist (WithLp.toLp 2 _) (WithLp.toLp 2 _) ^ 2 = 1 ^ 2
    rw [dist_sq_euclidean3]; norm_num
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

private lemma dist_orthogonalCorner_02 :
    dist (EuclideanGeometry.orthogonalCornerTetrahedron.points 0)
        (EuclideanGeometry.orthogonalCornerTetrahedron.points 2) = 1 := by
  have hsq : dist (EuclideanGeometry.orthogonalCornerTetrahedron.points 0)
      (EuclideanGeometry.orthogonalCornerTetrahedron.points 2) ^ 2 = 1 ^ 2 := by
    change dist (WithLp.toLp 2 _) (WithLp.toLp 2 _) ^ 2 = 1 ^ 2
    rw [dist_sq_euclidean3]; norm_num
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

private lemma dist_orthogonalCorner_03 :
    dist (EuclideanGeometry.orthogonalCornerTetrahedron.points 0)
        (EuclideanGeometry.orthogonalCornerTetrahedron.points 3) = 1 := by
  have hsq : dist (EuclideanGeometry.orthogonalCornerTetrahedron.points 0)
      (EuclideanGeometry.orthogonalCornerTetrahedron.points 3) ^ 2 = 1 ^ 2 := by
    change dist (WithLp.toLp 2 _) (WithLp.toLp 2 _) ^ 2 = 1 ^ 2
    rw [dist_sq_euclidean3]; norm_num
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

private lemma dist_orthogonalCorner_12 :
    dist (EuclideanGeometry.orthogonalCornerTetrahedron.points 1)
        (EuclideanGeometry.orthogonalCornerTetrahedron.points 2) = Real.sqrt 2 := by
  have hsq : dist (EuclideanGeometry.orthogonalCornerTetrahedron.points 1)
      (EuclideanGeometry.orthogonalCornerTetrahedron.points 2) ^ 2 = Real.sqrt 2 ^ 2 := by
    change dist (WithLp.toLp 2 _) (WithLp.toLp 2 _) ^ 2 = Real.sqrt 2 ^ 2
    rw [dist_sq_euclidean3, Real.sq_sqrt (by positivity)]; norm_num
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

private lemma dist_orthogonalCorner_13 :
    dist (EuclideanGeometry.orthogonalCornerTetrahedron.points 1)
        (EuclideanGeometry.orthogonalCornerTetrahedron.points 3) = Real.sqrt 2 := by
  have hsq : dist (EuclideanGeometry.orthogonalCornerTetrahedron.points 1)
      (EuclideanGeometry.orthogonalCornerTetrahedron.points 3) ^ 2 = Real.sqrt 2 ^ 2 := by
    change dist (WithLp.toLp 2 _) (WithLp.toLp 2 _) ^ 2 = Real.sqrt 2 ^ 2
    rw [dist_sq_euclidean3, Real.sq_sqrt (by positivity)]; norm_num
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

private lemma dist_orthogonalCorner_23 :
    dist (EuclideanGeometry.orthogonalCornerTetrahedron.points 2)
        (EuclideanGeometry.orthogonalCornerTetrahedron.points 3) = Real.sqrt 2 := by
  have hsq : dist (EuclideanGeometry.orthogonalCornerTetrahedron.points 2)
      (EuclideanGeometry.orthogonalCornerTetrahedron.points 3) ^ 2 = Real.sqrt 2 ^ 2 := by
    change dist (WithLp.toLp 2 _) (WithLp.toLp 2 _) ^ 2 = Real.sqrt 2 ^ 2
    rw [dist_sq_euclidean3, Real.sq_sqrt (by positivity)]; norm_num
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

/-- The volume polynomial of `EuclideanGeometry.orthogonalCornerTetrahedron` equals $1$. -/
theorem tetVolumePoly_orthogonalCornerTetrahedron :
    EuclideanGeometry.orthogonalCornerTetrahedron.tetVolumePoly = 1 := by
  rw [tetVolumePoly_def, tetT1_def, tetOppEdgeSqProdHalfSum_def, tetEdgeSqHalfSum_def,
    tetT2_def, tetT3_def, dist_orthogonalCorner_01, dist_orthogonalCorner_02,
    dist_orthogonalCorner_03, dist_orthogonalCorner_12, dist_orthogonalCorner_13,
    dist_orthogonalCorner_23, Real.sq_sqrt (by positivity)]
  norm_num

/-- The circumcenter barycentric coordinates of
`EuclideanGeometry.orthogonalCornerTetrahedron` are $(-1/2, 1/2, 1/2, 1/2)$, demonstrating
non-regular exterior circumcenter geometry. -/
theorem barycentricCoord_circumcenter_orthogonalCornerTetrahedron :
    barycentricCoord EuclideanGeometry.orthogonalCornerTetrahedron
        EuclideanGeometry.orthogonalCornerTetrahedron.circumcenter =
      ![-(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2] := by
  rw [barycentricCoord_circumcenter_eq_weight_div, tetCircumWeightSum_def,
    tetCircumWeightA_def, tetCircumWeightB_def, tetCircumWeightC_def, tetCircumWeightD_def,
    tetFaceEdgeSqHalfSumA_def, tetFaceEdgeSqHalfSumB_def, tetFaceEdgeSqHalfSumC_def,
    tetFaceEdgeSqHalfSumD_def, dist_orthogonalCorner_01, dist_orthogonalCorner_02,
    dist_orthogonalCorner_03, dist_orthogonalCorner_12, dist_orthogonalCorner_13,
    dist_orthogonalCorner_23, Real.sq_sqrt (by positivity)]
  ext i
  fin_cases i <;> norm_num

/-- The circumradius of `EuclideanGeometry.orthogonalCornerTetrahedron` equals $\sqrt{3}/2$. -/
theorem circumradius_orthogonalCornerTetrahedron :
    EuclideanGeometry.orthogonalCornerTetrahedron.circumradius = Real.sqrt 3 / 2 := by
  have hcr := EuclideanGeometry.orthogonalCornerTetrahedron.circumradius_sq_eq_crelle
  have hnum : EuclideanGeometry.orthogonalCornerTetrahedron.tetCrelleNum = 3 / 4 := by
    rw [tetCrelleNum_def, tetOppEdgeProdHalfSum_def, dist_orthogonalCorner_01,
      dist_orthogonalCorner_02, dist_orthogonalCorner_03, dist_orthogonalCorner_12,
      dist_orthogonalCorner_13, dist_orthogonalCorner_23]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have h4 : Real.sqrt 2 ^ 4 = 4 := by
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [h2]; norm_num
    ring_nf
    rw [h4]
    norm_num
  rw [hnum, tetVolumePoly_orthogonalCornerTetrahedron] at hcr
  have hsq : EuclideanGeometry.orthogonalCornerTetrahedron.circumradius ^ 2 =
      (Real.sqrt 3 / 2) ^ 2 := by
    rw [hcr, div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  exact (sq_eq_sq₀ EuclideanGeometry.orthogonalCornerTetrahedron.circumradius_nonneg
    (by positivity)).mp hsq

end Witnesses

end Affine.Simplex
