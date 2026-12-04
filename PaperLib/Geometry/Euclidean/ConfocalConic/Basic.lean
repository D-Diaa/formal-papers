module

public import PaperLib.Geometry.Euclidean.Ellipse
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Geometry.Euclidean.ProjectiveConic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Geometry.Euclidean.CircleProjection

/-!
# Confocal Central Conics, Elliptic Coordinates, Ivory's Theorem, and Graves's Theorem

Euclidean and projective geometry of confocal central conics on `EuclideanSpace ℝ (Fin 2)` and
`Matrix (Fin 3) (Fin 3) ℝ`: confocal point/dual matrices, shared foci, elliptic coordinates and
inverse Cartesian formulas, orthogonal intersections, standard ellipse parametrization and confocal
shifts, tangent-bisector involution and reflection, chord poles and Hessian signed-distance
product, `axialScaling`, Ivory's theorem, and Graves's string theorem, under standard Lean axioms.

## Main definitions

* `PaperLib.EuclideanGeometry.confocalConicSet`, `PaperLib.EuclideanGeometry.confocalDualMatrix`,
  `PaperLib.EuclideanGeometry.confocalPointMatrix`, `PaperLib.EuclideanGeometry.confocalFoci`,
  `PaperLib.EuclideanGeometry.confocalQuad`, `PaperLib.EuclideanGeometry.confocalDiscriminant`,
  `PaperLib.EuclideanGeometry.ellipticCoordE`, `PaperLib.EuclideanGeometry.ellipticCoordH`,
  `PaperLib.EuclideanGeometry.confocalNormal`: confocal family and elliptic coordinates.
* `PaperLib.EuclideanGeometry.ellipsePt`, `PaperLib.EuclideanGeometry.ellipseTangent`,
  `PaperLib.EuclideanGeometry.ellipseNormal`, `PaperLib.EuclideanGeometry.ellipseArcLength`,
  `PaperLib.EuclideanGeometry.confocalTangentSlopeQuad`,
  `PaperLib.EuclideanGeometry.confocalBisectorQuad`, `PaperLib.EuclideanGeometry.chordPole`,
  `PaperLib.EuclideanGeometry.ellipseTangentLine`, `PaperLib.EuclideanGeometry.hessianSignedDist`,
  `PaperLib.EuclideanGeometry.axialScaling`, `PaperLib.EuclideanGeometry.gravesString`.

## Main results

* `PaperLib.EuclideanGeometry.dist_add_confocalFoci`,
  `PaperLib.EuclideanGeometry.abs_dist_sub_confocalFoci`,
  `PaperLib.EuclideanGeometry.ellipticCoord_bounds`,
  `PaperLib.EuclideanGeometry.ellipticCoord_unique`,
  `PaperLib.EuclideanGeometry.existsUnique_ellipticCoord`,
  `PaperLib.EuclideanGeometry.mem_confocalConicSet_ellipticCoord`,
  `PaperLib.EuclideanGeometry.sq_zero_eq_ellipticCoord`,
  `PaperLib.EuclideanGeometry.sq_one_eq_ellipticCoord`,
  `PaperLib.EuclideanGeometry.confocalNormal_ne_zero`,
  `PaperLib.EuclideanGeometry.inner_confocalNormal_ellipticCoordE_ellipticCoordH`,
  `PaperLib.EuclideanGeometry.confocalBisector_slope_iff`,
  `PaperLib.EuclideanGeometry.confocalTangent_inner_bisector_iff`,
  `PaperLib.EuclideanGeometry.confocalBisectorQuad_eq_zero_iff_ellipticCoord`,
  `PaperLib.EuclideanGeometry.confocalTangent_reflection_ellipticCoord`,
  `PaperLib.EuclideanGeometry.hessianSignedDist_mul_chordPole`,
  `PaperLib.EuclideanGeometry.ivory_ellipsePt`, `PaperLib.EuclideanGeometry.ivory_focalProjection`,
  `PaperLib.EuclideanGeometry.ivory_axialScaling`, `PaperLib.EuclideanGeometry.gravesString_const`,
  `PaperLib.EuclideanGeometry.ivory_focalProjection_ellipsePt`,
  `PaperLib.EuclideanGeometry.hasDerivAt_gravesString`.

## References

* M. Berger, *Geometry I*, Springer, 1987, `doi:10.1007/978-3-540-93815-6`.
* V. Dragović, M. Radnović, *Poncelet Porisms and Beyond*, 2011, `doi:10.1007/978-3-0348-0015-0`.
* G. Glaeser, H. Stachel, B. Odehnal, *The Universe of Conics*, Springer, 2016,
  `doi:10.1007/978-3-662-45450-3`.
* P. Griffiths, J. Harris, "On Cayley's explicit solution to Poncelet's porism",
  *L'Enseignement Math.* 24 (1978), 31--40, `doi:10.5169/seals-49688`.
* A. Akopyan, A. Bobenko, "Incircular nets and confocal conics", *Trans. Amer. Math. Soc.*
  370(4) (2017), 2825--2854, `doi:10.1090/tran/7292`.
* I. Izmestiev, S. Tabachnikov, "Ivory's theorem revisited", *J. Integrable Syst.*
  2(1) (2017), `doi:10.1093/integr/xyx006`.
-/

public section

open MeasureTheory Set
open scoped Real InnerProductSpace EuclideanSpace Matrix
open EuclideanGeometry

namespace PaperLib.EuclideanGeometry

/-! ### Internal Coordinate & Calculus Helpers -/

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring

private lemma fin2_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq_eq]; simp

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2)))
      (!₂[f', g'] : EuclideanSpace ℝ (Fin 2)) t := by
  rw [show (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) = fun s ↦
      f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 + g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply],
    show (!₂[f', g'] : EuclideanSpace ℝ (Fin 2)) =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]]
  exact (hf.smul_const _).add (hg.smul_const _)

private lemma norm_sq_eq_of_eq_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

private lemma pos_of_trig_combo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 < a * Real.sin t ^ 2 + b * Real.cos t ^ 2 := by
  have ht := Real.sin_sq_add_cos_sq t
  rcases eq_or_ne (Real.sin t) 0 with hs0 | hs0
  · rw [hs0, show Real.cos t ^ 2 = 1 by rw [hs0] at ht; linarith]; positivity
  · linarith [mul_pos ha (sq_pos_of_ne_zero hs0), mul_nonneg hb.le (sq_nonneg (Real.cos t))]

/-! ### Section 1: Confocal Conic Family and Elliptic Coordinates -/

section ConfocalFamily

/-- Confocal conic `{p ∈ ℝ² | p 0 ^ 2 / (a ^ 2 + k) + p 1 ^ 2 / (b ^ 2 + k) = 1}`. -/
def confocalConicSet (a b k : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ^ 2 / (a ^ 2 + k) + p 1 ^ 2 / (b ^ 2 + k) = 1}

theorem confocalConicSet_def (a b k : ℝ) :
    confocalConicSet a b k = {p | p 0 ^ 2 / (a ^ 2 + k) + p 1 ^ 2 / (b ^ 2 + k) = 1} := by rfl
@[simp, grind =] theorem mem_confocalConicSet_iff {a b k : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ confocalConicSet a b k ↔ p 0 ^ 2 / (a ^ 2 + k) + p 1 ^ 2 / (b ^ 2 + k) = 1 := by rfl

/-- Dual (tangential) matrix `diag(a² + k, b² + k, -1)` of the confocal conic `(a, b, k)`. -/
def confocalDualMatrix (a b k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![a ^ 2 + k, b ^ 2 + k, -1]

theorem confocalDualMatrix_def (a b k : ℝ) :
    confocalDualMatrix a b k = Matrix.diagonal ![a ^ 2 + k, b ^ 2 + k, -1] := by rfl
@[simp, grind =] theorem confocalDualMatrix_transpose (a b k : ℝ) :
    (confocalDualMatrix a b k)ᵀ = confocalDualMatrix a b k := by simp [confocalDualMatrix_def]
@[simp, grind =] theorem confocalDualMatrix_apply_diag (a b k : ℝ) (i : Fin 3) :
    confocalDualMatrix a b k i i = ![a ^ 2 + k, b ^ 2 + k, -1] i := by simp [confocalDualMatrix_def]
@[simp, grind =] theorem confocalDualMatrix_apply_of_ne {a b k : ℝ} {i j : Fin 3} (h : i ≠ j) :
    confocalDualMatrix a b k i j = 0 := by rw [confocalDualMatrix_def, Matrix.diagonal_apply_ne _ h]
@[simp, grind =] theorem confocalDualMatrix_mulVec (a b k : ℝ) (v : Fin 3 → ℝ) :
    (confocalDualMatrix a b k).mulVec v = ![(a ^ 2 + k) * v 0, (b ^ 2 + k) * v 1, -v 2] := by
  ext i; fin_cases i <;> simp [confocalDualMatrix_def, Matrix.mulVec_diagonal]
/-- `confocalDualMatrix a b k` is symmetric. -/
theorem confocalDualMatrix_isSymm (a b k : ℝ) : (confocalDualMatrix a b k).IsSymm :=
  confocalDualMatrix_transpose a b k

theorem isOnConic_confocalDualMatrix_iff {a b k : ℝ} {l : Fin 3 → ℝ} :
    IsOnConic (confocalDualMatrix a b k) l ↔
      (a ^ 2 + k) * l 0 ^ 2 + (b ^ 2 + k) * l 1 ^ 2 - l 2 ^ 2 = 0 := by
  simp only [isOnConic_iff, confocalDualMatrix_mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf

/-- Point-conic matrix `diag((a² + k)⁻¹, (b² + k)⁻¹, -1)` of the confocal conic `(a, b, k)`. -/
noncomputable def confocalPointMatrix (a b k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(a ^ 2 + k)⁻¹, (b ^ 2 + k)⁻¹, -1]

theorem confocalPointMatrix_def (a b k : ℝ) :
    confocalPointMatrix a b k = Matrix.diagonal ![(a ^ 2 + k)⁻¹, (b ^ 2 + k)⁻¹, -1] := by rfl
@[simp, grind =] theorem confocalPointMatrix_transpose (a b k : ℝ) :
    (confocalPointMatrix a b k)ᵀ = confocalPointMatrix a b k := by simp [confocalPointMatrix_def]
@[simp, grind =] theorem confocalPointMatrix_apply_diag (a b k : ℝ) (i : Fin 3) :
    confocalPointMatrix a b k i i = ![(a ^ 2 + k)⁻¹, (b ^ 2 + k)⁻¹, -1] i :=
  by rw [confocalPointMatrix_def, Matrix.diagonal_apply_eq]
@[simp, grind =] theorem confocalPointMatrix_apply_of_ne {a b k : ℝ} {i j : Fin 3} (h : i ≠ j) :
    confocalPointMatrix a b k i j = 0 :=
  by rw [confocalPointMatrix_def, Matrix.diagonal_apply_ne _ h]
@[simp, grind =] theorem confocalPointMatrix_mulVec (a b k : ℝ) (v : Fin 3 → ℝ) :
    (confocalPointMatrix a b k).mulVec v = ![(a ^ 2 + k)⁻¹ * v 0, (b ^ 2 + k)⁻¹ * v 1, -v 2] := by
  ext i; fin_cases i <;> simp [confocalPointMatrix_def, Matrix.mulVec_diagonal]
/-- `confocalPointMatrix a b k` is symmetric. -/
theorem confocalPointMatrix_isSymm (a b k : ℝ) : (confocalPointMatrix a b k).IsSymm :=
  confocalPointMatrix_transpose a b k

/-- Left-inverse `confocalPointMatrix a b k * confocalDualMatrix a b k = 1`. -/
theorem confocalPointMatrix_mul_confocalDualMatrix {a b k : ℝ}
    (ha : a ^ 2 + k ≠ 0) (hb : b ^ 2 + k ≠ 0) :
    confocalPointMatrix a b k * confocalDualMatrix a b k = 1 := by
  rw [confocalPointMatrix_def, confocalDualMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb]

/-- Right-inverse `confocalDualMatrix a b k * confocalPointMatrix a b k = 1`. -/
theorem confocalDualMatrix_mul_confocalPointMatrix {a b k : ℝ}
    (ha : a ^ 2 + k ≠ 0) (hb : b ^ 2 + k ≠ 0) :
    confocalDualMatrix a b k * confocalPointMatrix a b k = 1 := by
  rw [confocalDualMatrix_def, confocalPointMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb]

theorem isOnConic_confocalPointMatrix_affineToProj_iff {a b k : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsOnConic (confocalPointMatrix a b k) (affineToProj p) ↔ p ∈ confocalConicSet a b k := by
  simp only [isOnConic_iff, confocalPointMatrix_mulVec, dotProduct, Fin.sum_univ_three,
    affineToProj_zero, affineToProj_one, affineToProj_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mem_confocalConicSet_iff]
  rw [show p 0 * ((a ^ 2 + k)⁻¹ * p 0) + p 1 * ((b ^ 2 + k)⁻¹ * p 1) + 1 * -1 =
      p 0 ^ 2 / (a ^ 2 + k) + p 1 ^ 2 / (b ^ 2 + k) - 1 by ring, sub_eq_zero]

theorem isTangentToConic_confocalPointMatrix_iff {a b k : ℝ}
    (ha : a ^ 2 + k ≠ 0) (hb : b ^ 2 + k ≠ 0) (l : Fin 3 → ℝ) :
    IsTangentToConic (confocalPointMatrix a b k) l ↔ IsOnConic (confocalDualMatrix a b k) l := by
  rw [isTangentToConic_iff, isOnConic_confocalDualMatrix_iff, confocalPointMatrix_def,
    show (Matrix.diagonal ![(a ^ 2 + k)⁻¹, (b ^ 2 + k)⁻¹, (-1 : ℝ)]).adjugate =
        Matrix.diagonal ![-(b ^ 2 + k)⁻¹, -(a ^ 2 + k)⁻¹, (a ^ 2 + k)⁻¹ * (b ^ 2 + k)⁻¹] by
      rw [Matrix.adjugate_fin_three]; ext i j; fin_cases i <;> fin_cases j <;> simp]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [show l 0 * (-(b ^ 2 + k)⁻¹ * l 0) + l 1 * (-(a ^ 2 + k)⁻¹ * l 1) +
        l 2 * ((a ^ 2 + k)⁻¹ * (b ^ 2 + k)⁻¹ * l 2) =
        -((a ^ 2 + k) * (b ^ 2 + k))⁻¹ *
          ((a ^ 2 + k) * l 0 ^ 2 + (b ^ 2 + k) * l 1 ^ 2 - l 2 ^ 2) by field_simp [ha, hb]; ring,
    mul_eq_zero, neg_eq_zero, inv_eq_zero, or_iff_right (mul_ne_zero ha hb)]

/-- Equivalence between `confocalConicSet a b k` and `axisEllipseBoundary`. -/
theorem confocalConicSet_eq_axisEllipseBoundary {a b k : ℝ}
    (ha : 0 ≤ a ^ 2 + k) (hb : 0 ≤ b ^ 2 + k) :
    confocalConicSet a b k =
      axisEllipseBoundary 0 (Real.sqrt (a ^ 2 + k)) (Real.sqrt (b ^ 2 + k)) := by
  ext p; rw [mem_confocalConicSet_iff, mem_axisEllipseBoundary_iff]
  simp only [PiLp.zero_apply, sub_zero, Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- For `b² ≤ a²` and `-b² < k`, `confocalConicSet a b k` equals
`axisEllipseBoundary 0 √(a² + k) √(b² + k)`. -/
theorem confocalConicSet_eq_axisEllipseBoundary_of_lt {a b k : ℝ}
    (hba : b ^ 2 ≤ a ^ 2) (hk : -(b ^ 2) < k) :
    confocalConicSet a b k =
      axisEllipseBoundary 0 (Real.sqrt (a ^ 2 + k)) (Real.sqrt (b ^ 2 + k)) :=
  confocalConicSet_eq_axisEllipseBoundary (by linarith) (by linarith)

/-- Common focal points `(F₁, F₂) = ((√(a² - b²), 0), (-√(a² - b²), 0))` of the confocal family. -/
noncomputable def confocalFoci (a b : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (!₂[Real.sqrt (a ^ 2 - b ^ 2), 0], !₂[-Real.sqrt (a ^ 2 - b ^ 2), 0])

theorem confocalFoci_def (a b : ℝ) :
    confocalFoci a b =
      (!₂[Real.sqrt (a ^ 2 - b ^ 2), 0], !₂[-Real.sqrt (a ^ 2 - b ^ 2), 0]) := by rfl
@[simp, grind =] theorem confocalFoci_fst_zero (a b : ℝ) :
    (confocalFoci a b).1 0 = Real.sqrt (a ^ 2 - b ^ 2) := by rfl
@[simp, grind =] theorem confocalFoci_fst_one (a b : ℝ) : (confocalFoci a b).1 1 = 0 := by rfl
@[simp, grind =] theorem confocalFoci_snd_zero (a b : ℝ) :
    (confocalFoci a b).2 0 = -Real.sqrt (a ^ 2 - b ^ 2) := by rfl
@[simp, grind =] theorem confocalFoci_snd_one (a b : ℝ) : (confocalFoci a b).2 1 = 0 := by rfl

/-- Squared focal half-distance `‖F₁‖² = a² - b²` for `b² ≤ a²`. -/
theorem norm_sq_confocalFoci_fst {a b : ℝ} (hba : b ^ 2 ≤ a ^ 2) :
    ‖(confocalFoci a b).1‖ ^ 2 = a ^ 2 - b ^ 2 := by
  rw [fin2_norm_sq_eq, confocalFoci_fst_zero, confocalFoci_fst_one]
  simp [Real.sq_sqrt (sub_nonneg.mpr hba)]

/-- Focal separation `dist F₁ F₂ = 2 √(a² - b²)`. -/
theorem dist_confocalFoci (a b : ℝ) :
    dist (confocalFoci a b).1 (confocalFoci a b).2 = 2 * Real.sqrt (a ^ 2 - b ^ 2) :=
  norm_sq_eq_of_eq_sq dist_nonneg (by positivity) (by rw [fin2_dist_sq_eq]; simp; ring)

/-- Confocal invariance of the focal points when `a_e² = a_c² + k` and `b_e² = b_c² + k`. -/
theorem confocalFoci_confocal {a_c b_c a_e b_e k : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k) (hb : b_e ^ 2 = b_c ^ 2 + k) :
    confocalFoci a_e b_e = confocalFoci a_c b_c := by
  simp only [confocalFoci_def, show a_e ^ 2 - b_e ^ 2 = a_c ^ 2 - b_c ^ 2 by linarith]

private lemma confocalFoci_dist_eq {a b k s sg : ℝ} (hba : b ^ 2 ≤ a ^ 2)
    (hak : 0 < a ^ 2 + k) (hb : b ^ 2 + k ≠ 0) (hs : s ^ 2 = 1) (hsg : sg ^ 2 = 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ confocalConicSet a b k)
    (hnonneg : 0 ≤ sg * (a ^ 2 + k - s * Real.sqrt (a ^ 2 - b ^ 2) * p 0)) :
    Real.sqrt (a ^ 2 + k) * dist p (!₂[s * Real.sqrt (a ^ 2 - b ^ 2), 0]) =
      sg * (a ^ 2 + k - s * Real.sqrt (a ^ 2 - b ^ 2) * p 0) := by
  apply norm_sq_eq_of_eq_sq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg) hnonneg
  rw [mul_pow, Real.sq_sqrt hak.le, fin2_dist_sq_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  rw [mem_confocalConicSet_iff] at hp
  have hp' : (b ^ 2 + k) * p 0 ^ 2 + (a ^ 2 + k) * p 1 ^ 2 = (a ^ 2 + k) * (b ^ 2 + k) := by
    field_simp [hak.ne', hb] at hp; linarith
  have hd : Real.sqrt (a ^ 2 - b ^ 2) ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hba)
  linear_combination hp' + (a ^ 2 + k - p 0 ^ 2) * Real.sqrt (a ^ 2 - b ^ 2) ^ 2 * hs +
    (a ^ 2 + k - p 0 ^ 2) * hd - (a ^ 2 + k - s * Real.sqrt (a ^ 2 - b ^ 2) * p 0) ^ 2 * hsg

/-- Focal-sum property on a confocal ellipse (`k > -b²`): `dist p F₁ + dist p F₂ = 2 √(a² + k)`. -/
theorem dist_add_confocalFoci {a b k : ℝ} (hba : b ^ 2 ≤ a ^ 2) (hk : -(b ^ 2) < k)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ confocalConicSet a b k) :
    dist p (confocalFoci a b).1 + dist p (confocalFoci a b).2 = 2 * Real.sqrt (a ^ 2 + k) := by
  have hak : 0 < a ^ 2 + k := by linarith
  have hbk : 0 < b ^ 2 + k := by linarith
  have hp_mem := hp; rw [mem_confocalConicSet_iff] at hp_mem
  have hp0 : p 0 ^ 2 ≤ a ^ 2 + k := (div_le_one hak).mp (by
    linarith [div_nonneg (sq_nonneg (p 1)) hbk.le])
  have hdp : (Real.sqrt (a ^ 2 - b ^ 2) * p 0) ^ 2 ≤ (a ^ 2 + k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hba)]; nlinarith [sq_nonneg (p 0)]
  have hd1 := confocalFoci_dist_eq hba hak hbk.ne' (s := 1) (sg := 1) (by norm_num) (by norm_num)
    hp (by nlinarith)
  have hd2 := confocalFoci_dist_eq hba hak hbk.ne' (s := -1) (sg := 1) (by norm_num) (by norm_num)
    hp (by nlinarith)
  simp only [confocalFoci_def, one_mul, neg_mul, sub_neg_eq_add] at hd1 hd2 ⊢
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr hak).ne'
    (by rw [mul_add, hd1, hd2]; linear_combination -2 * Real.sq_sqrt hak.le)

/-- Focal-difference property on a confocal hyperbola (`-a² < k < -b²`):
`|dist p F₂ - dist p F₁| = 2 √(a² + k)`. -/
theorem abs_dist_sub_confocalFoci {a b k : ℝ} (ha : -(a ^ 2) < k) (hb : k < -(b ^ 2))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ confocalConicSet a b k) :
    |dist p (confocalFoci a b).2 - dist p (confocalFoci a b).1| = 2 * Real.sqrt (a ^ 2 + k) := by
  have hak : 0 < a ^ 2 + k := by linarith
  have hbk : b ^ 2 + k < 0 := by linarith
  have hba : b ^ 2 ≤ a ^ 2 := by linarith
  have ha_pos : 0 < Real.sqrt (a ^ 2 + k) := Real.sqrt_pos.mpr hak
  have hp_mem := hp; rw [mem_confocalConicSet_iff] at hp_mem
  have hp0 : a ^ 2 + k ≤ p 0 ^ 2 := (one_le_div hak).mp (by
    linarith [div_nonpos_of_nonneg_of_nonpos (sq_nonneg (p 1)) hbk.le])
  have hdp : (a ^ 2 + k) ^ 2 ≤ (Real.sqrt (a ^ 2 - b ^ 2) * p 0) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hba)]; nlinarith [sq_nonneg (p 0)]
  have hsq : ∀ d : ℝ, Real.sqrt (a ^ 2 + k) * d = 2 * (a ^ 2 + k) → d = 2 * Real.sqrt (a ^ 2 + k) :=
    fun d h ↦ mul_left_cancel₀ ha_pos.ne' (by rw [h]; nth_rw 1 [← Real.sq_sqrt hak.le]; ring)
  rcases le_or_gt 0 (p 0) with hp_nn | hp_neg
  · have hdp_nn : 0 ≤ Real.sqrt (a ^ 2 - b ^ 2) * p 0 := mul_nonneg (Real.sqrt_nonneg _) hp_nn
    have hd1 := confocalFoci_dist_eq hba hak hbk.ne (s := 1) (sg := -1) (by norm_num) (by norm_num)
      hp (by nlinarith)
    have hd2 := confocalFoci_dist_eq hba hak hbk.ne (s := -1) (sg := 1) (by norm_num) (by norm_num)
      hp (by nlinarith)
    simp only [confocalFoci_def, one_mul, neg_mul, sub_neg_eq_add] at hd1 hd2 ⊢
    rw [hsq (dist p !₂[-Real.sqrt (a ^ 2 - b ^ 2), 0] - dist p !₂[Real.sqrt (a ^ 2 - b ^ 2), 0])
      (by rw [mul_sub, hd2, hd1]; ring), abs_of_pos (by positivity)]
  · have hdp_np : Real.sqrt (a ^ 2 - b ^ 2) * p 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hp_neg.le
    have hd1 := confocalFoci_dist_eq hba hak hbk.ne (s := 1) (sg := 1) (by norm_num) (by norm_num)
      hp (by nlinarith)
    have hd2 := confocalFoci_dist_eq hba hak hbk.ne (s := -1) (sg := -1) (by norm_num) (by norm_num)
      hp (by nlinarith)
    simp only [confocalFoci_def, one_mul, neg_mul, sub_neg_eq_add] at hd1 hd2 ⊢
    rw [abs_sub_comm, hsq (dist p !₂[Real.sqrt (a ^ 2 - b ^ 2), 0] -
      dist p !₂[-Real.sqrt (a ^ 2 - b ^ 2), 0]) (by rw [mul_sub, hd1, hd2]; ring),
      abs_of_pos (by positivity)]

/-- Elliptic-coordinate quadratic `k² + (a² + b² - ‖p‖²) k + (a² b² - b² p₀² - a² p₁²)`. -/
noncomputable def confocalQuad (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (k : ℝ) : ℝ :=
  k ^ 2 + (a ^ 2 + b ^ 2 - ‖p‖ ^ 2) * k + (a ^ 2 * b ^ 2 - b ^ 2 * p 0 ^ 2 - a ^ 2 * p 1 ^ 2)

theorem confocalQuad_def (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (k : ℝ) :
    confocalQuad a b p k = k ^ 2 + (a ^ 2 + b ^ 2 - ‖p‖ ^ 2) * k +
      (a ^ 2 * b ^ 2 - b ^ 2 * p 0 ^ 2 - a ^ 2 * p 1 ^ 2) := by rfl

/-- Discriminant of `confocalQuad a b p`. -/
noncomputable def confocalDiscriminant (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (a ^ 2 + b ^ 2 - ‖p‖ ^ 2) ^ 2 - 4 * (a ^ 2 * b ^ 2 - b ^ 2 * p 0 ^ 2 - a ^ 2 * p 1 ^ 2)

theorem confocalDiscriminant_def (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    confocalDiscriminant a b p = (a ^ 2 + b ^ 2 - ‖p‖ ^ 2) ^ 2 -
      4 * (a ^ 2 * b ^ 2 - b ^ 2 * p 0 ^ 2 - a ^ 2 * p 1 ^ 2) := by rfl

/-- Sum-of-squares formula `Δ = (‖p‖² - (a² - b²))² + 4 (a² - b²) p₁²`. -/
theorem confocalDiscriminant_eq (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    confocalDiscriminant a b p =
      (‖p‖ ^ 2 - (a ^ 2 - b ^ 2)) ^ 2 + 4 * (a ^ 2 - b ^ 2) * p 1 ^ 2 := by
  rw [confocalDiscriminant_def, fin2_norm_sq_eq]; ring

/-- Nonnegativity of `confocalDiscriminant a b p` whenever `b² ≤ a²`. -/
theorem confocalDiscriminant_nonneg {a b : ℝ} (hba : b ^ 2 ≤ a ^ 2)
    (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ confocalDiscriminant a b p := by
  rw [confocalDiscriminant_eq]; have : 0 ≤ a ^ 2 - b ^ 2 := sub_nonneg.mpr hba; positivity

/-- Elliptic coordinate `k_e` (larger root of `confocalQuad a b p`). -/
noncomputable def ellipticCoordE (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (-(a ^ 2 + b ^ 2 - ‖p‖ ^ 2) + Real.sqrt (confocalDiscriminant a b p)) / 2

theorem ellipticCoordE_def (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipticCoordE a b p =
      (-(a ^ 2 + b ^ 2 - ‖p‖ ^ 2) + Real.sqrt (confocalDiscriminant a b p)) / 2 := by rfl

/-- Hyperbolic elliptic coordinate `k_h` (smaller root of `confocalQuad a b p`). -/
noncomputable def ellipticCoordH (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (-(a ^ 2 + b ^ 2 - ‖p‖ ^ 2) - Real.sqrt (confocalDiscriminant a b p)) / 2

theorem ellipticCoordH_def (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipticCoordH a b p =
      (-(a ^ 2 + b ^ 2 - ‖p‖ ^ 2) - Real.sqrt (confocalDiscriminant a b p)) / 2 := by rfl

/-- Unconditionally `ellipticCoordH a b p ≤ ellipticCoordE a b p`. -/
theorem ellipticCoordH_le_ellipticCoordE (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipticCoordH a b p ≤ ellipticCoordE a b p := by
  rw [ellipticCoordH_def, ellipticCoordE_def]
  linarith [Real.sqrt_nonneg (confocalDiscriminant a b p)]

/-- Linear factorization of `confocalQuad a b p` over `ellipticCoordE` and `ellipticCoordH`. -/
theorem confocalQuad_eq_mul {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hdisc : 0 ≤ confocalDiscriminant a b p) (k : ℝ) :
    confocalQuad a b p k = (k - ellipticCoordE a b p) * (k - ellipticCoordH a b p) := by
  rw [confocalQuad_def, ellipticCoordE_def, ellipticCoordH_def]
  linear_combination (1 / 4 : ℝ) * (by rw [Real.sq_sqrt hdisc, confocalDiscriminant_def] :
    Real.sqrt (confocalDiscriminant a b p) ^ 2 = (a ^ 2 + b ^ 2 - ‖p‖ ^ 2) ^ 2 -
      4 * (a ^ 2 * b ^ 2 - b ^ 2 * p 0 ^ 2 - a ^ 2 * p 1 ^ 2))

/-- `ellipticCoordE a b p` is a root of `confocalQuad a b p`. -/
theorem confocalQuad_ellipticCoordE {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hdisc : 0 ≤ confocalDiscriminant a b p) : confocalQuad a b p (ellipticCoordE a b p) = 0 := by
  rw [confocalQuad_eq_mul hdisc, sub_self, zero_mul]

/-- `ellipticCoordH a b p` is a root of `confocalQuad a b p`. -/
theorem confocalQuad_ellipticCoordH {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hdisc : 0 ≤ confocalDiscriminant a b p) : confocalQuad a b p (ellipticCoordH a b p) = 0 := by
  rw [confocalQuad_eq_mul hdisc, sub_self, mul_zero]

private lemma confocalQuad_eq_conic_num (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (k : ℝ) :
    confocalQuad a b p k =
      (a ^ 2 + k) * (b ^ 2 + k) - p 0 ^ 2 * (b ^ 2 + k) - p 1 ^ 2 * (a ^ 2 + k) := by
  rw [confocalQuad_def, fin2_norm_sq_eq]; ring

private lemma confocalQuad_neg_sq_fst (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    confocalQuad a b p (-(a ^ 2)) = (a ^ 2 - b ^ 2) * p 0 ^ 2 := by
  rw [confocalQuad_eq_conic_num]; ring

private lemma confocalQuad_neg_sq_snd (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    confocalQuad a b p (-(b ^ 2)) = -(a ^ 2 - b ^ 2) * p 1 ^ 2 := by
  rw [confocalQuad_eq_conic_num]; ring

/-- Strict separation `-a² < ellipticCoordH a b p < -b² < ellipticCoordE a b p` whenever
`0 < b < a` and `p 0 ≠ 0 ∧ p 1 ≠ 0`. -/
theorem ellipticCoord_bounds {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {p : EuclideanSpace ℝ (Fin 2)} (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0) :
    -(a ^ 2) < ellipticCoordH a b p ∧ ellipticCoordH a b p < -(b ^ 2) ∧
      -(b ^ 2) < ellipticCoordE a b p := by
  have hsq : b ^ 2 < a ^ 2 := by nlinarith
  have hdisc := confocalDiscriminant_nonneg hsq.le p
  have hle := ellipticCoordH_le_ellipticCoordE a b p
  have hb_val : (-(b ^ 2) - ellipticCoordE a b p) * (-(b ^ 2) - ellipticCoordH a b p) < 0 := by
    rw [← confocalQuad_eq_mul hdisc, confocalQuad_neg_sq_snd]; nlinarith [sq_pos_of_ne_zero hp1]
  have ha_val : 0 < (-(a ^ 2) - ellipticCoordE a b p) * (-(a ^ 2) - ellipticCoordH a b p) := by
    rw [← confocalQuad_eq_mul hdisc, confocalQuad_neg_sq_fst]; nlinarith [sq_pos_of_ne_zero hp0]
  have hkh_lt : ellipticCoordH a b p < -(b ^ 2) := by by_contra h; push Not at h; nlinarith
  have hke_gt : -(b ^ 2) < ellipticCoordE a b p := by by_contra h; push Not at h; nlinarith
  exact ⟨by by_contra h; push Not at h; nlinarith, hkh_lt, hke_gt⟩

/-- Both confocal conics `ellipticCoordE a b p` and `ellipticCoordH a b p` pass through `p`
whenever `0 < b < a` and `p 0 ≠ 0 ∧ p 1 ≠ 0`. -/
theorem mem_confocalConicSet_ellipticCoord {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {p : EuclideanSpace ℝ (Fin 2)} (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0) :
    p ∈ confocalConicSet a b (ellipticCoordE a b p) ∧
      p ∈ confocalConicSet a b (ellipticCoordH a b p) := by
  have hdisc := confocalDiscriminant_nonneg (show b ^ 2 ≤ a ^ 2 by nlinarith) p
  obtain ⟨hkh_gt, hkh_lt, hke_gt⟩ := ellipticCoord_bounds hb hba hp0 hp1
  have hmem : ∀ k, a ^ 2 + k ≠ 0 → b ^ 2 + k ≠ 0 → confocalQuad a b p k = 0 →
      p ∈ confocalConicSet a b k := fun k ha hb' hq ↦ by
    rw [confocalQuad_eq_conic_num] at hq; rw [mem_confocalConicSet_iff]
    field_simp [ha, hb']; linarith
  exact ⟨hmem _ (by linarith) (by linarith) (confocalQuad_ellipticCoordE hdisc),
    hmem _ (by linarith) (by linarith) (confocalQuad_ellipticCoordH hdisc)⟩

/-- Uniqueness of elliptic coordinates `(k_e, k_h)` on `(-b², ∞) × (-a², -b²)`. -/
theorem ellipticCoord_unique {a b k_e k_h : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hkh_gt : -(a ^ 2) < k_h) (hkh_lt : k_h < -(b ^ 2)) (hke_gt : -(b ^ 2) < k_e)
    (hmemE : p ∈ confocalConicSet a b k_e) (hmemH : p ∈ confocalConicSet a b k_h) :
    k_e = ellipticCoordE a b p ∧ k_h = ellipticCoordH a b p := by
  have hdisc := confocalDiscriminant_nonneg (show b ^ 2 ≤ a ^ 2 by linarith) p
  have hle := ellipticCoordH_le_ellipticCoordE a b p
  have hroot : ∀ k, a ^ 2 + k ≠ 0 → b ^ 2 + k ≠ 0 → p ∈ confocalConicSet a b k →
      k = ellipticCoordE a b p ∨ k = ellipticCoordH a b p := fun k ha hb' hk ↦ by
    rw [mem_confocalConicSet_iff] at hk
    have hq : confocalQuad a b p k = 0 := by
      rw [confocalQuad_eq_conic_num]; field_simp [ha, hb'] at hk; linarith
    rwa [confocalQuad_eq_mul hdisc, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hq
  rcases hroot k_e (by linarith) (by linarith) hmemE with hE | hE <;>
    rcases hroot k_h (by linarith) (by linarith) hmemH with hH | hH <;>
    first | exact ⟨hE, hH⟩ | (exfalso; linarith)

/-- Existence and uniqueness of elliptic coordinates for `p` outside the coordinate axes. -/
theorem existsUnique_ellipticCoord {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {p : EuclideanSpace ℝ (Fin 2)} (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0) :
    ∃! q : ℝ × ℝ, -(a ^ 2) < q.2 ∧ q.2 < -(b ^ 2) ∧ -(b ^ 2) < q.1 ∧
      p ∈ confocalConicSet a b q.1 ∧ p ∈ confocalConicSet a b q.2 := by
  obtain ⟨h1, h2, h3⟩ := ellipticCoord_bounds hb hba hp0 hp1
  obtain ⟨h4, h5⟩ := mem_confocalConicSet_ellipticCoord hb hba hp0 hp1
  refine ⟨(ellipticCoordE a b p, ellipticCoordH a b p), ⟨h1, h2, h3, h4, h5⟩, fun ⟨_, _⟩ h ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := ellipticCoord_unique h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2; rfl

/-- Inverse Cartesian coordinate formula `p₀² = (a² + k_e)(a² + k_h) / (a² - b²)`. -/
theorem sq_zero_eq_ellipticCoord {a b : ℝ} (hba : b ^ 2 < a ^ 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p 0 ^ 2 =
      (a ^ 2 + ellipticCoordE a b p) * (a ^ 2 + ellipticCoordH a b p) / (a ^ 2 - b ^ 2) := by
  have h := confocalQuad_eq_mul (confocalDiscriminant_nonneg hba.le p) (-(a ^ 2))
  rw [confocalQuad_neg_sq_fst] at h; field_simp [sub_ne_zero.mpr hba.ne']; linarith

/-- Inverse Cartesian coordinate formula `p₁² = -(b² + k_e)(b² + k_h) / (a² - b²)`. -/
theorem sq_one_eq_ellipticCoord {a b : ℝ} (hba : b ^ 2 < a ^ 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p 1 ^ 2 =
      -((b ^ 2 + ellipticCoordE a b p) * (b ^ 2 + ellipticCoordH a b p)) / (a ^ 2 - b ^ 2) := by
  have h := confocalQuad_eq_mul (confocalDiscriminant_nonneg hba.le p) (-(b ^ 2))
  rw [confocalQuad_neg_sq_snd] at h; field_simp [sub_ne_zero.mpr hba.ne']; linarith

/-- Half-gradient normal `(p₀ / (a² + k), p₁ / (b² + k))` to the confocal conic `(a, b, k)`. -/
noncomputable def confocalNormal (a b k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := !₂[p 0 / (a ^ 2 + k), p 1 / (b ^ 2 + k)]

theorem confocalNormal_def (a b k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    confocalNormal a b k p = !₂[p 0 / (a ^ 2 + k), p 1 / (b ^ 2 + k)] := by rfl
@[simp, grind =] theorem confocalNormal_apply_zero (a b k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    confocalNormal a b k p 0 = p 0 / (a ^ 2 + k) := by rfl
@[simp, grind =] theorem confocalNormal_apply_one (a b k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    confocalNormal a b k p 1 = p 1 / (b ^ 2 + k) := by rfl

/-- `confocalNormal a b k p` is nonzero at every point `p ∈ confocalConicSet a b k`. -/
theorem confocalNormal_ne_zero {a b k : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ confocalConicSet a b k) : confocalNormal a b k p ≠ 0 := by
  intro h0
  have h00 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
  have h01 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
  simp only [confocalNormal_apply_zero, confocalNormal_apply_one, PiLp.zero_apply] at h00 h01
  rw [mem_confocalConicSet_iff, sq (p 0), mul_div_assoc, sq (p 1), mul_div_assoc, h00, h01] at hp
  norm_num at hp

/-- Any two distinct confocal conics passing through `p` intersect orthogonally at `p`. -/
theorem inner_confocalNormal_eq_zero {a b k₁ k₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hne : k₁ ≠ k₂) (hp₁ : p ∈ confocalConicSet a b k₁) (hp₂ : p ∈ confocalConicSet a b k₂)
    (ha₁ : a ^ 2 + k₁ ≠ 0) (hb₁ : b ^ 2 + k₁ ≠ 0)
    (ha₂ : a ^ 2 + k₂ ≠ 0) (hb₂ : b ^ 2 + k₂ ≠ 0) :
    ⟪confocalNormal a b k₁ p, confocalNormal a b k₂ p⟫_ℝ = 0 := by
  rw [fin2_inner_eq, confocalNormal_apply_zero, confocalNormal_apply_one,
    confocalNormal_apply_zero, confocalNormal_apply_one]
  rw [mem_confocalConicSet_iff] at hp₁ hp₂
  have hdiff : (p 0 ^ 2 / (a ^ 2 + k₁) + p 1 ^ 2 / (b ^ 2 + k₁)) -
      (p 0 ^ 2 / (a ^ 2 + k₂) + p 1 ^ 2 / (b ^ 2 + k₂)) = 0 := by rw [hp₁, hp₂, sub_self]
  have hid : (k₂ - k₁) * (p 0 / (a ^ 2 + k₁) * (p 0 / (a ^ 2 + k₂)) +
      p 1 / (b ^ 2 + k₁) * (p 1 / (b ^ 2 + k₂))) = 0 := by
    rw [← hdiff]; field_simp [ha₁, hb₁, ha₂, hb₂]; ring
  exact (mul_eq_zero.mp hid).resolve_left (sub_ne_zero.mpr hne.symm)

/-- Orthogonal intersection of the confocal ellipse (`ellipticCoordE`) and hyperbola
(`ellipticCoordH`) passing through `p` when `0 < b < a` and `p 0 ≠ 0 ∧ p 1 ≠ 0`. -/
theorem inner_confocalNormal_ellipticCoordE_ellipticCoordH {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {p : EuclideanSpace ℝ (Fin 2)} (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0) :
    ⟪confocalNormal a b (ellipticCoordE a b p) p,
      confocalNormal a b (ellipticCoordH a b p) p⟫_ℝ = 0 := by
  obtain ⟨_, _, _⟩ := ellipticCoord_bounds hb hba hp0 hp1
  obtain ⟨hmemE, hmemH⟩ := mem_confocalConicSet_ellipticCoord hb hba hp0 hp1
  have : b ^ 2 < a ^ 2 := by nlinarith
  exact inner_confocalNormal_eq_zero (by linarith) hmemE hmemH
    (by linarith) (by linarith) (by linarith) (by linarith)

end ConfocalFamily

/-! ### Section 2: Standard Ellipse Parametrization, Confocal Shift, and Tangent Involution -/

section EllipseGeometry

/-- Standard parametrization `t ↦ (a cos t, b sin t)` of an ellipse. -/
noncomputable def ellipsePt (a b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[a * Real.cos t, b * Real.sin t]

theorem ellipsePt_def (a b t : ℝ) : ellipsePt a b t = !₂[a * Real.cos t, b * Real.sin t] := by rfl
@[simp, grind =] theorem ellipsePt_apply_zero (a b t : ℝ) :
    ellipsePt a b t 0 = a * Real.cos t := by rfl
@[simp, grind =] theorem ellipsePt_apply_one (a b t : ℝ) :
    ellipsePt a b t 1 = b * Real.sin t := by rfl

/-- Derivative tangent vector `(-a sin t, b cos t)` of `ellipsePt a b`. -/
noncomputable def ellipseTangent (a b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-a * Real.sin t, b * Real.cos t]

theorem ellipseTangent_def (a b t : ℝ) :
    ellipseTangent a b t = !₂[-a * Real.sin t, b * Real.cos t] := by rfl
@[simp, grind =] theorem ellipseTangent_apply_zero (a b t : ℝ) :
    ellipseTangent a b t 0 = -a * Real.sin t := by rfl
@[simp, grind =] theorem ellipseTangent_apply_one (a b t : ℝ) :
    ellipseTangent a b t 1 = b * Real.cos t := by rfl

/-- Outward half-gradient normal vector `(cos t / a, sin t / b)` along `ellipsePt a b`. -/
noncomputable def ellipseNormal (a b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos t / a, Real.sin t / b]

theorem ellipseNormal_def (a b t : ℝ) :
    ellipseNormal a b t = !₂[Real.cos t / a, Real.sin t / b] := by rfl
@[simp, grind =] theorem ellipseNormal_apply_zero (a b t : ℝ) :
    ellipseNormal a b t 0 = Real.cos t / a := by rfl
@[simp, grind =] theorem ellipseNormal_apply_one (a b t : ℝ) :
    ellipseNormal a b t 1 = Real.sin t / b := by rfl

/-- Signed elliptic arc length `∫ t in t₁..t₂, ‖ellipseTangent a b t‖`. -/
noncomputable def ellipseArcLength (a b t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, ‖ellipseTangent a b t‖

theorem ellipseArcLength_def (a b t₁ t₂ : ℝ) :
    ellipseArcLength a b t₁ t₂ = ∫ t in t₁..t₂, ‖ellipseTangent a b t‖ := by rfl

/-- Squared speed `‖ellipseTangent a b t‖² = a² sin² t + b² cos² t`. -/
theorem norm_sq_ellipseTangent (a b t : ℝ) :
    ‖ellipseTangent a b t‖ ^ 2 = a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 := by
  rw [fin2_norm_sq_eq, ellipseTangent_apply_zero, ellipseTangent_apply_one]; ring

private lemma norm_ellipseTangent_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    0 < ‖ellipseTangent a b t‖ := by
  have hsq := pos_of_trig_combo (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb) t
  rw [← norm_sq_ellipseTangent] at hsq; nlinarith [norm_nonneg (ellipseTangent a b t)]

/-- Derivative of `ellipsePt a b` is `ellipseTangent a b`. -/
theorem hasDerivAt_ellipsePt (a b t : ℝ) : HasDerivAt (ellipsePt a b) (ellipseTangent a b t) t :=
  hasDerivAt_toLp_fin2 (by simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos t).const_mul a)
    ((Real.hasDerivAt_sin t).const_mul b)

/-- Orthogonality of `ellipseTangent` and `ellipseNormal` for `a ≠ 0`, `b ≠ 0`. -/
theorem inner_ellipseTangent_ellipseNormal {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    ⟪ellipseTangent a b t, ellipseNormal a b t⟫_ℝ = 0 := by
  rw [fin2_inner_eq, ellipseTangent_apply_zero, ellipseTangent_apply_one,
    ellipseNormal_apply_zero, ellipseNormal_apply_one]; field_simp [ha, hb]; ring

/-- `‖ellipseNormal a b t‖ = ‖ellipseTangent a b t‖ / (a * b)` for `0 < a, 0 < b`. -/
theorem norm_ellipseNormal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    ‖ellipseNormal a b t‖ = ‖ellipseTangent a b t‖ / (a * b) := by
  refine norm_sq_eq_of_eq_sq (norm_nonneg _) (div_nonneg (norm_nonneg _) (mul_pos ha hb).le) ?_
  rw [fin2_norm_sq_eq, ellipseNormal_apply_zero, ellipseNormal_apply_one, div_pow, div_pow,
    div_pow, norm_sq_ellipseTangent]; field_simp [ha.ne', hb.ne']; ring

/-- `ellipsePt a b t` lies on `axisEllipseBoundary 0 a b` for `a ≠ 0`, `b ≠ 0`. -/
theorem ellipsePt_mem_axisEllipseBoundary {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    ellipsePt a b t ∈ axisEllipseBoundary 0 a b := by
  rw [mem_axisEllipseBoundary_iff]; simp only [PiLp.zero_apply, sub_zero, ellipsePt_apply_zero,
    ellipsePt_apply_one]; field_simp [ha, hb]; linear_combination Real.cos_sq_add_sin_sq t

/-- `ellipsePt a_e b_e t` lies on `confocalConicSet a_c b_c k_e`. -/
theorem ellipsePt_mem_confocalConicSet {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hae : a_e ≠ 0) (hbe : b_e ≠ 0) (t : ℝ) :
    ellipsePt a_e b_e t ∈ confocalConicSet a_c b_c k_e := by
  rw [mem_confocalConicSet_iff, ellipsePt_apply_zero, ellipsePt_apply_one, ← ha, ← hb]
  field_simp [hae, hbe]; linear_combination Real.cos_sq_add_sin_sq t

/-- `confocalNormal` at `ellipsePt a_e b_e t` equals `ellipseNormal a_e b_e t`. -/
theorem confocalNormal_ellipsePt {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hae : a_e ≠ 0) (hbe : b_e ≠ 0) (t : ℝ) :
    confocalNormal a_c b_c k_e (ellipsePt a_e b_e t) = ellipseNormal a_e b_e t := by
  ext i; fin_cases i <;> simp [confocalNormal_def, ellipsePt_def, ellipseNormal_def, ← ha, ← hb] <;>
    field_simp [hae, hbe]

/-- Confocal tangent shift: `‖ellipseTangent a_e b_e t‖² = ‖ellipseTangent a_c b_c t‖² + k_e`. -/
theorem norm_sq_ellipseTangent_confocal {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e) (t : ℝ) :
    ‖ellipseTangent a_e b_e t‖ ^ 2 = ‖ellipseTangent a_c b_c t‖ ^ 2 + k_e := by
  rw [norm_sq_ellipseTangent, norm_sq_ellipseTangent, ha, hb]
  rw [show Real.cos t ^ 2 = 1 - Real.sin t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]; ring

private lemma confocalDiscriminant_ellipsePt_eq {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e) (t : ℝ) :
    confocalDiscriminant a_c b_c (ellipsePt a_e b_e t) =
      (k_e + ‖ellipseTangent a_c b_c t‖ ^ 2) ^ 2 := by
  rw [confocalDiscriminant_def, fin2_norm_sq_eq, ellipsePt_apply_zero, ellipsePt_apply_one,
    norm_sq_ellipseTangent, mul_pow, mul_pow, ha, hb]
  rw [show Real.cos t ^ 2 = 1 - Real.sin t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]; ring

private lemma neg_norm_sq_ellipseTangent_le {a_c b_c k_e : ℝ}
    (hb_le : b_c ^ 2 ≤ a_c ^ 2) (hk : -(b_c ^ 2) ≤ k_e) (t : ℝ) :
    -(‖ellipseTangent a_c b_c t‖ ^ 2) ≤ k_e := by
  rw [norm_sq_ellipseTangent,
    show Real.cos t ^ 2 = 1 - Real.sin t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]
  nlinarith [sq_nonneg (Real.sin t)]

/-- `ellipticCoordE a_c b_c (ellipsePt a_e b_e t) = k_e`. -/
theorem ellipticCoordE_ellipsePt {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hb_le : b_c ^ 2 ≤ a_c ^ 2) (hk : -(b_c ^ 2) ≤ k_e) (t : ℝ) :
    ellipticCoordE a_c b_c (ellipsePt a_e b_e t) = k_e := by
  have hle := neg_norm_sq_ellipseTangent_le hb_le hk t
  rw [ellipticCoordE_def, confocalDiscriminant_ellipsePt_eq ha hb t, Real.sqrt_sq (by linarith),
    fin2_norm_sq_eq, ellipsePt_apply_zero, ellipsePt_apply_one, norm_sq_ellipseTangent,
    mul_pow, mul_pow, ha, hb,
    show Real.cos t ^ 2 = 1 - Real.sin t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]; ring

/-- `ellipticCoordH a_c b_c (ellipsePt a_e b_e t) = -‖ellipseTangent a_c b_c t‖²`. -/
theorem ellipticCoordH_ellipsePt {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hb_le : b_c ^ 2 ≤ a_c ^ 2) (hk : -(b_c ^ 2) ≤ k_e) (t : ℝ) :
    ellipticCoordH a_c b_c (ellipsePt a_e b_e t) = -(‖ellipseTangent a_c b_c t‖ ^ 2) := by
  have hle := neg_norm_sq_ellipseTangent_le hb_le hk t
  rw [ellipticCoordH_def, confocalDiscriminant_ellipsePt_eq ha hb t, Real.sqrt_sq (by linarith),
    fin2_norm_sq_eq, ellipsePt_apply_zero, ellipsePt_apply_one, norm_sq_ellipseTangent,
    mul_pow, mul_pow, ha, hb,
    show Real.cos t ^ 2 = 1 - Real.sin t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]; ring

/-- `‖ellipseTangent a_e b_e t‖² = k_e - ellipticCoordH a_c b_c (ellipsePt a_e b_e t)`. -/
theorem norm_sq_ellipseTangent_eq_sub_ellipticCoordH {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hb_le : b_c ^ 2 ≤ a_c ^ 2) (hk : -(b_c ^ 2) ≤ k_e) (t : ℝ) :
    ‖ellipseTangent a_e b_e t‖ ^ 2 = k_e - ellipticCoordH a_c b_c (ellipsePt a_e b_e t) := by
  rw [ellipticCoordH_ellipsePt ha hb hb_le hk t, norm_sq_ellipseTangent_confocal ha hb t]; ring

private lemma ellipticCoordH_shift_axes {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hb_lt : b_c ^ 2 < a_c ^ 2) (hk : -(b_c ^ 2) ≤ k_e) (t : ℝ) :
    a_c ^ 2 + ellipticCoordH a_c b_c (ellipsePt a_e b_e t) =
        (a_c ^ 2 - b_c ^ 2) * Real.cos t ^ 2 ∧
      -(b_c ^ 2 + ellipticCoordH a_c b_c (ellipsePt a_e b_e t)) =
        (a_c ^ 2 - b_c ^ 2) * Real.sin t ^ 2 := by
  rw [ellipticCoordH_ellipsePt ha hb hb_lt.le hk t, norm_sq_ellipseTangent]
  exact ⟨by
      rw [show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]; ring,
    by rw [show Real.cos t ^ 2 = 1 - Real.sin t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]; ring⟩

/-- `(Real.tan t)² = -(b_c² + k_h) / (a_c² + k_h)` for `k_h = ellipticCoordH a_c b_c (P(t))`. -/
theorem tan_sq_eq_ellipticCoordH {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hb_lt : b_c ^ 2 < a_c ^ 2) (hk : -(b_c ^ 2) ≤ k_e) {t : ℝ} (hcos : Real.cos t ≠ 0) :
    Real.tan t ^ 2 = -(b_c ^ 2 + ellipticCoordH a_c b_c (ellipsePt a_e b_e t)) /
      (a_c ^ 2 + ellipticCoordH a_c b_c (ellipsePt a_e b_e t)) := by
  obtain ⟨h1, h2⟩ := ellipticCoordH_shift_axes ha hb hb_lt hk t
  rw [h1, h2, Real.tan_eq_sin_div_cos, div_pow]; field_simp [sub_ne_zero.mpr hb_lt.ne', hcos]

/-- Magnitude formula `|sin t * cos t| = √(a_c² + k_h) * √(-(b_c² + k_h)) / (a_c² - b_c²)`. -/
theorem abs_sin_mul_cos_eq_ellipticCoordH {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hb_lt : b_c ^ 2 < a_c ^ 2) (hk : -(b_c ^ 2) ≤ k_e) (t : ℝ) :
    |Real.sin t * Real.cos t| =
      Real.sqrt (a_c ^ 2 + ellipticCoordH a_c b_c (ellipsePt a_e b_e t)) *
        Real.sqrt (-(b_c ^ 2 + ellipticCoordH a_c b_c (ellipsePt a_e b_e t))) /
        (a_c ^ 2 - b_c ^ 2) := by
  obtain ⟨h1, h2⟩ := ellipticCoordH_shift_axes ha hb hb_lt hk t
  have hd_pos : 0 < a_c ^ 2 - b_c ^ 2 := sub_pos.mpr hb_lt
  rw [h1, h2, Real.sqrt_mul hd_pos.le, Real.sqrt_mul hd_pos.le, Real.sqrt_sq_eq_abs,
    Real.sqrt_sq_eq_abs, eq_div_iff hd_pos.ne']
  rw [show Real.sqrt (a_c ^ 2 - b_c ^ 2) * |Real.cos t| *
      (Real.sqrt (a_c ^ 2 - b_c ^ 2) * |Real.sin t|) =
      Real.sqrt (a_c ^ 2 - b_c ^ 2) * Real.sqrt (a_c ^ 2 - b_c ^ 2) *
        (|Real.sin t| * |Real.cos t|) by ring, Real.mul_self_sqrt hd_pos.le, ← abs_mul, mul_comm]

/-- Signed version of `abs_sin_mul_cos_eq_ellipticCoordH` when `0 ≤ sin t * cos t`. -/
theorem sin_mul_cos_eq_ellipticCoordH {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hb_lt : b_c ^ 2 < a_c ^ 2) (hk : -(b_c ^ 2) ≤ k_e) {t : ℝ}
    (hsgn : 0 ≤ Real.sin t * Real.cos t) :
    Real.sin t * Real.cos t =
      Real.sqrt (a_c ^ 2 + ellipticCoordH a_c b_c (ellipsePt a_e b_e t)) *
        Real.sqrt (-(b_c ^ 2 + ellipticCoordH a_c b_c (ellipsePt a_e b_e t))) /
        (a_c ^ 2 - b_c ^ 2) := by
  rw [← abs_of_nonneg hsgn]; exact abs_sin_mul_cos_eq_ellipticCoordH ha hb hb_lt hk t

/-- Slope quadratic `(a² + k - p₀²) s² + 2 p₀ p₁ s + (b² + k - p₁²)` for lines through `p`. -/
def confocalTangentSlopeQuad (a b k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  (a ^ 2 + k - p 0 ^ 2) * s ^ 2 + 2 * p 0 * p 1 * s + (b ^ 2 + k - p 1 ^ 2)

theorem confocalTangentSlopeQuad_def (a b k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    confocalTangentSlopeQuad a b k p s =
      (a ^ 2 + k - p 0 ^ 2) * s ^ 2 + 2 * p 0 * p 1 * s + (b ^ 2 + k - p 1 ^ 2) := by rfl

/-- A non-vertical line of slope `s` through `p` is tangent to `confocalDualMatrix a b k` iff
`confocalTangentSlopeQuad a b k p s = 0`. -/
theorem isOnConic_confocalDualMatrix_slope_iff (a b k : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    IsOnConic (confocalDualMatrix a b k) ![s, -1, p 1 - s * p 0] ↔
      confocalTangentSlopeQuad a b k p s = 0 := by
  rw [isOnConic_confocalDualMatrix_iff, confocalTangentSlopeQuad_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show (a ^ 2 + k) * s ^ 2 + (b ^ 2 + k) * (-1) ^ 2 - (p 1 - s * p 0) ^ 2 =
      (a ^ 2 + k - p 0 ^ 2) * s ^ 2 + 2 * p 0 * p 1 * s + (b ^ 2 + k - p 1 ^ 2) by ring]

/-- Angle-bisector quadratic `p₀ p₁ (f² - 1) + f (p₀² - p₁² - (a² - b²))`. -/
def confocalBisectorQuad (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (f : ℝ) : ℝ :=
  p 0 * p 1 * (f ^ 2 - 1) + f * (p 0 ^ 2 - p 1 ^ 2 - (a ^ 2 - b ^ 2))

theorem confocalBisectorQuad_def (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    confocalBisectorQuad a b p f =
      p 0 * p 1 * (f ^ 2 - 1) + f * (p 0 ^ 2 - p 1 ^ 2 - (a ^ 2 - b ^ 2)) := by rfl

private lemma vieta_of_quad_roots {A B C s₁ s₂ : ℝ} (hne : s₁ ≠ s₂)
    (h₁ : A * s₁ ^ 2 + B * s₁ + C = 0) (h₂ : A * s₂ ^ 2 + B * s₂ + C = 0) :
    A * (s₁ + s₂) = -B ∧ A * (s₁ * s₂) = C := by
  have hsum : A * (s₁ + s₂) = -B := by
    linarith [(mul_eq_zero.mp (by linear_combination h₁ - h₂ :
      (s₁ - s₂) * (A * (s₁ + s₂) + B) = 0)).resolve_left (sub_ne_zero.mpr hne)]
  exact ⟨hsum, by linear_combination s₁ * hsum - h₁⟩

/-- **Confocal Tangent Involution (slope bisector law)**: two distinct tangents (slopes `s₁ ≠ s₂`)
from `p` to `confocalDualMatrix a b k` share bisector slopes solving `confocalBisectorQuad`. -/
theorem confocalBisector_slope_iff {a b k : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {s₁ s₂ : ℝ}
    (hne : s₁ ≠ s₂) (hA : a ^ 2 + k - p 0 ^ 2 ≠ 0)
    (h₁ : confocalTangentSlopeQuad a b k p s₁ = 0)
    (h₂ : confocalTangentSlopeQuad a b k p s₂ = 0) (f : ℝ) :
    (s₁ + s₂) * (f ^ 2 - 1) + 2 * f * (1 - s₁ * s₂) = 0 ↔
      confocalBisectorQuad a b p f = 0 := by
  rw [confocalTangentSlopeQuad_def] at h₁ h₂
  obtain ⟨hsum, hprod⟩ := vieta_of_quad_roots hne h₁ h₂
  rw [confocalBisectorQuad_def]
  have hid : (a ^ 2 + k - p 0 ^ 2) * ((s₁ + s₂) * (f ^ 2 - 1) + 2 * f * (1 - s₁ * s₂)) =
      -2 * (p 0 * p 1 * (f ^ 2 - 1) + f * (p 0 ^ 2 - p 1 ^ 2 - (a ^ 2 - b ^ 2))) := by
    linear_combination (f ^ 2 - 1) * hsum - 2 * f * hprod
  exact ⟨fun hl ↦ by linarith [show -2 * (p 0 * p 1 * (f ^ 2 - 1) +
      f * (p 0 ^ 2 - p 1 ^ 2 - (a ^ 2 - b ^ 2))) = 0 by rw [← hid, hl, mul_zero]],
    fun hr ↦ (mul_eq_zero.mp (by rw [hid, hr, mul_zero])).resolve_left hA⟩

/-- **Confocal Tangent Involution (inner-product form)**: two distinct tangent directions
`!₂[1, s₁]` and `!₂[1, s₂]` make equal squared cosines with `!₂[1, f]` iff
`confocalBisectorQuad a b p f = 0`. -/
theorem confocalTangent_inner_bisector_iff {a b k : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂) (hA : a ^ 2 + k - p 0 ^ 2 ≠ 0)
    (h₁ : IsOnConic (confocalDualMatrix a b k) ![s₁, -1, p 1 - s₁ * p 0])
    (h₂ : IsOnConic (confocalDualMatrix a b k) ![s₂, -1, p 1 - s₂ * p 0]) (f : ℝ) :
    ⟪!₂[1, s₁], !₂[1, f]⟫_ℝ ^ 2 * ‖!₂[1, s₂]‖ ^ 2 =
      ⟪!₂[1, s₂], !₂[1, f]⟫_ℝ ^ 2 * ‖!₂[1, s₁]‖ ^ 2 ↔
        confocalBisectorQuad a b p f = 0 := by
  rw [isOnConic_confocalDualMatrix_slope_iff] at h₁ h₂
  rw [← confocalBisector_slope_iff hne hA h₁ h₂ f, ← sub_eq_zero,
    show ⟪!₂[1, s₁], !₂[1, f]⟫_ℝ ^ 2 * ‖!₂[1, s₂]‖ ^ 2 -
        ⟪!₂[1, s₂], !₂[1, f]⟫_ℝ ^ 2 * ‖!₂[1, s₁]‖ ^ 2 =
        (s₁ - s₂) * ((s₁ + s₂) * (f ^ 2 - 1) + 2 * f * (1 - s₁ * s₂)) by
      simp only [fin2_inner_eq, fin2_norm_sq_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
    mul_eq_zero, or_iff_right (sub_ne_zero.mpr hne)]

/-- Tangent slope `-(p₀ (b² + k_*)) / (p₁ (a² + k_*))` to any confocal conic through `p`
solves `confocalBisectorQuad a b p`. -/
theorem confocalNormal_tangentSlope_mem_bisector {a b k_s : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ confocalConicSet a b k_s) (ha : a ^ 2 + k_s ≠ 0) (hb : b ^ 2 + k_s ≠ 0)
    (hp1 : p 1 ≠ 0) :
    confocalBisectorQuad a b p (-(p 0 * (b ^ 2 + k_s)) / (p 1 * (a ^ 2 + k_s))) = 0 := by
  rw [mem_confocalConicSet_iff] at hp
  have hid : p 0 ^ 2 * (b ^ 2 + k_s) + p 1 ^ 2 * (a ^ 2 + k_s) = (a ^ 2 + k_s) * (b ^ 2 + k_s) := by
    field_simp [ha, hb] at hp; linarith
  have hden : p 1 * (a ^ 2 + k_s) ≠ 0 := mul_ne_zero hp1 ha
  rw [← mul_left_inj' (pow_ne_zero 2 hden),
    show confocalBisectorQuad a b p (-(p 0 * (b ^ 2 + k_s)) / (p 1 * (a ^ 2 + k_s))) *
        (p 1 * (a ^ 2 + k_s)) ^ 2 = -p 0 * p 1 * (a ^ 2 - b ^ 2) *
          (p 0 ^ 2 * (b ^ 2 + k_s) + p 1 ^ 2 * (a ^ 2 + k_s) - (a ^ 2 + k_s) * (b ^ 2 + k_s)) by
      rw [confocalBisectorQuad_def]; field_simp [hden]; ring,
    hid, sub_self, mul_zero, zero_mul]

/-- Exact characterization of `confocalBisectorQuad a b p f = 0` as the tangent slopes to
`ellipticCoordE a b p` and `ellipticCoordH a b p`. -/
theorem confocalBisectorQuad_eq_zero_iff_ellipticCoord {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {p : EuclideanSpace ℝ (Fin 2)} (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0) (f : ℝ) :
    confocalBisectorQuad a b p f = 0 ↔
      f = -(p 0 * (b ^ 2 + ellipticCoordE a b p)) / (p 1 * (a ^ 2 + ellipticCoordE a b p)) ∨
        f = -(p 0 * (b ^ 2 + ellipticCoordH a b p)) / (p 1 * (a ^ 2 + ellipticCoordH a b p)) := by
  set k_e := ellipticCoordE a b p; set k_h := ellipticCoordH a b p
  set f_e := -(p 0 * (b ^ 2 + k_e)) / (p 1 * (a ^ 2 + k_e))
  set f_h := -(p 0 * (b ^ 2 + k_h)) / (p 1 * (a ^ 2 + k_h))
  obtain ⟨hkh_gt, hkh_lt, hke_gt⟩ := ellipticCoord_bounds hb hba hp0 hp1
  obtain ⟨hmemE, hmemH⟩ := mem_confocalConicSet_ellipticCoord hb hba hp0 hp1
  have hsq : b ^ 2 < a ^ 2 := by nlinarith
  have he := confocalNormal_tangentSlope_mem_bisector hmemE (by linarith) (by linarith) hp1
  have hh := confocalNormal_tangentSlope_mem_bisector hmemH (by linarith) (by linarith) hp1
  have hprod : f_e * f_h = -1 := by
    have h0 := sq_zero_eq_ellipticCoord hsq p; have h1 := sq_one_eq_ellipticCoord hsq p
    have hd : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.ne'
    dsimp [f_e, f_h]
    field_simp [hp1, show a ^ 2 + k_e ≠ 0 by linarith, show a ^ 2 + k_h ≠ 0 by linarith]
    rw [h0, h1]; field_simp [hd]; ring
  have hne : f_e ≠ f_h := fun h ↦ by
    nlinarith [sq_nonneg f_e, show f_e * f_e = -1 by rw [← h] at hprod; exact hprod]
  rw [confocalBisectorQuad_def] at he hh
  obtain ⟨hsum, hprod'⟩ := vieta_of_quad_roots (A := p 0 * p 1)
    (B := p 0 ^ 2 - p 1 ^ 2 - (a ^ 2 - b ^ 2)) (C := -(p 0 * p 1)) hne
    (by linear_combination he) (by linear_combination hh)
  rw [show confocalBisectorQuad a b p f = p 0 * p 1 * ((f - f_e) * (f - f_h)) by
      rw [confocalBisectorQuad_def]; linear_combination f * hsum - hprod',
    mul_eq_zero, or_iff_right (mul_ne_zero hp0 hp1), mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Confocal Specular Reflection Law**: unit tangent directions `u₁, u₂` along two distinct
tangents from `p` to `confocalDualMatrix a b k` make equal angles with the normal `n_*` and
tangent `rot90 n_*` of both confocal conics through `p`, and `±u₂` is the specular reflection
of `u₁` across `n_*`. -/
theorem confocalTangent_reflection_ellipticCoord {a b k k_s : ℝ} (hb : 0 < b) (hba : b < a)
    {p : EuclideanSpace ℝ (Fin 2)} (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0)
    (hA : a ^ 2 + k - p 0 ^ 2 ≠ 0) {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂)
    (h₁ : IsOnConic (confocalDualMatrix a b k) ![s₁, -1, p 1 - s₁ * p 0])
    (h₂ : IsOnConic (confocalDualMatrix a b k) ![s₂, -1, p 1 - s₂ * p 0])
    (hk_s : k_s = ellipticCoordE a b p ∨ k_s = ellipticCoordH a b p) :
    let n_s := confocalNormal a b k_s p
    let u₁ := ‖!₂[1, s₁]‖⁻¹ • !₂[1, s₁]; let u₂ := ‖!₂[1, s₂]‖⁻¹ • !₂[1, s₂]
    ⟪u₁, n_s⟫_ℝ ^ 2 = ⟪u₂, n_s⟫_ℝ ^ 2 ∧ ⟪u₁, rot90 n_s⟫_ℝ ^ 2 = ⟪u₂, rot90 n_s⟫_ℝ ^ 2 ∧
      (u₂ = u₁ - (2 * ⟪u₁, n_s⟫_ℝ / ‖n_s‖ ^ 2) • n_s ∨
        -u₂ = u₁ - (2 * ⟪u₁, n_s⟫_ℝ / ‖n_s‖ ^ 2) • n_s) := by
  intro n_s u₁ u₂
  obtain ⟨hkh_gt, hkh_lt, hke_gt⟩ := ellipticCoord_bounds hb hba hp0 hp1
  obtain ⟨hmemE, hmemH⟩ := mem_confocalConicSet_ellipticCoord hb hba hp0 hp1
  have ha_s : a ^ 2 + k_s ≠ 0 := by rcases hk_s with rfl | rfl <;> linarith
  have hb_s : b ^ 2 + k_s ≠ 0 := by rcases hk_s with rfl | rfl <;> linarith
  have hp_s : p ∈ confocalConicSet a b k_s := by rcases hk_s with rfl | rfl <;> assumption
  set f_s := -(p 0 * (b ^ 2 + k_s)) / (p 1 * (a ^ 2 + k_s))
  have htan := (confocalTangent_inner_bisector_iff hne hA h₁ h₂ f_s).mpr
    (confocalNormal_tangentSlope_mem_bisector hp_s ha_s hb_s hp1)
  have hv_pos : ∀ s : ℝ, 0 < ‖(!₂[1, s] : EuclideanSpace ℝ (Fin 2))‖ := fun s ↦
    norm_pos_iff.mpr fun h ↦ by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have hv1_pos := hv_pos s₁; have hv2_pos := hv_pos s₂
  have hrot_eq : rot90 n_s = (-p 1 / (b ^ 2 + k_s)) • !₂[1, f_s] := by
    ext i; fin_cases i <;> simp [n_s, f_s] <;> field_simp [hp1, ha_s, hb_s]
  have hrot_sq : ⟪u₁, rot90 n_s⟫_ℝ ^ 2 = ⟪u₂, rot90 n_s⟫_ℝ ^ 2 := by
    simp only [u₁, u₂, hrot_eq, real_inner_smul_left, real_inner_smul_right, mul_pow]
    congr 1; rw [inv_pow, inv_pow]
    field_simp [pow_ne_zero 2 hv1_pos.ne', pow_ne_zero 2 hv2_pos.ne']; linarith only [htan]
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp only [u₁]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv1_pos.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    dsimp only [u₂]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv2_pos.ne']
  have hn_pos : 0 < ‖n_s‖ := norm_pos_iff.mpr (confocalNormal_ne_zero hp_s)
  have hrot_cross : ∀ w : EuclideanSpace ℝ (Fin 2), planarCross w n_s = -⟪w, rot90 n_s⟫_ℝ :=
    fun w ↦ by rw [planarCross_def, fin2_inner_eq, rot90_apply_zero, rot90_apply_one]; ring
  have hlag₁ := planarCross_sq_add_inner_sq u₁ n_s; have hlag₂ := planarCross_sq_add_inner_sq u₂ n_s
  rw [hrot_cross u₁, neg_sq, hu₁, one_pow, one_mul] at hlag₁
  rw [hrot_cross u₂, neg_sq, hu₂, one_pow, one_mul] at hlag₂
  have hn_inner_sq : ⟪u₁, n_s⟫_ℝ ^ 2 = ⟪u₂, n_s⟫_ℝ ^ 2 := by linarith
  refine ⟨hn_inner_sq, hrot_sq, ?_⟩
  set n_hat := ‖n_s‖⁻¹ • n_s
  have hn_hat : ‖n_hat‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn_pos.ne']
  have hdec₁ := eq_inner_smul_add_rot90_of_norm_eq_one hn_hat u₁
  have hdec₂ := eq_inner_smul_add_rot90_of_norm_eq_one hn_hat u₂
  have hc_sq : ⟪u₁, n_hat⟫_ℝ ^ 2 = ⟪u₂, n_hat⟫_ℝ ^ 2 := by
    simp only [n_hat, real_inner_smul_right, mul_pow, hn_inner_sq]
  have hd_sq : ⟪u₁, rot90 n_hat⟫_ℝ ^ 2 = ⟪u₂, rot90 n_hat⟫_ℝ ^ 2 := by
    simp only [n_hat, rot90_smul, real_inner_smul_right, mul_pow, hrot_sq]
  have hrefl : u₁ - (2 * ⟪u₁, n_s⟫_ℝ / ‖n_s‖ ^ 2) • n_s =
      (-⟪u₁, n_hat⟫_ℝ) • n_hat + ⟪u₁, rot90 n_hat⟫_ℝ • rot90 n_hat := by
    rw [show (2 * ⟪u₁, n_s⟫_ℝ / ‖n_s‖ ^ 2) • n_s = (2 * ⟪u₁, n_hat⟫_ℝ) • n_hat by
      simp only [n_hat, real_inner_smul_right, smul_smul]; congr 1; field_simp [hn_pos.ne']]
    (conv_lhs => arg 1; rw [hdec₁]); module
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with hc | hc <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd_sq with hd | hd
  · exfalso
    have heq : u₁ = u₂ := by rw [hdec₁, hdec₂, hc, hd]
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq
    simp only [u₁, u₂, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at h0 h1
    rw [← h0, mul_eq_mul_left_iff, or_iff_left (inv_ne_zero hv1_pos.ne')] at h1; exact hne h1
  · right; rw [hrefl, hdec₂, hc, hd]; module
  · left; rw [hrefl, hdec₂, hc, hd]; module
  · exfalso
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (by rw [hdec₁, hdec₂, hc, hd]; module : u₁ = -u₂)
    simp only [u₁, u₂, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      mul_one] at h0
    linarith [inv_pos.mpr hv1_pos, inv_pos.mpr hv2_pos]

/-- Homogeneous tangent line covector `(b cos t, a sin t, -a b)` to `ellipsePt a b` at `t`. -/
noncomputable def ellipseTangentLine (a b t : ℝ) : Fin 3 → ℝ :=
  ![b * Real.cos t, a * Real.sin t, -(a * b)]

theorem ellipseTangentLine_def (a b t : ℝ) :
    ellipseTangentLine a b t = ![b * Real.cos t, a * Real.sin t, -(a * b)] := by rfl
@[simp, grind =] theorem ellipseTangentLine_zero (a b t : ℝ) :
    ellipseTangentLine a b t 0 = b * Real.cos t := by rfl
@[simp, grind =] theorem ellipseTangentLine_one (a b t : ℝ) :
    ellipseTangentLine a b t 1 = a * Real.sin t := by rfl
@[simp, grind =] theorem ellipseTangentLine_two (a b t : ℝ) :
    ellipseTangentLine a b t 2 = -(a * b) := by rfl

/-- `ellipsePt a b t` lies on `ellipseTangentLine a b t`. -/
theorem ellipsePt_mem_ellipseTangentLine (a b t : ℝ) :
    dotProduct (ellipseTangentLine a b t) (affineToProj (ellipsePt a b t)) = 0 := by
  rw [dotProduct_affineToProj]; simp only [ellipseTangentLine_zero, ellipseTangentLine_one,
    ellipseTangentLine_two, ellipsePt_apply_zero, ellipsePt_apply_one]
  have hc : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  linear_combination a * b * hc

/-- `ellipseTangentLine a b t` is tangent to `confocalDualMatrix a b 0`. -/
theorem isOnConic_confocalDualMatrix_ellipseTangentLine (a b t : ℝ) :
    IsOnConic (confocalDualMatrix a b 0) (ellipseTangentLine a b t) := by
  rw [isOnConic_confocalDualMatrix_iff]; simp only [ellipseTangentLine_zero,
    ellipseTangentLine_one, ellipseTangentLine_two, add_zero]
  have hc : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  linear_combination a ^ 2 * b ^ 2 * hc

/-- Pole `R₁ = (a_e² cos t' / a_c, b_e² sin t' / b_c)` w.r.t. `e` of
`ellipseTangentLine a_c b_c t'`. -/
noncomputable def chordPole (a_c b_c a_e b_e t' : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[a_e ^ 2 * Real.cos t' / a_c, b_e ^ 2 * Real.sin t' / b_c]

theorem chordPole_def (a_c b_c a_e b_e t' : ℝ) :
    chordPole a_c b_c a_e b_e t' =
      !₂[a_e ^ 2 * Real.cos t' / a_c, b_e ^ 2 * Real.sin t' / b_c] := by rfl
@[simp, grind =] theorem chordPole_apply_zero (a_c b_c a_e b_e t' : ℝ) :
    chordPole a_c b_c a_e b_e t' 0 = a_e ^ 2 * Real.cos t' / a_c := by rfl
@[simp, grind =] theorem chordPole_apply_one (a_c b_c a_e b_e t' : ℝ) :
    chordPole a_c b_c a_e b_e t' 1 = b_e ^ 2 * Real.sin t' / b_c := by rfl

/-- Projective polarity: `chordPole` is the pole of `ellipseTangentLine a_c b_c t'` w.r.t.
`confocalPointMatrix a_c b_c k_e`. -/
theorem confocalPointMatrix_mulVec_chordPole {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hac : a_c ≠ 0) (hbc : b_c ≠ 0) (hae : a_e ≠ 0) (hbe : b_e ≠ 0) (t' : ℝ) :
    (confocalPointMatrix a_c b_c k_e).mulVec (affineToProj (chordPole a_c b_c a_e b_e t')) =
      (a_c * b_c)⁻¹ • ellipseTangentLine a_c b_c t' := by
  ext i; fin_cases i <;> simp [← ha, ← hb] <;> field_simp [hac, hbc, hae, hbe]

/-- Hessian signed distance `(l₀ p₀ + l₁ p₁ + l₂) / √(l₀² + l₁²)` from `p` to `l`. -/
noncomputable def hessianSignedDist (l : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dotProduct l (affineToProj p) / Real.sqrt (l 0 ^ 2 + l 1 ^ 2)

theorem hessianSignedDist_def (l : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hessianSignedDist l p = dotProduct l (affineToProj p) / Real.sqrt (l 0 ^ 2 + l 1 ^ 2) := by rfl

private lemma sqrt_ellipseTangentLine_sq (a b t : ℝ) :
    Real.sqrt ((ellipseTangentLine a b t) 0 ^ 2 + (ellipseTangentLine a b t) 1 ^ 2) =
      ‖ellipseTangent a b t‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (ellipseTangent a b t)), norm_sq_ellipseTangent]
  simp only [ellipseTangentLine_zero, ellipseTangentLine_one]; congr 1; ring

/-- Hessian signed distance from `0` to `ellipseTangentLine a_c b_c t'`. -/
theorem hessianSignedDist_ellipseTangentLine_zero (a_c b_c t' : ℝ) :
    hessianSignedDist (ellipseTangentLine a_c b_c t') 0 =
      -(a_c * b_c) / ‖ellipseTangent a_c b_c t'‖ := by
  rw [hessianSignedDist_def, dotProduct_affineToProj, sqrt_ellipseTangentLine_sq]; simp

/-- Hessian signed distance from `chordPole` to `ellipseTangentLine a_c b_c t'`. -/
theorem hessianSignedDist_ellipseTangentLine_chordPole {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hac : a_c ≠ 0) (hbc : b_c ≠ 0) (t' : ℝ) :
    hessianSignedDist (ellipseTangentLine a_c b_c t') (chordPole a_c b_c a_e b_e t') =
      k_e * ‖ellipseTangent a_c b_c t'‖ / (a_c * b_c) := by
  rw [hessianSignedDist_def, dotProduct_affineToProj, sqrt_ellipseTangentLine_sq,
    ellipseTangentLine_zero, ellipseTangentLine_one, ellipseTangentLine_two,
    chordPole_apply_zero, chordPole_apply_one, div_eq_iff (norm_ellipseTangent_pos hac hbc t').ne',
    div_mul_eq_mul_div, mul_assoc k_e, ← sq, norm_sq_ellipseTangent, ha, hb]
  field_simp [hac, hbc]
  rw [show Real.cos t' ^ 2 = 1 - Real.sin t' ^ 2 by linarith [Real.sin_sq_add_cos_sq t']]; ring

/-- Hessian product identity: product of signed distances from `0` and `chordPole` equals `-k_e`. -/
theorem hessianSignedDist_mul_chordPole {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hac : a_c ≠ 0) (hbc : b_c ≠ 0) (t' : ℝ) :
    hessianSignedDist (ellipseTangentLine a_c b_c t') 0 *
        hessianSignedDist (ellipseTangentLine a_c b_c t')
          (chordPole a_c b_c a_e b_e t') = -k_e := by
  rw [hessianSignedDist_ellipseTangentLine_zero,
    hessianSignedDist_ellipseTangentLine_chordPole ha hb hac hbc t']
  field_simp [hac, hbc, (norm_ellipseTangent_pos hac hbc t').ne']

/-- Orthogonality of a chord `P₁ - P₂` on `ellipseTangentLine a_c b_c t'` and `chordPole - Q₁`. -/
theorem inner_sub_chordPole_sub_ellipsePt_eq_zero {a_c b_c a_e b_e k_e : ℝ}
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hac : a_c ≠ 0) (hbc : b_c ≠ 0) {t' : ℝ} {P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : dotProduct (ellipseTangentLine a_c b_c t') (affineToProj P₁) = 0)
    (h₂ : dotProduct (ellipseTangentLine a_c b_c t') (affineToProj P₂) = 0) :
    ⟪P₁ - P₂, chordPole a_c b_c a_e b_e t' - ellipsePt a_c b_c t'⟫_ℝ = 0 := by
  simp only [dotProduct_affineToProj, ellipseTangentLine_zero, ellipseTangentLine_one,
    ellipseTangentLine_two] at h₁ h₂
  rw [fin2_inner_eq]; simp only [PiLp.sub_apply, chordPole_apply_zero, chordPole_apply_one,
    ellipsePt_apply_zero, ellipsePt_apply_one, ha, hb]
  field_simp [hac, hbc]; linear_combination k_e * (h₁ - h₂)

end EllipseGeometry

/-! ### Section 3: Axial Scaling, Ivory's Theorem, and Graves's Theorem -/

section IvoryAndGraves

/-- Axial scaling linear map `(x, y) ↦ ((a_e / a_c) x, (b_e / b_c) y)`. -/
noncomputable def axialScaling (a_c b_c a_e b_e : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := !₂[(a_e / a_c) * u 0, (b_e / b_c) * u 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp <;> ring

theorem axialScaling_def (a_c b_c a_e b_e : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    axialScaling a_c b_c a_e b_e u = !₂[(a_e / a_c) * u 0, (b_e / b_c) * u 1] := by rfl
@[simp, grind =] theorem axialScaling_apply_zero (a_c b_c a_e b_e : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : axialScaling a_c b_c a_e b_e u 0 = (a_e / a_c) * u 0 := by rfl
@[simp, grind =] theorem axialScaling_apply_one (a_c b_c a_e b_e : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : axialScaling a_c b_c a_e b_e u 1 = (b_e / b_c) * u 1 := by rfl

/-- `axialScaling a_c b_c a_e b_e` sends `ellipsePt a_c b_c t` to `ellipsePt a_e b_e t`. -/
theorem axialScaling_ellipsePt {a_c b_c : ℝ} (hac : a_c ≠ 0) (hbc : b_c ≠ 0) (a_e b_e t : ℝ) :
    axialScaling a_c b_c a_e b_e (ellipsePt a_c b_c t) = ellipsePt a_e b_e t := by
  ext i; fin_cases i <;> simp [ellipsePt_def] <;> field_simp [hac, hbc]

/-- **Ivory's Theorem** (parametric confocal ellipses). -/
theorem ivory_ellipsePt {a_c b_c a_e b_e : ℝ}
    (hconf : a_e ^ 2 - b_e ^ 2 = a_c ^ 2 - b_c ^ 2) (t₁ t₂ : ℝ) :
    dist (ellipsePt a_e b_e t₁) (ellipsePt a_c b_c t₂) =
      dist (ellipsePt a_e b_e t₂) (ellipsePt a_c b_c t₁) := by
  refine norm_sq_eq_of_eq_sq dist_nonneg dist_nonneg ?_
  rw [fin2_dist_sq_eq, fin2_dist_sq_eq]
  simp only [ellipsePt_apply_zero, ellipsePt_apply_one, sub_sq, mul_pow]
  rw [show Real.cos t₁ ^ 2 = 1 - Real.sin t₁ ^ 2 by linarith [Real.sin_sq_add_cos_sq t₁],
    show Real.cos t₂ ^ 2 = 1 - Real.sin t₂ ^ 2 by linarith [Real.sin_sq_add_cos_sq t₂],
    show a_e ^ 2 = a_c ^ 2 + b_e ^ 2 - b_c ^ 2 by linarith]; ring

private lemma axialScaling_norm_sq_of_mem {a_c b_c a_e b_e : ℝ}
    (hac : a_c ≠ 0) (hbc : b_c ≠ 0) (hconf : a_e ^ 2 - b_e ^ 2 = a_c ^ 2 - b_c ^ 2)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ confocalConicSet a_c b_c 0) :
    (a_e / a_c * p 0) ^ 2 + (b_e / b_c * p 1) ^ 2 = p 0 ^ 2 + p 1 ^ 2 + (a_e ^ 2 - a_c ^ 2) := by
  rw [mem_confocalConicSet_iff, add_zero, add_zero] at hp
  rw [mul_pow, mul_pow, div_pow, div_pow]; field_simp [hac, hbc] at hp ⊢
  rw [show b_e ^ 2 = a_e ^ 2 - a_c ^ 2 + b_c ^ 2 by linarith]
  linear_combination (a_e ^ 2 - a_c ^ 2) * hp

/-- **Ivory's Theorem** (`axialScaling` form) on `confocalConicSet a_c b_c 0`. -/
theorem ivory_axialScaling {a_c b_c a_e b_e : ℝ} (hac : a_c ≠ 0) (hbc : b_c ≠ 0)
    (hconf : a_e ^ 2 - b_e ^ 2 = a_c ^ 2 - b_c ^ 2) {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ confocalConicSet a_c b_c 0) (hp₂ : p₂ ∈ confocalConicSet a_c b_c 0) :
    dist (axialScaling a_c b_c a_e b_e p₁) p₂ = dist (axialScaling a_c b_c a_e b_e p₂) p₁ := by
  refine norm_sq_eq_of_eq_sq dist_nonneg dist_nonneg ?_
  rw [fin2_dist_sq_eq, fin2_dist_sq_eq]; simp only [axialScaling_apply_zero, axialScaling_apply_one]
  linear_combination axialScaling_norm_sq_of_mem hac hbc hconf hp₁ -
    axialScaling_norm_sq_of_mem hac hbc hconf hp₂

/-- **Elliptic-Hyperbolic Ivory Identity** (`ellipsePt` / `α_h` projection). -/
theorem ivory_focalProjection_ellipsePt {a_e b_e d : ℝ} (hae : a_e ≠ 0)
    (hd : d ^ 2 = a_e ^ 2 - b_e ^ 2) (t t' : ℝ) :
    dist (ellipsePt a_e b_e t) (axialScaling a_e b_e d 0 (ellipsePt a_e b_e t')) =
      dist (ellipsePt a_e b_e t') (axialScaling a_e b_e d 0 (ellipsePt a_e b_e t)) := by
  have hα : ∀ s : ℝ, axialScaling a_e b_e d 0 (ellipsePt a_e b_e s) = ellipsePt d 0 s := fun s ↦ by
    ext i; fin_cases i <;> simp [ellipsePt_def]; field_simp [hae]
  rw [hα t', hα t]; exact ivory_ellipsePt (by linarith) t t'

/-- **Elliptic-Hyperbolic Ivory Identity** (set form on `confocalConicSet a_e b_e 0`). -/
theorem ivory_focalProjection {a_e b_e d : ℝ} (hae : a_e ≠ 0) (hbe : b_e ≠ 0)
    (hd : d ^ 2 = a_e ^ 2 - b_e ^ 2) {P Q : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ confocalConicSet a_e b_e 0) (hQ : Q ∈ confocalConicSet a_e b_e 0) :
    dist P (axialScaling a_e b_e d 0 Q) = dist Q (axialScaling a_e b_e d 0 P) := by
  rw [dist_comm P, dist_comm Q]; exact ivory_axialScaling hae hbe (by linarith) hQ hP

/-- Graves's string length `‖P(t) - Q(u₁ t)‖ + ‖P(t) - Q(u₂ t)‖ - L_c(u₁ t, u₂ t)`. -/
noncomputable def gravesString (a_c b_c a_e b_e : ℝ) (u₁ u₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  dist (ellipsePt a_e b_e t) (ellipsePt a_c b_c (u₁ t)) +
    dist (ellipsePt a_e b_e t) (ellipsePt a_c b_c (u₂ t)) -
    ellipseArcLength a_c b_c (u₁ t) (u₂ t)

theorem gravesString_def (a_c b_c a_e b_e : ℝ) (u₁ u₂ : ℝ → ℝ) (t : ℝ) :
    gravesString a_c b_c a_e b_e u₁ u₂ t =
      dist (ellipsePt a_e b_e t) (ellipsePt a_c b_c (u₁ t)) +
        dist (ellipsePt a_e b_e t) (ellipsePt a_c b_c (u₂ t)) -
        ellipseArcLength a_c b_c (u₁ t) (u₂ t) := by rfl

private lemma ellipsePt_sub_eq_smul_ellipseTangent {a_c b_c a_e b_e t u : ℝ}
    (hac : a_c ≠ 0) (hbc : b_c ≠ 0)
    (htan : b_c * a_e * Real.cos t * Real.cos u + a_c * b_e * Real.sin t * Real.sin u =
      a_c * b_c) :
    ellipsePt a_e b_e t - ellipsePt a_c b_c u =
      ((b_e / b_c) * Real.sin t * Real.cos u - (a_e / a_c) * Real.cos t * Real.sin u) •
        ellipseTangent a_c b_c u := by
  have hu := Real.sin_sq_add_cos_sq u
  ext i; fin_cases i <;> simp [ellipsePt_def, ellipseTangent_def] <;> field_simp [hac, hbc]
  · linear_combination Real.cos u * htan - b_c * a_e * Real.cos t * hu
  · linear_combination Real.sin u * htan - a_c * b_e * Real.sin t * hu

private lemma graves_prod_pos_aux {a_c b_c a_e b_e k_e C m h : ℝ}
    (hac : 0 < a_c) (hbc : 0 < b_c) (hae : 0 < a_e) (hbe : 0 < b_e)
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e)
    (hC : 0 < C) (hC_cos : C * Real.cos h = 1)
    (hC2_id : C ^ 2 * (a_c ^ 2 / a_e ^ 2 * Real.cos m ^ 2 +
      b_c ^ 2 / b_e ^ 2 * Real.sin m ^ 2) = 1) :
    0 < (a_c * b_c * C / (a_e * b_e)) ^ 2 *
      ((a_e ^ 2 * Real.sin m ^ 2 + b_e ^ 2 * Real.cos m ^ 2) ^ 2 * Real.cos h ^ 2 -
        (a_e ^ 2 - b_e ^ 2) ^ 2 * Real.sin m ^ 2 * Real.cos m ^ 2 * Real.sin h ^ 2) := by
  have hcm : Real.cos m ^ 2 = 1 - Real.sin m ^ 2 := by linarith [Real.sin_sq_add_cos_sq m]
  have hcos_h2 : Real.cos h ^ 2 =
      a_c ^ 2 / a_e ^ 2 * Real.cos m ^ 2 + b_c ^ 2 / b_e ^ 2 * Real.sin m ^ 2 :=
    mul_left_cancel₀ (sq_pos_of_pos hC).ne'
      ((by rw [← mul_pow, hC_cos, one_pow] : C ^ 2 * Real.cos h ^ 2 = 1).trans hC2_id.symm)
  set S_m := a_e ^ 2 * Real.sin m ^ 2 + b_e ^ 2 * Real.cos m ^ 2
  set T_m := a_e ^ 4 * b_c ^ 2 * Real.sin m ^ 2 + b_e ^ 4 * a_c ^ 2 * Real.cos m ^ 2
  have hsin_val : Real.sin h ^ 2 = k_e * S_m / (a_e ^ 2 * b_e ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (sq_pos_of_pos hae).ne' (sq_pos_of_pos hbe).ne')]
    have h1 : (Real.sin h ^ 2 + (a_c ^ 2 / a_e ^ 2 * Real.cos m ^ 2 +
        b_c ^ 2 / b_e ^ 2 * Real.sin m ^ 2)) * (a_e ^ 2 * b_e ^ 2) = a_e ^ 2 * b_e ^ 2 := by
      rw [← hcos_h2, Real.sin_sq_add_cos_sq, one_mul]
    field_simp [hae.ne', hbe.ne'] at h1
    dsimp [S_m]; rw [ha, hb, hcm] at h1 ⊢; linear_combination h1
  have hfac : S_m ^ 2 * Real.cos h ^ 2 -
      (a_e ^ 2 - b_e ^ 2) ^ 2 * Real.sin m ^ 2 * Real.cos m ^ 2 * Real.sin h ^ 2 =
      S_m * T_m / (a_e ^ 2 * b_e ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (sq_pos_of_pos hae).ne' (sq_pos_of_pos hbe).ne'), hcos_h2, hsin_val]
    have hsq1 : a_c ^ 2 = a_e ^ 2 - k_e := by linarith
    have hsq2 : b_c ^ 2 = b_e ^ 2 - k_e := by linarith
    dsimp [S_m, T_m]; field_simp [hae.ne', hbe.ne']; rw [hsq1, hsq2, hcm]; ring
  have hSm := pos_of_trig_combo (sq_pos_of_pos hae) (sq_pos_of_pos hbe) m
  have hTm := pos_of_trig_combo (mul_pos (pow_pos hae 4) (sq_pos_of_pos hbc))
    (mul_pos (pow_pos hbe 4) (sq_pos_of_pos hac)) m
  rw [hfac]; positivity

private lemma graves_tangent_signs {a_c b_c a_e b_e k_e t u₁ u₂ : ℝ}
    (hac : 0 < a_c) (hbc : 0 < b_c) (hae : 0 < a_e) (hbe : 0 < b_e)
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e) (hk : 0 < k_e)
    (htan₁ : b_c * a_e * Real.cos t * Real.cos u₁ +
      a_c * b_e * Real.sin t * Real.sin u₁ = a_c * b_c)
    (htan₂ : b_c * a_e * Real.cos t * Real.cos u₂ +
      a_c * b_e * Real.sin t * Real.sin u₂ = a_c * b_c)
    (hord₁ : u₁ < t) (hord₂ : t < u₂) (hord₃ : u₂ < u₁ + 2 * Real.pi) :
    0 < (b_e / b_c) * Real.sin t * Real.cos u₁ - (a_e / a_c) * Real.cos t * Real.sin u₁ ∧
      (b_e / b_c) * Real.sin t * Real.cos u₂ - (a_e / a_c) * Real.cos t * Real.sin u₂ < 0 ∧
      ⟪ellipseTangent a_c b_c u₁, ellipseTangent a_e b_e t⟫_ℝ =
        ‖ellipseTangent a_c b_c u₁‖ * ‖ellipseTangent a_c b_c t‖ ∧
      ⟪ellipseTangent a_c b_c u₂, ellipseTangent a_e b_e t⟫_ℝ =
        ‖ellipseTangent a_c b_c u₂‖ * ‖ellipseTangent a_c b_c t‖ := by
  set X := (a_e / a_c) * Real.cos t; set Y := (b_e / b_c) * Real.sin t
  have hX : ∀ u, b_c * a_e * Real.cos t * Real.cos u + a_c * b_e * Real.sin t * Real.sin u =
      a_c * b_c → X * Real.cos u + Y * Real.sin u = 1 := fun u hu ↦ by
    dsimp [X, Y]; field_simp [hac.ne', hbc.ne']; linarith
  have hX₁ := hX u₁ htan₁; have hX₂ := hX u₂ htan₂
  set m := (u₁ + u₂) / 2; set h := (u₂ - u₁) / 2
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh_lt : h < Real.pi := by dsimp [h]; linarith
  have hsin_h : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh_pos hh_lt
  have hu₁_eq : u₁ = m - h := by dsimp [m, h]; ring
  have hu₂_eq : u₂ = m + h := by dsimp [m, h]; ring
  have h1 := hX₁; rw [hu₁_eq, Real.cos_sub, Real.sin_sub] at h1
  have h2 := hX₂; rw [hu₂_eq, Real.cos_add, Real.sin_add] at h2
  have horth : -X * Real.sin m + Y * Real.cos m = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      2 * (-X * Real.sin m + Y * Real.cos m) * Real.sin h = 0)).resolve_right
      hsin_h.ne')).resolve_left (by norm_num)
  set C := X * Real.cos m + Y * Real.sin m
  have hC_cos : C * Real.cos h = 1 := by dsimp [C]; linarith
  have hm := Real.sin_sq_add_cos_sq m
  have hX_eq : X = C * Real.cos m := by dsimp [C]; linear_combination -Real.sin m * horth - X * hm
  have hY_eq : Y = C * Real.sin m := by dsimp [C]; linear_combination Real.cos m * horth - Y * hm
  have hgt : 1 < X * Real.cos t + Y * Real.sin t := by
    have ha_lt : a_c < a_e := by nlinarith only [hac, hae, ha, hk]
    have hb_lt : b_c < b_e := by nlinarith only [hbc, hbe, hb, hk]
    have hpos := pos_of_trig_combo (sub_pos.mpr ((one_lt_div hbc).mpr hb_lt))
      (sub_pos.mpr ((one_lt_div hac).mpr ha_lt)) t
    dsimp [X, Y]
    rw [show a_e / a_c * Real.cos t * Real.cos t + b_e / b_c * Real.sin t * Real.sin t =
        (b_e / b_c - 1) * Real.sin t ^ 2 + (a_e / a_c - 1) * Real.cos t ^ 2 +
          (Real.sin t ^ 2 + Real.cos t ^ 2) by ring, Real.sin_sq_add_cos_sq]; linarith
  have hC_cosm : 1 < C * Real.cos |t - m| := by
    rw [Real.cos_abs, Real.cos_sub]; rw [hX_eq, hY_eq] at hgt; linarith
  have htm_lt : |t - m| < h := by rw [abs_sub_lt_iff]; dsimp [m, h]; constructor <;> linarith
  have hcos_lt := Real.strictAntiOn_cos ⟨abs_nonneg _, htm_lt.le.trans hh_lt.le⟩
    ⟨hh_pos.le, hh_lt.le⟩ htm_lt
  have hC_pos : 0 < C := by
    by_contra hC; push Not at hC; linarith [mul_le_mul_of_nonpos_left hcos_lt.le hC, hC_cos]
  have hlam_id : ∀ u s : ℝ, u = m + s →
      C * Real.sin m * Real.cos u - C * Real.cos m * Real.sin u = -C * Real.sin s := fun u s hu ↦ by
    rw [hu, Real.cos_add, Real.sin_add]; linear_combination -(C * Real.sin s) * hm
  have hlam₁ : 0 < Y * Real.cos u₁ - X * Real.sin u₁ := by
    rw [hX_eq, hY_eq, hlam_id u₁ (-h) (by rw [hu₁_eq]; ring), Real.sin_neg]
    simpa using mul_pos hC_pos hsin_h
  have hlam₂ : Y * Real.cos u₂ - X * Real.sin u₂ < 0 := by
    rw [hX_eq, hY_eq, hlam_id u₂ h hu₂_eq]; linarith [mul_pos hC_pos hsin_h]
  have hdot_sq : ∀ u : ℝ,
      b_c * a_e * Real.cos t * Real.cos u + a_c * b_e * Real.sin t * Real.sin u = a_c * b_c →
      ⟪ellipseTangent a_c b_c u, ellipseTangent a_e b_e t⟫_ℝ ^ 2 =
        ‖ellipseTangent a_c b_c u‖ ^ 2 * ‖ellipseTangent a_c b_c t‖ ^ 2 := fun u hu ↦ by
    have hlag := planarCross_sq_add_inner_sq (ellipseTangent a_c b_c u) (ellipseTangent a_e b_e t)
    have hsq_tan := congrArg (· ^ 2) hu
    rw [add_sq, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, ha, hb,
      Real.cos_sq' t, Real.cos_sq' u] at hsq_tan
    have hcross_sq : planarCross (ellipseTangent a_c b_c u) (ellipseTangent a_e b_e t) ^ 2 =
        k_e * ‖ellipseTangent a_c b_c u‖ ^ 2 := by
      rw [planarCross_def, ellipseTangent_apply_zero, ellipseTangent_apply_one,
        ellipseTangent_apply_zero, ellipseTangent_apply_one, norm_sq_ellipseTangent, sub_sq]
      simp only [mul_pow, neg_mul, neg_sq]; rw [ha, hb, Real.cos_sq' t, Real.cos_sq' u]
      linear_combination -hsq_tan
    rw [norm_sq_ellipseTangent_confocal ha hb t] at hlag; linarith
  have hcos_t_eq : Real.cos t = (a_c / a_e) * C * Real.cos m := by
    have := hX_eq; dsimp [X] at this; field_simp [hac.ne', hae.ne'] at this ⊢; linarith
  have hsin_t_eq : Real.sin t = (b_c / b_e) * C * Real.sin m := by
    have := hY_eq; dsimp [Y] at this; field_simp [hbc.ne', hbe.ne'] at this ⊢; linarith
  set P := a_c * a_e * (b_c / b_e * C * Real.sin m) * Real.sin m * Real.cos h +
    b_c * b_e * (a_c / a_e * C * Real.cos m) * Real.cos m * Real.cos h
  set Q := a_c * a_e * (b_c / b_e * C * Real.sin m) * Real.cos m * Real.sin h -
    b_c * b_e * (a_c / a_e * C * Real.cos m) * Real.sin m * Real.sin h
  set x₁ := ⟪ellipseTangent a_c b_c u₁, ellipseTangent a_e b_e t⟫_ℝ
  set x₂ := ⟪ellipseTangent a_c b_c u₂, ellipseTangent a_e b_e t⟫_ℝ
  have hinner_val : ∀ u, ⟪ellipseTangent a_c b_c u, ellipseTangent a_e b_e t⟫_ℝ =
      a_c * a_e * Real.sin t * Real.sin u + b_c * b_e * Real.cos t * Real.cos u := fun u ↦ by
    rw [fin2_inner_eq, ellipseTangent_apply_zero, ellipseTangent_apply_one,
      ellipseTangent_apply_zero, ellipseTangent_apply_one]; ring
  have hx₁ : x₁ = P - Q := by
    dsimp [x₁, P, Q]
    rw [hinner_val, hcos_t_eq, hsin_t_eq, hu₁_eq, Real.sin_sub, Real.cos_sub]; ring
  have hx₂ : x₂ = P + Q := by
    dsimp [x₂, P, Q]
    rw [hinner_val, hcos_t_eq, hsin_t_eq, hu₂_eq, Real.sin_add, Real.cos_add]; ring
  have hsum_pos : 0 < x₁ + x₂ := by
    rw [hx₁, hx₂, show (P - Q) + (P + Q) = 2 * a_c * b_c * (C * Real.cos h) *
        ((a_e / b_e) * Real.sin m ^ 2 + (b_e / a_e) * Real.cos m ^ 2) by
      dsimp [P]; field_simp [hae.ne', hbe.ne']; ring, hC_cos, mul_one]
    have hsm := pos_of_trig_combo (div_pos hae hbe) (div_pos hbe hae) m; positivity
  have hC2_id : C ^ 2 * (a_c ^ 2 / a_e ^ 2 * Real.cos m ^ 2 + b_c ^ 2 / b_e ^ 2 * Real.sin m ^ 2) =
      1 := by
    have h1 : (a_c / a_e * X) ^ 2 + (b_c / b_e * Y) ^ 2 = 1 := by
      dsimp [X, Y]; field_simp [hac.ne', hbc.ne', hae.ne', hbe.ne']; rw [Real.cos_sq_add_sin_sq]
    rw [hX_eq, hY_eq] at h1; linear_combination h1
  have hprod_pos : 0 < x₁ * x₂ := by
    rw [hx₁, hx₂, show (P - Q) * (P + Q) = (a_c * b_c * C / (a_e * b_e)) ^ 2 *
        ((a_e ^ 2 * Real.sin m ^ 2 + b_e ^ 2 * Real.cos m ^ 2) ^ 2 * Real.cos h ^ 2 -
          (a_e ^ 2 - b_e ^ 2) ^ 2 * Real.sin m ^ 2 * Real.cos m ^ 2 * Real.sin h ^ 2) by
      dsimp [P, Q]; field_simp [hae.ne', hbe.ne']; ring]
    exact graves_prod_pos_aux hac hbc hae hbe ha hb hC_pos hC_cos hC2_id
  exact ⟨hlam₁, hlam₂,
    norm_sq_eq_of_eq_sq (by nlinarith only [hsum_pos, hprod_pos])
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by rw [mul_pow]; exact hdot_sq u₁ htan₁),
    norm_sq_eq_of_eq_sq (by nlinarith only [hsum_pos, hprod_pos])
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by rw [mul_pow]; exact hdot_sq u₂ htan₂)⟩

/-- **Graves's Theorem** (pointwise derivative): if `u₁` and `u₂` are differentiable at `t`,
satisfy `b_c a_e cos t cos u + a_c b_e sin t sin u = a_c b_c` at `u₁ t` and `u₂ t`, and satisfy
`u₁ t < t < u₂ t < u₁ t + 2π`, then `gravesString` has derivative `0` at `t`. -/
theorem hasDerivAt_gravesString {a_c b_c a_e b_e k_e t u₁' u₂' : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hac : 0 < a_c) (hbc : 0 < b_c) (hae : 0 < a_e) (hbe : 0 < b_e)
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e) (hk : 0 < k_e)
    (hu₁ : HasDerivAt u₁ u₁' t) (hu₂ : HasDerivAt u₂ u₂' t)
    (htan₁ : b_c * a_e * Real.cos t * Real.cos (u₁ t) +
      a_c * b_e * Real.sin t * Real.sin (u₁ t) = a_c * b_c)
    (htan₂ : b_c * a_e * Real.cos t * Real.cos (u₂ t) +
      a_c * b_e * Real.sin t * Real.sin (u₂ t) = a_c * b_c)
    (hord₁ : u₁ t < t) (hord₂ : t < u₂ t) (hord₃ : u₂ t < u₁ t + 2 * Real.pi) :
    HasDerivAt (gravesString a_c b_c a_e b_e u₁ u₂) 0 t := by
  obtain ⟨hlam₁, hlam₂, hdot₁, hdot₂⟩ :=
    graves_tangent_signs hac hbc hae hbe ha hb hk htan₁ htan₂ hord₁ hord₂ hord₃
  set lam₁ := (b_e / b_c) * Real.sin t * Real.cos (u₁ t) -
    (a_e / a_c) * Real.cos t * Real.sin (u₁ t)
  set lam₂ := (b_e / b_c) * Real.sin t * Real.cos (u₂ t) -
    (a_e / a_c) * Real.cos t * Real.sin (u₂ t)
  have htc_pos : ∀ s, 0 < ‖ellipseTangent a_c b_c s‖ :=
    fun s ↦ norm_ellipseTangent_pos hac.ne' hbc.ne' s
  have hderiv_seg : ∀ (u : ℝ → ℝ) (u' : ℝ),
      b_c * a_e * Real.cos t * Real.cos (u t) +
        a_c * b_e * Real.sin t * Real.sin (u t) = a_c * b_c →
      ((b_e / b_c) * Real.sin t * Real.cos (u t) -
        (a_e / a_c) * Real.cos t * Real.sin (u t)) ≠ 0 →
      HasDerivAt u u' t →
      HasDerivAt (fun s ↦ dist (ellipsePt a_e b_e s) (ellipsePt a_c b_c (u s)))
        ⟪(1 / ‖ellipsePt a_e b_e t - ellipsePt a_c b_c (u t)‖) •
          (ellipsePt a_e b_e t - ellipsePt a_c b_c (u t)),
          ellipseTangent a_e b_e t - u' • ellipseTangent a_c b_c (u t)⟫_ℝ t :=
    fun u u' htan hlam_ne hu ↦ by
      have hd_ne : ellipsePt a_e b_e t - ellipsePt a_c b_c (u t) ≠ 0 := by
        rw [ellipsePt_sub_eq_smul_ellipseTangent hac.ne' hbc.ne' htan]
        exact smul_ne_zero hlam_ne (norm_ne_zero_iff.mp (htc_pos (u t)).ne')
      have hQ : HasDerivAt (fun s ↦ ellipsePt a_c b_c (u s))
          (u' • ellipseTangent a_c b_c (u t)) t := by
        simpa [Function.comp_def] using (hasDerivAt_ellipsePt a_c b_c (u t)).scomp t hu
      have hdiff : HasDerivAt (fun s ↦ ellipsePt a_e b_e s - ellipsePt a_c b_c (u s))
          (ellipseTangent a_e b_e t - u' • ellipseTangent a_c b_c (u t)) t :=
        (hasDerivAt_ellipsePt a_e b_e t).sub hQ
      simpa only [Function.comp_def, dist_eq_norm, innerSL_apply_apply] using
        (hasFDerivAt_norm_of_ne_zero hd_ne).comp_hasDerivAt t hdiff
  have hcont_tc : Continuous (fun s ↦ ‖ellipseTangent a_c b_c s‖) := by
    rw [show (fun s ↦ ‖ellipseTangent a_c b_c s‖) =
        fun s ↦ Real.sqrt (a_c ^ 2 * Real.sin s ^ 2 + b_c ^ 2 * Real.cos s ^ 2) by
      ext s; rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_ellipseTangent]]
    fun_prop
  have harc_right : ∀ (u : ℝ → ℝ) (u' : ℝ), HasDerivAt u u' t →
      HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..u s, ‖ellipseTangent a_c b_c x‖)
        (‖ellipseTangent a_c b_c (u t)‖ * u') t := fun u u' hu ↦
    (intervalIntegral.integral_hasDerivAt_right (hcont_tc.intervalIntegrable 0 (u t))
      (hcont_tc.stronglyMeasurableAtFilter volume (nhds (u t))) hcont_tc.continuousAt).comp t hu
  have harc : HasDerivAt (fun s ↦ ellipseArcLength a_c b_c (u₁ s) (u₂ s))
      (‖ellipseTangent a_c b_c (u₂ t)‖ * u₂' - ‖ellipseTangent a_c b_c (u₁ t)‖ * u₁') t := by
    rw [show (fun s ↦ ellipseArcLength a_c b_c (u₁ s) (u₂ s)) = fun s ↦
        (∫ x in (0 : ℝ)..u₂ s, ‖ellipseTangent a_c b_c x‖) -
          (∫ x in (0 : ℝ)..u₁ s, ‖ellipseTangent a_c b_c x‖) by
      ext s; rw [ellipseArcLength_def]
      linarith [intervalIntegral.integral_interval_sub_left
        (hcont_tc.intervalIntegrable (μ := volume) 0 (u₂ s))
        (hcont_tc.intervalIntegrable (μ := volume) 0 (u₁ s))]]
    exact (harc_right u₂ u₂' hu₂).sub (harc_right u₁ u₁' hu₁)
  have hunit : ∀ u lam : ℝ, lam ≠ 0 →
      ellipsePt a_e b_e t - ellipsePt a_c b_c u = lam • ellipseTangent a_c b_c u →
      (1 / ‖ellipsePt a_e b_e t - ellipsePt a_c b_c u‖) •
          (ellipsePt a_e b_e t - ellipsePt a_c b_c u) =
        (lam / |lam| / ‖ellipseTangent a_c b_c u‖) • ellipseTangent a_c b_c u :=
    fun u lam hlam hv ↦ by
      rw [hv, norm_smul, Real.norm_eq_abs, smul_smul]; congr 1
      field_simp [hlam, abs_ne_zero.mpr hlam, (htc_pos u).ne']
  have hunit₁ := hunit (u₁ t) lam₁ hlam₁.ne'
    (ellipsePt_sub_eq_smul_ellipseTangent hac.ne' hbc.ne' htan₁)
  have hunit₂ := hunit (u₂ t) lam₂ hlam₂.ne
    (ellipsePt_sub_eq_smul_ellipseTangent hac.ne' hbc.ne' htan₂)
  rw [abs_of_pos hlam₁, div_self hlam₁.ne'] at hunit₁
  rw [abs_of_neg hlam₂, show lam₂ / -lam₂ = -1 by field_simp [hlam₂.ne]] at hunit₂
  refine (((hderiv_seg u₁ u₁' htan₁ hlam₁.ne' hu₁).add
    (hderiv_seg u₂ u₂' htan₂ hlam₂.ne hu₂)).sub harc).congr_deriv ?_
  rw [hunit₁, hunit₂, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hdot₁, hdot₂]
  field_simp [(htc_pos (u₁ t)).ne', (htc_pos (u₂ t)).ne']; ring

/-- **Graves's Theorem** (global constancy): if `u₁` and `u₂` are `C¹` on `ℝ` satisfying the
tangency equation and opposite-side ordering `u₁ t < t < u₂ t < u₁ t + 2π` for all `t`, then
`gravesString a_c b_c a_e b_e u₁ u₂` is constant on `ℝ`. -/
theorem gravesString_const {a_c b_c a_e b_e k_e : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hac : 0 < a_c) (hbc : 0 < b_c) (hae : 0 < a_e) (hbe : 0 < b_e)
    (ha : a_e ^ 2 = a_c ^ 2 + k_e) (hb : b_e ^ 2 = b_c ^ 2 + k_e) (hk : 0 < k_e)
    (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂)
    (htan₁ : ∀ t, b_c * a_e * Real.cos t * Real.cos (u₁ t) +
      a_c * b_e * Real.sin t * Real.sin (u₁ t) = a_c * b_c)
    (htan₂ : ∀ t, b_c * a_e * Real.cos t * Real.cos (u₂ t) +
      a_c * b_e * Real.sin t * Real.sin (u₂ t) = a_c * b_c)
    (hord₁ : ∀ t, u₁ t < t) (hord₂ : ∀ t, t < u₂ t)
    (hord₃ : ∀ t, u₂ t < u₁ t + 2 * Real.pi) (t₁ t₂ : ℝ) :
    gravesString a_c b_c a_e b_e u₁ u₂ t₁ = gravesString a_c b_c a_e b_e u₁ u₂ t₂ := by
  have hd : ∀ t, HasDerivAt (gravesString a_c b_c a_e b_e u₁ u₂) 0 t := fun t ↦
    hasDerivAt_gravesString hac hbc hae hbe ha hb hk (hu₁.differentiable one_ne_zero t).hasDerivAt
      (hu₂.differentiable one_ne_zero t).hasDerivAt (htan₁ t) (htan₂ t)
      (hord₁ t) (hord₂ t) (hord₃ t)
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₂

end IvoryAndGraves

/-! ### Section 4: Concrete Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- Non-vacuity witness for `a_c = 4, b_c = 3, k_e = 5` at `p = (3, 2 √2)`. -/
private theorem confocal_witness_4_3_5 :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[3, 2 * Real.sqrt 2]
    ellipticCoordE 4 3 p = 5 ∧ ellipticCoordH 4 3 p = -13 ∧
      -((4 : ℝ) ^ 2) < -13 ∧ (-13 : ℝ) < -(3 ^ 2) ∧ -(3 ^ 2) < (5 : ℝ) ∧
      p ∈ confocalConicSet 4 3 5 ∧ p ∈ confocalConicSet 4 3 (-13) ∧
      IsOnConic (confocalPointMatrix 4 3 5) (affineToProj p) ∧
      confocalNormal 4 3 5 p ≠ 0 ∧ confocalNormal 4 3 (-13) p ≠ 0 ∧
      dist p (confocalFoci 4 3).1 + dist p (confocalFoci 4 3).2 = 2 * Real.sqrt (4 ^ 2 + 5) ∧
      |dist p (confocalFoci 4 3).2 - dist p (confocalFoci 4 3).1| =
        2 * Real.sqrt (4 ^ 2 + (-13)) ∧
      ⟪confocalNormal 4 3 5 p, confocalNormal 4 3 (-13) p⟫_ℝ = 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ confocalConicSet 4 3 5 ∧
      (!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) ∉ confocalConicSet 4 3 5 ∧
      (!₂[5, 0] : EuclideanSpace ℝ (Fin 2)) ∉ confocalConicSet 4 3 5 := by
  intro p
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : p 0 ^ 2 = 9 := by simp only [p, Matrix.cons_val_zero]; norm_num
  have h1 : p 1 ^ 2 = 8 := by
    simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [mul_pow, hsq2]; norm_num
  have hnorm : ‖p‖ ^ 2 = 17 := by rw [fin2_norm_sq_eq, h0, h1]; norm_num
  have hdisc : confocalDiscriminant 4 3 p = 18 ^ 2 := by
    rw [confocalDiscriminant_eq, hnorm, h1]; norm_num
  have he : ellipticCoordE 4 3 p = 5 := by
    rw [ellipticCoordE_def, hnorm, hdisc, Real.sqrt_sq (by norm_num)]; norm_num
  have hh : ellipticCoordH 4 3 p = -13 := by
    rw [ellipticCoordH_def, hnorm, hdisc, Real.sqrt_sq (by norm_num)]; norm_num
  have hE : p ∈ confocalConicSet 4 3 5 := by rw [mem_confocalConicSet_iff, h0, h1]; norm_num
  have hH : p ∈ confocalConicSet 4 3 (-13) := by rw [mem_confocalConicSet_iff, h0, h1]; norm_num
  refine ⟨he, hh, by norm_num, by norm_num, by norm_num, hE, hH,
    isOnConic_confocalPointMatrix_affineToProj_iff.mpr hE, confocalNormal_ne_zero hE,
    confocalNormal_ne_zero hH, dist_add_confocalFoci (by norm_num) (by norm_num) hE,
    abs_dist_sub_confocalFoci (by norm_num) (by norm_num) hH, ?_,
    by simp [mem_confocalConicSet_iff], by simp [mem_confocalConicSet_iff]; norm_num,
    by simp [mem_confocalConicSet_iff]; norm_num⟩
  simpa [he, hh] using inner_confocalNormal_ellipticCoordE_ellipticCoordH (a := 4) (b := 3)
    (p := p) (by norm_num) (by norm_num) (by norm_num [p]) (by dsimp [p]; positivity)

/-- Rational elliptic-coordinate witness for `a_c = 4, b_c = 3` at `p = (4, 3)`. -/
private theorem confocal_witness_4_3_rat :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[4, 3]
    ellipticCoordE 4 3 p = 12 ∧ ellipticCoordH 4 3 p = -12 ∧
      p ∈ confocalConicSet 4 3 12 ∧ p ∈ confocalConicSet 4 3 (-12) ∧
      ⟪confocalNormal 4 3 12 p, confocalNormal 4 3 (-12) p⟫_ℝ = 0 := by
  intro p
  have hnorm : ‖p‖ ^ 2 = 25 := by rw [fin2_norm_sq_eq]; norm_num [p]
  have hdisc : confocalDiscriminant 4 3 p = 24 ^ 2 := by
    rw [confocalDiscriminant_eq, hnorm]; norm_num [p]
  have he : ellipticCoordE 4 3 p = 12 := by
    rw [ellipticCoordE_def, hnorm, hdisc, Real.sqrt_sq (by norm_num)]; norm_num
  have hh : ellipticCoordH 4 3 p = -12 := by
    rw [ellipticCoordH_def, hnorm, hdisc, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨he, hh, by simp [mem_confocalConicSet_iff, p]; norm_num,
    by simp [mem_confocalConicSet_iff, p]; norm_num, ?_⟩
  simpa [he, hh] using inner_confocalNormal_ellipticCoordE_ellipticCoordH (a := 4) (b := 3)
    (p := p) (by norm_num) (by norm_num) (by norm_num [p]) (by norm_num [p])

/-- Negative witnesses for non-confocal Ivory and dual-conic non-tangency. -/
private theorem confocal_negative_witnesses :
    dist (ellipsePt 6 4 0) (ellipsePt 4 3 (Real.pi / 2)) ≠
        dist (ellipsePt 6 4 (Real.pi / 2)) (ellipsePt 4 3 0) ∧
      ¬ IsOnConic (confocalDualMatrix 4 3 0) ![0, 1, 0] := by
  refine ⟨fun h ↦ ?_, by rw [isOnConic_confocalDualMatrix_iff]; norm_num⟩
  have hsq := congrArg (· ^ 2) h; rw [fin2_dist_sq_eq, fin2_dist_sq_eq] at hsq
  simp only [ellipsePt_apply_zero, ellipsePt_apply_one, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at hsq; norm_num at hsq

/-- Concrete `C¹` witness for Graves's Theorem on concentric circles `1, 2`. -/
private theorem gravesString_circle_witness (t : ℝ) :
    HasDerivAt (gravesString 1 1 2 2 (fun s ↦ s - Real.pi / 3) (fun s ↦ s + Real.pi / 3)) 0 t ∧
      gravesString 1 1 2 2 (fun s ↦ s - Real.pi / 3) (fun s ↦ s + Real.pi / 3) t =
        gravesString 1 1 2 2 (fun s ↦ s - Real.pi / 3) (fun s ↦ s + Real.pi / 3) 0 := by
  have hu₁ : ContDiff ℝ 1 (fun s ↦ s - Real.pi / 3) := contDiff_id.sub contDiff_const
  have hu₂ : ContDiff ℝ 1 (fun s ↦ s + Real.pi / 3) := contDiff_id.add contDiff_const
  have htan : ∀ d s : ℝ, Real.cos d = 1 / 2 → (1 : ℝ) * 2 * Real.cos s * Real.cos (s + d) +
      1 * 2 * Real.sin s * Real.sin (s + d) = 1 * 1 := fun d s hd ↦ by
    have h := (Real.cos_sub s (s + d)).symm
    rw [show s - (s + d) = -d by ring, Real.cos_neg, hd] at h; linear_combination 2 * h
  have htan₁ : ∀ s, (1 : ℝ) * 2 * Real.cos s * Real.cos (s - Real.pi / 3) +
      1 * 2 * Real.sin s * Real.sin (s - Real.pi / 3) = 1 * 1 := fun s ↦ by
    rw [sub_eq_add_neg]; exact htan _ s (by simp [Real.cos_pi_div_three])
  have htan₂ : ∀ s, _ := fun s ↦ htan _ s Real.cos_pi_div_three
  have hpi := Real.pi_pos
  exact ⟨hasDerivAt_gravesString (k_e := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ((hasDerivAt_id t).sub_const _)
      ((hasDerivAt_id t).add_const _) (htan₁ t) (htan₂ t) (by linarith) (by linarith) (by linarith),
    gravesString_const (k_e := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hu₁ hu₂ htan₁ htan₂
      (fun s ↦ by linarith) (fun s ↦ by linarith) (fun s ↦ by linarith) t 0⟩

/-- Concrete chord-pole and Hessian signed-distance witness for `a_c = 4, b_c = 3, k_e = 5`. -/
private theorem chordPole_hessian_witness :
    hessianSignedDist (ellipseTangentLine 4 3 0) 0 *
        hessianSignedDist (ellipseTangentLine 4 3 0)
          (chordPole 4 3 (Real.sqrt 21) (Real.sqrt 14) 0) = -5 ∧
      ⟪(!₂[4, 2] : EuclideanSpace ℝ (Fin 2)) - !₂[4, -3],
        chordPole 4 3 (Real.sqrt 21) (Real.sqrt 14) 0 - ellipsePt 4 3 0⟫_ℝ = 0 := by
  have ha : Real.sqrt 21 ^ 2 = (4 : ℝ) ^ 2 + 5 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hb : Real.sqrt 14 ^ 2 = (3 : ℝ) ^ 2 + 5 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨hessianSignedDist_mul_chordPole ha hb (by norm_num) (by norm_num) 0,
    inner_sub_chordPole_sub_ellipsePt_eq_zero ha hb (by norm_num) (by norm_num) ?_ ?_⟩ <;>
    (simp [ellipseTangentLine_def, affineToProj_def]; norm_num)

end Witnesses

end PaperLib.EuclideanGeometry
