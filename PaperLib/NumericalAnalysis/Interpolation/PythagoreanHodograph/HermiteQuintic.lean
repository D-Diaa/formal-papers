module

public import PaperLib.NumericalAnalysis.Interpolation.PythagoreanHodograph.AsymptoticExpansion
public import PaperLib.NumericalAnalysis.Interpolation.PythagoreanHodograph.Bezier
public import PaperLib.NumericalAnalysis.Interpolation.PythagoreanHodograph.QuaternionSolver

import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Spatial Pythagorean-Hodograph Quintic Curves, Subdivision, and Hermite Interpolation

This module develops spatial Pythagorean-hodograph (PH) quintic Bézier curves in
`EuclideanSpace ℝ (Fin 3)` via quadratic quaternion pre-images in `ℍ[ℝ]` (`Quaternion ℝ`),
midpoint de Casteljau pre-image subdivision, Farouki's general $C^1$ Hermite PH quintic
interpolation scheme, and the Farouki–Giannelli–Manni–Sestini (2008) Cubic-Cubic (CC) criterion
with global axis alignment and cubic degree reduction.

## Main declarations

* `PaperLib.NumericalAnalysis.phQuinticControlPoints`,
  `PaperLib.NumericalAnalysis.phQuinticControlPointsBack`,
  `PaperLib.NumericalAnalysis.phQuinticCurve`: forward/backward PH quintics and equivariance.
* `PaperLib.NumericalAnalysis.phCubicControlPoints`,
  `PaperLib.NumericalAnalysis.degreeElevate_phCubicControlPoints`,
  `PaperLib.NumericalAnalysis.phQuinticSubdivideLeftPreimage`,
  `PaperLib.NumericalAnalysis.phQuinticSubdivideRightPreimage`,
  `PaperLib.NumericalAnalysis.phQuinticCurve_subdivideLeft`,
  `PaperLib.NumericalAnalysis.phQuinticCurve_subdivideRight`: cubic elevation and midpoint
  subdivision.
* `PaperLib.NumericalAnalysis.hermitePHQuinticRhs`,
  `PaperLib.NumericalAnalysis.hermitePHQuinticPreimage`,
  `PaperLib.NumericalAnalysis.hermitePHQuinticPreimage_interpolates`: general $C^1$ Hermite PH
  quintics.
* `PaperLib.NumericalAnalysis.alignToE₀`,
  `PaperLib.NumericalAnalysis.quatSymProdVec_mul_quatExpI_split`,
  `PaperLib.NumericalAnalysis.ccCoplanarityCoeffs`, `PaperLib.NumericalAnalysis.ccDelta`,
  `PaperLib.NumericalAnalysis.ccThetaZero`, `PaperLib.NumericalAnalysis.ccThetaTwo`,
  `PaperLib.NumericalAnalysis.ccPHQuinticPreimage`, `PaperLib.NumericalAnalysis.ccPHQuinticGlobal`,
  `PaperLib.NumericalAnalysis.ccDelta_coplanar`, `PaperLib.NumericalAnalysis.ccDelta_inner_nonneg`,
  `PaperLib.NumericalAnalysis.re_ccPHQuinticPreimage_zero_add_two`,
  `PaperLib.NumericalAnalysis.ccPHQuinticGlobal_interpolates`,
  `PaperLib.NumericalAnalysis.ccPHQuintic_eq_phCubic_of_cubicData`: axis alignment and CC criterion.

## References

* R. T. Farouki, *Pythagorean-Hodograph Curves: Algebra and Geometry Inseparable*,
  Springer-Verlag, Berlin, 2008. DOI: `10.1007/978-3-540-73398-0`.
* R. T. Farouki and T. Sakkalis, *Pythagorean-hodograph space curves*,
  Adv. Comput. Math. 2 (1994), 41–66. DOI: `10.1007/bf02519035`.
* R. T. Farouki and C. A. Neff, *Hermite interpolation by Pythagorean hodograph quintics*,
  Math. Comp. 64 (1995), 1589–1609. DOI: `10.1090/s0025-5718-1995-1308452-6`.
* R. T. Farouki, C. Giannelli, C. Manni, and A. Sestini, *Identification of spatial PH quintic
  Hermite interpolants with near-optimal shape measures*, Comput. Aided Geom. Design 25 (2008),
  274–297. DOI: `10.1016/j.cagd.2007.09.007`.
-/

public section

open scoped Quaternion RealInnerProductSpace Matrix

namespace PaperLib.NumericalAnalysis

open _root_.NumericalAnalysis

/-! ### 1. PH Quintic Control Points and Curves (Forward and Backward) -/

section QuinticControlPoints

/-- Forward control polygon `Fin 6 → EuclideanSpace ℝ (Fin 3)` of a spatial PH quintic Bézier
curve with initial point `p₀` and quadratic quaternion pre-image `A : Fin 3 → ℍ[ℝ]`. -/
noncomputable def phQuinticControlPoints (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) :
    Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  let q1 := p₀ + (1 / 5 : ℝ) • quatQuadVec (A 0)
  let q2 := q1 + (1 / 10 : ℝ) • quatSymProdVec (A 0) (A 1)
  let q3 := q2 + (1 / 30 : ℝ) • (quatSymProdVec (A 0) (A 2) + (4 : ℝ) • quatQuadVec (A 1))
  let q4 := q3 + (1 / 10 : ℝ) • quatSymProdVec (A 1) (A 2)
  ![p₀, q1, q2, q3, q4, q4 + (1 / 5 : ℝ) • quatQuadVec (A 2)]
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.phQuinticControlPoints`. -/
theorem phQuinticControlPoints_def (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) :
    phQuinticControlPoints p₀ A = let q1 := p₀ + (1 / 5 : ℝ) • quatQuadVec (A 0)
      let q2 := q1 + (1 / 10 : ℝ) • quatSymProdVec (A 0) (A 1)
      let q3 := q2 + (1 / 30 : ℝ) • (quatSymProdVec (A 0) (A 2) + (4 : ℝ) • quatQuadVec (A 1))
      let q4 := q3 + (1 / 10 : ℝ) • quatSymProdVec (A 1) (A 2)
      ![p₀, q1, q2, q3, q4, q4 + (1 / 5 : ℝ) • quatQuadVec (A 2)] := by rfl
@[simp, grind =] theorem phQuinticControlPoints_zero (p₀ : EuclideanSpace ℝ (Fin 3))
    (A : Fin 3 → ℍ[ℝ]) : phQuinticControlPoints p₀ A 0 = p₀ := by rfl
@[simp, grind =] theorem phQuinticControlPoints_one (p₀ : EuclideanSpace ℝ (Fin 3))
    (A : Fin 3 → ℍ[ℝ]) :
    phQuinticControlPoints p₀ A 1 = p₀ + (1 / 5 : ℝ) • quatQuadVec (A 0) := by rfl
@[simp, grind =] theorem phQuinticControlPoints_two (p₀ : EuclideanSpace ℝ (Fin 3))
    (A : Fin 3 → ℍ[ℝ]) : phQuinticControlPoints p₀ A 2 =
      phQuinticControlPoints p₀ A 1 + (1 / 10 : ℝ) • quatSymProdVec (A 0) (A 1) := by rfl
@[simp, grind =] theorem phQuinticControlPoints_three (p₀ : EuclideanSpace ℝ (Fin 3))
    (A : Fin 3 → ℍ[ℝ]) : phQuinticControlPoints p₀ A 3 = phQuinticControlPoints p₀ A 2 +
      (1 / 30 : ℝ) • (quatSymProdVec (A 0) (A 2) + (4 : ℝ) • quatQuadVec (A 1)) := by rfl
@[simp, grind =] theorem phQuinticControlPoints_four (p₀ : EuclideanSpace ℝ (Fin 3))
    (A : Fin 3 → ℍ[ℝ]) : phQuinticControlPoints p₀ A 4 =
      phQuinticControlPoints p₀ A 3 + (1 / 10 : ℝ) • quatSymProdVec (A 1) (A 2) := by rfl
@[simp, grind =] theorem phQuinticControlPoints_five (p₀ : EuclideanSpace ℝ (Fin 3))
    (A : Fin 3 → ℍ[ℝ]) : phQuinticControlPoints p₀ A 5 =
      phQuinticControlPoints p₀ A 4 + (1 / 5 : ℝ) • quatQuadVec (A 2) := by rfl

/-- Backward control polygon `Fin 6 → EuclideanSpace ℝ (Fin 3)` of a spatial PH quintic Bézier
curve anchored at endpoint `p₁` with quadratic quaternion pre-image `B : Fin 3 → ℍ[ℝ]`. -/
noncomputable def phQuinticControlPointsBack (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  let q4 := p₁ - (1 / 5 : ℝ) • quatQuadVec (B 2)
  let q3 := q4 - (1 / 10 : ℝ) • quatSymProdVec (B 1) (B 2)
  let q2 := q3 - (1 / 30 : ℝ) • (quatSymProdVec (B 0) (B 2) + (4 : ℝ) • quatQuadVec (B 1))
  let q1 := q2 - (1 / 10 : ℝ) • quatSymProdVec (B 0) (B 1)
  ![q1 - (1 / 5 : ℝ) • quatQuadVec (B 0), q1, q2, q3, q4, p₁]
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.phQuinticControlPointsBack`. -/
theorem phQuinticControlPointsBack_def (p₁ : EuclideanSpace ℝ (Fin 3)) (B : Fin 3 → ℍ[ℝ]) :
    phQuinticControlPointsBack p₁ B = let q4 := p₁ - (1 / 5 : ℝ) • quatQuadVec (B 2)
      let q3 := q4 - (1 / 10 : ℝ) • quatSymProdVec (B 1) (B 2)
      let q2 := q3 - (1 / 30 : ℝ) • (quatSymProdVec (B 0) (B 2) + (4 : ℝ) • quatQuadVec (B 1))
      let q1 := q2 - (1 / 10 : ℝ) • quatSymProdVec (B 0) (B 1)
      ![q1 - (1 / 5 : ℝ) • quatQuadVec (B 0), q1, q2, q3, q4, p₁] := by rfl
@[simp, grind =] theorem phQuinticControlPointsBack_five (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) : phQuinticControlPointsBack p₁ B 5 = p₁ := by rfl
@[simp, grind =] theorem phQuinticControlPointsBack_four (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) :
    phQuinticControlPointsBack p₁ B 4 = p₁ - (1 / 5 : ℝ) • quatQuadVec (B 2) := by rfl
@[simp, grind =] theorem phQuinticControlPointsBack_three (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) : phQuinticControlPointsBack p₁ B 3 =
      phQuinticControlPointsBack p₁ B 4 - (1 / 10 : ℝ) • quatSymProdVec (B 1) (B 2) := by rfl
@[simp, grind =] theorem phQuinticControlPointsBack_two (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) : phQuinticControlPointsBack p₁ B 2 = phQuinticControlPointsBack p₁ B 3 -
      (1 / 30 : ℝ) • (quatSymProdVec (B 0) (B 2) + (4 : ℝ) • quatQuadVec (B 1)) := by rfl
@[simp, grind =] theorem phQuinticControlPointsBack_one (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) : phQuinticControlPointsBack p₁ B 1 =
      phQuinticControlPointsBack p₁ B 2 - (1 / 10 : ℝ) • quatSymProdVec (B 0) (B 1) := by rfl
@[simp, grind =] theorem phQuinticControlPointsBack_zero (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) : phQuinticControlPointsBack p₁ B 0 =
      phQuinticControlPointsBack p₁ B 1 - (1 / 5 : ℝ) • quatQuadVec (B 0) := by rfl

/-- Backward PH quintic control points agree with forward PH quintic control points anchored at
their initial point `phQuinticControlPointsBack p₁ B 0`. -/
theorem phQuinticControlPointsBack_eq_forward (p₁ : EuclideanSpace ℝ (Fin 3)) (B : Fin 3 → ℍ[ℝ]) :
    phQuinticControlPointsBack p₁ B =
      phQuinticControlPoints (phQuinticControlPointsBack p₁ B 0) B := by
  funext i; fin_cases i <;> simp

/-- Forward and backward PH quintic control points coincide whenever `p₁` matches the forward
terminal control point. -/
theorem phQuinticControlPointsBack_eq (p₀ p₁ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ])
    (hp₁ : p₁ = phQuinticControlPoints p₀ A 5) :
    phQuinticControlPointsBack p₁ A = phQuinticControlPoints p₀ A := by
  funext i; fin_cases i <;> simp [hp₁]

/-- Common right phase shift by `quatExpI θ` leaves forward PH quintic control points unchanged. -/
theorem phQuinticControlPoints_phaseShift (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ])
    (θ : ℝ) : phQuinticControlPoints p₀ (fun k ↦ A k * quatExpI θ) =
      phQuinticControlPoints p₀ A := by funext i; fin_cases i <;> simp

/-- Common right phase shift by `quatExpI θ` leaves backward PH quintic control points unchanged. -/
theorem phQuinticControlPointsBack_phaseShift (p₁ : EuclideanSpace ℝ (Fin 3)) (B : Fin 3 → ℍ[ℝ])
    (θ : ℝ) : phQuinticControlPointsBack p₁ (fun k ↦ B k * quatExpI θ) =
      phQuinticControlPointsBack p₁ B := by funext i; fin_cases i <;> simp
private noncomputable def rotateVecLinear (q : ℍ[ℝ]) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := Quaternion.rotateVec q; map_add' := Quaternion.rotateVec_add q
  map_smul' c v := Quaternion.rotateVec_smul q c v
private lemma rotateVec_sub (q : ℍ[ℝ]) (u v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.rotateVec q (u - v) = Quaternion.rotateVec q u - Quaternion.rotateVec q v :=
  map_sub (rotateVecLinear q) u v

/-- Rigid translation-and-rotation equivariance of forward PH quintic control points under left
multiplication by `q : ℍ[ℝ]` (`Quaternion.rotateVec q`). -/
theorem phQuinticControlPoints_rotateVec (p_shift p₀ : EuclideanSpace ℝ (Fin 3))
    (q : ℍ[ℝ]) (A : Fin 3 → ℍ[ℝ]) (j : Fin 6) :
    p_shift + Quaternion.rotateVec q (phQuinticControlPoints p₀ A j) =
      phQuinticControlPoints (p_shift + Quaternion.rotateVec q p₀) (fun k ↦ q * A k) j := by
  fin_cases j <;> simp [Quaternion.rotateVec_add, Quaternion.rotateVec_smul,
    quatQuadVec_mul_left, quatSymProdVec_mul_left, add_assoc]

/-- Pure-rotation equivariance of forward PH quintic control points (`p_shift = 0`). -/
theorem phQuinticControlPoints_rotateVec_zero (p₀ : EuclideanSpace ℝ (Fin 3)) (q : ℍ[ℝ])
    (A : Fin 3 → ℍ[ℝ]) (j : Fin 6) :
    Quaternion.rotateVec q (phQuinticControlPoints p₀ A j) =
      phQuinticControlPoints (Quaternion.rotateVec q p₀) (fun k ↦ q * A k) j := by
  simpa using phQuinticControlPoints_rotateVec 0 p₀ q A j

/-- Rigid translation-and-rotation equivariance of backward PH quintic control points under left
multiplication by `q : ℍ[ℝ]` (`Quaternion.rotateVec q`). -/
theorem phQuinticControlPointsBack_rotateVec (p_shift p₁ : EuclideanSpace ℝ (Fin 3))
    (q : ℍ[ℝ]) (B : Fin 3 → ℍ[ℝ]) (j : Fin 6) :
    p_shift + Quaternion.rotateVec q (phQuinticControlPointsBack p₁ B j) =
      phQuinticControlPointsBack (p_shift + Quaternion.rotateVec q p₁) (fun k ↦ q * B k) j := by
  fin_cases j <;> simp [rotateVec_sub, Quaternion.rotateVec_add, Quaternion.rotateVec_smul,
    quatQuadVec_mul_left, quatSymProdVec_mul_left, add_sub_assoc]

/-- Pure-rotation equivariance of backward PH quintic control points (`p_shift = 0`). -/
theorem phQuinticControlPointsBack_rotateVec_zero (p₁ : EuclideanSpace ℝ (Fin 3)) (q : ℍ[ℝ])
    (B : Fin 3 → ℍ[ℝ]) (j : Fin 6) :
    Quaternion.rotateVec q (phQuinticControlPointsBack p₁ B j) =
      phQuinticControlPointsBack (Quaternion.rotateVec q p₁) (fun k ↦ q * B k) j := by
  simpa using phQuinticControlPointsBack_rotateVec 0 p₁ q B j

end QuinticControlPoints

section QuinticCurve

/-- Spatial Pythagorean-hodograph quintic Bézier curve with initial point `p₀` and quadratic
quaternion pre-image `A : Fin 3 → ℍ[ℝ]`. -/
noncomputable def phQuinticCurve (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) :
    ℝ → EuclideanSpace ℝ (Fin 3) := bezierEval 5 (phQuinticControlPoints p₀ A)
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.phQuinticCurve`. -/
theorem phQuinticCurve_def (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) :
    phQuinticCurve p₀ A = bezierEval 5 (phQuinticControlPoints p₀ A) := by rfl

/-- Every spatial PH quintic curve is `C^⊤` smooth. -/
theorem contDiff_phQuinticCurve (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) :
    ContDiff ℝ ⊤ (phQuinticCurve p₀ A) := contDiff_bezierEval 5 (phQuinticControlPoints p₀ A)

/-- Initial endpoint value `phQuinticCurve p₀ A 0 = p₀`. -/
@[simp, grind =] theorem phQuinticCurve_at_zero (p₀ : EuclideanSpace ℝ (Fin 3))
    (A : Fin 3 → ℍ[ℝ]) : phQuinticCurve p₀ A 0 = p₀ := by
  rw [phQuinticCurve_def, bezierEval_zero, phQuinticControlPoints_zero]

/-- Terminal endpoint value `phQuinticCurve p₀ A 1 = phQuinticControlPoints p₀ A 5`. -/
theorem phQuinticCurve_at_one (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) :
    phQuinticCurve p₀ A 1 = phQuinticControlPoints p₀ A 5 := by
  rw [phQuinticCurve_def, bezierEval_one]; rfl
private lemma quatQuadVec_bezierEval_two (A : Fin 3 → ℍ[ℝ]) (t : ℝ) :
    (5 : ℝ) • bezierEval 4
        (fun j ↦ phQuinticControlPoints 0 A j.succ - phQuinticControlPoints 0 A j.castSucc) t =
      quatQuadVec (bezierEval 2 A t) := by
  have hc21 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num [Nat.choose_succ_succ]
  have hc41 : (Nat.choose 4 1 : ℝ) = 4 := by norm_num [Nat.choose_succ_succ]
  have hc42 : (Nat.choose 4 2 : ℝ) = 6 := by norm_num [Nat.choose_succ_succ]
  have hc43 : (Nat.choose 4 3 : ℝ) = 4 := by norm_num [Nat.choose_succ_succ]
  have hB2 : bezierEval 2 A t = (1 - t) ^ 2 • A 0 + (2 * t * (1 - t)) • A 1 + t ^ 2 • A 2 := by
    rw [bezierEval_apply, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, bezierBasis_apply, Nat.choose_zero_right,
      hc21, Nat.cast_one, one_mul, pow_zero, mul_one, pow_one, Nat.sub_zero,
      show 2 - 1 = 1 by rfl, show 2 - 2 = 0 by rfl, Nat.choose_self]
  have hR : quatQuadVec (bezierEval 2 A t) = (1 - t) ^ 4 • quatQuadVec (A 0) +
      (2 * t * (1 - t) ^ 3) • quatSymProdVec (A 0) (A 1) + (t ^ 2 * (1 - t) ^ 2) •
        (quatSymProdVec (A 0) (A 2) + (4 : ℝ) • quatQuadVec (A 1)) +
      (2 * t ^ 3 * (1 - t)) • quatSymProdVec (A 1) (A 2) + t ^ 4 • quatQuadVec (A 2) := by
    rw [hB2, quatQuadVec_add, quatQuadVec_add, quatSymProdVec_add_left, quatQuadVec_smul,
      quatQuadVec_smul, quatQuadVec_smul, quatSymProdVec_smul_left, quatSymProdVec_smul_right,
      quatSymProdVec_smul_left, quatSymProdVec_smul_right, quatSymProdVec_smul_left,
      quatSymProdVec_smul_right, smul_smul, smul_smul, smul_smul, smul_add,
      show ((1 - t) ^ 2) ^ 2 = (1 - t) ^ 4 by ring,
      show (2 * t * (1 - t)) ^ 2 = 4 * (t ^ 2 * (1 - t) ^ 2) by ring,
      show (t ^ 2) ^ 2 = t ^ 4 by ring,
      show (1 - t) ^ 2 * (2 * t * (1 - t)) = 2 * t * (1 - t) ^ 3 by ring,
      show (1 - t) ^ 2 * t ^ 2 = t ^ 2 * (1 - t) ^ 2 by ring,
      show 2 * t * (1 - t) * t ^ 2 = 2 * t ^ 3 * (1 - t) by ring, mul_smul]; module
  rw [hR, bezierEval_apply, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.castSucc_zero, Fin.castSucc_one, bezierBasis_apply, Nat.choose_zero_right,
    hc41, hc42, hc43, Nat.choose_self, Fin.isValue, Nat.cast_one, one_mul, pow_zero, mul_one,
    pow_one, show (2 : Fin 5).succ = 3 by rfl, show (3 : Fin 5).succ = 4 by rfl,
    show (4 : Fin 5).succ = 5 by rfl, show (2 : Fin 5).castSucc = 2 by rfl,
    show (3 : Fin 5).castSucc = 3 by rfl, show (4 : Fin 5).castSucc = 4 by rfl,
    show 4 - 0 = 4 by rfl, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl,
    show 4 - 3 = 1 by rfl, show 4 - 4 = 0 by rfl,
    phQuinticControlPoints_zero, phQuinticControlPoints_one, phQuinticControlPoints_two,
    phQuinticControlPoints_three, phQuinticControlPoints_four, phQuinticControlPoints_five,
    add_sub_cancel_left, smul_smul, smul_add,
    show (5 : ℝ) * ((1 - t) ^ 4 * (1 / 5)) = (1 - t) ^ 4 by ring,
    show (5 : ℝ) * (4 * t * (1 - t) ^ 3 * (1 / 10)) = 2 * t * (1 - t) ^ 3 by ring,
    show (5 : ℝ) * (6 * t ^ 2 * (1 - t) ^ 2 * (1 / 30)) = t ^ 2 * (1 - t) ^ 2 by ring,
    show (5 : ℝ) * (6 * t ^ 2 * (1 - t) ^ 2 * (1 / 30 * 4)) = t ^ 2 * (1 - t) ^ 2 * 4 by ring,
    show (5 : ℝ) * (4 * t ^ 3 * (1 - t) * (1 / 10)) = 2 * t ^ 3 * (1 - t) by ring,
    show (5 : ℝ) * (t ^ 4 * (1 / 5)) = t ^ 4 by ring]

/-- Fundamental Pythagorean-hodograph derivative identity:
`HasDerivAt (phQuinticCurve p₀ A) (quatQuadVec (bezierEval 2 A t)) t`. -/
theorem hasDerivAt_phQuinticCurve (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) (t : ℝ) :
    HasDerivAt (phQuinticCurve p₀ A) (quatQuadVec (bezierEval 2 A t)) t := by
  have hd := hasDerivAt_bezierEval_succ 4 (phQuinticControlPoints p₀ A) t
  have hdiff : (fun j : Fin 5 ↦ phQuinticControlPoints p₀ A j.succ -
      phQuinticControlPoints p₀ A j.castSucc) = (fun j : Fin 5 ↦
      phQuinticControlPoints 0 A j.succ - phQuinticControlPoints 0 A j.castSucc) := by
    ext j k; fin_cases j <;> simp [add_sub_cancel_left]
  rw [phQuinticCurve_def]; rw [hdiff, show ((4 + 1 : ℕ) : ℝ) = (5 : ℝ) by norm_num,
    quatQuadVec_bezierEval_two] at hd; exact hd

/-- First derivative of a PH quintic curve:
`deriv (phQuinticCurve p₀ A) t = quatQuadVec (bezierEval 2 A t)`. -/
theorem deriv_phQuinticCurve (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) (t : ℝ) :
    deriv (phQuinticCurve p₀ A) t = quatQuadVec (bezierEval 2 A t) :=
  (hasDerivAt_phQuinticCurve p₀ A t).deriv

/-- Pythagorean-hodograph parametric speed polynomial identity:
`‖deriv (phQuinticCurve p₀ A) t‖ = ‖bezierEval 2 A t‖ ^ 2`. -/
theorem norm_deriv_phQuinticCurve (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) (t : ℝ) :
    ‖deriv (phQuinticCurve p₀ A) t‖ = ‖bezierEval 2 A t‖ ^ 2 := by
  rw [deriv_phQuinticCurve, norm_quatQuadVec]

/-- Parametric speed in terms of quaternion reduced norm:
`‖deriv (phQuinticCurve p₀ A) t‖ = Quaternion.normSq (bezierEval 2 A t)`. -/
theorem norm_deriv_phQuinticCurve_eq_normSq (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ])
    (t : ℝ) : ‖deriv (phQuinticCurve p₀ A) t‖ = Quaternion.normSq (bezierEval 2 A t) := by
  rw [deriv_phQuinticCurve, norm_quatQuadVec_eq_normSq]

/-- Endpoint first derivative of a PH quintic curve at `t = 0`: `quatQuadVec (A 0)`. -/
theorem deriv_phQuinticCurve_zero (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) :
    deriv (phQuinticCurve p₀ A) 0 = quatQuadVec (A 0) := by
  rw [deriv_phQuinticCurve, bezierEval_zero]

/-- Endpoint first derivative of a PH quintic curve at `t = 1`: `quatQuadVec (A 2)`. -/
theorem deriv_phQuinticCurve_one (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) :
    deriv (phQuinticCurve p₀ A) 1 = quatQuadVec (A 2) := by
  rw [deriv_phQuinticCurve, bezierEval_one]; rfl

/-- Endpoint second derivative of a PH quintic curve at `t = 0`:
`2 • quatSymProdVec (A 0) (A 1) - 4 • quatQuadVec (A 0)`. -/
theorem deriv_deriv_phQuinticCurve_zero (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) :
    deriv (deriv (phQuinticCurve p₀ A)) 0 = (2 : ℝ) • quatSymProdVec (A 0) (A 1) -
      (4 : ℝ) • quatQuadVec (A 0) := by
  rw [phQuinticCurve_def, bezierEval_five_secondDeriv_zero]
  simp only [phQuinticControlPoints_zero, phQuinticControlPoints_one, phQuinticControlPoints_two]
  module

/-- Endpoint second derivative of a PH quintic curve at `t = 1`:
`4 • quatQuadVec (A 2) - 2 • quatSymProdVec (A 1) (A 2)`. -/
theorem deriv_deriv_phQuinticCurve_one (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) :
    deriv (deriv (phQuinticCurve p₀ A)) 1 = (4 : ℝ) • quatQuadVec (A 2) -
      (2 : ℝ) • quatSymProdVec (A 1) (A 2) := by
  rw [phQuinticCurve_def, bezierEval_five_secondDeriv_one]
  simp only [phQuinticControlPoints_three, phQuinticControlPoints_four, phQuinticControlPoints_five]
  module

/-- Phase-shift invariance of a PH quintic curve under common right multiplication of its
pre-image coefficients by `quatExpI θ`. -/
theorem phQuinticCurve_phaseShift (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) (θ t : ℝ) :
    phQuinticCurve p₀ (fun k ↦ A k * quatExpI θ) t = phQuinticCurve p₀ A t := by
  rw [phQuinticCurve_def, phQuinticCurve_def, phQuinticControlPoints_phaseShift]

/-- Rigid translation-and-rotation equivariance of a PH quintic curve under left multiplication
of its pre-image coefficients by `q : ℍ[ℝ]`. -/
theorem phQuinticCurve_rotateVec (p_shift p₀ : EuclideanSpace ℝ (Fin 3)) (q : ℍ[ℝ])
    (A : Fin 3 → ℍ[ℝ]) (t : ℝ) : p_shift + Quaternion.rotateVec q (phQuinticCurve p₀ A t) =
      phQuinticCurve (p_shift + Quaternion.rotateVec q p₀) (fun k ↦ q * A k) t := by
  rw [phQuinticCurve_def, phQuinticCurve_def]
  change p_shift + rotateVecLinear q (bezierEval 5 (phQuinticControlPoints p₀ A) t) = _
  rw [bezierEval_linear_map (rotateVecLinear q)]
  have hconst : p_shift = bezierEval 5 (fun _ ↦ p_shift) t := (bezierEval_const 5 p_shift t).symm
  conv_lhs => rw [hconst, ← bezierEval_add]
  congr 1; funext j; exact phQuinticControlPoints_rotateVec p_shift p₀ q A j

/-- Initial endpoint evaluation of a backward PH quintic Bézier curve at `t = 0`. -/
theorem bezierEval_phQuinticControlPointsBack_at_zero (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) : bezierEval 5 (phQuinticControlPointsBack p₁ B) 0 =
      phQuinticControlPointsBack p₁ B 0 := bezierEval_zero 5 (phQuinticControlPointsBack p₁ B)

/-- Terminal endpoint evaluation of a backward PH quintic Bézier curve at `t = 1`: equals `p₁`. -/
theorem bezierEval_phQuinticControlPointsBack_at_one
    (p₁ : EuclideanSpace ℝ (Fin 3)) (B : Fin 3 → ℍ[ℝ]) :
    bezierEval 5 (phQuinticControlPointsBack p₁ B) 1 = p₁ := by rw [bezierEval_one]; rfl

/-- Hodograph derivative identity `HasDerivAt` for a backward PH quintic Bézier curve. -/
theorem hasDerivAt_bezierEval_phQuinticControlPointsBack (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) (t : ℝ) : HasDerivAt (bezierEval 5 (phQuinticControlPointsBack p₁ B))
      (quatQuadVec (bezierEval 2 B t)) t := by
  rw [phQuinticControlPointsBack_eq_forward]
  exact hasDerivAt_phQuinticCurve (phQuinticControlPointsBack p₁ B 0) B t

/-- Endpoint first derivative of a backward PH quintic Bézier curve at `t = 0`. -/
theorem deriv_bezierEval_phQuinticControlPointsBack_zero (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) : deriv (bezierEval 5 (phQuinticControlPointsBack p₁ B)) 0 =
      quatQuadVec (B 0) := by
  rw [phQuinticControlPointsBack_eq_forward]
  exact deriv_phQuinticCurve_zero (phQuinticControlPointsBack p₁ B 0) B

/-- Endpoint first derivative of a backward PH quintic Bézier curve at `t = 1`. -/
theorem deriv_bezierEval_phQuinticControlPointsBack_one (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) : deriv (bezierEval 5 (phQuinticControlPointsBack p₁ B)) 1 =
      quatQuadVec (B 2) := by
  rw [phQuinticControlPointsBack_eq_forward]
  exact deriv_phQuinticCurve_one (phQuinticControlPointsBack p₁ B 0) B

/-- Endpoint second derivative of a backward PH quintic Bézier curve at `t = 0`. -/
theorem deriv_deriv_bezierEval_phQuinticControlPointsBack_zero (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) : deriv (deriv (bezierEval 5 (phQuinticControlPointsBack p₁ B))) 0 =
      (2 : ℝ) • quatSymProdVec (B 0) (B 1) - (4 : ℝ) • quatQuadVec (B 0) := by
  rw [phQuinticControlPointsBack_eq_forward]
  exact deriv_deriv_phQuinticCurve_zero (phQuinticControlPointsBack p₁ B 0) B

/-- Endpoint second derivative of a backward PH quintic Bézier curve at `t = 1`. -/
theorem deriv_deriv_bezierEval_phQuinticControlPointsBack_one (p₁ : EuclideanSpace ℝ (Fin 3))
    (B : Fin 3 → ℍ[ℝ]) : deriv (deriv (bezierEval 5 (phQuinticControlPointsBack p₁ B))) 1 =
      (4 : ℝ) • quatQuadVec (B 2) - (2 : ℝ) • quatSymProdVec (B 1) (B 2) := by
  rw [phQuinticControlPointsBack_eq_forward]
  exact deriv_deriv_phQuinticCurve_one (phQuinticControlPointsBack p₁ B 0) B

end QuinticCurve

/-! ### 2. PH Cubic Control Points and Midpoint De Casteljau Pre-Image Subdivision -/

section CubicAndSubdivision

/-- Control polygon `Fin 4 → EuclideanSpace ℝ (Fin 3)` of a spatial PH cubic Bézier curve with
initial point `p₀` and linear quaternion pre-image `t ↦ (1 - t) • V₀ + t • V₂`. -/
noncomputable def phCubicControlPoints (p₀ : EuclideanSpace ℝ (Fin 3)) (V₀ V₂ : ℍ[ℝ]) :
    Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  let q1 := p₀ + (1 / 3 : ℝ) • quatQuadVec V₀
  let q2 := q1 + (1 / 6 : ℝ) • quatSymProdVec V₀ V₂
  ![p₀, q1, q2, q2 + (1 / 3 : ℝ) • quatQuadVec V₂]
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.phCubicControlPoints`. -/
theorem phCubicControlPoints_def (p₀ : EuclideanSpace ℝ (Fin 3)) (V₀ V₂ : ℍ[ℝ]) :
    phCubicControlPoints p₀ V₀ V₂ = let q1 := p₀ + (1 / 3 : ℝ) • quatQuadVec V₀
      let q2 := q1 + (1 / 6 : ℝ) • quatSymProdVec V₀ V₂
      ![p₀, q1, q2, q2 + (1 / 3 : ℝ) • quatQuadVec V₂] := by rfl
@[simp, grind =] theorem phCubicControlPoints_zero (p₀ : EuclideanSpace ℝ (Fin 3))
    (V₀ V₂ : ℍ[ℝ]) : phCubicControlPoints p₀ V₀ V₂ 0 = p₀ := by rfl
@[simp, grind =] theorem phCubicControlPoints_one (p₀ : EuclideanSpace ℝ (Fin 3))
    (V₀ V₂ : ℍ[ℝ]) : phCubicControlPoints p₀ V₀ V₂ 1 = p₀ + (1 / 3 : ℝ) • quatQuadVec V₀ := by rfl
@[simp, grind =] theorem phCubicControlPoints_two (p₀ : EuclideanSpace ℝ (Fin 3))
    (V₀ V₂ : ℍ[ℝ]) : phCubicControlPoints p₀ V₀ V₂ 2 =
      phCubicControlPoints p₀ V₀ V₂ 1 + (1 / 6 : ℝ) • quatSymProdVec V₀ V₂ := by rfl
@[simp, grind =] theorem phCubicControlPoints_three (p₀ : EuclideanSpace ℝ (Fin 3))
    (V₀ V₂ : ℍ[ℝ]) : phCubicControlPoints p₀ V₀ V₂ 3 =
      phCubicControlPoints p₀ V₀ V₂ 2 + (1 / 3 : ℝ) • quatQuadVec V₂ := by rfl

/-- Degree elevation of a PH cubic control polygon `phCubicControlPoints p₀ V₀ V₂` from degree 3
to degree 5 produces the PH quintic control polygon with degree-elevated quadratic pre-image
`![V₀, (1 / 2 : ℝ) • (V₀ + V₂), V₂]`. -/
theorem degreeElevate_phCubicControlPoints (p₀ : EuclideanSpace ℝ (Fin 3))
    (V₀ V₂ : ℍ[ℝ]) : degreeElevate 3 2 (phCubicControlPoints p₀ V₀ V₂) =
      phQuinticControlPoints p₀ ![V₀, (1 / 2 : ℝ) • (V₀ + V₂), V₂] := by
  funext i; fin_cases i
  · simp [degreeElevate_three_two_zero]
  all_goals simp only [Fin.isValue, Fin.reduceFinMk, one_div, smul_add,
      degreeElevate_three_two_one, degreeElevate_three_two_two, degreeElevate_three_two_three,
      degreeElevate_three_two_four, degreeElevate_three_two_five,
      phCubicControlPoints_zero, phCubicControlPoints_one, phCubicControlPoints_two,
      phCubicControlPoints_three, phQuinticControlPoints_one, phQuinticControlPoints_two,
      phQuinticControlPoints_three, phQuinticControlPoints_four, phQuinticControlPoints_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      quatQuadVec_add, quatQuadVec_smul, quatSymProdVec_add_left, quatSymProdVec_add_right,
      quatSymProdVec_smul_left, quatSymProdVec_smul_right, quatSymProdVec_self]; norm_num; module

/-- Left half quadratic quaternion pre-image under midpoint de Casteljau subdivision at
`t = 1 / 2`: `((1 / Real.sqrt 2 : ℝ) • deCasteljauQuadLeft A)`. -/
noncomputable def phQuinticSubdivideLeftPreimage (A : Fin 3 → ℍ[ℝ]) : Fin 3 → ℍ[ℝ] :=
  (1 / Real.sqrt 2 : ℝ) • deCasteljauQuadLeft A

/-- Right half quadratic quaternion pre-image under midpoint de Casteljau subdivision at
`t = 1 / 2`: `((1 / Real.sqrt 2 : ℝ) • deCasteljauQuadRight A)`. -/
noncomputable def phQuinticSubdivideRightPreimage (A : Fin 3 → ℍ[ℝ]) : Fin 3 → ℍ[ℝ] :=
  (1 / Real.sqrt 2 : ℝ) • deCasteljauQuadRight A
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.phQuinticSubdivideLeftPreimage`. -/
theorem phQuinticSubdivideLeftPreimage_def (A : Fin 3 → ℍ[ℝ]) :
    phQuinticSubdivideLeftPreimage A = (1 / Real.sqrt 2 : ℝ) • deCasteljauQuadLeft A := by rfl
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.phQuinticSubdivideRightPreimage`. -/
theorem phQuinticSubdivideRightPreimage_def (A : Fin 3 → ℍ[ℝ]) :
    phQuinticSubdivideRightPreimage A = (1 / Real.sqrt 2 : ℝ) • deCasteljauQuadRight A := by rfl
@[simp, grind =] theorem phQuinticSubdivideLeftPreimage_zero (A : Fin 3 → ℍ[ℝ]) :
    phQuinticSubdivideLeftPreimage A 0 = (1 / Real.sqrt 2 : ℝ) • A 0 := by
  rw [phQuinticSubdivideLeftPreimage_def, Pi.smul_apply, deCasteljauQuadLeft_zero]
@[simp, grind =] theorem phQuinticSubdivideLeftPreimage_one (A : Fin 3 → ℍ[ℝ]) :
    phQuinticSubdivideLeftPreimage A 1 = (1 / (2 * Real.sqrt 2) : ℝ) • (A 0 + A 1) := by
  rw [phQuinticSubdivideLeftPreimage_def, Pi.smul_apply, deCasteljauQuadLeft_one, smul_smul]
  congr 1; ring
@[simp, grind =] theorem phQuinticSubdivideLeftPreimage_two (A : Fin 3 → ℍ[ℝ]) :
    phQuinticSubdivideLeftPreimage A 2 =
      (1 / (4 * Real.sqrt 2) : ℝ) • (A 0 + (2 : ℝ) • A 1 + A 2) := by
  rw [phQuinticSubdivideLeftPreimage_def, Pi.smul_apply, deCasteljauQuadLeft_two, smul_smul]
  congr 1; ring
@[simp, grind =] theorem phQuinticSubdivideRightPreimage_zero (A : Fin 3 → ℍ[ℝ]) :
    phQuinticSubdivideRightPreimage A 0 =
      (1 / (4 * Real.sqrt 2) : ℝ) • (A 0 + (2 : ℝ) • A 1 + A 2) := by
  rw [phQuinticSubdivideRightPreimage_def, Pi.smul_apply, deCasteljauQuadRight_zero, smul_smul]
  congr 1; ring
@[simp, grind =] theorem phQuinticSubdivideRightPreimage_one (A : Fin 3 → ℍ[ℝ]) :
    phQuinticSubdivideRightPreimage A 1 = (1 / (2 * Real.sqrt 2) : ℝ) • (A 1 + A 2) := by
  rw [phQuinticSubdivideRightPreimage_def, Pi.smul_apply, deCasteljauQuadRight_one, smul_smul]
  congr 1; ring
@[simp, grind =] theorem phQuinticSubdivideRightPreimage_two (A : Fin 3 → ℍ[ℝ]) :
    phQuinticSubdivideRightPreimage A 2 = (1 / Real.sqrt 2 : ℝ) • A 2 := by
  rw [phQuinticSubdivideRightPreimage_def, Pi.smul_apply, deCasteljauQuadRight_two]
private lemma quatQuadVec_smul_inv_sqrt2 (q : ℍ[ℝ]) :
    quatQuadVec ((1 / Real.sqrt 2 : ℝ) • q) = (1 / 2 : ℝ) • quatQuadVec q := by
  rw [quatQuadVec_smul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
private lemma quatSymProdVec_smul_inv_sqrt2 (p q : ℍ[ℝ]) :
    quatSymProdVec ((1 / Real.sqrt 2 : ℝ) • p) ((1 / Real.sqrt 2 : ℝ) • q) =
      (1 / 2 : ℝ) • quatSymProdVec p q := by
  rw [quatSymProdVec_smul_left, quatSymProdVec_smul_right, smul_smul, one_div_mul_one_div,
    ← sq, Real.sq_sqrt (by norm_num)]

/-- Left midpoint de Casteljau subdivision of PH quintic control points matches the PH quintic
control points generated by `phQuinticSubdivideLeftPreimage A`. -/
theorem phQuinticControlPoints_subdivideLeft (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ]) :
    phQuinticControlPoints p₀ (phQuinticSubdivideLeftPreimage A) =
      deCasteljauQuinticLeft (phQuinticControlPoints p₀ A) := by
  funext i; rw [phQuinticSubdivideLeftPreimage_def]; fin_cases i
  · simp
  all_goals
    simp only [Fin.isValue, Fin.reduceFinMk, Pi.smul_apply,
      phQuinticControlPoints_zero, phQuinticControlPoints_one, phQuinticControlPoints_two,
      phQuinticControlPoints_three, phQuinticControlPoints_four, phQuinticControlPoints_five,
      deCasteljauQuinticLeft_one, deCasteljauQuinticLeft_two, deCasteljauQuinticLeft_three,
      deCasteljauQuinticLeft_four, deCasteljauQuinticLeft_five,
      quatQuadVec_smul_inv_sqrt2, quatSymProdVec_smul_inv_sqrt2]
    simp only [deCasteljauQuadLeft_zero, deCasteljauQuadLeft_one, deCasteljauQuadLeft_two,
      quatQuadVec_add, quatQuadVec_smul, quatSymProdVec_add_left, quatSymProdVec_add_right,
      quatSymProdVec_smul_left, quatSymProdVec_smul_right, quatSymProdVec_self,
      quatSymProdVec_comm (A 1) (A 0)]; norm_num; module

/-- Right midpoint de Casteljau subdivision of PH quintic control points matches the backward PH
quintic control points generated by `phQuinticSubdivideRightPreimage A`. -/
theorem phQuinticControlPointsBack_subdivideRight (p₀ p₁ : EuclideanSpace ℝ (Fin 3))
    (A : Fin 3 → ℍ[ℝ]) (hp₁ : p₁ = phQuinticControlPoints p₀ A 5) :
    phQuinticControlPointsBack p₁ (phQuinticSubdivideRightPreimage A) =
      deCasteljauQuinticRight (phQuinticControlPoints p₀ A) := by
  funext i; rw [hp₁, phQuinticSubdivideRightPreimage_def]; fin_cases i; rotate_right
  · simp
  all_goals
    simp only [Fin.isValue, Fin.reduceFinMk, Pi.smul_apply,
      phQuinticControlPointsBack_zero, phQuinticControlPointsBack_one,
      phQuinticControlPointsBack_two, phQuinticControlPointsBack_three,
      phQuinticControlPointsBack_four, phQuinticControlPoints_zero, phQuinticControlPoints_one,
      phQuinticControlPoints_two, phQuinticControlPoints_three, phQuinticControlPoints_four,
      phQuinticControlPoints_five, deCasteljauQuinticRight_zero, deCasteljauQuinticRight_one,
      deCasteljauQuinticRight_two, deCasteljauQuinticRight_three, deCasteljauQuinticRight_four,
      quatQuadVec_smul_inv_sqrt2, quatSymProdVec_smul_inv_sqrt2]
    simp only [deCasteljauQuadRight_zero, deCasteljauQuadRight_one, deCasteljauQuadRight_two,
      quatQuadVec_add, quatQuadVec_smul, quatSymProdVec_add_left, quatSymProdVec_add_right,
      quatSymProdVec_smul_left, quatSymProdVec_smul_right, quatSymProdVec_self,
      quatSymProdVec_comm (A 2) (A 1)]; norm_num; module

/-- Left midpoint subdivision curve identity:
`phQuinticCurve p₀ (phQuinticSubdivideLeftPreimage A) τ = phQuinticCurve p₀ A (τ / 2)`. -/
theorem phQuinticCurve_subdivideLeft (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ])
    (τ : ℝ) :
    phQuinticCurve p₀ (phQuinticSubdivideLeftPreimage A) τ = phQuinticCurve p₀ A (τ / 2) := by
  rw [phQuinticCurve_def, phQuinticCurve_def, phQuinticControlPoints_subdivideLeft,
    bezierEval_five_subdivide_left]

/-- Right midpoint subdivision curve identity on `[1 / 2, 1]` using the backward PH quintic
control points generated by `phQuinticSubdivideRightPreimage A`. -/
theorem phQuinticCurve_subdivideRight (p₀ : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℍ[ℝ])
    (η : ℝ) : bezierEval 5 (phQuinticControlPointsBack (phQuinticControlPoints p₀ A 5)
      (phQuinticSubdivideRightPreimage A)) η = phQuinticCurve p₀ A ((1 + η) / 2) := by
  rw [phQuinticControlPointsBack_subdivideRight p₀ (phQuinticControlPoints p₀ A 5) A rfl,
    bezierEval_five_subdivide_right, phQuinticCurve_def]

/-- $C^0$ pre-image continuity at the midpoint subdivision joint:
`phQuinticSubdivideLeftPreimage A 2 = phQuinticSubdivideRightPreimage A 0`. -/
theorem phQuinticSubdivideLeftPreimage_two_eq (A : Fin 3 → ℍ[ℝ]) :
    phQuinticSubdivideLeftPreimage A 2 = phQuinticSubdivideRightPreimage A 0 := by
  rw [phQuinticSubdivideLeftPreimage_two, phQuinticSubdivideRightPreimage_zero]

/-- $C^1$ pre-image continuity relation at the midpoint subdivision joint:
`2 • phQuinticSubdivideLeftPreimage A 2 - phQuinticSubdivideLeftPreimage A 1` equals
`phQuinticSubdivideRightPreimage A 1`. -/
theorem two_smul_subdivideLeft_two_sub_one (A : Fin 3 → ℍ[ℝ]) :
    (2 : ℝ) • phQuinticSubdivideLeftPreimage A 2 - phQuinticSubdivideLeftPreimage A 1 =
      phQuinticSubdivideRightPreimage A 1 := by
  rw [phQuinticSubdivideLeftPreimage_two, phQuinticSubdivideLeftPreimage_one,
    phQuinticSubdivideRightPreimage_one, smul_smul,
    show (2 : ℝ) * (1 / (4 * Real.sqrt 2)) = 1 / (2 * Real.sqrt 2) by ring]; module

end CubicAndSubdivision

/-! ### 3. General $C^1$ Hermite PH Quintic Interpolation (`farouki02b`) -/

section HermiteInterpolation

/-- Right-hand side vector for the middle quaternion pre-image control point of a $C^1$ Hermite PH
quintic interpolant with boundary data `(p₀, p₁, d₀, d₁)` and endpoint phases `(θ₀, θ₂)`. -/
noncomputable def hermitePHQuinticRhs (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3)) (θ₀ θ₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) := (120 : ℝ) • (p₁ - p₀) - (15 : ℝ) • (d₀ + d₁) +
  (5 : ℝ) • quatSymProdVec (quatQuadSolve d₀ θ₀) (quatQuadSolve d₁ θ₂)
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.hermitePHQuinticRhs`. -/
theorem hermitePHQuinticRhs_def (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3)) (θ₀ θ₂ : ℝ) :
    hermitePHQuinticRhs p₀ p₁ d₀ d₁ θ₀ θ₂ = (120 : ℝ) • (p₁ - p₀) - (15 : ℝ) • (d₀ + d₁) +
      (5 : ℝ) • quatSymProdVec (quatQuadSolve d₀ θ₀) (quatQuadSolve d₁ θ₂) := by rfl

/-- Three-parameter quadratic quaternion pre-image `Fin 3 → ℍ[ℝ]` solving the $C^1$ Hermite PH
quintic interpolation problem with data `(p₀, p₁, d₀, d₁)` and phase angles `(θ₀, θ₁, θ₂)`. -/
noncomputable def hermitePHQuinticPreimage (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3))
    (θ₀ θ₁ θ₂ : ℝ) : Fin 3 → ℍ[ℝ] :=
  let V₀ := quatQuadSolve d₀ θ₀; let V₂ := quatQuadSolve d₁ θ₂
  let W := quatQuadSolve (hermitePHQuinticRhs p₀ p₁ d₀ d₁ θ₀ θ₂) θ₁
  ![V₀, (1 / 4 : ℝ) • (W - (3 : ℝ) • (V₀ + V₂)), V₂]
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.hermitePHQuinticPreimage`. -/
theorem hermitePHQuinticPreimage_def (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3)) (θ₀ θ₁ θ₂ : ℝ) :
    hermitePHQuinticPreimage p₀ p₁ d₀ d₁ θ₀ θ₁ θ₂ =
      let V₀ := quatQuadSolve d₀ θ₀; let V₂ := quatQuadSolve d₁ θ₂
      let W := quatQuadSolve (hermitePHQuinticRhs p₀ p₁ d₀ d₁ θ₀ θ₂) θ₁
      ![V₀, (1 / 4 : ℝ) • (W - (3 : ℝ) • (V₀ + V₂)), V₂] := by rfl
@[simp, grind =] theorem hermitePHQuinticPreimage_zero
    (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3)) (θ₀ θ₁ θ₂ : ℝ) :
    hermitePHQuinticPreimage p₀ p₁ d₀ d₁ θ₀ θ₁ θ₂ 0 = quatQuadSolve d₀ θ₀ := by rfl
@[simp, grind =] theorem hermitePHQuinticPreimage_one
    (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3)) (θ₀ θ₁ θ₂ : ℝ) :
    hermitePHQuinticPreimage p₀ p₁ d₀ d₁ θ₀ θ₁ θ₂ 1 =
      (1 / 4 : ℝ) • (quatQuadSolve (hermitePHQuinticRhs p₀ p₁ d₀ d₁ θ₀ θ₂) θ₁ -
        (3 : ℝ) • (quatQuadSolve d₀ θ₀ + quatQuadSolve d₁ θ₂)) := by rfl
@[simp, grind =] theorem hermitePHQuinticPreimage_two
    (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3)) (θ₀ θ₁ θ₂ : ℝ) :
    hermitePHQuinticPreimage p₀ p₁ d₀ d₁ θ₀ θ₁ θ₂ 2 = quatQuadSolve d₁ θ₂ := by rfl
private lemma quatQuadVec_quatQuadSolve_of_ne (v : EuclideanSpace ℝ (Fin 3))
    (hv : v ≠ 0 → ‖v‖⁻¹ • v ≠ -quatE₀) (θ : ℝ) : quatQuadVec (quatQuadSolve v θ) = v := by
  by_cases hv0 : v = 0; · subst hv0; simp
  · exact quatQuadVec_quatQuadSolve hv0 (hv hv0) θ
private lemma phQuinticControlPoints_five_sub_zero_scaled
    (p₀ : EuclideanSpace ℝ (Fin 3)) (V₀ V₁ V₂ : ℍ[ℝ]) :
    (120 : ℝ) • (phQuinticControlPoints p₀ ![V₀, V₁, V₂] 5 - p₀) =
      quatQuadVec ((3 : ℝ) • (V₀ + V₂) + (4 : ℝ) • V₁) +
        (15 : ℝ) • (quatQuadVec V₀ + quatQuadVec V₂) - (5 : ℝ) • quatSymProdVec V₀ V₂ := by
  have hQ : quatQuadVec ((3 : ℝ) • (V₀ + V₂) + (4 : ℝ) • V₁) =
      (9 : ℝ) • quatQuadVec V₀ + (9 : ℝ) • quatSymProdVec V₀ V₂ + (9 : ℝ) • quatQuadVec V₂ +
        (12 : ℝ) • quatSymProdVec V₀ V₁ + (12 : ℝ) • quatSymProdVec V₁ V₂ +
        (16 : ℝ) • quatQuadVec V₁ := by
    rw [quatQuadVec_add, quatQuadVec_smul, quatQuadVec_smul, quatQuadVec_add,
      quatSymProdVec_smul_left, quatSymProdVec_smul_right, quatSymProdVec_add_left,
      quatSymProdVec_comm V₂ V₁]; norm_num; module
  simp only [phQuinticControlPoints_five, phQuinticControlPoints_four,
    phQuinticControlPoints_three, phQuinticControlPoints_two, phQuinticControlPoints_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hQ]; module

/-- Exact $C^1$ Hermite interpolation theorem for `hermitePHQuinticPreimage`: whenever the
endpoint velocities `d₀, d₁` and the midpoint right-hand side `hermitePHQuinticRhs` avoid the
negative `quatE₀`-ray when nonzero, the resulting PH quintic interpolates `(p₀, p₁, d₀, d₁)`. -/
theorem hermitePHQuinticPreimage_interpolates (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3))
    (θ₀ θ₁ θ₂ : ℝ) (hd₀ : d₀ ≠ 0 → ‖d₀‖⁻¹ • d₀ ≠ -quatE₀)
    (hd₁ : d₁ ≠ 0 → ‖d₁‖⁻¹ • d₁ ≠ -quatE₀)
    (hrhs : let r := hermitePHQuinticRhs p₀ p₁ d₀ d₁ θ₀ θ₂
      r ≠ 0 → ‖r‖⁻¹ • r ≠ -quatE₀) :
    let x := phQuinticCurve p₀ (hermitePHQuinticPreimage p₀ p₁ d₀ d₁ θ₀ θ₁ θ₂)
    x 0 = p₀ ∧ x 1 = p₁ ∧ deriv x 0 = d₀ ∧ deriv x 1 = d₁ := by
  intro x; let V₀ := quatQuadSolve d₀ θ₀; let V₂ := quatQuadSolve d₁ θ₂
  let r := hermitePHQuinticRhs p₀ p₁ d₀ d₁ θ₀ θ₂; let W := quatQuadSolve r θ₁
  let V₁ := (1 / 4 : ℝ) • (W - (3 : ℝ) • (V₀ + V₂))
  have hV₀ : quatQuadVec V₀ = d₀ := quatQuadVec_quatQuadSolve_of_ne d₀ hd₀ θ₀
  have hV₂ : quatQuadVec V₂ = d₁ := quatQuadVec_quatQuadSolve_of_ne d₁ hd₁ θ₂
  have hW : quatQuadVec W = r := quatQuadVec_quatQuadSolve_of_ne r hrhs θ₁
  have hx_eq : x = phQuinticCurve p₀ ![V₀, V₁, V₂] := by rfl
  have hsum : (3 : ℝ) • (V₀ + V₂) + (4 : ℝ) • V₁ = W := by dsimp [V₁]; module
  have hx1_scaled : (120 : ℝ) • (x 1 - p₀) = (120 : ℝ) • (p₁ - p₀) := by
    rw [hx_eq, phQuinticCurve_at_one, phQuinticControlPoints_five_sub_zero_scaled,
      hsum, hV₀, hV₂, hW]; dsimp [r, hermitePHQuinticRhs, V₀, V₂]; module
  refine ⟨phQuinticCurve_at_zero p₀ _, sub_left_inj.mp (smul_right_injective
    (EuclideanSpace ℝ (Fin 3)) (by norm_num : (120 : ℝ) ≠ 0) hx1_scaled),
    by rw [hx_eq, deriv_phQuinticCurve_zero]; exact hV₀,
    by rw [hx_eq, deriv_phQuinticCurve_one]; exact hV₂⟩

/-- Common phase-shift equivariance of `hermitePHQuinticPreimage`: shifting `(θ₀, θ₁, θ₂)` by `θ`
right-multiplies every entry of the pre-image by `quatExpI θ`. -/
theorem hermitePHQuinticPreimage_phaseShift (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3))
    (θ₀ θ₁ θ₂ θ : ℝ) : hermitePHQuinticPreimage p₀ p₁ d₀ d₁ (θ₀ + θ) (θ₁ + θ) (θ₂ + θ) =
      fun k ↦ hermitePHQuinticPreimage p₀ p₁ d₀ d₁ θ₀ θ₁ θ₂ k * quatExpI θ := by
  have hrhs : hermitePHQuinticRhs p₀ p₁ d₀ d₁ (θ₀ + θ) (θ₂ + θ) =
      hermitePHQuinticRhs p₀ p₁ d₀ d₁ θ₀ θ₂ := by
    simp only [hermitePHQuinticRhs_def, quatQuadSolve_phaseShift, quatSymProdVec_mul_quatExpI]
  funext k; fin_cases k
  · simp [quatQuadSolve_phaseShift]
  · simp [hrhs, quatQuadSolve_phaseShift, sub_mul, add_mul]
  · simp [quatQuadSolve_phaseShift]

/-- Common phase shift of `(θ₀, θ₁, θ₂)` leaves the Hermite PH quintic curve identically
unchanged. -/
theorem phQuinticCurve_hermitePHQuinticPreimage_phaseShift
    (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3)) (θ₀ θ₁ θ₂ θ t : ℝ) :
    phQuinticCurve p₀ (hermitePHQuinticPreimage p₀ p₁ d₀ d₁ (θ₀ + θ) (θ₁ + θ) (θ₂ + θ)) t =
      phQuinticCurve p₀ (hermitePHQuinticPreimage p₀ p₁ d₀ d₁ θ₀ θ₁ θ₂) t := by
  rw [hermitePHQuinticPreimage_phaseShift, phQuinticCurve_phaseShift]

end HermiteInterpolation

/-! ### 4. Axis Alignment and Farouki–Giannelli–Manni–Sestini (2008) CC Criterion (`farouki08c`) -/

section CCCriterion

/-- Totalized unit quaternion aligning any vector `v : EuclideanSpace ℝ (Fin 3)` onto the
positive `quatE₀`-ray (`1` when `v = 0`, half-turn about `quatE₁` on the negative `quatE₀`-ray,
and `rotToE₀ v` elsewhere). -/
noncomputable def alignToE₀ (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  if v = 0 then 1
  else if ‖v‖⁻¹ • v = -quatE₀ then Quaternion.axisAngleQuat quatE₁ (Real.pi / 2)
  else rotToE₀ v
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.alignToE₀`. -/
theorem alignToE₀_def (v : EuclideanSpace ℝ (Fin 3)) : alignToE₀ v =
    if v = 0 then 1
    else if ‖v‖⁻¹ • v = -quatE₀ then Quaternion.axisAngleQuat quatE₁ (Real.pi / 2)
    else rotToE₀ v := by rfl

/-- `alignToE₀ v` is always a unit quaternion (`Quaternion.normSq = 1`). -/
theorem normSq_alignToE₀ (v : EuclideanSpace ℝ (Fin 3)) : Quaternion.normSq (alignToE₀ v) = 1 := by
  rw [alignToE₀_def]; split_ifs with hv0 hanti
  · exact Quaternion.normSq.map_one
  · exact Quaternion.normSq_axisAngleQuat norm_quatE₁ (Real.pi / 2)
  · exact normSq_rotToE₀ hv0 hanti

/-- `alignToE₀ v` always has quaternion norm `1`. -/
theorem norm_alignToE₀ (v : EuclideanSpace ℝ (Fin 3)) : ‖alignToE₀ v‖ = 1 := by
  have hsq : ‖alignToE₀ v‖ * ‖alignToE₀ v‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, normSq_alignToE₀]
  nlinarith [norm_nonneg (alignToE₀ v)]

/-- `alignToE₀ v` always rotates `v` onto the positive `quatE₀`-ray `‖v‖ • quatE₀`. -/
theorem rotateVec_alignToE₀ (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.rotateVec (alignToE₀ v) v = ‖v‖ • quatE₀ := by
  rw [alignToE₀_def]; split_ifs with hv0 hanti
  · subst hv0; simp
  · have hv_eq : v = (-‖v‖) • quatE₀ := calc
      v = ‖v‖ • (‖v‖⁻¹ • v) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul]
      _ = (-‖v‖) • quatE₀ := by rw [hanti, smul_neg, neg_smul]
    have hrot :
        Quaternion.rotateVec (Quaternion.axisAngleQuat quatE₁ (Real.pi / 2)) quatE₀ = -quatE₀ := by
      rw [Quaternion.rotateVec_axisAngleQuat norm_quatE₁ (Real.pi / 2) quatE₀,
        show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
      have hinner : ⟪quatE₁, quatE₀⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
      rw [hinner]; simp
    calc Quaternion.rotateVec (Quaternion.axisAngleQuat quatE₁ (Real.pi / 2)) v
        = (-‖v‖) • Quaternion.rotateVec (Quaternion.axisAngleQuat quatE₁ (Real.pi / 2)) quatE₀ := by
          conv_lhs => rw [hv_eq, Quaternion.rotateVec_smul]
      _ = ‖v‖ • quatE₀ := by rw [hrot, smul_neg, neg_smul, neg_neg]
  · exact rotateVec_rotToE₀ hv0 hanti

/-- On any strictly positive multiple `c • quatE₀` (`0 < c`), `alignToE₀` reduces to `1`. -/
theorem alignToE₀_smul_quatE₀ {c : ℝ} (hc : 0 < c) : alignToE₀ (c • quatE₀) = 1 := by
  have hne : c • quatE₀ ≠ 0 := smul_ne_zero hc.ne' quatE₀_ne_zero
  have hnorm : ‖c • quatE₀‖ = c := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, norm_quatE₀, mul_one]
  have hunit : ‖c • quatE₀‖⁻¹ • (c • quatE₀) = quatE₀ := by
    rw [hnorm, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hanti : ‖c • quatE₀‖⁻¹ • (c • quatE₀) ≠ -quatE₀ := by
    rw [hunit]; intro h; have h0 := congrArg (· 0) h; simp at h0; linarith
  rw [alignToE₀_def]; simp only [hne, ↓reduceIte, hanti]
  rw [rotToE₀_def, hunit, Quaternion.arcQuat_def]
  have hinner : ⟪quatE₀, quatE₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_quatE₀, one_pow]
  have hcross : WithLp.toLp 2 (WithLp.ofLp quatE₀ ⨯₃ WithLp.ofLp quatE₀) = 0 := by
    rw [cross_self, WithLp.toLp_zero]
  rw [hinner, hcross, show (2 : ℝ) * (1 + 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ext <;> simp [Quaternion.mkVec_def]; norm_num

/-- Phase-splitting trigonometric decomposition of `quatSymProdVec`:
`quatSymProdVec (X * quatExpI (δ / 2)) (Y * quatExpI (-(δ / 2)))` equals
`Real.cos δ • quatSymProdVec X Y + Real.sin δ • (Y * star X - X * star Y).vecPart`. -/
theorem quatSymProdVec_mul_quatExpI_split (X Y : ℍ[ℝ]) (δ : ℝ) :
    quatSymProdVec (X * quatExpI (δ / 2)) (Y * quatExpI (-(δ / 2))) =
      Real.cos δ • quatSymProdVec X Y + Real.sin δ • (Y * star X - X * star Y).vecPart := by
  have hshift : quatSymProdVec (X * quatExpI (δ / 2)) (Y * quatExpI (-(δ / 2))) =
      quatSymProdVec (X * quatExpI δ) Y := by
    have h := quatSymProdVec_mul_quatExpI (X * quatExpI (δ / 2)) (Y * quatExpI (-(δ / 2))) (δ / 2)
    rw [mul_assoc, ← quatExpI_add, show δ / 2 + δ / 2 = δ by ring, mul_assoc, ← quatExpI_add,
      neg_add_cancel, quatExpI_zero, mul_one] at h; exact h.symm
  rw [hshift, quatSymProdVec_def, quatSymProd_def, quatExpI_eq_coe_add_smul, star_mul, star_add,
    Quaternion.star_coe, Quaternion.star_smul, star_quatI, smul_neg]
  have h1 : X * ((Real.cos δ : ℍ[ℝ]) + Real.sin δ • quatI) * quatI * star Y =
      Real.cos δ • (X * quatI * star Y) - Real.sin δ • (X * star Y) := by
    rw [mul_add, mul_smul_comm, Quaternion.mul_coe_eq_smul, add_mul, add_mul, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_assoc X quatI quatI, quatI_sq,
      mul_neg, mul_one, neg_mul, smul_neg, ← sub_eq_add_neg]
  have h2 : Y * quatI * (((Real.cos δ : ℍ[ℝ]) + -(Real.sin δ • quatI)) * star X) =
      Real.cos δ • (Y * quatI * star X) + Real.sin δ • (Y * star X) := by
    rw [add_mul, neg_mul, Quaternion.coe_mul_eq_smul, smul_mul_assoc, mul_add, mul_neg,
      mul_smul_comm, mul_smul_comm, mul_assoc Y quatI (quatI * star X), ← mul_assoc quatI quatI,
      quatI_sq, neg_mul, one_mul, mul_neg, smul_neg, neg_neg]
  have hsum : (Real.cos δ • (X * quatI * star Y) - Real.sin δ • (X * star Y)) +
        (Real.cos δ • (Y * quatI * star X) + Real.sin δ • (Y * star X)) =
      Real.cos δ • (X * quatI * star Y + Y * quatI * star X) +
        Real.sin δ • (Y * star X - X * star Y) := by rw [smul_add, smul_sub]; abel
  rw [h1, h2, hsum, Quaternion.vecPart_add, Quaternion.vecPart_smul, Quaternion.vecPart_smul,
    ← quatSymProd_def, ← quatSymProdVec_def]
private lemma quatSymProdVec_mul_quatExpI_self (U : ℍ[ℝ]) (θ : ℝ) :
    quatSymProdVec (U * quatExpI θ) U = ((2 : ℝ) * Real.cos θ) • quatQuadVec U := by
  have h1 := quatSymProdVec_mul_quatExpI (U * quatExpI (θ / 2)) (U * quatExpI (-(θ / 2))) (θ / 2)
  rw [mul_assoc, ← quatExpI_add, mul_assoc, ← quatExpI_add, neg_add_cancel, quatExpI_zero,
    mul_one, show θ / 2 + θ / 2 = θ by ring] at h1
  rw [h1, quatSymProdVec_mul_quatExpI_split, quatSymProdVec_self, sub_self,
    Quaternion.vecPart_zero, smul_zero, add_zero, smul_smul, mul_comm]

/-- Coplanarity trigonometric inner-product pair `(⟪A, n⟫, ⟪B, n⟫)` for the CC criterion. -/
noncomputable def ccCoplanarityCoeffs (d₀ d₁ dp : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  let U₀ := quatQuadSolveUnit (‖d₀‖⁻¹ • d₀) 0; let U₂ := quatQuadSolveUnit (‖d₁‖⁻¹ • d₁) 0
  let n := WithLp.toLp 2 (WithLp.ofLp ((3 : ℝ) • dp - d₀ - d₁) ⨯₃ WithLp.ofLp (d₁ - d₀))
  (⟪quatSymProdVec U₀ U₂, n⟫, ⟪(U₂ * star U₀ - U₀ * star U₂).vecPart, n⟫)
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.ccCoplanarityCoeffs`. -/
theorem ccCoplanarityCoeffs_def (d₀ d₁ dp : EuclideanSpace ℝ (Fin 3)) :
    ccCoplanarityCoeffs d₀ d₁ dp = let U₀ := quatQuadSolveUnit (‖d₀‖⁻¹ • d₀) 0
      let U₂ := quatQuadSolveUnit (‖d₁‖⁻¹ • d₁) 0
      let n := WithLp.toLp 2 (WithLp.ofLp ((3 : ℝ) • dp - d₀ - d₁) ⨯₃ WithLp.ofLp (d₁ - d₀))
      (⟪quatSymProdVec U₀ U₂, n⟫, ⟪(U₂ * star U₀ - U₀ * star U₂).vecPart, n⟫) := by rfl

/-- Relative CC phase angle difference `δ = θ₀ - θ₂` selected to enforce coplanarity and
nonnegative alignment with the reference cubic vector `3 • dp - d₀ - d₁`. -/
noncomputable def ccDelta (d₀ d₁ dp : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let U₀ := quatQuadSolveUnit (‖d₀‖⁻¹ • d₀) 0; let U₂ := quatQuadSolveUnit (‖d₁‖⁻¹ • d₁) 0
  let coeffs := ccCoplanarityCoeffs d₀ d₁ dp; let δ₀ := atan2 (-coeffs.1) coeffs.2
  let S₀ := Real.cos δ₀ • quatSymProdVec U₀ U₂ +
    Real.sin δ₀ • (U₂ * star U₀ - U₀ * star U₂).vecPart
  if ⟪S₀, (3 : ℝ) • dp - d₀ - d₁⟫ < 0 then δ₀ + Real.pi else δ₀
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.ccDelta`. -/
theorem ccDelta_def (d₀ d₁ dp : EuclideanSpace ℝ (Fin 3)) : ccDelta d₀ d₁ dp =
    let U₀ := quatQuadSolveUnit (‖d₀‖⁻¹ • d₀) 0; let U₂ := quatQuadSolveUnit (‖d₁‖⁻¹ • d₁) 0
    let coeffs := ccCoplanarityCoeffs d₀ d₁ dp; let δ₀ := atan2 (-coeffs.1) coeffs.2
    let S₀ := Real.cos δ₀ • quatSymProdVec U₀ U₂ +
      Real.sin δ₀ • (U₂ * star U₀ - U₀ * star U₂).vecPart
    if ⟪S₀, (3 : ℝ) • dp - d₀ - d₁⟫ < 0 then δ₀ + Real.pi else δ₀ := by rfl

/-- Initial CC endpoint phase `θ₀` making `(V₀ + V₂).re = 0`. -/
noncomputable def ccThetaZero (d₀ d₁ dp : EuclideanSpace ℝ (Fin 3)) : ℝ := let δ := ccDelta d₀ d₁ dp
  let a₀ := Real.sqrt ‖d₀‖ * (quatQuadSolveUnit (‖d₀‖⁻¹ • d₀) 0).imI
  let a₂ := Real.sqrt ‖d₁‖ * (quatQuadSolveUnit (‖d₁‖⁻¹ • d₁) 0).imI
  atan2 (a₂ * Real.sin δ) (a₀ + a₂ * Real.cos δ)
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.ccThetaZero`. -/
theorem ccThetaZero_def (d₀ d₁ dp : EuclideanSpace ℝ (Fin 3)) : ccThetaZero d₀ d₁ dp =
    let δ := ccDelta d₀ d₁ dp; let a₀ := Real.sqrt ‖d₀‖ * (quatQuadSolveUnit (‖d₀‖⁻¹ • d₀) 0).imI
    let a₂ := Real.sqrt ‖d₁‖ * (quatQuadSolveUnit (‖d₁‖⁻¹ • d₁) 0).imI
    atan2 (a₂ * Real.sin δ) (a₀ + a₂ * Real.cos δ) := by rfl

/-- Terminal CC endpoint phase `θ₂ = ccThetaZero d₀ d₁ dp - ccDelta d₀ d₁ dp`. -/
noncomputable def ccThetaTwo (d₀ d₁ dp : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ccThetaZero d₀ d₁ dp - ccDelta d₀ d₁ dp
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.ccThetaTwo`. -/
theorem ccThetaTwo_def (d₀ d₁ dp : EuclideanSpace ℝ (Fin 3)) :
    ccThetaTwo d₀ d₁ dp = ccThetaZero d₀ d₁ dp - ccDelta d₀ d₁ dp := by rfl

/-- Local CC PH quintic quadratic quaternion pre-image `Fin 3 → ℍ[ℝ]`. -/
noncomputable def ccPHQuinticPreimage (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℍ[ℝ] :=
  hermitePHQuinticPreimage p₀ p₁ d₀ d₁
    (ccThetaZero d₀ d₁ (p₁ - p₀)) 0 (ccThetaTwo d₀ d₁ (p₁ - p₀))
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.ccPHQuinticPreimage`. -/
theorem ccPHQuinticPreimage_def (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3)) :
    ccPHQuinticPreimage p₀ p₁ d₀ d₁ = hermitePHQuinticPreimage p₀ p₁ d₀ d₁
      (ccThetaZero d₀ d₁ (p₁ - p₀)) 0 (ccThetaTwo d₀ d₁ (p₁ - p₀)) := by rfl

/-- Rotation-invariant global CC PH quintic quadratic quaternion pre-image obtained by aligning
the canonical data axis onto `quatE₀`, applying `ccPHQuinticPreimage`, and rotating back. -/
noncomputable def ccPHQuinticGlobal (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℍ[ℝ] :=
  let axis := if p₁ - p₀ ≠ 0 then p₁ - p₀ else if d₀ ≠ 0 then d₀ else d₁; let q := alignToE₀ axis
  let V' := ccPHQuinticPreimage 0 (Quaternion.rotateVec q (p₁ - p₀))
    (Quaternion.rotateVec q d₀) (Quaternion.rotateVec q d₁)
  fun j ↦ star q * V' j
/-- Definitional unfolding of `PaperLib.NumericalAnalysis.ccPHQuinticGlobal`. -/
theorem ccPHQuinticGlobal_def (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3)) :
    ccPHQuinticGlobal p₀ p₁ d₀ d₁ =
      let axis := if p₁ - p₀ ≠ 0 then p₁ - p₀ else if d₀ ≠ 0 then d₀ else d₁
      let q := alignToE₀ axis
      let V' := ccPHQuinticPreimage 0 (Quaternion.rotateVec q (p₁ - p₀))
        (Quaternion.rotateVec q d₀) (Quaternion.rotateVec q d₁)
      fun j ↦ star q * V' j := by rfl
private lemma cos_atan2_mul_add_sin_atan2_mul_eq_zero (c s : ℝ) :
    Real.cos (atan2 (-c) s) * c + Real.sin (atan2 (-c) s) * s = 0 := by
  by_cases h0 : (s, -c) = (0, 0)
  · have hs : s = 0 := congrArg Prod.fst h0; have hc : c = 0 := by linarith [congrArg Prod.snd h0]
    rw [hs, hc]; simp
  · rw [cos_atan2 h0, sin_atan2]; ring

/-- Universal CC coplanarity theorem: `ccDelta d₀ d₁ dp` makes `S(δ)` orthogonal to the normal
`((3 : ℝ) • dp - d₀ - d₁) ×₃ (d₁ - d₀)` for arbitrary `d₀, d₁, dp : EuclideanSpace ℝ (Fin 3)`. -/
theorem ccDelta_coplanar (d₀ d₁ dp : EuclideanSpace ℝ (Fin 3)) :
    let U₀ := quatQuadSolveUnit (‖d₀‖⁻¹ • d₀) 0; let U₂ := quatQuadSolveUnit (‖d₁‖⁻¹ • d₁) 0
    let δ := ccDelta d₀ d₁ dp; let c₁' := (3 : ℝ) • dp - d₀ - d₁
    ⟪quatSymProdVec (U₀ * quatExpI (δ / 2)) (U₂ * quatExpI (-(δ / 2))),
        WithLp.toLp 2 (WithLp.ofLp c₁' ⨯₃ WithLp.ofLp (d₁ - d₀))⟫ = 0 := by
  intro U₀ U₂ δ c₁'; rw [quatSymProdVec_mul_quatExpI_split, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]; set n := WithLp.toLp 2 (WithLp.ofLp c₁' ⨯₃ WithLp.ofLp (d₁ - d₀))
  set cCoef := ⟪quatSymProdVec U₀ U₂, n⟫; set sCoef := ⟪(U₂ * star U₀ - U₀ * star U₂).vecPart, n⟫
  set δ₀ := atan2 (-cCoef) sCoef; have hbase := cos_atan2_mul_add_sin_atan2_mul_eq_zero cCoef sCoef
  have hδ : δ = if ⟪Real.cos δ₀ • quatSymProdVec U₀ U₂ + Real.sin δ₀ •
      (U₂ * star U₀ - U₀ * star U₂).vecPart, c₁'⟫ < 0 then δ₀ + Real.pi else δ₀ := rfl
  rw [hδ]; split_ifs
  · rw [Real.cos_add_pi, Real.sin_add_pi]; linarith
  · exact hbase

/-- Universal CC positive-alignment theorem: `0 ≤ ⟪S(ccDelta d₀ d₁ dp), (3 : ℝ) • dp - d₀ - d₁⟫`
for arbitrary `d₀, d₁, dp : EuclideanSpace ℝ (Fin 3)`. -/
theorem ccDelta_inner_nonneg (d₀ d₁ dp : EuclideanSpace ℝ (Fin 3)) :
    let U₀ := quatQuadSolveUnit (‖d₀‖⁻¹ • d₀) 0; let U₂ := quatQuadSolveUnit (‖d₁‖⁻¹ • d₁) 0
    let δ := ccDelta d₀ d₁ dp; let c₁' := (3 : ℝ) • dp - d₀ - d₁
    0 ≤ ⟪quatSymProdVec (U₀ * quatExpI (δ / 2)) (U₂ * quatExpI (-(δ / 2))), c₁'⟫ := by
  intro U₀ U₂ δ c₁'; rw [quatSymProdVec_mul_quatExpI_split]
  set n := WithLp.toLp 2 (WithLp.ofLp c₁' ⨯₃ WithLp.ofLp (d₁ - d₀))
  set δ₀ := atan2 (-⟪quatSymProdVec U₀ U₂, n⟫) ⟪(U₂ * star U₀ - U₀ * star U₂).vecPart, n⟫
  have hδ : δ = if ⟪Real.cos δ₀ • quatSymProdVec U₀ U₂ + Real.sin δ₀ •
      (U₂ * star U₀ - U₀ * star U₂).vecPart, c₁'⟫ < 0 then δ₀ + Real.pi else δ₀ := rfl
  rw [hδ]; split_ifs with hneg
  · rw [Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_smul, ← neg_add, inner_neg_left]; linarith
  · exact not_lt.mp hneg
private lemma re_quatQuadSolveUnit_zero (d : EuclideanSpace ℝ (Fin 3)) :
    (quatQuadSolveUnit d 0).re = 0 := by
  rw [quatQuadSolveUnit_zero, Quaternion.re_smul, Quaternion.re_ofVec, smul_zero]
private lemma re_pure_mul_quatExpI {U : ℍ[ℝ]} (hU : U.re = 0) (θ : ℝ) :
    (U * quatExpI θ).re = -U.imI * Real.sin θ := by
  rw [Quaternion.re_mul, hU]; simp only [re_quatExpI, imI_quatExpI, imJ_quatExpI, imK_quatExpI]
  ring
private lemma imI_pure_mul_quatExpI {U : ℍ[ℝ]} (hU : U.re = 0) (θ : ℝ) :
    (U * quatExpI θ).imI = U.imI * Real.cos θ := by
  rw [Quaternion.imI_mul, hU]; simp only [re_quatExpI, imI_quatExpI, imJ_quatExpI, imK_quatExpI]
  ring
private lemma re_quatQuadSolve (r : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : (quatQuadSolve r θ).re =
    -(Real.sqrt ‖r‖ * (quatQuadSolveUnit (‖r‖⁻¹ • r) 0).imI) * Real.sin θ := by
  conv_lhs => rw [quatQuadSolve_def, show θ = 0 + θ by rw [zero_add], quatQuadSolveUnit_phaseShift,
    Quaternion.re_smul, smul_eq_mul, re_pure_mul_quatExpI (re_quatQuadSolveUnit_zero _)]
  ring
private lemma imI_quatQuadSolve (r : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : (quatQuadSolve r θ).imI =
    Real.sqrt ‖r‖ * (quatQuadSolveUnit (‖r‖⁻¹ • r) 0).imI * Real.cos θ := by
  conv_lhs => rw [quatQuadSolve_def, show θ = 0 + θ by rw [zero_add], quatQuadSolveUnit_phaseShift,
    Quaternion.imI_smul, smul_eq_mul, imI_pure_mul_quatExpI (re_quatQuadSolveUnit_zero _)]
  ring

/-- Universal pure-vector endpoint sum property of the CC pre-image:
`(ccPHQuinticPreimage p₀ p₁ d₀ d₁ 0 + ccPHQuinticPreimage p₀ p₁ d₀ d₁ 2).re = 0`. -/
theorem re_ccPHQuinticPreimage_zero_add_two (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3)) :
    (ccPHQuinticPreimage p₀ p₁ d₀ d₁ 0 + ccPHQuinticPreimage p₀ p₁ d₀ d₁ 2).re = 0 := by
  set dp := p₁ - p₀; set δ := ccDelta d₀ d₁ dp; set θ₀ := ccThetaZero d₀ d₁ dp
  set a₀ := Real.sqrt ‖d₀‖ * (quatQuadSolveUnit (‖d₀‖⁻¹ • d₀) 0).imI
  set a₂ := Real.sqrt ‖d₁‖ * (quatQuadSolveUnit (‖d₁‖⁻¹ • d₁) 0).imI
  rw [ccPHQuinticPreimage_def, Quaternion.re_add, hermitePHQuinticPreimage_zero,
    hermitePHQuinticPreimage_two, ccThetaTwo_def, re_quatQuadSolve, re_quatQuadSolve, Real.sin_sub]
  have htrig : -a₀ * Real.sin θ₀ + -a₂ * (Real.sin θ₀ * Real.cos δ - Real.cos θ₀ * Real.sin δ) =
      (a₂ * Real.sin δ) * Real.cos θ₀ - (a₀ + a₂ * Real.cos δ) * Real.sin θ₀ := by ring
  change -a₀ * Real.sin θ₀ + -a₂ * (Real.sin θ₀ * Real.cos δ - Real.cos θ₀ * Real.sin δ) = 0
  rw [htrig]; by_cases h0 : (a₀ + a₂ * Real.cos δ, a₂ * Real.sin δ) = (0, 0)
  · have hx := congrArg Prod.fst h0; have hy := congrArg Prod.snd h0
    dsimp only at hx hy; rw [hx, hy]; ring
  · have hθ : θ₀ = atan2 (a₂ * Real.sin δ) (a₀ + a₂ * Real.cos δ) := rfl
    rw [hθ, cos_atan2 h0, sin_atan2]; ring

/-- $C^1$ Hermite interpolation theorem for `ccPHQuinticPreimage`. -/
theorem ccPHQuinticPreimage_interpolates (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3))
    (hd₀ : d₀ ≠ 0 → ‖d₀‖⁻¹ • d₀ ≠ -quatE₀) (hd₁ : d₁ ≠ 0 → ‖d₁‖⁻¹ • d₁ ≠ -quatE₀)
    (hrhs : let r := hermitePHQuinticRhs p₀ p₁ d₀ d₁
                (ccThetaZero d₀ d₁ (p₁ - p₀)) (ccThetaTwo d₀ d₁ (p₁ - p₀))
        r ≠ 0 → ‖r‖⁻¹ • r ≠ -quatE₀) :
    let x := phQuinticCurve p₀ (ccPHQuinticPreimage p₀ p₁ d₀ d₁)
    x 0 = p₀ ∧ x 1 = p₁ ∧ deriv x 0 = d₀ ∧ deriv x 1 = d₁ :=
  hermitePHQuinticPreimage_interpolates p₀ p₁ d₀ d₁
    (ccThetaZero d₀ d₁ (p₁ - p₀)) 0 (ccThetaTwo d₀ d₁ (p₁ - p₀)) hd₀ hd₁ hrhs

/-- Global rotation-invariant $C^1$ Hermite interpolation theorem for `ccPHQuinticGlobal`:
whenever the aligned boundary velocities `d₀', d₁'` and midpoint right-hand side avoid the
negative `quatE₀`-ray when nonzero, `phQuinticCurve p₀ (ccPHQuinticGlobal p₀ p₁ d₀ d₁)`
interpolates `(p₀, p₁, d₀, d₁)`. -/
theorem ccPHQuinticGlobal_interpolates (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3))
    (hd₀' : let axis := if p₁ - p₀ ≠ 0 then p₁ - p₀ else if d₀ ≠ 0 then d₀ else d₁
      let d₀' := Quaternion.rotateVec (alignToE₀ axis) d₀
      d₀' ≠ 0 → ‖d₀'‖⁻¹ • d₀' ≠ -quatE₀)
    (hd₁' : let axis := if p₁ - p₀ ≠ 0 then p₁ - p₀ else if d₀ ≠ 0 then d₀ else d₁
      let d₁' := Quaternion.rotateVec (alignToE₀ axis) d₁
      d₁' ≠ 0 → ‖d₁'‖⁻¹ • d₁' ≠ -quatE₀)
    (hrhs' : let axis := if p₁ - p₀ ≠ 0 then p₁ - p₀ else if d₀ ≠ 0 then d₀ else d₁
      let q := alignToE₀ axis; let dp' := Quaternion.rotateVec q (p₁ - p₀)
      let d₀' := Quaternion.rotateVec q d₀; let d₁' := Quaternion.rotateVec q d₁
      let r := hermitePHQuinticRhs 0 dp' d₀' d₁'
          (ccThetaZero d₀' d₁' dp') (ccThetaTwo d₀' d₁' dp')
      r ≠ 0 → ‖r‖⁻¹ • r ≠ -quatE₀) :
    let x := phQuinticCurve p₀ (ccPHQuinticGlobal p₀ p₁ d₀ d₁)
    x 0 = p₀ ∧ x 1 = p₁ ∧ deriv x 0 = d₀ ∧ deriv x 1 = d₁ := by
  intro x; set axis := if p₁ - p₀ ≠ 0 then p₁ - p₀ else if d₀ ≠ 0 then d₀ else d₁
  set q := alignToE₀ axis; set dp' := Quaternion.rotateVec q (p₁ - p₀)
  set d₀' := Quaternion.rotateVec q d₀; set d₁' := Quaternion.rotateVec q d₁
  set V' := ccPHQuinticPreimage 0 dp' d₀' d₁'
  have hsq : star q * q = 1 := by
    rw [Quaternion.star_mul_self, normSq_alignToE₀ axis, Quaternion.coe_one]
  have hrot_inv : ∀ v, Quaternion.rotateVec (star q) (Quaternion.rotateVec q v) = v := fun v ↦ by
    rw [← Quaternion.rotateVec_mul, hsq, Quaternion.rotateVec_one]
  have hrot0 : Quaternion.rotateVec (star q) 0 = 0 := by rw [Quaternion.rotateVec_def,
    Quaternion.ofVec_zero, mul_zero, zero_mul, Quaternion.vecPart_zero]
  obtain ⟨hx0', hx1', hdx0', hdx1'⟩ :=
    ccPHQuinticPreimage_interpolates 0 dp' d₀' d₁' hd₀' hd₁' (by simpa using hrhs')
  have hcurve : ∀ t, x t = p₀ + Quaternion.rotateVec (star q) (phQuinticCurve 0 V' t) := fun t ↦ by
    have hr := phQuinticCurve_rotateVec p₀ 0 (star q) V' t
    rw [hrot0, add_zero] at hr; exact hr.symm
  have hderiv : ∀ t, deriv x t =
      Quaternion.rotateVec (star q) (deriv (phQuinticCurve 0 V') t) := fun t ↦ by
    have hlin : bezierEval 2 (fun j ↦ star q * V' j) t = star q * bezierEval 2 V' t :=
      (bezierEval_linear_map (LinearMap.mulLeft ℝ (star q)) 2 V' t).symm
    rw [show x = phQuinticCurve p₀ (fun j ↦ star q * V' j) from rfl, deriv_phQuinticCurve,
      deriv_phQuinticCurve, hlin, quatQuadVec_mul_left]
  exact ⟨by rw [hcurve 0, hx0', hrot0, add_zero], by rw [hcurve 1, hx1', hrot_inv]; abel,
    by rw [hderiv 0, hdx0', hrot_inv], by rw [hderiv 1, hdx1', hrot_inv]⟩
private lemma cross_quatSymProd_one_sub_star (W : ℍ[ℝ]) (hW : Quaternion.normSq W = 1) :
    WithLp.toLp 2 (WithLp.ofLp (quatSymProdVec 1 W) ⨯₃ WithLp.ofLp (W - star W).vecPart) =
      (2 : ℝ) • (quatQuadVec 1 - quatQuadVec W) := by
  have hns : (2 : ℝ) * (W.re ^ 2 + W.imI ^ 2 + W.imJ ^ 2 + W.imK ^ 2) = 2 := by
    rw [← Quaternion.normSq_def', hW, mul_one]
  ext i; fin_cases i <;> simp [cross_apply, quatSymProdVec_def, quatSymProd_def,
    quatQuadVec_def, quatQuad_def, Quaternion.vecPart_def, quatI_def]
  · linarith
  · ring
  · ring
private lemma cross_cc_A_B (U₀ U₂ : ℍ[ℝ]) (hU₀ : Quaternion.normSq U₀ = 1)
    (hU₂ : Quaternion.normSq U₂ = 1) : WithLp.toLp 2 (WithLp.ofLp (quatSymProdVec U₀ U₂) ⨯₃
      WithLp.ofLp (U₂ * star U₀ - U₀ * star U₂).vecPart) =
    (2 : ℝ) • (quatQuadVec U₀ - quatQuadVec U₂) := by
  set W := star U₀ * U₂
  have hU₀s : U₀ * star U₀ = 1 := by rw [Quaternion.self_mul_star, hU₀, Quaternion.coe_one]
  have hW : Quaternion.normSq W = 1 := by
    rw [show W = star U₀ * U₂ from rfl, map_mul, Quaternion.normSq_star, hU₀, hU₂, mul_one]
  have hUW : U₀ * W = U₂ := by rw [show W = star U₀ * U₂ from rfl, ← mul_assoc, hU₀s, one_mul]
  have hA : quatSymProdVec U₀ U₂ = Quaternion.rotateVec U₀ (quatSymProdVec 1 W) := by
    rw [← quatSymProdVec_mul_left, mul_one, hUW]
  have hB : (U₂ * star U₀ - U₀ * star U₂).vecPart =
      Quaternion.rotateVec U₀ ((W - star W).vecPart) := by
    have hre : (W - star W).re = 0 := by rw [Quaternion.re_sub, Quaternion.re_star, sub_self]
    have hof : Quaternion.ofVec (W - star W).vecPart = W - star W := by
      rw [Quaternion.ofVec_def]; conv_rhs => rw [← Quaternion.mkVec_re_vecPart (W - star W), hre]
    rw [Quaternion.rotateVec_def, hof, mul_sub, sub_mul, hUW, mul_assoc U₀ (star W) (star U₀),
      ← star_mul, hUW]
  rw [hA, hB, ← Quaternion.rotateVec_cross hU₀, cross_quatSymProd_one_sub_star W hW,
    Quaternion.rotateVec_smul, rotateVec_sub, ← quatQuadVec_mul_left, mul_one,
    ← quatQuadVec_mul_left, hUW]
private lemma quatQuadVec_pure_non_antipodal {M : ℍ[ℝ]} (hre : M.re = 0) (him : 0 < M.imI) :
    quatQuadVec M ≠ 0 ∧ ‖quatQuadVec M‖⁻¹ • quatQuadVec M ≠ -quatE₀ := by
  have hnorm : 0 < ‖quatQuadVec M‖ := by
    rw [norm_quatQuadVec_eq_normSq, Quaternion.normSq_def', hre]
    nlinarith [sq_nonneg M.imJ, sq_nonneg M.imK]
  have hc0 : (quatQuadVec M) 0 = M.imI ^ 2 - M.imJ ^ 2 - M.imK ^ 2 := by
    simp [quatQuadVec_def, quatQuad_def, Quaternion.vecPart_def, quatI_def, hre]; ring
  have hc1 : (quatQuadVec M) 1 = 2 * M.imI * M.imJ := by
    simp [quatQuadVec_def, quatQuad_def, Quaternion.vecPart_def, quatI_def, hre]; ring
  have hc2 : (quatQuadVec M) 2 = 2 * M.imI * M.imK := by
    simp [quatQuadVec_def, quatQuad_def, Quaternion.vecPart_def, quatI_def, hre]; ring
  refine ⟨norm_ne_zero_iff.mp hnorm.ne', fun hanti ↦ ?_⟩
  have h0 := congrArg (· 0) hanti; have h1 := congrArg (· 1) hanti; have h2 := congrArg (· 2) hanti
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, quatE₀_zero, quatE₀_one,
    quatE₀_two, neg_zero] at h0 h1 h2; rw [hc1] at h1; rw [hc2] at h2
  have hinv_pos : 0 < ‖quatQuadVec M‖⁻¹ := inv_pos.mpr hnorm
  have hmul_pos : 0 < ‖quatQuadVec M‖⁻¹ * (2 * M.imI) := mul_pos hinv_pos (by linarith)
  have hmJ : M.imJ = 0 := (mul_eq_zero.mp (by linarith :
    (‖quatQuadVec M‖⁻¹ * (2 * M.imI)) * M.imJ = 0)).resolve_left hmul_pos.ne'
  have hmK : M.imK = 0 := (mul_eq_zero.mp (by linarith :
    (‖quatQuadVec M‖⁻¹ * (2 * M.imI)) * M.imK = 0)).resolve_left hmul_pos.ne'
  rw [hc0, hmJ, hmK] at h0
  linarith [mul_pos hinv_pos (show 0 < M.imI ^ 2 - 0 ^ 2 - 0 ^ 2 by nlinarith)]
private lemma norm_unit_smul {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
private lemma quatQuadSolve_zero_of_pure_pos {M : ℍ[ℝ]} (hre : M.re = 0) (him : 0 < M.imI) :
    quatQuadSolve (quatQuadVec M) 0 = M := by
  have ⟨hr0, hanti⟩ := quatQuadVec_pure_non_antipodal hre him
  obtain ⟨ψ, hψ⟩ := (quatQuadVec_eq_iff hr0 hanti).mp rfl
  set S₀ := quatQuadSolve (quatQuadVec M) 0
  have hS₀_re : S₀.re = 0 := by rw [show S₀ = quatQuadSolve (quatQuadVec M) 0 from rfl,
    quatQuadSolve_def, Quaternion.re_smul, re_quatQuadSolveUnit_zero, smul_zero]
  have hS₀_pos : 0 < S₀.imI := by
    have hnr : 0 < ‖quatQuadVec M‖ := norm_pos_iff.mpr hr0
    set d := ‖quatQuadVec M‖⁻¹ • quatQuadVec M; have hd : ‖d‖ = 1 := norm_unit_smul hr0
    have hne_add : d + quatE₀ ≠ 0 := fun h ↦ hanti (eq_neg_of_add_eq_zero_left h)
    have hd0 : 0 < (‖quatQuadVec M‖⁻¹ • quatQuadVec M) 0 + 1 := by
      have hid : ⟪d, quatE₀⟫ = d 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
      have hsq : 0 < ‖d + quatE₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_add)
      have hnorm_sq : ‖d + quatE₀‖ ^ 2 = 2 * (1 + d 0) := by
        rw [norm_add_sq_real, hd, norm_quatE₀, hid]; ring
      change 0 < d 0 + 1; linarith
    rw [show S₀ = quatQuadSolve (quatQuadVec M) 0 from rfl, quatQuadSolve_def,
      quatQuadSolveUnit_zero, Quaternion.imI_smul, Quaternion.imI_smul, smul_eq_mul, smul_eq_mul,
      Quaternion.ofVec_def, Quaternion.imI_mkVec]; exact mul_pos (Real.sqrt_pos.mpr hnr)
      (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne_add)) (by simpa using hd0))
  have hM_eq : M = S₀ * quatExpI ψ := by
    conv_lhs => rw [hψ, quatQuadSolve_def, show ψ = 0 + ψ by rw [zero_add],
      quatQuadSolveUnit_phaseShift, ← smul_mul_assoc]
    rw [show S₀ = quatQuadSolve (quatQuadVec M) 0 from rfl, quatQuadSolve_def]
  have hre_eq : M.re = -S₀.imI * Real.sin ψ := by rw [hM_eq, re_pure_mul_quatExpI hS₀_re]
  have him_eq : M.imI = S₀.imI * Real.cos ψ := by rw [hM_eq, imI_pure_mul_quatExpI hS₀_re]
  have hsin : Real.sin ψ = 0 := by nlinarith
  have hcos_sq : Real.cos ψ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq ψ]
  have hcos : Real.cos ψ = 1 :=
    (sq_eq_one_iff.mp hcos_sq).resolve_right fun hm1 ↦ by rw [hm1] at him_eq; nlinarith
  have hexp : quatExpI ψ = 1 := by ext <;> simp [hcos, hsin]
  rw [hM_eq, hexp, mul_one]
private lemma inner_eq_dotProduct_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, dotProduct, Fin.sum_univ_three]
  simp [RCLike.inner_apply]; ring
private lemma cross_perp_parallel_aux (A B n : EuclideanSpace ℝ (Fin 3))
    (hAn : ⟪A, n⟫ = 0) (hBn : ⟪B, n⟫ = 0) :
    let V := WithLp.toLp 2 (WithLp.ofLp A ⨯₃ WithLp.ofLp B); ⟪V, n⟫ • V = ⟪V, V⟫ • n := by
  intro V
  have hVn : WithLp.toLp 2 (WithLp.ofLp V ⨯₃ WithLp.ofLp n) = 0 := by
    ext i; change ((WithLp.ofLp A ⨯₃ WithLp.ofLp B) ⨯₃ WithLp.ofLp n) i = 0
    rw [cross_cross_eq_smul_sub_smul, ← inner_eq_dotProduct_fin3 A n,
      ← inner_eq_dotProduct_fin3 B n, hAn, hBn]; simp
  have h0' : WithLp.toLp 2 (WithLp.ofLp V ⨯₃ WithLp.ofLp (WithLp.toLp 2
      (WithLp.ofLp V ⨯₃ WithLp.ofLp n))) = 0 := by
    rw [hVn]; ext i; simp only [WithLp.ofLp_zero, map_zero, Pi.zero_apply, PiLp.zero_apply]
  ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h0'
  change (WithLp.ofLp V ⨯₃ (WithLp.ofLp V ⨯₃ WithLp.ofLp n)) i = 0 at hi
  rw [cross_cross_eq_smul_sub_smul', ← inner_eq_dotProduct_fin3 V n,
    ← inner_eq_dotProduct_fin3 V V] at hi; exact sub_eq_zero.mp hi
private lemma neg_two_smul_sub_inner_pos (u v : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hne : u ≠ v) (ha : 0 < a) (hb : 0 < b) :
    ⟪(2 : ℝ) • (u - v), b • v - a • u⟫ < 0 := by
  have hlt1 : ⟪u, v⟫ < 1 := by
    have hcs : ⟪u, v⟫ ≤ 1 := by simpa [hu, hv] using (abs_le.mp (abs_real_inner_le_norm u v)).2
    refine lt_of_le_of_ne hcs fun heq ↦ hne ?_
    have hsq : ‖u - v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu, hv, heq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hcalc : ⟪(2 : ℝ) • (u - v), b • v - a • u⟫ = -2 * (a + b) * (1 - ⟪u, v⟫) := by
    rw [real_inner_smul_left, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq v,
      hu, hv, real_inner_comm v u]; ring
  rw [hcalc]; nlinarith
private lemma ccCoplanarityCoeffs_ne_zero {d₀ d₁ c₁' : EuclideanSpace ℝ (Fin 3)}
    {k δt : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0)
    (hanti₀ : ‖d₀‖⁻¹ • d₀ ≠ -quatE₀) (hanti₁ : ‖d₁‖⁻¹ • d₁ ≠ -quatE₀)
    (hc₁' : c₁' = k • quatSymProdVec (quatQuadSolveUnit (‖d₀‖⁻¹ • d₀) 0 * quatExpI (δt / 2))
      (quatQuadSolveUnit (‖d₁‖⁻¹ • d₁) 0 * quatExpI (-(δt / 2))))
    (hnondeg : WithLp.toLp 2 (WithLp.ofLp c₁' ⨯₃ WithLp.ofLp (d₁ - d₀)) ≠ 0) :
    let U₀ := quatQuadSolveUnit (‖d₀‖⁻¹ • d₀) 0; let U₂ := quatQuadSolveUnit (‖d₁‖⁻¹ • d₁) 0
    let n := WithLp.toLp 2 (WithLp.ofLp c₁' ⨯₃ WithLp.ofLp (d₁ - d₀))
    (⟪quatSymProdVec U₀ U₂, n⟫, ⟪(U₂ * star U₀ - U₀ * star U₂).vecPart, n⟫) ≠ (0, 0) := by
  intro U₀ U₂ n h0
  have hu0_norm := norm_unit_smul hd₀; have hu2_norm := norm_unit_smul hd₁
  have hu0 : quatQuadVec U₀ = ‖d₀‖⁻¹ • d₀ := quatQuadVec_quatQuadSolveUnit hu0_norm hanti₀ 0
  have hu2 : quatQuadVec U₂ = ‖d₁‖⁻¹ • d₁ := quatQuadVec_quatQuadSolveUnit hu2_norm hanti₁ 0
  set A := quatSymProdVec U₀ U₂; set B := (U₂ * star U₀ - U₀ * star U₂).vecPart
  set V := WithLp.toLp 2 (WithLp.ofLp A ⨯₃ WithLp.ofLp B)
  have hV_eq : V = (2 : ℝ) • (‖d₀‖⁻¹ • d₀ - ‖d₁‖⁻¹ • d₁) := by
    rw [show V = WithLp.toLp 2 (WithLp.ofLp A ⨯₃ WithLp.ofLp B) from rfl,
      cross_cc_A_B U₀ U₂ (normSq_quatQuadSolveUnit hanti₀ 0) (normSq_quatQuadSolveUnit hanti₁ 0),
      hu0, hu2]
  have hV_mul_n := cross_perp_parallel_aux A B n (congrArg Prod.fst h0) (congrArg Prod.snd h0)
  dsimp only at hV_mul_n
  by_cases hV0 : V = 0
  · have h2 : (2 : ℝ) • (‖d₀‖⁻¹ • d₀ - ‖d₁‖⁻¹ • d₁) = 0 := by rw [← hV_eq, hV0]
    have hue : ‖d₀‖⁻¹ • d₀ = ‖d₁‖⁻¹ • d₁ := sub_eq_zero.mp (smul_right_injective
      (EuclideanSpace ℝ (Fin 3)) (by norm_num : (2 : ℝ) ≠ 0) (by simpa using h2))
    have hne_u : ‖d₀‖⁻¹ • d₀ ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hd₀)) hd₀
    have hanti_u : ‖‖d₀‖⁻¹ • d₀‖⁻¹ • (‖d₀‖⁻¹ • d₀) ≠ -quatE₀ := by rwa [hu0_norm, inv_one, one_smul]
    obtain ⟨ψ, hψ⟩ := (quatQuadVec_eq_iff hne_u hanti_u).mp (by rw [hu2, hue])
    have hU₂_eq : U₂ = U₀ * quatExpI ψ := by conv_lhs =>
      rw [hψ, quatQuadSolve_def, hu0_norm, Real.sqrt_one, one_smul, inv_one, one_smul,
        show ψ = 0 + ψ by rw [zero_add], quatQuadSolveUnit_phaseShift]
    have hS_par : quatSymProdVec (U₀ * quatExpI (δt / 2)) (U₂ * quatExpI (-(δt / 2))) =
        ((2 : ℝ) * Real.cos (δt - ψ)) • (‖d₀‖⁻¹ • d₀) := by
      have hsm := quatSymProdVec_mul_quatExpI (U₀ * quatExpI (δt / 2))
        (U₀ * quatExpI (ψ - δt / 2)) (-(ψ - δt / 2))
      rw [mul_assoc, ← quatExpI_add, mul_assoc, ← quatExpI_add, add_neg_cancel, quatExpI_zero,
        mul_one] at hsm
      rw [hU₂_eq, mul_assoc, ← quatExpI_add, show ψ + -(δt / 2) = ψ - δt / 2 by ring, ← hsm,
        show δt / 2 + -(ψ - δt / 2) = δt - ψ by ring, quatSymProdVec_mul_quatExpI_self, hu0]
    have hd_par : d₁ - d₀ = (‖d₁‖ - ‖d₀‖) • (‖d₀‖⁻¹ • d₀) := calc
      d₁ - d₀ = ‖d₁‖ • (‖d₁‖⁻¹ • d₁) - ‖d₀‖ • (‖d₀‖⁻¹ • d₀) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd₁), smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd₀), one_smul, one_smul]
      _ = (‖d₁‖ - ‖d₀‖) • (‖d₀‖⁻¹ • d₀) := by rw [← hue, ← sub_smul]
    apply hnondeg; rw [hc₁', hS_par, smul_smul, hd_par]
    change WithLp.toLp 2 (((k * (2 * Real.cos (δt - ψ))) • WithLp.ofLp (‖d₀‖⁻¹ • d₀)) ⨯₃
      ((‖d₁‖ - ‖d₀‖) • WithLp.ofLp (‖d₀‖⁻¹ • d₀))) = 0
    rw [LinearMap.map_smul₂, map_smul, cross_self, smul_zero, smul_zero, WithLp.toLp_zero]
  · have hV_sq_pos : 0 < ⟪V, V⟫ := real_inner_self_pos.mpr hV0
    have hV_dot_n_ne : ⟪V, n⟫ ≠ 0 := fun h0' ↦ by
      rw [h0', zero_smul] at hV_mul_n
      exact hnondeg ((smul_eq_zero.mp hV_mul_n.symm).resolve_left hV_sq_pos.ne')
    have hn_dot_d : ⟪n, d₁ - d₀⟫ = 0 := by
      rw [inner_eq_dotProduct_fin3]; dsimp only [n]; rw [dotProduct_comm, dot_cross_self]
    have hV_dot_d : ⟪V, d₁ - d₀⟫ = 0 := by
      have hdot := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪v, d₁ - d₀⟫) hV_mul_n
      rw [real_inner_smul_left, real_inner_smul_left, hn_dot_d, mul_zero] at hdot
      exact (mul_eq_zero.mp hdot).resolve_left hV_dot_n_ne
    have hinner_neg : ⟪V, d₁ - d₀⟫ < 0 := by
      have he_ne : ‖d₀‖⁻¹ • d₀ ≠ ‖d₁‖⁻¹ • d₁ :=
        fun he ↦ hV0 (by rw [hV_eq, he, sub_self, smul_zero])
      have hsub : d₁ - d₀ = ‖d₁‖ • (‖d₁‖⁻¹ • d₁) - ‖d₀‖ • (‖d₀‖⁻¹ • d₀) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd₁), smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd₀), one_smul, one_smul]
      rw [hV_eq, hsub]; exact neg_two_smul_sub_inner_pos _ _ ‖d₀‖ ‖d₁‖ hu0_norm hu2_norm he_ne
        (norm_pos_iff.mpr hd₀) (norm_pos_iff.mpr hd₁)
    linarith
private lemma cos_sin_eq_of_perp_and_nonneg {a b δ δt : ℝ} (hab : (a, b) ≠ (0, 0))
    (h1 : Real.cos δ * a + Real.sin δ * b = 0) (h2 : Real.cos δt * a + Real.sin δt * b = 0)
    (hneg_absurd : Real.cos δ = -Real.cos δt → Real.sin δ = -Real.sin δt → False) :
    Real.cos δ = Real.cos δt ∧ Real.sin δ = Real.sin δt := by
  have hdet : Real.cos δ * Real.sin δt - Real.sin δ * Real.cos δt = 0 := by
    have ha : (Real.cos δ * Real.sin δt - Real.sin δ * Real.cos δt) * a = 0 := by
      linear_combination Real.sin δt * h1 - Real.sin δ * h2
    have hb : (Real.cos δ * Real.sin δt - Real.sin δ * Real.cos δt) * b = 0 := by
      linear_combination -Real.cos δt * h1 + Real.cos δ * h2
    by_contra hne; exact hab (Prod.ext ((mul_eq_zero.mp ha).resolve_left hne)
      ((mul_eq_zero.mp hb).resolve_left hne))
  have hcs1 := Real.cos_sq_add_sin_sq δ; have hcs2 := Real.cos_sq_add_sin_sq δt
  have hdot_sq : (Real.cos δ * Real.cos δt + Real.sin δ * Real.sin δt) ^ 2 = 1 := by nlinarith
  rcases sq_eq_one_iff.mp hdot_sq with hp | hm
  · have _ : (Real.cos δ - Real.cos δt) ^ 2 + (Real.sin δ - Real.sin δt) ^ 2 = 0 := by linarith
    have hc : (Real.cos δ - Real.cos δt) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.sin δ - Real.sin δt)]
    have hs : (Real.sin δ - Real.sin δt) ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hc), sub_eq_zero.mp (sq_eq_zero_iff.mp hs)⟩
  · exfalso
    have _ : (Real.cos δ + Real.cos δt) ^ 2 + (Real.sin δ + Real.sin δt) ^ 2 = 0 := by linarith
    exact hneg_absurd (by nlinarith [sq_nonneg (Real.sin δ + Real.sin δt)])
      (by nlinarith [sq_nonneg (Real.cos δ + Real.cos δt)])
private lemma cos_sin_atan2_eq_of_perp {x y φ : ℝ}
    (hre : -x * Real.sin φ + y * Real.cos φ = 0) (him : 0 < x * Real.cos φ + y * Real.sin φ) :
    Real.cos (atan2 y x) = Real.cos φ ∧ Real.sin (atan2 y x) = Real.sin φ := by
  have hxy_ne : (x, y) ≠ (0, 0) := fun h0 ↦ by
    have hx0 := congrArg Prod.fst h0; have hy0 := congrArg Prod.snd h0
    dsimp only at hx0 hy0; rw [hx0, hy0] at him; simp at him
  have hxy_pos : 0 < x ^ 2 + y ^ 2 := by
    rcases (show x ≠ 0 ∨ y ≠ 0 from by
      by_contra h; push Not at h; exact hxy_ne (Prod.ext h.1 h.2)) with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
  set R := Real.sqrt (x ^ 2 + y ^ 2); have hR_pos : 0 < R := Real.sqrt_pos.mpr hxy_pos
  have hR_sq : R ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hxy_pos.le
  have hcs := Real.cos_sq_add_sin_sq φ
  have him_R : x * Real.cos φ + y * Real.sin φ = R := by
    have hsq : (x * Real.cos φ + y * Real.sin φ) ^ 2 = R ^ 2 := by nlinarith
    nlinarith
  have hc : x = R * Real.cos φ := by
    have h2 : R * x = R ^ 2 * Real.cos φ := calc
      R * x = (x * Real.cos φ + y * Real.sin φ) * x := by rw [him_R]
      _ = (x ^ 2 + y ^ 2) * Real.cos φ := by linear_combination -y * hre
      _ = R ^ 2 * Real.cos φ := by rw [hR_sq]
    nlinarith
  have hs : y = R * Real.sin φ := by
    have h2 : R * y = R ^ 2 * Real.sin φ := calc
      R * y = (x * Real.cos φ + y * Real.sin φ) * y := by rw [him_R]
      _ = (x ^ 2 + y ^ 2) * Real.sin φ := by linear_combination x * hre
      _ = R ^ 2 * Real.sin φ := by rw [hR_sq]
    nlinarith
  have hrt : Real.sqrt (x ^ 2 + y ^ 2) = R := rfl; rw [cos_atan2 hxy_ne, sin_atan2, hrt]
  exact ⟨by rw [hc]; field_simp [hR_pos.ne'], by rw [hs]; field_simp [hR_pos.ne']⟩

/-- Degree-reduction theorem for the CC criterion on PH cubic Hermite data: when `(p₀, p₁, d₀, d₁)`
arises from a non-degenerate PH cubic pre-image `(L₀, L₂)` whose endpoint sum `L₀ + L₂` is pure
vector with positive `i`-component, `ccPHQuinticPreimage p₀ p₁ d₀ d₁` equals
`![L₀, (1 / 2 : ℝ) • (L₀ + L₂), L₂]`. -/
theorem ccPHQuintic_eq_phCubic_of_cubicData (p₀ p₁ d₀ d₁ : EuclideanSpace ℝ (Fin 3))
    (L₀ L₂ : ℍ[ℝ]) (hd₀_eq : d₀ = quatQuadVec L₀) (hd₁_eq : d₁ = quatQuadVec L₂)
    (hp_eq : p₁ - p₀ = (1 / 3 : ℝ) • d₀ + (1 / 6 : ℝ) • quatSymProdVec L₀ L₂ + (1 / 3 : ℝ) • d₁)
    (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) (hanti₀ : ‖d₀‖⁻¹ • d₀ ≠ -quatE₀)
    (hanti₁ : ‖d₁‖⁻¹ • d₁ ≠ -quatE₀)
    (hnondeg : WithLp.toLp 2 (WithLp.ofLp ((3 : ℝ) • (p₁ - p₀) - d₀ - d₁) ⨯₃
        WithLp.ofLp (d₁ - d₀)) ≠ 0) (hre : (L₀ + L₂).re = 0) (him : 0 < (L₀ + L₂).imI) :
    ccPHQuinticPreimage p₀ p₁ d₀ d₁ = ![L₀, (1 / 2 : ℝ) • (L₀ + L₂), L₂] := by
  obtain ⟨φ₀, hL₀⟩ := (quatQuadVec_eq_iff hd₀ hanti₀).mp hd₀_eq.symm
  obtain ⟨φ₂, hL₂⟩ := (quatQuadVec_eq_iff hd₁ hanti₁).mp hd₁_eq.symm
  set dp := p₁ - p₀; set c₁' := (3 : ℝ) • dp - d₀ - d₁
  set n := WithLp.toLp 2 (WithLp.ofLp c₁' ⨯₃ WithLp.ofLp (d₁ - d₀))
  set U₀ := quatQuadSolveUnit (‖d₀‖⁻¹ • d₀) 0; set U₂ := quatQuadSolveUnit (‖d₁‖⁻¹ • d₁) 0
  set δ := ccDelta d₀ d₁ dp; set θ₀ := ccThetaZero d₀ d₁ dp; set θ₂ := ccThetaTwo d₀ d₁ dp
  have hc₁' : c₁' = (1 / 2 : ℝ) • quatSymProdVec L₀ L₂ := by dsimp only [c₁']; rw [hp_eq]; module
  have hscale_pos : 0 < (1 / 2 : ℝ) * (Real.sqrt ‖d₀‖ * Real.sqrt ‖d₁‖) := mul_pos (by norm_num)
    (mul_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr hd₀)) (Real.sqrt_pos.mpr (norm_pos_iff.mpr hd₁)))
  have hS_true : quatSymProdVec L₀ L₂ = (Real.sqrt ‖d₀‖ * Real.sqrt ‖d₁‖) •
      quatSymProdVec (U₀ * quatExpI ((φ₀ - φ₂) / 2)) (U₂ * quatExpI (-((φ₀ - φ₂) / 2))) := by
    have h0 : L₀ = Real.sqrt ‖d₀‖ • (U₀ * quatExpI φ₀) := by conv_lhs =>
      rw [hL₀, quatQuadSolve_def, show φ₀ = 0 + φ₀ by rw [zero_add], quatQuadSolveUnit_phaseShift]
    have h2 : L₂ = Real.sqrt ‖d₁‖ • (U₂ * quatExpI φ₂) := by conv_lhs =>
      rw [hL₂, quatQuadSolve_def, show φ₂ = 0 + φ₂ by rw [zero_add], quatQuadSolveUnit_phaseShift]
    rw [h0, h2, quatSymProdVec_smul_left, quatSymProdVec_smul_right, smul_smul]; congr 1
    have h := quatSymProdVec_mul_quatExpI (U₀ * quatExpI ((φ₀ - φ₂) / 2))
      (U₂ * quatExpI (-((φ₀ - φ₂) / 2))) ((φ₀ + φ₂) / 2)
    rw [mul_assoc, ← quatExpI_add, mul_assoc, ← quatExpI_add,
      show (φ₀ - φ₂) / 2 + (φ₀ + φ₂) / 2 = φ₀ by ring,
      show -((φ₀ - φ₂) / 2) + (φ₀ + φ₂) / 2 = φ₂ by ring] at h; exact h
  have hc₁'_S : c₁' = ((1 / 2 : ℝ) * (Real.sqrt ‖d₀‖ * Real.sqrt ‖d₁‖)) •
      quatSymProdVec (U₀ * quatExpI ((φ₀ - φ₂) / 2)) (U₂ * quatExpI (-((φ₀ - φ₂) / 2))) := by
    rw [hc₁', hS_true, smul_smul]
  have hc₁'_ne : c₁' ≠ 0 := fun hz ↦ hnondeg (by dsimp only [n]; rw [hz]; ext i; simp)
  have hAB_ne := ccCoplanarityCoeffs_ne_zero hd₀ hd₁ hanti₀ hanti₁ hc₁'_S hnondeg
  have hS_perp : Real.cos δ * ⟪quatSymProdVec U₀ U₂, n⟫ +
      Real.sin δ * ⟪(U₂ * star U₀ - U₀ * star U₂).vecPart, n⟫ = 0 := by
    have hcop := ccDelta_coplanar d₀ d₁ dp; dsimp only at hcop
    rwa [quatSymProdVec_mul_quatExpI_split, inner_add_left, real_inner_smul_left,
      real_inner_smul_left] at hcop
  have hS_true_perp : Real.cos (φ₀ - φ₂) * ⟪quatSymProdVec U₀ U₂, n⟫ +
      Real.sin (φ₀ - φ₂) * ⟪(U₂ * star U₀ - U₀ * star U₂).vecPart, n⟫ = 0 := by
    have hn_perp : ⟪c₁', n⟫ = 0 := by
      rw [inner_eq_dotProduct_fin3]; dsimp only [n]; exact dot_self_cross _ _
    have hmul : ((1 / 2 : ℝ) * (Real.sqrt ‖d₀‖ * Real.sqrt ‖d₁‖)) *
        ⟪quatSymProdVec (U₀ * quatExpI ((φ₀ - φ₂) / 2))
          (U₂ * quatExpI (-((φ₀ - φ₂) / 2))), n⟫ = 0 := by
      rw [← real_inner_smul_left, ← hc₁'_S, hn_perp]
    have h0 := (mul_eq_zero.mp hmul).resolve_left hscale_pos.ne'
    rwa [quatSymProdVec_mul_quatExpI_split, inner_add_left, real_inner_smul_left,
      real_inner_smul_left] at h0
  have hδ_cs : Real.cos δ = Real.cos (φ₀ - φ₂) ∧ Real.sin δ = Real.sin (φ₀ - φ₂) := by
    refine cos_sin_eq_of_perp_and_nonneg hAB_ne hS_perp hS_true_perp fun hc hs ↦ ?_
    have hS_neg : quatSymProdVec (U₀ * quatExpI (δ / 2)) (U₂ * quatExpI (-(δ / 2))) =
        -quatSymProdVec (U₀ * quatExpI ((φ₀ - φ₂) / 2)) (U₂ * quatExpI (-((φ₀ - φ₂) / 2))) := by
      rw [quatSymProdVec_mul_quatExpI_split, quatSymProdVec_mul_quatExpI_split, hc, hs,
        neg_smul, neg_smul, ← neg_add]
    have hnn := ccDelta_inner_nonneg d₀ d₁ dp; dsimp only at hnn; rw [hS_neg, inner_neg_left] at hnn
    have hnorm_pos : 0 < ⟪c₁', c₁'⟫ := real_inner_self_pos.mpr hc₁'_ne
    have heq : ⟪c₁', c₁'⟫ = ((1 / 2 : ℝ) * (Real.sqrt ‖d₀‖ * Real.sqrt ‖d₁‖)) *
        ⟪quatSymProdVec (U₀ * quatExpI ((φ₀ - φ₂) / 2))
          (U₂ * quatExpI (-((φ₀ - φ₂) / 2))), c₁'⟫ := by
      nth_rw 1 [hc₁'_S]; rw [real_inner_smul_left]
    nlinarith
  set a₀ := Real.sqrt ‖d₀‖ * U₀.imI; set a₂ := Real.sqrt ‖d₁‖ * U₂.imI
  set x := a₀ + a₂ * Real.cos δ; set y := a₂ * Real.sin δ
  have hre_sys : -x * Real.sin φ₀ + y * Real.cos φ₀ = 0 := by
    rw [Quaternion.re_add, hL₀, hL₂, re_quatQuadSolve, re_quatQuadSolve, show φ₂ = φ₀ - (φ₀ - φ₂)
      by ring, Real.sin_sub, ← hδ_cs.1, ← hδ_cs.2] at hre
    dsimp only [x, y, a₀, a₂, U₀, U₂] at hre ⊢; linarith
  have him_sys : 0 < x * Real.cos φ₀ + y * Real.sin φ₀ := by
    rw [Quaternion.imI_add, hL₀, hL₂, imI_quatQuadSolve, imI_quatQuadSolve, show φ₂ = φ₀ - (φ₀ - φ₂)
      by ring, Real.cos_sub, ← hδ_cs.1, ← hδ_cs.2] at him
    dsimp only [x, y, a₀, a₂, U₀, U₂] at him ⊢; linarith
  have hθ₀_cs : Real.cos θ₀ = Real.cos φ₀ ∧ Real.sin θ₀ = Real.sin φ₀ := by
    simpa only [show atan2 y x = θ₀ from rfl] using cos_sin_atan2_eq_of_perp hre_sys him_sys
  have hV₀_eq : quatQuadSolve d₀ θ₀ = L₀ := by
    have hexp0 : quatExpI θ₀ = quatExpI φ₀ := by ext <;> simp [hθ₀_cs.1, hθ₀_cs.2]
    conv_rhs => rw [hL₀, quatQuadSolve_def, show φ₀ = 0 + φ₀ by rw [zero_add],
      quatQuadSolveUnit_phaseShift]
    rw [quatQuadSolve_def, show θ₀ = 0 + θ₀ by rw [zero_add], quatQuadSolveUnit_phaseShift, hexp0]
  have hV₂_eq : quatQuadSolve d₁ θ₂ = L₂ := by
    have hθ₂_cs : Real.cos θ₂ = Real.cos φ₂ ∧ Real.sin θ₂ = Real.sin φ₂ := by
      rw [show θ₂ = θ₀ - δ from rfl, Real.cos_sub, Real.sin_sub, hθ₀_cs.1, hθ₀_cs.2, hδ_cs.1,
        hδ_cs.2, ← Real.cos_sub, ← Real.sin_sub, show φ₀ - (φ₀ - φ₂) = φ₂ by ring]; exact ⟨rfl, rfl⟩
    have hexp2 : quatExpI θ₂ = quatExpI φ₂ := by ext <;> simp [hθ₂_cs.1, hθ₂_cs.2]
    conv_rhs => rw [hL₂, quatQuadSolve_def, show φ₂ = 0 + φ₂ by rw [zero_add],
      quatQuadSolveUnit_phaseShift]
    rw [quatQuadSolve_def, show θ₂ = 0 + θ₂ by rw [zero_add], quatQuadSolveUnit_phaseShift, hexp2]
  have hr_eq : hermitePHQuinticRhs p₀ p₁ d₀ d₁ θ₀ θ₂ = quatQuadVec ((5 : ℝ) • (L₀ + L₂)) := by
    dsimp only [dp] at hp_eq; rw [hermitePHQuinticRhs_def, hV₀_eq, hV₂_eq, hp_eq,
      quatQuadVec_smul, quatQuadVec_add, ← hd₀_eq, ← hd₁_eq]; norm_num; module
  have hW_eq : quatQuadSolve (hermitePHQuinticRhs p₀ p₁ d₀ d₁ θ₀ θ₂) 0 = (5 : ℝ) • (L₀ + L₂) := by
    rw [hr_eq]; exact quatQuadSolve_zero_of_pure_pos (by rw [Quaternion.re_smul, hre, smul_zero])
      (by rw [Quaternion.imI_smul, smul_eq_mul]; positivity)
  funext j; fin_cases j
  · simpa [ccPHQuinticPreimage_def] using hV₀_eq
  · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
      ccPHQuinticPreimage_def, hermitePHQuinticPreimage_one]
    rw [show ccThetaZero d₀ d₁ (p₁ - p₀) = θ₀ from rfl, show ccThetaTwo d₀ d₁ (p₁ - p₀) = θ₂
      from rfl, hW_eq, hV₀_eq, hV₂_eq, smul_sub, smul_smul, smul_smul, ← sub_smul]; norm_num
  · simpa [ccPHQuinticPreimage_def] using hV₂_eq

end CCCriterion

/-! ### 5. Concrete Nontrivial Spatial PH Quintic Witnesses -/

section Witnesses
private lemma witness_d0_props : let d₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    d₀ ≠ 0 ∧ ‖d₀‖⁻¹ • d₀ ≠ -quatE₀ := by
  intro d₀; refine ⟨fun h ↦ by have h0 := congrArg (· 0) h; simp [d₀] at h0, fun h ↦ ?_⟩
  have h0 := congrArg (· 0) h; simp [d₀] at h0; linarith [inv_nonneg.mpr (norm_nonneg d₀)]
private lemma witness_d1_props : let d₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 2, 2]
    d₁ ≠ 0 ∧ ‖d₁‖⁻¹ • d₁ ≠ -quatE₀ := by
  intro d₁; refine ⟨fun h ↦ by have h1 := congrArg (· 1) h; simp [d₁] at h1, fun h ↦ ?_⟩
  have h1 := congrArg (· 1) h; simp [d₁] at h1
private lemma witness_S_val :
    quatSymProdVec (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ⟨0, 1, 1, 1⟩ = WithLp.toLp 2 ![2, 2, 2] := by
  ext i; fin_cases i <;>
    (simp [quatSymProdVec_def, quatSymProd_def, Quaternion.vecPart_def, quatI_def]; norm_num)
private lemma witness_quatQuadSolve_e0 :
    quatQuadSolve (WithLp.toLp 2 ![1, 0, 0]) 0 = ⟨0, 1, 0, 0⟩ := by
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hsq1 : ‖v‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [v]
  have hsq2 : ‖v + quatE₀‖ ^ 2 = 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [v]; norm_num
  have hnorm : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have hsum : ‖v + quatE₀‖ = 2 := by nlinarith [norm_nonneg (v + quatE₀)]
  rw [quatQuadSolve_def, show (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = v from rfl,
    hnorm, Real.sqrt_one, one_smul, inv_one, one_smul, quatQuadSolveUnit_zero, hsum]
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, v]; norm_num
private lemma witness_quatQuadSolve_neg1_2_2 :
    quatQuadSolve (WithLp.toLp 2 ![-1, 2, 2]) 0 = ⟨0, 1, 1, 1⟩ := by
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 2, 2]
  have hsq3 : ‖v‖ ^ 2 = 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [v]; norm_num
  have hnorm : ‖v‖ = 3 := by nlinarith [norm_nonneg v]
  have hsum : ‖(3 : ℝ)⁻¹ • v + quatE₀‖ = 2 / Real.sqrt 3 := by
    have hsq : ‖(3 : ℝ)⁻¹ • v + quatE₀‖ ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, div_pow, Real.sq_sqrt (by norm_num)]
      simp [v]; norm_num
    nlinarith [norm_nonneg ((3 : ℝ)⁻¹ • v + quatE₀),
      div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg 3)]
  have hrt : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
    rw [← mul_div_assoc, ← sq, Real.sq_sqrt (by norm_num)]
  rw [quatQuadSolve_def, show (WithLp.toLp 2 ![-1, 2, 2] : EuclideanSpace ℝ (Fin 3)) = v from rfl,
    hnorm, quatQuadSolveUnit_zero, hsum, inv_div]
  ext
  · simp [Quaternion.ofVec_def, Quaternion.mkVec_def, v]
  · simp [Quaternion.ofVec_def, Quaternion.mkVec_def, v]; nlinarith [hrt]
  · simp [Quaternion.ofVec_def, Quaternion.mkVec_def, v]; nlinarith [hrt]
  · simp [Quaternion.ofVec_def, Quaternion.mkVec_def, v]; nlinarith [hrt]

/-- Concrete PH cubic degree-reduction witness: on the spatial cubic data generated by
`L₀ = ⟨0, 1, 0, 0⟩` and `L₂ = ⟨0, 1, 1, 1⟩`, `ccPHQuinticPreimage` recovers the degree-elevated
cubic pre-image `![L₀, (1 / 2 : ℝ) • (L₀ + L₂), L₂]` and interpolates `(p₀, p₁, d₀, d₁)`. -/
private theorem ccPHQuintic_cubic_reduction_witness :
    let L₀ : ℍ[ℝ] := ⟨0, 1, 0, 0⟩; let L₂ : ℍ[ℝ] := ⟨0, 1, 1, 1⟩
    let p₀ : EuclideanSpace ℝ (Fin 3) := 0; let d₀ := quatQuadVec L₀; let d₁ := quatQuadVec L₂
    let p₁ := (1 / 3 : ℝ) • d₀ + (1 / 6 : ℝ) • quatSymProdVec L₀ L₂ + (1 / 3 : ℝ) • d₁
    ccPHQuinticPreimage p₀ p₁ d₀ d₁ = ![L₀, (1 / 2 : ℝ) • (L₀ + L₂), L₂] ∧
      phQuinticCurve p₀ (ccPHQuinticPreimage p₀ p₁ d₀ d₁) 0 = p₀ ∧
      phQuinticCurve p₀ (ccPHQuinticPreimage p₀ p₁ d₀ d₁) 1 = p₁ ∧
      deriv (phQuinticCurve p₀ (ccPHQuinticPreimage p₀ p₁ d₀ d₁)) 0 = d₀ ∧
      deriv (phQuinticCurve p₀ (ccPHQuinticPreimage p₀ p₁ d₀ d₁)) 1 = d₁ := by
  intro L₀ L₂ p₀ d₀ d₁ p₁
  have hd₀_val : d₀ = WithLp.toLp 2 ![1, 0, 0] := by ext i; fin_cases i <;>
    simp [d₀, L₀, quatQuadVec_def, quatQuad_def, Quaternion.vecPart_def, quatI_def]
  have hd₁_val : d₁ = WithLp.toLp 2 ![-1, 2, 2] := by ext i; fin_cases i <;>
    simp [d₁, L₂, quatQuadVec_def, quatQuad_def, Quaternion.vecPart_def, quatI_def] <;> norm_num
  have ⟨hd₀, hanti₀⟩ := witness_d0_props; rw [← hd₀_val] at hd₀ hanti₀
  have ⟨hd₁, hanti₁⟩ := witness_d1_props; rw [← hd₁_val] at hd₁ hanti₁
  have hnondeg : WithLp.toLp 2 (WithLp.ofLp ((3 : ℝ) • (p₁ - p₀) - d₀ - d₁) ⨯₃
      WithLp.ofLp (d₁ - d₀)) ≠ 0 := fun h ↦ by
    have h2 := congrArg (· 2) h; have hS := witness_S_val
    change quatSymProdVec L₀ L₂ = WithLp.toLp 2 ![2, 2, 2] at hS
    simp only [p₁, p₀, sub_zero, hS, hd₀_val, hd₁_val, cross_apply] at h2; norm_num at h2
  have hred := ccPHQuintic_eq_phCubic_of_cubicData p₀ p₁ d₀ d₁ L₀ L₂ rfl rfl (by simp [p₀, p₁])
    hd₀ hd₁ hanti₀ hanti₁ hnondeg (by simp [L₀, L₂]) (by simp [L₀, L₂])
  refine ⟨hred, by rw [hred, phQuinticCurve_at_zero], ?_,
    (by rw [hred, deriv_phQuinticCurve_zero]; simp [d₀]),
    (by rw [hred, deriv_phQuinticCurve_one]; simp [d₁])⟩
  rw [hred, phQuinticCurve_at_one]; simp only [phQuinticControlPoints_five,
    phQuinticControlPoints_four, phQuinticControlPoints_three, phQuinticControlPoints_two,
    phQuinticControlPoints_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    quatQuadVec_smul, quatQuadVec_add, quatSymProdVec_smul_left, quatSymProdVec_smul_right,
    quatSymProdVec_add_left, quatSymProdVec_add_right, quatSymProdVec_self]
  norm_num; dsimp [p₀, p₁, d₀, d₁]; module

/-- Concrete non-cubic spatial Hermite PH quintic witness: interpolates
`p₀ = (0, 0, 0)`, `p₁ = (1, 1, 1)`, `d₀ = (1, 0, 0)`, `d₁ = (-1, 2, 2)` at `θ₀ = θ₁ = θ₂ = 0`
with polynomial parametric speed `‖deriv x t‖ = Quaternion.normSq (bezierEval 2 A t)` and
genuinely quintic middle pre-image `A 1 ≠ (1 / 2 : ℝ) • (A 0 + A 2)`. -/
private theorem hermitePHQuintic_spatial_witness : let p₀ : EuclideanSpace ℝ (Fin 3) := 0
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let d₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let d₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 2, 2]
    let A := hermitePHQuinticPreimage p₀ p₁ d₀ d₁ 0 0 0; let x := phQuinticCurve p₀ A
    x 0 = p₀ ∧ x 1 = p₁ ∧ deriv x 0 = d₀ ∧ deriv x 1 = d₁ ∧
      A 1 ≠ (1 / 2 : ℝ) • (A 0 + A 2) ∧
      ∀ t : ℝ, ‖deriv x t‖ = Quaternion.normSq (bezierEval 2 A t) := by
  intro p₀ p₁ d₀ d₁ A x
  have hr_val : hermitePHQuinticRhs p₀ p₁ d₀ d₁ 0 0 = WithLp.toLp 2 ![130, 100, 100] := by
    rw [hermitePHQuinticRhs_def, witness_quatQuadSolve_e0, witness_quatQuadSolve_neg1_2_2,
      witness_S_val]; ext i; fin_cases i <;> (simp [p₀, p₁, d₀, d₁]; norm_num)
  have hr0 : hermitePHQuinticRhs p₀ p₁ d₀ d₁ 0 0 ≠ 0 := fun hz ↦ by
    have h0 := congrArg (· 0) hz; rw [hr_val] at h0; simp at h0
  have hrhs : let r := hermitePHQuinticRhs p₀ p₁ d₀ d₁ 0 0; r ≠ 0 → ‖r‖⁻¹ • r ≠ -quatE₀ := by
    intro r _ h; have h2 := congrArg (· 2) h; dsimp only [r] at h2; rw [hr_val] at h2; simp at h2
  have hinterp := hermitePHQuinticPreimage_interpolates p₀ p₁ d₀ d₁ 0 0 0
    (fun _ ↦ witness_d0_props.2) (fun _ ↦ witness_d1_props.2) hrhs; dsimp only at hinterp
  have hnoncubic : A 1 ≠ (1 / 2 : ℝ) • (A 0 + A 2) := fun h ↦ by
    have hW_quad : quatQuadVec (quatQuadSolve (hermitePHQuinticRhs p₀ p₁ d₀ d₁ 0 0) 0) =
        WithLp.toLp 2 ![130, 100, 100] := by
      rw [← hr_val]; exact quatQuadVec_quatQuadSolve hr0 (hrhs hr0) 0
    have hW_eq : quatQuadSolve (hermitePHQuinticRhs p₀ p₁ d₀ d₁ 0 0) 0 = (5 : ℝ) • (A 0 + A 2) := by
      have h1 : A 1 = (1 / 4 : ℝ) • (quatQuadSolve (hermitePHQuinticRhs p₀ p₁ d₀ d₁ 0 0) 0 -
        (3 : ℝ) • (A 0 + A 2)) := rfl
      rw [h1] at h; have h4 := congrArg ((4 : ℝ) • ·) h
      simp only [smul_smul] at h4; norm_num at h4; exact (sub_eq_iff_eq_add.mp h4).trans (by module)
    rw [hW_eq] at hW_quad; have h0_eq := congrArg (· 0) hW_quad
    rw [quatQuadVec_smul, show A 0 = ⟨0, 1, 0, 0⟩ from witness_quatQuadSolve_e0,
      show A 2 = ⟨0, 1, 1, 1⟩ from witness_quatQuadSolve_neg1_2_2] at h0_eq
    simp [quatQuadVec_def, quatQuad_def, Quaternion.vecPart_def, quatI_def] at h0_eq
    norm_num at h0_eq
  exact ⟨hinterp.1, hinterp.2.1, hinterp.2.2.1, hinterp.2.2.2, hnoncubic,
    fun t ↦ norm_deriv_phQuinticCurve_eq_normSq p₀ A t⟩

end Witnesses

end PaperLib.NumericalAnalysis
