module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Pointwise Principal Curvatures, Umbilicity, and Shape-Operator Invariants

This module develops the pointwise principal-curvature theory for parametrized surfaces
$\sigma : \mathbb{R}^2 \to \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`),
building directly on `ParametricSurface.firstFundForm`, `ParametricSurface.secondFundFormMat`,
`ParametricSurface.weingartenMatrix`, `ParametricSurface.gaussCurvature`,
`ParametricSurface.meanCurvature`, and `TauCeti.shapeOperator`:

1. **Curvature discriminant and principal curvatures**: `curvatureDiscriminant`
   ($\Delta = H^2 - K$), `principalCurvatureMin` ($k_{\min} = H - \sqrt{\Delta}$), and
   `principalCurvatureMax` ($k_{\max} = H + \sqrt{\Delta}$), with singular-point vanishing lemmas.
2. **Sum-of-squares inequality, Vieta identities, and characteristic polynomials**: the algebraic
   SOS identity proving $\Delta \ge 0$ (`curvatureDiscriminant_nonneg`) and $K \le H^2$
   (`gaussCurvature_le_meanCurvature_sq`) at every `C²` point, Vieta sum/product/uniqueness
   formulas, and exact factorization of `(-weingartenMatrix σ p).charpoly` and
   `(TauCeti.shapeOperator σ p (unitNormal σ p)).charpoly`.
3. **Umbilical equivalences**: equivalence of `TauCeti.IsUmbilicalAt σ p`,
   `normalCross σ p ≠ 0 ∧ secondFundFormMat σ p = meanCurvature σ p • firstFundForm σ p`,
   `normalCross σ p ≠ 0 ∧ curvatureDiscriminant σ p = 0`, and
   `normalCross σ p ≠ 0 ∧ principalCurvatureMin σ p = principalCurvatureMax σ p`.
4. **Oriented curvatures relative to arbitrary ambient directions**: `orientedMeanCurvature` and
   `orientedGaussCurvature` via trace and determinant of `TauCeti.shapeOperator σ p ν`, scaling and
   negation laws, unit-normal bridges, and diagonal eigenvalue formulas on the standard basis.
5. **Transformation laws and canonical witnesses**: behavior under translations, homotheties
   (`c > 0` preserving and `c < 0` swapping `k_min, k_max`), cross-product-preserving linear
   isometries, vertical rotations, and `C²` reparametrizations (`det > 0` and `det < 0`), together
   with plane, vertical circular cylinder, hyperbolic saddle, and elliptic paraboloid witnesses.

## Main declarations

- `ParametricSurface.curvatureDiscriminant`, `ParametricSurface.principalCurvatureMin`,
  `ParametricSurface.principalCurvatureMax`.
- `ParametricSurface.curvatureDiscriminant_sos_identity`,
  `ParametricSurface.curvatureDiscriminant_nonneg`,
  `ParametricSurface.gaussCurvature_le_meanCurvature_sq`.
- `ParametricSurface.principalCurvatureMin_le_principalCurvatureMax`,
  `ParametricSurface.principalCurvatureMin_add_principalCurvatureMax`,
  `ParametricSurface.half_add_principalCurvatures`,
  `ParametricSurface.principalCurvatureMin_mul_principalCurvatureMax`,
  `ParametricSurface.eq_principalCurvatures_of_add_and_mul`,
  `ParametricSurface.charpoly_neg_weingartenMatrix`,
  `ParametricSurface.charpoly_shapeOperator_unitNormal`.
- `ParametricSurface.isUmbilicalAt_iff_secondFundFormMat_eq_smul`,
  `ParametricSurface.isUmbilicalAt_iff_curvatureDiscriminant_eq_zero`,
  `ParametricSurface.isUmbilicalAt_iff_principalCurvatures_eq`.
- `ParametricSurface.orientedMeanCurvature`, `ParametricSurface.orientedGaussCurvature`,
  `ParametricSurface.orientedMeanCurvature_unitNormal`,
  `ParametricSurface.orientedGaussCurvature_unitNormal`,
  `ParametricSurface.orientedGaussCurvature_eq_gaussCurvature_of_unit_normal`,
  `ParametricSurface.orientedMeanCurvature_of_shapeOperator_diag`,
  `ParametricSurface.orientedGaussCurvature_of_shapeOperator_diag`,
  `ParametricSurface.principalCurvatureMin_of_shapeOperator_diag`,
  `ParametricSurface.principalCurvatureMax_of_shapeOperator_diag`.
- `ParametricSurface.principalCurvatureMin_add_const`,
  `ParametricSurface.principalCurvatureMax_add_const`,
  `ParametricSurface.principalCurvatureMin_const_smul_of_pos`,
  `ParametricSurface.principalCurvatureMax_const_smul_of_pos`,
  `ParametricSurface.principalCurvatureMin_const_smul_of_neg`,
  `ParametricSurface.principalCurvatureMax_const_smul_of_neg`,
  `ParametricSurface.principalCurvatureMin_comp_isometry`,
  `ParametricSurface.principalCurvatureMax_comp_isometry`,
  `ParametricSurface.principalCurvatureMin_comp_rotationZ`,
  `ParametricSurface.principalCurvatureMax_comp_rotationZ`,
  `ParametricSurface.principalCurvatureMin_comp_of_det_pos`,
  `ParametricSurface.principalCurvatureMax_comp_of_det_pos`,
  `ParametricSurface.principalCurvatureMin_comp_of_det_neg`,
  `ParametricSurface.principalCurvatureMax_comp_of_det_neg`.
- Witnesses: `ParametricSurface.principalCurvatures_plane`,
  `ParametricSurface.isUmbilicalAt_plane`,
  `ParametricSurface.principalCurvatures_verticalCylinder`,
  `ParametricSurface.not_isUmbilicalAt_verticalCylinder`,
  `ParametricSurface.principalCurvatures_saddle_zero`,
  `ParametricSurface.principalCurvatures_paraboloid_zero`.
-/

@[expose] public section

open Function Matrix Polynomial WithLp
open scoped ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Curvature discriminant and principal curvatures -/

section CoreDefs

/-- The **curvature discriminant** `Δ(p) = H(p)² - K(p)` of a parametrized surface `σ : ℝ² → ℝ³`
at `p`. At any `C²` point, `Δ(p) ≥ 0` and its square root is half the spread of the principal
curvatures. -/
def curvatureDiscriminant (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  meanCurvature σ p ^ 2 - gaussCurvature σ p

/-- Defining formula for `ParametricSurface.curvatureDiscriminant`. -/
theorem curvatureDiscriminant_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    curvatureDiscriminant σ p = meanCurvature σ p ^ 2 - gaussCurvature σ p := rfl

/-- The **minimum principal curvature** `k_min(p) = H(p) - √(H(p)² - K(p))` of `σ` at `p`. -/
def principalCurvatureMin (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  meanCurvature σ p - √(curvatureDiscriminant σ p)

/-- Defining formula for `ParametricSurface.principalCurvatureMin`. -/
theorem principalCurvatureMin_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureMin σ p = meanCurvature σ p - √(curvatureDiscriminant σ p) := rfl

/-- The **maximum principal curvature** `k_max(p) = H(p) + √(H(p)² - K(p))` of `σ` at `p`. -/
def principalCurvatureMax (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  meanCurvature σ p + √(curvatureDiscriminant σ p)

/-- Defining formula for `ParametricSurface.principalCurvatureMax`. -/
theorem principalCurvatureMax_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureMax σ p = meanCurvature σ p + √(curvatureDiscriminant σ p) := rfl

/-- When `normalCross σ p = 0`, `curvatureDiscriminant σ p` vanishes by convention. -/
@[simp]
theorem curvatureDiscriminant_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) :
    curvatureDiscriminant σ p = 0 := by
  simp [curvatureDiscriminant_def, meanCurvature_of_normalCross_eq_zero h,
    gaussCurvature_of_normalCross_eq_zero h]

/-- When `normalCross σ p = 0`, `principalCurvatureMin σ p` vanishes by convention. -/
@[simp]
theorem principalCurvatureMin_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) :
    principalCurvatureMin σ p = 0 := by
  simp [principalCurvatureMin_def, meanCurvature_of_normalCross_eq_zero h,
    curvatureDiscriminant_of_normalCross_eq_zero h]

/-- When `normalCross σ p = 0`, `principalCurvatureMax σ p` vanishes by convention. -/
@[simp]
theorem principalCurvatureMax_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) :
    principalCurvatureMax σ p = 0 := by
  simp [principalCurvatureMax_def, meanCurvature_of_normalCross_eq_zero h,
    curvatureDiscriminant_of_normalCross_eq_zero h]

end CoreDefs

/-! ### Sum-of-squares inequality, Vieta formulas, and characteristic polynomials -/

section DiscriminantAndVieta

/-- **Algebraic sum-of-squares identity for the curvature discriminant.** For arbitrary real
entries `E, F, G` (first fundamental form) and `e, f, g` (second fundamental form) with
`D = E G - F²`, one has
`E² ((e G - 2 f F + g E)² - 4 D (e g - f²)) =`
`(e (E G - 2 F²) + 2 f E F - g E²)² + 4 D (f E - e F)²`. -/
theorem curvatureDiscriminant_sos_identity (E F G e f g : ℝ) :
    let D := E * G - F ^ 2
    E ^ 2 * ((e * G - 2 * f * F + g * E) ^ 2 - 4 * D * (e * g - f ^ 2)) =
      (e * (E * G - 2 * F ^ 2) + 2 * f * E * F - g * E ^ 2) ^ 2 +
        4 * D * (f * E - e * F) ^ 2 := by
  dsimp only
  ring

private lemma curvatureDiscriminant_mul_eq_sos {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    let I := firstFundForm σ p
    let II := secondFundFormMat σ p
    let D := I 0 0 * I 1 1 - I 0 1 ^ 2
    4 * I 0 0 ^ 2 * D ^ 2 * curvatureDiscriminant σ p =
      (II 0 0 * (I 0 0 * I 1 1 - 2 * I 0 1 ^ 2) + 2 * II 0 1 * I 0 0 * I 0 1 -
          II 1 1 * I 0 0 ^ 2) ^ 2 +
        4 * D * (II 0 1 * I 0 0 - II 0 0 * I 0 1) ^ 2 := by
  intro I II D
  have hI_symm : I 1 0 = I 0 1 := (firstFundForm_isSymm σ p).apply 0 1
  have hII_symm : II 1 0 = II 0 1 := (secondFundFormMat_isSymm hσ).apply 0 1
  have hD_eq : I.det = D := by rw [Matrix.det_fin_two, hI_symm]; ring
  have hD_ne : D ≠ 0 := by
    rw [← hD_eq]; exact ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero
  have hII_det : II.det = II 0 0 * II 1 1 - II 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hII_symm]; ring
  have hH : meanCurvature σ p =
      (II 0 0 * I 1 1 - 2 * II 0 1 * I 0 1 + II 1 1 * I 0 0) / (2 * D) :=
    meanCurvature_eq_div_symm hσ hnc
  have hK : gaussCurvature σ p = (II 0 0 * II 1 1 - II 0 1 ^ 2) / D := by
    rw [gaussCurvature_eq_det_div hnc, hII_det, hD_eq]
  rw [curvatureDiscriminant_def, hH, hK]
  have h1 : 4 * I 0 0 ^ 2 * D ^ 2 *
        (((II 0 0 * I 1 1 - 2 * II 0 1 * I 0 1 + II 1 1 * I 0 0) / (2 * D)) ^ 2 -
          (II 0 0 * II 1 1 - II 0 1 ^ 2) / D) =
      I 0 0 ^ 2 * ((II 0 0 * I 1 1 - 2 * II 0 1 * I 0 1 + II 1 1 * I 0 0) ^ 2 -
        4 * D * (II 0 0 * II 1 1 - II 0 1 ^ 2)) := by
    field_simp [hD_ne]; ring
  rw [h1]
  exact curvatureDiscriminant_sos_identity (I 0 0) (I 0 1) (I 1 1) (II 0 0) (II 0 1) (II 1 1)

private lemma firstFundForm_zero_zero_pos {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    0 < firstFundForm σ p 0 0 := by
  have hD_pos : 0 < (firstFundForm σ p).det := (firstFundForm_det_pos_iff σ p).mpr hnc
  have h00_nonneg : 0 ≤ firstFundForm σ p 0 0 := by
    rw [firstFundForm_apply, real_inner_self_eq_norm_sq]; positivity
  refine lt_of_le_of_ne h00_nonneg ?_
  intro h0
  have hsymm : firstFundForm σ p 1 0 = firstFundForm σ p 0 1 :=
    (firstFundForm_isSymm σ p).apply 0 1
  rw [Matrix.det_fin_two, ← h0, zero_mul, hsymm, zero_sub] at hD_pos
  nlinarith [sq_nonneg (firstFundForm σ p 0 1)]

/-- **Nonnegativity of the curvature discriminant.** At any `C²` point of `σ`,
`0 ≤ curvatureDiscriminant σ p`. -/
theorem curvatureDiscriminant_nonneg {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) :
    0 ≤ curvatureDiscriminant σ p := by
  by_cases hnc : normalCross σ p = 0
  · rw [curvatureDiscriminant_of_normalCross_eq_zero hnc]
  · have hD_eq : (firstFundForm σ p).det =
        firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2 := by
      rw [Matrix.det_fin_two, (firstFundForm_isSymm σ p).apply 0 1]; ring
    have hD_pos : 0 < firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2 :=
      hD_eq ▸ (firstFundForm_det_pos_iff σ p).mpr hnc
    have hE_pos : 0 < firstFundForm σ p 0 0 := firstFundForm_zero_zero_pos hnc
    have hsos := curvatureDiscriminant_mul_eq_sos hσ hnc
    dsimp only at hsos
    have hrhs : 0 ≤ 4 * firstFundForm σ p 0 0 ^ 2 *
        (firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2) ^ 2 *
          curvatureDiscriminant σ p := by
      rw [hsos]; positivity
    have hcoeff : 0 < 4 * firstFundForm σ p 0 0 ^ 2 *
        (firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2) ^ 2 := by
      positivity
    exact nonneg_of_mul_nonneg_right hrhs hcoeff

/-- **Mean-Gaussian curvature inequality.** At any `C²` point of `σ`,
`gaussCurvature σ p ≤ meanCurvature σ p ^ 2`. -/
theorem gaussCurvature_le_meanCurvature_sq {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) :
    gaussCurvature σ p ≤ meanCurvature σ p ^ 2 :=
  sub_nonneg.mp (curvatureDiscriminant_nonneg hσ)

/-- The minimum principal curvature never exceeds the maximum principal curvature. -/
theorem principalCurvatureMin_le_principalCurvatureMax (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureMin σ p ≤ principalCurvatureMax σ p := by
  rw [principalCurvatureMin_def, principalCurvatureMax_def]
  linarith [Real.sqrt_nonneg (curvatureDiscriminant σ p)]

/-- **Vieta sum formula.**
`principalCurvatureMin σ p + principalCurvatureMax σ p = 2 * meanCurvature σ p`. -/
theorem principalCurvatureMin_add_principalCurvatureMax (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureMin σ p + principalCurvatureMax σ p = 2 * meanCurvature σ p := by
  rw [principalCurvatureMin_def, principalCurvatureMax_def]; ring

/-- The scalar mean curvature is the arithmetic mean of the two principal curvatures. -/
theorem half_add_principalCurvatures (σ : ℝ² → ℝ³) (p : ℝ²) :
    (principalCurvatureMin σ p + principalCurvatureMax σ p) / 2 = meanCurvature σ p := by
  rw [principalCurvatureMin_add_principalCurvatureMax]; ring

/-- **Vieta product formula.** At any `C²` point of `σ`,
`principalCurvatureMin σ p * principalCurvatureMax σ p = gaussCurvature σ p`. -/
theorem principalCurvatureMin_mul_principalCurvatureMax {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    principalCurvatureMin σ p * principalCurvatureMax σ p = gaussCurvature σ p := by
  rw [principalCurvatureMin_def, principalCurvatureMax_def]
  have hsq : √(curvatureDiscriminant σ p) ^ 2 = curvatureDiscriminant σ p :=
    Real.sq_sqrt (curvatureDiscriminant_nonneg hσ)
  rw [curvatureDiscriminant_def] at hsq ⊢
  nlinarith

/-- **Principal curvatures from sum and product.** Whenever `κ₁ + κ₂ = 2 * H` and
`κ₁ * κ₂ = K`, the minimum and maximum principal curvatures equal `min κ₁ κ₂` and `max κ₁ κ₂`. -/
theorem eq_principalCurvatures_of_add_and_mul {σ : ℝ² → ℝ³} {p : ℝ²} {κ₁ κ₂ : ℝ}
    (hadd : κ₁ + κ₂ = 2 * meanCurvature σ p) (hmul : κ₁ * κ₂ = gaussCurvature σ p) :
    principalCurvatureMin σ p = min κ₁ κ₂ ∧ principalCurvatureMax σ p = max κ₁ κ₂ := by
  have hΔ : curvatureDiscriminant σ p = ((κ₁ - κ₂) / 2) ^ 2 := by
    rw [curvatureDiscriminant_def, ← hmul,
      show meanCurvature σ p = (κ₁ + κ₂) / 2 by linarith]; ring
  have hsqrt : √(curvatureDiscriminant σ p) = |κ₁ - κ₂| / 2 := by
    rw [hΔ, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rw [principalCurvatureMin_def, principalCurvatureMax_def, hsqrt, min_def_lt, max_def_lt]
  split_ifs with hlt
  · rw [abs_of_neg (sub_neg.mpr hlt)]
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))]
    constructor <;> linarith

/-- **Characteristic polynomial of the negative Weingarten matrix.** For every `σ` and `p`,
`(-weingartenMatrix σ p).charpoly = X ^ 2 - C (2 * meanCurvature σ p) * X + C (gaussCurvature σ p)`,
and at any `C²` point it factors as
`(X - C (principalCurvatureMin σ p)) * (X - C (principalCurvatureMax σ p))`. -/
theorem charpoly_neg_weingartenMatrix {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) :
    (-weingartenMatrix σ p).charpoly =
      (X - C (principalCurvatureMin σ p)) * (X - C (principalCurvatureMax σ p)) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_neg, Matrix.det_neg, Fintype.card_fin,
    neg_one_pow_two, one_mul, ← gaussCurvature_def]
  have htr : -(weingartenMatrix σ p).trace = 2 * meanCurvature σ p := by
    rw [meanCurvature_def]; ring
  rw [htr, ← principalCurvatureMin_add_principalCurvatureMax σ p,
    ← principalCurvatureMin_mul_principalCurvatureMax hσ, map_add, map_mul]
  ring

/-- **Characteristic polynomial of the shape operator.** At any `C²` point of `σ`, the
characteristic polynomial of `TauCeti.shapeOperator σ p (unitNormal σ p)` factors into linear
factors over the principal curvatures `principalCurvatureMin σ p` and `principalCurvatureMax σ p`.
-/
theorem charpoly_shapeOperator_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) :
    (TauCeti.shapeOperator σ p (unitNormal σ p)).charpoly =
      (X - C (principalCurvatureMin σ p)) * (X - C (principalCurvatureMax σ p)) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (TauCeti.shapeOperator σ p (unitNormal σ p)) =
      -weingartenMatrix σ p := by
    rw [weingartenMatrix_eq_neg_toMatrix_shapeOperator hσ, neg_neg]
  rw [← LinearMap.charpoly_toMatrix _ b, hmat, charpoly_neg_weingartenMatrix hσ]

end DiscriminantAndVieta

/-! ### Umbilical point characterizations -/

section Umbilical

/-- **Umbilicity via proportionality of fundamental forms.** At a `C²` point of `σ`, `σ` is
umbilical (`TauCeti.IsUmbilicalAt σ p`) if and only if `normalCross σ p ≠ 0` and
`secondFundFormMat σ p = meanCurvature σ p • firstFundForm σ p`. -/
theorem isUmbilicalAt_iff_secondFundFormMat_eq_smul {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    TauCeti.IsUmbilicalAt σ p ↔
      normalCross σ p ≠ 0 ∧ secondFundFormMat σ p = meanCurvature σ p • firstFundForm σ p := by
  rw [TauCeti.isUmbilicalAt_iff_exists_shapeOperator, injective_fderiv_iff_normalCross_ne_zero]
  refine and_congr_right fun hnc ↦ ⟨?_, ?_⟩
  · rintro ⟨η, _, hS⟩
    have hinj : Injective (fderiv ℝ σ p) :=
      (injective_fderiv_iff_normalCross_ne_zero σ p).mpr hnc
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hmat : LinearMap.toMatrix b b (TauCeti.shapeOperator σ p (unitNormal σ p)) =
        inner ℝ (unitNormal σ p) η • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hS (unitNormal σ p), map_smul, LinearMap.toMatrix_id]
    have hII : secondFundFormMat σ p = inner ℝ (unitNormal σ p) η • firstFundForm σ p := by
      rw [← firstFundForm_mul_toMatrix_shapeOperator hσ hinj, hmat, Matrix.mul_smul,
        Matrix.mul_one]
    have hH : meanCurvature σ p = inner ℝ (unitNormal σ p) η := by
      rw [meanCurvature_def, weingartenMatrix_eq_neg_toMatrix_shapeOperator hσ, hmat,
        Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp [smul_eq_mul]; ring
    rw [hH, hII]
  · intro hII
    have hinj : Injective (fderiv ℝ σ p) :=
      (injective_fderiv_iff_normalCross_ne_zero σ p).mpr hnc
    refine ⟨meanCurvature σ p • unitNormal σ p,
      Submodule.smul_mem _ _ (unitNormal_mem_orthogonal_range_fderiv σ p), fun ν ↦ ?_⟩
    have hSN : TauCeti.shapeOperator σ p (unitNormal σ p) =
        meanCurvature σ p • LinearMap.id := by
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      have hdet : IsUnit (firstFundForm σ p).det := (isUnit_firstFundForm_det_iff σ p).mpr hnc
      have hmat : LinearMap.toMatrix b b (TauCeti.shapeOperator σ p (unitNormal σ p)) =
          LinearMap.toMatrix b b (meanCurvature σ p • (LinearMap.id : ℝ² →ₗ[ℝ] ℝ²)) := by
        have hmul := firstFundForm_mul_toMatrix_shapeOperator hσ hinj
        rw [hII] at hmul
        have hcancel := congrArg (fun M ↦ (firstFundForm σ p)⁻¹ * M) hmul
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet, Matrix.mul_smul,
          Matrix.nonsing_inv_mul _ hdet] at hcancel
        simpa [map_smul, LinearMap.toMatrix_id] using hcancel
      exact (LinearMap.toMatrix b b).injective hmat
    have hdecomp : ∃ t ∈ (fderiv ℝ σ p).range, ∃ n ∈ (fderiv ℝ σ p).rangeᗮ, ν = t + n :=
      ⟨(fderiv ℝ σ p).range.starProjection ν, Submodule.starProjection_apply_mem _ ν,
        ν - (fderiv ℝ σ p).range.starProjection ν,
        Submodule.sub_starProjection_mem_orthogonal ν, by abel⟩
    rcases hdecomp with ⟨t, ht, n, hn, rfl⟩
    have hn_eq : n = inner ℝ (unitNormal σ p) n • unitNormal σ p :=
      eq_smul_unitNormal_of_mem_orthogonal hnc hn
    have ht_N : inner ℝ t (unitNormal σ p) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp (unitNormal_mem_orthogonal_range_fderiv σ p) t ht
    rw [TauCeti.shapeOperator_add, TauCeti.shapeOperator_of_mem_range ht, zero_add, hn_eq,
      TauCeti.shapeOperator_smul, hSN, smul_smul, real_inner_smul_right, inner_add_left, ht_N,
      zero_add, real_inner_smul_left, inner_self_unitNormal_of_ne_zero hnc, mul_one, mul_comm]

/-- **Umbilicity via vanishing curvature discriminant.** At a `C²` point of `σ`, `σ` is umbilical
if and only if `normalCross σ p ≠ 0` and `curvatureDiscriminant σ p = 0`. -/
theorem isUmbilicalAt_iff_curvatureDiscriminant_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    TauCeti.IsUmbilicalAt σ p ↔ normalCross σ p ≠ 0 ∧ curvatureDiscriminant σ p = 0 := by
  rw [isUmbilicalAt_iff_secondFundFormMat_eq_smul hσ]
  refine and_congr_right fun hnc ↦ ⟨fun hII ↦ ?_, fun hΔ ↦ ?_⟩
  · have hdet : IsUnit (firstFundForm σ p).det := (isUnit_firstFundForm_det_iff σ p).mpr hnc
    have hK : gaussCurvature σ p = meanCurvature σ p ^ 2 := by
      rw [gaussCurvature_eq_det_div hnc, hII, Matrix.det_smul, Fintype.card_fin]
      field_simp [hdet.ne_zero]
    rw [curvatureDiscriminant_def, hK, sub_self]
  · have hsos := curvatureDiscriminant_mul_eq_sos hσ hnc
    dsimp only at hsos
    rw [hΔ, mul_zero] at hsos
    have hI_symm : firstFundForm σ p 1 0 = firstFundForm σ p 0 1 :=
      (firstFundForm_isSymm σ p).apply 0 1
    have hII_symm : secondFundFormMat σ p 1 0 = secondFundFormMat σ p 0 1 :=
      (secondFundFormMat_isSymm hσ).apply 0 1
    have hD_pos :
        0 < firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2 := by
      have hD_eq : (firstFundForm σ p).det =
          firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2 := by
        rw [Matrix.det_fin_two, hI_symm]; ring
      exact hD_eq ▸ (firstFundForm_det_pos_iff σ p).mpr hnc
    have hE_pos : 0 < firstFundForm σ p 0 0 := firstFundForm_zero_zero_pos hnc
    have h1 : (secondFundFormMat σ p 0 0 *
        (firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - 2 * firstFundForm σ p 0 1 ^ 2) +
        2 * secondFundFormMat σ p 0 1 * firstFundForm σ p 0 0 * firstFundForm σ p 0 1 -
        secondFundFormMat σ p 1 1 * firstFundForm σ p 0 0 ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (secondFundFormMat σ p 0 1 * firstFundForm σ p 0 0 -
        secondFundFormMat σ p 0 0 * firstFundForm σ p 0 1)]
    have h2 : 4 * (firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2) *
        (secondFundFormMat σ p 0 1 * firstFundForm σ p 0 0 -
          secondFundFormMat σ p 0 0 * firstFundForm σ p 0 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (secondFundFormMat σ p 0 0 *
        (firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - 2 * firstFundForm σ p 0 1 ^ 2) +
        2 * secondFundFormMat σ p 0 1 * firstFundForm σ p 0 0 * firstFundForm σ p 0 1 -
        secondFundFormMat σ p 1 1 * firstFundForm σ p 0 0 ^ 2)]
    have hfE : secondFundFormMat σ p 0 1 * firstFundForm σ p 0 0 =
        secondFundFormMat σ p 0 0 * firstFundForm σ p 0 1 := by
      have hsq0 : (secondFundFormMat σ p 0 1 * firstFundForm σ p 0 0 -
          secondFundFormMat σ p 0 0 * firstFundForm σ p 0 1) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hlin0 : secondFundFormMat σ p 0 0 *
        (firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - 2 * firstFundForm σ p 0 1 ^ 2) +
        2 * secondFundFormMat σ p 0 1 * firstFundForm σ p 0 0 * firstFundForm σ p 0 1 -
        secondFundFormMat σ p 1 1 * firstFundForm σ p 0 0 ^ 2 = 0 :=
      sq_eq_zero_iff.mp h1
    have hgE : secondFundFormMat σ p 1 1 * firstFundForm σ p 0 0 =
        secondFundFormMat σ p 0 0 * firstFundForm σ p 1 1 := by
      have hmul : firstFundForm σ p 0 0 *
          (secondFundFormMat σ p 0 0 * firstFundForm σ p 1 1 -
            secondFundFormMat σ p 1 1 * firstFundForm σ p 0 0) = 0 := by
        linear_combination hlin0 - 2 * firstFundForm σ p 0 1 * hfE
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hE_pos.ne')).symm
    have hH : meanCurvature σ p = secondFundFormMat σ p 0 0 / firstFundForm σ p 0 0 := by
      rw [meanCurvature_eq_div_symm hσ hnc,
        div_eq_div_iff (mul_ne_zero two_ne_zero hD_pos.ne') hE_pos.ne']
      linear_combination -2 * firstFundForm σ p 0 1 * hfE + firstFundForm σ p 0 0 * hgE
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp only [Matrix.smul_apply, smul_eq_mul, hH]
      field_simp [hE_pos.ne']
    · simp only [Matrix.smul_apply, smul_eq_mul, hH]
      field_simp [hE_pos.ne']; exact hfE
    · simp only [Matrix.smul_apply, smul_eq_mul, hI_symm, hII_symm, hH]
      field_simp [hE_pos.ne']; exact hfE
    · simp only [Matrix.smul_apply, smul_eq_mul, hH]
      field_simp [hE_pos.ne']; exact hgE

/-- **Umbilicity via equality of principal curvatures.** At a `C²` point of `σ`, `σ` is umbilical
if and only if `normalCross σ p ≠ 0` and
`principalCurvatureMin σ p = principalCurvatureMax σ p`. -/
theorem isUmbilicalAt_iff_principalCurvatures_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    TauCeti.IsUmbilicalAt σ p ↔
      normalCross σ p ≠ 0 ∧ principalCurvatureMin σ p = principalCurvatureMax σ p := by
  rw [isUmbilicalAt_iff_curvatureDiscriminant_eq_zero hσ]
  refine and_congr_right fun _ ↦ ?_
  rw [principalCurvatureMin_def, principalCurvatureMax_def]
  constructor
  · intro h; rw [h, Real.sqrt_zero, sub_zero, add_zero]
  · intro h
    have hsqrt : √(curvatureDiscriminant σ p) = 0 := by linarith
    exact (Real.sqrt_eq_zero (curvatureDiscriminant_nonneg hσ)).mp hsqrt

end Umbilical

/-! ### Oriented curvatures relative to an arbitrary normal vector -/

section OrientedCurvatures

/-- The **oriented mean curvature** `(1 / 2) * tr (S_ν)` of `σ` at `p` relative to an ambient
vector `ν : ℝ³`. -/
def orientedMeanCurvature (σ : ℝ² → ℝ³) (p : ℝ²) (ν : ℝ³) : ℝ :=
  (1 / 2 : ℝ) * LinearMap.trace ℝ ℝ² (TauCeti.shapeOperator σ p ν)

/-- Defining formula for `ParametricSurface.orientedMeanCurvature`. -/
theorem orientedMeanCurvature_def (σ : ℝ² → ℝ³) (p : ℝ²) (ν : ℝ³) :
    orientedMeanCurvature σ p ν =
      (1 / 2 : ℝ) * LinearMap.trace ℝ ℝ² (TauCeti.shapeOperator σ p ν) := rfl

/-- The **oriented Gaussian curvature** `det (S_ν)` of `σ` at `p` relative to an ambient vector
`ν : ℝ³`. -/
def orientedGaussCurvature (σ : ℝ² → ℝ³) (p : ℝ²) (ν : ℝ³) : ℝ :=
  LinearMap.det (TauCeti.shapeOperator σ p ν)

/-- Defining formula for `ParametricSurface.orientedGaussCurvature`. -/
theorem orientedGaussCurvature_def (σ : ℝ² → ℝ³) (p : ℝ²) (ν : ℝ³) :
    orientedGaussCurvature σ p ν = LinearMap.det (TauCeti.shapeOperator σ p ν) := rfl

/-- When `normalCross σ p = 0`, `orientedMeanCurvature σ p ν` vanishes. -/
@[simp]
theorem orientedMeanCurvature_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) (ν : ℝ³) :
    orientedMeanCurvature σ p ν = 0 := by
  have hnot : ¬ Injective (fderiv ℝ σ p) := by
    rw [injective_fderiv_iff_normalCross_ne_zero]; exact not_not.mpr h
  rw [orientedMeanCurvature_def, TauCeti.shapeOperator_of_not_injective hnot, map_zero, mul_zero]

/-- When `normalCross σ p = 0`, `orientedGaussCurvature σ p ν` vanishes. -/
@[simp]
theorem orientedGaussCurvature_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) (ν : ℝ³) :
    orientedGaussCurvature σ p ν = 0 := by
  have hnot : ¬ Injective (fderiv ℝ σ p) := by
    rw [injective_fderiv_iff_normalCross_ne_zero]; exact not_not.mpr h
  rw [orientedGaussCurvature_def, TauCeti.shapeOperator_of_not_injective hnot, LinearMap.det_zero,
    finrank_euclideanSpace_fin]
  norm_num

/-- Scaling the normal direction scales `orientedMeanCurvature` linearly. -/
@[simp]
theorem orientedMeanCurvature_smul (σ : ℝ² → ℝ³) (p : ℝ²) (c : ℝ) (ν : ℝ³) :
    orientedMeanCurvature σ p (c • ν) = c * orientedMeanCurvature σ p ν := by
  rw [orientedMeanCurvature_def, orientedMeanCurvature_def, TauCeti.shapeOperator_smul, map_smul,
    smul_eq_mul]; ring

/-- Negating the normal direction negates `orientedMeanCurvature`. -/
@[simp]
theorem orientedMeanCurvature_neg (σ : ℝ² → ℝ³) (p : ℝ²) (ν : ℝ³) :
    orientedMeanCurvature σ p (-ν) = -orientedMeanCurvature σ p ν := by
  simpa using orientedMeanCurvature_smul σ p (-1) ν

/-- Scaling the normal direction scales `orientedGaussCurvature` quadratically. -/
@[simp]
theorem orientedGaussCurvature_smul (σ : ℝ² → ℝ³) (p : ℝ²) (c : ℝ) (ν : ℝ³) :
    orientedGaussCurvature σ p (c • ν) = c ^ 2 * orientedGaussCurvature σ p ν := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [orientedGaussCurvature_def, orientedGaussCurvature_def, TauCeti.shapeOperator_smul,
    ← LinearMap.det_toMatrix b, map_smul, Matrix.det_smul, Fintype.card_fin,
    LinearMap.det_toMatrix b]

/-- Negating the normal direction leaves `orientedGaussCurvature` unchanged. -/
@[simp]
theorem orientedGaussCurvature_neg (σ : ℝ² → ℝ³) (p : ℝ²) (ν : ℝ³) :
    orientedGaussCurvature σ p (-ν) = orientedGaussCurvature σ p ν := by
  simpa using orientedGaussCurvature_smul σ p (-1) ν

/-- At any `C²` point, `orientedMeanCurvature` relative to `unitNormal σ p` agrees with
`meanCurvature σ p`. -/
theorem orientedMeanCurvature_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) :
    orientedMeanCurvature σ p (unitNormal σ p) = meanCurvature σ p := by
  rw [orientedMeanCurvature_def, ← TauCeti.inner_meanCurvatureVector,
    meanCurvature_eq_half_inner_meanCurvatureVector hσ]

/-- At any `C²` point, `orientedGaussCurvature` relative to `unitNormal σ p` agrees with
`gaussCurvature σ p`. -/
theorem orientedGaussCurvature_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) :
    orientedGaussCurvature σ p (unitNormal σ p) = gaussCurvature σ p := by
  rw [orientedGaussCurvature_def, gaussCurvature_eq_det_shapeOperator hσ]

/-- At a `C²` regular point, `orientedGaussCurvature` relative to any unit normal vector
`ν ∈ (fderiv ℝ σ p).rangeᗮ` (`‖ν‖ = 1`) agrees with `gaussCurvature σ p`, independently of the
choice of orientation sign. -/
theorem orientedGaussCurvature_eq_gaussCurvature_of_unit_normal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) {ν : ℝ³}
    (hν_orth : ν ∈ (fderiv ℝ σ p).rangeᗮ) (hν_norm : ‖ν‖ = 1) :
    orientedGaussCurvature σ p ν = gaussCurvature σ p := by
  have hν_eq : ν = inner ℝ (unitNormal σ p) ν • unitNormal σ p :=
    eq_smul_unitNormal_of_mem_orthogonal hnc hν_orth
  have hc_sq : inner ℝ (unitNormal σ p) ν ^ 2 = 1 := by
    have hnorm := congrArg (fun x : ℝ³ ↦ ‖x‖ ^ 2) hν_eq
    rw [hν_norm, one_pow, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_unitNormal_of_ne_zero hnc, one_pow, mul_one] at hnorm
    exact hnorm.symm
  rw [hν_eq, orientedGaussCurvature_smul, hc_sq, one_mul,
    orientedGaussCurvature_unitNormal hσ]

private lemma toMatrix_of_diag_eigenvectors (T : ℝ² →ₗ[ℝ] ℝ²) {κ₀ κ₁ : ℝ}
    (h0 : T (EuclideanSpace.single 0 1) = κ₀ • EuclideanSpace.single 0 1)
    (h1 : T (EuclideanSpace.single 1 1) = κ₁ • EuclideanSpace.single 1 1) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    LinearMap.toMatrix b b T = Matrix.diagonal ![κ₀, κ₁] := by
  intro b
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, h0]
    fin_cases i <;> simp
  · simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, h1]
    fin_cases i <;> simp

/-- If the shape operator `S_ν` is diagonal on the standard coordinate basis with eigenvalues
`κ₀, κ₁`, then `orientedMeanCurvature σ p ν = (κ₀ + κ₁) / 2`. -/
theorem orientedMeanCurvature_of_shapeOperator_diag {σ : ℝ² → ℝ³} {p : ℝ²} {ν : ℝ³} {κ₀ κ₁ : ℝ}
    (h0 : TauCeti.shapeOperator σ p ν (EuclideanSpace.single 0 1) =
      κ₀ • EuclideanSpace.single 0 1)
    (h1 : TauCeti.shapeOperator σ p ν (EuclideanSpace.single 1 1) =
      κ₁ • EuclideanSpace.single 1 1) :
    orientedMeanCurvature σ p ν = (κ₀ + κ₁) / 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [orientedMeanCurvature_def, LinearMap.trace_eq_matrix_trace ℝ b,
    toMatrix_of_diag_eigenvectors _ h0 h1, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- If the shape operator `S_ν` is diagonal on the standard coordinate basis with eigenvalues
`κ₀, κ₁`, then `orientedGaussCurvature σ p ν = κ₀ * κ₁`. -/
theorem orientedGaussCurvature_of_shapeOperator_diag {σ : ℝ² → ℝ³} {p : ℝ²} {ν : ℝ³} {κ₀ κ₁ : ℝ}
    (h0 : TauCeti.shapeOperator σ p ν (EuclideanSpace.single 0 1) =
      κ₀ • EuclideanSpace.single 0 1)
    (h1 : TauCeti.shapeOperator σ p ν (EuclideanSpace.single 1 1) =
      κ₁ • EuclideanSpace.single 1 1) :
    orientedGaussCurvature σ p ν = κ₀ * κ₁ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [orientedGaussCurvature_def, ← LinearMap.det_toMatrix b,
    toMatrix_of_diag_eigenvectors _ h0 h1, Matrix.det_diagonal, Fin.prod_univ_two]
  simp

/-- If `S_{N(p)}` is diagonal on the standard coordinate basis at a `C²` point with eigenvalues
`κ₀, κ₁`, then `meanCurvature σ p = (κ₀ + κ₁) / 2`. -/
theorem meanCurvature_of_shapeOperator_diag {σ : ℝ² → ℝ³} {p : ℝ²} {κ₀ κ₁ : ℝ}
    (hσ : ContDiffAt ℝ 2 σ p)
    (h0 : TauCeti.shapeOperator σ p (unitNormal σ p) (EuclideanSpace.single 0 1) =
      κ₀ • EuclideanSpace.single 0 1)
    (h1 : TauCeti.shapeOperator σ p (unitNormal σ p) (EuclideanSpace.single 1 1) =
      κ₁ • EuclideanSpace.single 1 1) :
    meanCurvature σ p = (κ₀ + κ₁) / 2 := by
  rw [← orientedMeanCurvature_unitNormal hσ]
  exact orientedMeanCurvature_of_shapeOperator_diag h0 h1

/-- If `S_{N(p)}` is diagonal on the standard coordinate basis at a `C²` point with eigenvalues
`κ₀, κ₁`, then `gaussCurvature σ p = κ₀ * κ₁`. -/
theorem gaussCurvature_of_shapeOperator_diag {σ : ℝ² → ℝ³} {p : ℝ²} {κ₀ κ₁ : ℝ}
    (hσ : ContDiffAt ℝ 2 σ p)
    (h0 : TauCeti.shapeOperator σ p (unitNormal σ p) (EuclideanSpace.single 0 1) =
      κ₀ • EuclideanSpace.single 0 1)
    (h1 : TauCeti.shapeOperator σ p (unitNormal σ p) (EuclideanSpace.single 1 1) =
      κ₁ • EuclideanSpace.single 1 1) :
    gaussCurvature σ p = κ₀ * κ₁ := by
  rw [← orientedGaussCurvature_unitNormal hσ]
  exact orientedGaussCurvature_of_shapeOperator_diag h0 h1

/-- If `S_{N(p)}` is diagonal on the standard coordinate basis at a `C²` point with eigenvalues
`κ₀, κ₁`, then `principalCurvatureMin σ p = min κ₀ κ₁`. -/
theorem principalCurvatureMin_of_shapeOperator_diag {σ : ℝ² → ℝ³} {p : ℝ²} {κ₀ κ₁ : ℝ}
    (hσ : ContDiffAt ℝ 2 σ p)
    (h0 : TauCeti.shapeOperator σ p (unitNormal σ p) (EuclideanSpace.single 0 1) =
      κ₀ • EuclideanSpace.single 0 1)
    (h1 : TauCeti.shapeOperator σ p (unitNormal σ p) (EuclideanSpace.single 1 1) =
      κ₁ • EuclideanSpace.single 1 1) :
    principalCurvatureMin σ p = min κ₀ κ₁ :=
  (eq_principalCurvatures_of_add_and_mul
    (by rw [meanCurvature_of_shapeOperator_diag hσ h0 h1]; ring)
    (gaussCurvature_of_shapeOperator_diag hσ h0 h1).symm).1

/-- If `S_{N(p)}` is diagonal on the standard coordinate basis at a `C²` point with eigenvalues
`κ₀, κ₁`, then `principalCurvatureMax σ p = max κ₀ κ₁`. -/
theorem principalCurvatureMax_of_shapeOperator_diag {σ : ℝ² → ℝ³} {p : ℝ²} {κ₀ κ₁ : ℝ}
    (hσ : ContDiffAt ℝ 2 σ p)
    (h0 : TauCeti.shapeOperator σ p (unitNormal σ p) (EuclideanSpace.single 0 1) =
      κ₀ • EuclideanSpace.single 0 1)
    (h1 : TauCeti.shapeOperator σ p (unitNormal σ p) (EuclideanSpace.single 1 1) =
      κ₁ • EuclideanSpace.single 1 1) :
    principalCurvatureMax σ p = max κ₀ κ₁ :=
  (eq_principalCurvatures_of_add_and_mul
    (by rw [meanCurvature_of_shapeOperator_diag hσ h0 h1]; ring)
    (gaussCurvature_of_shapeOperator_diag hσ h0 h1).symm).2

end OrientedCurvatures

/-! ### Transformation laws under rigid motions, homotheties, and reparametrizations -/

section Transformations

private lemma matrix_inv_smul_fin2 {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hA]
  · have hcA : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact fun h ↦ hA (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h.ne_zero))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

/-- Ambient translation preserves `weingartenMatrix`. -/
@[simp]
theorem weingartenMatrix_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    weingartenMatrix (fun q ↦ σ q + c) p = weingartenMatrix σ p := by
  rw [weingartenMatrix_def, weingartenMatrix_def, firstFundForm_add_const,
    secondFundFormMat_add_const]

/-- Ambient translation preserves `gaussCurvature`. -/
@[simp]
theorem gaussCurvature_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    gaussCurvature (fun q ↦ σ q + c) p = gaussCurvature σ p := by
  rw [gaussCurvature_def, gaussCurvature_def, weingartenMatrix_add_const]

/-- Ambient translation preserves `curvatureDiscriminant`. -/
@[simp]
theorem curvatureDiscriminant_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    curvatureDiscriminant (fun q ↦ σ q + c) p = curvatureDiscriminant σ p := by
  rw [curvatureDiscriminant_def, curvatureDiscriminant_def, meanCurvature_add_const,
    gaussCurvature_add_const]

/-- Ambient translation preserves `principalCurvatureMin`. -/
@[simp]
theorem principalCurvatureMin_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    principalCurvatureMin (fun q ↦ σ q + c) p = principalCurvatureMin σ p := by
  rw [principalCurvatureMin_def, principalCurvatureMin_def, meanCurvature_add_const,
    curvatureDiscriminant_add_const]

/-- Ambient translation preserves `principalCurvatureMax`. -/
@[simp]
theorem principalCurvatureMax_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    principalCurvatureMax (fun q ↦ σ q + c) p = principalCurvatureMax σ p := by
  rw [principalCurvatureMax_def, principalCurvatureMax_def, meanCurvature_add_const,
    curvatureDiscriminant_add_const]

/-- Nonzero ambient homothety scales `weingartenMatrix` by `c⁻¹`. -/
theorem weingartenMatrix_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    weingartenMatrix (fun q ↦ c • σ q) p = c⁻¹ • weingartenMatrix σ p := by
  rw [weingartenMatrix_def, weingartenMatrix_def, firstFundForm_const_smul hc,
    secondFundFormMat_const_smul hc, matrix_inv_smul_fin2 (pow_ne_zero 2 hc), ← neg_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.neg_mul, smul_neg, ← neg_smul]
  congr 1
  field_simp [hc]

/-- Nonzero ambient homothety scales `gaussCurvature` by `(c ^ 2)⁻¹`. -/
theorem gaussCurvature_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    gaussCurvature (fun q ↦ c • σ q) p = (c ^ 2)⁻¹ * gaussCurvature σ p := by
  rw [gaussCurvature_def, gaussCurvature_def, weingartenMatrix_const_smul hc, Matrix.det_smul,
    Fintype.card_fin, inv_pow]

/-- Nonzero ambient homothety scales `curvatureDiscriminant` by `(c ^ 2)⁻¹`. -/
theorem curvatureDiscriminant_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    curvatureDiscriminant (fun q ↦ c • σ q) p = (c ^ 2)⁻¹ * curvatureDiscriminant σ p := by
  rw [curvatureDiscriminant_def, curvatureDiscriminant_def, meanCurvature_const_smul hc,
    gaussCurvature_const_smul hc]
  ring

/-- Positive ambient homothety scales `principalCurvatureMin` by `c⁻¹`. -/
theorem principalCurvatureMin_const_smul_of_pos {c : ℝ} (hc : 0 < c) (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureMin (fun q ↦ c • σ q) p = c⁻¹ * principalCurvatureMin σ p := by
  rw [principalCurvatureMin_def, principalCurvatureMin_def, meanCurvature_const_smul hc.ne',
    curvatureDiscriminant_const_smul hc.ne', ← inv_pow,
    Real.sqrt_mul (sq_nonneg c⁻¹), Real.sqrt_sq (inv_nonneg.mpr hc.le)]
  ring

/-- Positive ambient homothety scales `principalCurvatureMax` by `c⁻¹`. -/
theorem principalCurvatureMax_const_smul_of_pos {c : ℝ} (hc : 0 < c) (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureMax (fun q ↦ c • σ q) p = c⁻¹ * principalCurvatureMax σ p := by
  rw [principalCurvatureMax_def, principalCurvatureMax_def, meanCurvature_const_smul hc.ne',
    curvatureDiscriminant_const_smul hc.ne', ← inv_pow,
    Real.sqrt_mul (sq_nonneg c⁻¹), Real.sqrt_sq (inv_nonneg.mpr hc.le)]
  ring

/-- Negative ambient homothety sends `principalCurvatureMin` to `c⁻¹ * principalCurvatureMax`. -/
theorem principalCurvatureMin_const_smul_of_neg {c : ℝ} (hc : c < 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureMin (fun q ↦ c • σ q) p = c⁻¹ * principalCurvatureMax σ p := by
  rw [principalCurvatureMin_def, principalCurvatureMax_def, meanCurvature_const_smul hc.ne,
    curvatureDiscriminant_const_smul hc.ne, ← inv_pow,
    Real.sqrt_mul (sq_nonneg c⁻¹), Real.sqrt_sq_eq_abs, abs_of_neg (inv_lt_zero.mpr hc)]
  ring

/-- Negative ambient homothety sends `principalCurvatureMax` to `c⁻¹ * principalCurvatureMin`. -/
theorem principalCurvatureMax_const_smul_of_neg {c : ℝ} (hc : c < 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureMax (fun q ↦ c • σ q) p = c⁻¹ * principalCurvatureMin σ p := by
  rw [principalCurvatureMax_def, principalCurvatureMin_def, meanCurvature_const_smul hc.ne,
    curvatureDiscriminant_const_smul hc.ne, ← inv_pow,
    Real.sqrt_mul (sq_nonneg c⁻¹), Real.sqrt_sq_eq_abs, abs_of_neg (inv_lt_zero.mpr hc)]
  ring

/-- Cross-product-preserving linear isometries preserve `weingartenMatrix`. -/
theorem weingartenMatrix_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (σ : ℝ² → ℝ³) (p : ℝ²) :
    weingartenMatrix (Q ∘ σ) p = weingartenMatrix σ p := by
  rw [weingartenMatrix_def, weingartenMatrix_def, firstFundForm_comp_isometry,
    secondFundFormMat_comp_isometry Q hQ]

/-- Cross-product-preserving linear isometries preserve `gaussCurvature`. -/
theorem gaussCurvature_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (σ : ℝ² → ℝ³) (p : ℝ²) :
    gaussCurvature (Q ∘ σ) p = gaussCurvature σ p := by
  rw [gaussCurvature_def, gaussCurvature_def, weingartenMatrix_comp_isometry Q hQ]

/-- Cross-product-preserving linear isometries preserve `curvatureDiscriminant`. -/
theorem curvatureDiscriminant_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (σ : ℝ² → ℝ³) (p : ℝ²) :
    curvatureDiscriminant (Q ∘ σ) p = curvatureDiscriminant σ p := by
  rw [curvatureDiscriminant_def, curvatureDiscriminant_def, meanCurvature_comp_isometry Q hQ,
    gaussCurvature_comp_isometry Q hQ]

/-- Cross-product-preserving linear isometries preserve `principalCurvatureMin`. -/
theorem principalCurvatureMin_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureMin (Q ∘ σ) p = principalCurvatureMin σ p := by
  rw [principalCurvatureMin_def, principalCurvatureMin_def, meanCurvature_comp_isometry Q hQ,
    curvatureDiscriminant_comp_isometry Q hQ]

/-- Cross-product-preserving linear isometries preserve `principalCurvatureMax`. -/
theorem principalCurvatureMax_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureMax (Q ∘ σ) p = principalCurvatureMax σ p := by
  rw [principalCurvatureMax_def, principalCurvatureMax_def, meanCurvature_comp_isometry Q hQ,
    curvatureDiscriminant_comp_isometry Q hQ]

/-- Vertical-axis rotation preserves `gaussCurvature`. -/
theorem gaussCurvature_comp_rotationZ (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    gaussCurvature (rotationZ θ ∘ σ) p = gaussCurvature σ p :=
  gaussCurvature_comp_isometry (rotationZ θ) (rotationZ_preserves_cross θ) σ p

/-- Vertical-axis rotation preserves `curvatureDiscriminant`. -/
theorem curvatureDiscriminant_comp_rotationZ (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    curvatureDiscriminant (rotationZ θ ∘ σ) p = curvatureDiscriminant σ p :=
  curvatureDiscriminant_comp_isometry (rotationZ θ) (rotationZ_preserves_cross θ) σ p

/-- Vertical-axis rotation preserves `principalCurvatureMin`. -/
theorem principalCurvatureMin_comp_rotationZ (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureMin (rotationZ θ ∘ σ) p = principalCurvatureMin σ p :=
  principalCurvatureMin_comp_isometry (rotationZ θ) (rotationZ_preserves_cross θ) σ p

/-- Vertical-axis rotation preserves `principalCurvatureMax`. -/
theorem principalCurvatureMax_comp_rotationZ (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureMax (rotationZ θ ∘ σ) p = principalCurvatureMax σ p :=
  principalCurvatureMax_comp_isometry (rotationZ θ) (rotationZ_preserves_cross θ) σ p

private lemma det_inv_conj_mul_conj {I II J : Matrix (Fin 2) (Fin 2) ℝ}
    (hI : IsUnit I.det) (hJ : IsUnit J.det) :
    ((Jᵀ * I * J)⁻¹ * (Jᵀ * II * J)).det = (I⁻¹ * II).det := by
  have hJT : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  have hinv : (Jᵀ * I * J)⁻¹ = J⁻¹ * I⁻¹ * Jᵀ⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc
      (J⁻¹ * I⁻¹ * Jᵀ⁻¹) * (Jᵀ * I * J)
        = J⁻¹ * (I⁻¹ * ((Jᵀ⁻¹ * Jᵀ) * I)) * J := by simp only [Matrix.mul_assoc]
      _ = J⁻¹ * (I⁻¹ * I) * J := by rw [Matrix.nonsing_inv_mul _ hJT, Matrix.one_mul]
      _ = J⁻¹ * J := by rw [Matrix.nonsing_inv_mul _ hI, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hJ
  have hconj : (Jᵀ * I * J)⁻¹ * (Jᵀ * II * J) = J⁻¹ * (I⁻¹ * II) * J := by
    rw [hinv]
    calc
      J⁻¹ * I⁻¹ * Jᵀ⁻¹ * (Jᵀ * II * J)
        = J⁻¹ * (I⁻¹ * ((Jᵀ⁻¹ * Jᵀ) * II)) * J := by simp only [Matrix.mul_assoc]
      _ = J⁻¹ * (I⁻¹ * II) * J := by rw [Matrix.nonsing_inv_mul _ hJT, Matrix.one_mul]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_comm J⁻¹.det, mul_assoc,
    ← Matrix.det_mul, Matrix.nonsing_inv_mul _ hJ, Matrix.det_one, mul_one]

/-- Orientation-preserving `C²` reparametrization preserves `gaussCurvature`. -/
theorem gaussCurvature_comp_of_det_pos {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det) :
    gaussCurvature (σ ∘ φ) p = gaussCurvature σ (φ p) := by
  have hσd := hσ.differentiableAt (by norm_num)
  have hφd := hφ.differentiableAt (by norm_num)
  by_cases hnc : normalCross σ (φ p) = 0
  · rw [gaussCurvature_of_normalCross_eq_zero (by rw [normalCross_comp hσd hφd, hnc, smul_zero]),
      gaussCurvature_of_normalCross_eq_zero hnc]
  · rw [gaussCurvature_def, gaussCurvature_def, weingartenMatrix_def, weingartenMatrix_def,
      firstFundForm_comp hσd hφd, secondFundFormMat_comp_of_det_pos hσ hφ hdet,
      Matrix.neg_mul, Matrix.neg_mul, Matrix.det_neg, Matrix.det_neg,
      det_inv_conj_mul_conj ((isUnit_firstFundForm_det_iff _ _).mpr hnc) hdet.ne'.isUnit]

/-- Orientation-reversing `C²` reparametrization preserves `gaussCurvature`. -/
theorem gaussCurvature_comp_of_det_neg {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det < 0) :
    gaussCurvature (σ ∘ φ) p = gaussCurvature σ (φ p) := by
  have hσd := hσ.differentiableAt (by norm_num)
  have hφd := hφ.differentiableAt (by norm_num)
  by_cases hnc : normalCross σ (φ p) = 0
  · rw [gaussCurvature_of_normalCross_eq_zero (by rw [normalCross_comp hσd hφd, hnc, smul_zero]),
      gaussCurvature_of_normalCross_eq_zero hnc]
  · rw [gaussCurvature_def, gaussCurvature_def, weingartenMatrix_def, weingartenMatrix_def,
      firstFundForm_comp hσd hφd, secondFundFormMat_comp_of_det_neg hσ hφ hdet,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.det_neg,
      Fintype.card_fin, neg_one_pow_two, one_mul,
      det_inv_conj_mul_conj ((isUnit_firstFundForm_det_iff _ _).mpr hnc) hdet.ne.isUnit]

/-- Orientation-preserving `C²` reparametrization preserves `curvatureDiscriminant`. -/
theorem curvatureDiscriminant_comp_of_det_pos {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det) :
    curvatureDiscriminant (σ ∘ φ) p = curvatureDiscriminant σ (φ p) := by
  rw [curvatureDiscriminant_def, curvatureDiscriminant_def,
    meanCurvature_comp_of_det_pos hσ hφ hdet, gaussCurvature_comp_of_det_pos hσ hφ hdet]

/-- Orientation-reversing `C²` reparametrization preserves `curvatureDiscriminant`. -/
theorem curvatureDiscriminant_comp_of_det_neg {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det < 0) :
    curvatureDiscriminant (σ ∘ φ) p = curvatureDiscriminant σ (φ p) := by
  rw [curvatureDiscriminant_def, curvatureDiscriminant_def,
    meanCurvature_comp_of_det_neg hσ hφ hdet, gaussCurvature_comp_of_det_neg hσ hφ hdet, neg_sq]

/-- Orientation-preserving `C²` reparametrization preserves `principalCurvatureMin`. -/
theorem principalCurvatureMin_comp_of_det_pos {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det) :
    principalCurvatureMin (σ ∘ φ) p = principalCurvatureMin σ (φ p) := by
  rw [principalCurvatureMin_def, principalCurvatureMin_def,
    meanCurvature_comp_of_det_pos hσ hφ hdet, curvatureDiscriminant_comp_of_det_pos hσ hφ hdet]

/-- Orientation-preserving `C²` reparametrization preserves `principalCurvatureMax`. -/
theorem principalCurvatureMax_comp_of_det_pos {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det) :
    principalCurvatureMax (σ ∘ φ) p = principalCurvatureMax σ (φ p) := by
  rw [principalCurvatureMax_def, principalCurvatureMax_def,
    meanCurvature_comp_of_det_pos hσ hφ hdet, curvatureDiscriminant_comp_of_det_pos hσ hφ hdet]

/-- Orientation-reversing `C²` reparametrization negates and swaps `principalCurvatureMin` to
`-principalCurvatureMax`. -/
theorem principalCurvatureMin_comp_of_det_neg {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det < 0) :
    principalCurvatureMin (σ ∘ φ) p = -principalCurvatureMax σ (φ p) := by
  rw [principalCurvatureMin_def, principalCurvatureMax_def,
    meanCurvature_comp_of_det_neg hσ hφ hdet, curvatureDiscriminant_comp_of_det_neg hσ hφ hdet]
  ring

/-- Orientation-reversing `C²` reparametrization negates and swaps `principalCurvatureMax` to
`-principalCurvatureMin`. -/
theorem principalCurvatureMax_comp_of_det_neg {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det < 0) :
    principalCurvatureMax (σ ∘ φ) p = -principalCurvatureMin σ (φ p) := by
  rw [principalCurvatureMax_def, principalCurvatureMin_def,
    meanCurvature_comp_of_det_neg hσ hφ hdet, curvatureDiscriminant_comp_of_det_neg hσ hφ hdet]
  ring

end Transformations

/-! ### Canonical geometric witnesses -/

section Witnesses

private def planeCLM : ℝ² →L[ℝ] ℝ³ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (EuclideanSpace.single (0 : Fin 3) 1) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (EuclideanSpace.single (1 : Fin 3) 1)

private lemma plane_eq_clm :
    (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) = (planeCLM : ℝ² → ℝ³) := by
  funext q; ext k; fin_cases k <;> simp [planeCLM]

private lemma gaussCurvature_plane (p : ℝ²) :
    gaussCurvature (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p = 0 := by
  have htan : ∀ q i, paramTangent (fun r : ℝ² ↦ toLp 2 ![r 0, r 1, 0]) q i =
      planeCLM (EuclideanSpace.single i 1) := fun q i ↦ by
    rw [paramTangent_def, plane_eq_clm, planeCLM.hasFDerivAt.fderiv]
  have hII : secondFundFormMat (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p = 0 := by
    ext i j
    rw [secondFundFormMat_apply, paramSecondDeriv_def]
    simp_rw [htan, fderiv_const_apply]
    simp
  simp [gaussCurvature_def, weingartenMatrix_def, hII]

/-- **Planar witness.** The horizontal coordinate plane has both principal curvatures equal to `0`
everywhere. -/
theorem principalCurvatures_plane (p : ℝ²) :
    principalCurvatureMin (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p = 0 ∧
      principalCurvatureMax (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p = 0 := by
  have hH := meanCurvature_plane p
  have hK := gaussCurvature_plane p
  have hΔ : curvatureDiscriminant (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p = 0 := by
    rw [curvatureDiscriminant_def, hH, hK]; ring
  simp [principalCurvatureMin_def, principalCurvatureMax_def, hH, hΔ]

/-- **Planar umbilical witness.** The horizontal coordinate plane is umbilical everywhere. -/
theorem isUmbilicalAt_plane (p : ℝ²) :
    TauCeti.IsUmbilicalAt (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p := by
  have hσ : ContDiffAt ℝ 2 (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p := by
    rw [plane_eq_clm]; exact (planeCLM.contDiff (n := 2)).contDiffAt
  have hnc : normalCross (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p ≠ 0 :=
    (hasAxiSymmMeanCurvatureOn_plane_zero p (Set.mem_univ p)).1
  rw [isUmbilicalAt_iff_principalCurvatures_eq hσ]
  exact ⟨hnc, by rw [(principalCurvatures_plane p).1, (principalCurvatures_plane p).2]⟩

private lemma hasFDerivAt_proj_comp' {f : ℝ → ℝ} {f' : ℝ} (i : Fin 2) (p : ℝ²)
    (hf : HasDerivAt f f' (p i)) :
    HasFDerivAt (fun q : ℝ² ↦ f (q i))
      (f' • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i) p :=
  hf.comp_hasFDerivAt p ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt (x := p))

private lemma gaussCurvature_verticalCylinder {R : ℝ} (hR : 0 < R) (p : ℝ²) :
    gaussCurvature (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p = 0 := by
  let σ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]
  have hnc : normalCross σ p ≠ 0 :=
    (hasAxiSymmMeanCurvatureOn_verticalCylinder hR p (Set.mem_univ p)).1
  have htan0 : ∀ q : ℝ², paramTangent σ q 0 = EuclideanSpace.single 2 1 := fun q ↦ by
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let e0 : ℝ³ := EuclideanSpace.single 0 1
    let e1 : ℝ³ := EuclideanSpace.single 1 1
    let e2 : ℝ³ := EuclideanSpace.single 2 1
    have hfun : σ = fun r ↦ (R * Real.cos (r 1)) • e0 + (R * Real.sin (r 1)) • e1 + P0 r • e2 := by
      funext r; ext k; fin_cases k <;> simp [σ, P0, e0, e1, e2]
    have h0 := (hasFDerivAt_proj_comp' 1 q ((Real.hasDerivAt_cos (q 1)).const_mul R)).smul_const e0
    have h1 := (hasFDerivAt_proj_comp' 1 q ((Real.hasDerivAt_sin (q 1)).const_mul R)).smul_const e1
    have hsum := (h0.fun_add h1).fun_add ((P0.hasFDerivAt (x := q)).smul_const e2)
    rw [paramTangent_def, hfun, hsum.fderiv]
    ext k; fin_cases k <;> simp [P0, e0, e1, e2]
  have hII0 : ∀ i : Fin 2, secondFundFormMat σ p i 0 = 0 := fun i ↦ by
    rw [secondFundFormMat_apply, paramSecondDeriv_def]
    simp_rw [htan0, fderiv_const_apply]
    simp
  rw [gaussCurvature_eq_det_div hnc, Matrix.det_fin_two, hII0 0, hII0 1]
  ring

/-- **Circular cylinder witness.** For `R > 0`, the inward-oriented vertical circular cylinder
`p ↦ (R cos (p 1), R sin (p 1), p 0)` has principal curvatures `0` and `R⁻¹`. -/
theorem principalCurvatures_verticalCylinder {R : ℝ} (hR : 0 < R) (p : ℝ²) :
    principalCurvatureMin
        (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p = 0 ∧
      principalCurvatureMax
        (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p = R⁻¹ := by
  have hH := meanCurvature_verticalCylinder hR p
  have hK := gaussCurvature_verticalCylinder hR p
  have hpair := eq_principalCurvatures_of_add_and_mul (κ₁ := 0) (κ₂ := R⁻¹)
    (by rw [hH]; field_simp [hR.ne']; ring) (by rw [hK]; ring)
  rw [min_eq_left (inv_nonneg.mpr hR.le), max_eq_right (inv_nonneg.mpr hR.le)] at hpair
  exact hpair

/-- **Non-umbilical cylinder witness.** For `R > 0`, the vertical circular cylinder is not
umbilical at any point. -/
theorem not_isUmbilicalAt_verticalCylinder {R : ℝ} (hR : 0 < R) (p : ℝ²) :
    ¬ TauCeti.IsUmbilicalAt
        (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hσ : ContDiffAt ℝ 2
      (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p := by
    have hfun : (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) =
        fun q ↦ (R * Real.cos (P1 q)) • e0 + (R * Real.sin (P1 q)) • e1 + P0 q • e2 := by
      funext q; ext k; fin_cases k <;> simp [P0, P1, e0, e1, e2]
    rw [hfun]
    exact (((contDiff_const.mul (Real.contDiff_cos.comp (P1.contDiff (n := 2)))).smul
      (contDiff_const (c := e0))).add
      ((contDiff_const.mul (Real.contDiff_sin.comp (P1.contDiff (n := 2)))).smul
        (contDiff_const (c := e1)))).add
      ((P0.contDiff (n := 2)).smul (contDiff_const (c := e2))) |>.contDiffAt
  rw [isUmbilicalAt_iff_principalCurvatures_eq hσ]
  rintro ⟨_, heq⟩
  rw [(principalCurvatures_verticalCylinder hR p).1,
    (principalCurvatures_verticalCylinder hR p).2] at heq
  exact (inv_pos.mpr hR).ne heq

/-- **Hyperbolic saddle witness.** At `0`, the saddle `p ↦ (p 0, p 1, (p 0)^2 - (p 1)^2)` has
principal curvatures `-2` and `2`. -/
theorem principalCurvatures_saddle_zero :
    principalCurvatureMin (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 = -2 ∧
      principalCurvatureMax (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 = 2 := by
  have hpair := eq_principalCurvatures_of_add_and_mul (κ₁ := -2) (κ₂ := 2)
    (by rw [meanCurvature_saddle_zero]; norm_num)
    (by rw [gaussCurvature_saddle_zero]; norm_num)
  norm_num at hpair
  exact hpair

/-- **Elliptic paraboloid witness.** At `0`, the elliptic paraboloid
`p ↦ (p 0, p 1, ((p 0)^2 + (p 1)^2) / 2)` is umbilical with both principal curvatures equal to `1`.
-/
theorem principalCurvatures_paraboloid_zero :
    let σ : ℝ² → ℝ³ := fun p ↦ toLp 2 ![p 0, p 1, (p 0 ^ 2 + p 1 ^ 2) / 2]
    TauCeti.IsUmbilicalAt σ 0 ∧
      principalCurvatureMin σ 0 = 1 ∧ principalCurvatureMax σ 0 = 1 := by
  intro σ
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : σ = fun p ↦ P0 p • e0 + P1 p • e1 + ((P0 p * P0 p + P1 p * P1 p) / 2) • e2 := by
    funext p; ext k; fin_cases k <;> simp [σ, P0, P1, e0, e1, e2, sq]
  have hσ : ContDiffAt ℝ 2 σ 0 := by
    rw [hfun]
    exact (((P0.contDiff (n := 2)).smul (contDiff_const (c := e0))).add
      ((P1.contDiff (n := 2)).smul (contDiff_const (c := e1)))).add
      ((((P0.contDiff (n := 2)).mul (P0.contDiff (n := 2))).add
        ((P1.contDiff (n := 2)).mul (P1.contDiff (n := 2)))).div_const 2 |>.smul
          (contDiff_const (c := e2))) |>.contDiffAt
  have hfd : ∀ q : ℝ², fderiv ℝ σ q =
      P0.smulRight e0 + P1.smulRight e1 + ((q 0 • P0 + q 1 • P1).smulRight e2) := fun q ↦ by
    have hq0 : HasFDerivAt (fun p ↦ P0 p * P0 p) ((2 * q 0) • P0) q := by
      convert (P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q)) using 1
      ext v; simp [P0]; ring
    have hq1 : HasFDerivAt (fun p ↦ P1 p * P1 p) ((2 * q 1) • P1) q := by
      convert (P1.hasFDerivAt (x := q)).mul (P1.hasFDerivAt (x := q)) using 1
      ext v; simp [P1]; ring
    have hq2 : HasFDerivAt (fun p ↦ (P0 p * P0 p + P1 p * P1 p) / 2) (q 0 • P0 + q 1 • P1) q := by
      have hmul := (hq0.fun_add hq1).const_mul (2⁻¹ : ℝ)
      convert hmul using 1
      · funext p; ring
      · ext v; simp [P0, P1]; ring
    rw [hfun, (((P0.hasFDerivAt (x := q)).smul_const e0).fun_add
      ((P1.hasFDerivAt (x := q)).smul_const e1)).fun_add (hq2.smul_const e2) |>.fderiv]
  have htan : ∀ q (i : Fin 2), paramTangent σ q i =
      if i = 0 then e0 + q 0 • e2 else e1 + q 1 • e2 := fun q i ↦ by
    rw [paramTangent_def, hfd]
    fin_cases i <;> ext k <;> fin_cases k <;> simp [P0, P1, e0, e1, e2]
  have hnc : normalCross σ 0 = e2 := by
    rw [normalCross_def, htan 0 0, htan 0 1]
    ext k; fin_cases k <;> simp [cross_apply, e0, e1, e2]
  have hnc_ne : normalCross σ 0 ≠ 0 := by
    rw [hnc]; intro h
    have h2 := congrArg (fun x : ℝ³ ↦ x 2) h; simp [e2] at h2
  have hN : unitNormal σ 0 = e2 := by
    rw [unitNormal_def, hnc]; simp [e2]
  have hsd : ∀ i j : Fin 2, paramSecondDeriv σ 0 i j = if i = j then e2 else 0 := fun i j ↦ by
    rw [paramSecondDeriv_def]
    fin_cases j <;> dsimp
    · have h0 : (fun q ↦ paramTangent σ q 0) = fun q ↦ e0 + P0 q • e2 := by
        funext q; simp [htan, P0]
      have hd0 := (hasFDerivAt_const e0 (0 : ℝ²)).fun_add ((P0.hasFDerivAt (x := 0)).smul_const e2)
      rw [h0, hd0.fderiv]
      fin_cases i <;> ext k <;> fin_cases k <;> simp [P0, e2]
    · have h1 : (fun q ↦ paramTangent σ q 1) = fun q ↦ e1 + P1 q • e2 := by
        funext q; simp [htan, P1]
      have hd1 := (hasFDerivAt_const e1 (0 : ℝ²)).fun_add ((P1.hasFDerivAt (x := 0)).smul_const e2)
      rw [h1, hd1.fderiv]
      fin_cases i <;> ext k <;> fin_cases k <;> simp [P1, e2]
  have hI : firstFundForm σ 0 = 1 := by
    ext i j; rw [firstFundForm_apply, htan 0 i, htan 0 j]
    fin_cases i <;> fin_cases j <;> simp [e0, e1, e2, PiLp.inner_apply]
  have hII : secondFundFormMat σ 0 = 1 := by
    ext i j; rw [secondFundFormMat_apply, hsd i j, hN]
    fin_cases i <;> fin_cases j <;> simp [e2]
  have hW : weingartenMatrix σ 0 = -1 := by
    rw [weingartenMatrix_def, hI, hII, inv_one, Matrix.neg_mul, Matrix.one_mul]
  have hH : meanCurvature σ 0 = 1 := by
    rw [meanCurvature_def, hW, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hK : gaussCurvature σ 0 = 1 := by
    rw [gaussCurvature_def, hW, Matrix.det_neg, Matrix.det_one, Fintype.card_fin]; norm_num
  have hpair := eq_principalCurvatures_of_add_and_mul (κ₁ := 1) (κ₂ := 1)
    (by rw [hH]; norm_num) (by rw [hK]; norm_num)
  simp only [min_self, max_self] at hpair
  refine ⟨(isUmbilicalAt_iff_principalCurvatures_eq hσ).mpr ⟨hnc_ne, by rw [hpair.1, hpair.2]⟩,
    hpair.1, hpair.2⟩

end Witnesses

end ParametricSurface

end
