module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.WeingartenBrioschi

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Hyperbolic Points, Asymptotic Coordinates, Lelieuvre Equations, and Witnesses

For parametrized surfaces $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 2) →`
`EuclideanSpace ℝ (Fin 3)`), building on
`PaperLib.Geometry.DifferentialGeometry.ParametricSurface.WeingartenBrioschi`, this module
develops hyperbolic asymptotic geometry and the Lelieuvre representation:

1. **Hyperbolic points and asymptotic directions / parametrizations**:
   `IsAsymptoticDirAt`, `isAsymptoticDirAt_iff_inner_fderiv`,
   `det_secondFundFormMat_neg_of_gaussCurvature_neg`,
   `exists_pos_neg_eigenvalues_weingartenMatrix_of_gaussCurvature_neg`,
   `exists_linearIndependent_asymptoticDirAt_of_gaussCurvature_neg`,
   `IsAsymptoticParamAt`, `IsNegOrientedAsymptoticParamAt`.
2. **Lelieuvre normal, asymptotic frame, and Lelieuvre PDEs**:
   `lelieuvreNormal` ($\nu_{\mathrm{L}} = (-K_\sigma)^{-1/4} N_\sigma$),
   `norm_unitNormalTangent_of_isAsymptoticParamAt`, `linearIndependent_asymptoticFrame`,
   `paramTangent_zero_eq_smul_cross3_unitNormalTangent`,
   `paramTangent_one_eq_neg_smul_cross3_unitNormalTangent`,
   `paramTangent_zero_eq_cross3_fderiv_lelieuvreNormal`,
   `paramTangent_one_eq_neg_cross3_fderiv_lelieuvreNormal`,
   `cross3_lelieuvreNormal_mixedPartial_eq_zero`,
   `cross3_lelieuvreNormal_mixedPartial_swap_eq_zero`, and the pseudospherical specialization
   $K_\sigma \equiv -1$.
3. **Hyperbolic paraboloid witnesses**: `hyperbolicParaboloidPos` ($(u, v, u v)$) and
   `hyperbolicParaboloidNeg` ($(u, v, -u v)$), certifying $C^\infty$ regularity, non-constant
   negative Gaussian curvature $-(1 + u^2 + v^2)^{-2}$, opposite Lelieuvre signs, mixed-partial
   compatibility, and $\|\partial_0 N(1, 0)\| = 1 / 2 \neq 1$.

## Main declarations

- `ParametricSurface.IsAsymptoticDirAt`, `ParametricSurface.isAsymptoticDirAt_iff_inner_fderiv`,
  `ParametricSurface.det_secondFundFormMat_neg_of_gaussCurvature_neg`,
  `ParametricSurface.exists_pos_neg_eigenvalues_weingartenMatrix_of_gaussCurvature_neg`,
  `ParametricSurface.exists_linearIndependent_asymptoticDirAt_of_gaussCurvature_neg`.
- `ParametricSurface.IsAsymptoticParamAt`, `ParametricSurface.IsNegOrientedAsymptoticParamAt`,
  `ParametricSurface.lelieuvreNormal`, `ParametricSurface.norm_lelieuvreNormal`,
  `ParametricSurface.norm_unitNormalTangent_of_isAsymptoticParamAt`,
  `ParametricSurface.linearIndependent_asymptoticFrame`.
- `ParametricSurface.paramTangent_zero_eq_smul_cross3_unitNormalTangent`,
  `ParametricSurface.paramTangent_one_eq_neg_smul_cross3_unitNormalTangent`,
  `ParametricSurface.paramTangent_zero_eq_cross3_fderiv_lelieuvreNormal`,
  `ParametricSurface.paramTangent_one_eq_neg_cross3_fderiv_lelieuvreNormal`,
  `ParametricSurface.cross3_lelieuvreNormal_mixedPartial_eq_zero`,
  `ParametricSurface.cross3_lelieuvreNormal_mixedPartial_swap_eq_zero`,
  `ParametricSurface.paramTangent_zero_eq_cross3_unitNormalTangent_of_gaussCurvature_eq_neg_one`,
  `ParametricSurface.cross3_unitNormal_mixedPartial_eq_zero_of_gaussCurvature_eq_neg_one`.
- `ParametricSurface.hyperbolicParaboloidPos`, `ParametricSurface.hyperbolicParaboloidNeg`,
  `ParametricSurface.gaussCurvature_hyperbolicParaboloidPos`,
  `ParametricSurface.gaussCurvature_hyperbolicParaboloidNeg`,
  `ParametricSurface.gaussCurvature_hyperbolicParaboloidNeg_nonconst`,
  `ParametricSurface.lelieuvre_witnesses_signs`,
  `ParametricSurface.norm_unitNormalTangent_hyperbolicParaboloidNeg_one_zero_ne_one`.
-/

@[expose] public section

open Function InnerProductGeometry Matrix WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Hyperbolic points, asymptotic coordinates, and Lelieuvre equations -/

section HyperbolicAndLelieuvre

/-- A nonzero direction `w : ℝ²` is an **asymptotic direction** of `σ` at `p` if
`∑ i, ∑ j, w i * II_{ij}(p) * w j = 0`. -/
def IsAsymptoticDirAt (σ : ℝ² → ℝ³) (p w : ℝ²) : Prop :=
  w ≠ 0 ∧ ∑ i : Fin 2, ∑ j : Fin 2, w i * secondFundFormMat σ p i j * w j = 0

/-- Defining equivalence for `ParametricSurface.IsAsymptoticDirAt`. -/
theorem isAsymptoticDirAt_def (σ : ℝ² → ℝ³) (p w : ℝ²) :
    IsAsymptoticDirAt σ p w ↔
      w ≠ 0 ∧ ∑ i : Fin 2, ∑ j : Fin 2, w i * secondFundFormMat σ p i j * w j = 0 := Iff.rfl

/-- Characterization of asymptotic directions via `⟪Dσ(p) w, D(N_σ)(p) w⟫ = 0`. -/
theorem isAsymptoticDirAt_iff_inner_fderiv {σ : ℝ² → ℝ³} {p w : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    IsAsymptoticDirAt σ p w ↔
      w ≠ 0 ∧ inner ℝ (fderiv ℝ σ p w) (fderiv ℝ (unitNormal σ) p w) = 0 := by
  rw [isAsymptoticDirAt_def]; refine and_congr_right fun _ ↦ ?_
  have hinner : inner ℝ (fderiv ℝ σ p w) (fderiv ℝ (unitNormal σ) p w) =
      -(∑ i : Fin 2, ∑ j : Fin 2, w i * secondFundFormMat σ p i j * w j) := by
    rw [fderiv_eq_sum_paramTangent, fderiv_unitNormal_eq_sum_unitNormalTangent, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
    simp_rw [inner_paramTangent_unitNormalTangent hσ hnc]
    simp only [Fin.sum_univ_two]; ring
  rw [hinner, neg_eq_zero]

/-- At any hyperbolic point (`gaussCurvature σ p < 0`) of a regular surface,
`(secondFundFormMat σ p).det < 0`. -/
theorem det_secondFundFormMat_neg_of_gaussCurvature_neg {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0) :
    (secondFundFormMat σ p).det < 0 := by
  rw [gaussCurvature_eq_det_div hnc] at hK
  exact (div_neg_iff.mp hK).elim (fun h ↦ absurd h.2 (not_lt.mpr (firstFundForm_det_nonneg σ p)))
    (fun h ↦ h.1)

/-- At a hyperbolic point (`gaussCurvature σ p < 0`), `weingartenMatrix σ p` has one strictly
positive real eigenvalue and one strictly negative real eigenvalue. -/
theorem exists_pos_neg_eigenvalues_weingartenMatrix_of_gaussCurvature_neg
    {σ : ℝ² → ℝ³} {p : ℝ²} (hK : gaussCurvature σ p < 0) :
    ∃ μ_pos μ_neg : ℝ, 0 < μ_pos ∧ μ_neg < 0 ∧
      Module.End.HasEigenvalue (weingartenMatrix σ p).toLin' μ_pos ∧
      Module.End.HasEigenvalue (weingartenMatrix σ p).toLin' μ_neg := by
  let W := weingartenMatrix σ p; let t : ℝ := W.trace; let D : ℝ := W.det
  have hD : D < 0 := by simpa only [D, W, ← gaussCurvature_def] using hK
  let s : ℝ := √(t ^ 2 - 4 * D)
  have hdisc : 0 < t ^ 2 - 4 * D := by nlinarith [sq_nonneg t]
  have hs_sq : s ^ 2 = t ^ 2 - 4 * D := Real.sq_sqrt hdisc.le
  have hs_pos : |t| < s := by
    have hsq : |t| ^ 2 < s ^ 2 := by rw [hs_sq, sq_abs]; linarith
    nlinarith [Real.sqrt_nonneg (t ^ 2 - 4 * D), abs_nonneg t]
  let μ_pos : ℝ := (t + s) / 2; let μ_neg : ℝ := (t - s) / 2
  have hpos : 0 < μ_pos := by
    have ht : -|t| ≤ t := neg_abs_le t
    dsimp [μ_pos]; linarith
  have hneg : μ_neg < 0 := by
    have ht : t ≤ |t| := le_abs_self t
    dsimp [μ_neg]; linarith
  have hchar : ∀ μ : ℝ, μ ^ 2 - t * μ + D = 0 →
      Module.End.HasEigenvalue W.toLin' μ := fun μ hμ ↦ by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum]
    have hdet0 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - W).det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ↓reduceIte, mul_one, Fin.isValue, zero_ne_one, one_ne_zero, mul_zero, zero_sub]
      have ht : t = W 0 0 + W 1 1 := Matrix.trace_fin_two W
      have hD' : D = W 0 0 * W 1 1 - W 0 1 * W 1 0 := Matrix.det_fin_two W
      linear_combination hμ + μ * ht - hD'
    have hmemW : μ ∈ spectrum ℝ W := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
      simp [Algebra.algebraMap_eq_smul_one, hdet0]
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, map_sub, map_smul,
      Matrix.isUnit_toLin'_iff] using hmemW
  have hquad_pos : μ_pos ^ 2 - t * μ_pos + D = 0 := by
    dsimp [μ_pos]; linear_combination hs_sq / 4
  have hquad_neg : μ_neg ^ 2 - t * μ_neg + D = 0 := by
    dsimp [μ_neg]; linear_combination hs_sq / 4
  exact ⟨μ_pos, μ_neg, hpos, hneg, hchar μ_pos hquad_pos, hchar μ_neg hquad_neg⟩

/-- **Existence of two linearly independent asymptotic directions at any hyperbolic point.** -/
theorem exists_linearIndependent_asymptoticDirAt_of_gaussCurvature_neg
    {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hK : gaussCurvature σ p < 0) :
    ∃ w₁ w₂ : ℝ², LinearIndependent ℝ ![w₁, w₂] ∧
      IsAsymptoticDirAt σ p w₁ ∧ IsAsymptoticDirAt σ p w₂ := by
  let II := secondFundFormMat σ p
  have hII_symm : II 1 0 = II 0 1 := (secondFundFormMat_isSymm hσ).apply 0 1
  have hdet_neg : II.det < 0 := det_secondFundFormMat_neg_of_gaussCurvature_neg hnc hK
  have hdisc : 0 < II 0 1 ^ 2 - II 0 0 * II 1 1 := by
    rw [Matrix.det_fin_two, hII_symm] at hdet_neg; linarith
  have hquad : ∀ w : ℝ², (∑ i : Fin 2, ∑ j : Fin 2, w i * II i j * w j) =
      II 0 0 * (w 0) ^ 2 + 2 * II 0 1 * (w 0) * (w 1) + II 1 1 * (w 1) ^ 2 := fun w ↦ by
    simp only [Fin.sum_univ_two, hII_symm]; ring
  have hli_of_det : ∀ w₁ w₂ : ℝ², w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 ≠ 0 →
      LinearIndependent ℝ ![w₁, w₂] := fun w₁ w₂ hdet ↦ by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrArg (fun x : ℝ² ↦ x 0) hc; have h1 := congrArg (fun x : ℝ² ↦ x 1) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    have hc0 := (mul_eq_zero.mp (show (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) * c 0 = 0 by
      linear_combination w₂ 1 * h0 - w₂ 0 * h1)).resolve_left hdet
    have hc1 := (mul_eq_zero.mp (show (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) * c 1 = 0 by
      linear_combination -w₁ 1 * h0 + w₁ 0 * h1)).resolve_left hdet
    intro i; fin_cases i <;> [exact hc0; exact hc1]
  by_cases he : II 0 0 = 0
  · have hf : II 0 1 ≠ 0 := fun h0 ↦ by rw [he, h0] at hdisc; linarith
    let w₁ : ℝ² := toLp 2 ![1, 0]; let w₂ : ℝ² := toLp 2 ![-II 1 1, 2 * II 0 1]
    refine ⟨w₁, w₂, hli_of_det w₁ w₂ (by simp [w₁, w₂, hf]),
      ⟨fun h ↦ by simpa [w₁] using congrArg (fun x : ℝ² ↦ x 0) h, by rw [hquad]; simp [w₁, he]⟩,
      ⟨fun h ↦ by simpa [w₂, hf] using congrArg (fun x : ℝ² ↦ x 1) h,
        by rw [hquad]; simp [w₂, he]; ring⟩⟩
  · set δ : ℝ := √(II 0 1 ^ 2 - II 0 0 * II 1 1)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdisc
    have hδ_sq : δ ^ 2 = II 0 1 ^ 2 - II 0 0 * II 1 1 := Real.sq_sqrt hdisc.le
    let w₁ : ℝ² := toLp 2 ![-II 0 1 + δ, II 0 0]; let w₂ : ℝ² := toLp 2 ![-II 0 1 - δ, II 0 0]
    have hdetw : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 = 2 * δ * II 0 0 := by
      simp only [w₁, w₂, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    refine ⟨w₁, w₂, hli_of_det w₁ w₂ (by rw [hdetw]; exact mul_ne_zero (by linarith) he),
      ⟨fun h ↦ by simpa [w₁, he] using congrArg (fun x : ℝ² ↦ x 1) h,
        by rw [hquad]; simp only [w₁, Matrix.cons_val_zero, Matrix.cons_val_one]
           linear_combination II 0 0 * hδ_sq⟩,
      ⟨fun h ↦ by simpa [w₂, he] using congrArg (fun x : ℝ² ↦ x 1) h,
        by rw [hquad]; simp only [w₂, Matrix.cons_val_zero, Matrix.cons_val_one]
           linear_combination II 0 0 * hδ_sq⟩⟩

/-- A parametrization `σ : ℝ² → ℝ³` is **asymptotic at `p`** if `II_{00}(p) = 0` and
`II_{11}(p) = 0`. -/
def IsAsymptoticParamAt (σ : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  secondFundFormMat σ p 0 0 = 0 ∧ secondFundFormMat σ p 1 1 = 0

/-- Defining equivalence for `ParametricSurface.IsAsymptoticParamAt`. -/
@[simp, grind =]
theorem isAsymptoticParamAt_iff (σ : ℝ² → ℝ³) (p : ℝ²) :
    IsAsymptoticParamAt σ p ↔
      secondFundFormMat σ p 0 0 = 0 ∧ secondFundFormMat σ p 1 1 = 0 := Iff.rfl

/-- An asymptotic parametrization `σ` at `p` is **negatively oriented** when `II_{00} = II_{11} = 0`
and `II_{01} < 0`. -/
def IsNegOrientedAsymptoticParamAt (σ : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  IsAsymptoticParamAt σ p ∧ secondFundFormMat σ p 0 1 < 0

/-- Defining equivalence for `ParametricSurface.IsNegOrientedAsymptoticParamAt`. -/
@[simp, grind =]
theorem isNegOrientedAsymptoticParamAt_iff (σ : ℝ² → ℝ³) (p : ℝ²) :
    IsNegOrientedAsymptoticParamAt σ p ↔
      secondFundFormMat σ p 0 0 = 0 ∧ secondFundFormMat σ p 1 1 = 0 ∧
        secondFundFormMat σ p 0 1 < 0 := by
  rw [IsNegOrientedAsymptoticParamAt, isAsymptoticParamAt_iff, and_assoc]

/-- The **Lelieuvre normal** `ν_L(p) = (-K_σ(p)) ^ (-(1 / 4 : ℝ)) • unitNormal σ p` of `σ` at `p`.
-/
def lelieuvreNormal (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  ((-gaussCurvature σ p) ^ (-(1 / 4 : ℝ))) • unitNormal σ p

/-- Defining formula for `ParametricSurface.lelieuvreNormal`. -/
theorem lelieuvreNormal_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    lelieuvreNormal σ p = ((-gaussCurvature σ p) ^ (-(1 / 4 : ℝ))) • unitNormal σ p := rfl

/-- Euclidean norm of `lelieuvreNormal σ p` at a regular hyperbolic point. -/
theorem norm_lelieuvreNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0) :
    ‖lelieuvreNormal σ p‖ = (-gaussCurvature σ p) ^ (-(1 / 4 : ℝ)) := by
  rw [lelieuvreNormal_def, norm_smul, norm_unitNormal_of_ne_zero hnc, mul_one,
    Real.norm_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hK).le _)]

/-- When `gaussCurvature σ p = -1`, `lelieuvreNormal σ p = unitNormal σ p`. -/
@[simp]
theorem lelieuvreNormal_of_gaussCurvature_eq_neg_one {σ : ℝ² → ℝ³} {p : ℝ²}
    (hK : gaussCurvature σ p = -1) :
    lelieuvreNormal σ p = unitNormal σ p := by
  simp [lelieuvreNormal_def, hK]

private lemma weingarten_asymptotic_coeffs {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (hasymp : IsAsymptoticParamAt σ p) :
    let E := firstFundForm σ p 0 0; let F := firstFundForm σ p 0 1
    let G := firstFundForm σ p 1 1; let f := secondFundFormMat σ p 0 1
    let D := (firstFundForm σ p).det
    unitNormalTangent σ p 0 = (f / D) • (F • paramTangent σ p 0 - E • paramTangent σ p 1) ∧
      unitNormalTangent σ p 1 = (f / D) • (-G • paramTangent σ p 0 + F • paramTangent σ p 1) ∧
      gaussCurvature σ p = -(f ^ 2) / D := by
  intro E F G f D
  have hI_symm : firstFundForm σ p 1 0 = F := (firstFundForm_isSymm σ p).apply 0 1
  have hII_symm : secondFundFormMat σ p 1 0 = f := (secondFundFormMat_isSymm hσ).apply 0 1
  have hinv : (firstFundForm σ p)⁻¹ = D⁻¹ • (firstFundForm σ p).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have hII00 : secondFundFormMat σ p 0 0 = 0 := hasymp.1
  have hII11 : secondFundFormMat σ p 1 1 = 0 := hasymp.2
  have hW : ∀ i j : Fin 2, weingartenMatrix σ p i j =
      if i = 0 ∧ j = 0 then (f / D) * F else if i = 1 ∧ j = 0 then (f / D) * (-E)
      else if i = 0 ∧ j = 1 then (f / D) * (-G) else (f / D) * F := fun i j ↦ by
    rw [weingartenMatrix_def, Matrix.neg_mul, Matrix.neg_apply, hinv, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · change -(D⁻¹ * (firstFundForm σ p 1 1 * secondFundFormMat σ p 0 0 +
        (-firstFundForm σ p 0 1) * secondFundFormMat σ p 1 0)) = f / D * F
      rw [hII00, hII_symm]; ring
    · change -(D⁻¹ * (firstFundForm σ p 1 1 * secondFundFormMat σ p 0 1 +
        (-firstFundForm σ p 0 1) * secondFundFormMat σ p 1 1)) = f / D * (-G)
      rw [hII11]; ring
    · change -(D⁻¹ * ((-firstFundForm σ p 1 0) * secondFundFormMat σ p 0 0 +
        firstFundForm σ p 0 0 * secondFundFormMat σ p 1 0)) = f / D * (-E)
      rw [hII00, hII_symm]; ring
    · change -(D⁻¹ * ((-firstFundForm σ p 1 0) * secondFundFormMat σ p 0 1 +
        firstFundForm σ p 0 0 * secondFundFormMat σ p 1 1)) = f / D * F
      rw [hI_symm, hII11]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [unitNormalTangent_eq_sum_weingartenMatrix hσ hnc 0, Fin.sum_univ_two, hW 0 0, hW 1 0]
    simp only [and_self, ↓reduceIte, Fin.isValue, one_ne_zero, false_and]
    rw [smul_sub, smul_smul, smul_smul, mul_neg, neg_smul, sub_eq_add_neg]
  · rw [unitNormalTangent_eq_sum_weingartenMatrix hσ hnc 1, Fin.sum_univ_two, hW 0 1, hW 1 1]
    simp only [Fin.isValue, zero_ne_one, and_false, ↓reduceIte, one_ne_zero, false_and, and_self]
    rw [smul_add, smul_smul, smul_smul, mul_neg, neg_smul]
  · rw [gaussCurvature_eq_det_div hnc, Matrix.det_fin_two, hII00, hII11, hII_symm]; ring

private lemma unitNormalTangent_eq_smul_cross3_paramTangent_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (hasymp : IsAsymptoticParamAt σ p) :
    unitNormalTangent σ p 0 = (secondFundFormMat σ p 0 1 / areaElement σ p) •
        cross3 (paramTangent σ p 0) (unitNormal σ p) ∧
      unitNormalTangent σ p 1 = -(secondFundFormMat σ p 0 1 / areaElement σ p) •
        cross3 (paramTangent σ p 1) (unitNormal σ p) := by
  obtain ⟨hN0, hN1, _⟩ := weingarten_asymptotic_coeffs hσ hnc hasymp
  have hN : unitNormal σ p =
      (areaElement σ p)⁻¹ • cross3 (paramTangent σ p 0) (paramTangent σ p 1) := by
    rw [unitNormal_def, areaElement_eq_norm_normalCross, normalCross_eq_cross3]
  have hC0 : cross3 (paramTangent σ p 0) (unitNormal σ p) =
      (areaElement σ p)⁻¹ • (firstFundForm σ p 0 1 • paramTangent σ p 0 -
        firstFundForm σ p 0 0 • paramTangent σ p 1) := by
    rw [hN, cross3_smul_right, cross3_cross3_right]; rfl
  have hC1 : cross3 (paramTangent σ p 1) (unitNormal σ p) =
      (areaElement σ p)⁻¹ • (firstFundForm σ p 1 1 • paramTangent σ p 0 -
        firstFundForm σ p 0 1 • paramTangent σ p 1) := by
    rw [hN, cross3_smul_right, cross3_cross3_right, firstFundForm_apply, firstFundForm_apply,
      real_inner_comm (paramTangent σ p 1) (paramTangent σ p 0)]
  have hD : (firstFundForm σ p).det = areaElement σ p ^ 2 := (areaElement_sq σ p).symm
  have hA : areaElement σ p ≠ 0 := (areaElement_ne_zero_iff σ p).mpr hnc
  constructor
  · rw [hN0, hC0, smul_smul, hD]; congr 1; field_simp [hA]
  · rw [hN1, hC1, neg_smul, smul_smul, hD]
    have hvec : -(firstFundForm σ p 1 1 • paramTangent σ p 0) +
        firstFundForm σ p 0 1 • paramTangent σ p 1 =
        -(firstFundForm σ p 1 1 • paramTangent σ p 0 -
          firstFundForm σ p 0 1 • paramTangent σ p 1) := by
      rw [neg_sub, sub_eq_add_neg, add_comm]
    rw [hvec, smul_neg, ← neg_smul]; congr 1; field_simp [hA]

/-- Norm scaling of `unitNormalTangent σ p i` in asymptotic coordinates (where
`gaussCurvature σ p ≤ 0` automatically). -/
theorem norm_unitNormalTangent_of_isAsymptoticParamAt {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hasymp : IsAsymptoticParamAt σ p) (i : Fin 2) :
    ‖unitNormalTangent σ p i‖ = (-gaussCurvature σ p) ^ (1 / 2 : ℝ) * ‖paramTangent σ p i‖ := by
  obtain ⟨hN0, hN1⟩ := unitNormalTangent_eq_smul_cross3_paramTangent_unitNormal hσ hnc hasymp
  obtain ⟨_, _, hK_eq⟩ := weingarten_asymptotic_coeffs hσ hnc hasymp
  have hKpos : (-gaussCurvature σ p) ^ (1 / 2 : ℝ) =
      |secondFundFormMat σ p 0 1| / areaElement σ p := by
    rw [hK_eq, neg_div, neg_neg, ← areaElement_sq σ p, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (areaElement_nonneg σ p)]
  have hcn : ∀ j : Fin 2, ‖cross3 (paramTangent σ p j) (unitNormal σ p)‖ = ‖paramTangent σ p j‖ :=
    fun j ↦ by rw [norm_cross3_of_inner_eq_zero (inner_paramTangent_unitNormal σ p j),
      norm_unitNormal_of_ne_zero hnc, mul_one]
  fin_cases i
  · change ‖unitNormalTangent σ p 0‖ = (-gaussCurvature σ p) ^ (1 / 2 : ℝ) * ‖paramTangent σ p 0‖
    rw [hN0, norm_smul, hcn 0, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (areaElement_nonneg σ p), hKpos]
  · change ‖unitNormalTangent σ p 1‖ = (-gaussCurvature σ p) ^ (1 / 2 : ℝ) * ‖paramTangent σ p 1‖
    rw [hN1, norm_smul, hcn 1, Real.norm_eq_abs, abs_neg, abs_div,
      abs_of_nonneg (areaElement_nonneg σ p), hKpos]

/-- **Pairwise orthogonality and linear independence of `(∂_i σ, N_σ, ∂_i N_σ)`.** -/
theorem linearIndependent_asymptoticFrame {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0)
    (hasymp : IsAsymptoticParamAt σ p) (i : Fin 2) :
    inner ℝ (paramTangent σ p i) (unitNormal σ p) = 0 ∧
      inner ℝ (unitNormal σ p) (unitNormalTangent σ p i) = 0 ∧
      inner ℝ (paramTangent σ p i) (unitNormalTangent σ p i) = 0 ∧
      LinearIndependent ℝ ![paramTangent σ p i, unitNormal σ p, unitNormalTangent σ p i] := by
  have h01 : inner ℝ (paramTangent σ p i) (unitNormal σ p) = 0 :=
    inner_paramTangent_unitNormal σ p i
  have h12 : inner ℝ (unitNormal σ p) (unitNormalTangent σ p i) = 0 :=
    inner_unitNormal_unitNormalTangent hσ hnc i
  have h02 : inner ℝ (paramTangent σ p i) (unitNormalTangent σ p i) = 0 := by
    rw [inner_paramTangent_unitNormalTangent hσ hnc i i]
    fin_cases i
    · change -(secondFundFormMat σ p 0 0) = 0; rw [hasymp.1, neg_zero]
    · change -(secondFundFormMat σ p 1 1) = 0; rw [hasymp.2, neg_zero]
  have ht_ne : paramTangent σ p i ≠ 0 :=
    ((normalCross_ne_zero_iff_linearIndependent σ p).mp hnc).ne_zero i
  have hN_ne : unitNormal σ p ≠ 0 := fun h ↦ by
    have h1 := norm_unitNormal_of_ne_zero hnc; rw [h, norm_zero] at h1; norm_num at h1
  have hdN_ne : unitNormalTangent σ p i ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_unitNormalTangent_of_isAsymptoticParamAt hσ hnc hasymp i]
    exact mul_ne_zero (Real.rpow_pos_of_pos (neg_pos.mpr hK) _).ne' (norm_ne_zero_iff.mpr ht_ne)
  refine ⟨h01, h12, h02, ?_⟩
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : c 0 • paramTangent σ p i + c 1 • unitNormal σ p +
      c 2 • unitNormalTangent σ p i = 0 := by simpa [Fin.sum_univ_three] using hc
  have hkill0 : c 0 * ‖paramTangent σ p i‖ ^ 2 = 0 := by
    have h := congrArg (inner ℝ (paramTangent σ p i)) hsum
    rw [inner_zero_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, h01, h02, mul_zero, mul_zero,
      add_zero, add_zero, real_inner_self_eq_norm_sq] at h
    exact h
  have hkill1 : c 1 * ‖unitNormal σ p‖ ^ 2 = 0 := by
    have h := congrArg (inner ℝ (unitNormal σ p)) hsum
    rw [inner_zero_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (paramTangent σ p i) (unitNormal σ p), h01,
      h12, mul_zero, mul_zero, zero_add, add_zero, real_inner_self_eq_norm_sq] at h
    exact h
  have hkill2 : c 2 * ‖unitNormalTangent σ p i‖ ^ 2 = 0 := by
    have h := congrArg (inner ℝ (unitNormalTangent σ p i)) hsum
    rw [inner_zero_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (paramTangent σ p i) (unitNormalTangent σ p i),
      real_inner_comm (unitNormal σ p) (unitNormalTangent σ p i), h02, h12, mul_zero, mul_zero,
      zero_add, zero_add, real_inner_self_eq_norm_sq] at h
    exact h
  have hc0 := (mul_eq_zero.mp hkill0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht_ne))
  have hc1 := (mul_eq_zero.mp hkill1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hN_ne))
  have hc2 := (mul_eq_zero.mp hkill2).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hdN_ne))
  intro j; fin_cases j <;> [exact hc0; exact hc1; exact hc2]

private lemma cross3_unitNormalTangent_unitNormal_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (hasymp : IsAsymptoticParamAt σ p) :
    cross3 (unitNormalTangent σ p 0) (unitNormal σ p) =
        -(secondFundFormMat σ p 0 1 / areaElement σ p) • paramTangent σ p 0 ∧
      cross3 (unitNormalTangent σ p 1) (unitNormal σ p) =
        (secondFundFormMat σ p 0 1 / areaElement σ p) • paramTangent σ p 1 := by
  obtain ⟨hN0, hN1⟩ := unitNormalTangent_eq_smul_cross3_paramTangent_unitNormal hσ hnc hasymp
  have hdouble : ∀ j : Fin 2,
      cross3 (cross3 (paramTangent σ p j) (unitNormal σ p)) (unitNormal σ p) =
        -paramTangent σ p j :=
    fun j ↦ by rw [cross3_cross3_left, inner_paramTangent_unitNormal,
      inner_self_unitNormal_of_ne_zero hnc, zero_smul, one_smul, zero_sub]
  exact ⟨by rw [hN0, cross3_smul_left, hdouble 0, smul_neg, neg_smul],
    by rw [hN1, cross3_smul_left, hdouble 1, smul_neg, neg_smul, neg_neg]⟩

private lemma lelieuvre_ratio_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0)
    (hasymp : IsAsymptoticParamAt σ p) :
    |secondFundFormMat σ p 0 1| / areaElement σ p = (-gaussCurvature σ p) ^ (1 / 2 : ℝ) ∧
      (-gaussCurvature σ p) ^ (-(1 / 2 : ℝ)) * (-gaussCurvature σ p) ^ (1 / 2 : ℝ) = 1 := by
  obtain ⟨_, _, hK_eq⟩ := weingarten_asymptotic_coeffs hσ hnc hasymp
  have hKpos : (-gaussCurvature σ p) ^ (1 / 2 : ℝ) =
      |secondFundFormMat σ p 0 1| / areaElement σ p := by
    rw [hK_eq, neg_div, neg_neg, ← areaElement_sq σ p, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (areaElement_nonneg σ p)]
  refine ⟨hKpos.symm, by rw [← Real.rpow_add (neg_pos.mpr hK), neg_add_cancel, Real.rpow_zero]⟩

/-- **First unit-normal Lelieuvre equation (negative `II_{01}` orientation).** -/
theorem paramTangent_zero_eq_smul_cross3_unitNormalTangent {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0)
    (hasymp : IsNegOrientedAsymptoticParamAt σ p) :
    paramTangent σ p 0 =
      ((-gaussCurvature σ p) ^ (-(1 / 2 : ℝ))) •
        cross3 (unitNormalTangent σ p 0) (unitNormal σ p) := by
  obtain ⟨h0, _⟩ := cross3_unitNormalTangent_unitNormal_eq hσ hnc hasymp.1
  obtain ⟨hratio, hrpow⟩ := lelieuvre_ratio_eq hσ hnc hK hasymp.1
  rw [abs_of_neg hasymp.2] at hratio
  have h0' :
      -(secondFundFormMat σ p 0 1 / areaElement σ p) = (-gaussCurvature σ p) ^ (1 / 2 : ℝ) := by
    rw [← hratio, neg_div]
  rw [h0, neg_smul, ← neg_smul, h0', smul_smul, hrpow, one_smul]

/-- **Second unit-normal Lelieuvre equation (negative `II_{01}` orientation).** -/
theorem paramTangent_one_eq_neg_smul_cross3_unitNormalTangent {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0)
    (hasymp : IsNegOrientedAsymptoticParamAt σ p) :
    paramTangent σ p 1 =
      -((-gaussCurvature σ p) ^ (-(1 / 2 : ℝ))) •
        cross3 (unitNormalTangent σ p 1) (unitNormal σ p) := by
  obtain ⟨_, h1⟩ := cross3_unitNormalTangent_unitNormal_eq hσ hnc hasymp.1
  obtain ⟨hratio, hrpow⟩ := lelieuvre_ratio_eq hσ hnc hK hasymp.1
  rw [abs_of_neg hasymp.2] at hratio
  have h1' :
      secondFundFormMat σ p 0 1 / areaElement σ p = -(-gaussCurvature σ p) ^ (1 / 2 : ℝ) := by
    rw [← hratio, neg_div, neg_neg]
  rw [h1, h1', neg_smul, neg_smul, smul_neg, neg_neg, smul_smul, hrpow, one_smul]

/-- **Positive `II_{01}` orientation variant.** -/
theorem paramTangent_eq_cross3_unitNormalTangent_of_pos_offDiag {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0)
    (hasymp : IsAsymptoticParamAt σ p) (hpos : 0 < secondFundFormMat σ p 0 1) :
    paramTangent σ p 0 =
        -((-gaussCurvature σ p) ^ (-(1 / 2 : ℝ))) •
          cross3 (unitNormalTangent σ p 0) (unitNormal σ p) ∧
      paramTangent σ p 1 =
        ((-gaussCurvature σ p) ^ (-(1 / 2 : ℝ))) •
          cross3 (unitNormalTangent σ p 1) (unitNormal σ p) := by
  obtain ⟨h0, h1⟩ := cross3_unitNormalTangent_unitNormal_eq hσ hnc hasymp
  obtain ⟨hratio, hrpow⟩ := lelieuvre_ratio_eq hσ hnc hK hasymp
  rw [abs_of_pos hpos] at hratio
  constructor
  · rw [h0, hratio, neg_smul, neg_smul, smul_neg, neg_neg, smul_smul, hrpow, one_smul]
  · rw [h1, hratio, smul_smul, hrpow, one_smul]

private lemma contDiffAt_secondFundFormMat_entry {m : ℕ} {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ (m + 2 : ℕ) σ p) (hnc : normalCross σ p ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ m (fun q ↦ secondFundFormMat σ q i j) p := by
  have hσ_succ : ContDiffAt ℝ ((m + 1) + 1 : ℕ) σ p := by
    have : ((m + 2 : ℕ) : WithTop ℕ∞) = ((m + 1 + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
    exact this ▸ hσ
  have hm : (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ m
  have hN := (contDiffAt_unitNormal hσ_succ hnc).of_le hm
  have hsec : ContDiffAt ℝ m (fun q ↦ paramSecondDeriv σ q i j) p :=
    ((contDiffAt_paramTangent hσ_succ j).fderiv_right (m := (m : WithTop ℕ∞)) le_rfl).clm_apply
      contDiffAt_const
  exact hsec.inner ℝ hN

private lemma contDiffAt_gaussCurvature {m : ℕ} {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ (m + 2 : ℕ) σ p) (hnc : normalCross σ p ≠ 0) :
    ContDiffAt ℝ m (gaussCurvature σ) p := by
  have hσ_succ : ContDiffAt ℝ ((m + 1) + 1 : ℕ) σ p := by
    have : ((m + 2 : ℕ) : WithTop ℕ∞) = ((m + 1 + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
    exact this ▸ hσ
  have hm : (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ m
  have hentry : ∀ i j : Fin 2, ContDiffAt ℝ m (fun q ↦ firstFundForm σ q i j) p := fun i j ↦
    ((contDiffAt_paramTangent hσ_succ i).inner ℝ (contDiffAt_paramTangent hσ_succ j)).of_le hm
  have hdetI : ContDiffAt ℝ m (fun q ↦ (firstFundForm σ q).det) p := by
    have hfun : (fun q ↦ (firstFundForm σ q).det) =
        fun q ↦ firstFundForm σ q 0 0 * firstFundForm σ q 1 1 -
          firstFundForm σ q 0 1 * firstFundForm σ q 1 0 := funext fun q ↦ Matrix.det_fin_two _
    rw [hfun]; exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hdetII : ContDiffAt ℝ m (fun q ↦ (secondFundFormMat σ q).det) p := by
    have hfun : (fun q ↦ (secondFundFormMat σ q).det) =
        fun q ↦ secondFundFormMat σ q 0 0 * secondFundFormMat σ q 1 1 -
          secondFundFormMat σ q 0 1 * secondFundFormMat σ q 1 0 :=
      funext fun q ↦ Matrix.det_fin_two _
    rw [hfun]
    exact ((contDiffAt_secondFundFormMat_entry hσ hnc 0 0).mul
        (contDiffAt_secondFundFormMat_entry hσ hnc 1 1)).sub
      ((contDiffAt_secondFundFormMat_entry hσ hnc 0 1).mul
        (contDiffAt_secondFundFormMat_entry hσ hnc 1 0))
  have hev : (fun q ↦ (secondFundFormMat σ q).det / (firstFundForm σ q).det) =ᶠ[𝓝 p]
      gaussCurvature σ := by
    filter_upwards [(contDiffAt_normalCross hσ_succ).continuousAt.eventually_ne hnc] with q hq
    exact (gaussCurvature_eq_det_div hq).symm
  exact (hdetII.div hdetI
    ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero).congr_of_eventuallyEq hev.symm

private lemma contDiffAt_lelieuvreNormal {m : ℕ} {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ (m + 2 : ℕ) σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0) :
    ContDiffAt ℝ m (lelieuvreNormal σ) p := by
  have hσ_succ : ContDiffAt ℝ ((m + 1) + 1 : ℕ) σ p := by
    have : ((m + 2 : ℕ) : WithTop ℕ∞) = ((m + 1 + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
    exact this ▸ hσ
  have hm : (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ m
  have hN := (contDiffAt_unitNormal hσ_succ hnc).of_le hm
  have hpow0 : ContDiffAt ℝ (m : WithTop ℕ∞) (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ)))
      (-gaussCurvature σ p) := Real.contDiffAt_rpow_const_of_ne (neg_pos.mpr hK).ne'
  have hpow : ContDiffAt ℝ m (fun q ↦ (-gaussCurvature σ q) ^ (-(1 / 4 : ℝ))) p := by
    change ContDiffAt ℝ m ((fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) ∘ fun q ↦ -gaussCurvature σ q) p
    exact hpow0.comp p (contDiffAt_gaussCurvature hσ hnc).neg
  exact hpow.smul hN

private lemma cross3_fderiv_lelieuvreNormal_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0)
    (i : Fin 2) :
    cross3 (fderiv ℝ (lelieuvreNormal σ) p (EuclideanSpace.single i 1)) (lelieuvreNormal σ p) =
      ((-gaussCurvature σ p) ^ (-(1 / 2 : ℝ))) •
        cross3 (unitNormalTangent σ p i) (unitNormal σ p) := by
  let ρ : ℝ² → ℝ := fun q ↦ (-gaussCurvature σ q) ^ (-(1 / 4 : ℝ))
  have hρ_c1 : ContDiffAt ℝ 1 ρ p := by
    have hpow0 : ContDiffAt ℝ 1 (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) (-gaussCurvature σ p) :=
      Real.contDiffAt_rpow_const_of_ne (neg_pos.mpr hK).ne'
    change ContDiffAt ℝ 1 ((fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) ∘ fun q ↦ -gaussCurvature σ q) p
    exact hpow0.comp p (contDiffAt_gaussCurvature (m := 1) hσ hnc).neg
  have hρ_diff : DifferentiableAt ℝ ρ p := hρ_c1.differentiableAt one_ne_zero
  have hN_diff := (contDiffAt_unitNormal (m := 1) (hσ.of_le (by norm_num)) hnc).differentiableAt
    one_ne_zero
  have hfderiv : fderiv ℝ (lelieuvreNormal σ) p (EuclideanSpace.single i 1) =
      (fderiv ℝ ρ p (EuclideanSpace.single i 1)) • unitNormal σ p +
        ρ p • unitNormalTangent σ p i := by
    have hder := hρ_diff.hasFDerivAt.fun_smul hN_diff.hasFDerivAt
    change fderiv ℝ (fun q ↦ ρ q • unitNormal σ q) p (EuclideanSpace.single i 1) = _
    rw [hder.fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.smulRight_apply, unitNormalTangent_def]
    rw [add_comm]
  rw [hfderiv, lelieuvreNormal_def, cross3_add_left, cross3_smul_left, cross3_smul_right,
    cross3_self, smul_zero, smul_zero, zero_add, cross3_smul_left, cross3_smul_right, smul_smul]
  congr 1; change ρ p * ρ p = (-gaussCurvature σ p) ^ (-(1 / 2 : ℝ))
  rw [← Real.rpow_add (neg_pos.mpr hK)]; norm_num

/-- **Non-constant negative curvature Lelieuvre equation (first coordinate).** -/
theorem paramTangent_zero_eq_cross3_fderiv_lelieuvreNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0)
    (hasymp : IsNegOrientedAsymptoticParamAt σ p) :
    paramTangent σ p 0 =
      cross3 (fderiv ℝ (lelieuvreNormal σ) p (EuclideanSpace.single 0 1))
        (lelieuvreNormal σ p) := by
  rw [cross3_fderiv_lelieuvreNormal_eq hσ hnc hK 0]
  exact paramTangent_zero_eq_smul_cross3_unitNormalTangent (hσ.of_le (by norm_num)) hnc hK hasymp

/-- **Non-constant negative curvature Lelieuvre equation (second coordinate).** -/
theorem paramTangent_one_eq_neg_cross3_fderiv_lelieuvreNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0)
    (hasymp : IsNegOrientedAsymptoticParamAt σ p) :
    paramTangent σ p 1 =
      -cross3 (fderiv ℝ (lelieuvreNormal σ) p (EuclideanSpace.single 1 1))
        (lelieuvreNormal σ p) := by
  rw [cross3_fderiv_lelieuvreNormal_eq hσ hnc hK 1]
  have h := paramTangent_one_eq_neg_smul_cross3_unitNormalTangent
    (hσ.of_le (by norm_num)) hnc hK hasymp
  rwa [neg_smul] at h

/-- **Positive `II_{01}` orientation variant of the Lelieuvre equations.** -/
theorem paramTangent_eq_cross3_fderiv_lelieuvreNormal_of_pos_offDiag {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0)
    (hasymp : IsAsymptoticParamAt σ p) (hpos : 0 < secondFundFormMat σ p 0 1) :
    paramTangent σ p 0 =
        -cross3 (fderiv ℝ (lelieuvreNormal σ) p (EuclideanSpace.single 0 1)) (lelieuvreNormal σ p) ∧
      paramTangent σ p 1 =
        cross3 (fderiv ℝ (lelieuvreNormal σ) p (EuclideanSpace.single 1 1))
          (lelieuvreNormal σ p) := by
  rw [cross3_fderiv_lelieuvreNormal_eq hσ hnc hK 0, cross3_fderiv_lelieuvreNormal_eq hσ hnc hK 1]
  have h := paramTangent_eq_cross3_unitNormalTangent_of_pos_offDiag
    (hσ.of_le (by norm_num)) hnc hK hasymp hpos
  rwa [neg_smul] at h

private lemma cross3_lelieuvre_compatibility_core
    {ν σ : ℝ² → ℝ³} {p : ℝ²} {ε : ℝ} (hε : ε ≠ 0)
    (hσ : ContDiffAt ℝ 2 σ p) (hν : ContDiffAt ℝ 2 ν p)
    (h0 : (fun q ↦ paramTangent σ q 0) =ᶠ[𝓝 p]
      fun q ↦ ε • cross3 (fderiv ℝ ν q (EuclideanSpace.single 0 1)) (ν q))
    (h1 : (fun q ↦ paramTangent σ q 1) =ᶠ[𝓝 p]
      fun q ↦ (-ε) • cross3 (fderiv ℝ ν q (EuclideanSpace.single 1 1)) (ν q)) :
    cross3 (ν p)
      (fderiv ℝ (fun q ↦ fderiv ℝ ν q (EuclideanSpace.single 1 1)) p
        (EuclideanSpace.single 0 1)) = 0 := by
  let dν : Fin 2 → ℝ² → ℝ³ := fun i q ↦ fderiv ℝ ν q (EuclideanSpace.single i 1)
  have hdν_diff : ∀ i : Fin 2, DifferentiableAt ℝ (dν i) p := fun i ↦
    ((hν.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  let e0 : ℝ² := EuclideanSpace.single 0 1; let e1 : ℝ² := EuclideanSpace.single 1 1
  let γ0 : ℝ → ℝ² := fun t ↦ p + t • e0; let γ1 : ℝ → ℝ² := fun t ↦ p + t • e1
  have hγ0 : HasDerivAt γ0 e0 0 := by
    simpa [γ0] using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add p
  have hγ1 : HasDerivAt γ1 e1 0 := by
    simpa [γ1] using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add p
  have hderiv_cross : ∀ i j : Fin 2,
      HasDerivAt (fun t : ℝ ↦ cross3 (dν i (p + t • EuclideanSpace.single j (1 : ℝ)))
          (ν (p + t • EuclideanSpace.single j (1 : ℝ))))
        (cross3 (fderiv ℝ (dν i) p (EuclideanSpace.single j (1 : ℝ))) (ν p) +
          cross3 (dν i p) (dν j p)) 0 :=
    fun i j ↦ by
      let ej : ℝ² := EuclideanSpace.single j (1 : ℝ); let γ : ℝ → ℝ² := fun t ↦ p + t • ej
      have hγ' : HasDerivAt γ ej 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add p
      have hd1 : HasDerivAt (fun t : ℝ ↦ dν i (γ t)) (fderiv ℝ (dν i) p ej) 0 :=
        (hdν_diff i).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ' (by simp [γ])
      have hd2 : HasDerivAt (fun t : ℝ ↦ ν (γ t)) (dν j p) 0 :=
        (hν.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ' (by simp [γ])
      simpa only [γ, zero_smul, add_zero] using hasDerivAt_cross3 hd1 hd2
  have h_tan0 : HasDerivAt (fun t : ℝ ↦ paramTangent σ (γ1 t) 0) (paramSecondDeriv σ p 1 0) 0 := by
    have hd := ((contDiffAt_paramTangent (m := 1) hσ 0).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ1 (by simp [γ1])
    have heq : (fderiv ℝ (fun q ↦ paramTangent σ q 0) p) e1 = paramSecondDeriv σ p 1 0 := by
      simp [paramSecondDeriv_def, e1]
    exact heq ▸ hd
  have h_tan1 : HasDerivAt (fun t : ℝ ↦ paramTangent σ (γ0 t) 1) (paramSecondDeriv σ p 0 1) 0 := by
    have hd := ((contDiffAt_paramTangent (m := 1) hσ 1).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ0 (by simp [γ0])
    have heq : (fderiv ℝ (fun q ↦ paramTangent σ q 1) p) e0 = paramSecondDeriv σ p 0 1 := by
      simp [paramSecondDeriv_def, e0]
    exact heq ▸ hd
  have hev0 : (fun t : ℝ ↦ paramTangent σ (γ1 t) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ ε • cross3 (dν 0 (γ1 t)) (ν (γ1 t)) := by
    have ht1 : Filter.Tendsto γ1 (𝓝 (0 : ℝ)) (𝓝 p) := by
      simpa [γ1] using hγ1.continuousAt.tendsto
    exact (ht1.eventually h0).mono fun _ h ↦ h
  have hev1 : (fun t : ℝ ↦ paramTangent σ (γ0 t) 1) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (-ε) • cross3 (dν 1 (γ0 t)) (ν (γ0 t)) := by
    have ht0 : Filter.Tendsto γ0 (𝓝 (0 : ℝ)) (𝓝 p) := by
      simpa [γ0] using hγ0.continuousAt.tendsto
    exact (ht0.eventually h1).mono fun _ h ↦ h
  have h_eq10 : paramSecondDeriv σ p 1 0 =
      ε • (cross3 (fderiv ℝ (dν 0) p e1) (ν p) + cross3 (dν 0 p) (dν 1 p)) :=
    h_tan0.unique (((hderiv_cross 0 1).const_smul ε).congr_of_eventuallyEq hev0)
  have h_eq01 : paramSecondDeriv σ p 0 1 =
      (-ε) • (cross3 (fderiv ℝ (dν 1) p e0) (ν p) + cross3 (dν 1 p) (dν 0 p)) :=
    h_tan1.unique (((hderiv_cross 1 0).const_smul (-ε)).congr_of_eventuallyEq hev1)
  have hcomm_ν : fderiv ℝ (dν 0) p e1 = fderiv ℝ (dν 1) p e0 := by
    have hL : ∀ u : Fin 2, fderiv ℝ (dν u) p =
        (fderiv ℝ (fderiv ℝ ν) p).flip (EuclideanSpace.single u 1) := fun u ↦
      (hν.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single u 1)).fderiv
    rw [hL 0, hL 1]
    exact ((hν.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq _ _).symm
  have hsub :
      ε • (cross3 (fderiv ℝ (dν 0) p e1) (ν p) + cross3 (dν 0 p) (dν 1 p)) -
        (-ε) • (cross3 (fderiv ℝ (dν 1) p e0) (ν p) + cross3 (dν 1 p) (dν 0 p)) = 0 := by
    rw [← h_eq10, ← h_eq01, paramSecondDeriv_comm hσ 1 0, sub_self]
  rw [hcomm_ν, cross3_anticomm (dν 1 p) (dν 0 p), neg_smul, sub_neg_eq_add] at hsub
  have hclean : (2 * ε) • cross3 (fderiv ℝ (dν 1) p e0) (ν p) = 0 := by
    have hsimp : ε • (cross3 (fderiv ℝ (dν 1) p e0) (ν p) + cross3 (dν 0 p) (dν 1 p)) +
        ε • (cross3 (fderiv ℝ (dν 1) p e0) (ν p) + -cross3 (dν 0 p) (dν 1 p)) =
        (2 * ε) • cross3 (fderiv ℝ (dν 1) p e0) (ν p) := by
      simp only [smul_add, smul_neg]
      rw [show (2 * ε) • cross3 (fderiv ℝ (dν 1) p e0) (ν p) =
          ε • cross3 (fderiv ℝ (dν 1) p e0) (ν p) + ε • cross3 (fderiv ℝ (dν 1) p e0) (ν p) by
        rw [← add_smul]; ring_nf]; abel
    rwa [hsimp] at hsub
  rw [cross3_anticomm, (smul_eq_zero.mp hclean).resolve_left (mul_ne_zero two_ne_zero hε), neg_zero]

/-- **Lelieuvre mixed-partial compatibility equation** `ν_L(p) × ∂₀ ∂₁ ν_L(p) = 0`. -/
theorem cross3_lelieuvreNormal_mixedPartial_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 4 σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0)
    (hasymp : ∀ᶠ q in 𝓝 p, IsAsymptoticParamAt σ q) :
    cross3 (lelieuvreNormal σ p)
      (fderiv ℝ (fun q ↦ fderiv ℝ (lelieuvreNormal σ) q (EuclideanSpace.single 1 1)) p
        (EuclideanSpace.single 0 1)) = 0 := by
  have hσ3_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 3 σ q :=
    (hσ.eventually (by norm_num)).mono fun _ hq ↦ hq.of_le (by norm_num)
  have hnc_ev : ∀ᶠ q in 𝓝 p, normalCross σ q ≠ 0 :=
    (contDiffAt_normalCross (m := 3) hσ).continuousAt.eventually_ne hnc
  have hK_ev : ∀ᶠ q in 𝓝 p, gaussCurvature σ q < 0 :=
    (contDiffAt_gaussCurvature (m := 2) hσ hnc).continuousAt.eventually (Iio_mem_nhds hK)
  have hII01_cont : ContinuousAt (fun q ↦ secondFundFormMat σ q 0 1) p :=
    (contDiffAt_secondFundFormMat_entry (m := 2) hσ hnc 0 1).continuousAt
  have hII01_ne : secondFundFormMat σ p 0 1 ≠ 0 := fun h0 ↦ by
    have hdet := det_secondFundFormMat_neg_of_gaussCurvature_neg hnc hK
    have hsymm := (secondFundFormMat_isSymm (hσ.of_le (by norm_num))).apply 0 1
    rw [Matrix.det_fin_two, hasymp.self_of_nhds.1, hsymm, h0] at hdet; norm_num at hdet
  have hν : ContDiffAt ℝ 2 (lelieuvreNormal σ) p := contDiffAt_lelieuvreNormal (m := 2) hσ hnc hK
  rcases lt_or_gt_of_ne hII01_ne with hneg | hpos
  · have hII_ev : ∀ᶠ q in 𝓝 p, secondFundFormMat σ q 0 1 < 0 :=
      hII01_cont.eventually (Iio_mem_nhds hneg)
    refine cross3_lelieuvre_compatibility_core one_ne_zero (hσ.of_le (by norm_num)) hν ?_ ?_
    · filter_upwards [hσ3_ev, hnc_ev, hK_ev, hasymp, hII_ev] with q hq3 hqnc hqK hqa hqneg
      rw [one_smul]
      exact paramTangent_zero_eq_cross3_fderiv_lelieuvreNormal (hq3.of_le (by norm_num)) hqnc hqK
        ⟨hqa, hqneg⟩
    · filter_upwards [hσ3_ev, hnc_ev, hK_ev, hasymp, hII_ev] with q hq3 hqnc hqK hqa hqneg
      rw [neg_smul, one_smul]
      exact paramTangent_one_eq_neg_cross3_fderiv_lelieuvreNormal (hq3.of_le (by norm_num)) hqnc hqK
        ⟨hqa, hqneg⟩
  · have hII_ev : ∀ᶠ q in 𝓝 p, 0 < secondFundFormMat σ q 0 1 :=
      hII01_cont.eventually (Ioi_mem_nhds hpos)
    refine cross3_lelieuvre_compatibility_core (neg_ne_zero.mpr one_ne_zero)
      (hσ.of_le (by norm_num)) hν ?_ ?_
    · filter_upwards [hσ3_ev, hnc_ev, hK_ev, hasymp, hII_ev] with q hq3 hqnc hqK hqa hqpos
      rw [neg_smul, one_smul]
      exact (paramTangent_eq_cross3_fderiv_lelieuvreNormal_of_pos_offDiag
        (hq3.of_le (by norm_num)) hqnc hqK hqa hqpos).1
    · filter_upwards [hσ3_ev, hnc_ev, hK_ev, hasymp, hII_ev] with q hq3 hqnc hqK hqa hqpos
      rw [neg_neg, one_smul]
      exact (paramTangent_eq_cross3_fderiv_lelieuvreNormal_of_pos_offDiag
        (hq3.of_le (by norm_num)) hqnc hqK hqa hqpos).2

/-- Symmetric mixed-partial compatibility equation `ν_L(p) × ∂₁ ∂₀ ν_L(p) = 0`. -/
theorem cross3_lelieuvreNormal_mixedPartial_swap_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 4 σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p < 0)
    (hasymp : ∀ᶠ q in 𝓝 p, IsAsymptoticParamAt σ q) :
    cross3 (lelieuvreNormal σ p)
      (fderiv ℝ (fun q ↦ fderiv ℝ (lelieuvreNormal σ) q (EuclideanSpace.single 0 1)) p
        (EuclideanSpace.single 1 1)) = 0 := by
  have hν : ContDiffAt ℝ 2 (lelieuvreNormal σ) p := contDiffAt_lelieuvreNormal (m := 2) hσ hnc hK
  have hL0 : fderiv ℝ (fun q ↦ fderiv ℝ (lelieuvreNormal σ) q (EuclideanSpace.single 0 1)) p
      (EuclideanSpace.single 1 1) =
      fderiv ℝ (fderiv ℝ (lelieuvreNormal σ)) p (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 0 1) := by
    rw [(hν.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 0 1)).fderiv]; rfl
  have hL1 : fderiv ℝ (fun q ↦ fderiv ℝ (lelieuvreNormal σ) q (EuclideanSpace.single 1 1)) p
      (EuclideanSpace.single 0 1) =
      fderiv ℝ (fderiv ℝ (lelieuvreNormal σ)) p (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) := by
    rw [(hν.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 1 1)).fderiv]; rfl
  rw [hL0, (hν.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq, ← hL1]
  exact cross3_lelieuvreNormal_mixedPartial_eq_zero hσ hnc hK hasymp

/-- **Pseudospherical (`K ≡ -1`) specialization of Lelieuvre's tangent formulas.** -/
theorem paramTangent_zero_eq_cross3_unitNormalTangent_of_gaussCurvature_eq_neg_one
    {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hK : gaussCurvature σ p = -1) (hasymp : IsNegOrientedAsymptoticParamAt σ p) :
    paramTangent σ p 0 = cross3 (unitNormalTangent σ p 0) (unitNormal σ p) ∧
      paramTangent σ p 1 = -cross3 (unitNormalTangent σ p 1) (unitNormal σ p) := by
  have hKlt : gaussCurvature σ p < 0 := by linarith
  have h0 := paramTangent_zero_eq_smul_cross3_unitNormalTangent hσ hnc hKlt hasymp
  have h1 := paramTangent_one_eq_neg_smul_cross3_unitNormalTangent hσ hnc hKlt hasymp
  rw [hK] at h0 h1; norm_num at h0 h1; exact ⟨h0, h1⟩

/-- **Pseudospherical (`K ≡ -1`) mixed-partial compatibility equation** `N(p) × ∂₀ ∂₁ N(p) = 0`. -/
theorem cross3_unitNormal_mixedPartial_eq_zero_of_gaussCurvature_eq_neg_one
    {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0)
    (hK : gaussCurvature σ =ᶠ[𝓝 p] fun _ ↦ -1)
    (hasymp : ∀ᶠ q in 𝓝 p, IsAsymptoticParamAt σ q) :
    cross3 (unitNormal σ p)
      (fderiv ℝ (fun q ↦ fderiv ℝ (unitNormal σ) q (EuclideanSpace.single 1 1)) p
        (EuclideanSpace.single 0 1)) = 0 := by
  have hσ2_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 σ q :=
    (hσ.eventually (by norm_num)).mono fun _ hq ↦ hq.of_le (by norm_num)
  have hnc_ev : ∀ᶠ q in 𝓝 p, normalCross σ q ≠ 0 :=
    (contDiffAt_normalCross (m := 2) hσ).continuousAt.eventually_ne hnc
  have hII01_cont : ContinuousAt (fun q ↦ secondFundFormMat σ q 0 1) p :=
    (contDiffAt_secondFundFormMat_entry (m := 1) hσ hnc 0 1).continuousAt
  have hKlt : gaussCurvature σ p < 0 := by linarith [hK.self_of_nhds]
  have hII01_ne : secondFundFormMat σ p 0 1 ≠ 0 := fun h0 ↦ by
    have hdet := det_secondFundFormMat_neg_of_gaussCurvature_neg hnc hKlt
    have hsymm := (secondFundFormMat_isSymm (hσ.of_le (by norm_num))).apply 0 1
    rw [Matrix.det_fin_two, hasymp.self_of_nhds.1, hsymm, h0] at hdet; norm_num at hdet
  have hN : ContDiffAt ℝ 2 (unitNormal σ) p := contDiffAt_unitNormal (m := 2) hσ hnc
  rcases lt_or_gt_of_ne hII01_ne with hneg | hpos
  · have hII_ev : ∀ᶠ q in 𝓝 p, secondFundFormMat σ q 0 1 < 0 :=
      hII01_cont.eventually (Iio_mem_nhds hneg)
    refine cross3_lelieuvre_compatibility_core one_ne_zero (hσ.of_le (by norm_num)) hN ?_ ?_
    · filter_upwards [hσ2_ev, hnc_ev, hK, hasymp, hII_ev] with q hq2 hqnc hqK hqa hqneg
      rw [one_smul]
      exact (paramTangent_zero_eq_cross3_unitNormalTangent_of_gaussCurvature_eq_neg_one
        (hq2.of_le (by norm_num)) hqnc hqK ⟨hqa, hqneg⟩).1
    · filter_upwards [hσ2_ev, hnc_ev, hK, hasymp, hII_ev] with q hq2 hqnc hqK hqa hqneg
      rw [neg_smul, one_smul]
      exact (paramTangent_zero_eq_cross3_unitNormalTangent_of_gaussCurvature_eq_neg_one
        (hq2.of_le (by norm_num)) hqnc hqK ⟨hqa, hqneg⟩).2
  · have hII_ev : ∀ᶠ q in 𝓝 p, 0 < secondFundFormMat σ q 0 1 :=
      hII01_cont.eventually (Ioi_mem_nhds hpos)
    refine cross3_lelieuvre_compatibility_core (neg_ne_zero.mpr one_ne_zero)
      (hσ.of_le (by norm_num)) hN ?_ ?_
    · filter_upwards [hσ2_ev, hnc_ev, hK, hasymp, hII_ev] with q hq2 hqnc hqK hqa hqpos
      have ht := (paramTangent_eq_cross3_unitNormalTangent_of_pos_offDiag
        (hq2.of_le (by norm_num)) hqnc (by linarith) hqa hqpos).1
      rw [hqK] at ht; norm_num at ht; simpa [unitNormalTangent_def] using ht
    · filter_upwards [hσ2_ev, hnc_ev, hK, hasymp, hII_ev] with q hq2 hqnc hqK hqa hqpos
      have ht := (paramTangent_eq_cross3_unitNormalTangent_of_pos_offDiag
        (hq2.of_le (by norm_num)) hqnc (by linarith) hqa hqpos).2
      rw [hqK] at ht; norm_num at ht; simpa [unitNormalTangent_def] using ht

end HyperbolicAndLelieuvre

/-! ### Concrete hyperbolic paraboloid witnesses -/

section Witnesses

/-- Hyperbolic paraboloid `σ_+(u, v) = (u, v, u * v)` in asymptotic coordinates. -/
def hyperbolicParaboloidPos (p : ℝ²) : ℝ³ := toLp 2 ![p 0, p 1, p 0 * p 1]

/-- Defining formula for `ParametricSurface.hyperbolicParaboloidPos`. -/
theorem hyperbolicParaboloidPos_def (p : ℝ²) :
    hyperbolicParaboloidPos p = toLp 2 ![p 0, p 1, p 0 * p 1] := rfl

/-- Negatively oriented hyperbolic paraboloid `σ_-(u, v) = (u, v, -(u * v))` in asymptotic
coordinates. -/
def hyperbolicParaboloidNeg (p : ℝ²) : ℝ³ := toLp 2 ![p 0, p 1, -(p 0 * p 1)]

/-- Defining formula for `ParametricSurface.hyperbolicParaboloidNeg`. -/
theorem hyperbolicParaboloidNeg_def (p : ℝ²) :
    hyperbolicParaboloidNeg p = toLp 2 ![p 0, p 1, -(p 0 * p 1)] := rfl

private lemma hyperbolicParaboloid_eq_sum (s : ℝ) :
    (fun p : ℝ² ↦ (toLp 2 ![p 0, p 1, s * (p 0 * p 1)] : ℝ³)) = fun p ↦
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 p •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 p •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (s * (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 p *
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 p)) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  funext p; ext k; fin_cases k <;> simp

private lemma contDiff_hyperbolicParaboloid (s : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ² ↦ (toLp 2 ![p 0, p 1, s * (p 0 * p 1)] : ℝ³)) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  rw [hyperbolicParaboloid_eq_sum]
  exact ((P0.contDiff.smul contDiff_const).add (P1.contDiff.smul contDiff_const)).add
    ((contDiff_const.mul (P0.contDiff.mul P1.contDiff)).smul contDiff_const)

/-- `hyperbolicParaboloidPos` is `C^∞` everywhere. -/
theorem contDiff_hyperbolicParaboloidPos : ContDiff ℝ ∞ hyperbolicParaboloidPos := by
  have hfun : hyperbolicParaboloidPos =
      fun p : ℝ² ↦ (toLp 2 ![p 0, p 1, (1 : ℝ) * (p 0 * p 1)] : ℝ³) := by
    funext p; simp [hyperbolicParaboloidPos_def]
  rw [hfun]; exact contDiff_hyperbolicParaboloid 1

/-- `hyperbolicParaboloidNeg` is `C^∞` everywhere. -/
theorem contDiff_hyperbolicParaboloidNeg : ContDiff ℝ ∞ hyperbolicParaboloidNeg := by
  have hfun : hyperbolicParaboloidNeg =
      fun p : ℝ² ↦ (toLp 2 ![p 0, p 1, (-1 : ℝ) * (p 0 * p 1)] : ℝ³) := by
    funext p; simp [hyperbolicParaboloidNeg_def]
  rw [hfun]; exact contDiff_hyperbolicParaboloid (-1)

private lemma paramTangent_hyperbolicParaboloid (s : ℝ) (q : ℝ²) (i : Fin 2) :
    paramTangent (fun p : ℝ² ↦ (toLp 2 ![p 0, p 1, s * (p 0 * p 1)] : ℝ³)) q i =
      if i = 0 then
        EuclideanSpace.single (0 : Fin 3) 1 + (s * q 1) • EuclideanSpace.single (2 : Fin 3) 1
      else
        EuclideanSpace.single (1 : Fin 3) 1 + (s * q 0) • EuclideanSpace.single (2 : Fin 3) 1 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hprod : HasFDerivAt (fun p ↦ s * (P0 p * P1 p)) ((s * q 1) • P0 + (s * q 0) • P1) q := by
    convert ((P0.hasFDerivAt (x := q)).mul (P1.hasFDerivAt (x := q))).const_mul s using 1
    ext v; simp [P0, P1]; ring
  have hfd := ((P0.hasFDerivAt (x := q)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fun_add
      ((P1.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) |>.fun_add
      (hprod.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  rw [paramTangent_def, hyperbolicParaboloid_eq_sum s, hfd.fderiv]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [P0, P1]

private lemma paramSecondDeriv_hyperbolicParaboloid (s : ℝ) (q : ℝ²) (i j : Fin 2) :
    paramSecondDeriv (fun p : ℝ² ↦ (toLp 2 ![p 0, p 1, s * (p 0 * p 1)] : ℝ³)) q i j =
      if i = j then 0 else s • EuclideanSpace.single (2 : Fin 3) 1 := by
  rw [paramSecondDeriv_def]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  fin_cases j <;> dsimp
  · have hfun : (fun r ↦ paramTangent
        (fun p : ℝ² ↦ (toLp 2 ![p 0, p 1, s * (p 0 * p 1)] : ℝ³)) r 0) =
        fun r ↦ e0 + (s * P1 r) • e2 := by
      funext r; simp [paramTangent_hyperbolicParaboloid, e0, e2, P1]
    have hd : HasFDerivAt (fun r ↦ e0 + (s * P1 r) • e2) ((s • P1).smulRight e2) q := by
      simpa using (hasFDerivAt_const e0 q).fun_add
        (((P1.hasFDerivAt (x := q)).const_mul s).smul_const e2)
    rw [hfun, hd.fderiv]; fin_cases i <;> simp [P1, e2]
  · have hfun : (fun r ↦ paramTangent
        (fun p : ℝ² ↦ (toLp 2 ![p 0, p 1, s * (p 0 * p 1)] : ℝ³)) r 1) =
        fun r ↦ e1 + (s * P0 r) • e2 := by
      funext r; simp [paramTangent_hyperbolicParaboloid, e1, e2, P0]
    have hd : HasFDerivAt (fun r ↦ e1 + (s * P0 r) • e2) ((s • P0).smulRight e2) q := by
      simpa using (hasFDerivAt_const e1 q).fun_add
        (((P0.hasFDerivAt (x := q)).const_mul s).smul_const e2)
    rw [hfun, hd.fderiv]; fin_cases i <;> simp [P0, e2]

private lemma normalCross_hyperbolicParaboloid (s : ℝ) (p : ℝ²) :
    normalCross (fun q : ℝ² ↦ (toLp 2 ![q 0, q 1, s * (q 0 * q 1)] : ℝ³)) p =
      toLp 2 ![-(s * p 1), -(s * p 0), 1] := by
  rw [normalCross_def, paramTangent_hyperbolicParaboloid, paramTangent_hyperbolicParaboloid]
  ext k; fin_cases k <;> simp [cross_apply]

private lemma gaussCurvature_hyperbolicParaboloid (s : ℝ) (hs : s ^ 2 = 1) (p : ℝ²) :
    let σ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0, q 1, s * (q 0 * q 1)]
    normalCross σ p ≠ 0 ∧ secondFundFormMat σ p 0 0 = 0 ∧ secondFundFormMat σ p 1 1 = 0 ∧
      secondFundFormMat σ p 0 1 = s / √(1 + (p 0) ^ 2 + (p 1) ^ 2) ∧
      gaussCurvature σ p = -(1 + (p 0) ^ 2 + (p 1) ^ 2) ^ (-2 : ℤ) := by
  intro σ
  have hnc : normalCross σ p ≠ 0 := by
    rw [normalCross_hyperbolicParaboloid]
    intro h; have h2 := congrArg (fun x : ℝ³ ↦ x 2) h; simp at h2
  have hnorm_sq : ‖normalCross σ p‖ ^ 2 = 1 + (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [normalCross_hyperbolicParaboloid, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination ((p 0) ^ 2 + (p 1) ^ 2) * hs
  have hnorm : ‖normalCross σ p‖ = √(1 + (p 0) ^ 2 + (p 1) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  have hII00 : secondFundFormMat σ p 0 0 = 0 := by
    simp [σ, secondFundFormMat_apply, paramSecondDeriv_hyperbolicParaboloid]
  have hII11 : secondFundFormMat σ p 1 1 = 0 := by
    simp [σ, secondFundFormMat_apply, paramSecondDeriv_hyperbolicParaboloid]
  have hII01 : secondFundFormMat σ p 0 1 = s / √(1 + (p 0) ^ 2 + (p 1) ^ 2) := by
    rw [secondFundFormMat_apply, paramSecondDeriv_hyperbolicParaboloid, unitNormal_def, hnorm,
      normalCross_hyperbolicParaboloid]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, real_inner_smul_left,
      real_inner_smul_right, EuclideanSpace.single]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    simp [div_eq_inv_mul]
  have hII10 : secondFundFormMat σ p 1 0 = secondFundFormMat σ p 0 1 :=
    (secondFundFormMat_isSymm
      ((contDiff_hyperbolicParaboloid s).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt).apply 0 1
  have hK : gaussCurvature σ p = -(1 + (p 0) ^ 2 + (p 1) ^ 2) ^ (-2 : ℤ) := by
    rw [gaussCurvature_eq_det_div hnc, firstFundForm_det_eq_norm_sq_normalCross, hnorm_sq,
      Matrix.det_fin_two, hII00, hII11, hII10, hII01]
    have hpos : 0 < 1 + (p 0) ^ 2 + (p 1) ^ 2 := by positivity
    rw [zero_mul, zero_sub, div_mul_div_comm, Real.mul_self_sqrt hpos.le,
      ← pow_two, hs, _root_.zpow_neg, zpow_two]
    field_simp [hpos.ne']
  exact ⟨hnc, hII00, hII11, hII01, hK⟩

/-- `hyperbolicParaboloidPos` is regular everywhere. -/
theorem normalCross_hyperbolicParaboloidPos_ne_zero (p : ℝ²) :
    normalCross hyperbolicParaboloidPos p ≠ 0 := by
  have hfun : hyperbolicParaboloidPos =
      fun q : ℝ² ↦ (toLp 2 ![q 0, q 1, (1 : ℝ) * (q 0 * q 1)] : ℝ³) := by
    funext q; simp [hyperbolicParaboloidPos_def]
  rw [hfun]; exact (gaussCurvature_hyperbolicParaboloid 1 (by norm_num) p).1

/-- `hyperbolicParaboloidNeg` is regular everywhere. -/
theorem normalCross_hyperbolicParaboloidNeg_ne_zero (p : ℝ²) :
    normalCross hyperbolicParaboloidNeg p ≠ 0 := by
  have hfun : hyperbolicParaboloidNeg =
      fun q : ℝ² ↦ (toLp 2 ![q 0, q 1, (-1 : ℝ) * (q 0 * q 1)] : ℝ³) := by
    funext q; simp [hyperbolicParaboloidNeg_def]
  rw [hfun]; exact (gaussCurvature_hyperbolicParaboloid (-1) (by norm_num) p).1

/-- Explicit Gaussian curvature `-(1 + u² + v²)⁻² < 0` and asymptotic properties of
`hyperbolicParaboloidPos`. -/
theorem gaussCurvature_hyperbolicParaboloidPos (p : ℝ²) :
    gaussCurvature hyperbolicParaboloidPos p = -(1 + (p 0) ^ 2 + (p 1) ^ 2) ^ (-2 : ℤ) ∧
      gaussCurvature hyperbolicParaboloidPos p < 0 ∧
      IsAsymptoticParamAt hyperbolicParaboloidPos p ∧
      0 < secondFundFormMat hyperbolicParaboloidPos p 0 1 := by
  have hfun : hyperbolicParaboloidPos =
      fun q : ℝ² ↦ (toLp 2 ![q 0, q 1, (1 : ℝ) * (q 0 * q 1)] : ℝ³) := by
    funext q; simp [hyperbolicParaboloidPos_def]
  rw [hfun]
  obtain ⟨_, h00, h11, h01, hK⟩ := gaussCurvature_hyperbolicParaboloid 1 (by norm_num) p
  have hpos : 0 < 1 + (p 0) ^ 2 + (p 1) ^ 2 := by positivity
  exact ⟨hK, by rw [hK, neg_lt_zero]; positivity, ⟨h00, h11⟩, by rw [h01]; positivity⟩

/-- Explicit Gaussian curvature `-(1 + u² + v²)⁻² < 0` and negative asymptotic orientation of
`hyperbolicParaboloidNeg`. -/
theorem gaussCurvature_hyperbolicParaboloidNeg (p : ℝ²) :
    gaussCurvature hyperbolicParaboloidNeg p = -(1 + (p 0) ^ 2 + (p 1) ^ 2) ^ (-2 : ℤ) ∧
      gaussCurvature hyperbolicParaboloidNeg p < 0 ∧
      IsNegOrientedAsymptoticParamAt hyperbolicParaboloidNeg p := by
  have hfun : hyperbolicParaboloidNeg =
      fun q : ℝ² ↦ (toLp 2 ![q 0, q 1, (-1 : ℝ) * (q 0 * q 1)] : ℝ³) := by
    funext q; simp [hyperbolicParaboloidNeg_def]
  rw [hfun]
  obtain ⟨_, h00, h11, h01, hK⟩ := gaussCurvature_hyperbolicParaboloid (-1) (by norm_num) p
  have hpos : 0 < 1 + (p 0) ^ 2 + (p 1) ^ 2 := by positivity
  refine ⟨hK, by rw [hK, neg_lt_zero]; positivity, ?_⟩
  rw [isNegOrientedAsymptoticParamAt_iff]
  exact ⟨h00, h11, by rw [h01, neg_div, neg_lt_zero]; positivity⟩

/-- Non-constant curvature witness: `K(0) = -1 ≠ -1 / 4 = K(1, 0)`. -/
theorem gaussCurvature_hyperbolicParaboloidNeg_nonconst :
    gaussCurvature hyperbolicParaboloidNeg 0 = -1 ∧
      gaussCurvature hyperbolicParaboloidNeg !₂[1, 0] = -(1 / 4 : ℝ) ∧
      gaussCurvature hyperbolicParaboloidNeg 0 ≠
        gaussCurvature hyperbolicParaboloidNeg !₂[1, 0] := by
  have h0 := (gaussCurvature_hyperbolicParaboloidNeg 0).1
  have h1 := (gaussCurvature_hyperbolicParaboloidNeg !₂[1, 0]).1
  norm_num at h0 h1
  exact ⟨h0, h1, by rw [h0, h1]; norm_num⟩

/-- `hyperbolicParaboloidNeg` satisfies the positive-sign Lelieuvre equations and mixed-partial
compatibility everywhere, whereas `hyperbolicParaboloidPos` satisfies the opposite-sign Lelieuvre
equations everywhere. -/
theorem lelieuvre_witnesses_signs (p : ℝ²) :
    paramTangent hyperbolicParaboloidNeg p 0 =
        cross3 (fderiv ℝ (lelieuvreNormal hyperbolicParaboloidNeg) p (EuclideanSpace.single 0 1))
          (lelieuvreNormal hyperbolicParaboloidNeg p) ∧
      paramTangent hyperbolicParaboloidNeg p 1 =
        -cross3 (fderiv ℝ (lelieuvreNormal hyperbolicParaboloidNeg) p (EuclideanSpace.single 1 1))
          (lelieuvreNormal hyperbolicParaboloidNeg p) ∧
      cross3 (lelieuvreNormal hyperbolicParaboloidNeg p)
        (fderiv ℝ (fun q ↦ fderiv ℝ (lelieuvreNormal hyperbolicParaboloidNeg) q
          (EuclideanSpace.single 1 1)) p (EuclideanSpace.single 0 1)) = 0 ∧
      paramTangent hyperbolicParaboloidPos p 0 =
        -cross3 (fderiv ℝ (lelieuvreNormal hyperbolicParaboloidPos) p (EuclideanSpace.single 0 1))
          (lelieuvreNormal hyperbolicParaboloidPos p) ∧
      paramTangent hyperbolicParaboloidPos p 1 =
        cross3 (fderiv ℝ (lelieuvreNormal hyperbolicParaboloidPos) p (EuclideanSpace.single 1 1))
          (lelieuvreNormal hyperbolicParaboloidPos p) := by
  have hNeg := gaussCurvature_hyperbolicParaboloidNeg p
  have hPos := gaussCurvature_hyperbolicParaboloidPos p
  have hNeg_c4 : ContDiffAt ℝ 4 hyperbolicParaboloidNeg p :=
    (contDiff_hyperbolicParaboloidNeg.of_le (by norm_num)).contDiffAt
  have hNeg_c3 : ContDiffAt ℝ 3 hyperbolicParaboloidNeg p := hNeg_c4.of_le (by norm_num)
  have hPos_c3 : ContDiffAt ℝ 3 hyperbolicParaboloidPos p :=
    (contDiff_hyperbolicParaboloidPos.of_le (by norm_num)).contDiffAt
  have hasymp_ev : ∀ᶠ q in 𝓝 p, IsAsymptoticParamAt hyperbolicParaboloidNeg q :=
    Filter.Eventually.of_forall fun q ↦ (gaussCurvature_hyperbolicParaboloidNeg q).2.2.1
  have hpos_eqs := paramTangent_eq_cross3_fderiv_lelieuvreNormal_of_pos_offDiag hPos_c3
    (normalCross_hyperbolicParaboloidPos_ne_zero p) hPos.2.1 hPos.2.2.1 hPos.2.2.2
  exact ⟨paramTangent_zero_eq_cross3_fderiv_lelieuvreNormal hNeg_c3
      (normalCross_hyperbolicParaboloidNeg_ne_zero p) hNeg.2.1 hNeg.2.2,
    paramTangent_one_eq_neg_cross3_fderiv_lelieuvreNormal hNeg_c3
      (normalCross_hyperbolicParaboloidNeg_ne_zero p) hNeg.2.1 hNeg.2.2,
    cross3_lelieuvreNormal_mixedPartial_eq_zero hNeg_c4
      (normalCross_hyperbolicParaboloidNeg_ne_zero p) hNeg.2.1 hasymp_ev,
    hpos_eqs.1, hpos_eqs.2⟩

/-- **Non-orthonormality witness.** At `p₀ = !₂[1, 0]`, `‖unitNormalTangent σ p₀ 0‖ = 1 / 2 ≠ 1`
for `hyperbolicParaboloidNeg`, demonstrating that the asymptotic frame `(∂₀σ, N_σ, ∂₀N_σ)` is
orthogonal and linearly independent rather than orthonormal. -/
theorem norm_unitNormalTangent_hyperbolicParaboloidNeg_one_zero_ne_one :
    ‖unitNormalTangent hyperbolicParaboloidNeg !₂[1, 0] 0‖ = 1 / 2 ∧
      ‖unitNormalTangent hyperbolicParaboloidNeg !₂[1, 0] 0‖ ≠ 1 := by
  let p0 : ℝ² := !₂[1, 0]
  have hσ2 : ContDiffAt ℝ 2 hyperbolicParaboloidNeg p0 :=
    (contDiff_hyperbolicParaboloidNeg.of_le (by norm_num)).contDiffAt
  have hNeg := gaussCurvature_hyperbolicParaboloidNeg p0
  have hnorm := norm_unitNormalTangent_of_isAsymptoticParamAt hσ2
    (normalCross_hyperbolicParaboloidNeg_ne_zero p0) hNeg.2.2.1 0
  have htan_norm : ‖paramTangent hyperbolicParaboloidNeg p0 0‖ = 1 := by
    have hfun : hyperbolicParaboloidNeg =
        fun q : ℝ² ↦ (toLp 2 ![q 0, q 1, (-1 : ℝ) * (q 0 * q 1)] : ℝ³) := by
      funext q; simp [hyperbolicParaboloidNeg_def]
    rw [hfun, paramTangent_hyperbolicParaboloid]; simp [p0]
  have hKval : -gaussCurvature hyperbolicParaboloidNeg p0 = 1 / 4 := by
    rw [hNeg.1]; norm_num [p0]
  have hval : ‖unitNormalTangent hyperbolicParaboloidNeg p0 0‖ = 1 / 2 := by
    rw [hnorm, htan_norm, mul_one, hKval, ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hval, by rw [hval]; norm_num⟩

end Witnesses

end ParametricSurface

end
