module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic

/-!
# Scalar Mean Curvature, Invariance, and Prescribed Mean Curvature Surfaces

This module develops the scalar mean curvature `ParametricSurface.meanCurvature` of a parametrized
surface $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$, its transformation laws under ambient
translations, nonzero homotheties, cross-product-preserving linear isometries, vertical-axis
rotations, general `C²` reparametrizations, and orientation reversal, together with the prescribed
and axially symmetric mean curvature predicates and canonical separating witnesses.

## Main declarations

- `ParametricSurface.meanCurvature`, `ParametricSurface.meanCurvature_def`,
  `ParametricSurface.meanCurvature_of_normalCross_eq_zero`,
  `ParametricSurface.meanCurvature_eq_half_inner_meanCurvatureVector`,
  `ParametricSurface.meanCurvature_eq_div`, `ParametricSurface.meanCurvature_eq_div_symm`.
- Ambient invariance & vertical rotations: `paramTangent_add_const`, `paramSecondDeriv_add_const`,
  `normalCross_add_const`, `unitNormal_add_const`, `firstFundForm_add_const`,
  `secondFundFormMat_add_const`, `meanCurvature_add_const`, `paramTangent_const_smul`,
  `paramSecondDeriv_const_smul`, `normalCross_const_smul`, `unitNormal_const_smul`,
  `firstFundForm_const_smul`, `secondFundFormMat_const_smul`, `meanCurvature_const_smul`,
  `paramTangent_comp_isometry`, `normalCross_comp_isometry`, `unitNormal_comp_isometry`,
  `firstFundForm_comp_isometry`, `secondFundFormMat_comp_isometry`, `meanCurvature_comp_isometry`,
  `rotationZ`, `rotationZ_preserves_cross`, `unitNormal_comp_rotationZ_two`,
  `meanCurvature_comp_rotationZ`.
- Reparametrizations & orientation reversal: `normalCross_comp`, `unitNormal_comp_of_det_pos`,
  `unitNormal_comp_of_det_neg`, `firstFundForm_comp`, `secondFundFormMat_comp_of_det_pos`,
  `secondFundFormMat_comp_of_det_neg`, `meanCurvature_comp_of_det_pos`,
  `meanCurvature_comp_of_det_neg`, `normalCross_comp_negSnd`, `unitNormal_comp_negSnd`,
  `meanCurvature_comp_negSnd`.
- Prescribed & axially symmetric mean curvature: `HasPrescribedMeanCurvatureOn`,
  `HasAxiSymmMeanCurvatureOn`, `HasAxiSymmMeanCurvatureOn.add_const`,
  `HasAxiSymmMeanCurvatureOn.comp_rotationZ`, `HasAxiSymmMeanCurvatureOn.comp_reparam`.
- Witnesses: `meanCurvature_plane`, `hasAxiSymmMeanCurvatureOn_plane_zero`,
  `not_hasAxiSymmMeanCurvatureOn_plane_one`, `unitNormal_verticalCylinder`,
  `meanCurvature_verticalCylinder`, `hasAxiSymmMeanCurvatureOn_verticalCylinder`,
  `not_hasAxiSymmMeanCurvatureOn_verticalCylinder_zero`, `meanCurvature_saddle_zero`.
-/

@[expose] public section

open Function Matrix Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Scalar mean curvature and classical coordinate formulas -/

section ScalarMeanCurvature

/-- The **scalar mean curvature** `H(p) = -(1 / 2) * tr (W(p))` of a parametrized surface
`σ : ℝ² → ℝ³` at `p`, equal to the arithmetic mean `(k₁ + k₂) / 2` of the principal curvatures
relative to `unitNormal σ p`. When `normalCross σ p = 0`, it vanishes by convention. -/
def meanCurvature (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  -(1 / 2 : ℝ) * (weingartenMatrix σ p).trace

/-- Defining formula for `ParametricSurface.meanCurvature`. -/
theorem meanCurvature_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    meanCurvature σ p = -(1 / 2 : ℝ) * (weingartenMatrix σ p).trace := rfl

/-- When `normalCross σ p = 0`, `ParametricSurface.meanCurvature σ p` vanishes by convention. -/
@[simp]
theorem meanCurvature_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) :
    meanCurvature σ p = 0 := by
  simp [meanCurvature_def, weingartenMatrix_of_normalCross_eq_zero h]

/-- **TauCeti mean curvature vector bridge.** At any `C²` point of `σ`, the scalar mean curvature
equals half the normal component of `TauCeti.meanCurvatureVector σ p`. -/
theorem meanCurvature_eq_half_inner_meanCurvatureVector {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    meanCurvature σ p =
      (1 / 2 : ℝ) * inner ℝ (unitNormal σ p) (TauCeti.meanCurvatureVector σ p) := by
  rw [meanCurvature_def, ← neg_trace_weingartenMatrix_eq_inner_meanCurvatureVector hσ]; ring

/-- **Classical coordinate quotient formula for scalar mean curvature.** At any regular point
(`normalCross σ p ≠ 0`), letting `I = firstFundForm σ p` and `II = secondFundFormMat σ p`, one has
`H = (e G - (f₀₁ + f₁₀) F + g E) / (2 (E G - F²))`. -/
theorem meanCurvature_eq_div {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    let I := firstFundForm σ p
    let II := secondFundFormMat σ p
    meanCurvature σ p =
      (II 0 0 * I 1 1 - (II 0 1 + II 1 0) * I 0 1 + II 1 1 * I 0 0) /
        (2 * (I 0 0 * I 1 1 - I 0 1 ^ 2)) := by
  intro I II
  have hI_symm : I 1 0 = I 0 1 := (firstFundForm_isSymm σ p).apply 0 1
  have hdet_eq : I.det = I 0 0 * I 1 1 - I 0 1 ^ 2 := by rw [Matrix.det_fin_two, hI_symm]; ring
  have hdet_ne : I.det ≠ 0 := ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero
  have hinv_eq : I⁻¹ = I.det⁻¹ • I.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have htrace : (I⁻¹ * II).trace =
      I.det⁻¹ * (II 0 0 * I 1 1 - (II 0 1 + II 1 0) * I 0 1 + II 1 1 * I 0 0) := by
    rw [hinv_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two,
      Matrix.adjugate_fin_two]
    congr 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hI_symm]
    ring
  rw [meanCurvature_def, weingartenMatrix_def, Matrix.neg_mul, Matrix.trace_neg]
  change -(1 / 2 : ℝ) * -((I⁻¹ * II).trace) = _
  rw [htrace, ← hdet_eq]
  field_simp [hdet_ne]

/-- **Symmetric classical coordinate quotient formula for scalar mean curvature.** At any `C²`
regular point of `σ`, letting `I = firstFundForm σ p` and `II = secondFundFormMat σ p`, one has
`H = (e G - 2 f F + g E) / (2 (E G - F²))`. -/
theorem meanCurvature_eq_div_symm {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    let I := firstFundForm σ p
    let II := secondFundFormMat σ p
    meanCurvature σ p =
      (II 0 0 * I 1 1 - 2 * II 0 1 * I 0 1 + II 1 1 * I 0 0) /
        (2 * (I 0 0 * I 1 1 - I 0 1 ^ 2)) := by
  intro I II
  have hII_symm : II 1 0 = II 0 1 := (secondFundFormMat_isSymm hσ).apply 0 1
  rw [meanCurvature_eq_div hnc]
  change (II 0 0 * I 1 1 - (II 0 1 + II 1 0) * I 0 1 + II 1 1 * I 0 0) /
    (2 * (I 0 0 * I 1 1 - I 0 1 ^ 2)) = _
  rw [hII_symm]; ring

end ScalarMeanCurvature

/-! ### Ambient translations, homotheties, linear isometries, and vertical rotations -/

section AmbientTransformations

private lemma fderiv_const_smul_of_ne_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {c : ℝ} (hc : c ≠ 0) :
    fderiv ℝ (fun y ↦ c • f y) x = c • fderiv ℝ f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact fderiv_const_smul hf c
  · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c • f y) x := fun h ↦
      hf ((show f = fun y ↦ c⁻¹ • (c • f y) by funext y; simp [inv_smul_smul₀ hc]) ▸
        h.const_smul c⁻¹)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf, smul_zero]

private lemma fderiv_comp_linearIsometryEquiv {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (Q : F ≃ₗᵢ[ℝ] G) (f : E → F) (x : E) :
    fderiv ℝ (Q ∘ f) x = Q.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (Q.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  · have hQf : ¬ DifferentiableAt ℝ (Q ∘ f) x := fun h ↦
      hf ((show f = Q.symm ∘ (Q ∘ f) by funext y; simp) ▸
        Q.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp x h)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hQf,
      ContinuousLinearMap.comp_zero]

private lemma matrix_inv_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ) :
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

/-- Ambient translation preserves coordinate tangent vectors. -/
@[simp]
theorem paramTangent_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) (i : Fin 2) :
    paramTangent (fun q ↦ σ q + c) p i = paramTangent σ p i := by
  rw [paramTangent_def, paramTangent_def, fderiv_add_const]

/-- Ambient translation preserves second coordinate partial derivatives. -/
@[simp]
theorem paramSecondDeriv_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) (i j : Fin 2) :
    paramSecondDeriv (fun q ↦ σ q + c) p i j = paramSecondDeriv σ p i j := by
  rw [paramSecondDeriv_def, paramSecondDeriv_def]; simp_rw [paramTangent_add_const]

/-- Ambient translation preserves the cross-product normal vector. -/
@[simp]
theorem normalCross_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    normalCross (fun q ↦ σ q + c) p = normalCross σ p := by
  rw [normalCross_def, normalCross_def, paramTangent_add_const, paramTangent_add_const]

/-- Ambient translation preserves the unit normal vector. -/
@[simp]
theorem unitNormal_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    unitNormal (fun q ↦ σ q + c) p = unitNormal σ p := by
  rw [unitNormal_def, unitNormal_def, normalCross_add_const]

/-- Ambient translation preserves the first fundamental form. -/
@[simp]
theorem firstFundForm_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    firstFundForm (fun q ↦ σ q + c) p = firstFundForm σ p := by
  ext i j
  rw [firstFundForm_apply, firstFundForm_apply, paramTangent_add_const, paramTangent_add_const]

/-- Ambient translation preserves the second fundamental form matrix. -/
@[simp]
theorem secondFundFormMat_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    secondFundFormMat (fun q ↦ σ q + c) p = secondFundFormMat σ p := by
  ext i j
  rw [secondFundFormMat_apply, secondFundFormMat_apply, paramSecondDeriv_add_const,
    unitNormal_add_const]

/-- Ambient translation preserves the scalar mean curvature. -/
@[simp]
theorem meanCurvature_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    meanCurvature (fun q ↦ σ q + c) p = meanCurvature σ p := by
  rw [meanCurvature_def, meanCurvature_def, weingartenMatrix_def, weingartenMatrix_def,
    firstFundForm_add_const, secondFundFormMat_add_const]

/-- Nonzero ambient homothety scales coordinate tangent vectors by `c`. -/
theorem paramTangent_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    paramTangent (fun q ↦ c • σ q) p i = c • paramTangent σ p i := by
  rw [paramTangent_def, paramTangent_def, fderiv_const_smul_of_ne_zero hc, smul_apply]

/-- Nonzero ambient homothety scales second coordinate partial derivatives by `c`. -/
theorem paramSecondDeriv_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    paramSecondDeriv (fun q ↦ c • σ q) p i j = c • paramSecondDeriv σ p i j := by
  rw [paramSecondDeriv_def, paramSecondDeriv_def]
  simp_rw [paramTangent_const_smul hc]
  rw [fderiv_const_smul_of_ne_zero hc, smul_apply]

/-- Nonzero ambient homothety scales the cross-product normal by `c ^ 2`. -/
theorem normalCross_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    normalCross (fun q ↦ c • σ q) p = c ^ 2 • normalCross σ p := by
  rw [normalCross_def, normalCross_def, paramTangent_const_smul hc, paramTangent_const_smul hc]
  ext k; fin_cases k <;> simp [cross_apply] <;> ring

/-- Nonzero ambient homothety preserves the unit normal vector. -/
theorem unitNormal_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    unitNormal (fun q ↦ c • σ q) p = unitNormal σ p := by
  rw [unitNormal_def, unitNormal_def, normalCross_const_smul hc, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg c), mul_inv, smul_smul, mul_assoc, mul_comm (‖normalCross σ p‖⁻¹),
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_mul]

/-- Nonzero ambient homothety scales the first fundamental form by `c ^ 2`. -/
theorem firstFundForm_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    firstFundForm (fun q ↦ c • σ q) p = c ^ 2 • firstFundForm σ p := by
  ext i j
  rw [firstFundForm_apply, Matrix.smul_apply, firstFundForm_apply, paramTangent_const_smul hc,
    paramTangent_const_smul hc, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]; ring

/-- Nonzero ambient homothety scales the second fundamental form matrix by `c`. -/
theorem secondFundFormMat_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    secondFundFormMat (fun q ↦ c • σ q) p = c • secondFundFormMat σ p := by
  ext i j
  rw [secondFundFormMat_apply, Matrix.smul_apply, secondFundFormMat_apply,
    paramSecondDeriv_const_smul hc, unitNormal_const_smul hc, real_inner_smul_left, smul_eq_mul]

/-- Nonzero ambient homothety scales scalar mean curvature by `c⁻¹`. -/
theorem meanCurvature_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    meanCurvature (fun q ↦ c • σ q) p = c⁻¹ * meanCurvature σ p := by
  rw [meanCurvature_def, meanCurvature_def, weingartenMatrix_def, weingartenMatrix_def,
    firstFundForm_const_smul hc, secondFundFormMat_const_smul hc,
    matrix_inv_smul (pow_ne_zero 2 hc), ← neg_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul, Matrix.neg_mul, Matrix.trace_neg]
  field_simp [hc]

/-- Post-composition by a linear isometry equivalence `Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³` pushes forward coordinate
tangent vectors by `Q`. -/
theorem paramTangent_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    paramTangent (Q ∘ σ) p i = Q (paramTangent σ p i) := by
  rw [paramTangent_def, paramTangent_def, fderiv_comp_linearIsometryEquiv]; rfl

/-- Post-composition by a linear isometry equivalence `Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³` pushes forward second
coordinate partial derivatives by `Q`. -/
theorem paramSecondDeriv_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (σ : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    paramSecondDeriv (Q ∘ σ) p i j = Q (paramSecondDeriv σ p i j) := by
  rw [paramSecondDeriv_def, paramSecondDeriv_def]
  have hfun : (fun q ↦ paramTangent (Q ∘ σ) q j) = Q ∘ fun q ↦ paramTangent σ q j := by
    funext q; exact paramTangent_comp_isometry Q σ q j
  rw [hfun, fderiv_comp_linearIsometryEquiv]; rfl

/-- Post-composition by a cross-product-preserving linear isometry `Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³` pushes
forward `normalCross` by `Q`. -/
theorem normalCross_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (σ : ℝ² → ℝ³) (p : ℝ²) :
    normalCross (Q ∘ σ) p = Q (normalCross σ p) := by
  rw [normalCross_def, normalCross_def, paramTangent_comp_isometry, paramTangent_comp_isometry, hQ]

/-- Post-composition by a cross-product-preserving linear isometry `Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³` pushes
forward `unitNormal` by `Q`. -/
theorem unitNormal_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (σ : ℝ² → ℝ³) (p : ℝ²) :
    unitNormal (Q ∘ σ) p = Q (unitNormal σ p) := by
  rw [unitNormal_def, unitNormal_def, normalCross_comp_isometry Q hQ, Q.norm_map, map_smul]

/-- Post-composition by any linear isometry equivalence `Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³` preserves the first
fundamental form. -/
theorem firstFundForm_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (σ : ℝ² → ℝ³) (p : ℝ²) :
    firstFundForm (Q ∘ σ) p = firstFundForm σ p := by
  ext i j
  rw [firstFundForm_apply, firstFundForm_apply, paramTangent_comp_isometry,
    paramTangent_comp_isometry, Q.inner_map_map]

/-- Post-composition by a cross-product-preserving linear isometry `Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³` preserves
the second fundamental form matrix. -/
theorem secondFundFormMat_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (σ : ℝ² → ℝ³) (p : ℝ²) :
    secondFundFormMat (Q ∘ σ) p = secondFundFormMat σ p := by
  ext i j
  rw [secondFundFormMat_apply, secondFundFormMat_apply, paramSecondDeriv_comp_isometry,
    unitNormal_comp_isometry Q hQ, Q.inner_map_map]

/-- **Isometry invariance of scalar mean curvature.** Post-composition by a
cross-product-preserving linear isometry `Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³` preserves `meanCurvature`. -/
theorem meanCurvature_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (σ : ℝ² → ℝ³) (p : ℝ²) :
    meanCurvature (Q ∘ σ) p = meanCurvature σ p := by
  rw [meanCurvature_def, meanCurvature_def, weingartenMatrix_def, weingartenMatrix_def,
    firstFundForm_comp_isometry, secondFundFormMat_comp_isometry Q hQ]

/-- Rotation by angle `θ` around the vertical (`e₂`) axis in `ℝ³`, acting as
`(x₀, x₁, x₂) ↦ (x₀ cos θ - x₁ sin θ, x₀ sin θ + x₁ cos θ, x₂)`. -/
def rotationZ (θ : ℝ) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun x :=
    toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
  invFun x :=
    toLp 2 ![Real.cos θ * x 0 + Real.sin θ * x 1, -Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
  left_inv x := by
    ext k; fin_cases k
    · dsimp; linear_combination x 0 * Real.cos_sq_add_sin_sq θ
    · dsimp; linear_combination x 1 * Real.cos_sq_add_sin_sq θ
    · rfl
  right_inv x := by
    ext k; fin_cases k
    · dsimp; linear_combination x 0 * Real.cos_sq_add_sin_sq θ
    · dsimp; linear_combination x 1 * Real.cos_sq_add_sin_sq θ
    · rfl
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c x := by ext k; fin_cases k <;> simp <;> ring
  norm_map' x := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
      (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 + x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    nlinarith [Real.cos_sq_add_sin_sq θ]

@[simp, grind =]
theorem rotationZ_apply_zero (θ : ℝ) (x : ℝ³) :
    rotationZ θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := rfl

@[simp, grind =]
theorem rotationZ_apply_one (θ : ℝ) (x : ℝ³) :
    rotationZ θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := rfl

@[simp, grind =]
theorem rotationZ_apply_two (θ : ℝ) (x : ℝ³) : rotationZ θ x 2 = x 2 := rfl

@[simp]
theorem rotationZ_symm (θ : ℝ) : (rotationZ θ).symm = rotationZ (-θ) := by
  ext x k; fin_cases k
  · simp [rotationZ, Real.cos_neg, Real.sin_neg, sub_neg_eq_add]; rfl
  · simp [rotationZ, Real.cos_neg, Real.sin_neg]; rfl
  · rfl

@[simp]
theorem rotationZ_zero : rotationZ 0 = LinearIsometryEquiv.refl ℝ ℝ³ := by
  ext x k; fin_cases k <;> simp

theorem rotationZ_trans (θ₁ θ₂ : ℝ) :
    (rotationZ θ₁).trans (rotationZ θ₂) = rotationZ (θ₁ + θ₂) := by
  ext x k; fin_cases k <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Rotation around the vertical axis preserves the cross product in `ℝ³`. -/
theorem rotationZ_preserves_cross (θ : ℝ) (u v : ℝ³) :
    toLp 2 (ofLp (rotationZ θ u) ⨯₃ ofLp (rotationZ θ v)) =
      rotationZ θ (toLp 2 (ofLp u ⨯₃ ofLp v)) := by
  ext k; fin_cases k
  · simp [cross_apply]; ring
  · simp [cross_apply]; ring
  · simp [cross_apply]
    linear_combination (u 0 * v 1 - u 1 * v 0) * Real.cos_sq_add_sin_sq θ

/-- Vertical-axis rotation preserves the vertical component `(unitNormal _ _) 2` of the unit
normal. -/
theorem unitNormal_comp_rotationZ_two (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    unitNormal (rotationZ θ ∘ σ) p 2 = unitNormal σ p 2 := by
  rw [unitNormal_comp_isometry (rotationZ θ) (rotationZ_preserves_cross θ), rotationZ_apply_two]

/-- Vertical-axis rotation preserves scalar mean curvature. -/
theorem meanCurvature_comp_rotationZ (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    meanCurvature (rotationZ θ ∘ σ) p = meanCurvature σ p :=
  meanCurvature_comp_isometry (rotationZ θ) (rotationZ_preserves_cross θ) σ p

end AmbientTransformations

/-! ### Smooth reparametrizations and orientation reversal -/

section Reparametrization

private lemma paramTangent_comp {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : DifferentiableAt ℝ σ (φ p)) (hφ : DifferentiableAt ℝ φ p) (j : Fin 2) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let J := LinearMap.toMatrix b b (fderiv ℝ φ p)
    paramTangent (σ ∘ φ) p j = ∑ k : Fin 2, J k j • paramTangent σ (φ p) k := by
  intro b J
  rw [paramTangent_def, fderiv_comp p hσ hφ, ContinuousLinearMap.comp_apply,
    fderiv_eq_sum_paramTangent]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [J, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

/-- **Cross-product normal under smooth reparametrization.** If `φ : ℝ² → ℝ²` is differentiable at
`p` with Jacobian matrix `J` and `σ` is differentiable at `φ p`, then
`normalCross (σ ∘ φ) p = J.det • normalCross σ (φ p)`. -/
theorem normalCross_comp {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : DifferentiableAt ℝ σ (φ p)) (hφ : DifferentiableAt ℝ φ p) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let J := LinearMap.toMatrix b b (fderiv ℝ φ p)
    normalCross (σ ∘ φ) p = J.det • normalCross σ (φ p) := by
  intro b J
  have h0 : paramTangent (σ ∘ φ) p 0 =
      J 0 0 • paramTangent σ (φ p) 0 + J 1 0 • paramTangent σ (φ p) 1 := by
    simpa [Fin.sum_univ_two] using paramTangent_comp hσ hφ 0
  have h1 : paramTangent (σ ∘ φ) p 1 =
      J 0 1 • paramTangent σ (φ p) 0 + J 1 1 • paramTangent σ (φ p) 1 := by
    simpa [Fin.sum_univ_two] using paramTangent_comp hσ hφ 1
  rw [normalCross_def, normalCross_def, h0, h1, Matrix.det_fin_two]
  ext k; fin_cases k <;> simp [cross_apply] <;> ring

/-- Under an orientation-preserving reparametrization (`0 < J.det`), the unit normal is
preserved. -/
theorem unitNormal_comp_of_det_pos {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : DifferentiableAt ℝ σ (φ p)) (hφ : DifferentiableAt ℝ φ p)
    (hdet : 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det) :
    unitNormal (σ ∘ φ) p = unitNormal σ (φ p) := by
  rw [unitNormal_def, unitNormal_def, normalCross_comp hσ hφ, norm_smul, Real.norm_eq_abs,
    abs_of_pos hdet, mul_inv, smul_smul, mul_assoc, mul_comm (‖normalCross σ (φ p)‖⁻¹),
    ← mul_assoc, inv_mul_cancel₀ hdet.ne', one_mul]

/-- Under an orientation-reversing reparametrization (`J.det < 0`), the unit normal is negated. -/
theorem unitNormal_comp_of_det_neg {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : DifferentiableAt ℝ σ (φ p)) (hφ : DifferentiableAt ℝ φ p)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det < 0) :
    unitNormal (σ ∘ φ) p = -unitNormal σ (φ p) := by
  rw [unitNormal_def, unitNormal_def, normalCross_comp hσ hφ, norm_smul, Real.norm_eq_abs,
    abs_of_neg hdet, mul_inv, inv_neg, neg_mul, neg_smul, smul_smul, mul_assoc,
    mul_comm (‖normalCross σ (φ p)‖⁻¹), ← mul_assoc, inv_mul_cancel₀ hdet.ne, one_mul]

/-- **First fundamental form under smooth reparametrization.** `I_{σ ∘ φ}(p) = Jᵀ I_σ(φ p) J`. -/
theorem firstFundForm_comp {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : DifferentiableAt ℝ σ (φ p)) (hφ : DifferentiableAt ℝ φ p) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let J := LinearMap.toMatrix b b (fderiv ℝ φ p)
    firstFundForm (σ ∘ φ) p = Jᵀ * firstFundForm σ (φ p) * J := by
  intro b J
  ext i j
  rw [firstFundForm_apply, paramTangent_comp hσ hφ i, paramTangent_comp hσ hφ j]
  dsimp only [J, b]
  simp only [Fin.sum_univ_two, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, firstFundForm_apply]
  ring

private lemma paramSecondDeriv_comp {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p) (i j : Fin 2) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let J := LinearMap.toMatrix b b (fderiv ℝ φ p)
    paramSecondDeriv (σ ∘ φ) p i j =
      (∑ k : Fin 2, ∑ l : Fin 2, (J k i * J l j) • paramSecondDeriv σ (φ p) k l) +
        fderiv ℝ σ (φ p)
          (fderiv ℝ (fderiv ℝ φ) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  intro b J
  have hσ_ev : ∀ᶠ y in 𝓝 (φ p), DifferentiableAt ℝ σ y :=
    (hσ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hφ_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ φ q :=
    (hφ.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hev : (fun q ↦ paramTangent (σ ∘ φ) q j) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ σ (φ q) (fderiv ℝ φ q (EuclideanSpace.single j 1)) := by
    filter_upwards [hφ.continuousAt.eventually hσ_ev, hφ_ev] with q hσq hφq
    rw [paramTangent_def, fderiv_comp q hσq hφq, ContinuousLinearMap.comp_apply]
  have hF : HasFDerivAt (fun q ↦ fderiv ℝ σ (φ q))
      ((fderiv ℝ (fderiv ℝ σ) (φ p)).comp (fderiv ℝ φ p)) p :=
    ((hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp p
      (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hg := hφ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  rw [paramSecondDeriv_def, ((hF.clm_apply hg).congr_of_eventuallyEq hev).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]
  congr 1
  have hrepr : ∀ m : Fin 2, fderiv ℝ φ p (EuclideanSpace.single m 1) =
      ∑ k : Fin 2, J k m • EuclideanSpace.single k 1 := fun m ↦ by
    have h :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (fderiv ℝ φ p (EuclideanSpace.single m 1))
    refine h.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp [J, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rw [hrepr i, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hrepr j, map_smul, smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_smul, paramSecondDeriv_eq_fderiv_fderiv hσ k l]

private lemma inner_paramSecondDeriv_comp_unitNormal {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p) (i j : Fin 2) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let J := LinearMap.toMatrix b b (fderiv ℝ φ p)
    inner ℝ (paramSecondDeriv (σ ∘ φ) p i j) (unitNormal σ (φ p)) =
      (Jᵀ * secondFundFormMat σ (φ p) * J) i j := by
  intro b J
  have horth : inner ℝ
      (fderiv ℝ σ (φ p)
        (fderiv ℝ (fderiv ℝ φ) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
      (unitNormal σ (φ p)) = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp (unitNormal_mem_orthogonal_range_fderiv σ (φ p)) _
      ⟨_, rfl⟩
  rw [paramSecondDeriv_comp hσ hφ i j, inner_add_left, horth, add_zero]
  dsimp only [J, b]
  simp only [Fin.sum_univ_two, inner_add_left, real_inner_smul_left, Matrix.mul_apply,
    Matrix.transpose_apply, secondFundFormMat_apply]
  ring

/-- **Second fundamental form under orientation-preserving reparametrization.** When `0 < J.det`,
`II_{σ ∘ φ}(p) = Jᵀ II_σ(φ p) J`. -/
theorem secondFundFormMat_comp_of_det_pos {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let J := LinearMap.toMatrix b b (fderiv ℝ φ p)
    secondFundFormMat (σ ∘ φ) p = Jᵀ * secondFundFormMat σ (φ p) * J := by
  intro b J
  ext i j
  rw [secondFundFormMat_apply, unitNormal_comp_of_det_pos (hσ.differentiableAt (by norm_num))
    (hφ.differentiableAt (by norm_num)) hdet]
  exact inner_paramSecondDeriv_comp_unitNormal hσ hφ i j

/-- **Second fundamental form under orientation-reversing reparametrization.** When `J.det < 0`,
`II_{σ ∘ φ}(p) = -(Jᵀ II_σ(φ p) J)`. -/
theorem secondFundFormMat_comp_of_det_neg {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det < 0) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let J := LinearMap.toMatrix b b (fderiv ℝ φ p)
    secondFundFormMat (σ ∘ φ) p = -(Jᵀ * secondFundFormMat σ (φ p) * J) := by
  intro b J
  ext i j
  rw [secondFundFormMat_apply, unitNormal_comp_of_det_neg (hσ.differentiableAt (by norm_num))
    (hφ.differentiableAt (by norm_num)) hdet, inner_neg_right, Matrix.neg_apply]
  exact congrArg Neg.neg (inner_paramSecondDeriv_comp_unitNormal hσ hφ i j)

private lemma trace_inv_conj_mul_conj {n : ℕ} {I II J : Matrix (Fin n) (Fin n) ℝ}
    (hI : IsUnit I.det) (hJ : IsUnit J.det) :
    ((Jᵀ * I * J)⁻¹ * (Jᵀ * II * J)).trace = (I⁻¹ * II).trace := by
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
  rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mul]

/-- **Reparametrization invariance of scalar mean curvature (orientation-preserving).** If `σ` is
`C²` at `φ p`, `φ` is `C²` at `p`, and `0 < det (Dφ_p)`, then
`meanCurvature (σ ∘ φ) p = meanCurvature σ (φ p)`. -/
theorem meanCurvature_comp_of_det_pos {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det) :
    meanCurvature (σ ∘ φ) p = meanCurvature σ (φ p) := by
  have hσd := hσ.differentiableAt (by norm_num)
  have hφd := hφ.differentiableAt (by norm_num)
  by_cases hnc : normalCross σ (φ p) = 0
  · rw [meanCurvature_of_normalCross_eq_zero (by rw [normalCross_comp hσd hφd, hnc, smul_zero]),
      meanCurvature_of_normalCross_eq_zero hnc]
  · rw [meanCurvature_def, meanCurvature_def, weingartenMatrix_def, weingartenMatrix_def,
      firstFundForm_comp hσd hφd, secondFundFormMat_comp_of_det_pos hσ hφ hdet,
      Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg,
      trace_inv_conj_mul_conj ((isUnit_firstFundForm_det_iff _ _).mpr hnc) hdet.ne'.isUnit]

/-- **Reparametrization sign reversal of scalar mean curvature (orientation-reversing).** If `σ` is
`C²` at `φ p`, `φ` is `C²` at `p`, and `det (Dφ_p) < 0`, then
`meanCurvature (σ ∘ φ) p = -meanCurvature σ (φ p)`. -/
theorem meanCurvature_comp_of_det_neg {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det < 0) :
    meanCurvature (σ ∘ φ) p = -meanCurvature σ (φ p) := by
  have hσd := hσ.differentiableAt (by norm_num)
  have hφd := hφ.differentiableAt (by norm_num)
  by_cases hnc : normalCross σ (φ p) = 0
  · rw [meanCurvature_of_normalCross_eq_zero (by rw [normalCross_comp hσd hφd, hnc, smul_zero]),
      meanCurvature_of_normalCross_eq_zero hnc, neg_zero]
  · rw [meanCurvature_def, meanCurvature_def, weingartenMatrix_def, weingartenMatrix_def,
      firstFundForm_comp hσd hφd, secondFundFormMat_comp_of_det_neg hσ hφ hdet,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.trace_neg,
      trace_inv_conj_mul_conj ((isUnit_firstFundForm_det_iff _ _).mpr hnc) hdet.ne.isUnit]; ring

private def negSndEquiv : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun p := toLp 2 ![p 0, -p 1]
  invFun p := toLp 2 ![p 0, -p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma det_toMatrix_fderiv_negSnd (p : ℝ²) :
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (fun q : ℝ² ↦ toLp 2 ![q 0, -q 1]) p)).det = -1 := by
  have hf : fderiv ℝ (fun q : ℝ² ↦ toLp 2 ![q 0, -q 1]) p =
      negSndEquiv.toLinearIsometry.toContinuousLinearMap :=
    negSndEquiv.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [hf, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, negSndEquiv]

private lemma contDiffAt_negSnd (p : ℝ²) :
    ContDiffAt ℝ 2 (fun q : ℝ² ↦ toLp 2 ![q 0, -q 1]) p :=
  (negSndEquiv.toLinearIsometry.toContinuousLinearMap.contDiff (n := 2)).contDiffAt

/-- Reversing the orientation of the second parameter `(u, v) ↦ (u, -v)` negates the
cross-product normal vector. -/
theorem normalCross_comp_negSnd (σ : ℝ² → ℝ³) (p : ℝ²) :
    normalCross (fun q : ℝ² ↦ σ (toLp 2 ![q 0, -q 1])) p =
      -normalCross σ (toLp 2 ![p 0, -p 1]) := by
  by_cases hσ : DifferentiableAt ℝ σ (toLp 2 ![p 0, -p 1])
  · have h := normalCross_comp hσ ((contDiffAt_negSnd p).differentiableAt (by norm_num))
    dsimp only at h
    rwa [det_toMatrix_fderiv_negSnd, neg_one_smul] at h
  · have hcomp : ¬ DifferentiableAt ℝ (fun q : ℝ² ↦ σ (toLp 2 ![q 0, -q 1])) p := fun hd ↦ by
      have heq : σ = (fun q : ℝ² ↦ σ (toLp 2 ![q 0, -q 1])) ∘ negSndEquiv := by
        funext q; congr 1; ext i; fin_cases i <;> simp [negSndEquiv]
      have hp : negSndEquiv (toLp 2 ![p 0, -p 1]) = p := by
        ext i; fin_cases i <;> simp [negSndEquiv]
      exact hσ (heq ▸ (hp ▸ hd).comp (toLp 2 ![p 0, -p 1])
        negSndEquiv.toLinearIsometry.toContinuousLinearMap.differentiableAt)
    simp [normalCross_def, paramTangent_def, fderiv_zero_of_not_differentiableAt hcomp,
      fderiv_zero_of_not_differentiableAt hσ]

/-- Reversing the orientation of the second parameter `(u, v) ↦ (u, -v)` negates the unit normal
vector. -/
theorem unitNormal_comp_negSnd (σ : ℝ² → ℝ³) (p : ℝ²) :
    unitNormal (fun q : ℝ² ↦ σ (toLp 2 ![q 0, -q 1])) p =
      -unitNormal σ (toLp 2 ![p 0, -p 1]) := by
  rw [unitNormal_def, unitNormal_def, normalCross_comp_negSnd, norm_neg, smul_neg]

/-- Reversing the orientation of the second parameter `(u, v) ↦ (u, -v)` negates the scalar mean
curvature at any `C²` point of `σ`. -/
theorem meanCurvature_comp_negSnd {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (toLp 2 ![p 0, -p 1])) :
    meanCurvature (fun q : ℝ² ↦ σ (toLp 2 ![q 0, -q 1])) p =
      -meanCurvature σ (toLp 2 ![p 0, -p 1]) :=
  meanCurvature_comp_of_det_neg hσ (contDiffAt_negSnd p)
    (by rw [det_toMatrix_fderiv_negSnd]; norm_num)

end Reparametrization

/-! ### Prescribed and axially symmetric mean curvature predicates -/

section PrescribedMeanCurvature

/-- A parametrized surface `σ : ℝ² → ℝ³` has **prescribed mean curvature** `Hfn : ℝ³ → ℝ` on
`s ⊆ ℝ²` if every point `p ∈ s` is regular (`normalCross σ p ≠ 0`) and satisfies
`meanCurvature σ p = Hfn (unitNormal σ p)`. -/
def HasPrescribedMeanCurvatureOn (σ : ℝ² → ℝ³) (Hfn : ℝ³ → ℝ) (s : Set ℝ²) : Prop :=
  ∀ p ∈ s, normalCross σ p ≠ 0 ∧ meanCurvature σ p = Hfn (unitNormal σ p)

/-- Defining formula for `ParametricSurface.HasPrescribedMeanCurvatureOn`. -/
theorem hasPrescribedMeanCurvatureOn_def (σ : ℝ² → ℝ³) (Hfn : ℝ³ → ℝ) (s : Set ℝ²) :
    HasPrescribedMeanCurvatureOn σ Hfn s =
      ∀ p ∈ s, normalCross σ p ≠ 0 ∧ meanCurvature σ p = Hfn (unitNormal σ p) := rfl

@[simp, grind =]
theorem hasPrescribedMeanCurvatureOn_iff (σ : ℝ² → ℝ³) (Hfn : ℝ³ → ℝ) (s : Set ℝ²) :
    HasPrescribedMeanCurvatureOn σ Hfn s ↔
      ∀ p ∈ s, normalCross σ p ≠ 0 ∧ meanCurvature σ p = Hfn (unitNormal σ p) := Iff.rfl

/-- Restricting the domain preserves `HasPrescribedMeanCurvatureOn`. -/
theorem HasPrescribedMeanCurvatureOn.mono {σ : ℝ² → ℝ³} {Hfn : ℝ³ → ℝ} {s t : Set ℝ²}
    (h : HasPrescribedMeanCurvatureOn σ Hfn s) (hts : t ⊆ s) :
    HasPrescribedMeanCurvatureOn σ Hfn t := fun p hp ↦ h p (hts hp)

/-- Ambient translation preserves `HasPrescribedMeanCurvatureOn`. -/
theorem HasPrescribedMeanCurvatureOn.add_const {σ : ℝ² → ℝ³} {Hfn : ℝ³ → ℝ} {s : Set ℝ²}
    (h : HasPrescribedMeanCurvatureOn σ Hfn s) (c : ℝ³) :
    HasPrescribedMeanCurvatureOn (fun q ↦ σ q + c) Hfn s := fun p hp ↦ by
  simpa only [normalCross_add_const, meanCurvature_add_const, unitNormal_add_const] using h p hp

/-- Orientation-preserving `C²` reparametrization pulls back `HasPrescribedMeanCurvatureOn`. -/
theorem HasPrescribedMeanCurvatureOn.comp_reparam {σ : ℝ² → ℝ³} {Hfn : ℝ³ → ℝ} {s t : Set ℝ²}
    {φ : ℝ² → ℝ²} (h : HasPrescribedMeanCurvatureOn σ Hfn s) (hmaps : MapsTo φ t s)
    (hσ : ∀ p ∈ t, ContDiffAt ℝ 2 σ (φ p)) (hφ : ∀ p ∈ t, ContDiffAt ℝ 2 φ p)
    (hdet : ∀ p ∈ t, 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det) :
    HasPrescribedMeanCurvatureOn (σ ∘ φ) Hfn t := by
  intro p hp
  obtain ⟨hnc, hH⟩ := h (φ p) (hmaps hp)
  have hσd := (hσ p hp).differentiableAt (by norm_num)
  have hφd := (hφ p hp).differentiableAt (by norm_num)
  exact ⟨by rw [normalCross_comp hσd hφd]; exact smul_ne_zero (hdet p hp).ne' hnc,
    by rw [meanCurvature_comp_of_det_pos (hσ p hp) (hφ p hp) (hdet p hp),
      unitNormal_comp_of_det_pos hσd hφd (hdet p hp)]; exact hH⟩

/-- A parametrized surface `σ : ℝ² → ℝ³` has **axially symmetric prescribed mean curvature**
`h : ℝ → ℝ` on `s ⊆ ℝ²` if every `p ∈ s` is regular and satisfies
`meanCurvature σ p = h (unitNormal σ p 2)`. -/
def HasAxiSymmMeanCurvatureOn (σ : ℝ² → ℝ³) (h : ℝ → ℝ) (s : Set ℝ²) : Prop :=
  HasPrescribedMeanCurvatureOn σ (fun ν ↦ h (ν 2)) s

/-- Defining formula for `ParametricSurface.HasAxiSymmMeanCurvatureOn`. -/
theorem hasAxiSymmMeanCurvatureOn_def (σ : ℝ² → ℝ³) (h : ℝ → ℝ) (s : Set ℝ²) :
    HasAxiSymmMeanCurvatureOn σ h s =
      HasPrescribedMeanCurvatureOn σ (fun ν ↦ h (ν 2)) s := rfl

@[simp, grind =]
theorem hasAxiSymmMeanCurvatureOn_iff (σ : ℝ² → ℝ³) (h : ℝ → ℝ) (s : Set ℝ²) :
    HasAxiSymmMeanCurvatureOn σ h s ↔
      ∀ p ∈ s, normalCross σ p ≠ 0 ∧ meanCurvature σ p = h (unitNormal σ p 2) := Iff.rfl

/-- Restricting the domain preserves `HasAxiSymmMeanCurvatureOn`. -/
theorem HasAxiSymmMeanCurvatureOn.mono {σ : ℝ² → ℝ³} {h : ℝ → ℝ} {s t : Set ℝ²}
    (hs : HasAxiSymmMeanCurvatureOn σ h s) (hts : t ⊆ s) :
    HasAxiSymmMeanCurvatureOn σ h t := HasPrescribedMeanCurvatureOn.mono hs hts

/-- Ambient translation preserves `HasAxiSymmMeanCurvatureOn`. -/
theorem HasAxiSymmMeanCurvatureOn.add_const {σ : ℝ² → ℝ³} {h : ℝ → ℝ} {s : Set ℝ²}
    (hs : HasAxiSymmMeanCurvatureOn σ h s) (c : ℝ³) :
    HasAxiSymmMeanCurvatureOn (fun q ↦ σ q + c) h s := HasPrescribedMeanCurvatureOn.add_const hs c

/-- Rotation around the vertical axis preserves `HasAxiSymmMeanCurvatureOn`. -/
theorem HasAxiSymmMeanCurvatureOn.comp_rotationZ {σ : ℝ² → ℝ³} {h : ℝ → ℝ} {s : Set ℝ²}
    (hs : HasAxiSymmMeanCurvatureOn σ h s) (θ : ℝ) :
    HasAxiSymmMeanCurvatureOn (rotationZ θ ∘ σ) h s := fun p hp ↦ by
  obtain ⟨hnc, hH⟩ := hs p hp
  refine ⟨?_, ?_⟩
  · rw [normalCross_comp_isometry (rotationZ θ) (rotationZ_preserves_cross θ)]
    exact (map_ne_zero_iff (rotationZ θ) (rotationZ θ).injective).mpr hnc
  · dsimp only
    rw [meanCurvature_comp_rotationZ, unitNormal_comp_rotationZ_two]
    exact hH

/-- Orientation-preserving `C²` reparametrization pulls back `HasAxiSymmMeanCurvatureOn`. -/
theorem HasAxiSymmMeanCurvatureOn.comp_reparam {σ : ℝ² → ℝ³} {h : ℝ → ℝ} {s t : Set ℝ²}
    {φ : ℝ² → ℝ²} (hs : HasAxiSymmMeanCurvatureOn σ h s) (hmaps : MapsTo φ t s)
    (hσ : ∀ p ∈ t, ContDiffAt ℝ 2 σ (φ p)) (hφ : ∀ p ∈ t, ContDiffAt ℝ 2 φ p)
    (hdet : ∀ p ∈ t, 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det) :
    HasAxiSymmMeanCurvatureOn (σ ∘ φ) h t :=
  HasPrescribedMeanCurvatureOn.comp_reparam hs hmaps hσ hφ hdet

end PrescribedMeanCurvature

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private def planeMap : ℝ² →L[ℝ] ℝ³ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (EuclideanSpace.single (0 : Fin 3) 1) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (EuclideanSpace.single (1 : Fin 3) 1)

private lemma paramTangent_plane (p : ℝ²) (i : Fin 2) :
    paramTangent (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p i =
      if i = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1 := by
  have heq : (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) = (planeMap : ℝ² → ℝ³) := by
    funext q; ext k; fin_cases k <;> simp [planeMap]
  rw [paramTangent_def, heq, planeMap.hasFDerivAt.fderiv]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [planeMap]

/-- **Planar witness.** The horizontal coordinate plane `p ↦ (p 0, p 1, 0)` has vanishing scalar
mean curvature everywhere. -/
theorem meanCurvature_plane (p : ℝ²) :
    meanCurvature (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p = 0 := by
  have hsd : ∀ i j : Fin 2, paramSecondDeriv (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p i j = 0 := by
    intro i j; rw [paramSecondDeriv_def]; simp_rw [paramTangent_plane]; rw [fderiv_const_apply]; rfl
  have hII : secondFundFormMat (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p = 0 := by
    ext i j; simp [secondFundFormMat_apply, hsd]
  simp [meanCurvature_def, weingartenMatrix_def, hII]

/-- The horizontal plane satisfies `HasAxiSymmMeanCurvatureOn` for the zero function on `univ`. -/
theorem hasAxiSymmMeanCurvatureOn_plane_zero :
    HasAxiSymmMeanCurvatureOn (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) (fun _ ↦ 0) univ := by
  intro p _
  refine ⟨?_, meanCurvature_plane p⟩
  have hnc : normalCross (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p = EuclideanSpace.single 2 1 := by
    rw [normalCross_def, paramTangent_plane, paramTangent_plane]
    ext k; fin_cases k <;> simp [cross_apply]
  rw [hnc]; intro h
  have h2 := congrArg (fun x : ℝ³ ↦ x 2) h; simp [EuclideanSpace.single] at h2

/-- **Non-tautology witness for `HasAxiSymmMeanCurvatureOn`.** The horizontal plane does not have
axially symmetric mean curvature identically equal to `1`. -/
theorem not_hasAxiSymmMeanCurvatureOn_plane_one :
    ¬ HasAxiSymmMeanCurvatureOn (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) (fun _ ↦ 1) univ := by
  intro h; have h0 := (h 0 (mem_univ 0)).2; rw [meanCurvature_plane] at h0; norm_num at h0

private lemma hasFDerivAt_proj_comp {f : ℝ → ℝ} {f' : ℝ} (i : Fin 2) (p : ℝ²)
    (hf : HasDerivAt f f' (p i)) :
    HasFDerivAt (fun q : ℝ² ↦ f (q i))
      (f' • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i) p :=
  hf.comp_hasFDerivAt p ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt (x := p))

private lemma paramTangent_verticalCylinder (R : ℝ) (p : ℝ²) (i : Fin 2) :
    paramTangent (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p i =
      if i = 0 then EuclideanSpace.single 2 1
      else toLp 2 ![-R * Real.sin (p 1), R * Real.cos (p 1), 0] := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) =
      fun q ↦ (R * Real.cos (q 1)) • e0 + (R * Real.sin (q 1)) • e1 + P0 q • e2 := by
    funext q; ext k; fin_cases k <;> simp [P0, e0, e1, e2]
  have hcos := hasFDerivAt_proj_comp 1 p ((Real.hasDerivAt_cos (p 1)).const_mul R)
  have hsin := hasFDerivAt_proj_comp 1 p ((Real.hasDerivAt_sin (p 1)).const_mul R)
  have hsum := ((hcos.smul_const e0).fun_add (hsin.smul_const e1)).fun_add
    ((P0.hasFDerivAt (x := p)).smul_const e2)
  rw [paramTangent_def, hfun, hsum.fderiv]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [P0, e0, e1, e2]

private lemma normalCross_verticalCylinder (R : ℝ) (p : ℝ²) :
    normalCross (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p =
      toLp 2 ![-R * Real.cos (p 1), -R * Real.sin (p 1), 0] := by
  rw [normalCross_def, paramTangent_verticalCylinder, paramTangent_verticalCylinder]
  ext k; fin_cases k <;> simp [cross_apply]

private lemma norm_normalCross_verticalCylinder {R : ℝ} (hR : 0 < R) (p : ℝ²) :
    ‖normalCross (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p‖ = R := by
  rw [normalCross_verticalCylinder]
  refine sq_eq_sq₀ (norm_nonneg _) hR.le |>.mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  change (-R * Real.cos (p 1)) ^ 2 + (-R * Real.sin (p 1)) ^ 2 + 0 ^ 2 = R ^ 2
  nlinarith [Real.cos_sq_add_sin_sq (p 1)]

/-- **Inward unit normal of the vertical circular cylinder.** For `R > 0`, the cylinder
`p ↦ (R cos (p 1), R sin (p 1), p 0)` has inward unit normal `(-cos (p 1), -sin (p 1), 0)`. -/
theorem unitNormal_verticalCylinder {R : ℝ} (hR : 0 < R) (p : ℝ²) :
    unitNormal (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p =
      toLp 2 ![-Real.cos (p 1), -Real.sin (p 1), 0] := by
  rw [unitNormal_def, norm_normalCross_verticalCylinder hR, normalCross_verticalCylinder]
  ext k; fin_cases k
  · change R⁻¹ * (-R * Real.cos (p 1)) = -Real.cos (p 1); field_simp [hR.ne']
  · change R⁻¹ * (-R * Real.sin (p 1)) = -Real.sin (p 1); field_simp [hR.ne']
  · simp

private lemma paramSecondDeriv_verticalCylinder (R : ℝ) (p : ℝ²) (i j : Fin 2) :
    paramSecondDeriv (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p i j =
      if i = 1 ∧ j = 1 then toLp 2 ![-R * Real.cos (p 1), -R * Real.sin (p 1), 0] else 0 := by
  rw [paramSecondDeriv_def]
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  fin_cases j <;> dsimp
  · have hfun : (fun q ↦ paramTangent
        (fun r : ℝ² ↦ toLp 2 ![R * Real.cos (r 1), R * Real.sin (r 1), r 0]) q 0) =
        fun _ ↦ EuclideanSpace.single 2 1 := by funext q; simp [paramTangent_verticalCylinder]
    rw [hfun, fderiv_const_apply]; fin_cases i <;> rfl
  · have hfun : (fun q ↦ paramTangent
        (fun r : ℝ² ↦ toLp 2 ![R * Real.cos (r 1), R * Real.sin (r 1), r 0]) q 1) =
        fun q ↦ (-R * Real.sin (q 1)) • e0 + (R * Real.cos (q 1)) • e1 := by
      funext q; ext k; fin_cases k <;> simp [paramTangent_verticalCylinder, e0, e1]
    have h0 := hasFDerivAt_proj_comp 1 p ((Real.hasDerivAt_sin (p 1)).const_mul (-R))
    have h1 := hasFDerivAt_proj_comp 1 p ((Real.hasDerivAt_cos (p 1)).const_mul R)
    rw [hfun, ((h0.smul_const e0).fun_add (h1.smul_const e1)).fderiv]
    fin_cases i <;> ext k <;> fin_cases k <;> simp [e0, e1]

/-- **Mean curvature of the vertical circular cylinder.** For `R > 0`, the inward-oriented
vertical cylinder `p ↦ (R cos (p 1), R sin (p 1), p 0)` has constant mean curvature
`1 / (2 * R)`. -/
theorem meanCurvature_verticalCylinder {R : ℝ} (hR : 0 < R) (p : ℝ²) :
    meanCurvature (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p =
      1 / (2 * R) := by
  let σ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]
  have hnc : normalCross σ p ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_normalCross_verticalCylinder hR]; exact hR.ne'
  have hI00 : firstFundForm σ p 0 0 = 1 := by
    rw [firstFundForm_apply, paramTangent_verticalCylinder]; simp
  have hI01 : firstFundForm σ p 0 1 = 0 := by
    rw [firstFundForm_apply, paramTangent_verticalCylinder, paramTangent_verticalCylinder]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hI11 : firstFundForm σ p 1 1 = R ^ 2 := by
    rw [firstFundForm_apply, paramTangent_verticalCylinder]
    simp only [one_ne_zero, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    change (-R * Real.sin (p 1)) * (-R * Real.sin (p 1)) +
      (R * Real.cos (p 1)) * (R * Real.cos (p 1)) + 0 * 0 = R ^ 2
    nlinarith [Real.cos_sq_add_sin_sq (p 1)]
  have hII00 : secondFundFormMat σ p 0 0 = 0 := by
    rw [secondFundFormMat_apply, paramSecondDeriv_verticalCylinder]; simp
  have hII01 : secondFundFormMat σ p 0 1 = 0 := by
    rw [secondFundFormMat_apply, paramSecondDeriv_verticalCylinder]; simp
  have hII10 : secondFundFormMat σ p 1 0 = 0 := by
    rw [secondFundFormMat_apply, paramSecondDeriv_verticalCylinder]; simp
  have hII11 : secondFundFormMat σ p 1 1 = R := by
    rw [secondFundFormMat_apply, paramSecondDeriv_verticalCylinder, unitNormal_verticalCylinder hR]
    simp only [and_self, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    change -Real.cos (p 1) * (-R * Real.cos (p 1)) +
      -Real.sin (p 1) * (-R * Real.sin (p 1)) + 0 * 0 = R
    nlinarith [Real.cos_sq_add_sin_sq (p 1)]
  rw [meanCurvature_eq_div hnc]
  change (secondFundFormMat σ p 0 0 * firstFundForm σ p 1 1 -
      (secondFundFormMat σ p 0 1 + secondFundFormMat σ p 1 0) * firstFundForm σ p 0 1 +
      secondFundFormMat σ p 1 1 * firstFundForm σ p 0 0) /
    (2 * (firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2)) = _
  rw [hI00, hI01, hI11, hII00, hII01, hII10, hII11]; field_simp [hR.ne']; ring

/-- **Non-vacuity CMC witness.** For `R > 0`, the vertical circular cylinder has axially symmetric
constant mean curvature `1 / (2 * R)` on `univ`. -/
theorem hasAxiSymmMeanCurvatureOn_verticalCylinder {R : ℝ} (hR : 0 < R) :
    HasAxiSymmMeanCurvatureOn
      (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0])
      (fun _ ↦ 1 / (2 * R)) univ := fun p _ ↦
  ⟨by rw [← norm_ne_zero_iff, norm_normalCross_verticalCylinder hR]; exact hR.ne',
    meanCurvature_verticalCylinder hR p⟩

/-- **Non-minimal cylinder witness.** For `R > 0`, the vertical circular cylinder does not have
vanishing mean curvature on `univ`. -/
theorem not_hasAxiSymmMeanCurvatureOn_verticalCylinder_zero {R : ℝ} (hR : 0 < R) :
    ¬ HasAxiSymmMeanCurvatureOn
      (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0])
      (fun _ ↦ 0) univ := by
  intro h; have h0 := (h 0 (mem_univ 0)).2; rw [meanCurvature_verticalCylinder hR] at h0
  have hpos : (0 : ℝ) < 1 / (2 * R) := by positivity
  linarith

/-- **Minimal hyperbolic saddle witness.** At `0`, the hyperbolic paraboloid
`p ↦ (p 0, p 1, (p 0)^2 - (p 1)^2)` has vanishing scalar mean curvature. -/
theorem meanCurvature_saddle_zero :
    meanCurvature (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 = 0 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) =
      fun p ↦ P0 p • e0 + P1 p • e1 + (P0 p * P0 p - P1 p * P1 p) • e2 := by
    funext p; ext k; fin_cases k <;> simp [P0, P1, e0, e1, e2, sq]
  have hσ : ContDiffAt ℝ 2 (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 := by
    rw [hfun]
    exact (((P0.contDiff (n := 2)).smul (contDiff_const (c := e0))).add
      ((P1.contDiff (n := 2)).smul (contDiff_const (c := e1)))).add
      ((((P0.contDiff (n := 2)).mul (P0.contDiff (n := 2))).sub
        ((P1.contDiff (n := 2)).mul (P1.contDiff (n := 2)))).smul
        (contDiff_const (c := e2))) |>.contDiffAt
  have hmin : TauCeti.meanCurvatureVector
      (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 = 0 :=
    (TauCeti.isMinimalAt_iff.mp TauCeti.isMinimalAt_saddleGraph_zero).2
  rw [meanCurvature_eq_half_inner_meanCurvatureVector hσ, hmin, inner_zero_right, mul_zero]

end Witnesses

end ParametricSurface

end
