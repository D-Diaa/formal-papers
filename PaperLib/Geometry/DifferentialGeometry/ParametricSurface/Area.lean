module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Parametric Surface Area and Pullback Integration in $\mathbb{R}^3$

This module develops the geometric area element `ParametricSurface.surfaceAreaElement`,
bridges it directly to the `2`-dimensional Jacobian `LinearMap.normDet (fderiv ℝ μ ξ)`,
establishes rigid-motion and affine-isometry invariance, and derives surface area,
Lebesgue, and Bochner pullback integration formulas (including finite a.e.-disjoint
chart decompositions) via `TauCeti.MeasureTheory.Function.AreaFormula.Integral`.

## Main declarations

- `ParametricSurface.surfaceAreaElement`, `ParametricSurface.surfaceAreaElement_def`,
  `ParametricSurface.surfaceAreaElement_nonneg`,
  `ParametricSurface.surfaceAreaElement_eq_sqrt_det_firstFundForm`,
  `ParametricSurface.surfaceAreaElement_pos_iff`,
  `ParametricSurface.surfaceAreaElement_pos_tfae`.
- `ParametricSurface.normDet_fderiv_eq_surfaceAreaElement`:
  `(fderiv ℝ μ ξ).normDet = surfaceAreaElement μ ξ`.
- `ParametricSurface.surfaceAreaElement_add_const`,
  `ParametricSurface.surfaceAreaElement_comp_linearIsometryEquiv`,
  `ParametricSurface.surfaceAreaElement_comp_affineIsometry`,
  `ParametricSurface.surfaceAreaElement_comp_rigidMotion`.
- `ParametricSurface.euclideanHausdorffMeasure_image_eq_lintegral_surfaceAreaElement`,
  `ParametricSurface.lintegral_image_eq_lintegral_surfaceAreaElement_mul`,
  `ParametricSurface.integrableOn_image_iff_integrableOn_surfaceAreaElement`,
  `ParametricSurface.integral_image_eq_integral_surfaceAreaElement`,
  `ParametricSurface.integral_image_eq_integral_mul_surfaceAreaElement`,
  `ParametricSurface.integral_biUnion_eq_sum_integral_surfaceAreaElement_smul`,
  `ParametricSurface.integral_biUnion_eq_sum_integral_surfaceAreaElement`.
- `ParametricSurface.surfaceAreaElement_const`,
  `ParametricSurface.surfaceAreaElement_planarEmbedding`,
  `ParametricSurface.euclideanHausdorffMeasure_image_planarEmbedding`.
-/

@[expose] public section

open Function MeasureTheory Measure Set WithLp
open scoped ENNReal

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Surface area element and Jacobian bridge -/

section AreaElement

/-- The **surface area element** `‖∂₀μ(ξ) × ∂₁μ(ξ)‖` of a surface parametrization
`μ : ℝ² → ℝ³` at `ξ`. -/
def surfaceAreaElement (μ : ℝ² → ℝ³) (ξ : ℝ²) : ℝ :=
  ‖normalCross μ ξ‖

/-- Defining formula for `ParametricSurface.surfaceAreaElement`. -/
theorem surfaceAreaElement_def (μ : ℝ² → ℝ³) (ξ : ℝ²) :
    surfaceAreaElement μ ξ = ‖normalCross μ ξ‖ := rfl

/-- The surface area element is always nonnegative. -/
theorem surfaceAreaElement_nonneg (μ : ℝ² → ℝ³) (ξ : ℝ²) :
    0 ≤ surfaceAreaElement μ ξ :=
  norm_nonneg _

/-- The square of `surfaceAreaElement μ ξ` equals the determinant of `firstFundForm μ ξ`. -/
theorem surfaceAreaElement_sq_eq_det_firstFundForm (μ : ℝ² → ℝ³) (ξ : ℝ²) :
    surfaceAreaElement μ ξ ^ 2 = (firstFundForm μ ξ).det :=
  (firstFundForm_det_eq_norm_sq_normalCross μ ξ).symm

/-- The surface area element equals `√(det (firstFundForm μ ξ))`. -/
theorem surfaceAreaElement_eq_sqrt_det_firstFundForm (μ : ℝ² → ℝ³) (ξ : ℝ²) :
    surfaceAreaElement μ ξ = √((firstFundForm μ ξ).det) :=
  norm_normalCross_eq_sqrt_det μ ξ

/-- `surfaceAreaElement μ ξ = 0` if and only if `normalCross μ ξ = 0`. -/
theorem surfaceAreaElement_eq_zero_iff (μ : ℝ² → ℝ³) (ξ : ℝ²) :
    surfaceAreaElement μ ξ = 0 ↔ normalCross μ ξ = 0 :=
  norm_eq_zero

/-- `surfaceAreaElement μ ξ ≠ 0` if and only if `normalCross μ ξ ≠ 0`. -/
theorem surfaceAreaElement_ne_zero_iff (μ : ℝ² → ℝ³) (ξ : ℝ²) :
    surfaceAreaElement μ ξ ≠ 0 ↔ normalCross μ ξ ≠ 0 :=
  norm_ne_zero_iff

/-- `surfaceAreaElement μ ξ ≠ 0` if and only if `fderiv ℝ μ ξ` is injective. -/
theorem surfaceAreaElement_ne_zero_iff_injective_fderiv (μ : ℝ² → ℝ³) (ξ : ℝ²) :
    surfaceAreaElement μ ξ ≠ 0 ↔ Injective (fderiv ℝ μ ξ) :=
  (surfaceAreaElement_ne_zero_iff μ ξ).trans
    (injective_fderiv_iff_normalCross_ne_zero μ ξ).symm

/-- Strict positivity of `surfaceAreaElement μ ξ` is equivalent to `normalCross μ ξ ≠ 0`. -/
theorem surfaceAreaElement_pos_iff_normalCross_ne_zero (μ : ℝ² → ℝ³) (ξ : ℝ²) :
    0 < surfaceAreaElement μ ξ ↔ normalCross μ ξ ≠ 0 :=
  norm_pos_iff

/-- Strict positivity of `surfaceAreaElement μ ξ` is equivalent to injectivity of
`fderiv ℝ μ ξ`. -/
theorem surfaceAreaElement_pos_iff (μ : ℝ² → ℝ³) (ξ : ℝ²) :
    0 < surfaceAreaElement μ ξ ↔ Injective (fderiv ℝ μ ξ) :=
  (surfaceAreaElement_pos_iff_normalCross_ne_zero μ ξ).trans
    (injective_fderiv_iff_normalCross_ne_zero μ ξ).symm

/-- TFAE characterization of regularity via `surfaceAreaElement`: strict positivity,
nonvanishing, nonvanishing of `normalCross μ ξ`, and injectivity of `fderiv ℝ μ ξ`. -/
theorem surfaceAreaElement_pos_tfae (μ : ℝ² → ℝ³) (ξ : ℝ²) :
    List.TFAE [0 < surfaceAreaElement μ ξ, surfaceAreaElement μ ξ ≠ 0,
      normalCross μ ξ ≠ 0, Injective (fderiv ℝ μ ξ)] := by
  tfae_have 1 ↔ 3 := surfaceAreaElement_pos_iff_normalCross_ne_zero μ ξ
  tfae_have 2 ↔ 3 := surfaceAreaElement_ne_zero_iff μ ξ
  tfae_have 3 ↔ 4 := (injective_fderiv_iff_normalCross_ne_zero μ ξ).symm
  tfae_finish

/-- **Core Jacobian bridge.** For any map `μ : ℝ² → ℝ³` and point `ξ : ℝ²`, the
`2`-dimensional norm determinant `(fderiv ℝ μ ξ).normDet` equals
`ParametricSurface.surfaceAreaElement μ ξ`. -/
theorem normDet_fderiv_eq_surfaceAreaElement (μ : ℝ² → ℝ³) (ξ : ℝ²) :
    (fderiv ℝ μ ξ).normDet = surfaceAreaElement μ ξ := by
  refine (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (surfaceAreaElement_nonneg μ ξ)).mp ?_
  have hgram :
      ((fderiv ℝ μ ξ : ℝ² →ₗ[ℝ] ℝ³).normDet ^ 2 : ℝ) =
        (Matrix.gram ℝ fun i : Fin 2 ↦
          (fderiv ℝ μ ξ : ℝ² →ₗ[ℝ] ℝ³) (EuclideanSpace.basisFun (Fin 2) ℝ i)).det := by
    simpa using LinearMap.normDet_sq_eq_det_gram (fderiv ℝ μ ξ : ℝ² →ₗ[ℝ] ℝ³)
      (EuclideanSpace.basisFun (Fin 2) ℝ)
  have hvec :
      (fun i : Fin 2 ↦
        (fderiv ℝ μ ξ : ℝ² →ₗ[ℝ] ℝ³) (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        paramTangent μ ξ := by
    funext i
    simp [paramTangent_def, EuclideanSpace.basisFun_apply]
  rw [hgram, hvec, ← firstFundForm_eq_gram, surfaceAreaElement_sq_eq_det_firstFundForm]

end AreaElement

/-! ### Rigid-motion and affine-isometry invariance -/

section Invariance

/-- Translation in the codomain preserves the surface area element. -/
@[simp]
theorem surfaceAreaElement_add_const (μ : ℝ² → ℝ³) (c : ℝ³) (ξ : ℝ²) :
    surfaceAreaElement (fun p ↦ μ p + c) ξ = surfaceAreaElement μ ξ := by
  rw [← normDet_fderiv_eq_surfaceAreaElement, ← normDet_fderiv_eq_surfaceAreaElement,
    fderiv_add_const]

/-- Post-composition by a linear isometry equivalence of `ℝ³` preserves the surface area element
at any differentiable point. -/
theorem surfaceAreaElement_comp_linearIsometryEquiv {μ : ℝ² → ℝ³} {ξ : ℝ²}
    (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hμ : DifferentiableAt ℝ μ ξ) :
    surfaceAreaElement (Q ∘ μ) ξ = surfaceAreaElement μ ξ := by
  rw [← normDet_fderiv_eq_surfaceAreaElement, ← normDet_fderiv_eq_surfaceAreaElement]
  have hf : fderiv ℝ (Q ∘ μ) ξ = Q.toContinuousLinearMap.comp (fderiv ℝ μ ξ) :=
    (Q.toContinuousLinearMap.hasFDerivAt.comp ξ hμ.hasFDerivAt).fderiv
  rw [hf, ContinuousLinearMap.toLinearMap_comp, LinearMap.normDet_comp]
  have hQ :
      (((Q.toContinuousLinearMap : ℝ³ →ₗ[ℝ] ℝ³).domRestrict
        (fderiv ℝ μ ξ : ℝ² →ₗ[ℝ] ℝ³).range)).normDet = 1 :=
    (Q.toLinearIsometry.comp (fderiv ℝ μ ξ : ℝ² →ₗ[ℝ] ℝ³).range.subtypeₗᵢ).normDet_eq_one
  rw [hQ, one_mul]

/-- Post-composition by a rigid motion `y ↦ Q y + b` of `ℝ³` preserves the surface area element
at any differentiable point. -/
theorem surfaceAreaElement_comp_rigidMotion {μ : ℝ² → ℝ³} {ξ : ℝ²}
    (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (b : ℝ³) (hμ : DifferentiableAt ℝ μ ξ) :
    surfaceAreaElement (fun p ↦ Q (μ p) + b) ξ = surfaceAreaElement μ ξ := by
  rw [surfaceAreaElement_add_const]
  exact surfaceAreaElement_comp_linearIsometryEquiv Q hμ

/-- Pre-composition by an affine isometry `p ↦ T p + c` of the parameter plane `ℝ²` pulls back
the surface area element at any differentiable point. -/
theorem surfaceAreaElement_comp_affineIsometry {μ : ℝ² → ℝ³} {ξ : ℝ²}
    (T : ℝ² ≃ₗᵢ[ℝ] ℝ²) (c : ℝ²) (hμ : DifferentiableAt ℝ μ (T ξ + c)) :
    surfaceAreaElement (fun p ↦ μ (T p + c)) ξ = surfaceAreaElement μ (T ξ + c) := by
  rw [← normDet_fderiv_eq_surfaceAreaElement, ← normDet_fderiv_eq_surfaceAreaElement]
  have hφ : HasFDerivAt (fun p : ℝ² ↦ T p + c) T.toContinuousLinearMap ξ :=
    T.toContinuousLinearMap.hasFDerivAt.add_const c
  have hf : fderiv ℝ (fun p ↦ μ (T p + c)) ξ =
      (fderiv ℝ μ (T ξ + c)).comp T.toContinuousLinearMap :=
    (hμ.hasFDerivAt.comp ξ hφ).fderiv
  rw [hf, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.normDet_comp_of_finrank_eq _ _ rfl]
  have hT : (T.toContinuousLinearMap : ℝ² →ₗ[ℝ] ℝ²).normDet = 1 :=
    T.toLinearIsometry.normDet_eq_one
  rw [hT, mul_one]

end Invariance

/-! ### Surface area and pullback integration -/

section Integration

private lemma finrank_eucl2 : Module.finrank ℝ ℝ² = 2 := by
  simp

private lemma injective_fderiv_of_surfaceAreaElement_ne_zero {μ : ℝ² → ℝ³} {E : Set ℝ²}
    (hreg : ∀ ξ ∈ E, surfaceAreaElement μ ξ ≠ 0) :
    ∀ ξ ∈ E, Injective (fderiv ℝ μ ξ) :=
  fun ξ hξ ↦ (surfaceAreaElement_ne_zero_iff_injective_fderiv μ ξ).mp (hreg ξ hξ)

/-- **Parametric surface area formula.** For a measurable parameter set `E ⊆ ℝ²` and an
injective regular parametrization `μ : ℝ² → ℝ³` on `E`, the `2`-dimensional Euclidean Hausdorff
measure of `μ '' E` equals `∫⁻ ξ in E, ENNReal.ofReal (surfaceAreaElement μ ξ)`. -/
theorem euclideanHausdorffMeasure_image_eq_lintegral_surfaceAreaElement
    {μ : ℝ² → ℝ³} {E : Set ℝ²}
    (hE : MeasurableSet E)
    (hdiff : ∀ ξ ∈ E, DifferentiableAt ℝ μ ξ)
    (hreg : ∀ ξ ∈ E, surfaceAreaElement μ ξ ≠ 0)
    (hinj : Set.InjOn μ E) :
    μHE[2] (μ '' E) = ∫⁻ ξ in E, ENNReal.ofReal (surfaceAreaElement μ ξ) := by
  have h := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    hE hdiff (injective_fderiv_of_surfaceAreaElement_ne_zero hreg) hinj
  rw [finrank_eucl2] at h
  simp_rw [normDet_fderiv_eq_surfaceAreaElement] at h
  exact h.symm

/-- **Nonnegative pullback integration formula.** For any `g : ℝ³ → ℝ≥0∞` and an injective
regular parametrization `μ` on a measurable set `E ⊆ ℝ²`, integrating `g` over `μ '' E` with
respect to `μHE[2]` equals integrating `ENNReal.ofReal (surfaceAreaElement μ ξ) * g (μ ξ)`
over `E`. -/
theorem lintegral_image_eq_lintegral_surfaceAreaElement_mul
    {μ : ℝ² → ℝ³} {E : Set ℝ²}
    (hE : MeasurableSet E)
    (hdiff : ∀ ξ ∈ E, DifferentiableAt ℝ μ ξ)
    (hreg : ∀ ξ ∈ E, surfaceAreaElement μ ξ ≠ 0)
    (hinj : Set.InjOn μ E) (g : ℝ³ → ℝ≥0∞) :
    ∫⁻ y in μ '' E, g y ∂μHE[2] =
      ∫⁻ ξ in E, ENNReal.ofReal (surfaceAreaElement μ ξ) * g (μ ξ) := by
  have h := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
    hE hdiff (injective_fderiv_of_surfaceAreaElement_ne_zero hreg) hinj g
  rw [finrank_eucl2] at h
  simpa only [normDet_fderiv_eq_surfaceAreaElement] using h

/-- **Bochner integrability pullback criterion.** A map `g : ℝ³ → F` into a real normed space
is `μHE[2]`-integrable on `μ '' E` if and only if
`ξ ↦ surfaceAreaElement μ ξ • g (μ ξ)` is Lebesgue-integrable on `E`. -/
theorem integrableOn_image_iff_integrableOn_surfaceAreaElement
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : ℝ² → ℝ³} {E : Set ℝ²}
    (hE : MeasurableSet E)
    (hdiff : ∀ ξ ∈ E, DifferentiableAt ℝ μ ξ)
    (hreg : ∀ ξ ∈ E, surfaceAreaElement μ ξ ≠ 0)
    (hinj : Set.InjOn μ E) (g : ℝ³ → F) :
    IntegrableOn g (μ '' E) μHE[2] ↔
      IntegrableOn (fun ξ ↦ surfaceAreaElement μ ξ • g (μ ξ)) E := by
  have h := TauCeti.integrableOn_image_iff_integrableOn_normDet_fderiv_smul
    hE hdiff (injective_fderiv_of_surfaceAreaElement_ne_zero hreg) hinj g
  rw [finrank_eucl2] at h
  simpa only [normDet_fderiv_eq_surfaceAreaElement] using h

/-- Real-valued integrability pullback criterion with right-multiplied surface area element. -/
theorem integrableOn_image_iff_integrableOn_mul_surfaceAreaElement
    {μ : ℝ² → ℝ³} {E : Set ℝ²}
    (hE : MeasurableSet E)
    (hdiff : ∀ ξ ∈ E, DifferentiableAt ℝ μ ξ)
    (hreg : ∀ ξ ∈ E, surfaceAreaElement μ ξ ≠ 0)
    (hinj : Set.InjOn μ E) (g : ℝ³ → ℝ) :
    IntegrableOn g (μ '' E) μHE[2] ↔
      IntegrableOn (fun ξ ↦ g (μ ξ) * surfaceAreaElement μ ξ) E := by
  simpa only [smul_eq_mul, mul_comm] using
    integrableOn_image_iff_integrableOn_surfaceAreaElement hE hdiff hreg hinj g

/-- **Bochner pullback integration formula.** For any `g : ℝ³ → F` into a real normed space and
an injective regular parametrization `μ` on a measurable set `E ⊆ ℝ²`,
`∫ y in μ '' E, g y ∂μHE[2] = ∫ ξ in E, surfaceAreaElement μ ξ • g (μ ξ)`. -/
theorem integral_image_eq_integral_surfaceAreaElement
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : ℝ² → ℝ³} {E : Set ℝ²}
    (hE : MeasurableSet E)
    (hdiff : ∀ ξ ∈ E, DifferentiableAt ℝ μ ξ)
    (hreg : ∀ ξ ∈ E, surfaceAreaElement μ ξ ≠ 0)
    (hinj : Set.InjOn μ E) (g : ℝ³ → F) :
    ∫ y in μ '' E, g y ∂μHE[2] = ∫ ξ in E, surfaceAreaElement μ ξ • g (μ ξ) := by
  have h := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    hE hdiff (injective_fderiv_of_surfaceAreaElement_ne_zero hreg) hinj g
  rw [finrank_eucl2] at h
  simpa only [normDet_fderiv_eq_surfaceAreaElement] using h

/-- **Real scalar surface integral pullback formula.** For `g : ℝ³ → ℝ`,
`∫ y in μ '' E, g y ∂μHE[2] = ∫ ξ in E, g (μ ξ) * surfaceAreaElement μ ξ`. -/
theorem integral_image_eq_integral_mul_surfaceAreaElement
    {μ : ℝ² → ℝ³} {E : Set ℝ²}
    (hE : MeasurableSet E)
    (hdiff : ∀ ξ ∈ E, DifferentiableAt ℝ μ ξ)
    (hreg : ∀ ξ ∈ E, surfaceAreaElement μ ξ ≠ 0)
    (hinj : Set.InjOn μ E) (g : ℝ³ → ℝ) :
    ∫ y in μ '' E, g y ∂μHE[2] = ∫ ξ in E, g (μ ξ) * surfaceAreaElement μ ξ := by
  simpa only [smul_eq_mul, mul_comm] using
    integral_image_eq_integral_surfaceAreaElement hE hdiff hreg hinj g

/-- **Finite chart-atlas integrability criterion.** If `D` agrees `μHE[2]`-a.e. with the finite
union `⋃ j, μ j '' E j` of injective regular chart images, then `g : ℝ³ → F` is
`μHE[2]`-integrable on `D` if and only if each weighted pullback is Lebesgue-integrable on
`E j`. -/
theorem integrableOn_biUnion_iff_forall_integrableOn_surfaceAreaElement
    {J : Type*} [Finite J] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set ℝ³} {E : J → Set ℝ²} {μ : J → ℝ² → ℝ³} {g : ℝ³ → F}
    (hE : ∀ j, MeasurableSet (E j))
    (hdiff : ∀ j, ∀ ξ ∈ E j, DifferentiableAt ℝ (μ j) ξ)
    (hreg : ∀ j, ∀ ξ ∈ E j, surfaceAreaElement (μ j) ξ ≠ 0)
    (hinj : ∀ j, Set.InjOn (μ j) (E j))
    (hcover : D =ᵐ[μHE[2]] ⋃ j, μ j '' E j) :
    IntegrableOn g D μHE[2] ↔
      ∀ j, IntegrableOn (fun ξ ↦ surfaceAreaElement (μ j) ξ • g (μ j ξ)) (E j) := by
  rw [integrableOn_congr_set_ae hcover, integrableOn_finite_iUnion]
  exact forall_congr' fun j ↦
    integrableOn_image_iff_integrableOn_surfaceAreaElement (hE j) (hdiff j) (hreg j) (hinj j) g

/-- **Finite-partition Bochner decomposition** for vector-valued integrands `g : ℝ³ → F` over a
finite family of injective regular surface charts whose images are pairwise `μHE[2]`-a.e.-disjoint
and cover `D` up to a `μHE[2]`-null set. -/
theorem integral_biUnion_eq_sum_integral_surfaceAreaElement_smul
    {J : Type*} [Fintype J] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set ℝ³} {E : J → Set ℝ²} {μ : J → ℝ² → ℝ³} {g : ℝ³ → F}
    (hE : ∀ j, MeasurableSet (E j))
    (hdiff : ∀ j, ∀ ξ ∈ E j, DifferentiableAt ℝ (μ j) ξ)
    (hreg : ∀ j, ∀ ξ ∈ E j, surfaceAreaElement (μ j) ξ ≠ 0)
    (hinj : ∀ j, Set.InjOn (μ j) (E j))
    (hdisj : Pairwise (AEDisjoint (μHE[2] : Measure ℝ³) on fun j ↦ μ j '' E j))
    (hcover : D =ᵐ[μHE[2]] ⋃ j, μ j '' E j)
    (hg : IntegrableOn g D μHE[2]) :
    ∫ x in D, g x ∂μHE[2] =
      ∑ j, ∫ ξ in E j, surfaceAreaElement (μ j) ξ • g (μ j ξ) := by
  have hm : ∀ j, NullMeasurableSet (μ j '' E j) (μHE[2] : Measure ℝ³) := fun j ↦
    ((hE j).image_of_continuousOn_injOn
      (fun ξ hξ ↦ (hdiff j ξ hξ).continuousAt.continuousWithinAt) (hinj j)).nullMeasurableSet
  have hgu : IntegrableOn g (⋃ j, μ j '' E j) μHE[2] :=
    (integrableOn_congr_set_ae hcover).mp hg
  rw [setIntegral_congr_set hcover, integral_iUnion_ae hm hdisj hgu, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact integral_image_eq_integral_surfaceAreaElement (hE j) (hdiff j) (hreg j) (hinj j) g

/-- **Finite-partition scalar surface integral decomposition.** Over a finite family of
measurable parameter sets `E j` and injective regular charts `μ j` whose images are pairwise
`μHE[2]`-a.e.-disjoint and cover `D` up to a `μHE[2]`-null set, the surface integral of any
`μHE[2]`-integrable `g : ℝ³ → ℝ` over `D` decomposes as the finite sum of weighted parameter
integrals. -/
theorem integral_biUnion_eq_sum_integral_surfaceAreaElement
    {J : Type*} [Fintype J] {D : Set ℝ³} {E : J → Set ℝ²} {μ : J → ℝ² → ℝ³} {g : ℝ³ → ℝ}
    (hE : ∀ j, MeasurableSet (E j))
    (hdiff : ∀ j, ∀ ξ ∈ E j, DifferentiableAt ℝ (μ j) ξ)
    (hreg : ∀ j, ∀ ξ ∈ E j, surfaceAreaElement (μ j) ξ ≠ 0)
    (hinj : ∀ j, Set.InjOn (μ j) (E j))
    (hdisj : Pairwise (AEDisjoint (μHE[2] : Measure ℝ³) on fun j ↦ μ j '' E j))
    (hcover : D =ᵐ[μHE[2]] ⋃ j, μ j '' E j)
    (hg : IntegrableOn g D μHE[2]) :
    ∫ x in D, g x ∂μHE[2] =
      ∑ j, ∫ ξ in E j, g (μ j ξ) * surfaceAreaElement (μ j) ξ := by
  simpa only [smul_eq_mul, mul_comm] using
    integral_biUnion_eq_sum_integral_surfaceAreaElement_smul
      hE hdiff hreg hinj hdisj hcover hg

end Integration

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Every constant parametrization `p ↦ c` has vanishing surface area element. -/
@[simp]
theorem surfaceAreaElement_const (c : ℝ³) (ξ : ℝ²) :
    surfaceAreaElement (fun _ : ℝ² ↦ c) ξ = 0 := by
  rw [← normDet_fderiv_eq_surfaceAreaElement, fderiv_const_apply]
  simp

private def planarEmbeddingCLM : ℝ² →L[ℝ] ℝ³ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight (EuclideanSpace.single 0 1) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight (EuclideanSpace.single 1 1)

private lemma planarEmbedding_eq_clm :
    (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0]) = planarEmbeddingCLM := by
  funext p; ext k; fin_cases k <;> simp [planarEmbeddingCLM]

private lemma fderiv_planarEmbedding (ξ : ℝ²) :
    fderiv ℝ (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0]) ξ = planarEmbeddingCLM := by
  rw [planarEmbedding_eq_clm]
  exact planarEmbeddingCLM.fderiv

/-- **Positive surface-area-element witness.** The planar embedding `(u, v) ↦ (u, v, 0)` has
unit surface area element everywhere. -/
theorem surfaceAreaElement_planarEmbedding (ξ : ℝ²) :
    surfaceAreaElement (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0]) ξ = 1 := by
  have ht0 : paramTangent (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0]) ξ 0 =
      EuclideanSpace.single (0 : Fin 3) 1 := by
    rw [paramTangent_def, fderiv_planarEmbedding]
    ext k; fin_cases k <;> simp [planarEmbeddingCLM]
  have ht1 : paramTangent (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0]) ξ 1 =
      EuclideanSpace.single (1 : Fin 3) 1 := by
    rw [paramTangent_def, fderiv_planarEmbedding]
    ext k; fin_cases k <;> simp [planarEmbeddingCLM]
  have hnc : normalCross (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0]) ξ =
      EuclideanSpace.single (2 : Fin 3) 1 := by
    rw [normalCross_def, ht0, ht1]
    ext k; fin_cases k <;> simp [cross_apply]
  rw [surfaceAreaElement_def, hnc]
  simp [EuclideanSpace.single]

/-- **Area-formula witness.** For any measurable set `E ⊆ ℝ²`, the `2`-dimensional Euclidean
Hausdorff measure of the planar image of `E` under `(u, v) ↦ (u, v, 0)` equals `volume E`. -/
theorem euclideanHausdorffMeasure_image_planarEmbedding {E : Set ℝ²} (hE : MeasurableSet E) :
    μHE[2] ((fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0]) '' E) = volume E := by
  have hdiff : ∀ ξ ∈ E, DifferentiableAt ℝ (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0]) ξ := fun ξ _ ↦ by
    rw [planarEmbedding_eq_clm]
    exact planarEmbeddingCLM.differentiableAt
  have hreg : ∀ ξ ∈ E, surfaceAreaElement (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0]) ξ ≠ 0 :=
    fun ξ _ ↦ by simp [surfaceAreaElement_planarEmbedding]
  have hinj : Set.InjOn (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0]) E := fun p _ q _ hpq ↦ by
    ext i
    fin_cases i
    · simpa using congrArg (fun x : ℝ³ ↦ x 0) hpq
    · simpa using congrArg (fun x : ℝ³ ↦ x 1) hpq
  rw [euclideanHausdorffMeasure_image_eq_lintegral_surfaceAreaElement hE hdiff hreg hinj]
  simp [surfaceAreaElement_planarEmbedding]

end Witnesses

end ParametricSurface

end
