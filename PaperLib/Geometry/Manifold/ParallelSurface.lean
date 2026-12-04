module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.TubularVolume

/-!
# Parallel Surfaces, Shift Tensors, Tubular Maps, and Curvature Discriminants

Local extrinsic differential geometry of parallel (equidistant) surfaces in $\mathbb{R}^3$ built
on `PaperLib.Geometry.DifferentialGeometry.ParametricSurface`:

1. **Mixed curvature and Weingarten derivative**: `ParametricSurface.mixedCurvature` ($b = -W =
   I^{-1} I\!I$), its trace (`2 * meanCurvature`) and determinant (`gaussCurvature`), and the
   Weingarten derivative `hasFDerivAt_unitNormal_apply_single` / `fderiv_unitNormal_apply` of
   `unitNormal` at any `C²` regular point.
2. **Parallel surface, shift tensor, and shifter**: `ParametricSurface.parallelSurface`
   ($\sigma_\zeta = \sigma + \zeta N$), `ParametricSurface.shiftTensor` ($I_2 - \zeta b$),
   `ParametricSurface.shifter` ($\det(I_2 - \zeta b)$), quadratic expansion in $H$ and $K$,
   coordinate tangents, cross-product normal, unit normal, area element, and first fundamental
   form of $\sigma_\zeta$.
3. **Reciprocal shift tensor and inverse metric**: `ParametricSurface.recipShiftTensor`, its
   $2 \times 2$ adjugate representation `recipShiftTensor_eq_adjugate`, and the inverse metric
   transformation `invFirstFundForm_parallelSurface`.
4. **3D tubular map and volume Jacobian**: `ParametricSurface.tubularMap_eq_parallelSurface` and
   the $3 \times 3$ determinant formula `fderiv_tubularMap_det`
   ($\det D\Phi_\sigma = \vartheta_\zeta g_\sigma$).
5. **Real principal-curvature discriminant**: `four_mul_gaussCurvature_sub_trace_sq_nonpos`
   ($4 K - (\mathrm{tr}\, b)^2 \le 0$) and $K \le H^2$ at every `C²` regular point.
6. **Non-vacuity and separating witnesses**: `flatPlaneParam`, `parabolicCylinderParam` at `0`,
   and the hyperbolic saddle `p ↦ (p 0, p 1, (p 0)^2 - (p 1)^2)` at `0`.

## Main declarations

- `ParametricSurface.mixedCurvature`, `ParametricSurface.mixedCurvature_def`,
  `ParametricSurface.mixedCurvature_apply`,
  `ParametricSurface.mixedCurvature_eq_invFirstFundForm_mul_secondFundFormMat`,
  `ParametricSurface.mixedCurvature_trace_eq_two_mul_meanCurvature`,
  `ParametricSurface.mixedCurvature_det_eq_gaussCurvature`,
  `ParametricSurface.mixedCurvature_of_normalCross_eq_zero`,
  `ParametricSurface.hasFDerivAt_unitNormal_apply_single`,
  `ParametricSurface.hasFDerivAt_unitNormal_weingarten`,
  `ParametricSurface.fderiv_unitNormal_apply`.
- `ParametricSurface.parallelSurface`, `ParametricSurface.parallelSurface_zero`,
  `ParametricSurface.shiftTensor`, `ParametricSurface.shiftTensor_zero`,
  `ParametricSurface.shifter`, `ParametricSurface.shifter_zero`,
  `ParametricSurface.shifter_eq_quadratic`, `ParametricSurface.shifter_eq_mean_gauss`,
  `ParametricSurface.paramTangent_parallelSurface`,
  `ParametricSurface.inner_unitNormal_paramTangent_parallelSurface`,
  `ParametricSurface.normalCross_parallelSurface`,
  `ParametricSurface.unitNormal_parallelSurface_of_pos`,
  `ParametricSurface.areaElement_parallelSurface`,
  `ParametricSurface.areaElement_parallelSurface_of_nonneg`,
  `ParametricSurface.surfaceAreaElement_eq_areaElement`,
  `ParametricSurface.surfaceAreaElement_parallelSurface`,
  `ParametricSurface.firstFundForm_parallelSurface`,
  `ParametricSurface.det_firstFundForm_parallelSurface`.
- `ParametricSurface.recipShiftTensor`, `ParametricSurface.recipShiftTensor_eq_adjugate`,
  `ParametricSurface.shiftTensor_mul_recipShiftTensor`,
  `ParametricSurface.recipShiftTensor_mul_shiftTensor`,
  `ParametricSurface.invFirstFundForm_parallelSurface`.
- `ParametricSurface.tubularMap_eq_parallelSurface`, `ParametricSurface.tubularMap_apply`,
  `ParametricSurface.fderiv_tubularMap_det`.
- `ParametricSurface.four_mul_gaussCurvature_sub_trace_sq_nonpos`,
  `ParametricSurface.gaussCurvature_le_meanCurvature_sq`.
- `ParametricSurface.mixedCurvature_flatPlaneParam`, `ParametricSurface.shifter_flatPlaneParam`,
  `ParametricSurface.four_mul_gaussCurvature_sub_trace_sq_flatPlaneParam`,
  `ParametricSurface.mixedCurvature_parabolicCylinderParam_zero`,
  `ParametricSurface.shifter_parabolicCylinderParam_zero`,
  `ParametricSurface.four_mul_gaussCurvature_sub_trace_sq_parabolicCylinderParam_zero`,
  `ParametricSurface.mixedCurvature_trace_saddle_zero`, `ParametricSurface.shifter_saddle_zero`,
  `ParametricSurface.four_mul_gaussCurvature_sub_trace_sq_saddle_zero`.
-/

@[expose] public section

open Function Matrix WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Mixed curvature and Weingarten derivative -/

section MixedCurvature

/-- The **mixed curvature matrix** `b(p) = -W(p) = I(p)⁻¹ II(p)` of a parametrized surface
`σ : ℝ² → ℝ³` at `p`, representing the shape operator with positive sign convention. -/
def mixedCurvature (σ : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  -weingartenMatrix σ p

/-- Defining formula for `ParametricSurface.mixedCurvature`. -/
theorem mixedCurvature_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    mixedCurvature σ p = -weingartenMatrix σ p := rfl

@[simp, grind =]
theorem mixedCurvature_apply (σ : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    mixedCurvature σ p i j = -weingartenMatrix σ p i j := rfl

/-- `mixedCurvature σ p` equals `invFirstFundForm σ p * secondFundFormMat σ p`. -/
theorem mixedCurvature_eq_invFirstFundForm_mul_secondFundFormMat (σ : ℝ² → ℝ³) (p : ℝ²) :
    mixedCurvature σ p = invFirstFundForm σ p * secondFundFormMat σ p := by
  rw [mixedCurvature_def, weingartenMatrix_def, invFirstFundForm_def, Matrix.neg_mul, neg_neg]

/-- The trace of `mixedCurvature σ p` equals `2 * meanCurvature σ p`. -/
theorem mixedCurvature_trace_eq_two_mul_meanCurvature (σ : ℝ² → ℝ³) (p : ℝ²) :
    (mixedCurvature σ p).trace = 2 * meanCurvature σ p := by
  rw [mixedCurvature_def, meanCurvature_def, Matrix.trace_neg]
  ring

/-- The determinant of `mixedCurvature σ p` equals `gaussCurvature σ p`. -/
theorem mixedCurvature_det_eq_gaussCurvature (σ : ℝ² → ℝ³) (p : ℝ²) :
    (mixedCurvature σ p).det = gaussCurvature σ p := by
  rw [mixedCurvature_def, gaussCurvature_def, Matrix.det_neg, Fintype.card_fin, neg_one_pow_two,
    one_mul]

/-- When `normalCross σ p = 0`, `mixedCurvature σ p` vanishes by convention. -/
theorem mixedCurvature_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) :
    mixedCurvature σ p = 0 := by
  rw [mixedCurvature_def, weingartenMatrix_of_normalCross_eq_zero h, neg_zero]

private lemma differentiableAt_paramTangent_here {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (i : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ paramTangent σ q i) p := by
  have h : HasFDerivAt (fun q ↦ paramTangent σ q i)
      ((fderiv ℝ (fderiv ℝ σ) p).flip (EuclideanSpace.single i 1)) p := by
    simpa only [paramTangent_def] using
      hσ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
  exact h.differentiableAt

/-- **Weingarten derivative of the unit normal (coordinate basis vectors).** At a `C²` regular
point (`normalCross σ p ≠ 0`),
`fderiv ℝ (unitNormal σ) p (EuclideanSpace.single α 1) =
  - ∑ μ : Fin 2, mixedCurvature σ p μ α • paramTangent σ p μ`. -/
theorem hasFDerivAt_unitNormal_apply_single {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (α : Fin 2) :
    fderiv ℝ (unitNormal σ) p (EuclideanSpace.single α 1) =
      - ∑ μ : Fin 2, mixedCurvature σ p μ α • paramTangent σ p μ := by
  have hN_diff : DifferentiableAt ℝ (unitNormal σ) p := differentiableAt_unitNormal hσ hnc
  have hnc_cont : ContinuousAt (normalCross σ) p := (differentiableAt_normalCross hσ).continuousAt
  have hev_one :
      (fun q ↦ inner ℝ (unitNormal σ q) (unitNormal σ q)) =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) :=
    (hnc_cont.eventually_ne hnc).mono fun q hq ↦ inner_self_unitNormal_of_ne_zero hq
  have hNN_zero :
      inner ℝ (unitNormal σ p) (fderiv ℝ (unitNormal σ) p (EuclideanSpace.single α 1)) = 0 := by
    have hfd := (hN_diff.hasFDerivAt.inner ℝ hN_diff.hasFDerivAt).fderiv
    have hconst : fderiv ℝ (fun q ↦ inner ℝ (unitNormal σ q) (unitNormal σ q)) p = 0 :=
      (hev_one.fderiv_eq).trans (hasFDerivAt_const (1 : ℝ) p).fderiv
    have heval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single α 1))
      (hfd.symm.trans hconst)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply] at heval
    have hcomm :
        inner ℝ (fderiv ℝ (unitNormal σ) p (EuclideanSpace.single α 1)) (unitNormal σ p) =
          inner ℝ (unitNormal σ p) (fderiv ℝ (unitNormal σ) p (EuclideanSpace.single α 1)) :=
      real_inner_comm _ _
    linarith
  have htang_N : ∀ μ : Fin 2,
      inner ℝ (paramTangent σ p μ) (fderiv ℝ (unitNormal σ) p (EuclideanSpace.single α 1)) =
        -secondFundFormMat σ p μ α := by
    intro μ
    have hzero : (fun q ↦ inner ℝ (paramTangent σ q μ) (unitNormal σ q)) = fun _ ↦ (0 : ℝ) := by
      funext q; exact inner_paramTangent_unitNormal σ q μ
    have hd := ((differentiableAt_paramTangent_here hσ μ).hasFDerivAt.inner ℝ
      hN_diff.hasFDerivAt).fderiv
    have hfd0 : fderiv ℝ (fun q ↦ inner ℝ (paramTangent σ q μ) (unitNormal σ q)) p = 0 := by
      rw [hzero]; exact (hasFDerivAt_const (0 : ℝ) p).fderiv
    have heval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single α 1))
      (hd.symm.trans hfd0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply] at heval
    change inner ℝ (paramTangent σ p μ)
        (fderiv ℝ (unitNormal σ) p (EuclideanSpace.single α 1)) +
      inner ℝ (paramSecondDeriv σ p α μ) (unitNormal σ p) = 0 at heval
    rw [← secondFundFormMat_apply, (secondFundFormMat_isSymm hσ).apply μ α] at heval
    linarith
  set w : ℝ³ :=
    fderiv ℝ (unitNormal σ) p (EuclideanSpace.single α 1) +
      ∑ μ : Fin 2, mixedCurvature σ p μ α • paramTangent σ p μ
  have hw_orth : w ∈ (fderiv ℝ σ p).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_eq_sum_paramTangent, sum_inner]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [real_inner_smul_left]
    have hwμ : inner ℝ (paramTangent σ p μ) w = 0 := by
      rw [inner_add_right, htang_N μ, inner_sum]
      simp only [real_inner_smul_right, ← firstFundForm_apply]
      have hmul :
          (∑ ν : Fin 2, mixedCurvature σ p ν α * firstFundForm σ p μ ν) =
            (firstFundForm σ p * mixedCurvature σ p) μ α := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun ν _ ↦ mul_comm _ _
      rw [hmul, mixedCurvature_eq_invFirstFundForm_mul_secondFundFormMat, ← Matrix.mul_assoc,
        firstFundForm_mul_invFirstFundForm hnc, Matrix.one_mul, neg_add_cancel]
    rw [hwμ, mul_zero]
  have hwN : inner ℝ (unitNormal σ p) w = 0 := by
    rw [inner_add_right, hNN_zero, zero_add, inner_sum]
    exact Finset.sum_eq_zero fun μ _ ↦ by
      rw [real_inner_smul_right, inner_unitNormal_paramTangent, mul_zero]
  have hw0 : w = 0 := by
    have hsmul := eq_smul_unitNormal_of_mem_orthogonal hnc hw_orth
    rw [hwN, zero_smul] at hsmul
    exact hsmul
  exact eq_neg_of_add_eq_zero_left hw0

/-- **Full Fréchet derivative of the unit normal (Weingarten representation).** At a `C²` regular
point (`normalCross σ p ≠ 0`), `unitNormal σ` has Fréchet derivative
`∑ α, (PiLp.proj 2 ℝ _ α).smulRight (-∑ μ, mixedCurvature σ p μ α • paramTangent σ p μ)`. -/
theorem hasFDerivAt_unitNormal_weingarten {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    HasFDerivAt (unitNormal σ)
      (∑ α : Fin 2,
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) α).smulRight
          (- ∑ μ : Fin 2, mixedCurvature σ p μ α • paramTangent σ p μ)) p := by
  have hd := (differentiableAt_unitNormal hσ hnc).hasFDerivAt
  convert hd using 1
  ext v k
  have hv : ∑ α : Fin 2, v α • EuclideanSpace.single α (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  conv_rhs => rw [← hv, map_sum]
  simp [hasFDerivAt_unitNormal_apply_single hσ hnc]

/-- **Directional Weingarten derivative of the unit normal.** At a `C²` regular point
(`normalCross σ p ≠ 0`), for any `v : ℝ²`,
`fderiv ℝ (unitNormal σ) p v =
  - ∑ μ : Fin 2, (∑ α : Fin 2, mixedCurvature σ p μ α * v α) • paramTangent σ p μ`. -/
theorem fderiv_unitNormal_apply {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (v : ℝ²) :
    fderiv ℝ (unitNormal σ) p v =
      - ∑ μ : Fin 2, (∑ α : Fin 2, mixedCurvature σ p μ α * v α) • paramTangent σ p μ := by
  rw [(hasFDerivAt_unitNormal_weingarten hσ hnc).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_neg,
    Finset.sum_neg_distrib, neg_inj]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_smul, mul_comm]

end MixedCurvature

/-! ### Parallel surface, shift tensor, and shifter -/

section ParallelSurface

/-- The **parallel surface** `σ_ζ(p) = σ(p) + ζ • N(p)` at signed normal offset `ζ : ℝ`. -/
def parallelSurface (σ : ℝ² → ℝ³) (ζ : ℝ) (p : ℝ²) : ℝ³ :=
  σ p + ζ • unitNormal σ p

/-- Defining formula for `ParametricSurface.parallelSurface`. -/
theorem parallelSurface_def (σ : ℝ² → ℝ³) (ζ : ℝ) (p : ℝ²) :
    parallelSurface σ ζ p = σ p + ζ • unitNormal σ p := rfl

@[simp, grind =]
theorem parallelSurface_apply (σ : ℝ² → ℝ³) (ζ : ℝ) (p : ℝ²) :
    parallelSurface σ ζ p = σ p + ζ • unitNormal σ p := rfl

/-- At signed normal offset `0`, the parallel surface coincides with `σ`. -/
theorem parallelSurface_zero (σ : ℝ² → ℝ³) :
    parallelSurface σ 0 = σ := by
  funext p; simp

/-- The **shift tensor** `S_σ(p, ζ) = I₂ - ζ • mixedCurvature σ p` governing tangents and
metrics of the parallel surface at normal offset `ζ`. -/
def shiftTensor (σ : ℝ² → ℝ³) (p : ℝ²) (ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 - ζ • mixedCurvature σ p

/-- Defining formula for `ParametricSurface.shiftTensor`. -/
theorem shiftTensor_def (σ : ℝ² → ℝ³) (p : ℝ²) (ζ : ℝ) :
    shiftTensor σ p ζ = 1 - ζ • mixedCurvature σ p := rfl

@[simp]
theorem shiftTensor_apply (σ : ℝ² → ℝ³) (p : ℝ²) (ζ : ℝ) (i j : Fin 2) :
    shiftTensor σ p ζ i j = (if i = j then 1 else 0) - ζ * mixedCurvature σ p i j := by
  simp [shiftTensor_def, Matrix.one_apply]

/-- At signed normal offset `0`, `shiftTensor σ p 0` is the identity matrix. -/
theorem shiftTensor_zero (σ : ℝ² → ℝ³) (p : ℝ²) :
    shiftTensor σ p 0 = 1 := by
  simp [shiftTensor_def]

/-- The **shifter** `ϑ_σ(p, ζ) = det (shiftTensor σ p ζ)` of the parallel surface at normal
offset `ζ`. -/
def shifter (σ : ℝ² → ℝ³) (p : ℝ²) (ζ : ℝ) : ℝ :=
  (shiftTensor σ p ζ).det

/-- Defining formula for `ParametricSurface.shifter`. -/
theorem shifter_def (σ : ℝ² → ℝ³) (p : ℝ²) (ζ : ℝ) :
    shifter σ p ζ = (shiftTensor σ p ζ).det := rfl

/-- At signed normal offset `0`, the shifter equals `1`. -/
theorem shifter_zero (σ : ℝ² → ℝ³) (p : ℝ²) :
    shifter σ p 0 = 1 := by
  rw [shifter_def, shiftTensor_zero, Matrix.det_one]

/-- **Quadratic expansion of the shifter.**
`shifter σ p ζ = 1 - ζ * (mixedCurvature σ p).trace + ζ ^ 2 * gaussCurvature σ p`. -/
theorem shifter_eq_quadratic (σ : ℝ² → ℝ³) (p : ℝ²) (ζ : ℝ) :
    shifter σ p ζ = 1 - ζ * (mixedCurvature σ p).trace + ζ ^ 2 * gaussCurvature σ p := by
  rw [shifter_def, shiftTensor_def, Matrix.det_fin_two, ← mixedCurvature_det_eq_gaussCurvature,
    Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
    Matrix.one_apply_ne one_ne_zero, Matrix.smul_apply, smul_eq_mul, zero_sub]
  ring

/-- **Mean-Gaussian curvature expansion of the shifter.**
`shifter σ p ζ = 1 - 2 * ζ * meanCurvature σ p + ζ ^ 2 * gaussCurvature σ p`. -/
theorem shifter_eq_mean_gauss (σ : ℝ² → ℝ³) (p : ℝ²) (ζ : ℝ) :
    shifter σ p ζ = 1 - 2 * ζ * meanCurvature σ p + ζ ^ 2 * gaussCurvature σ p := by
  rw [shifter_eq_quadratic, mixedCurvature_trace_eq_two_mul_meanCurvature]
  ring

/-- Differentiability of `parallelSurface σ ζ` at a `C²` regular point of `σ`. -/
theorem differentiableAt_parallelSurface {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (ζ : ℝ) :
    DifferentiableAt ℝ (parallelSurface σ ζ) p := by
  have hfun : parallelSurface σ ζ = fun q ↦ σ q + ζ • unitNormal σ q := by
    funext q; rw [parallelSurface_def]
  rw [hfun]
  exact (hσ.differentiableAt (by norm_num)).add ((differentiableAt_unitNormal hσ hnc).const_smul ζ)

/-- **Coordinate tangents of the parallel surface.** At a `C²` regular point
(`normalCross σ p ≠ 0`),
`paramTangent (parallelSurface σ ζ) p α = ∑ ν : Fin 2, shiftTensor σ p ζ ν α • paramTangent σ p ν`.
-/
theorem paramTangent_parallelSurface {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (ζ : ℝ) (α : Fin 2) :
    paramTangent (parallelSurface σ ζ) p α =
      ∑ ν : Fin 2, shiftTensor σ p ζ ν α • paramTangent σ p ν := by
  have hfun : parallelSurface σ ζ = fun q ↦ σ q + ζ • unitNormal σ q := by
    funext q; rw [parallelSurface_def]
  have hf :
      HasFDerivAt (parallelSurface σ ζ)
        (fderiv ℝ σ p + ζ • fderiv ℝ (unitNormal σ) p) p := by
    rw [hfun]
    exact (hσ.differentiableAt (by norm_num)).hasFDerivAt.add
      ((differentiableAt_unitNormal hσ hnc).hasFDerivAt.const_smul ζ)
  rw [paramTangent_def, hf.fderiv, add_apply, smul_apply,
    ← paramTangent_def, hasFDerivAt_unitNormal_apply_single hσ hnc α, smul_neg, Finset.smul_sum,
    ← sub_eq_add_neg]
  have hsingle :
      paramTangent σ p α =
        ∑ ν : Fin 2, (if ν = α then (1 : ℝ) else 0) • paramTangent σ p ν := by
    fin_cases α <;> simp
  conv_lhs => rw [hsingle]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [shiftTensor_apply, sub_smul, smul_smul]

/-- Every coordinate tangent vector of `parallelSurface σ ζ` at a `C²` regular point is
orthogonal to `unitNormal σ p`. -/
theorem inner_unitNormal_paramTangent_parallelSurface {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (ζ : ℝ) (α : Fin 2) :
    inner ℝ (unitNormal σ p) (paramTangent (parallelSurface σ ζ) p α) = 0 := by
  rw [paramTangent_parallelSurface hσ hnc ζ α, inner_sum]
  exact Finset.sum_eq_zero fun ν _ ↦ by
    rw [real_inner_smul_right, inner_unitNormal_paramTangent, mul_zero]

/-- **Cross-product normal of the parallel surface.** At a `C²` regular point
(`normalCross σ p ≠ 0`), `normalCross (parallelSurface σ ζ) p = shifter σ p ζ • normalCross σ p`.
-/
theorem normalCross_parallelSurface {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (ζ : ℝ) :
    normalCross (parallelSurface σ ζ) p = shifter σ p ζ • normalCross σ p := by
  have h0 : paramTangent (parallelSurface σ ζ) p 0 =
      shiftTensor σ p ζ 0 0 • paramTangent σ p 0 +
        shiftTensor σ p ζ 1 0 • paramTangent σ p 1 := by
    rw [paramTangent_parallelSurface hσ hnc ζ 0, Fin.sum_univ_two]
  have h1 : paramTangent (parallelSurface σ ζ) p 1 =
      shiftTensor σ p ζ 0 1 • paramTangent σ p 0 +
        shiftTensor σ p ζ 1 1 • paramTangent σ p 1 := by
    rw [paramTangent_parallelSurface hσ hnc ζ 1, Fin.sum_univ_two]
  rw [normalCross_def, normalCross_def, h0, h1, shifter_def, Matrix.det_fin_two]
  ext k; fin_cases k <;> simp [cross_apply] <;> ring

/-- When `shifter σ p ζ > 0` at a `C²` regular point, the parallel surface has the same unit
normal as `σ`. -/
theorem unitNormal_parallelSurface_of_pos {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) {ζ : ℝ} (hs : 0 < shifter σ p ζ) :
    unitNormal (parallelSurface σ ζ) p = unitNormal σ p := by
  rw [unitNormal_def, unitNormal_def, normalCross_parallelSurface hσ hnc ζ, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs, mul_inv, smul_smul, mul_assoc,
    mul_comm (‖normalCross σ p‖⁻¹), ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

/-- When `shifter σ p ζ < 0` at a `C²` regular point, the parallel surface has the opposite unit
normal `-unitNormal σ p`. -/
theorem unitNormal_parallelSurface_of_neg {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) {ζ : ℝ} (hs : shifter σ p ζ < 0) :
    unitNormal (parallelSurface σ ζ) p = -unitNormal σ p := by
  rw [unitNormal_def, unitNormal_def, normalCross_parallelSurface hσ hnc ζ, norm_smul,
    Real.norm_eq_abs, abs_of_neg hs, mul_inv, inv_neg, neg_mul, neg_smul, smul_smul, mul_assoc,
    mul_comm (‖normalCross σ p‖⁻¹), ← mul_assoc, inv_mul_cancel₀ hs.ne, one_mul]

/-- **Area element of the parallel surface.** At a `C²` regular point (`normalCross σ p ≠ 0`),
`areaElement (parallelSurface σ ζ) p = |shifter σ p ζ| * areaElement σ p`. -/
theorem areaElement_parallelSurface {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (ζ : ℝ) :
    areaElement (parallelSurface σ ζ) p = |shifter σ p ζ| * areaElement σ p := by
  rw [areaElement_eq_norm_normalCross, areaElement_eq_norm_normalCross,
    normalCross_parallelSurface hσ hnc ζ, norm_smul, Real.norm_eq_abs]

/-- **Area element of the parallel surface (nonnegative shifter).** When `0 ≤ shifter σ p ζ` at a
`C²` regular point, `areaElement (parallelSurface σ ζ) p = shifter σ p ζ * areaElement σ p`. -/
theorem areaElement_parallelSurface_of_nonneg {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) {ζ : ℝ} (hs : 0 ≤ shifter σ p ζ) :
    areaElement (parallelSurface σ ζ) p = shifter σ p ζ * areaElement σ p := by
  rw [areaElement_parallelSurface hσ hnc ζ, abs_of_nonneg hs]

/-- Bridge between `ParametricSurface.surfaceAreaElement` and `ParametricSurface.areaElement`. -/
theorem surfaceAreaElement_eq_areaElement (σ : ℝ² → ℝ³) (p : ℝ²) :
    surfaceAreaElement σ p = areaElement σ p := by
  rw [surfaceAreaElement_def, areaElement_eq_norm_normalCross]

/-- **Surface area element of the parallel surface.** At a `C²` regular point
(`normalCross σ p ≠ 0`),
`surfaceAreaElement (parallelSurface σ ζ) p = |shifter σ p ζ| * surfaceAreaElement σ p`. -/
theorem surfaceAreaElement_parallelSurface {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (ζ : ℝ) :
    surfaceAreaElement (parallelSurface σ ζ) p = |shifter σ p ζ| * surfaceAreaElement σ p := by
  rw [surfaceAreaElement_eq_areaElement, surfaceAreaElement_eq_areaElement,
    areaElement_parallelSurface hσ hnc ζ]

/-- **First fundamental form of the parallel surface.** At a `C²` regular point
(`normalCross σ p ≠ 0`), `firstFundForm (parallelSurface σ ζ) p` equals
`(shiftTensor σ p ζ)ᵀ * firstFundForm σ p * shiftTensor σ p ζ`. -/
theorem firstFundForm_parallelSurface {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (ζ : ℝ) :
    firstFundForm (parallelSurface σ ζ) p =
      (shiftTensor σ p ζ)ᵀ * firstFundForm σ p * shiftTensor σ p ζ := by
  ext i j
  rw [firstFundForm_apply, paramTangent_parallelSurface hσ hnc ζ i,
    paramTangent_parallelSurface hσ hnc ζ j]
  simp only [Fin.sum_univ_two, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, firstFundForm_apply]
  ring

/-- **Determinant of the parallel first fundamental form.** At a `C²` regular point
(`normalCross σ p ≠ 0`),
`(firstFundForm (parallelSurface σ ζ) p).det = (shifter σ p ζ) ^ 2 * (firstFundForm σ p).det`. -/
theorem det_firstFundForm_parallelSurface {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (ζ : ℝ) :
    (firstFundForm (parallelSurface σ ζ) p).det =
      (shifter σ p ζ) ^ 2 * (firstFundForm σ p).det := by
  rw [firstFundForm_parallelSurface hσ hnc ζ, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, ← shifter_def]
  ring

end ParallelSurface

/-! ### Reciprocal shift tensor and inverse metric -/

section ReciprocalShiftTensor

/-- The **reciprocal shift tensor** `(shiftTensor σ p ζ)⁻¹` (`0` when singular). -/
def recipShiftTensor (σ : ℝ² → ℝ³) (p : ℝ²) (ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (shiftTensor σ p ζ)⁻¹

/-- Defining formula for `ParametricSurface.recipShiftTensor`. -/
theorem recipShiftTensor_def (σ : ℝ² → ℝ³) (p : ℝ²) (ζ : ℝ) :
    recipShiftTensor σ p ζ = (shiftTensor σ p ζ)⁻¹ := rfl

/-- At signed normal offset `0`, the reciprocal shift tensor is the identity matrix. -/
theorem recipShiftTensor_zero (σ : ℝ² → ℝ³) (p : ℝ²) :
    recipShiftTensor σ p 0 = 1 := by
  rw [recipShiftTensor_def, shiftTensor_zero, inv_one]

/-- When `shifter σ p ζ ≠ 0`, `shiftTensor σ p ζ * recipShiftTensor σ p ζ = 1`. -/
theorem shiftTensor_mul_recipShiftTensor {σ : ℝ² → ℝ³} {p : ℝ²} {ζ : ℝ}
    (hs : shifter σ p ζ ≠ 0) :
    shiftTensor σ p ζ * recipShiftTensor σ p ζ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [← shifter_def]; exact hs.isUnit)

/-- When `shifter σ p ζ ≠ 0`, `recipShiftTensor σ p ζ * shiftTensor σ p ζ = 1`. -/
theorem recipShiftTensor_mul_shiftTensor {σ : ℝ² → ℝ³} {p : ℝ²} {ζ : ℝ}
    (hs : shifter σ p ζ ≠ 0) :
    recipShiftTensor σ p ζ * shiftTensor σ p ζ = 1 :=
  Matrix.nonsing_inv_mul _ (by rw [← shifter_def]; exact hs.isUnit)

/-- **Adjugate formula for the reciprocal shift tensor.** Whenever `shifter σ p ζ ≠ 0`,
`recipShiftTensor σ p ζ` equals
`(shifter σ p ζ)⁻¹ • ((1 - ζ * (mixedCurvature σ p).trace) • 1 + ζ • mixedCurvature σ p)`. -/
theorem recipShiftTensor_eq_adjugate {σ : ℝ² → ℝ³} {p : ℝ²} {ζ : ℝ}
    (hs : shifter σ p ζ ≠ 0) :
    recipShiftTensor σ p ζ =
      (shifter σ p ζ)⁻¹ •
        ((1 - ζ * (mixedCurvature σ p).trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ζ • mixedCurvature σ p) := by
  rw [recipShiftTensor_def]
  refine Matrix.inv_eq_left_inv ?_
  have hmul :
      ((1 - ζ * (mixedCurvature σ p).trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ζ • mixedCurvature σ p) *
        shiftTensor σ p ζ =
      shifter σ p ζ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [shifter_eq_quadratic, ← mixedCurvature_det_eq_gaussCurvature]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two, shiftTensor_apply] <;>
      ring
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- **Inverse first fundamental form of the parallel surface.** At a `C²` regular point with
`shifter σ p ζ ≠ 0`, `invFirstFundForm (parallelSurface σ ζ) p` equals
`recipShiftTensor σ p ζ * invFirstFundForm σ p * (recipShiftTensor σ p ζ)ᵀ`. -/
theorem invFirstFundForm_parallelSurface {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) {ζ : ℝ} (hs : shifter σ p ζ ≠ 0) :
    invFirstFundForm (parallelSurface σ ζ) p =
      recipShiftTensor σ p ζ * invFirstFundForm σ p * (recipShiftTensor σ p ζ)ᵀ := by
  rw [invFirstFundForm_def]
  refine Matrix.inv_eq_left_inv ?_
  have hRT : (recipShiftTensor σ p ζ)ᵀ * (shiftTensor σ p ζ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, shiftTensor_mul_recipShiftTensor hs, Matrix.transpose_one]
  rw [firstFundForm_parallelSurface hσ hnc ζ]
  calc
    (recipShiftTensor σ p ζ * invFirstFundForm σ p * (recipShiftTensor σ p ζ)ᵀ) *
        ((shiftTensor σ p ζ)ᵀ * firstFundForm σ p * shiftTensor σ p ζ)
      = recipShiftTensor σ p ζ * (invFirstFundForm σ p *
          (((recipShiftTensor σ p ζ)ᵀ * (shiftTensor σ p ζ)ᵀ) * firstFundForm σ p)) *
          shiftTensor σ p ζ := by simp only [Matrix.mul_assoc]
    _ = recipShiftTensor σ p ζ * (invFirstFundForm σ p * firstFundForm σ p) *
          shiftTensor σ p ζ := by rw [hRT, Matrix.one_mul]
    _ = recipShiftTensor σ p ζ * shiftTensor σ p ζ := by
          rw [invFirstFundForm_mul_firstFundForm hnc, Matrix.mul_one]
    _ = 1 := recipShiftTensor_mul_shiftTensor hs

end ReciprocalShiftTensor

/-! ### 3D tubular map and volume Jacobian -/

section TubularMap

/-- The 3D tubular map `tubularMap σ x` from `TubularVolume` agrees with `parallelSurface σ (x 2)`
evaluated at `(x 0, x 1)`. -/
theorem tubularMap_eq_parallelSurface (σ : ℝ² → ℝ³) (x : ℝ³) :
    tubularMap σ x = parallelSurface σ (x 2) (toLp 2 ![x 0, x 1]) := rfl

@[simp, grind =]
theorem tubularMap_apply (σ : ℝ² → ℝ³) (x : ℝ³) :
    tubularMap σ x = parallelSurface σ (x 2) (toLp 2 ![x 0, x 1]) := rfl

private def projTwoCLM : ℝ³ →L[ℝ] ℝ² :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0).smulRight
      (EuclideanSpace.single (0 : Fin 2) 1) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).smulRight
      (EuclideanSpace.single (1 : Fin 2) 1)

private lemma projTwoCLM_apply (x : ℝ³) :
    projTwoCLM x = toLp 2 ![x 0, x 1] := by
  ext i; fin_cases i <;> simp [projTwoCLM]

private def coordTwoCLM : ℝ³ →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2

private lemma hasFDerivAt_tubularMap_aux {σ : ℝ² → ℝ³} {x : ℝ³}
    (hσ : ContDiffAt ℝ 2 σ (toLp 2 ![x 0, x 1]))
    (hnc : normalCross σ (toLp 2 ![x 0, x 1]) ≠ 0) :
    HasFDerivAt (tubularMap σ)
      ((fderiv ℝ σ (toLp 2 ![x 0, x 1])).comp projTwoCLM +
        ((x 2) • ((fderiv ℝ (unitNormal σ) (toLp 2 ![x 0, x 1])).comp projTwoCLM) +
          coordTwoCLM.smulRight (unitNormal σ (toLp 2 ![x 0, x 1])))) x := by
  have hfun : tubularMap σ =
      fun y ↦ σ (projTwoCLM y) + coordTwoCLM y • unitNormal σ (projTwoCLM y) := by
    funext y; rw [tubularMap_eq_parallelSurface, parallelSurface_def, projTwoCLM_apply]; rfl
  have hpx : projTwoCLM x = toLp 2 ![x 0, x 1] := projTwoCLM_apply x
  have hσ_diff : DifferentiableAt ℝ σ (projTwoCLM x) := by
    rw [hpx]; exact hσ.differentiableAt (by norm_num)
  have hN_diff : DifferentiableAt ℝ (unitNormal σ) (projTwoCLM x) := by
    rw [hpx]; exact differentiableAt_unitNormal hσ hnc
  have hσ_comp :
      HasFDerivAt (fun y ↦ σ (projTwoCLM y))
        ((fderiv ℝ σ (toLp 2 ![x 0, x 1])).comp projTwoCLM) x := by
    have h := hσ_diff.hasFDerivAt.comp x projTwoCLM.hasFDerivAt
    rwa [hpx] at h
  have hN_comp :
      HasFDerivAt (fun y ↦ unitNormal σ (projTwoCLM y))
        ((fderiv ℝ (unitNormal σ) (toLp 2 ![x 0, x 1])).comp projTwoCLM) x := by
    have h := hN_diff.hasFDerivAt.comp x projTwoCLM.hasFDerivAt
    rwa [hpx] at h
  have hsmul :
      HasFDerivAt (fun y ↦ coordTwoCLM y • unitNormal σ (projTwoCLM y))
        ((x 2) • ((fderiv ℝ (unitNormal σ) (toLp 2 ![x 0, x 1])).comp projTwoCLM) +
          coordTwoCLM.smulRight (unitNormal σ (toLp 2 ![x 0, x 1]))) x := by
    have h := coordTwoCLM.hasFDerivAt.smul hN_comp
    rwa [hpx] at h
  rw [hfun]
  exact hσ_comp.add hsmul

/-- Differentiability of `tubularMap σ` at `x` when `toLp 2 ![x 0, x 1]` is a `C²` regular
point. -/
theorem differentiableAt_tubularMap {σ : ℝ² → ℝ³} {x : ℝ³}
    (hσ : ContDiffAt ℝ 2 σ (toLp 2 ![x 0, x 1]))
    (hnc : normalCross σ (toLp 2 ![x 0, x 1]) ≠ 0) :
    DifferentiableAt ℝ (tubularMap σ) x :=
  (hasFDerivAt_tubularMap_aux hσ hnc).differentiableAt

/-- Directional derivative of `tubularMap σ` at a `C²` regular base point. -/
theorem fderiv_tubularMap_apply {σ : ℝ² → ℝ³} {x : ℝ³}
    (hσ : ContDiffAt ℝ 2 σ (toLp 2 ![x 0, x 1]))
    (hnc : normalCross σ (toLp 2 ![x 0, x 1]) ≠ 0) (v : ℝ³) :
    fderiv ℝ (tubularMap σ) x v =
      fderiv ℝ σ (toLp 2 ![x 0, x 1]) (toLp 2 ![v 0, v 1]) +
        x 2 • fderiv ℝ (unitNormal σ) (toLp 2 ![x 0, x 1]) (toLp 2 ![v 0, v 1]) +
        v 2 • unitNormal σ (toLp 2 ![x 0, x 1]) := by
  rw [(hasFDerivAt_tubularMap_aux hσ hnc).fderiv, add_apply, add_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, projTwoCLM_apply]
  change _ + (_ + v 2 • _) = _
  abel

private lemma fderiv_tubularMap_single_zero_or_one {σ : ℝ² → ℝ³} {x : ℝ³}
    (hσ : ContDiffAt ℝ 2 σ (toLp 2 ![x 0, x 1]))
    (hnc : normalCross σ (toLp 2 ![x 0, x 1]) ≠ 0) (α : Fin 2) :
    fderiv ℝ (tubularMap σ) x (EuclideanSpace.single (Fin.castSucc α) 1) =
      paramTangent (parallelSurface σ (x 2)) (toLp 2 ![x 0, x 1]) α := by
  let p : ℝ² := toLp 2 ![x 0, x 1]
  have hp : toLp 2 ![(EuclideanSpace.single (Fin.castSucc α) (1 : ℝ) : ℝ³) 0,
      (EuclideanSpace.single (Fin.castSucc α) (1 : ℝ) : ℝ³) 1] =
      EuclideanSpace.single α 1 := by
    ext i; fin_cases α <;> fin_cases i <;> simp
  have hc : (EuclideanSpace.single (Fin.castSucc α) (1 : ℝ) : ℝ³) 2 = 0 := by
    fin_cases α <;> simp
  rw [fderiv_tubularMap_apply hσ hnc, hp, hc, zero_smul, add_zero, ← paramTangent_def]
  change paramTangent σ p α + x 2 • fderiv ℝ (unitNormal σ) p (EuclideanSpace.single α 1) =
    paramTangent (parallelSurface σ (x 2)) p α
  rw [hasFDerivAt_unitNormal_apply_single hσ hnc α,
    paramTangent_parallelSurface hσ hnc (x 2) α, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [shiftTensor_apply, smul_neg, neg_add_rev, smul_add, sub_smul, smul_smul]
  fin_cases α <;> simp <;> abel

/-- **3D Jacobian determinant of the tubular map.** At any `x : ℝ³` whose base projection
`p := toLp 2 ![x 0, x 1]` is a `C²` regular point of `σ`, the `3 × 3` determinant of
`fderiv ℝ (tubularMap σ) x` in the standard orthonormal basis `EuclideanSpace.basisFun (Fin 3) ℝ`
equals `shifter σ p (x 2) * areaElement σ p`. -/
theorem fderiv_tubularMap_det {σ : ℝ² → ℝ³} {x : ℝ³}
    (hσ : ContDiffAt ℝ 2 σ (toLp 2 ![x 0, x 1]))
    (hnc : normalCross σ (toLp 2 ![x 0, x 1]) ≠ 0) :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (LinearMap.toMatrix b b (fderiv ℝ (tubularMap σ) x : ℝ³ →ₗ[ℝ] ℝ³)).det =
      shifter σ (toLp 2 ![x 0, x 1]) (x 2) * areaElement σ (toLp 2 ![x 0, x 1]) := by
  intro b
  let p : ℝ² := toLp 2 ![x 0, x 1]
  have hcol0 : fderiv ℝ (tubularMap σ) x (EuclideanSpace.single (0 : Fin 3) 1) =
      paramTangent (parallelSurface σ (x 2)) p 0 :=
    fderiv_tubularMap_single_zero_or_one hσ hnc 0
  have hcol1 : fderiv ℝ (tubularMap σ) x (EuclideanSpace.single (1 : Fin 3) 1) =
      paramTangent (parallelSurface σ (x 2)) p 1 :=
    fderiv_tubularMap_single_zero_or_one hσ hnc 1
  have hcol2 : fderiv ℝ (tubularMap σ) x (EuclideanSpace.single (2 : Fin 3) 1) =
      unitNormal σ p := by
    have hp2 : toLp 2 ![(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : ℝ³) 0,
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : ℝ³) 1] = (0 : ℝ²) := by
      ext i; fin_cases i <;> simp
    have hc2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : ℝ³) 2 = 1 := by simp
    rw [fderiv_tubularMap_apply hσ hnc, hp2, hc2, map_zero, map_zero, smul_zero, add_zero,
      zero_add, one_smul]
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b b (fderiv ℝ (tubularMap σ) x : ℝ³ →ₗ[ℝ] ℝ³) i j =
        (fderiv ℝ (tubularMap σ) x (EuclideanSpace.single j 1)) i := by
    intro i j
    simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hcross_inner : ∀ u v w : ℝ³,
      inner ℝ (toLp 2 (ofLp u ⨯₃ ofLp v)) w =
        (u 1 * v 2 - u 2 * v 1) * w 0 + (u 2 * v 0 - u 0 * v 2) * w 1 +
          (u 0 * v 1 - u 1 * v 0) * w 2 := by
    intro u v w
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, cross_apply]
    ring
  have htriple :
      (LinearMap.toMatrix b b (fderiv ℝ (tubularMap σ) x : ℝ³ →ₗ[ℝ] ℝ³)).det =
        inner ℝ (normalCross (parallelSurface σ (x 2)) p) (unitNormal σ p) := by
    rw [Matrix.det_fin_three, normalCross_def, hcross_inner]
    simp only [hentry, hcol0, hcol1, hcol2]
    ring
  rw [htriple, normalCross_parallelSurface hσ hnc (x 2), real_inner_smul_left, unitNormal_def,
    real_inner_smul_right, real_inner_self_eq_norm_sq, ← areaElement_eq_norm_normalCross]
  have harea_ne : areaElement σ p ≠ 0 := (areaElement_ne_zero_iff σ p).mpr hnc
  dsimp only [p] at harea_ne ⊢
  field_simp [harea_ne]

end TubularMap

/-! ### Real principal-curvature discriminant nonpositivity -/

section Discriminant

private lemma two_by_two_discriminant_identity (u v w a c d : ℝ) :
    u ^ 2 * ((v * a - 2 * w * c + u * d) ^ 2 - 4 * (u * v - w ^ 2) * (a * d - c ^ 2)) =
      (u * (u * d - v * a) - 2 * w * (u * c - w * a)) ^ 2 +
        4 * (u * v - w ^ 2) * (u * c - w * a) ^ 2 := by
  ring

/-- **Real principal-curvature discriminant nonpositivity.** At any `C²` regular point of any
parametrized surface `σ : ℝ² → ℝ³`, `4 * gaussCurvature σ p - (mixedCurvature σ p).trace ^ 2 ≤ 0`.
-/
theorem four_mul_gaussCurvature_sub_trace_sq_nonpos {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    4 * gaussCurvature σ p - (mixedCurvature σ p).trace ^ 2 ≤ 0 := by
  set I := firstFundForm σ p
  set II := secondFundFormMat σ p
  set u := I 0 0
  set v := I 1 1
  set w := I 0 1
  set a := II 0 0
  set c := II 0 1
  set d := II 1 1
  have hI_symm : I 1 0 = w := (firstFundForm_isSymm σ p).apply 0 1
  have hII_symm : II 1 0 = c := (secondFundFormMat_isSymm hσ).apply 0 1
  have hI_posDef : I.PosDef := (firstFundForm_posDef_iff_normalCross_ne_zero σ p).mpr hnc
  have hu_pos : 0 < u := by
    simpa [u] using hI_posDef.2 (x := Finsupp.single 0 1) (Finsupp.single_ne_zero.mpr one_ne_zero)
  have hdetI_eq : I.det = u * v - w ^ 2 := by
    rw [Matrix.det_fin_two, hI_symm]; change u * v - w * w = _; ring
  have hdetI_pos : 0 < u * v - w ^ 2 := by
    rw [← hdetI_eq]
    exact (firstFundForm_det_pos_iff σ p).mpr hnc
  have hK : gaussCurvature σ p = (a * d - c ^ 2) / (u * v - w ^ 2) := by
    rw [gaussCurvature_eq_det_div hnc, hdetI_eq, Matrix.det_fin_two]
    change (II 0 0 * II 1 1 - II 0 1 * II 1 0) / (u * v - w ^ 2) = _
    rw [hII_symm]
    change (a * d - c * c) / (u * v - w ^ 2) = _
    ring
  have htr : (mixedCurvature σ p).trace = (v * a - 2 * w * c + u * d) / (u * v - w ^ 2) := by
    rw [mixedCurvature_eq_invFirstFundForm_mul_secondFundFormMat, invFirstFundForm_def,
      Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_fin_two, Matrix.adjugate_fin_two, hdetI_eq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (u * v - w ^ 2)⁻¹ * (I 1 1 * II 0 0 + -I 0 1 * II 1 0 + (-I 1 0 * II 0 1 +
      I 0 0 * II 1 1)) = _
    rw [hI_symm, hII_symm]
    change (u * v - w ^ 2)⁻¹ * (v * a + -w * c + (-w * c + u * d)) = _
    rw [div_eq_inv_mul]
    congr 1
    ring
  have hnum_nonneg :
      0 ≤ (v * a - 2 * w * c + u * d) ^ 2 - 4 * (u * v - w ^ 2) * (a * d - c ^ 2) := by
    have hsq_nonneg :
        0 ≤ u ^ 2 * ((v * a - 2 * w * c + u * d) ^ 2 - 4 * (u * v - w ^ 2) * (a * d - c ^ 2)) := by
      rw [two_by_two_discriminant_identity]
      positivity
    exact nonneg_of_mul_nonneg_right hsq_nonneg (sq_pos_of_pos hu_pos)
  rw [hK, htr]
  have hfrac :
      4 * ((a * d - c ^ 2) / (u * v - w ^ 2)) -
          ((v * a - 2 * w * c + u * d) / (u * v - w ^ 2)) ^ 2 =
        -((v * a - 2 * w * c + u * d) ^ 2 - 4 * (u * v - w ^ 2) * (a * d - c ^ 2)) /
          (u * v - w ^ 2) ^ 2 := by
    field_simp [hdetI_pos.ne']
    ring
  rw [hfrac]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum_nonneg) (sq_nonneg _)

/-- **Euler inequality `K ≤ H²`.** At any `C²` regular point of any parametrized surface
`σ : ℝ² → ℝ³`, `gaussCurvature σ p ≤ meanCurvature σ p ^ 2`. -/
private theorem gaussCurvature_le_meanCurvature_sq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    gaussCurvature σ p ≤ meanCurvature σ p ^ 2 := by
  have h := four_mul_gaussCurvature_sub_trace_sq_nonpos hσ hnc
  rw [mixedCurvature_trace_eq_two_mul_meanCurvature] at h
  linarith

end Discriminant

/-! ### Non-vacuity and separating witnesses -/

section Witnesses

private def flatPlaneCLM : ℝ² →L[ℝ] ℝ³ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (EuclideanSpace.single (0 : Fin 3) 1) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (EuclideanSpace.single (1 : Fin 3) 1)

private lemma flatPlaneParam_eq_clm :
    flatPlaneParam = (flatPlaneCLM : ℝ² → ℝ³) := by
  funext p; ext k; fin_cases k <;> simp [flatPlaneParam_def, flatPlaneCLM]

private lemma paramTangent_flatPlaneParam_here (q : ℝ²) (i : Fin 2) :
    paramTangent flatPlaneParam q i =
      if i = 0 then EuclideanSpace.single (0 : Fin 3) 1
      else EuclideanSpace.single (1 : Fin 3) 1 := by
  rw [paramTangent_def, flatPlaneParam_eq_clm, flatPlaneCLM.hasFDerivAt.fderiv]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [flatPlaneCLM]

private lemma unitNormal_flatPlaneParam (p : ℝ²) :
    unitNormal flatPlaneParam p = EuclideanSpace.single (2 : Fin 3) 1 := by
  have hnc : normalCross flatPlaneParam p = EuclideanSpace.single (2 : Fin 3) 1 := by
    rw [normalCross_def, paramTangent_flatPlaneParam_here, paramTangent_flatPlaneParam_here]
    ext k; fin_cases k <;> simp [cross_apply]
  rw [unitNormal_def, hnc]
  simp [EuclideanSpace.single]

/-- On the flat plane, `mixedCurvature flatPlaneParam p` vanishes identically. -/
theorem mixedCurvature_flatPlaneParam (p : ℝ²) :
    mixedCurvature flatPlaneParam p = 0 := by
  have hII : secondFundFormMat flatPlaneParam p = 0 := by
    ext i j
    have hconst : (fun q ↦ paramTangent flatPlaneParam q j) =
        fun _ ↦ if j = 0 then EuclideanSpace.single (0 : Fin 3) 1
          else EuclideanSpace.single (1 : Fin 3) 1 :=
      funext fun q ↦ paramTangent_flatPlaneParam_here q j
    rw [secondFundFormMat_apply, paramSecondDeriv_def, hconst, fderiv_const_apply]
    simp
  rw [mixedCurvature_eq_invFirstFundForm_mul_secondFundFormMat, hII, Matrix.mul_zero]

/-- On the flat plane, the shifter is identically `1`. -/
theorem shifter_flatPlaneParam (p : ℝ²) (ζ : ℝ) :
    shifter flatPlaneParam p ζ = 1 := by
  rw [shifter_def, shiftTensor_def, mixedCurvature_flatPlaneParam, smul_zero, sub_zero,
    Matrix.det_one]

/-- On the flat plane, the principal-curvature discriminant vanishes identically. -/
theorem four_mul_gaussCurvature_sub_trace_sq_flatPlaneParam (p : ℝ²) :
    4 * gaussCurvature flatPlaneParam p - (mixedCurvature flatPlaneParam p).trace ^ 2 = 0 := by
  rw [← mixedCurvature_det_eq_gaussCurvature, mixedCurvature_flatPlaneParam, Matrix.det_zero,
    Matrix.trace_zero]
  norm_num

/-- Explicit parallel surface of the flat plane at signed offset `ζ`. -/
theorem parallelSurface_flatPlaneParam (ζ : ℝ) (p : ℝ²) :
    parallelSurface flatPlaneParam ζ p = toLp 2 ![p 0, p 1, ζ] := by
  rw [parallelSurface_def, flatPlaneParam_def, unitNormal_flatPlaneParam]
  ext k; fin_cases k <;> simp

/-- On the flat plane, the 3D tubular map is the identity on `ℝ³`. -/
theorem tubularMap_flatPlaneParam (x : ℝ³) :
    tubularMap flatPlaneParam x = x := by
  rw [tubularMap_eq_parallelSurface, parallelSurface_flatPlaneParam]
  ext k; fin_cases k <;> simp

private lemma fderiv_parabolicCylinderParam_here (q : ℝ²) :
    fderiv ℝ parabolicCylinderParam q =
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) +
        ((q 0 • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (2 : Fin 3) 1)) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hfun : parabolicCylinderParam = fun p ↦
      P0 p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        P1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        ((1 / 2 : ℝ) * (P0 p * P0 p)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext p; ext k; fin_cases k <;> simp [parabolicCylinderParam_def, P0, P1, sq]
  have h0 := (P0.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := (P1.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have hq0 : HasFDerivAt (fun p ↦ (1 / 2 : ℝ) * (P0 p * P0 p)) (q 0 • P0) q := by
    convert ((P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q))).const_mul (1 / 2 : ℝ) using 1
    ext v; simp [P0]; ring
  rw [hfun,
    ((h0.fun_add h1).fun_add (hq0.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).fderiv]

private lemma paramSecondDeriv_parabolicCylinderParam_zero (i j : Fin 2) :
    paramSecondDeriv parabolicCylinderParam 0 i j =
      if i = 0 ∧ j = 0 then EuclideanSpace.single (2 : Fin 3) 1 else 0 := by
  rw [paramSecondDeriv_def]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hpt : ∀ r j, paramTangent parabolicCylinderParam r j =
      if j = 0 then e0 + P0 r • e2 else e1 := by
    intro r k
    rw [paramTangent_def, fderiv_parabolicCylinderParam_here]
    fin_cases k <;> ext m <;> simp [P0, e0, e1, e2]
  fin_cases j <;> dsimp
  · have hfun : (fun r ↦ paramTangent parabolicCylinderParam r 0) = fun r ↦ e0 + P0 r • e2 :=
      funext fun r ↦ by simp [hpt]
    have hd : HasFDerivAt (fun r ↦ e0 + P0 r • e2) (P0.smulRight e2) 0 := by
      simpa using (hasFDerivAt_const e0 0).fun_add ((P0.hasFDerivAt (x := 0)).smul_const e2)
    rw [hfun, hd.fderiv]
    fin_cases i <;> simp [P0, e2]
  · have hfun : (fun r ↦ paramTangent parabolicCylinderParam r 1) = fun _ ↦ e1 :=
      funext fun r ↦ by simp [hpt]
    rw [hfun, fderiv_const_apply]
    fin_cases i <;> simp

/-- At `0`, the second fundamental form of `parabolicCylinderParam` is `diag(1, 0)`. -/
theorem secondFundFormMat_parabolicCylinderParam_zero :
    secondFundFormMat parabolicCylinderParam 0 = Matrix.diagonal ![1, 0] := by
  have hun : unitNormal parabolicCylinderParam 0 = EuclideanSpace.single (2 : Fin 3) 1 := by
    rw [unitNormal_def, normalCross_parabolicCylinderParam]
    have hvec : (toLp 2 ![-(0 : ℝ²).ofLp 0, 0, 1] : ℝ³) = EuclideanSpace.single (2 : Fin 3) 1 := by
      ext k; fin_cases k <;> simp
    rw [hvec]
    simp [EuclideanSpace.single]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secondFundFormMat_apply, paramSecondDeriv_parabolicCylinderParam_zero, hun,
      EuclideanSpace.single]

/-- **Parabolic cylinder mixed curvature witness.** At `0`,
`mixedCurvature parabolicCylinderParam 0` equals `diag(1, 0)`. -/
theorem mixedCurvature_parabolicCylinderParam_zero :
    mixedCurvature parabolicCylinderParam 0 = Matrix.diagonal ![1, 0] := by
  have hI : firstFundForm parabolicCylinderParam 0 = 1 := by
    rw [firstFundForm_parabolicCylinderParam]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [mixedCurvature_eq_invFirstFundForm_mul_secondFundFormMat, invFirstFundForm_def, hI,
    inv_one, Matrix.one_mul, secondFundFormMat_parabolicCylinderParam_zero]

/-- **Parabolic cylinder shifter witness.** At `0`, `shifter parabolicCylinderParam 0 ζ = 1 - ζ`. -/
theorem shifter_parabolicCylinderParam_zero (ζ : ℝ) :
    shifter parabolicCylinderParam 0 ζ = 1 - ζ := by
  rw [shifter_def, shiftTensor_def, mixedCurvature_parabolicCylinderParam_zero, Matrix.det_fin_two]
  simp

/-- At the focal distance `ζ = 1`, the shifter of `parabolicCylinderParam` at `0` vanishes. -/
theorem shifter_parabolicCylinderParam_zero_one :
    shifter parabolicCylinderParam 0 1 = 0 := by
  rw [shifter_parabolicCylinderParam_zero, sub_self]

/-- **Parabolic cylinder discriminant witness.** At `0`,
`4 * gaussCurvature parabolicCylinderParam 0 -
  (mixedCurvature parabolicCylinderParam 0).trace ^ 2 = -1`. -/
theorem four_mul_gaussCurvature_sub_trace_sq_parabolicCylinderParam_zero :
    4 * gaussCurvature parabolicCylinderParam 0 -
        (mixedCurvature parabolicCylinderParam 0).trace ^ 2 = -1 := by
  rw [← mixedCurvature_det_eq_gaussCurvature, mixedCurvature_parabolicCylinderParam_zero,
    Matrix.det_diagonal, Matrix.trace_diagonal]
  norm_num

/-- At `0`, `parabolicCylinderParam` has strictly negative principal-curvature discriminant. -/
theorem four_mul_gaussCurvature_sub_trace_sq_parabolicCylinderParam_zero_lt_zero :
    4 * gaussCurvature parabolicCylinderParam 0 -
        (mixedCurvature parabolicCylinderParam 0).trace ^ 2 < 0 := by
  rw [four_mul_gaussCurvature_sub_trace_sq_parabolicCylinderParam_zero]
  norm_num

/-- **Hyperbolic saddle mixed-curvature trace witness.** At `0`,
`(mixedCurvature (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0).trace = 0`. -/
theorem mixedCurvature_trace_saddle_zero :
    (mixedCurvature (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0).trace = 0 := by
  rw [mixedCurvature_trace_eq_two_mul_meanCurvature, meanCurvature_saddle_zero, mul_zero]

/-- **Hyperbolic saddle shifter witness.** At `0`,
`shifter (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 ζ = 1 - 4 * ζ ^ 2`. -/
theorem shifter_saddle_zero (ζ : ℝ) :
    shifter (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 ζ = 1 - 4 * ζ ^ 2 := by
  rw [shifter_eq_quadratic, mixedCurvature_trace_saddle_zero, gaussCurvature_saddle_zero]
  ring

/-- **Hyperbolic saddle discriminant witness.** At `0`,
`4 * gaussCurvature - trace ^ 2 = -16`. -/
theorem four_mul_gaussCurvature_sub_trace_sq_saddle_zero :
    4 * gaussCurvature (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 -
        (mixedCurvature (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0).trace ^ 2 =
      -16 := by
  rw [gaussCurvature_saddle_zero, mixedCurvature_trace_saddle_zero]
  norm_num

/-- At `0`, the hyperbolic saddle has strictly negative principal-curvature discriminant. -/
theorem four_mul_gaussCurvature_sub_trace_sq_saddle_zero_lt_zero :
    4 * gaussCurvature (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 -
        (mixedCurvature (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0).trace ^ 2 < 0 := by
  rw [four_mul_gaussCurvature_sub_trace_sq_saddle_zero]
  norm_num

end Witnesses

end ParametricSurface

end
