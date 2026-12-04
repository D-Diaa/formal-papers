module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel

/-!
# Weingarten Expansion, Brioschi's Formula, and Gauss's *Theorema Egregium*

For parametrized surfaces $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 2) →`
`EuclideanSpace ℝ (Fin 3)`), this module develops the coordinate differential calculus of the
Gauss unit normal map and the intrinsic formula and determinant identity for Gaussian curvature:

1. **Coordinate normal derivatives, Weingarten expansion, and Gauss map area magnification**:
   `ParametricSurface.unitNormalTangent` ($\partial_j N_\sigma$), tangentiality
   `inner_unitNormal_unitNormalTangent`, second fundamental form duality
   `inner_paramTangent_unitNormalTangent`, Weingarten's expansion
   `unitNormalTangent_eq_sum_weingartenMatrix`, and the cross-product area magnification identity
   `cross3_unitNormalTangent_eq_gaussCurvature_smul_normalCross`.
2. **Intrinsic Gaussian curvature, Brioschi's formula, and Gauss's *Theorema Egregium***:
   `intrinsicChristoffelFirst`, `intrinsicChristoffelSecond`, `intrinsicGaussCurvature`, Brioschi's
   $3 \times 3$ matrices `brioschiMatOne` / `brioschiMatTwo`, Brioschi's determinant identity
   `intrinsicGaussCurvature_eq_det_sub_det_div_sq`, `gaussCurvature_eq_intrinsicGaussCurvature`,
   `gaussCurvature_eq_brioschi`, and local isometric invariance
   `gaussCurvature_eq_of_firstFundForm_eventuallyEq`.

## Main declarations

- `ParametricSurface.unitNormalTangent`, `ParametricSurface.unitNormalTangent_def`,
  `ParametricSurface.fderiv_unitNormal_eq_sum_unitNormalTangent`,
  `ParametricSurface.inner_unitNormal_unitNormalTangent`,
  `ParametricSurface.inner_paramTangent_unitNormalTangent`,
  `ParametricSurface.unitNormalTangent_eq_sum_weingartenMatrix`,
  `ParametricSurface.cross3_unitNormalTangent_eq_gaussCurvature_smul_normalCross`,
  `ParametricSurface.cross3_unitNormalTangent_eq_gaussCurvature_mul_areaElement_smul_unitNormal`,
  `ParametricSurface.norm_cross3_unitNormalTangent`.
- `ParametricSurface.intrinsicChristoffelFirst`, `ParametricSurface.intrinsicChristoffelSecond`,
  `ParametricSurface.intrinsicChristoffelFirst_firstFundForm`,
  `ParametricSurface.intrinsicChristoffelSecond_firstFundForm`,
  `ParametricSurface.intrinsicGaussCurvature`, `ParametricSurface.brioschiMatOne`,
  `ParametricSurface.brioschiMatTwo`,
  `ParametricSurface.intrinsicGaussCurvature_congr_eventuallyEq`,
  `ParametricSurface.intrinsicGaussCurvature_eq_det_sub_det_div_sq`,
  `ParametricSurface.gaussCurvature_eq_intrinsicGaussCurvature`,
  `ParametricSurface.gaussCurvature_eq_brioschi`,
  `ParametricSurface.gaussCurvature_eq_of_firstFundForm_eventuallyEq`.
-/

@[expose] public section

open Function InnerProductGeometry Matrix PaperLib WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Coordinate normal derivatives, Weingarten expansion, and Gauss area magnification -/

section WeingartenAndGaussArea

/-- The `i`-th coordinate partial derivative `∂_i N_σ(p) = d(N_σ)_p(e_i)` of the Gauss unit
normal map `unitNormal σ : ℝ² → ℝ³` at `p`. -/
def unitNormalTangent (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) : ℝ³ :=
  fderiv ℝ (unitNormal σ) p (EuclideanSpace.single i 1)

/-- Defining formula for `ParametricSurface.unitNormalTangent`. -/
theorem unitNormalTangent_def (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    unitNormalTangent σ p i = fderiv ℝ (unitNormal σ) p (EuclideanSpace.single i 1) := rfl

/-- Expressing `normalCross σ p` as `cross3` of the two coordinate tangent vectors. -/
lemma normalCross_eq_cross3 (σ : ℝ² → ℝ³) (p : ℝ²) :
    normalCross σ p = cross3 (paramTangent σ p 0) (paramTangent σ p 1) := by
  rw [normalCross_def, cross3_def]

/-- Factorization `normalCross σ p = areaElement σ p • unitNormal σ p`. -/
lemma normalCross_eq_areaElement_smul_unitNormal (σ : ℝ² → ℝ³) (p : ℝ²) :
    normalCross σ p = areaElement σ p • unitNormal σ p := by
  rw [unitNormal_def, areaElement_eq_norm_normalCross]
  by_cases hnc : normalCross σ p = 0
  · simp [hnc]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hnc), one_smul]

/-- Regularity transfer: if `σ` is `C^{m+1}` at `p`, each coordinate tangent map is `C^m` at `p`. -/
lemma contDiffAt_paramTangent {m : ℕ} {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ (m + 1 : ℕ) σ p) (i : Fin 2) :
    ContDiffAt ℝ m (fun q ↦ paramTangent σ q i) p :=
  (hσ.fderiv_right (m := (m : WithTop ℕ∞)) le_rfl).clm_apply contDiffAt_const

/-- Regularity transfer: if `σ` is `C^{m+1}` at `p`, the unnormalized normal `normalCross σ` is
`C^m` at `p`. -/
lemma contDiffAt_normalCross {m : ℕ} {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ (m + 1 : ℕ) σ p) : ContDiffAt ℝ m (normalCross σ) p := by
  have hproj : ∀ j : Fin 2, ∀ i : Fin 3, ContDiffAt ℝ m (fun q ↦ (paramTangent σ q j).ofLp i) p :=
    fun j i ↦ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt.comp p
      (contDiffAt_paramTangent hσ j)
  have hc : ∀ k : Fin 3, ContDiffAt ℝ m (fun q ↦ (normalCross σ q).ofLp k) p := fun k ↦ by
    fin_cases k
    · change ContDiffAt ℝ m (fun q ↦ (paramTangent σ q 0).ofLp 1 * (paramTangent σ q 1).ofLp 2 -
        (paramTangent σ q 0).ofLp 2 * (paramTangent σ q 1).ofLp 1) p
      exact ((hproj 0 1).mul (hproj 1 2)).sub ((hproj 0 2).mul (hproj 1 1))
    · change ContDiffAt ℝ m (fun q ↦ (paramTangent σ q 0).ofLp 2 * (paramTangent σ q 1).ofLp 0 -
        (paramTangent σ q 0).ofLp 0 * (paramTangent σ q 1).ofLp 2) p
      exact ((hproj 0 2).mul (hproj 1 0)).sub ((hproj 0 0).mul (hproj 1 2))
    · change ContDiffAt ℝ m (fun q ↦ (paramTangent σ q 0).ofLp 0 * (paramTangent σ q 1).ofLp 1 -
        (paramTangent σ q 0).ofLp 1 * (paramTangent σ q 1).ofLp 0) p
      exact ((hproj 0 0).mul (hproj 1 1)).sub ((hproj 0 1).mul (hproj 1 0))
  have hsum : normalCross σ = fun q ↦
      (normalCross σ q).ofLp 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (normalCross σ q).ofLp 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (normalCross σ q).ofLp 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext q; ext k; fin_cases k <;> simp [EuclideanSpace.single]
  rw [hsum]
  exact (((hc 0).smul contDiffAt_const).add ((hc 1).smul contDiffAt_const)).add
    ((hc 2).smul contDiffAt_const)

/-- Regularity transfer: if `σ` is `C^{m+1}` and regular at `p`, the Gauss unit normal map
`unitNormal σ` is `C^m` at `p`. -/
lemma contDiffAt_unitNormal {m : ℕ} {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ (m + 1 : ℕ) σ p) (hnc : normalCross σ p ≠ 0) :
    ContDiffAt ℝ m (unitNormal σ) p := by
  have hcross := contDiffAt_normalCross hσ
  have hnorm_pos : 0 < inner ℝ (normalCross σ p) (normalCross σ p) := by
    rw [real_inner_self_eq_norm_sq]; positivity
  have hpow : ContDiffAt ℝ (m : WithTop ℕ∞) (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))
      (inner ℝ (normalCross σ p) (normalCross σ p)) :=
    Real.contDiffAt_rpow_const_of_ne hnorm_pos.ne'
  have hinv_sqrt : ContDiffAt ℝ m
      (fun q ↦ (inner ℝ (normalCross σ q) (normalCross σ q)) ^ (-(1 / 2 : ℝ))) p := by
    change ContDiffAt ℝ m ((fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) ∘
      fun q ↦ inner ℝ (normalCross σ q) (normalCross σ q)) p
    exact hpow.comp p (hcross.inner ℝ hcross)
  have hfun : unitNormal σ =
      fun q ↦ ((inner ℝ (normalCross σ q) (normalCross σ q)) ^ (-(1 / 2 : ℝ))) •
        normalCross σ q := by
    funext q; rw [unitNormal_def, real_inner_self_eq_norm_sq]
    by_cases hq : ‖normalCross σ q‖ = 0
    · simp [hq]
    · have hqpos : 0 < ‖normalCross σ q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq)
      congr 1; rw [← Real.rpow_natCast ‖normalCross σ q‖ 2, ← Real.rpow_mul hqpos.le]
      norm_num; rw [Real.rpow_neg_one]
  rw [hfun]; exact hinv_sqrt.smul hcross

/-- Expanding the differential of the Gauss unit normal map in `unitNormalTangent`. -/
theorem fderiv_unitNormal_eq_sum_unitNormalTangent (σ : ℝ² → ℝ³) (p v : ℝ²) :
    fderiv ℝ (unitNormal σ) p v = ∑ i : Fin 2, v i • unitNormalTangent σ p i := by
  have hv : ∑ i : Fin 2, v i • EuclideanSpace.single i (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  calc
    fderiv ℝ (unitNormal σ) p v
      = fderiv ℝ (unitNormal σ) p (∑ i : Fin 2, v i • EuclideanSpace.single i 1) := by rw [hv]
    _ = ∑ i : Fin 2, v i • unitNormalTangent σ p i := by simp [map_smul, unitNormalTangent_def]

/-- **Tangentiality of normal derivatives.** At a `C²` regular point (`normalCross σ p ≠ 0`),
each coordinate derivative `unitNormalTangent σ p i` is orthogonal to `unitNormal σ p`. -/
@[simp]
theorem inner_unitNormal_unitNormalTangent {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (i : Fin 2) :
    inner ℝ (unitNormal σ p) (unitNormalTangent σ p i) = 0 := by
  let e : ℝ² := EuclideanSpace.single i 1
  let γ : ℝ → ℝ² := fun t ↦ p + t • e
  have hγ : HasDerivAt γ e 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have hd := (contDiffAt_unitNormal (m := 1) hσ hnc).differentiableAt one_ne_zero
  have hcomp : HasDerivAt (unitNormal σ ∘ γ) (unitNormalTangent σ p i) 0 := by
    have h0 : γ 0 = p := by simp [γ]
    simpa [unitNormalTangent_def, e] using hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm
  exact inner_unitNormal_deriv_eq_zero (by simp [γ]) hγ hσ hnc hcomp

/-- **Second fundamental form duality.** At a `C²` regular point (`normalCross σ p ≠ 0`),
`⟪paramTangent σ p k, unitNormalTangent σ p j⟫ = -secondFundFormMat σ p k j`. -/
theorem inner_paramTangent_unitNormalTangent {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (k j : Fin 2) :
    inner ℝ (paramTangent σ p k) (unitNormalTangent σ p j) = -secondFundFormMat σ p k j := by
  have hd_tan := (contDiffAt_paramTangent (m := 1) hσ k).differentiableAt one_ne_zero
  have hd_norm := (contDiffAt_unitNormal (m := 1) hσ hnc).differentiableAt one_ne_zero
  have hzero : (fun q ↦ inner ℝ (paramTangent σ q k) (unitNormal σ q)) = fun _ ↦ (0 : ℝ) :=
    funext fun q ↦ inner_paramTangent_unitNormal σ q k
  have hdz : fderiv ℝ (fun q ↦ inner ℝ (paramTangent σ q k) (unitNormal σ q)) p
      (EuclideanSpace.single j 1) = 0 := by rw [hzero]; simp
  rw [(hd_tan.hasFDerivAt.inner ℝ hd_norm.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at hdz
  change inner ℝ (paramTangent σ p k) (unitNormalTangent σ p j) +
      inner ℝ (paramSecondDeriv σ p j k) (unitNormal σ p) = 0 at hdz
  rw [paramSecondDeriv_comm hσ j k, ← secondFundFormMat_apply] at hdz; linarith

/-- **Weingarten expansion.** At a `C²` regular point (`normalCross σ p ≠ 0`), each coordinate
normal derivative expands in the coordinate tangent vectors via the Weingarten matrix. -/
theorem unitNormalTangent_eq_sum_weingartenMatrix {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (j : Fin 2) :
    unitNormalTangent σ p j = ∑ i : Fin 2, weingartenMatrix σ p i j • paramTangent σ p i := by
  let T : ℝ³ := ∑ i : Fin 2, weingartenMatrix σ p i j • paramTangent σ p i
  let d : ℝ³ := unitNormalTangent σ p j - T
  have hd_orth : d ∈ (fderiv ℝ σ p).rangeᗮ := by
    rw [Submodule.mem_orthogonal']; rintro _ ⟨w, rfl⟩
    have hIinv : firstFundForm σ p * weingartenMatrix σ p = -secondFundFormMat σ p := by
      rw [weingartenMatrix_def, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
        ← invFirstFundForm_def, firstFundForm_mul_invFirstFundForm hnc, Matrix.one_mul]
    have htang : ∀ k : Fin 2, inner ℝ (paramTangent σ p k) d = 0 := fun k ↦ by
      have hmul : (firstFundForm σ p * weingartenMatrix σ p) k j = -(secondFundFormMat σ p k j) :=
        congrFun (congrFun hIinv k) j
      have hT : inner ℝ (paramTangent σ p k) T = -secondFundFormMat σ p k j := by
        calc inner ℝ (paramTangent σ p k) T
          _ = ∑ i : Fin 2, firstFundForm σ p k i * weingartenMatrix σ p i j := by
                simp only [T, inner_sum, real_inner_smul_right, firstFundForm_apply]
                exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          _ = (firstFundForm σ p * weingartenMatrix σ p) k j := (Matrix.mul_apply).symm
          _ = -secondFundFormMat σ p k j := hmul
      rw [inner_sub_right, inner_paramTangent_unitNormalTangent hσ hnc k j, hT, sub_self]
    rw [ContinuousLinearMap.coe_coe, fderiv_apply_fin_two, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    change w 0 * inner ℝ d (paramTangent σ p 0) + w 1 * inner ℝ d (paramTangent σ p 1) = 0
    rw [real_inner_comm (paramTangent σ p 0) d, real_inner_comm (paramTangent σ p 1) d,
      htang 0, htang 1]; simp
  have hdN : inner ℝ (unitNormal σ p) d = 0 := by
    have hTN : inner ℝ (unitNormal σ p) T = 0 := by
      rw [inner_sum]
      simp [real_inner_smul_right, inner_unitNormal_paramTangent]
    rw [inner_sub_right, inner_unitNormal_unitNormalTangent hσ hnc j, hTN, sub_zero]
  have hd_eq := eq_smul_unitNormal_of_mem_orthogonal hnc hd_orth
  rw [hdN, zero_smul] at hd_eq; exact sub_eq_zero.mp hd_eq

/-- **Gauss normal map area magnification (cross-product form).** At a `C²` regular point,
`cross3 (unitNormalTangent σ p 0) (unitNormalTangent σ p 1) = gaussCurvature σ p • normalCross σ p`.
-/
theorem cross3_unitNormalTangent_eq_gaussCurvature_smul_normalCross {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    cross3 (unitNormalTangent σ p 0) (unitNormalTangent σ p 1) =
      gaussCurvature σ p • normalCross σ p := by
  rw [unitNormalTangent_eq_sum_weingartenMatrix hσ hnc 0,
    unitNormalTangent_eq_sum_weingartenMatrix hσ hnc 1, Fin.sum_univ_two, Fin.sum_univ_two,
    cross3_add_left, cross3_add_right, cross3_add_right]
  simp only [cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, zero_add, add_zero]
  rw [cross3_anticomm (paramTangent σ p 1) (paramTangent σ p 0), ← normalCross_eq_cross3,
    smul_neg]
  have h1 : weingartenMatrix σ p 1 1 • (weingartenMatrix σ p 0 0 • normalCross σ p) =
      (weingartenMatrix σ p 0 0 * weingartenMatrix σ p 1 1) • normalCross σ p := by
    rw [smul_smul, mul_comm]
  have h2 : weingartenMatrix σ p 0 1 • -(weingartenMatrix σ p 1 0 • normalCross σ p) =
      -(weingartenMatrix σ p 0 1 * weingartenMatrix σ p 1 0) • normalCross σ p := by
    rw [smul_neg, smul_smul, neg_smul]
  rw [h1, h2, ← add_smul, ← sub_eq_add_neg, ← Matrix.det_fin_two, gaussCurvature_def]

/-- **Gauss normal map area magnification (unit-normal form).** -/
theorem cross3_unitNormalTangent_eq_gaussCurvature_mul_areaElement_smul_unitNormal
    {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    cross3 (unitNormalTangent σ p 0) (unitNormalTangent σ p 1) =
      (gaussCurvature σ p * areaElement σ p) • unitNormal σ p := by
  rw [cross3_unitNormalTangent_eq_gaussCurvature_smul_normalCross hσ hnc,
    normalCross_eq_areaElement_smul_unitNormal, smul_smul]

/-- **Norm of the Gauss map exterior product.** -/
theorem norm_cross3_unitNormalTangent {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    ‖cross3 (unitNormalTangent σ p 0) (unitNormalTangent σ p 1)‖ =
      |gaussCurvature σ p| * areaElement σ p := by
  rw [cross3_unitNormalTangent_eq_gaussCurvature_mul_areaElement_smul_unitNormal hσ hnc, norm_smul,
    norm_unitNormal_of_ne_zero hnc, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (areaElement_nonneg σ p)]

end WeingartenAndGaussArea

/-! ### Intrinsic Gaussian curvature, Brioschi's formula, and Gauss's Theorema Egregium -/

section TheoremaEgregiumAndBrioschi

/-- Intrinsic Christoffel symbol of the first kind associated solely to a metric matrix field `g`.
-/
def intrinsicChristoffelFirst (g : ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²) (i j l : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * (Curvilinear.partialDeriv i (fun q ↦ g q j l) p +
    Curvilinear.partialDeriv j (fun q ↦ g q i l) p -
    Curvilinear.partialDeriv l (fun q ↦ g q i j) p)

/-- Defining formula for `ParametricSurface.intrinsicChristoffelFirst`. -/
theorem intrinsicChristoffelFirst_def (g : ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²)
    (i j l : Fin 2) :
    intrinsicChristoffelFirst g p i j l = (1 / 2 : ℝ) *
      (Curvilinear.partialDeriv i (fun q ↦ g q j l) p +
        Curvilinear.partialDeriv j (fun q ↦ g q i l) p -
        Curvilinear.partialDeriv l (fun q ↦ g q i j) p) := rfl

/-- Intrinsic Christoffel symbol of the second kind associated solely to a metric matrix field `g`.
-/
def intrinsicChristoffelSecond (g : ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²) (k i j : Fin 2) : ℝ :=
  ∑ l : Fin 2, (g p)⁻¹ k l * intrinsicChristoffelFirst g p i j l

/-- Defining formula for `ParametricSurface.intrinsicChristoffelSecond`. -/
theorem intrinsicChristoffelSecond_def (g : ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²)
    (k i j : Fin 2) :
    intrinsicChristoffelSecond g p k i j =
      ∑ l : Fin 2, (g p)⁻¹ k l * intrinsicChristoffelFirst g p i j l := rfl

/-- On `g = firstFundForm σ` at a `C²` point, `intrinsicChristoffelFirst` equals
`christoffelFirst`. -/
@[simp]
theorem intrinsicChristoffelFirst_firstFundForm {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (i j l : Fin 2) :
    intrinsicChristoffelFirst (firstFundForm σ) p i j l = christoffelFirst σ p i j l := by
  rw [intrinsicChristoffelFirst_def, partialDeriv_firstFundForm_eq hσ i j l,
    partialDeriv_firstFundForm_eq hσ j i l, partialDeriv_firstFundForm_eq hσ l i j,
    christoffelFirst_comm hσ j i l, christoffelFirst_comm hσ l i j,
    christoffelFirst_comm hσ l j i]
  ring

/-- On `g = firstFundForm σ` at a `C²` point, `intrinsicChristoffelSecond` equals
`christoffelSecond`. -/
@[simp]
theorem intrinsicChristoffelSecond_firstFundForm {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (k i j : Fin 2) :
    intrinsicChristoffelSecond (firstFundForm σ) p k i j = christoffelSecond σ p k i j := by
  simp only [intrinsicChristoffelSecond_def, christoffelSecond_def, invFirstFundForm_def,
    intrinsicChristoffelFirst_firstFundForm hσ]

/-- Intrinsic Gaussian curvature operator `K_int(g)(p)` depending solely on `g`. -/
def intrinsicGaussCurvature (g : ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²) : ℝ :=
  ((g p).det)⁻¹ *
    ((-(1 / 2 : ℝ) *
          Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 fun q ↦ g q 0 0) p +
        Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 0 fun q ↦ g q 0 1) p -
        (1 / 2 : ℝ) *
          Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 fun q ↦ g q 1 1) p) -
      ∑ k : Fin 2, ∑ l : Fin 2, (g p)⁻¹ k l *
        (intrinsicChristoffelFirst g p 0 0 k * intrinsicChristoffelFirst g p 1 1 l -
          intrinsicChristoffelFirst g p 1 0 k * intrinsicChristoffelFirst g p 1 0 l))

/-- Defining formula for `ParametricSurface.intrinsicGaussCurvature`. -/
theorem intrinsicGaussCurvature_def (g : ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²) :
    intrinsicGaussCurvature g p =
      ((g p).det)⁻¹ *
        ((-(1 / 2 : ℝ) *
              Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 fun q ↦ g q 0 0) p +
            Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 0 fun q ↦ g q 0 1) p -
            (1 / 2 : ℝ) *
              Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 fun q ↦ g q 1 1) p) -
          ∑ k : Fin 2, ∑ l : Fin 2, (g p)⁻¹ k l *
            (intrinsicChristoffelFirst g p 0 0 k * intrinsicChristoffelFirst g p 1 1 l -
              intrinsicChristoffelFirst g p 1 0 k * intrinsicChristoffelFirst g p 1 0 l)) := rfl

/-- First `3 × 3` Brioschi matrix `B₁(g, p)`. -/
def brioschiMatOne (g : ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(1 / 2 : ℝ) * Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 fun q ↦ g q 0 0) p +
      Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 0 fun q ↦ g q 0 1) p -
      (1 / 2 : ℝ) * Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 fun q ↦ g q 1 1) p,
    intrinsicChristoffelFirst g p 0 0 0, intrinsicChristoffelFirst g p 0 0 1;
    intrinsicChristoffelFirst g p 1 1 0, g p 0 0, g p 0 1;
    intrinsicChristoffelFirst g p 1 1 1, g p 1 0, g p 1 1]

/-- Second `3 × 3` Brioschi matrix `B₂(g, p)`. -/
def brioschiMatTwo (g : ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, intrinsicChristoffelFirst g p 1 0 0, intrinsicChristoffelFirst g p 1 0 1;
    intrinsicChristoffelFirst g p 1 0 0, g p 0 0, g p 0 1;
    intrinsicChristoffelFirst g p 1 0 1, g p 1 0, g p 1 1]

/-- **Local congruence of intrinsic Gaussian curvature.** -/
theorem intrinsicGaussCurvature_congr_eventuallyEq
    {g₁ g₂ : ℝ² → Matrix (Fin 2) (Fin 2) ℝ} {p : ℝ²} (hg : g₁ =ᶠ[𝓝 p] g₂) :
    intrinsicGaussCurvature g₁ p = intrinsicGaussCurvature g₂ p := by
  have hp : g₁ p = g₂ p := hg.self_of_nhds
  have h0 : ∀ a b : Fin 2, (fun q ↦ g₁ q a b) =ᶠ[𝓝 p] fun q ↦ g₂ q a b := fun a b ↦
    hg.mono fun _ hr ↦ congrFun (congrFun hr a) b
  have h1 : ∀ i a b : Fin 2, Curvilinear.partialDeriv i (fun q ↦ g₁ q a b) =ᶠ[𝓝 p]
      Curvilinear.partialDeriv i (fun q ↦ g₂ q a b) := fun i a b ↦ by
    filter_upwards [hg.eventually_nhds] with q hq
    exact Curvilinear.partialDeriv_congr_eventuallyEq
      (hq.mono fun _ hr ↦ congrFun (congrFun hr a) b) i
  have h2 : ∀ j i a b : Fin 2,
      Curvilinear.partialDeriv j (Curvilinear.partialDeriv i fun q ↦ g₁ q a b) p =
        Curvilinear.partialDeriv j (Curvilinear.partialDeriv i fun q ↦ g₂ q a b) p :=
    fun j i a b ↦ Curvilinear.partialDeriv_congr_eventuallyEq (h1 i a b) j
  have hG : ∀ i j l : Fin 2,
      intrinsicChristoffelFirst g₁ p i j l = intrinsicChristoffelFirst g₂ p i j l := fun i j l ↦ by
    rw [intrinsicChristoffelFirst_def, intrinsicChristoffelFirst_def,
      Curvilinear.partialDeriv_congr_eventuallyEq (h0 j l) i,
      Curvilinear.partialDeriv_congr_eventuallyEq (h0 i l) j,
      Curvilinear.partialDeriv_congr_eventuallyEq (h0 i j) l]
  simp only [intrinsicGaussCurvature_def, hp, h2, hG]

private lemma det_brioschi_block {g : Matrix (Fin 2) (Fin 2) ℝ} (hg_symm : g.IsSymm)
    (c u₀ u₁ w₀ w₁ : ℝ) :
    Matrix.det !![c, u₀, u₁; w₀, g 0 0, g 0 1; w₁, g 1 0, g 1 1] =
      c * g.det - (g 1 1 * u₀ * w₀ - g 0 1 * (u₀ * w₁ + u₁ * w₀) + g 0 0 * u₁ * w₁) := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two, hg_symm.apply 0 1]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Brioschi determinant formula.** Whenever `g p` is symmetric and `det (g p) ≠ 0`,
`intrinsicGaussCurvature g p` equals the difference of Brioschi determinants divided by `det^2`. -/
theorem intrinsicGaussCurvature_eq_det_sub_det_div_sq
    {g : ℝ² → Matrix (Fin 2) (Fin 2) ℝ} {p : ℝ²}
    (hg_symm : (g p).IsSymm) (hg_det : (g p).det ≠ 0) :
    intrinsicGaussCurvature g p =
      ((brioschiMatOne g p).det - (brioschiMatTwo g p).det) / (g p).det ^ 2 := by
  have h10 : g p 1 0 = g p 0 1 := hg_symm.apply 0 1
  have hinv : (g p)⁻¹ = (g p).det⁻¹ • (g p).adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have hB1 := det_brioschi_block hg_symm
    (-(1 / 2 : ℝ) * Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 fun q ↦ g q 0 0) p +
      Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 0 fun q ↦ g q 0 1) p -
      (1 / 2 : ℝ) * Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 fun q ↦ g q 1 1) p)
    (intrinsicChristoffelFirst g p 0 0 0) (intrinsicChristoffelFirst g p 0 0 1)
    (intrinsicChristoffelFirst g p 1 1 0) (intrinsicChristoffelFirst g p 1 1 1)
  have hB2 := det_brioschi_block hg_symm 0
    (intrinsicChristoffelFirst g p 1 0 0) (intrinsicChristoffelFirst g p 1 0 1)
    (intrinsicChristoffelFirst g p 1 0 0) (intrinsicChristoffelFirst g p 1 0 1)
  change (brioschiMatOne g p).det = _ at hB1; change (brioschiMatTwo g p).det = _ at hB2
  rw [intrinsicGaussCurvature_def, hB1, hB2, hinv]
  simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h10]
  field_simp [hg_det]; ring

private lemma differentiableAt_paramSecondDeriv {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (a b : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ paramSecondDeriv σ q a b) p :=
  (((contDiffAt_paramTangent (m := 2) hσ b).fderiv_right le_rfl).clm_apply
    contDiffAt_const).differentiableAt one_ne_zero

private lemma secondPartial_firstFundForm_combo {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) :
    -(1 / 2 : ℝ) *
          Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 fun q ↦ firstFundForm σ q 0 0) p +
        Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 0 fun q ↦ firstFundForm σ q 0 1) p -
        (1 / 2 : ℝ) *
          Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 fun q ↦ firstFundForm σ q 1 1) p =
      inner ℝ (paramSecondDeriv σ p 0 0) (paramSecondDeriv σ p 1 1) -
        inner ℝ (paramSecondDeriv σ p 1 0) (paramSecondDeriv σ p 1 0) := by
  have hc2 : ContDiffAt ℝ 2 σ p := hσ.of_le (by norm_num)
  have h1st : ∀ k i j : Fin 2, Curvilinear.partialDeriv k (fun q ↦ firstFundForm σ q i j) =ᶠ[𝓝 p]
      fun q ↦ inner ℝ (paramSecondDeriv σ q i k) (paramTangent σ q j) +
        inner ℝ (paramSecondDeriv σ q j k) (paramTangent σ q i) := fun k i j ↦ by
    filter_upwards [hσ.eventually (by norm_num)] with q hq
    have hq2 : ContDiffAt ℝ 2 σ q := hq.of_le (by norm_num)
    rw [partialDeriv_firstFundForm_eq hq2 k i j, christoffelFirst_def, christoffelFirst_def]
  have hd_inner : ∀ a b c : Fin 2,
      DifferentiableAt ℝ (fun q ↦ inner ℝ (paramSecondDeriv σ q a b) (paramTangent σ q c)) p :=
    fun a b c ↦ (differentiableAt_paramSecondDeriv hσ a b).inner ℝ
      ((contDiffAt_paramTangent (m := 2) hσ c).differentiableAt (by norm_num))
  have hprod : ∀ m a b c : Fin 2, Curvilinear.partialDeriv m
      (fun q ↦ inner ℝ (paramSecondDeriv σ q a b) (paramTangent σ q c)) p =
        inner ℝ (fderiv ℝ (fun q ↦ paramSecondDeriv σ q a b) p (EuclideanSpace.single m 1))
            (paramTangent σ p c) +
          inner ℝ (paramSecondDeriv σ p a b) (paramSecondDeriv σ p m c) := fun m a b c ↦ by
    have hcomp := ((differentiableAt_paramSecondDeriv hσ a b).hasFDerivAt.inner ℝ
      ((contDiffAt_paramTangent (m := 2) hσ c).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [Curvilinear.partialDeriv_eq_fderiv, hcomp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
    change inner ℝ (paramSecondDeriv σ p a b) (paramSecondDeriv σ p m c) +
        inner ℝ (fderiv ℝ (fun q ↦ paramSecondDeriv σ q a b) p (EuclideanSpace.single m 1))
          (paramTangent σ p c) = _
    rw [add_comm]
  have h11 :
      Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 fun q ↦ firstFundForm σ q 0 0) p =
      2 * (inner ℝ (fderiv ℝ (fun q ↦ paramSecondDeriv σ q 0 1) p (EuclideanSpace.single 1 1))
          (paramTangent σ p 0) +
        inner ℝ (paramSecondDeriv σ p 0 1) (paramSecondDeriv σ p 1 0)) := by
    rw [Curvilinear.partialDeriv_congr_eventuallyEq (h1st 1 0 0) 1,
      Curvilinear.partialDeriv_add (hd_inner 0 1 0) (hd_inner 0 1 0) 1, hprod 1 0 1 0]; ring
  have h00 :
      Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 fun q ↦ firstFundForm σ q 1 1) p =
      2 * (inner ℝ (fderiv ℝ (fun q ↦ paramSecondDeriv σ q 1 0) p (EuclideanSpace.single 0 1))
          (paramTangent σ p 1) +
        inner ℝ (paramSecondDeriv σ p 1 0) (paramSecondDeriv σ p 0 1)) := by
    rw [Curvilinear.partialDeriv_congr_eventuallyEq (h1st 0 1 1) 0,
      Curvilinear.partialDeriv_add (hd_inner 1 0 1) (hd_inner 1 0 1) 0, hprod 0 1 0 1]; ring
  have h10 :
      Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 0 fun q ↦ firstFundForm σ q 0 1) p =
      inner ℝ (fderiv ℝ (fun q ↦ paramSecondDeriv σ q 0 0) p (EuclideanSpace.single 1 1))
          (paramTangent σ p 1) +
        inner ℝ (paramSecondDeriv σ p 0 0) (paramSecondDeriv σ p 1 1) +
      (inner ℝ (fderiv ℝ (fun q ↦ paramSecondDeriv σ q 1 0) p (EuclideanSpace.single 1 1))
          (paramTangent σ p 0) +
        inner ℝ (paramSecondDeriv σ p 1 0) (paramSecondDeriv σ p 1 0)) := by
    rw [Curvilinear.partialDeriv_congr_eventuallyEq (h1st 0 0 1) 1,
      Curvilinear.partialDeriv_add (hd_inner 0 0 1) (hd_inner 1 0 0) 1,
      hprod 1 0 0 1, hprod 1 1 0 0]
  have hs0 : fderiv ℝ (fun q ↦ paramSecondDeriv σ q 0 1) p (EuclideanSpace.single 1 1) =
      fderiv ℝ (fun q ↦ paramSecondDeriv σ q 1 0) p (EuclideanSpace.single 1 1) := by
    have hev : (fun q ↦ paramSecondDeriv σ q 0 1) =ᶠ[𝓝 p] fun q ↦ paramSecondDeriv σ q 1 0 :=
      (hσ.eventually (by norm_num)).mono fun q hq ↦
        paramSecondDeriv_comm (hq.of_le (by norm_num)) 0 1
    rw [hev.fderiv_eq]
  have hs1 : fderiv ℝ (fun q ↦ paramSecondDeriv σ q 0 0) p (EuclideanSpace.single 1 1) =
      fderiv ℝ (fun q ↦ paramSecondDeriv σ q 1 0) p (EuclideanSpace.single 0 1) := by
    have hc2t := contDiffAt_paramTangent (m := 2) hσ 0
    have hl : fderiv ℝ (fun q ↦ paramSecondDeriv σ q 0 0) p (EuclideanSpace.single 1 1) =
        fderiv ℝ (fderiv ℝ (fun r ↦ paramTangent σ r 0)) p
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) :=
      congrArg (· (EuclideanSpace.single 1 1))
        (hc2t.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 0 1)).fderiv
    have hr : fderiv ℝ (fun q ↦ paramSecondDeriv σ q 1 0) p (EuclideanSpace.single 0 1) =
        fderiv ℝ (fderiv ℝ (fun r ↦ paramTangent σ r 0)) p
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
      congrArg (· (EuclideanSpace.single 0 1))
        (hc2t.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 1 1)).fderiv
    rw [hl, hr]; exact (hc2t.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq _ _
  rw [h11, h00, h10, hs0, hs1, paramSecondDeriv_comm hc2 0 1]; ring

/-- **Gauss's Theorema Egregium.** At any `C³` regular point (`normalCross σ p ≠ 0`),
`gaussCurvature σ p = intrinsicGaussCurvature (firstFundForm σ) p`. -/
theorem gaussCurvature_eq_intrinsicGaussCurvature {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0) :
    gaussCurvature σ p = intrinsicGaussCurvature (firstFundForm σ) p := by
  have hc2 : ContDiffAt ℝ 2 σ p := hσ.of_le (by norm_num)
  have hII_symm : secondFundFormMat σ p 0 1 = secondFundFormMat σ p 1 0 :=
    ((secondFundFormMat_isSymm hc2).apply 0 1).symm
  have hinner_split : ∀ i j a b : Fin 2,
      inner ℝ (paramSecondDeriv σ p i j) (paramSecondDeriv σ p a b) =
        (∑ k : Fin 2, ∑ l : Fin 2, invFirstFundForm σ p k l *
          christoffelFirst σ p i j k * christoffelFirst σ p a b l) +
          secondFundFormMat σ p i j * secondFundFormMat σ p a b := by
    intro i j a b
    let T1 : ℝ³ := ∑ k : Fin 2, christoffelSecond σ p k i j • paramTangent σ p k
    let T2 : ℝ³ := ∑ l : Fin 2, christoffelSecond σ p l a b • paramTangent σ p l
    have hT2_tan : ∀ k : Fin 2, inner ℝ (paramTangent σ p k) T2 = christoffelFirst σ p a b k := by
      intro k
      calc inner ℝ (paramTangent σ p k) T2
        _ = ∑ l : Fin 2, christoffelSecond σ p l a b * firstFundForm σ p k l := by
              simp only [T2, inner_sum, real_inner_smul_right, firstFundForm_apply]
        _ = ∑ m : Fin 2, (∑ l : Fin 2, firstFundForm σ p k l * invFirstFundForm σ p l m) *
              christoffelFirst σ p a b m := by
              simp_rw [christoffelSecond_def, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
              rw [(invFirstFundForm_isSymm σ p).apply m l]; ring
        _ = christoffelFirst σ p a b k := by
              have hmul := firstFundForm_mul_invFirstFundForm hnc
              have hentry : ∀ m : Fin 2,
                  (∑ l : Fin 2, firstFundForm σ p k l * invFirstFundForm σ p l m) =
                    if k = m then 1 else 0 := fun m ↦ by
                simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul k) m
              simp_rw [hentry]; simp
    have hT1T2 : inner ℝ T1 T2 = ∑ k : Fin 2, ∑ l : Fin 2, invFirstFundForm σ p k l *
        christoffelFirst σ p i j k * christoffelFirst σ p a b l := by
      calc inner ℝ T1 T2
        _ = ∑ k : Fin 2, christoffelSecond σ p k i j * inner ℝ (paramTangent σ p k) T2 := by
              simp only [T1, sum_inner, real_inner_smul_left]
        _ = ∑ k : Fin 2, ∑ m : Fin 2, invFirstFundForm σ p k m *
              christoffelFirst σ p i j m * christoffelFirst σ p a b k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hT2_tan k, christoffelSecond_def, Finset.sum_mul]
        _ = ∑ k : Fin 2, ∑ l : Fin 2, invFirstFundForm σ p k l *
              christoffelFirst σ p i j k * christoffelFirst σ p a b l := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              rw [(invFirstFundForm_isSymm σ p).apply l k, mul_right_comm]
    have hT1N : inner ℝ T1 (unitNormal σ p) = 0 := by
      rw [sum_inner]; simp [real_inner_smul_left, inner_paramTangent_unitNormal]
    have hT2N : inner ℝ (unitNormal σ p) T2 = 0 := by
      rw [inner_sum]; simp [real_inner_smul_right, inner_unitNormal_paramTangent]
    rw [paramSecondDeriv_eq_sum_christoffel_add_secondFundForm hnc i j,
      paramSecondDeriv_eq_sum_christoffel_add_secondFundForm hnc a b]
    change inner ℝ (T1 + secondFundFormMat σ p i j • unitNormal σ p)
      (T2 + secondFundFormMat σ p a b • unitNormal σ p) = _
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hT1N, hT2N,
      inner_self_unitNormal_of_ne_zero hnc, hT1T2]; ring
  rw [gaussCurvature_eq_det_div hnc, div_eq_inv_mul, intrinsicGaussCurvature_def]
  congr 1
  have h1 := hinner_split 0 0 1 1
  have h2 := hinner_split 1 0 1 0
  have hdet_eq : (secondFundFormMat σ p).det =
      (inner ℝ (paramSecondDeriv σ p 0 0) (paramSecondDeriv σ p 1 1) -
        inner ℝ (paramSecondDeriv σ p 1 0) (paramSecondDeriv σ p 1 0)) -
      ∑ k : Fin 2, ∑ l : Fin 2, invFirstFundForm σ p k l *
        (christoffelFirst σ p 0 0 k * christoffelFirst σ p 1 1 l -
          christoffelFirst σ p 1 0 k * christoffelFirst σ p 1 0 l) := by
    rw [Matrix.det_fin_two, hII_symm, h1, h2]
    simp only [Fin.sum_univ_two]; ring
  rw [hdet_eq, secondPartial_firstFundForm_combo hσ, invFirstFundForm_def]
  congr 1
  refine congrArg Finset.univ.sum (funext fun k ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [intrinsicChristoffelFirst_firstFundForm hc2 0 0 k,
    intrinsicChristoffelFirst_firstFundForm hc2 1 1 l,
    intrinsicChristoffelFirst_firstFundForm hc2 1 0 k,
    intrinsicChristoffelFirst_firstFundForm hc2 1 0 l]

/-- **Brioschi formula for parametric surfaces.** -/
theorem gaussCurvature_eq_brioschi {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0) :
    gaussCurvature σ p =
      ((brioschiMatOne (firstFundForm σ) p).det - (brioschiMatTwo (firstFundForm σ) p).det) /
        (firstFundForm σ p).det ^ 2 := by
  rw [gaussCurvature_eq_intrinsicGaussCurvature hσ hnc,
    intrinsicGaussCurvature_eq_det_sub_det_div_sq (firstFundForm_isSymm σ p)
      ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero]

/-- **Isometric invariance of Gaussian curvature.** -/
theorem gaussCurvature_eq_of_firstFundForm_eventuallyEq
    {σ₁ σ₂ : ℝ² → ℝ³} {p : ℝ²} (hσ₁ : ContDiffAt ℝ 3 σ₁ p) (hσ₂ : ContDiffAt ℝ 3 σ₂ p)
    (hnc₁ : normalCross σ₁ p ≠ 0) (hI : firstFundForm σ₁ =ᶠ[𝓝 p] firstFundForm σ₂) :
    normalCross σ₂ p ≠ 0 ∧ gaussCurvature σ₁ p = gaussCurvature σ₂ p := by
  have hnc₂ : normalCross σ₂ p ≠ 0 := by
    rw [← firstFundForm_det_pos_iff, ← hI.self_of_nhds, firstFundForm_det_pos_iff]; exact hnc₁
  refine ⟨hnc₂, ?_⟩
  rw [gaussCurvature_eq_intrinsicGaussCurvature hσ₁ hnc₁,
    gaussCurvature_eq_intrinsicGaussCurvature hσ₂ hnc₂]
  exact intrinsicGaussCurvature_congr_eventuallyEq hI

end TheoremaEgregiumAndBrioschi

end ParametricSurface

end
