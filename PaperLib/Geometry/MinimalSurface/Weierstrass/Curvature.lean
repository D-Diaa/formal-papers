module

public import PaperLib.Geometry.MinimalSurface.Weierstrass.GaussMap

/-!
# Ambient Weierstrass Curvature Tensor and Gaussian Curvature

Branch-free dyadic ambient surface curvature tensor `weierstrassCurvatureMatrix` (representing
$\nabla_{\mathrm{S}} \boldsymbol{\nu}$) and Gaussian curvature `weierstrassGaussCurvature`
for Weierstrass minimal immersions:

1. **Ambient curvature tensor and Gaussian curvature**: `weierstrassCurvatureMatrix` and
   `weierstrassGaussCurvature`, with strict negativity `weierstrassGaussCurvature_neg` whenever
   `F w ≠ 0`.
2. **Symmetry and Weingarten action**: `isSymm_weierstrassCurvatureMatrix`, normal annihilation
   `weierstrassCurvatureMatrix_mulVec_normal`, action on `(e_u, e_v)`, and Weingarten
   derivative identities `weierstrassCurvatureMatrix_mulVec_tangentU` and
   `weierstrassCurvatureMatrix_mulVec_tangentV`.
3. **Trace, tangential determinant, Frobenius norm, and polar forms**:
   `trace_weierstrassCurvatureMatrix` ($2H = 0$), `tangentialDet_weierstrassCurvatureMatrix`
   ($K = \det_{\mathrm{tan}} \nabla_{\mathrm{S}}\boldsymbol{\nu}$),
   `frobeniusNormSq_weierstrassCurvatureMatrix` ($|\nabla_{\mathrm{S}}\boldsymbol{\nu}|^2 = -2 K$),
   and polar specializations for $F(w) = e^{\Phi + i\chi}$.

## Main declarations

- `WeierstrassMinimalSurface.weierstrassCurvatureMatrix`,
  `WeierstrassMinimalSurface.weierstrassGaussCurvature`,
  `WeierstrassMinimalSurface.weierstrassGaussCurvature_neg`.
- `WeierstrassMinimalSurface.isSymm_weierstrassCurvatureMatrix`,
  `WeierstrassMinimalSurface.weierstrassCurvatureMatrix_mulVec_normal`,
  `WeierstrassMinimalSurface.weierstrassCurvatureMatrix_mulVec_tangentU`,
  `WeierstrassMinimalSurface.weierstrassCurvatureMatrix_mulVec_tangentV`.
- `WeierstrassMinimalSurface.trace_weierstrassCurvatureMatrix`,
  `WeierstrassMinimalSurface.tangentialDet_weierstrassCurvatureMatrix`,
  `WeierstrassMinimalSurface.frobeniusNormSq_weierstrassCurvatureMatrix`,
  `WeierstrassMinimalSurface.weierstrassCurvatureMatrix_eq_of_exp`,
  `WeierstrassMinimalSurface.weierstrassGaussCurvature_eq_of_exp`.
-/

@[expose] public section

open Function Matrix WithLp
open scoped ComplexConjugate Matrix RealInnerProductSpace

noncomputable section

namespace WeierstrassMinimalSurface

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Ambient Curvature Tensor, Mean Curvature, and Gaussian Curvature -/

section CurvatureTensor

/-- Ambient Weierstrass curvature tensor (surface gradient of the Gauss normal `∇_S ν`),
represented as a `3 × 3` matrix
`(4 e^{-Φ} / (1 + ‖w‖²)²) (cos χ (e_u ⊗ e_u - e_v ⊗ e_v) - sin χ (e_u ⊗ e_v + e_v ⊗ e_u))`,
expressed directly in terms of `F : ℂ → ℂ` without choosing an auxiliary logarithm branch:
`cos χ = (F w).re / ‖F w‖`, `sin χ = (F w).im / ‖F w‖`, `e^{-Φ} = ‖F w‖⁻¹`. -/
def weierstrassCurvatureMatrix (F : ℂ → ℂ) (w : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) •
    (((F w).re / ‖F w‖) •
        (dyad (weierstrassFrameU F w) (weierstrassFrameU F w) -
          dyad (weierstrassFrameV F w) (weierstrassFrameV F w)) -
      ((F w).im / ‖F w‖) •
        (dyad (weierstrassFrameU F w) (weierstrassFrameV F w) +
          dyad (weierstrassFrameV F w) (weierstrassFrameU F w)))

/-- Defining formula for `weierstrassCurvatureMatrix`. -/
theorem weierstrassCurvatureMatrix_def (F : ℂ → ℂ) (w : ℂ) :
    weierstrassCurvatureMatrix F w =
      (4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) •
        (((F w).re / ‖F w‖) •
            (dyad (weierstrassFrameU F w) (weierstrassFrameU F w) -
              dyad (weierstrassFrameV F w) (weierstrassFrameV F w)) -
          ((F w).im / ‖F w‖) •
            (dyad (weierstrassFrameU F w) (weierstrassFrameV F w) +
              dyad (weierstrassFrameV F w) (weierstrassFrameU F w))) := rfl

/-- Weierstrass Gaussian curvature `K(w) = -16 / (‖F w‖² (1 + ‖w‖²)⁴)`. -/
def weierstrassGaussCurvature (F : ℂ → ℂ) (w : ℂ) : ℝ :=
  -16 / (‖F w‖ ^ 2 * (1 + ‖w‖ ^ 2) ^ 4)

/-- Defining formula for `weierstrassGaussCurvature`. -/
theorem weierstrassGaussCurvature_def (F : ℂ → ℂ) (w : ℂ) :
    weierstrassGaussCurvature F w = -16 / (‖F w‖ ^ 2 * (1 + ‖w‖ ^ 2) ^ 4) := rfl

/-- When `F w ≠ 0`, `weierstrassGaussCurvature F w < 0`. -/
theorem weierstrassGaussCurvature_neg {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    weierstrassGaussCurvature F w < 0 := by
  rw [weierstrassGaussCurvature_def]
  have hn : 0 < ‖F w‖ := norm_pos_iff.mpr hF
  have hd : 0 < 1 + ‖w‖ ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- `weierstrassCurvatureMatrix F w` is symmetric. -/
theorem isSymm_weierstrassCurvatureMatrix (F : ℂ → ℂ) (w : ℂ) :
    (weierstrassCurvatureMatrix F w).IsSymm := by
  rw [Matrix.IsSymm, weierstrassCurvatureMatrix_def, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_add,
    transpose_dyad, transpose_dyad, transpose_dyad, transpose_dyad, add_comm
      (dyad (weierstrassFrameV F w) (weierstrassFrameU F w))]

/-- `weierstrassCurvatureMatrix F w` annihilates `weierstrassNormal w`. -/
@[simp, grind =]
theorem weierstrassCurvatureMatrix_mulVec_normal (F : ℂ → ℂ) (w : ℂ) :
    weierstrassCurvatureMatrix F w *ᵥ ofLp (weierstrassNormal w) = 0 := by
  simp only [weierstrassCurvatureMatrix_def, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.add_mulVec, dyad_mulVec, inner_weierstrassFrameU_weierstrassNormal,
    inner_weierstrassFrameV_weierstrassNormal, zero_smul, sub_self, add_zero, smul_zero]

/-- Action of `weierstrassCurvatureMatrix F w` on `weierstrassFrameU F w`. -/
theorem weierstrassCurvatureMatrix_mulVec_frameU {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    weierstrassCurvatureMatrix F w *ᵥ ofLp (weierstrassFrameU F w) =
      ofLp ((4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) •
        (((F w).re / ‖F w‖) • weierstrassFrameU F w -
          ((F w).im / ‖F w‖) • weierstrassFrameV F w)) := by
  simp only [weierstrassCurvatureMatrix_def, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.add_mulVec, dyad_mulVec, inner_weierstrassFrameU_self hF,
    inner_weierstrassFrameV_weierstrassFrameU, one_smul, zero_smul, sub_zero, zero_add]
  rfl

/-- Action of `weierstrassCurvatureMatrix F w` on `weierstrassFrameV F w`. -/
theorem weierstrassCurvatureMatrix_mulVec_frameV {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    weierstrassCurvatureMatrix F w *ᵥ ofLp (weierstrassFrameV F w) =
      ofLp (-(4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) •
        (((F w).im / ‖F w‖) • weierstrassFrameU F w +
          ((F w).re / ‖F w‖) • weierstrassFrameV F w)) := by
  simp only [weierstrassCurvatureMatrix_def, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.add_mulVec, dyad_mulVec, inner_weierstrassFrameU_weierstrassFrameV,
    inner_weierstrassFrameV_self hF, zero_smul, one_smul, zero_sub, add_zero]
  ext k; simp [neg_smul]; ring

/-- **Weingarten derivative identity in `u`.** When `F w ≠ 0`,
`weierstrassCurvatureMatrix F w *ᵥ weierstrassTangentU F w = ν_{,u}`. -/
theorem weierstrassCurvatureMatrix_mulVec_tangentU {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    weierstrassCurvatureMatrix F w *ᵥ ofLp (weierstrassTangentU F w) =
      ofLp (fderiv ℝ weierstrassNormal w 1) := by
  rw [weierstrassTangentU_eq_metricFactor_smul hF, ofLp_smul, Matrix.mulVec_smul,
    weierstrassCurvatureMatrix_mulVec_frameU hF, ← ofLp_smul, smul_smul,
    weierstrassMetricFactor_def, fderiv_weierstrassNormal_one hF]
  have hnF : ‖F w‖ ≠ 0 := norm_ne_zero_iff.mpr hF
  have hd_ne : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne_zero w
  have hc : (1 / 2 : ℝ) * ‖F w‖ * (1 + ‖w‖ ^ 2) * (4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) =
      2 / (1 + ‖w‖ ^ 2) := by
    field_simp [hnF, hd_ne]; ring
  rw [hc]

/-- **Weingarten derivative identity in `v`.** When `F w ≠ 0`,
`weierstrassCurvatureMatrix F w *ᵥ weierstrassTangentV F w = ν_{,v}`. -/
theorem weierstrassCurvatureMatrix_mulVec_tangentV {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    weierstrassCurvatureMatrix F w *ᵥ ofLp (weierstrassTangentV F w) =
      ofLp (fderiv ℝ weierstrassNormal w Complex.I) := by
  rw [weierstrassTangentV_eq_metricFactor_smul hF, ofLp_smul, Matrix.mulVec_smul,
    weierstrassCurvatureMatrix_mulVec_frameV hF, ← ofLp_smul, smul_smul,
    weierstrassMetricFactor_def, fderiv_weierstrassNormal_I hF, neg_smul, ← neg_smul]
  have hnF : ‖F w‖ ≠ 0 := norm_ne_zero_iff.mpr hF
  have hd_ne : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne_zero w
  have hc : (1 / 2 : ℝ) * ‖F w‖ * (1 + ‖w‖ ^ 2) * -(4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) =
      -(2 / (1 + ‖w‖ ^ 2)) := by
    field_simp [hnF, hd_ne]; ring
  rw [hc, neg_smul]

/-- **Minimal surface trace identity (`2H = tr (∇_S ν) = 0`).** When `F w ≠ 0`, the trace of
`weierstrassCurvatureMatrix F w` vanishes identically. -/
theorem trace_weierstrassCurvatureMatrix {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    (weierstrassCurvatureMatrix F w).trace = 0 := by
  rw [weierstrassCurvatureMatrix_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, trace_dyad, trace_dyad, trace_dyad,
    trace_dyad, inner_weierstrassFrameU_self hF, inner_weierstrassFrameV_self hF,
    inner_weierstrassFrameU_weierstrassFrameV, inner_weierstrassFrameV_weierstrassFrameU]
  simp

/-- **Tangential 2×2 Weingarten matrix identity.** The restriction of
`weierstrassCurvatureMatrix F w` to the orthonormal tangent frame `(e_u, e_v)` is a traceless
symmetric `2 × 2` matrix whose determinant equals `weierstrassGaussCurvature F w`. -/
theorem tangentialDet_weierstrassCurvatureMatrix {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    let L := weierstrassCurvatureMatrix F w
    let u := weierstrassFrameU F w
    let v := weierstrassFrameV F w
    (ofLp u ⬝ᵥ (L *ᵥ ofLp u)) * (ofLp v ⬝ᵥ (L *ᵥ ofLp v)) -
        (ofLp u ⬝ᵥ (L *ᵥ ofLp v)) * (ofLp v ⬝ᵥ (L *ᵥ ofLp u)) =
      weierstrassGaussCurvature F w := by
  intro L u v
  have hdot (x y : ℝ³) : ofLp x ⬝ᵥ ofLp y = inner ℝ x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have huu : ofLp u ⬝ᵥ (L *ᵥ ofLp u) =
      (4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) * ((F w).re / ‖F w‖) := by
    rw [show L *ᵥ ofLp u = ofLp ((4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) •
      (((F w).re / ‖F w‖) • u - ((F w).im / ‖F w‖) • v)) from
      weierstrassCurvatureMatrix_mulVec_frameU hF]
    rw [hdot, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      inner_weierstrassFrameU_self hF, inner_weierstrassFrameU_weierstrassFrameV]
    simp
  have hvv : ofLp v ⬝ᵥ (L *ᵥ ofLp v) =
      -(4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) * ((F w).re / ‖F w‖) := by
    rw [show L *ᵥ ofLp v = ofLp (-(4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) •
      (((F w).im / ‖F w‖) • u + ((F w).re / ‖F w‖) • v)) from
      weierstrassCurvatureMatrix_mulVec_frameV hF]
    rw [hdot, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_weierstrassFrameV_weierstrassFrameU, inner_weierstrassFrameV_self hF]
    simp [neg_mul]
  have huv : ofLp u ⬝ᵥ (L *ᵥ ofLp v) =
      -(4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) * ((F w).im / ‖F w‖) := by
    rw [show L *ᵥ ofLp v = ofLp (-(4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) •
      (((F w).im / ‖F w‖) • u + ((F w).re / ‖F w‖) • v)) from
      weierstrassCurvatureMatrix_mulVec_frameV hF]
    rw [hdot, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_weierstrassFrameU_self hF, inner_weierstrassFrameU_weierstrassFrameV]
    simp [neg_mul]
  have hvu : ofLp v ⬝ᵥ (L *ᵥ ofLp u) =
      -(4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) * ((F w).im / ‖F w‖) := by
    rw [show L *ᵥ ofLp u = ofLp ((4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)) •
      (((F w).re / ‖F w‖) • u - ((F w).im / ‖F w‖) • v)) from
      weierstrassCurvatureMatrix_mulVec_frameU hF]
    rw [hdot, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      inner_weierstrassFrameV_weierstrassFrameU, inner_weierstrassFrameV_self hF]
    simp [neg_mul]
  rw [huu, hvv, huv, hvu, weierstrassGaussCurvature_def]
  have hnF : ‖F w‖ ≠ 0 := norm_ne_zero_iff.mpr hF
  have hd_ne : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne_zero w
  have hFsq : ‖F w‖ ^ 2 = (F w).re ^ 2 + (F w).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  field_simp [hnF, hd_ne]
  rw [hFsq]; ring

/-- **Squared Frobenius norm of the curvature tensor (`|∇_S ν|² = -2 K`).** When `F w ≠ 0`,
`∑ i, ∑ j, (weierstrassCurvatureMatrix F w i j) ^ 2 = -2 * weierstrassGaussCurvature F w`. -/
theorem frobeniusNormSq_weierstrassCurvatureMatrix {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    (∑ i : Fin 3, ∑ j : Fin 3, weierstrassCurvatureMatrix F w i j ^ 2) =
      -2 * weierstrassGaussCurvature F w := by
  let L := weierstrassCurvatureMatrix F w
  let u := weierstrassFrameU F w
  let v := weierstrassFrameV F w
  let c : ℝ := 4 / (‖F w‖ * (1 + ‖w‖ ^ 2) ^ 2)
  let a : ℝ := (F w).re / ‖F w‖
  let b : ℝ := (F w).im / ‖F w‖
  have hLsq : L * L = (c ^ 2 * (a ^ 2 + b ^ 2)) • (dyad u u + dyad v v) := by
    have hL : L = (c * a) • (dyad u u - dyad v v) - (c * b) • (dyad u v + dyad v u) := by
      simp only [L, c, a, b, u, v, weierstrassCurvatureMatrix_def, smul_sub, smul_smul]
    have hD11 : (dyad u u - dyad v v) * (dyad u u - dyad v v) = dyad u u + dyad v v := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, dyad_mul_dyad, dyad_mul_dyad,
        dyad_mul_dyad, dyad_mul_dyad, inner_weierstrassFrameU_self hF,
        inner_weierstrassFrameV_self hF, inner_weierstrassFrameU_weierstrassFrameV,
        inner_weierstrassFrameV_weierstrassFrameU]
      simp [sub_neg_eq_add]
    have hD12 : (dyad u u - dyad v v) * (dyad u v + dyad v u) = dyad u v - dyad v u := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, dyad_mul_dyad, dyad_mul_dyad,
        dyad_mul_dyad, dyad_mul_dyad, inner_weierstrassFrameU_self hF,
        inner_weierstrassFrameV_self hF, inner_weierstrassFrameU_weierstrassFrameV,
        inner_weierstrassFrameV_weierstrassFrameU]
      simp [sub_eq_add_neg]
    have hD21 : (dyad u v + dyad v u) * (dyad u u - dyad v v) = dyad v u - dyad u v := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, dyad_mul_dyad, dyad_mul_dyad,
        dyad_mul_dyad, dyad_mul_dyad, inner_weierstrassFrameU_self hF,
        inner_weierstrassFrameV_self hF, inner_weierstrassFrameU_weierstrassFrameV,
        inner_weierstrassFrameV_weierstrassFrameU]
      simp; abel
    have hD22 : (dyad u v + dyad v u) * (dyad u v + dyad v u) = dyad u u + dyad v v := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, dyad_mul_dyad, dyad_mul_dyad,
        dyad_mul_dyad, dyad_mul_dyad, inner_weierstrassFrameU_self hF,
        inner_weierstrassFrameV_self hF, inner_weierstrassFrameU_weierstrassFrameV,
        inner_weierstrassFrameV_weierstrassFrameU]
      simp [add_comm]
    rw [hL, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, hD11, hD12, hD21, hD22]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dyad_apply]
    ring
  rw [sum_sq_eq_trace_mul_self (isSymm_weierstrassCurvatureMatrix F w)]
  change (L * L).trace = -2 * weierstrassGaussCurvature F w
  rw [hLsq, Matrix.trace_smul, Matrix.trace_add, trace_dyad, trace_dyad,
    inner_weierstrassFrameU_self hF, inner_weierstrassFrameV_self hF,
    weierstrassGaussCurvature_def]
  have hnF : ‖F w‖ ≠ 0 := norm_ne_zero_iff.mpr hF
  have hd_ne : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne_zero w
  have hFsq : ‖F w‖ ^ 2 = (F w).re ^ 2 + (F w).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  simp only [c, a, b, smul_eq_mul]
  field_simp [hnF, hd_ne]
  rw [hFsq]; ring

/-- Polar specialization of `weierstrassCurvatureMatrix` when
`F w = Complex.exp (Phi + Complex.I * chi)`. -/
theorem weierstrassCurvatureMatrix_eq_of_exp {F : ℂ → ℂ} {w : ℂ} {Phi chi : ℝ}
    (hF : F w = Complex.exp ((Phi : ℂ) + Complex.I * (chi : ℂ))) :
    weierstrassCurvatureMatrix F w =
      (4 * Real.exp (-Phi) / (1 + ‖w‖ ^ 2) ^ 2) •
        (Real.cos chi •
            (dyad (weierstrassFrameU F w) (weierstrassFrameU F w) -
              dyad (weierstrassFrameV F w) (weierstrassFrameV F w)) -
          Real.sin chi •
            (dyad (weierstrassFrameU F w) (weierstrassFrameV F w) +
              dyad (weierstrassFrameV F w) (weierstrassFrameU F w))) := by
  obtain ⟨hre, him⟩ := exp_ofReal_add_I_mul_re_im Phi chi
  have hn := norm_exp_ofReal_add_I_mul Phi chi
  have hexp_ne : Real.exp Phi ≠ 0 := (Real.exp_pos Phi).ne'
  rw [weierstrassCurvatureMatrix_def, hF, hre, him, hn, Real.exp_neg,
    mul_div_cancel_left₀ _ hexp_ne, mul_div_cancel_left₀ _ hexp_ne]
  congr 1
  field_simp [hexp_ne, one_add_norm_sq_ne_zero w]

/-- Polar specialization of `weierstrassGaussCurvature` when
`F w = Complex.exp (Phi + Complex.I * chi)`. -/
theorem weierstrassGaussCurvature_eq_of_exp {F : ℂ → ℂ} {w : ℂ} {Phi chi : ℝ}
    (hF : F w = Complex.exp ((Phi : ℂ) + Complex.I * (chi : ℂ))) :
    weierstrassGaussCurvature F w = -16 * Real.exp (-2 * Phi) / (1 + ‖w‖ ^ 2) ^ 4 := by
  have hn := norm_exp_ofReal_add_I_mul Phi chi
  have hneg : Real.exp (-2 * Phi) = (Real.exp Phi ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) * Phi = -(2 * Phi) by ring, Real.exp_neg, two_mul, Real.exp_add, ← sq]
  rw [weierstrassGaussCurvature_def, hF, hn, hneg]
  field_simp [one_add_norm_sq_ne_zero w, (Real.exp_pos Phi).ne']

end CurvatureTensor

end WeierstrassMinimalSurface
end
