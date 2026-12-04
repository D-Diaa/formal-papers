module

public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Angular Transfinite Mean Value Interpolation and Belyaev $L_p$-Potential Fields

Planar clockwise quarter-turn geometry on `EuclideanSpace ℝ (Fin 2)`, angular transfinite mean
value interpolation (single-ray and signed multi-ray), and Belyaev's $L_p$-potential and
approximate distance fields for parameterized closed planar curves.

## Main definitions

* `PaperLib.MeanValuePotential.rot90CW`: explicit linear isometry equivalence
  $J_{\mathrm{cw}}(a, b) = (b, -a)$ on `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.MeanValuePotential.tmviWeight`, `PaperLib.MeanValuePotential.tmviInterpolant`,
  `PaperLib.MeanValuePotential.tmviRaySumWeight`,
  `PaperLib.MeanValuePotential.tmviRaySumInterpolant`: single-ray and signed multi-ray angular
  transfinite mean value total weights and interpolants.
* `PaperLib.MeanValuePotential.lpPotentialField`,
  `PaperLib.MeanValuePotential.belyaevNormConst2D`,
  `PaperLib.MeanValuePotential.lpDistanceField`,
  `PaperLib.MeanValuePotential.curvedMVCADF`,
  `PaperLib.MeanValuePotential.circleCurve`: Belyaev's $L_p$-potential field, two-dimensional
  hemispherical normalization constant, normalized $L_p$-distance field, curved mean value
  approximate distance function, and counterclockwise circle parameterization.

## Main results

* `PaperLib.MeanValuePotential.rot90CW_rot90CW`, `PaperLib.MeanValuePotential.norm_rot90CW`,
  `PaperLib.MeanValuePotential.inner_rot90CW_eq_areaForm`,
  `PaperLib.MeanValuePotential.inner_rot90CW_self`: $J_{\mathrm{cw}}^2 = -\mathrm{id}$,
  norm preservation, and $\langle u, J_{\mathrm{cw}}(v) \rangle = \omega(u, v)$, where $\omega$ is
  `EuclideanGeometry.stdPlaneOrientation.areaForm`.
* `PaperLib.MeanValuePotential.tmviInterpolant_const`,
  `PaperLib.MeanValuePotential.tmviInterpolant_smul`,
  `PaperLib.MeanValuePotential.tmviInterpolant_add`,
  `PaperLib.MeanValuePotential.tmviInterpolant_scale_radius`,
  `PaperLib.MeanValuePotential.tmviRaySumInterpolant_const`,
  `PaperLib.MeanValuePotential.tmviRaySumInterpolant_smul`,
  `PaperLib.MeanValuePotential.tmviRaySumInterpolant_scale_radius`,
  `PaperLib.MeanValuePotential.tmviRaySumInterpolant_one`,
  `PaperLib.MeanValuePotential.tmviWeight_const`,
  `PaperLib.MeanValuePotential.tmviWeight_const_pos`,
  `PaperLib.MeanValuePotential.tmviInterpolant_const_radius_const`: constant reproduction,
  homogeneity, additivity, radial scale invariance, single-ray reduction, and constant-radius
  positivity witnesses.
* `PaperLib.MeanValuePotential.lpPotentialField_eq_areaForm`,
  `PaperLib.MeanValuePotential.lpPotentialField_add_const`,
  `PaperLib.MeanValuePotential.belyaevNormConst2D_nonneg`,
  `PaperLib.MeanValuePotential.belyaevNormConst2D_pos`,
  `PaperLib.MeanValuePotential.belyaevNormConst2D_one`,
  `PaperLib.MeanValuePotential.lpDistanceField_one`,
  `PaperLib.MeanValuePotential.curvedMVCADF_pos`,
  `PaperLib.MeanValuePotential.lpDistanceField_pos`,
  `PaperLib.MeanValuePotential.lpPotentialField_circleCurve_zero`,
  `PaperLib.MeanValuePotential.lpDistanceField_circleCurve_zero`,
  `PaperLib.MeanValuePotential.curvedMVCADF_circleCurve_zero`: exact two-dimensional
  normalization constant $C_1 = 2$, $p = 1$ reduction to the curved mean value ADF, translation
  invariance, and exact evaluation at the center of a counterclockwise circle of radius $R > 0$.

## References

* Christopher Dyken and Michael S. Floater, *Transfinite mean value interpolation*,
  Computer Aided Geometric Design **26** (2009), no. 1, 117–134,
  `doi:10.1016/j.cagd.2007.12.003`.
* Solveig Bruvoll and Michael S. Floater, *Transfinite mean value interpolation in general
  dimension*, Journal of Computational and Applied Mathematics **233** (2010), no. 7, 1631–1639,
  `doi:10.1016/j.cam.2009.02.103`.
* Vadim Shapiro, *Semi-analytic geometry with R-functions*, Acta Numerica **16** (2007),
  239–303, `doi:10.1017/s096249290631001x`.
-/

public section

open MeasureTheory
open scoped EuclideanGeometry InnerProductSpace

namespace PaperLib.MeanValuePotential

/-! ### Section 1: Clockwise Quarter-Turn on `EuclideanSpace ℝ (Fin 2)` -/

section QuarterTurn

/-- Clockwise quarter-turn $J_{\mathrm{cw}}(a, b) = (b, -a)$ as a bundled linear isometry
equivalence of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot90CW : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v 1, -v 0]
  invFun v := !₂[-v 1, v 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, add_comm]

/-- Definitional expansion of `PaperLib.MeanValuePotential.rot90CW`. -/
theorem rot90CW_def (v : EuclideanSpace ℝ (Fin 2)) :
    rot90CW v = !₂[v 1, -v 0] := by rfl

/-- First coordinate of `PaperLib.MeanValuePotential.rot90CW`: `(rot90CW v) 0 = v 1`. -/
@[simp, grind =]
theorem rot90CW_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    rot90CW v 0 = v 1 := by rfl

/-- Second coordinate of `PaperLib.MeanValuePotential.rot90CW`: `(rot90CW v) 1 = -v 0`. -/
@[simp, grind =]
theorem rot90CW_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    rot90CW v 1 = -v 0 := by rfl

/-- First coordinate of `rot90CW.symm`: `(rot90CW.symm v) 0 = -v 1`. -/
@[simp, grind =]
theorem rot90CW_symm_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    rot90CW.symm v 0 = -v 1 := by rfl

/-- Second coordinate of `rot90CW.symm`: `(rot90CW.symm v) 1 = v 0`. -/
@[simp, grind =]
theorem rot90CW_symm_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    rot90CW.symm v 1 = v 0 := by rfl

/-- The inverse of `PaperLib.MeanValuePotential.rot90CW` is its negation. -/
theorem rot90CW_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    rot90CW.symm v = -rot90CW v := by
  ext i
  fin_cases i <;> simp

/-- Applying `PaperLib.MeanValuePotential.rot90CW` twice negates every planar vector:
$J_{\mathrm{cw}}^2 = -\mathrm{id}$. -/
@[simp, grind =]
theorem rot90CW_rot90CW (v : EuclideanSpace ℝ (Fin 2)) :
    rot90CW (rot90CW v) = -v := by
  ext i
  fin_cases i <;> simp

/-- `PaperLib.MeanValuePotential.rot90CW` preserves the Euclidean norm. -/
theorem norm_rot90CW (v : EuclideanSpace ℝ (Fin 2)) :
    ‖rot90CW v‖ = ‖v‖ :=
  rot90CW.norm_map v

/-- Inner product with `PaperLib.MeanValuePotential.rot90CW` coincides with the standard planar
area form: $\langle u, J_{\mathrm{cw}}(v) \rangle = \omega(u, v) = u_0 v_1 - u_1 v_0$. -/
theorem inner_rot90CW_eq_areaForm (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, rot90CW v⟫_ℝ = EuclideanGeometry.stdPlaneOrientation.areaForm u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  simp only [star_trivial, rot90CW_apply_zero, rot90CW_apply_one]
  ring

/-- Every planar vector is orthogonal to its clockwise quarter-turn. -/
@[simp, grind =]
theorem inner_rot90CW_self (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, rot90CW v⟫_ℝ = 0 := by
  rw [inner_rot90CW_eq_areaForm, EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self]

end QuarterTurn

/-! ### Section 2: Angular Transfinite Mean Value Interpolation -/

section TMVI

/-- Angular transfinite mean value total weight
$W_{\mathrm{tmvi}}(\rho) = \int_0^{2\pi} \rho(\theta)^{-1}\,\mathrm{d}\theta$. -/
noncomputable def tmviWeight (ρ : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), (ρ θ)⁻¹

/-- Definitional expansion of `PaperLib.MeanValuePotential.tmviWeight`. -/
theorem tmviWeight_def (ρ : ℝ → ℝ) :
    tmviWeight ρ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (ρ θ)⁻¹ := by rfl

/-- Angular transfinite mean value interpolant
$\mathcal{I}_{\mathrm{tmvi}}(\rho, f) = W_{\mathrm{tmvi}}(\rho)^{-1}
\int_0^{2\pi} f(\theta) / \rho(\theta)\,\mathrm{d}\theta$. -/
noncomputable def tmviInterpolant (ρ f : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ / ρ θ) / tmviWeight ρ

/-- Definitional expansion of `PaperLib.MeanValuePotential.tmviInterpolant`. -/
theorem tmviInterpolant_def (ρ f : ℝ → ℝ) :
    tmviInterpolant ρ f = (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ / ρ θ) / tmviWeight ρ := by rfl

/-- Signed multi-ray transfinite mean value total weight
$\int_0^{2\pi} \sum_{k=0}^{m-1} \sigma_k / \rho_k(\theta)\,\mathrm{d}\theta$. -/
noncomputable def tmviRaySumWeight {m : ℕ} (σ : Fin m → ℝ) (ρ : Fin m → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin m, σ k / ρ k θ

/-- Definitional expansion of `PaperLib.MeanValuePotential.tmviRaySumWeight`. -/
theorem tmviRaySumWeight_def {m : ℕ} (σ : Fin m → ℝ) (ρ : Fin m → ℝ → ℝ) :
    tmviRaySumWeight σ ρ = ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin m, σ k / ρ k θ := by rfl

/-- Signed multi-ray transfinite mean value interpolant
$\bigl(\int_0^{2\pi} \sum_{k=0}^{m-1} \sigma_k f_k(\theta) / \rho_k(\theta)\,\mathrm{d}\theta\bigr)
/ W_{\mathrm{ray}}(\sigma, \rho)$. -/
noncomputable def tmviRaySumInterpolant {m : ℕ} (σ : Fin m → ℝ)
    (ρ f : Fin m → ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin m, σ k * f k θ / ρ k θ) /
    tmviRaySumWeight σ ρ

/-- Definitional expansion of `PaperLib.MeanValuePotential.tmviRaySumInterpolant`. -/
theorem tmviRaySumInterpolant_def {m : ℕ} (σ : Fin m → ℝ) (ρ f : Fin m → ℝ → ℝ) :
    tmviRaySumInterpolant σ ρ f =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin m, σ k * f k θ / ρ k θ) /
        tmviRaySumWeight σ ρ := by rfl

/-- **Constant reproduction**: whenever $W_{\mathrm{tmvi}}(\rho) \ne 0$, the transfinite mean
value interpolant reproduces every constant function $c \in \mathbb{R}$. -/
theorem tmviInterpolant_const (ρ : ℝ → ℝ) (c : ℝ) (hW : tmviWeight ρ ≠ 0) :
    tmviInterpolant ρ (fun _ ↦ c) = c := by
  rw [tmviInterpolant_def]
  have hnum : (fun θ ↦ c / ρ θ) = fun θ ↦ c * (ρ θ)⁻¹ := by
    ext θ; exact div_eq_mul_inv c (ρ θ)
  rw [hnum, intervalIntegral.integral_const_mul, ← tmviWeight_def, mul_div_cancel_right₀ c hW]

/-- **Scalar homogeneity**: `PaperLib.MeanValuePotential.tmviInterpolant` is homogeneous in the
boundary data $f$. -/
theorem tmviInterpolant_smul (ρ f : ℝ → ℝ) (α : ℝ) :
    tmviInterpolant ρ (fun θ ↦ α * f θ) = α * tmviInterpolant ρ f := by
  rw [tmviInterpolant_def, tmviInterpolant_def]
  have hmul : (fun θ ↦ α * f θ / ρ θ) = fun θ ↦ α * (f θ / ρ θ) := by
    ext θ; ring
  rw [hmul, intervalIntegral.integral_const_mul, mul_div_assoc]

/-- **Additivity**: `PaperLib.MeanValuePotential.tmviInterpolant` is additive in integrable
boundary data. -/
theorem tmviInterpolant_add (ρ f g : ℝ → ℝ)
    (hf : IntervalIntegrable (fun θ ↦ f θ / ρ θ) volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable (fun θ ↦ g θ / ρ θ) volume 0 (2 * Real.pi)) :
    tmviInterpolant ρ (fun θ ↦ f θ + g θ) = tmviInterpolant ρ f + tmviInterpolant ρ g := by
  rw [tmviInterpolant_def, tmviInterpolant_def, tmviInterpolant_def]
  have hadd : (fun θ ↦ (f θ + g θ) / ρ θ) = fun θ ↦ f θ / ρ θ + g θ / ρ θ := by
    ext θ; exact add_div (f θ) (g θ) (ρ θ)
  rw [hadd, intervalIntegral.integral_add hf hg, add_div]

/-- Scaling the radial distance function $\rho$ by $c \in \mathbb{R}$ scales
`PaperLib.MeanValuePotential.tmviWeight` by $c^{-1}$. -/
theorem tmviWeight_scale_radius (ρ : ℝ → ℝ) (c : ℝ) :
    tmviWeight (fun θ ↦ c * ρ θ) = c⁻¹ * tmviWeight ρ := by
  rw [tmviWeight_def, tmviWeight_def]
  simp only [mul_inv, intervalIntegral.integral_const_mul]

/-- **Radial scale invariance**: scaling $\rho$ by any nonzero scalar $c \ne 0$ leaves
`PaperLib.MeanValuePotential.tmviInterpolant` invariant. -/
theorem tmviInterpolant_scale_radius (ρ f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    tmviInterpolant (fun θ ↦ c * ρ θ) f = tmviInterpolant ρ f := by
  rw [tmviInterpolant_def, tmviInterpolant_def, tmviWeight_scale_radius]
  have hnum : (fun θ ↦ f θ / (c * ρ θ)) = fun θ ↦ c⁻¹ * (f θ / ρ θ) := by
    ext θ; ring
  rw [hnum, intervalIntegral.integral_const_mul, mul_div_mul_left _ _ (inv_ne_zero hc)]

/-- **Constant reproduction for signed multi-ray interpolation**: whenever
`tmviRaySumWeight σ ρ ≠ 0`, `tmviRaySumInterpolant` reproduces every constant $c \in \mathbb{R}$. -/
theorem tmviRaySumInterpolant_const {m : ℕ} (σ : Fin m → ℝ) (ρ : Fin m → ℝ → ℝ) (c : ℝ)
    (hW : tmviRaySumWeight σ ρ ≠ 0) :
    tmviRaySumInterpolant σ ρ (fun _ _ ↦ c) = c := by
  rw [tmviRaySumInterpolant_def]
  have hnum : (fun θ ↦ ∑ k : Fin m, σ k * c / ρ k θ) =
      fun θ ↦ c * ∑ k : Fin m, σ k / ρ k θ := by
    ext θ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hnum, intervalIntegral.integral_const_mul, ← tmviRaySumWeight_def,
    mul_div_cancel_right₀ c hW]

/-- **Scalar homogeneity for signed multi-ray interpolation**. -/
theorem tmviRaySumInterpolant_smul {m : ℕ} (σ : Fin m → ℝ) (ρ f : Fin m → ℝ → ℝ) (α : ℝ) :
    tmviRaySumInterpolant σ ρ (fun k θ ↦ α * f k θ) = α * tmviRaySumInterpolant σ ρ f := by
  rw [tmviRaySumInterpolant_def, tmviRaySumInterpolant_def]
  have hnum : (fun θ ↦ ∑ k : Fin m, σ k * (α * f k θ) / ρ k θ) =
      fun θ ↦ α * ∑ k : Fin m, σ k * f k θ / ρ k θ := by
    ext θ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hnum, intervalIntegral.integral_const_mul, mul_div_assoc]

/-- **Radial scale invariance for signed multi-ray interpolation**: scaling every ray distance
$\rho_k$ by $c \ne 0$ leaves `PaperLib.MeanValuePotential.tmviRaySumInterpolant` invariant. -/
theorem tmviRaySumInterpolant_scale_radius {m : ℕ} (σ : Fin m → ℝ) (ρ f : Fin m → ℝ → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    tmviRaySumInterpolant σ (fun k θ ↦ c * ρ k θ) f = tmviRaySumInterpolant σ ρ f := by
  rw [tmviRaySumInterpolant_def, tmviRaySumInterpolant_def, tmviRaySumWeight_def,
    tmviRaySumWeight_def]
  have hnum : (fun θ ↦ ∑ k : Fin m, σ k * f k θ / (c * ρ k θ)) =
      fun θ ↦ c⁻¹ * ∑ k : Fin m, σ k * f k θ / ρ k θ := by
    ext θ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hden : (fun θ ↦ ∑ k : Fin m, σ k / (c * ρ k θ)) =
      fun θ ↦ c⁻¹ * ∑ k : Fin m, σ k / ρ k θ := by
    ext θ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hnum, hden, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    mul_div_mul_left _ _ (inv_ne_zero hc)]

/-- For a single ray ($m = 1$) with sign $\sigma_0 = 1$, `tmviRaySumWeight` reduces to
`tmviWeight`. -/
@[simp, grind =]
theorem tmviRaySumWeight_one (ρ : ℝ → ℝ) :
    tmviRaySumWeight ![1] ![ρ] = tmviWeight ρ := by
  simp [tmviRaySumWeight_def, tmviWeight_def, div_eq_mul_inv]

/-- For a single ray ($m = 1$) with sign $\sigma_0 = 1$, `tmviRaySumInterpolant` reduces to
`tmviInterpolant`. -/
@[simp, grind =]
theorem tmviRaySumInterpolant_one (ρ f : ℝ → ℝ) :
    tmviRaySumInterpolant ![1] ![ρ] ![f] = tmviInterpolant ρ f := by
  simp [tmviRaySumInterpolant_def, tmviInterpolant_def]

/-- Exact evaluation of `PaperLib.MeanValuePotential.tmviWeight` for a constant radius
$\rho \equiv R$: $W_{\mathrm{tmvi}}(R) = 2\pi / R$. -/
@[simp]
theorem tmviWeight_const (R : ℝ) :
    tmviWeight (fun _ ↦ R) = 2 * Real.pi / R := by
  rw [tmviWeight_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv]

/-- Non-vacuity witness: for any constant radius $R > 0$, `tmviWeight (fun _ ↦ R) > 0`. -/
theorem tmviWeight_const_pos {R : ℝ} (hR : 0 < R) :
    0 < tmviWeight (fun _ ↦ R) := by
  rw [tmviWeight_const]
  exact div_pos Real.two_pi_pos hR

/-- Active constant-reproduction witness on a circle of constant radius $R > 0$. -/
theorem tmviInterpolant_const_radius_const {R : ℝ} (hR : 0 < R) (c : ℝ) :
    tmviInterpolant (fun _ ↦ R) (fun _ ↦ c) = c :=
  tmviInterpolant_const (fun _ ↦ R) c (tmviWeight_const_pos hR).ne'

end TMVI

/-! ### Section 3: Belyaev $L_p$-Potential Fields for Curved Domains -/

section BelyaevLp

/-- Belyaev $L_p$-potential field
$W_p(c; x) = \int_0^1 \langle c(t) - x, J_{\mathrm{cw}}(c'(t)) \rangle / \|c(t) - x\|^{2 + p}
\,\mathrm{d}t$ for a parameterized planar curve $c : \mathbb{R} \to \mathbb{R}^2$. -/
noncomputable def lpPotentialField (c : ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in (0 : ℝ)..1, ⟪c t - x, rot90CW (deriv c t)⟫_ℝ / ‖c t - x‖ ^ (2 + p)

/-- Definitional expansion of `PaperLib.MeanValuePotential.lpPotentialField`. -/
theorem lpPotentialField_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lpPotentialField c p x =
      ∫ t in (0 : ℝ)..1, ⟪c t - x, rot90CW (deriv c t)⟫_ℝ / ‖c t - x‖ ^ (2 + p) := by rfl

/-- Area-form representation of `PaperLib.MeanValuePotential.lpPotentialField` using
`EuclideanGeometry.stdPlaneOrientation.areaForm`. -/
theorem lpPotentialField_eq_areaForm (c : ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lpPotentialField c p x =
      ∫ t in (0 : ℝ)..1,
        EuclideanGeometry.stdPlaneOrientation.areaForm (c t - x) (deriv c t) /
          ‖c t - x‖ ^ (2 + p) := by
  rw [lpPotentialField_def]
  simp_rw [inner_rot90CW_eq_areaForm]

/-- Translation invariance of `PaperLib.MeanValuePotential.lpPotentialField`: shifting both the
curve $c$ and the query point $x$ by any $v \in \mathbb{R}^2$ leaves $W_p$ unchanged. -/
theorem lpPotentialField_add_const (c : ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    lpPotentialField (fun t ↦ c t + v) p (x + v) = lpPotentialField c p x := by
  rw [lpPotentialField_def, lpPotentialField_def]
  congr 1
  ext t
  rw [add_sub_add_right_eq_sub, deriv_add_const]

/-- Two-dimensional Belyaev hemispherical normalization constant
$C_p = \int_{-\pi/2}^{\pi/2} (\cos\theta)^p\,\mathrm{d}\theta$. -/
noncomputable def belyaevNormConst2D (p : ℝ) : ℝ :=
  ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ p

/-- Definitional expansion of `PaperLib.MeanValuePotential.belyaevNormConst2D`. -/
theorem belyaevNormConst2D_def (p : ℝ) :
    belyaevNormConst2D p = ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ p := by rfl

/-- For every real exponent $p$, `PaperLib.MeanValuePotential.belyaevNormConst2D p` is
nonnegative. -/
theorem belyaevNormConst2D_nonneg (p : ℝ) : 0 ≤ belyaevNormConst2D p := by
  rw [belyaevNormConst2D_def]
  refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ hθ ↦ ?_
  rw [neg_div] at hθ
  exact Real.rpow_nonneg (Real.cos_nonneg_of_mem_Icc hθ) p

/-- For every nonnegative exponent $p \ge 0$, `PaperLib.MeanValuePotential.belyaevNormConst2D p`
is strictly positive. -/
theorem belyaevNormConst2D_pos {p : ℝ} (hp : 0 ≤ p) : 0 < belyaevNormConst2D p := by
  rw [belyaevNormConst2D_def]
  refine intervalIntegral.integral_pos (by linarith [Real.pi_pos]) ?_ ?_ ⟨0, ?_, ?_⟩
  · refine ContinuousOn.rpow_const Real.continuous_cos.continuousOn fun θ _ ↦ Or.inr hp
  · intro θ hθ
    rw [neg_div] at hθ
    exact Real.rpow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩) p
  · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · simp

/-- Exact evaluation at $p = 1$: $C_1 = \int_{-\pi/2}^{\pi/2} \cos\theta\,\mathrm{d}\theta = 2$. -/
@[simp, grind =]
theorem belyaevNormConst2D_one : belyaevNormConst2D 1 = 2 := by
  rw [belyaevNormConst2D_def]
  simp only [Real.rpow_one]
  rw [integral_cos, neg_div, Real.sin_neg, Real.sin_pi_div_two]
  ring

/-- Normalized Belyaev $L_p$-distance field
$\phi_p(c; x) = \bigl(C_p / W_p(c; x)\bigr)^{1/p}$. -/
noncomputable def lpDistanceField (c : ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (belyaevNormConst2D p / lpPotentialField c p x) ^ (1 / p)

/-- Definitional expansion of `PaperLib.MeanValuePotential.lpDistanceField`. -/
theorem lpDistanceField_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lpDistanceField c p x = (belyaevNormConst2D p / lpPotentialField c p x) ^ (1 / p) := by rfl

/-- Curved-domain mean value approximate distance function
$\phi_{\mathrm{cmvc}}(c; x) = 2 / W_1(c; x)$. -/
noncomputable def curvedMVCADF (c : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 / lpPotentialField c 1 x

/-- Definitional expansion of `PaperLib.MeanValuePotential.curvedMVCADF`. -/
theorem curvedMVCADF_def (c : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    curvedMVCADF c x = 2 / lpPotentialField c 1 x := by rfl

/-- At $p = 1$, `PaperLib.MeanValuePotential.lpDistanceField` coincides with
`PaperLib.MeanValuePotential.curvedMVCADF`. -/
@[simp, grind =]
theorem lpDistanceField_one (c : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    lpDistanceField c 1 x = curvedMVCADF c x := by
  rw [lpDistanceField_def, belyaevNormConst2D_one, div_one, Real.rpow_one, curvedMVCADF_def]

/-- Positivity of `PaperLib.MeanValuePotential.curvedMVCADF` wherever $W_1(c; x) > 0$. -/
theorem curvedMVCADF_pos {c : ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hW : 0 < lpPotentialField c 1 x) :
    0 < curvedMVCADF c x :=
  div_pos zero_lt_two hW

/-- Positivity of `PaperLib.MeanValuePotential.lpDistanceField` for $p \ge 0$ wherever
$W_p(c; x) > 0$. -/
theorem lpDistanceField_pos {c : ℝ → EuclideanSpace ℝ (Fin 2)} {p : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hp : 0 ≤ p) (hW : 0 < lpPotentialField c p x) :
    0 < lpDistanceField c p x := by
  rw [lpDistanceField_def]
  exact Real.rpow_pos_of_pos (div_pos (belyaevNormConst2D_pos hp) hW) (1 / p)

/-! ### Section 4: Exact Counterclockwise Circle Evaluation -/

/-- Counterclockwise circle $c_R(t) = (R\cos(2\pi t), R\sin(2\pi t))$ of radius $R$ centered at
the origin in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circleCurve (R : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[R * Real.cos (2 * Real.pi * t), R * Real.sin (2 * Real.pi * t)]

/-- Definitional expansion of `PaperLib.MeanValuePotential.circleCurve`. -/
theorem circleCurve_def (R : ℝ) (t : ℝ) :
    circleCurve R t =
      !₂[R * Real.cos (2 * Real.pi * t), R * Real.sin (2 * Real.pi * t)] := by rfl

/-- First coordinate of `PaperLib.MeanValuePotential.circleCurve`. -/
@[simp, grind =]
theorem circleCurve_apply_zero (R t : ℝ) :
    circleCurve R t 0 = R * Real.cos (2 * Real.pi * t) := by rfl

/-- Second coordinate of `PaperLib.MeanValuePotential.circleCurve`. -/
@[simp, grind =]
theorem circleCurve_apply_one (R t : ℝ) :
    circleCurve R t 1 = R * Real.sin (2 * Real.pi * t) := by rfl

/-- Euclidean norm of `PaperLib.MeanValuePotential.circleCurve R t` equals `|R|`. -/
@[simp, grind =]
theorem norm_circleCurve (R t : ℝ) : ‖circleCurve R t‖ = |R| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [circleCurve_apply_zero, circleCurve_apply_one, Real.norm_eq_abs, sq_abs]
  have hsq : (R * Real.cos (2 * Real.pi * t)) ^ 2 + (R * Real.sin (2 * Real.pi * t)) ^ 2 =
      R ^ 2 := by
    calc (R * Real.cos (2 * Real.pi * t)) ^ 2 + (R * Real.sin (2 * Real.pi * t)) ^ 2
        = R ^ 2 * (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- For $R \ge 0$, `‖circleCurve R t‖ = R`. -/
theorem norm_circleCurve_of_nonneg {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖circleCurve R t‖ = R := by
  rw [norm_circleCurve, abs_of_nonneg hR]

/-- Explicit derivative of `PaperLib.MeanValuePotential.circleCurve R` at every
$t \in \mathbb{R}$: $c_R'(t) = (-2\pi R\sin(2\pi t), 2\pi R\cos(2\pi t))$. -/
theorem hasDerivAt_circleCurve (R t : ℝ) :
    HasDerivAt (circleCurve R)
      !₂[-2 * Real.pi * R * Real.sin (2 * Real.pi * t),
        2 * Real.pi * R * Real.cos (2 * Real.pi * t)] t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun s : ℝ ↦ R * Real.cos (2 * Real.pi * s))
      (-2 * Real.pi * R * Real.sin (2 * Real.pi * t)) t := by
    have h := ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin).const_mul R
    exact h.congr_deriv (by ring)
  have hsin : HasDerivAt (fun s : ℝ ↦ R * Real.sin (2 * Real.pi * s))
      (2 * Real.pi * R * Real.cos (2 * Real.pi * t)) t := by
    have h := ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin).const_mul R
    exact h.congr_deriv (by ring)
  have hdecomp : circleCurve R =
      fun s ↦ (R * Real.cos (2 * Real.pi * s)) • (!₂[(1 : ℝ), 0]) +
        (R * Real.sin (2 * Real.pi * s)) • (!₂[(0 : ℝ), 1]) := by
    ext s i
    fin_cases i <;> simp
  have hvec : (-2 * Real.pi * R * Real.sin (2 * Real.pi * t)) • (!₂[(1 : ℝ), 0]) +
      (2 * Real.pi * R * Real.cos (2 * Real.pi * t)) • (!₂[(0 : ℝ), 1]) =
      !₂[-2 * Real.pi * R * Real.sin (2 * Real.pi * t),
        2 * Real.pi * R * Real.cos (2 * Real.pi * t)] := by
    ext i
    fin_cases i <;> simp
  rw [hdecomp, ← hvec]
  exact (hcos.smul_const (!₂[(1 : ℝ), 0])).add (hsin.smul_const (!₂[(0 : ℝ), 1]))

/-- Closed form of `deriv (circleCurve R) t`. -/
@[simp, grind =]
theorem deriv_circleCurve (R t : ℝ) :
    deriv (circleCurve R) t =
      !₂[-2 * Real.pi * R * Real.sin (2 * Real.pi * t),
        2 * Real.pi * R * Real.cos (2 * Real.pi * t)] :=
  (hasDerivAt_circleCurve R t).deriv

/-- Rotating the circle velocity vector clockwise by $\pi / 2$ yields $2\pi\, c_R(t)$. -/
theorem rot90CW_deriv_circleCurve (R t : ℝ) :
    rot90CW (deriv (circleCurve R) t) = (2 * Real.pi) • circleCurve R t := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, rot90CW_apply_zero, deriv_circleCurve,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.smul_apply, smul_eq_mul,
      circleCurve_apply_zero]
    ring
  · simp only [Fin.mk_one, Fin.isValue, rot90CW_apply_one, deriv_circleCurve,
      Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul, circleCurve_apply_one]
    ring

/-- Exact numerator identity for the counterclockwise circle:
$\langle c_R(t), J_{\mathrm{cw}}(c_R'(t)) \rangle = 2\pi R^2$ for all $R, t \in \mathbb{R}$. -/
theorem inner_circleCurve_rot90CW_deriv (R t : ℝ) :
    ⟪circleCurve R t, rot90CW (deriv (circleCurve R) t)⟫_ℝ = 2 * Real.pi * R ^ 2 := by
  rw [rot90CW_deriv_circleCurve, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_circleCurve, sq_abs]

/-- Exact Belyaev $L_p$-potential at the origin for the counterclockwise circle of radius $R > 0$:
$W_p(c_R; 0) = 2\pi / R^p$. -/
theorem lpPotentialField_circleCurve_zero {R : ℝ} (hR : 0 < R) (p : ℝ) :
    lpPotentialField (circleCurve R) p 0 = 2 * Real.pi / R ^ p := by
  rw [lpPotentialField_def]
  have hint : (fun t : ℝ ↦
      ⟪circleCurve R t - 0, rot90CW (deriv (circleCurve R) t)⟫_ℝ /
        ‖circleCurve R t - 0‖ ^ (2 + p)) = fun _ ↦ 2 * Real.pi / R ^ p := by
    ext t
    rw [sub_zero, inner_circleCurve_rot90CW_deriv, norm_circleCurve_of_nonneg hR.le,
      Real.rpow_add hR, Real.rpow_two]
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
    field_simp [hR2]
  rw [hint, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Exact Belyaev $L_p$-distance field at the origin for the counterclockwise circle of radius
$R > 0$ and exponent $p > 0$: $\phi_p(c_R; 0) = (C_p / (2\pi))^{1/p} R$. -/
theorem lpDistanceField_circleCurve_zero {R p : ℝ} (hR : 0 < R) (hp : 0 < p) :
    lpDistanceField (circleCurve R) p 0 = (belyaevNormConst2D p / (2 * Real.pi)) ^ (1 / p) * R := by
  rw [lpDistanceField_def, lpPotentialField_circleCurve_zero hR p]
  have hrewrite : belyaevNormConst2D p / (2 * Real.pi / R ^ p) =
      (belyaevNormConst2D p / (2 * Real.pi)) * R ^ p := by
    rw [div_div_eq_mul_div, mul_div_right_comm]
  rw [hrewrite, Real.mul_rpow (div_nonneg (belyaevNormConst2D_nonneg p) Real.two_pi_pos.le)
    (Real.rpow_nonneg hR.le p), ← Real.rpow_mul hR.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Exact curved mean value ADF at the origin for the counterclockwise circle of radius $R > 0$:
$\phi_{\mathrm{cmvc}}(c_R; 0) = R / \pi$. -/
theorem curvedMVCADF_circleCurve_zero {R : ℝ} (hR : 0 < R) :
    curvedMVCADF (circleCurve R) 0 = R / Real.pi := by
  rw [curvedMVCADF_def, lpPotentialField_circleCurve_zero hR 1, Real.rpow_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

end BelyaevLp

end PaperLib.MeanValuePotential
