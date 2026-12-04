module

public import PaperLib.Geometry.Sphere.EquatorialFrame
public import PaperLib.Geometry.Sphere.DualCurveFrenet
public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import TauCeti.Topology.FilledHull

public import PaperLib.Geometry.Sphere.VoronoiComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Calculus.Sard.LowEqualDimension
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Reparam
import TauCeti.Analysis.Green.IndexOne
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Gnomonic Projection and the Spherical Stokes Centroid Formula

Working on `E3 = EuclideanSpace ℝ (Fin 3)` and `S2 = Metric.sphere (0 : E3) 1`, this module
constructs the gnomonic chart onto an open hemisphere `Metric.openHemisphere (e₀ : E3)` and proves
the spherical Stokes centroid formula:

1. **Gnomonic projection and planar coordinates**:
   - `Geometry.Sphere.gnomonicChart` (`g(w) = (1 + ‖w‖²)⁻¹/² • (e₀ + w)`),
   - `Geometry.Sphere.gnomonicChartInv` (`g⁻¹(u) = ⟪u, e₀⟫⁻¹ • u - e₀`),
   - `Geometry.Sphere.gnomonicPlaneIso` (`Φ(z) = z.re • b₀(e₀) + z.im • b₁(e₀)`),
   - `Geometry.Sphere.gnomonicPlaneMap` (`Π(v) = ⟨⟪v, b₀⟫ / ⟪v, e₀⟫, ⟪v, b₁⟫ / ⟪v, e₀⟫⟩`).
2. **Gnomonic Jacobian (`Geometry.Sphere.gnomonic_lintegral_jacobian`,
   `Geometry.Sphere.gnomonic_jacobian`)**: for every Borel set `A ⊆ (ℝ ∙ e₀)ᗮ`, integrating `f`
   over `gnomonicChart e₀ '' A` with respect to `(volume : Measure E3).toSphere` equals integrating
   `(1 + ‖w‖²) ^ (-3 / 2) • f (gnomonicChart e₀ w)` over `A`.
3. **Spherical Stokes centroid formula (`Geometry.Sphere.spherical_stokes_centroid`)**: for any
   `C¹` closed unit curve `γ` on `[0, ℓ]` inside the open hemisphere of `e₀` whose planar gnomonic
   projection `η = gnomonicPlaneMap e₀ ∘ γ` has winding number `1` on the interior of its filled
   hull `H`, the spherical centroid over `Ω = gnomonicChart e₀ '' (gnomonicPlaneIso e₀ '' H)` equals
   `(1 / 2) • ∫ t in 0..ℓ, cross3 (γ t) (deriv γ t)`.
4. **Spherical cap centroid witness (`Geometry.Sphere.spherical_cap_stokes_witness`)**: evaluates
   `∫ u in Metric.closedSphericalCap (stdBasisS2 2) (cos ω), (u : E3) = (π * sin² ω) • stdBasisS2 2`
   for every `ω ∈ (0, π / 2)` via `spherical_stokes_centroid`.

## Main declarations

- `Geometry.Sphere.gnomonicChart`, `Geometry.Sphere.gnomonicChartInv`,
  `Geometry.Sphere.gnomonicPlaneIso`, `Geometry.Sphere.gnomonicPlaneMap`
- `Geometry.Sphere.gnomonic_lintegral_jacobian`, `Geometry.Sphere.gnomonic_jacobian`
- `Geometry.Sphere.spherical_stokes_centroid`, `Geometry.Sphere.spherical_cap_stokes_witness`
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Matrix Topology

namespace Geometry.Sphere

/-! ### 1. Gnomonic Chart and Planar Coordinate Maps -/

section GnomonicDefs

private lemma norm_pole_add_orth_sq (e₀ : S2) (w : (ℝ ∙ (e₀ : E3))ᗮ) :
    ‖(e₀ : E3) + (w : E3)‖ ^ 2 = 1 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2,
    mul_zero, add_zero, norm_eq_of_mem_sphere, one_pow, Submodule.norm_coe]

private lemma gnomonic_mem_sphere (e₀ : S2) (w : (ℝ ∙ (e₀ : E3))ᗮ) :
    (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • ((e₀ : E3) + (w : E3)) ∈ Metric.sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
  have hsq := norm_pole_add_orth_sq e₀ w
  have hn : ‖(e₀ : E3) + (w : E3)‖ = Real.sqrt (1 + ‖w‖ ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hn, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

/-- Gnomonic chart `g(w) = (1 + ‖w‖²)⁻¹/² • (e₀ + w)` from `(ℝ ∙ (e₀ : E3))ᗮ` into `S2`. -/
def gnomonicChart (e₀ : S2) (w : (ℝ ∙ (e₀ : E3))ᗮ) : S2 :=
  ⟨(Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • ((e₀ : E3) + (w : E3)), gnomonic_mem_sphere e₀ w⟩

/-- Definitional unfolding of `Geometry.Sphere.gnomonicChart`. -/
theorem gnomonicChart_def (e₀ : S2) (w : (ℝ ∙ (e₀ : E3))ᗮ) :
    (gnomonicChart e₀ w : E3) = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • ((e₀ : E3) + (w : E3)) := by
  unfold gnomonicChart; rfl

@[simp]
theorem coe_gnomonicChart (e₀ : S2) (w : (ℝ ∙ (e₀ : E3))ᗮ) :
    (gnomonicChart e₀ w : E3) = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • ((e₀ : E3) + (w : E3)) := by
  unfold gnomonicChart; rfl

/-- Continuity of `gnomonicChart e₀`. -/
@[continuity, fun_prop]
theorem continuous_gnomonicChart (e₀ : S2) : Continuous (gnomonicChart e₀) := by
  unfold gnomonicChart
  refine Continuous.subtype_mk ?_ _
  exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
    fun x ↦ (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖))).ne').smul
    (continuous_const.add continuous_subtype_val)

/-- Inner product of `gnomonicChart e₀ w` with the pole `e₀`. -/
theorem inner_gnomonicChart_pole (e₀ : S2) (w : (ℝ ∙ (e₀ : E3))ᗮ) :
    ⟪(gnomonicChart e₀ w : E3), (e₀ : E3)⟫_ℝ = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ := by
  rw [coe_gnomonicChart, real_inner_smul_left, inner_add_left,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2, add_zero, mul_one]

/-- Every point in the image of `gnomonicChart e₀` lies in `Metric.openHemisphere (e₀ : E3)`. -/
theorem gnomonicChart_mem_openHemisphere (e₀ : S2) (w : (ℝ ∙ (e₀ : E3))ᗮ) :
    gnomonicChart e₀ w ∈ Metric.openHemisphere (e₀ : E3) := by
  rw [Metric.mem_openHemisphere, inner_gnomonicChart_pole]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- Inverse gnomonic projection `g⁻¹(u) = ⟪u, e₀⟫⁻¹ • u - e₀` on `S2` (extended via projection
when `⟪u, e₀⟫ = 0`). -/
def gnomonicChartInv (e₀ : S2) (u : S2) : (ℝ ∙ (e₀ : E3))ᗮ :=
  ⟨(⟪(u : E3), (e₀ : E3)⟫_ℝ)⁻¹ • (u : E3) -
      ⟪(⟪(u : E3), (e₀ : E3)⟫_ℝ)⁻¹ • (u : E3), (e₀ : E3)⟫_ℝ • (e₀ : E3),
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
      rw [inner_sub_left]
      conv_rhs => rw [← sub_self ⟪(⟪(u : E3), (e₀ : E3)⟫_ℝ)⁻¹ • (u : E3), (e₀ : E3)⟫_ℝ]
      congr 1
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow,
        mul_one]⟩

/-- Ambient coercion of `gnomonicChartInv e₀ u` for `u ∈ Metric.openHemisphere (e₀ : E3)`. -/
theorem coe_gnomonicChartInv_of_mem {e₀ : S2} {u : S2} (hu : u ∈ Metric.openHemisphere (e₀ : E3)) :
    (gnomonicChartInv e₀ u : E3) = (⟪(u : E3), (e₀ : E3)⟫_ℝ)⁻¹ • (u : E3) - (e₀ : E3) := by
  have hpos : 0 < ⟪(u : E3), (e₀ : E3)⟫_ℝ := Metric.mem_openHemisphere.mp hu
  unfold gnomonicChartInv
  dsimp only
  rw [real_inner_smul_left, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Left inverse law `gnomonicChartInv e₀ (gnomonicChart e₀ w) = w`. -/
@[simp]
theorem gnomonicChartInv_gnomonicChart (e₀ : S2) (w : (ℝ ∙ (e₀ : E3))ᗮ) :
    gnomonicChartInv e₀ (gnomonicChart e₀ w) = w := by
  apply Subtype.ext
  rw [coe_gnomonicChartInv_of_mem (gnomonicChart_mem_openHemisphere e₀ w),
    inner_gnomonicChart_pole, inv_inv, coe_gnomonicChart, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_smul, add_sub_cancel_left]

/-- Right inverse law `gnomonicChart e₀ (gnomonicChartInv e₀ u) = u` on `openHemisphere e₀`. -/
theorem gnomonicChart_gnomonicChartInv {e₀ : S2} {u : S2}
    (hu : u ∈ Metric.openHemisphere (e₀ : E3)) :
    gnomonicChart e₀ (gnomonicChartInv e₀ u) = u := by
  have hpos : 0 < ⟪(u : E3), (e₀ : E3)⟫_ℝ := Metric.mem_openHemisphere.mp hu
  apply Subtype.ext
  have hw := coe_gnomonicChartInv_of_mem hu
  have hnorm_sq : 1 + ‖gnomonicChartInv e₀ u‖ ^ 2 = (⟪(u : E3), (e₀ : E3)⟫_ℝ)⁻¹ ^ 2 := by
    rw [← norm_pole_add_orth_sq e₀, hw, add_sub_cancel, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, sq_abs]
  rw [coe_gnomonicChart, hnorm_sq, Real.sqrt_sq (inv_nonneg.mpr hpos.le), inv_inv, hw,
    add_sub_cancel, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Injectivity of `gnomonicChart e₀`. -/
theorem gnomonicChart_injective (e₀ : S2) : Function.Injective (gnomonicChart e₀) :=
  Function.LeftInverse.injective (gnomonicChartInv_gnomonicChart e₀)

/-- `gnomonicChartInv e₀` is continuous on `Metric.openHemisphere (e₀ : E3)`. -/
theorem continuousOn_gnomonicChartInv (e₀ : S2) :
    ContinuousOn (gnomonicChartInv e₀) (Metric.openHemisphere (e₀ : E3)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  unfold gnomonicChartInv
  have hpos : ∀ u : Metric.openHemisphere (e₀ : E3), ⟪(u.1 : E3), (e₀ : E3)⟫_ℝ ≠ 0 :=
    fun u ↦ (Metric.mem_openHemisphere.mp u.2).ne'
  have hc_e : Continuous (fun _ : Metric.openHemisphere (e₀ : E3) ↦ (e₀ : E3)) :=
    continuous_const
  have hc_u : Continuous (fun u : Metric.openHemisphere (e₀ : E3) ↦ (u.1 : E3)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hc_t : Continuous (fun u : Metric.openHemisphere (e₀ : E3) ↦
      (⟪(u.1 : E3), (e₀ : E3)⟫_ℝ)⁻¹ • (u.1 : E3)) :=
    ((Continuous.inner (𝕜 := ℝ) hc_u hc_e).inv₀ hpos).smul hc_u
  exact Continuous.subtype_mk
    (hc_t.sub ((Continuous.inner (𝕜 := ℝ) hc_t hc_e).smul hc_e)) _

/-- `gnomonicChart e₀` is a topological embedding into `S2`. -/
theorem isEmbedding_gnomonicChart (e₀ : S2) : Topology.IsEmbedding (gnomonicChart e₀) := by
  let f : (ℝ ∙ (e₀ : E3))ᗮ → Metric.openHemisphere (e₀ : E3) :=
    fun w ↦ ⟨gnomonicChart e₀ w, gnomonicChart_mem_openHemisphere e₀ w⟩
  let g : Metric.openHemisphere (e₀ : E3) → (ℝ ∙ (e₀ : E3))ᗮ :=
    fun u ↦ gnomonicChartInv e₀ u.1
  have hf_cont : Continuous f := Continuous.subtype_mk (continuous_gnomonicChart e₀) _
  have hg_cont : Continuous g :=
    (continuousOn_gnomonicChartInv e₀).comp_continuous continuous_subtype_val fun u ↦ u.2
  let hhomeo : (ℝ ∙ (e₀ : E3))ᗮ ≃ₜ Metric.openHemisphere (e₀ : E3) :=
    { toFun := f
      invFun := g
      left_inv := fun w ↦ gnomonicChartInv_gnomonicChart e₀ w
      right_inv := fun u ↦ Subtype.ext (gnomonicChart_gnomonicChartInv u.2)
      continuous_toFun := hf_cont
      continuous_invFun := hg_cont }
  exact Topology.IsEmbedding.subtypeVal.comp hhomeo.isEmbedding

private lemma one_add_tan_sq_eq {x : ℝ} (hx : Real.cos x ≠ 0) :
    1 + Real.tan x ^ 2 = (Real.cos x ^ 2)⁻¹ := by
  rw [← inv_inv (1 + Real.tan x ^ 2), Real.inv_one_add_tan_sq hx]

/-- Polar formula `gnomonicChart e₀ (tan α • θ) = polarSphere e₀ (θ, α)` for `α ∈ (0, π / 2)`. -/
theorem gnomonicChart_tan_smul (e₀ : S2) (θ : Metric.sphere (0 : (ℝ ∙ (e₀ : E3))ᗮ) 1)
    {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi / 2) :
    gnomonicChart e₀ (Real.tan α • (θ : (ℝ ∙ (e₀ : E3))ᗮ)) = Metric.polarSphere e₀ (θ, α) := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαpi⟩
  apply Subtype.ext
  rw [coe_gnomonicChart, Metric.coe_polarSphere, Submodule.coe_smul, norm_smul,
    norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs, sq_abs, one_add_tan_sq_eq hcos.ne',
    ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr hcos.le), inv_inv, smul_add, smul_smul,
    Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos.ne']

/-- Linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (e₀ : E3))ᗮ` sending `1 ↦ b₀(e₀)` and `i ↦ b₁(e₀)`.
-/
def gnomonicPlaneIso (e₀ : S2) : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (e₀ : E3))ᗮ :=
  Complex.orthonormalBasisOneI.repr.trans (orthBasisFrame e₀).repr.symm

/-- Ambient evaluation of `gnomonicPlaneIso e₀ z`. -/
theorem coe_gnomonicPlaneIso (e₀ : S2) (z : ℂ) :
    (gnomonicPlaneIso e₀ z : E3) =
      z.re • (orthBasisFrame e₀ 0 : E3) + z.im • (orthBasisFrame e₀ 1 : E3) := by
  unfold gnomonicPlaneIso
  rw [LinearIsometryEquiv.trans_apply, ← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_two,
    Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
  have h0 : Complex.orthonormalBasisOneI.repr z 0 = z.re := by
    simp [OrthonormalBasis.repr_apply_apply]
  have h1 : Complex.orthonormalBasisOneI.repr z 1 = z.im := by
    simp [OrthonormalBasis.repr_apply_apply]
  rw [h0, h1]

/-- `gnomonicPlaneIso e₀` preserves Lebesgue measure (`volume`). -/
theorem measurePreserving_gnomonicPlaneIso (e₀ : S2) :
    MeasurePreserving (gnomonicPlaneIso e₀) volume volume := by
  unfold gnomonicPlaneIso
  exact (orthBasisFrame e₀).measurePreserving_repr_symm.comp
    Complex.orthonormalBasisOneI.measurePreserving_repr

/-- Planar gnomonic projection `Π(v) = ⟨⟪v, b₀(e₀)⟫ / ⟪v, e₀⟫, ⟪v, b₁(e₀)⟫ / ⟪v, e₀⟫⟩ : ℂ`. -/
def gnomonicPlaneMap (e₀ : S2) (v : E3) : ℂ :=
  ⟨⟪v, (orthBasisFrame e₀ 0 : E3)⟫_ℝ / ⟪v, (e₀ : E3)⟫_ℝ,
    ⟪v, (orthBasisFrame e₀ 1 : E3)⟫_ℝ / ⟪v, (e₀ : E3)⟫_ℝ⟩

/-- Definitional unfolding of `Geometry.Sphere.gnomonicPlaneMap`. -/
theorem gnomonicPlaneMap_def (e₀ : S2) (v : E3) :
    gnomonicPlaneMap e₀ v =
      ⟨⟪v, (orthBasisFrame e₀ 0 : E3)⟫_ℝ / ⟪v, (e₀ : E3)⟫_ℝ,
        ⟪v, (orthBasisFrame e₀ 1 : E3)⟫_ℝ / ⟪v, (e₀ : E3)⟫_ℝ⟩ := by
  unfold gnomonicPlaneMap; rfl

@[simp]
theorem gnomonicPlaneMap_re (e₀ : S2) (v : E3) :
    (gnomonicPlaneMap e₀ v).re = ⟪v, (orthBasisFrame e₀ 0 : E3)⟫_ℝ / ⟪v, (e₀ : E3)⟫_ℝ := by
  unfold gnomonicPlaneMap; rfl

@[simp]
theorem gnomonicPlaneMap_im (e₀ : S2) (v : E3) :
    (gnomonicPlaneMap e₀ v).im = ⟪v, (orthBasisFrame e₀ 1 : E3)⟫_ℝ / ⟪v, (e₀ : E3)⟫_ℝ := by
  unfold gnomonicPlaneMap; rfl

/-- Reconstruction identity for a unit vector `v` in the open hemisphere of `e₀` from its planar
gnomonic coordinates. -/
theorem gnomonicChart_gnomonicPlaneIso_gnomonicPlaneMap {e₀ : S2} {v : E3}
    (hv_norm : ‖v‖ = 1) (hv_pos : 0 < ⟪v, (e₀ : E3)⟫_ℝ) :
    (gnomonicChart e₀ (gnomonicPlaneIso e₀ (gnomonicPlaneMap e₀ v)) : E3) = v := by
  have ho := orthonormal_triple_of_frame e₀
  have htop : ⊤ ≤ Submodule.span ℝ
      (Set.range ![(e₀ : E3), (orthBasisFrame e₀ 0 : E3), (orthBasisFrame e₀ 1 : E3)]) :=
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card ho.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  have hsum := (OrthonormalBasis.mk ho htop).sum_repr' v
  rw [Fin.sum_univ_three] at hsum
  simp only [OrthonormalBasis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hsum
  rw [real_inner_comm v (e₀ : E3), real_inner_comm v (orthBasisFrame e₀ 0 : E3),
    real_inner_comm v (orthBasisFrame e₀ 1 : E3)] at hsum
  let u : S2 := ⟨v, mem_sphere_zero_iff_norm.mpr hv_norm⟩
  have hu_mem : u ∈ Metric.openHemisphere (e₀ : E3) := Metric.mem_openHemisphere.mpr hv_pos
  have hiso : gnomonicPlaneIso e₀ (gnomonicPlaneMap e₀ v) = gnomonicChartInv e₀ u := by
    apply Subtype.ext
    rw [coe_gnomonicPlaneIso, coe_gnomonicChartInv_of_mem hu_mem]
    change (gnomonicPlaneMap e₀ v).re • (orthBasisFrame e₀ 0 : E3) +
        (gnomonicPlaneMap e₀ v).im • (orthBasisFrame e₀ 1 : E3) =
      (⟪v, (e₀ : E3)⟫_ℝ)⁻¹ • v - (e₀ : E3)
    conv_rhs =>
      arg 1; arg 2; rw [← hsum]
    simp only [gnomonicPlaneMap_re, gnomonicPlaneMap_im, div_eq_mul_inv,
      mul_comm _ (⟪v, (e₀ : E3)⟫_ℝ)⁻¹, smul_add, smul_smul]
    rw [inv_mul_cancel₀ hv_pos.ne', one_smul]
    abel_nf
  rw [hiso, gnomonicChart_gnomonicChartInv hu_mem]

end GnomonicDefs

/-! ### 2. Gnomonic Area-Element Jacobian -/

section GnomonicJacobian

private lemma finrank_orth_two (e₀ : S2) :
    Module.finrank ℝ (ℝ ∙ (e₀ : E3))ᗮ = 2 := by
  have he : (e₀ : E3) ≠ 0 := by
    intro h; have := norm_eq_of_mem_sphere e₀; rw [h, norm_zero] at this; norm_num at this
  have h := (ℝ ∙ (e₀ : E3)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton he, finrank_euclideanSpace_fin] at h
  omega

private lemma image_tan_Ioo_pi_div_two :
    Real.tan '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioi (0 : ℝ) := by
  ext r; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
  constructor
  · rintro ⟨α, ⟨h0, hpi⟩, rfl⟩
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩)
  · intro hr
    refine ⟨Real.arctan r, ⟨Real.arctan_pos.mpr hr, Real.arctan_lt_pi_div_two r⟩,
      Real.tan_arctan r⟩

/-- **Gnomonic Jacobian (lower Lebesgue integral).** For every Borel set `A ⊆ (ℝ ∙ e₀)ᗮ` and
every measurable `f : S2 → ℝ≥0∞`, integrating `f` over `gnomonicChart e₀ '' A` with respect to
`(volume : Measure E3).toSphere` equals integrating `(1 + ‖w‖²) ^ (-3 / 2) * f (gnomonicChart e₀ w)`
over `A`. -/
theorem gnomonic_lintegral_jacobian (e₀ : S2) {A : Set (ℝ ∙ (e₀ : E3))ᗮ} (hA : MeasurableSet A)
    {f : S2 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u in gnomonicChart e₀ '' A, f u ∂(volume : Measure E3).toSphere =
      ∫⁻ w in A, ENNReal.ofReal ((1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2)) * f (gnomonicChart e₀ w) := by
  have hrange : Set.range (gnomonicChart e₀) = Metric.openHemisphere (e₀ : E3) := by
    ext u; constructor
    · rintro ⟨w, rfl⟩; exact gnomonicChart_mem_openHemisphere e₀ w
    · intro hu; exact ⟨gnomonicChartInv e₀ u, gnomonicChart_gnomonicChartInv hu⟩
  have himg_meas : MeasurableSet (gnomonicChart e₀ '' A) :=
    ((isEmbedding_gnomonicChart e₀).measurableEmbedding
      (hrange ▸ (Metric.isOpen_openHemisphere (e₀ : E3)).measurableSet)).measurableSet_image.mpr hA
  have : Nontrivial (ℝ ∙ (e₀ : E3))ᗮ :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_orth_two e₀]; positivity)
  let G : (ℝ ∙ (e₀ : E3))ᗮ → ℝ≥0∞ :=
    A.indicator fun w ↦ ENNReal.ofReal ((1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2)) * f (gnomonicChart e₀ w)
  have hG_meas : Measurable G := by
    have hbase : Continuous fun x : (ℝ ∙ (e₀ : E3))ᗮ ↦ (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
        Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)).ne'
    exact (hbase.measurable.ennreal_ofReal.mul
      (hf.comp (continuous_gnomonicChart e₀).measurable)).indicator hA
  rw [← lintegral_indicator hA,
    show (fun w ↦ A.indicator (fun w ↦ ENNReal.ofReal ((1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2)) *
      f (gnomonicChart e₀ w)) w) = G from rfl,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hG_meas]
  have hray (θ : Metric.sphere (0 : (ℝ ∙ (e₀ : E3))ᗮ) 1) :
      ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ (ℝ ∙ (e₀ : E3))ᗮ - 1)) * G (r • (θ : _)) =
        ∫⁻ α in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin α) *
          (gnomonicChart e₀ '' A).indicator f (Metric.polarSphere e₀ (θ, α)) := by
    rw [finrank_orth_two e₀, show 2 - 1 = 1 by rfl, ← image_tan_Ioo_pi_div_two]
    have htan_inj : Set.InjOn Real.tan (Set.Ioo 0 (Real.pi / 2)) :=
      Real.injOn_tan.mono fun α hα ↦ Set.mem_Ioo.mpr ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
    have htan_der : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        HasDerivWithinAt Real.tan (1 / Real.cos α ^ 2) (Set.Ioo 0 (Real.pi / 2)) α :=
      fun α hα ↦ (Real.hasDerivAt_tan_of_mem_Ioo
        ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩).hasDerivWithinAt
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo htan_der htan_inj]
    have hcongr_half :
        ∫⁻ α in Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal |1 / Real.cos α ^ 2| *
            (ENNReal.ofReal (Real.tan α ^ 1) * G (Real.tan α • (θ : _))) =
        ∫⁻ α in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (Real.sin α) *
          (gnomonicChart e₀ '' A).indicator f (Metric.polarSphere e₀ (θ, α)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
      have hα0 : 0 < α := hα.1
      have hαpi : α < Real.pi / 2 := hα.2
      have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαpi⟩
      have hsin : 0 < Real.sin α :=
        Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [hαpi, Real.pi_pos])
      have htan_nn : 0 ≤ Real.tan α := by
        rw [Real.tan_eq_sin_div_cos]; exact div_nonneg hsin.le hcos.le
      have hgnom := gnomonicChart_tan_smul e₀ θ hα0 hαpi
      have hmem_iff : Real.tan α • (θ : (ℝ ∙ (e₀ : E3))ᗮ) ∈ A ↔
          Metric.polarSphere e₀ (θ, α) ∈ gnomonicChart e₀ '' A := by
        rw [← hgnom]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨w, hw, hw_eq⟩ ↦ gnomonicChart_injective e₀ hw_eq ▸ hw⟩
      have hjac_val : |1 / Real.cos α ^ 2| * (Real.tan α ^ 1 *
          (1 + ‖Real.tan α • (θ : (ℝ ∙ (e₀ : E3))ᗮ)‖ ^ 2) ^ (-(3 : ℝ) / 2)) = Real.sin α := by
        rw [abs_of_pos (by positivity), pow_one, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
          Real.norm_eq_abs, sq_abs, one_add_tan_sq_eq hcos.ne']
        have hrpow : ((Real.cos α ^ 2)⁻¹) ^ (-(3 : ℝ) / 2) = Real.cos α ^ 3 := by
          have : (Real.cos α ^ 2)⁻¹ = Real.cos α ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hcos.le, Real.rpow_two]
          rw [this, ← Real.rpow_mul hcos.le,
            show (-2 : ℝ) * (-(3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        rw [one_div, hrpow, Real.tan_eq_sin_div_cos]
        field_simp
      by_cases hm : Real.tan α • (θ : (ℝ ∙ (e₀ : E3))ᗮ) ∈ A
      · dsimp only [G]
        rw [indicator_of_mem hm, indicator_of_mem (hmem_iff.mp hm), ← hgnom, ← mul_assoc,
          ← ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc,
          ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (pow_nonneg htan_nn 1)),
          mul_assoc |1 / Real.cos α ^ 2|, hjac_val]
      · dsimp only [G]
        rw [indicator_of_notMem hm,
          indicator_of_notMem (mt hmem_iff.mpr hm), mul_zero, mul_zero, mul_zero]
    rw [hcongr_half]
    have hsplit : Set.Ioo (0 : ℝ) Real.pi =
        Set.Ioo (0 : ℝ) (Real.pi / 2) ∪ Set.Ico (Real.pi / 2) Real.pi := by
      ext α; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]; constructor <;> intro h
      · rcases lt_or_ge α (Real.pi / 2) with hlt | hge
        · exact Or.inl ⟨h.1, hlt⟩
        · exact Or.inr ⟨hge, h.2⟩
      · rcases h with h | h
        · exact ⟨h.1, by linarith [Real.pi_pos]⟩
        · exact ⟨by linarith [Real.pi_pos], h.2⟩
    have hupper : ∫⁻ α in Set.Ico (Real.pi / 2) Real.pi, ENNReal.ofReal (Real.sin α) *
        (gnomonicChart e₀ '' A).indicator f (Metric.polarSphere e₀ (θ, α)) = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ico fun α hα ↦ ?_).trans lintegral_zero
      have hnot : Metric.polarSphere e₀ (θ, α) ∉ gnomonicChart e₀ '' A := by
        rintro ⟨w, _, hw⟩
        have hpos := Metric.mem_openHemisphere.mp (gnomonicChart_mem_openHemisphere e₀ w)
        rw [hw, Metric.inner_polarSphere_self] at hpos
        linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hα.1 (by linarith [hα.2, Real.pi_pos])]
      rw [indicator_of_notMem hnot, mul_zero]
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (Real.pi / 2)) (Set.Ico (Real.pi / 2) Real.pi) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
    rw [hsplit, lintegral_union measurableSet_Ico hdisj, hupper, add_zero]
  simp_rw [hray]
  have hd : 2 ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]; omega
  have hpol := Metric.lintegral_toSphere_eq_lintegral_polar hd e₀ (hf.indicator himg_meas)
  rw [finrank_euclideanSpace_fin, show 3 - 2 = 1 by rfl] at hpol
  simp only [pow_one] at hpol
  rw [← hpol, lintegral_indicator himg_meas]

/-- **Gnomonic Jacobian (Bochner integral and integrability).** For any Banach space `F` and Borel
measurable `A ⊆ (ℝ ∙ e₀)ᗮ`, `f : S2 → F` is integrable on `gnomonicChart e₀ '' A` iff
`w ↦ (1 + ‖w‖²) ^ (-3 / 2) • f (gnomonicChart e₀ w)` is Lebesgue integrable on `A`, in which case
their integrals are equal. -/
theorem gnomonic_jacobian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e₀ : S2) {A : Set (ℝ ∙ (e₀ : E3))ᗮ} (hA : MeasurableSet A) (f : S2 → F) :
    (IntegrableOn f (gnomonicChart e₀ '' A) (volume : Measure E3).toSphere ↔
      IntegrableOn (fun w ↦ (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) • f (gnomonicChart e₀ w)) A volume) ∧
    ∫ u in gnomonicChart e₀ '' A, f u ∂(volume : Measure E3).toSphere =
      ∫ w in A, (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) • f (gnomonicChart e₀ w) := by
  have hemb_gnom : MeasurableEmbedding (gnomonicChart e₀) := by
    refine (isEmbedding_gnomonicChart e₀).measurableEmbedding ?_
    have hrange : Set.range (gnomonicChart e₀) = Metric.openHemisphere (e₀ : E3) := by
      ext u; constructor
      · rintro ⟨w, rfl⟩; exact gnomonicChart_mem_openHemisphere e₀ w
      · intro hu; exact ⟨gnomonicChartInv e₀ u, gnomonicChart_gnomonicChartInv hu⟩
    rw [hrange]
    exact (Metric.isOpen_openHemisphere (e₀ : E3)).measurableSet
  let wgt : (ℝ ∙ (e₀ : E3))ᗮ → ℝ≥0∞ :=
    fun w ↦ ENNReal.ofReal ((1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2))
  have hwgt_meas : Measurable wgt := by
    refine Measurable.ennreal_ofReal ?_
    exact ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun x ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)).ne')).measurable
  have hwgt_top : ∀ᵐ w ∂(volume.restrict A), wgt w < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hmap_eq : Measure.map (gnomonicChart e₀) ((volume.restrict A).withDensity wgt) =
      (volume : Measure E3).toSphere.restrict (gnomonicChart e₀ '' A) := by
    ext s hs
    rw [Measure.map_apply hemb_gnom.measurable hs,
      withDensity_apply _ (hemb_gnom.measurable hs),
      Measure.restrict_restrict (hemb_gnom.measurable hs),
      Measure.restrict_apply hs]
    have hpre_eq : gnomonicChart e₀ ⁻¹' s ∩ A = A ∩ gnomonicChart e₀ ⁻¹' s := Set.inter_comm _ _
    have himg_inter : gnomonicChart e₀ '' (A ∩ gnomonicChart e₀ ⁻¹' s) =
        s ∩ gnomonicChart e₀ '' A := by
      ext u; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨w, ⟨hw, hws⟩, hwu⟩ ↦ ⟨hwu ▸ hws, w, hw, hwu⟩,
        fun ⟨hus, w, hw, hwu⟩ ↦ ⟨w, ⟨hw, hwu.symm ▸ hus⟩, hwu⟩⟩
    rw [hpre_eq, ← himg_inter]
    simpa [wgt, mul_one] using
      (gnomonic_lintegral_jacobian e₀ (hA.inter (hemb_gnom.measurable hs))
        (f := fun _ ↦ 1) measurable_const).symm
  have hint_iff :
      IntegrableOn f (gnomonicChart e₀ '' A) (volume : Measure E3).toSphere ↔
        IntegrableOn (fun w ↦ (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) • f (gnomonicChart e₀ w)) A := by
    rw [IntegrableOn, ← hmap_eq, hemb_gnom.integrable_map_iff,
      integrable_withDensity_iff_integrable_smul₀' hwgt_meas.aemeasurable hwgt_top]
    refine integrable_congr (ae_of_all _ fun w ↦ ?_)
    have hnn : 0 ≤ (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    simp only [wgt, Function.comp_apply, ENNReal.toReal_ofReal hnn]
  refine ⟨hint_iff, ?_⟩
  rw [← hmap_eq, hemb_gnom.integral_map,
    integral_withDensity_eq_integral_toReal_smul₀ hwgt_meas.aemeasurable hwgt_top]
  refine setIntegral_congr_fun hA fun w _ ↦ ?_
  have hnn : 0 ≤ (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  simp only [wgt, ENNReal.toReal_ofReal hnn]

end GnomonicJacobian

/-! ### 3. Spherical Stokes Centroid Formula -/

section SphericalStokes

private def stokesDenom (z : ℂ) : ℝ := 1 + z.re ^ 2 + z.im ^ 2

private lemma stokesDenom_pos (z : ℂ) : 0 < stokesDenom z := by
  dsimp only [stokesDenom]; positivity

private lemma stokesDenom_eq_one_add_norm_sq (e₀ : S2) (z : ℂ) :
    1 + ‖gnomonicPlaneIso e₀ z‖ ^ 2 = stokesDenom z := by
  rw [(gnomonicPlaneIso e₀).norm_map, Complex.norm_def, Complex.normSq_apply,
    Real.sq_sqrt (add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)), stokesDenom]
  ring

private lemma hasFDerivAt_stokesDenom (z : ℂ) :
    HasFDerivAt stokesDenom
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
  have hre : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
    simpa [pow_one] using Complex.reCLM.hasFDerivAt.pow 2
  have him : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
    simpa [pow_one] using Complex.imCLM.hasFDerivAt.pow 2
  have hsum := ((hasFDerivAt_const (1 : ℝ) z).add hre).add him
  rw [zero_add] at hsum
  exact hsum

private lemma hasFDerivAt_inv_two_stokesDenom (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ (2 * stokesDenom w)⁻¹)
      ((-(2 * stokesDenom z ^ 2)⁻¹) •
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z := by
  have hd : HasFDerivAt (fun w : ℂ ↦ 2 * stokesDenom w)
      ((2 : ℝ) • ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z :=
    (hasFDerivAt_stokesDenom z).const_mul 2
  have hne : 2 * stokesDenom z ≠ 0 := by linarith [stokesDenom_pos z]
  have hinv := (hasFDerivAt_inv (𝕜 := ℝ) hne).comp z hd
  refine hinv.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  field_simp

private lemma stokes_div_field0 (z : ℂ) :
    fderiv ℝ (fun w : ℂ ↦ w.re * (2 * stokesDenom w)⁻¹) z 1 +
      fderiv ℝ (fun w : ℂ ↦ w.im * (2 * stokesDenom w)⁻¹) z Complex.I =
      (stokesDenom z) ^ (-2 : ℝ) := by
  have hx := (Complex.reCLM.hasFDerivAt.mul (hasFDerivAt_inv_two_stokesDenom z)).fderiv
  have hy := (Complex.imCLM.hasFDerivAt.mul (hasFDerivAt_inv_two_stokesDenom z)).fderiv
  change fderiv ℝ (⇑Complex.reCLM * fun w ↦ (2 * stokesDenom w)⁻¹) z 1 +
      fderiv ℝ (⇑Complex.imCLM * fun w ↦ (2 * stokesDenom w)⁻¹) z Complex.I = _
  rw [hx, hy]
  simp only [add_apply, smul_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, smul_eq_mul]
  have hpos := stokesDenom_pos z
  have hrpow : (stokesDenom z) ^ (-2 : ℝ) = (stokesDenom z ^ 2)⁻¹ := by
    rw [Real.rpow_neg hpos.le, Real.rpow_two]
  rw [hrpow]
  have hdef : stokesDenom z = 1 + z.re ^ 2 + z.im ^ 2 := rfl
  field_simp
  linarith [hdef]

private lemma stokes_div_field1 (z : ℂ) :
    fderiv ℝ (fun w : ℂ ↦ -(2 * stokesDenom w)⁻¹) z 1 +
      fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) z Complex.I =
      z.re * (stokesDenom z) ^ (-2 : ℝ) := by
  have hx := (hasFDerivAt_inv_two_stokesDenom z).neg.fderiv
  have hy := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).fderiv
  change fderiv ℝ (-fun w ↦ (2 * stokesDenom w)⁻¹) z 1 +
      fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) z Complex.I = _
  rw [hx, hy]
  simp only [neg_apply, smul_apply, add_apply, zero_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im, smul_eq_mul]
  have hpos := stokesDenom_pos z
  rw [Real.rpow_neg hpos.le, Real.rpow_two]
  field_simp; ring

private lemma stokes_div_field2 (z : ℂ) :
    fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) z 1 +
      fderiv ℝ (fun w : ℂ ↦ -(2 * stokesDenom w)⁻¹) z Complex.I =
      z.im * (stokesDenom z) ^ (-2 : ℝ) := by
  have hx := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).fderiv
  have hy := (hasFDerivAt_inv_two_stokesDenom z).neg.fderiv
  change fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) z 1 +
      fderiv ℝ (-fun w ↦ (2 * stokesDenom w)⁻¹) z Complex.I = _
  rw [hx, hy]
  simp only [neg_apply, smul_apply, add_apply, zero_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_re, Complex.I_im, smul_eq_mul]
  have hpos := stokesDenom_pos z
  rw [Real.rpow_neg hpos.le, Real.rpow_two]
  field_simp; ring

private lemma contDiff_inv_two_stokesDenom :
    ContDiff ℝ (1 : WithTop ℕ∞) (fun w : ℂ ↦ (2 * stokesDenom w)⁻¹) := by
  refine ContDiff.inv ?_ (fun w ↦ by linarith [stokesDenom_pos w])
  have hsd : ContDiff ℝ (1 : WithTop ℕ∞) stokesDenom := by
    unfold stokesDenom
    exact (contDiff_const.add (Complex.reCLM.contDiff.pow 2)).add (Complex.imCLM.contDiff.pow 2)
  exact contDiff_const.mul hsd

/-- **Spherical Stokes centroid formula.** Let `γ : ℝ → E3` be `C¹` on `[0, ℓ]` (`ℓ > 0`) with
`γ 0 = γ ℓ`, `‖γ t‖ = 1`, and `0 < ⟪γ t, e₀⟫` for all `t ∈ [0, ℓ]`. Let
`η(t) = gnomonicPlaneMap e₀ (γ t)` and let `H = TauCeti.filledHull (η '' Set.Icc 0 ℓ)`. If `η` has
winding number `1` at every interior point `z ∈ H \ (η '' Set.Icc 0 ℓ)`, then for
`Ω = gnomonicChart e₀ '' (gnomonicPlaneIso e₀ '' H)`,
`∫ u in Ω, (u : E3) ∂σ = (1 / 2) • ∫ t in 0..ℓ, cross3 (γ t) (deriv γ t)`. -/
theorem spherical_stokes_centroid (e₀ : S2) {ℓ : ℝ} (hℓ : 0 < ℓ) {γ : ℝ → E3}
    (hγ_c1 : ContDiffOn ℝ 1 γ (Set.Icc 0 ℓ))
    (hclosed : γ 0 = γ ℓ)
    (hunit : ∀ t ∈ Set.Icc 0 ℓ, ‖γ t‖ = 1)
    (hhemi : ∀ t ∈ Set.Icc 0 ℓ, 0 < ⟪γ t, (e₀ : E3)⟫_ℝ)
    (hwinding : ∀ z ∈ TauCeti.filledHull ((gnomonicPlaneMap e₀ ∘ γ) '' Set.Icc 0 ℓ) \
        ((gnomonicPlaneMap e₀ ∘ γ) '' Set.Icc 0 ℓ),
      TauCeti.Contour.windingNumber (gnomonicPlaneMap e₀ ∘ γ) 0 ℓ z = 1) :
    let H : Set ℂ := TauCeti.filledHull ((gnomonicPlaneMap e₀ ∘ γ) '' Set.Icc 0 ℓ)
    let Ω : Set S2 := gnomonicChart e₀ '' (gnomonicPlaneIso e₀ '' H)
    ∫ u in Ω, (u : E3) ∂(volume : Measure E3).toSphere =
      (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..ℓ, cross3 (γ t) (deriv γ t) := by
  intro H Ω
  let η : ℝ → ℂ := gnomonicPlaneMap e₀ ∘ γ
  have huIcc : Set.uIcc (0 : ℝ) ℓ = Set.Icc 0 ℓ := Set.uIcc_of_le hℓ.le
  -- 1. C¹ regularity, AC property, and null trace of η on [0, ℓ].
  have hgnom_c1_at : ∀ t ∈ Set.Icc (0 : ℝ) ℓ,
      ContDiffWithinAt ℝ 1 η (Set.Icc 0 ℓ) t := by
    intro t ht
    have hden_ne : ⟪γ t, (e₀ : E3)⟫_ℝ ≠ 0 := (hhemi t ht).ne'
    have hc_den : ContDiffWithinAt ℝ 1 (fun s ↦ ⟪γ s, (e₀ : E3)⟫_ℝ) (Set.Icc 0 ℓ) t :=
      (hγ_c1 t ht).inner ℝ contDiffWithinAt_const
    have hc_re : ContDiffWithinAt ℝ 1
        (fun s ↦ ⟪γ s, (orthBasisFrame e₀ 0 : E3)⟫_ℝ / ⟪γ s, (e₀ : E3)⟫_ℝ) (Set.Icc 0 ℓ) t :=
      ((hγ_c1 t ht).inner ℝ contDiffWithinAt_const).div hc_den hden_ne
    have hc_im : ContDiffWithinAt ℝ 1
        (fun s ↦ ⟪γ s, (orthBasisFrame e₀ 1 : E3)⟫_ℝ / ⟪γ s, (e₀ : E3)⟫_ℝ) (Set.Icc 0 ℓ) t :=
      ((hγ_c1 t ht).inner ℝ contDiffWithinAt_const).div hc_den hden_ne
    have hEq : η = fun s ↦
        Complex.ofRealCLM (⟪γ s, (orthBasisFrame e₀ 0 : E3)⟫_ℝ / ⟪γ s, (e₀ : E3)⟫_ℝ) +
        Complex.ofRealCLM (⟪γ s, (orthBasisFrame e₀ 1 : E3)⟫_ℝ / ⟪γ s, (e₀ : E3)⟫_ℝ) *
          Complex.I := by
      funext s
      apply Complex.ext <;> simp [η, gnomonicPlaneMap_re, gnomonicPlaneMap_im]
    rw [hEq]
    exact (Complex.ofRealCLM.contDiff.comp_contDiffWithinAt hc_re).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffWithinAt hc_im).mul contDiffWithinAt_const)
  have hη_c1 : ContDiffOn ℝ 1 η (Set.uIcc 0 ℓ) := by rw [huIcc]; exact hgnom_c1_at
  have hη_ac : AbsolutelyContinuousOnInterval η 0 ℓ :=
    (TauCeti.IsPiecewiseC1On.of_contDiffOn hη_c1).absolutelyContinuousOnInterval
  have hη_closed : η 0 = η ℓ := by dsimp [η]; rw [hclosed]
  have htrace_null : volume (η '' Set.Icc 0 ℓ) = 0 :=
    DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank volume
      ((huIcc ▸ hη_c1).differentiableOn one_ne_zero)
      (by rw [Module.finrank_self, Complex.finrank_real_complex]; omega)
  -- 2. Measurability of H and D = H \ trace, and volume reduction H =ᵃᵉ D.
  let T : Set ℂ := η '' Set.Icc 0 ℓ
  let D : Set ℂ := H \ T
  have hT_compact : IsCompact T :=
    isCompact_Icc.image_of_continuousOn (huIcc ▸ hη_c1.continuousOn)
  have hH_closed : IsClosed H := hT_compact.isClosed.isClosed_filledHull
  have hH_meas : MeasurableSet H := hH_closed.measurableSet
  have hD_ae_H : (D : Set ℂ) =ᵐ[volume] H := by
    have hsub : T ⊆ H := TauCeti.subset_filledHull
    exact sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right htrace_null)
  -- 3. Gnomonic Jacobian + isometric change of variables from Ω to H and then D.
  let A : Set (ℝ ∙ (e₀ : E3))ᗮ := gnomonicPlaneIso e₀ '' H
  have hA_meas : MeasurableSet A :=
    (gnomonicPlaneIso e₀).toHomeomorph.isEmbedding.measurableEmbedding
      (by simp) |>.measurableSet_image.mpr hH_meas
  rw [(gnomonic_jacobian e₀ hA_meas (fun u : S2 ↦ (u : E3))).2]
  have hiso_int :
      ∫ w in A, (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) • (gnomonicChart e₀ w : E3) =
        ∫ z in D, (stokesDenom z) ^ (-2 : ℝ) •
          ((e₀ : E3) + z.re • (orthBasisFrame e₀ 0 : E3) +
            z.im • (orthBasisFrame e₀ 1 : E3)) := by
    have hemb : MeasurableEmbedding (gnomonicPlaneIso e₀) :=
      (gnomonicPlaneIso e₀).toHomeomorph.isEmbedding.measurableEmbedding (by simp)
    have hmp := measurePreserving_gnomonicPlaneIso e₀
    have hmap_res : Measure.map (gnomonicPlaneIso e₀) (volume.restrict H) = volume.restrict A := by
      ext s hs
      rw [Measure.map_apply hemb.measurable hs, Measure.restrict_apply (hemb.measurable hs),
        Measure.restrict_apply hs]
      have hpre : gnomonicPlaneIso e₀ ⁻¹' s ∩ H =
          gnomonicPlaneIso e₀ ⁻¹' (s ∩ gnomonicPlaneIso e₀ '' H) := by
        ext z; simp [(gnomonicPlaneIso e₀).injective.eq_iff]
      rw [hpre, ← hmp.measure_preimage (hs.inter hA_meas).nullMeasurableSet]
    change ∫ w, (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) • (gnomonicChart e₀ w : E3) ∂(volume.restrict A) = _
    rw [← hmap_res, hemb.integral_map, ← setIntegral_congr_set hD_ae_H]
    refine setIntegral_congr_fun (hH_meas.diff hT_compact.isClosed.measurableSet) fun z _ ↦ ?_
    rw [coe_gnomonicChart, stokesDenom_eq_one_add_norm_sq, coe_gnomonicPlaneIso, smul_smul]
    congr 1
    · have hpos := stokesDenom_pos z
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
      norm_num
    · abel
  rw [hiso_int]
  -- 4. Apply TauCeti.Green.green_ac_flux to the 3 smooth fields on U = univ.
  have hwind' : ∀ z ∈ TauCeti.filledHull (η '' Set.uIcc 0 ℓ) \ (η '' Set.uIcc 0 ℓ),
      TauCeti.Contour.windingNumber η 0 ℓ z = 1 := by
    rwa [huIcc]
  have hG0 := TauCeti.Green.green_ac_flux hℓ hη_ac hη_closed isOpen_univ (Set.subset_univ _)
    (X := fun w : ℂ ↦ w.re * (2 * stokesDenom w)⁻¹)
    (Y := fun w : ℂ ↦ w.im * (2 * stokesDenom w)⁻¹)
    (Complex.reCLM.contDiff.mul contDiff_inv_two_stokesDenom).contDiffOn
    (Complex.imCLM.contDiff.mul contDiff_inv_two_stokesDenom).contDiffOn hwind'
  have hG1 := TauCeti.Green.green_ac_flux hℓ hη_ac hη_closed isOpen_univ (Set.subset_univ _)
    (X := fun w : ℂ ↦ -(2 * stokesDenom w)⁻¹) (Y := fun _ : ℂ ↦ 0)
    contDiff_inv_two_stokesDenom.neg.contDiffOn contDiff_const.contDiffOn hwind'
  have hG2 := TauCeti.Green.green_ac_flux hℓ hη_ac hη_closed isOpen_univ (Set.subset_univ _)
    (X := fun _ : ℂ ↦ 0) (Y := fun w : ℂ ↦ -(2 * stokesDenom w)⁻¹)
    contDiff_const.contDiffOn contDiff_inv_two_stokesDenom.neg.contDiffOn hwind'
  rw [huIcc] at hG0 hG1 hG2
  simp_rw [stokes_div_field0] at hG0
  simp_rw [stokes_div_field1] at hG1
  simp_rw [stokes_div_field2] at hG2
  -- Expand the vector-valued integral over D into the 3 basis components.
  have hint_D0 : IntegrableOn (fun z : ℂ ↦ (stokesDenom z) ^ (-2 : ℝ) • (e₀ : E3)) D :=
    hG0.2.1.smul_const (e₀ : E3)
  have hint_D1 : IntegrableOn
      (fun z : ℂ ↦ (z.re * (stokesDenom z) ^ (-2 : ℝ)) • (orthBasisFrame e₀ 0 : E3)) D :=
    hG1.2.1.smul_const _
  have hint_D2 : IntegrableOn
      (fun z : ℂ ↦ (z.im * (stokesDenom z) ^ (-2 : ℝ)) • (orthBasisFrame e₀ 1 : E3)) D :=
    hG2.2.1.smul_const _
  have hD_meas : MeasurableSet D := hH_meas.diff hT_compact.isClosed.measurableSet
  have hexpand_D :
      ∫ z in D, (stokesDenom z) ^ (-2 : ℝ) •
          ((e₀ : E3) + z.re • (orthBasisFrame e₀ 0 : E3) +
            z.im • (orthBasisFrame e₀ 1 : E3)) =
        (∫ t in (0 : ℝ)..ℓ,
            (η t).re * (2 * stokesDenom (η t))⁻¹ * (deriv η t).im -
              (η t).im * (2 * stokesDenom (η t))⁻¹ * (deriv η t).re) • (e₀ : E3) +
          (∫ t in (0 : ℝ)..ℓ,
            -(2 * stokesDenom (η t))⁻¹ * (deriv η t).im - 0 * (deriv η t).re) •
              (orthBasisFrame e₀ 0 : E3) +
          (∫ t in (0 : ℝ)..ℓ,
            0 * (deriv η t).im - (-(2 * stokesDenom (η t))⁻¹) * (deriv η t).re) •
              (orthBasisFrame e₀ 1 : E3) := by
    have hint_D01 : IntegrableOn
        (fun z : ℂ ↦ (stokesDenom z) ^ (-2 : ℝ) • (e₀ : E3) +
          (z.re * (stokesDenom z) ^ (-2 : ℝ)) • (orthBasisFrame e₀ 0 : E3)) D :=
      hint_D0.add hint_D1
    have hpt (z : ℂ) :
        (stokesDenom z) ^ (-2 : ℝ) •
            ((e₀ : E3) + z.re • (orthBasisFrame e₀ 0 : E3) +
               z.im • (orthBasisFrame e₀ 1 : E3)) =
          ((stokesDenom z) ^ (-2 : ℝ) • (e₀ : E3) +
              (z.re * (stokesDenom z) ^ (-2 : ℝ)) • (orthBasisFrame e₀ 0 : E3)) +
            (z.im * (stokesDenom z) ^ (-2 : ℝ)) • (orthBasisFrame e₀ 1 : E3) := by
      simp only [smul_add, smul_smul, mul_comm (stokesDenom z ^ (-2 : ℝ))]
    rw [setIntegral_congr_fun hD_meas fun z _ ↦ hpt z,
      integral_add hint_D01 hint_D2, integral_add hint_D0 hint_D1,
      integral_smul_const, integral_smul_const, integral_smul_const,
      ← hG0.2.2, ← hG1.2.2, ← hG2.2.2]
  rw [hexpand_D]
  -- 5. Match the line integral on (0, ℓ) a.e. with (1/2) • ∫ cross3 (γ t) (deriv γ t).
  have hpt_cross : ∀ t ∈ Set.Ioo (0 : ℝ) ℓ,
      (1 / 2 : ℝ) • cross3 (γ t) (deriv γ t) =
        ((η t).re * (2 * stokesDenom (η t))⁻¹ * (deriv η t).im -
            (η t).im * (2 * stokesDenom (η t))⁻¹ * (deriv η t).re) • (e₀ : E3) +
          (-(2 * stokesDenom (η t))⁻¹ * (deriv η t).im - 0 * (deriv η t).re) •
            (orthBasisFrame e₀ 0 : E3) +
          (0 * (deriv η t).im - (-(2 * stokesDenom (η t))⁻¹) * (deriv η t).re) •
            (orthBasisFrame e₀ 1 : E3) := by
    intro t ht
    have ht_cc : t ∈ Set.Icc 0 ℓ := ⟨ht.1.le, ht.2.le⟩
    have hnhds : Set.Icc 0 ℓ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hdγ : HasDerivAt γ (deriv γ t) t :=
      (((hγ_c1 t ht_cc).contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
    have hdη : HasDerivAt η (deriv η t) t :=
      (((hgnom_c1_at t ht_cc).contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
    have hd_re : HasDerivAt (fun s ↦ (η s).re) (deriv η t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdη
    have hd_im : HasDerivAt (fun s ↦ (η s).im) (deriv η t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdη
    let f : ℝ → ℝ := fun s ↦ ⟪γ s, (e₀ : E3)⟫_ℝ
    let V : ℝ → E3 := fun s ↦ (e₀ : E3) + (η s).re • (orthBasisFrame e₀ 0 : E3) +
      (η s).im • (orthBasisFrame e₀ 1 : E3)
    have hf_pos : 0 < f t := hhemi t ht_cc
    have hdf : HasDerivAt f ⟪deriv γ t, (e₀ : E3)⟫_ℝ t :=
      (hdγ.inner ℝ (hasDerivAt_const t (e₀ : E3))).congr_deriv (by simp)
    have hdV : HasDerivAt V
        ((deriv η t).re • (orthBasisFrame e₀ 0 : E3) +
          (deriv η t).im • (orthBasisFrame e₀ 1 : E3)) t := by
      have hsum := ((hasDerivAt_const t (e₀ : E3)).add
        (hd_re.smul_const (orthBasisFrame e₀ 0 : E3))).add
          (hd_im.smul_const (orthBasisFrame e₀ 1 : E3))
      rw [zero_add] at hsum
      exact hsum
    have hγ_eq_near : ∀ᶠ s in 𝓝 t, γ s = f s • V s := by
      filter_upwards [hnhds] with s hs
      have hrec := gnomonicChart_gnomonicPlaneIso_gnomonicPlaneMap (hunit s hs) (hhemi s hs)
      rw [coe_gnomonicChart, stokesDenom_eq_one_add_norm_sq, coe_gnomonicPlaneIso] at hrec
      have hpole := inner_gnomonicChart_pole e₀ (gnomonicPlaneIso e₀ (gnomonicPlaneMap e₀ (γ s)))
      rw [gnomonicChart_gnomonicPlaneIso_gnomonicPlaneMap (hunit s hs) (hhemi s hs),
        stokesDenom_eq_one_add_norm_sq] at hpole
      dsimp only [f, V, η, Function.comp_apply]
      rw [hpole]
      simpa only [add_assoc] using hrec.symm
    have hf_sq : f t ^ 2 = (stokesDenom (η t))⁻¹ := by
      have hpole := inner_gnomonicChart_pole e₀ (gnomonicPlaneIso e₀ (gnomonicPlaneMap e₀ (γ t)))
      rw [gnomonicChart_gnomonicPlaneIso_gnomonicPlaneMap (hunit t ht_cc) (hhemi t ht_cc),
        stokesDenom_eq_one_add_norm_sq] at hpole
      dsimp only [f, η, Function.comp_apply]
      rw [hpole, inv_pow, Real.sq_sqrt (stokesDenom_pos _).le]
    have hdγ_prod : deriv γ t =
        ⟪deriv γ t, (e₀ : E3)⟫_ℝ • V t +
          f t • ((deriv η t).re • (orthBasisFrame e₀ 0 : E3) +
            (deriv η t).im • (orthBasisFrame e₀ 1 : E3)) := by
      have h1 := ((hdf.smul hdV).congr_of_eventuallyEq hγ_eq_near).deriv
      conv_lhs => rw [h1]
      abel_nf
    have hγ_t : γ t = f t • V t := hγ_eq_near.self_of_nhds
    have hcr01 := cross3_orthBasisFrame e₀
    have hcr0e : cross3 (orthBasisFrame e₀ 0 : E3) (e₀ : E3) = -(orthBasisFrame e₀ 1 : E3) := by
      rw [cross3_anticomm, cross3_pole_orthBasisFrame_zero]
    have hcre0 := cross3_pole_orthBasisFrame_zero e₀
    have hcr1e := cross3_orthBasisFrame_one_pole e₀
    have hcre1 : cross3 (e₀ : E3) (orthBasisFrame e₀ 1 : E3) = -(orthBasisFrame e₀ 0 : E3) := by
      rw [cross3_anticomm, hcr1e]
    have hcr10 : cross3 (orthBasisFrame e₀ 1 : E3) (orthBasisFrame e₀ 0 : E3) = -(e₀ : E3) := by
      rw [cross3_anticomm, hcr01]
    have hV_cross : cross3 (V t)
        ((deriv η t).re • (orthBasisFrame e₀ 0 : E3) +
          (deriv η t).im • (orthBasisFrame e₀ 1 : E3)) =
        ((η t).re * (deriv η t).im - (η t).im * (deriv η t).re) • (e₀ : E3) +
          (-(deriv η t).im) • (orthBasisFrame e₀ 0 : E3) +
          (deriv η t).re • (orthBasisFrame e₀ 1 : E3) := by
      dsimp only [V]
      rw [cross3_add_left, cross3_add_left, cross3_add_right, cross3_add_right, cross3_add_right,
        cross3_smul_left, cross3_smul_left, cross3_smul_left, cross3_smul_left,
        cross3_smul_right, cross3_smul_right, cross3_smul_right, cross3_smul_right,
        cross3_smul_right, cross3_smul_right,
        cross3_self, cross3_self, hcre0, hcre1, hcr01, hcr10]
      module
    rw [hγ_t, hdγ_prod, cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self,
      smul_zero, smul_zero, zero_add, cross3_smul_left, cross3_smul_right, smul_smul, smul_smul,
      mul_assoc, ← sq, hf_sq, hV_cross]
    have h1 : (1 / 2 : ℝ) * (stokesDenom (η t))⁻¹ = (2 * stokesDenom (η t))⁻¹ := by ring
    rw [h1, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1 <;> (congr 1; ring)
    · congr 1; ring
  have hi0 : IntervalIntegrable
      (fun t ↦ ((η t).re * (2 * stokesDenom (η t))⁻¹ * (deriv η t).im -
        (η t).im * (2 * stokesDenom (η t))⁻¹ * (deriv η t).re) • (e₀ : E3)) volume 0 ℓ :=
    ⟨hG0.1.1.smul_const _, hG0.1.2.smul_const _⟩
  have hi1 : IntervalIntegrable
      (fun t ↦ (-(2 * stokesDenom (η t))⁻¹ * (deriv η t).im - 0 * (deriv η t).re) •
        (orthBasisFrame e₀ 0 : E3)) volume 0 ℓ :=
    ⟨hG1.1.1.smul_const _, hG1.1.2.smul_const _⟩
  have hi2 : IntervalIntegrable
      (fun t ↦ (0 * (deriv η t).im - (-(2 * stokesDenom (η t))⁻¹) * (deriv η t).re) •
        (orthBasisFrame e₀ 1 : E3)) volume 0 ℓ :=
    ⟨hG2.1.1.smul_const _, hG2.1.2.smul_const _⟩
  rw [← intervalIntegral.integral_smul_const, ← intervalIntegral.integral_smul_const,
    ← intervalIntegral.integral_smul_const,
    ← intervalIntegral.integral_add hi0 hi1,
    ← intervalIntegral.integral_add (hi0.add hi1) hi2,
    ← intervalIntegral.integral_smul]
  rw [intervalIntegral.integral_of_le hℓ.le, intervalIntegral.integral_of_le hℓ.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ (hpt_cross t ht).symm

end SphericalStokes

/-! ### 4. Spherical Cap Centroid Witness -/

section CapStokesWitness

/-- **Spherical cap centroid evaluation via `spherical_stokes_centroid`.** For every colatitude
`ω ∈ (0, π / 2)`, the spherical centroid of the closed cap
`Metric.closedSphericalCap (stdBasisS2 2) (Real.cos ω)` equals
`(Real.pi * Real.sin ω ^ 2) • (stdBasisS2 2 : E3)`. -/
theorem spherical_cap_stokes_witness {ω : ℝ} (hω0 : 0 < ω) (hωpi : ω < Real.pi / 2) :
    ∫ u in Metric.closedSphericalCap (stdBasisS2 2 : E3) (Real.cos ω), (u : E3)
        ∂(volume : Measure E3).toSphere =
      (Real.pi * Real.sin ω ^ 2) • (stdBasisS2 2 : E3) := by
  let e₂ : S2 := stdBasisS2 2
  have hsin_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hωpi⟩
  let R : ℝ := Real.tan ω
  have hR_pos : 0 < R := by dsimp [R]; rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  let ℓ : ℝ := 2 * Real.pi * Real.sin ω
  have hℓ_pos : 0 < ℓ := by positivity
  have hbm := capBoundary_witness hω0 hωpi
  -- Identify gnomonicPlaneMap e₂ ∘ capBoundary ω with circleMap 0 R ∘ (· * (sin ω)⁻¹)
  have h01 : ⟪(stdBasisS2 0 : E3), (stdBasisS2 1 : E3)⟫_ℝ = 0 := by
    simp [coe_stdBasisS2, EuclideanSpace.inner_single_right]
  have h02 : ⟪(stdBasisS2 0 : E3), (stdBasisS2 2 : E3)⟫_ℝ = 0 := by
    simp [coe_stdBasisS2, EuclideanSpace.inner_single_right]
  have h12 : ⟪(stdBasisS2 1 : E3), (stdBasisS2 2 : E3)⟫_ℝ = 0 := by
    simp [coe_stdBasisS2, EuclideanSpace.inner_single_right]
  have hinner_pole (t : ℝ) : ⟪capBoundary ω t, (e₂ : E3)⟫_ℝ = Real.cos ω := by
    rw [capBoundary_def, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      h02, h12, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    ring
  have hη_eq : gnomonicPlaneMap e₂ ∘ capBoundary ω =
      fun t : ℝ ↦ circleMap 0 R ((Real.sin ω)⁻¹ * t + 0) := by
    funext t
    apply Complex.ext
    · dsimp only [Function.comp_apply, e₂, R]
      rw [gnomonicPlaneMap_re, coe_orthBasisFrame_stdBasisS2_two_zero, hinner_pole,
        circleMap, zero_add, add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero, Real.tan_eq_sin_div_cos,
        capBoundary_def, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow,
        real_inner_comm (stdBasisS2 0 : E3) (stdBasisS2 1 : E3), h01,
        real_inner_comm (stdBasisS2 0 : E3) (stdBasisS2 2 : E3), h02,
        show (Real.sin ω)⁻¹ * t = t / Real.sin ω by ring]
      field_simp; ring
    · dsimp only [Function.comp_apply, e₂, R]
      rw [gnomonicPlaneMap_im, coe_orthBasisFrame_stdBasisS2_two_one, hinner_pole,
        circleMap, zero_add, add_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, Real.tan_eq_sin_div_cos,
        capBoundary_def, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        h01, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere, one_pow,
        real_inner_comm (stdBasisS2 1 : E3) (stdBasisS2 2 : E3), h12,
        show (Real.sin ω)⁻¹ * t = t / Real.sin ω by ring]
      field_simp; ring
  have himg_trace : (gnomonicPlaneMap e₂ ∘ capBoundary ω) '' Set.Icc 0 ℓ =
      Metric.sphere (0 : ℂ) R := by
    rw [hη_eq]
    ext z; constructor
    · rintro ⟨t, _, rfl⟩
      exact circleMap_mem_sphere 0 hR_pos.le _
    · intro hz
      have hz' : z ∈ Metric.sphere (0 : ℂ) |R| := by rwa [abs_of_pos hR_pos]
      rw [← image_circleMap_Ioc 0 R] at hz'
      rcases hz' with ⟨θ, hθ, rfl⟩
      refine ⟨θ * Real.sin ω, ⟨mul_nonneg hθ.1.le hsin_pos.le,
        mul_le_mul_of_nonneg_right hθ.2 hsin_pos.le⟩, ?_⟩
      exact congrArg (circleMap 0 R) (by field_simp; ring)
  have hH_eq : TauCeti.filledHull ((gnomonicPlaneMap e₂ ∘ capBoundary ω) '' Set.Icc 0 ℓ) =
      Metric.closedBall (0 : ℂ) R := by
    rw [himg_trace, TauCeti.filledHull_sphere 0 hR_pos.le]
  have hwind : ∀ z ∈ TauCeti.filledHull ((gnomonicPlaneMap e₂ ∘ capBoundary ω) '' Set.Icc 0 ℓ) \
        ((gnomonicPlaneMap e₂ ∘ capBoundary ω) '' Set.Icc 0 ℓ),
      TauCeti.Contour.windingNumber (gnomonicPlaneMap e₂ ∘ capBoundary ω) 0 ℓ z = 1 := by
    intro z hz
    rw [hH_eq, himg_trace] at hz
    have hdist : dist z 0 < R := lt_of_le_of_ne (Metric.mem_closedBall.mp hz.1)
      (fun heq ↦ hz.2 (Metric.mem_sphere.mpr heq))
    rw [hη_eq]
    have hrep := TauCeti.Contour.windingNumber_comp_mul_add
      (γ := circleMap 0 R) (r := (Real.sin ω)⁻¹) (s := 0) (a := 0) (b := ℓ) (z₀ := z)
      (fun u _ ↦ differentiable_circleMap 0 R u)
      (Complex.continuous_deriv_circleMap 0 R).continuousOn
      (fun u _ ↦ circleMap_ne_mem_ball (Metric.mem_ball.mpr hdist) u)
    rw [mul_zero, add_zero, add_zero,
      show (Real.sin ω)⁻¹ * ℓ = 2 * Real.pi by dsimp [ℓ]; field_simp] at hrep
    change TauCeti.Contour.windingNumber (circleMap 0 R ∘ fun t ↦ (Real.sin ω)⁻¹ * t + 0) 0 ℓ z = 1
    rw [hrep]
    exact TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt hdist
  have hΩ_eq : gnomonicChart e₂ ''
      (gnomonicPlaneIso e₂ ''
        TauCeti.filledHull ((gnomonicPlaneMap e₂ ∘ capBoundary ω) '' Set.Icc 0 ℓ)) =
      Metric.closedSphericalCap (e₂ : E3) (Real.cos ω) := by
    rw [hH_eq]
    ext u; constructor
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      rw [Metric.mem_closedSphericalCap, inner_gnomonicChart_pole]
      have hnorm : ‖gnomonicPlaneIso e₂ z‖ ≤ R := by
        rw [(gnomonicPlaneIso e₂).norm_map]
        simpa [dist_zero_right] using Metric.mem_closedBall.mp hz
      have hsq : 1 + ‖gnomonicPlaneIso e₂ z‖ ^ 2 ≤ (Real.cos ω)⁻¹ ^ 2 := by
        calc 1 + ‖gnomonicPlaneIso e₂ z‖ ^ 2 ≤ 1 + R ^ 2 :=
              add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) 1
          _ = (Real.cos ω)⁻¹ ^ 2 := by dsimp [R]; rw [one_add_tan_sq_eq hcos_pos.ne', inv_pow]
      have hsqrt : Real.sqrt (1 + ‖gnomonicPlaneIso e₂ z‖ ^ 2) ≤ (Real.cos ω)⁻¹ :=
        (Real.sqrt_le_iff.mpr ⟨inv_nonneg.mpr hcos_pos.le, hsq⟩)
      exact (inv_inv (Real.cos ω) ▸
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt)
    · intro hu
      have hcos_le : Real.cos ω ≤ ⟪(u : E3), (e₂ : E3)⟫_ℝ := Metric.mem_closedSphericalCap.mp hu
      have hu_hemi : u ∈ Metric.openHemisphere (e₂ : E3) :=
        Metric.mem_openHemisphere.mpr (lt_of_lt_of_le hcos_pos hcos_le)
      let w := gnomonicChartInv e₂ u
      let z := (gnomonicPlaneIso e₂).symm w
      refine ⟨w, ⟨z, ?_, (gnomonicPlaneIso e₂).apply_symm_apply w⟩,
        gnomonicChart_gnomonicChartInv hu_hemi⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← (gnomonicPlaneIso e₂).norm_map,
        (gnomonicPlaneIso e₂).apply_symm_apply]
      have h1 : 1 + ‖w‖ ^ 2 = (⟪(u : E3), (e₂ : E3)⟫_ℝ)⁻¹ ^ 2 := by
        have h := inner_gnomonicChart_pole e₂ w
        rw [gnomonicChart_gnomonicChartInv hu_hemi] at h
        have h2 := congrArg (fun x : ℝ ↦ (x⁻¹) ^ 2) h
        rw [inv_inv, Real.sq_sqrt (by positivity)] at h2
        exact h2.symm
      have hle : ‖w‖ ^ 2 ≤ R ^ 2 := by
        have hinv : (⟪(u : E3), (e₂ : E3)⟫_ℝ)⁻¹ ≤ (Real.cos ω)⁻¹ := inv_anti₀ hcos_pos hcos_le
        have hinv_sq : (⟪(u : E3), (e₂ : E3)⟫_ℝ)⁻¹ ^ 2 ≤ (Real.cos ω)⁻¹ ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le hcos_pos hcos_le).le) hinv 2
        have htan_sq : 1 + R ^ 2 = (Real.cos ω)⁻¹ ^ 2 := by
          dsimp [R]; rw [one_add_tan_sq_eq hcos_pos.ne', inv_pow]
        linarith
      exact nonneg_le_nonneg_of_sq_le_sq hR_pos.le (by simpa [sq] using hle)
  have hc1_cap : ContDiffOn ℝ 1 (capBoundary ω) (Set.Icc 0 ℓ) :=
    ((contDiff_capBoundary ω).of_le (by simp)).contDiffOn
  have hstokes := spherical_stokes_centroid e₂ hℓ_pos hc1_cap hbm.1
    (fun t _ ↦ (hbm.2.1 t).1)
    (fun t _ ↦ by rw [hinner_pole]; exact hcos_pos)
    hwind
  dsimp only at hstokes
  rw [hΩ_eq, hbm.2.2.2.2.1, smul_smul] at hstokes
  rw [hstokes]
  congr 1
  ring

end CapStokesWitness

end Geometry.Sphere

end
