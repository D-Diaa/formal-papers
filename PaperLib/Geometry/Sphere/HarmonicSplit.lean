module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# First-Order Spherical Harmonic Decomposition

On the unit sphere `Metric.sphere (0 : E) 1` of a finite-dimensional real inner product space `E`
equipped with the uniform probability measure `TauCeti.Probability.uniformSphereMeasure E`, every
integrable scalar observable `F` admits an $L^2$-orthogonal decomposition
$$F(u) = c_F + \langle A_F, u \rangle + h_F(u)$$
into its spherical mean `c_F = sphericalMean E F`, its degree-one linear vector
`A_F = sphericalLinearVec E F = d • ∫ u, F u • (u : E) ∂σ`, and its higher-harmonic remainder
`h_F = sphericalHarmonicRem E F`, which is orthogonal to constants and linear functions.

1. **Axial symmetry under Householder reflections**: for any unit vector `u` and continuous
   `g : ℝ → ℝ`, `∫ x, g ⟪u, x⟫ • (x : E) ∂σ = (∫ x, g ⟪u, x⟫ * ⟪u, x⟫ ∂σ) • u`
   (`InnerProductGeometry.integral_comp_inner_smul_uniformSphereMeasure`).
2. **Orthogonality and $L^\infty$ stability**: exact orthogonality of `sphericalHarmonicRem E F`
   against constants and linear functionals, plus sup-norm stability
   `|h_F u - h_G u| ≤ (2 + √d) * M` when `|F - G| ≤ M`.

## Main declarations

* `InnerProductGeometry.integral_comp_inner_smul_uniformSphereMeasure`
* `InnerProductGeometry.sphericalMean`, `InnerProductGeometry.sphericalMean_def`,
  `InnerProductGeometry.sphericalMean_zero`, `InnerProductGeometry.sphericalMean_const`,
  `InnerProductGeometry.sphericalMean_neg`
* `InnerProductGeometry.sphericalLinearVec`, `InnerProductGeometry.sphericalLinearVec_def`,
  `InnerProductGeometry.sphericalLinearVec_zero`, `InnerProductGeometry.sphericalLinearVec_const`,
  `InnerProductGeometry.sphericalLinearVec_neg`
* `InnerProductGeometry.sphericalHarmonicRem`, `InnerProductGeometry.sphericalHarmonicRem_def`,
  `InnerProductGeometry.sphericalHarmonicRem_apply`,
  `InnerProductGeometry.sphericalHarmonicRem_zero`,
  `InnerProductGeometry.sphericalHarmonicRem_const`, `InnerProductGeometry.sphericalHarmonicRem_neg`
* `InnerProductGeometry.abs_sphericalMean_le`
* `InnerProductGeometry.integral_sphericalHarmonicRem`
* `InnerProductGeometry.integral_sphericalHarmonicRem_mul_inner`
* `InnerProductGeometry.norm_sphericalLinearVec_sub_le`
* `InnerProductGeometry.abs_sphericalHarmonicRem_sub_le`
-/

@[expose] public section

noncomputable section

namespace InnerProductGeometry

open Filter MeasureTheory Metric Module ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Axial Symmetry of Uniaxial Spherical Vector Integrals -/

section AxialSymmetry

private def householderReflection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) (hw : ‖w‖ = 1) : E ≃ₗᵢ[ℝ] E where
  toFun y := y - (2 * ⟪w, y⟫) • w
  invFun y := y - (2 * ⟪w, y⟫) • w
  left_inv y := by
    dsimp only
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
    have h2 : (2 * (⟪w, y⟫ - 2 * ⟪w, y⟫)) • w = (-(2 * ⟪w, y⟫)) • w := by
      congr 1
      ring
    rw [h2, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv y := by
    dsimp only
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
    have h2 : (2 * (⟪w, y⟫ - 2 * ⟪w, y⟫)) • w = (-(2 * ⟪w, y⟫)) • w := by
      congr 1
      ring
    rw [h2, neg_smul, sub_neg_eq_add, sub_add_cancel]
  map_add' y₁ y₂ := by
    rw [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c y := by
    rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul, mul_left_comm c 2 ⟪w, y⟫]
  norm_map' y := by
    change ‖y - (2 * ⟪w, y⟫) • w‖ = ‖y‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm y w, hw]
    ring

private lemma integral_inner_mul_inner_eq_zero_of_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u w : E} (hw : ‖w‖ = 1) (huw : ⟪w, u⟫ = 0) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x : sphere (0 : E) 1, g ⟪u, (x : E)⟫ * ⟪w, (x : E)⟫ ∂uniformSphereMeasure E = 0 := by
  let R := householderReflection w hw
  let φ : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map R (fun x hx ↦ by simpa using hx)
  have hφ_meas : Measurable φ := R.continuous.measurable.subtype_map _
  have hmp : (uniformSphereMeasure E).map φ = uniformSphereMeasure E :=
    R.map_uniformSphereMeasure
  have huw' : ⟪u, w⟫ = 0 := (real_inner_comm u w).symm.trans huw
  have hint_eq : ∫ x : sphere (0 : E) 1, g ⟪u, (x : E)⟫ * ⟪w, (x : E)⟫ ∂uniformSphereMeasure E =
      -∫ x : sphere (0 : E) 1, g ⟪u, (x : E)⟫ * ⟪w, (x : E)⟫ ∂uniformSphereMeasure E := by
    conv_lhs => rw [← hmp]
    have hint : Integrable (fun x : sphere (0 : E) 1 ↦ g ⟪u, (x : E)⟫ * ⟪w, (x : E)⟫)
        ((uniformSphereMeasure E).map φ) := by
      rw [hmp]
      exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_map hφ_meas.aemeasurable hint.aestronglyMeasurable, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h1 : ⟪u, R (x : E)⟫ = ⟪u, (x : E)⟫ := by
      change ⟪u, (x : E) - (2 * ⟪w, (x : E)⟫) • w⟫ = ⟪u, (x : E)⟫
      rw [inner_sub_right, inner_smul_right, huw', mul_zero, sub_zero]
    have h2 : ⟪w, R (x : E)⟫ = -⟪w, (x : E)⟫ := by
      change ⟪w, (x : E) - (2 * ⟪w, (x : E)⟫) • w⟫ = -⟪w, (x : E)⟫
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
      ring
    change g ⟪u, R (x : E)⟫ * ⟪w, R (x : E)⟫ = -(g ⟪u, (x : E)⟫ * ⟪w, (x : E)⟫)
    rw [h1, h2, mul_neg]
  linarith

/-- For any unit vector `u` and continuous function `g : ℝ → ℝ` on a finite-dimensional real inner
product space `E`, the spherical average `∫ x, g ⟪u, x⟫ • x ∂σ` points along `u` with scalar
factor `∫ x, g ⟪u, x⟫ * ⟪u, x⟫ ∂σ`. -/
theorem integral_comp_inner_smul_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x : sphere (0 : E) 1, g ⟪u, (x : E)⟫ • (x : E) ∂uniformSphereMeasure E =
      (∫ x : sphere (0 : E) 1, g ⟪u, (x : E)⟫ * ⟪u, (x : E)⟫ ∂uniformSphereMeasure E) • u := by
  have hint : Integrable (fun x : sphere (0 : E) 1 ↦ g ⟪u, (x : E)⟫ • (x : E))
      (uniformSphereMeasure E) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ext_inner_left ℝ fun z ↦ ?_
  rw [← integral_inner hint z, real_inner_smul_right]
  let w : E := z - ⟪z, u⟫ • u
  have huw : ⟪w, u⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      sub_self]
  have hz_eq : z = ⟪z, u⟫ • u + w := by simp [w]
  have hw_int : ∫ x : sphere (0 : E) 1, ⟪w, (x : E)⟫ * g ⟪u, (x : E)⟫ ∂uniformSphereMeasure E =
      0 := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let w₀ : E := ‖w‖⁻¹ • w
      have hw₀ : ‖w₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have huw₀ : ⟪w₀, u⟫ = 0 := by
        rw [real_inner_smul_left, huw, mul_zero]
      have h0 := integral_inner_mul_inner_eq_zero_of_orthogonal hw₀ huw₀ hg
      have heq : (fun x : sphere (0 : E) 1 ↦ ⟪w, (x : E)⟫ * g ⟪u, (x : E)⟫) =
          fun x : sphere (0 : E) 1 ↦ ‖w‖ * (g ⟪u, (x : E)⟫ * ⟪w₀, (x : E)⟫) :=
        funext fun x ↦ by
          have hw_eq : w = ‖w‖ • w₀ := by
            rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
          conv_lhs => rw [hw_eq, real_inner_smul_left]
          ring
      rw [heq, integral_const_mul, h0, mul_zero]
  have hsplit : (fun x : sphere (0 : E) 1 ↦ ⟪z, g ⟪u, (x : E)⟫ • (x : E)⟫) =
      fun x : sphere (0 : E) 1 ↦ ⟪z, u⟫ * (g ⟪u, (x : E)⟫ * ⟪u, (x : E)⟫) +
        ⟪w, (x : E)⟫ * g ⟪u, (x : E)⟫ :=
    funext fun x ↦ by
      conv_lhs => rw [hz_eq]
      rw [inner_add_left, real_inner_smul_left, inner_smul_right, inner_smul_right]
      ring
  have hint1 : Integrable (fun x : sphere (0 : E) 1 ↦ ⟪z, u⟫ * (g ⟪u, (x : E)⟫ * ⟪u, (x : E)⟫))
      (uniformSphereMeasure E) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x : sphere (0 : E) 1 ↦ ⟪w, (x : E)⟫ * g ⟪u, (x : E)⟫)
      (uniformSphereMeasure E) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hsplit, integral_add hint1 hint2, integral_const_mul, hw_int, add_zero,
    real_inner_comm u z, mul_comm]

end AxialSymmetry

/-! ### 2. First-Order Spherical Harmonic Decomposition -/

section Decomposition

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spherical mean `∫ u, F u ∂uniformSphereMeasure E` of a function `F : sphere (0 : E) 1 → ℝ`. -/
def sphericalMean (F : sphere (0 : E) 1 → ℝ) : ℝ :=
  ∫ u : sphere (0 : E) 1, F u ∂uniformSphereMeasure E

/-- Definitional unfolding of `sphericalMean`. -/
theorem sphericalMean_def (F : sphere (0 : E) 1 → ℝ) :
    sphericalMean E F = ∫ u : sphere (0 : E) 1, F u ∂uniformSphereMeasure E :=
  rfl

/-- Degree-one spherical harmonic linear coefficient vector
`d • ∫ u, F u • (u : E) ∂uniformSphereMeasure E`. -/
def sphericalLinearVec (F : sphere (0 : E) 1 → ℝ) : E :=
  (Module.finrank ℝ E : ℝ) • ∫ u : sphere (0 : E) 1, F u • (u : E) ∂uniformSphereMeasure E

/-- Definitional unfolding of `sphericalLinearVec`. -/
theorem sphericalLinearVec_def (F : sphere (0 : E) 1 → ℝ) :
    sphericalLinearVec E F =
      (Module.finrank ℝ E : ℝ) • ∫ u : sphere (0 : E) 1, F u • (u : E) ∂uniformSphereMeasure E :=
  rfl

/-- Higher-harmonic remainder `F u - sphericalMean E F - ⟪sphericalLinearVec E F, u⟫`
of `F` on `sphere (0 : E) 1`. -/
def sphericalHarmonicRem (F : sphere (0 : E) 1 → ℝ) (u : sphere (0 : E) 1) : ℝ :=
  F u - sphericalMean E F - ⟪sphericalLinearVec E F, (u : E)⟫

/-- Definitional unfolding of `sphericalHarmonicRem`. -/
theorem sphericalHarmonicRem_def (F : sphere (0 : E) 1 → ℝ) (u : sphere (0 : E) 1) :
    sphericalHarmonicRem E F u = F u - sphericalMean E F - ⟪sphericalLinearVec E F, (u : E)⟫ :=
  rfl

/-- Pointwise identity `F u = sphericalMean E F + ⟪sphericalLinearVec E F, u⟫ +
sphericalHarmonicRem E F u`. -/
theorem sphericalHarmonicRem_apply (F : sphere (0 : E) 1 → ℝ) (u : sphere (0 : E) 1) :
    F u = sphericalMean E F + ⟪sphericalLinearVec E F, (u : E)⟫ + sphericalHarmonicRem E F u := by
  rw [sphericalHarmonicRem_def]
  ring

variable {E}

private lemma integrable_smul_coe_of_integrable {F : sphere (0 : E) 1 → ℝ}
    (hF : Integrable F (uniformSphereMeasure E)) :
    Integrable (fun u : sphere (0 : E) 1 ↦ F u • (u : E)) (uniformSphereMeasure E) := by
  refine hF.norm.mono' (hF.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  rw [norm_smul, norm_eq_of_mem_sphere u, mul_one]

/-- Uniform pointwise bound `|F u| ≤ M` yields `|sphericalMean E F| ≤ M` for `0 ≤ M`. -/
theorem abs_sphericalMean_le {F : sphere (0 : E) 1 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ u, |F u| ≤ M) :
    |sphericalMean E F| ≤ M := by
  rw [sphericalMean_def]
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    simp [hzero, hM]
  · by_cases hFint : Integrable F (uniformSphereMeasure E)
    · exact (abs_integral_le_integral_abs).trans
        ((integral_mono hFint.abs (integrable_const M) hF).trans_eq (by simp))
    · rw [integral_undef hFint, abs_zero]
      exact hM

/-- The higher-harmonic remainder `sphericalHarmonicRem E F` has mean zero for any integrable
`F`. -/
theorem integral_sphericalHarmonicRem {F : sphere (0 : E) 1 → ℝ}
    (hF : Integrable F (uniformSphereMeasure E)) :
    ∫ u : sphere (0 : E) 1, sphericalHarmonicRem E F u ∂uniformSphereMeasure E = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    simp [hzero]
  · have hlin : Integrable (fun u : sphere (0 : E) 1 ↦ ⟪sphericalLinearVec E F, (u : E)⟫)
        (uniformSphereMeasure E) :=
      ((memLp_coe_uniformSphereMeasure (E := E) 1).integrable le_rfl).const_inner _
    simp_rw [sphericalHarmonicRem_def]
    rw [integral_sub (μ := uniformSphereMeasure E) (f := fun u ↦ F u - sphericalMean E F)
        (g := fun u ↦ ⟪sphericalLinearVec E F, (u : E)⟫) (hF.sub (integrable_const _)) hlin,
      integral_sub (μ := uniformSphereMeasure E) (f := F) (g := fun _ ↦ sphericalMean E F)
        hF (integrable_const _),
      sphericalMean_def, integral_const, probReal_univ, one_smul, sub_self, zero_sub,
      integral_inner ((memLp_coe_uniformSphereMeasure (E := E) 1).integrable le_rfl),
      integral_coe_uniformSphereMeasure, inner_zero_right, neg_zero]

/-- The higher-harmonic remainder `sphericalHarmonicRem E F` is orthogonal to every linear
functional `u ↦ ⟪w, u⟫` when `F` is integrable. -/
theorem integral_sphericalHarmonicRem_mul_inner {F : sphere (0 : E) 1 → ℝ}
    (hF : Integrable F (uniformSphereMeasure E)) (w : E) :
    ∫ u : sphere (0 : E) 1, sphericalHarmonicRem E F u * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E =
      0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    simp [hzero]
  · have hd_pos : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hFu_int : Integrable (fun u : sphere (0 : E) 1 ↦ F u • (u : E))
        (uniformSphereMeasure E) :=
      integrable_smul_coe_of_integrable hF
    have h1 : Integrable (fun u : sphere (0 : E) 1 ↦ F u * ⟪w, (u : E)⟫)
        (uniformSphereMeasure E) := by
      refine (hF.norm.const_mul ‖w‖).mono'
        (hF.aestronglyMeasurable.mul
          (continuous_const.inner continuous_subtype_val).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm ‖w‖]
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm w (u : E)).trans_eq (by rw [norm_eq_of_mem_sphere u, mul_one]))
        (abs_nonneg _)
    have h2 : Integrable (fun u : sphere (0 : E) 1 ↦ sphericalMean E F * ⟪w, (u : E)⟫)
        (uniformSphereMeasure E) :=
      (((memLp_coe_uniformSphereMeasure (E := E) 1).integrable le_rfl).const_inner w).const_mul _
    have h3 : Integrable (fun u : sphere (0 : E) 1 ↦
        ⟪sphericalLinearVec E F, (u : E)⟫ * ⟪w, (u : E)⟫) (uniformSphereMeasure E) :=
      ((memLp_coe_uniformSphereMeasure (E := E) 2).const_inner _).integrable_mul
        ((memLp_coe_uniformSphereMeasure (E := E) 2).const_inner w)
    have hsub : ∀ u : sphere (0 : E) 1,
        sphericalHarmonicRem E F u * ⟪w, (u : E)⟫ =
          (F u * ⟪w, (u : E)⟫ - sphericalMean E F * ⟪w, (u : E)⟫) -
            ⟪sphericalLinearVec E F, (u : E)⟫ * ⟪w, (u : E)⟫ := fun u ↦ by
      rw [sphericalHarmonicRem_def]
      ring
    simp_rw [hsub]
    rw [integral_sub (μ := uniformSphereMeasure E)
        (f := fun u ↦ F u * ⟪w, (u : E)⟫ - sphericalMean E F * ⟪w, (u : E)⟫)
        (g := fun u ↦ ⟪sphericalLinearVec E F, (u : E)⟫ * ⟪w, (u : E)⟫) (h1.sub h2) h3,
      integral_sub (μ := uniformSphereMeasure E)
        (f := fun u ↦ F u * ⟪w, (u : E)⟫) (g := fun u ↦ sphericalMean E F * ⟪w, (u : E)⟫) h1 h2]
    have hm2 : ∫ u : sphere (0 : E) 1, sphericalMean E F * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E =
        0 := by
      rw [integral_const_mul,
        integral_inner ((memLp_coe_uniformSphereMeasure (E := E) 1).integrable le_rfl),
        integral_coe_uniformSphereMeasure, inner_zero_right, mul_zero]
    have hm1 : ∫ u : sphere (0 : E) 1, F u * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E =
        ⟪w, sphericalLinearVec E F⟫ / (Module.finrank ℝ E : ℝ) := by
      rw [sphericalLinearVec_def, inner_smul_right, ← integral_inner hFu_int w]
      simp_rw [inner_smul_right, mul_comm (F _)]
      field_simp [hd_pos]
    have hm3 : ∫ u : sphere (0 : E) 1, ⟪sphericalLinearVec E F, (u : E)⟫ * ⟪w, (u : E)⟫
        ∂uniformSphereMeasure E = ⟪sphericalLinearVec E F, w⟫ / (Module.finrank ℝ E : ℝ) :=
      integral_inner_mul_inner_uniformSphereMeasure (sphericalLinearVec E F) w
    rw [hm1, hm2, hm3, real_inner_comm w (sphericalLinearVec E F)]
    ring

/-- Sup-norm stability of `sphericalLinearVec`: if `|F u - G u| ≤ M` everywhere for integrable
`F, G`, then `‖sphericalLinearVec E F - sphericalLinearVec E G‖ ≤ √(finrank ℝ E) * M`. -/
theorem norm_sphericalLinearVec_sub_le {F G : sphere (0 : E) 1 → ℝ}
    (hF : Integrable F (uniformSphereMeasure E)) (hG : Integrable G (uniformSphereMeasure E))
    {M : ℝ} (hM : 0 ≤ M) (hFG : ∀ u, |F u - G u| ≤ M) :
    ‖sphericalLinearVec E F - sphericalLinearVec E G‖ ≤ Real.sqrt (Module.finrank ℝ E) * M := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    simp only [sphericalLinearVec_def, hzero, integral_zero_measure, smul_zero, sub_self, norm_zero]
    positivity
  · set d : ℕ := Module.finrank ℝ E
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
    have hFu_int : Integrable (fun u : sphere (0 : E) 1 ↦ F u • (u : E))
        (uniformSphereMeasure E) :=
      integrable_smul_coe_of_integrable hF
    have hGu_int : Integrable (fun u : sphere (0 : E) 1 ↦ G u • (u : E))
        (uniformSphereMeasure E) :=
      integrable_smul_coe_of_integrable hG
    set V := sphericalLinearVec E F - sphericalLinearVec E G
    by_cases hV0 : V = 0
    · rw [hV0, norm_zero]
      positivity
    · have hV_pos : 0 < ‖V‖ := norm_pos_iff.mpr hV0
      let w : E := ‖V‖⁻¹ • V
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV_pos.le),
          inv_mul_cancel₀ hV_pos.ne']
      have hnorm_eq : ‖V‖ = ⟪V, w⟫ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hV_pos.ne', one_mul]
      rw [hnorm_eq]
      have hsub_int : Integrable (fun u : sphere (0 : E) 1 ↦ F u • (u : E) - G u • (u : E))
          (uniformSphereMeasure E) := hFu_int.sub hGu_int
      have hsub_eq : ⟪V, w⟫ =
          (d : ℝ) * ∫ u : sphere (0 : E) 1, (F u - G u) * ⟪(u : E), w⟫
            ∂uniformSphereMeasure E := by
        dsimp only [V]
        rw [sphericalLinearVec_def E F, sphericalLinearVec_def E G, ← smul_sub,
          ← integral_sub hFu_int hGu_int, real_inner_smul_left]
        congr 1
        rw [real_inner_comm _ _, ← integral_inner hsub_int w]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [← sub_smul, real_inner_smul_right, real_inner_comm w (u : E)]
      have hmem_inner : MemLp (fun u : sphere (0 : E) 1 ↦ ⟪(u : E), w⟫) 2
          (uniformSphereMeasure E) :=
        ((memLp_coe_uniformSphereMeasure (E := E) 2).const_inner w).ae_eq
          (ae_of_all _ fun u ↦ real_inner_comm (u : E) w)
      have h_abs_int : |∫ u : sphere (0 : E) 1, (F u - G u) * ⟪(u : E), w⟫
          ∂uniformSphereMeasure E| ≤ M / Real.sqrt d := by
        refine abs_integral_le_integral_abs.trans ?_
        have hint_abs : Integrable (fun u : sphere (0 : E) 1 ↦ |F u - G u| * |⟪(u : E), w⟫|)
            (uniformSphereMeasure E) :=
          ((hmem_inner.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).abs.const_mul M).mono'
            ((continuous_abs.comp_aestronglyMeasurable (hF.sub hG).aestronglyMeasurable).mul
              (continuous_abs.comp_aestronglyMeasurable hmem_inner.aestronglyMeasurable))
            (ae_of_all _ fun u ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
              exact mul_le_mul_of_nonneg_right (hFG u) (abs_nonneg _))
        have h1 : ∫ u : sphere (0 : E) 1, |(F u - G u) * ⟪(u : E), w⟫| ∂uniformSphereMeasure E ≤
            M * ∫ u : sphere (0 : E) 1, |⟪(u : E), w⟫| ∂uniformSphereMeasure E := by
          simp_rw [abs_mul, ← integral_const_mul]
          exact integral_mono hint_abs
            ((hmem_inner.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).abs.const_mul M)
            fun u ↦ mul_le_mul_of_nonneg_right (hFG u) (abs_nonneg _)
        have hcs_sq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
          (memLp_const (1 : ℝ) : MemLp (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ)) 2
            (uniformSphereMeasure E))
          hmem_inner.norm
        have hn1 : ∫ u : sphere (0 : E) 1, (1 : ℝ) ^ 2 ∂uniformSphereMeasure E = 1 := by simp
        have hn2_sq : ∫ u : sphere (0 : E) 1, ‖⟪(u : E), w⟫‖ ^ 2 ∂uniformSphereMeasure E =
            1 / (d : ℝ) := by
          simp_rw [Real.norm_eq_abs, sq_abs]
          have h := integral_inner_mul_inner_uniformSphereMeasure (E := E) w w
          have hcomm : (fun u : sphere (0 : E) 1 ↦ ⟪(u : E), w⟫ ^ 2) =
              fun u : sphere (0 : E) 1 ↦ ⟪w, (u : E)⟫ * ⟪w, (u : E)⟫ :=
            funext fun u ↦ by rw [real_inner_comm (u : E) w, sq]
          rw [hcomm, h, real_inner_self_eq_norm_sq, hw, one_pow]
        simp only [one_mul] at hcs_sq
        rw [hn1, hn2_sq, one_mul] at hcs_sq
        simp only [Real.norm_eq_abs] at hcs_sq
        have hcs : ∫ u : sphere (0 : E) 1, |⟪(u : E), w⟫| ∂uniformSphereMeasure E ≤
            (Real.sqrt d)⁻¹ :=
          (Real.le_sqrt_of_sq_le hcs_sq).trans_eq (by rw [one_div, Real.sqrt_inv])
        exact h1.trans ((mul_le_mul_of_nonneg_left hcs hM).trans_eq (div_eq_mul_inv M _).symm)
      refine (le_abs_self _).trans ?_
      rw [hsub_eq, abs_mul, abs_of_nonneg hd_pos.le]
      calc
        (d : ℝ) * |∫ u : sphere (0 : E) 1, (F u - G u) * ⟪(u : E), w⟫ ∂uniformSphereMeasure E|
            ≤ (d : ℝ) * (M / Real.sqrt d) := mul_le_mul_of_nonneg_left h_abs_int hd_pos.le
        _ = (Real.sqrt d * Real.sqrt d) * (M / Real.sqrt d) := by
            conv_lhs => lhs; rw [← Real.mul_self_sqrt hd_pos.le]
        _ = Real.sqrt d * M := by
            rw [mul_assoc, mul_div_cancel₀ M (Real.sqrt_ne_zero'.mpr hd_pos)]

/-- Sup-norm stability of `sphericalHarmonicRem`: if `|F v - G v| ≤ M` everywhere for integrable
`F, G`, then `|sphericalHarmonicRem E F u - sphericalHarmonicRem E G u| ≤ (2 + √d) * M`. -/
theorem abs_sphericalHarmonicRem_sub_le {F G : sphere (0 : E) 1 → ℝ}
    (hF : Integrable F (uniformSphereMeasure E)) (hG : Integrable G (uniformSphereMeasure E))
    {M : ℝ} (hM : 0 ≤ M) (hFG : ∀ v, |F v - G v| ≤ M) (u : sphere (0 : E) 1) :
    |sphericalHarmonicRem E F u - sphericalHarmonicRem E G u| ≤
      (2 + Real.sqrt (Module.finrank ℝ E)) * M := by
  have hdiff : sphericalHarmonicRem E F u - sphericalHarmonicRem E G u =
      (F u - G u) - (sphericalMean E F - sphericalMean E G) -
        ⟪sphericalLinearVec E F - sphericalLinearVec E G, (u : E)⟫ := by
    simp only [sphericalHarmonicRem_def, inner_sub_left]
    ring
  have hmean : |sphericalMean E F - sphericalMean E G| ≤ M := by
    rw [sphericalMean_def, sphericalMean_def, ← integral_sub hF hG, ← sphericalMean_def]
    exact abs_sphericalMean_le hM hFG
  have hlin : |⟪sphericalLinearVec E F - sphericalLinearVec E G, (u : E)⟫| ≤
      Real.sqrt (Module.finrank ℝ E) * M := by
    calc
      |⟪sphericalLinearVec E F - sphericalLinearVec E G, (u : E)⟫|
          ≤ ‖sphericalLinearVec E F - sphericalLinearVec E G‖ * ‖(u : E)‖ :=
            abs_real_inner_le_norm _ _
      _ = ‖sphericalLinearVec E F - sphericalLinearVec E G‖ := by
            rw [norm_eq_of_mem_sphere u, mul_one]
      _ ≤ Real.sqrt (Module.finrank ℝ E) * M :=
            norm_sphericalLinearVec_sub_le hF hG hM hFG
  rw [hdiff]
  calc
    |(F u - G u) - (sphericalMean E F - sphericalMean E G) -
        ⟪sphericalLinearVec E F - sphericalLinearVec E G, (u : E)⟫|
        ≤ |(F u - G u) - (sphericalMean E F - sphericalMean E G)| +
            |⟪sphericalLinearVec E F - sphericalLinearVec E G, (u : E)⟫| := abs_sub _ _
    _ ≤ (|F u - G u| + |sphericalMean E F - sphericalMean E G|) +
          |⟪sphericalLinearVec E F - sphericalLinearVec E G, (u : E)⟫| :=
          add_le_add (abs_sub _ _) le_rfl
    _ ≤ (M + M) + Real.sqrt (Module.finrank ℝ E) * M :=
          add_le_add (add_le_add (hFG u) hmean) hlin
    _ = (2 + Real.sqrt (Module.finrank ℝ E)) * M := by ring

@[simp]
theorem sphericalMean_zero :
    sphericalMean E (fun _ : sphere (0 : E) 1 ↦ (0 : ℝ)) = 0 := by
  simp [sphericalMean_def]

@[simp]
theorem sphericalMean_const [Nontrivial E] (c : ℝ) :
    sphericalMean E (fun _ : sphere (0 : E) 1 ↦ c) = c := by
  simp [sphericalMean_def]

@[simp]
theorem sphericalMean_neg (F : sphere (0 : E) 1 → ℝ) :
    sphericalMean E (-F) = -sphericalMean E F := by
  simp [sphericalMean_def, integral_neg]

@[simp]
theorem sphericalLinearVec_zero :
    sphericalLinearVec E (fun _ : sphere (0 : E) 1 ↦ (0 : ℝ)) = 0 := by
  simp [sphericalLinearVec_def]

@[simp]
theorem sphericalLinearVec_const (c : ℝ) :
    sphericalLinearVec E (fun _ : sphere (0 : E) 1 ↦ c) = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    simp [sphericalLinearVec_def, hzero]
  · rw [sphericalLinearVec_def]
    have hmean : (∫ u : sphere (0 : E) 1, c • (u : E) ∂uniformSphereMeasure E) = 0 := by
      rw [integral_smul, integral_coe_uniformSphereMeasure, smul_zero]
    rw [hmean, smul_zero]

@[simp]
theorem sphericalLinearVec_neg (F : sphere (0 : E) 1 → ℝ) :
    sphericalLinearVec E (-F) = -sphericalLinearVec E F := by
  simp [sphericalLinearVec_def, integral_neg]

@[simp]
theorem sphericalHarmonicRem_zero :
    sphericalHarmonicRem E (fun _ : sphere (0 : E) 1 ↦ (0 : ℝ)) = 0 := by
  ext u
  simp [sphericalHarmonicRem_def]

@[simp]
theorem sphericalHarmonicRem_const [Nontrivial E] (c : ℝ) :
    sphericalHarmonicRem E (fun _ : sphere (0 : E) 1 ↦ c) = 0 := by
  ext u
  simp [sphericalHarmonicRem_def]

@[simp]
theorem sphericalHarmonicRem_neg (F : sphere (0 : E) 1 → ℝ) :
    sphericalHarmonicRem E (-F) = -sphericalHarmonicRem E F := by
  ext u
  simp only [sphericalHarmonicRem_def, Pi.neg_apply, sphericalMean_neg, sphericalLinearVec_neg,
    inner_neg_left]
  ring

end Decomposition

end InnerProductGeometry

end
