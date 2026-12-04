module

public import PaperLib.MeasureTheory.Group.UnitaryHaar
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Local Ichino–Ikeda–Zhang Matrix-Coefficient Integrals and Spherical Normalization

This module develops the local harmonic-analytic core of the Ichino–Ikeda–Zhang central
$L$-value formula for unitary Gan–Gross–Prasad periods, following W. Zhang, J. Amer. Math. Soc.
**27** (2014), 541–612 (§§1.3, 4.1–4.3), and W. T. Gan, B. H. Gross, and D. Prasad, Astérisque
**346** (2012), §§17–21. Complex inner products `⟪w, v⟫_ℂ` are conjugate-linear in `w` and
`ℂ`-linear in `v`.

## Main declarations

- `GlobalBessel.IsContinuousUnitaryAction`, `GlobalBessel.restrictUnitaryAction`,
  `GlobalBessel.unitaryMatrixCoeff`, `GlobalBessel.localBesselIntegrand`,
  `GlobalBessel.localBesselIntegral`, `GlobalBessel.localBesselDiag`
- `GlobalBessel.norm_localBesselIntegrand_le`, `GlobalBessel.integrable_localBesselIntegrand`,
  `GlobalBessel.norm_localBesselIntegral_le`, `GlobalBessel.star_localBesselIntegral`,
  `GlobalBessel.im_localBesselDiag`, `GlobalBessel.localBesselIntegral_translate_right`,
  `GlobalBessel.localBesselIntegral_translate_left`, `GlobalBessel.re_localBesselDiag_nonneg`
- `GlobalBessel.IsSphericalNormalized`, `GlobalBessel.normalizedLocalBessel`,
  `GlobalBessel.normalizedLocalBessel_smul`,
  `GlobalBessel.normalizedLocalBessel_eq_one_of_unramified`
- `GlobalBessel.localBesselTrivAction`, `GlobalBessel.localBesselWindingAction`,
  `GlobalBessel.localBesselConjWindingAction`, `GlobalBessel.localBesselStdUnitaryAction`,
  `GlobalBessel.localBesselCorankOneAction`, `GlobalBessel.localBesselDiag_u1_triv`,
  `GlobalBessel.localBesselDiag_u1_matching_winding`,
  `GlobalBessel.localBesselDiag_eq_zero_of_nontrivial_char_mismatch`,
  `GlobalBessel.localBesselDiag_corankOne_fixedBasis`,
  `GlobalBessel.localBesselDiag_corankOne_orthBasis_eq_zero`
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace GlobalBessel

/-! ### 1. Strongly continuous unitary actions, restriction, and single matrix coefficients -/
section UnitaryMatrixCoeff
variable {H G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Strong operator continuity of a monoid homomorphism `π : H →* (E →ₗᵢ[ℂ] E)` on a complex
inner product space `E`: for every vector `v : E`, the orbit map `h ↦ π h v` is continuous. -/
def IsContinuousUnitaryAction [TopologicalSpace H] [Monoid H] (π : H →* (E →ₗᵢ[ℂ] E)) : Prop :=
  ∀ v : E, Continuous (fun h : H ↦ π h v)
/-- Definitional characterization of `IsContinuousUnitaryAction`. -/
theorem isContinuousUnitaryAction_iff [TopologicalSpace H] [Monoid H] (π : H →* (E →ₗᵢ[ℂ] E)) :
    IsContinuousUnitaryAction π ↔ ∀ v : E, Continuous (fun h : H ↦ π h v) := Iff.rfl
/-- Orbit map continuity extracted from `IsContinuousUnitaryAction`. -/
theorem IsContinuousUnitaryAction.continuous_apply [TopologicalSpace H] [Monoid H]
    {π : H →* (E →ₗᵢ[ℂ] E)} (hπ : IsContinuousUnitaryAction π) (v : E) :
    Continuous (fun h : H ↦ π h v) := hπ v
/-- Restriction of a unitary action `πG : G →* (E →ₗᵢ[ℂ] E)` along a monoid homomorphism
`ι : H →* G` (modeling restriction along a Gan–Gross–Prasad subgroup embedding `H_v ↪ G_v`). -/
def restrictUnitaryAction [Monoid H] [Monoid G]
    (ι : H →* G) (πG : G →* (E →ₗᵢ[ℂ] E)) : H →* (E →ₗᵢ[ℂ] E) := πG.comp ι
/-- Pointwise evaluation of `restrictUnitaryAction`. -/
@[simp] theorem restrictUnitaryAction_apply [Monoid H] [Monoid G]
    (ι : H →* G) (πG : G →* (E →ₗᵢ[ℂ] E)) (h : H) (v : E) :
    restrictUnitaryAction ι πG h v = πG (ι h) v := rfl
/-- Strong continuity is preserved by restriction along any continuous homomorphism `ι`. -/
theorem isContinuousUnitaryAction_restrict [TopologicalSpace H] [TopologicalSpace G]
    [Monoid H] [Monoid G] {ι : H →* G} {πG : G →* (E →ₗᵢ[ℂ] E)}
    (hι : Continuous ι) (hπG : IsContinuousUnitaryAction πG) :
    IsContinuousUnitaryAction (restrictUnitaryAction ι πG) := fun v ↦ (hπG v).comp hι
private lemma unitaryAction_one_apply [Monoid H] (π : H →* (E →ₗᵢ[ℂ] E)) (v : E) : π 1 v = v := by
  rw [map_one]
  rfl
private lemma unitaryAction_mul_apply [Monoid H] (π : H →* (E →ₗᵢ[ℂ] E)) (g h : H) (v : E) :
    π (g * h) v = π g (π h v) := by
  rw [map_mul]
  rfl
private lemma unitaryAction_inv_apply_self [Group H] (π : H →* (E →ₗᵢ[ℂ] E)) (h : H) (v : E) :
    π h⁻¹ (π h v) = v := by rw [← unitaryAction_mul_apply, inv_mul_cancel, unitaryAction_one_apply]
private lemma inner_unitaryAction_inv_left [Group H] (π : H →* (E →ₗᵢ[ℂ] E)) (h : H) (w v : E) :
    ⟪π h⁻¹ w, v⟫_ℂ = ⟪w, π h v⟫_ℂ := by
  calc
    ⟪π h⁻¹ w, v⟫_ℂ = ⟪π h⁻¹ w, π h⁻¹ (π h v)⟫_ℂ := by rw [unitaryAction_inv_apply_self]
    _ = ⟪w, π h v⟫_ℂ := (π h⁻¹).inner_map_map w (π h v)
private lemma inner_unitaryAction_left [Group H] (π : H →* (E →ₗᵢ[ℂ] E)) (h : H) (w v : E) :
    ⟪π h w, v⟫_ℂ = ⟪w, π h⁻¹ v⟫_ℂ := by
  calc
    ⟪π h w, v⟫_ℂ = ⟪π (h⁻¹)⁻¹ w, v⟫_ℂ := by rw [inv_inv]
    _ = ⟪w, π h⁻¹ v⟫_ℂ := inner_unitaryAction_inv_left π h⁻¹ w v
/-- Single-representation matrix coefficient `Φ_{π, v, w}(h) := ⟪w, π h v⟫_ℂ` on a complex
inner product space `E` (`ℂ`-linear in `v`, conjugate-linear in `w`). -/
def unitaryMatrixCoeff [Monoid H] (π : H →* (E →ₗᵢ[ℂ] E)) (v w : E) (h : H) : ℂ := ⟪w, π h v⟫_ℂ
/-- Definitional unfolding of `unitaryMatrixCoeff`. -/
theorem unitaryMatrixCoeff_apply [Monoid H] (π : H →* (E →ₗᵢ[ℂ] E)) (v w : E) (h : H) :
    unitaryMatrixCoeff π v w h = ⟪w, π h v⟫_ℂ := rfl
/-- Evaluation of `unitaryMatrixCoeff` at the identity element `1 : H`. -/
@[simp] theorem unitaryMatrixCoeff_one [Monoid H] (π : H →* (E →ₗᵢ[ℂ] E)) (v w : E) :
    unitaryMatrixCoeff π v w 1 = ⟪w, v⟫_ℂ := by
  rw [unitaryMatrixCoeff_apply, unitaryAction_one_apply]
/-- Matrix coefficient of a restricted unitary action along `ι : H →* G`. -/
@[simp] theorem unitaryMatrixCoeff_restrict [Monoid H] [Monoid G]
    (ι : H →* G) (πG : G →* (E →ₗᵢ[ℂ] E)) (v w : E) (h : H) :
    unitaryMatrixCoeff (restrictUnitaryAction ι πG) v w h = unitaryMatrixCoeff πG v w (ι h) := rfl
/-- Additivity of `unitaryMatrixCoeff` in the first vector `v`. -/
theorem unitaryMatrixCoeff_add_left [Monoid H] (π : H →* (E →ₗᵢ[ℂ] E)) (v v' w : E) (h : H) :
    unitaryMatrixCoeff π (v + v') w h =
      unitaryMatrixCoeff π v w h + unitaryMatrixCoeff π v' w h := by
  rw [unitaryMatrixCoeff_apply, map_add, inner_add_right]
  rfl
/-- Additivity of `unitaryMatrixCoeff` in the second vector `w`. -/
theorem unitaryMatrixCoeff_add_right [Monoid H] (π : H →* (E →ₗᵢ[ℂ] E)) (v w w' : E) (h : H) :
    unitaryMatrixCoeff π v (w + w') h =
      unitaryMatrixCoeff π v w h + unitaryMatrixCoeff π v w' h := by
  rw [unitaryMatrixCoeff_apply, inner_add_left]
  rfl
/-- Complex linearity of `unitaryMatrixCoeff` in `v`. -/
theorem unitaryMatrixCoeff_smul_left [Monoid H] (π : H →* (E →ₗᵢ[ℂ] E)) (c : ℂ) (v w : E) (h : H) :
    unitaryMatrixCoeff π (c • v) w h = c * unitaryMatrixCoeff π v w h := by
  rw [unitaryMatrixCoeff_apply, map_smul, inner_smul_right]
  rfl
/-- Conjugate-linearity of `unitaryMatrixCoeff` in `w`. -/
theorem unitaryMatrixCoeff_smul_right [Monoid H] (π : H →* (E →ₗᵢ[ℂ] E)) (c : ℂ) (v w : E) (h : H) :
    unitaryMatrixCoeff π v (c • w) h = star c * unitaryMatrixCoeff π v w h := by
  rw [unitaryMatrixCoeff_apply, inner_smul_left, RCLike.star_def]
  rfl
/-- Right-translation equivariance of `unitaryMatrixCoeff` in `v`. -/
theorem unitaryMatrixCoeff_translate_right [Monoid H]
    (π : H →* (E →ₗᵢ[ℂ] E)) (h₀ : H) (v w : E) (h : H) :
    unitaryMatrixCoeff π (π h₀ v) w h = unitaryMatrixCoeff π v w (h * h₀) := by
  rw [unitaryMatrixCoeff_apply, unitaryMatrixCoeff_apply, unitaryAction_mul_apply]
/-- Left-translation equivariance of `unitaryMatrixCoeff` in `w` on a group `H`. -/
theorem unitaryMatrixCoeff_translate_left [Group H]
    (π : H →* (E →ₗᵢ[ℂ] E)) (h₀ : H) (v w : E) (h : H) :
    unitaryMatrixCoeff π v (π h₀ w) h = unitaryMatrixCoeff π v w (h₀⁻¹ * h) := by
  rw [unitaryMatrixCoeff_apply, unitaryMatrixCoeff_apply, unitaryAction_mul_apply,
    inner_unitaryAction_left]
/-- Hermitian conjugate-inversion identity `star (Φ_{π, v, w}(h)) = Φ_{π, w, v}(h⁻¹)`. -/
theorem star_unitaryMatrixCoeff [Group H] (π : H →* (E →ₗᵢ[ℂ] E)) (v w : E) (h : H) :
    star (unitaryMatrixCoeff π v w h) = unitaryMatrixCoeff π w v h⁻¹ := by
  rw [unitaryMatrixCoeff_apply, unitaryMatrixCoeff_apply, RCLike.star_def, inner_conj_symm,
    inner_unitaryAction_left]
/-- Pointwise Cauchy–Schwarz bound `‖unitaryMatrixCoeff π v w h‖ ≤ ‖v‖ * ‖w‖`. -/
theorem norm_unitaryMatrixCoeff_le [Monoid H] (π : H →* (E →ₗᵢ[ℂ] E)) (v w : E) (h : H) :
    ‖unitaryMatrixCoeff π v w h‖ ≤ ‖v‖ * ‖w‖ := by
  calc
    ‖unitaryMatrixCoeff π v w h‖ ≤ ‖w‖ * ‖π h v‖ := norm_inner_le_norm w (π h v)
    _ = ‖w‖ * ‖v‖ := by rw [(π h).norm_map]
    _ = ‖v‖ * ‖w‖ := mul_comm ‖w‖ ‖v‖
/-- Continuity of `h ↦ unitaryMatrixCoeff π v w h` under `IsContinuousUnitaryAction π`. -/
theorem continuous_unitaryMatrixCoeff [TopologicalSpace H] [Monoid H]
    {π : H →* (E →ₗᵢ[ℂ] E)} (hπ : IsContinuousUnitaryAction π) (v w : E) :
    Continuous (unitaryMatrixCoeff π v w) := continuous_const.inner (hπ v)

end UnitaryMatrixCoeff

/-! ### 2. Product matrix-coefficient integrand and local Bessel functional -/

section LocalBesselFunctional

variable {H G E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
/-- Product local Bessel matrix-coefficient integrand
`𝓘(v₁, w₁, v₂, w₂)(h) := ⟪w₁, π₁ h v₁⟫_ℂ * ⟪w₂, π₂ h v₂⟫_ℂ` on `H`. -/
def localBesselIntegrand [Monoid H] (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂))
    (v₁ w₁ : E₁) (v₂ w₂ : E₂) (h : H) : ℂ :=
  unitaryMatrixCoeff π₁ v₁ w₁ h * unitaryMatrixCoeff π₂ v₂ w₂ h
/-- Definitional unfolding of `localBesselIntegrand`. -/
theorem localBesselIntegrand_apply [Monoid H] (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂))
    (v₁ w₁ : E₁) (v₂ w₂ : E₂) (h : H) :
    localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂ h =
      unitaryMatrixCoeff π₁ v₁ w₁ h * unitaryMatrixCoeff π₂ v₂ w₂ h := rfl
/-- Evaluation of `localBesselIntegrand` at `1 : H`. -/
@[simp] theorem localBesselIntegrand_one [Monoid H]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂ 1 = ⟪w₁, v₁⟫_ℂ * ⟪w₂, v₂⟫_ℂ := by
  simp [localBesselIntegrand_apply]
/-- Compatibility of `localBesselIntegrand` with restriction of `πG` along `ι : H →* G`. -/
@[simp] theorem localBesselIntegrand_restrict [Monoid H] [Monoid G]
    (ι : H →* G) (πG : G →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂))
    (v₁ w₁ : E₁) (v₂ w₂ : E₂) (h : H) :
    localBesselIntegrand (restrictUnitaryAction ι πG) π₂ v₁ w₁ v₂ w₂ h =
      unitaryMatrixCoeff πG v₁ w₁ (ι h) * unitaryMatrixCoeff π₂ v₂ w₂ h := rfl
/-- Pointwise norm bound `‖localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂ h‖ ≤ ‖v₁‖ * ‖w₁‖ * ‖v₂‖ * ‖w₂‖`
for every `h ∈ H` via Cauchy–Schwarz and isometric invariance. -/
theorem norm_localBesselIntegrand_le [Monoid H]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ w₁ : E₁) (v₂ w₂ : E₂) (h : H) :
    ‖localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂ h‖ ≤ ‖v₁‖ * ‖w₁‖ * ‖v₂‖ * ‖w₂‖ := by
  rw [localBesselIntegrand_apply, norm_mul, mul_assoc (‖v₁‖ * ‖w₁‖) ‖v₂‖ ‖w₂‖]
  exact mul_le_mul (norm_unitaryMatrixCoeff_le π₁ v₁ w₁ h)
    (norm_unitaryMatrixCoeff_le π₂ v₂ w₂ h) (norm_nonneg _)
    (mul_nonneg (norm_nonneg v₁) (norm_nonneg w₁))
/-- Pointwise Hermitian conjugate-inversion identity for `localBesselIntegrand`. -/
theorem star_localBesselIntegrand [Group H]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ w₁ : E₁) (v₂ w₂ : E₂) (h : H) :
    star (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂ h) =
      localBesselIntegrand π₁ π₂ w₁ v₁ w₂ v₂ h⁻¹ := by
  rw [localBesselIntegrand_apply, localBesselIntegrand_apply, star_mul',
    star_unitaryMatrixCoeff, star_unitaryMatrixCoeff]
/-- Right-translation equivariance of `localBesselIntegrand` in `(v₁, v₂)`. -/
theorem localBesselIntegrand_translate_right [Monoid H]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂))
    (h₀ : H) (v₁ w₁ : E₁) (v₂ w₂ : E₂) (h : H) :
    localBesselIntegrand π₁ π₂ (π₁ h₀ v₁) w₁ (π₂ h₀ v₂) w₂ h =
      localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂ (h * h₀) := by
  rw [localBesselIntegrand_apply, localBesselIntegrand_apply,
    unitaryMatrixCoeff_translate_right, unitaryMatrixCoeff_translate_right]
/-- Left-translation equivariance of `localBesselIntegrand` in `(w₁, w₂)`. -/
theorem localBesselIntegrand_translate_left [Group H]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂))
    (h₀ : H) (v₁ w₁ : E₁) (v₂ w₂ : E₂) (h : H) :
    localBesselIntegrand π₁ π₂ v₁ (π₁ h₀ w₁) v₂ (π₂ h₀ w₂) h =
      localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂ (h₀⁻¹ * h) := by
  rw [localBesselIntegrand_apply, localBesselIntegrand_apply,
    unitaryMatrixCoeff_translate_left, unitaryMatrixCoeff_translate_left]
/-- Continuity of `localBesselIntegrand` when both `π₁` and `π₂` are strongly continuous. -/
theorem continuous_localBesselIntegrand [TopologicalSpace H] [Monoid H]
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)}
    (hπ₁ : IsContinuousUnitaryAction π₁) (hπ₂ : IsContinuousUnitaryAction π₂)
    (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    Continuous (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂) :=
  (continuous_unitaryMatrixCoeff hπ₁ v₁ w₁).mul (continuous_unitaryMatrixCoeff hπ₂ v₂ w₂)
/-- Bochner integrability of `localBesselIntegrand` on a finite measure space from a.e. strong
measurability and the uniform Cauchy–Schwarz bound. -/
theorem integrable_localBesselIntegrand_of_aestronglyMeasurable [Monoid H]
    [MeasurableSpace H] (μ : Measure H) [IsFiniteMeasure μ]
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)} {v₁ w₁ : E₁} {v₂ w₂ : E₂}
    (hm : AEStronglyMeasurable (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂) μ) :
    Integrable (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂) μ :=
  Integrable.of_bound hm (‖v₁‖ * ‖w₁‖ * ‖v₂‖ * ‖w₂‖)
    (Filter.Eventually.of_forall (norm_localBesselIntegrand_le π₁ π₂ v₁ w₁ v₂ w₂))
/-- Bochner integrability of `localBesselIntegrand` on any finite Borel measure `μ` when
`π₁` and `π₂` satisfy `IsContinuousUnitaryAction`. -/
theorem integrable_localBesselIntegrand [TopologicalSpace H] [Monoid H]
    [MeasurableSpace H] [OpensMeasurableSpace H] (μ : Measure H) [IsFiniteMeasure μ]
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)}
    (hπ₁ : IsContinuousUnitaryAction π₁) (hπ₂ : IsContinuousUnitaryAction π₂)
    (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    Integrable (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂) μ :=
  integrable_localBesselIntegrand_of_aestronglyMeasurable μ
    (continuous_localBesselIntegrand hπ₁ hπ₂ v₁ w₁ v₂ w₂).aestronglyMeasurable
/-- The local Ichino–Ikeda–Zhang Bessel functional
`α_v(v₁, w₁, v₂, w₂) := ∫ h, ⟪w₁, π₁ h v₁⟫_ℂ * ⟪w₂, π₂ h v₂⟫_ℂ ∂μ`. -/
def localBesselIntegral [Monoid H] [MeasurableSpace H] (μ : Measure H)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ w₁ : E₁) (v₂ w₂ : E₂) : ℂ :=
  ∫ h, localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂ h ∂μ
/-- Definitional unfolding of `localBesselIntegral`. -/
theorem localBesselIntegral_def [Monoid H] [MeasurableSpace H] (μ : Measure H)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂ =
      ∫ h, localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂ h ∂μ := rfl
/-- The diagonal local Bessel integral `α_v(v₁, v₂) := α_v(v₁, v₁, v₂, v₂)`. -/
def localBesselDiag [Monoid H] [MeasurableSpace H] (μ : Measure H)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) (v₂ : E₂) : ℂ :=
  localBesselIntegral μ π₁ π₂ v₁ v₁ v₂ v₂
/-- Definitional unfolding of `localBesselDiag`. -/
theorem localBesselDiag_def [Monoid H] [MeasurableSpace H] (μ : Measure H)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) (v₂ : E₂) :
    localBesselDiag μ π₁ π₂ v₁ v₂ = localBesselIntegral μ π₁ π₂ v₁ v₁ v₂ v₂ := rfl
/-- Vanishing of `localBesselDiag` when `v₁ = 0`. -/
@[simp] theorem localBesselDiag_zero_left [Monoid H] [MeasurableSpace H] (μ : Measure H)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₂ : E₂) :
    localBesselDiag μ π₁ π₂ 0 v₂ = 0 := by
  simp [localBesselDiag_def, localBesselIntegral_def, localBesselIntegrand_apply,
    unitaryMatrixCoeff_apply]
/-- Vanishing of `localBesselDiag` when `v₂ = 0`. -/
@[simp] theorem localBesselDiag_zero_right [Monoid H] [MeasurableSpace H] (μ : Measure H)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) :
    localBesselDiag μ π₁ π₂ v₁ 0 = 0 := by
  simp [localBesselDiag_def, localBesselIntegral_def, localBesselIntegrand_apply,
    unitaryMatrixCoeff_apply]
/-- Norm bound `‖localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂‖ ≤ μ.real Set.univ * (‖v₁‖*‖w₁‖*‖v₂‖*‖w₂‖)`
on any finite measure `μ`. -/
theorem norm_localBesselIntegral_le [Monoid H] [MeasurableSpace H]
    (μ : Measure H) [IsFiniteMeasure μ]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    ‖localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂‖ ≤
      μ.real Set.univ * (‖v₁‖ * ‖w₁‖ * ‖v₂‖ * ‖w₂‖) := by
  rw [localBesselIntegral_def, mul_comm (μ.real Set.univ)]
  exact norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall (norm_localBesselIntegrand_le π₁ π₂ v₁ w₁ v₂ w₂))
/-- Probability-measure norm bound for `localBesselIntegral`. -/
theorem norm_localBesselIntegral_le_of_prob [Monoid H] [MeasurableSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    ‖localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂‖ ≤ ‖v₁‖ * ‖w₁‖ * ‖v₂‖ * ‖w₂‖ := by
  simpa using norm_localBesselIntegral_le μ π₁ π₂ v₁ w₁ v₂ w₂
/-- Diagonal norm bound `‖localBesselDiag μ π₁ π₂ v₁ v₂‖ ≤ ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2` on a probability
measure `μ`. -/
theorem norm_localBesselDiag_le_of_prob [Monoid H] [MeasurableSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) (v₂ : E₂) :
    ‖localBesselDiag μ π₁ π₂ v₁ v₂‖ ≤ ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 := by
  calc
    ‖localBesselDiag μ π₁ π₂ v₁ v₂‖ ≤ ‖v₁‖ * ‖v₁‖ * ‖v₂‖ * ‖v₂‖ :=
      norm_localBesselIntegral_le_of_prob μ π₁ π₂ v₁ v₁ v₂ v₂
    _ = ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 := by ring
/-- Complex scalar linearity of `localBesselIntegral` in `v₁`. -/
theorem localBesselIntegral_smul_v1 [Monoid H] [MeasurableSpace H] (μ : Measure H)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (c : ℂ) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    localBesselIntegral μ π₁ π₂ (c • v₁) w₁ v₂ w₂ =
      c * localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂ := by
  simp_rw [localBesselIntegral_def, localBesselIntegrand_apply, unitaryMatrixCoeff_smul_left,
    mul_assoc, integral_const_mul]
/-- Conjugate-linearity of `localBesselIntegral` in `w₁`. -/
theorem localBesselIntegral_smul_w1 [Monoid H] [MeasurableSpace H] (μ : Measure H)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (c : ℂ) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    localBesselIntegral μ π₁ π₂ v₁ (c • w₁) v₂ w₂ =
      star c * localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂ := by
  simp_rw [localBesselIntegral_def, localBesselIntegrand_apply, unitaryMatrixCoeff_smul_right,
    mul_assoc, integral_const_mul]
/-- Complex scalar linearity of `localBesselIntegral` in `v₂`. -/
theorem localBesselIntegral_smul_v2 [Monoid H] [MeasurableSpace H] (μ : Measure H)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (c : ℂ) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    localBesselIntegral μ π₁ π₂ v₁ w₁ (c • v₂) w₂ =
      c * localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂ := by
  simp_rw [localBesselIntegral_def, localBesselIntegrand_apply, unitaryMatrixCoeff_smul_left,
    mul_left_comm _ c _, integral_const_mul]
/-- Conjugate-linearity of `localBesselIntegral` in `w₂`. -/
theorem localBesselIntegral_smul_w2 [Monoid H] [MeasurableSpace H] (μ : Measure H)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (c : ℂ) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ (c • w₂) =
      star c * localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂ := by
  simp_rw [localBesselIntegral_def, localBesselIntegrand_apply, unitaryMatrixCoeff_smul_right,
    mul_left_comm _ (star c) _, integral_const_mul]
/-- Additivity of `localBesselIntegral` in `v₁` under Bochner integrability of the summands
(covering both compact and tempered non-compact local integrals). -/
theorem localBesselIntegral_add_v1 [Monoid H] [MeasurableSpace H] (μ : Measure H)
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)} {v₁ v₁' w₁ : E₁} {v₂ w₂ : E₂}
    (hint : Integrable (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂) μ)
    (hint' : Integrable (localBesselIntegrand π₁ π₂ v₁' w₁ v₂ w₂) μ) :
    localBesselIntegral μ π₁ π₂ (v₁ + v₁') w₁ v₂ w₂ =
      localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂ + localBesselIntegral μ π₁ π₂ v₁' w₁ v₂ w₂ := by
  simp_rw [localBesselIntegral_def, localBesselIntegrand_apply, unitaryMatrixCoeff_add_left,
    add_mul]
  exact integral_add hint hint'
/-- Additivity of `localBesselIntegral` in `w₁` under Bochner integrability of the summands. -/
theorem localBesselIntegral_add_w1 [Monoid H] [MeasurableSpace H] (μ : Measure H)
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)} {v₁ w₁ w₁' : E₁} {v₂ w₂ : E₂}
    (hint : Integrable (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂) μ)
    (hint' : Integrable (localBesselIntegrand π₁ π₂ v₁ w₁' v₂ w₂) μ) :
    localBesselIntegral μ π₁ π₂ v₁ (w₁ + w₁') v₂ w₂ =
      localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂ + localBesselIntegral μ π₁ π₂ v₁ w₁' v₂ w₂ := by
  simp_rw [localBesselIntegral_def, localBesselIntegrand_apply, unitaryMatrixCoeff_add_right,
    add_mul]
  exact integral_add hint hint'
/-- Additivity of `localBesselIntegral` in `v₂` under Bochner integrability of the summands. -/
theorem localBesselIntegral_add_v2 [Monoid H] [MeasurableSpace H] (μ : Measure H)
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)} {v₁ w₁ : E₁} {v₂ v₂' w₂ : E₂}
    (hint : Integrable (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂) μ)
    (hint' : Integrable (localBesselIntegrand π₁ π₂ v₁ w₁ v₂' w₂) μ) :
    localBesselIntegral μ π₁ π₂ v₁ w₁ (v₂ + v₂') w₂ =
      localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂ + localBesselIntegral μ π₁ π₂ v₁ w₁ v₂' w₂ := by
  simp_rw [localBesselIntegral_def, localBesselIntegrand_apply, unitaryMatrixCoeff_add_left,
    mul_add]
  exact integral_add hint hint'
/-- Additivity of `localBesselIntegral` in `w₂` under Bochner integrability of the summands. -/
theorem localBesselIntegral_add_w2 [Monoid H] [MeasurableSpace H] (μ : Measure H)
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)} {v₁ w₁ : E₁} {v₂ w₂ w₂' : E₂}
    (hint : Integrable (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂) μ)
    (hint' : Integrable (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂') μ) :
    localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ (w₂ + w₂') =
      localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂ + localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂' := by
  simp_rw [localBesselIntegral_def, localBesselIntegrand_apply, unitaryMatrixCoeff_add_right,
    mul_add]
  exact integral_add hint hint'
/-- Hermitian conjugate symmetry of `localBesselIntegral` under inversion-invariant measure `μ`:
`star (localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂) = localBesselIntegral μ π₁ π₂ w₁ v₁ w₂ v₂`. -/
theorem star_localBesselIntegral [Group H] [MeasurableSpace H] [MeasurableInv H]
    (μ : Measure H) [μ.IsInvInvariant]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    star (localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂) =
      localBesselIntegral μ π₁ π₂ w₁ v₁ w₂ v₂ := by
  rw [localBesselIntegral_def, localBesselIntegral_def, RCLike.star_def, ← integral_conj]
  have hcongr :
      (fun h : H ↦ (starRingEnd ℂ) (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂ h)) =
        fun h : H ↦ localBesselIntegrand π₁ π₂ w₁ v₁ w₂ v₂ h⁻¹ := by
    funext h
    rw [← RCLike.star_def, star_localBesselIntegrand]
  rw [hcongr, integral_inv_eq_self]
/-- Self-conjugacy of `localBesselDiag` under an inversion-invariant measure `μ`. -/
theorem star_localBesselDiag [Group H] [MeasurableSpace H] [MeasurableInv H]
    (μ : Measure H) [μ.IsInvInvariant]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) (v₂ : E₂) :
    star (localBesselDiag μ π₁ π₂ v₁ v₂) = localBesselDiag μ π₁ π₂ v₁ v₂ :=
  star_localBesselIntegral μ π₁ π₂ v₁ v₁ v₂ v₂
/-- Vanishing of the imaginary part of `localBesselDiag` under inversion-invariant measure `μ`. -/
theorem im_localBesselDiag [Group H] [MeasurableSpace H] [MeasurableInv H]
    (μ : Measure H) [μ.IsInvInvariant]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) (v₂ : E₂) :
    (localBesselDiag μ π₁ π₂ v₁ v₂).im = 0 := by
  have hstar : (star (localBesselDiag μ π₁ π₂ v₁ v₂)).im =
      (localBesselDiag μ π₁ π₂ v₁ v₂).im :=
    congrArg Complex.im (star_localBesselDiag μ π₁ π₂ v₁ v₂)
  rw [Complex.star_def, Complex.conj_im] at hstar
  linarith
/-- Real-cast reconstruction `((localBesselDiag μ π₁ π₂ v₁ v₂).re : ℂ) = localBesselDiag ...`
under inversion-invariant measure `μ`. -/
theorem ofReal_re_localBesselDiag [Group H] [MeasurableSpace H] [MeasurableInv H]
    (μ : Measure H) [μ.IsInvInvariant]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) (v₂ : E₂) :
    Complex.ofReal (localBesselDiag μ π₁ π₂ v₁ v₂).re = localBesselDiag μ π₁ π₂ v₁ v₂ := by
  apply Complex.ext
  · simp
  · simp [im_localBesselDiag μ π₁ π₂ v₁ v₂]
/-- Quadratic norm scaling of `localBesselDiag` under scalar multiplication `(c₁ • v₁, c₂ • v₂)`. -/
theorem localBesselDiag_smul [Monoid H] [MeasurableSpace H] (μ : Measure H)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (c₁ c₂ : ℂ) (v₁ : E₁) (v₂ : E₂) :
    localBesselDiag μ π₁ π₂ (c₁ • v₁) (c₂ • v₂) =
      Complex.ofReal (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2) * localBesselDiag μ π₁ π₂ v₁ v₂ := by
  rw [localBesselDiag_def, localBesselDiag_def, localBesselIntegral_smul_v1,
    localBesselIntegral_smul_w1, localBesselIntegral_smul_v2, localBesselIntegral_smul_w2]
  have hc₁ : c₁ * star c₁ = Complex.ofReal (‖c₁‖ ^ 2) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc₂ : c₂ * star c₂ = Complex.ofReal (‖c₂‖ ^ 2) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    c₁ * (star c₁ * (c₂ * (star c₂ * localBesselIntegral μ π₁ π₂ v₁ v₁ v₂ v₂))) =
        (c₁ * star c₁) * (c₂ * star c₂) * localBesselIntegral μ π₁ π₂ v₁ v₁ v₂ v₂ := by ring
    _ = Complex.ofReal (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2) * localBesselIntegral μ π₁ π₂ v₁ v₁ v₂ v₂ := by
      rw [hc₁, hc₂, Complex.ofReal_mul]
/-- Real-part quadratic scaling of `localBesselDiag` under `(c₁ • v₁, c₂ • v₂)`. -/
theorem re_localBesselDiag_smul [Monoid H] [MeasurableSpace H] (μ : Measure H)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (c₁ c₂ : ℂ) (v₁ : E₁) (v₂ : E₂) :
    (localBesselDiag μ π₁ π₂ (c₁ • v₁) (c₂ • v₂)).re =
      (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2) * (localBesselDiag μ π₁ π₂ v₁ v₂).re := by
  rw [localBesselDiag_smul, Complex.re_ofReal_mul]

end LocalBesselFunctional

/-! ### 3. Two-sided $H$-translation invariance and unconditional diagonal positivity -/

section InvarianceAndPositivity

variable {H E₁ E₂ ι₁ ι₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
/-- Right-Haar translation invariance of `localBesselIntegral`: replacing `(v₁, v₂)` by
`(π₁ h₀ v₁, π₂ h₀ v₂)` leaves `localBesselIntegral` identically invariant. -/
theorem localBesselIntegral_translate_right [Group H] [MeasurableSpace H] [MeasurableMul H]
    (μ : Measure H) [μ.IsMulRightInvariant]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (h₀ : H) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    localBesselIntegral μ π₁ π₂ (π₁ h₀ v₁) w₁ (π₂ h₀ v₂) w₂ =
      localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂ := by
  rw [localBesselIntegral_def, localBesselIntegral_def]
  simp_rw [localBesselIntegrand_translate_right]
  exact integral_mul_right_eq_self (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂) h₀
/-- Left-Haar translation invariance of `localBesselIntegral`: replacing `(w₁, w₂)` by
`(π₁ h₀ w₁, π₂ h₀ w₂)` leaves `localBesselIntegral` identically invariant. -/
theorem localBesselIntegral_translate_left [Group H] [MeasurableSpace H] [MeasurableMul H]
    (μ : Measure H) [μ.IsMulLeftInvariant]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (h₀ : H) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    localBesselIntegral μ π₁ π₂ v₁ (π₁ h₀ w₁) v₂ (π₂ h₀ w₂) =
      localBesselIntegral μ π₁ π₂ v₁ w₁ v₂ w₂ := by
  rw [localBesselIntegral_def, localBesselIntegral_def]
  simp_rw [localBesselIntegrand_translate_left]
  exact integral_mul_left_eq_self (localBesselIntegrand π₁ π₂ v₁ w₁ v₂ w₂) h₀⁻¹
/-- Diagonal `H`-invariance of `localBesselDiag` under bi-invariant measure `μ`. -/
theorem localBesselDiag_translate [Group H] [MeasurableSpace H] [MeasurableMul H]
    (μ : Measure H) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (h₀ : H) (v₁ : E₁) (v₂ : E₂) :
    localBesselDiag μ π₁ π₂ (π₁ h₀ v₁) (π₂ h₀ v₂) = localBesselDiag μ π₁ π₂ v₁ v₂ := by
  rw [localBesselDiag_def, localBesselIntegral_translate_right,
    localBesselIntegral_translate_left, ← localBesselDiag_def]
/-- Exact evaluation of `localBesselDiag` on `H`-fixed vectors `(v₁, v₂)`. -/
theorem localBesselDiag_of_fixed [Monoid H] [MeasurableSpace H] (μ : Measure H)
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)} {v₁ : E₁} {v₂ : E₂}
    (hv₁ : ∀ h : H, π₁ h v₁ = v₁) (hv₂ : ∀ h : H, π₂ h v₂ = v₂) :
    localBesselDiag μ π₁ π₂ v₁ v₂ =
      Complex.ofReal (μ.real Set.univ) * Complex.ofReal (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2) := by
  rw [localBesselDiag_def, localBesselIntegral_def]
  have hconst : localBesselIntegrand π₁ π₂ v₁ v₁ v₂ v₂ =
      fun _ : H ↦ Complex.ofReal (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2) := by
    funext h
    rw [localBesselIntegrand_apply, unitaryMatrixCoeff_apply, unitaryMatrixCoeff_apply,
      hv₁ h, hv₂ h, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Complex.ofReal_mul]
    push_cast
    rfl
  rw [hconst, integral_const, Complex.real_smul]
private lemma integrable_finset_sum_complex {α κ : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset κ) {f : κ → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    have hj : Integrable (f j) μ := hf j (Finset.mem_insert_self j t)
    have ht : Integrable (fun a ↦ ∑ i ∈ t, f i a) μ :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun a ↦ ∑ i ∈ insert j t, f i a) = fun a ↦ f j a + ∑ i ∈ t, f i a :=
      funext fun _ ↦ Finset.sum_insert hjt
    rw [hfun]
    exact hj.add ht
private lemma integral_finset_sum_complex {α κ : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset κ) {f : κ → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    have hj : Integrable (f j) μ := hf j (Finset.mem_insert_self j t)
    have ht : Integrable (fun a ↦ ∑ i ∈ t, f i a) μ :=
      integrable_finset_sum_complex μ t (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hjt]
    rw [integral_add hj ht, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
private lemma localBesselIntegrand_inv_mul_eq_sum [Group H] [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ E₁) (b₂ : OrthonormalBasis ι₂ ℂ E₂)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) (v₂ : E₂) (x y : H) :
    localBesselIntegrand π₁ π₂ v₁ v₁ v₂ v₂ (x⁻¹ * y) =
      ∑ p : ι₁ × ι₂,
        (starRingEnd ℂ) (localBesselIntegrand π₁ π₂ v₁ (b₁ p.1) v₂ (b₂ p.2) x) *
          localBesselIntegrand π₁ π₂ v₁ (b₁ p.1) v₂ (b₂ p.2) y := by
  have hexp₁ : unitaryMatrixCoeff π₁ v₁ v₁ (x⁻¹ * y) =
      ∑ i : ι₁, (starRingEnd ℂ) (unitaryMatrixCoeff π₁ v₁ (b₁ i) x) *
        unitaryMatrixCoeff π₁ v₁ (b₁ i) y := by
    rw [← unitaryMatrixCoeff_translate_left, unitaryMatrixCoeff_apply,
      ← b₁.sum_inner_mul_inner (π₁ x v₁) (π₁ y v₁)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [unitaryMatrixCoeff_apply, unitaryMatrixCoeff_apply, inner_conj_symm]
  have hexp₂ : unitaryMatrixCoeff π₂ v₂ v₂ (x⁻¹ * y) =
      ∑ j : ι₂, (starRingEnd ℂ) (unitaryMatrixCoeff π₂ v₂ (b₂ j) x) *
        unitaryMatrixCoeff π₂ v₂ (b₂ j) y := by
    rw [← unitaryMatrixCoeff_translate_left, unitaryMatrixCoeff_apply,
      ← b₂.sum_inner_mul_inner (π₂ x v₂) (π₂ y v₂)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [unitaryMatrixCoeff_apply, unitaryMatrixCoeff_apply, inner_conj_symm]
  rw [localBesselIntegrand_apply, hexp₁, hexp₂, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [localBesselIntegrand_apply, localBesselIntegrand_apply, map_mul]
  ring
/-- Double-Haar sum-of-squares formula via `h = x⁻¹ * y` across finite orthonormal bases
`b₁` of `E₁` and `b₂` of `E₂`. -/
theorem measureReal_univ_mul_localBesselDiag_eq_sum_norm_sq
    [Group H] [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H] [MeasurableMul H]
    (μ : Measure H) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ E₁) (b₂ : OrthonormalBasis ι₂ ℂ E₂)
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)}
    (hπ₁ : IsContinuousUnitaryAction π₁) (hπ₂ : IsContinuousUnitaryAction π₂) (v₁ : E₁) (v₂ : E₂) :
    Complex.ofReal (μ.real Set.univ) * localBesselDiag μ π₁ π₂ v₁ v₂ =
      ∑ i : ι₁, ∑ j : ι₂,
        Complex.ofReal (‖localBesselIntegral μ π₁ π₂ v₁ (b₁ i) v₂ (b₂ j)‖ ^ 2) := by
  let c : ι₁ × ι₂ → H → ℂ := fun p h ↦ localBesselIntegrand π₁ π₂ v₁ (b₁ p.1) v₂ (b₂ p.2) h
  let I : ι₁ × ι₂ → ℂ := fun p ↦ ∫ y, c p y ∂μ
  have hc_int : ∀ p : ι₁ × ι₂, Integrable (c p) μ :=
    fun p ↦ integrable_localBesselIntegrand μ hπ₁ hπ₂ v₁ (b₁ p.1) v₂ (b₂ p.2)
  have hc_conj_int : ∀ p : ι₁ × ι₂, Integrable (fun x ↦ (starRingEnd ℂ) (c p x) * I p) μ :=
    fun p ↦ (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hc_int p)).mul_const (I p)
  have hinner : ∀ x : H,
      localBesselDiag μ π₁ π₂ v₁ v₂ = ∑ p : ι₁ × ι₂, (starRingEnd ℂ) (c p x) * I p := by
    intro x
    have hshift : localBesselDiag μ π₁ π₂ v₁ v₂ =
        ∫ y, localBesselIntegrand π₁ π₂ v₁ v₁ v₂ v₂ (x⁻¹ * y) ∂μ := by
      rw [localBesselDiag_def, localBesselIntegral_def,
        ← integral_mul_left_eq_self (localBesselIntegrand π₁ π₂ v₁ v₁ v₂ v₂) x⁻¹]
    rw [hshift]
    simp_rw [localBesselIntegrand_inv_mul_eq_sum b₁ b₂ π₁ π₂ v₁ v₂ x]
    rw [integral_finset_sum_complex μ Finset.univ
      (fun p _ ↦ (hc_int p).const_mul ((starRingEnd ℂ) (c p x)))]
    exact Finset.sum_congr rfl fun p _ ↦ integral_const_mul ((starRingEnd ℂ) (c p x)) (c p)
  have hlhs : ∫ x : H, localBesselDiag μ π₁ π₂ v₁ v₂ ∂μ =
      Complex.ofReal (μ.real Set.univ) * localBesselDiag μ π₁ π₂ v₁ v₂ := by
    rw [integral_const, Complex.real_smul]
  rw [← hlhs, integral_congr_ae (Filter.Eventually.of_forall hinner),
    integral_finset_sum_complex μ Finset.univ (fun p _ ↦ hc_conj_int p), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change ∫ x : H, (starRingEnd ℂ) (c (i, j) x) * I (i, j) ∂μ = Complex.ofReal (‖I (i, j)‖ ^ 2)
  rw [integral_mul_const, integral_conj, Complex.conj_mul']
  change (Complex.ofReal ‖I (i, j)‖) ^ 2 = Complex.ofReal (‖I (i, j)‖ ^ 2)
  rw [← Complex.ofReal_pow]
/-- Probability-Haar Plancherel expansion of `localBesselDiag` as a finite sum of squared moduli. -/
theorem localBesselDiag_eq_sum_norm_sq
    [Group H] [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H] [MeasurableMul H]
    (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ E₁) (b₂ : OrthonormalBasis ι₂ ℂ E₂)
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)}
    (hπ₁ : IsContinuousUnitaryAction π₁) (hπ₂ : IsContinuousUnitaryAction π₂) (v₁ : E₁) (v₂ : E₂) :
    localBesselDiag μ π₁ π₂ v₁ v₂ =
      ∑ i : ι₁, ∑ j : ι₂,
        Complex.ofReal (‖localBesselIntegral μ π₁ π₂ v₁ (b₁ i) v₂ (b₂ j)‖ ^ 2) := by
  simpa using measureReal_univ_mul_localBesselDiag_eq_sum_norm_sq μ b₁ b₂ hπ₁ hπ₂ v₁ v₂
/-- Unconditional nonnegativity of `(localBesselDiag μ π₁ π₂ v₁ v₂).re` given finite orthonormal
bases `b₁` of `E₁` and `b₂` of `E₂`. -/
theorem re_localBesselDiag_nonneg_of_orthonormalBasis
    [Group H] [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H] [MeasurableMul H]
    (μ : Measure H) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ E₁) (b₂ : OrthonormalBasis ι₂ ℂ E₂)
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)}
    (hπ₁ : IsContinuousUnitaryAction π₁) (hπ₂ : IsContinuousUnitaryAction π₂) (v₁ : E₁) (v₂ : E₂) :
    0 ≤ (localBesselDiag μ π₁ π₂ v₁ v₂).re := by
  by_cases hμ : μ.real Set.univ = 0
  · have hzero : μ = 0 := Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (μ := μ)).mp hμ)
    simp [hzero, localBesselDiag_def, localBesselIntegral_def]
  · have hμ_pos : 0 < μ.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hμ)
    have hmul_re : μ.real Set.univ * (localBesselDiag μ π₁ π₂ v₁ v₂).re =
        ∑ i : ι₁, ∑ j : ι₂, ‖localBesselIntegral μ π₁ π₂ v₁ (b₁ i) v₂ (b₂ j)‖ ^ 2 := by
      have h := congrArg Complex.re
        (measureReal_univ_mul_localBesselDiag_eq_sum_norm_sq μ b₁ b₂ hπ₁ hπ₂ v₁ v₂)
      rw [Complex.re_ofReal_mul, Complex.re_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re _
    have hsum_nonneg :
        0 ≤ ∑ i : ι₁, ∑ j : ι₂, ‖localBesselIntegral μ π₁ π₂ v₁ (b₁ i) v₂ (b₂ j)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    exact nonneg_of_mul_nonneg_right (hmul_re.symm ▸ hsum_nonneg) hμ_pos
/-- Unconditional nonnegativity `0 ≤ (localBesselDiag μ π₁ π₂ v₁ v₂).re` on all
finite-dimensional complex inner product spaces `E₁` and `E₂`. -/
theorem re_localBesselDiag_nonneg
    [Group H] [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H] [MeasurableMul H]
    (μ : Measure H) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [FiniteDimensional ℂ E₁] [FiniteDimensional ℂ E₂]
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)}
    (hπ₁ : IsContinuousUnitaryAction π₁) (hπ₂ : IsContinuousUnitaryAction π₂) (v₁ : E₁) (v₂ : E₂) :
    0 ≤ (localBesselDiag μ π₁ π₂ v₁ v₂).re :=
  re_localBesselDiag_nonneg_of_orthonormalBasis μ
    (stdOrthonormalBasis ℂ E₁) (stdOrthonormalBasis ℂ E₂) hπ₁ hπ₂ v₁ v₂

end InvarianceAndPositivity

/-! ### 4. Normalized spherical local functional $\alpha_v^\sharp$ and unramified identity -/

section NormalizedSpherical

variable {H E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
/-- Spherical normalization predicate for nonzero vectors `(v₁, v₂)` with local $L$-factor ratio
`localLFactor`: `localLFactor ≠ 0`, `v₁ ≠ 0`, `v₂ ≠ 0`, and
`(localBesselDiag μ π₁ π₂ v₁ v₂).re = localLFactor * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2)`. -/
def IsSphericalNormalized [Monoid H] [MeasurableSpace H] (μ : Measure H) (localLFactor : ℝ)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) (v₂ : E₂) : Prop :=
  localLFactor ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
    (localBesselDiag μ π₁ π₂ v₁ v₂).re = localLFactor * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2)
/-- Definitional characterization of `IsSphericalNormalized`. -/
theorem isSphericalNormalized_iff [Monoid H] [MeasurableSpace H] (μ : Measure H) (localLFactor : ℝ)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) (v₂ : E₂) :
    IsSphericalNormalized μ localLFactor π₁ π₂ v₁ v₂ ↔
      localLFactor ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
        (localBesselDiag μ π₁ π₂ v₁ v₂).re = localLFactor * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2) := Iff.rfl
/-- Any pair of nonzero `H`-fixed vectors on a probability measure `μ` satisfies
`IsSphericalNormalized` with `localLFactor = 1`. -/
theorem isSphericalNormalized_of_fixed_prob [Monoid H] [MeasurableSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ] {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)}
    {v₁ : E₁} {v₂ : E₂} (hv₁_ne : v₁ ≠ 0) (hv₂_ne : v₂ ≠ 0)
    (hv₁ : ∀ h : H, π₁ h v₁ = v₁) (hv₂ : ∀ h : H, π₂ h v₂ = v₂) :
    IsSphericalNormalized μ 1 π₁ π₂ v₁ v₂ := by
  refine ⟨one_ne_zero, hv₁_ne, hv₂_ne, ?_⟩
  rw [localBesselDiag_of_fixed μ hv₁ hv₂, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp
/-- `IsSphericalNormalized` is preserved under nonzero rescaling `(c₁ • v₁, c₂ • v₂)`. -/
theorem isSphericalNormalized_smul [Monoid H] [MeasurableSpace H] {μ : Measure H} {localLFactor : ℝ}
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)} {v₁ : E₁} {v₂ : E₂}
    (hsph : IsSphericalNormalized μ localLFactor π₁ π₂ v₁ v₂)
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    IsSphericalNormalized μ localLFactor π₁ π₂ (c₁ • v₁) (c₂ • v₂) := by
  rcases hsph with ⟨hL, hv₁, hv₂, heq⟩
  refine ⟨hL, smul_ne_zero hc₁ hv₁, smul_ne_zero hc₂ hv₂, ?_⟩
  rw [re_localBesselDiag_smul, heq, norm_smul, norm_smul]
  ring
/-- `IsSphericalNormalized` is preserved under diagonal `H`-shifts on a bi-invariant measure. -/
theorem isSphericalNormalized_translate [Group H] [MeasurableSpace H] [MeasurableMul H]
    (μ : Measure H) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {localLFactor : ℝ}
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)} {v₁ : E₁} {v₂ : E₂}
    (hsph : IsSphericalNormalized μ localLFactor π₁ π₂ v₁ v₂) (h₀ : H) :
    IsSphericalNormalized μ localLFactor π₁ π₂ (π₁ h₀ v₁) (π₂ h₀ v₂) := by
  rcases hsph with ⟨hL, hv₁, hv₂, heq⟩
  have hπ₁_ne : π₁ h₀ v₁ ≠ 0 := fun hzero ↦ hv₁ ((π₁ h₀).injective (by simpa using hzero))
  have hπ₂_ne : π₂ h₀ v₂ ≠ 0 := fun hzero ↦ hv₂ ((π₂ h₀).injective (by simpa using hzero))
  refine ⟨hL, hπ₁_ne, hπ₂_ne, ?_⟩
  rw [localBesselDiag_translate, (π₁ h₀).norm_map, (π₂ h₀).norm_map, heq]
/-- Normalized Ichino–Ikeda–Zhang spherical local functional
`α_v^♯(v₁, v₂) := (localBesselDiag μ π₁ π₂ v₁ v₂).re / (localLFactor * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2))`. -/
def normalizedLocalBessel [Monoid H] [MeasurableSpace H] (μ : Measure H) (localLFactor : ℝ)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) (v₂ : E₂) : ℝ :=
  (localBesselDiag μ π₁ π₂ v₁ v₂).re / (localLFactor * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2))
/-- Definitional unfolding of `normalizedLocalBessel`. -/
theorem normalizedLocalBessel_def [Monoid H] [MeasurableSpace H] (μ : Measure H) (localLFactor : ℝ)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) (v₂ : E₂) :
    normalizedLocalBessel μ localLFactor π₁ π₂ v₁ v₂ =
      (localBesselDiag μ π₁ π₂ v₁ v₂).re / (localLFactor * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2)) := rfl
/-- Vanishing of `normalizedLocalBessel` when `v₁ = 0`. -/
@[simp] theorem normalizedLocalBessel_zero_left [Monoid H] [MeasurableSpace H]
    (μ : Measure H) (localLFactor : ℝ)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₂ : E₂) :
    normalizedLocalBessel μ localLFactor π₁ π₂ 0 v₂ = 0 := by simp [normalizedLocalBessel_def]
/-- Vanishing of `normalizedLocalBessel` when `v₂ = 0`. -/
@[simp] theorem normalizedLocalBessel_zero_right [Monoid H] [MeasurableSpace H]
    (μ : Measure H) (localLFactor : ℝ)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (v₁ : E₁) :
    normalizedLocalBessel μ localLFactor π₁ π₂ v₁ 0 = 0 := by simp [normalizedLocalBessel_def]
/-- Homogeneity of degree zero of `normalizedLocalBessel` under nonzero scalar rescaling
`(c₁ • v₁, c₂ • v₂)`. -/
theorem normalizedLocalBessel_smul [Monoid H] [MeasurableSpace H] (μ : Measure H) (localLFactor : ℝ)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂))
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (v₁ : E₁) (v₂ : E₂) :
    normalizedLocalBessel μ localLFactor π₁ π₂ (c₁ • v₁) (c₂ • v₂) =
      normalizedLocalBessel μ localLFactor π₁ π₂ v₁ v₂ := by
  rw [normalizedLocalBessel_def, normalizedLocalBessel_def, re_localBesselDiag_smul,
    norm_smul, norm_smul]
  have hscale_ne : ‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc₁))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc₂))
  have hden : localLFactor * ((‖c₁‖ * ‖v₁‖) ^ 2 * (‖c₂‖ * ‖v₂‖) ^ 2) =
      (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2) * (localLFactor * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2)) := by ring
  rw [hden, mul_div_mul_left _ _ hscale_ne]
/-- Diagonal `H`-translation invariance of `normalizedLocalBessel` on a bi-invariant measure `μ`. -/
theorem normalizedLocalBessel_translate [Group H] [MeasurableSpace H] [MeasurableMul H]
    (μ : Measure H) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (localLFactor : ℝ)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) (h₀ : H) (v₁ : E₁) (v₂ : E₂) :
    normalizedLocalBessel μ localLFactor π₁ π₂ (π₁ h₀ v₁) (π₂ h₀ v₂) =
      normalizedLocalBessel μ localLFactor π₁ π₂ v₁ v₂ := by
  rw [normalizedLocalBessel_def, normalizedLocalBessel_def, localBesselDiag_translate,
    (π₁ h₀).norm_map, (π₂ h₀).norm_map]
/-- Nonnegativity of `normalizedLocalBessel` on finite-dimensional complex inner product spaces
whenever `0 < localLFactor`. -/
theorem normalizedLocalBessel_nonneg
    [Group H] [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H] [MeasurableMul H]
    (μ : Measure H) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [FiniteDimensional ℂ E₁] [FiniteDimensional ℂ E₂] (localLFactor : ℝ) (hL : 0 < localLFactor)
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)}
    (hπ₁ : IsContinuousUnitaryAction π₁) (hπ₂ : IsContinuousUnitaryAction π₂) (v₁ : E₁) (v₂ : E₂) :
    0 ≤ normalizedLocalBessel μ localLFactor π₁ π₂ v₁ v₂ := by
  rw [normalizedLocalBessel_def]
  exact div_nonneg (re_localBesselDiag_nonneg μ hπ₁ hπ₂ v₁ v₂)
    (mul_nonneg hL.le (mul_nonneg (sq_nonneg ‖v₁‖) (sq_nonneg ‖v₂‖)))
/-- Upper bound `normalizedLocalBessel μ localLFactor π₁ π₂ v₁ v₂ ≤ localLFactor⁻¹` on a
probability measure when `0 < localLFactor`, `v₁ ≠ 0`, and `v₂ ≠ 0`. -/
theorem normalizedLocalBessel_le_of_prob [Monoid H] [MeasurableSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ] (localLFactor : ℝ) (hL : 0 < localLFactor)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂))
    {v₁ : E₁} {v₂ : E₂} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    normalizedLocalBessel μ localLFactor π₁ π₂ v₁ v₂ ≤ localLFactor⁻¹ := by
  have hden_pos : 0 < localLFactor * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2) :=
    mul_pos hL (mul_pos (pow_pos (norm_pos_iff.mpr hv₁) 2) (pow_pos (norm_pos_iff.mpr hv₂) 2))
  have hre_le : (localBesselDiag μ π₁ π₂ v₁ v₂).re ≤ ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 :=
    (Complex.re_le_norm _).trans (norm_localBesselDiag_le_of_prob μ π₁ π₂ v₁ v₂)
  rw [normalizedLocalBessel_def, div_le_iff₀ hden_pos, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  exact hre_le
/-- **Unramified Spherical Identity**: when `localLFactor ≠ 0`, `v₁ ≠ 0`, `v₂ ≠ 0`, and
`(localBesselDiag μ π₁ π₂ v₁ v₂).re = localLFactor * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2)`, the normalized
local Bessel functional equals `1`. -/
theorem normalizedLocalBessel_eq_one_of_unramified [Monoid H] [MeasurableSpace H]
    (μ : Measure H) (localLFactor : ℝ)
    (π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)) (π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)) {v₁ : E₁} {v₂ : E₂}
    (hL : localLFactor ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hunram : (localBesselDiag μ π₁ π₂ v₁ v₂).re = localLFactor * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2)) :
    normalizedLocalBessel μ localLFactor π₁ π₂ v₁ v₂ = 1 := by
  have hden_ne : localLFactor * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2) ≠ 0 :=
    mul_ne_zero hL (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₁))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₂)))
  rw [normalizedLocalBessel_def, hunram, div_self hden_ne]
/-- Unramified spherical identity extracted directly from `IsSphericalNormalized`. -/
theorem normalizedLocalBessel_eq_one_of_isSphericalNormalized [Monoid H] [MeasurableSpace H]
    {μ : Measure H} {localLFactor : ℝ}
    {π₁ : H →* (E₁ →ₗᵢ[ℂ] E₁)} {π₂ : H →* (E₂ →ₗᵢ[ℂ] E₂)} {v₁ : E₁} {v₂ : E₂}
    (hsph : IsSphericalNormalized μ localLFactor π₁ π₂ v₁ v₂) :
    normalizedLocalBessel μ localLFactor π₁ π₂ v₁ v₂ = 1 :=
  normalizedLocalBessel_eq_one_of_unramified μ localLFactor π₁ π₂
    hsph.1 hsph.2.1 hsph.2.2.1 hsph.2.2.2

end NormalizedSpherical

/-! ### 5. Compact unitary Haar witnesses and character-mismatch vanishing counterexamples -/

section UnitaryWitnesses

/-- Trivial unitary action `h ↦ 1` of any monoid `H` on a complex inner product space `E`. -/
def localBesselTrivAction (H E : Type*) [Monoid H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] : H →* (E →ₗᵢ[ℂ] E) where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (one_mul 1).symm
/-- Pointwise evaluation of `localBesselTrivAction`. -/
@[simp] theorem localBesselTrivAction_apply {H E : Type*} [Monoid H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (h : H) (v : E) :
    localBesselTrivAction H E h v = v := rfl
/-- Unconditional strong continuity of `localBesselTrivAction`. -/
theorem isContinuousUnitaryAction_triv (H E : Type*) [TopologicalSpace H] [Monoid H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    IsContinuousUnitaryAction (localBesselTrivAction H E) := fun _ ↦ continuous_const
private lemma star_mul_u1_entry (u : Matrix.unitaryGroup (Fin 1) ℂ) :
    (starRingEnd ℂ) (u.1 0 0) * u.1 0 0 = 1 := by
  have hu : (star u.1 * u.1) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
    rw [Matrix.mem_unitaryGroup_iff'.mp u.2]
  simpa [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, RCLike.star_def] using hu
private lemma norm_u1_entry (u : Matrix.unitaryGroup (Fin 1) ℂ) : ‖u.1 0 0‖ = 1 := by
  have hnorm : ‖(starRingEnd ℂ) (u.1 0 0) * u.1 0 0‖ = ‖(1 : ℂ)‖ :=
    congrArg norm (star_mul_u1_entry u)
  rw [norm_mul, RCLike.norm_conj, norm_one, mul_self_eq_one_iff] at hnorm
  exact hnorm.resolve_right (by linarith [norm_nonneg (u.1 0 0)])
/-- Winding-`+1` character action `u ↦ (z ↦ u_{0,0} * z)` of `U(1)` on `ℂ`. -/
def localBesselWindingAction : Matrix.unitaryGroup (Fin 1) ℂ →* (ℂ →ₗᵢ[ℂ] ℂ) where
  toFun u :=
    { toLinearMap := LinearMap.mulLeft ℂ (u.1 0 0)
      norm_map' := fun z ↦ by simp [norm_u1_entry u] }
  map_one' := LinearIsometry.ext fun z ↦ by simp
  map_mul' u v := LinearIsometry.ext fun z ↦ by simp [Submonoid.coe_mul, Matrix.mul_apply]
/-- Pointwise evaluation of `localBesselWindingAction`. -/
@[simp] theorem localBesselWindingAction_apply (u : Matrix.unitaryGroup (Fin 1) ℂ) (z : ℂ) :
    localBesselWindingAction u z = u.1 0 0 * z := rfl
/-- Unconditional strong continuity of `localBesselWindingAction`. -/
theorem isContinuousUnitaryAction_winding : IsContinuousUnitaryAction localBesselWindingAction :=
  fun _ ↦ (continuous_subtype_val.matrix_elem 0 0).mul continuous_const
/-- Contragredient winding-`-1` character action `u ↦ (z ↦ star(u_{0,0}) * z)` of `U(1)` on `ℂ`. -/
def localBesselConjWindingAction : Matrix.unitaryGroup (Fin 1) ℂ →* (ℂ →ₗᵢ[ℂ] ℂ) where
  toFun u :=
    { toLinearMap := LinearMap.mulLeft ℂ (star (u.1 0 0))
      norm_map' := fun z ↦ by simp [norm_u1_entry u] }
  map_one' := LinearIsometry.ext fun z ↦ by simp
  map_mul' u v := LinearIsometry.ext fun z ↦ by simp [Submonoid.coe_mul, Matrix.mul_apply]
/-- Pointwise evaluation of `localBesselConjWindingAction`. -/
@[simp] theorem localBesselConjWindingAction_apply (u : Matrix.unitaryGroup (Fin 1) ℂ) (z : ℂ) :
    localBesselConjWindingAction u z = star (u.1 0 0) * z := rfl
/-- Unconditional strong continuity of `localBesselConjWindingAction`. -/
theorem isContinuousUnitaryAction_conjWinding :
    IsContinuousUnitaryAction localBesselConjWindingAction :=
  fun _ ↦ (continuous_star.comp (continuous_subtype_val.matrix_elem 0 0)).mul continuous_const
/-- Standard unitary representation of `U(d)` on `EuclideanSpace ℂ (Fin d)` via
`Matrix.UnitaryGroup.toLinearIsometryEquiv`. -/
def localBesselStdUnitaryAction (d : ℕ) : Matrix.unitaryGroup (Fin d) ℂ →*
      (EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) where
  toFun u := (Matrix.UnitaryGroup.toLinearIsometryEquiv u).toLinearIsometry
  map_one' := LinearIsometry.ext fun x ↦ PiLp.ext fun _ ↦ by simp
  map_mul' u v := LinearIsometry.ext fun x ↦ PiLp.ext fun _ ↦ by simp
/-- Pointwise evaluation of `localBesselStdUnitaryAction` on standard basis vectors via
`Matrix.UnitaryGroup.colVec`. -/
theorem localBesselStdUnitaryAction_single_apply {d : ℕ}
    (u : Matrix.unitaryGroup (Fin d) ℂ) (j i : Fin d) :
    localBesselStdUnitaryAction d u (EuclideanSpace.single j (1 : ℂ)) i =
      (u : Matrix (Fin d) (Fin d) ℂ) i j := by
  have hcol : localBesselStdUnitaryAction d u (EuclideanSpace.single j (1 : ℂ)) =
      (Matrix.UnitaryGroup.colVec u j : EuclideanSpace ℂ (Fin d)) := by
    rw [Matrix.UnitaryGroup.colVec_def, Matrix.UnitaryGroup.coe_actSphere]
    rfl
  rw [hcol, Matrix.UnitaryGroup.coe_colVec_apply]
private lemma continuous_finset_sum_euclidean {α κ : Type*} [TopologicalSpace α] {d : ℕ}
    (s : Finset κ) {f : κ → α → EuclideanSpace ℂ (Fin d)} (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun a ↦ ∑ j ∈ s, f j a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert k t hkt ih =>
    have hk : Continuous (f k) := hf k (Finset.mem_insert_self k t)
    have ht : Continuous (fun a ↦ ∑ j ∈ t, f j a) :=
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have hfun : (fun a ↦ ∑ j ∈ insert k t, f j a) = fun a ↦ f k a + ∑ j ∈ t, f j a :=
      funext fun _ ↦ Finset.sum_insert hkt
    rw [hfun]
    exact hk.add ht
/-- Unconditional strong continuity of `localBesselStdUnitaryAction d` for every `d : ℕ`. -/
theorem isContinuousUnitaryAction_stdUnitary (d : ℕ) :
    IsContinuousUnitaryAction (localBesselStdUnitaryAction d) := by
  intro x
  have hx : x = ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hfun : (fun u : Matrix.unitaryGroup (Fin d) ℂ ↦ localBesselStdUnitaryAction d u x) =
      fun u ↦ ∑ j : Fin d,
        x j • (Matrix.UnitaryGroup.colVec u j : EuclideanSpace ℂ (Fin d)) := by
    funext u
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Matrix.UnitaryGroup.colVec_def, Matrix.UnitaryGroup.coe_actSphere]
    rfl
  rw [hfun]
  exact continuous_finset_sum_euclidean Finset.univ fun j _ ↦
    (continuous_subtype_val.comp (Matrix.UnitaryGroup.continuous_colVec j)).const_smul (x j)
/-- Corank-`1` Gan–Gross–Prasad restricted unitary action of `U(n)` on
`EuclideanSpace ℂ (Fin (n + 1))` along the block-diagonal embedding `h ↦ diag(1, h)`. -/
def localBesselCorankOneAction (n : ℕ) : Matrix.unitaryGroup (Fin n) ℂ →*
      (EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :=
  restrictUnitaryAction
    ((Matrix.UnitaryGroup.prodBlockSucc ℂ n).comp (MonoidHom.inr _ _))
    (localBesselStdUnitaryAction (n + 1))
/-- Strong continuity of the corank-`1` restricted action `localBesselCorankOneAction n`. -/
theorem isContinuousUnitaryAction_corankOne (n : ℕ) :
    IsContinuousUnitaryAction (localBesselCorankOneAction n) := by
  refine isContinuousUnitaryAction_restrict ?_ (isContinuousUnitaryAction_stdUnitary (n + 1))
  refine continuous_induced_rng.2 (continuous_matrix fun i j ↦ ?_)
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases (by simp [continuous_const]) (fun _ ↦ by simp [continuous_const]) j
  · intro i'
    refine Fin.cases (by simp [continuous_const]) (fun j' ↦ ?_) j
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inr_apply,
      Matrix.UnitaryGroup.prodBlockSucc_apply_succ_succ]
    exact continuous_subtype_val.matrix_elem i' j'
/-- Concrete non-vacuity witness 1: on `U(1)` with `haarProbMeasure 1` and trivial actions on `ℂ`,
`localBesselDiag` at `(1, 1)` equals `1`. -/
theorem localBesselDiag_u1_triv : localBesselDiag (Matrix.UnitaryGroup.haarProbMeasure 1)
      (localBesselTrivAction (Matrix.unitaryGroup (Fin 1) ℂ) ℂ)
      (localBesselTrivAction (Matrix.unitaryGroup (Fin 1) ℂ) ℂ) (1 : ℂ) (1 : ℂ) = 1 := by
  rw [localBesselDiag_of_fixed (Matrix.UnitaryGroup.haarProbMeasure 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)]
  simp
/-- Spherical normalization of the trivial character pair on `U(1)` with `localLFactor = 1`. -/
theorem isSphericalNormalized_u1_triv :
    IsSphericalNormalized (Matrix.UnitaryGroup.haarProbMeasure 1) 1
      (localBesselTrivAction (Matrix.unitaryGroup (Fin 1) ℂ) ℂ)
      (localBesselTrivAction (Matrix.unitaryGroup (Fin 1) ℂ) ℂ) (1 : ℂ) (1 : ℂ) :=
  isSphericalNormalized_of_fixed_prob (Matrix.UnitaryGroup.haarProbMeasure 1)
    one_ne_zero one_ne_zero (fun _ ↦ rfl) (fun _ ↦ rfl)
/-- Normalized spherical value `normalizedLocalBessel = 1` for trivial characters on `U(1)`. -/
theorem normalizedLocalBessel_u1_triv :
    normalizedLocalBessel (Matrix.UnitaryGroup.haarProbMeasure 1) 1
      (localBesselTrivAction (Matrix.unitaryGroup (Fin 1) ℂ) ℂ)
      (localBesselTrivAction (Matrix.unitaryGroup (Fin 1) ℂ) ℂ) (1 : ℂ) (1 : ℂ) = 1 :=
  normalizedLocalBessel_eq_one_of_isSphericalNormalized isSphericalNormalized_u1_triv
/-- Concrete non-vacuity witness 2: for the nontrivial contragredient winding pair
`(localBesselWindingAction, localBesselConjWindingAction)` on `U(1)` at unit vectors `(1, 1)`,
`localBesselDiag = 1` even though neither vector is `U(1)`-fixed. -/
theorem localBesselDiag_u1_matching_winding :
    localBesselDiag (Matrix.UnitaryGroup.haarProbMeasure 1)
      localBesselWindingAction localBesselConjWindingAction (1 : ℂ) (1 : ℂ) = 1 := by
  rw [localBesselDiag_def, localBesselIntegral_def]
  have hconst : localBesselIntegrand localBesselWindingAction localBesselConjWindingAction
      (1 : ℂ) (1 : ℂ) (1 : ℂ) (1 : ℂ) = fun _ ↦ (1 : ℂ) := by
    funext u
    rw [localBesselIntegrand_apply, unitaryMatrixCoeff_apply, unitaryMatrixCoeff_apply,
      localBesselWindingAction_apply, localBesselConjWindingAction_apply]
    simp only [mul_one, RCLike.inner_apply, map_one, RCLike.star_def]
    rw [mul_comm (u.1 0 0)]
    exact star_mul_u1_entry u
  rw [hconst, integral_const]
  simp
/-- Spherical normalization of the nontrivial contragredient winding pair on `U(1)`. -/
theorem isSphericalNormalized_u1_matching_winding :
    IsSphericalNormalized (Matrix.UnitaryGroup.haarProbMeasure 1) 1
      localBesselWindingAction localBesselConjWindingAction (1 : ℂ) (1 : ℂ) := by
  refine ⟨one_ne_zero, one_ne_zero, one_ne_zero, ?_⟩
  rw [localBesselDiag_u1_matching_winding]
  simp
/-- Normalized local Bessel value `= 1` for the contragredient winding pair on `U(1)`. -/
theorem normalizedLocalBessel_u1_matching_winding :
    normalizedLocalBessel (Matrix.UnitaryGroup.haarProbMeasure 1) 1
      localBesselWindingAction localBesselConjWindingAction (1 : ℂ) (1 : ℂ) = 1 :=
  normalizedLocalBessel_eq_one_of_isSphericalNormalized isSphericalNormalized_u1_matching_winding
/-- **Sharpness / Character-Mismatch Vanishing Counterexample**: pairing the winding-`+1`
character `localBesselWindingAction` with the trivial character `localBesselTrivAction` on `U(1)`
at unit vectors `v₁ = 1`, `v₂ = 1` (`‖v₁‖ = ‖v₂‖ = 1`) yields `localBesselDiag = 0` via right
Haar translation by `-I₁ ∈ U(1)`. -/
theorem localBesselDiag_eq_zero_of_nontrivial_char_mismatch :
    localBesselDiag (Matrix.UnitaryGroup.haarProbMeasure 1)
      localBesselWindingAction
      (localBesselTrivAction (Matrix.unitaryGroup (Fin 1) ℂ) ℂ) (1 : ℂ) (1 : ℂ) = 0 := by
  let u₀ : Matrix.unitaryGroup (Fin 1) ℂ :=
    TauCeti.unitaryTorusHom (Fin 1) (fun _ ↦ (-1 : Circle))
  have hu₀ : localBesselWindingAction u₀ (1 : ℂ) = (-1 : ℂ) • (1 : ℂ) := by
    simp [u₀, localBesselWindingAction_apply, TauCeti.coe_unitaryTorusHom]
  have htriv : localBesselTrivAction (Matrix.unitaryGroup (Fin 1) ℂ) ℂ u₀ (1 : ℂ) = (1 : ℂ) := rfl
  have hshift :=
    localBesselIntegral_translate_right (Matrix.UnitaryGroup.haarProbMeasure 1)
      localBesselWindingAction (localBesselTrivAction (Matrix.unitaryGroup (Fin 1) ℂ) ℂ)
      u₀ (1 : ℂ) (1 : ℂ) (1 : ℂ) (1 : ℂ)
  rw [hu₀, htriv, localBesselIntegral_smul_v1, neg_one_mul, ← localBesselDiag_def] at hshift
  exact CharZero.eq_neg_self_iff.mp hshift.symm
/-- Vanishing of `normalizedLocalBessel` for the mismatched character pair `(χ₁, 1)` on `U(1)`
at unit vectors `v₁ = 1`, `v₂ = 1` for every `localLFactor : ℝ`. -/
theorem normalizedLocalBessel_eq_zero_of_nontrivial_char_mismatch (localLFactor : ℝ) :
    normalizedLocalBessel (Matrix.UnitaryGroup.haarProbMeasure 1) localLFactor
      localBesselWindingAction
      (localBesselTrivAction (Matrix.unitaryGroup (Fin 1) ℂ) ℂ) (1 : ℂ) (1 : ℂ) = 0 := by
  rw [normalizedLocalBessel_def, localBesselDiag_eq_zero_of_nontrivial_char_mismatch]
  simp
private lemma corankOneAction_fixedBasis (n : ℕ) (h : Matrix.unitaryGroup (Fin n) ℂ) :
    localBesselCorankOneAction n h (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ)) =
      EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ) := by
  ext i
  rw [localBesselCorankOneAction, restrictUnitaryAction_apply, MonoidHom.coe_comp,
    Function.comp_apply, MonoidHom.inr_apply, localBesselStdUnitaryAction_single_apply]
  refine Fin.cases ?_ ?_ i
  · simp
  · intro i'
    simp [Fin.succ_ne_zero]
/-- Corank-`1` Gan–Gross–Prasad branching witness (`U(n) ↪ U(n + 1)`): for every `n : ℕ`, at the
`U(n)`-spherical basis vector `e₀ = EuclideanSpace.single 0 1 ∈ ℂ^{n+1}`, `localBesselDiag = 1`. -/
theorem localBesselDiag_corankOne_fixedBasis (n : ℕ) :
    localBesselDiag (Matrix.UnitaryGroup.haarProbMeasure n)
      (localBesselCorankOneAction n)
      (localBesselTrivAction (Matrix.unitaryGroup (Fin n) ℂ) ℂ)
      (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ)) (1 : ℂ) = 1 := by
  rw [localBesselDiag_of_fixed (Matrix.UnitaryGroup.haarProbMeasure n)
    (corankOneAction_fixedBasis n) (fun _ ↦ rfl)]
  simp
/-- Spherical normalization of `e₀ ∈ ℂ^{n+1}` for the corank-`1` `U(n) ↪ U(n + 1)` action. -/
theorem isSphericalNormalized_corankOne_fixedBasis (n : ℕ) :
    IsSphericalNormalized (Matrix.UnitaryGroup.haarProbMeasure n) 1
      (localBesselCorankOneAction n)
      (localBesselTrivAction (Matrix.unitaryGroup (Fin n) ℂ) ℂ)
      (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ)) (1 : ℂ) := by
  have he₀_ne : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ) ≠ 0 := by
    intro hzero
    have hnorm : ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ)‖ = 0 := by rw [hzero, norm_zero]
    simp at hnorm
  exact isSphericalNormalized_of_fixed_prob (Matrix.UnitaryGroup.haarProbMeasure n)
    he₀_ne one_ne_zero (corankOneAction_fixedBasis n) (fun _ ↦ rfl)
/-- Normalized spherical value `= 1` for the corank-`1` `U(n) ↪ U(n + 1)` witness in all ranks. -/
theorem normalizedLocalBessel_corankOne_fixedBasis (n : ℕ) :
    normalizedLocalBessel (Matrix.UnitaryGroup.haarProbMeasure n) 1
      (localBesselCorankOneAction n)
      (localBesselTrivAction (Matrix.unitaryGroup (Fin n) ℂ) ℂ)
      (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ)) (1 : ℂ) = 1 :=
  normalizedLocalBessel_eq_one_of_isSphericalNormalized
    (isSphericalNormalized_corankOne_fixedBasis n)
/-- Corank-`1` orthogonal-summand vanishing (`n ≥ 1`): at the unit coordinate vector
`e₁ = EuclideanSpace.single (Fin.succ 0) 1 ∈ ℂ^{n+1}` orthogonal to `e₀`, central-involution
translation by `-I_n ∈ U(n)` forces `localBesselDiag = 0`. -/
theorem localBesselDiag_corankOne_orthBasis_eq_zero (n : ℕ) [NeZero n] :
    localBesselDiag (Matrix.UnitaryGroup.haarProbMeasure n)
      (localBesselCorankOneAction n)
      (localBesselTrivAction (Matrix.unitaryGroup (Fin n) ℂ) ℂ)
      (EuclideanSpace.single (Fin.succ (0 : Fin n)) (1 : ℂ)) (1 : ℂ) = 0 := by
  let h₀ : Matrix.unitaryGroup (Fin n) ℂ :=
    TauCeti.unitaryTorusHom (Fin n) (fun _ ↦ (-1 : Circle))
  let e₁ : EuclideanSpace ℂ (Fin (n + 1)) :=
    EuclideanSpace.single (Fin.succ (0 : Fin n)) (1 : ℂ)
  have hh₀ : localBesselCorankOneAction n h₀ e₁ = (-1 : ℂ) • e₁ := by
    ext i
    rw [localBesselCorankOneAction, restrictUnitaryAction_apply, MonoidHom.coe_comp,
      Function.comp_apply, MonoidHom.inr_apply]
    dsimp only [e₁]
    rw [localBesselStdUnitaryAction_single_apply]
    refine Fin.cases ?_ ?_ i
    · rw [Matrix.UnitaryGroup.prodBlockSucc_apply_zero_succ]
      change (0 : ℂ) = (-1 : ℂ) *
        (Pi.single (Fin.succ (0 : Fin n)) (1 : ℂ) : Fin (n + 1) → ℂ) 0
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero (0 : Fin n)).symm, mul_zero]
    · intro i'
      rw [Matrix.UnitaryGroup.prodBlockSucc_apply_succ_succ]
      have hdiag : (h₀ : Matrix (Fin n) (Fin n) ℂ) i' 0 = if i' = 0 then -1 else 0 := by
        simp [h₀, TauCeti.coe_unitaryTorusHom, Matrix.diagonal_apply]
      rw [hdiag]
      change (if i' = 0 then (-1 : ℂ) else 0) =
        (-1 : ℂ) * (Pi.single (Fin.succ (0 : Fin n)) (1 : ℂ) : Fin (n + 1) → ℂ) i'.succ
      by_cases hi' : i' = 0
      · subst hi'
        rw [Pi.single_eq_same]
        simp
      · have hne : i'.succ ≠ Fin.succ (0 : Fin n) := fun h ↦ hi' (Fin.succ_inj.mp h)
        rw [Pi.single_eq_of_ne hne]
        simp [hi']
  have hshift :=
    localBesselIntegral_translate_right (Matrix.UnitaryGroup.haarProbMeasure n)
      (localBesselCorankOneAction n)
      (localBesselTrivAction (Matrix.unitaryGroup (Fin n) ℂ) ℂ)
      h₀ e₁ e₁ (1 : ℂ) (1 : ℂ)
  rw [hh₀, localBesselTrivAction_apply, localBesselIntegral_smul_v1, neg_one_mul,
    ← localBesselDiag_def] at hshift
  exact CharZero.eq_neg_self_iff.mp hshift.symm

end UnitaryWitnesses

end GlobalBessel

end
