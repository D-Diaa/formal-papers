module

public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Spherical Moment Constant

For a nontrivial finite-dimensional real inner product space `E` of dimension `n`, the spherical
moment constant `MeasureTheory.sphericalMoment E p` is

`K_{n, p} = p⁻¹ ∫_{S^{n-1}} |⟪θ, e⟫| ^ p dσ(θ)`,

where `σ = (volume : Measure E).toSphere` is Mathlib's surface measure on the unit sphere
`Metric.sphere (0 : E) 1` and `e` is any unit vector in `E`. By orthogonal invariance
(`MeasureTheory.setIntegral_sphere_abs_inner_eq`, proved via hyperplane reflection across
`(ℝ ∙ (e₁ - e₂))ᗮ`), this integral does not depend on the choice of unit direction `e`.

This module develops the scaling identities, positivity, monotonicity and weighted comparison
estimates, asymptotic decay as `p → ∞`, exact formulas in dimension `1` and at exponent `p = 2`,
and concrete sanity checks on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `MeasureTheory.setIntegral_sphere_abs_inner_eq`: orthogonal invariance of
  `∫ |⟪θ, e⟫| ^ p ∂volume.toSphere` for unit vectors `e`.
* `MeasureTheory.sphericalMoment`, `MeasureTheory.sphericalMoment_def`,
  `MeasureTheory.sphericalMoment_zero`, `MeasureTheory.sphericalMoment_eq_integral`: definition
  and evaluation at any unit vector.
* `MeasureTheory.integral_abs_inner_rpow_sphere_eq`,
  `MeasureTheory.lintegral_enorm_inner_rpow_sphere_eq`: polar projection identities
  `∫ |⟪V, θ⟫| ^ p = p * sphericalMoment E p * ‖V‖ ^ p` and their `ℝ≥0∞` Bochner/Lebesgue
  counterpart.
* `MeasureTheory.sphericalMoment_pos`, `MeasureTheory.sphericalMoment_nonneg`,
  `MeasureTheory.mul_sphericalMoment_le_of_le`, `MeasureTheory.sphericalMoment_le_of_le`,
  `MeasureTheory.abs_sphericalMoment_le_of_le`, `MeasureTheory.strictAntiOn_sphericalMoment`,
  `MeasureTheory.sphericalMoment_le_toSphere_real_univ_div`,
  `MeasureTheory.tendsto_sphericalMoment_atTop`: positivity, nonnegativity, `p * K_{n, p}` and
  `K_{n, p}` monotonicity, strict anti-monotonicity on `(0, ∞)`, upper bound, and decay to `0`.
* `MeasureTheory.sphericalMoment_finrank_one`, `MeasureTheory.sphericalMoment_two`,
  `MeasureTheory.sphericalMoment_two_euclideanSpace_fin_two`,
  `MeasureTheory.sphericalMoment_two_lt_one_euclideanSpace_fin_two`,
  `MeasureTheory.not_sphericalMoment_one_le_two_euclideanSpace_fin_two`,
  `MeasureTheory.not_sphericalMoment_two_eq_one_euclideanSpace_fin_two`: exact values in dimension
  `1`, at `p = 2`, and positive/negative sanity checks on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace MeasureTheory

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuous_abs_inner_rpow_sphere (v : E) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun θ : Metric.sphere (0 : E) 1 ↦ |⟪(θ : E), v⟫_ℝ| ^ p) :=
  ((continuous_subtype_val.inner continuous_const).abs).rpow_const fun _ ↦ Or.inr hp

end Continuity

section OrthogonalInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_abs_inner_rpow_sphere (v : E) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun θ : Metric.sphere (0 : E) 1 ↦ |⟪(θ : E), v⟫_ℝ| ^ p)
      (volume : Measure E).toSphere := by
  refine Integrable.of_bound (continuous_abs_inner_rpow_sphere v hp).aestronglyMeasurable
    (‖v‖ ^ p) (ae_of_all _ fun θ ↦ ?_)
  have hle : |⟪(θ : E), v⟫_ℝ| ≤ ‖v‖ := by
    simpa [norm_eq_of_mem_sphere θ] using abs_real_inner_le_norm (θ : E) v
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) hle hp

/-- **Orthogonal invariance of spherical directional moments.** For any two unit vectors
`e₁, e₂ : E` and any real exponent `p`, the integral of `|⟪θ, e₁⟫_ℝ| ^ p` over the unit sphere
with respect to `volume.toSphere` equals the integral of `|⟪θ, e₂⟫_ℝ| ^ p`. -/
theorem setIntegral_sphere_abs_inner_eq {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (p : ℝ) :
    ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e₁⟫_ℝ| ^ p ∂(volume : Measure E).toSphere =
      ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e₂⟫_ℝ| ^ p ∂(volume : Measure E).toSphere := by
  let f : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (e₁ - e₂))ᗮ.reflection
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hmap_toSphere : (volume : Measure E).toSphere.map g = (volume : Measure E).toSphere := by
    rw [LinearIsometryEquiv.map_toSphere f (volume : Measure E), f.measurePreserving.map_eq]
  have hmeas_g : Measurable g := f.continuous.measurable.subtype_map _
  have hmeas_fn : AEStronglyMeasurable
      (fun θ : Metric.sphere (0 : E) 1 ↦ |⟪(θ : E), e₂⟫_ℝ| ^ p)
      ((volume : Measure E).toSphere.map g) :=
    (((continuous_subtype_val.inner continuous_const).abs.measurable).pow_const
      p).aestronglyMeasurable
  have hf_e₁ : f e₁ = e₂ := Submodule.reflection_sub (he₁.trans he₂.symm)
  calc
    ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e₁⟫_ℝ| ^ p ∂(volume : Measure E).toSphere
        = ∫ θ : Metric.sphere (0 : E) 1, |⟪(g θ : E), e₂⟫_ℝ| ^ p
          ∂(volume : Measure E).toSphere := by
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        dsimp only
        have hinner : ⟪(g θ : E), e₂⟫_ℝ = ⟪(θ : E), e₁⟫_ℝ := by
          change ⟪f (θ : E), e₂⟫_ℝ = ⟪(θ : E), e₁⟫_ℝ
          rw [← hf_e₁, f.inner_map_map]
        rw [hinner]
    _ = ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e₂⟫_ℝ| ^ p
          ∂((volume : Measure E).toSphere.map g) :=
        (integral_map hmeas_g.aemeasurable hmeas_fn).symm
    _ = ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e₂⟫_ℝ| ^ p ∂(volume : Measure E).toSphere := by
        rw [hmap_toSphere]

end OrthogonalInvariance

section SphericalMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

variable (E) in
/-- **Spherical moment constant** `K_{n, p} = p⁻¹ ∫_{S^{n-1}} |⟪θ, e⟫_ℝ| ^ p dσ(θ)`, where `e` is
a unit vector in `E` and `σ = (volume : Measure E).toSphere`. Independence from the choice of `e`
is given by `MeasureTheory.sphericalMoment_eq_integral`. -/
def sphericalMoment (p : ℝ) : ℝ :=
  p⁻¹ * ∫ θ : Metric.sphere (0 : E) 1,
    |⟪(θ : E), Classical.choose (exists_norm_eq E zero_le_one)⟫_ℝ| ^ p
      ∂(volume : Measure E).toSphere

/-- Unfolding identity for `MeasureTheory.sphericalMoment`. -/
theorem sphericalMoment_def (p : ℝ) :
    sphericalMoment E p =
      p⁻¹ * ∫ θ : Metric.sphere (0 : E) 1,
        |⟪(θ : E), Classical.choose (exists_norm_eq E zero_le_one)⟫_ℝ| ^ p
          ∂(volume : Measure E).toSphere := by
  rw [sphericalMoment]

/-- At `p = 0`, the prefactor `0⁻¹ = 0` gives `sphericalMoment E 0 = 0`. -/
@[simp, grind =]
theorem sphericalMoment_zero : sphericalMoment E 0 = 0 := by
  simp [sphericalMoment_def]

/-- Expression of `sphericalMoment E p` as an integral against any unit vector `e : E`. -/
theorem sphericalMoment_eq_integral {e : E} (he : ‖e‖ = 1) (p : ℝ) :
    sphericalMoment E p =
      p⁻¹ * ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e⟫_ℝ| ^ p
        ∂(volume : Measure E).toSphere := by
  rw [sphericalMoment_def,
    setIntegral_sphere_abs_inner_eq (Classical.choose_spec (exists_norm_eq E zero_le_one)) he p]

/-- **Polar projection identity for positive exponents.** For `0 < p` and every `V : E`,
`∫ θ : Metric.sphere (0 : E) 1, |⟪V, θ⟫_ℝ| ^ p ∂volume.toSphere =
  p * sphericalMoment E p * ‖V‖ ^ p`. -/
theorem integral_abs_inner_rpow_sphere_eq {p : ℝ} (hp : 0 < p) (V : E) :
    ∫ θ : Metric.sphere (0 : E) 1, |⟪V, (θ : E)⟫_ℝ| ^ p ∂(volume : Measure E).toSphere =
      p * sphericalMoment E p * ‖V‖ ^ p := by
  rcases eq_or_ne V 0 with rfl | hV
  · simp [Real.zero_rpow hp.ne']
  have hV_norm : ‖V‖ ≠ 0 := norm_ne_zero_iff.mpr hV
  let e : E := ‖V‖⁻¹ • V
  have he : ‖e‖ = 1 := norm_smul_inv_norm hV
  have hV_eq : V = ‖V‖ • e := by simp [e, hV_norm]
  have hint :
      ∫ θ : Metric.sphere (0 : E) 1, |⟪V, (θ : E)⟫_ℝ| ^ p ∂(volume : Measure E).toSphere =
        ‖V‖ ^ p * ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e⟫_ℝ| ^ p
          ∂(volume : Measure E).toSphere := by
    calc
      ∫ θ : Metric.sphere (0 : E) 1, |⟪V, (θ : E)⟫_ℝ| ^ p ∂(volume : Measure E).toSphere
          = ∫ θ : Metric.sphere (0 : E) 1, ‖V‖ ^ p * |⟪(θ : E), e⟫_ℝ| ^ p
            ∂(volume : Measure E).toSphere := by
          refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
          dsimp only
          conv_lhs => rw [hV_eq]
          rw [real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg V),
            Real.mul_rpow (norm_nonneg V) (abs_nonneg _), real_inner_comm]
      _ = ‖V‖ ^ p * ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e⟫_ℝ| ^ p
            ∂(volume : Measure E).toSphere :=
          integral_const_mul _ _
  rw [hint, sphericalMoment_eq_integral he p]
  have hmul : p * (p⁻¹ * ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e⟫_ℝ| ^ p
      ∂(volume : Measure E).toSphere) =
      ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e⟫_ℝ| ^ p ∂(volume : Measure E).toSphere := by
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  rw [hmul, mul_comm]

/-- **Positivity of the spherical moment constant.** For every `0 < p`,
`0 < sphericalMoment E p`. -/
theorem sphericalMoment_pos {p : ℝ} (hp : 0 < p) : 0 < sphericalMoment E p := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  rw [sphericalMoment_eq_integral he p]
  refine mul_pos (inv_pos.mpr hp) ?_
  have hf_cont : Continuous (fun θ : Metric.sphere (0 : E) 1 ↦ |⟪(θ : E), e⟫_ℝ| ^ p) :=
    continuous_abs_inner_rpow_sphere e hp.le
  have hf_int : Integrable (fun θ : Metric.sphere (0 : E) 1 ↦ |⟪(θ : E), e⟫_ℝ| ^ p)
      (volume : Measure E).toSphere :=
    integrable_abs_inner_rpow_sphere e hp.le
  have hf_nonneg : 0 ≤ fun θ : Metric.sphere (0 : E) 1 ↦ |⟪(θ : E), e⟫_ℝ| ^ p :=
    fun θ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have he_mem : e ∈ Metric.sphere (0 : E) 1 := by simpa [mem_sphere_zero_iff_norm] using he
  have hne : (|⟪((⟨e, he_mem⟩ : Metric.sphere (0 : E) 1) : E), e⟫_ℝ| ^ p) ≠ 0 := by
    simp [he]
  exact integral_pos_of_integrable_nonneg_ne_zero hf_cont hf_int hf_nonneg hne

/-- Nonnegativity of `sphericalMoment E p` for all `0 ≤ p` (vanishing at `p = 0`). -/
theorem sphericalMoment_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ sphericalMoment E p := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  · exact (sphericalMoment_pos hp_pos).le

/-- **`ℝ≥0∞` polar projection identity for positive exponents.** For `0 < p` and every `V : E`,
`∫⁻ θ : Metric.sphere (0 : E) 1, ‖⟪V, θ⟫_ℝ‖ₑ ^ p ∂volume.toSphere =
  ENNReal.ofReal (p * sphericalMoment E p) * ‖V‖ₑ ^ p`. -/
theorem lintegral_enorm_inner_rpow_sphere_eq {p : ℝ} (hp : 0 < p) (V : E) :
    ∫⁻ θ : Metric.sphere (0 : E) 1, ‖⟪V, (θ : E)⟫_ℝ‖ₑ ^ p ∂(volume : Measure E).toSphere =
      ENNReal.ofReal (p * sphericalMoment E p) * ‖V‖ₑ ^ p := by
  have hint : Integrable (fun θ : Metric.sphere (0 : E) 1 ↦ |⟪V, (θ : E)⟫_ℝ| ^ p)
      (volume : Measure E).toSphere := by
    simpa only [real_inner_comm] using integrable_abs_inner_rpow_sphere V hp.le
  have hnonneg : 0 ≤ᵐ[(volume : Measure E).toSphere]
      fun θ : Metric.sphere (0 : E) 1 ↦ |⟪V, (θ : E)⟫_ℝ| ^ p :=
    ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  have hlhs :
      (∫⁻ θ : Metric.sphere (0 : E) 1, ‖⟪V, (θ : E)⟫_ℝ‖ₑ ^ p ∂(volume : Measure E).toSphere) =
        ∫⁻ θ : Metric.sphere (0 : E) 1, ENNReal.ofReal (|⟪V, (θ : E)⟫_ℝ| ^ p)
          ∂(volume : Measure E).toSphere := by
    refine lintegral_congr fun θ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [hlhs, ← hofReal, integral_abs_inner_rpow_sphere_eq hp V,
    ENNReal.ofReal_mul (mul_pos hp (sphericalMoment_pos hp)).le,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg V) hp.le, ofReal_norm]

/-- **Monotonicity of `p * sphericalMoment E p`.** Since `|⟪θ, e⟫_ℝ| ≤ 1` on the unit sphere,
`q * sphericalMoment E q ≤ p * sphericalMoment E p` whenever `0 < p ≤ q`. -/
theorem mul_sphericalMoment_le_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    q * sphericalMoment E q ≤ p * sphericalMoment E p := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hq : 0 < q := hp.trans_le hpq
  have hp_eq : p * sphericalMoment E p =
      ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e⟫_ℝ| ^ p ∂(volume : Measure E).toSphere := by
    rw [sphericalMoment_eq_integral he p, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  have hq_eq : q * sphericalMoment E q =
      ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e⟫_ℝ| ^ q ∂(volume : Measure E).toSphere := by
    rw [sphericalMoment_eq_integral he q, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  rw [hp_eq, hq_eq]
  refine integral_mono (integrable_abs_inner_rpow_sphere e hq.le)
    (integrable_abs_inner_rpow_sphere e hp.le) fun θ ↦ ?_
  have hle_one : |⟪(θ : E), e⟫_ℝ| ≤ 1 := by
    simpa [norm_eq_of_mem_sphere θ, he] using abs_real_inner_le_norm (θ : E) e
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hle_one hp.le hpq

/-- **Monotonicity of `sphericalMoment E`.** For `0 < p ≤ q`,
`sphericalMoment E q ≤ sphericalMoment E p`. -/
theorem sphericalMoment_le_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    sphericalMoment E q ≤ sphericalMoment E p := by
  have hq_nonneg : 0 ≤ sphericalMoment E q := (sphericalMoment_pos (hp.trans_le hpq)).le
  have hmul : p * sphericalMoment E q ≤ q * sphericalMoment E q :=
    mul_le_mul_of_nonneg_right hpq hq_nonneg
  exact le_of_mul_le_mul_left (hmul.trans (mul_sphericalMoment_le_of_le hp hpq)) hp

/-- **Absolute-value bound for `sphericalMoment E`.** For `0 < p ≤ q`,
`|sphericalMoment E q| ≤ sphericalMoment E p`. -/
theorem abs_sphericalMoment_le_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    |sphericalMoment E q| ≤ sphericalMoment E p := by
  rw [abs_of_pos (sphericalMoment_pos (hp.trans_le hpq))]
  exact sphericalMoment_le_of_le hp hpq

/-- **Strict anti-monotonicity of `sphericalMoment E` on `(0, ∞)`.** For `0 < p < q`,
`sphericalMoment E q < sphericalMoment E p`. -/
theorem strictAntiOn_sphericalMoment : StrictAntiOn (sphericalMoment E) (Set.Ioi 0) := by
  intro p hp q hq hpq
  have hp_pos : 0 < p := hp
  have hq_pos : 0 < q := hq
  have hpos_q : 0 < q * sphericalMoment E q := mul_pos hq_pos (sphericalMoment_pos hq_pos)
  have hinv_lt : q⁻¹ < p⁻¹ := inv_strictAnti₀ hp_pos hpq
  calc
    sphericalMoment E q = q⁻¹ * (q * sphericalMoment E q) := by
      rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
    _ < p⁻¹ * (q * sphericalMoment E q) := mul_lt_mul_of_pos_right hinv_lt hpos_q
    _ ≤ p⁻¹ * (p * sphericalMoment E p) :=
      mul_le_mul_of_nonneg_left (mul_sphericalMoment_le_of_le hp_pos hpq.le)
        (inv_pos.mpr hp_pos).le
    _ = sphericalMoment E p := by
      rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]

/-- **Upper bound by sphere area divided by exponent.** For `0 < p`,
`sphericalMoment E p ≤ (volume : Measure E).toSphere.real Set.univ / p`. -/
theorem sphericalMoment_le_toSphere_real_univ_div {p : ℝ} (hp : 0 < p) :
    sphericalMoment E p ≤ (volume : Measure E).toSphere.real Set.univ / p := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  rw [sphericalMoment_eq_integral he p, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hp).le
  calc
    ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e⟫_ℝ| ^ p ∂(volume : Measure E).toSphere
        ≤ ∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ) ∂(volume : Measure E).toSphere := by
        refine integral_mono (integrable_abs_inner_rpow_sphere e hp.le)
          (integrable_const _) fun θ ↦ ?_
        have hle : |⟪(θ : E), e⟫_ℝ| ≤ 1 := by
          simpa [norm_eq_of_mem_sphere θ, he] using abs_real_inner_le_norm (θ : E) e
        simpa using Real.rpow_le_rpow (abs_nonneg _) hle hp.le
    _ = (volume : Measure E).toSphere.real Set.univ := by
        simp [integral_const]

/-- **Decay at infinity.** `sphericalMoment E p → 0` as `p → +∞`. -/
theorem tendsto_sphericalMoment_atTop :
    Tendsto (sphericalMoment E) atTop (𝓝 0) := by
  have hupper : Tendsto (fun p : ℝ ↦ (volume : Measure E).toSphere.real Set.univ / p)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := (volume : Measure E).toSphere.real Set.univ)).mul
        tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ))) hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact (sphericalMoment_pos hp).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact sphericalMoment_le_toSphere_real_univ_div hp

/-- **One-dimensional evaluation.** When `Module.finrank ℝ E = 1` and `0 ≤ p`,
`sphericalMoment E p = 2 / p` (with both sides vanishing at `p = 0`). -/
theorem sphericalMoment_finrank_one (hdim : Module.finrank ℝ E = 1) {p : ℝ} (hp : 0 ≤ p) :
    sphericalMoment E p = 2 / p := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have he0 : e ≠ 0 := fun h ↦ by simp [h] at he
  have hconst : ∀ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), e⟫_ℝ| ^ p = 1 := fun θ ↦ by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim he0 (θ : E)
    have htheta : ‖(θ : E)‖ = 1 := norm_eq_of_mem_sphere θ
    have hc_abs : |c| = 1 := by
      simpa [← hc, norm_smul, Real.norm_eq_abs, he] using htheta
    have hinner : |⟪(θ : E), e⟫_ℝ| = 1 := by
      rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one, hc_abs]
    rw [hinner, Real.one_rpow]
  have harea : (volume : Measure E).toSphere.real Set.univ = 2 := by
    rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ, hdim, Nat.cast_one]
    have hpi : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    norm_num [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
    rw [ENNReal.toReal_ofReal (by positivity)]
    field_simp [hpi]
  rw [sphericalMoment_eq_integral he p]
  simp_rw [hconst, integral_const, smul_eq_mul, mul_one, harea, div_eq_inv_mul]

/-- **Second-moment identity.** In any nontrivial finite-dimensional real inner product space `E`,
`sphericalMoment E 2 = (volume : Measure E).real (Metric.ball 0 1) / 2`. -/
theorem sphericalMoment_two :
    sphericalMoment E 2 = (volume : Measure E).real (Metric.ball 0 1) / 2 := by
  let b := stdOrthonormalBasis ℝ E
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hsum : ∀ θ : Metric.sphere (0 : E) 1,
      ∑ i : Fin d, |⟪(θ : E), b i⟫_ℝ| ^ (2 : ℝ) = 1 := fun θ ↦ by
    have hsq : ∑ i : Fin d, |⟪(θ : E), b i⟫_ℝ| ^ (2 : ℝ) = ∑ i : Fin d, ‖⟪(θ : E), b i⟫_ℝ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.rpow_two, Real.norm_eq_abs]
    rw [hsq, b.sum_sq_norm_inner_left (θ : E), norm_eq_of_mem_sphere θ, one_pow]
  have hterm : ∀ i : Fin d,
      ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), b i⟫_ℝ| ^ (2 : ℝ)
        ∂(volume : Measure E).toSphere = 2 * sphericalMoment E 2 := fun i ↦ by
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [sphericalMoment_eq_integral hbi 2, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  have htot :
      (d : ℝ) * (2 * sphericalMoment E 2) = (volume : Measure E).toSphere.real Set.univ := by
    calc
      (d : ℝ) * (2 * sphericalMoment E 2)
          = ∑ i : Fin d, ∫ θ : Metric.sphere (0 : E) 1, |⟪(θ : E), b i⟫_ℝ| ^ (2 : ℝ)
            ∂(volume : Measure E).toSphere := by
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∫ θ : Metric.sphere (0 : E) 1, ∑ i : Fin d, |⟪(θ : E), b i⟫_ℝ| ^ (2 : ℝ)
            ∂(volume : Measure E).toSphere :=
          (integral_finsetSum Finset.univ fun i _ ↦
            integrable_abs_inner_rpow_sphere (b i) zero_le_two).symm
      _ = ∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ) ∂(volume : Measure E).toSphere := by
          simp_rw [hsum]
      _ = (volume : Measure E).toSphere.real Set.univ := by
          simp [integral_const]
  rw [Measure.toSphere_real_apply_univ] at htot
  have hcancel : 2 * sphericalMoment E 2 = (volume : Measure E).real (Metric.ball 0 1) := by
    apply mul_left_cancel₀ hd_ne
    simpa only [d, mul_assoc] using htot
  linarith

end SphericalMoment

section Witnesses

/-- Exact value of the spherical moment constant on `ℝ²` at exponent `p = 2`: `K_{2, 2} = π / 2`. -/
theorem sphericalMoment_two_euclideanSpace_fin_two :
    sphericalMoment (EuclideanSpace ℝ (Fin 2)) 2 = Real.pi / 2 := by
  rw [sphericalMoment_two, Measure.real_def, EuclideanSpace.volume_ball_fin_two,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Strict monotonicity check on `ℝ²`: `K_{2, 2} < K_{2, 1}`. -/
theorem sphericalMoment_two_lt_one_euclideanSpace_fin_two :
    sphericalMoment (EuclideanSpace ℝ (Fin 2)) 2 <
      sphericalMoment (EuclideanSpace ℝ (Fin 2)) 1 :=
  strictAntiOn_sphericalMoment (by norm_num) (by norm_num) (by norm_num)

/-- Negative monotonicity check on `ℝ²`: `K_{2, 1} ≤ K_{2, 2}` fails. -/
theorem not_sphericalMoment_one_le_two_euclideanSpace_fin_two :
    ¬ sphericalMoment (EuclideanSpace ℝ (Fin 2)) 1 ≤
      sphericalMoment (EuclideanSpace ℝ (Fin 2)) 2 :=
  not_le_of_gt sphericalMoment_two_lt_one_euclideanSpace_fin_two

/-- Negative dimension check: the one-dimensional value `2 / 2 = 1` does not hold in `ℝ²`. -/
theorem not_sphericalMoment_two_eq_one_euclideanSpace_fin_two :
    sphericalMoment (EuclideanSpace ℝ (Fin 2)) 2 ≠ 1 := by
  rw [sphericalMoment_two_euclideanSpace_fin_two]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  linarith

end Witnesses

end MeasureTheory
