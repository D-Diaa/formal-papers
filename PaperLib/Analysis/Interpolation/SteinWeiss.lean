module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Lebesgue
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Symmetry
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.ToLp

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Calderón–Stein–Weiss Complex Interpolation for Weighted `L^p` Spaces

This module proves the **Calderón–Stein–Weiss complex interpolation theorem** for weighted `L^p`
spaces on an arbitrary `σ`-finite measure space `(α, μ)`. For `1 ≤ p₀, p₁ < ∞`, a.e. positive and
finite `AEMeasurable` weights `w₀, w₁ : α → ℝ≥0∞`, and `θ ∈ [0, 1]`, we construct
`MeasureTheory.weightedLpCouple` inside `L¹(μ.withDensity ρ_amb)` and prove the linear isometry
`[L^{p₀}(μ.withDensity w₀), L^{p₁}(μ.withDensity w₁)]_θ ≃ₗᵢ[ℂ] L^{p_θ}(μ.withDensity w_θ)`
commuting with the canonical ambient embeddings.

## Main declarations

- `MeasureTheory.interpExponent`, `MeasureTheory.steinWeissWeight`,
  `MeasureTheory.sigmaFiniteDensity`, `MeasureTheory.weightedLpAmbientDensity`,
  `MeasureTheory.weightedLpCouple`, `MeasureTheory.weightedLpAmbientEmbed`.
- `MeasureTheory.weightedLpComplexMethodIsometry`,
  `MeasureTheory.weightedLpAmbientEmbed_weightedLpComplexMethodIsometry`,
  `MeasureTheory.sumSpaceEmbed_toSum_weightedLpComplexMethodIsometry_symm`.
- `MeasureTheory.interpExponent_two_four_half`,
  `MeasureTheory.exists_nontrivial_weightedLpComplexMethod_norm_eq_two`.
-/

public noncomputable section

open Complex Filter Set Topology
open TauCeti.CompatibleCouple (ComplexMethodSpace)
open scoped ENNReal NNReal ZeroAtInfty

namespace MeasureTheory

/-! ### 1. Interpolated Exponents and Stein–Weiss Weights -/

section ExponentWeight
/-- The Calderón–Riesz–Thorin interpolated exponent `p_θ = ((1 - θ) / p₀ + θ / p₁)⁻¹`. -/
def interpExponent (p₀ p₁ θ : ℝ) : ℝ := ((1 - θ) / p₀ + θ / p₁)⁻¹
theorem interpExponent_def (p₀ p₁ θ : ℝ) :
    interpExponent p₀ p₁ θ = ((1 - θ) / p₀ + θ / p₁)⁻¹ := by rfl
@[simp, grind =] theorem inv_interpExponent (p₀ p₁ θ : ℝ) :
    (interpExponent p₀ p₁ θ)⁻¹ = (1 - θ) / p₀ + θ / p₁ := by rw [interpExponent_def, inv_inv]
@[simp, grind =] theorem interpExponent_zero (p₀ p₁ : ℝ) : interpExponent p₀ p₁ 0 = p₀ := by
  simp [interpExponent]
@[simp, grind =] theorem interpExponent_one (p₀ p₁ : ℝ) : interpExponent p₀ p₁ 1 = p₁ := by
  simp [interpExponent]
/-- For positive `p₀, p₁` and `θ ∈ [0, 1]`, the interpolated exponent `p_θ` is positive. -/
theorem interpExponent_pos {p₀ p₁ θ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hθ : θ ∈ Icc 0 1) :
    0 < interpExponent p₀ p₁ θ := by
  rw [interpExponent, inv_pos]; rcases eq_or_lt_of_le hθ.1 with rfl | hθp
  · positivity
  · exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.2 hθ.2) hp₀.le) (div_pos hθp hp₁)
/-- For `1 ≤ p₀, p₁` and `θ ∈ [0, 1]`, the interpolated exponent satisfies `1 ≤ p_θ`. -/
theorem one_le_interpExponent {p₀ p₁ θ : ℝ} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ : θ ∈ Icc 0 1) :
    1 ≤ interpExponent p₀ p₁ θ := by
  have hpos := interpExponent_pos (zero_lt_one.trans_le hp₀) (zero_lt_one.trans_le hp₁) hθ
  rw [interpExponent, inv_pos] at hpos; rw [interpExponent, one_le_inv₀ hpos]
  linarith [div_le_self (sub_nonneg.2 hθ.2) hp₀, div_le_self hθ.1 hp₁]
/-- Typeclass helper supplying `Fact (1 ≤ ENNReal.ofReal (interpExponent p₀ p₁ θ))`. -/
theorem fact_one_le_ofReal_interpExponent {p₀ p₁ θ : ℝ} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hθ : θ ∈ Icc 0 1) : Fact (1 ≤ ENNReal.ofReal (interpExponent p₀ p₁ θ)) :=
  ⟨ENNReal.one_le_ofReal.2 (one_le_interpExponent hp₀ hp₁ hθ)⟩
/-- The Stein–Weiss weight `w_θ(x) = (w₀(x) ^ ((1 - θ) / p₀) * w₁(x) ^ (θ / p₁)) ^ p_θ`. -/
def steinWeissWeight {α : Type*} (p₀ p₁ θ : ℝ) (w₀ w₁ : α → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  (w₀ x ^ ((1 - θ) / p₀) * w₁ x ^ (θ / p₁)) ^ interpExponent p₀ p₁ θ
theorem steinWeissWeight_def {α : Type*} (p₀ p₁ θ : ℝ) (w₀ w₁ : α → ℝ≥0∞) (x : α) :
    steinWeissWeight p₀ p₁ θ w₀ w₁ x =
      (w₀ x ^ ((1 - θ) / p₀) * w₁ x ^ (θ / p₁)) ^ interpExponent p₀ p₁ θ := by rfl
/-- The `1 / p_θ`-th power of the Stein–Weiss weight is `w₀ ^ ((1 - θ) / p₀) * w₁ ^ (θ / p₁)`. -/
theorem steinWeissWeight_rpow_inv {α : Type*} {p₀ p₁ θ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hθ : θ ∈ Icc 0 1) (w₀ w₁ : α → ℝ≥0∞) (x : α) :
    steinWeissWeight p₀ p₁ θ w₀ w₁ x ^ (1 / interpExponent p₀ p₁ θ) =
      w₀ x ^ ((1 - θ) / p₀) * w₁ x ^ (θ / p₁) := by
  rw [steinWeissWeight, ← ENNReal.rpow_mul,
    mul_one_div_cancel (interpExponent_pos hp₀ hp₁ hθ).ne', ENNReal.rpow_one]
/-- The Stein–Weiss weight of `AEMeasurable` weights is `AEMeasurable`. -/
theorem aemeasurable_steinWeissWeight {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p₀ p₁ θ : ℝ} {w₀ w₁ : α → ℝ≥0∞} (hw₀ : AEMeasurable w₀ μ) (hw₁ : AEMeasurable w₁ μ) :
    AEMeasurable (steinWeissWeight p₀ p₁ θ w₀ w₁) μ :=
  ((hw₀.pow_const _).mul (hw₁.pow_const _)).pow_const _
/-- The Stein–Weiss weight of a.e. positive and finite weights is a.e. positive and finite. -/
theorem ae_pos_lt_top_steinWeissWeight {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p₀ p₁ θ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hθ : θ ∈ Icc 0 1) {w₀ w₁ : α → ℝ≥0∞}
    (hw₀ : ∀ᵐ x ∂μ, 0 < w₀ x ∧ w₀ x < ⊤) (hw₁ : ∀ᵐ x ∂μ, 0 < w₁ x ∧ w₁ x < ⊤) :
    ∀ᵐ x ∂μ, 0 < steinWeissWeight p₀ p₁ θ w₀ w₁ x ∧ steinWeissWeight p₀ p₁ θ w₀ w₁ x < ⊤ := by
  filter_upwards [hw₀, hw₁] with x hx₀ hx₁
  have h0t := ENNReal.rpow_lt_top_of_nonneg (div_nonneg (sub_nonneg.2 hθ.2) hp₀.le) hx₀.2.ne
  have h1t := ENNReal.rpow_lt_top_of_nonneg (div_nonneg hθ.1 hp₁.le) hx₁.2.ne
  have hm := ENNReal.mul_ne_top h0t.ne h1t.ne
  exact ⟨ENNReal.rpow_pos (ENNReal.mul_pos (ENNReal.rpow_pos hx₀.1 hx₀.2.ne).ne'
      (ENNReal.rpow_pos hx₁.1 hx₁.2.ne).ne') hm,
    ENNReal.rpow_lt_top_of_nonneg (interpExponent_pos hp₀ hp₁ hθ).le hm⟩
end ExponentWeight

/-! ### 2. `σ`-Finite Ambient Density, Weighted `L^p` Embeddings, and `weightedLpCouple` -/

section AmbientCouple
variable {α : Type*} [MeasurableSpace α]
/-- Strictly positive measurable density `ρ : α → ℝ≥0∞` on a `σ`-finite space with
`0 < ρ x ≤ 1` and `∫⁻ x, ρ x ∂μ ≤ 1`. -/
def sigmaFiniteDensity (μ : Measure α) [SigmaFinite μ] (x : α) : ℝ≥0∞ :=
  ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μ (spanningSets μ n) + 1)⁻¹ *
    (spanningSets μ n).indicator 1 x
theorem sigmaFiniteDensity_def (μ : Measure α) [SigmaFinite μ] (x : α) :
    sigmaFiniteDensity μ x = ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) *
      (μ (spanningSets μ n) + 1)⁻¹ * (spanningSets μ n).indicator 1 x := by rfl
theorem measurable_sigmaFiniteDensity (μ : Measure α) [SigmaFinite μ] :
    Measurable (sigmaFiniteDensity μ) := Measurable.tsum fun n ↦
  measurable_const.mul (measurable_const.indicator (measurableSet_spanningSets μ n))
theorem sigmaFiniteDensity_pos (μ : Measure α) [SigmaFinite μ] (x : α) :
    0 < sigmaFiniteDensity μ x := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
  have hle := le_tsum (f := fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1) *
    (μ (spanningSets μ k) + 1)⁻¹ * (spanningSets μ k).indicator 1 x) n
  rw [indicator_of_mem hn, Pi.one_apply, mul_one] at hle
  exact lt_of_lt_of_le (ENNReal.mul_pos (pow_ne_zero _ (by simp)) (ENNReal.inv_ne_zero.2
    (ENNReal.add_ne_top.2 ⟨(measure_spanningSets_lt_top μ n).ne, by simp⟩))) hle
private theorem tsum_inv_two_pow_succ : ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)
theorem sigmaFiniteDensity_le_one (μ : Measure α) [SigmaFinite μ] (x : α) :
    sigmaFiniteDensity μ x ≤ 1 := (tsum_le_tsum fun n ↦ (mul_le_mul' (mul_le_mul_right
  (ENNReal.inv_le_one.2 le_add_self) _) (indicator_le_self' (fun _ _ ↦ zero_le_one) x)).trans_eq
  (by simp)).trans_eq tsum_inv_two_pow_succ
theorem lintegral_sigmaFiniteDensity_le_one (μ : Measure α) [SigmaFinite μ] :
    ∫⁻ x, sigmaFiniteDensity μ x ∂μ ≤ 1 := by
  rw [show (∫⁻ x, sigmaFiniteDensity μ x ∂μ) = ∑' n : ℕ, ∫⁻ x, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) *
      (μ (spanningSets μ n) + 1)⁻¹ * (spanningSets μ n).indicator 1 x ∂μ from lintegral_tsum fun n ↦
    (measurable_const.mul (measurable_one.indicator (measurableSet_spanningSets μ n))).aemeasurable]
  refine (tsum_le_tsum fun n ↦ ?_).trans_eq tsum_inv_two_pow_succ
  rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_spanningSets μ n)),
    lintegral_indicator_one (measurableSet_spanningSets μ n), mul_assoc]
  exact (mul_le_mul_right ((mul_le_mul_right (le_self_add : μ (spanningSets μ n) ≤ _) _).trans
    (ENNReal.inv_mul_le_one _)) _).trans_eq (mul_one _)
/-- Ambient density `ρ_amb(x) = min (ρ x) (min (w₀ x ^ (1/p₀) * ρ x ^ (1 - 1/p₀))
(w₁ x ^ (1/p₁) * ρ x ^ (1 - 1/p₁)))` embedding `L^{p₀}(w₀)`, `L^{p₁}(w₁)`, and `L^{p_θ}(w_θ)`
contractively and injectively into `L¹(μ.withDensity ρ_amb)`. -/
def weightedLpAmbientDensity (μ : Measure α) [SigmaFinite μ] (p₀ p₁ : ℝ)
    (w₀ w₁ : α → ℝ≥0∞) (x : α) : ℝ≥0∞ := min (sigmaFiniteDensity μ x)
  (min (w₀ x ^ (1 / p₀) * sigmaFiniteDensity μ x ^ (1 - 1 / p₀))
    (w₁ x ^ (1 / p₁) * sigmaFiniteDensity μ x ^ (1 - 1 / p₁)))
theorem weightedLpAmbientDensity_def (μ : Measure α) [SigmaFinite μ] (p₀ p₁ : ℝ)
    (w₀ w₁ : α → ℝ≥0∞) (x : α) : weightedLpAmbientDensity μ p₀ p₁ w₀ w₁ x =
      min (sigmaFiniteDensity μ x) (min (w₀ x ^ (1 / p₀) * sigmaFiniteDensity μ x ^ (1 - 1 / p₀))
        (w₁ x ^ (1 / p₁) * sigmaFiniteDensity μ x ^ (1 - 1 / p₁))) := by rfl
theorem aemeasurable_weightedLpAmbientDensity (μ : Measure α) [SigmaFinite μ] {p₀ p₁ : ℝ}
    {w₀ w₁ : α → ℝ≥0∞} (hw₀ : AEMeasurable w₀ μ) (hw₁ : AEMeasurable w₁ μ) :
    AEMeasurable (weightedLpAmbientDensity μ p₀ p₁ w₀ w₁) μ :=
  (measurable_sigmaFiniteDensity μ).aemeasurable.min
    (((hw₀.pow_const _).mul ((measurable_sigmaFiniteDensity μ).aemeasurable.pow_const _)).min
      ((hw₁.pow_const _).mul ((measurable_sigmaFiniteDensity μ).aemeasurable.pow_const _)))
theorem ae_pos_lt_top_weightedLpAmbientDensity (μ : Measure α) [SigmaFinite μ] {p₀ p₁ : ℝ}
    {w₀ w₁ : α → ℝ≥0∞} (hw₀ : ∀ᵐ x ∂μ, 0 < w₀ x ∧ w₀ x < ⊤)
    (hw₁ : ∀ᵐ x ∂μ, 0 < w₁ x ∧ w₁ x < ⊤) :
    ∀ᵐ x ∂μ, 0 < weightedLpAmbientDensity μ p₀ p₁ w₀ w₁ x ∧
      weightedLpAmbientDensity μ p₀ p₁ w₀ w₁ x < ⊤ := by
  filter_upwards [hw₀, hw₁] with x hx₀ hx₁
  have hρp := sigmaFiniteDensity_pos μ x
  have hρt := (sigmaFiniteDensity_le_one μ x).trans_lt ENNReal.one_lt_top
  exact ⟨lt_min hρp (lt_min (ENNReal.mul_pos (ENNReal.rpow_pos hx₀.1 hx₀.2.ne).ne'
      (ENNReal.rpow_pos hρp hρt.ne).ne') (ENNReal.mul_pos (ENNReal.rpow_pos hx₁.1 hx₁.2.ne).ne'
      (ENNReal.rpow_pos hρp hρt.ne).ne')), (min_le_left _ _).trans_lt hρt⟩
theorem weightedLpAmbientDensity_le_fst (μ : Measure α) [SigmaFinite μ] (p₀ p₁ : ℝ)
    (w₀ w₁ : α → ℝ≥0∞) (x : α) : weightedLpAmbientDensity μ p₀ p₁ w₀ w₁ x ≤
      w₀ x ^ (1 / p₀) * sigmaFiniteDensity μ x ^ (1 - 1 / p₀) :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem weightedLpAmbientDensity_le_snd (μ : Measure α) [SigmaFinite μ] (p₀ p₁ : ℝ)
    (w₀ w₁ : α → ℝ≥0∞) (x : α) : weightedLpAmbientDensity μ p₀ p₁ w₀ w₁ x ≤
      w₁ x ^ (1 / p₁) * sigmaFiniteDensity μ x ^ (1 - 1 / p₁) :=
  (min_le_right _ _).trans (min_le_right _ _)
theorem weightedLpAmbientDensity_le_interp (μ : Measure α) [SigmaFinite μ] {p₀ p₁ θ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hθ : θ ∈ Icc 0 1) (w₀ w₁ : α → ℝ≥0∞) (x : α) :
    weightedLpAmbientDensity μ p₀ p₁ w₀ w₁ x ≤
      steinWeissWeight p₀ p₁ θ w₀ w₁ x ^ (1 / interpExponent p₀ p₁ θ) *
        sigmaFiniteDensity μ x ^ (1 - 1 / interpExponent p₀ p₁ θ) := by
  let d := weightedLpAmbientDensity μ p₀ p₁ w₀ w₁ x; have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  calc d = d ^ (1 - θ) * d ^ θ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ h1θ hθ.1, sub_add_cancel, ENNReal.rpow_one]
    _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow (weightedLpAmbientDensity_le_fst μ ..) h1θ)
        (ENNReal.rpow_le_rpow (weightedLpAmbientDensity_le_snd μ ..) hθ.1)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ hθ.1,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_eq_div, one_div_mul_eq_div, mul_mul_mul_comm,
        ← steinWeissWeight_rpow_inv hp₀ hp₁ hθ,
        ← ENNReal.rpow_add _ _ (sigmaFiniteDensity_pos μ x).ne'
          ((sigmaFiniteDensity_le_one μ x).trans_lt ENNReal.one_lt_top).ne]
      congr 2; rw [one_div (interpExponent p₀ p₁ θ), inv_interpExponent]; ring
private theorem ae_withDensity_iff_of_pos {μ : Measure α} {w : α → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ⊤) {P : α → Prop} :
    (∀ᵐ x ∂μ.withDensity w, P x) ↔ ∀ᵐ x ∂μ, P x := by
  rw [ae_withDensity_iff' hw_meas]
  exact ⟨fun h ↦ by filter_upwards [h, hw_pos] with x hx hp using hx hp.1.ne',
    fun h ↦ by filter_upwards [h] with x hx _ using hx⟩
private theorem ac_withDensity_of_pos {μ : Measure α} {w : α → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ⊤) :
    μ ≪ μ.withDensity w := fun s hs ↦ by
  have h : ∀ᵐ x ∂μ.withDensity w, x ∉ s := ae_iff.2 (by simpa using hs)
  rw [ae_withDensity_iff_of_pos hw_meas hw_pos] at h; simpa [ae_iff] using h
private theorem eLpNorm_withDensity_ofReal {μ : Measure α} {w : α → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) {p : ℝ} (hp : 0 < p) {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) (μ.withDensity w) = (∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
      (hf.mono_ac (withDensity_absolutelyContinuous μ w)), ENNReal.toReal_ofReal hp.le,
    lintegral_withDensity_eq_lintegral_mul₀ hw_meas (hf.eNorm.pow_const p)]
  exact congrArg (· ^ (1 / p)) (lintegral_congr fun x ↦ mul_comm _ _)
private theorem lintegral_enorm_mul_rpow_le {ν : Measure α} {p : ℝ} (hp : 1 ≤ p)
    {w η : α → ℝ≥0∞} (hw_meas : AEMeasurable w ν) (hη_meas : AEMeasurable η ν)
    (hη_le : ∫⁻ x, η x ∂ν ≤ 1) {f : α → ℂ} (hf : AEStronglyMeasurable f ν) :
    ∫⁻ x, (‖f x‖ₑ * w x ^ (1 / p)) * η x ^ (1 - 1 / p) ∂ν ≤
      (∫⁻ x, ‖f x‖ₑ ^ p * w x ∂ν) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le hp with rfl | hpgt
  · simp
  · let q : ℝ := p / (p - 1); have hq_pos : 0 < q := div_pos hp_pos (sub_pos.2 hpgt)
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.holderConjugate_iff (q := q) |>.2
      ⟨hpgt, by dsimp only [q]; field_simp; ring⟩)
      (hf.eNorm.mul (hw_meas.pow_const _)) (hη_meas.pow_const _)).trans ?_
    rw [show (∫⁻ x, ((fun y ↦ ‖f y‖ₑ) * fun y ↦ w y ^ (1 / p)) x ^ p ∂ν) ^ (1 / p) =
        (∫⁻ x, ‖f x‖ₑ ^ p * w x ∂ν) ^ (1 / p) from congrArg (· ^ (1 / p)) <| lintegral_congr fun x ↦
      by simp only [Pi.mul_apply]; rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]]
    refine (mul_le_mul_right ?_ _).trans_eq (mul_one _)
    simp_rw [← ENNReal.rpow_mul, show (1 - 1 / p) * q = 1 by dsimp only [q]; field_simp,
      ENNReal.rpow_one]
    exact (ENNReal.rpow_le_rpow hη_le (one_div_nonneg.2 hq_pos.le)).trans_eq (ENNReal.one_rpow _)
private theorem eLpNorm_one_ambient_le {μ : Measure α} [SigmaFinite μ] {p : ℝ} (hp : 1 ≤ p)
    {w ρ_amb : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hρ_meas : AEMeasurable ρ_amb μ)
    (hle : ∀ᵐ x ∂μ, ρ_amb x ≤ w x ^ (1 / p) * sigmaFiniteDensity μ x ^ (1 - 1 / p))
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 1 (μ.withDensity ρ_amb) ≤ eLpNorm f (ENNReal.ofReal p) (μ.withDensity w) := by
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.mono_ac (withDensity_absolutelyContinuous μ ρ_amb)),
    lintegral_withDensity_eq_lintegral_mul₀ hρ_meas hf.eNorm,
    eLpNorm_withDensity_ofReal hw_meas (zero_lt_one.trans_le hp) hf]
  exact (lintegral_mono_ae (hle.mono fun x hx ↦ (mul_le_mul_left hx _).trans_eq
    (by simp; ring))).trans (lintegral_enorm_mul_rpow_le hp hw_meas
      (measurable_sigmaFiniteDensity μ).aemeasurable (lintegral_sigmaFiniteDensity_le_one μ) hf)
private theorem fact_pos {p : ℝ} [hp : Fact (1 ≤ ENNReal.ofReal p)] : 0 < p :=
  zero_lt_one.trans_le (ENNReal.one_le_ofReal.1 hp.out)
section AmbientEmbed
variable (μ : Measure α) [SigmaFinite μ] {p : ℝ} [hp : Fact (1 ≤ ENNReal.ofReal p)]
  {w ρ_amb : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ⊤)
  (hρ_meas : AEMeasurable ρ_amb μ) (hρ_pos : ∀ᵐ x ∂μ, 0 < ρ_amb x ∧ ρ_amb x < ⊤)
  (hle : ∀ᵐ x ∂μ, ρ_amb x ≤ w x ^ (1 / p) * sigmaFiniteDensity μ x ^ (1 - 1 / p))
private def weightedLpToAmbientCLM :
    Lp ℂ (ENNReal.ofReal p) (μ.withDensity w) →L[ℂ] Lp ℂ 1 (μ.withDensity ρ_amb) := by
  have hmem (f : Lp ℂ (ENNReal.ofReal p) (μ.withDensity w)) :
      MemLp (f : α → ℂ) 1 (μ.withDensity ρ_amb) := (eLpNorm_one_ambient_le
    (ENNReal.one_le_ofReal.1 hp.out) hw_meas hρ_meas hle ((Lp.aestronglyMeasurable f).mono_ac
      (ac_withDensity_of_pos hw_meas hw_pos))).trans_lt (Lp.eLpNorm_lt_top f)
  refine LinearMap.mkContinuous ⟨⟨fun f ↦ (hmem f).toLp f, fun f g ↦ Lp.ext <| by
      filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add ((hmem f).toLp f) ((hmem g).toLp g),
        (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, (ae_withDensity_iff_of_pos hρ_meas hρ_pos).2
          ((ae_withDensity_iff_of_pos hw_meas hw_pos).1 (Lp.coeFn_add f g))]
        with x h1 h2 h3 h4 h5; rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]⟩,
    fun c f ↦ Lp.ext <| by
      filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp f),
        (hmem f).coeFn_toLp, (ae_withDensity_iff_of_pos hρ_meas hρ_pos).2
          ((ae_withDensity_iff_of_pos hw_meas hw_pos).1 (Lp.coeFn_smul c f))] with x h1 h2 h3 h4
      rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]⟩ 1 fun f ↦ by
    rw [one_mul]; change ‖(hmem f).toLp f‖ ≤ ‖f‖; rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_; rw [eLpNorm_congr_ae (hmem f).coeFn_toLp]
    exact eLpNorm_one_ambient_le (ENNReal.one_le_ofReal.1 hp.out) hw_meas hρ_meas hle
      ((Lp.aestronglyMeasurable f).mono_ac (ac_withDensity_of_pos hw_meas hw_pos))
private theorem coeFn_weightedLpToAmbientCLM (f : Lp ℂ (ENNReal.ofReal p) (μ.withDensity w)) :
    (weightedLpToAmbientCLM μ hw_meas hw_pos hρ_meas hρ_pos hle f : α → ℂ) =ᵐ[μ] (f : α → ℂ) :=
  (ae_withDensity_iff_of_pos hρ_meas hρ_pos).1 <| MemLp.coeFn_toLp <| (eLpNorm_one_ambient_le
    (ENNReal.one_le_ofReal.1 hp.out) hw_meas hρ_meas hle ((Lp.aestronglyMeasurable f).mono_ac
      (ac_withDensity_of_pos hw_meas hw_pos))).trans_lt (Lp.eLpNorm_lt_top f)
private theorem weightedLpToAmbientCLM_injective :
    Function.Injective (weightedLpToAmbientCLM μ hw_meas hw_pos hρ_meas hρ_pos hle) := fun f g h ↦
  Lp.ext <| (ae_withDensity_iff_of_pos hw_meas hw_pos).2 <| by
    filter_upwards [coeFn_weightedLpToAmbientCLM μ hw_meas hw_pos hρ_meas hρ_pos hle f,
      coeFn_weightedLpToAmbientCLM μ hw_meas hw_pos hρ_meas hρ_pos hle g] with x hf hg
    rw [← hf, ← hg, h]
end AmbientEmbed
section CoupleDefs
variable (μ : Measure α) [SigmaFinite μ] {p₀ p₁ θ : ℝ}
  [hp₀ : Fact (1 ≤ ENNReal.ofReal p₀)] [hp₁ : Fact (1 ≤ ENNReal.ofReal p₁)] {w₀ w₁ : α → ℝ≥0∞}
  (hw₀_meas : AEMeasurable w₀ μ) (hw₀_pos : ∀ᵐ x ∂μ, 0 < w₀ x ∧ w₀ x < ⊤)
  (hw₁_meas : AEMeasurable w₁ μ) (hw₁_pos : ∀ᵐ x ∂μ, 0 < w₁ x ∧ w₁ x < ⊤)
/-- The compatible couple `(L^{p₀}(μ.withDensity w₀), L^{p₁}(μ.withDensity w₁))` embedded
contractively and injectively into `L¹(μ.withDensity ρ_amb)`. -/
def weightedLpCouple : TauCeti.CompatibleCouple ℂ (Lp ℂ (ENNReal.ofReal p₀) (μ.withDensity w₀))
    (Lp ℂ (ENNReal.ofReal p₁) (μ.withDensity w₁))
    (Lp ℂ 1 (μ.withDensity (weightedLpAmbientDensity μ p₀ p₁ w₀ w₁))) where
  embed₀ := weightedLpToAmbientCLM μ hw₀_meas hw₀_pos
    (aemeasurable_weightedLpAmbientDensity μ hw₀_meas hw₁_meas)
    (ae_pos_lt_top_weightedLpAmbientDensity μ hw₀_pos hw₁_pos)
    (Eventually.of_forall (weightedLpAmbientDensity_le_fst μ p₀ p₁ w₀ w₁))
  embed₁ := weightedLpToAmbientCLM μ hw₁_meas hw₁_pos
    (aemeasurable_weightedLpAmbientDensity μ hw₀_meas hw₁_meas)
    (ae_pos_lt_top_weightedLpAmbientDensity μ hw₀_pos hw₁_pos)
    (Eventually.of_forall (weightedLpAmbientDensity_le_snd μ p₀ p₁ w₀ w₁))
  embed₀_injective := weightedLpToAmbientCLM_injective μ hw₀_meas hw₀_pos _ _ _
  embed₁_injective := weightedLpToAmbientCLM_injective μ hw₁_meas hw₁_pos _ _ _
private theorem coeFn_weightedLpCouple_embed₀ (f : Lp ℂ (ENNReal.ofReal p₀) (μ.withDensity w₀)) :
    ((weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
      hw₀_meas hw₀_pos hw₁_meas hw₁_pos).embed₀ f : α → ℂ) =ᵐ[μ] (f : α → ℂ) := by
  dsimp only [weightedLpCouple]; exact coeFn_weightedLpToAmbientCLM ..
private theorem coeFn_weightedLpCouple_embed₁ (f : Lp ℂ (ENNReal.ofReal p₁) (μ.withDensity w₁)) :
    ((weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
      hw₀_meas hw₀_pos hw₁_meas hw₁_pos).embed₁ f : α → ℂ) =ᵐ[μ] (f : α → ℂ) := by
  dsimp only [weightedLpCouple]; exact coeFn_weightedLpToAmbientCLM ..
/-- The canonical contractive injective embedding of `L^{p_θ}(μ.withDensity w_θ)` into
`L¹(μ.withDensity ρ_amb)`. -/
def weightedLpAmbientEmbed [Fact (1 ≤ ENNReal.ofReal (interpExponent p₀ p₁ θ))] (hθ : θ ∈ Icc 0 1) :
    Lp ℂ (ENNReal.ofReal (interpExponent p₀ p₁ θ))
      (μ.withDensity (steinWeissWeight p₀ p₁ θ w₀ w₁)) →L[ℂ]
      Lp ℂ 1 (μ.withDensity (weightedLpAmbientDensity μ p₀ p₁ w₀ w₁)) :=
  weightedLpToAmbientCLM μ (aemeasurable_steinWeissWeight hw₀_meas hw₁_meas)
    (ae_pos_lt_top_steinWeissWeight fact_pos fact_pos hθ hw₀_pos hw₁_pos)
    (aemeasurable_weightedLpAmbientDensity μ hw₀_meas hw₁_meas)
    (ae_pos_lt_top_weightedLpAmbientDensity μ hw₀_pos hw₁_pos)
    (Eventually.of_forall (weightedLpAmbientDensity_le_interp μ fact_pos fact_pos hθ w₀ w₁))
theorem weightedLpAmbientEmbed_injective [Fact (1 ≤ ENNReal.ofReal (interpExponent p₀ p₁ θ))]
    (hθ : θ ∈ Icc 0 1) : Function.Injective (weightedLpAmbientEmbed μ (p₀ := p₀) (p₁ := p₁)
      hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ) :=
  weightedLpToAmbientCLM_injective (p := interpExponent p₀ p₁ θ) μ
    (aemeasurable_steinWeissWeight hw₀_meas hw₁_meas) _ _ _ _
theorem coeFn_weightedLpAmbientEmbed [Fact (1 ≤ ENNReal.ofReal (interpExponent p₀ p₁ θ))]
    (hθ : θ ∈ Icc 0 1) (f : Lp ℂ (ENNReal.ofReal (interpExponent p₀ p₁ θ))
      (μ.withDensity (steinWeissWeight p₀ p₁ θ w₀ w₁))) : (weightedLpAmbientEmbed μ (p₀ := p₀)
      (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ f : α → ℂ) =ᵐ[μ] (f : α → ℂ) :=
  coeFn_weightedLpToAmbientCLM (p := interpExponent p₀ p₁ θ) μ
    (aemeasurable_steinWeissWeight hw₀_meas hw₁_meas) _ _ _ _ f
end CoupleDefs
end AmbientCouple

/-! ### 3. Analytic Exponential Families on Bounded Finite-Measure Sets -/

section AnalyticFamilies
private def swGaussian (ε θ : ℝ) (z : ℂ) : ℂ := Complex.exp ((ε : ℂ) * (z - (θ : ℂ)) ^ 2)
private theorem norm_swGaussian (ε θ : ℝ) (z : ℂ) :
    ‖swGaussian ε θ z‖ = Real.exp (ε * ((z.re - θ) ^ 2 - z.im ^ 2)) := by
  rw [swGaussian, Complex.norm_exp]; congr 1; simp [sq]
private theorem norm_swGaussian_le {ε : ℝ} (hε : 0 ≤ ε) {θ : ℝ} (hθ : θ ∈ Icc 0 1) {z : ℂ}
    (hz : z.re ∈ Icc 0 1) : ‖swGaussian ε θ z‖ ≤ Real.exp ε := by
  rw [norm_swGaussian]; refine Real.exp_le_exp.2 (mul_le_of_le_one_right hε ?_)
  have h1 : (z.re - θ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (z.re - θ)).2
    (abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩)
  nlinarith [sq_nonneg z.im]
private theorem tendsto_norm_swGaussian {ε : ℝ} (hε : 0 < ε) (θ a : ℝ) :
    Tendsto (fun t : ℝ ↦ ‖swGaussian ε θ ((a : ℂ) + (t : ℂ) * I)‖) (cocompact ℝ) (𝓝 0) := by
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) (cocompact ℝ) atTop := ((tendsto_pow_atTop
    two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr fun _ ↦ by simp
  exact (Real.tendsto_exp_atBot.comp ((tendsto_atBot_add_const_left _ ((a - θ) ^ 2)
    (tendsto_neg_atTop_atBot.comp hsq)).const_mul_atBot hε)).congr fun t ↦ by
    simp [norm_swGaussian, sub_eq_add_neg]
private theorem norm_mul_exp_real_le {c z : ℂ} {b Mc Mb : ℝ} (hMc : 0 ≤ Mc)
    (hc : ‖c‖ ≤ Mc) (hb : |b| ≤ Mb) :
    ‖c * Complex.exp (z * (b : ℂ))‖ ≤ Mc * Real.exp (|z.re| * Mb) := by
  rw [norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul hc (Real.exp_le_exp.2 ((le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)))) (Real.exp_pos _).le hMc
private theorem differentiable_of_exp_taylor {α B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {E : Set α} {c : α → ℂ} {b : α → ℝ} {Mc Mb K : ℝ} (hMc : 0 ≤ Mc) (hMb : 0 ≤ Mb)
    (hc_bd : ∀ x ∈ E, ‖c x‖ ≤ Mc) (hb_bd : ∀ x ∈ E, |b x| ≤ Mb) (hK : 0 ≤ K) (F F' : ℂ → B)
    (hrem : ∀ z w, ‖w‖ * Mb ≤ 1 → ∀ M, 0 ≤ M → (∀ x ∈ E, ‖c x * Complex.exp (z * (b x : ℂ)) *
        (Complex.exp (w * (b x : ℂ)) - 1 - w * (b x : ℂ))‖ ≤ M) →
      ‖F (z + w) - F z - w • F' z‖ ≤ K * M) : Differentiable ℂ F := fun z ↦ by
  refine HasDerivAt.differentiableAt (f' := F' z) (hasDerivAt_iff_isLittleO_nhds_zero.2
    (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_))
  set C := K * (Mc * Real.exp (|z.re| * Mb) * Mb ^ 2); have hC1 : 0 < C + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.2 (show 0 < Mb + 1 by linarith)),
    Metric.ball_mem_nhds (0 : ℂ) (div_pos hε hC1)] with w hw1 hw2
  rw [Metric.mem_ball, dist_zero_right] at hw1 hw2
  have hwMb : ‖w‖ * Mb ≤ 1 := by
    have := (mul_le_mul_of_nonneg_right hw1.le (show 0 ≤ Mb + 1 by linarith)).trans_eq
      (inv_mul_cancel₀ (by linarith)); nlinarith [norm_nonneg w]
  have hq : ‖F (z + w) - F z - w • F' z‖ ≤ C * ‖w‖ ^ 2 :=
    (hrem z w hwMb (Mc * Real.exp (|z.re| * Mb) * Mb ^ 2 * ‖w‖ ^ 2) (by positivity) fun x hx ↦ by
      have hwb : ‖w * (b x : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hb_bd x hx) (norm_nonneg w)).trans hwMb
      have hexp := Complex.norm_exp_sub_one_sub_id_le hwb
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_comm (‖w‖ ^ 2)] at hexp
      rw [norm_mul]; exact (mul_le_mul (norm_mul_exp_real_le hMc (hc_bd x hx) (hb_bd x hx))
        (hexp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb_bd x hx) 2)
          (sq_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans_eq (by ring)
  have h2 : (C + 1) * ‖w‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left hw2.le hC1.le).trans_eq (mul_div_cancel₀ _ hC1.ne')
  exact hq.trans (by nlinarith [norm_nonneg w])
variable {α : Type*} [MeasurableSpace α]
private theorem stronglyMeasurable_mul_exp {c : α → ℂ} (hc : StronglyMeasurable c)
    {b : α → ℝ} (hb : Measurable b) (z : ℂ) :
    StronglyMeasurable (fun x ↦ c x * Complex.exp (z * (b x : ℂ))) :=
  hc.mul (Complex.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul
    (Complex.continuous_ofReal.comp_stronglyMeasurable hb.stronglyMeasurable)))
private theorem stronglyMeasurable_exp_taylor {c : α → ℂ} (hc : StronglyMeasurable c)
    {b : α → ℝ} (hb : Measurable b) (z w : ℂ) : StronglyMeasurable fun x ↦
      c x * Complex.exp (z * (b x : ℂ)) * (Complex.exp (w * (b x : ℂ)) - 1 - w * (b x : ℂ)) :=
  let hwb := stronglyMeasurable_const.mul
    (Complex.continuous_ofReal.comp_stronglyMeasurable hb.stronglyMeasurable)
  (stronglyMeasurable_mul_exp hc hb z).mul
    (((Complex.continuous_exp.comp_stronglyMeasurable hwb).sub stronglyMeasurable_const).sub hwb)
private theorem memLp_indicator_bound {ν : Measure α} {p : ℝ} [hp : Fact (1 ≤ ENNReal.ofReal p)]
    {E : Set α} (hEm : MeasurableSet E) (hEfin : ν E < ⊤) {g : α → ℂ}
    (hg_meas : StronglyMeasurable g) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x ∈ E, ‖g x‖ ≤ M) :
    MemLp (E.indicator g) (ENNReal.ofReal p) ν ∧
      eLpNorm (E.indicator g) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal M * (ν E) ^ (1 / p) := by
  have hp_pos : 0 < p := fact_pos
  have hle : eLpNorm (E.indicator g) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal M * (ν E) ^ (1 / p) := by
    rw [← show eLpNorm (E.indicator (fun _ ↦ (M : ℂ))) (ENNReal.ofReal p) ν =
        ENNReal.ofReal M * (ν E) ^ (1 / p) by
      rw [eLpNorm_indicator_const hEm.nullMeasurableSet (ENNReal.ofReal_pos.2 hp_pos).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hM]]
    exact eLpNorm_mono (hg_meas.indicator hEm).aestronglyMeasurable fun x ↦ by
      by_cases hx : x ∈ E
      · simpa [indicator_of_mem hx, Real.norm_of_nonneg hM] using hbound x hx
      · simp [indicator_of_notMem hx]
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp_pos.le) hEfin.ne)), hle⟩
private theorem differentiable_lpExpFamily {ν : Measure α} {p : ℝ}
    [hp : Fact (1 ≤ ENNReal.ofReal p)] {E : Set α} (hEm : MeasurableSet E) (hEfin : ν E < ⊤)
    {c : α → ℂ} (hc_meas : StronglyMeasurable c) {b : α → ℝ} (hb_meas : Measurable b)
    {Mc Mb : ℝ} (hMc : 0 ≤ Mc) (hMb : 0 ≤ Mb)
    (hc_bd : ∀ x ∈ E, ‖c x‖ ≤ Mc) (hb_bd : ∀ x ∈ E, |b x| ≤ Mb) :
    let fn (z : ℂ) : α → ℂ := E.indicator fun x ↦ c x * Complex.exp (z * (b x : ℂ))
    have hmem (z : ℂ) : MemLp (fn z) (ENNReal.ofReal p) ν :=
      (memLp_indicator_bound hEm hEfin (stronglyMeasurable_mul_exp hc_meas hb_meas z)
        (mul_nonneg hMc (Real.exp_pos _).le)
        (fun x hx ↦ norm_mul_exp_real_le hMc (hc_bd x hx) (hb_bd x hx))).1
    Differentiable ℂ (fun z : ℂ ↦ (hmem z).toLp (fn z)) := by
  intro fn hmem
  let dfn (z : ℂ) : α → ℂ := E.indicator fun x ↦ c x * (b x : ℂ) * Complex.exp (z * (b x : ℂ))
  have hdf_mem (z : ℂ) : MemLp (dfn z) (ENNReal.ofReal p) ν :=
    (memLp_indicator_bound hEm hEfin (stronglyMeasurable_mul_exp
      (hc_meas.mul (Complex.continuous_ofReal.comp_stronglyMeasurable hb_meas.stronglyMeasurable))
      hb_meas z) (by positivity) fun x hx ↦ norm_mul_exp_real_le (mul_nonneg hMc hMb) (by
        dsimp only [Pi.mul_apply]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hc_bd x hx) (hb_bd x hx) (abs_nonneg _) hMc) (hb_bd x hx)).1
  refine differentiable_of_exp_taylor (K := ((ν E) ^ (1 / p)).toReal) hMc hMb hc_bd hb_bd
    ENNReal.toReal_nonneg (fun z ↦ (hmem z).toLp (fn z)) (fun z ↦ (hdf_mem z).toLp (dfn z))
    fun z w _ M hM hbd ↦ ?_
  have hae : (((hmem (z + w)).toLp (fn (z + w)) - (hmem z).toLp (fn z) -
      w • (hdf_mem z).toLp (dfn z) : Lp ℂ (ENNReal.ofReal p) ν) : α → ℂ) =ᵐ[ν]
      E.indicator (fun x ↦ c x * Complex.exp (z * (b x : ℂ)) *
        (Complex.exp (w * (b x : ℂ)) - 1 - w * (b x : ℂ))) := by
    filter_upwards [Lp.coeFn_sub _ (w • (hdf_mem z).toLp (dfn z)), Lp.coeFn_sub
      ((hmem (z + w)).toLp (fn (z + w))) ((hmem z).toLp (fn z)), Lp.coeFn_smul w
      ((hdf_mem z).toLp (dfn z)), (hmem (z + w)).coeFn_toLp, (hmem z).coeFn_toLp,
      (hdf_mem z).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6]; by_cases hx : x ∈ E
    · simp only [fn, dfn, indicator_of_mem hx, smul_eq_mul, add_mul, Complex.exp_add]; ring
    · simp [fn, dfn, indicator_of_notMem hx]
  rw [Lp.norm_def, eLpNorm_congr_ae hae]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (a := ENNReal.ofReal M) ENNReal.ofReal_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 (fact_pos (p := p)).le) hEfin.ne).ne)
    (memLp_indicator_bound (p := p) hEm hEfin
      (stronglyMeasurable_exp_taylor hc_meas hb_meas z w) hM hbd).2).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, mul_comm])
section DualExp
variable {μ : Measure α} {ρ_amb : α → ℝ≥0∞}
  (hρ_meas : AEMeasurable ρ_amb μ) (hρ_pos : ∀ᵐ x ∂μ, 0 < ρ_amb x ∧ ρ_amb x < ⊤)
  {E : Set α} (hEm : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ)
  (hρ_ge : ∀ᵐ x ∂μ, x ∈ E → ENNReal.ofReal δ ≤ ρ_amb x)
include hρ_meas hρ_pos hEm hδ hρ_ge
private theorem integrable_and_norm_integral_mul_indicator {M : ℝ} (hM : 0 ≤ M) {ψ : α → ℂ}
    (hψ_meas : StronglyMeasurable ψ) (hψ_bd : ∀ x ∈ E, ‖ψ x‖ ≤ M)
    (h : Lp ℂ 1 (μ.withDensity ρ_amb)) : Integrable (fun x ↦ h x * E.indicator ψ x) μ ∧
      ‖∫ x, h x * E.indicator ψ x ∂μ‖ ≤ (M / δ) * ‖h‖ := by
  have hmeas := (Lp.aestronglyMeasurable h).mono_ac (ac_withDensity_of_pos hρ_meas hρ_pos)
  have hlin : ∫⁻ x, ‖h x * E.indicator ψ x‖ₑ ∂μ ≤
      ENNReal.ofReal (M / δ) * eLpNorm h 1 (μ.withDensity ρ_amb) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable h),
      lintegral_withDensity_eq_lintegral_mul₀ hρ_meas hmeas.eNorm,
      ← lintegral_const_mul'' _ (hρ_meas.mul hmeas.eNorm)]
    refine lintegral_mono_ae (hρ_ge.mono fun x hxρ ↦ ?_); rw [eNorm_mul]; by_cases hx : x ∈ E
    · have h1 : ‖ψ x‖ₑ ≤ ENNReal.ofReal (M / δ) * ρ_amb x :=
        ((by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hψ_bd x hx)) :
          ‖ψ x‖ₑ ≤ ENNReal.ofReal M).trans <| (by rw [← ENNReal.ofReal_mul (by positivity),
            div_mul_cancel₀ _ hδ.ne'] : ENNReal.ofReal M = ENNReal.ofReal (M / δ) *
              ENNReal.ofReal δ).trans_le (mul_le_mul_right (hxρ hx) _)
      rw [indicator_of_mem hx]
      exact (mul_le_mul_right h1 _).trans_eq (by simp [Pi.mul_apply]; ring)
    · simp [indicator_of_notMem hx]
  refine ⟨⟨hmeas.mul (hψ_meas.indicator hEm).aestronglyMeasurable,
    hlin.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top h))⟩, ?_⟩
  have hnorm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top h))
    ((eNorm_integral_le_lintegral_eNorm _).trans hlin)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hM hδ.le), ← Lp.norm_def,
    toReal_eNorm] at hnorm
private def dualExpFunctional {c : α → ℂ} (hc_meas : StronglyMeasurable c) {b : α → ℝ}
    (hb_meas : Measurable b) {Mc Mb : ℝ} (hMc : 0 ≤ Mc)
    (hc_bd : ∀ x ∈ E, ‖c x‖ ≤ Mc) (hb_bd : ∀ x ∈ E, |b x| ≤ Mb) (z : ℂ) :
    Lp ℂ 1 (μ.withDensity ρ_amb) →L[ℂ] ℂ := by
  have hstep (h : Lp ℂ 1 (μ.withDensity ρ_amb)) :=
    integrable_and_norm_integral_mul_indicator hρ_meas hρ_pos hEm hδ hρ_ge
      (mul_nonneg hMc (Real.exp_pos _).le) (stronglyMeasurable_mul_exp hc_meas hb_meas z)
      (fun x hx ↦ norm_mul_exp_real_le hMc (hc_bd x hx) (hb_bd x hx)) h
  refine LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ x, h x * E.indicator (fun x ↦ c x * Complex.exp (z * (b x : ℂ))) x ∂μ
      map_add' := fun h₁ h₂ ↦ by
        rw [integral_congr_ae (((ae_withDensity_iff_of_pos hρ_meas hρ_pos).1
          (Lp.coeFn_add h₁ h₂)).mono fun x hx ↦ by rw [hx, Pi.add_apply, add_mul]),
          integral_add (hstep h₁).1 (hstep h₂).1]
      map_smul' := fun a h ↦ by
        rw [RingHom.id_apply, integral_congr_ae (((ae_withDensity_iff_of_pos hρ_meas hρ_pos).1
          (Lp.coeFn_smul a h)).mono fun x hx ↦ by rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]),
          integral_const_mul, smul_eq_mul] } (Mc * Real.exp (|z.re| * Mb) / δ) fun h ↦ (hstep h).2
private theorem norm_dualExpFunctional_le {c : α → ℂ} (hc_meas : StronglyMeasurable c) {b : α → ℝ}
    (hb_meas : Measurable b) {Mc Mb : ℝ} (hMc : 0 ≤ Mc)
    (hc_bd : ∀ x ∈ E, ‖c x‖ ≤ Mc) (hb_bd : ∀ x ∈ E, |b x| ≤ Mb) (z : ℂ) :
    ‖dualExpFunctional hρ_meas hρ_pos hEm hδ hρ_ge hc_meas hb_meas hMc hc_bd hb_bd z‖ ≤
      Mc * Real.exp (|z.re| * Mb) / δ := LinearMap.mkContinuous_norm_le _ (by positivity) fun h ↦
  (integrable_and_norm_integral_mul_indicator hρ_meas hρ_pos hEm hδ hρ_ge (by positivity)
    (stronglyMeasurable_mul_exp hc_meas hb_meas z)
    (fun x hx ↦ norm_mul_exp_real_le hMc (hc_bd x hx) (hb_bd x hx)) h).2
private theorem differentiable_dualExpFunctional {c : α → ℂ} (hc_meas : StronglyMeasurable c)
    {b : α → ℝ} (hb_meas : Measurable b) {Mc Mb : ℝ} (hMc : 0 ≤ Mc) (hMb : 0 ≤ Mb)
    (hc_bd : ∀ x ∈ E, ‖c x‖ ≤ Mc) (hb_bd : ∀ x ∈ E, |b x| ≤ Mb) : Differentiable ℂ
      (dualExpFunctional hρ_meas hρ_pos hEm hδ hρ_ge hc_meas hb_meas hMc hc_bd hb_bd) := by
  have hcb_meas : StronglyMeasurable fun x ↦ c x * (b x : ℂ) :=
    hc_meas.mul (Complex.continuous_ofReal.comp_stronglyMeasurable hb_meas.stronglyMeasurable)
  have hcb_bd : ∀ x ∈ E, ‖c x * (b x : ℂ)‖ ≤ Mc * Mb := fun x hx ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hc_bd x hx) (hb_bd x hx) (abs_nonneg _) hMc
  let G := dualExpFunctional hρ_meas hρ_pos hEm hδ hρ_ge hc_meas hb_meas hMc hc_bd hb_bd
  let G' := dualExpFunctional hρ_meas hρ_pos hEm hδ hρ_ge hcb_meas hb_meas
    (mul_nonneg hMc hMb) hcb_bd hb_bd
  refine differentiable_of_exp_taylor (K := δ⁻¹) hMc hMb hc_bd hb_bd (inv_nonneg.2 hδ.le) G G'
    fun z w _ M hM hbd ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have hi (z₀ : ℂ) := (integrable_and_norm_integral_mul_indicator hρ_meas hρ_pos hEm hδ hρ_ge
    (by positivity) (stronglyMeasurable_mul_exp hc_meas hb_meas z₀)
    (fun x hx ↦ norm_mul_exp_real_le hMc (hc_bd x hx) (hb_bd x hx)) h).1
  have hi' := (integrable_and_norm_integral_mul_indicator hρ_meas hρ_pos hEm hδ hρ_ge
    (by positivity) (stronglyMeasurable_mul_exp hcb_meas hb_meas z)
    (fun x hx ↦ norm_mul_exp_real_le (mul_nonneg hMc hMb) (hcb_bd x hx) (hb_bd x hx)) h).1
  have hdiff : (G (z + w) - G z - w • G' z) h =
      ∫ x, h x * E.indicator (fun x ↦ c x * Complex.exp (z * (b x : ℂ)) *
        (Complex.exp (w * (b x : ℂ)) - 1 - w * (b x : ℂ))) x ∂μ := by
    simp only [G, G', dualExpFunctional, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
      Pi.smul_apply, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [← integral_const_mul, ← integral_sub (hi (z + w)) (hi z),
      ← integral_sub (show Integrable (fun x ↦ _ - _) μ from (hi (z + w)).sub (hi z))
        (hi'.const_mul w)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ E
      · simp only [indicator_of_mem hx, add_mul, Complex.exp_add]; ring
      · simp [indicator_of_notMem hx])
  rw [hdiff]; exact (integrable_and_norm_integral_mul_indicator hρ_meas hρ_pos hEm hδ hρ_ge hM
    (stronglyMeasurable_exp_taylor hc_meas hb_meas z w) hbd h).2.trans_eq (by ring)
end DualExp
end AnalyticFamilies

/-! ### 4. Main Proof: Upper Bound, Lower Bound, and Isometric Identification -/

section MainProof
private theorem swPointwiseBounds {α : Type*} {p₀ p₁ θ c C N u : ℝ} {w₀ w₁ : α → ℝ≥0∞} {x : α}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hθ : θ ∈ Icc 0 1) (hc : 0 < c) (hC : 0 < C) (hN : 0 < N)
    (hu : c ≤ u ∧ u ≤ C) (hw₀ : ENNReal.ofReal c ≤ w₀ x ∧ w₀ x ≤ ENNReal.ofReal C)
    (hw₁ : ENNReal.ofReal c ≤ w₁ x ∧ w₁ x ≤ ENNReal.ofReal C) :
    0 < (u / N) ^ interpExponent p₀ p₁ θ * (steinWeissWeight p₀ p₁ θ w₀ w₁ x).toReal ∧
    |Real.log ((u / N) ^ interpExponent p₀ p₁ θ * (steinWeissWeight p₀ p₁ θ w₀ w₁ x).toReal)| ≤
      max |Real.log ((c / N) ^ interpExponent p₀ p₁ θ * c)|
        |Real.log ((C / N) ^ interpExponent p₀ p₁ θ * C)| ∧
    |Real.log (w₀ x).toReal| ≤ max |Real.log c| |Real.log C| ∧
    |Real.log (w₁ x).toReal| ≤ max |Real.log c| |Real.log C| ∧
    (1 / interpExponent p₀ p₁ θ) * Real.log (steinWeissWeight p₀ p₁ θ w₀ w₁ x).toReal =
      ((1 - θ) / p₀) * Real.log (w₀ x).toReal + (θ / p₁) * Real.log (w₁ x).toReal ∧
    0 < (w₀ x).toReal ∧ 0 < (w₁ x).toReal ∧ 0 < (steinWeissWeight p₀ p₁ θ w₀ w₁ x).toReal ∧
    w₀ x ≠ ⊤ ∧ w₁ x ≠ ⊤ ∧ steinWeissWeight p₀ p₁ θ w₀ w₁ x ≠ ⊤ ∧
    steinWeissWeight p₀ p₁ θ w₀ w₁ x ≤ ENNReal.ofReal C := by
  have hpθ := interpExponent_pos hp₀ hp₁ hθ
  have h1θ : 0 ≤ (1 - θ) / p₀ := div_nonneg (sub_nonneg.2 hθ.2) hp₀.le
  have hθ1 : 0 ≤ θ / p₁ := div_nonneg hθ.1 hp₁.le
  have hconst (r : ℝ) : (ENNReal.ofReal r ^ ((1 - θ) / p₀) * ENNReal.ofReal r ^ (θ / p₁)) ^
      interpExponent p₀ p₁ θ = ENNReal.ofReal r := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ h1θ hθ1,
      show (1 - θ) / p₀ + θ / p₁ = 1 / interpExponent p₀ p₁ θ by rw [one_div, inv_interpExponent],
      ← ENNReal.rpow_mul, one_div_mul_cancel hpθ.ne', ENNReal.rpow_one]
  have hlo : ENNReal.ofReal c ≤ steinWeissWeight p₀ p₁ θ w₀ w₁ x := (hconst c).symm.trans_le <|
    ENNReal.rpow_le_rpow (mul_le_mul' (ENNReal.rpow_le_rpow hw₀.1 h1θ)
      (ENNReal.rpow_le_rpow hw₁.1 hθ1)) hpθ.le
  have hhi : steinWeissWeight p₀ p₁ θ w₀ w₁ x ≤ ENNReal.ofReal C := (ENNReal.rpow_le_rpow
    (mul_le_mul' (ENNReal.rpow_le_rpow hw₀.2 h1θ) (ENNReal.rpow_le_rpow hw₁.2 hθ1)) hpθ.le).trans_eq
    (hconst C)
  have toR {y : ℝ≥0∞} (hl : ENNReal.ofReal c ≤ y) (hh : y ≤ ENNReal.ofReal C) :
      c ≤ y.toReal ∧ y.toReal ≤ C ∧ 0 < y.toReal ∧ y ≠ ⊤ :=
    have hyt : y ≠ ⊤ := (hh.trans_lt ENNReal.ofReal_lt_top).ne
    have h1 := (ENNReal.toReal_ofReal hc.le).symm.trans_le (ENNReal.toReal_mono hyt hl)
    ⟨h1, (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hC.le),
      hc.trans_le h1, hyt⟩
  obtain ⟨w0l, w0h, w0p, w0t⟩ := toR hw₀.1 hw₀.2; obtain ⟨w1l, w1h, w1p, w1t⟩ := toR hw₁.1 hw₁.2
  obtain ⟨wtl, wth, wtp, wtt⟩ := toR hlo hhi
  have hlog_eq : (1 / interpExponent p₀ p₁ θ) * Real.log (steinWeissWeight p₀ p₁ θ w₀ w₁ x).toReal =
      ((1 - θ) / p₀) * Real.log (w₀ x).toReal + (θ / p₁) * Real.log (w₁ x).toReal := by
    have h := congrArg Real.log (show (steinWeissWeight p₀ p₁ θ w₀ w₁ x).toReal ^
        (1 / interpExponent p₀ p₁ θ) = (w₀ x).toReal ^ ((1 - θ) / p₀) * (w₁ x).toReal ^ (θ / p₁) by
      simpa [ENNReal.toReal_rpow, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal (steinWeissWeight_rpow_inv hp₀ hp₁ hθ w₀ w₁ x))
    rwa [Real.log_rpow wtp, Real.log_mul (Real.rpow_pos_of_pos w0p _).ne'
      (Real.rpow_pos_of_pos w1p _).ne', Real.log_rpow w0p, Real.log_rpow w1p] at h
  have hlog_bd {z lo hi : ℝ} (hlo' : 0 < lo) (h1 : lo ≤ z) (h2 : z ≤ hi) :
      |Real.log z| ≤ max |Real.log lo| |Real.log hi| :=
    abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (Real.log_le_log hlo' h1)),
      (Real.log_le_log (hlo'.trans_le h1) h2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hup : 0 < u := hc.trans_le hu.1; have hcNp : 0 < (c / N) ^ interpExponent p₀ p₁ θ * c := by
    positivity
  have hφl := mul_le_mul (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right hu.1 hN.le) hpθ.le) wtl hc.le (by positivity)
  have hφh := mul_le_mul (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right hu.2 hN.le) hpθ.le) wth wtp.le (by positivity)
  exact ⟨hcNp.trans_le hφl, hlog_bd hcNp hφl hφh, hlog_bd hc w0l w0h, hlog_bd hc w1l w1h,
    hlog_eq, w0p, w1p, wtp, w0t, w1t, wtt, hhi⟩
variable {α : Type*} [MeasurableSpace α]
private theorem swExpSetup {E : Set α} {sgn : α → ℂ} {L L₀ L₁ : α → ℝ}
    (hsgn_meas : StronglyMeasurable sgn) (hL_meas : Measurable L) (hL₀_meas : Measurable L₀)
    (hL₁_meas : Measurable L₁) (hsgn_norm : ∀ x ∈ E, ‖sgn x‖ = 1)
    {ML MW : ℝ} (hL_bd : ∀ x ∈ E, |L x| ≤ ML) (hL₀_bd : ∀ x ∈ E, |L₀ x| ≤ MW)
    (hL₁_bd : ∀ x ∈ E, |L₁ x| ≤ MW) (αL α₀ βL β₀ β₁ : ℝ) :
    let a x := αL * L x + α₀ * L₀ x; let b x := βL * L x + β₀ * L₀ x + β₁ * L₁ x
    let cfun x := sgn x * Complex.exp (a x : ℂ)
    Measurable b ∧ StronglyMeasurable cfun ∧
    (∀ x ∈ E, ‖cfun x‖ ≤ Real.exp (|αL| * ML + |α₀| * MW)) ∧
    (∀ x ∈ E, |b x| ≤ |βL| * ML + |β₀| * MW + |β₁| * MW) ∧
    (∀ z : ℂ, ∀ x ∈ E, ‖cfun x * Complex.exp (z * (b x : ℂ))‖ = Real.exp (a x + z.re * b x)) := by
  refine ⟨by fun_prop, hsgn_meas.mul (Complex.continuous_exp.comp_stronglyMeasurable
      (Complex.continuous_ofReal.comp_stronglyMeasurable (by fun_prop))),
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun z x hx ↦ ?_⟩
  · dsimp only; rw [norm_mul, hsgn_norm x hx, one_mul, Complex.norm_exp, ofReal_re]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ((abs_add_le _ _).trans ?_))
    rw [abs_mul, abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (hL_bd x hx) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hL₀_bd x hx) (abs_nonneg _))
  · dsimp only; have h1 := abs_add_le (βL * L x + β₀ * L₀ x) (β₁ * L₁ x)
    have h2 := abs_add_le (βL * L x) (β₀ * L₀ x); rw [abs_mul, abs_mul] at h2; rw [abs_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left (hL_bd x hx) (abs_nonneg βL),
      mul_le_mul_of_nonneg_left (hL₀_bd x hx) (abs_nonneg β₀),
      mul_le_mul_of_nonneg_left (hL₁_bd x hx) (abs_nonneg β₁)]
  · dsimp only; rw [norm_mul, norm_mul, hsgn_norm x hx, one_mul, Complex.norm_exp, Complex.norm_exp,
      ofReal_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, ← Real.exp_add]
private theorem measure_withDensity_lt_top_of_bound {μ : Measure α} {w w' : α → ℝ≥0∞}
    (hw_eq : w =ᵐ[μ] w') {E : Set α} (hEm : MeasurableSet E) (hEfin : μ E < ⊤) {C : ℝ}
    (hhi : ∀ x ∈ E, w' x ≤ ENNReal.ofReal C) : (μ.withDensity w) E < ⊤ := by
  rw [withDensity_apply _ hEm, setLIntegral_congr_fun_ae hEm (hw_eq.mono fun x hx _ ↦ hx)]
  exact (setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall hhi)).trans_lt
    (by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hEfin)
private theorem lintegral_rpow_eq_ofReal_pow {μ : Measure α} {w w' : α → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw_eq : w =ᵐ[μ] w') {p : ℝ} (hp : 0 < p) {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) (hfin : eLpNorm f (ENNReal.ofReal p) (μ.withDensity w) < ⊤) :
    ∫⁻ x, ‖f x‖ₑ ^ p * w' x ∂μ =
      ENNReal.ofReal (eLpNorm f (ENNReal.ofReal p) (μ.withDensity w)).toReal ^ p := by
  have h1 : (∫⁻ x, ‖f x‖ₑ ^ p * w' x ∂μ) ^ (1 / p) =
      ENNReal.ofReal (eLpNorm f (ENNReal.ofReal p) (μ.withDensity w)).toReal := by
    rw [show ∫⁻ x, ‖f x‖ₑ ^ p * w' x ∂μ = ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ from
        lintegral_congr_ae (hw_eq.symm.mono fun x hx ↦ by dsimp only; rw [hx]),
      ← eLpNorm_withDensity_ofReal hw_meas hp hf, ENNReal.ofReal_toReal hfin.ne]
  rw [← h1, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
private def swExhaustion (μ : Measure α) [SigmaFinite μ] (w₀' w₁' : α → ℝ≥0∞) (u : α → ℂ) (k : ℕ) :
    Set α := spanningSets μ k ∩
  {x | ENNReal.ofReal ((k + 1 : ℝ)⁻¹) ≤ w₀' x ∧ w₀' x ≤ ENNReal.ofReal (k + 1)} ∩
  {x | ENNReal.ofReal ((k + 1 : ℝ)⁻¹) ≤ w₁' x ∧ w₁' x ≤ ENNReal.ofReal (k + 1)} ∩
  {x | ENNReal.ofReal ((k + 1 : ℝ)⁻¹) ≤ sigmaFiniteDensity μ x} ∩
  {x | (k + 1 : ℝ)⁻¹ ≤ ‖u x‖ ∧ ‖u x‖ ≤ (k + 1 : ℝ)}
private theorem measurableSet_swExhaustion (μ : Measure α) [SigmaFinite μ] {w₀' w₁' : α → ℝ≥0∞}
    (hw₀ : Measurable w₀') (hw₁ : Measurable w₁') {u : α → ℂ} (hu : StronglyMeasurable u) (k : ℕ) :
    MeasurableSet (swExhaustion μ w₀' w₁' u k) :=
  ((((measurableSet_spanningSets μ k).inter
    ((measurableSet_le measurable_const hw₀).inter (measurableSet_le hw₀ measurable_const))).inter
    ((measurableSet_le measurable_const hw₁).inter (measurableSet_le hw₁ measurable_const))).inter
    (measurableSet_le measurable_const (measurable_sigmaFiniteDensity μ))).inter
    ((measurableSet_le measurable_const hu.norm.measurable).inter
      (measurableSet_le hu.norm.measurable measurable_const))
private theorem measure_swExhaustion_lt_top (μ : Measure α) [SigmaFinite μ] (w₀' w₁' : α → ℝ≥0∞)
    (u : α → ℂ) (k : ℕ) : μ (swExhaustion μ w₀' w₁' u k) < ⊤ :=
  (measure_mono (((inter_subset_left.trans inter_subset_left).trans inter_subset_left).trans
    inter_subset_left)).trans_lt (measure_spanningSets_lt_top μ k)
private theorem monotone_swExhaustion (μ : Measure α) [SigmaFinite μ] (w₀' w₁' : α → ℝ≥0∞)
    (u : α → ℂ) : Monotone (swExhaustion μ w₀' w₁' u) := fun k m hkm x hx ↦ by
  have h1 : (k + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hkm 1
  have hinv : ((m + 1 : ℝ)⁻¹) ≤ ((k + 1 : ℝ)⁻¹) := inv_anti₀ (by positivity) h1
  exact ⟨⟨⟨⟨spanningSets_mono hkm hx.1.1.1.1, (ENNReal.ofReal_le_ofReal hinv).trans hx.1.1.1.2.1,
    hx.1.1.1.2.2.trans (ENNReal.ofReal_le_ofReal h1)⟩,
    (ENNReal.ofReal_le_ofReal hinv).trans hx.1.1.2.1,
    hx.1.1.2.2.trans (ENNReal.ofReal_le_ofReal h1)⟩,
    (ENNReal.ofReal_le_ofReal hinv).trans hx.1.2⟩, hinv.trans hx.2.1, hx.2.2.trans h1⟩
private theorem ae_eventually_mem_swExhaustion (μ : Measure α) [SigmaFinite μ] {w₀ w₁ : α → ℝ≥0∞}
    (hw₀_meas : AEMeasurable w₀ μ) (hw₀ : ∀ᵐ x ∂μ, 0 < w₀ x ∧ w₀ x < ⊤)
    (hw₁_meas : AEMeasurable w₁ μ) (hw₁ : ∀ᵐ x ∂μ, 0 < w₁ x ∧ w₁ x < ⊤) (u : α → ℂ) :
    ∀ᵐ x ∂μ, u x ≠ 0 → ∀ᶠ k in atTop, x ∈ swExhaustion μ (hw₀_meas.mk w₀) (hw₁_meas.mk w₁) u k := by
  filter_upwards [hw₀, hw₀_meas.ae_eq_mk, hw₁, hw₁_meas.ae_eq_mk] with x h0 he0 h1 he1 hux
  rw [he0] at h0; rw [he1] at h1
  obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
  have hρt := ((sigmaFiniteDensity_le_one μ x).trans_lt ENNReal.one_lt_top).ne
  let w₀' := hw₀_meas.mk w₀; let w₁' := hw₁_meas.mk w₁
  set m := min (min (w₀' x).toReal (w₁' x).toReal) (min (sigmaFiniteDensity μ x).toReal ‖u x‖)
  have hmin : 0 < m := lt_min (lt_min (ENNReal.toReal_pos h0.1.ne' h0.2.ne)
    (ENNReal.toReal_pos h1.1.ne' h1.2.ne))
    (lt_min (ENNReal.toReal_pos (sigmaFiniteDensity_pos μ x).ne' hρt) (norm_pos_iff.2 hux))
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (max (max (w₀' x).toReal (w₁' x).toReal) (max ‖u x‖ m⁻¹))
  filter_upwards [eventually_ge_atTop (max n₀ n₁)] with k hk
  have hk1 : (n₁ : ℝ) ≤ (k + 1 : ℝ) := by
    exact_mod_cast ((le_max_right _ _).trans hk).trans (Nat.le_succ _)
  have hinv : (k + 1 : ℝ)⁻¹ ≤ m := by rw [inv_le_comm₀ (by positivity) hmin]; exact
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hn₁.le.trans hk1)
  have hof {y : ℝ≥0∞} (hyt : y ≠ ⊤) {r : ℝ} (hr : r ≤ y.toReal) : ENNReal.ofReal r ≤ y :=
    (ENNReal.ofReal_le_ofReal hr).trans_eq (ENNReal.ofReal_toReal hyt)
  have hof' {y : ℝ≥0∞} (hyt : y ≠ ⊤) {r : ℝ} (hr : y.toReal ≤ r) : y ≤ ENNReal.ofReal r :=
    (ENNReal.ofReal_toReal hyt).symm.trans_le (ENNReal.ofReal_le_ofReal hr)
  exact ⟨⟨⟨⟨spanningSets_mono ((le_max_left _ _).trans hk) hn₀,
    hof h0.2.ne (hinv.trans ((min_le_left _ _).trans (min_le_left _ _))),
    hof' h0.2.ne (((le_max_left _ _).trans (le_max_left _ _)).trans (hn₁.le.trans hk1))⟩,
    hof h1.2.ne (hinv.trans ((min_le_left _ _).trans (min_le_right _ _))),
    hof' h1.2.ne (((le_max_right _ _).trans (le_max_left _ _)).trans (hn₁.le.trans hk1))⟩,
    hof hρt (hinv.trans ((min_le_right _ _).trans (min_le_left _ _)))⟩,
    hinv.trans ((min_le_right _ _).trans (min_le_right _ _)),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hn₁.le.trans hk1)⟩
private theorem norm_lpExp_eq_one {μ : Measure α} {E : Set α} {p pθ : ℝ}
    [hp : Fact (1 ≤ ENNReal.ofReal p)] (hpθ : 0 < pθ) {w w' wθ' : α → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw_eq : w =ᵐ[μ] w') {f g : α → ℂ} (hf_meas : StronglyMeasurable f)
    (hf_mem : MemLp f (ENNReal.ofReal p) (μ.withDensity w)) (hf_out : ∀ x ∉ E, f x = 0)
    (hg_out : ∀ x ∉ E, g x = 0) (hg_int : ∫⁻ x, ‖g x‖ₑ ^ pθ * wθ' x ∂μ = 1)
    (hpt : ∀ x ∈ E, ‖f x‖ = Real.exp ((1 / p) * (Real.log (‖g x‖ ^ pθ * (wθ' x).toReal) -
      Real.log (w' x).toReal)) ∧ 0 < ‖g x‖ ∧ 0 < (w' x).toReal ∧ 0 < (wθ' x).toReal ∧
      w' x ≠ ⊤ ∧ wθ' x ≠ ⊤) : ‖hf_mem.toLp f‖ = 1 := by
  have hp_pos : 0 < p := fact_pos
  rw [Lp.norm_def, eLpNorm_congr_ae hf_mem.coeFn_toLp,
    eLpNorm_withDensity_ofReal hw_meas hp_pos hf_meas.aestronglyMeasurable]
  suffices h : ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ = 1 by rw [h, ENNReal.one_rpow, ENNReal.toReal_one]
  rw [← hg_int]; refine lintegral_congr_ae (hw_eq.mono fun x hxw ↦ ?_); dsimp only; rw [hxw]
  by_cases hx : x ∈ E
  · obtain ⟨hfn, hgp, hwp, hwθp, hwt, hwθt⟩ := hpt x hx
    rw [← ofReal_norm, hfn, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      mul_comm ((1 / p) * _), show p * ((1 / p) * (Real.log (‖g x‖ ^ pθ * (wθ' x).toReal) -
        Real.log (w' x).toReal)) = Real.log (‖g x‖ ^ pθ * (wθ' x).toReal) - Real.log (w' x).toReal
        by field_simp, Real.exp_sub, Real.exp_log (mul_pos (Real.rpow_pos_of_pos hgp _) hwθp),
      Real.exp_log hwp, ENNReal.ofReal_div_of_pos hwp, ENNReal.ofReal_toReal hwt,
      ENNReal.div_mul_cancel (ENNReal.toReal_pos_iff.1 hwp).1.ne' hwt, ENNReal.ofReal_mul
        (Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        hpθ.le, ofReal_norm, ENNReal.ofReal_toReal hwθt]
  · simp [hf_out x hx, hg_out x hx, ENNReal.zero_rpow_of_pos hp_pos, ENNReal.zero_rpow_of_pos hpθ]
private theorem norm_integral_dual_le_lp {μ : Measure α} {p : ℝ} [hp : Fact (1 ≤ ENNReal.ofReal p)]
    {w w' : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ⊤)
    (hw_eq : w =ᵐ[μ] w') {E : Set α} (hEm : MeasurableSet E) {φ : α → ℝ} (hφ_meas : Measurable φ)
    (hφ_pos : ∀ x ∈ E, 0 < φ x) (hφ_int : ∫⁻ x in E, ENNReal.ofReal (φ x) ∂μ = 1)
    (hw'_p : ∀ x ∈ E, 0 < (w' x).toReal ∧ w' x ≠ ⊤) {ψ : α → ℂ} (hψ_norm : ∀ x ∈ E,
      ‖ψ x‖ = Real.exp ((1 - 1 / p) * Real.log (φ x) + (1 / p) * Real.log (w' x).toReal))
    (g : Lp ℂ (ENNReal.ofReal p) (μ.withDensity w)) : ‖∫ x, g x * E.indicator ψ x ∂μ‖ ≤ ‖g‖ := by
  have hp1 := ENNReal.one_le_ofReal.1 hp.out; have hp_pos : 0 < p := fact_pos
  have hg_meas := (Lp.aestronglyMeasurable g).mono_ac (ac_withDensity_of_pos hw_meas hw_pos)
  have hle : ‖∫ x, g x * E.indicator ψ x ∂μ‖ₑ ≤
      eLpNorm (g : α → ℂ) (ENNReal.ofReal p) (μ.withDensity w) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [eLpNorm_withDensity_ofReal hw_meas hp_pos hg_meas]
    have hrew : ∫⁻ x, ‖g x * E.indicator ψ x‖ₑ ∂μ =
        ∫⁻ x in E, (‖g x‖ₑ * w' x ^ (1 / p)) * (ENNReal.ofReal (φ x)) ^ (1 - 1 / p) ∂μ := by
      rw [← lintegral_indicator hEm]; refine lintegral_congr fun x ↦ ?_; by_cases hx : x ∈ E
      · have hψ : ‖ψ x‖ = φ x ^ (1 - 1 / p) * (w' x).toReal ^ (1 / p) := by
          rw [hψ_norm x hx, Real.exp_add, Real.rpow_def_of_pos (hφ_pos x hx),
            Real.rpow_def_of_pos (hw'_p x hx).1, mul_comm (Real.log (φ x)),
            mul_comm (Real.log (w' x).toReal)]
        rw [indicator_of_mem hx, indicator_of_mem hx, eNorm_mul, ← ofReal_norm (ψ x), hψ,
          ENNReal.ofReal_mul (Real.rpow_nonneg (hφ_pos x hx).le _),
          ← ENNReal.ofReal_rpow_of_nonneg (hφ_pos x hx).le
            (sub_nonneg.2 (div_le_self zero_le_one hp1)),
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.2 hp_pos.le),
          ENNReal.ofReal_toReal (hw'_p x hx).2]; ring
      · simp [indicator_of_notMem hx]
    rw [hrew]; exact (lintegral_enorm_mul_rpow_le (ν := μ.restrict E) hp1
      ((hw_meas.congr hw_eq).mono_measure Measure.restrict_le_self)
      hφ_meas.ennreal_ofReal.aemeasurable hφ_int.le
      (hg_meas.mono_measure Measure.restrict_le_self)).trans
      (ENNReal.rpow_le_rpow ((setLIntegral_le_lintegral E _).trans_eq
        (lintegral_congr_ae (hw_eq.symm.mono fun x hx ↦ by dsimp only; rw [hx])))
        (one_div_nonneg.2 hp_pos.le))
  have hreal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) hle
  rwa [toReal_eNorm, ← Lp.norm_def] at hreal
private theorem measurable_steinWeissWeight {p₀ p₁ θ : ℝ} {w₀ w₁ : α → ℝ≥0∞}
    (hw₀ : Measurable w₀) (hw₁ : Measurable w₁) : Measurable (steinWeissWeight p₀ p₁ θ w₀ w₁) :=
  ((hw₀.pow_const _).mul (hw₁.pow_const _)).pow_const _
private theorem ae_eq_steinWeissWeight_mk {μ : Measure α} {p₀ p₁ θ : ℝ} {w₀ w₁ : α → ℝ≥0∞}
    (hw₀ : AEMeasurable w₀ μ) (hw₁ : AEMeasurable w₁ μ) :
    steinWeissWeight p₀ p₁ θ w₀ w₁ =ᵐ[μ] steinWeissWeight p₀ p₁ θ (hw₀.mk w₀) (hw₁.mk w₁) := by
  filter_upwards [hw₀.ae_eq_mk, hw₁.ae_eq_mk] with x h0 h1; simp [steinWeissWeight, h0, h1]
section CoreProof
variable {μ : Measure α} [SigmaFinite μ] {p₀ p₁ θ : ℝ}
  [hp₀ : Fact (1 ≤ ENNReal.ofReal p₀)] [hp₁ : Fact (1 ≤ ENNReal.ofReal p₁)] {w₀ w₁ : α → ℝ≥0∞}
  (hw₀_meas : AEMeasurable w₀ μ) (hw₀_pos : ∀ᵐ x ∂μ, 0 < w₀ x ∧ w₀ x < ⊤)
  (hw₁_meas : AEMeasurable w₁ μ) (hw₁_pos : ∀ᵐ x ∂μ, 0 < w₁ x ∧ w₁ x < ⊤)
private theorem exists_complexMethod_of_bounded
    [hpθ : Fact (1 ≤ ENNReal.ofReal (interpExponent p₀ p₁ θ))] (hθ : θ ∈ Icc 0 1) {E : Set α}
    (hEm : MeasurableSet E) (hEfin : μ E < ⊤) {c C : ℝ} (hc : 0 < c) {h : α → ℂ}
    (hh_meas : StronglyMeasurable h) (hh_supp : ∀ x, x ∉ E → h x = 0)
    (hh_bd : ∀ x ∈ E, c ≤ ‖h x‖ ∧ ‖h x‖ ≤ C)
    (hw₀_bd : ∀ x ∈ E, ENNReal.ofReal c ≤ hw₀_meas.mk w₀ x ∧ hw₀_meas.mk w₀ x ≤ ENNReal.ofReal C)
    (hw₁_bd : ∀ x ∈ E, ENNReal.ofReal c ≤ hw₁_meas.mk w₁ x ∧ hw₁_meas.mk w₁ x ≤ ENNReal.ofReal C)
    (hh_mem : MemLp h (ENNReal.ofReal (interpExponent p₀ p₁ θ))
      (μ.withDensity (steinWeissWeight p₀ p₁ θ w₀ w₁))) :
    ∃ v : (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
        hw₀_meas hw₀_pos hw₁_meas hw₁_pos).ComplexMethodSpace θ,
      (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos).sumSpaceEmbed
          (ComplexMethodSpace.toSum v) =
        weightedLpAmbientEmbed μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ
          (hh_mem.toLp h) ∧ ‖v‖ ≤ ‖hh_mem.toLp h‖ := by
  by_cases hzero : ‖hh_mem.toLp h‖ = 0
  · exact ⟨0, by rw [norm_eq_zero.1 hzero, map_zero, map_zero, map_zero], by simp [hzero]⟩
  let N : ℝ := ‖hh_mem.toLp h‖
  have hN_pos : 0 < N := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  have hC_pos : 0 < C := by
    rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exfalso; apply hzero; rw [Lp.norm_def, eLpNorm_congr_ae hh_mem.coeFn_toLp,
        show h = 0 from funext fun x ↦ hh_supp x (notMem_empty x), eLpNorm_zero]
      exact ENNReal.toReal_zero
    · exact hc.trans_le ((hh_bd x hx).1.trans (hh_bd x hx).2)
  let pθ := interpExponent p₀ p₁ θ; let wθ := steinWeissWeight p₀ p₁ θ w₀ w₁
  let w₀' := hw₀_meas.mk w₀; let w₁' := hw₁_meas.mk w₁; let wθ' := steinWeissWeight p₀ p₁ θ w₀' w₁'
  let CC := weightedLpCouple μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos
  have hpθp : 0 < pθ := interpExponent_pos fact_pos fact_pos hθ
  have hw₀_eq := hw₀_meas.ae_eq_mk; have hw₁_eq := hw₁_meas.ae_eq_mk
  have hwθ_eq : wθ =ᵐ[μ] wθ' := ae_eq_steinWeissWeight_mk hw₀_meas hw₁_meas
  let g : α → ℂ := fun x ↦ (N : ℂ)⁻¹ * h x
  have hg_meas : StronglyMeasurable g := stronglyMeasurable_const.mul hh_meas
  have hwθ'_meas := measurable_steinWeissWeight (p₀ := p₀) (p₁ := p₁) (θ := θ)
    hw₀_meas.measurable_mk hw₁_meas.measurable_mk
  have hg_int : ∫⁻ x, ‖g x‖ₑ ^ pθ * wθ' x ∂μ = 1 := by
    have hpow : ∫⁻ x, ‖h x‖ₑ ^ pθ * wθ' x ∂μ = ENNReal.ofReal N ^ pθ := by
      have h1 := lintegral_rpow_eq_ofReal_pow (w := wθ)
        (aemeasurable_steinWeissWeight hw₀_meas hw₁_meas) hwθ_eq hpθp hh_meas.aestronglyMeasurable
        hh_mem
      rwa [show (eLpNorm h (ENNReal.ofReal pθ) (μ.withDensity wθ)).toReal = N by
        dsimp only [N]; rw [Lp.norm_def, eLpNorm_congr_ae hh_mem.coeFn_toLp]] at h1
    simp_rw [show ∀ x, ‖g x‖ₑ ^ pθ * wθ' x = (ENNReal.ofReal N ^ pθ)⁻¹ * (‖h x‖ₑ ^ pθ * wθ' x)
      from fun x ↦ by
        dsimp [g]; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hpθp.le, mul_assoc]; congr 1
        rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN_pos.le,
          ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.inv_rpow]]
    rw [lintegral_const_mul'' (f := fun x ↦ ‖h x‖ₑ ^ pθ * wθ' x) _
      ((hh_meas.eNorm.aemeasurable.pow_const pθ).mul hwθ'_meas.aemeasurable), hpow]
    exact ENNReal.inv_mul_cancel (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hN_pos)
      ENNReal.ofReal_ne_top).ne' (ENNReal.rpow_lt_top_of_nonneg hpθp.le ENNReal.ofReal_ne_top).ne
  have hgn (x : α) : ‖g x‖ = ‖h x‖ / N := by
    simp [g, Real.norm_of_nonneg hN_pos.le, inv_mul_eq_div]
  have hgx_pos x (hx : x ∈ E) : 0 < ‖g x‖ := hgn x ▸ div_pos (hc.trans_le (hh_bd x hx).1) hN_pos
  have hpt x (hx : x ∈ E) := swPointwiseBounds (p₀ := p₀) (p₁ := p₁)
    fact_pos fact_pos hθ hc hC_pos hN_pos (hh_bd x hx) (hw₀_bd x hx) (hw₁_bd x hx)
  let L x := Real.log (‖g x‖ ^ pθ * (wθ' x).toReal); let L₀ x := Real.log (w₀' x).toReal
  let L₁ x := Real.log (w₁' x).toReal; let MW := max |Real.log c| |Real.log C|
  let ML := max |Real.log ((c / N) ^ pθ * c)| |Real.log ((C / N) ^ pθ * C)|
  obtain ⟨hb_meas, hcfun_meas, hc_bd, hb_bd, hnorm_exp⟩ := swExpSetup (E := E)
    (sgn := fun x ↦ g x / (‖g x‖ : ℂ)) (L := L) (L₀ := L₀) (L₁ := L₁) (ML := ML) (MW := MW)
    (hg_meas.div (Complex.continuous_ofReal.comp_stronglyMeasurable hg_meas.norm))
    ((hg_meas.norm.measurable.pow_const pθ).mul hwθ'_meas.ennreal_toReal).log
    hw₀_meas.measurable_mk.ennreal_toReal.log hw₁_meas.measurable_mk.ennreal_toReal.log
    (fun x hx ↦ by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hgx_pos x hx).le,
      div_self (hgx_pos x hx).ne'])
    (fun x hx ↦ by simpa only [L, hgn x] using (hpt x hx).2.1) (fun x hx ↦ (hpt x hx).2.2.1)
    (fun x hx ↦ (hpt x hx).2.2.2.1) (1 / p₀) (-(1 / p₀)) (1 / p₁ - 1 / p₀) (1 / p₀) (-(1 / p₁))
  let a x := (1 / p₀) * L x + -(1 / p₀) * L₀ x
  let b x := (1 / p₁ - 1 / p₀) * L x + (1 / p₀) * L₀ x + -(1 / p₁) * L₁ x
  let cfun x := (g x / (‖g x‖ : ℂ)) * Complex.exp (a x : ℂ)
  let Ma := |1 / p₀| * ML + |-(1 / p₀)| * MW
  let Mb := |1 / p₁ - 1 / p₀| * ML + |1 / p₀| * MW + |-(1 / p₁)| * MW
  have hEfin₀ := measure_withDensity_lt_top_of_bound hw₀_eq hEm hEfin (fun x hx ↦ (hw₀_bd x hx).2)
  have hEfin₁ := measure_withDensity_lt_top_of_bound hw₁_eq hEm hEfin (fun x hx ↦ (hw₁_bd x hx).2)
  let fn (z : ℂ) := E.indicator fun x ↦ cfun x * Complex.exp (z * (b x : ℂ))
  have hMb0 : 0 ≤ Mb := by positivity
  have hbd_pt (z : ℂ) x (hx : x ∈ E) :=
    norm_mul_exp_real_le (z := z) (Real.exp_pos Ma).le (hc_bd x hx) (hb_bd x hx)
  have hmem₀ (z : ℂ) := (memLp_indicator_bound (p := p₀) hEm hEfin₀
    (stronglyMeasurable_mul_exp hcfun_meas hb_meas z) (by positivity) (hbd_pt z)).1
  have hmem₁ (z : ℂ) := (memLp_indicator_bound (p := p₁) hEm hEfin₁
    (stronglyMeasurable_mul_exp hcfun_meas hb_meas z) (by positivity) (hbd_pt z)).1
  let H₀ (z : ℂ) := (hmem₀ z).toLp (fn z); let H₁ (z : ℂ) := (hmem₁ z).toLp (fn z)
  have hH₀_diff := differentiable_lpExpFamily (ν := μ.withDensity w₀) (p := p₀) hEm hEfin₀
    hcfun_meas hb_meas (Real.exp_pos _).le hMb0 hc_bd hb_bd
  have hH₁_diff := differentiable_lpExpFamily (ν := μ.withDensity w₁) (p := p₁) hEm hEfin₁
    hcfun_meas hb_meas (Real.exp_pos _).le hMb0 hc_bd hb_bd
  have hρm := aemeasurable_weightedLpAmbientDensity μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₁_meas
  have hρp := ae_pos_lt_top_weightedLpAmbientDensity μ (p₀ := p₀) (p₁ := p₁) hw₀_pos hw₁_pos
  have hagree (z : ℂ) : CC.fstToSum (H₀ z) = CC.sndToSum (H₁ z) := CC.sumSpace_ext <| by
    rw [CC.sumSpaceEmbed_fstToSum, CC.sumSpaceEmbed_sndToSum]
    refine Lp.ext <| (ae_withDensity_iff_of_pos hρm hρp).2 ?_
    filter_upwards [coeFn_weightedLpCouple_embed₀ μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos
        hw₁_meas hw₁_pos (H₀ z),
      coeFn_weightedLpCouple_embed₁ μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos
        hw₁_meas hw₁_pos (H₁ z),
      (ae_withDensity_iff_of_pos hw₀_meas hw₀_pos).1 (hmem₀ z).coeFn_toLp,
      (ae_withDensity_iff_of_pos hw₁_meas hw₁_pos).1 (hmem₁ z).coeFn_toLp] with x h0 h1 h2 h3
    rw [h0, h1, h2, h3]
  have hnorm_H₀ (t : ℝ) : ‖H₀ ((t : ℂ) * I)‖ = 1 := norm_lpExp_eq_one hpθp hw₀_meas hw₀_eq
    ((stronglyMeasurable_mul_exp hcfun_meas hb_meas _).indicator hEm) (hmem₀ _)
    (fun _ hx ↦ indicator_of_notMem hx _) (fun x hx ↦ by simp [g, hh_supp x hx]) hg_int
    fun x hx ↦ by
      obtain ⟨_, _, _, _, _, w0p, _, wtp, w0t, _, wtt, _⟩ := hpt x hx
      refine ⟨?_, hgx_pos x hx, w0p, wtp, w0t, wtt⟩
      dsimp only [fn]; rw [indicator_of_mem hx, hnorm_exp _ x hx]; congr 1; simp [L, L₀]; ring
  have hnorm_H₁ (t : ℝ) : ‖H₁ (1 + (t : ℂ) * I)‖ = 1 := norm_lpExp_eq_one hpθp hw₁_meas hw₁_eq
    ((stronglyMeasurable_mul_exp hcfun_meas hb_meas _).indicator hEm) (hmem₁ _)
    (fun _ hx ↦ indicator_of_notMem hx _) (fun x hx ↦ by simp [g, hh_supp x hx]) hg_int
    fun x hx ↦ by
      obtain ⟨_, _, _, _, _, _, w1p, wtp, _, w1t, wtt, _⟩ := hpt x hx
      refine ⟨?_, hgx_pos x hx, w1p, wtp, w1t, wtt⟩
      dsimp only [fn]; rw [indicator_of_mem hx, hnorm_exp _ x hx]; congr 1; simp [L, L₁]; ring
  have hfn_θ : fn (θ : ℂ) = g := funext fun x ↦ by
    by_cases hx : x ∈ E
    · obtain ⟨_, _, _, _, hlog, _, _, wtp, _⟩ := hpt x hx
      have hab : a x + θ * b x = Real.log ‖g x‖ := by
        rw [show a x + θ * b x = (1 / pθ) * L x - (((1 - θ) / p₀) * L₀ x + (θ / p₁) * L₁ x) by
          dsimp [a, b]; rw [one_div pθ, inv_interpExponent]; ring, ← hlog,
          show L x = pθ * Real.log ‖g x‖ + Real.log (wθ' x).toReal by dsimp [L]; rw [Real.log_mul
            (Real.rpow_pos_of_pos (hgx_pos x hx) _).ne' wtp.ne', Real.log_rpow (hgx_pos x hx)]]
        dsimp only [pθ, wθ', w₀', w₁']
        rw [mul_add, ← mul_assoc, one_div_mul_cancel hpθp.ne', one_mul]; ring
      dsimp only [fn, cfun]; rw [indicator_of_mem hx, mul_assoc, ← Complex.exp_add, ← ofReal_mul,
        ← ofReal_add, hab, ← ofReal_exp, Real.exp_log (hgx_pos x hx),
        div_mul_cancel₀ _ (ofReal_ne_zero.2 (hgx_pos x hx).ne')]
    · simp [fn, g, hh_supp x hx, indicator_of_notMem hx]
  have htrace (ε : ℝ) (hε : 0 < ε) : ∃ tr : CC.stripTraces,
      CC.stripEval (θ : ℂ) tr = CC.fstToSum (H₀ (θ : ℂ)) ∧ ‖tr‖ ≤ Real.exp ε := by
    have hg_diff : Differentiable ℂ (swGaussian ε θ) := by unfold swGaussian; fun_prop
    let mkC₀ {B : Type _} [NormedAddCommGroup B] [NormedSpace ℂ B] (r : ℝ) (H : ℂ → B)
        (hH : Differentiable ℂ H) (hn : ∀ t : ℝ, ‖H ((r : ℂ) + (t : ℂ) * I)‖ = 1) : C₀(ℝ, B) :=
      ⟨⟨fun t ↦ swGaussian ε θ ((r : ℂ) + (t : ℂ) * I) • H ((r : ℂ) + (t : ℂ) * I),
        (hg_diff.continuous.comp (by fun_prop)).smul (hH.continuous.comp (by fun_prop))⟩,
        squeeze_zero_norm (fun t ↦ by rw [norm_smul, hn, mul_one])
          (tendsto_norm_swGaussian hε θ r)⟩
    let g₀ := mkC₀ 0 H₀ hH₀_diff (by simpa using hnorm_H₀)
    let g₁ := mkC₀ 1 H₁ hH₁_diff (by simpa using hnorm_H₁)
    have hstrip : CC.IsStripFunction (fun z ↦ swGaussian ε θ z • CC.fstToSum (H₀ z)) (g₀, g₁) := by
      refine ⟨(hg_diff.smul (CC.fstToSum.differentiable.comp hH₀_diff)).diffContOnCl,
        isBounded_iff_forall_norm_le.2 ⟨Real.exp ε * (Real.exp Ma * Real.exp Mb *
          (((μ.withDensity w₀) E) ^ (1 / p₀)).toReal), ?_⟩,
        fun _ ↦ by simp [g₀, mkC₀], fun t ↦ by simp [g₁, mkC₀, hagree]⟩
      rintro _ ⟨z, hz, rfl⟩; rw [norm_smul]
      have hH₀_bd : ‖H₀ z‖ ≤
          Real.exp Ma * Real.exp Mb * (((μ.withDensity w₀) E) ^ (1 / p₀)).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae (hmem₀ z).coeFn_toLp]
        have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (a := ENNReal.ofReal
          (Real.exp Ma * Real.exp Mb)) ENNReal.ofReal_ne_top
          (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 (fact_pos (p := p₀)).le) hEfin₀.ne).ne)
          (memLp_indicator_bound (p := p₀) hEm hEfin₀ (stronglyMeasurable_mul_exp hcfun_meas hb_meas
            z) (by positivity) fun x hx ↦ (hbd_pt z x hx).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_of_le_one_left hMb0 (abs_le.2 ⟨by linarith [hz.1], hz.2⟩)))
            (Real.exp_pos _).le)).2
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
      exact mul_le_mul (norm_swGaussian_le hε.le hθ hz) ((CC.norm_fstToSum_le _).trans hH₀_bd)
        (norm_nonneg _) (Real.exp_pos _).le
    refine ⟨⟨(g₀, g₁), CC.mem_stripTraces_iff.2 ⟨_, hstrip⟩⟩,
      by rw [CC.stripEval_apply, CC.stripFunction_eq hstrip (by simpa using hθ)]; simp [swGaussian],
      norm_prod_le_iff.2 ⟨(ZeroAtInftyContinuousMap.norm_le (Real.exp_pos _).le).2 fun t ↦ by
          simpa [g₀, mkC₀, norm_smul, hnorm_H₀] using
            norm_swGaussian_le hε.le hθ (z := (t : ℂ) * I) (by simp),
        (ZeroAtInftyContinuousMap.norm_le (Real.exp_pos _).le).2 fun t ↦ by
          simpa [g₁, mkC₀, norm_smul, hnorm_H₁] using
            norm_swGaussian_le hε.le hθ (z := 1 + (t : ℂ) * I) (by simp)⟩⟩
  obtain ⟨tr₁, htr₁_eval, _⟩ := htrace 1 one_pos
  let v_unit : CC.ComplexMethodSpace θ := ComplexMethodSpace.mk θ tr₁
  have hv_unit_norm : ‖v_unit‖ ≤ 1 := ge_of_tendsto (x := 𝓝[Ioi (0 : ℝ)] 0)
    (by simpa using (Real.continuous_exp.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by
      obtain ⟨tr, htr_eval, htr_norm⟩ := htrace ε hε
      rw [show v_unit = ComplexMethodSpace.mk θ tr from
        ComplexMethodSpace.mk_eq_mk_iff.2 (htr₁_eval.trans htr_eval.symm)]
      exact (ComplexMethodSpace.norm_mk_le tr).trans htr_norm)
  refine ⟨(N : ℂ) • v_unit, Lp.ext <| (ae_withDensity_iff_of_pos hρm hρp).2 ?_, by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hN_pos.le]
    exact (mul_le_mul_of_nonneg_left hv_unit_norm hN_pos.le).trans_eq (mul_one _)⟩
  rw [show CC.sumSpaceEmbed (ComplexMethodSpace.toSum ((N : ℂ) • v_unit)) =
      (N : ℂ) • CC.embed₀ (H₀ (θ : ℂ)) by
    rw [map_smul, map_smul, ComplexMethodSpace.toSum_mk, htr₁_eval, CC.sumSpaceEmbed_fstToSum]]
  filter_upwards [(ae_withDensity_iff_of_pos hρm hρp).1
      (Lp.coeFn_smul (N : ℂ) (CC.embed₀ (H₀ (θ : ℂ)))),
    coeFn_weightedLpCouple_embed₀ μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos
      (H₀ (θ : ℂ)),
    (ae_withDensity_iff_of_pos hw₀_meas hw₀_pos).1 (hmem₀ (θ : ℂ)).coeFn_toLp,
    coeFn_weightedLpAmbientEmbed μ hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ (hh_mem.toLp h),
    (ae_withDensity_iff_of_pos (aemeasurable_steinWeissWeight hw₀_meas hw₁_meas)
      (ae_pos_lt_top_steinWeissWeight (p₀ := p₀) (p₁ := p₁) fact_pos fact_pos hθ hw₀_pos
        hw₁_pos)).1 hh_mem.coeFn_toLp] with x hsm hem hto hamb hlp
  have hto' : (H₀ (θ : ℂ) : α → ℂ) x = fn (θ : ℂ) x := hto
  rw [hsm, Pi.smul_apply, smul_eq_mul, hem, hto', hfn_θ, hamb, hlp]
  dsimp [g]; rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 hN_pos.ne')]
private theorem exists_complexMethod_of_lp
    [hpθ : Fact (1 ≤ ENNReal.ofReal (interpExponent p₀ p₁ θ))] (hθ : θ ∈ Icc 0 1)
    (f : Lp ℂ (ENNReal.ofReal (interpExponent p₀ p₁ θ))
      (μ.withDensity (steinWeissWeight p₀ p₁ θ w₀ w₁))) :
    ∃ v : (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
        hw₀_meas hw₀_pos hw₁_meas hw₁_pos).ComplexMethodSpace θ,
      (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos).sumSpaceEmbed
          (ComplexMethodSpace.toSum v) =
        weightedLpAmbientEmbed μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ f ∧
      ‖v‖ ≤ ‖f‖ := by
  let pθ := interpExponent p₀ p₁ θ; have hpθp : 0 < pθ := interpExponent_pos fact_pos fact_pos hθ
  let wθ := steinWeissWeight p₀ p₁ θ w₀ w₁
  let wθ' := steinWeissWeight p₀ p₁ θ (hw₀_meas.mk w₀) (hw₁_meas.mk w₁)
  have hwθ_meas := aemeasurable_steinWeissWeight (p₀ := p₀) (p₁ := p₁) (θ := θ) hw₀_meas hw₁_meas
  have hwθ_pos :=
    ae_pos_lt_top_steinWeissWeight (p₀ := p₀) (p₁ := p₁) fact_pos fact_pos hθ hw₀_pos hw₁_pos
  have hwθ_eq : wθ =ᵐ[μ] wθ' := ae_eq_steinWeissWeight_mk hw₀_meas hw₁_meas
  have hf_meas := (Lp.aestronglyMeasurable f).mono_ac (ac_withDensity_of_pos hwθ_meas hwθ_pos)
  let u := hf_meas.mk f; have hu_meas := hf_meas.stronglyMeasurable_mk
  have hu_eq := hf_meas.ae_eq_mk; let E := swExhaustion μ (hw₀_meas.mk w₀) (hw₁_meas.mk w₁) u
  have hEm (k : ℕ) :=
    measurableSet_swExhaustion μ hw₀_meas.measurable_mk hw₁_meas.measurable_mk hu_meas k
  have hmem_ind {S : Set α} (hSm : MeasurableSet S) :
      MemLp (S.indicator u) (ENNReal.ofReal pθ) (μ.withDensity wθ) := by
    refine lt_of_le_of_lt ?_ (Lp.eLpNorm_lt_top f)
    rw [eLpNorm_congr_ae ((ae_withDensity_iff_of_pos hwθ_meas hwθ_pos).2 hu_eq)]
    exact eLpNorm_mono ((hu_meas.indicator hSm).aestronglyMeasurable.mono_ac
      (withDensity_absolutelyContinuous μ wθ)) fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, u]
  let fk (k : ℕ) := (hmem_ind (hEm k)).toLp ((E k).indicator u)
  have hfk_tendsto : Tendsto fk atTop (𝓝 f) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hae_sub (k : ℕ) : eLpNorm ((fk k : α → ℂ) - (f : α → ℂ))
        (ENNReal.ofReal pθ) (μ.withDensity wθ) =
        (∫⁻ x, ‖(E k).indicator u x - u x‖ₑ ^ pθ * wθ' x ∂μ) ^ (1 / pθ) := by
      have hae : ((fk k : α → ℂ) - (f : α → ℂ)) =ᵐ[μ.withDensity wθ]
          fun x ↦ (E k).indicator u x - u x := by
        filter_upwards [(hmem_ind (hEm k)).coeFn_toLp,
          (ae_withDensity_iff_of_pos hwθ_meas hwθ_pos).2 hu_eq] with x h1 h2
        rw [Pi.sub_apply, h1, h2]
      rw [eLpNorm_congr_ae hae, eLpNorm_withDensity_ofReal (w := wθ)
        (f := fun x ↦ (E k).indicator u x - u x) hwθ_meas hpθp
        ((hu_meas.indicator (hEm k)).sub hu_meas).aestronglyMeasurable]
      exact congrArg (· ^ (1 / pθ)) (lintegral_congr_ae (hwθ_eq.mono fun x hx ↦ by simp only [hx]))
    change Tendsto (fun k ↦ eLpNorm ((fk k : α → ℂ) - (f : α → ℂ)) _ _) atTop (𝓝 0)
    simp_rw [hae_sub]
    have hdom_fin : ∫⁻ x, ‖u x‖ₑ ^ pθ * wθ' x ∂μ ≠ ⊤ := fun ht ↦ by
      have hlt := Lp.eLpNorm_lt_top f
      rw [eLpNorm_congr_ae ((ae_withDensity_iff_of_pos hwθ_meas hwθ_pos).2 hu_eq),
        eLpNorm_withDensity_ofReal (w := wθ) hwθ_meas hpθp hu_meas.aestronglyMeasurable,
        show ∫⁻ x, ‖u x‖ₑ ^ pθ * wθ x ∂μ = ∫⁻ x, ‖u x‖ₑ ^ pθ * wθ' x ∂μ from
          lintegral_congr_ae (hwθ_eq.mono fun x hx ↦ by dsimp only; rw [hx]),
        ht, ENNReal.top_rpow_of_pos (one_div_pos.2 hpθp)] at hlt; exact hlt.false
    have hlint : Tendsto (fun k ↦ ∫⁻ x, ‖(E k).indicator u x - u x‖ₑ ^ pθ * wθ' x ∂μ)
        atTop (𝓝 0) := by
      simpa using tendsto_lintegral_of_dominated_convergence (μ := μ)
        (F := fun k x ↦ ‖(E k).indicator u x - u x‖ₑ ^ pθ * wθ' x) (f := fun _ ↦ 0)
        (bound := fun x ↦ ‖u x‖ₑ ^ pθ * wθ' x)
        (fun k ↦ (((hu_meas.indicator (hEm k)).sub hu_meas).eNorm.pow_const pθ).mul
          (measurable_steinWeissWeight hw₀_meas.measurable_mk hw₁_meas.measurable_mk))
        (fun k ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ E k <;> simp [hx, ENNReal.zero_rpow_of_pos hpθp]) hdom_fin <| by
          filter_upwards [ae_eventually_mem_swExhaustion μ hw₀_meas hw₀_pos hw₁_meas hw₁_pos u]
            with x hx
          by_cases hux : u x = 0
          · have h0 (k : ℕ) : (E k).indicator u x = 0 := by by_cases h : x ∈ E k <;> simp [h, hux]
            simp [hux, h0, ENNReal.zero_rpow_of_pos hpθp]
          · refine tendsto_const_nhds.congr' ((hx hux).mono fun k hk ↦ ?_)
            simp [E, indicator_of_mem hk, ENNReal.zero_rpow_of_pos hpθp]
    have hcomp := (ENNReal.continuous_rpow_const (y := 1 / pθ)).continuousAt.tendsto.comp hlint
    rwa [ENNReal.zero_rpow_of_pos (one_div_pos.2 hpθp)] at hcomp
  choose vk hvk_eq hvk_norm using fun k ↦ exists_complexMethod_of_bounded hw₀_meas hw₀_pos hw₁_meas
    hw₁_pos hθ (hEm k) (measure_swExhaustion_lt_top μ _ _ u k) (c := (k + 1 : ℝ)⁻¹)
    (C := (k + 1 : ℝ)) (by positivity) (hu_meas.indicator (hEm k))
    (fun _ hx ↦ indicator_of_notMem hx _) (fun x hx ↦ by simpa [indicator_of_mem hx] using hx.2)
    (fun x hx ↦ hx.1.1.1.2) (fun x hx ↦ hx.1.1.2) (hmem_ind (hEm k))
  let CC := weightedLpCouple μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos
  have hvk_dist (k m : ℕ) (hkm : k ≤ m) : ‖vk m - vk k‖ ≤ ‖fk m - fk k‖ := by
    have hSm : MeasurableSet (E m \ E k) := (hEm m).diff (hEm k)
    obtain ⟨w, hw_eq, hw_norm⟩ := exists_complexMethod_of_bounded hw₀_meas hw₀_pos hw₁_meas
      hw₁_pos hθ hSm ((measure_mono sdiff_subset).trans_lt (measure_swExhaustion_lt_top μ _ _ u m))
      (c := (m + 1 : ℝ)⁻¹) (C := (m + 1 : ℝ)) (by positivity) (hu_meas.indicator hSm)
      (fun _ hx ↦ indicator_of_notMem hx _) (fun x hx ↦ by simpa [indicator_of_mem hx] using hx.1.2)
      (fun x hx ↦ hx.1.1.1.1.2) (fun x hx ↦ hx.1.1.1.2) (hmem_ind hSm)
    have hdiff_lp : (hmem_ind hSm).toLp ((E m \ E k).indicator u) = fk m - fk k := Lp.ext <| by
      filter_upwards [(hmem_ind hSm).coeFn_toLp, Lp.coeFn_sub (fk m) (fk k),
        (hmem_ind (hEm m)).coeFn_toLp, (hmem_ind (hEm k)).coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, h4]; by_cases hxk : x ∈ E k
      · have hxm : x ∈ E m := monotone_swExhaustion μ _ _ u hkm hxk
        dsimp only [E, u] at hxk hxm ⊢; simp [indicator, hxk, hxm]
      · by_cases hxm : x ∈ E m <;> (dsimp only [E, u] at hxk hxm ⊢; simp [indicator, hxm, hxk])
    have hvw : vk m - vk k = w :=
      ComplexMethodSpace.toSum_injective <| CC.sumSpaceEmbed_injective <| by
        rw [map_sub, map_sub, hvk_eq m, hvk_eq k, ← map_sub, hw_eq, hdiff_lp]
    rwa [← hvw, hdiff_lp] at hw_norm
  have hcauchy : CauchySeq vk := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hfk_tendsto.cauchySeq ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩; rcases le_total k m with hkm | hmk
    · rw [dist_eq_norm]
      exact (hvk_dist k m hkm).trans_lt (by simpa [dist_eq_norm] using hN m hm k hk)
    · rw [dist_comm, dist_eq_norm]
      exact (hvk_dist m k hmk).trans_lt (by simpa [dist_eq_norm] using hN k hk m hm)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨v, tendsto_nhds_unique
    ((CC.sumSpaceEmbed.continuous.comp ComplexMethodSpace.toSum.continuous).tendsto v |>.comp hv)
    (((weightedLpAmbientEmbed μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos
      hθ).continuous.tendsto f |>.comp hfk_tendsto).congr fun k ↦ (hvk_eq k).symm),
    le_of_tendsto_of_tendsto hv.norm hfk_tendsto.norm (Eventually.of_forall hvk_norm)⟩
private theorem lintegral_exhaustion_step_le (hθ : θ ∈ Icc 0 1)
    (g : (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
      hw₀_meas hw₀_pos hw₁_meas hw₁_pos).stripTraces)
    {u : α → ℂ} (hu_meas : StronglyMeasurable u)
    (hu_eq : ((weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
      hw₀_meas hw₀_pos hw₁_meas hw₁_pos).sumSpaceEmbed ((weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
      hw₀_meas hw₀_pos hw₁_meas hw₁_pos).stripFunction g (θ : ℂ)) : α → ℂ) =ᵐ[μ] u) (n : ℕ) :
    let E := swExhaustion μ (hw₀_meas.mk w₀) (hw₁_meas.mk w₁) u n
    ∫⁻ x, ‖E.indicator u x‖ₑ ^ interpExponent p₀ p₁ θ *
        steinWeissWeight p₀ p₁ θ (hw₀_meas.mk w₀) (hw₁_meas.mk w₁) x ∂μ ≤
      ENNReal.ofReal ‖g‖ ^ interpExponent p₀ p₁ θ := by
  intro E; have hp₀1 := ENNReal.one_le_ofReal.1 hp₀.out
  have hp₁1 := ENNReal.one_le_ofReal.1 hp₁.out; let pθ := interpExponent p₀ p₁ θ
  have hpθp : 0 < pθ := interpExponent_pos fact_pos fact_pos hθ
  have : Fact (1 ≤ ENNReal.ofReal pθ) := fact_one_le_ofReal_interpExponent hp₀1 hp₁1 hθ
  let wθ := steinWeissWeight p₀ p₁ θ w₀ w₁; let w₀' := hw₀_meas.mk w₀; let w₁' := hw₁_meas.mk w₁
  let wθ' := steinWeissWeight p₀ p₁ θ w₀' w₁'
  let CC := weightedLpCouple μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos
  have hρ_meas := aemeasurable_weightedLpAmbientDensity μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₁_meas
  have hρ_pos := ae_pos_lt_top_weightedLpAmbientDensity μ (p₀ := p₀) (p₁ := p₁) hw₀_pos hw₁_pos
  have hwθ_meas := aemeasurable_steinWeissWeight (p₀ := p₀) (p₁ := p₁) (θ := θ) hw₀_meas hw₁_meas
  have hwθ_eq : wθ =ᵐ[μ] wθ' := ae_eq_steinWeissWeight_mk hw₀_meas hw₁_meas
  have hEm := measurableSet_swExhaustion μ hw₀_meas.measurable_mk hw₁_meas.measurable_mk hu_meas n
  let c : ℝ := (n + 1 : ℝ)⁻¹; let C : ℝ := (n + 1 : ℝ)
  have hC : 0 < C := Nat.cast_add_one_pos n; have hc : 0 < c := inv_pos.2 hC
  have hE_finθ := measure_withDensity_lt_top_of_bound hwθ_eq hEm
    (measure_swExhaustion_lt_top μ w₀' w₁' u n) fun x hx ↦ (swPointwiseBounds (p₀ := p₀) (p₁ := p₁)
      fact_pos fact_pos hθ hc hC one_pos hx.2 hx.1.1.1.2 hx.1.1.2).2.2.2.2.2.2.2.2.2.2.2
  have hN_lt := (memLp_indicator_bound (p := pθ) hEm hE_finθ hu_meas hC.le fun x hx ↦ hx.2.2).1
  let N : ℝ := (eLpNorm (E.indicator u) (ENNReal.ofReal pθ) (μ.withDensity wθ)).toReal
  have hInt_eq_ofReal : ∫⁻ x, ‖E.indicator u x‖ₑ ^ pθ * wθ' x ∂μ = ENNReal.ofReal N ^ pθ :=
    lintegral_rpow_eq_ofReal_pow hwθ_meas hwθ_eq hpθp (hu_meas.indicator hEm).aestronglyMeasurable
      hN_lt
  by_cases hN0 : N = 0
  · rw [hInt_eq_ofReal, hN0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hpθp]; exact zero_le
  have hN_pos : 0 < N := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hN0)
  have hpt x (hx : x ∈ E) :=
    swPointwiseBounds (p₀ := p₀) (p₁ := p₁) fact_pos fact_pos hθ hc hC hN_pos hx.2 hx.1.1.1.2
      hx.1.1.2
  have hwθ'_meas := measurable_steinWeissWeight (p₀ := p₀) (p₁ := p₁) (θ := θ)
    hw₀_meas.measurable_mk hw₁_meas.measurable_mk
  let φ x := (‖u x‖ / N) ^ pθ * (wθ' x).toReal
  have hφ_meas : Measurable φ :=
    ((hu_meas.norm.measurable.div_const N).pow_const pθ).mul hwθ'_meas.ennreal_toReal
  have hφ_int : ∫⁻ x in E, ENNReal.ofReal (φ x) ∂μ = 1 := by
    rw [← lintegral_indicator hEm, show (fun x ↦ E.indicator (fun y ↦ ENNReal.ofReal (φ y)) x) =
        fun x ↦ (ENNReal.ofReal N ^ pθ)⁻¹ * (‖E.indicator u x‖ₑ ^ pθ * wθ' x) from funext fun x ↦ by
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx, indicator_of_mem hx]; dsimp [φ]
        rw [Real.div_rpow (norm_nonneg _) hN_pos.le, div_mul_eq_mul_div,
          ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hN_pos _),
          ENNReal.ofReal_rpow_of_pos hN_pos, div_eq_mul_inv, mul_comm,
          ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpθp.le, ofReal_norm,
          ENNReal.ofReal_toReal (hpt x hx).2.2.2.2.2.2.2.2.2.2.1]
      · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hpθp],
      lintegral_const_mul'' (f := fun x ↦ ‖E.indicator u x‖ₑ ^ pθ * wθ' x) _
        (((hu_meas.indicator hEm).eNorm.aemeasurable.pow_const pθ).mul hwθ'_meas.aemeasurable),
      hInt_eq_ofReal]
    exact ENNReal.inv_mul_cancel (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hN_pos)
      ENNReal.ofReal_ne_top).ne' (ENNReal.rpow_lt_top_of_nonneg hpθp.le ENNReal.ofReal_ne_top).ne
  let L x := Real.log (φ x); let L₀ x := Real.log (w₀' x).toReal
  let L₁ x := Real.log (w₁' x).toReal; let MW := max |Real.log c| |Real.log C|
  let ML := max |Real.log ((c / N) ^ pθ * c)| |Real.log ((C / N) ^ pθ * C)|
  obtain ⟨hb_meas, hcfun_meas, hc_bd, hb_bd, hnorm_ψ⟩ := swExpSetup (E := E)
    (sgn := fun x ↦ star (u x) / (‖u x‖ : ℂ)) (L := L) (L₀ := L₀) (L₁ := L₁) (ML := ML) (MW := MW)
    ((Complex.continuous_conj.comp_stronglyMeasurable hu_meas).div
      (Complex.continuous_ofReal.comp_stronglyMeasurable hu_meas.norm))
    hφ_meas.log hw₀_meas.measurable_mk.ennreal_toReal.log hw₁_meas.measurable_mk.ennreal_toReal.log
    (fun x hx ↦ by
      have hp : 0 < ‖u x‖ := hc.trans_le hx.2.1
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne'])
    (fun x hx ↦ (hpt x hx).2.1) (fun x hx ↦ (hpt x hx).2.2.1) (fun x hx ↦ (hpt x hx).2.2.2.1)
    (1 - 1 / p₀) (1 / p₀) (1 / p₀ - 1 / p₁) (-(1 / p₀)) (1 / p₁)
  let a x := (1 - 1 / p₀) * L x + (1 / p₀) * L₀ x
  let b x := (1 / p₀ - 1 / p₁) * L x + -(1 / p₀) * L₀ x + (1 / p₁) * L₁ x
  let cfun x := (star (u x) / (‖u x‖ : ℂ)) * Complex.exp (a x : ℂ)
  let Ma := |1 - 1 / p₀| * ML + |1 / p₀| * MW
  let Mb := |1 / p₀ - 1 / p₁| * ML + |-(1 / p₀)| * MW + |1 / p₁| * MW
  have hρ_ge : ∀ᵐ x ∂μ, x ∈ E → ENNReal.ofReal c ≤ weightedLpAmbientDensity μ p₀ p₁ w₀ w₁ x := by
    filter_upwards [hw₀_meas.ae_eq_mk, hw₁_meas.ae_eq_mk] with x hx₀ hx₁ hx
    have hcomb (p : ℝ) (hp1 : 1 ≤ p) {w : α → ℝ≥0∞} (hwc : ENNReal.ofReal c ≤ w x) :
        ENNReal.ofReal c ≤ w x ^ (1 / p) * sigmaFiniteDensity μ x ^ (1 - 1 / p) :=
      have h1 : 0 ≤ 1 / p := one_div_nonneg.2 (zero_lt_one.trans_le hp1).le
      have h2 : 0 ≤ 1 - 1 / p := sub_nonneg.2 (div_le_self zero_le_one hp1)
      (by rw [← ENNReal.rpow_add_of_nonneg _ _ h1 h2, add_sub_cancel, ENNReal.rpow_one] :
        ENNReal.ofReal c = _).trans_le
        (mul_le_mul' (ENNReal.rpow_le_rpow hwc h1) (ENNReal.rpow_le_rpow hx.1.2 h2))
    exact le_min hx.1.2 (le_min (hcomb p₀ hp₀1 (hx₀ ▸ hx.1.1.1.2.1))
      (hcomb p₁ hp₁1 (hx₁ ▸ hx.1.1.2.1)))
  let G := dualExpFunctional hρ_meas hρ_pos hEm hc hρ_ge hcfun_meas hb_meas
    (Real.exp_pos Ma).le hc_bd hb_bd
  have hG_diff := differentiable_dualExpFunctional hρ_meas hρ_pos hEm hc hρ_ge
    hcfun_meas hb_meas (Real.exp_pos Ma).le (by positivity) hc_bd hb_bd
  let Φ (z : ℂ) : ℂ := G z (CC.sumSpaceEmbed (CC.stripFunction g z))
  have hH_dc := CC.sumSpaceEmbed.differentiable.comp_diffContOnCl
    (CC.isStripFunction_stripFunction g).diffContOnCl
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨(Real.exp Ma * Real.exp Mb / c) * (‖CC.sumSpaceEmbed‖ * ‖g‖), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hGz : ‖G z‖ ≤ Real.exp Ma * Real.exp Mb / c :=
      (norm_dualExpFunctional_le hρ_meas hρ_pos hEm hc hρ_ge hcfun_meas hb_meas
        (Real.exp_pos Ma).le hc_bd hb_bd z).trans <| div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_of_le_one_left (by positivity)
          (abs_le.2 ⟨by linarith [hz.1], hz.2⟩))) (Real.exp_pos _).le) hc.le
    exact ((G z).le_opNorm _).trans (mul_le_mul hGz ((CC.sumSpaceEmbed.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (CC.norm_stripFunction_le g z) (norm_nonneg _)))
      (norm_nonneg _) (by positivity))
  have hΦ_bdy0 (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {0}) : ‖Φ z‖ ≤ ‖g.1.1‖ := by
    have hz0 : z = (z.im : ℂ) * I := by rw [← re_add_im z, show z.re = 0 from hz]; simp
    have hae : (CC.sumSpaceEmbed (CC.stripFunction g z) : α → ℂ) =ᵐ[μ] (g.1.1 z.im : α → ℂ) := by
      conv_lhs => rw [hz0, CC.stripFunction_mul_I, CC.sumSpaceEmbed_fstToSum]
      exact coeFn_weightedLpCouple_embed₀ μ (p₀ := p₀) (p₁ := p₁) ..
    rw [show Φ z = ∫ x, g.1.1 z.im x * E.indicator _ x ∂μ from
      integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])]
    exact (norm_integral_dual_le_lp hw₀_meas hw₀_pos hw₀_meas.ae_eq_mk hEm hφ_meas
      (fun x hx ↦ (hpt x hx).1) hφ_int (fun x hx ↦ ⟨(hpt x hx).2.2.2.2.2.1,
        (hpt x hx).2.2.2.2.2.2.2.2.1⟩) (fun x hx ↦ by
        rw [hnorm_ψ z x hx, show z.re = 0 from hz, zero_mul, add_zero])
      (g.1.1 z.im)).trans (ZeroAtInftyContinuousMap.norm_coe_le_norm _ z.im)
  have hΦ_bdy1 (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {1}) : ‖Φ z‖ ≤ ‖g.1.2‖ := by
    have hz1 : z = 1 + (z.im : ℂ) * I := by rw [← re_add_im z, show z.re = 1 from hz]; simp
    have hae : (CC.sumSpaceEmbed (CC.stripFunction g z) : α → ℂ) =ᵐ[μ] (g.1.2 z.im : α → ℂ) := by
      conv_lhs => rw [hz1, CC.stripFunction_one_add_mul_I, CC.sumSpaceEmbed_sndToSum]
      exact coeFn_weightedLpCouple_embed₁ μ (p₀ := p₀) (p₁ := p₁) ..
    rw [show Φ z = ∫ x, g.1.2 z.im x * E.indicator _ x ∂μ from
      integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])]
    exact (norm_integral_dual_le_lp hw₁_meas hw₁_pos hw₁_meas.ae_eq_mk hEm hφ_meas
      (fun x hx ↦ (hpt x hx).1) hφ_int (fun x hx ↦ ⟨(hpt x hx).2.2.2.2.2.2.1,
        (hpt x hx).2.2.2.2.2.2.2.2.2.1⟩) (fun x hx ↦ by
        rw [hnorm_ψ z x hx, show z.re = 1 from hz, one_mul]; congr 1; dsimp [a, b]; ring)
      (g.1.2 z.im)).trans (ZeroAtInftyContinuousMap.norm_coe_le_norm _ z.im)
  have hΦ_le : ‖Φ (θ : ℂ)‖ ≤ ‖g‖ := by
    have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ
      (z := (θ : ℂ)) (by simpa using hθ) ⟨hG_diff.differentiableOn.clm_apply hH_dc.differentiableOn,
        hG_diff.continuous.continuousOn.clm_apply hH_dc.continuousOn⟩ hΦ_bdd hΦ_bdy0 hΦ_bdy1
    rw [ofReal_re] at hhad
    exact hhad.trans <| (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (norm_fst_le g.1)
      (sub_nonneg.2 hθ.2)) (Real.rpow_le_rpow (norm_nonneg _) (norm_snd_le g.1) hθ.1)
      (by positivity) (by positivity)).trans_eq
      (by rw [← Real.rpow_add' (norm_nonneg _) (by simp), sub_add_cancel, Real.rpow_one]; rfl)
  have hΦ_θ : Φ (θ : ℂ) = (N : ℂ) := by
    have h1 : Φ (θ : ℂ) = ∫ x, ((N * E.indicator φ x : ℝ) : ℂ) ∂μ := by
      refine integral_congr_ae (hu_eq.mono fun x hx_eq ↦ ?_); dsimp only [CC]; rw [hx_eq]
      by_cases hx : x ∈ E
      · obtain ⟨hφp, _, _, _, hlog, _, _, wtp, _⟩ := hpt x hx
        have hux_pos : 0 < ‖u x‖ := hc.trans_le hx.2.1
        rw [indicator_of_mem hx, indicator_of_mem hx]
        have hexp : Real.exp (a x + θ * b x) = (‖u x‖ / N) ^ (pθ - 1) * (wθ' x).toReal := by
          rw [show a x + θ * b x = (1 - 1 / pθ) * L x + (1 / pθ) * Real.log (wθ' x).toReal by
              rw [hlog]; dsimp [a, b]; rw [one_div pθ, inv_interpExponent]; ring,
            Real.exp_add, mul_comm (1 - 1 / pθ), Real.exp_mul, Real.exp_log hφp,
            mul_comm (1 / pθ), Real.exp_mul, Real.exp_log wtp,
            Real.mul_rpow (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hN_pos.le) _) wtp.le,
            ← Real.rpow_mul (div_nonneg (norm_nonneg _) hN_pos.le), mul_assoc,
            ← Real.rpow_add wtp, sub_add_cancel, Real.rpow_one]
          congr 2; dsimp only [pθ]; rw [mul_sub, mul_one, mul_one_div_cancel hpθp.ne']
        rw [mul_assoc (star (u x) / (‖u x‖ : ℂ)), ← mul_assoc (u x), ← Complex.exp_add,
          ← ofReal_mul, ← ofReal_add, show u x * (star (u x) / (‖u x‖ : ℂ)) = (‖u x‖ : ℂ) by
            rw [mul_div_assoc', mul_comm (u x), Complex.star_def, Complex.conj_mul', sq,
              mul_div_cancel_right₀ _ (ofReal_ne_zero.2 hux_pos.ne')],
          ← ofReal_exp, hexp, ← ofReal_mul]; congr 1; dsimp only [φ]
        rw [show ‖u x‖ * ((‖u x‖ / N) ^ (pθ - 1) * (wθ' x).toReal) =
            N * ((‖u x‖ / N) * (‖u x‖ / N) ^ (pθ - 1) * (wθ' x).toReal) by field_simp,
          ← Real.rpow_one_add' (div_nonneg (norm_nonneg _) hN_pos.le) (by linarith), add_sub_cancel]
      · dsimp only [E] at hx ⊢; simp [indicator_of_notMem hx]
    rw [h1, integral_complex_ofReal, integral_const_mul,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ indicator_of_notMem hx _),
      setIntegral_congr_fun hEm fun x hx ↦ indicator_of_mem hx φ,
      integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem hEm fun x hx ↦ (hpt x hx).1.le)
        hφ_meas.aestronglyMeasurable, hφ_int, ENNReal.toReal_one, mul_one]
  have hN_le : N ≤ ‖g‖ := by rwa [hΦ_θ, Complex.norm_real, Real.norm_of_nonneg hN_pos.le] at hΦ_le
  rw [hInt_eq_ofReal]; exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hN_le) hpθp.le
private theorem memLp_and_eLpNorm_le_of_complexMethod (hθ : θ ∈ Icc 0 1)
    (u : (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
      hw₀_meas hw₀_pos hw₁_meas hw₁_pos).ComplexMethodSpace θ) :
    let fθ := (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
      hw₀_meas hw₀_pos hw₁_meas hw₁_pos).sumSpaceEmbed (ComplexMethodSpace.toSum u)
    MemLp (fθ : α → ℂ) (ENNReal.ofReal (interpExponent p₀ p₁ θ))
      (μ.withDensity (steinWeissWeight p₀ p₁ θ w₀ w₁)) ∧
    eLpNorm (fθ : α → ℂ) (ENNReal.ofReal (interpExponent p₀ p₁ θ))
      (μ.withDensity (steinWeissWeight p₀ p₁ θ w₀ w₁)) ≤ ENNReal.ofReal ‖u‖ := by
  let pθ := interpExponent p₀ p₁ θ; let wθ := steinWeissWeight p₀ p₁ θ w₀ w₁
  let wθ' := steinWeissWeight p₀ p₁ θ (AEMeasurable.mk w₀ hw₀_meas) (AEMeasurable.mk w₁ hw₁_meas)
  have hpθp : 0 < pθ := interpExponent_pos fact_pos fact_pos hθ
  have hρ_meas := aemeasurable_weightedLpAmbientDensity μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₁_meas
  have hρ_pos := ae_pos_lt_top_weightedLpAmbientDensity μ (p₀ := p₀) (p₁ := p₁) hw₀_pos hw₁_pos
  have hwθ_meas := aemeasurable_steinWeissWeight (p₀ := p₀) (p₁ := p₁) (θ := θ) hw₀_meas hw₁_meas
  have hwθ_eq : wθ =ᵐ[μ] wθ' := ae_eq_steinWeissWeight_mk hw₀_meas hw₁_meas
  let CC := weightedLpCouple μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos
  have hle : eLpNorm (CC.sumSpaceEmbed (ComplexMethodSpace.toSum u) : α → ℂ)
      (ENNReal.ofReal pθ) (μ.withDensity wθ) ≤ ENNReal.ofReal ‖u‖ := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨g, rfl, hg⟩ := ComplexMethodSpace.norm_lt_iff.1
      (lt_add_of_pos_right ‖u‖ (NNReal.coe_pos.2 hε))
    rw [ComplexMethodSpace.toSum_mk, TauCeti.CompatibleCouple.stripEval_apply]
    let fθ := CC.sumSpaceEmbed (CC.stripFunction g (θ : ℂ))
    have hfθ_meas := (Lp.aestronglyMeasurable fθ).mono_ac (ac_withDensity_of_pos hρ_meas hρ_pos)
    let f' := hfθ_meas.mk fθ; have hf'_meas := hfθ_meas.stronglyMeasurable_mk
    have hf'_eq : (fθ : α → ℂ) =ᵐ[μ] f' := hfθ_meas.ae_eq_mk
    let E := swExhaustion μ (AEMeasurable.mk w₀ hw₀_meas) (AEMeasurable.mk w₁ hw₁_meas) f'
    have hEm (n : ℕ) :=
      measurableSet_swExhaustion μ hw₀_meas.measurable_mk hw₁_meas.measurable_mk hf'_meas n
    have hmono : Monotone (fun n x ↦ ‖(E n).indicator f' x‖ₑ ^ pθ * wθ' x) := fun k m hkm x ↦ by
      dsimp only; by_cases hxk : x ∈ E k
      · rw [indicator_of_mem hxk, indicator_of_mem (monotone_swExhaustion μ _ _ f' hkm hxk)]
      · simp [indicator_of_notMem hxk, ENNReal.zero_rpow_of_pos hpθp]
    have hsup_eq : ∫⁻ x, ‖fθ x‖ₑ ^ pθ * wθ x ∂μ =
        ∫⁻ x, ⨆ n, (‖(E n).indicator f' x‖ₑ ^ pθ * wθ' x) ∂μ := lintegral_congr_ae <| by
      filter_upwards [hf'_eq, hwθ_eq,
        ae_eventually_mem_swExhaustion μ hw₀_meas hw₀_pos hw₁_meas hw₁_pos f'] with x hx heθ hexh
      rw [hx, heθ]; by_cases hux : f' x = 0
      · have h0 (n : ℕ) : (E n).indicator f' x = 0 := by by_cases h : x ∈ E n <;> simp [h, hux]
        simp [hux, h0, ENNReal.zero_rpow_of_pos hpθp]
      · refine le_antisymm ?_ (iSup_le fun n ↦ by
          by_cases hxE : x ∈ E n <;> simp [hxE, ENNReal.zero_rpow_of_pos hpθp])
        obtain ⟨n, hn⟩ := (hexh hux).exists
        exact le_iSup_of_le n (by simp [E, indicator_of_mem hn])
    have htr : eLpNorm (fθ : α → ℂ) (ENNReal.ofReal pθ) (μ.withDensity wθ) ≤
        ENNReal.ofReal ‖g‖ := by
      rw [eLpNorm_withDensity_ofReal (w := wθ) hwθ_meas hpθp hfθ_meas, hsup_eq,
        lintegral_iSup (f := fun n x ↦ ‖(E n).indicator f' x‖ₑ ^ pθ * wθ' x)
          (fun n ↦ ((hf'_meas.indicator (hEm n)).eNorm.pow_const pθ).mul
            (measurable_steinWeissWeight hw₀_meas.measurable_mk hw₁_meas.measurable_mk)) hmono]
      exact (ENNReal.rpow_le_rpow (iSup_le fun n ↦ lintegral_exhaustion_step_le
        hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ g hf'_meas hf'_eq n)
        (one_div_nonneg.2 hpθp.le)).trans_eq
        (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hpθp.ne', ENNReal.rpow_one])
    refine htr.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (norm_nonneg _) (NNReal.coe_nonneg ε)]
    exact ENNReal.ofReal_le_ofReal hg.le
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, hle⟩
end CoreProof
section Isometry
variable (μ : Measure α) [SigmaFinite μ] {p₀ p₁ θ : ℝ}
  [hp₀ : Fact (1 ≤ ENNReal.ofReal p₀)] [hp₁ : Fact (1 ≤ ENNReal.ofReal p₁)]
  [Fact (1 ≤ ENNReal.ofReal (interpExponent p₀ p₁ θ))] {w₀ w₁ : α → ℝ≥0∞}
  (hw₀_meas : AEMeasurable w₀ μ) (hw₀_pos : ∀ᵐ x ∂μ, 0 < w₀ x ∧ w₀ x < ⊤)
  (hw₁_meas : AEMeasurable w₁ μ) (hw₁_pos : ∀ᵐ x ∂μ, 0 < w₁ x ∧ w₁ x < ⊤) (hθ : θ ∈ Icc 0 1)
private def weightedLpToFunₗ :
    (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
        hw₀_meas hw₀_pos hw₁_meas hw₁_pos).ComplexMethodSpace θ →ₗ[ℂ]
      Lp ℂ (ENNReal.ofReal (interpExponent p₀ p₁ θ))
        (μ.withDensity (steinWeissWeight p₀ p₁ θ w₀ w₁)) := by
  let CC := weightedLpCouple μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos
  have hρm := aemeasurable_weightedLpAmbientDensity μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₁_meas
  have hρp := ae_pos_lt_top_weightedLpAmbientDensity μ (p₀ := p₀) (p₁ := p₁) hw₀_pos hw₁_pos
  have hwθm := aemeasurable_steinWeissWeight (p₀ := p₀) (p₁ := p₁) (θ := θ) hw₀_meas hw₁_meas
  have hwθp := ae_pos_lt_top_steinWeissWeight (p₀ := p₀) (p₁ := p₁) fact_pos fact_pos hθ
    hw₀_pos hw₁_pos
  have hmem (u : CC.ComplexMethodSpace θ) :=
    memLp_and_eLpNorm_le_of_complexMethod hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ u
  refine ⟨⟨fun u ↦ (hmem u).1.toLp _, fun u v ↦ Lp.ext <| ?_⟩, fun c u ↦ Lp.ext <| ?_⟩
  · have hae := Lp.coeFn_add (CC.sumSpaceEmbed (ComplexMethodSpace.toSum u))
      (CC.sumSpaceEmbed (ComplexMethodSpace.toSum v)); rw [← map_add, ← map_add] at hae
    filter_upwards [(hmem (u + v)).1.coeFn_toLp, Lp.coeFn_add ((hmem u).1.toLp _)
      ((hmem v).1.toLp _), (hmem u).1.coeFn_toLp, (hmem v).1.coeFn_toLp,
      (ae_withDensity_iff_of_pos hwθm hwθp).2 ((ae_withDensity_iff_of_pos hρm hρp).1 hae)]
      with x h1 h2 h3 h4 h5; rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  · have hae := Lp.coeFn_smul c (CC.sumSpaceEmbed (ComplexMethodSpace.toSum u))
    rw [← map_smul, ← map_smul] at hae
    filter_upwards [(hmem (c • u)).1.coeFn_toLp, Lp.coeFn_smul c ((hmem u).1.toLp _),
      (hmem u).1.coeFn_toLp, (ae_withDensity_iff_of_pos hwθm hwθp).2
        ((ae_withDensity_iff_of_pos hρm hρp).1 hae)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
private theorem weightedLpToFunₗ_comm (u : (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
    hw₀_meas hw₀_pos hw₁_meas hw₁_pos).ComplexMethodSpace θ) :
    weightedLpAmbientEmbed μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ
      (weightedLpToFunₗ μ hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ u) =
      (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos).sumSpaceEmbed
        (ComplexMethodSpace.toSum u) := Lp.ext <| (ae_withDensity_iff_of_pos
    (aemeasurable_weightedLpAmbientDensity μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₁_meas)
    (ae_pos_lt_top_weightedLpAmbientDensity μ (p₀ := p₀) (p₁ := p₁) hw₀_pos hw₁_pos)).2 <| by
  filter_upwards [coeFn_weightedLpAmbientEmbed μ hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ
      (weightedLpToFunₗ μ hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ u),
    (ae_withDensity_iff_of_pos (aemeasurable_steinWeissWeight hw₀_meas hw₁_meas)
      (ae_pos_lt_top_steinWeissWeight (p₀ := p₀) (p₁ := p₁) fact_pos fact_pos hθ hw₀_pos
        hw₁_pos)).1 (memLp_and_eLpNorm_le_of_complexMethod hw₀_meas hw₀_pos hw₁_meas hw₁_pos
          hθ u).1.coeFn_toLp] with x h1 h2; exact h1.trans h2
/-- **Calderón–Stein–Weiss Complex Interpolation Theorem.** For a `σ`-finite measure space `(α, μ)`,
finite exponents `1 ≤ p₀, p₁ < ∞`, a.e. positive and finite `AEMeasurable` weights `w₀, w₁`, and
`θ ∈ [0, 1]`, `[L^{p₀}(μ.withDensity w₀), L^{p₁}(μ.withDensity w₁)]_θ` is linearly isometric to
`L^{p_θ}(μ.withDensity w_θ)`, where `1 / p_θ = (1 - θ) / p₀ + θ / p₁` and
`w_θ = (w₀ ^ ((1 - θ) / p₀) * w₁ ^ (θ / p₁)) ^ p_θ`. -/
def weightedLpComplexMethodIsometry :
    (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
        hw₀_meas hw₀_pos hw₁_meas hw₁_pos).ComplexMethodSpace θ ≃ₗᵢ[ℂ]
      Lp ℂ (ENNReal.ofReal (interpExponent p₀ p₁ θ))
        (μ.withDensity (steinWeissWeight p₀ p₁ θ w₀ w₁)) := by
  let CC := weightedLpCouple μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos
  have hcomm := weightedLpToFunₗ_comm μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ
  let e := LinearEquiv.ofBijective (weightedLpToFunₗ μ hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ)
    ⟨fun u v huv ↦ ComplexMethodSpace.toSum_injective <| CC.sumSpaceEmbed_injective <| by
      rw [← hcomm u, ← hcomm v, huv],
    fun f ↦ by
      obtain ⟨u, hu_eq, _⟩ := exists_complexMethod_of_lp hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ f
      exact ⟨u, weightedLpAmbientEmbed_injective μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas
        hw₁_pos hθ (by rw [hcomm u, hu_eq])⟩⟩
  refine LinearIsometryEquiv.ofBounds e (fun u ↦ ?_) (fun f ↦ ?_)
  · have hm := memLp_and_eLpNorm_le_of_complexMethod hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ u
    change ‖hm.1.toLp _‖ ≤ ‖u‖; rw [Lp.norm_def, eLpNorm_congr_ae hm.1.coeFn_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.2).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg u))
  · obtain ⟨u, hu_eq, hu_norm⟩ := exists_complexMethod_of_lp hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ f
    exact (e.symm_apply_eq.2 (weightedLpAmbientEmbed_injective μ (p₀ := p₀) (p₁ := p₁)
      hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ (by rw [← hu_eq]; exact hcomm u)).symm) ▸ hu_norm
/-- The Stein–Weiss isometry commutes with the canonical ambient embeddings. -/
@[simp] theorem weightedLpAmbientEmbed_weightedLpComplexMethodIsometry
    (u : (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁)
      hw₀_meas hw₀_pos hw₁_meas hw₁_pos).ComplexMethodSpace θ) :
    weightedLpAmbientEmbed μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ
        (weightedLpComplexMethodIsometry μ hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ u) =
      (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos).sumSpaceEmbed
        (ComplexMethodSpace.toSum u) :=
  weightedLpToFunₗ_comm μ hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ u
/-- The inverse Stein–Weiss isometry commutes with the canonical ambient embeddings. -/
@[simp] theorem sumSpaceEmbed_toSum_weightedLpComplexMethodIsometry_symm
    (f : Lp ℂ (ENNReal.ofReal (interpExponent p₀ p₁ θ))
      (μ.withDensity (steinWeissWeight p₀ p₁ θ w₀ w₁))) :
    (weightedLpCouple μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos).sumSpaceEmbed
        (ComplexMethodSpace.toSum
          ((weightedLpComplexMethodIsometry μ hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ).symm f)) =
      weightedLpAmbientEmbed μ (p₀ := p₀) (p₁ := p₁) hw₀_meas hw₀_pos hw₁_meas hw₁_pos hθ f := by
  rw [← weightedLpAmbientEmbed_weightedLpComplexMethodIsometry,
    LinearIsometryEquiv.apply_symm_apply]
end Isometry
end MainProof

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witness
/-- Concrete interpolated exponent evaluation: `interpExponent 2 4 (1 / 2) = 8 / 3`. -/
theorem interpExponent_two_four_half : interpExponent 2 4 (1 / 2) = 8 / 3 := by
  rw [interpExponent_def]; norm_num
/-- Concrete `[Nontrivial]` witness of the Calderón–Stein–Weiss isometry on `Bool` with counting
measure, `p₀ = 2, p₁ = 4`, `θ = 1 / 2` (`p_θ = 8 / 3`), and `w₀ = 1`, `w₁ b = if b then 256 else 1`:
the indicator of `{true}` gives a nonzero element of norm `2`. -/
theorem exists_nontrivial_weightedLpComplexMethod_norm_eq_two :
    let w₀ : Bool → ℝ≥0∞ := fun _ ↦ 1
    let w₁ : Bool → ℝ≥0∞ := fun b ↦ if b then 256 else 1
    have h2 : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨ENNReal.one_le_ofReal.2 (by norm_num)⟩
    have h4 : Fact (1 ≤ ENNReal.ofReal (4 : ℝ)) := ⟨ENNReal.one_le_ofReal.2 (by norm_num)⟩
    have hw₀m : AEMeasurable w₀ Measure.count := aemeasurable_const
    have hw₀p : ∀ᵐ x ∂(Measure.count : Measure Bool), 0 < w₀ x ∧ w₀ x < ⊤ :=
      Eventually.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩
    have hw₁m : AEMeasurable w₁ Measure.count := Measurable.of_discrete.aemeasurable
    have hw₁p : ∀ᵐ x ∂(Measure.count : Measure Bool), 0 < w₁ x ∧ w₁ x < ⊤ :=
      Eventually.of_forall fun b ↦ by cases b <;> simp [w₁]
    ∃ u : (weightedLpCouple (Measure.count : Measure Bool) (p₀ := (2 : ℝ)) (p₁ := (4 : ℝ))
        hw₀m hw₀p hw₁m hw₁p).ComplexMethodSpace (1 / 2 : ℝ), u ≠ 0 ∧ ‖u‖ = (2 : ℝ) := by
  intro w₀ w₁ h2 h4 hw₀m hw₀p hw₁m hw₁p; have hθ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h83 := fact_one_le_ofReal_interpExponent (p₀ := 2) (p₁ := 4) (by norm_num) (by norm_num) hθ
  let wθ := steinWeissWeight 2 4 (1 / 2) w₀ w₁
  let ind : Bool → ℂ := ({true} : Set Bool).indicator fun _ ↦ (1 : ℂ)
  have heLp : eLpNorm ind (ENNReal.ofReal (interpExponent 2 4 (1 / 2)))
      ((Measure.count : Measure Bool).withDensity wθ) = 2 := by
    rw [eLpNorm_withDensity_ofReal (w := wθ) (aemeasurable_steinWeissWeight hw₀m hw₁m)
      (by rw [interpExponent_two_four_half]; norm_num)
      Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable, lintegral_count, tsum_fintype,
      interpExponent_two_four_half]
    simp only [Fintype.sum_bool, ind, indicator_of_mem, mem_singleton_iff, eNorm_one,
      ENNReal.one_rpow, one_mul, indicator_of_notMem, Bool.false_eq_true, not_false_eq_true,
      eNorm_zero, ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 8 / 3 by norm_num), zero_mul, add_zero]
    dsimp [wθ, steinWeissWeight, w₀, w₁]
    rw [interpExponent_two_four_half, ENNReal.one_rpow, one_mul,
      show (256 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (8 : ℝ) by norm_num, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul,
      show (8 : ℝ) * (1 / 2 / 4 * (8 / 3 * (1 / (8 / 3)))) = 1 by norm_num, ENNReal.rpow_one]
  have hmem : MemLp ind (ENNReal.ofReal (interpExponent 2 4 (1 / 2)))
      ((Measure.count : Measure Bool).withDensity wθ) := heLp.trans_lt ENNReal.ofNat_lt_top
  have hf_norm : ‖hmem.toLp ind‖ = 2 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp, heLp, ENNReal.toReal_ofNat]
  let iso := weightedLpComplexMethodIsometry (Measure.count : Measure Bool)
    (p₀ := 2) (p₁ := 4) (θ := 1 / 2) hw₀m hw₀p hw₁m hw₁p hθ
  refine ⟨iso.symm (hmem.toLp ind), fun h0 ↦ ?_, by rw [LinearIsometryEquiv.norm_map, hf_norm]⟩
  have h := congrArg norm h0; rw [LinearIsometryEquiv.norm_map, hf_norm, norm_zero] at h
  norm_num at h
end Witness
end MeasureTheory
