module

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Amemiya Seminorms, Sharp Orlicz–Hölder Duality, and Integral Young Pairs

Extending `PaperLib.MeasureTheory.Function.OrliczSpace`, this module develops the Amemiya
(Orlicz) extended seminorm `PaperLib.MeasureTheory.eAmemiyaNorm` and real-valued seminorms
`PaperLib.MeasureTheory.youngLuxemburgNorm` / `PaperLib.MeasureTheory.amemiyaNorm`, sharp
constant-one Luxemburg–Amemiya Hölder–Orlicz duality, dilation scaling laws for Young functions
and Orlicz seminorms, and integral Young pairs `PaperLib.MeasureTheory.integralYoung` with exact
Young equality characterization.

## Main declarations

* `PaperLib.MeasureTheory.eAmemiyaNorm`, `PaperLib.MeasureTheory.youngLuxemburgNorm`,
  `PaperLib.MeasureTheory.amemiyaNorm`, `PaperLib.MeasureTheory.eAmemiyaNorm_le_of_pos`,
  `PaperLib.MeasureTheory.amemiyaNorm_le_of_pos`,
  `PaperLib.MeasureTheory.eAmemiyaNorm_eq_iInf_mul_one_add_div`,
  `PaperLib.MeasureTheory.eAmemiyaNorm_add_le`,
  `PaperLib.MeasureTheory.eAmemiyaNorm_const_smul`,
  `PaperLib.MeasureTheory.eLuxemburgNorm_le_mul_of_lintegral_le`,
  `PaperLib.MeasureTheory.luxemburgNorm_le_mul_of_lintegral_le`,
  `PaperLib.MeasureTheory.eLuxemburgNorm_le_eAmemiyaNorm`,
  `PaperLib.MeasureTheory.eAmemiyaNorm_le_two_mul_eLuxemburgNorm`,
  `PaperLib.MeasureTheory.lintegral_enorm_mul_le_eLuxemburgNorm_mul_eAmemiyaNorm`,
  `PaperLib.MeasureTheory.integral_abs_mul_le_luxemburgNorm_mul_amemiyaNorm`,
  `PaperLib.MeasureTheory.integral_abs_mul_le_two_mul_luxemburgNorm`,
  `PaperLib.MeasureTheory.lintegral_enorm_mul_le_of_orliczModular_le`,
  `PaperLib.MeasureTheory.lintegral_enorm_mul_le_mul_eAmemiyaNorm_smul`.
* `PaperLib.MeasureTheory.IsYoungFunction.comp_mul`,
  `PaperLib.MeasureTheory.youngComplement_comp_mul`,
  `PaperLib.MeasureTheory.eLuxemburgNorm_comp_mul`,
  `PaperLib.MeasureTheory.eAmemiyaNorm_comp_div`.
* `PaperLib.MeasureTheory.integralYoung`,
  `PaperLib.MeasureTheory.isYoungFunction_integralYoung`,
  `PaperLib.MeasureTheory.mul_le_integralYoung_add`,
  `PaperLib.MeasureTheory.mul_eq_integralYoung_add_iff`,
  `PaperLib.MeasureTheory.youngComplement_integralYoung`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section AmemiyaSeminorm

variable {α 𝕜 E E₁ E₂ : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]

/-- The *Amemiya (Orlicz) extended seminorm* of `f` with respect to `Φ` and `μ`. -/
def eAmemiyaNorm (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) : ℝ≥0∞ :=
  ⨅ (k : ℝ≥0) (_ : 0 < k), (k : ℝ≥0∞)⁻¹ * (1 + ∫⁻ x, Φ (k * ‖f x‖₊) ∂μ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.eAmemiyaNorm`. -/
theorem eAmemiyaNorm_def (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) : eAmemiyaNorm Φ f μ =
    ⨅ (k : ℝ≥0) (_ : 0 < k), (k : ℝ≥0∞)⁻¹ * (1 + ∫⁻ x, Φ (k * ‖f x‖₊) ∂μ) := (rfl)

/-- Real-valued *Luxemburg seminorm* `(eLuxemburgNorm Φ f μ).toReal`. -/
def youngLuxemburgNorm (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) : ℝ :=
  (eLuxemburgNorm Φ f μ).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.youngLuxemburgNorm`. -/
theorem youngLuxemburgNorm_def (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    youngLuxemburgNorm Φ f μ = (eLuxemburgNorm Φ f μ).toReal := (rfl)

/-- Real-valued *Amemiya (Orlicz) seminorm* `(eAmemiyaNorm Φ f μ).toReal`. -/
def amemiyaNorm (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) : ℝ := (eAmemiyaNorm Φ f μ).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.amemiyaNorm`. -/
theorem amemiyaNorm_def (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    amemiyaNorm Φ f μ = (eAmemiyaNorm Φ f μ).toReal := (rfl)

/-- Direct modular-to-Amemiya upper bound at any positive multiplier `k > 0`. -/
theorem eAmemiyaNorm_le_of_pos (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α)
    {k : ℝ≥0} (hk : 0 < k) :
    eAmemiyaNorm Φ f μ ≤ (k : ℝ≥0∞)⁻¹ * (1 + ∫⁻ x, Φ (k * ‖f x‖₊) ∂μ) := iInf₂_le k hk

/-- Real-valued modular-to-Amemiya upper bound when `∫⁻ x, Φ (k * ‖f x‖₊) ∂μ ≠ ∞`. -/
theorem amemiyaNorm_le_of_pos (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α)
    {k : ℝ≥0} (hk : 0 < k) (hfin : ∫⁻ x, Φ (k * ‖f x‖₊) ∂μ ≠ ∞) :
    amemiyaNorm Φ f μ ≤ (k : ℝ)⁻¹ * (1 + (∫⁻ x, Φ (k * ‖f x‖₊) ∂μ).toReal) := by
  have hrhs : (k : ℝ≥0∞)⁻¹ * (1 + ∫⁻ x, Φ (k * ‖f x‖₊) ∂μ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hk.ne'))
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hfin⟩)
  refine (ENNReal.toReal_mono hrhs (eAmemiyaNorm_le_of_pos Φ f μ hk)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal,
    ENNReal.toReal_add ENNReal.one_ne_top hfin, ENNReal.toReal_one]

/-- Reciprocal parameterization of `PaperLib.MeasureTheory.eAmemiyaNorm` with `c = k⁻¹`. -/
theorem eAmemiyaNorm_eq_iInf_mul_one_add_div (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    eAmemiyaNorm Φ f μ =
      ⨅ (c : ℝ≥0) (_ : 0 < c), (c : ℝ≥0∞) * (1 + ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ) :=
  le_antisymm (le_iInf₂ fun _ hc ↦ by
      simpa [ENNReal.coe_inv hc.ne', inv_inv, div_eq_inv_mul] using
        eAmemiyaNorm_le_of_pos Φ f μ (inv_pos.2 hc))
    (le_iInf₂ fun k hk ↦ iInf₂_le_of_le k⁻¹ (inv_pos.2 hk)
      (by simp [ENNReal.coe_inv hk.ne', div_inv_eq_mul, mul_comm]))

/-- Direct modular-to-Amemiya upper bound in reciprocal form `c * (1 + ∫⁻ Φ (‖f‖₊ / c))`. -/
theorem eAmemiyaNorm_le_mul_one_add_div (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α)
    {c : ℝ≥0} (hc : 0 < c) :
    eAmemiyaNorm Φ f μ ≤ (c : ℝ≥0∞) * (1 + ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ) :=
  eAmemiyaNorm_eq_iInf_mul_one_add_div Φ f μ ▸ iInf₂_le c hc

@[simp, grind =] theorem eAmemiyaNorm_zero_of_map_zero {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Φ 0 = 0)
    (μ : Measure α) : eAmemiyaNorm Φ (0 : α → E) μ = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun _ hc _ ↦ by
    simpa [hΦ] using eAmemiyaNorm_le_mul_one_add_div Φ (0 : α → E) μ hc

@[simp] theorem eAmemiyaNorm_zero_measure (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) :
    eAmemiyaNorm Φ f (0 : Measure α) = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun _ hc _ ↦ by
    simpa using eAmemiyaNorm_le_mul_one_add_div Φ f (0 : Measure α) hc

@[simp, grind =] theorem eAmemiyaNorm_neg (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    eAmemiyaNorm Φ (-f) μ = eAmemiyaNorm Φ f μ := by simp [eAmemiyaNorm_def]

/-- Almost-everywhere `nnnorm` congruence invariance of `PaperLib.MeasureTheory.eAmemiyaNorm`. -/
theorem eAmemiyaNorm_congr_nnnorm_ae {Φ : ℝ≥0 → ℝ≥0∞} {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖₊ = ‖g x‖₊) : eAmemiyaNorm Φ f μ = eAmemiyaNorm Φ g μ := by
  have h : ∀ k : ℝ≥0, ∫⁻ x, Φ (k * ‖f x‖₊) ∂μ = ∫⁻ x, Φ (k * ‖g x‖₊) ∂μ := fun k ↦
    lintegral_congr_ae (hfg.mono fun _ hx ↦ congrArg (fun u ↦ Φ (k * u)) hx)
  simp_rw [eAmemiyaNorm_def, h]

/-- Almost-everywhere congruence invariance of `PaperLib.MeasureTheory.eAmemiyaNorm`. -/
theorem eAmemiyaNorm_congr_ae {Φ : ℝ≥0 → ℝ≥0∞} {f g : α → E} {μ : Measure α} (hfg : f =ᵐ[μ] g) :
    eAmemiyaNorm Φ f μ = eAmemiyaNorm Φ g μ :=
  eAmemiyaNorm_congr_nnnorm_ae (hfg.mono fun _ hx ↦ by rw [hx])

/-- Almost-everywhere monotonicity of `PaperLib.MeasureTheory.eAmemiyaNorm` for monotone `Φ`. -/
theorem eAmemiyaNorm_mono_ae {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Monotone Φ)
    {f : α → E₁} {g : α → E₂} {μ : Measure α} (hfg : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ ‖g x‖₊) :
    eAmemiyaNorm Φ f μ ≤ eAmemiyaNorm Φ g μ :=
  le_iInf₂ fun _ hk ↦ (eAmemiyaNorm_le_of_pos Φ f μ hk).trans <|
    mul_le_mul_of_nonneg_left (add_le_add_right
      (lintegral_mono_ae (hfg.mono fun _ hx ↦ hΦ (mul_le_mul_of_nonneg_left hx zero_le))) 1) zero_le

/-- Measure-scaling formula for `PaperLib.MeasureTheory.eAmemiyaNorm`. -/
theorem eAmemiyaNorm_smul_measure (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) (w : ℝ≥0∞) :
    eAmemiyaNorm Φ f (w • μ) =
      ⨅ (c : ℝ≥0) (_ : 0 < c), (c : ℝ≥0∞) * (1 + w * ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ) := by
  simp_rw [eAmemiyaNorm_eq_iInf_mul_one_add_div, lintegral_smul_measure, smul_eq_mul]

/-- Scalar homogeneity of the Amemiya seminorm for any profile `Φ` with `Φ 0 = 0`. -/
theorem eAmemiyaNorm_const_smul_of_map_zero [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ0 : Φ 0 = 0) (c : 𝕜) (f : α → E) (μ : Measure α) :
    eAmemiyaNorm Φ (c • f) μ = ‖c‖ₑ * eAmemiyaNorm Φ f μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [eAmemiyaNorm_zero_of_map_zero hΦ0]
  · have hscale : ∀ (a : 𝕜) (ha : a ≠ 0) (g : α → E),
        eAmemiyaNorm Φ (a • g) μ ≤ ‖a‖ₑ * eAmemiyaNorm Φ g μ := fun a ha g ↦ by
      have ha0 : 0 < ‖a‖₊ := nnNorm_pos.2 ha
      rw [← ENNReal.inv_mul_le_iff (eNorm_ne_zero.2 ha) eNorm_ne_top, eAmemiyaNorm_def]
      refine le_iInf₂ fun k hk ↦ ?_
      have h1 := eAmemiyaNorm_le_of_pos Φ (a • g) μ (div_pos hk ha0)
      have harg : ∀ x, k / ‖a‖₊ * ‖(a • g) x‖₊ = k * ‖g x‖₊ := fun x ↦ by
        rw [Pi.smul_apply, nnNorm_smul, ← mul_assoc, div_mul_cancel₀ k ha0.ne']
      simp_rw [harg] at h1
      refine (mul_le_mul_of_nonneg_left h1 zero_le).trans_eq ?_
      have hcoef : ‖a‖ₑ⁻¹ * (((k / ‖a‖₊ : ℝ≥0) : ℝ≥0∞))⁻¹ = (k : ℝ≥0∞)⁻¹ := by
        rw [eNorm_eq_nnNorm, ← ENNReal.coe_inv ha0.ne', ENNReal.coe_div ha0.ne',
          ENNReal.inv_div (Or.inr ENNReal.coe_ne_top) (Or.inr (ENNReal.coe_ne_zero.2 hk.ne')),
          div_eq_mul_inv, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ ha0.ne',
          ENNReal.coe_one, one_mul]
      rw [← mul_assoc, hcoef]
    exact le_antisymm (hscale c hc f) <|
      (inv_smul_smul₀ hc f ▸ mul_le_mul_of_nonneg_left
        (hscale c⁻¹ (inv_ne_zero hc) (c • f)) zero_le).trans_eq
        (by rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul])

/-- Scalar homogeneity of the Amemiya seminorm for a Young function `Φ`. -/
theorem eAmemiyaNorm_const_smul [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (c : 𝕜) (f : α → E) (μ : Measure α) :
    eAmemiyaNorm Φ (c • f) μ = ‖c‖ₑ * eAmemiyaNorm Φ f μ :=
  eAmemiyaNorm_const_smul_of_map_zero hΦ.map_zero c f μ

/-- Triangle inequality for the Amemiya seminorm. -/
theorem eAmemiyaNorm_add_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f g : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    eAmemiyaNorm Φ (f + g) μ ≤ eAmemiyaNorm Φ f μ + eAmemiyaNorm Φ g μ := by
  simp_rw [eAmemiyaNorm_eq_iInf_mul_one_add_div]
  rw [ENNReal.iInf_add]; refine le_iInf fun a ↦ ?_
  rw [ENNReal.iInf_add]; refine le_iInf fun ha ↦ ?_
  rw [ENNReal.add_iInf]; refine le_iInf fun b ↦ ?_
  rw [ENNReal.add_iInf]; refine le_iInf fun hb ↦ ?_
  have hab : 0 < a + b := add_pos ha hb
  have ht : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
  have hpt : ∀ x, Φ (‖(f + g) x‖₊ / (a + b)) ≤
      ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * Φ (‖f x‖₊ / a) +
        ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * Φ (‖g x‖₊ / b) := fun x ↦ by
    have h1 : a / (a + b) * (‖f x‖₊ / a) = ‖f x‖₊ / (a + b) := by
      rw [div_mul_div_comm, mul_comm a, mul_div_mul_right _ _ ha.ne']
    have h2 : b / (a + b) * (‖g x‖₊ / b) = ‖g x‖₊ / (a + b) := by
      rw [div_mul_div_comm, mul_comm b, mul_div_mul_right _ _ hb.ne']
    refine (hΦ.monotone ?_).trans (hΦ.convex_le ht)
    rw [h1, h2, ← add_div]; exact div_le_div_of_nonneg_right (nnNorm_add_le (f x) (g x)) zero_le
  have hmf : AEMeasurable (fun x ↦ ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * Φ (‖f x‖₊ / a)) μ :=
    (hΦ.measurable.comp_aemeasurable (hf.nnNorm.aemeasurable.div_const a)).const_mul _
  refine (iInf₂_le (a + b) hab).trans ?_
  have hint : ∫⁻ x, Φ (‖(f + g) x‖₊ / (a + b)) ∂μ ≤
      ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, Φ (‖f x‖₊ / a) ∂μ +
        ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, Φ (‖g x‖₊ / b) ∂μ :=
    (lintegral_mono hpt).trans <| by
      rw [lintegral_add_left' hmf, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hint 1) zero_le).trans_eq ?_
  have hca : ((a + b : ℝ≥0) : ℝ≥0∞) * ((a / (a + b) : ℝ≥0) : ℝ≥0∞) = (a : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hab.ne']
  have hcb : ((a + b : ℝ≥0) : ℝ≥0∞) * ((b / (a + b) : ℝ≥0) : ℝ≥0∞) = (b : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hab.ne']
  rw [mul_add, mul_one, mul_add, ← mul_assoc, hca, ← mul_assoc, hcb, ENNReal.coe_add]; ring

/-- Direct modular-to-Luxemburg bound: if `1 ≤ C` and `∫⁻ Φ(‖f‖₊/c) ≤ C`, then `‖f‖_Φ ≤ C * c`. -/
theorem eLuxemburgNorm_le_mul_of_lintegral_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} {C c : ℝ≥0} (hC : 1 ≤ C) (hc : 0 < c)
    (hint : ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ ≤ (C : ℝ≥0∞)) :
    eLuxemburgNorm Φ f μ ≤ (C : ℝ≥0∞) * (c : ℝ≥0∞) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hpt : ∀ x, Φ (‖f x‖₊ / (C * c)) ≤ (C⁻¹ : ℝ≥0) * Φ (‖f x‖₊ / c) := fun x ↦ by
    have hdiv : ‖f x‖₊ / (C * c) = C⁻¹ * (‖f x‖₊ / c) := by simp_rw [div_eq_mul_inv, mul_inv]; ring
    exact hdiv ▸ hΦ.map_mul_le (inv_le_one_of_one_le₀ hC) (‖f x‖₊ / c)
  have hle1 : ∫⁻ x, Φ (‖f x‖₊ / (C * c)) ∂μ ≤ 1 := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact (mul_le_mul_of_nonneg_left hint zero_le).trans_eq
      (by rw [← ENNReal.coe_mul, inv_mul_cancel₀ hC0.ne', ENNReal.coe_one])
  rw [eLuxemburgNorm_def, ← ENNReal.coe_mul]
  exact iInf₂_le_of_le (C * c) (mul_pos hC0 hc) (iInf_le _ hle1)

/-- Real-valued modular-to-Luxemburg bound for `1 ≤ C` and `0 < c`. -/
theorem luxemburgNorm_le_mul_of_lintegral_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} {C c : ℝ≥0} (hC : 1 ≤ C) (hc : 0 < c)
    (hint : ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ ≤ (C : ℝ≥0∞)) :
    youngLuxemburgNorm Φ f μ ≤ (C : ℝ) * (c : ℝ) := by
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
    (eLuxemburgNorm_le_mul_of_lintegral_le hΦ hC hc hint)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- Unit-scale modular-to-Luxemburg bound: `orliczModular Φ f μ ≤ C` with `1 ≤ C` gives `≤ C`. -/
theorem eLuxemburgNorm_le_of_orliczModular_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} {C : ℝ≥0} (hC : 1 ≤ C)
    (hmod : orliczModular Φ f μ ≤ (C : ℝ≥0∞)) : eLuxemburgNorm Φ f μ ≤ (C : ℝ≥0∞) := by
  simpa using eLuxemburgNorm_le_mul_of_lintegral_le hΦ hC zero_lt_one
    (by simpa [orliczModular_def] using hmod)

/-- Lower comparison `eLuxemburgNorm Φ f μ ≤ eAmemiyaNorm Φ f μ`. -/
theorem eLuxemburgNorm_le_eAmemiyaNorm {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (f : α → E) (μ : Measure α) : eLuxemburgNorm Φ f μ ≤ eAmemiyaNorm Φ f μ := by
  rw [eAmemiyaNorm_eq_iInf_mul_one_add_div]; refine le_iInf₂ fun c hc ↦ ?_
  rcases eq_or_ne (∫⁻ x, Φ (‖f x‖₊ / c) ∂μ) ∞ with htop | hfin
  · rw [htop, add_top, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hc.ne')]; exact le_top
  · lift ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ to ℝ≥0 using hfin with m hm
    simpa [mul_comm, ENNReal.coe_add] using
      eLuxemburgNorm_le_mul_of_lintegral_le hΦ (C := 1 + m) le_self_add hc
        (hm.symm.le.trans (ENNReal.coe_le_coe.2 le_add_self))

/-- Upper comparison `eAmemiyaNorm Φ f μ ≤ 2 * eLuxemburgNorm Φ f μ`. -/
theorem eAmemiyaNorm_le_two_mul_eLuxemburgNorm (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    eAmemiyaNorm Φ f μ ≤ 2 * eLuxemburgNorm Φ f μ := by
  rw [← ENNReal.inv_mul_le_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), eLuxemburgNorm_def]
  refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
  refine (mul_le_mul_of_nonneg_left (eAmemiyaNorm_le_mul_one_add_div Φ f μ hc) zero_le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right hint 1) zero_le) zero_le).trans_eq ?_
  rw [one_add_one_eq_two, ← mul_assoc, mul_comm (2 : ℝ≥0∞)⁻¹ (c : ℝ≥0∞), mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- Finiteness equivalence between the Amemiya and Luxemburg seminorms. -/
theorem eAmemiyaNorm_lt_top_iff_eLuxemburgNorm_lt_top {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (f : α → E) (μ : Measure α) : eAmemiyaNorm Φ f μ < ∞ ↔ eLuxemburgNorm Φ f μ < ∞ :=
  ⟨fun h ↦ (eLuxemburgNorm_le_eAmemiyaNorm hΦ f μ).trans_lt h,
    fun h ↦ (eAmemiyaNorm_le_two_mul_eLuxemburgNorm Φ f μ).trans_lt
      (ENNReal.mul_lt_top (by norm_num) h)⟩

/-- Nullity characterization for the Amemiya seminorm of a Young function. -/
theorem eAmemiyaNorm_eq_zero_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    eAmemiyaNorm Φ f μ = 0 ↔ ∀ᵐ x ∂μ, ‖f x‖ = 0 := by
  rw [← eLuxemburgNorm_eq_zero_iff hΦ hf]
  exact ⟨fun h ↦ nonpos_iff_eq_zero.1 ((eLuxemburgNorm_le_eAmemiyaNorm hΦ f μ).trans_eq h),
    fun h ↦ nonpos_iff_eq_zero.1
      ((eAmemiyaNorm_le_two_mul_eLuxemburgNorm Φ f μ).trans_eq (by rw [h, mul_zero]))⟩

/-- Real-valued lower comparison `youngLuxemburgNorm Φ f μ ≤ amemiyaNorm Φ f μ` on `L^Φ(μ)`. -/
theorem luxemburgNorm_le_amemiyaNorm {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} (hf : MemOrlicz Φ f μ) :
    youngLuxemburgNorm Φ f μ ≤ amemiyaNorm Φ f μ :=
  ENNReal.toReal_mono
    ((eAmemiyaNorm_lt_top_iff_eLuxemburgNorm_lt_top hΦ f μ).2 hf.eLuxemburgNorm_lt_top).ne
    (eLuxemburgNorm_le_eAmemiyaNorm hΦ f μ)

/-- Real-valued upper comparison `amemiyaNorm Φ f μ ≤ 2 * youngLuxemburgNorm Φ f μ` on `L^Φ(μ)`. -/
theorem amemiyaNorm_le_two_mul_luxemburgNorm {Φ : ℝ≥0 → ℝ≥0∞}
    {f : α → E} {μ : Measure α} (hf : MemOrlicz Φ f μ) :
    amemiyaNorm Φ f μ ≤ 2 * youngLuxemburgNorm Φ f μ := by
  rw [amemiyaNorm_def, youngLuxemburgNorm_def, ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hf.eLuxemburgNorm_lt_top.ne)
    (eAmemiyaNorm_le_two_mul_eLuxemburgNorm Φ f μ)

/-- Sharp constant-one Hölder–Orlicz inequality in Luxemburg–Amemiya form. -/
theorem lintegral_enorm_mul_le_eLuxemburgNorm_mul_eAmemiyaNorm {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤
      eLuxemburgNorm Φ f μ * eAmemiyaNorm (youngComplement Φ) g μ := by
  rcases eq_or_ne (eLuxemburgNorm Φ f μ) 0 with hf0 | hf0
  · have hae : (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [(eLuxemburgNorm_eq_zero_iff hΦ hf).1 hf0] with x hx
      rw [eNorm_eq_nnNorm, show ‖f x‖₊ = 0 from NNReal.eq (by simpa using hx),
        ENNReal.coe_zero, zero_mul]
    rw [lintegral_congr_ae hae, lintegral_zero]; exact zero_le
  rcases eq_or_ne (eAmemiyaNorm (youngComplement Φ) g μ) 0 with hg0 | hg0
  · have hae : (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [(eAmemiyaNorm_eq_zero_iff hΦ.youngComplement hg).1 hg0] with x hx
      rw [eNorm_eq_nnNorm (g x), show ‖g x‖₊ = 0 from NNReal.eq (by simpa using hx),
        ENNReal.coe_zero, mul_zero]
    rw [lintegral_congr_ae hae, lintegral_zero]; exact zero_le
  rcases eq_or_ne (eLuxemburgNorm Φ f μ) ∞ with hftop | hffin
  · rw [hftop, ENNReal.top_mul hg0]; exact le_top
  lift eLuxemburgNorm Φ f μ to ℝ≥0 using hffin with a ha
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hf0)
  have hae0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha0.ne'
  have hint_f : ∫⁻ x, Φ (‖f x‖₊ / a) ∂μ ≤ 1 := (eLuxemburgNorm_le_coe_iff hΦ hf ha0).1 ha.symm.le
  rw [← ENNReal.inv_mul_le_iff hae0 ENNReal.coe_ne_top, eAmemiyaNorm_def]
  refine le_iInf₂ fun k hk ↦ ?_
  rw [← ENNReal.mul_le_iff_le_inv (ENNReal.coe_ne_zero.2 hk.ne') ENNReal.coe_ne_top,
    ← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.inv_ne_top.2 hae0))]
  have hpt : ∀ x, ((k : ℝ≥0∞) * (a : ℝ≥0∞)⁻¹) * (‖f x‖ₑ * ‖g x‖ₑ) =
      ((‖f x‖₊ / a : ℝ≥0) : ℝ≥0∞) * ((k * ‖g x‖₊ : ℝ≥0) : ℝ≥0∞) := fun x ↦ by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_inv ha0.ne', ← ENNReal.coe_mul,
      ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
    congr 1; rw [div_eq_mul_inv]; ring
  simp_rw [hpt]
  have hm : AEMeasurable (fun x ↦ Φ (‖f x‖₊ / a)) μ :=
    hΦ.measurable.comp_aemeasurable (hf.nnNorm.aemeasurable.div_const a)
  refine (lintegral_mono fun _ ↦ mul_le_add_youngComplement Φ _ _).trans ?_
  rw [lintegral_add_left' hm]; exact add_le_add_left hint_f _

/-- Integrability of products of dual Orlicz functions (`f ∈ L^Φ(μ)`, `g ∈ L^{Φ^*}(μ)`). -/
theorem integrable_mul_of_memOrlicz {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f g : α → ℝ} {μ : Measure α} (hf : MemOrlicz Φ f μ)
    (hg : MemOrlicz (youngComplement Φ) g μ) : Integrable (fun x ↦ f x * g x) μ := by
  refine ⟨hf.aestronglyMeasurable.mul hg.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : ∀ x, ‖f x * g x‖ₑ = ‖f x‖ₑ * ‖g x‖ₑ := fun x ↦ by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, eNorm_eq_nnNorm, nnNorm_mul, ENNReal.coe_mul]
  simp_rw [hnorm]
  exact (lintegral_enorm_mul_le_eLuxemburgNorm_mul_eAmemiyaNorm hΦ
    hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt <|
    ENNReal.mul_lt_top hf.eLuxemburgNorm_lt_top
      ((eAmemiyaNorm_lt_top_iff_eLuxemburgNorm_lt_top hΦ.youngComplement g μ).2
        hg.eLuxemburgNorm_lt_top)

/-- Sharp Bochner Hölder–Orlicz inequality (constant `1`) for `f ∈ L^Φ(μ)`, `g ∈ L^{Φ^*}(μ)`. -/
theorem integral_abs_mul_le_luxemburgNorm_mul_amemiyaNorm {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {f g : α → ℝ} {μ : Measure α}
    (hf : MemOrlicz Φ f μ) (hg : MemOrlicz (youngComplement Φ) g μ) :
    ∫ x, |f x * g x| ∂μ ≤ youngLuxemburgNorm Φ f μ * amemiyaNorm (youngComplement Φ) g μ := by
  have hfin_g : eAmemiyaNorm (youngComplement Φ) g μ ≠ ∞ :=
    ((eAmemiyaNorm_lt_top_iff_eLuxemburgNorm_lt_top hΦ.youngComplement g μ).2
      hg.eLuxemburgNorm_lt_top).ne
  have hint : Integrable (fun x ↦ |f x * g x|) μ := (integrable_mul_of_memOrlicz hΦ hf hg).abs
  rw [youngLuxemburgNorm_def, amemiyaNorm_def,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hint.aestronglyMeasurable, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLuxemburgNorm_lt_top.ne hfin_g) ?_
  have hpt : ∀ x, ENNReal.ofReal |f x * g x| = ‖f x‖ₑ * ‖g x‖ₑ := fun x ↦ by
    rw [← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm, eNorm_eq_nnNorm, eNorm_eq_nnNorm,
      nnNorm_mul, ENNReal.coe_mul]
  simp_rw [hpt]
  exact lintegral_enorm_mul_le_eLuxemburgNorm_mul_eAmemiyaNorm hΦ
    hf.aestronglyMeasurable hg.aestronglyMeasurable

/-- Luxemburg–Luxemburg Bochner Hölder–Orlicz inequality (`∫ |f g| ≤ 2 ‖f‖_Φ ‖g‖_{Φ^*}`). -/
theorem integral_abs_mul_le_two_mul_luxemburgNorm {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {f g : α → ℝ} {μ : Measure α}
    (hf : MemOrlicz Φ f μ) (hg : MemOrlicz (youngComplement Φ) g μ) :
    ∫ x, |f x * g x| ∂μ ≤
      2 * youngLuxemburgNorm Φ f μ * youngLuxemburgNorm (youngComplement Φ) g μ :=
  (integral_abs_mul_le_luxemburgNorm_mul_amemiyaNorm hΦ hf hg).trans <| by
    have hnn : 0 ≤ youngLuxemburgNorm Φ f μ := ENNReal.toReal_nonneg
    linarith [mul_le_mul_of_nonneg_left (amemiyaNorm_le_two_mul_luxemburgNorm hg) hnn]

/-- Direct variational Young bound under a modular hypothesis (`orliczModular Φ f μ ≤ M`). -/
theorem lintegral_enorm_mul_le_of_orliczModular_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E₁} {g : α → E₂} {μ : Measure α} (hf : AEStronglyMeasurable f μ)
    {M : ℝ≥0∞} (hM : orliczModular Φ f μ ≤ M) {c : ℝ≥0} (hc : 0 < c) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤
      (c : ℝ≥0∞) * M + (c : ℝ≥0∞) * ∫⁻ x, youngComplement Φ (‖g x‖₊ / c) ∂μ := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc.ne'
  rw [← mul_add, ← ENNReal.inv_mul_le_iff hc0 ENNReal.coe_ne_top,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0)]
  have hpt : ∀ x, ((c : ℝ≥0∞))⁻¹ * (‖f x‖ₑ * ‖g x‖ₑ) =
      (‖f x‖₊ : ℝ≥0∞) * ((‖g x‖₊ / c : ℝ≥0) : ℝ≥0∞) := fun x ↦ by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_div hc.ne', div_eq_mul_inv]; ring
  simp_rw [hpt]
  have hm : AEMeasurable (fun x ↦ Φ ‖f x‖₊) μ :=
    hΦ.measurable.comp_aemeasurable hf.nnNorm.aemeasurable
  refine (lintegral_mono fun _ ↦ mul_le_add_youngComplement Φ _ _).trans ?_
  rw [lintegral_add_left' hm]; exact add_le_add_left (orliczModular_def Φ f μ ▸ hM) _

/-- Weighted Amemiya bound under `0 < M < ∞` and `orliczModular Φ f μ ≤ M`. -/
theorem lintegral_enorm_mul_le_mul_eAmemiyaNorm_smul {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E₁} {g : α → E₂} {μ : Measure α} (hf : AEStronglyMeasurable f μ)
    {M : ℝ≥0∞} (hM0 : M ≠ 0) (hMtop : M ≠ ∞) (hM : orliczModular Φ f μ ≤ M) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ M * eAmemiyaNorm (youngComplement Φ) g (M⁻¹ • μ) := by
  rw [← ENNReal.inv_mul_le_iff hM0 hMtop, eAmemiyaNorm_smul_measure]
  refine le_iInf₂ fun c hc ↦ (ENNReal.inv_mul_le_iff hM0 hMtop).2 <|
    (lintegral_enorm_mul_le_of_orliczModular_le hΦ hf hM hc).trans_eq ?_
  calc (c : ℝ≥0∞) * M + (c : ℝ≥0∞) * ∫⁻ x, youngComplement Φ (‖g x‖₊ / c) ∂μ
      = M * (c : ℝ≥0∞) + (c : ℝ≥0∞) * ((M * M⁻¹) * ∫⁻ x, youngComplement Φ (‖g x‖₊ / c) ∂μ) := by
          rw [mul_comm (c : ℝ≥0∞) M, ENNReal.mul_inv_cancel hM0 hMtop, one_mul]
    _ = M * ((c : ℝ≥0∞) * (1 + M⁻¹ * ∫⁻ x, youngComplement Φ (‖g x‖₊ / c) ∂μ)) := by ring

/-- Stability of Young functions under positive argument dilation `t ↦ Φ (a * t)`. -/
theorem IsYoungFunction.comp_mul {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {a : ℝ≥0} (ha : 0 < a) : IsYoungFunction (fun t ↦ Φ (a * t)) := by
  rw [isYoungFunction_iff]
  refine ⟨by simp [hΦ.map_zero], fun x y t₁ t₂ ht ↦ ?_, fun x ↦ ?_, ⟨?_, ?_⟩⟩
  · simpa [mul_add, mul_left_comm a] using hΦ.convex_le (a := a * x) (b := a * y) ht
  · exact (hΦ.continuousWithinAt_Iic (a * x)).comp
      (continuous_const.mul continuous_id).continuousWithinAt
      fun y (hy : y ≤ x) ↦ mul_le_mul_of_nonneg_left hy ha.le
  · obtain ⟨x₁, hx₁, hlt⟩ := hΦ.exists_lt_top
    exact ⟨x₁ / a, div_pos hx₁ ha, by simpa [mul_div_cancel₀ x₁ ha.ne'] using hlt⟩
  · obtain ⟨x₂, hx₂⟩ := hΦ.exists_pos
    exact ⟨x₂ / a, by simpa [mul_div_cancel₀ x₂ ha.ne'] using hx₂⟩

/-- Dilation scaling `youngComplement (fun t ↦ Φ (a * t)) s = youngComplement Φ (s / a)`. -/
theorem youngComplement_comp_mul (Φ : ℝ≥0 → ℝ≥0∞) {a : ℝ≥0} (ha : 0 < a) (s : ℝ≥0) :
    youngComplement (fun t ↦ Φ (a * t)) s = youngComplement Φ (s / a) := by
  simp_rw [youngComplement_apply]
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun u ↦ ?_)
  · have hmul : (t : ℝ≥0∞) * (s : ℝ≥0∞) = ((a * t : ℝ≥0) : ℝ≥0∞) * ((s / a : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul, ← ENNReal.coe_mul]; congr 1
      rw [mul_comm a t, mul_assoc, mul_div_cancel₀ _ ha.ne']
    exact hmul ▸ le_iSup (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) * ((s / a : ℝ≥0) : ℝ≥0∞) - Φ u) (a * t)
  · have hmul : (u : ℝ≥0∞) * ((s / a : ℝ≥0) : ℝ≥0∞) = ((u / a : ℝ≥0) : ℝ≥0∞) * (s : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul, ← ENNReal.coe_mul]; congr 1; simp_rw [div_eq_mul_inv]; ring
    rw [hmul, show Φ u = Φ (a * (u / a)) by rw [mul_div_cancel₀ u ha.ne']]
    exact le_iSup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (s : ℝ≥0∞) - Φ (a * t)) (u / a)

/-- Dilation scaling `eLuxemburgNorm (fun t ↦ Φ (a * t)) f μ = a * eLuxemburgNorm Φ f μ`. -/
theorem eLuxemburgNorm_comp_mul (Φ : ℝ≥0 → ℝ≥0∞) {a : ℝ≥0} (ha : 0 < a) (f : α → E)
    (μ : Measure α) :
    eLuxemburgNorm (fun t ↦ Φ (a * t)) f μ = (a : ℝ≥0∞) * eLuxemburgNorm Φ f μ := by
  have hscale : ∀ (Ψ : ℝ≥0 → ℝ≥0∞) {b : ℝ≥0}, 0 < b →
      eLuxemburgNorm (fun t ↦ Ψ (b * t)) f μ ≤ (b : ℝ≥0∞) * eLuxemburgNorm Ψ f μ := fun Ψ b hb ↦ by
    have hb0 : (b : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hb.ne'
    rw [← ENNReal.inv_mul_le_iff hb0 ENNReal.coe_ne_top, eLuxemburgNorm_def Ψ]
    refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
    have hle : eLuxemburgNorm (fun t ↦ Ψ (b * t)) f μ ≤ ((b * c : ℝ≥0) : ℝ≥0∞) := by
      rw [eLuxemburgNorm_def]
      refine iInf₂_le_of_le (b * c) (mul_pos hb hc) (iInf_le _ ?_)
      have harg : ∀ x, b * (‖f x‖₊ / (b * c)) = ‖f x‖₊ / c := fun x ↦ by
        rw [← mul_div_assoc, mul_div_mul_left _ _ hb.ne']
      simpa [harg] using hint
    exact (mul_le_mul_of_nonneg_left hle zero_le).trans_eq
      (by rw [ENNReal.coe_mul, ← mul_assoc, ENNReal.inv_mul_cancel hb0 ENNReal.coe_ne_top, one_mul])
  refine le_antisymm (hscale Φ ha) ?_
  have hinv := hscale (fun t ↦ Φ (a * t)) (inv_pos.2 ha)
  have hcomp : (fun t ↦ Φ (a * (a⁻¹ * t))) = Φ := by
    ext t; rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rw [hcomp] at hinv
  exact (mul_le_mul_of_nonneg_left hinv zero_le).trans_eq <| by
    rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ ha.ne', ENNReal.coe_one, one_mul]

/-- Dilation scaling `eAmemiyaNorm (fun s ↦ Ψ (s / a)) g μ = a⁻¹ * eAmemiyaNorm Ψ g μ`. -/
theorem eAmemiyaNorm_comp_div (Ψ : ℝ≥0 → ℝ≥0∞) {a : ℝ≥0} (ha : 0 < a) (g : α → E)
    (μ : Measure α) :
    eAmemiyaNorm (fun s ↦ Ψ (s / a)) g μ = (a : ℝ≥0∞)⁻¹ * eAmemiyaNorm Ψ g μ := by
  have hscale : ∀ (Θ : ℝ≥0 → ℝ≥0∞) {b : ℝ≥0}, 0 < b →
      eAmemiyaNorm (fun s ↦ Θ (s / b)) g μ ≤ (b : ℝ≥0∞)⁻¹ * eAmemiyaNorm Θ g μ := fun Θ b hb ↦ by
    have hb0 : (b : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hb.ne'
    rw [← ENNReal.mul_le_iff_le_inv hb0 ENNReal.coe_ne_top, eAmemiyaNorm_def Θ]
    refine le_iInf₂ fun k hk ↦ (mul_le_mul_of_nonneg_left
      (eAmemiyaNorm_le_of_pos (fun s ↦ Θ (s / b)) g μ (mul_pos hb hk)) zero_le).trans_eq ?_
    have harg : ∀ x, b * k * ‖g x‖₊ / b = k * ‖g x‖₊ := fun x ↦ by
      rw [mul_assoc, mul_div_cancel_left₀ _ hb.ne']
    simp_rw [harg, ENNReal.coe_mul, ENNReal.mul_inv (Or.inl hb0) (Or.inl ENNReal.coe_ne_top),
      ← mul_assoc, ENNReal.mul_inv_cancel hb0 ENNReal.coe_ne_top, one_mul]
  refine le_antisymm (hscale Ψ ha) ?_
  have hinv := hscale (fun s ↦ Ψ (s / a)) (inv_pos.2 ha)
  have hcomp : (fun s ↦ Ψ (s / a⁻¹ / a)) = Ψ := by
    ext s; rw [div_inv_eq_mul, mul_div_cancel_right₀ s ha.ne']
  rw [hcomp, ENNReal.coe_inv ha.ne', inv_inv] at hinv
  exact (mul_le_mul_of_nonneg_left hinv zero_le).trans_eq <| by
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 ha.ne') ENNReal.coe_ne_top,
      one_mul]

end AmemiyaSeminorm

section IntegralYoung

/-- The *integral Young function* `integralYoung φ t = ∫⁻ u in Ioc 0 t, ENNReal.ofReal (φ u)`. -/
def integralYoung (φ : ℝ → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ u in Ioc (0 : ℝ) (t : ℝ), ENNReal.ofReal (φ u)

/-- Definitional unfolding of `PaperLib.MeasureTheory.integralYoung`. -/
theorem integralYoung_def (φ : ℝ → ℝ) :
    integralYoung φ = fun t : ℝ≥0 ↦ ∫⁻ u in Ioc (0 : ℝ) (t : ℝ), ENNReal.ofReal (φ u) := (rfl)

@[simp, grind =] theorem integralYoung_apply (φ : ℝ → ℝ) (t : ℝ≥0) :
    integralYoung φ t = ∫⁻ u in Ioc (0 : ℝ) (t : ℝ), ENNReal.ofReal (φ u) := (rfl)

@[grind =] theorem integralYoung_zero (φ : ℝ → ℝ) : integralYoung φ 0 = 0 := by
  simp [integralYoung_apply]

/-- Interval-integral representation of `PaperLib.MeasureTheory.integralYoung` for continuous
`φ ≥ 0`. -/
theorem integralYoung_eq_ofReal_intervalIntegral {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Ici 0))
    (hnn : ∀ x, 0 ≤ x → 0 ≤ φ x) (t : ℝ≥0) :
    integralYoung φ t = ENNReal.ofReal (∫ u in (0 : ℝ)..(t : ℝ), φ u) := by
  have hint : IntegrableOn φ (Ioc (0 : ℝ) (t : ℝ)) volume :=
    (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integralYoung_apply, intervalIntegral.integral_of_le t.coe_nonneg,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hnn u hu.1.le)]

private lemma uIcc_subset_Ici_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Set.uIcc a b ⊆ Ici 0 := fun _ hx ↦ by
  rcases Set.mem_uIcc.1 hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact mem_Ici.2 (by linarith)

private lemma continuousOn_integral_Ici {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Ici 0)) :
    ContinuousOn (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, φ u) (Ici 0) := by
  intro x (hx : 0 ≤ x)
  have hb0 : (0 : ℝ) ≤ x + 1 := by positivity
  have hint : IntegrableOn φ (Set.uIcc 0 (x + 1)) volume := by
    rw [Set.uIcc_of_le hb0]; exact (hcont.mono Icc_subset_Ici_self).integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le hb0] at hprim
  exact (hprim x ⟨hx, le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin <|
    mem_nhdsWithin_iff_exists_mem_nhds_inter.2
      ⟨Iio (x + 1), Iio_mem_nhds (lt_add_one x), fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩

/-- Integral construction of Young functions from a continuous monotone density `φ` on `[0, ∞)`. -/
theorem isYoungFunction_integralYoung {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Ici 0))
    (hmono : MonotoneOn φ (Ici 0)) (h0 : φ 0 = 0) (hpos : ∃ x₀ > 0, 0 < φ x₀) :
    IsYoungFunction (integralYoung φ) := by
  have hnn : ∀ x, 0 ≤ x → 0 ≤ φ x := fun x hx ↦ h0 ▸ hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  have hint_nn : ∀ x : ℝ≥0, 0 ≤ ∫ u in (0 : ℝ)..(x : ℝ), φ u := fun x ↦
    intervalIntegral.integral_nonneg x.coe_nonneg fun u hu ↦ hnn u hu.1
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, φ u) := by
    refine convexOn_of_slope_mono_adjacent (convex_Ici 0) fun {x y z} (hx : 0 ≤ x) (hz : 0 ≤ z)
      hxy hyz ↦ ?_
    have hy : 0 ≤ y := hx.trans hxy.le
    have h_ox := (hcont.mono (uIcc_subset_Ici_zero le_rfl hx)).intervalIntegrable (μ := volume)
    have h_xy := (hcont.mono (uIcc_subset_Ici_zero hx hy)).intervalIntegrable (μ := volume)
    have h_oy := (hcont.mono (uIcc_subset_Ici_zero le_rfl hy)).intervalIntegrable (μ := volume)
    have h_yz := (hcont.mono (uIcc_subset_Ici_zero hy hz)).intervalIntegrable (μ := volume)
    rw [sub_eq_iff_eq_add'.2 (intervalIntegral.integral_add_adjacent_intervals h_ox h_xy).symm,
      sub_eq_iff_eq_add'.2 (intervalIntegral.integral_add_adjacent_intervals h_oy h_yz).symm]
    have hub : ∫ u in x..y, φ u ≤ (y - x) * φ y :=
      (intervalIntegral.integral_mono_on hxy.le h_xy intervalIntegrable_const
        fun u hu ↦ hmono (mem_Ici.2 (hx.trans hu.1)) (mem_Ici.2 hy) hu.2).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul])
    have hlb : (z - y) * φ y ≤ ∫ u in y..z, φ u :=
      (by rw [intervalIntegral.integral_const, smul_eq_mul] :
        (z - y) * φ y = ∫ _ in y..z, φ y).trans_le <|
        intervalIntegral.integral_mono_on hyz.le intervalIntegrable_const h_yz
          fun u hu ↦ hmono (mem_Ici.2 hy) (mem_Ici.2 (hy.trans hu.1)) hu.1
    exact ((div_le_iff₀' (sub_pos.2 hxy)).2 hub).trans ((le_div_iff₀' (sub_pos.2 hyz)).2 hlb)
  rw [isYoungFunction_iff]
  refine ⟨integralYoung_zero φ, fun a b t₁ t₂ ht ↦ ?_, fun _ ↦ ?_, ⟨?_, ?_⟩⟩
  · simp_rw [integralYoung_eq_ofReal_intervalIntegral hcont hnn]
    have hc := hconv.2 (mem_Ici.2 a.coe_nonneg) (mem_Ici.2 b.coe_nonneg)
      t₁.coe_nonneg t₂.coe_nonneg (by exact_mod_cast ht)
    simp only [smul_eq_mul] at hc
    have hcast : ((t₁ * a + t₂ * b : ℝ≥0) : ℝ) = (t₁ : ℝ) * (a : ℝ) + (t₂ : ℝ) * (b : ℝ) := by
      push_cast; rfl
    rw [← hcast] at hc
    refine (ENNReal.ofReal_le_ofReal hc).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg (hint_nn a))
      (mul_nonneg t₂.coe_nonneg (hint_nn b)), ENNReal.ofReal_mul t₁.coe_nonneg,
      ENNReal.ofReal_mul t₂.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  · have heq : integralYoung φ = fun t : ℝ≥0 ↦ ENNReal.ofReal (∫ u in (0 : ℝ)..(t : ℝ), φ u) :=
      funext (integralYoung_eq_ofReal_intervalIntegral hcont hnn)
    rw [heq]
    exact (ENNReal.continuous_ofReal.comp ((continuousOn_integral_Ici hcont).comp_continuous
      NNReal.continuous_coe fun y ↦ y.coe_nonneg)).continuousWithinAt
  · exact ⟨1, zero_lt_one, by
      rw [integralYoung_eq_ofReal_intervalIntegral hcont hnn]; exact ENNReal.ofReal_lt_top⟩
  · obtain ⟨x₀, hx₀, hφx₀⟩ := hpos
    lift x₀ to ℝ≥0 using hx₀.le with x₀n
    refine ⟨x₀n + 1, ?_⟩
    rw [integralYoung_eq_ofReal_intervalIntegral hcont hnn, ENNReal.ofReal_pos]
    exact intervalIntegral.integral_pos (by positivity) (hcont.mono Icc_subset_Ici_self)
      (fun u hu ↦ hnn u hu.1.le) ⟨(x₀n : ℝ), ⟨x₀n.coe_nonneg, by push_cast; linarith⟩, hφx₀⟩

private lemma nonneg_inv_of_strictMonoOn {φ ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Ici 0))
    (hφ_mono : StrictMonoOn φ (Ici 0)) (hφ0 : φ 0 = 0)
    (hinv₁ : ∀ u, 0 ≤ u → ψ (φ u) = u) (hinv₂ : ∀ v, 0 ≤ v → φ (ψ v) = v)
    {v : ℝ} (hv : 0 ≤ v) : 0 ≤ ψ v := by
  have hψ0 : ψ 0 = 0 := by simpa [hφ0] using hinv₁ 0 le_rfl
  by_contra! hlt
  have hv_pos : 0 < v := lt_of_le_of_ne hv fun h ↦ hlt.ne (h ▸ hψ0)
  have hφ1_pos : 0 < φ 1 := hφ0 ▸ hφ_mono (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
  have hψφ1 : ψ (φ 1) = 1 := hinv₁ 1 zero_le_one
  rcases le_total v (φ 1) with hle | hle
  · obtain ⟨v₀, hv₀, hv₀_eq⟩ := intermediate_value_Icc hle
      (hψ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hv)))
      ⟨hlt.le, by rw [hψφ1]; exact zero_le_one⟩
    have hv₀_pos : 0 < v₀ := hv_pos.trans_le hv₀.1
    exact hv₀_pos.ne' (by rw [← hinv₂ v₀ hv₀_pos.le, hv₀_eq, hφ0])
  · obtain ⟨v₀, hv₀, hv₀_eq⟩ := intermediate_value_Icc' hle
      (hψ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hφ1_pos.le)))
      ⟨hlt.le, by rw [hψφ1]; exact zero_le_one⟩
    have hv₀_pos : 0 < v₀ := hφ1_pos.trans_le hv₀.1
    exact hv₀_pos.ne' (by rw [← hinv₂ v₀ hv₀_pos.le, hv₀_eq, hφ0])

private lemma real_young_eq_of_eq {φ ψ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ici 0))
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hφ_mono : StrictMonoOn φ (Ici 0)) (hφ0 : φ 0 = 0)
    (hinv₁ : ∀ u, 0 ≤ u → ψ (φ u) = u) (hinv₂ : ∀ v, 0 ≤ v → φ (ψ v) = v)
    {t : ℝ} (ht : 0 ≤ t) :
    t * φ t = (∫ u in (0 : ℝ)..t, φ u) + ∫ v in (0 : ℝ)..(φ t), ψ v := by
  have hφ_nn : ∀ u, 0 ≤ u → 0 ≤ φ u := fun u hu ↦
    hφ0 ▸ hφ_mono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  have hψ_nn : ∀ v, 0 ≤ v → 0 ≤ ψ v :=
    fun _ hv ↦ nonneg_inv_of_strictMonoOn hψ_cont hφ_mono hφ0 hinv₁ hinv₂ hv
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc 0 t ∧ p.2 ∈ Ioc 0 (φ p.1)}
  let T : Set (ℝ × ℝ) := {p | p.2 ∈ Ioc 0 (φ t) ∧ p.1 ∈ Ioo 0 (ψ p.2)}
  have hφ_meas : Measurable (fun u : ℝ ↦ φ (max u 0)) :=
    (hφ_cont.comp_continuous (continuous_id.max continuous_const)
      fun u ↦ le_max_right u 0).measurable
  have hψ_meas : Measurable (fun v : ℝ ↦ ψ (max v 0)) :=
    (hψ_cont.comp_continuous (continuous_id.max continuous_const)
      fun v ↦ le_max_right v 0).measurable
  have hψ_mono : MonotoneOn ψ (Ici 0) := fun a ha b hb hab ↦ by
    by_contra! hgt
    have hlt := hφ_mono (mem_Ici.2 (hψ_nn b hb)) (mem_Ici.2 (hψ_nn a ha)) hgt
    rw [hinv₂ b hb, hinv₂ a ha] at hlt; exact hab.not_gt hlt
  have hmS : MeasurableSet S := by
    have hS_eq : S = {p : ℝ × ℝ | p.1 ∈ Ioc 0 t ∧ 0 < p.2 ∧ p.2 ≤ φ (max p.1 0)} := by
      ext ⟨u, v⟩; simp only [S, mem_ofPred_eq, mem_Ioc]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by rwa [max_eq_left h1.1.le]⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by rwa [max_eq_left h1.1.le] at h3⟩⟩
    rw [hS_eq]
    exact (measurable_fst measurableSet_Ioc).inter ((measurableSet_lt measurable_const
      measurable_snd).inter (measurableSet_le measurable_snd (hφ_meas.comp measurable_fst)))
  have hmT : MeasurableSet T := by
    have hT_eq : T = {p : ℝ × ℝ | p.2 ∈ Ioc 0 (φ t) ∧ 0 < p.1 ∧ p.1 < ψ (max p.2 0)} := by
      ext ⟨u, v⟩; simp only [T, mem_ofPred_eq, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by rwa [max_eq_left h1.1.le]⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by rwa [max_eq_left h1.1.le] at h3⟩⟩
    rw [hT_eq]
    exact (measurable_snd measurableSet_Ioc).inter ((measurableSet_lt measurable_const
      measurable_fst).inter (measurableSet_lt measurable_fst (hψ_meas.comp measurable_snd)))
  have hdisj : Disjoint S T := Set.disjoint_left.2 fun ⟨u, v⟩ ⟨hu, hv⟩ ⟨hv', hu'⟩ ↦ by
    have hlt := hφ_mono (mem_Ici.2 hu.1.le) (mem_Ici.2 (hu'.1.trans hu'.2).le) hu'.2
    rw [hinv₂ v hv'.1.le] at hlt; exact hv.2.not_gt hlt
  have hunion : S ∪ T = Ioc 0 t ×ˢ Ioc 0 (φ t) := by
    ext ⟨u, v⟩; simp only [S, T, mem_union, mem_ofPred_eq, mem_prod, mem_Ioc, mem_Ioo]
    constructor
    · rintro (⟨⟨hu0, hut⟩, hv0, hvu⟩ | ⟨⟨hv0, hvt⟩, hu0, huv⟩)
      · exact ⟨⟨hu0, hut⟩, hv0,
          hvu.trans (hφ_mono.monotoneOn (mem_Ici.2 hu0.le) (mem_Ici.2 ht) hut)⟩
      · have hle := hψ_mono (mem_Ici.2 hv0.le) (mem_Ici.2 (hφ_nn t ht)) hvt
        rw [hinv₁ t ht] at hle; exact ⟨⟨hu0, huv.le.trans hle⟩, hv0, hvt⟩
    · rintro ⟨⟨hu0, hut⟩, hv0, hvt⟩
      rcases le_or_gt v (φ u) with hle | hgt
      · exact Or.inl ⟨⟨hu0, hut⟩, hv0, hle⟩
      · refine Or.inr ⟨⟨hv0, hvt⟩, hu0, ?_⟩
        by_contra! hge
        have hle := hφ_mono.monotoneOn (mem_Ici.2 (hψ_nn v hv0.le)) (mem_Ici.2 hu0.le) hge
        rw [hinv₂ v hv0.le] at hle; exact hgt.not_ge hle
  have hvol_prod : (volume.prod volume) (Ioc (0 : ℝ) t ×ˢ Ioc (0 : ℝ) (φ t)) =
      ENNReal.ofReal (t * φ t) := by
    rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, sub_zero, sub_zero,
      ENNReal.ofReal_mul ht]
  have hvol_S : (volume.prod volume) S = ENNReal.ofReal (∫ u in (0 : ℝ)..t, φ u) := by
    rw [Measure.prod_apply hmS]
    have hpre0 : ∀ u : ℝ, volume (Prod.mk u ⁻¹' S) =
        (Ioc (0 : ℝ) t).indicator (fun x ↦ ENNReal.ofReal (φ x)) u := fun u ↦ by
      by_cases hu : u ∈ Ioc 0 t
      · rw [show Prod.mk u ⁻¹' S = Ioc 0 (φ u) by
          ext v; simp only [S, mem_preimage, mem_ofPred_eq, hu, true_and]]
        simp [hu, Real.volume_Ioc]
      · rw [show Prod.mk u ⁻¹' S = ∅ by
          ext v; simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          exact fun h ↦ absurd h hu]
        simp [hu]
    simp_rw [hpre0]; rw [lintegral_indicator measurableSet_Ioc]
    simpa [integralYoung_apply, Real.coe_toNNReal t ht] using
      integralYoung_eq_ofReal_intervalIntegral hφ_cont hφ_nn t.toNNReal
  have hvol_T : (volume.prod volume) T = ENNReal.ofReal (∫ v in (0 : ℝ)..(φ t), ψ v) := by
    rw [Measure.prod_apply_symm hmT]
    have hpre0 : ∀ v : ℝ, volume ((fun u : ℝ ↦ (u, v)) ⁻¹' T) =
        (Ioc (0 : ℝ) (φ t)).indicator (fun y ↦ ENNReal.ofReal (ψ y)) v := fun v ↦ by
      by_cases hv : v ∈ Ioc 0 (φ t)
      · rw [show (fun u : ℝ ↦ (u, v)) ⁻¹' T = Ioo 0 (ψ v) by
          ext u; simp only [T, mem_preimage, mem_ofPred_eq, hv, true_and]]
        simp [hv, Real.volume_Ioo]
      · rw [show (fun u : ℝ ↦ (u, v)) ⁻¹' T = ∅ by
          ext u; simp only [T, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          exact fun h ↦ absurd h hv]
        simp [hv]
    simp_rw [hpre0]; rw [lintegral_indicator measurableSet_Ioc]
    simpa [integralYoung_apply, Real.coe_toNNReal (φ t) (hφ_nn t ht)] using
      integralYoung_eq_ofReal_intervalIntegral hψ_cont hψ_nn (φ t).toNNReal
  have hi1 : 0 ≤ ∫ u in (0 : ℝ)..t, φ u :=
    intervalIntegral.integral_nonneg ht fun u hu ↦ hφ_nn u hu.1
  have hi2 : 0 ≤ ∫ v in (0 : ℝ)..(φ t), ψ v :=
    intervalIntegral.integral_nonneg (hφ_nn t ht) fun v hv ↦ hψ_nn v hv.1
  have hadd : ENNReal.ofReal (t * φ t) = ENNReal.ofReal
      ((∫ u in (0 : ℝ)..t, φ u) + ∫ v in (0 : ℝ)..(φ t), ψ v) := by
    rw [← hvol_prod, ← hunion, measure_union hdisj hmT, hvol_S, hvol_T, ENNReal.ofReal_add hi1 hi2]
  simpa [ENNReal.toReal_ofReal (mul_nonneg ht (hφ_nn t ht)),
    ENNReal.toReal_ofReal (add_nonneg hi1 hi2)] using congrArg ENNReal.toReal hadd

private lemma real_young_le_and_eq_iff {φ ψ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ici 0))
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hφ_mono : StrictMonoOn φ (Ici 0)) (hφ0 : φ 0 = 0)
    (hinv₁ : ∀ u, 0 ≤ u → ψ (φ u) = u) (hinv₂ : ∀ v, 0 ≤ v → φ (ψ v) = v)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    t * s ≤ (∫ u in (0 : ℝ)..t, φ u) + (∫ v in (0 : ℝ)..s, ψ v) ∧
      (t * s = (∫ u in (0 : ℝ)..t, φ u) + (∫ v in (0 : ℝ)..s, ψ v) ↔ s = φ t) := by
  have hφ_nn : ∀ u, 0 ≤ u → 0 ≤ φ u := fun u hu ↦
    hφ0 ▸ hφ_mono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  have hψ_nn : ∀ v, 0 ≤ v → 0 ≤ ψ v :=
    fun _ hv ↦ nonneg_inv_of_strictMonoOn hψ_cont hφ_mono hφ0 hinv₁ hinv₂ hv
  have hψ_mono : StrictMonoOn ψ (Ici 0) := fun a ha b hb hab ↦ by
    by_contra! hge
    have hle := hφ_mono.monotoneOn (mem_Ici.2 (hψ_nn b hb)) (mem_Ici.2 ((hψ_nn b hb).trans hge)) hge
    rw [hinv₂ b hb, hinv₂ a ha] at hle; exact hab.not_ge hle
  have heq := real_young_eq_of_eq hφ_cont hψ_cont hφ_mono hφ0 hinv₁ hinv₂ ht
  have h_oft := (hψ_cont.mono (uIcc_subset_Ici_zero le_rfl (hφ_nn t ht))).intervalIntegrable
    (μ := volume)
  have h_fts := (hψ_cont.mono (uIcc_subset_Ici_zero (hφ_nn t ht) hs)).intervalIntegrable
    (μ := volume)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals h_oft h_fts).symm
  rcases lt_trichotomy s (φ t) with hlt | rfl | hgt
  · have hstrict : ∫ v in s..(φ t), ψ v < (φ t - s) * t := by
      have hsub : (φ t - s) * t - ∫ v in s..(φ t), ψ v = ∫ v in s..(φ t), (t - ψ v) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const h_fts.symm,
          intervalIntegral.integral_const, smul_eq_mul]
      have hpos : 0 < ∫ v in s..(φ t), (t - ψ v) :=
        intervalIntegral.integral_pos hlt
          (continuousOn_const.sub (hψ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hs))))
          (fun v hv ↦ by
            have hm := hψ_mono.monotoneOn (mem_Ici.2 (hs.trans hv.1.le))
              (mem_Ici.2 (hφ_nn t ht)) hv.2
            rw [hinv₁ t ht] at hm; exact sub_nonneg.2 hm)
          ⟨s, ⟨le_rfl, hlt.le⟩, by
            have hm := hψ_mono (mem_Ici.2 hs) (mem_Ici.2 (hφ_nn t ht)) hlt
            rw [hinv₁ t ht] at hm; exact sub_pos.2 hm⟩
      linarith
    have hflip := intervalIntegral.integral_symm s (φ t) (f := ψ) (μ := volume)
    exact ⟨by linarith, ⟨fun h ↦ absurd h (by linarith), fun h ↦ absurd h hlt.ne⟩⟩
  · exact ⟨heq.le, ⟨fun _ ↦ rfl, fun _ ↦ heq⟩⟩
  · have hstrict : (s - φ t) * t < ∫ v in (φ t)..s, ψ v := by
      have hsub : (∫ v in (φ t)..s, ψ v) - (s - φ t) * t = ∫ v in (φ t)..s, (ψ v - t) := by
        rw [intervalIntegral.integral_sub h_fts intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
      have hpos : 0 < ∫ v in (φ t)..s, (ψ v - t) :=
        intervalIntegral.integral_pos hgt
          ((hψ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 (hφ_nn t ht)))).sub
            continuousOn_const)
          (fun v hv ↦ by
            have hm := hψ_mono.monotoneOn (mem_Ici.2 (hφ_nn t ht))
              (mem_Ici.2 ((hφ_nn t ht).trans hv.1.le)) hv.1.le
            rw [hinv₁ t ht] at hm; exact sub_nonneg.2 hm)
          ⟨s, ⟨hgt.le, le_rfl⟩, by
            have hm := hψ_mono (mem_Ici.2 (hφ_nn t ht)) (mem_Ici.2 hs) hgt
            rw [hinv₁ t ht] at hm; exact sub_pos.2 hm⟩
      linarith
    exact ⟨by linarith, ⟨fun h ↦ absurd h (by linarith), fun h ↦ absurd h hgt.ne'⟩⟩

/-- Young's inequality for mutually inverse integral Young densities. -/
theorem mul_le_integralYoung_add {φ ψ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ici 0))
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hφ_mono : StrictMonoOn φ (Ici 0)) (hφ0 : φ 0 = 0)
    (hinv₁ : ∀ u, 0 ≤ u → ψ (φ u) = u) (hinv₂ : ∀ v, 0 ≤ v → φ (ψ v) = v) (t s : ℝ≥0) :
    (t : ℝ≥0∞) * (s : ℝ≥0∞) ≤ integralYoung φ t + integralYoung ψ s := by
  have hφ_nn : ∀ u, 0 ≤ u → 0 ≤ φ u := fun u hu ↦
    hφ0 ▸ hφ_mono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  have hψ_nn : ∀ v, 0 ≤ v → 0 ≤ ψ v :=
    fun _ hv ↦ nonneg_inv_of_strictMonoOn hψ_cont hφ_mono hφ0 hinv₁ hinv₂ hv
  rw [integralYoung_eq_ofReal_intervalIntegral hφ_cont hφ_nn t,
    integralYoung_eq_ofReal_intervalIntegral hψ_cont hψ_nn s,
    ← ENNReal.ofReal_add (intervalIntegral.integral_nonneg t.coe_nonneg fun u hu ↦ hφ_nn u hu.1)
      (intervalIntegral.integral_nonneg s.coe_nonneg fun v hv ↦ hψ_nn v hv.1),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul t.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal
    (real_young_le_and_eq_iff hφ_cont hψ_cont hφ_mono hφ0 hinv₁ hinv₂ t.coe_nonneg s.coe_nonneg).1

/-- Equality characterization `(t : ℝ≥0∞) * s = integralYoung φ t + integralYoung ψ s ↔ s = φ t`. -/
theorem mul_eq_integralYoung_add_iff {φ ψ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ici 0))
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hφ_mono : StrictMonoOn φ (Ici 0)) (hφ0 : φ 0 = 0)
    (hinv₁ : ∀ u, 0 ≤ u → ψ (φ u) = u) (hinv₂ : ∀ v, 0 ≤ v → φ (ψ v) = v) (t s : ℝ≥0) :
    (t : ℝ≥0∞) * (s : ℝ≥0∞) = integralYoung φ t + integralYoung ψ s ↔ (s : ℝ) = φ (t : ℝ) := by
  have hφ_nn : ∀ u, 0 ≤ u → 0 ≤ φ u := fun u hu ↦
    hφ0 ▸ hφ_mono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  have hψ_nn : ∀ v, 0 ≤ v → 0 ≤ ψ v :=
    fun _ hv ↦ nonneg_inv_of_strictMonoOn hψ_cont hφ_mono hφ0 hinv₁ hinv₂ hv
  have hi1 : 0 ≤ ∫ u in (0 : ℝ)..(t : ℝ), φ u :=
    intervalIntegral.integral_nonneg t.coe_nonneg fun u hu ↦ hφ_nn u hu.1
  have hi2 : 0 ≤ ∫ v in (0 : ℝ)..(s : ℝ), ψ v :=
    intervalIntegral.integral_nonneg s.coe_nonneg fun v hv ↦ hψ_nn v hv.1
  rw [integralYoung_eq_ofReal_intervalIntegral hφ_cont hφ_nn t,
    integralYoung_eq_ofReal_intervalIntegral hψ_cont hψ_nn s,
    ← ENNReal.ofReal_add hi1 hi2, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul t.coe_nonneg,
    ENNReal.ofReal_eq_ofReal_iff (mul_nonneg t.coe_nonneg s.coe_nonneg) (add_nonneg hi1 hi2)]
  exact (real_young_le_and_eq_iff hφ_cont hψ_cont hφ_mono hφ0 hinv₁ hinv₂
    t.coe_nonneg s.coe_nonneg).2

/-- Exact Legendre–Fenchel complement `youngComplement (integralYoung φ) = integralYoung ψ`. -/
theorem youngComplement_integralYoung {φ ψ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ici 0))
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hφ_mono : StrictMonoOn φ (Ici 0)) (hφ0 : φ 0 = 0)
    (hinv₁ : ∀ u, 0 ≤ u → ψ (φ u) = u) (hinv₂ : ∀ v, 0 ≤ v → φ (ψ v) = v) :
    youngComplement (integralYoung φ) = integralYoung ψ := by
  ext s; rw [youngComplement_apply]
  refine le_antisymm (iSup_le fun t ↦ tsub_le_iff_left.2
    (mul_le_integralYoung_add hφ_cont hψ_cont hφ_mono hφ0 hinv₁ hinv₂ t s)) ?_
  let t₀ : ℝ≥0 :=
    ⟨ψ (s : ℝ), nonneg_inv_of_strictMonoOn hψ_cont hφ_mono hφ0 hinv₁ hinv₂ s.coe_nonneg⟩
  have heq : (t₀ : ℝ≥0∞) * (s : ℝ≥0∞) = integralYoung φ t₀ + integralYoung ψ s :=
    (mul_eq_integralYoung_add_iff hφ_cont hψ_cont hφ_mono hφ0 hinv₁ hinv₂ t₀ s).2
      (hinv₂ (s : ℝ) s.coe_nonneg).symm
  have hfin : integralYoung φ t₀ ≠ ∞ := by
    rw [integralYoung_eq_ofReal_intervalIntegral hφ_cont (fun u hu ↦
      hφ0 ▸ hφ_mono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu) t₀]
    exact ENNReal.ofReal_ne_top
  have hsub : integralYoung ψ s = (t₀ : ℝ≥0∞) * (s : ℝ≥0∞) - integralYoung φ t₀ := by
    rw [heq, ENNReal.add_sub_cancel_left hfin]
  rw [hsub]
  exact le_iSup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (s : ℝ≥0∞) - integralYoung φ t) t₀

end IntegralYoung

end PaperLib.MeasureTheory
