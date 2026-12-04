/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Fixed-Source Weighted Lebesgue Interpolation

Direct target-measure Hölder log-convexity and continuous linear operator interpolation from a
common seminormed space `X` (in particular `X = Lp E p μ`) into weighted Lebesgue spaces
`Lp F (ENNReal.ofReal b) (μ'.withDensity (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁)))`
where `1 / b = (1 - θ) / p₀ + θ / p₁`, across all positive exponents `0 < p₀, p₁ < ∞`
(quasi-Banach `eLpNorm` bounds) and `1 ≤ p₀, p₁ < ∞` (bundled continuous linear operators
`fixedSourceWeightedLpCLM` and `fixedSourceLpWeightedLpCLM`).

## Main declarations

* `MeasureTheory.paleyHausdorffYoungTheta`, `MeasureTheory.paleyHausdorffYoungTheta_mem_Icc`,
  `MeasureTheory.one_div_eq_paleyHausdorffYoungTheta`,
  `MeasureTheory.paleyHausdorffYoung_weight_exp_eq`: Paley–Hausdorff–Young interpolation parameter
  and exponent identities.
* `MeasureTheory.eLpNorm_withDensity_weighted_le`,
  `MeasureTheory.eLpNorm_withDensity_weighted_le_of_bounds`: weighted Lebesgue Hölder log-convexity
  for all `0 < p₀, p₁ < ∞`, `θ ∈ [0, 1]`, and `1 / b = (1 - θ) / p₀ + θ / p₁`.
* `MeasureTheory.ae_eq_of_dense_continuousLinearMap_withDensity`,
  `MeasureTheory.fixedSourceWeightedLpCLM`, `MeasureTheory.fixedSourceWeightedLpCLM_coeFn_ae`,
  `MeasureTheory.fixedSourceWeightedLpCLM_unique`, `MeasureTheory.norm_fixedSourceWeightedLpCLM_le`,
  `MeasureTheory.norm_fixedSourceWeightedLpCLM_le_of_bounds`,
  `MeasureTheory.fixedSourceLpWeightedLpCLM`: fixed-source continuous linear operator interpolation
  and uniqueness from `μ'`-a.e. agreement on a dense subset.
* `MeasureTheory.fixedSourceWeighted_dirac_sharp_const`,
  `MeasureTheory.exists_nontrivial_fixedSourceWeightedLpCLM`: sharpness of `M₀ ^ (1 - θ) * M₁ ^ θ`
  and a concrete nontrivial example.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Paley–Hausdorff–Young Interpolation Parameter Identities -/

section WeightIdentities

/-- Interpolation parameter `θ ∈ [0, 1]` solving `1 / b = (1 - θ) / p + θ / (p / (p - 1))` for
`1 < p ≤ 2` and `p ≤ b ≤ p / (p - 1)`. -/
@[expose] def paleyHausdorffYoungTheta (p b : ℝ) : ℝ :=
  if p = 2 then 0 else (1 / p - 1 / b) / (1 / p - (p - 1) / p)

/-- Definitional unfolding of `paleyHausdorffYoungTheta`. -/
theorem paleyHausdorffYoungTheta_def (p b : ℝ) :
    paleyHausdorffYoungTheta p b =
      if p = 2 then 0 else (1 / p - 1 / b) / (1 / p - (p - 1) / p) := rfl

/-- For `1 < p ≤ 2` and `p ≤ b ≤ p / (p - 1)`, `paleyHausdorffYoungTheta p b ∈ [0, 1]`. -/
theorem paleyHausdorffYoungTheta_mem_Icc {p b : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hpb : p ≤ b) (hbp' : b ≤ p / (p - 1)) :
    paleyHausdorffYoungTheta p b ∈ Icc 0 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hb0 : 0 < b := hp0.trans_le hpb
  rw [paleyHausdorffYoungTheta_def]
  split_ifs with hp_eq
  · exact ⟨le_rfl, zero_le_one⟩
  · have hp_lt : p < 2 := lt_of_le_of_ne hp₂ hp_eq
    have hden : 1 / p - (p - 1) / p = (2 - p) / p := by ring
    have hden_pos : 0 < 1 / p - (p - 1) / p := by rw [hden]; exact div_pos (by linarith) hp0
    have hnum_nonneg : 0 ≤ 1 / p - 1 / b :=
      sub_nonneg.2 (one_div_le_one_div_of_le hp0 hpb)
    have hinv_le : (p - 1) / p ≤ 1 / b := by
      have h := one_div_le_one_div_of_le hb0 hbp'
      rwa [one_div_div] at h
    have hnum_le : 1 / p - 1 / b ≤ 1 / p - (p - 1) / p := sub_le_sub_left hinv_le (1 / p)
    exact ⟨div_nonneg hnum_nonneg hden_pos.le, (div_le_one hden_pos).2 hnum_le⟩

/-- Reciprocal interpolation identity `1 / b = (1 - θ) / p + θ / (p / (p - 1))` for
`θ = paleyHausdorffYoungTheta p b`. -/
theorem one_div_eq_paleyHausdorffYoungTheta {p b : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hpb : p ≤ b) (hbp' : b ≤ p / (p - 1)) :
    1 / b = (1 - paleyHausdorffYoungTheta p b) / p +
      paleyHausdorffYoungTheta p b / (p / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hb0 : 0 < b := hp0.trans_le hpb
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp₁
  rw [paleyHausdorffYoungTheta_def]
  split_ifs with hp_eq
  · subst hp_eq
    have hb_eq : b = 2 := le_antisymm (by norm_num at hbp'; exact hbp') hpb
    subst hb_eq; norm_num
  · have hp_lt : p < 2 := lt_of_le_of_ne hp₂ hp_eq
    have h2p_ne : 2 - p ≠ 0 := by linarith
    have hden : 1 / p - (p - 1) / p = (2 - p) / p := by ring
    rw [hden]
    field_simp [hp0.ne', hb0.ne', hp1_pos.ne', h2p_ne]
    ring

/-- Weight-exponent identity `(2 - p) * (b * (1 - θ) / p) = b * (1 / b - (p - 1) / p)` for
`θ = paleyHausdorffYoungTheta p b`. -/
theorem paleyHausdorffYoung_weight_exp_eq {p b : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hpb : p ≤ b) (hbp' : b ≤ p / (p - 1)) :
    (2 - p) * (b * (1 - paleyHausdorffYoungTheta p b) / p) = b * (1 / b - (p - 1) / p) ∧
      ((2 - p) / p) * (1 - paleyHausdorffYoungTheta p b) = 1 / b - (p - 1) / p := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hb0 : 0 < b := hp0.trans_le hpb
  rw [paleyHausdorffYoungTheta_def]
  split_ifs with hp_eq
  · subst hp_eq
    have hb_eq : b = 2 := le_antisymm (by norm_num at hbp'; exact hbp') hpb
    subst hb_eq; norm_num
  · have hp_lt : p < 2 := lt_of_le_of_ne hp₂ hp_eq
    have h2p_ne : 2 - p ≠ 0 := by linarith
    have hden : 1 / p - (p - 1) / p = (2 - p) / p := by ring
    rw [hden]
    constructor
    · field_simp [hp0.ne', hb0.ne', h2p_ne]; ring
    · field_simp [hp0.ne', hb0.ne', h2p_ne]; ring

end WeightIdentities

/-! ### 2. Weighted `eLpNorm` Log-Convexity via Hölder's Inequality -/

section LogConvexity

variable {α F : Type*} [MeasurableSpace α] [SeminormedAddCommGroup F]

private theorem pos_of_one_div_eq {p₀ p₁ θ b : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hθ : θ ∈ Icc 0 1) (hb : 1 / b = (1 - θ) / p₀ + θ / p₁) : 0 < b := by
  have hinv_pos : 0 < (1 - θ) / p₀ + θ / p₁ := by
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
    · simpa using div_pos one_pos hp₀
    · exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.2 hθ.2) hp₀.le) (div_pos hθ0 hp₁)
  exact one_div_pos.1 (hb.symm ▸ hinv_pos)

private theorem aemeasurable_prod_rpow {μ' : Measure α} {c₀ c₁ : ℝ} {ω₀ ω₁ : α → ℝ≥0∞}
    (hw₀ : AEMeasurable ω₀ μ') (hw₁ : AEMeasurable ω₁ μ') :
    AEMeasurable (fun x ↦ ω₀ x ^ c₀ * ω₁ x ^ c₁) μ' :=
  (hw₀.pow_const c₀).mul (hw₁.pow_const c₁)

private theorem ae_pos_lt_top_prod_rpow {μ' : Measure α} {c₀ c₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) {ω₀ ω₁ : α → ℝ≥0∞}
    (hpos₀ : ∀ᵐ x ∂μ', 0 < ω₀ x ∧ ω₀ x < ⊤) (hpos₁ : ∀ᵐ x ∂μ', 0 < ω₁ x ∧ ω₁ x < ⊤) :
    ∀ᵐ x ∂μ', 0 < ω₀ x ^ c₀ * ω₁ x ^ c₁ ∧ ω₀ x ^ c₀ * ω₁ x ^ c₁ < ⊤ := by
  filter_upwards [hpos₀, hpos₁] with x ⟨h0p, h0t⟩ ⟨h1p, h1t⟩
  exact ⟨ENNReal.mul_pos (ENNReal.rpow_pos h0p h0t.ne).ne' (ENNReal.rpow_pos h1p h1t.ne).ne',
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hc₀ h0t.ne)
      (ENNReal.rpow_lt_top_of_nonneg hc₁ h1t.ne)⟩

private theorem eLpNorm_withDensity_ofReal_eq {μ' : Measure α} {w : α → ℝ≥0∞}
    (hw : AEMeasurable w μ') {p : ℝ} (hp : 0 < p) {g : α → F}
    (hg : AEStronglyMeasurable g μ') :
    eLpNorm g (ENNReal.ofReal p) (μ'.withDensity w) =
      (∫⁻ x, w x * ‖g x‖ₑ ^ p ∂μ') ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
      (hg.mono_ac (withDensity_absolutelyContinuous μ' w)),
    ENNReal.toReal_ofReal hp.le,
    lintegral_withDensity_eq_lintegral_mul₀ hw (hg.eNorm.pow_const p)]
  rfl

/-- **Weighted Lebesgue Hölder log-convexity** across all positive exponents `0 < p₀, p₁ < ∞`,
`θ ∈ [0, 1]`, and `1 / b = (1 - θ) / p₀ + θ / p₁`:
`‖g‖_{L^b(ω dμ')} ≤ ‖g‖_{L^{p₀}(ω₀ dμ')} ^ (1 - θ) * ‖g‖_{L^{p₁}(ω₁ dμ')} ^ θ`
for `ω x = ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁)`. -/
theorem eLpNorm_withDensity_weighted_le {μ' : Measure α} {p₀ p₁ θ b : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hθ : θ ∈ Icc 0 1)
    (hb : 1 / b = (1 - θ) / p₀ + θ / p₁) {ω₀ ω₁ : α → ℝ≥0∞}
    (hw₀ : AEMeasurable ω₀ μ') (hw₁ : AEMeasurable ω₁ μ') {g : α → F}
    (hg : AEStronglyMeasurable g μ') :
    eLpNorm g (ENNReal.ofReal b)
        (μ'.withDensity (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁))) ≤
      eLpNorm g (ENNReal.ofReal p₀) (μ'.withDensity ω₀) ^ (1 - θ) *
        eLpNorm g (ENNReal.ofReal p₁) (μ'.withDensity ω₁) ^ θ := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · have hb_eq : b = p₀ := inv_injective (by simpa [one_div] using hb)
    have hw_eq : (fun x ↦ ω₀ x ^ (b * (1 - 0) / p₀) * ω₁ x ^ (b * 0 / p₁)) = ω₀ := by
      ext x; simp [hb_eq, div_self hp₀.ne']
    rw [hw_eq, hb_eq]; simp
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
  · have hb_eq : b = p₁ := inv_injective (by simpa [one_div] using hb)
    have hw_eq : (fun x ↦ ω₀ x ^ (b * (1 - 1) / p₀) * ω₁ x ^ (b * 1 / p₁)) = ω₁ := by
      ext x; simp [hb_eq, div_self hp₁.ne']
    rw [hw_eq, hb_eq]; simp
  have hb_pos : 0 < b := pos_of_one_div_eq hp₀ hp₁ hθ hb
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  set α₀ : ℝ := b * (1 - θ) / p₀
  set α₁ : ℝ := b * θ / p₁
  have hα₀ : 0 < α₀ := div_pos (mul_pos hb_pos h1θ) hp₀
  have hα₁ : 0 < α₁ := div_pos (mul_pos hb_pos hθ0) hp₁
  have hsum : α₀ + α₁ = 1 := by
    dsimp [α₀, α₁]
    calc b * (1 - θ) / p₀ + b * θ / p₁ = b * ((1 - θ) / p₀ + θ / p₁) := by ring
      _ = b * (1 / b) := by rw [← hb]
      _ = 1 := mul_one_div_cancel hb_pos.ne'
  have hconj : (α₀⁻¹).HolderConjugate (α₁⁻¹) :=
    Real.holderConjugate_iff.2 ⟨(one_lt_inv₀ hα₀).2 (by linarith),
      by rw [inv_inv, inv_inv]; exact hsum⟩
  rw [eLpNorm_withDensity_ofReal_eq (aemeasurable_prod_rpow hw₀ hw₁) hb_pos hg,
    eLpNorm_withDensity_ofReal_eq hw₀ hp₀ hg, eLpNorm_withDensity_ofReal_eq hw₁ hp₁ hg]
  have hpt : ∀ x : α, (ω₀ x ^ α₀ * ω₁ x ^ α₁) * ‖g x‖ₑ ^ b =
      (ω₀ x * ‖g x‖ₑ ^ p₀) ^ α₀ * (ω₁ x * ‖g x‖ₑ ^ p₁) ^ α₁ := fun x ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ENNReal.mul_rpow_of_nonneg _ _ hα₁.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_mul_mul_comm,
      ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hp₀.le hα₀.le) (mul_nonneg hp₁.le hα₁.le)]
    congr 2
    dsimp [α₀, α₁]
    field_simp [hp₀.ne', hp₁.ne']
    ring
  simp_rw [hpt]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ' hconj
    ((hw₀.mul (hg.eNorm.pow_const p₀)).pow_const α₀)
    ((hw₁.mul (hg.eNorm.pow_const p₁)).pow_const α₁)
  dsimp only [Pi.mul_apply] at hhold
  have h0_eq : (∫⁻ x, ((ω₀ x * ‖g x‖ₑ ^ p₀) ^ α₀) ^ α₀⁻¹ ∂μ') ^ (1 / α₀⁻¹) =
      (∫⁻ x, ω₀ x * ‖g x‖ₑ ^ p₀ ∂μ') ^ α₀ := by
    rw [one_div, inv_inv]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one]
  have h1_eq : (∫⁻ x, ((ω₁ x * ‖g x‖ₑ ^ p₁) ^ α₁) ^ α₁⁻¹ ∂μ') ^ (1 / α₁⁻¹) =
      (∫⁻ x, ω₁ x * ‖g x‖ₑ ^ p₁ ∂μ') ^ α₁ := by
    rw [one_div, inv_inv]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₁.ne', ENNReal.rpow_one]
  rw [h0_eq, h1_eq] at hhold
  refine (ENNReal.rpow_le_rpow hhold (one_div_nonneg.2 hb_pos.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hb_pos.le),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 2
  · dsimp [α₀]; field_simp [hb_pos.ne', hp₀.ne']
  · dsimp [α₁]; field_simp [hb_pos.ne', hp₁.ne']

/-- Quasi-Banach and general exponent operator bound (`0 < p₀, p₁ < ∞`) for any map `T : X → α → F`
with `μ'`-a.e. strongly measurable outputs satisfying endpoint weighted `L^p` bounds. -/
theorem eLpNorm_withDensity_weighted_le_of_bounds {X : Type*} [SeminormedAddCommGroup X]
    {μ' : Measure α} {p₀ p₁ θ b M₀ M₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hθ : θ ∈ Icc 0 1)
    (hb : 1 / b = (1 - θ) / p₀ + θ / p₁) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) {ω₀ ω₁ : α → ℝ≥0∞}
    (hw₀ : AEMeasurable ω₀ μ') (hw₁ : AEMeasurable ω₁ μ')
    {T : X → α → F} (hTm : ∀ v : X, AEStronglyMeasurable (T v) μ')
    (hb₀ : ∀ v : X, eLpNorm (T v) (ENNReal.ofReal p₀) (μ'.withDensity ω₀) ≤
      ENNReal.ofReal M₀ * ‖v‖ₑ)
    (hb₁ : ∀ v : X, eLpNorm (T v) (ENNReal.ofReal p₁) (μ'.withDensity ω₁) ≤
      ENNReal.ofReal M₁ * ‖v‖ₑ)
    (v : X) :
    eLpNorm (T v) (ENNReal.ofReal b)
        (μ'.withDensity (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁))) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ‖v‖ₑ := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  calc eLpNorm (T v) (ENNReal.ofReal b)
        (μ'.withDensity (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁)))
      ≤ eLpNorm (T v) (ENNReal.ofReal p₀) (μ'.withDensity ω₀) ^ (1 - θ) *
          eLpNorm (T v) (ENNReal.ofReal p₁) (μ'.withDensity ω₁) ^ θ :=
        eLpNorm_withDensity_weighted_le hp₀ hp₁ hθ hb hw₀ hw₁ (hTm v)
    _ ≤ (ENNReal.ofReal M₀ * ‖v‖ₑ) ^ (1 - θ) * (ENNReal.ofReal M₁ * ‖v‖ₑ) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow (hb₀ v) h1θ) (ENNReal.rpow_le_rpow (hb₁ v) hθ.1)
    _ = ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ‖v‖ₑ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ hθ.1,
          mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ h1θ hθ.1, sub_add_cancel,
          ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hM₀ h1θ,
          ENNReal.ofReal_rpow_of_nonneg hM₁ hθ.1,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hM₀ _)]

end LogConvexity

/-! ### 3. Fixed-Source Continuous Linear Operator Interpolation (`1 ≤ p₀, p₁ < ∞`) -/

section ContinuousLinearOperator

variable {𝕜 X Y α E F : Type*} [RCLike 𝕜] [MeasurableSpace Y] [MeasurableSpace α]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Almost-everywhere equivalence between `μ'.withDensity w` and `μ'` for a `μ'`-a.e. positive
finite weight `w`. -/
private theorem ae_withDensity_iff_of_pos {μ' : Measure α} {w : α → ℝ≥0∞}
    (hw : AEMeasurable w μ') (hpos : ∀ᵐ x ∂μ', 0 < w x ∧ w x < ⊤) {P : α → Prop} :
    (∀ᵐ x ∂μ'.withDensity w, P x) ↔ ∀ᵐ x ∂μ', P x := by
  rw [ae_withDensity_iff' hw]
  exact ⟨fun h ↦ by filter_upwards [h, hpos] with x hx hp using hx hp.1.ne',
    fun h ↦ by filter_upwards [h] with x hx _ using hx⟩

/-- Absolute continuity `μ' ≪ μ'.withDensity w` when `0 < w x < ⊤` `μ'`-almost everywhere. -/
private theorem absolutelyContinuous_of_withDensity_pos {μ' : Measure α} {w : α → ℝ≥0∞}
    (hw : AEMeasurable w μ') (hpos : ∀ᵐ x ∂μ', 0 < w x ∧ w x < ⊤) :
    μ' ≪ μ'.withDensity w := fun s hs ↦ by
  have h : ∀ᵐ x ∂μ'.withDensity w, x ∉ s := ae_iff.2 (by simpa using hs)
  rw [ae_withDensity_iff_of_pos hw hpos] at h
  simpa [ae_iff] using h

/-- Almost-everywhere consistency propagates from a dense subset `S ⊆ X` to all of `X` for
continuous linear maps into weighted `L^p` spaces with `μ'`-a.e. positive finite weights. -/
theorem ae_eq_of_dense_continuousLinearMap_withDensity {μ' : Measure α} {p₀ p₁ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {ω₀ ω₁ : α → ℝ≥0∞} (hw₀ : AEMeasurable ω₀ μ') (hw₁ : AEMeasurable ω₁ μ')
    (hpos₀ : ∀ᵐ x ∂μ', 0 < ω₀ x ∧ ω₀ x < ⊤) (hpos₁ : ∀ᵐ x ∂μ', 0 < ω₁ x ∧ ω₁ x < ⊤)
    (A₀ : X →L[𝕜] Lp F (ENNReal.ofReal p₀) (μ'.withDensity ω₀))
    (A₁ : X →L[𝕜] Lp F (ENNReal.ofReal p₁) (μ'.withDensity ω₁))
    {S : Set X} (hS : Dense S)
    (hagree : ∀ v ∈ S, (A₀ v : α → F) =ᵐ[μ'] (A₁ v : α → F)) (v : X) :
    (A₀ v : α → F) =ᵐ[μ'] (A₁ v : α → F) := by
  obtain ⟨u, huS, huv⟩ := mem_closure_iff_seq_limit.1 (hS v)
  have h0_lim : Tendsto (fun n ↦ A₀ (u n)) atTop (𝓝 (A₀ v)) :=
    (A₀.continuous.tendsto v).comp huv
  obtain ⟨n₀, hn₀, hae₀_w⟩ := (tendstoInMeasure_of_tendsto_Lp h0_lim).exists_seq_tendsto_ae
  have hae₀ : ∀ᵐ x ∂μ', Tendsto (fun k ↦ (A₀ (u (n₀ k)) : α → F) x) atTop (𝓝 ((A₀ v : α → F) x)) :=
    (ae_withDensity_iff_of_pos hw₀ hpos₀).1 hae₀_w
  have h1_lim : Tendsto (fun k ↦ A₁ (u (n₀ k))) atTop (𝓝 (A₁ v)) :=
    ((A₁.continuous.tendsto v).comp huv).comp hn₀.tendsto_atTop
  obtain ⟨n₁, hn₁, hae₁_w⟩ := (tendstoInMeasure_of_tendsto_Lp h1_lim).exists_seq_tendsto_ae
  have hae₁ : ∀ᵐ x ∂μ',
      Tendsto (fun j ↦ (A₁ (u (n₀ (n₁ j))) : α → F) x) atTop (𝓝 ((A₁ v : α → F) x)) :=
    (ae_withDensity_iff_of_pos hw₁ hpos₁).1 hae₁_w
  have hag_seq : ∀ᵐ x ∂μ', ∀ j : ℕ,
      (A₀ (u (n₀ (n₁ j))) : α → F) x = (A₁ (u (n₀ (n₁ j))) : α → F) x :=
    ae_all_iff.2 fun j ↦ hagree (u (n₀ (n₁ j))) (huS (n₀ (n₁ j)))
  filter_upwards [hae₀, hae₁, hag_seq] with x hx₀ hx₁ hxeq
  have hx₀' : Tendsto (fun j ↦ (A₀ (u (n₀ (n₁ j))) : α → F) x) atTop (𝓝 ((A₀ v : α → F) x)) :=
    hx₀.comp hn₁.tendsto_atTop
  have hx₁' : Tendsto (fun j ↦ (A₀ (u (n₀ (n₁ j))) : α → F) x) atTop (𝓝 ((A₁ v : α → F) x)) :=
    hx₁.congr fun j ↦ (hxeq j).symm
  exact tendsto_nhds_unique hx₀' hx₁'

/-- Pointwise interpolated `eLpNorm` bound for `A₀ v` when `A₀` and `A₁` agree `μ'`-a.e. on a dense
subset `S ⊆ X`. -/
theorem eLpNorm_fixedSourceWeighted_le {μ' : Measure α} {p₀ p₁ θ b : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ : θ ∈ Icc 0 1)
    (hb : 1 / b = (1 - θ) / p₀ + θ / p₁)
    {ω₀ ω₁ : α → ℝ≥0∞} (hw₀ : AEMeasurable ω₀ μ') (hw₁ : AEMeasurable ω₁ μ')
    (hpos₀ : ∀ᵐ x ∂μ', 0 < ω₀ x ∧ ω₀ x < ⊤) (hpos₁ : ∀ᵐ x ∂μ', 0 < ω₁ x ∧ ω₁ x < ⊤)
    (A₀ : X →L[𝕜] Lp F (ENNReal.ofReal p₀) (μ'.withDensity ω₀))
    (A₁ : X →L[𝕜] Lp F (ENNReal.ofReal p₁) (μ'.withDensity ω₁))
    {S : Set X} (hS : Dense S)
    (hagree : ∀ v ∈ S, (A₀ v : α → F) =ᵐ[μ'] (A₁ v : α → F)) (v : X) :
    eLpNorm (A₀ v : α → F) (ENNReal.ofReal b)
      (μ'.withDensity (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁))) ≤
      ENNReal.ofReal (‖A₀‖ ^ (1 - θ) * ‖A₁‖ ^ θ) * ‖v‖ₑ := by
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hag_v : (A₀ v : α → F) =ᵐ[μ'] (A₁ v : α → F) :=
    ae_eq_of_dense_continuousLinearMap_withDensity hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree v
  have hasm : AEStronglyMeasurable (A₀ v : α → F) μ' :=
    (Lp.aestronglyMeasurable (A₀ v)).mono_ac (absolutelyContinuous_of_withDensity_pos hw₀ hpos₀)
  have heq₁ : eLpNorm (A₀ v : α → F) (ENNReal.ofReal p₁) (μ'.withDensity ω₁) =
      eLpNorm (A₁ v : α → F) (ENNReal.ofReal p₁) (μ'.withDensity ω₁) :=
    eLpNorm_congr_ae ((ae_withDensity_iff_of_pos hw₁ hpos₁).2 hag_v)
  have hb₀ : eLpNorm (A₀ v : α → F) (ENNReal.ofReal p₀) (μ'.withDensity ω₀) ≤
      ENNReal.ofReal ‖A₀‖ * ‖v‖ₑ := by
    simpa [← Lp.eNorm_def, ofReal_norm] using A₀.le_opENorm v
  have hb₁ : eLpNorm (A₀ v : α → F) (ENNReal.ofReal p₁) (μ'.withDensity ω₁) ≤
      ENNReal.ofReal ‖A₁‖ * ‖v‖ₑ := by
    rw [heq₁]
    simpa [← Lp.eNorm_def, ofReal_norm] using A₁.le_opENorm v
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  calc eLpNorm (A₀ v : α → F) (ENNReal.ofReal b)
        (μ'.withDensity (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁)))
      ≤ eLpNorm (A₀ v : α → F) (ENNReal.ofReal p₀) (μ'.withDensity ω₀) ^ (1 - θ) *
          eLpNorm (A₀ v : α → F) (ENNReal.ofReal p₁) (μ'.withDensity ω₁) ^ θ :=
        eLpNorm_withDensity_weighted_le hp₀_pos hp₁_pos hθ hb hw₀ hw₁ hasm
    _ ≤ (ENNReal.ofReal ‖A₀‖ * ‖v‖ₑ) ^ (1 - θ) * (ENNReal.ofReal ‖A₁‖ * ‖v‖ₑ) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow hb₀ h1θ) (ENNReal.rpow_le_rpow hb₁ hθ.1)
    _ = ENNReal.ofReal (‖A₀‖ ^ (1 - θ) * ‖A₁‖ ^ θ) * ‖v‖ₑ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ hθ.1,
          mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ h1θ hθ.1, sub_add_cancel,
          ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h1θ,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ.1,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]

/-- Weighted `MemLp` membership of `A₀ v` at the interpolated exponent `b` and product-power
weight. -/
theorem memLp_fixedSourceWeighted {μ' : Measure α} {p₀ p₁ θ b : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ : θ ∈ Icc 0 1)
    (hb : 1 / b = (1 - θ) / p₀ + θ / p₁)
    {ω₀ ω₁ : α → ℝ≥0∞} (hw₀ : AEMeasurable ω₀ μ') (hw₁ : AEMeasurable ω₁ μ')
    (hpos₀ : ∀ᵐ x ∂μ', 0 < ω₀ x ∧ ω₀ x < ⊤) (hpos₁ : ∀ᵐ x ∂μ', 0 < ω₁ x ∧ ω₁ x < ⊤)
    (A₀ : X →L[𝕜] Lp F (ENNReal.ofReal p₀) (μ'.withDensity ω₀))
    (A₁ : X →L[𝕜] Lp F (ENNReal.ofReal p₁) (μ'.withDensity ω₁))
    {S : Set X} (hS : Dense S)
    (hagree : ∀ v ∈ S, (A₀ v : α → F) =ᵐ[μ'] (A₁ v : α → F)) (v : X) :
    MemLp (A₀ v : α → F) (ENNReal.ofReal b)
      (μ'.withDensity (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁))) :=
  (eLpNorm_fixedSourceWeighted_le hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree v).trans_lt
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top).lt_top

/-- **Fixed-source continuous linear weighted `L^p` interpolation** (`1 ≤ p₀, p₁ < ∞`,
`θ ∈ [0, 1]`, `1 / b = (1 - θ) / p₀ + θ / p₁`): given `A₀ : X →L[𝕜] Lp F p₀ (ω₀ dμ')` and
`A₁ : X →L[𝕜] Lp F p₁ (ω₁ dμ')` agreeing `μ'`-a.e. on a dense subset `S ⊆ X`, produces the
interpolated continuous linear operator `X →L[𝕜] Lp F b (ω dμ')`. -/
def fixedSourceWeightedLpCLM {μ' : Measure α} {p₀ p₁ θ b : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    [Fact (1 ≤ ENNReal.ofReal b)]
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ : θ ∈ Icc 0 1)
    (hb : 1 / b = (1 - θ) / p₀ + θ / p₁)
    {ω₀ ω₁ : α → ℝ≥0∞} (hw₀ : AEMeasurable ω₀ μ') (hw₁ : AEMeasurable ω₁ μ')
    (hpos₀ : ∀ᵐ x ∂μ', 0 < ω₀ x ∧ ω₀ x < ⊤) (hpos₁ : ∀ᵐ x ∂μ', 0 < ω₁ x ∧ ω₁ x < ⊤)
    (A₀ : X →L[𝕜] Lp F (ENNReal.ofReal p₀) (μ'.withDensity ω₀))
    (A₁ : X →L[𝕜] Lp F (ENNReal.ofReal p₁) (μ'.withDensity ω₁))
    {S : Set X} (hS : Dense S)
    (hagree : ∀ v ∈ S, (A₀ v : α → F) =ᵐ[μ'] (A₁ v : α → F)) :
    X →L[𝕜] Lp F (ENNReal.ofReal b)
      (μ'.withDensity (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁))) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        (memLp_fixedSourceWeighted hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree v).toLp (A₀ v)
      map_add' := fun u v ↦ Lp.ext <| by
        have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀
        have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
        have hb_pos : 0 < b := pos_of_one_div_eq hp₀_pos hp₁_pos hθ hb
        have hwθ := aemeasurable_prod_rpow (c₀ := b * (1 - θ) / p₀) (c₁ := b * θ / p₁) hw₀ hw₁
        have hposθ := ae_pos_lt_top_prod_rpow
          (div_nonneg (mul_nonneg hb_pos.le (sub_nonneg.2 hθ.2)) hp₀_pos.le)
          (div_nonneg (mul_nonneg hb_pos.le hθ.1) hp₁_pos.le) hpos₀ hpos₁
        have hA₀_add : (A₀ (u + v) : α → F) =ᵐ[μ'.withDensity ω₀]
            (A₀ u : α → F) + (A₀ v : α → F) := by
          rw [map_add]; exact Lp.coeFn_add _ _
        have hmu := memLp_fixedSourceWeighted hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree u
        have hmv := memLp_fixedSourceWeighted hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree v
        have hmuv :=
          memLp_fixedSourceWeighted hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree (u + v)
        filter_upwards [hmuv.coeFn_toLp, Lp.coeFn_add (hmu.toLp _) (hmv.toLp _), hmu.coeFn_toLp,
          hmv.coeFn_toLp, (ae_withDensity_iff_of_pos hwθ hposθ).2
            ((ae_withDensity_iff_of_pos hw₀ hpos₀).1 hA₀_add)]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c v ↦ Lp.ext <| by
        have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀
        have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
        have hb_pos : 0 < b := pos_of_one_div_eq hp₀_pos hp₁_pos hθ hb
        have hwθ := aemeasurable_prod_rpow (c₀ := b * (1 - θ) / p₀) (c₁ := b * θ / p₁) hw₀ hw₁
        have hposθ := ae_pos_lt_top_prod_rpow
          (div_nonneg (mul_nonneg hb_pos.le (sub_nonneg.2 hθ.2)) hp₀_pos.le)
          (div_nonneg (mul_nonneg hb_pos.le hθ.1) hp₁_pos.le) hpos₀ hpos₁
        have hA₀_smul : (A₀ (c • v) : α → F) =ᵐ[μ'.withDensity ω₀] c • (A₀ v : α → F) := by
          rw [map_smul]; exact Lp.coeFn_smul _ _
        have hmv := memLp_fixedSourceWeighted hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree v
        have hmcv :=
          memLp_fixedSourceWeighted hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree (c • v)
        filter_upwards [hmcv.coeFn_toLp, Lp.coeFn_smul c (hmv.toLp _), hmv.coeFn_toLp,
          (ae_withDensity_iff_of_pos hwθ hposθ).2
            ((ae_withDensity_iff_of_pos hw₀ hpos₀).1 hA₀_smul)]
          with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    (‖A₀‖ ^ (1 - θ) * ‖A₁‖ ^ θ) fun v ↦ by
      change ‖(memLp_fixedSourceWeighted hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree v).toLp
        (A₀ v)‖ ≤ (‖A₀‖ ^ (1 - θ) * ‖A₁‖ ^ θ) * ‖v‖
      rw [Lp.norm_toLp]
      have hfin : ENNReal.ofReal (‖A₀‖ ^ (1 - θ) * ‖A₁‖ ^ θ) * ‖v‖ₑ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top
      have htr := ENNReal.toReal_mono hfin
        (eLpNorm_fixedSourceWeighted_le hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree v)
      have hc : 0 ≤ ‖A₀‖ ^ (1 - θ) * ‖A₁‖ ^ θ :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, toReal_eNorm] at htr

/-- `fixedSourceWeightedLpCLM` agrees `μ'`-almost everywhere with `A₀` on all of `X`
(and hence with `A₁` via `ae_eq_of_dense_continuousLinearMap_withDensity`). -/
theorem fixedSourceWeightedLpCLM_coeFn_ae {μ' : Measure α} {p₀ p₁ θ b : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    [Fact (1 ≤ ENNReal.ofReal b)]
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ : θ ∈ Icc 0 1)
    (hb : 1 / b = (1 - θ) / p₀ + θ / p₁)
    {ω₀ ω₁ : α → ℝ≥0∞} (hw₀ : AEMeasurable ω₀ μ') (hw₁ : AEMeasurable ω₁ μ')
    (hpos₀ : ∀ᵐ x ∂μ', 0 < ω₀ x ∧ ω₀ x < ⊤) (hpos₁ : ∀ᵐ x ∂μ', 0 < ω₁ x ∧ ω₁ x < ⊤)
    (A₀ : X →L[𝕜] Lp F (ENNReal.ofReal p₀) (μ'.withDensity ω₀))
    (A₁ : X →L[𝕜] Lp F (ENNReal.ofReal p₁) (μ'.withDensity ω₁))
    {S : Set X} (hS : Dense S)
    (hagree : ∀ v ∈ S, (A₀ v : α → F) =ᵐ[μ'] (A₁ v : α → F)) (v : X) :
    (fixedSourceWeightedLpCLM hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree v : α → F) =ᵐ[μ']
      (A₀ v : α → F) := by
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hb_pos : 0 < b := pos_of_one_div_eq hp₀_pos hp₁_pos hθ hb
  have hwθ := aemeasurable_prod_rpow (c₀ := b * (1 - θ) / p₀) (c₁ := b * θ / p₁) hw₀ hw₁
  have hposθ := ae_pos_lt_top_prod_rpow
    (div_nonneg (mul_nonneg hb_pos.le (sub_nonneg.2 hθ.2)) hp₀_pos.le)
    (div_nonneg (mul_nonneg hb_pos.le hθ.1) hp₁_pos.le) hpos₀ hpos₁
  exact (ae_withDensity_iff_of_pos hwθ hposθ).1
    (memLp_fixedSourceWeighted hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree v).coeFn_toLp

/-- Sharp operator norm bound `‖A_θ‖ ≤ ‖A₀‖ ^ (1 - θ) * ‖A₁‖ ^ θ` for
`fixedSourceWeightedLpCLM`. -/
theorem norm_fixedSourceWeightedLpCLM_le {μ' : Measure α} {p₀ p₁ θ b : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    [Fact (1 ≤ ENNReal.ofReal b)]
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ : θ ∈ Icc 0 1)
    (hb : 1 / b = (1 - θ) / p₀ + θ / p₁)
    {ω₀ ω₁ : α → ℝ≥0∞} (hw₀ : AEMeasurable ω₀ μ') (hw₁ : AEMeasurable ω₁ μ')
    (hpos₀ : ∀ᵐ x ∂μ', 0 < ω₀ x ∧ ω₀ x < ⊤) (hpos₁ : ∀ᵐ x ∂μ', 0 < ω₁ x ∧ ω₁ x < ⊤)
    (A₀ : X →L[𝕜] Lp F (ENNReal.ofReal p₀) (μ'.withDensity ω₀))
    (A₁ : X →L[𝕜] Lp F (ENNReal.ofReal p₁) (μ'.withDensity ω₁))
    {S : Set X} (hS : Dense S)
    (hagree : ∀ v ∈ S, (A₀ v : α → F) =ᵐ[μ'] (A₁ v : α → F)) :
    ‖fixedSourceWeightedLpCLM hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree‖ ≤
      ‖A₀‖ ^ (1 - θ) * ‖A₁‖ ^ θ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Bound `‖A_θ‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ` whenever `‖A₀‖ ≤ M₀` and `‖A₁‖ ≤ M₁`. -/
theorem norm_fixedSourceWeightedLpCLM_le_of_bounds {μ' : Measure α} {p₀ p₁ θ b M₀ M₁ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    [Fact (1 ≤ ENNReal.ofReal b)]
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ : θ ∈ Icc 0 1)
    (hb : 1 / b = (1 - θ) / p₀ + θ / p₁)
    {ω₀ ω₁ : α → ℝ≥0∞} (hw₀ : AEMeasurable ω₀ μ') (hw₁ : AEMeasurable ω₁ μ')
    (hpos₀ : ∀ᵐ x ∂μ', 0 < ω₀ x ∧ ω₀ x < ⊤) (hpos₁ : ∀ᵐ x ∂μ', 0 < ω₁ x ∧ ω₁ x < ⊤)
    (A₀ : X →L[𝕜] Lp F (ENNReal.ofReal p₀) (μ'.withDensity ω₀))
    (A₁ : X →L[𝕜] Lp F (ENNReal.ofReal p₁) (μ'.withDensity ω₁))
    {S : Set X} (hS : Dense S)
    (hagree : ∀ v ∈ S, (A₀ v : α → F) =ᵐ[μ'] (A₁ v : α → F))
    (hM₀ : ‖A₀‖ ≤ M₀) (hM₁ : ‖A₁‖ ≤ M₁) :
    ‖fixedSourceWeightedLpCLM hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree‖ ≤
      M₀ ^ (1 - θ) * M₁ ^ θ := by
  refine (norm_fixedSourceWeightedLpCLM_le hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree).trans
    ?_
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hM₀ (sub_nonneg.2 hθ.2))
    (Real.rpow_le_rpow (norm_nonneg _) hM₁ hθ.1)
    (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg ((norm_nonneg _).trans hM₀) _)

/-- Uniqueness of `fixedSourceWeightedLpCLM`: any continuous linear map into `Lp F b (ω dμ')`
agreeing `μ'`-a.e. with `A₀` on `S` equals `fixedSourceWeightedLpCLM`. -/
theorem fixedSourceWeightedLpCLM_unique {μ' : Measure α} {p₀ p₁ θ b : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    [Fact (1 ≤ ENNReal.ofReal b)]
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ : θ ∈ Icc 0 1)
    (hb : 1 / b = (1 - θ) / p₀ + θ / p₁)
    {ω₀ ω₁ : α → ℝ≥0∞} (hw₀ : AEMeasurable ω₀ μ') (hw₁ : AEMeasurable ω₁ μ')
    (hpos₀ : ∀ᵐ x ∂μ', 0 < ω₀ x ∧ ω₀ x < ⊤) (hpos₁ : ∀ᵐ x ∂μ', 0 < ω₁ x ∧ ω₁ x < ⊤)
    (A₀ : X →L[𝕜] Lp F (ENNReal.ofReal p₀) (μ'.withDensity ω₀))
    (A₁ : X →L[𝕜] Lp F (ENNReal.ofReal p₁) (μ'.withDensity ω₁))
    {S : Set X} (hS : Dense S)
    (hagree : ∀ v ∈ S, (A₀ v : α → F) =ᵐ[μ'] (A₁ v : α → F))
    (B : X →L[𝕜] Lp F (ENNReal.ofReal b)
      (μ'.withDensity (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁))))
    (hB : ∀ v ∈ S, (B v : α → F) =ᵐ[μ'] (A₀ v : α → F)) :
    B = fixedSourceWeightedLpCLM hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree := by
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hb_pos : 0 < b := pos_of_one_div_eq hp₀_pos hp₁_pos hθ hb
  have hwθ := aemeasurable_prod_rpow (c₀ := b * (1 - θ) / p₀) (c₁ := b * θ / p₁) hw₀ hw₁
  have hposθ := ae_pos_lt_top_prod_rpow
    (div_nonneg (mul_nonneg hb_pos.le (sub_nonneg.2 hθ.2)) hp₀_pos.le)
    (div_nonneg (mul_nonneg hb_pos.le hθ.1) hp₁_pos.le) hpos₀ hpos₁
  refine ContinuousLinearMap.ext fun v ↦ ?_
  refine Dense.induction hS (fun u hu ↦ Lp.ext <| (ae_withDensity_iff_of_pos hwθ hposθ).2 <|
    (hB u hu).trans (fixedSourceWeightedLpCLM_coeFn_ae hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁
      A₀ A₁ hS hagree u).symm) ?_ v
  exact isClosed_eq B.continuous
    (fixedSourceWeightedLpCLM hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree).continuous

/-- Fixed-source `L^p(Y, μ)` specialization of `fixedSourceWeightedLpCLM` with domain
`X = Lp E p μ`, interpolating continuous linear operators into weighted `L^p` spaces on
`(α, μ')`. -/
abbrev fixedSourceLpWeightedLpCLM {μ : Measure Y} {μ' : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {p₀ p₁ θ b : ℝ} [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    [Fact (1 ≤ ENNReal.ofReal b)]
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ : θ ∈ Icc 0 1)
    (hb : 1 / b = (1 - θ) / p₀ + θ / p₁)
    {ω₀ ω₁ : α → ℝ≥0∞} (hw₀ : AEMeasurable ω₀ μ') (hw₁ : AEMeasurable ω₁ μ')
    (hpos₀ : ∀ᵐ x ∂μ', 0 < ω₀ x ∧ ω₀ x < ⊤) (hpos₁ : ∀ᵐ x ∂μ', 0 < ω₁ x ∧ ω₁ x < ⊤)
    (A₀ : Lp E p μ →L[𝕜] Lp F (ENNReal.ofReal p₀) (μ'.withDensity ω₀))
    (A₁ : Lp E p μ →L[𝕜] Lp F (ENNReal.ofReal p₁) (μ'.withDensity ω₁))
    {S : Set (Lp E p μ)} (hS : Dense S)
    (hagree : ∀ f ∈ S, (A₀ f : α → F) =ᵐ[μ'] (A₁ f : α → F)) :
    Lp E p μ →L[𝕜] Lp F (ENNReal.ofReal b)
      (μ'.withDensity (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁))) :=
  fixedSourceWeightedLpCLM hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ hS hagree

end ContinuousLinearOperator

/-! ### 4. Sharpness and Nontrivial Examples -/

section Witnesses

/-- Sharpness of `M₀ ^ (1 - θ) * M₁ ^ θ`: on the nontrivial two-point Dirac measure space
`(Fin 2, Measure.dirac 0)` with constant weights `ω₀ = 1`, `ω₁ = (M₁ / M₀) ^ p₁`, and constant
function `g = M₀`, the endpoint weighted norms equal `M₀` and `M₁` while the interpolated norm
equals `M₀ ^ (1 - θ) * M₁ ^ θ` exactly. -/
theorem fixedSourceWeighted_dirac_sharp_const {p₀ p₁ θ b M₀ M₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hθ : θ ∈ Icc 0 1) (hb : 1 / b = (1 - θ) / p₀ + θ / p₁) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) :
    let μ' : Measure (Fin 2) := Measure.dirac 0
    let ω₀ : Fin 2 → ℝ≥0∞ := fun _ ↦ 1
    let ω₁ : Fin 2 → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal ((M₁ / M₀) ^ p₁)
    let g : Fin 2 → ℝ := fun _ ↦ M₀
    eLpNorm g (ENNReal.ofReal p₀) (μ'.withDensity ω₀) = ENNReal.ofReal M₀ ∧
      eLpNorm g (ENNReal.ofReal p₁) (μ'.withDensity ω₁) = ENNReal.ofReal M₁ ∧
      eLpNorm g (ENNReal.ofReal b)
        (μ'.withDensity (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁))) =
        ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) := by
  intro μ' ω₀ ω₁ g
  have hb_pos : 0 < b := pos_of_one_div_eq hp₀ hp₁ hθ hb
  have hg : AEStronglyMeasurable g μ' := measurable_const.aestronglyMeasurable
  have hw₀ : AEMeasurable ω₀ μ' := measurable_const.aemeasurable
  have hw₁ : AEMeasurable ω₁ μ' := measurable_const.aemeasurable
  have hnorm : ‖g 0‖ₑ = ENNReal.ofReal M₀ := by
    dsimp [g]; rw [Real.eNorm_eq_ofReal hM₀.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [eLpNorm_withDensity_ofReal_eq hw₀ hp₀ hg, lintegral_dirac, hnorm]
    dsimp [ω₀]
    rw [one_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]
  · rw [eLpNorm_withDensity_ofReal_eq hw₁ hp₁ hg, lintegral_dirac, hnorm]
    dsimp [ω₁]
    have hdiv : 0 < M₁ / M₀ := div_pos hM₁ hM₀
    rw [ENNReal.ofReal_rpow_of_pos hM₀, ← ENNReal.ofReal_mul (Real.rpow_nonneg hdiv.le _),
      ← Real.mul_rpow hdiv.le hM₀.le, div_mul_cancel₀ M₁ hM₀.ne',
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hM₁ p₁), ← Real.rpow_mul hM₁.le,
      mul_one_div_cancel hp₁.ne', Real.rpow_one]
  · rw [eLpNorm_withDensity_ofReal_eq (aemeasurable_prod_rpow hw₀ hw₁) hb_pos hg,
      lintegral_dirac, hnorm, ENNReal.ofReal_rpow_of_pos hM₀]
    have hdiv : 0 < M₁ / M₀ := div_pos hM₁ hM₀
    have hωθ : ω₀ 0 ^ (b * (1 - θ) / p₀) * ω₁ 0 ^ (b * θ / p₁) =
        ENNReal.ofReal ((M₁ / M₀) ^ (b * θ)) := by
      dsimp [ω₀, ω₁]
      rw [ENNReal.one_rpow, one_mul, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hdiv p₁),
        ← Real.rpow_mul hdiv.le]
      congr 2; field_simp [hp₁.ne']
    rw [hωθ, ← ENNReal.ofReal_mul (Real.rpow_nonneg hdiv.le _),
      ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hdiv _)
        (Real.rpow_pos_of_pos hM₀ _))]
    congr 1
    rw [Real.mul_rpow (Real.rpow_nonneg hdiv.le _) (Real.rpow_nonneg hM₀.le _),
      ← Real.rpow_mul hdiv.le, ← Real.rpow_mul hM₀.le,
      show b * θ * (1 / b) = θ by field_simp [hb_pos.ne'],
      mul_one_div_cancel hb_pos.ne', Real.rpow_one, Real.div_rpow hM₁.le hM₀.le θ,
      Real.rpow_sub hM₀, Real.rpow_one]
    ring

/-- Concrete nontrivial example of `fixedSourceWeightedLpCLM` on the nontrivial two-point Dirac
measure space `(Fin 2, Measure.dirac 0)` for any `1 ≤ p₀, p₁`, `θ ∈ [0, 1]`, and
`1 / b = (1 - θ) / p₀ + θ / p₁`, with constant weights `ω₀ = 1` and `ω₁ = 2 ^ p₁`. -/
theorem exists_nontrivial_fixedSourceWeightedLpCLM {p₀ p₁ θ b : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    [Fact (1 ≤ ENNReal.ofReal b)]
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ : θ ∈ Icc 0 1)
    (hb : 1 / b = (1 - θ) / p₀ + θ / p₁) :
    ∃ A : ℂ →L[ℂ] Lp ℂ (ENNReal.ofReal b)
        ((Measure.dirac (0 : Fin 2)).withDensity
          (fun _ ↦ (1 : ℝ≥0∞) ^ (b * (1 - θ) / p₀) *
            ENNReal.ofReal ((2 : ℝ) ^ p₁) ^ (b * θ / p₁))),
      A 1 ≠ 0 ∧ ‖A‖ ≤ (2 : ℝ) ^ θ := by
  let μ' : Measure (Fin 2) := Measure.dirac 0
  let ω₀ : Fin 2 → ℝ≥0∞ := fun _ ↦ 1
  let ω₁ : Fin 2 → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal (2 ^ p₁)
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hb_pos : 0 < b := pos_of_one_div_eq hp₀_pos hp₁_pos hθ hb
  have hw₀ : AEMeasurable ω₀ μ' := measurable_const.aemeasurable
  have hw₁ : AEMeasurable ω₁ μ' := measurable_const.aemeasurable
  have h2p₁ : 0 < (2 : ℝ) ^ p₁ := Real.rpow_pos_of_pos two_pos p₁
  have hpos₀ : ∀ᵐ x ∂μ', 0 < ω₀ x ∧ ω₀ x < ⊤ := ae_of_all _ fun _ ↦ ⟨by simp [ω₀], by simp [ω₀]⟩
  have hpos₁ : ∀ᵐ x ∂μ', 0 < ω₁ x ∧ ω₁ x < ⊤ :=
    ae_of_all _ fun _ ↦ ⟨ENNReal.ofReal_pos.2 h2p₁, ENNReal.ofReal_lt_top⟩
  have hmem₀ : ∀ z : ℂ, MemLp (fun _ : Fin 2 ↦ z) (ENNReal.ofReal p₀) (μ'.withDensity ω₀) :=
    fun z ↦ by
      rw [memLp_iff, eLpNorm_withDensity_ofReal_eq hw₀ hp₀_pos
        measurable_const.aestronglyMeasurable, lintegral_dirac]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp₀_pos.le)
        (ENNReal.mul_ne_top (by simp [ω₀]) (ENNReal.rpow_ne_top_of_nonneg hp₀_pos.le eNorm_ne_top))
  have hmem₁ : ∀ z : ℂ, MemLp (fun _ : Fin 2 ↦ z) (ENNReal.ofReal p₁) (μ'.withDensity ω₁) :=
    fun z ↦ by
      rw [memLp_iff, eLpNorm_withDensity_ofReal_eq hw₁ hp₁_pos
        measurable_const.aestronglyMeasurable, lintegral_dirac]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp₁_pos.le)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hp₁_pos.le eNorm_ne_top))
  let A₀ : ℂ →L[ℂ] Lp ℂ (ENNReal.ofReal p₀) (μ'.withDensity ω₀) :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ (hmem₀ z).toLp (fun _ ↦ z)
        map_add' := fun z w ↦ Lp.ext <| by
          filter_upwards [(hmem₀ (z + w)).coeFn_toLp,
            Lp.coeFn_add ((hmem₀ z).toLp _) ((hmem₀ w).toLp _),
            (hmem₀ z).coeFn_toLp, (hmem₀ w).coeFn_toLp] with _ h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4]
        map_smul' := fun c z ↦ Lp.ext <| by
          filter_upwards [(hmem₀ (c • z)).coeFn_toLp, Lp.coeFn_smul c ((hmem₀ z).toLp _),
            (hmem₀ z).coeFn_toLp] with _ h1 h2 h3
          rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3] }
      1 fun z ↦ by
        change ‖(hmem₀ z).toLp (fun _ ↦ z)‖ ≤ 1 * ‖z‖
        rw [Lp.norm_toLp, eLpNorm_withDensity_ofReal_eq hw₀ hp₀_pos
          measurable_const.aestronglyMeasurable, lintegral_dirac]
        dsimp [ω₀]
        rw [one_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp₀_pos.ne', ENNReal.rpow_one,
          toReal_eNorm, one_mul]
  let A₁ : ℂ →L[ℂ] Lp ℂ (ENNReal.ofReal p₁) (μ'.withDensity ω₁) :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ (hmem₁ z).toLp (fun _ ↦ z)
        map_add' := fun z w ↦ Lp.ext <| by
          filter_upwards [(hmem₁ (z + w)).coeFn_toLp,
            Lp.coeFn_add ((hmem₁ z).toLp _) ((hmem₁ w).toLp _),
            (hmem₁ z).coeFn_toLp, (hmem₁ w).coeFn_toLp] with _ h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4]
        map_smul' := fun c z ↦ Lp.ext <| by
          filter_upwards [(hmem₁ (c • z)).coeFn_toLp, Lp.coeFn_smul c ((hmem₁ z).toLp _),
            (hmem₁ z).coeFn_toLp] with _ h1 h2 h3
          rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3] }
      2 fun z ↦ by
        change ‖(hmem₁ z).toLp (fun _ ↦ z)‖ ≤ 2 * ‖z‖
        rw [Lp.norm_toLp, eLpNorm_withDensity_ofReal_eq hw₁ hp₁_pos
          measurable_const.aestronglyMeasurable, lintegral_dirac]
        dsimp [ω₁]
        have h2 : ENNReal.ofReal (2 ^ p₁) ^ (1 / p₁) = 2 := by
          rw [ENNReal.ofReal_rpow_of_pos h2p₁, ← Real.rpow_mul zero_le_two,
            mul_one_div_cancel hp₁_pos.ne', Real.rpow_one, ENNReal.ofReal_ofNat]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp₁_pos.le), h2, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp₁_pos.ne', ENNReal.rpow_one, ENNReal.toReal_mul,
          ENNReal.toReal_ofNat, toReal_eNorm]
  have hag : ∀ z ∈ (univ : Set ℂ), (A₀ z : Fin 2 → ℂ) =ᵐ[μ'] (A₁ z : Fin 2 → ℂ) := fun z _ ↦ by
    have h0w : ∀ᵐ x ∂μ'.withDensity ω₀, (A₀ z : Fin 2 → ℂ) x = z := (hmem₀ z).coeFn_toLp
    have h1w : ∀ᵐ x ∂μ'.withDensity ω₁, (A₁ z : Fin 2 → ℂ) x = z := (hmem₁ z).coeFn_toLp
    have h0 := (ae_withDensity_iff_of_pos hw₀ hpos₀).1 h0w
    have h1 := (ae_withDensity_iff_of_pos hw₁ hpos₁).1 h1w
    filter_upwards [h0, h1] with _ hx0 hx1 using hx0.trans hx1.symm
  let A := fixedSourceWeightedLpCLM hp₀ hp₁ hθ hb hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ dense_univ hag
  refine ⟨A, ?_, ?_⟩
  · intro hA0
    have hae := fixedSourceWeightedLpCLM_coeFn_ae hp₀ hp₁ hθ hb
      hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ dense_univ hag 1
    have h0w : ∀ᵐ x ∂μ'.withDensity ω₀, (A₀ 1 : Fin 2 → ℂ) x = 1 := (hmem₀ 1).coeFn_toLp
    have h0 := (ae_withDensity_iff_of_pos hw₀ hpos₀).1 h0w
    have hA_zero : ∀ᵐ x ∂μ', (A 1 : Fin 2 → ℂ) x = 0 := by
      rw [hA0]
      have hzw : ∀ᵐ x ∂μ'.withDensity
          (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁)),
          ((0 : Lp ℂ (ENNReal.ofReal b)
            (μ'.withDensity (fun x ↦ ω₀ x ^ (b * (1 - θ) / p₀) * ω₁ x ^ (b * θ / p₁)))) :
            Fin 2 → ℂ) x = 0 :=
        Lp.coeFn_zero _ _ _
      exact (ae_withDensity_iff_of_pos (aemeasurable_prod_rpow hw₀ hw₁)
        (ae_pos_lt_top_prod_rpow
          (div_nonneg (mul_nonneg hb_pos.le (sub_nonneg.2 hθ.2)) hp₀_pos.le)
          (div_nonneg (mul_nonneg hb_pos.le hθ.1) hp₁_pos.le) hpos₀ hpos₁)).1 hzw
    have h10 : ∀ᵐ x ∂μ', (1 : ℂ) = 0 := by
      filter_upwards [h0, hae, hA_zero] with x hx0 hxae hxz
      exact hx0.symm.trans (hxae.symm.trans hxz)
    rw [ae_dirac_iff (by simp)] at h10
    exact one_ne_zero h10
  · refine (norm_fixedSourceWeightedLpCLM_le_of_bounds hp₀ hp₁ hθ hb
      hw₀ hw₁ hpos₀ hpos₁ A₀ A₁ dense_univ hag
      (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (LinearMap.mkContinuous_norm_le _ zero_le_two _)).trans ?_
    rw [Real.one_rpow, one_mul]

end Witnesses

end MeasureTheory
