module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.EndoscopicTransferPlancherel
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.LeviStratumPlancherel
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Sauvageot–Shin–Templier Plancherel Dimension Matching

Extends `PlancherelDensity`, `LeviStratumPlancherel`, and `EndoscopicTransferPlancherel` to
quantitative Sauvageot / Shin–Templier Plancherel equidistribution and dimension matching on
anisotropic unitary quotients at principal congruence level `K(N)` and cohomological weight `wt`
(Sauvageot 1997, §7; Shin–Templier 2016, §§6–10; Finis–Lapid–Müller 2015, §§2–5; Fulton–Harris
1991, Ch. 24). Adelic trace expansions and orbital-integral decay enter as abstract hypotheses.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SauvageotPlancherel

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal Matrix

/-! ### 1. Quantitative Single-Level Sauvageot Sandwiches and Power-Saving Scale Balancing -/

section QuantitativeSandwichBalancing

variable {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [MeasurableSpace Θ]

/-- **Quantitative Single-Level Sauvageot Sandwich Error Bound**: for a sandwich `s` of `g` and
functional `I` bracketing `L` within `r_low`, `r_upp` and matching `∫ T(·) dμ` within `η_low`,
`η_upp`, `|L - ∫ g dμ| ≤ s.gap + max (η_low + r_low) (η_upp + r_upp)`. -/
theorem abs_sub_integral_le_of_admissibleSandwich
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}
    (hg : AEStronglyMeasurable g μ) (s : AdmissibleSandwich transform μ g)
    (I : 𝒜 →ₗ[ℝ] ℝ) {L r_low r_upp η_low η_upp : ℝ}
    (hlow_L : I s.lower - r_low ≤ L) (hupp_L : L ≤ I s.upper + r_upp)
    (hη_low : |I s.lower - ∫ θ, transform s.lower θ ∂μ| ≤ η_low)
    (hη_upp : |I s.upper - ∫ θ, transform s.upper θ ∂μ| ≤ η_upp) :
    |L - ∫ θ, g θ ∂μ| ≤ s.gap + max (η_low + r_low) (η_upp + r_upp) := by
  have h1 := s.integral_lower_le hg; have h2 := s.integral_le_upper hg; have h3 := s.gap_eq_sub
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp hη_low).1, le_max_left (η_low + r_low) (η_upp + r_upp)],
    by linarith [(abs_le.mp hη_upp).2, le_max_right (η_low + r_low) (η_upp + r_upp)]⟩

/-- **Quantitative Single-Level Set-Integral Sandwich Bound**: bounds `|∫_Ω w dν - ∫_Ω w dμ|` by
`s.gap + max η_low η_upp` for any spectral measure `ν` integrating `s.lower` and `s.upper`. -/
theorem abs_setIntegral_sub_le_of_admissibleSandwich
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ ν : Measure Θ} {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω)
    {w : Θ → ℝ} (hw_μ : AEStronglyMeasurable w μ) (hw_ν : AEStronglyMeasurable w ν)
    (s : AdmissibleSandwich transform μ (Ω.indicator w))
    (hlow_ν : Integrable (transform s.lower) ν) (hupp_ν : Integrable (transform s.upper) ν)
    {η_low η_upp : ℝ}
    (hη_low : |(∫ θ, transform s.lower θ ∂ν) - ∫ θ, transform s.lower θ ∂μ| ≤ η_low)
    (hη_upp : |(∫ θ, transform s.upper θ ∂ν) - ∫ θ, transform s.upper θ ∂μ| ≤ η_upp) :
    |(∫ θ in Ω, w θ ∂ν) - ∫ θ in Ω, w θ ∂μ| ≤ s.gap + max η_low η_upp := by
  have hb := setIntegral_bounds_of_admissibleSandwich hΩ_meas hw_ν s hlow_ν hupp_ν
  have h1 := s.integral_lower_le (hw_μ.indicator hΩ_meas)
  have h2 := s.integral_le_upper (hw_μ.indicator hΩ_meas)
  have h3 := s.gap_eq_sub; rw [integral_indicator hΩ_meas] at h1 h2
  rw [abs_le]; exact ⟨by linarith [hb.1, (abs_le.mp hη_low).1, le_max_left η_low η_upp],
    by linarith [hb.2, (abs_le.mp hη_upp).2, le_max_right η_low η_upp]⟩

/-- **Quantitative Single-Level Measure Sandwich Bound**:
`|ν.real Ω - μ.real Ω| ≤ s.gap + max η_low η_upp`. -/
private theorem abs_measureReal_sub_le_of_admissibleSandwich
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ ν : Measure Θ} {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω)
    (s : AdmissibleSandwich transform μ (Ω.indicator 1))
    (hlow_ν : Integrable (transform s.lower) ν) (hupp_ν : Integrable (transform s.upper) ν)
    {η_low η_upp : ℝ}
    (hη_low : |(∫ θ, transform s.lower θ ∂ν) - ∫ θ, transform s.lower θ ∂μ| ≤ η_low)
    (hη_upp : |(∫ θ, transform s.upper θ ∂ν) - ∫ θ, transform s.upper θ ∂μ| ≤ η_upp) :
    |ν.real Ω - μ.real Ω| ≤ s.gap + max η_low η_upp := by
  simpa only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one] using
    abs_setIntegral_sub_le_of_admissibleSandwich hΩ_meas (aestronglyMeasurable_const (b := (1 : ℝ)))
      (aestronglyMeasurable_const (b := (1 : ℝ))) s hlow_ν hupp_ν hη_low hη_upp

/-- Exact relative-error identity `|D / D* - 1| = |D - D*| / D*` for `0 < D*`. -/
theorem abs_div_sub_one_eq_abs_sub_div {D D_star : ℝ} (hD : 0 < D_star) :
    |D / D_star - 1| = |D - D_star| / D_star := by
  rw [show D / D_star - 1 = (D - D_star) / D_star by have := hD.ne'; field_simp, abs_div,
    abs_of_pos hD]

/-- **Quantitative Single-Level Relative Dimension-Matching Bound**: for `I` normalized by
`D_base > 0` and target `g` (`0 < ∫ g dμ`), bounds `|D / (D_base * ∫ g dμ) - 1|`. -/
theorem abs_div_sub_one_le_of_admissibleSandwich
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}
    (hg : AEStronglyMeasurable g μ) (hμg : 0 < ∫ θ, g θ ∂μ)
    (s : AdmissibleSandwich transform μ g) (I : 𝒜 →ₗ[ℝ] ℝ)
    {D D_base r_low r_upp η_low η_upp : ℝ} (hD_base : 0 < D_base)
    (hlow_D : I s.lower - r_low ≤ D) (hupp_D : D ≤ I s.upper + r_upp)
    (hη_low : |I s.lower - D_base * ∫ θ, transform s.lower θ ∂μ| ≤ η_low)
    (hη_upp : |I s.upper - D_base * ∫ θ, transform s.upper θ ∂μ| ≤ η_upp) :
    |D / (D_base * ∫ θ, g θ ∂μ) - 1| ≤
      (s.gap + max (η_low + r_low) (η_upp + r_upp) / D_base) / ∫ θ, g θ ∂μ := by
  have hne : D_base ≠ 0 := hD_base.ne'
  let Inorm : 𝒜 →ₗ[ℝ] ℝ := D_base⁻¹ • I
  have hη_norm : ∀ (f : 𝒜) (η : ℝ), |I f - D_base * ∫ θ, transform f θ ∂μ| ≤ η →
      |Inorm f - ∫ θ, transform f θ ∂μ| ≤ η / D_base := fun f η hη ↦ by
    simp only [Inorm, LinearMap.smul_apply, smul_eq_mul]
    rw [show D_base⁻¹ * I f - ∫ θ, transform f θ ∂μ =
        (I f - D_base * ∫ θ, transform f θ ∂μ) / D_base by field_simp, abs_div, abs_of_pos hD_base]
    exact div_le_div_of_nonneg_right hη hD_base.le
  have hmain := abs_sub_integral_le_of_admissibleSandwich hg s Inorm
    (L := D / D_base) (r_low := r_low / D_base) (r_upp := r_upp / D_base)
    (by simpa only [Inorm, LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_div, ← sub_div] using
      div_le_div_of_nonneg_right hlow_D hD_base.le)
    (by simpa only [Inorm, LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_div, ← add_div] using
      div_le_div_of_nonneg_right hupp_D hD_base.le)
    (hη_norm _ _ hη_low) (hη_norm _ _ hη_upp)
  rw [← add_div, ← add_div, max_div_div_right hD_base.le] at hmain
  rw [show D / (D_base * ∫ θ, g θ ∂μ) = (D / D_base) / ∫ θ, g θ ∂μ by rw [div_mul_eq_div_div],
    abs_div_sub_one_eq_abs_sub_div hμg]
  exact div_le_div_of_nonneg_right hmain hμg.le

/-- **Continuous Scale Balancing Identity**: `D = Q ^ (γ / (α + β))` balances `D ^ (-α)` and
`D ^ β * Q ^ (-γ)` into `Q ^ (-(α * γ / (α + β)))`. -/
theorem power_saving_balance_real {Q α β γ C_app C_orb : ℝ} (hQ : 0 < Q) (hα : 0 < α) (hβ : 0 < β) :
    let D : ℝ := Q ^ (γ / (α + β))
    C_app * D ^ (-α) + C_orb * D ^ β * Q ^ (-γ) = (C_app + C_orb) * Q ^ (-(α * γ / (α + β))) := by
  intro D; have hsum : α + β ≠ 0 := by linarith
  have hD1 : D ^ (-α) = Q ^ (-(α * γ / (α + β))) := by
    dsimp only [D]; rw [← Real.rpow_mul hQ.le]; congr 1; field_simp
  have hD2 : D ^ β * Q ^ (-γ) = Q ^ (-(α * γ / (α + β))) := by
    dsimp only [D]; rw [← Real.rpow_mul hQ.le, ← Real.rpow_add hQ]; congr 1; field_simp; ring
  rw [hD1, mul_assoc, hD2]; ring

/-- **Discrete Integer Scale Balancing Theorem**: for `Q ≥ 1`, `d = ⌊Q ^ (γ / (α + β))⌋₊ + 1`
yields explicit power-saving rate `Q ^ (-(α * γ / (α + β)))`. -/
theorem power_saving_balance_nat {Q α β γ C_app C_orb : ℝ} (hQ : 1 ≤ Q)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hC_app : 0 ≤ C_app) (hC_orb : 0 ≤ C_orb) :
    ∃ d : ℕ, 1 ≤ d ∧
      C_app * (d : ℝ) ^ (-α) + C_orb * (d : ℝ) ^ β * Q ^ (-γ) ≤
        (C_app + (2 : ℝ) ^ β * C_orb) * Q ^ (-(α * γ / (α + β))) := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  set D : ℝ := Q ^ (γ / (α + β))
  have h1D : 1 ≤ D := Real.one_le_rpow hQ (div_nonneg hγ (by linarith))
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one h1D
  refine ⟨⌊D⌋₊ + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  have hd_ge : D ≤ ((⌊D⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one D).le
  have hd_le : ((⌊D⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * D := by push_cast; linarith [Nat.floor_le hD_pos.le]
  have hd_pos : (0 : ℝ) < ((⌊D⌋₊ + 1 : ℕ) : ℝ) := lt_of_lt_of_le hD_pos hd_ge
  have ht1 : ((⌊D⌋₊ + 1 : ℕ) : ℝ) ^ (-α) ≤ D ^ (-α) := by
    rw [Real.rpow_neg hd_pos.le, Real.rpow_neg hD_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hD_pos α) (Real.rpow_le_rpow hD_pos.le hd_ge hα.le)
  have ht2 : ((⌊D⌋₊ + 1 : ℕ) : ℝ) ^ β ≤ (2 : ℝ) ^ β * D ^ β :=
    (Real.rpow_le_rpow hd_pos.le hd_le hβ.le).trans_eq (Real.mul_rpow (by norm_num) hD_pos.le)
  linarith [power_saving_balance_real (C_app := C_app) (C_orb := (2 : ℝ) ^ β * C_orb)
    hQ_pos hα hβ (γ := γ), mul_le_mul_of_nonneg_left ht1 hC_app,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 hC_orb)
      (Real.rpow_nonneg hQ_pos.le (-γ))]

/-- **Two-Parameter Discrete Scale Balancing Theorem**: balances `C_app * d ^ (-α)` against
`C_orb * d ^ β * Q₁ ^ (-γ₁) * Q₂ ^ (-γ₂)` for `Q₁, Q₂ ≥ 1`. -/
theorem power_saving_balance_two_param_nat {Q₁ Q₂ α β γ₁ γ₂ C_app C_orb : ℝ}
    (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hα : 0 < α) (hβ : 0 < β)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hC_app : 0 ≤ C_app) (hC_orb : 0 ≤ C_orb) :
    ∃ d : ℕ, 1 ≤ d ∧
      C_app * (d : ℝ) ^ (-α) + C_orb * (d : ℝ) ^ β * Q₁ ^ (-γ₁) * Q₂ ^ (-γ₂) ≤
        (C_app + (2 : ℝ) ^ β * C_orb) *
          Q₁ ^ (-(α * γ₁ / (α + β))) * Q₂ ^ (-(α * γ₂ / (α + β))) := by
  have hQ₁p : 0 < Q₁ := lt_of_lt_of_le zero_lt_one hQ₁
  have hQ₂p : 0 < Q₂ := lt_of_lt_of_le zero_lt_one hQ₂
  set Q : ℝ := Q₁ ^ γ₁ * Q₂ ^ γ₂
  obtain ⟨d, hd, hle⟩ := power_saving_balance_nat (Q := Q)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hQ₁ hγ₁) (Real.one_le_rpow hQ₂ hγ₂))
    hα hβ (γ := 1) zero_le_one hC_app hC_orb
  have hsp : ∀ r : ℝ, Q ^ r = Q₁ ^ (γ₁ * r) * Q₂ ^ (γ₂ * r) := fun r ↦ by
    dsimp only [Q]; rw [Real.mul_rpow (Real.rpow_nonneg hQ₁p.le _) (Real.rpow_nonneg hQ₂p.le _),
      ← Real.rpow_mul hQ₁p.le, ← Real.rpow_mul hQ₂p.le]
  rw [hsp (-1), hsp (-(α * 1 / (α + β))), mul_neg_one, mul_neg_one,
    show γ₁ * -(α * 1 / (α + β)) = -(α * γ₁ / (α + β)) by ring,
    show γ₂ * -(α * 1 / (α + β)) = -(α * γ₂ / (α + β)) by ring] at hle
  exact ⟨d, hd, by linarith⟩

/-- **Quantitative Sauvageot Two-Parameter Power-Saving Theorem**: joint `(Q₁, Q₂)` power-saving
equidistribution from degree-`d` sandwiches and polynomial-in-`d` orbital remainders. -/
theorem quantitative_sauvageot_two_param_power_saving
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}
    (hg : AEStronglyMeasurable g μ) (I : 𝒜 →ₗ[ℝ] ℝ)
    {L Q₁ Q₂ C_app C_orb α β γ₁ γ₂ : ℝ} (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂)
    (hC_app : 0 ≤ C_app) (hC_orb : 0 ≤ C_orb) (hα : 0 < α) (hβ : 0 < β)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hsandwich : ∀ d : ℕ, 1 ≤ d →
      ∃ s : AdmissibleSandwich transform μ g,
        s.gap ≤ C_app * (d : ℝ) ^ (-α) ∧ I s.lower ≤ L ∧ L ≤ I s.upper ∧
        |I s.lower - ∫ θ, transform s.lower θ ∂μ| ≤
          C_orb * (d : ℝ) ^ β * Q₁ ^ (-γ₁) * Q₂ ^ (-γ₂) ∧
        |I s.upper - ∫ θ, transform s.upper θ ∂μ| ≤
          C_orb * (d : ℝ) ^ β * Q₁ ^ (-γ₁) * Q₂ ^ (-γ₂)) :
    |L - ∫ θ, g θ ∂μ| ≤
      (C_app + (2 : ℝ) ^ β * C_orb) * Q₁ ^ (-(α * γ₁ / (α + β))) * Q₂ ^ (-(α * γ₂ / (α + β))) := by
  obtain ⟨d, hd, hbal⟩ := power_saving_balance_two_param_nat hQ₁ hQ₂ hα hβ hγ₁ hγ₂ hC_app hC_orb
  obtain ⟨s, hgap, hlow_L, hupp_L, hη_low, hη_upp⟩ := hsandwich d hd
  have hsingle := abs_sub_integral_le_of_admissibleSandwich hg s I (L := L)
    (r_low := 0) (r_upp := 0) (by linarith) (by linarith) hη_low hη_upp
  simp only [add_zero, max_self] at hsingle; linarith

end QuantitativeSandwichBalancing

/-! ### 2. Quantitative Levi-Stratum and Endoscopic Pullback Remainder Bounds -/

section LeviQuantitative

variable {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [MeasurableSpace Θ]

/-- **Quantitative Single-Stratum Plancherel Error Bound**: projecting `s` on `Measure.sum μ_fam`
to stratum `i` via `s.toStratum i` bounds `|ν_i.real Ω - (μ_fam i).real Ω|`. -/
theorem abs_measureReal_sub_stratum_le {ι : Type*}
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_fam : ι → Measure Θ} {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω)
    (s : AdmissibleSandwich transform (Measure.sum μ_fam) (Ω.indicator 1))
    (i : ι) {ν_i : Measure Θ}
    (hlow_ν : Integrable (transform s.lower) ν_i) (hupp_ν : Integrable (transform s.upper) ν_i)
    {η_low η_upp : ℝ}
    (hη_low : |(∫ θ, transform s.lower θ ∂ν_i) - ∫ θ, transform s.lower θ ∂(μ_fam i)| ≤ η_low)
    (hη_upp : |(∫ θ, transform s.upper θ ∂ν_i) - ∫ θ, transform s.upper θ ∂(μ_fam i)| ≤ η_upp) :
    |ν_i.real Ω - (μ_fam i).real Ω| ≤ s.gap + max η_low η_upp := by
  linarith [abs_measureReal_sub_le_of_admissibleSandwich hΩ_meas (s.toStratum i)
    hlow_ν hupp_ν hη_low hη_upp, s.gap_toStratum_le i]

/-- **Simultaneous Multi-Stratum Total Error Bound**: a single sandwich `s` on `Measure.sum μ_fam`
controls `∑ i ∈ F, |(ν_fam i).real Ω - (μ_fam i).real Ω|` with total gap `≤ s.gap`. -/
theorem sum_abs_measureReal_sub_stratum_le {ι : Type*}
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_fam : ι → Measure Θ} {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω)
    (s : AdmissibleSandwich transform (Measure.sum μ_fam) (Ω.indicator 1))
    (F : Finset ι) {ν_fam : ι → Measure Θ} {η_low η_upp : ι → ℝ}
    (hlow_ν : ∀ i ∈ F, Integrable (transform s.lower) (ν_fam i))
    (hupp_ν : ∀ i ∈ F, Integrable (transform s.upper) (ν_fam i))
    (hη_low : ∀ i ∈ F,
      |(∫ θ, transform s.lower θ ∂(ν_fam i)) - ∫ θ, transform s.lower θ ∂(μ_fam i)| ≤ η_low i)
    (hη_upp : ∀ i ∈ F,
      |(∫ θ, transform s.upper θ ∂(ν_fam i)) - ∫ θ, transform s.upper θ ∂(μ_fam i)| ≤ η_upp i) :
    ∑ i ∈ F, |(ν_fam i).real Ω - (μ_fam i).real Ω| ≤ s.gap + ∑ i ∈ F, max (η_low i) (η_upp i) := by
  have hsum : ∑ i ∈ F, |(ν_fam i).real Ω - (μ_fam i).real Ω| ≤
      ∑ i ∈ F, ((s.toStratum i).gap + max (η_low i) (η_upp i)) :=
    Finset.sum_le_sum fun i hi ↦ abs_measureReal_sub_le_of_admissibleSandwich hΩ_meas
      (s.toStratum i) (hlow_ν i hi) (hupp_ν i hi) (hη_low i hi) (hη_upp i hi)
  rw [Finset.sum_add_distrib] at hsum; linarith [s.sum_gap_toStratum_le F]

/-- **Quantitative Discrete-Packet Spectral Isolation Bound**: on
`discretePacketMeasure F mult formalDeg + μ_cont` with `Ω ⊇ F` and `μ_cont Ω = 0`, bounds
`|(∫_Ω w dν) - ∑_{π ∈ F} m(π) d(π) w(π)|`. -/
theorem abs_setIntegral_sub_discretePacket_le [TopologicalSpace Θ] [BorelSpace Θ]
    [MeasurableSingletonClass Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)}
    {F : Finset Θ} {mult : Θ → ℕ} {formalDeg : Θ → ℝ≥0} {μ_cont ν : Measure Θ}
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hF_sub : ∀ π ∈ F, π ∈ Ω)
    (hcont_null : μ_cont Ω = 0) {w : Θ → ℝ} (hw : Continuous w)
    (s : AdmissibleSandwich transform (discretePacketMeasure F mult formalDeg + μ_cont)
      (Ω.indicator w))
    (hlow_ν : Integrable (transform s.lower) ν) (hupp_ν : Integrable (transform s.upper) ν)
    {η_low η_upp : ℝ}
    (hη_low : |(∫ θ, transform s.lower θ ∂ν) -
      ∫ θ, transform s.lower θ ∂(discretePacketMeasure F mult formalDeg + μ_cont)| ≤ η_low)
    (hη_upp : |(∫ θ, transform s.upper θ ∂ν) -
      ∫ θ, transform s.upper θ ∂(discretePacketMeasure F mult formalDeg + μ_cont)| ≤ η_upp) :
    |(∫ θ in Ω, w θ ∂ν) - ∑ π ∈ F, (mult π : ℝ) * (formalDeg π : ℝ) * w π| ≤
      s.gap + max η_low η_upp := by
  classical
  have hmain := abs_setIntegral_sub_le_of_admissibleSandwich hΩ_meas
    hw.aestronglyMeasurable hw.aestronglyMeasurable s hlow_ν hupp_ν hη_low hη_upp
  rw [setIntegral_add_discretePacketMeasure_of_null F mult formalDeg μ_cont hΩ_meas hcont_null w,
    Finset.filter_true_of_mem hF_sub] at hmain
  exact hmain

/-- **Quantitative Single-Atom Multiplicity Extraction Bound**: recovers `m(π₀)` from
`(d(π₀))⁻¹ * ν.real {π₀}` within `(d(π₀))⁻¹ * (s.gap + max η_low η_upp)`. -/
theorem abs_div_formalDeg_sub_mult_le [MeasurableSingletonClass Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)}
    {F : Finset Θ} {mult : Θ → ℕ} {formalDeg : Θ → ℝ≥0} {μ_cont ν : Measure Θ}
    {π₀ : Θ} (hπ₀ : π₀ ∈ F) (hd_pos : 0 < (formalDeg π₀ : ℝ))
    (hcont_null : μ_cont ({π₀} : Set Θ) = 0)
    (s : AdmissibleSandwich transform (discretePacketMeasure F mult formalDeg + μ_cont)
      (({π₀} : Set Θ).indicator 1))
    (hlow_ν : Integrable (transform s.lower) ν) (hupp_ν : Integrable (transform s.upper) ν)
    {η_low η_upp : ℝ}
    (hη_low : |(∫ θ, transform s.lower θ ∂ν) -
      ∫ θ, transform s.lower θ ∂(discretePacketMeasure F mult formalDeg + μ_cont)| ≤ η_low)
    (hη_upp : |(∫ θ, transform s.upper θ ∂ν) -
      ∫ θ, transform s.upper θ ∂(discretePacketMeasure F mult formalDeg + μ_cont)| ≤ η_upp) :
    |(formalDeg π₀ : ℝ)⁻¹ * ν.real ({π₀} : Set Θ) - (mult π₀ : ℝ)| ≤
      (formalDeg π₀ : ℝ)⁻¹ * (s.gap + max η_low η_upp) := by
  classical
  have hmeas : MeasurableSet ({π₀} : Set Θ) := measurableSet_singleton π₀
  have hmain := abs_measureReal_sub_le_of_admissibleSandwich hmeas s hlow_ν hupp_ν hη_low hη_upp
  have h1 := setIntegral_add_discretePacketMeasure_of_null F mult formalDeg μ_cont hmeas
    hcont_null (fun _ ↦ (1 : ℝ))
  have hfilt : F.filter (fun π ↦ π ∈ ({π₀} : Set Θ)) = {π₀} := by
    ext x; simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hπ₀, h⟩⟩
  rw [hfilt, Finset.sum_singleton, mul_one, setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [h1] at hmain
  rw [show (formalDeg π₀ : ℝ)⁻¹ * ν.real ({π₀} : Set Θ) - (mult π₀ : ℝ) =
      (formalDeg π₀ : ℝ)⁻¹ * (ν.real ({π₀} : Set Θ) - (mult π₀ : ℝ) * (formalDeg π₀ : ℝ)) by
    have := hd_pos.ne'; field_simp, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
  exact mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hd_pos.le)

end LeviQuantitative

section EndoscopicQuantitative

variable {𝒜_G 𝒜_H Θ_G Θ_H : Type*} [AddCommGroup 𝒜_G] [Module ℝ 𝒜_G]
  [AddCommGroup 𝒜_H] [Module ℝ 𝒜_H] [TopologicalSpace Θ_G] [MeasurableSpace Θ_G] [BorelSpace Θ_G]
  [TopologicalSpace Θ_H] [MeasurableSpace Θ_H] [OpensMeasurableSpace Θ_H]
  {transform_G : 𝒜_G →ₗ[ℝ] (Θ_G → ℝ)} {transform_H : 𝒜_H →ₗ[ℝ] (Θ_H → ℝ)}

/-- **Quantitative Endoscopic Pullback Sandwich Error Bound**: under weighted pushforward
domination `(E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G`, bounds the
preimage integral discrepancy on `Θ_H` by `C * s.gap + max η_low η_upp`. -/
theorem abs_endoscopic_pullback_sub_le
    (E : EndoscopicSpectralTransfer transform_G transform_H)
    {μ_G : Measure Θ_G} {μ_H ν_H : Measure Θ_H} {C : ℝ} (hC : 0 ≤ C)
    (hdom : (E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G)
    {Ω : Set Θ_G} (hΩ_meas : MeasurableSet Ω) {w : Θ_G → ℝ} (hw : Continuous w)
    (s : AdmissibleSandwich transform_G μ_G (Ω.indicator w))
    (hlow_ν : Integrable (transform_H (E.transferTest s.lower)) ν_H)
    (hupp_ν : Integrable (transform_H (E.transferTest s.upper)) ν_H)
    {η_low η_upp : ℝ}
    (hη_low : |(∫ θ_H, transform_H (E.transferTest s.lower) θ_H ∂ν_H) -
      ∫ θ_H, transform_H (E.transferTest s.lower) θ_H ∂μ_H| ≤ η_low)
    (hη_upp : |(∫ θ_H, transform_H (E.transferTest s.upper) θ_H ∂ν_H) -
      ∫ θ_H, transform_H (E.transferTest s.upper) θ_H ∂μ_H| ≤ η_upp) :
    |(∫ θ_H in E.spectralMap ⁻¹' Ω, (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H) ∂ν_H) -
      (∫ θ_H in E.spectralMap ⁻¹' Ω, (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H) ∂μ_H)| ≤
      C * s.gap + max η_low η_upp := by
  have hpb := E.pullbackTarget_indicator Ω w
  let sH := E.pullbackSandwich hdom s
  have hcont : Continuous (fun θ_H : Θ_H ↦ (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H)) :=
    (NNReal.continuous_coe.comp E.continuous_transferWeight).mul (hw.comp E.continuous_spectralMap)
  let sH' : AdmissibleSandwich transform_H μ_H ((E.spectralMap ⁻¹' Ω).indicator
      (fun θ_H : Θ_H ↦ (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H))) :=
    ⟨sH.lower, sH.upper, fun θ ↦ hpb ▸ sH.lower_le θ, fun θ ↦ hpb ▸ sH.le_upper θ,
      sH.integrable_lower, sH.integrable_upper⟩
  have hmain := abs_setIntegral_sub_le_of_admissibleSandwich
    (E.continuous_spectralMap.measurable hΩ_meas) hcont.aestronglyMeasurable
    hcont.aestronglyMeasurable sH' hlow_ν hupp_ν hη_low hη_upp
  have hgap : sH'.gap = sH.gap := by simp only [AdmissibleSandwich.gap_eq_sub]; rfl
  linarith [E.gap_pullbackSandwich_le hC hdom s]

/-- **Quantitative Power-Saving Endoscopic Pullback Equidistribution**: two-scale power saving
on `(Θ_H, μ_H)` pulled back from degree-`d` sandwiches on `(Θ_G, μ_G)`. -/
theorem quantitative_endoscopic_power_saving
    (E : EndoscopicSpectralTransfer transform_G transform_H)
    {μ_G : Measure Θ_G} {μ_H ν_H : Measure Θ_H} {C : ℝ} (hC : 0 ≤ C)
    (hdom : (E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G)
    {Ω : Set Θ_G} (hΩ_meas : MeasurableSet Ω) {w : Θ_G → ℝ} (hw : Continuous w)
    {Q₁ Q₂ C_app C_orb α β γ₁ γ₂ : ℝ} (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂)
    (hC_app : 0 ≤ C_app) (hC_orb : 0 ≤ C_orb) (hα : 0 < α) (hβ : 0 < β)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hsandwich : ∀ d : ℕ, 1 ≤ d →
      ∃ s : AdmissibleSandwich transform_G μ_G (Ω.indicator w),
        s.gap ≤ C_app * (d : ℝ) ^ (-α) ∧
        Integrable (transform_H (E.transferTest s.lower)) ν_H ∧
        Integrable (transform_H (E.transferTest s.upper)) ν_H ∧
        |(∫ θ_H, transform_H (E.transferTest s.lower) θ_H ∂ν_H) -
          ∫ θ_H, transform_H (E.transferTest s.lower) θ_H ∂μ_H| ≤
          C_orb * (d : ℝ) ^ β * Q₁ ^ (-γ₁) * Q₂ ^ (-γ₂) ∧
        |(∫ θ_H, transform_H (E.transferTest s.upper) θ_H ∂ν_H) -
          ∫ θ_H, transform_H (E.transferTest s.upper) θ_H ∂μ_H| ≤
          C_orb * (d : ℝ) ^ β * Q₁ ^ (-γ₁) * Q₂ ^ (-γ₂)) :
    |(∫ θ_H in E.spectralMap ⁻¹' Ω, (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H) ∂ν_H) -
      (∫ θ_H in E.spectralMap ⁻¹' Ω, (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H) ∂μ_H)| ≤
      (C * C_app + (2 : ℝ) ^ β * C_orb) *
        Q₁ ^ (-(α * γ₁ / (α + β))) * Q₂ ^ (-(α * γ₂ / (α + β))) := by
  obtain ⟨d, hd, hbal⟩ := power_saving_balance_two_param_nat hQ₁ hQ₂ hα hβ hγ₁ hγ₂
    (mul_nonneg hC hC_app) hC_orb
  obtain ⟨s, hgap, hlow_ν, hupp_ν, hη_low, hη_upp⟩ := hsandwich d hd
  have hpb := abs_endoscopic_pullback_sub_le E hC hdom hΩ_meas hw s hlow_ν hupp_ν hη_low hη_upp
  rw [max_self] at hpb
  linarith [show C * s.gap ≤ (C * C_app) * (d : ℝ) ^ (-α) by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hgap hC]

end EndoscopicQuantitative

/-- **Finite-Level Quantitative Stable-Minus-Endoscopic Positivity**: explicit finite-level margin
and strict positivity for `ν_G.real Ω - c * ν_H.real (ξ ⁻¹' Ω)`. -/
theorem quantitative_stable_sub_endoscopic_pos {Θ_H Θ_G : Type*}
    [MeasurableSpace Θ_H] [MeasurableSpace Θ_G]
    {μ_H ν_H : Measure Θ_H} {μ_G ν_G : Measure Θ_G} {ξ : Θ_H → Θ_G} (hξ : Measurable ξ)
    {Ω : Set Θ_G} (hΩ_meas : MeasurableSet Ω) {c ε_G ε_H : ℝ} (hc : 0 ≤ c)
    (hε_G : |ν_G.real Ω - μ_G.real Ω| ≤ ε_G)
    (hε_H : |ν_H.real (ξ ⁻¹' Ω) - μ_H.real (ξ ⁻¹' Ω)| ≤ ε_H)
    (hstrict : ε_G + c * ε_H < μ_G.real Ω - c * (μ_H.map ξ).real Ω) :
    (μ_G.real Ω - c * (μ_H.map ξ).real Ω) - (ε_G + c * ε_H) ≤
      ν_G.real Ω - c * ν_H.real (ξ ⁻¹' Ω) ∧ 0 < ν_G.real Ω - c * ν_H.real (ξ ⁻¹' Ω) := by
  have hmap : (μ_H.map ξ).real Ω = μ_H.real (ξ ⁻¹' Ω) := by
    rw [Measure.real, Measure.real, Measure.map_apply hξ hΩ_meas]
  have hcH : c * ν_H.real (ξ ⁻¹' Ω) ≤ c * (μ_H.real (ξ ⁻¹' Ω) + ε_H) :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hε_H).2]) hc
  rw [hmap] at hstrict ⊢; exact ⟨by linarith [(abs_le.mp hε_G).1], by linarith [(abs_le.mp hε_G).1]⟩

/-! ### 3. Cohomological Highest Weights and the Weyl Dimension Formula for `U(n)` -/

section UnitaryWeylDimension

/-- The finite set of positive root pairs `{(i, j) : Fin n × Fin n | i < j}` of `U(n)`. -/
@[expose] def posRootPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2

/-- The finite set of simple root pairs `{(i, j) : Fin n × Fin n | i.1 + 1 = j.1}` of `U(n)`. -/
@[expose] def simpleRootPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (posRootPairs n).filter fun p : Fin n × Fin n ↦ p.1.1 + 1 = p.2.1

/-- Membership in `posRootPairs n`. -/
@[simp] theorem mem_posRootPairs {n : ℕ} {p : Fin n × Fin n} : p ∈ posRootPairs n ↔ p.1 < p.2 := by
  simp only [posRootPairs, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in `simpleRootPairs n`. -/
@[simp] theorem mem_simpleRootPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ simpleRootPairs n ↔ p.1.1 + 1 = p.2.1 := by
  simp only [simpleRootPairs, mem_posRootPairs, Finset.mem_filter, Fin.lt_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-- Cardinality of positive roots of `U(n)`: `|(posRootPairs n)| = n.choose 2`. -/
theorem card_posRootPairs (n : ℕ) : (posRootPairs n).card = n.choose 2 := by
  have hsum : (posRootPairs n).card =
      ∑ j : Fin n, (Finset.univ.filter (fun i : Fin n ↦ i < j)).card := by
    rw [posRootPairs, Finset.card_filter, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.card_filter _ _).symm
  have hfiber : ∀ j : Fin n, (Finset.univ.filter (fun i : Fin n ↦ i < j)).card = j.1 := fun j ↦ by
    rw [← Fintype.card_fin j.1, ← Finset.card_univ]
    refine Finset.card_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin j.1))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := j.1)) h))
      fun k _ ↦ ⟨⟨k.1, lt_trans k.2 j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
  have hnat : ∀ m : ℕ, ∑ j : Fin m, j.1 = m.choose 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [Fin.val_castSucc]; rw [ih]; ring
  rw [hsum, Finset.sum_congr rfl fun j _ ↦ hfiber j, hnat]

/-- **Weyl Dimension Formula for `U(n)`**:
`unitaryWeylDim wt = ∏_{0 ≤ i < j < n} ((wt i - wt j) + (j - i)) / (j - i)`. -/
@[expose] noncomputable def unitaryWeylDim {n : ℕ} (wt : Fin n → ℤ) : ℝ :=
  ∏ p ∈ posRootPairs n,
    (((wt p.1 - wt p.2 : ℤ) : ℝ) + (((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ))) /
      (((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ))

/-- **Minimal Simple-Root Regularity Parameter** `m(wt)` of `wt : Fin n → ℤ`. -/
@[expose] def unitaryMinRootGap {n : ℕ} (wt : Fin n → ℤ) : ℕ :=
  if h : (simpleRootPairs n).Nonempty then
    (simpleRootPairs n).inf' h fun p ↦ (wt p.1 - wt p.2 + 1).toNat
  else 1

/-- Constant weights have Weyl dimension `1`. -/
@[simp] theorem unitaryWeylDim_const (n : ℕ) (c : ℤ) : unitaryWeylDim (fun _ : Fin n ↦ c) = 1 := by
  refine Finset.prod_eq_one fun p hp ↦ ?_
  have hlt : ((p.1 : ℕ) : ℝ) < ((p.2 : ℕ) : ℝ) := Nat.cast_lt.mpr (mem_posRootPairs.mp hp)
  have hne : ((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ) ≠ 0 := by linarith
  simp only [sub_self, Int.cast_zero, zero_add, div_self hne]

/-- Twisting by a determinant power `wt ↦ wt + c` leaves `unitaryWeylDim` invariant. -/
theorem unitaryWeylDim_add_const {n : ℕ} (wt : Fin n → ℤ) (c : ℤ) :
    unitaryWeylDim (fun i ↦ wt i + c) = unitaryWeylDim wt :=
  Finset.prod_congr rfl fun p _ ↦ by rw [show (wt p.1 + c) - (wt p.2 + c) = wt p.1 - wt p.2 by ring]

/-- For every dominant weight `Antitone wt`, `1 ≤ unitaryMinRootGap wt`. -/
theorem unitaryMinRootGap_pos {n : ℕ} {wt : Fin n → ℤ} (hwt : Antitone wt) :
    1 ≤ unitaryMinRootGap wt := by
  unfold unitaryMinRootGap
  split_ifs with h
  · rw [Finset.le_inf'_iff]; intro p hp
    have := mem_simpleRootPairs.mp hp
    have := hwt (Fin.le_def.mpr (by omega : p.1.1 ≤ p.2.1)); omega
  · exact le_rfl

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private theorem root_gap_telescoping {n : ℕ} {wt : Fin n → ℤ} (hwt : Antitone wt)
    {i j : Fin n} (hij : i < j) :
    (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) * (unitaryMinRootGap wt : ℤ) ≤
      (wt i - wt j) + (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) := by
  have hstep : ∀ k (hk : k + 1 < n),
      (unitaryMinRootGap wt : ℤ) ≤ wt ⟨k, Nat.lt_of_succ_lt hk⟩ - wt ⟨k + 1, hk⟩ + 1 := by
    intro k hk
    let p : Fin n × Fin n := (⟨k, Nat.lt_of_succ_lt hk⟩, ⟨k + 1, hk⟩)
    have hp : p ∈ simpleRootPairs n := mem_simpleRootPairs.mpr rfl
    have hle : unitaryMinRootGap wt ≤ (wt p.1 - wt p.2 + 1).toNat := by
      unfold unitaryMinRootGap; rw [dite_eq_left ⟨p, hp⟩]; exact Finset.inf'_le _ hp
    have hge : wt p.2 ≤ wt p.1 := hwt (Fin.le_def.mpr (Nat.le_succ k))
    have hcast : (unitaryMinRootGap wt : ℤ) ≤ ((wt p.1 - wt p.2 + 1).toNat : ℤ) :=
      Int.ofNat_le.mpr hle
    rwa [Int.toNat_of_nonneg (by omega)] at hcast
  suffices h : ∀ (b : ℕ) (hb : b < n), i.1 ≤ b →
      ((b : ℤ) - (i.1 : ℤ)) * (unitaryMinRootGap wt : ℤ) ≤
        (wt i - wt ⟨b, hb⟩) + ((b : ℤ) - (i.1 : ℤ)) from h j.1 j.2 hij.le
  intro b hb hle
  induction b, hle using Nat.le_induction with
  | base => simp
  | succ k _ ih => have := ih (Nat.lt_of_succ_lt hb); have := hstep k hb; push_cast; linarith

/-- **Sharp Weyl Dimension Growth Bound** (Shin–Templier 2016, §6): for every dominant weight
`Antitone wt` of `U(n)`, `(unitaryMinRootGap wt : ℝ) ^ (n.choose 2) ≤ unitaryWeylDim wt`. -/
theorem pow_choose_two_le_unitaryWeylDim {n : ℕ} {wt : Fin n → ℤ} (hwt : Antitone wt) :
    (unitaryMinRootGap wt : ℝ) ^ (n.choose 2) ≤ unitaryWeylDim wt := by
  rw [← card_posRootPairs n, ← Finset.prod_const]; unfold unitaryWeylDim
  refine prod_le_prod_nonneg _ (fun _ _ ↦ Nat.cast_nonneg _) fun p hp ↦ ?_
  have hlt : p.1 < p.2 := mem_posRootPairs.mp hp
  rw [le_div_iff₀ (by have : ((p.1 : ℕ) : ℝ) < ((p.2 : ℕ) : ℝ) := Nat.cast_lt.mpr hlt; linarith)]
  have hreal : ((((p.2 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ)) * (unitaryMinRootGap wt : ℤ) : ℝ) ≤
      ((wt p.1 - wt p.2) + (((p.2 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ)) : ℝ) := by
    exact_mod_cast root_gap_telescoping hwt hlt
  push_cast at hreal ⊢; linarith

/-- Every dominant cohomological weight of `U(n)` satisfies `1 ≤ unitaryWeylDim wt`. -/
theorem one_le_unitaryWeylDim {n : ℕ} {wt : Fin n → ℤ} (hwt : Antitone wt) :
    1 ≤ unitaryWeylDim wt :=
  (one_le_pow₀ (by exact_mod_cast unitaryMinRootGap_pos hwt)).trans
    (pow_choose_two_le_unitaryWeylDim hwt)

/-- Strict positivity `0 < unitaryWeylDim wt` for every dominant weight `Antitone wt`. -/
theorem unitaryWeylDim_pos {n : ℕ} {wt : Fin n → ℤ} (hwt : Antitone wt) : 0 < unitaryWeylDim wt :=
  lt_of_lt_of_le zero_lt_one (one_le_unitaryWeylDim hwt)

/-- **Sharpness on `ρ`-Multiple Weights**: for `wt i = (M - 1) * (n - 1 - i)` (`1 ≤ M`),
`unitaryWeylDim wt = (M : ℝ) ^ (n.choose 2)` and `unitaryMinRootGap wt = M` (`2 ≤ n`). -/
theorem unitaryWeylDim_rho_multiple (n M : ℕ) (hM : 1 ≤ M) :
    let wt : Fin n → ℤ := fun i ↦ ((M : ℤ) - 1) * ((n : ℤ) - 1 - (i.1 : ℤ))
    Antitone wt ∧ unitaryWeylDim wt = (M : ℝ) ^ (n.choose 2) ∧
      (2 ≤ n → unitaryMinRootGap wt = M) := by
  intro wt
  have hanti : Antitone wt := fun i j hij ↦ by
    dsimp only [wt]; have hM' : (0 : ℤ) ≤ (M : ℤ) - 1 := by omega
    have hij' : ((i : ℕ) : ℤ) ≤ ((j : ℕ) : ℤ) := Int.ofNat_le.mpr hij; nlinarith
  refine ⟨hanti, ?_, ?_⟩
  · rw [← card_posRootPairs n, ← Finset.prod_const]
    unfold unitaryWeylDim
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hlt : ((p.1 : ℕ) : ℝ) < ((p.2 : ℕ) : ℝ) := Nat.cast_lt.mpr (mem_posRootPairs.mp hp)
    have hne : ((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ) ≠ 0 := by linarith
    dsimp only [wt]; push_cast; rw [div_eq_iff hne]; ring
  · intro hn
    have hp0 : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin n × Fin n) ∈ simpleRootPairs n :=
      mem_simpleRootPairs.mpr rfl
    have hval : ∀ p ∈ simpleRootPairs n, (wt p.1 - wt p.2 + 1).toNat = M := fun p hp ↦ by
      have hcast : ((p.2 : ℕ) : ℤ) = ((p.1 : ℕ) : ℤ) + 1 := by
        have := mem_simpleRootPairs.mp hp; omega
      rw [show wt p.1 - wt p.2 + 1 = (M : ℤ) by dsimp only [wt]; rw [hcast]; ring,
        Int.toNat_natCast]
    have hne : (simpleRootPairs n).Nonempty := ⟨_, hp0⟩
    unfold unitaryMinRootGap; rw [dite_eq_left hne]
    exact le_antisymm ((Finset.inf'_le _ hp0).trans_eq (hval _ hp0))
      (by rw [Finset.le_inf'_iff]; exact fun p hp ↦ (hval p hp).ge)

/-- Explicit Weyl dimension formula for `U(2)`: `dim(V_(a, b)) = (a - b) + 1`. -/
theorem unitaryWeylDim_rank_two (a b : ℤ) : unitaryWeylDim ![a, b] = ((a - b : ℤ) : ℝ) + 1 := by
  unfold unitaryWeylDim; rw [show posRootPairs 2 = {(0, 1)} by decide, Finset.prod_singleton]
  norm_num

/-- Explicit Weyl dimension for `U(3)`: `(a - b + 1) * (b - c + 1) * (a - c + 2) / 2`. -/
theorem unitaryWeylDim_rank_three (a b c : ℤ) :
    unitaryWeylDim ![a, b, c] =
      (((a - b : ℤ) : ℝ) + 1) * (((b - c : ℤ) : ℝ) + 1) * (((a - c : ℤ) : ℝ) + 2) / 2 := by
  unfold unitaryWeylDim; rw [show posRootPairs 3 = {(0, 1), (0, 2), (1, 2)} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

end UnitaryWeylDimension

/-! ### 4. Principal Congruence Unitary Subgroups and Quantitative Dimension Matching -/

section PrincipalCongruenceSubgroup

variable (n : ℕ) {R S : Type*} [CommRing R] [StarRing R] [CommRing S]

/-- **Canonical Congruence Reduction Homomorphism on Unitary Groups**: any `π : R →+* S` induces
`Matrix.unitaryGroup (Fin n) R →* (Matrix (Fin n) (Fin n) S)ˣ`. -/
@[expose] def unitaryCongruenceReduction (π : R →+* S) :
    Matrix.unitaryGroup (Fin n) R →* (Matrix (Fin n) (Fin n) S)ˣ where
  toFun g :=
    { val := g.1.map π, inv := (g⁻¹).1.map π
      val_inv := by rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
        ← Matrix.UnitaryGroup.mul_val, mul_inv_cancel, Matrix.UnitaryGroup.one_val, map_one]
      inv_val := by rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
        ← Matrix.UnitaryGroup.mul_val, inv_mul_cancel, Matrix.UnitaryGroup.one_val, map_one] }
  map_one' := by
    ext i j; change ((1 : Matrix (Fin n) (Fin n) R).map π) i j = (1 : Matrix (Fin n) (Fin n) S) i j
    by_cases hij : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, hij]
  map_mul' g h := by
    ext i j; change ((g.1 * h.1).map π) i j = ((g.1.map π) * (h.1.map π)) i j
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]

/-- Underlying matrix of `unitaryCongruenceReduction n π g` is `g.1.map π`. -/
@[simp] theorem unitaryCongruenceReduction_apply_val (π : R →+* S)
    (g : Matrix.unitaryGroup (Fin n) R) :
    ((unitaryCongruenceReduction n π g : (Matrix (Fin n) (Fin n) S)ˣ) : Matrix (Fin n) (Fin n) S) =
      g.1.map π := rfl

/-- **Principal Congruence Subgroup of a Unitary Group**: `K(π) = ker(reduction)`. -/
@[expose] def principalCongruenceUnitary (π : R →+* S) :
    Subgroup (Matrix.unitaryGroup (Fin n) R) := (unitaryCongruenceReduction n π).ker

/-- Entrywise characterization of `g ∈ principalCongruenceUnitary n π`. -/
theorem mem_principalCongruenceUnitary_iff (π : R →+* S) (g : Matrix.unitaryGroup (Fin n) R) :
    g ∈ principalCongruenceUnitary n π ↔ ∀ i j : Fin n, π (g i j) = if i = j then 1 else 0 := by
  simp only [principalCongruenceUnitary, MonoidHom.mem_ker, Units.ext_iff, Units.val_one]
  change g.1.map π = 1 ↔ _
  exact ⟨fun h i j ↦ by
      simpa only [Matrix.map_apply, Matrix.one_apply] using congrFun (congrFun h i) j,
    fun h ↦ by ext i j; simpa only [Matrix.map_apply, Matrix.one_apply] using h i j⟩

/-- Every principal congruence subgroup `principalCongruenceUnitary n π` is normal. -/
theorem principalCongruenceUnitary_normal (π : R →+* S) :
    (principalCongruenceUnitary n π).Normal := MonoidHom.normal_ker _

/-- When `S` is finite, `principalCongruenceUnitary n π` has positive finite index bounded by
`Fintype.card (Matrix (Fin n) (Fin n) S)ˣ`. -/
theorem principalCongruenceUnitary_index_pos [Fintype S] [DecidableEq S] (π : R →+* S) :
    0 < (principalCongruenceUnitary n π).index ∧
      (principalCongruenceUnitary n π).index ≤ Fintype.card (Matrix (Fin n) (Fin n) S)ˣ := by
  have : Finite (Matrix.unitaryGroup (Fin n) R ⧸ principalCongruenceUnitary n π) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective (unitaryCongruenceReduction n π))
  have hle := Nat.card_le_card_of_injective _
    (QuotientGroup.kerLift_injective (unitaryCongruenceReduction n π))
  rw [← Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hle
  exact ⟨by rw [Subgroup.index_eq_card]; exact Nat.card_pos, hle⟩

/-- **Congruence Tower Inclusion**: `π₁ = φ.comp π₂` implies `K(π₂) ≤ K(π₁)`. -/
theorem principalCongruenceUnitary_antitone {S₂ : Type*} [CommRing S₂]
    (π₁ : R →+* S) (π₂ : R →+* S₂) (φ : S₂ →+* S) (hcomp : π₁ = φ.comp π₂) :
    principalCongruenceUnitary n π₂ ≤ principalCongruenceUnitary n π₁ := fun _ hg ↦ by
  rw [mem_principalCongruenceUnitary_iff] at hg ⊢
  intro i j; rw [hcomp, RingHom.comp_apply, hg i j]; split_ifs <;> simp

end PrincipalCongruenceSubgroup

private lemma int_eq_zero_of_mul_of_abs_le_two {x k : ℤ} {N : ℕ}
    (hN : 3 ≤ N) (hx : -2 ≤ x ∧ x ≤ 2) (hdiv : x = (N : ℤ) * k) : x = 0 := by
  have hN' : (3 : ℤ) ≤ (N : ℤ) := by omega
  have hk0 : k = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  rw [hdiv, hk0, mul_zero]

private lemma gaussianInt_re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- **Minkowski Congruence Separation for `U_n(ℤ)`**: `K(N) = ⊥` for every `n` and `N ≥ 3`. -/
theorem principalCongruenceUnitary_int_eq_bot (n N : ℕ) (hN : 3 ≤ N) :
    principalCongruenceUnitary n (Int.castRingHom (ZMod N)) = ⊥ := by
  rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]; rw [mem_principalCongruenceUnitary_iff] at hg
  ext i j; have hdiag := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self g) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, star_trivial] at hdiag
  have hsq : g i j * g i j ≤ 1 := by
    have := Finset.single_le_sum (f := fun k : Fin n ↦ g k j * g k j)
      (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i); omega
  have hbd : -1 ≤ g i j ∧ g i j ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hmod := hg i j; simp only [Int.coe_castRingHom] at hmod
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Matrix.UnitaryGroup.one_apply, Matrix.one_apply_eq] at hmod ⊢
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (g i i - 1) N).mp
      (by push_cast; rw [hmod, sub_self])
    have := int_eq_zero_of_mul_of_abs_le_two hN ⟨by omega, by omega⟩ hk; omega
  · simp only [hij, ↓reduceIte, Matrix.UnitaryGroup.one_apply, Matrix.one_apply_ne hij] at hmod ⊢
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
    exact int_eq_zero_of_mul_of_abs_le_two hN ⟨by omega, by omega⟩ hk

private lemma gaussianInt_eq_zero_of_mem_span {z : GaussianInt} {N : ℕ} (hN : 3 ≤ N)
    (hre : -2 ≤ z.re ∧ z.re ≤ 2) (him : -2 ≤ z.im ∧ z.im ≤ 2)
    (hz : z ∈ Ideal.span ({(N : GaussianInt)} : Set GaussianInt)) : z = 0 := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hz
  have hr : z.re = (N : ℤ) * q.re := by
    have h := congrArg Zsqrtd.re hq; change z.re = (N : ℤ) * q.re + (-1) * 0 * q.im at h; linarith
  have hi : z.im = (N : ℤ) * q.im := by
    have h := congrArg Zsqrtd.im hq; change z.im = (N : ℤ) * q.im + 0 * q.re at h; linarith
  exact Zsqrtd.ext (int_eq_zero_of_mul_of_abs_le_two hN hre hr)
    (int_eq_zero_of_mul_of_abs_le_two hN him hi)

/-- **Minkowski Congruence Separation for `U_n(ℤ[i])`**: `K(N) = ⊥` for every `n` and `N ≥ 3`. -/
theorem principalCongruenceUnitary_gaussianInt_eq_bot (n N : ℕ) (hN : 3 ≤ N) :
    principalCongruenceUnitary n
      (Ideal.Quotient.mk (Ideal.span ({(N : GaussianInt)} : Set GaussianInt))) = ⊥ := by
  rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]; rw [mem_principalCongruenceUnitary_iff] at hg
  apply Matrix.UnitaryGroup.ext; intro i j
  have hdiag := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self g) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hdiag
  have hre_sum : ∑ k : Fin n, ((g k j).re ^ 2 + (g k j).im ^ 2) = 1 := by
    have hre := congrArg Zsqrtd.re hdiag; rw [gaussianInt_re_sum] at hre
    change ∑ k : Fin n, (star (g k j) * g k j).re = 1 at hre
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hre
    change (g k j).re ^ 2 + (g k j).im ^ 2 =
      (g k j).re * (g k j).re + (-1) * (-(g k j).im) * (g k j).im; ring
  have hsq : (g i j).re ^ 2 + (g i j).im ^ 2 ≤ 1 := by
    have := Finset.single_le_sum (f := fun k : Fin n ↦ (g k j).re ^ 2 + (g k j).im ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i); omega
  have hre_bd : -1 ≤ (g i j).re ∧ (g i j).re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have him_bd : -1 ≤ (g i j).im ∧ (g i j).im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hmod := hg i j
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Matrix.UnitaryGroup.one_apply, Matrix.one_apply_eq] at hmod ⊢
    exact sub_eq_zero.mp (gaussianInt_eq_zero_of_mem_span hN
      ⟨by change -2 ≤ (g i i).re - 1; omega, by change (g i i).re - 1 ≤ 2; omega⟩
      ⟨by change -2 ≤ (g i i).im - 0; omega, by change (g i i).im - 0 ≤ 2; omega⟩
      ((Ideal.Quotient.eq_zero_iff_mem).mp (by rw [map_sub, map_one, hmod, sub_self])))
  · simp only [hij, ↓reduceIte, Matrix.UnitaryGroup.one_apply, Matrix.one_apply_ne hij] at hmod ⊢
    exact gaussianInt_eq_zero_of_mem_span hN ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ((Ideal.Quotient.eq_zero_iff_mem).mp hmod)

section CongruenceVolumeAndMainDim

variable {G : Type*} [Group G]

/-- **Principal Congruence Quotient Volume** `v₀ * [K₀ : K_N]`. -/
@[expose] noncomputable def congruenceQuotientVol (v₀ : ℝ) (K₀ K_N : Subgroup G) : ℝ :=
  v₀ * (K_N.relIndex K₀ : ℝ)

/-- Positivity of `congruenceQuotientVol v₀ K₀ K_N` when `0 < v₀` and `K_N.relIndex K₀ ≠ 0`. -/
theorem congruenceQuotientVol_pos {v₀ : ℝ} (hv₀ : 0 < v₀) {K₀ K_N : Subgroup G}
    (hidx : K_N.relIndex K₀ ≠ 0) : 0 < congruenceQuotientVol v₀ K₀ K_N :=
  mul_pos hv₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hidx))

/-- Base-level normalization `congruenceQuotientVol v₀ K₀ K₀ = v₀`. -/
@[simp] theorem congruenceQuotientVol_self (v₀ : ℝ) (K₀ : Subgroup G) :
    congruenceQuotientVol v₀ K₀ K₀ = v₀ := by
  simp only [congruenceQuotientVol, Subgroup.relIndex_self, Nat.cast_one, mul_one]

/-- Multiplicativity of `congruenceQuotientVol` along a congruence tower `K₂ ≤ K₁ ≤ K₀`. -/
theorem congruenceQuotientVol_tower (v₀ : ℝ) {K₀ K₁ K₂ : Subgroup G} (h21 : K₂ ≤ K₁)
    (h10 : K₁ ≤ K₀) :
    congruenceQuotientVol v₀ K₀ K₂ = congruenceQuotientVol v₀ K₀ K₁ * (K₂.relIndex K₁ : ℝ) := by
  unfold congruenceQuotientVol
  rw [← Subgroup.relIndex_mul_relIndex K₂ K₁ K₀ h21 h10, Nat.cast_mul]; ring

/-- **Main Plancherel Dimension Term** `D* = vol(U(V)(F) \ U(V)(𝔸_F) / K(N)) * dim(V_wt)`. -/
@[expose] noncomputable def plancherelMainDim (v₀ : ℝ) (K₀ K_N : Subgroup G) {n : ℕ}
    (wt : Fin n → ℤ) : ℝ := congruenceQuotientVol v₀ K₀ K_N * unitaryWeylDim wt

/-- Strict positivity of `plancherelMainDim` for `0 < v₀`, finite index, and `Antitone wt`. -/
theorem plancherelMainDim_pos {v₀ : ℝ} (hv₀ : 0 < v₀) {K₀ K_N : Subgroup G}
    (hidx : K_N.relIndex K₀ ≠ 0) {n : ℕ} {wt : Fin n → ℤ} (hwt : Antitone wt) :
    0 < plancherelMainDim v₀ K₀ K_N wt :=
  mul_pos (congruenceQuotientVol_pos hv₀ hidx) (unitaryWeylDim_pos hwt)

/-- Lower bound `congruenceQuotientVol v₀ K₀ K_N * (unitaryMinRootGap wt) ^ (n.choose 2) ≤ D*`. -/
theorem plancherelMainDim_ge_minRootGap_pow {v₀ : ℝ} (hv₀ : 0 < v₀) {K₀ K_N : Subgroup G}
    (hidx : K_N.relIndex K₀ ≠ 0) {n : ℕ} {wt : Fin n → ℤ} (hwt : Antitone wt) :
    congruenceQuotientVol v₀ K₀ K_N * (unitaryMinRootGap wt : ℝ) ^ (n.choose 2) ≤
      plancherelMainDim v₀ K₀ K_N wt :=
  mul_le_mul_of_nonneg_left (pow_choose_two_le_unitaryWeylDim hwt)
    (congruenceQuotientVol_pos hv₀ hidx).le

end CongruenceVolumeAndMainDim

section DimensionMatchingTheorems

variable {𝒜 Θ G : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [MeasurableSpace Θ] [Group G]
  {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}

private theorem dimension_match_core (hg : AEStronglyMeasurable g μ) (hμg : 0 < ∫ θ, g θ ∂μ)
    (I : 𝒜 →ₗ[ℝ] ℝ) {D D_base Q₁ Q₂ C_app C_orb α β γ₁ γ₂ : ℝ}
    (hD_base : 0 < D_base) (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂)
    (hC_app : 0 ≤ C_app) (hC_orb : 0 ≤ C_orb)
    (hα : 0 < α) (hβ : 0 < β) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hsandwich : ∀ d : ℕ, 1 ≤ d →
      ∃ s : AdmissibleSandwich transform μ g,
        s.gap ≤ C_app * (d : ℝ) ^ (-α) ∧ I s.lower ≤ D ∧ D ≤ I s.upper ∧
        |I s.lower - D_base * ∫ θ, transform s.lower θ ∂μ| ≤
          C_orb * (d : ℝ) ^ β * Q₁ ^ (-γ₁) * Q₂ ^ (-γ₂) * D_base ∧
        |I s.upper - D_base * ∫ θ, transform s.upper θ ∂μ| ≤
          C_orb * (d : ℝ) ^ β * Q₁ ^ (-γ₁) * Q₂ ^ (-γ₂) * D_base) :
    |D / (D_base * ∫ θ, g θ ∂μ) - 1| ≤
      ((C_app + (2 : ℝ) ^ β * C_orb) / ∫ θ, g θ ∂μ) *
        Q₁ ^ (-(α * γ₁ / (α + β))) * Q₂ ^ (-(α * γ₂ / (α + β))) := by
  obtain ⟨d, hd, hbal⟩ := power_saving_balance_two_param_nat hQ₁ hQ₂ hα hβ hγ₁ hγ₂ hC_app hC_orb
  obtain ⟨s, hgap, hlow_D, hupp_D, hη_low, hη_upp⟩ := hsandwich d hd
  have hrel := abs_div_sub_one_le_of_admissibleSandwich hg hμg s I (D := D) hD_base
    (r_low := 0) (r_upp := 0) (by linarith) (by linarith) hη_low hη_upp
  simp only [add_zero, max_self] at hrel; rw [mul_div_cancel_right₀ _ hD_base.ne'] at hrel
  calc |D / (D_base * ∫ θ, g θ ∂μ) - 1| ≤ _ := hrel
    _ ≤ ((C_app + (2 : ℝ) ^ β * C_orb) * Q₁ ^ (-(α * γ₁ / (α + β))) *
          Q₂ ^ (-(α * γ₂ / (α + β)))) / ∫ θ, g θ ∂μ :=
      div_le_div_of_nonneg_right (by linarith) hμg.le
    _ = _ := by ring

/-- **Quantitative Sauvageot–Shin–Templier Window Dimension Matching**: explicit power-saving
dimension matching against `plancherelMainDim v₀ K₀ K_N wt * ∫ g dμ` for any `0 < ∫ g dμ`. -/
theorem quantitative_sauvageot_window_dimension_match
    (hg : AEStronglyMeasurable g μ) (hμg : 0 < ∫ θ, g θ ∂μ)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {K₀ K_N : Subgroup G} (hidx : K_N.relIndex K₀ ≠ 0)
    {N n : ℕ} (hN : 1 ≤ N) {wt : Fin n → ℤ} (hwt : Antitone wt) (I : 𝒜 →ₗ[ℝ] ℝ)
    {D C_app C_orb α β γ_N γ_wt : ℝ} (hC_app : 0 ≤ C_app) (hC_orb : 0 ≤ C_orb)
    (hα : 0 < α) (hβ : 0 < β) (hγ_N : 0 ≤ γ_N) (hγ_wt : 0 ≤ γ_wt)
    (hsandwich : ∀ d : ℕ, 1 ≤ d →
      ∃ s : AdmissibleSandwich transform μ g,
        s.gap ≤ C_app * (d : ℝ) ^ (-α) ∧ I s.lower ≤ D ∧ D ≤ I s.upper ∧
        |I s.lower - plancherelMainDim v₀ K₀ K_N wt * ∫ θ, transform s.lower θ ∂μ| ≤
          C_orb * (d : ℝ) ^ β * (N : ℝ) ^ (-γ_N) * (unitaryMinRootGap wt : ℝ) ^ (-γ_wt) *
            plancherelMainDim v₀ K₀ K_N wt ∧
        |I s.upper - plancherelMainDim v₀ K₀ K_N wt * ∫ θ, transform s.upper θ ∂μ| ≤
          C_orb * (d : ℝ) ^ β * (N : ℝ) ^ (-γ_N) * (unitaryMinRootGap wt : ℝ) ^ (-γ_wt) *
            plancherelMainDim v₀ K₀ K_N wt) :
    |D / (plancherelMainDim v₀ K₀ K_N wt * ∫ θ, g θ ∂μ) - 1| ≤
      ((C_app + (2 : ℝ) ^ β * C_orb) / ∫ θ, g θ ∂μ) * (N : ℝ) ^ (-(α * γ_N / (α + β))) *
        (unitaryMinRootGap wt : ℝ) ^ (-(α * γ_wt / (α + β))) :=
  dimension_match_core hg hμg I (plancherelMainDim_pos hv₀ hidx hwt) (by exact_mod_cast hN)
    (by exact_mod_cast unitaryMinRootGap_pos hwt) hC_app hC_orb hα hβ hγ_N hγ_wt hsandwich

/-- **Quantitative Sauvageot–Shin–Templier Plancherel Dimension Matching Theorem**
(Sauvageot 1997, §7; Shin–Templier 2016, §§6–10; Finis–Lapid–Müller 2015): normalizes `D` against
`D* = congruenceQuotientVol v₀ K₀ K_N * unitaryWeylDim wt` with joint `(N, m(wt))` power saving. -/
theorem quantitative_sauvageot_dimension_match
    (hg : AEStronglyMeasurable g μ) (hμg : (∫ θ, g θ ∂μ) = 1)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {K₀ K_N : Subgroup G} (hidx : K_N.relIndex K₀ ≠ 0)
    {N n : ℕ} (hN : 1 ≤ N) {wt : Fin n → ℤ} (hwt : Antitone wt) (I : 𝒜 →ₗ[ℝ] ℝ)
    {D C_app C_orb α β γ_N γ_wt : ℝ} (hC_app : 0 ≤ C_app) (hC_orb : 0 ≤ C_orb)
    (hα : 0 < α) (hβ : 0 < β) (hγ_N : 0 ≤ γ_N) (hγ_wt : 0 ≤ γ_wt)
    (hsandwich : ∀ d : ℕ, 1 ≤ d →
      ∃ s : AdmissibleSandwich transform μ g,
        s.gap ≤ C_app * (d : ℝ) ^ (-α) ∧ I s.lower ≤ D ∧ D ≤ I s.upper ∧
        |I s.lower - plancherelMainDim v₀ K₀ K_N wt * ∫ θ, transform s.lower θ ∂μ| ≤
          C_orb * (d : ℝ) ^ β * (N : ℝ) ^ (-γ_N) * (unitaryMinRootGap wt : ℝ) ^ (-γ_wt) *
            plancherelMainDim v₀ K₀ K_N wt ∧
        |I s.upper - plancherelMainDim v₀ K₀ K_N wt * ∫ θ, transform s.upper θ ∂μ| ≤
          C_orb * (d : ℝ) ^ β * (N : ℝ) ^ (-γ_N) * (unitaryMinRootGap wt : ℝ) ^ (-γ_wt) *
            plancherelMainDim v₀ K₀ K_N wt) :
    |D / plancherelMainDim v₀ K₀ K_N wt - 1| ≤
      (C_app + (2 : ℝ) ^ β * C_orb) * (N : ℝ) ^ (-(α * γ_N / (α + β))) *
        (unitaryMinRootGap wt : ℝ) ^ (-(α * γ_wt / (α + β))) := by
  simpa only [hμg, mul_one, div_one] using quantitative_sauvageot_window_dimension_match hg
    (by rw [hμg]; exact zero_lt_one) hv₀ hidx hN hwt I hC_app hC_orb hα hβ hγ_N hγ_wt hsandwich

/-- **Weyl-Dimension Power-Saving Form of `quantitative_sauvageot_dimension_match`**: yields
direct `(unitaryWeylDim wt) ^ (-(α * γ_W / (α + β)))` saving and boosted `m(wt)` saving. -/
theorem quantitative_sauvageot_dimension_match_weylDim
    (hg : AEStronglyMeasurable g μ) (hμg : (∫ θ, g θ ∂μ) = 1)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {K₀ K_N : Subgroup G} (hidx : K_N.relIndex K₀ ≠ 0)
    {N n : ℕ} (hN : 1 ≤ N) {wt : Fin n → ℤ} (hwt : Antitone wt) (I : 𝒜 →ₗ[ℝ] ℝ)
    {D C_app C_orb α β γ_N γ_W : ℝ} (hC_app : 0 ≤ C_app) (hC_orb : 0 ≤ C_orb)
    (hα : 0 < α) (hβ : 0 < β) (hγ_N : 0 ≤ γ_N) (hγ_W : 0 ≤ γ_W)
    (hsandwich : ∀ d : ℕ, 1 ≤ d →
      ∃ s : AdmissibleSandwich transform μ g,
        s.gap ≤ C_app * (d : ℝ) ^ (-α) ∧ I s.lower ≤ D ∧ D ≤ I s.upper ∧
        |I s.lower - plancherelMainDim v₀ K₀ K_N wt * ∫ θ, transform s.lower θ ∂μ| ≤
          C_orb * (d : ℝ) ^ β * (N : ℝ) ^ (-γ_N) * (unitaryWeylDim wt) ^ (-γ_W) *
            plancherelMainDim v₀ K₀ K_N wt ∧
        |I s.upper - plancherelMainDim v₀ K₀ K_N wt * ∫ θ, transform s.upper θ ∂μ| ≤
          C_orb * (d : ℝ) ^ β * (N : ℝ) ^ (-γ_N) * (unitaryWeylDim wt) ^ (-γ_W) *
            plancherelMainDim v₀ K₀ K_N wt) :
    |D / plancherelMainDim v₀ K₀ K_N wt - 1| ≤
      (C_app + (2 : ℝ) ^ β * C_orb) * (N : ℝ) ^ (-(α * γ_N / (α + β))) *
        (unitaryWeylDim wt) ^ (-(α * γ_W / (α + β))) ∧
    |D / plancherelMainDim v₀ K₀ K_N wt - 1| ≤
      (C_app + (2 : ℝ) ^ β * C_orb) * (N : ℝ) ^ (-(α * γ_N / (α + β))) *
        (unitaryMinRootGap wt : ℝ) ^ (-(α * ((n.choose 2 : ℝ) * γ_W) / (α + β))) := by
  have hfirst : |D / plancherelMainDim v₀ K₀ K_N wt - 1| ≤
      (C_app + (2 : ℝ) ^ β * C_orb) * (N : ℝ) ^ (-(α * γ_N / (α + β))) *
        (unitaryWeylDim wt) ^ (-(α * γ_W / (α + β))) := by
    simpa only [hμg, mul_one, div_one] using dimension_match_core hg
      (by rw [hμg]; exact zero_lt_one) I (plancherelMainDim_pos hv₀ hidx hwt)
      (by exact_mod_cast hN) (one_le_unitaryWeylDim hwt) hC_app hC_orb hα hβ hγ_N hγ_W hsandwich
  refine ⟨hfirst, hfirst.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (add_nonneg hC_app (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC_orb))
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)))⟩
  have hm_pos : (0 : ℝ) < (unitaryMinRootGap wt : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (unitaryMinRootGap_pos hwt))
  have h1 : (unitaryWeylDim wt) ^ (-(α * γ_W / (α + β))) ≤
      ((unitaryMinRootGap wt : ℝ) ^ (n.choose 2)) ^ (-(α * γ_W / (α + β))) := by
    rw [Real.rpow_neg (unitaryWeylDim_pos hwt).le, Real.rpow_neg (pow_nonneg hm_pos.le _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (pow_pos hm_pos _) _)
      (Real.rpow_le_rpow (pow_nonneg hm_pos.le _) (pow_choose_two_le_unitaryWeylDim hwt)
        (div_nonneg (mul_nonneg hα.le hγ_W) (by linarith)))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
    show (n.choose 2 : ℝ) * -(α * γ_W / (α + β)) =
      -(α * ((n.choose 2 : ℝ) * γ_W) / (α + β)) by ring] at h1

/-- **Anisotropic Elliptic-Orbital Trace Formula Dimension Matching**: aggregates per-class
orbital bounds in `I f = D* * ∫ T(f) dμ + ∑ γ ∈ Γ_ell, O γ f`. -/
theorem quantitative_sauvageot_elliptic_trace_dimension_match {ι : Type*}
    (hg : AEStronglyMeasurable g μ) (hμg : (∫ θ, g θ ∂μ) = 1)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {K₀ K_N : Subgroup G} (hidx : K_N.relIndex K₀ ≠ 0)
    {N n : ℕ} (hN : 1 ≤ N) {wt : Fin n → ℤ} (hwt : Antitone wt)
    (I : 𝒜 →ₗ[ℝ] ℝ) (Γ_ell : Finset ι) (O : ι → 𝒜 →ₗ[ℝ] ℝ) (c_orb : ι → ℝ)
    (hc_orb : ∀ γ ∈ Γ_ell, 0 ≤ c_orb γ)
    (htrace : ∀ f : 𝒜, Integrable (transform f) μ →
      I f = plancherelMainDim v₀ K₀ K_N wt * (∫ θ, transform f θ ∂μ) + ∑ γ ∈ Γ_ell, O γ f)
    {D C_app α β γ_N γ_wt : ℝ} (hC_app : 0 ≤ C_app) (hα : 0 < α) (hβ : 0 < β)
    (hγ_N : 0 ≤ γ_N) (hγ_wt : 0 ≤ γ_wt)
    (hsandwich : ∀ d : ℕ, 1 ≤ d →
      ∃ s : AdmissibleSandwich transform μ g,
        s.gap ≤ C_app * (d : ℝ) ^ (-α) ∧ I s.lower ≤ D ∧ D ≤ I s.upper ∧
        (∀ γ ∈ Γ_ell, |O γ s.lower| ≤ c_orb γ * (d : ℝ) ^ β * (N : ℝ) ^ (-γ_N) *
            (unitaryMinRootGap wt : ℝ) ^ (-γ_wt) * plancherelMainDim v₀ K₀ K_N wt) ∧
        (∀ γ ∈ Γ_ell, |O γ s.upper| ≤ c_orb γ * (d : ℝ) ^ β * (N : ℝ) ^ (-γ_N) *
            (unitaryMinRootGap wt : ℝ) ^ (-γ_wt) * plancherelMainDim v₀ K₀ K_N wt)) :
    |D / plancherelMainDim v₀ K₀ K_N wt - 1| ≤
      (C_app + (2 : ℝ) ^ β * (∑ γ ∈ Γ_ell, c_orb γ)) * (N : ℝ) ^ (-(α * γ_N / (α + β))) *
        (unitaryMinRootGap wt : ℝ) ^ (-(α * γ_wt / (α + β))) := by
  refine quantitative_sauvageot_dimension_match (transform := transform) hg hμg hv₀ hidx hN hwt I
    hC_app (Finset.sum_nonneg hc_orb) hα hβ hγ_N hγ_wt fun d hd ↦ ?_
  obtain ⟨s, hgap, hlow_D, hupp_D, hO_low, hO_upp⟩ := hsandwich d hd
  have hagg : ∀ (f : 𝒜), Integrable (transform f) μ →
      (∀ γ ∈ Γ_ell, |O γ f| ≤ c_orb γ * (d : ℝ) ^ β * (N : ℝ) ^ (-γ_N) *
        (unitaryMinRootGap wt : ℝ) ^ (-γ_wt) * plancherelMainDim v₀ K₀ K_N wt) →
      |I f - plancherelMainDim v₀ K₀ K_N wt * ∫ θ, transform f θ ∂μ| ≤
        (∑ γ ∈ Γ_ell, c_orb γ) * (d : ℝ) ^ β * (N : ℝ) ^ (-γ_N) *
          (unitaryMinRootGap wt : ℝ) ^ (-γ_wt) * plancherelMainDim v₀ K₀ K_N wt := fun f hf hO ↦ by
    rw [htrace f hf, add_sub_cancel_left]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hO).trans_eq
      (by simp only [← Finset.sum_mul]))
  exact ⟨s, hgap, hlow_D, hupp_D, hagg s.lower s.integrable_lower hO_low,
    hagg s.upper s.integrable_upper hO_upp⟩

end DimensionMatchingTheorems

/-! ### 5. Constructive Trapezoidal Sandwiches, Ground Witnesses, and Drop-One Sharpness -/

section TrapezoidalSandwichesAndSharpness

/-- Continuous piecewise-linear ramp rising from `0` on `(-∞, u]` to `1` on `[v, ∞)`. -/
@[expose] noncomputable def unitRamp (u v x : ℝ) : ℝ := max 0 (min 1 ((x - u) / (v - u)))

private lemma unitRamp_eq_zero_of_le {u v x : ℝ} (huv : u < v) (hx : x ≤ u) :
    unitRamp u v x = 0 := by
  have hdiv : (x - u) / (v - u) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr huv).le
  rw [unitRamp, min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]

private lemma unitRamp_eq_one_of_le {u v x : ℝ} (huv : u < v) (hx : v ≤ x) :
    unitRamp u v x = 1 := by
  rw [unitRamp, min_eq_left ((one_le_div (sub_pos.mpr huv)).mpr (by linarith)),
    max_eq_right zero_le_one]

private lemma unitRamp_eq_linear_of_mem {u v x : ℝ} (huv : u < v) (h1 : u ≤ x) (h2 : x ≤ v) :
    unitRamp u v x = (x - u) / (v - u) := by
  have hden : 0 < v - u := sub_pos.mpr huv
  rw [unitRamp, min_eq_right ((div_le_one hden).mpr (by linarith)),
    max_eq_right (div_nonneg (sub_nonneg.mpr h1) hden.le)]

private lemma integral_linear_ramp (u v : ℝ) (huv : u < v) :
    (∫ x in u..v, (x - u) / (v - u)) = (v - u) / 2 := by
  have hvu : v - u ≠ 0 := (sub_pos.mpr huv).ne'
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume u v := continuous_id.intervalIntegrable u v
  have hd : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := fun x _ ↦ by
    convert ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2 using 1
    · funext t; rfl
    · change x = (1 * x + x * 1) / 2; ring
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hid intervalIntegrable_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hid, intervalIntegral.integral_const,
    smul_eq_mul]; field_simp; ring

private lemma unitRamp_sub_eq_zero_of_notMem {a b c d x : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) (hx : x ∉ Set.Icc a d) : unitRamp a b x - unitRamp c d x = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hx; rcases hx with hlt | hgt
  · rw [unitRamp_eq_zero_of_le hab hlt.le, unitRamp_eq_zero_of_le hcd (by linarith), sub_self]
  · rw [unitRamp_eq_one_of_le hab (by linarith), unitRamp_eq_one_of_le hcd hgt.le, sub_self]

/-- **Explicit Trapezoidal Bump Function in `C_c(ℝ, ℝ)`**: rises linearly on `[a, b]`, equals `1`
on `[b, c]`, falls linearly on `[c, d]`, and vanishes outside `(a, d)`. -/
@[expose] noncomputable def trapezoidBump (a b c d : ℝ) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    CompactlySupportedContinuousMap ℝ ℝ where
  toFun x := unitRamp a b x - unitRamp c d x
  continuous_toFun := by
    exact (continuous_const.max (continuous_const.min
      ((continuous_id.sub continuous_const).div_const _))).sub
      (continuous_const.max (continuous_const.min
        ((continuous_id.sub continuous_const).div_const _)))
  hasCompactSupport' := by
    exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hx ↦
      by_contra fun hnot ↦ hx (unitRamp_sub_eq_zero_of_notMem hab hbc hcd hnot)

/-- Pointwise evaluation of `trapezoidBump`. -/
@[simp] theorem trapezoidBump_apply (a b c d : ℝ) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (x : ℝ) : trapezoidBump a b c d hab hbc hcd x = unitRamp a b x - unitRamp c d x := rfl

/-- Exact Lebesgue integral `∫_ℝ trapezoidBump a b c d = ((c + d) - (a + b)) / 2`. -/
theorem integral_trapezoidBump (a b c d : ℝ) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    (∫ x, (trapezoidBump a b c d hab hbc hcd x : ℝ) ∂(volume : Measure ℝ)) =
      ((c + d) - (a + b)) / 2 := by
  let f : ℝ → ℝ := fun x ↦ trapezoidBump a b c d hab hbc hcd x
  have hcont : Continuous f := (trapezoidBump a b c d hab hbc hcd).continuous
  have h0 : ∀ x ∉ Set.Icc a d, f x = 0 := fun _ hx ↦ unitRamp_sub_eq_zero_of_notMem hab hbc hcd hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ d),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hcont.intervalIntegrable a b).trans (hcont.intervalIntegrable b c))
      (hcont.intervalIntegrable c d),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b c),
    intervalIntegral.integral_congr (g := fun x ↦ (x - a) / (b - a)) fun x hx ↦ by
      rw [Set.uIcc_of_le hab.le] at hx; simp only [f, trapezoidBump_apply]
      rw [unitRamp_eq_linear_of_mem hab hx.1 hx.2,
        unitRamp_eq_zero_of_le hcd (hx.2.trans hbc), sub_zero],
    integral_linear_ramp a b hab,
    intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
      rw [Set.uIcc_of_le hbc] at hx; simp only [f, trapezoidBump_apply]
      rw [unitRamp_eq_one_of_le hab hx.1, unitRamp_eq_zero_of_le hcd hx.2, sub_zero],
    intervalIntegral.integral_const, smul_eq_mul, mul_one,
    intervalIntegral.integral_congr (g := fun x ↦ 1 - (x - c) / (d - c)) fun x hx ↦ by
      rw [Set.uIcc_of_le hcd.le] at hx; simp only [f, trapezoidBump_apply]
      rw [unitRamp_eq_one_of_le hab (hbc.trans hx.1), unitRamp_eq_linear_of_mem hcd hx.1 hx.2],
    intervalIntegral.integral_sub intervalIntegrable_const
      (show IntervalIntegrable (fun x : ℝ ↦ (x - c) / (d - c)) volume c d from
        ((continuous_id.sub continuous_const).div_const _).intervalIntegrable c d),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_linear_ramp c d hcd]; ring

/-- **Constructive Quantitative Interval Sandwich**: explicit `C_c(ℝ, ℝ)` admissible sandwich of
`([a, b]).indicator 1` using trapezoidal bumps of ramp width `(b - a) / (2 * d)`. -/
@[expose] noncomputable def intervalTrapezoidSandwich (a b : ℝ) (hab : a < b) (d : ℕ) (hd : 1 ≤ d) :
    AdmissibleSandwich (compactlySupportedToFun ℝ) (volume : Measure ℝ)
      ((Set.Icc a b).indicator 1) :=
  let δ : ℝ := (b - a) / (2 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := by exact div_pos (sub_pos.mpr hab) (by positivity)
  have h2δ : 2 * δ ≤ b - a := by
    dsimp only [δ]; rw [show 2 * ((b - a) / (2 * (d : ℝ))) = (b - a) / (d : ℝ) by field_simp]
    exact div_le_self (sub_pos.mpr hab).le (by exact_mod_cast hd)
  let low := trapezoidBump a (a + δ) (b - δ) b (by linarith) (by linarith) (by linarith)
  let upp := trapezoidBump (a - δ) a b (b + δ) (by linarith) hab.le (by linarith)
  { lower := low, upper := upp
    lower_le := fun x ↦ by
      simp only [compactlySupportedToFun_apply]
      by_cases hx : x ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hx, Pi.one_apply, trapezoidBump_apply]; unfold unitRamp
        linarith [max_le zero_le_one (min_le_left (1 : ℝ) ((x - a) / (a + δ - a))),
          le_max_left (0 : ℝ) (min 1 ((x - (b - δ)) / (b - (b - δ))))]
      · rw [Set.indicator_of_notMem hx, trapezoidBump_apply]
        exact (unitRamp_sub_eq_zero_of_notMem (by linarith) (by linarith) (by linarith) hx).le
    le_upper := fun x ↦ by
      simp only [compactlySupportedToFun_apply]
      by_cases hx : x ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hx, Pi.one_apply, trapezoidBump_apply,
          unitRamp_eq_one_of_le (by linarith) hx.1,
          unitRamp_eq_zero_of_le (by linarith) hx.2, sub_zero]
      · rw [Set.indicator_of_notMem hx, trapezoidBump_apply]
        by_cases hxb : x ≤ b
        · rw [unitRamp_eq_zero_of_le (by linarith) hxb, sub_zero]; exact le_max_left _ _
        · rw [unitRamp_eq_one_of_le (by linarith) (hab.le.trans (not_le.mp hxb).le)]
          unfold unitRamp
          linarith [max_le zero_le_one (min_le_left (1 : ℝ) ((x - b) / (b + δ - b)))]
    integrable_lower := by
      exact low.continuous.integrable_of_hasCompactSupport low.hasCompactSupport
    integrable_upper := by
      exact upp.continuous.integrable_of_hasCompactSupport upp.hasCompactSupport }

/-- Pointwise evaluation of the lower bump of `intervalTrapezoidSandwich`. -/
@[simp] theorem intervalTrapezoidSandwich_lower_apply (a b : ℝ) (hab : a < b) (d : ℕ) (hd : 1 ≤ d)
    (x : ℝ) : (intervalTrapezoidSandwich a b hab d hd).lower x =
      unitRamp a (a + (b - a) / (2 * (d : ℝ))) x -
        unitRamp (b - (b - a) / (2 * (d : ℝ))) b x := rfl

/-- Pointwise evaluation of the upper bump of `intervalTrapezoidSandwich`. -/
@[simp] theorem intervalTrapezoidSandwich_upper_apply (a b : ℝ) (hab : a < b) (d : ℕ) (hd : 1 ≤ d)
    (x : ℝ) : (intervalTrapezoidSandwich a b hab d hd).upper x =
      unitRamp (a - (b - a) / (2 * (d : ℝ))) a x -
        unitRamp b (b + (b - a) / (2 * (d : ℝ))) x := rfl

/-- Exact quantitative gap `(intervalTrapezoidSandwich a b hab d hd).gap = (b - a) / d`. -/
theorem gap_intervalTrapezoidSandwich (a b : ℝ) (hab : a < b) (d : ℕ) (hd : 1 ≤ d) :
    (intervalTrapezoidSandwich a b hab d hd).gap = (b - a) / (d : ℝ) := by
  rw [AdmissibleSandwich.gap_eq_sub]; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [intervalTrapezoidSandwich, compactlySupportedToFun_apply]
  rw [integral_trapezoidBump, integral_trapezoidBump]; field_simp; ring

/-- **Closed `0`-Binder Evaluation for `unitaryWeylDim` and `unitaryMinRootGap`**: exact
evaluations on `U(2)` and `U(3)`, including `ρ`-multiple sharpness `27 = 3 ^ 3`. -/
theorem unitaryWeylDim_eval_rank_two_three :
    unitaryWeylDim ![(3 : ℤ), 1] = 3 ∧ unitaryMinRootGap ![(3 : ℤ), 1] = 3 ∧
    unitaryWeylDim ![(4 : ℤ), 2, 0] = 27 ∧ unitaryMinRootGap ![(4 : ℤ), 2, 0] = 3 ∧
    unitaryWeylDim ![(5 : ℤ), 2, 0] = 42 ∧
    (unitaryMinRootGap ![(5 : ℤ), 2, 0] : ℝ) ^ ((3 : ℕ).choose 2) = 27 := by
  have hs2 : simpleRootPairs 2 = {(0, 1)} := by decide
  have hs3 : simpleRootPairs 3 = {(0, 1), (1, 2)} := by decide
  have h6 : unitaryMinRootGap ![(5 : ℤ), 2, 0] = 3 := by
    unfold unitaryMinRootGap; rw [dite_eq_left (by rw [hs3]; simp)]; simp [hs3]
  exact ⟨by rw [unitaryWeylDim_rank_two]; norm_num,
    by unfold unitaryMinRootGap; rw [dite_eq_left (by rw [hs2]; simp)]; simp [hs2],
    by rw [unitaryWeylDim_rank_three]; norm_num,
    by unfold unitaryMinRootGap; rw [dite_eq_left (by rw [hs3]; simp)]; simp [hs3],
    by rw [unitaryWeylDim_rank_three]; norm_num, by rw [h6]; norm_num [Nat.choose]⟩

private lemma int_cases_of_mul_self_le_one {x : ℤ} (h : x * x ≤ 1) : x = -1 ∨ x = 0 ∨ x = 1 := by
  have : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega

private noncomputable def unitaryInt2Equiv : Matrix.unitaryGroup (Fin 2) ℤ ≃ Bool × Bool × Bool :=
  let toF : Matrix.unitaryGroup (Fin 2) ℤ → Bool × Bool × Bool := fun g ↦
    (decide (g 0 0 = 0), decide (if g 0 0 = 0 then g 1 0 = 1 else g 0 0 = 1),
      decide (if g 0 0 = 0 then g 0 1 = 1 else g 1 1 = 1))
  let ofF : Bool × Bool × Bool → Matrix.unitaryGroup (Fin 2) ℤ := fun ⟨sw, s₁, s₂⟩ ↦
    ⟨if sw then !![0, if s₂ then 1 else -1; if s₁ then 1 else -1, 0]
      else !![if s₁ then 1 else -1, 0; 0, if s₂ then 1 else -1], by
      rw [Matrix.mem_unitaryGroup_iff]
      cases sw <;> cases s₁ <;> cases s₂ <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two])⟩
  { toFun := toF, invFun := ofF
    left_inv := fun g ↦ by
      have hunit := Matrix.UnitaryGroup.star_mul_self g
      have h00 := congrFun (congrFun hunit 0) 0; have h11 := congrFun (congrFun hunit 1) 1
      have h01 := congrFun (congrFun hunit 0) 1
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Fin.sum_univ_two,
        star_trivial] at h00 h11 h01
      have ha := int_cases_of_mul_self_le_one (x := g 0 0) (by nlinarith)
      have hc := int_cases_of_mul_self_le_one (x := g 1 0) (by nlinarith)
      have hb := int_cases_of_mul_self_le_one (x := g 0 1) (by nlinarith)
      have hd := int_cases_of_mul_self_le_one (x := g 1 1) (by nlinarith)
      rcases ha with ha | ha | ha <;> rcases hc with hc | hc | hc <;>
        (simp only [ha, hc] at h00; first | (exfalso; omega) |
          (rcases hb with hb | hb | hb <;> rcases hd with hd | hd | hd <;>
            (simp only [ha, hb, hc, hd] at h11 h01; first | (exfalso; omega) |
              (ext i j; fin_cases i <;> fin_cases j <;> simp [toF, ofF, ha, hb, hc, hd]))))
    right_inv := fun ⟨sw, s₁, s₂⟩ ↦ by cases sw <;> cases s₁ <;> cases s₂ <;> decide }

/-- **Closed `0`-Binder Evaluation for Principal Congruence Unitary Subgroups**: on `U_2(ℤ)`
(order `8`), `K(3) = ⊥` has index `8` and `congruenceQuotientVol (1 / 4) ⊤ K(3) = 2`. -/
theorem principalCongruenceUnitary_int_level_three_eval :
    Nat.card (Matrix.unitaryGroup (Fin 2) ℤ) = 8 ∧
    principalCongruenceUnitary 2 (Int.castRingHom (ZMod 3)) = ⊥ ∧
    (principalCongruenceUnitary 2 (Int.castRingHom (ZMod 3))).relIndex ⊤ = 8 ∧
    congruenceQuotientVol (1 / 4 : ℝ) ⊤
      (principalCongruenceUnitary 2 (Int.castRingHom (ZMod 3))) = 2 := by
  have hcard : Nat.card (Matrix.unitaryGroup (Fin 2) ℤ) = 8 := by
    rw [Nat.card_congr unitaryInt2Equiv, Nat.card_eq_fintype_card]; decide
  have hbot := principalCongruenceUnitary_int_eq_bot 2 3 (by norm_num)
  have hidx : (principalCongruenceUnitary 2 (Int.castRingHom (ZMod 3))).relIndex ⊤ = 8 := by
    rw [Subgroup.relIndex_top_right, hbot, Subgroup.index_bot, hcard]
  exact ⟨hcard, hbot, hidx, by unfold congruenceQuotientVol; rw [hidx]; norm_num⟩

private noncomputable def mixedLebesgueAtomFunctional (c ε : ℝ) :
    CompactlySupportedContinuousMap ℝ ℝ →ₗ[ℝ] ℝ where
  toFun φ := c * ((∫ x, (φ x : ℝ) ∂(volume : Measure ℝ)) + ε * φ (1 / 2))
  map_add' φ ψ := by
    simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply]
    have h1 : Integrable (fun x ↦ (φ x : ℝ)) volume :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have h2 : Integrable (fun x ↦ (ψ x : ℝ)) volume :=
      ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
    rw [integral_add h1 h2]; ring
  map_smul' r φ := by
    simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, integral_const_mul]; ring

private lemma intervalTrapezoidSandwich_unit_eval (d : ℕ) (hd : 1 ≤ d) :
    (intervalTrapezoidSandwich 0 1 zero_lt_one d hd).lower (1 / 2) = 1 ∧
    (intervalTrapezoidSandwich 0 1 zero_lt_one d hd).upper (1 / 2) = 1 ∧
    (∫ x, ((intervalTrapezoidSandwich 0 1 zero_lt_one d hd).lower x : ℝ) ∂volume) ≤ 1 ∧
    1 ≤ (∫ x, ((intervalTrapezoidSandwich 0 1 zero_lt_one d hd).upper x : ℝ) ∂volume) := by
  have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hδp : (0 : ℝ) < (1 - 0 : ℝ) / (2 * (d : ℝ)) := by rw [sub_zero]; positivity
  have hδle : (1 - 0 : ℝ) / (2 * (d : ℝ)) ≤ 1 / 2 := by
    rw [sub_zero, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact ⟨by rw [intervalTrapezoidSandwich_lower_apply,
      unitRamp_eq_one_of_le (by linarith) (by linarith),
      unitRamp_eq_zero_of_le (by linarith) (by linarith), sub_zero],
    by rw [intervalTrapezoidSandwich_upper_apply, unitRamp_eq_one_of_le (by linarith) (by norm_num),
      unitRamp_eq_zero_of_le (by linarith) (by norm_num), sub_zero],
    by dsimp only [intervalTrapezoidSandwich]; rw [integral_trapezoidBump]; linarith,
    by dsimp only [intervalTrapezoidSandwich]; rw [integral_trapezoidBump]; linarith⟩

/-- **Closed `0`-Binder Rank-2 Realization of `quantitative_sauvageot_dimension_match`**: on
`U_2(ℤ)` at level `N = 16` with matching rank-`2` weight `wt = ![3, 1]` (`D* = 6`, `m(wt) = 3`),
the explicit mixed Lebesgue-plus-atom functional `I φ = D* * (∫ φ dx + (1 / 2304) * φ (1 / 2))`
brackets `D ≠ D*` across every trapezoidal sandwich and yields `|D / D* - 1| ≤ 1 / 16`. -/
theorem quantitative_sauvageot_dimension_match_int_level_sixteen :
    let K16 := principalCongruenceUnitary 2 (Int.castRingHom (ZMod 16))
    let wt : Fin 2 → ℤ := ![(3 : ℤ), 1]
    let D_star : ℝ := plancherelMainDim (1 / 4 : ℝ) ⊤ K16 wt
    D_star = 6 ∧ unitaryMinRootGap wt = 3 ∧
    ∃ (I : CompactlySupportedContinuousMap ℝ ℝ →ₗ[ℝ] ℝ) (D : ℝ),
      (∀ φ : CompactlySupportedContinuousMap ℝ ℝ,
        I φ = D_star * ((∫ x, (φ x : ℝ) ∂(volume : Measure ℝ)) + ((1 : ℝ) / 2304) * φ (1 / 2))) ∧
      (∀ d : ℕ, (hd : 1 ≤ d) →
        I (intervalTrapezoidSandwich 0 1 zero_lt_one d hd).lower ≤ D ∧
        D ≤ I (intervalTrapezoidSandwich 0 1 zero_lt_one d hd).upper) ∧
      D ≠ D_star ∧ |D / D_star - 1| ≤ (1 : ℝ) / 16 := by
  intro K16 wt D_star
  have hidx : K16.relIndex ⊤ = 8 := by
    dsimp only [K16]
    rw [Subgroup.relIndex_top_right, principalCongruenceUnitary_int_eq_bot 2 16 (by norm_num),
      Subgroup.index_bot, principalCongruenceUnitary_int_level_three_eval.1]
  have hD_star : D_star = 6 := by
    dsimp only [D_star, plancherelMainDim, congruenceQuotientVol]
    rw [hidx, unitaryWeylDim_eval_rank_two_three.1]; norm_num
  have hgap3 : unitaryMinRootGap wt = 3 := unitaryWeylDim_eval_rank_two_three.2.1
  let I := mixedLebesgueAtomFunctional D_star (1 / 2304)
  let D : ℝ := D_star * (1 + (1 : ℝ) / 2304)
  have hbrack : ∀ d : ℕ, (hd : 1 ≤ d) →
      I (intervalTrapezoidSandwich 0 1 zero_lt_one d hd).lower ≤ D ∧
      D ≤ I (intervalTrapezoidSandwich 0 1 zero_lt_one d hd).upper := fun d hd ↦ by
    obtain ⟨hml, hmu, hil, hiu⟩ := intervalTrapezoidSandwich_unit_eval d hd
    dsimp only [I, mixedLebesgueAtomFunctional, LinearMap.coe_mk, AddHom.coe_mk, D]
    exact ⟨by rw [hml, mul_one, hD_star]; linarith, by rw [hmu, mul_one, hD_star]; linarith⟩
  have hrem : ∀ (φ : CompactlySupportedContinuousMap ℝ ℝ) (d : ℕ), 1 ≤ d → φ (1 / 2) = 1 →
      |I φ - D_star * ∫ x, compactlySupportedToFun ℝ φ x ∂volume| ≤
        1 * (d : ℝ) ^ (1 : ℝ) * (16 : ℝ) ^ (-(2 : ℝ)) *
          (unitaryMinRootGap wt : ℝ) ^ (-(2 : ℝ)) * D_star := fun φ d hd hmid ↦ by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [I, mixedLebesgueAtomFunctional, LinearMap.coe_mk, AddHom.coe_mk,
      compactlySupportedToFun_apply]
    rw [hmid, mul_one, show D_star * ((∫ x, (φ x : ℝ) ∂volume) + 1 / 2304) -
        D_star * (∫ x, (φ x : ℝ) ∂volume) = D_star / 2304 by ring,
      abs_of_pos (by rw [hD_star]; norm_num), hgap3]; push_cast
    rw [Real.rpow_one, one_mul, mul_assoc (d : ℝ),
      show (16 : ℝ) ^ (-(2 : ℝ)) * (3 : ℝ) ^ (-(2 : ℝ)) = 1 / 2304 by norm_num, hD_star]; nlinarith
  have hmatch := quantitative_sauvageot_dimension_match
    (transform := compactlySupportedToFun ℝ) (μ := (volume : Measure ℝ))
    (g := (Set.Icc (0 : ℝ) 1).indicator 1)
    ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator measurableSet_Icc)
    (by rw [integral_indicator measurableSet_Icc]; simp) (v₀ := 1 / 4) (by norm_num)
    (K₀ := ⊤) (K_N := K16) (by omega) (N := 16) (by norm_num) (wt := wt)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [wt]) I (D := D)
    (C_app := 1) (C_orb := 1) (α := 1) (β := 1) (γ_N := 2) (γ_wt := 2)
    zero_le_one zero_le_one zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    (fun d hd ↦ by
      obtain ⟨hml, hmu, _, _⟩ := intervalTrapezoidSandwich_unit_eval d hd
      exact ⟨intervalTrapezoidSandwich 0 1 zero_lt_one d hd,
        by rw [gap_intervalTrapezoidSandwich]; simp [Real.rpow_neg_one],
        (hbrack d hd).1, (hbrack d hd).2, hrem _ d hd hml, hrem _ d hd hmu⟩)
  rw [hgap3] at hmatch; push_cast at hmatch
  rw [show ((1 : ℝ) + (2 : ℝ) ^ (1 : ℝ) * 1) * (16 : ℝ) ^ (-(1 * 2 / (1 + 1) : ℝ)) *
      (3 : ℝ) ^ (-(1 * 2 / (1 + 1) : ℝ)) = 1 / 16 by norm_num] at hmatch
  exact ⟨hD_star, hgap3, I, D, fun _ ↦ rfl, hbrack,
    by dsimp only [D]; rw [hD_star]; norm_num, hmatch⟩

/-- **Drop-One Sharpness (Orbital Decay Necessary)**: dropping positive orbital decay (`γ_N = 0`)
admits an explicit linear functional `I` bracketing `D N = 3 / 2` across degree-`d` sandwiches
with `γ_N = 0` orbital remainder, yet refutes any power-saving bound `C * N ^ (-δ)` (`δ > 0`). -/
theorem not_power_saving_without_orbital_decay :
    let D_star : ℕ → ℝ := fun _ ↦ 1
    let D : ℕ → ℝ := fun _ ↦ 3 / 2
    (∃ I : CompactlySupportedContinuousMap ℝ ℝ →ₗ[ℝ] ℝ,
      ∀ N : ℕ, 1 ≤ N → ∀ d : ℕ, 1 ≤ d →
        ∃ s : AdmissibleSandwich (compactlySupportedToFun ℝ) (volume : Measure ℝ)
          ((Set.Icc (0 : ℝ) 1).indicator 1),
          s.gap ≤ (d : ℝ) ^ (-(1 : ℝ)) ∧ I s.lower ≤ D N ∧ D N ≤ I s.upper ∧
          |I s.lower - D_star N * ∫ x, compactlySupportedToFun ℝ s.lower x ∂volume| ≤
            (1 / 2 : ℝ) * (d : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(0 : ℝ)) * D_star N ∧
          |I s.upper - D_star N * ∫ x, compactlySupportedToFun ℝ s.upper x ∂volume| ≤
            (1 / 2 : ℝ) * (d : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(0 : ℝ)) * D_star N) ∧
    ¬ ∃ (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧
      ∀ N : ℕ, 1 ≤ N → |D N / D_star N - 1| ≤ C * (N : ℝ) ^ (-δ) := by
  intro D_star D
  refine ⟨⟨mixedLebesgueAtomFunctional 1 (1 / 2), fun N _ d hd ↦ ?_⟩, ?_⟩
  · obtain ⟨hml, hmu, hil, hiu⟩ := intervalTrapezoidSandwich_unit_eval d hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hrem : ∀ φ : CompactlySupportedContinuousMap ℝ ℝ, φ (1 / 2) = 1 →
        |mixedLebesgueAtomFunctional 1 (1 / 2) φ -
          D_star N * ∫ x, compactlySupportedToFun ℝ φ x ∂volume| ≤
          (1 / 2 : ℝ) * (d : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(0 : ℝ)) * D_star N := fun φ hmid ↦ by
      simp only [mixedLebesgueAtomFunctional, LinearMap.coe_mk, AddHom.coe_mk,
        compactlySupportedToFun_apply, D_star, one_mul, hmid, mul_one, add_sub_cancel_left,
        neg_zero, Real.rpow_zero, Real.rpow_one]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    refine ⟨intervalTrapezoidSandwich 0 1 zero_lt_one d hd,
      by rw [gap_intervalTrapezoidSandwich]; simp [Real.rpow_neg_one], ?_, ?_,
      hrem _ hml, hrem _ hmu⟩
    · dsimp only [mixedLebesgueAtomFunctional, LinearMap.coe_mk, AddHom.coe_mk, D]
      rw [hml]; linarith
    · dsimp only [mixedLebesgueAtomFunctional, LinearMap.coe_mk, AddHom.coe_mk, D]
      rw [hmu]; linarith
  · rintro ⟨C, δ, hC, hδ, hbd⟩
    have hval : ∀ N : ℕ, 1 ≤ N → (1 : ℝ) / 2 ≤ C * (N : ℝ) ^ (-δ) := fun N hN ↦ by
      have h := hbd N hN; dsimp only [D, D_star] at h; norm_num at h; exact h
    by_cases hC0 : C = 0
    · have h1 := hval 1 le_rfl; rw [hC0, zero_mul] at h1; linarith
    · have h4C : 0 < 4 * C := by have : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0); positivity
      let N : ℕ := ⌊(4 * C) ^ (1 / δ)⌋₊ + 1
      have hNg : (4 * C) ^ (1 / δ) < (N : ℝ) := by
        dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
      have hNp : (0 : ℝ) < (N : ℝ) := lt_trans (Real.rpow_pos_of_pos h4C _) hNg
      have hpow : 4 * C < (N : ℝ) ^ δ :=
        (by rw [← Real.rpow_mul h4C.le, one_div_mul_cancel hδ.ne', Real.rpow_one] :
          4 * C = ((4 * C) ^ (1 / δ)) ^ δ).trans_lt
          (Real.rpow_lt_rpow (Real.rpow_nonneg h4C.le _) hNg hδ)
      have hlt : C * (N : ℝ) ^ (-δ) < 1 / 2 := by
        rw [Real.rpow_neg hNp.le, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hNp δ)]
        linarith
      linarith [hval N (Nat.succ_le_succ (Nat.zero_le _))]

/-- **Drop-One Sharpness (Continuity Set Necessary)**: on `μ = dirac 0` and `Ω = [0, 1]`, no
`C_c(ℝ, ℝ)` sandwich achieves `gap < 1`, and `|ν_N.real Ω / μ.real Ω - 1| = 1` for all `N`. -/
theorem not_dimension_match_without_continuity_set :
    let μ : Measure ℝ := Measure.dirac 0
    let Ω : Set ℝ := Set.Icc (0 : ℝ) 1
    let ν : ℕ → Measure ℝ := fun N ↦ Measure.dirac (-((1 : ℝ) / ((N : ℝ) + 1)))
    ¬ IsContinuitySet μ Ω ∧
    (¬ ∃ s : AdmissibleSandwich (compactlySupportedToFun ℝ) μ (Ω.indicator 1), s.gap < 1) ∧
    (∀ N : ℕ, |(ν N).real Ω / μ.real Ω - 1| = 1) := by
  intro μ Ω ν
  have hsh := not_exists_tight_sandwich_dirac_unitInterval
  refine ⟨by rw [isContinuitySet_iff, hsh.1]; exact one_ne_zero, hsh.2, fun N ↦ ?_⟩
  have hμ : μ.real Ω = 1 := by
    dsimp only [μ, Ω]; rw [Measure.real, Measure.dirac_apply' _ measurableSet_Icc]; simp
  have hneg : -((1 : ℝ) / ((N : ℝ) + 1)) ∉ Set.Icc (0 : ℝ) 1 := fun h ↦
    not_le.mpr (neg_lt_zero.mpr (by positivity)) h.1
  have hν : (ν N).real Ω = 0 := by
    dsimp only [ν, Ω]; rw [Measure.real, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_notMem hneg]; simp
  rw [hμ, hν]; norm_num

/-- **Drop-One Sharpness (Weight Dominance Necessary)**: `unitaryWeylDim ![0, 1] = 0` and
`unitaryWeylDim ![0, 2] = -1` for non-dominant `U(2)` weights. -/
theorem not_unitaryWeylDim_pos_without_antitone :
    ¬ Antitone ![(0 : ℤ), 1] ∧ unitaryWeylDim ![(0 : ℤ), 1] = 0 ∧
    ¬ Antitone ![(0 : ℤ), 2] ∧ unitaryWeylDim ![(0 : ℤ), 2] = -1 :=
  ⟨fun h ↦ by have := h (show (0 : Fin 2) ≤ 1 by decide); norm_num at this,
    by rw [unitaryWeylDim_rank_two]; norm_num,
    fun h ↦ by have := h (show (0 : Fin 2) ≤ 1 by decide); norm_num at this,
    by rw [unitaryWeylDim_rank_two]; norm_num⟩

/-- **Drop-One Sharpness (Congruence Cutoff `3 ≤ N` Necessary)**: at `N = 2`, `-1 ∈ K(2)` with
`-1 ≠ 1`, so `K(2) ≠ ⊥`. -/
theorem not_principalCongruenceUnitary_eq_bot_at_level_two :
    principalCongruenceUnitary 2 (Int.castRingHom (ZMod 2)) ≠ ⊥ := by
  intro hbot
  let g : Matrix.unitaryGroup (Fin 2) ℤ := ⟨-1, by rw [Matrix.mem_unitaryGroup_iff]; simp⟩
  have hg : g ∈ principalCongruenceUnitary 2 (Int.castRingHom (ZMod 2)) := by
    rw [mem_principalCongruenceUnitary_iff]; intro i j; fin_cases i <;> fin_cases j <;> decide
  rw [hbot, Subgroup.mem_bot] at hg
  have h00 := congrFun (congrFun (congrArg Subtype.val hg) 0) 0; simp [g] at h00

end TrapezoidalSandwichesAndSharpness

end PaperLib.NumberTheory.Automorphic.SauvageotPlancherel
