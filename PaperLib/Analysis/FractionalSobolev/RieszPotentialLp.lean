module

public import PaperLib.Analysis.FractionalSobolev.RieszChoquard

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.L2Space

/-!
# General `L^q`-to-`L^r` Hardy–Littlewood–Sobolev Theory for Riesz Potentials

Let `E` be a finite-dimensional real normed space of dimension `N = Module.finrank ℝ E` equipped
with its Borel `σ`-algebra and an additive Haar measure `μ`. For `0 < α < N`, `1 < q < N / α`,
and the Hardy–Littlewood–Sobolev scaling exponent `r` satisfying `r⁻¹ = q⁻¹ - α / N`, this module
develops the general `L^q(μ) → L^r(μ)` mapping theory for both the Bochner Riesz potential
`TauCeti.rieszBochner` and the classically normalized Riesz potential
`TauCeti.normalizedRieszPotential`:

1. **Normalized Riesz potential (`MeasureTheory.normalizedRieszPotential`)**:
   `I_α^{norm} g (x) = A_{N,α} ∫ y, ‖x - y‖ ^ (α - N) * g y ∂μ`, where
   `A_{N,α} = TauCeti.rieszPotentialConst N α`, with definitional unfolding, zero, nonnegativity,
   scalar
   homogeneity, `μ`-a.e. congruence, and pointwise additivity/subtractivity under integrability.
2. **General Hardy–Littlewood–Sobolev `L^q → L^r` theorems (`1 < q < N / α`)**:
   almost-everywhere integrability of `y ↦ ‖x - y‖ ^ (α - N) * g y` for `g ∈ L^q(μ)`,
   almost-everywhere linearity (`add_ae`, `sub_ae`) on `L^q(μ)`, and the `L^q → L^r` `eLpNorm`,
   `MemLp`, and `toReal` bounds for both `TauCeti.rieszBochner` and
   `MeasureTheory.normalizedRieszPotential`.
3. **Continuous linear operators on `Lp` spaces**:
   `MeasureTheory.rieszBochnerCLM` and `MeasureTheory.normalizedRieszPotentialCLM` mapping
   `Lp ℝ (ENNReal.ofReal q) μ →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ`, together with almost-everywhere
   evaluation formulas and positivity preservation.
4. **Domain-authentic non-vacuity and endpoint sharpness on `(ℝ, volume)`**:
   for `α = 1 / 2` and `g = (Metric.ball (0 : ℝ) 1).indicator 1`, `g ∈ L^{4/3}(ℝ)` maps into
   `L⁴(ℝ)` with strictly positive `L⁴` norm
   (`MeasureTheory.normalizedRieszPotential_indicator_ball_memLp_four`), while at the critical
   lower endpoint `q = 1`, `r = 2`, `g ∈ L¹(ℝ)` yet
   `normalizedRieszPotential volume (1 / 2) g ∉ L²(ℝ)`
   (`MeasureTheory.not_memLp_normalizedRieszPotential_endpoint_one`).

## Main declarations

* `MeasureTheory.normalizedRieszPotential`, `MeasureTheory.normalizedRieszPotential_def`,
  `MeasureTheory.normalizedRieszPotential_zero`, `MeasureTheory.normalizedRieszPotential_nonneg`,
  `MeasureTheory.normalizedRieszPotential_smul`, `MeasureTheory.normalizedRieszPotential_congr_ae`,
  `MeasureTheory.normalizedRieszPotential_add`, `MeasureTheory.normalizedRieszPotential_sub`.
* `MeasureTheory.ae_integrable_rieszKernel_mul_of_memLp`,
  `MeasureTheory.rieszBochner_add_ae`, `MeasureTheory.rieszBochner_sub_ae`,
  `MeasureTheory.normalizedRieszPotential_add_ae`, `MeasureTheory.normalizedRieszPotential_sub_ae`.
* `MeasureTheory.exists_eLpNorm_rieszBochner_le`, `MeasureTheory.memLp_rieszBochner_of_memLp`,
  `MeasureTheory.toReal_eLpNorm_rieszBochner_le`,
  `MeasureTheory.exists_eLpNorm_normalizedRieszPotential_le`,
  `MeasureTheory.memLp_normalizedRieszPotential_of_memLp`,
  `MeasureTheory.toReal_eLpNorm_normalizedRieszPotential_le`.
* `MeasureTheory.rieszBochnerCLM`, `MeasureTheory.rieszBochnerCLM_coeFn_ae`,
  `MeasureTheory.rieszBochnerCLM_toLp_ae`, `MeasureTheory.rieszBochnerCLM_nonneg`,
  `MeasureTheory.normalizedRieszPotentialCLM`, `MeasureTheory.normalizedRieszPotentialCLM_eq_smul`,
  `MeasureTheory.normalizedRieszPotentialCLM_apply`,
  `MeasureTheory.normalizedRieszPotentialCLM_coeFn_ae`,
  `MeasureTheory.normalizedRieszPotentialCLM_toLp_ae`,
  `MeasureTheory.normalizedRieszPotentialCLM_nonneg`.
* `MeasureTheory.normalizedRieszPotential_indicator_ball_memLp_four`,
  `MeasureTheory.normalizedRieszPotentialCLM_indicator_ball_ne_zero`,
  `MeasureTheory.not_memLp_normalizedRieszPotential_endpoint_one`.
-/

public section

noncomputable section

namespace MeasureTheory

open MeasureTheory Metric Set Module TauCeti
open scoped ENNReal NNReal

/-! ### 1. Normalized Riesz potential and basic algebraic API -/

section NormalizedRieszPotential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {α : ℝ} {g g₁ g₂ : E → ℝ} {x : E}

/-- The classically normalized Riesz potential of order `α` of `g` with respect to `μ`:
`normalizedRieszPotential μ α g x = rieszPotentialConst (Module.finrank ℝ E) α * rieszBochner μ α g
x`. -/
def normalizedRieszPotential (μ : Measure E) (α : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  rieszPotentialConst (Module.finrank ℝ E) α * rieszBochner μ α g x

/-- Unfolded formula for `normalizedRieszPotential`. -/
theorem normalizedRieszPotential_def (μ : Measure E) (α : ℝ) (g : E → ℝ) (x : E) :
    normalizedRieszPotential μ α g x =
      rieszPotentialConst (Module.finrank ℝ E) α * rieszBochner μ α g x := by
  rfl

@[simp, grind =]
theorem normalizedRieszPotential_zero (μ : Measure E) (α : ℝ) (x : E) :
    normalizedRieszPotential μ α 0 x = 0 := by
  simp [normalizedRieszPotential_def]

/-- If `0 < α < finrank ℝ E` and `0 ≤ g` almost everywhere, then
`0 ≤ normalizedRieszPotential μ α g x` for every `x`. -/
theorem normalizedRieszPotential_nonneg (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : ∀ᵐ y ∂μ, 0 ≤ g y) (x : E) :
    0 ≤ normalizedRieszPotential μ α g x := by
  rw [normalizedRieszPotential_def]
  exact mul_nonneg (rieszPotentialConst_pos hα₀ hαN).le (rieszBochner_nonneg hg x)

/-- Scalar homogeneity of `normalizedRieszPotential`. -/
@[simp, grind =]
theorem normalizedRieszPotential_smul (c : ℝ) (g : E → ℝ) (x : E) :
    normalizedRieszPotential μ α (c • g) x = c * normalizedRieszPotential μ α g x := by
  simp only [normalizedRieszPotential_def, rieszBochner_smul]
  ring

/-- Functions agreeing `μ`-almost everywhere have identical normalized Riesz potentials. -/
theorem normalizedRieszPotential_congr_ae (h : g₁ =ᵐ[μ] g₂) (x : E) :
    normalizedRieszPotential μ α g₁ x = normalizedRieszPotential μ α g₂ x := by
  simp only [normalizedRieszPotential_def, rieszBochner_congr_ae h x]

/-- Pointwise additivity of `normalizedRieszPotential` under integrability of both summands. -/
theorem normalizedRieszPotential_add
    (h₁ : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g₁ y) μ)
    (h₂ : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g₂ y) μ) :
    normalizedRieszPotential μ α (g₁ + g₂) x =
      normalizedRieszPotential μ α g₁ x + normalizedRieszPotential μ α g₂ x := by
  simp only [normalizedRieszPotential_def, rieszBochner_add h₁ h₂, mul_add]

/-- Pointwise subtractivity of `normalizedRieszPotential` under integrability of both terms. -/
theorem normalizedRieszPotential_sub
    (h₁ : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g₁ y) μ)
    (h₂ : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g₂ y) μ) :
    normalizedRieszPotential μ α (g₁ - g₂) x =
      normalizedRieszPotential μ α g₁ x - normalizedRieszPotential μ α g₂ x := by
  have hsub : rieszBochner μ α (g₁ - g₂) x = rieszBochner μ α g₁ x - rieszBochner μ α g₂ x := by
    simp only [rieszBochner_def, Pi.sub_apply, mul_sub]
    exact integral_sub h₁ h₂
  simp only [normalizedRieszPotential_def, hsub, mul_sub]

end NormalizedRieszPotential

/-! ### 2. General Hardy–Littlewood–Sobolev `L^q → L^r` theory -/

section GeneralHLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {α q r : ℝ} {g g₁ g₂ : E → ℝ}

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma enorm_rieszKernel_mul_le (x y : E) :
    ‖‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y‖ₑ ≤
      ‖x - y‖ₑ ^ (α - (finrank ℝ E : ℝ)) * ‖g y‖ₑ := by
  rw [eNorm_mul]
  gcongr
  rw [← eNorm_norm (x - y)]
  rcases lt_or_ge (α - (finrank ℝ E : ℝ)) 0 with hγ | hγ
  · rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
    · rw [← h0, eNorm_zero, ENNReal.zero_rpow_of_neg hγ]
      exact le_top
    · rw [Real.eNorm_of_nonneg (by positivity), Real.eNorm_of_nonneg hpos.le,
        ENNReal.ofReal_rpow_of_pos hpos]
  · exact (Real.eNorm_rpow_of_nonneg (norm_nonneg _) hγ).le

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] [μ.IsAddHaarMeasure] in
private lemma r_pos_of_hls (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ)) : 0 < r := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  have hqα : q * α < finrank ℝ E := (lt_div_iff₀ hα₀).mp hqN
  have hinv_eq : r⁻¹ = ((finrank ℝ E : ℝ) - q * α) / (q * (finrank ℝ E : ℝ)) := by
    rw [hqr]
    field_simp [hq₀.ne', hN.ne']
  have hinv_pos : 0 < r⁻¹ := by
    rw [hinv_eq]
    exact div_pos (sub_pos.mpr hqα) (mul_pos hq₀ hN)
  exact inv_pos.mp hinv_pos

private lemma eLpNorm_rieszPotential_lt_top_of_memLp
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    (hg : MemLp g (ENNReal.ofReal q) μ) :
    eLpNorm (rieszPotential μ α g) (ENNReal.ofReal r) μ < ∞ := by
  have hr₀ : 0 < r := r_pos_of_hls hα₀ hαN hq₁ hqN hqr
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  set qNN : ℝ≥0 := Real.toNNReal q
  set rNN : ℝ≥0 := Real.toNNReal r
  have hq_coe : (qNN : ℝ) = q := Real.coe_toNNReal q hq₀.le
  have hr_coe : (rNN : ℝ) = r := Real.coe_toNNReal r hr₀.le
  have hqNN_gt : (1 : ℝ≥0) < qNN := by exact_mod_cast hq_coe.symm ▸ hq₁
  have hqrNN : (rNN : ℝ)⁻¹ = (qNN : ℝ)⁻¹ - α / (finrank ℝ E : ℝ) := by
    rw [hr_coe, hq_coe, hqr]
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszPotential_le (F := ℝ) μ hα₀ hqNN_gt hqrNN
  have hle : eLpNorm (rieszPotential μ α g) (ENNReal.ofReal r) μ ≤
      (C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) μ := by
    simpa only [ENNReal.ofReal] using hC g
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)

private lemma ae_rieszPotential_lt_top_of_memLp
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hg : MemLp g (ENNReal.ofReal q) μ) :
    ∀ᵐ x ∂μ, rieszPotential μ α g x < ∞ := by
  set r : ℝ := (q⁻¹ - α / (finrank ℝ E : ℝ))⁻¹
  have hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ) := inv_inv _
  have hr₀ : 0 < r := r_pos_of_hls hα₀ hαN hq₁ hqN hqr
  have hlt := eLpNorm_rieszPotential_lt_top_of_memLp hα₀ hαN hq₁ hqN hqr hg
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr₀).ne'
  have hpot_meas : AEMeasurable (rieszPotential μ α g) μ :=
    aemeasurable_rieszPotential (α := α) hg.aestronglyMeasurable.eNorm
  have hlin_lt : ∫⁻ x, ‖rieszPotential μ α g x‖ₑ ^ (ENNReal.ofReal r).toReal ∂μ < ∞ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hr_ne0 ENNReal.ofReal_ne_top
      hpot_meas.aestronglyMeasurable).mp hlt
  have hae := ae_lt_top' (hpot_meas.pow_const _) hlin_lt.ne
  filter_upwards [hae] with x hx
  have hr_toReal : 0 < (ENNReal.ofReal r).toReal := by
    rwa [ENNReal.toReal_ofReal hr₀.le]
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos hr_toReal] at hx
  exact hx.false

/-- For `0 < α < finrank ℝ E`, `1 < q < finrank ℝ E / α`, and `g ∈ L^q(μ)`, the Riesz kernel
product `y ↦ ‖x - y‖ ^ (α - finrank ℝ E) * g y` is Bochner integrable for `μ`-almost every `x`. -/
theorem ae_integrable_rieszKernel_mul_of_memLp
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hg : MemLp g (ENNReal.ofReal q) μ) :
    ∀ᵐ x ∂μ, Integrable (fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y) μ := by
  filter_upwards [ae_rieszPotential_lt_top_of_memLp hα₀ hαN hq₁ hqN hg] with x hx
  have hk : Measurable fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) := by fun_prop
  refine ⟨hk.aestronglyMeasurable.mul hg.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  rw [rieszPotential_def] at hx
  exact (lintegral_mono fun y ↦ enorm_rieszKernel_mul_le x y).trans_lt hx

/-- Almost-everywhere additivity of `rieszBochner` on `L^q(μ)` (`1 < q < finrank ℝ E / α`). -/
theorem rieszBochner_add_ae (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hg₁ : MemLp g₁ (ENNReal.ofReal q) μ) (hg₂ : MemLp g₂ (ENNReal.ofReal q) μ) :
    rieszBochner μ α (g₁ + g₂) =ᵐ[μ] rieszBochner μ α g₁ + rieszBochner μ α g₂ := by
  filter_upwards [ae_integrable_rieszKernel_mul_of_memLp hα₀ hαN hq₁ hqN hg₁,
    ae_integrable_rieszKernel_mul_of_memLp hα₀ hαN hq₁ hqN hg₂] with x hx₁ hx₂
  exact rieszBochner_add hx₁ hx₂

/-- Almost-everywhere subtractivity of `rieszBochner` on `L^q(μ)` (`1 < q < finrank ℝ E / α`). -/
theorem rieszBochner_sub_ae (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hg₁ : MemLp g₁ (ENNReal.ofReal q) μ) (hg₂ : MemLp g₂ (ENNReal.ofReal q) μ) :
    rieszBochner μ α (g₁ - g₂) =ᵐ[μ] rieszBochner μ α g₁ - rieszBochner μ α g₂ := by
  filter_upwards [ae_integrable_rieszKernel_mul_of_memLp hα₀ hαN hq₁ hqN hg₁,
    ae_integrable_rieszKernel_mul_of_memLp hα₀ hαN hq₁ hqN hg₂] with x hx₁ hx₂
  simp only [rieszBochner_def, Pi.sub_apply, mul_sub]
  exact integral_sub hx₁ hx₂

/-- Almost-everywhere additivity of `normalizedRieszPotential` on `L^q(μ)`
(`1 < q < finrank ℝ E / α`). -/
theorem normalizedRieszPotential_add_ae (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hg₁ : MemLp g₁ (ENNReal.ofReal q) μ) (hg₂ : MemLp g₂ (ENNReal.ofReal q) μ) :
    normalizedRieszPotential μ α (g₁ + g₂) =ᵐ[μ]
      normalizedRieszPotential μ α g₁ + normalizedRieszPotential μ α g₂ := by
  filter_upwards [ae_integrable_rieszKernel_mul_of_memLp hα₀ hαN hq₁ hqN hg₁,
    ae_integrable_rieszKernel_mul_of_memLp hα₀ hαN hq₁ hqN hg₂] with x hx₁ hx₂
  exact normalizedRieszPotential_add hx₁ hx₂

/-- Almost-everywhere subtractivity of `normalizedRieszPotential` on `L^q(μ)`
(`1 < q < finrank ℝ E / α`). -/
theorem normalizedRieszPotential_sub_ae (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hg₁ : MemLp g₁ (ENNReal.ofReal q) μ) (hg₂ : MemLp g₂ (ENNReal.ofReal q) μ) :
    normalizedRieszPotential μ α (g₁ - g₂) =ᵐ[μ]
      normalizedRieszPotential μ α g₁ - normalizedRieszPotential μ α g₂ := by
  filter_upwards [ae_integrable_rieszKernel_mul_of_memLp hα₀ hαN hq₁ hqN hg₁,
    ae_integrable_rieszKernel_mul_of_memLp hα₀ hαN hq₁ hqN hg₂] with x hx₁ hx₂
  exact normalizedRieszPotential_sub hx₁ hx₂

/-- **General Hardy–Littlewood–Sobolev inequality for `rieszBochner`**: for
`0 < α < finrank ℝ E`, `1 < q < finrank ℝ E / α`, and `r⁻¹ = q⁻¹ - α / finrank ℝ E`,
there exists `C > 0` depending only on `μ`, `α`, and `q` such that
`eLpNorm (rieszBochner μ α g) (ENNReal.ofReal r) μ ≤`
`  ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) μ`
for every `g : E → ℝ`. -/
theorem exists_eLpNorm_rieszBochner_le (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : E → ℝ,
      eLpNorm (rieszBochner μ α g) (ENNReal.ofReal r) μ ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) μ := by
  have hr₀ : 0 < r := r_pos_of_hls hα₀ hαN hq₁ hqN hqr
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  set qNN : ℝ≥0 := Real.toNNReal q
  set rNN : ℝ≥0 := Real.toNNReal r
  have hq_coe : (qNN : ℝ) = q := Real.coe_toNNReal q hq₀.le
  have hr_coe : (rNN : ℝ) = r := Real.coe_toNNReal r hr₀.le
  have hqNN_gt : (1 : ℝ≥0) < qNN := by exact_mod_cast hq_coe.symm ▸ hq₁
  have hqrNN : (rNN : ℝ)⁻¹ = (qNN : ℝ)⁻¹ - α / (finrank ℝ E : ℝ) := by
    rw [hr_coe, hq_coe, hqr]
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_integral_norm_sub_rpow_smul_le (G := ℝ) μ hα₀ hqNN_gt hqrNN
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun g ↦ ?_⟩
  have hfun : rieszBochner μ α g =
      fun x ↦ ∫ y : E, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) • g y ∂μ :=
    funext fun x ↦ by rw [rieszBochner_def]; simp_rw [smul_eq_mul]
  calc eLpNorm (rieszBochner μ α g) (ENNReal.ofReal r) μ
      = eLpNorm (fun x ↦ ∫ y : E, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) • g y ∂μ)
          (rNN : ℝ≥0∞) μ := by rw [hfun]; rfl
    _ ≤ (C₀ : ℝ≥0∞) * eLpNorm g (qNN : ℝ≥0∞) μ := hC₀ g
    _ ≤ ENNReal.ofReal ((C₀ : ℝ) + 1) * eLpNorm g (ENNReal.ofReal q) μ := by
        have hC_le : (C₀ : ℝ≥0∞) ≤ ENNReal.ofReal ((C₀ : ℝ) + 1) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have hq_eq : (qNN : ℝ≥0∞) = ENNReal.ofReal q := rfl
        rw [hq_eq]
        gcongr

/-- If `g ∈ L^q(μ)` with `0 < α < finrank ℝ E`, `1 < q < finrank ℝ E / α`, and
`r⁻¹ = q⁻¹ - α / finrank ℝ E`, then `rieszBochner μ α g ∈ L^r(μ)`. -/
theorem memLp_rieszBochner_of_memLp (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    (hg : MemLp g (ENNReal.ofReal q) μ) :
    MemLp (rieszBochner μ α g) (ENNReal.ofReal r) μ := by
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_rieszBochner_le (μ := μ) hα₀ hαN hq₁ hqN hqr
  exact (hC g).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

/-- Real-valued `L^q → L^r` Hardy–Littlewood–Sobolev norm bound for `rieszBochner` on `MemLp`
functions. -/
theorem toReal_eLpNorm_rieszBochner_le (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : E → ℝ, MemLp g (ENNReal.ofReal q) μ →
      (eLpNorm (rieszBochner μ α g) (ENNReal.ofReal r) μ).toReal ≤
        C * (eLpNorm g (ENNReal.ofReal q) μ).toReal := by
  obtain ⟨C, hC₀, hC⟩ := exists_eLpNorm_rieszBochner_le (μ := μ) hα₀ hαN hq₁ hqN hqr
  refine ⟨C, hC₀, fun g hg ↦ ?_⟩
  have hfin : ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top
  calc (eLpNorm (rieszBochner μ α g) (ENNReal.ofReal r) μ).toReal
      ≤ (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) μ).toReal :=
        ENNReal.toReal_mono hfin (hC g)
    _ = C * (eLpNorm g (ENNReal.ofReal q) μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀.le]

/-- **General Hardy–Littlewood–Sobolev inequality for `normalizedRieszPotential`**: for
`0 < α < finrank ℝ E`, `1 < q < finrank ℝ E / α`, and `r⁻¹ = q⁻¹ - α / finrank ℝ E`,
there exists `C > 0` depending only on `μ`, `α`, and `q` such that
`eLpNorm (normalizedRieszPotential μ α g) (ENNReal.ofReal r) μ ≤`
`  ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) μ`
for every `g : E → ℝ`. -/
theorem exists_eLpNorm_normalizedRieszPotential_le (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : E → ℝ,
      eLpNorm (normalizedRieszPotential μ α g) (ENNReal.ofReal r) μ ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) μ := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_eLpNorm_rieszBochner_le (μ := μ) hα₀ hαN hq₁ hqN hqr
  set A : ℝ := rieszPotentialConst (finrank ℝ E) α
  have hA : 0 < A := rieszPotentialConst_pos hα₀ hαN
  refine ⟨A * C₀, mul_pos hA hC₀, fun g ↦ ?_⟩
  have hfun : normalizedRieszPotential μ α g = A • rieszBochner μ α g :=
    funext fun x ↦ normalizedRieszPotential_def μ α g x
  calc eLpNorm (normalizedRieszPotential μ α g) (ENNReal.ofReal r) μ
      = ‖A‖ₑ * eLpNorm (rieszBochner μ α g) (ENNReal.ofReal r) μ := by
        rw [hfun, eLpNorm_const_smul]
    _ = ENNReal.ofReal A * eLpNorm (rieszBochner μ α g) (ENNReal.ofReal r) μ := by
        rw [Real.eNorm_of_nonneg hA.le]
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal C₀ * eLpNorm g (ENNReal.ofReal q) μ) := by
        gcongr
        exact hC g
    _ = ENNReal.ofReal (A * C₀) * eLpNorm g (ENNReal.ofReal q) μ := by
        rw [← mul_assoc, ENNReal.ofReal_mul hA.le]

/-- If `g ∈ L^q(μ)` with `0 < α < finrank ℝ E`, `1 < q < finrank ℝ E / α`, and
`r⁻¹ = q⁻¹ - α / finrank ℝ E`, then `normalizedRieszPotential μ α g ∈ L^r(μ)`. -/
theorem memLp_normalizedRieszPotential_of_memLp (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    (hg : MemLp g (ENNReal.ofReal q) μ) :
    MemLp (normalizedRieszPotential μ α g) (ENNReal.ofReal r) μ := by
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_normalizedRieszPotential_le (μ := μ) hα₀ hαN hq₁ hqN hqr
  exact (hC g).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

/-- Real-valued `L^q → L^r` Hardy–Littlewood–Sobolev norm bound for `normalizedRieszPotential` on
`MemLp` functions. -/
theorem toReal_eLpNorm_normalizedRieszPotential_le (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : E → ℝ, MemLp g (ENNReal.ofReal q) μ →
      (eLpNorm (normalizedRieszPotential μ α g) (ENNReal.ofReal r) μ).toReal ≤
        C * (eLpNorm g (ENNReal.ofReal q) μ).toReal := by
  obtain ⟨C, hC₀, hC⟩ := exists_eLpNorm_normalizedRieszPotential_le (μ := μ) hα₀ hαN hq₁ hqN hqr
  refine ⟨C, hC₀, fun g hg ↦ ?_⟩
  have hfin : ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top
  calc (eLpNorm (normalizedRieszPotential μ α g) (ENNReal.ofReal r) μ).toReal
      ≤ (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) μ).toReal :=
        ENNReal.toReal_mono hfin (hC g)
    _ = C * (eLpNorm g (ENNReal.ofReal q) μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀.le]

end GeneralHLS

/-! ### 3. Continuous linear operators on `Lp` spaces -/

section RieszPotentialCLM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {α q r : ℝ}

/-- The unnormalized Bochner Riesz potential as a bounded linear operator
`Lp ℝ (ENNReal.ofReal q) μ →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ` for `0 < α < finrank ℝ E`,
`1 < q < finrank ℝ E / α`, and `r⁻¹ = q⁻¹ - α / finrank ℝ E`. -/
def rieszBochnerCLM (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)] :
    Lp ℝ (ENNReal.ofReal q) μ →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ :=
  let hspec := toReal_eLpNorm_rieszBochner_le (μ := μ) hα₀ hαN hq₁ hqN hqr
  let C := hspec.choose
  LinearMap.mkContinuous
    { toFun := fun g ↦
        (memLp_rieszBochner_of_memLp hα₀ hαN hq₁ hqN hqr (Lp.memLp g)).toLp
          (rieszBochner μ α g)
      map_add' := fun g₁ g₂ ↦ by
        refine Lp.ext ?_
        have hmem_sum := memLp_rieszBochner_of_memLp hα₀ hαN hq₁ hqN hqr (Lp.memLp (g₁ + g₂))
        have hmem₁ := memLp_rieszBochner_of_memLp hα₀ hαN hq₁ hqN hqr (Lp.memLp g₁)
        have hmem₂ := memLp_rieszBochner_of_memLp hα₀ hαN hq₁ hqN hqr (Lp.memLp g₂)
        filter_upwards [hmem_sum.coeFn_toLp, Lp.coeFn_add (hmem₁.toLp _) (hmem₂.toLp _),
          hmem₁.coeFn_toLp, hmem₂.coeFn_toLp,
          rieszBochner_add_ae hα₀ hαN hq₁ hqN (Lp.memLp g₁) (Lp.memLp g₂)] with x
          hx_sum hx_lp hx₁ hx₂ hx_add
        rw [hx_sum, hx_lp, Pi.add_apply, hx₁, hx₂,
          rieszBochner_congr_ae (Lp.coeFn_add g₁ g₂) x, hx_add, Pi.add_apply]
      map_smul' := fun c g ↦ by
        refine Lp.ext ?_
        have hmem_smul := memLp_rieszBochner_of_memLp hα₀ hαN hq₁ hqN hqr (Lp.memLp (c • g))
        have hmem := memLp_rieszBochner_of_memLp hα₀ hαN hq₁ hqN hqr (Lp.memLp g)
        filter_upwards [hmem_smul.coeFn_toLp, Lp.coeFn_smul c (hmem.toLp _),
          hmem.coeFn_toLp] with x hx_smul hx_lp hx
        rw [RingHom.id_apply, hx_smul, hx_lp, Pi.smul_apply, smul_eq_mul, hx,
          rieszBochner_congr_ae (Lp.coeFn_smul c g) x, rieszBochner_smul] }
    C
    (fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact hspec.choose_spec.2 g (Lp.memLp g))

/-- Almost-everywhere evaluation of `rieszBochnerCLM` equals `rieszBochner` on representatives. -/
theorem rieszBochnerCLM_coeFn_ae (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
    (g : Lp ℝ (ENNReal.ofReal q) μ) :
    (rieszBochnerCLM hα₀ hαN hq₁ hqN hqr g : E → ℝ) =ᵐ[μ] rieszBochner μ α g :=
  (memLp_rieszBochner_of_memLp hα₀ hαN hq₁ hqN hqr (Lp.memLp g)).coeFn_toLp

/-- Almost-everywhere evaluation of `rieszBochnerCLM` on `hg.toLp g`. -/
theorem rieszBochnerCLM_toLp_ae (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
    {g : E → ℝ} (hg : MemLp g (ENNReal.ofReal q) μ) :
    (rieszBochnerCLM hα₀ hαN hq₁ hqN hqr (hg.toLp g) : E → ℝ) =ᵐ[μ] rieszBochner μ α g := by
  filter_upwards [rieszBochnerCLM_coeFn_ae hα₀ hαN hq₁ hqN hqr (hg.toLp g)] with x hx
  rw [hx, rieszBochner_congr_ae hg.coeFn_toLp x]

/-- `rieszBochnerCLM` preserves almost-everywhere nonnegativity. -/
theorem rieszBochnerCLM_nonneg (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
    {g : Lp ℝ (ENNReal.ofReal q) μ} (hg : ∀ᵐ x ∂μ, 0 ≤ g x) :
    ∀ᵐ x ∂μ, 0 ≤ (rieszBochnerCLM hα₀ hαN hq₁ hqN hqr g : E → ℝ) x := by
  filter_upwards [rieszBochnerCLM_coeFn_ae hα₀ hαN hq₁ hqN hqr g] with x hx
  rw [hx]
  exact rieszBochner_nonneg hg x

/-- The normalized Riesz potential as a bounded linear operator
`Lp ℝ (ENNReal.ofReal q) μ →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ` for `0 < α < finrank ℝ E`,
`1 < q < finrank ℝ E / α`, and `r⁻¹ = q⁻¹ - α / finrank ℝ E`. -/
def normalizedRieszPotentialCLM (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)] :
    Lp ℝ (ENNReal.ofReal q) μ →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ :=
  (rieszPotentialConst (finrank ℝ E) α) • rieszBochnerCLM hα₀ hαN hq₁ hqN hqr

/-- `normalizedRieszPotentialCLM` equals `rieszPotentialConst (finrank ℝ E) α • rieszBochnerCLM`. -/
theorem normalizedRieszPotentialCLM_eq_smul (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)] :
    normalizedRieszPotentialCLM (μ := μ) hα₀ hαN hq₁ hqN hqr =
      (rieszPotentialConst (finrank ℝ E) α) • rieszBochnerCLM hα₀ hαN hq₁ hqN hqr := by
  rfl

@[simp]
theorem normalizedRieszPotentialCLM_apply (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
    (g : Lp ℝ (ENNReal.ofReal q) μ) :
    normalizedRieszPotentialCLM hα₀ hαN hq₁ hqN hqr g =
      (rieszPotentialConst (finrank ℝ E) α) • rieszBochnerCLM hα₀ hαN hq₁ hqN hqr g := by
  rfl

/-- Almost-everywhere evaluation of `normalizedRieszPotentialCLM` equals `normalizedRieszPotential`
on representatives. -/
theorem normalizedRieszPotentialCLM_coeFn_ae (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
    (g : Lp ℝ (ENNReal.ofReal q) μ) :
    (normalizedRieszPotentialCLM hα₀ hαN hq₁ hqN hqr g : E → ℝ) =ᵐ[μ]
      normalizedRieszPotential μ α g := by
  have hsmul := Lp.coeFn_smul (rieszPotentialConst (finrank ℝ E) α)
    (rieszBochnerCLM hα₀ hαN hq₁ hqN hqr g)
  filter_upwards [hsmul, rieszBochnerCLM_coeFn_ae hα₀ hαN hq₁ hqN hqr g] with x hx_smul hx_rb
  rw [normalizedRieszPotentialCLM_apply, hx_smul, Pi.smul_apply, smul_eq_mul, hx_rb,
    normalizedRieszPotential_def]

/-- Almost-everywhere evaluation of `normalizedRieszPotentialCLM` on `hg.toLp g`. -/
theorem normalizedRieszPotentialCLM_toLp_ae (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
    {g : E → ℝ} (hg : MemLp g (ENNReal.ofReal q) μ) :
    (normalizedRieszPotentialCLM hα₀ hαN hq₁ hqN hqr (hg.toLp g) : E → ℝ) =ᵐ[μ]
      normalizedRieszPotential μ α g := by
  filter_upwards [normalizedRieszPotentialCLM_coeFn_ae hα₀ hαN hq₁ hqN hqr (hg.toLp g)] with x hx
  rw [hx, normalizedRieszPotential_congr_ae hg.coeFn_toLp x]

/-- `normalizedRieszPotentialCLM` preserves almost-everywhere nonnegativity. -/
theorem normalizedRieszPotentialCLM_nonneg (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : r⁻¹ = q⁻¹ - α / (finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
    {g : Lp ℝ (ENNReal.ofReal q) μ} (hg : ∀ᵐ x ∂μ, 0 ≤ g x) :
    ∀ᵐ x ∂μ, 0 ≤ (normalizedRieszPotentialCLM hα₀ hαN hq₁ hqN hqr g : E → ℝ) x := by
  filter_upwards [normalizedRieszPotentialCLM_coeFn_ae hα₀ hαN hq₁ hqN hqr g] with x hx
  rw [hx]
  exact normalizedRieszPotential_nonneg hα₀ hαN hg x

end RieszPotentialCLM

/-! ### 4. Domain-authentic non-vacuity and endpoint sharpness on `(ℝ, volume)` -/

section Witnesses

/-- Non-vacuity witness on `(ℝ, volume)`: for `α = 1 / 2`, `q = 4 / 3`, `r = 4`, the unit-ball
indicator `g = (Metric.ball (0 : ℝ) 1).indicator 1` lies in `L^{4/3}(ℝ)`, its normalized Riesz
potential lies in `L⁴(ℝ)`, and
`0 < (eLpNorm (normalizedRieszPotential volume (1/2) g) (ENNReal.ofReal 4) volume).toReal`. -/
theorem normalizedRieszPotential_indicator_ball_memLp_four :
    let g : ℝ → ℝ := (Metric.ball (0 : ℝ) 1).indicator 1
    MemLp g (ENNReal.ofReal (4 / 3)) volume ∧
      MemLp (normalizedRieszPotential volume (1 / 2) g) (ENNReal.ofReal 4) volume ∧
      0 < (eLpNorm (normalizedRieszPotential volume (1 / 2) g)
        (ENNReal.ofReal 4) volume).toReal := by
  intro g
  have hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hαN : (1 / 2 : ℝ) < finrank ℝ ℝ := by norm_num
  have hq₁ : (1 : ℝ) < 4 / 3 := by norm_num
  have hqN : (4 / 3 : ℝ) < (finrank ℝ ℝ : ℝ) / (1 / 2) := by norm_num
  have hqr : (4 : ℝ)⁻¹ = (4 / 3 : ℝ)⁻¹ - (1 / 2) / (finrank ℝ ℝ : ℝ) := by norm_num
  have hg : MemLp g (ENNReal.ofReal (4 / 3)) volume :=
    memLp_indicator_const (ENNReal.ofReal (4 / 3)) measurableSet_ball.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne)
  have hpot : MemLp (normalizedRieszPotential volume (1 / 2) g) (ENNReal.ofReal 4) volume :=
    memLp_normalizedRieszPotential_of_memLp hα₀ hαN hq₁ hqN hqr hg
  refine ⟨hg, hpot, ENNReal.toReal_pos ?_ hpot.eLpNorm_ne_top⟩
  intro hzero
  have h4_ne0 : ENNReal.ofReal (4 : ℝ) ≠ 0 := by norm_num
  have hae0 : normalizedRieszPotential volume (1 / 2) g =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff h4_ne0).mp hzero
  have hball_pos : (0 : ℝ≥0∞) < volume (ball (0 : ℝ) 1) := measure_ball_pos volume 0 one_pos
  have hball_fin : volume (ball (0 : ℝ) 1) < ∞ := measure_ball_lt_top
  have hfreq : ∃ᶠ x in ae volume, x ∈ ball (0 : ℝ) 1 := by
    rw [Filter.Frequently, ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hball_pos.ne'
  obtain ⟨x, hx_ball, hx_zero⟩ := (hfreq.and_eventually hae0).exists
  have hconst_pos : 0 < rieszPotentialConst (finrank ℝ ℝ) (1 / 2) := rieszPotentialConst_pos hα₀ hαN
  have hlower :
      (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (volume (ball (0 : ℝ) 1)).toReal ≤
        rieszBochner volume (1 / 2) g x := by
    rw [rieszBochner_def]
    have hfun : (fun y : ℝ ↦ ‖x - y‖ ^ ((1 / 2 : ℝ) - (finrank ℝ ℝ : ℝ)) * g y) =
        (ball (0 : ℝ) 1).indicator (fun y : ℝ ↦ ‖x - y‖ ^ ((1 / 2 : ℝ) - 1)) := by
      ext y
      simp only [g, indicator, finrank_self, Nat.cast_one, Pi.one_apply]
      split_ifs <;> simp
    rw [hfun, integral_indicator measurableSet_ball]
    have hint_ball :
        IntegrableOn (fun y : ℝ ↦ ‖x - y‖ ^ ((1 / 2 : ℝ) - 1)) (ball 0 1) volume := by
      have hsub : ball (0 : ℝ) 1 ⊆ ball x 2 := fun y hy ↦ by
        rw [mem_ball] at hx_ball hy ⊢
        calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
          _ < 1 + 1 := add_lt_add hy (by rwa [dist_comm])
          _ = 2 := by norm_num
      exact (TauCeti.integrableOn_norm_sub_rpow_ball (E := ℝ) (mu := volume)
        (s := (1 / 2 : ℝ) - 1) (by simp) x (R := 2)).mono_set hsub
    have hconst : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) - 1)) (ball 0 1) volume :=
      integrableOn_const hball_fin.ne
    calc (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (volume (ball (0 : ℝ) 1)).toReal
        = ∫ _ in ball (0 : ℝ) 1, (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      _ ≤ ∫ y in ball (0 : ℝ) 1, ‖x - y‖ ^ ((1 / 2 : ℝ) - 1) := by
          refine setIntegral_mono_ae_restrict hconst hint_ball ?_
          have hnull : volume ({x} : Set ℝ) = 0 := measure_singleton x
          filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull),
            ae_restrict_mem measurableSet_ball] with y hy_ne hy_ball
          have hpos : 0 < ‖x - y‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy_ne (h ▸ rfl))
          have hle2 : ‖x - y‖ ≤ 2 := by
            rw [← dist_eq_norm]
            rw [mem_ball] at hx_ball hy_ball
            calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
              _ ≤ 1 + 1 := add_le_add hx_ball.le (by rw [dist_comm]; exact hy_ball.le)
              _ = 2 := by norm_num
          exact Real.rpow_le_rpow_of_nonpos hpos hle2 (by norm_num)
  have hrb_pos : 0 < rieszBochner volume (1 / 2) g x :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (ENNReal.toReal_pos hball_pos.ne' hball_fin.ne)) hlower
  have hpot_pos : 0 < normalizedRieszPotential volume (1 / 2) g x := by
    rw [normalizedRieszPotential_def]
    exact mul_pos hconst_pos hrb_pos
  exact hpot_pos.ne' (by simpa using hx_zero)

/-- Non-vacuity witness for `normalizedRieszPotentialCLM`: on `(ℝ, volume)` with `α = 1 / 2`,
`q = 4 / 3`, and `r = 4`, the unit-ball indicator maps to a nonzero element of `L⁴(ℝ)`. -/
theorem normalizedRieszPotentialCLM_indicator_ball_ne_zero :
    let hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
    let hαN : (1 / 2 : ℝ) < finrank ℝ ℝ := by norm_num
    let hq₁ : (1 : ℝ) < 4 / 3 := by norm_num
    let hqN : (4 / 3 : ℝ) < (finrank ℝ ℝ : ℝ) / (1 / 2) := by norm_num
    let hqr : (4 : ℝ)⁻¹ = (4 / 3 : ℝ)⁻¹ - (1 / 2) / (finrank ℝ ℝ : ℝ) := by norm_num
    have : Fact (1 ≤ ENNReal.ofReal (4 / 3)) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
    have : Fact (1 ≤ ENNReal.ofReal 4) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
    let g : ℝ → ℝ := (Metric.ball (0 : ℝ) 1).indicator 1
    have hg : MemLp g (ENNReal.ofReal (4 / 3)) volume :=
      normalizedRieszPotential_indicator_ball_memLp_four.1
    normalizedRieszPotentialCLM hα₀ hαN hq₁ hqN hqr (hg.toLp g) ≠ 0 := by
  intro hα₀ hαN hq₁ hqN hqr _ _ g hg hzero
  have hcoe := normalizedRieszPotentialCLM_toLp_ae (μ := volume) hα₀ hαN hq₁ hqN hqr hg
  have hae0 : normalizedRieszPotential volume (1 / 2) g =ᵐ[volume] 0 := by
    filter_upwards [hcoe, Lp.coeFn_zero ℝ (ENNReal.ofReal 4) volume] with x hx h0
    rw [← hx, hzero, h0]
  have he : eLpNorm (normalizedRieszPotential volume (1 / 2) g) (ENNReal.ofReal 4) volume = 0 :=
    (eLpNorm_eq_zero_iff (by norm_num : ENNReal.ofReal (4 : ℝ) ≠ 0)).mpr hae0
  have hpos := normalizedRieszPotential_indicator_ball_memLp_four.2.2
  rw [he, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Endpoint sharpness witness on `(ℝ, volume)`: at the critical lower exponent `q = 1`,
`α = 1 / 2`, `r = 2`, the unit-ball indicator `g = (Metric.ball (0 : ℝ) 1).indicator 1`
satisfies `MemLp g 1 volume`, yet `normalizedRieszPotential volume (1 / 2) g ∉ L²(ℝ)`. -/
theorem not_memLp_normalizedRieszPotential_endpoint_one :
    let g : ℝ → ℝ := (Metric.ball (0 : ℝ) 1).indicator 1
    MemLp g 1 volume ∧ ¬ MemLp (normalizedRieszPotential volume (1 / 2) g) 2 volume := by
  intro g
  have hg : MemLp g 1 volume :=
    memLp_indicator_const (1 : ℝ≥0∞) measurableSet_ball.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne)
  refine ⟨hg, fun hmem ↦ ?_⟩
  have hint_sq : IntegrableOn
      (fun x : ℝ ↦ normalizedRieszPotential volume (1 / 2) g x ^ 2) (Ici 2) volume :=
    hmem.integrable_sq.integrableOn
  have hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hαN : (1 / 2 : ℝ) < finrank ℝ ℝ := by norm_num
  have hA : 0 < rieszPotentialConst (finrank ℝ ℝ) (1 / 2) := rieszPotentialConst_pos hα₀ hαN
  have hball_pos : (0 : ℝ≥0∞) < volume (ball (0 : ℝ) 1) := measure_ball_pos volume 0 one_pos
  have hball_fin : volume (ball (0 : ℝ) 1) < ∞ := measure_ball_lt_top
  set c₀ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (volume (ball (0 : ℝ) 1)).toReal
  set c : ℝ := rieszPotentialConst (finrank ℝ ℝ) (1 / 2) * c₀
  have hc₀_pos : 0 < c₀ :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (ENNReal.toReal_pos hball_pos.ne' hball_fin.ne)
  have hc_pos : 0 < c := mul_pos hA hc₀_pos
  have hbound : ∀ x ∈ Ici (2 : ℝ), c * x ^ (-(1 / 2 : ℝ)) ≤
      normalizedRieszPotential volume (1 / 2) g x := by
    intro x hx
    have hx2 : (2 : ℝ) ≤ x := mem_Ici.mp hx
    have hx_pos : 0 < x := by linarith
    have hfun : (fun y : ℝ ↦ ‖x - y‖ ^ ((1 / 2 : ℝ) - (finrank ℝ ℝ : ℝ)) * g y) =
        (ball (0 : ℝ) 1).indicator (fun y : ℝ ↦ ‖x - y‖ ^ (-(1 / 2 : ℝ))) := by
      ext y
      simp only [g, indicator, finrank_self, Nat.cast_one, Pi.one_apply]
      split_ifs with hy
      · norm_num
      · simp
    have hdist_bounds : ∀ y ∈ ball (0 : ℝ) 1, 1 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 2 * x := by
      intro y hy
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hy
      rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
      constructor <;> linarith
    have hint_ball :
        IntegrableOn (fun y : ℝ ↦ ‖x - y‖ ^ (-(1 / 2 : ℝ))) (ball (0 : ℝ) 1) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) hball_fin.ne).mono' ?_ ?_
      · exact (by fun_prop : Measurable fun y : ℝ ↦ ‖x - y‖ ^ (-(1 / 2 : ℝ))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        obtain ⟨h1, _⟩ := hdist_bounds y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have hconst : IntegrableOn (fun _ : ℝ ↦ (2 * x) ^ (-(1 / 2 : ℝ))) (ball 0 1) volume :=
      integrableOn_const hball_fin.ne
    have hrb_ge : (2 * x) ^ (-(1 / 2 : ℝ)) * (volume (ball (0 : ℝ) 1)).toReal ≤
        rieszBochner volume (1 / 2) g x := by
      rw [rieszBochner_def, hfun, integral_indicator measurableSet_ball]
      calc (2 * x) ^ (-(1 / 2 : ℝ)) * (volume (ball (0 : ℝ) 1)).toReal
          = ∫ _ in ball (0 : ℝ) 1, (2 * x) ^ (-(1 / 2 : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
        _ ≤ ∫ y in ball (0 : ℝ) 1, ‖x - y‖ ^ (-(1 / 2 : ℝ)) := by
            refine setIntegral_mono_ae_restrict hconst hint_ball ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
            obtain ⟨h1, h2⟩ := hdist_bounds y hy
            exact Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by norm_num)
    have hmul_eq : c * x ^ (-(1 / 2 : ℝ)) =
        rieszPotentialConst (finrank ℝ ℝ) (1 / 2) *
          ((2 * x) ^ (-(1 / 2 : ℝ)) * (volume (ball (0 : ℝ) 1)).toReal) := by
      rw [Real.mul_rpow (by norm_num) hx_pos.le]
      dsimp [c, c₀]
      ring
    rw [hmul_eq, normalizedRieszPotential_def]
    exact mul_le_mul_of_nonneg_left hrb_ge hA.le
  have hint_cinv : IntegrableOn (fun x : ℝ ↦ c ^ 2 * x⁻¹) (Ici 2) volume := by
    refine hint_sq.mono' (by fun_prop : Measurable fun x : ℝ ↦ c ^ 2 * x⁻¹).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx2 : (2 : ℝ) ≤ x := mem_Ici.mp hx
    have hx_pos : 0 < x := by linarith
    have hle := hbound x hx
    have hpow_nn : 0 ≤ c * x ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg hc_pos.le (Real.rpow_nonneg hx_pos.le _)
    have hsq_le : (c * x ^ (-(1 / 2 : ℝ))) ^ 2 ≤
        normalizedRieszPotential volume (1 / 2) g x ^ 2 :=
      pow_le_pow_left₀ hpow_nn hle 2
    have hlhs : (c * x ^ (-(1 / 2 : ℝ))) ^ 2 = c ^ 2 * x⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hx_pos.le,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg c) (inv_nonneg.mpr hx_pos.le))]
    linarith [hlhs ▸ hsq_le]
  have hint_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ici 2) volume := by
    have hfun : (fun x : ℝ ↦ (c ^ 2)⁻¹ * (c ^ 2 * x⁻¹)) = fun x : ℝ ↦ x⁻¹ :=
      funext fun x ↦ by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc_pos.ne'), one_mul]
    rw [← hfun]
    exact hint_cinv.const_mul (c ^ 2)⁻¹
  exact not_integrableOn_Ici_inv hint_inv

end Witnesses

end MeasureTheory
