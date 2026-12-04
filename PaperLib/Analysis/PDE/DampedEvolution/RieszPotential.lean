module

public import PaperLib.Analysis.FractionalSobolev.RieszChoquard

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Normalized Riesz Potentials, Hardy–Littlewood–Sobolev Bounds, and Divergence

Let `E` be a real normed space equipped with a measurable structure and, in the analytic sections,
finite dimension `N = Module.finrank ℝ E`, its Borel `σ`-algebra, and an additive Haar measure `μ`.
Building on `TauCeti.rieszPotentialConst`, `TauCeti.rieszBochner`, `TauCeti.rieszPotential`, and
`TauCeti.exists_eLpNorm_rieszPotential_le`, this module establishes:

1. **Normalized Bochner Riesz potential**:
   `PaperLib.MeasureTheory.normRieszPotential μ α g x` defined as
   `TauCeti.rieszPotentialConst (finrank ℝ E) α * TauCeti.rieszBochner μ α g x`,
   with basic algebraic, positivity, congruence, and extended-norm domination lemmas.
2. **General Hardy–Littlewood–Sobolev `L^q → L^r` theorem**:
   for `0 < α < N`, `1 < q < N / α`, and `1 / r = 1 / q - α / N`,
   `PaperLib.MeasureTheory.normRieszPotential` maps `L^q(μ)` boundedly into `L^r(μ)`, with
   almost-everywhere kernel integrability and almost-everywhere linearity in differences.
3. **Nemytskii power difference bounds**:
   pointwise Lipschitz-type estimate for `| |a|^γ - |b|^γ |` (`γ ≥ 1`), corresponding
   `L^{sγ} → L^s` difference bounds, and combined HLS–Nemytskii `L^r` estimates for
   `normRieszPotential μ α (|u|^γ - |v|^γ)` and `normRieszPotential μ α (|u|^γ)`.
4. **HLS non-integrability / divergence and concrete witnesses**:
   for `0 < α < N` and `1 ≤ r` with `r * (N - α) ≤ N`, the normalized Riesz potential of any
   nonnegative, bounded, integrable function with positive mass on a centered ball fails to belong
   to `L^r(μ)`, illustrated by positive (`α = 1`, `r = 6`) and negative (`α = 2`, `r = 2` and
   `r = 3 / 2`) Gaussian witnesses on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `PaperLib.MeasureTheory.normRieszPotential`, `PaperLib.MeasureTheory.normRieszPotential_def`,
  `PaperLib.MeasureTheory.normRieszPotential_zero`,
  `PaperLib.MeasureTheory.normRieszPotential_smul`,
  `PaperLib.MeasureTheory.normRieszPotential_nonneg`,
  `PaperLib.MeasureTheory.normRieszPotential_congr_ae`,
  `PaperLib.MeasureTheory.normRieszPotential_add`, `PaperLib.MeasureTheory.normRieszPotential_sub`,
  `PaperLib.MeasureTheory.enorm_normRieszPotential_le`.
* `PaperLib.MeasureTheory.normRieszPotential_sub_ae`,
  `PaperLib.MeasureTheory.exists_eLpNorm_normRieszPotential_le`,
  `PaperLib.MeasureTheory.memLp_normRieszPotential`.
* `PaperLib.MeasureTheory.abs_rpow_sub_abs_rpow_le`,
  `PaperLib.MeasureTheory.eLpNorm_abs_rpow_sub_abs_rpow_le`,
  `PaperLib.MeasureTheory.exists_normRieszPotential_rpow_sub_le`,
  `PaperLib.MeasureTheory.exists_normRieszPotential_rpow_le`.
* `PaperLib.MeasureTheory.not_memLp_normRieszPotential_of_le`,
  `PaperLib.MeasureTheory.memLp_normRieszPotential_gaussian_finThree`,
  `PaperLib.MeasureTheory.not_memLp_normRieszPotential_gaussian_finThree_two`,
  `PaperLib.MeasureTheory.not_memLp_normRieszPotential_gaussian_finThree_three_halves`.
-/

public section

noncomputable section

open MeasureTheory

namespace PaperLib.MeasureTheory

open Metric Set Module TauCeti
open scoped ENNReal NNReal

/-! ### 1. Normalized Bochner Riesz potential -/

section NormRieszPotential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The normalized Bochner Riesz potential of order `α` of `g : E → ℝ` with respect to `μ`:
`I_α g (x) = rieszPotentialConst (finrank ℝ E) α * rieszBochner μ α g x`. -/
def normRieszPotential (μ : Measure E) (α : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  rieszPotentialConst (Module.finrank ℝ E) α * rieszBochner μ α g x

/-- Unfolded formula for `normRieszPotential`. -/
theorem normRieszPotential_def (μ : Measure E) (α : ℝ) (g : E → ℝ) (x : E) :
    normRieszPotential μ α g x =
      rieszPotentialConst (Module.finrank ℝ E) α * rieszBochner μ α g x := by
  rfl

variable {μ : Measure E} {α : ℝ} {g g₁ g₂ : E → ℝ} {x : E}

@[simp, grind =]
theorem normRieszPotential_zero (μ : Measure E) (α : ℝ) (x : E) :
    normRieszPotential μ α 0 x = 0 := by
  simp [normRieszPotential_def]

@[simp, grind =]
theorem normRieszPotential_smul (c : ℝ) (g : E → ℝ) (x : E) :
    normRieszPotential μ α (c • g) x = c * normRieszPotential μ α g x := by
  rw [normRieszPotential_def, normRieszPotential_def, rieszBochner_smul, mul_left_comm]

/-- If `0 < α < finrank ℝ E` and `0 ≤ g` almost everywhere, then `0 ≤ normRieszPotential μ α g x`
for every `x`. -/
theorem normRieszPotential_nonneg (hα₀ : 0 < α) (hαN : α < (finrank ℝ E : ℝ))
    (hg : ∀ᵐ y ∂μ, 0 ≤ g y) (x : E) : 0 ≤ normRieszPotential μ α g x := by
  rw [normRieszPotential_def]
  exact mul_nonneg (rieszPotentialConst_pos hα₀ hαN).le (rieszBochner_nonneg hg x)

/-- Functions agreeing `μ`-almost everywhere have identical normalized Riesz potentials. -/
theorem normRieszPotential_congr_ae (h : g₁ =ᵐ[μ] g₂) (x : E) :
    normRieszPotential μ α g₁ x = normRieszPotential μ α g₂ x := by
  rw [normRieszPotential_def, normRieszPotential_def, rieszBochner_congr_ae h x]

/-- Additivity of `normRieszPotential` at a point `x` under integrability of both summands. -/
theorem normRieszPotential_add
    (h₁ : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g₁ y) μ)
    (h₂ : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g₂ y) μ) :
    normRieszPotential μ α (g₁ + g₂) x =
      normRieszPotential μ α g₁ x + normRieszPotential μ α g₂ x := by
  rw [normRieszPotential_def, normRieszPotential_def, normRieszPotential_def,
    rieszBochner_add h₁ h₂, mul_add]

/-- Subtracting integrable Riesz potentials at a point `x`. -/
theorem normRieszPotential_sub
    (h₁ : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g₁ y) μ)
    (h₂ : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g₂ y) μ) :
    normRieszPotential μ α (g₁ - g₂) x =
      normRieszPotential μ α g₁ x - normRieszPotential μ α g₂ x := by
  have hneg : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * (-g₂) y) μ := by
    simpa [Pi.neg_apply, mul_neg] using h₂.neg
  have hadd := normRieszPotential_add h₁ hneg
  have hsmul : normRieszPotential μ α (-g₂) x = -normRieszPotential μ α g₂ x := by
    simpa only [neg_one_smul, neg_one_mul] using normRieszPotential_smul (-1 : ℝ) g₂ x
  rw [sub_eq_add_neg, hadd, hsmul, sub_eq_add_neg]

/-- Extended-norm domination of `normRieszPotential` by the extended-real `rieszPotential`. -/
theorem enorm_normRieszPotential_le (μ : Measure E) (α : ℝ) (g : E → ℝ) (x : E) :
    ‖normRieszPotential μ α g x‖ₑ ≤
      ‖rieszPotentialConst (Module.finrank ℝ E) α‖ₑ * rieszPotential μ α g x := by
  rw [normRieszPotential_def, eNorm_mul]
  gcongr
  simpa only [rieszBochner_def, smul_eq_mul] using
    enorm_integral_norm_sub_rpow_smul_le_rieszPotential μ α g x

end NormRieszPotential

/-! ### 2. General Hardy–Littlewood–Sobolev `L^q → L^r` theorem -/

section GeneralHLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise extended-norm bound for the real Riesz kernel integrand. -/
private lemma enorm_rieszKernel_mul_le (α : ℝ) (g : E → ℝ) (x y : E) :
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

/-- Exponent conversion for Hardy–Littlewood–Sobolev parameters: if `0 < α`, `α < N`, `1 < q`,
`q < N / α`, and `1 / r = 1 / q - α / N`, then `0 < r` and the `ℝ≥0` exponents satisfy the
hypotheses of `TauCeti.exists_eLpNorm_rieszPotential_le`. -/
private lemma hls_exponents_pos {N : ℕ} {α q r : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hq₁ : 1 < q) (hqN : q < (N : ℝ) / α) (hqr : 1 / r = 1 / q - α / (N : ℝ)) :
    0 < r ∧ (1 : ℝ≥0) < Real.toNNReal q ∧
      ((Real.toNNReal r : ℝ≥0) : ℝ)⁻¹ = ((Real.toNNReal q : ℝ≥0) : ℝ)⁻¹ - α / (N : ℝ) := by
  have hN : (0 : ℝ) < N := hα₀.trans hαN
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  have hqα : q * α < N := (lt_div_iff₀ hα₀).mp hqN
  have hinv_sub : 0 < 1 / q - α / (N : ℝ) := by
    rw [sub_pos, div_lt_div_iff₀ hN hq₀]
    simpa [mul_comm] using hqα
  have hr₀ : 0 < r := one_div_pos.mp (hqr.symm ▸ hinv_sub)
  refine ⟨hr₀, ?_, ?_⟩
  · exact_mod_cast (by simpa [Real.coe_toNNReal q hq₀.le] using hq₁)
  · rw [Real.coe_toNNReal r hr₀.le, Real.coe_toNNReal q hq₀.le]
    simpa only [one_div] using hqr

private lemma ae_rieszPotential_lt_top_of_memLp {μ : Measure E} [μ.IsAddHaarMeasure]
    {α q : ℝ} (hα₀ : 0 < α) (hαN : α < (finrank ℝ E : ℝ))
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    {g : E → ℝ} (hg : MemLp g (ENNReal.ofReal q) μ) :
    ∀ᵐ x ∂μ, rieszPotential μ α g x < ∞ := by
  set r : ℝ := (1 / q - α / (finrank ℝ E : ℝ))⁻¹
  have hqr : 1 / r = 1 / q - α / (finrank ℝ E : ℝ) := by simp [r]
  obtain ⟨hr₀, hqNN, hinv⟩ := hls_exponents_pos hα₀ hαN hq₁ hqN hqr
  set qNN : ℝ≥0 := Real.toNNReal q
  set rNN : ℝ≥0 := Real.toNNReal r
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszPotential_le (F := ℝ) μ hα₀ hqNN hinv
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  have hq_eq : (qNN : ℝ≥0∞) = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal q hq₀.le]
  have hlt : eLpNorm (rieszPotential μ α g) rNN μ < ∞ := by
    refine (hC g).trans_lt ?_
    rw [hq_eq]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top
  have hrNN_pos : (0 : ℝ) < rNN := by
    rw [Real.coe_toNNReal r hr₀.le]
    exact hr₀
  have hr_ne0 : (rNN : ℝ≥0∞) ≠ 0 := by exact_mod_cast hrNN_pos.ne'
  have hpot_meas : AEMeasurable (rieszPotential μ α g) μ :=
    aemeasurable_rieszPotential (α := α) hg.aestronglyMeasurable.eNorm
  have hlin_lt : ∫⁻ x, ‖rieszPotential μ α g x‖ₑ ^ ((rNN : ℝ≥0∞)).toReal ∂μ < ∞ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hr_ne0 ENNReal.coe_ne_top
      hpot_meas.aestronglyMeasurable).mp hlt
  have hae := ae_lt_top' (hpot_meas.pow_const _) hlin_lt.ne
  filter_upwards [hae] with x hx
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hr_toReal_pos : 0 < ((rNN : ℝ≥0∞)).toReal := hrNN_pos
  rw [htop, ENNReal.top_rpow_of_pos hr_toReal_pos] at hx
  exact hx.false

/-- For `g ∈ L^q(μ)` with `0 < α < finrank ℝ E` and `1 < q < finrank ℝ E / α`, the Riesz kernel
product `y ↦ ‖x - y‖ ^ (α - finrank ℝ E) * g y` is Bochner integrable for `μ`-almost every `x`. -/
private theorem ae_integrable_rieszKernel_mul_of_memLp {μ : Measure E} [μ.IsAddHaarMeasure]
    {α q : ℝ} (hα₀ : 0 < α) (hαN : α < (finrank ℝ E : ℝ))
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    {g : E → ℝ} (hg : MemLp g (ENNReal.ofReal q) μ) :
    ∀ᵐ x ∂μ, Integrable (fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y) μ := by
  filter_upwards [ae_rieszPotential_lt_top_of_memLp hα₀ hαN hq₁ hqN hg] with x hx
  have hk : Measurable fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) := by fun_prop
  refine ⟨hk.aestronglyMeasurable.mul hg.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  rw [rieszPotential_def] at hx
  exact (lintegral_mono fun y ↦ enorm_rieszKernel_mul_le α g x y).trans_lt hx

/-- Almost-everywhere linearity of `normRieszPotential` on differences in `L^q(μ)` for
`0 < α < finrank ℝ E` and `1 < q < finrank ℝ E / α`. -/
theorem normRieszPotential_sub_ae {μ : Measure E} [μ.IsAddHaarMeasure]
    {α q : ℝ} (hα₀ : 0 < α) (hαN : α < (finrank ℝ E : ℝ))
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    {g₁ g₂ : E → ℝ}
    (hg₁ : MemLp g₁ (ENNReal.ofReal q) μ) (hg₂ : MemLp g₂ (ENNReal.ofReal q) μ) :
    ∀ᵐ x ∂μ, normRieszPotential μ α (g₁ - g₂) x =
      normRieszPotential μ α g₁ x - normRieszPotential μ α g₂ x := by
  filter_upwards [ae_integrable_rieszKernel_mul_of_memLp hα₀ hαN hq₁ hqN hg₁,
    ae_integrable_rieszKernel_mul_of_memLp hα₀ hαN hq₁ hqN hg₂] with x hx₁ hx₂
  exact normRieszPotential_sub hx₁ hx₂

/-- **General Hardy–Littlewood–Sobolev `L^q → L^r` inequality**: for `0 < α < finrank ℝ E`,
`1 < q < finrank ℝ E / α`, and `1 / r = 1 / q - α / finrank ℝ E`, there exists `C > 0` depending
only on `μ`, `α`, and `q` such that every `g ∈ L^q(μ)` has a.e. integrable Riesz kernel product,
`normRieszPotential μ α g ∈ L^r(μ)`, and
`‖normRieszPotential μ α g‖_{L^r} ≤ C * ‖g‖_{L^q}`. -/
theorem exists_eLpNorm_normRieszPotential_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {α q r : ℝ} (hα₀ : 0 < α) (hαN : α < (finrank ℝ E : ℝ))
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : 1 / r = 1 / q - α / (finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : E → ℝ, MemLp g (ENNReal.ofReal q) μ →
      (∀ᵐ x ∂μ, Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y) μ) ∧
      MemLp (normRieszPotential μ α g) (ENNReal.ofReal r) μ ∧
      (eLpNorm (normRieszPotential μ α g) (ENNReal.ofReal r) μ).toReal ≤
        C * (eLpNorm g (ENNReal.ofReal q) μ).toReal := by
  obtain ⟨hr₀, hqNN, hinv⟩ := hls_exponents_pos hα₀ hαN hq₁ hqN hqr
  set qNN : ℝ≥0 := Real.toNNReal q
  set rNN : ℝ≥0 := Real.toNNReal r
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_rieszPotential_le (F := ℝ) μ hα₀ hqNN hinv
  have hconst_pos : 0 < rieszPotentialConst (finrank ℝ E) α := rieszPotentialConst_pos hα₀ hαN
  refine ⟨rieszPotentialConst (finrank ℝ E) α * ((C₀ : ℝ) + 1), by positivity, fun g hg ↦ ?_⟩
  refine ⟨ae_integrable_rieszKernel_mul_of_memLp hα₀ hαN hq₁ hqN hg, ?_⟩
  have hk : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ (α - (finrank ℝ E : ℝ)) := by fun_prop
  have hmeas_bochner : AEStronglyMeasurable (rieszBochner μ α g) μ := by
    have hboch : rieszBochner μ α g =
        fun x ↦ ∫ y : E, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y ∂μ :=
      funext (rieszBochner_def μ α g)
    rw [hboch]
    exact AEStronglyMeasurable.integral_prod_right'
      (f := fun z : E × E ↦ ‖z.1 - z.2‖ ^ (α - (finrank ℝ E : ℝ)) * g z.2)
      (hk.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  have hq_eq : (qNN : ℝ≥0∞) = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal q hq₀.le]
  have hr_eq : (rNN : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal r hr₀.le]
  have heLp_bochner : eLpNorm (rieszBochner μ α g) (ENNReal.ofReal r) μ ≤
      (C₀ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) μ := by
    calc eLpNorm (rieszBochner μ α g) (ENNReal.ofReal r) μ
        ≤ eLpNorm (rieszPotential μ α g) (ENNReal.ofReal r) μ := by
          refine eLpNorm_mono_eNorm hmeas_bochner fun x ↦ ?_
          rw [eNorm_eq_self]
          simpa only [rieszBochner_def, smul_eq_mul] using
            enorm_integral_norm_sub_rpow_smul_le_rieszPotential μ α g x
      _ = eLpNorm (rieszPotential μ α g) rNN μ := by rw [hr_eq]
      _ ≤ (C₀ : ℝ≥0∞) * eLpNorm g qNN μ := hC₀ g
      _ = (C₀ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) μ := by rw [hq_eq]
  have heLp_norm : eLpNorm (normRieszPotential μ α g) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (rieszPotentialConst (finrank ℝ E) α) *
        ((C₀ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) μ) := by
    have hfun : normRieszPotential μ α g =
        rieszPotentialConst (finrank ℝ E) α • rieszBochner μ α g :=
      funext (normRieszPotential_def μ α g)
    rw [hfun, eLpNorm_const_smul, Real.eNorm_of_nonneg hconst_pos.le]
    gcongr
  have hrhs_ne_top : ENNReal.ofReal (rieszPotentialConst (finrank ℝ E) α) *
      ((C₀ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) μ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hg.eLpNorm_ne_top)
  refine ⟨heLp_norm.trans_lt hrhs_ne_top.lt_top, ?_⟩
  have hreal := ENNReal.toReal_mono hrhs_ne_top heLp_norm
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hconst_pos.le,
    ENNReal.coe_toReal] at hreal
  have hnonneg : 0 ≤ (eLpNorm g (ENNReal.ofReal q) μ).toReal := ENNReal.toReal_nonneg
  calc (eLpNorm (normRieszPotential μ α g) (ENNReal.ofReal r) μ).toReal
      ≤ rieszPotentialConst (finrank ℝ E) α * ((C₀ : ℝ) *
        (eLpNorm g (ENNReal.ofReal q) μ).toReal) :=
        hreal
    _ ≤ rieszPotentialConst (finrank ℝ E) α * ((C₀ : ℝ) + 1) *
          (eLpNorm g (ENNReal.ofReal q) μ).toReal := by
        nlinarith

/-- Membership of `normRieszPotential μ α g` in `L^r(μ)` whenever `g ∈ L^q(μ)` for
`0 < α < finrank ℝ E`, `1 < q < finrank ℝ E / α`, and `1 / r = 1 / q - α / finrank ℝ E`. -/
theorem memLp_normRieszPotential {μ : Measure E} [μ.IsAddHaarMeasure]
    {α q r : ℝ} (hα₀ : 0 < α) (hαN : α < (finrank ℝ E : ℝ))
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : 1 / r = 1 / q - α / (finrank ℝ E : ℝ))
    {g : E → ℝ} (hg : MemLp g (ENNReal.ofReal q) μ) :
    MemLp (normRieszPotential μ α g) (ENNReal.ofReal r) μ :=
  (exists_eLpNorm_normRieszPotential_le μ hα₀ hαN hq₁ hqN hqr).choose_spec.2 g hg |>.2.1

end GeneralHLS

/-! ### 3. Nemytskii power difference bounds and combined HLS–Nemytskii estimates -/

section NemytskiiBounds

/-- Pointwise Lipschitz-type estimate for `| |a| ^ γ - |b| ^ γ |` with exponent `1 ≤ γ`. -/
theorem abs_rpow_sub_abs_rpow_le {γ : ℝ} (hγ : 1 ≤ γ) (a b : ℝ) :
    |(|a| ^ γ - |b| ^ γ)| ≤ γ * |a - b| * (|a| ^ (γ - 1) + |b| ^ (γ - 1)) := by
  set lo : ℝ := min |a| |b|
  set hi : ℝ := max |a| |b|
  have hdiff : ∀ x ∈ Icc lo hi, DifferentiableAt ℝ (fun t : ℝ ↦ t ^ γ) x := fun x _ ↦
    (Real.hasDerivAt_rpow_const (Or.inr hγ)).differentiableAt
  have hC_nonneg : 0 ≤ γ * (|a| ^ (γ - 1) + |b| ^ (γ - 1)) := by positivity
  have hbound : ∀ x ∈ Icc lo hi, ‖deriv (fun t : ℝ ↦ t ^ γ) x‖ ≤
      γ * (|a| ^ (γ - 1) + |b| ^ (γ - 1)) := by
    intro x hx
    have hx_nonneg : 0 ≤ x := (le_min (abs_nonneg a) (abs_nonneg b)).trans hx.1
    have hpow_le : x ^ (γ - 1) ≤ hi ^ (γ - 1) :=
      Real.rpow_le_rpow hx_nonneg hx.2 (sub_nonneg.mpr hγ)
    have hhi_le : hi ^ (γ - 1) ≤ |a| ^ (γ - 1) + |b| ^ (γ - 1) := by
      dsimp only [hi]
      rcases le_total |a| |b| with hab | hba
      · rw [max_eq_right hab]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg a) _)
      · rw [max_eq_left hba]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) _)
    rw [Real.deriv_rpow_const x γ, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hpow_le.trans hhi_le) (by linarith)
  have hmvt := (convex_Icc lo hi).norm_image_sub_le_of_norm_deriv_le hdiff hbound
    ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |(|a| ^ γ - |b| ^ γ)|
      ≤ γ * (|a| ^ (γ - 1) + |b| ^ (γ - 1)) * |(|a| - |b|)| := hmvt
    _ ≤ γ * (|a| ^ (γ - 1) + |b| ^ (γ - 1)) * |a - b| :=
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) hC_nonneg
    _ = γ * |a - b| * (|a| ^ (γ - 1) + |b| ^ (γ - 1)) := by ring

/-- `L^s` Nemytskii difference bound for `x ↦ |u x| ^ γ - |v x| ^ γ` (`1 ≤ s`, `1 ≤ γ`) from
`u, v ∈ L^{s * γ}(μ)`. -/
theorem eLpNorm_abs_rpow_sub_abs_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s γ : ℝ} (hs : 1 ≤ s) (hγ : 1 ≤ γ) {u v : X → ℝ}
    (hu : MemLp u (ENNReal.ofReal (s * γ)) μ) (hv : MemLp v (ENNReal.ofReal (s * γ)) μ) :
    MemLp (fun x ↦ |u x| ^ γ - |v x| ^ γ) (ENNReal.ofReal s) μ ∧
    (eLpNorm (fun x ↦ |u x| ^ γ - |v x| ^ γ) (ENNReal.ofReal s) μ).toReal ≤
      γ * (eLpNorm (u - v) (ENNReal.ofReal (s * γ)) μ).toReal *
        ((eLpNorm u (ENNReal.ofReal (s * γ)) μ).toReal ^ (γ - 1) +
          (eLpNorm v (ENNReal.ofReal (s * γ)) μ).toReal ^ (γ - 1)) := by
  have hs₀ : (0 : ℝ) < s := zero_lt_one.trans_le hs
  have hγ₀ : (0 : ℝ) < γ := zero_lt_one.trans_le hγ
  have hmeas_u : AEStronglyMeasurable (fun x ↦ |u x| ^ γ) μ :=
    (hu.aestronglyMeasurable.norm.aemeasurable.pow_const γ).aestronglyMeasurable
  have hmeas_v : AEStronglyMeasurable (fun x ↦ |v x| ^ γ) μ :=
    (hv.aestronglyMeasurable.norm.aemeasurable.pow_const γ).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x ↦ |u x| ^ γ - |v x| ^ γ) μ := hmeas_u.sub hmeas_v
  have hsub : MemLp (u - v) (ENNReal.ofReal (s * γ)) μ := hu.sub hv
  have hENN : eLpNorm (fun x ↦ |u x| ^ γ - |v x| ^ γ) (ENNReal.ofReal s) μ ≤
      ENNReal.ofReal γ * eLpNorm (u - v) (ENNReal.ofReal (s * γ)) μ *
        (eLpNorm u (ENNReal.ofReal (s * γ)) μ ^ (γ - 1) +
          eLpNorm v (ENNReal.ofReal (s * γ)) μ ^ (γ - 1)) := by
    rcases hγ.eq_or_lt with rfl | hγ_gt
    · have hle : eLpNorm (fun x ↦ |u x| ^ (1 : ℝ) - |v x| ^ (1 : ℝ)) (ENNReal.ofReal s) μ ≤
          eLpNorm (u - v) (ENNReal.ofReal (s * 1)) μ := by
        rw [mul_one]
        refine eLpNorm_mono hmeas fun x ↦ ?_
        simp only [Real.rpow_one, Real.norm_eq_abs, Pi.sub_apply]
        exact abs_abs_sub_abs_le_abs_sub (u x) (v x)
      refine hle.trans ?_
      simp only [sub_self, ENNReal.rpow_zero, ENNReal.ofReal_one, one_mul]
      have htwo : (1 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) + 1 := le_self_add
      calc eLpNorm (u - v) (ENNReal.ofReal (s * 1)) μ
          = eLpNorm (u - v) (ENNReal.ofReal (s * 1)) μ * 1 := (mul_one _).symm
        _ ≤ eLpNorm (u - v) (ENNReal.ofReal (s * 1)) μ * ((1 : ℝ≥0∞) + 1) := by gcongr
    · set sE : ℝ≥0∞ := ENNReal.ofReal s
      have hsE₁ : 1 ≤ sE := by simpa [sE] using ENNReal.ofReal_le_ofReal hs
      have hsE₀ : sE ≠ 0 := (ENNReal.ofReal_pos.mpr hs₀).ne'
      have hsE_top : sE ≠ ∞ := ENNReal.ofReal_ne_top
      have hsE_toReal : sE.toReal = s := ENNReal.toReal_ofReal hs₀.le
      have hdom : ∀ x, ‖|u x| ^ γ - |v x| ^ γ‖ ≤
          γ * (|u x| ^ (γ - 1) * |(u - v) x| + |v x| ^ (γ - 1) * |(u - v) x|) := fun x ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_rpow_sub_abs_rpow_le hγ (u x) (v x)).trans_eq ?_
        simp only [Pi.sub_apply]
        ring
      have hsub_abs : AEStronglyMeasurable (fun x ↦ |(u - v) x|) μ := by
        simpa only [Real.norm_eq_abs] using hsub.aestronglyMeasurable.norm
      have hnorm_sub : eLpNorm (fun x ↦ |(u - v) x|) (ENNReal.ofReal (s * γ)) μ =
          eLpNorm (u - v) (ENNReal.ofReal (s * γ)) μ :=
        eLpNorm_congr_eNorm_ae hsub_abs hsub.aestronglyMeasurable (.of_forall fun _ ↦ by simp)
      have hu_prod := eLpNorm_abs_rpow_sub_one_mul_le hsE₀ hsE_top hγ_gt
        hu.aestronglyMeasurable hsub_abs
      have hv_prod := eLpNorm_abs_rpow_sub_one_mul_le hsE₀ hsE_top hγ_gt
        hv.aestronglyMeasurable hsub_abs
      rw [hsE_toReal, hnorm_sub] at hu_prod hv_prod
      calc eLpNorm (fun x ↦ |u x| ^ γ - |v x| ^ γ) sE μ
          ≤ eLpNorm (fun x ↦ γ * (|u x| ^ (γ - 1) * |(u - v) x| +
              |v x| ^ (γ - 1) * |(u - v) x|)) sE μ := eLpNorm_mono_real hmeas hdom
        _ = ENNReal.ofReal γ * eLpNorm (fun x ↦ |u x| ^ (γ - 1) * |(u - v) x| +
              |v x| ^ (γ - 1) * |(u - v) x|) sE μ := by
            rw [show (fun x ↦ γ * (|u x| ^ (γ - 1) * |(u - v) x| +
                |v x| ^ (γ - 1) * |(u - v) x|)) =
              γ • (fun x ↦ |u x| ^ (γ - 1) * |(u - v) x| +
                |v x| ^ (γ - 1) * |(u - v) x|) from rfl,
              eLpNorm_const_smul, Real.eNorm_of_nonneg hγ₀.le]
        _ ≤ ENNReal.ofReal γ *
              (eLpNorm (fun x ↦ |u x| ^ (γ - 1) * |(u - v) x|) sE μ +
                eLpNorm (fun x ↦ |v x| ^ (γ - 1) * |(u - v) x|) sE μ) := by
            gcongr; exact eLpNorm_add_le hsE₁
        _ ≤ ENNReal.ofReal γ *
              (eLpNorm u (ENNReal.ofReal (s * γ)) μ ^ (γ - 1) *
                  eLpNorm (u - v) (ENNReal.ofReal (s * γ)) μ +
                eLpNorm v (ENNReal.ofReal (s * γ)) μ ^ (γ - 1) *
                  eLpNorm (u - v) (ENNReal.ofReal (s * γ)) μ) := by
            gcongr
        _ = ENNReal.ofReal γ * eLpNorm (u - v) (ENNReal.ofReal (s * γ)) μ *
              (eLpNorm u (ENNReal.ofReal (s * γ)) μ ^ (γ - 1) +
                eLpNorm v (ENNReal.ofReal (s * γ)) μ ^ (γ - 1)) := by
            ring
  have hu_pow_lt : eLpNorm u (ENNReal.ofReal (s * γ)) μ ^ (γ - 1) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hγ) hu.eLpNorm_ne_top
  have hv_pow_lt : eLpNorm v (ENNReal.ofReal (s * γ)) μ ^ (γ - 1) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hγ) hv.eLpNorm_ne_top
  have hsum_ne_top : eLpNorm u (ENNReal.ofReal (s * γ)) μ ^ (γ - 1) +
      eLpNorm v (ENNReal.ofReal (s * γ)) μ ^ (γ - 1) ≠ ∞ :=
    (ENNReal.add_lt_top.mpr ⟨hu_pow_lt, hv_pow_lt⟩).ne
  have hrhs_ne_top : ENNReal.ofReal γ * eLpNorm (u - v) (ENNReal.ofReal (s * γ)) μ *
      (eLpNorm u (ENNReal.ofReal (s * γ)) μ ^ (γ - 1) +
        eLpNorm v (ENNReal.ofReal (s * γ)) μ ^ (γ - 1)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsub.eLpNorm_ne_top) hsum_ne_top
  refine ⟨hENN.trans_lt hrhs_ne_top.lt_top, ?_⟩
  have hreal := ENNReal.toReal_mono hrhs_ne_top hENN
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ₀.le,
    ENNReal.toReal_add hu_pow_lt.ne hv_pow_lt.ne, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow] at hreal
  exact hreal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Combined HLS + Nemytskii difference estimate**: for `0 < α < finrank ℝ E`,
`1 < q < finrank ℝ E / α`, `1 / r = 1 / q - α / finrank ℝ E`, and `1 ≤ γ`, there exists `C > 0`
such that for all `u, v ∈ L^{q * γ}(μ)`, the `L^r` norm of
`normRieszPotential μ α (|u|^γ - |v|^γ)` is bounded by
`C * ‖u - v‖_{L^{qγ}} * (‖u‖_{L^{qγ}}^{γ-1} + ‖v‖_{L^{qγ}}^{γ-1})`. -/
theorem exists_normRieszPotential_rpow_sub_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {α q r γ : ℝ} (hα₀ : 0 < α) (hαN : α < (finrank ℝ E : ℝ))
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : 1 / r = 1 / q - α / (finrank ℝ E : ℝ)) (hγ : 1 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : E → ℝ,
      MemLp u (ENNReal.ofReal (q * γ)) μ → MemLp v (ENNReal.ofReal (q * γ)) μ →
      MemLp (normRieszPotential μ α (fun x ↦ |u x| ^ γ - |v x| ^ γ)) (ENNReal.ofReal r) μ ∧
      (eLpNorm (normRieszPotential μ α (fun x ↦ |u x| ^ γ - |v x| ^ γ))
          (ENNReal.ofReal r) μ).toReal ≤
        C * (eLpNorm (u - v) (ENNReal.ofReal (q * γ)) μ).toReal *
          ((eLpNorm u (ENNReal.ofReal (q * γ)) μ).toReal ^ (γ - 1) +
            (eLpNorm v (ENNReal.ofReal (q * γ)) μ).toReal ^ (γ - 1)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_eLpNorm_normRieszPotential_le μ hα₀ hαN hq₁ hqN hqr
  refine ⟨C₀ * γ, mul_pos hC₀_pos (zero_lt_one.trans_le hγ), fun u v hu hv ↦ ?_⟩
  obtain ⟨hmem_diff, hle_diff⟩ := eLpNorm_abs_rpow_sub_abs_rpow_le hq₁.le hγ hu hv
  obtain ⟨_, hmem_pot, hle_pot⟩ := hC₀ (fun x ↦ |u x| ^ γ - |v x| ^ γ) hmem_diff
  refine ⟨hmem_pot, hle_pot.trans ?_⟩
  calc C₀ * (eLpNorm (fun x ↦ |u x| ^ γ - |v x| ^ γ) (ENNReal.ofReal q) μ).toReal
      ≤ C₀ * (γ * (eLpNorm (u - v) (ENNReal.ofReal (q * γ)) μ).toReal *
          ((eLpNorm u (ENNReal.ofReal (q * γ)) μ).toReal ^ (γ - 1) +
            (eLpNorm v (ENNReal.ofReal (q * γ)) μ).toReal ^ (γ - 1))) :=
        mul_le_mul_of_nonneg_left hle_diff hC₀_pos.le
    _ = (C₀ * γ) * (eLpNorm (u - v) (ENNReal.ofReal (q * γ)) μ).toReal *
          ((eLpNorm u (ENNReal.ofReal (q * γ)) μ).toReal ^ (γ - 1) +
            (eLpNorm v (ENNReal.ofReal (q * γ)) μ).toReal ^ (γ - 1)) := by
        ring

/-- **Combined HLS + Nemytskii power estimate**: for `0 < α < finrank ℝ E`,
`1 < q < finrank ℝ E / α`, `1 / r = 1 / q - α / finrank ℝ E`, and `0 < γ`, there exists `C > 0`
such that for all `u ∈ L^{q * γ}(μ)`,
`‖normRieszPotential μ α (|u|^γ)‖_{L^r} ≤ C * ‖u‖_{L^{qγ}}^γ`. -/
theorem exists_normRieszPotential_rpow_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {α q r γ : ℝ} (hα₀ : 0 < α) (hαN : α < (finrank ℝ E : ℝ))
    (hq₁ : 1 < q) (hqN : q < (finrank ℝ E : ℝ) / α)
    (hqr : 1 / r = 1 / q - α / (finrank ℝ E : ℝ)) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ,
      MemLp u (ENNReal.ofReal (q * γ)) μ →
      MemLp (normRieszPotential μ α (fun x ↦ |u x| ^ γ)) (ENNReal.ofReal r) μ ∧
      (eLpNorm (normRieszPotential μ α (fun x ↦ |u x| ^ γ)) (ENNReal.ofReal r) μ).toReal ≤
        C * (eLpNorm u (ENNReal.ofReal (q * γ)) μ).toReal ^ γ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_normRieszPotential_le μ hα₀ hαN hq₁ hqN hqr
  refine ⟨C, hC_pos, fun u hu ↦ ?_⟩
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  have hqE₀ : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq₀).ne'
  have hpow_eq : eLpNorm (fun x ↦ |u x| ^ γ) (ENNReal.ofReal q) μ =
      eLpNorm u (ENNReal.ofReal (q * γ)) μ ^ γ := by
    simpa [ENNReal.toReal_ofReal hq₀.le] using
      eLpNorm_abs_rpow_eq hqE₀ ENNReal.ofReal_ne_top hγ hu.aestronglyMeasurable
  have : AEStronglyMeasurable (fun x ↦ |u x| ^ γ) μ :=
    (hu.aestronglyMeasurable.norm.aemeasurable.pow_const γ).aestronglyMeasurable
  have hmem_pow : MemLp (fun x ↦ |u x| ^ γ) (ENNReal.ofReal q) μ := by
    rw [memLp_iff, hpow_eq]
    exact ENNReal.rpow_lt_top_of_nonneg hγ.le hu.eLpNorm_ne_top
  obtain ⟨_, hmem_pot, hle_pot⟩ := hC (fun x ↦ |u x| ^ γ) hmem_pow
  refine ⟨hmem_pot, hle_pot.trans_eq ?_⟩
  rw [hpow_eq, ← ENNReal.toReal_rpow]

end NemytskiiBounds

/-! ### 4. HLS non-integrability / divergence theorem and concrete witnesses -/

section DivergenceAndWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every nonnegative bounded integrable function `g` has integrable Riesz kernel product
`y ↦ ‖x - y‖ ^ (α - finrank ℝ E) * g y` at every point `x : E`. -/
private lemma integrable_rieszKernel_mul_of_bdd {μ : Measure E} [μ.IsAddHaarMeasure]
    {α : ℝ} (hα₀ : 0 < α) (hαN : α < (finrank ℝ E : ℝ))
    {g : E → ℝ} (hg_nonneg : ∀ y, 0 ≤ g y) (hg_int : Integrable g μ)
    (hg_bdd : ∃ M, ∀ y, g y ≤ M) (x : E) :
    Integrable (fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y) μ := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hk_meas : Measurable fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) := by fun_prop
  have hmeas : AEStronglyMeasurable (fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y) μ :=
    hk_meas.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
  have hball_int : IntegrableOn (fun y : E ↦ max M 0 * ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)))
      (ball x 1) μ :=
    (integrableOn_norm_sub_rpow_ball (mu := μ) (by linarith) x (R := 1)).const_mul _
  have hon_ball : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y)
      (ball x 1) μ := by
    refine hball_int.mono' hmeas.restrict ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (hg_nonneg y))]
    calc ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y
        ≤ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * max M 0 :=
          mul_le_mul_of_nonneg_left ((hM y).trans (le_max_left M 0))
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = max M 0 * ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) := mul_comm _ _
  have hon_compl : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y)
      (ball x 1)ᶜ μ := by
    refine hg_int.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hy1 : 1 ≤ ‖x - y‖ := by
      simpa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hy
    have hk_le : ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hy1 (sub_nonpos.mpr hαN.le)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg_nonneg y))]
    exact mul_le_of_le_one_left (hg_nonneg y) hk_le
  rw [← integrableOn_univ, ← union_compl_self (ball x 1)]
  exact hon_ball.union hon_compl

/-- **HLS non-integrability / divergence theorem**: for `0 < α < finrank ℝ E` and `1 ≤ r`
satisfying `r * (finrank ℝ E - α) ≤ finrank ℝ E`, any nonnegative, bounded, integrable `g` with
strictly positive integral on some centered ball has `normRieszPotential μ α g ∉ L^r(μ)`. -/
theorem not_memLp_normRieszPotential_of_le {μ : Measure E} [μ.IsAddHaarMeasure]
    {α r : ℝ} (hα₀ : 0 < α) (hαN : α < (finrank ℝ E : ℝ))
    (hr : 1 ≤ r) (hrN : r * ((finrank ℝ E : ℝ) - α) ≤ (finrank ℝ E : ℝ))
    {g : E → ℝ} (hg_nonneg : ∀ y, 0 ≤ g y) (hg_int : Integrable g μ)
    (hg_bdd : ∃ M, ∀ y, g y ≤ M)
    (hg_pos : ∃ R > 0, 0 < ∫ y in Metric.ball (0 : E) R, g y ∂μ) :
    ¬ MemLp (normRieszPotential μ α g) (ENNReal.ofReal r) μ := by
  intro hmem
  obtain ⟨R, hR, hI₀⟩ := hg_pos
  have hd : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have : Nontrivial E := Module.finrank_pos_iff.1 (by exact_mod_cast hd)
  set I₀ : ℝ := ∫ y in ball (0 : E) R, g y ∂μ
  set c : ℝ := rieszPotentialConst (finrank ℝ E) α * (2 : ℝ) ^ (α - (finrank ℝ E : ℝ)) * I₀
  have hconst_pos : 0 < rieszPotentialConst (finrank ℝ E) α := rieszPotentialConst_pos hα₀ hαN
  have hc_pos : 0 < c := mul_pos (mul_pos hconst_pos (Real.rpow_pos_of_pos zero_lt_two _)) hI₀
  have hlower : ∀ x ∈ (closedBall (0 : E) (R + 1))ᶜ,
      c * ‖x‖ ^ (α - (finrank ℝ E : ℝ)) ≤ normRieszPotential μ α g x := by
    intro x hx
    have hx_gt : R + 1 < ‖x‖ := by
      simpa [mem_closedBall, dist_zero_right, not_le] using hx
    have hx_pos : 0 < ‖x‖ := by linarith
    have hint_x : Integrable (fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y) μ :=
      integrable_rieszKernel_mul_of_bdd hα₀ hαN hg_nonneg hg_int hg_bdd x
    have hball_mono :
        (2 : ℝ) ^ (α - (finrank ℝ E : ℝ)) * ‖x‖ ^ (α - (finrank ℝ E : ℝ)) * I₀ ≤
          ∫ y in ball (0 : E) R, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y ∂μ := by
      have hconst_int : IntegrableOn
          (fun y : E ↦ (2 : ℝ) ^ (α - (finrank ℝ E : ℝ)) * ‖x‖ ^ (α - (finrank ℝ E : ℝ)) * g y)
          (ball 0 R) μ :=
        (hg_int.integrableOn).const_mul _
      calc (2 : ℝ) ^ (α - (finrank ℝ E : ℝ)) * ‖x‖ ^ (α - (finrank ℝ E : ℝ)) * I₀
          = ∫ y in ball (0 : E) R,
              (2 : ℝ) ^ (α - (finrank ℝ E : ℝ)) * ‖x‖ ^ (α - (finrank ℝ E : ℝ)) * g y ∂μ := by
            simp only [mul_assoc, I₀]
            rw [integral_const_mul, integral_const_mul]
        _ ≤ ∫ y in ball (0 : E) R, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y ∂μ := by
            refine setIntegral_mono_ae_restrict hconst_int hint_x.integrableOn ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
            have hy_lt : ‖y‖ < R := by simpa [mem_ball, dist_zero_right] using hy
            have hxy_pos : 0 < ‖x - y‖ := by
              have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
              linarith
            have hxy_le : ‖x - y‖ ≤ 2 * ‖x‖ := by
              calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
                _ ≤ ‖x‖ + ‖x‖ := by linarith
                _ = 2 * ‖x‖ := by ring
            have hker : (2 : ℝ) ^ (α - (finrank ℝ E : ℝ)) * ‖x‖ ^ (α - (finrank ℝ E : ℝ)) ≤
                ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) := by
              rw [← Real.mul_rpow zero_le_two hx_pos.le]
              exact Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (sub_nonpos.mpr hαN.le)
            exact mul_le_mul_of_nonneg_right hker (hg_nonneg y)
    have hle_bochner :
        ∫ y in ball (0 : E) R, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y ∂μ ≤
          rieszBochner μ α g x := by
      rw [rieszBochner_def]
      exact setIntegral_le_integral hint_x (.of_forall fun y ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg_nonneg y))
    rw [normRieszPotential_def]
    calc c * ‖x‖ ^ (α - (finrank ℝ E : ℝ))
        = rieszPotentialConst (finrank ℝ E) α *
            ((2 : ℝ) ^ (α - (finrank ℝ E : ℝ)) * ‖x‖ ^ (α - (finrank ℝ E : ℝ)) * I₀) := by
          dsimp [c]; ring
      _ ≤ rieszPotentialConst (finrank ℝ E) α * rieszBochner μ α g x :=
          mul_le_mul_of_nonneg_left (hball_mono.trans hle_bochner) hconst_pos.le
  have hr₀ : (0 : ℝ) < r := zero_lt_one.trans_le hr
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr₀).ne'
  have hint_rpow : Integrable (fun x : E ↦ ‖normRieszPotential μ α g x‖ ^ r) μ := by
    simpa [ENNReal.toReal_ofReal hr₀.le] using
      hmem.integrable_norm_rpow hr_ne0 ENNReal.ofReal_ne_top
  have hcompl_int : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-(r * ((finrank ℝ E : ℝ) - α))))
      (closedBall (0 : E) (R + 1))ᶜ μ := by
    have hmeas_rpow : Measurable fun x : E ↦ ‖x‖ ^ (-(r * ((finrank ℝ E : ℝ) - α))) := by
      fun_prop
    refine (hint_rpow.integrableOn.const_mul (c ^ r)⁻¹).mono' hmeas_rpow.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
    have hc_r_pos : 0 < c ^ r := Real.rpow_pos_of_pos hc_pos r
    have hpow_le : (c * ‖x‖ ^ (α - (finrank ℝ E : ℝ))) ^ r ≤
        ‖normRieszPotential μ α g x‖ ^ r := by
      refine Real.rpow_le_rpow (mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)) ?_
        hr₀.le
      exact (hlower x hx).trans (le_abs_self _)
    have hpow_eq : (c * ‖x‖ ^ (α - (finrank ℝ E : ℝ))) ^ r =
        c ^ r * ‖x‖ ^ (-(r * ((finrank ℝ E : ℝ) - α))) := by
      rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _)]
      congr 2
      ring
    rw [hpow_eq] at hpow_le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), le_inv_mul_iff₀ hc_r_pos]
    exact hpow_le
  rw [integrableOn_norm_rpow_compl_closedBall_iff (mu := μ) (by linarith : 0 < R + 1)] at hcompl_int
  linarith

private lemma memLp_gaussian_finThree {p : ℝ} (hp : 0 < p) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2)) (ENNReal.ofReal p) volume := by
  have hint_c := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin 3)) (b := (p : ℂ)) (by simpa using hp) 0
    (0 : EuclideanSpace ℝ (Fin 3))
  have hint_r : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-p * ‖x‖ ^ 2)) volume := by
    refine hint_c.norm.congr (.of_forall fun x ↦ ?_)
    dsimp only
    have heq : -(p : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (inner ℝ (0 : EuclideanSpace ℝ (Fin 3)) x : ℂ) =
        ((-(p * ‖x‖ ^ 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, Complex.norm_exp, Complex.ofReal_re, neg_mul]
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2))
      volume :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-‖x‖ ^ 2)).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  refine hint_r.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
  congr 1
  ring

private lemma not_memLp_normRieszPotential_gaussian_finThree_of_le {r : ℝ}
    (hr₁ : 1 ≤ r) (hr₃ : r ≤ 3) :
    ¬ MemLp (normRieszPotential volume 2
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2)))
      (ENNReal.ofReal r) volume := by
  have hdim : (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2)) volume := by
    simpa [ENNReal.ofReal_one, memLp_one_iff_integrable] using memLp_gaussian_finThree one_pos
  have hg_pos : ∃ R > 0,
      0 < ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, Real.exp (-‖y‖ ^ 2) := by
    refine ⟨1, one_pos, ?_⟩
    have hball_pos : (0 : ℝ≥0∞) < volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      measure_ball_pos volume 0 one_pos
    have hball_fin : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < ∞ := measure_ball_lt_top
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-1))
        (ball 0 1) volume :=
      integrableOn_const hball_fin.ne
    have hpos_c : 0 < ∫ _ in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Real.exp (-1) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      exact mul_pos (ENNReal.toReal_pos hball_pos.ne' hball_fin.ne) (Real.exp_pos _)
    refine hpos_c.trans_le (setIntegral_mono_ae_restrict hconst_int hg_int.integrableOn ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hy1 : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
    have hy_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    exact Real.exp_le_exp.mpr (by linarith)
  refine not_memLp_normRieszPotential_of_le (by norm_num) (by rw [hdim]; norm_num) hr₁
    (by rw [hdim]; linarith) (fun y ↦ (Real.exp_pos _).le) hg_int
    ⟨1, fun y ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩ hg_pos

/-- Positive Hardy–Littlewood–Sobolev witness: on `EuclideanSpace ℝ (Fin 3)` with `α = 1`, the
normalized Riesz potential of the Gaussian `x ↦ Real.exp (-‖x‖ ^ 2)` belongs to `L^6`. -/
theorem memLp_normRieszPotential_gaussian_finThree :
    MemLp (normRieszPotential volume 1
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2)))
      (ENNReal.ofReal 6) volume := by
  have hdim : (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  exact memLp_normRieszPotential (by norm_num) (by rw [hdim]; norm_num)
    (by norm_num) (by rw [hdim]; norm_num) (by rw [hdim]; norm_num)
    (memLp_gaussian_finThree (p := 2) (by norm_num))

/-- Negative Hardy–Littlewood–Sobolev witness: on `EuclideanSpace ℝ (Fin 3)` with `α = 2`, the
normalized Riesz potential of the Gaussian `x ↦ Real.exp (-‖x‖ ^ 2)` does not belong to `L^2`. -/
theorem not_memLp_normRieszPotential_gaussian_finThree_two :
    ¬ MemLp (normRieszPotential volume 2
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2)))
      (ENNReal.ofReal 2) volume :=
  not_memLp_normRieszPotential_gaussian_finThree_of_le (by norm_num) (by norm_num)

/-- Negative Hardy–Littlewood–Sobolev witness: on `EuclideanSpace ℝ (Fin 3)` with `α = 2`, the
normalized Riesz potential of the Gaussian `x ↦ Real.exp (-‖x‖ ^ 2)` does not belong to
`L^{3/2}`. -/
theorem not_memLp_normRieszPotential_gaussian_finThree_three_halves :
    ¬ MemLp (normRieszPotential volume 2
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2)))
      (ENNReal.ofReal (3 / 2)) volume :=
  not_memLp_normRieszPotential_gaussian_finThree_of_le (by norm_num) (by norm_num)

end DivergenceAndWitnesses

end PaperLib.MeasureTheory
